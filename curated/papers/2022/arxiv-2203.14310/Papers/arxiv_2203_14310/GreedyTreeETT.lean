module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paweł Gawrychowski, Karol Pokorski,
   "Sublinear Dynamic Interval Scheduling (on one or multiple machines)", arXiv:2203.14310,
   https://arxiv.org/abs/2203.14310. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2203_14310.GreedyTreeSplice
public import Papers.arxiv_2203_14310.TrackedSeqAVL
import Mathlib.Tactic.Linarith

/-!
# Dynamic Euler-Tour Greedy Tree (`GreedyETT`, §2.2 & Remark 9)

This module implements the dynamic Euler-tour representation `GreedyETT α` of the greedy tree `T_G`
for any monotonic active set of intervals `A` (`activeSet A = A`), backed by:
* `front : AVLTree (StartOrd α)` storing `A` ordered by `StartOrd` (equivalent to `Interval`,
  `start`, and `finish` orders on `A`);
* `tour : TrackedSeqAVL (EttToken α)` storing `greedyFullTour A` with `O(log n * log nextId)`
  parent-pointer rank/prefix queries and cut-and-paste operations;
* `ids : AVLMap (Interval α) (ℕ × ℕ)` mapping each active interval `I ∈ A` to the node IDs
  `(eId, xId)` of `.enter I` and `.exit I` in `tour`.

It provides two atomic structural updates — `ettEraseActiveWithCost` and `ettInsertActiveWithCost` —
each running in `O(log² nextId)` visits, together with five read-only `O(log² nextId)` queries
(`prePostWithCost`, `depthWithCost`, `levelAncestorWithCost`, `exitWithCost`, `queryOptWithCost`)
reused by both monotone DIS (`OneMachineMonotoneDis`) and §2.3–2.4 (`OneMachineCubeRoot`).
-/

public section

namespace Papers.arxiv_2203_14310

open Cslib.DataStructure

section FrontQueries

variable {α : Type} [LinearOrder α]

/-- Minimum element of a `Cslib.DataStructure.AVLTree`, returning `(Option κ, visits)`. -/
@[expose] def avlMinWithCost {κ : Type} : AVLTree κ → Option κ × ℕ
  | .nil => (none, 1)
  | .node k _ .nil _ => (some k, 1)
  | .node _ _ l _ =>
    let res := avlMinWithCost l
    (res.1, res.2 + 1)

/-- Correctness and `O(height)` visit bound for `avlMinWithCost`. -/
theorem avlMinWithCost_spec {κ : Type} [LinearOrder κ] {t : AVLTree κ} (hv : t.Valid) :
    let res := avlMinWithCost t
    (res.1 = none ↔ t.elements = ∅) ∧
    (∀ m, res.1 = some m → m ∈ t.elements ∧ ∀ x ∈ t.elements, m ≤ x) ∧
    res.2 ≤ t.cachedHeight + 1 := by
  induction t with
  | nil => simp [avlMinWithCost]
  | node k h l r ihl _ =>
    obtain ⟨⟨hol, hor, hl_lt, hr_gt⟩, ⟨hh, hcl, hcr⟩, ⟨_, _, hbl, hbr⟩⟩ := hv
    have hvl : l.Valid := ⟨hol, hcl, hbl⟩
    cases l with
    | nil =>
      refine ⟨by simp [avlMinWithCost], fun m hm => ?_, by simp [avlMinWithCost]⟩
      simp only [avlMinWithCost, Option.some.injEq] at hm
      subst hm
      refine ⟨by simp, fun x hx => ?_⟩
      simp only [AVLTree.mem_elements_node, AVLTree.elements_nil, Finset.notMem_empty,
        false_or] at hx
      rcases hx with rfl | hxr
      · exact le_rfl
      · exact le_of_lt (hr_gt x hxr)
    | node lk lh ll lr =>
      obtain ⟨hnone, hsome, hcost⟩ := ihl hvl
      have hne : (AVLTree.node lk lh ll lr).elements ≠ ∅ := by
        intro hemp
        have : lk ∈ (AVLTree.node lk lh ll lr).elements := by simp
        rw [hemp] at this; exact Finset.notMem_empty _ this
      have hsome' : (avlMinWithCost (AVLTree.node lk lh ll lr)).1 ≠ none := by
        intro h0; exact hne (hnone.mp h0)
      refine ⟨?_, fun m hm => ?_, ?_⟩
      · simp only [avlMinWithCost]
        constructor
        · intro h0; exact absurd h0 hsome'
        · intro hemp
          have : k ∈ (AVLTree.node k h (AVLTree.node lk lh ll lr) r).elements := by simp
          rw [hemp] at this; exact False.elim (Finset.notMem_empty _ this)
      · simp only [avlMinWithCost] at hm
        obtain ⟨hm_l, hm_min⟩ := hsome m hm
        have hmk : m < k := hl_lt m hm_l
        refine ⟨by rw [AVLTree.mem_elements_node]; exact Or.inr (Or.inl hm_l), fun x hx => ?_⟩
        rw [AVLTree.mem_elements_node] at hx
        rcases hx with rfl | hxl | hxr
        · exact le_of_lt hmk
        · exact hm_min x hxl
        · exact le_of_lt (lt_trans hmk (hr_gt x hxr))
      · change (avlMinWithCost (AVLTree.node lk lh ll lr)).2 + 1 ≤ h + 1
        omega

/-- Smallest interval in an `AVLTree (StartOrd α)` with `x ≤ I.start`, returning
`(Option (Interval α), visits)`. -/
@[expose] def avlFirstStartGeWithCost (x : α) : AVLTree (StartOrd α) → Option (Interval α) × ℕ
  | .nil => (none, 1)
  | .node k _ l r =>
    if x ≤ k.val.start then
      let res := avlFirstStartGeWithCost x l
      (some (res.1.getD k.val), res.2 + 1)
    else
      let res := avlFirstStartGeWithCost x r
      (res.1, res.2 + 1)

private theorem avlNode_valid_split {k : StartOrd α} {h : ℕ} {l r : AVLTree (StartOrd α)}
    (hv : (AVLTree.node k h l r).Valid) :
    l.Valid ∧ r.Valid ∧ h = 1 + max l.cachedHeight r.cachedHeight ∧
      (∀ y ∈ l.elements, y < k) ∧ (∀ y ∈ r.elements, k < y) := by
  obtain ⟨⟨hol, hor, hl_lt, hr_gt⟩, ⟨hh, hcl, hcr⟩, ⟨_, _, hbl, hbr⟩⟩ := hv
  exact ⟨⟨hol, hcl, hbl⟩, ⟨hor, hcr, hbr⟩, hh, hl_lt, hr_gt⟩

/-- Correctness and `O(height)` visit bound for `avlFirstStartGeWithCost` on a monotonic active
frontier (`t.elements = A.image StartOrd.mk` with `activeSet A = A`). -/
theorem avlFirstStartGeWithCost_spec {t : AVLTree (StartOrd α)} (hv : t.Valid) (x : α) :
    let res := avlFirstStartGeWithCost x t
    (res.1 = none ↔ ∀ k ∈ t.elements, k.val.start < x) ∧
    (∀ m, res.1 = some m →
      StartOrd.mk m ∈ t.elements ∧ x ≤ m.start ∧
      ∀ k ∈ t.elements, x ≤ k.val.start → StartOrd.mk m ≤ k) ∧
    res.2 ≤ t.cachedHeight + 1 := by
  induction t with
  | nil => simp [avlFirstStartGeWithCost]
  | node k h l r ihl ihr =>
    obtain ⟨hvl, hvr, hh, hl_lt, hr_gt⟩ := avlNode_valid_split hv
    simp only [avlFirstStartGeWithCost]
    split_ifs with hkx
    · obtain ⟨hnone, hsome, hcost⟩ := ihl hvl
      refine ⟨?_, fun m hm => ?_, by change _ + 1 ≤ h + 1; omega⟩
      · constructor
        · intro h0; cases h0
        · intro hall
          exact absurd hkx (not_le_of_gt (hall k (by simp)))
      · simp only [Option.some.injEq] at hm
        cases hlres : (avlFirstStartGeWithCost x l).1 with
        | none =>
          rw [hlres] at hm
          simp only [Option.getD_none] at hm
          subst hm
          have hln := hnone.mp hlres
          refine ⟨by simp, hkx, fun y hy hyx => ?_⟩
          simp only [AVLTree.mem_elements_node] at hy
          rcases hy with rfl | hyl | hyr
          · exact le_rfl
          · exact absurd hyx (not_le_of_gt (hln y hyl))
          · exact le_of_lt (hr_gt y hyr)
        | some ml =>
          rw [hlres] at hm
          simp only [Option.getD_some] at hm
          subst hm
          obtain ⟨hml_el, hml_x, hml_min⟩ := hsome ml hlres
          have hml_k : StartOrd.mk ml < k := hl_lt ⟨ml⟩ hml_el
          refine ⟨by simp [hml_el], hml_x, fun y hy hyx => ?_⟩
          simp only [AVLTree.mem_elements_node] at hy
          rcases hy with rfl | hyl | hyr
          · exact le_of_lt hml_k
          · exact hml_min y hyl hyx
          · exact le_of_lt (lt_trans hml_k (hr_gt y hyr))
    · obtain ⟨hnone, hsome, hcost⟩ := ihr hvr
      have hkx_lt : k.val.start < x := lt_of_not_ge hkx
      refine ⟨?_, fun m hm => ?_, by change _ + 1 ≤ h + 1; omega⟩
      · rw [hnone]
        constructor
        · intro hr y hy
          simp only [AVLTree.mem_elements_node] at hy
          rcases hy with rfl | hyl | hyr
          · exact hkx_lt
          · exact lt_of_le_of_lt (startOrd_start_le_of_le (le_of_lt (hl_lt y hyl))) hkx_lt
          · exact hr y hyr
        · intro hall y hy
          exact hall y (by simp [hy])
      · obtain ⟨hm_el, hm_x, hm_min⟩ := hsome m hm
        refine ⟨by simp [hm_el], hm_x, fun y hy hyx => ?_⟩
        simp only [AVLTree.mem_elements_node] at hy
        rcases hy with rfl | hyl | hyr
        · exact absurd hyx (not_le_of_gt hkx_lt)
        · exact absurd hyx
            (not_le_of_gt (lt_of_le_of_lt (startOrd_start_le_of_le (le_of_lt (hl_lt y hyl)))
              hkx_lt))
        · exact hm_min y hyr hyx

/-- On a monotonic active frontier `t.elements = A.image StartOrd.mk`, `avlFirstStartGeWithCost`
at `I.finish` computes `leftmostCompatible A I` exactly. -/
theorem avlFirstStartGeWithCost_eq_leftmostCompatible {A : Finset (Interval α)}
    (hmono : activeSet A = A) {t : AVLTree (StartOrd α)} (hv : t.Valid)
    (hel : t.elements = A.image StartOrd.mk) (I : Interval α) :
    (avlFirstStartGeWithCost I.finish t).1 = leftmostCompatible A I := by
  obtain ⟨hnone, hsome, _⟩ := avlFirstStartGeWithCost_spec hv I.finish
  cases hres : (avlFirstStartGeWithCost I.finish t).1 with
  | none =>
    symm
    rw [leftmostCompatible_eq_none_iff]
    intro K hKA
    exact hnone.mp hres ⟨K⟩ (hel ▸ Finset.mem_image.mpr ⟨K, hKA, rfl⟩)
  | some P =>
    obtain ⟨hPel, hPx, hPmin⟩ := hsome P hres
    rw [hel, Finset.mem_image] at hPel
    obtain ⟨P', hP'A, hP'eq⟩ := hPel
    cases hP'eq
    symm
    rw [leftmostCompatible_eq_some_iff]
    refine ⟨hP'A, hPx, fun K hKA hKx => ?_⟩
    have hle := hPmin ⟨K⟩ (hel ▸ Finset.mem_image.mpr ⟨K, hKA, rfl⟩) hKx
    rcases eq_or_lt_of_le hle with heq | hlt
    · cases heq; exact le_rfl
    · have hPa : P ∈ activeSet A := by rw [hmono]; exact hP'A
      have hKa : K ∈ activeSet A := by rw [hmono]; exact hKA
      have heq1 := activeSet_order_equiv hPa hKa
      exact le_of_lt (heq1.1.mpr (heq1.2.1.mp hlt))

/-- Smallest interval in an `AVLTree (StartOrd α)` with `x < I.finish` (assuming finish times are
strictly increasing with `StartOrd` across the tree, as holds on any monotonic active frontier). -/
@[expose] def avlFirstFinishGtWithCost (x : α) : AVLTree (StartOrd α) → Option (Interval α) × ℕ
  | .nil => (none, 1)
  | .node k _ l r =>
    if x < k.val.finish then
      let res := avlFirstFinishGtWithCost x l
      (some (res.1.getD k.val), res.2 + 1)
    else
      let res := avlFirstFinishGtWithCost x r
      (res.1, res.2 + 1)

/-- Correctness and `O(height)` visit bound for `avlFirstFinishGtWithCost` on a finish-monotone
`AVLTree (StartOrd α)`. -/
theorem avlFirstFinishGtWithCost_spec {t : AVLTree (StartOrd α)} (hv : t.Valid)
    (hfin : ∀ a ∈ t.elements, ∀ b ∈ t.elements, a < b → a.val.finish < b.val.finish) (x : α) :
    let res := avlFirstFinishGtWithCost x t
    (res.1 = none ↔ ∀ k ∈ t.elements, k.val.finish ≤ x) ∧
    (∀ m, res.1 = some m →
      StartOrd.mk m ∈ t.elements ∧ x < m.finish ∧
      ∀ k ∈ t.elements, x < k.val.finish → StartOrd.mk m ≤ k) ∧
    res.2 ≤ t.cachedHeight + 1 := by
  induction t with
  | nil => simp [avlFirstFinishGtWithCost]
  | node k h l r ihl ihr =>
    obtain ⟨hvl, hvr, hh, hl_lt, hr_gt⟩ := avlNode_valid_split hv
    have hfin_l : ∀ a ∈ l.elements, ∀ b ∈ l.elements, a < b → a.val.finish < b.val.finish :=
      fun a ha b hb => hfin a (by simp [ha]) b (by simp [hb])
    have hfin_r : ∀ a ∈ r.elements, ∀ b ∈ r.elements, a < b → a.val.finish < b.val.finish :=
      fun a ha b hb => hfin a (by simp [ha]) b (by simp [hb])
    simp only [avlFirstFinishGtWithCost]
    split_ifs with hkx
    · obtain ⟨hnone, hsome, hcost⟩ := ihl hvl hfin_l
      refine ⟨?_, fun m hm => ?_, by change _ + 1 ≤ h + 1; omega⟩
      · constructor
        · intro h0; cases h0
        · intro hall; exact absurd hkx (not_lt_of_ge (hall k (by simp)))
      · simp only [Option.some.injEq] at hm
        cases hlres : (avlFirstFinishGtWithCost x l).1 with
        | none =>
          rw [hlres] at hm
          simp only [Option.getD_none] at hm
          subst hm
          have hln := hnone.mp hlres
          refine ⟨by simp, hkx, fun y hy hyx => ?_⟩
          simp only [AVLTree.mem_elements_node] at hy
          rcases hy with rfl | hyl | hyr
          · exact le_rfl
          · exact absurd hyx (not_lt_of_ge (hln y hyl))
          · exact le_of_lt (hr_gt y hyr)
        | some ml =>
          rw [hlres] at hm
          simp only [Option.getD_some] at hm
          subst hm
          obtain ⟨hml_el, hml_x, hml_min⟩ := hsome ml hlres
          have hml_k : StartOrd.mk ml < k := hl_lt ⟨ml⟩ hml_el
          refine ⟨by simp [hml_el], hml_x, fun y hy hyx => ?_⟩
          simp only [AVLTree.mem_elements_node] at hy
          rcases hy with rfl | hyl | hyr
          · exact le_of_lt hml_k
          · exact hml_min y hyl hyx
          · exact le_of_lt (lt_trans hml_k (hr_gt y hyr))
    · obtain ⟨hnone, hsome, hcost⟩ := ihr hvr hfin_r
      have hkx_le : k.val.finish ≤ x := le_of_not_gt hkx
      refine ⟨?_, fun m hm => ?_, by change _ + 1 ≤ h + 1; omega⟩
      · rw [hnone]
        constructor
        · intro hr y hy
          simp only [AVLTree.mem_elements_node] at hy
          rcases hy with rfl | hyl | hyr
          · exact hkx_le
          · exact le_of_lt
              (lt_of_lt_of_le (hfin y (by simp [hyl]) k (by simp) (hl_lt y hyl)) hkx_le)
          · exact hr y hyr
        · intro hall y hy; exact hall y (by simp [hy])
      · obtain ⟨hm_el, hm_x, hm_min⟩ := hsome m hm
        refine ⟨by simp [hm_el], hm_x, fun y hy hyx => ?_⟩
        simp only [AVLTree.mem_elements_node] at hy
        rcases hy with rfl | hyl | hyr
        · exact absurd hyx (not_lt_of_ge hkx_le)
        · exact absurd hyx (not_lt_of_ge (le_of_lt
            (lt_of_lt_of_le (hfin y (by simp [hyl]) k (by simp) (hl_lt y hyl)) hkx_le)))
        · exact hm_min y hyr hyx

/-- Largest interval in an `AVLTree (StartOrd α)` with `I.finish ≤ x` (on a finish-monotone
frontier). -/
@[expose] def avlLastFinishLeWithCost (x : α) : AVLTree (StartOrd α) → Option (Interval α) × ℕ
  | .nil => (none, 1)
  | .node k _ l r =>
    if k.val.finish ≤ x then
      let res := avlLastFinishLeWithCost x r
      (some (res.1.getD k.val), res.2 + 1)
    else
      let res := avlLastFinishLeWithCost x l
      (res.1, res.2 + 1)

/-- Correctness and `O(height)` visit bound for `avlLastFinishLeWithCost` on a finish-monotone
`AVLTree (StartOrd α)`. -/
theorem avlLastFinishLeWithCost_spec {t : AVLTree (StartOrd α)} (hv : t.Valid)
    (hfin : ∀ a ∈ t.elements, ∀ b ∈ t.elements, a < b → a.val.finish < b.val.finish) (x : α) :
    let res := avlLastFinishLeWithCost x t
    (res.1 = none ↔ ∀ k ∈ t.elements, x < k.val.finish) ∧
    (∀ m, res.1 = some m →
      StartOrd.mk m ∈ t.elements ∧ m.finish ≤ x ∧
      ∀ k ∈ t.elements, k.val.finish ≤ x → k ≤ StartOrd.mk m) ∧
    res.2 ≤ t.cachedHeight + 1 := by
  induction t with
  | nil => simp [avlLastFinishLeWithCost]
  | node k h l r ihl ihr =>
    obtain ⟨hvl, hvr, hh, hl_lt, hr_gt⟩ := avlNode_valid_split hv
    have hfin_l : ∀ a ∈ l.elements, ∀ b ∈ l.elements, a < b → a.val.finish < b.val.finish :=
      fun a ha b hb => hfin a (by simp [ha]) b (by simp [hb])
    have hfin_r : ∀ a ∈ r.elements, ∀ b ∈ r.elements, a < b → a.val.finish < b.val.finish :=
      fun a ha b hb => hfin a (by simp [ha]) b (by simp [hb])
    simp only [avlLastFinishLeWithCost]
    split_ifs with hkx
    · obtain ⟨hnone, hsome, hcost⟩ := ihr hvr hfin_r
      refine ⟨?_, fun m hm => ?_, by change _ + 1 ≤ h + 1; omega⟩
      · constructor
        · intro h0; cases h0
        · intro hall; exact absurd hkx (not_le_of_gt (hall k (by simp)))
      · simp only [Option.some.injEq] at hm
        cases hrres : (avlLastFinishLeWithCost x r).1 with
        | none =>
          rw [hrres] at hm
          simp only [Option.getD_none] at hm
          subst hm
          have hrn := hnone.mp hrres
          refine ⟨by simp, hkx, fun y hy hyx => ?_⟩
          simp only [AVLTree.mem_elements_node] at hy
          rcases hy with rfl | hyl | hyr
          · exact le_rfl
          · exact le_of_lt (hl_lt y hyl)
          · exact absurd hyx (not_le_of_gt (hrn y hyr))
        | some mr =>
          rw [hrres] at hm
          simp only [Option.getD_some] at hm
          subst hm
          obtain ⟨hmr_el, hmr_x, hmr_max⟩ := hsome mr hrres
          have hk_mr : k < StartOrd.mk mr := hr_gt ⟨mr⟩ hmr_el
          refine ⟨by simp [hmr_el], hmr_x, fun y hy hyx => ?_⟩
          simp only [AVLTree.mem_elements_node] at hy
          rcases hy with rfl | hyl | hyr
          · exact le_of_lt hk_mr
          · exact le_of_lt (lt_trans (hl_lt y hyl) hk_mr)
          · exact hmr_max y hyr hyx
    · obtain ⟨hnone, hsome, hcost⟩ := ihl hvl hfin_l
      have hkx_gt : x < k.val.finish := lt_of_not_ge hkx
      refine ⟨?_, fun m hm => ?_, by change _ + 1 ≤ h + 1; omega⟩
      · rw [hnone]
        constructor
        · intro hl y hy
          simp only [AVLTree.mem_elements_node] at hy
          rcases hy with rfl | hyl | hyr
          · exact hkx_gt
          · exact hl y hyl
          · exact lt_trans hkx_gt (hfin k (by simp) y (by simp [hyr]) (hr_gt y hyr))
        · intro hall y hy; exact hall y (by simp [hy])
      · obtain ⟨hm_el, hm_x, hm_max⟩ := hsome m hm
        refine ⟨by simp [hm_el], hm_x, fun y hy hyx => ?_⟩
        simp only [AVLTree.mem_elements_node] at hy
        rcases hy with rfl | hyl | hyr
        · exact absurd hyx (not_le_of_gt hkx_gt)
        · exact hm_max y hyl hyx
        · exact absurd hyx (not_le_of_gt
            (lt_trans hkx_gt (hfin k (by simp) y (by simp [hyr]) (hr_gt y hyr))))

end FrontQueries

section GreedyETTDef

/-- Dynamic Euler-tour representation of the greedy tree `T_G` on a monotonic active set `A`
(`§2.2`, `main.tex:498-577`). -/
structure GreedyETT (α : Type) [LinearOrder α] where
  /-- Active frontier ordered by `StartOrd` (equivalent to `<` on active intervals). -/
  front : AVLTree (StartOrd α)
  /-- Balanced sequence tree with parent pointers storing `greedyFullTour A`. -/
  tour : TrackedSeqAVL (EttToken α)
  /-- Dictionary mapping each active interval `I ∈ A` to its `(enterId, exitId)` node IDs. -/
  ids : AVLMap (Interval α) (ℕ × ℕ)

variable {α : Type} [LinearOrder α]

/-- Empty dynamic Euler-tour greedy tree representing `A = ∅`. -/
@[expose] def GreedyETT.empty : GreedyETT α :=
  ⟨.nil, TrackedSeqAVL.empty, .nil⟩

/-- Representation invariant for `GreedyETT`: `g` represents a monotonic active set `A`
(`activeSet A = A`). -/
@[expose] def GreedyETT.Rep (A : Finset (Interval α)) (g : GreedyETT α) : Prop :=
  activeSet A = A ∧
  g.front.Valid ∧
  g.front.elements = A.image StartOrd.mk ∧
  g.tour.Valid ettDelta ∧
  g.tour.tree.toList.map Prod.snd = greedyFullTour A ∧
  g.ids.Valid ∧
  (AVLMap.keys g.ids).card ≤ g.tour.nextId ∧
  ∀ I ∈ A, ∃ eId xId,
    (g.ids.findWithCost I).1 = some (eId, xId) ∧
    (eId, EttToken.enter I) ∈ g.tour.tree.toList ∧
    (xId, EttToken.exit I) ∈ g.tour.tree.toList

theorem GreedyETT.rep_empty : GreedyETT.Rep (∅ : Finset (Interval α)) GreedyETT.empty := by
  refine ⟨by simp [activeSet_empty], AVLTree.valid_nil, by simp [GreedyETT.empty],
    TrackedSeqAVL.valid_empty ettDelta,
    by simp [GreedyETT.empty, TrackedSeqAVL.empty_tree, greedyFullTour_empty],
    AVLMap.valid_nil, by simp [GreedyETT.empty, AVLMap.keys_nil],
    fun _ h => False.elim (by simp at h)⟩

/-- Helper: `g.tour.tree.size ≤ g.tour.nextId` from `GreedyETT.Rep`. -/
theorem GreedyETT.Rep.size_le_nextId {A : Finset (Interval α)} {g : GreedyETT α}
    (hr : g.Rep A) : g.tour.tree.size ≤ g.tour.nextId := by
  obtain ⟨_, _, _, htv, _, _, _, _⟩ := hr
  have hlen : g.tour.tree.size = (g.tour.tree.toList.map Prod.fst).length := by
    rw [htv.1.2.2.size_eq_length, List.length_map]
  rw [hlen, ← List.toFinset_card_of_nodup htv.2.2.2.1]
  have hsub : (g.tour.tree.toList.map Prod.fst).toFinset ⊆ Finset.range g.tour.nextId := by
    intro id hid
    rw [List.mem_toFinset] at hid
    rw [Finset.mem_range]
    exact htv.2.2.2.2 id (htv.2.2.1.mem_keys htv.2.1 hid)
  exact (Finset.card_le_card hsub).trans (by rw [Finset.card_range])

/-- Helper: `A.card ≤ g.tour.nextId` from `GreedyETT.Rep`. -/
theorem GreedyETT.Rep.card_le_nextId {A : Finset (Interval α)} {g : GreedyETT α}
    (hr : g.Rep A) : A.card ≤ g.tour.nextId := by
  have hsz := hr.size_le_nextId
  obtain ⟨_, _, _, htv, hmap, _, _, _⟩ := hr
  have hinj : A.image EttToken.enter ⊆ (greedyFullTour A).toFinset := by
    intro t ht
    rw [Finset.mem_image] at ht
    obtain ⟨I, hIA, rfl⟩ := ht
    rw [List.mem_toFinset, mem_greedyFullTour_iff]
    exact ⟨I, hIA, Or.inl rfl⟩
  have hc1 : A.card = (A.image EttToken.enter).card := by
    rw [Finset.card_image_of_injective _ (fun _ _ h => EttToken.enter.inj h)]
  have hc2 : (greedyFullTour A).toFinset.card ≤ (greedyFullTour A).length :=
    List.toFinset_card_le _
  have hc3 : (greedyFullTour A).length = g.tour.tree.size := by
    rw [← hmap, List.length_map, htv.1.2.2.size_eq_length]
  have := Finset.card_le_card hinj
  omega

/-- Helper: finish monotonicity of `g.front` from `GreedyETT.Rep`. -/
theorem GreedyETT.Rep.front_finish_mono {A : Finset (Interval α)} {g : GreedyETT α}
    (hr : g.Rep A) :
    ∀ a ∈ g.front.elements, ∀ b ∈ g.front.elements, a < b → a.val.finish < b.val.finish := by
  intro a ha b hb hlt
  rw [hr.2.2.1, Finset.mem_image] at ha hb
  obtain ⟨I, hIA, rfl⟩ := ha
  obtain ⟨J, hJA, rfl⟩ := hb
  have heq := activeSet_order_equiv (hr.1 ▸ hIA) (hr.1 ▸ hJA)
  exact heq.2.2.mp (heq.1.mpr (heq.2.1.mp hlt))

/-- Helper: on a monotonic active `g.Rep A`, `I < J ↔ StartOrd.mk I < StartOrd.mk J`. -/
theorem GreedyETT.Rep.order_iff {A : Finset (Interval α)} {g : GreedyETT α} (hr : g.Rep A)
    {I J : Interval α} (hI : I ∈ A) (hJ : J ∈ A) :
    I < J ↔ StartOrd.mk I < StartOrd.mk J := by
  have heq := activeSet_order_equiv (hr.1 ▸ hI) (hr.1 ▸ hJ)
  exact heq.1.trans heq.2.1.symm

/-- Helper: map `Prod.snd` of `l[idx]? = some (id, t)` gives `(l.map Prod.snd)[idx]? = some t`. -/
theorem getElem?_map_snd {l : List (ℕ × EttToken α)} {idx id : ℕ} {t : EttToken α}
    (h : l[idx]? = some (id, t)) : (l.map Prod.snd)[idx]? = some t := by
  rw [List.getElem?_map, h]; rfl

/-- Helper: prefix sum with `liftWeight ettDelta` equals prefix sum of `map Prod.snd` with
`ettDelta`. -/
private theorem sum_liftWeight_eq (l : List (ℕ × EttToken α)) (k : ℕ) :
    ((l.take k).map (liftWeight ettDelta)).sum =
      (((l.map Prod.snd).take k).map ettDelta).sum := by
  rw [← List.map_take, List.map_map]; rfl

/-! ### Read-Only `O(log² nextId)` Queries on `GreedyETT` -/

/-- Query `(pre(I), post(I))` in `greedyFullTour A` in `O(log² nextId)` visits. -/
@[expose] def GreedyETT.prePostWithCost (I : Interval α) (g : GreedyETT α) :
    Option (ℕ × ℕ) × ℕ :=
  let f := g.ids.findWithCost I
  match f.1 with
  | none => (none, f.2)
  | some (eId, xId) =>
    let r1 := g.tour.rankAndPrefWithCost eId
    let r2 := g.tour.rankAndPrefWithCost xId
    match r1.1, r2.1 with
    | some (preIdx, _), some (postIdx, _) => (some (preIdx, postIdx), f.2 + r1.2 + r2.2)
    | _, _ => (none, f.2 + r1.2 + r2.2)

private theorem ett_log_prod_le {sz nid : ℕ} (h : sz ≤ nid) :
    (2 * Nat.log 2 (sz + 1) + 1) * (2 * Nat.log 2 (nid + 1) + 1) ≤
      4 * (Nat.log 2 (nid + 2) + 1) ^ 2 := by
  have hlog1 : Nat.log 2 (sz + 1) ≤ Nat.log 2 (nid + 2) := Nat.log_mono_right (by omega)
  have hlog2 : Nat.log 2 (nid + 1) ≤ Nat.log 2 (nid + 2) := Nat.log_mono_right (by omega)
  have ha : 2 * Nat.log 2 (sz + 1) + 1 ≤ 2 * (Nat.log 2 (nid + 2) + 1) := by omega
  have hb : 2 * Nat.log 2 (nid + 1) + 1 ≤ 2 * (Nat.log 2 (nid + 2) + 1) := by omega
  have hm := Nat.mul_le_mul ha hb
  nlinarith only [hm]

private theorem ett_find_bounds {A : Finset (Interval α)} {g : GreedyETT α}
    (hr : g.Rep A) (I : Interval α) :
    (g.ids.findWithCost I).2 ≤ g.ids.cachedHeight + 1 ∧
    g.ids.cachedHeight ≤ 2 * Nat.log 2 (g.tour.nextId + 2) ∧
    g.tour.tree.size ≤ g.tour.nextId := by
  have ⟨_, _, _, _, _, hids_v, hids_card, _⟩ := hr
  exact ⟨(AVLMap.findWithCost_spec I hids_v).2.2,
    hids_v.cachedHeight_le_two_mul_log.trans
      (Nat.mul_le_mul_left 2 (Nat.log_mono_right (by omega))),
    hr.size_le_nextId⟩

/-- Exact specification and `O(log² nextId)` bound for `GreedyETT.prePostWithCost`. -/
theorem GreedyETT.prePostWithCost_spec {A : Finset (Interval α)} {g : GreedyETT α}
    (hr : g.Rep A) {I : Interval α} (hIA : I ∈ A) :
    let res := g.prePostWithCost I
    ∃ pre post,
      res.1 = some (pre, post) ∧
      (greedyFullTour A)[pre]? = some (.enter I) ∧
      (greedyFullTour A)[post]? = some (.exit I) ∧
      pre < post ∧
      res.2 ≤ 20 * (Nat.log 2 (g.tour.nextId + 2) + 1) ^ 2 := by
  have ⟨_, _, _, htv, hmap, hids_v, hids_card, hids_mem⟩ := hr
  obtain ⟨eId, xId, hfind, he_mem, hx_mem⟩ := hids_mem I hIA
  obtain ⟨pre, pref1, hr1, _, hget1, _, hc1⟩ := g.tour.rankAndPrefWithCost_spec htv he_mem
  obtain ⟨post, pref2, hr2, _, hget2, _, hc2⟩ := g.tour.rankAndPrefWithCost_spec htv hx_mem
  have hpre : (greedyFullTour A)[pre]? = some (.enter I) := hmap ▸ getElem?_map_snd hget1
  have hpost : (greedyFullTour A)[post]? = some (.exit I) := hmap ▸ getElem?_map_snd hget2
  have hlt := (greedyFullTour_enter_exit_spec hIA hpre hpost).2.1
  obtain ⟨hfc, hih, hsz⟩ := ett_find_bounds hr I
  have hsq := ett_log_prod_le hsz
  refine ⟨pre, post, ?_, hpre, hpost, hlt, ?_⟩
  · simp only [GreedyETT.prePostWithCost, hfind, hr1, hr2]
  · simp only [GreedyETT.prePostWithCost, hfind, hr1, hr2]
    have hL : 1 ≤ Nat.log 2 (g.tour.nextId + 2) + 1 := by omega
    have hLsq : Nat.log 2 (g.tour.nextId + 2) + 1 ≤ (Nat.log 2 (g.tour.nextId + 2) + 1) ^ 2 := by
      nlinarith only [hL]
    nlinarith only [hfc, hih, hc1, hc2, hsq, hLsq]

/-- Query `greedyDepth A I` in `O(log² nextId)` visits. -/
@[expose] def GreedyETT.depthWithCost (I : Interval α) (g : GreedyETT α) : Option ℕ × ℕ :=
  let f := g.ids.findWithCost I
  match f.1 with
  | none => (none, f.2)
  | some (eId, _) =>
    let r1 := g.tour.rankAndPrefWithCost eId
    match r1.1 with
    | some (_, prefSum) => (some (prefSum + 1).toNat, f.2 + r1.2)
    | none => (none, f.2 + r1.2)

/-- Exact specification and `O(log² nextId)` bound for `GreedyETT.depthWithCost`. -/
theorem GreedyETT.depthWithCost_spec {A : Finset (Interval α)} {g : GreedyETT α}
    (hr : g.Rep A) {I : Interval α} (hIA : I ∈ A) :
    let res := g.depthWithCost I
    res.1 = some (greedyDepth A I) ∧
    res.2 ≤ 12 * (Nat.log 2 (g.tour.nextId + 2) + 1) ^ 2 := by
  have ⟨_, _, _, htv, hmap, hids_v, hids_card, hids_mem⟩ := hr
  obtain ⟨eId, xId, hfind, he_mem, hx_mem⟩ := hids_mem I hIA
  obtain ⟨pre, pref1, hr1, _, hget1, hpref1, hc1⟩ := g.tour.rankAndPrefWithCost_spec htv he_mem
  obtain ⟨post, _, _, _, hget2, _, _⟩ := g.tour.rankAndPrefWithCost_spec htv hx_mem
  have hpre : (greedyFullTour A)[pre]? = some (.enter I) := hmap ▸ getElem?_map_snd hget1
  have hpost : (greedyFullTour A)[post]? = some (.exit I) := hmap ▸ getElem?_map_snd hget2
  have hsum := (greedyFullTour_enter_exit_spec hIA hpre hpost).1
  have hpref_eq : pref1 = (greedyDepth A I : ℤ) - 1 := by
    rw [hpref1, sum_liftWeight_eq, hmap, hsum]
  have htoNat : (pref1 + 1).toNat = greedyDepth A I := by rw [hpref_eq]; omega
  obtain ⟨hfc, hih, hsz⟩ := ett_find_bounds hr I
  have hsq := ett_log_prod_le hsz
  refine ⟨?_, ?_⟩
  · simp only [GreedyETT.depthWithCost, hfind, hr1, htoNat]
  · simp only [GreedyETT.depthWithCost, hfind, hr1]
    have hL : 1 ≤ Nat.log 2 (g.tour.nextId + 2) + 1 := by omega
    have hLsq : Nat.log 2 (g.tour.nextId + 2) + 1 ≤ (Nat.log 2 (g.tour.nextId + 2) + 1) ^ 2 := by
      nlinarith only [hL]
    nlinarith only [hfc, hih, hc1, hsq, hLsq]

/-- Level-ancestor query on `GreedyETT`: given `I ∈ A` and target depth `d'`
(`1 ≤ d' ≤ greedyDepth A I`), returns the unique ancestor `Anc ∈ greedyChain A I` at depth `d'`
in `O(log² nextId)` visits. -/
@[expose] def GreedyETT.levelAncestorWithCost (I : Interval α) (d' : ℕ) (g : GreedyETT α) :
    Option (Interval α) × ℕ :=
  let f := g.ids.findWithCost I
  match f.1 with
  | none => (none, f.2)
  | some (eId, _) =>
    let r1 := g.tour.rankAndPrefWithCost eId
    match r1.1 with
    | none => (none, f.2 + r1.2)
    | some (preIdx, _) =>
      let sp := SeqAVL.splitAtWithCost (liftWeight ettDelta) preIdx g.tour.tree
      let fl := SeqAVL.findLastPrefixLeWithCost (liftWeight ettDelta) ((d' : ℤ) - 1) sp.1
      let gt := SeqAVL.getAtWithCost fl.1 g.tour.tree
      let ans := match gt.1 with
        | some (_, .enter Anc) => some Anc
        | _ => none
      (ans, f.2 + r1.2 + sp.2.2 + fl.2 + gt.2)

/-- Exact specification and `O(log² nextId)` bound for `GreedyETT.levelAncestorWithCost`. -/
theorem GreedyETT.levelAncestorWithCost_spec {A : Finset (Interval α)} {g : GreedyETT α}
    (hr : g.Rep A) {I : Interval α} (hIA : I ∈ A) {d' : ℕ}
    (hd1 : 1 ≤ d') (hdle : d' ≤ greedyDepth A I) :
    let res := g.levelAncestorWithCost I d'
    ∃ Anc ∈ A,
      res.1 = some Anc ∧
      Anc ∈ greedyChain A I ∧
      greedyDepth A Anc = d' ∧
      res.2 ≤ 35 * (Nat.log 2 (g.tour.nextId + 2) + 1) ^ 2 := by
  have ⟨_, _, _, htv, hmap, hids_v, hids_card, hids_mem⟩ := hr
  obtain ⟨eId, _, hfind, he_mem, _⟩ := hids_mem I hIA
  obtain ⟨pre, _, hr1, hpre_lt, hget1, _, hc1⟩ := g.tour.rankAndPrefWithCost_spec htv he_mem
  have hpre : (greedyFullTour A)[pre]? = some (.enter I) := hmap ▸ getElem?_map_snd hget1
  obtain ⟨Anc, hAncA, hAnc_ch, hAnc_d⟩ := exists_ancestor_at_depth hIA hd1 hdle
  obtain ⟨ancEId, _, _, hanc_mem, _⟩ := hids_mem Anc hAncA
  obtain ⟨preAnc, _, _, _, hgetA, _, _⟩ := g.tour.rankAndPrefWithCost_spec htv hanc_mem
  have hpreAnc : (greedyFullTour A)[preAnc]? = some (.enter Anc) := hmap ▸ getElem?_map_snd hgetA
  obtain ⟨hle_pre, hsum_anc, hgt_anc⟩ := greedyFullTour_levelAncestor hIA hAncA hAnc_ch hpre hpreAnc
  rw [hAnc_d] at hsum_anc hgt_anc
  set sp := SeqAVL.splitAtWithCost (liftWeight ettDelta) pre g.tour.tree
  obtain ⟨hsp1v, _, hsp1_tl, _, hsp_c⟩ := SeqAVL.splitAtWithCost_spec htv.1 pre
  have hsp1_sz : sp.1.size = pre := by
    rw [hsp1v.2.2.size_eq_length, hsp1_tl, List.length_take, ← htv.1.2.2.size_eq_length]
    omega
  have hfeas : sp.1.minPref ≤ (d' : ℤ) - 1 := by
    have hmp_nonpos : ∀ (u : SeqAVL (ℕ × EttToken α)),
        SeqAVL.AugConsistent (liftWeight ettDelta) u → u.minPref ≤ 0 := by
      intro u hu
      induction u with
      | nil => exact le_rfl
      | node _ _ _ _ _ l _ ihl _ =>
        rw [SeqAVL.minPref_node, hu.2.2.1]
        exact min_le_of_left_le (ihl hu.2.2.2.1)
    have h0 := hmp_nonpos sp.1 hsp1v.2.2
    omega
  set fl := SeqAVL.findLastPrefixLeWithCost (liftWeight ettDelta) ((d' : ℤ) - 1) sp.1
  obtain ⟨hfl_le, hfl_sum, hfl_max, hfl_c⟩ := SeqAVL.findLastPrefixLeWithCost_spec hsp1v hfeas
  have htake_sp1 : ∀ j ≤ pre, sp.1.toList.take j = g.tour.tree.toList.take j := fun j hj => by
    rw [hsp1_tl, List.take_take, Nat.min_eq_left hj]
  have hfl_eq : fl.1 = preAnc := by
    have hfl_le' : fl.1 ≤ sp.1.size := hfl_le
    apply le_antisymm
    · by_contra hgt
      have hgt' : preAnc < fl.1 := lt_of_not_ge hgt
      have hfl_le_pre : fl.1 ≤ pre := by omega
      have h1 := hgt_anc fl.1 hgt' hfl_le_pre
      have hfl_sum' : ((sp.1.toList.take fl.1).map (liftWeight ettDelta)).sum ≤
        (d' : ℤ) - 1 := hfl_sum
      rw [htake_sp1 fl.1 hfl_le_pre, sum_liftWeight_eq, hmap] at hfl_sum'
      omega
    · by_contra hlt
      have hlt' : fl.1 < preAnc := lt_of_not_ge hlt
      have h1 := hfl_max preAnc (by change preAnc ≤ sp.1.size; omega) hlt'
      change (d' : ℤ) - 1 < ((sp.1.toList.take preAnc).map (liftWeight ettDelta)).sum at h1
      rw [htake_sp1 preAnc hle_pre, sum_liftWeight_eq, hmap] at h1
      omega
  set gt := SeqAVL.getAtWithCost fl.1 g.tour.tree
  obtain ⟨hgt_eq, hgt_c⟩ := SeqAVL.getAtWithCost_spec htv.1 fl.1
  have hgt_val : gt.1 = some (ancEId, EttToken.enter Anc) := by
    rw [hgt_eq, hfl_eq, hgetA]
  obtain ⟨hfc, hih, hsz⟩ := ett_find_bounds hr I
  have hth : g.tour.tree.cachedHeight ≤ 2 * Nat.log 2 (g.tour.nextId + 2) :=
    htv.1.cachedHeight_le_two_mul_log.trans
      (Nat.mul_le_mul_left 2 (Nat.log_mono_right (by omega)))
  have hsp1h : sp.1.cachedHeight ≤ 2 * Nat.log 2 (g.tour.nextId + 2) :=
    hsp1v.cachedHeight_le_two_mul_log.trans
      (Nat.mul_le_mul_left 2 (Nat.log_mono_right (by change sp.1.size + 1 ≤ _; omega)))
  have hsq := ett_log_prod_le hsz
  refine ⟨Anc, hAncA, ?_, hAnc_ch, hAnc_d, ?_⟩
  · simp only [GreedyETT.levelAncestorWithCost, hfind, hr1]
    change (match gt.1 with | some (_, .enter Anc) => some Anc | _ => none) = some Anc
    rw [hgt_val]
  · simp only [GreedyETT.levelAncestorWithCost, hfind, hr1]
    change (g.ids.findWithCost I).2 + (g.tour.rankAndPrefWithCost eId).2 +
      sp.2.2 + fl.2 + gt.2 ≤ 35 * (Nat.log 2 (g.tour.nextId + 2) + 1) ^ 2
    have hL : 1 ≤ Nat.log 2 (g.tour.nextId + 2) + 1 := by omega
    have hLsq : Nat.log 2 (g.tour.nextId + 2) + 1 ≤ (Nat.log 2 (g.tour.nextId + 2) + 1) ^ 2 := by
      nlinarith only [hL]
    nlinarith only [hfc, hih, hc1, hsp_c, hth, hfl_c, hsp1h, hgt_c, hsq, hLsq]

/-- Root-ancestor (`exit(I)`) query on `GreedyETT`: level ancestor at depth `1` (the last interval
on `greedyChain A I`, having `leftmostCompatible A R = none`). -/
@[expose] def GreedyETT.exitWithCost (I : Interval α) (g : GreedyETT α) :
    Option (Interval α) × ℕ :=
  g.levelAncestorWithCost I 1

/-- Exact specification of `GreedyETT.exitWithCost`. -/
theorem GreedyETT.exitWithCost_spec {A : Finset (Interval α)} {g : GreedyETT α}
    (hr : g.Rep A) {I : Interval α} (hIA : I ∈ A) :
    let res := g.exitWithCost I
    ∃ R ∈ A,
      res.1 = some R ∧
      R ∈ greedyChain A I ∧
      leftmostCompatible A R = none ∧
      res.2 ≤ 35 * (Nat.log 2 (g.tour.nextId + 2) + 1) ^ 2 := by
  have hd_pos : 1 ≤ greedyDepth A I := one_le_greedyDepth A I
  obtain ⟨R, hRA, hres, hRch, hRd, hcost⟩ := g.levelAncestorWithCost_spec hr hIA le_rfl hd_pos
  have hlc : leftmostCompatible A R = none := by
    cases h : leftmostCompatible A R with
    | none => rfl
    | some J =>
      have h1 := greedyDepth_of_some h
      have h2 : 1 ≤ greedyDepth A J := one_le_greedyDepth A J
      omega
  exact ⟨R, hRA, hres, hRch, hlc, hcost⟩

/-- Query `greedyIS A` (the optimal 1-machine schedule size) in `O(log² nextId)` visits. -/
@[expose] def GreedyETT.queryOptWithCost (g : GreedyETT α) : ℕ × ℕ :=
  let m := avlMinWithCost g.front
  match m.1 with
  | none => (0, m.2)
  | some s =>
    let d := g.depthWithCost s.val
    (d.1.getD 0, m.2 + d.2)

/-- Exact specification and `O(log² nextId)` bound for `GreedyETT.queryOptWithCost`. -/
theorem GreedyETT.queryOptWithCost_spec {A : Finset (Interval α)} {g : GreedyETT α}
    (hr : g.Rep A) :
    let res := g.queryOptWithCost
    res.1 = (greedyIS A).length ∧
    res.2 ≤ 15 * (Nat.log 2 (g.tour.nextId + 2) + 1) ^ 2 := by
  have ⟨hmono, hfv, hfel, _, _, _, _, _⟩ := hr
  obtain ⟨hnone, hsome, hmc⟩ := avlMinWithCost_spec hfv
  have hfh : g.front.cachedHeight ≤ 2 * Nat.log 2 (g.tour.nextId + 2) := by
    have h1 := avl_cachedHeight_le_two_mul_log hfv
    have h2 : g.front.elements.card ≤ g.tour.nextId := by
      rw [hfel, Finset.card_image_of_injective _ (fun _ _ h => by cases h; rfl)]
      exact hr.card_le_nextId
    exact h1.trans (Nat.mul_le_mul_left 2 (Nat.log_mono_right (by omega)))
  cases hm : (avlMinWithCost g.front).1 with
  | none =>
    have hemp : A = ∅ := by
      have h0 := hnone.mp hm
      rw [hfel] at h0
      exact Finset.image_eq_empty.mp h0
    subst hemp
    refine ⟨by simp [GreedyETT.queryOptWithCost, hm, greedyIS_empty], ?_⟩
    simp only [GreedyETT.queryOptWithCost, hm]
    have hL : 1 ≤ Nat.log 2 (g.tour.nextId + 2) + 1 := by omega
    have hLsq : Nat.log 2 (g.tour.nextId + 2) + 1 ≤ (Nat.log 2 (g.tour.nextId + 2) + 1) ^ 2 := by
      nlinarith only [hL]
    nlinarith only [hmc, hfh, hLsq]
  | some s =>
    obtain ⟨hs_el, hs_min⟩ := hsome s hm
    rw [hfel, Finset.mem_image] at hs_el
    obtain ⟨I₀, hI₀A, hseq⟩ := hs_el
    subst hseq
    have hearl : earliestInterval A = some I₀ := by
      cases h : earliestInterval A with
      | none => exact absurd hI₀A (by rw [earliestInterval_eq_none_iff.mp h]; simp)
      | some J =>
        congr 1
        apply le_antisymm (earliestInterval_le h hI₀A)
        have hJA := earliestInterval_mem h
        have hle := hs_min ⟨J⟩ (hfel ▸ Finset.mem_image.mpr ⟨J, hJA, rfl⟩)
        rcases eq_or_lt_of_le hle with heq | hlt
        · cases heq; exact le_rfl
        · exact le_of_lt ((hr.order_iff hI₀A hJA).mpr hlt)
    obtain ⟨hd_eq, hd_cost⟩ := g.depthWithCost_spec hr hI₀A
    refine ⟨?_, ?_⟩
    · simp only [GreedyETT.queryOptWithCost, hm, hd_eq, Option.getD_some,
        greedyIS_of_some hearl, greedyDepth_eq_length]
    · simp only [GreedyETT.queryOptWithCost, hm]
      have hL : 1 ≤ Nat.log 2 (g.tour.nextId + 2) + 1 := by omega
      have hLsq : Nat.log 2 (g.tour.nextId + 2) + 1 ≤ (Nat.log 2 (g.tour.nextId + 2) + 1) ^ 2 := by
        nlinarith only [hL]
      nlinarith only [hmc, hfh, hd_cost, hLsq]

/-! ### Atomic Deletion (`ettEraseActiveWithCost`) -/

private theorem activeSucc_eq_none_iff {S : Finset (Interval α)} {I : Interval α} :
    activeSucc S I = none ↔ ∀ J ∈ activeSet S, ¬ I < J := by
  rw [activeSucc_eq_earliestInterval, earliestInterval_eq_none_iff, Finset.filter_eq_empty_iff]

private theorem activeSucc_eq_some_iff {S : Finset (Interval α)} {I K : Interval α} :
    activeSucc S I = some K ↔
      K ∈ activeSet S ∧ I < K ∧ ∀ J ∈ activeSet S, I < J → K ≤ J := by
  rw [activeSucc_eq_earliestInterval]
  constructor
  · intro h
    have hm := Finset.mem_filter.mp (earliestInterval_mem h)
    exact ⟨hm.1, hm.2, fun J hJa hIJ => earliestInterval_le h (Finset.mem_filter.mpr ⟨hJa, hIJ⟩)⟩
  · rintro ⟨hKa, hIK, hmin⟩
    cases h : earliestInterval ((activeSet S).filter (fun J => I < J)) with
    | none =>
      have hemp := earliestInterval_eq_none_iff.mp h
      exact absurd (Finset.mem_filter.mpr ⟨hKa, hIK⟩) (by rw [hemp]; simp)
    | some K' =>
      have hm := Finset.mem_filter.mp (earliestInterval_mem h)
      have h1 : K' ≤ K := earliestInterval_le h (Finset.mem_filter.mpr ⟨hKa, hIK⟩)
      have h2 : K ≤ K' := hmin K' hm.1 hm.2
      rw [le_antisymm h1 h2]

private theorem mem_five_split_iff {β : Type} {xs A B C : List β} {e x : β}
    (hnd : xs.Nodup) (h : xs = A ++ [e] ++ B ++ [x] ++ C) (p : β) :
    p ∈ (A ++ C) ++ B ↔ p ∈ xs ∧ p ≠ e ∧ p ≠ x := by
  have h1 : xs = A ++ e :: (B ++ x :: C) := by rw [h]; simp [List.append_assoc]
  rw [h1] at hnd ⊢
  rw [List.nodup_append, List.nodup_cons, List.nodup_append, List.nodup_cons] at hnd
  obtain ⟨_, ⟨he_not, _, ⟨hx_not, _⟩, hBxC⟩, hA_rest⟩ := hnd
  constructor
  · intro hp
    simp only [List.mem_append] at hp
    refine ⟨?_, ?_, ?_⟩
    · simp only [List.mem_append, List.mem_cons]; tauto
    · rintro rfl
      rcases hp with (hA | hC) | hB
      · exact hA_rest p hA p (List.mem_cons_self ..) rfl
      · exact he_not (List.mem_append_right _ (List.mem_cons_of_mem _ hC))
      · exact he_not (List.mem_append_left _ hB)
    · rintro rfl
      rcases hp with (hA | hC) | hB
      · exact hA_rest p hA p
          (List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_cons_self ..))) rfl
      · exact hx_not hC
      · exact hBxC p hB p (List.mem_cons_self ..) rfl
  · rintro ⟨hp, hpe, hpx⟩
    simp only [List.mem_append, List.mem_cons] at hp ⊢
    tauto

private theorem mem_rearrange_take_drop {β : Type} (A B C : List β) (k : ℕ) (p : β) :
    p ∈ (A.take k ++ B ++ A.drop k) ++ C ↔ p ∈ (A ++ C) ++ B := by
  have hA : A = A.take k ++ A.drop k := (List.take_append_drop k A).symm
  conv_rhs => rw [hA]
  simp only [List.mem_append]
  tauto

private theorem mem_rearrange_take_drop_right {β : Type} (A B C : List β) (k : ℕ) (p : β) :
    p ∈ A ++ (C.take k ++ B ++ C.drop k) ↔ p ∈ (A ++ C) ++ B := by
  have hC : C = C.take k ++ C.drop k := (List.take_append_drop k C).symm
  conv_rhs => rw [hC]
  simp only [List.mem_append]
  tauto

/-- Helper: `avlSuccWithCost ⟨I⟩ g.front` equals `activeSucc A I` on `g.Rep A`. -/
private theorem avlSucc_eq_activeSucc {A : Finset (Interval α)} {g : GreedyETT α}
    (hr : g.Rep A) {I : Interval α} (hIA : I ∈ A) :
    (avlSuccWithCost ⟨I⟩ g.front).1.map StartOrd.val = activeSucc A I := by
  have ⟨hmono, hfv, hfel, _, _, _, _, _⟩ := hr
  obtain ⟨hnone, hsome, _⟩ := avlSuccWithCost_spec ⟨I⟩ hfv
  cases hres : (avlSuccWithCost ⟨I⟩ g.front).1 with
  | none =>
    simp only [Option.map_none]
    symm
    rw [activeSucc_eq_none_iff]
    intro J hJa hIJ
    have hJA : J ∈ A := hmono ▸ hJa
    exact not_le_of_gt ((hr.order_iff hIA hJA).mp hIJ)
      (hnone hres ⟨J⟩ (hfel ▸ Finset.mem_image.mpr ⟨J, hJA, rfl⟩))
  | some s =>
    simp only [Option.map_some]
    obtain ⟨hs_el, hs_gt, hs_min⟩ := hsome s hres
    rw [hfel, Finset.mem_image] at hs_el
    obtain ⟨S, hSA, hseq⟩ := hs_el
    subst hseq
    symm
    rw [activeSucc_eq_some_iff]
    refine ⟨by rw [hmono]; exact hSA, (hr.order_iff hIA hSA).mpr hs_gt, fun J hJa hIJ => ?_⟩
    have hJA : J ∈ A := hmono ▸ hJa
    have hle := hs_min ⟨J⟩ (hfel ▸ Finset.mem_image.mpr ⟨J, hJA, rfl⟩)
      ((hr.order_iff hIA hJA).mp hIJ)
    rcases eq_or_lt_of_le hle with heq | hlt
    · cases heq; exact le_rfl
    · exact le_of_lt ((hr.order_iff hSA hJA).mpr hlt)

/-- Helper: splice algebraic identity for moving a middle slice `[lo, hi)` of `xs` and then erasing
two adjacent tokens. -/
private theorem slice_of_decomp {β : Type} (xs L₁ C L₂ : List β) (e x : β)
    (h : xs = L₁ ++ [e] ++ C ++ [x] ++ L₂) :
    (xs.take (L₁.length + 1 + C.length)).take (L₁.length + 1) = L₁ ++ [e] ∧
    (xs.take (L₁.length + 1 + C.length)).drop (L₁.length + 1) = C ∧
    xs.drop (L₁.length + 1 + C.length) = x :: L₂ := by
  have h1 : xs = (L₁ ++ [e] ++ C) ++ (x :: L₂) := by rw [h]; simp [List.append_assoc]
  have hlen1 : (L₁ ++ [e] ++ C).length = L₁.length + 1 + C.length := by simp; omega
  have htake1 : xs.take (L₁.length + 1 + C.length) = L₁ ++ [e] ++ C := by
    rw [h1, ← hlen1, List.take_left]
  have hdrop1 : xs.drop (L₁.length + 1 + C.length) = x :: L₂ := by
    rw [h1, ← hlen1, List.drop_left]
  have hlen2 : (L₁ ++ [e]).length = L₁.length + 1 := by simp
  refine ⟨?_, ?_, hdrop1⟩
  · rw [htake1, ← hlen2, List.take_left]
  · rw [htake1, ← hlen2, List.drop_left]

/-- Helper: erasing `[k, k+2)` from `A ++ [e, x] ++ B` where `k = A.length` yields `A ++ B`. -/
private theorem erase_pair_at {β : Type} (A B : List β) (e x : β) :
    ((A ++ [e, x] ++ B).take (A.length + 2)).take A.length ++
      (A ++ [e, x] ++ B).drop (A.length + 2) = A ++ B := by
  have h1 : A ++ [e, x] ++ B = (A ++ [e, x]) ++ B := by simp [List.append_assoc]
  have hlen : (A ++ [e, x]).length = A.length + 2 := by simp
  rw [h1, ← hlen, List.take_left, List.drop_left, List.take_left]

/-- Atomically remove an active interval `I ∈ A` from `GreedyETT` (splicing its children to
`activeSucc A I` or root) in `O(log² nextId)` worst-case visits. -/
@[expose] def GreedyETT.ettEraseActiveWithCost (I : Interval α) (g : GreedyETT α) :
    GreedyETT α × ℕ :=
  let fI := g.ids.findWithCost I
  match fI.1 with
  | none => (g, fI.2)
  | some (eId, xId) =>
    let rPre := g.tour.rankAndPrefWithCost eId
    let rPost := g.tour.rankAndPrefWithCost xId
    match rPre.1, rPost.1 with
    | some (preI, _), some (postI, _) =>
      let su := avlSuccWithCost ⟨I⟩ g.front
      let cLen := postI - (preI + 1)
      let (dest, cSucc) := match su.1 with
        | none => (0, 0)
        | some s =>
          let fS := g.ids.findWithCost s.val
          match fS.1 with
          | none => (0, fS.2)
          | some (sEId, _) =>
            let rS := g.tour.rankAndPrefWithCost sEId
            match rS.1 with
            | none => (0, fS.2 + rS.2)
            | some (preS, _) =>
              let d := if preS < preI then preS + 1 else preS + 1 - cLen
              (d, fS.2 + rS.2)
      let mv := g.tour.moveRangeM ettDelta (preI + 1) postI dest
      let rPre2 := mv.1.rankAndPrefWithCost eId
      match rPre2.1 with
      | none => (g, fI.2 + rPre.2 + rPost.2 + su.2 + cSucc + mv.2 + rPre2.2)
      | some (preI2, _) =>
        let er := mv.1.eraseRangeM ettDelta preI2 (preI2 + 2)
        let f' := AVLTree.erase ⟨I⟩ g.front
        let cF := AVLTree.eraseVisits ⟨I⟩ g.front + 1
        (⟨f', er.1, g.ids⟩,
          fI.2 + rPre.2 + rPost.2 + su.2 + cSucc + mv.2 + rPre2.2 + er.2 + cF)
    | _, _ => (g, fI.2 + rPre.2 + rPost.2)

/-- Exact specification and `O(log² nextId)` worst-case bound for
`GreedyETT.ettEraseActiveWithCost`. Note that `nextId` is preserved unchanged! -/
theorem GreedyETT.ettEraseActiveWithCost_spec {A : Finset (Interval α)} {g : GreedyETT α}
    (hr : g.Rep A) {I : Interval α} (hIA : I ∈ A) :
    let res := g.ettEraseActiveWithCost I
    res.1.Rep (A.erase I) ∧
    res.1.tour.nextId = g.tour.nextId ∧
    res.2 ≤ 2600 * (Nat.log 2 (g.tour.nextId + 2) + 1) ^ 2 := by
  have ⟨hmono, hfv, hfel, htv, hmap, hids_v, hids_card, hids_mem⟩ := hr
  have hmono' : activeSet (A.erase I) = A.erase I := by
    ext J
    constructor
    · exact fun h => activeSet_subset _ h
    · intro hJ
      obtain ⟨hJI, hJA⟩ := Finset.mem_erase.mp hJ
      exact activeSet_subset_erase (by rw [hmono]; exact hJA) hJI
  obtain ⟨eId, xId, hfI, he_mem, hx_mem⟩ := hids_mem I hIA
  obtain ⟨preI, _, hrPre, hpreI_lt, hgetPre, _, hcPre⟩ := g.tour.rankAndPrefWithCost_spec htv he_mem
  obtain ⟨postI, _, hrPost, hpostI_lt, hgetPost, _, hcPost⟩ :=
    g.tour.rankAndPrefWithCost_spec htv hx_mem
  have hpreI_tok : (greedyFullTour A)[preI]? = some (.enter I) := hmap ▸ getElem?_map_snd hgetPre
  have hpostI_tok : (greedyFullTour A)[postI]? = some (.exit I) := hmap ▸ getElem?_map_snd hgetPost
  obtain ⟨L₁, L₂, hdecI, hA'_spec⟩ := greedyFullTour_erase_spec hmono hIA
  set C_tour := (greedyChildren A I).flatMap (greedySubtreeTour A)
  have hpre_eq : preI = L₁.length := by
    apply idx_unique_of_nodup (greedyFullTour_nodup A) hpreI_tok
    rw [hdecI, List.append_assoc, List.append_assoc, List.append_assoc,
      List.getElem?_append_right le_rfl]
    simp
  have hpost_eq : postI = L₁.length + 1 + C_tour.length := by
    apply idx_unique_of_nodup (greedyFullTour_nodup A) hpostI_tok
    have h1 : greedyFullTour A = (L₁ ++ [.enter I] ++ C_tour) ++ ([.exit I] ++ L₂) := by
      rw [hdecI]; simp [List.append_assoc]
    rw [h1, List.getElem?_append_right (by simp; omega)]
    have hsub : L₁.length + 1 + C_tour.length -
        (L₁ ++ [EttToken.enter I] ++ C_tour).length = 0 := by
      simp; omega
    rw [hsub]; rfl
  have hcLen : postI - (preI + 1) = C_tour.length := by omega
  have htot_len : g.tour.tree.toList.length = L₁.length + 1 + C_tour.length + 1 + L₂.length := by
    have := congrArg List.length hmap
    rw [List.length_map, hdecI] at this
    simp only [List.length_append, List.length_singleton] at this
    omega
  -- Split the tagged list `g.tour.tree.toList` into matching 5 pieces.
  set xs := g.tour.tree.toList
  have hxs_pref : (xs.take postI).take (preI + 1) = xs.take preI ++ [(eId, .enter I)] := by
    rw [List.take_take, Nat.min_eq_left (by omega), List.take_add_one, hgetPre]; simp
  have hxs_mid_map : ((xs.take postI).drop (preI + 1)).map Prod.snd = C_tour := by
    rw [List.map_drop, List.map_take, hmap, hpre_eq, hpost_eq]
    exact (slice_of_decomp (greedyFullTour A) L₁ C_tour L₂ (.enter I) (.exit I) hdecI).2.1
  have hxs_rem_map : ((xs.take postI).take (preI + 1) ++ xs.drop postI).map Prod.snd =
      L₁ ++ [.enter I, .exit I] ++ L₂ := by
    rw [List.map_append, List.map_take, List.map_take, List.map_drop, hmap, hpre_eq, hpost_eq]
    have hs := slice_of_decomp (greedyFullTour A) L₁ C_tour L₂ (.enter I) (.exit I) hdecI
    rw [hs.1, hs.2.2]; simp [List.append_assoc]
  have hpostI_lt' : postI < xs.length := by rwa [← htv.1.2.2.size_eq_length]
  have hxs_drop_post : xs.drop postI = (xId, .exit I) :: xs.drop (postI + 1) := by
    rw [← List.cons_getElem_drop_succ (h := hpostI_lt')]
    have : xs[postI] = (xId, .exit I) := Option.some.inj (by
      rw [← List.getElem?_eq_getElem hpostI_lt']; exact hgetPost)
    rw [this]
  have hxs_rem : (xs.take postI).take (preI + 1) ++ xs.drop postI =
      xs.take preI ++ [(eId, EttToken.enter I), (xId, EttToken.exit I)] ++ xs.drop (postI + 1) := by
    rw [hxs_pref, hxs_drop_post]; simp [List.append_assoc]
  -- Analyze `su = avlSuccWithCost ⟨I⟩ g.front` and compute `dest` + `cSucc` + post-move list.
  set su := avlSuccWithCost ⟨I⟩ g.front
  have hsu_eq : su.1.map StartOrd.val = activeSucc A I := avlSucc_eq_activeSucc hr hIA
  have hsu_cost := (avlSuccWithCost_spec ⟨I⟩ hfv).2.2
  have hfh : g.front.cachedHeight ≤ 2 * Nat.log 2 (g.tour.nextId + 2) := by
    have h1 := avl_cachedHeight_le_two_mul_log hfv
    have h2 : g.front.elements.card ≤ g.tour.nextId := by
      rw [hfel, Finset.card_image_of_injective _ (fun _ _ h => by cases h; rfl)]
      exact hr.card_le_nextId
    exact h1.trans (Nat.mul_le_mul_left 2 (Nat.log_mono_right (by omega)))
  have hih : g.ids.cachedHeight ≤ 2 * Nat.log 2 (g.tour.nextId + 2) :=
    hids_v.cachedHeight_le_two_mul_log.trans
      (Nat.mul_le_mul_left 2 (Nat.log_mono_right (by omega)))
  have hsz := hr.size_le_nextId
  have hlog1 : Nat.log 2 (g.tour.tree.size + 1) ≤ Nat.log 2 (g.tour.nextId + 2) :=
    Nat.log_mono_right (by omega)
  have hsq := ett_log_prod_le hsz
  -- Define `(dest, cSucc)` and prove the unified post-move specification.
  set dc : ℕ × ℕ := match su.1 with
    | none => (0, 0)
    | some s =>
      let fS := g.ids.findWithCost s.val
      match fS.1 with
      | none => (0, fS.2)
      | some (sEId, _) =>
        let rS := g.tour.rankAndPrefWithCost sEId
        match rS.1 with
        | none => (0, fS.2 + rS.2)
        | some (preS, _) =>
          let d := if preS < preI then preS + 1 else preS + 1 - (postI - (preI + 1))
          (d, fS.2 + rS.2)
  set mv := g.tour.moveRangeM ettDelta (preI + 1) postI dc.1
  obtain ⟨hmv_v, hmv_nid, hmv_tl, hmv_c⟩ := g.tour.moveRangeM_spec htv (preI + 1) postI dc.1
  -- Show `mv.1.tree.toList` has `(eId, .enter I)` and `(xId, .exit I)` adjacent, and deleting them
  -- produces `greedyFullTour (A.erase I)` (and keeps every other `(id, t)` present).
  have hmv_struct :
      dc.2 ≤ 12 * (Nat.log 2 (g.tour.nextId + 2) + 1) ^ 2 ∧
      ∃ P₁ P₂ : List (ℕ × EttToken α),
        mv.1.tree.toList = P₁ ++ [(eId, EttToken.enter I), (xId, EttToken.exit I)] ++ P₂ ∧
        (P₁ ++ P₂).map Prod.snd = greedyFullTour (A.erase I) ∧
        (∀ p, p ∈ P₁ ++ P₂ ↔ p ∈ xs ∧ p ≠ (eId, .enter I) ∧ p ≠ (xId, .exit I)) := by
    have hrem_mem_iff : ∀ p, p ∈ (xs.take preI ++ xs.drop (postI + 1)) ++
        (xs.take postI).drop (preI + 1) ↔ p ∈ xs ∧ p ≠ (eId, .enter I) ∧ p ≠ (xId, .exit I) := by
      have hxs_split : xs = xs.take preI ++ [(eId, EttToken.enter I)] ++
          (xs.take postI).drop (preI + 1) ++ [(xId, EttToken.exit I)] ++ xs.drop (postI + 1) := by
        have h1 : xs = (xs.take postI) ++ xs.drop postI := (List.take_append_drop postI xs).symm
        have h2 : xs.take postI = (xs.take postI).take (preI + 1) ++
            (xs.take postI).drop (preI + 1) := (List.take_append_drop (preI + 1) _).symm
        conv_lhs => rw [h1, h2, hxs_pref, hxs_drop_post]
        simp [List.append_assoc]
      exact mem_five_split_iff (List.Nodup.of_map Prod.fst htv.2.2.2.1) hxs_split
    cases hsu : su.1 with
    | none =>
      rw [hsu] at hsu_eq
      simp only [Option.map_none] at hsu_eq
      rw [← hsu_eq] at hA'_spec
      have hdc_eq : dc = (0, 0) := by simp only [dc, hsu]
      have hd0 : dc.1 = 0 := congrArg Prod.fst hdc_eq
      have hc0 : dc.2 = 0 := congrArg Prod.snd hdc_eq
      refine ⟨by omega, (xs.take postI).drop (preI + 1) ++ xs.take preI, xs.drop (postI + 1),
        ?_, ?_, ?_⟩
      · rw [hmv_tl, hd0, List.take_zero, List.drop_zero, List.nil_append]
        change (xs.take postI).drop (preI + 1) ++
            ((xs.take postI).take (preI + 1) ++ xs.drop postI) = _
        rw [hxs_rem]; simp [List.append_assoc]
      · rw [List.append_assoc, List.map_append, List.map_append, hxs_mid_map, hA'_spec]
        have h1 : (xs.take preI).map Prod.snd = L₁ := by
          rw [List.map_take, hmap, hpre_eq, hdecI, List.append_assoc, List.append_assoc,
            List.append_assoc, List.take_left]
        have h2 : (xs.drop (postI + 1)).map Prod.snd = L₂ := by
          rw [List.map_drop, hmap, hpost_eq]
          have hlen : (L₁ ++ [EttToken.enter I] ++ C_tour ++ [EttToken.exit I]).length =
              L₁.length + 1 + C_tour.length + 1 := by simp; omega
          rw [hdecI, ← hlen, List.drop_left]
        rw [h1, h2]
      · intro p; rw [← hrem_mem_iff p]; simp only [List.mem_append]; tauto
    | some s =>
      rw [hsu] at hsu_eq
      simp only [Option.map_some] at hsu_eq
      rw [← hsu_eq] at hA'_spec
      obtain ⟨U, V, hUV, hfull'⟩ := hA'_spec
      have hsA : s.val ∈ A := by
        have := (activeSucc_eq_some_iff.mp hsu_eq.symm).1
        exact hmono ▸ this
      obtain ⟨sEId, _, hfS, hsE_mem, _⟩ := hids_mem s.val hsA
      obtain ⟨preS, _, hrS, _, hgetS, _, hcS⟩ := g.tour.rankAndPrefWithCost_spec htv hsE_mem
      have hpreS_tok : (greedyFullTour A)[preS]? = some (.enter s.val) :=
        hmap ▸ getElem?_map_snd hgetS
      have hdc_eq : dc = (if preS < preI then preS + 1 else preS + 1 - (postI - (preI + 1)),
          (g.ids.findWithCost s.val).2 + (g.tour.rankAndPrefWithCost sEId).2) := by
        simp only [dc, hsu, hfS, hrS]
      have hfcS := (AVLMap.findWithCost_spec s.val hids_v).2.2
      have hdc2 : dc.2 ≤ 12 * (Nat.log 2 (g.tour.nextId + 2) + 1) ^ 2 := by
        rw [congrArg Prod.snd hdc_eq]
        have hL : 1 ≤ Nat.log 2 (g.tour.nextId + 2) + 1 := by omega
        have hLsq : Nat.log 2 (g.tour.nextId + 2) + 1 ≤
            (Nat.log 2 (g.tour.nextId + 2) + 1) ^ 2 := by
          nlinarith only [hL]
        nlinarith only [hfcS, hih, hcS, hsq, hLsq]
      have hxs1_map : (xs.take preI).map Prod.snd = L₁ := by
        rw [List.map_take, hmap, hpre_eq, hdecI, List.append_assoc, List.append_assoc,
          List.append_assoc, List.take_left]
      have hxs2_map : (xs.drop (postI + 1)).map Prod.snd = L₂ := by
        rw [List.map_drop, hmap, hpost_eq]
        have hlen : (L₁ ++ [EttToken.enter I] ++ C_tour ++ [EttToken.exit I]).length =
            L₁.length + 1 + C_tour.length + 1 := by simp; omega
        rw [hdecI, ← hlen, List.drop_left]
      have hlen_t1 : (xs.take preI).length = L₁.length := by
        rw [← List.length_map Prod.snd, hxs1_map]
      -- Case split on whether `.enter s.val` lies in `L₁` or `L₂`!
      have hS_in_L12 : EttToken.enter s.val ∈ L₁ ++ L₂ := by
        rw [hUV]; simp
      have hS_cases : (U.length < L₁.length ∧ L₁ = U ++ [.enter s.val] ++ L₁.drop (U.length + 1) ∧
          V = L₁.drop (U.length + 1) ++ L₂ ∧ preS = U.length) ∨
          (L₁.length ≤ U.length ∧ U = L₁ ++ L₂.take (U.length - L₁.length) ∧
          L₂ = L₂.take (U.length - L₁.length) ++ [.enter s.val] ++ V ∧
          preS = postI + 1 + (U.length - L₁.length)) := by
        by_cases hU : U.length < L₁.length
        · left
          have hL1_eq : L₁ = (L₁ ++ L₂).take L₁.length := by rw [List.take_left]
          have hL1_decomp : L₁ = U ++ [.enter s.val] ++ L₁.drop (U.length + 1) := by
            have htk : L₁.take (U.length + 1) = U ++ [.enter s.val] := by
              have := congrArg (List.take (U.length + 1)) hUV
              rw [List.take_append_of_le_length (by omega), List.take_left' (by simp)] at this
              exact this
            conv_lhs => rw [← List.take_append_drop (U.length + 1) L₁, htk]
          have hV_eq : V = L₁.drop (U.length + 1) ++ L₂ := by
            have := congrArg (List.drop (U.length + 1)) hUV
            rw [List.drop_append_of_le_length (by omega), List.drop_left' (by simp)] at this
            exact this.symm
          have hpreS_eq : preS = U.length := by
            apply idx_unique_of_nodup (greedyFullTour_nodup A) hpreS_tok
            rw [hdecI, hL1_decomp]
            simp only [List.append_assoc]
            rw [List.getElem?_append_right le_rfl]
            simp
          exact ⟨hU, hL1_decomp, hV_eq, hpreS_eq⟩
        · right
          have hU_ge : L₁.length ≤ U.length := le_of_not_gt hU
          have hU_eq : U = L₁ ++ L₂.take (U.length - L₁.length) := by
            have := congrArg (List.take U.length) hUV
            rw [List.take_append, List.take_of_length_le hU_ge, List.append_assoc,
              List.take_left] at this
            exact this.symm
          have hL2_eq : L₂ = L₂.take (U.length - L₁.length) ++ [.enter s.val] ++ V := by
            have := congrArg (List.drop L₁.length) hUV
            rw [List.drop_left, hU_eq, List.append_assoc, List.append_assoc,
              List.drop_left] at this
            simpa [List.append_assoc] using this
          have hpreS_eq : preS = postI + 1 + (U.length - L₁.length) := by
            apply idx_unique_of_nodup (greedyFullTour_nodup A) hpreS_tok
            have hd1 : greedyFullTour A =
                (L₁ ++ [EttToken.enter I] ++ C_tour ++ [EttToken.exit I] ++
                  L₂.take (U.length - L₁.length)) ++
                ([EttToken.enter s.val] ++ V) := by
              conv_lhs => rw [hdecI, hL2_eq]
              simp [List.append_assoc]
            have hlen_l2 : (L₂.take (U.length - L₁.length)).length = U.length - L₁.length := by
              have hlt : U.length < (L₁ ++ L₂).length := by rw [hUV]; simp
              rw [List.length_append] at hlt
              rw [List.length_take]; omega
            have hlen_pre : (L₁ ++ [EttToken.enter I] ++ C_tour ++ [EttToken.exit I] ++
                L₂.take (U.length - L₁.length)).length = postI + 1 + (U.length - L₁.length) := by
              simp [hlen_l2, hpost_eq]; omega
            rw [hd1, ← hlen_pre, List.getElem?_append_right le_rfl]
            simp
          exact ⟨hU_ge, hU_eq, hL2_eq, hpreS_eq⟩
      rcases hS_cases with ⟨hU_lt, hL1_dec, hV_eq, hpreS_eq⟩ |
          ⟨hU_ge, hU_eq, hL2_dec, hpreS_eq⟩
      · have hdc1 : dc.1 = U.length + 1 := by
          rw [congrArg Prod.fst hdc_eq, hpreS_eq, hpre_eq]; simp only [hU_lt, ↓reduceIte]
        set remL := (xs.take postI).take (preI + 1) ++ xs.drop postI
        have hrem_take : remL.take (U.length + 1) = (xs.take preI).take (U.length + 1) := by
          rw [hxs_rem, List.append_assoc, List.take_append_of_le_length (by omega)]
        have hrem_drop : remL.drop (U.length + 1) = (xs.take preI).drop (U.length + 1) ++
            [(eId, EttToken.enter I), (xId, EttToken.exit I)] ++ xs.drop (postI + 1) := by
          rw [hxs_rem, List.append_assoc, List.drop_append_of_le_length (by omega),
            ← List.append_assoc]
        refine ⟨hdc2, (xs.take preI).take (U.length + 1) ++ (xs.take postI).drop (preI + 1) ++
            (xs.take preI).drop (U.length + 1), xs.drop (postI + 1), ?_, ?_, ?_⟩
        · rw [hmv_tl, hdc1]
          change remL.take (U.length + 1) ++ (xs.take postI).drop (preI + 1) ++
            remL.drop (U.length + 1) = _
          rw [hrem_take, hrem_drop]; simp [List.append_assoc]
        · rw [List.append_assoc, List.append_assoc, List.map_append, List.map_append,
            List.map_append, hxs_mid_map, List.map_take, List.map_drop, hxs1_map, hxs2_map,
            hfull', hV_eq]
          have htk : L₁.take (U.length + 1) = U ++ [EttToken.enter s.val] := by
            conv_lhs => rw [hL1_dec]
            rw [List.take_left' (by simp)]
          rw [htk]; simp [List.append_assoc]
        · intro p
          rw [← hrem_mem_iff p]
          exact mem_rearrange_take_drop (xs.take preI) ((xs.take postI).drop (preI + 1))
            (xs.drop (postI + 1)) (U.length + 1) p
      · have hnotlt : ¬ preS < preI := by omega
        have hdc1 : dc.1 = L₁.length + 2 + (U.length - L₁.length) + 1 := by
          rw [congrArg Prod.fst hdc_eq]; simp only [hnotlt, ↓reduceIte]; omega
        set remL := (xs.take postI).take (preI + 1) ++ xs.drop postI
        set k := U.length - L₁.length + 1
        have hrem_take : remL.take (L₁.length + 2 + (U.length - L₁.length) + 1) =
            xs.take preI ++ [(eId, EttToken.enter I), (xId, EttToken.exit I)] ++
              (xs.drop (postI + 1)).take k := by
          rw [hxs_rem, List.take_append]
          have hlen12 : (xs.take preI ++ [(eId, EttToken.enter I), (xId, EttToken.exit I)]).length =
              L₁.length + 2 := by simp [hlen_t1]
          rw [List.take_of_length_le (by omega)]
          have hsub : L₁.length + 2 + (U.length - L₁.length) + 1 -
              (xs.take preI ++ [(eId, EttToken.enter I), (xId, EttToken.exit I)]).length = k := by
            omega
          rw [hsub]
        have hrem_drop : remL.drop (L₁.length + 2 + (U.length - L₁.length) + 1) =
            (xs.drop (postI + 1)).drop k := by
          rw [hxs_rem, List.drop_append]
          have hlen12 : (xs.take preI ++ [(eId, EttToken.enter I), (xId, EttToken.exit I)]).length =
              L₁.length + 2 := by simp [hlen_t1]
          rw [List.drop_of_length_le (by omega), List.nil_append]
          have hsub : L₁.length + 2 + (U.length - L₁.length) + 1 -
              (xs.take preI ++ [(eId, EttToken.enter I), (xId, EttToken.exit I)]).length = k := by
            omega
          rw [hsub]
        refine ⟨hdc2, xs.take preI, (xs.drop (postI + 1)).take k ++
            (xs.take postI).drop (preI + 1) ++ (xs.drop (postI + 1)).drop k, ?_, ?_, ?_⟩
        · rw [hmv_tl, hdc1]
          change remL.take (L₁.length + 2 + (U.length - L₁.length) + 1) ++
            (xs.take postI).drop (preI + 1) ++
            remL.drop (L₁.length + 2 + (U.length - L₁.length) + 1) = _
          rw [hrem_take, hrem_drop]; simp [List.append_assoc]
        · have hm1 : ((xs.drop (postI + 1)).take k).map Prod.snd = L₂.take k := by
            rw [List.map_take, hxs2_map]
          have hm2 : ((xs.drop (postI + 1)).drop k).map Prod.snd = L₂.drop k := by
            rw [List.map_drop, hxs2_map]
          rw [List.map_append, List.map_append, List.map_append, hxs1_map, hm1, hxs_mid_map, hm2,
            hfull', hU_eq]
          have hlen_l2 : (L₂.take (U.length - L₁.length)).length = U.length - L₁.length := by
            have hlt : U.length < (L₁ ++ L₂).length := by rw [hUV]; simp
            rw [List.length_append] at hlt
            rw [List.length_take]; omega
          have htk2 : L₂.take k = L₂.take (U.length - L₁.length) ++ [EttToken.enter s.val] := by
            conv_lhs => rw [hL2_dec]
            rw [List.take_left' (by simp [k, hlen_l2])]
          have hdr2 : L₂.drop k = V := by
            conv_lhs => rw [hL2_dec]
            rw [List.drop_left' (by simp [k, hlen_l2])]
          rw [htk2, hdr2]; simp [List.append_assoc]
        · intro p
          rw [← hrem_mem_iff p]
          exact mem_rearrange_take_drop_right (xs.take preI) ((xs.take postI).drop (preI + 1))
            (xs.drop (postI + 1)) k p
  obtain ⟨hdc2, P₁, P₂, hmv_P, hP_map, hP_mem⟩ := hmv_struct
  have he_mv : (eId, .enter I) ∈ mv.1.tree.toList := by rw [hmv_P]; simp
  obtain ⟨preI2, _, hrPre2, _, hgetPre2, _, hcPre2⟩ := mv.1.rankAndPrefWithCost_spec hmv_v he_mv
  have hpreI2_eq : preI2 = P₁.length := by
    have hnd_mv : mv.1.tree.toList.Nodup := List.Nodup.of_map Prod.fst hmv_v.2.2.2.1
    apply idx_unique_of_nodup hnd_mv hgetPre2
    rw [hmv_P, List.append_assoc, List.getElem?_append_right le_rfl]
    simp
  set er := mv.1.eraseRangeM ettDelta preI2 (preI2 + 2)
  obtain ⟨her_v, her_nid, her_tl, her_c⟩ := mv.1.eraseRangeM_spec hmv_v preI2 (preI2 + 2)
  have her_list : er.1.tree.toList = P₁ ++ P₂ := by
    rw [her_tl, hpreI2_eq, hmv_P]
    exact erase_pair_at P₁ P₂ (eId, .enter I) (xId, .exit I)
  have hmv_sz : mv.1.tree.size = g.tour.tree.size := by
    have h1 : (P₁ ++ P₂).length = (greedyFullTour (A.erase I)).length := by
      rw [← hP_map, List.length_map]
    have h2 : (greedyFullTour (A.erase I)).length + 2 = (greedyFullTour A).length := by
      have hlenA : (greedyFullTour A).length = L₁.length + 1 + C_tour.length + 1 + L₂.length := by
        rw [hdecI]; simp; omega
      cases hsu : activeSucc A I with
      | none =>
        rw [hsu] at hA'_spec
        rw [hA'_spec, hlenA]; simp; omega
      | some S =>
        rw [hsu] at hA'_spec
        obtain ⟨U, V, hUV, hfull⟩ := hA'_spec
        have hlenUV : L₁.length + L₂.length = U.length + 1 + V.length := by
          have := congrArg List.length hUV; simp at this; omega
        rw [hfull, hlenA]; simp; omega
    have h3 : (greedyFullTour A).length = g.tour.tree.size := by
      rw [← hmap, List.length_map, htv.1.2.2.size_eq_length]
    rw [hmv_v.1.2.2.size_eq_length, hmv_P]
    simp only [List.length_append, List.length_cons, List.length_nil] at h1 ⊢
    omega
  have hcF : AVLTree.eraseVisits ⟨I⟩ g.front + 1 ≤ 2 * Nat.log 2 (g.tour.nextId + 2) + 1 := by
    have := AVLTree.eraseVisits_le_cachedHeight hfv.heightConsistent ⟨I⟩
    omega
  have hfcI := (AVLMap.findWithCost_spec I hids_v).2.2
  have hL : 1 ≤ Nat.log 2 (g.tour.nextId + 2) + 1 := by omega
  have hLsq : Nat.log 2 (g.tour.nextId + 2) + 1 ≤ (Nat.log 2 (g.tour.nextId + 2) + 1) ^ 2 := by
    nlinarith only [hL]
  have hres_eq : g.ettEraseActiveWithCost I =
      (⟨AVLTree.erase ⟨I⟩ g.front, er.1, g.ids⟩,
        (g.ids.findWithCost I).2 + (g.tour.rankAndPrefWithCost eId).2 +
          (g.tour.rankAndPrefWithCost xId).2 + su.2 + dc.2 + mv.2 +
          (mv.1.rankAndPrefWithCost eId).2 + er.2 + (AVLTree.eraseVisits ⟨I⟩ g.front + 1)) := by
    dsimp only [GreedyETT.ettEraseActiveWithCost]
    rw [hfI]; dsimp only
    rw [hrPre, hrPost]; dsimp only
    have hpre2_raw : ((g.tour.moveRangeM ettDelta (preI + 1) postI dc.1).1.rankAndPrefWithCost
        eId).1 = some (preI2, (mv.1.rankAndPrefWithCost eId).1.getD (0, 0) |>.2) := by
      change (mv.1.rankAndPrefWithCost eId).1 = _
      rw [hrPre2]; rfl
    have hpre2_raw' : ((g.tour.moveRangeM ettDelta (preI + 1) postI
        (match (avlSuccWithCost (StartOrd.mk I) g.front).1 with
         | none => (0, 0)
         | some s =>
           let fS := g.ids.findWithCost s.val
           match fS.1 with
           | none => (0, fS.2)
           | some (sEId, _) =>
             let rS := g.tour.rankAndPrefWithCost sEId
             match rS.1 with
             | none => (0, fS.2 + rS.2)
             | some (preS, _) =>
               let d := if preS < preI then preS + 1 else preS + 1 - (postI - (preI + 1))
               (d, fS.2 + rS.2)).1).1.rankAndPrefWithCost eId).1 =
        some (preI2, (mv.1.rankAndPrefWithCost eId).1.getD (0, 0) |>.2) := hpre2_raw
    rw [hpre2_raw']
  rw [hres_eq]
  refine ⟨⟨hmono', AVLTree.valid_erase hfv ⟨I⟩, ?_, her_v, by rw [her_list, hP_map], hids_v,
      by rw [her_nid, hmv_nid]; exact hids_card, ?_⟩, by rw [her_nid, hmv_nid], ?_⟩
  · rw [AVLTree.elements_erase hfv.1, hfel]
    ext x
    simp only [Finset.mem_erase, Finset.mem_image]
    constructor
    · rintro ⟨hne, J, hJA, rfl⟩
      exact ⟨J, ⟨fun h => hne (congrArg StartOrd.mk h), hJA⟩, rfl⟩
    · rintro ⟨J, ⟨hJI, hJA⟩, rfl⟩
      exact ⟨fun h => hJI (by cases h; rfl), J, hJA, rfl⟩
  · intro J hJ
    obtain ⟨hJI, hJA⟩ := Finset.mem_erase.mp hJ
    obtain ⟨je, jx, hfj, hje, hjx⟩ := hids_mem J hJA
    refine ⟨je, jx, hfj, ?_, ?_⟩
    · rw [her_list, hP_mem]
      exact ⟨hje, fun h => hJI (EttToken.enter.inj (Prod.mk.inj h).2),
        (fun h => by cases (Prod.mk.inj h).2)⟩
    · rw [her_list, hP_mem]
      exact ⟨hjx, (fun h => by cases (Prod.mk.inj h).2),
        fun h => hJI (EttToken.exit.inj (Prod.mk.inj h).2)⟩
  · have hmv_c' : mv.2 ≤ 1500 * (Nat.log 2 (g.tour.nextId + 2) + 1) ^ 2 := by
      have h1 := Nat.mul_le_mul (Nat.add_le_add_right hlog1 1)
        (le_rfl : Nat.log 2 (g.tour.nextId + 2) + 1 ≤ _)
      have h2 := Nat.mul_le_mul_left 1500 h1
      nlinarith only [hmv_c, h2]
    have her_c' : er.2 ≤ 800 * (Nat.log 2 (g.tour.nextId + 2) + 1) ^ 2 := by
      rw [hmv_sz, hmv_nid] at her_c
      have h1 := Nat.mul_le_mul (Nat.add_le_add_right hlog1 1)
        (le_rfl : Nat.log 2 (g.tour.nextId + 2) + 1 ≤ _)
      have h2 := Nat.mul_le_mul_left 800 h1
      nlinarith only [her_c, h2]
    have hcPre2' : (mv.1.rankAndPrefWithCost eId).2 ≤
        4 * (Nat.log 2 (g.tour.nextId + 2) + 1) ^ 2 := by
      rw [hmv_sz, hmv_nid] at hcPre2
      exact hcPre2.trans hsq
    nlinarith only [hfcI, hih, hcPre, hcPost, hsq, hsu_cost, hfh, hdc2, hmv_c', hcPre2', her_c',
      hcF, hLsq]

end GreedyETTDef

end Papers.arxiv_2203_14310
