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

public import Papers.arxiv_2203_14310.OneMachineMonotoneDis
public import Papers.arxiv_2203_14310.RangeTree2D
import Mathlib.Tactic.Linarith

/-!
# Buffer Switching Ranges & 2D Box Queries (§2.3–2.4)

This module formalizes §2.3 and the geometric range-extraction core of §2.4 of `arXiv:2203.14310`:
* `RangeTree2D.prefixXGeYWithCost` and `RangeTree2D.rangeXGeYWithCost`: `O(log² m)` 3-sided box
  minimum queries (`loX ≤ x ≤ hiX ∧ y₀ ≤ y`) on our static 2D range tree `RangeTree2D`.
* `DirectlyWantsToSwitch` (Definition 10, `main.tex:629-639`) and `WantsToSwitch`
  (Definition 11, `main.tex:650-654`).
* `prop_switching_ranges_increasing_order_counterexample`: public Case-1 disproof showing that in
  increasing `≺` order, direct-switching intervals can form a suffix of layer `d + 1` and a prefix
  of layer `d` (reversing the layer order stated in literal `main.tex:669-670`).
* `prop_switching_ranges` (`prop:switching_ranges`, `main.tex:664-686`): proves contiguity,
  pairwise overlap, depth difference `≤ 1`, and BOTH the exact increasing-`≺` and BFS/reverse-`≺`
  layer-range characterizations.
* `directSwitchRangesWithCost`: `O(log³ nextId)` extraction of the at-most-two same-layer
  Euler-tour rectangles `(d, pre(I₁), post(I₂))` characterizing indirect switching to a buffer
  interval `B` (incorporating the repaired `[pre(I₁), post(I₂)]` right endpoint for `main.tex:714`).
-/

public section

namespace Papers.arxiv_2203_14310

open Cslib.DataStructure

/-! ### 2D Three-Sided Box Minimum Queries on `RangeTree2D` -/

section RangeTree2DBox

variable {α β γ : Type} [LinearOrder α] [LinearOrder β] [LinearOrder γ]

/-- 2D prefix-in-`x`, suffix-in-`y` minimum query (`x ≤ hiX ∧ y₀ ≤ y`) on `RangeTree2D`. -/
@[expose] def RangeTree2D.prefixXGeYWithCost (hiX : α) (y₀ : β) :
    RangeTree2D α β γ → Option γ × ℕ
  | .empty => (none, 1)
  | .leaf x y v => (if x ≤ hiX ∧ y₀ ≤ y then some v else none, 1)
  | .node _ lo hi inner l r =>
    if hiX < lo then (none, 1)
    else if hi ≤ hiX then
      let res := RangeMinTree.suffixMinGe y₀ inner
      (res.1, res.2 + 1)
    else
      match l.maxX? with
      | some lhi =>
        if hiX ≤ lhi then
          let lres := prefixXGeYWithCost hiX y₀ l
          (lres.1, lres.2 + 1)
        else
          let lres := prefixXGeYWithCost hiX y₀ l
          let rres := prefixXGeYWithCost hiX y₀ r
          (optMin lres.1 rres.1, lres.2 + rres.2 + 1)
      | none => (none, 1)

/-- Correctness and `O(log² m)` visit bound for `RangeTree2D.prefixXGeYWithCost`. -/
theorem RangeTree2D.prefixXGeYWithCost_spec (hiX : α) (y₀ : β) {t : RangeTree2D α β γ}
    (hv : t.Valid) :
    (t.prefixXGeYWithCost hiX y₀).1 =
      listOptMin ((t.toList.filter (fun p => decide (p.1 ≤ hiX ∧ y₀ ≤ p.2.1))).map
        (fun p => some p.2.2)) ∧
    (t.prefixXGeYWithCost hiX y₀).2 ≤
      (t.height + 1) * (Nat.log 2 t.toList.length + 5) := by
  induction t with
  | empty =>
    simp [RangeTree2D.prefixXGeYWithCost, RangeTree2D.toList_empty, RangeTree2D.height_empty]
  | leaf x y v =>
    by_cases h : x ≤ hiX ∧ y₀ ≤ y <;>
      simp [RangeTree2D.prefixXGeYWithCost, RangeTree2D.toList_leaf, RangeTree2D.height_leaf, h]
  | node h lo hi inner l r ihl ihr =>
    obtain ⟨hlv, hrv, hiv, hh, hih, hlmin, hrmax, ⟨lhi, rlo, hlmax, hrmin, hsep⟩, hge, _⟩ := hv
    have hvself : (RangeTree2D.node h lo hi inner l r).Valid :=
      ⟨hlv, hrv, hiv, hh, hih, hlmin, hrmax, ⟨lhi, rlo, hlmax, hrmin, hsep⟩, hge, ‹_›⟩
    have hlen_eq : (RangeTree2D.node h lo hi inner l r).toList.length =
        l.toList.length + r.toList.length := List.length_append
    simp only [RangeTree2D.prefixXGeYWithCost]
    split_ifs with h1 h2
    · refine ⟨?_, by simp only [RangeTree2D.height_node]; nlinarith⟩
      have hf : (RangeTree2D.node h lo hi inner l r).toList.filter
          (fun p => decide (p.1 ≤ hiX ∧ y₀ ≤ p.2.1)) = [] := by
        rw [List.filter_eq_nil_iff]
        intro p hp
        have hb := hvself.x_bounds lo hi rfl rfl p hp
        simp [not_le_of_gt (lt_of_lt_of_le h1 hb.1)]
      rw [hf]; rfl
    · obtain ⟨hs1, hs2⟩ := RangeMinTree.suffixMinGe_spec y₀ hiv
      refine ⟨?_, ?_⟩
      · rw [hs1, hge y₀]
        congr 1; congr 1
        apply List.filter_congr
        intro p hp
        have hx : p.1 ≤ hiX := le_trans (hvself.x_bounds lo hi rfl rfl p hp).2 h2
        simp [hx]
      · simp only [RangeTree2D.height_node, hlen_eq]
        have : inner.height + 2 ≤ Nat.log 2 (l.toList.length + r.toList.length) + 4 := by omega
        nlinarith
    · rw [hlmax]; dsimp only
      split_ifs with h3
      · obtain ⟨hl1, hl2⟩ := ihl hlv
        have hf_r : r.toList.filter (fun p => decide (p.1 ≤ hiX ∧ y₀ ≤ p.2.1)) = [] := by
          rw [List.filter_eq_nil_iff]
          intro p hp
          have hb := hrv.x_bounds rlo hi hrmin hrmax p hp
          simp [not_le_of_gt (lt_of_le_of_lt h3 (lt_of_lt_of_le hsep hb.1))]
        refine ⟨?_, ?_⟩
        · rw [RangeTree2D.toList_node, List.filter_append, hf_r, List.append_nil, hl1]
        · have hlog : Nat.log 2 l.toList.length ≤
              Nat.log 2 (l.toList.length + r.toList.length) :=
            Nat.log_mono_right (Nat.le_add_right _ _)
          have hlh : l.height + 1 ≤ h := by omega
          simp only [RangeTree2D.height_node, hlen_eq]
          nlinarith
      · obtain ⟨hl1, hl2⟩ := ihl hlv
        obtain ⟨hr1, hr2⟩ := ihr hrv
        have hlhi_lt : lhi < hiX := lt_of_not_ge h3
        have hl_fast : (l.prefixXGeYWithCost hiX y₀).2 ≤
            Nat.log 2 (l.toList.length + r.toList.length) + 4 := by
          cases l with
          | empty => cases hlmin
          | leaf lx ly lv => simp [RangeTree2D.prefixXGeYWithCost]
          | node lh llo' lhi' linner ll lr =>
            simp only [RangeTree2D.maxX?_node, Option.some.injEq] at hlmax
            subst hlmax
            have hlv_self := hlv
            obtain ⟨_, _, hliv, _, hlih, _, _, _, _, _⟩ := hlv
            have hnotlt : ¬ hiX < llo' := by
              obtain ⟨q, hq⟩ := List.exists_mem_of_ne_nil _
                (hlv_self.toList_ne_nil_of_minX? (x := llo') rfl)
              have hb := hlv_self.x_bounds llo' lhi' rfl rfl q hq
              exact not_lt_of_ge (le_trans (le_trans hb.1 hb.2) (le_of_lt hlhi_lt))
            have hle' : lhi' ≤ hiX := le_of_lt hlhi_lt
            simp only [RangeTree2D.prefixXGeYWithCost, hnotlt, ↓reduceIte, hle']
            have hspec := (RangeMinTree.suffixMinGe_spec y₀ hliv).2
            have hlog : Nat.log 2 (ll.toList.length + lr.toList.length) ≤
                Nat.log 2 (ll.toList.length + lr.toList.length + r.toList.length) :=
              Nat.log_mono_right (Nat.le_add_right _ _)
            simp only [RangeTree2D.toList_node, List.length_append]
            omega
        refine ⟨?_, ?_⟩
        · rw [RangeTree2D.toList_node, List.filter_append, List.map_append, listOptMin_append,
            hl1, hr1]
        · have hlogr : Nat.log 2 r.toList.length ≤
              Nat.log 2 (l.toList.length + r.toList.length) :=
            Nat.log_mono_right (Nat.le_add_left _ _)
          have hrh : r.height + 1 ≤ h := by omega
          simp only [RangeTree2D.height_node, hlen_eq]
          nlinarith

/-- 2D closed-`x` / suffix-`y` box minimum query (`loX ≤ x ≤ hiX ∧ y₀ ≤ y`) on `RangeTree2D`,
splitting at most once into one `quadrantMinGeGe` call and one `prefixXGeYWithCost` call. -/
@[expose] def RangeTree2D.rangeXGeYWithCost (loX hiX : α) (y₀ : β) :
    RangeTree2D α β γ → Option γ × ℕ
  | .empty => (none, 1)
  | .leaf x y v => (if loX ≤ x ∧ x ≤ hiX ∧ y₀ ≤ y then some v else none, 1)
  | .node _ lo hi inner l r =>
    if hi < loX ∨ hiX < lo then (none, 1)
    else if loX ≤ lo ∧ hi ≤ hiX then
      let res := RangeMinTree.suffixMinGe y₀ inner
      (res.1, res.2 + 1)
    else
      match l.maxX? with
      | some lhi =>
        if hiX ≤ lhi then
          let lres := rangeXGeYWithCost loX hiX y₀ l
          (lres.1, lres.2 + 1)
        else if lhi < loX then
          let rres := rangeXGeYWithCost loX hiX y₀ r
          (rres.1, rres.2 + 1)
        else
          let lres := RangeTree2D.quadrantMinGeGe loX y₀ l
          let rres := RangeTree2D.prefixXGeYWithCost hiX y₀ r
          (optMin lres.1 rres.1, lres.2 + rres.2 + 1)
      | none => (none, 1)

/-- Correctness and `O(log² m)` visit bound for `RangeTree2D.rangeXGeYWithCost`. -/
theorem RangeTree2D.rangeXGeYWithCost_spec (loX hiX : α) (y₀ : β) {t : RangeTree2D α β γ}
    (hv : t.Valid) :
    (t.rangeXGeYWithCost loX hiX y₀).1 =
      listOptMin ((t.toList.filter (fun p => decide (loX ≤ p.1 ∧ p.1 ≤ hiX ∧ y₀ ≤ p.2.1))).map
        (fun p => some p.2.2)) ∧
    (t.rangeXGeYWithCost loX hiX y₀).2 ≤
      (2 * t.height + 2) * (Nat.log 2 t.toList.length + 5) := by
  induction t with
  | empty =>
    simp [RangeTree2D.rangeXGeYWithCost, RangeTree2D.toList_empty, RangeTree2D.height_empty]
  | leaf x y v =>
    by_cases h : loX ≤ x ∧ x ≤ hiX ∧ y₀ ≤ y <;>
      simp [RangeTree2D.rangeXGeYWithCost, RangeTree2D.toList_leaf, RangeTree2D.height_leaf, h]
  | node h lo hi inner l r ihl ihr =>
    obtain ⟨hlv, hrv, hiv, hh, hih, hlmin, hrmax, ⟨lhi, rlo, hlmax, hrmin, hsep⟩, hge, _⟩ := hv
    have hvself : (RangeTree2D.node h lo hi inner l r).Valid :=
      ⟨hlv, hrv, hiv, hh, hih, hlmin, hrmax, ⟨lhi, rlo, hlmax, hrmin, hsep⟩, hge, ‹_›⟩
    have hlen_eq : (RangeTree2D.node h lo hi inner l r).toList.length =
        l.toList.length + r.toList.length := List.length_append
    simp only [RangeTree2D.rangeXGeYWithCost]
    split_ifs with h1 h2
    · refine ⟨?_, by simp only [RangeTree2D.height_node]; nlinarith⟩
      have hf : (RangeTree2D.node h lo hi inner l r).toList.filter
          (fun p => decide (loX ≤ p.1 ∧ p.1 ≤ hiX ∧ y₀ ≤ p.2.1)) = [] := by
        rw [List.filter_eq_nil_iff]
        intro p hp
        have hb := hvself.x_bounds lo hi rfl rfl p hp
        rcases h1 with hlt | hgt
        · simp [not_le_of_gt (lt_of_le_of_lt hb.2 hlt)]
        · simp [not_le_of_gt (lt_of_lt_of_le hgt hb.1)]
      rw [hf]; rfl
    · obtain ⟨hs1, hs2⟩ := RangeMinTree.suffixMinGe_spec y₀ hiv
      refine ⟨?_, ?_⟩
      · rw [hs1, hge y₀]
        congr 1; congr 1
        apply List.filter_congr
        intro p hp
        have hb := hvself.x_bounds lo hi rfl rfl p hp
        have hlo : loX ≤ p.1 := le_trans h2.1 hb.1
        have hhi : p.1 ≤ hiX := le_trans hb.2 h2.2
        simp [hlo, hhi]
      · simp only [RangeTree2D.height_node, hlen_eq]
        have : inner.height + 2 ≤ Nat.log 2 (l.toList.length + r.toList.length) + 4 := by omega
        nlinarith
    · rw [hlmax]; dsimp only
      split_ifs with h3 h4
      · obtain ⟨hl1, hl2⟩ := ihl hlv
        have hf_r :
            r.toList.filter (fun p => decide (loX ≤ p.1 ∧ p.1 ≤ hiX ∧ y₀ ≤ p.2.1)) = [] := by
          rw [List.filter_eq_nil_iff]
          intro p hp
          have hb := hrv.x_bounds rlo hi hrmin hrmax p hp
          simp [not_le_of_gt (lt_of_le_of_lt h3 (lt_of_lt_of_le hsep hb.1))]
        refine ⟨?_, ?_⟩
        · rw [RangeTree2D.toList_node, List.filter_append, hf_r, List.append_nil, hl1]
        · have hlog : Nat.log 2 l.toList.length ≤
              Nat.log 2 (l.toList.length + r.toList.length) :=
            Nat.log_mono_right (Nat.le_add_right _ _)
          have hlh : l.height + 1 ≤ h := by omega
          simp only [RangeTree2D.height_node, hlen_eq]
          nlinarith
      · obtain ⟨hr1, hr2⟩ := ihr hrv
        have hf_l :
            l.toList.filter (fun p => decide (loX ≤ p.1 ∧ p.1 ≤ hiX ∧ y₀ ≤ p.2.1)) = [] := by
          rw [List.filter_eq_nil_iff]
          intro p hp
          have hb := hlv.x_bounds lo lhi hlmin hlmax p hp
          simp [not_le_of_gt (lt_of_le_of_lt hb.2 h4)]
        refine ⟨?_, ?_⟩
        · rw [RangeTree2D.toList_node, List.filter_append, hf_l, List.nil_append, hr1]
        · have hlog : Nat.log 2 r.toList.length ≤
              Nat.log 2 (l.toList.length + r.toList.length) :=
            Nat.log_mono_right (Nat.le_add_left _ _)
          have hrh : r.height + 1 ≤ h := by omega
          simp only [RangeTree2D.height_node, hlen_eq]
          nlinarith
      · have hlhi_lt_hiX : lhi < hiX := lt_of_not_ge h3
        have hloX_le_lhi : loX ≤ lhi := le_of_not_gt h4
        obtain ⟨hl1, hl2⟩ := RangeTree2D.quadrantMinGeGe_spec loX y₀ hlv
        obtain ⟨hr1, hr2⟩ := RangeTree2D.prefixXGeYWithCost_spec hiX y₀ hrv
        have hfl_eq : l.toList.filter (fun p => decide (loX ≤ p.1 ∧ y₀ ≤ p.2.1)) =
            l.toList.filter (fun p => decide (loX ≤ p.1 ∧ p.1 ≤ hiX ∧ y₀ ≤ p.2.1)) := by
          apply List.filter_congr
          intro p hp
          have hb := hlv.x_bounds lo lhi hlmin hlmax p hp
          have hple : p.1 ≤ hiX := le_trans hb.2 (le_of_lt hlhi_lt_hiX)
          simp [hple]
        have hfr_eq : r.toList.filter (fun p => decide (p.1 ≤ hiX ∧ y₀ ≤ p.2.1)) =
            r.toList.filter (fun p => decide (loX ≤ p.1 ∧ p.1 ≤ hiX ∧ y₀ ≤ p.2.1)) := by
          apply List.filter_congr
          intro p hp
          have hb := hrv.x_bounds rlo hi hrmin hrmax p hp
          have hple : loX ≤ p.1 := le_trans hloX_le_lhi (le_trans (le_of_lt hsep) hb.1)
          simp [hple]
        refine ⟨?_, ?_⟩
        · rw [RangeTree2D.toList_node, List.filter_append, List.map_append, listOptMin_append,
            hl1, hr1, hfl_eq, hfr_eq]
        · have hlogl : Nat.log 2 l.toList.length ≤
              Nat.log 2 (l.toList.length + r.toList.length) :=
            Nat.log_mono_right (Nat.le_add_right _ _)
          have hlogr : Nat.log 2 r.toList.length ≤
              Nat.log 2 (l.toList.length + r.toList.length) :=
            Nat.log_mono_right (Nat.le_add_left _ _)
          have hlh : l.height + 1 ≤ h := by omega
          have hrh : r.height + 1 ≤ h := by omega
          simp only [RangeTree2D.height_node, hlen_eq]
          nlinarith

end RangeTree2DBox

/-! ### Switching Definitions & Proposition 12 (`prop:switching_ranges`) -/

section SwitchingCombinatorics

variable {α : Type} [LinearOrder α]

/-- **Definition 10 (`main.tex:629-639`)**: For `I₁ ∈ activeSet D` and buffer interval `I₂`,
`I₁` *directly wants to switch* to `I₂` iff `I₁` ends earlier than `I₂`, `I₁` and `I₂` are
compatible, and `I₂ < LC(D, I₁)` (if `LC(D, I₁)` exists). -/
@[expose] def DirectlyWantsToSwitch (D : Finset (Interval α)) (I₁ I₂ : Interval α) : Prop :=
  I₁ ∈ activeSet D ∧
  I₁.finish < I₂.finish ∧
  Compatible I₁ I₂ ∧
  ∀ J, leftmostCompatible D I₁ = some J → I₂ < J

/-- Equivalent simplified characterization of `DirectlyWantsToSwitch`. -/
theorem directlyWantsToSwitch_iff {D : Finset (Interval α)} {I₁ I₂ : Interval α} :
    DirectlyWantsToSwitch D I₁ I₂ ↔
      I₁ ∈ activeSet D ∧ I₁.finish ≤ I₂.start ∧
      ∀ J, leftmostCompatible D I₁ = some J → I₂ < J := by
  unfold DirectlyWantsToSwitch
  constructor
  · rintro ⟨hA, hlt, hcompat, hlc⟩
    refine ⟨hA, ?_, hlc⟩
    rcases hcompat with h1 | h2
    · exact h1
    · exact absurd (lt_trans (lt_of_le_of_lt h2 (Interval.lt I₁)) hlt) (lt_irrefl _)
  · rintro ⟨hA, hle, hlc⟩
    exact ⟨hA, lt_of_le_of_lt hle (Interval.lt I₂), Or.inl hle, hlc⟩

/-- **Definition 11 (`main.tex:650-654`)**: `I₁` *wants to switch* to `I₂` iff some ancestor
`U ∈ greedyChain (activeSet D) I₁` (`U = LC_decr^k(I₁)` for `k ≥ 0`) directly wants to switch
to `I₂`. -/
@[expose] def WantsToSwitch (D : Finset (Interval α)) (I₁ I₂ : Interval α) : Prop :=
  ∃ U ∈ greedyChain (activeSet D) I₁, DirectlyWantsToSwitch D U I₂

/-- **Case-1 counterexample to literal `prop:switching_ranges` (`main.tex:664-673`) in increasing
`≺` order**: on the 4-interval `DistinctEndpoints` decremental collection
`D = {A = (0, 8), B = (4, 12), C = (10, 16), E = (14, 20)}` (all 4 active, layers
`L₁ = {C, E}` and `L₂ = {A, B}`) and buffer interval `I₂ = (17, 19)`:
* The direct-switching set is `{B, C}` (with `B ∈ L₂`, `C ∈ L₁`, `A < B < C < E`).
* `{B, C}` is NOT contained in a single layer, AND for no `d` is it a suffix of layer `d` and a
  prefix of layer `d + 1` in increasing `<` order (it is a suffix of layer `2` and a prefix of
  layer `1` in `<` order — equivalently a suffix of layer `1` and a prefix of layer `2` in
  BFS/reverse-`<` order). -/
theorem prop_switching_ranges_increasing_order_counterexample :
    ∃ (D : Finset (Interval ℕ)) (I₂ : Interval ℕ),
      DistinctEndpoints (insert I₂ D) ∧
      activeSet D = D ∧
      (¬ ∃ d, ∀ U ∈ D, DirectlyWantsToSwitch D U I₂ → greedyDepth D U = d) ∧
      (¬ ∃ d,
        (∀ U ∈ D, greedyDepth D U = d → DirectlyWantsToSwitch D U I₂ →
          ∀ V ∈ D, greedyDepth D V = d → U ≤ V → DirectlyWantsToSwitch D V I₂) ∧
        (∀ U ∈ D, greedyDepth D U = d + 1 → DirectlyWantsToSwitch D U I₂ →
          ∀ V ∈ D, greedyDepth D V = d + 1 → V ≤ U → DirectlyWantsToSwitch D V I₂) ∧
        (∀ U ∈ D, DirectlyWantsToSwitch D U I₂ →
          greedyDepth D U = d ∨ greedyDepth D U = d + 1)) := by
  let A : Interval ℕ := ⟨0, 8, by omega⟩
  let B : Interval ℕ := ⟨4, 12, by omega⟩
  let C : Interval ℕ := ⟨10, 16, by omega⟩
  let E : Interval ℕ := ⟨14, 20, by omega⟩
  let I₂ : Interval ℕ := ⟨17, 19, by omega⟩
  let D : Finset (Interval ℕ) := {A, B, C, E}
  have hmemD : ∀ x, x ∈ D ↔ x = A ∨ x = B ∨ x = C ∨ x = E := by intro x; simp [D]
  have hd : DistinctEndpoints (insert I₂ D) := by
    refine ⟨?_, ?_, ?_⟩
    · intro X hX Y hY hst
      simp only [Finset.mem_insert, hmemD] at hX hY
      rcases hX with rfl | rfl | rfl | rfl | rfl <;>
        rcases hY with rfl | rfl | rfl | rfl | rfl <;>
        first | rfl | (simp [A, B, C, E, I₂] at hst)
    · intro X hX Y hY hf
      simp only [Finset.mem_insert, hmemD] at hX hY
      rcases hX with rfl | rfl | rfl | rfl | rfl <;>
        rcases hY with rfl | rfl | rfl | rfl | rfl <;>
        first | rfl | (simp [A, B, C, E, I₂] at hf)
    · intro X hX Y hY hsf
      simp only [Finset.mem_insert, hmemD] at hX hY
      rcases hX with rfl | rfl | rfl | rfl | rfl <;>
        rcases hY with rfl | rfl | rfl | rfl | rfl <;>
        (simp [A, B, C, E, I₂] at hsf)
  have hactD : activeSet D = D := by
    ext X
    simp only [mem_activeSet_iff, isActive_iff, hmemD]
    constructor
    · exact And.left
    · intro hX
      refine ⟨hX, fun J hJ hne ⟨hs, hf⟩ => ?_⟩
      rcases hX with rfl | rfl | rfl | rfl <;> rcases hJ with rfl | rfl | rfl | rfl <;>
        first | exact hne rfl | simp [A, B, C, E] at hs hf
  have hlcC : leftmostCompatible D C = none := by
    rw [leftmostCompatible_eq_none_iff]
    intro K hK; rcases (hmemD K).mp hK with rfl | rfl | rfl | rfl <;> simp [A, B, C, E]
  have hlcE : leftmostCompatible D E = none := by
    rw [leftmostCompatible_eq_none_iff]
    intro K hK; rcases (hmemD K).mp hK with rfl | rfl | rfl | rfl <;> simp [A, B, C, E]
  have hlcA : leftmostCompatible D A = some C := by
    rw [leftmostCompatible_eq_some_iff]
    refine ⟨(hmemD C).mpr (Or.inr (Or.inr (Or.inl rfl))), by simp [A, C], fun K hK hst => ?_⟩
    rcases (hmemD K).mp hK with rfl | rfl | rfl | rfl
    · simp [A] at hst
    · simp [A, B] at hst
    · exact le_rfl
    · exact le_of_lt (Interval.lt_of_finish_lt (by simp [C, E]))
  have hlcB : leftmostCompatible D B = some E := by
    rw [leftmostCompatible_eq_some_iff]
    refine ⟨(hmemD E).mpr (Or.inr (Or.inr (Or.inr rfl))), by simp [B, E], fun K hK hst => ?_⟩
    rcases (hmemD K).mp hK with rfl | rfl | rfl | rfl
    · simp [A, B] at hst
    · simp [B] at hst
    · simp [B, C] at hst
    · exact le_rfl
  have hdC : greedyDepth D C = 1 := greedyDepth_of_none hlcC
  have hdE : greedyDepth D E = 1 := greedyDepth_of_none hlcE
  have hdA : greedyDepth D A = 2 := by rw [greedyDepth_of_some hlcA, hdC]
  have hdB : greedyDepth D B = 2 := by rw [greedyDepth_of_some hlcB, hdE]
  have hswB : DirectlyWantsToSwitch D B I₂ := by
    rw [directlyWantsToSwitch_iff, hactD]
    refine ⟨(hmemD B).mpr (Or.inr (Or.inl rfl)), by simp [B, I₂], fun J hJ => ?_⟩
    rw [hlcB] at hJ; cases hJ
    exact Interval.lt_of_finish_lt (by simp [I₂, E])
  have hswC : DirectlyWantsToSwitch D C I₂ := by
    rw [directlyWantsToSwitch_iff, hactD]
    refine ⟨(hmemD C).mpr (Or.inr (Or.inr (Or.inl rfl))), by simp [C, I₂], fun J hJ => ?_⟩
    rw [hlcC] at hJ; cases hJ
  have hnswA : ¬ DirectlyWantsToSwitch D A I₂ := by
    rw [directlyWantsToSwitch_iff]
    rintro ⟨_, _, hlc⟩
    have hlt := hlc C hlcA
    have : I₂.finish ≤ C.finish := Interval.finish_le_of_le (le_of_lt hlt)
    simp [I₂, C] at this
  have hnswE : ¬ DirectlyWantsToSwitch D E I₂ := by
    rw [directlyWantsToSwitch_iff]
    rintro ⟨_, hle, _⟩
    simp [E, I₂] at hle
  refine ⟨D, I₂, hd, hactD, ?_, ?_⟩
  · rintro ⟨d, h⟩
    have h1 := h B ((hmemD B).mpr (Or.inr (Or.inl rfl))) hswB
    have h2 := h C ((hmemD C).mpr (Or.inr (Or.inr (Or.inl rfl)))) hswC
    omega
  · rintro ⟨d, hsuff, hpref, hrange⟩
    have hB_r := hrange B ((hmemD B).mpr (Or.inr (Or.inl rfl))) hswB
    have hC_r := hrange C ((hmemD C).mpr (Or.inr (Or.inr (Or.inl rfl)))) hswC
    have hd_eq : d = 1 := by omega
    subst hd_eq
    have hCE : C ≤ E := le_of_lt (Interval.lt_of_finish_lt (by simp [C, E]))
    exact hnswE (hsuff C ((hmemD C).mpr (Or.inr (Or.inr (Or.inl rfl)))) hdC hswC
      E ((hmemD E).mpr (Or.inr (Or.inr (Or.inr rfl)))) hdE hCE)

/-- **Proposition 12 (`prop:switching_ranges`, `main.tex:664-686`, exact repaired form)**:
For any decremental collection `D` and buffer interval `I₂`:
1. The set `W` of intervals in `activeSet D` that directly want to switch to `I₂` is contiguous
   in `activeSet D` under `<`.
2. Any two elements of `W` overlap (are not compatible).
3. Whenever `U, V ∈ W` with `U ≤ V`,
   `greedyDepth (activeSet D) U ≤ greedyDepth (activeSet D) V + 1`.
4. Whenever `W` is nonempty with minimum `I_lo` and maximum `I_hi` and
   `d := greedyDepth (activeSet D) I_hi`, either `W` is a contiguous subrange of layer `d`, OR `W`
   is the disjoint union of a suffix of layer `d + 1` and a prefix of layer `d` in increasing `<`
   order (equivalently a suffix of layer `d` and a prefix of layer `d + 1` in BFS/reverse-`<`
   order). -/
theorem prop_switching_ranges (D : Finset (Interval α)) (I₂ : Interval α) :
    (∀ I₁ I₃ I₄, DirectlyWantsToSwitch D I₁ I₂ → DirectlyWantsToSwitch D I₄ I₂ →
      I₃ ∈ activeSet D → I₁ ≤ I₃ → I₃ ≤ I₄ → DirectlyWantsToSwitch D I₃ I₂) ∧
    (∀ I₁ I₁', DirectlyWantsToSwitch D I₁ I₂ → DirectlyWantsToSwitch D I₁' I₂ →
      ¬ Compatible I₁ I₁') ∧
    (∀ U V, DirectlyWantsToSwitch D U I₂ → DirectlyWantsToSwitch D V I₂ → U ≤ V →
      greedyDepth (activeSet D) V ≤ greedyDepth (activeSet D) U ∧
      greedyDepth (activeSet D) U ≤ greedyDepth (activeSet D) V + 1) ∧
    (∀ I_lo I_hi, DirectlyWantsToSwitch D I_lo I₂ → DirectlyWantsToSwitch D I_hi I₂ →
      (∀ U, DirectlyWantsToSwitch D U I₂ → I_lo ≤ U ∧ U ≤ I_hi) →
      let d := greedyDepth (activeSet D) I_hi
      (greedyDepth (activeSet D) I_lo = d ∧
        ∀ U ∈ activeSet D, DirectlyWantsToSwitch D U I₂ ↔
          greedyDepth (activeSet D) U = d ∧ I_lo ≤ U ∧ U ≤ I_hi) ∨
      (greedyDepth (activeSet D) I_lo = d + 1 ∧
        ∀ U ∈ activeSet D, DirectlyWantsToSwitch D U I₂ ↔
          (greedyDepth (activeSet D) U = d + 1 ∧ I_lo ≤ U) ∨
          (greedyDepth (activeSet D) U = d ∧ U ≤ I_hi))) := by
  have hcontig : ∀ I₁ I₃ I₄, DirectlyWantsToSwitch D I₁ I₂ → DirectlyWantsToSwitch D I₄ I₂ →
      I₃ ∈ activeSet D → I₁ ≤ I₃ → I₃ ≤ I₄ → DirectlyWantsToSwitch D I₃ I₂ := by
    intro I₁ I₃ I₄ h1 h4 h3A h13 h34
    rw [directlyWantsToSwitch_iff] at h1 h4 ⊢
    refine ⟨h3A, le_trans (Interval.finish_le_of_le h34) h4.2.1, fun J₃ hlc3 => ?_⟩
    obtain ⟨J₁, hlc1, hJ₁_le⟩ := leftmostCompatible_mono (Interval.finish_le_of_le h13) hlc3
    exact lt_of_lt_of_le (h1.2.2 J₁ hlc1) hJ₁_le
  have hoverlap : ∀ I₁ I₁', DirectlyWantsToSwitch D I₁ I₂ → DirectlyWantsToSwitch D I₁' I₂ →
      ¬ Compatible I₁ I₁' := by
    intro I₁ I₁' h1 h1' hc
    rw [directlyWantsToSwitch_iff] at h1 h1'
    rcases hc with hle | hle
    · cases hlc : leftmostCompatible D I₁ with
      | none =>
        exact absurd hle (not_le_of_gt ((leftmostCompatible_eq_none_iff.mp hlc) I₁'
          (activeSet_subset D h1'.1)))
      | some J =>
        have hJle : J ≤ I₁' := leftmostCompatible_le hlc (activeSet_subset D h1'.1) hle
        have hI2_lt : I₂ < J := h1.2.2 J hlc
        have hfin : I₂.finish ≤ I₁'.finish :=
          Interval.finish_le_of_le (le_trans (le_of_lt hI2_lt) hJle)
        exact not_lt_of_ge hfin (lt_of_le_of_lt h1'.2.1 (Interval.lt I₂))
    · cases hlc : leftmostCompatible D I₁' with
      | none =>
        exact absurd hle (not_le_of_gt ((leftmostCompatible_eq_none_iff.mp hlc) I₁
          (activeSet_subset D h1.1)))
      | some J =>
        have hJle : J ≤ I₁ := leftmostCompatible_le hlc (activeSet_subset D h1.1) hle
        have hI2_lt : I₂ < J := h1'.2.2 J hlc
        have hfin : I₂.finish ≤ I₁.finish :=
          Interval.finish_le_of_le (le_trans (le_of_lt hI2_lt) hJle)
        exact not_lt_of_ge hfin (lt_of_le_of_lt h1.2.1 (Interval.lt I₂))
  have hdepth : ∀ U V, DirectlyWantsToSwitch D U I₂ → DirectlyWantsToSwitch D V I₂ → U ≤ V →
      greedyDepth (activeSet D) V ≤ greedyDepth (activeSet D) U ∧
      greedyDepth (activeSet D) U ≤ greedyDepth (activeSet D) V + 1 := by
    intro U V hU hV hUV
    refine ⟨greedyDepth_antitone (Interval.finish_le_of_le hUV), ?_⟩
    cases hlc : leftmostCompatible (activeSet D) U with
    | none =>
      have h1 := greedyDepth_of_none hlc
      have h2 : 1 ≤ greedyDepth (activeSet D) V := by
        rw [greedyDepth_eq_length]
        cases hc : greedyChain (activeSet D) V with
        | nil => have := greedyChain_head? (activeSet D) V; rw [hc] at this; cases this
        | cons _ _ => simp
      omega
    | some P =>
      rw [greedyDepth_of_some hlc]
      have hV_le_P : V ≤ P := by
        by_contra hgt
        have hPltV : P < V := lt_of_not_ge hgt
        have hPU : U.finish ≤ P.start := leftmostCompatible_start_ge hlc
        have hPa : P ∈ activeSet D := leftmostCompatible_mem hlc
        have hPst_lt_Vst : P.start < V.start :=
          (activeSet_order_equiv hPa (directlyWantsToSwitch_iff.mp hV).1).1.mp hPltV
        exact hoverlap U V hU hV (Or.inl (le_trans hPU (le_of_lt hPst_lt_Vst)))
      have hP_le_V := greedyDepth_antitone (S := activeSet D) (Interval.finish_le_of_le hV_le_P)
      omega
  refine ⟨hcontig, hoverlap, hdepth, fun I_lo I_hi hlo hhi hbd => ?_⟩
  have hlo_le_hi : I_lo ≤ I_hi := (hbd I_lo hlo).2
  have hdd := hdepth I_lo I_hi hlo hhi hlo_le_hi
  set d := greedyDepth (activeSet D) I_hi
  rcases Nat.eq_or_lt_of_le hdd.1 with heq | hlt
  · left
    refine ⟨heq.symm, fun U hUA => ?_⟩
    constructor
    · intro hU
      obtain ⟨h1, h2⟩ := hbd U hU
      have hd1 := greedyDepth_antitone (S := activeSet D) (Interval.finish_le_of_le h1)
      have hd2 := greedyDepth_antitone (S := activeSet D) (Interval.finish_le_of_le h2)
      exact ⟨by omega, h1, h2⟩
    · rintro ⟨_, h1, h2⟩
      exact hcontig I_lo U I_hi hlo hhi hUA h1 h2
  · right
    have hd_lo : greedyDepth (activeSet D) I_lo = d + 1 := by omega
    refine ⟨hd_lo, fun U hUA => ?_⟩
    constructor
    · intro hU
      obtain ⟨h1, h2⟩ := hbd U hU
      have hd1 := greedyDepth_antitone (S := activeSet D) (Interval.finish_le_of_le h1)
      have hd2 := greedyDepth_antitone (S := activeSet D) (Interval.finish_le_of_le h2)
      by_cases hUd : greedyDepth (activeSet D) U = d
      · exact Or.inr ⟨hUd, h2⟩
      · exact Or.inl ⟨by omega, h1⟩
    · rintro (⟨hUd, h1⟩ | ⟨hUd, h2⟩)
      · have hU_le_hi : U ≤ I_hi := by
          by_contra hgt
          have hhi_lt_U : I_hi < U := lt_of_not_ge hgt
          have := greedyDepth_antitone (S := activeSet D)
            (Interval.finish_le_of_le (le_of_lt hhi_lt_U))
          omega
        exact hcontig I_lo U I_hi hlo hhi hUA h1 hU_le_hi
      · have hlo_le_U : I_lo ≤ U := by
          by_contra hgt
          have hU_lt_lo : U < I_lo := lt_of_not_ge hgt
          have := greedyDepth_antitone (S := activeSet D)
            (Interval.finish_le_of_le (le_of_lt hU_lt_lo))
          omega
        exact hcontig I_lo U I_hi hlo hhi hUA hlo_le_U h2

/-- Characterization of `DirectlyWantsToSwitch` via the largest active interval `J_max ≤ I₂`:
for `I₁ ∈ activeSet D`, `I₁` directly wants to switch to `I₂` iff `I₁.finish ≤ I₂.start` AND
every `J ∈ activeSet D` with `J ≤ I₂` satisfies `J.start < I₁.finish`. -/
theorem directlyWantsToSwitch_iff_bounds {D : Finset (Interval α)} {I₁ I₂ : Interval α} :
    DirectlyWantsToSwitch D I₁ I₂ ↔
      I₁ ∈ activeSet D ∧ I₁.finish ≤ I₂.start ∧
      ∀ J ∈ activeSet D, J ≤ I₂ → J.start < I₁.finish := by
  rw [directlyWantsToSwitch_iff]
  constructor
  · rintro ⟨h1, hfin, hlc⟩
    refine ⟨h1, hfin, fun J hJA hJle => ?_⟩
    by_contra hge
    have hst : I₁.finish ≤ J.start := le_of_not_gt hge
    cases h : leftmostCompatible D I₁ with
    | none =>
      exact absurd hst
        (not_le_of_gt ((leftmostCompatible_eq_none_iff.mp h) J (activeSet_subset D hJA)))
    | some P =>
      have hPle : P ≤ J := leftmostCompatible_le h (activeSet_subset D hJA) hst
      exact not_lt_of_ge (le_trans hPle hJle) (hlc P h)
  · rintro ⟨h1, hfin, hno⟩
    refine ⟨h1, hfin, fun P hP => ?_⟩
    by_contra hle
    have hPle : P ≤ I₂ := le_of_not_gt hle
    have hPa : P ∈ activeSet D := mem_activeSet_iff.mpr (leftmostCompatible_isActive hP)
    exact not_le_of_gt (hno P hPa hPle) (leftmostCompatible_start_ge hP)

/-- Exact 2D Euler-tour rectangle characterization of indirect switching (`§2.4`,
`main.tex:693-715`, repaired to `[pre(I₁), post(I₂)]`): for a same-layer range `(d, I₁, I₂)` with
`I₁, I₂ ∈ A`, `greedyDepth A I₁ = d`, `greedyDepth A I₂ = d`, `I₁ ≤ I₂`, and `V ∈ A` with
`d ≤ greedyDepth A V`: `pre(I₁) ≤ pre(V) ∧ pre(V) ≤ post(I₂)` iff
`∃ U ∈ greedyChain A V, greedyDepth A U = d ∧ I₁ ≤ U ∧ U ≤ I₂`. -/
theorem sameLayer_rect_iff {A : Finset (Interval α)} {I₁ I₂ V : Interval α}
    (h1A : I₁ ∈ A) (h2A : I₂ ∈ A) (hVA : V ∈ A)
    {d : ℕ} (hd1 : 1 ≤ d) (h1d : greedyDepth A I₁ = d) (h2d : greedyDepth A I₂ = d)
    (hdV : d ≤ greedyDepth A V)
    {pre1 post2 preV : ℕ}
    (hpre1 : (greedyFullTour A)[pre1]? = some (.enter I₁))
    (hpost2 : (greedyFullTour A)[post2]? = some (.exit I₂))
    (hpreV : (greedyFullTour A)[preV]? = some (.enter V)) :
    (pre1 ≤ preV ∧ preV ≤ post2) ↔
      ∃ U ∈ A, U ∈ greedyChain A V ∧ greedyDepth A U = d ∧ I₁ ≤ U ∧ U ≤ I₂ := by
  have hhas_enter : ∀ X ∈ A, ∃ p, (greedyFullTour A)[p]? = some (EttToken.enter X) :=
    fun X hXA => by
    have hm : EttToken.enter X ∈ greedyFullTour A :=
      (mem_greedyFullTour_iff (EttToken.enter X)).mpr ⟨X, hXA, Or.inl rfl⟩
    obtain ⟨idx, hlt, hget⟩ := List.mem_iff_getElem.mp hm
    exact ⟨idx, by rw [List.getElem?_eq_getElem hlt, hget]⟩
  have hhas_exit : ∀ X ∈ A, ∃ p, (greedyFullTour A)[p]? = some (EttToken.exit X) := fun X hXA => by
    have hm : EttToken.exit X ∈ greedyFullTour A :=
      (mem_greedyFullTour_iff (EttToken.exit X)).mpr ⟨X, hXA, Or.inr rfl⟩
    obtain ⟨idx, hlt, hget⟩ := List.mem_iff_getElem.mp hm
    exact ⟨idx, by rw [List.getElem?_eq_getElem hlt, hget]⟩
  obtain ⟨post1, hpost1⟩ := hhas_exit I₁ h1A
  obtain ⟨pre2, hpre2⟩ := hhas_enter I₂ h2A
  have h1lt := (greedyFullTour_enter_exit_spec h1A hpre1 hpost1).2.1
  have h2lt := (greedyFullTour_enter_exit_spec h2A hpre2 hpost2).2.1
  constructor
  · rintro ⟨hlo, hhi⟩
    obtain ⟨U, hUA, hUch, hUd⟩ := exists_ancestor_at_depth hVA hd1 hdV
    obtain ⟨preU, hpreU⟩ := hhas_enter U hUA
    obtain ⟨postU, hpostU⟩ := hhas_exit U hUA
    have hsubU := (greedyFullTour_subtree_iff hUA hVA hpreU hpostU hpreV).mp hUch
    have h1leU : I₁ ≤ U := by
      by_contra hgt
      have hUlt1 : U < I₁ := lt_of_not_ge hgt
      have hsep := greedyFullTour_sameLayer_post_lt_pre hUA h1A (hUd.trans h1d.symm) hUlt1
        hpostU hpre1
      omega
    have hUle2 : U ≤ I₂ := by
      by_contra hgt
      have h2ltU : I₂ < U := lt_of_not_ge hgt
      have hsep := greedyFullTour_sameLayer_post_lt_pre h2A hUA (h2d.trans hUd.symm) h2ltU
        hpost2 hpreU
      omega
    exact ⟨U, hUA, hUch, hUd, h1leU, hUle2⟩
  · rintro ⟨U, hUA, hUch, hUd, h1U, hU2⟩
    obtain ⟨preU, hpreU⟩ := hhas_enter U hUA
    obtain ⟨postU, hpostU⟩ := hhas_exit U hUA
    have hsubU := (greedyFullTour_subtree_iff hUA hVA hpreU hpostU hpreV).mp hUch
    constructor
    · rcases eq_or_lt_of_le h1U with rfl | hlt
      · have heq := idx_unique_of_nodup (greedyFullTour_nodup A) hpre1 hpreU
        omega
      · have hsep := greedyFullTour_sameLayer_post_lt_pre h1A hUA (h1d.trans hUd.symm) hlt
          hpost1 hpreU
        omega
    · rcases eq_or_lt_of_le hU2 with rfl | hlt
      · have heq := idx_unique_of_nodup (greedyFullTour_nodup A) hpostU hpost2
        omega
      · have hsep := greedyFullTour_sameLayer_post_lt_pre hUA h2A (hUd.trans h2d.symm) hlt
          hpostU hpre2
        omega

end SwitchingCombinatorics

/-! ### Computable `O(log³ nextId)` Same-Layer Range Extraction on `GreedyETT` -/

section RangeExtraction

variable {α : Type} [LinearOrder α]

/-- Largest interval `J` in a finish-monotone `AVLTree (StartOrd α)` satisfying `J ≤ B`. -/
@[expose] def avlLastIntervalLeWithCost (B : Interval α) :
    AVLTree (StartOrd α) → Option (Interval α) × ℕ
  | .nil => (none, 1)
  | .node k _ l r =>
    if k.val ≤ B then
      let res := avlLastIntervalLeWithCost B r
      (some (res.1.getD k.val), res.2 + 1)
    else
      let res := avlLastIntervalLeWithCost B l
      (res.1, res.2 + 1)

/-- Correctness and `O(height)` visit bound for `avlLastIntervalLeWithCost`. -/
theorem avlLastIntervalLeWithCost_spec {t : AVLTree (StartOrd α)} (hv : t.Valid)
    (hfin : ∀ a ∈ t.elements, ∀ b ∈ t.elements, a < b → a.val.finish < b.val.finish)
    (B : Interval α) :
    let res := avlLastIntervalLeWithCost B t
    (res.1 = none ↔ ∀ k ∈ t.elements, B < k.val) ∧
    (∀ m, res.1 = some m →
      StartOrd.mk m ∈ t.elements ∧ m ≤ B ∧
      ∀ k ∈ t.elements, k.val ≤ B → k ≤ StartOrd.mk m) ∧
    res.2 ≤ t.cachedHeight + 1 := by
  induction t with
  | nil => simp [avlLastIntervalLeWithCost]
  | node k h l r ihl ihr =>
    obtain ⟨⟨hol, hor, hl_lt, hr_gt⟩, ⟨hh, hcl, hcr⟩, ⟨_, _, hbl, hbr⟩⟩ := hv
    have hvl : l.Valid := ⟨hol, hcl, hbl⟩
    have hvr : r.Valid := ⟨hor, hcr, hbr⟩
    have hfin_l : ∀ a ∈ l.elements, ∀ b ∈ l.elements, a < b → a.val.finish < b.val.finish :=
      fun a ha b hb => hfin a (by simp [ha]) b (by simp [hb])
    have hfin_r : ∀ a ∈ r.elements, ∀ b ∈ r.elements, a < b → a.val.finish < b.val.finish :=
      fun a ha b hb => hfin a (by simp [ha]) b (by simp [hb])
    simp only [avlLastIntervalLeWithCost]
    split_ifs with hkB
    · obtain ⟨hnone, hsome, hcost⟩ := ihr hvr hfin_r
      refine ⟨?_, fun m hm => ?_, by change _ + 1 ≤ h + 1; omega⟩
      · constructor
        · intro h0; cases h0
        · intro hall; exact absurd hkB (not_le_of_gt (hall k (by simp)))
      · simp only [Option.some.injEq] at hm
        cases hrres : (avlLastIntervalLeWithCost B r).1 with
        | none =>
          rw [hrres] at hm; simp only [Option.getD_none] at hm; subst hm
          have hrn := hnone.mp hrres
          refine ⟨by simp, hkB, fun y hy hyB => ?_⟩
          simp only [AVLTree.mem_elements_node] at hy
          rcases hy with rfl | hyl | hyr
          · exact le_rfl
          · exact le_of_lt (hl_lt y hyl)
          · exact absurd hyB (not_le_of_gt (hrn y hyr))
        | some mr =>
          rw [hrres] at hm; simp only [Option.getD_some] at hm; subst hm
          obtain ⟨hmr_el, hmr_B, hmr_max⟩ := hsome mr hrres
          have hk_mr : k < StartOrd.mk mr := hr_gt ⟨mr⟩ hmr_el
          refine ⟨by simp [hmr_el], hmr_B, fun y hy hyB => ?_⟩
          simp only [AVLTree.mem_elements_node] at hy
          rcases hy with rfl | hyl | hyr
          · exact le_of_lt hk_mr
          · exact le_of_lt (lt_trans (hl_lt y hyl) hk_mr)
          · exact hmr_max y hyr hyB
    · obtain ⟨hnone, hsome, hcost⟩ := ihl hvl hfin_l
      have hBk : B < k.val := lt_of_not_ge hkB
      refine ⟨?_, fun m hm => ?_, by change _ + 1 ≤ h + 1; omega⟩
      · rw [hnone]
        constructor
        · intro hl y hy
          simp only [AVLTree.mem_elements_node] at hy
          rcases hy with rfl | hyl | hyr
          · exact hBk
          · exact hl y hyl
          · exact lt_trans hBk (Interval.lt_of_finish_lt
              (hfin k (by simp) y (by simp [hyr]) (hr_gt y hyr)))
        · intro hall y hy; exact hall y (by simp [hy])
      · obtain ⟨hm_el, hm_B, hm_max⟩ := hsome m hm
        refine ⟨by simp [hm_el], hm_B, fun y hy hyB => ?_⟩
        simp only [AVLTree.mem_elements_node] at hy
        rcases hy with rfl | hyl | hyr
        · exact absurd hyB (not_le_of_gt hBk)
        · exact hm_max y hyl hyB
        · exact absurd hyB (not_le_of_gt (lt_trans hBk (Interval.lt_of_finish_lt
            (hfin k (by simp) y (by simp [hyr]) (hr_gt y hyr)))))

/-- Walk `t : AVLTree (StartOrd α)` using `g.depthWithCost` to find the largest interval `J` in `t`
with `dTarget ≤ greedyDepth A J`, in `O(height * log² nextId)` visits. -/
@[expose] def avlLastDepthGeWithCost (g : GreedyETT α) (dTarget : ℕ) :
    AVLTree (StartOrd α) → Option (Interval α) × ℕ
  | .nil => (none, 1)
  | .node k _ l r =>
    let dk := g.depthWithCost k.val
    if dTarget ≤ dk.1.getD 0 then
      let res := avlLastDepthGeWithCost g dTarget r
      (some (res.1.getD k.val), dk.2 + res.2 + 1)
    else
      let res := avlLastDepthGeWithCost g dTarget l
      (res.1, dk.2 + res.2 + 1)

/-- Correctness and `O(height * log² nextId)` visit bound for `avlLastDepthGeWithCost`. -/
theorem avlLastDepthGeWithCost_spec {A : Finset (Interval α)} {g : GreedyETT α} (hr : g.Rep A)
    (dTarget : ℕ) {t : AVLTree (StartOrd α)} (hv : t.Valid)
    (hsub : ∀ k ∈ t.elements, k.val ∈ A) :
    let res := avlLastDepthGeWithCost g dTarget t
    (res.1 = none ↔ ∀ k ∈ t.elements, greedyDepth A k.val < dTarget) ∧
    (∀ m, res.1 = some m →
      StartOrd.mk m ∈ t.elements ∧ dTarget ≤ greedyDepth A m ∧
      ∀ k ∈ t.elements, dTarget ≤ greedyDepth A k.val → k ≤ StartOrd.mk m) ∧
    res.2 ≤ (t.cachedHeight + 1) * (12 * (Nat.log 2 (g.tour.nextId + 2) + 1) ^ 2 + 1) := by
  induction t with
  | nil => simp [avlLastDepthGeWithCost]
  | node k h l r ihl ihr =>
    obtain ⟨⟨hol, hor, hl_lt, hr_gt⟩, ⟨hh, hcl, hcr⟩, ⟨_, _, hbl, hbr⟩⟩ := hv
    have hvl : l.Valid := ⟨hol, hcl, hbl⟩
    have hvr : r.Valid := ⟨hor, hcr, hbr⟩
    have hsub_l : ∀ x ∈ l.elements, x.val ∈ A := fun x hx => hsub x (by simp [hx])
    have hsub_r : ∀ x ∈ r.elements, x.val ∈ A := fun x hx => hsub x (by simp [hx])
    have hkA : k.val ∈ A := hsub k (by simp)
    obtain ⟨hdk_val, hdk_c⟩ := g.depthWithCost_spec hr hkA
    have hmono_d : ∀ x ∈ (AVLTree.node k h l r).elements, ∀ y ∈ (AVLTree.node k h l r).elements,
        x < y → greedyDepth A y.val ≤ greedyDepth A x.val := by
      intro x hx y hy hxy
      have hxA := hsub x hx
      have hyA := hsub y hy
      exact greedyDepth_antitone
        (Interval.finish_le_of_le (le_of_lt ((hr.order_iff hxA hyA).mpr hxy)))
    simp only [avlLastDepthGeWithCost, hdk_val, Option.getD_some]
    split_ifs with hkd
    · obtain ⟨hnone, hsome, hcost⟩ := ihr hvr hsub_r
      refine ⟨?_, fun m hm => ?_, ?_⟩
      · constructor
        · intro h0; cases h0
        · intro hall; exact absurd hkd (not_le_of_gt (hall k (by simp)))
      · simp only [Option.some.injEq] at hm
        cases hrres : (avlLastDepthGeWithCost g dTarget r).1 with
        | none =>
          rw [hrres] at hm; simp only [Option.getD_none] at hm; subst hm
          have hrn := hnone.mp hrres
          refine ⟨by simp, hkd, fun y hy hyd => ?_⟩
          simp only [AVLTree.mem_elements_node] at hy
          rcases hy with rfl | hyl | hyr
          · exact le_rfl
          · exact le_of_lt (hl_lt y hyl)
          · exact absurd hyd (not_le_of_gt (hrn y hyr))
        | some mr =>
          rw [hrres] at hm; simp only [Option.getD_some] at hm; subst hm
          obtain ⟨hmr_el, hmr_d, hmr_max⟩ := hsome mr hrres
          have hk_mr : k < StartOrd.mk mr := hr_gt ⟨mr⟩ hmr_el
          refine ⟨by simp [hmr_el], hmr_d, fun y hy hyd => ?_⟩
          simp only [AVLTree.mem_elements_node] at hy
          rcases hy with rfl | hyl | hyr
          · exact le_of_lt hk_mr
          · exact le_of_lt (lt_trans (hl_lt y hyl) hk_mr)
          · exact hmr_max y hyr hyd
      · have hrh : r.cachedHeight + 1 ≤ h := by omega
        change (g.depthWithCost k.val).2 + (avlLastDepthGeWithCost g dTarget r).2 + 1 ≤
          (h + 1) * (12 * (Nat.log 2 (g.tour.nextId + 2) + 1) ^ 2 + 1)
        nlinarith only [hdk_c, hcost, hrh]
    · obtain ⟨hnone, hsome, hcost⟩ := ihl hvl hsub_l
      have hkd_lt : greedyDepth A k.val < dTarget := lt_of_not_ge hkd
      refine ⟨?_, fun m hm => ?_, ?_⟩
      · rw [hnone]
        constructor
        · intro hl y hy
          simp only [AVLTree.mem_elements_node] at hy
          rcases hy with rfl | hyl | hyr
          · exact hkd_lt
          · exact hl y hyl
          · exact lt_of_le_of_lt (hmono_d k (by simp) y (by simp [hyr]) (hr_gt y hyr)) hkd_lt
        · intro hall y hy; exact hall y (by simp [hy])
      · obtain ⟨hm_el, hm_d, hm_max⟩ := hsome m hm
        refine ⟨by simp [hm_el], hm_d, fun y hy hyd => ?_⟩
        simp only [AVLTree.mem_elements_node] at hy
        rcases hy with rfl | hyl | hyr
        · exact absurd hyd (not_le_of_gt hkd_lt)
        · exact hm_max y hyl hyd
        · exact absurd hyd (not_le_of_gt
            (lt_of_le_of_lt (hmono_d k (by simp) y (by simp [hyr]) (hr_gt y hyr)) hkd_lt))
      · have hlh : l.cachedHeight + 1 ≤ h := by omega
        change (g.depthWithCost k.val).2 + (avlLastDepthGeWithCost g dTarget l).2 + 1 ≤
          (h + 1) * (12 * (Nat.log 2 (g.tour.nextId + 2) + 1) ^ 2 + 1)
        nlinarith only [hdk_c, hcost, hlh]

/-- A same-layer Euler-tour switching rectangle `(depth, pre(I₁), post(I₂))`. -/
structure SwitchRect where
  /-- Common layer depth `d ≥ 1`. -/
  depth : ℕ
  /-- Left Euler-tour endpoint `pre(I₁)`. -/
  preLo : ℕ
  /-- Right Euler-tour endpoint `post(I₂)` (repaired from `main.tex:714`). -/
  postHi : ℕ
  deriving DecidableEq

/-- Compute the at-most-two same-layer `SwitchRect`s for buffer interval `B` against `GreedyETT`
in `O(log³ nextId)` visits. -/
@[expose] def directSwitchRangesWithCost (B : Interval α) (g : GreedyETT α) :
    List SwitchRect × ℕ :=
  let jMax := avlLastIntervalLeWithCost B g.front
  let qLo := match jMax.1 with
    | none =>
      let m := avlMinWithCost g.front
      (m.1.map StartOrd.val, m.2)
    | some Jm => avlFirstFinishGtWithCost Jm.start g.front
  let qHi := avlLastFinishLeWithCost B.start g.front
  match qLo.1, qHi.1 with
  | some I_lo, some I_hi =>
    if I_lo ≤ I_hi then
      let dLo := g.depthWithCost I_lo
      let dHi := g.depthWithCost I_hi
      let d1 := dLo.1.getD 0
      let d2 := dHi.1.getD 0
      if d1 = d2 then
        let pp1 := g.prePostWithCost I_lo
        let pp2 := g.prePostWithCost I_hi
        match pp1.1, pp2.1 with
        | some (pre1, _), some (_, post2) =>
          ([⟨d1, pre1, post2⟩], jMax.2 + qLo.2 + qHi.2 + dLo.2 + dHi.2 + pp1.2 + pp2.2)
        | _, _ => ([], jMax.2 + qLo.2 + qHi.2 + dLo.2 + dHi.2 + pp1.2 + pp2.2)
      else
        let m1 := avlLastDepthGeWithCost g d1 g.front
        match m1.1 with
        | none => ([], jMax.2 + qLo.2 + qHi.2 + dLo.2 + dHi.2 + m1.2)
        | some Im1 =>
          let m2 := avlSuccWithCost ⟨Im1⟩ g.front
          match m2.1 with
          | none => ([], jMax.2 + qLo.2 + qHi.2 + dLo.2 + dHi.2 + m1.2 + m2.2)
          | some sm2 =>
            let ppLo := g.prePostWithCost I_lo
            let ppM1 := g.prePostWithCost Im1
            let ppM2 := g.prePostWithCost sm2.val
            let ppHi := g.prePostWithCost I_hi
            match ppLo.1, ppM1.1, ppM2.1, ppHi.1 with
            | some (preLo, _), some (_, postM1), some (preM2, _), some (_, postHi) =>
              ([⟨d1, preLo, postM1⟩, ⟨d2, preM2, postHi⟩],
                jMax.2 + qLo.2 + qHi.2 + dLo.2 + dHi.2 + m1.2 + m2.2 +
                  ppLo.2 + ppM1.2 + ppM2.2 + ppHi.2)
            | _, _, _, _ =>
              ([], jMax.2 + qLo.2 + qHi.2 + dLo.2 + dHi.2 + m1.2 + m2.2 +
                ppLo.2 + ppM1.2 + ppM2.2 + ppHi.2)
    else ([], jMax.2 + qLo.2 + qHi.2)
  | _, _ => ([], jMax.2 + qLo.2 + qHi.2)

/-- Helper: characterize the `[I_lo, I_hi]` bounds found in `directSwitchRangesWithCost`. -/
private theorem directSwitch_endpoints_spec {D : Finset (Interval α)} {g : GreedyETT α}
    (hr : g.Rep (activeSet D)) (B : Interval α) :
    let jMax := (avlLastIntervalLeWithCost B g.front).1
    let qLo := match jMax with
      | none => (avlMinWithCost g.front).1.map StartOrd.val
      | some Jm => (avlFirstFinishGtWithCost Jm.start g.front).1
    let qHi := (avlLastFinishLeWithCost B.start g.front).1
    (∀ I_lo I_hi, qLo = some I_lo → qHi = some I_hi → I_lo ≤ I_hi →
      DirectlyWantsToSwitch D I_lo B ∧ DirectlyWantsToSwitch D I_hi B ∧
      ∀ U, DirectlyWantsToSwitch D U B → I_lo ≤ U ∧ U ≤ I_hi) ∧
    ((∀ I_lo I_hi, qLo = some I_lo → qHi = some I_hi → ¬ I_lo ≤ I_hi) →
      ∀ U, ¬ DirectlyWantsToSwitch D U B) := by
  have ⟨_, hfv, hfel, _, _, _, _, _⟩ := hr
  have hfin := hr.front_finish_mono
  obtain ⟨hj_none, hj_some, _⟩ := avlLastIntervalLeWithCost_spec hfv hfin B
  obtain ⟨hhi_none, hhi_some, _⟩ := avlLastFinishLeWithCost_spec hfv hfin B.start
  have hj_char :
      ((avlLastIntervalLeWithCost B g.front).1 = none → ∀ J ∈ activeSet D, ¬ J ≤ B) ∧
      (∀ Jm, (avlLastIntervalLeWithCost B g.front).1 = some Jm →
        Jm ∈ activeSet D ∧ Jm ≤ B ∧ ∀ J ∈ activeSet D, J ≤ B → J ≤ Jm) := by
    constructor
    · intro hn J hJA hJB
      exact not_le_of_gt (hj_none.mp hn ⟨J⟩ (hfel ▸ Finset.mem_image.mpr ⟨J, hJA, rfl⟩)) hJB
    · intro Jm hJm
      obtain ⟨hel, hleB, hmax⟩ := hj_some Jm hJm
      rw [hfel, Finset.mem_image] at hel
      obtain ⟨x, hxA, hxeq⟩ := hel
      cases hxeq
      refine ⟨hxA, hleB, fun J hJA hJB => ?_⟩
      have hle := hmax ⟨J⟩ (hfel ▸ Finset.mem_image.mpr ⟨J, hJA, rfl⟩) hJB
      rcases eq_or_lt_of_le hle with h | h
      · cases h; exact le_rfl
      · exact le_of_lt ((hr.order_iff hJA hxA).mpr h)
  have hhi_char :
      ((avlLastFinishLeWithCost B.start g.front).1 = none →
        ∀ U ∈ activeSet D, ¬ U.finish ≤ B.start) ∧
      (∀ I_hi, (avlLastFinishLeWithCost B.start g.front).1 = some I_hi →
        I_hi ∈ activeSet D ∧ I_hi.finish ≤ B.start ∧
        ∀ U ∈ activeSet D, U.finish ≤ B.start → U ≤ I_hi) := by
    constructor
    · intro hn U hUA hUle
      exact not_le_of_gt (hhi_none.mp hn ⟨U⟩ (hfel ▸ Finset.mem_image.mpr ⟨U, hUA, rfl⟩)) hUle
    · intro I_hi hHi
      obtain ⟨hel, hle, hmax⟩ := hhi_some I_hi hHi
      rw [hfel, Finset.mem_image] at hel
      obtain ⟨x, hxA, hxeq⟩ := hel
      cases hxeq
      refine ⟨hxA, hle, fun U hUA hUle => ?_⟩
      have hle' := hmax ⟨U⟩ (hfel ▸ Finset.mem_image.mpr ⟨U, hUA, rfl⟩) hUle
      rcases eq_or_lt_of_le hle' with h | h
      · cases h; exact le_rfl
      · exact le_of_lt ((hr.order_iff hUA hxA).mpr h)
  dsimp only
  generalize hj_eq : (avlLastIntervalLeWithCost B g.front).1 = jMax
  rw [hj_eq] at hj_char
  clear hj_eq
  have hsw_iff : ∀ U, DirectlyWantsToSwitch D U B ↔
      U ∈ activeSet D ∧ U.finish ≤ B.start ∧
      Option.elim jMax True (fun Jm => Jm.start < U.finish) := by
    intro U
    rw [directlyWantsToSwitch_iff_bounds]
    cases jMax with
    | none =>
      constructor
      · rintro ⟨hUA, hfinU, _⟩; exact ⟨hUA, hfinU, trivial⟩
      · rintro ⟨hUA, hfinU, _⟩
        exact ⟨hUA, hfinU, fun J hJA hJB => False.elim (hj_char.1 rfl J hJA hJB)⟩
    | some Jm =>
      have hJm := hj_char.2 Jm rfl
      constructor
      · rintro ⟨hUA, hfinU, hall⟩; exact ⟨hUA, hfinU, hall Jm hJm.1 hJm.2.1⟩
      · rintro ⟨hUA, hfinU, hgt⟩
        refine ⟨hUA, hfinU, fun J hJA hJB => ?_⟩
        have hle := hJm.2.2 J hJA hJB
        have hst : J.start ≤ Jm.start := by
          rcases eq_or_lt_of_le hle with rfl | hlt
          · exact le_rfl
          · exact le_of_lt ((activeSet_order_equiv hJA hJm.1).1.mp hlt)
        exact lt_of_le_of_lt hst hgt
  set qLo := match jMax with
    | none => (avlMinWithCost g.front).1.map StartOrd.val
    | some Jm => (avlFirstFinishGtWithCost Jm.start g.front).1
  have hlo_char :
      (qLo = none → ∀ U ∈ activeSet D, ¬ Option.elim jMax True (fun Jm => Jm.start < U.finish)) ∧
      (∀ I_lo, qLo = some I_lo → I_lo ∈ activeSet D ∧
        Option.elim jMax True (fun Jm => Jm.start < I_lo.finish) ∧
        ∀ U ∈ activeSet D, Option.elim jMax True (fun Jm => Jm.start < U.finish) → I_lo ≤ U) := by
    dsimp only [qLo]
    cases jMax with
    | none =>
      obtain ⟨hmn, hms, _⟩ := avlMinWithCost_spec hfv
      constructor
      · intro hn U hUA _
        cases hm : (avlMinWithCost g.front).1 with
        | none =>
          have hemp := hmn.mp hm
          rw [hfel] at hemp
          exact Finset.notMem_empty (StartOrd.mk U)
            (hemp ▸ Finset.mem_image.mpr ⟨U, hUA, rfl⟩)
        | some _ => rw [hm] at hn; cases hn
      · intro I_lo hm
        cases hmv : (avlMinWithCost g.front).1 with
        | none => rw [hmv] at hm; cases hm
        | some s =>
          rw [hmv] at hm; simp only [Option.map_some, Option.some.injEq] at hm
          obtain ⟨hs_el, hs_min⟩ := hms s hmv
          rw [hfel, Finset.mem_image] at hs_el
          obtain ⟨x, hxA, hxeq⟩ := hs_el
          subst hxeq; cases hm
          refine ⟨hxA, trivial, fun U hUA _ => ?_⟩
          have hle := hs_min ⟨U⟩ (hfel ▸ Finset.mem_image.mpr ⟨U, hUA, rfl⟩)
          rcases eq_or_lt_of_le hle with h | h
          · cases h; exact le_rfl
          · exact le_of_lt ((hr.order_iff hxA hUA).mpr h)
    | some Jm =>
      obtain ⟨hfn, hfs, _⟩ := avlFirstFinishGtWithCost_spec hfv hfin Jm.start
      constructor
      · intro hn U hUA hlt
        exact not_lt_of_ge (hfn.mp hn ⟨U⟩ (hfel ▸ Finset.mem_image.mpr ⟨U, hUA, rfl⟩)) hlt
      · intro I_lo hm
        obtain ⟨hel, hgt, hmin⟩ := hfs I_lo hm
        rw [hfel, Finset.mem_image] at hel
        obtain ⟨x, hxA, hxeq⟩ := hel
        cases hxeq
        refine ⟨hxA, hgt, fun U hUA hlt => ?_⟩
        have hle := hmin ⟨U⟩ (hfel ▸ Finset.mem_image.mpr ⟨U, hUA, rfl⟩) hlt
        rcases eq_or_lt_of_le hle with h | h
        · cases h; exact le_rfl
        · exact le_of_lt ((hr.order_iff hxA hUA).mpr h)
  constructor
  · intro I_lo I_hi hLo hHi hle
    obtain ⟨hLoA, hLo_lb, hLo_min⟩ := hlo_char.2 I_lo hLo
    obtain ⟨hHiA, hHi_ub, hHi_max⟩ := hhi_char.2 I_hi hHi
    have hLo_ub : I_lo.finish ≤ B.start := le_trans (Interval.finish_le_of_le hle) hHi_ub
    have hHi_lb : Option.elim jMax True (fun Jm => Jm.start < I_hi.finish) := by
      cases jMax with
      | none => trivial
      | some Jm => exact lt_of_lt_of_le hLo_lb (Interval.finish_le_of_le hle)
    refine ⟨(hsw_iff I_lo).mpr ⟨hLoA, hLo_ub, hLo_lb⟩,
      (hsw_iff I_hi).mpr ⟨hHiA, hHi_ub, hHi_lb⟩, fun U hU => ?_⟩
    obtain ⟨hUA, hUub, hUlb⟩ := (hsw_iff U).mp hU
    exact ⟨hLo_min U hUA hUlb, hHi_max U hUA hUub⟩
  · intro hno U hU
    obtain ⟨hUA, hUub, hUlb⟩ := (hsw_iff U).mp hU
    cases hLo : qLo with
    | none => exact hlo_char.1 hLo U hUA hUlb
    | some I_lo =>
      cases hHi : (avlLastFinishLeWithCost B.start g.front).1 with
      | none => exact hhi_char.1 hHi U hUA hUub
      | some I_hi =>
        exact hno I_lo I_hi hLo hHi
          (le_trans ((hlo_char.2 I_lo hLo).2.2 U hUA hUlb)
            ((hhi_char.2 I_hi hHi).2.2 U hUA hUub))

/-- Exact specification and `O(log³ nextId)` visit bound for `directSwitchRangesWithCost`:
for every `V ∈ activeSet D` (at Euler-tour index `preV`) and every depth threshold `d'`,
`V` has an ancestor `U ∈ greedyChain (activeSet D) V` with `d' ≤ greedyDepth (activeSet D) U`
that directly wants to switch to `B` IF AND ONLY IF some `r ∈ res.1` satisfies
`d' ≤ r.depth ∧ r.depth ≤ greedyDepth (activeSet D) V ∧ r.preLo ≤ preV ∧ preV ≤ r.postHi`. -/
theorem directSwitchRangesWithCost_spec {D : Finset (Interval α)} {g : GreedyETT α}
    (hr : g.Rep (activeSet D)) (B : Interval α) :
    let res := directSwitchRangesWithCost B g
    res.1.length ≤ 2 ∧
    (∀ V ∈ activeSet D, ∀ preV d',
      (greedyFullTour (activeSet D))[preV]? = some (.enter V) →
      ((∃ r ∈ res.1, d' ≤ r.depth ∧ r.depth ≤ greedyDepth (activeSet D) V ∧
          r.preLo ≤ preV ∧ preV ≤ r.postHi) ↔
       ∃ U ∈ greedyChain (activeSet D) V,
         d' ≤ greedyDepth (activeSet D) U ∧ DirectlyWantsToSwitch D U B)) ∧
    res.2 ≤ 150 * (Nat.log 2 (g.tour.nextId + 2) + 1) ^ 3 := by
  have ⟨_, hfv, hfel, _, _, _, _, _⟩ := hr
  have hfin := hr.front_finish_mono
  have hfh : g.front.cachedHeight ≤ 2 * Nat.log 2 (g.tour.nextId + 2) := by
    have h1 := avl_cachedHeight_le_two_mul_log hfv
    have h2 : g.front.elements.card ≤ g.tour.nextId := by
      rw [hfel, Finset.card_image_of_injective _ (fun _ _ h => by cases h; rfl)]
      exact hr.card_le_nextId
    exact h1.trans (Nat.mul_le_mul_left 2 (Nat.log_mono_right (by omega)))
  have hL : 1 ≤ Nat.log 2 (g.tour.nextId + 2) + 1 := by omega
  have hLsq : Nat.log 2 (g.tour.nextId + 2) + 1 ≤ (Nat.log 2 (g.tour.nextId + 2) + 1) ^ 2 := by
    nlinarith only [hL]
  have hLcu : (Nat.log 2 (g.tour.nextId + 2) + 1) ^ 2 ≤
      (Nat.log 2 (g.tour.nextId + 2) + 1) ^ 3 := by nlinarith only [hL, hLsq]
  have hj_c := (avlLastIntervalLeWithCost_spec hfv hfin B).2.2
  have hqHi_c := (avlLastFinishLeWithCost_spec hfv hfin B.start).2.2
  have hqLo_c : (match (avlLastIntervalLeWithCost B g.front).1 with
      | none => let m := avlMinWithCost g.front; (m.1.map StartOrd.val, m.2)
      | some Jm => avlFirstFinishGtWithCost Jm.start g.front).2 ≤ g.front.cachedHeight + 1 := by
    cases (avlLastIntervalLeWithCost B g.front).1 with
    | none => exact (avlMinWithCost_spec hfv).2.2
    | some Jm => exact (avlFirstFinishGtWithCost_spec hfv hfin Jm.start).2.2
  have hend := directSwitch_endpoints_spec hr B
  dsimp only at hend
  set qLoPair := match (avlLastIntervalLeWithCost B g.front).1 with
    | none => let m := avlMinWithCost g.front; (m.1.map StartOrd.val, m.2)
    | some Jm => avlFirstFinishGtWithCost Jm.start g.front with hqLo_def
  have hqLo1_eq : qLoPair.1 = match (avlLastIntervalLeWithCost B g.front).1 with
      | none => (avlMinWithCost g.front).1.map StartOrd.val
      | some Jm => (avlFirstFinishGtWithCost Jm.start g.front).1 := by
    rw [hqLo_def]; cases (avlLastIntervalLeWithCost B g.front).1 <;> rfl
  have hdepth_pos : ∀ X ∈ activeSet D, 1 ≤ greedyDepth (activeSet D) X := fun X _ => by
    rw [greedyDepth_eq_length]
    cases hc : greedyChain (activeSet D) X with
    | nil => have := greedyChain_head? (activeSet D) X; rw [hc] at this; cases this
    | cons _ _ => simp
  have hchain_sub : ∀ V ∈ activeSet D, ∀ U ∈ greedyChain (activeSet D) V, U ∈ activeSet D :=
    fun V hVA U hU => greedyChain_subset hVA U hU
  by_cases hne : ∃ I_lo I_hi, qLoPair.1 = some I_lo ∧
      (avlLastFinishLeWithCost B.start g.front).1 = some I_hi ∧ I_lo ≤ I_hi
  · obtain ⟨I_lo, I_hi, hLo, hHi, hle⟩ := hne
    obtain ⟨hswLo, hswHi, hbd⟩ := hend.1 I_lo I_hi (hqLo1_eq ▸ hLo) hHi hle
    have hLoA : I_lo ∈ activeSet D := hswLo.1
    have hHiA : I_hi ∈ activeSet D := hswHi.1
    obtain ⟨hdLo_eq, hdLo_c⟩ := g.depthWithCost_spec hr hLoA
    obtain ⟨hdHi_eq, hdHi_c⟩ := g.depthWithCost_spec hr hHiA
    have hprop := (prop_switching_ranges D B).2.2.2 I_lo I_hi hswLo hswHi hbd
    dsimp only at hprop
    rcases hprop with ⟨hd_eq, hiff_single⟩ | ⟨hd_succ, hiff_two⟩
    · -- Single layer `d`
      obtain ⟨pre1, post1, hpp1_eq, hpre1, _, _, hpp1_c⟩ := g.prePostWithCost_spec hr hLoA
      obtain ⟨pre2, post2, hpp2_eq, _, hpost2, _, hpp2_c⟩ := g.prePostWithCost_spec hr hHiA
      have hres_eq : directSwitchRangesWithCost B g =
          ([⟨greedyDepth (activeSet D) I_lo, pre1, post2⟩],
            (avlLastIntervalLeWithCost B g.front).2 + qLoPair.2 +
              (avlLastFinishLeWithCost B.start g.front).2 +
              (g.depthWithCost I_lo).2 + (g.depthWithCost I_hi).2 +
              (g.prePostWithCost I_lo).2 + (g.prePostWithCost I_hi).2) := by
        unfold directSwitchRangesWithCost
        dsimp only
        rw [← hqLo_def, hLo, hHi]
        simp only [hle, ↓reduceIte, hdLo_eq, hdHi_eq, Option.getD_some, hd_eq,
          hpp1_eq, hpp2_eq]
      dsimp only
      rw [hres_eq]
      dsimp only
      refine ⟨by simp, fun V hVA preV d' hpreV => ?_, ?_⟩
      · simp only [List.mem_singleton, exists_eq_left]
        constructor
        · rintro ⟨hd'_le, hd_leV, hpreLo, hpreHi⟩
          have hrect := (sameLayer_rect_iff hLoA hHiA hVA (hdepth_pos I_lo hLoA) rfl hd_eq.symm
            hd_leV hpre1 hpost2 hpreV).mp ⟨hpreLo, hpreHi⟩
          obtain ⟨U, hUA, hUch, hUd, h1U, hU2⟩ := hrect
          exact ⟨U, hUch, by omega, (hiff_single U hUA).mpr ⟨by omega, h1U, hU2⟩⟩
        · rintro ⟨U, hUch, hd'_le, hUsw⟩
          have hUA := hchain_sub V hVA U hUch
          obtain ⟨hUd, h1U, hU2⟩ := (hiff_single U hUA).mp hUsw
          have hU_leV : greedyDepth (activeSet D) U ≤ greedyDepth (activeSet D) V :=
            greedyDepth_le_of_mem_greedyChain hUch
          have hrect := (sameLayer_rect_iff hLoA hHiA hVA (hdepth_pos I_lo hLoA) rfl hd_eq.symm
            (by omega) hpre1 hpost2 hpreV).mpr ⟨U, hUA, hUch, by omega, h1U, hU2⟩
          exact ⟨by omega, by omega, hrect.1, hrect.2⟩
      · nlinarith only [hj_c, hqLo_c, hqHi_c, hfh, hdLo_c, hdHi_c, hpp1_c, hpp2_c, hLsq, hLcu]
    · -- Two layers `d + 1` (suffix `[I_lo, Im1]`) and `d` (prefix `[Im2, I_hi]`)
      set d := greedyDepth (activeSet D) I_hi
      have hne_d : greedyDepth (activeSet D) I_lo ≠ d := by omega
      have hsub_front : ∀ k ∈ g.front.elements, k.val ∈ activeSet D := fun k hk => by
        rw [hfel, Finset.mem_image] at hk
        obtain ⟨x, hx, rfl⟩ := hk; exact hx
      obtain ⟨hm1_none, hm1_some, hm1_c⟩ :=
        avlLastDepthGeWithCost_spec hr (greedyDepth (activeSet D) I_lo) hfv hsub_front
      have hm1_ne :
          (avlLastDepthGeWithCost g (greedyDepth (activeSet D) I_lo) g.front).1 ≠ none := by
        intro hn
        have := hm1_none.mp hn ⟨I_lo⟩ (hfel ▸ Finset.mem_image.mpr ⟨I_lo, hLoA, rfl⟩)
        dsimp only at this
        omega
      cases hm1 : (avlLastDepthGeWithCost g (greedyDepth (activeSet D) I_lo) g.front).1 with
      | none => exact absurd hm1 hm1_ne
      | some Im1 =>
        obtain ⟨hIm1_el, hIm1_dge, hIm1_max⟩ := hm1_some Im1 hm1
        have hIm1A : Im1 ∈ activeSet D := hsub_front ⟨Im1⟩ hIm1_el
        have hLo_le_m1 : I_lo ≤ Im1 := by
          have hle1 := hIm1_max ⟨I_lo⟩ (hfel ▸ Finset.mem_image.mpr ⟨I_lo, hLoA, rfl⟩) le_rfl
          rcases eq_or_lt_of_le hle1 with h | h
          · cases h; exact le_rfl
          · exact le_of_lt ((hr.order_iff hLoA hIm1A).mpr h)
        have hIm1_d : greedyDepth (activeSet D) Im1 = greedyDepth (activeSet D) I_lo := by
          have h1 := greedyDepth_antitone (S := activeSet D) (Interval.finish_le_of_le hLo_le_m1)
          omega
        have hm1_lt_hi : Im1 < I_hi := by
          by_contra hge
          have := greedyDepth_antitone (S := activeSet D)
            (Interval.finish_le_of_le (le_of_not_gt hge))
          omega
        obtain ⟨hm2_none, hm2_some, hm2_c⟩ := avlSuccWithCost_spec ⟨Im1⟩ hfv
        have hm2_ne : (avlSuccWithCost ⟨Im1⟩ g.front).1 ≠ none := by
          intro hn
          have h1 := hm2_none hn ⟨I_hi⟩ (hfel ▸ Finset.mem_image.mpr ⟨I_hi, hHiA, rfl⟩)
          exact not_le_of_gt ((hr.order_iff hIm1A hHiA).mp hm1_lt_hi) h1
        cases hm2 : (avlSuccWithCost ⟨Im1⟩ g.front).1 with
        | none => exact absurd hm2 hm2_ne
        | some sm2 =>
          obtain ⟨hIm2_el, hm1_lt_m2, hm2_min⟩ := hm2_some sm2 hm2
          have hIm2A : sm2.val ∈ activeSet D := hsub_front sm2 hIm2_el
          have hm1_lt_m2' : Im1 < sm2.val := (hr.order_iff hIm1A hIm2A).mpr hm1_lt_m2
          have hm2_le_hi : sm2.val ≤ I_hi := by
            have hle2 := hm2_min ⟨I_hi⟩ (hfel ▸ Finset.mem_image.mpr ⟨I_hi, hHiA, rfl⟩)
              ((hr.order_iff hIm1A hHiA).mp hm1_lt_hi)
            rcases eq_or_lt_of_le hle2 with h | h
            · cases h; exact le_rfl
            · exact le_of_lt ((hr.order_iff hIm2A hHiA).mpr h)
          have hIm2_d : greedyDepth (activeSet D) sm2.val = d := by
            have hge : d ≤ greedyDepth (activeSet D) sm2.val :=
              greedyDepth_antitone (S := activeSet D) (Interval.finish_le_of_le hm2_le_hi)
            have hlt : greedyDepth (activeSet D) sm2.val < greedyDepth (activeSet D) I_lo := by
              by_contra hge2
              have hle3 := hIm1_max sm2 hIm2_el (le_of_not_gt hge2)
              exact not_lt_of_ge hle3 hm1_lt_m2
            omega
          obtain ⟨preLo, _, hppLo_eq, hpreLo, _, _, hppLo_c⟩ := g.prePostWithCost_spec hr hLoA
          obtain ⟨_, postM1, hppM1_eq, _, hpostM1, _, hppM1_c⟩ := g.prePostWithCost_spec hr hIm1A
          obtain ⟨preM2, _, hppM2_eq, hpreM2, _, _, hppM2_c⟩ := g.prePostWithCost_spec hr hIm2A
          obtain ⟨_, postHi, hppHi_eq, _, hpostHi, _, hppHi_c⟩ := g.prePostWithCost_spec hr hHiA
          have hres_eq : directSwitchRangesWithCost B g =
              ([⟨greedyDepth (activeSet D) I_lo, preLo, postM1⟩, ⟨d, preM2, postHi⟩],
                (avlLastIntervalLeWithCost B g.front).2 + qLoPair.2 +
                  (avlLastFinishLeWithCost B.start g.front).2 +
                  (g.depthWithCost I_lo).2 + (g.depthWithCost I_hi).2 +
                  (avlLastDepthGeWithCost g (greedyDepth (activeSet D) I_lo) g.front).2 +
                  (avlSuccWithCost ⟨Im1⟩ g.front).2 +
                  (g.prePostWithCost I_lo).2 + (g.prePostWithCost Im1).2 +
                  (g.prePostWithCost sm2.val).2 + (g.prePostWithCost I_hi).2) := by
            unfold directSwitchRangesWithCost
            dsimp only
            rw [← hqLo_def, hLo, hHi]
            simp only [hle, ↓reduceIte, hdLo_eq, hdHi_eq, Option.getD_some, hne_d, hm1,
              hm2, hppLo_eq, hppM1_eq, hppM2_eq, hppHi_eq]
          dsimp only
          rw [hres_eq]
          dsimp only
          refine ⟨by simp, fun V hVA preV d' hpreV => ?_, ?_⟩
          · simp only [List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
              exists_eq_left]
            constructor
            · rintro (⟨hd'_le, hd_leV, h1, h2⟩ | ⟨hd'_le, hd_leV, h1, h2⟩)
              · obtain ⟨U, hUA, hUch, hUd, hLoU, _⟩ :=
                  (sameLayer_rect_iff hLoA hIm1A hVA (hdepth_pos I_lo hLoA) rfl hIm1_d
                    hd_leV hpreLo hpostM1 hpreV).mp ⟨h1, h2⟩
                exact ⟨U, hUch, by omega, (hiff_two U hUA).mpr (Or.inl ⟨by omega, hLoU⟩)⟩
              · obtain ⟨U, hUA, hUch, hUd, _, hUHi⟩ :=
                  (sameLayer_rect_iff hIm2A hHiA hVA (hdepth_pos I_hi hHiA) hIm2_d rfl
                    hd_leV hpreM2 hpostHi hpreV).mp ⟨h1, h2⟩
                exact ⟨U, hUch, by omega, (hiff_two U hUA).mpr (Or.inr ⟨hUd, hUHi⟩)⟩
            · rintro ⟨U, hUch, hd'_le, hUsw⟩
              have hUA := hchain_sub V hVA U hUch
              have hU_leV : greedyDepth (activeSet D) U ≤ greedyDepth (activeSet D) V :=
                greedyDepth_le_of_mem_greedyChain hUch
              rcases (hiff_two U hUA).mp hUsw with ⟨hUd, hLoU⟩ | ⟨hUd, hUHi⟩
              · left
                have hUm1 : U ≤ Im1 := by
                  have h1 := hIm1_max ⟨U⟩ (hfel ▸ Finset.mem_image.mpr ⟨U, hUA, rfl⟩)
                    (by dsimp only; omega)
                  rcases eq_or_lt_of_le h1 with h | h
                  · cases h; exact le_rfl
                  · exact le_of_lt ((hr.order_iff hUA hIm1A).mpr h)
                have hrect := (sameLayer_rect_iff hLoA hIm1A hVA (hdepth_pos I_lo hLoA) rfl
                  hIm1_d (by omega) hpreLo hpostM1 hpreV).mpr ⟨U, hUA, hUch, by omega, hLoU, hUm1⟩
                exact ⟨by omega, by omega, hrect.1, hrect.2⟩
              · right
                have hm2U : sm2.val ≤ U := by
                  have hm1_lt_U : Im1 < U := by
                    by_contra hge
                    have := greedyDepth_antitone (S := activeSet D)
                      (Interval.finish_le_of_le (le_of_not_gt hge))
                    omega
                  have h1 := hm2_min ⟨U⟩ (hfel ▸ Finset.mem_image.mpr ⟨U, hUA, rfl⟩)
                    ((hr.order_iff hIm1A hUA).mp hm1_lt_U)
                  rcases eq_or_lt_of_le h1 with h | h
                  · cases h; exact le_rfl
                  · exact le_of_lt ((hr.order_iff hIm2A hUA).mpr h)
                have hrect := (sameLayer_rect_iff hIm2A hHiA hVA (hdepth_pos I_hi hHiA) hIm2_d
                  rfl (by omega) hpreM2 hpostHi hpreV).mpr ⟨U, hUA, hUch, hUd, hm2U, hUHi⟩
                exact ⟨by omega, by omega, hrect.1, hrect.2⟩
          · have hm1_c' : (avlLastDepthGeWithCost g (greedyDepth (activeSet D) I_lo) g.front).2 ≤
                (2 * Nat.log 2 (g.tour.nextId + 2) + 1) *
                  (12 * (Nat.log 2 (g.tour.nextId + 2) + 1) ^ 2 + 1) :=
              hm1_c.trans (Nat.mul_le_mul_right _ (by omega))
            have hm1_c'' : (avlLastDepthGeWithCost g (greedyDepth (activeSet D) I_lo) g.front).2 ≤
                30 * (Nat.log 2 (g.tour.nextId + 2) + 1) ^ 3 := by
              nlinarith only [hm1_c', hL, hLsq, hLcu]
            nlinarith only [hj_c, hqLo_c, hqHi_c, hfh, hdLo_c, hdHi_c, hm1_c'', hm2_c,
              hppLo_c, hppM1_c, hppM2_c, hppHi_c, hLsq, hLcu]
  · have hno : ∀ I_lo I_hi, qLoPair.1 = some I_lo →
        (avlLastFinishLeWithCost B.start g.front).1 = some I_hi → ¬ I_lo ≤ I_hi :=
      fun I_lo I_hi h1 h2 h3 => hne ⟨I_lo, I_hi, h1, h2, h3⟩
    have hnone_sw : ∀ U, ¬ DirectlyWantsToSwitch D U B :=
      hend.2 (fun I_lo I_hi h1 h2 => hno I_lo I_hi (hqLo1_eq.symm ▸ h1) h2)
    have hres_eq : directSwitchRangesWithCost B g =
        ([], (avlLastIntervalLeWithCost B g.front).2 + qLoPair.2 +
          (avlLastFinishLeWithCost B.start g.front).2) := by
      unfold directSwitchRangesWithCost
      dsimp only
      rw [← hqLo_def]
      cases hLo : qLoPair.1 with
      | none => rfl
      | some I_lo =>
        cases hHi : (avlLastFinishLeWithCost B.start g.front).1 with
        | none => rfl
        | some I_hi => simp only [hno I_lo I_hi hLo hHi, ↓reduceIte]
    dsimp only
    rw [hres_eq]
    dsimp only
    refine ⟨by simp, fun V _ _ _ _ => ?_, ?_⟩
    · simp only [List.not_mem_nil, false_and, exists_false, false_iff]
      rintro ⟨U, _, _, hUsw⟩
      exact hnone_sw U hUsw
    · nlinarith only [hj_c, hqLo_c, hqHi_c, hfh, hLsq, hLcu]

end RangeExtraction

end Papers.arxiv_2203_14310
