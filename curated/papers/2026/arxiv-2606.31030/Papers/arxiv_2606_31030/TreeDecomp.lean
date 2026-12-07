module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gonzalo Navarro, Francisco Olivares,
   "Optimal-Time Contextual Pattern Matching in Compressed Space", arXiv:2606.31030,
   https://arxiv.org/abs/2606.31030. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_31030.RootedTree
public import Mathlib.Data.Nat.Log
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Heavy-Path Decomposition, Subtree-Size Pruning, and Tiny-Tree Table Bounds

This module builds the structural decomposition tools on `RootedTree n` used by both the
distance-sensitive weighted ancestor structure (`WeightedAncestor`) and the constant-time
level ancestor structure (`LevelAncestor`):
* heavy-path decomposition (`heavyChild`, `isHeavyEdge`, `pathTop`, `pathBottom`, `pathNodes`,
  `ancestorChain`, `lightDepth_le`, `card_pathTops_eq_card_leaves`, `sum_pathNodes_length`),
* subtree-size pruning (`prunedTree`, `card_pruned_leaves_le`),
* detached micro subtrees (`microRoot`, `subTree`, `weightedAncestor_micro_ge`,
  `weightedAncestor_micro_lt`),
* the Level-3 universal lookup-table size bound `tinyTableSize_le`.

## Main definitions

* `Papers.arxiv_2606_31030.RootedTree.pathTop`: top of the heavy path containing `u`.
* `Papers.arxiv_2606_31030.RootedTree.ancestorChain`: `(pathTop, exitNode)` chain to the root.
* `Papers.arxiv_2606_31030.RootedTree.prunedTree`: macro tree pruned at threshold `s`.
* `Papers.arxiv_2606_31030.RootedTree.subTree`: induced rooted tree on a subtree.

## Main results

* `Papers.arxiv_2606_31030.RootedTree.lightDepth_le`: at most `Nat.log 2 n + 1` heavy paths.
* `Papers.arxiv_2606_31030.RootedTree.card_pathTops_eq_card_leaves`: `#heavy paths = #leaves`.
* `Papers.arxiv_2606_31030.RootedTree.card_pruned_leaves_le`: pruned tree has `≤ n / (s + 1)`
  leaves.
* `Papers.arxiv_2606_31030.RootedTree.tinyTableSize_le`: universal table fits in `≤ n` words.
-/

public section

namespace Papers.arxiv_2606_31030.RootedTree

open Finset

variable {n : ℕ} (T : RootedTree n)

/-! ## Heavy-path decomposition -/

private def pickHeavyAux (u : Fin n) : List (Fin n) → Option (Fin n) → Option (Fin n)
  | [], acc => acc
  | v :: vs, acc =>
    if v ≠ T.root ∧ T.parent v = u then
      match acc with
      | none => pickHeavyAux u vs (some v)
      | some best =>
        if T.subtreeSize best < T.subtreeSize v then
          pickHeavyAux u vs (some v)
        else
          pickHeavyAux u vs (some best)
    else pickHeavyAux u vs acc

private theorem pickHeavyAux_spec (u : Fin n) (vs : List (Fin n)) (acc : Option (Fin n))
    (hacc : ∀ b, acc = some b → b ∈ T.children u) :
    (match T.pickHeavyAux u vs acc with
     | none => acc = none ∧ ∀ v ∈ vs, v ∉ T.children u
     | some h => h ∈ T.children u ∧
         (∀ b, acc = some b → T.subtreeSize b ≤ T.subtreeSize h) ∧
         (∀ v ∈ vs, v ∈ T.children u → T.subtreeSize v ≤ T.subtreeSize h)) := by
  induction vs generalizing acc with
  | nil =>
    cases acc with
    | none => exact ⟨rfl, fun _ h => nomatch h⟩
    | some b => exact ⟨hacc b rfl, fun _ h => by cases h; exact le_refl _, fun _ h => nomatch h⟩
  | cons v vs ih =>
    unfold pickHeavyAux
    by_cases hv : v ≠ T.root ∧ T.parent v = u
    · rw [ite_eq_left hv]
      have hvm : v ∈ T.children u := (T.mem_children_iff).mpr hv
      cases acc with
      | none =>
        dsimp only
        have hrec := ih (some v) (fun b hb => by cases hb; exact hvm)
        cases hres : T.pickHeavyAux u vs (some v) with
        | none => rw [hres] at hrec; exact absurd hrec.1 (by simp)
        | some h =>
          rw [hres] at hrec
          refine ⟨hrec.1, (fun _ hb => nomatch hb), fun w hw hwm => ?_⟩
          rcases List.mem_cons.mp hw with rfl | hws
          · exact hrec.2.1 w rfl
          · exact hrec.2.2 w hws hwm
      | some best =>
        dsimp only
        have hbm : best ∈ T.children u := hacc best rfl
        by_cases hlt : T.subtreeSize best < T.subtreeSize v
        · rw [ite_eq_left hlt]
          have hrec := ih (some v) (fun b hb => by cases hb; exact hvm)
          cases hres : T.pickHeavyAux u vs (some v) with
          | none => rw [hres] at hrec; exact absurd hrec.1 (by simp)
          | some h =>
            rw [hres] at hrec
            refine ⟨hrec.1, fun b hb => ?_, fun w hw hwm => ?_⟩
            · cases hb; exact le_trans (le_of_lt hlt) (hrec.2.1 v rfl)
            · rcases List.mem_cons.mp hw with rfl | hws
              · exact hrec.2.1 w rfl
              · exact hrec.2.2 w hws hwm
        · rw [ite_eq_right hlt]
          have hrec := ih (some best) (fun b hb => by cases hb; exact hbm)
          cases hres : T.pickHeavyAux u vs (some best) with
          | none => rw [hres] at hrec; exact absurd hrec.1 (by simp)
          | some h =>
            rw [hres] at hrec
            refine ⟨hrec.1, fun b hb => ?_, fun w hw hwm => ?_⟩
            · cases hb; exact hrec.2.1 best rfl
            · rcases List.mem_cons.mp hw with rfl | hws
              · exact le_trans (by omega) (hrec.2.1 best rfl)
              · exact hrec.2.2 w hws hwm
    · rw [ite_eq_right hv]
      have hrec := ih acc hacc
      cases hres : T.pickHeavyAux u vs acc with
      | none =>
        rw [hres] at hrec
        refine ⟨hrec.1, fun w hw hwm => ?_⟩
        rcases List.mem_cons.mp hw with rfl | hws
        · exact hv ((T.mem_children_iff).mp hwm)
        · exact hrec.2 w hws hwm
      | some h =>
        rw [hres] at hrec
        refine ⟨hrec.1, hrec.2.1, fun w hw hwm => ?_⟩
        rcases List.mem_cons.mp hw with rfl | hws
        · exact absurd ((T.mem_children_iff).mp hwm) hv
        · exact hrec.2.2 w hws hwm

/-- Heavy child of `u` (a child maximizing `subtreeSize`), or `none` if `u` is a leaf. -/
def heavyChild (u : Fin n) : Option (Fin n) :=
  T.pickHeavyAux u (List.finRange n) none

theorem heavyChild_eq_none_iff (u : Fin n) : T.heavyChild u = none ↔ T.isLeaf u = true := by
  have hsp := T.pickHeavyAux_spec u (List.finRange n) none (fun _ h => nomatch h)
  unfold heavyChild
  rw [T.isLeaf_iff]
  cases h : T.pickHeavyAux u (List.finRange n) none with
  | none =>
    rw [h] at hsp
    simp only [true_iff]
    ext v; simp only [Finset.notMem_empty, iff_false]
    exact hsp.2 v (List.mem_finRange v)
  | some c =>
    rw [h] at hsp
    simp only [reduceCtorEq, false_iff]
    intro hemp; rw [hemp] at hsp; exact Finset.notMem_empty c hsp.1

theorem heavyChild_mem {u c : Fin n} (h : T.heavyChild u = some c) : c ∈ T.children u := by
  have hsp := T.pickHeavyAux_spec u (List.finRange n) none (fun _ h => nomatch h)
  unfold heavyChild at h; rw [h] at hsp; exact hsp.1

theorem heavyChild_max {u c v : Fin n} (h : T.heavyChild u = some c) (hv : v ∈ T.children u) :
    T.subtreeSize v ≤ T.subtreeSize c := by
  have hsp := T.pickHeavyAux_spec u (List.finRange n) none (fun _ h => nomatch h)
  unfold heavyChild at h; rw [h] at hsp
  exact hsp.2.2 v (List.mem_finRange v) hv

/-- `true` iff the edge `(parent v, v)` is a heavy edge. -/
def isHeavyEdge (v : Fin n) : Bool :=
  decide (v ≠ T.root) && (T.heavyChild (T.parent v) == some v)

theorem isHeavyEdge_root : T.isHeavyEdge T.root = false := by
  simp [isHeavyEdge]

theorem isHeavyEdge_iff (v : Fin n) :
    T.isHeavyEdge v = true ↔ v ≠ T.root ∧ T.heavyChild (T.parent v) = some v := by
  simp [isHeavyEdge]

/-- Any light edge at least halves the subtree size. -/
theorem two_mul_subtreeSize_le_of_light {v : Fin n} (hne : v ≠ T.root)
    (hlight : T.isHeavyEdge v = false) :
    2 * T.subtreeSize v ≤ T.subtreeSize (T.parent v) := by
  have hvm : v ∈ T.children (T.parent v) := (T.mem_children_iff).mpr ⟨hne, rfl⟩
  cases hc : T.heavyChild (T.parent v) with
  | none =>
    have hemp := (T.isLeaf_iff (T.parent v)).mp ((T.heavyChild_eq_none_iff (T.parent v)).mp hc)
    rw [hemp] at hvm; exact absurd hvm (Finset.notMem_empty v)
  | some h =>
    have hne_hv : h ≠ v := by
      intro heq; subst heq
      have : T.isHeavyEdge h = true := (T.isHeavyEdge_iff h).mpr ⟨hne, hc⟩
      rw [hlight] at this; exact Bool.false_ne_true this
    have hhm : h ∈ T.children (T.parent v) := T.heavyChild_mem hc
    have hmax : T.subtreeSize v ≤ T.subtreeSize h := T.heavyChild_max hc hvm
    rw [T.subtreeSize_eq (T.parent v)]
    have hsub : ({h, v} : Finset (Fin n)) ⊆ T.children (T.parent v) := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption
    have hsum : ∑ c ∈ ({h, v} : Finset (Fin n)), T.subtreeSize c ≤
        ∑ c ∈ T.children (T.parent v), T.subtreeSize c :=
      Finset.sum_le_sum_of_subset hsub
    rw [Finset.sum_pair hne_hv] at hsum
    omega

/-- `true` iff `u` is the highest node (top) of its heavy path. -/
def isPathTop (u : Fin n) : Bool := !T.isHeavyEdge u

theorem isPathTop_root : T.isPathTop T.root = true := by
  simp [isPathTop, isHeavyEdge_root]

private def pathTopWalk : ℕ → Fin n → Fin n
  | 0, u => u
  | k + 1, u => if T.isHeavyEdge u then pathTopWalk k (T.parent u) else u

/-- Top node of the heavy path containing `u`. -/
def pathTop (u : Fin n) : Fin n := T.pathTopWalk (T.depth u) u

theorem pathTop_of_isPathTop {u : Fin n} (h : T.isPathTop u = true) : T.pathTop u = u := by
  have hhf : T.isHeavyEdge u = false := by simpa [isPathTop] using h
  unfold pathTop
  cases hd : T.depth u with
  | zero => rfl
  | succ k => simp [pathTopWalk, hhf]

theorem pathTop_of_isHeavyEdge {u : Fin n} (h : T.isHeavyEdge u = true) :
    T.pathTop u = T.pathTop (T.parent u) := by
  have hne := ((T.isHeavyEdge_iff u).mp h).1
  have hdp := T.depth_parent u hne
  unfold pathTop
  rw [← hdp]
  simp [pathTopWalk, h]

theorem isPathTop_pathTop (u : Fin n) : T.isPathTop (T.pathTop u) = true := by
  suffices ∀ k (v : Fin n), T.depth v = k → T.isPathTop (T.pathTop v) = true from
    this (T.depth u) u rfl
  intro k
  induction k with
  | zero =>
    intro v hv
    have hr : v = T.root := (T.depth_eq_zero_iff v).mp hv
    subst hr; rw [T.pathTop_of_isPathTop T.isPathTop_root]; exact T.isPathTop_root
  | succ k ih =>
    intro v hv
    by_cases hh : T.isHeavyEdge v = true
    · rw [T.pathTop_of_isHeavyEdge hh]
      have hne := ((T.isHeavyEdge_iff v).mp hh).1
      have hdp := T.depth_parent v hne
      exact ih (T.parent v) (by omega)
    · have ht : T.isPathTop v = true := by simp [isPathTop, hh]
      rw [T.pathTop_of_isPathTop ht]; exact ht

theorem pathTop_isAncestor (u : Fin n) : T.IsAncestor (T.pathTop u) u := by
  suffices ∀ k (v : Fin n), T.depth v = k → T.IsAncestor (T.pathTop v) v from
    this (T.depth u) u rfl
  intro k
  induction k with
  | zero =>
    intro v hv
    have hr : v = T.root := (T.depth_eq_zero_iff v).mp hv
    subst hr; rw [T.pathTop_of_isPathTop T.isPathTop_root]; exact T.isAncestor_refl _
  | succ k ih =>
    intro v hv
    by_cases hh : T.isHeavyEdge v = true
    · rw [T.pathTop_of_isHeavyEdge hh]
      have hne := ((T.isHeavyEdge_iff v).mp hh).1
      have hdp := T.depth_parent v hne
      exact T.isAncestor_trans (ih (T.parent v) (by omega)) (T.isAncestor_parent v)
    · have ht : T.isPathTop v = true := by simp [isPathTop, hh]
      rw [T.pathTop_of_isPathTop ht]; exact T.isAncestor_refl v

/-- Every node between `pathTop u` and `u` shares the same `pathTop`. -/
theorem pathTop_eq_of_between {u v : Fin n}
    (h1 : T.IsAncestor (T.pathTop u) v) (h2 : T.IsAncestor v u) :
    T.pathTop v = T.pathTop u := by
  suffices ∀ k (u : Fin n), T.depth u = k →
      ∀ v, T.IsAncestor (T.pathTop u) v → T.IsAncestor v u → T.pathTop v = T.pathTop u from
    this (T.depth u) u rfl v h1 h2
  intro k
  induction k with
  | zero =>
    intro u hu v _ h2
    have hr : u = T.root := (T.depth_eq_zero_iff u).mp hu
    subst hr
    have hv := T.isAncestor_antisymm h2 (T.isAncestor_root v)
    subst hv; rfl
  | succ k ih =>
    intro u hu v h1 h2
    by_cases hvu : v = u
    · subst hvu; rfl
    · by_cases hh : T.isHeavyEdge u = true
      · have hne := ((T.isHeavyEdge_iff u).mp hh).1
        have hdp := T.depth_parent u hne
        rw [T.pathTop_of_isHeavyEdge hh] at h1 ⊢
        exact ih (T.parent u) (by omega) v h1 (T.isAncestor_parent_of_strict h2 hvu)
      · have ht : T.isPathTop u = true := by simp [isPathTop, hh]
        rw [T.pathTop_of_isPathTop ht] at h1
        exact absurd (T.isAncestor_antisymm h2 h1) hvu

private def pathBottomWalk : ℕ → Fin n → Fin n
  | 0, u => u
  | k + 1, u =>
    match T.heavyChild u with
    | none => u
    | some c => pathBottomWalk k c

/-- Bottom leaf of the heavy path containing `u`. -/
def pathBottom (u : Fin n) : Fin n := T.pathBottomWalk n u

private theorem pathBottom_of_isLeaf {u : Fin n} (hℓ : T.isLeaf u = true) :
    T.pathBottom u = u := by
  have haux : ∀ k, 0 < k → T.pathBottomWalk k u = u := by
    intro k hk
    cases k with
    | zero => omega
    | succ m => simp [pathBottomWalk, (T.heavyChild_eq_none_iff u).mpr hℓ]
  exact haux n (Nat.zero_lt_of_lt u.isLt)

private theorem pathBottomWalk_spec : ∀ (k : ℕ) (u : Fin n),
    n - T.depth u ≤ k →
      T.isLeaf (T.pathBottomWalk k u) = true ∧
      T.pathTop (T.pathBottomWalk k u) = T.pathTop u := by
  intro k
  induction k with
  | zero =>
    intro u hu
    have := T.depth_lt u; omega
  | succ k ih =>
    intro u hu
    unfold pathBottomWalk
    cases hc : T.heavyChild u with
    | none =>
      exact ⟨(T.heavyChild_eq_none_iff u).mp hc, rfl⟩
    | some c =>
      have hcm := T.heavyChild_mem hc
      have hcne := ((T.mem_children_iff).mp hcm).1
      have hcpar := ((T.mem_children_iff).mp hcm).2
      have hdp := T.depth_parent c hcne; rw [hcpar] at hdp
      have hhe : T.isHeavyEdge c = true := (T.isHeavyEdge_iff c).mpr ⟨hcne, by rw [hcpar, hc]⟩
      have hrec := ih c (by omega)
      refine ⟨hrec.1, ?_⟩
      rw [hrec.2, T.pathTop_of_isHeavyEdge hhe, hcpar]

theorem isLeaf_pathBottom (u : Fin n) : T.isLeaf (T.pathBottom u) = true :=
  (T.pathBottomWalk_spec n u (Nat.sub_le _ _)).1

theorem pathTop_pathBottom (u : Fin n) : T.pathTop (T.pathBottom u) = T.pathTop u :=
  (T.pathBottomWalk_spec n u (Nat.sub_le _ _)).2

private theorem pathBottomWalk_eq_of_heavy {k : ℕ} {u c : Fin n} (hk : n - T.depth u ≤ k)
    (hc : T.heavyChild u = some c) :
    T.pathBottomWalk k u = T.pathBottomWalk (k - 1) c := by
  cases k with
  | zero => have := T.depth_lt u; omega
  | succ k => simp [pathBottomWalk, hc]

private theorem pathBottomWalk_eq_of_ge : ∀ (k₁ k₂ : ℕ) (u : Fin n),
    n - T.depth u ≤ k₁ → n - T.depth u ≤ k₂ →
    T.pathBottomWalk k₁ u = T.pathBottomWalk k₂ u := by
  intro k₁
  induction k₁ with
  | zero => intro _ u h1 _; have := T.depth_lt u; omega
  | succ k₁ ih =>
    intro k₂ u h1 h2
    cases k₂ with
    | zero => have := T.depth_lt u; omega
    | succ k₂ =>
      unfold pathBottomWalk
      cases hc : T.heavyChild u with
      | none => rfl
      | some c =>
        have hcm := T.heavyChild_mem hc
        have hcne := ((T.mem_children_iff).mp hcm).1
        have hcpar := ((T.mem_children_iff).mp hcm).2
        have hdp := T.depth_parent c hcne; rw [hcpar] at hdp
        exact ih k₂ c (by omega) (by omega)

theorem pathBottom_pathTop_of_isLeaf {ℓ : Fin n} (hℓ : T.isLeaf ℓ = true) :
    T.pathBottom (T.pathTop ℓ) = ℓ := by
  suffices ∀ k (u : Fin n), T.depth u = k → T.pathBottom (T.pathTop u) = T.pathBottom u by
    rw [this (T.depth ℓ) ℓ rfl, T.pathBottom_of_isLeaf hℓ]
  intro k
  induction k with
  | zero =>
    intro u hu
    have hr : u = T.root := (T.depth_eq_zero_iff u).mp hu
    subst hr; rw [T.pathTop_of_isPathTop T.isPathTop_root]
  | succ k ih =>
    intro u hu
    by_cases hh : T.isHeavyEdge u = true
    · have hne := ((T.isHeavyEdge_iff u).mp hh).1
      have hhc := ((T.isHeavyEdge_iff u).mp hh).2
      have hdp := T.depth_parent u hne
      rw [T.pathTop_of_isHeavyEdge hh, ih (T.parent u) (by omega)]
      unfold pathBottom
      rw [T.pathBottomWalk_eq_of_heavy (Nat.sub_le _ _) hhc]
      exact T.pathBottomWalk_eq_of_ge (n - 1) n u (by have := T.depth_lt u; omega) (Nat.sub_le _ _)
    · have ht : T.isPathTop u = true := by simp [isPathTop, hh]
      rw [T.pathTop_of_isPathTop ht]

/-- **Bijection between heavy-path tops and leaves**: the number of heavy paths in `T` equals
the number of leaves in `T`. -/
theorem card_pathTops_eq_card_leaves :
    (Finset.univ.filter (fun u : Fin n => T.isPathTop u = true)).card =
    (Finset.univ.filter (fun u : Fin n => T.isLeaf u = true)).card := by
  refine Finset.card_bij (fun u _ => T.pathBottom u) ?_ ?_ ?_
  · intro u _; simp [T.isLeaf_pathBottom u]
  · intro u₁ hu₁ u₂ hu₂ heq
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu₁ hu₂
    have := congrArg T.pathTop heq
    rw [T.pathTop_pathBottom, T.pathTop_pathBottom, T.pathTop_of_isPathTop hu₁,
      T.pathTop_of_isPathTop hu₂] at this
    exact this
  · intro ℓ hℓ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hℓ
    exact ⟨T.pathTop ℓ, by simp [T.isPathTop_pathTop], T.pathBottom_pathTop_of_isLeaf hℓ⟩

private def pathNodesWalk : ℕ → Fin n → List (Fin n)
  | 0, _ => []
  | k + 1, u =>
    match T.heavyChild u with
    | none => [u]
    | some c => u :: pathNodesWalk k c

/-- All nodes on the heavy path starting from `top` (ordered by increasing depth). -/
def pathNodes (top : Fin n) : List (Fin n) := T.pathNodesWalk n top

private theorem pathNodesWalk_spec : ∀ (k : ℕ) (u : Fin n), n - T.depth u ≤ k →
    (T.pathNodesWalk k u).length = T.depth (T.pathBottom u) - T.depth u + 1 ∧
    (∀ i (hi : i < (T.pathNodesWalk k u).length),
      let v := (T.pathNodesWalk k u)[i]
      T.pathTop v = T.pathTop u ∧ T.depth v = T.depth u + i ∧
      T.IsAncestor u v ∧ T.IsAncestor v (T.pathBottom u)) := by
  intro k
  induction k with
  | zero => intro u hu; have := T.depth_lt u; omega
  | succ k ih =>
    intro u hu
    cases hc : T.heavyChild u with
    | none =>
      have hwl : T.pathNodesWalk (k + 1) u = [u] := by simp [pathNodesWalk, hc]
      rw [hwl]
      have hℓ := (T.heavyChild_eq_none_iff u).mp hc
      have hbot : T.pathBottom u = u := T.pathBottom_of_isLeaf hℓ
      refine ⟨by simp [hbot], fun i hi => ?_⟩
      simp only [List.length_singleton] at hi
      have hi0 : i = 0 := by omega
      subst hi0
      exact ⟨rfl, by simp, T.isAncestor_refl u, by rw [hbot]; exact T.isAncestor_refl u⟩
    | some c =>
      have hwl : T.pathNodesWalk (k + 1) u = u :: T.pathNodesWalk k c := by
        simp [pathNodesWalk, hc]
      rw [hwl]
      have hcm := T.heavyChild_mem hc
      have hcne := ((T.mem_children_iff).mp hcm).1
      have hcpar := ((T.mem_children_iff).mp hcm).2
      have hdp := T.depth_parent c hcne; rw [hcpar] at hdp
      have hhe : T.isHeavyEdge c = true := (T.isHeavyEdge_iff c).mpr ⟨hcne, by rw [hcpar, hc]⟩
      have hbot : T.pathBottom u = T.pathBottom c := by
        unfold pathBottom
        rw [T.pathBottomWalk_eq_of_heavy (Nat.sub_le _ _) hc]
        exact T.pathBottomWalk_eq_of_ge (n - 1) n c
          (by have := T.depth_lt c; omega) (Nat.sub_le _ _)
      have hrec := ih c (by omega)
      have hbot_dep : T.depth c ≤ T.depth (T.pathBottom c) := by
        have hlen := hrec.1
        have h0 : 0 < (T.pathNodesWalk k c).length := by omega
        have := (hrec.2 0 h0).2.2.2.1
        have hd0 := (hrec.2 0 h0).2.1
        omega
      refine ⟨by simp only [List.length_cons, hrec.1, hbot]; omega, fun i hi => ?_⟩
      cases i with
      | zero =>
        simp only [List.getElem_cons_zero, Nat.add_zero]
        have h0 : 0 < (T.pathNodesWalk k c).length := by omega
        have hanc_c := (hrec.2 0 h0).2.2.2
        have hc0 : (T.pathNodesWalk k c)[0] = c := by
          have h1 := (hrec.2 0 h0).2.2.1.2
          have hd0 := (hrec.2 0 h0).2.1
          rw [hd0, Nat.add_zero, Nat.sub_self, ancestor_zero] at h1
          exact h1
        rw [hc0] at hanc_c
        exact ⟨trivial, trivial, T.isAncestor_refl u,
          by rw [hbot]; exact T.isAncestor_trans (hcpar ▸ T.isAncestor_parent c) hanc_c⟩
      | succ j =>
        simp only [List.length_cons] at hi
        simp only [List.getElem_cons_succ]
        have hj := hrec.2 j (by omega)
        refine ⟨?_, ?_, ?_, ?_⟩
        · rw [hj.1, T.pathTop_of_isHeavyEdge hhe, hcpar]
        · rw [hj.2.1]; omega
        · exact T.isAncestor_trans (hcpar ▸ T.isAncestor_parent c) hj.2.2.1
        · rw [hbot]; exact hj.2.2.2

theorem pathNodes_length (top : Fin n) :
    (T.pathNodes top).length = T.depth (T.pathBottom top) - T.depth top + 1 :=
  (T.pathNodesWalk_spec n top (Nat.sub_le _ _)).1

theorem pathNodes_getElem (top : Fin n) (i : ℕ) (hi : i < (T.pathNodes top).length) :
    let v := (T.pathNodes top)[i]
    T.pathTop v = T.pathTop top ∧ T.depth v = T.depth top + i ∧
    T.IsAncestor top v ∧ T.IsAncestor v (T.pathBottom top) :=
  (T.pathNodesWalk_spec n top (Nat.sub_le _ _)).2 i hi

/-- Every node `u` appears on `pathNodes (pathTop u)` at exact index
`depth u - depth (pathTop u)`. -/
theorem mem_pathNodes_at (u : Fin n) :
    ∃ hi : T.depth u - T.depth (T.pathTop u) < (T.pathNodes (T.pathTop u)).length,
      (T.pathNodes (T.pathTop u))[T.depth u - T.depth (T.pathTop u)] = u := by
  have hanc_top := T.pathTop_isAncestor u
  have hbot : T.pathBottom (T.pathTop u) = T.pathBottom u := by
    have hℓ := T.isLeaf_pathBottom u
    have hpt := T.pathTop_pathBottom u
    rw [← hpt]; exact T.pathBottom_pathTop_of_isLeaf hℓ
  have hbot_anc : T.IsAncestor u (T.pathBottom u) := by
    have hlen0 : 0 < (T.pathNodes u).length := by rw [T.pathNodes_length]; omega
    have h0 := T.pathNodes_getElem u 0 hlen0
    have hu0 : (T.pathNodes u)[0] = u := by
      have h1 := h0.2.2.1.2; have hd := h0.2.1
      rw [hd, Nat.add_zero, Nat.sub_self, ancestor_zero] at h1
      exact h1
    simpa [hu0] using h0.2.2.2
  have hi : T.depth u - T.depth (T.pathTop u) < (T.pathNodes (T.pathTop u)).length := by
    rw [T.pathNodes_length, hbot]
    have := hanc_top.1; have := hbot_anc.1; omega
  refine ⟨hi, ?_⟩
  have hspec := T.pathNodes_getElem (T.pathTop u) (T.depth u - T.depth (T.pathTop u)) hi
  have hdep : T.depth (T.pathNodes (T.pathTop u))[T.depth u - T.depth (T.pathTop u)] =
      T.depth u := by
    have := hanc_top.1; have := hspec.2.1; omega
  have hv_bot : T.IsAncestor (T.pathNodes (T.pathTop u))[T.depth u - T.depth (T.pathTop u)]
      (T.pathBottom u) := by rw [← hbot]; exact hspec.2.2.2
  exact hv_bot.2.symm.trans (by rw [hdep]; exact hbot_anc.2)

/-- Sum of heavy-path lengths across all heavy-path tops equals `n`. -/
theorem sum_pathNodes_length :
    ∑ top ∈ Finset.univ.filter (fun u : Fin n => T.isPathTop u = true),
      (T.pathNodes top).length = n := by
  let tops := Finset.univ.filter (fun u : Fin n => T.isPathTop u = true)
  let bucket (top : Fin n) : Finset (Fin n) :=
    Finset.univ.filter (fun u : Fin n => T.pathTop u = top)
  have hcard : ∀ top ∈ tops, (T.pathNodes top).length = (bucket top).card := by
    intro top htop
    simp only [tops, Finset.mem_filter, Finset.mem_univ, true_and] at htop
    have hnodup : (T.pathNodes top).Nodup := by
      rw [List.nodup_iff_injective_getElem]
      intro i j hij
      dsimp only at hij
      have h1 := (T.pathNodes_getElem top i.val i.isLt).2.1
      have h2 := (T.pathNodes_getElem top j.val j.isLt).2.1
      rw [hij] at h1; exact Fin.ext (by omega)
    rw [← List.toFinset_card_of_nodup hnodup]
    congr 1
    ext u
    simp only [List.mem_toFinset, bucket, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro hu
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hu
      rw [(T.pathNodes_getElem top i hi).1, T.pathTop_of_isPathTop htop]
    · intro hpt
      subst hpt
      obtain ⟨hi, heq⟩ := T.mem_pathNodes_at u
      have hmem := List.getElem_mem hi
      rwa [heq] at hmem
  rw [Finset.sum_congr rfl hcard, ← Finset.card_biUnion]
  · have hunion : tops.biUnion bucket = Finset.univ := by
      ext u
      simp only [Finset.mem_biUnion, tops, bucket, Finset.mem_filter, Finset.mem_univ, true_and,
        iff_true]
      exact ⟨T.pathTop u, T.isPathTop_pathTop u, rfl⟩
    rw [hunion]; simp
  · intro t₁ _ t₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro u h1 h2
    simp only [bucket, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    exact hne (h1.symm.trans h2)

private def ancestorChainWalk : ℕ → Fin n → List (Fin n × Fin n)
  | 0, u => [(T.pathTop u, u)]
  | k + 1, u =>
    let top := T.pathTop u
    if top = T.root then [(top, u)]
    else ancestorChainWalk k (T.parent top) ++ [(top, u)]

/-- Sequence of `(pathTop, exitNode)` pairs along the path from `root` to `u`, ordered top-down.
The last pair is `(pathTop u, u)`, and every earlier pair `(top', exit')` has `exit'` as the
parent of the next path's top. -/
def ancestorChain (u : Fin n) : List (Fin n × Fin n) :=
  T.ancestorChainWalk (T.depth u) u

/-- Number of heavy paths intersected by the path from `u` to `root`. -/
def lightDepth (u : Fin n) : ℕ := (T.ancestorChain u).length

private theorem ancestorChainWalk_eq_of_ge : ∀ (k₁ k₂ : ℕ) (u : Fin n),
    T.depth u ≤ k₁ → T.depth u ≤ k₂ →
    T.ancestorChainWalk k₁ u = T.ancestorChainWalk k₂ u := by
  intro k₁
  induction k₁ with
  | zero =>
    intro k₂ u h1 _
    have hr : u = T.root := (T.depth_eq_zero_iff u).mp (by omega)
    subst hr
    cases k₂ with
    | zero => rfl
    | succ k₂ => simp [ancestorChainWalk, T.pathTop_of_isPathTop T.isPathTop_root]
  | succ k₁ ih =>
    intro k₂ u h1 h2
    cases k₂ with
    | zero =>
      have hr : u = T.root := (T.depth_eq_zero_iff u).mp (by omega)
      subst hr; simp [ancestorChainWalk, T.pathTop_of_isPathTop T.isPathTop_root]
    | succ k₂ =>
      unfold ancestorChainWalk
      dsimp only
      split_ifs with hr
      · rfl
      · congr 1
        have hanc := T.pathTop_isAncestor u
        have hdp := T.depth_parent (T.pathTop u) hr
        exact ih k₂ (T.parent (T.pathTop u))
          (by have := hanc.1; omega) (by have := hanc.1; omega)

/-- Stepping from `u` to `pathTop u` preserves the strict ancestor prefix of `ancestorChain`. -/
theorem ancestorChain_eq (u : Fin n) :
    T.ancestorChain u =
      if T.pathTop u = T.root then [(T.pathTop u, u)]
      else T.ancestorChain (T.parent (T.pathTop u)) ++ [(T.pathTop u, u)] := by
  unfold ancestorChain
  by_cases hr : T.pathTop u = T.root
  · simp only [hr, ↓reduceIte]
    cases hd : T.depth u with
    | zero => simp [ancestorChainWalk, hr]
    | succ k => simp [ancestorChainWalk, hr]
  · simp only [hr, ↓reduceIte]
    have hanc := T.pathTop_isAncestor u
    have hdp := T.depth_parent (T.pathTop u) hr
    have hu_pos : 0 < T.depth u := by have := hanc.1; omega
    obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hu_pos)
    rw [hk]
    simp only [ancestorChainWalk, hr, ↓reduceIte]
    congr 1
    exact T.ancestorChainWalk_eq_of_ge k (T.depth (T.parent (T.pathTop u))) _
      (by have := hanc.1; omega) (le_refl _)

/-- Key heavy-path size invariant: `2 ^ (lightDepth u - 1) * subtreeSize u ≤ n`. -/
theorem two_pow_lightDepth_mul_le (u : Fin n) :
    2 ^ (T.lightDepth u - 1) * T.subtreeSize u ≤ n := by
  suffices ∀ k (u : Fin n), T.depth u ≤ k →
      2 ^ (T.lightDepth u - 1) * T.subtreeSize u ≤ n from this (T.depth u) u (le_refl _)
  intro k
  induction k with
  | zero =>
    intro u hu
    have hr : u = T.root := (T.depth_eq_zero_iff u).mp (by omega)
    subst hr
    have hpt : T.pathTop T.root = T.root := T.pathTop_of_isPathTop T.isPathTop_root
    have hld : T.lightDepth T.root = 1 := by
      unfold lightDepth; rw [T.ancestorChain_eq]; simp [hpt]
    rw [hld]; simpa using T.subtreeSize_le T.root
  | succ k ih =>
    intro u hu
    rw [lightDepth, T.ancestorChain_eq]
    by_cases hr : T.pathTop u = T.root
    · simp only [hr, ↓reduceIte]
      simpa using T.subtreeSize_le u
    · simp only [hr, ↓reduceIte]
      have hanc := T.pathTop_isAncestor u
      have hdp := T.depth_parent (T.pathTop u) hr
      have hlight : T.isHeavyEdge (T.pathTop u) = false := by
        have := T.isPathTop_pathTop u; simpa [isPathTop] using this
      have h2 := T.two_mul_subtreeSize_le_of_light hr hlight
      have hsub := T.subtreeSize_le_of_isAncestor hanc
      have hrec := ih (T.parent (T.pathTop u)) (by have := hanc.1; omega)
      have hpos : 1 ≤ T.lightDepth (T.parent (T.pathTop u)) := by
        unfold lightDepth; rw [T.ancestorChain_eq]; split_ifs <;> simp
      simp only [List.length_append, List.length_singleton, Nat.add_sub_cancel]
      change 2 ^ T.lightDepth (T.parent (T.pathTop u)) * T.subtreeSize u ≤ n
      have hpow : 2 ^ T.lightDepth (T.parent (T.pathTop u)) =
          2 ^ (T.lightDepth (T.parent (T.pathTop u)) - 1) * 2 := by
        rw [← pow_succ, Nat.sub_add_cancel hpos]
      rw [hpow, mul_assoc]
      calc 2 ^ (T.lightDepth (T.parent (T.pathTop u)) - 1) * (2 * T.subtreeSize u)
          ≤ 2 ^ (T.lightDepth (T.parent (T.pathTop u)) - 1) *
              (2 * T.subtreeSize (T.pathTop u)) := by gcongr
        _ ≤ 2 ^ (T.lightDepth (T.parent (T.pathTop u)) - 1) *
              T.subtreeSize (T.parent (T.pathTop u)) := by gcongr
        _ ≤ n := hrec

theorem lightDepth_pos (u : Fin n) : 1 ≤ T.lightDepth u := by
  unfold lightDepth; rw [T.ancestorChain_eq]; split_ifs <;> simp

/-- Every node reaches the root crossing at most `Nat.log 2 n + 1` heavy paths. -/
theorem lightDepth_le (u : Fin n) : T.lightDepth u ≤ Nat.log 2 n + 1 := by
  have h1 := T.two_pow_lightDepth_mul_le u
  have h2 := T.subtreeSize_pos u
  have hpow : 2 ^ (T.lightDepth u - 1) ≤ n :=
    le_trans (Nat.le_mul_of_pos_right _ h2) h1
  have hlog : T.lightDepth u - 1 ≤ Nat.log 2 n :=
    Nat.le_log_of_pow_le (by omega) hpow
  omega

theorem length_ancestorChain_le (u : Fin n) :
    (T.ancestorChain u).length ≤ Nat.log 2 n + 1 := T.lightDepth_le u

/-- Every pair `(top, exit)` in `ancestorChain u` satisfies: `top` is a path top,
`top = pathTop exit`, and `top` is an ancestor of `exit` which is an ancestor of `u`; moreover,
the pairs partition the ancestors of `u` cleanly by heavy path. -/
theorem ancestorChain_spec (u : Fin n) :
    (∀ p ∈ T.ancestorChain u,
      T.isPathTop p.1 = true ∧ T.pathTop p.2 = p.1 ∧
      T.IsAncestor p.1 p.2 ∧ T.IsAncestor p.2 u) ∧
    (∀ a : Fin n, T.IsAncestor a u →
      ∃ p ∈ T.ancestorChain u, p.1 = T.pathTop a ∧ T.IsAncestor a p.2) ∧
    (T.ancestorChain u).Pairwise (fun p q => T.depth p.2 < T.depth q.1) := by
  suffices ∀ k (u : Fin n), T.depth u ≤ k →
      (∀ p ∈ T.ancestorChain u,
        T.isPathTop p.1 = true ∧ T.pathTop p.2 = p.1 ∧
        T.IsAncestor p.1 p.2 ∧ T.IsAncestor p.2 u) ∧
      (∀ a : Fin n, T.IsAncestor a u →
        ∃ p ∈ T.ancestorChain u, p.1 = T.pathTop a ∧ T.IsAncestor a p.2) ∧
      (T.ancestorChain u).Pairwise (fun p q => T.depth p.2 < T.depth q.1) from
    this (T.depth u) u (le_refl _)
  intro k
  induction k with
  | zero =>
    intro u hu
    have hr : u = T.root := (T.depth_eq_zero_iff u).mp (by omega)
    subst hr
    have hpt : T.pathTop T.root = T.root := T.pathTop_of_isPathTop T.isPathTop_root
    rw [T.ancestorChain_eq]; simp only [hpt, ↓reduceIte]
    refine ⟨fun p hp => ?_, fun a ha => ?_, by simp⟩
    · simp only [List.mem_singleton] at hp; subst hp
      exact ⟨T.isPathTop_root, hpt, T.isAncestor_refl _, T.isAncestor_refl _⟩
    · have ha0 := T.isAncestor_antisymm ha (T.isAncestor_root a)
      subst ha0
      exact ⟨(T.root, T.root), by simp, hpt.symm, T.isAncestor_refl _⟩
  | succ k ih =>
    intro u hu
    rw [T.ancestorChain_eq]
    by_cases hr : T.pathTop u = T.root
    · simp only [hr, ↓reduceIte]
      refine ⟨fun p hp => ?_, fun a ha => ?_, by simp⟩
      · simp only [List.mem_singleton] at hp; subst hp
        exact ⟨T.isPathTop_root, hr, hr ▸ T.pathTop_isAncestor u, T.isAncestor_refl u⟩
      · refine ⟨(T.root, u), by simp, ?_, ha⟩
        have h1 : T.IsAncestor (T.pathTop u) a := hr ▸ T.isAncestor_root a
        exact hr.symm.trans (T.pathTop_eq_of_between h1 ha).symm
    · simp only [hr, ↓reduceIte]
      have hanc := T.pathTop_isAncestor u
      have hdp := T.depth_parent (T.pathTop u) hr
      have hrec := ih (T.parent (T.pathTop u)) (by have := hanc.1; omega)
      refine ⟨?_, ?_, ?_⟩
      · intro p hp
        simp only [List.mem_append, List.mem_singleton] at hp
        rcases hp with hpre | rfl
        · have h := hrec.1 p hpre
          exact ⟨h.1, h.2.1, h.2.2.1,
            T.isAncestor_trans h.2.2.2 (T.isAncestor_trans (T.isAncestor_parent _) hanc)⟩
        · exact ⟨T.isPathTop_pathTop u, rfl, hanc, T.isAncestor_refl u⟩
      · intro a ha
        by_cases hda : T.depth (T.pathTop u) ≤ T.depth a
        · have hta : T.IsAncestor (T.pathTop u) a :=
            (T.isAncestor_iff_depth_le_of_ancestors hanc ha).mpr hda
          exact ⟨(T.pathTop u, u), by simp, (T.pathTop_eq_of_between hta ha).symm, ha⟩
        · have hlt : T.depth a < T.depth (T.pathTop u) := by omega
          have hatop : T.IsAncestor a (T.pathTop u) :=
            (T.isAncestor_iff_depth_le_of_ancestors ha hanc).mpr (by omega)
          have hne : a ≠ T.pathTop u := by intro heq; subst heq; omega
          have hap : T.IsAncestor a (T.parent (T.pathTop u)) :=
            T.isAncestor_parent_of_strict hatop hne
          obtain ⟨p, hpm, hp1, hp2⟩ := hrec.2.1 a hap
          exact ⟨p, List.mem_append_left _ hpm, hp1, hp2⟩
      · rw [List.pairwise_append]
        refine ⟨hrec.2.2, by simp, fun p hp q hq => ?_⟩
        simp only [List.mem_singleton] at hq; subst hq
        have hp_anc := (hrec.1 p hp).2.2.2
        have := hp_anc.1; dsimp only; omega

/-! ## Subtree-size pruning -/

/-- Vertices whose subtree in `T` has strictly more than `s` nodes. -/
def isMacro (s : ℕ) (u : Fin n) : Bool := decide (s < T.subtreeSize u)

theorem isMacro_eq_true_iff (s : ℕ) (u : Fin n) : T.isMacro s u = true ↔ s < T.subtreeSize u := by
  simp [isMacro]

theorem isMacro_eq_false_iff (s : ℕ) (u : Fin n) :
    T.isMacro s u = false ↔ T.subtreeSize u ≤ s := by
  simp [isMacro]

/-- List of all macro vertices (in canonical `Fin n` order). -/
def macroList (s : ℕ) : List (Fin n) := (List.finRange n).filter (T.isMacro s)

/-- Number of macro vertices at threshold `s`. -/
def macroCount (s : ℕ) : ℕ := (T.macroList s).length

theorem macroCount_le (s : ℕ) : T.macroCount s ≤ n := by
  unfold macroCount macroList
  exact le_trans (List.length_filter_le _ _) (by simp)

theorem macroList_nodup (s : ℕ) : (T.macroList s).Nodup :=
  (List.nodup_finRange n).filter _

theorem mem_macroList_iff (s : ℕ) (u : Fin n) : u ∈ T.macroList s ↔ s < T.subtreeSize u := by
  simp [macroList, isMacro]

theorem root_mem_macroList {s : ℕ} (hs : s < n) : T.root ∈ T.macroList s := by
  rw [T.mem_macroList_iff, T.subtreeSize_root]; exact hs

theorem parent_mem_macroList {s : ℕ} {u : Fin n} (hu : u ∈ T.macroList s) :
    T.parent u ∈ T.macroList s := by
  rw [T.mem_macroList_iff] at hu ⊢
  by_cases hr : u = T.root
  · subst hr; rw [T.parent_root]; exact hu
  · have := T.subtreeSize_lt_parent hr; omega

/-- Index of a macro node inside `Fin (T.macroCount s)`. -/
def macroIdx (s : ℕ) (u : Fin n) : ℕ := (T.macroList s).idxOf u

theorem macroIdx_le (s : ℕ) (u : Fin n) : T.macroIdx s u ≤ n :=
  le_trans List.idxOf_le_length (T.macroCount_le s)

theorem macroIdx_lt {s : ℕ} {u : Fin n} (hu : u ∈ T.macroList s) :
    T.macroIdx s u < T.macroCount s :=
  List.idxOf_lt_length_iff.mpr hu

/-- The `i`-th macro node in `Fin n`. -/
def macroNode (s : ℕ) (i : Fin (T.macroCount s)) : Fin n := (T.macroList s)[i.val]'i.isLt

theorem macroNode_mem (s : ℕ) (i : Fin (T.macroCount s)) : T.macroNode s i ∈ T.macroList s :=
  List.getElem_mem i.isLt

theorem macroNode_inj (s : ℕ) : Function.Injective (T.macroNode s) := by
  intro i j hij
  exact Fin.ext
    ((List.nodup_iff_injective_getElem.mp (T.macroList_nodup s)) hij |> congrArg Fin.val)

theorem macroNode_macroIdx {s : ℕ} {u : Fin n} (hu : u ∈ T.macroList s) :
    T.macroNode s ⟨T.macroIdx s u, T.macroIdx_lt hu⟩ = u :=
  List.getElem_idxOf (T.macroIdx_lt hu)

private theorem idxOf_getElem_of_nodup {α : Type*} [BEq α] [LawfulBEq α] {l : List α}
    (hn : l.Nodup) (i : ℕ) (hi : i < l.length) : l.idxOf l[i] = i := by
  have hlt : l.idxOf l[i] < l.length := List.idxOf_lt_length_iff.mpr (List.getElem_mem hi)
  have heq : l[l.idxOf l[i]] = l[i] := List.getElem_idxOf hlt
  exact congrArg Fin.val ((List.nodup_iff_injective_getElem.mp hn)
    (a₁ := ⟨l.idxOf l[i], hlt⟩) (a₂ := ⟨i, hi⟩) heq)

theorem macroIdx_macroNode (s : ℕ) (i : Fin (T.macroCount s)) :
    T.macroIdx s (T.macroNode s i) = i.val := by
  unfold macroIdx macroNode
  exact idxOf_getElem_of_nodup (T.macroList_nodup s) i.val i.isLt

/-- The pruned macro tree retaining all vertices with `subtreeSize > s`. -/
def prunedTree (s : ℕ) (hs : s < n) : RootedTree (T.macroCount s) where
  root := ⟨T.macroIdx s T.root, T.macroIdx_lt (T.root_mem_macroList hs)⟩
  parent := fun i =>
    ⟨T.macroIdx s (T.parent (T.macroNode s i)),
     T.macroIdx_lt (T.parent_mem_macroList (T.macroNode_mem s i))⟩
  depth := fun i => T.depth (T.macroNode s i)
  parent_root := by
    apply Fin.ext
    simp only [T.macroNode_macroIdx (T.root_mem_macroList hs), T.parent_root]
  depth_root := by
    rw [T.macroNode_macroIdx (T.root_mem_macroList hs), T.depth_root]
  depth_parent := fun i hi => by
    rw [T.macroNode_macroIdx (T.parent_mem_macroList (T.macroNode_mem s i))]
    have hne : T.macroNode s i ≠ T.root := by
      intro heq
      apply hi; apply Fin.ext
      have := congrArg (T.macroIdx s) heq
      rw [T.macroIdx_macroNode] at this; exact this
    exact T.depth_parent _ hne

theorem prunedTree_macroNode_root {s : ℕ} (hs : s < n) :
    T.macroNode s (T.prunedTree s hs).root = T.root :=
  T.macroNode_macroIdx (T.root_mem_macroList hs)

theorem prunedTree_macroNode_parent {s : ℕ} (hs : s < n) (i : Fin (T.macroCount s)) :
    T.macroNode s ((T.prunedTree s hs).parent i) = T.parent (T.macroNode s i) :=
  T.macroNode_macroIdx (T.parent_mem_macroList (T.macroNode_mem s i))

theorem prunedTree_macroNode_ancestor {s : ℕ} (hs : s < n) (k : ℕ) (i : Fin (T.macroCount s)) :
    T.macroNode s ((T.prunedTree s hs).ancestor k i) = T.ancestor k (T.macroNode s i) := by
  induction k generalizing i with
  | zero => simp
  | succ k ih =>
    rw [ancestor_succ, ancestor_succ, ih, T.prunedTree_macroNode_parent hs]

theorem prunedTree_isAncestor_iff {s : ℕ} (hs : s < n) (a b : Fin (T.macroCount s)) :
    (T.prunedTree s hs).IsAncestor a b ↔ T.IsAncestor (T.macroNode s a) (T.macroNode s b) := by
  rw [isAncestor_iff_exists, isAncestor_iff_exists]
  constructor
  · rintro ⟨k, rfl⟩
    exact ⟨k, (T.prunedTree_macroNode_ancestor hs k b).symm⟩
  · rintro ⟨k, heq⟩
    refine ⟨k, T.macroNode_inj s ?_⟩
    rw [T.prunedTree_macroNode_ancestor hs]; exact heq

/-- **Pruned leaf bound**: every leaf of `T.prunedTree s hs` has `subtreeSize > s` in `T`, and
distinct leaves have disjoint subtrees in `T`, so `T.prunedTree s hs` has at most `n / (s + 1)`
leaves (and hence at most `n / (s + 1)` heavy paths). -/
theorem card_pruned_leaves_le {s : ℕ} (hs : s < n) :
    (Finset.univ.filter (fun i : Fin (T.macroCount s) =>
      (T.prunedTree s hs).isLeaf i = true)).card ≤ n / (s + 1) := by
  let L := Finset.univ.filter (fun i : Fin (T.macroCount s) =>
    (T.prunedTree s hs).isLeaf i = true)
  have hdisj : Set.PairwiseDisjoint (L : Set (Fin (T.macroCount s)))
      (fun i => T.subtree (T.macroNode s i)) := by
    intro i hi j hj hne
    simp only [Finset.mem_coe, L, Finset.mem_filter, Finset.mem_univ, true_and] at hi hj
    refine T.subtree_disjoint_of_incomparable ?_ ?_
    · intro hanc
      have hp := (T.prunedTree_isAncestor_iff hs i j).mpr hanc
      have hss := ((T.prunedTree s hs).subtreeSize_eq_one_iff_isLeaf i).mpr hi
      have hmem : j ∈ (T.prunedTree s hs).subtree i := ((T.prunedTree s hs).mem_subtree_iff).mpr hp
      have hsub : ({i, j} : Finset _) ⊆ (T.prunedTree s hs).subtree i := by
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl
        · exact (T.prunedTree s hs).mem_subtree_self x
        · exact hmem
      have hcard := Finset.card_le_card hsub
      rw [Finset.card_pair hne, (T.prunedTree s hs).card_subtree i] at hcard
      omega
    · intro hanc
      have hp := (T.prunedTree_isAncestor_iff hs j i).mpr hanc
      have hss := ((T.prunedTree s hs).subtreeSize_eq_one_iff_isLeaf j).mpr hj
      have hmem : i ∈ (T.prunedTree s hs).subtree j := ((T.prunedTree s hs).mem_subtree_iff).mpr hp
      have hsub : ({j, i} : Finset _) ⊆ (T.prunedTree s hs).subtree j := by
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl
        · exact (T.prunedTree s hs).mem_subtree_self x
        · exact hmem
      have hcard := Finset.card_le_card hsub
      rw [Finset.card_pair hne.symm, (T.prunedTree s hs).card_subtree j] at hcard
      omega
  have hsum_le : ∑ i ∈ L, T.subtreeSize (T.macroNode s i) ≤ n := by
    have hrew : ∑ i ∈ L, T.subtreeSize (T.macroNode s i) =
        ∑ i ∈ L, (T.subtree (T.macroNode s i)).card :=
      Finset.sum_congr rfl (fun i _ => (T.card_subtree (T.macroNode s i)).symm)
    rw [hrew, ← Finset.card_biUnion hdisj]
    simpa [Fintype.card_fin] using
      Finset.card_le_univ (L.biUnion (fun i => T.subtree (T.macroNode s i)))
  have hge : L.card * (s + 1) ≤ ∑ i ∈ L, T.subtreeSize (T.macroNode s i) := by
    calc L.card * (s + 1) = ∑ _i ∈ L, (s + 1) := by simp
      _ ≤ ∑ i ∈ L, T.subtreeSize (T.macroNode s i) := by
          refine Finset.sum_le_sum fun i _ => ?_
          have hm := (T.mem_macroList_iff s _).mp (T.macroNode_mem s i)
          omega
  exact (Nat.le_div_iff_mul_le (by omega)).mpr (le_trans hge hsum_le)

/-! ## Detached micro subtrees -/

private def microRootWalk (s : ℕ) : ℕ → Fin n → Fin n
  | 0, u => u
  | k + 1, u =>
    if T.isMacro s (T.parent u) then u else microRootWalk s k (T.parent u)

/-- For a micro vertex `u` (`subtreeSize u ≤ s`), returns the root of its detached micro subtree
(the highest micro ancestor of `u`, whose parent is a macro node when `s < n`). -/
def microRoot (s : ℕ) (u : Fin n) : Fin n := T.microRootWalk s (T.depth u) u

private theorem microRootWalk_spec (s : ℕ) (hs : s < n) :
    ∀ (k : ℕ) (u : Fin n), T.depth u = k → T.isMacro s u = false →
      T.IsAncestor (T.microRootWalk s k u) u ∧
      T.isMacro s (T.microRootWalk s k u) = false ∧
      T.isMacro s (T.parent (T.microRootWalk s k u)) = true := by
  intro k
  induction k with
  | zero =>
    intro u hu hmic
    have hr : u = T.root := (T.depth_eq_zero_iff u).mp hu
    subst hr
    have hrm : T.isMacro s T.root = true := by simp [isMacro, T.subtreeSize_root, hs]
    rw [hrm] at hmic; exact absurd hmic (by simp)
  | succ k ih =>
    intro u hu hmic
    have hne : u ≠ T.root := by intro hr; subst hr; rw [T.depth_root] at hu; omega
    have hdp : T.depth (T.parent u) = k := by have := T.depth_parent u hne; omega
    unfold microRootWalk
    by_cases hp : T.isMacro s (T.parent u) = true
    · rw [ite_eq_left hp]
      exact ⟨T.isAncestor_refl u, hmic, hp⟩
    · have hpf : T.isMacro s (T.parent u) = false := Bool.eq_false_iff.mpr hp
      rw [ite_eq_right hp]
      have hrec := ih (T.parent u) hdp hpf
      exact ⟨T.isAncestor_trans hrec.1 (T.isAncestor_parent u), hrec.2.1, hrec.2.2⟩

theorem microRoot_spec {s : ℕ} (hs : s < n) {u : Fin n} (hmic : T.isMacro s u = false) :
    T.IsAncestor (T.microRoot s u) u ∧
    T.isMacro s (T.microRoot s u) = false ∧
    T.isMacro s (T.parent (T.microRoot s u)) = true :=
  T.microRootWalk_spec s hs (T.depth u) u rfl hmic

/-- Every micro root `r` has its entire subtree consisting of micro nodes sharing the same
`microRoot`. -/
theorem microRoot_eq_of_mem_subtree {s : ℕ} (hs : s < n) {r u : Fin n}
    (hr_mic : T.isMacro s r = false) (hr_par : T.isMacro s (T.parent r) = true)
    (hru : T.IsAncestor r u) :
    T.microRoot s u = r := by
  have hu_mic : T.isMacro s u = false := by
    simp only [isMacro, decide_eq_false_iff_not, not_lt] at hr_mic ⊢
    exact le_trans (T.subtreeSize_le_of_isAncestor hru) hr_mic
  have hsp := T.microRoot_spec hs hu_mic
  by_contra hne
  have hord := T.isAncestor_iff_depth_le_of_ancestors hsp.1 hru
  by_cases hd : T.depth (T.microRoot s u) ≤ T.depth r
  · have hanc : T.IsAncestor (T.microRoot s u) r := hord.mpr hd
    have hanc_p : T.IsAncestor (T.microRoot s u) (T.parent r) :=
      T.isAncestor_parent_of_strict hanc hne
    have hle := T.subtreeSize_le_of_isAncestor hanc_p
    simp only [isMacro, decide_eq_true_eq, decide_eq_false_iff_not] at hr_par hsp
    omega
  · have hanc : T.IsAncestor r (T.microRoot s u) :=
      (T.isAncestor_iff_depth_le_of_ancestors hru hsp.1).mpr (by omega)
    have hanc_p : T.IsAncestor r (T.parent (T.microRoot s u)) :=
      T.isAncestor_parent_of_strict hanc (Ne.symm hne)
    have hle := T.subtreeSize_le_of_isAncestor hanc_p
    simp only [isMacro, decide_eq_true_eq, decide_eq_false_iff_not] at hr_mic hsp
    omega

/-- List of vertices in `T.subtree r` (in canonical `Fin n` order). -/
def subtreeList (r : Fin n) : List (Fin n) :=
  (List.finRange n).filter (fun v => decide (T.IsAncestor r v))

theorem subtreeList_nodup (r : Fin n) : (T.subtreeList r).Nodup :=
  (List.nodup_finRange n).filter _

theorem mem_subtreeList_iff (r v : Fin n) : v ∈ T.subtreeList r ↔ T.IsAncestor r v := by
  simp [subtreeList]

theorem subtreeList_length (r : Fin n) : (T.subtreeList r).length = T.subtreeSize r := by
  rw [← List.toFinset_card_of_nodup (T.subtreeList_nodup r), ← T.card_subtree r]
  congr 1; ext v; simp [mem_subtreeList_iff, mem_subtree_iff]

/-- Local index of `v` in `subtreeList r`. -/
def subIdx (r v : Fin n) : ℕ := (T.subtreeList r).idxOf v

theorem subIdx_le (r v : Fin n) : T.subIdx r v ≤ n := by
  have h1 := List.idxOf_le_length (l := T.subtreeList r) (a := v)
  rw [T.subtreeList_length] at h1
  exact le_trans h1 (T.subtreeSize_le r)

theorem subIdx_lt {r v : Fin n} (h : T.IsAncestor r v) :
    T.subIdx r v < (T.subtreeList r).length :=
  List.idxOf_lt_length_iff.mpr ((T.mem_subtreeList_iff r v).mpr h)

/-- Local-to-global vertex map for the induced subtree rooted at `r`. -/
def subNode (r : Fin n) (i : Fin (T.subtreeList r).length) : Fin n :=
  (T.subtreeList r)[i.val]'i.isLt

theorem subNode_isAncestor (r : Fin n) (i : Fin (T.subtreeList r).length) :
    T.IsAncestor r (T.subNode r i) :=
  (T.mem_subtreeList_iff r _).mp (List.getElem_mem i.isLt)

theorem subNode_inj (r : Fin n) : Function.Injective (T.subNode r) := by
  intro i j hij
  exact Fin.ext
    ((List.nodup_iff_injective_getElem.mp (T.subtreeList_nodup r)) hij |> congrArg Fin.val)

theorem subNode_subIdx {r v : Fin n} (h : T.IsAncestor r v) :
    T.subNode r ⟨T.subIdx r v, T.subIdx_lt h⟩ = v :=
  List.getElem_idxOf (T.subIdx_lt h)

theorem subIdx_subNode (r : Fin n) (i : Fin (T.subtreeList r).length) :
    T.subIdx r (T.subNode r i) = i.val :=
  idxOf_getElem_of_nodup (T.subtreeList_nodup r) i.val i.isLt

/-- Induced `RootedTree` on the subtree rooted at `r`. -/
def subTree (r : Fin n) : RootedTree (T.subtreeList r).length where
  root := ⟨T.subIdx r r, T.subIdx_lt (T.isAncestor_refl r)⟩
  parent := fun i =>
    if h : T.subNode r i = r then
      ⟨T.subIdx r r, T.subIdx_lt (T.isAncestor_refl r)⟩
    else
      ⟨T.subIdx r (T.parent (T.subNode r i)),
       T.subIdx_lt (T.isAncestor_parent_of_strict (T.subNode_isAncestor r i) (Ne.symm h))⟩
  depth := fun i => T.depth (T.subNode r i) - T.depth r
  parent_root := by
    apply Fin.ext
    have hEq := T.subNode_subIdx (T.isAncestor_refl r)
    simp only [hEq, ↓reduceDIte]
  depth_root := by
    rw [T.subNode_subIdx (T.isAncestor_refl r), Nat.sub_self]
  depth_parent := fun i hi => by
    have hne : T.subNode r i ≠ r := by
      intro heq; apply hi; apply Fin.ext
      have := congrArg (T.subIdx r) heq
      rw [T.subIdx_subNode] at this; exact this
    simp only [hne, ↓reduceDIte]
    have hanc := T.subNode_isAncestor r i
    have hpar_anc := T.isAncestor_parent_of_strict hanc (Ne.symm hne)
    rw [T.subNode_subIdx hpar_anc]
    have hnr : T.subNode r i ≠ T.root := by
      intro hr; have h1 := hanc.1; rw [hr, T.depth_root] at h1
      have : r = T.root := (T.depth_eq_zero_iff r).mp (by omega)
      exact hne (hr.trans this.symm)
    have hdp := T.depth_parent _ hnr
    have h1 := hpar_anc.1
    omega

theorem subTree_subNode_root (r : Fin n) : T.subNode r (T.subTree r).root = r :=
  T.subNode_subIdx (T.isAncestor_refl r)

theorem subTree_subNode_parent (r : Fin n) (i : Fin (T.subtreeList r).length)
    (hi : i ≠ (T.subTree r).root) :
    T.subNode r ((T.subTree r).parent i) = T.parent (T.subNode r i) := by
  have hne : T.subNode r i ≠ r := by
    intro heq; apply hi; apply Fin.ext; dsimp [subTree]
    have := congrArg (T.subIdx r) heq
    rw [T.subIdx_subNode] at this; exact this
  change T.subNode r (if h : T.subNode r i = r then _ else _) = _
  simp only [hne, ↓reduceDIte]
  exact T.subNode_subIdx (T.isAncestor_parent_of_strict (T.subNode_isAncestor r i) (Ne.symm hne))

theorem subTree_isAncestor_iff (r : Fin n) (a b : Fin (T.subtreeList r).length) :
    (T.subTree r).IsAncestor a b ↔ T.IsAncestor (T.subNode r a) (T.subNode r b) := by
  have hwalk : ∀ k (x : Fin (T.subtreeList r).length), k ≤ (T.subTree r).depth x →
      T.subNode r ((T.subTree r).ancestor k x) = T.ancestor k (T.subNode r x) := by
    intro k
    induction k with
    | zero => intro _ _; simp
    | succ k ih =>
      intro x hx
      have hne : x ≠ (T.subTree r).root := by
        intro hr; subst hr; rw [(T.subTree r).depth_root] at hx; omega
      have hdp := (T.subTree r).depth_parent x hne
      rw [ancestor_succ, ancestor_succ, ih _ (by omega), T.subTree_subNode_parent r x hne]
  have ha := (T.subNode_isAncestor r a).1
  have hb := (T.subNode_isAncestor r b).1
  constructor
  · rintro ⟨hd, heq⟩
    have hd' : T.depth (T.subNode r a) ≤ T.depth (T.subNode r b) := by
      dsimp [subTree] at hd; omega
    refine ⟨hd', ?_⟩
    have hsub : T.depth (T.subNode r b) - T.depth (T.subNode r a) =
        (T.subTree r).depth b - (T.subTree r).depth a := by dsimp [subTree]; omega
    rw [hsub, ← hwalk _ b (Nat.sub_le _ _), heq]
  · rintro ⟨hd, heq⟩
    have hd' : (T.subTree r).depth a ≤ (T.subTree r).depth b := by dsimp [subTree]; omega
    refine ⟨hd', T.subNode_inj r ?_⟩
    have hsub : (T.subTree r).depth b - (T.subTree r).depth a =
        T.depth (T.subNode r b) - T.depth (T.subNode r a) := by dsimp [subTree]; omega
    rw [hwalk _ b (Nat.sub_le _ _), hsub, heq]

/-- **Weighted ancestor reduction across pruning (micro case)**: when `wt (microRoot s u) ≤ t`,
the weighted ancestor lies inside the detached micro subtree `T.subTree (microRoot s u)`. -/
theorem weightedAncestor_micro_ge {wt : Fin n → ℕ} {s : ℕ} (hs : s < n)
    {u : Fin n} (hmic : T.isMacro s u = false) {t : ℕ}
    (a : Fin (T.subtreeList (T.microRoot s u)).length) :
    (T.subTree (T.microRoot s u)).IsWeightedAncestor
      (fun i => wt (T.subNode (T.microRoot s u) i))
      ⟨T.subIdx (T.microRoot s u) u, T.subIdx_lt (T.microRoot_spec hs hmic).1⟩ t a ↔
    T.IsWeightedAncestor wt u t (T.subNode (T.microRoot s u) a) := by
  let r := T.microRoot s u
  have hru : T.IsAncestor r u := (T.microRoot_spec hs hmic).1
  let u' : Fin (T.subtreeList r).length := ⟨T.subIdx r u, T.subIdx_lt hru⟩
  have hu' : T.subNode r u' = u := T.subNode_subIdx hru
  constructor
  · rintro ⟨hanc, hwt, hmax⟩
    have hanc' : T.IsAncestor (T.subNode r a) u := by
      rw [← hu']; exact (T.subTree_isAncestor_iff r a u').mp hanc
    refine ⟨hanc', hwt, fun b hbu hbt => ?_⟩
    by_cases hrb : T.IsAncestor r b
    · let b' : Fin (T.subtreeList r).length := ⟨T.subIdx r b, T.subIdx_lt hrb⟩
      have hb' : T.subNode r b' = b := T.subNode_subIdx hrb
      have hb_u' : (T.subTree r).IsAncestor b' u' :=
        (T.subTree_isAncestor_iff r b' u').mpr (by rw [hb', hu']; exact hbu)
      have hba' := hmax b' hb_u' (by dsimp only; rw [hb']; exact hbt)
      rw [← hb']; exact (T.subTree_isAncestor_iff r b' a).mp hba'
    · have hbr : T.IsAncestor b r := by
        by_cases hd : T.depth b ≤ T.depth r
        · exact (T.isAncestor_iff_depth_le_of_ancestors hbu hru).mpr hd
        · exact absurd ((T.isAncestor_iff_depth_le_of_ancestors hru hbu).mpr (by omega)) hrb
      exact T.isAncestor_trans hbr (T.subNode_isAncestor r a)
  · rintro ⟨hanc, hwt, hmax⟩
    refine ⟨(T.subTree_isAncestor_iff r a u').mpr (by rw [hu']; exact hanc), hwt,
      fun b' hb' hbt => ?_⟩
    have hbu : T.IsAncestor (T.subNode r b') u := by
      rw [← hu']; exact (T.subTree_isAncestor_iff r b' u').mp hb'
    exact (T.subTree_isAncestor_iff r b' a).mpr (hmax _ hbu hbt)

/-- **Weighted ancestor reduction across pruning (macro jump case)**: when
`t < wt (microRoot s u)`, the weighted ancestor equals the weighted ancestor of
`parent (microRoot s u)` in `T.prunedTree s hs`. -/
theorem weightedAncestor_micro_lt {wt : Fin n → ℕ} (hw : T.WeaklyIncreasing wt)
    {s : ℕ} (hs : s < n) {u : Fin n} (hmic : T.isMacro s u = false) {t : ℕ}
    (hlt : t < wt (T.microRoot s u)) (a : Fin (T.macroCount s)) :
    (T.prunedTree s hs).IsWeightedAncestor (fun i => wt (T.macroNode s i))
      ⟨T.macroIdx s (T.parent (T.microRoot s u)),
       T.macroIdx_lt ((T.mem_macroList_iff s _).mpr (by
         have := (T.microRoot_spec hs hmic).2.2; simpa [isMacro] using this))⟩ t a ↔
    T.IsWeightedAncestor wt u t (T.macroNode s a) := by
  set r := T.microRoot s u
  have hsp : T.IsAncestor r u ∧ T.isMacro s r = false ∧ T.isMacro s (T.parent r) = true :=
    T.microRoot_spec hs hmic
  have hpm : T.parent r ∈ T.macroList s :=
    (T.mem_macroList_iff s _).mpr (by simpa [isMacro] using hsp.2.2)
  let p' : Fin (T.macroCount s) := ⟨T.macroIdx s (T.parent r), T.macroIdx_lt hpm⟩
  have hp' : T.macroNode s p' = T.parent r := T.macroNode_macroIdx hpm
  have hpr_u : T.IsAncestor (T.parent r) u := T.isAncestor_trans (T.isAncestor_parent r) hsp.1
  constructor
  · rintro ⟨hanc, hwt, hmax⟩
    have ha_pr : T.IsAncestor (T.macroNode s a) (T.parent r) := by
      rw [← hp']; exact (T.prunedTree_isAncestor_iff hs a p').mp hanc
    refine ⟨T.isAncestor_trans ha_pr hpr_u, hwt, fun b hbu hbt => ?_⟩
    have hnot_rb : ¬ T.IsAncestor r b := by
      intro hrb; have := hw.ancestor_le hrb; omega
    have hbr : T.IsAncestor b r := by
      by_cases hd : T.depth b ≤ T.depth r
      · exact (T.isAncestor_iff_depth_le_of_ancestors hbu hsp.1).mpr hd
      · exact absurd ((T.isAncestor_iff_depth_le_of_ancestors hsp.1 hbu).mpr (by omega)) hnot_rb
    have hbne : b ≠ r := by intro heq; subst heq; omega
    have hb_pr : T.IsAncestor b (T.parent r) := T.isAncestor_parent_of_strict hbr hbne
    have hbm : b ∈ T.macroList s := by
      rw [T.mem_macroList_iff]
      have h1 := T.subtreeSize_le_of_isAncestor hb_pr
      have h2 := (T.mem_macroList_iff s _).mp hpm
      omega
    let b' : Fin (T.macroCount s) := ⟨T.macroIdx s b, T.macroIdx_lt hbm⟩
    have hb' : T.macroNode s b' = b := T.macroNode_macroIdx hbm
    have hbp' : (T.prunedTree s hs).IsAncestor b' p' :=
      (T.prunedTree_isAncestor_iff hs b' p').mpr (by rw [hb', hp']; exact hb_pr)
    have hba' := hmax b' hbp' (by dsimp only; rw [hb']; exact hbt)
    rw [← hb']; exact (T.prunedTree_isAncestor_iff hs b' a).mp hba'
  · rintro ⟨hanc, hwt, hmax⟩
    have hnot_ra : ¬ T.IsAncestor r (T.macroNode s a) := by
      intro hra; have := hw.ancestor_le hra; omega
    have har : T.IsAncestor (T.macroNode s a) r := by
      by_cases hd : T.depth (T.macroNode s a) ≤ T.depth r
      · exact (T.isAncestor_iff_depth_le_of_ancestors hanc hsp.1).mpr hd
      · exact absurd ((T.isAncestor_iff_depth_le_of_ancestors hsp.1 hanc).mpr (by omega)) hnot_ra
    have hane : T.macroNode s a ≠ r := by intro heq; rw [heq] at hwt; omega
    have ha_pr : T.IsAncestor (T.macroNode s a) (T.parent r) :=
      T.isAncestor_parent_of_strict har hane
    refine ⟨(T.prunedTree_isAncestor_iff hs a p').mpr (by rw [hp']; exact ha_pr), hwt,
      fun b' hb' hbt => ?_⟩
    have hb_pr : T.IsAncestor (T.macroNode s b') (T.parent r) := by
      rw [← hp']; exact (T.prunedTree_isAncestor_iff hs b' p').mp hb'
    exact (T.prunedTree_isAncestor_iff hs b' a).mpr (hmax _ (T.isAncestor_trans hb_pr hpr_u) hbt)

/-! ## Level-3 universal lookup-table size bound -/

private theorem two_mul_sq_le_two_pow {k : ℕ} (hk : 10 ≤ k) :
    2 * (k + 1) * (k + 1) ≤ 2 ^ (k - 1) - 1 := by
  induction k with
  | zero => omega
  | succ m ih =>
    by_cases hm : 10 ≤ m
    · have hrec := ih hm
      have hpow : 2 ^ m = 2 * 2 ^ (m - 1) := by
        rw [mul_comm, ← pow_succ, Nat.sub_add_cancel (by omega)]
      have hsq : 2 * (m + 1 + 1) * (m + 1 + 1) ≤ 2 * (2 * (m + 1) * (m + 1)) := by nlinarith
      have hm1 : m + 1 - 1 = m := by omega
      rw [hm1, hpow]; omega
    · have : m = 9 := by omega
      subst this; decide

/-- For `s₁ = Nat.log 2 n + 1`, `s₂ = Nat.log 2 s₁ + 1`, `b = Nat.clog 2 (s₂ + 1)`:
whenever `10 ≤ s₂`, the universal Level-3 weighted-ancestor lookup table of
`2 ^ (2 * s₂ * b) * (s₂ + 1) ^ 2` entries fits strictly within `n` words. -/
theorem tinyTableSize_le {n : ℕ} (hn : 1 ≤ n)
    (hs₂ : 10 ≤ Nat.log 2 (Nat.log 2 n + 1) + 1) :
    let s₁ := Nat.log 2 n + 1
    let s₂ := Nat.log 2 s₁ + 1
    let b := Nat.clog 2 (s₂ + 1)
    2 ^ (2 * s₂ * b) * (s₂ + 1) ^ 2 ≤ n := by
  dsimp only
  set s₁ := Nat.log 2 n + 1
  set s₂ := Nat.log 2 s₁ + 1
  set b := Nat.clog 2 (s₂ + 1)
  have hb_le : b ≤ s₂ + 1 := by
    refine Nat.clog_le_of_le_pow ?_
    have hlt : s₂ + 1 < 2 ^ (s₂ + 1) := Nat.lt_two_pow_self
    omega
  have hpow_b : s₂ + 1 ≤ 2 ^ b := Nat.le_pow_clog (by omega) (s₂ + 1)
  have h1 : 2 ^ (2 * s₂ * b) * (s₂ + 1) ^ 2 ≤ 2 ^ (2 * (s₂ + 1) * b) := by
    calc 2 ^ (2 * s₂ * b) * (s₂ + 1) ^ 2
        ≤ 2 ^ (2 * s₂ * b) * (2 ^ b) ^ 2 := by gcongr
      _ = 2 ^ (2 * s₂ * b + 2 * b) := by rw [← pow_mul, ← pow_add, mul_comm b 2]
      _ = 2 ^ (2 * (s₂ + 1) * b) := by congr 1; ring
  have h2 : 2 * (s₂ + 1) * b ≤ 2 ^ (s₂ - 1) - 1 := by
    calc 2 * (s₂ + 1) * b ≤ 2 * (s₂ + 1) * (s₂ + 1) := by gcongr
      _ ≤ 2 ^ (s₂ - 1) - 1 := two_mul_sq_le_two_pow hs₂
  have h3 : 2 ^ (s₂ - 1) ≤ s₁ := by
    have : s₂ - 1 = Nat.log 2 s₁ := by omega
    rw [this]; exact Nat.pow_log_le_self 2 (by omega)
  have h4 : 2 ^ (s₂ - 1) - 1 ≤ Nat.log 2 n := by omega
  have h5 : 2 ^ (Nat.log 2 n) ≤ n := Nat.pow_log_le_self 2 (by omega)
  exact le_trans h1 (le_trans (Nat.pow_le_pow_right (by omega) (le_trans h2 h4)) h5)

end Papers.arxiv_2606_31030.RootedTree
