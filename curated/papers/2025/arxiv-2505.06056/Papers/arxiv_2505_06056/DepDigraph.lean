module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Simon Märtens, Uwe Naumann,
"Scheduled Jacobian Chaining", arXiv:2505.06056 (v1),
https://arxiv.org/abs/2505.06056v1. Original paper copyright (c) 2025 Simon Märtens,
Uwe Naumann, licensed under Creative Commons Attribution 4.0 International (CC BY 4.0)
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5
of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md.
-/

public import PaperLib.Optimization.Combinatorial.PrecedenceSchedule
public import Papers.arxiv_2505_06056.Defs

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card

/-!
# Elimination Tree Task Dependency Digraphs and Step Costs

Task-dependency digraphs and per-step FMA cost assignments for elimination trees (`ElimTree`),
built directly on the shared `Digraph` and `Scheduling` abstractions from
`PaperLib.Optimization.Combinatorial.PrecedenceSchedule`:

1. **`ElimTree.rootIdx`, `ElimTree.parentIdx`, and `ElimTree.depDigraph`**: canonical post-order
   dependency digraph `Digraph (Fin T.numSteps)` proving `Digraph.IsStrictRootedInTree T.rootIdx`
   and `T.depDigraph.reverse.leafCount = T.numAccumulations`.
2. **`ElimTree.stepCost`**: post-order task FMA duration function matching `T.rootStepCost` at
   `T.rootIdx` and summing to `T.seqCost`.

## Main declarations

* `Papers.arxiv_2505_06056.ElimTree.rootIdx`, `Papers.arxiv_2505_06056.ElimTree.parentIdx`
* `Papers.arxiv_2505_06056.ElimTree.depDigraph`
* `Papers.arxiv_2505_06056.ElimTree.depDigraph_isStrictRootedInTree`
* `Papers.arxiv_2505_06056.ElimTree.card_inTreeLeaf_depDigraph`
* `Papers.arxiv_2505_06056.ElimTree.leafCount_reverse_depDigraph`
* `Papers.arxiv_2505_06056.ElimTree.stepCost`, `Papers.arxiv_2505_06056.ElimTree.sum_stepCost`

## Source correspondence

Corresponds to Section 2.1 and Section 2.3 of `content/`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2505_06056

open scoped BigOperators

/-! ### 1. Task Dependency Digraph on Post-Order Step Indices -/

/-- The unique final (sink) root step index of an `ElimTree` in post-order indexing. -/
@[expose] def ElimTree.rootIdx {i j : ℕ} (T : ElimTree i j) : Fin T.numSteps :=
  ⟨T.numSteps - 1, Nat.sub_lt T.numSteps_pos zero_lt_one⟩

@[simp]
theorem ElimTree.rootIdx_val {i j : ℕ} (T : ElimTree i j) :
    T.rootIdx.1 = T.numSteps - 1 := rfl

/-- Parent index map assigning each non-root task in `Fin T.numSteps` to its unique consumer task,
fixing `T.rootIdx`. -/
@[expose] def ElimTree.parentIdx : {i j : ℕ} → (T : ElimTree i j) →
    Fin T.numSteps → Fin T.numSteps
  | _, _, .accTan _ => fun u ↦ u
  | _, _, .accAdj _ => fun u ↦ u
  | _, _, .eliTan _ _ _ right => fun u ↦
      if h : u.1 < right.numSteps then
        let u' : Fin right.numSteps := ⟨u.1, h⟩
        if u' = right.rootIdx then (ElimTree.eliTan _ _ _ right).rootIdx
        else ⟨(right.parentIdx u').1, Nat.lt_succ_of_lt (right.parentIdx u').2⟩
      else (ElimTree.eliTan _ _ _ right).rootIdx
  | _, _, .eliAdj _ _ _ left => fun u ↦
      if h : u.1 < left.numSteps then
        let u' : Fin left.numSteps := ⟨u.1, h⟩
        if u' = left.rootIdx then (ElimTree.eliAdj _ _ _ left).rootIdx
        else ⟨(left.parentIdx u').1, Nat.lt_succ_of_lt (left.parentIdx u').2⟩
      else (ElimTree.eliAdj _ _ _ left).rootIdx
  | _, _, .eliMul _ _ _ left right => fun u ↦
      if h1 : u.1 < left.numSteps then
        let u' : Fin left.numSteps := ⟨u.1, h1⟩
        if u' = left.rootIdx then (ElimTree.eliMul _ _ _ left right).rootIdx
        else ⟨(left.parentIdx u').1,
          Nat.lt_succ_of_lt (Nat.lt_add_right right.numSteps (left.parentIdx u').2)⟩
      else if h2 : u.1 < left.numSteps + right.numSteps then
        let u' : Fin right.numSteps := ⟨u.1 - left.numSteps, by omega⟩
        if u' = right.rootIdx then (ElimTree.eliMul _ _ _ left right).rootIdx
        else ⟨left.numSteps + (right.parentIdx u').1,
          Nat.lt_succ_of_lt (Nat.add_lt_add_left (right.parentIdx u').2 left.numSteps)⟩
      else (ElimTree.eliMul _ _ _ left right).rootIdx

theorem ElimTree.parentIdx_lt_of_ne_rootIdx {i j : ℕ} (T : ElimTree i j)
    {u : Fin T.numSteps} (hu : u ≠ T.rootIdx) : u.1 < (T.parentIdx u).1 := by
  induction T with
  | accTan _ =>
    exfalso; apply hu; ext
    have hu0 := u.2
    simp only [ElimTree.numSteps_accTan] at hu0
    simp only [ElimTree.rootIdx_val, ElimTree.numSteps_accTan]
    omega
  | accAdj _ =>
    exfalso; apply hu; ext
    have hu0 := u.2
    simp only [ElimTree.numSteps_accAdj] at hu0
    simp only [ElimTree.rootIdx_val, ElimTree.numSteps_accAdj]
    omega
  | eliTan k hik hkj right ih =>
    have hne : u.1 ≠ right.numSteps := by
      intro heq; apply hu; ext
      simp only [ElimTree.rootIdx_val, ElimTree.numSteps_eliTan, add_tsub_cancel_right]
      exact heq
    have hlt : u.1 < right.numSteps := by
      have := u.2
      simp only [ElimTree.numSteps_eliTan] at this
      omega
    unfold parentIdx
    rw [dite_eq_left_of_eq_true (eq_true hlt)]
    dsimp only
    split_ifs with hr
    · simp only [ElimTree.rootIdx_val, ElimTree.numSteps_eliTan, add_tsub_cancel_right]
      exact hlt
    · exact ih hr
  | eliAdj k hik hkj left ih =>
    have hne : u.1 ≠ left.numSteps := by
      intro heq; apply hu; ext
      simp only [ElimTree.rootIdx_val, ElimTree.numSteps_eliAdj, add_tsub_cancel_right]
      exact heq
    have hlt : u.1 < left.numSteps := by
      have := u.2
      simp only [ElimTree.numSteps_eliAdj] at this
      omega
    unfold parentIdx
    rw [dite_eq_left_of_eq_true (eq_true hlt)]
    dsimp only
    split_ifs with hr
    · simp only [ElimTree.rootIdx_val, ElimTree.numSteps_eliAdj, add_tsub_cancel_right]
      exact hlt
    · exact ih hr
  | eliMul k hik hkj left right ihL ihR =>
    have hne : u.1 ≠ left.numSteps + right.numSteps := by
      intro heq; apply hu; ext
      simp only [ElimTree.rootIdx_val, ElimTree.numSteps_eliMul, add_tsub_cancel_right]
      exact heq
    have hlt_tot : u.1 < left.numSteps + right.numSteps := by
      have := u.2
      simp only [ElimTree.numSteps_eliMul] at this
      omega
    unfold parentIdx
    by_cases h1 : u.1 < left.numSteps
    · rw [dite_eq_left_of_eq_true (eq_true h1)]
      dsimp only
      split_ifs with hr
      · simp only [ElimTree.rootIdx_val, ElimTree.numSteps_eliMul, add_tsub_cancel_right]
        exact hlt_tot
      · exact ihL hr
    · rw [dite_eq_right_of_eq_false (eq_false h1), dite_eq_left_of_eq_true (eq_true hlt_tot)]
      dsimp only
      split_ifs with hr
      · simp only [ElimTree.rootIdx_val, ElimTree.numSteps_eliMul, add_tsub_cancel_right]
        exact hlt_tot
      · have := ihR hr
        dsimp only at this ⊢
        omega

private lemma parentIdx_eliTan_val {i j : ℕ} (k : ℕ) (hik : i ≤ k) (hkj : k < j)
    (right : ElimTree i k) (u : Fin (ElimTree.eliTan k hik hkj right).numSteps)
    (hu : u.1 < right.numSteps) :
    ((ElimTree.eliTan k hik hkj right).parentIdx u).1 =
      if ⟨u.1, hu⟩ = right.rootIdx then right.numSteps else (right.parentIdx ⟨u.1, hu⟩).1 := by
  conv_lhs => unfold ElimTree.parentIdx
  rw [dite_eq_left_of_eq_true (eq_true hu)]
  dsimp only
  split_ifs
  · simp
  · rfl

private lemma parentIdx_eliAdj_val {i j : ℕ} (k : ℕ) (hik : i ≤ k) (hkj : k < j)
    (left : ElimTree (k + 1) j) (u : Fin (ElimTree.eliAdj k hik hkj left).numSteps)
    (hu : u.1 < left.numSteps) :
    ((ElimTree.eliAdj k hik hkj left).parentIdx u).1 =
      if ⟨u.1, hu⟩ = left.rootIdx then left.numSteps else (left.parentIdx ⟨u.1, hu⟩).1 := by
  conv_lhs => unfold ElimTree.parentIdx
  rw [dite_eq_left_of_eq_true (eq_true hu)]
  dsimp only
  split_ifs
  · simp
  · rfl

theorem ElimTree.parentIdx_eliMul_left_val {i j : ℕ} (k : ℕ) (hik : i ≤ k) (hkj : k < j)
    (left : ElimTree (k + 1) j) (right : ElimTree i k)
    (u : Fin (ElimTree.eliMul k hik hkj left right).numSteps)
    (hu : u.1 < left.numSteps) :
    ((ElimTree.eliMul k hik hkj left right).parentIdx u).1 =
      if ⟨u.1, hu⟩ = left.rootIdx then left.numSteps + right.numSteps
      else (left.parentIdx ⟨u.1, hu⟩).1 := by
  conv_lhs => unfold ElimTree.parentIdx
  rw [dite_eq_left_of_eq_true (eq_true hu)]
  dsimp only
  split_ifs
  · simp
  · rfl

theorem ElimTree.parentIdx_eliMul_right_val {i j : ℕ} (k : ℕ) (hik : i ≤ k) (hkj : k < j)
    (left : ElimTree (k + 1) j) (right : ElimTree i k)
    (u : Fin (ElimTree.eliMul k hik hkj left right).numSteps)
    (h1 : ¬ u.1 < left.numSteps) (h2 : u.1 < left.numSteps + right.numSteps) :
    ((ElimTree.eliMul k hik hkj left right).parentIdx u).1 =
      if ⟨u.1 - left.numSteps, by omega⟩ = right.rootIdx then left.numSteps + right.numSteps
      else left.numSteps + (right.parentIdx ⟨u.1 - left.numSteps, by omega⟩).1 := by
  conv_lhs => unfold ElimTree.parentIdx
  rw [dite_eq_right_of_eq_false (eq_false h1), dite_eq_left_of_eq_true (eq_true h2)]
  dsimp only
  split_ifs
  · simp
  · rfl

/-- The task-dependency digraph `T.depDigraph : Digraph (Fin T.numSteps)` of an `ElimTree`. -/
@[expose] def ElimTree.depDigraph {i j : ℕ} (T : ElimTree i j) : Digraph (Fin T.numSteps) where
  Adj u v := u ≠ T.rootIdx ∧ T.parentIdx u = v

theorem ElimTree.depDigraph_adj_iff {i j : ℕ} (T : ElimTree i j) (u v : Fin T.numSteps) :
    T.depDigraph.Adj u v ↔ u ≠ T.rootIdx ∧ T.parentIdx u = v := by exact Iff.rfl

/-- Every `ElimTree` dependency graph `T.depDigraph` is a strict rooted in-tree with sink
`T.rootIdx` (Section 2.1). -/
theorem ElimTree.depDigraph_isStrictRootedInTree {i j : ℕ} (T : ElimTree i j) :
    T.depDigraph.IsStrictRootedInTree T.rootIdx := by
  refine Digraph.isStrictRootedInTree_of_parentMap T.depDigraph T.rootIdx T.parentIdx
    (fun u ↦ T.numSteps - 1 - u.1) (fun u v ↦ T.depDigraph_adj_iff u v) fun u hu ↦ ?_
  have hlt := T.parentIdx_lt_of_ne_rootIdx hu
  have hlt_num := (T.parentIdx u).2
  omega

/-- Every task `u : Fin T.numSteps` reaches the root task `T.rootIdx` in `T.depDigraph`. -/
theorem ElimTree.depDigraph_reach_root {i j : ℕ} (T : ElimTree i j) (u : Fin T.numSteps) :
    Relation.ReflTransGen T.depDigraph.Adj u T.rootIdx := by
  obtain ⟨pu, -, -⟩ := T.depDigraph_isStrictRootedInTree.2.2 u
  exact Digraph.nonempty_arrowWalk_iff_reflTransGen.mp ⟨pu⟩

/-! ### 2. In-Tree Leaves Equal Accumulation Steps -/

private lemma isInTreeLeaf_accTan (i : ℕ) (v : Fin (ElimTree.accTan i).numSteps) :
    (ElimTree.accTan i).depDigraph.IsInTreeLeaf v := by
  rw [Digraph.isInTreeLeaf_iff_isSource, Digraph.isSource_iff]
  intro u huv
  rw [ElimTree.depDigraph_adj_iff] at huv
  apply huv.1
  ext
  have hu := u.2
  have hrv := (ElimTree.accTan i).rootIdx.2
  simp only [ElimTree.numSteps_accTan] at hu hrv
  omega

private lemma isInTreeLeaf_accAdj (i : ℕ) (v : Fin (ElimTree.accAdj i).numSteps) :
    (ElimTree.accAdj i).depDigraph.IsInTreeLeaf v := by
  rw [Digraph.isInTreeLeaf_iff_isSource, Digraph.isSource_iff]
  intro u huv
  rw [ElimTree.depDigraph_adj_iff] at huv
  apply huv.1
  ext
  have hu := u.2
  have hrv := (ElimTree.accAdj i).rootIdx.2
  simp only [ElimTree.numSteps_accAdj] at hu hrv
  omega

private lemma isInTreeLeaf_prefix_iff {N M : ℕ} (hMN : M < N)
    (D : Digraph (Fin N)) (Dsub : Digraph (Fin M))
    (p : Fin N → Fin N) (psub : Fin M → Fin M)
    (r : Fin N) (rsub : Fin M)
    (hAdj : ∀ u v, D.Adj u v ↔ u ≠ r ∧ p u = v)
    (hAdjSub : ∀ u v, Dsub.Adj u v ↔ u ≠ rsub ∧ psub u = v)
    (hr : r.1 = N - 1)
    (hp_lt : ∀ u (hu : u.1 < M),
      (p u).1 = if ⟨u.1, hu⟩ = rsub then N - 1 else (psub ⟨u.1, hu⟩).1)
    (hp_ge : ∀ u, M ≤ u.1 → u.1 < N - 1 → M ≤ (p u).1)
    {v : Fin N} (hv : v.1 < M) :
    D.IsInTreeLeaf v ↔ Dsub.IsInTreeLeaf ⟨v.1, hv⟩ := by
  simp only [Digraph.isInTreeLeaf_iff_isSource, Digraph.isSource_iff]
  constructor
  · intro h u' hu'
    rw [hAdjSub] at hu'
    let u : Fin N := ⟨u'.1, by omega⟩
    have hu_ne : u ≠ r := fun heq ↦ by
      have := congrArg Fin.val heq; dsimp only [u] at this; omega
    have hu'_eq : (⟨u.1, u'.2⟩ : Fin M) = u' := Fin.ext rfl
    have hpu : (p u).1 = v.1 := by
      rw [hp_lt u u'.2]
      simp only [hu'_eq, hu'.1, ↓reduceIte]
      exact congrArg Fin.val hu'.2
    exact h u ((hAdj u v).mpr ⟨hu_ne, Fin.ext hpu⟩)
  · intro h u huv
    rw [hAdj] at huv
    have hu_lt_tot : u.1 < N - 1 := by
      have := u.2
      have hne : u.1 ≠ N - 1 := fun heq ↦ huv.1 (Fin.ext (by omega))
      omega
    by_cases hu_sub : u.1 < M
    · have hpu := congrArg Fin.val huv.2
      rw [hp_lt u hu_sub] at hpu
      split_ifs at hpu with hur
      · omega
      · exact h ⟨u.1, hu_sub⟩ ((hAdjSub _ _).mpr ⟨hur, Fin.ext hpu⟩)
    · have := hp_ge u (by omega) hu_lt_tot
      have hpu := congrArg Fin.val huv.2
      omega

private lemma isInTreeLeaf_not_root_of_child {N : ℕ} (D : Digraph (Fin N)) (r c : Fin N)
    (hpc : D.Adj c r) : ¬ D.IsInTreeLeaf r := by
  rw [Digraph.isInTreeLeaf_iff_isSource, Digraph.isSource_iff]
  intro h; exact h c hpc

private lemma isInTreeLeaf_eliTan_iff {i j : ℕ} (k : ℕ) (hik : i ≤ k) (hkj : k < j)
    (right : ElimTree i k) (v : Fin (ElimTree.eliTan k hik hkj right).numSteps) :
    (ElimTree.eliTan k hik hkj right).depDigraph.IsInTreeLeaf v ↔
      ∃ h : v.1 < right.numSteps, right.depDigraph.IsInTreeLeaf ⟨v.1, h⟩ := by
  by_cases hv : v.1 < right.numSteps
  · have hiff := isInTreeLeaf_prefix_iff
      (by simp only [ElimTree.numSteps_eliTan]; omega)
      (ElimTree.eliTan k hik hkj right).depDigraph right.depDigraph
      (ElimTree.eliTan k hik hkj right).parentIdx right.parentIdx
      (ElimTree.eliTan k hik hkj right).rootIdx right.rootIdx
      (ElimTree.eliTan k hik hkj right).depDigraph_adj_iff right.depDigraph_adj_iff
      (by simp)
      (fun u hu ↦ by
        rw [parentIdx_eliTan_val k hik hkj right u hu]
        simp [ElimTree.numSteps_eliTan])
      (fun _ h1 h2 ↦ by simp only [ElimTree.numSteps_eliTan] at h2; omega) hv
    exact ⟨fun h ↦ ⟨hv, hiff.mp h⟩, fun ⟨_, h⟩ ↦ hiff.mpr h⟩
  · constructor
    · intro hs; exfalso
      have hv_root : v = (ElimTree.eliTan k hik hkj right).rootIdx := by
        ext; have := v.2; simp only [ElimTree.numSteps_eliTan] at this
        simp only [ElimTree.rootIdx_val, ElimTree.numSteps_eliTan, add_tsub_cancel_right]; omega
      subst hv_root
      let r' : Fin (ElimTree.eliTan k hik hkj right).numSteps :=
        ⟨right.rootIdx.1, Nat.lt_succ_of_lt right.rootIdx.2⟩
      have hr'_ne : r' ≠ (ElimTree.eliTan k hik hkj right).rootIdx := by
        intro heq; have := congrArg Fin.val heq
        simp only [ElimTree.rootIdx_val, ElimTree.numSteps_eliTan, add_tsub_cancel_right] at this
        have hr := right.rootIdx.2; dsimp only [r'] at this; omega
      have hadj : (ElimTree.eliTan k hik hkj right).depDigraph.Adj r'
          (ElimTree.eliTan k hik hkj right).rootIdx := by
        rw [ElimTree.depDigraph_adj_iff]
        refine ⟨hr'_ne, Fin.ext ?_⟩
        rw [parentIdx_eliTan_val k hik hkj right r' right.rootIdx.2]
        have heq_r : (⟨r'.1, right.rootIdx.2⟩ : Fin right.numSteps) = right.rootIdx := Fin.ext rfl
        simp [heq_r]
      exact isInTreeLeaf_not_root_of_child _ _ r' hadj hs
    · rintro ⟨h, _⟩; exact absurd h hv

private lemma isInTreeLeaf_eliAdj_iff {i j : ℕ} (k : ℕ) (hik : i ≤ k) (hkj : k < j)
    (left : ElimTree (k + 1) j) (v : Fin (ElimTree.eliAdj k hik hkj left).numSteps) :
    (ElimTree.eliAdj k hik hkj left).depDigraph.IsInTreeLeaf v ↔
      ∃ h : v.1 < left.numSteps, left.depDigraph.IsInTreeLeaf ⟨v.1, h⟩ := by
  by_cases hv : v.1 < left.numSteps
  · have hiff := isInTreeLeaf_prefix_iff
      (by simp only [ElimTree.numSteps_eliAdj]; omega)
      (ElimTree.eliAdj k hik hkj left).depDigraph left.depDigraph
      (ElimTree.eliAdj k hik hkj left).parentIdx left.parentIdx
      (ElimTree.eliAdj k hik hkj left).rootIdx left.rootIdx
      (ElimTree.eliAdj k hik hkj left).depDigraph_adj_iff left.depDigraph_adj_iff
      (by simp)
      (fun u hu ↦ by
        rw [parentIdx_eliAdj_val k hik hkj left u hu]
        simp [ElimTree.numSteps_eliAdj])
      (fun _ h1 h2 ↦ by simp only [ElimTree.numSteps_eliAdj] at h2; omega) hv
    exact ⟨fun h ↦ ⟨hv, hiff.mp h⟩, fun ⟨_, h⟩ ↦ hiff.mpr h⟩
  · constructor
    · intro hs; exfalso
      have hv_root : v = (ElimTree.eliAdj k hik hkj left).rootIdx := by
        ext; have := v.2; simp only [ElimTree.numSteps_eliAdj] at this
        simp only [ElimTree.rootIdx_val, ElimTree.numSteps_eliAdj, add_tsub_cancel_right]; omega
      subst hv_root
      let r' : Fin (ElimTree.eliAdj k hik hkj left).numSteps :=
        ⟨left.rootIdx.1, Nat.lt_succ_of_lt left.rootIdx.2⟩
      have hr'_ne : r' ≠ (ElimTree.eliAdj k hik hkj left).rootIdx := by
        intro heq; have := congrArg Fin.val heq
        simp only [ElimTree.rootIdx_val, ElimTree.numSteps_eliAdj, add_tsub_cancel_right] at this
        have hr := left.rootIdx.2; dsimp only [r'] at this; omega
      have hadj : (ElimTree.eliAdj k hik hkj left).depDigraph.Adj r'
          (ElimTree.eliAdj k hik hkj left).rootIdx := by
        rw [ElimTree.depDigraph_adj_iff]
        refine ⟨hr'_ne, Fin.ext ?_⟩
        rw [parentIdx_eliAdj_val k hik hkj left r' left.rootIdx.2]
        have heq_r : (⟨r'.1, left.rootIdx.2⟩ : Fin left.numSteps) = left.rootIdx := Fin.ext rfl
        simp [heq_r]
      exact isInTreeLeaf_not_root_of_child _ _ r' hadj hs
    · rintro ⟨h, _⟩; exact absurd h hv

private lemma isInTreeLeaf_eliMul_iff {i j : ℕ} (k : ℕ) (hik : i ≤ k) (hkj : k < j)
    (left : ElimTree (k + 1) j) (right : ElimTree i k)
    (v : Fin (ElimTree.eliMul k hik hkj left right).numSteps) :
    (ElimTree.eliMul k hik hkj left right).depDigraph.IsInTreeLeaf v ↔
      (∃ h1 : v.1 < left.numSteps, left.depDigraph.IsInTreeLeaf ⟨v.1, h1⟩) ∨
      (∃ h2 : left.numSteps ≤ v.1 ∧ v.1 < left.numSteps + right.numSteps,
        right.depDigraph.IsInTreeLeaf ⟨v.1 - left.numSteps, by omega⟩) := by
  by_cases h1 : v.1 < left.numSteps
  · have hiff := isInTreeLeaf_prefix_iff
      (by simp only [ElimTree.numSteps_eliMul]; have := right.numSteps_pos; omega)
      (ElimTree.eliMul k hik hkj left right).depDigraph left.depDigraph
      (ElimTree.eliMul k hik hkj left right).parentIdx left.parentIdx
      (ElimTree.eliMul k hik hkj left right).rootIdx left.rootIdx
      (ElimTree.eliMul k hik hkj left right).depDigraph_adj_iff left.depDigraph_adj_iff
      (by simp)
      (fun u hu ↦ by
        rw [ElimTree.parentIdx_eliMul_left_val k hik hkj left right u hu]
        simp [ElimTree.numSteps_eliMul])
      (fun u hu1 hu2 ↦ by
        simp only [ElimTree.numSteps_eliMul, add_tsub_cancel_right] at hu2
        rw [ElimTree.parentIdx_eliMul_right_val k hik hkj left right u (not_lt_of_ge hu1) hu2]
        split_ifs <;> omega) h1
    constructor
    · intro h; exact Or.inl ⟨h1, hiff.mp h⟩
    · rintro (⟨_, h⟩ | ⟨h2, _⟩)
      · exact hiff.mpr h
      · exact absurd h1 (not_lt_of_ge h2.1)
  · by_cases h2 : v.1 < left.numSteps + right.numSteps
    · have hh2 : left.numSteps ≤ v.1 ∧ v.1 < left.numSteps + right.numSteps := ⟨by omega, h2⟩
      simp only [Digraph.isInTreeLeaf_iff_isSource, Digraph.isSource_iff]
      constructor
      · intro h
        refine Or.inr ⟨hh2, fun u' hu' ↦ ?_⟩
        rw [right.depDigraph_adj_iff] at hu'
        let u : Fin (ElimTree.eliMul k hik hkj left right).numSteps :=
          ⟨left.numSteps + u'.1, by simp only [ElimTree.numSteps_eliMul]; have := u'.2; omega⟩
        have hu_ne : u ≠ (ElimTree.eliMul k hik hkj left right).rootIdx := by
          intro heq; have := congrArg Fin.val heq
          simp only [ElimTree.rootIdx_val, ElimTree.numSteps_eliMul, add_tsub_cancel_right] at this
          have hu'_lt := u'.2; dsimp only [u] at this; omega
        apply h u
        rw [ElimTree.depDigraph_adj_iff]
        refine ⟨hu_ne, Fin.ext ?_⟩
        rw [ElimTree.parentIdx_eliMul_right_val k hik hkj left right u (by dsimp only [u]; omega)
          (by dsimp only [u]; have := u'.2; omega)]
        have hu_sub : u.1 - left.numSteps < right.numSteps := by
          dsimp only [u]; have := u'.2; omega
        have hu'_eq : (⟨u.1 - left.numSteps, hu_sub⟩ : Fin right.numSteps) = u' := by
          ext; dsimp only [u]; omega
        simp only [hu'_eq, hu'.1, ↓reduceIte]
        have := congrArg Fin.val hu'.2
        dsimp only at this
        omega
      · rintro (⟨h1', _⟩ | ⟨_, h⟩)
        · exact absurd h1' h1
        · intro u huv
          rw [ElimTree.depDigraph_adj_iff] at huv
          have hu_lt : u.1 < left.numSteps + right.numSteps := by
            have := u.2; simp only [ElimTree.numSteps_eliMul] at this
            have hne : u.1 ≠ left.numSteps + right.numSteps :=
              fun heq ↦ huv.1 (Fin.ext (by simp [heq]))
            omega
          have hval := congrArg Fin.val huv.2
          by_cases hu1 : u.1 < left.numSteps
          · rw [ElimTree.parentIdx_eliMul_left_val k hik hkj left right u hu1] at hval
            split_ifs at hval
            · omega
            · have := (left.parentIdx ⟨u.1, hu1⟩).2; omega
          · rw [ElimTree.parentIdx_eliMul_right_val k hik hkj left right u hu1 hu_lt] at hval
            split_ifs at hval with hu'_root
            · omega
            · apply h ⟨u.1 - left.numSteps, by omega⟩
              rw [right.depDigraph_adj_iff]
              exact ⟨hu'_root, Fin.ext (by dsimp only; omega)⟩
    · constructor
      · intro hs; exfalso
        have hv_root : v = (ElimTree.eliMul k hik hkj left right).rootIdx := by
          ext; have := v.2; simp only [ElimTree.numSteps_eliMul] at this
          simp only [ElimTree.rootIdx_val, ElimTree.numSteps_eliMul, add_tsub_cancel_right]; omega
        subst hv_root
        let r' : Fin (ElimTree.eliMul k hik hkj left right).numSteps :=
          ⟨left.rootIdx.1, by simp only [ElimTree.numSteps_eliMul]; have := left.rootIdx.2; omega⟩
        have hr'_ne : r' ≠ (ElimTree.eliMul k hik hkj left right).rootIdx := by
          intro heq; have := congrArg Fin.val heq
          simp only [ElimTree.rootIdx_val, ElimTree.numSteps_eliMul, add_tsub_cancel_right] at this
          have hr := left.rootIdx.2; dsimp only [r'] at this; omega
        have hadj : (ElimTree.eliMul k hik hkj left right).depDigraph.Adj r'
            (ElimTree.eliMul k hik hkj left right).rootIdx := by
          rw [ElimTree.depDigraph_adj_iff]
          refine ⟨hr'_ne, Fin.ext ?_⟩
          rw [ElimTree.parentIdx_eliMul_left_val k hik hkj left right r' left.rootIdx.2]
          have heq_r : (⟨r'.1, left.rootIdx.2⟩ : Fin left.numSteps) = left.rootIdx := Fin.ext rfl
          simp [heq_r]
        exact isInTreeLeaf_not_root_of_child _ _ r' hadj hs
      · rintro (⟨h1', _⟩ | ⟨h2', _⟩)
        · exact absurd h1' h1
        · exact absurd h2'.2 h2

/-- The number of in-tree leaves (sources) of `T.depDigraph` equals `T.numAccumulations`. -/
theorem ElimTree.card_inTreeLeaf_depDigraph {i j : ℕ} (T : ElimTree i j) :
    ∀ [DecidablePred T.depDigraph.IsInTreeLeaf],
      (Finset.univ.filter T.depDigraph.IsInTreeLeaf).card = T.numAccumulations := by
  classical
  induction T with
  | accTan i =>
    intro _
    have hf : Finset.univ.filter (ElimTree.accTan i).depDigraph.IsInTreeLeaf = Finset.univ := by
      ext v
      exact ⟨fun _ ↦ Finset.mem_univ v,
        fun _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ v, isInTreeLeaf_accTan i v⟩⟩
    rw [hf, Finset.card_fin]; rfl
  | accAdj i =>
    intro _
    have hf : Finset.univ.filter (ElimTree.accAdj i).depDigraph.IsInTreeLeaf = Finset.univ := by
      ext v
      exact ⟨fun _ ↦ Finset.mem_univ v,
        fun _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ v, isInTreeLeaf_accAdj i v⟩⟩
    rw [hf, Finset.card_fin]; rfl
  | eliTan k hik hkj right ih =>
    intro _
    rw [ElimTree.numAccumulations_eliTan, ← ih]
    refine Finset.card_bij
      (fun v hv ↦ ⟨v.1, (isInTreeLeaf_eliTan_iff k hik hkj right v).mp
        (Finset.mem_filter.mp hv).2 |>.1⟩)
      (fun v hv ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (isInTreeLeaf_eliTan_iff k hik hkj right v).mp (Finset.mem_filter.mp hv).2 |>.2⟩)
      (fun _ _ _ _ h ↦ Fin.ext (Fin.mk.inj h))
      fun u hu ↦ ?_
    refine ⟨⟨u.1, Nat.lt_succ_of_lt u.2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,
      Fin.ext rfl⟩
    exact (isInTreeLeaf_eliTan_iff k hik hkj right _).mpr ⟨u.2, (Finset.mem_filter.mp hu).2⟩
  | eliAdj k hik hkj left ih =>
    intro _
    rw [ElimTree.numAccumulations_eliAdj, ← ih]
    refine Finset.card_bij
      (fun v hv ↦ ⟨v.1, (isInTreeLeaf_eliAdj_iff k hik hkj left v).mp
        (Finset.mem_filter.mp hv).2 |>.1⟩)
      (fun v hv ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (isInTreeLeaf_eliAdj_iff k hik hkj left v).mp (Finset.mem_filter.mp hv).2 |>.2⟩)
      (fun _ _ _ _ h ↦ Fin.ext (Fin.mk.inj h))
      fun u hu ↦ ?_
    refine ⟨⟨u.1, Nat.lt_succ_of_lt u.2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,
      Fin.ext rfl⟩
    exact (isInTreeLeaf_eliAdj_iff k hik hkj left _).mpr ⟨u.2, (Finset.mem_filter.mp hu).2⟩
  | eliMul k hik hkj left right ihL ihR =>
    intro _
    rw [ElimTree.numAccumulations_eliMul, ← ihL, ← ihR]
    let S := Finset.univ.filter (ElimTree.eliMul k hik hkj left right).depDigraph.IsInTreeLeaf
    let S1 := S.filter (fun v ↦ v.1 < left.numSteps)
    let S2 := S.filter (fun v ↦ ¬ v.1 < left.numSteps)
    have hpart : S.card = S1.card + S2.card :=
      (Finset.card_filter_add_card_filter_not (s := S) (p := fun v ↦ v.1 < left.numSteps)).symm
    rw [show (Finset.univ.filter
        (ElimTree.eliMul k hik hkj left right).depDigraph.IsInTreeLeaf).card
      = S.card from rfl, hpart]
    congr 1
    · refine Finset.card_bij
        (fun v hv ↦ ⟨v.1, (Finset.mem_filter.mp hv).2⟩)
        (fun v hv ↦ ?_)
        (fun _ _ _ _ h ↦ Fin.ext (Fin.mk.inj h))
        fun u hu ↦ ?_
      · have hleaf := (isInTreeLeaf_eliMul_iff k hik hkj left right v).mp
          (Finset.mem_filter.mp (Finset.mem_filter.mp hv).1).2
        rcases hleaf with ⟨_, hu⟩ | ⟨h2, _⟩
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu⟩
        · exfalso; have := (Finset.mem_filter.mp hv).2; omega
      · refine ⟨⟨u.1, by simp; have := u.2; omega⟩, ?_, Fin.ext rfl⟩
        refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, u.2⟩
        exact (isInTreeLeaf_eliMul_iff k hik hkj left right _).mpr
          (Or.inl ⟨u.2, (Finset.mem_filter.mp hu).2⟩)
    · refine Finset.card_bij
        (fun v hv ↦ ⟨v.1 - left.numSteps, ?_⟩)
        (fun v hv ↦ ?_)
        (fun v₁ hv₁ v₂ hv₂ h ↦ ?_)
        fun u hu ↦ ?_
      · have hleaf := (isInTreeLeaf_eliMul_iff k hik hkj left right v).mp
          (Finset.mem_filter.mp (Finset.mem_filter.mp hv).1).2
        rcases hleaf with ⟨h1, _⟩ | ⟨h2, _⟩
        · exfalso; exact (Finset.mem_filter.mp hv).2 h1
        · omega
      · have hleaf := (isInTreeLeaf_eliMul_iff k hik hkj left right v).mp
          (Finset.mem_filter.mp (Finset.mem_filter.mp hv).1).2
        rcases hleaf with ⟨h1, _⟩ | ⟨_, hu⟩
        · exfalso; exact (Finset.mem_filter.mp hv).2 h1
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu⟩
      · have h1 := (Finset.mem_filter.mp hv₁).2
        have h2 := (Finset.mem_filter.mp hv₂).2
        have := Fin.mk.inj h
        exact Fin.ext (by omega)
      · refine ⟨⟨left.numSteps + u.1, by simp only [ElimTree.numSteps_eliMul]; have := u.2; omega⟩,
          ?_, Fin.ext (by simp)⟩
        refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, by simp⟩
        refine (isInTreeLeaf_eliMul_iff k hik hkj left right _).mpr ?_
        refine Or.inr ⟨⟨by simp, by simp [u.2]⟩, ?_⟩
        convert (Finset.mem_filter.mp hu).2 using 2
        simp

theorem ElimTree.leafCount_reverse_depDigraph {i j : ℕ} (T : ElimTree i j) :
    T.depDigraph.reverse.leafCount = T.numAccumulations := by
  classical
  rw [Digraph.leafCount_reverse_eq_card_leaves, T.card_inTreeLeaf_depDigraph]

/-! ### 3. Post-Order Step FMA Durations -/

/-- FMA processing duration of each task vertex `u : Fin T.numSteps` in post-order. -/
def ElimTree.stepCost (n m E : ℕ → ℕ) : {i j : ℕ} → (T : ElimTree i j) → Fin T.numSteps → ℕ
  | _, _, .accTan i => fun _ ↦ E i * n i
  | _, _, .accAdj i => fun _ ↦ E i * m i
  | i, j, .eliTan k _ _ right => fun u ↦
      if h : u.1 < right.numSteps then right.stepCost n m E ⟨u.1, h⟩
      else n i * subchainEdges E (k + 1) j
  | i, j, .eliAdj k _ _ left => fun u ↦
      if h : u.1 < left.numSteps then left.stepCost n m E ⟨u.1, h⟩
      else m j * subchainEdges E i k
  | i, j, .eliMul k _ _ left right => fun u ↦
      if h1 : u.1 < left.numSteps then left.stepCost n m E ⟨u.1, h1⟩
      else if h2 : u.1 < left.numSteps + right.numSteps then
        right.stepCost n m E ⟨u.1 - left.numSteps, by omega⟩
      else m j * m k * n i

@[simp]
theorem ElimTree.stepCost_accTan (n m E : ℕ → ℕ) (i : ℕ)
    (u : Fin (ElimTree.accTan i).numSteps) :
    (ElimTree.accTan i).stepCost n m E u = E i * n i := by rfl

@[simp]
theorem ElimTree.stepCost_accAdj (n m E : ℕ → ℕ) (i : ℕ)
    (u : Fin (ElimTree.accAdj i).numSteps) :
    (ElimTree.accAdj i).stepCost n m E u = E i * m i := by rfl

theorem ElimTree.stepCost_eliTan_lt (n m E : ℕ → ℕ) {i j : ℕ} (k : ℕ) (hik : i ≤ k)
    (hkj : k < j) (right : ElimTree i k) {u : Fin (ElimTree.eliTan k hik hkj right).numSteps}
    (hu : u.1 < right.numSteps) :
    (ElimTree.eliTan k hik hkj right).stepCost n m E u = right.stepCost n m E ⟨u.1, hu⟩ := by
  dsimp only [stepCost]
  rw [dite_eq_left_of_eq_true (eq_true hu)]

theorem ElimTree.stepCost_eliAdj_lt (n m E : ℕ → ℕ) {i j : ℕ} (k : ℕ) (hik : i ≤ k)
    (hkj : k < j) (left : ElimTree (k + 1) j) {u : Fin (ElimTree.eliAdj k hik hkj left).numSteps}
    (hu : u.1 < left.numSteps) :
    (ElimTree.eliAdj k hik hkj left).stepCost n m E u = left.stepCost n m E ⟨u.1, hu⟩ := by
  dsimp only [stepCost]
  rw [dite_eq_left_of_eq_true (eq_true hu)]

theorem ElimTree.stepCost_eliMul_left (n m E : ℕ → ℕ) {i j : ℕ} (k : ℕ) (hik : i ≤ k)
    (hkj : k < j) (left : ElimTree (k + 1) j) (right : ElimTree i k)
    {u : Fin (ElimTree.eliMul k hik hkj left right).numSteps} (hu : u.1 < left.numSteps) :
    (ElimTree.eliMul k hik hkj left right).stepCost n m E u =
      left.stepCost n m E ⟨u.1, hu⟩ := by
  dsimp only [stepCost]
  rw [dite_eq_left_of_eq_true (eq_true hu)]

theorem ElimTree.stepCost_eliMul_right (n m E : ℕ → ℕ) {i j : ℕ} (k : ℕ) (hik : i ≤ k)
    (hkj : k < j) (left : ElimTree (k + 1) j) (right : ElimTree i k)
    {u : Fin (ElimTree.eliMul k hik hkj left right).numSteps}
    (hu1 : ¬ u.1 < left.numSteps) (hu2 : u.1 < left.numSteps + right.numSteps) :
    (ElimTree.eliMul k hik hkj left right).stepCost n m E u =
      right.stepCost n m E ⟨u.1 - left.numSteps, by omega⟩ := by
  dsimp only [stepCost]
  rw [dite_eq_right_of_eq_false (eq_false hu1), dite_eq_left_of_eq_true (eq_true hu2)]

theorem ElimTree.stepCost_rootIdx (n m E : ℕ → ℕ) {i j : ℕ} (T : ElimTree i j) :
    T.stepCost n m E T.rootIdx = T.rootStepCost n m E := by
  cases T with
  | accTan _ => simp
  | accAdj _ => simp
  | eliTan _ _ _ right =>
    dsimp only [stepCost]
    rw [dite_eq_right_of_eq_false (eq_false (by simp))]
    simp
  | eliAdj _ _ _ left =>
    dsimp only [stepCost]
    rw [dite_eq_right_of_eq_false (eq_false (by simp))]
    simp
  | eliMul _ _ _ left right =>
    dsimp only [stepCost]
    rw [dite_eq_right_of_eq_false (eq_false (by simp)),
      dite_eq_right_of_eq_false (eq_false (by simp))]
    simp

private lemma sum_fin_succ {n m : ℕ} (h : m = n + 1) (f : Fin m → ℕ) :
    (∑ u : Fin m, f u) = (∑ u : Fin n, f ⟨u.1, by omega⟩) + f ⟨n, by omega⟩ := by
  subst h
  rw [Fin.sum_univ_castSucc]
  rfl

private lemma sum_fin_add_succ {a b m : ℕ} (h : m = a + b + 1) (f : Fin m → ℕ) :
    (∑ u : Fin m, f u) =
      (∑ u : Fin a, f ⟨u.1, by omega⟩) +
      (∑ v : Fin b, f ⟨a + v.1, by omega⟩) +
      f ⟨a + b, by omega⟩ := by
  subst h
  rw [Fin.sum_univ_castSucc, Fin.sum_univ_add]
  rfl

theorem ElimTree.sum_stepCost (n m E : ℕ → ℕ) {i j : ℕ} (T : ElimTree i j) :
    ∑ u : Fin T.numSteps, T.stepCost n m E u = T.seqCost n m E := by
  induction T with
  | accTan i =>
    rw [sum_fin_succ (ElimTree.numSteps_accTan i)]
    simp [stepCost]
  | accAdj i =>
    rw [sum_fin_succ (ElimTree.numSteps_accAdj i)]
    simp [stepCost]
  | eliTan k hik hkj right ih =>
    rw [sum_fin_succ (ElimTree.numSteps_eliTan k hik hkj right)]
    have hL : (∑ u : Fin right.numSteps,
        (ElimTree.eliTan k hik hkj right).stepCost n m E
          ⟨u.1, by simp⟩) = right.seqCost n m E := by
      rw [← ih]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      exact stepCost_eliTan_lt n m E k hik hkj right u.2
    have hR : (ElimTree.eliTan k hik hkj right).stepCost n m E
        ⟨right.numSteps, by simp⟩ = (ElimTree.eliTan k hik hkj right).rootStepCost n m E := by
      dsimp only [stepCost]
      rw [dite_eq_right_of_eq_false (eq_false (by simp)), ElimTree.rootStepCost_eliTan]
    rw [hL, hR, seqCost_eliTan, ElimTree.rootStepCost_eliTan]
  | eliAdj k hik hkj left ih =>
    rw [sum_fin_succ (ElimTree.numSteps_eliAdj k hik hkj left)]
    have hL : (∑ u : Fin left.numSteps,
        (ElimTree.eliAdj k hik hkj left).stepCost n m E
          ⟨u.1, by simp⟩) = left.seqCost n m E := by
      rw [← ih]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      exact stepCost_eliAdj_lt n m E k hik hkj left u.2
    have hR : (ElimTree.eliAdj k hik hkj left).stepCost n m E
        ⟨left.numSteps, by simp⟩ = (ElimTree.eliAdj k hik hkj left).rootStepCost n m E := by
      dsimp only [stepCost]
      rw [dite_eq_right_of_eq_false (eq_false (by simp)), ElimTree.rootStepCost_eliAdj]
    rw [hL, hR, seqCost_eliAdj, ElimTree.rootStepCost_eliAdj]
  | eliMul k hik hkj left right ihL ihR =>
    rw [sum_fin_add_succ (ElimTree.numSteps_eliMul k hik hkj left right)]
    have hL : (∑ u : Fin left.numSteps,
        (ElimTree.eliMul k hik hkj left right).stepCost n m E
          ⟨u.1, by simp only [ElimTree.numSteps_eliMul]; have := u.2; omega⟩) =
        left.seqCost n m E := by
      rw [← ihL]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      exact stepCost_eliMul_left n m E k hik hkj left right u.2
    have hR : (∑ v : Fin right.numSteps,
        (ElimTree.eliMul k hik hkj left right).stepCost n m E
          ⟨left.numSteps + v.1, by simp only [ElimTree.numSteps_eliMul]; have := v.2; omega⟩) =
        right.seqCost n m E := by
      rw [← ihR]
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      have hnot : ¬ left.numSteps + v.1 < left.numSteps := by omega
      have hlt : left.numSteps + v.1 < left.numSteps + right.numSteps := Nat.add_lt_add_left v.2 _
      rw [stepCost_eliMul_right n m E k hik hkj left right hnot hlt]
      congr 1; ext; simp
    have hroot : (ElimTree.eliMul k hik hkj left right).stepCost n m E
        ⟨left.numSteps + right.numSteps, by simp⟩ =
        (ElimTree.eliMul k hik hkj left right).rootStepCost n m E := by
      dsimp only [stepCost]
      rw [dite_eq_right_of_eq_false (eq_false (by simp)),
        dite_eq_right_of_eq_false (eq_false (by simp)), ElimTree.rootStepCost_eliMul]
    rw [hL, hR, hroot, seqCost_eliMul, ElimTree.rootStepCost_eliMul]

theorem ElimTree.stepCost_pos {n m E : ℕ → ℕ} {i j : ℕ} (T : ElimTree i j)
    (hpos : ∀ ν ∈ Finset.Icc i j, 0 < n ν ∧ 0 < m ν ∧ 0 < E ν)
    (u : Fin T.numSteps) : 0 < T.stepCost n m E u := by
  induction T with
  | accTan i =>
    have hi := hpos i (Finset.mem_Icc.mpr ⟨le_refl i, le_refl i⟩)
    exact Nat.mul_pos hi.2.2 hi.1
  | accAdj i =>
    have hi := hpos i (Finset.mem_Icc.mpr ⟨le_refl i, le_refl i⟩)
    exact Nat.mul_pos hi.2.2 hi.2.1
  | eliTan k hik hkj right ih =>
    unfold stepCost
    split_ifs with h
    · refine ih (fun ν hν ↦ hpos ν ?_) ⟨u.1, h⟩
      rw [Finset.mem_Icc] at hν ⊢; omega
    · have := (ElimTree.eliTan k hik hkj right).rootStepCost_pos hpos
      simpa using this
  | eliAdj k hik hkj left ih =>
    unfold stepCost
    split_ifs with h
    · refine ih (fun ν hν ↦ hpos ν ?_) ⟨u.1, h⟩
      rw [Finset.mem_Icc] at hν ⊢; omega
    · have := (ElimTree.eliAdj k hik hkj left).rootStepCost_pos hpos
      simpa using this
  | eliMul k hik hkj left right ihL ihR =>
    unfold stepCost
    split_ifs with h1 h2
    · refine ihL (fun ν hν ↦ hpos ν ?_) ⟨u.1, h1⟩
      rw [Finset.mem_Icc] at hν ⊢; omega
    · refine ihR (fun ν hν ↦ hpos ν ?_) ⟨u.1 - left.numSteps, by omega⟩
      rw [Finset.mem_Icc] at hν ⊢; omega
    · have := (ElimTree.eliMul k hik hkj left right).rootStepCost_pos hpos
      simpa using this

end Papers.arxiv_2505_06056
