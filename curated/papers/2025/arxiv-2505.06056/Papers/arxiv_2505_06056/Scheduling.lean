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
public import Papers.arxiv_2505_06056.DepDigraph
public import Papers.arxiv_2505_06056.ScheduledTree

import Mathlib.Tactic.Linarith

/-!
# Precedence-Schedule Bridge and Scheduled Tree Realizability

Bridges elimination-tree dependency digraphs (`DepDigraph`) and machine-pool scheduled trees
(`ScheduledTree`) with the shared `Scheduling` / `Digraph` abstractions of
`PaperLib.Optimization.Combinatorial.PrecedenceSchedule` for Simon Märtens and Uwe Naumann,
*"Scheduled Jacobian Chaining"* (`arXiv:2505.06056v1`), inside
`namespace Papers.arxiv_2505_06056`:

1. **Precedence-Schedule Bridge (`IsValidTreeSchedule` & `treeScheduleMakespan`)**: connects
   `ElimTree` task graphs with `Scheduling.RespectsPrecedence`, `Scheduling.IsParallelSchedule`,
   `Scheduling.MeetsParallelMakespan`, and `Scheduling.machineAvailability`.
2. **Work-Makespan and Critical-Path Lower Bounds**: proves
   `IsValidTreeSchedule.seqCost_add_root_le_mul_makespan`,
   `IsValidTreeSchedule.one_div_mul_seqCost_lt_makespan`, and
   `IsValidTreeSchedule.parallelCost_le_makespan`.
3. **Schedule Realizability and Rounding**: proves `ScheduledElimTree.exists_isValidTreeSchedule`
   and `exists_isValidTreeSchedule_of_real`.

## Main declarations

* `Papers.arxiv_2505_06056.IsValidTreeSchedule`,
  `Papers.arxiv_2505_06056.treeScheduleMakespan`,
  `Papers.arxiv_2505_06056.treeScheduleMakespan_eq_sup_machineAvailability`
* `Papers.arxiv_2505_06056.IsValidTreeSchedule.seqCost_add_root_le_mul_makespan`,
  `Papers.arxiv_2505_06056.IsValidTreeSchedule.one_div_mul_seqCost_lt_makespan`,
  `Papers.arxiv_2505_06056.IsValidTreeSchedule.parallelCost_le_makespan`
* `Papers.arxiv_2505_06056.ScheduledElimTree.exists_isValidTreeSchedule`,
  `Papers.arxiv_2505_06056.exists_isValidTreeSchedule_of_real`

## Source correspondence

* `\label{ssec:scheduling_problem}` (`content/02_scheduled_jacobian_chaining.tex:22-56`):
  `IsValidTreeSchedule`, `treeScheduleMakespan`,
  `treeScheduleMakespan_eq_sup_machineAvailability`.
* Section 2.2–2.4 & Appendix A.1 Observation 2:
  `IsValidTreeSchedule.seqCost_add_root_le_mul_makespan`,
  `IsValidTreeSchedule.one_div_mul_seqCost_lt_makespan`,
  `IsValidTreeSchedule.parallelCost_le_makespan`,
  `ScheduledElimTree.exists_isValidTreeSchedule`, `exists_isValidTreeSchedule_of_real`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2505_06056

open scoped BigOperators

/-! ### 1. Real Precedence-Schedule Bridge (`IsValidTreeSchedule` & `treeScheduleMakespan`) -/

private lemma parentIdx_eliTan_val {i k j : ℕ} (hik : i ≤ k) (hkj : k < j)
    (right : ElimTree i k) (u : Fin (ElimTree.eliTan k hik hkj right).numSteps) :
    ((ElimTree.eliTan k hik hkj right).parentIdx u).1 =
      if h : u.1 < right.numSteps then
        if ⟨u.1, h⟩ = right.rootIdx then right.numSteps else (right.parentIdx ⟨u.1, h⟩).1
      else right.numSteps := by
  change (if h : u.1 < right.numSteps then
    let u' : Fin right.numSteps := ⟨u.1, h⟩
    if u' = right.rootIdx then (ElimTree.eliTan k hik hkj right).rootIdx
    else ⟨(right.parentIdx u').1, Nat.lt_succ_of_lt (right.parentIdx u').2⟩
    else (ElimTree.eliTan k hik hkj right).rootIdx).1 = _
  by_cases h : u.1 < right.numSteps
  · simp only [h, ↓reduceDIte]
    by_cases hr : (⟨u.1, h⟩ : Fin right.numSteps) = right.rootIdx <;> simp [hr]
  · simp [h]

private lemma parentIdx_eliAdj_val {i k j : ℕ} (hik : i ≤ k) (hkj : k < j)
    (left : ElimTree (k + 1) j) (u : Fin (ElimTree.eliAdj k hik hkj left).numSteps) :
    ((ElimTree.eliAdj k hik hkj left).parentIdx u).1 =
      if h : u.1 < left.numSteps then
        if ⟨u.1, h⟩ = left.rootIdx then left.numSteps else (left.parentIdx ⟨u.1, h⟩).1
      else left.numSteps := by
  change (if h : u.1 < left.numSteps then
    let u' : Fin left.numSteps := ⟨u.1, h⟩
    if u' = left.rootIdx then (ElimTree.eliAdj k hik hkj left).rootIdx
    else ⟨(left.parentIdx u').1, Nat.lt_succ_of_lt (left.parentIdx u').2⟩
    else (ElimTree.eliAdj k hik hkj left).rootIdx).1 = _
  by_cases h : u.1 < left.numSteps
  · simp only [h, ↓reduceDIte]
    by_cases hr : (⟨u.1, h⟩ : Fin left.numSteps) = left.rootIdx <;> simp [hr]
  · simp [h]

private lemma parentIdx_eliMul_val {i k j : ℕ} (hik : i ≤ k) (hkj : k < j)
    (left : ElimTree (k + 1) j) (right : ElimTree i k)
    (u : Fin (ElimTree.eliMul k hik hkj left right).numSteps) :
    ((ElimTree.eliMul k hik hkj left right).parentIdx u).1 =
      if h1 : u.1 < left.numSteps then
        if ⟨u.1, h1⟩ = left.rootIdx then left.numSteps + right.numSteps
        else (left.parentIdx ⟨u.1, h1⟩).1
      else if h2 : u.1 < left.numSteps + right.numSteps then
        if ⟨u.1 - left.numSteps, by omega⟩ = right.rootIdx then left.numSteps + right.numSteps
        else left.numSteps + (right.parentIdx ⟨u.1 - left.numSteps, by omega⟩).1
      else left.numSteps + right.numSteps := by
  change (if h1 : u.1 < left.numSteps then
    let u' : Fin left.numSteps := ⟨u.1, h1⟩
    if u' = left.rootIdx then (ElimTree.eliMul k hik hkj left right).rootIdx
    else ⟨(left.parentIdx u').1,
      Nat.lt_succ_of_lt (Nat.lt_add_right right.numSteps (left.parentIdx u').2)⟩
    else if h2 : u.1 < left.numSteps + right.numSteps then
      let u' : Fin right.numSteps := ⟨u.1 - left.numSteps, by omega⟩
      if u' = right.rootIdx then (ElimTree.eliMul k hik hkj left right).rootIdx
      else ⟨left.numSteps + (right.parentIdx u').1,
        Nat.lt_succ_of_lt (Nat.add_lt_add_left (right.parentIdx u').2 left.numSteps)⟩
    else (ElimTree.eliMul k hik hkj left right).rootIdx).1 = _
  by_cases h1 : u.1 < left.numSteps
  · simp only [h1, ↓reduceDIte]
    by_cases hl : (⟨u.1, h1⟩ : Fin left.numSteps) = left.rootIdx <;> simp [hl]
  · simp only [h1, ↓reduceDIte]
    by_cases h2 : u.1 < left.numSteps + right.numSteps
    · simp only [h2, ↓reduceDIte]
      by_cases hr : (⟨u.1 - left.numSteps, by omega⟩ : Fin right.numSteps) = right.rootIdx <;>
        simp [hr]
    · simp [h2]

/-- A non-preemptive `m`-machine schedule `(S, mach)` for `T : ElimTree i j` combining
`Scheduling.RespectsPrecedence` on `T.depDigraph` and `Scheduling.IsParallelSchedule`. -/
def IsValidTreeSchedule {i j m : ℕ} (T : ElimTree i j) (n m_dim E : ℕ → ℕ)
    (S : Fin T.numSteps → ℕ) (mach : Fin T.numSteps → Fin m) : Prop :=
  Scheduling.RespectsPrecedence T.depDigraph (fun u ↦ (T.stepCost n m_dim E u : ℝ))
      (fun u ↦ (S u : ℝ)) ∧
    Scheduling.IsParallelSchedule (fun u ↦ (T.stepCost n m_dim E u : ℝ))
      (fun u ↦ (S u : ℝ)) mach

/-- Definitional unfolding of `IsValidTreeSchedule`. -/
theorem isValidTreeSchedule_def {i j m : ℕ} (T : ElimTree i j) (n m_dim E : ℕ → ℕ)
    (S : Fin T.numSteps → ℕ) (mach : Fin T.numSteps → Fin m) :
    IsValidTreeSchedule T n m_dim E S mach =
      (Scheduling.RespectsPrecedence T.depDigraph (fun u ↦ (T.stepCost n m_dim E u : ℝ))
          (fun u ↦ (S u : ℝ)) ∧
        Scheduling.IsParallelSchedule (fun u ↦ (T.stepCost n m_dim E u : ℝ))
          (fun u ↦ (S u : ℝ)) mach) := by
  rfl

/-- Characterization of `IsValidTreeSchedule`. -/
@[simp, grind =]
theorem isValidTreeSchedule_iff {i j m : ℕ} {T : ElimTree i j} {n m_dim E : ℕ → ℕ}
    {S : Fin T.numSteps → ℕ} {mach : Fin T.numSteps → Fin m} :
    IsValidTreeSchedule T n m_dim E S mach ↔
      Scheduling.RespectsPrecedence T.depDigraph (fun u ↦ (T.stepCost n m_dim E u : ℝ))
          (fun u ↦ (S u : ℝ)) ∧
        Scheduling.IsParallelSchedule (fun u ↦ (T.stepCost n m_dim E u : ℝ))
          (fun u ↦ (S u : ℝ)) mach := by
  exact Iff.rfl

/-- Any valid tree schedule satisfies `Scheduling.RespectsPrecedence` on `T.depDigraph`. -/
theorem IsValidTreeSchedule.respectsPrecedence {i j m : ℕ} {T : ElimTree i j}
    {n m_dim E : ℕ → ℕ} {S : Fin T.numSteps → ℕ} {mach : Fin T.numSteps → Fin m}
    (h : IsValidTreeSchedule T n m_dim E S mach) :
    Scheduling.RespectsPrecedence T.depDigraph (fun u ↦ (T.stepCost n m_dim E u : ℝ))
      (fun u ↦ (S u : ℝ)) :=
  h.1

/-- Any valid tree schedule is a `Scheduling.IsParallelSchedule`. -/
theorem IsValidTreeSchedule.isParallelSchedule {i j m : ℕ} {T : ElimTree i j}
    {n m_dim E : ℕ → ℕ} {S : Fin T.numSteps → ℕ} {mach : Fin T.numSteps → Fin m}
    (h : IsValidTreeSchedule T n m_dim E S mach) :
    Scheduling.IsParallelSchedule (fun u ↦ (T.stepCost n m_dim E u : ℝ))
      (fun u ↦ (S u : ℝ)) mach :=
  h.2

/-- Natural-number precedence inequality `S u + T.stepCost n m_dim E u ≤ S v`. -/
theorem IsValidTreeSchedule.precedence_lt {i j m : ℕ} {T : ElimTree i j}
    {n m_dim E : ℕ → ℕ} {S : Fin T.numSteps → ℕ} {mach : Fin T.numSteps → Fin m}
    (h : IsValidTreeSchedule T n m_dim E S mach) {u v : Fin T.numSteps}
    (huv : T.depDigraph.Adj u v) :
    S u + T.stepCost n m_dim E u ≤ S v := by
  have hreal := h.respectsPrecedence huv
  dsimp only at hreal
  exact_mod_cast hreal

/-- Makespan $C_{\max} = \max_u (S_u + p_u)$ of a start-time assignment `S` for `T`. -/
def treeScheduleMakespan {i j : ℕ} (T : ElimTree i j) (n m_dim E : ℕ → ℕ)
    (S : Fin T.numSteps → ℕ) : ℕ :=
  Finset.univ.sup (fun u ↦ S u + T.stepCost n m_dim E u)

/-- Definitional unfolding of `treeScheduleMakespan`. -/
theorem treeScheduleMakespan_def {i j : ℕ} (T : ElimTree i j) (n m_dim E : ℕ → ℕ)
    (S : Fin T.numSteps → ℕ) :
    treeScheduleMakespan T n m_dim E S =
      Finset.univ.sup (fun u ↦ S u + T.stepCost n m_dim E u) := by
  rfl

/-- Every task completes no later than `treeScheduleMakespan`. -/
theorem le_treeScheduleMakespan {i j : ℕ} (T : ElimTree i j) (n m_dim E : ℕ → ℕ)
    (S : Fin T.numSteps → ℕ) (u : Fin T.numSteps) :
    S u + T.stepCost n m_dim E u ≤ treeScheduleMakespan T n m_dim E S := by
  rw [treeScheduleMakespan_def]
  exact Finset.le_sup (f := fun u ↦ S u + T.stepCost n m_dim E u) (Finset.mem_univ u)

/-- Under strictly positive parameters on `[i, j]`, `treeScheduleMakespan` is positive. -/
theorem treeScheduleMakespan_pos {i j : ℕ} (T : ElimTree i j) {n m_dim E : ℕ → ℕ}
    (hpos : ∀ ν ∈ Finset.Icc i j, 0 < n ν ∧ 0 < m_dim ν ∧ 0 < E ν)
    (S : Fin T.numSteps → ℕ) :
    0 < treeScheduleMakespan T n m_dim E S := by
  have hroot : 0 < T.stepCost n m_dim E T.rootIdx := T.stepCost_pos hpos T.rootIdx
  have hle := le_treeScheduleMakespan T n m_dim E S T.rootIdx
  omega

/-- Every valid tree schedule satisfies `Scheduling.MeetsParallelMakespan`. -/
theorem IsValidTreeSchedule.meetsParallelMakespan {i j m : ℕ} {T : ElimTree i j}
    {n m_dim E : ℕ → ℕ} {S : Fin T.numSteps → ℕ} {mach : Fin T.numSteps → Fin m}
    (h : IsValidTreeSchedule T n m_dim E S mach) :
    Scheduling.MeetsParallelMakespan (fun u ↦ (T.stepCost n m_dim E u : ℝ))
      (fun u ↦ (S u : ℝ)) (treeScheduleMakespan T n m_dim E S : ℝ) := by
  have h0 : (0 : ℝ) ≤ (S T.rootIdx : ℝ) + (T.stepCost n m_dim E T.rootIdx : ℝ) :=
    add_nonneg (h.isParallelSchedule.1 T.rootIdx) (Nat.cast_nonneg _)
  have hroot : (S T.rootIdx : ℝ) + (T.stepCost n m_dim E T.rootIdx : ℝ) ≤
      (treeScheduleMakespan T n m_dim E S : ℝ) := by
    exact_mod_cast le_treeScheduleMakespan T n m_dim E S T.rootIdx
  refine ⟨h0.trans hroot, fun u ↦ ?_⟩
  dsimp only
  exact_mod_cast le_treeScheduleMakespan T n m_dim E S u

/-- The maximum of `Scheduling.machineAvailability` over all machines equals
`treeScheduleMakespan`. -/
theorem treeScheduleMakespan_eq_sup_machineAvailability {i j m : ℕ} (T : ElimTree i j)
    (n m_dim E : ℕ → ℕ) (S : Fin T.numSteps → ℕ) (mach : Fin T.numSteps → Fin m) :
    (Finset.univ : Finset (Fin m)).sup' ⟨mach T.rootIdx, Finset.mem_univ _⟩
        (Scheduling.machineAvailability (fun u ↦ (T.stepCost n m_dim E u : ℝ))
          (fun u ↦ (S u : ℝ)) mach) =
      (treeScheduleMakespan T n m_dim E S : ℝ) := by
  let _ : Nonempty (Fin T.numSteps) := ⟨T.rootIdx⟩
  rw [Scheduling.sup_machineAvailability_eq_makespan mach
    (fun j ↦ add_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))]
  refine le_antisymm ?_ ?_
  · exact Finset.sup'_le Finset.univ_nonempty _ fun u _ ↦
      by exact_mod_cast le_treeScheduleMakespan T n m_dim E S u
  · have hne : (Finset.univ : Finset (Fin T.numSteps)).Nonempty :=
      ⟨T.rootIdx, Finset.mem_univ _⟩
    let f : Fin T.numSteps → ℕ := fun u ↦ S u + T.stepCost n m_dim E u
    obtain ⟨u, hu, hmax⟩ := Finset.exists_mem_eq_sup' hne f
    have hsup_eq : treeScheduleMakespan T n m_dim E S = Finset.univ.sup' hne f := by
      rw [treeScheduleMakespan_def]
      exact le_antisymm
        (Finset.sup_le fun x hx ↦ Finset.le_sup' f hx)
        (Finset.sup'_le hne _ fun x _ ↦ Finset.le_sup (f := f) (Finset.mem_univ x))
    rw [hsup_eq, hmax]
    have hle := Finset.le_sup'
      (fun x : Fin T.numSteps ↦ (S x : ℝ) + (T.stepCost n m_dim E x : ℝ)) hu
    dsimp only [f] at *; rw [Nat.cast_add]; exact hle

/-- Weakening machine count `m₁ ≤ m₂` via `Fin.castLE` preserves `IsValidTreeSchedule`. -/
theorem IsValidTreeSchedule.castLE {i j m₁ m₂ : ℕ} (hm : m₁ ≤ m₂)
    {T : ElimTree i j} {n m_dim E : ℕ → ℕ} {S : Fin T.numSteps → ℕ}
    {mach : Fin T.numSteps → Fin m₁} (h : IsValidTreeSchedule T n m_dim E S mach) :
    IsValidTreeSchedule T n m_dim E S (fun u ↦ Fin.castLE hm (mach u)) :=
  ⟨h.respectsPrecedence, h.isParallelSchedule.1,
    fun u v huv hmach ↦ h.isParallelSchedule.2 u v huv (Fin.castLE_injective hm hmach)⟩

/-- Rooted sink work-makespan bound:
`T.seqCost n m_dim E + (m - 1) * T.rootStepCost n m_dim E ≤ m * treeScheduleMakespan ...`. -/
theorem IsValidTreeSchedule.seqCost_add_root_le_mul_makespan {i j m : ℕ}
    {T : ElimTree i j} {n m_dim E : ℕ → ℕ} {S : Fin T.numSteps → ℕ}
    {mach : Fin T.numSteps → Fin m} (h : IsValidTreeSchedule T n m_dim E S mach) :
    T.seqCost n m_dim E + (m - 1) * T.rootStepCost n m_dim E ≤
      m * treeScheduleMakespan T n m_dim E S := by
  have hbound := Scheduling.sum_procTime_add_root_le_mul_makespan h.isParallelSchedule
    h.meetsParallelMakespan h.respectsPrecedence (fun _ ↦ Nat.cast_nonneg _)
    T.depDigraph_reach_root
  have hsum : (∑ u : Fin T.numSteps, (T.stepCost n m_dim E u : ℝ)) =
      (T.seqCost n m_dim E : ℝ) := by exact_mod_cast T.sum_stepCost n m_dim E
  have hroot : (T.stepCost n m_dim E T.rootIdx : ℝ) = (T.rootStepCost n m_dim E : ℝ) := by
    exact_mod_cast T.stepCost_rootIdx n m_dim E
  have hm1 : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by
    rw [Nat.cast_sub (Fin.pos (mach T.rootIdx)), Nat.cast_one]
  rw [hsum, hroot, ← hm1] at hbound
  exact_mod_cast hbound

/-- Strict sub-linear speedup bound: for `1 < m` and positive parameters on `[i, j]`,
`(1 / m) * T.seqCost < treeScheduleMakespan`. -/
theorem IsValidTreeSchedule.one_div_mul_seqCost_lt_makespan {i j m : ℕ}
    (hm : 1 < m) {T : ElimTree i j} {n m_dim E : ℕ → ℕ}
    (hpos : ∀ ν ∈ Finset.Icc i j, 0 < n ν ∧ 0 < m_dim ν ∧ 0 < E ν)
    {S : Fin T.numSteps → ℕ} {mach : Fin T.numSteps → Fin m}
    (h : IsValidTreeSchedule T n m_dim E S mach) :
    (1 / (m : ℝ)) * (T.seqCost n m_dim E : ℝ) < (treeScheduleMakespan T n m_dim E S : ℝ) := by
  have hroot_pos : (0 : ℝ) < (T.stepCost n m_dim E T.rootIdx : ℝ) := by
    exact_mod_cast T.stepCost_pos hpos T.rootIdx
  have hlt := Scheduling.one_div_mul_sum_procTime_lt_makespan hm h.isParallelSchedule
    h.meetsParallelMakespan h.respectsPrecedence (fun _ ↦ Nat.cast_nonneg _) hroot_pos
    T.depDigraph_reach_root
  have hsum : (∑ u : Fin T.numSteps, (T.stepCost n m_dim E u : ℝ)) =
      (T.seqCost n m_dim E : ℝ) := by exact_mod_cast T.sum_stepCost n m_dim E
  rwa [hsum] at hlt

/-! #### Critical-Path Lower Bound (`parallelCost_le_makespan`) -/

private lemma restrict_prec_of_offset {i j i' j' : ℕ} {T : ElimTree i j} {C : ElimTree i' j'}
    {n m_dim E : ℕ → ℕ} (S : Fin T.numSteps → ℕ)
    (hprec : ∀ ⦃u v : Fin T.numSteps⦄, T.depDigraph.Adj u v →
      S u + T.stepCost n m_dim E u ≤ S v)
    (off : ℕ) (hbound : off + C.numSteps < T.numSteps)
    (hp : ∀ x : Fin C.numSteps,
      (T.parentIdx ⟨off + x.1, by omega⟩).1 =
        if x = C.rootIdx then T.numSteps - 1 else off + (C.parentIdx x).1)
    (hcost : ∀ x : Fin C.numSteps,
      T.stepCost n m_dim E ⟨off + x.1, by omega⟩ = C.stepCost n m_dim E x) :
    (∀ ⦃u v : Fin C.numSteps⦄, C.depDigraph.Adj u v →
      S ⟨off + u.1, by omega⟩ + C.stepCost n m_dim E u ≤ S ⟨off + v.1, by omega⟩) ∧
      S ⟨off + C.rootIdx.1, by omega⟩ + C.stepCost n m_dim E C.rootIdx ≤ S T.rootIdx := by
  have hC_pos := C.numSteps_pos
  have hT_pos := T.numSteps_pos
  refine ⟨fun u v huv ↦ ?_, ?_⟩
  · rw [ElimTree.depDigraph_adj_iff] at huv
    have hu'_ne : (⟨off + u.1, by omega⟩ : Fin T.numSteps) ≠ T.rootIdx := fun heq ↦ by
      have := congrArg Fin.val heq; simp only [ElimTree.rootIdx_val] at this; omega
    have hadj : T.depDigraph.Adj ⟨off + u.1, by omega⟩ ⟨off + v.1, by omega⟩ := by
      rw [ElimTree.depDigraph_adj_iff, Fin.ext_iff, hp u]
      refine ⟨hu'_ne, ?_⟩
      simp only [huv.1, ↓reduceIte]
      have := congrArg Fin.val huv.2
      omega
    have hs := hprec hadj
    rwa [hcost u] at hs
  · have hr'_ne : (⟨off + C.rootIdx.1, by omega⟩ : Fin T.numSteps) ≠ T.rootIdx := fun heq ↦ by
      have := congrArg Fin.val heq; simp only [ElimTree.rootIdx_val] at this; omega
    have hadj : T.depDigraph.Adj ⟨off + C.rootIdx.1, by omega⟩ T.rootIdx := by
      rw [ElimTree.depDigraph_adj_iff, Fin.ext_iff, hp C.rootIdx]
      exact ⟨hr'_ne, by simp⟩
    have hs := hprec hadj
    rwa [hcost C.rootIdx] at hs

private lemma parallelCost_le_root_completion {i j : ℕ} (T : ElimTree i j)
    (n m_dim E : ℕ → ℕ) (S : Fin T.numSteps → ℕ)
    (hprec : ∀ ⦃u v : Fin T.numSteps⦄, T.depDigraph.Adj u v →
      S u + T.stepCost n m_dim E u ≤ S v) :
    T.parallelCost n m_dim E ≤ S T.rootIdx + T.stepCost n m_dim E T.rootIdx := by
  induction T with
  | accTan i =>
    rw [ElimTree.parallelCost_accTan, ElimTree.stepCost_accTan]; exact Nat.le_add_left _ _
  | accAdj i =>
    rw [ElimTree.parallelCost_accAdj, ElimTree.stepCost_accAdj]; exact Nat.le_add_left _ _
  | @eliTan i' j' k hik hkj right ih =>
    have ⟨hprecR, hrootR⟩ := restrict_prec_of_offset (C := right) S hprec 0
      (by simp)
      (fun x ↦ by
        simp only [Nat.zero_add, parentIdx_eliTan_val hik hkj right, x.2, ↓reduceDIte, Fin.eta]
        split_ifs <;> simp)
      (fun x ↦ by
        have hx : (⟨0 + x.1, by simp⟩ :
            Fin (ElimTree.eliTan k hik hkj right).numSteps).1 < right.numSteps := by simp
        rw [ElimTree.stepCost_eliTan_lt n m_dim E k hik hkj right hx]
        congr 1; ext; simp)
    have ihr := ih _ hprecR
    rw [ElimTree.parallelCost_eliTan, ElimTree.stepCost_rootIdx, ElimTree.rootStepCost_eliTan]
    omega
  | @eliAdj i' j' k hik hkj left ih =>
    have ⟨hprecL, hrootL⟩ := restrict_prec_of_offset (C := left) S hprec 0
      (by simp)
      (fun x ↦ by
        simp only [Nat.zero_add, parentIdx_eliAdj_val hik hkj left, x.2, ↓reduceDIte, Fin.eta]
        split_ifs <;> simp)
      (fun x ↦ by
        have hx : (⟨0 + x.1, by simp⟩ :
            Fin (ElimTree.eliAdj k hik hkj left).numSteps).1 < left.numSteps := by simp
        rw [ElimTree.stepCost_eliAdj_lt n m_dim E k hik hkj left hx]
        congr 1; ext; simp)
    have ihl := ih _ hprecL
    rw [ElimTree.parallelCost_eliAdj, ElimTree.stepCost_rootIdx, ElimTree.rootStepCost_eliAdj]
    omega
  | @eliMul i' j' k hik hkj left right ihL ihR =>
    have ⟨hprecL, hrootL⟩ := restrict_prec_of_offset (C := left) S hprec 0
      (by simp only [ElimTree.numSteps_eliMul]; have := right.numSteps_pos; omega)
      (fun x ↦ by
        simp only [Nat.zero_add, parentIdx_eliMul_val hik hkj left right, x.2, ↓reduceDIte,
          Fin.eta]
        split_ifs <;> simp)
      (fun x ↦ by
        have hx : (⟨0 + x.1, by
            simp only [ElimTree.numSteps_eliMul]; have := x.2; omega⟩ :
            Fin (ElimTree.eliMul k hik hkj left right).numSteps).1 < left.numSteps := by
          simp
        rw [ElimTree.stepCost_eliMul_left n m_dim E k hik hkj left right hx]
        congr 1; ext; simp)
    have ⟨hprecR, hrootR⟩ := restrict_prec_of_offset (C := right) S hprec left.numSteps
      (by simp only [ElimTree.numSteps_eliMul]; omega)
      (fun x ↦ by
        have h1 : ¬ left.numSteps + x.1 < left.numSteps := by omega
        have h2 : left.numSteps + x.1 < left.numSteps + right.numSteps := by have := x.2; omega
        simp only [parentIdx_eliMul_val hik hkj left right, h1, ↓reduceDIte, h2]
        have hx : (⟨left.numSteps + x.1 - left.numSteps, by omega⟩ : Fin right.numSteps) = x := by
          ext; simp
        rw [hx]; split_ifs <;> simp)
      (fun x ↦ by
        have h1 : ¬ (⟨left.numSteps + x.1, by
            simp only [ElimTree.numSteps_eliMul]; have := x.2; omega⟩ :
            Fin (ElimTree.eliMul k hik hkj left right).numSteps).1 < left.numSteps := by
          dsimp; omega
        have h2 : (⟨left.numSteps + x.1, by
            simp only [ElimTree.numSteps_eliMul]; have := x.2; omega⟩ :
            Fin (ElimTree.eliMul k hik hkj left right).numSteps).1 <
            left.numSteps + right.numSteps := by
          dsimp; have := x.2; omega
        rw [ElimTree.stepCost_eliMul_right n m_dim E k hik hkj left right h1 h2]
        congr 1; ext; simp)
    have ihL' := ihL _ hprecL
    have ihR' := ihR _ hprecR
    rw [ElimTree.parallelCost_eliMul, ElimTree.stepCost_rootIdx, ElimTree.rootStepCost_eliMul]
    omega

/-- The unlimited-parallelism cost `T.parallelCost` lower-bounds any valid tree schedule's
makespan. -/
theorem IsValidTreeSchedule.parallelCost_le_makespan {i j m : ℕ} {T : ElimTree i j}
    {n m_dim E : ℕ → ℕ} {S : Fin T.numSteps → ℕ} {mach : Fin T.numSteps → Fin m}
    (h : IsValidTreeSchedule T n m_dim E S mach) :
    T.parallelCost n m_dim E ≤ treeScheduleMakespan T n m_dim E S :=
  le_trans (parallelCost_le_root_completion T n m_dim E S fun _ _ huv ↦ h.precedence_lt huv)
    (le_treeScheduleMakespan T n m_dim E S T.rootIdx)

/-! #### Schedule Realizability (`ScheduledElimTree.exists_isValidTreeSchedule`) & Rounding -/

private lemma disjoint_Ico_of_add_le {a d₁ b d₂ : ℝ} (h : a + d₁ ≤ b ∨ b + d₂ ≤ a) :
    Disjoint (Set.Ico a (a + d₁)) (Set.Ico b (b + d₂)) := by
  rw [Set.Ico_disjoint_Ico]
  rcases h with hab | hba
  · exact (min_le_left _ _).trans (hab.trans (le_max_right _ _))
  · exact (min_le_right _ _).trans (hba.trans (le_max_left _ _))

private lemma disjoint_Ico_add_left {c a d₁ b d₂ : ℝ}
    (h : Disjoint (Set.Ico a (a + d₁)) (Set.Ico b (b + d₂))) :
    Disjoint (Set.Ico (c + a) (c + a + d₁)) (Set.Ico (c + b) (c + b + d₂)) := by
  rw [Set.Ico_disjoint_Ico] at h ⊢
  rw [add_assoc c a d₁, add_assoc c b d₂, min_add_add_left, max_add_add_left]
  linarith

private def snocIdx {α : Type*} {M N : ℕ} (f : Fin N → α) (a : α) : Fin M → α :=
  fun u ↦ if h : u.1 < N then f ⟨u.1, h⟩ else a

private lemma snocIdx_lt {α : Type*} {M N : ℕ} (f : Fin N → α) (a : α)
    {u : Fin M} (h : u.1 < N) : snocIdx f a u = f ⟨u.1, h⟩ := by simp [snocIdx, h]

private lemma snocIdx_ge {α : Type*} {M N : ℕ} (f : Fin N → α) (a : α)
    {u : Fin M} (h : ¬ u.1 < N) : snocIdx f a u = a := by simp [snocIdx, h]

private def mulIdx {α : Type*} {M L R : ℕ} (fL : Fin L → α) (fR : Fin R → α) (a : α) :
    Fin M → α :=
  fun u ↦ if h1 : u.1 < L then fL ⟨u.1, h1⟩
    else if h2 : u.1 < L + R then fR ⟨u.1 - L, by omega⟩
    else a

private lemma mulIdx_left {α : Type*} {M L R : ℕ} (fL : Fin L → α) (fR : Fin R → α) (a : α)
    {u : Fin M} (h1 : u.1 < L) : mulIdx fL fR a u = fL ⟨u.1, h1⟩ := by simp [mulIdx, h1]

private lemma mulIdx_right {α : Type*} {M L R : ℕ} (fL : Fin L → α) (fR : Fin R → α) (a : α)
    {u : Fin M} (h1 : ¬ u.1 < L) (h2 : u.1 < L + R) :
    mulIdx fL fR a u = fR ⟨u.1 - L, by omega⟩ := by simp [mulIdx, h1, h2]

private lemma mulIdx_root {α : Type*} {M L R : ℕ} (fL : Fin L → α) (fR : Fin R → α) (a : α)
    {u : Fin M} (h1 : ¬ u.1 < L) (h2 : ¬ u.1 < L + R) : mulIdx fL fR a u = a := by
  simp [mulIdx, h1, h2]

private lemma exists_isValidTreeSchedule_acc {i t : ℕ} (T : ElimTree i i) (hN : T.numSteps = 1)
    (ht : 1 ≤ t) (n m_dim E : ℕ → ℕ) :
    ∃ (start : Fin T.numSteps → ℕ) (mach : Fin T.numSteps → Fin t),
      IsValidTreeSchedule T n m_dim E start mach ∧
        treeScheduleMakespan T n m_dim E start ≤ T.rootStepCost n m_dim E := by
  refine ⟨fun _ ↦ 0, fun _ ↦ ⟨0, ht⟩, ⟨⟨fun {u v} huv ↦ ?_, fun _ ↦ by dsimp only; simp, ?_⟩,
    ?_⟩⟩
  · rw [ElimTree.depDigraph_adj_iff] at huv
    exfalso; apply huv.1; ext; have hu := u.2; simp only [ElimTree.rootIdx_val]; omega
  · intro u v huv _; exfalso; apply huv; ext; have hu := u.2; have hv := v.2; omega
  · rw [treeScheduleMakespan_def]
    refine Finset.sup_le fun u _ ↦ ?_
    have hur : u = T.rootIdx := by ext; have hu := u.2; simp only [ElimTree.rootIdx_val]; omega
    subst hur; rw [ElimTree.stepCost_rootIdx, Nat.zero_add]

private lemma isValidTreeSchedule_snoc {i j i' j' t cC : ℕ}
    (T : ElimTree i j) (C : ElimTree i' j') (hN : T.numSteps = C.numSteps + 1)
    {n m_dim E : ℕ → ℕ} {startC : Fin C.numSteps → ℕ} {machC : Fin C.numSteps → Fin t}
    (hC : IsValidTreeSchedule C n m_dim E startC machC)
    (hmC : treeScheduleMakespan C n m_dim E startC ≤ cC)
    (hcost : ∀ {u : Fin T.numSteps} (h : u.1 < C.numSteps),
      T.stepCost n m_dim E u = C.stepCost n m_dim E ⟨u.1, h⟩)
    (hadj : ∀ {u v : Fin T.numSteps}, T.depDigraph.Adj u v →
      ∃ hu : u.1 < C.numSteps, v = T.rootIdx ∨
        ∃ hv : v.1 < C.numSteps, C.depDigraph.Adj ⟨u.1, hu⟩ ⟨v.1, hv⟩) :
    ∃ (start : Fin T.numSteps → ℕ) (mach : Fin T.numSteps → Fin t),
      IsValidTreeSchedule T n m_dim E start mach ∧
        treeScheduleMakespan T n m_dim E start ≤ cC + T.rootStepCost n m_dim E := by
  have hle_cC : ∀ x : Fin C.numSteps, startC x + C.stepCost n m_dim E x ≤ cC :=
    fun x ↦ (le_treeScheduleMakespan C n m_dim E startC x).trans hmC
  have hnot_root : ¬ T.rootIdx.1 < C.numSteps := by simp [hN]
  refine ⟨snocIdx startC cC, snocIdx machC (machC C.rootIdx),
    ⟨⟨fun {u v} huv ↦ ?_, fun u ↦ Nat.cast_nonneg _, fun u v huv hmach ↦ ?_⟩, ?_⟩⟩
  · dsimp only
    obtain ⟨hu, rfl | ⟨hv, hadjC⟩⟩ := hadj huv
    · rw [snocIdx_lt _ _ hu, snocIdx_ge _ _ hnot_root, hcost hu]
      exact_mod_cast hle_cC ⟨u.1, hu⟩
    · rw [snocIdx_lt _ _ hu, snocIdx_lt _ _ hv, hcost hu]
      exact_mod_cast hC.precedence_lt hadjC
  · dsimp only
    by_cases hu : u.1 < C.numSteps <;> by_cases hv : v.1 < C.numSteps
    · have hne : (⟨u.1, hu⟩ : Fin C.numSteps) ≠ ⟨v.1, hv⟩ := fun h ↦ huv (Fin.ext (Fin.mk.inj h))
      have hm_eq : machC ⟨u.1, hu⟩ = machC ⟨v.1, hv⟩ := by
        simpa [snocIdx_lt _ _ hu, snocIdx_lt _ _ hv] using hmach
      rw [snocIdx_lt _ _ hu, snocIdx_lt _ _ hv, hcost hu, hcost hv]
      exact hC.isParallelSchedule.2 ⟨u.1, hu⟩ ⟨v.1, hv⟩ hne hm_eq
    · refine disjoint_Ico_of_add_le (Or.inl ?_)
      rw [snocIdx_lt _ _ hu, snocIdx_ge _ _ hv, hcost hu]
      exact_mod_cast hle_cC ⟨u.1, hu⟩
    · refine disjoint_Ico_of_add_le (Or.inr ?_)
      rw [snocIdx_lt _ _ hv, snocIdx_ge _ _ hu, hcost hv]
      exact_mod_cast hle_cC ⟨v.1, hv⟩
    · exfalso; apply huv; ext; have hu2 := u.2; have hv2 := v.2; omega
  · rw [treeScheduleMakespan_def]
    refine Finset.sup_le fun u _ ↦ ?_
    by_cases hu : u.1 < C.numSteps
    · rw [snocIdx_lt _ _ hu, hcost hu]
      exact le_trans (hle_cC ⟨u.1, hu⟩) (Nat.le_add_right _ _)
    · have hur : u = T.rootIdx := by
        ext; have hu2 := u.2; simp only [ElimTree.rootIdx_val]; omega
      subst hur
      rw [snocIdx_ge _ _ hu, ElimTree.stepCost_rootIdx]

private lemma eliMul_adj_cases {i k j : ℕ} (hik : i ≤ k) (hkj : k < j)
    (left : ElimTree (k + 1) j) (right : ElimTree i k)
    {u v : Fin (ElimTree.eliMul k hik hkj left right).numSteps}
    (huv : (ElimTree.eliMul k hik hkj left right).depDigraph.Adj u v) :
    (∃ h1 : u.1 < left.numSteps,
      (⟨u.1, h1⟩ = left.rootIdx ∧ v = (ElimTree.eliMul k hik hkj left right).rootIdx) ∨
        (∃ hv1 : v.1 < left.numSteps, left.depDigraph.Adj ⟨u.1, h1⟩ ⟨v.1, hv1⟩)) ∨
    (∃ h1 : ¬ u.1 < left.numSteps, ∃ h2 : u.1 < left.numSteps + right.numSteps,
      (⟨u.1 - left.numSteps, by omega⟩ = right.rootIdx ∧
          v = (ElimTree.eliMul k hik hkj left right).rootIdx) ∨
        (∃ hv1 : ¬ v.1 < left.numSteps, ∃ hv2 : v.1 < left.numSteps + right.numSteps,
          right.depDigraph.Adj ⟨u.1 - left.numSteps, by omega⟩
            ⟨v.1 - left.numSteps, by omega⟩)) := by
  rw [ElimTree.depDigraph_adj_iff] at huv
  have hu_lt : u.1 < left.numSteps + right.numSteps := by
    have hu2 := u.2; simp only [ElimTree.numSteps_eliMul] at hu2
    have hne : u.1 ≠ left.numSteps + right.numSteps := fun heq ↦ huv.1 (Fin.ext (by simp [heq]))
    omega
  have hval := congrArg Fin.val huv.2
  rw [parentIdx_eliMul_val hik hkj left right u] at hval
  by_cases h1 : u.1 < left.numSteps
  · refine Or.inl ⟨h1, ?_⟩
    simp only [h1, ↓reduceDIte] at hval
    split_ifs at hval with hul
    · exact Or.inl ⟨hul, Fin.ext (by simp [hval])⟩
    · have hv1 : v.1 < left.numSteps := by rw [← hval]; exact (left.parentIdx ⟨u.1, h1⟩).2
      exact Or.inr ⟨hv1, (left.depDigraph_adj_iff _ _).mpr ⟨hul, Fin.ext hval⟩⟩
  · refine Or.inr ⟨h1, hu_lt, ?_⟩
    simp only [h1, ↓reduceDIte, hu_lt] at hval
    split_ifs at hval with hur
    · exact Or.inl ⟨hur, Fin.ext (by simp [hval])⟩
    · have hv1 : ¬ v.1 < left.numSteps := by omega
      have hv2 : v.1 < left.numSteps + right.numSteps := by
        rw [← hval]; exact Nat.add_lt_add_left (right.parentIdx _).2 _
      refine Or.inr ⟨hv1, hv2, (right.depDigraph_adj_iff _ _).mpr ⟨hur, Fin.ext ?_⟩⟩
      dsimp only; omega

private lemma isValidTreeSchedule_eliMul {i k j t tL tR cL cR shiftR startRoot : ℕ}
    (hik : i ≤ k) (hkj : k < j)
    {left : ElimTree (k + 1) j} {right : ElimTree i k} {n m_dim E : ℕ → ℕ}
    {startL : Fin left.numSteps → ℕ} {machL : Fin left.numSteps → Fin tL}
    {startR : Fin right.numSteps → ℕ} {machR : Fin right.numSteps → Fin tR}
    (hL : IsValidTreeSchedule left n m_dim E startL machL)
    (hmL : treeScheduleMakespan left n m_dim E startL ≤ cL)
    (hR : IsValidTreeSchedule right n m_dim E startR machR)
    (hmR : treeScheduleMakespan right n m_dim E startR ≤ cR)
    (hcL : cL ≤ startRoot) (hcR : shiftR + cR ≤ startRoot)
    (mach : Fin (ElimTree.eliMul k hik hkj left right).numSteps → Fin t)
    (hmachL : ∀ {u v} (hu : u.1 < left.numSteps) (hv : v.1 < left.numSteps),
      mach u = mach v → machL ⟨u.1, hu⟩ = machL ⟨v.1, hv⟩)
    (hmachR : ∀ {u v} (hu1 : ¬ u.1 < left.numSteps) (hu2 : u.1 < left.numSteps + right.numSteps)
      (hv1 : ¬ v.1 < left.numSteps) (hv2 : v.1 < left.numSteps + right.numSteps),
      mach u = mach v →
        machR ⟨u.1 - left.numSteps, by omega⟩ = machR ⟨v.1 - left.numSteps, by omega⟩)
    (hLR : ∀ {u v} (hu : u.1 < left.numSteps) (hv1 : ¬ v.1 < left.numSteps)
      (hv2 : v.1 < left.numSteps + right.numSteps),
      mach u = mach v →
        startL ⟨u.1, hu⟩ + left.stepCost n m_dim E ⟨u.1, hu⟩ ≤
          shiftR + startR ⟨v.1 - left.numSteps, by omega⟩) :
    IsValidTreeSchedule (ElimTree.eliMul k hik hkj left right) n m_dim E
        (mulIdx startL (fun v ↦ shiftR + startR v) startRoot) mach ∧
      treeScheduleMakespan (ElimTree.eliMul k hik hkj left right) n m_dim E
          (mulIdx startL (fun v ↦ shiftR + startR v) startRoot) ≤
        m_dim j * m_dim k * n i + startRoot := by
  have hle_cL : ∀ x : Fin left.numSteps, startL x + left.stepCost n m_dim E x ≤ cL :=
    fun x ↦ (le_treeScheduleMakespan left n m_dim E startL x).trans hmL
  have hle_cR : ∀ x : Fin right.numSteps, startR x + right.stepCost n m_dim E x ≤ cR :=
    fun x ↦ (le_treeScheduleMakespan right n m_dim E startR x).trans hmR
  have hnot1 : ¬ (ElimTree.eliMul k hik hkj left right).rootIdx.1 < left.numSteps := by simp
  have hnot2 : ¬ (ElimTree.eliMul k hik hkj left right).rootIdx.1 <
      left.numSteps + right.numSteps := by simp
  refine ⟨⟨fun {u v} huv ↦ ?_, fun u ↦ Nat.cast_nonneg _, fun u v huv hmach ↦ ?_⟩, ?_⟩
  · dsimp only
    rcases eliMul_adj_cases hik hkj left right huv with
      ⟨h1, ⟨_, rfl⟩ | ⟨hv1, hadjL⟩⟩ | ⟨h1, h2, ⟨_, rfl⟩ | ⟨hv1, hv2, hadjR⟩⟩
    · rw [mulIdx_left _ _ _ h1, mulIdx_root _ _ _ hnot1 hnot2,
        ElimTree.stepCost_eliMul_left n m_dim E k hik hkj left right h1]
      exact_mod_cast le_trans (hle_cL ⟨u.1, h1⟩) hcL
    · rw [mulIdx_left _ _ _ h1, mulIdx_left _ _ _ hv1,
        ElimTree.stepCost_eliMul_left n m_dim E k hik hkj left right h1]
      exact_mod_cast hL.precedence_lt hadjL
    · rw [mulIdx_right _ _ _ h1 h2, mulIdx_root _ _ _ hnot1 hnot2,
        ElimTree.stepCost_eliMul_right n m_dim E k hik hkj left right h1 h2]
      exact_mod_cast le_trans (by rw [add_assoc]; exact Nat.add_le_add_left (hle_cR _) shiftR) hcR
    · rw [mulIdx_right _ _ _ h1 h2, mulIdx_right _ _ _ hv1 hv2,
        ElimTree.stepCost_eliMul_right n m_dim E k hik hkj left right h1 h2]
      exact_mod_cast
        (by rw [add_assoc]; exact Nat.add_le_add_left (hR.precedence_lt hadjR) shiftR)
  · dsimp only
    by_cases hu1 : u.1 < left.numSteps <;> by_cases hv1 : v.1 < left.numSteps
    · have hne : (⟨u.1, hu1⟩ : Fin left.numSteps) ≠ ⟨v.1, hv1⟩ :=
        fun h ↦ huv (Fin.ext (Fin.mk.inj h))
      rw [mulIdx_left _ _ _ hu1, mulIdx_left _ _ _ hv1,
        ElimTree.stepCost_eliMul_left n m_dim E k hik hkj left right hu1,
        ElimTree.stepCost_eliMul_left n m_dim E k hik hkj left right hv1]
      exact hL.isParallelSchedule.2 ⟨u.1, hu1⟩ ⟨v.1, hv1⟩ hne (hmachL hu1 hv1 hmach)
    · by_cases hv2 : v.1 < left.numSteps + right.numSteps
      · refine disjoint_Ico_of_add_le (Or.inl ?_)
        rw [mulIdx_left _ _ _ hu1, mulIdx_right _ _ _ hv1 hv2,
          ElimTree.stepCost_eliMul_left n m_dim E k hik hkj left right hu1]
        exact_mod_cast hLR hu1 hv1 hv2 hmach
      · refine disjoint_Ico_of_add_le (Or.inl ?_)
        rw [mulIdx_left _ _ _ hu1, mulIdx_root _ _ _ hv1 hv2,
          ElimTree.stepCost_eliMul_left n m_dim E k hik hkj left right hu1]
        exact_mod_cast le_trans (hle_cL ⟨u.1, hu1⟩) hcL
    · by_cases hu2 : u.1 < left.numSteps + right.numSteps
      · refine disjoint_Ico_of_add_le (Or.inr ?_)
        rw [mulIdx_left _ _ _ hv1, mulIdx_right _ _ _ hu1 hu2,
          ElimTree.stepCost_eliMul_left n m_dim E k hik hkj left right hv1]
        exact_mod_cast hLR hv1 hu1 hu2 hmach.symm
      · refine disjoint_Ico_of_add_le (Or.inr ?_)
        rw [mulIdx_left _ _ _ hv1, mulIdx_root _ _ _ hu1 hu2,
          ElimTree.stepCost_eliMul_left n m_dim E k hik hkj left right hv1]
        exact_mod_cast le_trans (hle_cL ⟨v.1, hv1⟩) hcL
    · by_cases hu2 : u.1 < left.numSteps + right.numSteps <;>
        by_cases hv2 : v.1 < left.numSteps + right.numSteps
      · have hne : (⟨u.1 - left.numSteps, by omega⟩ : Fin right.numSteps) ≠
            ⟨v.1 - left.numSteps, by omega⟩ := fun heq ↦ huv (Fin.ext (by
          have hval : u.1 - left.numSteps = v.1 - left.numSteps := Fin.mk.inj heq; omega))
        have hshift := disjoint_Ico_add_left (c := (shiftR : ℝ))
          (hR.isParallelSchedule.2 _ _ hne (hmachR hu1 hu2 hv1 hv2 hmach))
        rw [mulIdx_right _ _ _ hu1 hu2, mulIdx_right _ _ _ hv1 hv2,
          ElimTree.stepCost_eliMul_right n m_dim E k hik hkj left right hu1 hu2,
          ElimTree.stepCost_eliMul_right n m_dim E k hik hkj left right hv1 hv2]
        push_cast; exact hshift
      · refine disjoint_Ico_of_add_le (Or.inl ?_)
        rw [mulIdx_right _ _ _ hu1 hu2, mulIdx_root _ _ _ hv1 hv2,
          ElimTree.stepCost_eliMul_right n m_dim E k hik hkj left right hu1 hu2]
        exact_mod_cast le_trans
          (by rw [add_assoc]; exact Nat.add_le_add_left (hle_cR _) shiftR) hcR
      · refine disjoint_Ico_of_add_le (Or.inr ?_)
        rw [mulIdx_right _ _ _ hv1 hv2, mulIdx_root _ _ _ hu1 hu2,
          ElimTree.stepCost_eliMul_right n m_dim E k hik hkj left right hv1 hv2]
        exact_mod_cast le_trans
          (by rw [add_assoc]; exact Nat.add_le_add_left (hle_cR _) shiftR) hcR
      · exfalso; apply huv; ext
        have hu' := u.2; have hv' := v.2
        simp only [ElimTree.numSteps_eliMul] at hu' hv'; omega
  · rw [treeScheduleMakespan_def]
    refine Finset.sup_le fun u _ ↦ ?_
    by_cases h1 : u.1 < left.numSteps
    · rw [mulIdx_left _ _ _ h1, ElimTree.stepCost_eliMul_left n m_dim E k hik hkj left right h1]
      have := hle_cL ⟨u.1, h1⟩; omega
    · by_cases h2 : u.1 < left.numSteps + right.numSteps
      · rw [mulIdx_right _ _ _ h1 h2,
          ElimTree.stepCost_eliMul_right n m_dim E k hik hkj left right h1 h2]
        have := hle_cR ⟨u.1 - left.numSteps, by omega⟩; omega
      · have hur : u = (ElimTree.eliMul k hik hkj left right).rootIdx := by
          ext; have hu2 := u.2; simp only [ElimTree.numSteps_eliMul,
            ElimTree.rootIdx_val, add_tsub_cancel_right] at hu2 ⊢; omega
        subst hur
        rw [mulIdx_root _ _ _ h1 h2, ElimTree.stepCost_rootIdx, ElimTree.rootStepCost_eliMul]
        omega

private lemma exists_isValidTreeSchedule_congr {i j t : ℕ} {T₁ T₂ : ElimTree i j}
    (h : T₁ = T₂) {n m_dim E : ℕ → ℕ} {c : ℕ}
    (h₁ : ∃ (start : Fin T₁.numSteps → ℕ) (mach : Fin T₁.numSteps → Fin t),
      IsValidTreeSchedule T₁ n m_dim E start mach ∧
        treeScheduleMakespan T₁ n m_dim E start ≤ c) :
    ∃ (start : Fin T₂.numSteps → ℕ) (mach : Fin T₂.numSteps → Fin t),
      IsValidTreeSchedule T₂ n m_dim E start mach ∧
        treeScheduleMakespan T₂ n m_dim E start ≤ c := by
  subst h; exact h₁

/-- Every `ScheduledElimTree i j t` with `1 ≤ t` induces a valid non-preemptive `t`-machine
tree schedule whose makespan is at most `S.scheduledCost n m_dim E`. -/
theorem ScheduledElimTree.exists_isValidTreeSchedule {i j t : ℕ}
    (S : ScheduledElimTree i j t) (n m_dim E : ℕ → ℕ) (ht : 1 ≤ t) :
    ∃ (start : Fin S.toElimTree.numSteps → ℕ) (mach : Fin S.toElimTree.numSteps → Fin t),
      IsValidTreeSchedule S.toElimTree n m_dim E start mach ∧
        treeScheduleMakespan S.toElimTree n m_dim E start ≤ S.scheduledCost n m_dim E := by
  induction S with
  | accTan i _ =>
    rw [ScheduledElimTree.scheduledCost_accTan, ← ElimTree.rootStepCost_accTan n m_dim E i]
    exact exists_isValidTreeSchedule_congr (ScheduledElimTree.toElimTree_accTan i _).symm
      (exists_isValidTreeSchedule_acc (.accTan i) rfl ht n m_dim E)
  | accAdj i _ =>
    rw [ScheduledElimTree.scheduledCost_accAdj, ← ElimTree.rootStepCost_accAdj n m_dim E i]
    exact exists_isValidTreeSchedule_congr (ScheduledElimTree.toElimTree_accAdj i _).symm
      (exists_isValidTreeSchedule_acc (.accAdj i) rfl ht n m_dim E)
  | eliTan k hik hkj right ih =>
    rw [ScheduledElimTree.scheduledCost_eliTan]
    obtain ⟨startR, machR, hR, hmR⟩ := ih ht
    refine exists_isValidTreeSchedule_congr
      (ScheduledElimTree.toElimTree_eliTan k hik hkj right).symm ?_
    simpa [ElimTree.rootStepCost_eliTan] using isValidTreeSchedule_snoc
      (ElimTree.eliTan k hik hkj right.toElimTree) right.toElimTree
      (ElimTree.numSteps_eliTan k hik hkj right.toElimTree) hR hmR
      (fun hu ↦ ElimTree.stepCost_eliTan_lt n m_dim E k hik hkj right.toElimTree hu)
      (fun {u v} huv ↦ by
        rw [ElimTree.depDigraph_adj_iff] at huv
        have hu : u.1 < right.toElimTree.numSteps := by
          have hu2 := u.2; simp only [ElimTree.numSteps_eliTan] at hu2
          have hne : u.1 ≠ right.toElimTree.numSteps := fun h ↦ huv.1 (Fin.ext (by simp [h]))
          omega
        refine ⟨hu, ?_⟩
        have hval := congrArg Fin.val huv.2
        rw [parentIdx_eliTan_val hik hkj right.toElimTree u] at hval
        simp only [hu, ↓reduceDIte] at hval
        split_ifs at hval with hur
        · exact Or.inl (Fin.ext (by simp [hval]))
        · have hv : v.1 < right.toElimTree.numSteps := by
            rw [← hval]; exact (right.toElimTree.parentIdx ⟨u.1, hu⟩).2
          exact Or.inr ⟨hv, (right.toElimTree.depDigraph_adj_iff _ _).mpr ⟨hur, Fin.ext hval⟩⟩)
  | eliAdj k hik hkj left ih =>
    rw [ScheduledElimTree.scheduledCost_eliAdj]
    obtain ⟨startL, machL, hL, hmL⟩ := ih ht
    refine exists_isValidTreeSchedule_congr
      (ScheduledElimTree.toElimTree_eliAdj k hik hkj left).symm ?_
    simpa [ElimTree.rootStepCost_eliAdj] using isValidTreeSchedule_snoc
      (ElimTree.eliAdj k hik hkj left.toElimTree) left.toElimTree
      (ElimTree.numSteps_eliAdj k hik hkj left.toElimTree) hL hmL
      (fun hu ↦ ElimTree.stepCost_eliAdj_lt n m_dim E k hik hkj left.toElimTree hu)
      (fun {u v} huv ↦ by
        rw [ElimTree.depDigraph_adj_iff] at huv
        have hu : u.1 < left.toElimTree.numSteps := by
          have hu2 := u.2; simp only [ElimTree.numSteps_eliAdj] at hu2
          have hne : u.1 ≠ left.toElimTree.numSteps := fun h ↦ huv.1 (Fin.ext (by simp [h]))
          omega
        refine ⟨hu, ?_⟩
        have hval := congrArg Fin.val huv.2
        rw [parentIdx_eliAdj_val hik hkj left.toElimTree u] at hval
        simp only [hu, ↓reduceDIte] at hval
        split_ifs at hval with hur
        · exact Or.inl (Fin.ext (by simp [hval]))
        · have hv : v.1 < left.toElimTree.numSteps := by
            rw [← hval]; exact (left.toElimTree.parentIdx ⟨u.1, hu⟩).2
          exact Or.inr ⟨hv, (left.toElimTree.depDigraph_adj_iff _ _).mpr ⟨hur, Fin.ext hval⟩⟩)
  | eliMulSerial k hik hkj left right ihL ihR =>
    rw [ScheduledElimTree.scheduledCost_eliMulSerial]
    obtain ⟨startL, machL, hL, hmL⟩ := ihL ht
    obtain ⟨startR, machR, hR, hmR⟩ := ihR ht
    exact exists_isValidTreeSchedule_congr
      (ScheduledElimTree.toElimTree_eliMulSerial k hik hkj left right).symm
      ⟨_, _, isValidTreeSchedule_eliMul hik hkj hL hmL hR hmR (Nat.le_add_right _ _) le_rfl
        (mulIdx machL machR (machL left.toElimTree.rootIdx))
        (fun hu hv hm ↦ by
          rw [mulIdx_left _ _ _ hu, mulIdx_left _ _ _ hv] at hm
          exact hm)
        (fun hu1 hu2 hv1 hv2 hm ↦ by
          rw [mulIdx_right _ _ _ hu1 hu2, mulIdx_right _ _ _ hv1 hv2] at hm
          exact hm)
        (fun hu _ _ _ ↦ le_trans (le_trans (le_treeScheduleMakespan _ _ _ _ _ _) hmL)
          (Nat.le_add_right _ _))⟩
  | eliMulPar k hik hkj tstar htstar_pos htstar_lt left right ihL ihR =>
    rw [ScheduledElimTree.scheduledCost_eliMulPar]
    obtain ⟨startL, machL, hL, hmL⟩ := ihL htstar_pos
    obtain ⟨startR, machR, hR, hmR⟩ := ihR (by omega)
    have htree := ScheduledElimTree.toElimTree_eliMulPar k hik hkj tstar htstar_pos htstar_lt
      left right
    have hcR : 0 + right.scheduledCost n m_dim E ≤
        max (left.scheduledCost n m_dim E) (right.scheduledCost n m_dim E) := by
      rw [Nat.zero_add]; exact le_max_right _ _
    exact exists_isValidTreeSchedule_congr htree.symm
      ⟨_, _, isValidTreeSchedule_eliMul hik hkj hL hmL hR hmR (le_max_left _ _) hcR
        (mulIdx (fun u ↦ Fin.castLE (le_of_lt htstar_lt) (machL u))
          (fun v ↦ ⟨tstar + (machR v).1, by have := (machR v).2; omega⟩) ⟨0, ht⟩)
        (fun hu hv hm ↦ by
          simp only [mulIdx_left _ _ _ hu, mulIdx_left _ _ _ hv] at hm
          exact Fin.castLE_injective (le_of_lt htstar_lt) hm)
        (fun hu1 hu2 hv1 hv2 hm ↦ by
          have hmval := congrArg Fin.val hm
          simp only [mulIdx_right _ _ _ hu1 hu2, mulIdx_right _ _ _ hv1 hv2] at hmval
          exact Fin.ext (by omega))
        (fun {u _} hu hv1 hv2 hm ↦ by
          exfalso
          have hmval := congrArg Fin.val hm
          simp only [mulIdx_left _ _ _ hu, mulIdx_right _ _ _ hv1 hv2, Fin.val_castLE] at hmval
          have := (machL ⟨u.1, hu⟩).2; omega)⟩

/-- Floor rounding of any real-valued precedence-respecting `m`-machine schedule produces an
integer-valued valid tree schedule with makespan at most `⌊C⌋₊ ≤ C`. -/
theorem exists_isValidTreeSchedule_of_real {i j m : ℕ} (T : ElimTree i j)
    (n m_dim E : ℕ → ℕ) {S : Fin T.numSteps → ℝ} {mach : Fin T.numSteps → Fin m} {C : ℝ}
    (hprec : Scheduling.RespectsPrecedence T.depDigraph
      (fun u ↦ (T.stepCost n m_dim E u : ℝ)) S)
    (hsched : Scheduling.IsParallelSchedule (fun u ↦ (T.stepCost n m_dim E u : ℝ)) S mach)
    (hmake : Scheduling.MeetsParallelMakespan
      (fun u ↦ (T.stepCost n m_dim E u : ℝ)) S C) :
    ∃ S' : Fin T.numSteps → ℕ,
      IsValidTreeSchedule T n m_dim E S' mach ∧
        treeScheduleMakespan T n m_dim E S' ≤ ⌊C⌋₊ ∧
        (treeScheduleMakespan T n m_dim E S' : ℝ) ≤ C := by
  refine ⟨fun u ↦ ⌊S u⌋₊, ⟨hprec.floor hsched.1, hsched.floor⟩, ?_⟩
  obtain ⟨hmake_fl, hfl_le⟩ := hmake.floor_real hsched.1
  have hle_nat : treeScheduleMakespan T n m_dim E (fun u ↦ ⌊S u⌋₊) ≤ ⌊C⌋₊ := by
    rw [treeScheduleMakespan_def]
    refine Finset.sup_le fun u _ ↦ ?_
    have hu := hmake_fl.2 u
    dsimp only at hu
    exact_mod_cast hu
  refine ⟨hle_nat, le_trans ?_ hfl_le⟩
  exact_mod_cast hle_nat

end Papers.arxiv_2505_06056
