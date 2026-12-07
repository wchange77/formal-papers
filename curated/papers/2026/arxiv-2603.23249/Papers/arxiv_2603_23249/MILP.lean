module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Ruisong Zhou, Haijun Zou, Li Zhou, Chumin Sun, and Zaiwen Wen, "A Learning Method with
Gap-Aware Generation for Heterogeneous DAG Scheduling", arXiv:2603.23249 (v2),
https://arxiv.org/abs/2603.23249v2. Original paper copyright (c) 2026 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2603_23249.OCO

/-!
# Homogeneous and Heterogeneous MILP Formulations

Formalization of the homogeneous and heterogeneous mixed-integer linear programming (MILP)
formulations, explicit big-$M$ bounds, the exact bijection between tight bounded-horizon MILP
solutions and bounded-horizon feasible schedules, and equality of the MILP minimum makespan with
`minMakespan` from Ruisong Zhou, Haijun Zou, Li Zhou, Chumin Sun, and Zaiwen Wen,
*A Learning Method with Gap-Aware Generation for Heterogeneous DAG Scheduling*,
`arXiv:2603.23249v2` (`https://arxiv.org/abs/2603.23249v2`):

- **Bounded-horizon schedules and homogeneous MILP (Appendix A.1, `\eqref{eq:ho-milp}`)**:
  `IsBoundedHorizonSchedule`, `homogeneousUpperC1`, `HomogeneousMILP`,
  `IsHomogeneousMILPFeasible`, `IsTightHomogeneousMILP`, `homogeneousMILP_to_feasibleSchedule`,
  `boundedScheduleToHomogeneousMILP`, `homogeneousMILPEquivBoundedSchedule`.
- **Heterogeneous MILP and Proposition 6 (Appendix A.1, `\eqref{eq:he-milp}`)**:
  `milpCoeffA`, `defaultC0`, `defaultC1`, `HeterogeneousMILP`, `IsHeterogeneousMILPFeasible`,
  `milpPool`, `milpToSchedule`, `milpToSchedule_feasible`, `IsTightBoundedMILP`,
  `boundedScheduleToMILP`, `heterogeneousMILPEquivBoundedSchedule`.
- **SGS horizon containment and MILP optimality**:
  `sgsSchedule_endTime_le_sum_actualTime`, `isBoundedHorizonSchedule_sgsSchedule`,
  `sInf_heterogeneousMILP_tmax_eq_minMakespan`, `sgsSchedule_endTime_le_homogeneousUpperC1`,
  `isBoundedHorizonSchedule_sgsSchedule_homogeneous`, `sInf_homogeneousMILP_tmax_eq_minMakespan`.

## Main declarations

- `Papers.arxiv_2603_23249.homogeneousUpperC1`,
  `Papers.arxiv_2603_23249.HomogeneousMILP`,
  `Papers.arxiv_2603_23249.IsHomogeneousMILPFeasible`,
  `Papers.arxiv_2603_23249.homogeneousMILPEquivBoundedSchedule`,
  `Papers.arxiv_2603_23249.isBoundedHorizonSchedule_sgsSchedule_homogeneous`,
  `Papers.arxiv_2603_23249.sInf_homogeneousMILP_tmax_eq_minMakespan`
- `Papers.arxiv_2603_23249.milpCoeffA`, `Papers.arxiv_2603_23249.defaultC0`,
  `Papers.arxiv_2603_23249.defaultC1`, `Papers.arxiv_2603_23249.HeterogeneousMILP`,
  `Papers.arxiv_2603_23249.IsHeterogeneousMILPFeasible`,
  `Papers.arxiv_2603_23249.heterogeneousMILPEquivBoundedSchedule`
- `Papers.arxiv_2603_23249.isBoundedHorizonSchedule_sgsSchedule`,
  `Papers.arxiv_2603_23249.sInf_heterogeneousMILP_tmax_eq_minMakespan`

## Source correspondence

- `DAG_scheduling-arxiv.tex`:
  - Appendix A.1, lines 1132–1149 (`\eqref{eq:ho-milp}`): `homogeneousUpperC1`,
    `HomogeneousMILP`, `IsHomogeneousMILPFeasible`, `IsTightHomogeneousMILP`,
    `homogeneousMILP_to_feasibleSchedule`, `boundedScheduleToHomogeneousMILP`,
    `homogeneousMILPEquivBoundedSchedule`, `sgsSchedule_endTime_le_homogeneousUpperC1`,
    `isBoundedHorizonSchedule_sgsSchedule_homogeneous`,
    `sInf_homogeneousMILP_tmax_eq_minMakespan`.
  - Appendix A.1, lines 1151–1182 (`\eqref{eq:he-milp}` & Proposition 6): `milpCoeffA`,
    `defaultC0`, `defaultC1`, `HeterogeneousMILP`, `IsHeterogeneousMILPFeasible`, `milpPool`,
    `milpToSchedule`, `milpToSchedule_feasible`, `IsTightBoundedMILP`,
    `IsBoundedHorizonSchedule`, `boundedScheduleToMILP`, `heterogeneousMILPEquivBoundedSchedule`,
    `isBoundedHorizonSchedule_sgsSchedule`, `sInf_heterogeneousMILP_tmax_eq_minMakespan`.

## Formalization notes

- **Unpinned `tmax` and bounded horizon in Proposition 6 (Appendix A.1, `\eqref{eq:he-milp}`
  and lines 1173–1182)**:
  (a) In `\eqref{eq:he-milp}` (and `\eqref{eq:ho-milp}`), the objective variable $t_{\max}$ is
  only lower-bounded by task completion times rather than pinned to the schedule makespan, so
  increasing $t_{\max}$ breaks injectivity of $\phi$ unless $t_{\max} = f(x)$; and
  (b) feasible schedules in $\mathcal{X}(P)$ can have arbitrarily large idle gaps and start
  times exceeding any fixed finite big-$M$ constant $C_1^{\mathrm{up}}$. Restricting $\phi$ to
  tight bounded-horizon solutions (`IsTightBoundedMILP` / `IsTightHomogeneousMILP`) and
  bounded-horizon feasible schedules (`IsBoundedHorizonSchedule`, which contains all SGS
  schedules and optimal makespans under `defaultC0` and `defaultC1`) yields an exact bijection
  and preserves the global minimum makespan.
-/

public section

namespace Papers.arxiv_2603_23249

open Finset Function Relation

section SharedBoundedHorizonAndHelpers

variable {V C : Type*} {r : ℕ}

/-- Feasibility of a schedule `x` together with the completion-to-start horizon bound
`x.endTime P j ≤ x.start i + C1` for all task pairs `(i, j)`. -/
@[expose] def IsBoundedHorizonSchedule [Fintype V] [DecidableEq C]
    (P : Problem V C r) (C1 : ℝ) (x : Schedule V C) : Prop :=
  IsFeasibleSchedule P x ∧ ∀ i j : V, x.endTime P j ≤ x.start i + C1

lemma isBoundedHorizonSchedule_def [Fintype V] [DecidableEq C]
    (P : Problem V C r) (C1 : ℝ) (x : Schedule V C) :
    IsBoundedHorizonSchedule P C1 x =
      (IsFeasibleSchedule P x ∧ ∀ i j : V, x.endTime P j ≤ x.start i + C1) := rfl

@[simp, grind =] theorem isBoundedHorizonSchedule_iff [Fintype V] [DecidableEq C]
    {P : Problem V C r} {C1 : ℝ} {x : Schedule V C} :
    IsBoundedHorizonSchedule P C1 x ↔
      IsFeasibleSchedule P x ∧ ∀ i j : V, x.endTime P j ≤ x.start i + C1 := .rfl

private lemma exists_max_on_finset {α : Type*} (R : Finset α) (hne : R.Nonempty) (f : α → ℝ) :
    ∃ i ∈ R, ∀ j ∈ R, f j ≤ f i := by
  obtain ⟨i, hi, hfi⟩ := Finset.mem_image.mp (Finset.max'_mem (R.image f)
    (Finset.image_nonempty.mpr hne))
  exact ⟨i, hi, fun j hj ↦ hfi ▸ Finset.le_max' (R.image f) (f j) (Finset.mem_image_of_mem f hj)⟩

private lemma sum_le_diag_plus_erase [Fintype V] [DecidableEq V] {R : Finset V} {i : V}
    (hi : i ∈ R) (f : V → ℝ) (hf : ∀ j : V, 0 ≤ f j) (c : V → ℕ)
    (hc : ∀ j ∈ R.erase i, c j = 1) :
    ∑ j ∈ R, f j ≤ f i + ∑ j ∈ Finset.univ.erase i, (c j : ℝ) * f j := by
  have heq : ∑ j ∈ R.erase i, f j = ∑ j ∈ R.erase i, (c j : ℝ) * f j :=
    Finset.sum_congr rfl fun j hj ↦ by rw [hc j hj]; simp
  rw [← Finset.add_sum_erase R f hi, heq]
  exact add_le_add_right (Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.erase_subset_erase i (Finset.subset_univ R))
    (fun j _ _ ↦ mul_nonneg (Nat.cast_nonneg _) (hf j))) _

private lemma binary_and_eq_one {u w x : ℕ} (hu : u = 1) (hw : w = 1)
    (hle : u + w ≤ 1 + x) (hx_bin : x = 0 ∨ x = 1) : x = 1 := by
  rcases hx_bin with hx0 | hx1 <;> omega

private lemma uwx_feasible_of_bounded [DecidableRel fun a b : ℝ ↦ a < b]
    [DecidableRel fun a b : ℝ ↦ a ≤ b] {s dur : V → ℝ} {C1 : ℝ}
    (hdur : ∀ i : V, 0 < dur i) (hbd : ∀ i j : V, s j + dur j ≤ s i + C1) :
    let u : V → V → ℕ := fun i j ↦ if s i < s j then 0 else 1
    let w : V → V → ℕ := fun i j ↦ if s j + dur j ≤ s i then 0 else 1
    let x : V → V → ℕ := fun i j ↦ if s j ≤ s i ∧ s i < s j + dur j then 1 else 0
    (∀ i j, s i < s j + C1 * (u i j : ℝ)) ∧ (∀ i j, s j ≤ s i + C1 * (1 - (u i j : ℝ))) ∧
    (∀ i j, s i < s j + dur j + C1 * (1 - (w i j : ℝ))) ∧
    (∀ i j, s j + dur j ≤ s i + C1 * (w i j : ℝ)) ∧
    (∀ i j, u i j + w i j ≤ 1 + x i j) ∧ (∀ i j, 2 * x i j ≤ u i j + w i j) ∧
    (∀ i j, (u i j = 0 ∨ u i j = 1) ∧ (w i j = 0 ∨ w i j = 1) ∧ (x i j = 0 ∨ x i j = 1)) := by
  intro u w x
  have hsep : ∀ i j, s i < s j + C1 ∧ s j ≤ s i + C1 ∧ s i < s j + dur j + C1 := fun i j ↦
    ⟨by linarith [hdur i, hbd j i], by linarith [hdur j, hbd i j],
     by linarith [hdur i, hdur j, hbd j i]⟩
  refine ⟨fun i j ↦ ?_, fun i j ↦ ?_, fun i j ↦ ?_, fun i j ↦ ?_,
    fun i j ↦ ?_, fun i j ↦ ?_, fun i j ↦ ⟨?_, ?_, ?_⟩⟩
  · dsimp only [u]; split_ifs with h <;> simp [(hsep i j).1, h]
  · dsimp only [u]; split_ifs with h
    · simp [(hsep i j).2.1]
    · simp [not_lt.mp h]
  · dsimp only [w]; split_ifs with h
    · simp [(hsep i j).2.2]
    · simp [not_le.mp h]
  · dsimp only [w]; split_ifs with h <;> simp [hbd i j, h]
  · dsimp only [u, w, x]
    by_cases h1 : s i < s j <;> by_cases h2 : s j + dur j ≤ s i
    · simp [h1, h2]
    · simp [h1, h2]
    · simp [h1, h2]
    · simp [h1, h2, not_lt.mp h1, not_le.mp h2]
  · dsimp only [u, w, x]
    by_cases h1 : s i < s j <;> by_cases h2 : s j + dur j ≤ s i
    · have hnot1 : ¬ s j ≤ s i := not_le.mpr h1
      simp [h1, h2, hnot1]
    · have hnot1 : ¬ s j ≤ s i := not_le.mpr h1
      simp [h1, h2, hnot1]
    · have hnot2 : ¬ s i < s j + dur j := not_lt.mpr h2
      simp [h1, h2, hnot2]
    · simp [h1, h2, not_lt.mp h1, not_le.mp h2]
  · dsimp only [u]; split_ifs <;> simp
  · dsimp only [w]; split_ifs <;> simp
  · dsimp only [x]; split_ifs <;> simp

private lemma uwx_eq_of_milp [DecidableRel fun a b : ℝ ↦ a < b]
    [DecidableRel fun a b : ℝ ↦ a ≤ b] {s dur : V → ℝ} {C1 : ℝ} {u w x : V → V → ℕ}
    (hu_lt : ∀ i j, s i < s j + C1 * (u i j : ℝ))
    (hu_le : ∀ i j, s j ≤ s i + C1 * (1 - (u i j : ℝ)))
    (hw_lt : ∀ i j, s i < s j + dur j + C1 * (1 - (w i j : ℝ)))
    (hw_le : ∀ i j, s j + dur j ≤ s i + C1 * (w i j : ℝ))
    (huw_le : ∀ i j, u i j + w i j ≤ 1 + x i j) (huw_ge : ∀ i j, 2 * x i j ≤ u i j + w i j)
    (hbin : ∀ i j, (u i j = 0 ∨ u i j = 1) ∧ (w i j = 0 ∨ w i j = 1) ∧ (x i j = 0 ∨ x i j = 1)) :
    (∀ i j, (if s i < s j then 0 else 1) = u i j) ∧
    (∀ i j, (if s j + dur j ≤ s i then 0 else 1) = w i j) ∧
    (∀ i j, (if s j ≤ s i ∧ s i < s j + dur j then 1 else 0) = x i j) := by
  have hu : ∀ i j, (if s i < s j then 0 else 1) = u i j := fun i j ↦ by
    split_ifs with h
    · exact ((hbin i j).1.resolve_right fun h1 ↦ by
        have := hu_le i j; rw [h1] at this; simp at this; linarith).symm
    · exact ((hbin i j).1.resolve_left fun h0 ↦ by
        have := hu_lt i j; rw [h0] at this; simp at this; linarith).symm
  have hw : ∀ i j, (if s j + dur j ≤ s i then 0 else 1) = w i j := fun i j ↦ by
    split_ifs with h
    · exact ((hbin i j).2.1.resolve_right fun h1 ↦ by
        have := hw_lt i j; rw [h1] at this; simp at this; linarith).symm
    · exact ((hbin i j).2.1.resolve_left fun h0 ↦ by
        have := hw_le i j; rw [h0] at this; simp at this; linarith).symm
  refine ⟨hu, hw, fun i j ↦ ?_⟩
  have hui := hu i j; have hwi := hw i j
  have hle := huw_le i j; have hge := huw_ge i j
  rcases (hbin i j).2.2 with hx0 | hx1
  · rw [hx0] at hle hge ⊢
    by_cases h1 : s i < s j <;> by_cases h2 : s j + dur j ≤ s i
    · have hnot1 : ¬ s j ≤ s i := not_le.mpr h1
      simp [hnot1]
    · have hnot1 : ¬ s j ≤ s i := not_le.mpr h1
      simp [hnot1]
    · have hnot2 : ¬ s i < s j + dur j := not_lt.mpr h2
      simp [hnot2]
    · rw [ite_eq_right_iff.mpr fun h ↦ (h1 h).elim] at hui
      rw [ite_eq_right_iff.mpr fun h ↦ (h2 h).elim] at hwi
      rcases (hbin i j).1 with h0 | h1_u <;> rcases (hbin i j).2.1 with h0' | h1_w <;> omega
  · rw [hx1] at hle hge ⊢
    by_cases h1 : s i < s j
    · rw [ite_eq_left_iff.mpr fun h ↦ (h h1).elim] at hui
      rcases (hbin i j).2.1 with h0' | h1_w <;> omega
    · by_cases h2 : s j + dur j ≤ s i
      · rw [ite_eq_left_iff.mpr fun h ↦ (h h2).elim] at hwi
        rcases (hbin i j).1 with h0 | h1_u <;> omega
      · simp [not_lt.mp h1, not_le.mp h2]

private lemma eq_ite_one_and {P Q : Prop} [Decidable P] [Decidable Q] {a b y : ℕ}
    (ha : (if P then 1 else 0) = a) (hb : (if Q then 1 else 0) = b)
    (hle : 2 * y ≤ a + b) (hge : a + b ≤ 1 + y) (hy : y = 0 ∨ y = 1) :
    (if P ∧ Q then 1 else 0) = y := by
  rcases hy with rfl | rfl <;> by_cases hP : P <;> by_cases hQ : Q <;>
    simp [hP, hQ] at ha hb ⊢ <;> omega

private lemma horizon_bound_of_w_constraints {s dur : V → ℝ} {C1 : ℝ} {w : V → V → ℕ}
    (hdur : ∀ v : V, 0 < dur v) (hw_le : ∀ i j : V, s j + dur j ≤ s i + C1 * (w i j : ℝ))
    (hw_bin : ∀ i j : V, w i j = 0 ∨ w i j = 1) (i j : V) :
    s j + dur j ≤ s i + C1 := by
  have hC1_pos : 0 < C1 := by
    rcases hw_bin j j with hj0 | hj1
    · have h := hw_le j j; rw [hj0] at h; simp only [Nat.cast_zero, mul_zero, add_zero] at h
      linarith [hdur j]
    · have h := hw_le j j; rw [hj1] at h; simp only [Nat.cast_one, mul_one] at h
      linarith [hdur j]
  rcases hw_bin i j with hw0 | hw1
  · have h := hw_le i j; rw [hw0] at h; simp only [Nat.cast_zero, mul_zero, add_zero] at h
    linarith
  · simpa [hw1] using hw_le i j

end SharedBoundedHorizonAndHelpers

section HomogeneousMILP

variable {V : Type*} {r : ℕ}

/-- Explicit big-`M` horizon constant `∑ i, baseTime i` for the homogeneous MILP formulation. -/
@[expose] noncomputable def homogeneousUpperC1 [Fintype V] (P : Problem V Unit r) : ℝ :=
  ∑ i : V, P.baseTime i

lemma homogeneousUpperC1_def [Fintype V] (P : Problem V Unit r) :
    homogeneousUpperC1 P = ∑ i : V, P.baseTime i := rfl

/-- On a well-formed homogeneous instance, `homogeneousUpperC1 P` is nonnegative. -/
theorem homogeneousUpperC1_nonneg [Fintype V] {P : Problem V Unit r} (hP : P.IsWellFormed) :
    0 ≤ homogeneousUpperC1 P :=
  Finset.sum_nonneg fun i _ ↦ (hP.baseTime_pos i).le

/-- On a well-formed homogeneous instance with at least one task, `homogeneousUpperC1 P` is
strictly positive. -/
theorem homogeneousUpperC1_pos [Fintype V] [Nonempty V] {P : Problem V Unit r}
    (hP : P.IsWellFormed) : 0 < homogeneousUpperC1 P :=
  Finset.sum_pos (fun i _ ↦ hP.baseTime_pos i) Finset.univ_nonempty

/-- Decision variables of the homogeneous MILP formulation for task set `V`. -/
@[ext] structure HomogeneousMILP (V : Type*) where
  /-- Continuous start time `s_i` of each task. -/
  s : V → ℝ
  /-- Continuous makespan upper-bound variable `t_max`. -/
  tmax : ℝ
  /-- Binary precedence indicator `u_{ij}` (`0` when `s_i < s_j`, `1` when `s_j ≤ s_i`). -/
  u : V → V → ℕ
  /-- Binary completion indicator `w_{ij}` (`0` when `s_j + t_j ≤ s_i`, `1` otherwise). -/
  w : V → V → ℕ
  /-- Binary overlap indicator `x_{ij}` (`1` iff task `j` is active when task `i` starts). -/
  x : V → V → ℕ

/-- Feasibility predicate for the homogeneous MILP formulation with big-`M` constant `C1`. -/
@[expose] def IsHomogeneousMILPFeasible [Fintype V] [DecidableEq V] (P : Problem V Unit r)
    (C1 : ℝ) (z : HomogeneousMILP V) : Prop :=
  (∀ i : V, z.s i + P.baseTime i ≤ z.tmax) ∧
    (∀ i j : V, P.dag.Adj i j → z.s i + P.baseTime i ≤ z.s j) ∧
    (∀ i j : V, z.s i < z.s j + C1 * (z.u i j : ℝ)) ∧
    (∀ i j : V, z.s j ≤ z.s i + C1 * (1 - (z.u i j : ℝ))) ∧
    (∀ i j : V, z.s i < z.s j + P.baseTime j + C1 * (1 - (z.w i j : ℝ))) ∧
    (∀ i j : V, z.s j + P.baseTime j ≤ z.s i + C1 * (z.w i j : ℝ)) ∧
    (∀ i j : V, z.u i j + z.w i j ≤ 1 + z.x i j) ∧
    (∀ i j : V, 2 * z.x i j ≤ z.u i j + z.w i j) ∧ (∀ (i : V) (l : Fin r),
      P.demand i l + ∑ j ∈ Finset.univ.erase i, (z.x i j : ℝ) * P.demand j l ≤ P.capacity () l) ∧
    (∀ i : V, 0 ≤ z.s i) ∧ 0 ≤ z.tmax ∧ (∀ i j : V, (z.u i j = 0 ∨ z.u i j = 1) ∧
      (z.w i j = 0 ∨ z.w i j = 1) ∧ (z.x i j = 0 ∨ z.x i j = 1))

lemma isHomogeneousMILPFeasible_def [Fintype V] [DecidableEq V] (P : Problem V Unit r)
    (C1 : ℝ) (z : HomogeneousMILP V) :
    IsHomogeneousMILPFeasible P C1 z = ((∀ i : V, z.s i + P.baseTime i ≤ z.tmax) ∧
      (∀ i j : V, P.dag.Adj i j → z.s i + P.baseTime i ≤ z.s j) ∧
      (∀ i j : V, z.s i < z.s j + C1 * (z.u i j : ℝ)) ∧
      (∀ i j : V, z.s j ≤ z.s i + C1 * (1 - (z.u i j : ℝ))) ∧
      (∀ i j : V, z.s i < z.s j + P.baseTime j + C1 * (1 - (z.w i j : ℝ))) ∧
      (∀ i j : V, z.s j + P.baseTime j ≤ z.s i + C1 * (z.w i j : ℝ)) ∧
      (∀ i j : V, z.u i j + z.w i j ≤ 1 + z.x i j) ∧
      (∀ i j : V, 2 * z.x i j ≤ z.u i j + z.w i j) ∧ (∀ (i : V) (l : Fin r),
        P.demand i l + ∑ j ∈ Finset.univ.erase i, (z.x i j : ℝ) * P.demand j l ≤ P.capacity () l) ∧
      (∀ i : V, 0 ≤ z.s i) ∧ 0 ≤ z.tmax ∧ (∀ i j : V, (z.u i j = 0 ∨ z.u i j = 1) ∧
        (z.w i j = 0 ∨ z.w i j = 1) ∧ (z.x i j = 0 ∨ z.x i j = 1))) := rfl

@[simp, grind =] theorem isHomogeneousMILPFeasible_iff [Fintype V] [DecidableEq V]
    {P : Problem V Unit r} {C1 : ℝ} {z : HomogeneousMILP V} :
    IsHomogeneousMILPFeasible P C1 z ↔ (∀ i : V, z.s i + P.baseTime i ≤ z.tmax) ∧
      (∀ i j : V, P.dag.Adj i j → z.s i + P.baseTime i ≤ z.s j) ∧
      (∀ i j : V, z.s i < z.s j + C1 * (z.u i j : ℝ)) ∧
      (∀ i j : V, z.s j ≤ z.s i + C1 * (1 - (z.u i j : ℝ))) ∧
      (∀ i j : V, z.s i < z.s j + P.baseTime j + C1 * (1 - (z.w i j : ℝ))) ∧
      (∀ i j : V, z.s j + P.baseTime j ≤ z.s i + C1 * (z.w i j : ℝ)) ∧
      (∀ i j : V, z.u i j + z.w i j ≤ 1 + z.x i j) ∧
      (∀ i j : V, 2 * z.x i j ≤ z.u i j + z.w i j) ∧ (∀ (i : V) (l : Fin r),
        P.demand i l + ∑ j ∈ Finset.univ.erase i, (z.x i j : ℝ) * P.demand j l ≤ P.capacity () l) ∧
      (∀ i : V, 0 ≤ z.s i) ∧ 0 ≤ z.tmax ∧ (∀ i j : V, (z.u i j = 0 ∨ z.u i j = 1) ∧
        (z.w i j = 0 ∨ z.w i j = 1) ∧ (z.x i j = 0 ∨ z.x i j = 1)) := .rfl

/-- Every feasible solution of the homogeneous MILP induces a feasible schedule on the single
resource pool `()` whose makespan is at most `z.tmax`. -/
theorem homogeneousMILP_to_feasibleSchedule [Fintype V] [DecidableEq V] {P : Problem V Unit r}
    {C1 : ℝ} {z : HomogeneousMILP V} (hP : P.IsWellFormed)
    (hcompat : ∀ v : V, P.compat v () = 1) (hz : IsHomogeneousMILPFeasible P C1 z) :
    IsFeasibleSchedule P ⟨z.s, fun _ ↦ ()⟩ ∧ makespan P ⟨z.s, fun _ ↦ ()⟩ ≤ z.tmax := by
  obtain ⟨htmax, hprec, hu_lt, _, _, hw_le, huw_le, _, hcap, hs_nonneg, htmax_nonneg, hbin⟩ := hz
  let x : Schedule V Unit := ⟨z.s, fun _ ↦ ()⟩
  have hend_eq : ∀ v : V, x.endTime P v = z.s v + P.baseTime v := fun v ↦ by
    rw [Schedule.endTime_def, Problem.actualTime_def]; simp [x, hcompat v]
  refine ⟨⟨fun u v hadj ↦ ?_, fun τ _ c l ↦ ?_, fun v ↦ ?_, hs_nonneg⟩, ?_⟩
  · rw [hend_eq u]; exact hprec u v hadj
  · cases c; rcases (runningTasks P x τ ()).eq_empty_or_nonempty with hemp | hne
    · rw [hemp, Finset.sum_empty]; exact hP.capacity_nonneg () l
    · obtain ⟨i, hi, hmax⟩ := exists_max_on_finset (runningTasks P x τ ()) hne z.s
      have hi_mem := (mem_runningTasks P x τ () i).mp hi
      have hx_one : ∀ j ∈ (runningTasks P x τ ()).erase i, z.x i j = 1 := fun j hj ↦ by
        have hj_mem := (mem_runningTasks P x τ () j).mp (Finset.mem_of_mem_erase hj)
        have hsi_ge : z.s j ≤ z.s i := hmax j (Finset.mem_of_mem_erase hj)
        have hsi_lt : z.s i < z.s j + P.baseTime j := by
          have := hj_mem.2.2; rw [hend_eq j] at this; exact hi_mem.2.1.trans_lt this
        exact binary_and_eq_one
          ((hbin i j).1.resolve_left fun h0 ↦ by
            have := hu_lt i j; rw [h0] at this; simp at this; linarith)
          ((hbin i j).2.1.resolve_left fun h0 ↦ by
            have := hw_le i j; rw [h0] at this; simp at this; linarith)
          (huw_le i j) (hbin i j).2.2
      exact (sum_le_diag_plus_erase hi (fun j ↦ P.demand j l) (fun j ↦ hP.demand_nonneg j l)
        (z.x i) hx_one).trans (hcap i l)
  · simp [hcompat v]
  · by_cases hne : Nonempty V
    · rw [makespan_le_iff]; intro v; rw [hend_eq v]; exact htmax v
    · rw [makespan_def, dite_eq_right hne]; exact htmax_nonneg

/-- Tight bounded-horizon homogeneous MILP feasibility, requiring `z.tmax` to equal the
makespan of `⟨z.s, fun _ ↦ ()⟩`. -/
@[expose] def IsTightHomogeneousMILP [Fintype V] [DecidableEq V] (P : Problem V Unit r) (C1 : ℝ)
    (z : HomogeneousMILP V) : Prop :=
  IsHomogeneousMILPFeasible P C1 z ∧ z.tmax = makespan P ⟨z.s, fun _ ↦ ()⟩

lemma isTightHomogeneousMILP_def [Fintype V] [DecidableEq V] (P : Problem V Unit r) (C1 : ℝ)
    (z : HomogeneousMILP V) :
    IsTightHomogeneousMILP P C1 z =
      (IsHomogeneousMILPFeasible P C1 z ∧ z.tmax = makespan P ⟨z.s, fun _ ↦ ()⟩) := rfl

@[simp, grind =] theorem isTightHomogeneousMILP_iff [Fintype V] [DecidableEq V]
    {P : Problem V Unit r} {C1 : ℝ} {z : HomogeneousMILP V} :
    IsTightHomogeneousMILP P C1 z ↔
      IsHomogeneousMILPFeasible P C1 z ∧ z.tmax = makespan P ⟨z.s, fun _ ↦ ()⟩ := .rfl

/-- Canonical homogeneous MILP variable assignment constructed from a schedule `x`. -/
noncomputable def boundedScheduleToHomogeneousMILP [Fintype V]
    (P : Problem V Unit r) (x : Schedule V Unit) : HomogeneousMILP V := by
  classical
  exact
    { s := x.start, tmax := makespan P x, u := fun i j ↦ if x.start i < x.start j then 0 else 1,
      w := fun i j ↦ if x.endTime P j ≤ x.start i then 0 else 1,
      x := fun i j ↦ if x.start j ≤ x.start i ∧ x.start i < x.endTime P j then 1 else 0 }

lemma boundedScheduleToHomogeneousMILP_def [Fintype V]
    (P : Problem V Unit r) (x : Schedule V Unit) :
    boundedScheduleToHomogeneousMILP P x = (by
      classical
      exact
        { s := x.start, tmax := makespan P x,
          u := fun i j ↦ if x.start i < x.start j then 0 else 1,
          w := fun i j ↦ if x.endTime P j ≤ x.start i then 0 else 1,
          x := fun i j ↦ if x.start j ≤ x.start i ∧ x.start i < x.endTime P j then 1 else 0 }) :=
  by rw [boundedScheduleToHomogeneousMILP]

/-- Every bounded-horizon feasible schedule `x` on a well-formed homogeneous instance maps via
`boundedScheduleToHomogeneousMILP P x` to a tight homogeneous MILP solution. -/
theorem boundedScheduleToHomogeneousMILP_tight [Fintype V] [DecidableEq V]
    {P : Problem V Unit r} {C1 : ℝ} (hP : P.IsWellFormed)
    (hcompat : ∀ v : V, P.compat v () = 1) {x : Schedule V Unit}
    (hx : IsBoundedHorizonSchedule P C1 x) :
    IsTightHomogeneousMILP P C1 (boundedScheduleToHomogeneousMILP P x) := by
  classical
  have hend_eq : ∀ v : V, x.endTime P v = x.start v + P.baseTime v := fun v ↦ by
    rw [Schedule.endTime_def, Problem.actualTime_def]; simp [hcompat v]
  have huwx := uwx_feasible_of_bounded hP.baseTime_pos fun i j ↦ by
    rw [← hend_eq j]; exact hx.2 i j
  have hpool : x.pool = fun _ ↦ () := funext fun _ ↦ Subsingleton.elim _ _
  rw [isTightHomogeneousMILP_iff, isHomogeneousMILPFeasible_iff,
    boundedScheduleToHomogeneousMILP_def]
  refine ⟨?_, congrArg (makespan P) (Schedule.ext rfl hpool.symm)⟩
  simp_rw [hend_eq] at huwx ⊢
  refine ⟨fun i ↦ ?_, fun i j hadj ↦ ?_, huwx.1, huwx.2.1, huwx.2.2.1, huwx.2.2.2.1,
      huwx.2.2.2.2.1, huwx.2.2.2.2.2.1, fun i l ↦ ?_, hx.1.start_nonneg,
      makespan_nonneg hP hx.1, huwx.2.2.2.2.2.2⟩
  · rw [← hend_eq i]; exact endTime_le_makespan P x i
  · rw [← hend_eq i]; exact hx.1.prec hadj
  · have hsum_x :
        ∑ j ∈ Finset.univ.erase i,
          ((if x.start j ≤ x.start i ∧ x.start i < x.start j + P.baseTime j then 1 else 0 : ℕ) :
            ℝ) * P.demand j l =
        ∑ j ∈ (runningTasks P x (x.start i) ()).erase i, P.demand j l := by
      rw [Finset.sum_congr rfl fun j _ ↦ show
        ((if x.start j ≤ x.start i ∧ x.start i < x.start j + P.baseTime j then 1 else 0 : ℕ) :
          ℝ) * P.demand j l =
          if x.start j ≤ x.start i ∧ x.start i < x.endTime P j then P.demand j l else 0 by
            rw [hend_eq j]
            by_cases h : x.start j ≤ x.start i ∧ x.start i < x.start j + P.baseTime j <;>
              simp [h],
        ← Finset.sum_filter]
      congr 1; ext j
      simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true,
        mem_runningTasks, hpool]
      tauto
    have hend_gt : x.start i < x.endTime P i := by rw [hend_eq i]; linarith [hP.baseTime_pos i]
    rw [hsum_x, Finset.add_sum_erase (runningTasks P x (x.start i) ()) (fun j ↦ P.demand j l)
      ((mem_runningTasks P x (x.start i) () i).mpr ⟨rfl, le_rfl, hend_gt⟩)]
    exact hx.1.cap (hx.1.start_nonneg i) () l

/-- Applying `boundedScheduleToHomogeneousMILP P` to `⟨z.s, fun _ ↦ ()⟩` recovers `z` on any
tight homogeneous MILP solution. -/
theorem boundedScheduleToHomogeneousMILP_left_inv [Fintype V] [DecidableEq V]
    {P : Problem V Unit r} {C1 : ℝ} (hcompat : ∀ v : V, P.compat v () = 1)
    {z : HomogeneousMILP V} (hz : IsTightHomogeneousMILP P C1 z) :
    boundedScheduleToHomogeneousMILP P ⟨z.s, fun _ ↦ ()⟩ = z := by
  classical
  obtain ⟨⟨_, _, hu_lt, hu_le, hw_lt, hw_le, huw_le, huw_ge, _, _, _, hbin⟩, htmax⟩ := hz
  have huwx := uwx_eq_of_milp hu_lt hu_le hw_lt hw_le huw_le huw_ge hbin
  have hend_eq : ∀ j : V, ({ start := z.s, pool := fun _ ↦ () } : Schedule V Unit).endTime P j =
      z.s j + P.baseTime j := fun j ↦ by
    rw [Schedule.endTime_def, Problem.actualTime_def]; simp [hcompat j]
  rw [boundedScheduleToHomogeneousMILP_def]
  simp_rw [hend_eq]
  ext
  · rfl
  · exact htmax.symm
  · exact huwx.1 _ _
  · exact huwx.2.1 _ _
  · exact huwx.2.2 _ _

/-- Explicit bijection between tight bounded-horizon homogeneous MILP solutions and
bounded-horizon feasible schedules. -/
noncomputable def homogeneousMILPEquivBoundedSchedule [Fintype V] [DecidableEq V]
    {P : Problem V Unit r} {C1 : ℝ} (hP : P.IsWellFormed)
    (hcompat : ∀ v : V, P.compat v () = 1) :
    {z : HomogeneousMILP V // IsTightHomogeneousMILP P C1 z} ≃
      {x : Schedule V Unit // IsBoundedHorizonSchedule P C1 x} where
  toFun z := ⟨⟨z.1.s, fun _ ↦ ()⟩, by
    obtain ⟨_, _, _, _, _, hw_le, _, _, _, _, _, hbin⟩ := z.2.1
    refine ⟨(homogeneousMILP_to_feasibleSchedule hP hcompat z.2.1).1, fun i j ↦ ?_⟩
    rw [Schedule.endTime_def, Problem.actualTime_def]
    simp only [hcompat j, div_one]
    exact horizon_bound_of_w_constraints hP.baseTime_pos hw_le (fun a b ↦ (hbin a b).2.1) i j⟩
  invFun x := ⟨boundedScheduleToHomogeneousMILP P x.1,
    boundedScheduleToHomogeneousMILP_tight hP hcompat x.2⟩
  left_inv z := Subtype.ext (boundedScheduleToHomogeneousMILP_left_inv hcompat z.2)
  right_inv x := Subtype.ext (Schedule.ext rfl (funext fun _ ↦ Subsingleton.elim _ _))

@[simp, grind =] theorem homogeneousMILPEquivBoundedSchedule_apply [Fintype V] [DecidableEq V]
    {P : Problem V Unit r} {C1 : ℝ} (hP : P.IsWellFormed)
    (hcompat : ∀ v : V, P.compat v () = 1)
    (z : {z : HomogeneousMILP V // IsTightHomogeneousMILP P C1 z}) :
    (homogeneousMILPEquivBoundedSchedule hP hcompat z).1 = ⟨z.1.s, fun _ ↦ ()⟩ := by
  rw [homogeneousMILPEquivBoundedSchedule]; rfl

@[simp, grind =] theorem homogeneousMILPEquivBoundedSchedule_symm_apply [Fintype V]
    [DecidableEq V] {P : Problem V Unit r} {C1 : ℝ} (hP : P.IsWellFormed)
    (hcompat : ∀ v : V, P.compat v () = 1)
    (x : {x : Schedule V Unit // IsBoundedHorizonSchedule P C1 x}) :
    ((homogeneousMILPEquivBoundedSchedule hP hcompat).symm x).1 =
      boundedScheduleToHomogeneousMILP P x.1 := by
  rw [homogeneousMILPEquivBoundedSchedule]; rfl

end HomogeneousMILP

section HeterogeneousMILP

variable {V C : Type*} {r : ℕ}

/-- Reciprocal compatibility coefficient `a_{ik} = min(1 / compat(i, k), C0)` if `compat(i, k) > 0`,
and `C0` otherwise. -/
@[expose] noncomputable def milpCoeffA (P : Problem V C r) (C0 : ℝ) (i : V) (k : C) : ℝ :=
  if 0 < P.compat i k then min (1 / P.compat i k) C0 else C0

lemma milpCoeffA_def (P : Problem V C r) (C0 : ℝ) (i : V) (k : C) :
    milpCoeffA P C0 i k = if 0 < P.compat i k then min (1 / P.compat i k) C0 else C0 := rfl

/-- When `0 < P.compat i k` and `1 / P.compat i k < C0`, `milpCoeffA P C0 i k` equals
`1 / P.compat i k`. -/
theorem milpCoeffA_eq_inv_of_lt {P : Problem V C r} {C0 : ℝ} {i : V} {k : C}
    (hk : 0 < P.compat i k) (hlt : 1 / P.compat i k < C0) :
    milpCoeffA P C0 i k = 1 / P.compat i k := by
  rw [milpCoeffA_def, ite_eq_left_iff.mpr fun h ↦ (h hk).elim, min_eq_left hlt.le]

/-- `milpCoeffA P C0 i k` is always bounded above by `C0`. -/
theorem milpCoeffA_le_C0 (P : Problem V C r) (C0 : ℝ) (i : V) (k : C) :
    milpCoeffA P C0 i k ≤ C0 := by
  rw [milpCoeffA_def]; split_ifs
  · exact min_le_right _ _
  · exact le_rfl

/-- `milpCoeffA P C0 i k` is nonnegative whenever `0 ≤ C0`. -/
theorem milpCoeffA_nonneg {P : Problem V C r} {C0 : ℝ} (hC0 : 0 ≤ C0) (i : V) (k : C) :
    0 ≤ milpCoeffA P C0 i k := by
  rw [milpCoeffA_def]; split_ifs with hk
  · exact le_min (div_nonneg zero_le_one hk.le) hC0
  · exact hC0

/-- Explicit big-`M` compatibility constant `C0`, defined as
`2 * max {1 / compat(i, k) | 0 < compat(i, k)}` when at least one compatible pair exists, and `1`
otherwise. -/
noncomputable def defaultC0 [Fintype V] [Fintype C] (P : Problem V C r) : ℝ := by
  classical
  exact if h : (Finset.univ.filter fun p : V × C ↦ 0 < P.compat p.1 p.2).Nonempty then
    2 * ((Finset.univ.filter fun p : V × C ↦ 0 < P.compat p.1 p.2).image
      fun p : V × C ↦ 1 / P.compat p.1 p.2).max' (Finset.image_nonempty.mpr h)
  else 1

lemma defaultC0_def [Fintype V] [Fintype C] (P : Problem V C r) :
    defaultC0 P = (by
      classical
      exact if h : (Finset.univ.filter fun p : V × C ↦ 0 < P.compat p.1 p.2).Nonempty then
        2 * ((Finset.univ.filter fun p : V × C ↦ 0 < P.compat p.1 p.2).image
          fun p : V × C ↦ 1 / P.compat p.1 p.2).max' (Finset.image_nonempty.mpr h)
      else 1) := by
  rw [defaultC0]

/-- `defaultC0 P` is strictly positive for every instance `P`. -/
theorem defaultC0_pos [Fintype V] [Fintype C] (P : Problem V C r) : 0 < defaultC0 P := by
  classical
  rw [defaultC0_def]
  split_ifs with hne
  · obtain ⟨p, hp⟩ := hne
    have hp_pos : 0 < P.compat p.1 p.2 := (Finset.mem_filter.mp hp).2
    have hle := Finset.le_max' _ _ (Finset.mem_image_of_mem (fun q : V × C ↦ 1 / P.compat q.1 q.2)
      hp)
    linarith [one_div_pos.mpr hp_pos]
  · exact one_pos

/-- For every compatible pair `(i, k)`, `1 / P.compat i k < defaultC0 P`. -/
theorem defaultC0_gt_inv [Fintype V] [Fintype C] (P : Problem V C r) {i : V} {k : C}
    (hk : 0 < P.compat i k) : 1 / P.compat i k < defaultC0 P := by
  classical
  rw [defaultC0_def]
  have hik : (i, k) ∈ Finset.univ.filter (fun p : V × C ↦ 0 < P.compat p.1 p.2) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ (i, k), hk⟩
  have hne : (Finset.univ.filter (fun p : V × C ↦ 0 < P.compat p.1 p.2)).Nonempty := ⟨(i, k), hik⟩
  rw [dite_eq_left hne]
  have hle := Finset.le_max' _ _ (Finset.mem_image_of_mem
    (fun p : V × C ↦ 1 / P.compat p.1 p.2) hik)
  linarith [one_div_pos.mpr hk]

/-- Under `defaultC0 P`, `milpCoeffA` equals `1 / P.compat i k` whenever `0 < P.compat i k`. -/
theorem milpCoeffA_defaultC0_eq_inv [Fintype V] [Fintype C] (P : Problem V C r) {i : V} {k : C}
    (hk : 0 < P.compat i k) : milpCoeffA P (defaultC0 P) i k = 1 / P.compat i k :=
  milpCoeffA_eq_inv_of_lt hk (defaultC0_gt_inv P hk)

/-- Explicit big-`M` horizon constant `C1` for the heterogeneous MILP formulation:
`∑ i, ∑ k, baseTime i * milpCoeffA P C0 i k + ∑ i, ∑ l, demand i l`. -/
@[expose] noncomputable def defaultC1 [Fintype V] [Fintype C] (P : Problem V C r) (C0 : ℝ) : ℝ :=
  (∑ i : V, ∑ k : C, P.baseTime i * milpCoeffA P C0 i k) + ∑ i : V, ∑ l : Fin r, P.demand i l

lemma defaultC1_def [Fintype V] [Fintype C] (P : Problem V C r) (C0 : ℝ) :
    defaultC1 P C0 =
      (∑ i : V, ∑ k : C, P.baseTime i * milpCoeffA P C0 i k) +
        ∑ i : V, ∑ l : Fin r, P.demand i l := rfl

/-- `defaultC1 P C0` is nonnegative whenever `P` is well-formed and `0 ≤ C0`. -/
theorem defaultC1_nonneg [Fintype V] [Fintype C] {P : Problem V C r} {C0 : ℝ}
    (hP : P.IsWellFormed) (hC0 : 0 ≤ C0) : 0 ≤ defaultC1 P C0 :=
  add_nonneg
    (Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun k _ ↦
      mul_nonneg (hP.baseTime_pos i).le (milpCoeffA_nonneg hC0 i k))
    (Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun l _ ↦ hP.demand_nonneg i l)

/-- Every task demand `P.demand i l` is bounded above by `defaultC1 P C0`. -/
theorem demand_le_defaultC1 [Fintype V] [Fintype C] {P : Problem V C r} {C0 : ℝ}
    (hP : P.IsWellFormed) (hC0 : 0 ≤ C0) (i : V) (l : Fin r) :
    P.demand i l ≤ defaultC1 P C0 := by
  have h1 : P.demand i l ≤ ∑ l' : Fin r, P.demand i l' :=
    Finset.single_le_sum (fun l' _ ↦ hP.demand_nonneg i l') (Finset.mem_univ l)
  have h2 : ∑ l' : Fin r, P.demand i l' ≤ ∑ i' : V, ∑ l' : Fin r, P.demand i' l' :=
    Finset.single_le_sum (fun i' _ ↦ Finset.sum_nonneg fun l' _ ↦ hP.demand_nonneg i' l')
      (Finset.mem_univ i)
  have h3 : 0 ≤ ∑ i' : V, ∑ k : C, P.baseTime i' * milpCoeffA P C0 i' k :=
    Finset.sum_nonneg fun i' _ ↦ Finset.sum_nonneg fun k _ ↦
      mul_nonneg (hP.baseTime_pos i').le (milpCoeffA_nonneg hC0 i' k)
  rw [defaultC1_def]; linarith

/-- On a well-formed instance with nonempty tasks and pools and `0 < C0`, `defaultC1 P C0 > 0`. -/
theorem defaultC1_pos [Fintype V] [Fintype C] [Nonempty V] [Nonempty C] {P : Problem V C r}
    {C0 : ℝ} (hP : P.IsWellFormed) (hC0 : 0 < C0) : 0 < defaultC1 P C0 := by
  have hcoeff_pos : ∀ i k, 0 < milpCoeffA P C0 i k := fun i k ↦ by
    rw [milpCoeffA_def]; split_ifs with hk
    · exact lt_min (one_div_pos.mpr hk) hC0
    · exact hC0
  have hterm : 0 < ∑ i : V, ∑ k : C, P.baseTime i * milpCoeffA P C0 i k :=
    Finset.sum_pos
      (fun i _ ↦ Finset.sum_pos (fun k _ ↦ mul_pos (hP.baseTime_pos i) (hcoeff_pos i k))
        Finset.univ_nonempty)
      Finset.univ_nonempty
  have hdem : 0 ≤ ∑ i : V, ∑ l : Fin r, P.demand i l :=
    Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun l _ ↦ hP.demand_nonneg i l
  rw [defaultC1_def]; linarith

/-- Decision variables of the heterogeneous MILP formulation for task set `V` and pool set `C`. -/
@[ext] structure HeterogeneousMILP (V C : Type*) where
  /-- Continuous start time `s_i` of each task. -/
  s : V → ℝ
  /-- Continuous makespan upper-bound variable `t_max`. -/
  tmax : ℝ
  /-- Binary precedence indicator `u_{ij}` (`0` when `s_i < s_j`, `1` when `s_j ≤ s_i`). -/
  u : V → V → ℕ
  /-- Binary completion indicator `w_{ij}` (`0` when `s_j + t_act(j) ≤ s_i`, `1` otherwise). -/
  w : V → V → ℕ
  /-- Binary overlap indicator `x_{ij}` (`1` iff task `j` is active when task `i` starts). -/
  x : V → V → ℕ
  /-- Binary pool-specific overlap indicator `y_{ijk}` (`1` iff `x_{ij} = 1` and `v_j^k = 1`). -/
  y : V → V → C → ℕ
  /-- Binary pool-assignment indicator `v_i^k` (`1` iff task `i` is assigned to pool `k`). -/
  v : V → C → ℕ

/-- Feasibility predicate for the heterogeneous MILP formulation with big-`M` constants `C0` and
`C1`. -/
@[expose] def IsHeterogeneousMILPFeasible [Fintype V] [DecidableEq V] [Fintype C]
    (P : Problem V C r) (C0 C1 : ℝ) (z : HeterogeneousMILP V C) : Prop :=
  (∀ i : V, z.s i + P.baseTime i * ∑ k : C, (z.v i k : ℝ) * milpCoeffA P C0 i k ≤ z.tmax) ∧
    (∀ i j : V, P.dag.Adj i j →
      z.s i + P.baseTime i * ∑ k : C, (z.v i k : ℝ) * milpCoeffA P C0 i k ≤ z.s j) ∧
    (∀ i j : V, z.s i < z.s j + C1 * (z.u i j : ℝ)) ∧
    (∀ i j : V, z.s j ≤ z.s i + C1 * (1 - (z.u i j : ℝ))) ∧
    (∀ i j : V, z.s i < z.s j + P.baseTime j * ∑ k : C, (z.v j k : ℝ) * milpCoeffA P C0 j k +
      C1 * (1 - (z.w i j : ℝ))) ∧
    (∀ i j : V, z.s j + P.baseTime j * ∑ k : C, (z.v j k : ℝ) * milpCoeffA P C0 j k ≤
      z.s i + C1 * (z.w i j : ℝ)) ∧
    (∀ i j : V, z.u i j + z.w i j ≤ 1 + z.x i j) ∧ (∀ i j : V, 2 * z.x i j ≤ z.u i j + z.w i j) ∧
    (∀ (i j : V) (k : C), 2 * z.y i j k ≤ z.x i j + z.v j k) ∧
    (∀ (i j : V) (k : C), z.x i j + z.v j k ≤ 1 + z.y i j k) ∧ (∀ i : V, ∑ k : C, z.v i k = 1) ∧
    (∀ (i : V) (k : C), 0 < 1 - (z.v i k : ℝ) + C0 - milpCoeffA P C0 i k) ∧
    (∀ (i : V) (k : C) (l : Fin r),
      P.demand i l + ∑ j ∈ Finset.univ.erase i, (z.y i j k : ℝ) * P.demand j l ≤
        C1 * (1 - (z.v i k : ℝ)) + P.capacity k l) ∧ (∀ i : V, 0 ≤ z.s i) ∧ 0 ≤ z.tmax ∧
    (∀ i j : V, (z.u i j = 0 ∨ z.u i j = 1) ∧ (z.w i j = 0 ∨ z.w i j = 1) ∧
      (z.x i j = 0 ∨ z.x i j = 1)) ∧ (∀ (i j : V) (k : C), z.y i j k = 0 ∨ z.y i j k = 1) ∧
    (∀ (i : V) (k : C), z.v i k = 0 ∨ z.v i k = 1)

lemma isHeterogeneousMILPFeasible_def [Fintype V] [DecidableEq V] [Fintype C]
    (P : Problem V C r) (C0 C1 : ℝ) (z : HeterogeneousMILP V C) :
    IsHeterogeneousMILPFeasible P C0 C1 z =
      ((∀ i : V, z.s i + P.baseTime i * ∑ k : C, (z.v i k : ℝ) * milpCoeffA P C0 i k ≤ z.tmax) ∧
        (∀ i j : V, P.dag.Adj i j →
          z.s i + P.baseTime i * ∑ k : C, (z.v i k : ℝ) * milpCoeffA P C0 i k ≤ z.s j) ∧
        (∀ i j : V, z.s i < z.s j + C1 * (z.u i j : ℝ)) ∧
        (∀ i j : V, z.s j ≤ z.s i + C1 * (1 - (z.u i j : ℝ))) ∧
        (∀ i j : V, z.s i < z.s j + P.baseTime j * ∑ k : C, (z.v j k : ℝ) * milpCoeffA P C0 j k +
          C1 * (1 - (z.w i j : ℝ))) ∧
        (∀ i j : V, z.s j + P.baseTime j * ∑ k : C, (z.v j k : ℝ) * milpCoeffA P C0 j k ≤
          z.s i + C1 * (z.w i j : ℝ)) ∧ (∀ i j : V, z.u i j + z.w i j ≤ 1 + z.x i j) ∧
        (∀ i j : V, 2 * z.x i j ≤ z.u i j + z.w i j) ∧
        (∀ (i j : V) (k : C), 2 * z.y i j k ≤ z.x i j + z.v j k) ∧
        (∀ (i j : V) (k : C), z.x i j + z.v j k ≤ 1 + z.y i j k) ∧
        (∀ i : V, ∑ k : C, z.v i k = 1) ∧
        (∀ (i : V) (k : C), 0 < 1 - (z.v i k : ℝ) + C0 - milpCoeffA P C0 i k) ∧
        (∀ (i : V) (k : C) (l : Fin r),
          P.demand i l + ∑ j ∈ Finset.univ.erase i, (z.y i j k : ℝ) * P.demand j l ≤
            C1 * (1 - (z.v i k : ℝ)) + P.capacity k l) ∧ (∀ i : V, 0 ≤ z.s i) ∧ 0 ≤ z.tmax ∧
        (∀ i j : V, (z.u i j = 0 ∨ z.u i j = 1) ∧ (z.w i j = 0 ∨ z.w i j = 1) ∧
          (z.x i j = 0 ∨ z.x i j = 1)) ∧ (∀ (i j : V) (k : C), z.y i j k = 0 ∨ z.y i j k = 1) ∧
        (∀ (i : V) (k : C), z.v i k = 0 ∨ z.v i k = 1)) := rfl

@[simp, grind =] theorem isHeterogeneousMILPFeasible_iff [Fintype V] [DecidableEq V] [Fintype C]
    {P : Problem V C r} {C0 C1 : ℝ} {z : HeterogeneousMILP V C} :
    IsHeterogeneousMILPFeasible P C0 C1 z ↔
      (∀ i : V, z.s i + P.baseTime i * ∑ k : C, (z.v i k : ℝ) * milpCoeffA P C0 i k ≤ z.tmax) ∧
        (∀ i j : V, P.dag.Adj i j →
          z.s i + P.baseTime i * ∑ k : C, (z.v i k : ℝ) * milpCoeffA P C0 i k ≤ z.s j) ∧
        (∀ i j : V, z.s i < z.s j + C1 * (z.u i j : ℝ)) ∧
        (∀ i j : V, z.s j ≤ z.s i + C1 * (1 - (z.u i j : ℝ))) ∧
        (∀ i j : V, z.s i < z.s j + P.baseTime j * ∑ k : C, (z.v j k : ℝ) * milpCoeffA P C0 j k +
          C1 * (1 - (z.w i j : ℝ))) ∧
        (∀ i j : V, z.s j + P.baseTime j * ∑ k : C, (z.v j k : ℝ) * milpCoeffA P C0 j k ≤
          z.s i + C1 * (z.w i j : ℝ)) ∧ (∀ i j : V, z.u i j + z.w i j ≤ 1 + z.x i j) ∧
        (∀ i j : V, 2 * z.x i j ≤ z.u i j + z.w i j) ∧
        (∀ (i j : V) (k : C), 2 * z.y i j k ≤ z.x i j + z.v j k) ∧
        (∀ (i j : V) (k : C), z.x i j + z.v j k ≤ 1 + z.y i j k) ∧
        (∀ i : V, ∑ k : C, z.v i k = 1) ∧
        (∀ (i : V) (k : C), 0 < 1 - (z.v i k : ℝ) + C0 - milpCoeffA P C0 i k) ∧
        (∀ (i : V) (k : C) (l : Fin r),
          P.demand i l + ∑ j ∈ Finset.univ.erase i, (z.y i j k : ℝ) * P.demand j l ≤
            C1 * (1 - (z.v i k : ℝ)) + P.capacity k l) ∧ (∀ i : V, 0 ≤ z.s i) ∧ 0 ≤ z.tmax ∧
        (∀ i j : V, (z.u i j = 0 ∨ z.u i j = 1) ∧ (z.w i j = 0 ∨ z.w i j = 1) ∧
          (z.x i j = 0 ∨ z.x i j = 1)) ∧ (∀ (i j : V) (k : C), z.y i j k = 0 ∨ z.y i j k = 1) ∧
        (∀ (i : V) (k : C), z.v i k = 0 ∨ z.v i k = 1) := .rfl

/-- Pool assignment extracted from heterogeneous MILP binary indicators `z.v`, defaulting to
`defaultPool` if no pool has `z.v i k = 1`. -/
noncomputable def milpPool (z : HeterogeneousMILP V C) (defaultPool : C) (i : V) : C :=
  by classical exact if h : ∃ k : C, z.v i k = 1 then Classical.choose h else defaultPool

lemma milpPool_def (z : HeterogeneousMILP V C) (defaultPool : C) (i : V) :
    milpPool z defaultPool i =
      (by classical exact if h : ∃ k : C, z.v i k = 1 then Classical.choose h else defaultPool) :=
  by rw [milpPool]

private lemma milpPool_spec [Fintype C] {z : HeterogeneousMILP V C} (defaultPool : C) {i : V}
    (hsum : ∑ k : C, z.v i k = 1) (hbin : ∀ k : C, z.v i k = 0 ∨ z.v i k = 1) :
    z.v i (milpPool z defaultPool i) = 1 ∧
      ∀ k : C, z.v i k = 1 ↔ k = milpPool z defaultPool i := by
  classical
  have hex : ∃ k : C, z.v i k = 1 := by
    by_contra hno; push Not at hno; simp [fun k ↦ (hbin k).resolve_right (hno k)] at hsum
  have h1 : z.v i (milpPool z defaultPool i) = 1 := by
    rw [milpPool_def, dite_eq_left hex]; exact Classical.choose_spec hex
  refine ⟨h1, fun k ↦ ⟨fun hk ↦ ?_, fun heq ↦ heq ▸ h1⟩⟩
  by_contra hne
  have hle : ∑ k' ∈ ({k, milpPool z defaultPool i} : Finset C), z.v i k' ≤
      ∑ k' : C, z.v i k' := Finset.sum_le_sum_of_subset (Finset.subset_univ _)
  rw [Finset.sum_pair hne, hk, h1, hsum] at hle; omega

/-- Schedule `⟨z.s, milpPool z defaultPool⟩` induced by heterogeneous MILP variables `z`. -/
@[expose] noncomputable def milpToSchedule (z : HeterogeneousMILP V C) (defaultPool : C) :
    Schedule V C :=
  ⟨z.s, milpPool z defaultPool⟩

lemma milpToSchedule_def (z : HeterogeneousMILP V C) (defaultPool : C) :
    milpToSchedule z defaultPool = ⟨z.s, milpPool z defaultPool⟩ := rfl

@[simp, grind =] theorem milpToSchedule_start (z : HeterogeneousMILP V C) (defaultPool : C) :
    (milpToSchedule z defaultPool).start = z.s := rfl

@[simp, grind =] theorem milpToSchedule_pool (z : HeterogeneousMILP V C) (defaultPool : C) :
    (milpToSchedule z defaultPool).pool = milpPool z defaultPool := rfl

private lemma milp_actualTime_eq [Fintype C] {P : Problem V C r} {C0 : ℝ}
    {z : HeterogeneousMILP V C} (defaultPool : C)
    (hC0 : ∀ (i : V) (k : C), 0 < P.compat i k → 1 / P.compat i k < C0)
    (hv_sum : ∀ i : V, ∑ k : C, z.v i k = 1)
    (hcompat_ineq : ∀ (i : V) (k : C), 0 < 1 - (z.v i k : ℝ) + C0 - milpCoeffA P C0 i k)
    (hv_bin : ∀ (i : V) (k : C), z.v i k = 0 ∨ z.v i k = 1) (i : V) :
    0 < P.compat i (milpPool z defaultPool i) ∧
      P.baseTime i * ∑ k : C, (z.v i k : ℝ) * milpCoeffA P C0 i k =
        P.actualTime i (milpPool z defaultPool i) := by
  classical
  obtain ⟨hv1, hv_iff⟩ := milpPool_spec defaultPool (hv_sum i) (hv_bin i)
  have hcomp_pos : 0 < P.compat i (milpPool z defaultPool i) := by
    by_contra hnot
    have ha : milpCoeffA P C0 i (milpPool z defaultPool i) = C0 := by
      rw [milpCoeffA_def, ite_eq_right_iff.mpr fun h ↦ (hnot h).elim]
    have hlt := hcompat_ineq i (milpPool z defaultPool i)
    rw [hv1, ha] at hlt; simp only [Nat.cast_one] at hlt; linarith
  have hsum_eq : ∑ k : C, (z.v i k : ℝ) * milpCoeffA P C0 i k =
      1 / P.compat i (milpPool z defaultPool i) := by
    rw [Finset.sum_eq_single (milpPool z defaultPool i)]
    · rw [hv1, milpCoeffA_eq_inv_of_lt hcomp_pos (hC0 i _ hcomp_pos)]; simp
    · intro k _ hne; simp [(hv_bin i k).resolve_right (fun hk1 ↦ hne ((hv_iff k).mp hk1))]
    · intro hnot; exact (hnot (Finset.mem_univ _)).elim
  exact ⟨hcomp_pos, by rw [hsum_eq, Problem.actualTime_def, ← div_eq_mul_one_div]⟩

/-- Every feasible solution of the heterogeneous MILP induces a feasible schedule whose makespan
is at most `z.tmax`. -/
theorem milpToSchedule_feasible [Fintype V] [DecidableEq V] [Fintype C] [DecidableEq C]
    {P : Problem V C r} {C0 C1 : ℝ} {z : HeterogeneousMILP V C} (defaultPool : C)
    (hP : P.IsWellFormed) (hC0 : ∀ (i : V) (k : C), 0 < P.compat i k → 1 / P.compat i k < C0)
    (hz : IsHeterogeneousMILPFeasible P C0 C1 z) :
    IsFeasibleSchedule P (milpToSchedule z defaultPool) ∧
      makespan P (milpToSchedule z defaultPool) ≤ z.tmax := by
  obtain ⟨htmax, hprec, hu_lt, _, _, hw_le, huw_le, _, _, hy_ge, hv_sum, hcompat_ineq, hcap,
    hs_nonneg, htmax_nonneg, hbin, hy_bin, hv_bin⟩ := hz
  let x := milpToSchedule z defaultPool
  have hact := milp_actualTime_eq defaultPool hC0 hv_sum hcompat_ineq hv_bin
  have hend_eq : ∀ i : V, x.endTime P i =
      z.s i + P.baseTime i * ∑ k : C, (z.v i k : ℝ) * milpCoeffA P C0 i k := fun i ↦ by
    rw [Schedule.endTime_def, milpToSchedule_start, milpToSchedule_pool, (hact i).2]
  refine ⟨⟨fun u v hadj ↦ ?_, fun τ _ c l ↦ ?_, fun v ↦ (hact v).1, hs_nonneg⟩, ?_⟩
  · rw [hend_eq u]; exact hprec u v hadj
  · rcases (runningTasks P x τ c).eq_empty_or_nonempty with hemp | hne
    · rw [hemp, Finset.sum_empty]; exact hP.capacity_nonneg c l
    · obtain ⟨i, hi, hmax⟩ := exists_max_on_finset (runningTasks P x τ c) hne z.s
      have hi_mem := (mem_runningTasks P x τ c i).mp hi
      have hvi1 : z.v i c = 1 :=
        hi_mem.1 ▸ (milpPool_spec defaultPool (hv_sum i) (hv_bin i)).1
      have hy_one : ∀ j ∈ (runningTasks P x τ c).erase i, z.y i j c = 1 := fun j hj ↦ by
        have hj_mem := (mem_runningTasks P x τ c j).mp (Finset.mem_of_mem_erase hj)
        have hsi_ge : z.s j ≤ z.s i := hmax j (Finset.mem_of_mem_erase hj)
        have hsi_lt : z.s i < z.s j +
            P.baseTime j * ∑ k : C, (z.v j k : ℝ) * milpCoeffA P C0 j k := by
          have := hj_mem.2.2; rw [hend_eq j] at this; exact hi_mem.2.1.trans_lt this
        have hx1 : z.x i j = 1 := binary_and_eq_one
          ((hbin i j).1.resolve_left fun h0 ↦ by
            have := hu_lt i j; rw [h0] at this; simp at this; linarith)
          ((hbin i j).2.1.resolve_left fun h0 ↦ by
            have := hw_le i j; rw [h0] at this; simp at this; linarith)
          (huw_le i j) (hbin i j).2.2
        have hvj1 : z.v j c = 1 :=
          hj_mem.1 ▸ (milpPool_spec defaultPool (hv_sum j) (hv_bin j)).1
        exact binary_and_eq_one hx1 hvj1 (hy_ge i j c) (hy_bin i j c)
      have hcap_i := hcap i c l; rw [hvi1] at hcap_i
      simp only [Nat.cast_one, sub_self, mul_zero, zero_add] at hcap_i
      exact (sum_le_diag_plus_erase hi (fun j ↦ P.demand j l) (fun j ↦ hP.demand_nonneg j l)
        (fun j ↦ z.y i j c) hy_one).trans hcap_i
  · by_cases hne : Nonempty V
    · rw [makespan_le_iff]; exact fun v ↦ (hend_eq v).trans_le (htmax v)
    · rw [makespan_def, dite_eq_right hne]; exact htmax_nonneg

/-- Tight bounded-horizon heterogeneous MILP feasibility, requiring `z.tmax` to equal the
makespan of `milpToSchedule z defaultPool`. -/
@[expose] def IsTightBoundedMILP [Fintype V] [DecidableEq V] [Fintype C]
    (P : Problem V C r) (C0 C1 : ℝ) (defaultPool : C)
    (z : HeterogeneousMILP V C) : Prop :=
  IsHeterogeneousMILPFeasible P C0 C1 z ∧ z.tmax = makespan P (milpToSchedule z defaultPool)

lemma isTightBoundedMILP_def [Fintype V] [DecidableEq V] [Fintype C]
    (P : Problem V C r) (C0 C1 : ℝ) (defaultPool : C) (z : HeterogeneousMILP V C) :
    IsTightBoundedMILP P C0 C1 defaultPool z = (IsHeterogeneousMILPFeasible P C0 C1 z ∧
      z.tmax = makespan P (milpToSchedule z defaultPool)) := rfl

@[simp, grind =] theorem isTightBoundedMILP_iff [Fintype V] [DecidableEq V] [Fintype C]
    {P : Problem V C r} {C0 C1 : ℝ} {defaultPool : C} {z : HeterogeneousMILP V C} :
    IsTightBoundedMILP P C0 C1 defaultPool z ↔ IsHeterogeneousMILPFeasible P C0 C1 z ∧
      z.tmax = makespan P (milpToSchedule z defaultPool) := .rfl

/-- Canonical heterogeneous MILP variable assignment constructed from a schedule `x`. -/
noncomputable def boundedScheduleToMILP [Fintype V] [DecidableEq C]
    (P : Problem V C r) (x : Schedule V C) : HeterogeneousMILP V C := by
  classical
  exact
    { s := x.start, tmax := makespan P x, u := fun i j ↦ if x.start i < x.start j then 0 else 1,
      w := fun i j ↦ if x.endTime P j ≤ x.start i then 0 else 1,
      x := fun i j ↦ if x.start j ≤ x.start i ∧ x.start i < x.endTime P j then 1 else 0,
      y := fun i j k ↦
        if (x.start j ≤ x.start i ∧ x.start i < x.endTime P j) ∧ x.pool j = k then 1 else 0,
      v := fun i k ↦ if x.pool i = k then 1 else 0 }

lemma boundedScheduleToMILP_def [Fintype V] [DecidableEq C]
    (P : Problem V C r) (x : Schedule V C) :
    boundedScheduleToMILP P x = (by
      classical
      exact
        { s := x.start, tmax := makespan P x,
          u := fun i j ↦ if x.start i < x.start j then 0 else 1,
          w := fun i j ↦ if x.endTime P j ≤ x.start i then 0 else 1,
          x := fun i j ↦ if x.start j ≤ x.start i ∧ x.start i < x.endTime P j then 1 else 0,
          y := fun i j k ↦
            if (x.start j ≤ x.start i ∧ x.start i < x.endTime P j) ∧ x.pool j = k then 1 else 0,
          v := fun i k ↦ if x.pool i = k then 1 else 0 }) := by
  rw [boundedScheduleToMILP]

/-- Extracting a schedule from `boundedScheduleToMILP P x` recovers `x`. -/
theorem milpToSchedule_boundedScheduleToMILP [Fintype V] [DecidableEq C]
    (P : Problem V C r) (x : Schedule V C) (defaultPool : C) :
    milpToSchedule (boundedScheduleToMILP P x) defaultPool = x := by
  classical
  ext i
  · rfl
  · simp only [milpToSchedule_pool, milpPool_def, boundedScheduleToMILP_def]
    have hex : ∃ k : C, (if x.pool i = k then 1 else 0) = 1 := ⟨x.pool i, by simp⟩
    rw [dite_eq_left hex]
    have hspec := Classical.choose_spec hex
    by_cases heq : x.pool i = Classical.choose hex
    · exact heq.symm
    · rw [ite_eq_right_iff.mpr fun h ↦ (heq h).elim] at hspec
      exact absurd hspec (by decide)

/-- Every bounded-horizon feasible schedule `x` with demands bounded by `C1` maps via
`boundedScheduleToMILP P x` to a tight bounded-horizon heterogeneous MILP solution. -/
theorem boundedScheduleToMILP_tight [Fintype V] [DecidableEq V] [Fintype C] [DecidableEq C]
    {P : Problem V C r} {C0 C1 : ℝ} (defaultPool : C) (hP : P.IsWellFormed)
    (hC0 : ∀ (i : V) (k : C), 0 < P.compat i k → 1 / P.compat i k < C0)
    (hC1_demand : ∀ (i : V) (l : Fin r), P.demand i l ≤ C1)
    {x : Schedule V C} (hx : IsBoundedHorizonSchedule P C1 x) :
    IsTightBoundedMILP P C0 C1 defaultPool (boundedScheduleToMILP P x) := by
  classical
  have hdur_pos : ∀ i : V, 0 < P.actualTime i (x.pool i) :=
    fun i ↦ P.actualTime_pos (hP.baseTime_pos i) (hx.1.compat_pos i)
  have hend_eq : ∀ i : V, x.endTime P i = x.start i + P.actualTime i (x.pool i) := fun i ↦ rfl
  have hsum_v : ∀ i : V,
      ∑ k : C, ((if x.pool i = k then 1 else 0 : ℕ) : ℝ) * milpCoeffA P C0 i k =
        1 / P.compat i (x.pool i) := fun i ↦ by
    rw [Finset.sum_eq_single (x.pool i)]
    · simp [milpCoeffA_eq_inv_of_lt (hx.1.compat_pos i) (hC0 i (x.pool i) (hx.1.compat_pos i))]
    · intro k _ hne; simp [Ne.symm hne]
    · intro hnot; exact (hnot (Finset.mem_univ _)).elim
  have hact_sum : ∀ i : V,
      P.baseTime i * ∑ k : C, ((if x.pool i = k then 1 else 0 : ℕ) : ℝ) * milpCoeffA P C0 i k =
        P.actualTime i (x.pool i) := fun i ↦ by
    rw [hsum_v i, Problem.actualTime_def, ← div_eq_mul_one_div]
  have huwx := uwx_feasible_of_bounded hdur_pos fun i j ↦ by rw [← hend_eq j]; exact hx.2 i j
  simp_rw [← hend_eq] at huwx
  rw [isTightBoundedMILP_iff, isHeterogeneousMILPFeasible_iff, boundedScheduleToMILP_def]
  simp_rw [hact_sum]
  refine ⟨⟨fun i ↦ by rw [← hend_eq i]; exact endTime_le_makespan P x i,
      fun i j hadj ↦ by rw [← hend_eq i]; exact hx.1.prec hadj,
      huwx.1, huwx.2.1, huwx.2.2.1, huwx.2.2.2.1, huwx.2.2.2.2.1, huwx.2.2.2.2.2.1,
      fun i j k ↦ by by_cases h1 : x.start j ≤ x.start i ∧ x.start i < x.endTime P j <;>
        by_cases h2 : x.pool j = k <;> simp [h1, h2],
      fun i j k ↦ by by_cases h1 : x.start j ≤ x.start i ∧ x.start i < x.endTime P j <;>
        by_cases h2 : x.pool j = k <;> simp [h1, h2],
      fun i ↦ by simp, fun i k ↦ ?_, fun i k l ↦ ?_, hx.1.start_nonneg,
      makespan_nonneg hP hx.1, huwx.2.2.2.2.2.2, fun i j k ↦ by split_ifs <;> simp,
      fun i k ↦ by split_ifs <;> simp⟩,
    by rw [← boundedScheduleToMILP_def, milpToSchedule_boundedScheduleToMILP]⟩
  · split_ifs with hp
    · subst hp
      rw [milpCoeffA_eq_inv_of_lt (hx.1.compat_pos i) (hC0 i (x.pool i) (hx.1.compat_pos i))]
      have := hC0 i (x.pool i) (hx.1.compat_pos i)
      simp only [Nat.cast_one, sub_self, zero_add]; linarith
    · have := milpCoeffA_le_C0 P C0 i k; simp only [Nat.cast_zero, sub_zero]; linarith
  · have hsum_y :
        ∑ j ∈ Finset.univ.erase i,
          ((if (x.start j ≤ x.start i ∧ x.start i < x.endTime P j) ∧ x.pool j = k
            then 1 else 0 : ℕ) : ℝ) * P.demand j l =
        ∑ j ∈ (runningTasks P x (x.start i) k).erase i, P.demand j l := by
      rw [Finset.sum_congr rfl fun j _ ↦ show
        ((if (x.start j ≤ x.start i ∧ x.start i < x.endTime P j) ∧ x.pool j = k
          then 1 else 0 : ℕ) : ℝ) * P.demand j l =
          if (x.start j ≤ x.start i ∧ x.start i < x.endTime P j) ∧ x.pool j = k
          then P.demand j l else 0 by
            by_cases h : (x.start j ≤ x.start i ∧ x.start i < x.endTime P j) ∧ x.pool j = k <;>
              simp [h],
        ← Finset.sum_filter]
      congr 1; ext j
      simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true, mem_runningTasks]
      tauto
    rw [hsum_y]; split_ifs with hp
    · rw [Finset.add_sum_erase (runningTasks P x (x.start i) k) (fun j ↦ P.demand j l)
        ((mem_runningTasks P x (x.start i) k i).mpr
          ⟨hp, le_rfl, by rw [hend_eq i]; linarith [hdur_pos i]⟩)]
      simp only [Nat.cast_one, sub_self, mul_zero, zero_add]
      exact hx.1.cap (hx.1.start_nonneg i) k l
    · rw [Finset.erase_eq_of_notMem (fun h ↦ hp ((mem_runningTasks P x (x.start i) k i).mp h).1)]
      simp only [Nat.cast_zero, sub_zero, mul_one]
      exact add_le_add (hC1_demand i l) (hx.1.cap (hx.1.start_nonneg i) k l)

/-- Applying `boundedScheduleToMILP P` to `milpToSchedule z defaultPool` recovers `z` on any
tight bounded-horizon MILP solution. -/
theorem boundedScheduleToMILP_left_inv [Fintype V] [DecidableEq V] [Fintype C] [DecidableEq C]
    {P : Problem V C r} {C0 C1 : ℝ} (defaultPool : C)
    (hC0 : ∀ (i : V) (k : C), 0 < P.compat i k → 1 / P.compat i k < C0)
    {z : HeterogeneousMILP V C} (hz : IsTightBoundedMILP P C0 C1 defaultPool z) :
    boundedScheduleToMILP P (milpToSchedule z defaultPool) = z := by
  classical
  obtain ⟨⟨_, _, hu_lt, hu_le, hw_lt, hw_le, huw_le, huw_ge, hy_le, hy_ge, hv_sum, hcompat_ineq,
    _, _, _, hbin, hy_bin, hv_bin⟩, htmax⟩ := hz
  have hact := milp_actualTime_eq defaultPool hC0 hv_sum hcompat_ineq hv_bin
  have hend_eq : ∀ j : V, (milpToSchedule z defaultPool).endTime P j =
      z.s j + P.baseTime j * ∑ k : C, (z.v j k : ℝ) * milpCoeffA P C0 j k := fun j ↦ by
    rw [Schedule.endTime_def, milpToSchedule_start, milpToSchedule_pool, (hact j).2]
  have huwx := uwx_eq_of_milp hu_lt hu_le hw_lt hw_le huw_le huw_ge hbin
  have hv_eq : ∀ (i : V) (k : C),
      (if (milpToSchedule z defaultPool).pool i = k then 1 else 0) = z.v i k := by
    intro i k; rw [milpToSchedule_pool]
    obtain ⟨_, hv_iff⟩ := milpPool_spec defaultPool (hv_sum i) (hv_bin i); split_ifs with heq
    · exact ((hv_iff k).mpr heq.symm).symm
    · exact ((hv_bin i k).resolve_right (fun hk1 ↦ heq ((hv_iff k).mp hk1).symm)).symm
  rw [boundedScheduleToMILP_def]
  simp only [milpToSchedule_start]
  simp_rw [hend_eq]
  ext
  · rfl
  · exact htmax.symm
  · exact huwx.1 _ _
  · exact huwx.2.1 _ _
  · exact huwx.2.2 _ _
  · exact eq_ite_one_and
      (P := z.s _ ≤ z.s _ ∧ z.s _ < z.s _ + P.baseTime _ * ∑ k, (z.v _ k : ℝ) * milpCoeffA P C0 _ k)
      (Q := (milpToSchedule z defaultPool).pool _ = _)
      (huwx.2.2 _ _) (hv_eq _ _) (hy_le _ _ _) (hy_ge _ _ _) (hy_bin _ _ _)
  · exact hv_eq _ _

/-- Explicit bijection between tight bounded-horizon heterogeneous MILP solutions and
bounded-horizon feasible schedules. -/
noncomputable def heterogeneousMILPEquivBoundedSchedule [Fintype V] [DecidableEq V] [Fintype C]
    [DecidableEq C] {P : Problem V C r} {C0 C1 : ℝ} (defaultPool : C) (hP : P.IsWellFormed)
    (hC0 : ∀ (i : V) (k : C), 0 < P.compat i k → 1 / P.compat i k < C0)
    (hC1_demand : ∀ (i : V) (l : Fin r), P.demand i l ≤ C1) :
    {z : HeterogeneousMILP V C // IsTightBoundedMILP P C0 C1 defaultPool z} ≃
      {x : Schedule V C // IsBoundedHorizonSchedule P C1 x} where
  toFun z := ⟨milpToSchedule z.1 defaultPool, by
    obtain ⟨_, _, _, _, _, hw_le, _, _, _, _, hv_sum, hcompat_ineq, _, _, _, hbin, _, hv_bin⟩ :=
      z.2.1
    refine ⟨(milpToSchedule_feasible defaultPool hP hC0 z.2.1).1, fun i j ↦ ?_⟩
    have hact := milp_actualTime_eq defaultPool hC0 hv_sum hcompat_ineq hv_bin
    have hdur : ∀ u : V, 0 < P.baseTime u * ∑ k : C, (z.1.v u k : ℝ) * milpCoeffA P C0 u k :=
      fun u ↦ by rw [(hact u).2]; exact P.actualTime_pos (hP.baseTime_pos u) (hact u).1
    have hbd := horizon_bound_of_w_constraints hdur hw_le (fun a b ↦ (hbin a b).2.1) i j
    rw [Schedule.endTime_def, milpToSchedule_start, milpToSchedule_pool, ← (hact j).2]
    exact hbd⟩
  invFun x := ⟨boundedScheduleToMILP P x.1,
    boundedScheduleToMILP_tight defaultPool hP hC0 hC1_demand x.2⟩
  left_inv z := Subtype.ext (boundedScheduleToMILP_left_inv defaultPool hC0 z.2)
  right_inv x := Subtype.ext (milpToSchedule_boundedScheduleToMILP P x.1 defaultPool)

@[simp, grind =] theorem heterogeneousMILPEquivBoundedSchedule_apply [Fintype V] [DecidableEq V]
    [Fintype C] [DecidableEq C] {P : Problem V C r} {C0 C1 : ℝ} (defaultPool : C)
    (hP : P.IsWellFormed) (hC0 : ∀ (i : V) (k : C), 0 < P.compat i k → 1 / P.compat i k < C0)
    (hC1_demand : ∀ (i : V) (l : Fin r), P.demand i l ≤ C1)
    (z : {z : HeterogeneousMILP V C // IsTightBoundedMILP P C0 C1 defaultPool z}) :
    (heterogeneousMILPEquivBoundedSchedule defaultPool hP hC0 hC1_demand z).1 =
      milpToSchedule z.1 defaultPool := by
  rw [heterogeneousMILPEquivBoundedSchedule]; rfl

@[simp, grind =] theorem heterogeneousMILPEquivBoundedSchedule_symm_apply [Fintype V]
    [DecidableEq V] [Fintype C] [DecidableEq C] {P : Problem V C r} {C0 C1 : ℝ}
    (defaultPool : C) (hP : P.IsWellFormed)
    (hC0 : ∀ (i : V) (k : C), 0 < P.compat i k → 1 / P.compat i k < C0)
    (hC1_demand : ∀ (i : V) (l : Fin r), P.demand i l ≤ C1)
    (x : {x : Schedule V C // IsBoundedHorizonSchedule P C1 x}) :
    ((heterogeneousMILPEquivBoundedSchedule defaultPool hP hC0 hC1_demand).symm x).1 =
      boundedScheduleToMILP P x.1 := by
  rw [heterogeneousMILPEquivBoundedSchedule]; rfl

end HeterogeneousMILP

section SGSHorizonAndOptimality

variable {V C : Type*} {r : ℕ}

/-- Every task completion time in `sgsSchedule P w` is bounded above by the sum of all actual
processing times `∑ u : V, P.actualTime u (w.pool u)`. -/
theorem sgsSchedule_endTime_le_sum_actualTime [Fintype V] [DecidableEq C]
    {P : Problem V C r} {w : ScheduleOrder V C} (hP : P.IsWellFormed)
    (hw : IsFeasibleOrder P w) (j : V) :
    (sgsSchedule P w).endTime P j ≤ ∑ u : V, P.actualTime u (w.pool u) := by
  classical
  obtain ⟨order, horder, _, hevent⟩ := exists_monotone_sgsTrace hP hw
  let f : Fin order.length → ℝ := fun k ↦ P.actualTime (order.get k) (w.pool (order.get k))
  have hf_nonneg : ∀ k : Fin order.length, 0 ≤ f k := fun k ↦
    (P.actualTime_pos (hP.baseTime_pos _) (hw.isScheduleOrder.compatible _).2).le
  have hind : ∀ (n : ℕ) (i : Fin order.length), i.1 = n →
      (sgsSchedule P w).endTime P (order.get i) ≤
        ∑ k ∈ Finset.univ.filter (· ≤ i), f k := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro i hi
      have hend_i : (sgsSchedule P w).endTime P (order.get i) =
          (sgsSchedule P w).start (order.get i) + f i := by
        rw [Schedule.endTime_def, sgsSchedule_pool]
      rcases hevent i with h0 | ⟨k, hki, hstart_eq⟩
      · rw [hend_i, h0, zero_add]
        exact Finset.single_le_sum (fun m _ ↦ hf_nonneg m)
          (Finset.mem_filter.mpr ⟨Finset.mem_univ i, le_rfl⟩)
      · have hih := ih k.1 (hi ▸ Fin.lt_def.mp hki) k rfl
        have hnot : i ∉ Finset.univ.filter (· ≤ k) := by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_le]; exact hki
        have hsub : insert i (Finset.univ.filter (· ≤ k)) ⊆ Finset.univ.filter (· ≤ i) := by
          intro m hm
          rcases Finset.mem_insert.mp hm with rfl | hm'
          · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl⟩
          · exact Finset.mem_filter.mpr
              ⟨Finset.mem_univ _, (Finset.mem_filter.mp hm').2.trans hki.le⟩
        have hsum_le :
            (∑ m ∈ Finset.univ.filter (· ≤ k), f m) + f i ≤
              ∑ m ∈ Finset.univ.filter (· ≤ i), f m := by
          rw [add_comm, ← Finset.sum_insert hnot]
          exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun m _ _ ↦ hf_nonneg m
        rw [hend_i, hstart_eq]
        linarith
  obtain ⟨i, rfl⟩ := List.mem_iff_get.mp (horder.mem j)
  have hpref : ∑ k ∈ Finset.univ.filter (· ≤ i), f k ≤ ∑ k : Fin order.length, f k :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun m _ _ ↦ hf_nonneg m
  let e : Fin order.length ≃ V :=
    Equiv.ofBijective order.get
      ⟨fun a b h ↦ horder.nodup.get_inj_iff.mp h, fun u ↦ List.mem_iff_get.mp (horder.mem u)⟩
  have hsum_eq : ∑ k : Fin order.length, f k = ∑ u : V, P.actualTime u (w.pool u) :=
    e.sum_comp fun u ↦ P.actualTime u (w.pool u)
  exact (hind i.1 i rfl).trans (hpref.trans_eq hsum_eq)

/-- Every `sgsSchedule P w` for a feasible order `w` satisfies `IsBoundedHorizonSchedule` with
horizon constant `defaultC1 P C0` whenever `C0` strictly exceeds all positive compatibility
reciprocals. -/
theorem isBoundedHorizonSchedule_sgsSchedule [Fintype V] [Fintype C] [DecidableEq C]
    {P : Problem V C r} {C0 : ℝ} {w : ScheduleOrder V C} (hP : P.IsWellFormed)
    (hw : IsFeasibleOrder P w)
    (hC0 : ∀ (i : V) (k : C), 0 < P.compat i k → 1 / P.compat i k < C0) :
    IsBoundedHorizonSchedule P (defaultC1 P C0) (sgsSchedule P w) := by
  have hx := isFeasibleSchedule_sgsSchedule hP hw
  refine ⟨hx, fun i j ↦ ?_⟩
  have hC0_nonneg : 0 ≤ C0 :=
    (one_div_pos.mpr (hw.isScheduleOrder.compatible i).2).le.trans
      (hC0 i (w.pool i) (hw.isScheduleOrder.compatible i).2).le
  have hend_le := sgsSchedule_endTime_le_sum_actualTime hP hw j
  have hsum_le : ∑ u : V, P.actualTime u (w.pool u) ≤ defaultC1 P C0 := by
    have hact_le : ∀ u : V,
        P.actualTime u (w.pool u) ≤ ∑ k : C, P.baseTime u * milpCoeffA P C0 u k := fun u ↦ by
      have hk := (hw.isScheduleOrder.compatible u).2
      rw [Problem.actualTime_def, div_eq_mul_one_div, ← milpCoeffA_eq_inv_of_lt hk (hC0 u _ hk)]
      exact Finset.single_le_sum
        (fun k _ ↦ mul_nonneg (hP.baseTime_pos u).le (milpCoeffA_nonneg hC0_nonneg u k))
        (Finset.mem_univ (w.pool u))
    have hdem_nonneg : 0 ≤ ∑ u : V, ∑ l : Fin r, P.demand u l :=
      Finset.sum_nonneg fun u _ ↦ Finset.sum_nonneg fun l _ ↦ hP.demand_nonneg u l
    rw [defaultC1_def]
    linarith [Finset.sum_le_sum (s := Finset.univ) fun u _ ↦ hact_le u]
  linarith [hx.start_nonneg i]

/-- Under `defaultC0 P` and `defaultC1 P (defaultC0 P)`, the infimum of `z.tmax` over all
feasible heterogeneous MILP solutions equals `minMakespan P` whenever a feasible schedule exists.
-/
theorem sInf_heterogeneousMILP_tmax_eq_minMakespan [Fintype V] [DecidableEq V] [Fintype C]
    [DecidableEq C] {P : Problem V C r} (hP : P.IsWellFormed)
    (hfeas : ∃ x : Schedule V C, IsFeasibleSchedule P x) :
    sInf (HeterogeneousMILP.tmax '' {z : HeterogeneousMILP V C |
        IsHeterogeneousMILPFeasible P (defaultC0 P) (defaultC1 P (defaultC0 P)) z}) =
      minMakespan P := by
  classical
  let C0 := defaultC0 P
  let C1 := defaultC1 P C0
  let Smilp := HeterogeneousMILP.tmax '' {z : HeterogeneousMILP V C |
    IsHeterogeneousMILPFeasible P C0 C1 z}
  have hbdd_milp : BddBelow Smilp :=
    ⟨0, by rintro _ ⟨z, hz, rfl⟩; exact hz.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩
  have hbdd_sched : BddBelow (makespan P '' {x | IsFeasibleSchedule P x}) :=
    ⟨0, by rintro _ ⟨x, hx, rfl⟩; exact makespan_nonneg hP hx⟩
  by_cases hemp : IsEmpty V
  · let z₀ : HeterogeneousMILP V C :=
      { s := isEmptyElim, tmax := 0, u := fun a _ ↦ isEmptyElim a, w := fun a _ ↦ isEmptyElim a,
        x := fun a _ ↦ isEmptyElim a, y := fun a _ _ ↦ isEmptyElim a, v := fun a _ ↦ isEmptyElim a }
    have hz₀ : IsHeterogeneousMILPFeasible P C0 C1 z₀ :=
      ⟨fun v ↦ isEmptyElim v, fun v ↦ isEmptyElim v, fun v ↦ isEmptyElim v,
        fun v ↦ isEmptyElim v, fun v ↦ isEmptyElim v, fun v ↦ isEmptyElim v,
        fun v ↦ isEmptyElim v, fun v ↦ isEmptyElim v, fun v ↦ isEmptyElim v,
        fun v ↦ isEmptyElim v, fun v ↦ isEmptyElim v, fun v ↦ isEmptyElim v,
        fun v ↦ isEmptyElim v, fun v ↦ isEmptyElim v, le_rfl, fun v ↦ isEmptyElim v,
        fun v ↦ isEmptyElim v, fun v ↦ isEmptyElim v⟩
    have hmilp_zero : sInf Smilp = 0 :=
      le_antisymm (csInf_le hbdd_milp ⟨z₀, hz₀, rfl⟩)
        (le_csInf ⟨0, z₀, hz₀, rfl⟩
          (by rintro _ ⟨z, hz, rfl⟩; exact hz.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1))
    obtain ⟨x₀, hx₀⟩ := hfeas
    have hmin_zero : minMakespan P = 0 := by
      rw [minMakespan_def]
      refine le_antisymm (csInf_le hbdd_sched ⟨x₀, hx₀, ?_⟩)
        (le_csInf ⟨makespan P x₀, x₀, hx₀, rfl⟩
          (by rintro _ ⟨x, hx, rfl⟩; exact makespan_nonneg hP hx))
      rw [makespan_def, dite_eq_right fun ⟨v⟩ ↦ isEmptyElim v]
    exact hmilp_zero.trans hmin_zero.symm
  · have hneV : Nonempty V := not_isEmpty_iff.mp hemp
    obtain ⟨x₀, hx₀⟩ := hfeas
    let defaultPool : C := x₀.pool (Classical.arbitrary V)
    obtain ⟨linV, -⟩ := Digraph.isAcyclic_iff_exists_linearOrder.mp hP.isAcyclic
    have hsgs_milp : ∀ x : Schedule V C, IsFeasibleSchedule P x →
        ∃ z : HeterogeneousMILP V C,
          IsHeterogeneousMILPFeasible P C0 C1 z ∧ z.tmax ≤ makespan P x := by
      intro x hx
      let wx := @extractOrder V C _ _ _ linV x
      have hwx : IsFeasibleOrder P wx := @isFeasibleOrder_extractOrder V C r _ _ _ linV P x hP hx
      have hcompx : IsOrderCompatible x wx := @isOrderCompatible_extractOrder V C _ _ _ linV x
      have hbd := isBoundedHorizonSchedule_sgsSchedule hP hwx (fun _ _ h ↦ defaultC0_gt_inv P h)
      have htight := boundedScheduleToMILP_tight defaultPool hP (fun _ _ h ↦ defaultC0_gt_inv P h)
        (demand_le_defaultC1 hP (defaultC0_pos P).le) hbd
      have htmax_eq : (boundedScheduleToMILP P (sgsSchedule P wx)).tmax =
          makespan P (sgsSchedule P wx) := by
        rw [isTightBoundedMILP_iff, milpToSchedule_boundedScheduleToMILP] at htight
        exact htight.2
      exact ⟨boundedScheduleToMILP P (sgsSchedule P wx), htight.1,
        htmax_eq.trans_le (sgsSchedule_dominates_compatible hP hwx hx hcompx).2⟩
    obtain ⟨z₀, hz₀, _⟩ := hsgs_milp x₀ hx₀
    refine le_antisymm ?_ ?_
    · rw [minMakespan_def]
      refine le_csInf ⟨makespan P x₀, x₀, hx₀, rfl⟩ fun t ht ↦ ?_
      rcases ht with ⟨x, hx, rfl⟩
      obtain ⟨z, hz, hle⟩ := hsgs_milp x hx
      exact (csInf_le hbdd_milp ⟨z, hz, rfl⟩).trans hle
    · refine le_csInf ⟨z₀.tmax, z₀, hz₀, rfl⟩ fun t ht ↦ ?_
      rcases ht with ⟨z, hz, rfl⟩
      obtain ⟨hx_z, hmk_z⟩ := milpToSchedule_feasible defaultPool hP
        (fun _ _ h ↦ defaultC0_gt_inv P h) hz
      exact (minMakespan_le_makespan hP hx_z).trans hmk_z

/-- Every task completion time in `sgsSchedule P w` on a unit-compatibility homogeneous instance
is bounded above by `homogeneousUpperC1 P`. -/
theorem sgsSchedule_endTime_le_homogeneousUpperC1 [Fintype V]
    {P : Problem V Unit r} {w : ScheduleOrder V Unit} (hP : P.IsWellFormed)
    (hcompat : ∀ v : V, P.compat v () = 1) (hw : IsFeasibleOrder P w) (j : V) :
    (sgsSchedule P w).endTime P j ≤ homogeneousUpperC1 P := by
  have hend_le := sgsSchedule_endTime_le_sum_actualTime hP hw j
  have hsum_eq : (∑ u : V, P.actualTime u (w.pool u)) = homogeneousUpperC1 P := by
    rw [homogeneousUpperC1_def]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    cases w.pool u
    rw [Problem.actualTime_def, hcompat u, div_one]
  exact hend_le.trans_eq hsum_eq

/-- Every `sgsSchedule P w` for a feasible order `w` on a unit-compatibility homogeneous instance
satisfies `IsBoundedHorizonSchedule` with horizon constant `homogeneousUpperC1 P`. -/
theorem isBoundedHorizonSchedule_sgsSchedule_homogeneous [Fintype V]
    {P : Problem V Unit r} {w : ScheduleOrder V Unit} (hP : P.IsWellFormed)
    (hcompat : ∀ v : V, P.compat v () = 1) (hw : IsFeasibleOrder P w) :
    IsBoundedHorizonSchedule P (homogeneousUpperC1 P) (sgsSchedule P w) := by
  have hx := isFeasibleSchedule_sgsSchedule hP hw
  refine ⟨hx, fun i j ↦ ?_⟩
  have hend_le := sgsSchedule_endTime_le_homogeneousUpperC1 hP hcompat hw j
  linarith [hx.start_nonneg i]

/-- Under `homogeneousUpperC1 P`, the infimum of `z.tmax` over all feasible homogeneous MILP
solutions equals `minMakespan P` whenever a feasible schedule exists (Appendix A.1, eq. (10)). -/
theorem sInf_homogeneousMILP_tmax_eq_minMakespan [Fintype V] [DecidableEq V]
    {P : Problem V Unit r} (hP : P.IsWellFormed) (hcompat : ∀ v : V, P.compat v () = 1)
    (hfeas : ∃ x : Schedule V Unit, IsFeasibleSchedule P x) :
    sInf (HomogeneousMILP.tmax ''
        {z : HomogeneousMILP V | IsHomogeneousMILPFeasible P (homogeneousUpperC1 P) z}) =
      minMakespan P := by
  classical
  let C1 := homogeneousUpperC1 P
  let Smilp := HomogeneousMILP.tmax '' {z : HomogeneousMILP V | IsHomogeneousMILPFeasible P C1 z}
  have hbdd_milp : BddBelow Smilp :=
    ⟨0, by rintro _ ⟨z, hz, rfl⟩; exact hz.2.2.2.2.2.2.2.2.2.2.1⟩
  have hbdd_sched : BddBelow (makespan P '' {x | IsFeasibleSchedule P x}) :=
    ⟨0, by rintro _ ⟨x, hx, rfl⟩; exact makespan_nonneg hP hx⟩
  by_cases hemp : IsEmpty V
  · let z₀ : HomogeneousMILP V :=
      { s := isEmptyElim, tmax := 0, u := fun a _ ↦ isEmptyElim a, w := fun a _ ↦ isEmptyElim a,
        x := fun a _ ↦ isEmptyElim a }
    have hz₀ : IsHomogeneousMILPFeasible P C1 z₀ :=
      ⟨fun v ↦ isEmptyElim v, fun v ↦ isEmptyElim v, fun v ↦ isEmptyElim v,
        fun v ↦ isEmptyElim v, fun v ↦ isEmptyElim v, fun v ↦ isEmptyElim v,
        fun v ↦ isEmptyElim v, fun v ↦ isEmptyElim v, fun v ↦ isEmptyElim v,
        fun v ↦ isEmptyElim v, le_rfl, fun v ↦ isEmptyElim v⟩
    have hmilp_zero : sInf Smilp = 0 :=
      le_antisymm (csInf_le hbdd_milp ⟨z₀, hz₀, rfl⟩)
        (le_csInf ⟨0, z₀, hz₀, rfl⟩
          (by rintro _ ⟨z, hz, rfl⟩; exact hz.2.2.2.2.2.2.2.2.2.2.1))
    obtain ⟨x₀, hx₀⟩ := hfeas
    have hmin_zero : minMakespan P = 0 := by
      rw [minMakespan_def]
      refine le_antisymm (csInf_le hbdd_sched ⟨x₀, hx₀, ?_⟩)
        (le_csInf ⟨makespan P x₀, x₀, hx₀, rfl⟩
          (by rintro _ ⟨x, hx, rfl⟩; exact makespan_nonneg hP hx))
      rw [makespan_def, dite_eq_right fun ⟨v⟩ ↦ isEmptyElim v]
    exact hmilp_zero.trans hmin_zero.symm
  · have hneV : Nonempty V := not_isEmpty_iff.mp hemp
    obtain ⟨x₀, hx₀⟩ := hfeas
    obtain ⟨linV, -⟩ := Digraph.isAcyclic_iff_exists_linearOrder.mp hP.isAcyclic
    have hsgs_milp : ∀ x : Schedule V Unit, IsFeasibleSchedule P x →
        ∃ z : HomogeneousMILP V,
          IsHomogeneousMILPFeasible P C1 z ∧ z.tmax ≤ makespan P x := by
      intro x hx
      let wx := @extractOrder V Unit _ _ _ linV x
      have hwx : IsFeasibleOrder P wx := @isFeasibleOrder_extractOrder V Unit r _ _ _ linV P x hP hx
      have hcompx : IsOrderCompatible x wx := @isOrderCompatible_extractOrder V Unit _ _ _ linV x
      have hbd := isBoundedHorizonSchedule_sgsSchedule_homogeneous hP hcompat hwx
      have htight := boundedScheduleToHomogeneousMILP_tight hP hcompat hbd
      have htmax_eq : (boundedScheduleToHomogeneousMILP P (sgsSchedule P wx)).tmax =
          makespan P (sgsSchedule P wx) := by
        rw [isTightHomogeneousMILP_iff] at htight
        have hpool : (sgsSchedule P wx).pool = fun _ ↦ () :=
          funext fun _ ↦ Subsingleton.elim _ _
        exact htight.2.trans (congrArg (makespan P) (Schedule.ext rfl hpool.symm))
      exact ⟨boundedScheduleToHomogeneousMILP P (sgsSchedule P wx), htight.1,
        htmax_eq.trans_le (sgsSchedule_dominates_compatible hP hwx hx hcompx).2⟩
    obtain ⟨z₀, hz₀, _⟩ := hsgs_milp x₀ hx₀
    refine le_antisymm ?_ ?_
    · rw [minMakespan_def]
      refine le_csInf ⟨makespan P x₀, x₀, hx₀, rfl⟩ fun t ht ↦ ?_
      rcases ht with ⟨x, hx, rfl⟩
      obtain ⟨z, hz, hle⟩ := hsgs_milp x hx
      exact (csInf_le hbdd_milp ⟨z, hz, rfl⟩).trans hle
    · refine le_csInf ⟨z₀.tmax, z₀, hz₀, rfl⟩ fun t ht ↦ ?_
      rcases ht with ⟨z, hz, rfl⟩
      obtain ⟨hx_z, hmk_z⟩ := homogeneousMILP_to_feasibleSchedule hP hcompat hz
      exact (minMakespan_le_makespan hP hx_z).trans hmk_z

end SGSHorizonAndOptimality

end Papers.arxiv_2603_23249
