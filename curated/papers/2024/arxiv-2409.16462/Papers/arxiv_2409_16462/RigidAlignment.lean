module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Javier Bernal and Jim Lawrence, "Partial Elastic Shape Registration of 3D Surfaces using Dynamic
Programming", arXiv:2409.16462v1, https://arxiv.org/abs/2409.16462v1 (2023 NIST Technical Note
2274, DOI: 10.6028/NIST.TN.2274). Original paper copyright (c) 2024 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.Analysis.Matrix.SpecialOrthogonalProcrustes

import TauCeti.LinearAlgebra.Matrix.OrthogonalGroup.Basic

/-!
# Rigid Surface Alignment via Kabsch–Umeyama and Alternating DP Minimization

Formalization of Sections 6 and 7 of Javier Bernal and Jim Lawrence,
*Partial Elastic Shape Registration of 3D Surfaces using Dynamic Programming*
(`arXiv:2409.16462v1`):
1. Nonuniform `[0, 1]` partitions (`Papers.arxiv_2409_16462.IsUnitPartition`), step sizes
   (`Papers.arxiv_2409_16462.partitionStep`), composite trapezoidal weights
   (`Papers.arxiv_2409_16462.trapezoidalWeight`), positivity, unit-sum normalization, and the exact
   composite trapezoidal reindexing identity
   (`Papers.arxiv_2409_16462.compositeTrapSum_eq_weightedSum`).
2. Discrete rigid surface alignment objectives `F_j` (`Papers.arxiv_2409_16462.sliceRigidEnergy`)
   and `F` (`Papers.arxiv_2409_16462.rigidAlignEnergy`), the `3 × 3` cross-covariance matrix `A`
   (`Papers.arxiv_2409_16462.rigidAlignMatrix`) bridged to `Matrix.weightedCrossCov`, the exact
   quadratic trace expansion (`Papers.arxiv_2409_16462.rigidAlignEnergy_eq_const_sub_two_trace`),
   and global `SO(3)` optimality of the Kabsch–Umeyama rotation
   (`Papers.arxiv_2409_16462.ku3Rotation`).
3. Discrete rotation-inversion symmetry (`Papers.arxiv_2409_16462.rigidAlignEnergy_inv_swap`) and
   monotone bounded descent and Cauchy stopping-criterion termination for the alternating
   Kabsch–Umeyama / slicewise Dynamic Programming loop (`Procedure DP-surface-min`:
   `Papers.arxiv_2409_16462.dpSurfaceMin_step_le`, `Papers.arxiv_2409_16462.dpSurfaceMin_tendsto`),
   accompanied by an explicit `2 × 2` grid non-vacuity and exact cyclic-rotation recovery witness.

## Main declarations

* **Nonuniform `[0, 1]` partitions & composite trapezoidal weights (Section 6)**:
  - `Papers.arxiv_2409_16462.IsUnitPartition`, `Papers.arxiv_2409_16462.isUnitPartition_def`,
    `Papers.arxiv_2409_16462.isUnitPartition_iff`, `Papers.arxiv_2409_16462.partitionStep`,
    `Papers.arxiv_2409_16462.partitionStep_def`, `Papers.arxiv_2409_16462.partitionStep_pos`,
    `Papers.arxiv_2409_16462.sum_partitionStep`.
  - `Papers.arxiv_2409_16462.trapezoidalWeight`, `Papers.arxiv_2409_16462.trapezoidalWeight_def`,
    `Papers.arxiv_2409_16462.trapezoidalWeight_zero`,
    `Papers.arxiv_2409_16462.trapezoidalWeight_last`,
    `Papers.arxiv_2409_16462.trapezoidalWeight_interior`,
    `Papers.arxiv_2409_16462.trapezoidalWeight_pos`,
    `Papers.arxiv_2409_16462.compositeTrapSum_eq_weightedSum`,
    `Papers.arxiv_2409_16462.sum_trapezoidalWeight_eq_sub`,
    `Papers.arxiv_2409_16462.sum_trapezoidalWeight`.
* **Discrete rigid alignment energy, cross-covariance `A`, and `KU3` optimality (Section 6)**:
  - `Papers.arxiv_2409_16462.sliceRigidEnergy`, `Papers.arxiv_2409_16462.sliceRigidEnergy_def`,
    `Papers.arxiv_2409_16462.sliceRigidEnergy_eq_weightedSum`.
  - `Papers.arxiv_2409_16462.rigidAlignEnergy`, `Papers.arxiv_2409_16462.rigidAlignEnergy_def`,
    `Papers.arxiv_2409_16462.rigidAlignEnergy_eq_weightedSum_slice`,
    `Papers.arxiv_2409_16462.rigidAlignEnergy_eq_weightedSum`,
    `Papers.arxiv_2409_16462.rigidAlignEnergy_nonneg`.
  - `Papers.arxiv_2409_16462.rigidAlignMatrix`, `Papers.arxiv_2409_16462.rigidAlignMatrix_def`,
    `Papers.arxiv_2409_16462.rigidAlignMatrix_apply`,
    `Papers.arxiv_2409_16462.rigidAlignMatrix_eq_weightedCrossCov`,
    `Papers.arxiv_2409_16462.rigidAlignEnergy_eq_const_sub_two_trace`,
    `Papers.arxiv_2409_16462.rigidAlignEnergy_le_iff_trace_ge`.
  - `Papers.arxiv_2409_16462.ku3Rotation`, `Papers.arxiv_2409_16462.ku3Rotation_def`,
    `Papers.arxiv_2409_16462.coe_ku3Rotation`, `Papers.arxiv_2409_16462.ku3MaxTrace`,
    `Papers.arxiv_2409_16462.ku3MaxTrace_eq`,
    `Papers.arxiv_2409_16462.ku3Rotation_maximizes_trace`,
    `Papers.arxiv_2409_16462.ku3Rotation_minimizes_rigidAlignEnergy`,
    `Papers.arxiv_2409_16462.exists_ku3Rotation_minimizer`.
* **Alternating rotation & slicewise DP minimization (`Procedure DP-surface-min`, Section 7)**:
  - `Papers.arxiv_2409_16462.rigidAlignEnergy_inv_swap`,
    `Papers.arxiv_2409_16462.discreteSliceEnergy`,
    `Papers.arxiv_2409_16462.discreteSliceEnergy_def`,
    `Papers.arxiv_2409_16462.discreteSurfaceEnergy`,
    `Papers.arxiv_2409_16462.discreteSurfaceEnergy_def`,
    `Papers.arxiv_2409_16462.discreteSurfaceEnergy_eq_sum_slice`,
    `Papers.arxiv_2409_16462.discreteSurfaceEnergy_nonneg`,
    `Papers.arxiv_2409_16462.discreteSurfaceEnergy_rotate_eq_rigidAlignEnergy`,
    `Papers.arxiv_2409_16462.dpSurfaceMin_step_le`,
    `Papers.arxiv_2409_16462.dpSurfaceMin_tendsto`.
* **Non-vacuity & exact rotation-recovery witness**:
  - `Papers.arxiv_2409_16462.twoPointGrid`,
    `Papers.arxiv_2409_16462.isUnitPartition_twoPointGrid`,
    `Papers.arxiv_2409_16462.trapezoidalWeight_twoPointGrid`,
    `Papers.arxiv_2409_16462.ku3Rotation_recovers_cyclicPerm_twoPointGrid`.

## Source correspondence

* Section 6 (`paper_shape_3d_surf.tex`, lines 653–745):
  - Nonuniform `[0, 1]` partitions, step sizes `Δr_i`, `Δt_j`, trapezoidal weights `Δr̃_i > 0`,
    `Δt̃_j > 0`, unit sums `∑ Δr̃_i = 1`, `∑ Δt̃_j = 1`, and composite trapezoidal reindexing
    (lines 663–697): `IsUnitPartition`, `partitionStep`, `trapezoidalWeight`,
    `trapezoidalWeight_pos`, `compositeTrapSum_eq_weightedSum`, `sum_trapezoidalWeight`.
  - Discretized rigid alignment functionals `F_j`, `F`, `3 × 3` matrix `A`, trace reduction
    `tr(R Aᵀ)`, and `Algorithm Kabsch-Umeyama (KU3)` optimality (lines 669–745):
    `sliceRigidEnergy`, `rigidAlignEnergy`, `rigidAlignMatrix`,
    `rigidAlignEnergy_eq_const_sub_two_trace`, `rigidAlignEnergy_le_iff_trace_ge`,
    `ku3Rotation`, `ku3MaxTrace_eq`, `ku3Rotation_maximizes_trace`,
    `ku3Rotation_minimizes_rigidAlignEnergy`, `exists_ku3Rotation_minimizer`.
    (In line 706, the prose writes `i = 1, ..., N, j = 1, ..., M` with `M` and `N` transposed
    relative to lines 666 and 703; all formalized definitions use consistent grid indices
    `i : Fin (M + 2)` and `j : Fin (N + 2)`.)
* Section 7 (`paper_shape_3d_surf.tex`, lines 746–839):
  - Rotation-inversion reformulation rotating the first surface by `R ∈ SO(3)` while
    reparametrizing the second surface (lines 750–758): `rigidAlignEnergy_inv_swap`,
    `discreteSurfaceEnergy_rotate_eq_rigidAlignEnergy`.
  - `Procedure DP-surface-min` alternating KU3 rotation and slicewise DP updates, per-iteration
    energy descent, limit convergence, and finite-time satisfaction of `|E^{curr} - E^{prev}| < tol`
    (lines 784–818): `discreteSliceEnergy`, `discreteSurfaceEnergy`, `dpSurfaceMin_step_le`,
    `dpSurfaceMin_tendsto`.
-/

@[expose] public section

noncomputable section

open Filter Matrix
open scoped Topology

namespace Papers.arxiv_2409_16462

/-! ### 1. Nonuniform Partitions of `[0, 1]` and Composite Trapezoidal Weights -/

section TrapezoidalRule

/-- Predicate stating that `r : Fin (M + 2) → ℝ` is a strictly increasing partition of `[0, 1]`
with `r 0 = 0` and `r (Fin.last (M + 1)) = 1`. Indexing by `Fin (M + 2)` guarantees at least two
grid points (`r 0 = 0 < ... < r (Fin.last (M + 1)) = 1`). -/
def IsUnitPartition {M : ℕ} (r : Fin (M + 2) → ℝ) : Prop :=
  StrictMono r ∧ r 0 = 0 ∧ r (Fin.last (M + 1)) = 1

/-- Definitional expansion of `Papers.arxiv_2409_16462.IsUnitPartition`. -/
theorem isUnitPartition_def {M : ℕ} (r : Fin (M + 2) → ℝ) :
    IsUnitPartition r ↔ StrictMono r ∧ r 0 = 0 ∧ r (Fin.last (M + 1)) = 1 :=
  Iff.rfl

@[simp, grind =]
theorem isUnitPartition_iff {M : ℕ} {r : Fin (M + 2) → ℝ} :
    IsUnitPartition r ↔ StrictMono r ∧ r 0 = 0 ∧ r (Fin.last (M + 1)) = 1 :=
  Iff.rfl

/-- Forward step size `Δr_i = r_{i+1} - r_i` of a grid `r : Fin (M + 2) → ℝ`. -/
def partitionStep {M : ℕ} (r : Fin (M + 2) → ℝ) (i : Fin (M + 1)) : ℝ :=
  r i.succ - r i.castSucc

/-- Definitional expansion of `Papers.arxiv_2409_16462.partitionStep`. -/
theorem partitionStep_def {M : ℕ} (r : Fin (M + 2) → ℝ) (i : Fin (M + 1)) :
    partitionStep r i = r i.succ - r i.castSucc := rfl

/-- For any strictly increasing grid `r`, every step `partitionStep r i` is strictly positive. -/
theorem partitionStep_pos {M : ℕ} {r : Fin (M + 2) → ℝ} (hr : StrictMono r) (i : Fin (M + 1)) :
    0 < partitionStep r i :=
  sub_pos.mpr (hr i.castSucc_lt_succ)

/-- Telescoping sum of partition steps: `∑ i, Δr_i = r (Fin.last (M + 1)) - r 0`. -/
theorem sum_partitionStep {M : ℕ} (r : Fin (M + 2) → ℝ) :
    ∑ i : Fin (M + 1), partitionStep r i = r (Fin.last (M + 1)) - r 0 := by
  induction M with
  | zero =>
    simp [partitionStep]
  | succ m ih =>
    rw [Fin.sum_univ_castSucc]
    have hprev := ih (fun k : Fin (m + 2) ↦ r k.castSucc)
    have hsum :
        ∑ i : Fin (m + 1), partitionStep r i.castSucc =
          ∑ i : Fin (m + 1), partitionStep (fun k : Fin (m + 2) ↦ r k.castSucc) i := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [partitionStep]
      rw [Fin.castSucc_succ]
    rw [hsum, hprev]
    simp only [partitionStep, Fin.castSucc_zero, Fin.succ_last]
    ring

/-- Composite trapezoidal quadrature weights `Δr̃_i` on `Fin (M + 2)`: `(r_1 - r_0) / 2` at the
left endpoint `i = 0`, `(r_{M+1} - r_M) / 2` at the right endpoint `i = M + 1`, and
`(r_{i+1} - r_{i-1}) / 2` at interior nodes `0 < i < M + 1`. -/
def trapezoidalWeight {M : ℕ} (r : Fin (M + 2) → ℝ) (i : Fin (M + 2)) : ℝ :=
  if h0 : (i : ℕ) = 0 then
    (r 1 - r 0) / 2
  else if hlast : (i : ℕ) = M + 1 then
    (r (Fin.last (M + 1)) - r ⟨M, by omega⟩) / 2
  else
    (r ⟨(i : ℕ) + 1, by omega⟩ - r ⟨(i : ℕ) - 1, by omega⟩) / 2

/-- Definitional expansion of `Papers.arxiv_2409_16462.trapezoidalWeight`. -/
theorem trapezoidalWeight_def {M : ℕ} (r : Fin (M + 2) → ℝ) (i : Fin (M + 2)) :
    trapezoidalWeight r i =
      if h0 : (i : ℕ) = 0 then
        (r 1 - r 0) / 2
      else if hlast : (i : ℕ) = M + 1 then
        (r (Fin.last (M + 1)) - r ⟨M, by omega⟩) / 2
      else
        (r ⟨(i : ℕ) + 1, by omega⟩ - r ⟨(i : ℕ) - 1, by omega⟩) / 2 := rfl

@[simp, grind =]
theorem trapezoidalWeight_zero {M : ℕ} (r : Fin (M + 2) → ℝ) :
    trapezoidalWeight r 0 = (r 1 - r 0) / 2 := by
  simp [trapezoidalWeight]

@[simp, grind =]
theorem trapezoidalWeight_last {M : ℕ} (r : Fin (M + 2) → ℝ) :
    trapezoidalWeight r (Fin.last (M + 1)) =
      (r (Fin.last (M + 1)) - r ⟨M, Nat.lt_succ_of_lt (Nat.lt_succ_self M)⟩) / 2 := by
  simp [trapezoidalWeight]

/-- Formula for `trapezoidalWeight` at interior grid nodes `0 < i < M + 1`. -/
theorem trapezoidalWeight_interior {M : ℕ} (r : Fin (M + 2) → ℝ) {i : Fin (M + 2)}
    (h0 : 0 < (i : ℕ)) (hlast : (i : ℕ) < M + 1) :
    trapezoidalWeight r i =
      (r ⟨(i : ℕ) + 1, Nat.add_lt_add_right hlast 1⟩ -
        r ⟨(i : ℕ) - 1, by omega⟩) / 2 := by
  have hne0 : (i : ℕ) ≠ 0 := Nat.ne_of_gt h0
  have hnel : (i : ℕ) ≠ M + 1 := Nat.ne_of_lt hlast
  simp [trapezoidalWeight, hne0, hnel]

/-- Every composite trapezoidal weight of a strictly increasing grid `r : Fin (M + 2) → ℝ` is
strictly positive. -/
theorem trapezoidalWeight_pos {M : ℕ} {r : Fin (M + 2) → ℝ} (hr : StrictMono r)
    (i : Fin (M + 2)) : 0 < trapezoidalWeight r i := by
  rw [trapezoidalWeight_def]
  split_ifs with h0 hlast
  · have hlt : (0 : Fin (M + 2)) < 1 := by
      change (0 : ℕ) < (1 : Fin (M + 2)).1
      simp
    linarith [hr hlt]
  · have hlt : (⟨M, by omega⟩ : Fin (M + 2)) < Fin.last (M + 1) := by
      change M < M + 1
      omega
    linarith [hr hlt]
  · have hlt : (⟨(i : ℕ) - 1, by omega⟩ : Fin (M + 2)) < ⟨(i : ℕ) + 1, by omega⟩ := by
      change (i : ℕ) - 1 < (i : ℕ) + 1
      omega
    linarith [hr hlt]

/-- **Composite trapezoidal reindexing identity**: for any grid `r` and samples `f` on
`Fin (M + 2)`, `(1 / 2) * ∑ i, Δr_i * (f i.castSucc + f i.succ) = ∑ i, Δr̃_i * f i`. -/
theorem compositeTrapSum_eq_weightedSum {M : ℕ} (r f : Fin (M + 2) → ℝ) :
    (1 / 2 : ℝ) * ∑ i : Fin (M + 1), partitionStep r i * (f i.castSucc + f i.succ) =
      ∑ i : Fin (M + 2), trapezoidalWeight r i * f i := by
  have hsplit :
      (1 / 2 : ℝ) * ∑ i : Fin (M + 1), partitionStep r i * (f i.castSucc + f i.succ) =
        (1 / 2 : ℝ) *
          ((∑ i : Fin (M + 1), partitionStep r i * f i.castSucc) +
            ∑ i : Fin (M + 1), partitionStep r i * f i.succ) := by
    rw [← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  rw [hsplit]
  rcases M with _ | m
  · rw [Fin.sum_univ_one, Fin.sum_univ_one, Fin.sum_univ_two]
    have h1 : (1 : Fin 2) = Fin.last 1 := rfl
    have hsucc : (0 : Fin 1).succ = (1 : Fin 2) := rfl
    have hcast : (0 : Fin 1).castSucc = (0 : Fin 2) := rfl
    rw [partitionStep_def, hsucc, hcast, trapezoidalWeight_zero, h1, trapezoidalWeight_last]
    have h0 : (⟨0, by omega⟩ : Fin 2) = 0 := rfl
    rw [h0, ← h1]
    ring
  · have hleft :
        ∑ i : Fin (m + 2), partitionStep r i * f i.castSucc =
          partitionStep r 0 * f 0 +
            ∑ j : Fin (m + 1), partitionStep r j.succ * f j.succ.castSucc := by
      rw [Fin.sum_univ_succ]
      simp
    have hright :
        ∑ i : Fin (m + 2), partitionStep r i * f i.succ =
          (∑ j : Fin (m + 1), partitionStep r j.castSucc * f j.castSucc.succ) +
            partitionStep r (Fin.last (m + 1)) * f (Fin.last (m + 2)) := by
      rw [Fin.sum_univ_castSucc]
      simp
    have hrhs :
        ∑ i : Fin (m + 3), trapezoidalWeight r i * f i =
          trapezoidalWeight r 0 * f 0 +
            (∑ j : Fin (m + 1), trapezoidalWeight r j.succ.castSucc * f j.succ.castSucc) +
            trapezoidalWeight r (Fin.last (m + 2)) * f (Fin.last (m + 2)) := by
      rw [Fin.sum_univ_castSucc, Fin.sum_univ_succ]
      simp [Fin.castSucc_zero, add_assoc]
    rw [hleft, hright, hrhs]
    have hmid :
        ∑ j : Fin (m + 1),
            ((1 / 2 : ℝ) *
              (partitionStep r j.succ * f j.succ.castSucc +
                partitionStep r j.castSucc * f j.castSucc.succ)) =
          ∑ j : Fin (m + 1), trapezoidalWeight r j.succ.castSucc * f j.succ.castSucc := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hidx : j.castSucc.succ = j.succ.castSucc := Fin.ext (by simp)
      have hj_pos : 0 < (j.succ.castSucc : ℕ) := by simp
      have hj_lt : (j.succ.castSucc : ℕ) < m + 2 := by
        simp only [Fin.val_castSucc, Fin.val_succ]
        exact Nat.add_lt_add_right j.2 1
      have hint := trapezoidalWeight_interior r (i := j.succ.castSucc) hj_pos hj_lt
      rw [hint, partitionStep_def, partitionStep_def, hidx]
      have ha : (⟨(j.succ.castSucc : ℕ) + 1, Nat.add_lt_add_right hj_lt 1⟩ : Fin (m + 3)) =
          j.succ.succ := Fin.ext (by simp)
      have hb : (⟨(j.succ.castSucc : ℕ) - 1, by omega⟩ : Fin (m + 3)) =
          j.castSucc.castSucc := Fin.ext (by simp)
      rw [ha, hb]
      ring
    have h0_eq :
        (1 / 2 : ℝ) * (partitionStep r 0 * f 0) = trapezoidalWeight r 0 * f 0 := by
      rw [trapezoidalWeight_zero, partitionStep_def]
      have hsucc0 : (0 : Fin (m + 2)).succ = (1 : Fin (m + 3)) := rfl
      have hcast0 : (0 : Fin (m + 2)).castSucc = (0 : Fin (m + 3)) := rfl
      rw [hsucc0, hcast0]
      ring
    have hlast_eq :
        (1 / 2 : ℝ) * (partitionStep r (Fin.last (m + 1)) * f (Fin.last (m + 2))) =
          trapezoidalWeight r (Fin.last (m + 2)) * f (Fin.last (m + 2)) := by
      rw [trapezoidalWeight_last, partitionStep_def]
      have hlast_succ : (Fin.last (m + 1)).succ = Fin.last (m + 2) := Fin.succ_last (m + 1)
      have hlast_cast : (Fin.last (m + 1)).castSucc = (⟨m + 1, by omega⟩ : Fin (m + 3)) := by
        ext; simp
      rw [hlast_succ, hlast_cast]
      ring
    have hlin :
        (1 / 2 : ℝ) *
            ((partitionStep r 0 * f 0 +
                ∑ j : Fin (m + 1), partitionStep r j.succ * f j.succ.castSucc) +
              ((∑ j : Fin (m + 1), partitionStep r j.castSucc * f j.castSucc.succ) +
                partitionStep r (Fin.last (m + 1)) * f (Fin.last (m + 2)))) =
          (1 / 2 : ℝ) * (partitionStep r 0 * f 0) +
            (1 / 2 : ℝ) *
              ((∑ j : Fin (m + 1), partitionStep r j.succ * f j.succ.castSucc) +
                ∑ j : Fin (m + 1), partitionStep r j.castSucc * f j.castSucc.succ) +
            (1 / 2 : ℝ) * (partitionStep r (Fin.last (m + 1)) * f (Fin.last (m + 2))) := by
      ring
    rw [hlin, ← Finset.sum_add_distrib, Finset.mul_sum, h0_eq, hmid, hlast_eq]

/-- The sum of the composite trapezoidal weights equals `r (Fin.last (M + 1)) - r 0`. -/
theorem sum_trapezoidalWeight_eq_sub {M : ℕ} (r : Fin (M + 2) → ℝ) :
    ∑ i : Fin (M + 2), trapezoidalWeight r i = r (Fin.last (M + 1)) - r 0 := by
  have h := compositeTrapSum_eq_weightedSum r (fun _ ↦ (1 : ℝ))
  simp only [mul_one] at h
  rw [← h]
  have h2 : ∑ i : Fin (M + 1), partitionStep r i * ((1 : ℝ) + 1) =
      2 * ∑ i : Fin (M + 1), partitionStep r i := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ by ring
  rw [h2, ← mul_assoc]
  norm_num
  exact sum_partitionStep r

/-- For any unit partition `r` of `[0, 1]`, the composite trapezoidal weights sum to `1`. -/
theorem sum_trapezoidalWeight {M : ℕ} {r : Fin (M + 2) → ℝ} (hr : IsUnitPartition r) :
    ∑ i : Fin (M + 2), trapezoidalWeight r i = 1 := by
  rw [sum_trapezoidalWeight_eq_sub, hr.2.1, hr.2.2, sub_zero]

end TrapezoidalRule

/-! ### 2. Discrete Rigid Alignment Energy, Cross-Covariance `A`, and `KU3` Optimality -/

section RigidAlignment

/-- Discretized 1D slice rigid-alignment energy `F_j` along parameter slice `j`, computed by the
composite trapezoidal rule over `r : Fin (M + 2) → ℝ` for the squared discrepancy
`‖q₁(r_i, t_j) - R q₂(r_i, t_j)‖²`. -/
def sliceRigidEnergy {M N : ℕ} (r : Fin (M + 2) → ℝ)
    (q₁ q₂ : Fin (M + 2) → Fin (N + 2) → EuclideanSpace ℝ (Fin 3))
    (j : Fin (N + 2)) (R : specialOrthogonalGroup (Fin 3) ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∑ i : Fin (M + 1), partitionStep r i *
    (‖q₁ i.castSucc j - (R : Matrix (Fin 3) (Fin 3) ℝ).toEuclideanLin (q₂ i.castSucc j)‖ ^ 2 +
      ‖q₁ i.succ j - (R : Matrix (Fin 3) (Fin 3) ℝ).toEuclideanLin (q₂ i.succ j)‖ ^ 2)

/-- Definitional expansion of `Papers.arxiv_2409_16462.sliceRigidEnergy`. -/
theorem sliceRigidEnergy_def {M N : ℕ} (r : Fin (M + 2) → ℝ)
    (q₁ q₂ : Fin (M + 2) → Fin (N + 2) → EuclideanSpace ℝ (Fin 3))
    (j : Fin (N + 2)) (R : specialOrthogonalGroup (Fin 3) ℝ) :
    sliceRigidEnergy r q₁ q₂ j R =
      (1 / 2 : ℝ) * ∑ i : Fin (M + 1), partitionStep r i *
        (‖q₁ i.castSucc j -
            (R : Matrix (Fin 3) (Fin 3) ℝ).toEuclideanLin (q₂ i.castSucc j)‖ ^ 2 +
          ‖q₁ i.succ j -
            (R : Matrix (Fin 3) (Fin 3) ℝ).toEuclideanLin (q₂ i.succ j)‖ ^ 2) := rfl

/-- Weighted-sum form of `sliceRigidEnergy`:
`sliceRigidEnergy r q₁ q₂ j R = ∑ i, Δr̃_i * ‖q₁ i j - R (q₂ i j)‖²`. -/
theorem sliceRigidEnergy_eq_weightedSum {M N : ℕ} (r : Fin (M + 2) → ℝ)
    (q₁ q₂ : Fin (M + 2) → Fin (N + 2) → EuclideanSpace ℝ (Fin 3))
    (j : Fin (N + 2)) (R : specialOrthogonalGroup (Fin 3) ℝ) :
    sliceRigidEnergy r q₁ q₂ j R =
      ∑ i : Fin (M + 2), trapezoidalWeight r i *
        ‖q₁ i j - (R : Matrix (Fin 3) (Fin 3) ℝ).toEuclideanLin (q₂ i j)‖ ^ 2 :=
  compositeTrapSum_eq_weightedSum r
    (fun i ↦ ‖q₁ i j - (R : Matrix (Fin 3) (Fin 3) ℝ).toEuclideanLin (q₂ i j)‖ ^ 2)

/-- Discretized 2D surface rigid-alignment energy `F(R)` over the grid `(r, t)`, obtained by
integrating `sliceRigidEnergy` along `t` via the composite trapezoidal rule. -/
def rigidAlignEnergy {M N : ℕ} (r : Fin (M + 2) → ℝ) (t : Fin (N + 2) → ℝ)
    (q₁ q₂ : Fin (M + 2) → Fin (N + 2) → EuclideanSpace ℝ (Fin 3))
    (R : specialOrthogonalGroup (Fin 3) ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∑ j : Fin (N + 1), partitionStep t j *
    (sliceRigidEnergy r q₁ q₂ j.succ R + sliceRigidEnergy r q₁ q₂ j.castSucc R)

/-- Definitional expansion of `Papers.arxiv_2409_16462.rigidAlignEnergy`. -/
theorem rigidAlignEnergy_def {M N : ℕ} (r : Fin (M + 2) → ℝ) (t : Fin (N + 2) → ℝ)
    (q₁ q₂ : Fin (M + 2) → Fin (N + 2) → EuclideanSpace ℝ (Fin 3))
    (R : specialOrthogonalGroup (Fin 3) ℝ) :
    rigidAlignEnergy r t q₁ q₂ R =
      (1 / 2 : ℝ) * ∑ j : Fin (N + 1), partitionStep t j *
        (sliceRigidEnergy r q₁ q₂ j.succ R + sliceRigidEnergy r q₁ q₂ j.castSucc R) := rfl

/-- Weighted-sum slice reindexing of `rigidAlignEnergy`:
`rigidAlignEnergy r t q₁ q₂ R = ∑ j, Δt̃_j * sliceRigidEnergy r q₁ q₂ j R`. -/
theorem rigidAlignEnergy_eq_weightedSum_slice {M N : ℕ} (r : Fin (M + 2) → ℝ)
    (t : Fin (N + 2) → ℝ) (q₁ q₂ : Fin (M + 2) → Fin (N + 2) → EuclideanSpace ℝ (Fin 3))
    (R : specialOrthogonalGroup (Fin 3) ℝ) :
    rigidAlignEnergy r t q₁ q₂ R =
      ∑ j : Fin (N + 2), trapezoidalWeight t j * sliceRigidEnergy r q₁ q₂ j R := by
  rw [rigidAlignEnergy_def, ← compositeTrapSum_eq_weightedSum t
    (fun j ↦ sliceRigidEnergy r q₁ q₂ j R)]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ by ring

/-- Double weighted-sum representation of `rigidAlignEnergy`:
`rigidAlignEnergy r t q₁ q₂ R = ∑ j, Δt̃_j * ∑ i, Δr̃_i * ‖q₁ i j - R (q₂ i j)‖²`. -/
theorem rigidAlignEnergy_eq_weightedSum {M N : ℕ} (r : Fin (M + 2) → ℝ) (t : Fin (N + 2) → ℝ)
    (q₁ q₂ : Fin (M + 2) → Fin (N + 2) → EuclideanSpace ℝ (Fin 3))
    (R : specialOrthogonalGroup (Fin 3) ℝ) :
    rigidAlignEnergy r t q₁ q₂ R =
      ∑ j : Fin (N + 2), trapezoidalWeight t j *
        ∑ i : Fin (M + 2), trapezoidalWeight r i *
          ‖q₁ i j - (R : Matrix (Fin 3) (Fin 3) ℝ).toEuclideanLin (q₂ i j)‖ ^ 2 := by
  rw [rigidAlignEnergy_eq_weightedSum_slice]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [sliceRigidEnergy_eq_weightedSum]

/-- Nonnegativity of `rigidAlignEnergy` on strictly increasing grids. -/
theorem rigidAlignEnergy_nonneg {M N : ℕ} {r : Fin (M + 2) → ℝ} {t : Fin (N + 2) → ℝ}
    (hr : StrictMono r) (ht : StrictMono t)
    (q₁ q₂ : Fin (M + 2) → Fin (N + 2) → EuclideanSpace ℝ (Fin 3))
    (R : specialOrthogonalGroup (Fin 3) ℝ) :
    0 ≤ rigidAlignEnergy r t q₁ q₂ R := by
  rw [rigidAlignEnergy_eq_weightedSum]
  refine Finset.sum_nonneg fun j _ ↦ mul_nonneg (trapezoidalWeight_pos ht j).le ?_
  exact Finset.sum_nonneg fun i _ ↦
    mul_nonneg (trapezoidalWeight_pos hr i).le (sq_nonneg _)

/-- The `3 × 3` trapezoidal-weighted cross-covariance matrix
`A_{k, l} = ∑ j, Δt̃_j * ∑ i, Δr̃_i * (q₁ i j k * q₂ i j l)` for discrete rigid surface
alignment. -/
def rigidAlignMatrix {M N : ℕ} (r : Fin (M + 2) → ℝ) (t : Fin (N + 2) → ℝ)
    (q₁ q₂ : Fin (M + 2) → Fin (N + 2) → EuclideanSpace ℝ (Fin 3)) :
    Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun k l ↦
    ∑ j : Fin (N + 2), trapezoidalWeight t j *
      ∑ i : Fin (M + 2), trapezoidalWeight r i * (q₁ i j k * q₂ i j l)

/-- Definitional expansion of `Papers.arxiv_2409_16462.rigidAlignMatrix`. -/
theorem rigidAlignMatrix_def {M N : ℕ} (r : Fin (M + 2) → ℝ) (t : Fin (N + 2) → ℝ)
    (q₁ q₂ : Fin (M + 2) → Fin (N + 2) → EuclideanSpace ℝ (Fin 3)) :
    rigidAlignMatrix r t q₁ q₂ =
      Matrix.of fun k l ↦
        ∑ j : Fin (N + 2), trapezoidalWeight t j *
          ∑ i : Fin (M + 2), trapezoidalWeight r i * (q₁ i j k * q₂ i j l) := rfl

@[simp, grind =]
theorem rigidAlignMatrix_apply {M N : ℕ} (r : Fin (M + 2) → ℝ) (t : Fin (N + 2) → ℝ)
    (q₁ q₂ : Fin (M + 2) → Fin (N + 2) → EuclideanSpace ℝ (Fin 3)) (k l : Fin 3) :
    rigidAlignMatrix r t q₁ q₂ k l =
      ∑ j : Fin (N + 2), trapezoidalWeight t j *
        ∑ i : Fin (M + 2), trapezoidalWeight r i * (q₁ i j k * q₂ i j l) := rfl

/-- Exact identification of `rigidAlignMatrix` with `Matrix.weightedCrossCov` over the product
grid `Fin (M + 2) × Fin (N + 2)` with product trapezoidal weights `Δr̃_i * Δt̃_j`. -/
theorem rigidAlignMatrix_eq_weightedCrossCov {M N : ℕ} (r : Fin (M + 2) → ℝ)
    (t : Fin (N + 2) → ℝ) (q₁ q₂ : Fin (M + 2) → Fin (N + 2) → EuclideanSpace ℝ (Fin 3)) :
    rigidAlignMatrix r t q₁ q₂ =
      Matrix.weightedCrossCov
        (fun p : Fin (M + 2) × Fin (N + 2) ↦ trapezoidalWeight r p.1 * trapezoidalWeight t p.2)
        (fun p ↦ q₁ p.1 p.2)
        (fun p ↦ q₂ p.1 p.2) := by
  ext k l
  rw [rigidAlignMatrix_apply, Matrix.weightedCrossCov_apply, Fintype.sum_prod_type_right]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ by ring

/-- **Quadratic trace expansion of `rigidAlignEnergy`**: for any `R ∈ SO(3)`,
`rigidAlignEnergy r t q₁ q₂ R = ∑ j, Δt̃_j * ∑ i, Δr̃_i * (‖q₁ i j‖² + ‖q₂ i j‖²) - 2 * tr(R Aᵀ)`,
where `A = rigidAlignMatrix r t q₁ q₂`. -/
theorem rigidAlignEnergy_eq_const_sub_two_trace {M N : ℕ} (r : Fin (M + 2) → ℝ)
    (t : Fin (N + 2) → ℝ) (q₁ q₂ : Fin (M + 2) → Fin (N + 2) → EuclideanSpace ℝ (Fin 3))
    (R : specialOrthogonalGroup (Fin 3) ℝ) :
    rigidAlignEnergy r t q₁ q₂ R =
      (∑ j : Fin (N + 2), trapezoidalWeight t j *
        ∑ i : Fin (M + 2), trapezoidalWeight r i * (‖q₁ i j‖ ^ 2 + ‖q₂ i j‖ ^ 2)) -
      2 * ((R : Matrix (Fin 3) (Fin 3) ℝ) * (rigidAlignMatrix r t q₁ q₂)ᵀ).trace := by
  have hR_orth : (R : Matrix (Fin 3) (Fin 3) ℝ) ∈ orthogonalGroup (Fin 3) ℝ :=
    (mem_specialOrthogonalGroup_iff.mp R.2).1
  have hcov := Matrix.sum_weighted_norm_sub_toEuclideanLin_sq
    (fun p : Fin (M + 2) × Fin (N + 2) ↦ trapezoidalWeight r p.1 * trapezoidalWeight t p.2)
    (fun p ↦ q₁ p.1 p.2) (fun p ↦ q₂ p.1 p.2) hR_orth
  rw [← rigidAlignMatrix_eq_weightedCrossCov] at hcov
  have hlhs :
      rigidAlignEnergy r t q₁ q₂ R =
        ∑ p : Fin (M + 2) × Fin (N + 2),
          (trapezoidalWeight r p.1 * trapezoidalWeight t p.2) *
            ‖q₁ p.1 p.2 - (R : Matrix (Fin 3) (Fin 3) ℝ).toEuclideanLin (q₂ p.1 p.2)‖ ^ 2 := by
    rw [rigidAlignEnergy_eq_weightedSum, Fintype.sum_prod_type_right]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ by ring
  have hconst :
      ∑ p : Fin (M + 2) × Fin (N + 2),
          (trapezoidalWeight r p.1 * trapezoidalWeight t p.2) *
            (‖q₁ p.1 p.2‖ ^ 2 + ‖q₂ p.1 p.2‖ ^ 2) =
        ∑ j : Fin (N + 2), trapezoidalWeight t j *
          ∑ i : Fin (M + 2), trapezoidalWeight r i * (‖q₁ i j‖ ^ 2 + ‖q₂ i j‖ ^ 2) := by
    rw [Fintype.sum_prod_type_right]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hlhs, hcov, hconst]

/-- **Equivalence of energy minimization and trace maximization**: for `R₁, R₂ ∈ SO(3)` and
`A = rigidAlignMatrix r t q₁ q₂`, `rigidAlignEnergy r t q₁ q₂ R₁ ≤ rigidAlignEnergy r t q₁ q₂ R₂`
if and only if `tr(R₂ Aᵀ) ≤ tr(R₁ Aᵀ)`. -/
theorem rigidAlignEnergy_le_iff_trace_ge {M N : ℕ} (r : Fin (M + 2) → ℝ)
    (t : Fin (N + 2) → ℝ) (q₁ q₂ : Fin (M + 2) → Fin (N + 2) → EuclideanSpace ℝ (Fin 3))
    (R₁ R₂ : specialOrthogonalGroup (Fin 3) ℝ) :
    rigidAlignEnergy r t q₁ q₂ R₁ ≤ rigidAlignEnergy r t q₁ q₂ R₂ ↔
      ((R₂ : Matrix (Fin 3) (Fin 3) ℝ) * (rigidAlignMatrix r t q₁ q₂)ᵀ).trace ≤
        ((R₁ : Matrix (Fin 3) (Fin 3) ℝ) * (rigidAlignMatrix r t q₁ q₂)ᵀ).trace := by
  rw [rigidAlignEnergy_eq_const_sub_two_trace r t q₁ q₂ R₁,
    rigidAlignEnergy_eq_const_sub_two_trace r t q₁ q₂ R₂]
  constructor <;> intro h <;> linarith

/-- Bundled `SO(3)` Kabsch–Umeyama rotation constructed from a `3 × 3` full SVD `D : FullSVD 3 3`
with orthogonal factors `D.U, D.V ∈ O(3)`. -/
def ku3Rotation (D : FullSVD 3 3)
    (hU : D.U ∈ orthogonalGroup (Fin 3) ℝ) (hV : D.V ∈ orthogonalGroup (Fin 3) ℝ) :
    specialOrthogonalGroup (Fin 3) ℝ :=
  ⟨kabschRotation D.U D.V, kabschRotation_mem_specialOrthogonalGroup hU hV⟩

/-- Definitional expansion of `Papers.arxiv_2409_16462.ku3Rotation`. -/
theorem ku3Rotation_def (D : FullSVD 3 3)
    (hU : D.U ∈ orthogonalGroup (Fin 3) ℝ) (hV : D.V ∈ orthogonalGroup (Fin 3) ℝ) :
    ku3Rotation D hU hV =
      ⟨kabschRotation D.U D.V, kabschRotation_mem_specialOrthogonalGroup hU hV⟩ := rfl

@[simp, grind =]
theorem coe_ku3Rotation (D : FullSVD 3 3)
    (hU : D.U ∈ orthogonalGroup (Fin 3) ℝ) (hV : D.V ∈ orthogonalGroup (Fin 3) ℝ) :
    ((ku3Rotation D hU hV : specialOrthogonalGroup (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ) =
      kabschRotation D.U D.V := rfl

/-- Optimal trace value `tr(kabschRotation D.U D.V * Aᵀ)` associated with a `3 × 3` SVD `D` and
matrix `A`. -/
def ku3MaxTrace (D : FullSVD 3 3) (A : Matrix (Fin 3) (Fin 3) ℝ) : ℝ :=
  (kabschRotation D.U D.V * Aᵀ).trace

/-- Closed-form singular-value expression for `ku3MaxTrace`: for any full SVD `D` of `A`,
`ku3MaxTrace D A = D.s 0 + D.s 1 + kabschSign D.U D.V * D.s 2`. -/
theorem ku3MaxTrace_eq {D : FullSVD 3 3} {A : Matrix (Fin 3) (Fin 3) ℝ} (hD : D.IsFullSVD A) :
    ku3MaxTrace D A =
      D.s (0 : Fin 3) + D.s (1 : Fin 3) + kabschSign D.U D.V * D.s (2 : Fin 3) :=
  trace_kabschRotation_mul_transpose_fin_three hD

/-- **Global trace optimality of `ku3Rotation`**: for any full SVD `D` of a `3 × 3` matrix `A`,
`ku3Rotation D` maximizes `R ↦ tr(R Aᵀ)` over `SO(3)`. -/
theorem ku3Rotation_maximizes_trace {D : FullSVD 3 3} {A : Matrix (Fin 3) (Fin 3) ℝ}
    (hD : D.IsFullSVD A) (R : specialOrthogonalGroup (Fin 3) ℝ) :
    ((R : Matrix (Fin 3) (Fin 3) ℝ) * Aᵀ).trace ≤
      ((ku3Rotation D hD.1 hD.2.1 : Matrix (Fin 3) (Fin 3) ℝ) * Aᵀ).trace :=
  trace_mul_transpose_le_kabschRotation hD R.2

/-- **Global optimality of `ku3Rotation` for discrete rigid surface alignment**: if `D` is any
full SVD of `rigidAlignMatrix r t q₁ q₂`, then `ku3Rotation D` minimizes
`rigidAlignEnergy r t q₁ q₂` over `SO(3)`. -/
theorem ku3Rotation_minimizes_rigidAlignEnergy {M N : ℕ} (r : Fin (M + 2) → ℝ)
    (t : Fin (N + 2) → ℝ) (q₁ q₂ : Fin (M + 2) → Fin (N + 2) → EuclideanSpace ℝ (Fin 3))
    {D : FullSVD 3 3} (hD : D.IsFullSVD (rigidAlignMatrix r t q₁ q₂))
    (R : specialOrthogonalGroup (Fin 3) ℝ) :
    rigidAlignEnergy r t q₁ q₂ (ku3Rotation D hD.1 hD.2.1) ≤ rigidAlignEnergy r t q₁ q₂ R := by
  rw [rigidAlignEnergy_le_iff_trace_ge]
  exact ku3Rotation_maximizes_trace hD R

/-- Unconditional existence of an optimal `SO(3)` rotation minimizing
`rigidAlignEnergy r t q₁ q₂`. -/
theorem exists_ku3Rotation_minimizer {M N : ℕ} (r : Fin (M + 2) → ℝ) (t : Fin (N + 2) → ℝ)
    (q₁ q₂ : Fin (M + 2) → Fin (N + 2) → EuclideanSpace ℝ (Fin 3)) :
    ∃ R_opt : specialOrthogonalGroup (Fin 3) ℝ,
      ∀ R : specialOrthogonalGroup (Fin 3) ℝ,
        rigidAlignEnergy r t q₁ q₂ R_opt ≤ rigidAlignEnergy r t q₁ q₂ R := by
  obtain ⟨D, hD⟩ := exists_fullSVD (rigidAlignMatrix r t q₁ q₂)
  exact ⟨ku3Rotation D hD.1 hD.2.1, ku3Rotation_minimizes_rigidAlignEnergy r t q₁ q₂ hD⟩

end RigidAlignment

/-! ### 3. Section 7: Rotation-Swap Symmetry and `Procedure DP-surface-min` -/

section DPSurfaceMin

private lemma norm_toEuclideanLin_specialOrthogonal (R : specialOrthogonalGroup (Fin 3) ℝ)
    (v : EuclideanSpace ℝ (Fin 3)) :
    ‖(R : Matrix (Fin 3) (Fin 3) ℝ).toEuclideanLin v‖ = ‖v‖ := by
  have hR : (R : Matrix (Fin 3) (Fin 3) ℝ) ∈ orthogonalGroup (Fin 3) ℝ :=
    (mem_specialOrthogonalGroup_iff.mp R.2).1
  have hsq : ‖(R : Matrix (Fin 3) (Fin 3) ℝ).toEuclideanLin v‖ ^ 2 = ‖v‖ ^ 2 := by
    have hdot := (Matrix.mem_orthogonalGroup_iff_dotProduct_mulVec.mp hR) v.ofLp v.ofLp
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    simpa only [Real.norm_eq_abs, sq_abs, toEuclideanLin, toLpLin_apply, WithLp.ofLp_toLp,
      dotProduct, ← sq] using hdot
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

private lemma specialOrthogonal_inv_toEuclideanLin_apply (R : specialOrthogonalGroup (Fin 3) ℝ)
    (v : EuclideanSpace ℝ (Fin 3)) :
    ((R⁻¹ : specialOrthogonalGroup (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ).toEuclideanLin
        ((R : Matrix (Fin 3) (Fin 3) ℝ).toEuclideanLin v) = v := by
  have hmul :
      ((R⁻¹ : specialOrthogonalGroup (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ) *
        (R : Matrix (Fin 3) (Fin 3) ℝ) = 1 :=
    congrArg Subtype.val (inv_mul_cancel R)
  calc
    ((R⁻¹ : specialOrthogonalGroup (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ).toEuclideanLin
        ((R : Matrix (Fin 3) (Fin 3) ℝ).toEuclideanLin v)
        = (((R⁻¹ : specialOrthogonalGroup (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ) *
            (R : Matrix (Fin 3) (Fin 3) ℝ)).toEuclideanLin v := by
          simp only [toEuclideanLin, toLpLin_mul_same, LinearMap.comp_apply]
    _ = (1 : Matrix (Fin 3) (Fin 3) ℝ).toEuclideanLin v := by rw [hmul]
    _ = v := by simp [toEuclideanLin]

/-- **Discrete rotation-swap identity**: for any grids `(r, t)`, discrete surfaces `q₁, q₂`, and
rotation `R ∈ SO(3)`, rotating `q₂` by `R` yields the exact same rigid-alignment energy as
swapping the surfaces and rotating `q₁` by `R⁻¹`:
`rigidAlignEnergy r t q₁ q₂ R = rigidAlignEnergy r t q₂ q₁ R⁻¹`. -/
theorem rigidAlignEnergy_inv_swap {M N : ℕ} (r : Fin (M + 2) → ℝ) (t : Fin (N + 2) → ℝ)
    (q₁ q₂ : Fin (M + 2) → Fin (N + 2) → EuclideanSpace ℝ (Fin 3))
    (R : specialOrthogonalGroup (Fin 3) ℝ) :
    rigidAlignEnergy r t q₁ q₂ R = rigidAlignEnergy r t q₂ q₁ R⁻¹ := by
  rw [rigidAlignEnergy_eq_weightedSum, rigidAlignEnergy_eq_weightedSum]
  refine Finset.sum_congr rfl fun j _ ↦ congrArg (trapezoidalWeight t j * ·) ?_
  refine Finset.sum_congr rfl fun i _ ↦ congrArg (trapezoidalWeight r i * ·) ?_
  have hiso := norm_toEuclideanLin_specialOrthogonal R⁻¹
    (q₁ i j - (R : Matrix (Fin 3) (Fin 3) ℝ).toEuclideanLin (q₂ i j))
  rw [map_sub, specialOrthogonal_inv_toEuclideanLin_apply, norm_sub_rev] at hiso
  rw [← hiso]

/-- Trapezoidal-weighted discrete `L²` energy between two 1D slices along a grid
`r : Fin (M + 2) → ℝ`: `∑ i, Δr̃_i * ‖q₁Slice i - q₂Slice i‖²`. -/
def discreteSliceEnergy {M : ℕ} (r : Fin (M + 2) → ℝ)
    (q₁Slice q₂Slice : Fin (M + 2) → EuclideanSpace ℝ (Fin 3)) : ℝ :=
  ∑ i : Fin (M + 2), trapezoidalWeight r i * ‖q₁Slice i - q₂Slice i‖ ^ 2

/-- Definitional expansion of `Papers.arxiv_2409_16462.discreteSliceEnergy`. -/
theorem discreteSliceEnergy_def {M : ℕ} (r : Fin (M + 2) → ℝ)
    (q₁Slice q₂Slice : Fin (M + 2) → EuclideanSpace ℝ (Fin 3)) :
    discreteSliceEnergy r q₁Slice q₂Slice =
      ∑ i : Fin (M + 2), trapezoidalWeight r i * ‖q₁Slice i - q₂Slice i‖ ^ 2 := rfl

/-- Total trapezoidal-weighted discrete `L²` energy between two surfaces `q₁, q₂` on the product
grid `(r, t)`: `∑ j, Δt̃_j * ∑ i, Δr̃_i * ‖q₁ i j - q₂ i j‖²`. -/
def discreteSurfaceEnergy {M N : ℕ} (r : Fin (M + 2) → ℝ) (t : Fin (N + 2) → ℝ)
    (q₁ q₂ : Fin (M + 2) → Fin (N + 2) → EuclideanSpace ℝ (Fin 3)) : ℝ :=
  ∑ j : Fin (N + 2), trapezoidalWeight t j *
    ∑ i : Fin (M + 2), trapezoidalWeight r i * ‖q₁ i j - q₂ i j‖ ^ 2

/-- Definitional expansion of `Papers.arxiv_2409_16462.discreteSurfaceEnergy`. -/
theorem discreteSurfaceEnergy_def {M N : ℕ} (r : Fin (M + 2) → ℝ) (t : Fin (N + 2) → ℝ)
    (q₁ q₂ : Fin (M + 2) → Fin (N + 2) → EuclideanSpace ℝ (Fin 3)) :
    discreteSurfaceEnergy r t q₁ q₂ =
      ∑ j : Fin (N + 2), trapezoidalWeight t j *
        ∑ i : Fin (M + 2), trapezoidalWeight r i * ‖q₁ i j - q₂ i j‖ ^ 2 := rfl

/-- Slice decomposition of `discreteSurfaceEnergy` as the `t`-weighted sum of slicewise energies
`discreteSliceEnergy`. -/
theorem discreteSurfaceEnergy_eq_sum_slice {M N : ℕ} (r : Fin (M + 2) → ℝ) (t : Fin (N + 2) → ℝ)
    (q₁ q₂ : Fin (M + 2) → Fin (N + 2) → EuclideanSpace ℝ (Fin 3)) :
    discreteSurfaceEnergy r t q₁ q₂ =
      ∑ j : Fin (N + 2),
        trapezoidalWeight t j * discreteSliceEnergy r (fun i ↦ q₁ i j) (fun i ↦ q₂ i j) :=
  rfl

/-- Nonnegativity of `discreteSurfaceEnergy` on strictly increasing grids. -/
theorem discreteSurfaceEnergy_nonneg {M N : ℕ} {r : Fin (M + 2) → ℝ} {t : Fin (N + 2) → ℝ}
    (hr : StrictMono r) (ht : StrictMono t)
    (q₁ q₂ : Fin (M + 2) → Fin (N + 2) → EuclideanSpace ℝ (Fin 3)) :
    0 ≤ discreteSurfaceEnergy r t q₁ q₂ := by
  rw [discreteSurfaceEnergy_def]
  refine Finset.sum_nonneg fun j _ ↦ mul_nonneg (trapezoidalWeight_pos ht j).le ?_
  exact Finset.sum_nonneg fun i _ ↦
    mul_nonneg (trapezoidalWeight_pos hr i).le (sq_nonneg _)

/-- Rotating the first surface `q₁` by `R ∈ SO(3)` and evaluating `discreteSurfaceEnergy` against
`q₂` equals `rigidAlignEnergy r t q₂ q₁ R`. -/
theorem discreteSurfaceEnergy_rotate_eq_rigidAlignEnergy {M N : ℕ} (r : Fin (M + 2) → ℝ)
    (t : Fin (N + 2) → ℝ) (q₁ q₂ : Fin (M + 2) → Fin (N + 2) → EuclideanSpace ℝ (Fin 3))
    (R : specialOrthogonalGroup (Fin 3) ℝ) :
    discreteSurfaceEnergy r t
        (fun i j ↦ (R : Matrix (Fin 3) (Fin 3) ℝ).toEuclideanLin (q₁ i j)) q₂ =
      rigidAlignEnergy r t q₂ q₁ R := by
  rw [discreteSurfaceEnergy_def, rigidAlignEnergy_eq_weightedSum]
  refine Finset.sum_congr rfl fun j _ ↦ congrArg (trapezoidalWeight t j * ·) ?_
  refine Finset.sum_congr rfl fun i _ ↦ congrArg (trapezoidalWeight r i * ·) ?_
  rw [norm_sub_rev]

/-- **Two-stage monotone energy descent of an alternating alignment step**: on a strictly
increasing grid `t`, if `R₁ = ku3Rotation D` comes from a full SVD `D` of
`rigidAlignMatrix r t q₂Prev q₁` and for every slice `j` the updated slice `q₂Next · j` does not
increase `discreteSliceEnergy` relative to `q₂Prev · j` against the rotated surface `R₁ q₁ · j`,
then `discreteSurfaceEnergy` decreases monotonically across both the `SO(3)` rotation update
(`R₀ ↦ R₁`) and the slicewise update (`q₂Prev ↦ q₂Next`). -/
theorem dpSurfaceMin_step_le {M N : ℕ} (r : Fin (M + 2) → ℝ) {t : Fin (N + 2) → ℝ}
    (ht : StrictMono t) (q₁ q₂Prev q₂Next : Fin (M + 2) → Fin (N + 2) → EuclideanSpace ℝ (Fin 3))
    (R₀ : specialOrthogonalGroup (Fin 3) ℝ) {D : FullSVD 3 3}
    (hD : D.IsFullSVD (rigidAlignMatrix r t q₂Prev q₁))
    (hslice : ∀ j : Fin (N + 2),
      discreteSliceEnergy r
        (fun i ↦ (ku3Rotation D hD.1 hD.2.1 : Matrix (Fin 3) (Fin 3) ℝ).toEuclideanLin (q₁ i j))
        (fun i ↦ q₂Next i j) ≤
      discreteSliceEnergy r
        (fun i ↦ (ku3Rotation D hD.1 hD.2.1 : Matrix (Fin 3) (Fin 3) ℝ).toEuclideanLin (q₁ i j))
        (fun i ↦ q₂Prev i j)) :
    discreteSurfaceEnergy r t
        (fun i j ↦ (ku3Rotation D hD.1 hD.2.1 : Matrix (Fin 3) (Fin 3) ℝ).toEuclideanLin (q₁ i j))
        q₂Next ≤
      discreteSurfaceEnergy r t
        (fun i j ↦ (ku3Rotation D hD.1 hD.2.1 : Matrix (Fin 3) (Fin 3) ℝ).toEuclideanLin (q₁ i j))
        q₂Prev ∧
    discreteSurfaceEnergy r t
        (fun i j ↦ (ku3Rotation D hD.1 hD.2.1 : Matrix (Fin 3) (Fin 3) ℝ).toEuclideanLin (q₁ i j))
        q₂Prev ≤
      discreteSurfaceEnergy r t
        (fun i j ↦ (R₀ : Matrix (Fin 3) (Fin 3) ℝ).toEuclideanLin (q₁ i j))
        q₂Prev := by
  constructor
  · rw [discreteSurfaceEnergy_eq_sum_slice, discreteSurfaceEnergy_eq_sum_slice]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    exact mul_le_mul_of_nonneg_left (hslice j) (trapezoidalWeight_pos ht j).le
  · rw [discreteSurfaceEnergy_rotate_eq_rigidAlignEnergy,
      discreteSurfaceEnergy_rotate_eq_rigidAlignEnergy]
    exact ku3Rotation_minimizes_rigidAlignEnergy r t q₂Prev q₁ hD R₀

/-- **Convergence and Cauchy termination of monotone alternating alignment**: for any sequence of
iterates `(R k, q₂ k)` whose energies `E k = discreteSurfaceEnergy r t (R k q₁) (q₂ k)` are
nonincreasing on strictly increasing grids `(r, t)`, the sequence `E` converges to a nonnegative
limit `E_inf ≥ 0`, and for every `tol > 0` the stopping condition `|E (k + 1) - E k| < tol` holds
for all sufficiently large `k`. -/
theorem dpSurfaceMin_tendsto {M N : ℕ} {r : Fin (M + 2) → ℝ} {t : Fin (N + 2) → ℝ}
    (hr : StrictMono r) (ht : StrictMono t)
    (q₁ : Fin (M + 2) → Fin (N + 2) → EuclideanSpace ℝ (Fin 3))
    (R : ℕ → specialOrthogonalGroup (Fin 3) ℝ)
    (q₂ : ℕ → Fin (M + 2) → Fin (N + 2) → EuclideanSpace ℝ (Fin 3))
    (hstep : ∀ k : ℕ,
      discreteSurfaceEnergy r t
          (fun i j ↦ (R (k + 1) : Matrix (Fin 3) (Fin 3) ℝ).toEuclideanLin (q₁ i j))
          (q₂ (k + 1)) ≤
        discreteSurfaceEnergy r t
          (fun i j ↦ (R k : Matrix (Fin 3) (Fin 3) ℝ).toEuclideanLin (q₁ i j))
          (q₂ k)) :
    let E : ℕ → ℝ := fun k ↦
      discreteSurfaceEnergy r t
        (fun i j ↦ (R k : Matrix (Fin 3) (Fin 3) ℝ).toEuclideanLin (q₁ i j)) (q₂ k)
    (∃ E_inf : ℝ, 0 ≤ E_inf ∧ Tendsto E atTop (𝓝 E_inf)) ∧
      ∀ tol : ℝ, 0 < tol → ∀ᶠ k in atTop, |E (k + 1) - E k| < tol := by
  intro E
  have hanti : Antitone E := antitone_nat_of_succ_le hstep
  have hnonneg : ∀ k : ℕ, 0 ≤ E k := fun k ↦
    discreteSurfaceEnergy_nonneg hr ht _ (q₂ k)
  have hbdd : BddBelow (Set.range E) := ⟨0, by rintro _ ⟨k, rfl⟩; exact hnonneg k⟩
  have htend : Tendsto E atTop (𝓝 (⨅ k, E k)) := tendsto_atTop_ciInf hanti hbdd
  have hlim_nonneg : 0 ≤ ⨅ k, E k := le_ciInf hnonneg
  refine ⟨⟨⨅ k, E k, hlim_nonneg, htend⟩, fun tol htol ↦ ?_⟩
  have hdiff : Tendsto (fun k ↦ E (k + 1) - E k) atTop (𝓝 0) := by
    have hcomp : Tendsto (fun k ↦ E (k + 1)) atTop (𝓝 (⨅ k, E k)) :=
      htend.comp (tendsto_add_atTop_nat 1)
    simpa only [sub_self] using hcomp.sub htend
  have hev := (Metric.tendsto_nhds.mp hdiff) tol htol
  filter_upwards [hev] with k hk
  simpa only [Real.dist_eq, sub_zero] using hk

end DPSurfaceMin

/-! ### 4. Explicit `2 × 2` Grid Non-Vacuity and Exact `KU3` Rotation-Recovery Witness -/

section Witnesses

/-- Canonical two-point unit partition `![0, 1] : Fin 2 → ℝ` (`M = 0`). -/
def twoPointGrid : Fin 2 → ℝ := ![0, 1]

/-- `twoPointGrid` is a valid strictly increasing partition of `[0, 1]`. -/
theorem isUnitPartition_twoPointGrid : IsUnitPartition twoPointGrid := by
  refine ⟨?_, rfl, rfl⟩
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp [twoPointGrid] at hij ⊢

/-- On `twoPointGrid`, both trapezoidal weights equal `1 / 2`. -/
theorem trapezoidalWeight_twoPointGrid (i : Fin 2) :
    trapezoidalWeight twoPointGrid i = 1 / 2 := by
  fin_cases i
  · simp [twoPointGrid]
  · change trapezoidalWeight twoPointGrid (Fin.last 1) = 1 / 2
    rw [trapezoidalWeight_last]
    simp [twoPointGrid]

/-- Explicit `2 × 2` grid non-vacuity and exact `KU3` rotation recovery witness:
taking `P ∈ SO(3)` to be the cyclic coordinate permutation `(x, y, z) ↦ (z, x, y)`, defining a
3D vector field `q₂` on the `2 × 2` grid spanning all three coordinate axes, and setting
`q₁ = P q₂`, the cross-covariance matrix is `rigidAlignMatrix = (1 / 4) • P`, its explicit full
SVD produces `ku3Rotation = P` with `ku3MaxTrace = 3 / 4`, and `rigidAlignEnergy` attains exact
global minimum `0` at `P` (strictly below `rigidAlignEnergy ... 1 = 3 / 2`). -/
theorem ku3Rotation_recovers_cyclicPerm_twoPointGrid :
    let Pmat : Matrix (Fin 3) (Fin 3) ℝ :=
      Matrix.of ![![0, 0, 1], ![1, 0, 0], ![0, 1, 0]]
    ∃ hP : Pmat ∈ specialOrthogonalGroup (Fin 3) ℝ,
      let P : specialOrthogonalGroup (Fin 3) ℝ := ⟨Pmat, hP⟩
      let q₂ : Fin 2 → Fin 2 → EuclideanSpace ℝ (Fin 3) := fun i j ↦
        if (i : ℕ) = 0 ∧ (j : ℕ) = 0 then EuclideanSpace.single 0 1
        else if (i : ℕ) = 0 ∧ (j : ℕ) = 1 then EuclideanSpace.single 1 1
        else if (i : ℕ) = 1 ∧ (j : ℕ) = 0 then EuclideanSpace.single 2 1
        else 0
      let q₁ : Fin 2 → Fin 2 → EuclideanSpace ℝ (Fin 3) :=
        fun i j ↦ Pmat.toEuclideanLin (q₂ i j)
      rigidAlignMatrix twoPointGrid twoPointGrid q₁ q₂ = (1 / 4 : ℝ) • Pmat ∧
      ∃ (D : FullSVD 3 3) (hD : D.IsFullSVD (rigidAlignMatrix twoPointGrid twoPointGrid q₁ q₂)),
        ku3Rotation D hD.1 hD.2.1 = P ∧
        ku3MaxTrace D (rigidAlignMatrix twoPointGrid twoPointGrid q₁ q₂) = 3 / 4 ∧
        rigidAlignEnergy twoPointGrid twoPointGrid q₁ q₂ P = 0 ∧
        rigidAlignEnergy twoPointGrid twoPointGrid q₁ q₂ 1 = 3 / 2 := by
  intro Pmat
  have hP_orth : Pmat ∈ orthogonalGroup (Fin 3) ℝ := by
    rw [mem_orthogonalGroup_iff]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Pmat, Matrix.mul_apply, Fin.sum_univ_three]
  have hP_det : Pmat.det = 1 := by
    rw [Matrix.det_fin_three]
    simp [Pmat]
  have hP : Pmat ∈ specialOrthogonalGroup (Fin 3) ℝ :=
    mem_specialOrthogonalGroup_iff.mpr ⟨hP_orth, hP_det⟩
  refine ⟨hP, ?_⟩
  intro P q₂ q₁
  have hA : rigidAlignMatrix twoPointGrid twoPointGrid q₁ q₂ = (1 / 4 : ℝ) • Pmat := by
    ext k l
    rw [rigidAlignMatrix_apply]
    simp only [trapezoidalWeight_twoPointGrid]
    fin_cases k <;> fin_cases l <;>
      simp [q₁, q₂, Pmat, toEuclideanLin, toLpLin_apply, dotProduct, Fin.sum_univ_three,
        EuclideanSpace.single] <;>
      norm_num
  let D : FullSVD 3 3 := ⟨Pmat, fun _ ↦ 1 / 4, 1⟩
  have hD : D.IsFullSVD (rigidAlignMatrix twoPointGrid twoPointGrid q₁ q₂) := by
    refine ⟨hP_orth, OneMemClass.one_mem _, fun _ ↦ by norm_num, antitone_const, ?_⟩
    rw [hA, FullSVD.eval_def]
    simp only [D, transpose_one, Matrix.mul_one]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Pmat, Matrix.mul_apply, Fin.sum_univ_three, FullSVD.sigmaMatrix_apply]
  have hsign : kabschSign D.U D.V = 1 := by
    rw [kabschSign_eq_det_mul hD.1 hD.2.1]
    simp [D, hP_det]
  have hku : ku3Rotation D hD.1 hD.2.1 = P := by
    ext i j
    simp only [coe_ku3Rotation, kabschRotation_def, hsign, kabschDiag_one]
    simp [D, P]
  have hmaxtr : ku3MaxTrace D (rigidAlignMatrix twoPointGrid twoPointGrid q₁ q₂) = 3 / 4 := by
    rw [ku3MaxTrace_eq hD, hsign]
    norm_num [D]
  have henergyP : rigidAlignEnergy twoPointGrid twoPointGrid q₁ q₂ P = 0 := by
    rw [rigidAlignEnergy_eq_weightedSum]
    refine Finset.sum_eq_zero fun j _ ↦ mul_eq_zero_of_right _ ?_
    refine Finset.sum_eq_zero fun i _ ↦ mul_eq_zero_of_right _ ?_
    simp [q₁, P]
  have henergy1 : rigidAlignEnergy twoPointGrid twoPointGrid q₁ q₂ 1 = 3 / 2 := by
    rw [rigidAlignEnergy_eq_const_sub_two_trace, hA]
    have htr1 : ((1 : Matrix (Fin 3) (Fin 3) ℝ) * ((1 / 4 : ℝ) • Pmat)ᵀ).trace = 0 := by
      rw [Matrix.one_mul, transpose_smul, trace_smul]
      simp [Pmat, Matrix.trace, Fin.sum_univ_three]
    have hnorm_sum :
        (∑ j : Fin 2, trapezoidalWeight twoPointGrid j *
          ∑ i : Fin 2, trapezoidalWeight twoPointGrid i * (‖q₁ i j‖ ^ 2 + ‖q₂ i j‖ ^ 2)) =
          3 / 2 := by
      have hq₁_norm : ∀ i j : Fin 2, ‖q₁ i j‖ = ‖q₂ i j‖ := fun i j ↦
        norm_toEuclideanLin_specialOrthogonal P (q₂ i j)
      simp only [hq₁_norm, Fin.sum_univ_two, trapezoidalWeight_twoPointGrid]
      have h00 : ‖q₂ 0 0‖ = 1 := by simp [q₂]
      have h01 : ‖q₂ 0 1‖ = 1 := by simp [q₂]
      have h10 : ‖q₂ 1 0‖ = 1 := by simp [q₂]
      have h11 : ‖q₂ 1 1‖ = 0 := by simp [q₂]
      rw [h00, h01, h10, h11]
      norm_num
    change (∑ j : Fin 2, trapezoidalWeight twoPointGrid j *
        ∑ i : Fin 2, trapezoidalWeight twoPointGrid i * (‖q₁ i j‖ ^ 2 + ‖q₂ i j‖ ^ 2)) -
      2 * ((1 : Matrix (Fin 3) (Fin 3) ℝ) * ((1 / 4 : ℝ) • Pmat)ᵀ).trace = 3 / 2
    rw [hnorm_sum, htr1]
    norm_num
  exact ⟨hA, D, hD, hku, hmaxtr, henergyP, henergy1⟩

end Witnesses

end Papers.arxiv_2409_16462
