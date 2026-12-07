module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ofir Lindenbaum, Amir Sagiv, Gal Mishne,
   Ronen Talmon, "Kernel-based parameter estimation of dynamical systems with unknown
   observation functions", arXiv:2009.04142 (v1), https://arxiv.org/abs/2009.04142v1, DOI:
   https://doi.org/10.1063/5.0044529. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.ConsensusProjection
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import TauCeti.Analysis.Matrix.Frobenius

import Mathlib.Tactic.Positivity

/-!
# Problem Formulation and Linear Maximum Likelihood Reduction

Formalizes the autonomous parametric ODE problem formulation, discrete time-series sampling,
matrix column-centering via `Matrix.consensusProjMatrix`, and the Frobenius-norm reduction of
the linear Gaussian maximum likelihood estimator to the normalized squared Frobenius cosine
similarity.

## Main declarations

- `Papers.arxiv_2009_04142.IsAutonomousODESolution`: forward solution to an autonomous ODE
  with specified initial condition.
- `Papers.arxiv_2009_04142.sampleTimes`, `Papers.arxiv_2009_04142.noisyObservation`:
  uniform time sampling and noisy observation model.
- `Papers.arxiv_2009_04142.trajectoryMatrix`,
  `Papers.arxiv_2009_04142.centeredTrajectoryMatrix`: column-stacked and centered trajectory
  matrices, linked to `Matrix.consensusProjMatrix`.
- `Papers.arxiv_2009_04142.gaussianNegLogLik`, `Papers.arxiv_2009_04142.linearRayCosineSq`:
  Gaussian negative log-likelihood and normalized squared Frobenius cosine similarity.
- `Papers.arxiv_2009_04142.frobenius_norm_sq_trajectory_eq_sum_norm_sq`,
  `Papers.arxiv_2009_04142.gaussianNegLogLik_le_iff_frobenius_norm_sq_le`,
  `Papers.arxiv_2009_04142.frobenius_scale_opt_isLeast`,
  `Papers.arxiv_2009_04142.leastSquares_ray_isLeast`,
  `Papers.arxiv_2009_04142.linearMLE_ray_le_iff_cosineSq_le`: equivalence between linear
  Gaussian MLE minimization and maximizing `linearRayCosineSq`.

## Source correspondence

Formalizes Section 2 (`sec:problem`, Eqs. `eq:ode`, `eq:Gdef`) and Section 3.1 (`sec:linear`,
Eqs. `eq:linear`, `eq:ls`, `eq:ml_preO`, `eq:ml_ip`) of `main.tex`
(`arXiv:2009.04142v1`).

## Formalization Notes

In Eq. `eq:ml_preO` (`main.tex:248`), the Frobenius inner product is written on `M_{D,d}(ℝ)`
even though `AX(ω)` and `Y` belong to `M_{D,N}(ℝ)`. The formalization uses `Matrix (Fin D)
(Fin N) ℝ`. All results hold under standard Lean axioms.
-/

public section

noncomputable section

namespace Papers.arxiv_2009_04142

open Matrix
open scoped InnerProductSpace Matrix.Norms.Frobenius

/-! ### 1. Parametric Autonomous ODEs and Sampled Trajectories -/

section ProblemFormulation

/-- A trajectory `x : ℝ → EuclideanSpace ℝ (Fin d)` solves the forward autonomous ODE
`x'(t) = f (x t)` for `t ≥ 0` with initial value `x 0 = x₀`. -/
def IsAutonomousODESolution {d : ℕ}
    (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x₀ : EuclideanSpace ℝ (Fin d)) (x : ℝ → EuclideanSpace ℝ (Fin d)) : Prop :=
  x 0 = x₀ ∧ ∀ t : ℝ, 0 ≤ t → HasDerivAt x (f (x t)) t

/-- Definitional characterization of `IsAutonomousODESolution`. -/
theorem isAutonomousODESolution_def {d : ℕ}
    (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x₀ : EuclideanSpace ℝ (Fin d)) (x : ℝ → EuclideanSpace ℝ (Fin d)) :
    IsAutonomousODESolution f x₀ x ↔
      x 0 = x₀ ∧ ∀ t : ℝ, 0 ≤ t → HasDerivAt x (f (x t)) t := Iff.rfl

@[simp]
theorem isAutonomousODESolution_iff {d : ℕ}
    (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x₀ : EuclideanSpace ℝ (Fin d)) (x : ℝ → EuclideanSpace ℝ (Fin d)) :
    IsAutonomousODESolution f x₀ x ↔
      x 0 = x₀ ∧ ∀ t : ℝ, 0 ≤ t → HasDerivAt x (f (x t)) t := Iff.rfl

/-- Initial condition extracted from `IsAutonomousODESolution`. -/
theorem IsAutonomousODESolution.init_eq {d : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {x₀ : EuclideanSpace ℝ (Fin d)} {x : ℝ → EuclideanSpace ℝ (Fin d)}
    (hx : IsAutonomousODESolution f x₀ x) : x 0 = x₀ := hx.1

/-- Forward derivative identity extracted from `IsAutonomousODESolution`. -/
theorem IsAutonomousODESolution.hasDerivAt {d : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {x₀ : EuclideanSpace ℝ (Fin d)} {x : ℝ → EuclideanSpace ℝ (Fin d)}
    (hx : IsAutonomousODESolution f x₀ x) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivAt x (f (x t)) t := hx.2 t ht

/-- Uniform discrete sampling instants `t_j = j * Δt` for `j : Fin N`. -/
def sampleTimes {N : ℕ} (Δt : ℝ) (j : Fin N) : ℝ := (j : ℝ) * Δt

/-- Definitional formula for `sampleTimes`. -/
theorem sampleTimes_def {N : ℕ} (Δt : ℝ) :
    sampleTimes (N := N) Δt = fun j : Fin N ↦ (j : ℝ) * Δt := by rfl

@[simp]
theorem sampleTimes_apply {N : ℕ} (Δt : ℝ) (j : Fin N) :
    sampleTimes Δt j = (j : ℝ) * Δt := by rfl

/-- Noisy lifting observation `y(t_j) = G(x(t_j); ζ_j)` at the discrete sample times. -/
def noisyObservation {d D N : ℕ} {Z : Type*}
    (G : EuclideanSpace ℝ (Fin d) → Z → EuclideanSpace ℝ (Fin D))
    (x : ℝ → EuclideanSpace ℝ (Fin d)) (ζ : Fin N → Z) (Δt : ℝ) (j : Fin N) :
    EuclideanSpace ℝ (Fin D) :=
  G (x (sampleTimes Δt j)) (ζ j)

/-- Definitional formula for `noisyObservation`. -/
theorem noisyObservation_def {d D N : ℕ} {Z : Type*}
    (G : EuclideanSpace ℝ (Fin d) → Z → EuclideanSpace ℝ (Fin D))
    (x : ℝ → EuclideanSpace ℝ (Fin d)) (ζ : Fin N → Z) (Δt : ℝ) :
    noisyObservation G x ζ Δt = fun j ↦ G (x (sampleTimes Δt j)) (ζ j) := by rfl

@[simp]
theorem noisyObservation_apply {d D N : ℕ} {Z : Type*}
    (G : EuclideanSpace ℝ (Fin d) → Z → EuclideanSpace ℝ (Fin D))
    (x : ℝ → EuclideanSpace ℝ (Fin d)) (ζ : Fin N → Z) (Δt : ℝ) (j : Fin N) :
    noisyObservation G x ζ Δt j = G (x (sampleTimes Δt j)) (ζ j) := by rfl

end ProblemFormulation

/-! ### 2. Trajectory Matrices and Column Centering -/

section TrajectoryMatrices

/-- Matrix whose `j`-th column is the Euclidean sample vector `v j ∈ ℝ^d`. -/
def trajectoryMatrix {d N : ℕ} (v : Fin N → EuclideanSpace ℝ (Fin d)) :
    Matrix (Fin d) (Fin N) ℝ :=
  Matrix.of fun i j ↦ v j i

/-- Definitional formula for `trajectoryMatrix`. -/
theorem trajectoryMatrix_def {d N : ℕ} (v : Fin N → EuclideanSpace ℝ (Fin d)) :
    trajectoryMatrix v = Matrix.of fun i j ↦ v j i := by rfl

@[simp]
theorem trajectoryMatrix_apply {d N : ℕ} (v : Fin N → EuclideanSpace ℝ (Fin d))
    (i : Fin d) (j : Fin N) :
    trajectoryMatrix v i j = v j i := by rfl

/-- Column-centered trajectory matrix `M * H`, where `H = Matrix.consensusProjMatrix (Fin N)`. -/
def centeredTrajectoryMatrix {d N : ℕ} (v : Fin N → EuclideanSpace ℝ (Fin d)) :
    Matrix (Fin d) (Fin N) ℝ :=
  trajectoryMatrix v * Matrix.consensusProjMatrix (Fin N)

/-- Definitional formula for `centeredTrajectoryMatrix`. -/
theorem centeredTrajectoryMatrix_def {d N : ℕ} (v : Fin N → EuclideanSpace ℝ (Fin d)) :
    centeredTrajectoryMatrix v = trajectoryMatrix v * Matrix.consensusProjMatrix (Fin N) := by rfl

/-- Entrywise formula for `centeredTrajectoryMatrix`: subtraction of the sample column mean. -/
@[simp]
theorem centeredTrajectoryMatrix_apply {d N : ℕ} (v : Fin N → EuclideanSpace ℝ (Fin d))
    (i : Fin d) (j : Fin N) :
    centeredTrajectoryMatrix v i j = v j i - (∑ k : Fin N, v k i) / (N : ℝ) := by
  rw [centeredTrajectoryMatrix_def, Matrix.mul_apply]
  have hrow : (∑ k : Fin N, trajectoryMatrix v i k *
      Matrix.consensusProjMatrix (Fin N) k j) =
      (Matrix.consensusProjMatrix (Fin N) *ᵥ fun k ↦ v k i) j := by
    simp only [Matrix.mulVec, dotProduct, trajectoryMatrix_apply]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hsym : Matrix.consensusProjMatrix (Fin N) k j =
        Matrix.consensusProjMatrix (Fin N) j k := by
      simp [Matrix.consensusProjMatrix_apply, eq_comm]
    rw [hsym, mul_comm]
  rw [hrow, Matrix.consensusProjMatrix_mulVec_apply, Fintype.card_fin]

/-- Shifting all samples by a constant vector `c` leaves `centeredTrajectoryMatrix` invariant. -/
theorem centeredTrajectoryMatrix_add_const {d N : ℕ} (v : Fin N → EuclideanSpace ℝ (Fin d))
    (c : EuclideanSpace ℝ (Fin d)) :
    centeredTrajectoryMatrix (fun j ↦ v j + c) = centeredTrajectoryMatrix v := by
  by_cases hN : N = 0
  · subst hN; ext i j; exact Fin.elim0 j
  · have hNne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN
    ext i j
    simp only [centeredTrajectoryMatrix_apply, PiLp.add_apply, Finset.sum_add_distrib,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp [hNne]
    ring

/-- Multiplying a trajectory matrix on the left by `A : Matrix (Fin D) (Fin d) ℝ` corresponds
to applying `A.toEuclideanLin` to each sample column. -/
theorem mul_trajectoryMatrix_apply {D d N : ℕ} (A : Matrix (Fin D) (Fin d) ℝ)
    (v : Fin N → EuclideanSpace ℝ (Fin d)) (i : Fin D) (j : Fin N) :
    (A * trajectoryMatrix v) i j = A.toEuclideanLin (v j) i := by
  simp only [Matrix.mul_apply, trajectoryMatrix_apply, Matrix.toEuclideanLin,
    Matrix.toLpLin_apply, PiLp.toLp_apply, Matrix.mulVec, dotProduct]

/-- Frobenius squared norm of `A * trajectoryMatrix x - trajectoryMatrix y` equals the sum of
squared Euclidean residuals across time samples. -/
theorem frobenius_norm_sq_trajectory_eq_sum_norm_sq {D d N : ℕ}
    (A : Matrix (Fin D) (Fin d) ℝ) (x : Fin N → EuclideanSpace ℝ (Fin d))
    (y : Fin N → EuclideanSpace ℝ (Fin D)) :
    ‖A * trajectoryMatrix x - trajectoryMatrix y‖ ^ 2 =
      ∑ j : Fin N, ‖A.toEuclideanLin (x j) - y j‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_real_inner_eq_sum_mul]
  simp only [Matrix.sub_apply, mul_trajectoryMatrix_apply, trajectoryMatrix_apply, ← sq]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [EuclideanSpace.real_norm_sq_eq]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [PiLp.sub_apply]

end TrajectoryMatrices

/-! ### 3. Linear Gaussian MLE and Ray Optimization Equivalence -/

section LinearMLE

/-- Negative log-likelihood of the centered linear Gaussian model
`ȳ_n = A x̄_n + ζ_n` with `ζ_n ~ N(0, σ^2 I_D)`. -/
def gaussianNegLogLik {D N : ℕ} (σ : ℝ) (res : Matrix (Fin D) (Fin N) ℝ) : ℝ :=
  ‖res‖ ^ 2 / (2 * σ ^ 2) + ((D : ℝ) * (N : ℝ)) / 2 * Real.log (2 * Real.pi * σ ^ 2)

/-- Definitional formula for `gaussianNegLogLik`. -/
theorem gaussianNegLogLik_def {D N : ℕ} (σ : ℝ) (res : Matrix (Fin D) (Fin N) ℝ) :
    gaussianNegLogLik σ res =
      ‖res‖ ^ 2 / (2 * σ ^ 2) + ((D : ℝ) * (N : ℝ)) / 2 * Real.log (2 * Real.pi * σ ^ 2) := by
  rfl

/-- Monotonic equivalence between minimizing `gaussianNegLogLik` and minimizing the squared
Frobenius residual norm `‖A * X - Y‖ ^ 2` when `0 < σ`. -/
theorem gaussianNegLogLik_le_iff_frobenius_norm_sq_le {D N : ℕ} {σ : ℝ} (hσ : 0 < σ)
    (R₁ R₂ : Matrix (Fin D) (Fin N) ℝ) :
    gaussianNegLogLik σ R₁ ≤ gaussianNegLogLik σ R₂ ↔ ‖R₁‖ ^ 2 ≤ ‖R₂‖ ^ 2 := by
  have hden : 0 < 2 * σ ^ 2 := by positivity
  simp only [gaussianNegLogLik_def, add_le_add_iff_right, div_le_div_iff_of_pos_right hden]

/-- Frobenius expansion `‖A * X - Y‖ ^ 2 = ‖A * X‖ ^ 2 - 2 * ⟪A * X, Y⟫_ℝ + ‖Y‖ ^ 2`. -/
theorem frobenius_norm_sq_sub_eq {D d N : ℕ}
    (A : Matrix (Fin D) (Fin d) ℝ) (X : Matrix (Fin d) (Fin N) ℝ)
    (Y : Matrix (Fin D) (Fin N) ℝ) :
    ‖A * X - Y‖ ^ 2 = ‖A * X‖ ^ 2 - 2 * ⟪A * X, Y⟫_ℝ + ‖Y‖ ^ 2 :=
  norm_sub_sq_real (A * X) Y

/-- Exact quadratic decomposition along a unit-Frobenius ray `(λ • O) * X` with `‖O * X‖ = 1`. -/
theorem frobenius_ray_obj_eq {D d N : ℕ}
    {O : Matrix (Fin D) (Fin d) ℝ} {X : Matrix (Fin d) (Fin N) ℝ}
    (Y : Matrix (Fin D) (Fin N) ℝ) (hOX : ‖O * X‖ = 1) (t : ℝ) :
    ‖(t • O) * X‖ ^ 2 - 2 * ⟪(t • O) * X, Y⟫_ℝ =
      (t - ⟪O * X, Y⟫_ℝ) ^ 2 - ⟪O * X, Y⟫_ℝ ^ 2 := by
  rw [Matrix.smul_mul, norm_smul, Real.norm_eq_abs, hOX, mul_one, sq_abs,
    Matrix.frobenius_inner_smul_left, RCLike.conj_to_real]
  ring

/-- Along a normalized direction `O` with `‖O * X‖ = 1`, the minimum over `t ∈ ℝ` of
`‖(t • O) * X‖ ^ 2 - 2 * ⟪(t • O) * X, Y⟫_ℝ` is `-⟪O * X, Y⟫_ℝ ^ 2`, uniquely achieved at
`t = ⟪O * X, Y⟫_ℝ`. -/
theorem frobenius_scale_opt_isLeast {D d N : ℕ}
    {O : Matrix (Fin D) (Fin d) ℝ} {X : Matrix (Fin d) (Fin N) ℝ}
    (Y : Matrix (Fin D) (Fin N) ℝ) (hOX : ‖O * X‖ = 1) :
    IsLeast (Set.range fun t : ℝ ↦ ‖(t • O) * X‖ ^ 2 - 2 * ⟪(t • O) * X, Y⟫_ℝ)
      (-(⟪O * X, Y⟫_ℝ ^ 2)) := by
  refine ⟨⟨⟪O * X, Y⟫_ℝ, ?_⟩, ?_⟩
  · dsimp only
    rw [frobenius_ray_obj_eq Y hOX, sub_self, sq, mul_zero, zero_sub]
  · rintro _ ⟨t, rfl⟩
    dsimp only
    rw [frobenius_ray_obj_eq Y hOX]
    linarith [sq_nonneg (t - ⟪O * X, Y⟫_ℝ)]

/-- Uniqueness of the optimal scale `t = ⟪O * X, Y⟫_ℝ` along a unit-Frobenius ray. -/
theorem frobenius_scale_opt_eq_iff {D d N : ℕ}
    {O : Matrix (Fin D) (Fin d) ℝ} {X : Matrix (Fin d) (Fin N) ℝ}
    (Y : Matrix (Fin D) (Fin N) ℝ) (hOX : ‖O * X‖ = 1) (t : ℝ) :
    ‖(t • O) * X‖ ^ 2 - 2 * ⟪(t • O) * X, Y⟫_ℝ = -(⟪O * X, Y⟫_ℝ ^ 2) ↔
      t = ⟪O * X, Y⟫_ℝ := by
  rw [frobenius_ray_obj_eq Y hOX]
  constructor
  · intro h
    have hsq : (t - ⟪O * X, Y⟫_ℝ) ^ 2 = 0 := by linarith
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp hsq)
  · rintro rfl
    ring

/-- Normalized squared Frobenius cosine similarity `⟪A * X, Y⟫_ℝ ^ 2 / (‖A * X‖ ^ 2 * ‖Y‖ ^ 2)`.
Returns `0` when either `A * X = 0` or `Y = 0`. -/
def linearRayCosineSq {D d N : ℕ} (A : Matrix (Fin D) (Fin d) ℝ)
    (X : Matrix (Fin d) (Fin N) ℝ) (Y : Matrix (Fin D) (Fin N) ℝ) : ℝ :=
  ⟪A * X, Y⟫_ℝ ^ 2 / (‖A * X‖ ^ 2 * ‖Y‖ ^ 2)

/-- Definitional formula for `linearRayCosineSq`. -/
theorem linearRayCosineSq_def {D d N : ℕ} (A : Matrix (Fin D) (Fin d) ℝ)
    (X : Matrix (Fin d) (Fin N) ℝ) (Y : Matrix (Fin D) (Fin N) ℝ) :
    linearRayCosineSq A X Y = ⟪A * X, Y⟫_ℝ ^ 2 / (‖A * X‖ ^ 2 * ‖Y‖ ^ 2) := by rfl

/-- `linearRayCosineSq` is always nonnegative. -/
theorem linearRayCosineSq_nonneg {D d N : ℕ} (A : Matrix (Fin D) (Fin d) ℝ)
    (X : Matrix (Fin d) (Fin N) ℝ) (Y : Matrix (Fin D) (Fin N) ℝ) :
    0 ≤ linearRayCosineSq A X Y := by
  rw [linearRayCosineSq_def]
  positivity

/-- `linearRayCosineSq` is always at most `1` by Frobenius Cauchy–Schwarz. -/
theorem linearRayCosineSq_le_one {D d N : ℕ} (A : Matrix (Fin D) (Fin d) ℝ)
    (X : Matrix (Fin d) (Fin N) ℝ) (Y : Matrix (Fin D) (Fin N) ℝ) :
    linearRayCosineSq A X Y ≤ 1 := by
  rw [linearRayCosineSq_def]
  by_cases hden : ‖A * X‖ ^ 2 * ‖Y‖ ^ 2 = 0
  · simp [hden]
  · have hpos : 0 < ‖A * X‖ ^ 2 * ‖Y‖ ^ 2 :=
      lt_of_le_of_ne (by positivity) (Ne.symm hden)
    rw [div_le_one hpos]
    have hcs : |⟪A * X, Y⟫_ℝ| ≤ ‖A * X‖ * ‖Y‖ := abs_real_inner_le_norm (A * X) Y
    have hsq : |⟪A * X, Y⟫_ℝ| ^ 2 ≤ (‖A * X‖ * ‖Y‖) ^ 2 :=
      pow_le_pow_left₀ (abs_nonneg _) hcs 2
    rw [sq_abs, mul_pow] at hsq
    exact hsq

/-- `linearRayCosineSq` is invariant under nonzero scalar rescalings of `A`. -/
theorem linearRayCosineSq_smul {D d N : ℕ} {c : ℝ} (hc : c ≠ 0)
    (A : Matrix (Fin D) (Fin d) ℝ) (X : Matrix (Fin d) (Fin N) ℝ)
    (Y : Matrix (Fin D) (Fin N) ℝ) :
    linearRayCosineSq (c • A) X Y = linearRayCosineSq A X Y := by
  simp only [linearRayCosineSq_def, Matrix.smul_mul, Matrix.frobenius_inner_smul_left,
    RCLike.conj_to_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  have hc2 : c ^ 2 ≠ 0 := pow_ne_zero 2 hc
  field_simp [hc2]

/-- Along any nonzero ray `t • A` (`A * X ≠ 0`), the least-squares minimum over `t ∈ ℝ` of
`‖(t • A) * X - Y‖ ^ 2` equals `‖Y‖ ^ 2 * (1 - linearRayCosineSq A X Y)`. -/
theorem leastSquares_ray_isLeast {D d N : ℕ}
    {A : Matrix (Fin D) (Fin d) ℝ} {X : Matrix (Fin d) (Fin N) ℝ}
    (Y : Matrix (Fin D) (Fin N) ℝ) (hAX : A * X ≠ 0) :
    IsLeast (Set.range fun t : ℝ ↦ ‖(t • A) * X - Y‖ ^ 2)
      (‖Y‖ ^ 2 * (1 - linearRayCosineSq A X Y)) := by
  have hn : ‖A * X‖ ≠ 0 := norm_ne_zero_iff.mpr hAX
  let s : ℝ := ‖A * X‖
  let O : Matrix (Fin D) (Fin d) ℝ := s⁻¹ • A
  have hOX : ‖O * X‖ = 1 := by
    rw [Matrix.smul_mul, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn]
  have hopt := frobenius_scale_opt_isLeast (O := O) (X := X) Y hOX
  have hrange : (Set.range fun t : ℝ ↦ ‖(t • A) * X - Y‖ ^ 2) =
      (fun u : ℝ ↦ u + ‖Y‖ ^ 2) ''
        (Set.range fun u : ℝ ↦ ‖(u • O) * X‖ ^ 2 - 2 * ⟪(u • O) * X, Y⟫_ℝ) := by
    ext v
    simp only [Set.mem_range, Set.mem_image, exists_exists_eq_and]
    constructor
    · rintro ⟨t, rfl⟩
      refine ⟨t * s, ?_⟩
      have hts : (t * s) • O = t • A := by
        simp only [O, smul_smul]
        rw [mul_assoc, mul_inv_cancel₀ hn, mul_one]
      rw [hts, frobenius_norm_sq_sub_eq]
    · rintro ⟨u, rfl⟩
      refine ⟨u * s⁻¹, ?_⟩
      have hus : (u * s⁻¹) • A = u • O := by
        simp only [O, smul_smul]
      rw [hus, frobenius_norm_sq_sub_eq]
  have hval : -(⟪O * X, Y⟫_ℝ ^ 2) + ‖Y‖ ^ 2 = ‖Y‖ ^ 2 * (1 - linearRayCosineSq A X Y) := by
    simp only [O, Matrix.smul_mul, Matrix.frobenius_inner_smul_left, RCLike.conj_to_real,
      linearRayCosineSq_def]
    by_cases hY : ‖Y‖ = 0
    · have hY0 : Y = 0 := norm_eq_zero.mp hY
      simp [hY0]
    · have hY2 : ‖Y‖ ^ 2 ≠ 0 := pow_ne_zero 2 hY
      have hs2 : s ^ 2 ≠ 0 := pow_ne_zero 2 hn
      simp only [s] at hs2 ⊢
      field_simp [hs2, hY2]
      ring
  rw [hrange, ← hval]
  refine ⟨⟨-(⟪O * X, Y⟫_ℝ ^ 2), hopt.1, rfl⟩, ?_⟩
  rintro _ ⟨w, hw, rfl⟩
  linarith [hopt.2 hw]

/-- Ray-optimized linear least-squares equivalence: minimizing `⨅ t, ‖(t • A) * X - Y‖ ^ 2`
over nonzero predictions `A * X ≠ 0` is equivalent to maximizing `linearRayCosineSq A X Y`. -/
theorem linearMLE_ray_le_iff_cosineSq_le {D d N : ℕ}
    {A₁ A₂ : Matrix (Fin D) (Fin d) ℝ} {X₁ X₂ : Matrix (Fin d) (Fin N) ℝ}
    {Y : Matrix (Fin D) (Fin N) ℝ} (hAX₁ : A₁ * X₁ ≠ 0) (hAX₂ : A₂ * X₂ ≠ 0) (hY : Y ≠ 0) :
    (⨅ t : ℝ, ‖(t • A₁) * X₁ - Y‖ ^ 2) ≤ (⨅ t : ℝ, ‖(t • A₂) * X₂ - Y‖ ^ 2) ↔
      linearRayCosineSq A₂ X₂ Y ≤ linearRayCosineSq A₁ X₁ Y := by
  have h1 := (leastSquares_ray_isLeast (A := A₁) (X := X₁) Y hAX₁).csInf_eq
  have h2 := (leastSquares_ray_isLeast (A := A₂) (X := X₂) Y hAX₂).csInf_eq
  change sInf (Set.range fun t : ℝ ↦ ‖(t • A₁) * X₁ - Y‖ ^ 2) ≤
      sInf (Set.range fun t : ℝ ↦ ‖(t • A₂) * X₂ - Y‖ ^ 2) ↔ _
  rw [h1, h2]
  have hYpos : 0 < ‖Y‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hY)
  rw [mul_le_mul_iff_of_pos_left hYpos]
  constructor <;> intro h <;> linarith

end LinearMLE

end Papers.arxiv_2009_04142
