/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Igor Sokolov, Abdurakhmon Sadiev, Yury
   Demidovich, Fawaz S Al-Qahtani, Peter Richtárik, "Bernoulli-LoRA: A Theoretical Framework for
   Randomized Low-Rank Adaptation", arXiv:2508.03820 (v1), https://arxiv.org/abs/2508.03820.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.HermitianSpectralCount
public import PaperLib.Analysis.Matrix.RayleighBound
public import PaperLib.LinearAlgebra.Matrix.GeneralizedInverse
public import PaperLib.NumericalAnalysis.LinearAlgebra.LowRankPreconditioning
public import PaperLib.Optimization.FirstOrder.ProximalGradient
public import PaperLib.Optimization.FirstOrder.Smoothness
public import Mathlib.Analysis.Matrix.MeasurableSpace
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import TauCeti.Analysis.Matrix.Frobenius

import Mathlib.Analysis.InnerProductSpace.Calculus
import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Shared Carriers, Projections, Rayleigh Bounds, and Optimization Assumptions

Core definitions and shared analytical lemmas for the formalization of `arXiv:2508.03820v1`
("Bernoulli-LoRA: A Theoretical Framework for Randomized Low-Rank Adaptation"):

- Frobenius inner-product and norm identities (`frobenius_inner_transpose`,
  `frobenius_norm_transpose`, `frobenius_inner_mul_left`, `frobenius_inner_mul_right`,
  `frobenius_norm_sq_eq_sum_cols`, `frobenius_norm_sq_eq_sum`).
- Canonical Euclidean vectorization and Bochner expectation bridge for matrices (`matToEucl`,
  `matIntegral`, `MatIntegrable`, `MatMemLpTwo`, `matCondExp`), avoiding the `TopologicalSpace`
  mismatch between `Matrix.instTopologicalSpace` and `Matrix.Norms.Frobenius`.
- Left/right sketch projection matrices `leftProj` and `rightProj`, identification with
  `Matrix.rangeProjector`, `IsStarProjection`, positive semidefiniteness, measurability, and
  Frobenius inner-product/norm bounds (`‖leftProj B * V‖ ≤ ‖V‖` and `‖V * rightProj A‖ ≤ ‖V‖`).
- Minimum and maximum eigenvalues (`matMinEig`, `matMaxEig`) and probability-weighted spectral
  quantities (`lambdaMinP`, `lambdaMaxP`), two-sided matrix Frobenius Rayleigh quotient bounds for
  both left and right matrix multiplication, plus Hermiticity, PSD, and `[0, 1]` spectral bounds
  for expectations of random projection matrices.
- Shared optimization assumptions and finite-sum / smoothness / PL / geometric-series helpers:
  `ExpectedSmoothnessABC`, `BoundedVariance`, `FunctionDissimilarity`,
  `hasLipschitzGrad_finset_avg`, `norm_grad_sq_le_two_mul_sub_of_le`, `geom_recursion_le`,
  and `one_sub_step_mu_lam_nonneg`.

## Source correspondence

Corresponds to Sections 5–7, Appendix A, and Appendix D.1 of
`arXiv_p-lora.tex` (`arXiv:2508.03820v1`):
`\label{eq:general_update_form}`, `\label{eq:projected_estimator_form}`,
`\label{as:projection_matrix}`, `\label{as:bounded_below}`, `\label{as:lipschitz_smoothness}`,
`\label{as:ABC_assumption}`, `\label{as:bounded_variance}`, `\label{as:pl_condition}`,
`\label{as:function_dissimilairy}`.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Real
open scoped BigOperators ENNReal InnerProductSpace Matrix MatrixOrder NNReal

namespace Papers.arxiv_2508_03820

section FrobeniusHelpers

open scoped Matrix.Norms.Frobenius

/-- For real matrices `U, V : Matrix (Fin m) (Fin n) ℝ`, the Frobenius inner product is invariant
under simultaneous transposition: `⟪Uᵀ, Vᵀ⟫_ℝ = ⟪U, V⟫_ℝ`. -/
theorem frobenius_inner_transpose {m n : ℕ} (U V : Matrix (Fin m) (Fin n) ℝ) :
    ⟪Uᵀ, Vᵀ⟫_ℝ = ⟪U, V⟫_ℝ := by
  simp only [Matrix.frobenius_real_inner_eq_sum_mul, Matrix.transpose_apply]
  exact Finset.sum_comm

/-- For any real matrix `V`, `‖Vᵀ‖ = ‖V‖` in the Frobenius norm. -/
theorem frobenius_norm_transpose {m n : ℕ} (V : Matrix (Fin m) (Fin n) ℝ) :
    ‖Vᵀ‖ = ‖V‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, frobenius_inner_transpose]

/-- Associativity of Frobenius inner product with left matrix multiplication:
`⟪U, H * V⟫_ℝ = ⟪Hᵀ * U, V⟫_ℝ`. -/
theorem frobenius_inner_mul_left {k m n : ℕ}
    (U : Matrix (Fin k) (Fin n) ℝ) (H : Matrix (Fin k) (Fin m) ℝ)
    (V : Matrix (Fin m) (Fin n) ℝ) :
    ⟪U, H * V⟫_ℝ = ⟪Hᵀ * U, V⟫_ℝ := by
  rw [Matrix.frobenius_inner_eq_trace_conjTranspose_mul,
    Matrix.frobenius_inner_eq_trace_conjTranspose_mul,
    Matrix.conjTranspose_eq_transpose_of_trivial,
    Matrix.conjTranspose_eq_transpose_of_trivial,
    Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]

/-- Associativity of Frobenius inner product with right matrix multiplication:
`⟪U, V * H⟫_ℝ = ⟪U * Hᵀ, V⟫_ℝ`. -/
theorem frobenius_inner_mul_right {m k n : ℕ}
    (U : Matrix (Fin m) (Fin n) ℝ) (V : Matrix (Fin m) (Fin k) ℝ)
    (H : Matrix (Fin k) (Fin n) ℝ) :
    ⟪U, V * H⟫_ℝ = ⟪U * Hᵀ, V⟫_ℝ := by
  rw [← frobenius_inner_transpose U (V * H), Matrix.transpose_mul,
    frobenius_inner_mul_left, ← Matrix.transpose_mul, frobenius_inner_transpose]

/-- Squared Frobenius norm of a real matrix equals the sum of squared entries. -/
theorem frobenius_norm_sq_eq_sum {m n : ℕ} (V : Matrix (Fin m) (Fin n) ℝ) :
    ‖V‖ ^ 2 = ∑ i : Fin m, ∑ j : Fin n, V i j ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_real_inner_eq_sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  exact (sq (V i j)).symm

/-- Squared Frobenius norm splits as the sum of squared Euclidean norms of columns. -/
theorem frobenius_norm_sq_eq_sum_cols {m n : ℕ} (V : Matrix (Fin m) (Fin n) ℝ) :
    ‖V‖ ^ 2 = ∑ j : Fin n, ‖WithLp.toLp 2 (fun i : Fin m ↦ V i j)‖ ^ 2 := by
  rw [frobenius_norm_sq_eq_sum, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [EuclideanSpace.real_norm_sq_eq]

end FrobeniusHelpers

section MatrixIntegralAndEucl

/-- Canonical linear equivalence identifying `Matrix (Fin m) (Fin n) ℝ` with
`EuclideanSpace ℝ (Fin m × Fin n)`. -/
def matToEucl (m n : ℕ) : Matrix (Fin m) (Fin n) ℝ ≃ₗ[ℝ] EuclideanSpace ℝ (Fin m × Fin n) where
  toFun A := WithLp.toLp 2 (fun p : Fin m × Fin n ↦ A p.1 p.2)
  invFun x := Matrix.of fun i j ↦ x.ofLp (i, j)
  left_inv _ := by ext i j; rfl
  right_inv _ := by ext ⟨i, j⟩; rfl
  map_add' _ _ := by ext ⟨i, j⟩; rfl
  map_smul' _ _ := by ext ⟨i, j⟩; rfl

@[simp]
theorem matToEucl_apply {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (p : Fin m × Fin n) :
    (matToEucl m n A).ofLp p = A p.1 p.2 :=
  rfl

@[simp]
theorem matToEucl_symm_apply {m n : ℕ} (x : EuclideanSpace ℝ (Fin m × Fin n))
    (i : Fin m) (j : Fin n) :
    ((matToEucl m n).symm x) i j = x.ofLp (i, j) :=
  rfl

/-- Coordinate projection `EuclideanSpace ℝ (Fin m × Fin n) →L[ℝ] ℝ` at index `p`. -/
def euclCoordCLM {m n : ℕ} (p : Fin m × Fin n) :
    EuclideanSpace ℝ (Fin m × Fin n) →L[ℝ] ℝ where
  toLinearMap :=
    { toFun := fun x ↦ x.ofLp p
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  cont := PiLp.continuous_apply 2 (fun _ : Fin m × Fin n ↦ ℝ) p

@[simp]
theorem euclCoordCLM_apply {m n : ℕ} (p : Fin m × Fin n)
    (x : EuclideanSpace ℝ (Fin m × Fin n)) :
    euclCoordCLM p x = x.ofLp p :=
  rfl

@[fun_prop]
theorem measurable_matToEucl (m n : ℕ) : Measurable (matToEucl m n) := by
  change Measurable fun A : Matrix (Fin m) (Fin n) ℝ ↦
    WithLp.toLp 2 (fun p : Fin m × Fin n ↦ A p.1 p.2)
  exact (WithLp.measurable_toLp 2 _).comp
    (measurable_pi_iff.mpr fun _ ↦ Matrix.measurable_apply)

@[fun_prop]
theorem measurable_matToEucl_symm (m n : ℕ) : Measurable (matToEucl m n).symm := by
  change Measurable fun x : EuclideanSpace ℝ (Fin m × Fin n) ↦
    Matrix.of fun i j ↦ x.ofLp (i, j)
  exact Measurable.of_eval_matrix _ fun i j ↦
    (measurable_pi_apply (i, j)).comp (WithLp.measurable_ofLp 2 _)

theorem matToEucl_eq_sum_single {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    matToEucl m n A = ∑ p : Fin m × Fin n, A p.1 p.2 • PiLp.single 2 p (1 : ℝ) := by
  ext ⟨i, j⟩
  change (euclCoordCLM (i, j)) (matToEucl m n A) =
    (euclCoordCLM (i, j)) (∑ p : Fin m × Fin n, A p.1 p.2 • PiLp.single 2 p (1 : ℝ))
  rw [map_sum]
  simp only [map_smul, smul_eq_mul, euclCoordCLM_apply, matToEucl_apply, PiLp.single_apply]
  rw [Finset.sum_eq_single (i, j)]
  · simp
  · intro p _ hp
    simp [hp.symm]
  · intro hmem
    exact absurd (Finset.mem_univ (i, j)) hmem

section MatToEuclNorm

open scoped Matrix.Norms.Frobenius

/-- `matToEucl` preserves the Frobenius inner product. -/
theorem inner_matToEucl {m n : ℕ} (A B : Matrix (Fin m) (Fin n) ℝ) :
    ⟪matToEucl m n A, matToEucl m n B⟫_ℝ = ⟪A, B⟫_ℝ := by
  rw [PiLp.inner_apply]
  have hL : ⟪A, B⟫_ℝ = ∑ i : Fin m, ∑ j : Fin n, A i j * B i j := by
    simp only [Matrix.frobenius_inner_def, RCLike.inner_apply', conj_trivial]
  rw [hL, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [matToEucl_apply, RCLike.inner_apply', conj_trivial]

/-- `matToEucl` preserves the Frobenius norm. -/
theorem norm_matToEucl {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    ‖matToEucl m n A‖ = ‖A‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, inner_matToEucl]

end MatToEuclNorm

/-- Entrywise Bochner integral of `M : Ω → Matrix (Fin m) (Fin n) ℝ`. Avoids the
`TopologicalSpace` mismatch between `Matrix.instTopologicalSpace` and `Matrix.Norms.Frobenius`. -/
def matIntegral {Ω : Type*} [MeasurableSpace Ω] {m n : ℕ}
    (M : Ω → Matrix (Fin m) (Fin n) ℝ) (P : Measure Ω) : Matrix (Fin m) (Fin n) ℝ :=
  Matrix.of fun i j ↦ ∫ ω, M ω i j ∂P

theorem matIntegral_def {Ω : Type*} [MeasurableSpace Ω] {m n : ℕ}
    (M : Ω → Matrix (Fin m) (Fin n) ℝ) (P : Measure Ω) :
    matIntegral M P = Matrix.of fun i j ↦ ∫ ω, M ω i j ∂P :=
  rfl

@[simp]
theorem matIntegral_apply {Ω : Type*} [MeasurableSpace Ω] {m n : ℕ}
    (M : Ω → Matrix (Fin m) (Fin n) ℝ) (P : Measure Ω) (i : Fin m) (j : Fin n) :
    matIntegral M P i j = ∫ ω, M ω i j ∂P :=
  rfl

/-- Entrywise Bochner integrability of a matrix-valued random variable. -/
def MatIntegrable {Ω : Type*} [MeasurableSpace Ω] {m n : ℕ}
    (M : Ω → Matrix (Fin m) (Fin n) ℝ) (P : Measure Ω) : Prop :=
  ∀ i j, Integrable (fun ω ↦ M ω i j) P

/-- Entrywise `L²` membership of a matrix-valued random variable. -/
def MatMemLpTwo {Ω : Type*} [MeasurableSpace Ω] {m n : ℕ}
    (M : Ω → Matrix (Fin m) (Fin n) ℝ) (P : Measure Ω) : Prop :=
  ∀ i j, MemLp (fun ω ↦ M ω i j) 2 P

/-- Matrix-valued conditional expectation defined by transporting through `matToEucl`. -/
def matCondExp {Ω : Type*} {m₀ : MeasurableSpace Ω} (P : Measure[m₀] Ω)
    (mℱ : MeasurableSpace Ω) {m n : ℕ} (M : Ω → Matrix (Fin m) (Fin n) ℝ) (ω : Ω) :
    Matrix (Fin m) (Fin n) ℝ :=
  (matToEucl m n).symm (P[fun ω' ↦ matToEucl m n (M ω') | mℱ] ω)

theorem matToEucl_matCondExp {Ω : Type*} {m₀ : MeasurableSpace Ω} (P : Measure[m₀] Ω)
    (mℱ : MeasurableSpace Ω) {m n : ℕ} (M : Ω → Matrix (Fin m) (Fin n) ℝ) (ω : Ω) :
    matToEucl m n (matCondExp P mℱ M ω) = P[fun ω' ↦ matToEucl m n (M ω') | mℱ] ω :=
  (matToEucl m n).apply_symm_apply _

theorem MatMemLpTwo.matIntegrable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {m n : ℕ} {M : Ω → Matrix (Fin m) (Fin n) ℝ}
    (hM : MatMemLpTwo M P) : MatIntegrable M P :=
  fun i j ↦ (hM i j).integrable one_le_two

theorem matIntegrable_iff_integrable_matToEucl {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {m n : ℕ} {M : Ω → Matrix (Fin m) (Fin n) ℝ} :
    MatIntegrable M P ↔ Integrable (fun ω ↦ matToEucl m n (M ω)) P := by
  refine ⟨fun hM ↦ ?_, fun h i j ↦ ?_⟩
  · have hsum : (fun ω ↦ matToEucl m n (M ω)) =
        fun ω ↦ ∑ p : Fin m × Fin n, M ω p.1 p.2 • PiLp.single 2 p (1 : ℝ) :=
      funext fun ω ↦ matToEucl_eq_sum_single (M ω)
    rw [hsum]
    exact integrable_finsetSum Finset.univ fun p _ ↦ (hM p.1 p.2).smul_const _
  · exact (euclCoordCLM (i, j)).integrable_comp h

theorem matMemLpTwo_iff_memLp_matToEucl {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {m n : ℕ} {M : Ω → Matrix (Fin m) (Fin n) ℝ} :
    MatMemLpTwo M P ↔ MemLp (fun ω ↦ matToEucl m n (M ω)) 2 P := by
  refine ⟨fun hM ↦ ?_, fun h i j ↦ ?_⟩
  · have hsum : (fun ω ↦ matToEucl m n (M ω)) =
        fun ω ↦ ∑ p : Fin m × Fin n, M ω p.1 p.2 • PiLp.single 2 p (1 : ℝ) :=
      funext fun ω ↦ matToEucl_eq_sum_single (M ω)
    rw [hsum]
    refine memLp_finsetSum Finset.univ fun p _ ↦ ?_
    let e : EuclideanSpace ℝ (Fin m × Fin n) := PiLp.single 2 p (1 : ℝ)
    have h1 := (ContinuousLinearMap.toSpanSingleton ℝ e).comp_memLp' (hM p.1 p.2)
    simpa only [Function.comp_def, ContinuousLinearMap.toSpanSingleton_apply] using h1
  · exact (euclCoordCLM (i, j)).comp_memLp' h

open scoped Matrix.Norms.Frobenius in
theorem MatMemLpTwo.integrable_norm_sq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {m n : ℕ} {M : Ω → Matrix (Fin m) (Fin n) ℝ} (hM : MatMemLpTwo M P) :
    Integrable (fun ω ↦ ‖M ω‖ ^ 2) P := by
  have heq : (fun ω ↦ ‖matToEucl m n (M ω)‖ ^ 2) = fun ω ↦ ‖M ω‖ ^ 2 := by
    funext ω; rw [norm_matToEucl]
  rw [← heq]
  exact (matMemLpTwo_iff_memLp_matToEucl.mp hM).integrable_norm_pow two_ne_zero

theorem matToEucl_matIntegral {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {m n : ℕ} {M : Ω → Matrix (Fin m) (Fin n) ℝ} (hM : MatIntegrable M P) :
    matToEucl m n (matIntegral M P) = ∫ ω, matToEucl m n (M ω) ∂P := by
  have hInt := matIntegrable_iff_integrable_matToEucl.mp hM
  ext ⟨i, j⟩
  change ∫ ω, M ω i j ∂P = euclCoordCLM (i, j) (∫ ω, matToEucl m n (M ω) ∂P)
  have hcomm := (euclCoordCLM (i, j)).integral_comp_comm hInt
  simpa only [euclCoordCLM_apply, matToEucl_apply] using hcomm

theorem matIntegral_const {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    matIntegral (fun _ ↦ A) P = A := by
  ext i j
  simp [matIntegral]

theorem matIntegral_congr_ae {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {m n : ℕ}
    {M₁ M₂ : Ω → Matrix (Fin m) (Fin n) ℝ} (h : M₁ =ᵐ[P] M₂) :
    matIntegral M₁ P = matIntegral M₂ P := by
  ext i j
  refine integral_congr_ae ?_
  filter_upwards [h] with ω hω
  rw [hω]

theorem matIntegral_mul_const {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {m k n : ℕ}
    {M : Ω → Matrix (Fin m) (Fin k) ℝ} (hM : MatIntegrable M P)
    (V : Matrix (Fin k) (Fin n) ℝ) :
    matIntegral (fun ω ↦ M ω * V) P = matIntegral M P * V := by
  ext i j
  simp only [matIntegral, Matrix.of_apply, Matrix.mul_apply]
  rw [integral_finsetSum _ fun t _ ↦ (hM i t).mul_const (V t j)]
  refine Finset.sum_congr rfl fun t _ ↦ integral_mul_const (V t j) (fun ω ↦ M ω i t)

theorem matIntegral_const_mul {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {m k n : ℕ}
    (U : Matrix (Fin m) (Fin k) ℝ) {M : Ω → Matrix (Fin k) (Fin n) ℝ}
    (hM : MatIntegrable M P) :
    matIntegral (fun ω ↦ U * M ω) P = U * matIntegral M P := by
  ext i j
  simp only [matIntegral, Matrix.of_apply, Matrix.mul_apply]
  rw [integral_finsetSum _ fun t _ ↦ (hM t j).const_mul (U i t)]
  refine Finset.sum_congr rfl fun t _ ↦ integral_const_mul (U i t) (fun ω ↦ M ω t j)

theorem matIntegral_transpose {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {m n : ℕ}
    (M : Ω → Matrix (Fin m) (Fin n) ℝ) :
    matIntegral (fun ω ↦ (M ω)ᵀ) P = (matIntegral M P)ᵀ := by
  ext i j
  rfl

section MatrixIntegralInner

open scoped Matrix.Norms.Frobenius

theorem integral_inner_left_matIntegral {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {m n : ℕ} (U : Matrix (Fin m) (Fin n) ℝ) {M : Ω → Matrix (Fin m) (Fin n) ℝ}
    (hM : MatIntegrable M P) :
    ∫ ω, ⟪U, M ω⟫_ℝ ∂P = ⟪U, matIntegral M P⟫_ℝ := by
  have hInt := matIntegrable_iff_integrable_matToEucl.mp hM
  have h1 : (fun ω ↦ ⟪U, M ω⟫_ℝ) = fun ω ↦ ⟪matToEucl m n U, matToEucl m n (M ω)⟫_ℝ :=
    funext fun ω ↦ (inner_matToEucl U (M ω)).symm
  have hcomm := (innerSL ℝ (matToEucl m n U)).integral_comp_comm hInt
  simp only [innerSL_apply_apply] at hcomm
  rw [h1, hcomm, ← matToEucl_matIntegral hM, inner_matToEucl]

theorem integral_inner_right_matIntegral {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {m n : ℕ} {M : Ω → Matrix (Fin m) (Fin n) ℝ} (hM : MatIntegrable M P)
    (V : Matrix (Fin m) (Fin n) ℝ) :
    ∫ ω, ⟪M ω, V⟫_ℝ ∂P = ⟪matIntegral M P, V⟫_ℝ := by
  have hcomm : (fun ω ↦ ⟪M ω, V⟫_ℝ) = fun ω ↦ ⟪V, M ω⟫_ℝ :=
    funext fun ω ↦ real_inner_comm V (M ω)
  rw [hcomm, integral_inner_left_matIntegral V hM, real_inner_comm]

end MatrixIntegralInner

end MatrixIntegralAndEucl

section Projections

open scoped Matrix.Norms.Frobenius

/-- Left-sketch orthogonal projection matrix `H_B = B * (Bᵀ * B)† * Bᵀ`. -/
def leftProj {m r : ℕ} (B : Matrix (Fin m) (Fin r) ℝ) : Matrix (Fin m) (Fin m) ℝ :=
  B * (Bᵀ * B).pinv * Bᵀ

theorem leftProj_def {m r : ℕ} (B : Matrix (Fin m) (Fin r) ℝ) :
    leftProj B = B * (Bᵀ * B).pinv * Bᵀ :=
  rfl

/-- Right-sketch orthogonal projection matrix `H_A = Aᵀ * (A * Aᵀ)† * A`. -/
def rightProj {r n : ℕ} (A : Matrix (Fin r) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Aᵀ * (A * Aᵀ).pinv * A

theorem rightProj_def {r n : ℕ} (A : Matrix (Fin r) (Fin n) ℝ) :
    rightProj A = Aᵀ * (A * Aᵀ).pinv * A :=
  rfl

private lemma pinv_transpose_mul_self {m r : ℕ} (B : Matrix (Fin m) (Fin r) ℝ) :
    (Bᵀ * B).pinv = B.pinv * B.pinvᵀ := by
  refine (Matrix.pinv_eq_iff_isMoorePenroseInverse).mpr ?_
  have h1 : (B * B.pinv)ᵀ = B * B.pinv :=
    (Matrix.isHermitian_mul_pinv B).isSymm.eq
  have h2 : (B.pinv * B)ᵀ = B.pinv * B :=
    (Matrix.isHermitian_pinv_mul B).isSymm.eq
  have hMG : Bᵀ * B * (B.pinv * B.pinvᵀ) = B.pinv * B := by
    calc
      Bᵀ * B * (B.pinv * B.pinvᵀ)
          = Bᵀ * (B * B.pinv) * B.pinvᵀ := by simp only [Matrix.mul_assoc]
      _ = Bᵀ * (B * B.pinv)ᵀ * B.pinvᵀ := by rw [h1]
      _ = (B * B.pinv * B)ᵀ * B.pinvᵀ := by rw [← Matrix.transpose_mul]
      _ = Bᵀ * B.pinvᵀ := by rw [Matrix.mul_pinv_mul_self]
      _ = (B.pinv * B)ᵀ := (Matrix.transpose_mul B.pinv B).symm
      _ = B.pinv * B := h2
  have hGM : B.pinv * B.pinvᵀ * (Bᵀ * B) = B.pinv * B := by
    calc
      B.pinv * B.pinvᵀ * (Bᵀ * B)
          = B.pinv * (B * B.pinv)ᵀ * B := by
            simp only [Matrix.mul_assoc, Matrix.transpose_mul]
      _ = B.pinv * (B * B.pinv) * B := by rw [h1]
      _ = B.pinv * (B * B.pinv * B) := by simp only [Matrix.mul_assoc]
      _ = B.pinv * B := by rw [Matrix.mul_pinv_mul_self]
  refine ⟨?_, ?_, ?_, ?_⟩
  · calc
      Bᵀ * B * (B.pinv * B.pinvᵀ) * (Bᵀ * B)
          = Bᵀ * B * (B.pinv * B.pinvᵀ * (Bᵀ * B)) := by simp only [Matrix.mul_assoc]
      _ = Bᵀ * B * (B.pinv * B) := by rw [hGM]
      _ = Bᵀ * (B * B.pinv * B) := by simp only [Matrix.mul_assoc]
      _ = Bᵀ * B := by rw [Matrix.mul_pinv_mul_self]
  · calc
      B.pinv * B.pinvᵀ * (Bᵀ * B) * (B.pinv * B.pinvᵀ)
          = (B.pinv * B.pinvᵀ * (Bᵀ * B)) * (B.pinv * B.pinvᵀ) := rfl
      _ = (B.pinv * B) * (B.pinv * B.pinvᵀ) := by rw [hGM]
      _ = (B.pinv * B * B.pinv) * B.pinvᵀ := by simp only [Matrix.mul_assoc]
      _ = B.pinv * B.pinvᵀ := by rw [Matrix.pinv_mul_self_mul_pinv]
  · rw [hMG]; exact Matrix.isHermitian_pinv_mul B
  · rw [hGM]; exact Matrix.isHermitian_pinv_mul B

/-- `leftProj B` coincides with `B.rangeProjector = B * B.pinv`. -/
theorem leftProj_eq_rangeProjector {m r : ℕ} (B : Matrix (Fin m) (Fin r) ℝ) :
    leftProj B = B.rangeProjector := by
  have hsym : (B * B.pinv)ᵀ = B * B.pinv :=
    (Matrix.isHermitian_mul_pinv B).isSymm.eq
  rw [leftProj, pinv_transpose_mul_self, Matrix.rangeProjector_def]
  calc
    B * (B.pinv * B.pinvᵀ) * Bᵀ
        = (B * B.pinv) * (B * B.pinv)ᵀ := by
          simp only [Matrix.mul_assoc, Matrix.transpose_mul]
    _ = (B * B.pinv) * (B * B.pinv) := by rw [hsym]
    _ = B * B.pinv := by rw [← Matrix.mul_assoc, Matrix.mul_pinv_mul_self]

/-- `rightProj A` coincides with `Aᵀ.rangeProjector = A.pinv * A`. -/
theorem rightProj_eq_rangeProjector_transpose {r n : ℕ} (A : Matrix (Fin r) (Fin n) ℝ) :
    rightProj A = Aᵀ.rangeProjector := by
  have hleft := leftProj_eq_rangeProjector Aᵀ
  rw [rightProj]
  simpa only [leftProj, Matrix.transpose_transpose] using hleft

/-- `rightProj A` equals `A.pinv * A`. -/
theorem rightProj_eq_pinv_mul {r n : ℕ} (A : Matrix (Fin r) (Fin n) ℝ) :
    rightProj A = A.pinv * A := by
  rw [rightProj_eq_rangeProjector_transpose, Matrix.rangeProjector_def]
  have h1 : Aᵀ.pinv = A.pinvᵀ := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using Matrix.pinv_conjTranspose A
  rw [h1, ← Matrix.transpose_mul, (Matrix.isHermitian_pinv_mul A).isSymm.eq]

theorem leftProj_transpose {m r : ℕ} (B : Matrix (Fin m) (Fin r) ℝ) :
    (leftProj B)ᵀ = leftProj B := by
  rw [leftProj_eq_rangeProjector, Matrix.transpose_rangeProjector]

theorem rightProj_transpose {r n : ℕ} (A : Matrix (Fin r) (Fin n) ℝ) :
    (rightProj A)ᵀ = rightProj A := by
  rw [rightProj_eq_rangeProjector_transpose, Matrix.transpose_rangeProjector]

theorem isHermitian_leftProj {m r : ℕ} (B : Matrix (Fin m) (Fin r) ℝ) :
    (leftProj B).IsHermitian := by
  rw [leftProj_eq_rangeProjector, Matrix.rangeProjector_def]
  exact Matrix.isHermitian_mul_pinv B

theorem isHermitian_rightProj {r n : ℕ} (A : Matrix (Fin r) (Fin n) ℝ) :
    (rightProj A).IsHermitian := by
  rw [rightProj_eq_rangeProjector_transpose, Matrix.rangeProjector_def]
  exact Matrix.isHermitian_mul_pinv Aᵀ

theorem leftProj_mul_self {m r : ℕ} (B : Matrix (Fin m) (Fin r) ℝ) :
    leftProj B * leftProj B = leftProj B := by
  rw [leftProj_eq_rangeProjector, Matrix.rangeProjector_mul_self]

theorem rightProj_mul_self {r n : ℕ} (A : Matrix (Fin r) (Fin n) ℝ) :
    rightProj A * rightProj A = rightProj A := by
  rw [rightProj_eq_rangeProjector_transpose, Matrix.rangeProjector_mul_self]

theorem isStarProjection_leftProj {m r : ℕ} (B : Matrix (Fin m) (Fin r) ℝ) :
    IsStarProjection (leftProj B) :=
  ⟨leftProj_mul_self B, Matrix.isHermitian_iff_isSelfAdjoint.mp (isHermitian_leftProj B)⟩

theorem isStarProjection_rightProj {r n : ℕ} (A : Matrix (Fin r) (Fin n) ℝ) :
    IsStarProjection (rightProj A) :=
  ⟨rightProj_mul_self A, Matrix.isHermitian_iff_isSelfAdjoint.mp (isHermitian_rightProj A)⟩

theorem posSemidef_leftProj {m r : ℕ} (B : Matrix (Fin m) (Fin r) ℝ) :
    (leftProj B).PosSemidef := by
  rw [leftProj_eq_rangeProjector]; exact Matrix.posSemidef_rangeProjector B

theorem posSemidef_rightProj {r n : ℕ} (A : Matrix (Fin r) (Fin n) ℝ) :
    (rightProj A).PosSemidef := by
  rw [rightProj_eq_rangeProjector_transpose]; exact Matrix.posSemidef_rangeProjector Aᵀ

theorem leftProj_le_one {m r : ℕ} (B : Matrix (Fin m) (Fin r) ℝ) : leftProj B ≤ 1 := by
  rw [leftProj_eq_rangeProjector]; exact Matrix.rangeProjector_le_one B

theorem rightProj_le_one {r n : ℕ} (A : Matrix (Fin r) (Fin n) ℝ) : rightProj A ≤ 1 := by
  rw [rightProj_eq_rangeProjector_transpose]; exact Matrix.rangeProjector_le_one Aᵀ

theorem leftProj_mul_eq_self {m r : ℕ} (B : Matrix (Fin m) (Fin r) ℝ) :
    leftProj B * B = B := by
  rw [leftProj_eq_rangeProjector, Matrix.rangeProjector_mul_eq_self]

theorem mul_rightProj_eq_self {r n : ℕ} (A : Matrix (Fin r) (Fin n) ℝ) :
    A * rightProj A = A := by
  rw [rightProj_eq_pinv_mul, ← Matrix.mul_assoc, Matrix.mul_pinv_mul_self]

@[fun_prop]
theorem measurable_leftProj (m r : ℕ) :
    Measurable (leftProj (m := m) (r := r)) := by
  have h : (leftProj (m := m) (r := r)) = Matrix.rangeProjector :=
    funext leftProj_eq_rangeProjector
  rw [h]
  exact Matrix.measurable_rangeProjector

@[fun_prop]
theorem measurable_rightProj (r n : ℕ) :
    Measurable (rightProj (r := r) (n := n)) := by
  have h : (rightProj (r := r) (n := n)) = fun A ↦ Aᵀ.rangeProjector :=
    funext rightProj_eq_rangeProjector_transpose
  rw [h]
  refine (Matrix.measurable_rangeProjector).comp ?_
  exact measurable_pi_iff.mpr fun i ↦ measurable_pi_iff.mpr fun j ↦
    Matrix.measurable_apply (i := j) (j := i)

/-- Projection orthogonality for `leftProj`:
`⟪U, leftProj B * V⟫_ℝ = ⟪leftProj B * U, leftProj B * V⟫_ℝ`. -/
theorem inner_leftProj_mul_eq {m n r : ℕ} (B : Matrix (Fin m) (Fin r) ℝ)
    (U V : Matrix (Fin m) (Fin n) ℝ) :
    ⟪U, leftProj B * V⟫_ℝ = ⟪leftProj B * U, leftProj B * V⟫_ℝ := by
  symm
  calc
    ⟪leftProj B * U, leftProj B * V⟫_ℝ
        = ⟪U, (leftProj B)ᵀ * (leftProj B * V)⟫_ℝ := by
          rw [real_inner_comm, frobenius_inner_mul_left, real_inner_comm]
    _ = ⟪U, leftProj B * V⟫_ℝ := by
          rw [leftProj_transpose, ← Matrix.mul_assoc, leftProj_mul_self]

/-- Projection norm identity for `leftProj`: `‖leftProj B * V‖ ^ 2 = ⟪V, leftProj B * V⟫_ℝ`. -/
theorem norm_leftProj_mul_sq {m n r : ℕ} (B : Matrix (Fin m) (Fin r) ℝ)
    (V : Matrix (Fin m) (Fin n) ℝ) :
    ‖leftProj B * V‖ ^ 2 = ⟪V, leftProj B * V⟫_ℝ := by
  rw [← real_inner_self_eq_norm_sq, ← inner_leftProj_mul_eq]

/-- Projection orthogonality for `rightProj`:
`⟪U, V * rightProj A⟫_ℝ = ⟪U * rightProj A, V * rightProj A⟫_ℝ`. -/
theorem inner_mul_rightProj_eq {m n r : ℕ} (A : Matrix (Fin r) (Fin n) ℝ)
    (U V : Matrix (Fin m) (Fin n) ℝ) :
    ⟪U, V * rightProj A⟫_ℝ = ⟪U * rightProj A, V * rightProj A⟫_ℝ := by
  rw [frobenius_inner_mul_right, rightProj_transpose]
  symm
  rw [frobenius_inner_mul_right, rightProj_transpose, Matrix.mul_assoc, rightProj_mul_self]

/-- Projection norm identity for `rightProj`: `‖V * rightProj A‖ ^ 2 = ⟪V, V * rightProj A⟫_ℝ`. -/
theorem norm_mul_rightProj_sq {m n r : ℕ} (A : Matrix (Fin r) (Fin n) ℝ)
    (V : Matrix (Fin m) (Fin n) ℝ) :
    ‖V * rightProj A‖ ^ 2 = ⟪V, V * rightProj A⟫_ℝ := by
  rw [← real_inner_self_eq_norm_sq, ← inner_mul_rightProj_eq]

/-- Orthogonality contracts Frobenius norm under left projection: `‖leftProj B * V‖ ≤ ‖V‖`. -/
theorem norm_leftProj_mul_le {m n r : ℕ} (B : Matrix (Fin m) (Fin r) ℝ)
    (V : Matrix (Fin m) (Fin n) ℝ) :
    ‖leftProj B * V‖ ≤ ‖V‖ := by
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  have hcomp : V = leftProj B * V + (1 - leftProj B) * V := by
    rw [Matrix.sub_mul, Matrix.one_mul, add_sub_cancel]
  have horth : ⟪leftProj B * V, (1 - leftProj B) * V⟫_ℝ = 0 := by
    rw [frobenius_inner_mul_left, Matrix.transpose_sub, Matrix.transpose_one,
      leftProj_transpose, Matrix.sub_mul, Matrix.one_mul, ← Matrix.mul_assoc,
      leftProj_mul_self, sub_self, inner_zero_left]
  have hpyth : ‖V‖ ^ 2 = ‖leftProj B * V‖ ^ 2 + ‖(1 - leftProj B) * V‖ ^ 2 := by
    conv_lhs => rw [hcomp]
    rw [norm_add_sq_real, horth]; ring
  linarith [sq_nonneg ‖(1 - leftProj B) * V‖]

/-- Orthogonality contracts Frobenius norm under right projection: `‖V * rightProj A‖ ≤ ‖V‖`. -/
theorem norm_mul_rightProj_le {m n r : ℕ} (A : Matrix (Fin r) (Fin n) ℝ)
    (V : Matrix (Fin m) (Fin n) ℝ) :
    ‖V * rightProj A‖ ≤ ‖V‖ := by
  rw [← frobenius_norm_transpose (V * rightProj A), ← frobenius_norm_transpose V,
    Matrix.transpose_mul, rightProj_transpose, rightProj_eq_rangeProjector_transpose,
    ← leftProj_eq_rangeProjector]
  exact norm_leftProj_mul_le Aᵀ Vᵀ

/-- Frobenius norm bound on a left projection matrix: `‖leftProj B‖ ≤ √(m : ℝ)`. -/
theorem norm_leftProj_le_sqrt {m r : ℕ} (B : Matrix (Fin m) (Fin r) ℝ) :
    ‖leftProj B‖ ≤ √(m : ℝ) := by
  have h := norm_leftProj_mul_le B (1 : Matrix (Fin m) (Fin m) ℝ)
  rw [Matrix.mul_one] at h
  refine h.trans_eq ?_
  refine (sq_eq_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp ?_
  rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_inner_eq_trace_conjTranspose_mul,
    Matrix.conjTranspose_one, Matrix.mul_one, Matrix.trace_one, Fintype.card_fin,
    Real.sq_sqrt (Nat.cast_nonneg m)]

/-- Frobenius norm bound on a right projection matrix: `‖rightProj A‖ ≤ √(n : ℝ)`. -/
theorem norm_rightProj_le_sqrt {r n : ℕ} (A : Matrix (Fin r) (Fin n) ℝ) :
    ‖rightProj A‖ ≤ √(n : ℝ) := by
  have h := norm_mul_rightProj_le A (1 : Matrix (Fin n) (Fin n) ℝ)
  rw [Matrix.one_mul] at h
  refine h.trans_eq ?_
  refine (sq_eq_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp ?_
  rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_inner_eq_trace_conjTranspose_mul,
    Matrix.conjTranspose_one, Matrix.mul_one, Matrix.trace_one, Fintype.card_fin,
    Real.sq_sqrt (Nat.cast_nonneg n)]

end Projections

section RayleighAndExpectedProj

open scoped Matrix.Norms.Frobenius

/-- Minimum eigenvalue `λ_min(H)` of a real Hermitian matrix `H` on nonempty `Fin d`. -/
def matMinEig {d : ℕ} [NeZero d] (H : Matrix (Fin d) (Fin d) ℝ) (hH : H.IsHermitian) : ℝ :=
  hH.eigenvalues₀ ⟨Fintype.card (Fin d) - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩

/-- Maximum eigenvalue `λ_max(H)` of a real Hermitian matrix `H` on nonempty `Fin d`. -/
def matMaxEig {d : ℕ} [NeZero d] (H : Matrix (Fin d) (Fin d) ℝ) (hH : H.IsHermitian) : ℝ :=
  hH.eigenvalues₀ ⟨0, Fintype.card_pos⟩

theorem matMinEig_le_matMaxEig {d : ℕ} [NeZero d] {H : Matrix (Fin d) (Fin d) ℝ}
    (hH : H.IsHermitian) : matMinEig H hH ≤ matMaxEig H hH :=
  hH.eigenvalues₀_antitone (Fin.zero_le _)

theorem matMinEig_nonneg {d : ℕ} [NeZero d] {H : Matrix (Fin d) (Fin d) ℝ}
    (hH : H.PosSemidef) : 0 ≤ matMinEig H hH.isHermitian :=
  hH.eigenvalues₀_nonneg _

/-- Probability-weighted minimum eigenvalue
`λ_min^p = p * λ_min(H_B) + (1 - p) * λ_min(H_A)`. -/
def lambdaMinP {m n : ℕ} [NeZero m] [NeZero n] (p : ℝ)
    (HbarB : Matrix (Fin m) (Fin m) ℝ) (hHB : HbarB.IsHermitian)
    (HbarA : Matrix (Fin n) (Fin n) ℝ) (hHA : HbarA.IsHermitian) : ℝ :=
  p * matMinEig HbarB hHB + (1 - p) * matMinEig HbarA hHA

theorem lambdaMinP_def {m n : ℕ} [NeZero m] [NeZero n] (p : ℝ)
    (HbarB : Matrix (Fin m) (Fin m) ℝ) (hHB : HbarB.IsHermitian)
    (HbarA : Matrix (Fin n) (Fin n) ℝ) (hHA : HbarA.IsHermitian) :
    lambdaMinP p HbarB hHB HbarA hHA =
      p * matMinEig HbarB hHB + (1 - p) * matMinEig HbarA hHA :=
  rfl

/-- Probability-weighted maximum eigenvalue
`λ_max^p = p * λ_max(H_B) + (1 - p) * λ_max(H_A)`. -/
def lambdaMaxP {m n : ℕ} [NeZero m] [NeZero n] (p : ℝ)
    (HbarB : Matrix (Fin m) (Fin m) ℝ) (hHB : HbarB.IsHermitian)
    (HbarA : Matrix (Fin n) (Fin n) ℝ) (hHA : HbarA.IsHermitian) : ℝ :=
  p * matMaxEig HbarB hHB + (1 - p) * matMaxEig HbarA hHA

theorem lambdaMaxP_def {m n : ℕ} [NeZero m] [NeZero n] (p : ℝ)
    (HbarB : Matrix (Fin m) (Fin m) ℝ) (hHB : HbarB.IsHermitian)
    (HbarA : Matrix (Fin n) (Fin n) ℝ) (hHA : HbarA.IsHermitian) :
    lambdaMaxP p HbarB hHB HbarA hHA =
      p * matMaxEig HbarB hHB + (1 - p) * matMaxEig HbarA hHA :=
  rfl

theorem lambdaMinP_le_lambdaMaxP {m n : ℕ} [NeZero m] [NeZero n] {p : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {HbarB : Matrix (Fin m) (Fin m) ℝ} (hHB : HbarB.IsHermitian)
    {HbarA : Matrix (Fin n) (Fin n) ℝ} (hHA : HbarA.IsHermitian) :
    lambdaMinP p HbarB hHB HbarA hHA ≤ lambdaMaxP p HbarB hHB HbarA hHA :=
  add_le_add (mul_le_mul_of_nonneg_left (matMinEig_le_matMaxEig hHB) hp0)
    (mul_le_mul_of_nonneg_left (matMinEig_le_matMaxEig hHA) (sub_nonneg.mpr hp1))

theorem lambdaMinP_nonneg {m n : ℕ} [NeZero m] [NeZero n] {p : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {HbarB : Matrix (Fin m) (Fin m) ℝ} (hHB : HbarB.PosSemidef)
    {HbarA : Matrix (Fin n) (Fin n) ℝ} (hHA : HbarA.PosSemidef) :
    0 ≤ lambdaMinP p HbarB hHB.isHermitian HbarA hHA.isHermitian :=
  add_nonneg (mul_nonneg hp0 (matMinEig_nonneg hHB))
    (mul_nonneg (sub_nonneg.mpr hp1) (matMinEig_nonneg hHA))

private lemma inner_col_eq {m n : ℕ} (V : Matrix (Fin m) (Fin n) ℝ)
    (H : Matrix (Fin m) (Fin m) ℝ) :
    ⟪V, H * V⟫_ℝ =
      ∑ j : Fin n, ⟪WithLp.toLp 2 (fun i : Fin m ↦ V i j),
        H.toEuclideanLin (WithLp.toLp 2 (fun i : Fin m ↦ V i j))⟫_ℝ := by
  rw [Matrix.frobenius_real_inner_eq_sum_mul, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [PiLp.inner_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [PiLp.toLp_apply, RCLike.inner_apply', conj_trivial, Matrix.toEuclideanLin,
    Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Matrix.mul_apply, mul_comm]

/-- Left-multiplication Frobenius Rayleigh lower bound:
`matMinEig H hH * ‖V‖ ^ 2 ≤ ⟪V, H * V⟫_ℝ`. -/
theorem matMinEig_mul_norm_sq_le_inner_mul {m n : ℕ} [NeZero m]
    {H : Matrix (Fin m) (Fin m) ℝ} (hH : H.IsHermitian) (V : Matrix (Fin m) (Fin n) ℝ) :
    matMinEig H hH * ‖V‖ ^ 2 ≤ ⟪V, H * V⟫_ℝ := by
  rw [frobenius_norm_sq_eq_sum_cols, inner_col_eq, Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  exact hH.eigenvalues₀_last_mul_norm_sq_le_inner_toEuclideanLin
    (WithLp.toLp 2 (fun i : Fin m ↦ V i j))

/-- Left-multiplication Frobenius Rayleigh upper bound:
`⟪V, H * V⟫_ℝ ≤ matMaxEig H hH * ‖V‖ ^ 2`. -/
theorem inner_mul_le_matMaxEig_mul_norm_sq {m n : ℕ} [NeZero m]
    {H : Matrix (Fin m) (Fin m) ℝ} (hH : H.IsHermitian) (V : Matrix (Fin m) (Fin n) ℝ) :
    ⟪V, H * V⟫_ℝ ≤ matMaxEig H hH * ‖V‖ ^ 2 := by
  rw [frobenius_norm_sq_eq_sum_cols, inner_col_eq, Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  exact hH.inner_toEuclideanLin_le_eigenvalues₀_zero_mul_norm_sq
    (WithLp.toLp 2 (fun i : Fin m ↦ V i j))

/-- Right-multiplication Frobenius Rayleigh lower bound for symmetric `H`:
`matMinEig H hH * ‖V‖ ^ 2 ≤ ⟪V, V * H⟫_ℝ`. -/
theorem matMinEig_mul_norm_sq_le_inner_mul_right {m n : ℕ} [NeZero n]
    {H : Matrix (Fin n) (Fin n) ℝ} (hH : H.IsHermitian) (V : Matrix (Fin m) (Fin n) ℝ) :
    matMinEig H hH * ‖V‖ ^ 2 ≤ ⟪V, V * H⟫_ℝ := by
  rw [← frobenius_norm_transpose V, ← frobenius_inner_transpose V (V * H), Matrix.transpose_mul,
    hH.isSymm.eq]
  exact matMinEig_mul_norm_sq_le_inner_mul hH Vᵀ

/-- Right-multiplication Frobenius Rayleigh upper bound for symmetric `H`:
`⟪V, V * H⟫_ℝ ≤ matMaxEig H hH * ‖V‖ ^ 2`. -/
theorem inner_mul_right_le_matMaxEig_mul_norm_sq {m n : ℕ} [NeZero n]
    {H : Matrix (Fin n) (Fin n) ℝ} (hH : H.IsHermitian) (V : Matrix (Fin m) (Fin n) ℝ) :
    ⟪V, V * H⟫_ℝ ≤ matMaxEig H hH * ‖V‖ ^ 2 := by
  rw [← frobenius_norm_transpose V, ← frobenius_inner_transpose V (V * H), Matrix.transpose_mul,
    hH.isSymm.eq]
  exact inner_mul_le_matMaxEig_mul_norm_sq hH Vᵀ

/-- If `H` is symmetric and `H ≤ 1` in the Loewner order, then `matMaxEig H hH ≤ 1`. -/
theorem matMaxEig_le_one_of_le_one {d : ℕ} [NeZero d] {H : Matrix (Fin d) (Fin d) ℝ}
    (hH : H.IsHermitian) (hle : H ≤ 1) : matMaxEig H hH ≤ 1 := by
  have hT := Matrix.isSymmetric_toEuclideanLin_iff.mpr hH
  set b := hT.eigenvectorBasis finrank_euclideanSpace
  let idx0 : Fin (Fintype.card (Fin d)) := ⟨0, Fintype.card_pos⟩
  have hu₀ : ‖b idx0‖ = 1 := b.orthonormal.1 idx0
  have heig : H.toEuclideanLin (b idx0) = hH.eigenvalues₀ idx0 • b idx0 :=
    hT.apply_eigenvectorBasis finrank_euclideanSpace idx0
  have hq : ⟪b idx0, H.toEuclideanLin (b idx0)⟫_ℝ = matMaxEig H hH := by
    rw [heig, real_inner_smul_right, real_inner_self_eq_norm_sq, hu₀, one_pow, mul_one,
      matMaxEig]
  have hdot : dotProduct (b idx0).ofLp (H *ᵥ (b idx0).ofLp) ≤
      dotProduct (b idx0).ofLp ((1 : Matrix (Fin d) (Fin d) ℝ) *ᵥ (b idx0).ofLp) := by
    have hdiff := (Matrix.le_iff.mp hle).dotProduct_mulVec_nonneg (b idx0).ofLp
    rw [star_trivial, Matrix.sub_mulVec, dotProduct_sub, sub_nonneg] at hdiff
    exact hdiff
  have hinner_eq :
      ⟪b idx0, H.toEuclideanLin (b idx0)⟫_ℝ = dotProduct (b idx0).ofLp (H *ᵥ (b idx0).ofLp) := by
    rw [PiLp.inner_apply]
    simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, RCLike.inner_apply', conj_trivial,
      dotProduct]
  have h1_eq : dotProduct (b idx0).ofLp ((1 : Matrix (Fin d) (Fin d) ℝ) *ᵥ (b idx0).ofLp) = 1 := by
    rw [Matrix.one_mulVec]
    have hsq := EuclideanSpace.real_norm_sq_eq (b idx0)
    rw [hu₀, one_pow] at hsq
    simpa only [dotProduct, sq] using hsq.symm
  linarith [hq, hdot, hinner_eq, h1_eq]

/-- If `∀ ω, (H ω).IsSymm`, `(H ω).PosSemidef`, and `H ω ≤ 1` on a probability space, then the
entrywise expectation `matIntegral H P` is Hermitian, positive semidefinite, and `≤ 1`. -/
theorem matIntegral_proj_isHermitian_posSemidef_le_one {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {d : ℕ}
    (H : Ω → Matrix (Fin d) (Fin d) ℝ) (hHint : MatIntegrable H P)
    (hsym : ∀ ω, (H ω).IsSymm) (hpsd : ∀ ω, (H ω).PosSemidef) (hle : ∀ ω, H ω ≤ 1) :
    (matIntegral H P).IsHermitian ∧ (matIntegral H P).PosSemidef ∧ matIntegral H P ≤ 1 := by
  have hsym_int : (matIntegral H P).IsSymm := by
    ext i j
    simp only [Matrix.transpose_apply, matIntegral, Matrix.of_apply]
    exact integral_congr_ae (ae_of_all P fun ω ↦ (congrFun (congrFun (hsym ω).eq j) i).symm)
  have hquad_int : ∀ x : Fin d → ℝ,
      dotProduct x ((matIntegral H P) *ᵥ x) = ∫ ω, dotProduct x (H ω *ᵥ x) ∂P := fun x ↦ by
    simp only [dotProduct, Matrix.mulVec, matIntegral, Matrix.of_apply]
    simp_rw [Finset.mul_sum]
    rw [integral_finsetSum _ fun i _ ↦ ?_]
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [integral_finsetSum _ fun j _ ↦ ?_]
      · refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [← integral_mul_const, ← integral_const_mul]
      · exact ((hHint i j).mul_const (x j)).const_mul (x i)
    · exact integrable_finsetSum _ fun j _ ↦ ((hHint i j).mul_const (x j)).const_mul (x i)
  have hquad_intable : ∀ x : Fin d → ℝ, Integrable (fun ω ↦ dotProduct x (H ω *ᵥ x)) P :=
    fun x ↦ by
      simp only [dotProduct, Matrix.mulVec]
      exact integrable_finsetSum _ fun i _ ↦ by
        simp_rw [Finset.mul_sum]
        exact integrable_finsetSum _ fun j _ ↦
          ((hHint i j).mul_const (x j)).const_mul (x i)
  have hpsd_int : (matIntegral H P).PosSemidef := by
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨Matrix.isHermitian_iff_isSymm.mpr hsym_int, fun x ↦ ?_⟩
    rw [star_trivial, hquad_int x]
    refine integral_nonneg fun ω ↦ ?_
    have hnn := (hpsd ω).dotProduct_mulVec_nonneg x
    rw [star_trivial] at hnn
    exact hnn
  have hle_int : matIntegral H P ≤ 1 := by
    rw [Matrix.le_iff, Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨Matrix.isHermitian_iff_isSymm.mpr (Matrix.isSymm_one.sub hsym_int), fun x ↦ ?_⟩
    rw [star_trivial, Matrix.sub_mulVec, dotProduct_sub, hquad_int x, sub_nonneg]
    have h1 : dotProduct x ((1 : Matrix (Fin d) (Fin d) ℝ) *ᵥ x) =
        ∫ _ : Ω, dotProduct x ((1 : Matrix (Fin d) (Fin d) ℝ) *ᵥ x) ∂P := by
      rw [integral_const, probReal_univ, one_smul]
    rw [h1]
    refine integral_mono (hquad_intable x) (integrable_const _) fun ω ↦ ?_
    have hdiff := (Matrix.le_iff.mp (hle ω)).dotProduct_mulVec_nonneg x
    rw [star_trivial, Matrix.sub_mulVec, dotProduct_sub, sub_nonneg] at hdiff
    exact hdiff
  exact ⟨Matrix.isHermitian_iff_isSymm.mpr hsym_int, hpsd_int, hle_int⟩

/-- Entrywise `L²` membership of `leftProj (B ω)` on any finite measure space. -/
theorem matMemLpTwo_leftProj {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    {m r : ℕ} {B : Ω → Matrix (Fin m) (Fin r) ℝ} (hB : Measurable B) :
    MatMemLpTwo (fun ω ↦ leftProj (B ω)) P := fun i j ↦ by
  have hm : Measurable (fun ω ↦ leftProj (B ω) i j) :=
    (Matrix.measurable_apply (i := i) (j := j)).comp ((measurable_leftProj m r).comp hB)
  refine MemLp.of_bound hm.aestronglyMeasurable √(m : ℝ) (ae_of_all P fun ω ↦ ?_)
  exact (Matrix.norm_apply_le_frobenius_norm (leftProj (B ω)) i j).trans (norm_leftProj_le_sqrt _)

/-- Entrywise `L²` membership of `rightProj (A ω)` on any finite measure space. -/
theorem matMemLpTwo_rightProj {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    {r n : ℕ} {A : Ω → Matrix (Fin r) (Fin n) ℝ} (hA : Measurable A) :
    MatMemLpTwo (fun ω ↦ rightProj (A ω)) P := fun i j ↦ by
  have hm : Measurable (fun ω ↦ rightProj (A ω) i j) :=
    (Matrix.measurable_apply (i := i) (j := j)).comp ((measurable_rightProj r n).comp hA)
  refine MemLp.of_bound hm.aestronglyMeasurable √(n : ℝ) (ae_of_all P fun ω ↦ ?_)
  exact (Matrix.norm_apply_le_frobenius_norm (rightProj (A ω)) i j).trans (norm_rightProj_le_sqrt _)

/-- Entrywise Bochner integrability of `leftProj (B ω)` on any finite measure space. -/
theorem matIntegrable_leftProj {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    {m r : ℕ} {B : Ω → Matrix (Fin m) (Fin r) ℝ} (hB : Measurable B) :
    MatIntegrable (fun ω ↦ leftProj (B ω)) P :=
  (matMemLpTwo_leftProj hB).matIntegrable

/-- Entrywise Bochner integrability of `rightProj (A ω)` on any finite measure space. -/
theorem matIntegrable_rightProj {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    {r n : ℕ} {A : Ω → Matrix (Fin r) (Fin n) ℝ} (hA : Measurable A) :
    MatIntegrable (fun ω ↦ rightProj (A ω)) P :=
  (matMemLpTwo_rightProj hA).matIntegrable

end RayleighAndExpectedProj

section OptimizationAssumptions

open scoped Matrix.Norms.Frobenius

/-- **Expected smoothness (ABC assumption)** for a stochastic gradient estimator `g(W, ξ)` at
points `W` with smoothness/lower-bound reference `fStar`:
`𝔼[g(W, ξ)] = grad W` and
`𝔼[‖g(W, ξ)‖^2] ≤ 2 * A₁ * (f W - fStar) + B₁ * ‖grad W‖^2 + C₁`. -/
def ExpectedSmoothnessABC {m n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (f : Matrix (Fin m) (Fin n) ℝ → ℝ)
    (grad : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ)
    (fStar A₁ B₁ C₁ : ℝ)
    (g : Ω → Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ) : Prop :=
  0 ≤ A₁ ∧ 0 ≤ B₁ ∧ 0 ≤ C₁ ∧
    ∀ W : Matrix (Fin m) (Fin n) ℝ,
      MatMemLpTwo (fun ω ↦ g ω W) P ∧
      (matIntegral (fun ω ↦ g ω W) P = grad W) ∧
      (∫ ω, ‖g ω W‖ ^ 2 ∂P ≤ 2 * A₁ * (f W - fStar) + B₁ * ‖grad W‖ ^ 2 + C₁)

theorem expectedSmoothnessABC_def {m n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (f : Matrix (Fin m) (Fin n) ℝ → ℝ)
    (grad : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ)
    (fStar A₁ B₁ C₁ : ℝ)
    (g : Ω → Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ) :
    ExpectedSmoothnessABC P f grad fStar A₁ B₁ C₁ g ↔
      0 ≤ A₁ ∧ 0 ≤ B₁ ∧ 0 ≤ C₁ ∧
        ∀ W : Matrix (Fin m) (Fin n) ℝ,
          MatMemLpTwo (fun ω ↦ g ω W) P ∧
          (matIntegral (fun ω ↦ g ω W) P = grad W) ∧
          (∫ ω, ‖g ω W‖ ^ 2 ∂P ≤ 2 * A₁ * (f W - fStar) + B₁ * ‖grad W‖ ^ 2 + C₁) :=
  Iff.rfl

/-- **Bounded variance** for a stochastic gradient `gradXi ξ W` drawn from distribution `D`:
`𝔼[gradXi ξ W] = grad W` and `𝔼[‖gradXi ξ W - grad W‖^2] ≤ σ ^ 2`. -/
def BoundedVariance {m n : ℕ} {Ξ : Type*} [MeasurableSpace Ξ]
    (D : Measure Ξ) (grad : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ)
    (σ : ℝ) (gradXi : Ξ → Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ) : Prop :=
  0 ≤ σ ∧
    ∀ W : Matrix (Fin m) (Fin n) ℝ,
      MatMemLpTwo (fun ξ ↦ gradXi ξ W) D ∧
      (matIntegral (fun ξ ↦ gradXi ξ W) D = grad W) ∧
      (∫ ξ, ‖gradXi ξ W - grad W‖ ^ 2 ∂D ≤ σ ^ 2)

theorem boundedVariance_def {m n : ℕ} {Ξ : Type*} [MeasurableSpace Ξ]
    (D : Measure Ξ) (grad : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ)
    (σ : ℝ) (gradXi : Ξ → Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ) :
    BoundedVariance D grad σ gradXi ↔
      0 ≤ σ ∧
        ∀ W : Matrix (Fin m) (Fin n) ℝ,
          MatMemLpTwo (fun ξ ↦ gradXi ξ W) D ∧
          (matIntegral (fun ξ ↦ gradXi ξ W) D = grad W) ∧
          (∫ ξ, ‖gradXi ξ W - grad W‖ ^ 2 ∂D ≤ σ ^ 2) :=
  Iff.rfl

/-- **Function dissimilarity at the optimum** (`Δ* = f* - (1 / M) * ∑ l, f_l* ≥ 0`) for
finite-sum/distributed optimization `f W = (1 / M) * ∑ l, f_l l W`. -/
def FunctionDissimilarity {m n M : ℕ}
    (f : Fin M → Matrix (Fin m) (Fin n) ℝ → ℝ) (fStar : ℝ) (fStarLoc : Fin M → ℝ) : Prop :=
  (∀ W : Matrix (Fin m) (Fin n) ℝ, fStar ≤ (M : ℝ)⁻¹ * ∑ l : Fin M, f l W) ∧
    (∀ l : Fin M, ∀ W : Matrix (Fin m) (Fin n) ℝ, fStarLoc l ≤ f l W) ∧
    (M : ℝ)⁻¹ * ∑ l : Fin M, fStarLoc l ≤ fStar

theorem functionDissimilarity_def {m n M : ℕ}
    (f : Fin M → Matrix (Fin m) (Fin n) ℝ → ℝ) (fStar : ℝ) (fStarLoc : Fin M → ℝ) :
    FunctionDissimilarity f fStar fStarLoc ↔
      (∀ W : Matrix (Fin m) (Fin n) ℝ, fStar ≤ (M : ℝ)⁻¹ * ∑ l : Fin M, f l W) ∧
        (∀ l : Fin M, ∀ W : Matrix (Fin m) (Fin n) ℝ, fStarLoc l ≤ f l W) ∧
        (M : ℝ)⁻¹ * ∑ l : Fin M, fStarLoc l ≤ fStar :=
  Iff.rfl

/-- Self-bounding gradient inequality for `L`-smooth functions bounded below by `fStar`
(without needing an attained minimizer): `‖grad W‖ ^ 2 ≤ 2 * L * (f W - fStar)`. -/
theorem norm_grad_sq_le_two_mul_sub_of_le {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {L fStar : ℝ} {f : E → ℝ} {grad : E → E}
    (hsmooth : TauCeti.HasLipschitzGrad L f grad) (hlow : ∀ W, fStar ≤ f W) (W : E) :
    ‖grad W‖ ^ 2 ≤ 2 * L * (f W - fStar) := by
  rcases hsmooth.nonneg.eq_or_lt with hL0 | hLpos
  · have hgrad0 : ‖grad W‖ ^ 2 = 0 := by
      by_contra hne
      let t : ℝ := (f W - fStar + 1) / ‖grad W‖ ^ 2
      have hsub : W - t • grad W - W = -(t • grad W) := by abel
      have ht := hsmooth.apply_le_add_inner_add_div_norm_sq W (W - t • grad W)
      rw [hsub, ← hL0, zero_div, zero_mul, add_zero, inner_neg_right, real_inner_smul_right,
        real_inner_self_eq_norm_sq] at ht
      have hcancel : t * ‖grad W‖ ^ 2 = f W - fStar + 1 := div_mul_cancel₀ _ hne
      linarith [hlow (W - t • grad W)]
    simp [hgrad0, ← hL0]
  · have hstep := hsmooth.apply_le_add_inner_add_div_norm_sq W (W - L⁻¹ • grad W)
    have hsub : W - L⁻¹ • grad W - W = -(L⁻¹ • grad W) := by abel
    rw [hsub, inner_neg_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
      norm_neg, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hLpos.le), mul_pow] at hstep
    have hlow' := hlow (W - L⁻¹ • grad W)
    have hL_ne : L ≠ 0 := hLpos.ne'
    have halg : -(L⁻¹ * ‖grad W‖ ^ 2) + L / 2 * (L⁻¹ ^ 2 * ‖grad W‖ ^ 2) =
        -(2 * L)⁻¹ * ‖grad W‖ ^ 2 := by field_simp [hL_ne]; ring
    rw [add_assoc, halg] at hstep
    have hmul : 2 * L * (fStar - f W) ≤ 2 * L * (-(2 * L)⁻¹ * ‖grad W‖ ^ 2) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have hrhs : 2 * L * (-(2 * L)⁻¹ * ‖grad W‖ ^ 2) = -‖grad W‖ ^ 2 := by
      field_simp [hL_ne]
    linarith

/-- Average of `M` `L`-smooth functions is `L`-smooth with averaged gradient. -/
theorem hasLipschitzGrad_finset_avg {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {M : ℕ} [NeZero M] {L : ℝ} {f : Fin M → E → ℝ} {grad : Fin M → E → E}
    (hsmooth : ∀ l : Fin M, TauCeti.HasLipschitzGrad L (f l) (grad l)) :
    TauCeti.HasLipschitzGrad L
      (fun W ↦ (M : ℝ)⁻¹ * ∑ l : Fin M, f l W)
      (fun W ↦ (M : ℝ)⁻¹ • ∑ l : Fin M, grad l W) := by
  have hL : 0 ≤ L := (hsmooth 0).nonneg
  have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr (NeZero.pos M)
  refine ⟨hL, fun W ↦ ?_, fun W V ↦ ?_⟩
  · have hsum : HasFDerivAt (fun x ↦ ∑ l : Fin M, f l x)
        (∑ l : Fin M, innerSL ℝ (grad l W)) W :=
      HasFDerivAt.fun_sum fun l _ ↦ (hsmooth l).hasFDerivAt W
    have hconst : HasFDerivAt (fun x ↦ (M : ℝ)⁻¹ * ∑ l : Fin M, f l x)
        ((M : ℝ)⁻¹ • ∑ l : Fin M, innerSL ℝ (grad l W)) W :=
      hsum.const_mul (M : ℝ)⁻¹
    have hderiv_eq : (M : ℝ)⁻¹ • ∑ l : Fin M, innerSL ℝ (grad l W) =
        innerSL ℝ ((M : ℝ)⁻¹ • ∑ l : Fin M, grad l W) := by
      ext v
      simp only [smul_apply, FunLike.coe_sum, Finset.sum_apply,
        innerSL_apply_apply, real_inner_smul_left, sum_inner, smul_eq_mul]
    rwa [hderiv_eq] at hconst
  · rw [← smul_sub, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hM_pos.le),
      ← Finset.sum_sub_distrib]
    calc
      (M : ℝ)⁻¹ * ‖∑ l : Fin M, (grad l W - grad l V)‖
          ≤ (M : ℝ)⁻¹ * ∑ l : Fin M, ‖grad l W - grad l V‖ :=
            mul_le_mul_of_nonneg_left (norm_sum_le _ _) (inv_nonneg.mpr hM_pos.le)
      _ ≤ (M : ℝ)⁻¹ * ∑ _l : Fin M, L * ‖W - V‖ :=
            mul_le_mul_of_nonneg_left
              (Finset.sum_le_sum fun l _ ↦ (hsmooth l).lipschitz W V)
              (inv_nonneg.mpr hM_pos.le)
      _ = L * ‖W - V‖ := by
            rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, ← mul_assoc,
              inv_mul_cancel₀ hM_pos.ne', one_mul]

/-- Unrolling a contraction recursion `a (t + 1) ≤ r * a t + c` for `0 ≤ r < 1`:
`a T ≤ r ^ T * a 0 + c / (1 - r)` whenever `0 ≤ c`. -/
theorem geom_recursion_le {a : ℕ → ℝ} {r c : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (hc : 0 ≤ c)
    (hrec : ∀ t : ℕ, a (t + 1) ≤ r * a t + c) :
    ∀ T : ℕ, a T ≤ r ^ T * a 0 + c / (1 - r) := by
  have h1r : 0 < 1 - r := sub_pos.mpr hr1
  have hind : ∀ T : ℕ, a T ≤ r ^ T * a 0 + c * (∑ t ∈ Finset.range T, r ^ t) := by
    intro T
    induction T with
    | zero => simp
    | succ T ih =>
      rw [Finset.sum_range_succ, pow_succ']
      calc
        a (T + 1) ≤ r * a T + c := hrec T
        _ ≤ r * (r ^ T * a 0 + c * ∑ t ∈ Finset.range T, r ^ t) + c := by gcongr
        _ = r * r ^ T * a 0 + c * (∑ t ∈ Finset.range T, r * r ^ t + 1) := by
              rw [mul_add, mul_left_comm r c _, Finset.mul_sum (a := r)]; ring
        _ = r * r ^ T * a 0 + c * (∑ t ∈ Finset.range T, r ^ (t + 1) + 1) := by
              congr 2
              refine congrArg (· + 1) (Finset.sum_congr rfl fun t _ ↦ ?_)
              rw [pow_succ']
        _ = r * r ^ T * a 0 + c * (∑ t ∈ Finset.range T, r ^ t + r ^ T) := by
              congr 2
              have hs1 := Finset.sum_range_succ' (fun t ↦ r ^ t) T
              have hs2 := Finset.sum_range_succ (fun t ↦ r ^ t) T
              linarith [pow_zero r]
  intro T
  refine (hind T).trans ?_
  have hsum : (1 - r) * ∑ t ∈ Finset.range T, r ^ t = 1 - r ^ T := by
    simpa only [mul_comm] using geom_sum_mul_neg r T
  have hsum_le : ∑ t ∈ Finset.range T, r ^ t ≤ (1 - r)⁻¹ := by
    rw [← mul_one (1 - r)⁻¹, le_inv_mul_iff₀ h1r]
    linarith [hsum, pow_nonneg hr0 T]
  have hmul : c * ∑ t ∈ Finset.range T, r ^ t ≤ c * (1 - r)⁻¹ :=
    mul_le_mul_of_nonneg_left hsum_le hc
  rw [← div_eq_mul_inv] at hmul
  linarith

/-- Nonnegativity of `1 - γ * μ * λ_min^p` from `L`-smoothness, `μ`-PL, `0 ≤ γ`, `γ * L ≤ 1`,
and `λ_min^p ≤ 1` when `f` attains a value strictly above `fStar`. -/
theorem one_sub_step_mu_lam_nonneg {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {L μ fStar γ lamMin : ℝ} {f : E → ℝ} {grad : E → E}
    (hsmooth : TauCeti.HasLipschitzGrad L f grad)
    (hpl : TauCeti.IsPolyakLojasiewicz μ fStar f grad)
    (hγ0 : 0 ≤ γ) (hγL : γ * L ≤ 1) (hlam1 : lamMin ≤ 1) (hnonconst : ∃ W, fStar < f W) :
    0 ≤ 1 - γ * μ * lamMin := by
  obtain ⟨W, hW⟩ := hnonconst
  have h1 := hpl.two_mul_sub_le_norm_sq W
  have h2 := norm_grad_sq_le_two_mul_sub_of_le hsmooth hpl.le_apply W
  have hμL : μ ≤ L := by
    have hpos : 0 < 2 * (f W - fStar) := by linarith
    have : 2 * μ * (f W - fStar) ≤ 2 * L * (f W - fStar) := h1.trans h2
    nlinarith
  rcases le_or_gt lamMin 0 with hl0 | hl0
  · have : γ * μ * lamMin ≤ 0 := mul_nonpos_of_nonneg_of_nonpos
      (mul_nonneg hγ0 hpl.pos.le) hl0
    linarith
  · have : γ * μ * lamMin ≤ γ * L * 1 := by
      calc
        γ * μ * lamMin ≤ γ * L * lamMin :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hμL hγ0) hl0.le
        _ ≤ γ * L * 1 := mul_le_mul_of_nonneg_left hlam1 (mul_nonneg hγ0 hsmooth.nonneg)
    linarith

end OptimizationAssumptions

end Papers.arxiv_2508_03820
