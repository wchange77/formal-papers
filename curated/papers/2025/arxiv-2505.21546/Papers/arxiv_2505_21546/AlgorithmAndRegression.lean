module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sajal Chakroborty, Suddhasattwa Das, "Image
   denoising as a conditional expectation", arXiv:2505.21546 (v1),
   https://arxiv.org/abs/2505.21546v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.LaxMilgram
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Measure.Dirac.Def
public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import Papers.arxiv_2505_21546.ConditionalBridge
public import Papers.arxiv_2505_21546.Kernels

import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.Topology.Instances.Matrix

/-!
# Operator-Theoretic Ridge Regression, Matrix Implementation, Patches, and Error Bounds

Formalizes the sound algebraic, operator-theoretic, matrix, patch-partition, and error-bound
constructions from Sections 2, 3, 4, and 5 of Chakroborty and Das (2025), `arXiv:2505.21546v1`:

- Operator-theoretic Tikhonov regression on real Hilbert spaces (`eqn:def:ridge`, `eqn:scheme:4`,
  `main.tex:364–373`): coercivity, self-adjointness, invertibility via Lax–Milgram, normal
  equations, unique global minimization, and the `L^2(ν)` regularized estimator.
- Matrix implementation (`algo:1`, `eqn:GM`, `eqn:scheme:5`, `main.tex:407–440, 535–549`):
  matrices `P`, `K`, `B = Pᵀ P`, `A = Kᵀ Pᵀ P K`, positive definiteness and invertibility of
  `A + θ I`, coefficient vector, RKHS reconstruction, and explicit counterexamples to the missing
  transpose in `eqn:scheme:5` and the extra pre-smoothing matrix `G_δ` in `algo:1`.
- Noise residual and signal–noise decomposition (`eqn:def:err:2`, `eqn:def:err:3`, `eqn:def:err:4`,
  `eqn:def:err:7`, `main.tex:585–639, 653–668`): empirical Markov and RKHS operators, exact
  residual splitting without spurious terms, linear signal–noise decomposition, adjoint kernel
  identity for `bKernelRepaired`, and a 2-point counterexample refuting the literal `bKernelLiteral`
  integral in `main.tex:655`.
- Patch partition and aggregation (`eqn:dpd9k`, `eqn:aed54g`, `algo:3`, `main.tex:448–462,
  503–524`): boundary-vanishing patch weights, positivity on patch interiors for bounded patches,
  and convex-combination bounds for aggregated denoised estimates.
- Repaired Approximation 3 (`eqn:def:err:5`) and variance-explicit Chebyshev tail bounds
  (`eqn:def:err:6`, `main.tex:641–688`).
- Bandwidth selection sign discrepancy and repair in Algorithm 2 and Algorithm 3
  (`main.tex:516, 777`): proof that the literal formula `R² / log ε_zero` is negative for
  `0 < ε_zero < 1`, together with the repaired positive formula `-R² / log ε_zero` achieving
  `k_Gauss = ε_zero` at distance `R`.
-/

public section

noncomputable section

open MeasureTheory Set
open scoped ENNReal NNReal Topology Matrix InnerProductSpace

namespace Papers.arxiv_2505_21546

/-! ### 1. Operator-Theoretic Tikhonov Regression (`eqn:def:ridge`, `eqn:scheme:4`) -/

section Tikhonov

variable {H₁ H₂ : Type*}
  [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂]

/-- Tikhonov normal operator `A^* A + θ I` on a real Hilbert space. -/
def ridgeOperator (A : H₁ →L[ℝ] H₂) (θ : ℝ) : H₁ →L[ℝ] H₁ :=
  A.adjoint.comp A + θ • ContinuousLinearMap.id ℝ H₁

/-- Definitional unfolding of `ridgeOperator`. -/
theorem ridgeOperator_def (A : H₁ →L[ℝ] H₂) (θ : ℝ) :
    ridgeOperator A θ = A.adjoint.comp A + θ • ContinuousLinearMap.id ℝ H₁ := by
  rfl

/-- Pointwise evaluation of `ridgeOperator`. -/
@[simp, grind =]
theorem ridgeOperator_apply (A : H₁ →L[ℝ] H₂) (θ : ℝ) (a : H₁) :
    ridgeOperator A θ a = A.adjoint (A a) + θ • a := by
  rfl

/-- Quadratic form identity `⟪(A^* A + θ I) a, a⟫_ℝ = ‖A a‖² + θ ‖a‖²`. -/
theorem ridgeOperator_inner_self (A : H₁ →L[ℝ] H₂) (θ : ℝ) (a : H₁) :
    ⟪ridgeOperator A θ a, a⟫_ℝ = ‖A a‖ ^ 2 + θ * ‖a‖ ^ 2 := by
  rw [ridgeOperator_apply, inner_add_left, ContinuousLinearMap.adjoint_inner_left,
    real_inner_self_eq_norm_sq, inner_smul_left, RCLike.conj_to_real,
    real_inner_self_eq_norm_sq]

/-- Coercivity lower bound `θ ‖a‖² ≤ ⟪(A^* A + θ I) a, a⟫_ℝ`. -/
theorem ridgeOperator_posDef (A : H₁ →L[ℝ] H₂) (θ : ℝ) (a : H₁) :
    θ * ‖a‖ ^ 2 ≤ ⟪ridgeOperator A θ a, a⟫_ℝ := by
  rw [ridgeOperator_inner_self]
  linarith [sq_nonneg ‖A a‖]

/-- Self-adjointness of `ridgeOperator A θ`. -/
theorem ridgeOperator_selfAdjoint (A : H₁ →L[ℝ] H₂) (θ : ℝ) :
    IsSelfAdjoint (ridgeOperator A θ) := by
  change ContinuousLinearMap.adjoint (ridgeOperator A θ) = ridgeOperator A θ
  rw [ridgeOperator_def, map_add, ContinuousLinearMap.adjoint_comp,
    ContinuousLinearMap.adjoint_adjoint, map_smul, ContinuousLinearMap.adjoint_id]

private def ridgeBilin (A : H₁ →L[ℝ] H₂) (θ : ℝ) : H₁ →L[ℝ] H₁ →L[ℝ] ℝ :=
  (innerSL ℝ).comp (ridgeOperator A θ)

private theorem isCoercive_ridgeBilin (A : H₁ →L[ℝ] H₂) {θ : ℝ} (hθ : 0 < θ) :
    IsCoercive (ridgeBilin A θ) := by
  refine ⟨θ, hθ, fun a ↦ ?_⟩
  change θ * ‖a‖ * ‖a‖ ≤ ⟪ridgeOperator A θ a, a⟫_ℝ
  rw [mul_assoc, ← sq]
  exact ridgeOperator_posDef A θ a

/-- Continuous linear equivalence inverting `ridgeOperator A θ` for `0 < θ` via Lax–Milgram. -/
def ridgeOperatorEquiv (A : H₁ →L[ℝ] H₂) {θ : ℝ} (hθ : 0 < θ) : H₁ ≃L[ℝ] H₁ :=
  (isCoercive_ridgeBilin A hθ).continuousLinearEquivOfBilin

/-- `ridgeOperatorEquiv A hθ` agrees pointwise with `ridgeOperator A θ`. -/
@[simp]
theorem ridgeOperatorEquiv_apply (A : H₁ →L[ℝ] H₂) {θ : ℝ} (hθ : 0 < θ) (a : H₁) :
    ridgeOperatorEquiv A hθ a = ridgeOperator A θ a := by
  apply ext_inner_right ℝ
  intro w
  exact (isCoercive_ridgeBilin A hθ).continuousLinearEquivOfBilin_apply a w

/-- Bijectivity (invertibility) of `ridgeOperator A θ` for `0 < θ`. -/
theorem ridgeOperator_isInvertible (A : H₁ →L[ℝ] H₂) {θ : ℝ} (hθ : 0 < θ) :
    Function.Bijective (ridgeOperator A θ) := by
  have hfun : (ridgeOperator A θ : H₁ → H₁) = ridgeOperatorEquiv A hθ := by
    funext a
    exact (ridgeOperatorEquiv_apply A hθ a).symm
  rw [hfun]
  exact (ridgeOperatorEquiv A hθ).bijective

/-- Tikhonov regularized least-squares solution `(A^* A + θ I)⁻¹ A^* y`. -/
def ridgeSolution (A : H₁ →L[ℝ] H₂) {θ : ℝ} (hθ : 0 < θ) (y : H₂) : H₁ :=
  (ridgeOperatorEquiv A hθ).symm (A.adjoint y)

/-- Definitional unfolding of `ridgeSolution`. -/
theorem ridgeSolution_def (A : H₁ →L[ℝ] H₂) {θ : ℝ} (hθ : 0 < θ) (y : H₂) :
    ridgeSolution A hθ y = (ridgeOperatorEquiv A hθ).symm (A.adjoint y) := by
  rfl

/-- Normal equation `(A^* A + θ I) a_θ = A^* y` satisfied by `ridgeSolution`. -/
theorem ridgeSolution_normalEq (A : H₁ →L[ℝ] H₂) {θ : ℝ} (hθ : 0 < θ) (y : H₂) :
    (A.adjoint.comp A + θ • ContinuousLinearMap.id ℝ H₁) (ridgeSolution A hθ y) = A.adjoint y := by
  rw [← ridgeOperator_def, ← ridgeOperatorEquiv_apply A hθ, ridgeSolution_def]
  exact (ridgeOperatorEquiv A hθ).apply_symm_apply (A.adjoint y)

omit [CompleteSpace H₁] [CompleteSpace H₂] in
/-- Regularized least-squares objective `J(a) := ‖A a - y‖² + θ ‖a‖²`. -/
def ridgeObjective (A : H₁ →L[ℝ] H₂) (θ : ℝ) (y : H₂) (a : H₁) : ℝ :=
  ‖A a - y‖ ^ 2 + θ * ‖a‖ ^ 2

omit [CompleteSpace H₁] [CompleteSpace H₂] in
/-- Definitional unfolding of `ridgeObjective`. -/
theorem ridgeObjective_def (A : H₁ →L[ℝ] H₂) (θ : ℝ) (y : H₂) (a : H₁) :
    ridgeObjective A θ y a = ‖A a - y‖ ^ 2 + θ * ‖a‖ ^ 2 := by
  rfl

omit [CompleteSpace H₁] [CompleteSpace H₂] in
/-- Pointwise evaluation of `ridgeObjective`. -/
@[simp, grind =]
theorem ridgeObjective_apply (A : H₁ →L[ℝ] H₂) (θ : ℝ) (y : H₂) (a : H₁) :
    ridgeObjective A θ y a = ‖A a - y‖ ^ 2 + θ * ‖a‖ ^ 2 := by
  rfl

/-- Exact quadratic expansion of `ridgeObjective` around `ridgeSolution`. -/
theorem ridgeObjective_eq_min_add (A : H₁ →L[ℝ] H₂) {θ : ℝ} (hθ : 0 < θ) (y : H₂) (a : H₁) :
    ridgeObjective A θ y a =
      ridgeObjective A θ y (ridgeSolution A hθ y) +
        ‖A (a - ridgeSolution A hθ y)‖ ^ 2 + θ * ‖a - ridgeSolution A hθ y‖ ^ 2 := by
  set astar := ridgeSolution A hθ y
  set h := a - astar
  have ha : a = astar + h := by
    simp [h]
  have hAa : A a - y = (A astar - y) + A h := by
    rw [ha, map_add]
    abel
  have hnorm1 : ‖(A astar - y) + A h‖ ^ 2 =
      ‖A astar - y‖ ^ 2 + 2 * ⟪A astar - y, A h⟫_ℝ + ‖A h‖ ^ 2 :=
    norm_add_sq_real (A astar - y) (A h)
  have hnorm2 : ‖astar + h‖ ^ 2 = ‖astar‖ ^ 2 + 2 * ⟪astar, h⟫_ℝ + ‖h‖ ^ 2 :=
    norm_add_sq_real astar h
  have hcross : ⟪A astar - y, A h⟫_ℝ + θ * ⟪astar, h⟫_ℝ = 0 := by
    rw [← ContinuousLinearMap.adjoint_inner_left, map_sub, inner_sub_left]
    have hnormEq := ridgeSolution_normalEq A hθ y
    have h1 : A.adjoint (A astar) + θ • astar = A.adjoint y := by
      simpa [astar, ridgeOperator_apply] using hnormEq
    have h2 : A.adjoint (A astar) - A.adjoint y = -(θ • astar) := by
      rw [← h1]
      abel
    have h3 : ⟪A.adjoint (A astar), h⟫_ℝ - ⟪A.adjoint y, h⟫_ℝ = -⟪θ • astar, h⟫_ℝ := by
      rw [← inner_sub_left, h2, inner_neg_left]
    rw [h3, inner_smul_left, RCLike.conj_to_real]
    ring
  rw [ridgeObjective_apply, ridgeObjective_apply, hAa, ha, hnorm1, hnorm2]
  linarith

/-- `ridgeSolution A hθ y` is the unique global minimizer of `ridgeObjective A θ y`. -/
theorem ridgeSolution_isMinOn (A : H₁ →L[ℝ] H₂) {θ : ℝ} (hθ : 0 < θ) (y : H₂) (a : H₁) :
    ridgeObjective A θ y (ridgeSolution A hθ y) ≤ ridgeObjective A θ y a ∧
      (ridgeObjective A θ y a = ridgeObjective A θ y (ridgeSolution A hθ y) ↔
        a = ridgeSolution A hθ y) := by
  have hexp := ridgeObjective_eq_min_add A hθ y a
  have hnonneg : 0 ≤ ‖A (a - ridgeSolution A hθ y)‖ ^ 2 + θ * ‖a - ridgeSolution A hθ y‖ ^ 2 :=
    add_nonneg (sq_nonneg _) (mul_nonneg hθ.le (sq_nonneg _))
  refine ⟨by linarith, ⟨fun heq ↦ ?_, fun ha ↦ by rw [ha]⟩⟩
  have hzero : ‖A (a - ridgeSolution A hθ y)‖ ^ 2 + θ * ‖a - ridgeSolution A hθ y‖ ^ 2 = 0 := by
    linarith
  have hθnorm : θ * ‖a - ridgeSolution A hθ y‖ ^ 2 = 0 := by
    have h1 : 0 ≤ ‖A (a - ridgeSolution A hθ y)‖ ^ 2 := sq_nonneg _
    have h2 : 0 ≤ θ * ‖a - ridgeSolution A hθ y‖ ^ 2 := mul_nonneg hθ.le (sq_nonneg _)
    linarith
  have hnorm0 : ‖a - ridgeSolution A hθ y‖ = 0 := by
    have hsq : ‖a - ridgeSolution A hθ y‖ ^ 2 = 0 := (mul_eq_zero.mp hθnorm).resolve_left hθ.ne'
    exact sq_eq_zero_iff.mp hsq
  exact sub_eq_zero.mp (norm_eq_zero.mp hnorm0)

end Tikhonov

/-- Regularized `L^2(ν)` coefficient vector `a_{β,ν,θ}` for the operator regression problem. -/
def scheme4RegCoeff {X : Type*} [MeasurableSpace X] {ν : Measure X}
    (PK : Lp ℝ 2 ν →L[ℝ] Lp ℝ 2 ν) {θ : ℝ} (hθ : 0 < θ) (rhs : Lp ℝ 2 ν) : Lp ℝ 2 ν :=
  ridgeSolution PK hθ rhs

/-- Definitional unfolding of `scheme4RegCoeff`. -/
theorem scheme4RegCoeff_def {X : Type*} [MeasurableSpace X] {ν : Measure X}
    (PK : Lp ℝ 2 ν →L[ℝ] Lp ℝ 2 ν) {θ : ℝ} (hθ : 0 < θ) (rhs : Lp ℝ 2 ν) :
    scheme4RegCoeff PK hθ rhs = ridgeSolution PK hθ rhs := by
  rfl

/-- Regularized denoised estimator `\hat{f}_{β,ν,θ} := K^ν a_{β,ν,θ}` on `X`. -/
def scheme4Estimator {X : Type*} [MeasurableSpace X] (k : X → X → ℝ) (ν : Measure X)
    (PK : Lp ℝ 2 ν →L[ℝ] Lp ℝ 2 ν) {θ : ℝ} (hθ : 0 < θ) (rhs : Lp ℝ 2 ν) (x : X) : ℝ :=
  kernelIntegralOp k ν (scheme4RegCoeff PK hθ rhs) x

/-- Definitional unfolding of `scheme4Estimator`. -/
theorem scheme4Estimator_def {X : Type*} [MeasurableSpace X] (k : X → X → ℝ) (ν : Measure X)
    (PK : Lp ℝ 2 ν →L[ℝ] Lp ℝ 2 ν) {θ : ℝ} (hθ : 0 < θ) (rhs : Lp ℝ 2 ν) :
    scheme4Estimator k ν PK hθ rhs = kernelIntegralOp k ν (scheme4RegCoeff PK hθ rhs) := by
  rfl

/-- Pointwise evaluation of `scheme4Estimator`. -/
@[simp, grind =]
theorem scheme4Estimator_apply {X : Type*} [MeasurableSpace X] (k : X → X → ℝ) (ν : Measure X)
    (PK : Lp ℝ 2 ν →L[ℝ] Lp ℝ 2 ν) {θ : ℝ} (hθ : 0 < θ) (rhs : Lp ℝ 2 ν) (x : X) :
    scheme4Estimator k ν PK hθ rhs x = ∫ x', k x x' * (scheme4RegCoeff PK hθ rhs) x' ∂ν := by
  rw [scheme4Estimator, kernelIntegralOp_apply]

/-- Optimality of `scheme4RegCoeff` for the regularized `L^2(ν)` least-squares objective. -/
theorem scheme4RegCoeff_isMinOn {X : Type*} [MeasurableSpace X] {ν : Measure X}
    (PK : Lp ℝ 2 ν →L[ℝ] Lp ℝ 2 ν) {θ : ℝ} (hθ : 0 < θ) (rhs a : Lp ℝ 2 ν) :
    ridgeObjective PK θ rhs (scheme4RegCoeff PK hθ rhs) ≤ ridgeObjective PK θ rhs a ∧
      (ridgeObjective PK θ rhs a = ridgeObjective PK θ rhs (scheme4RegCoeff PK hθ rhs) ↔
        a = scheme4RegCoeff PK hθ rhs) :=
  ridgeSolution_isMinOn PK hθ rhs a

/-! ### 2. Matrix Implementation (`algo:1`, `eqn:GM`, `eqn:scheme:5`) -/

/-- Symmetrized Gaussian diffusion matrix `(G_δ)_{i, j} := k_{Gauss, δ}^{symm, β}(x_i, x_j)`
with empirical measure `β = N⁻¹ • ∑ n, δ_{x_n}` (`eqn:GM`, `main.tex:427–429`). -/
def algo1GMat {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] {N : ℕ}
    (δ : ℝ) (x : Fin N → X) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun i j ↦
    symmDiffusionKernel ((ENNReal.ofReal (N : ℝ)⁻¹) • ∑ n : Fin N, Measure.dirac (x n))
      δ (x i) (x j)

/-- Definitional unfolding of `algo1GMat`. -/
theorem algo1GMat_def {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] {N : ℕ}
    (δ : ℝ) (x : Fin N → X) :
    algo1GMat δ x =
      Matrix.of fun i j ↦
        symmDiffusionKernel ((ENNReal.ofReal (N : ℝ)⁻¹) • ∑ n : Fin N, Measure.dirac (x n))
          δ (x i) (x j) := by
  rfl

/-- Entrywise evaluation of `algo1GMat`. -/
@[simp, grind =]
theorem algo1GMat_apply {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] {N : ℕ}
    (δ : ℝ) (x : Fin N → X) (i j : Fin N) :
    algo1GMat δ x i j =
      symmDiffusionKernel ((ENNReal.ofReal (N : ℝ)⁻¹) • ∑ n : Fin N, Measure.dirac (x n))
        δ (x i) (x j) := by
  rfl

/-- Symmetry `(G_δ)ᵀ = G_δ` of `algo1GMat`. -/
theorem algo1GMat_symm {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] {N : ℕ}
    (δ : ℝ) (x : Fin N → X) :
    (algo1GMat δ x)ᵀ = algo1GMat δ x := by
  ext i j
  simp only [Matrix.transpose_apply, algo1GMat_apply]
  exact symmDiffusionKernel_symm _ δ (x j) (x i)

/-- Markov transition matrix `P_{i, j} := p(x_i, x_j)` from Algorithm 1. -/
def algo1PMat {X : Type*} {N : ℕ} (p : X → X → ℝ) (x : Fin N → X) :
    Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun i j ↦ p (x i) (x j)

/-- Definitional unfolding of `algo1PMat`. -/
theorem algo1PMat_def {X : Type*} {N : ℕ} (p : X → X → ℝ) (x : Fin N → X) :
    algo1PMat p x = Matrix.of fun i j ↦ p (x i) (x j) := by
  rfl

/-- Entrywise evaluation of `algo1PMat`. -/
@[simp, grind =]
theorem algo1PMat_apply {X : Type*} {N : ℕ} (p : X → X → ℝ) (x : Fin N → X) (i j : Fin N) :
    algo1PMat p x i j = p (x i) (x j) := by
  rfl

/-- RKHS kernel matrix `K_{i, j} := k(x_i, x'_j)` from Algorithm 1. -/
def algo1KMat {X : Type*} {N M : ℕ} (k : X → X → ℝ) (x : Fin N → X) (x' : Fin M → X) :
    Matrix (Fin N) (Fin M) ℝ :=
  Matrix.of fun i j ↦ k (x i) (x' j)

/-- Definitional unfolding of `algo1KMat`. -/
theorem algo1KMat_def {X : Type*} {N M : ℕ} (k : X → X → ℝ) (x : Fin N → X) (x' : Fin M → X) :
    algo1KMat k x x' = Matrix.of fun i j ↦ k (x i) (x' j) := by
  rfl

/-- Entrywise evaluation of `algo1KMat`. -/
@[simp, grind =]
theorem algo1KMat_apply {X : Type*} {N M : ℕ} (k : X → X → ℝ) (x : Fin N → X) (x' : Fin M → X)
    (i : Fin N) (j : Fin M) :
    algo1KMat k x x' i j = k (x i) (x' j) := by
  rfl

/-- Gram matrix `B := Pᵀ P` of the Markov matrix. -/
def algo1BMat {N : ℕ} (Pmat : Matrix (Fin N) (Fin N) ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  Pmatᵀ * Pmat

/-- Definitional unfolding of `algo1BMat`. -/
theorem algo1BMat_def {N : ℕ} (Pmat : Matrix (Fin N) (Fin N) ℝ) :
    algo1BMat Pmat = Pmatᵀ * Pmat := by
  rfl

/-- Normal-equation matrix `A := Kᵀ (Pᵀ P) K` of size `M × M`. -/
def algo1AMat {N M : ℕ} (Pmat : Matrix (Fin N) (Fin N) ℝ) (Kmat : Matrix (Fin N) (Fin M) ℝ) :
    Matrix (Fin M) (Fin M) ℝ :=
  Kmatᵀ * (Pmatᵀ * Pmat) * Kmat

/-- Definitional unfolding of `algo1AMat`. -/
theorem algo1AMat_def {N M : ℕ} (Pmat : Matrix (Fin N) (Fin N) ℝ)
    (Kmat : Matrix (Fin N) (Fin M) ℝ) :
    algo1AMat Pmat Kmat = Kmatᵀ * (Pmatᵀ * Pmat) * Kmat := by
  rfl

/-- Positive semidefiniteness of `algo1BMat Pmat = Pᵀ P`. -/
theorem algo1BMat_posSemidef {N : ℕ} (Pmat : Matrix (Fin N) (Fin N) ℝ) :
    (algo1BMat Pmat).PosSemidef := by
  rw [algo1BMat_def]
  simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
    Matrix.posSemidef_conjTranspose_mul_self Pmat

/-- Positive semidefiniteness of `algo1AMat Pmat Kmat = Kᵀ (Pᵀ P) K`. -/
theorem algo1AMat_posSemidef {N M : ℕ} (Pmat : Matrix (Fin N) (Fin N) ℝ)
    (Kmat : Matrix (Fin N) (Fin M) ℝ) :
    (algo1AMat Pmat Kmat).PosSemidef := by
  rw [algo1AMat_def]
  have hB : (Pmatᵀ * Pmat).PosSemidef := algo1BMat_posSemidef Pmat
  simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
    hB.conjTranspose_mul_mul_same Kmat

/-- Strict positive definiteness of `A + θ I` for `0 < θ`. -/
theorem algo1AMat_add_smul_one_posDef {N M : ℕ} (Pmat : Matrix (Fin N) (Fin N) ℝ)
    (Kmat : Matrix (Fin N) (Fin M) ℝ) {θ : ℝ} (hθ : 0 < θ) :
    (algo1AMat Pmat Kmat + θ • (1 : Matrix (Fin M) (Fin M) ℝ)).PosDef :=
  Matrix.PosDef.posSemidef_add (algo1AMat_posSemidef Pmat Kmat) (Matrix.PosDef.one.smul hθ)

/-- Invertibility (`IsUnit`) of `A + θ I` for `0 < θ`. -/
theorem algo1AMat_add_smul_one_isUnit {N M : ℕ} (Pmat : Matrix (Fin N) (Fin N) ℝ)
    (Kmat : Matrix (Fin N) (Fin M) ℝ) {θ : ℝ} (hθ : 0 < θ) :
    IsUnit (algo1AMat Pmat Kmat + θ • (1 : Matrix (Fin M) (Fin M) ℝ)) :=
  (algo1AMat_add_smul_one_posDef Pmat Kmat hθ).isUnit

/-- Regularized least-squares coefficient vector `(A + θ I)⁻¹ Kᵀ Pᵀ zhat`. -/
def algo1Coeffs {N M : ℕ} (Pmat : Matrix (Fin N) (Fin N) ℝ)
    (Kmat : Matrix (Fin N) (Fin M) ℝ) (θ : ℝ) (zhat : Fin N → ℝ) : Fin M → ℝ :=
  (algo1AMat Pmat Kmat + θ • (1 : Matrix (Fin M) (Fin M) ℝ))⁻¹ *ᵥ (Kmatᵀ *ᵥ (Pmatᵀ *ᵥ zhat))

/-- Definitional unfolding of `algo1Coeffs`. -/
theorem algo1Coeffs_def {N M : ℕ} (Pmat : Matrix (Fin N) (Fin N) ℝ)
    (Kmat : Matrix (Fin N) (Fin M) ℝ) (θ : ℝ) (zhat : Fin N → ℝ) :
    algo1Coeffs Pmat Kmat θ zhat =
      (algo1AMat Pmat Kmat + θ • (1 : Matrix (Fin M) (Fin M) ℝ))⁻¹ *ᵥ
        (Kmatᵀ *ᵥ (Pmatᵀ *ᵥ zhat)) := by
  rfl

/-- Normal equation `(A + θ I) a = Kᵀ Pᵀ zhat` for `algo1Coeffs` when `0 < θ`. -/
theorem algo1Coeffs_normalEq {N M : ℕ} (Pmat : Matrix (Fin N) (Fin N) ℝ)
    (Kmat : Matrix (Fin N) (Fin M) ℝ) {θ : ℝ} (hθ : 0 < θ) (zhat : Fin N → ℝ) :
    (algo1AMat Pmat Kmat + θ • (1 : Matrix (Fin M) (Fin M) ℝ)) *ᵥ
      algo1Coeffs Pmat Kmat θ zhat = Kmatᵀ *ᵥ (Pmatᵀ *ᵥ zhat) := by
  rw [algo1Coeffs_def, Matrix.mulVec_mulVec,
    Matrix.mul_nonsing_inv _ (Matrix.isUnit_iff_isUnit_det _ |>.mp
      (algo1AMat_add_smul_one_isUnit Pmat Kmat hθ)), Matrix.one_mulVec]

/-- Out-of-sample RKHS reconstruction `∑ m, a m * k(x, x'_m)` from Algorithm 1. -/
def algo1Reconstruct {X : Type*} {M : ℕ} (k : X → X → ℝ) (x' : Fin M → X)
    (a : Fin M → ℝ) (x : X) : ℝ :=
  ∑ m : Fin M, a m * k x (x' m)

/-- Definitional unfolding of `algo1Reconstruct`. -/
theorem algo1Reconstruct_def {X : Type*} {M : ℕ} (k : X → X → ℝ) (x' : Fin M → X)
    (a : Fin M → ℝ) :
    algo1Reconstruct k x' a = fun x ↦ ∑ m : Fin M, a m * k x (x' m) := by
  rfl

/-- Pointwise evaluation of `algo1Reconstruct`. -/
@[simp, grind =]
theorem algo1Reconstruct_apply {X : Type*} {M : ℕ} (k : X → X → ℝ) (x' : Fin M → X)
    (a : Fin M → ℝ) (x : X) :
    algo1Reconstruct k x' a x = ∑ m : Fin M, a m * k x (x' m) := by
  rfl

/-- Matrix-vector evaluation `(K a)_i = algo1Reconstruct k x' a (x_i)`. -/
theorem algo1Reconstruct_eq_inner {X : Type*} {N M : ℕ} (k : X → X → ℝ)
    (x : Fin N → X) (x' : Fin M → X) (a : Fin M → ℝ) (i : Fin N) :
    (algo1KMat k x x' *ᵥ a) i = algo1Reconstruct k x' a (x i) := by
  simp only [Matrix.mulVec, dotProduct, algo1KMat_apply, algo1Reconstruct_apply]
  refine Finset.sum_congr rfl fun m _ ↦ mul_comm _ _

/-- Counterexample showing that omitting the transpose on `K` (writing `K B K` instead of
`Kᵀ B K` and `K B z` instead of `Kᵀ B z`, even when `N = M`) fails for non-symmetric kernels. -/
theorem scheme5_missing_transpose_counterexample :
    ∃ (Pmat Kmat : Matrix (Fin 2) (Fin 2) ℝ) (z : Fin 2 → ℝ),
      Kmat * algo1BMat Pmat * Kmat ≠ algo1AMat Pmat Kmat ∧
        Kmat *ᵥ (algo1BMat Pmat *ᵥ z) ≠ Kmatᵀ *ᵥ (algo1BMat Pmat *ᵥ z) := by
  let Pmat : Matrix (Fin 2) (Fin 2) ℝ := 1
  let Kmat : Matrix (Fin 2) (Fin 2) ℝ := !![1, 1; 0, 1]
  let z : Fin 2 → ℝ := ![1, 0]
  refine ⟨Pmat, Kmat, z, ?_, ?_⟩
  · intro h
    have h01 := congrFun (congrFun h 0) 1
    simp [Pmat, Kmat, algo1BMat, algo1AMat, Matrix.mul_apply, Fin.sum_univ_two] at h01
  · intro h
    have h1 := congrFun h 1
    simp [Pmat, Kmat, z, algo1BMat, Matrix.mulVec, dotProduct] at h1

/-- Counterexample showing that the Algorithm 1 right-hand side `Pᵀ (P G z)` with a non-identity
pre-smoothing matrix `G` differs from `(Pᵀ P) z` without `G`. -/
theorem algo1_vs_scheme5_presmoothing_counterexample :
    ∃ (Pmat Gmat : Matrix (Fin 2) (Fin 2) ℝ) (z : Fin 2 → ℝ),
      (∀ i, ∑ j, Gmat i j = 1) ∧ (∀ i j, 0 < Gmat i j) ∧
        (Pmatᵀ * Pmat) *ᵥ z ≠ Pmatᵀ *ᵥ (Pmat *ᵥ (Gmat *ᵥ z)) := by
  let Pmat : Matrix (Fin 2) (Fin 2) ℝ := 1
  let Gmat : Matrix (Fin 2) (Fin 2) ℝ := !![1 / 2, 1 / 2; 1 / 2, 1 / 2]
  let z : Fin 2 → ℝ := ![1, 0]
  refine ⟨Pmat, Gmat, z, ?_, ?_, ?_⟩
  · intro i
    fin_cases i <;> simp [Gmat] <;> norm_num
  · intro i j
    fin_cases i <;> fin_cases j <;> simp [Gmat]
  · intro h
    have h0 := congrFun h 0
    simp [Pmat, Gmat, z, Matrix.mulVec, dotProduct] at h0

/-! ### 3. Empirical Operators, Noise Residual, and Decomposition -/

/-- Empirical Markov averaging operator `(P_emp v)_j := N⁻¹ ∑ n, p(x_j, x_n) v_n`. -/
def empiricalMarkovOp {X : Type*} {N : ℕ} (p : X → X → ℝ) (x : Fin N → X)
    (v : Fin N → ℝ) (j : Fin N) : ℝ :=
  (N : ℝ)⁻¹ * ∑ n : Fin N, p (x j) (x n) * v n

/-- Definitional unfolding of `empiricalMarkovOp`. -/
theorem empiricalMarkovOp_def {X : Type*} {N : ℕ} (p : X → X → ℝ) (x : Fin N → X)
    (v : Fin N → ℝ) :
    empiricalMarkovOp p x v = fun j ↦ (N : ℝ)⁻¹ * ∑ n : Fin N, p (x j) (x n) * v n := by
  rfl

/-- Pointwise evaluation of `empiricalMarkovOp`. -/
@[simp, grind =]
theorem empiricalMarkovOp_apply {X : Type*} {N : ℕ} (p : X → X → ℝ) (x : Fin N → X)
    (v : Fin N → ℝ) (j : Fin N) :
    empiricalMarkovOp p x v j = (N : ℝ)⁻¹ * ∑ n : Fin N, p (x j) (x n) * v n := by
  rfl

/-- Matrix-vector representation of `empiricalMarkovOp`. -/
theorem empiricalMarkovOp_eq_smul_mulVec {X : Type*} {N : ℕ} (p : X → X → ℝ) (x : Fin N → X)
    (v : Fin N → ℝ) :
    empiricalMarkovOp p x v = (N : ℝ)⁻¹ • (algo1PMat p x *ᵥ v) := by
  ext j
  simp [empiricalMarkovOp_apply, Matrix.mulVec, dotProduct]

/-- Empirical RKHS smoothing operator `(K_emp a)(x) := M⁻¹ ∑ m, k(x, x'_m) a_m`. -/
def empiricalRKHSOp {X : Type*} {M : ℕ} (k : X → X → ℝ) (x' : Fin M → X)
    (a : Fin M → ℝ) (x : X) : ℝ :=
  (M : ℝ)⁻¹ * ∑ m : Fin M, k x (x' m) * a m

/-- Definitional unfolding of `empiricalRKHSOp`. -/
theorem empiricalRKHSOp_def {X : Type*} {M : ℕ} (k : X → X → ℝ) (x' : Fin M → X)
    (a : Fin M → ℝ) :
    empiricalRKHSOp k x' a = fun x ↦ (M : ℝ)⁻¹ * ∑ m : Fin M, k x (x' m) * a m := by
  rfl

/-- Pointwise evaluation of `empiricalRKHSOp`. -/
@[simp, grind =]
theorem empiricalRKHSOp_apply {X : Type*} {M : ℕ} (k : X → X → ℝ) (x' : Fin M → X)
    (a : Fin M → ℝ) (x : X) :
    empiricalRKHSOp k x' a x = (M : ℝ)⁻¹ * ∑ m : Fin M, k x (x' m) * a m := by
  rfl

/-- Identification of `empiricalRKHSOp` with `kernelIntegralOp` against the uniform empirical
subsampling measure `M⁻¹ ∑ δ_{x'_m}`. -/
theorem empiricalRKHSOp_eq_kernelIntegralOp {X : Type*} [MeasurableSpace X]
    [MeasurableSingletonClass X] {M : ℕ} (k : X → X → ℝ) (x' : Fin M → X)
    (a : X → ℝ) (x : X) :
    kernelIntegralOp k ((ENNReal.ofReal (M : ℝ)⁻¹) • ∑ m : Fin M, Measure.dirac (x' m)) a x =
      empiricalRKHSOp k x' (fun m ↦ a (x' m)) x := by
  simp only [kernelIntegralOp_apply, empiricalRKHSOp_apply]
  rw [integral_smul_measure,
    integral_finsetSum_measure (fun _ _ ↦ integrable_dirac eNorm_lt_top)]
  simp only [integral_dirac, smul_eq_mul,
    ENNReal.toReal_ofReal (inv_nonneg.mpr (Nat.cast_nonneg M))]

/-- Empirical noise residual vector `(η_β)_j := N⁻¹ ∑ n, p(x_j, x_n) y_n`. -/
def noiseResidual {X : Type*} {N : ℕ} (p : X → X → ℝ) (x : Fin N → X)
    (y : Fin N → ℝ) (j : Fin N) : ℝ :=
  (N : ℝ)⁻¹ * ∑ n : Fin N, p (x j) (x n) * y n

/-- Definitional unfolding of `noiseResidual`. -/
theorem noiseResidual_def {X : Type*} {N : ℕ} (p : X → X → ℝ) (x : Fin N → X)
    (y : Fin N → ℝ) :
    noiseResidual p x y = fun j ↦ (N : ℝ)⁻¹ * ∑ n : Fin N, p (x j) (x n) * y n := by
  rfl

/-- Pointwise evaluation of `noiseResidual`. -/
@[simp, grind =]
theorem noiseResidual_apply {X : Type*} {N : ℕ} (p : X → X → ℝ) (x : Fin N → X)
    (y : Fin N → ℝ) (j : Fin N) :
    noiseResidual p x y j = (N : ℝ)⁻¹ * ∑ n : Fin N, p (x j) (x n) * y n := by
  rfl

/-- Exact empirical decomposition `\tilde{P}^β f = P^{β_X} fbar + η_β` without any spurious
difference term. -/
theorem empirical_markovExtendedOp_eq_add_noiseResidual {X : Type*} [MeasurableSpace X]
    [MeasurableSingletonClass X] (p : X → X → ℝ) (fbar : X → ℝ) {N : ℕ}
    (x : Fin N → X) (y : Fin N → ℝ) (j : Fin N) :
    markovExtendedOp p ((ENNReal.ofReal (N : ℝ)⁻¹) • ∑ n : Fin N, Measure.dirac (x n, y n))
      (noisyImage fbar) (x j) =
      empiricalMarkovOp p x (fun n ↦ fbar (x n)) j + noiseResidual p x y j := by
  rw [markovExtendedOp_empirical, empiricalMarkovOp_apply, noiseResidual_apply, ← mul_add,
    ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  ring

/-- Linearity of `algo1Coeffs` in the observation vector. -/
theorem algo1Coeffs_add {N M : ℕ} (Pmat : Matrix (Fin N) (Fin N) ℝ)
    (Kmat : Matrix (Fin N) (Fin M) ℝ) (θ : ℝ) (u v : Fin N → ℝ) :
    algo1Coeffs Pmat Kmat θ (u + v) =
      algo1Coeffs Pmat Kmat θ u + algo1Coeffs Pmat Kmat θ v := by
  simp only [algo1Coeffs_def, Matrix.mulVec_add]

/-- Linearity of `algo1Reconstruct` in the coefficient vector. -/
theorem algo1Reconstruct_add {X : Type*} {M : ℕ} (k : X → X → ℝ) (x' : Fin M → X)
    (a b : Fin M → ℝ) (x : X) :
    algo1Reconstruct k x' (a + b) x =
      algo1Reconstruct k x' a x + algo1Reconstruct k x' b x := by
  simp only [algo1Reconstruct_apply, Pi.add_apply, add_mul, Finset.sum_add_distrib]

/-- Linear signal–noise decomposition of the regularized estimator coefficients. -/
theorem algo1Coeffs_signal_noise_decomp {N M : ℕ} (Pmat : Matrix (Fin N) (Fin N) ℝ)
    (Kmat : Matrix (Fin N) (Fin M) ℝ) (θ : ℝ) (fvec η : Fin N → ℝ) :
    algo1Coeffs Pmat Kmat θ (Pmat *ᵥ fvec + η) =
      (algo1AMat Pmat Kmat + θ • (1 : Matrix (Fin M) (Fin M) ℝ))⁻¹ *ᵥ
          (Kmatᵀ *ᵥ (algo1BMat Pmat *ᵥ fvec)) +
        algo1Coeffs Pmat Kmat θ η := by
  rw [algo1Coeffs_add, algo1Coeffs_def, algo1BMat_def, ← Matrix.mulVec_mulVec]

/-- Signal–noise decomposition of the reconstructed estimator when `fvec = K abar`. -/
theorem algo1Reconstruct_rkhs_signal_noise_decomp {X : Type*} {N M : ℕ} (k : X → X → ℝ)
    (x' : Fin M → X) (Pmat : Matrix (Fin N) (Fin N) ℝ) (Kmat : Matrix (Fin N) (Fin M) ℝ)
    (θ : ℝ) (abar : Fin M → ℝ) (η : Fin N → ℝ) (x : X) :
    algo1Reconstruct k x' (algo1Coeffs Pmat Kmat θ (Pmat *ᵥ (Kmat *ᵥ abar) + η)) x =
      algo1Reconstruct k x'
          ((algo1AMat Pmat Kmat + θ • (1 : Matrix (Fin M) (Fin M) ℝ))⁻¹ *ᵥ
            (algo1AMat Pmat Kmat *ᵥ abar)) x +
        algo1Reconstruct k x' (algo1Coeffs Pmat Kmat θ η) x := by
  rw [algo1Coeffs_signal_noise_decomp, algo1Reconstruct_add]
  congr 2
  simp only [algo1AMat_def, algo1BMat_def, Matrix.mulVec_mulVec, Matrix.mul_assoc]

/-- Literal kernel `∫ x, p(z, x') p(x, x') dβ_X(x)` as printed in the source paper. -/
def bKernelLiteral {X : Type*} [MeasurableSpace X] (p : X → X → ℝ) (βX : Measure X)
    (z x' : X) : ℝ :=
  ∫ x, p z x' * p x x' ∂βX

/-- Definitional unfolding of `bKernelLiteral`. -/
theorem bKernelLiteral_def {X : Type*} [MeasurableSpace X] (p : X → X → ℝ) (βX : Measure X)
    (z x' : X) :
    bKernelLiteral p βX z x' = ∫ x, p z x' * p x x' ∂βX := by
  rfl

/-- Pointwise evaluation of `bKernelLiteral`. -/
@[simp, grind =]
theorem bKernelLiteral_apply {X : Type*} [MeasurableSpace X] (p : X → X → ℝ) (βX : Measure X)
    (z x' : X) :
    bKernelLiteral p βX z x' = ∫ x, p z x' * p x x' ∂βX := by
  rfl

/-- Repaired adjoint Gram kernel `∫ x, p(x, z) p(x, x') dβ_X(x)` of `(P^{β_X})^* P^{β_X}`. -/
def bKernelRepaired {X : Type*} [MeasurableSpace X] (p : X → X → ℝ) (βX : Measure X)
    (z x' : X) : ℝ :=
  ∫ x, p x z * p x x' ∂βX

/-- Definitional unfolding of `bKernelRepaired`. -/
theorem bKernelRepaired_def {X : Type*} [MeasurableSpace X] (p : X → X → ℝ) (βX : Measure X)
    (z x' : X) :
    bKernelRepaired p βX z x' = ∫ x, p x z * p x x' ∂βX := by
  rfl

/-- Pointwise evaluation of `bKernelRepaired`. -/
@[simp, grind =]
theorem bKernelRepaired_apply {X : Type*} [MeasurableSpace X] (p : X → X → ℝ) (βX : Measure X)
    (z x' : X) :
    bKernelRepaired p βX z x' = ∫ x, p x z * p x x' ∂βX := by
  rfl

/-- Adjoint empirical kernel identity `((P^{β_X})ᵀ η_β)_i = N⁻¹ ∑ n, b_repaired(x_i, x_n) y_n`. -/
theorem adjoint_noiseResidual_eq_bKernelRepaired {X : Type*} [MeasurableSpace X]
    [MeasurableSingletonClass X] (p : X → X → ℝ) {N : ℕ} (x : Fin N → X) (y : Fin N → ℝ)
    (i : Fin N) :
    let βX : Measure X := (ENNReal.ofReal (N : ℝ)⁻¹) • ∑ j : Fin N, Measure.dirac (x j)
    (N : ℝ)⁻¹ * ∑ j : Fin N, algo1PMat p x j i * noiseResidual p x y j =
      (N : ℝ)⁻¹ * ∑ n : Fin N, bKernelRepaired p βX (x i) (x n) * y n := by
  intro βX
  have hb : ∀ n : Fin N,
      bKernelRepaired p βX (x i) (x n) = (N : ℝ)⁻¹ * ∑ j : Fin N, p (x j) (x i) * p (x j) (x n) :=
    fun n ↦ by
      simp only [bKernelRepaired_apply, βX]
      rw [integral_smul_measure,
        integral_finsetSum_measure (fun _ _ ↦ integrable_dirac eNorm_lt_top)]
      simp only [integral_dirac, smul_eq_mul,
        ENNReal.toReal_ofReal (inv_nonneg.mpr (Nat.cast_nonneg N))]
  simp only [algo1PMat_apply, noiseResidual_apply, hb]
  calc
    (N : ℝ)⁻¹ * ∑ j : Fin N, p (x j) (x i) * ((N : ℝ)⁻¹ * ∑ n : Fin N, p (x j) (x n) * y n)
      = (N : ℝ)⁻¹ * ∑ j : Fin N, ∑ n : Fin N,
          (N : ℝ)⁻¹ * (p (x j) (x i) * p (x j) (x n) * y n) := by
          congr 1
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun n _ ↦ by ring
    _ = (N : ℝ)⁻¹ * ∑ n : Fin N, ∑ j : Fin N,
          (N : ℝ)⁻¹ * (p (x j) (x i) * p (x j) (x n) * y n) := by
          rw [Finset.sum_comm]
    _ = (N : ℝ)⁻¹ * ∑ n : Fin N,
          ((N : ℝ)⁻¹ * ∑ j : Fin N, p (x j) (x i) * p (x j) (x n)) * y n := by
          congr 1
          refine Finset.sum_congr rfl fun n _ ↦ ?_
          rw [Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun j _ ↦ by ring

/-- Explicit 2-point counterexample with a strictly positive, Markov-normalized kernel showing
that `bKernelLiteral` differs from `bKernelRepaired` for non-symmetric Markov kernels. -/
theorem bKernelLiteral_ne_repaired :
    ∃ (p : Fin 2 → Fin 2 → ℝ) (βX : Measure (Fin 2)) (z x' : Fin 2),
      IsProbabilityMeasure βX ∧ (∀ a b, 0 < p a b) ∧ (∀ a, ∫ b, p a b ∂βX = 1) ∧
        bKernelLiteral p βX z x' ≠ bKernelRepaired p βX z x' := by
  let p : Fin 2 → Fin 2 → ℝ := fun a b ↦
    match a, b with
    | 0, 0 => 1 / 2
    | 0, 1 => 3 / 2
    | 1, 0 => 1
    | 1, 1 => 1
  let βX : Measure (Fin 2) := (ENNReal.ofReal (2 : ℝ)⁻¹) • ∑ i : Fin 2, Measure.dirac i
  have hprob : IsProbabilityMeasure βX := by
    have h := isProbabilityMeasure_empiricalMeasure (N := 2) (by norm_num) (id : Fin 2 → Fin 2)
    simpa [βX] using h
  have hint : ∀ g : Fin 2 → ℝ, ∫ a, g a ∂βX = (1 / 2 : ℝ) * (g 0 + g 1) := fun g ↦ by
    simp only [βX]
    rw [integral_smul_measure,
      integral_finsetSum_measure (fun _ _ ↦ integrable_dirac eNorm_lt_top)]
    simp only [integral_dirac, Fin.sum_univ_two, smul_eq_mul]
    norm_num
  refine ⟨p, βX, 0, 1, hprob, ?_, ?_, ?_⟩
  · intro a b
    fin_cases a <;> fin_cases b <;> simp [p]
  · intro a
    fin_cases a <;> rw [hint] <;> simp [p] <;> norm_num
  · rw [bKernelLiteral_apply, bKernelRepaired_apply, hint, hint]
    simp [p]
    norm_num

/-! ### 4. Patch Partition and Aggregation (`eqn:dpd9k`, `eqn:aed54g`, `algo:3`) -/

/-- Boundary-vanishing patch weight function `φ(x; U, h)` supported on `closure U`. -/
def patchWeight (U : Set (EuclideanSpace ℝ (Fin 2))) (h δ₁ : ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  Set.indicator (closure U)
    (fun y ↦ 1 - Real.exp (-(Metric.infDist y (frontier U) ^ 2) / (h ^ 2 * δ₁))) x

/-- Definitional unfolding of `patchWeight`. -/
theorem patchWeight_def (U : Set (EuclideanSpace ℝ (Fin 2))) (h δ₁ : ℝ) :
    patchWeight U h δ₁ =
      Set.indicator (closure U)
        (fun y ↦ 1 - Real.exp (-(Metric.infDist y (frontier U) ^ 2) / (h ^ 2 * δ₁))) := by
  rfl

/-- Evaluation of `patchWeight` on `closure U`. -/
theorem patchWeight_of_mem_closure {U : Set (EuclideanSpace ℝ (Fin 2))}
    {h δ₁ : ℝ} {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ closure U) :
    patchWeight U h δ₁ x =
      1 - Real.exp (-(Metric.infDist x (frontier U) ^ 2) / (h ^ 2 * δ₁)) :=
  Set.indicator_of_mem hx _

/-- `patchWeight` vanishes outside `closure U`. -/
theorem patchWeight_eq_zero_of_notMem_closure {U : Set (EuclideanSpace ℝ (Fin 2))}
    {h δ₁ : ℝ} {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∉ closure U) :
    patchWeight U h δ₁ x = 0 :=
  Set.indicator_of_notMem hx _

/-- Nonnegativity of `patchWeight` for `0 ≤ δ₁`. -/
theorem patchWeight_nonneg (U : Set (EuclideanSpace ℝ (Fin 2))) (h : ℝ) {δ₁ : ℝ}
    (hδ₁ : 0 ≤ δ₁) (x : EuclideanSpace ℝ (Fin 2)) :
    0 ≤ patchWeight U h δ₁ x := by
  by_cases hx : x ∈ closure U
  · rw [patchWeight_of_mem_closure hx]
    have harg : -(Metric.infDist x (frontier U) ^ 2) / (h ^ 2 * δ₁) ≤ 0 := by
      rw [neg_div]
      exact neg_nonpos.mpr (div_nonneg (sq_nonneg _) (mul_nonneg (sq_nonneg _) hδ₁))
    linarith [Real.exp_le_one_iff.mpr harg]
  · rw [patchWeight_eq_zero_of_notMem_closure hx]

/-- Upper bound `patchWeight U h δ₁ x ≤ 1`. -/
theorem patchWeight_le_one (U : Set (EuclideanSpace ℝ (Fin 2))) (h δ₁ : ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    patchWeight U h δ₁ x ≤ 1 := by
  by_cases hx : x ∈ closure U
  · rw [patchWeight_of_mem_closure hx]
    linarith [Real.exp_pos (-(Metric.infDist x (frontier U) ^ 2) / (h ^ 2 * δ₁))]
  · rw [patchWeight_eq_zero_of_notMem_closure hx]
    exact zero_le_one

/-- `patchWeight` vanishes on `frontier U`, ensuring continuous gluing across patch boundaries. -/
theorem patchWeight_eq_zero_on_frontier {U : Set (EuclideanSpace ℝ (Fin 2))}
    {h δ₁ : ℝ} {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ frontier U) :
    patchWeight U h δ₁ x = 0 := by
  rw [patchWeight_of_mem_closure hx.1, Metric.infDist_zero_of_mem hx]
  simp

private theorem frontier_nonempty_of_isBounded_of_mem_interior
    {U : Set (EuclideanSpace ℝ (Fin 2))} (hU : Bornology.IsBounded U)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ interior U) :
    (frontier U).Nonempty := by
  by_contra hemp
  rw [Set.not_nonempty_iff_eq_empty] at hemp
  have hclopen : IsClopen U := by
    rw [isClopen_iff_frontier_eq_empty]
    exact hemp
  have hU_eq : U = ∅ ∨ U = univ := isClopen_iff.mp hclopen
  rcases hU_eq with rfl | rfl
  · exact notMem_empty x (interior_subset hx)
  · obtain ⟨C, hC⟩ := hU.subset_closedBall (0 : EuclideanSpace ℝ (Fin 2))
    let y : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![max C 0 + 1, 0]
    have hy : y ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) C := hC (mem_univ y)
    rw [Metric.mem_closedBall, dist_zero_right] at hy
    have hnorm : ‖y‖ = max C 0 + 1 := by
      have hpos : 0 ≤ max C 0 + 1 := by linarith [le_max_right C (0 : ℝ)]
      rw [← Real.sqrt_sq hpos, EuclideanSpace.norm_eq, Fin.sum_univ_two]
      simp [y, Real.norm_eq_abs, sq_abs]
    linarith [le_max_left C (0 : ℝ)]

/-- Strict positivity of `patchWeight` on the interior of any bounded patch when `0 < h, δ₁`. -/
theorem patchWeight_pos_of_mem_interior {U : Set (EuclideanSpace ℝ (Fin 2))}
    (hU : Bornology.IsBounded U) {h δ₁ : ℝ} (hh : 0 < h) (hδ₁ : 0 < δ₁)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ interior U) :
    0 < patchWeight U h δ₁ x := by
  have hne : (frontier U).Nonempty := frontier_nonempty_of_isBounded_of_mem_interior hU hx
  have hnotfr : x ∉ closure (frontier U) := by
    rw [isClosed_frontier.closure_eq]
    exact fun hfr ↦ hfr.2 hx
  have hdist_ne : Metric.infDist x (frontier U) ≠ 0 := by
    intro h0
    exact hnotfr ((Metric.mem_closure_iff_infDist_zero hne).mpr h0)
  have hdist_pos : 0 < Metric.infDist x (frontier U) :=
    lt_of_le_of_ne Metric.infDist_nonneg hdist_ne.symm
  have hcl : x ∈ closure U := subset_closure (interior_subset hx)
  rw [patchWeight_of_mem_closure hcl]
  have harg : -(Metric.infDist x (frontier U) ^ 2) / (h ^ 2 * δ₁) < 0 := by
    rw [neg_div]
    exact neg_lt_zero.mpr (div_pos (pow_pos hdist_pos 2) (mul_pos (pow_pos hh 2) hδ₁))
  linarith [Real.exp_lt_one_iff.mpr harg]

/-- Total patch weight sum `\mathfrak{s}(x) := ∑ i, φ(x; U_i, h_i)`. -/
def patchWeightSum {m : ℕ} (U : Fin m → Set (EuclideanSpace ℝ (Fin 2))) (h : Fin m → ℝ)
    (δ₁ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  ∑ i : Fin m, patchWeight (U i) (h i) δ₁ x

/-- Definitional unfolding of `patchWeightSum`. -/
theorem patchWeightSum_def {m : ℕ} (U : Fin m → Set (EuclideanSpace ℝ (Fin 2))) (h : Fin m → ℝ)
    (δ₁ : ℝ) :
    patchWeightSum U h δ₁ = fun x ↦ ∑ i : Fin m, patchWeight (U i) (h i) δ₁ x := by
  rfl

/-- Pointwise evaluation of `patchWeightSum`. -/
@[simp, grind =]
theorem patchWeightSum_apply {m : ℕ} (U : Fin m → Set (EuclideanSpace ℝ (Fin 2)))
    (h : Fin m → ℝ) (δ₁ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    patchWeightSum U h δ₁ x = ∑ i : Fin m, patchWeight (U i) (h i) δ₁ x := by
  rfl

/-- Aggregated patch estimate `\hat{f}(x) := \mathfrak{s}(x)⁻¹ ∑ i, \hat{f}_i(x) φ(x; U_i, h_i)`. -/
def patchAggregate {m : ℕ} (U : Fin m → Set (EuclideanSpace ℝ (Fin 2))) (h : Fin m → ℝ)
    (δ₁ : ℝ) (fhat : Fin m → EuclideanSpace ℝ (Fin 2) → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (patchWeightSum U h δ₁ x)⁻¹ * ∑ i : Fin m, fhat i x * patchWeight (U i) (h i) δ₁ x

/-- Definitional unfolding of `patchAggregate`. -/
theorem patchAggregate_def {m : ℕ} (U : Fin m → Set (EuclideanSpace ℝ (Fin 2))) (h : Fin m → ℝ)
    (δ₁ : ℝ) (fhat : Fin m → EuclideanSpace ℝ (Fin 2) → ℝ) :
    patchAggregate U h δ₁ fhat =
      fun x ↦ (patchWeightSum U h δ₁ x)⁻¹ *
        ∑ i : Fin m, fhat i x * patchWeight (U i) (h i) δ₁ x := by
  rfl

/-- Pointwise evaluation of `patchAggregate`. -/
@[simp, grind =]
theorem patchAggregate_apply {m : ℕ} (U : Fin m → Set (EuclideanSpace ℝ (Fin 2)))
    (h : Fin m → ℝ) (δ₁ : ℝ) (fhat : Fin m → EuclideanSpace ℝ (Fin 2) → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    patchAggregate U h δ₁ fhat x =
      (patchWeightSum U h δ₁ x)⁻¹ * ∑ i : Fin m, fhat i x * patchWeight (U i) (h i) δ₁ x := by
  rfl

/-- Strict positivity of `patchWeightSum` whenever `x` belongs to the interior of a bounded patch
with positive scale `h i`. -/
theorem patchWeightSum_pos_of_mem_interior {m : ℕ}
    (U : Fin m → Set (EuclideanSpace ℝ (Fin 2))) (h : Fin m → ℝ) {δ₁ : ℝ} (hδ₁ : 0 < δ₁)
    {x : EuclideanSpace ℝ (Fin 2)} {i : Fin m}
    (hUi : Bornology.IsBounded (U i)) (hhi : 0 < h i) (hx : x ∈ interior (U i)) :
    0 < patchWeightSum U h δ₁ x := by
  rw [patchWeightSum_apply]
  exact Finset.sum_pos' (fun j _ ↦ patchWeight_nonneg (U j) (h j) hδ₁.le x)
    ⟨i, Finset.mem_univ i, patchWeight_pos_of_mem_interior hUi hhi hδ₁ hx⟩

/-- Convex-combination bounds for `patchAggregate`: if every patch estimate lies in `[a, b]` at `x`
and `patchWeightSum` is positive, then `patchAggregate` also lies in `[a, b]`. -/
theorem patchAggregate_convex_bounds {m : ℕ}
    (U : Fin m → Set (EuclideanSpace ℝ (Fin 2))) (h : Fin m → ℝ) {δ₁ : ℝ} (hδ₁ : 0 ≤ δ₁)
    (fhat : Fin m → EuclideanSpace ℝ (Fin 2) → ℝ) {x : EuclideanSpace ℝ (Fin 2)}
    (hs : 0 < patchWeightSum U h δ₁ x) {a b : ℝ}
    (hf : ∀ i : Fin m, a ≤ fhat i x ∧ fhat i x ≤ b) :
    a ≤ patchAggregate U h δ₁ fhat x ∧ patchAggregate U h δ₁ fhat x ≤ b := by
  have hlo : a * patchWeightSum U h δ₁ x ≤
      ∑ i : Fin m, fhat i x * patchWeight (U i) (h i) δ₁ x := by
    rw [patchWeightSum_apply, Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ ↦
      mul_le_mul_of_nonneg_right (hf i).1 (patchWeight_nonneg (U i) (h i) hδ₁ x)
  have hhi : ∑ i : Fin m, fhat i x * patchWeight (U i) (h i) δ₁ x ≤
      b * patchWeightSum U h δ₁ x := by
    rw [patchWeightSum_apply, Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ ↦
      mul_le_mul_of_nonneg_right (hf i).2 (patchWeight_nonneg (U i) (h i) hδ₁ x)
  rw [patchAggregate_apply]
  constructor
  · have h1 := mul_le_mul_of_nonneg_left hlo (inv_nonneg.mpr hs.le)
    rwa [← mul_assoc, mul_comm (patchWeightSum U h δ₁ x)⁻¹ a, mul_assoc,
      inv_mul_cancel₀ hs.ne', mul_one] at h1
  · have h2 := mul_le_mul_of_nonneg_left hhi (inv_nonneg.mpr hs.le)
    rwa [← mul_assoc, mul_comm (patchWeightSum U h δ₁ x)⁻¹ b, mul_assoc,
      inv_mul_cancel₀ hs.ne', mul_one] at h2

/-! ### 5. Repaired Approximation 3 (`eqn:def:err:5`) and Chebyshev Bound (`eqn:def:err:6`) -/

private theorem tendsto_finset_sum_real {ι : Type*} (s : Finset ι) {f : ι → ℕ → ℝ} {l : ι → ℝ}
    (hf : ∀ i ∈ s, Filter.Tendsto (f i) Filter.atTop (𝓝 (l i))) :
    Filter.Tendsto (fun n ↦ ∑ i ∈ s, f i n) Filter.atTop (𝓝 (∑ i ∈ s, l i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a t)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private theorem tendsto_matrix_inv_of_det_ne_zero {M : ℕ}
    {B : ℕ → Matrix (Fin M) (Fin M) ℝ} {B₀ : Matrix (Fin M) (Fin M) ℝ}
    (hB : Filter.Tendsto B Filter.atTop (𝓝 B₀)) (hdet : B₀.det ≠ 0) :
    Filter.Tendsto (fun N ↦ (B N)⁻¹) Filter.atTop (𝓝 B₀⁻¹) := by
  have hdet_tendsto : Filter.Tendsto (fun N ↦ (B N).det) Filter.atTop (𝓝 B₀.det) :=
    (continuous_id.matrix_det.tendsto B₀).comp hB
  have hinv_det : Filter.Tendsto (fun N ↦ (B N).det⁻¹) Filter.atTop (𝓝 B₀.det⁻¹) :=
    hdet_tendsto.inv₀ hdet
  have hadj : Filter.Tendsto (fun N ↦ (B N).adjugate) Filter.atTop (𝓝 B₀.adjugate) :=
    (continuous_id.matrix_adjugate.tendsto B₀).comp hB
  have hsmul : Filter.Tendsto (fun N ↦ (B N).det⁻¹ • (B N).adjugate) Filter.atTop
      (𝓝 (B₀.det⁻¹ • B₀.adjugate)) := hinv_det.smul hadj
  simpa only [Matrix.inv_def, Ring.inverse_eq_inv'] using hsmul

/-- Repaired joint convergence of Tikhonov-regularized matrices (Approximation 3): if `A_seq N`
converges to a positive definite matrix `A₀` and `θ N → 0`, then
`(A_seq N + θ N • 1)⁻¹ *ᵥ (A_seq N *ᵥ abar) → abar`. -/
theorem repaired_tikhonov_convergence_eqn_def_err_5 {M : ℕ}
    {A₀ : Matrix (Fin M) (Fin M) ℝ} (hA₀ : A₀.PosDef)
    {A_seq : ℕ → Matrix (Fin M) (Fin M) ℝ}
    (hA : Filter.Tendsto A_seq Filter.atTop (𝓝 A₀))
    {θ : ℕ → ℝ} (hθ : Filter.Tendsto θ Filter.atTop (𝓝 0)) (abar : Fin M → ℝ) :
    Filter.Tendsto
      (fun N ↦ (A_seq N + θ N • (1 : Matrix (Fin M) (Fin M) ℝ))⁻¹ *ᵥ (A_seq N *ᵥ abar))
      Filter.atTop (𝓝 abar) := by
  have hsum : Filter.Tendsto
      (fun N ↦ A_seq N + θ N • (1 : Matrix (Fin M) (Fin M) ℝ)) Filter.atTop (𝓝 A₀) := by
    simpa only [zero_smul, add_zero] using hA.add (hθ.smul tendsto_const_nhds)
  have hdet : A₀.det ≠ 0 := hA₀.det_pos.ne'
  have hinv : Filter.Tendsto
      (fun N ↦ (A_seq N + θ N • (1 : Matrix (Fin M) (Fin M) ℝ))⁻¹) Filter.atTop (𝓝 A₀⁻¹) :=
    tendsto_matrix_inv_of_det_ne_zero hsum hdet
  have hmul : Filter.Tendsto
      (fun N ↦ (A_seq N + θ N • (1 : Matrix (Fin M) (Fin M) ℝ))⁻¹ * A_seq N)
      Filter.atTop (𝓝 (A₀⁻¹ * A₀)) := hinv.mul hA
  have hunit : IsUnit A₀.det := isUnit_iff_ne_zero.mpr hdet
  rw [Matrix.nonsing_inv_mul _ hunit] at hmul
  have hvec : Filter.Tendsto
      (fun N ↦ ((A_seq N + θ N • (1 : Matrix (Fin M) (Fin M) ℝ))⁻¹ * A_seq N) *ᵥ abar)
      Filter.atTop (𝓝 ((1 : Matrix (Fin M) (Fin M) ℝ) *ᵥ abar)) := by
    rw [tendsto_pi_nhds]
    intro i
    simp only [Matrix.mulVec, dotProduct]
    refine tendsto_finset_sum_real _ fun j _ ↦ ?_
    exact ((tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hmul i) j)).mul tendsto_const_nhds
  simpa only [Matrix.mulVec_mulVec, Matrix.one_mulVec] using hvec

/-- Pointwise convergence of the reconstructed RKHS signal term under the hypotheses of
`repaired_tikhonov_convergence_eqn_def_err_5`. -/
theorem repaired_tikhonov_reconstruct_convergence {X : Type*} {M : ℕ}
    (k : X → X → ℝ) (x' : Fin M → X)
    {A₀ : Matrix (Fin M) (Fin M) ℝ} (hA₀ : A₀.PosDef)
    {A_seq : ℕ → Matrix (Fin M) (Fin M) ℝ}
    (hA : Filter.Tendsto A_seq Filter.atTop (𝓝 A₀))
    {θ : ℕ → ℝ} (hθ : Filter.Tendsto θ Filter.atTop (𝓝 0)) (abar : Fin M → ℝ) (x : X) :
    Filter.Tendsto
      (fun N ↦ algo1Reconstruct k x'
        ((A_seq N + θ N • (1 : Matrix (Fin M) (Fin M) ℝ))⁻¹ *ᵥ (A_seq N *ᵥ abar)) x)
      Filter.atTop (𝓝 (algo1Reconstruct k x' abar x)) := by
  have hcoeff := repaired_tikhonov_convergence_eqn_def_err_5 hA₀ hA hθ abar
  simp only [algo1Reconstruct_apply]
  refine tendsto_finset_sum_real _ fun m _ ↦ ?_
  exact (tendsto_pi_nhds.mp hcoeff m).mul tendsto_const_nhds

/-- Variance-explicit Chebyshev tail probability bound repairing `eqn:def:err:6`: for a real
random variable `Z` with `𝔼[Z²] ≤ v` (`0 < v`) and any `ε₄ > 0`,
`P(|Z| ≥ √(v / ε₄)) ≤ ε₄`. -/
theorem chebyshev_tail_prob_bound_eqn_def_err_6 {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {Z : Ω → ℝ}
    (hZ2 : Integrable (fun ω ↦ (Z ω) ^ 2) P) {v ε₄ : ℝ} (hv0 : 0 < v) (hε₄ : 0 < ε₄)
    (hv : ∫ ω, (Z ω) ^ 2 ∂P ≤ v) :
    P.real {ω | Real.sqrt (v / ε₄) ≤ |Z ω|} ≤ ε₄ := by
  have hset : {ω | Real.sqrt (v / ε₄) ≤ |Z ω|} = {ω | v / ε₄ ≤ (Z ω) ^ 2} := by
    ext ω
    simp only [mem_ofPred_eq]
    constructor
    · intro h
      have hsq : Real.sqrt (v / ε₄) ^ 2 ≤ |Z ω| ^ 2 :=
        pow_le_pow_left₀ (Real.sqrt_nonneg _) h 2
      rwa [Real.sq_sqrt (div_pos hv0 hε₄).le, sq_abs] at hsq
    · intro h
      rw [← sq_abs] at h
      exact Real.sqrt_le_iff.mpr ⟨abs_nonneg _, h⟩
  rw [hset]
  have hmarkov := MeasureTheory.mul_meas_ge_le_integral_of_nonneg
    (μ := P) (f := fun ω ↦ (Z ω) ^ 2)
    (.of_forall fun ω ↦ sq_nonneg (Z ω)) hZ2 (v / ε₄)
  have hbound : (v / ε₄) * P.real {ω | v / ε₄ ≤ (Z ω) ^ 2} ≤ v := hmarkov.trans hv
  have hpos : 0 < v / ε₄ := div_pos hv0 hε₄
  have hle : P.real {ω | v / ε₄ ≤ (Z ω) ^ 2} ≤ v / (v / ε₄) := (le_div_iff₀' hpos).mpr hbound
  rwa [div_div_cancel₀ hv0.ne'] at hle

/-- Strict-tail Chebyshev bound valid for all `0 ≤ v` (including `v = 0`). -/
theorem chebyshev_strict_tail_prob_bound_eqn_def_err_6 {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Z : Ω → ℝ}
    (hZ2 : Integrable (fun ω ↦ (Z ω) ^ 2) P) {v ε₄ : ℝ} (hv0 : 0 ≤ v) (hε₄ : 0 < ε₄)
    (hv : ∫ ω, (Z ω) ^ 2 ∂P ≤ v) :
    P.real {ω | Real.sqrt (v / ε₄) < |Z ω|} ≤ ε₄ := by
  rcases eq_or_lt_of_le hv0 with rfl | hvpos
  · have hint0 : ∫ ω, (Z ω) ^ 2 ∂P = 0 :=
      le_antisymm hv (integral_nonneg fun ω ↦ sq_nonneg (Z ω))
    have hae : (fun ω ↦ (Z ω) ^ 2) =ᵐ[P] 0 :=
      (integral_eq_zero_iff_of_nonneg (fun ω ↦ sq_nonneg (Z ω)) hZ2).mp hint0
    have hnull : P {ω | Real.sqrt (0 / ε₄) < |Z ω|} = 0 := by
      have hsub : {ω | Real.sqrt (0 / ε₄) < |Z ω|} ⊆ {ω | (Z ω) ^ 2 ≠ 0} := by
        intro ω hω
        simp only [zero_div, Real.sqrt_zero, mem_ofPred_eq, abs_pos] at hω
        simp [hω]
      exact measure_mono_null hsub hae
    rw [Measure.real, hnull]
    simp [hε₄.le]
  · have hmono : P.real {ω | Real.sqrt (v / ε₄) < |Z ω|} ≤
        P.real {ω | Real.sqrt (v / ε₄) ≤ |Z ω|} :=
      measureReal_mono fun _ (hω : Real.sqrt (v / ε₄) < |Z _|) ↦ le_of_lt hω
    exact hmono.trans (chebyshev_tail_prob_bound_eqn_def_err_6 hZ2 hvpos hε₄ hv)

/-- Complement-event form of Chebyshev's inequality: `1 - ε₄ ≤ P(|Z| < √(v / ε₄))`. -/
theorem chebyshev_compl_prob_bound_eqn_def_err_6 {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Z : Ω → ℝ} (hZ_meas : Measurable Z)
    (hZ2 : Integrable (fun ω ↦ (Z ω) ^ 2) P) {v ε₄ : ℝ} (hv0 : 0 < v) (hε₄ : 0 < ε₄)
    (hv : ∫ ω, (Z ω) ^ 2 ∂P ≤ v) :
    1 - ε₄ ≤ P.real {ω | |Z ω| < Real.sqrt (v / ε₄)} := by
  have hmeas : MeasurableSet {ω | Real.sqrt (v / ε₄) ≤ |Z ω|} :=
    measurableSet_le measurable_const (continuous_abs.measurable.comp hZ_meas)
  have hcompl : {ω | |Z ω| < Real.sqrt (v / ε₄)} = {ω | Real.sqrt (v / ε₄) ≤ |Z ω|}ᶜ := by
    ext ω
    simp [not_le]
  rw [hcompl, probReal_compl_eq_one_sub hmeas]
  linarith [chebyshev_tail_prob_bound_eqn_def_err_6 hZ2 hv0 hε₄ hv]

/-! ### 6. Algorithm 2 / Algorithm 3 Bandwidth Sign Discrepancy and Repair (`main.tex:516, 777`) -/

/-- Literal bandwidth formula `R² / log(ε_zero)` printed in Algorithm 2 and Algorithm 3. -/
def algo2BandwidthLiteral (R ε_zero : ℝ) : ℝ :=
  R ^ 2 / Real.log ε_zero

/-- Definitional unfolding of `algo2BandwidthLiteral`. -/
theorem algo2BandwidthLiteral_def (R ε_zero : ℝ) :
    algo2BandwidthLiteral R ε_zero = R ^ 2 / Real.log ε_zero := by
  rfl

/-- Pointwise evaluation of `algo2BandwidthLiteral`. -/
@[simp, grind =]
theorem algo2BandwidthLiteral_apply (R ε_zero : ℝ) :
    algo2BandwidthLiteral R ε_zero = R ^ 2 / Real.log ε_zero := by
  rfl

/-- Repaired positive bandwidth formula `-(R² / log(ε_zero)) = R² / log(ε_zero⁻¹)`. -/
def algo2BandwidthRepaired (R ε_zero : ℝ) : ℝ :=
  -(R ^ 2 / Real.log ε_zero)

/-- Definitional unfolding of `algo2BandwidthRepaired`. -/
theorem algo2BandwidthRepaired_def (R ε_zero : ℝ) :
    algo2BandwidthRepaired R ε_zero = -(R ^ 2 / Real.log ε_zero) := by
  rfl

/-- Pointwise evaluation of `algo2BandwidthRepaired`. -/
@[simp, grind =]
theorem algo2BandwidthRepaired_apply (R ε_zero : ℝ) :
    algo2BandwidthRepaired R ε_zero = -(R ^ 2 / Real.log ε_zero) := by
  rfl

/-- Equivalent form `R² / log(ε_zero⁻¹)` for `algo2BandwidthRepaired`. -/
theorem algo2BandwidthRepaired_eq_div_log_inv (R ε_zero : ℝ) :
    algo2BandwidthRepaired R ε_zero = R ^ 2 / Real.log ε_zero⁻¹ := by
  rw [algo2BandwidthRepaired_apply, Real.log_inv, div_neg]

/-- Sign discrepancy: for `0 < R` and `0 < ε_zero < 1`, the literal formula `R² / log ε_zero` is
strictly negative. -/
theorem algo2BandwidthLiteral_neg {R ε_zero : ℝ} (hR : 0 < R) (hε₀ : 0 < ε_zero)
    (hε₁ : ε_zero < 1) :
    algo2BandwidthLiteral R ε_zero < 0 := by
  rw [algo2BandwidthLiteral_apply]
  exact div_neg_of_pos_of_neg (pow_pos hR 2) (Real.log_neg hε₀ hε₁)

/-- Positivity of the repaired bandwidth formula for `0 < R` and `0 < ε_zero < 1`. -/
theorem algo2BandwidthRepaired_pos {R ε_zero : ℝ} (hR : 0 < R) (hε₀ : 0 < ε_zero)
    (hε₁ : ε_zero < 1) :
    0 < algo2BandwidthRepaired R ε_zero := by
  rw [algo2BandwidthRepaired_apply]
  exact neg_pos.mpr (algo2BandwidthLiteral_neg hR hε₀ hε₁)

/-- At `dist x y = R`, the Gaussian kernel with `algo2BandwidthRepaired R ε_zero` equals the
exclusion threshold `ε_zero`. -/
theorem gaussianKernel_algo2BandwidthRepaired {Z : Type*} [PseudoMetricSpace Z]
    {R ε_zero : ℝ} (hR : 0 < R) (hε₀ : 0 < ε_zero) (hε₁ : ε_zero < 1)
    {x y : Z} (hdist : dist x y = R) :
    gaussianKernel (algo2BandwidthRepaired R ε_zero) x y = ε_zero := by
  have hlog : Real.log ε_zero ≠ 0 := (Real.log_neg hε₀ hε₁).ne
  have hR2 : R ^ 2 ≠ 0 := (pow_pos hR 2).ne'
  rw [gaussianKernel_apply, algo2BandwidthRepaired_apply, hdist]
  have hexp : -(1 / -(R ^ 2 / Real.log ε_zero)) * R ^ 2 = Real.log ε_zero := by
    field_simp
  rw [hexp, Real.exp_log hε₀]

/-- At `dist x y = R`, the literal negative bandwidth produces `ε_zero⁻¹ > 1` instead of decaying
to `ε_zero`. -/
theorem gaussianKernel_algo2BandwidthLiteral {Z : Type*} [PseudoMetricSpace Z]
    {R ε_zero : ℝ} (hR : 0 < R) (hε₀ : 0 < ε_zero) (hε₁ : ε_zero < 1)
    {x y : Z} (hdist : dist x y = R) :
    gaussianKernel (algo2BandwidthLiteral R ε_zero) x y = ε_zero⁻¹ ∧
      1 < gaussianKernel (algo2BandwidthLiteral R ε_zero) x y := by
  have hlog : Real.log ε_zero ≠ 0 := (Real.log_neg hε₀ hε₁).ne
  have hR2 : R ^ 2 ≠ 0 := (pow_pos hR 2).ne'
  have heq : gaussianKernel (algo2BandwidthLiteral R ε_zero) x y = ε_zero⁻¹ := by
    rw [gaussianKernel_apply, algo2BandwidthLiteral_apply, hdist]
    have hexp : -(1 / (R ^ 2 / Real.log ε_zero)) * R ^ 2 = -Real.log ε_zero := by
      field_simp
    rw [hexp, Real.exp_neg, Real.exp_log hε₀]
  exact ⟨heq, heq ▸ one_lt_inv₀ hε₀ |>.mpr hε₁⟩

end Papers.arxiv_2505_21546
