module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Steffen Schotthöfer, H. Lexie Yang, Stefan
   Schnake, "Dynamical Low-Rank Compression of Neural Networks with Robustness under Adversarial
   Attacks", arXiv:2505.08022 (v1), https://arxiv.org/abs/2505.08022. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import TauCeti.Analysis.Matrix.Frobenius
public import TauCeti.Analysis.Matrix.SingularValues

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import TauCeti.Analysis.InnerProductSpace.UnitarilyInvariantSeminorm.Frobenius
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Spectral Robustness Regularizer and Singular-Value Variance Identity

This module formalizes the spectral robustness regularizer $\mathcal{R}$ introduced in Section 4
of Schotthöfer, Yang, and Schnake (`arXiv:2505.08022v1`), together with its Frobenius trace
expansion, squared singular-value variance formula, orthogonal invariance, and dimensional shift
under rectangular orthonormal-column embeddings.

For a real square matrix $S \in \mathbb{R}^{r \times r}$, the regularizer is defined with
respect to the Frobenius norm $\|\cdot\|_F$ by
$$\mathcal{R}(S) = \|S^\top S - \alpha_S^2 I_r\|_F, \qquad \alpha_S^2 = \frac{1}{r} \|S\|_F^2.$$

## Main declarations

- `Papers.«arxiv-2505.08022».alphaSq`: mean squared Frobenius norm
  $\alpha_S^2 = \frac{1}{r}\|S\|_F^2$.
- `Papers.«arxiv-2505.08022».residualMatrix`: trace-centered Gram matrix
  $W_S = S^\top S - \alpha_S^2 I_r$.
- `Papers.«arxiv-2505.08022».robustnessRegularizer`: the spectral robustness regularizer
  $\mathcal{R}(S) = \|S^\top S - \alpha_S^2 I_r\|_F$.
- `Papers.«arxiv-2505.08022».robustnessRegularizerSq`: squared regularizer $\mathcal{R}(S)^2$.
- `Papers.«arxiv-2505.08022».robustnessRegularizerSq_eq_norm_sq_sub`: Frobenius expansion
  $\mathcal{R}(S)^2 = \|S^\top S\|_F^2 - \frac{1}{r}\|S\|_F^4$.
- `Papers.«arxiv-2505.08022».div_r_robustnessRegularizerSq_eq_variance_singularValues`:
  variance identity expressing $\frac{1}{r}\mathcal{R}(S)^2$ as the empirical variance of the
  squared singular values $\{\varsigma_i(S)^2\}_{i=1}^r$.
- `Papers.«arxiv-2505.08022».robustnessRegularizer_orthogonal_equivariant`: orthogonal
  invariance $\mathcal{R}(U S V^\top) = \mathcal{R}(S)$ for $U, V \in O(r)$.
- `Papers.«arxiv-2505.08022».robustnessRegularizerSq_orthonormal_embed`: dimensional shift
  $\mathcal{R}_n(U S V^\top)^2 = \mathcal{R}_r(S)^2 + (\frac{1}{r} - \frac{1}{n})\|S\|_F^4$.

## Source correspondence

- `output.tex` (`arXiv:2505.08022v1`):
  - Section 4, Equation (2) (`\label{eqn:regularizer}`, lines 246–252): `alphaSq`,
    `residualMatrix`, `robustnessRegularizer`.
  - Section 4, Equation (3) (`\label{eqn:regularizer_std}`, lines 255–259) and Appendix C
    (`\label{eqn:regularizer_bnd:1}`, lines 940–952): `robustnessRegularizerSq_eq_norm_sq_sub`,
    `robustnessRegularizerSq_eq_sum_sq_singularValues`,
    `div_r_robustnessRegularizerSq_eq_variance_singularValues`.
  - Section 4, orthogonal invariance (line 259) and Section 5 rectangular shift (lines 355, 390):
    `robustnessRegularizer_orthogonal_equivariant`, `robustnessRegularizerSq_orthonormal_embed`.
  - Appendix C, Equation (25) (`\label{eqn:grad_regularizer:1}`, lines 929–938):
    `frobenius_inner_mul_left`, `frobenius_inner_mul_right`, `frobenius_norm_mul_le`.
-/

public section

namespace Papers.arxiv_2505_08022

open scoped Matrix Matrix.Norms.Frobenius InnerProductSpace

/-! ### 1. Frobenius Inner Product, Trace, and Submultiplicativity Helpers -/

section FrobeniusHelpers

/-- Cyclic adjointness on the left factor in the real Frobenius inner product:
`⟪A * B, C⟫_ℝ = ⟪B, Aᵀ * C⟫_ℝ`. -/
theorem frobenius_inner_mul_left {l m n : Type*} [Fintype l] [Fintype m] [Fintype n]
    (A : Matrix l m ℝ) (B : Matrix m n ℝ) (C : Matrix l n ℝ) :
    ⟪A * B, C⟫_ℝ = ⟪B, Aᵀ * C⟫_ℝ := by
  rw [Matrix.frobenius_inner_eq_trace_conjTranspose_mul,
    Matrix.frobenius_inner_eq_trace_conjTranspose_mul]
  simp only [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_mul,
    Matrix.mul_assoc]

/-- Cyclic adjointness on the right factor in the real Frobenius inner product:
`⟪A * B, C⟫_ℝ = ⟪A, C * Bᵀ⟫_ℝ`. -/
theorem frobenius_inner_mul_right {l m n : Type*} [Fintype l] [Fintype m] [Fintype n]
    (A : Matrix l m ℝ) (B : Matrix m n ℝ) (C : Matrix l n ℝ) :
    ⟪A * B, C⟫_ℝ = ⟪A, C * Bᵀ⟫_ℝ := by
  rw [Matrix.frobenius_inner_eq_trace_conjTranspose_mul,
    Matrix.frobenius_inner_eq_trace_conjTranspose_mul]
  simp only [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_mul]
  rw [Matrix.mul_assoc Bᵀ Aᵀ C, Matrix.trace_mul_comm Bᵀ (Aᵀ * C), Matrix.mul_assoc]

/-- Scalar multiplication in the right factor of the real Frobenius inner product:
`⟪A, c • B⟫_ℝ = c * ⟪A, B⟫_ℝ`. -/
theorem frobenius_inner_smul_right {m n : Type*} [Fintype m] [Fintype n]
    (c : ℝ) (A B : Matrix m n ℝ) : ⟪A, c • B⟫_ℝ = c * ⟪A, B⟫_ℝ := by
  simp only [Matrix.frobenius_real_inner_eq_sum_mul, Matrix.smul_apply, smul_eq_mul,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- Scalar multiplication in the left factor of the real Frobenius inner product:
`⟪c • A, B⟫_ℝ = c * ⟪A, B⟫_ℝ`. -/
private lemma frobenius_inner_smul_left' {m n : Type*} [Fintype m] [Fintype n]
    (c : ℝ) (A B : Matrix m n ℝ) : ⟪c • A, B⟫_ℝ = c * ⟪A, B⟫_ℝ := by
  simpa using Matrix.frobenius_inner_smul_left c A B

/-- Frobenius inner product of a real matrix with the identity matrix equals its trace:
`⟪A, 1⟫_ℝ = A.trace`. -/
theorem frobenius_inner_one_right {r : Type*} [Fintype r] [DecidableEq r]
    (A : Matrix r r ℝ) : ⟪A, (1 : Matrix r r ℝ)⟫_ℝ = A.trace := by
  rw [Matrix.frobenius_inner_eq_trace_conjTranspose_mul]
  simp [Matrix.trace_transpose]

/-- Frobenius inner product of the identity matrix with itself equals `Fintype.card r`:
`⟪(1 : Matrix r r ℝ), 1⟫_ℝ = Fintype.card r`. -/
private lemma frobenius_inner_one_self {r : Type*} [Fintype r] [DecidableEq r] :
    ⟪(1 : Matrix r r ℝ), (1 : Matrix r r ℝ)⟫_ℝ = (Fintype.card r : ℝ) := by
  rw [frobenius_inner_one_right, Matrix.trace_one]

/-- Squared Frobenius norm of `A` equals `⟪A, A⟫_ℝ`. -/
private lemma frobenius_inner_self_eq_norm_sq {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℝ) : ⟪A, A⟫_ℝ = ‖A‖ ^ 2 := by
  rw [norm_sq_eq_re_inner (𝕜 := ℝ), RCLike.re_to_real]

/-- Squared Frobenius norm of `A` equals `(Aᵀ * A).trace`. -/
theorem frobenius_norm_sq_eq_trace {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℝ) : ‖A‖ ^ 2 = (Aᵀ * A).trace := by
  rw [← frobenius_inner_self_eq_norm_sq A, Matrix.frobenius_inner_eq_trace_conjTranspose_mul]
  simp

/-- Submultiplicativity of the real Frobenius norm: `‖A * B‖ ≤ ‖A‖ * ‖B‖`. -/
theorem frobenius_norm_mul_le {l m n : Type*} [Fintype l] [Fintype m] [Fintype n]
    (A : Matrix l m ℝ) (B : Matrix m n ℝ) : ‖A * B‖ ≤ ‖A‖ * ‖B‖ := by
  have hsq : ‖A * B‖ ^ 2 ≤ (‖A‖ * ‖B‖) ^ 2 := by
    rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow,
      Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity)]
    rw [mul_pow, Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow,
      Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity)]
    rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow,
      Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity)]
    simp only [Real.rpow_two, Real.norm_eq_abs, sq_abs, Matrix.mul_apply]
    calc
      ∑ i : l, ∑ k : n, (∑ j : m, A i j * B j k) ^ 2
        ≤ ∑ i : l, ∑ k : n, (∑ j : m, A i j ^ 2) * (∑ j : m, B j k ^ 2) := by
          refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun k _ ↦ ?_
          exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j ↦ A i j) (fun j ↦ B j k)
      _ = (∑ i : l, ∑ j : m, A i j ^ 2) * (∑ j : m, ∑ k : n, B j k ^ 2) := by
          simp_rw [← Finset.mul_sum]
          rw [← Finset.sum_mul]
          congr 1
          exact Finset.sum_comm
  exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mp hsq

/-- Left multiplication by a matrix with orthonormal columns preserves the Frobenius norm:
if `Uᵀ * U = 1`, then `‖U * A‖ = ‖A‖`. -/
theorem frobenius_norm_mul_of_isOrthonormalCols {m r n : Type*} [Fintype m] [Fintype r]
    [DecidableEq r] [Fintype n] {U : Matrix m r ℝ} (hU : Uᵀ * U = 1) (A : Matrix r n ℝ) :
    ‖U * A‖ = ‖A‖ := by
  have hsq : ‖U * A‖ ^ 2 = ‖A‖ ^ 2 := by
    rw [frobenius_norm_sq_eq_trace, frobenius_norm_sq_eq_trace]
    rw [Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Uᵀ U A, hU, Matrix.one_mul]
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

/-- Right multiplication by the transpose of a matrix with orthonormal columns preserves the
Frobenius norm: if `Vᵀ * V = 1`, then `‖A * Vᵀ‖ = ‖A‖`. -/
theorem frobenius_norm_mul_transpose_of_isOrthonormalCols {m r n : Type*} [Fintype m] [Fintype r]
    [DecidableEq r] [Fintype n] (A : Matrix m r ℝ) {V : Matrix n r ℝ} (hV : Vᵀ * V = 1) :
    ‖A * Vᵀ‖ = ‖A‖ := by
  have hsq : ‖A * Vᵀ‖ ^ 2 = ‖A‖ ^ 2 := by
    rw [frobenius_norm_sq_eq_trace, frobenius_norm_sq_eq_trace]
    rw [Matrix.transpose_mul, Matrix.transpose_transpose,
      Matrix.trace_mul_comm (V * Aᵀ) (A * Vᵀ), ← Matrix.mul_assoc (A * Vᵀ) V Aᵀ,
      Matrix.mul_assoc A Vᵀ V, hV, Matrix.mul_one, Matrix.trace_mul_comm]
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

end FrobeniusHelpers

/-! ### 2. Definition of the Robustness Regularizer `R(S)` -/

section RegularizerDef

/-- Mean squared Frobenius norm $\alpha_S^2 = \frac{1}{r} \|S\|_F^2$ for a square matrix
`S : Matrix (Fin r) (Fin r) ℝ`. -/
noncomputable def alphaSq {r : ℕ} (S : Matrix (Fin r) (Fin r) ℝ) : ℝ :=
  (1 / (r : ℝ)) * ‖S‖ ^ 2

theorem alphaSq_def {r : ℕ} (S : Matrix (Fin r) (Fin r) ℝ) :
    alphaSq S = (1 / (r : ℝ)) * ‖S‖ ^ 2 := by rfl

@[simp]
theorem alphaSq_zero {r : ℕ} : alphaSq (0 : Matrix (Fin r) (Fin r) ℝ) = 0 := by
  simp [alphaSq_def]

/-- Nonnegativity of the mean squared Frobenius norm `alphaSq S`. -/
theorem alphaSq_nonneg {r : ℕ} (S : Matrix (Fin r) (Fin r) ℝ) : 0 ≤ alphaSq S := by
  rw [alphaSq_def]
  positivity

/-- Trace-centered Gram residual matrix $W_S = S^\top S - \alpha_S^2 I_r$. -/
noncomputable def residualMatrix {r : ℕ} (S : Matrix (Fin r) (Fin r) ℝ) :
    Matrix (Fin r) (Fin r) ℝ :=
  Sᵀ * S - alphaSq S • (1 : Matrix (Fin r) (Fin r) ℝ)

theorem residualMatrix_def {r : ℕ} (S : Matrix (Fin r) (Fin r) ℝ) :
    residualMatrix S = Sᵀ * S - alphaSq S • (1 : Matrix (Fin r) (Fin r) ℝ) := by rfl

@[simp]
theorem residualMatrix_zero {r : ℕ} : residualMatrix (0 : Matrix (Fin r) (Fin r) ℝ) = 0 := by
  simp [residualMatrix_def]

/-- Symmetry of the residual matrix: `(residualMatrix S)ᵀ = residualMatrix S`. -/
theorem transpose_residualMatrix {r : ℕ} (S : Matrix (Fin r) (Fin r) ℝ) :
    (residualMatrix S)ᵀ = residualMatrix S := by
  simp only [residualMatrix_def, Matrix.transpose_sub, Matrix.transpose_mul,
    Matrix.transpose_transpose, Matrix.transpose_smul, Matrix.transpose_one]

/-- The residual matrix `W_S = Sᵀ * S - α_S^2 I_r` is trace-free for `0 < r`. -/
theorem trace_residualMatrix {r : ℕ} (hr : 0 < r) (S : Matrix (Fin r) (Fin r) ℝ) :
    (residualMatrix S).trace = 0 := by
  rw [residualMatrix_def, Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_one,
    ← frobenius_norm_sq_eq_trace, alphaSq_def, smul_eq_mul, Fintype.card_fin]
  have hr0 : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hr.ne'
  field_simp [hr0]
  ring

/-- The residual matrix is Frobenius-orthogonal to the identity matrix:
`⟪residualMatrix S, 1⟫_ℝ = 0`. -/
theorem inner_residualMatrix_one {r : ℕ} (hr : 0 < r) (S : Matrix (Fin r) (Fin r) ℝ) :
    ⟪residualMatrix S, (1 : Matrix (Fin r) (Fin r) ℝ)⟫_ℝ = 0 := by
  rw [frobenius_inner_one_right, trace_residualMatrix hr S]

/-- Spectral robustness regularizer $\mathcal{R}(S) = \|S^\top S - \alpha_S^2 I_r\|_F$. -/
noncomputable def robustnessRegularizer {r : ℕ} (S : Matrix (Fin r) (Fin r) ℝ) : ℝ :=
  ‖residualMatrix S‖

theorem robustnessRegularizer_def {r : ℕ} (S : Matrix (Fin r) (Fin r) ℝ) :
    robustnessRegularizer S = ‖residualMatrix S‖ := by rfl

@[simp]
theorem robustnessRegularizer_zero {r : ℕ} :
    robustnessRegularizer (0 : Matrix (Fin r) (Fin r) ℝ) = 0 := by
  simp [robustnessRegularizer_def]

/-- Nonnegativity of `robustnessRegularizer S`. -/
theorem robustnessRegularizer_nonneg {r : ℕ} (S : Matrix (Fin r) (Fin r) ℝ) :
    0 ≤ robustnessRegularizer S :=
  norm_nonneg (residualMatrix S)

/-- Squared robustness regularizer $\mathcal{Q}(S) = \mathcal{R}(S)^2$. -/
noncomputable def robustnessRegularizerSq {r : ℕ} (S : Matrix (Fin r) (Fin r) ℝ) : ℝ :=
  robustnessRegularizer S ^ 2

theorem robustnessRegularizerSq_def {r : ℕ} (S : Matrix (Fin r) (Fin r) ℝ) :
    robustnessRegularizerSq S = robustnessRegularizer S ^ 2 := by rfl

@[simp]
theorem robustnessRegularizerSq_zero {r : ℕ} :
    robustnessRegularizerSq (0 : Matrix (Fin r) (Fin r) ℝ) = 0 := by
  simp [robustnessRegularizerSq_def]

/-- Nonnegativity of `robustnessRegularizerSq S`. -/
theorem robustnessRegularizerSq_nonneg {r : ℕ} (S : Matrix (Fin r) (Fin r) ℝ) :
    0 ≤ robustnessRegularizerSq S :=
  sq_nonneg (robustnessRegularizer S)

/-- Inner product identity `⟪residualMatrix S, Sᵀ * S⟫_ℝ = robustnessRegularizer S ^ 2`
for `0 < r`. -/
theorem inner_residualMatrix_transpose_mul_self {r : ℕ} (hr : 0 < r)
    (S : Matrix (Fin r) (Fin r) ℝ) :
    ⟪residualMatrix S, Sᵀ * S⟫_ℝ = robustnessRegularizer S ^ 2 := by
  have hdecomp : Sᵀ * S = residualMatrix S + alphaSq S • (1 : Matrix (Fin r) (Fin r) ℝ) := by
    rw [residualMatrix_def]; abel
  rw [hdecomp, inner_add_right, frobenius_inner_smul_right, inner_residualMatrix_one hr S,
    mul_zero, add_zero, frobenius_inner_self_eq_norm_sq, robustnessRegularizer_def]

/-- Inner product identity `⟪S * residualMatrix S, S⟫_ℝ = robustnessRegularizer S ^ 2` for
`0 < r`. -/
theorem inner_mul_residualMatrix_self {r : ℕ} (hr : 0 < r)
    (S : Matrix (Fin r) (Fin r) ℝ) :
    ⟪S * residualMatrix S, S⟫_ℝ = robustnessRegularizer S ^ 2 := by
  rw [frobenius_inner_mul_left]
  exact inner_residualMatrix_transpose_mul_self hr S

/-- Frobenius trace expansion of the squared regularizer:
`robustnessRegularizer S ^ 2 = ‖Sᵀ * S‖ ^ 2 - (1 / r) * ‖S‖ ^ 4` for `0 < r`. -/
theorem robustnessRegularizerSq_eq_norm_sq_sub {r : ℕ} (hr : 0 < r)
    (S : Matrix (Fin r) (Fin r) ℝ) :
    robustnessRegularizer S ^ 2 = ‖Sᵀ * S‖ ^ 2 - (1 / (r : ℝ)) * ‖S‖ ^ 4 := by
  rw [robustnessRegularizer_def, ← frobenius_inner_self_eq_norm_sq, residualMatrix_def]
  rw [inner_sub_left, inner_sub_right, inner_sub_right]
  rw [frobenius_inner_self_eq_norm_sq]
  rw [frobenius_inner_smul_right, frobenius_inner_smul_left',
    frobenius_inner_smul_left', frobenius_inner_smul_right]
  rw [frobenius_inner_one_self, Fintype.card_fin]
  have h1 : ⟪Sᵀ * S, (1 : Matrix (Fin r) (Fin r) ℝ)⟫_ℝ = ‖S‖ ^ 2 := by
    rw [frobenius_inner_one_right, frobenius_norm_sq_eq_trace]
  have h2 : ⟪(1 : Matrix (Fin r) (Fin r) ℝ), Sᵀ * S⟫_ℝ = ‖S‖ ^ 2 := by
    rw [real_inner_comm, h1]
  rw [h1, h2, alphaSq_def]
  have hr0 : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hr.ne'
  field_simp [hr0]
  ring

end RegularizerDef

/-! ### 3. Squared Singular-Value Variance Formula and Orthogonal Invariance -/

section SingularValueVariance

/-- Squared Frobenius norm of `S : Matrix (Fin r) (Fin r) ℝ` equals the sum of squares of its
singular values `∑ i : Fin r, ((Matrix.toEuclideanLin S).singularValues i) ^ 2`. -/
theorem frobenius_norm_sq_eq_sum_sq_singularValues {r : ℕ}
    (S : Matrix (Fin r) (Fin r) ℝ) :
    ‖S‖ ^ 2 = ∑ i : Fin r, (Matrix.toEuclideanLin S).singularValues i ^ 2 := by
  let b := EuclideanSpace.basisFun (Fin r) ℝ
  have htoMat : (Matrix.toEuclideanLin S).toMatrix b.toBasis b.toBasis = S := by
    ext i j
    simp [b, LinearMap.toMatrix_apply, Matrix.toEuclideanLin, Matrix.toLpLin_apply,
      EuclideanSpace.basisFun_apply]
  have hnorm : ‖(Matrix.toEuclideanLin S).toMatrix b.toBasis b.toBasis‖ =
      TauCeti.UnitarilyInvariantSeminorm.frobenius ℝ
        (EuclideanSpace ℝ (Fin r)) (EuclideanSpace ℝ (Fin r)) (Matrix.toEuclideanLin S) :=
    LinearMap.frobenius_norm_toMatrix (Matrix.toEuclideanLin S) b b
  rw [htoMat] at hnorm
  rw [hnorm, LinearMap.sq_frobenius_apply_eq_sum_sq_singularValues, finrank_euclideanSpace_fin]

/-- For a real matrix `S`, the singular values of `Sᵀ * S` equal the squared singular values
of `S`: `(Matrix.toEuclideanLin (Sᵀ * S)).singularValues i =
(Matrix.toEuclideanLin S).singularValues i ^ 2`. -/
theorem singularValues_transpose_mul_self {r : ℕ} (S : Matrix (Fin r) (Fin r) ℝ) (i : Fin r) :
    (Matrix.toEuclideanLin (Sᵀ * S)).singularValues i =
      (Matrix.toEuclideanLin S).singularValues i ^ 2 := by
  obtain ⟨U, V, hSVD⟩ := Matrix.exists_unitary_mul_diagonal_mul_unitary S
  set σ : Fin r → ℝ := fun k ↦ (Matrix.toEuclideanLin S).singularValues k
  let Um : Matrix (Fin r) (Fin r) ℝ := (U : Matrix (Fin r) (Fin r) ℝ)
  let Vm : Matrix (Fin r) (Fin r) ℝ := (V : Matrix (Fin r) (Fin r) ℝ)
  have hU : Umᵀ * Um = 1 := by
    simpa [Um, Matrix.star_eq_conjTranspose] using (Matrix.mem_unitaryGroup_iff'.mp U.2)
  have hD_tr : (Matrix.diagonal σ)ᵀ = Matrix.diagonal σ := Matrix.diagonal_transpose σ
  have hD_sq : Matrix.diagonal σ * Matrix.diagonal σ = Matrix.diagonal (fun k ↦ σ k ^ 2) := by
    rw [Matrix.diagonal_mul_diagonal]
    congr 1; funext k; ring
  have hSTS : Sᵀ * S = Vmᵀ * Matrix.diagonal (fun k ↦ σ k ^ 2) * Vm := by
    have hS : S = Um * Matrix.diagonal σ * Vm := hSVD
    calc
      Sᵀ * S
        = (Um * Matrix.diagonal σ * Vm)ᵀ * (Um * Matrix.diagonal σ * Vm) := by rw [hS]
      _ = Vmᵀ * (Matrix.diagonal σ * (Umᵀ * Um) * Matrix.diagonal σ) * Vm := by
          simp only [Matrix.transpose_mul, hD_tr, Matrix.mul_assoc]
      _ = Vmᵀ * (Matrix.diagonal σ * Matrix.diagonal σ) * Vm := by
          rw [hU, Matrix.mul_one]
      _ = Vmᵀ * Matrix.diagonal (fun k ↦ σ k ^ 2) * Vm := by rw [hD_sq]
  have hnonneg : ∀ k : Fin r, 0 ≤ σ k ^ 2 := fun k ↦ sq_nonneg (σ k)
  have hanti : Antitone (fun k : Fin r ↦ σ k ^ 2) := by
    intro a b hab
    have ha0 : 0 ≤ σ a := LinearMap.singularValues_nonneg (Matrix.toEuclideanLin S) a
    have hb0 : 0 ≤ σ b := LinearMap.singularValues_nonneg (Matrix.toEuclideanLin S) b
    have hba : σ b ≤ σ a := (Matrix.toEuclideanLin S).singularValues_antitone hab
    nlinarith
  have hVstar_eq : ((star V : Matrix.unitaryGroup (Fin r) ℝ) : Matrix (Fin r) (Fin r) ℝ) = Vmᵀ :=
    rfl
  rw [hSTS]
  exact Matrix.singularValues_toEuclideanLin_of_unitary_mul_diagonal_mul_unitary
    (Vmᵀ * Matrix.diagonal (fun k ↦ σ k ^ 2) * Vm) (fun k ↦ σ k ^ 2) hnonneg hanti
    (star V) V (by rw [hVstar_eq]; rfl) i

/-- Squared singular-value variance identity: for `0 < r`, `robustnessRegularizer S ^ 2` equals
`r` times the empirical variance of the squared singular values
`{(Matrix.toEuclideanLin S).singularValues i ^ 2}_{i=1}^r`. -/
theorem robustnessRegularizerSq_eq_sum_sq_singularValues {r : ℕ} (hr : 0 < r)
    (S : Matrix (Fin r) (Fin r) ℝ) :
    robustnessRegularizer S ^ 2 =
      ∑ i : Fin r, ((Matrix.toEuclideanLin S).singularValues i ^ 2) ^ 2 -
        (1 / (r : ℝ)) * (∑ i : Fin r, (Matrix.toEuclideanLin S).singularValues i ^ 2) ^ 2 := by
  have h4 : ‖S‖ ^ 4 = (‖S‖ ^ 2) ^ 2 := by ring
  rw [robustnessRegularizerSq_eq_norm_sq_sub hr S, h4,
    frobenius_norm_sq_eq_sum_sq_singularValues (Sᵀ * S),
    frobenius_norm_sq_eq_sum_sq_singularValues S]
  simp_rw [singularValues_transpose_mul_self S]

/-- Normalized empirical variance identity for the squared singular values:
`(1 / r) * robustnessRegularizer S ^ 2 =
  (1 / r) * ∑ i, (σ_i(S)^2)^2 - ((1 / r) * ∑ i, σ_i(S)^2)^2`. -/
theorem div_r_robustnessRegularizerSq_eq_variance_singularValues {r : ℕ} (hr : 0 < r)
    (S : Matrix (Fin r) (Fin r) ℝ) :
    (1 / (r : ℝ)) * robustnessRegularizer S ^ 2 =
      (1 / (r : ℝ)) * ∑ i : Fin r, ((Matrix.toEuclideanLin S).singularValues i ^ 2) ^ 2 -
        ((1 / (r : ℝ)) * ∑ i : Fin r, (Matrix.toEuclideanLin S).singularValues i ^ 2) ^ 2 := by
  rw [robustnessRegularizerSq_eq_sum_sq_singularValues hr S]
  ring

/-- Orthogonal equivariance of the robustness regularizer: for orthogonal matrices
`U, V ∈ Matrix.orthogonalGroup (Fin r) ℝ`,
`robustnessRegularizer (U * S * Vᵀ) = robustnessRegularizer S`. -/
theorem robustnessRegularizer_orthogonal_equivariant {r : ℕ}
    (U V : Matrix.orthogonalGroup (Fin r) ℝ) (S : Matrix (Fin r) (Fin r) ℝ) :
    robustnessRegularizer ((U : Matrix (Fin r) (Fin r) ℝ) * S *
      (V : Matrix (Fin r) (Fin r) ℝ)ᵀ) = robustnessRegularizer S := by
  let Um : Matrix (Fin r) (Fin r) ℝ := U
  let Vm : Matrix (Fin r) (Fin r) ℝ := V
  have hU : Umᵀ * Um = 1 :=
    (Matrix.mem_orthogonalGroup_iff' (Fin r) ℝ).mp U.2
  have hV_left : Vmᵀ * Vm = 1 :=
    (Matrix.mem_orthogonalGroup_iff' (Fin r) ℝ).mp V.2
  have hV_right : Vm * Vmᵀ = 1 :=
    (Matrix.mem_orthogonalGroup_iff (Fin r) ℝ).mp V.2
  have hnorm_eq : ‖Um * S * Vmᵀ‖ = ‖S‖ := by
    rw [Matrix.mul_assoc, frobenius_norm_mul_of_isOrthonormalCols hU,
      frobenius_norm_mul_transpose_of_isOrthonormalCols S hV_left]
  have halpha : alphaSq (Um * S * Vmᵀ) = alphaSq S := by
    rw [alphaSq_def, alphaSq_def, hnorm_eq]
  have hres : residualMatrix (Um * S * Vmᵀ) = Vm * residualMatrix S * Vmᵀ := by
    rw [residualMatrix_def, residualMatrix_def, halpha]
    have hmul : (Um * S * Vmᵀ)ᵀ * (Um * S * Vmᵀ) = Vm * (Sᵀ * S) * Vmᵀ := by
      simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
      rw [← Matrix.mul_assoc Umᵀ Um, hU, Matrix.one_mul]
    rw [hmul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_one, hV_right]
  rw [robustnessRegularizer_def, robustnessRegularizer_def, hres, Matrix.mul_assoc,
    frobenius_norm_mul_of_isOrthonormalCols hV_left,
    frobenius_norm_mul_transpose_of_isOrthonormalCols (residualMatrix S) hV_left]

/-- Exact dimensional shift identity for rectangular isometric embeddings
`U, V : Matrix (Fin n) (Fin r) ℝ` with orthonormal columns (`Uᵀ * U = 1`, `Vᵀ * V = 1`):
`robustnessRegularizer (U * S * Vᵀ) ^ 2 =
  robustnessRegularizer S ^ 2 + (1 / r - 1 / n) * ‖S‖ ^ 4`.
In particular, when `r < n` and `S ≠ 0`,
`robustnessRegularizer (U * S * Vᵀ) ≠ robustnessRegularizer S`. -/
theorem robustnessRegularizerSq_orthonormal_embed {n r : ℕ} (hn : 0 < n) (hr : 0 < r)
    {U V : Matrix (Fin n) (Fin r) ℝ} (hU : Uᵀ * U = 1) (hV : Vᵀ * V = 1)
    (S : Matrix (Fin r) (Fin r) ℝ) :
    robustnessRegularizer (U * S * Vᵀ) ^ 2 =
      robustnessRegularizer S ^ 2 + (1 / (r : ℝ) - 1 / (n : ℝ)) * ‖S‖ ^ 4 := by
  rw [robustnessRegularizerSq_eq_norm_sq_sub hn (U * S * Vᵀ),
    robustnessRegularizerSq_eq_norm_sq_sub hr S]
  have hnorm1 : ‖U * S * Vᵀ‖ = ‖S‖ := by
    rw [Matrix.mul_assoc, frobenius_norm_mul_of_isOrthonormalCols hU,
      frobenius_norm_mul_transpose_of_isOrthonormalCols S hV]
  have hgram : (U * S * Vᵀ)ᵀ * (U * S * Vᵀ) = V * (Sᵀ * S) * Vᵀ := by
    simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Uᵀ U, hU, Matrix.one_mul]
  have hnorm2 : ‖(U * S * Vᵀ)ᵀ * (U * S * Vᵀ)‖ = ‖Sᵀ * S‖ := by
    rw [hgram, Matrix.mul_assoc, frobenius_norm_mul_of_isOrthonormalCols hV,
      frobenius_norm_mul_transpose_of_isOrthonormalCols (Sᵀ * S) hV]
  rw [hnorm1, hnorm2]
  ring

end SingularValueVariance

end Papers.arxiv_2505_08022
