module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Joshua Pilipovsky, Panagiotis Tsiotras,
"DUST: A Framework for Data-Driven Density Steering", arXiv:2408.02777 (v1),
https://arxiv.org/abs/2408.02777v1. Original paper copyright (c) 2026 the author(s), licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.HermitianInverse
public import PaperLib.Analysis.Matrix.UnitarySVD
public import Papers.arxiv_2408_02777.NoiseEstimation
public import TauCeti.Probability.Distributions.ChiSquared.Quantile
public import TauCeti.Probability.Distributions.Gaussian.Affine

import PaperLib.Analysis.Matrix.AscendingWeyl
import PaperLib.Analysis.Matrix.PseudoinverseOrder
import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Analysis.Matrix.Sqrt
import TauCeti.Probability.Distributions.Gamma.StochasticOrder
import TauCeti.Probability.Distributions.Gaussian.ChiSquared
import TauCeti.Probability.Distributions.Gaussian.Density

/-!
# Moment-Based Ambiguity Sets: Constrained MLE Covariance, Spectral Limits, and Confidence Balls

This module formalizes the first half of Section 5.2 together with
Appendices C, D, and E of Joshua Pilipovsky and Panagiotis Tsiotras,
*"DUST: A Framework for Data-Driven Density Steering"* (`arXiv:2408.02777v1`):

1. **Vectorized constrained MLE and Appendix C error covariance**: `mleVectorizedCost`,
`mleVectorizedConstraint`, equivalence with
   `TrajectoryDataset.IsConsistentNoise`, quadratic trace-to-vectorization bridge, `fimMatrix`,
   `fimInvMatrix`, `constraintJacobian`, `constrainedMLEErrorCov`, `constrainedMLEErrorCovReduced`,
   simplification to `D.dataRowProj ⊗ₖ Pξ`, existence of orthonormal bases `V_r` and `V_perp`
   under `HasPEData`, and the Gaussian pushforward law
   `multivariateGaussian 0 (D.dataRowProj ⊗ₖ Pξ)`.
2. **Appendix E minimum nonzero eigenvalue and Kronecker regularization**: genuine matrix
spectral functionals
   `minEigenvalue`, `maxEigenvalue`, and `minPosEigenvalue`, orthonormal positive-eigenvalue
   factorization of positive-semidefinite matrices, Moore–Penrose pseudoinverse spectrum, Rayleigh
   lower bound on `LinearMap.range M.mulVecLin`, regularization limit `(S + ε • 1)⁻¹` as `ε ↓ 0`,
   and Kronecker projector specialization `((P_proj + ε • 1) ⊗ₖ Pξ)⁻¹`.
3. **Appendix D & E unconditional confidence sets**: almost-sure support in `range(SigmaΔ)`,
   exact `chiSquaredMeasure SigmaΔ.rank` law of the Moore–Penrose quadratic form, chi-square
   quantile monotonicity up to `n * T`, and unconditional `(1 - δ)` probability bounds in both
   Frobenius and spectral ambiguity balls.

## Main declarations

- `Papers.arxiv_2408_02777.mleVectorizedCost`,
  `Papers.arxiv_2408_02777.mleVectorizedConstraint`,
  `Papers.arxiv_2408_02777.fimMatrix`,
  `Papers.arxiv_2408_02777.fimInvMatrix`,
  `Papers.arxiv_2408_02777.constraintJacobian`,
  `Papers.arxiv_2408_02777.constrainedMLEErrorCov`,
  `Papers.arxiv_2408_02777.constrainedMLEErrorCovReduced`,
  `Papers.arxiv_2408_02777.TrajectoryDataset.constrainedMLEErrorCov_dataNullProj`,
  `Papers.arxiv_2408_02777.TrajectoryDataset.hasLaw_vec_mul_dataRowProj`.
- `Papers.arxiv_2408_02777.minEigenvalue`,
  `Papers.arxiv_2408_02777.maxEigenvalue`,
  `Papers.arxiv_2408_02777.minPosEigenvalue`,
  `Papers.arxiv_2408_02777.minPosEigenvalue_mul_dotProduct_le_of_mem_range`,
  `Papers.arxiv_2408_02777.tendsto_minEigenvalue_reg_inv_nhdsWithin_zero`,
  `Papers.arxiv_2408_02777.inv_maxEigenvalue_eq_minPosEigenvalue_pinv`,
  `Papers.arxiv_2408_02777.minPosEigenvalue_pinv_kronecker_projector`.
- `Papers.arxiv_2408_02777.hasLaw_quadForm_pinv_multivariateGaussian`,
  `Papers.arxiv_2408_02777.uncertainty_set_general_frobeniusBall`,
  `Papers.arxiv_2408_02777.uncertainty_set_general_spectralBall`,
  `Papers.arxiv_2408_02777.mle_uncertainty_set_spectralBall`.
-/

public section

namespace Papers.arxiv_2408_02777

open Filter Matrix MeasureTheory ProbabilityTheory Set TauCeti TauCeti.Probability
open scoped BigOperators InnerProductSpace Kronecker Matrix.Norms.Frobenius MatrixOrder Topology

/-! ### 1. Vectorized Constrained MLE and Appendix C Error Covariance -/

/-- Vectorized MLE cost `(1 / 2) * ξᵀ (I_T ⊗ Σξ⁻¹) ξ` (`\eqref{eq:MLE_vectorized}`). -/
noncomputable def mleVectorizedCost {n T : ℕ} (Pξ : Matrix (Fin n) (Fin n) ℝ)
    (ξ : Fin T × Fin n → ℝ) : ℝ :=
  (1 / 2 : ℝ) * (ξ ⬝ᵥ (((1 : Matrix (Fin T) (Fin T) ℝ) ⊗ₖ Pξ⁻¹) *ᵥ ξ))

theorem mleVectorizedCost_def {n T : ℕ} (Pξ : Matrix (Fin n) (Fin n) ℝ) (ξ : Fin T × Fin n → ℝ) :
    mleVectorizedCost Pξ ξ =
      (1 / 2 : ℝ) * (ξ ⬝ᵥ (((1 : Matrix (Fin T) (Fin T) ℝ) ⊗ₖ Pξ⁻¹) *ᵥ ξ)) := by rfl

@[simp, grind =]
lemma mleVectorizedCost_apply {n T : ℕ} (Pξ : Matrix (Fin n) (Fin n) ℝ) (ξ : Fin T × Fin n → ℝ) :
    mleVectorizedCost Pξ ξ =
      (1 / 2 : ℝ) * (ξ ⬝ᵥ (((1 : Matrix (Fin T) (Fin T) ℝ) ⊗ₖ Pξ⁻¹) *ᵥ ξ)) := by rfl

/-- Quadratic trace-to-vectorization bridge `(Ξᵀ * Q * Ξ).trace = Ξ.vec ⬝ᵥ ((1 ⊗ₖ Q) *ᵥ Ξ.vec)`. -/
theorem trace_transpose_mul_eq_vec_dotProduct_kronecker {n T : ℕ}
    (Ξ : Matrix (Fin n) (Fin T) ℝ) (Q : Matrix (Fin n) (Fin n) ℝ) :
    (Ξᵀ * Q * Ξ).trace = Ξ.vec ⬝ᵥ (((1 : Matrix (Fin T) (Fin T) ℝ) ⊗ₖ Q) *ᵥ Ξ.vec) := by
  have hmul : ((1 : Matrix (Fin T) (Fin T) ℝ) ⊗ₖ Q) *ᵥ Ξ.vec = (Q * Ξ).vec := by
    rw [kronecker_mulVec_vec, transpose_one, Matrix.mul_one]
  rw [hmul, Matrix.mul_assoc, trace, dotProduct, Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun _ _ ↦ by simp [diag_apply, Matrix.mul_apply, Matrix.vec]

/-- Evaluating `mleVectorizedCost Pξ` at `Ξ.vec` recovers `(1 / 2) * (Ξᵀ * Pξ⁻¹ * Ξ).trace`. -/
theorem mleVectorizedCost_vec_eq_half_trace {n T : ℕ} (Pξ : Matrix (Fin n) (Fin n) ℝ)
    (Ξ : Matrix (Fin n) (Fin T) ℝ) :
    mleVectorizedCost Pξ Ξ.vec = (1 / 2 : ℝ) * (Ξᵀ * Pξ⁻¹ * Ξ).trace := by
  rw [mleVectorizedCost_def, trace_transpose_mul_eq_vec_dotProduct_kronecker]

/-- Vectorized constraint residual `C(ξ) = (Γ ⊗ I_n) ξ - λ` (`\eqref{eq:MLE_vectorized:B}`). -/
def mleVectorizedConstraint {n T : ℕ} (Γ : Matrix (Fin T) (Fin T) ℝ)
    (lam ξ : Fin T × Fin n → ℝ) : Fin T × Fin n → ℝ :=
  (Γ ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℝ)) *ᵥ ξ - lam

theorem mleVectorizedConstraint_def {n T : ℕ} (Γ : Matrix (Fin T) (Fin T) ℝ)
    (lam ξ : Fin T × Fin n → ℝ) :
    mleVectorizedConstraint Γ lam ξ = (Γ ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℝ)) *ᵥ ξ - lam := by rfl

@[simp, grind =]
lemma mleVectorizedConstraint_apply {n T : ℕ} (Γ : Matrix (Fin T) (Fin T) ℝ)
    (lam ξ : Fin T × Fin n → ℝ) (p : Fin T × Fin n) :
    mleVectorizedConstraint Γ lam ξ p =
      ((Γ ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℝ)) *ᵥ ξ) p - lam p := by rfl

@[simp, grind =]
theorem mleVectorizedConstraint_eq_zero_iff {n T : ℕ} (Γ : Matrix (Fin T) (Fin T) ℝ)
    (lam ξ : Fin T × Fin n → ℝ) :
    mleVectorizedConstraint Γ lam ξ = 0 ↔
      (Γ ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℝ)) *ᵥ ξ = lam := by
  rw [mleVectorizedConstraint_def, sub_eq_zero]

/-- Equivalence between `mleVectorizedConstraint` and `(D.X1T - Ξ) * D.dataNullProj = 0`. -/
theorem TrajectoryDataset.mleVectorizedConstraint_vec_eq_zero_iff {n m T : ℕ}
    (D : TrajectoryDataset n m T) (Ξ : Matrix (Fin n) (Fin T) ℝ) :
    mleVectorizedConstraint D.dataNullProj D.mleNoiseEst.vec Ξ.vec = 0 ↔
      (D.X1T - Ξ) * D.dataNullProj = 0 := by
  have hvec : (D.dataNullProj ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℝ)) *ᵥ Ξ.vec =
      (Ξ * D.dataNullProj).vec := by
    rw [kronecker_mulVec_vec, D.dataNullProj_transpose, Matrix.one_mul]
  rw [mleVectorizedConstraint_eq_zero_iff, hvec, Matrix.vec_inj,
    ← D.isConsistentNoise_iff_mul_dataNullProj, D.isConsistentNoise_iff]

/-- Equivalence between the vectorized MLE constraint and `D.IsConsistentNoise Ξ`. -/
theorem TrajectoryDataset.mleVectorizedConstraint_vec_iff_isConsistentNoise {n m T : ℕ}
    (D : TrajectoryDataset n m T) (Ξ : Matrix (Fin n) (Fin T) ℝ) :
    mleVectorizedConstraint D.dataNullProj D.mleNoiseEst.vec Ξ.vec = 0 ↔
      D.IsConsistentNoise Ξ := by
  rw [D.mleVectorizedConstraint_vec_eq_zero_iff, D.isConsistentNoise_iff]

/-- Unconstrained Fisher information matrix `I = I_T ⊗ Σξ⁻¹`. -/
noncomputable def fimMatrix {n T : ℕ} (Pξ : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin T × Fin n) (Fin T × Fin n) ℝ := (1 : Matrix (Fin T) (Fin T) ℝ) ⊗ₖ Pξ⁻¹

theorem fimMatrix_def {n T : ℕ} (Pξ : Matrix (Fin n) (Fin n) ℝ) :
    fimMatrix (T := T) Pξ = (1 : Matrix (Fin T) (Fin T) ℝ) ⊗ₖ Pξ⁻¹ := by rfl

@[simp, grind =]
lemma fimMatrix_apply {n T : ℕ} (Pξ : Matrix (Fin n) (Fin n) ℝ) (p q : Fin T × Fin n) :
    fimMatrix (T := T) Pξ p q = ((1 : Matrix (Fin T) (Fin T) ℝ) ⊗ₖ Pξ⁻¹) p q := by rfl

/-- Inverse Fisher information matrix `I⁻¹ = I_T ⊗ Σξ`. -/
def fimInvMatrix {n T : ℕ} (Pξ : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin T × Fin n) (Fin T × Fin n) ℝ := (1 : Matrix (Fin T) (Fin T) ℝ) ⊗ₖ Pξ

theorem fimInvMatrix_def {n T : ℕ} (Pξ : Matrix (Fin n) (Fin n) ℝ) :
    fimInvMatrix (T := T) Pξ = (1 : Matrix (Fin T) (Fin T) ℝ) ⊗ₖ Pξ := by rfl

@[simp, grind =]
lemma fimInvMatrix_apply {n T : ℕ} (Pξ : Matrix (Fin n) (Fin n) ℝ) (p q : Fin T × Fin n) :
    fimInvMatrix (T := T) Pξ p q = ((1 : Matrix (Fin T) (Fin T) ℝ) ⊗ₖ Pξ) p q := by rfl

/-- Constraint Jacobian `J = Γ ⊗ I_n` of `C(ξ) = 0`. -/
def constraintJacobian (n : ℕ) {T : ℕ} (Γ : Matrix (Fin T) (Fin T) ℝ) :
    Matrix (Fin T × Fin n) (Fin T × Fin n) ℝ := Γ ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℝ)

theorem constraintJacobian_def (n : ℕ) {T : ℕ} (Γ : Matrix (Fin T) (Fin T) ℝ) :
    constraintJacobian n Γ = Γ ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℝ) := by rfl

@[simp, grind =]
lemma constraintJacobian_apply (n : ℕ) {T : ℕ} (Γ : Matrix (Fin T) (Fin T) ℝ)
    (p q : Fin T × Fin n) :
    constraintJacobian n Γ p q = (Γ ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℝ)) p q := by rfl

theorem fimMatrix_mul_fimInvMatrix {n T : ℕ} {Pξ : Matrix (Fin n) (Fin n) ℝ} (hPξ : IsUnit Pξ) :
    fimMatrix (T := T) Pξ * fimInvMatrix (T := T) Pξ = 1 := by
  rw [fimMatrix_def, fimInvMatrix_def, ← mul_kronecker_mul, Matrix.mul_one,
    nonsing_inv_mul Pξ ((isUnit_iff_isUnit_det Pξ).mp hPξ), one_kronecker_one]

theorem fimInvMatrix_mul_fimMatrix {n T : ℕ} {Pξ : Matrix (Fin n) (Fin n) ℝ} (hPξ : IsUnit Pξ) :
    fimInvMatrix (T := T) Pξ * fimMatrix (T := T) Pξ = 1 := by
  rw [fimInvMatrix_def, fimMatrix_def, ← mul_kronecker_mul, Matrix.mul_one,
    mul_nonsing_inv Pξ ((isUnit_iff_isUnit_det Pξ).mp hPξ), one_kronecker_one]

/-- Constrained MLE error covariance `I⁻¹ - I⁻¹ Jᵀ (J I⁻¹ Jᵀ)† J I⁻¹` (`\eqref{eq:CMLE-cov-pinv}`).
-/
noncomputable def constrainedMLEErrorCov {n T : ℕ} (Γ : Matrix (Fin T) (Fin T) ℝ)
    (Pξ : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin T × Fin n) (Fin T × Fin n) ℝ :=
  let Iinv := fimInvMatrix Pξ
  let J := constraintJacobian n Γ
  Iinv - Iinv * Jᵀ * (J * Iinv * Jᵀ).pinv * J * Iinv

theorem constrainedMLEErrorCov_def {n T : ℕ} (Γ : Matrix (Fin T) (Fin T) ℝ)
    (Pξ : Matrix (Fin n) (Fin n) ℝ) :
    constrainedMLEErrorCov Γ Pξ =
      fimInvMatrix Pξ -
        fimInvMatrix Pξ * (constraintJacobian n Γ)ᵀ *
          (constraintJacobian n Γ * fimInvMatrix Pξ * (constraintJacobian n Γ)ᵀ).pinv *
          constraintJacobian n Γ * fimInvMatrix Pξ := by rfl

/-- Reduced-Jacobian form `I⁻¹ - I⁻¹ J_rᵀ (J_r I⁻¹ J_rᵀ)⁻¹ J_r I⁻¹` for `J_r = V_perpᵀ ⊗ I_n`. -/
noncomputable def constrainedMLEErrorCovReduced {n T p : ℕ} (V_perp : Matrix (Fin T) (Fin p) ℝ)
    (Pξ : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin T × Fin n) (Fin T × Fin n) ℝ :=
  let Iinv := fimInvMatrix Pξ
  let Jr := V_perpᵀ ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℝ)
  Iinv - Iinv * Jrᵀ * (Jr * Iinv * Jrᵀ)⁻¹ * Jr * Iinv

theorem constrainedMLEErrorCovReduced_def {n T p : ℕ} (V_perp : Matrix (Fin T) (Fin p) ℝ)
    (Pξ : Matrix (Fin n) (Fin n) ℝ) :
    constrainedMLEErrorCovReduced V_perp Pξ =
      let Iinv := fimInvMatrix Pξ
      let Jr := V_perpᵀ ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℝ)
      Iinv - Iinv * Jrᵀ * (Jr * Iinv * Jrᵀ)⁻¹ * Jr * Iinv := by rfl

theorem constraintJacobian_mul_fimInvMatrix_mul_transpose {n T : ℕ}
    (Γ : Matrix (Fin T) (Fin T) ℝ) (Pξ : Matrix (Fin n) (Fin n) ℝ) :
    constraintJacobian n Γ * fimInvMatrix Pξ * (constraintJacobian n Γ)ᵀ = (Γ * Γᵀ) ⊗ₖ Pξ := by
  rw [constraintJacobian_def, fimInvMatrix_def, transpose_kronecker, transpose_one,
    ← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul, Matrix.mul_one]

/-- Moore–Penrose pseudoinverse of `Γ ⊗ Pξ` for an orthogonal projector `Γ` and unit `Pξ`. -/
theorem pinv_kronecker_projector {n T : ℕ} {Γ : Matrix (Fin T) (Fin T) ℝ}
    {Pξ : Matrix (Fin n) (Fin n) ℝ} (hΓ_symm : Γᵀ = Γ) (hΓ_idem : Γ * Γ = Γ) (hPξ : IsUnit Pξ) :
    (Γ ⊗ₖ Pξ).pinv = Γ ⊗ₖ Pξ⁻¹ := by
  refine pinv_eq_iff_isMoorePenroseInverse.mpr ?_
  have hdet : IsUnit Pξ.det := (isUnit_iff_isUnit_det Pξ).mp hPξ
  have hAG : (Γ ⊗ₖ Pξ) * (Γ ⊗ₖ Pξ⁻¹) = Γ ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℝ) := by
    rw [← mul_kronecker_mul, hΓ_idem, mul_nonsing_inv Pξ hdet]
  have hGA : (Γ ⊗ₖ Pξ⁻¹) * (Γ ⊗ₖ Pξ) = Γ ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℝ) := by
    rw [← mul_kronecker_mul, hΓ_idem, nonsing_inv_mul Pξ hdet]
  have hHerm : (Γ ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℝ)).IsHermitian := by
    rw [IsHermitian, conjTranspose_eq_transpose_of_trivial, transpose_kronecker, hΓ_symm,
      transpose_one]
  refine ⟨?_, ?_, hAG ▸ hHerm, hGA ▸ hHerm⟩
  · rw [hAG, ← mul_kronecker_mul, hΓ_idem, Matrix.one_mul]
  · rw [hGA, ← mul_kronecker_mul, hΓ_idem, Matrix.one_mul]

private lemma sub_kronecker_eq {m n p q : Type*} (A B : Matrix m n ℝ) (C : Matrix p q ℝ) :
    (A - B) ⊗ₖ C = A ⊗ₖ C - B ⊗ₖ C := by
  ext ⟨i, k⟩ ⟨j, l⟩; simp [sub_mul]

/-- For an orthogonal projector `Γ` and unit `Pξ`, `constrainedMLEErrorCov Γ Pξ = (1 - Γ) ⊗ Pξ`. -/
theorem constrainedMLEErrorCov_eq_sub_kronecker {n T : ℕ} {Γ : Matrix (Fin T) (Fin T) ℝ}
    {Pξ : Matrix (Fin n) (Fin n) ℝ} (hΓ_symm : Γᵀ = Γ) (hΓ_idem : Γ * Γ = Γ) (hPξ : IsUnit Pξ) :
    constrainedMLEErrorCov Γ Pξ = (1 - Γ) ⊗ₖ Pξ := by
  have hR : Pξ * Pξ⁻¹ = 1 := mul_nonsing_inv Pξ ((isUnit_iff_isUnit_det Pξ).mp hPξ)
  have hJIJ : constraintJacobian n Γ * fimInvMatrix Pξ * (constraintJacobian n Γ)ᵀ = Γ ⊗ₖ Pξ := by
    rw [constraintJacobian_mul_fimInvMatrix_mul_transpose, hΓ_symm, hΓ_idem]
  rw [constrainedMLEErrorCov_def, hJIJ, pinv_kronecker_projector hΓ_symm hΓ_idem hPξ,
    fimInvMatrix_def, constraintJacobian_def, transpose_kronecker, hΓ_symm, transpose_one]
  have hsand : ((1 : Matrix (Fin T) (Fin T) ℝ) ⊗ₖ Pξ) * (Γ ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℝ)) *
      (Γ ⊗ₖ Pξ⁻¹) * (Γ ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℝ)) *
      ((1 : Matrix (Fin T) (Fin T) ℝ) ⊗ₖ Pξ) = Γ ⊗ₖ Pξ := by
    simp only [← mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one, hΓ_idem, hR]
  rw [hsand, ← sub_kronecker_eq]

/-- Appendix C error covariance formula:
`constrainedMLEErrorCov D.dataNullProj Pξ = D.dataRowProj ⊗ₖ Pξ`. -/
theorem TrajectoryDataset.constrainedMLEErrorCov_dataNullProj {n m T : ℕ}
    (D : TrajectoryDataset n m T) {Pξ : Matrix (Fin n) (Fin n) ℝ} (hPξ : Pξ.PosDef) :
    constrainedMLEErrorCov D.dataNullProj Pξ = D.dataRowProj ⊗ₖ Pξ := by
  rw [constrainedMLEErrorCov_eq_sub_kronecker D.dataNullProj_transpose D.dataNullProj_mul_self
    hPξ.isUnit, D.dataNullProj_def, D.dataRowProj_def, sub_sub_cancel]

/-- Reduced-Jacobian simplification `constrainedMLEErrorCovReduced V_perp Pξ = (1 - Γ) ⊗ Pξ`. -/
theorem constrainedMLEErrorCovReduced_eq_sub_kronecker {n T p : ℕ}
    {V_perp : Matrix (Fin T) (Fin p) ℝ} {Γ : Matrix (Fin T) (Fin T) ℝ}
    {Pξ : Matrix (Fin n) (Fin n) ℝ}
    (hV_orth : V_perpᵀ * V_perp = 1) (hV_proj : V_perp * V_perpᵀ = Γ) (hPξ : IsUnit Pξ) :
    constrainedMLEErrorCovReduced V_perp Pξ = (1 - Γ) ⊗ₖ Pξ := by
  have hR : Pξ * Pξ⁻¹ = 1 := mul_nonsing_inv Pξ ((isUnit_iff_isUnit_det Pξ).mp hPξ)
  have hJr : (V_perpᵀ ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℝ)) * fimInvMatrix Pξ *
      (V_perpᵀ ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℝ))ᵀ = (1 : Matrix (Fin p) (Fin p) ℝ) ⊗ₖ Pξ := by
    rw [fimInvMatrix_def, transpose_kronecker, transpose_transpose, transpose_one,
      ← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.mul_one, hV_orth, Matrix.one_mul,
      Matrix.mul_one]
  have hInv : ((1 : Matrix (Fin p) (Fin p) ℝ) ⊗ₖ Pξ)⁻¹ = (1 : Matrix (Fin p) (Fin p) ℝ) ⊗ₖ Pξ⁻¹ :=
    inv_eq_right_inv (fimInvMatrix_mul_fimMatrix hPξ)
  rw [constrainedMLEErrorCovReduced_def]; dsimp only
  rw [hJr, hInv, fimInvMatrix_def, transpose_kronecker, transpose_transpose, transpose_one]
  have hsand : ((1 : Matrix (Fin T) (Fin T) ℝ) ⊗ₖ Pξ) * (V_perp ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℝ)) *
      ((1 : Matrix (Fin p) (Fin p) ℝ) ⊗ₖ Pξ⁻¹) * (V_perpᵀ ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℝ)) *
      ((1 : Matrix (Fin T) (Fin T) ℝ) ⊗ₖ Pξ) = Γ ⊗ₖ Pξ := by
    simp only [← mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one, hV_proj, hR]
  rw [hsand, ← sub_kronecker_eq]

/-- Equivalence of reduced-Jacobian and pseudoinverse error covariances (`\eqref{eq:1019-1020}`).
-/
theorem TrajectoryDataset.constrainedMLEErrorCovReduced_eq_dataRowProj_kronecker {n m T p : ℕ}
    (D : TrajectoryDataset n m T) {V_perp : Matrix (Fin T) (Fin p) ℝ}
    {Pξ : Matrix (Fin n) (Fin n) ℝ}
    (hV_orth : V_perpᵀ * V_perp = 1) (hV_proj : V_perp * V_perpᵀ = D.dataNullProj)
    (hPξ : Pξ.PosDef) :
    constrainedMLEErrorCovReduced V_perp Pξ = D.dataRowProj ⊗ₖ Pξ ∧
      constrainedMLEErrorCovReduced V_perp Pξ = constrainedMLEErrorCov D.dataNullProj Pξ := by
  have h1 := constrainedMLEErrorCovReduced_eq_sub_kronecker hV_orth hV_proj hPξ.isUnit
  rw [D.dataNullProj_def, ← D.dataRowProj_def, sub_sub_cancel] at h1
  exact ⟨h1, h1.trans (D.constrainedMLEErrorCov_dataNullProj hPξ).symm⟩

/-- Under `D.HasPEData`, orthonormal bases `V_r` of `range(D.dataRowProj)` and `V_perp` of
`range(D.dataNullProj)` exist with dimensions `m + n` and `T - (m + n)`. -/
theorem TrajectoryDataset.exists_orthonormal_row_and_null_bases {n m T : ℕ}
    {D : TrajectoryDataset n m T} (hPE : D.HasPEData) :
    ∃ (V_r : Matrix (Fin T) (Fin (m + n)) ℝ)
      (V_perp : Matrix (Fin T) (Fin (T - (m + n))) ℝ),
      V_rᵀ * V_r = 1 ∧ V_r * V_rᵀ = D.dataRowProj ∧
      V_perpᵀ * V_perp = 1 ∧ V_perp * V_perpᵀ = D.dataNullProj ∧ V_rᵀ * V_perp = 0 := by
  have hrankT : D.Smatᵀ.rank = m + n := by rw [rank_transpose, hPE]
  have hm_le_T : m + n ≤ Fintype.card (Fin T) := hPE ▸ D.Smat.rank_le_card_width
  obtain ⟨V_r, hVr_top⟩ := Matrix.exists_isTopLeftSingularBasis D.Smatᵀ hm_le_T
  obtain ⟨hVr_orth', hVr_span⟩ :=
    (Matrix.isTopLeftSingularBasis_iff_of_rank_eq hrankT V_r).mp hVr_top
  have hVr_orth : V_rᵀ * V_r = 1 := Matrix.isOrthonormalCols_iff.mp hVr_orth'
  have hS_mul : D.Smat * (V_r * V_rᵀ) = D.Smat := by
    simpa only [transpose_mul, transpose_transpose, Matrix.mul_assoc] using
      congrArg Matrix.transpose hVr_span
  let P₁ : Matrix (Fin T) (Fin T) ℝ := V_r * V_rᵀ
  let P₂ : Matrix (Fin T) (Fin T) ℝ := D.dataRowProj
  have hP₁_symm : P₁ᵀ = P₁ := by simp [P₁, transpose_mul]
  have hP₁_idem : P₁ * P₁ = P₁ := by
    calc P₁ * P₁ = V_r * (V_rᵀ * V_r) * V_rᵀ := by simp only [P₁, Matrix.mul_assoc]
      _ = P₁ := by rw [hVr_orth, Matrix.mul_one]
  have hP₂P₁ : P₂ * P₁ = P₂ := by
    change D.Smat.pinv * D.Smat * (V_r * V_rᵀ) = P₂
    rw [Matrix.mul_assoc, hS_mul]; rfl
  have hP₁P₂ : P₁ * P₂ = P₂ := by
    simpa only [P₂, transpose_mul, hP₁_symm, D.dataRowProj_transpose] using
      congrArg Matrix.transpose hP₂P₁
  have hdiff_symm : (P₁ - P₂)ᵀ = P₁ - P₂ := by
    rw [transpose_sub, hP₁_symm, D.dataRowProj_transpose]
  have hdiff_idem : (P₁ - P₂) * (P₁ - P₂) = P₁ - P₂ := by
    rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, hP₁_idem, hP₁P₂, hP₂P₁,
      D.dataRowProj_mul_self, sub_self, sub_zero]
  have htr₁ : P₁.trace = (m + n : ℝ) := by
    rw [show P₁ = V_r * V_rᵀ from rfl, trace_mul_comm, hVr_orth, trace_one, Fintype.card_fin,
      Nat.cast_add]
  have htr₂ : P₂.trace = (m + n : ℝ) := by
    rw [show P₂ = D.Smat.pinv * D.Smat from rfl, trace_mul_comm, hPE.Smat_mul_pinv, trace_one,
      Fintype.card_sum, Fintype.card_fin, Fintype.card_fin, Nat.cast_add]
  have hnorm_sq : ‖P₁ - P₂‖ ^ 2 = 0 := by
    rw [← real_inner_self_eq_norm_sq, frobenius_inner_eq_trace_conjTranspose_mul,
      conjTranspose_eq_transpose_of_trivial, hdiff_symm, hdiff_idem, trace_sub, htr₁, htr₂,
      sub_self]
  have hP_eq : V_r * V_rᵀ = D.dataRowProj :=
    sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm_sq))
  obtain ⟨V_perp, hVp_orth', hVp_cross, hVp_sum⟩ := Matrix.exists_isOrthonormalCols_compl hVr_orth'
  refine ⟨V_r, V_perp, hVr_orth, hP_eq, Matrix.isOrthonormalCols_iff.mp hVp_orth', ?_, hVp_cross⟩
  rw [D.dataNullProj_def, ← D.dataRowProj_def, ← hP_eq, ← hVp_sum, add_sub_cancel_left]

/-- Exact finite-sample realization error identity `D.noiseEstError = D.Ξ0T * D.dataRowProj`
(`\eqref{eq:exact_estimation_error_matrix}`). -/
theorem TrajectoryDataset.IsRealizationOf.noiseEstError_eq_mul_dataRowProj {n m T : ℕ}
    {D : TrajectoryDataset n m T} {A : Matrix (Fin n) (Fin n) ℝ}
    {B : Matrix (Fin n) (Fin m) ℝ} (h : D.IsRealizationOf A B) :
    D.noiseEstError = D.Ξ0T * D.dataRowProj := by
  have hnull : D.X1T * D.dataNullProj = D.Ξ0T * D.dataNullProj :=
    sub_eq_zero.mp (by simpa only [Matrix.sub_mul] using h.X1T_sub_Ξ0T_mul_dataNullProj)
  calc D.noiseEstError
      = D.Ξ0T * (1 : Matrix (Fin T) (Fin T) ℝ) - D.Ξ0T * D.dataNullProj := by
        rw [D.noiseEstError_def, D.mleNoiseEst_def, Matrix.mul_one, hnull]
    _ = D.Ξ0T * D.dataRowProj := by
        rw [← Matrix.mul_sub, D.dataNullProj_def, D.dataRowProj_def, sub_sub_cancel]

private lemma posSemidef_kronecker {m n : Type*} [Finite m] [Finite n]
    {A : Matrix m m ℝ} {B : Matrix n n ℝ}
    (hA : A.PosSemidef) (hB : B.PosSemidef) : (A ⊗ₖ B).PosSemidef := by
  classical
  let _ := Fintype.ofFinite m
  let _ := Fintype.ofFinite n
  have hfac : A ⊗ₖ B = (CFC.sqrt A ⊗ₖ CFC.sqrt B) * (CFC.sqrt A ⊗ₖ CFC.sqrt B)ᴴ := by
    rw [conjTranspose_eq_transpose_of_trivial, transpose_kronecker, ← mul_kronecker_mul,
      hA.sqrt_mul_transpose_sqrt, hB.sqrt_mul_transpose_sqrt]
  rw [hfac]; exact posSemidef_self_mul_conjTranspose _

/-- Distributional law of the projected noise error (`\label{lem:error_estimate_distribution}` and
Appendix F `\eqref{eq:2541}`). -/
theorem TrajectoryDataset.hasLaw_vec_mul_dataRowProj {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {n m T : ℕ} (D : TrajectoryDataset n m T)
    {Ξ : Ω → Matrix (Fin n) (Fin T) ℝ} {Pξ : Matrix (Fin n) (Fin n) ℝ} (hPξ : Pξ.PosSemidef)
    (hlaw : HasLaw (fun ω ↦ WithLp.toLp 2 (Ξ ω).vec)
      (multivariateGaussian 0 ((1 : Matrix (Fin T) (Fin T) ℝ) ⊗ₖ Pξ)) P) :
    HasLaw (fun ω ↦ WithLp.toLp 2 (Ξ ω * D.dataRowProj).vec)
      (multivariateGaussian 0 (D.dataRowProj ⊗ₖ Pξ)) P := by
  let L : Matrix (Fin T × Fin n) (Fin T × Fin n) ℝ :=
    D.dataRowProj ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℝ)
  have hmap := TauCeti.Probability.map_affine_multivariateGaussian
    (0 : EuclideanSpace ℝ (Fin T × Fin n)) (posSemidef_kronecker PosSemidef.one hPξ) L 0
  have hcov : L * ((1 : Matrix (Fin T) (Fin T) ℝ) ⊗ₖ Pξ) * Lᵀ = D.dataRowProj ⊗ₖ Pξ := by
    dsimp only [L]
    rw [transpose_kronecker, D.dataRowProj_transpose, transpose_one, ← mul_kronecker_mul,
      ← mul_kronecker_mul, Matrix.mul_one, D.dataRowProj_mul_self, Matrix.one_mul, Matrix.mul_one]
  simp only [add_zero, map_zero, hcov] at hmap
  have hL : HasLaw (fun x : EuclideanSpace ℝ (Fin T × Fin n) ↦ L.toEuclideanLin x)
      (multivariateGaussian 0 (D.dataRowProj ⊗ₖ Pξ))
      (multivariateGaussian 0 ((1 : Matrix (Fin T) (Fin T) ℝ) ⊗ₖ Pξ)) :=
    ⟨L.toEuclideanLin.toContinuousLinearMap.continuous.measurable.aemeasurable, hmap⟩
  have hcomp := hL.comp hlaw
  refine hcomp.congr ?_
  filter_upwards with ω
  apply WithLp.ofLp_injective 2
  change (Ξ ω * D.dataRowProj).vec = L *ᵥ (Ξ ω).vec
  dsimp only [L]
  rw [kronecker_mulVec_vec, D.dataRowProj_transpose, Matrix.one_mul]

/-- For `hPξ : Pξ.PosDef`, `vec(Ξ * D.dataRowProj)` has Gaussian law with covariance
`constrainedMLEErrorCov D.dataNullProj Pξ`. -/
theorem TrajectoryDataset.hasLaw_vec_mul_dataRowProj_constrainedMLEErrorCov
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {n m T : ℕ}
    (D : TrajectoryDataset n m T) {Ξ : Ω → Matrix (Fin n) (Fin T) ℝ}
    {Pξ : Matrix (Fin n) (Fin n) ℝ} (hPξ : Pξ.PosDef)
    (hlaw : HasLaw (fun ω ↦ WithLp.toLp 2 (Ξ ω).vec)
      (multivariateGaussian 0 ((1 : Matrix (Fin T) (Fin T) ℝ) ⊗ₖ Pξ)) P) :
    HasLaw (fun ω ↦ WithLp.toLp 2 (Ξ ω * D.dataRowProj).vec)
      (multivariateGaussian 0 (constrainedMLEErrorCov D.dataNullProj Pξ)) P := by
  rw [D.constrainedMLEErrorCov_dataNullProj hPξ]
  exact D.hasLaw_vec_mul_dataRowProj hPξ.posSemidef hlaw

/-! ### 2. Appendix E: Minimum Nonzero Eigenvalue and Spectral Regularization Limit -/

/-- Minimum eigenvalue of a symmetric matrix `M : Matrix ι ι ℝ` on a nonempty finite index type. -/
noncomputable def minEigenvalue {ι : Type*} [Fintype ι] (M : Matrix ι ι ℝ) : ℝ := by
  classical
  exact if h : M.IsHermitian ∧ Nonempty ι then
    let _ := h.2
    h.1.minEigenvalue
  else 0

theorem minEigenvalue_def {ι : Type*} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℝ)
    [Decidable (M.IsHermitian ∧ Nonempty ι)] :
    minEigenvalue M =
      if h : M.IsHermitian ∧ Nonempty ι then
        let _ := h.2
        h.1.minEigenvalue
      else 0 := by
  unfold minEigenvalue
  split_ifs with h
  · dsimp; congr!
  · rfl

/-- Maximum eigenvalue of a symmetric matrix `M : Matrix ι ι ℝ` on a nonempty finite index type. -/
noncomputable def maxEigenvalue {ι : Type*} [Fintype ι] (M : Matrix ι ι ℝ) : ℝ := by
  classical
  exact if h : M.IsHermitian ∧ Nonempty ι then
    let _ := h.2
    h.1.maxEigenvalue
  else 0

theorem maxEigenvalue_def {ι : Type*} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℝ)
    [Decidable (M.IsHermitian ∧ Nonempty ι)] :
    maxEigenvalue M =
      if h : M.IsHermitian ∧ Nonempty ι then
        let _ := h.2
        h.1.maxEigenvalue
      else 0 := by
  unfold maxEigenvalue
  split_ifs with h
  · dsimp; congr!
  · rfl

/-- Minimum strictly positive eigenvalue `λ_min⁺(M) = sInf {μ ∈ range(eigenvalues M) | 0 < μ}`. -/
noncomputable def minPosEigenvalue {ι : Type*} [Fintype ι] (M : Matrix ι ι ℝ) : ℝ := by
  classical
  exact if h : M.IsHermitian then sInf {μ ∈ Set.range h.eigenvalues | 0 < μ} else 0

theorem minPosEigenvalue_def {ι : Type*} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℝ)
    [Decidable M.IsHermitian] :
    minPosEigenvalue M =
      if h : M.IsHermitian then sInf {μ ∈ Set.range h.eigenvalues | 0 < μ} else 0 := by
  unfold minPosEigenvalue
  congr!

theorem minEigenvalue_eq_isHermitian {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {M : Matrix ι ι ℝ} (hM : M.IsHermitian) : minEigenvalue M = hM.minEigenvalue := by
  classical
  rw [minEigenvalue_def, dite_eq_left_of_eq_true (eq_true ⟨hM, ‹Nonempty ι›⟩)]

theorem maxEigenvalue_eq_isHermitian {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {M : Matrix ι ι ℝ} (hM : M.IsHermitian) : maxEigenvalue M = hM.maxEigenvalue := by
  classical
  rw [maxEigenvalue_def, dite_eq_left_of_eq_true (eq_true ⟨hM, ‹Nonempty ι›⟩)]

theorem minPosEigenvalue_eq_isHermitian {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℝ} (hM : M.IsHermitian) :
    minPosEigenvalue M = sInf {μ ∈ Set.range hM.eigenvalues | 0 < μ} := by
  classical
  rw [minPosEigenvalue_def, dite_eq_left_of_eq_true (eq_true hM)]

/-- Moore–Penrose pseudoinverse `(E * diagonal d * Eᵀ).pinv = E * diagonal d⁻¹ * Eᵀ` whenever
`Eᵀ * E = 1`. -/
theorem pinv_orthonormal_diagonal {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    {E : Matrix ι κ ℝ} (d : κ → ℝ) (hE : Eᵀ * E = 1) :
    (E * Matrix.diagonal d * Eᵀ).pinv = E * Matrix.diagonal (fun i ↦ (d i)⁻¹) * Eᵀ := by
  classical
  refine pinv_eq_iff_isMoorePenroseInverse.mpr ?_
  have hAG : (E * Matrix.diagonal d * Eᵀ) * (E * Matrix.diagonal (fun i ↦ (d i)⁻¹) * Eᵀ) =
      E * Matrix.diagonal (fun i ↦ d i * (d i)⁻¹) * Eᵀ := by
    calc (E * Matrix.diagonal d * Eᵀ) * (E * Matrix.diagonal (fun i ↦ (d i)⁻¹) * Eᵀ)
        = E * Matrix.diagonal d * (Eᵀ * E) * Matrix.diagonal (fun i ↦ (d i)⁻¹) * Eᵀ := by
          simp only [Matrix.mul_assoc]
      _ = E * Matrix.diagonal (fun i ↦ d i * (d i)⁻¹) * Eᵀ := by
          rw [hE, Matrix.mul_one]; simp only [Matrix.mul_assoc]
          rw [← Matrix.mul_assoc (Matrix.diagonal d), diagonal_mul_diagonal]
  have hGA : (E * Matrix.diagonal (fun i ↦ (d i)⁻¹) * Eᵀ) * (E * Matrix.diagonal d * Eᵀ) =
      E * Matrix.diagonal (fun i ↦ (d i)⁻¹ * d i) * Eᵀ := by
    calc (E * Matrix.diagonal (fun i ↦ (d i)⁻¹) * Eᵀ) * (E * Matrix.diagonal d * Eᵀ)
        = E * Matrix.diagonal (fun i ↦ (d i)⁻¹) * (Eᵀ * E) * Matrix.diagonal d * Eᵀ := by
          simp only [Matrix.mul_assoc]
      _ = E * Matrix.diagonal (fun i ↦ (d i)⁻¹ * d i) * Eᵀ := by
          rw [hE, Matrix.mul_one]; simp only [Matrix.mul_assoc]
          rw [← Matrix.mul_assoc (Matrix.diagonal _), diagonal_mul_diagonal]
  have hHerm : ∀ f : κ → ℝ, (E * Matrix.diagonal f * Eᵀ).IsHermitian := fun f ↦ by
    rw [IsHermitian, conjTranspose_eq_transpose_of_trivial, transpose_mul, transpose_mul,
      transpose_transpose, diagonal_transpose, Matrix.mul_assoc]
  refine ⟨?_, ?_, hAG ▸ hHerm _, hGA ▸ hHerm _⟩
  · rw [hAG]
    calc (E * Matrix.diagonal (fun i ↦ d i * (d i)⁻¹) * Eᵀ) * (E * Matrix.diagonal d * Eᵀ)
        = E * (Matrix.diagonal (fun i ↦ d i * (d i)⁻¹) * Matrix.diagonal d) * Eᵀ := by
          simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc Eᵀ E, hE, Matrix.one_mul]
      _ = E * Matrix.diagonal d * Eᵀ := by
          rw [diagonal_mul_diagonal]
          apply congrArg (fun f : κ → ℝ ↦ E * Matrix.diagonal f * Eᵀ)
          ext j; by_cases h0 : d j = 0 <;> simp [h0]
  · rw [hGA]
    calc (E * Matrix.diagonal (fun i ↦ (d i)⁻¹ * d i) * Eᵀ) *
          (E * Matrix.diagonal (fun i ↦ (d i)⁻¹) * Eᵀ)
        = E * (Matrix.diagonal (fun i ↦ (d i)⁻¹ * d i) *
            Matrix.diagonal (fun i ↦ (d i)⁻¹)) * Eᵀ := by
          simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc Eᵀ E, hE, Matrix.one_mul]
      _ = E * Matrix.diagonal (fun i ↦ (d i)⁻¹) * Eᵀ := by
          rw [diagonal_mul_diagonal]
          apply congrArg (fun f : κ → ℝ ↦ E * Matrix.diagonal f * Eᵀ)
          ext j; by_cases h0 : d j = 0 <;> simp [h0]

/-- Orthonormal-column positive-eigenvalue factorization `S = E * diagonal d * Eᵀ` of any
positive-semidefinite matrix `S : Matrix ι ι ℝ`. -/
theorem exists_orthonormal_pos_eigenvalues {ι : Type*} [Fintype ι] {S : Matrix ι ι ℝ}
    (hS : S.PosSemidef) :
    ∃ (E : Matrix ι (Fin S.rank) ℝ) (d : Fin S.rank → ℝ),
      Eᵀ * E = 1 ∧ (∀ i : Fin S.rank, 0 < d i) ∧ S = E * Matrix.diagonal d * Eᵀ := by
  classical
  have hr_le : S.rank ≤ Fintype.card ι := S.rank_le_card_width
  have hT := isSymmetric_toEuclideanLin_iff.mpr hS.isHermitian
  set w := hT.eigenvectorBasis finrank_euclideanSpace
  let E : Matrix ι (Fin S.rank) ℝ :=
    Matrix.of fun row (col : Fin S.rank) ↦ (w (Fin.castLE hr_le col)).ofLp row
  let d : Fin S.rank → ℝ := fun col ↦ hS.isHermitian.eigenvalues₀ (Fin.castLE hr_le col)
  have hE_orth : Eᵀ * E = 1 := by
    ext i j
    have hinner : (Eᵀ * E) i j = ⟪w (Fin.castLE hr_le i), w (Fin.castLE hr_le j)⟫_ℝ := by
      simp [E, Matrix.mul_apply, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, mul_comm]
    rw [hinner, orthonormal_iff_ite.mp w.orthonormal, Matrix.one_apply]
    simp [Fin.ext_iff]
  have hd_pos : ∀ i : Fin S.rank, 0 < d i := fun i ↦ by
    refine lt_of_le_of_ne (hS.eigenvalues₀_nonneg (Fin.castLE hr_le i)) fun hzero ↦ ?_
    have hzero_above : ∀ k : Fin (Fintype.card ι), i.1 ≤ k.1 →
        hS.isHermitian.eigenvalues₀ k = 0 := fun k hk ↦
      le_antisymm ((hS.isHermitian.eigenvalues₀_antitone hk).trans hzero.symm.le)
        (hS.eigenvalues₀_nonneg k)
    have hsub :
        (Finset.univ.filter fun k : Fin (Fintype.card ι) ↦ hS.isHermitian.eigenvalues₀ k ≠ 0) ⊆
          Finset.univ.filter (fun k : Fin (Fintype.card ι) ↦ k.1 < i.1) := fun k hk ↦ by
      rw [Finset.mem_filter] at hk ⊢
      exact ⟨Finset.mem_univ k, by by_contra hnot; exact hk.2 (hzero_above k (not_lt.mp hnot))⟩
    have hcard_nz :
        (Finset.univ.filter fun k : Fin (Fintype.card ι) ↦
            hS.isHermitian.eigenvalues₀ k ≠ 0).card = S.rank := by
      rw [hS.isHermitian.rank_eq_card_non_zero_eigenvalues₀, Fintype.card_subtype]
    have hcard_lt : (Finset.univ.filter fun k : Fin (Fintype.card ι) ↦ k.1 < i.1).card ≤ i.1 := by
      calc (Finset.univ.filter fun k : Fin (Fintype.card ι) ↦ k.1 < i.1).card
          = ((Finset.univ.filter fun k : Fin (Fintype.card ι) ↦ k.1 < i.1).image Fin.val).card :=
            (Finset.card_image_of_injective _ Fin.val_injective).symm
        _ ≤ (Finset.range i.1).card := Finset.card_le_card fun m hm ↦ by
            rcases Finset.mem_image.mp hm with ⟨k, hk, rfl⟩
            exact Finset.mem_range.mpr (Finset.mem_filter.mp hk).2
        _ = i.1 := Finset.card_range i.1
    have hle := (Finset.card_le_card hsub).trans hcard_lt
    rw [hcard_nz] at hle
    exact (lt_irrefl i.1) (i.2.trans_le hle)
  refine ⟨E, d, hE_orth, hd_pos, ?_⟩
  apply Matrix.toEuclideanLin.injective; apply LinearMap.ext; intro x; apply ext_inner_left ℝ
  intro y
  have hLHS : ⟪y, S.toEuclideanLin x⟫_ℝ =
      ∑ k : Fin (Fintype.card ι), hS.isHermitian.eigenvalues₀ k * ⟪y, w k⟫_ℝ * ⟪w k, x⟫_ℝ := by
    conv_lhs => rw [← w.sum_repr' x, map_sum, inner_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [map_smul, hT.apply_eigenvectorBasis finrank_euclideanSpace k, smul_smul, inner_smul_right]
    change ⟪w k, x⟫_ℝ * hS.isHermitian.eigenvalues₀ k * ⟪y, w k⟫_ℝ = _
    ring
  have hsplit :
      ∑ k : Fin (Fintype.card ι), hS.isHermitian.eigenvalues₀ k * ⟪y, w k⟫_ℝ * ⟪w k, x⟫_ℝ =
        ∑ i : Fin S.rank, d i * ⟪y, w (Fin.castLE hr_le i)⟫_ℝ * ⟪w (Fin.castLE hr_le i), x⟫_ℝ := by
    let s : Finset (Fin (Fintype.card ι)) := Finset.univ.image (Fin.castLE hr_le)
    have himg : ∑ k ∈ s, hS.isHermitian.eigenvalues₀ k * ⟪y, w k⟫_ℝ * ⟪w k, x⟫_ℝ =
        ∑ i : Fin S.rank,
          d i * ⟪y, w (Fin.castLE hr_le i)⟫_ℝ * ⟪w (Fin.castLE hr_le i), x⟫_ℝ := by
      refine Finset.sum_image fun i₁ _ i₂ _ h ↦ ?_
      exact Fin.ext (by simpa using congrArg Fin.val h)
    rw [← himg]
    refine (Finset.sum_subset (Finset.subset_univ s) fun k _ hk ↦ ?_).symm
    have hge : S.rank ≤ k.1 := by
      by_contra hnot
      exact hk (Finset.mem_image.mpr ⟨⟨k.1, not_le.mp hnot⟩, Finset.mem_univ _, rfl⟩)
    simp [hS.eigenvalues₀_eq_zero_of_rank_le le_rfl k hge]
  have hRHS : ⟪y, (E * Matrix.diagonal d * Eᵀ).toEuclideanLin x⟫_ℝ =
      ∑ i : Fin S.rank, d i * ⟪y, w (Fin.castLE hr_le i)⟫_ℝ * ⟪w (Fin.castLE hr_le i), x⟫_ℝ := by
    have hEx : ∀ z : EuclideanSpace ℝ ι, ∀ i : Fin S.rank,
        (Eᵀ *ᵥ z.ofLp) i = ⟪w (Fin.castLE hr_le i), z⟫_ℝ := fun z i ↦ by
      simp [E, Matrix.mulVec, dotProduct, EuclideanSpace.inner_eq_star_dotProduct, mul_comm]
    have hEy : ∀ z : EuclideanSpace ℝ ι, ∀ i : Fin S.rank,
        (z.ofLp ᵥ* E) i = ⟪w (Fin.castLE hr_le i), z⟫_ℝ := fun z i ↦ by
      simp [E, Matrix.vecMul, dotProduct, EuclideanSpace.inner_eq_star_dotProduct]
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]
    change y.ofLp ⬝ᵥ ((E * Matrix.diagonal d * Eᵀ) *ᵥ x.ofLp) = _
    rw [Matrix.mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, dotProduct]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [mulVec_diagonal, hEy y i, hEx x i, real_inner_comm (w (Fin.castLE hr_le i)) y]; ring
  rw [hLHS, hsplit, hRHS]

private lemma exists_orthogonal_eigenvectors {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : A.IsHermitian) :
    ∃ U : Matrix ι ι ℝ, U * Uᵀ = 1 ∧ Uᵀ * U = 1 ∧
      A = U * Matrix.diagonal hA.eigenvalues * Uᵀ := by
  let U : Matrix ι ι ℝ := Matrix.of fun i j ↦ (hA.eigenvectorBasis j).ofLp i
  have hU₂ : Uᵀ * U = 1 := by
    ext i j
    have hinner : (Uᵀ * U) i j = ⟪hA.eigenvectorBasis i, hA.eigenvectorBasis j⟫_ℝ := by
      simp [U, Matrix.mul_apply, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, mul_comm]
    rw [hinner, orthonormal_iff_ite.mp hA.eigenvectorBasis.orthonormal, Matrix.one_apply]
  have hU₁ : U * Uᵀ = 1 := mul_eq_one_comm.mpr hU₂
  refine ⟨U, hU₁, hU₂, ?_⟩
  apply Matrix.toEuclideanLin.injective
  refine hA.eigenvectorBasis.toBasis.ext fun j ↦ ?_
  apply WithLp.ofLp_injective 2
  have hUj : Uᵀ *ᵥ (hA.eigenvectorBasis j).ofLp = Pi.single j 1 := by
    ext i
    have h1 : (Uᵀ *ᵥ (hA.eigenvectorBasis j).ofLp) i = (Uᵀ * U) i j := by
      simp [U, Matrix.mul_apply, Matrix.mulVec, dotProduct]
    rw [h1, hU₂, Matrix.one_apply, Pi.single_apply, eq_comm]
  change A *ᵥ (hA.eigenvectorBasis j).ofLp =
    (U * Matrix.diagonal hA.eigenvalues * Uᵀ) *ᵥ (hA.eigenvectorBasis j).ofLp
  rw [hA.mulVec_eigenvectorBasis j, Matrix.mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec, hUj]
  ext i; simp [U, Matrix.mulVec, mul_comm]

private lemma range_eigenvalues_orthogonal_diagonal {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A U : Matrix ι ι ℝ} {μ : ι → ℝ} (hA : A.IsHermitian)
    (hU₁ : U * Uᵀ = 1) (hU₂ : Uᵀ * U = 1) (hA_eq : A = U * Matrix.diagonal μ * Uᵀ) :
    Set.range hA.eigenvalues = Set.range μ := by
  have hcol_eig : ∀ j : ι, A *ᵥ (fun i ↦ U i j) = μ j • (fun i ↦ U i j) := fun j ↦ by
    have hUj : (fun i ↦ U i j) = U *ᵥ Pi.single j 1 := by ext i; simp [Matrix.mulVec]
    rw [hUj, hA_eq, Matrix.mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec,
      mulVec_mulVec _ Uᵀ U, hU₂, one_mulVec]
    ext i; simp [Matrix.mulVec, mul_comm]
  have hcol_norm : ∀ j : ι, (fun i ↦ U i j) ⬝ᵥ (fun i ↦ U i j) = 1 := fun j ↦ by
    simpa [Matrix.mul_apply, dotProduct] using congrArg (fun M ↦ M j j) hU₂
  ext c; constructor
  · rintro ⟨k, rfl⟩
    let bk := hA.eigenvectorBasis k
    have hbk_eig : A *ᵥ bk.ofLp = hA.eigenvalues k • bk.ofLp := hA.mulVec_eigenvectorBasis k
    have hUt_ne : Uᵀ *ᵥ bk.ofLp ≠ 0 := fun h0 ↦ by
      have hb0 : bk = 0 := WithLp.ofLp_injective 2 (by
        calc bk.ofLp = (U * Uᵀ) *ᵥ bk.ofLp := by rw [hU₁, one_mulVec]
          _ = U *ᵥ (Uᵀ *ᵥ bk.ofLp) := (mulVec_mulVec _ _ _).symm
          _ = 0 := by rw [h0, mulVec_zero])
      have h1 := hA.eigenvectorBasis.orthonormal.1 k
      rw [show hA.eigenvectorBasis k = 0 from hb0, norm_zero] at h1
      exact zero_ne_one h1
    obtain ⟨j, hj⟩ := Function.ne_iff.mp hUt_ne
    refine ⟨j, mul_right_cancel₀ hj ?_⟩
    have hsymm : Aᵀ = A := by simpa [conjTranspose_eq_transpose_of_trivial] using hA.eq
    calc μ j * ((Uᵀ *ᵥ bk.ofLp) j)
        = (μ j • (fun i ↦ U i j)) ⬝ᵥ bk.ofLp := by
          rw [smul_dotProduct, smul_eq_mul]; simp [Matrix.mulVec, dotProduct]
      _ = (A *ᵥ (fun i ↦ U i j)) ⬝ᵥ bk.ofLp := by rw [hcol_eig j]
      _ = (fun i ↦ U i j) ⬝ᵥ (A *ᵥ bk.ofLp) := by
          calc (A *ᵥ (fun i ↦ U i j)) ⬝ᵥ bk.ofLp
              = ((fun i ↦ U i j) ᵥ* Aᵀ) ⬝ᵥ bk.ofLp := by rw [vecMul_transpose]
            _ = (fun i ↦ U i j) ⬝ᵥ (A *ᵥ bk.ofLp) := by rw [hsymm, dotProduct_mulVec]
      _ = hA.eigenvalues k * ((Uᵀ *ᵥ bk.ofLp) j) := by
          rw [hbk_eig, dotProduct_smul, smul_eq_mul]; simp [Matrix.mulVec, dotProduct]
  · rintro ⟨j, rfl⟩
    let uj : EuclideanSpace ℝ ι := WithLp.toLp 2 (fun i ↦ U i j)
    have huj_ne : uj ≠ 0 := fun h0 ↦ by
      have hz : (fun i ↦ U i j) = 0 := congrArg WithLp.ofLp h0
      linarith [hcol_norm j, show (fun i ↦ U i j) ⬝ᵥ (fun i ↦ U i j) = 0 by simp [hz]]
    obtain ⟨k, hk⟩ : ∃ k : ι, ⟪hA.eigenvectorBasis k, uj⟫_ℝ ≠ 0 := by
      by_contra hall; push Not at hall
      exact huj_ne (ext_inner_left ℝ fun x ↦ by
        rw [← hA.eigenvectorBasis.sum_repr' x, sum_inner]; simp [inner_smul_left, hall])
    refine ⟨k, mul_right_cancel₀ hk ?_⟩
    have hsym := (isSymmetric_toEuclideanLin_iff.mpr hA) (hA.eigenvectorBasis k) uj
    have hbk : A.toEuclideanLin (hA.eigenvectorBasis k) =
        hA.eigenvalues k • hA.eigenvectorBasis k :=
      WithLp.ofLp_injective 2 (hA.mulVec_eigenvectorBasis k)
    have hAuj : A.toEuclideanLin uj = μ j • uj := WithLp.ofLp_injective 2 (hcol_eig j)
    calc hA.eigenvalues k * ⟪hA.eigenvectorBasis k, uj⟫_ℝ
        = ⟪hA.eigenvectorBasis k, A.toEuclideanLin uj⟫_ℝ := by
          rw [← hsym, hbk, inner_smul_left, RCLike.conj_to_real]
      _ = μ j * ⟪hA.eigenvectorBasis k, uj⟫_ℝ := by rw [hAuj, inner_smul_right]

/-- For nonzero positive-semidefinite `M`, `minPosEigenvalue M` belongs to the positive spectrum. -/
theorem minPosEigenvalue_mem_pos_spectrum {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℝ} (hM : M.PosSemidef) (hrank : 0 < M.rank) :
    minPosEigenvalue M ∈ {μ ∈ Set.range hM.isHermitian.eigenvalues | 0 < μ} := by
  rw [minPosEigenvalue_eq_isHermitian hM.isHermitian]
  have hfin : {μ ∈ Set.range hM.isHermitian.eigenvalues | 0 < μ}.Finite :=
    (Set.finite_range hM.isHermitian.eigenvalues).subset (Set.sep_subset _ _)
  refine hfin.isClosed.csInf_mem ?_ ⟨0, fun _ h ↦ h.2.le⟩
  have hcard : 0 < Fintype.card {i : Fin (Fintype.card ι) // hM.isHermitian.eigenvalues₀ i ≠ 0} :=
    by rwa [← hM.isHermitian.rank_eq_card_non_zero_eigenvalues₀]
  obtain ⟨⟨i, hi⟩⟩ := Fintype.card_pos_iff.mp hcard
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card ι))
  exact ⟨hM.isHermitian.eigenvalues (e i), ⟨e i, rfl⟩, by
    rw [hM.isHermitian.eigenvalues_apply_equivOfCardEq]
    exact lt_of_le_of_ne (hM.eigenvalues₀_nonneg i) (Ne.symm hi)⟩

/-- Strict positivity `0 < minPosEigenvalue M` for nonzero positive-semidefinite `M`. -/
theorem minPosEigenvalue_pos {ι : Type*} [Fintype ι] {M : Matrix ι ι ℝ}
    (hM : M.PosSemidef) (hrank : 0 < M.rank) : 0 < minPosEigenvalue M := by
  classical exact (minPosEigenvalue_mem_pos_spectrum hM hrank).2

/-- Rayleigh lower bound on `range(M)`: for nonzero positive-semidefinite `M` and
`x ∈ LinearMap.range M.mulVecLin`, `minPosEigenvalue M * (x ⬝ᵥ x) ≤ x ⬝ᵥ (M *ᵥ x)`. -/
theorem minPosEigenvalue_mul_dotProduct_le_of_mem_range {ι : Type*} [Fintype ι]
    {M : Matrix ι ι ℝ} (hM : M.PosSemidef) (hrank : 0 < M.rank)
    {x : ι → ℝ} (hx : x ∈ LinearMap.range M.mulVecLin) :
    minPosEigenvalue M * (x ⬝ᵥ x) ≤ x ⬝ᵥ (M *ᵥ x) := by
  classical
  have _ := hrank
  rcases hx with ⟨y, rfl⟩
  let b := hM.isHermitian.eigenvectorBasis
  let xL : EuclideanSpace ℝ ι := WithLp.toLp 2 (M *ᵥ y)
  let yL : EuclideanSpace ℝ ι := WithLp.toLp 2 y
  have hle_pos : ∀ i : ι, 0 < hM.isHermitian.eigenvalues i →
      minPosEigenvalue M ≤ hM.isHermitian.eigenvalues i := fun i hi ↦ by
    rw [minPosEigenvalue_eq_isHermitian hM.isHermitian]
    exact csInf_le ⟨0, fun _ hμ ↦ hμ.2.le⟩ ⟨⟨i, rfl⟩, hi⟩
  have hnorm_sq : (M *ᵥ y) ⬝ᵥ (M *ᵥ y) = ∑ i : ι, ⟪b i, xL⟫_ℝ ^ 2 := by
    have hxnorm : ‖xL‖ ^ 2 = (M *ᵥ y) ⬝ᵥ (M *ᵥ y) := by
      rw [EuclideanSpace.norm_sq_eq]; simp [xL, dotProduct, Real.norm_eq_abs, sq]
    rw [← hxnorm, ← b.sum_sq_norm_inner_right xL]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [Real.norm_eq_abs, sq_abs]
  have hquad : (M *ᵥ y) ⬝ᵥ (M *ᵥ (M *ᵥ y)) =
      ∑ i : ι, hM.isHermitian.eigenvalues i * ⟪b i, xL⟫_ℝ ^ 2 := by
    rw [← inner_toEuclideanCLM M xL xL]
    change ⟪xL, M.toEuclideanLin xL⟫_ℝ = _
    conv_lhs => rw [← b.sum_repr' xL, map_sum, inner_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hbi : M.toEuclideanLin (b i) = hM.isHermitian.eigenvalues i • b i :=
      WithLp.ofLp_injective 2 (hM.isHermitian.mulVec_eigenvectorBasis i)
    have horth : ⟪∑ j : ι, ⟪b j, xL⟫_ℝ • b j, b i⟫_ℝ = ⟪b i, xL⟫_ℝ := by
      rw [sum_inner]; simp [inner_smul_left, orthonormal_iff_ite.mp b.orthonormal]
    rw [map_smul, hbi, smul_smul, inner_smul_right, horth]; ring
  change minPosEigenvalue M * ((M *ᵥ y) ⬝ᵥ (M *ᵥ y)) ≤ (M *ᵥ y) ⬝ᵥ (M *ᵥ (M *ᵥ y))
  rw [hnorm_sq, hquad, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rcases (hM.eigenvalues_nonneg i).eq_or_lt with h0 | hpos
  · have hperp : ⟪b i, xL⟫_ℝ = 0 := by
      have hsym := (isSymmetric_toEuclideanLin_iff.mpr hM.isHermitian) (b i) yL
      have hbi : M.toEuclideanLin (b i) = 0 :=
        WithLp.ofLp_injective 2 (by simpa [← h0] using hM.isHermitian.mulVec_eigenvectorBasis i)
      change ⟪b i, M.toEuclideanLin yL⟫_ℝ = 0
      rw [← hsym, hbi, inner_zero_left]
    simp [hperp]
  · exact mul_le_mul_of_nonneg_right (hle_pos i hpos) (sq_nonneg _)

/-- For any symmetric matrix `S`, `LinearMap.range S.pinv.mulVecLin = LinearMap.range S.mulVecLin`.
-/
theorem range_pinv_mulVecLin_eq {ι : Type*} [Fintype ι] {S : Matrix ι ι ℝ} (hS : S.IsHermitian) :
    LinearMap.range S.pinv.mulVecLin = LinearMap.range S.mulVecLin := by
  classical
  have hMP := isMoorePenroseInverse_pinv S
  have hcomm : S * S.pinv = S.pinv * S := by
    calc S * S.pinv = (S * S.pinv)ᴴ := hMP.isHermitian_mul_left.eq.symm
      _ = S.pinvᴴ * Sᴴ := conjTranspose_mul S S.pinv
      _ = S.pinv * S := by rw [hS.pinv.eq, hS.eq]
  ext x; constructor
  · rintro ⟨y, rfl⟩; refine ⟨(S.pinv * S.pinv) *ᵥ y, ?_⟩
    change S *ᵥ ((S.pinv * S.pinv) *ᵥ y) = S.pinv *ᵥ y
    rw [mulVec_mulVec, ← Matrix.mul_assoc, hcomm, hMP.isOuterInverse.mul_mul_eq_right]
  · rintro ⟨y, rfl⟩; refine ⟨(S * S) *ᵥ y, ?_⟩
    change S.pinv *ᵥ ((S * S) *ᵥ y) = S *ᵥ y
    rw [mulVec_mulVec, ← Matrix.mul_assoc, ← hcomm, hMP.isInnerInverse.mul_mul_eq_self]

/-- Positive semidefiniteness of `S.pinv` when `S` is positive semidefinite. -/
theorem posSemidef_pinv {ι : Type*} [Fintype ι] {S : Matrix ι ι ℝ}
    (hS : S.PosSemidef) : S.pinv.PosSemidef := by
  classical
  obtain ⟨U, _, hU₂, hS_eq⟩ := exists_orthogonal_eigenvectors hS.isHermitian
  have hpinv : S.pinv = U * diagonal (fun i ↦ (hS.isHermitian.eigenvalues i)⁻¹) * Uᵀ := by
    conv_lhs => rw [hS_eq]
    exact pinv_orthonormal_diagonal _ hU₂
  let B : Matrix ι ι ℝ := U * diagonal (fun i ↦ Real.sqrt (hS.isHermitian.eigenvalues i)⁻¹)
  have hfac : S.pinv = B * Bᴴ := by
    rw [hpinv, conjTranspose_eq_transpose_of_trivial]; dsimp only [B]
    rw [transpose_mul, diagonal_transpose]
    calc U * Matrix.diagonal (fun i ↦ (hS.isHermitian.eigenvalues i)⁻¹) * Uᵀ
        = U * (Matrix.diagonal (fun i ↦ Real.sqrt (hS.isHermitian.eigenvalues i)⁻¹) *
            Matrix.diagonal (fun i ↦ Real.sqrt (hS.isHermitian.eigenvalues i)⁻¹)) * Uᵀ := by
          congr 2; rw [diagonal_mul_diagonal]
          apply congrArg Matrix.diagonal; ext i
          exact (Real.mul_self_sqrt (inv_nonneg.mpr (hS.eigenvalues_nonneg i))).symm
      _ = (U * diagonal (fun i ↦ Real.sqrt (hS.isHermitian.eigenvalues i)⁻¹)) *
            (diagonal (fun i ↦ Real.sqrt (hS.isHermitian.eigenvalues i)⁻¹) * Uᵀ) := by
          simp only [Matrix.mul_assoc]
  rw [hfac]; exact posSemidef_self_mul_conjTranspose B

/-- For positive-semidefinite `S` of positive rank, `0 < maxEigenvalue S`. -/
theorem maxEigenvalue_pos_of_rank_pos {ι : Type*} [Fintype ι] {S : Matrix ι ι ℝ}
    (hS : S.PosSemidef) (hrank : 0 < S.rank) : 0 < maxEigenvalue S := by
  classical
  have : Nonempty ι := Fintype.card_pos_iff.mp (hrank.trans_le S.rank_le_card_width)
  rw [maxEigenvalue_eq_isHermitian hS.isHermitian]
  have hnz : 0 < Fintype.card {i : Fin (Fintype.card ι) // hS.isHermitian.eigenvalues₀ i ≠ 0} := by
    rwa [← hS.isHermitian.rank_eq_card_non_zero_eigenvalues₀]
  obtain ⟨⟨i, hi⟩⟩ := Fintype.card_pos_iff.mp hnz
  exact (lt_of_le_of_ne (hS.eigenvalues₀_nonneg i) (Ne.symm hi)).trans_le
    (hS.isHermitian.eigenvalues₀_le_maxEigenvalue i)

/-- Regularized positive definiteness and exact inverse minimum eigenvalue:
for `hS : S.PosSemidef`, `0 < S.rank`, and `0 < ε`, `(S + ε • 1).PosDef`, `((S + ε • 1)⁻¹).PosDef`,
and `minEigenvalue ((S + ε • 1)⁻¹) = (maxEigenvalue S + ε)⁻¹`. -/
theorem posDef_and_minEigenvalue_reg_inv {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S : Matrix ι ι ℝ} (hS : S.PosSemidef) (hrank : 0 < S.rank) {ε : ℝ} (hε : 0 < ε) :
    (S + ε • (1 : Matrix ι ι ℝ)).PosDef ∧
      ((S + ε • (1 : Matrix ι ι ℝ))⁻¹).PosDef ∧
      minEigenvalue ((S + ε • (1 : Matrix ι ι ℝ))⁻¹) = (maxEigenvalue S + ε)⁻¹ := by
  have : Nonempty ι := Fintype.card_pos_iff.mp (hrank.trans_le S.rank_le_card_width)
  have hReg_eq : S + ε • (1 : Matrix ι ι ℝ) = ε • (1 : Matrix ι ι ℝ) + (1 : ℝ) • S := by
    rw [one_smul, add_comm]
  have hAff : (ε • (1 : Matrix ι ι ℝ) + (1 : ℝ) • S).IsHermitian :=
    hS.isHermitian.smul_one_add_smul_real ε 1
  have hRegH : (S + ε • (1 : Matrix ι ι ℝ)).IsHermitian := hReg_eq ▸ hAff
  have hmin_shift : hRegH.minEigenvalue = ε + hS.isHermitian.minEigenvalue := by
    rw [hRegH.minEigenvalue_congr hReg_eq hAff, IsHermitian.minEigenvalue_def,
      hS.isHermitian.eigenvaluesInc_smul_one_add_real_of_nonneg ε zero_le_one hAff,
      one_mul, IsHermitian.minEigenvalue_def]
  have hmax_shift : hRegH.maxEigenvalue = hS.isHermitian.maxEigenvalue + ε := by
    have hcongr : hRegH.maxEigenvalue = hAff.maxEigenvalue := by
      linarith [hRegH.minEigenvalue_neg, hAff.minEigenvalue_neg,
        IsHermitian.minEigenvalue_congr (congrArg Neg.neg hReg_eq) hRegH.neg hAff.neg]
    rw [hcongr, IsHermitian.maxEigenvalue_eq_eigenvaluesInc_last,
      hS.isHermitian.eigenvaluesInc_smul_one_add_real_of_nonneg ε zero_le_one hAff,
      one_mul, ← IsHermitian.maxEigenvalue_eq_eigenvaluesInc_last, add_comm]
  have hReg_pd : (S + ε • (1 : Matrix ι ι ℝ)).PosDef := by
    rw [hRegH.posDef_iff_minEigenvalue_pos, hmin_shift]
    linarith [hS.isHermitian.posSemidef_iff_minEigenvalue_nonneg.mp hS]
  refine ⟨hReg_pd, hReg_pd.inv, ?_⟩
  rw [minEigenvalue_eq_isHermitian hReg_pd.inv.isHermitian,
    maxEigenvalue_eq_isHermitian hS.isHermitian, hReg_pd.minEigenvalue_inv, hmax_shift]

/-- Lemma `\ref{prop:min_nonzero_eig}` (part 1, `\eqref{eq:limit_min_eig}`): as `ε ↓ 0`,
`minEigenvalue ((S + ε • 1)⁻¹)` converges to `(maxEigenvalue S)⁻¹`. -/
theorem tendsto_minEigenvalue_reg_inv_nhdsWithin_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S : Matrix ι ι ℝ} (hS : S.PosSemidef) (hrank : 0 < S.rank) :
    Tendsto (fun ε : ℝ ↦ minEigenvalue ((S + ε • (1 : Matrix ι ι ℝ))⁻¹))
      (𝓝[>] 0) (𝓝 (maxEigenvalue S)⁻¹) := by
  have hmax_pos : 0 < maxEigenvalue S := maxEigenvalue_pos_of_rank_pos hS hrank
  have hcont : ContinuousAt (fun ε : ℝ ↦ (maxEigenvalue S + ε)⁻¹) 0 :=
    (continuous_const.add continuous_id).continuousAt.inv₀ (by simpa using hmax_pos.ne')
  have hlim : Tendsto (fun ε : ℝ ↦ (maxEigenvalue S + ε)⁻¹) (𝓝 0) (𝓝 (maxEigenvalue S)⁻¹) := by
    simpa [add_zero] using hcont.tendsto
  refine (hlim.mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  exact (posDef_and_minEigenvalue_reg_inv hS hrank hε).2.2.symm

/-- Lemma `\ref{prop:min_nonzero_eig}` (part 2): `(maxEigenvalue S)⁻¹ = minPosEigenvalue S.pinv`. -/
theorem inv_maxEigenvalue_eq_minPosEigenvalue_pinv {ι : Type*} [Fintype ι]
    {S : Matrix ι ι ℝ} (hS : S.PosSemidef) (hrank : 0 < S.rank) :
    (maxEigenvalue S)⁻¹ = minPosEigenvalue S.pinv := by
  classical
  have : Nonempty ι := Fintype.card_pos_iff.mp (hrank.trans_le S.rank_le_card_width)
  obtain ⟨U, hU₁, hU₂, hS_eq⟩ := exists_orthogonal_eigenvectors hS.isHermitian
  let d : ι → ℝ := hS.isHermitian.eigenvalues
  have hpinv_eq : S.pinv = U * diagonal (fun i ↦ (d i)⁻¹) * Uᵀ := by
    conv_lhs => rw [hS_eq]
    exact pinv_orthonormal_diagonal d hU₂
  have hPinvH : S.pinv.IsHermitian := hS.isHermitian.pinv
  have hrange := range_eigenvalues_orthogonal_diagonal hPinvH hU₁ hU₂ hpinv_eq
  rw [maxEigenvalue_eq_isHermitian hS.isHermitian, minPosEigenvalue_eq_isHermitian hPinvH, hrange]
  have hmax_pos : 0 < hS.isHermitian.maxEigenvalue := by
    rw [← maxEigenvalue_eq_isHermitian hS.isHermitian]
    exact maxEigenvalue_pos_of_rank_pos hS hrank
  obtain ⟨i_max, hi_max⟩ := hS.isHermitian.isGreatest_range_eigenvalues_maxEigenvalue.1
  have hleast : IsLeast {μ ∈ Set.range (fun i ↦ (d i)⁻¹) | 0 < μ}
      hS.isHermitian.maxEigenvalue⁻¹ := by
    refine ⟨⟨⟨i_max, by dsimp [d]; rw [hi_max]⟩, inv_pos.mpr hmax_pos⟩, ?_⟩
    rintro μ ⟨⟨i, rfl⟩, hμ_pos⟩
    exact inv_anti₀ (inv_pos.mp hμ_pos) (hS.isHermitian.eigenvalues_le_maxEigenvalue i)
  exact hleast.csInf_eq.symm

/-- Combined Lemma `\ref{prop:min_nonzero_eig}` on `Matrix (Fin q) (Fin q) ℝ`. -/
theorem min_nonzero_eig_limit_and_pinv {q : ℕ} {S : Matrix (Fin q) (Fin q) ℝ}
    (hS : S.PosSemidef) (hrank : 0 < S.rank) :
    Tendsto (fun ε : ℝ ↦ minEigenvalue ((S + ε • (1 : Matrix (Fin q) (Fin q) ℝ))⁻¹))
        (𝓝[>] 0) (𝓝 (maxEigenvalue S)⁻¹) ∧
      (maxEigenvalue S)⁻¹ = minPosEigenvalue S.pinv :=
  ⟨tendsto_minEigenvalue_reg_inv_nhdsWithin_zero hS hrank,
    inv_maxEigenvalue_eq_minPosEigenvalue_pinv hS hrank⟩

/-- For `hPξ : Pξ.PosSemidef` (`0 < n`), `maxEigenvalue Pξ = Matrix.spectralNorm (CFC.sqrt Pξ) ^ 2`.
-/
theorem maxEigenvalue_eq_spectralNorm_sqrt_sq {n : ℕ} (hn : 0 < n)
    {Pξ : Matrix (Fin n) (Fin n) ℝ} (hPξ : Pξ.PosSemidef) :
    maxEigenvalue Pξ = Matrix.spectralNorm (CFC.sqrt Pξ) ^ 2 := by
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  rw [maxEigenvalue_eq_isHermitian hPξ.isHermitian]
  open scoped Matrix.Norms.L2Operator in
  calc hPξ.isHermitian.maxEigenvalue = ‖Pξ‖ := hPξ.l2_opNorm_eq_maxEigenvalue.symm
    _ = Matrix.spectralNorm (CFC.sqrt Pξ * (CFC.sqrt Pξ)ᵀ) := by
          rw [← Matrix.spectralNorm_eq_l2OpNorm Pξ, hPξ.sqrt_mul_transpose_sqrt]
    _ = Matrix.spectralNorm (CFC.sqrt Pξ) ^ 2 :=
          Matrix.spectralNorm_mul_transpose_self (CFC.sqrt Pξ)

/-- Appendix E Kronecker projector regularization and pseudoinverse minimum positive eigenvalue:
for `P_projᵀ = P_proj`, `P_proj * P_proj = P_proj`, `0 < P_proj.rank`, and `hPξ : Pξ.PosDef`
(`0 < n`), `((P_proj + ε • 1) ⊗ₖ Pξ)⁻¹` has minimum eigenvalue
`(Matrix.spectralNorm (CFC.sqrt Pξ))⁻¹ ^ 2 * (1 + ε)⁻¹`, converging as `ε ↓ 0` to
`(Matrix.spectralNorm (CFC.sqrt Pξ))⁻¹ ^ 2 = minPosEigenvalue (P_proj ⊗ₖ Pξ).pinv`. -/
theorem minPosEigenvalue_pinv_kronecker_projector {n T : ℕ} (hn : 0 < n)
    {P_proj : Matrix (Fin T) (Fin T) ℝ} {Pξ : Matrix (Fin n) (Fin n) ℝ}
    (hP_symm : P_projᵀ = P_proj) (hP_idem : P_proj * P_proj = P_proj)
    (hP_rank : 0 < P_proj.rank) (hPξ : Pξ.PosDef) :
    (∀ ε : ℝ, 0 < ε → (((P_proj + ε • (1 : Matrix (Fin T) (Fin T) ℝ)) ⊗ₖ Pξ).PosDef ∧
      minEigenvalue (((P_proj + ε • (1 : Matrix (Fin T) (Fin T) ℝ)) ⊗ₖ Pξ)⁻¹) =
        (Matrix.spectralNorm (CFC.sqrt Pξ))⁻¹ ^ 2 * (1 + ε)⁻¹)) ∧
    Tendsto (fun ε : ℝ ↦
        minEigenvalue (((P_proj + ε • (1 : Matrix (Fin T) (Fin T) ℝ)) ⊗ₖ Pξ)⁻¹))
      (𝓝[>] 0) (𝓝 ((Matrix.spectralNorm (CFC.sqrt Pξ))⁻¹ ^ 2)) ∧
    minPosEigenvalue (P_proj ⊗ₖ Pξ).pinv = (Matrix.spectralNorm (CFC.sqrt Pξ))⁻¹ ^ 2 := by
  have hT : 0 < T := by simpa using hP_rank.trans_le P_proj.rank_le_card_width
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  have : Nonempty (Fin T) := Fin.pos_iff_nonempty.mp hT
  have hP_psd : P_proj.PosSemidef := by
    have hfac : P_proj = P_proj * P_projᴴ := by
      rw [conjTranspose_eq_transpose_of_trivial, hP_symm, hP_idem]
    rw [hfac]; exact posSemidef_self_mul_conjTranspose P_proj
  have hP_max : hP_psd.isHermitian.maxEigenvalue = 1 := by
    have hpos : 0 < hP_psd.isHermitian.maxEigenvalue := by
      rw [← maxEigenvalue_eq_isHermitian hP_psd.isHermitian]
      exact maxEigenvalue_pos_of_rank_pos hP_psd hP_rank
    obtain ⟨j, hj⟩ := hP_psd.isHermitian.isGreatest_range_eigenvalues_maxEigenvalue.1
    let bj := hP_psd.isHermitian.eigenvectorBasis j
    have hbj : P_proj *ᵥ bj.ofLp = hP_psd.isHermitian.maxEigenvalue • bj.ofLp := by
      rw [← hj]; exact hP_psd.isHermitian.mulVec_eigenvectorBasis j
    have hbj2 : P_proj *ᵥ bj.ofLp = (hP_psd.isHermitian.maxEigenvalue ^ 2) • bj.ofLp := by
      calc P_proj *ᵥ bj.ofLp = P_proj *ᵥ (P_proj *ᵥ bj.ofLp) := by
            rw [mulVec_mulVec, hP_idem]
        _ = (hP_psd.isHermitian.maxEigenvalue ^ 2) • bj.ofLp := by
            rw [hbj, mulVec_smul, hbj, smul_smul, sq]
    have hbj_ne : bj.ofLp ≠ 0 := fun h0 ↦ by
      have h1 := hP_psd.isHermitian.eigenvectorBasis.orthonormal.1 j
      rw [show hP_psd.isHermitian.eigenvectorBasis j = 0 from WithLp.ofLp_injective 2 h0,
        norm_zero] at h1
      exact zero_ne_one h1
    have hsq := smul_left_injective ℝ hbj_ne (hbj2.symm.trans hbj)
    nlinarith
  obtain ⟨UP, hUP₁, hUP₂, hP_spec⟩ := exists_orthogonal_eigenvectors hP_psd.isHermitian
  obtain ⟨Uξ, hUξ₁, hUξ₂, hPξ_spec⟩ := exists_orthogonal_eigenvectors hPξ.isHermitian
  let μ : Fin T → ℝ := hP_psd.isHermitian.eigenvalues
  let lam : Fin n → ℝ := hPξ.isHermitian.eigenvalues
  let UK : Matrix (Fin T × Fin n) (Fin T × Fin n) ℝ := UP ⊗ₖ Uξ
  have hUK₁ : UK * UKᵀ = 1 := by
    dsimp only [UK]; rw [transpose_kronecker, ← mul_kronecker_mul, hUP₁, hUξ₁, one_kronecker_one]
  have hUK₂ : UKᵀ * UK = 1 := by
    dsimp only [UK]; rw [transpose_kronecker, ← mul_kronecker_mul, hUP₂, hUξ₂, one_kronecker_one]
  have hkron_diag : ∀ f : Fin T → ℝ, (UP * diagonal f * UPᵀ) ⊗ₖ Pξ =
      UK * diagonal (fun p : Fin T × Fin n ↦ f p.1 * lam p.2) * UKᵀ := fun f ↦ by
    have hdk : diagonal f ⊗ₖ diagonal lam = diagonal (fun p : Fin T × Fin n ↦ f p.1 * lam p.2) := by
      ext ⟨i₁, j₁⟩ ⟨i₂, j₂⟩; by_cases hi : i₁ = i₂ <;> by_cases hj : j₁ = j₂ <;> simp [hi, hj]
    calc (UP * diagonal f * UPᵀ) ⊗ₖ Pξ
        = (UP ⊗ₖ Uξ) * (diagonal f ⊗ₖ diagonal lam) * (UPᵀ ⊗ₖ Uξᵀ) := by
          rw [← mul_kronecker_mul, ← mul_kronecker_mul, ← hPξ_spec]
      _ = UK * diagonal (fun p : Fin T × Fin n ↦ f p.1 * lam p.2) * UKᵀ := by
          rw [hdk, ← transpose_kronecker]
  have hPξ_max : hPξ.isHermitian.maxEigenvalue = Matrix.spectralNorm (CFC.sqrt Pξ) ^ 2 := by
    rw [← maxEigenvalue_eq_isHermitian hPξ.isHermitian]
    exact maxEigenvalue_eq_spectralNorm_sqrt_sq hn hPξ.posSemidef
  obtain ⟨j_max, hj_max⟩ := hP_psd.isHermitian.isGreatest_range_eigenvalues_maxEigenvalue.1
  obtain ⟨i_max, hi_max⟩ := hPξ.isHermitian.isGreatest_range_eigenvalues_maxEigenvalue.1
  have hreg_step : ∀ ε : ℝ, 0 < ε →
      ((P_proj + ε • (1 : Matrix (Fin T) (Fin T) ℝ)) ⊗ₖ Pξ).PosDef ∧
      minEigenvalue (((P_proj + ε • (1 : Matrix (Fin T) (Fin T) ℝ)) ⊗ₖ Pξ)⁻¹) =
        (Matrix.spectralNorm (CFC.sqrt Pξ))⁻¹ ^ 2 * (1 + ε)⁻¹ := fun ε hε ↦ by
    have hshift : P_proj + ε • (1 : Matrix (Fin T) (Fin T) ℝ) =
        UP * diagonal (fun j ↦ μ j + ε) * UPᵀ := by
      have h1 : ε • (1 : Matrix (Fin T) (Fin T) ℝ) = UP * diagonal (fun _ ↦ ε) * UPᵀ := by
        calc ε • (1 : Matrix (Fin T) (Fin T) ℝ)
            = ε • (UP * UPᵀ) := by rw [hUP₁]
          _ = UP * (ε • (1 : Matrix (Fin T) (Fin T) ℝ)) * UPᵀ := by
              rw [Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul]
          _ = UP * diagonal (fun _ ↦ ε) * UPᵀ := by
              congr 2; ext j₁ j₂; by_cases h : j₁ = j₂ <;> simp [h]
      rw [hP_spec, h1, ← Matrix.add_mul, ← Matrix.mul_add, diagonal_add]
    set Mε := (P_proj + ε • (1 : Matrix (Fin T) (Fin T) ℝ)) ⊗ₖ Pξ
    have hMε_eq : Mε = UK * diagonal (fun p : Fin T × Fin n ↦ (μ p.1 + ε) * lam p.2) * UKᵀ := by
      dsimp only [Mε]; rw [hshift, hkron_diag]
    have hMεH : Mε.IsHermitian := by
      rw [hMε_eq, IsHermitian, conjTranspose_eq_transpose_of_trivial, transpose_mul,
        transpose_mul, transpose_transpose, diagonal_transpose, Matrix.mul_assoc]
    have hrange_ε := range_eigenvalues_orthogonal_diagonal hMεH hUK₁ hUK₂ hMε_eq
    have hMε_pd : Mε.PosDef := by
      rw [hMεH.posDef_iff_eigenvalues_pos]; intro p
      have hmem : hMεH.eigenvalues p ∈
          Set.range (fun q : Fin T × Fin n ↦ (μ q.1 + ε) * lam q.2) := hrange_ε ▸ ⟨p, rfl⟩
      rcases hmem with ⟨q, hq⟩; rw [← hq]
      exact mul_pos (add_pos_of_nonneg_of_pos (hP_psd.eigenvalues_nonneg q.1) hε)
        (hPξ.eigenvalues_pos q.2)
    have hMε_max : hMεH.maxEigenvalue = (1 + ε) * Matrix.spectralNorm (CFC.sqrt Pξ) ^ 2 := by
      rw [hMεH.maxEigenvalue_eq_sSup_range, hrange_ε]
      refine IsGreatest.csSup_eq ⟨⟨(j_max, i_max), by dsimp [μ, lam]; rw [hj_max, hP_max,
        hi_max, hPξ_max]⟩, ?_⟩
      rintro _ ⟨q, rfl⟩
      have hμ_le : μ q.1 ≤ 1 := hP_max ▸ hP_psd.isHermitian.eigenvalues_le_maxEigenvalue q.1
      have hlam_le : lam q.2 ≤ Matrix.spectralNorm (CFC.sqrt Pξ) ^ 2 :=
        hPξ_max ▸ hPξ.isHermitian.eigenvalues_le_maxEigenvalue q.2
      exact mul_le_mul (by linarith) hlam_le (hPξ.eigenvalues_pos q.2).le (by linarith)
    refine ⟨hMε_pd, ?_⟩
    rw [minEigenvalue_eq_isHermitian hMε_pd.inv.isHermitian, hMε_pd.minEigenvalue_inv, hMε_max,
      mul_inv, inv_pow, mul_comm]
  have hlim : Tendsto (fun ε : ℝ ↦
      minEigenvalue (((P_proj + ε • (1 : Matrix (Fin T) (Fin T) ℝ)) ⊗ₖ Pξ)⁻¹))
      (𝓝[>] 0) (𝓝 ((Matrix.spectralNorm (CFC.sqrt Pξ))⁻¹ ^ 2)) := by
    have hcont : ContinuousAt
        (fun ε : ℝ ↦ (Matrix.spectralNorm (CFC.sqrt Pξ))⁻¹ ^ 2 * (1 + ε)⁻¹) 0 :=
      continuousAt_const.mul ((continuous_const.add continuous_id).continuousAt.inv₀ (by norm_num))
    have hlim0 : Tendsto (fun ε : ℝ ↦ (Matrix.spectralNorm (CFC.sqrt Pξ))⁻¹ ^ 2 * (1 + ε)⁻¹)
        (𝓝 0) (𝓝 ((Matrix.spectralNorm (CFC.sqrt Pξ))⁻¹ ^ 2)) := by
      simpa using hcont.tendsto
    refine (hlim0.mono_left nhdsWithin_le_nhds).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε hε; exact (hreg_step ε hε).2.symm
  have hS_psd : (P_proj ⊗ₖ Pξ).PosSemidef := posSemidef_kronecker hP_psd hPξ.posSemidef
  have hPξ_rank : Pξ.rank = n := by
    refine le_antisymm (by simpa using Pξ.rank_le_card_width) ?_
    calc n = (Pξ * Pξ⁻¹).rank := by
          rw [mul_nonsing_inv Pξ ((isUnit_iff_isUnit_det Pξ).mp hPξ.isUnit)]; simp
      _ ≤ Pξ.rank := rank_mul_le_left Pξ Pξ⁻¹
  have hS_rank : 0 < (P_proj ⊗ₖ Pξ).rank := by
    rw [rank_kronecker, hPξ_rank]; exact Nat.mul_pos hP_rank hn
  have hS_max : maxEigenvalue (P_proj ⊗ₖ Pξ) = Matrix.spectralNorm (CFC.sqrt Pξ) ^ 2 := by
    have hS_eq : P_proj ⊗ₖ Pξ = UK * diagonal (fun p : Fin T × Fin n ↦ μ p.1 * lam p.2) * UKᵀ := by
      rw [hP_spec, hkron_diag]
    rw [maxEigenvalue_eq_isHermitian hS_psd.isHermitian,
      hS_psd.isHermitian.maxEigenvalue_eq_sSup_range,
      range_eigenvalues_orthogonal_diagonal hS_psd.isHermitian hUK₁ hUK₂ hS_eq]
    refine IsGreatest.csSup_eq ⟨⟨(j_max, i_max), by dsimp [μ, lam]; rw [hj_max, hP_max, one_mul,
      hi_max, hPξ_max]⟩, ?_⟩
    rintro _ ⟨q, rfl⟩
    have hμ_le : μ q.1 ≤ 1 := hP_max ▸ hP_psd.isHermitian.eigenvalues_le_maxEigenvalue q.1
    have hlam_le : lam q.2 ≤ Matrix.spectralNorm (CFC.sqrt Pξ) ^ 2 :=
      hPξ_max ▸ hPξ.isHermitian.eigenvalues_le_maxEigenvalue q.2
    simpa only [one_mul] using
      mul_le_mul hμ_le hlam_le (hPξ.eigenvalues_pos q.2).le zero_le_one
  refine ⟨hreg_step, hlim, ?_⟩
  rw [← inv_maxEigenvalue_eq_minPosEigenvalue_pinv hS_psd hS_rank, hS_max, inv_pow]

/-! ### 3. Appendix D & E: Unconditional Gaussian Quadratic Forms and Confidence Sets -/

/-- Squared Frobenius norm vectorization identity `‖ΔΞ‖ ^ 2 = ΔΞ.vec ⬝ᵥ ΔΞ.vec`. -/
theorem frobenius_norm_sq_eq_vec_dotProduct {m n : Type*} [Fintype m] [Fintype n]
    (ΔΞ : Matrix m n ℝ) : ‖ΔΞ‖ ^ 2 = ΔΞ.vec ⬝ᵥ ΔΞ.vec := by
  rw [← real_inner_self_eq_norm_sq, frobenius_real_inner_eq_sum_mul, dotProduct,
    Fintype.sum_prod_type, Finset.sum_comm]; rfl

/-- Almost-sure range concentration for a centered singular Gaussian random vector. -/
theorem ae_mem_range_of_hasLaw_multivariateGaussian {Ω ι : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [Fintype ι] [DecidableEq ι] {X : Ω → EuclideanSpace ℝ ι}
    {S : Matrix ι ι ℝ} (hS : S.PosSemidef) (hlaw : HasLaw X (multivariateGaussian 0 S) P) :
    ∀ᵐ ω ∂P, (X ω).ofLp ∈ LinearMap.range S.mulVecLin := by
  have hae := TauCeti.Probability.ae_mem_affineRange_multivariateGaussian hS 0
  let R : Set (EuclideanSpace ℝ ι) :=
    (AffineSubspace.mk' (0 : EuclideanSpace ℝ ι)
      (LinearMap.range S.toEuclideanLin) : Set (EuclideanSpace ℝ ι))
  have hR_closed : IsClosed R := by
    have hlin : R = (LinearMap.range S.toEuclideanLin : Set (EuclideanSpace ℝ ι)) := by
      ext x; simp [R, AffineSubspace.mem_mk']
    rw [hlin]; exact Submodule.isClosed_of_finiteDimensional _
  have hcompl0 : P (X ⁻¹' Rᶜ) = 0 := by
    rw [← Measure.map_apply_of_aemeasurable hlaw.aemeasurable hR_closed.measurableSet.compl,
      hlaw.map_eq]
    exact ae_iff.mp hae
  filter_upwards [ae_iff.mpr hcompl0] with ω hω
  rcases AffineSubspace.mem_mk'.mp hω with ⟨u, hu⟩
  rw [vsub_eq_sub, sub_zero] at hu
  exact ⟨u.ofLp, congrArg WithLp.ofLp hu⟩

/-- Exact chi-squared law of the Moore–Penrose quadratic form (`\cite{DavisKapadiaWebster1969}`):
if `X` has law `multivariateGaussian 0 S` with `hS : S.PosSemidef`, then
`ω ↦ (X ω).ofLp ⬝ᵥ (S.pinv *ᵥ (X ω).ofLp)` has law `chiSquaredMeasure S.rank`. -/
theorem hasLaw_quadForm_pinv_multivariateGaussian {Ω ι : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [Fintype ι] [DecidableEq ι] {X : Ω → EuclideanSpace ℝ ι}
    {S : Matrix ι ι ℝ} (hS : S.PosSemidef) (hlaw : HasLaw X (multivariateGaussian 0 S) P) :
    HasLaw (fun ω ↦ (X ω).ofLp ⬝ᵥ (S.pinv *ᵥ (X ω).ofLp)) (chiSquaredMeasure S.rank) P := by
  obtain ⟨E, d, hE, hd, hS_eq⟩ := exists_orthonormal_pos_eigenvalues hS
  let B : Matrix ι (Fin S.rank) ℝ := E * Matrix.diagonal (fun i ↦ Real.sqrt (d i))
  have hBB : B * Bᵀ = S := by
    dsimp only [B]; rw [transpose_mul, diagonal_transpose]
    conv_rhs => rw [hS_eq]
    calc (E * Matrix.diagonal (fun i ↦ Real.sqrt (d i))) *
          (Matrix.diagonal (fun i ↦ Real.sqrt (d i)) * Eᵀ)
        = E * (Matrix.diagonal (fun i ↦ Real.sqrt (d i)) *
            Matrix.diagonal (fun i ↦ Real.sqrt (d i))) * Eᵀ := by
          simp only [Matrix.mul_assoc]
      _ = E * Matrix.diagonal d * Eᵀ := by
          rw [diagonal_mul_diagonal]
          apply congrArg (fun f : Fin S.rank → ℝ ↦ E * Matrix.diagonal f * Eᵀ)
          ext i; exact Real.mul_self_sqrt (hd i).le
  have hpinv : S.pinv = E * Matrix.diagonal (fun i ↦ (d i)⁻¹) * Eᵀ := by
    conv_lhs => rw [hS_eq]
    exact pinv_orthonormal_diagonal d hE
  let q : EuclideanSpace ℝ ι → ℝ := fun x ↦ x.ofLp ⬝ᵥ (S.pinv *ᵥ x.ofLp)
  have hq_cont : Continuous q := by
    have hq_eq : q = fun x : EuclideanSpace ℝ ι ↦ ⟪x, S.pinv.toEuclideanLin x⟫_ℝ :=
      funext fun x ↦ (inner_toEuclideanCLM S.pinv x x).symm
    rw [hq_eq]
    exact continuous_id.inner S.pinv.toEuclideanLin.toContinuousLinearMap.continuous
  have hgauss_map : multivariateGaussian 0 S =
      (Measure.pi fun _ : Fin S.rank ↦ gaussianReal 0 1).map
        (fun z ↦ B.toEuclideanLin (WithLp.toLp 2 z)) := by
    have h1 := TauCeti.Probability.map_affine_multivariateGaussian
      (0 : EuclideanSpace ℝ (Fin S.rank)) PosSemidef.one B 0
    simp only [map_zero, add_zero, Matrix.mul_one, hBB] at h1
    rw [← h1, TauCeti.Probability.multivariateGaussian_one_eq_map_pi 0]
    simp only [PiLp.zero_apply]
    exact Measure.map_map B.toEuclideanLin.toContinuousLinearMap.continuous.measurable
      (PiLp.continuous_toLp 2 _).measurable
  have hq_comp : q ∘ (fun z : Fin S.rank → ℝ ↦ B.toEuclideanLin (WithLp.toLp 2 z)) =
      fun z : Fin S.rank → ℝ ↦ ∑ i : Fin S.rank, (z i) ^ 2 := by
    funext z; change (B *ᵥ z) ⬝ᵥ (S.pinv *ᵥ (B *ᵥ z)) = ∑ i : Fin S.rank, (z i) ^ 2
    have hpinvB : S.pinv * B = E * Matrix.diagonal (fun i ↦ (Real.sqrt (d i))⁻¹) := by
      dsimp only [B]; rw [hpinv]
      calc E * Matrix.diagonal (fun i ↦ (d i)⁻¹) * Eᵀ *
            (E * Matrix.diagonal (fun i ↦ Real.sqrt (d i)))
          = E * (Matrix.diagonal (fun i ↦ (d i)⁻¹) *
              Matrix.diagonal (fun i ↦ Real.sqrt (d i))) := by
            simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc Eᵀ E, hE, Matrix.one_mul]
        _ = E * Matrix.diagonal (fun i ↦ (Real.sqrt (d i))⁻¹) := by
            congr 1; rw [diagonal_mul_diagonal]; congr 1; ext i
            have hne : Real.sqrt (d i) ≠ 0 := (Real.sqrt_pos.mpr (hd i)).ne'
            have hsq : d i = Real.sqrt (d i) * Real.sqrt (d i) :=
              (Real.mul_self_sqrt (hd i).le).symm
            nth_rw 1 [hsq]
            field_simp [hne]
    have hBt : Bᵀ * (S.pinv * B) = 1 := by
      rw [hpinvB]; dsimp only [B]
      rw [transpose_mul, diagonal_transpose, ← Matrix.mul_assoc,
        Matrix.mul_assoc (Matrix.diagonal _) Eᵀ E, hE, Matrix.mul_one, diagonal_mul_diagonal]
      convert diagonal_one (n := Fin S.rank) (α := ℝ) with i
      exact mul_inv_cancel₀ (Real.sqrt_pos.mpr (hd i)).ne'
    have hquad_B : ∀ w : ι → ℝ, (B *ᵥ z) ⬝ᵥ w = z ⬝ᵥ (Bᵀ *ᵥ w) := fun w ↦ by
      simp only [dotProduct, Matrix.mulVec, Matrix.transpose_apply, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring
    rw [mulVec_mulVec, hquad_B ((S.pinv * B) *ᵥ z), mulVec_mulVec, hBt, one_mulVec]
    simp [dotProduct, sq]
  have hsum_sq : (Measure.pi fun _ : Fin S.rank ↦ gaussianReal 0 1).map
      (fun z : Fin S.rank → ℝ ↦ ∑ i : Fin S.rank, (z i) ^ 2) = chiSquaredMeasure S.rank := by
    simpa [Fintype.card_fin] using
      TauCeti.Probability.map_sum_sq_pi_gaussianReal (ι := Fin S.rank) 1
  have hcont_B : Continuous (fun z : Fin S.rank → ℝ ↦ B.toEuclideanLin (WithLp.toLp 2 z)) :=
    B.toEuclideanLin.toContinuousLinearMap.continuous.comp (PiLp.continuous_toLp 2 _)
  have hq_law : HasLaw q (chiSquaredMeasure S.rank) (multivariateGaussian 0 S) := by
    refine ⟨hq_cont.measurable.aemeasurable, ?_⟩
    rw [hgauss_map, Measure.map_map hq_cont.measurable hcont_B.measurable, hq_comp, hsum_sq]
  exact hq_law.comp hlaw

/-- Weak chi-squared quantile monotonicity for positive degrees of freedom (`0 < k₁ ≤ k₂`). -/
theorem quantile_chiSquaredMeasure_le_of_le {k₁ k₂ u : ℝ}
    (hk₁ : 0 < k₁) (hle : k₁ ≤ k₂) (hu : u ∈ Ioo 0 1) :
    (chiSquaredMeasure k₁).quantile u ≤ (chiSquaredMeasure k₂).quantile u := by
  have hk₂ : 0 < k₂ := hk₁.trans_le hle
  rw [chiSquaredMeasure_eq_gammaMeasure hk₁, chiSquaredMeasure_eq_gammaMeasure hk₂]
  exact TauCeti.Probability.quantile_gammaMeasure_le (half_pos hk₁) one_half_pos
    (by linarith) le_rfl hu

/-- Exact quantile coverage `P {ω | W ω ≤ (chiSquaredMeasure k).quantile (1 - δ)} = 1 - δ`
for `0 < k` and `δ ∈ Ioo 0 1`. -/
theorem measure_le_quantile_chiSquaredMeasure {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {W : Ω → ℝ} {k δ : ℝ}
    (hk : 0 < k) (hδ : δ ∈ Ioo 0 1) (hW : HasLaw W (chiSquaredMeasure k) P) :
    P {ω | W ω ≤ (chiSquaredMeasure k).quantile (1 - δ)} = ENNReal.ofReal (1 - δ) := by
  let _ : IsProbabilityMeasure (chiSquaredMeasure k) :=
    isProbabilityMeasure_chiSquaredMeasure hk.le
  let _ : NullSingletonClass (chiSquaredMeasure k) := nullSingletonClass_chiSquaredMeasure hk
  have hcdf := Measure.cdf_quantile_of_noAtoms (chiSquaredMeasure k)
    (sub_pos.mpr hδ.2) (by linarith [hδ.1])
  rw [cdf_eq_real] at hcdf
  have hset : {ω | W ω ≤ (chiSquaredMeasure k).quantile (1 - δ)} =
      W ⁻¹' Iic ((chiSquaredMeasure k).quantile (1 - δ)) := rfl
  calc P {ω | W ω ≤ (chiSquaredMeasure k).quantile (1 - δ)}
      = (chiSquaredMeasure k) (Iic ((chiSquaredMeasure k).quantile (1 - δ))) := by
        rw [hset, ← Measure.map_apply_of_aemeasurable hW.aemeasurable measurableSet_Iic, hW.map_eq]
    _ = ENNReal.ofReal ((chiSquaredMeasure k).real
          (Iic ((chiSquaredMeasure k).quantile (1 - δ)))) := by
        rw [MeasureTheory.ofReal_measureReal]
    _ = ENNReal.ofReal (1 - δ) := by rw [hcdf]

/-- Proposition `\ref{prop:uncertainty_set_general}` (Frobenius ball form, Appendix D). -/
theorem uncertainty_set_general_frobeniusBall {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {n T : ℕ}
    {ΔΞ : Ω → Matrix (Fin n) (Fin T) ℝ}
    {SigmaΔ : Matrix (Fin T × Fin n) (Fin T × Fin n) ℝ} {δ : ℝ}
    (hS : SigmaΔ.PosSemidef) (hrank : 0 < SigmaΔ.rank) (hδ : δ ∈ Ioo 0 1)
    (hlaw : HasLaw (fun ω ↦ WithLp.toLp 2 (ΔΞ ω).vec) (multivariateGaussian 0 SigmaΔ) P) :
    ENNReal.ofReal (1 - δ) ≤
      P {ω | ΔΞ ω ∈ frobeniusBall n T
        (Real.sqrt ((chiSquaredMeasure (n * T : ℕ)).quantile (1 - δ) /
          minPosEigenvalue SigmaΔ.pinv))} := by
  have hae_range := ae_mem_range_of_hasLaw_multivariateGaussian hS hlaw
  have hQ_law := hasLaw_quadForm_pinv_multivariateGaussian hS hlaw
  have hrank_pos : 0 < (SigmaΔ.rank : ℝ) := Nat.cast_pos.mpr hrank
  have hrank_le : (SigmaΔ.rank : ℝ) ≤ ((n * T : ℕ) : ℝ) := by
    exact_mod_cast (SigmaΔ.rank_le_card_width.trans (by
      rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, mul_comm]))
  have hq_le := quantile_chiSquaredMeasure_le_of_le hrank_pos hrank_le
    ⟨sub_pos.mpr hδ.2, by linarith [hδ.1]⟩
  have hpinv_psd : SigmaΔ.pinv.PosSemidef := posSemidef_pinv hS
  have hpinv_rank : 0 < SigmaΔ.pinv.rank := by rwa [rank_pinv]
  have hlam_pos : 0 < minPosEigenvalue SigmaΔ.pinv := minPosEigenvalue_pos hpinv_psd hpinv_rank
  rw [← measure_le_quantile_chiSquaredMeasure hrank_pos hδ hQ_law]
  refine measure_mono_ae ?_
  filter_upwards [hae_range] with ω hω_range hω_q
  rw [mem_frobeniusBall_iff]
  have hω_pinv_range : (ΔΞ ω).vec ∈ LinearMap.range SigmaΔ.pinv.mulVecLin := by
    rwa [range_pinv_mulVecLin_eq hS.isHermitian]
  have hray := minPosEigenvalue_mul_dotProduct_le_of_mem_range hpinv_psd hpinv_rank hω_pinv_range
  have hnorm_le : ‖ΔΞ ω‖ ^ 2 ≤
      (chiSquaredMeasure (n * T : ℕ)).quantile (1 - δ) / minPosEigenvalue SigmaΔ.pinv := by
    rw [frobenius_norm_sq_eq_vec_dotProduct, le_div_iff₀' hlam_pos]
    exact hray.trans (hω_q.trans hq_le)
  calc ‖ΔΞ ω‖ = Real.sqrt (‖ΔΞ ω‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
    _ ≤ Real.sqrt ((chiSquaredMeasure (n * T : ℕ)).quantile (1 - δ) /
          minPosEigenvalue SigmaΔ.pinv) := Real.sqrt_le_sqrt hnorm_le

/-- Proposition `\ref{prop:uncertainty_set_general}` (spectral ball form). -/
theorem uncertainty_set_general_spectralBall {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {n T : ℕ}
    {ΔΞ : Ω → Matrix (Fin n) (Fin T) ℝ}
    {SigmaΔ : Matrix (Fin T × Fin n) (Fin T × Fin n) ℝ} {δ : ℝ}
    (hS : SigmaΔ.PosSemidef) (hrank : 0 < SigmaΔ.rank) (hδ : δ ∈ Ioo 0 1)
    (hlaw : HasLaw (fun ω ↦ WithLp.toLp 2 (ΔΞ ω).vec) (multivariateGaussian 0 SigmaΔ) P) :
    ENNReal.ofReal (1 - δ) ≤
      P {ω | ΔΞ ω ∈ spectralBall n T
        (Real.sqrt ((chiSquaredMeasure (n * T : ℕ)).quantile (1 - δ) /
          minPosEigenvalue SigmaΔ.pinv))} :=
  (uncertainty_set_general_frobeniusBall hS hrank hδ hlaw).trans
    (measure_mono fun _ h ↦ frobeniusBall_subset_spectralBall _ h)

/-- Proposition `\ref{prop:uncertainty_set_general}` for `δ ∈ Ioc 0 (1 / 2)`
(`\delta \in (0, 0.5]`). -/
theorem uncertainty_set_general_spectralBall_Ioc_half {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {n T : ℕ}
    {ΔΞ : Ω → Matrix (Fin n) (Fin T) ℝ}
    {SigmaΔ : Matrix (Fin T × Fin n) (Fin T × Fin n) ℝ} {δ : ℝ}
    (hS : SigmaΔ.PosSemidef) (hrank : 0 < SigmaΔ.rank) (hδ : δ ∈ Ioc 0 (1 / 2))
    (hlaw : HasLaw (fun ω ↦ WithLp.toLp 2 (ΔΞ ω).vec) (multivariateGaussian 0 SigmaΔ) P) :
    ENNReal.ofReal (1 - δ) ≤
      P {ω | ΔΞ ω ∈ spectralBall n T
        (Real.sqrt ((chiSquaredMeasure (n * T : ℕ)).quantile (1 - δ) /
          minPosEigenvalue SigmaΔ.pinv))} :=
  uncertainty_set_general_spectralBall hS hrank ⟨hδ.1, by linarith [hδ.2]⟩ hlaw

/-- Algebraic simplification `√(Qval / ‖Σξ^{1/2}‖⁻²) = mleUncertaintyRadius ‖Σξ^{1/2}‖ Qval`. -/
theorem sqrt_div_inv_sq_eq_mleUncertaintyRadius {normSigmaHalf : ℝ}
    (hσ : 0 ≤ normSigmaHalf) (Qval : ℝ) :
    Real.sqrt (Qval / (normSigmaHalf⁻¹ ^ 2)) = mleUncertaintyRadius normSigmaHalf Qval := by
  rw [inv_pow, div_inv_eq_mul, mul_comm, Real.sqrt_mul (sq_nonneg normSigmaHalf),
    Real.sqrt_sq hσ, mleUncertaintyRadius_def]

/-- Corollary `\ref{cor:uncertainty_set_MLE}` (both Frobenius and spectral balls): unconditional
`(1 - δ)` confidence guarantee for `ΔΞ` with covariance `constrainedMLEErrorCov D.dataNullProj Pξ`.
-/
theorem mle_uncertainty_set_frobeniusBall {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {n m T : ℕ} (hn : 0 < n)
    (D : TrajectoryDataset n m T) (hS_rank : 0 < D.Smat.rank)
    {Pξ : Matrix (Fin n) (Fin n) ℝ} (hPξ : Pξ.PosDef)
    {ΔΞ : Ω → Matrix (Fin n) (Fin T) ℝ} {δ : ℝ} (hδ : δ ∈ Ioo 0 1)
    (hlaw : HasLaw (fun ω ↦ WithLp.toLp 2 (ΔΞ ω).vec)
      (multivariateGaussian 0 (constrainedMLEErrorCov D.dataNullProj Pξ)) P) :
    ENNReal.ofReal (1 - δ) ≤
      P {ω | ΔΞ ω ∈ frobeniusBall n T
        (mleUncertaintyRadius (Matrix.spectralNorm (CFC.sqrt Pξ))
          ((chiSquaredMeasure (n * T : ℕ)).quantile (1 - δ)))} := by
  rw [D.constrainedMLEErrorCov_dataNullProj hPξ] at hlaw
  have hP_rank : 0 < D.dataRowProj.rank := by
    rwa [D.dataRowProj_def, (isMoorePenroseInverse_pinv D.Smat).isInnerInverse.rank_mul_right]
  have hP_psd : D.dataRowProj.PosSemidef := by
    have hfac : D.dataRowProj = D.dataRowProj * D.dataRowProjᴴ := by
      rw [conjTranspose_eq_transpose_of_trivial, D.dataRowProj_transpose, D.dataRowProj_mul_self]
    rw [hfac]; exact posSemidef_self_mul_conjTranspose D.dataRowProj
  have hS_psd : (D.dataRowProj ⊗ₖ Pξ).PosSemidef :=
    posSemidef_kronecker hP_psd hPξ.posSemidef
  have hPξ_rank : Pξ.rank = n := by
    refine le_antisymm (by simpa using Pξ.rank_le_card_width) ?_
    calc n = (Pξ * Pξ⁻¹).rank := by
          rw [mul_nonsing_inv Pξ ((isUnit_iff_isUnit_det Pξ).mp hPξ.isUnit)]; simp
      _ ≤ Pξ.rank := rank_mul_le_left Pξ Pξ⁻¹
  have hSigma_rank : 0 < (D.dataRowProj ⊗ₖ Pξ).rank := by
    rw [rank_kronecker, hPξ_rank]; exact Nat.mul_pos hP_rank hn
  have hminPos := (minPosEigenvalue_pinv_kronecker_projector hn D.dataRowProj_transpose
    D.dataRowProj_mul_self hP_rank hPξ).2.2
  have hgen := uncertainty_set_general_frobeniusBall hS_psd hSigma_rank hδ hlaw
  rwa [hminPos, sqrt_div_inv_sq_eq_mleUncertaintyRadius (Matrix.spectralNorm_nonneg _)] at hgen

/-- Corollary `\ref{cor:uncertainty_set_MLE}` (spectral ball form). -/
theorem mle_uncertainty_set_spectralBall {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {n m T : ℕ} (hn : 0 < n)
    (D : TrajectoryDataset n m T) (hS_rank : 0 < D.Smat.rank)
    {Pξ : Matrix (Fin n) (Fin n) ℝ} (hPξ : Pξ.PosDef)
    {ΔΞ : Ω → Matrix (Fin n) (Fin T) ℝ} {δ : ℝ} (hδ : δ ∈ Ioo 0 1)
    (hlaw : HasLaw (fun ω ↦ WithLp.toLp 2 (ΔΞ ω).vec)
      (multivariateGaussian 0 (constrainedMLEErrorCov D.dataNullProj Pξ)) P) :
    ENNReal.ofReal (1 - δ) ≤
      P {ω | ΔΞ ω ∈ spectralBall n T
        (mleUncertaintyRadius (Matrix.spectralNorm (CFC.sqrt Pξ))
          ((chiSquaredMeasure (n * T : ℕ)).quantile (1 - δ)))} :=
  (mle_uncertainty_set_frobeniusBall hn D hS_rank hPξ hδ hlaw).trans
    (measure_mono fun _ h ↦ frobeniusBall_subset_spectralBall _ h)

end Papers.arxiv_2408_02777
