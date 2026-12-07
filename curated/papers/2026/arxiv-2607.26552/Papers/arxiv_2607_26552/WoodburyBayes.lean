module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shoji Toyota and Yuto Miyatake, "Bayesian
   Inference of Discretization Error Means in ODEs via Ensemble Kalman Filtering",
   arXiv:2607.26552v1
   (2026-07-29), https://arxiv.org/abs/2607.26552v1. Original paper copyright (c) 2026 the
   author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Probability.Filtering.KalmanRecursion
public import TauCeti.Probability.Distributions.Gaussian.Conditional.Basic
public import TauCeti.Probability.Distributions.Gaussian.Density

/-!
# Woodbury Matrix Identity and Gaussian Bayesian Conditioning

Formalization of Appendix A (Lemma A.1 and Lemma A.2) from Toyota and Miyatake
(`arXiv:2607.26552v1`), establishing the Woodbury matrix inverse formula, the Kalman-gain and
posterior-precision forms of the Gaussian Bayesian update, exact quadratic-form completion of
squares, density factorization, joint linear-Gaussian observation laws, and the regular conditional
distribution of the latent state given a linear-Gaussian observation.

## Main declarations

All declarations live in `namespace Papers.arxiv_2607_26552`:

- `woodbury_inv_eq`: invertibility and explicit inverse formula for `A + U * C * V`.
- `gaussianBayesGain`, `gaussianBayesGain_def`, `gaussianBayesGain_apply`,
  `gaussianBayesGain_eq_mul_inv`: Gaussian Bayesian Kalman gain `S₁ * Hᵀ * (H * S₁ * Hᵀ + S₂)⁻¹`.
- `gaussianBayesCov`, `gaussianBayesCov_def`, `gaussianBayesCov_apply`,
  `gaussianBayesCov_eq_one_sub_mul`, `gaussianBayesCov_eq_sub`, `posSemidef_gaussianBayesCov`,
  `posDef_gaussianBayesCov`, `gaussianBayesCov_eq_inv_precision`,
  `inv_gaussianBayesCov_eq_precision`, `gaussianBayesGain_eq_cov_mul_inv`:
  posterior covariance `(1 - K * H) * S₁`, positivity, precision-matrix Woodbury identity, and
  information-form gain identity.
- `gaussianBayesMean`, `gaussianBayesMean_def`, `gaussianBayesMean_apply`,
  `gaussianBayesMean_eq_precision_solve`:
  posterior mean `μ₁ + K (y - H μ₁ - μ₂)` and equivalence with the precision linear solve.
- `gaussianBayes_quadratic_completion`: exact completion-of-squares identity
  for the joint Gaussian log-likelihood quadratic form.
- `multivariateGaussianPDFReal_bayes_factorization`: Bayes density factorization
  `p(y | x) * p(x) = p(y) * p(x | y)` for positive-definite prior and observation covariances.
- `hasLaw_prod_linearGaussianObs`: joint multivariate Gaussian law of
  `(X, H X + ε)` for independent Gaussian `X` and `ε`.
- `condDistrib_linearGaussianObs_ae_eq`: regular conditional distribution of
  `X` given `H X + ε`.

## Source correspondence

- Appendix A, Lemma A.1: `woodbury_inv_eq`.
- Appendix A, Lemma A.2: `gaussianBayesGain`, `gaussianBayesCov`, `gaussianBayesMean`,
  `condDistrib_linearGaussianObs_ae_eq`, together with `gaussianBayes_quadratic_completion`,
  `multivariateGaussianPDFReal_bayes_factorization`, `gaussianBayesCov_eq_inv_precision`,
  `inv_gaussianBayesCov_eq_precision`, `gaussianBayesMean_eq_precision_solve`, and
  `gaussianBayesGain_eq_cov_mul_inv`.
-/

@[expose] public section

namespace Papers.arxiv_2607_26552

open scoped RealInnerProductSpace InnerProductSpace MatrixOrder

section Woodbury

/-- Woodbury matrix identity over `ℝ`: if `A`, `C`, and `C⁻¹ + V * A⁻¹ * U` are invertible,
then `A + U * C * V` is invertible and
`(A + U * C * V)⁻¹ = A⁻¹ - A⁻¹ * U * (C⁻¹ + V * A⁻¹ * U)⁻¹ * V * A⁻¹`. -/
theorem woodbury_inv_eq {n k : Type*} [Fintype n] [DecidableEq n] [Fintype k] [DecidableEq k]
    (A : Matrix n n ℝ) (U : Matrix n k ℝ) (C : Matrix k k ℝ) (V : Matrix k n ℝ)
    (hA : IsUnit A) (hC : IsUnit C) (hAC : IsUnit (C⁻¹ + V * A⁻¹ * U)) :
    IsUnit (A + U * C * V) ∧
      (A + U * C * V)⁻¹ = A⁻¹ - A⁻¹ * U * (C⁻¹ + V * A⁻¹ * U)⁻¹ * V * A⁻¹ := by
  have hAinv : A * A⁻¹ = 1 :=
    Matrix.mul_nonsing_inv A (A.isUnit_iff_isUnit_det.mp hA)
  have hCinv : C * C⁻¹ = 1 :=
    Matrix.mul_nonsing_inv C (C.isUnit_iff_isUnit_det.mp hC)
  have hACinv : (C⁻¹ + V * A⁻¹ * U) * (C⁻¹ + V * A⁻¹ * U)⁻¹ = 1 :=
    Matrix.mul_nonsing_inv _ ((C⁻¹ + V * A⁻¹ * U).isUnit_iff_isUnit_det.mp hAC)
  set W := C⁻¹ + V * A⁻¹ * U
  have hmul : (A + U * C * V) * (A⁻¹ - A⁻¹ * U * W⁻¹ * V * A⁻¹) = 1 := by
    have hUC : U * C * (V * A⁻¹ * U) * W⁻¹ * V * A⁻¹ + U * W⁻¹ * V * A⁻¹ =
        U * C * W * W⁻¹ * V * A⁻¹ := by
      calc
        U * C * (V * A⁻¹ * U) * W⁻¹ * V * A⁻¹ + U * W⁻¹ * V * A⁻¹
            = U * C * (V * A⁻¹ * U) * W⁻¹ * V * A⁻¹ +
              U * (C * C⁻¹) * W⁻¹ * V * A⁻¹ := by
          rw [hCinv, Matrix.mul_one]
        _ = U * C * W * W⁻¹ * V * A⁻¹ := by
          simp only [W, Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
          abel
    have hcancel : U * C * W * W⁻¹ * V * A⁻¹ = U * C * V * A⁻¹ := by
      rw [Matrix.mul_assoc (U * C) W W⁻¹, hACinv, Matrix.mul_one]
    calc
      (A + U * C * V) * (A⁻¹ - A⁻¹ * U * W⁻¹ * V * A⁻¹)
          = A * A⁻¹ - (A * A⁻¹) * U * W⁻¹ * V * A⁻¹ + U * C * V * A⁻¹ -
            U * C * (V * A⁻¹ * U) * W⁻¹ * V * A⁻¹ := by
        simp only [Matrix.mul_sub, Matrix.add_mul, Matrix.mul_assoc]
        abel
      _ = 1 - U * W⁻¹ * V * A⁻¹ + U * C * V * A⁻¹ -
            U * C * (V * A⁻¹ * U) * W⁻¹ * V * A⁻¹ := by
        rw [hAinv, Matrix.one_mul]
      _ = 1 + U * C * V * A⁻¹ -
            (U * C * (V * A⁻¹ * U) * W⁻¹ * V * A⁻¹ + U * W⁻¹ * V * A⁻¹) := by
        abel
      _ = 1 + U * C * V * A⁻¹ - U * C * V * A⁻¹ := by
        rw [hUC, hcancel]
      _ = 1 := add_sub_cancel_right _ _
  have hdet : (A + U * C * V).det * (A⁻¹ - A⁻¹ * U * W⁻¹ * V * A⁻¹).det = 1 := by
    rw [← Matrix.det_mul, hmul, Matrix.det_one]
  refine ⟨(A + U * C * V).isUnit_iff_isUnit_det.mpr
    (Ne.isUnit (left_ne_zero_of_mul_eq_one hdet)), ?_⟩
  exact Matrix.add_mul_mul_inv_eq_sub A U C V hA hC hAC

end Woodbury

section GaussianBayes

open Matrix MeasureTheory ProbabilityTheory Real
open scoped Complex

variable {dX dY : ℕ}

/-- Gaussian Bayesian Kalman gain matrix `S₁ * Hᵀ * (H * S₁ * Hᵀ + S₂)⁻¹` for a prior
covariance `S₁`, linear observation matrix `H`, and observation noise covariance `S₂`. -/
noncomputable def gaussianBayesGain (H : Matrix (Fin dY) (Fin dX) ℝ)
    (S₁ : Matrix (Fin dX) (Fin dX) ℝ) (S₂ : Matrix (Fin dY) (Fin dY) ℝ) :
    Matrix (Fin dX) (Fin dY) ℝ :=
  kalmanFilterGain H S₂ S₁

/-- Definitional unfolding of `gaussianBayesGain`. -/
lemma gaussianBayesGain_def (H : Matrix (Fin dY) (Fin dX) ℝ)
    (S₁ : Matrix (Fin dX) (Fin dX) ℝ) (S₂ : Matrix (Fin dY) (Fin dY) ℝ) :
    gaussianBayesGain H S₁ S₂ = kalmanFilterGain H S₂ S₁ := rfl

/-- Entry `(i, j)` of `gaussianBayesGain H S₁ S₂`. -/
@[simp, grind =]
lemma gaussianBayesGain_apply (H : Matrix (Fin dY) (Fin dX) ℝ)
    (S₁ : Matrix (Fin dX) (Fin dX) ℝ) (S₂ : Matrix (Fin dY) (Fin dY) ℝ)
    (i : Fin dX) (j : Fin dY) :
    gaussianBayesGain H S₁ S₂ i j = (S₁ * Hᵀ * (H * S₁ * Hᵀ + S₂)⁻¹) i j := by
  rw [gaussianBayesGain_def, kalmanFilterGain_apply]

/-- Explicit matrix formula `gaussianBayesGain H S₁ S₂ = S₁ * Hᵀ * (H * S₁ * Hᵀ + S₂)⁻¹`. -/
theorem gaussianBayesGain_eq_mul_inv (H : Matrix (Fin dY) (Fin dX) ℝ)
    (S₁ : Matrix (Fin dX) (Fin dX) ℝ) (S₂ : Matrix (Fin dY) (Fin dY) ℝ) :
    gaussianBayesGain H S₁ S₂ = S₁ * Hᵀ * (H * S₁ * Hᵀ + S₂)⁻¹ := by
  rw [gaussianBayesGain_def, kalmanFilterGain_def]

/-- Gaussian Bayesian posterior covariance `(1 - K * H) * S₁`, defined via
`kalmanMeasUpdateCov`. -/
noncomputable def gaussianBayesCov (H : Matrix (Fin dY) (Fin dX) ℝ)
    (S₁ : Matrix (Fin dX) (Fin dX) ℝ) (S₂ : Matrix (Fin dY) (Fin dY) ℝ) :
    Matrix (Fin dX) (Fin dX) ℝ :=
  kalmanMeasUpdateCov H S₂ S₁

/-- Definitional unfolding of `gaussianBayesCov`. -/
lemma gaussianBayesCov_def (H : Matrix (Fin dY) (Fin dX) ℝ)
    (S₁ : Matrix (Fin dX) (Fin dX) ℝ) (S₂ : Matrix (Fin dY) (Fin dY) ℝ) :
    gaussianBayesCov H S₁ S₂ = kalmanMeasUpdateCov H S₂ S₁ := rfl

/-- Entry `(i, j)` of `gaussianBayesCov H S₁ S₂`. -/
@[simp, grind =]
lemma gaussianBayesCov_apply (H : Matrix (Fin dY) (Fin dX) ℝ)
    (S₁ : Matrix (Fin dX) (Fin dX) ℝ) (S₂ : Matrix (Fin dY) (Fin dY) ℝ)
    (i j : Fin dX) :
    gaussianBayesCov H S₁ S₂ i j =
      (((1 : Matrix (Fin dX) (Fin dX) ℝ) - gaussianBayesGain H S₁ S₂ * H) * S₁) i j := by
  rw [gaussianBayesCov_def, kalmanMeasUpdateCov_apply, gaussianBayesGain_def]

/-- Factored form `(1 - gaussianBayesGain H S₁ S₂ * H) * S₁` of `gaussianBayesCov`. -/
theorem gaussianBayesCov_eq_one_sub_mul (H : Matrix (Fin dY) (Fin dX) ℝ)
    (S₁ : Matrix (Fin dX) (Fin dX) ℝ) (S₂ : Matrix (Fin dY) (Fin dY) ℝ) :
    gaussianBayesCov H S₁ S₂ = (1 - gaussianBayesGain H S₁ S₂ * H) * S₁ := by
  rw [gaussianBayesCov_def, kalmanMeasUpdateCov_def, gaussianBayesGain_def]

/-- Expanded subtraction form `S₁ - gaussianBayesGain H S₁ S₂ * H * S₁` of
`gaussianBayesCov`. -/
theorem gaussianBayesCov_eq_sub (H : Matrix (Fin dY) (Fin dX) ℝ)
    (S₁ : Matrix (Fin dX) (Fin dX) ℝ) (S₂ : Matrix (Fin dY) (Fin dY) ℝ) :
    gaussianBayesCov H S₁ S₂ = S₁ - gaussianBayesGain H S₁ S₂ * H * S₁ := by
  rw [gaussianBayesCov_def, kalmanMeasUpdateCov_eq_sub, gaussianBayesGain_def]

/-- Positive semidefiniteness of `gaussianBayesCov` when `S₁` is positive semidefinite and `S₂`
is positive definite. -/
theorem posSemidef_gaussianBayesCov (H : Matrix (Fin dY) (Fin dX) ℝ)
    {S₁ : Matrix (Fin dX) (Fin dX) ℝ} {S₂ : Matrix (Fin dY) (Fin dY) ℝ}
    (hS₁ : S₁.PosSemidef) (hS₂ : S₂.PosDef) :
    (gaussianBayesCov H S₁ S₂).PosSemidef := by
  rw [gaussianBayesCov_def]
  exact posSemidef_kalmanMeasUpdateCov H hS₁ hS₂

/-- Positive definiteness of `gaussianBayesCov` when both `S₁` and `S₂` are positive definite. -/
theorem posDef_gaussianBayesCov (H : Matrix (Fin dY) (Fin dX) ℝ)
    {S₁ : Matrix (Fin dX) (Fin dX) ℝ} {S₂ : Matrix (Fin dY) (Fin dY) ℝ}
    (hS₁ : S₁.PosDef) (hS₂ : S₂.PosDef) :
    (gaussianBayesCov H S₁ S₂).PosDef := by
  rw [gaussianBayesCov_def]
  exact posDef_kalmanMeasUpdateCov_of_posDef H hS₁ hS₂

/-- Woodbury precision identity for the posterior covariance:
`gaussianBayesCov H S₁ S₂ = (S₁⁻¹ + Hᵀ * S₂⁻¹ * H)⁻¹` for positive-definite `S₁` and `S₂`. -/
theorem gaussianBayesCov_eq_inv_precision (H : Matrix (Fin dY) (Fin dX) ℝ)
    {S₁ : Matrix (Fin dX) (Fin dX) ℝ} {S₂ : Matrix (Fin dY) (Fin dY) ℝ}
    (hS₁ : S₁.PosDef) (hS₂ : S₂.PosDef) :
    gaussianBayesCov H S₁ S₂ = (S₁⁻¹ + Hᵀ * S₂⁻¹ * H)⁻¹ := by
  have hS₁_inv : IsUnit S₁⁻¹ := Matrix.isUnit_nonsing_inv_iff.mpr hS₁.isUnit
  have hS₂_inv : IsUnit S₂⁻¹ := Matrix.isUnit_nonsing_inv_iff.mpr hS₂.isUnit
  have hS₁_ii : S₁⁻¹⁻¹ = S₁ :=
    Matrix.nonsing_inv_nonsing_inv S₁ (S₁.isUnit_iff_isUnit_det.mp hS₁.isUnit)
  have hS₂_ii : S₂⁻¹⁻¹ = S₂ :=
    Matrix.nonsing_inv_nonsing_inv S₂ (S₂.isUnit_iff_isUnit_det.mp hS₂.isUnit)
  have hS_unit : IsUnit ((S₂⁻¹)⁻¹ + H * (S₁⁻¹)⁻¹ * Hᵀ) := by
    rw [hS₁_ii, hS₂_ii, add_comm S₂ (H * S₁ * Hᵀ)]
    exact isUnit_kalmanInnovCov H hS₁.posSemidef hS₂
  have hW := (woodbury_inv_eq S₁⁻¹ Hᵀ S₂⁻¹ H hS₁_inv hS₂_inv hS_unit).2
  rw [hW, hS₁_ii, hS₂_ii, add_comm S₂ (H * S₁ * Hᵀ), gaussianBayesCov_eq_sub,
    gaussianBayesGain_eq_mul_inv]

/-- Precision-matrix form `(gaussianBayesCov H S₁ S₂)⁻¹ = S₁⁻¹ + Hᵀ * S₂⁻¹ * H` for
positive-definite `S₁` and `S₂`. -/
theorem inv_gaussianBayesCov_eq_precision (H : Matrix (Fin dY) (Fin dX) ℝ)
    {S₁ : Matrix (Fin dX) (Fin dX) ℝ} {S₂ : Matrix (Fin dY) (Fin dY) ℝ}
    (hS₁ : S₁.PosDef) (hS₂ : S₂.PosDef) :
    (gaussianBayesCov H S₁ S₂)⁻¹ = S₁⁻¹ + Hᵀ * S₂⁻¹ * H := by
  rw [gaussianBayesCov_def]
  exact inv_kalmanMeasUpdateCov_eq_precision H hS₁ hS₂

/-- Information-form identity `gaussianBayesGain H S₁ S₂ = gaussianBayesCov H S₁ S₂ * Hᵀ * S₂⁻¹`
for positive-semidefinite `S₁` and positive-definite `S₂`. -/
theorem gaussianBayesGain_eq_cov_mul_inv (H : Matrix (Fin dY) (Fin dX) ℝ)
    {S₁ : Matrix (Fin dX) (Fin dX) ℝ} {S₂ : Matrix (Fin dY) (Fin dY) ℝ}
    (hS₁ : S₁.PosSemidef) (hS₂ : S₂.PosDef) :
    gaussianBayesGain H S₁ S₂ = gaussianBayesCov H S₁ S₂ * Hᵀ * S₂⁻¹ := by
  rw [gaussianBayesGain_def, gaussianBayesCov_def]
  exact kalmanFilterGain_eq_mul_inv H hS₁ hS₂

/-- Gaussian Bayesian posterior mean `μ₁ + K (y - H μ₁ - μ₂)` for prior mean `μ₁`, prior
covariance `S₁`, observation matrix `H`, observation noise mean `μ₂` and covariance `S₂`, and
observation `y`. -/
noncomputable def gaussianBayesMean (H : Matrix (Fin dY) (Fin dX) ℝ)
    (μ₁ : EuclideanSpace ℝ (Fin dX)) (S₁ : Matrix (Fin dX) (Fin dX) ℝ)
    (μ₂ : EuclideanSpace ℝ (Fin dY)) (S₂ : Matrix (Fin dY) (Fin dY) ℝ)
    (y : EuclideanSpace ℝ (Fin dY)) : EuclideanSpace ℝ (Fin dX) :=
  μ₁ + (gaussianBayesGain H S₁ S₂).toEuclideanLin (y - H.toEuclideanLin μ₁ - μ₂)

/-- Definitional unfolding of `gaussianBayesMean`. -/
lemma gaussianBayesMean_def (H : Matrix (Fin dY) (Fin dX) ℝ)
    (μ₁ : EuclideanSpace ℝ (Fin dX)) (S₁ : Matrix (Fin dX) (Fin dX) ℝ)
    (μ₂ : EuclideanSpace ℝ (Fin dY)) (S₂ : Matrix (Fin dY) (Fin dY) ℝ)
    (y : EuclideanSpace ℝ (Fin dY)) :
    gaussianBayesMean H μ₁ S₁ μ₂ S₂ y =
      μ₁ + (gaussianBayesGain H S₁ S₂).toEuclideanLin (y - H.toEuclideanLin μ₁ - μ₂) := rfl

/-- Coordinate `i` of `gaussianBayesMean H μ₁ S₁ μ₂ S₂ y`. -/
@[simp, grind =]
lemma gaussianBayesMean_apply (H : Matrix (Fin dY) (Fin dX) ℝ)
    (μ₁ : EuclideanSpace ℝ (Fin dX)) (S₁ : Matrix (Fin dX) (Fin dX) ℝ)
    (μ₂ : EuclideanSpace ℝ (Fin dY)) (S₂ : Matrix (Fin dY) (Fin dY) ℝ)
    (y : EuclideanSpace ℝ (Fin dY)) (i : Fin dX) :
    gaussianBayesMean H μ₁ S₁ μ₂ S₂ y i =
      μ₁ i + ((gaussianBayesGain H S₁ S₂).toEuclideanLin (y - H.toEuclideanLin μ₁ - μ₂)) i := rfl

/-- Equivalence between the precision-matrix linear solve for the posterior mean and
`gaussianBayesMean` when `S₁` and `S₂` are positive definite. -/
theorem gaussianBayesMean_eq_precision_solve (H : Matrix (Fin dY) (Fin dX) ℝ)
    (μ₁ : EuclideanSpace ℝ (Fin dX)) {S₁ : Matrix (Fin dX) (Fin dX) ℝ}
    (μ₂ : EuclideanSpace ℝ (Fin dY)) {S₂ : Matrix (Fin dY) (Fin dY) ℝ}
    (hS₁ : S₁.PosDef) (hS₂ : S₂.PosDef) (y : EuclideanSpace ℝ (Fin dY)) :
    (S₁⁻¹ + Hᵀ * S₂⁻¹ * H)⁻¹.toEuclideanLin
        (Hᵀ.toEuclideanLin (S₂⁻¹.toEuclideanLin (y - μ₂)) + S₁⁻¹.toEuclideanLin μ₁) =
      gaussianBayesMean H μ₁ S₁ μ₂ S₂ y := by
  rw [← gaussianBayesCov_eq_inv_precision H hS₁ hS₂, map_add]
  have h1 : (gaussianBayesCov H S₁ S₂).toEuclideanLin
      (Hᵀ.toEuclideanLin (S₂⁻¹.toEuclideanLin (y - μ₂))) =
      (gaussianBayesGain H S₁ S₂).toEuclideanLin (y - μ₂) := by
    rw [gaussianBayesGain_eq_cov_mul_inv H hS₁.posSemidef hS₂]
    simp only [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same, LinearMap.comp_apply]
  have h2 : (gaussianBayesCov H S₁ S₂).toEuclideanLin (S₁⁻¹.toEuclideanLin μ₁) =
      μ₁ - (gaussianBayesGain H S₁ S₂).toEuclideanLin (H.toEuclideanLin μ₁) := by
    have hmul : gaussianBayesCov H S₁ S₂ * S₁⁻¹ = 1 - gaussianBayesGain H S₁ S₂ * H := by
      rw [gaussianBayesCov_eq_one_sub_mul, Matrix.mul_assoc,
        Matrix.mul_nonsing_inv S₁ (S₁.isUnit_iff_isUnit_det.mp hS₁.isUnit), Matrix.mul_one]
    rw [← LinearMap.comp_apply, ← Matrix.toLpLin_mul_same, hmul, map_sub,
      LinearMap.sub_apply, Matrix.toLpLin_one, LinearMap.id_apply, Matrix.toLpLin_mul_same,
      LinearMap.comp_apply]
  rw [h1, h2, gaussianBayesMean_def]
  simp only [map_sub]
  abel

private lemma inner_toEuclideanLin_comm {n : Type*} [Fintype n] [DecidableEq n]
    {M : Matrix n n ℝ} (hM : M.IsHermitian) (u v : EuclideanSpace ℝ n) :
    ⟪u, M.toEuclideanLin v⟫_ℝ = ⟪v, M.toEuclideanLin u⟫_ℝ :=
  ((Matrix.isSymmetric_toEuclideanLin_iff.mpr hM) u v).symm.trans (real_inner_comm _ _)

private lemma inner_toEuclideanLin_transpose {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] (A : Matrix m n ℝ) (x : EuclideanSpace ℝ n)
    (y : EuclideanSpace ℝ m) :
    ⟪A.toEuclideanLin x, y⟫_ℝ = ⟪x, Aᵀ.toEuclideanLin y⟫_ℝ := by
  rw [← Matrix.conjTranspose_eq_transpose_of_trivial A,
    Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_right]

/-- Exact completion-of-squares identity for the joint Gaussian Bayesian quadratic form when `S₁`
and `S₂` are positive definite. -/
theorem gaussianBayes_quadratic_completion (H : Matrix (Fin dY) (Fin dX) ℝ)
    (μ₁ : EuclideanSpace ℝ (Fin dX)) {S₁ : Matrix (Fin dX) (Fin dX) ℝ}
    (μ₂ : EuclideanSpace ℝ (Fin dY)) {S₂ : Matrix (Fin dY) (Fin dY) ℝ}
    (hS₁ : S₁.PosDef) (hS₂ : S₂.PosDef)
    (x : EuclideanSpace ℝ (Fin dX)) (y : EuclideanSpace ℝ (Fin dY)) :
    ⟪y - H.toEuclideanLin x - μ₂, S₂⁻¹.toEuclideanLin (y - H.toEuclideanLin x - μ₂)⟫_ℝ +
        ⟪x - μ₁, S₁⁻¹.toEuclideanLin (x - μ₁)⟫_ℝ =
      ⟪x - gaussianBayesMean H μ₁ S₁ μ₂ S₂ y,
        (gaussianBayesCov H S₁ S₂)⁻¹.toEuclideanLin
          (x - gaussianBayesMean H μ₁ S₁ μ₂ S₂ y)⟫_ℝ +
        ⟪y - H.toEuclideanLin μ₁ - μ₂,
          (H * S₁ * Hᵀ + S₂)⁻¹.toEuclideanLin (y - H.toEuclideanLin μ₁ - μ₂)⟫_ℝ := by
  set z := x - μ₁
  set r := y - H.toEuclideanLin μ₁ - μ₂
  set K := gaussianBayesGain H S₁ S₂
  set P := gaussianBayesCov H S₁ S₂
  set S := H * S₁ * Hᵀ + S₂
  have hyx : y - H.toEuclideanLin x - μ₂ = r - H.toEuclideanLin z := by
    simp only [r, z, map_sub]
    abel
  have hxpost : x - gaussianBayesMean H μ₁ S₁ μ₂ S₂ y = z - K.toEuclideanLin r := by
    rw [gaussianBayesMean_def]
    simp only [z, r, K]
    abel
  have hP : P.PosDef := posDef_gaussianBayesCov H hS₁ hS₂
  have hS : S.PosDef := posDef_kalmanInnovCov H hS₁.posSemidef hS₂
  have hPK : P⁻¹ * K = Hᵀ * S₂⁻¹ := by
    dsimp only [K, P]
    rw [gaussianBayesGain_eq_cov_mul_inv H hS₁.posSemidef hS₂, ← Matrix.mul_assoc,
      ← Matrix.mul_assoc (gaussianBayesCov H S₁ S₂)⁻¹ (gaussianBayesCov H S₁ S₂) Hᵀ,
      Matrix.nonsing_inv_mul _ (P.isUnit_iff_isUnit_det.mp hP.isUnit), Matrix.one_mul]
  have hKt : Kᵀ = S⁻¹ * H * S₁ := by
    dsimp only [K]
    rw [gaussianBayesGain_eq_mul_inv, Matrix.transpose_mul, Matrix.transpose_mul,
      Matrix.transpose_transpose, hS₁.isHermitian.isSymm.eq]
    change (H * S₁ * Hᵀ + S₂)⁻¹ᵀ * (H * S₁) = S⁻¹ * H * S₁
    rw [show (H * S₁ * Hᵀ + S₂)⁻¹ᵀ = S⁻¹ from hS.inv.isHermitian.isSymm.eq, Matrix.mul_assoc]
  have hS_eq : Kᵀ * Hᵀ * S₂⁻¹ + S⁻¹ = S₂⁻¹ := by
    have hSinv : S⁻¹ * S = 1 := Matrix.nonsing_inv_mul S (S.isUnit_iff_isUnit_det.mp hS.isUnit)
    have hS₂inv : S₂ * S₂⁻¹ = 1 :=
      Matrix.mul_nonsing_inv S₂ (S₂.isUnit_iff_isUnit_det.mp hS₂.isUnit)
    calc
      Kᵀ * Hᵀ * S₂⁻¹ + S⁻¹
          = S⁻¹ * (H * S₁ * Hᵀ) * S₂⁻¹ + S⁻¹ := by
        rw [hKt]; simp only [Matrix.mul_assoc]
      _ = S⁻¹ * (S - S₂) * S₂⁻¹ + S⁻¹ := by
        rw [show H * S₁ * Hᵀ = S - S₂ from (add_sub_cancel_right _ _).symm]
      _ = (S⁻¹ * S) * S₂⁻¹ - S⁻¹ * (S₂ * S₂⁻¹) + S⁻¹ := by
        simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
      _ = S₂⁻¹ := by
        rw [hSinv, hS₂inv, Matrix.one_mul, Matrix.mul_one, sub_add_cancel]
  have hLHS :
      ⟪r - H.toEuclideanLin z, S₂⁻¹.toEuclideanLin (r - H.toEuclideanLin z)⟫_ℝ +
          ⟪z, S₁⁻¹.toEuclideanLin z⟫_ℝ =
        ⟪r, S₂⁻¹.toEuclideanLin r⟫_ℝ - 2 * ⟪z, (Hᵀ * S₂⁻¹).toEuclideanLin r⟫_ℝ +
          ⟪z, (S₁⁻¹ + Hᵀ * S₂⁻¹ * H).toEuclideanLin z⟫_ℝ := by
    have hcross : ⟪r, S₂⁻¹.toEuclideanLin (H.toEuclideanLin z)⟫_ℝ =
        ⟪z, (Hᵀ * S₂⁻¹).toEuclideanLin r⟫_ℝ := by
      rw [inner_toEuclideanLin_comm hS₂.inv.isHermitian, inner_toEuclideanLin_transpose]
      simp only [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same, LinearMap.comp_apply]
    have hcross' : ⟪H.toEuclideanLin z, S₂⁻¹.toEuclideanLin r⟫_ℝ =
        ⟪z, (Hᵀ * S₂⁻¹).toEuclideanLin r⟫_ℝ := by
      rw [inner_toEuclideanLin_transpose]
      simp only [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same, LinearMap.comp_apply]
    have hquad : ⟪H.toEuclideanLin z, S₂⁻¹.toEuclideanLin (H.toEuclideanLin z)⟫_ℝ =
        ⟪z, (Hᵀ * S₂⁻¹ * H).toEuclideanLin z⟫_ℝ := by
      rw [inner_toEuclideanLin_transpose]
      simp only [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same, LinearMap.comp_apply]
    simp only [map_sub, map_add, LinearMap.add_apply, inner_sub_left, inner_sub_right,
      inner_add_right, hcross, hcross', hquad]
    ring
  have hRHS :
      ⟪z - K.toEuclideanLin r, P⁻¹.toEuclideanLin (z - K.toEuclideanLin r)⟫_ℝ +
          ⟪r, S⁻¹.toEuclideanLin r⟫_ℝ =
        ⟪r, S₂⁻¹.toEuclideanLin r⟫_ℝ - 2 * ⟪z, (Hᵀ * S₂⁻¹).toEuclideanLin r⟫_ℝ +
          ⟪z, (S₁⁻¹ + Hᵀ * S₂⁻¹ * H).toEuclideanLin z⟫_ℝ := by
    have hPK_lin : P⁻¹.toEuclideanLin (K.toEuclideanLin r) = (Hᵀ * S₂⁻¹).toEuclideanLin r := by
      rw [← LinearMap.comp_apply, ← Matrix.toLpLin_mul_same, hPK]
    have hcross : ⟪K.toEuclideanLin r, P⁻¹.toEuclideanLin z⟫_ℝ =
        ⟪z, (Hᵀ * S₂⁻¹).toEuclideanLin r⟫_ℝ := by
      rw [inner_toEuclideanLin_comm hP.inv.isHermitian, hPK_lin]
    have hquad : ⟪K.toEuclideanLin r, P⁻¹.toEuclideanLin (K.toEuclideanLin r)⟫_ℝ =
        ⟪r, (Kᵀ * Hᵀ * S₂⁻¹).toEuclideanLin r⟫_ℝ := by
      rw [hPK_lin, inner_toEuclideanLin_transpose]
      simp only [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same, LinearMap.comp_apply]
    have hrsum : ⟪r, (Kᵀ * Hᵀ * S₂⁻¹).toEuclideanLin r⟫_ℝ + ⟪r, S⁻¹.toEuclideanLin r⟫_ℝ =
        ⟪r, S₂⁻¹.toEuclideanLin r⟫_ℝ := by
      rw [← inner_add_right, ← LinearMap.add_apply, ← map_add, hS_eq]
    calc
      ⟪z - K.toEuclideanLin r, P⁻¹.toEuclideanLin (z - K.toEuclideanLin r)⟫_ℝ +
          ⟪r, S⁻¹.toEuclideanLin r⟫_ℝ
          = ⟪z, P⁻¹.toEuclideanLin z⟫_ℝ - ⟪K.toEuclideanLin r, P⁻¹.toEuclideanLin z⟫_ℝ -
              (⟪z, P⁻¹.toEuclideanLin (K.toEuclideanLin r)⟫_ℝ -
                ⟪K.toEuclideanLin r, P⁻¹.toEuclideanLin (K.toEuclideanLin r)⟫_ℝ) +
            ⟪r, S⁻¹.toEuclideanLin r⟫_ℝ := by
        simp only [map_sub, inner_sub_left, inner_sub_right]
      _ = ⟪z, (S₁⁻¹ + Hᵀ * S₂⁻¹ * H).toEuclideanLin z⟫_ℝ - ⟪z, (Hᵀ * S₂⁻¹).toEuclideanLin r⟫_ℝ -
              (⟪z, (Hᵀ * S₂⁻¹).toEuclideanLin r⟫_ℝ - ⟪r, (Kᵀ * Hᵀ * S₂⁻¹).toEuclideanLin r⟫_ℝ) +
            ⟪r, S⁻¹.toEuclideanLin r⟫_ℝ := by
        rw [hquad, hcross, hPK_lin, show P⁻¹ = S₁⁻¹ + Hᵀ * S₂⁻¹ * H from
          inv_gaussianBayesCov_eq_precision H hS₁ hS₂]
      _ = ⟪r, S₂⁻¹.toEuclideanLin r⟫_ℝ - 2 * ⟪z, (Hᵀ * S₂⁻¹).toEuclideanLin r⟫_ℝ +
            ⟪z, (S₁⁻¹ + Hᵀ * S₂⁻¹ * H).toEuclideanLin z⟫_ℝ := by
        linarith [hrsum]
  rw [hyx, hxpost, hLHS, hRHS]

/-- Determinant factorization `(H * S₁ * Hᵀ + S₂).det * (gaussianBayesCov H S₁ S₂).det =
S₁.det * S₂.det` for positive-definite `S₁` and `S₂`. -/
private lemma det_innov_mul_gaussianBayesCov (H : Matrix (Fin dY) (Fin dX) ℝ)
    {S₁ : Matrix (Fin dX) (Fin dX) ℝ} {S₂ : Matrix (Fin dY) (Fin dY) ℝ}
    (hS₁ : S₁.PosDef) (hS₂ : S₂.PosDef) :
    (H * S₁ * Hᵀ + S₂).det * (gaussianBayesCov H S₁ S₂).det = S₁.det * S₂.det := by
  set S := H * S₁ * Hᵀ + S₂
  set B := Matrix.fromBlocks S₁ (S₁ * Hᵀ) (H * S₁) S
  have hS : S.PosDef := posDef_kalmanInnovCov H hS₁.posSemidef hS₂
  let : Invertible S₁ := hS₁.isUnit.invertible
  let : Invertible S := hS.isUnit.invertible
  have hB1 : B.det = S₁.det * S₂.det := by
    rw [Matrix.det_fromBlocks₁₁]
    congr 2
    have hmul : H * S₁ * ⅟S₁ * (S₁ * Hᵀ) = H * S₁ * Hᵀ := by
      calc
        H * S₁ * ⅟S₁ * (S₁ * Hᵀ) = H * (S₁ * (⅟S₁ * S₁)) * Hᵀ := by
          simp only [Matrix.mul_assoc]
        _ = H * S₁ * Hᵀ := by rw [invOf_mul_self, Matrix.mul_one]
    rw [hmul]
    exact add_sub_cancel_left (H * S₁ * Hᵀ) S₂
  have hB2 : B.det = S.det * (gaussianBayesCov H S₁ S₂).det := by
    rw [Matrix.det_fromBlocks₂₂, Matrix.invOf_eq_nonsing_inv, gaussianBayesCov_eq_sub,
      gaussianBayesGain_eq_mul_inv]
    simp only [S, Matrix.mul_assoc]
  exact hB2.symm.trans hB1

/-- Exact Bayesian density factorization `p(y | x) * p(x) = p(y) * p(x | y)` in terms of
`TauCeti.Probability.multivariateGaussianPDFReal` for positive-definite `S₁` and `S₂`. -/
theorem multivariateGaussianPDFReal_bayes_factorization (H : Matrix (Fin dY) (Fin dX) ℝ)
    (μ₁ : EuclideanSpace ℝ (Fin dX)) {S₁ : Matrix (Fin dX) (Fin dX) ℝ}
    (μ₂ : EuclideanSpace ℝ (Fin dY)) {S₂ : Matrix (Fin dY) (Fin dY) ℝ}
    (hS₁ : S₁.PosDef) (hS₂ : S₂.PosDef)
    (x : EuclideanSpace ℝ (Fin dX)) (y : EuclideanSpace ℝ (Fin dY)) :
    TauCeti.Probability.multivariateGaussianPDFReal (H.toEuclideanLin x + μ₂) S₂ y *
        TauCeti.Probability.multivariateGaussianPDFReal μ₁ S₁ x =
      TauCeti.Probability.multivariateGaussianPDFReal (H.toEuclideanLin μ₁ + μ₂)
          (H * S₁ * Hᵀ + S₂) y *
        TauCeti.Probability.multivariateGaussianPDFReal
          (gaussianBayesMean H μ₁ S₁ μ₂ S₂ y) (gaussianBayesCov H S₁ S₂) x := by
  set S := H * S₁ * Hᵀ + S₂
  set P := gaussianBayesCov H S₁ S₂
  have hS : S.PosDef := posDef_kalmanInnovCov H hS₁.posSemidef hS₂
  have hP : P.PosDef := posDef_gaussianBayesCov H hS₁ hS₂
  have hdet_rpow :
      S₂.det ^ (-(1 : ℝ) / 2) * S₁.det ^ (-(1 : ℝ) / 2) =
        S.det ^ (-(1 : ℝ) / 2) * P.det ^ (-(1 : ℝ) / 2) := by
    rw [← Real.mul_rpow hS₂.det_pos.le hS₁.det_pos.le,
      ← Real.mul_rpow hS.det_pos.le hP.det_pos.le, mul_comm S₂.det S₁.det,
      det_innov_mul_gaussianBayesCov H hS₁ hS₂]
  have hquad := gaussianBayes_quadratic_completion H μ₁ μ₂ hS₁ hS₂ x y
  have hexp :
      exp (-⟪y - (H.toEuclideanLin x + μ₂),
          S₂⁻¹.toEuclideanLin (y - (H.toEuclideanLin x + μ₂))⟫_ℝ / 2) *
        exp (-⟪x - μ₁, S₁⁻¹.toEuclideanLin (x - μ₁)⟫_ℝ / 2) =
      exp (-⟪y - (H.toEuclideanLin μ₁ + μ₂),
          S⁻¹.toEuclideanLin (y - (H.toEuclideanLin μ₁ + μ₂))⟫_ℝ / 2) *
        exp (-⟪x - gaussianBayesMean H μ₁ S₁ μ₂ S₂ y,
          P⁻¹.toEuclideanLin (x - gaussianBayesMean H μ₁ S₁ μ₂ S₂ y)⟫_ℝ / 2) := by
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1
    simp only [sub_add_eq_sub_sub] at hquad ⊢
    linarith [hquad]
  simp only [TauCeti.Probability.multivariateGaussianPDFReal_def]
  calc
    (2 * π) ^ (-(Fintype.card (Fin dY) : ℝ) / 2) * S₂.det ^ (-(1 : ℝ) / 2) *
          exp (-⟪y - (H.toEuclideanLin x + μ₂),
            S₂⁻¹.toEuclideanLin (y - (H.toEuclideanLin x + μ₂))⟫_ℝ / 2) *
        ((2 * π) ^ (-(Fintype.card (Fin dX) : ℝ) / 2) * S₁.det ^ (-(1 : ℝ) / 2) *
          exp (-⟪x - μ₁, S₁⁻¹.toEuclideanLin (x - μ₁)⟫_ℝ / 2))
        = (2 * π) ^ (-(Fintype.card (Fin dY) : ℝ) / 2) *
            (2 * π) ^ (-(Fintype.card (Fin dX) : ℝ) / 2) *
            (S₂.det ^ (-(1 : ℝ) / 2) * S₁.det ^ (-(1 : ℝ) / 2)) *
            (exp (-⟪y - (H.toEuclideanLin x + μ₂),
              S₂⁻¹.toEuclideanLin (y - (H.toEuclideanLin x + μ₂))⟫_ℝ / 2) *
              exp (-⟪x - μ₁, S₁⁻¹.toEuclideanLin (x - μ₁)⟫_ℝ / 2)) := by ring
    _ = (2 * π) ^ (-(Fintype.card (Fin dY) : ℝ) / 2) *
            (2 * π) ^ (-(Fintype.card (Fin dX) : ℝ) / 2) *
            (S.det ^ (-(1 : ℝ) / 2) * P.det ^ (-(1 : ℝ) / 2)) *
            (exp (-⟪y - (H.toEuclideanLin μ₁ + μ₂),
              S⁻¹.toEuclideanLin (y - (H.toEuclideanLin μ₁ + μ₂))⟫_ℝ / 2) *
              exp (-⟪x - gaussianBayesMean H μ₁ S₁ μ₂ S₂ y,
                P⁻¹.toEuclideanLin (x - gaussianBayesMean H μ₁ S₁ μ₂ S₂ y)⟫_ℝ / 2)) := by
      rw [hdet_rpow, hexp]
    _ = _ := by ring

private lemma inner_sumEquivProd_symm {ι κ : Type*} [Fintype ι] [Fintype κ]
    (t : EuclideanSpace ℝ (ι ⊕ κ)) (p : EuclideanSpace ℝ ι × EuclideanSpace ℝ κ) :
    ⟪t, EuclideanSpace.sumEquivProd.symm p⟫_ℝ =
      ⟪(EuclideanSpace.sumEquivProd t).1, p.1⟫_ℝ +
        ⟪(EuclideanSpace.sumEquivProd t).2, p.2⟫_ℝ := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fintype.sum_sum_type]
  rfl

private lemma fromBlocks_zero_posSemidef {ι κ : Type*} [Finite ι] [Finite κ]
    {S₁ : Matrix ι ι ℝ} {S₂ : Matrix κ κ ℝ} (hS₁ : S₁.PosSemidef) (hS₂ : S₂.PosSemidef) :
    (Matrix.fromBlocks S₁ 0 0 S₂).PosSemidef := by
  let := Fintype.ofFinite ι
  let := Fintype.ofFinite κ
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun v => ?_
  · simp only [Matrix.isHermitian_iff_isSymm, Matrix.IsSymm, Matrix.fromBlocks_transpose,
      Matrix.transpose_zero, hS₁.isHermitian.isSymm.eq, hS₂.isHermitian.isSymm.eq]
  · rw [← Sum.elim_comp_inl_inr v, Matrix.fromBlocks_mulVec]
    simp only [Matrix.zero_mulVec, add_zero, zero_add, Matrix.dotProduct_block,
      Sum.elim_comp_inl, Sum.elim_comp_inr]
    exact add_nonneg (hS₁.dotProduct_mulVec_nonneg _) (hS₂.dotProduct_mulVec_nonneg _)

private lemma hasLaw_sumEquivProd_symm_of_indep {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {μ₁ : EuclideanSpace ℝ (Fin dX)} {S₁ : Matrix (Fin dX) (Fin dX) ℝ}
    {μ₂ : EuclideanSpace ℝ (Fin dY)} {S₂ : Matrix (Fin dY) (Fin dY) ℝ}
    {X : Ω → EuclideanSpace ℝ (Fin dX)} {ε : Ω → EuclideanSpace ℝ (Fin dY)}
    (hS₁ : S₁.PosSemidef) (hS₂ : S₂.PosSemidef)
    (hX : HasLaw X (multivariateGaussian μ₁ S₁) P)
    (hε : HasLaw ε (multivariateGaussian μ₂ S₂) P) (hind : X ⟂ᵢ[P] ε) :
    HasLaw (fun ω => EuclideanSpace.sumEquivProd.symm (X ω, ε ω))
      (multivariateGaussian (EuclideanSpace.sumEquivProd.symm (μ₁, μ₂))
        (Matrix.fromBlocks S₁ 0 0 S₂)) P := by
  have : IsProbabilityMeasure P := hX.isProbabilityMeasure
  have hprod := hind.hasLaw_prod hX hε
  have hmeas : Measurable (EuclideanSpace.sumEquivProd (𝕜 := ℝ) (ι := Fin dX) (κ := Fin dY)).symm :=
    EuclideanSpace.sumEquivProd.symm.continuous.measurable
  refine ⟨hmeas.aemeasurable.comp_aemeasurable hprod.aemeasurable, ?_⟩
  have hmap : P.map (fun ω => EuclideanSpace.sumEquivProd.symm (X ω, ε ω)) =
      ((multivariateGaussian μ₁ S₁).prod (multivariateGaussian μ₂ S₂)).map
        EuclideanSpace.sumEquivProd.symm := by
    rw [← hprod.map_eq, AEMeasurable.map_map_of_aemeasurable hmeas.aemeasurable hprod.aemeasurable]
    rfl
  rw [hmap]
  apply Measure.ext_of_charFun
  funext t
  set t₁ := (EuclideanSpace.sumEquivProd t).1
  set t₂ := (EuclideanSpace.sumEquivProd t).2
  have hS₀ : (Matrix.fromBlocks S₁ 0 0 S₂).PosSemidef := fromBlocks_zero_posSemidef hS₁ hS₂
  have hcfL : charFun (((multivariateGaussian μ₁ S₁).prod (multivariateGaussian μ₂ S₂)).map
      EuclideanSpace.sumEquivProd.symm) t =
      charFun (multivariateGaussian μ₁ S₁) t₁ * charFun (multivariateGaussian μ₂ S₂) t₂ := by
    rw [charFun_apply, integral_map hmeas.aemeasurable (by fun_prop)]
    have hfn : (fun p : EuclideanSpace ℝ (Fin dX) × EuclideanSpace ℝ (Fin dY) =>
        cexp (⟪EuclideanSpace.sumEquivProd.symm p, t⟫_ℝ * Complex.I)) =
        fun p => cexp (⟪p.1, t₁⟫_ℝ * Complex.I) * cexp (⟪p.2, t₂⟫_ℝ * Complex.I) := by
      funext p
      rw [real_inner_comm t (EuclideanSpace.sumEquivProd.symm p), inner_sumEquivProd_symm,
        real_inner_comm p.1 t₁, real_inner_comm p.2 t₂, Complex.ofReal_add, add_mul,
        Complex.exp_add]
    rw [hfn, MeasureTheory.integral_prod_mul (fun x => cexp (⟪x, t₁⟫_ℝ * Complex.I))
      (fun y => cexp (⟪y, t₂⟫_ℝ * Complex.I)), charFun_apply, charFun_apply]
  have hdot : t ⬝ᵥ (Matrix.fromBlocks S₁ 0 0 S₂) *ᵥ t =
      t₁ ⬝ᵥ S₁ *ᵥ t₁ + t₂ ⬝ᵥ S₂ *ᵥ t₂ := by
    have ht : t.ofLp = Sum.elim t₁.ofLp t₂.ofLp := by
      ext (i | j) <;> rfl
    rw [ht, Matrix.fromBlocks_mulVec]
    simp only [Matrix.zero_mulVec, add_zero, zero_add, Matrix.dotProduct_block,
      Sum.elim_comp_inl, Sum.elim_comp_inr]
  rw [hcfL, charFun_multivariateGaussian hS₁, charFun_multivariateGaussian hS₂,
    charFun_multivariateGaussian hS₀, ← Complex.exp_add, inner_sumEquivProd_symm, hdot]
  congr 1
  simp only [Complex.ofReal_add]
  ring

/-- Joint multivariate Gaussian law of `(X, H X + ε)` when `X` and `ε` are independent
multivariate Gaussians with positive-semidefinite covariances `S₁` and `S₂`. -/
theorem hasLaw_prod_linearGaussianObs {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (H : Matrix (Fin dY) (Fin dX) ℝ)
    {μ₁ : EuclideanSpace ℝ (Fin dX)} {S₁ : Matrix (Fin dX) (Fin dX) ℝ}
    {μ₂ : EuclideanSpace ℝ (Fin dY)} {S₂ : Matrix (Fin dY) (Fin dY) ℝ}
    {X : Ω → EuclideanSpace ℝ (Fin dX)} {ε : Ω → EuclideanSpace ℝ (Fin dY)}
    (hS₁ : S₁.PosSemidef) (hS₂ : S₂.PosSemidef)
    (hX : HasLaw X (multivariateGaussian μ₁ S₁) P)
    (hε : HasLaw ε (multivariateGaussian μ₂ S₂) P) (hind : X ⟂ᵢ[P] ε) :
    HasLaw
      (fun ω => EuclideanSpace.sumEquivProd.symm (X ω, H.toEuclideanLin (X ω) + ε ω))
      (multivariateGaussian (EuclideanSpace.sumEquivProd.symm (μ₁, H.toEuclideanLin μ₁ + μ₂))
        (Matrix.fromBlocks S₁ (S₁ * Hᵀ) (H * S₁) (H * S₁ * Hᵀ + S₂))) P := by
  have hZ₀ := hasLaw_sumEquivProd_symm_of_indep hS₁ hS₂ hX hε hind
  have hS₀ : (Matrix.fromBlocks S₁ 0 0 S₂).PosSemidef := fromBlocks_zero_posSemidef hS₁ hS₂
  set L : Matrix (Fin dX ⊕ Fin dY) (Fin dX ⊕ Fin dY) ℝ := Matrix.fromBlocks 1 0 H 1
  have hL_apply : ∀ p : EuclideanSpace ℝ (Fin dX) × EuclideanSpace ℝ (Fin dY),
      L.toEuclideanLin (EuclideanSpace.sumEquivProd.symm p) =
        EuclideanSpace.sumEquivProd.symm (p.1, H.toEuclideanLin p.1 + p.2) := by
    intro p
    have hp : (EuclideanSpace.sumEquivProd.symm p).ofLp = Sum.elim p.1.ofLp p.2.ofLp := by
      ext (i | j) <;> rfl
    ext (i | j)
    · change (L *ᵥ (EuclideanSpace.sumEquivProd.symm p).ofLp) (Sum.inl i) = p.1.ofLp i
      rw [hp, Matrix.fromBlocks_mulVec]
      simp
    · change (L *ᵥ (EuclideanSpace.sumEquivProd.symm p).ofLp) (Sum.inr j) =
        (H *ᵥ p.1.ofLp) j + p.2.ofLp j
      rw [hp, Matrix.fromBlocks_mulVec]
      simp
  have hL_cov : L * Matrix.fromBlocks S₁ 0 0 S₂ * Lᵀ =
      Matrix.fromBlocks S₁ (S₁ * Hᵀ) (H * S₁) (H * S₁ * Hᵀ + S₂) := by
    simp only [L, Matrix.fromBlocks_transpose, Matrix.transpose_one, Matrix.transpose_zero,
      Matrix.fromBlocks_multiply, Matrix.one_mul, Matrix.mul_one, Matrix.zero_mul,
      Matrix.mul_zero, add_zero, zero_add, Matrix.mul_assoc]
  have haff := TauCeti.Probability.map_affine_multivariateGaussian
    (EuclideanSpace.sumEquivProd.symm (μ₁, μ₂)) hS₀ L 0
  simp only [add_zero, hL_apply, hL_cov] at haff
  have hL_meas :
      Measurable (fun x : EuclideanSpace ℝ (Fin dX ⊕ Fin dY) => L.toEuclideanLin x) :=
    L.toEuclideanLin.continuous_of_finiteDimensional.measurable
  have hcomp := HasLaw.comp ⟨hL_meas.aemeasurable, haff⟩ hZ₀
  simpa only [Function.comp_def, hL_apply] using hcomp

/-- Bayesian conditioning of a multivariate Gaussian prior under a linear-Gaussian observation
`Y = H X + ε`: for positive-semidefinite `S₁` and positive-definite `S₂`, the regular
conditional distribution of `X` given `Y` equals `N(gaussianBayesMean ..., gaussianBayesCov ...)`
almost everywhere under the law of `Y`. -/
theorem condDistrib_linearGaussianObs_ae_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] (H : Matrix (Fin dY) (Fin dX) ℝ)
    {μ₁ : EuclideanSpace ℝ (Fin dX)} {S₁ : Matrix (Fin dX) (Fin dX) ℝ}
    {μ₂ : EuclideanSpace ℝ (Fin dY)} {S₂ : Matrix (Fin dY) (Fin dY) ℝ}
    {X : Ω → EuclideanSpace ℝ (Fin dX)} {ε : Ω → EuclideanSpace ℝ (Fin dY)}
    (hS₁ : S₁.PosSemidef) (hS₂ : S₂.PosDef)
    (hX : HasLaw X (multivariateGaussian μ₁ S₁) P)
    (hε : HasLaw ε (multivariateGaussian μ₂ S₂) P) (hind : X ⟂ᵢ[P] ε) :
    condDistrib X (fun ω => H.toEuclideanLin (X ω) + ε ω) P =ᵐ[
        P.map (fun ω => H.toEuclideanLin (X ω) + ε ω)]
      fun y => multivariateGaussian (gaussianBayesMean H μ₁ S₁ μ₂ S₂ y)
        (gaussianBayesCov H S₁ S₂) := by
  set Z : Ω → EuclideanSpace ℝ (Fin dX ⊕ Fin dY) :=
    fun ω => EuclideanSpace.sumEquivProd.symm (X ω, H.toEuclideanLin (X ω) + ε ω)
  set m : EuclideanSpace ℝ (Fin dX ⊕ Fin dY) :=
    EuclideanSpace.sumEquivProd.symm (μ₁, H.toEuclideanLin μ₁ + μ₂)
  set S : Matrix (Fin dX ⊕ Fin dY) (Fin dX ⊕ Fin dY) ℝ :=
    Matrix.fromBlocks S₁ (S₁ * Hᵀ) (H * S₁) (H * S₁ * Hᵀ + S₂)
  have hZ : HasLaw Z (multivariateGaussian m S) P :=
    hasLaw_prod_linearGaussianObs H hS₁ hS₂.posSemidef hX hε hind
  have hS : S.PosSemidef := by
    let L : Matrix (Fin dX ⊕ Fin dY) (Fin dX ⊕ Fin dY) ℝ := Matrix.fromBlocks 1 0 H 1
    have hL_cov : L * Matrix.fromBlocks S₁ 0 0 S₂ * Lᵀ = S := by
      simp only [L, S, Matrix.fromBlocks_transpose, Matrix.transpose_one, Matrix.transpose_zero,
        Matrix.fromBlocks_multiply, Matrix.one_mul, Matrix.mul_one, Matrix.zero_mul,
        Matrix.mul_zero, add_zero, zero_add, Matrix.mul_assoc]
    rw [← hL_cov]
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      (fromBlocks_zero_posSemidef hS₁ hS₂.posSemidef).mul_mul_conjTranspose_same L
  have hcond := TauCeti.Probability.condDistrib_multivariateGaussian Z m hZ hS
  have hZ1 : (fun ω => (EuclideanSpace.sumEquivProd (Z ω)).1) = X := by
    funext ω
    simp [Z]
  have hZ2 : (fun ω => (EuclideanSpace.sumEquivProd (Z ω)).2) =
      fun ω => H.toEuclideanLin (X ω) + ε ω := by
    funext ω
    simp [Z]
  rw [hZ1, hZ2] at hcond
  have hS11 : S.submatrix Sum.inl Sum.inl = S₁ := by
    rw [← Matrix.toBlocks₁₁_eq_submatrix, Matrix.toBlocks_fromBlocks₁₁]
  have hS12 : S.submatrix Sum.inl Sum.inr = S₁ * Hᵀ := by
    rw [← Matrix.toBlocks₁₂_eq_submatrix, Matrix.toBlocks_fromBlocks₁₂]
  have hS21 : S.submatrix Sum.inr Sum.inl = H * S₁ := by
    rw [← Matrix.toBlocks₂₁_eq_submatrix, Matrix.toBlocks_fromBlocks₂₁]
  have hS22 : S.submatrix Sum.inr Sum.inr = H * S₁ * Hᵀ + S₂ := by
    rw [← Matrix.toBlocks₂₂_eq_submatrix, Matrix.toBlocks_fromBlocks₂₂]
  have hS22_pd : (S.submatrix Sum.inr Sum.inr).PosDef := by
    rw [hS22]
    exact posDef_kalmanInnovCov H hS₁ hS₂
  refine hcond.trans (Filter.Eventually.of_forall fun y => ?_)
  rw [EuclideanSpace.gaussianCondKernel_apply,
    EuclideanSpace.gaussianCondMean_of_posDef m hS22_pd y,
    Matrix.gaussianCondCov_of_posDef hS22_pd]
  have hm1 : (EuclideanSpace.sumEquivProd m).1 = μ₁ := by simp [m]
  have hm2 : (EuclideanSpace.sumEquivProd m).2 = H.toEuclideanLin μ₁ + μ₂ := by simp [m]
  dsimp only
  rw [hm1, hm2, hS11, hS12, hS21, hS22, sub_add_eq_sub_sub, gaussianBayesMean_def,
    gaussianBayesGain_eq_mul_inv, gaussianBayesCov_eq_sub, gaussianBayesGain_eq_mul_inv]
  simp only [Matrix.mul_assoc]

end GaussianBayes

end Papers.arxiv_2607_26552
