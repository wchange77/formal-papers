module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Martin Bubel, Jochen Schmid, Maximilian
   Carmesin, Volodymyr Kozachynskyi, Erik Esche, Michael Bortz, "Cubature-based uncertainty
   estimation for nonlinear regression models", arXiv:2409.08756 (v1),
   https://arxiv.org/abs/2409.08756. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.Quadrature.GaussianCubature.Basic
public import PaperLib.NumericalAnalysis.Quadrature.GaussianCubature.LuDarmofal
public import PaperLib.NumericalAnalysis.Quadrature.GaussianCubature.McNameeStenger
public import Papers.arxiv_2409_08756.Models

import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Prediction Uncertainty and Cubature-Based Approximations

Formalization of Sections 1 and 2 of Bubel et al., "Cubature-based uncertainty estimation for
nonlinear regression models" (`arXiv:2409.08756v1`):

1. **Least-squares estimation and predictive distribution
   (`\eqref{eq:leastsquares}`–`\eqref{eq:expected-prediction}`)**:
   `stackedModel`, `sseLoss`, `IsLeastSquaresEstimate`, `IsUniqueLeastSquaresEstimate`,
   `expectedPrediction`, `predictionUncertainty`, nonnegativity, and the variance-shift identity
   `predictionUncertainty_eq_integral_sq_sub_sq`.
2. **Monte Carlo approximation (`\eqref{eq:montecarlomean}`–`\eqref{eq:montecarlovariance}`)**:
   `mcExpectedPrediction` and `mcPredictionUncertainty`.
3. **Linearization approximation
   (`\eqref{eq:linearizedmodel}`–`\eqref{eq:linearizationvariance}`)**:
   `linearizedModel`, `stackedJacobian`, `informationMatrix`, `linearizedLsEstimate`,
   `linearizedPredictionUncertainty`, global unique optimality of `linearizedLsEstimate` under
   invertibility of the information matrix (`isUniqueLeastSquaresEstimate_linearizedModel`), and
   exact Gaussian prediction variance
   (`variance_linearizedModel_eq_linearizedPredictionUncertainty`).
4. **Cubature-based approximations (`\eqref{eq:cubature-formula}`–`\eqref{eq:N_LD}`)**:
   `perturbedPrediction`, `cubatureExpectedPrediction`, `cubaturePredictionUncertainty`,
   fifth-degree polynomial exactness
   (`cubaturePredictionUncertainty_eq_predictionUncertainty_of_poly`), and specializations to
   Julier–Uhlmann sigma points (`spPredictionUncertainty`, $2n + 1$ nodes), McNamee–Stenger
   (`msPredictionUncertainty`, $2n^2 + 1$ nodes), and Lu–Darmofal (`ldPredictionUncertainty`,
   $n^2 + 3n + 3$ nodes).

## Main declarations

- `Papers.arxiv_2409_08756.stackedModel`, `sseLoss`, `IsLeastSquaresEstimate`,
  `IsUniqueLeastSquaresEstimate`.
- `expectedPrediction`, `predictionUncertainty`, `predictionUncertainty_nonneg`,
  `predictionUncertainty_eq_integral_sq_sub_sq`.
- `mcExpectedPrediction`, `mcPredictionUncertainty`, `mcPredictionUncertainty_nonneg`.
- `linearizedModel`, `stackedJacobian`, `informationMatrix`, `linearizedLsEstimate`,
  `linearizedPredictionUncertainty`, `isUniqueLeastSquaresEstimate_linearizedModel`,
  `variance_linearizedModel_eq_linearizedPredictionUncertainty`.
- `perturbedPrediction`, `cubatureExpectedPrediction`, `cubaturePredictionUncertainty`,
  `cubaturePredictionUncertainty_eq_predictionUncertainty_of_poly`.
- `spExpectedPrediction`, `spPredictionUncertainty`, `msExpectedPrediction`,
  `msPredictionUncertainty`, `ldExpectedPrediction`, `ldPredictionUncertainty`.

## Source correspondence

- `text.tex`, Sections 1 and 2
  (`\eqref{eq:leastsquares}`–`\eqref{eq:N_LD}`).

## Formalization Notes

None in this module (the Lu--Darmofal diagonal denominator typo in Section 2.3.3 is documented in
`README.md#formalization-notes` and refuted in `Papers/arxiv_2409_08756/Errata.lean`).
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory PaperLib
open scoped Matrix MatrixOrder InnerProductSpace

namespace Papers.arxiv_2409_08756

/-! ### 1. Model Stack, Sum of Squared Errors, and Least-Squares Estimators -/

/-- Stacked model prediction vector $\tilde{f}(\tilde{x}, \theta) \in \mathbb{R}^n$ at an
$n$-point experimental design $\tilde{x} = (x_1, \dots, x_n)$. -/
def stackedModel {X Θ : Type*} {n : ℕ} (f : X → Θ → ℝ) (xDesign : Fin n → X) (θ : Θ) :
    EuclideanSpace ℝ (Fin n) :=
  (WithLp.equiv 2 (Fin n → ℝ)).symm fun i ↦ f (xDesign i) θ

/-- Definitional unfolding of `stackedModel`. -/
theorem stackedModel_def {X Θ : Type*} {n : ℕ} (f : X → Θ → ℝ) (xDesign : Fin n → X) (θ : Θ) :
    stackedModel f xDesign θ = (WithLp.equiv 2 (Fin n → ℝ)).symm fun i ↦ f (xDesign i) θ :=
  rfl

/-- Coordinate evaluation of `stackedModel`. -/
@[simp, grind =]
theorem stackedModel_apply {X Θ : Type*} {n : ℕ} (f : X → Θ → ℝ) (xDesign : Fin n → X)
    (θ : Θ) (i : Fin n) :
    stackedModel f xDesign θ i = f (xDesign i) θ :=
  rfl

/-- Sum-of-squared-errors loss
$S_{\tilde{x}, \tilde{y}}(\theta) = \sum_{i=1}^n (y_i - f(x_i, \theta))^2$. -/
def sseLoss {X Θ : Type*} {n : ℕ} (f : X → Θ → ℝ) (xDesign : Fin n → X)
    (y : EuclideanSpace ℝ (Fin n)) (θ : Θ) : ℝ :=
  ∑ i : Fin n, (y i - f (xDesign i) θ) ^ 2

/-- Definitional unfolding of `sseLoss`. -/
theorem sseLoss_def {X Θ : Type*} {n : ℕ} (f : X → Θ → ℝ) (xDesign : Fin n → X)
    (y : EuclideanSpace ℝ (Fin n)) (θ : Θ) :
    sseLoss f xDesign y θ = ∑ i : Fin n, (y i - f (xDesign i) θ) ^ 2 :=
  rfl

/-- `sseLoss` is nonnegative. -/
theorem sseLoss_nonneg {X Θ : Type*} {n : ℕ} (f : X → Θ → ℝ) (xDesign : Fin n → X)
    (y : EuclideanSpace ℝ (Fin n)) (θ : Θ) :
    0 ≤ sseLoss f xDesign y θ :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- `sseLoss` equals the squared Euclidean residual norm
$\|y - \tilde{f}(\tilde{x}, \theta)\|^2$. -/
theorem sseLoss_eq_norm_sq {X Θ : Type*} {n : ℕ} (f : X → Θ → ℝ) (xDesign : Fin n → X)
    (y : EuclideanSpace ℝ (Fin n)) (θ : Θ) :
    sseLoss f xDesign y θ = ‖y - stackedModel f xDesign θ‖ ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, sseLoss_def]
  rfl

/-- Predicate stating that $\hat{\theta}$ is a global least-squares parameter estimate for $f$ on
$(\tilde{x}, \tilde{y})$. -/
def IsLeastSquaresEstimate {X Θ : Type*} {n : ℕ} (f : X → Θ → ℝ) (xDesign : Fin n → X)
    (y : EuclideanSpace ℝ (Fin n)) (θhat : Θ) : Prop :=
  ∀ θ : Θ, sseLoss f xDesign y θhat ≤ sseLoss f xDesign y θ

/-- Characterization of `IsLeastSquaresEstimate`. -/
theorem isLeastSquaresEstimate_iff {X Θ : Type*} {n : ℕ} (f : X → Θ → ℝ) (xDesign : Fin n → X)
    (y : EuclideanSpace ℝ (Fin n)) (θhat : Θ) :
    IsLeastSquaresEstimate f xDesign y θhat ↔
      ∀ θ : Θ, sseLoss f xDesign y θhat ≤ sseLoss f xDesign y θ :=
  Iff.rfl

/-- Predicate stating that $\hat{\theta}$ is the unique global least-squares parameter estimate for
$f$ on $(\tilde{x}, \tilde{y})$. -/
def IsUniqueLeastSquaresEstimate {X Θ : Type*} {n : ℕ} (f : X → Θ → ℝ) (xDesign : Fin n → X)
    (y : EuclideanSpace ℝ (Fin n)) (θhat : Θ) : Prop :=
  IsLeastSquaresEstimate f xDesign y θhat ∧
    ∀ θ : Θ, IsLeastSquaresEstimate f xDesign y θ → θ = θhat

/-- Any least-squares estimate coincides with the unique least-squares estimate. -/
theorem IsUniqueLeastSquaresEstimate.eq_of_isLeastSquaresEstimate {X Θ : Type*} {n : ℕ}
    {f : X → Θ → ℝ} {xDesign : Fin n → X} {y : EuclideanSpace ℝ (Fin n)} {θhat θ : Θ}
    (hu : IsUniqueLeastSquaresEstimate f xDesign y θhat)
    (hθ : IsLeastSquaresEstimate f xDesign y θ) :
    θ = θhat :=
  hu.2 θ hθ

/-! ### 2. Exact Expected Prediction and Prediction Uncertainty -/

/-- Exact expected prediction
$\mu_{\tilde{x}}(x) = \int_{\mathbb{R}^n} f(x, \hat{\theta}_f(\tilde{x}, \tilde{y}^* + z)) \, dp(z)$
under centered isotropic Gaussian measurement noise $\mathcal{N}(0, \sigma^2 I_n)$. -/
def expectedPrediction {X Θ : Type*} {n : ℕ} (f : X → Θ → ℝ)
    (θhat : (Fin n → X) → EuclideanSpace ℝ (Fin n) → Θ)
    (xDesign : Fin n → X) (θStar : Θ) (σ : ℝ) (x : X) : ℝ :=
  ∫ z : EuclideanSpace ℝ (Fin n),
    f x (θhat xDesign (stackedModel f xDesign θStar + z))
      ∂(Quadrature.isotropicGaussianMeasure (Fin n) σ)

/-- Definitional unfolding of `expectedPrediction`. -/
theorem expectedPrediction_def {X Θ : Type*} {n : ℕ} (f : X → Θ → ℝ)
    (θhat : (Fin n → X) → EuclideanSpace ℝ (Fin n) → Θ)
    (xDesign : Fin n → X) (θStar : Θ) (σ : ℝ) (x : X) :
    expectedPrediction f θhat xDesign θStar σ x =
      ∫ z : EuclideanSpace ℝ (Fin n),
        f x (θhat xDesign (stackedModel f xDesign θStar + z))
          ∂(Quadrature.isotropicGaussianMeasure (Fin n) σ) :=
  rfl

/-- Exact prediction uncertainty (variance)
$V_{\tilde{x}}(x) = \int_{\mathbb{R}^n}
  (f(x, \hat{\theta}_f(\tilde{x}, \tilde{y}^* + z)) - \mu_{\tilde{x}}(x))^2 \, dp(z)$. -/
def predictionUncertainty {X Θ : Type*} {n : ℕ} (f : X → Θ → ℝ)
    (θhat : (Fin n → X) → EuclideanSpace ℝ (Fin n) → Θ)
    (xDesign : Fin n → X) (θStar : Θ) (σ : ℝ) (x : X) : ℝ :=
  ∫ z : EuclideanSpace ℝ (Fin n),
    (f x (θhat xDesign (stackedModel f xDesign θStar + z)) -
      expectedPrediction f θhat xDesign θStar σ x) ^ 2
      ∂(Quadrature.isotropicGaussianMeasure (Fin n) σ)

/-- Definitional unfolding of `predictionUncertainty`. -/
theorem predictionUncertainty_def {X Θ : Type*} {n : ℕ} (f : X → Θ → ℝ)
    (θhat : (Fin n → X) → EuclideanSpace ℝ (Fin n) → Θ)
    (xDesign : Fin n → X) (θStar : Θ) (σ : ℝ) (x : X) :
    predictionUncertainty f θhat xDesign θStar σ x =
      ∫ z : EuclideanSpace ℝ (Fin n),
        (f x (θhat xDesign (stackedModel f xDesign θStar + z)) -
          expectedPrediction f θhat xDesign θStar σ x) ^ 2
          ∂(Quadrature.isotropicGaussianMeasure (Fin n) σ) :=
  rfl

/-- `predictionUncertainty` is nonnegative. -/
theorem predictionUncertainty_nonneg {X Θ : Type*} {n : ℕ} (f : X → Θ → ℝ)
    (θhat : (Fin n → X) → EuclideanSpace ℝ (Fin n) → Θ)
    (xDesign : Fin n → X) (θStar : Θ) (σ : ℝ) (x : X) :
    0 ≤ predictionUncertainty f θhat xDesign θStar σ x :=
  integral_nonneg fun _ ↦ sq_nonneg _

/-- Variance-shift identity
$\mathbb{E}[(G - \mathbb{E}[G])^2] = \mathbb{E}[G^2] - (\mathbb{E}[G])^2$ for
`predictionUncertainty` whenever $G$ and $G^2$ are integrable under
$\mathcal{N}(0, \sigma^2 I_n)$. -/
theorem predictionUncertainty_eq_integral_sq_sub_sq {X Θ : Type*} {n : ℕ} (f : X → Θ → ℝ)
    (θhat : (Fin n → X) → EuclideanSpace ℝ (Fin n) → Θ)
    (xDesign : Fin n → X) (θStar : Θ) (σ : ℝ) (x : X)
    (hint1 : Integrable (fun z : EuclideanSpace ℝ (Fin n) ↦
      f x (θhat xDesign (stackedModel f xDesign θStar + z)))
      (Quadrature.isotropicGaussianMeasure (Fin n) σ))
    (hint2 : Integrable (fun z : EuclideanSpace ℝ (Fin n) ↦
      f x (θhat xDesign (stackedModel f xDesign θStar + z)) ^ 2)
      (Quadrature.isotropicGaussianMeasure (Fin n) σ)) :
    predictionUncertainty f θhat xDesign θStar σ x =
      (∫ z : EuclideanSpace ℝ (Fin n),
        f x (θhat xDesign (stackedModel f xDesign θStar + z)) ^ 2
          ∂(Quadrature.isotropicGaussianMeasure (Fin n) σ)) -
        expectedPrediction f θhat xDesign θStar σ x ^ 2 := by
  let γ := Quadrature.isotropicGaussianMeasure (Fin n) σ
  let g : EuclideanSpace ℝ (Fin n) → ℝ :=
    fun z ↦ f x (θhat xDesign (stackedModel f xDesign θStar + z))
  let μ : ℝ := expectedPrediction f θhat xDesign θStar σ x
  have hint2' : Integrable (fun z ↦ g z ^ 2) γ := hint2
  have hexp : ∀ z : EuclideanSpace ℝ (Fin n),
      (g z - μ) ^ 2 = (g z ^ 2 - 2 * μ * g z) + μ ^ 2 := fun z ↦ by ring
  have h1 : Integrable (fun z ↦ 2 * μ * g z) γ := hint1.const_mul (2 * μ)
  have hsub : Integrable (fun z ↦ g z ^ 2 - 2 * μ * g z) γ := hint2'.sub h1
  have h2 : Integrable (fun _ : EuclideanSpace ℝ (Fin n) ↦ μ ^ 2) γ := integrable_const _
  change ∫ z, (g z - μ) ^ 2 ∂γ = (∫ z, g z ^ 2 ∂γ) - μ ^ 2
  simp_rw [hexp]
  rw [integral_add hsub h2, integral_sub hint2' h1, integral_const_mul,
    integral_const, probReal_univ, one_smul]
  have hμ : (∫ z, g z ∂γ) = μ := rfl
  rw [hμ]
  ring

/-! ### 3. Monte Carlo Mean and Variance Approximations -/

/-- Monte Carlo empirical expected prediction $\mu_{\tilde{x}}^{\mathrm{MC}}(x)$. -/
def mcExpectedPrediction {X Θ : Type*} {n Nmc : ℕ} (f : X → Θ → ℝ)
    (θhat : (Fin n → X) → EuclideanSpace ℝ (Fin n) → Θ)
    (xDesign : Fin n → X) (ySamples : Fin Nmc → EuclideanSpace ℝ (Fin n)) (x : X) : ℝ :=
  ((Nmc : ℝ))⁻¹ * ∑ i : Fin Nmc, f x (θhat xDesign (ySamples i))

/-- Monte Carlo empirical prediction uncertainty $V_{\tilde{x}}^{\mathrm{MC}}(x)$. -/
def mcPredictionUncertainty {X Θ : Type*} {n Nmc : ℕ} (f : X → Θ → ℝ)
    (θhat : (Fin n → X) → EuclideanSpace ℝ (Fin n) → Θ)
    (xDesign : Fin n → X) (ySamples : Fin Nmc → EuclideanSpace ℝ (Fin n)) (x : X) : ℝ :=
  ((Nmc : ℝ))⁻¹ * ∑ i : Fin Nmc,
    (f x (θhat xDesign (ySamples i)) - mcExpectedPrediction f θhat xDesign ySamples x) ^ 2

/-- `mcPredictionUncertainty` is nonnegative. -/
theorem mcPredictionUncertainty_nonneg {X Θ : Type*} {n Nmc : ℕ} (f : X → Θ → ℝ)
    (θhat : (Fin n → X) → EuclideanSpace ℝ (Fin n) → Θ)
    (xDesign : Fin n → X) (ySamples : Fin Nmc → EuclideanSpace ℝ (Fin n)) (x : X) :
    0 ≤ mcPredictionUncertainty f θhat xDesign ySamples x :=
  mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg Nmc)) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-! ### 4. Linearization Approximation -/

/-- Linearized regression model
$f_{\bar{\theta}}^{\mathrm{LIN}}(x, \theta) =
  f(x, \bar{\theta}) + J_f(x, \bar{\theta})(\theta - \bar{\theta})$. -/
def linearizedModel {X : Type*} {dp : ℕ} (f : X → (Fin dp → ℝ) → ℝ)
    (Jf : X → (Fin dp → ℝ) → Fin dp → ℝ) (θBar : Fin dp → ℝ)
    (x : X) (θ : Fin dp → ℝ) : ℝ :=
  f x θBar + ∑ j : Fin dp, Jf x θBar j * (θ j - θBar j)

/-- Definitional unfolding of `linearizedModel`. -/
theorem linearizedModel_def {X : Type*} {dp : ℕ} (f : X → (Fin dp → ℝ) → ℝ)
    (Jf : X → (Fin dp → ℝ) → Fin dp → ℝ) (θBar : Fin dp → ℝ) :
    linearizedModel f Jf θBar =
      fun x θ ↦ f x θBar + ∑ j : Fin dp, Jf x θBar j * (θ j - θBar j) :=
  rfl

/-- Stacked Jacobian matrix
$\tilde{J}_f(\tilde{x}, \bar{\theta}) \in \mathbb{R}^{n \times d_\theta}$. -/
def stackedJacobian {X : Type*} {n dp : ℕ} (Jf : X → (Fin dp → ℝ) → Fin dp → ℝ)
    (xDesign : Fin n → X) (θBar : Fin dp → ℝ) : Matrix (Fin n) (Fin dp) ℝ :=
  fun i j ↦ Jf (xDesign i) θBar j

/-- Definitional unfolding of `stackedJacobian`. -/
theorem stackedJacobian_def {X : Type*} {n dp : ℕ} (Jf : X → (Fin dp → ℝ) → Fin dp → ℝ)
    (xDesign : Fin n → X) (θBar : Fin dp → ℝ) :
    stackedJacobian Jf xDesign θBar = fun i j ↦ Jf (xDesign i) θBar j :=
  rfl

/-- Fisher information matrix
$M_f(\tilde{x}, \bar{\theta}) =
  \sigma^{-2} \tilde{J}_f(\tilde{x}, \bar{\theta})^T \tilde{J}_f(\tilde{x}, \bar{\theta})$. -/
def informationMatrix {X : Type*} {n dp : ℕ} (Jf : X → (Fin dp → ℝ) → Fin dp → ℝ)
    (xDesign : Fin n → X) (θBar : Fin dp → ℝ) (σ : ℝ) : Matrix (Fin dp) (Fin dp) ℝ :=
  (σ ^ 2)⁻¹ • ((stackedJacobian Jf xDesign θBar)ᵀ * stackedJacobian Jf xDesign θBar)

/-- Definitional unfolding of `informationMatrix`. -/
theorem informationMatrix_def {X : Type*} {n dp : ℕ} (Jf : X → (Fin dp → ℝ) → Fin dp → ℝ)
    (xDesign : Fin n → X) (θBar : Fin dp → ℝ) (σ : ℝ) :
    informationMatrix Jf xDesign θBar σ =
      (σ ^ 2)⁻¹ • ((stackedJacobian Jf xDesign θBar)ᵀ * stackedJacobian Jf xDesign θBar) :=
  rfl

/-- Closed-form least-squares estimator
$\hat{\theta}_{f_{\bar{\theta}}^{\mathrm{LIN}}}(\tilde{x}, \tilde{y})$
of the linearized model (`\eqref{eq:ls-estimate-linearized-model}`). -/
def linearizedLsEstimate {X : Type*} {n dp : ℕ} (f : X → (Fin dp → ℝ) → ℝ)
    (Jf : X → (Fin dp → ℝ) → Fin dp → ℝ) (xDesign : Fin n → X) (θBar : Fin dp → ℝ)
    (σ : ℝ) (y : EuclideanSpace ℝ (Fin n)) : Fin dp → ℝ :=
  fun j ↦ θBar j +
    (((informationMatrix Jf xDesign θBar σ)⁻¹ * (stackedJacobian Jf xDesign θBar)ᵀ).mulVec
      (fun i ↦ (σ ^ 2)⁻¹ * (y i - f (xDesign i) θBar))) j

/-- Linearization approximation
$V_{\tilde{x}, \tilde{y}}^{\mathrm{LIN}}(x) =
  J_f(x, \bar{\theta}) M_f(\tilde{x}, \bar{\theta})^{-1} J_f(x, \bar{\theta})^T$
to the prediction uncertainty (`\eqref{eq:linearizationvariance}`). -/
def linearizedPredictionUncertainty {X : Type*} {n dp : ℕ}
    (Jf : X → (Fin dp → ℝ) → Fin dp → ℝ) (xDesign : Fin n → X) (θBar : Fin dp → ℝ)
    (σ : ℝ) (x : X) : ℝ :=
  ∑ j : Fin dp, ∑ l : Fin dp,
    Jf x θBar j * (informationMatrix Jf xDesign θBar σ)⁻¹ j l * Jf x θBar l

/-- Pythagorean expansion of the sum-of-squares objective for `linearizedModel` around any
solution `θhat` to the normal equations
$J^T J (\hat{\theta} - \bar{\theta}) = J^T (y - \tilde{f}(\tilde{x}, \bar{\theta}))$. -/
theorem sseLoss_linearizedModel_expand {X : Type*} {n dp : ℕ} (f : X → (Fin dp → ℝ) → ℝ)
    (Jf : X → (Fin dp → ℝ) → Fin dp → ℝ) (xDesign : Fin n → X) (θBar : Fin dp → ℝ)
    (y : EuclideanSpace ℝ (Fin n)) (θhat θ : Fin dp → ℝ)
    (hnorm : (stackedJacobian Jf xDesign θBar)ᵀ.mulVec
        ((stackedJacobian Jf xDesign θBar).mulVec (θhat - θBar)) =
      (stackedJacobian Jf xDesign θBar)ᵀ.mulVec (fun i ↦ y i - f (xDesign i) θBar)) :
    sseLoss (linearizedModel f Jf θBar) xDesign y θ =
      sseLoss (linearizedModel f Jf θBar) xDesign y θhat +
        ∑ i : Fin n, ((stackedJacobian Jf xDesign θBar).mulVec (θ - θhat) i) ^ 2 := by
  let J := stackedJacobian Jf xDesign θBar
  have hres : ∀ i : Fin n,
      y i - linearizedModel f Jf θBar (xDesign i) θ =
        (y i - linearizedModel f Jf θBar (xDesign i) θhat) - J.mulVec (θ - θhat) i := by
    intro i
    simp only [linearizedModel, J, stackedJacobian, Matrix.mulVec, dotProduct, Pi.sub_apply]
    have hterm : ∀ j : Fin dp,
        Jf (xDesign i) θBar j * (θ j - θBar j) =
          Jf (xDesign i) θBar j * (θhat j - θBar j) +
            Jf (xDesign i) θBar j * (θ j - θhat j) := fun j ↦ by ring
    simp_rw [hterm, Finset.sum_add_distrib]
    ring
  have horth : ∑ i : Fin n,
      (y i - linearizedModel f Jf θBar (xDesign i) θhat) * J.mulVec (θ - θhat) i = 0 := by
    have h1 : ∑ i : Fin n,
        (y i - linearizedModel f Jf θBar (xDesign i) θhat) * J.mulVec (θ - θhat) i =
        ∑ j : Fin dp, (θ j - θhat j) *
          (Jᵀ.mulVec (fun i ↦ y i - f (xDesign i) θBar) j -
            Jᵀ.mulVec (J.mulVec (θhat - θBar)) j) := by
      simp only [linearizedModel, J, stackedJacobian, Matrix.mulVec, Matrix.transpose_apply,
        dotProduct, Pi.sub_apply]
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [mul_sub, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [← Finset.mul_sum]
      ring
    have hnorm' : Jᵀ.mulVec (J.mulVec (θhat - θBar)) =
        Jᵀ.mulVec (fun i ↦ y i - f (xDesign i) θBar) := hnorm
    rw [h1, hnorm']
    simp only [sub_self, mul_zero, Finset.sum_const_zero]
  have htwo : ∑ i : Fin n,
      2 * (y i - linearizedModel f Jf θBar (xDesign i) θhat) * J.mulVec (θ - θhat) i = 0 := by
    have : ∀ i : Fin n,
        2 * (y i - linearizedModel f Jf θBar (xDesign i) θhat) * J.mulVec (θ - θhat) i =
          2 * ((y i - linearizedModel f Jf θBar (xDesign i) θhat) * J.mulVec (θ - θhat) i) :=
      fun _ ↦ by ring
    simp_rw [this, ← Finset.mul_sum, horth, mul_zero]
  have hexp : ∀ i : Fin n,
      (y i - linearizedModel f Jf θBar (xDesign i) θ) ^ 2 =
        ((y i - linearizedModel f Jf θBar (xDesign i) θhat) ^ 2 +
          (J.mulVec (θ - θhat) i) ^ 2) -
          2 * (y i - linearizedModel f Jf θBar (xDesign i) θhat) * J.mulVec (θ - θhat) i := by
    intro i
    rw [hres i]
    ring
  rw [sseLoss_def, sseLoss_def]
  simp_rw [hexp, Finset.sum_sub_distrib, Finset.sum_add_distrib, htwo, sub_zero]
  rfl

/-- Whenever $\sigma \ne 0$ and the Fisher information matrix $M_f(\tilde{x}, \bar{\theta})$ is
invertible, `linearizedLsEstimate` is the unique global least-squares minimizer of
`linearizedModel`. -/
theorem isUniqueLeastSquaresEstimate_linearizedModel {X : Type*} {n dp : ℕ}
    (f : X → (Fin dp → ℝ) → ℝ) (Jf : X → (Fin dp → ℝ) → Fin dp → ℝ)
    (xDesign : Fin n → X) (θBar : Fin dp → ℝ) {σ : ℝ} (hσ : σ ≠ 0)
    (hdet : IsUnit (informationMatrix Jf xDesign θBar σ).det)
    (y : EuclideanSpace ℝ (Fin n)) :
    IsUniqueLeastSquaresEstimate (linearizedModel f Jf θBar) xDesign y
      (linearizedLsEstimate f Jf xDesign θBar σ y) := by
  let J := stackedJacobian Jf xDesign θBar
  let M := informationMatrix Jf xDesign θBar σ
  let θhat := linearizedLsEstimate f Jf xDesign θBar σ y
  have hσ2 : σ ^ 2 ≠ 0 := pow_ne_zero 2 hσ
  have hdiff : θhat - θBar =
      (M⁻¹ * Jᵀ).mulVec (fun i ↦ (σ ^ 2)⁻¹ * (y i - f (xDesign i) θBar)) := by
    ext j
    simp [θhat, linearizedLsEstimate, M, J]
  have hMdiff : M.mulVec (θhat - θBar) =
      Jᵀ.mulVec (fun i ↦ (σ ^ 2)⁻¹ * (y i - f (xDesign i) θBar)) := by
    rw [hdiff, Matrix.mulVec_mulVec, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hdet,
      Matrix.one_mul]
  have hnorm : Jᵀ.mulVec (J.mulVec (θhat - θBar)) =
      Jᵀ.mulVec (fun i ↦ y i - f (xDesign i) θBar) := by
    have hM : M.mulVec (θhat - θBar) = (σ ^ 2)⁻¹ • Jᵀ.mulVec (J.mulVec (θhat - θBar)) := by
      change ((σ ^ 2)⁻¹ • (Jᵀ * J)).mulVec (θhat - θBar) =
        (σ ^ 2)⁻¹ • Jᵀ.mulVec (J.mulVec (θhat - θBar))
      rw [Matrix.smul_mulVec, Matrix.mulVec_mulVec]
    have hR : Jᵀ.mulVec (fun i ↦ (σ ^ 2)⁻¹ * (y i - f (xDesign i) θBar)) =
        (σ ^ 2)⁻¹ • Jᵀ.mulVec (fun i ↦ y i - f (xDesign i) θBar) := by
      ext j
      simp only [Matrix.mulVec, dotProduct, Finset.mul_sum, Pi.smul_apply, smul_eq_mul]
      refine Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hM, hR] at hMdiff
    exact smul_right_injective _ (inv_ne_zero hσ2) hMdiff
  have hmin : IsLeastSquaresEstimate (linearizedModel f Jf θBar) xDesign y θhat := by
    intro θ
    rw [sseLoss_linearizedModel_expand f Jf xDesign θBar y θhat θ hnorm]
    exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  refine ⟨hmin, fun θ hθ ↦ ?_⟩
  have hle1 := hmin θ
  have hle2 := hθ θhat
  have heq : sseLoss (linearizedModel f Jf θBar) xDesign y θ =
      sseLoss (linearizedModel f Jf θBar) xDesign y θhat := le_antisymm hle2 hle1
  rw [sseLoss_linearizedModel_expand f Jf xDesign θBar y θhat θ hnorm] at heq
  have hsum0 : ∑ i : Fin n, (J.mulVec (θ - θhat) i) ^ 2 = 0 := by
    change sseLoss (linearizedModel f Jf θBar) xDesign y θhat +
      ∑ i : Fin n, (J.mulVec (θ - θhat) i) ^ 2 =
      sseLoss (linearizedModel f Jf θBar) xDesign y θhat at heq
    linarith
  have hJ0 : J.mulVec (θ - θhat) = 0 := by
    ext i
    have hi := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)).mp hsum0 i
      (Finset.mem_univ i)
    exact sq_eq_zero_iff.mp hi
  have hM0 : M.mulVec (θ - θhat) = 0 := by
    change ((σ ^ 2)⁻¹ • (Jᵀ * J)).mulVec (θ - θhat) = 0
    rw [Matrix.smul_mulVec, ← Matrix.mulVec_mulVec, hJ0, Matrix.mulVec_zero, smul_zero]
  have hdiff0 : θ - θhat = 0 := by
    calc
      θ - θhat = (M⁻¹ * M).mulVec (θ - θhat) := by
        rw [Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec]
      _ = M⁻¹.mulVec (M.mulVec (θ - θhat)) := (Matrix.mulVec_mulVec _ _ _).symm
      _ = 0 := by rw [hM0, Matrix.mulVec_zero]
  exact sub_eq_zero.mp hdiff0

/-- Under $\mathcal{N}(0, \sigma^2 I_n)$, the exact variance of the linearized prediction
$z \mapsto f_{\bar{\theta}}^{\mathrm{LIN}}(x,
\hat{\theta}_{f_{\bar{\theta}}^{\mathrm{LIN}}}(\tilde{x}, \tilde{y}^* + z))$
equals `linearizedPredictionUncertainty` (`\eqref{eq:linearizationvariance}`). -/
theorem variance_linearizedModel_eq_linearizedPredictionUncertainty {X : Type*} {n dp : ℕ}
    (f : X → (Fin dp → ℝ) → ℝ) (Jf : X → (Fin dp → ℝ) → Fin dp → ℝ)
    (xDesign : Fin n → X) (θStar θBar : Fin dp → ℝ) {σ : ℝ} (hσ : σ ≠ 0)
    (hdet : IsUnit (informationMatrix Jf xDesign θBar σ).det) (x : X) :
    predictionUncertainty (linearizedModel f Jf θBar)
      (fun xd y ↦ linearizedLsEstimate f Jf xd θBar σ y) xDesign θStar σ x =
      linearizedPredictionUncertainty Jf xDesign θBar σ x := by
  let γ := Quadrature.isotropicGaussianMeasure (Fin n) σ
  let J : Fin n → Fin dp → ℝ := fun i j ↦ Jf (xDesign i) θBar j
  let M : Matrix (Fin dp) (Fin dp) ℝ := informationMatrix Jf xDesign θBar σ
  let Mentry : Fin dp → Fin dp → ℝ := fun l₁ l₂ ↦ informationMatrix Jf xDesign θBar σ l₁ l₂
  let Minv : Fin dp → Fin dp → ℝ := fun j l ↦ (informationMatrix Jf xDesign θBar σ)⁻¹ j l
  let c : EuclideanSpace ℝ (Fin n) :=
    (WithLp.equiv 2 (Fin n → ℝ)).symm fun i ↦
      ∑ j : Fin dp, ∑ l : Fin dp,
        Jf x θBar j * Minv j l * J i l * (σ ^ 2)⁻¹
  let g0 : ℝ :=
    linearizedModel f Jf θBar x
      (linearizedLsEstimate f Jf xDesign θBar σ
        (stackedModel (linearizedModel f Jf θBar) xDesign θStar))
  have hdecomp : ∀ z : EuclideanSpace ℝ (Fin n),
      linearizedModel f Jf θBar x
        (linearizedLsEstimate f Jf xDesign θBar σ
          (stackedModel (linearizedModel f Jf θBar) xDesign θStar + z)) =
        g0 + ⟪z, c⟫_ℝ := by
    intro z
    have hcoeff : ∀ j : Fin dp,
        linearizedLsEstimate f Jf xDesign θBar σ
          (stackedModel (linearizedModel f Jf θBar) xDesign θStar + z) j - θBar j =
        (linearizedLsEstimate f Jf xDesign θBar σ
          (stackedModel (linearizedModel f Jf θBar) xDesign θStar) j - θBar j) +
        ∑ i : Fin n, (∑ l : Fin dp, Minv j l * J i l) * ((σ ^ 2)⁻¹ * z i) := by
      intro j
      simp only [linearizedLsEstimate, Minv, J, stackedJacobian, Matrix.mulVec, Matrix.mul_apply,
        Matrix.transpose_apply, dotProduct, add_sub_cancel_left, PiLp.add_apply]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      ring
    have hinner_zc : ⟪z, c⟫_ℝ =
        ∑ j : Fin dp, Jf x θBar j *
          ∑ i : Fin n, (∑ l : Fin dp, Minv j l * J i l) * ((σ ^ 2)⁻¹ * z i) := by
      calc
        ⟪z, c⟫_ℝ = ∑ i : Fin n, z i * c i := by
          simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct]
          refine Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
        _ = ∑ i : Fin n, ∑ j : Fin dp, Jf x θBar j *
              ((∑ l : Fin dp, Minv j l * J i l) * ((σ ^ 2)⁻¹ * z i)) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          simp only [c, WithLp.equiv_symm_apply]
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          simp only [mul_assoc, ← Finset.mul_sum]
          conv_lhs => simp only [← mul_assoc, ← Finset.sum_mul]
          ring
        _ = ∑ j : Fin dp, Jf x θBar j *
              ∑ i : Fin n, (∑ l : Fin dp, Minv j l * J i l) * ((σ ^ 2)⁻¹ * z i) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [Finset.mul_sum]
    simp only [g0, linearizedModel, hcoeff, hinner_zc]
    simp_rw [mul_add, Finset.sum_add_distrib]
    ring
  have hint_c : Integrable (fun z : EuclideanSpace ℝ (Fin n) ↦ ⟪z, c⟫_ℝ) γ := by
    let L : StrongDual ℝ (EuclideanSpace ℝ (Fin n)) :=
      (InnerProductSpace.toDualMap ℝ (EuclideanSpace ℝ (Fin n))).toContinuousLinearMap c
    have hL : (fun z : EuclideanSpace ℝ (Fin n) ↦ ⟪z, c⟫_ℝ) = fun z ↦ L z := by
      ext z; simp [L, real_inner_comm]
    rw [hL]
    exact IsGaussian.integrable_dual γ L
  have hmean0 : (∫ z : EuclideanSpace ℝ (Fin n), ⟪z, c⟫_ℝ ∂γ) = 0 := by
    have hinner : (fun z : EuclideanSpace ℝ (Fin n) ↦ ⟪z, c⟫_ℝ) =
        fun z ↦ ∑ i : Fin n, c i * z i := by
      ext z
      simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct]
    rw [hinner, integral_finsetSum Finset.univ]
    · refine Finset.sum_eq_zero fun i _ ↦ ?_
      rw [integral_const_mul]
      have hodd : Odd (∑ k : Fin n, Pi.single i 1 k) := by simp
      have h0 := Quadrature.integral_prod_pow_isotropicGaussianMeasure_eq_zero_of_odd σ
        (Pi.single i 1) hodd
      have hprod : (fun z : EuclideanSpace ℝ (Fin n) ↦ ∏ k : Fin n, z k ^ (Pi.single i 1 k)) =
          fun z ↦ z i := by
        ext z
        rw [Finset.prod_eq_single i]
        · simp
        · intro b _ hb
          simp [Pi.single_eq_of_ne hb]
        · intro hi
          exact (hi (Finset.mem_univ i)).elim
      rw [hprod] at h0
      rw [h0, mul_zero]
    · intro i _
      have hi : Integrable (fun z : EuclideanSpace ℝ (Fin n) ↦ z i) γ := by
        simpa using
          Quadrature.integrable_eval_mvPolynomial_isotropicGaussianMeasure σ (MvPolynomial.X i)
      exact hi.const_mul (c i)
  have hexp_eq :
      expectedPrediction (linearizedModel f Jf θBar)
        (fun xd y ↦ linearizedLsEstimate f Jf xd θBar σ y) xDesign θStar σ x = g0 := by
    change ∫ z, linearizedModel f Jf θBar x
      (linearizedLsEstimate f Jf xDesign θBar σ
        (stackedModel (linearizedModel f Jf θBar) xDesign θStar + z)) ∂γ = g0
    simp_rw [hdecomp]
    rw [integral_add (integrable_const g0) hint_c, integral_const, probReal_univ,
      one_smul, hmean0, add_zero]
  have hvar_eq :
      predictionUncertainty (linearizedModel f Jf θBar)
        (fun xd y ↦ linearizedLsEstimate f Jf xd θBar σ y) xDesign θStar σ x =
        σ ^ 2 * ‖c‖ ^ 2 := by
    change ∫ z, (linearizedModel f Jf θBar x
      (linearizedLsEstimate f Jf xDesign θBar σ
        (stackedModel (linearizedModel f Jf θBar) xDesign θStar + z)) -
      expectedPrediction (linearizedModel f Jf θBar)
        (fun xd y ↦ linearizedLsEstimate f Jf xd θBar σ y) xDesign θStar σ x) ^ 2 ∂γ =
      σ ^ 2 * ‖c‖ ^ 2
    rw [hexp_eq]
    simp_rw [hdecomp, add_sub_cancel_left]
    exact Quadrature.integral_inner_sq_isotropicGaussianMeasure σ c
  rw [hvar_eq, EuclideanSpace.real_norm_sq_eq]
  have hσ2 : σ ^ 2 ≠ 0 := pow_ne_zero 2 hσ
  have hM_symm : Mᵀ = M := by
    simp [M, informationMatrix, Matrix.transpose_smul, Matrix.transpose_mul]
  have hMinv_symm : M⁻¹ᵀ = M⁻¹ :=
    (Matrix.transpose_nonsing_inv M).trans (congrArg Inv.inv hM_symm)
  have hMinv_entry : ∀ j₂ l₂ : Fin dp, Minv j₂ l₂ = Minv l₂ j₂ := fun j₂ l₂ ↦
    congrFun (congrFun hMinv_symm l₂) j₂
  have hnorm_c : σ ^ 2 * ∑ i : Fin n, c i ^ 2 =
      linearizedPredictionUncertainty Jf xDesign θBar σ x := by
    have hM_entry : ∀ l₁ l₂ : Fin dp,
        (σ ^ 2)⁻¹ * ∑ i : Fin n, J i l₁ * J i l₂ = Mentry l₁ l₂ := by
      intro l₁ l₂
      change (σ ^ 2)⁻¹ * ∑ i : Fin n, stackedJacobian Jf xDesign θBar i l₁ *
          stackedJacobian Jf xDesign θBar i l₂ =
        ((σ ^ 2)⁻¹ • ((stackedJacobian Jf xDesign θBar)ᵀ * stackedJacobian Jf xDesign θBar)) l₁ l₂
      simp [Matrix.smul_apply, Matrix.mul_apply, Matrix.transpose_apply, smul_eq_mul]
    have hprod : ∀ l₁ j₂ : Fin dp,
        ∑ l₂ : Fin dp, Mentry l₁ l₂ * Minv l₂ j₂ = if l₁ = j₂ then 1 else 0 := by
      intro l₁ j₂
      have h := congrFun (congrFun (Matrix.mul_nonsing_inv M hdet) l₁) j₂
      simpa [Mentry, Minv, M, Matrix.mul_apply, Matrix.one_apply] using h
    calc
      σ ^ 2 * ∑ i : Fin n, c i ^ 2
          = ∑ j₁ : Fin dp, ∑ l₁ : Fin dp, ∑ j₂ : Fin dp, ∑ l₂ : Fin dp,
              Jf x θBar j₁ * Minv j₁ l₁ *
                (((σ ^ 2)⁻¹ * ∑ i : Fin n, J i l₁ * J i l₂) * Minv l₂ j₂) * Jf x θBar j₂ := by
            simp only [c, WithLp.equiv_symm_apply, sq]
            simp_rw [Finset.sum_mul, Finset.mul_sum]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun j₁ _ ↦ ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun l₁ _ ↦ ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun j₂ _ ↦ ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun l₂ _ ↦ ?_
            simp only [hMinv_entry j₂ l₂, Finset.mul_sum, Finset.sum_mul]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            field_simp
      _ = ∑ j₁ : Fin dp, ∑ l₁ : Fin dp, ∑ j₂ : Fin dp,
            Jf x θBar j₁ * Minv j₁ l₁ * (if l₁ = j₂ then 1 else 0) * Jf x θBar j₂ := by
            refine Finset.sum_congr rfl fun j₁ _ ↦ Finset.sum_congr rfl fun l₁ _ ↦
              Finset.sum_congr rfl fun j₂ _ ↦ ?_
            have hinner2 : ∑ l₂ : Fin dp,
                Jf x θBar j₁ * Minv j₁ l₁ *
                  (((σ ^ 2)⁻¹ * ∑ i : Fin n, J i l₁ * J i l₂) * Minv l₂ j₂) * Jf x θBar j₂ =
                Jf x θBar j₁ * Minv j₁ l₁ *
                  (∑ l₂ : Fin dp, Mentry l₁ l₂ * Minv l₂ j₂) * Jf x θBar j₂ := by
              simp_rw [hM_entry, ← Finset.sum_mul, ← Finset.mul_sum]
            rw [hinner2, hprod l₁ j₂]
      _ = ∑ j₁ : Fin dp, ∑ j₂ : Fin dp,
            Jf x θBar j₁ * Minv j₁ j₂ * Jf x θBar j₂ := by
            refine Finset.sum_congr rfl fun j₁ _ ↦ ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun j₂ _ ↦ ?_
            simp only [mul_ite, ite_mul, mul_zero, zero_mul, mul_one,
              Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      _ = linearizedPredictionUncertainty Jf xDesign θBar σ x := rfl
  exact hnorm_c

/-! ### 5. Cubature Approximations and Polynomial Exactness -/

/-- Perturbed model prediction
$g_{\tilde{x}, \tilde{y}}(x, z) = f(x, \hat{\theta}_f(\tilde{x}, \bar{\tilde{y}} + z))$
(`\eqref{eq:model-trained-on-perturbed-observations}`). -/
def perturbedPrediction {X Θ : Type*} {n : ℕ} (f : X → Θ → ℝ)
    (θhat : (Fin n → X) → EuclideanSpace ℝ (Fin n) → Θ)
    (xDesign : Fin n → X) (yBar : EuclideanSpace ℝ (Fin n)) (x : X)
    (z : EuclideanSpace ℝ (Fin n)) : ℝ :=
  f x (θhat xDesign (yBar + z))

/-- Definitional unfolding of `perturbedPrediction`. -/
theorem perturbedPrediction_def {X Θ : Type*} {n : ℕ} (f : X → Θ → ℝ)
    (θhat : (Fin n → X) → EuclideanSpace ℝ (Fin n) → Θ)
    (xDesign : Fin n → X) (yBar : EuclideanSpace ℝ (Fin n)) (x : X)
    (z : EuclideanSpace ℝ (Fin n)) :
    perturbedPrediction f θhat xDesign yBar x z = f x (θhat xDesign (yBar + z)) :=
  rfl

/-- Cubature approximation
$\mu_{\tilde{x}, \tilde{y}}^Q(x) = Q(g_{\tilde{x}, \tilde{y}}(x, \cdot))$
to the expected prediction. -/
def cubatureExpectedPrediction {X Θ M : Type*} [Fintype M] {n : ℕ}
    (Q : Quadrature.CubatureRule (Fin n) M) (f : X → Θ → ℝ)
    (θhat : (Fin n → X) → EuclideanSpace ℝ (Fin n) → Θ)
    (xDesign : Fin n → X) (yBar : EuclideanSpace ℝ (Fin n)) (x : X) : ℝ :=
  Q.eval (perturbedPrediction f θhat xDesign yBar x)

/-- Definitional unfolding of `cubatureExpectedPrediction`. -/
theorem cubatureExpectedPrediction_def {X Θ M : Type*} [Fintype M] {n : ℕ}
    (Q : Quadrature.CubatureRule (Fin n) M) (f : X → Θ → ℝ)
    (θhat : (Fin n → X) → EuclideanSpace ℝ (Fin n) → Θ)
    (xDesign : Fin n → X) (yBar : EuclideanSpace ℝ (Fin n)) (x : X) :
    cubatureExpectedPrediction Q f θhat xDesign yBar x =
      Q.eval (perturbedPrediction f θhat xDesign yBar x) :=
  rfl

/-- Cubature approximation
$V_{\tilde{x}, \tilde{y}}^Q(x) =
  Q((g_{\tilde{x}, \tilde{y}}(x, \cdot) - \mu_{\tilde{x}, \tilde{y}}^Q(x))^2)$
to the prediction uncertainty. -/
def cubaturePredictionUncertainty {X Θ M : Type*} [Fintype M] {n : ℕ}
    (Q : Quadrature.CubatureRule (Fin n) M) (f : X → Θ → ℝ)
    (θhat : (Fin n → X) → EuclideanSpace ℝ (Fin n) → Θ)
    (xDesign : Fin n → X) (yBar : EuclideanSpace ℝ (Fin n)) (x : X) : ℝ :=
  Q.eval (fun z ↦ (perturbedPrediction f θhat xDesign yBar x z -
    cubatureExpectedPrediction Q f θhat xDesign yBar x) ^ 2)

/-- Definitional unfolding of `cubaturePredictionUncertainty`. -/
theorem cubaturePredictionUncertainty_def {X Θ M : Type*} [Fintype M] {n : ℕ}
    (Q : Quadrature.CubatureRule (Fin n) M) (f : X → Θ → ℝ)
    (θhat : (Fin n → X) → EuclideanSpace ℝ (Fin n) → Θ)
    (xDesign : Fin n → X) (yBar : EuclideanSpace ℝ (Fin n)) (x : X) :
    cubaturePredictionUncertainty Q f θhat xDesign yBar x =
      Q.eval (fun z ↦ (perturbedPrediction f θhat xDesign yBar x z -
        cubatureExpectedPrediction Q f θhat xDesign yBar x) ^ 2) :=
  rfl

/-- If $z \mapsto f(x, \hat{\theta}_f(\tilde{x}, \tilde{y}^* + z))$ is represented by a multivariate
polynomial of total degree at most $2$, then any fifth-degree Gaussian cubature rule $Q$
reproduces both `expectedPrediction` and `predictionUncertainty` exactly (`appendix.tex`,
`\eqref{eq:ms-and-ld-exact,step3.1}`–`\eqref{eq:ms-and-ld-exact,step3.5}`). -/
theorem cubaturePredictionUncertainty_eq_predictionUncertainty_of_poly {X Θ M : Type*}
    [Fintype M] {n : ℕ} (Q : Quadrature.CubatureRule (Fin n) M) (f : X → Θ → ℝ)
    (θhat : (Fin n → X) → EuclideanSpace ℝ (Fin n) → Θ)
    (xDesign : Fin n → X) (θStar : Θ) (σ : ℝ) (x : X)
    (P : MvPolynomial (Fin n) ℝ) (hPdeg : P.totalDegree ≤ 2)
    (hPeval : ∀ z : EuclideanSpace ℝ (Fin n),
      perturbedPrediction f θhat xDesign (stackedModel f xDesign θStar) x z =
        MvPolynomial.eval (fun i ↦ z i) P)
    (hQ5 : Q.IsExactOfDegree (Quadrature.isotropicGaussianMeasure (Fin n) σ) 5) :
    cubatureExpectedPrediction Q f θhat xDesign (stackedModel f xDesign θStar) x =
        expectedPrediction f θhat xDesign θStar σ x ∧
      cubaturePredictionUncertainty Q f θhat xDesign (stackedModel f xDesign θStar) x =
        predictionUncertainty f θhat xDesign θStar σ x := by
  have hP5 : P.totalDegree ≤ 5 := hPdeg.trans (by decide)
  have hmean :
      cubatureExpectedPrediction Q f θhat xDesign (stackedModel f xDesign θStar) x =
        expectedPrediction f θhat xDesign θStar σ x := by
    unfold cubatureExpectedPrediction expectedPrediction
    have hfun : perturbedPrediction f θhat xDesign (stackedModel f xDesign θStar) x =
        fun z ↦ MvPolynomial.eval (fun i ↦ z i) P := funext hPeval
    have hfun2 : (fun z : EuclideanSpace ℝ (Fin n) ↦
        f x (θhat xDesign (stackedModel f xDesign θStar + z))) =
        fun z ↦ MvPolynomial.eval (fun i ↦ z i) P := funext hPeval
    rw [hfun, hfun2]
    exact hQ5 P hP5
  refine ⟨hmean, ?_⟩
  let μ := expectedPrediction f θhat xDesign θStar σ x
  let R : MvPolynomial (Fin n) ℝ := (P - MvPolynomial.C μ) ^ 2
  have hRdeg : R.totalDegree ≤ 5 := by
    have hsub : (P - MvPolynomial.C μ).totalDegree ≤ 2 := by
      rw [sub_eq_add_neg]
      refine (MvPolynomial.totalDegree_add _ _).trans (max_le hPdeg ?_)
      rw [← map_neg, MvPolynomial.totalDegree_C]
      exact Nat.zero_le 2
    calc
      R.totalDegree ≤ 2 * (P - MvPolynomial.C μ).totalDegree :=
        (MvPolynomial.totalDegree_pow _ 2).trans (by omega)
      _ ≤ 4 := by omega
      _ ≤ 5 := by decide
  have hReval : ∀ z : EuclideanSpace ℝ (Fin n),
      (perturbedPrediction f θhat xDesign (stackedModel f xDesign θStar) x z - μ) ^ 2 =
        MvPolynomial.eval (fun i ↦ z i) R := by
    intro z
    rw [hPeval z]
    simp [R]
  unfold cubaturePredictionUncertainty predictionUncertainty
  rw [hmean]
  have hfun1 : (fun z ↦ (perturbedPrediction f θhat xDesign (stackedModel f xDesign θStar) x z -
      μ) ^ 2) = fun z ↦ MvPolynomial.eval (fun i ↦ z i) R := funext hReval
  have hfun2 : (fun z : EuclideanSpace ℝ (Fin n) ↦
      (f x (θhat xDesign (stackedModel f xDesign θStar + z)) - μ) ^ 2) =
      fun z ↦ MvPolynomial.eval (fun i ↦ z i) R := funext hReval
  rw [hfun1, hfun2]
  exact hQ5 R hRdeg

/-- Julier–Uhlmann sigma-point expected prediction
$\mu_{\tilde{x}, \tilde{y}}^{\mathrm{SP}}(x)$. -/
def spExpectedPrediction {X Θ : Type*} {n : ℕ} (f : X → Θ → ℝ)
    (θhat : (Fin n → X) → EuclideanSpace ℝ (Fin n) → Θ)
    (xDesign : Fin n → X) (yBar : EuclideanSpace ℝ (Fin n))
    (σ κ : ℝ) (x : X) : ℝ :=
  cubatureExpectedPrediction (Quadrature.sigmaPointRule n σ κ) f θhat xDesign yBar x

/-- Definitional unfolding of `spExpectedPrediction`. -/
theorem spExpectedPrediction_def {X Θ : Type*} {n : ℕ} (f : X → Θ → ℝ)
    (θhat : (Fin n → X) → EuclideanSpace ℝ (Fin n) → Θ)
    (xDesign : Fin n → X) (yBar : EuclideanSpace ℝ (Fin n))
    (σ κ : ℝ) (x : X) :
    spExpectedPrediction f θhat xDesign yBar σ κ x =
      cubatureExpectedPrediction (Quadrature.sigmaPointRule n σ κ) f θhat xDesign yBar x :=
  rfl

/-- Julier–Uhlmann sigma-point prediction uncertainty $V_{\tilde{x}, \tilde{y}}^{\mathrm{SP}}(x)$
(`2n + 1` cubature nodes, `\eqref{eq:sigma-point-prediction-uncertainty}`). -/
def spPredictionUncertainty {X Θ : Type*} {n : ℕ} (f : X → Θ → ℝ)
    (θhat : (Fin n → X) → EuclideanSpace ℝ (Fin n) → Θ)
    (xDesign : Fin n → X) (yBar : EuclideanSpace ℝ (Fin n))
    (σ κ : ℝ) (x : X) : ℝ :=
  cubaturePredictionUncertainty (Quadrature.sigmaPointRule n σ κ) f θhat xDesign yBar x

/-- Definitional unfolding of `spPredictionUncertainty`. -/
theorem spPredictionUncertainty_def {X Θ : Type*} {n : ℕ} (f : X → Θ → ℝ)
    (θhat : (Fin n → X) → EuclideanSpace ℝ (Fin n) → Θ)
    (xDesign : Fin n → X) (yBar : EuclideanSpace ℝ (Fin n))
    (σ κ : ℝ) (x : X) :
    spPredictionUncertainty f θhat xDesign yBar σ κ x =
      cubaturePredictionUncertainty (Quadrature.sigmaPointRule n σ κ) f θhat xDesign yBar x :=
  rfl

/-- McNamee–Stenger expected prediction
$\mu_{\tilde{x}, \tilde{y}}^{\mathrm{MS}}(x)$. -/
def msExpectedPrediction {X Θ : Type*} {n : ℕ} (f : X → Θ → ℝ)
    (θhat : (Fin n → X) → EuclideanSpace ℝ (Fin n) → Θ)
    (xDesign : Fin n → X) (yBar : EuclideanSpace ℝ (Fin n))
    (σ : ℝ) (x : X) : ℝ :=
  cubatureExpectedPrediction (Quadrature.mcNameeStengerRule n σ) f θhat xDesign yBar x

/-- McNamee–Stenger prediction uncertainty $V_{\tilde{x}, \tilde{y}}^{\mathrm{MS}}(x)$
(`2n^2 + 1` cubature nodes, `\eqref{eq:prediction-uncertainty-mcnamee-stenger}`). -/
def msPredictionUncertainty {X Θ : Type*} {n : ℕ} (f : X → Θ → ℝ)
    (θhat : (Fin n → X) → EuclideanSpace ℝ (Fin n) → Θ)
    (xDesign : Fin n → X) (yBar : EuclideanSpace ℝ (Fin n))
    (σ : ℝ) (x : X) : ℝ :=
  cubaturePredictionUncertainty (Quadrature.mcNameeStengerRule n σ) f θhat xDesign yBar x

/-- Lu–Darmofal expected prediction
$\mu_{\tilde{x}, \tilde{y}}^{\mathrm{LD}}(x)$. -/
def ldExpectedPrediction {X Θ : Type*} {n : ℕ} (f : X → Θ → ℝ)
    (θhat : (Fin n → X) → EuclideanSpace ℝ (Fin n) → Θ)
    (xDesign : Fin n → X) (yBar : EuclideanSpace ℝ (Fin n))
    (σ : ℝ) (x : X) : ℝ :=
  cubatureExpectedPrediction (Quadrature.luDarmofalRule n σ) f θhat xDesign yBar x

/-- Lu–Darmofal prediction uncertainty $V_{\tilde{x}, \tilde{y}}^{\mathrm{LD}}(x)$
(`n^2 + 3n + 3` cubature nodes, `\eqref{eq:prediction-uncertainty-lu-darmofal}`). -/
def ldPredictionUncertainty {X Θ : Type*} {n : ℕ} (f : X → Θ → ℝ)
    (θhat : (Fin n → X) → EuclideanSpace ℝ (Fin n) → Θ)
    (xDesign : Fin n → X) (yBar : EuclideanSpace ℝ (Fin n))
    (σ : ℝ) (x : X) : ℝ :=
  cubaturePredictionUncertainty (Quadrature.luDarmofalRule n σ) f θhat xDesign yBar x

/-- For $n \ge 4$, the cubature point counts satisfy
$N_{\mathrm{SP}} < N_{\mathrm{LD}} < N_{\mathrm{MS}}$, i.e. $2n + 1 < n^2 + 3n + 3 < 2n^2 + 1$. -/
theorem cubature_node_counts_ordered {n : ℕ} (hn : 4 ≤ n) :
    Fintype.card (Quadrature.SigmaPointIdx n) < Fintype.card (Quadrature.LuDarmofalIdx n) ∧
      Fintype.card (Quadrature.LuDarmofalIdx n) <
        Fintype.card (Quadrature.McNameeStengerIdx n) := by
  rw [Quadrature.card_sigmaPointIdx, Quadrature.card_luDarmofalIdx,
    Quadrature.card_mcNameeStengerIdx]
  constructor <;> nlinarith

end Papers.arxiv_2409_08756

end
