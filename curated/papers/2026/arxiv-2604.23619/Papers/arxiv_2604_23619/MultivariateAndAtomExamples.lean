module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: R. Labouriau, "Weak Moment Methods for
   Statistical Inference: with an Application to Robust Estimation", arXiv:2604.23619 (v1),
   https://arxiv.org/abs/2604.23619v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.Distributions.Gaussian.Real
public import PaperLib.Probability.Distributions.MultivariateCauchy
public import TauCeti.Probability.Distributions.MultivariateT.Basic
public import TauCeti.Probability.Distributions.MultivariateT.PDF
public import TauCeti.Probability.Distributions.MultivariateT.Marginal
public import TauCeti.Probability.Distributions.StudentT.Moments
public import TauCeti.Probability.Distributions.Affine
public import TauCeti.Probability.Distributions.Stable.Basic
public import Papers.arxiv_2604_23619.WeakModel
public import Papers.arxiv_2604_23619.Robustness

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Lp.MeasurableSpace
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Multivariate Elliptical, Bivariate $t_3$, and Non-Dominated Moving-Atom Examples

This module formalizes Sections 5.3–5.4 and 6.3–6.5 of R. Labouriau,
*"Weak Moment Methods for Statistical Inference: with an Application to Robust Estimation"*
(`arXiv:2604.23619v1`) under standard Lean axioms, built on canonical `Mathlib`, `TauCeti`, and
`PaperLib` probability distributions (`ProbabilityTheory.multivariateCauchyMeasure`,
`TauCeti.Probability.multivariateTMeasure`, and `TauCeti.Probability.stableMeasure`), including
counterexample-plus-repair resolutions for Errata 5 and 6.

## Main declarations

* **Multivariate elliptical models, multivariate Cauchy, and Erratum 5 (§5.3, §6.3)**:
  `mvGaussianKernelFun`, `norm_smul_mvGaussianKernelFun_le`,
  `abs_coord_mul_mvGaussianKernelFun_le`, `tendsto_smul_mvGaussianKernelFun_cocompact`,
  `tendsto_mvWeakFirstMomentScore_cocompact`, `ellipticalDensity`, `mvWeakZerothMoment`,
  `mvWeakFirstMoment`, `mvWeakFirstMomentCorrection`,
  `mvWeakFirstMoment_eq_mul_mvWeakZerothMoment_add_correction`, `mvWeakFirstMomentScore`,
  `isBRobust_mvWeakFirstMomentScore`, `multivariateCauchyPDFReal_one_eq`, `mvCauchyLogLikScore`,
  `hasGradientAt_log_multivariateCauchyPDFReal_loc`,
  `erratum_bivariateCauchy_score_coeff_counterexample`, and Remark 5.1 symmetric stable laws
  (`isProbabilityMeasure_symmetricStable`, `charFun_symmetricStable_re`,
  `weakMoment_zero_pos_symmetricStable`, `distWeakMoment_symmetricStable`).
* **Bivariate Student $t_3$ location–scale model and Erratum 6 (§6.4)**:
  `bivariateT3Measure`, `bivariateT3PDFReal_eq`, `variance_coord_bivariateT3Measure`,
  `sqrt_variance_coord_bivariateT3Measure`, `bivariateT3ScaleLogLikScore`,
  `hasDerivAt_log_bivariateT3PDFReal_scale`, `erratum_bivariateT3_scaleScore_bounded`,
  `tendsto_bivariateT3ScaleLogLikScore_cocompact`, `bivariateT3SumSqScore`,
  `abs_bivariateT3SumSqScore_le`, `tendsto_bivariateT3SumSqScore_add_cocompact`.
* **Non-dominated moving-atom location model (§5.4, §6.5)**:
  `movingAtomMeasure`, `not_exists_sigmaFinite_dominating_movingAtomMeasure`,
  `movingAtomWeakMoment1`, `movingAtomWeakMoment1Deriv`, `weakMoment_movingAtomMeasure_one`,
  `isFiniteWeakMomentIdentifiableOn_movingAtomMeasure`, `hasHampelInfluenceFun_movingAtom`,
  `weakMomentInfluenceFun_movingAtom_eq`, `grossErrorSensitivity_movingAtom_eq`,
  `movingAtomAsympVar`, `movingAtomAsympVar_pos`,
  `tendsto_grossErrorSensitivity_movingAtom_nhdsLT`, `tendsto_movingAtomAsympVar_nhdsLT`,
  `movingAtomMomContaminatedBias_eq`, `movingAtomMomContaminatedBias_table6`,
  `tendsto_movingAtomMomContaminatedBias_atTop`, `abs_movingAtomWeakMoment1Contaminated_le`,
  `abs_movingAtomWeakMoment1Contaminated_sub_le`.
* **Non-vacuity witness**: `nonvacuity_multivariateAndAtomExamples`.

## Source correspondence

* Section 5.3 & Section 6.3: multivariate elliptically contoured models, multivariate Cauchy
  location, Erratum 5, and symmetric stable laws without closed-form densities.
* Section 6.4: bivariate Student $t_3$ location–scale model,
  marginal variance, Erratum 6, and redescending weak scale score.
* Section 5.4 & Section 6.5:
  non-dominated moving-atom location model, genuine Hampel influence function, boundary divergence
  of gross error sensitivity and asymptotic variance, and MoM vs. weak contamination comparison.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Complex Set InnerProductSpace
open scoped Topology NNReal ENNReal SchwartzMap Matrix Real InnerProductSpace

namespace Papers.arxiv_2604_23619

/-! ### 1. Multivariate Elliptically Contoured Models and Multivariate Cauchy (§5.3, §6.3) -/

/-- The isotropic `d`-dimensional Gaussian observational kernel
`φ_σ(x) = exp(-‖x‖^2 / (2σ^2))` on `EuclideanSpace ℝ (Fin d)`. -/
def mvGaussianKernelFun {d : ℕ} (σ : ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  Real.exp (-‖x‖ ^ 2 / (2 * σ ^ 2))

theorem mvGaussianKernelFun_def {d : ℕ} (σ : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    mvGaussianKernelFun σ x = Real.exp (-‖x‖ ^ 2 / (2 * σ ^ 2)) := by rfl

@[simp, grind =]
theorem mvGaussianKernelFun_zero {d : ℕ} (σ : ℝ) :
    mvGaussianKernelFun σ (0 : EuclideanSpace ℝ (Fin d)) = 1 := by simp [mvGaussianKernelFun]

@[simp, grind =]
theorem mvGaussianKernelFun_neg {d : ℕ} (σ : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    mvGaussianKernelFun σ (-x) = mvGaussianKernelFun σ x := by simp [mvGaussianKernelFun]

/-- The multivariate Gaussian kernel equals the univariate Gaussian kernel evaluated at `‖x‖`. -/
theorem mvGaussianKernelFun_eq_gaussianKernelFun_norm {d : ℕ} (σ : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : mvGaussianKernelFun σ x = gaussianKernelFun σ ‖x‖ := by rfl

@[simp]
theorem mvGaussianKernelFun_pos {d : ℕ} (σ : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    0 < mvGaussianKernelFun σ x := Real.exp_pos _

theorem mvGaussianKernelFun_nonneg {d : ℕ} (σ : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    0 ≤ mvGaussianKernelFun σ x := (mvGaussianKernelFun_pos σ x).le

@[simp]
theorem mvGaussianKernelFun_le_one {d : ℕ} (σ : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    mvGaussianKernelFun σ x ≤ 1 := gaussianKernelFun_le_one σ ‖x‖

@[fun_prop]
theorem continuous_mvGaussianKernelFun {d : ℕ} (σ : ℝ) :
    Continuous (mvGaussianKernelFun (d := d) σ) := by
  unfold mvGaussianKernelFun; fun_prop

/-- Global Euclidean norm bound on `φ_σ(x) • x`: for every dimension `d`, bandwidth `σ > 0`, and
`x ∈ ℝ^d`, `‖φ_σ(x) • x‖ ≤ σ / √e`. -/
theorem norm_smul_mvGaussianKernelFun_le {d : ℕ} {σ : ℝ} (hσ : 0 < σ)
    (x : EuclideanSpace ℝ (Fin d)) :
    ‖mvGaussianKernelFun σ x • x‖ ≤ σ / √(Real.exp 1) := by
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (mvGaussianKernelFun_pos σ x), mul_comm,
    mvGaussianKernelFun_eq_gaussianKernelFun_norm]
  exact (le_abs_self _).trans (abs_mul_gaussianKernelFun_le hσ ‖x‖)

/-- Coordinatewise bound `|x_k φ_σ(x)| ≤ σ / √e` for `k : Fin d`. -/
theorem abs_coord_mul_mvGaussianKernelFun_le {d : ℕ} {σ : ℝ} (hσ : 0 < σ)
    (x : EuclideanSpace ℝ (Fin d)) (k : Fin d) :
    |x k * mvGaussianKernelFun σ x| ≤ σ / √(Real.exp 1) := by
  have hk : |x k| ≤ ‖x‖ := by
    rw [← Real.sqrt_sq_eq_abs, EuclideanSpace.norm_eq]
    exact Real.sqrt_le_sqrt (by
      simpa [Real.norm_eq_abs, sq_abs] using Finset.single_le_sum (f := fun i : Fin d ↦ (x i) ^ 2)
        (fun i _ ↦ sq_nonneg _) (Finset.mem_univ k))
  rw [abs_mul, abs_of_pos (mvGaussianKernelFun_pos σ x)]
  calc |x k| * mvGaussianKernelFun σ x
      ≤ ‖x‖ * mvGaussianKernelFun σ x :=
        mul_le_mul_of_nonneg_right hk (mvGaussianKernelFun_nonneg σ x)
    _ ≤ σ / √(Real.exp 1) := by
        rw [mvGaussianKernelFun_eq_gaussianKernelFun_norm]
        exact (le_abs_self _).trans (abs_mul_gaussianKernelFun_le hσ ‖x‖)

private lemma tendsto_norm_cocompact_real {d : ℕ} :
    Tendsto (fun x : EuclideanSpace ℝ (Fin d) ↦ ‖x‖)
      (cocompact (EuclideanSpace ℝ (Fin d))) (cocompact ℝ) := by
  rw [tendsto_iff_forall_eventually_mem]
  intro s hs
  obtain ⟨K, hK, hKs⟩ := mem_cocompact.mp hs
  obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall (0 : ℝ)
  filter_upwards [tendsto_norm_cocompact_atTop.eventually (eventually_gt_atTop R)] with x hx
  refine hKs (fun hmem ↦ ?_)
  have hle : ‖x‖ ≤ R := by
    have := hR hmem
    rw [Metric.mem_closedBall, Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg x)] at this
    exact this
  linarith

/-- Norm redescent of the multivariate Gaussian-weighted observation `x ↦ φ_σ(x) • x` along
`cocompact (EuclideanSpace ℝ (Fin d))`. -/
theorem tendsto_smul_mvGaussianKernelFun_cocompact {d : ℕ} {σ : ℝ} (hσ : 0 < σ) :
    Tendsto (fun x : EuclideanSpace ℝ (Fin d) ↦ mvGaussianKernelFun σ x • x)
      (cocompact (EuclideanSpace ℝ (Fin d))) (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have h_eq : (fun x : EuclideanSpace ℝ (Fin d) ↦ ‖mvGaussianKernelFun σ x • x‖) =
      fun x ↦ ‖x‖ ^ 1 * gaussianKernel σ hσ ‖x‖ := by
    ext x
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (mvGaussianKernelFun_pos σ x), mul_comm,
      pow_one, gaussianKernel_apply, mvGaussianKernelFun_eq_gaussianKernelFun_norm]
  rw [h_eq]
  exact (tendsto_schwartzMonomial_cocompact (gaussianKernel σ hσ) 1).comp
    tendsto_norm_cocompact_real

/-- Componentwise redescent of `x ↦ x k * φ_σ(x)` along `cocompact (EuclideanSpace ℝ (Fin d))`. -/
theorem tendsto_coord_mul_mvGaussianKernelFun_cocompact {d : ℕ} {σ : ℝ} (hσ : 0 < σ) (k : Fin d) :
    Tendsto (fun x : EuclideanSpace ℝ (Fin d) ↦ x k * mvGaussianKernelFun σ x)
      (cocompact (EuclideanSpace ℝ (Fin d))) (𝓝 0) := by
  have h_eq : (fun x : EuclideanSpace ℝ (Fin d) ↦ x k * mvGaussianKernelFun σ x) =
      fun x ↦ (EuclideanSpace.proj k) (mvGaussianKernelFun σ x • x) := by
    ext x; simp [mul_comm]
  rw [h_eq]
  simpa only [Function.comp_def, map_zero] using
    ((EuclideanSpace.proj k).continuous.tendsto (0 : EuclideanSpace ℝ (Fin d))).comp
      (tendsto_smul_mvGaussianKernelFun_cocompact (d := d) hσ)

/-- The elliptically contoured density on `ℝ^d`:
`f(x; μ, Σ) = |det Σ|^(-1/2) g((x - μ)ᵀ Σ⁻¹ (x - μ))`. -/
def ellipticalDensity {d : ℕ} (μ : EuclideanSpace ℝ (Fin d))
    (SigmaMat : Matrix (Fin d) (Fin d) ℝ) (g : ℝ → ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  |SigmaMat.det| ^ (-(1 / 2 : ℝ)) *
    g (dotProduct (WithLp.ofLp (x - μ)) (SigmaMat⁻¹.mulVec (WithLp.ofLp (x - μ))))

theorem ellipticalDensity_def {d : ℕ} (μ : EuclideanSpace ℝ (Fin d))
    (SigmaMat : Matrix (Fin d) (Fin d) ℝ) (g : ℝ → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    ellipticalDensity μ SigmaMat g x = |SigmaMat.det| ^ (-(1 / 2 : ℝ)) *
      g (dotProduct (WithLp.ofLp (x - μ)) (SigmaMat⁻¹.mulVec (WithLp.ofLp (x - μ)))) := by rfl

@[simp, grind =]
theorem ellipticalDensity_apply {d : ℕ} (μ : EuclideanSpace ℝ (Fin d))
    (SigmaMat : Matrix (Fin d) (Fin d) ℝ) (g : ℝ → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    ellipticalDensity μ SigmaMat g x = |SigmaMat.det| ^ (-(1 / 2 : ℝ)) *
      g (dotProduct (WithLp.ofLp (x - μ)) (SigmaMat⁻¹.mulVec (WithLp.ofLp (x - μ)))) := by rfl

/-- Symmetry of an elliptically contoured density around the location vector `μ`:
`f(μ - y; μ, Σ) = f(μ + y; μ, Σ)`. -/
theorem ellipticalDensity_sub_eq {d : ℕ} (μ : EuclideanSpace ℝ (Fin d))
    (SigmaMat : Matrix (Fin d) (Fin d) ℝ) (g : ℝ → ℝ) (y : EuclideanSpace ℝ (Fin d)) :
    ellipticalDensity μ SigmaMat g (μ - y) = ellipticalDensity μ SigmaMat g (μ + y) := by
  simp only [ellipticalDensity, sub_sub_cancel_left, add_sub_cancel_left, WithLp.ofLp_neg,
    Matrix.mulVec_neg, dotProduct_neg, neg_dotProduct, neg_neg]

/-- The multivariate weak zeroth moment `{}^{(φ)}m_0 = ∫_{ℝ^d} φ_σ(x) f(x) dx` of a density
`f : EuclideanSpace ℝ (Fin d) → ℝ`. -/
def mvWeakZerothMoment {d : ℕ} (σ : ℝ) (f : EuclideanSpace ℝ (Fin d) → ℝ) : ℝ :=
  ∫ x, mvGaussianKernelFun σ x * f x

theorem mvWeakZerothMoment_def {d : ℕ} (σ : ℝ) (f : EuclideanSpace ℝ (Fin d) → ℝ) :
    mvWeakZerothMoment σ f = ∫ x, mvGaussianKernelFun σ x * f x := by rfl

/-- The multivariate weak first-moment vector `{}^{(φ)}m_1 ∈ ℝ^d` with coordinates
`{}^{(φ)}m_{1,k} = ∫_{ℝ^d} x_k φ_σ(x) f(x) dx`. -/
def mvWeakFirstMoment {d : ℕ} (σ : ℝ) (f : EuclideanSpace ℝ (Fin d) → ℝ) :
    EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 fun k ↦ ∫ x, x k * mvGaussianKernelFun σ x * f x

theorem mvWeakFirstMoment_def {d : ℕ} (σ : ℝ) (f : EuclideanSpace ℝ (Fin d) → ℝ) :
    mvWeakFirstMoment σ f = WithLp.toLp 2 fun k ↦ ∫ x, x k * mvGaussianKernelFun σ x * f x := by
  rfl

@[simp, grind =]
theorem mvWeakFirstMoment_apply {d : ℕ} (σ : ℝ) (f : EuclideanSpace ℝ (Fin d) → ℝ) (k : Fin d) :
    mvWeakFirstMoment σ f k = ∫ x, x k * mvGaussianKernelFun σ x * f x := by rfl

/-- The multivariate weak first-moment translation correction vector `ℛ(μ; σ) ∈ ℝ^d` with
coordinates `ℛ_k(μ; σ) = ∫_{ℝ^d} (x_k - μ_k) φ_σ(x) f(x) dx`. -/
def mvWeakFirstMomentCorrection {d : ℕ} (σ : ℝ) (μ : EuclideanSpace ℝ (Fin d))
    (f : EuclideanSpace ℝ (Fin d) → ℝ) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 fun k ↦ ∫ x, (x k - μ k) * mvGaussianKernelFun σ x * f x

theorem mvWeakFirstMomentCorrection_def {d : ℕ} (σ : ℝ) (μ : EuclideanSpace ℝ (Fin d))
    (f : EuclideanSpace ℝ (Fin d) → ℝ) :
    mvWeakFirstMomentCorrection σ μ f =
      WithLp.toLp 2 fun k ↦ ∫ x, (x k - μ k) * mvGaussianKernelFun σ x * f x := by rfl

@[simp, grind =]
theorem mvWeakFirstMomentCorrection_apply {d : ℕ} (σ : ℝ) (μ : EuclideanSpace ℝ (Fin d))
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (k : Fin d) :
    mvWeakFirstMomentCorrection σ μ f k = ∫ x, (x k - μ k) * mvGaussianKernelFun σ x * f x := by
  rfl

/-- Multivariate weak first-moment translation decomposition:
`{}^{(φ)}m_{1,k}(μ; σ) = μ_k {}^{(φ)}m_0(μ; σ) + ℛ_k(μ; σ)`. -/
theorem mvWeakFirstMoment_eq_mul_mvWeakZerothMoment_add_correction {d : ℕ} (σ : ℝ)
    (μ : EuclideanSpace ℝ (Fin d)) {f : EuclideanSpace ℝ (Fin d) → ℝ} (k : Fin d)
    (h0 : Integrable (fun x ↦ mvGaussianKernelFun σ x * f x) volume)
    (h1 : Integrable (fun x ↦ x k * mvGaussianKernelFun σ x * f x) volume) :
    mvWeakFirstMoment σ f k =
      μ k * mvWeakZerothMoment σ f + mvWeakFirstMomentCorrection σ μ f k := by
  rw [mvWeakFirstMoment_apply, mvWeakZerothMoment_def, mvWeakFirstMomentCorrection_apply]
  have h_corr : Integrable (fun x ↦ (x k - μ k) * mvGaussianKernelFun σ x * f x) volume := by
    have h_eq : (fun x ↦ (x k - μ k) * mvGaussianKernelFun σ x * f x) =
        fun x ↦ x k * mvGaussianKernelFun σ x * f x -
          μ k * (mvGaussianKernelFun σ x * f x) := by ext x; ring
    rw [h_eq]; exact h1.sub (h0.const_mul (μ k))
  rw [← integral_const_mul, ← integral_add (h0.const_mul (μ k)) h_corr]
  congr 1; ext x; ring

/-- The multivariate weak first-moment score vector
`ψ(x; μ, Σ; σ) = φ_σ(x) • x - m₁` on `ℝ^d`. -/
def mvWeakFirstMomentScore {d : ℕ} (σ : ℝ) (m₁ : EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  mvGaussianKernelFun σ x • x - m₁

theorem mvWeakFirstMomentScore_def {d : ℕ} (σ : ℝ) (m₁ x : EuclideanSpace ℝ (Fin d)) :
    mvWeakFirstMomentScore σ m₁ x = mvGaussianKernelFun σ x • x - m₁ := by rfl

@[simp, grind =]
theorem mvWeakFirstMomentScore_apply {d : ℕ} (σ : ℝ) (m₁ x : EuclideanSpace ℝ (Fin d))
    (k : Fin d) : mvWeakFirstMomentScore σ m₁ x k = mvGaussianKernelFun σ x * x k - m₁ k := by rfl

/-- Global Euclidean norm bound on the multivariate weak first-moment score:
`‖ψ(x; μ, Σ; σ)‖ ≤ σ / √e + ‖m₁‖`. -/
theorem norm_mvWeakFirstMomentScore_le {d : ℕ} {σ : ℝ} (hσ : 0 < σ)
    (m₁ x : EuclideanSpace ℝ (Fin d)) :
    ‖mvWeakFirstMomentScore σ m₁ x‖ ≤ σ / √(Real.exp 1) + ‖m₁‖ := by
  calc ‖mvWeakFirstMomentScore σ m₁ x‖
      = ‖mvGaussianKernelFun σ x • x - m₁‖ := rfl
    _ ≤ ‖mvGaussianKernelFun σ x • x‖ + ‖m₁‖ := norm_sub_le _ _
    _ ≤ σ / √(Real.exp 1) + ‖m₁‖ := by gcongr; exact norm_smul_mvGaussianKernelFun_le hσ x

/-- Hampel B-robustness of the multivariate weak first-moment score. -/
theorem isBRobust_mvWeakFirstMomentScore {d : ℕ} {σ : ℝ} (hσ : 0 < σ)
    (m₁ : EuclideanSpace ℝ (Fin d)) : IsBRobust (mvWeakFirstMomentScore σ m₁) :=
  ⟨σ / √(Real.exp 1) + ‖m₁‖, Set.forall_mem_range.mpr (norm_mvWeakFirstMomentScore_le hσ m₁)⟩

/-- Upper bound on the gross error sensitivity of the multivariate weak first-moment score. -/
theorem grossErrorSensitivity_mvWeakFirstMomentScore_le {d : ℕ} {σ : ℝ} (hσ : 0 < σ)
    (m₁ : EuclideanSpace ℝ (Fin d)) :
    grossErrorSensitivity (mvWeakFirstMomentScore σ m₁) ≤ σ / √(Real.exp 1) + ‖m₁‖ :=
  ciSup_le (norm_mvWeakFirstMomentScore_le hσ m₁)

/-- Redescent of the multivariate weak first-moment score along `cocompact`: as `‖x‖ → ∞`,
`mvWeakFirstMomentScore σ m₁ x → -m₁`. -/
theorem tendsto_mvWeakFirstMomentScore_cocompact {d : ℕ} {σ : ℝ} (hσ : 0 < σ)
    (m₁ : EuclideanSpace ℝ (Fin d)) :
    Tendsto (mvWeakFirstMomentScore σ m₁) (cocompact (EuclideanSpace ℝ (Fin d))) (𝓝 (-m₁)) := by
  have h_eq : mvWeakFirstMomentScore σ m₁ = fun x ↦ mvGaussianKernelFun σ x • x - m₁ := rfl
  rw [h_eq]
  simpa only [zero_sub] using
    (tendsto_smul_mvGaussianKernelFun_cocompact (d := d) hσ).sub tendsto_const_nhds

/-- Closed-form isotropic multivariate Cauchy density formula on the canonical carrier
`ProbabilityTheory.multivariateCauchyPDFReal μ 1`. -/
theorem multivariateCauchyPDFReal_one_eq {d : ℕ} (μ x : EuclideanSpace ℝ (Fin d)) :
    ProbabilityTheory.multivariateCauchyPDFReal μ (1 : Matrix (Fin d) (Fin d) ℝ) x =
      Real.Gamma (((d : ℝ) + 1) / 2) / Real.pi ^ (((d : ℝ) + 1) / 2) *
        (1 + ‖x - μ‖ ^ 2) ^ (-(((d : ℝ) + 1) / 2)) := by
  rw [ProbabilityTheory.multivariateCauchyPDFReal_of_posDef μ Matrix.PosDef.one x]
  have hlin : (1 : Matrix (Fin d) (Fin d) ℝ)⁻¹.toEuclideanLin (x - μ) = x - μ := by ext i; simp
  rw [hlin, real_inner_self_eq_norm_sq, Matrix.det_one, Real.sqrt_one, mul_one, Fintype.card_fin]

/-- Normalization of the isotropic multivariate Cauchy density on `ℝ^d`. -/
theorem integral_multivariateCauchyPDFReal_one_eq_one {d : ℕ} (μ : EuclideanSpace ℝ (Fin d)) :
    ∫ x, ProbabilityTheory.multivariateCauchyPDFReal μ (1 : Matrix (Fin d) (Fin d) ℝ) x = 1 :=
  ProbabilityTheory.integral_multivariateCauchyPDFReal_eq_one μ Matrix.PosDef.one

/-- Integrability of the isotropic multivariate Cauchy weak zeroth-moment integrand. -/
theorem integrable_mvGaussianKernelFun_multivariateCauchy {d : ℕ} (σ : ℝ)
    (μ : EuclideanSpace ℝ (Fin d)) :
    Integrable (fun x ↦ mvGaussianKernelFun σ x *
      ProbabilityTheory.multivariateCauchyPDFReal μ (1 : Matrix (Fin d) (Fin d) ℝ) x) volume := by
  refine (ProbabilityTheory.integrable_multivariateCauchyPDFReal μ
    (1 : Matrix (Fin d) (Fin d) ℝ)).bdd_mul (c := 1)
    (continuous_mvGaussianKernelFun σ).aestronglyMeasurable (Eventually.of_forall fun x ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_pos (mvGaussianKernelFun_pos σ x)]
  exact mvGaussianKernelFun_le_one σ x

/-- Integrability of the isotropic multivariate Cauchy weak first-moment integrand for every
coordinate `k : Fin d`. -/
theorem integrable_coord_mul_mvGaussianKernelFun_multivariateCauchy {d : ℕ} {σ : ℝ} (hσ : 0 < σ)
    (μ : EuclideanSpace ℝ (Fin d)) (k : Fin d) :
    Integrable (fun x ↦ x k * mvGaussianKernelFun σ x *
      ProbabilityTheory.multivariateCauchyPDFReal μ (1 : Matrix (Fin d) (Fin d) ℝ) x) volume := by
  have hcont : Continuous (fun x : EuclideanSpace ℝ (Fin d) ↦ x k * mvGaussianKernelFun σ x) :=
    (EuclideanSpace.proj k).continuous.mul (continuous_mvGaussianKernelFun σ)
  refine (ProbabilityTheory.integrable_multivariateCauchyPDFReal μ
    (1 : Matrix (Fin d) (Fin d) ℝ)).bdd_mul (c := σ / √(Real.exp 1))
    hcont.aestronglyMeasurable (Eventually.of_forall fun x ↦ ?_)
  rw [Real.norm_eq_abs]
  exact abs_coord_mul_mvGaussianKernelFun_le hσ x k

/-- Translation decomposition of the multivariate Cauchy weak first moment on the canonical
`ProbabilityTheory.multivariateCauchyPDFReal μ 1` density. -/
theorem mvWeakFirstMoment_multivariateCauchy_eq_mul_add_correction {d : ℕ} {σ : ℝ} (hσ : 0 < σ)
    (μ : EuclideanSpace ℝ (Fin d)) (k : Fin d) :
    mvWeakFirstMoment σ
        (ProbabilityTheory.multivariateCauchyPDFReal μ (1 : Matrix (Fin d) (Fin d) ℝ)) k =
      μ k * mvWeakZerothMoment σ
          (ProbabilityTheory.multivariateCauchyPDFReal μ (1 : Matrix (Fin d) (Fin d) ℝ)) +
        mvWeakFirstMomentCorrection σ μ
          (ProbabilityTheory.multivariateCauchyPDFReal μ (1 : Matrix (Fin d) (Fin d) ℝ)) k :=
  mvWeakFirstMoment_eq_mul_mvWeakZerothMoment_add_correction σ μ k
    (integrable_mvGaussianKernelFun_multivariateCauchy σ μ)
    (integrable_coord_mul_mvGaussianKernelFun_multivariateCauchy hσ μ k)

/-- The exact `d`-dimensional Cauchy location log-likelihood score
`∇_μ log f(x; μ) = ((d + 1) / (1 + ‖x - μ‖^2)) • (x - μ)`. -/
def mvCauchyLogLikScore {d : ℕ} (μ x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  (((d : ℝ) + 1) / (1 + ‖x - μ‖ ^ 2)) • (x - μ)

theorem mvCauchyLogLikScore_def {d : ℕ} (μ x : EuclideanSpace ℝ (Fin d)) :
    mvCauchyLogLikScore μ x = (((d : ℝ) + 1) / (1 + ‖x - μ‖ ^ 2)) • (x - μ) := by rfl

@[simp, grind =]
theorem mvCauchyLogLikScore_apply {d : ℕ} (μ x : EuclideanSpace ℝ (Fin d)) (k : Fin d) :
    mvCauchyLogLikScore μ x k = (((d : ℝ) + 1) / (1 + ‖x - μ‖ ^ 2)) * (x k - μ k) := by rfl

/-- Exact location log-likelihood gradient of the canonical isotropic `d`-dimensional Cauchy
density: `∇_μ log f(x; μ) = ((d + 1) / (1 + ‖x - μ‖^2)) • (x - μ)`. -/
theorem hasGradientAt_log_multivariateCauchyPDFReal_loc {d : ℕ} (μ x : EuclideanSpace ℝ (Fin d)) :
    HasGradientAt
      (fun μ' ↦ Real.log
        (ProbabilityTheory.multivariateCauchyPDFReal μ' (1 : Matrix (Fin d) (Fin d) ℝ) x))
      (mvCauchyLogLikScore μ x) μ := by
  have hshift : ∀ μ' : EuclideanSpace ℝ (Fin d),
      ProbabilityTheory.multivariateCauchyPDFReal μ' (1 : Matrix (Fin d) (Fin d) ℝ) x =
        ProbabilityTheory.multivariateCauchyPDFReal 0 (1 : Matrix (Fin d) (Fin d) ℝ) (x - μ') :=
    fun μ' ↦ by rw [multivariateCauchyPDFReal_one_eq, multivariateCauchyPDFReal_one_eq, sub_zero]
  have hg : HasFDerivAt
      (fun y : EuclideanSpace ℝ (Fin d) ↦
        Real.log (ProbabilityTheory.multivariateCauchyPDFReal 0 (1 : Matrix (Fin d) (Fin d) ℝ) y))
      (toDual ℝ (EuclideanSpace ℝ (Fin d))
        (-(((d : ℝ) + 1) / (1 + ‖x - μ‖ ^ 2)) • (x - μ))) (x - μ) := by
    have h0 := ProbabilityTheory.hasGradientAt_log_multivariateCauchyPDFReal_zero_one (x - μ)
    rw [Fintype.card_fin] at h0; exact hasGradientAt_iff_hasFDerivAt.mp h0
  have hsub : HasFDerivAt (fun μ' : EuclideanSpace ℝ (Fin d) ↦ x - μ')
      (-(ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d)))) μ :=
    (((hasFDerivAt_id (𝕜 := ℝ) μ).neg).const_add x).congr_of_eventuallyEq
      (Eventually.of_forall fun μ' ↦ sub_eq_add_neg x μ')
  have hcomp := hg.comp μ hsub
  have hdual :
      (toDual ℝ (EuclideanSpace ℝ (Fin d))
          (-(((d : ℝ) + 1) / (1 + ‖x - μ‖ ^ 2)) • (x - μ))).comp
        (-(ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d)))) =
        toDual ℝ (EuclideanSpace ℝ (Fin d)) (mvCauchyLogLikScore μ x) := by
    ext v; simp [mvCauchyLogLikScore, toDual_apply_apply]
  rw [hdual] at hcomp
  exact (hasGradientAt_iff_hasFDerivAt.mpr hcomp).congr_of_eventuallyEq
    (Eventually.of_forall fun μ' ↦ by simp only [Function.comp_apply, hshift])

/-- Sharp Euclidean norm bound on the `d`-dimensional Cauchy location log-likelihood score:
`‖mvCauchyLogLikScore μ x‖ ≤ (d + 1) / 2`. -/
theorem norm_mvCauchyLogLikScore_le {d : ℕ} (μ x : EuclideanSpace ℝ (Fin d)) :
    ‖mvCauchyLogLikScore μ x‖ ≤ ((d : ℝ) + 1) / 2 := by
  rw [mvCauchyLogLikScore, norm_smul, Real.norm_eq_abs,
    abs_of_pos (by positivity : 0 < ((d : ℝ) + 1) / (1 + ‖x - μ‖ ^ 2)),
    div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) zero_lt_two]
  have hsq : 0 ≤ (1 - ‖x - μ‖) ^ 2 := sq_nonneg _
  have hd : (0 : ℝ) < (d : ℝ) + 1 := by positivity
  nlinarith

/-- The multivariate Cauchy location log-likelihood score is Hampel B-robust. -/
theorem isBRobust_mvCauchyLogLikScore {d : ℕ} (μ : EuclideanSpace ℝ (Fin d)) :
    IsBRobust (mvCauchyLogLikScore μ) :=
  ⟨((d : ℝ) + 1) / 2, Set.forall_mem_range.mpr (norm_mvCauchyLogLikScore_le μ)⟩

private lemma tendsto_norm_sub_cocompact_atTop {d : ℕ} (μ : EuclideanSpace ℝ (Fin d)) :
    Tendsto (fun x : EuclideanSpace ℝ (Fin d) ↦ ‖x - μ‖)
      (cocompact (EuclideanSpace ℝ (Fin d))) atTop := by
  refine tendsto_atTop_mono (fun x ↦ ?_)
    (tendsto_atTop_add_const_right _ (-‖μ‖) tendsto_norm_cocompact_atTop)
  have htri : ‖x‖ ≤ ‖x - μ‖ + ‖μ‖ := by simpa only [sub_add_cancel] using norm_add_le (x - μ) μ
  linarith

/-- Redescent of the multivariate Cauchy location log-likelihood score along `cocompact`:
as `‖x‖ → ∞`, `mvCauchyLogLikScore μ x → 0`. -/
theorem tendsto_mvCauchyLogLikScore_cocompact {d : ℕ} (μ : EuclideanSpace ℝ (Fin d)) :
    Tendsto (mvCauchyLogLikScore μ) (cocompact (EuclideanSpace ℝ (Fin d))) (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have htop := tendsto_norm_sub_cocompact_atTop μ
  have hbound : Tendsto (fun x : EuclideanSpace ℝ (Fin d) ↦ ((d : ℝ) + 1) / ‖x - μ‖)
      (cocompact (EuclideanSpace ℝ (Fin d))) (𝓝 0) :=
    tendsto_const_nhds.div_atTop htop
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hbound
  filter_upwards [htop.eventually (eventually_gt_atTop (0 : ℝ))] with x hx
  rw [mvCauchyLogLikScore, norm_smul, Real.norm_eq_abs,
    abs_of_pos (by positivity : 0 < ((d : ℝ) + 1) / (1 + ‖x - μ‖ ^ 2)),
    div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) hx]
  have hd : (0 : ℝ) < (d : ℝ) + 1 := by positivity
  nlinarith

/-- **Erratum 5 (counterexample to the printed bivariate Cauchy score factor `2`)**:
for `d = 2`, at `μ = 0` and `x = (1, 0)`, the exact location log-likelihood gradient of
`multivariateCauchyPDFReal μ' 1 x` is `mvCauchyLogLikScore 0 x = (3 / 2) • x` (`d + 1 = 3`),
which strictly differs from the univariate expression `(2 / (1 + ‖x - μ‖^2)) • (x - μ) = x`. -/
theorem erratum_bivariateCauchy_score_coeff_counterexample :
    let μ : EuclideanSpace ℝ (Fin 2) := 0
    let x : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
    HasGradientAt
        (fun μ' ↦ Real.log
          (ProbabilityTheory.multivariateCauchyPDFReal μ' (1 : Matrix (Fin 2) (Fin 2) ℝ) x))
        (mvCauchyLogLikScore μ x) μ ∧
      mvCauchyLogLikScore μ x = (3 / 2 : ℝ) • x ∧
      (2 / (1 + ‖x - μ‖ ^ 2)) • (x - μ) = (1 : ℝ) • x ∧
      mvCauchyLogLikScore μ x ≠ (2 / (1 + ‖x - μ‖ ^ 2)) • (x - μ) ∧
      ¬ HasGradientAt
          (fun μ' ↦ Real.log
            (ProbabilityTheory.multivariateCauchyPDFReal μ' (1 : Matrix (Fin 2) (Fin 2) ℝ) x))
          ((2 / (1 + ‖x - μ‖ ^ 2)) • (x - μ)) μ := by
  intro μ x
  have hgrad := hasGradientAt_log_multivariateCauchyPDFReal_loc μ x
  have hnorm : ‖x‖ = 1 := by simp [x]
  have htrue : mvCauchyLogLikScore μ x = (3 / 2 : ℝ) • x := by
    simp only [mvCauchyLogLikScore, μ, sub_zero, hnorm]; norm_num
  have hprinted : (2 / (1 + ‖x - μ‖ ^ 2)) • (x - μ) = (1 : ℝ) • x := by
    simp only [μ, sub_zero, hnorm]; norm_num
  have hne : mvCauchyLogLikScore μ x ≠ (2 / (1 + ‖x - μ‖ ^ 2)) • (x - μ) := by
    rw [htrue, hprinted]; intro heq
    have h0 := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) heq
    simp [x] at h0; norm_num at h0
  exact ⟨hgrad, htrue, hprinted, hne, fun hbad ↦ hne (hgrad.unique hbad)⟩

/-- **Remark 5.1 (Elliptical laws without closed-form densities)**: for every stability index
`α ∈ (0, 2)`, the canonical symmetric `α`-stable law `TauCeti.Probability.stableMeasure α 0 1 0`
is a probability measure on `ℝ`. -/
theorem isProbabilityMeasure_symmetricStable {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 2) :
    IsProbabilityMeasure (TauCeti.Probability.stableMeasure α 0 1 0) :=
  TauCeti.Probability.isProbabilityMeasure_stableMeasure
    (Set.Ioo_subset_Ioc_self hα) (by simp) 1 0

/-- The characteristic function of the symmetric `α`-stable law (`α ∈ (0, 2)`) has real part
`exp(-|t|^α)`, defining the law without requiring a closed-form Lebesgue density. -/
theorem charFun_symmetricStable_re {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 2) (t : ℝ) :
    (charFun (TauCeti.Probability.stableMeasure α 0 1 0) t).re = Real.exp (-|t| ^ α) := by
  simpa only [NNReal.coe_one, one_mul] using
    TauCeti.Probability.charFun_stableMeasure_zero_skew_zero_location_re
      (Set.Ioo_subset_Ioc_self hα) 1 t

/-- Every weak moment integrand `x ↦ x^j φ(x)` is unconditionally integrable under the symmetric
`α`-stable law without requiring any closed-form density or classical moments. -/
theorem integrable_pow_mul_schwartz_symmetricStable (α : ℝ) (φ : 𝓢(ℝ, ℝ)) (j : ℕ) :
    Integrable (fun x : ℝ ↦ x ^ j * φ x) (TauCeti.Probability.stableMeasure α 0 1 0) :=
  integrable_pow_mul_schwartz (TauCeti.Probability.stableMeasure α 0 1 0) φ j

/-- For `α ∈ (0, 2)` and any positive Schwartz kernel `φ`, the zeroth weak moment of the symmetric
`α`-stable law is strictly positive. -/
theorem weakMoment_zero_pos_symmetricStable {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 2) {φ : 𝓢(ℝ, ℝ)}
    (hφ : IsPositiveSchwartzKernel φ) :
    0 < weakMoment (TauCeti.Probability.stableMeasure α 0 1 0) φ 0 := by
  have : IsProbabilityMeasure (TauCeti.Probability.stableMeasure α 0 1 0) :=
    isProbabilityMeasure_symmetricStable hα
  exact weakMoment_zero_pos_of_isPositiveSchwartzKernel _ hφ

/-- Distributional pairing matches the measure-level weak moment of every order `j` for the
symmetric `α`-stable law, illustrating Remark 5.1 without explicit densities. -/
theorem distWeakMoment_symmetricStable (α : ℝ) (φ : 𝓢(ℝ, ℝ)) (j : ℕ) :
    distWeakMoment (measureToTempered (TauCeti.Probability.stableMeasure α 0 1 0)) φ j =
      weakMoment (TauCeti.Probability.stableMeasure α 0 1 0) φ j :=
  distWeakMoment_measureToTempered (TauCeti.Probability.stableMeasure α 0 1 0) φ j

/-! ### 2. Bivariate Student $t_3$ Location–Scale Model (§6.4) -/

/-- The canonical bivariate Student `t_3` location–scale probability measure on `ℝ^2` with
location `μ` and isotropic scale matrix `s^2 I_2`. -/
def bivariateT3Measure (μ : EuclideanSpace ℝ (Fin 2)) (s : ℝ) :
    Measure (EuclideanSpace ℝ (Fin 2)) :=
  TauCeti.Probability.multivariateTMeasure μ (s ^ 2 • (1 : Matrix (Fin 2) (Fin 2) ℝ)) 3

theorem bivariateT3Measure_def (μ : EuclideanSpace ℝ (Fin 2)) (s : ℝ) :
    bivariateT3Measure μ s =
      TauCeti.Probability.multivariateTMeasure μ (s ^ 2 • (1 : Matrix (Fin 2) (Fin 2) ℝ)) 3 := by
  rfl

private lemma posDef_sq_smul_one_fin_two {s : ℝ} (hs : 0 < s) :
    (s ^ 2 • (1 : Matrix (Fin 2) (Fin 2) ℝ)).PosDef :=
  Matrix.PosDef.one.smul (sq_pos_of_pos hs)

/-- For every `μ ∈ ℝ^2` and `s > 0`, `bivariateT3Measure μ s` is a probability measure. -/
theorem isProbabilityMeasure_bivariateT3Measure (μ : EuclideanSpace ℝ (Fin 2)) {s : ℝ}
    (hs : 0 < s) : IsProbabilityMeasure (bivariateT3Measure μ s) :=
  TauCeti.Probability.isProbabilityMeasure_multivariateTMeasure μ (by norm_num)
    (posDef_sq_smul_one_fin_two hs).posSemidef

/-- Closed-form bivariate Student `t_3` density on the canonical carrier
`TauCeti.Probability.multivariateTPDFReal`. -/
theorem bivariateT3PDFReal_eq (μ : EuclideanSpace ℝ (Fin 2)) {s : ℝ} (hs : 0 < s)
    (x : EuclideanSpace ℝ (Fin 2)) :
    TauCeti.Probability.multivariateTPDFReal μ (s ^ 2 • (1 : Matrix (Fin 2) (Fin 2) ℝ)) 3 x =
      Real.Gamma (5 / 2) / (Real.Gamma (3 / 2) * (3 * Real.pi * s ^ 2)) *
        (1 + ‖x - μ‖ ^ 2 / (3 * s ^ 2)) ^ (-(5 / 2 : ℝ)) := by
  have hS : (s ^ 2 • (1 : Matrix (Fin 2) (Fin 2) ℝ)).PosDef := posDef_sq_smul_one_fin_two hs
  rw [TauCeti.Probability.multivariateTPDFReal_of_posDef μ (by norm_num) hS x]
  have hcard : (Fintype.card (Fin 2) : ℝ) = 2 := by simp
  have hdet : √((s ^ 2 • (1 : Matrix (Fin 2) (Fin 2) ℝ)).det) = s ^ 2 := by
    rw [Matrix.det_smul, Fintype.card_fin, Matrix.det_one, mul_one, Real.sqrt_sq (sq_nonneg s)]
  have hinv : (s ^ 2 • (1 : Matrix (Fin 2) (Fin 2) ℝ))⁻¹ =
      (s ^ 2)⁻¹ • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    refine Matrix.inv_eq_right_inv ?_
    rw [Matrix.mul_smul, Matrix.smul_mul, mul_one, smul_smul,
      inv_mul_cancel₀ (pow_ne_zero 2 hs.ne'), one_smul]
  have hlin : (s ^ 2 • (1 : Matrix (Fin 2) (Fin 2) ℝ))⁻¹.toEuclideanLin (x - μ) =
      (s ^ 2)⁻¹ • (x - μ) := by rw [hinv]; ext i; simp
  rw [hcard, hdet, hlin, real_inner_smul_right, real_inner_self_eq_norm_sq]
  have hpi : (3 * Real.pi) ^ ((2 : ℝ) / 2) = 3 * Real.pi := by norm_num
  have hnum : ((3 : ℝ) + 2) / 2 = 5 / 2 := by norm_num
  rw [hpi, hnum]; congr 1
  · ring
  · congr 2; field_simp [hs.ne']

/-- Normalization of the bivariate Student `t_3` density for `s > 0`. -/
theorem integral_bivariateT3PDFReal_eq_one (μ : EuclideanSpace ℝ (Fin 2)) {s : ℝ} (hs : 0 < s) :
    ∫ x, TauCeti.Probability.multivariateTPDFReal μ
      (s ^ 2 • (1 : Matrix (Fin 2) (Fin 2) ℝ)) 3 x = 1 :=
  TauCeti.Probability.integral_multivariateTPDFReal_eq_one μ (by norm_num)
    (posDef_sq_smul_one_fin_two hs)

/-- Exact marginal variance of each coordinate of `bivariateT3Measure μ s`:
`Var(X_i) = 3 s^2 = s^2 · ν / (ν - 2)` for `ν = 3` and `s > 0`. -/
theorem variance_coord_bivariateT3Measure (μ : EuclideanSpace ℝ (Fin 2)) {s : ℝ} (hs : 0 < s)
    (i : Fin 2) :
    Var[fun x : EuclideanSpace ℝ (Fin 2) ↦ x i; bivariateT3Measure μ s] = 3 * s ^ 2 := by
  have : IsProbabilityMeasure (TauCeti.Probability.studentTMeasure 3) :=
    TauCeti.Probability.isProbabilityMeasure_studentTMeasure (by norm_num)
  have hmap : (bivariateT3Measure μ s).map (fun x : EuclideanSpace ℝ (Fin 2) ↦ x i) =
      (TauCeti.Probability.studentTMeasure 3).map fun t ↦ μ i + s * t := by
    have h := TauCeti.Probability.map_eval_multivariateTMeasure μ
      (posDef_sq_smul_one_fin_two hs).posSemidef 3 i
    have hdiag : √((s ^ 2 • (1 : Matrix (Fin 2) (Fin 2) ℝ)) i i) = s := by
      simp [Real.sqrt_sq hs.le]
    simpa only [bivariateT3Measure, hdiag] using h
  have hmeas : AEMeasurable (fun x : EuclideanSpace ℝ (Fin 2) ↦ x i) (bivariateT3Measure μ s) :=
    (EuclideanSpace.proj i).continuous.measurable.aemeasurable
  have hvar_map : Var[id; (bivariateT3Measure μ s).map (fun x ↦ x i)] =
      Var[fun x : EuclideanSpace ℝ (Fin 2) ↦ x i; bivariateT3Measure μ s] := by
    simpa only [Function.id_comp] using variance_map aemeasurable_id hmeas
  rw [← hvar_map, hmap, TauCeti.Probability.variance_id_map_affine,
    TauCeti.Probability.variance_id_studentTMeasure (by norm_num : (2 : ℝ) < 3)]
  ring

/-- Exact marginal standard deviation of each coordinate of `bivariateT3Measure μ s`:
`√Var(X_i) = s √3`, explaining the systematic bias `s (√3 - 1)` of sample SD for `s`. -/
theorem sqrt_variance_coord_bivariateT3Measure (μ : EuclideanSpace ℝ (Fin 2)) {s : ℝ} (hs : 0 < s)
    (i : Fin 2) :
    √(Var[fun x : EuclideanSpace ℝ (Fin 2) ↦ x i; bivariateT3Measure μ s]) = s * √3 := by
  rw [variance_coord_bivariateT3Measure μ hs i, Real.sqrt_mul (by norm_num), Real.sqrt_sq hs.le,
    mul_comm]

/-- The exact bivariate Student `t_3` scale log-likelihood score
`∂_s log f(x; μ, s) = s⁻¹ * (-2 + 5 ‖x - μ‖^2 / (3 s^2 + ‖x - μ‖^2))`. -/
def bivariateT3ScaleLogLikScore (μ : EuclideanSpace ℝ (Fin 2)) (s : ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  s⁻¹ * (-2 + 5 * ‖x - μ‖ ^ 2 / (3 * s ^ 2 + ‖x - μ‖ ^ 2))

theorem bivariateT3ScaleLogLikScore_def (μ : EuclideanSpace ℝ (Fin 2)) (s : ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    bivariateT3ScaleLogLikScore μ s x =
      s⁻¹ * (-2 + 5 * ‖x - μ‖ ^ 2 / (3 * s ^ 2 + ‖x - μ‖ ^ 2)) := by rfl

@[simp, grind =]
theorem bivariateT3ScaleLogLikScore_apply (μ : EuclideanSpace ℝ (Fin 2)) (s : ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    bivariateT3ScaleLogLikScore μ s x =
      s⁻¹ * (-2 + 5 * ‖x - μ‖ ^ 2 / (3 * s ^ 2 + ‖x - μ‖ ^ 2)) := by rfl

/-- Exact scale derivative of the log-density of the canonical bivariate Student `t_3` model for
`s > 0`. -/
theorem hasDerivAt_log_bivariateT3PDFReal_scale (μ : EuclideanSpace ℝ (Fin 2)) {s : ℝ}
    (hs : 0 < s) (x : EuclideanSpace ℝ (Fin 2)) :
    HasDerivAt
      (fun s' : ℝ ↦ Real.log (TauCeti.Probability.multivariateTPDFReal μ
        (s' ^ 2 • (1 : Matrix (Fin 2) (Fin 2) ℝ)) 3 x))
      (bivariateT3ScaleLogLikScore μ s x) s := by
  let r2 : ℝ := ‖x - μ‖ ^ 2
  let C₀ : ℝ := Real.Gamma (5 / 2) / (Real.Gamma (3 / 2) * (3 * Real.pi))
  have hG3 : 0 < Real.Gamma (3 / 2) := Real.Gamma_pos_of_pos (by norm_num)
  have hC₀ : 0 < C₀ := div_pos (Real.Gamma_pos_of_pos (by norm_num)) (by positivity)
  have hev : (fun s' : ℝ ↦ Real.log (TauCeti.Probability.multivariateTPDFReal μ
        (s' ^ 2 • (1 : Matrix (Fin 2) (Fin 2) ℝ)) 3 x)) =ᶠ[𝓝 s]
      fun s' : ℝ ↦ Real.log C₀ + (5 / 2 : ℝ) * Real.log 3 + 3 * Real.log s' -
        (5 / 2 : ℝ) * Real.log (3 * s' ^ 2 + r2) := by
    filter_upwards [Ioi_mem_nhds hs] with s' (hs' : 0 < s')
    rw [bivariateT3PDFReal_eq μ hs' x]
    have hden : 0 < 3 * s' ^ 2 := by positivity
    have hnum : 0 < 3 * s' ^ 2 + r2 := by positivity
    have hbase : 1 + r2 / (3 * s' ^ 2) = (3 * s' ^ 2 + r2) / (3 * s' ^ 2) := by
      field_simp [hden.ne']
    have hpref : Real.Gamma (5 / 2) / (Real.Gamma (3 / 2) * (3 * Real.pi * s' ^ 2)) =
        C₀ / s' ^ 2 := by dsimp only [C₀]; field_simp [hG3.ne', Real.pi_ne_zero, hs'.ne']
    rw [hpref, hbase, Real.log_mul (div_pos hC₀ (sq_pos_of_pos hs')).ne'
        (Real.rpow_pos_of_pos (div_pos hnum hden) _).ne',
      Real.log_div hC₀.ne' (sq_pos_of_pos hs').ne', Real.log_pow,
      Real.log_rpow (div_pos hnum hden), Real.log_div hnum.ne' hden.ne',
      Real.log_mul (by norm_num) (sq_pos_of_pos hs').ne', Real.log_pow]
    push_cast; ring
  have hlog_s : HasDerivAt (fun s' : ℝ ↦ 3 * Real.log s') (3 * s⁻¹) s :=
    (Real.hasDerivAt_log hs.ne').const_mul 3
  have hinner : HasDerivAt (fun s' : ℝ ↦ 3 * s' ^ 2 + r2) (6 * s) s := by
    have hpow : HasDerivAt (fun s' : ℝ ↦ s' ^ 2) (2 * s) s := by
      simpa only [Nat.cast_ofNat, Nat.reduceSub, pow_one] using hasDerivAt_pow 2 s
    convert (hpow.const_mul 3).add_const r2 using 1; ring
  have h3s2 : 3 * s ^ 2 + r2 ≠ 0 := by positivity
  have htot := (hlog_s.const_add (Real.log C₀ + (5 / 2 : ℝ) * Real.log 3)).sub
    ((hinner.log h3s2).const_mul (5 / 2 : ℝ))
  refine (htot.congr_of_eventuallyEq hev).congr_deriv ?_
  rw [bivariateT3ScaleLogLikScore_def]; dsimp only [r2]; field_simp [hs.ne', h3s2]; ring

/-- **Erratum 6 (counterexample to unboundedness of the bivariate $t_3$ scale score)**:
for every `s > 0` and every `μ, x ∈ ℝ^2`, the true scale log-likelihood score satisfies
`-2 / s ≤ ∂_s log f(x; μ, s) < 3 / s`, hence `|∂_s log f(x; μ, s)| ≤ 3 / s`. Thus the $t_3$ scale
score is globally bounded (B-robust) rather than growing without bound for large observations. -/
theorem erratum_bivariateT3_scaleScore_bounded (μ : EuclideanSpace ℝ (Fin 2)) {s : ℝ}
    (hs : 0 < s) (x : EuclideanSpace ℝ (Fin 2)) :
    -2 / s ≤ bivariateT3ScaleLogLikScore μ s x ∧
      bivariateT3ScaleLogLikScore μ s x < 3 / s ∧
      |bivariateT3ScaleLogLikScore μ s x| ≤ 3 / s := by
  have hfrac_nn : 0 ≤ 5 * ‖x - μ‖ ^ 2 / (3 * s ^ 2 + ‖x - μ‖ ^ 2) := by positivity
  have hfrac_lt : 5 * ‖x - μ‖ ^ 2 / (3 * s ^ 2 + ‖x - μ‖ ^ 2) < 5 := by
    rw [div_lt_iff₀ (by positivity)]; nlinarith [sq_pos_of_pos hs]
  have hlo : -2 / s ≤ bivariateT3ScaleLogLikScore μ s x := by
    rw [bivariateT3ScaleLogLikScore_def, div_eq_inv_mul (-2) s]
    exact mul_le_mul_of_nonneg_left (by linarith) (inv_nonneg.mpr hs.le)
  have hhi : bivariateT3ScaleLogLikScore μ s x < 3 / s := by
    rw [bivariateT3ScaleLogLikScore_def, div_eq_inv_mul 3 s]
    exact mul_lt_mul_of_pos_left (by linarith) (inv_pos.mpr hs)
  refine ⟨hlo, hhi, abs_le.mpr ⟨?_, hhi.le⟩⟩
  exact (by
    rw [← neg_div, div_le_div_iff_of_pos_right hs]; norm_num : -(3 / s) ≤ -2 / s).trans hlo

/-- The bivariate Student `t_3` scale log-likelihood score is Hampel B-robust for `s > 0`. -/
theorem isBRobust_bivariateT3ScaleLogLikScore (μ : EuclideanSpace ℝ (Fin 2)) {s : ℝ}
    (hs : 0 < s) : IsBRobust (bivariateT3ScaleLogLikScore μ s) :=
  ⟨3 / s, Set.forall_mem_range.mpr fun x ↦ by
    simpa only [Real.norm_eq_abs] using (erratum_bivariateT3_scaleScore_bounded μ hs x).2.2⟩

/-- **Sharp repair of Erratum 6 (non-redescent of the bivariate $t_3$ scale score)**:
as `‖x‖ → ∞`, the bivariate `t_3` scale log-likelihood score converges to the strictly positive
limit `3 / s > 0` rather than redescending to `0`, so remote outliers exert a persistent upward
pull on the scale MLE. -/
theorem tendsto_bivariateT3ScaleLogLikScore_cocompact (μ : EuclideanSpace ℝ (Fin 2)) {s : ℝ}
    (hs : 0 < s) :
    Tendsto (bivariateT3ScaleLogLikScore μ s)
      (cocompact (EuclideanSpace ℝ (Fin 2))) (𝓝 (3 / s)) := by
  have h_eq : bivariateT3ScaleLogLikScore μ s =
      fun x ↦ 3 / s - 15 * s / (3 * s ^ 2 + ‖x - μ‖ ^ 2) := by
    ext x
    have hden : 3 * s ^ 2 + ‖x - μ‖ ^ 2 ≠ 0 := by positivity
    rw [bivariateT3ScaleLogLikScore_def]; field_simp [hs.ne', hden]; ring
  rw [h_eq]
  have hsq : Tendsto (fun x : EuclideanSpace ℝ (Fin 2) ↦ 3 * s ^ 2 + ‖x - μ‖ ^ 2)
      (cocompact (EuclideanSpace ℝ (Fin 2))) atTop :=
    tendsto_atTop_add_const_left _ (3 * s ^ 2)
      ((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp (tendsto_norm_sub_cocompact_atTop μ))
  simpa only [sub_zero] using tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop hsq)

/-- The sum-of-squares weak moment score `‖x‖^2 φ_σ(x) - m₂` used for scale estimation in the
bivariate Student `t_3` location–scale GMM estimator. -/
def bivariateT3SumSqScore {d : ℕ} (σ m₂ : ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ‖x‖ ^ 2 * mvGaussianKernelFun σ x - m₂

theorem bivariateT3SumSqScore_def {d : ℕ} (σ m₂ : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    bivariateT3SumSqScore σ m₂ x = ‖x‖ ^ 2 * mvGaussianKernelFun σ x - m₂ := by rfl

@[simp, grind =]
theorem bivariateT3SumSqScore_apply {d : ℕ} (σ m₂ : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    bivariateT3SumSqScore σ m₂ x = ‖x‖ ^ 2 * mvGaussianKernelFun σ x - m₂ := by rfl

/-- Global bound on the sum-of-squares weak moment score for scale:
`|‖x‖^2 φ_σ(x) - m₂| ≤ 2 σ^2 / e + |m₂|`. -/
theorem abs_bivariateT3SumSqScore_le {d : ℕ} {σ : ℝ} (hσ : 0 < σ) (m₂ : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    |bivariateT3SumSqScore σ m₂ x| ≤ 2 * σ ^ 2 / Real.exp 1 + |m₂| := by
  rw [bivariateT3SumSqScore]
  calc |‖x‖ ^ 2 * mvGaussianKernelFun σ x - m₂|
      ≤ |‖x‖ ^ 2 * mvGaussianKernelFun σ x| + |m₂| := abs_sub _ _
    _ = ‖x‖ ^ 2 * gaussianKernelFun σ ‖x‖ + |m₂| := by
        rw [mvGaussianKernelFun_eq_gaussianKernelFun_norm,
          abs_of_nonneg (mul_nonneg (sq_nonneg _) (gaussianKernelFun_nonneg σ _))]
    _ ≤ 2 * σ ^ 2 / Real.exp 1 + |m₂| := by gcongr; exact sq_mul_gaussianKernelFun_le hσ ‖x‖

/-- The sum-of-squares weak moment score is Hampel B-robust. -/
theorem isBRobust_bivariateT3SumSqScore {d : ℕ} {σ : ℝ} (hσ : 0 < σ) (m₂ : ℝ) :
    IsBRobust (bivariateT3SumSqScore (d := d) σ m₂) :=
  ⟨2 * σ ^ 2 / Real.exp 1 + |m₂|, Set.forall_mem_range.mpr fun x ↦ by
    simpa only [Real.norm_eq_abs] using abs_bivariateT3SumSqScore_le hσ m₂ x⟩

/-- **Redescent of the weak sum-of-squares scale score**: in contrast to the non-redescending
bivariate `t_3` scale likelihood score, the data-dependent part `x ↦ ‖x‖^2 φ_σ(x)` vanishes as
`‖x‖ → ∞`. -/
theorem tendsto_bivariateT3SumSqScore_add_cocompact {d : ℕ} {σ : ℝ} (hσ : 0 < σ) :
    Tendsto (fun x : EuclideanSpace ℝ (Fin d) ↦ ‖x‖ ^ 2 * mvGaussianKernelFun σ x)
      (cocompact (EuclideanSpace ℝ (Fin d))) (𝓝 0) := by
  have h_eq : (fun x : EuclideanSpace ℝ (Fin d) ↦ ‖x‖ ^ 2 * mvGaussianKernelFun σ x) =
      fun x ↦ ‖x‖ ^ 2 * gaussianKernel σ hσ ‖x‖ := by
    ext x; rw [gaussianKernel_apply, mvGaussianKernelFun_eq_gaussianKernelFun_norm]
  rw [h_eq]
  exact (tendsto_schwartzMonomial_cocompact (gaussianKernel σ hσ) 2).comp
    tendsto_norm_cocompact_real

/-- The sum-of-squares weak score redescends to the finite constant `-m₂` along `cocompact`. -/
theorem tendsto_bivariateT3SumSqScore_cocompact {d : ℕ} {σ : ℝ} (hσ : 0 < σ) (m₂ : ℝ) :
    Tendsto (bivariateT3SumSqScore (d := d) σ m₂)
      (cocompact (EuclideanSpace ℝ (Fin d))) (𝓝 (-m₂)) := by
  have h_eq : bivariateT3SumSqScore (d := d) σ m₂ =
      fun x ↦ ‖x‖ ^ 2 * mvGaussianKernelFun σ x - m₂ := rfl
  rw [h_eq]
  simpa only [zero_sub] using
    (tendsto_bivariateT3SumSqScore_add_cocompact (d := d) hσ).sub tendsto_const_nhds

/-! ### 3. Non-Dominated Moving-Atom Location Model (§5.4, §6.5) -/

/-- The moving-atom location probability measure `P_θ = (1/2) δ_θ + (1/2) N(0, 1)` on `ℝ`. -/
def movingAtomMeasure (θ : ℝ) : Measure ℝ :=
  (2⁻¹ : ℝ≥0∞) • Measure.dirac θ + (2⁻¹ : ℝ≥0∞) • gaussianReal 0 1

theorem movingAtomMeasure_def (θ : ℝ) :
    movingAtomMeasure θ = (2⁻¹ : ℝ≥0∞) • Measure.dirac θ + (2⁻¹ : ℝ≥0∞) • gaussianReal 0 1 := by
  rfl

/-- For every `θ : ℝ`, `movingAtomMeasure θ` is a probability measure on `ℝ`. -/
instance isProbabilityMeasure_movingAtomMeasure (θ : ℝ) :
    IsProbabilityMeasure (movingAtomMeasure θ) where
  measure_univ := by
    simp only [movingAtomMeasure, add_apply, smul_apply, measure_univ, smul_eq_mul, mul_one]
    exact ENNReal.inv_two_add_inv_two

/-- Every measure `movingAtomMeasure θ` assigns mass `1/2` to the singleton `{θ}`. -/
@[simp, grind =]
theorem movingAtomMeasure_singleton (θ : ℝ) : movingAtomMeasure θ {θ} = 2⁻¹ := by
  have : NullSingletonClass (gaussianReal 0 1) := nullSingletonClass_gaussianReal one_ne_zero
  simp [movingAtomMeasure, Measure.dirac_apply' θ (measurableSet_singleton θ)]

/-- **Non-Domination Theorem for the Moving-Atom Model**: there does not exist any `σ`-finite
measure `ν` on `ℝ` such that `movingAtomMeasure θ ≪ ν` for all `θ : ℝ`. Consequently, the family
`{P_θ}_{θ ∈ ℝ}` has no common dominating `σ`-finite measure and no likelihood function. -/
theorem not_exists_sigmaFinite_dominating_movingAtomMeasure :
    ¬ ∃ (ν : Measure ℝ), SigmaFinite ν ∧ ∀ θ : ℝ, movingAtomMeasure θ ≪ ν := by
  rintro ⟨ν, hν_sf, hdom⟩; have : SigmaFinite ν := hν_sf
  have h_atom (θ : ℝ) : 0 < ν {θ} := by
    rw [pos_iff_ne_zero]; intro h0; have hθ := hdom θ h0
    rw [movingAtomMeasure_singleton] at hθ; exact ENNReal.inv_ne_zero.mpr (by norm_num) hθ
  let A : ℕ → ℕ → Set ℝ := fun n k ↦ {θ ∈ spanningSets ν n | ((k : ℝ≥0∞) + 1)⁻¹ ≤ ν {θ}}
  have h_univ : (Set.univ : Set ℝ) = ⋃ n : ℕ, ⋃ k : ℕ, A n k := by
    ext θ; simp only [Set.mem_univ, Set.mem_iUnion, A, Set.mem_sep_iff, true_iff]
    obtain ⟨n, hn⟩ := Set.mem_iUnion.mp (by rw [iUnion_spanningSets ν]; exact Set.mem_univ θ)
    obtain ⟨k, hk⟩ := ENNReal.exists_nat_gt (ENNReal.inv_ne_top.mpr (h_atom θ).ne')
    exact ⟨n, k, hn,
      ENNReal.inv_le_iff_inv_le.mpr (hk.le.trans (le_add_of_nonneg_right zero_le_one))⟩
  have h_finite (n k : ℕ) : (A n k).Finite := by
    by_contra h_inf; have h_inf' : (A n k).Infinite := h_inf
    obtain ⟨B, hB⟩ := ENNReal.exists_nat_gt (measure_spanningSets_lt_top ν n).ne
    let M : ℕ := B * (k + 1)
    obtain ⟨s, hs_sub, hs_card⟩ := h_inf'.exists_subset_card_eq M
    have h_disj : (s : Set ℝ).PairwiseDisjoint (fun θ : ℝ ↦ ({θ} : Set ℝ)) :=
      fun x _ y _ hxy ↦ Set.disjoint_singleton.mpr hxy
    have h_sum_eq : (∑ θ ∈ s, ν {θ}) = ν (⋃ θ ∈ s, ({θ} : Set ℝ)) :=
      (measure_biUnion_finset h_disj fun _ _ ↦ measurableSet_singleton _).symm
    have h_bUnion_sub : (⋃ θ ∈ s, ({θ} : Set ℝ)) ⊆ spanningSets ν n := by
      intro x hx; simp only [Set.mem_iUnion, Set.mem_singleton_iff] at hx
      rcases hx with ⟨θ, hθs, rfl⟩; exact (hs_sub hθs).1
    have h_le : (∑ θ ∈ s, ν {θ}) ≤ ν (spanningSets ν n) :=
      h_sum_eq.le.trans (measure_mono h_bUnion_sub)
    have h_ge : (M : ℝ≥0∞) * ((k : ℝ≥0∞) + 1)⁻¹ ≤ ∑ θ ∈ s, ν {θ} := by
      calc (M : ℝ≥0∞) * ((k : ℝ≥0∞) + 1)⁻¹
          = ∑ _θ ∈ s, ((k : ℝ≥0∞) + 1)⁻¹ := by rw [Finset.sum_const, hs_card, nsmul_eq_mul]
        _ ≤ ∑ θ ∈ s, ν {θ} := Finset.sum_le_sum fun θ hθs ↦ (hs_sub hθs).2
    have h_k_ne_zero : ((k : ℝ≥0∞) + 1) ≠ 0 := by positivity
    have h_k_ne_top : ((k : ℝ≥0∞) + 1) ≠ ⊤ :=
      ENNReal.add_ne_top.mpr ⟨ENNReal.natCast_ne_top k, ENNReal.one_ne_top⟩
    have h_span_lt : ν (spanningSets ν n) < (M : ℝ≥0∞) * ((k : ℝ≥0∞) + 1)⁻¹ := by
      calc ν (spanningSets ν n) < (B : ℝ≥0∞) := hB
        _ = ((B : ℝ≥0∞) * ((k : ℝ≥0∞) + 1)) * ((k : ℝ≥0∞) + 1)⁻¹ := by
            rw [mul_assoc, ENNReal.mul_inv_cancel h_k_ne_zero h_k_ne_top, mul_one]
        _ = (M : ℝ≥0∞) * ((k : ℝ≥0∞) + 1)⁻¹ := by dsimp only [M]; push_cast; rfl
    exact (h_span_lt.trans_le (h_ge.trans h_le)).false
  have h_count : (Set.univ : Set ℝ).Countable := by
    rw [h_univ]
    exact Set.countable_iUnion fun n ↦ Set.countable_iUnion fun k ↦ (h_finite n k).countable
  have h_vol : (volume : Measure ℝ) (Set.Icc 0 1) = 0 :=
    (h_count.mono (Set.subset_univ _)).measure_zero volume
  rw [Real.volume_Icc] at h_vol; norm_num at h_vol

/-- Any function `g : ℝ → ℝ` that is integrable under `gaussianReal 0 1` is integrable under
`movingAtomMeasure θ`. -/
theorem integrable_movingAtomMeasure_of_integrable_gaussianReal {θ : ℝ} {g : ℝ → ℝ}
    (hg : Integrable g (gaussianReal 0 1)) : Integrable g (movingAtomMeasure θ) := by
  rw [movingAtomMeasure_def]
  have h_dirac : Integrable g (Measure.dirac θ) := integrable_dirac eNorm_lt_top
  exact (h_dirac.smul_measure (ENNReal.inv_ne_top.mpr (by norm_num))).add_measure
    (hg.smul_measure (ENNReal.inv_ne_top.mpr (by norm_num)))

/-- Integration decomposition under the moving-atom measure: for any `g : ℝ → ℝ` integrable under
`gaussianReal 0 1`, `∫ g(x) dP_θ(x) = (1/2) g(θ) + (1/2) ∫ g(x) dN(0, 1)(x)`. -/
theorem integral_movingAtomMeasure {θ : ℝ} {g : ℝ → ℝ}
    (hg : Integrable g (gaussianReal 0 1)) :
    ∫ x, g x ∂movingAtomMeasure θ = 2⁻¹ * g θ + 2⁻¹ * ∫ x, g x ∂gaussianReal 0 1 := by
  rw [movingAtomMeasure_def]
  have h_dirac : Integrable g ((2⁻¹ : ℝ≥0∞) • Measure.dirac θ) :=
    (integrable_dirac eNorm_lt_top).smul_measure (ENNReal.inv_ne_top.mpr (by norm_num))
  have h_gauss : Integrable g ((2⁻¹ : ℝ≥0∞) • gaussianReal 0 1) :=
    hg.smul_measure (ENNReal.inv_ne_top.mpr (by norm_num))
  rw [integral_add_measure h_dirac h_gauss, integral_smul_measure, integral_smul_measure,
    integral_dirac]
  simp [ENNReal.toReal_inv]

/-- The symmetric standard Gaussian background `N(0, 1)` contributes zero to the first weak moment
with respect to the symmetric Gaussian kernel `φ_σ`. -/
@[simp]
theorem integral_mul_gaussianKernelFun_gaussianReal_zero (σ : ℝ) :
    ∫ x, x * gaussianKernelFun σ x ∂gaussianReal 0 1 = 0 := by
  rw [integral_gaussianReal_eq_integral_smul one_ne_zero]
  have h_odd : ∫ x : ℝ, gaussianPDFReal 0 1 (-x) • (-x * gaussianKernelFun σ (-x)) =
      -(∫ x : ℝ, gaussianPDFReal 0 1 x • (x * gaussianKernelFun σ x)) := by
    have h_congr : (fun x : ℝ ↦ gaussianPDFReal 0 1 (-x) • (-x * gaussianKernelFun σ (-x))) =
        fun x : ℝ ↦ -(gaussianPDFReal 0 1 x • (x * gaussianKernelFun σ x)) := by
      ext x; simp [gaussianPDFReal, gaussianKernelFun_neg, smul_eq_mul]
    rw [h_congr, integral_neg]
  have h_inv := integral_neg_eq_self
    (fun x : ℝ ↦ gaussianPDFReal 0 1 x • (x * gaussianKernelFun σ x)) volume
  linarith

/-- The closed-form weak first moment `{}^{(φ)}m_1(θ; σ) = (1/2) θ exp(-θ^2 / (2σ^2))` of the
moving-atom location model. -/
def movingAtomWeakMoment1 (σ θ : ℝ) : ℝ :=
  2⁻¹ * θ * Real.exp (-θ ^ 2 / (2 * σ ^ 2))

theorem movingAtomWeakMoment1_def (σ θ : ℝ) :
    movingAtomWeakMoment1 σ θ = 2⁻¹ * θ * Real.exp (-θ ^ 2 / (2 * σ ^ 2)) := by rfl

theorem movingAtomWeakMoment1_eq_mul_gaussianKernelFun (σ θ : ℝ) :
    movingAtomWeakMoment1 σ θ = 2⁻¹ * (θ * gaussianKernelFun σ θ) := by
  rw [movingAtomWeakMoment1, gaussianKernelFun_def, mul_assoc]

@[simp, grind =]
theorem movingAtomWeakMoment1_zero (σ : ℝ) : movingAtomWeakMoment1 σ 0 = 0 := by
  simp [movingAtomWeakMoment1]

@[simp, grind =]
theorem movingAtomWeakMoment1_neg (σ θ : ℝ) :
    movingAtomWeakMoment1 σ (-θ) = -movingAtomWeakMoment1 σ θ := by
  simp only [movingAtomWeakMoment1, neg_sq]; ring

/-- The closed-form parameter derivative
`∂_θ {}^{(φ)}m_1(θ; σ) = (1/2) exp(-θ^2 / (2σ^2)) (1 - θ^2 / σ^2)` of the moving-atom weak first
moment. -/
def movingAtomWeakMoment1Deriv (σ θ : ℝ) : ℝ :=
  2⁻¹ * Real.exp (-θ ^ 2 / (2 * σ ^ 2)) * (1 - θ ^ 2 / σ ^ 2)

theorem movingAtomWeakMoment1Deriv_def (σ θ : ℝ) :
    movingAtomWeakMoment1Deriv σ θ =
      2⁻¹ * Real.exp (-θ ^ 2 / (2 * σ ^ 2)) * (1 - θ ^ 2 / σ ^ 2) := by rfl

@[simp, grind =]
theorem movingAtomWeakMoment1Deriv_zero {σ : ℝ} : movingAtomWeakMoment1Deriv σ 0 = 2⁻¹ := by
  simp [movingAtomWeakMoment1Deriv]

@[simp, grind =]
theorem movingAtomWeakMoment1Deriv_neg (σ θ : ℝ) :
    movingAtomWeakMoment1Deriv σ (-θ) = movingAtomWeakMoment1Deriv σ θ := by
  simp [movingAtomWeakMoment1Deriv]

/-- Closed-form evaluation of the moving-atom first weak moment:
`weakMoment (movingAtomMeasure θ) (gaussianKernel σ hσ) 1 = (1/2) θ exp(-θ^2 / (2σ^2))`. -/
theorem weakMoment_movingAtomMeasure_one {σ : ℝ} (hσ : 0 < σ) (θ : ℝ) :
    weakMoment (movingAtomMeasure θ) (gaussianKernel σ hσ) 1 = movingAtomWeakMoment1 σ θ := by
  rw [weakMoment_def]
  have hg : Integrable (fun x : ℝ ↦ x ^ 1 * (gaussianKernel σ hσ) x) (gaussianReal 0 1) :=
    integrable_pow_mul_schwartz (gaussianReal 0 1) (gaussianKernel σ hσ) 1
  rw [integral_movingAtomMeasure hg]
  simp only [pow_one, gaussianKernel_apply, integral_mul_gaussianKernelFun_gaussianReal_zero,
    mul_zero, add_zero, movingAtomWeakMoment1_eq_mul_gaussianKernelFun]

/-- Distributional form of the moving-atom first weak moment: pairing the regular tempered
distribution `measureToTempered (movingAtomMeasure θ)` with `x φ_σ(x)` gives
`movingAtomWeakMoment1 σ θ`. -/
theorem distWeakMoment_movingAtomMeasure_one {σ : ℝ} (hσ : 0 < σ) (θ : ℝ) :
    distWeakMoment (measureToTempered (movingAtomMeasure θ)) (gaussianKernel σ hσ) 1 =
      movingAtomWeakMoment1 σ θ := by
  rw [distWeakMoment_measureToTempered, weakMoment_movingAtomMeasure_one hσ]

/-- Exact derivative of the moving-atom weak first moment:
`HasDerivAt (movingAtomWeakMoment1 σ) (movingAtomWeakMoment1Deriv σ θ) θ`. -/
theorem hasDerivAt_movingAtomWeakMoment1 {σ : ℝ} (hσ : 0 < σ) (θ : ℝ) :
    HasDerivAt (movingAtomWeakMoment1 σ) (movingAtomWeakMoment1Deriv σ θ) θ := by
  unfold movingAtomWeakMoment1 movingAtomWeakMoment1Deriv
  have h1 : HasDerivAt (fun t : ℝ ↦ 2⁻¹ * t) (2⁻¹ * 1) θ := (hasDerivAt_id θ).const_mul 2⁻¹
  have h2 : HasDerivAt (fun t : ℝ ↦ -t ^ 2 / (2 * σ ^ 2)) (-(2 * θ) / (2 * σ ^ 2)) θ := by
    convert ((hasDerivAt_pow 2 θ).neg).div_const (2 * σ ^ 2) using 1; ring
  convert h1.mul h2.exp using 1
  have hσ2 : σ ^ 2 ≠ 0 := pow_ne_zero 2 hσ.ne'
  field_simp; ring

/-- `deriv (movingAtomWeakMoment1 σ) θ = movingAtomWeakMoment1Deriv σ θ` for `σ > 0`. -/
@[simp, grind =]
theorem deriv_movingAtomWeakMoment1 {σ : ℝ} (hσ : 0 < σ) (θ : ℝ) :
    deriv (movingAtomWeakMoment1 σ) θ = movingAtomWeakMoment1Deriv σ θ :=
  (hasDerivAt_movingAtomWeakMoment1 hσ θ).deriv

/-- For `|θ| < σ`, the derivative `∂_θ {}^{(φ)}m_1(θ; σ)` is strictly positive. -/
theorem movingAtomWeakMoment1Deriv_pos_of_abs_lt {σ θ : ℝ} (hσ : 0 < σ) (hθ : |θ| < σ) :
    0 < movingAtomWeakMoment1Deriv σ θ := by
  rw [movingAtomWeakMoment1Deriv]
  have hsq : θ ^ 2 < σ ^ 2 := by
    rw [← sq_abs θ]; exact sq_lt_sq.mpr (by rwa [abs_abs, abs_of_pos hσ])
  have hsub : 0 < 1 - θ ^ 2 / σ ^ 2 := sub_pos.mpr ((div_lt_one (sq_pos_of_pos hσ)).mpr hsq)
  positivity

/-- The derivative `∂_θ {}^{(φ)}m_1(θ; σ)` vanishes if and only if `θ = σ` or `θ = -σ`. -/
theorem movingAtomWeakMoment1Deriv_eq_zero_iff {σ θ : ℝ} (hσ : 0 < σ) :
    movingAtomWeakMoment1Deriv σ θ = 0 ↔ θ = σ ∨ θ = -σ := by
  rw [movingAtomWeakMoment1Deriv, mul_eq_zero,
    or_iff_right (mul_ne_zero (by norm_num) (Real.exp_pos _).ne'), sub_eq_zero, eq_comm,
    div_eq_one_iff_eq (pow_ne_zero 2 hσ.ne'), sq_eq_sq_iff_eq_or_eq_neg]

/-- Strict monotonicity of `{}^{(φ)}m_1(·; σ)` on `[-σ, σ]`. -/
theorem strictMonoOn_movingAtomWeakMoment1 {σ : ℝ} (hσ : 0 < σ) :
    StrictMonoOn (movingAtomWeakMoment1 σ) (Set.Icc (-σ) σ) := by
  have hdiff : Differentiable ℝ (movingAtomWeakMoment1 σ) :=
    fun θ ↦ (hasDerivAt_movingAtomWeakMoment1 hσ θ).differentiableAt
  refine strictMonoOn_of_deriv_pos (convex_Icc (-σ) σ) hdiff.continuous.continuousOn fun θ hθ ↦ ?_
  rw [interior_Icc] at hθ; rw [deriv_movingAtomWeakMoment1 hσ]
  exact movingAtomWeakMoment1Deriv_pos_of_abs_lt hσ (abs_lt.mpr hθ)

/-- Strict monotonicity of `{}^{(φ)}m_1(·; σ)` on `(-σ, σ)`. -/
theorem strictMonoOn_movingAtomWeakMoment1_Ioo {σ : ℝ} (hσ : 0 < σ) :
    StrictMonoOn (movingAtomWeakMoment1 σ) (Set.Ioo (-σ) σ) :=
  (strictMonoOn_movingAtomWeakMoment1 hσ).mono Set.Ioo_subset_Icc_self

/-- Level-(iii) finite weak-moment identifiability of the moving-atom location model on `(-σ, σ)`:
the single first weak moment `{}^{(φ)}m_1(θ; σ)` uniquely identifies `θ ∈ (-σ, σ)`. -/
theorem isFiniteWeakMomentIdentifiableOn_movingAtomMeasure {σ : ℝ} (hσ : 0 < σ) :
    IsFiniteWeakMomentIdentifiableOn
      (fun θ (_ : Unit) ↦ weakMoment (movingAtomMeasure θ) (gaussianKernel σ hσ) 1)
      (Set.Ioo (-σ) σ) := by
  intro θ₁ hθ₁ θ₂ hθ₂ heq; have h1 := congr_fun heq ()
  simp only [weakMoment_movingAtomMeasure_one hσ] at h1
  exact (strictMonoOn_movingAtomWeakMoment1_Ioo hσ).injOn hθ₁ hθ₂ h1

/-- Closed-form influence function of the moving-atom weak moment estimator on the identifiable
region `|θ| < σ` (with repaired Hampel sign matching Proposition 4.2):
`IF(x; θ̂, P_θ) = (x φ_σ(x) - {}^{(φ)}m_1(θ; σ)) / ∂_θ {}^{(φ)}m_1(θ; σ)`. -/
theorem weakMomentInfluenceFun_movingAtom_eq {σ θ : ℝ} (hσ : 0 < σ) (hθ : |θ| < σ) (x : ℝ) :
    weakMomentInfluenceFun (gaussianKernel σ hσ) 1 (movingAtomWeakMoment1 σ) θ x =
      (x * gaussianKernelFun σ x - movingAtomWeakMoment1 σ θ) /
        movingAtomWeakMoment1Deriv σ θ := by
  have hd : movingAtomWeakMoment1Deriv σ θ ≠ 0 :=
    (movingAtomWeakMoment1Deriv_pos_of_abs_lt hσ hθ).ne'
  rw [eq_div_iff hd, weakMomentInfluenceFun_apply, deriv_movingAtomWeakMoment1 hσ,
    div_mul_cancel₀ _ hd, pow_one, gaussianKernel_apply]

/-- **Genuine Hampel Gâteaux influence function for the moving-atom weak moment estimator**
(instantiating Proposition 4.2 on the non-dominated family `P_θ` for `|θ| < σ`): any statistical
functional `T` calibrated at `P_θ`, right-continuous along point contamination `F_ε`, and solving
`movingAtomWeakMoment1 σ (T F_ε) = weakMoment F_ε φ_σ 1` for small `ε > 0` has exact Hampel
influence function `weakMomentInfluenceFun (gaussianKernel σ hσ) 1 (movingAtomWeakMoment1 σ) θ x`.
-/
theorem hasHampelInfluenceFun_movingAtom {σ θ : ℝ} (hσ : 0 < σ) (hθ : |θ| < σ)
    {T : Measure ℝ → ℝ} (x : ℝ)
    (hT_P : T (movingAtomMeasure θ) = θ)
    (hT_cont : Tendsto (fun ε : ℝ ↦
      T (contaminatedMeasure (movingAtomMeasure θ) (ENNReal.ofReal ε) x)) (𝓝[>] 0) (𝓝 θ))
    (hT_eq : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      movingAtomWeakMoment1 σ
          (T (contaminatedMeasure (movingAtomMeasure θ) (ENNReal.ofReal ε) x)) =
        weakMoment (contaminatedMeasure (movingAtomMeasure θ) (ENNReal.ofReal ε) x)
          (gaussianKernel σ hσ) 1) :
    HasHampelInfluenceFun T (movingAtomMeasure θ) x
      (weakMomentInfluenceFun (gaussianKernel σ hσ) 1 (movingAtomWeakMoment1 σ) θ x) := by
  refine hasHampelInfluenceFun_weakMomentEstimator (movingAtomMeasure θ)
    (gaussianKernel σ hσ) 1 x hT_P (weakMoment_movingAtomMeasure_one hσ θ).symm ?_ ?_
    hT_cont hT_eq
  · rw [deriv_movingAtomWeakMoment1 hσ]; exact hasDerivAt_movingAtomWeakMoment1 hσ θ
  · rw [deriv_movingAtomWeakMoment1 hσ]
    exact (movingAtomWeakMoment1Deriv_pos_of_abs_lt hσ hθ).ne'

/-- Hampel B-robustness of the moving-atom weak moment influence function on `|θ| < σ`. -/
theorem isBRobust_weakMomentInfluenceFun_movingAtom {σ θ : ℝ} (hσ : 0 < σ) (hθ : |θ| < σ) :
    IsBRobust (weakMomentInfluenceFun (gaussianKernel σ hσ) 1 (movingAtomWeakMoment1 σ) θ) := by
  refine isBRobust_weakMomentInfluenceFun (gaussianKernel σ hσ) 1 (movingAtomWeakMoment1 σ) θ ?_
  rw [deriv_movingAtomWeakMoment1 hσ]
  exact (movingAtomWeakMoment1Deriv_pos_of_abs_lt hσ hθ).ne'

/-- Closed-form gross error sensitivity of the moving-atom weak moment estimator on `|θ| < σ`:
`GES(θ; σ) = (σ / √e + |{}^{(φ)}m_1(θ; σ)|) / |∂_θ {}^{(φ)}m_1(θ; σ)|`. -/
theorem grossErrorSensitivity_movingAtom_eq {σ θ : ℝ} (hσ : 0 < σ) (hθ : |θ| < σ) :
    grossErrorSensitivity
      (weakMomentInfluenceFun (gaussianKernel σ hσ) 1 (movingAtomWeakMoment1 σ) θ) =
      (σ / √(Real.exp 1) + |movingAtomWeakMoment1 σ θ|) /
        |movingAtomWeakMoment1Deriv σ θ| := by
  have hd : deriv (movingAtomWeakMoment1 σ) θ ≠ 0 := by
    rw [deriv_movingAtomWeakMoment1 hσ]
    exact (movingAtomWeakMoment1Deriv_pos_of_abs_lt hσ hθ).ne'
  rw [grossErrorSensitivity_gaussianKernel_one_eq hσ (movingAtomWeakMoment1 σ) θ hd,
    deriv_movingAtomWeakMoment1 hσ]

/-- Exact Gaussian second-moment integral under `φ_σ^2`:
for `σ > 0`, `∫ x^2 φ_σ(x)^2 dN(0, 1)(x) = σ^3 / (2 + σ^2)^(3/2)`. -/
theorem integral_sq_mul_sq_gaussianKernelFun_gaussianReal {σ : ℝ} (hσ : 0 < σ) :
    ∫ x, x ^ 2 * (gaussianKernelFun σ x) ^ 2 ∂gaussianReal 0 1 =
      σ ^ 3 / (2 + σ ^ 2) ^ ((3 : ℝ) / 2) := by
  let v : ℝ≥0 := ⟨σ ^ 2 / (2 + σ ^ 2), by positivity⟩
  have hv : v ≠ 0 := by
    intro h0; have h_coe : (v : ℝ) = 0 := congr_arg NNReal.toReal h0
    exact (by positivity : 0 < σ ^ 2 / (2 + σ ^ 2)).ne' h_coe
  have h_var : ∫ x : ℝ, x ^ 2 ∂gaussianReal 0 v = σ ^ 2 / (2 + σ ^ 2) := by
    have h1 := variance_fun_id_gaussianReal (μ := 0) (v := v)
    rw [variance_eq_integral measurable_id'.aemeasurable, integral_id_gaussianReal] at h1
    have h2 : ∫ x : ℝ, x ^ 2 ∂gaussianReal 0 v = (v : ℝ) := by simpa only [sub_zero] using h1
    exact h2
  rw [integral_gaussianReal_eq_integral_smul hv] at h_var
  rw [integral_gaussianReal_eq_integral_smul one_ne_zero]
  have h_density_eq (x : ℝ) :
      gaussianPDFReal 0 1 x • (x ^ 2 * (gaussianKernelFun σ x) ^ 2) =
        (σ / √(2 + σ ^ 2)) * (gaussianPDFReal 0 v x • x ^ 2) := by
    simp only [smul_eq_mul, gaussianPDFReal, sub_zero, NNReal.coe_one, mul_one,
      gaussianKernelFun_def, v]
    have h_sqrt : (√(2 * Real.pi))⁻¹ =
        (σ / √(2 + σ ^ 2)) * (√(2 * Real.pi * (σ ^ 2 / (2 + σ ^ 2))))⁻¹ := by
      have h_mul_sqrt : √(2 * Real.pi * (σ ^ 2 / (2 + σ ^ 2))) =
          √(2 * Real.pi) * (σ / √(2 + σ ^ 2)) := by
        rw [Real.sqrt_mul (by positivity), Real.sqrt_div (sq_nonneg σ), Real.sqrt_sq hσ.le]
      rw [h_mul_sqrt]
      have h_ne : σ / √(2 + σ ^ 2) ≠ 0 := by positivity
      have h_pi : √(2 * Real.pi) ≠ 0 := by positivity
      field_simp
    have h_exp : Real.exp (-x ^ 2 / 2) * Real.exp (-x ^ 2 / (2 * σ ^ 2)) ^ 2 =
        Real.exp (-x ^ 2 / (2 * (σ ^ 2 / (2 + σ ^ 2)))) := by
      rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1
      have hσ2 : σ ^ 2 ≠ 0 := pow_ne_zero 2 hσ.ne'
      have h2σ : 2 + σ ^ 2 ≠ 0 := by positivity
      push_cast; field_simp; ring
    calc (√(2 * Real.pi))⁻¹ * Real.exp (-x ^ 2 / 2) *
            (x ^ 2 * Real.exp (-x ^ 2 / (2 * σ ^ 2)) ^ 2)
        = (√(2 * Real.pi))⁻¹ *
            (Real.exp (-x ^ 2 / 2) * Real.exp (-x ^ 2 / (2 * σ ^ 2)) ^ 2) * x ^ 2 := by ring
      _ = (σ / √(2 + σ ^ 2)) * (√(2 * Real.pi * (σ ^ 2 / (2 + σ ^ 2))))⁻¹ *
            Real.exp (-x ^ 2 / (2 * (σ ^ 2 / (2 + σ ^ 2)))) * x ^ 2 := by rw [h_sqrt, h_exp]
      _ = (σ / √(2 + σ ^ 2)) *
            ((√(2 * Real.pi * (σ ^ 2 / (2 + σ ^ 2))))⁻¹ *
              Real.exp (-x ^ 2 / (2 * (σ ^ 2 / (2 + σ ^ 2)))) * x ^ 2) := by ring
  simp_rw [h_density_eq]; rw [integral_const_mul, h_var]
  have h_rpow : √(2 + σ ^ 2) * (2 + σ ^ 2) = (2 + σ ^ 2) ^ ((3 : ℝ) / 2) := by
    rw [Real.sqrt_eq_rpow, show ((3 : ℝ) / 2) = (1 / 2 : ℝ) + 1 by ring,
      Real.rpow_add (by positivity), Real.rpow_one]
  calc (σ / √(2 + σ ^ 2)) * (σ ^ 2 / (2 + σ ^ 2))
      = (σ * σ ^ 2) / (√(2 + σ ^ 2) * (2 + σ ^ 2)) := div_mul_div_comm _ _ _ _
    _ = σ ^ 3 / (2 + σ ^ 2) ^ ((3 : ℝ) / 2) := by rw [h_rpow]; ring_nf

/-- The closed-form second weak moment under `φ_σ^2`:
`𝔼_{T_θ, φ_σ^2}[x^2] = (1/2) θ^2 exp(-θ^2 / σ^2) + (1/2) σ^3 / (2 + σ^2)^(3/2)`. -/
def movingAtomWeakSecondMomentSq (σ θ : ℝ) : ℝ :=
  2⁻¹ * θ ^ 2 * Real.exp (-θ ^ 2 / σ ^ 2) + 2⁻¹ * (σ ^ 3 / (2 + σ ^ 2) ^ ((3 : ℝ) / 2))

theorem movingAtomWeakSecondMomentSq_def (σ θ : ℝ) :
    movingAtomWeakSecondMomentSq σ θ =
      2⁻¹ * θ ^ 2 * Real.exp (-θ ^ 2 / σ ^ 2) +
        2⁻¹ * (σ ^ 3 / (2 + σ ^ 2) ^ ((3 : ℝ) / 2)) := by rfl

/-- Closed-form evaluation of `𝔼_{T_θ, φ_σ^2}[x^2]` for the moving-atom model. -/
theorem weakMoment_movingAtomMeasure_schwartzSq_two {σ : ℝ} (hσ : 0 < σ) (θ : ℝ) :
    weakMoment (movingAtomMeasure θ) (schwartzSq (gaussianKernel σ hσ)) 2 =
      movingAtomWeakSecondMomentSq σ θ := by
  rw [weakMoment_def]
  have hg : Integrable (fun x : ℝ ↦ x ^ 2 * (schwartzSq (gaussianKernel σ hσ)) x)
      (gaussianReal 0 1) :=
    integrable_pow_mul_schwartz (gaussianReal 0 1) (schwartzSq (gaussianKernel σ hσ)) 2
  rw [integral_movingAtomMeasure hg]
  simp only [schwartzSq_apply, gaussianKernel_apply,
    integral_sq_mul_sq_gaussianKernelFun_gaussianReal hσ, movingAtomWeakSecondMomentSq]
  congr 1; rw [gaussianKernelFun_def, ← Real.exp_nat_mul, ← mul_assoc]; congr 2; push_cast; ring

/-- The closed-form asymptotic variance
`V(θ; σ) = (𝔼_{T_θ, φ^2}[x^2] - {}^{(φ)}m_1(θ; σ)^2) / (∂_θ {}^{(φ)}m_1(θ; σ))^2`
of the moving-atom weak moment estimator. -/
def movingAtomAsympVar (σ θ : ℝ) : ℝ :=
  (movingAtomWeakSecondMomentSq σ θ - (movingAtomWeakMoment1 σ θ) ^ 2) /
    (movingAtomWeakMoment1Deriv σ θ) ^ 2

theorem movingAtomAsympVar_def (σ θ : ℝ) :
    movingAtomAsympVar σ θ =
      (movingAtomWeakSecondMomentSq σ θ - (movingAtomWeakMoment1 σ θ) ^ 2) /
        (movingAtomWeakMoment1Deriv σ θ) ^ 2 := by rfl

@[simp, grind =]
theorem movingAtomAsympVar_neg (σ θ : ℝ) :
    movingAtomAsympVar σ (-θ) = movingAtomAsympVar σ θ := by
  simp [movingAtomAsympVar, movingAtomWeakSecondMomentSq, movingAtomWeakMoment1_neg,
    movingAtomWeakMoment1Deriv_neg]

private lemma movingAtomWeakVar_num_eq (σ θ : ℝ) :
    movingAtomWeakSecondMomentSq σ θ - (movingAtomWeakMoment1 σ θ) ^ 2 =
      4⁻¹ * θ ^ 2 * Real.exp (-θ ^ 2 / σ ^ 2) +
        2⁻¹ * (σ ^ 3 / (2 + σ ^ 2) ^ ((3 : ℝ) / 2)) := by
  rw [movingAtomWeakSecondMomentSq_def, movingAtomWeakMoment1_def]
  have hexp : Real.exp (-θ ^ 2 / (2 * σ ^ 2)) ^ 2 = Real.exp (-θ ^ 2 / σ ^ 2) := by
    rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  calc 2⁻¹ * θ ^ 2 * Real.exp (-θ ^ 2 / σ ^ 2) +
          2⁻¹ * (σ ^ 3 / (2 + σ ^ 2) ^ ((3 : ℝ) / 2)) -
          (2⁻¹ * θ * Real.exp (-θ ^ 2 / (2 * σ ^ 2))) ^ 2
      = 2⁻¹ * θ ^ 2 * Real.exp (-θ ^ 2 / σ ^ 2) +
          2⁻¹ * (σ ^ 3 / (2 + σ ^ 2) ^ ((3 : ℝ) / 2)) -
          4⁻¹ * θ ^ 2 * Real.exp (-θ ^ 2 / (2 * σ ^ 2)) ^ 2 := by ring
    _ = 4⁻¹ * θ ^ 2 * Real.exp (-θ ^ 2 / σ ^ 2) +
          2⁻¹ * (σ ^ 3 / (2 + σ ^ 2) ^ ((3 : ℝ) / 2)) := by rw [hexp]; ring

/-- Exact identity between the expected squared influence function and the closed-form asymptotic
variance `V(θ; σ)` in the moving-atom location model on `|θ| < σ`:
`∫ IF(x; θ̂, P_θ)^2 dP_θ(x) = movingAtomAsympVar σ θ`. -/
theorem integral_sq_weakMomentInfluenceFun_movingAtom {σ θ : ℝ} (hσ : 0 < σ) (hθ : |θ| < σ) :
    ∫ x, (weakMomentInfluenceFun (gaussianKernel σ hσ) 1 (movingAtomWeakMoment1 σ) θ x) ^ 2
        ∂movingAtomMeasure θ =
      movingAtomAsympVar σ θ := by
  have hd : deriv (movingAtomWeakMoment1 σ) θ ≠ 0 := by
    rw [deriv_movingAtomWeakMoment1 hσ]
    exact (movingAtomWeakMoment1Deriv_pos_of_abs_lt hσ hθ).ne'
  rw [integral_sq_weakMomentInfluenceFun_eq (movingAtomMeasure θ) (gaussianKernel σ hσ) 1
      (movingAtomWeakMoment1 σ) θ (weakMoment_movingAtomMeasure_one hσ θ).symm hd]
  have h21 : 2 * 1 = 2 := by norm_num
  rw [h21, weakMoment_movingAtomMeasure_schwartzSq_two hσ θ,
    weakMoment_movingAtomMeasure_one hσ θ, deriv_movingAtomWeakMoment1 hσ,
    movingAtomAsympVar_def]

/-- Strict positivity of the moving-atom asymptotic variance `V(θ; σ) > 0` throughout the
identifiable region `|θ| < σ`. -/
theorem movingAtomAsympVar_pos {σ θ : ℝ} (hσ : 0 < σ) (hθ : |θ| < σ) :
    0 < movingAtomAsympVar σ θ := by
  rw [movingAtomAsympVar_def, movingAtomWeakVar_num_eq]
  have hnum : 0 < 4⁻¹ * θ ^ 2 * Real.exp (-θ ^ 2 / σ ^ 2) +
      2⁻¹ * (σ ^ 3 / (2 + σ ^ 2) ^ ((3 : ℝ) / 2)) := by
    have h1 : 0 ≤ 4⁻¹ * θ ^ 2 * Real.exp (-θ ^ 2 / σ ^ 2) := by positivity
    have h2 : 0 < 2⁻¹ * (σ ^ 3 / (2 + σ ^ 2) ^ ((3 : ℝ) / 2)) := by
      have hr : 0 < (2 + σ ^ 2) ^ ((3 : ℝ) / 2) := Real.rpow_pos_of_pos (by positivity) _
      positivity
    linarith
  exact div_pos hnum (sq_pos_of_pos (movingAtomWeakMoment1Deriv_pos_of_abs_lt hσ hθ))

/-- Non-negativity of the moving-atom asymptotic variance on `|θ| < σ`. -/
theorem movingAtomAsympVar_nonneg {σ θ : ℝ} (hσ : 0 < σ) (hθ : |θ| < σ) :
    0 ≤ movingAtomAsympVar σ θ := (movingAtomAsympVar_pos hσ hθ).le

private lemma tendsto_movingAtomWeakMoment1Deriv_nhdsLT {σ : ℝ} (hσ : 0 < σ) :
    Tendsto (movingAtomWeakMoment1Deriv σ) (𝓝[<] σ) (𝓝[>] 0) := by
  have hcont : Continuous (movingAtomWeakMoment1Deriv σ) := by
    unfold movingAtomWeakMoment1Deriv; fun_prop
  have h0 : movingAtomWeakMoment1Deriv σ σ = 0 :=
    (movingAtomWeakMoment1Deriv_eq_zero_iff hσ).mpr (Or.inl rfl)
  rw [tendsto_nhdsWithin_iff]
  refine ⟨(hcont.tendsto σ).mono_left nhdsWithin_le_nhds |>.trans (by rw [h0]), ?_⟩
  filter_upwards [Ioo_mem_nhdsLT (by linarith : -σ < σ)] with θ hθ
  exact movingAtomWeakMoment1Deriv_pos_of_abs_lt hσ (abs_lt.mpr hθ)

private lemma tendsto_neg_nhdsGT_neg {σ : ℝ} :
    Tendsto (fun θ : ℝ ↦ -θ) (𝓝[>] (-σ)) (𝓝[<] σ) := by
  rw [tendsto_nhdsWithin_iff]
  refine ⟨?_, ?_⟩
  · simpa only [neg_neg] using (continuous_neg.tendsto (-σ)).mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with θ (hθ : -σ < θ)
    change -θ < σ; linarith

/-- **Boundary divergence of gross error sensitivity as `θ ↑ σ`**: as `θ → σ⁻`,
`GES(θ; σ) → +∞` because `∂_θ {}^{(φ)}m_1(θ; σ) → 0⁺` while the numerator stays strictly
positive. -/
theorem tendsto_grossErrorSensitivity_movingAtom_nhdsLT {σ : ℝ} (hσ : 0 < σ) :
    Tendsto
      (fun θ ↦ grossErrorSensitivity
        (weakMomentInfluenceFun (gaussianKernel σ hσ) 1 (movingAtomWeakMoment1 σ) θ))
      (𝓝[<] σ) atTop := by
  have hev : (fun θ ↦ grossErrorSensitivity
      (weakMomentInfluenceFun (gaussianKernel σ hσ) 1 (movingAtomWeakMoment1 σ) θ)) =ᶠ[𝓝[<] σ]
      fun θ ↦ (σ / √(Real.exp 1) + |movingAtomWeakMoment1 σ θ|) *
        (movingAtomWeakMoment1Deriv σ θ)⁻¹ := by
    filter_upwards [Ioo_mem_nhdsLT (by linarith : -σ < σ)] with θ hθ
    have hθ' : |θ| < σ := abs_lt.mpr hθ
    rw [grossErrorSensitivity_movingAtom_eq hσ hθ',
      abs_of_pos (movingAtomWeakMoment1Deriv_pos_of_abs_lt hσ hθ'), div_eq_mul_inv]
  have hcont_m1 : Continuous (movingAtomWeakMoment1 σ) := by
    unfold movingAtomWeakMoment1; fun_prop
  have hnum_lim : Tendsto (fun θ ↦ σ / √(Real.exp 1) + |movingAtomWeakMoment1 σ θ|)
      (𝓝[<] σ) (𝓝 (σ / √(Real.exp 1) + |movingAtomWeakMoment1 σ σ|)) :=
    (tendsto_const_nhds.add (hcont_m1.abs.tendsto σ)).mono_left nhdsWithin_le_nhds
  have hnum_pos : 0 < σ / √(Real.exp 1) + |movingAtomWeakMoment1 σ σ| :=
    add_pos_of_pos_of_nonneg (by positivity) (abs_nonneg _)
  exact (hnum_lim.pos_mul_atTop hnum_pos
    (tendsto_inv_nhdsGT_zero.comp (tendsto_movingAtomWeakMoment1Deriv_nhdsLT hσ))).congr' hev.symm

/-- **Symmetric boundary divergence of gross error sensitivity as `θ ↓ -σ`**: as `θ → (-σ)⁺`,
`GES(θ; σ) → +∞`. -/
theorem tendsto_grossErrorSensitivity_movingAtom_nhdsGT {σ : ℝ} (hσ : 0 < σ) :
    Tendsto
      (fun θ ↦ grossErrorSensitivity
        (weakMomentInfluenceFun (gaussianKernel σ hσ) 1 (movingAtomWeakMoment1 σ) θ))
      (𝓝[>] (-σ)) atTop := by
  have hev : (fun θ ↦ grossErrorSensitivity
      (weakMomentInfluenceFun (gaussianKernel σ hσ) 1 (movingAtomWeakMoment1 σ) θ)) =ᶠ[𝓝[>] (-σ)]
      fun θ ↦ grossErrorSensitivity
        (weakMomentInfluenceFun (gaussianKernel σ hσ) 1 (movingAtomWeakMoment1 σ) (-θ)) := by
    filter_upwards [Ioo_mem_nhdsGT (by linarith : -σ < σ)] with θ hθ
    have hθ' : |θ| < σ := abs_lt.mpr hθ
    have hnegθ' : |-θ| < σ := by rwa [abs_neg]
    rw [grossErrorSensitivity_movingAtom_eq hσ hθ',
      grossErrorSensitivity_movingAtom_eq hσ hnegθ',
      movingAtomWeakMoment1_neg, abs_neg, movingAtomWeakMoment1Deriv_neg]
  exact ((tendsto_grossErrorSensitivity_movingAtom_nhdsLT hσ).comp tendsto_neg_nhdsGT_neg).congr'
    hev.symm

/-- **Boundary divergence of asymptotic variance as `θ ↑ σ`**: as `θ → σ⁻`,
`movingAtomAsympVar σ θ → +∞` because the numerator converges to the strictly positive constant
`(1/4) σ^2 e^{-1} + (1/2) σ^3 / (2 + σ^2)^(3/2)` while the denominator `(∂_θ m_1)^2 → 0⁺`. -/
theorem tendsto_movingAtomAsympVar_nhdsLT {σ : ℝ} (hσ : 0 < σ) :
    Tendsto (fun θ ↦ movingAtomAsympVar σ θ) (𝓝[<] σ) atTop := by
  let num : ℝ → ℝ := fun θ ↦
    4⁻¹ * θ ^ 2 * Real.exp (-θ ^ 2 / σ ^ 2) + 2⁻¹ * (σ ^ 3 / (2 + σ ^ 2) ^ ((3 : ℝ) / 2))
  have h_eq : (fun θ ↦ movingAtomAsympVar σ θ) =
      fun θ ↦ num θ * ((movingAtomWeakMoment1Deriv σ θ) ^ 2)⁻¹ := by
    ext θ; rw [movingAtomAsympVar_def, movingAtomWeakVar_num_eq, div_eq_mul_inv]
  rw [h_eq]
  have hcont_num : Continuous num := by dsimp only [num]; fun_prop
  have hnum_pos : 0 < num σ := by
    have h1 : 0 ≤ 4⁻¹ * σ ^ 2 * Real.exp (-σ ^ 2 / σ ^ 2) := by positivity
    have hr : 0 < (2 + σ ^ 2) ^ ((3 : ℝ) / 2) := Real.rpow_pos_of_pos (by positivity) _
    have h2 : 0 < 2⁻¹ * (σ ^ 3 / (2 + σ ^ 2) ^ ((3 : ℝ) / 2)) := by positivity
    dsimp only [num]; linarith
  have hd_lim := tendsto_movingAtomWeakMoment1Deriv_nhdsLT hσ
  have hsq_pos : Tendsto (fun θ ↦ (movingAtomWeakMoment1Deriv σ θ) ^ 2) (𝓝[<] σ) (𝓝[>] 0) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨by simpa only [zero_pow (by norm_num : 2 ≠ 0)] using
        (hd_lim.mono_right nhdsWithin_le_nhds).pow 2, ?_⟩
    filter_upwards [hd_lim.eventually self_mem_nhdsWithin] with θ hθ
    exact sq_pos_of_pos hθ
  exact ((hcont_num.tendsto σ).mono_left nhdsWithin_le_nhds).pos_mul_atTop hnum_pos
    (tendsto_inv_nhdsGT_zero.comp hsq_pos)

/-- **Symmetric boundary divergence of asymptotic variance as `θ ↓ -σ`**: as `θ → (-σ)⁺`,
`movingAtomAsympVar σ θ → +∞`. -/
theorem tendsto_movingAtomAsympVar_nhdsGT {σ : ℝ} (hσ : 0 < σ) :
    Tendsto (fun θ ↦ movingAtomAsympVar σ θ) (𝓝[>] (-σ)) atTop := by
  simpa only [Function.comp_def, movingAtomAsympVar_neg] using
    (tendsto_movingAtomAsympVar_nhdsLT hσ).comp tendsto_neg_nhdsGT_neg

/-! ### 4. Classical Method of Moments vs. Weak Moment Estimator under Contamination (§6.5) -/

/-- Under the clean moving-atom model `P_θ = (1/2) δ_θ + (1/2) N(0, 1)`, the classical mean is
`𝔼_{P_θ}[X] = θ / 2`. -/
@[simp, grind =]
theorem integral_id_movingAtomMeasure (θ : ℝ) : ∫ x, x ∂movingAtomMeasure θ = θ / 2 := by
  have hg : Integrable (fun x : ℝ ↦ x) (gaussianReal 0 1) :=
    (memLp_id_gaussianReal 1).integrable le_rfl
  rw [integral_movingAtomMeasure hg, integral_id_gaussianReal]; ring

/-- The classical method-of-moments estimator `θ̂_MoM = 2 X̄` is unbiased under the clean
moving-atom model `P_θ`: `2 𝔼_{P_θ}[X] = θ`. -/
theorem two_mul_integral_id_movingAtomMeasure (θ : ℝ) :
    2 * ∫ x, x ∂movingAtomMeasure θ = θ := by rw [integral_id_movingAtomMeasure]; ring

/-- The population mean of an observation drawn from the contaminated moving-atom law
`(1 - ε) P_θ + ε N(θ + δ, 1)`. -/
def movingAtomMomContaminatedMean (ε θ δ : ℝ) : ℝ :=
  (1 - ε) * (∫ x, x ∂movingAtomMeasure θ) + ε * (∫ x, x ∂gaussianReal (θ + δ) 1)

theorem movingAtomMomContaminatedMean_def (ε θ δ : ℝ) :
    movingAtomMomContaminatedMean ε θ δ =
      (1 - ε) * (∫ x, x ∂movingAtomMeasure θ) + ε * (∫ x, x ∂gaussianReal (θ + δ) 1) := by rfl

/-- The asymptotic bias `2 𝔼_{P_{θ,ε,δ}}[X] - θ` of the classical method-of-moments estimator
`θ̂_MoM = 2 X̄` under `(1 - ε) P_θ + ε N(θ + δ, 1)`. -/
def movingAtomMomContaminatedBias (ε θ δ : ℝ) : ℝ := 2 * movingAtomMomContaminatedMean ε θ δ - θ

theorem movingAtomMomContaminatedBias_def (ε θ δ : ℝ) :
    movingAtomMomContaminatedBias ε θ δ = 2 * movingAtomMomContaminatedMean ε θ δ - θ := by rfl

/-- Exact formula for the contamination bias of the classical MoM estimator `2 X̄`:
under `(1 - ε) P_θ + ε N(θ + δ, 1)`, the asymptotic bias equals `ε (θ + 2δ)`. -/
@[simp, grind =]
theorem movingAtomMomContaminatedBias_eq (ε θ δ : ℝ) :
    movingAtomMomContaminatedBias ε θ δ = ε * (θ + 2 * δ) := by
  rw [movingAtomMomContaminatedBias_def, movingAtomMomContaminatedMean_def,
    integral_id_movingAtomMeasure, integral_id_gaussianReal]; ring

/-- For the Section 6.5 simulation parameters `ε = 1/10` (`10%` contamination), `θ = 1`, and
`δ = 5`, the exact asymptotic bias of `2 X̄` is `11/10 = 1.10`. -/
theorem movingAtomMomContaminatedBias_table6 :
    movingAtomMomContaminatedBias (1 / 10) 1 5 = 11 / 10 := by
  rw [movingAtomMomContaminatedBias_eq]; norm_num

/-- For any positive contamination fraction `ε > 0`, the classical method-of-moments bias diverges
to `+∞` as the contamination shift `δ → +∞`. -/
theorem tendsto_movingAtomMomContaminatedBias_atTop {ε : ℝ} (hε : 0 < ε) (θ : ℝ) :
    Tendsto (fun δ : ℝ ↦ movingAtomMomContaminatedBias ε θ δ) atTop atTop := by
  simp_rw [movingAtomMomContaminatedBias_eq]
  exact Tendsto.const_mul_atTop hε
    (tendsto_atTop_add_const_left atTop θ (Tendsto.const_mul_atTop zero_lt_two tendsto_id))

/-- The population first weak moment under the contaminated moving-atom law
`(1 - ε) P_θ + ε N(θ + δ, 1)`. -/
def movingAtomWeakMoment1Contaminated (σ : ℝ) (hσ : 0 < σ) (ε θ δ : ℝ) : ℝ :=
  (1 - ε) * weakMoment (movingAtomMeasure θ) (gaussianKernel σ hσ) 1 +
    ε * weakMoment (gaussianReal (θ + δ) 1) (gaussianKernel σ hσ) 1

theorem movingAtomWeakMoment1Contaminated_def (σ : ℝ) (hσ : 0 < σ) (ε θ δ : ℝ) :
    movingAtomWeakMoment1Contaminated σ hσ ε θ δ =
      (1 - ε) * weakMoment (movingAtomMeasure θ) (gaussianKernel σ hσ) 1 +
        ε * weakMoment (gaussianReal (θ + δ) 1) (gaussianKernel σ hσ) 1 := by rfl

/-- For any probability measure `P` on `ℝ` and bandwidth `σ > 0`, the first weak moment
`|{}^{(φ_σ)}m_1(P)|` is bounded by `σ / √e`. -/
theorem abs_weakMoment_gaussianKernel_one_le (P : Measure ℝ) [IsProbabilityMeasure P]
    {σ : ℝ} (hσ : 0 < σ) :
    |weakMoment P (gaussianKernel σ hσ) 1| ≤ σ / √(Real.exp 1) := by
  rw [weakMoment_def, ← Real.norm_eq_abs]
  calc ‖∫ x : ℝ, x ^ 1 * (gaussianKernel σ hσ) x ∂P‖
      ≤ ∫ x : ℝ, ‖x ^ 1 * (gaussianKernel σ hσ) x‖ ∂P := norm_integral_le_integral_norm _
    _ ≤ ∫ _x : ℝ, (σ / √(Real.exp 1)) ∂P := by
        refine integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ norm_nonneg _)
          (integrable_const _) (Eventually.of_forall fun x ↦ ?_)
        dsimp only; rw [Real.norm_eq_abs, pow_one, gaussianKernel_apply]
        exact abs_mul_gaussianKernelFun_le hσ x
    _ = σ / √(Real.exp 1) := by simp

/-- Uniform boundedness of the contaminated weak first moment: for every `ε ∈ [0, 1]` and every
contamination shift `δ ∈ ℝ`, the contaminated weak first moment remains bounded by `σ / √e`. -/
theorem abs_movingAtomWeakMoment1Contaminated_le {σ : ℝ} (hσ : 0 < σ) {ε : ℝ}
    (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (θ δ : ℝ) :
    |movingAtomWeakMoment1Contaminated σ hσ ε θ δ| ≤ σ / √(Real.exp 1) := by
  rw [movingAtomWeakMoment1Contaminated_def]
  let m₁ := weakMoment (movingAtomMeasure θ) (gaussianKernel σ hσ) 1
  let m₂ := weakMoment (gaussianReal (θ + δ) 1) (gaussianKernel σ hσ) 1
  have hm₁ : |m₁| ≤ σ / √(Real.exp 1) := abs_weakMoment_gaussianKernel_one_le _ hσ
  have hm₂ : |m₂| ≤ σ / √(Real.exp 1) := abs_weakMoment_gaussianKernel_one_le _ hσ
  calc |(1 - ε) * m₁ + ε * m₂|
      ≤ |(1 - ε) * m₁| + |ε * m₂| := abs_add_le _ _
    _ = (1 - ε) * |m₁| + ε * |m₂| := by
        rw [abs_mul, abs_mul, abs_of_nonneg (sub_nonneg.mpr hε1), abs_of_nonneg hε0]
    _ ≤ (1 - ε) * (σ / √(Real.exp 1)) + ε * (σ / √(Real.exp 1)) := by gcongr
    _ = σ / √(Real.exp 1) := by ring

/-- The contamination shift of the moving-atom weak first moment is uniformly bounded by
`2 ε (σ / √e)` for all `δ : ℝ`. -/
theorem abs_movingAtomWeakMoment1Contaminated_sub_le {σ : ℝ} (hσ : 0 < σ) {ε : ℝ}
    (hε0 : 0 ≤ ε) (θ δ : ℝ) :
    |movingAtomWeakMoment1Contaminated σ hσ ε θ δ - movingAtomWeakMoment1 σ θ| ≤
      2 * ε * (σ / √(Real.exp 1)) := by
  rw [movingAtomWeakMoment1Contaminated_def, ← weakMoment_movingAtomMeasure_one hσ]
  let m₁ := weakMoment (movingAtomMeasure θ) (gaussianKernel σ hσ) 1
  let m₂ := weakMoment (gaussianReal (θ + δ) 1) (gaussianKernel σ hσ) 1
  have hm₁ : |m₁| ≤ σ / √(Real.exp 1) := abs_weakMoment_gaussianKernel_one_le _ hσ
  have hm₂ : |m₂| ≤ σ / √(Real.exp 1) := abs_weakMoment_gaussianKernel_one_le _ hσ
  have h_alg : (1 - ε) * m₁ + ε * m₂ - m₁ = ε * (m₂ - m₁) := by ring
  calc |(1 - ε) * m₁ + ε * m₂ - m₁|
      = ε * |m₂ - m₁| := by rw [h_alg, abs_mul, abs_of_nonneg hε0]
    _ ≤ ε * (|m₂| + |m₁|) := mul_le_mul_of_nonneg_left (abs_sub _ _) hε0
    _ ≤ ε * (σ / √(Real.exp 1) + σ / √(Real.exp 1)) := by gcongr
    _ = 2 * ε * (σ / √(Real.exp 1)) := by ring

/-! ### 5. Non-Vacuity Witness -/

/-- Concrete non-vacuity witness at the paper's benchmark parameters `σ = 3`, `θ = 1`, `d = 2`,
and `s = 1`, jointly certifying non-domination of `movingAtomMeasure`, positivity of
`movingAtomWeakMoment1Deriv 3 1` and `movingAtomAsympVar 3 1`, exact bivariate `t_3` marginal
variance `3`, and Errata 5 and 6 counterexamples. -/
theorem nonvacuity_multivariateAndAtomExamples :
    let x₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
    (¬ ∃ ν : Measure ℝ, SigmaFinite ν ∧ ∀ θ : ℝ, movingAtomMeasure θ ≪ ν) ∧
      0 < movingAtomWeakMoment1Deriv 3 1 ∧
      0 < movingAtomAsympVar 3 1 ∧
      Var[fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0; bivariateT3Measure 0 1] = 3 ∧
      mvCauchyLogLikScore (0 : EuclideanSpace ℝ (Fin 2)) x₀ ≠
        (2 / (1 + ‖x₀ - 0‖ ^ 2)) • (x₀ - 0) ∧
      IsBRobust (bivariateT3ScaleLogLikScore 0 1) ∧
      Tendsto (bivariateT3ScaleLogLikScore 0 1) (cocompact (EuclideanSpace ℝ (Fin 2))) (𝓝 3) ∧
      movingAtomMomContaminatedBias (1 / 10) 1 5 = 11 / 10 := by
  intro x₀
  have hσ3 : (0 : ℝ) < 3 := by norm_num
  have hθ1 : |(1 : ℝ)| < 3 := by norm_num
  refine ⟨not_exists_sigmaFinite_dominating_movingAtomMeasure,
    movingAtomWeakMoment1Deriv_pos_of_abs_lt hσ3 hθ1,
    movingAtomAsympVar_pos hσ3 hθ1,
    by simpa using variance_coord_bivariateT3Measure 0 zero_lt_one 0,
    erratum_bivariateCauchy_score_coeff_counterexample.2.2.2.1,
    isBRobust_bivariateT3ScaleLogLikScore 0 zero_lt_one,
    by simpa using tendsto_bivariateT3ScaleLogLikScore_cocompact 0 zero_lt_one,
    movingAtomMomContaminatedBias_table6⟩

end Papers.arxiv_2604_23619
