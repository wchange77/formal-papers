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

public import Mathlib.Probability.Distributions.Cauchy
public import TauCeti.Probability.Distributions.Cauchy.Basic
public import TauCeti.Probability.Distributions.StudentT.Basic
public import TauCeti.Probability.Distributions.StudentT.Moments
public import TauCeti.Probability.Distributions.Affine
public import Papers.arxiv_2604_23619.WeakModel
public import Papers.arxiv_2604_23619.Robustness

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Distributions.Gaussian.Real

/-!
# Univariate Worked Examples: Cauchy Location and Student $t_3$ Location–Scale Models

This module formalizes the univariate worked examples of Section 5.1,
Section 5.2, Section 6.1, and Section 6.2 of R. Labouriau, *"Weak Moment Methods for Statistical
Inference:
with an Application to Robust Estimation"* (`arXiv:2604.23619v1`), under standard Lean axioms.

Both parametric families are constructed directly on canonical upstream probability laws:
`ProbabilityTheory.cauchyMeasure μ 1` for the Cauchy location model and affine pushforwards of
`TauCeti.Probability.studentTMeasure 3` for the Student $t_3$ location–scale model.

## Main declarations

* **Cauchy location model (§5.1, §6.1)**:
  * `Papers.arxiv_2604_23619.cauchyPDFReal_one_eq`,
    `Papers.arxiv_2604_23619.not_integrable_id_cauchyLocation`,
    `Papers.arxiv_2604_23619.integrable_pow_mul_gaussianKernel_cauchyMeasure`: bridge to the
    canonical Cauchy density, non-existence of the classical mean, and unconditional existence of
    all weak moments.
  * `Papers.arxiv_2604_23619.cauchyWeakMoment`,
    `Papers.arxiv_2604_23619.cauchyWeakMomentCorrection`,
    `Papers.arxiv_2604_23619.cauchyWeakMoment_eq_densityWeakMoment`,
    `Papers.arxiv_2604_23619.cauchyWeakMoment_zero_pos`,
    `Papers.arxiv_2604_23619.cauchyWeakMoment_one_eq_mul_zero_add_correction`,
    `Papers.arxiv_2604_23619.cauchyWeakMoment_one_zero`: Cauchy weak moments, translation
    decomposition, and symmetry at `μ = 0`.
  * `Papers.arxiv_2604_23619.charFun_cauchyLocation`,
    `Papers.arxiv_2604_23619.cauchyWeakMoment_zero_eq_convolution`,
    `Papers.arxiv_2604_23619.cauchyWeakMoment_zero_eq_fourier_complex`,
    `Papers.arxiv_2604_23619.cauchyWeakMoment_zero_eq_voigt_fourier`: characteristic function,
    Voigt-profile convolution, and Parseval–Fourier representations.
  * `Papers.arxiv_2604_23619.hasDerivAt_cauchyWeakMoment_one`,
    `Papers.arxiv_2604_23619.deriv_cauchyWeakMoment_one_zero_eq`,
    `Papers.arxiv_2604_23619.deriv_cauchyWeakMoment_one_zero_pos`,
    `Papers.arxiv_2604_23619.cauchyNormalizedWeakMoment`,
    `Papers.arxiv_2604_23619.exists_strictMonoOn_cauchyWeakMoment_one`,
    `Papers.arxiv_2604_23619.exists_strictMonoOn_cauchyNormalizedWeakMoment_one`: differentiation
    under the integral sign, exact integration-by-parts slope formula at `μ = 0`, strict
    positivity for every `σ > 0`, and local strict monotonicity of both `m₁` and `m₁ / m₀`.
  * `Papers.arxiv_2604_23619.isBRobust_cauchyLocation_zero`,
    `Papers.arxiv_2604_23619.grossErrorSensitivity_cauchyLocation_zero`,
    `Papers.arxiv_2604_23619.cauchyWeakAsympVar`,
    `Papers.arxiv_2604_23619.integral_sq_weakMomentInfluenceFun_cauchyLocation_zero`,
    `Papers.arxiv_2604_23619.cauchyWeakAsympVar_zero_pos`: guarded gross error sensitivity and
    strictly positive asymptotic variance at `μ = 0`.
  * `Papers.arxiv_2604_23619.cauchyContaminatedMeasure`,
    `Papers.arxiv_2604_23619.isProbabilityMeasure_cauchyContaminatedMeasure`,
    `Papers.arxiv_2604_23619.abs_weakMoment_cauchyContaminatedMeasure_one_le`: asymmetric Cauchy
    contamination model (§6.1) with uniform weak-moment bound independent of the contamination
    shift `δ`.
* **Student $t_3$ location–scale model (§5.2, §6.2)**:
  * `Papers.arxiv_2604_23619.studentT3LocationScaleMeasure`,
    `Papers.arxiv_2604_23619.isProbabilityMeasure_studentT3LocationScaleMeasure`,
    `Papers.arxiv_2604_23619.studentT3Density`,
    `Papers.arxiv_2604_23619.studentTPDFReal_three_eq`,
    `Papers.arxiv_2604_23619.studentT3LocationScaleMeasure_eq_withDensity`,
    `Papers.arxiv_2604_23619.integral_studentT3Density`: canonical pushforward law, exact closed
    density formula, and density normalization.
  * `Papers.arxiv_2604_23619.integrable_id_studentT3LocationScaleMeasure`,
    `Papers.arxiv_2604_23619.integral_id_studentT3LocationScaleMeasure`,
    `Papers.arxiv_2604_23619.integrable_sq_studentT3LocationScaleMeasure`,
    `Papers.arxiv_2604_23619.variance_id_studentT3LocationScaleMeasure`,
    `Papers.arxiv_2604_23619.not_integrable_pow_studentT3LocationScaleMeasure`: existence of
    classical mean `μ` and variance `3 s²`, and divergence of all classical moments of order
    `q ≥ 3`.
  * `Papers.arxiv_2604_23619.studentT3MomentOrders`,
    `Papers.arxiv_2604_23619.studentT3WeakMoments`,
    `Papers.arxiv_2604_23619.studentT3GmmScore`,
    `Papers.arxiv_2604_23619.studentT3GmmInfluenceFun`,
    `Papers.arxiv_2604_23619.isBRobust_studentT3GmmInfluenceFun`,
    `Papers.arxiv_2604_23619.grossErrorSensitivity_studentT3GmmInfluenceFun_le`,
    `Papers.arxiv_2604_23619.tendsto_studentT3GmmScore_add_moments_cocompact`,
    `Papers.arxiv_2604_23619.tendsto_studentT3GmmInfluenceFun_cocompact`: guarded two-moment
    weak GMM influence function, `B`-robustness, and redescent at infinity.
* **Non-vacuity witness**:
  * `Papers.arxiv_2604_23619.nonvacuity_univariate_examples`: concrete witness at the paper's
    parameters `σ = 3`, `μ = 0`, `s = 1`.

## Source correspondence

* Section 5.1 (`\label{subsec:cauchy}`, lines 807–855) & Section 6.1 (`\label{subsec:sim-cauchy}`,
  lines 1092–1179): Cauchy location model and asymmetric Cauchy contamination.
* Section 5.2 (`\label{subsec:student}`, lines 857–877) & Section 6.2
  (`\label{subsec:sim-student}`, lines 1180–1225): Student $t_3$ location–scale model.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Complex Set
open scoped Topology NNReal ENNReal SchwartzMap Matrix Real

namespace Papers.arxiv_2604_23619

/-! ### 1. Cauchy Location Model on `ProbabilityTheory.cauchyMeasure` (§5.1 & §6.1) -/

/-- Exact agreement between the canonical unit-scale Cauchy density `cauchyPDFReal μ 1` and the
formula `f(x; μ) = (π (1 + (x - μ)²))⁻¹`. -/
theorem cauchyPDFReal_one_eq (μ x : ℝ) :
    cauchyPDFReal μ 1 x = (Real.pi * (1 + (x - μ) ^ 2))⁻¹ := by
  rw [cauchyPDFReal_def]
  simp only [NNReal.coe_one, mul_one, one_pow, mul_inv, add_comm ((x - μ) ^ 2) 1]

/-- Non-existence of the classical first moment of `cauchyMeasure μ 1` for every location `μ`. -/
theorem not_integrable_id_cauchyLocation (μ : ℝ) :
    ¬ Integrable id (cauchyMeasure μ 1) :=
  TauCeti.Probability.not_integrable_id_cauchyMeasure μ one_ne_zero

/-- Unconditional existence of every Gaussian weak moment of `cauchyMeasure μ 1`. -/
theorem integrable_pow_mul_gaussianKernel_cauchyMeasure (σ : ℝ) (hσ : 0 < σ) (j : ℕ) (μ : ℝ) :
    Integrable (fun x : ℝ ↦ x ^ j * gaussianKernel σ hσ x) (cauchyMeasure μ 1) :=
  integrable_pow_mul_schwartz (cauchyMeasure μ 1) (gaussianKernel σ hσ) j

/-- The `j`-th theoretical weak moment `{}^{(φ)}m_j(μ; σ)` of the unit-scale Cauchy location law
`cauchyMeasure μ 1` with respect to the Gaussian kernel `gaussianKernel σ hσ`. -/
def cauchyWeakMoment (σ : ℝ) (hσ : 0 < σ) (j : ℕ) (μ : ℝ) : ℝ :=
  weakMoment (cauchyMeasure μ 1) (gaussianKernel σ hσ) j

theorem cauchyWeakMoment_def (σ : ℝ) (hσ : 0 < σ) (j : ℕ) (μ : ℝ) :
    cauchyWeakMoment σ hσ j μ = weakMoment (cauchyMeasure μ 1) (gaussianKernel σ hσ) j := by
  rfl

/-- Bridge from the measure-level Cauchy weak moment to the Lebesgue density integral
`densityWeakMoment (cauchyPDFReal μ 1) (gaussianKernel σ hσ) j`. -/
theorem cauchyWeakMoment_eq_densityWeakMoment (σ : ℝ) (hσ : 0 < σ) (j : ℕ) (μ : ℝ) :
    cauchyWeakMoment σ hσ j μ =
      densityWeakMoment (cauchyPDFReal μ 1) (gaussianKernel σ hσ) j := by
  rw [cauchyWeakMoment_def, weakMoment_def,
    TauCeti.Probability.integral_cauchyMeasure_eq μ one_ne_zero, densityWeakMoment_def]
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  dsimp only
  rw [smul_eq_mul, mul_comm]

/-- The Cauchy zeroth weak moment `{}^{(φ)}m_0(μ; σ)` is strictly positive for all `σ > 0` and
`μ : ℝ`. -/
theorem cauchyWeakMoment_zero_pos (σ : ℝ) (hσ : 0 < σ) (μ : ℝ) :
    0 < cauchyWeakMoment σ hσ 0 μ :=
  weakMoment_zero_pos_of_isPositiveSchwartzKernel (cauchyMeasure μ 1)
    (isPositiveSchwartzKernel_gaussianKernel σ hσ)

/-- The weak first-moment translation correction term
`ℛ(μ; σ) = ∫ (x - μ) φ_σ(x) dCauchy(μ, 1)(x)` for the Cauchy location model. -/
def cauchyWeakMomentCorrection (σ : ℝ) (hσ : 0 < σ) (μ : ℝ) : ℝ :=
  ∫ x, (x - μ) * gaussianKernel σ hσ x ∂cauchyMeasure μ 1

theorem cauchyWeakMomentCorrection_def (σ : ℝ) (hσ : 0 < σ) (μ : ℝ) :
    cauchyWeakMomentCorrection σ hσ μ =
      ∫ x, (x - μ) * gaussianKernel σ hσ x ∂cauchyMeasure μ 1 := by
  rfl

/-- Translation decomposition `{}^{(φ)}m_1(μ; σ) = μ {}^{(φ)}m_0(μ; σ) + ℛ(μ; σ)` for the Cauchy
location model. -/
theorem cauchyWeakMoment_one_eq_mul_zero_add_correction (σ : ℝ) (hσ : 0 < σ) (μ : ℝ) :
    cauchyWeakMoment σ hσ 1 μ =
      μ * cauchyWeakMoment σ hσ 0 μ + cauchyWeakMomentCorrection σ hσ μ := by
  rw [cauchyWeakMoment_def, cauchyWeakMoment_def, cauchyWeakMomentCorrection_def,
    weakMoment_def, weakMoment_def]
  have h0 := integrable_pow_mul_gaussianKernel_cauchyMeasure σ hσ 0 μ
  have h1 := integrable_pow_mul_gaussianKernel_cauchyMeasure σ hσ 1 μ
  have hcorr : Integrable (fun x : ℝ ↦ (x - μ) * gaussianKernel σ hσ x) (cauchyMeasure μ 1) := by
    have h_eq : (fun x : ℝ ↦ (x - μ) * gaussianKernel σ hσ x) =
        fun x : ℝ ↦ x ^ 1 * gaussianKernel σ hσ x - μ * (x ^ 0 * gaussianKernel σ hσ x) := by
      ext x; ring
    rw [h_eq]
    exact h1.sub (h0.const_mul μ)
  rw [← integral_const_mul, ← integral_add (h0.const_mul μ) hcorr]
  congr 1; ext x; ring

/-- Symmetry of the Cauchy first weak moment at `μ = 0`: `{}^{(φ)}m_1(0; σ) = 0`. -/
@[simp, grind =]
theorem cauchyWeakMoment_one_zero (σ : ℝ) (hσ : 0 < σ) :
    cauchyWeakMoment σ hσ 1 0 = 0 := by
  rw [cauchyWeakMoment_eq_densityWeakMoment, densityWeakMoment_def]
  have h_odd : ∫ x : ℝ, (-x) ^ 1 * gaussianKernel σ hσ (-x) * cauchyPDFReal 0 1 (-x) =
      -(∫ x : ℝ, x ^ 1 * gaussianKernel σ hσ x * cauchyPDFReal 0 1 x) := by
    have h_congr :
        (fun x : ℝ ↦ (-x) ^ 1 * gaussianKernel σ hσ (-x) * cauchyPDFReal 0 1 (-x)) =
        fun x : ℝ ↦ -(x ^ 1 * gaussianKernel σ hσ x * cauchyPDFReal 0 1 x) := by
      ext x
      simp only [pow_one, gaussianKernel_apply, gaussianKernelFun_neg, cauchyPDFReal_one_eq,
        sub_zero, neg_sq, neg_mul]
    rw [h_congr, integral_neg]
  have h_inv := integral_neg_eq_self
    (fun x : ℝ ↦ x ^ 1 * gaussianKernel σ hσ x * cauchyPDFReal 0 1 x) volume
  linarith

/-! ### 2. Fourier and Voigt-Profile Representation of Cauchy Weak Moments (§5.1) -/

/-- Characteristic function of the unit-scale Cauchy location law `cauchyMeasure μ 1`:
`f̂(·; μ)(t) = exp(i μ t - |t|)`. -/
theorem charFun_cauchyLocation (μ t : ℝ) :
    charFun (cauchyMeasure μ 1) t = Complex.exp ((t : ℂ) * μ * Complex.I - |t|) := by
  simp

/-- Translation-shifted integral representation of the `j`-th Cauchy weak moment:
`{}^{(φ)}m_j(μ; σ) = ∫ (u + μ)^j φ_σ(u + μ) f(u; 0) du`. -/
theorem cauchyWeakMoment_eq_shift_integral (σ : ℝ) (hσ : 0 < σ) (j : ℕ) (μ : ℝ) :
    cauchyWeakMoment σ hσ j μ =
      ∫ u : ℝ, (u + μ) ^ j * gaussianKernelFun σ (u + μ) * cauchyPDFReal 0 1 u := by
  rw [cauchyWeakMoment_eq_densityWeakMoment, densityWeakMoment_def]
  rw [← integral_add_right_eq_self
    (fun x : ℝ ↦ x ^ j * gaussianKernel σ hσ x * cauchyPDFReal μ 1 x) μ]
  congr 1; ext u
  simp only [gaussianKernel_apply, cauchyPDFReal_one_eq, add_sub_cancel_right, sub_zero]

/-- Voigt-profile convolution representation of the zeroth Cauchy weak moment:
`{}^{(φ)}m_0(μ; σ) = ∫ φ_σ(μ + u) f(u; 0) du`. -/
theorem cauchyWeakMoment_zero_eq_convolution (σ : ℝ) (hσ : 0 < σ) (μ : ℝ) :
    cauchyWeakMoment σ hσ 0 μ = ∫ u : ℝ, gaussianKernelFun σ (μ + u) * cauchyPDFReal 0 1 u := by
  rw [cauchyWeakMoment_eq_shift_integral]
  congr 1; ext u
  simp only [pow_zero, one_mul, add_comm u μ]

private lemma gaussianPDFReal_inv_sq_eq {σ : ℝ} (hσ : 0 < σ) {v : ℝ≥0}
    (hv : (v : ℝ) = (σ ^ 2)⁻¹) (t : ℝ) :
    gaussianPDFReal 0 v t =
      (σ / √(2 * Real.pi)) * Real.exp (-σ ^ 2 * t ^ 2 / 2) := by
  rw [gaussianPDFReal_def]
  dsimp only
  rw [hv]
  have h1 : √(2 * Real.pi * (σ ^ 2)⁻¹) = √(2 * Real.pi) / σ := by
    rw [Real.sqrt_mul (by positivity), Real.sqrt_inv, Real.sqrt_sq hσ.le, div_eq_mul_inv]
  have h2 : (√(2 * Real.pi * (σ ^ 2)⁻¹))⁻¹ = σ / √(2 * Real.pi) := by
    rw [h1, inv_div]
  have h3 : -(t - 0) ^ 2 / (2 * (σ ^ 2)⁻¹) = -σ ^ 2 * t ^ 2 / 2 := by
    have hσ2 : σ ^ 2 ≠ 0 := pow_ne_zero 2 hσ.ne'
    field_simp
    ring
  rw [h2, h3]

private lemma gaussianKernelFun_eq_charFun_gaussianReal {σ : ℝ} (hσ : 0 < σ) {v : ℝ≥0}
    (hv : (v : ℝ) = (σ ^ 2)⁻¹) (x : ℝ) :
    (gaussianKernelFun σ x : ℂ) = charFun (gaussianReal 0 v) x := by
  rw [charFun_gaussianReal, hv, gaussianKernelFun_def, Complex.ofReal_exp]
  congr 1
  simp only [Complex.ofReal_zero, mul_zero, zero_mul, zero_sub]
  push_cast
  have hσ2 : (σ : ℂ) ^ 2 ≠ 0 := pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr hσ.ne')
  field_simp

/-- Complex Parseval–Fourier representation of the Cauchy zeroth weak moment:
`{}^{(φ)}m_0(μ; σ) = (σ / √(2π)) ∫ f̂(·; μ)(t) exp(-σ² t² / 2) dt`. -/
theorem cauchyWeakMoment_zero_eq_fourier_complex (σ : ℝ) (hσ : 0 < σ) (μ : ℝ) :
    (cauchyWeakMoment σ hσ 0 μ : ℂ) =
      ((σ / √(2 * Real.pi) : ℝ) : ℂ) *
        ∫ t : ℝ, charFun (cauchyMeasure μ 1) t * (Real.exp (-σ ^ 2 * t ^ 2 / 2) : ℂ) := by
  let v : ℝ≥0 := ⟨(σ ^ 2)⁻¹, by positivity⟩
  have hv_eq : (v : ℝ) = (σ ^ 2)⁻¹ := rfl
  have hv : v ≠ 0 := by
    intro h
    have h0 : (σ ^ 2)⁻¹ = 0 := congr_arg NNReal.toReal h
    exact (inv_ne_zero (pow_ne_zero 2 hσ.ne')) h0
  have h_lhs : (cauchyWeakMoment σ hσ 0 μ : ℂ) =
      ∫ x : ℝ, (∫ t : ℝ, Complex.exp ((t : ℂ) * (x : ℂ) * Complex.I) ∂gaussianReal 0 v)
        ∂cauchyMeasure μ 1 := by
    rw [cauchyWeakMoment_def, weakMoment_def, ← integral_complex_ofReal]
    congr 1; ext x
    simp only [pow_zero, one_mul, gaussianKernel_apply,
      gaussianKernelFun_eq_charFun_gaussianReal hσ hv_eq x, charFun_apply_real]
    congr 1; ext t; ring_nf
  have h_int : Integrable (Function.uncurry fun x t : ℝ ↦
      Complex.exp ((t : ℂ) * (x : ℂ) * Complex.I))
      ((cauchyMeasure μ 1).prod (gaussianReal 0 v)) := by
    have hcont : Continuous (fun p : ℝ × ℝ ↦ Complex.exp ((p.2 : ℂ) * (p.1 : ℂ) * Complex.I)) := by
      fun_prop
    refine Integrable.of_bound hcont.aestronglyMeasurable 1 (Eventually.of_forall fun p ↦ ?_)
    have hre : ((p.2 : ℂ) * (p.1 : ℂ) * Complex.I).re = 0 := by
      simp [Complex.mul_re, Complex.I_re, Complex.I_im]
    dsimp only [Function.uncurry]
    rw [Complex.norm_exp, hre, Real.exp_zero]
  rw [h_lhs, MeasureTheory.integral_integral_swap h_int]
  have h_inner : (fun t : ℝ ↦ ∫ x : ℝ, Complex.exp ((t : ℂ) * (x : ℂ) * Complex.I)
      ∂cauchyMeasure μ 1) = fun t : ℝ ↦ charFun (cauchyMeasure μ 1) t := by
    ext t
    rw [charFun_apply_real]
  rw [h_inner, integral_gaussianReal_eq_integral_smul hv]
  have h_rew : (fun t : ℝ ↦ gaussianPDFReal 0 v t • charFun (cauchyMeasure μ 1) t) =
      fun t : ℝ ↦ ((σ / √(2 * Real.pi) : ℝ) : ℂ) *
        (charFun (cauchyMeasure μ 1) t * (Real.exp (-σ ^ 2 * t ^ 2 / 2) : ℂ)) := by
    ext t
    rw [Complex.real_smul, gaussianPDFReal_inv_sq_eq hσ hv_eq t, Complex.ofReal_mul]
    ring
  rw [h_rew, integral_const_mul]

/-- Real Parseval–Fourier (Voigt-profile) integral representation of the Cauchy zeroth weak moment:
`{}^{(φ)}m_0(μ; σ) = (σ / √(2π)) ∫ cos(μ t) exp(-|t| - σ² t² / 2) dt`. -/
theorem cauchyWeakMoment_zero_eq_voigt_fourier (σ : ℝ) (hσ : 0 < σ) (μ : ℝ) :
    cauchyWeakMoment σ hσ 0 μ =
      (σ / √(2 * Real.pi)) * ∫ t : ℝ, Real.cos (μ * t) * Real.exp (-|t| - σ ^ 2 * t ^ 2 / 2) := by
  have h_cplx := congr_arg Complex.re (cauchyWeakMoment_zero_eq_fourier_complex σ hσ μ)
  rw [Complex.ofReal_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
    sub_zero] at h_cplx
  have h_int_cplx : Integrable
      (fun t : ℝ ↦ charFun (cauchyMeasure μ 1) t * (Real.exp (-σ ^ 2 * t ^ 2 / 2) : ℂ)) volume := by
    have hcont : Continuous
        (fun t : ℝ ↦ charFun (cauchyMeasure μ 1) t * (Real.exp (-σ ^ 2 * t ^ 2 / 2) : ℂ)) := by
      have hcf : Continuous (charFun (cauchyMeasure μ 1)) := by
        have h_eq : charFun (cauchyMeasure μ 1) =
            fun t : ℝ ↦ Complex.exp ((t : ℂ) * μ * Complex.I - |t|) :=
          funext (charFun_cauchyLocation μ)
        rw [h_eq]; fun_prop
      fun_prop
    have hgauss : Integrable (fun t : ℝ ↦ Real.exp (-(σ ^ 2 / 2) * t ^ 2)) volume :=
      integrable_exp_neg_mul_sq (by positivity)
    refine hgauss.mono' hcont.aestronglyMeasurable (Eventually.of_forall fun t ↦ ?_)
    rw [norm_mul, charFun_cauchyLocation, Complex.norm_exp, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    have hre : ((t : ℂ) * μ * Complex.I - |t|).re = -|t| := by
      simp [Complex.sub_re, Complex.mul_re, Complex.I_re, Complex.I_im]
    rw [hre]
    have h1 : Real.exp (-|t|) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (abs_nonneg t))
    have h2 : -σ ^ 2 * t ^ 2 / 2 = -(σ ^ 2 / 2) * t ^ 2 := by ring
    rw [h2]
    exact mul_le_of_le_one_left (Real.exp_pos _).le h1
  have hre_int := integral_re h_int_cplx
  simp only [RCLike.re_to_complex] at hre_int
  rw [h_cplx, ← hre_int]
  congr 1; congr 1; ext t
  rw [charFun_cauchyLocation, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero,
    sub_zero, Complex.exp_re]
  have hre : ((t : ℂ) * μ * Complex.I - |t|).re = -|t| := by
    simp [Complex.sub_re, Complex.mul_re, Complex.I_re, Complex.I_im]
  have him : ((t : ℂ) * μ * Complex.I - |t|).im = t * μ := by
    simp [Complex.sub_im, Complex.mul_im, Complex.I_re, Complex.I_im]
  rw [hre, him, mul_comm t μ, mul_comm (Real.exp (-|t|)) (Real.cos (μ * t)), mul_assoc,
    ← Real.exp_add, sub_eq_add_neg]
  ring_nf

/-! ### 3. Derivative Positivity and Local Monotonicity of Cauchy Weak Moments (§5.1) -/

private lemma hasDerivAt_gaussianKernelFun (σ x : ℝ) :
    HasDerivAt (gaussianKernelFun σ) (-(x / σ ^ 2) * gaussianKernelFun σ x) x := by
  have h1 : HasDerivAt (fun y : ℝ ↦ -y ^ 2 / (2 * σ ^ 2)) (-(x / σ ^ 2)) x := by
    have hsq : HasDerivAt (fun y : ℝ ↦ -(y ^ 2)) (-(2 * x)) x := by
      simpa using (hasDerivAt_pow 2 x).fun_neg
    have hdiv := hsq.div_const (2 * σ ^ 2)
    convert hdiv using 1
    by_cases hσ : σ = 0
    · simp [hσ]
    · field_simp
  have h_eq : gaussianKernelFun σ = fun y : ℝ ↦ Real.exp (-y ^ 2 / (2 * σ ^ 2)) :=
    funext (gaussianKernelFun_def σ)
  rw [h_eq]
  simpa [mul_comm] using h1.exp

private lemma hasDerivAt_mul_gaussianKernelFun (σ x : ℝ) :
    HasDerivAt (fun y : ℝ ↦ y * gaussianKernelFun σ y)
      ((1 - x ^ 2 / σ ^ 2) * gaussianKernelFun σ x) x := by
  have h : HasDerivAt (fun y : ℝ ↦ y * gaussianKernelFun σ y)
      (1 * gaussianKernelFun σ x + x * (-(x / σ ^ 2) * gaussianKernelFun σ x)) x :=
    (hasDerivAt_id x).mul (hasDerivAt_gaussianKernelFun σ x)
  convert h using 1
  ring

private lemma abs_deriv_mul_gaussianKernelFun_le {σ : ℝ} (hσ : 0 < σ) (y : ℝ) :
    |(1 - y ^ 2 / σ ^ 2) * gaussianKernelFun σ y| ≤ 1 + 2 / Real.exp 1 := by
  have h1 : (1 - y ^ 2 / σ ^ 2) * gaussianKernelFun σ y =
      gaussianKernelFun σ y - (y ^ 2 * gaussianKernelFun σ y) / σ ^ 2 := by
    ring
  rw [h1]
  have hsq : y ^ 2 * gaussianKernelFun σ y / σ ^ 2 ≤ 2 / Real.exp 1 := by
    have hσ2 : 0 < σ ^ 2 := sq_pos_of_pos hσ
    rw [div_le_iff₀ hσ2]
    have hle := sq_mul_gaussianKernelFun_le hσ y
    calc y ^ 2 * gaussianKernelFun σ y
        ≤ 2 * σ ^ 2 / Real.exp 1 := hle
      _ = 2 / Real.exp 1 * σ ^ 2 := by ring
  calc |gaussianKernelFun σ y - y ^ 2 * gaussianKernelFun σ y / σ ^ 2|
      ≤ |gaussianKernelFun σ y| + |y ^ 2 * gaussianKernelFun σ y / σ ^ 2| := abs_sub _ _
    _ = gaussianKernelFun σ y + y ^ 2 * gaussianKernelFun σ y / σ ^ 2 := by
        rw [abs_of_pos (gaussianKernelFun_pos σ y),
          abs_of_nonneg (div_nonneg (mul_nonneg (sq_nonneg y) (gaussianKernelFun_nonneg σ y))
            (sq_nonneg σ))]
    _ ≤ 1 + 2 / Real.exp 1 := add_le_add (gaussianKernelFun_le_one σ y) hsq

private lemma continuous_cauchyPDFReal_zero_one : Continuous (cauchyPDFReal 0 1) := by
  have h_eq : cauchyPDFReal 0 1 = fun x : ℝ ↦ (Real.pi * (1 + (x - 0) ^ 2))⁻¹ :=
    funext (cauchyPDFReal_one_eq 0)
  rw [h_eq]
  exact Continuous.inv₀ (by fun_prop) fun x ↦ by positivity

private lemma continuous_gaussianKernelFun (σ : ℝ) : Continuous (gaussianKernelFun σ) := by
  have h_eq : gaussianKernelFun σ = fun x : ℝ ↦ Real.exp (-x ^ 2 / (2 * σ ^ 2)) :=
    funext (gaussianKernelFun_def σ)
  rw [h_eq]
  fun_prop

/-- Differentiation under the integral sign for the Cauchy first weak moment
`μ ↦ {}^{(φ)}m_1(μ; σ)`. -/
theorem hasDerivAt_cauchyWeakMoment_one (σ : ℝ) (hσ : 0 < σ) (μ : ℝ) :
    HasDerivAt (cauchyWeakMoment σ hσ 1)
      (∫ u : ℝ, (1 - (u + μ) ^ 2 / σ ^ 2) * gaussianKernelFun σ (u + μ) * cauchyPDFReal 0 1 u)
      μ := by
  have h_eq : cauchyWeakMoment σ hσ 1 =
      fun μ' ↦ ∫ u : ℝ, (u + μ') * gaussianKernelFun σ (u + μ') * cauchyPDFReal 0 1 u := by
    ext μ'
    simpa only [pow_one] using cauchyWeakMoment_eq_shift_integral σ hσ 1 μ'
  rw [h_eq]
  let F : ℝ → ℝ → ℝ :=
    fun μ' u ↦ (u + μ') * gaussianKernelFun σ (u + μ') * cauchyPDFReal 0 1 u
  let F' : ℝ → ℝ → ℝ :=
    fun μ' u ↦ (1 - (u + μ') ^ 2 / σ ^ 2) * gaussianKernelFun σ (u + μ') * cauchyPDFReal 0 1 u
  let bound : ℝ → ℝ := fun u ↦ (1 + 2 / Real.exp 1) * cauchyPDFReal 0 1 u
  have h_res := hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := F) (F' := F')
    (bound := bound) (s := Set.univ) Filter.univ_mem
    (Eventually.of_forall fun μ' ↦ by
      have hcont : Continuous (F μ') := by
        dsimp only [F]
        exact (((continuous_id.add continuous_const).mul
          ((continuous_gaussianKernelFun σ).comp (continuous_id.add continuous_const))).mul
          continuous_cauchyPDFReal_zero_one)
      exact hcont.aestronglyMeasurable)
    (by
      have h_int : Integrable (fun u : ℝ ↦ (σ / √(Real.exp 1)) * cauchyPDFReal 0 1 u) volume :=
        (integrable_cauchyPDFReal 0 (γ := 1)).const_mul (σ / √(Real.exp 1))
      refine h_int.mono' ?_ (Eventually.of_forall fun u ↦ ?_)
      · have hcont : Continuous (F μ) := by
          dsimp only [F]
          exact (((continuous_id.add continuous_const).mul
            ((continuous_gaussianKernelFun σ).comp (continuous_id.add continuous_const))).mul
            continuous_cauchyPDFReal_zero_one)
        exact hcont.aestronglyMeasurable
      · dsimp only [F]
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (cauchyPDF_pos 0 one_ne_zero u)]
        exact mul_le_mul_of_nonneg_right (abs_mul_gaussianKernelFun_le hσ (u + μ))
          (cauchyPDF_pos 0 one_ne_zero u).le)
    (by
      have hcont : Continuous (F' μ) := by
        dsimp only [F']
        exact ((continuous_const.sub (((continuous_id.add continuous_const).pow 2).div_const _)).mul
          ((continuous_gaussianKernelFun σ).comp (continuous_id.add continuous_const))).mul
          continuous_cauchyPDFReal_zero_one
      exact hcont.aestronglyMeasurable)
    (Eventually.of_forall fun u μ' _ ↦ by
      dsimp only [F', bound]
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (cauchyPDF_pos 0 one_ne_zero u)]
      exact mul_le_mul_of_nonneg_right (abs_deriv_mul_gaussianKernelFun_le hσ (u + μ'))
        (cauchyPDF_pos 0 one_ne_zero u).le)
    ((integrable_cauchyPDFReal 0 (γ := 1)).const_mul (1 + 2 / Real.exp 1))
    (Eventually.of_forall fun u μ' _ ↦ by
      have hshift : HasDerivAt (fun t : ℝ ↦ u + t) 1 μ' := (hasDerivAt_id μ').const_add u
      have hcomp := (hasDerivAt_mul_gaussianKernelFun σ (u + μ')).comp μ' hshift
      simpa only [F, F', Function.comp_def, mul_one] using hcomp.mul_const (cauchyPDFReal 0 1 u))
  exact h_res.2

/-- Differentiation under the integral sign for the Cauchy zeroth weak moment
`μ ↦ {}^{(φ)}m_0(μ; σ)`. -/
theorem hasDerivAt_cauchyWeakMoment_zero (σ : ℝ) (hσ : 0 < σ) (μ : ℝ) :
    HasDerivAt (cauchyWeakMoment σ hσ 0)
      (∫ u : ℝ, (-(u + μ) / σ ^ 2) * gaussianKernelFun σ (u + μ) * cauchyPDFReal 0 1 u) μ := by
  have h_eq : cauchyWeakMoment σ hσ 0 =
      fun μ' ↦ ∫ u : ℝ, gaussianKernelFun σ (u + μ') * cauchyPDFReal 0 1 u := by
    ext μ'
    simpa only [pow_zero, one_mul] using cauchyWeakMoment_eq_shift_integral σ hσ 0 μ'
  rw [h_eq]
  let F : ℝ → ℝ → ℝ := fun μ' u ↦ gaussianKernelFun σ (u + μ') * cauchyPDFReal 0 1 u
  let F' : ℝ → ℝ → ℝ :=
    fun μ' u ↦ (-(u + μ') / σ ^ 2) * gaussianKernelFun σ (u + μ') * cauchyPDFReal 0 1 u
  let bound : ℝ → ℝ := fun u ↦ (σ / √(Real.exp 1) / σ ^ 2) * cauchyPDFReal 0 1 u
  have h_res := hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := F) (F' := F')
    (bound := bound) (s := Set.univ) Filter.univ_mem
    (Eventually.of_forall fun μ' ↦ by
      have hcont : Continuous (F μ') := by
        dsimp only [F]
        exact ((continuous_gaussianKernelFun σ).comp (continuous_id.add continuous_const)).mul
          continuous_cauchyPDFReal_zero_one
      exact hcont.aestronglyMeasurable)
    (by
      refine (integrable_cauchyPDFReal 0 (γ := 1)).mono' ?_ (Eventually.of_forall fun u ↦ ?_)
      · have hcont : Continuous (F μ) := by
          dsimp only [F]
          exact ((continuous_gaussianKernelFun σ).comp (continuous_id.add continuous_const)).mul
            continuous_cauchyPDFReal_zero_one
        exact hcont.aestronglyMeasurable
      · dsimp only [F]
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (gaussianKernelFun_pos σ _),
          abs_of_pos (cauchyPDF_pos 0 one_ne_zero u)]
        exact mul_le_of_le_one_left (cauchyPDF_pos 0 one_ne_zero u).le
          (gaussianKernelFun_le_one σ _))
    (by
      have hcont : Continuous (F' μ) := by
        dsimp only [F']
        exact (((continuous_id.add continuous_const).neg.div_const _).mul
          ((continuous_gaussianKernelFun σ).comp (continuous_id.add continuous_const))).mul
          continuous_cauchyPDFReal_zero_one
      exact hcont.aestronglyMeasurable)
    (Eventually.of_forall fun u μ' _ ↦ by
      dsimp only [F', bound]
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (cauchyPDF_pos 0 one_ne_zero u)]
      refine mul_le_mul_of_nonneg_right ?_ (cauchyPDF_pos 0 one_ne_zero u).le
      have h_alg : (-(u + μ') / σ ^ 2) * gaussianKernelFun σ (u + μ') =
          -((u + μ') * gaussianKernelFun σ (u + μ')) / σ ^ 2 := by ring
      rw [h_alg, abs_div, abs_neg, abs_of_pos (sq_pos_of_pos hσ)]
      exact div_le_div_of_nonneg_right (abs_mul_gaussianKernelFun_le hσ (u + μ')) (sq_nonneg σ))
    ((integrable_cauchyPDFReal 0 (γ := 1)).const_mul (σ / √(Real.exp 1) / σ ^ 2))
    (Eventually.of_forall fun u μ' _ ↦ by
      have hshift : HasDerivAt (fun t : ℝ ↦ u + t) 1 μ' := (hasDerivAt_id μ').const_add u
      have hcomp : HasDerivAt (fun t : ℝ ↦ gaussianKernelFun σ (u + t))
          (-((u + μ') / σ ^ 2) * gaussianKernelFun σ (u + μ') * 1) μ' :=
        (hasDerivAt_gaussianKernelFun σ (u + μ')).comp μ' hshift
      have hmul := hcomp.mul_const (cauchyPDFReal 0 1 u)
      dsimp only [F, F']
      convert hmul using 1
      ring)
  exact h_res.2

/-- Symmetry of the zeroth weak moment derivative at `μ = 0`: `∂_μ {}^{(φ)}m_0(0; σ) = 0`. -/
@[simp, grind =]
theorem deriv_cauchyWeakMoment_zero_zero (σ : ℝ) (hσ : 0 < σ) :
    deriv (cauchyWeakMoment σ hσ 0) 0 = 0 := by
  rw [(hasDerivAt_cauchyWeakMoment_zero σ hσ 0).deriv]
  have h_odd : ∫ u : ℝ, (-((-u) + 0) / σ ^ 2) * gaussianKernelFun σ (-u + 0) *
      cauchyPDFReal 0 1 (-u) =
      -(∫ u : ℝ, (-(u + 0) / σ ^ 2) * gaussianKernelFun σ (u + 0) * cauchyPDFReal 0 1 u) := by
    have h_congr :
        (fun u : ℝ ↦ (-((-u) + 0) / σ ^ 2) * gaussianKernelFun σ (-u + 0) *
          cauchyPDFReal 0 1 (-u)) =
        fun u : ℝ ↦ -((-(u + 0) / σ ^ 2) * gaussianKernelFun σ (u + 0) *
          cauchyPDFReal 0 1 u) := by
      ext u
      simp only [add_zero, neg_neg, gaussianKernelFun_neg, cauchyPDFReal_one_eq, sub_zero, neg_sq]
      ring
    rw [h_congr, integral_neg]
  have h_inv := integral_neg_eq_self
    (fun u : ℝ ↦ (-(u + 0) / σ ^ 2) * gaussianKernelFun σ (u + 0) * cauchyPDFReal 0 1 u) volume
  linarith

/-- **Exact integration-by-parts formula for the Cauchy weak-moment slope at `μ = 0`**:
`∂_μ {}^{(φ)}m_1(0; σ) = (2 / π) ∫ u² φ_σ(u) / (1 + u²)² du`. -/
theorem deriv_cauchyWeakMoment_one_zero_eq (σ : ℝ) (hσ : 0 < σ) :
    deriv (cauchyWeakMoment σ hσ 1) 0 =
      (2 / Real.pi) * ∫ u : ℝ, u ^ 2 * gaussianKernelFun σ u / (1 + u ^ 2) ^ 2 := by
  rw [(hasDerivAt_cauchyWeakMoment_one σ hσ 0).deriv]
  simp only [add_zero]
  let G : ℝ → ℝ := fun u ↦ u * gaussianKernelFun σ u * cauchyPDFReal 0 1 u
  let A : ℝ → ℝ := fun u ↦ (1 - u ^ 2 / σ ^ 2) * gaussianKernelFun σ u * cauchyPDFReal 0 1 u
  let B : ℝ → ℝ := fun u ↦ (2 / Real.pi) * (u ^ 2 * gaussianKernelFun σ u / (1 + u ^ 2) ^ 2)
  have hderiv : ∀ u : ℝ, HasDerivAt G (A u - B u) u := by
    intro u
    have hcauchy : HasDerivAt (cauchyPDFReal 0 1)
        (-2 * u / (Real.pi * (1 + u ^ 2) ^ 2)) u := by
      have h_eq : cauchyPDFReal 0 1 = fun y : ℝ ↦ (Real.pi * (1 + y ^ 2))⁻¹ := by
        ext y; simp [cauchyPDFReal_one_eq]
      rw [h_eq]
      have hden : HasDerivAt (fun y : ℝ ↦ Real.pi * (1 + y ^ 2)) (Real.pi * (2 * u)) u := by
        have h1 : HasDerivAt (fun y : ℝ ↦ 1 + y ^ 2) (2 * u) u := by
          simpa using (hasDerivAt_pow 2 u).const_add (1 : ℝ)
        exact h1.const_mul Real.pi
      have hinv := hden.inv (by positivity : Real.pi * (1 + u ^ 2) ≠ 0)
      convert hinv using 1
      have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
      have hpos : 1 + u ^ 2 ≠ 0 := by positivity
      field_simp
    have hprod := (hasDerivAt_mul_gaussianKernelFun σ u).mul hcauchy
    convert hprod using 1
    dsimp only [A, B]
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    have hpos : 1 + u ^ 2 ≠ 0 := by positivity
    field_simp
    ring
  have hA_int : Integrable A volume := by
    refine ((integrable_cauchyPDFReal 0 (γ := 1)).const_mul (1 + 2 / Real.exp 1)).mono' ?_
      (Eventually.of_forall fun u ↦ ?_)
    · have hcont : Continuous A := by
        dsimp only [A]
        exact ((continuous_const.sub ((continuous_pow 2).div_const _)).mul
          (continuous_gaussianKernelFun σ)).mul continuous_cauchyPDFReal_zero_one
      exact hcont.aestronglyMeasurable
    · dsimp only [A]
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (cauchyPDF_pos 0 one_ne_zero u)]
      exact mul_le_mul_of_nonneg_right (abs_deriv_mul_gaussianKernelFun_le hσ u)
        (cauchyPDF_pos 0 one_ne_zero u).le
  have hB_int : Integrable B volume := by
    refine ((integrable_cauchyPDFReal 0 (γ := 1)).const_mul 2).mono' ?_
      (Eventually.of_forall fun u ↦ ?_)
    · have hcont : Continuous B := by
        dsimp only [B]
        refine continuous_const.mul (Continuous.div ?_ ?_ fun u ↦ by positivity)
        · exact (continuous_pow 2).mul (continuous_gaussianKernelFun σ)
        · fun_prop
      exact hcont.aestronglyMeasurable
    · dsimp only [B]
      have hgauss_nn : 0 ≤ gaussianKernelFun σ u := gaussianKernelFun_nonneg σ u
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), cauchyPDFReal_one_eq, sub_zero]
      have h1 : u ^ 2 * gaussianKernelFun σ u / (1 + u ^ 2) ^ 2 ≤ (1 + u ^ 2)⁻¹ := by
        have hpos : 0 < 1 + u ^ 2 := by positivity
        rw [div_le_iff₀ (sq_pos_of_pos hpos)]
        calc u ^ 2 * gaussianKernelFun σ u
            ≤ u ^ 2 * 1 := mul_le_mul_of_nonneg_left (gaussianKernelFun_le_one σ u) (sq_nonneg u)
          _ ≤ 1 + u ^ 2 := by linarith
          _ = (1 + u ^ 2)⁻¹ * (1 + u ^ 2) ^ 2 := by field_simp
      calc 2 / Real.pi * (u ^ 2 * gaussianKernelFun σ u / (1 + u ^ 2) ^ 2)
          ≤ 2 / Real.pi * (1 + u ^ 2)⁻¹ :=
            mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = 2 * (Real.pi * (1 + u ^ 2))⁻¹ := by rw [mul_inv, div_eq_mul_inv]; ring
  have hG_tendsto_cocompact : Tendsto G (cocompact ℝ) (𝓝 0) := by
    have h1 : Tendsto (fun u : ℝ ↦ u * gaussianKernelFun σ u) (cocompact ℝ) (𝓝 0) := by
      have h_eq : (fun u : ℝ ↦ u * gaussianKernelFun σ u) =
          fun u : ℝ ↦ u ^ 1 * gaussianKernel σ hσ u := by
        ext u; simp [gaussianKernel_apply]
      rw [h_eq]
      exact tendsto_schwartzMonomial_cocompact (gaussianKernel σ hσ) 1
    have h2 : Tendsto (fun u : ℝ ↦ |G u|) (cocompact ℝ) (𝓝 0) := by
      refine squeeze_zero (fun u ↦ abs_nonneg _) (fun u ↦ ?_)
        (by simpa only [abs_zero, zero_mul] using (h1.abs.mul_const Real.pi⁻¹))
      dsimp only [G]
      rw [abs_mul, abs_of_pos (cauchyPDF_pos 0 one_ne_zero u)]
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      rw [cauchyPDFReal_one_eq, sub_zero, inv_le_inv₀ (by positivity) Real.pi_pos]
      nlinarith [sq_nonneg u, Real.pi_pos]
    exact tendsto_zero_iff_norm_tendsto_zero.mpr (by simpa only [Real.norm_eq_abs] using h2)
  have h_ftc : ∫ u : ℝ, (A u - B u) = 0 := by
    have hbot : Tendsto G atBot (𝓝 0) := hG_tendsto_cocompact.mono_left atBot_le_cocompact
    have htop : Tendsto G atTop (𝓝 0) := hG_tendsto_cocompact.mono_left atTop_le_cocompact
    simpa only [sub_self] using
      integral_of_hasDerivAt_of_tendsto hderiv (hA_int.sub hB_int) hbot htop
  rw [integral_sub hA_int hB_int] at h_ftc
  have h_eq : ∫ u : ℝ, A u = ∫ u : ℝ, B u := sub_eq_zero.mp h_ftc
  simpa only [A, B, integral_const_mul] using h_eq

/-- Strict positivity of the Cauchy weak-moment slope at `μ = 0` for every bandwidth `σ > 0`:
`0 < ∂_μ {}^{(φ)}m_1(0; σ)`. -/
theorem deriv_cauchyWeakMoment_one_zero_pos (σ : ℝ) (hσ : 0 < σ) :
    0 < deriv (cauchyWeakMoment σ hσ 1) 0 := by
  rw [deriv_cauchyWeakMoment_one_zero_eq σ hσ]
  refine mul_pos (by positivity) ?_
  have hcont : Continuous (fun u : ℝ ↦ u ^ 2 * gaussianKernelFun σ u / (1 + u ^ 2) ^ 2) := by
    refine Continuous.div ?_ (by fun_prop) fun u ↦ by positivity
    exact (continuous_pow 2).mul (continuous_gaussianKernelFun σ)
  have hint : Integrable (fun u : ℝ ↦ u ^ 2 * gaussianKernelFun σ u / (1 + u ^ 2) ^ 2) volume := by
    refine ((integrable_cauchyPDFReal 0 (γ := 1)).const_mul Real.pi).mono'
      hcont.aestronglyMeasurable (Eventually.of_forall fun u ↦ ?_)
    have hgauss_nn : 0 ≤ gaussianKernelFun σ u := gaussianKernelFun_nonneg σ u
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), cauchyPDFReal_one_eq, sub_zero,
      mul_inv, ← mul_assoc, mul_inv_cancel₀ Real.pi_ne_zero, one_mul]
    have hpos : 0 < 1 + u ^ 2 := by positivity
    rw [div_le_iff₀ (sq_pos_of_pos hpos)]
    calc u ^ 2 * gaussianKernelFun σ u
        ≤ u ^ 2 * 1 := mul_le_mul_of_nonneg_left (gaussianKernelFun_le_one σ u) (sq_nonneg u)
      _ ≤ 1 + u ^ 2 := by linarith
      _ = (1 + u ^ 2)⁻¹ * (1 + u ^ 2) ^ 2 := by field_simp
  refine integral_pos_of_integrable_nonneg_ne_zero hcont hint
    (fun u ↦ by have := gaussianKernelFun_nonneg σ u; positivity) (x := 1) ?_
  have hgauss_pos : 0 < gaussianKernelFun σ 1 := gaussianKernelFun_pos σ 1
  have hpos : 0 < (1 : ℝ) ^ 2 * gaussianKernelFun σ 1 / (1 + (1 : ℝ) ^ 2) ^ 2 := by positivity
  exact hpos.ne'

/-- Non-vanishing of the Cauchy weak-moment slope at `μ = 0` for every bandwidth `σ > 0`. -/
theorem deriv_cauchyWeakMoment_one_zero_ne_zero (σ : ℝ) (hσ : 0 < σ) :
    deriv (cauchyWeakMoment σ hσ 1) 0 ≠ 0 :=
  (deriv_cauchyWeakMoment_one_zero_pos σ hσ).ne'

/-- Continuity of the derivative `μ ↦ ∂_μ {}^{(φ)}m_1(μ; σ)`. -/
theorem continuous_deriv_cauchyWeakMoment_one (σ : ℝ) (hσ : 0 < σ) :
    Continuous (deriv (cauchyWeakMoment σ hσ 1)) := by
  have h_eq : deriv (cauchyWeakMoment σ hσ 1) = fun μ ↦
      ∫ u : ℝ, (1 - (u + μ) ^ 2 / σ ^ 2) * gaussianKernelFun σ (u + μ) * cauchyPDFReal 0 1 u :=
    funext fun μ ↦ (hasDerivAt_cauchyWeakMoment_one σ hσ μ).deriv
  rw [h_eq]
  refine continuous_of_dominated (bound := fun u ↦ (1 + 2 / Real.exp 1) * cauchyPDFReal 0 1 u)
    (fun μ ↦ ?_) (fun μ ↦ Eventually.of_forall fun u ↦ ?_)
    ((integrable_cauchyPDFReal 0 (γ := 1)).const_mul (1 + 2 / Real.exp 1))
    (Eventually.of_forall fun u ↦ ?_)
  · have hcont : Continuous
        (fun u : ℝ ↦ (1 - (u + μ) ^ 2 / σ ^ 2) * gaussianKernelFun σ (u + μ) *
          cauchyPDFReal 0 1 u) := by
      exact ((continuous_const.sub (((continuous_id.add continuous_const).pow 2).div_const _)).mul
        ((continuous_gaussianKernelFun σ).comp (continuous_id.add continuous_const))).mul
        continuous_cauchyPDFReal_zero_one
    exact hcont.aestronglyMeasurable
  · rw [Real.norm_eq_abs, abs_mul, abs_of_pos (cauchyPDF_pos 0 one_ne_zero u)]
    exact mul_le_mul_of_nonneg_right (abs_deriv_mul_gaussianKernelFun_le hσ (u + μ))
      (cauchyPDF_pos 0 one_ne_zero u).le
  · exact ((continuous_const.sub (((continuous_const.add continuous_id).pow 2).div_const _)).mul
      ((continuous_gaussianKernelFun σ).comp (continuous_const.add continuous_id))).mul
      continuous_const

/-- Continuity of the derivative `μ ↦ ∂_μ {}^{(φ)}m_0(μ; σ)`. -/
theorem continuous_deriv_cauchyWeakMoment_zero (σ : ℝ) (hσ : 0 < σ) :
    Continuous (deriv (cauchyWeakMoment σ hσ 0)) := by
  have h_eq : deriv (cauchyWeakMoment σ hσ 0) = fun μ ↦
      ∫ u : ℝ, (-(u + μ) / σ ^ 2) * gaussianKernelFun σ (u + μ) * cauchyPDFReal 0 1 u :=
    funext fun μ ↦ (hasDerivAt_cauchyWeakMoment_zero σ hσ μ).deriv
  rw [h_eq]
  refine continuous_of_dominated
    (bound := fun u ↦ (σ / √(Real.exp 1) / σ ^ 2) * cauchyPDFReal 0 1 u)
    (fun μ ↦ ?_) (fun μ ↦ Eventually.of_forall fun u ↦ ?_)
    ((integrable_cauchyPDFReal 0 (γ := 1)).const_mul (σ / √(Real.exp 1) / σ ^ 2))
    (Eventually.of_forall fun u ↦ ?_)
  · have hcont : Continuous
        (fun u : ℝ ↦ (-(u + μ) / σ ^ 2) * gaussianKernelFun σ (u + μ) *
          cauchyPDFReal 0 1 u) := by
      exact (((continuous_id.add continuous_const).neg.div_const _).mul
        ((continuous_gaussianKernelFun σ).comp (continuous_id.add continuous_const))).mul
        continuous_cauchyPDFReal_zero_one
    exact hcont.aestronglyMeasurable
  · rw [Real.norm_eq_abs, abs_mul, abs_of_pos (cauchyPDF_pos 0 one_ne_zero u)]
    refine mul_le_mul_of_nonneg_right ?_ (cauchyPDF_pos 0 one_ne_zero u).le
    have h_alg : (-(u + μ) / σ ^ 2) * gaussianKernelFun σ (u + μ) =
        -((u + μ) * gaussianKernelFun σ (u + μ)) / σ ^ 2 := by ring
    rw [h_alg, abs_div, abs_neg, abs_of_pos (sq_pos_of_pos hσ)]
    exact div_le_div_of_nonneg_right (abs_mul_gaussianKernelFun_le hσ (u + μ)) (sq_nonneg σ)
  · exact (((continuous_const.add continuous_id).neg.div_const _).mul
      ((continuous_gaussianKernelFun σ).comp (continuous_const.add continuous_id))).mul
      continuous_const

private lemma exists_strictMonoOn_Ioo_neg_self {f : ℝ → ℝ} (hdiff : Differentiable ℝ f)
    (hcont : Continuous (deriv f)) (hpos : 0 < deriv f 0) :
    ∃ μStar : ℝ, 0 < μStar ∧ StrictMonoOn f (Set.Ioo (-μStar) μStar) := by
  have hev : ∀ᶠ μ in 𝓝 (0 : ℝ), 0 < deriv f μ :=
    hcont.continuousAt.eventually (Ioi_mem_nhds hpos)
  obtain ⟨μStar, hμStar, hball⟩ := Metric.eventually_nhds_iff.mp hev
  refine ⟨μStar, hμStar, strictMonoOn_of_deriv_pos (convex_Ioo (-μStar) μStar)
    hdiff.continuous.continuousOn fun μ hμ ↦ ?_⟩
  rw [interior_Ioo] at hμ
  refine hball ?_
  rw [dist_zero_right, Real.norm_eq_abs, abs_lt]
  exact hμ

/-- **Local strict monotonicity of the Cauchy first weak moment**: for every bandwidth `σ > 0`,
there exists `μ* > 0` such that `μ ↦ {}^{(φ)}m_1(μ; σ)` is strictly increasing on `(-μ*, μ*)`. -/
theorem exists_strictMonoOn_cauchyWeakMoment_one (σ : ℝ) (hσ : 0 < σ) :
    ∃ μStar : ℝ, 0 < μStar ∧ StrictMonoOn (cauchyWeakMoment σ hσ 1) (Set.Ioo (-μStar) μStar) :=
  exists_strictMonoOn_Ioo_neg_self
    (fun μ ↦ (hasDerivAt_cauchyWeakMoment_one σ hσ μ).differentiableAt)
    (continuous_deriv_cauchyWeakMoment_one σ hσ)
    (deriv_cauchyWeakMoment_one_zero_pos σ hσ)

/-- The normalized Cauchy first weak moment `{}^{(φ)}m_1(μ; σ) / {}^{(φ)}m_0(μ; σ)`. -/
def cauchyNormalizedWeakMoment (σ : ℝ) (hσ : 0 < σ) (μ : ℝ) : ℝ :=
  cauchyWeakMoment σ hσ 1 μ / cauchyWeakMoment σ hσ 0 μ

theorem cauchyNormalizedWeakMoment_def (σ : ℝ) (hσ : 0 < σ) (μ : ℝ) :
    cauchyNormalizedWeakMoment σ hσ μ =
      cauchyWeakMoment σ hσ 1 μ / cauchyWeakMoment σ hσ 0 μ := by
  rfl

@[simp, grind =]
theorem cauchyNormalizedWeakMoment_apply (σ : ℝ) (hσ : 0 < σ) (μ : ℝ) :
    cauchyNormalizedWeakMoment σ hσ μ =
      cauchyWeakMoment σ hσ 1 μ / cauchyWeakMoment σ hσ 0 μ := by
  rfl

/-- Strict positivity of the derivative of the normalized Cauchy first weak moment at `μ = 0`. -/
theorem deriv_cauchyNormalizedWeakMoment_zero_pos (σ : ℝ) (hσ : 0 < σ) :
    0 < deriv (cauchyNormalizedWeakMoment σ hσ) 0 := by
  have hd1 := hasDerivAt_cauchyWeakMoment_one σ hσ 0
  have hd0 := hasDerivAt_cauchyWeakMoment_zero σ hσ 0
  have hm0 : 0 < cauchyWeakMoment σ hσ 0 0 := cauchyWeakMoment_zero_pos σ hσ 0
  have hdiv : HasDerivAt (cauchyNormalizedWeakMoment σ hσ)
      ((deriv (cauchyWeakMoment σ hσ 1) 0 * cauchyWeakMoment σ hσ 0 0 -
        cauchyWeakMoment σ hσ 1 0 * deriv (cauchyWeakMoment σ hσ 0) 0) /
        (cauchyWeakMoment σ hσ 0 0) ^ 2) 0 := by
    have h_eq : cauchyNormalizedWeakMoment σ hσ =
        fun μ ↦ cauchyWeakMoment σ hσ 1 μ / cauchyWeakMoment σ hσ 0 μ := rfl
    rw [h_eq, hd1.deriv, hd0.deriv]
    exact hd1.div hd0 hm0.ne'
  rw [hdiv.deriv, cauchyWeakMoment_one_zero, zero_mul, sub_zero]
  have hpos1 : 0 < deriv (cauchyWeakMoment σ hσ 1) 0 :=
    deriv_cauchyWeakMoment_one_zero_pos σ hσ
  positivity

/-- **Local strict monotonicity of the normalized Cauchy first weak moment** (Section 5.1,
lines 827–830): for every bandwidth `σ > 0`, there exists `μ* > 0` such that
`μ ↦ {}^{(φ)}m_1(μ; σ) / {}^{(φ)}m_0(μ; σ)` is strictly increasing on `(-μ*, μ*)`. -/
theorem exists_strictMonoOn_cauchyNormalizedWeakMoment_one (σ : ℝ) (hσ : 0 < σ) :
    ∃ μStar : ℝ, 0 < μStar ∧
      StrictMonoOn (cauchyNormalizedWeakMoment σ hσ) (Set.Ioo (-μStar) μStar) := by
  have hdiff1 : Differentiable ℝ (cauchyWeakMoment σ hσ 1) :=
    fun μ ↦ (hasDerivAt_cauchyWeakMoment_one σ hσ μ).differentiableAt
  have hdiff0 : Differentiable ℝ (cauchyWeakMoment σ hσ 0) :=
    fun μ ↦ (hasDerivAt_cauchyWeakMoment_zero σ hσ μ).differentiableAt
  have hdiff : Differentiable ℝ (cauchyNormalizedWeakMoment σ hσ) := fun μ ↦
    (hdiff1 μ).div (hdiff0 μ) (cauchyWeakMoment_zero_pos σ hσ μ).ne'
  have hderiv_eq : deriv (cauchyNormalizedWeakMoment σ hσ) = fun μ ↦
      (deriv (cauchyWeakMoment σ hσ 1) μ * cauchyWeakMoment σ hσ 0 μ -
        cauchyWeakMoment σ hσ 1 μ * deriv (cauchyWeakMoment σ hσ 0) μ) /
        (cauchyWeakMoment σ hσ 0 μ) ^ 2 := by
    ext μ
    have h1 := (hdiff1 μ).hasDerivAt
    have h0 := (hdiff0 μ).hasDerivAt
    exact (h1.div h0 (cauchyWeakMoment_zero_pos σ hσ μ).ne').deriv
  have hcont : Continuous (deriv (cauchyNormalizedWeakMoment σ hσ)) := by
    rw [hderiv_eq]
    refine Continuous.div ?_ ((hdiff0.continuous).pow 2) fun μ ↦
      pow_ne_zero 2 (cauchyWeakMoment_zero_pos σ hσ μ).ne'
    exact ((continuous_deriv_cauchyWeakMoment_one σ hσ).mul hdiff0.continuous).sub
      (hdiff1.continuous.mul (continuous_deriv_cauchyWeakMoment_zero σ hσ))
  exact exists_strictMonoOn_Ioo_neg_self hdiff hcont
    (deriv_cauchyNormalizedWeakMoment_zero_pos σ hσ)

/-! ### 4. Guarded Influence Function, GES, Asymptotic Variance, and Contamination (§5.1, §6.1) -/

/-- `B`-robustness of the Cauchy location weak moment estimator at `μ = 0` for every `σ > 0`,
non-vacuously guarded via `deriv_cauchyWeakMoment_one_zero_ne_zero`. -/
theorem isBRobust_cauchyLocation_zero (σ : ℝ) (hσ : 0 < σ) :
    IsBRobust (weakMomentInfluenceFun (gaussianKernel σ hσ) 1 (cauchyWeakMoment σ hσ 1) 0) :=
  isBRobust_weakMomentInfluenceFun (gaussianKernel σ hσ) 1 (cauchyWeakMoment σ hσ 1) 0
    (deriv_cauchyWeakMoment_one_zero_ne_zero σ hσ)

/-- **Gross Error Sensitivity of the Cauchy location weak moment estimator at `μ = 0`**
(Section 5.1, displayed equation lines 845–847):
`GES = (σ / √e) / |∂_μ {}^{(φ)}m_1(0; σ)|`, non-vacuously guarded by the strictly positive slope
`deriv_cauchyWeakMoment_one_zero_ne_zero`. -/
theorem grossErrorSensitivity_cauchyLocation_zero (σ : ℝ) (hσ : 0 < σ) :
    grossErrorSensitivity
        (weakMomentInfluenceFun (gaussianKernel σ hσ) 1 (cauchyWeakMoment σ hσ 1) 0) =
      (σ / √(Real.exp 1)) / |deriv (cauchyWeakMoment σ hσ 1) 0| := by
  rw [grossErrorSensitivity_gaussianKernel_one_eq hσ (cauchyWeakMoment σ hσ 1) 0
    (deriv_cauchyWeakMoment_one_zero_ne_zero σ hσ), cauchyWeakMoment_one_zero, abs_zero, add_zero]

/-- The asymptotic variance `V(μ; σ) = S(μ; σ) / (∂_μ {}^{(φ)}m_1(μ; σ))²` of the Cauchy weak
moment location estimator (Section 5.1, lines 850–852). -/
def cauchyWeakAsympVar (σ : ℝ) (hσ : 0 < σ) (μ : ℝ) : ℝ :=
  (weakMoment (cauchyMeasure μ 1) (schwartzSq (gaussianKernel σ hσ)) 2 -
      (cauchyWeakMoment σ hσ 1 μ) ^ 2) /
    (deriv (cauchyWeakMoment σ hσ 1) μ) ^ 2

theorem cauchyWeakAsympVar_def (σ : ℝ) (hσ : 0 < σ) (μ : ℝ) :
    cauchyWeakAsympVar σ hσ μ =
      (weakMoment (cauchyMeasure μ 1) (schwartzSq (gaussianKernel σ hσ)) 2 -
          (cauchyWeakMoment σ hσ 1 μ) ^ 2) /
        (deriv (cauchyWeakMoment σ hσ 1) μ) ^ 2 := by
  rfl

/-- Exact equality between the `L²` norm squared of the influence function at `μ = 0` and
`cauchyWeakAsympVar σ hσ 0`. -/
theorem integral_sq_weakMomentInfluenceFun_cauchyLocation_zero (σ : ℝ) (hσ : 0 < σ) :
    ∫ x, (weakMomentInfluenceFun (gaussianKernel σ hσ) 1 (cauchyWeakMoment σ hσ 1) 0 x) ^ 2
        ∂cauchyMeasure 0 1 =
      cauchyWeakAsympVar σ hσ 0 := by
  simpa only [cauchyWeakAsympVar_def, cauchyWeakMoment_def, mul_one] using
    integral_sq_weakMomentInfluenceFun_eq (cauchyMeasure 0 1) (gaussianKernel σ hσ) 1
      (cauchyWeakMoment σ hσ 1) 0 rfl (deriv_cauchyWeakMoment_one_zero_ne_zero σ hσ)

/-- Strict positivity of the Cauchy weak-moment asymptotic variance at `μ = 0` for every `σ > 0`. -/
theorem cauchyWeakAsympVar_zero_pos (σ : ℝ) (hσ : 0 < σ) :
    0 < cauchyWeakAsympVar σ hσ 0 := by
  rw [cauchyWeakAsympVar_def, cauchyWeakMoment_one_zero, sq, mul_zero, sub_zero]
  refine div_pos ?_ (sq_pos_of_pos (deriv_cauchyWeakMoment_one_zero_pos σ hσ))
  rw [weakMoment_def, TauCeti.Probability.integral_cauchyMeasure_eq 0 one_ne_zero]
  have h_eq : (fun x : ℝ ↦ cauchyPDFReal 0 1 x • (x ^ 2 * schwartzSq (gaussianKernel σ hσ) x)) =
      fun x : ℝ ↦ x ^ 2 * (gaussianKernelFun σ x) ^ 2 * cauchyPDFReal 0 1 x := by
    ext x
    simp only [smul_eq_mul, schwartzSq_apply, gaussianKernel_apply]
    ring
  rw [h_eq]
  have hcont : Continuous
      (fun x : ℝ ↦ x ^ 2 * (gaussianKernelFun σ x) ^ 2 * cauchyPDFReal 0 1 x) :=
    ((continuous_pow 2).mul ((continuous_gaussianKernelFun σ).pow 2)).mul
      continuous_cauchyPDFReal_zero_one
  have hint : Integrable (fun x : ℝ ↦ x ^ 2 * (gaussianKernelFun σ x) ^ 2 * cauchyPDFReal 0 1 x)
      volume := by
    have h1 := integrable_pow_mul_schwartz (cauchyMeasure 0 1) (schwartzSq (gaussianKernel σ hσ)) 2
    rw [TauCeti.Probability.integrable_cauchyMeasure_iff 0 one_ne_zero] at h1
    simpa only [h_eq] using h1
  refine integral_pos_of_integrable_nonneg_ne_zero hcont hint
    (fun x ↦ mul_nonneg (mul_nonneg (sq_nonneg x) (sq_nonneg _))
      (cauchyPDF_pos 0 one_ne_zero x).le) (x := 1) ?_
  have hpos : 0 < (1 : ℝ) ^ 2 * (gaussianKernelFun σ 1) ^ 2 * cauchyPDFReal 0 1 1 :=
    mul_pos (mul_pos (by norm_num) (sq_pos_of_pos (gaussianKernelFun_pos σ 1)))
      (cauchyPDF_pos 0 one_ne_zero 1)
  exact hpos.ne'

/-- Asymmetric contaminated Cauchy location model
`(1 - ε) Cauchy(μ, 1) + ε Cauchy(μ + δ, 1)` (Section 6.1, lines 1139–1142). -/
def cauchyContaminatedMeasure (ε μ δ : ℝ) : Measure ℝ :=
  ENNReal.ofReal (1 - ε) • cauchyMeasure μ 1 + ENNReal.ofReal ε • cauchyMeasure (μ + δ) 1

theorem cauchyContaminatedMeasure_def (ε μ δ : ℝ) :
    cauchyContaminatedMeasure ε μ δ =
      ENNReal.ofReal (1 - ε) • cauchyMeasure μ 1 + ENNReal.ofReal ε • cauchyMeasure (μ + δ) 1 := by
  rfl

/-- For `ε ∈ [0, 1]`, `cauchyContaminatedMeasure ε μ δ` is a probability measure. -/
theorem isProbabilityMeasure_cauchyContaminatedMeasure {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    (μ δ : ℝ) :
    IsProbabilityMeasure (cauchyContaminatedMeasure ε μ δ) := by
  refine ⟨?_⟩
  simp only [cauchyContaminatedMeasure, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply,
    Pi.smul_apply, smul_eq_mul, measure_univ, mul_one]
  rw [← ENNReal.ofReal_add (sub_nonneg.mpr hε1) hε0, sub_add_cancel, ENNReal.ofReal_one]

/-- Exact mixture formula for the weak moments of `cauchyContaminatedMeasure ε μ δ`. -/
theorem weakMoment_cauchyContaminatedMeasure (σ : ℝ) (hσ : 0 < σ) (j : ℕ) {ε : ℝ}
    (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (μ δ : ℝ) :
    weakMoment (cauchyContaminatedMeasure ε μ δ) (gaussianKernel σ hσ) j =
      (1 - ε) * cauchyWeakMoment σ hσ j μ + ε * cauchyWeakMoment σ hσ j (μ + δ) := by
  have hfin1 : IsFiniteMeasure (ENNReal.ofReal (1 - ε) • cauchyMeasure μ 1) := by
    refine ⟨?_⟩
    simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, measure_univ, mul_one]
    exact ENNReal.ofReal_lt_top
  have hfin2 : IsFiniteMeasure (ENNReal.ofReal ε • cauchyMeasure (μ + δ) 1) := by
    refine ⟨?_⟩
    simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, measure_univ, mul_one]
    exact ENNReal.ofReal_lt_top
  have hint1 : Integrable (fun x : ℝ ↦ x ^ j * gaussianKernel σ hσ x)
      (ENNReal.ofReal (1 - ε) • cauchyMeasure μ 1) :=
    integrable_pow_mul_schwartz _ (gaussianKernel σ hσ) j
  have hint2 : Integrable (fun x : ℝ ↦ x ^ j * gaussianKernel σ hσ x)
      (ENNReal.ofReal ε • cauchyMeasure (μ + δ) 1) :=
    integrable_pow_mul_schwartz _ (gaussianKernel σ hσ) j
  rw [weakMoment_def, cauchyContaminatedMeasure, integral_add_measure hint1 hint2,
    integral_smul_measure, integral_smul_measure, ENNReal.toReal_ofReal (sub_nonneg.mpr hε1),
    ENNReal.toReal_ofReal hε0, smul_eq_mul, smul_eq_mul, cauchyWeakMoment_def,
    cauchyWeakMoment_def, weakMoment_def, weakMoment_def]

/-- Uniform bound `|{}^{(φ)}m_1(P_{ε,μ,δ}; σ)| ≤ σ / √e` on the weak first moment of the
contaminated Cauchy model, independent of the contamination shift `δ`. -/
theorem abs_weakMoment_cauchyContaminatedMeasure_one_le (σ : ℝ) (hσ : 0 < σ) {ε : ℝ}
    (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (μ δ : ℝ) :
    |weakMoment (cauchyContaminatedMeasure ε μ δ) (gaussianKernel σ hσ) 1| ≤
      σ / √(Real.exp 1) := by
  have : IsProbabilityMeasure (cauchyContaminatedMeasure ε μ δ) :=
    isProbabilityMeasure_cauchyContaminatedMeasure hε0 hε1 μ δ
  rw [weakMoment_def]
  calc |∫ x, x ^ 1 * gaussianKernel σ hσ x ∂cauchyContaminatedMeasure ε μ δ|
      ≤ ∫ x, |x ^ 1 * gaussianKernel σ hσ x| ∂cauchyContaminatedMeasure ε μ δ := by
        simpa only [Real.norm_eq_abs] using
          norm_integral_le_integral_norm (fun x : ℝ ↦ x ^ 1 * gaussianKernel σ hσ x)
    _ ≤ ∫ _ : ℝ, (σ / √(Real.exp 1)) ∂cauchyContaminatedMeasure ε μ δ := by
        refine integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ abs_nonneg _)
          (integrable_const _) (Eventually.of_forall fun x ↦ ?_)
        simpa only [pow_one, gaussianKernel_apply] using abs_mul_gaussianKernelFun_le hσ x
    _ = σ / √(Real.exp 1) := by
        rw [integral_const, probReal_univ, one_smul]

/-! ### 5. Student $t_3$ Location–Scale Model on `studentTMeasure 3` (§5.2 & §6.2) -/

/-- The Student `t_3` location–scale probability law defined as the affine pushforward of the
canonical `TauCeti.Probability.studentTMeasure 3` by `z ↦ μ + s * z`. -/
def studentT3LocationScaleMeasure (μ s : ℝ) : Measure ℝ :=
  (TauCeti.Probability.studentTMeasure 3).map (fun z : ℝ ↦ μ + s * z)

theorem studentT3LocationScaleMeasure_def (μ s : ℝ) :
    studentT3LocationScaleMeasure μ s =
      (TauCeti.Probability.studentTMeasure 3).map (fun z : ℝ ↦ μ + s * z) := by
  rfl

/-- `studentT3LocationScaleMeasure μ s` is a probability measure for all `μ, s : ℝ`. -/
theorem isProbabilityMeasure_studentT3LocationScaleMeasure (μ s : ℝ) :
    IsProbabilityMeasure (studentT3LocationScaleMeasure μ s) := by
  have hprob : IsProbabilityMeasure (TauCeti.Probability.studentTMeasure 3) :=
    TauCeti.Probability.isProbabilityMeasure_studentTMeasure (by norm_num)
  rw [studentT3LocationScaleMeasure_def]
  exact (Measure.isProbabilityMeasure_map_iff
    (by fun_prop : Measurable fun z : ℝ ↦ μ + s * z).aemeasurable).mpr hprob

/-- The Student `t_3` location–scale density
`f(x; μ, s) = 2 / (π √3 s) * (1 + (x - μ)² / (3 s²)) ^ (-2)` (Section 5.2, line 860). -/
def studentT3Density (μ s x : ℝ) : ℝ :=
  2 / (Real.pi * √3 * s) * (1 + (x - μ) ^ 2 / (3 * s ^ 2)) ^ (-2 : ℤ)

theorem studentT3Density_def (μ s x : ℝ) :
    studentT3Density μ s x =
      2 / (Real.pi * √3 * s) * (1 + (x - μ) ^ 2 / (3 * s ^ 2)) ^ (-2 : ℤ) := by
  rfl

@[simp, grind =]
theorem studentT3Density_apply (μ s x : ℝ) :
    studentT3Density μ s x =
      2 / (Real.pi * √3 * s) * (1 + (x - μ) ^ 2 / (3 * s ^ 2)) ^ (-2 : ℤ) := by
  rfl

/-- For `s > 0`, the Student `t_3` location–scale density is strictly positive everywhere on `ℝ`. -/
theorem studentT3Density_pos (μ : ℝ) {s : ℝ} (hs : 0 < s) (x : ℝ) :
    0 < studentT3Density μ s x := by
  rw [studentT3Density_def]
  positivity

theorem studentT3Density_nonneg (μ : ℝ) {s : ℝ} (hs : 0 < s) (x : ℝ) :
    0 ≤ studentT3Density μ s x :=
  (studentT3Density_pos μ hs x).le

/-- Symmetry of the Student `t_3` location–scale density around `μ`. -/
theorem studentT3Density_sub_eq (μ s y : ℝ) :
    studentT3Density μ s (μ - y) = studentT3Density μ s (μ + y) := by
  simp only [studentT3Density_def]
  congr 3; ring

@[fun_prop]
theorem continuous_studentT3Density (μ : ℝ) {s : ℝ} (hs : 0 < s) :
    Continuous (studentT3Density μ s) := by
  have h_eq : studentT3Density μ s =
      fun x : ℝ ↦ 2 / (Real.pi * √3 * s) * (1 + (x - μ) ^ 2 / (3 * s ^ 2)) ^ (-2 : ℤ) := rfl
  rw [h_eq]
  refine continuous_const.mul (Continuous.zpow₀ ?_ (-2) fun x ↦ Or.inl (by positivity))
  fun_prop (disch := positivity)

/-- Closed-form bridge between `TauCeti.Probability.studentTPDFReal 3` and the standard `t_3`
density `2 / (π √3) * (1 + z² / 3) ^ (-2)`. -/
theorem studentTPDFReal_three_eq (z : ℝ) :
    TauCeti.Probability.studentTPDFReal 3 z = 2 / (Real.pi * √3) * (1 + z ^ 2 / 3) ^ (-2 : ℤ) := by
  rw [TauCeti.Probability.studentTPDFReal_of_pos (by norm_num : (0 : ℝ) < 3)]
  have hG2 : Real.Gamma ((3 + 1) / 2 : ℝ) = 1 := by
    rw [show ((3 + 1) / 2 : ℝ) = ((1 : ℕ) : ℝ) + 1 by norm_num, Real.Gamma_nat_eq_factorial]
    norm_num
  have hG32 : Real.Gamma (3 / 2 : ℝ) = (1 / 2 : ℝ) * √Real.pi := by
    have h1 : (3 / 2 : ℝ) = (1 / 2 : ℝ) + 1 := by norm_num
    rw [h1, Real.Gamma_add_one (by norm_num : (1 / 2 : ℝ) ≠ 0), Real.Gamma_one_half_eq]
  have hexp : -(((3 + 1) / 2 : ℝ)) = ((-2 : ℤ) : ℝ) := by norm_num
  rw [hG2, hG32, hexp, Real.rpow_intCast]
  congr 1
  rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 3)]
  have hpi_sq : √Real.pi * √Real.pi = Real.pi := Real.mul_self_sqrt Real.pi_pos.le
  have h3 : √(3 : ℝ) ≠ 0 := by positivity
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have hsqrtpi : √Real.pi ≠ 0 := by positivity
  field_simp
  nlinarith [hpi_sq]

/-- For `s > 0`, `studentT3LocationScaleMeasure μ s` has Lebesgue density `studentT3Density μ s`. -/
theorem studentT3LocationScaleMeasure_eq_withDensity (μ : ℝ) {s : ℝ} (hs : 0 < s) :
    studentT3LocationScaleMeasure μ s =
      volume.withDensity (fun x : ℝ ↦ ENNReal.ofReal (studentT3Density μ s x)) := by
  rw [studentT3LocationScaleMeasure_def, TauCeti.Probability.studentTMeasure_def,
    TauCeti.Probability.map_affine_withDensity_volume _ hs.ne']
  congr 1; ext x
  rw [TauCeti.Probability.affineDensity_apply, abs_of_pos hs,
    TauCeti.Probability.studentTPDF_eq_ofReal, ← ENNReal.ofReal_mul (inv_nonneg.mpr hs.le),
    studentTPDFReal_three_eq, studentT3Density_def]
  congr 1
  have h1 : ((x - μ) / s) ^ 2 / 3 = (x - μ) ^ 2 / (3 * s ^ 2) := by
    have hs0 : s ≠ 0 := hs.ne'
    field_simp
  rw [h1]
  have hs0 : s ≠ 0 := hs.ne'
  have h3 : √(3 : ℝ) ≠ 0 := by positivity
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp

/-- Density normalization `∫ studentT3Density μ s x dx = 1` for every `μ : ℝ` and `s > 0`. -/
theorem integral_studentT3Density (μ : ℝ) {s : ℝ} (hs : 0 < s) :
    ∫ x : ℝ, studentT3Density μ s x = 1 := by
  have hprob : IsProbabilityMeasure (studentT3LocationScaleMeasure μ s) :=
    isProbabilityMeasure_studentT3LocationScaleMeasure μ s
  have h1 : ∫ _ : ℝ, (1 : ℝ) ∂studentT3LocationScaleMeasure μ s = 1 := by
    rw [integral_const, probReal_univ, one_smul]
  rw [← h1, studentT3LocationScaleMeasure_eq_withDensity μ hs,
    integral_withDensity_eq_integral_toReal_smul₀
      (continuous_studentT3Density μ hs).aemeasurable.ennreal_ofReal
      (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  dsimp only
  rw [ENNReal.toReal_ofReal (studentT3Density_nonneg μ hs x), smul_eq_mul, mul_one]

/-- Existence of the classical first moment of the Student `t_3` location–scale law. -/
theorem integrable_id_studentT3LocationScaleMeasure (μ s : ℝ) :
    Integrable id (studentT3LocationScaleMeasure μ s) := by
  have hprob3 : IsProbabilityMeasure (TauCeti.Probability.studentTMeasure 3) :=
    TauCeti.Probability.isProbabilityMeasure_studentTMeasure (by norm_num)
  have hint3 : Integrable id (TauCeti.Probability.studentTMeasure 3) :=
    (TauCeti.Probability.integrable_id_studentTMeasure_iff (by norm_num)).mpr (by norm_num)
  rw [studentT3LocationScaleMeasure_def,
    integrable_map_measure aestronglyMeasurable_id
      (by fun_prop : Measurable fun z : ℝ ↦ μ + s * z).aemeasurable]
  exact (integrable_const μ).add (hint3.const_mul s)

/-- Classical mean of the Student `t_3` location–scale law: `𝔼[X] = μ`. -/
theorem integral_id_studentT3LocationScaleMeasure (μ s : ℝ) :
    ∫ x : ℝ, x ∂studentT3LocationScaleMeasure μ s = μ := by
  have hprob3 : IsProbabilityMeasure (TauCeti.Probability.studentTMeasure 3) :=
    TauCeti.Probability.isProbabilityMeasure_studentTMeasure (by norm_num)
  have hint3 : Integrable id (TauCeti.Probability.studentTMeasure 3) :=
    (TauCeti.Probability.integrable_id_studentTMeasure_iff (by norm_num)).mpr (by norm_num)
  rw [studentT3LocationScaleMeasure_def, TauCeti.Probability.integral_id_map_affine hint3,
    TauCeti.Probability.integral_id_studentTMeasure, mul_zero, add_zero]

/-- Existence of the classical second moment of the Student `t_3` location–scale law. -/
theorem integrable_sq_studentT3LocationScaleMeasure (μ s : ℝ) :
    Integrable (fun x : ℝ ↦ x ^ 2) (studentT3LocationScaleMeasure μ s) := by
  have hprob3 : IsProbabilityMeasure (TauCeti.Probability.studentTMeasure 3) :=
    TauCeti.Probability.isProbabilityMeasure_studentTMeasure (by norm_num)
  have hint1 : Integrable id (TauCeti.Probability.studentTMeasure 3) :=
    (TauCeti.Probability.integrable_id_studentTMeasure_iff (by norm_num)).mpr (by norm_num)
  have hint2 : Integrable (fun z : ℝ ↦ z ^ 2) (TauCeti.Probability.studentTMeasure 3) :=
    (TauCeti.Probability.integrable_sq_studentTMeasure_iff (by norm_num)).mpr (by norm_num)
  rw [studentT3LocationScaleMeasure_def,
    integrable_map_measure (continuous_pow 2).aestronglyMeasurable
      (by fun_prop : Measurable fun z : ℝ ↦ μ + s * z).aemeasurable]
  change Integrable (fun z : ℝ ↦ (μ + s * z) ^ 2) (TauCeti.Probability.studentTMeasure 3)
  have h_eq : (fun z : ℝ ↦ (μ + s * z) ^ 2) =
      fun z : ℝ ↦ μ ^ 2 + (2 * μ * s) * id z + s ^ 2 * z ^ 2 := by
    ext z; simp only [id_eq]; ring
  rw [h_eq]
  exact ((integrable_const (μ ^ 2)).add (hint1.const_mul (2 * μ * s))).add (hint2.const_mul (s ^ 2))

/-- Classical variance of the Student `t_3` location–scale law: `Var[X] = 3 s²`. -/
theorem variance_id_studentT3LocationScaleMeasure (μ s : ℝ) :
    Var[id; studentT3LocationScaleMeasure μ s] = 3 * s ^ 2 := by
  have hprob3 : IsProbabilityMeasure (TauCeti.Probability.studentTMeasure 3) :=
    TauCeti.Probability.isProbabilityMeasure_studentTMeasure (by norm_num)
  rw [studentT3LocationScaleMeasure_def, TauCeti.Probability.variance_id_map_affine,
    TauCeti.Probability.variance_id_studentTMeasure (by norm_num : (2 : ℝ) < 3)]
  ring

/-- Divergence of all classical moments of order `q ≥ 3` for the non-degenerate Student `t_3`
location–scale law (Section 5.2, line 861). -/
theorem not_integrable_pow_studentT3LocationScaleMeasure (μ : ℝ) {s : ℝ} (hs : s ≠ 0)
    {q : ℕ} (hq : 3 ≤ q) :
    ¬ Integrable (fun x : ℝ ↦ x ^ q) (studentT3LocationScaleMeasure μ s) := by
  have hprob3 : IsProbabilityMeasure (TauCeti.Probability.studentTMeasure 3) :=
    TauCeti.Probability.isProbabilityMeasure_studentTMeasure (by norm_num)
  intro hint
  have hmem : MemLp id (q : ℝ≥0∞) (studentT3LocationScaleMeasure μ s) := by
    have hq_ne : (q : ℝ≥0∞) ≠ 0 := by
      exact_mod_cast (by omega : q ≠ 0)
    have hq_top : (q : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top q
    rw [MemLp, eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top hq_ne hq_top aestronglyMeasurable_id]
    have h_eq : (fun x : ℝ ↦ ‖id x‖ₑ ^ (q : ℝ≥0∞).toReal) = fun x : ℝ ↦ ‖x ^ q‖ₑ := by
      ext x
      rw [id_eq, ENNReal.toReal_natCast, ENNReal.rpow_natCast, eNorm_pow]
    rw [h_eq]
    exact hint.hasFiniteIntegral
  rw [studentT3LocationScaleMeasure_def, TauCeti.Probability.memLp_id_map_affine_iff hs,
    TauCeti.Probability.memLp_id_natCast_studentTMeasure_iff (by norm_num : (0 : ℝ) < 3) q] at hmem
  have hq3 : (3 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  linarith

/-! ### 6. Student $t_3$ Weak Moments and Two-Moment GMM Influence Function (§5.2) -/

/-- Unconditional existence of every Gaussian weak moment of `studentT3LocationScaleMeasure μ s`. -/
theorem integrable_pow_mul_gaussianKernel_studentT3LocationScaleMeasure (σ : ℝ) (hσ : 0 < σ)
    (j : ℕ) (μ s : ℝ) :
    Integrable (fun x : ℝ ↦ x ^ j * gaussianKernel σ hσ x)
      (studentT3LocationScaleMeasure μ s) := by
  have : IsProbabilityMeasure (studentT3LocationScaleMeasure μ s) :=
    isProbabilityMeasure_studentT3LocationScaleMeasure μ s
  exact integrable_pow_mul_schwartz (studentT3LocationScaleMeasure μ s) (gaussianKernel σ hσ) j

/-- The two weak moment orders `j ∈ {1, 2}` used to estimate `(μ, s)` in the Student `t_3`
location–scale model (Section 5.2, line 863). -/
def studentT3MomentOrders : Fin 2 → ℕ := ![1, 2]

theorem studentT3MomentOrders_def : studentT3MomentOrders = ![1, 2] := by
  rfl

@[simp, grind =]
theorem studentT3MomentOrders_zero : studentT3MomentOrders 0 = 1 := by
  rfl

@[simp, grind =]
theorem studentT3MomentOrders_one : studentT3MomentOrders 1 = 2 := by
  rfl

/-- The theoretical weak moment pair `({}^{(φ)}m_1(μ, s; σ), {}^{(φ)}m_2(μ, s; σ))` of the Student
`t_3` location–scale model (Section 5.2, lines 863–872). -/
def studentT3WeakMoments (σ : ℝ) (hσ : 0 < σ) (μ s : ℝ) : Fin 2 → ℝ :=
  fun k ↦ weakMoment (studentT3LocationScaleMeasure μ s) (gaussianKernel σ hσ)
    (studentT3MomentOrders k)

theorem studentT3WeakMoments_def (σ : ℝ) (hσ : 0 < σ) (μ s : ℝ) (k : Fin 2) :
    studentT3WeakMoments σ hσ μ s k =
      weakMoment (studentT3LocationScaleMeasure μ s) (gaussianKernel σ hσ)
        (studentT3MomentOrders k) := by
  rfl

/-- Bridge from `studentT3WeakMoments` to `densityWeakMoment (studentT3Density μ s)` for `s > 0`. -/
theorem studentT3WeakMoments_eq_densityWeakMoment (σ : ℝ) (hσ : 0 < σ) (μ : ℝ) {s : ℝ}
    (hs : 0 < s) (k : Fin 2) :
    studentT3WeakMoments σ hσ μ s k =
      densityWeakMoment (studentT3Density μ s) (gaussianKernel σ hσ) (studentT3MomentOrders k) := by
  rw [studentT3WeakMoments_def, studentT3LocationScaleMeasure_eq_withDensity μ hs]
  exact weakMoment_withDensity_eq_densityWeakMoment (continuous_studentT3Density μ hs).aemeasurable
    (Eventually.of_forall (studentT3Density_nonneg μ hs)) (gaussianKernel σ hσ)
    (studentT3MomentOrders k)

/-- The 2-dimensional weak GMM score vector
`(x φ_σ(x) - {}^{(φ)}m_1(μ, s; σ), x² φ_σ(x) - {}^{(φ)}m_2(μ, s; σ))ᵀ` for the Student `t_3`
location–scale model (Section 5.2, lines 869–872). -/
def studentT3GmmScore (σ : ℝ) (hσ : 0 < σ) (μ s x : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  weakGmmScore (gaussianKernel σ hσ) studentT3MomentOrders (studentT3WeakMoments σ hσ μ s) x

theorem studentT3GmmScore_def (σ : ℝ) (hσ : 0 < σ) (μ s x : ℝ) :
    studentT3GmmScore σ hσ μ s x =
      weakGmmScore (gaussianKernel σ hσ) studentT3MomentOrders
        (studentT3WeakMoments σ hσ μ s) x := by
  rfl

@[simp, grind =]
theorem studentT3GmmScore_apply (σ : ℝ) (hσ : 0 < σ) (μ s x : ℝ) (k : Fin 2) :
    studentT3GmmScore σ hσ μ s x k =
      x ^ studentT3MomentOrders k * gaussianKernel σ hσ x - studentT3WeakMoments σ hσ μ s k := by
  rfl

/-- The 2-dimensional weak GMM influence function
`IF(x; (μ̂, ŝ), f(·; μ, s)) = (Jᵀ W J)⁻¹ Jᵀ W (x φ_σ(x) - m₁, x² φ_σ(x) - m₂)ᵀ`
for the Student `t_3` location–scale model with positive-sign Jacobian `J = ∂m / ∂(μ, s)`
(Section 5.2, lines 865–877, consistent with Repaired Proposition 4.4 in `Robustness.lean`). -/
def studentT3GmmInfluenceFun (J W : Matrix (Fin 2) (Fin 2) ℝ) (σ : ℝ) (hσ : 0 < σ)
    (μ s x : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  weakGmmInfluenceFun J W (gaussianKernel σ hσ) studentT3MomentOrders
    (studentT3WeakMoments σ hσ μ s) x

theorem studentT3GmmInfluenceFun_def (J W : Matrix (Fin 2) (Fin 2) ℝ) (σ : ℝ) (hσ : 0 < σ)
    (μ s x : ℝ) :
    studentT3GmmInfluenceFun J W σ hσ μ s x =
      weakGmmInfluenceFun J W (gaussianKernel σ hσ) studentT3MomentOrders
        (studentT3WeakMoments σ hσ μ s) x := by
  rfl

@[simp, grind =]
theorem studentT3GmmInfluenceFun_apply (J W : Matrix (Fin 2) (Fin 2) ℝ) (σ : ℝ) (hσ : 0 < σ)
    (μ s x : ℝ) (i : Fin 2) :
    studentT3GmmInfluenceFun J W σ hσ μ s x i =
      (((Jᵀ * W * J)⁻¹ * Jᵀ * W).mulVec (WithLp.ofLp (studentT3GmmScore σ hσ μ s x))) i := by
  rfl

/-- Guarded Hampel `B`-robustness of the Student `t_3` location–scale weak GMM influence function
under positive-definite weighting `W` and locally identifiable Jacobian `J` (Section 5.2,
lines 874–876). -/
theorem isBRobust_studentT3GmmInfluenceFun {J W : Matrix (Fin 2) (Fin 2) ℝ}
    (hW : W.PosDef) (hJ : IsLocallyIdentifiableJacobian J) (σ : ℝ) (hσ : 0 < σ) (μ s : ℝ) :
    IsBRobust (studentT3GmmInfluenceFun J W σ hσ μ s) :=
  isBRobust_weakGmmInfluenceFun hW hJ (gaussianKernel σ hσ) studentT3MomentOrders
    (studentT3WeakMoments σ hσ μ s)

/-- Guarded finite gross error sensitivity bound for the Student `t_3` location–scale weak GMM
influence function under positive-definite `W` and locally identifiable `J`. -/
theorem grossErrorSensitivity_studentT3GmmInfluenceFun_le {J W : Matrix (Fin 2) (Fin 2) ℝ}
    (hW : W.PosDef) (hJ : IsLocallyIdentifiableJacobian J) (σ : ℝ) (hσ : 0 < σ) (μ s : ℝ) :
    grossErrorSensitivity (studentT3GmmInfluenceFun J W σ hσ μ s) ≤
      weakGmmInfluenceFunBound J W (gaussianKernel σ hσ) studentT3MomentOrders
        (studentT3WeakMoments σ hσ μ s) :=
  grossErrorSensitivity_weakGmmInfluenceFun_le hW hJ (gaussianKernel σ hσ) studentT3MomentOrders
    (studentT3WeakMoments σ hσ μ s)

/-- Redescent of the data-dependent component `(x φ_σ(x), x² φ_σ(x))` of the Student `t_3` weak GMM
score at infinity (Section 5.2, lines 876–877). -/
theorem tendsto_studentT3GmmScore_add_moments_cocompact (σ : ℝ) (hσ : 0 < σ) (μ s : ℝ) :
    Tendsto
      (fun x : ℝ ↦ studentT3GmmScore σ hσ μ s x + WithLp.toLp 2 (studentT3WeakMoments σ hσ μ s))
      (cocompact ℝ) (𝓝 0) := by
  have h_eq : (fun x : ℝ ↦
      studentT3GmmScore σ hσ μ s x + WithLp.toLp 2 (studentT3WeakMoments σ hσ μ s)) =
      fun x : ℝ ↦ WithLp.toLp 2 fun k : Fin 2 ↦
        schwartzMonomial (studentT3MomentOrders k) (gaussianKernel σ hσ) x := by
    ext x k
    simp [studentT3GmmScore_apply, schwartzMonomial_apply]
  rw [h_eq]
  exact ((PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ)).tendsto 0).comp
    (tendsto_pi_nhds.mpr fun k ↦
      (schwartzMonomial (studentT3MomentOrders k) (gaussianKernel σ hσ)).tendsto_cocompact)

/-- Redescent of the Student `t_3` weak GMM influence function at infinity: as `|x| → ∞`,
`studentT3GmmInfluenceFun J W σ hσ μ s x → (Jᵀ W J)⁻¹ Jᵀ W (-m)`. -/
theorem tendsto_studentT3GmmInfluenceFun_cocompact (J W : Matrix (Fin 2) (Fin 2) ℝ)
    (σ : ℝ) (hσ : 0 < σ) (μ s : ℝ) :
    Tendsto (studentT3GmmInfluenceFun J W σ hσ μ s) (cocompact ℝ)
      (𝓝 (WithLp.toLp 2 (((Jᵀ * W * J)⁻¹ * Jᵀ * W).mulVec (-studentT3WeakMoments σ hσ μ s)))) :=
  tendsto_weakGmmInfluenceFun_cocompact J W (gaussianKernel σ hσ) studentT3MomentOrders
    (studentT3WeakMoments σ hσ μ s)

/-! ### 7. Concrete Non-Vacuity Witness (§5.1–§5.2 Parameters: `σ = 3`, `μ = 0`, `s = 1`) -/

private lemma posDef_one_fin_two : (1 : Matrix (Fin 2) (Fin 2) ℝ).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos (by simp [Matrix.IsHermitian]) fun x hx ↦ ?_
  have hne : x 0 ≠ 0 ∨ x 1 ≠ 0 := by
    by_contra h
    push Not at h
    exact hx (funext fun i ↦ by fin_cases i; exacts [h.1, h.2])
  simp only [star_trivial, Matrix.one_mulVec, dotProduct, Fin.sum_univ_two]
  rcases hne with h0 | h1
  · exact add_pos_of_pos_of_nonneg (mul_self_pos.mpr h0) (mul_self_nonneg _)
  · exact add_pos_of_nonneg_of_pos (mul_self_nonneg _) (mul_self_pos.mpr h1)

private lemma isLocallyIdentifiableJacobian_one_fin_two :
    IsLocallyIdentifiableJacobian (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  rw [isLocallyIdentifiableJacobian_iff]
  intro u v huv
  simpa only [Matrix.one_mulVec] using huv

/-- Concrete intended-domain non-vacuity witness at the paper's exact §5.1–§5.2 parameters
`σ = 3`, `μ = 0`, `s = 1`, jointly verifying strict positivity of the Cauchy slope and asymptotic
variance, Student `t_3` density normalization, classical variance `3`, third-moment divergence,
and guarded `B`-robustness of both estimators. -/
theorem nonvacuity_univariate_examples :
    let hσ : (0 : ℝ) < 3 := by norm_num
    0 < deriv (cauchyWeakMoment 3 hσ 1) 0 ∧
      0 < cauchyWeakAsympVar 3 hσ 0 ∧
      (∫ x : ℝ, studentT3Density 0 1 x = 1) ∧
      Var[id; studentT3LocationScaleMeasure 0 1] = 3 ∧
      ¬ Integrable (fun x : ℝ ↦ x ^ 3) (studentT3LocationScaleMeasure 0 1) ∧
      IsBRobust (weakMomentInfluenceFun (gaussianKernel 3 hσ) 1 (cauchyWeakMoment 3 hσ 1) 0) ∧
      IsBRobust (studentT3GmmInfluenceFun 1 1 3 hσ 0 1) := by
  intro hσ
  refine ⟨deriv_cauchyWeakMoment_one_zero_pos 3 hσ,
    cauchyWeakAsympVar_zero_pos 3 hσ,
    integral_studentT3Density 0 zero_lt_one,
    by simpa using variance_id_studentT3LocationScaleMeasure 0 1,
    not_integrable_pow_studentT3LocationScaleMeasure 0 one_ne_zero le_rfl,
    isBRobust_cauchyLocation_zero 3 hσ,
    isBRobust_studentT3GmmInfluenceFun posDef_one_fin_two
      isLocallyIdentifiableJacobian_one_fin_two 3 hσ 0 1⟩

end Papers.arxiv_2604_23619
