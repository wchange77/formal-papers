module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Austin R. Ellis-Mohr, Max Hartman, Lav R.
   Varshney, "Energy-Aware Routing to Large Reasoning Models", arXiv:2601.00823 (v2),
   https://arxiv.org/abs/2601.00823. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_00823.DriftedBrownianDeficit
public import PaperLib.Probability.FunctionalLimit.Donsker
public import PaperLib.Probability.GaussianTail.MillsRatio

import PaperLib.Probability.BrownianMotion.ParabolicDrift
import PaperLib.Probability.FunctionalLimit.PathFunctionals
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Layercake
import TauCeti.Probability.Distributions.Gaussian.Basic

/-!
# Closed-Form Expected Deficit and Scaling Regimes for Drifted Brownian Motion

This module formalizes Section 3.2–3.3 (`\label{thm:EDT_regimes}`, `\eqref{eq:EDT_regimes}`,
`\eqref{eq:critical_myopic}`, `\label{fig:fluctuation_deviation}`) and Appendix A
(`\eqref{eq:tail_identity}`, `\eqref{eq:EDT_integral_ab}`, `\eqref{eq:integ1}`,
`\eqref{eq:integ2}`, `\eqref{eq:EDT_closed_a}`, `\eqref{eq:EDT_closed_form}`) of Austin R.
Ellis-Mohr, Max Hartman, and Lav R. Varshney, *Energy-Aware Routing to Large Reasoning Models*
(`arXiv:2601.00823v2`).

## Main declarations

* `Papers.arxiv_2601_00823.integral_Ioi_gaussianQ_add`,
  `Papers.arxiv_2601_00823.integral_Ioi_exp_mul_stdNormalCDF_sub`, and
  `Papers.arxiv_2601_00823.integral_Ioi_stdNormalCDF_neg`: exact improper Gaussian tail integrals
  over $(0, \infty)$ proved via fundamental theorem of calculus on unbounded intervals.
* `Papers.arxiv_2601_00823.expectedDeficitClosedForm`,
  `Papers.arxiv_2601_00823.integrable_brownianDeficit`,
  `Papers.arxiv_2601_00823.integral_brownianDeficit_eq_integral_Ioi`, and
  `Papers.arxiv_2601_00823.integral_brownianDeficit_eq_closedForm`: layer-cake tail integral
  identity and exact closed-form expected deficit $\mathbb{E}[D_T]$ for any Brownian motion.
* `Papers.arxiv_2601_00823.tendsto_expectedDeficit_surplus`,
  `Papers.arxiv_2601_00823.tendsto_integral_brownianDeficit_surplus`,
  `Papers.arxiv_2601_00823.tendsto_expectedDeficit_sub_linear_deficit`,
  `Papers.arxiv_2601_00823.tendsto_integral_brownianDeficit_sub_linear_deficit`,
  `Papers.arxiv_2601_00823.tendsto_integral_brownianDeficit_div_atTop_of_neg`,
  `Papers.arxiv_2601_00823.integral_brownianDeficit_zero`,
  `Papers.arxiv_2601_00823.tendsto_expectedDeficitClosedForm_nhds_zero`, and
  `Papers.arxiv_2601_00823.expectedDeficit_regimes`: asymptotic scaling regimes and zero-drift
  continuity of $\mathbb{E}[D_T]$ across surplus ($\mu > 0$), deficit ($\mu < 0$), and critical
  ($\mu = 0$) drift regimes.
* `Papers.arxiv_2601_00823.relativeMeanVarianceRatio`,
  `Papers.arxiv_2601_00823.normalizedReserveDeviation`,
  `Papers.arxiv_2601_00823.normalizedReserveDeviation_zero`,
  `Papers.arxiv_2601_00823.normalizedReserveDeviation_neg`,
  `Papers.arxiv_2601_00823.normalizedReserveDeviation_eq_of_relativeMeanVarianceRatio_eq`,
  `Papers.arxiv_2601_00823.normalizedReserveDeviation_nonneg`,
  `Papers.arxiv_2601_00823.strictAntiOn_normalizedReserveDeviation_Ici`,
  `Papers.arxiv_2601_00823.normalizedReserveDeviation_lt_one_of_ne_zero`,
  `Papers.arxiv_2601_00823.tendsto_normalizedReserveDeviation_atTop`, and
  `Papers.arxiv_2601_00823.tendsto_normalizedReserveDeviation_atBot`: normalized fluctuation
  deviation from drift-only scaling as a function of the relative mean-variance ratio $\kappa$,
  including its peak value $1$ at criticality, even symmetry, sole dependence on $\kappa$,
  strict decrease in $|\kappa|$, non-negativity, and decay as $|\mu| \to \infty$.
* `Papers.arxiv_2601_00823.exists_deficit_regimes_witness`: concrete finite-$T$ witness across
  all three drift regimes on `gluedWienerProcess`.

## Source correspondence

* `general.tex` (`arXiv:2601.00823v2`, Sections 3.2–3.3):
  * `\label{thm:EDT_regimes}`, `\eqref{eq:EDT_regimes}`, `\eqref{eq:critical_myopic}`:
    `Papers.arxiv_2601_00823.expectedDeficit_regimes`,
    `Papers.arxiv_2601_00823.tendsto_integral_brownianDeficit_surplus`,
    `Papers.arxiv_2601_00823.tendsto_integral_brownianDeficit_sub_linear_deficit`,
    `Papers.arxiv_2601_00823.tendsto_integral_brownianDeficit_div_atTop_of_neg`,
    `Papers.arxiv_2601_00823.integral_brownianDeficit_zero`.
  * `\label{fig:fluctuation_deviation}`:
    `Papers.arxiv_2601_00823.relativeMeanVarianceRatio`,
    `Papers.arxiv_2601_00823.normalizedReserveDeviation`,
    `Papers.arxiv_2601_00823.normalizedReserveDeviation_zero`,
    `Papers.arxiv_2601_00823.normalizedReserveDeviation_neg`,
    `Papers.arxiv_2601_00823.normalizedReserveDeviation_eq_of_relativeMeanVarianceRatio_eq`,
    `Papers.arxiv_2601_00823.normalizedReserveDeviation_nonneg`,
    `Papers.arxiv_2601_00823.strictAntiOn_normalizedReserveDeviation_Ici`,
    `Papers.arxiv_2601_00823.normalizedReserveDeviation_lt_one_of_ne_zero`,
    `Papers.arxiv_2601_00823.tendsto_normalizedReserveDeviation_atTop`,
    `Papers.arxiv_2601_00823.tendsto_normalizedReserveDeviation_atBot`.
* `appendix.tex` (`arXiv:2601.00823v2`, Appendix A):
  * `\eqref{eq:tail_identity}`:
    `Papers.arxiv_2601_00823.integral_brownianDeficit_eq_integral_Ioi`.
  * `\eqref{eq:integ1}`, `\eqref{eq:integ2}`:
    `Papers.arxiv_2601_00823.integral_Ioi_gaussianQ_add`,
    `Papers.arxiv_2601_00823.integral_Ioi_exp_mul_stdNormalCDF_sub`.
  * `\eqref{eq:EDT_integral_ab}`, `\eqref{eq:EDT_closed_a}`, `\eqref{eq:EDT_closed_form}`, and
    zero-drift continuity:
    `Papers.arxiv_2601_00823.expectedDeficitClosedForm`,
    `Papers.arxiv_2601_00823.expectedDeficitClosedForm_eq_scaled`,
    `Papers.arxiv_2601_00823.integral_brownianDeficit_eq_closedForm`,
    `Papers.arxiv_2601_00823.tendsto_expectedDeficitClosedForm_nhds_zero`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2601_00823

open Filter MeasureTheory ProbabilityTheory Real Set TauCeti TauCeti.Probability
open scoped ENNReal NNReal Topology

/-! ### Standard normal identities and asymptotic decay -/

section GaussianTailIdentities

/-- Relation `stdNormalCDF u = 1 - ProbabilityTheory.gaussianQ u`. -/
theorem stdNormalCDF_eq_one_sub_gaussianQ (u : ℝ) :
    stdNormalCDF u = 1 - ProbabilityTheory.gaussianQ u := by
  rw [ProbabilityTheory.stdNormalCDF_def, ProbabilityTheory.gaussianQ_eq_one_sub_cdf]
  ring

/-- Relation `ProbabilityTheory.gaussianQ u = 1 - stdNormalCDF u`. -/
theorem gaussianQ_eq_one_sub_stdNormalCDF (u : ℝ) :
    ProbabilityTheory.gaussianQ u = 1 - stdNormalCDF u := by
  rw [ProbabilityTheory.stdNormalCDF_def, ProbabilityTheory.gaussianQ_eq_one_sub_cdf]

/-- Gaussian density exponential shift identity `exp (-2 * a * b) * φ (a - b) = φ (a + b)`. -/
theorem exp_mul_stdNormalPDF_sub (a b : ℝ) :
    Real.exp (-2 * a * b) * stdNormalPDF (a - b) = stdNormalPDF (a + b) := by
  rw [ProbabilityTheory.stdNormalPDF_eq, ProbabilityTheory.stdNormalPDF_eq]
  calc
    Real.exp (-2 * a * b) * ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(a - b) ^ 2 / 2))
      = (Real.sqrt (2 * Real.pi))⁻¹ *
          (Real.exp (-2 * a * b) * Real.exp (-(a - b) ^ 2 / 2)) := by ring
    _ = (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-2 * a * b + -(a - b) ^ 2 / 2) := by
        rw [← Real.exp_add]
    _ = (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(a + b) ^ 2 / 2) := by
        congr 2; ring

private lemma tendsto_half_sq_atTop : Tendsto (fun x : ℝ ↦ x ^ 2 / 2) atTop atTop :=
  (tendsto_pow_atTop two_ne_zero).atTop_div_const zero_lt_two

private lemma tendsto_sq_mul_exp_neg_sq_div_two :
    Tendsto (fun x : ℝ ↦ x ^ 2 * Real.exp (-x ^ 2 / 2)) atTop (𝓝 0) := by
  have h1 : Tendsto (fun x : ℝ ↦ (x ^ 2 / 2) ^ 2 * Real.exp (-(x ^ 2 / 2))) atTop (𝓝 0) :=
    (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 2).comp tendsto_half_sq_atTop
  have h2 : Tendsto (fun x : ℝ ↦ Real.exp (-(x ^ 2 / 2))) atTop (𝓝 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp tendsto_half_sq_atTop
  have hsum : Tendsto
      (fun x : ℝ ↦ 4 * ((x ^ 2 / 2) ^ 2 * Real.exp (-(x ^ 2 / 2))) + Real.exp (-(x ^ 2 / 2)))
      atTop (𝓝 0) := by
    have h4 := h1.const_mul 4
    rw [mul_zero] at h4
    have h := h4.add h2
    rwa [add_zero] at h
  refine squeeze_zero (fun x ↦ by positivity) (fun x ↦ ?_) hsum
  have hexp : Real.exp (-x ^ 2 / 2) = Real.exp (-(x ^ 2 / 2)) := by congr 1; ring
  rw [hexp]
  have hnonneg : 0 ≤ Real.exp (-(x ^ 2 / 2)) := (Real.exp_pos _).le
  have hsq : x ^ 2 ≤ 4 * (x ^ 2 / 2) ^ 2 + 1 := by nlinarith [sq_nonneg (x ^ 2 - 1)]
  nlinarith

private lemma tendsto_mul_gaussianQ_atTop :
    Tendsto (fun x : ℝ ↦ x * ProbabilityTheory.gaussianQ x) atTop (𝓝 0) := by
  refine squeeze_zero_norm' ?_
    (ProbabilityTheory.tendsto_stdNormalPDF_cocompact.mono_left atTop_le_cocompact)
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
  rw [Real.norm_of_nonneg (mul_nonneg hx (ProbabilityTheory.gaussianQ_nonneg x)),
    ProbabilityTheory.stdNormalPDF_def]
  exact (ProbabilityTheory.mul_gaussianQ_lt_gaussianPDFReal x).le

private lemma tendsto_sq_mul_gaussianQ_atTop :
    Tendsto (fun x : ℝ ↦ x ^ 2 * ProbabilityTheory.gaussianQ x) atTop (𝓝 0) := by
  have hmaj : Tendsto (fun x : ℝ ↦ (1 / 2) * (x ^ 2 * Real.exp (-x ^ 2 / 2))) atTop (𝓝 0) := by
    have h' := tendsto_sq_mul_exp_neg_sq_div_two.const_mul (1 / 2 : ℝ)
    rwa [mul_zero] at h'
  refine squeeze_zero_norm' ?_ hmaj
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
  rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg x) (ProbabilityTheory.gaussianQ_nonneg x))]
  have hq := ProbabilityTheory.gaussianQ_le_half_mul_exp_neg_sq_div_two hx
  have hx2 : 0 ≤ x ^ 2 := sq_nonneg x
  nlinarith

end GaussianTailIdentities

/-! ### Closed-form Gaussian tail integrals on $(0, \infty)$ -/

section TailIntegrals

private lemma hasDerivAt_antideriv_gaussianQ_add (a b : ℝ) :
    HasDerivAt
      (fun x : ℝ ↦ (a + x) * ProbabilityTheory.gaussianQ (a + x) - stdNormalPDF (a + x))
      (ProbabilityTheory.gaussianQ (a + b)) b := by
  have hlin : HasDerivAt (fun x : ℝ ↦ a + x) 1 b := (hasDerivAt_id' b).const_add a
  have hq : HasDerivAt (fun x : ℝ ↦ ProbabilityTheory.gaussianQ (a + x))
      (-stdNormalPDF (a + b)) b := by
    rw [ProbabilityTheory.stdNormalPDF_def]
    exact ((ProbabilityTheory.hasDerivAt_gaussianQ (a + b)).comp b hlin).congr_deriv (mul_one _)
  have hpdf : HasDerivAt (fun x : ℝ ↦ stdNormalPDF (a + x))
      (-(a + b) * stdNormalPDF (a + b)) b :=
    ((ProbabilityTheory.hasDerivAt_stdNormalPDF (a + b)).comp b hlin).congr_deriv (mul_one _)
  refine ((hlin.mul hq).sub hpdf).congr_deriv ?_
  ring

private lemma tendsto_antideriv_gaussianQ_add (a : ℝ) :
    Tendsto (fun b : ℝ ↦ (a + b) * ProbabilityTheory.gaussianQ (a + b) - stdNormalPDF (a + b))
      atTop (𝓝 0) := by
  have hshift : Tendsto (fun b : ℝ ↦ a + b) atTop atTop :=
    tendsto_atTop_add_const_left atTop a tendsto_id
  simpa using (tendsto_mul_gaussianQ_atTop.comp hshift).sub
    ((ProbabilityTheory.tendsto_stdNormalPDF_cocompact.mono_left atTop_le_cocompact).comp hshift)

private lemma integrableOn_gaussianQ_add (a : ℝ) :
    IntegrableOn (fun b : ℝ ↦ ProbabilityTheory.gaussianQ (a + b)) (Set.Ioi 0) :=
  MeasureTheory.integrableOn_Ioi_deriv_of_nonneg
    (hasDerivAt_antideriv_gaussianQ_add a 0).continuousAt.continuousWithinAt
    (fun x _ ↦ hasDerivAt_antideriv_gaussianQ_add a x)
    (fun x _ ↦ ProbabilityTheory.gaussianQ_nonneg (a + x))
    (tendsto_antideriv_gaussianQ_add a)

/-- First closed-form Gaussian tail integral:
$\int_0^\infty Q(a + b)\,db = \phi(a) - a\,Q(a)$. -/
theorem integral_Ioi_gaussianQ_add (a : ℝ) :
    ∫ b in Set.Ioi (0 : ℝ), ProbabilityTheory.gaussianQ (a + b) =
      stdNormalPDF a - a * ProbabilityTheory.gaussianQ a := by
  rw [MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto'
    (fun x _ ↦ hasDerivAt_antideriv_gaussianQ_add a x)
    (integrableOn_gaussianQ_add a)
    (tendsto_antideriv_gaussianQ_add a)]
  simp only [add_zero]
  ring

private lemma hasDerivAt_antideriv_exp_stdNormalCDF {a : ℝ} (ha : a ≠ 0) (b : ℝ) :
    HasDerivAt
      (fun x : ℝ ↦ -(1 / (2 * a)) * Real.exp (-2 * a * x) * stdNormalCDF (a - x) -
        (1 / (2 * a)) * stdNormalCDF (a + x))
      (Real.exp (-2 * a * b) * stdNormalCDF (a - b)) b := by
  have h2a : 2 * a ≠ 0 := mul_ne_zero two_ne_zero ha
  have hexp_arg : HasDerivAt (fun x : ℝ ↦ -2 * a * x) (-2 * a) b := by
    simpa using (hasDerivAt_id' b).const_mul (-2 * a)
  have hexp : HasDerivAt (fun x : ℝ ↦ Real.exp (-2 * a * x))
      (Real.exp (-2 * a * b) * (-2 * a)) b :=
    (Real.hasDerivAt_exp (-2 * a * b)).comp b hexp_arg
  have hsub : HasDerivAt (fun x : ℝ ↦ a - x) (-1) b := (hasDerivAt_id' b).const_sub a
  have hcdf_sub : HasDerivAt (fun x : ℝ ↦ stdNormalCDF (a - x)) (-stdNormalPDF (a - b)) b :=
    ((ProbabilityTheory.hasDerivAt_stdNormalCDF (a - b)).comp b hsub).congr_deriv (mul_neg_one _)
  have hadd : HasDerivAt (fun x : ℝ ↦ a + x) 1 b := (hasDerivAt_id' b).const_add a
  have hcdf_add : HasDerivAt (fun x : ℝ ↦ stdNormalCDF (a + x)) (stdNormalPDF (a + b)) b :=
    ((ProbabilityTheory.hasDerivAt_stdNormalCDF (a + b)).comp b hadd).congr_deriv (mul_one _)
  have hprod :=
    ((hexp.const_mul (-(1 / (2 * a)))).mul hcdf_sub).sub (hcdf_add.const_mul (1 / (2 * a)))
  refine hprod.congr_deriv ?_
  have hcancel : -(1 / (2 * a)) * (Real.exp (-2 * a * b) * (-2 * a)) = Real.exp (-2 * a * b) := by
    field_simp [h2a]
  calc
    -(1 / (2 * a)) * (Real.exp (-2 * a * b) * (-2 * a)) * stdNormalCDF (a - b) +
        -(1 / (2 * a)) * Real.exp (-2 * a * b) * -stdNormalPDF (a - b) -
        1 / (2 * a) * stdNormalPDF (a + b)
      = Real.exp (-2 * a * b) * stdNormalCDF (a - b) + (1 / (2 * a)) *
          (Real.exp (-2 * a * b) * stdNormalPDF (a - b) - stdNormalPDF (a + b)) := by
        rw [hcancel]; ring
    _ = Real.exp (-2 * a * b) * stdNormalCDF (a - b) := by
        rw [exp_mul_stdNormalPDF_sub a b, sub_self, mul_zero, add_zero]

private lemma tendsto_exp_mul_stdNormalCDF_sub {a : ℝ} (ha : a ≠ 0) :
    Tendsto (fun b : ℝ ↦ Real.exp (-2 * a * b) * stdNormalCDF (a - b)) atTop (𝓝 0) := by
  rcases lt_trichotomy a 0 with ha_neg | rfl | ha_pos
  · have hshift : Tendsto (fun b : ℝ ↦ (a + b) ^ 2 / 2) atTop atTop :=
      tendsto_half_sq_atTop.comp (tendsto_atTop_add_const_left atTop a tendsto_id)
    have hmaj : Tendsto (fun b : ℝ ↦ (1 / 2) * Real.exp (-((a + b) ^ 2 / 2))) atTop (𝓝 0) := by
      have h' := (Real.tendsto_exp_neg_atTop_nhds_zero.comp hshift).const_mul (1 / 2 : ℝ)
      rwa [mul_zero] at h'
    refine squeeze_zero_norm' ?_ hmaj
    filter_upwards [eventually_ge_atTop a] with b hb
    rw [Real.norm_of_nonneg
      (mul_nonneg (Real.exp_pos _).le (ProbabilityTheory.stdNormalCDF_nonneg _))]
    have hcdf : stdNormalCDF (a - b) = ProbabilityTheory.gaussianQ (b - a) := by
      rw [stdNormalCDF_eq_one_sub_gaussianQ, show a - b = -(b - a) by ring,
        ProbabilityTheory.gaussianQ_neg]; ring
    rw [hcdf]
    have hq := ProbabilityTheory.gaussianQ_le_half_mul_exp_neg_sq_div_two (sub_nonneg.mpr hb)
    have hexp_pos : 0 < Real.exp (-2 * a * b) := Real.exp_pos _
    have hexp_eq : Real.exp (-2 * a * b) * Real.exp (-(b - a) ^ 2 / 2) =
        Real.exp (-((a + b) ^ 2 / 2)) := by rw [← Real.exp_add]; congr 1; ring
    nlinarith
  · exact absurd rfl ha
  · have hmaj : Tendsto (fun b : ℝ ↦ Real.exp (-2 * a * b)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (by linarith))
    refine squeeze_zero
      (fun _ ↦ mul_nonneg (Real.exp_pos _).le (ProbabilityTheory.stdNormalCDF_nonneg _))
      (fun b ↦ ?_) hmaj
    have hle := ProbabilityTheory.stdNormalCDF_le_one (a - b)
    have hexp_pos : 0 < Real.exp (-2 * a * b) := Real.exp_pos _
    nlinarith

private lemma tendsto_antideriv_exp_stdNormalCDF {a : ℝ} (ha : a ≠ 0) :
    Tendsto
      (fun b : ℝ ↦ -(1 / (2 * a)) * Real.exp (-2 * a * b) * stdNormalCDF (a - b) -
        (1 / (2 * a)) * stdNormalCDF (a + b))
      atTop (𝓝 (-(1 / (2 * a)))) := by
  have h1 : Tendsto
      (fun b : ℝ ↦ -(1 / (2 * a)) * Real.exp (-2 * a * b) * stdNormalCDF (a - b))
      atTop (𝓝 0) := by
    simpa [mul_assoc] using (tendsto_exp_mul_stdNormalCDF_sub ha).const_mul (-(1 / (2 * a)))
  have hshift : Tendsto (fun b : ℝ ↦ a + b) atTop atTop :=
    tendsto_atTop_add_const_left atTop a tendsto_id
  have h2 : Tendsto (fun b : ℝ ↦ (1 / (2 * a)) * stdNormalCDF (a + b))
      atTop (𝓝 (1 / (2 * a))) := by
    simpa using (ProbabilityTheory.tendsto_stdNormalCDF_atTop.comp hshift).const_mul (1 / (2 * a))
  simpa using h1.sub h2

private lemma integrableOn_exp_mul_stdNormalCDF_sub {a : ℝ} (ha : a ≠ 0) :
    IntegrableOn (fun b : ℝ ↦ Real.exp (-2 * a * b) * stdNormalCDF (a - b)) (Set.Ioi 0) :=
  MeasureTheory.integrableOn_Ioi_deriv_of_nonneg
    (hasDerivAt_antideriv_exp_stdNormalCDF ha 0).continuousAt.continuousWithinAt
    (fun x _ ↦ hasDerivAt_antideriv_exp_stdNormalCDF ha x)
    (fun _ _ ↦ mul_nonneg (Real.exp_pos _).le (ProbabilityTheory.stdNormalCDF_nonneg _))
    (tendsto_antideriv_exp_stdNormalCDF ha)

/-- Second closed-form Gaussian tail integral: for $a \neq 0$,
$\int_0^\infty e^{-2ab}\Phi(a - b)\,db = \frac{2\Phi(a) - 1}{2a}$. -/
theorem integral_Ioi_exp_mul_stdNormalCDF_sub {a : ℝ} (ha : a ≠ 0) :
    ∫ b in Set.Ioi (0 : ℝ), Real.exp (-2 * a * b) * stdNormalCDF (a - b) =
      (2 * stdNormalCDF a - 1) / (2 * a) := by
  rw [MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto'
    (fun x _ ↦ hasDerivAt_antideriv_exp_stdNormalCDF ha x)
    (integrableOn_exp_mul_stdNormalCDF_sub ha)
    (tendsto_antideriv_exp_stdNormalCDF ha)]
  simp only [mul_zero, Real.exp_zero, mul_one, sub_zero, add_zero]
  have h2a : 2 * a ≠ 0 := mul_ne_zero two_ne_zero ha
  field_simp [h2a]
  ring

/-- Critical-drift Gaussian tail integral:
$\int_0^\infty \Phi(-b)\,db = \phi(0)$. -/
theorem integral_Ioi_stdNormalCDF_neg :
    ∫ b in Set.Ioi (0 : ℝ), stdNormalCDF (-b) = stdNormalPDF 0 := by
  have hfun : (fun b : ℝ ↦ stdNormalCDF (-b)) =
      fun b : ℝ ↦ ProbabilityTheory.gaussianQ (0 + b) := by
    ext b
    rw [zero_add, stdNormalCDF_eq_one_sub_gaussianQ, ProbabilityTheory.gaussianQ_neg]; ring
  rw [hfun, integral_Ioi_gaussianQ_add 0]
  ring

end TailIntegrals

/-! ### Closed-form expected deficit and layer-cake expectation identity -/

section ExpectedDeficit

/-- Closed-form expected deficit $\mathbb{E}[D_T]$ of a drifted Brownian motion with drift `μ`,
volatility `σ`, and horizon `T`:
- $\sigma \sqrt{2T/\pi}$ if $\mu = 0$,
- $\sigma\sqrt{T}\,\phi(\mu\sqrt{T}/\sigma) - \mu T(1 - \Phi(\mu\sqrt{T}/\sigma)) +
  \frac{\sigma^2}{2\mu}(2\Phi(\mu\sqrt{T}/\sigma) - 1)$ if $\mu \neq 0$. -/
def expectedDeficitClosedForm (μ σ T : ℝ) : ℝ :=
  if μ = 0 then
    σ * Real.sqrt (2 * T / Real.pi)
  else
    σ * Real.sqrt T * stdNormalPDF (μ * Real.sqrt T / σ) -
      μ * T * (1 - stdNormalCDF (μ * Real.sqrt T / σ)) +
      (σ ^ 2 / (2 * μ)) * (2 * stdNormalCDF (μ * Real.sqrt T / σ) - 1)

/-- Definitional expansion of `expectedDeficitClosedForm`. -/
theorem expectedDeficitClosedForm_def (μ σ T : ℝ) :
    expectedDeficitClosedForm μ σ T =
      if μ = 0 then
        σ * Real.sqrt (2 * T / Real.pi)
      else
        σ * Real.sqrt T * stdNormalPDF (μ * Real.sqrt T / σ) -
          μ * T * (1 - stdNormalCDF (μ * Real.sqrt T / σ)) +
          (σ ^ 2 / (2 * μ)) * (2 * stdNormalCDF (μ * Real.sqrt T / σ) - 1) := rfl

/-- Evaluation of `expectedDeficitClosedForm` at zero drift (`\eqref{eq:critical_myopic}`). -/
@[simp]
theorem expectedDeficitClosedForm_zero (σ T : ℝ) :
    expectedDeficitClosedForm 0 σ T = σ * Real.sqrt (2 * T / Real.pi) :=
  ite_eq_left_iff.mpr fun h ↦ absurd rfl h

/-- Evaluation of `expectedDeficitClosedForm` for nonzero drift `μ ≠ 0`
(`\eqref{eq:EDT_closed_form}`). -/
@[simp]
theorem expectedDeficitClosedForm_of_ne_zero {μ : ℝ} (hμ : μ ≠ 0) (σ T : ℝ) :
    expectedDeficitClosedForm μ σ T =
      σ * Real.sqrt T * stdNormalPDF (μ * Real.sqrt T / σ) -
        μ * T * (1 - stdNormalCDF (μ * Real.sqrt T / σ)) +
        (σ ^ 2 / (2 * μ)) * (2 * stdNormalCDF (μ * Real.sqrt T / σ) - 1) :=
  ite_eq_right_iff.mpr fun h ↦ absurd h hμ

/-- Scaled dimensionless form of `expectedDeficitClosedForm` (`\eqref{eq:EDT_closed_a}`):
with $a = \mu \sqrt{T} / \sigma \neq 0$,
$\mathbb{E}[D_T] = \sigma\sqrt{T}(\phi(a) - a Q(a) + (2\Phi(a) - 1) / (2a))$. -/
theorem expectedDeficitClosedForm_eq_scaled {μ σ T : ℝ} (hμ : μ ≠ 0) (hσ : 0 < σ) (hT : 0 < T) :
    let a : ℝ := μ * Real.sqrt T / σ
    expectedDeficitClosedForm μ σ T = σ * Real.sqrt T *
      (stdNormalPDF a - a * ProbabilityTheory.gaussianQ a +
        (2 * stdNormalCDF a - 1) / (2 * a)) := by
  intro a
  obtain ⟨r, hr, rfl⟩ : ∃ r > 0, T = r ^ 2 := ⟨Real.sqrt T, Real.sqrt_pos.mpr hT,
    (Real.sq_sqrt hT.le).symm⟩
  have h2μ : 2 * μ ≠ 0 := mul_ne_zero two_ne_zero hμ
  rw [expectedDeficitClosedForm_of_ne_zero hμ, gaussianQ_eq_one_sub_stdNormalCDF]
  dsimp only [a]
  rw [Real.sqrt_sq hr.le]
  field_simp [hμ, hσ.ne', hr.ne', h2μ]

private lemma sigma_mul_sqrt_mul_two_stdNormalPDF_zero (σ : ℝ) {T : ℝ} (hT : 0 ≤ T) :
    σ * Real.sqrt T * (2 * stdNormalPDF 0) = σ * Real.sqrt (2 * T / Real.pi) := by
  rw [ProbabilityTheory.stdNormalPDF_zero]
  have hs2_ne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr two_pos).ne'
  have hspi_ne : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  rw [Real.sqrt_div (by positivity), Real.sqrt_mul zero_le_two, Real.sqrt_mul zero_le_two]
  field_simp [hs2_ne, hspi_ne]
  rw [Real.sq_sqrt zero_le_two]

/-- Continuity of `expectedDeficitClosedForm` at zero drift (`appendix.tex` lines 292–298):
for $\sigma > 0$ and $T > 0$, $\mathbb{E}[D_T](\mu) \to \mathbb{E}[D_T](0) = \sigma\sqrt{2T/\pi}$
as $\mu \to 0$. -/
theorem tendsto_expectedDeficitClosedForm_nhds_zero {σ T : ℝ} (hσ : 0 < σ) (hT : 0 < T) :
    Tendsto (fun μ : ℝ ↦ expectedDeficitClosedForm μ σ T) (𝓝 0)
      (𝓝 (expectedDeficitClosedForm 0 σ T)) := by
  have hquot : Tendsto (fun a : ℝ ↦ (2 * stdNormalCDF a - 1) / (2 * a))
      (𝓝[≠] 0) (𝓝 (stdNormalPDF 0)) := by
    refine (ProbabilityTheory.hasDerivAt_stdNormalCDF 0).tendsto_slope_zero.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with a ha
    have ha_ne : a ≠ 0 := ha
    simp only [zero_add, ProbabilityTheory.stdNormalCDF_zero, smul_eq_mul]
    field_simp [ha_ne]
  have hinner : Tendsto
      (fun a : ℝ ↦ stdNormalPDF a - a * ProbabilityTheory.gaussianQ a +
        (2 * stdNormalCDF a - 1) / (2 * a))
      (𝓝[≠] 0) (𝓝 (2 * stdNormalPDF 0)) := by
    have hmul : Tendsto (fun a : ℝ ↦ a * ProbabilityTheory.gaussianQ a) (𝓝[≠] 0) (𝓝 0) := by
      have hc : Continuous (fun a : ℝ ↦ a * ProbabilityTheory.gaussianQ a) :=
        continuous_id.mul ProbabilityTheory.continuous_gaussianQ
      simpa using (hc.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
    have hlim := ((ProbabilityTheory.continuous_stdNormalPDF.continuousAt.tendsto.mono_left
      nhdsWithin_le_nhds).sub hmul).add hquot
    convert hlim using 2
    ring
  have ha_tendsto : Tendsto (fun μ : ℝ ↦ μ * Real.sqrt T / σ) (𝓝[≠] 0) (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have hcont : Continuous (fun μ : ℝ ↦ μ * Real.sqrt T / σ) := by fun_prop
      convert hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds using 2
      simp
    · filter_upwards [self_mem_nhdsWithin] with μ hμ
      exact div_ne_zero (mul_ne_zero hμ (Real.sqrt_pos.mpr hT).ne') hσ.ne'
  have hscaled_lim : Tendsto (fun μ : ℝ ↦ expectedDeficitClosedForm μ σ T)
      (𝓝[≠] 0) (𝓝 (expectedDeficitClosedForm 0 σ T)) := by
    have hmul := (hinner.comp ha_tendsto).const_mul (σ * Real.sqrt T)
    rw [sigma_mul_sqrt_mul_two_stdNormalPDF_zero σ hT.le, ← expectedDeficitClosedForm_zero] at hmul
    refine hmul.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with μ hμ
    exact (expectedDeficitClosedForm_eq_scaled hμ hσ hT).symm
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨δ, hδ, h⟩ := Metric.tendsto_nhdsWithin_nhds.mp hscaled_lim ε hε
  refine Metric.eventually_nhds_iff.mpr ⟨δ, hδ, fun {μ} hμ ↦ ?_⟩
  by_cases h0 : μ = 0
  · subst h0; simp [hε]
  · exact h h0 hμ

private def deficitTailIntegrand (μ σ T z : ℝ) : ℝ :=
  1 - stdNormalCDF ((z + μ * T) / (σ * Real.sqrt T)) +
    Real.exp (-2 * μ * z / σ ^ 2) * stdNormalCDF ((μ * T - z) / (σ * Real.sqrt T))

private lemma deficitTailIntegrand_mul_eq (μ : ℝ) {σ T : ℝ} (hσ : 0 < σ) (hT : 0 < T) (b : ℝ) :
    let s : ℝ := σ * Real.sqrt T
    let a : ℝ := μ * Real.sqrt T / σ
    deficitTailIntegrand μ σ T (s * b) =
      ProbabilityTheory.gaussianQ (a + b) + Real.exp (-2 * a * b) * stdNormalCDF (a - b) := by
  intro s a
  obtain ⟨r, hr, rfl⟩ : ∃ r > 0, T = r ^ 2 := ⟨Real.sqrt T, Real.sqrt_pos.mpr hT,
    (Real.sq_sqrt hT.le).symm⟩
  have harg1 : (s * b + μ * r ^ 2) / s = a + b := by
    dsimp only [s, a]; rw [Real.sqrt_sq hr.le]; field_simp [hσ.ne', hr.ne']; ring
  have harg2 : (μ * r ^ 2 - s * b) / s = a - b := by
    dsimp only [s, a]; rw [Real.sqrt_sq hr.le]; field_simp [hσ.ne', hr.ne']
  have hexp : -2 * μ * (s * b) / σ ^ 2 = -2 * a * b := by
    dsimp only [s, a]; rw [Real.sqrt_sq hr.le]; field_simp [hσ.ne']
  dsimp only [deficitTailIntegrand]
  rw [harg1, harg2, hexp, gaussianQ_eq_one_sub_stdNormalCDF]

private lemma integrableOn_deficitTailIntegrand (μ : ℝ) {σ T : ℝ} (hσ : 0 < σ) (hT : 0 < T) :
    IntegrableOn (deficitTailIntegrand μ σ T) (Set.Ioi 0) := by
  let a : ℝ := μ * Real.sqrt T / σ
  have hiff := MeasureTheory.integrableOn_Ioi_comp_mul_left_iff
    (deficitTailIntegrand μ σ T) 0 (mul_pos hσ (Real.sqrt_pos.mpr hT))
  rw [mul_zero] at hiff
  rw [← hiff, funext (deficitTailIntegrand_mul_eq μ hσ hT)]
  refine (integrableOn_gaussianQ_add a).add ?_
  change IntegrableOn (fun b : ℝ ↦ Real.exp (-2 * a * b) * stdNormalCDF (a - b)) (Set.Ioi 0)
  by_cases ha : a = 0
  · rw [ha]
    have h0 : (fun b : ℝ ↦ Real.exp (-2 * 0 * b) * stdNormalCDF (0 - b)) =
        fun b : ℝ ↦ ProbabilityTheory.gaussianQ (0 + b) := by
      ext b; simp [stdNormalCDF_eq_one_sub_gaussianQ, ProbabilityTheory.gaussianQ_neg]
    rw [h0]
    exact integrableOn_gaussianQ_add 0
  · exact integrableOn_exp_mul_stdNormalCDF_sub ha

private lemma aestronglyMeasurable_brownianDeficit {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ} (hW : IsBrownianReal W P) (μ σ : ℝ) {T : ℝ≥0}
    (hT : 0 < T) :
    AEStronglyMeasurable (brownianDeficit μ σ W T) P := by
  let pathMap : C(unitInterval, ℝ) → C(unitInterval, ℝ) :=
    fun γ ↦ ⟨fun u : unitInterval ↦ μ * (T : ℝ) * (u : ℝ) + σ * γ u, by fun_prop⟩
  let g₀ : C(unitInterval, ℝ) := ⟨fun u : unitInterval ↦ μ * (T : ℝ) * (u : ℝ), by fun_prop⟩
  have hpath_cont : Continuous pathMap := by
    have heq : pathMap = fun γ ↦ g₀ + σ • γ := by ext γ u; rfl
    rw [heq]; exact continuous_const.add (continuous_const_smul σ)
  let F : C(unitInterval, ℝ) → ℝ := fun γ ↦ max 0 (-(pathMap γ).infVal)
  have hF : Continuous F :=
    continuous_const.max (ContinuousMap.continuous_infVal.comp hpath_cont).neg
  have hae : brownianDeficit μ σ W T =ᵐ[P] F ∘ pathOnIcc T W := by
    filter_upwards [hW.cont] with ω hω
    rw [Function.comp_apply, brownianDeficit_def, processRunningMin_def]
    dsimp only [F]; rw [ContinuousMap.infVal_def]; congr 3; ext y
    simp only [mem_image, mem_Icc, Set.mem_range, pathMap, ContinuousMap.coe_mk]
    constructor
    · rintro ⟨t, ⟨_, htT⟩, rfl⟩
      let u : unitInterval := ⟨(t : ℝ) / (T : ℝ), div_nonneg t.2 T.2,
        (div_le_one (NNReal.coe_pos.mpr hT)).mpr (NNReal.coe_le_coe.mpr htT)⟩
      refine ⟨u, ?_⟩
      rw [pathOnIcc_apply_of_continuous hω u]
      have hmul : T * (u : ℝ).toNNReal = t := NNReal.eq (by
        change (T : ℝ) * ((u : ℝ).toNNReal : ℝ) = (t : ℝ)
        rw [Real.coe_toNNReal _ u.2.1]; exact mul_div_cancel₀ (t : ℝ) (NNReal.coe_pos.mpr hT).ne')
      rw [hmul, driftedBrownian_apply]
      change μ * (T : ℝ) * ((t : ℝ) / (T : ℝ)) + σ * W t ω = μ * (t : ℝ) + σ * W t ω
      rw [mul_assoc, mul_div_cancel₀ _ (NNReal.coe_pos.mpr hT).ne']
    · rintro ⟨u, rfl⟩
      have hu1 : (u : ℝ).toNNReal ≤ 1 := by
        rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ u.2.1]; exact u.2.2
      refine ⟨T * (u : ℝ).toNNReal, ⟨bot_le, by simpa using mul_le_mul_of_nonneg_left hu1 T.2⟩, ?_⟩
      rw [pathOnIcc_apply_of_continuous hω u, driftedBrownian_apply, NNReal.coe_mul,
        Real.coe_toNNReal _ u.2.1, mul_assoc]
  exact (hF.measurable.comp_aemeasurable (hW.hasLaw_pathOnIcc hT).aemeasurable).aestronglyMeasurable
    |>.congr hae.symm

/-- Bochner integrability of `brownianDeficit μ σ W T` under any Brownian motion `W` (`σ > 0`,
`T > 0`). -/
theorem integrable_brownianDeficit {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {W : ℝ≥0 → Ω → ℝ} (hW : IsBrownianReal W P) (μ : ℝ) {σ : ℝ} (hσ : 0 < σ) {T : ℝ≥0}
    (hT : 0 < T) :
    Integrable (brownianDeficit μ σ W T) P := by
  have := (hW.toIsPreBrownianReal.hasLaw_eval 0).isProbabilityMeasure
  have haes := aestronglyMeasurable_brownianDeficit hW μ σ hT
  have hint_g := integrableOn_deficitTailIntegrand μ hσ (NNReal.coe_pos.mpr hT)
  have hfin_g :
      ∫⁻ z in Set.Ioi (0 : ℝ), ENNReal.ofReal (deficitTailIntegrand μ σ (T : ℝ) z) < ⊤ := by
    have hnn : 0 ≤ᵐ[volume.restrict (Set.Ioi (0 : ℝ))] deficitTailIntegrand μ σ (T : ℝ) := by
      refine ae_restrict_mem measurableSet_Ioi |>.mono fun z hz ↦ ?_
      have hpos : 0 ≤ P.real {ω | z < brownianDeficit μ σ W T ω} := measureReal_nonneg
      rwa [probReal_brownianDeficit_gt hW μ hσ hT (le_of_lt hz)] at hpos
    rw [← MeasureTheory.ofReal_integral_eq_lintegral_ofReal hint_g hnn]
    exact ENNReal.ofReal_lt_top
  refine ⟨haes, ?_⟩
  have henorm : (fun ω ↦ ‖brownianDeficit μ σ W T ω‖ₑ) =
      fun ω ↦ ENNReal.ofReal (brownianDeficit μ σ W T ω) := funext fun ω ↦
    (Real.eNorm_eq_ofReal_abs _).trans (by rw [abs_of_nonneg (brownianDeficit_nonneg μ σ W T ω)])
  rw [HasFiniteIntegral, henorm, MeasureTheory.lintegral_eq_lintegral_meas_lt P
    (Eventually.of_forall (brownianDeficit_nonneg μ σ W T)) haes.aemeasurable]
  have hcongr : ∫⁻ z in Set.Ioi (0 : ℝ), P {ω | z < brownianDeficit μ σ W T ω} =
      ∫⁻ z in Set.Ioi (0 : ℝ), ENNReal.ofReal (deficitTailIntegrand μ σ (T : ℝ) z) := by
    refine setLIntegral_congr_fun measurableSet_Ioi fun z hz ↦ ?_
    have htail := probReal_brownianDeficit_gt hW μ hσ hT (le_of_lt hz)
    dsimp only [deficitTailIntegrand]
    rw [← htail, Measure.real, ENNReal.ofReal_toReal (measure_ne_top P _)]
  rwa [hcongr]

/-- Layer-cake tail expectation identity (`\eqref{eq:tail_identity}`):
$\mathbb{E}[D_T] = \int_0^\infty \mathbb{P}(D_T > z)\,dz$. -/
theorem integral_brownianDeficit_eq_integral_Ioi {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {W : ℝ≥0 → Ω → ℝ} (hW : IsBrownianReal W P) (μ : ℝ) {σ : ℝ} (hσ : 0 < σ) {T : ℝ≥0}
    (hT : 0 < T) :
    ∫ ω, brownianDeficit μ σ W T ω ∂P =
      ∫ z in Set.Ioi (0 : ℝ), P.real {ω | z < brownianDeficit μ σ W T ω} :=
  (integrable_brownianDeficit hW μ hσ hT).integral_eq_integral_meas_lt
    (Eventually.of_forall (brownianDeficit_nonneg μ σ W T))

/-- **Exact closed-form expected deficit** (`\eqref{eq:EDT_closed_form}` and
`\eqref{eq:critical_myopic}`): for any Brownian motion `W`, drift `μ : ℝ`, volatility `σ > 0`,
and horizon `T > 0`, `∫ ω, brownianDeficit μ σ W T ω ∂P = expectedDeficitClosedForm μ σ T`. -/
theorem integral_brownianDeficit_eq_closedForm {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {W : ℝ≥0 → Ω → ℝ} (hW : IsBrownianReal W P) (μ : ℝ) {σ : ℝ} (hσ : 0 < σ) {T : ℝ≥0}
    (hT : 0 < T) :
    ∫ ω, brownianDeficit μ σ W T ω ∂P = expectedDeficitClosedForm μ σ (T : ℝ) := by
  have hT_pos : (0 : ℝ) < (T : ℝ) := NNReal.coe_pos.mpr hT
  let a : ℝ := μ * Real.sqrt (T : ℝ) / σ
  rw [integral_brownianDeficit_eq_integral_Ioi hW μ hσ hT]
  have hcongr : ∫ z in Set.Ioi (0 : ℝ), P.real {ω | z < brownianDeficit μ σ W T ω} =
      ∫ z in Set.Ioi (0 : ℝ), deficitTailIntegrand μ σ (T : ℝ) z :=
    setIntegral_congr_fun measurableSet_Ioi fun z hz ↦
      probReal_brownianDeficit_gt hW μ hσ hT (le_of_lt hz)
  have hscale := MeasureTheory.integral_comp_mul_left_Ioi' (deficitTailIntegrand μ σ (T : ℝ)) 0
    (mul_pos hσ (Real.sqrt_pos.mpr hT_pos))
  rw [mul_zero, smul_eq_mul] at hscale
  rw [hcongr, ← hscale, setIntegral_congr_fun measurableSet_Ioi
    (fun b _ ↦ deficitTailIntegrand_mul_eq μ hσ hT_pos b)]
  by_cases hμ : μ = 0
  · subst hμ
    have h0 : (fun b : ℝ ↦ Real.exp (-2 * (0 * Real.sqrt (T : ℝ) / σ) * b) *
        stdNormalCDF (0 * Real.sqrt (T : ℝ) / σ - b)) = fun b : ℝ ↦ stdNormalCDF (-b) := by
      ext b; simp
    have hq0 : (fun b : ℝ ↦ stdNormalCDF (-b)) =
        fun b : ℝ ↦ ProbabilityTheory.gaussianQ (0 + b) := by
      ext b; rw [zero_add, stdNormalCDF_eq_one_sub_gaussianQ, ProbabilityTheory.gaussianQ_neg]; ring
    have ha0 : (fun b : ℝ ↦ ProbabilityTheory.gaussianQ (0 * Real.sqrt (T : ℝ) / σ + b)) =
        fun b : ℝ ↦ ProbabilityTheory.gaussianQ (0 + b) := by ext b; simp
    rw [integral_add (by rw [ha0]; exact integrableOn_gaussianQ_add 0)
        (by rw [h0, hq0]; exact integrableOn_gaussianQ_add 0),
      ha0, integral_Ioi_gaussianQ_add 0, h0, integral_Ioi_stdNormalCDF_neg,
      expectedDeficitClosedForm_zero]
    linarith [sigma_mul_sqrt_mul_two_stdNormalPDF_zero σ hT_pos.le]
  · have ha_ne : a ≠ 0 := div_ne_zero (mul_ne_zero hμ (Real.sqrt_pos.mpr hT_pos).ne') hσ.ne'
    rw [integral_add (integrableOn_gaussianQ_add a) (integrableOn_exp_mul_stdNormalCDF_sub ha_ne),
      integral_Ioi_gaussianQ_add a, integral_Ioi_exp_mul_stdNormalCDF_sub ha_ne,
      expectedDeficitClosedForm_eq_scaled hμ hσ hT_pos]

end ExpectedDeficit

/-! ### Theorem 2: Expected deficit scaling across drift regimes -/

section DriftRegimes

private lemma expectedDeficitClosedForm_surplus_identity {μ σ T : ℝ} (hμ : μ ≠ 0) (hσ : 0 < σ)
    (hT : 0 ≤ T) :
    let a : ℝ := μ * Real.sqrt T / σ
    expectedDeficitClosedForm μ σ T =
      (σ ^ 2 / μ) * (a * stdNormalPDF a - a ^ 2 * ProbabilityTheory.gaussianQ a) +
        (σ ^ 2 / (2 * μ)) * (2 * stdNormalCDF a - 1) := by
  intro a
  obtain ⟨r, hr, rfl⟩ : ∃ r ≥ 0, T = r ^ 2 := ⟨Real.sqrt T, Real.sqrt_nonneg T,
    (Real.sq_sqrt hT).symm⟩
  rw [expectedDeficitClosedForm_of_ne_zero hμ, gaussianQ_eq_one_sub_stdNormalCDF]
  dsimp only [a]; rw [Real.sqrt_sq hr]; field_simp [hμ, hσ.ne']

private lemma expectedDeficitClosedForm_deficit_identity {μ σ T : ℝ} (hμ : μ < 0) (hσ : 0 < σ)
    (hT : 0 ≤ T) :
    let u : ℝ := -μ * Real.sqrt T / σ
    expectedDeficitClosedForm μ σ T - -μ * T =
      (σ ^ 2 / (-μ)) * (u * stdNormalPDF u - u ^ 2 * ProbabilityTheory.gaussianQ u) +
        (σ ^ 2 / (2 * (-μ))) * (1 - 2 * ProbabilityTheory.gaussianQ u) := by
  intro u
  obtain ⟨r, hr, rfl⟩ : ∃ r ≥ 0, T = r ^ 2 := ⟨Real.sqrt T, Real.sqrt_nonneg T,
    (Real.sq_sqrt hT).symm⟩
  rw [expectedDeficitClosedForm_of_ne_zero hμ.ne]
  have hneg_arg : μ * Real.sqrt (r ^ 2) / σ = -u := by dsimp only [u]; ring
  rw [hneg_arg, ProbabilityTheory.stdNormalPDF_neg, stdNormalCDF_eq_one_sub_gaussianQ,
    ProbabilityTheory.gaussianQ_neg]
  dsimp only [u]; rw [Real.sqrt_sq hr]; field_simp [hμ.ne, hσ.ne']; ring

private lemma tendsto_nnreal_coe_atTop : Tendsto (fun T : ℝ≥0 ↦ (T : ℝ)) atTop atTop :=
  tendsto_atTop_atTop.mpr fun b ↦ ⟨⟨max b 0, le_max_right _ _⟩, fun _ hx ↦
    (le_max_left b 0).trans hx⟩

/-- **Surplus regime ($\mu > 0$)**: `expectedDeficitClosedForm μ σ T → σ ^ 2 / (2 * μ)` as
`T → ∞`. -/
theorem tendsto_expectedDeficit_surplus {μ σ : ℝ} (hμ : 0 < μ) (hσ : 0 < σ) :
    Tendsto (fun T : ℝ ↦ expectedDeficitClosedForm μ σ T) atTop (𝓝 (σ ^ 2 / (2 * μ))) := by
  have ha : Tendsto (fun T : ℝ ↦ μ * Real.sqrt T / σ) atTop atTop :=
    (Real.tendsto_sqrt_atTop.const_mul_atTop hμ).atTop_div_const hσ
  have h1 := (((ProbabilityTheory.tendsto_mul_stdNormalPDF_cocompact.mono_left
    atTop_le_cocompact).comp ha).sub
    (tendsto_sq_mul_gaussianQ_atTop.comp ha)).const_mul (σ ^ 2 / μ)
  have h2 := (((ProbabilityTheory.tendsto_stdNormalCDF_atTop.comp ha).const_mul 2).sub_const
    1).const_mul (σ ^ 2 / (2 * μ))
  have hcomb : Tendsto (fun T : ℝ ↦
      (σ ^ 2 / μ) * ((μ * Real.sqrt T / σ) * stdNormalPDF (μ * Real.sqrt T / σ) -
        (μ * Real.sqrt T / σ) ^ 2 * ProbabilityTheory.gaussianQ (μ * Real.sqrt T / σ)) +
      (σ ^ 2 / (2 * μ)) * (2 * stdNormalCDF (μ * Real.sqrt T / σ) - 1))
      atTop (𝓝 (σ ^ 2 / (2 * μ))) := by
    have hsum := h1.add h2
    dsimp only [Function.comp_def] at hsum
    convert hsum using 2
    ring
  refine hcomb.congr' ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with T hT
  exact (expectedDeficitClosedForm_surplus_identity hμ.ne' hσ hT).symm

/-- **Surplus regime ($\mu > 0$) for Brownian deficit**: for any Brownian motion `W`,
`∫ ω, brownianDeficit μ σ W T ω ∂P → σ ^ 2 / (2 * μ)` as `T : ℝ≥0 → ∞`. -/
theorem tendsto_integral_brownianDeficit_surplus {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {W : ℝ≥0 → Ω → ℝ} (hW : IsBrownianReal W P) {μ σ : ℝ} (hμ : 0 < μ) (hσ : 0 < σ) :
    Tendsto (fun T : ℝ≥0 ↦ ∫ ω, brownianDeficit μ σ W T ω ∂P) atTop (𝓝 (σ ^ 2 / (2 * μ))) := by
  refine ((tendsto_expectedDeficit_surplus hμ hσ).comp tendsto_nnreal_coe_atTop).congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ≥0)] with T hT
  exact (integral_brownianDeficit_eq_closedForm hW μ hσ hT).symm

/-- **Deficit regime ($\mu < 0$)**:
`expectedDeficitClosedForm μ σ T - (|μ| * T + σ ^ 2 / (2 * |μ|))` converges to `0` as `T → ∞`. -/
theorem tendsto_expectedDeficit_sub_linear_deficit {μ σ : ℝ} (hμ : μ < 0) (hσ : 0 < σ) :
    Tendsto (fun T : ℝ ↦ expectedDeficitClosedForm μ σ T - (|μ| * T + σ ^ 2 / (2 * |μ|)))
      atTop (𝓝 0) := by
  have habs : |μ| = -μ := abs_of_neg hμ
  have hu : Tendsto (fun T : ℝ ↦ -μ * Real.sqrt T / σ) atTop atTop :=
    (Real.tendsto_sqrt_atTop.const_mul_atTop (neg_pos.mpr hμ)).atTop_div_const hσ
  have h1 := (((ProbabilityTheory.tendsto_mul_stdNormalPDF_cocompact.mono_left
    atTop_le_cocompact).comp hu).sub
    (tendsto_sq_mul_gaussianQ_atTop.comp hu)).const_mul (σ ^ 2 / (-μ))
  have h2 := (ProbabilityTheory.tendsto_gaussianQ_atTop.comp hu).const_mul (σ ^ 2 / (-μ))
  have hcomb : Tendsto (fun T : ℝ ↦
      (σ ^ 2 / (-μ)) * ((-μ * Real.sqrt T / σ) * stdNormalPDF (-μ * Real.sqrt T / σ) -
        (-μ * Real.sqrt T / σ) ^ 2 * ProbabilityTheory.gaussianQ (-μ * Real.sqrt T / σ)) -
      (σ ^ 2 / (-μ)) * ProbabilityTheory.gaussianQ (-μ * Real.sqrt T / σ))
      atTop (𝓝 0) := by
    simpa using h1.sub h2
  refine hcomb.congr' ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with T hT
  have hid := expectedDeficitClosedForm_deficit_identity hμ hσ hT
  dsimp only at hid ⊢
  rw [habs]
  linear_combination -hid

/-- **Deficit regime ($\mu < 0$) for Brownian deficit**: for any Brownian motion `W`,
`∫ ω, brownianDeficit μ σ W T ω ∂P - (|μ| * T + σ ^ 2 / (2 * |μ|)) → 0` as `T : ℝ≥0 → ∞`. -/
theorem tendsto_integral_brownianDeficit_sub_linear_deficit {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ} (hW : IsBrownianReal W P) {μ σ : ℝ} (hμ : μ < 0)
    (hσ : 0 < σ) :
    Tendsto
      (fun T : ℝ≥0 ↦ (∫ ω, brownianDeficit μ σ W T ω ∂P) - (|μ| * (T : ℝ) + σ ^ 2 / (2 * |μ|)))
      atTop (𝓝 0) := by
  have hcomp := (tendsto_expectedDeficit_sub_linear_deficit hμ hσ).comp tendsto_nnreal_coe_atTop
  refine hcomp.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ≥0)] with T hT
  exact congrArg (fun x ↦ x - (|μ| * (T : ℝ) + σ ^ 2 / (2 * |μ|)))
    (integral_brownianDeficit_eq_closedForm hW μ hσ hT).symm

/-- Linear asymptotic rate in the deficit regime ($\mu < 0$, `general.tex` lines 129–132):
for any Brownian motion `W` and $\sigma > 0$, $\mathbb{E}[D_T] / T \to |\mu|$ as $T \to \infty$. -/
theorem tendsto_integral_brownianDeficit_div_atTop_of_neg {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ} (hW : IsBrownianReal W P) {μ σ : ℝ} (hμ : μ < 0)
    (hσ : 0 < σ) :
    Tendsto (fun T : ℝ≥0 ↦ (∫ ω, brownianDeficit μ σ W T ω ∂P) / (T : ℝ)) atTop (𝓝 |μ|) := by
  have h1 := (tendsto_integral_brownianDeficit_sub_linear_deficit hW hμ hσ).div_atTop
    tendsto_nnreal_coe_atTop
  have h2 := tendsto_const_nhds (x := σ ^ 2 / (2 * |μ|)).div_atTop tendsto_nnreal_coe_atTop
  have hcomb := (tendsto_const_nhds (x := |μ|).add h1).add h2
  rw [add_zero, add_zero] at hcomb
  refine hcomb.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ≥0)] with T hT
  have hT_ne : (T : ℝ) ≠ 0 := (NNReal.coe_pos.mpr hT).ne'
  have hμ_ne : |μ| ≠ 0 := abs_ne_zero.mpr hμ.ne
  field_simp [hT_ne, hμ_ne]
  ring

/-- **Critical regime ($\mu = 0$, `\eqref{eq:critical_myopic}`)**: at zero drift, the expected
deficit equals $\sigma \sqrt{2T / \pi}$ identically for every `σ > 0` and `T > 0`. -/
theorem integral_brownianDeficit_zero {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {W : ℝ≥0 → Ω → ℝ} (hW : IsBrownianReal W P) {σ : ℝ} (hσ : 0 < σ) {T : ℝ≥0} (hT : 0 < T) :
    ∫ ω, brownianDeficit 0 σ W T ω ∂P = σ * Real.sqrt (2 * (T : ℝ) / Real.pi) := by
  rw [integral_brownianDeficit_eq_closedForm hW 0 hσ hT, expectedDeficitClosedForm_zero]

/-- **Theorem 2 (`\label{thm:EDT_regimes}`, `\eqref{eq:EDT_regimes}`)**: asymptotic scaling of the
expected drifted Brownian deficit across all three drift regimes ($\mu > 0$, $\mu < 0$, and
$\mu = 0$). -/
theorem expectedDeficit_regimes {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {W : ℝ≥0 → Ω → ℝ} (hW : IsBrownianReal W P) {σ : ℝ} (hσ : 0 < σ) :
    (∀ {μ : ℝ}, 0 < μ →
      Tendsto (fun T : ℝ≥0 ↦ ∫ ω, brownianDeficit μ σ W T ω ∂P) atTop (𝓝 (σ ^ 2 / (2 * μ)))) ∧
    (∀ {μ : ℝ}, μ < 0 →
      Tendsto
        (fun T : ℝ≥0 ↦ (∫ ω, brownianDeficit μ σ W T ω ∂P) - (|μ| * (T : ℝ) + σ ^ 2 / (2 * |μ|)))
        atTop (𝓝 0)) ∧
    (∀ {T : ℝ≥0}, 0 < T →
      ∫ ω, brownianDeficit 0 σ W T ω ∂P = σ * Real.sqrt (2 * (T : ℝ) / Real.pi)) :=
  ⟨fun hμ ↦ tendsto_integral_brownianDeficit_surplus hW hμ hσ,
   fun hμ ↦ tendsto_integral_brownianDeficit_sub_linear_deficit hW hμ hσ,
   fun hT ↦ integral_brownianDeficit_zero hW hσ hT⟩

end DriftRegimes

/-! ### Normalized reserve deviation vs. relative mean-variance ratio $\kappa$ -/

section FluctuationDeviation

/-- Relative mean-variance ratio $\kappa = \mu T / (\sigma \sqrt{2T / \pi})$ comparing linear
drift against the critical diffusive fluctuation scale (`\label{fig:fluctuation_deviation}`). -/
def relativeMeanVarianceRatio (μ σ T : ℝ) : ℝ :=
  μ * T / (σ * Real.sqrt (2 * T / Real.pi))

/-- Definitional expansion of `relativeMeanVarianceRatio`. -/
theorem relativeMeanVarianceRatio_def (μ σ T : ℝ) :
    relativeMeanVarianceRatio μ σ T = μ * T / (σ * Real.sqrt (2 * T / Real.pi)) := rfl

/-- At zero drift, the relative mean-variance ratio vanishes:
`relativeMeanVarianceRatio 0 σ T = 0`. -/
@[simp]
theorem relativeMeanVarianceRatio_zero (σ T : ℝ) :
    relativeMeanVarianceRatio 0 σ T = 0 := by
  simp [relativeMeanVarianceRatio_def]

/-- Normalized finite-horizon reserve deviation from drift-only scaling,
$(\mathbb{E}[D_T] - (-\mu)^+ T) / (\sigma \sqrt{2T / \pi})$
(`\label{fig:fluctuation_deviation}`). -/
def normalizedReserveDeviation (μ σ T : ℝ) : ℝ :=
  (expectedDeficitClosedForm μ σ T - max 0 (-μ) * T) / (σ * Real.sqrt (2 * T / Real.pi))

/-- Definitional expansion of `normalizedReserveDeviation`. -/
theorem normalizedReserveDeviation_def (μ σ T : ℝ) :
    normalizedReserveDeviation μ σ T =
      (expectedDeficitClosedForm μ σ T - max 0 (-μ) * T) / (σ * Real.sqrt (2 * T / Real.pi)) := rfl

/-- At criticality ($\mu = 0$, $\kappa = 0$), the normalized reserve deviation equals $1$. -/
@[simp]
theorem normalizedReserveDeviation_zero {σ T : ℝ} (hσ : 0 < σ) (hT : 0 < T) :
    normalizedReserveDeviation 0 σ T = 1 := by
  have hden : σ * Real.sqrt (2 * T / Real.pi) ≠ 0 := by positivity
  rw [normalizedReserveDeviation_def, expectedDeficitClosedForm_zero]
  simp only [neg_zero, max_self, zero_mul, sub_zero]
  exact div_self hden

private lemma normalizedReserveDeviation_neg_of_pos {μ : ℝ} (hμ : 0 < μ) (σ T : ℝ) :
    normalizedReserveDeviation (-μ) σ T = normalizedReserveDeviation μ σ T := by
  have hneg_ne : -μ ≠ 0 := neg_ne_zero.mpr hμ.ne'
  rw [normalizedReserveDeviation_def, normalizedReserveDeviation_def,
    expectedDeficitClosedForm_of_ne_zero hneg_ne, expectedDeficitClosedForm_of_ne_zero hμ.ne',
    neg_neg, max_eq_right hμ.le, max_eq_left (neg_nonpos.mpr hμ.le), zero_mul, sub_zero]
  have harg : -μ * Real.sqrt T / σ = -(μ * Real.sqrt T / σ) := by ring
  rw [harg, ProbabilityTheory.stdNormalPDF_neg, ProbabilityTheory.stdNormalCDF_neg]
  congr 1
  field_simp [hμ.ne']
  ring

/-- Even symmetry of `normalizedReserveDeviation` under drift sign reversal $\mu \mapsto -\mu$
($\kappa \mapsto -\kappa$, `general.tex` lines 152–161 and `figs/dev_vs_kappa.png`). -/
theorem normalizedReserveDeviation_neg (μ σ T : ℝ) :
    normalizedReserveDeviation (-μ) σ T = normalizedReserveDeviation μ σ T := by
  rcases lt_trichotomy μ 0 with hμ | rfl | hμ
  · simpa using (normalizedReserveDeviation_neg_of_pos (neg_pos.mpr hμ) σ T).symm
  · simp
  · exact normalizedReserveDeviation_neg_of_pos hμ σ T

private def deviationProfileAux (a : ℝ) : ℝ :=
  a * stdNormalPDF a + (1 - a ^ 2) * ProbabilityTheory.gaussianQ a

private lemma hasDerivAt_deviationProfileAux (a : ℝ) :
    HasDerivAt deviationProfileAux (-2 * a * ProbabilityTheory.gaussianQ a) a := by
  have h1 := (hasDerivAt_id' a).mul (ProbabilityTheory.hasDerivAt_stdNormalPDF a)
  have hpoly : HasDerivAt (fun x : ℝ ↦ 1 - x ^ 2) (-2 * a) a := by
    have hsq : HasDerivAt (fun x : ℝ ↦ x ^ 2) (2 * a) a := by simpa using hasDerivAt_pow 2 a
    exact ((hasDerivAt_const a (1 : ℝ)).sub hsq).congr_deriv (by ring)
  have hq : HasDerivAt ProbabilityTheory.gaussianQ (-stdNormalPDF a) a := by
    rw [ProbabilityTheory.stdNormalPDF_def]
    exact ProbabilityTheory.hasDerivAt_gaussianQ a
  refine (h1.add (hpoly.mul hq)).congr_deriv ?_
  ring

private lemma two_mul_deviationProfileAux_sub_one_lt_zero {a : ℝ} (ha : 0 < a) :
    2 * deviationProfileAux a - 1 < 0 := by
  have hanti : StrictAntiOn deviationProfileAux (Set.Ici 0) := by
    refine strictAntiOn_of_deriv_neg (convex_Ici 0)
      (fun x _ ↦ (hasDerivAt_deviationProfileAux x).continuousAt.continuousWithinAt) fun x hx ↦ ?_
    rw [interior_Ici] at hx
    rw [(hasDerivAt_deviationProfileAux x).deriv]
    have hq : 0 < ProbabilityTheory.gaussianQ x := ProbabilityTheory.gaussianQ_pos x
    have hx_pos : 0 < x := hx
    nlinarith
  have hlt : deviationProfileAux a < deviationProfileAux 0 := hanti le_rfl ha.le ha
  have h0 : deviationProfileAux 0 = 1 / 2 := by
    simp [deviationProfileAux, ProbabilityTheory.gaussianQ_zero]
  linarith

private def normalizedDeviationShape (a : ℝ) : ℝ :=
  stdNormalPDF a - a * ProbabilityTheory.gaussianQ a + (2 * stdNormalCDF a - 1) / (2 * a)

private lemma hasDerivAt_normalizedDeviationShape {a : ℝ} (ha : a ≠ 0) :
    HasDerivAt normalizedDeviationShape ((2 * deviationProfileAux a - 1) / (2 * a ^ 2)) a := by
  have h2a : 2 * a ≠ 0 := mul_ne_zero two_ne_zero ha
  have hq : HasDerivAt ProbabilityTheory.gaussianQ (-stdNormalPDF a) a := by
    rw [ProbabilityTheory.stdNormalPDF_def]
    exact ProbabilityTheory.hasDerivAt_gaussianQ a
  have hnum : HasDerivAt (fun x : ℝ ↦ 2 * stdNormalCDF x - 1) (2 * stdNormalPDF a) a := by
    simpa using ((ProbabilityTheory.hasDerivAt_stdNormalCDF a).const_mul 2).sub_const 1
  have hden : HasDerivAt (fun x : ℝ ↦ 2 * x) 2 a := by
    simpa using (hasDerivAt_id' a).const_mul 2
  refine (((ProbabilityTheory.hasDerivAt_stdNormalPDF a).sub
    ((hasDerivAt_id' a).mul hq)).add (hnum.div hden h2a)).congr_deriv ?_
  dsimp only [deviationProfileAux]
  rw [gaussianQ_eq_one_sub_stdNormalCDF]
  field_simp [ha]
  ring

private lemma normalizedReserveDeviation_eq_shape_of_pos {μ σ T : ℝ} (hμ : 0 < μ) (hσ : 0 < σ)
    (hT : 0 < T) :
    normalizedReserveDeviation μ σ T =
      (Real.sqrt T / Real.sqrt (2 * T / Real.pi)) *
        normalizedDeviationShape (μ * Real.sqrt T / σ) := by
  rw [normalizedReserveDeviation_def, max_eq_left (neg_nonpos.mpr hμ.le), zero_mul, sub_zero,
    expectedDeficitClosedForm_eq_scaled hμ.ne' hσ hT]
  dsimp only [normalizedDeviationShape]
  field_simp [hσ.ne']

/-- Strict decrease of `normalizedReserveDeviation` on the surplus half-line $\mu \ge 0$
($\kappa \ge 0$, `general.tex` lines 152–161 and `figs/dev_vs_kappa.png`): for $\sigma > 0$ and
$T > 0$, the normalized deviation strictly decreases as $\mu$ increases from $0$ to $+\infty$. -/
theorem strictAntiOn_normalizedReserveDeviation_Ici {σ T : ℝ} (hσ : 0 < σ) (hT : 0 < T) :
    StrictAntiOn (fun μ : ℝ ↦ normalizedReserveDeviation μ σ T) (Set.Ici 0) := by
  have hshape : StrictAntiOn normalizedDeviationShape (Set.Ioi 0) := by
    refine strictAntiOn_of_deriv_neg (convex_Ioi 0) (fun a ha ↦ ?_) fun a ha ↦ ?_
    · exact (hasDerivAt_normalizedDeviationShape
        (Set.mem_Ioi.mp ha).ne').continuousAt.continuousWithinAt
    · rw [interior_Ioi] at ha
      have ha_pos : 0 < a := ha
      rw [(hasDerivAt_normalizedDeviationShape ha_pos.ne').deriv]
      exact div_neg_of_neg_of_pos (two_mul_deviationProfileAux_sub_one_lt_zero ha_pos)
        (by positivity)
  have hfactor : 0 < Real.sqrt T / Real.sqrt (2 * T / Real.pi) := by positivity
  have hioi : StrictAntiOn (fun μ : ℝ ↦ normalizedReserveDeviation μ σ T) (Set.Ioi 0) := by
    intro x hx y hy hxy
    dsimp only
    rw [normalizedReserveDeviation_eq_shape_of_pos hx hσ hT,
      normalizedReserveDeviation_eq_shape_of_pos hy hσ hT]
    refine mul_lt_mul_of_pos_left (hshape ?_ ?_ ?_) hfactor
    · exact div_pos (mul_pos hx (Real.sqrt_pos.mpr hT)) hσ
    · exact div_pos (mul_pos hy (Real.sqrt_pos.mpr hT)) hσ
    · exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_right hxy (Real.sqrt_pos.mpr hT)) hσ
  have hcont0 : ContinuousAt (fun μ : ℝ ↦ normalizedReserveDeviation μ σ T) 0 := by
    have hnum : Tendsto (fun μ : ℝ ↦ expectedDeficitClosedForm μ σ T - max 0 (-μ) * T)
        (𝓝 0) (𝓝 (expectedDeficitClosedForm 0 σ T - max 0 (-0) * T)) :=
      (tendsto_expectedDeficitClosedForm_nhds_zero hσ hT).sub
        (((continuous_const.max continuous_neg).mul continuous_const).continuousAt.tendsto)
    exact hnum.div_const (σ * Real.sqrt (2 * T / Real.pi))
  intro x hx y hy hxy
  rcases eq_or_lt_of_le (Set.mem_Ici.mp hx) with rfl | hx_pos
  · have hy_pos : 0 < y := hxy
    have hhalf_pos : 0 < y / 2 := half_pos hy_pos
    have hseq : Tendsto (fun n : ℕ ↦ (y / 2) / ((n : ℝ) + 1)) atTop (𝓝 0) := by
      simpa using tendsto_const_nhds.div_atTop
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have h2 : normalizedReserveDeviation (y / 2) σ T ≤ normalizedReserveDeviation 0 σ T := by
      refine ge_of_tendsto (hcont0.tendsto.comp hseq) ?_
      filter_upwards with n
      have hterm_pos : 0 < (y / 2) / ((n : ℝ) + 1) := by positivity
      have hterm_le : (y / 2) / ((n : ℝ) + 1) ≤ y / 2 :=
        div_le_self hhalf_pos.le (by linarith [Nat.cast_nonneg (α := ℝ) n])
      exact hioi.antitoneOn hterm_pos hhalf_pos hterm_le
    linarith [hioi hhalf_pos hy_pos (half_lt_self hy_pos)]
  · exact hioi hx_pos (hx_pos.trans hxy) hxy

/-- Strict peak at criticality ($\mu = 0$, `general.tex` lines 152–161 and
`figs/dev_vs_kappa.png`): for $\sigma > 0$, $T > 0$, and $\mu \neq 0$,
`normalizedReserveDeviation μ σ T < 1`. -/
theorem normalizedReserveDeviation_lt_one_of_ne_zero {μ σ T : ℝ} (hμ : μ ≠ 0) (hσ : 0 < σ)
    (hT : 0 < T) :
    normalizedReserveDeviation μ σ T < 1 := by
  rcases lt_trichotomy μ 0 with hμ_neg | rfl | hμ_pos
  · rw [← normalizedReserveDeviation_neg, ← normalizedReserveDeviation_zero hσ hT]
    exact strictAntiOn_normalizedReserveDeviation_Ici hσ hT le_rfl (neg_nonneg.mpr hμ_neg.le)
      (neg_pos.mpr hμ_neg)
  · exact absurd rfl hμ
  · rw [← normalizedReserveDeviation_zero hσ hT]
    exact strictAntiOn_normalizedReserveDeviation_Ici hσ hT le_rfl hμ_pos.le hμ_pos

/-- Non-negativity of `normalizedReserveDeviation` across all drifts $\mu \in \mathbb{R}$ for
$\sigma > 0$ and $T > 0$. -/
theorem normalizedReserveDeviation_nonneg {μ σ T : ℝ} (hσ : 0 < σ) (hT : 0 < T) :
    0 ≤ normalizedReserveDeviation μ σ T := by
  have hden : 0 < σ * Real.sqrt (2 * T / Real.pi) := by positivity
  rw [normalizedReserveDeviation_def]
  refine div_nonneg (sub_nonneg.mpr ?_) hden.le
  rcases lt_trichotomy μ 0 with hμ | rfl | hμ
  · rw [max_eq_right (neg_nonneg.mpr hμ.le), ← sub_nonneg,
      expectedDeficitClosedForm_deficit_identity hμ hσ hT.le]
    set u : ℝ := -μ * Real.sqrt T / σ
    have hu : 0 < u := div_pos (mul_pos (neg_pos.mpr hμ) (Real.sqrt_pos.mpr hT)) hσ
    have hgordon : u * ProbabilityTheory.gaussianQ u < stdNormalPDF u := by
      rw [ProbabilityTheory.stdNormalPDF_def]
      exact ProbabilityTheory.mul_gaussianQ_lt_gaussianPDFReal u
    have hq_half : ProbabilityTheory.gaussianQ u < 1 / 2 := by
      rw [← ProbabilityTheory.gaussianQ_zero]; exact ProbabilityTheory.strictAnti_gaussianQ hu
    have h1 : 0 ≤ (σ ^ 2 / (-μ)) *
        (u * stdNormalPDF u - u ^ 2 * ProbabilityTheory.gaussianQ u) := by
      have : 0 ≤ u * (stdNormalPDF u - u * ProbabilityTheory.gaussianQ u) :=
        mul_nonneg hu.le (sub_nonneg.mpr hgordon.le)
      have hpos : 0 < σ ^ 2 / (-μ) := div_pos (sq_pos_of_pos hσ) (neg_pos.mpr hμ)
      nlinarith
    have h2 : 0 ≤ (σ ^ 2 / (2 * (-μ))) * (1 - 2 * ProbabilityTheory.gaussianQ u) :=
      mul_nonneg (div_nonneg (sq_pos_of_pos hσ).le (by linarith)) (by linarith)
    linarith
  · simp only [neg_zero, max_self, zero_mul, expectedDeficitClosedForm_zero]
    positivity
  · rw [max_eq_left (neg_nonpos.mpr hμ.le), zero_mul]
    let T₀ : ℝ≥0 := ⟨T, hT.le⟩
    have hT₀ : 0 < T₀ := Subtype.mk_lt_mk.mpr hT
    change 0 ≤ expectedDeficitClosedForm μ σ (T₀ : ℝ)
    rw [← integral_brownianDeficit_eq_closedForm isBrownianReal_gluedWienerProcess μ hσ hT₀]
    exact integral_nonneg (brownianDeficit_nonneg μ σ gluedWienerProcess T₀)

/-- Decay of `normalizedReserveDeviation` in the surplus limit $\mu \to +\infty$ for fixed
$\sigma > 0$ and $T > 0$. -/
theorem tendsto_normalizedReserveDeviation_atTop {σ T : ℝ} (hσ : 0 < σ) (hT : 0 < T) :
    Tendsto (fun μ : ℝ ↦ normalizedReserveDeviation μ σ T) atTop (𝓝 0) := by
  have ha : Tendsto (fun μ : ℝ ↦ μ * Real.sqrt T / σ) atTop atTop :=
    (tendsto_id.atTop_mul_const (Real.sqrt_pos.mpr hT)).atTop_div_const hσ
  have h1 := (tendsto_const_nhds (x := σ ^ 2).div_atTop tendsto_id).mul
    (((ProbabilityTheory.tendsto_mul_stdNormalPDF_cocompact.mono_left
      atTop_le_cocompact).comp ha).sub (tendsto_sq_mul_gaussianQ_atTop.comp ha))
  have h2 := (tendsto_const_nhds (x := σ ^ 2).div_atTop
    (tendsto_id.const_mul_atTop zero_lt_two)).mul
    (((ProbabilityTheory.tendsto_stdNormalCDF_atTop.comp ha).const_mul 2).sub_const 1)
  have hcomb : Tendsto (fun μ : ℝ ↦
      ((σ ^ 2 / μ) * ((μ * Real.sqrt T / σ) * stdNormalPDF (μ * Real.sqrt T / σ) -
        (μ * Real.sqrt T / σ) ^ 2 * ProbabilityTheory.gaussianQ (μ * Real.sqrt T / σ)) +
       (σ ^ 2 / (2 * μ)) * (2 * stdNormalCDF (μ * Real.sqrt T / σ) - 1)) /
        (σ * Real.sqrt (2 * T / Real.pi)))
      atTop (𝓝 0) := by
    simpa using (h1.add h2).div_const (σ * Real.sqrt (2 * T / Real.pi))
  refine hcomb.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with μ hμ
  rw [normalizedReserveDeviation_def, max_eq_left (neg_nonpos.mpr hμ.le), zero_mul, sub_zero,
    expectedDeficitClosedForm_surplus_identity hμ.ne' hσ hT.le]

/-- Decay of `normalizedReserveDeviation` in the deficit limit $\mu \to -\infty$ for fixed
$\sigma > 0$ and $T > 0$. -/
theorem tendsto_normalizedReserveDeviation_atBot {σ T : ℝ} (hσ : 0 < σ) (hT : 0 < T) :
    Tendsto (fun μ : ℝ ↦ normalizedReserveDeviation μ σ T) atBot (𝓝 0) :=
  ((tendsto_normalizedReserveDeviation_atTop hσ hT).comp tendsto_neg_atBot_atTop).congr
    (fun μ ↦ normalizedReserveDeviation_neg μ σ T)

/-- Scaling invariance of `normalizedReserveDeviation` (`general.tex` line 152 and
`figs/dev_vs_kappa.png`): for positive parameters `σ₁, T₁, σ₂, T₂ > 0`, if two parameter tuples
share the same relative mean-variance ratio $\kappa = \mu T / (\sigma \sqrt{2T/\pi})$, they yield
the exact same normalized reserve deviation. -/
theorem normalizedReserveDeviation_eq_of_relativeMeanVarianceRatio_eq
    {μ₁ σ₁ T₁ μ₂ σ₂ T₂ : ℝ} (hσ₁ : 0 < σ₁) (hT₁ : 0 < T₁) (hσ₂ : 0 < σ₂) (hT₂ : 0 < T₂)
    (hκ : relativeMeanVarianceRatio μ₁ σ₁ T₁ = relativeMeanVarianceRatio μ₂ σ₂ T₂) :
    normalizedReserveDeviation μ₁ σ₁ T₁ = normalizedReserveDeviation μ₂ σ₂ T₂ := by
  have hratio : ∀ (μ σ T : ℝ), 0 < σ → 0 < T →
      relativeMeanVarianceRatio μ σ T =
        (μ * Real.sqrt T / σ) / Real.sqrt (2 / Real.pi) := by
    intro μ σ T hσ hT
    rw [relativeMeanVarianceRatio_def, Real.sqrt_div (by positivity),
      Real.sqrt_mul zero_le_two, Real.sqrt_div zero_le_two]
    have hsT : Real.sqrt T ≠ 0 := (Real.sqrt_pos.mpr hT).ne'
    have hs2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr two_pos).ne'
    have hspi : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
    field_simp [hσ.ne', hsT, hs2, hspi]
    rw [Real.sq_sqrt hT.le]
  have hpref : ∀ T : ℝ, 0 < T →
      Real.sqrt T / Real.sqrt (2 * T / Real.pi) = Real.sqrt Real.pi / Real.sqrt 2 := by
    intro T hT
    rw [Real.sqrt_div (by positivity), Real.sqrt_mul zero_le_two]
    have hsT : Real.sqrt T ≠ 0 := (Real.sqrt_pos.mpr hT).ne'
    field_simp [hsT]
  have ha : μ₁ * Real.sqrt T₁ / σ₁ = μ₂ * Real.sqrt T₂ / σ₂ := by
    rw [hratio μ₁ σ₁ T₁ hσ₁ hT₁, hratio μ₂ σ₂ T₂ hσ₂ hT₂] at hκ
    have hden : Real.sqrt (2 / Real.pi) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
    exact (div_left_inj₀ hden).mp hκ
  have hc₂ : 0 < Real.sqrt T₂ / σ₂ := div_pos (Real.sqrt_pos.mpr hT₂) hσ₂
  rcases lt_trichotomy μ₁ 0 with hμ₁ | rfl | hμ₁
  · have hprod : μ₂ * Real.sqrt T₂ / σ₂ < 0 := by
      rw [← ha]; exact div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos hμ₁ (Real.sqrt_pos.mpr hT₁)) hσ₁
    have hμ₂ : μ₂ < 0 := by
      by_contra h
      have hge : 0 ≤ μ₂ := le_of_not_gt h
      have : 0 ≤ μ₂ * Real.sqrt T₂ / σ₂ := div_nonneg (mul_nonneg hge (Real.sqrt_nonneg T₂)) hσ₂.le
      linarith
    rw [← normalizedReserveDeviation_neg μ₁, ← normalizedReserveDeviation_neg μ₂,
      normalizedReserveDeviation_eq_shape_of_pos (neg_pos.mpr hμ₁) hσ₁ hT₁,
      normalizedReserveDeviation_eq_shape_of_pos (neg_pos.mpr hμ₂) hσ₂ hT₂,
      hpref T₁ hT₁, hpref T₂ hT₂,
      show -μ₁ * Real.sqrt T₁ / σ₁ = -μ₂ * Real.sqrt T₂ / σ₂ by linear_combination -ha]
  · have hzero : μ₂ * (Real.sqrt T₂ / σ₂) = 0 := by
      calc
        μ₂ * (Real.sqrt T₂ / σ₂) = μ₂ * Real.sqrt T₂ / σ₂ := by ring
        _ = 0 * Real.sqrt T₁ / σ₁ := ha.symm
        _ = 0 := by ring
    have hμ₂ : μ₂ = 0 := (mul_eq_zero.mp hzero).resolve_right hc₂.ne'
    subst hμ₂
    rw [normalizedReserveDeviation_zero hσ₁ hT₁, normalizedReserveDeviation_zero hσ₂ hT₂]
  · have hprod : 0 < μ₂ * Real.sqrt T₂ / σ₂ := by
      rw [← ha]; exact div_pos (mul_pos hμ₁ (Real.sqrt_pos.mpr hT₁)) hσ₁
    have hμ₂ : 0 < μ₂ := by
      by_contra h
      have hle : μ₂ ≤ 0 := le_of_not_gt h
      have : μ₂ * Real.sqrt T₂ / σ₂ ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg hle (Real.sqrt_nonneg T₂))
          hσ₂.le
      linarith
    rw [normalizedReserveDeviation_eq_shape_of_pos hμ₁ hσ₁ hT₁,
      normalizedReserveDeviation_eq_shape_of_pos hμ₂ hσ₂ hT₂,
      hpref T₁ hT₁, hpref T₂ hT₂, ha]

end FluctuationDeviation

/-! ### Non-vacuity witness across all three drift regimes -/

section Witness

/-- Concrete non-vacuity witness on `gluedWienerProcess` at $\sigma = 1$ and $T = 1$, verifying
exact finite-horizon expected deficits in the surplus ($\mu = 1$), deficit ($\mu = -1$), and
critical ($\mu = 0$) regimes. -/
theorem exists_deficit_regimes_witness :
    ∃ (T : ℝ≥0), 0 < T ∧
      (∫ ω, brownianDeficit 1 1 gluedWienerProcess T ω ∂stdWienerInfinitePi =
        stdNormalPDF 1 - (1 - stdNormalCDF 1) + (1 / 2) * (2 * stdNormalCDF 1 - 1)) ∧
      (∫ ω, brownianDeficit (-1) 1 gluedWienerProcess T ω ∂stdWienerInfinitePi =
        stdNormalPDF (-1) + (1 - stdNormalCDF (-1)) - (1 / 2) * (2 * stdNormalCDF (-1) - 1)) ∧
      (∫ ω, brownianDeficit 0 1 gluedWienerProcess T ω ∂stdWienerInfinitePi =
        Real.sqrt (2 / Real.pi)) := by
  refine ⟨1, zero_lt_one, ?_, ?_, ?_⟩
  · rw [integral_brownianDeficit_eq_closedForm isBrownianReal_gluedWienerProcess 1
      zero_lt_one zero_lt_one, expectedDeficitClosedForm_of_ne_zero one_ne_zero]
    norm_num
  · rw [integral_brownianDeficit_eq_closedForm isBrownianReal_gluedWienerProcess (-1)
      zero_lt_one zero_lt_one, expectedDeficitClosedForm_of_ne_zero (by norm_num)]
    norm_num
    ring
  · rw [integral_brownianDeficit_zero isBrownianReal_gluedWienerProcess zero_lt_one zero_lt_one]
    norm_num

end Witness

end Papers.arxiv_2601_00823

end
