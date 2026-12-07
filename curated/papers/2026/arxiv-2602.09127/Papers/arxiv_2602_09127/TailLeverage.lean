module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lei You, "Epistemic Throughput: Fundamental
   Limits of Attention-Constrained Inference", arXiv:2602.09127 (v1),
   https://arxiv.org/abs/2602.09127v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.GaussianTail.MillsRatio
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Papers.arxiv_2602_09127.OrderQuantiles
public import TauCeti.Probability.Distributions.Gaussian.Moments
public import TauCeti.Probability.Distributions.Pareto.Basic

import TauCeti.Probability.Quantile.Map

/-!
# Haystack Regime and Tail Leverage for Gaussian and Pareto Scores

Logarithmic and polynomial upper-tail leverage asymptotics for standardized screening scores in the
haystack regime ($\alpha = B / K \to 0^+$), together with standard normal and standardized Pareto
regularity checks (`arXiv:2602.09127v1`).

## Main declarations

- `Papers.arxiv_2602_09127.nullSingletonClass_gaussianReal_zero_one`,
  `integrable_id_gaussianReal_zero_one`, `integral_id_gaussianReal_zero_one`,
  `integral_sq_gaussianReal_zero_one`, `integrable_abs_pow_three_gaussianReal_zero_one`: atomless
  regularity and first three moments of $\mathcal{N}(0, 1)$.
- `Papers.arxiv_2602_09127.gaussianQ_upperQuantileLevel`,
  `tailMean_gaussianReal_eq_pdf_div`, `tailMean_gaussianReal_eq_inv_millsRatio`,
  `upperQuantileLevel_gaussianReal_pos`, `upperQuantileLevel_lt_tailMean_gaussianReal`,
  `tailMean_gaussianReal_lt_upperQuantileLevel_add_inv`: truncated-normal tail-mean identity and
  Mills-ratio sandwich.
- `Papers.arxiv_2602_09127.tendsto_upperQuantileLevel_gaussianReal`,
  `tendsto_tailMean_gaussianReal`, `tendsto_tailMeanRV_gaussian`,
  `tendsto_tailMean_gaussianReal_logb_two_scaled`,
  `tendsto_tailMeanRV_gaussian_logb_two_scaled`, `tendsto_tailMean_gaussianReal_logb_two`,
  `not_tendsto_tailMean_gaussianReal_logb_two_one`: Gaussian quantile and tail-mean asymptotics in
  natural and base-$2$ logarithms, plus the base-$2$ discrepancy witness.
- `Papers.arxiv_2602_09127.map_eq_paretoMeasure_of_tail`,
  `tail_eq_of_map_eq_paretoMeasure`, `integral_paretoStandardized_eq_zero`,
  `integral_paretoStandardized_sq_eq_one`, `integrable_abs_pow_three_paretoStandardized`,
  `nullSingletonClass_map_paretoStandardized`, `tailMeanRV_pareto_eq`,
  `tendsto_tailMeanRV_pareto`, `tendsto_tailMean_map_pareto`: Pareto tail characterization,
  moment/atomless regularity for $\nu > 3$, exact closed-form upper-tail mean, and polynomial tail
  leverage asymptotics.

## Source correspondence

- `sections/theory.tex`: Gaussian tail leverage `\label{prop:gaussian-tail}`, Pareto tail
  leverage `\label{prop:pareto-tail}`.
- `sections/appendices.tex`: Proof of Gaussian tail leverage and proof of Pareto tail leverage.

## Formalization Notes

- Base-$2$ vs. natural logarithm in `\label{prop:gaussian-tail}` (`sections/theory.tex:11-12`,
  `sections/appendices.tex:9`, and `sections/theory.tex:231-241`): the paper states globally that
  all logarithms $\log$ are base $2$ (`\ln` for natural logarithms), whereas the derivation in
  `sections/appendices.tex:529-538` takes natural logarithms of $e^{-q_\alpha^2/2}$, yielding
  $m_G(\alpha) \sim \sqrt{2 \ln(1/\alpha)} = \sqrt{2 \ln 2 \cdot \log_2(1/\alpha)}$. Under literal
  base-$2$ $\log_2$, the ratio $m_G(\alpha) / \sqrt{2 \log_2(1/\alpha)}$ converges to
  $\sqrt{\ln 2} \neq 1$ (`tendsto_tailMean_gaussianReal_logb_two`,
  `not_tendsto_tailMean_gaussianReal_logb_two_one`). Both the natural-logarithm statement and the
  explicitly scaled base-$2$ statement are proved here.
-/

public section

namespace Papers.arxiv_2602_09127

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal Topology

section StandardNormalRegularity

/-- The standard normal law $\mathcal{N}(0, 1)$ has no atoms. -/
theorem nullSingletonClass_gaussianReal_zero_one :
    NullSingletonClass (gaussianReal 0 1) :=
  nullSingletonClass_gaussianReal one_ne_zero

/-- Scoped atomless instance for $\mathcal{N}(0, 1)$. -/
scoped instance instNullSingletonClassGaussianRealZeroOne :
    NullSingletonClass (gaussianReal 0 1) :=
  nullSingletonClass_gaussianReal_zero_one

/-- The identity map is integrable under $\mathcal{N}(0, 1)$. -/
theorem integrable_id_gaussianReal_zero_one :
    Integrable id (gaussianReal 0 1) :=
  (memLp_id_gaussianReal 1).integrable le_rfl

/-- The standard normal law $\mathcal{N}(0, 1)$ has mean $0$. -/
theorem integral_id_gaussianReal_zero_one :
    ∫ x, x ∂gaussianReal 0 1 = 0 :=
  integral_id_gaussianReal

/-- The standard normal law $\mathcal{N}(0, 1)$ has second moment $1$. -/
theorem integral_sq_gaussianReal_zero_one :
    ∫ x, x ^ 2 ∂gaussianReal 0 1 = 1 := by
  simpa using TauCeti.Probability.integral_sq_gaussianReal 0 1

/-- The absolute third moment $\int |x|^3 \, d\mathcal{N}(0, 1)$ is finite. -/
theorem integrable_abs_pow_three_gaussianReal_zero_one :
    Integrable (fun x : ℝ ↦ |x| ^ 3) (gaussianReal 0 1) := by
  simpa [Real.norm_eq_abs] using (memLp_id_gaussianReal 3).integrable_norm_rpow
    (by norm_num : (3 : ℝ≥0∞) ≠ 0) (by norm_num : (3 : ℝ≥0∞) ≠ ∞)

end StandardNormalRegularity

section GaussianTailLeverage

/-- At any verification fraction $\alpha \in (0, 1)$, the standard normal upper-tail function
evaluates to $\alpha$ at $q_\alpha = \mathrm{upperQuantileLevel}\,(\mathcal{N}(0, 1))\,\alpha$. -/
theorem gaussianQ_upperQuantileLevel {α : ℝ} (hα : α ∈ Set.Ioo 0 1) :
    gaussianQ (upperQuantileLevel (gaussianReal 0 1) α) = α := by
  rw [gaussianQ_eq_one_sub_cdf, upperQuantileLevel_def,
    (gaussianReal 0 1).cdf_quantile_of_noAtoms (sub_pos.2 hα.2) (sub_lt_self 1 hα.1),
    sub_sub_cancel]

private lemma integral_Ioi_mul_gaussianPDFReal (q : ℝ) :
    (∫ x in Set.Ioi q, x * gaussianPDFReal 0 1 x) = gaussianPDFReal 0 1 q := by
  have hderiv : ∀ x ∈ Set.Ici q,
      HasDerivAt (fun u : ℝ ↦ -gaussianPDFReal 0 1 u) (x * gaussianPDFReal 0 1 x) x :=
    fun x _ ↦ (TauCeti.Probability.hasDerivAt_gaussianPDFReal 0 1 x).fun_neg.congr_deriv (by simp)
  have hint_full : Integrable (fun x : ℝ ↦ x * gaussianPDFReal 0 1 x) volume := by
    simpa [smul_eq_mul, mul_comm] using
      (TauCeti.Probability.integrable_gaussianReal_iff_integrable_gaussianPDFReal_smul
        (μ := 0) (v := 1) one_ne_zero (g := id)).1 integrable_id_gaussianReal_zero_one
  have htend : Tendsto (fun u : ℝ ↦ -gaussianPDFReal 0 1 u) atTop (𝓝 0) := by
    have h0 : Tendsto (fun u : ℝ ↦ -(u ^ 2 / 2)) atTop atBot :=
      tendsto_neg_atTop_atBot.comp ((tendsto_pow_atTop (by norm_num)).atTop_div_const (by norm_num))
    have hpdf : Tendsto (gaussianPDFReal 0 1) atTop (𝓝 0) := by
      have := (Real.tendsto_exp_atBot.comp h0).const_mul (√(2 * Real.pi))⁻¹
      rw [mul_zero] at this
      exact this.congr fun u ↦ (TauCeti.Probability.gaussianPDFReal_zero_one u).symm
    simpa using hpdf.neg
  linarith [integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hint_full.integrableOn htend]

private lemma div_measureReal_Ici_integral_gaussianReal (q : ℝ) :
    (∫ g in Set.Ici q, g ∂gaussianReal 0 1) / (gaussianReal 0 1).real (Set.Ici q) =
      gaussianPDFReal 0 1 q / gaussianQ q := by
  have hmeas : (gaussianReal 0 1).real (Set.Ici q) = gaussianQ q := by
    rw [← Set.Ioi_union_left, measureReal_union (by simp) (measurableSet_singleton _),
      ← gaussianQ_eq_measureReal_Ioi]
    simp [Measure.real, measure_singleton]
  rw [hmeas, ← integral_indicator measurableSet_Ici,
    integral_gaussianReal_eq_integral_smul one_ne_zero]
  have hfun : (fun x : ℝ ↦ gaussianPDFReal 0 1 x • Set.indicator (Set.Ici q) (fun g ↦ g) x) =
      Set.indicator (Set.Ici q) (fun x : ℝ ↦ x * gaussianPDFReal 0 1 x) := by
    ext x
    by_cases hx : q ≤ x <;> simp [hx, mul_comm]
  rw [hfun, integral_indicator measurableSet_Ici, integral_Ici_eq_integral_Ioi,
    integral_Ioi_mul_gaussianPDFReal]

/-- Truncated-normal upper-tail mean identity (`eq:trunc-normal-app`): for $\alpha \in (0, 1)$
and $q_\alpha = \mathrm{upperQuantileLevel}\,(\mathcal{N}(0, 1))\,\alpha$,
$m_G(\alpha) = \varphi(q_\alpha) / \alpha$. -/
theorem tailMean_gaussianReal_eq_pdf_div {α : ℝ} (hα : α ∈ Set.Ioo 0 1) :
    tailMean (gaussianReal 0 1) α =
      gaussianPDFReal 0 1 (upperQuantileLevel (gaussianReal 0 1) α) / α := by
  set q := upperQuantileLevel (gaussianReal 0 1) α
  calc tailMean (gaussianReal 0 1) α
      = (∫ g in Set.Ici q, g ∂gaussianReal 0 1) / α := by rw [tailMean_def, inv_mul_eq_div]
    _ = (∫ g in Set.Ici q, g ∂gaussianReal 0 1) / (gaussianReal 0 1).real (Set.Ici q) := by
        rw [measureReal_Ici_upperQuantileLevel (gaussianReal 0 1) hα]
    _ = gaussianPDFReal 0 1 q / gaussianQ q := div_measureReal_Ici_integral_gaussianReal q
    _ = gaussianPDFReal 0 1 q / α := by rw [gaussianQ_upperQuantileLevel hα]

/-- Mills-ratio representation of the standard normal upper-tail mean: for $\alpha \in (0, 1)$,
$m_G(\alpha) = R(q_\alpha)^{-1}$, where $R = Q / \varphi$ is `ProbabilityTheory.millsRatio`. -/
theorem tailMean_gaussianReal_eq_inv_millsRatio {α : ℝ} (hα : α ∈ Set.Ioo 0 1) :
    tailMean (gaussianReal 0 1) α =
      (millsRatio (upperQuantileLevel (gaussianReal 0 1) α))⁻¹ := by
  rw [tailMean_gaussianReal_eq_pdf_div hα, millsRatio_def, inv_div,
    gaussianQ_upperQuantileLevel hα]

/-- For $\alpha \in (0, 1 / 2)$, the $(1 - \alpha)$-quantile of $\mathcal{N}(0, 1)$ is strictly
positive. -/
theorem upperQuantileLevel_gaussianReal_pos {α : ℝ} (hα : α ∈ Set.Ioo 0 (1 / 2)) :
    0 < upperQuantileLevel (gaussianReal 0 1) α := by
  have hQ : gaussianQ (upperQuantileLevel (gaussianReal 0 1) α) < gaussianQ 0 := by
    rw [gaussianQ_upperQuantileLevel ⟨hα.1, by linarith [hα.2]⟩, gaussianQ_zero]
    exact hα.2
  by_contra hle
  exact not_lt_of_ge (antitone_gaussianQ (not_lt.1 hle)) hQ

/-- Mills-ratio lower bound on the Gaussian upper-tail mean (`sections/appendices.tex:521`): for
$\alpha \in (0, 1 / 2)$, $q_\alpha < m_G(\alpha)$. -/
theorem upperQuantileLevel_lt_tailMean_gaussianReal {α : ℝ} (hα : α ∈ Set.Ioo 0 (1 / 2)) :
    upperQuantileLevel (gaussianReal 0 1) α < tailMean (gaussianReal 0 1) α := by
  have hq : 0 < upperQuantileLevel (gaussianReal 0 1) α := upperQuantileLevel_gaussianReal_pos hα
  rw [tailMean_gaussianReal_eq_inv_millsRatio ⟨hα.1, by linarith [hα.2]⟩,
    lt_inv_comm₀ hq (millsRatio_pos _)]
  exact millsRatio_lt_inv hq

/-- Mills-ratio upper bound on the Gaussian upper-tail mean (`sections/appendices.tex:521`): for
$\alpha \in (0, 1 / 2)$, $m_G(\alpha) < q_\alpha + q_\alpha^{-1}$. -/
theorem tailMean_gaussianReal_lt_upperQuantileLevel_add_inv {α : ℝ}
    (hα : α ∈ Set.Ioo 0 (1 / 2)) :
    tailMean (gaussianReal 0 1) α <
      upperQuantileLevel (gaussianReal 0 1) α +
        (upperQuantileLevel (gaussianReal 0 1) α)⁻¹ := by
  set q := upperQuantileLevel (gaussianReal 0 1) α
  have hq : 0 < q := upperQuantileLevel_gaussianReal_pos hα
  rw [tailMean_gaussianReal_eq_inv_millsRatio ⟨hα.1, by linarith [hα.2]⟩,
    show q + q⁻¹ = (q ^ 2 + 1) / q by field_simp]
  simpa [inv_div] using inv_strictAnti₀ (by positivity) (div_add_one_lt_millsRatio q)

private lemma tendsto_upperQuantileLevel_gaussianReal_atTop :
    Tendsto (upperQuantileLevel (gaussianReal 0 1)) (𝓝[>] 0) atTop := by
  rw [tendsto_atTop]
  intro b
  filter_upwards [Ioo_mem_nhdsGT (lt_min (gaussianQ_pos b) zero_lt_one)] with α hα
  have hQlt : gaussianQ (upperQuantileLevel (gaussianReal 0 1) α) < gaussianQ b := by
    rw [gaussianQ_upperQuantileLevel ⟨hα.1, lt_of_lt_of_le hα.2 (min_le_right _ _)⟩]
    exact lt_of_lt_of_le hα.2 (min_le_left _ _)
  by_contra hlt
  exact not_lt_of_ge (antitone_gaussianQ (le_of_not_ge hlt)) hQlt

private lemma tendsto_gaussianQ_log_ratio_atTop :
    Tendsto (fun q : ℝ ↦ 2 * Real.log (1 / gaussianQ q) / q ^ 2) atTop (𝓝 1) := by
  have hmR_div : Tendsto (fun q : ℝ ↦ Real.log (q * millsRatio q) / q ^ 2) atTop (𝓝 0) := by
    have hmR_log : Tendsto (fun q : ℝ ↦ Real.log (q * millsRatio q)) atTop (𝓝 0) := by
      simpa [Function.comp_def, Real.log_one] using
        (Real.continuousAt_log one_ne_zero).tendsto.comp tendsto_mul_millsRatio_atTop
    exact hmR_log.div_atTop (tendsto_pow_atTop (by norm_num))
  have hlog_q : Tendsto (fun q : ℝ ↦ Real.log q / q ^ 2) atTop (𝓝 0) :=
    (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 2)).tendsto_div_nhds_zero.congr
      fun _ ↦ by simp
  have hconst : Tendsto (fun q : ℝ ↦ Real.log √(2 * Real.pi) / q ^ 2) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop (by norm_num))
  have hsum : Tendsto (fun q : ℝ ↦
      1 + 2 * (Real.log √(2 * Real.pi) / q ^ 2) + 2 * (Real.log q / q ^ 2) -
        2 * (Real.log (q * millsRatio q) / q ^ 2)) atTop (𝓝 1) := by
    simpa using (((tendsto_const_nhds (x := (1 : ℝ))).add (hconst.const_mul 2)).add
      (hlog_q.const_mul 2)).sub (hmR_div.const_mul 2)
  refine hsum.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with q hq
  have hmR_pos : 0 < millsRatio q := millsRatio_pos q
  have hφ_pos : 0 < gaussianPDFReal 0 1 q := gaussianPDFReal_pos 0 1 q one_ne_zero
  have hsp_pos : 0 < √(2 * Real.pi) := Real.sqrt_pos.2 (by positivity)
  have hlogQ : Real.log (1 / gaussianQ q) =
      q ^ 2 / 2 + Real.log √(2 * Real.pi) + Real.log q - Real.log (q * millsRatio q) := by
    rw [one_div, Real.log_inv, gaussianQ_eq_millsRatio_mul_gaussianPDFReal,
      Real.log_mul hmR_pos.ne' hφ_pos.ne', TauCeti.Probability.gaussianPDFReal_zero_one,
      Real.log_mul (inv_ne_zero hsp_pos.ne') (Real.exp_pos _).ne', Real.log_inv, Real.log_exp,
      Real.log_mul hq.ne' hmR_pos.ne']
    ring
  rw [hlogQ]
  have hq2 : q ^ 2 ≠ 0 := pow_ne_zero 2 hq.ne'
  field_simp

private lemma tendsto_div_sqrt_two_log_gaussianQ_atTop :
    Tendsto (fun q : ℝ ↦ q / √(2 * Real.log (1 / gaussianQ q))) atTop (𝓝 1) := by
  have hinv : Tendsto (fun q : ℝ ↦ √(2 * Real.log (1 / gaussianQ q) / q ^ 2)) atTop (𝓝 1) := by
    simpa [Function.comp_def] using
      (Real.continuous_sqrt.tendsto 1).comp tendsto_gaussianQ_log_ratio_atTop
  have hlim : Tendsto (fun q : ℝ ↦ (√(2 * Real.log (1 / gaussianQ q) / q ^ 2))⁻¹)
      atTop (𝓝 1) := by
    simpa using hinv.inv₀ one_ne_zero
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with q hq
  have h1Q : 1 < 1 / gaussianQ q := (one_lt_div (gaussianQ_pos q)).2 (gaussianQ_lt_one q)
  have hlog_pos : 0 ≤ 2 * Real.log (1 / gaussianQ q) :=
    mul_nonneg zero_le_two (Real.log_pos h1Q).le
  rw [Real.sqrt_div hlog_pos, Real.sqrt_sq hq.le, inv_div]

/-- Standard normal $(1 - \alpha)$-quantile asymptotic (`sections/appendices.tex:536`): as
$\alpha \to 0^+$, $q_\alpha / \sqrt{2 \ln(1 / \alpha)} \to 1$. -/
theorem tendsto_upperQuantileLevel_gaussianReal :
    Tendsto (fun α : ℝ ↦
      upperQuantileLevel (gaussianReal 0 1) α / √(2 * Real.log (1 / α)))
      (𝓝[>] 0) (𝓝 1) := by
  refine (tendsto_div_sqrt_two_log_gaussianQ_atTop.comp
    tendsto_upperQuantileLevel_gaussianReal_atTop).congr' ?_
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with α hα
  dsimp only [Function.comp_def]
  rw [gaussianQ_upperQuantileLevel hα]

/-- **Gaussian upper-tail leverage asymptotic (natural logarithm, measure form)**: for $G \sim
\mathcal{N}(0, 1)$,
$m_G(\alpha) / \sqrt{2 \ln(1 / \alpha)} \to 1$ as $\alpha \to 0^+$. -/
theorem tendsto_tailMean_gaussianReal :
    Tendsto (fun α : ℝ ↦
      tailMean (gaussianReal 0 1) α / √(2 * Real.log (1 / α)))
      (𝓝[>] 0) (𝓝 1) := by
  have hinv_mR : Tendsto (fun q : ℝ ↦ (q * millsRatio q)⁻¹) atTop (𝓝 1) := by
    simpa using tendsto_mul_millsRatio_atTop.inv₀ one_ne_zero
  have hprod : Tendsto (fun q : ℝ ↦
      (q * millsRatio q)⁻¹ * (q / √(2 * Real.log (1 / gaussianQ q)))) atTop (𝓝 1) := by
    simpa using hinv_mR.mul tendsto_div_sqrt_two_log_gaussianQ_atTop
  refine (hprod.comp tendsto_upperQuantileLevel_gaussianReal_atTop).congr' ?_
  filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with α hα
  dsimp only [Function.comp_def]
  have hα1 : α ∈ Set.Ioo 0 1 := ⟨hα.1, by linarith [hα.2]⟩
  have hq0 : upperQuantileLevel (gaussianReal 0 1) α ≠ 0 :=
    (upperQuantileLevel_gaussianReal_pos hα).ne'
  rw [gaussianQ_upperQuantileLevel hα1, tailMean_gaussianReal_eq_inv_millsRatio hα1, mul_inv]
  field_simp

/-- **Gaussian upper-tail leverage asymptotic (natural logarithm, random-variable form)**: for
any real random variable $G : \Omega \to \mathbb{R}$ with law
$P.\mathrm{map}\,G = \mathcal{N}(0, 1)$,
$m_G(\alpha) / \sqrt{2 \ln(1 / \alpha)} \to 1$ as $\alpha \to 0^+$. -/
theorem tendsto_tailMeanRV_gaussian {Ω : Type*} [MeasurableSpace Ω] {G : Ω → ℝ} {P : Measure Ω}
    (hG : P.map G = gaussianReal 0 1) :
    Tendsto (fun α : ℝ ↦ tailMeanRV G P α / √(2 * Real.log (1 / α))) (𝓝[>] 0) (𝓝 1) := by
  simpa [tailMeanRV_def, hG] using tendsto_tailMean_gaussianReal

/-- **Gaussian upper-tail leverage asymptotic (scaled base-$2$ logarithm, measure form)**: for
$G \sim \mathcal{N}(0, 1)$,
$m_G(\alpha) / \sqrt{2 \ln 2 \, \log_2(1 / \alpha)} \to 1$ as $\alpha \to 0^+$. -/
theorem tendsto_tailMean_gaussianReal_logb_two_scaled :
    Tendsto (fun α : ℝ ↦
      tailMean (gaussianReal 0 1) α / √(2 * Real.log 2 * Real.logb 2 (1 / α)))
      (𝓝[>] 0) (𝓝 1) := by
  refine tendsto_tailMean_gaussianReal.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with α _
  have hln2 : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num : (1 : ℝ) < 2)).ne'
  rw [← Real.log_div_log, show 2 * Real.log 2 * (Real.log (1 / α) / Real.log 2) =
    2 * Real.log (1 / α) by field_simp]

/-- **Gaussian upper-tail leverage asymptotic (scaled base-$2$ logarithm, random-variable
form)**: for $P.\mathrm{map}\,G = \mathcal{N}(0, 1)$,
$m_G(\alpha) / \sqrt{2 \ln 2 \, \log_2(1 / \alpha)} \to 1$ as $\alpha \to 0^+$. -/
theorem tendsto_tailMeanRV_gaussian_logb_two_scaled {Ω : Type*} [MeasurableSpace Ω] {G : Ω → ℝ}
    {P : Measure Ω} (hG : P.map G = gaussianReal 0 1) :
    Tendsto (fun α : ℝ ↦
      tailMeanRV G P α / √(2 * Real.log 2 * Real.logb 2 (1 / α)))
      (𝓝[>] 0) (𝓝 1) := by
  simpa [tailMeanRV_def, hG] using tendsto_tailMean_gaussianReal_logb_two_scaled

/-- Literal base-$2$ limit of the Gaussian upper-tail ratio: under $\log_2$,
$m_G(\alpha) / \sqrt{2 \log_2(1 / \alpha)} \to \sqrt{\ln 2}$ as $\alpha \to 0^+$. -/
theorem tendsto_tailMean_gaussianReal_logb_two :
    Tendsto (fun α : ℝ ↦
      tailMean (gaussianReal 0 1) α / √(2 * Real.logb 2 (1 / α)))
      (𝓝[>] 0) (𝓝 √(Real.log 2)) := by
  have hln2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  have hmul : Tendsto (fun α : ℝ ↦
      (tailMean (gaussianReal 0 1) α / √(2 * Real.log (1 / α))) * √(Real.log 2))
      (𝓝[>] 0) (𝓝 √(Real.log 2)) := by
    simpa using tendsto_tailMean_gaussianReal.mul_const √(Real.log 2)
  refine hmul.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with α hα
  have hlogb_pos : 0 < Real.logb 2 (1 / α) :=
    Real.logb_pos (by norm_num) ((one_lt_div hα.1).2 hα.2)
  have hln2_ne : Real.log 2 ≠ 0 := hln2_pos.ne'
  have hlog_eq : 2 * Real.log (1 / α) = (2 * Real.logb 2 (1 / α)) * Real.log 2 := by
    rw [← Real.log_div_log]
    field_simp
  rw [hlog_eq, Real.sqrt_mul (by positivity : 0 ≤ 2 * Real.logb 2 (1 / α))]
  have hs_ne : √(Real.log 2) ≠ 0 := (Real.sqrt_pos.2 hln2_pos).ne'
  field_simp

/-- Discrepancy witness for `\label{prop:gaussian-tail}` under the paper's standing base-$2$
logarithm convention: $m_G(\alpha) / \sqrt{2 \log_2(1 / \alpha)}$ does not converge to $1$ as
$\alpha \to 0^+$. -/
theorem not_tendsto_tailMean_gaussianReal_logb_two_one :
    ¬ Tendsto (fun α : ℝ ↦
      tailMean (gaussianReal 0 1) α / √(2 * Real.logb 2 (1 / α)))
      (𝓝[>] 0) (𝓝 1) := by
  intro h1
  have : (𝓝[>] (0 : ℝ)).NeBot := nhdsWithin_Ioi_neBot le_rfl
  have heq : √(Real.log 2) = 1 := tendsto_nhds_unique tendsto_tailMean_gaussianReal_logb_two h1
  have hln2_pos : 0 ≤ Real.log 2 := (Real.log_pos (by norm_num : (1 : ℝ) < 2)).le
  have hln2_eq : Real.log 2 = 1 := by
    have hsq := congrArg (fun x : ℝ ↦ x ^ 2) heq
    simpa [Real.sq_sqrt hln2_pos] using hsq
  have hexp_gt : (2 : ℝ) < Real.exp 1 := by
    linarith [Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)]
  have hln2_lt : Real.log 2 < 1 := by
    simpa [Real.log_exp] using Real.log_lt_log (by norm_num : (0 : ℝ) < 2) hexp_gt
  linarith

end GaussianTailLeverage

section ParetoTailLeverage

private lemma nullSingletonClass_paretoMeasure (t r : ℝ) :
    NullSingletonClass (paretoMeasure t r) := by
  refine ⟨fun x ↦ ?_⟩
  rw [TauCeti.Probability.paretoMeasure_eq_withDensity_ofReal, withDensity_apply _
    (measurableSet_singleton x), Measure.restrict_singleton' (μ := volume), lintegral_zero_measure]

private lemma paretoMeasure_real_Ici_of_le {ν x : ℝ} (hν : 0 < ν) (hx : 1 ≤ x) :
    (paretoMeasure 1 ν).real (Set.Ici x) = x ^ (-ν) := by
  have : IsProbabilityMeasure (paretoMeasure 1 ν) :=
    isProbabilityMeasure_paretoMeasure zero_lt_one hν
  have : NullSingletonClass (paretoMeasure 1 ν) := nullSingletonClass_paretoMeasure 1 ν
  have hx0 : 0 < x := zero_lt_one.trans_le hx
  have hIoi : (paretoMeasure 1 ν).real (Set.Ioi x) = x ^ (-ν) := by
    rw [(paretoMeasure 1 ν).measureReal_Ioi_eq_one_sub_cdf,
      TauCeti.Probability.cdf_paretoMeasure_eq zero_lt_one hν x, ite_eq_right (not_lt.2 hx),
      sub_sub_cancel, one_div, Real.inv_rpow hx0.le, ← Real.rpow_neg hx0.le]
  rw [← Set.Ioi_union_left, measureReal_union (by simp) (measurableSet_singleton _)]
  simpa [Measure.real, measure_singleton] using hIoi

/-- If a real random variable $X$ on a probability space $(\Omega, P)$ satisfies the Pareto
survival law $\mathbb{P}(X \ge x) = x^{-\nu}$ for all $x \ge 1$ (with $\nu > 0$), then
$P.\mathrm{map}\,X$ equals `paretoMeasure 1 ν`. -/
theorem map_eq_paretoMeasure_of_tail {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → ℝ} (hX : Measurable X) {ν : ℝ} (hν : 0 < ν)
    (htail : ∀ x : ℝ, 1 ≤ x → P.real {ω | x ≤ X ω} = x ^ (-ν)) :
    P.map X = paretoMeasure 1 ν := by
  have : IsProbabilityMeasure (P.map X) :=
    (Measure.isProbabilityMeasure_map_iff hX.aemeasurable).2 ‹_›
  have : IsProbabilityMeasure (paretoMeasure 1 ν) :=
    isProbabilityMeasure_paretoMeasure zero_lt_one hν
  have hμ_Ici : ∀ x : ℝ, 1 ≤ x → (P.map X).real (Set.Ici x) = x ^ (-ν) := fun x hx ↦ by
    rw [map_measureReal_apply hX measurableSet_Ici]
    exact htail x hx
  have hμ_Iio_one : (P.map X).real (Set.Iio 1) = 0 := by
    have huniv : (P.map X).real (Set.Iio 1) + (P.map X).real (Set.Ici 1) = 1 := by
      rw [← measureReal_union (Set.disjoint_left.2 fun y hy1 hy2 ↦ not_le_of_gt hy1 hy2)
        measurableSet_Ici, Set.Iio_union_Ici, probReal_univ]
    have h1 : (P.map X).real (Set.Ici 1) = 1 := by simpa using hμ_Ici 1 le_rfl
    linarith
  have hμ_Ioi : ∀ x : ℝ, 1 ≤ x → (P.map X).real (Set.Ioi x) = x ^ (-ν) := fun x hx ↦ by
    have hx0 : 0 < x := zero_lt_one.trans_le hx
    refine le_antisymm (hμ_Ici x hx ▸ measureReal_mono Set.Ioi_subset_Ici_self) ?_
    refine le_of_tendsto (x := 𝓝[>] x) (f := fun y : ℝ ↦ y ^ (-ν))
      ((Real.continuousAt_rpow_const x (-ν) (Or.inl hx0.ne')).tendsto.mono_left
        nhdsWithin_le_nhds) ?_
    filter_upwards [self_mem_nhdsWithin] with y hy
    exact hμ_Ici y (hx.trans hy.le) ▸ measureReal_mono fun z hz ↦ lt_of_lt_of_le hy hz
  refine Measure.eq_of_cdf (P.map X) (paretoMeasure 1 ν) ?_
  ext x
  rw [TauCeti.Probability.cdf_paretoMeasure_eq zero_lt_one hν x]
  by_cases hx : x < 1
  · rw [ite_eq_left hx, cdf_eq_real]
    exact le_antisymm
      ((measureReal_mono fun y hy ↦ lt_of_le_of_lt hy hx).trans_eq hμ_Iio_one)
      measureReal_nonneg
  · rw [ite_eq_right hx]
    have hx1 : 1 ≤ x := not_lt.1 hx
    have hx0 : 0 < x := zero_lt_one.trans_le hx1
    have hcdf : cdf (P.map X) x = 1 - (P.map X).real (Set.Ioi x) := by
      linarith [(P.map X).measureReal_Ioi_eq_one_sub_cdf x]
    rw [hcdf, hμ_Ioi x hx1, one_div, Real.inv_rpow hx0.le, ← Real.rpow_neg hx0.le]

/-- Converse Pareto survival law: if $P.\mathrm{map}\,X = \mathrm{paretoMeasure}\,1\,\nu$ with
$\nu > 0$ and $X$ is measurable, then $\mathbb{P}(X \ge x) = x^{-\nu}$ for every $x \ge 1$. -/
theorem tail_eq_of_map_eq_paretoMeasure {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} (hX : Measurable X) {ν : ℝ} (hν : 0 < ν)
    (hmap : P.map X = paretoMeasure 1 ν) :
    ∀ x : ℝ, 1 ≤ x → P.real {ω | x ≤ X ω} = x ^ (-ν) := by
  intro x hx
  have h1 : (P.map X).real (Set.Ici x) = P.real {ω | x ≤ X ω} :=
    map_measureReal_apply hX measurableSet_Ici
  rw [← h1, hmap]
  exact paretoMeasure_real_Ici_of_le hν hx

private lemma upperQuantileLevel_paretoMeasure {ν α : ℝ} (hν : 0 < ν) (hα : α ∈ Set.Ioo 0 1) :
    upperQuantileLevel (paretoMeasure 1 ν) α = α ^ (-(1 / ν)) := by
  have : IsProbabilityMeasure (paretoMeasure 1 ν) :=
    isProbabilityMeasure_paretoMeasure zero_lt_one hν
  have : NullSingletonClass (paretoMeasure 1 ν) := nullSingletonClass_paretoMeasure 1 ν
  rw [upperQuantileLevel_def]
  set q := (paretoMeasure 1 ν).quantile (1 - α)
  have hcdf : cdf (paretoMeasure 1 ν) q = 1 - α :=
    (paretoMeasure 1 ν).cdf_quantile_of_noAtoms (sub_pos.2 hα.2) (sub_lt_self 1 hα.1)
  rw [TauCeti.Probability.cdf_paretoMeasure_eq zero_lt_one hν q] at hcdf
  have hq1 : 1 ≤ q := by
    by_contra hlt
    rw [ite_eq_left (not_le.1 hlt)] at hcdf
    linarith [hα.2]
  rw [ite_eq_right (not_lt.2 hq1)] at hcdf
  have hq0 : 0 < q := zero_lt_one.trans_le hq1
  have hinv_q : 1 / q = α ^ (1 / ν) := by
    have hrpow : ((1 / q) ^ ν) ^ (1 / ν) = α ^ (1 / ν) :=
      congrArg (fun u : ℝ ↦ u ^ (1 / ν)) (by linarith : (1 / q) ^ ν = α)
    rwa [← Real.rpow_mul (by positivity : 0 ≤ 1 / q), mul_one_div_cancel hν.ne',
      Real.rpow_one] at hrpow
  rw [show q = (α ^ (1 / ν))⁻¹ by rw [← hinv_q, one_div, inv_inv], ← Real.rpow_neg hα.1.le]

private lemma setIntegral_Ici_id_paretoMeasure {ν x : ℝ} (hν : 1 < ν) (hx : 1 ≤ x) :
    (∫ y in Set.Ici x, y ∂paretoMeasure 1 ν) = (ν / (ν - 1)) * x ^ (1 - ν) := by
  have hν0 : 0 < ν := by linarith
  have hx0 : 0 < x := zero_lt_one.trans_le hx
  rw [← integral_indicator measurableSet_Ici,
    TauCeti.Probability.integral_paretoMeasure_eq zero_le_one hν0.le]
  have hfun : (fun y : ℝ ↦ paretoPDFReal 1 ν y • Set.indicator (Set.Ici x) (fun z ↦ z) y) =
      Set.indicator (Set.Ici x) (fun y : ℝ ↦ ν * y ^ (-ν)) := by
    ext y
    by_cases hy : x ≤ y
    · have hy_mem : y ∈ Set.Ici x := hy
      have hy1 : 1 ≤ y := hx.trans hy
      have hy0 : 0 < y := zero_lt_one.trans_le hy1
      rw [Set.indicator_of_mem hy_mem, Set.indicator_of_mem hy_mem, smul_eq_mul,
        paretoPDFReal, ite_eq_left hy1, Real.one_rpow, mul_one, mul_assoc,
        ← Real.rpow_add_one hy0.ne']
      congr 2
      ring
    · have hy_not : y ∉ Set.Ici x := hy
      rw [Set.indicator_of_notMem hy_not, Set.indicator_of_notMem hy_not, smul_zero]
  rw [hfun, integral_indicator measurableSet_Ici, integral_Ici_eq_integral_Ioi,
    integral_const_mul, integral_Ioi_rpow_of_lt (by linarith : -ν < -1) hx0,
    show -ν + 1 = 1 - ν by ring]
  have hsub : 1 - ν ≠ 0 := by linarith
  have hsub' : ν - 1 ≠ 0 := by linarith
  field_simp
  ring

private lemma variance_pos_of_map_eq_paretoMeasure {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} (hX : Measurable X) {ν : ℝ} (hν : 2 < ν) (hmap : P.map X = paretoMeasure 1 ν) :
    0 < variance X P := by
  rw [← variance_id_map hX.aemeasurable, hmap,
    TauCeti.Probability.variance_id_paretoMeasure zero_lt_one hν]
  have hν0 : 0 < ν := by linarith
  have hν1 : 0 < (ν - 1) ^ 2 := sq_pos_of_pos (by linarith)
  have hν2 : 0 < ν - 2 := by linarith
  positivity

/-- For $X$ having the Pareto survival law $\mathbb{P}(X \ge x) = x^{-\nu}$ ($x \ge 1$) with
$\nu > 3$, the centered and standardized score
$G(\omega) = (X(\omega) - \mathbb{E}[X]) / \sqrt{\mathrm{Var}(X)}$ has mean $0$. -/
theorem integral_paretoStandardized_eq_zero {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → ℝ} (hX : Measurable X) {ν : ℝ} (hν : 3 < ν)
    (htail : ∀ x : ℝ, 1 ≤ x → P.real {ω | x ≤ X ω} = x ^ (-ν)) :
    (∫ ω, (X ω - ∫ ω', X ω' ∂P) / √(variance X P) ∂P) = 0 := by
  have hmap : P.map X = paretoMeasure 1 ν :=
    map_eq_paretoMeasure_of_tail hX (by linarith) htail
  have hint_id : Integrable id (P.map X) := by
    rw [hmap, TauCeti.Probability.integrable_id_paretoMeasure_iff zero_lt_one (by linarith)]
    linarith
  have hintX : Integrable X P := (integrable_map_measure measurable_id.aestronglyMeasurable
    hX.aemeasurable).1 hint_id
  simp_rw [div_eq_mul_inv]
  rw [integral_mul_const, integral_sub hintX (integrable_const _), integral_const, probReal_univ,
    one_smul, sub_self, zero_mul]

/-- For $X$ having the Pareto survival law $\mathbb{P}(X \ge x) = x^{-\nu}$ ($x \ge 1$) with
$\nu > 3$, the standardized score
$G(\omega) = (X(\omega) - \mathbb{E}[X]) / \sqrt{\mathrm{Var}(X)}$ has unit second moment. -/
theorem integral_paretoStandardized_sq_eq_one {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → ℝ} (hX : Measurable X) {ν : ℝ} (hν : 3 < ν)
    (htail : ∀ x : ℝ, 1 ≤ x → P.real {ω | x ≤ X ω} = x ^ (-ν)) :
    (∫ ω, ((X ω - ∫ ω', X ω' ∂P) / √(variance X P)) ^ 2 ∂P) = 1 := by
  have hv_pos : 0 < variance X P := variance_pos_of_map_eq_paretoMeasure hX (by linarith)
    (map_eq_paretoMeasure_of_tail hX (by linarith) htail)
  have hfun : (fun ω ↦ ((X ω - ∫ ω', X ω' ∂P) / √(variance X P)) ^ 2) =
      fun ω ↦ (X ω - ∫ ω', X ω' ∂P) ^ 2 / variance X P :=
    funext fun ω ↦ by rw [div_pow, Real.sq_sqrt hv_pos.le]
  rw [hfun]
  simp_rw [div_eq_mul_inv]
  rw [integral_mul_const, ← variance_eq_integral hX.aemeasurable, mul_inv_cancel₀ hv_pos.ne']

/-- For $X$ having the Pareto survival law $\mathbb{P}(X \ge x) = x^{-\nu}$ ($x \ge 1$) with
$\nu > 3$, the standardized score
$G(\omega) = (X(\omega) - \mathbb{E}[X]) / \sqrt{\mathrm{Var}(X)}$ has finite absolute third
moment $\mathbb{E}[|G|^3] < \infty$ (verifying the moment hypothesis of `asmp:weak-screening`). -/
theorem integrable_abs_pow_three_paretoStandardized {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → ℝ} (hX : Measurable X) {ν : ℝ}
    (hν : 3 < ν) (htail : ∀ x : ℝ, 1 ≤ x → P.real {ω | x ≤ X ω} = x ^ (-ν)) :
    Integrable (fun ω ↦ |(X ω - ∫ ω', X ω' ∂P) / √(variance X P)| ^ 3) P := by
  have hmap : P.map X = paretoMeasure 1 ν :=
    map_eq_paretoMeasure_of_tail hX (by linarith) htail
  have hmem3_pareto : MemLp id 3 (paretoMeasure 1 ν) := by
    rw [← integrable_norm_rpow_iff measurable_id.aestronglyMeasurable
      (by norm_num : (3 : ℝ≥0∞) ≠ 0) (by norm_num : (3 : ℝ≥0∞) ≠ ∞)]
    refine ((TauCeti.Probability.integrable_rpow_paretoMeasure_iff zero_lt_one
      (by linarith) 3).2 hν).congr ?_
    filter_upwards [TauCeti.Probability.ae_paretoMeasure_mem_Ici 1 ν] with x hx
    simp [Real.norm_eq_abs, abs_of_nonneg (zero_le_one.trans hx)]
  have hmem3_X : MemLp X 3 P := by
    rw [← hmap] at hmem3_pareto
    exact (memLp_map_measure_iff measurable_id.aestronglyMeasurable hX.aemeasurable).1 hmem3_pareto
  have hmem3_G : MemLp (fun ω ↦ (X ω - ∫ ω', X ω' ∂P) / √(variance X P)) 3 P := by
    simpa [div_eq_inv_mul] using
      (hmem3_X.sub (memLp_const _)).const_mul (√(variance X P))⁻¹
  refine (hmem3_G.integrable_norm_rpow (by norm_num : (3 : ℝ≥0∞) ≠ 0)
    (by norm_num : (3 : ℝ≥0∞) ≠ ∞)).congr (Eventually.of_forall fun ω ↦ ?_)
  dsimp only
  rw [show ENNReal.toReal 3 = (3 : ℝ) by norm_num, Real.rpow_ofNat, Real.norm_eq_abs]

/-- For $X$ having the Pareto survival law $\mathbb{P}(X \ge x) = x^{-\nu}$ ($x \ge 1$) with
$\nu > 2$, the law of the standardized score
$G(\omega) = (X(\omega) - \mathbb{E}[X]) / \sqrt{\mathrm{Var}(X)}$ is atomless
(`NullSingletonClass`). -/
theorem nullSingletonClass_map_paretoStandardized {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → ℝ} (hX : Measurable X) {ν : ℝ}
    (hν : 2 < ν) (htail : ∀ x : ℝ, 1 ≤ x → P.real {ω | x ≤ X ω} = x ^ (-ν)) :
    NullSingletonClass (P.map fun ω ↦ (X ω - ∫ ω', X ω' ∂P) / √(variance X P)) := by
  have hmap : P.map X = paretoMeasure 1 ν :=
    map_eq_paretoMeasure_of_tail hX (by linarith) htail
  have hσ : 0 < √(variance X P) :=
    Real.sqrt_pos.2 (variance_pos_of_map_eq_paretoMeasure hX hν hmap)
  have : NullSingletonClass (paretoMeasure 1 ν) := nullSingletonClass_paretoMeasure 1 ν
  set μX := ∫ ω', X ω' ∂P
  set σ := √(variance X P)
  let ψ : ℝ → ℝ := fun x ↦ (x - μX) / σ
  have hψ : Measurable ψ := by fun_prop
  refine ⟨fun y ↦ ?_⟩
  rw [show (P.map fun ω ↦ (X ω - μX) / σ) = (P.map X).map ψ from (Measure.map_map hψ hX).symm,
    hmap, Measure.map_apply hψ (measurableSet_singleton y)]
  have hpre : ψ ⁻¹' {y} = {σ * y + μX} := by
    ext x
    simp only [Set.mem_preimage, Set.mem_singleton_iff, ψ]
    have hσ0 : σ ≠ 0 := hσ.ne'
    refine ⟨fun h ↦ ?_, fun h ↦ by subst h; field_simp; ring⟩
    have hmul : σ * ((x - μX) / σ) + μX = σ * y + μX := congrArg (fun z ↦ σ * z + μX) h
    linarith [mul_div_cancel₀ (x - μX) hσ0]
  rw [hpre, measure_singleton]

/-- Exact closed-form upper-tail mean of the standardized Pareto score
(`sections/appendices.tex:587`): for $X$ with $\mathbb{P}(X \ge x) = x^{-\nu}$ ($x \ge 1$,
$\nu > 2$), $G = (X - \mathbb{E}[X]) / \sqrt{\mathrm{Var}(X)}$, and $\alpha \in (0, 1)$,
$m_G(\alpha) = (\sqrt{\mathrm{Var}(X)})^{-1}
  \bigl(\frac{\nu}{\nu - 1} \alpha^{-1/\nu} - \frac{\nu}{\nu - 1}\bigr)$. -/
theorem tailMeanRV_pareto_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → ℝ} (hX : Measurable X) {ν : ℝ} (hν : 2 < ν)
    (htail : ∀ x : ℝ, 1 ≤ x → P.real {ω | x ≤ X ω} = x ^ (-ν))
    {α : ℝ} (hα : α ∈ Set.Ioo 0 1) :
    tailMeanRV (fun ω ↦ (X ω - ∫ ω', X ω' ∂P) / √(variance X P)) P α =
      (√(variance X P))⁻¹ * ((ν / (ν - 1)) * α ^ (-(1 / ν)) - ν / (ν - 1)) := by
  have hν0 : 0 < ν := by linarith
  have hν1 : 1 < ν := by linarith
  have hmap : P.map X = paretoMeasure 1 ν := map_eq_paretoMeasure_of_tail hX hν0 htail
  set μX := ∫ ω', X ω' ∂P
  set σ := √(variance X P)
  have hσ : 0 < σ := Real.sqrt_pos.2 (variance_pos_of_map_eq_paretoMeasure hX hν hmap)
  have hμX_eq : μX = ν / (ν - 1) := by
    rw [show μX = ∫ x, x ∂(P.map X) from
      (integral_map hX.aemeasurable measurable_id.aestronglyMeasurable).symm,
      hmap, TauCeti.Probability.integral_id_paretoMeasure zero_lt_one hν1, mul_one]
  let φ : ℝ → ℝ := fun x ↦ -μX / σ + σ⁻¹ * x
  have hφ_meas : Measurable φ := by fun_prop
  have hφ_cont : Continuous φ := by fun_prop
  have hφ_mono : Monotone φ := fun _ _ hab ↦
    add_le_add_right (mul_le_mul_of_nonneg_left hab (inv_nonneg.2 hσ.le)) _
  have hmapG : P.map (fun ω ↦ (X ω - μX) / σ) = (paretoMeasure 1 ν).map φ := by
    have hG_eq : (fun ω ↦ (X ω - μX) / σ) = φ ∘ X := funext fun ω ↦ by
      dsimp only [φ, Function.comp_def]; ring
    rw [hG_eq, ← Measure.map_map hφ_meas hX, hmap]
  have : IsProbabilityMeasure (paretoMeasure 1 ν) :=
    isProbabilityMeasure_paretoMeasure zero_lt_one hν0
  have hqG : upperQuantileLevel ((paretoMeasure 1 ν).map φ) α =
      φ (upperQuantileLevel (paretoMeasure 1 ν) α) := by
    rw [upperQuantileLevel_def, upperQuantileLevel_def]
    exact Measure.quantile_map_of_monotone hφ_mono hφ_cont (sub_pos.2 hα.2) (sub_lt_self 1 hα.1)
  set xα := upperQuantileLevel (paretoMeasure 1 ν) α
  have hxα_eq : xα = α ^ (-(1 / ν)) := upperQuantileLevel_paretoMeasure hν0 hα
  have hxα_ge_one : 1 ≤ xα := by
    rw [hxα_eq, Real.rpow_neg hα.1.le]
    exact (one_le_inv₀ (Real.rpow_pos_of_pos hα.1 _)).2
      (Real.rpow_le_one hα.1.le hα.2.le (by positivity))
  rw [tailMeanRV_def, hmapG, tailMean_def, hqG]
  have hpre : φ ⁻¹' Set.Ici (φ xα) = Set.Ici xα := by
    ext x
    simp only [Set.mem_preimage, Set.mem_Ici, φ]
    refine ⟨fun h ↦ ?_, fun h ↦
      add_le_add_right (mul_le_mul_of_nonneg_left h (inv_nonneg.2 hσ.le)) (-μX / σ)⟩
    have hmul := mul_le_mul_of_nonneg_left (add_le_add_left h (μX / σ)) hσ.le
    have hσ0 : σ ≠ 0 := hσ.ne'
    have hlhs : σ * (μX / σ + (-μX / σ + σ⁻¹ * xα)) = xα := by field_simp; ring
    have hrhs : σ * (μX / σ + (-μX / σ + σ⁻¹ * x)) = x := by field_simp; ring
    linarith
  have hint_set : (∫ g in Set.Ici (φ xα), g ∂(paretoMeasure 1 ν).map φ) =
      ∫ x in Set.Ici xα, φ x ∂paretoMeasure 1 ν := by
    simpa [hpre] using setIntegral_map (s := Set.Ici (φ xα)) (f := fun g : ℝ ↦ g) (g := φ)
      measurableSet_Ici measurable_id.aestronglyMeasurable hφ_meas.aemeasurable
      (μ := paretoMeasure 1 ν)
  have hint_id_on : IntegrableOn (fun x : ℝ ↦ x) (Set.Ici xα) (paretoMeasure 1 ν) :=
    ((TauCeti.Probability.integrable_id_paretoMeasure_iff zero_lt_one hν0).2 hν1).integrableOn
  have hsplit : (∫ x in Set.Ici xα, φ x ∂paretoMeasure 1 ν) =
      (-μX / σ) * (paretoMeasure 1 ν).real (Set.Ici xα) +
        σ⁻¹ * ∫ x in Set.Ici xα, x ∂paretoMeasure 1 ν := by
    change (∫ x in Set.Ici xα, (-μX / σ + σ⁻¹ * x) ∂paretoMeasure 1 ν) = _
    rw [integral_add integrableOn_const (hint_id_on.const_mul σ⁻¹), setIntegral_const,
      smul_eq_mul, mul_comm ((paretoMeasure 1 ν).real _), integral_const_mul]
  rw [hint_set, hsplit, paretoMeasure_real_Ici_of_le hν0 hxα_ge_one,
    setIntegral_Ici_id_paretoMeasure hν1 hxα_ge_one]
  have hxα_pos : 0 < xα := zero_lt_one.trans_le hxα_ge_one
  have hxα_nu : xα ^ (-ν) = α := by
    rw [hxα_eq, ← Real.rpow_mul hα.1.le, show -(1 / ν) * -ν = 1 by field_simp, Real.rpow_one]
  have hxα_one_sub : xα ^ (1 - ν) = xα * α := by
    rw [sub_eq_add_neg, Real.rpow_add hxα_pos, Real.rpow_one, hxα_nu]
  rw [hxα_nu, hxα_one_sub, hxα_eq, hμX_eq]
  have hα0 : α ≠ 0 := hα.1.ne'
  have hσ0 : σ ≠ 0 := hσ.ne'
  field_simp
  ring

/-- **Pareto upper-tail leverage asymptotic (random-variable form)**: for $X$ having the Pareto
survival law
$\mathbb{P}(X \ge x) = x^{-\nu}$ ($x \ge 1$) with $\nu > 3$ and standardized score
$G = (X - \mathbb{E}[X]) / \sqrt{\mathrm{Var}(X)}$,
$m_G(\alpha) / \bigl(\frac{\nu}{\nu - 1} \frac{1}{\sqrt{\mathrm{Var}(X)}}
  \alpha^{-1/\nu}\bigr) \to 1$ as $\alpha \to 0^+$. -/
theorem tendsto_tailMeanRV_pareto {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → ℝ} (hX : Measurable X) {ν : ℝ} (hν : 3 < ν)
    (htail : ∀ x : ℝ, 1 ≤ x → P.real {ω | x ≤ X ω} = x ^ (-ν)) :
    Tendsto (fun α : ℝ ↦
      tailMeanRV (fun ω ↦ (X ω - ∫ ω', X ω' ∂P) / √(variance X P)) P α /
        ((ν / (ν - 1)) * (1 / √(variance X P)) * α ^ (-(1 / ν))))
      (𝓝[>] 0) (𝓝 1) := by
  have hν0 : 0 < ν := by linarith
  have hmap : P.map X = paretoMeasure 1 ν := map_eq_paretoMeasure_of_tail hX hν0 htail
  have hσ_ne : √(variance X P) ≠ 0 :=
    (Real.sqrt_pos.2 (variance_pos_of_map_eq_paretoMeasure hX (by linarith) hmap)).ne'
  have hν_ne : ν ≠ 0 := hν0.ne'
  have hν1_ne : ν - 1 ≠ 0 := by linarith
  have hrpow : Tendsto (fun α : ℝ ↦ α ^ (1 / ν)) (𝓝[>] 0) (𝓝 0) := by
    have ht : Tendsto (fun α : ℝ ↦ α ^ (1 / ν)) (𝓝[>] 0) (𝓝 ((0 : ℝ) ^ (1 / ν))) :=
      (Real.continuousAt_rpow_const 0 (1 / ν) (Or.inr (by positivity))).tendsto.mono_left
        nhdsWithin_le_nhds
    rwa [Real.zero_rpow (one_div_ne_zero hν_ne)] at ht
  have hsub : Tendsto (fun α : ℝ ↦ 1 - α ^ (1 / ν)) (𝓝[>] 0) (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hrpow
  refine hsub.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with α hα
  rw [tailMeanRV_pareto_eq hX (by linarith) htail hα, Real.rpow_neg hα.1.le (1 / ν)]
  have hpow_ne : α ^ (1 / ν) ≠ 0 := (Real.rpow_pos_of_pos hα.1 _).ne'
  field_simp

/-- **Pareto upper-tail leverage asymptotic (measure form)**: on the
canonical standardized Pareto law
`(paretoMeasure 1 ν).map (fun x ↦ (x - ∫ y, y ∂paretoMeasure 1 ν) / √Var[id; paretoMeasure 1 ν])`
for $\nu > 3$, the upper-tail mean satisfies the same polynomial leverage asymptotic as
$\alpha \to 0^+$. -/
theorem tendsto_tailMean_map_pareto {ν : ℝ} (hν : 3 < ν) :
    Tendsto (fun α : ℝ ↦
      tailMean ((paretoMeasure 1 ν).map fun x ↦
        (x - ∫ y, y ∂paretoMeasure 1 ν) / √(variance id (paretoMeasure 1 ν))) α /
        ((ν / (ν - 1)) * (1 / √(variance id (paretoMeasure 1 ν))) * α ^ (-(1 / ν))))
      (𝓝[>] 0) (𝓝 1) := by
  have : IsProbabilityMeasure (paretoMeasure 1 ν) :=
    isProbabilityMeasure_paretoMeasure zero_lt_one (by linarith)
  simpa [tailMeanRV_def, id_eq] using tendsto_tailMeanRV_pareto (P := paretoMeasure 1 ν)
    measurable_id hν (fun x hx ↦ paretoMeasure_real_Ici_of_le (by linarith) hx)

end ParetoTailLeverage

end Papers.arxiv_2602_09127
