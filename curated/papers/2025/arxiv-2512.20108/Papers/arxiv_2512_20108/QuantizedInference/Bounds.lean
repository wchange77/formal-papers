module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuntong Gu, Xiangming meng, Zhiyuan Lin,
   Sheng Wu, Linling Kuang, "Generative Spectrum Cartography: Unified Reconstruction and Active
   Sensing via Diffusion Models", arXiv:2512.20108 (v2), https://arxiv.org/abs/2512.20108v2.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_20108.ObservationModels.ScalarQuantizer

/-!
# Standardized Extended-Real Quantization Bounds and Score Corrections

This module formalizes the aggregate noise scale, standardized extended-real bin boundaries,
truncated-Gaussian score correction $\Delta_i$, coordinate likelihood regularity, and half-line
probit limits from Sections II-A2, III, V, and Appendix B of *Generative Spectrum Cartography:
Unified Reconstruction and Active Sensing via Diffusion Models* (`arXiv:2512.20108v2`), under
standard Lean axioms.

## Main declarations

* `aggregateNoiseStd`, `quantLowerBound`, `quantUpperBound`, `quantCorrectionTerm`,
  `quantCorrectionTerm_mem_Ioo`, `quantCorrectionTerm_coe_top_eq_div`,
  `quantCorrectionTerm_bot_coe_eq_neg_div`: aggregate scale $s = \sqrt{\gamma_t^2 + \sigma_e^2}$,
  extended-real bounds $a_i, b_i \in [-\infty, +\infty]$, and score correction $\Delta_i$.
* `hasDerivAt_stdNormalCDFEReal_quantStdBound`, `measurable_quantizedCoordLikelihood`,
  `continuous_quantizedCoordLikelihood`, `hasDerivAt_quantizedCoordLikelihood`: regularity and
  derivatives of the extended-real quantized coordinate likelihood.
* `tendsto_stdNormalPDF_atTop`, `tendsto_quantCorrectionTerm_atTop`,
  `tendsto_quantCorrectionTerm_atBot`: half-line probit score limits.

## Source correspondence

* Section III (`IEEE_TAES_regular_template_latex.tex`, `lines 659–690`) and Appendix B (`lines
  1518–1586`):
  `aggregateNoiseStd`, `quantLowerBound`, `quantUpperBound`, `quantCorrectionTerm`,
  `hasDerivAt_stdNormalCDFEReal_quantStdBound`, `hasDerivAt_quantizedCoordLikelihood`.
* Section V (`IEEE_TAES_regular_template_latex.tex`, `lines 1310–1378`, Table II
  `\label{tab:results_quantized}` and Fig. 6 `\label{fig:active_learning_quantized}`):
  `tendsto_quantCorrectionTerm_atTop`, `tendsto_quantCorrectionTerm_atBot`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace Papers.arxiv_2512_20108

open scoped Papers.arxiv_2512_20108

/-! ### Extended-Real Bounds, Score Correction, and Coordinate Likelihood Regularity -/

/-- Aggregate observation-plus-prior standard deviation $s = \sqrt{\gamma_t^2 + \sigma_e^2}$. -/
def aggregateNoiseStd (γ_t σ_e : ℝ) : ℝ := Real.sqrt (γ_t ^ 2 + σ_e ^ 2)

lemma aggregateNoiseStd_def (γ_t σ_e : ℝ) :
    aggregateNoiseStd γ_t σ_e = Real.sqrt (γ_t ^ 2 + σ_e ^ 2) := by rfl

theorem aggregateNoiseStd_nonneg (γ_t σ_e : ℝ) : 0 ≤ aggregateNoiseStd γ_t σ_e :=
  Real.sqrt_nonneg _

theorem aggregateNoiseStd_sq (γ_t σ_e : ℝ) : aggregateNoiseStd γ_t σ_e ^ 2 = γ_t ^ 2 + σ_e ^ 2 :=
  Real.sq_sqrt (by positivity)

theorem aggregateNoiseStd_pos {γ_t σ_e : ℝ} (hσ : 0 < σ_e) : 0 < aggregateNoiseStd γ_t σ_e :=
  Real.sqrt_pos.mpr (add_pos_of_nonneg_of_pos (sq_nonneg γ_t) (sq_pos_of_pos hσ))

theorem aggregateNoiseStd_pos_of_ne {γ_t σ_e : ℝ} (hne : γ_t ≠ 0 ∨ σ_e ≠ 0) :
    0 < aggregateNoiseStd γ_t σ_e := by
  refine Real.sqrt_pos.mpr ?_
  rcases hne with hγ | hσ
  · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hγ) (sq_nonneg σ_e)
  · exact add_pos_of_nonneg_of_pos (sq_nonneg γ_t) (sq_pos_of_ne_zero hσ)

theorem aggregateNoiseStd_zero_prior {σ_e : ℝ} (hσ : 0 ≤ σ_e) : aggregateNoiseStd 0 σ_e = σ_e := by
  rw [aggregateNoiseStd_def, zero_pow two_ne_zero, zero_add, Real.sqrt_sq hσ]

/-- Standardized lower endpoint $a_i = (l_i - \mu_i) / s \in [-\infty, +\infty]$ of quantization
bin $(l_i, u_i]$. -/
def quantLowerBound (l_i : EReal) (μ_i s : ℝ) : EReal := quantStdBound l_i μ_i s

lemma quantLowerBound_def (l_i : EReal) (μ_i s : ℝ) :
    quantLowerBound l_i μ_i s = quantStdBound l_i μ_i s := by rfl

@[simp, grind =]
theorem quantLowerBound_coe (l_i μ_i s : ℝ) :
    quantLowerBound (l_i : EReal) μ_i s = (((l_i - μ_i) / s : ℝ) : EReal) := by
  rw [quantLowerBound_def, quantStdBound_coe]

@[simp, grind =]
theorem quantLowerBound_bot (μ_i s : ℝ) : quantLowerBound ⊥ μ_i s = ⊥ := by
  rw [quantLowerBound_def, quantStdBound_bot]

@[simp, grind =]
theorem quantLowerBound_top (μ_i s : ℝ) : quantLowerBound ⊤ μ_i s = ⊤ := by
  rw [quantLowerBound_def, quantStdBound_top]

/-- Standardized upper endpoint $b_i = (u_i - \mu_i) / s \in [-\infty, +\infty]$ of quantization
bin $(l_i, u_i]$. -/
def quantUpperBound (u_i : EReal) (μ_i s : ℝ) : EReal := quantStdBound u_i μ_i s

lemma quantUpperBound_def (u_i : EReal) (μ_i s : ℝ) :
    quantUpperBound u_i μ_i s = quantStdBound u_i μ_i s := by rfl

@[simp, grind =]
theorem quantUpperBound_coe (u_i μ_i s : ℝ) :
    quantUpperBound (u_i : EReal) μ_i s = (((u_i - μ_i) / s : ℝ) : EReal) := by
  rw [quantUpperBound_def, quantStdBound_coe]

@[simp, grind =]
theorem quantUpperBound_bot (μ_i s : ℝ) : quantUpperBound ⊥ μ_i s = ⊥ := by
  rw [quantUpperBound_def, quantStdBound_bot]

@[simp, grind =]
theorem quantUpperBound_top (μ_i s : ℝ) : quantUpperBound ⊤ μ_i s = ⊤ := by
  rw [quantUpperBound_def, quantStdBound_top]

theorem quantLowerBound_lt_quantUpperBound {l_i u_i : EReal} {μ_i s : ℝ}
    (hlu : l_i < u_i) (hs : 0 < s) :
    quantLowerBound l_i μ_i s < quantUpperBound u_i μ_i s :=
  quantStdBound_lt_of_lt hs hlu

theorem quantLowerBound_le_quantUpperBound {l_i u_i : EReal} {μ_i s : ℝ}
    (hlu : l_i ≤ u_i) (hs : 0 < s) :
    quantLowerBound l_i μ_i s ≤ quantUpperBound u_i μ_i s :=
  quantStdBound_le_of_le hs hlu

theorem hasDerivAt_quantLowerBound (l_i : ℝ) {s : ℝ} (_hs : s ≠ 0) (μ_i : ℝ) :
    HasDerivAt (fun μ ↦ (quantLowerBound (l_i : EReal) μ s).toReal) (-1 / s) μ_i := by
  rw [show (fun μ ↦ (quantLowerBound (l_i : EReal) μ s).toReal) = fun μ ↦ (l_i - μ) / s from
    funext fun μ ↦ by rw [quantLowerBound_coe, EReal.toReal_coe]]
  exact ((hasDerivAt_id μ_i).const_sub l_i).div_const s

theorem hasDerivAt_quantUpperBound (u_i : ℝ) {s : ℝ} (_hs : s ≠ 0) (μ_i : ℝ) :
    HasDerivAt (fun μ ↦ (quantUpperBound (u_i : EReal) μ s).toReal) (-1 / s) μ_i := by
  rw [show (fun μ ↦ (quantUpperBound (u_i : EReal) μ s).toReal) = fun μ ↦ (u_i - μ) / s from
    funext fun μ ↦ by rw [quantUpperBound_coe, EReal.toReal_coe]]
  exact ((hasDerivAt_id μ_i).const_sub u_i).div_const s

/-- Derivative of $\mu \mapsto \Phi((e - \mu) / s)$ for arbitrary extended-real endpoint
$e \in [-\infty, +\infty]$ and $s > 0$: $\phi((e - \mu_i) / s) \cdot (-1 / s)$, vanishing at
$\pm\infty$. -/
theorem hasDerivAt_stdNormalCDFEReal_quantStdBound (e : EReal) {s : ℝ} (_hs : 0 < s) (μ_i : ℝ) :
    HasDerivAt (fun μ ↦ stdNormalCDFEReal (quantStdBound e μ s))
      (stdNormalPDFEReal (quantStdBound e μ_i s) * (-1 / s)) μ_i := by
  induction e with
  | bot => simpa using hasDerivAt_const μ_i (0 : ℝ)
  | coe x =>
    simp only [quantStdBound_coe, stdNormalCDFEReal_coe, stdNormalPDFEReal_coe]
    exact (hasDerivAt_stdNormalCDF _).comp μ_i (((hasDerivAt_id μ_i).const_sub x).div_const s)
  | top => simpa using hasDerivAt_const μ_i (1 : ℝ)

/-- Truncated-Gaussian score correction term
$\Delta_i = (\phi(a_i) - \phi(b_i)) / (\Phi(b_i) - \Phi(a_i))$ for $a_i, b_i \in [-\infty,
+\infty]$. -/
def quantCorrectionTerm (a_i b_i : EReal) : ℝ :=
  (stdNormalPDFEReal a_i - stdNormalPDFEReal b_i) /
    (stdNormalCDFEReal b_i - stdNormalCDFEReal a_i)

lemma quantCorrectionTerm_def (a_i b_i : EReal) :
    quantCorrectionTerm a_i b_i =
      (stdNormalPDFEReal a_i - stdNormalPDFEReal b_i) /
        (stdNormalCDFEReal b_i - stdNormalCDFEReal a_i) := by rfl

@[simp, grind =]
theorem quantCorrectionTerm_coe (a_i b_i : ℝ) :
    quantCorrectionTerm (a_i : EReal) (b_i : EReal) =
      (stdNormalPDF a_i - stdNormalPDF b_i) / (stdNormalCDF b_i - stdNormalCDF a_i) := by
  simp [quantCorrectionTerm_def]

theorem quantCorrectionTerm_coe_top_eq_div (a : ℝ) :
    quantCorrectionTerm (a : EReal) ⊤ = stdNormalPDF a / (1 - stdNormalCDF a) := by
  rw [quantCorrectionTerm_def, stdNormalPDFEReal_coe, stdNormalPDFEReal_top, sub_zero,
    stdNormalCDFEReal_top, stdNormalCDFEReal_coe]

theorem quantCorrectionTerm_bot_coe_eq_neg_div (b : ℝ) :
    quantCorrectionTerm ⊥ (b : EReal) = -(stdNormalPDF (-b) / (1 - stdNormalCDF (-b))) := by
  rw [quantCorrectionTerm_def, stdNormalPDFEReal_bot, stdNormalPDFEReal_coe, zero_sub,
    stdNormalCDFEReal_coe, stdNormalCDFEReal_bot, sub_zero, neg_div, ← stdNormalPDF_neg b,
    show stdNormalCDF b = 1 - stdNormalCDF (-b) by rw [stdNormalCDF_neg]; ring]

@[simp, grind =]
theorem quantCorrectionTerm_bot_top : quantCorrectionTerm ⊥ ⊤ = 0 := by
  simp [quantCorrectionTerm_def]

theorem tendsto_stdNormalPDF_atTop : Filter.Tendsto stdNormalPDF Filter.atTop (nhds 0) := by
  have hmul := (Real.tendsto_exp_atBot.comp (Filter.tendsto_neg_atTop_atBot.comp
    ((Filter.tendsto_pow_atTop two_ne_zero).atTop_div_const zero_lt_two))).const_mul
      (Real.sqrt (2 * Real.pi))⁻¹
  rw [mul_zero] at hmul
  exact hmul.congr fun b ↦ by
    dsimp only [Function.comp_def]
    rw [stdNormalPDF_def, TauCeti.Probability.gaussianPDFReal_zero_one]

private theorem hasDerivAt_neg_stdNormalPDF (z : ℝ) :
    HasDerivAt (fun t ↦ -stdNormalPDF t) (z * stdNormalPDF z) z := by
  rw [stdNormalPDF_eq]
  refine (TauCeti.Probability.hasDerivAt_gaussianPDFReal 0 1 z).neg.congr_deriv ?_
  simp only [sub_zero, NNReal.coe_one, div_one]; ring

private theorem intervalIntegral_mul_stdNormalPDF (a b : ℝ) :
    ∫ z in a..b, z * stdNormalPDF z = stdNormalPDF a - stdNormalPDF b := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun z _ ↦ hasDerivAt_neg_stdNormalPDF z)
    ((continuous_id'.mul continuous_stdNormalPDF).intervalIntegrable a b)]
  ring

private theorem intervalIntegral_stdNormalPDF (a b : ℝ) :
    ∫ z in a..b, stdNormalPDF z = stdNormalCDF b - stdNormalCDF a :=
  intervalIntegral.integral_eq_sub_of_hasDerivAt (fun z _ ↦ hasDerivAt_stdNormalCDF z)
    (continuous_stdNormalPDF.intervalIntegrable a b)

private theorem intervalIntegral_linear_stdNormalPDF (c d a b : ℝ) :
    ∫ z in a..b, (c * z + d) * stdNormalPDF z =
      c * (stdNormalPDF a - stdNormalPDF b) + d * (stdNormalCDF b - stdNormalCDF a) := by
  have hlin : (fun z ↦ (c * z + d) * stdNormalPDF z) =
      fun z ↦ c * (z * stdNormalPDF z) + d * stdNormalPDF z := funext fun z ↦ by ring
  have hi1 : IntervalIntegrable (fun z ↦ c * (z * stdNormalPDF z)) volume a b :=
    (continuous_const.mul (continuous_id'.mul continuous_stdNormalPDF)).intervalIntegrable a b
  have hi2 : IntervalIntegrable (fun z ↦ d * stdNormalPDF z) volume a b :=
    (continuous_const.mul continuous_stdNormalPDF).intervalIntegrable a b
  rw [hlin, intervalIntegral.integral_add hi1 hi2, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, intervalIntegral_mul_stdNormalPDF,
    intervalIntegral_stdNormalPDF]

private lemma mul_one_sub_stdNormalCDF_lt_stdNormalPDF (x : ℝ) :
    x * (1 - stdNormalCDF x) < stdNormalPDF x := by
  by_cases hx : x ≤ 0
  · exact (mul_nonpos_of_nonpos_of_nonneg hx (sub_nonneg.mpr (stdNormalCDF_le_one x))).trans_lt
      (stdNormalPDF_pos x)
  · let f : ℝ → ℝ := fun z ↦ (z - x) * stdNormalPDF z
    have hf_cont : Continuous f := (continuous_id'.sub continuous_const).mul continuous_stdNormalPDF
    let δ : ℝ := ∫ z in x..(x + 1), f z
    have hδ : 0 < δ := by
      refine intervalIntegral.integral_pos (by linarith) hf_cont.continuousOn
        (fun z hz ↦ mul_nonneg (sub_nonneg.mpr hz.1.le) (stdNormalPDF_nonneg z))
        ⟨x + 1 / 2, ⟨by linarith, by linarith⟩, mul_pos (by linarith) (stdNormalPDF_pos _)⟩
    have hge : ∀ B : ℝ, x + 1 ≤ B →
        δ ≤ (stdNormalPDF x - stdNormalPDF B) - x * (stdNormalCDF B - stdNormalCDF x) := by
      intro B hB
      have hsplit := intervalIntegral.integral_add_adjacent_intervals
        (hf_cont.intervalIntegrable (μ := volume) x (x + 1))
        (hf_cont.intervalIntegrable (μ := volume) (x + 1) B)
      have htail : 0 ≤ ∫ z in (x + 1)..B, f z :=
        intervalIntegral.integral_nonneg (by linarith) fun z hz ↦
          mul_nonneg (by linarith [hz.1]) (stdNormalPDF_nonneg z)
      have hid : ∫ z in x..B, f z =
          (stdNormalPDF x - stdNormalPDF B) - x * (stdNormalCDF B - stdNormalCDF x) := by
        rw [show f = fun z ↦ (1 * z + -x) * stdNormalPDF z from funext fun z ↦ by dsimp [f]; ring,
          intervalIntegral_linear_stdNormalPDF]
        ring
      linarith
    have hcdf : Filter.Tendsto stdNormalCDF Filter.atTop (nhds 1) := by
      rw [stdNormalCDF_eq]
      exact ProbabilityTheory.tendsto_cdf_atTop (ProbabilityTheory.gaussianReal 0 1)
    have htend : Filter.Tendsto
        (fun B : ℝ ↦ (stdNormalPDF x - stdNormalPDF B) - x * (stdNormalCDF B - stdNormalCDF x))
        Filter.atTop (nhds ((stdNormalPDF x - 0) - x * (1 - stdNormalCDF x))) :=
      (tendsto_const_nhds.sub tendsto_stdNormalPDF_atTop).sub
        (tendsto_const_nhds.mul (hcdf.sub tendsto_const_nhds))
    have hlim : δ ≤ (stdNormalPDF x - 0) - x * (1 - stdNormalCDF x) :=
      le_of_tendsto_of_tendsto tendsto_const_nhds htend (Filter.eventually_atTop.mpr ⟨x + 1, hge⟩)
    linarith

/-- For every nondegenerate extended-real interval $(a, b)$, the standardized truncated-normal mean
$\Delta(a, b)$ lies strictly inside $(a, b)$. -/
theorem quantCorrectionTerm_mem_Ioo {a b : EReal} (hab : a < b) :
    (quantCorrectionTerm a b : EReal) ∈ Set.Ioo a b := by
  have hlt_probit (x : ℝ) : x < stdNormalPDF x / (1 - stdNormalCDF x) :=
    (lt_div_iff₀ (sub_pos.mpr (stdNormalCDF_lt_one x))).mpr
      (mul_one_sub_stdNormalCDF_lt_stdNormalPDF x)
  induction a with
  | bot =>
    induction b with
    | bot => exact False.elim (lt_irrefl _ hab)
    | coe y =>
      rw [quantCorrectionTerm_bot_coe_eq_neg_div]
      exact ⟨EReal.bot_lt_coe _, EReal.coe_lt_coe_iff.mpr (neg_lt.mp (hlt_probit (-y)))⟩
    | top => rw [quantCorrectionTerm_bot_top]; exact ⟨EReal.bot_lt_zero, EReal.zero_lt_top⟩
  | coe x =>
    induction b with
    | bot => exact False.elim (not_lt_of_gt (EReal.bot_lt_coe x) hab)
    | coe y =>
      have hxy : x < y := EReal.coe_lt_coe_iff.mp hab
      have hden : 0 < stdNormalCDF y - stdNormalCDF x := sub_pos_of_lt_stdNormalCDF hxy
      have hpos (c d : ℝ) (h0 : ∀ z ∈ Set.Icc x y, 0 ≤ c * z + d)
          (hm : 0 < c * ((x + y) / 2) + d) :
          0 < c * (stdNormalPDF x - stdNormalPDF y) + d * (stdNormalCDF y - stdNormalCDF x) := by
        rw [← intervalIntegral_linear_stdNormalPDF]
        exact intervalIntegral.integral_pos hxy
          ((((continuous_const.mul continuous_id').add continuous_const).mul
            continuous_stdNormalPDF).continuousOn)
          (fun z hz ↦ mul_nonneg (h0 z (Set.Ioc_subset_Icc_self hz)) (stdNormalPDF_nonneg z))
          ⟨(x + y) / 2, ⟨by linarith, by linarith⟩, mul_pos hm (stdNormalPDF_pos _)⟩
      have h1 := hpos 1 (-x) (fun z hz ↦ by linarith [hz.1]) (by linarith)
      have h2 := hpos (-1) y (fun z hz ↦ by linarith [hz.2]) (by linarith)
      rw [quantCorrectionTerm_coe, Set.mem_Ioo, EReal.coe_lt_coe_iff, EReal.coe_lt_coe_iff,
        lt_div_iff₀ hden, div_lt_iff₀ hden]
      exact ⟨by linarith, by linarith⟩
    | top =>
      rw [quantCorrectionTerm_coe_top_eq_div]
      exact ⟨EReal.coe_lt_coe_iff.mpr (hlt_probit x), EReal.coe_lt_top _⟩
  | top => exact False.elim (not_top_lt hab)

theorem quantCorrectionTerm_pos_of_nonneg {a b : EReal} (ha : 0 ≤ a) (hab : a < b) :
    0 < quantCorrectionTerm a b :=
  EReal.coe_pos.mp (ha.trans_lt (quantCorrectionTerm_mem_Ioo hab).1)

theorem quantCorrectionTerm_neg_of_nonpos {a b : EReal} (hb : b ≤ 0) (hab : a < b) :
    quantCorrectionTerm a b < 0 :=
  EReal.coe_neg'.mp ((quantCorrectionTerm_mem_Ioo hab).2.trans_le hb)

theorem quantCorrectionTerm_neg_symm {a b : EReal} (hab : a < b) :
    quantCorrectionTerm (-b) (-a) = -quantCorrectionTerm a b := by
  have hden : 0 < stdNormalCDFEReal b - stdNormalCDFEReal a :=
    sub_pos_of_lt_stdNormalCDFEReal hab
  simp only [quantCorrectionTerm_def, stdNormalPDFEReal_neg, stdNormalCDFEReal_neg]
  rw [show 1 - stdNormalCDFEReal a - (1 - stdNormalCDFEReal b) =
        stdNormalCDFEReal b - stdNormalCDFEReal a by ring,
    ← neg_div, div_eq_div_iff hden.ne' hden.ne']
  ring

@[grind =]
theorem quantCorrectionTerm_symm_zero {b : EReal} (hb : 0 < b) :
    quantCorrectionTerm (-b) b = 0 := by
  have hsym := quantCorrectionTerm_neg_symm ((EReal.neg_lt_zero.mpr hb).trans hb)
  rw [neg_neg] at hsym
  linarith

lemma norm_stdNormalPDFEReal_sub_div_le {σ_e : ℝ} (hσ : 0 < σ_e) (a b : EReal) :
    ‖(stdNormalPDFEReal a - stdNormalPDFEReal b) / σ_e‖ ≤ 2 / σ_e := by
  have h (e : EReal) : |stdNormalPDFEReal e| ≤ 1 := by
    rw [abs_of_nonneg (stdNormalPDFEReal_nonneg _)]; exact stdNormalPDFEReal_le_one _
  rw [Real.norm_eq_abs, abs_div, abs_of_pos hσ]
  refine div_le_div_of_nonneg_right ?_ hσ.le
  linarith [abs_sub (stdNormalPDFEReal a) (stdNormalPDFEReal b), h a, h b]

private lemma continuous_stdNormalCDFEReal_quantStdBound (e : EReal) (σ_e : ℝ) :
    Continuous fun x : ℝ ↦ stdNormalCDFEReal (quantStdBound e x σ_e) := by
  induction e with
  | bot => simp only [quantStdBound_bot, stdNormalCDFEReal_bot]; exact continuous_const
  | coe r =>
    simp only [quantStdBound_coe, stdNormalCDFEReal_coe]
    exact continuous_stdNormalCDF.comp ((continuous_const.sub continuous_id).div_const σ_e)
  | top => simp only [quantStdBound_top, stdNormalCDFEReal_top]; exact continuous_const

private lemma continuous_stdNormalPDFEReal_quantStdBound (e : EReal) (σ_e : ℝ) :
    Continuous fun x : ℝ ↦ stdNormalPDFEReal (quantStdBound e x σ_e) := by
  induction e with
  | bot => simp only [quantStdBound_bot, stdNormalPDFEReal_bot]; exact continuous_const
  | coe r =>
    simp only [quantStdBound_coe, stdNormalPDFEReal_coe]
    exact continuous_stdNormalPDF.comp ((continuous_const.sub continuous_id).div_const σ_e)
  | top => simp only [quantStdBound_top, stdNormalPDFEReal_top]; exact continuous_const

theorem measurable_quantizedCoordLikelihood (σ_e : ℝ) (l_i u_i : EReal) :
    Measurable (quantizedCoordLikelihood σ_e l_i u_i) := by
  rw [quantizedCoordLikelihood_eq]
  simpa [Measure.real] using ((Measure.measurable_coe
    (measurableSet_Ioc.preimage measurable_coe_real_ereal)).comp
    (ProbabilityTheory.measurable_gaussianReal.comp
      (measurable_id.prodMk measurable_const))).ennreal_toReal

theorem continuous_quantizedCoordLikelihood {σ_e : ℝ} {l_i u_i : EReal}
    (hσ : 0 < σ_e) (hlu : l_i ≤ u_i) :
    Continuous (quantizedCoordLikelihood σ_e l_i u_i) := by
  rw [funext (quantizedCoordLikelihood_eq_stdNormalCDF_sub hσ hlu)]
  exact (continuous_stdNormalCDFEReal_quantStdBound u_i σ_e).sub
    (continuous_stdNormalCDFEReal_quantStdBound l_i σ_e)

theorem hasDerivAt_quantizedCoordLikelihood {σ_e : ℝ} {l_i u_i : EReal}
    (hσ : 0 < σ_e) (hlu : l_i ≤ u_i) (x_i : ℝ) :
    HasDerivAt (quantizedCoordLikelihood σ_e l_i u_i)
      ((stdNormalPDFEReal (quantStdBound l_i x_i σ_e) -
          stdNormalPDFEReal (quantStdBound u_i x_i σ_e)) / σ_e) x_i := by
  rw [funext (quantizedCoordLikelihood_eq_stdNormalCDF_sub hσ hlu)]
  convert (hasDerivAt_stdNormalCDFEReal_quantStdBound u_i hσ x_i).sub
    (hasDerivAt_stdNormalCDFEReal_quantStdBound l_i hσ x_i) using 1
  ring

lemma continuous_deriv_quantizedCoordLikelihood (σ_e : ℝ) (l_i u_i : EReal) :
    Continuous fun x ↦
      (stdNormalPDFEReal (quantStdBound l_i x σ_e) -
        stdNormalPDFEReal (quantStdBound u_i x σ_e)) / σ_e :=
  ((continuous_stdNormalPDFEReal_quantStdBound l_i σ_e).sub
    (continuous_stdNormalPDFEReal_quantStdBound u_i σ_e)).div_const σ_e

/-! ### Half-Line Probit Limits -/

/-- **One-bit half-line limit**: as $b \to +\infty$, $\Delta(a, b)$ converges to the probit
score $\phi(a) / (1 - \Phi(a))$. -/
theorem tendsto_quantCorrectionTerm_atTop (a : ℝ) :
    Filter.Tendsto (fun b : ℝ ↦ quantCorrectionTerm (a : EReal) (b : EReal)) Filter.atTop
      (nhds (stdNormalPDF a / (1 - stdNormalCDF a))) := by
  have hcdf : Filter.Tendsto stdNormalCDF Filter.atTop (nhds 1) := by
    rw [stdNormalCDF_eq]
    exact ProbabilityTheory.tendsto_cdf_atTop (ProbabilityTheory.gaussianReal 0 1)
  have hdiv := Filter.Tendsto.div
    (tendsto_const_nhds (x := stdNormalPDF a) |>.sub tendsto_stdNormalPDF_atTop)
    (hcdf.sub (tendsto_const_nhds (x := stdNormalCDF a)))
    (sub_ne_zero.mpr (stdNormalCDF_lt_one a).ne')
  rw [sub_zero] at hdiv
  exact hdiv.congr fun b ↦ (quantCorrectionTerm_coe a b).symm

/-- **One-bit lower half-line limit**: as $a \to -\infty$, $\Delta(a, b)$ converges to
$-\phi(-b) / (1 - \Phi(-b))$. -/
theorem tendsto_quantCorrectionTerm_atBot (b : ℝ) :
    Filter.Tendsto (fun a : ℝ ↦ quantCorrectionTerm (a : EReal) (b : EReal)) Filter.atBot
      (nhds (-(stdNormalPDF (-b) / (1 - stdNormalCDF (-b))))) := by
  refine ((tendsto_quantCorrectionTerm_atTop (-b)).neg.comp
    Filter.tendsto_neg_atBot_atTop).congr' (Filter.eventually_atBot.mpr ⟨b - 1, fun a ha ↦ ?_⟩)
  dsimp only [Function.comp_def]
  rw [EReal.coe_neg b, EReal.coe_neg a,
    quantCorrectionTerm_neg_symm (EReal.coe_lt_coe_iff.mpr (by linarith)), neg_neg]

end Papers.arxiv_2512_20108
