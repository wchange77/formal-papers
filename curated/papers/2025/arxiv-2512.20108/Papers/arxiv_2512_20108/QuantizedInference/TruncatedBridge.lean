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

public import Papers.arxiv_2512_20108.QuantizedInference.ScalarChannel
public import TauCeti.Probability.Distributions.TruncatedNormal.Basic

import TauCeti.Probability.Distributions.TruncatedNormal.Moments

/-!
# Truncated-Normal Bridge for Scalar Quantized Posteriors

This module connects the scalar quantized posterior expectation
`integral_id_quantCoordPosteriorMeasure` from
`Papers.arxiv_2512_20108.QuantizedInference.ScalarChannel` to
`TauCeti.Probability.truncatedNormalMeasure` on extended-real quantization bins $(l_i, u_i]$
(Sections III and Appendix B of *Generative Spectrum Cartography: Unified Reconstruction and Active
Sensing via Diffusion Models*, `arXiv:2512.20108v2`), under standard Lean axioms.

## Main declarations

* `integral_id_truncatedNormalMeasure_eq_add_mul_quantCorrectionTerm`,
  `integral_id_quantCoordPosteriorMeasure_eq_truncatedNormal`: exact extended-real bridges to
  `TauCeti.Probability.truncatedNormalMeasure`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

namespace Papers.arxiv_2512_20108

open scoped Papers.arxiv_2512_20108

/-- Exact bridge from `TauCeti.Probability.truncatedNormalMeasure` on $(l_i, u_i]$ in
$[-\infty, +\infty]$ to `quantCorrectionTerm`: for $s > 0$ and $l_i < u_i$, the expectation of
$\mathcal{N}(\mu_i, s^2)$ truncated to $(l_i, u_i]$ equals $\mu_i + s \Delta_i$. -/
theorem integral_id_truncatedNormalMeasure_eq_add_mul_quantCorrectionTerm
    (μ_i : ℝ) {s : ℝ} {l_i u_i : EReal} (hs : 0 < s) (hlu : l_i < u_i) :
    ∫ r_i, r_i ∂(TauCeti.Probability.truncatedNormalMeasure μ_i (s ^ 2).toNNReal
        (Real.toEReal ⁻¹' Set.Ioc l_i u_i)) =
      μ_i + s * quantCorrectionTerm (quantLowerBound l_i μ_i s) (quantUpperBound u_i μ_i s) := by
  have hv : (s ^ 2).toNNReal ≠ 0 := by simp [hs.ne']
  have hpdf (e : EReal) : TauCeti.Probability.gaussianPDFRealEReal μ_i (s ^ 2).toNNReal e =
      stdNormalPDFEReal (quantStdBound e μ_i s) / s := by
    induction e with
    | bot => simp
    | coe x =>
      simp only [TauCeti.Probability.gaussianPDFRealEReal_coe, quantStdBound_coe,
        stdNormalPDFEReal_coe, stdNormalPDF_def]
      rw [TauCeti.Probability.gaussianPDFReal_eq_gaussianPDFReal_zero_one μ_i (s ^ 2).toNNReal x,
        Real.coe_toNNReal (s ^ 2) (sq_nonneg s), Real.sqrt_sq hs.le]
    | top => simp
  have hc : stdNormalCDFEReal (quantStdBound u_i μ_i s) -
      stdNormalCDFEReal (quantStdBound l_i μ_i s) ≠ 0 :=
    (sub_pos_of_lt_stdNormalCDFEReal (quantStdBound_lt_of_lt hs hlu)).ne'
  rw [TauCeti.Probability.integral_id_truncatedNormalMeasure (m := μ_i) hv hlu
      (Set.preimage_mono Set.Ioo_subset_Ioc_self) (Set.preimage_mono Set.Ioc_subset_Icc_self),
    Real.coe_toNNReal (s ^ 2) (sq_nonneg s), hpdf l_i, hpdf u_i, ← quantizedCoordLikelihood_def,
    quantizedCoordLikelihood_eq_stdNormalCDF_sub hs hlu.le μ_i, quantCorrectionTerm_def,
    quantLowerBound_def, quantUpperBound_def]
  field_simp [hs.ne', hc]

/-- The scalar quantized posterior expectation is the convex combination of $\mu_i$ and the mean of
`TauCeti.Probability.truncatedNormalMeasure` on $(l_i, u_i]$ with variance $s^2$. -/
theorem integral_id_quantCoordPosteriorMeasure_eq_truncatedNormal
    (μ_i γ_t : ℝ) {σ_e : ℝ} {l_i u_i : EReal} (hσ : 0 < σ_e) (hlu : l_i < u_i) :
    let s := aggregateNoiseStd γ_t σ_e
    let α := γ_t ^ 2 / (γ_t ^ 2 + σ_e ^ 2)
    ∫ x_i, x_i ∂(quantCoordPosteriorMeasure μ_i γ_t σ_e l_i u_i) =
      (1 - α) * μ_i + α * ∫ r_i, r_i
        ∂(TauCeti.Probability.truncatedNormalMeasure μ_i (s ^ 2).toNNReal
          (Real.toEReal ⁻¹' Set.Ioc l_i u_i)) := by
  intro s α
  rw [integral_id_truncatedNormalMeasure_eq_add_mul_quantCorrectionTerm μ_i
    (aggregateNoiseStd_pos hσ) hlu]
  exact (integral_id_quantCoordPosteriorMeasure_eq_convex_comb μ_i γ_t hσ hlu).2

end Papers.arxiv_2512_20108
