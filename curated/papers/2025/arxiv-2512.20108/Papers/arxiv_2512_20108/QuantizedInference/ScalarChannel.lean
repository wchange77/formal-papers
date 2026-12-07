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

public import Papers.arxiv_2512_20108.QuantizedInference.Bounds

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Real
import TauCeti.Probability.Distributions.Gaussian.IntegrationByParts

/-!
# Scalar Quantized Channel Posterior and Partition Function

This module formalizes the scalar quantized normalizing partition function $C_i$, Gaussian
convolution identity, log-partition derivative (Tweedie) identity, scalar Bayesian posterior
measure $p(x_{0,i} \mid \mathbf{x}_t, y_i)$, and closed-form posterior expectation
(Sections III and Appendix B of *Generative Spectrum Cartography: Unified Reconstruction and Active
Sensing via Diffusion Models*, `arXiv:2512.20108v2`), under standard Lean axioms, re-exporting
`Papers.arxiv_2512_20108.QuantizedInference.Bounds`.

## Main declarations

* `quantCoordPartition`, `quantCoordPartition_eq_integral_gaussianPDFReal`,
  `quantCoordPartition_eq_stdNormalCDF_sub`, `hasDerivAt_quantCoordPartition_mean`,
  `hasDerivAt_log_quantCoordPartition_mean`: scalar partition function $C_i$, convolution identity,
  and log-partition score identity.
* `quantCoordPosteriorMeasure`, `isProbabilityMeasure_quantCoordPosteriorMeasure`,
  `quantCoordPosteriorMeasure_eq_withDensity_volume`, `integrable_id_quantCoordPosteriorMeasure`,
  `integral_id_quantCoordPosteriorMeasure`,
  `integral_id_quantCoordPosteriorMeasure_eq_add_mul_deriv_log`,
  `integral_id_quantCoordPosteriorMeasure_eq_convex_comb`: scalar quantized Bayesian posterior
  measure, Tweedie identity, closed-form expectation, and convex combination representation.

## Source correspondence

* Section III (`IEEE_TAES_regular_template_latex.tex`, `lines 659–690`) and Appendix B (`lines
  1518–1586`):
  `quantCoordPartition`, `quantCoordPartition_eq_stdNormalCDF_sub`,
  `hasDerivAt_log_quantCoordPartition_mean`, `quantCoordPosteriorMeasure`,
  `integral_id_quantCoordPosteriorMeasure`,
  `integral_id_quantCoordPosteriorMeasure_eq_add_mul_deriv_log`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

namespace Papers.arxiv_2512_20108

open scoped Papers.arxiv_2512_20108

/-! ### Scalar Quantized Bayesian Posterior and Partition Function -/

/-- Normalizing constant (partition function) of the scalar quantized Bayesian posterior:
$C_i = \int \mathcal{N}(x_{0,i}; \mu_i, \gamma_t^2)\, p(y_i \mid x_{0,i})\, \mathrm{d}x_{0,i}$. -/
def quantCoordPartition (μ_i γ_t σ_e : ℝ) (l_i u_i : EReal) : ℝ :=
  ∫ x_i, quantizedCoordLikelihood σ_e l_i u_i x_i
    ∂(ProbabilityTheory.gaussianReal μ_i (γ_t ^ 2).toNNReal)

lemma quantCoordPartition_def (μ_i γ_t σ_e : ℝ) (l_i u_i : EReal) :
    quantCoordPartition μ_i γ_t σ_e l_i u_i =
      ∫ x_i, quantizedCoordLikelihood σ_e l_i u_i x_i
        ∂(ProbabilityTheory.gaussianReal μ_i (γ_t ^ 2).toNNReal) := by rfl

theorem quantCoordPartition_nonneg (μ_i γ_t : ℝ) {σ_e : ℝ} (hσ : 0 < σ_e)
    {l_i u_i : EReal} (hlu : l_i ≤ u_i) :
    0 ≤ quantCoordPartition μ_i γ_t σ_e l_i u_i :=
  integral_nonneg fun x_i ↦ quantizedCoordLikelihood_nonneg hσ hlu x_i

theorem quantCoordPartition_le_one (μ_i γ_t : ℝ) {σ_e : ℝ} (hσ : 0 < σ_e)
    {l_i u_i : EReal} (hlu : l_i ≤ u_i) :
    quantCoordPartition μ_i γ_t σ_e l_i u_i ≤ 1 := by
  rw [quantCoordPartition_def]
  refine (integral_mono ((integrable_const (1 : ℝ)).mono'
    (measurable_quantizedCoordLikelihood σ_e l_i u_i).aestronglyMeasurable
    (ae_of_all _ fun x_i ↦ ?_)) (integrable_const 1)
    (fun x_i ↦ quantizedCoordLikelihood_le_one hσ hlu x_i)).trans_eq (by simp)
  rw [Real.norm_of_nonneg (quantizedCoordLikelihood_nonneg hσ hlu x_i)]
  exact quantizedCoordLikelihood_le_one hσ hlu x_i

/-- For nonzero prior standard deviation $\gamma_t \ne 0$, the partition function equals the
Lebesgue integral of the prior Gaussian density times the quantized coordinate likelihood. -/
theorem quantCoordPartition_eq_integral_gaussianPDFReal
    (μ_i : ℝ) {γ_t : ℝ} (hγ : γ_t ≠ 0) (σ_e : ℝ) (l_i u_i : EReal) :
    quantCoordPartition μ_i γ_t σ_e l_i u_i =
      ∫ x_i, ProbabilityTheory.gaussianPDFReal μ_i (γ_t ^ 2).toNNReal x_i *
        quantizedCoordLikelihood σ_e l_i u_i x_i := by
  have hv : (γ_t ^ 2).toNNReal ≠ 0 := by simp [hγ]
  rw [quantCoordPartition_def, ProbabilityTheory.integral_gaussianReal_eq_integral_smul hv]; rfl

/-- **Gaussian convolution partition identity**: for $\sigma_e > 0$ and $l_i \le u_i$, integrating
the coordinate likelihood against $\mathcal{N}(\mu_i, \gamma_t^2)$ yields the convolved Gaussian
interval probability $\Phi(b_i) - \Phi(a_i)$ with aggregate scale
$s = \sqrt{\gamma_t^2 + \sigma_e^2}$, uniformly for all $\gamma_t \in \mathbb{R}$. -/
theorem quantCoordPartition_eq_stdNormalCDF_sub
    (μ_i γ_t : ℝ) {σ_e : ℝ} {l_i u_i : EReal} (hσ : 0 < σ_e) (hlu : l_i ≤ u_i) :
    quantCoordPartition μ_i γ_t σ_e l_i u_i =
      stdNormalCDFEReal (quantUpperBound u_i μ_i (aggregateNoiseStd γ_t σ_e)) -
        stdNormalCDFEReal (quantLowerBound l_i μ_i (aggregateNoiseStd γ_t σ_e)) := by
  let ν₁ : Measure ℝ := ProbabilityTheory.gaussianReal μ_i (γ_t ^ 2).toNNReal
  let ν₂ : Measure ℝ := ProbabilityTheory.gaussianReal 0 (σ_e ^ 2).toNNReal
  let A : Set ℝ := Real.toEReal ⁻¹' Set.Ioc l_i u_i
  have hA_meas : MeasurableSet A := measurableSet_Ioc.preimage measurable_coe_real_ereal
  have hconv : ν₁ ∗ ν₂ =
      ProbabilityTheory.gaussianReal μ_i ((γ_t ^ 2).toNNReal + (σ_e ^ 2).toNNReal) := by
    simpa [add_zero] using ProbabilityTheory.gaussianReal_conv_gaussianReal
      (m₁ := μ_i) (m₂ := 0) (v₁ := (γ_t ^ 2).toNNReal) (v₂ := (σ_e ^ 2).toNNReal)
  have hv_eq : (γ_t ^ 2).toNNReal + (σ_e ^ 2).toNNReal =
      ((aggregateNoiseStd γ_t σ_e) ^ 2).toNNReal :=
    NNReal.coe_injective <| by
      rw [NNReal.coe_add, Real.coe_toNNReal _ (sq_nonneg _), Real.coe_toNNReal _ (sq_nonneg _),
        Real.coe_toNNReal _ (sq_nonneg _), aggregateNoiseStd_sq]
  have hs_pos : 0 < aggregateNoiseStd γ_t σ_e := aggregateNoiseStd_pos hσ
  have hs_ioc : Set.Ioc l_i u_i = Set.Iic u_i \ Set.Iic l_i := by
    ext z; simp only [Set.mem_Ioc, Set.mem_sdiff, Set.mem_Iic, not_le, and_comm]
  have hLHS : (ν₁ ∗ ν₂).real A =
      stdNormalCDFEReal (quantUpperBound u_i μ_i (aggregateNoiseStd γ_t σ_e)) -
        stdNormalCDFEReal (quantLowerBound l_i μ_i (aggregateNoiseStd γ_t σ_e)) := by
    rw [hconv, hv_eq]; dsimp only [A]
    rw [hs_ioc, Set.preimage_sdiff,
      MeasureTheory.measureReal_sdiff (Set.preimage_mono (Set.Iic_subset_Iic.mpr hlu))
        (measurableSet_Iic.preimage measurable_coe_real_ereal),
      measureReal_gaussianReal_preimage_Iic_eq_stdNormalCDFEReal μ_i hs_pos u_i,
      measureReal_gaussianReal_preimage_Iic_eq_stdNormalCDFEReal μ_i hs_pos l_i,
      ← quantUpperBound_def u_i, ← quantLowerBound_def l_i]
  have hadd_meas : Measurable fun p : ℝ × ℝ ↦ p.1 + p.2 := by fun_prop
  have hindInt : Integrable (fun p : ℝ × ℝ ↦ A.indicator (1 : ℝ → ℝ) (p.1 + p.2)) (ν₁.prod ν₂) :=
    (integrable_const (1 : ℝ)).mono'
      ((measurable_const.indicator hA_meas).comp hadd_meas).aestronglyMeasurable
      (ae_of_all _ fun p ↦ by by_cases hp : p.1 + p.2 ∈ A <;> simp [hp])
  have hRHS : (ν₁ ∗ ν₂).real A = quantCoordPartition μ_i γ_t σ_e l_i u_i := by
    rw [Measure.conv, map_measureReal_apply hadd_meas hA_meas,
      ← integral_indicator_one (hadd_meas hA_meas),
      show ((fun p : ℝ × ℝ ↦ p.1 + p.2) ⁻¹' A).indicator (1 : ℝ × ℝ → ℝ) =
          fun p : ℝ × ℝ ↦ A.indicator (1 : ℝ → ℝ) (p.1 + p.2) by
        ext p; by_cases hp : p.1 + p.2 ∈ A <;> simp [hp],
      integral_prod _ hindInt, quantCoordPartition_def]
    refine integral_congr_ae (ae_of_all _ fun x_i ↦ ?_); dsimp only
    have hmap : ν₂.map (fun y ↦ x_i + y) =
        ProbabilityTheory.gaussianReal x_i (σ_e ^ 2).toNNReal := by
      simpa [ν₂, add_zero] using
        ProbabilityTheory.gaussianReal_map_const_add (μ := 0) (v := (σ_e ^ 2).toNNReal) x_i
    rw [← integral_map (by fun_prop : Measurable fun y : ℝ ↦ x_i + y).aemeasurable
      (measurable_one.indicator hA_meas).aestronglyMeasurable,
      hmap, integral_indicator_one hA_meas, ← quantizedCoordLikelihood_def]
  exact hRHS.symm.trans hLHS

theorem quantCoordPartition_pos (μ_i γ_t : ℝ) {σ_e : ℝ} {l_i u_i : EReal}
    (hσ : 0 < σ_e) (hlu : l_i < u_i) :
    0 < quantCoordPartition μ_i γ_t σ_e l_i u_i := by
  rw [quantCoordPartition_eq_stdNormalCDF_sub μ_i γ_t hσ hlu.le]
  exact sub_pos_of_lt_stdNormalCDFEReal
    (quantLowerBound_lt_quantUpperBound hlu (aggregateNoiseStd_pos hσ))

/-- Derivative of the partition function $C_i(\mu_i)$ with respect to the prior mean $\mu_i$. -/
theorem hasDerivAt_quantCoordPartition_mean (γ_t : ℝ) {σ_e : ℝ} {l_i u_i : EReal}
    (hσ : 0 < σ_e) (hlu : l_i ≤ u_i) (μ_i : ℝ) :
    HasDerivAt (fun μ ↦ quantCoordPartition μ γ_t σ_e l_i u_i)
      ((stdNormalPDFEReal (quantLowerBound l_i μ_i (aggregateNoiseStd γ_t σ_e)) -
          stdNormalPDFEReal (quantUpperBound u_i μ_i (aggregateNoiseStd γ_t σ_e))) /
        aggregateNoiseStd γ_t σ_e) μ_i := by
  let s := aggregateNoiseStd γ_t σ_e
  have hs : 0 < s := aggregateNoiseStd_pos hσ
  rw [show (fun μ ↦ quantCoordPartition μ γ_t σ_e l_i u_i) =
      fun μ ↦ stdNormalCDFEReal (quantStdBound u_i μ s) -
        stdNormalCDFEReal (quantStdBound l_i μ s) from funext fun μ ↦ by
    rw [quantCoordPartition_eq_stdNormalCDF_sub μ γ_t hσ hlu, quantLowerBound_def,
      quantUpperBound_def]]
  refine ((hasDerivAt_stdNormalCDFEReal_quantStdBound u_i hs μ_i).sub
    (hasDerivAt_stdNormalCDFEReal_quantStdBound l_i hs μ_i)).congr_deriv ?_
  rw [quantLowerBound_def, quantUpperBound_def]; ring

/-- Log-partition derivative identity:
$\partial \ln C_i / \partial \mu_i = (\phi(a_i) - \phi(b_i)) / (s (\Phi(b_i) - \Phi(a_i))) =
\Delta_i / s$. -/
theorem hasDerivAt_log_quantCoordPartition_mean (γ_t : ℝ) {σ_e : ℝ} {l_i u_i : EReal}
    (hσ : 0 < σ_e) (hlu : l_i < u_i) (μ_i : ℝ) :
    HasDerivAt (fun μ ↦ Real.log (quantCoordPartition μ γ_t σ_e l_i u_i))
      (quantCorrectionTerm (quantLowerBound l_i μ_i (aggregateNoiseStd γ_t σ_e))
        (quantUpperBound u_i μ_i (aggregateNoiseStd γ_t σ_e)) / aggregateNoiseStd γ_t σ_e) μ_i := by
  have hCpos := quantCoordPartition_pos μ_i γ_t hσ hlu
  refine ((hasDerivAt_quantCoordPartition_mean γ_t hσ hlu.le μ_i).log hCpos.ne').congr_deriv ?_
  rw [quantCoordPartition_eq_stdNormalCDF_sub μ_i γ_t hσ hlu.le, quantCorrectionTerm_def]; ring

/-- The scalar quantized Bayesian posterior measure $p(x_{0,i} \mid \mathbf{x}_t, y_i)$ obtained
by tilting the Gaussian prior $\mathcal{N}(\mu_i, \gamma_t^2)$ with $p(y_i \mid x_{0,i}) / C_i$. -/
def quantCoordPosteriorMeasure (μ_i γ_t σ_e : ℝ) (l_i u_i : EReal) : Measure ℝ :=
  (ProbabilityTheory.gaussianReal μ_i (γ_t ^ 2).toNNReal).withDensity
    (fun x_i ↦ ENNReal.ofReal
      (quantizedCoordLikelihood σ_e l_i u_i x_i / quantCoordPartition μ_i γ_t σ_e l_i u_i))

lemma quantCoordPosteriorMeasure_def (μ_i γ_t σ_e : ℝ) (l_i u_i : EReal) :
    quantCoordPosteriorMeasure μ_i γ_t σ_e l_i u_i =
      (ProbabilityTheory.gaussianReal μ_i (γ_t ^ 2).toNNReal).withDensity
        (fun x_i ↦ ENNReal.ofReal
          (quantizedCoordLikelihood σ_e l_i u_i x_i /
            quantCoordPartition μ_i γ_t σ_e l_i u_i)) := by rfl

theorem isProbabilityMeasure_quantCoordPosteriorMeasure (μ_i γ_t : ℝ) {σ_e : ℝ}
    {l_i u_i : EReal} (hσ : 0 < σ_e) (hlu : l_i < u_i) :
    IsProbabilityMeasure (quantCoordPosteriorMeasure μ_i γ_t σ_e l_i u_i) := by
  constructor
  let C : ℝ := quantCoordPartition μ_i γ_t σ_e l_i u_i
  have hCpos : 0 < C := quantCoordPartition_pos μ_i γ_t hσ hlu
  have hint : Integrable (fun x_i ↦ quantizedCoordLikelihood σ_e l_i u_i x_i / C)
      (ProbabilityTheory.gaussianReal μ_i (γ_t ^ 2).toNNReal) :=
    (integrable_const (1 / C)).mono'
      ((measurable_quantizedCoordLikelihood σ_e l_i u_i).div_const C).aestronglyMeasurable
      (ae_of_all _ fun x_i ↦ by
        rw [Real.norm_of_nonneg (div_nonneg (quantizedCoordLikelihood_nonneg hσ hlu.le x_i)
          hCpos.le)]
        exact div_le_div_of_nonneg_right (quantizedCoordLikelihood_le_one hσ hlu.le x_i) hCpos.le)
  rw [quantCoordPosteriorMeasure_def, withDensity_apply _ MeasurableSet.univ,
    Measure.restrict_univ, ← ofReal_integral_eq_lintegral_ofReal hint
      (ae_of_all _ fun x_i ↦
        div_nonneg (quantizedCoordLikelihood_nonneg hσ hlu.le x_i) hCpos.le),
    integral_div, ← quantCoordPartition_def, div_self hCpos.ne', ENNReal.ofReal_one]

/-- For nonzero prior standard deviation $\gamma_t \ne 0$, the coordinate posterior has explicit
Lebesgue density $\mathcal{N}(x_{0,i}; \mu_i, \gamma_t^2) p(y_i \mid x_{0,i}) / C_i$. -/
theorem quantCoordPosteriorMeasure_eq_withDensity_volume
    (μ_i : ℝ) {γ_t : ℝ} (hγ : γ_t ≠ 0) {σ_e : ℝ} (hσ : 0 < σ_e)
    {l_i u_i : EReal} (hlu : l_i < u_i) :
    quantCoordPosteriorMeasure μ_i γ_t σ_e l_i u_i =
      volume.withDensity (fun x_i ↦ ENNReal.ofReal
        (ProbabilityTheory.gaussianPDFReal μ_i (γ_t ^ 2).toNNReal x_i *
          quantizedCoordLikelihood σ_e l_i u_i x_i /
            quantCoordPartition μ_i γ_t σ_e l_i u_i)) := by
  have hv : (γ_t ^ 2).toNNReal ≠ 0 := by simp [hγ]
  have hCpos : 0 < quantCoordPartition μ_i γ_t σ_e l_i u_i :=
    quantCoordPartition_pos μ_i γ_t hσ hlu
  rw [quantCoordPosteriorMeasure_def, ProbabilityTheory.gaussianReal_of_var_ne_zero μ_i hv,
    ← withDensity_mul volume (ProbabilityTheory.measurable_gaussianPDF μ_i (γ_t ^ 2).toNNReal)
      ((measurable_quantizedCoordLikelihood σ_e l_i u_i).div_const _).ennreal_ofReal]
  refine congrArg (volume.withDensity ·) (funext fun x_i ↦ ?_)
  rw [Pi.mul_apply, ProbabilityTheory.gaussianPDF, ← ENNReal.ofReal_mul'
    (div_nonneg (quantizedCoordLikelihood_nonneg hσ hlu.le x_i) hCpos.le), mul_div_assoc']

theorem integrable_id_quantCoordPosteriorMeasure (μ_i γ_t : ℝ) {σ_e : ℝ} {l_i u_i : EReal}
    (hσ : 0 < σ_e) (hlu : l_i < u_i) :
    Integrable id (quantCoordPosteriorMeasure μ_i γ_t σ_e l_i u_i) := by
  let C : ℝ := quantCoordPartition μ_i γ_t σ_e l_i u_i
  have hCpos : 0 < C := quantCoordPartition_pos μ_i γ_t hσ hlu
  have hf_meas : Measurable fun x_i ↦
      ENNReal.ofReal (quantizedCoordLikelihood σ_e l_i u_i x_i / C) :=
    ((measurable_quantizedCoordLikelihood σ_e l_i u_i).div_const C).ennreal_ofReal
  rw [quantCoordPosteriorMeasure_def, integrable_withDensity_iff hf_meas
    (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  refine (((ProbabilityTheory.memLp_id_gaussianReal 1).integrable le_rfl).const_mul (1 / C)).mono
    (measurable_id.mul hf_meas.ennreal_toReal).aestronglyMeasurable (ae_of_all _ fun x_i ↦ ?_)
  have hnn := div_nonneg (quantizedCoordLikelihood_nonneg hσ hlu.le x_i) hCpos.le
  have hle := div_le_div_of_nonneg_right (quantizedCoordLikelihood_le_one hσ hlu.le x_i) hCpos.le
  rw [id_eq, ENNReal.toReal_ofReal hnn, norm_mul, norm_mul, Real.norm_of_nonneg hnn,
    Real.norm_of_nonneg (one_div_nonneg.mpr hCpos.le), mul_comm ‖x_i‖]
  exact mul_le_mul_of_nonneg_right hle (norm_nonneg x_i)

private lemma integrable_sub_mul_quantizedCoordLikelihood
    (μ_i γ_t : ℝ) {σ_e : ℝ} {l_i u_i : EReal} (hσ : 0 < σ_e) (hlu : l_i ≤ u_i) :
    Integrable (fun x_i ↦ (x_i - μ_i) * quantizedCoordLikelihood σ_e l_i u_i x_i)
      (ProbabilityTheory.gaussianReal μ_i (γ_t ^ 2).toNNReal) := by
  have hid : Integrable (fun x_i ↦ x_i - μ_i)
      (ProbabilityTheory.gaussianReal μ_i (γ_t ^ 2).toNNReal) :=
    ((ProbabilityTheory.memLp_id_gaussianReal 1).integrable le_rfl).sub (integrable_const μ_i)
  refine hid.mono (((continuous_id.sub continuous_const).mul
    (continuous_quantizedCoordLikelihood hσ hlu)).aestronglyMeasurable) (ae_of_all _ fun x_i ↦ ?_)
  rw [norm_mul, Real.norm_of_nonneg (quantizedCoordLikelihood_nonneg hσ hlu x_i)]
  exact mul_le_of_le_one_right (norm_nonneg _) (quantizedCoordLikelihood_le_one hσ hlu x_i)

private lemma integral_deriv_quantizedCoordLikelihood_gaussianReal
    (μ_i γ_t : ℝ) {σ_e : ℝ} {l_i u_i : EReal} (hσ : 0 < σ_e) (hlu : l_i ≤ u_i) :
    ∫ x_i, deriv (quantizedCoordLikelihood σ_e l_i u_i) x_i
        ∂(ProbabilityTheory.gaussianReal μ_i (γ_t ^ 2).toNNReal) =
      (stdNormalPDFEReal (quantLowerBound l_i μ_i (aggregateNoiseStd γ_t σ_e)) -
          stdNormalPDFEReal (quantUpperBound u_i μ_i (aggregateNoiseStd γ_t σ_e))) /
        aggregateNoiseStd γ_t σ_e := by
  let v : ℝ≥0 := (γ_t ^ 2).toNNReal
  let F : ℝ → ℝ → ℝ := fun μ z ↦ quantizedCoordLikelihood σ_e l_i u_i (μ + z)
  let F' : ℝ → ℝ → ℝ := fun μ z ↦
    (stdNormalPDFEReal (quantStdBound l_i (μ + z) σ_e) -
      stdNormalPDFEReal (quantStdBound u_i (μ + z) σ_e)) / σ_e
  have hmap (μ : ℝ) : (ProbabilityTheory.gaussianReal 0 v).map (fun z ↦ μ + z) =
      ProbabilityTheory.gaussianReal μ v := by
    simpa [zero_add] using ProbabilityTheory.gaussianReal_map_const_add (μ := 0) (v := v) μ
  have hF_meas (μ : ℝ) : AEStronglyMeasurable (F μ) (ProbabilityTheory.gaussianReal 0 v) :=
    ((continuous_quantizedCoordLikelihood hσ hlu).comp
      (continuous_const.add continuous_id)).aestronglyMeasurable
  have hF_int : Integrable (F μ_i) (ProbabilityTheory.gaussianReal 0 v) :=
    (integrable_const (1 : ℝ)).mono' (hF_meas μ_i) (ae_of_all _ fun z ↦ by
      rw [Real.norm_of_nonneg (quantizedCoordLikelihood_nonneg hσ hlu _)]
      exact quantizedCoordLikelihood_le_one hσ hlu _)
  have hF'_meas : AEStronglyMeasurable (F' μ_i) (ProbabilityTheory.gaussianReal 0 v) :=
    ((continuous_deriv_quantizedCoordLikelihood σ_e l_i u_i).comp
      (continuous_const.add continuous_id)).aestronglyMeasurable
  have hbound : ∀ᵐ z ∂(ProbabilityTheory.gaussianReal 0 v), ∀ μ ∈ (Set.univ : Set ℝ),
      ‖F' μ z‖ ≤ 2 / σ_e := ae_of_all _ fun z μ _ ↦ norm_stdNormalPDFEReal_sub_div_le hσ _ _
  have hdiff : ∀ᵐ z ∂(ProbabilityTheory.gaussianReal 0 v), ∀ μ ∈ (Set.univ : Set ℝ),
      HasDerivAt (fun m ↦ F m z) (F' μ z) μ := ae_of_all _ fun z μ _ ↦ by
    have hadd : HasDerivAt (fun m : ℝ ↦ m + z) 1 μ := by
      simpa using (hasDerivAt_id μ).add_const z
    exact ((hasDerivAt_quantizedCoordLikelihood hσ hlu (μ + z)).comp μ hadd).congr_deriv
      (by dsimp only [F']; ring)
  have hparam := (hasDerivAt_integral_of_dominated_loc_of_deriv_le Filter.univ_mem
    (Filter.Eventually.of_forall hF_meas) hF_int hF'_meas hbound
    (integrable_const (2 / σ_e)) hdiff).2
  rw [show (fun μ ↦ ∫ z, F μ z ∂(ProbabilityTheory.gaussianReal 0 v)) =
      fun μ ↦ quantCoordPartition μ γ_t σ_e l_i u_i from funext fun μ ↦ by
    rw [quantCoordPartition_def, ← hmap μ,
      integral_map (by fun_prop : Measurable fun z : ℝ ↦ μ + z).aemeasurable
        (continuous_quantizedCoordLikelihood hσ hlu).aestronglyMeasurable]] at hparam
  have hder (x : ℝ) := (hasDerivAt_quantizedCoordLikelihood hσ hlu x).deriv
  have hderivEq : ∫ z, F' μ_i z ∂(ProbabilityTheory.gaussianReal 0 v) =
      ∫ x_i, deriv (quantizedCoordLikelihood σ_e l_i u_i) x_i
        ∂(ProbabilityTheory.gaussianReal μ_i v) := by
    rw [← hmap μ_i, integral_map (by fun_prop : Measurable fun z : ℝ ↦ μ_i + z).aemeasurable]
    · simp_rw [hder]; rfl
    · rw [funext hder]
      exact (continuous_deriv_quantizedCoordLikelihood σ_e l_i u_i).aestronglyMeasurable
  rw [← hderivEq]
  exact hparam.unique (hasDerivAt_quantCoordPartition_mean γ_t hσ hlu μ_i)

private lemma integral_sub_mul_quantizedCoordLikelihood_gaussianReal
    (μ_i γ_t : ℝ) {σ_e : ℝ} {l_i u_i : EReal} (hσ : 0 < σ_e) (hlu : l_i ≤ u_i) :
    ∫ x_i, (x_i - μ_i) * quantizedCoordLikelihood σ_e l_i u_i x_i
        ∂(ProbabilityTheory.gaussianReal μ_i (γ_t ^ 2).toNNReal) =
      γ_t ^ 2 * ((stdNormalPDFEReal (quantLowerBound l_i μ_i (aggregateNoiseStd γ_t σ_e)) -
          stdNormalPDFEReal (quantUpperBound u_i μ_i (aggregateNoiseStd γ_t σ_e))) /
        aggregateNoiseStd γ_t σ_e) := by
  have hdf : Integrable (deriv (quantizedCoordLikelihood σ_e l_i u_i))
      (ProbabilityTheory.gaussianReal μ_i (γ_t ^ 2).toNNReal) := by
    rw [funext fun x ↦ (hasDerivAt_quantizedCoordLikelihood hσ hlu x).deriv]
    exact (integrable_const (2 / σ_e)).mono'
      (continuous_deriv_quantizedCoordLikelihood σ_e l_i u_i).aestronglyMeasurable
      (ae_of_all _ fun x ↦ norm_stdNormalPDFEReal_sub_div_le hσ _ _)
  have hibp := TauCeti.Probability.integral_sub_mul_eq_mul_integral_deriv_gaussianReal
    μ_i (γ_t ^ 2).toNNReal (quantizedCoordLikelihood σ_e l_i u_i)
    (fun x ↦ (hasDerivAt_quantizedCoordLikelihood hσ hlu x).differentiableAt)
    (integrable_sub_mul_quantizedCoordLikelihood μ_i γ_t hσ hlu) hdf
  rwa [Real.coe_toNNReal (γ_t ^ 2) (sq_nonneg γ_t),
    integral_deriv_quantizedCoordLikelihood_gaussianReal μ_i γ_t hσ hlu] at hibp

/-- **Scalar Quantized MMSE Posterior Mean Identity**: for $\sigma_e > 0$, $l_i < u_i$ in
$[-\infty, +\infty]$, and any $\gamma_t \in \mathbb{R}$, $\mathbb{E}[x_{0,i} \mid \mathbf{x}_t,
y_i] = \mu_i + (\gamma_t^2 / s) \Delta_i$. -/
theorem integral_id_quantCoordPosteriorMeasure (μ_i γ_t : ℝ) {σ_e : ℝ} {l_i u_i : EReal}
    (hσ : 0 < σ_e) (hlu : l_i < u_i) :
    ∫ x_i, x_i ∂(quantCoordPosteriorMeasure μ_i γ_t σ_e l_i u_i) =
      μ_i + (γ_t ^ 2 / aggregateNoiseStd γ_t σ_e) *
        quantCorrectionTerm (quantLowerBound l_i μ_i (aggregateNoiseStd γ_t σ_e))
          (quantUpperBound u_i μ_i (aggregateNoiseStd γ_t σ_e)) := by
  let C := quantCoordPartition μ_i γ_t σ_e l_i u_i
  have hCpos : 0 < C := quantCoordPartition_pos μ_i γ_t hσ hlu
  have hf_meas : Measurable fun x_i ↦
      ENNReal.ofReal (quantizedCoordLikelihood σ_e l_i u_i x_i / C) :=
    ((measurable_quantizedCoordLikelihood σ_e l_i u_i).div_const C).ennreal_ofReal
  rw [quantCoordPosteriorMeasure_def, integral_withDensity_eq_integral_toReal_smul hf_meas
    (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top),
    show (fun x_i ↦ (ENNReal.ofReal (quantizedCoordLikelihood σ_e l_i u_i x_i / C)).toReal • x_i) =
        fun x_i ↦ C⁻¹ * (x_i * quantizedCoordLikelihood σ_e l_i u_i x_i) from
      funext fun x_i ↦ by
        rw [smul_eq_mul, ENNReal.toReal_ofReal
          (div_nonneg (quantizedCoordLikelihood_nonneg hσ hlu.le x_i) hCpos.le)]; ring,
    integral_const_mul]
  have hmuf : Integrable (fun x_i ↦ μ_i * quantizedCoordLikelihood σ_e l_i u_i x_i)
      (ProbabilityTheory.gaussianReal μ_i (γ_t ^ 2).toNNReal) :=
    (integrable_const (|μ_i|)).mono'
      (continuous_const.mul (continuous_quantizedCoordLikelihood hσ hlu.le)).aestronglyMeasurable
      (ae_of_all _ fun x_i ↦ by
        rw [Real.norm_eq_abs, abs_mul,
          abs_of_nonneg (quantizedCoordLikelihood_nonneg hσ hlu.le x_i)]
        exact mul_le_of_le_one_right (abs_nonneg μ_i)
          (quantizedCoordLikelihood_le_one hσ hlu.le x_i))
  rw [show (fun x_i ↦ x_i * quantizedCoordLikelihood σ_e l_i u_i x_i) =
        fun x_i ↦ (x_i - μ_i) * quantizedCoordLikelihood σ_e l_i u_i x_i +
          μ_i * quantizedCoordLikelihood σ_e l_i u_i x_i from funext fun x_i ↦ by ring,
    integral_add (integrable_sub_mul_quantizedCoordLikelihood μ_i γ_t hσ hlu.le) hmuf,
    integral_const_mul,
    integral_sub_mul_quantizedCoordLikelihood_gaussianReal μ_i γ_t hσ hlu.le,
    ← quantCoordPartition_def, quantCorrectionTerm_def,
    ← quantCoordPartition_eq_stdNormalCDF_sub μ_i γ_t hσ hlu.le]
  have hsne : aggregateNoiseStd γ_t σ_e ≠ 0 := (aggregateNoiseStd_pos hσ).ne'
  dsimp only [C] at hCpos ⊢
  field_simp [hCpos.ne', hsne]; ring

/-- **Exponential-family Tweedie identity**:
$\mathbb{E}[x_{0,i} \mid \mathbf{x}_t, y_i] = \mu_i + \gamma_t^2 (\partial \ln C_i / \partial
\mu_i)$. -/
theorem integral_id_quantCoordPosteriorMeasure_eq_add_mul_deriv_log
    (μ_i γ_t : ℝ) {σ_e : ℝ} {l_i u_i : EReal} (hσ : 0 < σ_e) (hlu : l_i < u_i) :
    ∫ x_i, x_i ∂(quantCoordPosteriorMeasure μ_i γ_t σ_e l_i u_i) =
      μ_i + γ_t ^ 2 * deriv (fun μ ↦ Real.log (quantCoordPartition μ γ_t σ_e l_i u_i)) μ_i := by
  rw [integral_id_quantCoordPosteriorMeasure μ_i γ_t hσ hlu,
    (hasDerivAt_log_quantCoordPartition_mean γ_t hσ hlu μ_i).deriv]; ring

private lemma add_mul_quantCorrectionTerm_mem_Ioo
    (μ_i : ℝ) {s : ℝ} {l_i u_i : EReal} (hs : 0 < s) (hlu : l_i < u_i) :
    ((μ_i + s * quantCorrectionTerm (quantLowerBound l_i μ_i s)
      (quantUpperBound u_i μ_i s) : ℝ) : EReal) ∈ Set.Ioo l_i u_i := by
  have hmem := quantCorrectionTerm_mem_Ioo (quantLowerBound_lt_quantUpperBound (μ_i := μ_i) hlu hs)
  constructor
  · induction l_i with
    | bot => exact EReal.bot_lt_coe _
    | coe l =>
      have h1 := hmem.1
      rw [quantLowerBound_coe, EReal.coe_lt_coe_iff] at h1
      have hm := mul_lt_mul_of_pos_left h1 hs
      rw [mul_div_cancel₀ _ hs.ne'] at hm
      rw [EReal.coe_lt_coe_iff, quantLowerBound_coe]
      linarith
    | top => exact False.elim (not_top_lt hlu)
  · induction u_i with
    | bot => exact False.elim (not_lt_bot hlu)
    | coe u =>
      have h2 := hmem.2
      rw [quantUpperBound_coe, EReal.coe_lt_coe_iff] at h2
      have hm := mul_lt_mul_of_pos_left h2 hs
      rw [mul_div_cancel₀ _ hs.ne'] at hm
      rw [EReal.coe_lt_coe_iff, quantUpperBound_coe]
      linarith
    | top => exact EReal.coe_lt_top _

/-- The scalar quantized posterior mean is a convex combination of the prior mean $\mu_i$ and the
truncated-normal mean $\mu_i + s \Delta_i \in (l_i, u_i)$. -/
theorem integral_id_quantCoordPosteriorMeasure_eq_convex_comb
    (μ_i γ_t : ℝ) {σ_e : ℝ} {l_i u_i : EReal} (hσ : 0 < σ_e) (hlu : l_i < u_i) :
    let s := aggregateNoiseStd γ_t σ_e
    let α := γ_t ^ 2 / (γ_t ^ 2 + σ_e ^ 2)
    let truncMean := μ_i + s * quantCorrectionTerm (quantLowerBound l_i μ_i s)
      (quantUpperBound u_i μ_i s)
    (truncMean : EReal) ∈ Set.Ioo l_i u_i ∧
      ∫ x_i, x_i ∂(quantCoordPosteriorMeasure μ_i γ_t σ_e l_i u_i) =
        (1 - α) * μ_i + α * truncMean := by
  intro s α truncMean
  have hs : 0 < s := aggregateNoiseStd_pos hσ
  refine ⟨add_mul_quantCorrectionTerm_mem_Ioo μ_i hs hlu, ?_⟩
  rw [integral_id_quantCoordPosteriorMeasure μ_i γ_t hσ hlu]
  dsimp only [α, truncMean, s]; rw [← aggregateNoiseStd_sq γ_t σ_e]
  have hsne : aggregateNoiseStd γ_t σ_e ≠ 0 := hs.ne'
  field_simp [hsne]; ring

end Papers.arxiv_2512_20108
