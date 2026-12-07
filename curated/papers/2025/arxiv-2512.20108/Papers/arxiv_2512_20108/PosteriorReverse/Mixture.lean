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

public import Papers.arxiv_2512_20108.ObservationModels

import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.Probability.Distributions.Gaussian.Fernique
import TauCeti.MeasureTheory.Integral.Bind
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Gaussian.Sum

/-!
# Posterior Reverse Mixture, Plug-In Affine Mean, and MMSE Optimality

This module formalizes the single-step posterior reverse mixture distribution, fixed-variance
plug-in affine reverse transition, Gaussian mixture covariance inflation, and unique MMSE
optimality of the posterior expectation from Section III of *Generative Spectrum Cartography:
Unified Reconstruction and Active Sensing via Diffusion Models* (`arXiv:2512.20108v2`,
`IEEE_TAES_regular_template_latex.tex`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2512_20108.posteriorReverseMean`,
  `Papers.arxiv_2512_20108.posteriorPluginReverseMeasure`,
  `Papers.arxiv_2512_20108.posteriorExactReverseMeasure`: the affine posterior reverse mean, the
  fixed-variance plug-in reverse measure, and the exact latent-signal mixture reverse measure.
* `Papers.arxiv_2512_20108.integral_id_posteriorExactReverseMeasure`: exact Bochner expectation
  of `posteriorExactReverseMeasure`, matching `posteriorPluginReverseMeasure`.
* `Papers.arxiv_2512_20108.posteriorMean_unique_mmse`: orthogonal bias-variance decomposition
  and unique MMSE optimality of the Bochner expectation on `EuclideanSpace ℝ ι`.
* `Papers.arxiv_2512_20108.posteriorExactReverseMeasure_multivariateGaussian`: Gaussian mixture
  covariance inflation $\tilde{\sigma}_t^2 \mathbf{I} + a_t^2 \boldsymbol{\Sigma}_{0 \mid t, y}$.

## Source correspondence

* `IEEE_TAES_regular_template_latex.tex`, Section III (`lines 555–639`):
  `\label{eq:reverse_transition_integral}`,
  `\label{eq:posterior_reverse_mean_def}`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Matrix
open scoped RealInnerProductSpace MatrixOrder NNReal ENNReal ProbabilityTheory

namespace Papers.arxiv_2512_20108

open scoped Papers.arxiv_2512_20108

/-! ### Internal Gaussian mixture helpers -/

section InternalGaussianMixture

private lemma posSemidef_smul_one {ι : Type*} [DecidableEq ι] {c : ℝ} (hc : 0 ≤ c) :
    (c • (1 : Matrix ι ι ℝ)).PosSemidef := Matrix.PosSemidef.one.smul hc

private lemma bind_multivariateGaussian_eq_map_conv {α ι : Type*} [MeasurableSpace α]
    [Fintype ι] [DecidableEq ι]
    (μ : Measure α) (f : α → EuclideanSpace ℝ ι) (hf : Measurable f) (Q : Matrix ι ι ℝ) :
    μ.bind (fun a ↦ multivariateGaussian (f a) Q) = (μ.map f) ∗ multivariateGaussian 0 Q := by
  have hshift : ∀ y : EuclideanSpace ℝ ι,
      multivariateGaussian y Q = (multivariateGaussian 0 Q).map (fun z ↦ y + z) := fun y ↦ by
    simp only [multivariateGaussian]; rw [Measure.map_map (by fun_prop) (by fun_prop)]
    exact congrArg (Measure.map · (stdGaussian (EuclideanSpace ℝ ι))) (funext fun z ↦ by simp)
  have hadd : Measurable (fun p : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦ p.1 + p.2) :=
    measurable_fst.add measurable_snd
  have hkern : Measurable (fun a : α ↦ multivariateGaussian (f a) Q) :=
    measurable_multivariateGaussian.comp (hf.prodMk measurable_const)
  ext s hs
  rw [Measure.bind_apply hs hkern.aemeasurable, Measure.conv, Measure.map_apply hadd hs,
    Measure.prod_apply (hadd hs), lintegral_map (measurable_measure_prodMk_left (hadd hs)) hf]
  refine lintegral_congr fun a ↦ ?_
  rw [hshift (f a), Measure.map_apply (by fun_prop) hs]; rfl

end InternalGaussianMixture

/-! ### Posterior reverse mixture, plug-in affine mean, and MMSE optimality -/

section PosteriorMixture

/-- The posterior reverse diffusion mean
$\tilde{\boldsymbol{\mu}}_t(\mathbf{x}_t, \hat{\mathbf{x}}_0^{\mathrm{post}}) =
a_t\,\hat{\mathbf{x}}_0^{\mathrm{post}} + b_t\,\mathbf{x}_t$ obtained by substituting a posterior
clean-signal estimate $\hat{\mathbf{x}}_0^{\mathrm{post}}$ into the DDPM affine reverse mean. -/
def posteriorReverseMean {ι : Type*} (a_t b_t : ℝ) (x_t x0Post : EuclideanSpace ℝ ι) :
    EuclideanSpace ℝ ι :=
  ddpmReverseMean a_t b_t x_t x0Post

theorem posteriorReverseMean_def {ι : Type*} (a_t b_t : ℝ) (x_t x0Post : EuclideanSpace ℝ ι) :
    posteriorReverseMean a_t b_t x_t x0Post = ddpmReverseMean a_t b_t x_t x0Post := by
  rfl

@[simp, grind =]
theorem posteriorReverseMean_eq_smul_add {ι : Type*} (a_t b_t : ℝ)
    (x_t x0Post : EuclideanSpace ℝ ι) :
    posteriorReverseMean a_t b_t x_t x0Post = a_t • x0Post + b_t • x_t := by
  rw [posteriorReverseMean_def, ddpmReverseMean_def]

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The fixed-variance plug-in DDPM reverse transition distribution
$\mathcal{N}(a_t\,\hat{\mathbf{x}}_0^{\mathrm{post}} + b_t\,\mathbf{x}_t,
\tilde{\sigma}_t^2 \mathbf{I})$ obtained by plugging a point estimate
$\hat{\mathbf{x}}_0^{\mathrm{post}}$ into `ddpmReverseMeasure`. -/
def posteriorPluginReverseMeasure (a_t b_t σTilde_t : ℝ) (x_t x0Post : EuclideanSpace ℝ ι) :
    Measure (EuclideanSpace ℝ ι) :=
  ddpmReverseMeasure a_t b_t σTilde_t x_t x0Post

theorem posteriorPluginReverseMeasure_def (a_t b_t σTilde_t : ℝ)
    (x_t x0Post : EuclideanSpace ℝ ι) :
    posteriorPluginReverseMeasure a_t b_t σTilde_t x_t x0Post =
      ddpmReverseMeasure a_t b_t σTilde_t x_t x0Post := by
  rfl

scoped instance isProbabilityMeasure_posteriorPluginReverseMeasure (a_t b_t σTilde_t : ℝ)
    (x_t x0Post : EuclideanSpace ℝ ι) :
    IsProbabilityMeasure (posteriorPluginReverseMeasure a_t b_t σTilde_t x_t x0Post) := by
  rw [posteriorPluginReverseMeasure_def]; infer_instance

@[simp, grind =]
theorem integral_id_posteriorPluginReverseMeasure (a_t b_t σTilde_t : ℝ)
    (x_t x0Post : EuclideanSpace ℝ ι) :
    ∫ x_prev, x_prev ∂(posteriorPluginReverseMeasure a_t b_t σTilde_t x_t x0Post) =
      posteriorReverseMean a_t b_t x_t x0Post := by
  rw [posteriorPluginReverseMeasure_def, integral_id_ddpmReverseMeasure, posteriorReverseMean_def]

/-- The exact latent-signal mixture reverse transition distribution
$\int q(\cdot \mid \mathbf{x}_t, \mathbf{x}_0)\,\mathrm{d}P_{0 \mid t, y}(\mathbf{x}_0)$
marginalizing `ddpmReverseMeasure` against a clean-signal posterior distribution
$P_{0 \mid t, y}$. -/
def posteriorExactReverseMeasure (a_t b_t σTilde_t : ℝ) (x_t : EuclideanSpace ℝ ι)
    (P_x0 : Measure (EuclideanSpace ℝ ι)) : Measure (EuclideanSpace ℝ ι) :=
  P_x0.bind (fun x0 ↦ ddpmReverseMeasure a_t b_t σTilde_t x_t x0)

theorem posteriorExactReverseMeasure_def (a_t b_t σTilde_t : ℝ) (x_t : EuclideanSpace ℝ ι)
    (P_x0 : Measure (EuclideanSpace ℝ ι)) :
    posteriorExactReverseMeasure a_t b_t σTilde_t x_t P_x0 =
      P_x0.bind (fun x0 ↦ ddpmReverseMeasure a_t b_t σTilde_t x_t x0) := by
  rfl

private lemma measurable_ddpmReverseMeasure_right (a_t b_t σTilde_t : ℝ)
    (x_t : EuclideanSpace ℝ ι) :
    Measurable (fun x0 : EuclideanSpace ℝ ι ↦ ddpmReverseMeasure a_t b_t σTilde_t x_t x0) := by
  have hfun : (fun x0 : EuclideanSpace ℝ ι ↦ ddpmReverseMeasure a_t b_t σTilde_t x_t x0) =
      (ddpmReverseKernel a_t b_t σTilde_t) ∘ (fun x0 ↦ (x_t, x0)) :=
    funext fun x0 ↦ (ddpmReverseKernel_apply a_t b_t σTilde_t (x_t, x0)).symm
  rw [hfun]
  exact (Kernel.measurable (ddpmReverseKernel a_t b_t σTilde_t)).comp
    (measurable_const.prodMk measurable_id)

scoped instance isProbabilityMeasure_posteriorExactReverseMeasure (a_t b_t σTilde_t : ℝ)
    (x_t : EuclideanSpace ℝ ι) (P_x0 : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure P_x0] :
    IsProbabilityMeasure (posteriorExactReverseMeasure a_t b_t σTilde_t x_t P_x0) := by
  rw [posteriorExactReverseMeasure_def]
  exact isProbabilityMeasure_bind
    (measurable_ddpmReverseMeasure_right a_t b_t σTilde_t x_t).aemeasurable
    (Filter.Eventually.of_forall fun x0 ↦ isProbabilityMeasure_ddpmReverseMeasure _ _ _ _ x0)

/-- Exact Bochner expectation of `posteriorExactReverseMeasure`: for any probability measure
$P_{0 \mid t, y}$ with finite first moment (`Integrable id P_x0`), the mean of the mixture reverse
transition equals $a_t (\int \mathbf{x}_0\,\mathrm{d}P_{0 \mid t, y}) + b_t \mathbf{x}_t$, matching
the mean of `posteriorPluginReverseMeasure`. -/
theorem integral_id_posteriorExactReverseMeasure (a_t b_t σTilde_t : ℝ) (x_t : EuclideanSpace ℝ ι)
    {P_x0 : Measure (EuclideanSpace ℝ ι)} [IsProbabilityMeasure P_x0]
    (hInt : Integrable (id : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) P_x0) :
    ∫ x_prev, x_prev ∂(posteriorExactReverseMeasure a_t b_t σTilde_t x_t P_x0) =
      posteriorReverseMean a_t b_t x_t (∫ x0, x0 ∂P_x0) := by
  have hK := measurable_ddpmReverseMeasure_right a_t b_t σTilde_t x_t
  have hstd_int : Integrable (fun z : EuclideanSpace ℝ ι ↦ ‖σTilde_t • z‖)
      (stdGaussian (EuclideanSpace ℝ ι)) :=
    ((IsGaussian.integrable_id (μ := stdGaussian (EuclideanSpace ℝ ι))).smul σTilde_t).norm
  have h_id_int : Integrable (id : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
      (posteriorExactReverseMeasure a_t b_t σTilde_t x_t P_x0) := by
    rw [posteriorExactReverseMeasure_def,
      Measure.integrable_bind_iff hK measurable_id.aestronglyMeasurable]
    refine ⟨Filter.Eventually.of_forall fun x0 ↦ ?_, ?_⟩
    · rw [ddpmReverseMeasure_def]; exact IsGaussian.integrable_id
    · have hstep_meas : ∀ x0 : EuclideanSpace ℝ ι,
          Measurable (ddpmSamplingStep a_t b_t σTilde_t x_t x0) := fun x0 ↦ by
        have hfun : ddpmSamplingStep a_t b_t σTilde_t x_t x0 =
            fun z : EuclideanSpace ℝ ι ↦ ddpmReverseMean a_t b_t x_t x0 + σTilde_t • z :=
          funext fun z ↦ ddpmSamplingStep_def a_t b_t σTilde_t x_t x0 z
        rw [hfun]
        exact (continuous_const.add (Continuous.const_smul continuous_id σTilde_t)).measurable
      have hbound : ∀ x0 : EuclideanSpace ℝ ι,
          ∫ x_prev, ‖x_prev‖ ∂(ddpmReverseMeasure a_t b_t σTilde_t x_t x0) ≤
            |a_t| * ‖x0‖ + ‖b_t • x_t‖ +
              ∫ z : EuclideanSpace ℝ ι, ‖σTilde_t • z‖ ∂(stdGaussian (EuclideanSpace ℝ ι)) := by
        intro x0
        rw [← map_ddpmSamplingStep_stdGaussian a_t b_t σTilde_t x_t x0,
          integral_map (hstep_meas x0).aemeasurable (by fun_prop)]
        have hint1 : Integrable (fun z : EuclideanSpace ℝ ι ↦
            ‖ddpmSamplingStep a_t b_t σTilde_t x_t x0 z‖) (stdGaussian (EuclideanSpace ℝ ι)) := by
          have hg : Integrable (fun y : EuclideanSpace ℝ ι ↦ ‖y‖)
              (ddpmReverseMeasure a_t b_t σTilde_t x_t x0) := by
            rw [ddpmReverseMeasure_def]; exact IsGaussian.integrable_id.norm
          rw [← map_ddpmSamplingStep_stdGaussian a_t b_t σTilde_t x_t x0,
            integrable_map_measure (by fun_prop) (hstep_meas x0).aemeasurable] at hg
          exact hg
        calc
          ∫ z, ‖ddpmSamplingStep a_t b_t σTilde_t x_t x0 z‖ ∂(stdGaussian (EuclideanSpace ℝ ι))
            ≤ ∫ z, (|a_t| * ‖x0‖ + ‖b_t • x_t‖ + ‖σTilde_t • z‖)
                ∂(stdGaussian (EuclideanSpace ℝ ι)) := by
              refine integral_mono hint1 ((integrable_const _).add hstd_int) fun z ↦ ?_
              rw [ddpmSamplingStep_def, ddpmReverseMean_def]
              calc
                ‖a_t • x0 + b_t • x_t + σTilde_t • z‖
                  ≤ ‖a_t • x0 + b_t • x_t‖ + ‖σTilde_t • z‖ := norm_add_le _ _
                _ ≤ ‖a_t • x0‖ + ‖b_t • x_t‖ + ‖σTilde_t • z‖ := by gcongr; exact norm_add_le _ _
                _ = |a_t| * ‖x0‖ + ‖b_t • x_t‖ + ‖σTilde_t • z‖ := by
                  rw [norm_smul, Real.norm_eq_abs]
          _ = |a_t| * ‖x0‖ + ‖b_t • x_t‖ +
                ∫ z, ‖σTilde_t • z‖ ∂(stdGaussian (EuclideanSpace ℝ ι)) := by
              rw [integral_add (integrable_const _) hstd_int, integral_const, probReal_univ,
                one_smul]
      set C := ‖b_t • x_t‖ +
        ∫ z : EuclideanSpace ℝ ι, ‖σTilde_t • z‖ ∂(stdGaussian (EuclideanSpace ℝ ι))
      have hdom : Integrable (fun x0 : EuclideanSpace ℝ ι ↦ |a_t| * ‖x0‖ + C) P_x0 :=
        (hInt.norm.const_mul |a_t|).add (integrable_const C)
      let κ_x : Kernel (EuclideanSpace ℝ ι) (EuclideanSpace ℝ ι) :=
        ⟨fun x0 ↦ ddpmReverseMeasure a_t b_t σTilde_t x_t x0, hK⟩
      have : IsMarkovKernel κ_x := ⟨fun x0 ↦ isProbabilityMeasure_ddpmReverseMeasure _ _ _ _ x0⟩
      have hmeas_int : AEStronglyMeasurable
          (fun x0 : EuclideanSpace ℝ ι ↦
            ∫ x_prev, ‖x_prev‖ ∂(ddpmReverseMeasure a_t b_t σTilde_t x_t x0)) P_x0 :=
        (StronglyMeasurable.integral_kernel_prod_right' (κ := κ_x)
          (f := fun p : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦ ‖p.2‖)
          (by fun_prop)).aestronglyMeasurable
      refine hdom.mono' hmeas_int (Filter.Eventually.of_forall fun x0 ↦ ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
      simpa only [id_eq, C, add_assoc] using hbound x0
  change ∫ x_prev, id x_prev ∂(posteriorExactReverseMeasure a_t b_t σTilde_t x_t P_x0) = _
  rw [posteriorExactReverseMeasure_def, Measure.integral_bind hK.aemeasurable h_id_int]
  simp only [id_eq, integral_id_ddpmReverseMeasure, ddpmReverseMean_def]
  have hInt_smul : Integrable (fun a : EuclideanSpace ℝ ι ↦ a_t • a) P_x0 := hInt.smul a_t
  rw [integral_add hInt_smul (integrable_const (b_t • x_t)),
    integral_smul, integral_const, probReal_univ, one_smul, posteriorReverseMean_eq_smul_add]

/-- Orthogonal bias-variance decomposition and unique MMSE optimality of the Bochner expectation on
`EuclideanSpace ℝ ι`: for any probability measure $P$ with finite second moment (`MemLp id 2 P`),
$\int \|\mathbf{x}_0 - \hat{\mathbf{x}}\|^2\,\mathrm{d}P =
\int \|\mathbf{x}_0 - \mathbb{E}[\mathbf{x}_0]\|^2\,\mathrm{d}P +
\|\mathbb{E}[\mathbf{x}_0] - \hat{\mathbf{x}}\|^2$, so $\mathbb{E}[\mathbf{x}_0] = \int
\mathbf{x}_0\,\mathrm{d}P$ uniquely minimizes the mean-squared error over all point estimates. -/
theorem posteriorMean_unique_mmse {ι' : Type*} [Fintype ι']
    {P_x0 : Measure (EuclideanSpace ℝ ι')} [IsProbabilityMeasure P_x0]
    (hL2 : MemLp (id : EuclideanSpace ℝ ι' → EuclideanSpace ℝ ι') 2 P_x0) :
    let m := ∫ x0, x0 ∂P_x0
    (∀ xHat : EuclideanSpace ℝ ι',
      ∫ x0, ‖x0 - xHat‖ ^ 2 ∂P_x0 = (∫ x0, ‖x0 - m‖ ^ 2 ∂P_x0) + ‖m - xHat‖ ^ 2) ∧
    (∀ xHat : EuclideanSpace ℝ ι',
      ∫ x0, ‖x0 - m‖ ^ 2 ∂P_x0 ≤ ∫ x0, ‖x0 - xHat‖ ^ 2 ∂P_x0) ∧
    (∀ xHat : EuclideanSpace ℝ ι',
      ∫ x0, ‖x0 - xHat‖ ^ 2 ∂P_x0 = ∫ x0, ‖x0 - m‖ ^ 2 ∂P_x0 ↔ xHat = m) := by
  set m := ∫ x0, x0 ∂P_x0
  have hInt : Integrable (fun x0 : EuclideanSpace ℝ ι' ↦ x0) P_x0 :=
    hL2.integrable one_le_two
  have hdecomp : ∀ xHat : EuclideanSpace ℝ ι',
      ∫ x0, ‖x0 - xHat‖ ^ 2 ∂P_x0 = (∫ x0, ‖x0 - m‖ ^ 2 ∂P_x0) + ‖m - xHat‖ ^ 2 := by
    intro xHat
    have hpt : (fun x0 : EuclideanSpace ℝ ι' ↦ ‖x0 - xHat‖ ^ 2) =
        fun x0 ↦ ‖x0 - m‖ ^ 2 + (2 * ⟪x0 - m, m - xHat⟫ + ‖m - xHat‖ ^ 2) := by
      funext x0
      rw [show x0 - xHat = (x0 - m) + (m - xHat) by abel, norm_add_sq_real]; ring
    have hint_sq : Integrable (fun x0 ↦ ‖x0 - m‖ ^ 2) P_x0 :=
      (hL2.sub (memLp_const m)).integrable_norm_pow two_ne_zero
    let L_inner : EuclideanSpace ℝ ι' →L[ℝ] ℝ := innerSL ℝ (m - xHat)
    have h_inner_eq : ∀ x0 : EuclideanSpace ℝ ι', ⟪x0 - m, m - xHat⟫ = L_inner (x0 - m) := by
      intro x0
      rw [real_inner_comm]
      rfl
    have hint_sub : Integrable (fun x0 ↦ x0 - m) P_x0 := hInt.sub (integrable_const m)
    have hint_inner : Integrable (fun x0 ↦ 2 * ⟪x0 - m, m - xHat⟫) P_x0 := by
      simp_rw [h_inner_eq]; exact (L_inner.integrable_comp hint_sub).const_mul 2
    have hint_rhs : Integrable (fun x0 ↦ 2 * ⟪x0 - m, m - xHat⟫ + ‖m - xHat‖ ^ 2) P_x0 :=
      hint_inner.add (integrable_const _)
    rw [hpt, integral_add hint_sq hint_rhs, integral_add hint_inner (integrable_const _),
      integral_const_mul, integral_const, probReal_univ, one_smul]
    have hint_zero : ∫ x0, ⟪x0 - m, m - xHat⟫ ∂P_x0 = 0 := by
      simp_rw [h_inner_eq]
      rw [L_inner.integral_comp_comm hint_sub, integral_sub hInt (integrable_const m),
        integral_const, probReal_univ, one_smul]
      change L_inner (m - m) = 0
      rw [sub_self, map_zero]
    rw [hint_zero, mul_zero, zero_add]
  refine ⟨hdecomp, fun xHat ↦ by rw [hdecomp xHat]; linarith [sq_nonneg ‖m - xHat‖], fun xHat ↦ ?_⟩
  rw [hdecomp xHat]
  refine ⟨fun heq ↦ ?_, by rintro rfl; simp⟩
  have hsq0 : ‖m - xHat‖ ^ 2 = 0 := by linarith
  exact (sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hsq0))).symm

/-- Exact Gaussian mixture identity for the posterior reverse transition: when the clean-signal
posterior is Gaussian $P_{0 \mid t, y} = \mathcal{N}(\hat{\mathbf{x}}_0^{\mathrm{post}},
\boldsymbol{\Sigma}_{0 \mid t, y})$ with $\boldsymbol{\Sigma}_{0 \mid t, y} \succeq 0$, the exact
one-step transition `posteriorExactReverseMeasure` is Gaussian with mean
`posteriorReverseMean a_t b_t x_t x0Post` and covariance
$\tilde{\sigma}_t^2 \mathbf{I} + a_t^2 \boldsymbol{\Sigma}_{0 \mid t, y}$. -/
theorem posteriorExactReverseMeasure_multivariateGaussian (a_t b_t σTilde_t : ℝ)
    (x_t x0Post : EuclideanSpace ℝ ι) {covPost : Matrix ι ι ℝ} (hCov : covPost.PosSemidef) :
    posteriorExactReverseMeasure a_t b_t σTilde_t x_t (multivariateGaussian x0Post covPost) =
      multivariateGaussian (posteriorReverseMean a_t b_t x_t x0Post)
        ((σTilde_t ^ 2) • (1 : Matrix ι ι ℝ) + (a_t ^ 2) • covPost) := by
  have hf_meas : Measurable (fun x0 : EuclideanSpace ℝ ι ↦ ddpmReverseMean a_t b_t x_t x0) := by
    have hfun : (fun x0 : EuclideanSpace ℝ ι ↦ ddpmReverseMean a_t b_t x_t x0) =
        fun x0 ↦ a_t • x0 + b_t • x_t :=
      funext fun x0 ↦ ddpmReverseMean_def a_t b_t x_t x0
    rw [hfun]
    exact ((Continuous.const_smul continuous_id a_t).add continuous_const).measurable
  rw [posteriorExactReverseMeasure_def]
  have hfun_eq : (fun a : EuclideanSpace ℝ ι ↦
      multivariateGaussian (ddpmReverseMean a_t b_t x_t a) ((σTilde_t ^ 2) • (1 : Matrix ι ι ℝ))) =
      fun x0 ↦ ddpmReverseMeasure a_t b_t σTilde_t x_t x0 :=
    funext fun x0 ↦ (ddpmReverseMeasure_def a_t b_t σTilde_t x_t x0).symm
  rw [← hfun_eq, bind_multivariateGaussian_eq_map_conv (multivariateGaussian x0Post covPost) _
    hf_meas _]
  have hfun_aff : (fun x0 : EuclideanSpace ℝ ι ↦ ddpmReverseMean a_t b_t x_t x0) =
      fun z ↦ b_t • x_t + a_t • z := funext fun z ↦ by rw [ddpmReverseMean_def, add_comm]
  rw [hfun_aff, TauCeti.Probability.map_add_smul_multivariateGaussian x0Post hCov (b_t • x_t) a_t,
    TauCeti.Probability.multivariateGaussian_conv_multivariateGaussian _ _
      (hCov.smul (sq_nonneg a_t)) (posSemidef_smul_one (sq_nonneg σTilde_t))]
  congr 1
  · rw [add_zero, add_comm, posteriorReverseMean_eq_smul_add]
  · rw [add_comm]

end PosteriorMixture

end Papers.arxiv_2512_20108
