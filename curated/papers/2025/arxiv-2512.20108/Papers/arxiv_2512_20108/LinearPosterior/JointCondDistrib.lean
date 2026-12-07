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

public import Mathlib.Probability.Kernel.CondDistrib
public import Papers.arxiv_2512_20108.LinearPosterior.Disintegration

/-!
# Linear-Gaussian 3-Variable Conditional-Independence Disintegration

This module formalizes the 3-variable joint distribution over
$((\mathbf{x}_t, \mathbf{x}_0), \mathbf{y})$ and the regular conditional distribution of
$\mathbf{x}_0$ given $(\mathbf{x}_t, \mathbf{y})$ from Appendix A of *Generative Spectrum
Cartography: Unified Reconstruction
and Active Sensing via Diffusion Models* (`arXiv:2512.20108v2`,
`IEEE_TAES_regular_template_latex.tex`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2512_20108.linearPriorGivenStateKernel`,
  `Papers.arxiv_2512_20108.linearJointStateObsMeasure`,
  `Papers.arxiv_2512_20108.linearPosteriorGivenStateKernel`,
  `Papers.arxiv_2512_20108.condDistrib_linearJointStateObsMeasure_eq`: exact 3-variable
  conditional-independence regular conditional distribution over $(\mathbf{x}_t, \mathbf{x}_0,
  \mathbf{y})$.

## Source correspondence

* `IEEE_TAES_regular_template_latex.tex`, Appendix A (`\label{app:linear_posterior_mean}`,
  `lines 1433–1514`).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Matrix
open scoped RealInnerProductSpace MatrixOrder NNReal ENNReal ProbabilityTheory

namespace Papers.arxiv_2512_20108

open scoped Papers.arxiv_2512_20108

/-! ### 3-variable Linear-Gaussian conditional-independence disintegration -/

section LinearJointStateObs

variable {κ ι : Type*} [Fintype κ] [DecidableEq κ] [Fintype ι] [DecidableEq ι]

/-- Markov transition kernel $\mathbf{x}_t \mapsto \mathcal{N}(\hat{\mathbf{x}}_{0|t}(\mathbf{x}_t),
\gamma_t^2 \mathbf{I})$ representing the isotropic Gaussian diffusion conditional prior
$p(\mathbf{x}_0 \mid \mathbf{x}_t)$ driven by a measurable denoiser `x0Hat`. -/
def linearPriorGivenStateKernel (γ_t : ℝ)
    (x0Hat : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (hx0 : Measurable x0Hat) :
    ProbabilityTheory.Kernel (EuclideanSpace ℝ ι) (EuclideanSpace ℝ ι) where
  toFun x_t := ProbabilityTheory.multivariateGaussian (x0Hat x_t) ((γ_t ^ 2) • (1 : Matrix ι ι ℝ))
  measurable' := measurable_multivariateGaussian.comp (hx0.prodMk measurable_const)

@[simp, grind =]
theorem linearPriorGivenStateKernel_apply (γ_t : ℝ)
    (x0Hat : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (hx0 : Measurable x0Hat)
    (x_t : EuclideanSpace ℝ ι) :
    linearPriorGivenStateKernel γ_t x0Hat hx0 x_t =
      ProbabilityTheory.multivariateGaussian (x0Hat x_t) ((γ_t ^ 2) • (1 : Matrix ι ι ℝ)) := by
  rfl

scoped instance isMarkovKernel_linearPriorGivenStateKernel (γ_t : ℝ)
    (x0Hat : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (hx0 : Measurable x0Hat) :
    ProbabilityTheory.IsMarkovKernel (linearPriorGivenStateKernel γ_t x0Hat hx0) :=
  ⟨fun x_t ↦ by rw [linearPriorGivenStateKernel_apply]; infer_instance⟩

/-- Joint distribution over $((\mathbf{x}_t, \mathbf{x}_0), \mathbf{y})$ where
$\mathbf{x}_t \sim \nu_t$, $\mathbf{x}_0 \mid \mathbf{x}_t \sim
\mathcal{N}(\hat{\mathbf{x}}_{0|t}(\mathbf{x}_t), \gamma_t^2 \mathbf{I})$, and
$\mathbf{y} \mid (\mathbf{x}_t, \mathbf{x}_0) \sim \mathcal{N}(\mathbf{H}\mathbf{x}_0,
\sigma_y^2 \mathbf{I})$ is conditionally independent of $\mathbf{x}_t$ given $\mathbf{x}_0$. -/
def linearJointStateObsMeasure (ν_t : Measure (EuclideanSpace ℝ ι)) (H : Matrix κ ι ℝ)
    (γ_t σ_y : ℝ) (x0Hat : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (hx0 : Measurable x0Hat) :
    Measure ((EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) × EuclideanSpace ℝ κ) :=
  (ν_t ⊗ₘ linearPriorGivenStateKernel γ_t x0Hat hx0) ⊗ₘ
    (linearObsKernel H σ_y).comap Prod.snd measurable_snd

theorem linearJointStateObsMeasure_def (ν_t : Measure (EuclideanSpace ℝ ι)) (H : Matrix κ ι ℝ)
    (γ_t σ_y : ℝ) (x0Hat : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (hx0 : Measurable x0Hat) :
    linearJointStateObsMeasure ν_t H γ_t σ_y x0Hat hx0 =
      (ν_t ⊗ₘ linearPriorGivenStateKernel γ_t x0Hat hx0) ⊗ₘ
        (linearObsKernel H σ_y).comap Prod.snd measurable_snd := by
  rfl

scoped instance isProbabilityMeasure_linearJointStateObsMeasure (ν_t : Measure (EuclideanSpace ℝ ι))
    [IsProbabilityMeasure ν_t] (H : Matrix κ ι ℝ) (γ_t σ_y : ℝ)
    (x0Hat : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (hx0 : Measurable x0Hat) :
    IsProbabilityMeasure (linearJointStateObsMeasure ν_t H γ_t σ_y x0Hat hx0) := by
  rw [linearJointStateObsMeasure_def]; infer_instance

scoped instance isFiniteMeasure_linearJointStateObsMeasure (ν_t : Measure (EuclideanSpace ℝ ι))
    [IsFiniteMeasure ν_t] (H : Matrix κ ι ℝ) (γ_t σ_y : ℝ)
    (x0Hat : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (hx0 : Measurable x0Hat) :
    IsFiniteMeasure (linearJointStateObsMeasure ν_t H γ_t σ_y x0Hat hx0) := by
  rw [linearJointStateObsMeasure_def]; infer_instance

/-- Markov transition kernel $(\mathbf{x}_t, \mathbf{y}) \mapsto
\mathrm{linearPosteriorMeasure}\,\mathbf{H}\,\gamma_t\,\sigma_y\,
(\hat{\mathbf{x}}_{0|t}(\mathbf{x}_t))\,\mathbf{y}$ giving the closed-form LMMSE Gaussian
posterior $p(\mathbf{x}_0 \mid \mathbf{x}_t, \mathbf{y})$. -/
def linearPosteriorGivenStateKernel (H : Matrix κ ι ℝ) (γ_t σ_y : ℝ)
    (x0Hat : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (hx0 : Measurable x0Hat) :
    ProbabilityTheory.Kernel (EuclideanSpace ℝ ι × EuclideanSpace ℝ κ) (EuclideanSpace ℝ ι) where
  toFun p := linearPosteriorMeasure H γ_t σ_y (x0Hat p.1) p.2
  measurable' := by
    have hmean : Measurable (fun p : EuclideanSpace ℝ ι × EuclideanSpace ℝ κ ↦
        lmmsePosteriorMean H γ_t σ_y (x0Hat p.1) p.2) := by
      have hfun : (fun p : EuclideanSpace ℝ ι × EuclideanSpace ℝ κ ↦
          lmmsePosteriorMean H γ_t σ_y (x0Hat p.1) p.2) =
          fun p ↦ x0Hat p.1 +
            (lmmseGainMatrix H γ_t σ_y).toEuclideanLin.toContinuousLinearMap
              (p.2 - H.toEuclideanLin.toContinuousLinearMap (x0Hat p.1)) :=
        funext fun p ↦ lmmsePosteriorMean_def H γ_t σ_y (x0Hat p.1) p.2
      rw [hfun]; fun_prop
    have hfun : (fun p : EuclideanSpace ℝ ι × EuclideanSpace ℝ κ ↦
        linearPosteriorMeasure H γ_t σ_y (x0Hat p.1) p.2) =
        fun p ↦ multivariateGaussian (lmmsePosteriorMean H γ_t σ_y (x0Hat p.1) p.2)
          (lmmsePosteriorCov H γ_t σ_y) :=
      funext fun p ↦ linearPosteriorMeasure_def H γ_t σ_y (x0Hat p.1) p.2
    rw [hfun]
    exact measurable_multivariateGaussian.comp (hmean.prodMk measurable_const)

@[simp, grind =]
theorem linearPosteriorGivenStateKernel_apply (H : Matrix κ ι ℝ) (γ_t σ_y : ℝ)
    (x0Hat : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (hx0 : Measurable x0Hat)
    (p : EuclideanSpace ℝ ι × EuclideanSpace ℝ κ) :
    linearPosteriorGivenStateKernel H γ_t σ_y x0Hat hx0 p =
      linearPosteriorMeasure H γ_t σ_y (x0Hat p.1) p.2 := by
  rfl

scoped instance isMarkovKernel_linearPosteriorGivenStateKernel (H : Matrix κ ι ℝ) (γ_t σ_y : ℝ)
    (x0Hat : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (hx0 : Measurable x0Hat) :
    ProbabilityTheory.IsMarkovKernel (linearPosteriorGivenStateKernel H γ_t σ_y x0Hat hx0) :=
  ⟨fun p ↦ by rw [linearPosteriorGivenStateKernel_apply]; infer_instance⟩

/-- Exact 3-variable Bayesian conditional-independence disintegration for the Linear-Gaussian
diffusion posterior model: for any finite noisy-state distribution $\nu_t$, sampling matrix
$\mathbf{H} \in \mathbb{R}^{\kappa \times \iota}$, $\gamma_t \in \mathbb{R}$, $\sigma_y \neq 0$,
and measurable denoiser $\hat{\mathbf{x}}_{0|t}$, under `P := linearJointStateObsMeasure ν_t H
γ_t σ_y x0Hat hx0` (where $\mathbf{y} \perp \mathbf{x}_t \mid \mathbf{x}_0$), the regular
conditional distribution of $\mathbf{x}_0$ given $(\mathbf{x}_t, \mathbf{y})$ agrees almost
everywhere with `linearPosteriorGivenStateKernel H γ_t σ_y x0Hat hx0`. -/
theorem condDistrib_linearJointStateObsMeasure_eq
    (ν_t : Measure (EuclideanSpace ℝ ι)) [IsFiniteMeasure ν_t]
    (H : Matrix κ ι ℝ) (γ_t : ℝ) {σ_y : ℝ} (hσ : σ_y ≠ 0)
    (x0Hat : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (hx0 : Measurable x0Hat) :
    let P := linearJointStateObsMeasure ν_t H γ_t σ_y x0Hat hx0
    condDistrib (fun ω ↦ ω.1.2) (fun ω ↦ (ω.1.1, ω.2)) P =ᵐ[
      P.map (fun ω ↦ (ω.1.1, ω.2))]
      linearPosteriorGivenStateKernel H γ_t σ_y x0Hat hx0 := by
  intro P
  refine condDistrib_ae_eq_of_measure_eq_compProd_of_measurable (by fun_prop) (by fun_prop) ?_
  ext s hs
  let κ_post := linearPosteriorGivenStateKernel H γ_t σ_y x0Hat hx0
  have hg_meas : Measurable (fun q : EuclideanSpace ℝ ι × EuclideanSpace ℝ κ ↦
      κ_post q (Prod.mk q ⁻¹' s)) := Kernel.measurable_kernel_prodMk_left hs
  have hf_meas : Measurable (fun ω : (EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) ×
      EuclideanSpace ℝ κ ↦ κ_post (ω.1.1, ω.2) (Prod.mk (ω.1.1, ω.2) ⁻¹' s)) :=
    hg_meas.comp (by fun_prop)
  have hinner_meas : Measurable (fun p : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦
      ∫⁻ y, κ_post (p.1, y) (Prod.mk (p.1, y) ⁻¹' s)
        ∂((linearObsKernel H σ_y).comap Prod.snd measurable_snd) p) :=
    hf_meas.lintegral_kernel_prod_right'
  rw [Measure.map_apply (by fun_prop) hs, Measure.compProd_apply hs,
    lintegral_map hg_meas (by fun_prop),
    show P = (ν_t ⊗ₘ linearPriorGivenStateKernel γ_t x0Hat hx0) ⊗ₘ
      (linearObsKernel H σ_y).comap Prod.snd measurable_snd from
      linearJointStateObsMeasure_def ν_t H γ_t σ_y x0Hat hx0,
    Measure.compProd_apply (hs.preimage (by fun_prop)),
    Measure.lintegral_compProd (Kernel.measurable_kernel_prodMk_left (hs.preimage (by fun_prop))),
    Measure.lintegral_compProd hf_meas, Measure.lintegral_compProd hinner_meas]
  refine lintegral_congr fun x_t ↦ ?_
  let s_x : Set (EuclideanSpace ℝ κ × EuclideanSpace ℝ ι) := {q | ((x_t, q.1), q.2) ∈ s}
  have hs_x : MeasurableSet s_x := hs.preimage (by fun_prop)
  have hswap := congrArg (fun μ ↦ μ s_x)
    (compProd_linearPosteriorKernel_eq_map_swap H γ_t hσ (x0Hat x_t))
  rw [Measure.compProd_apply hs_x, Measure.map_apply measurable_swap hs_x,
    Measure.compProd_apply (hs_x.preimage measurable_swap),
    ← linearObsKernel_comp_multivariateGaussian H γ_t σ_y (x0Hat x_t),
    Measure.lintegral_bind (Kernel.aemeasurable _)
      (Kernel.measurable_kernel_prodMk_left hs_x).aemeasurable] at hswap
  rw [linearPriorGivenStateKernel_apply]
  refine (lintegral_congr fun x0 ↦ ?_).trans (hswap.symm.trans (lintegral_congr fun x0 ↦ ?_))
  · rw [Kernel.comap_apply]; rfl
  · rw [Kernel.comap_apply]
    exact lintegral_congr fun y ↦ by rw [linearPosteriorKernel_apply]; rfl

end LinearJointStateObs

end Papers.arxiv_2512_20108
