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

public import Papers.arxiv_2512_20108.ObservationModels.SpatialLinear

import TauCeti.Probability.Distributions.Gaussian.Multivariate

/-!
# Linear-Gaussian Posterior Measure and Markov Kernel

This module defines the conditional-prior standard deviation $\gamma_t$, the closed-form
Linear-Gaussian posterior measure `linearPosteriorMeasure`, and the corresponding Markov kernel
`linearPosteriorKernel` from Section III and Appendix A
of *Generative Spectrum Cartography: Unified Reconstruction and Active Sensing via Diffusion Models*
(`arXiv:2512.20108v2`, `IEEE_TAES_regular_template_latex.tex`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2512_20108.ddpmCondPriorStd`,
  `Papers.arxiv_2512_20108.ddpmCondPriorStd_sq`,
  `Papers.arxiv_2512_20108.ddpmCondPriorStd_pos`: conditional-prior standard deviation
  $\gamma_t = \sqrt{(1 - \bar{\alpha}_t) / \bar{\alpha}_t}$ from Appendix A.
* `Papers.arxiv_2512_20108.linearPosteriorMeasure`,
  `Papers.arxiv_2512_20108.linearPosteriorKernel`,
  `Papers.arxiv_2512_20108.integral_id_linearPosteriorMeasure`: the closed-form Linear-Gaussian
  posterior measure, Markov kernel, and Bochner expectation identity.

## Source correspondence

* `IEEE_TAES_regular_template_latex.tex`, Section III (`lines 643–653`, Eq.
  `\eqref{eq:linear_posterior_mean}`) and Appendix A (`\label{app:linear_posterior_mean}`,
  `lines 1433–1514`).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Matrix
open scoped RealInnerProductSpace MatrixOrder NNReal ENNReal ProbabilityTheory

namespace Papers.arxiv_2512_20108

open scoped Papers.arxiv_2512_20108

section LinearPosteriorMeasureDefs

/-- The conditional-prior standard deviation parameter
$\gamma_t = \sqrt{(1 - \bar{\alpha}_t) / \bar{\alpha}_t}$ from Appendix A used in the local
Gaussian diffusion prior
$\mathcal{N}(\hat{\mathbf{x}}_{0|t}, \gamma_t^2 \mathbf{I})$. -/
def ddpmCondPriorStd (αBar_t : ℝ) : ℝ :=
  Real.sqrt ((1 - αBar_t) / αBar_t)

theorem ddpmCondPriorStd_def (αBar_t : ℝ) :
    ddpmCondPriorStd αBar_t = Real.sqrt ((1 - αBar_t) / αBar_t) := by
  rfl

/-- For $0 < \bar{\alpha}_t \le 1$, the squared conditional-prior standard deviation satisfies
$\gamma_t^2 = (1 - \bar{\alpha}_t) / \bar{\alpha}_t$. -/
theorem ddpmCondPriorStd_sq {αBar_t : ℝ} (hα₀ : 0 < αBar_t) (hα₁ : αBar_t ≤ 1) :
    ddpmCondPriorStd αBar_t ^ 2 = (1 - αBar_t) / αBar_t := by
  rw [ddpmCondPriorStd_def]
  exact Real.sq_sqrt (div_nonneg (sub_nonneg.mpr hα₁) hα₀.le)

/-- For $0 < \bar{\alpha}_t < 1$, the conditional-prior standard deviation $\gamma_t$ is strictly
positive. -/
theorem ddpmCondPriorStd_pos {αBar_t : ℝ} (hα₀ : 0 < αBar_t) (hα₁ : αBar_t < 1) :
    0 < ddpmCondPriorStd αBar_t := by
  rw [ddpmCondPriorStd_def]
  exact Real.sqrt_pos.mpr (div_pos (sub_pos.mpr hα₁) hα₀)

variable {κ ι : Type*} [Fintype κ] [DecidableEq κ] [Fintype ι] [DecidableEq ι]

/-- The Gaussian posterior distribution
$\mathcal{N}(\hat{\mathbf{x}}_0^{\mathrm{post}}, \boldsymbol{\Sigma}_{0 \mid t, y})$ for clean
signal $\mathbf{x}_0$ under isotropic Gaussian diffusion prior
$\mathcal{N}(\hat{\mathbf{x}}_{0|t}, \gamma_t^2 \mathbf{I})$ and linear Gaussian measurement
$\mathbf{y} = \mathbf{H}\mathbf{x}_0 + \mathbf{n}$, $\mathbf{n} \sim \mathcal{N}(\mathbf{0},
\sigma_y^2 \mathbf{I})$. -/
def linearPosteriorMeasure (H : Matrix κ ι ℝ) (γ_t σ_y : ℝ) (x0Hat : EuclideanSpace ℝ ι)
    (y : EuclideanSpace ℝ κ) : Measure (EuclideanSpace ℝ ι) :=
  ProbabilityTheory.multivariateGaussian (lmmsePosteriorMean H γ_t σ_y x0Hat y)
    (lmmsePosteriorCov H γ_t σ_y)

theorem linearPosteriorMeasure_def (H : Matrix κ ι ℝ) (γ_t σ_y : ℝ)
    (x0Hat : EuclideanSpace ℝ ι) (y : EuclideanSpace ℝ κ) :
    linearPosteriorMeasure H γ_t σ_y x0Hat y =
      ProbabilityTheory.multivariateGaussian (lmmsePosteriorMean H γ_t σ_y x0Hat y)
        (lmmsePosteriorCov H γ_t σ_y) := by
  rfl

scoped instance isProbabilityMeasure_linearPosteriorMeasure (H : Matrix κ ι ℝ) (γ_t σ_y : ℝ)
    (x0Hat : EuclideanSpace ℝ ι) (y : EuclideanSpace ℝ κ) :
    IsProbabilityMeasure (linearPosteriorMeasure H γ_t σ_y x0Hat y) := by
  rw [linearPosteriorMeasure_def]; infer_instance

/-- Markov transition kernel $\mathbf{y} \mapsto \mathrm{linearPosteriorMeasure}(\mathbf{y})$
mapping a linear measurement $\mathbf{y}$ to the closed-form LMMSE Gaussian posterior law over
$\mathbf{x}_0$. -/
def linearPosteriorKernel (H : Matrix κ ι ℝ) (γ_t σ_y : ℝ) (x0Hat : EuclideanSpace ℝ ι) :
    ProbabilityTheory.Kernel (EuclideanSpace ℝ κ) (EuclideanSpace ℝ ι) where
  toFun := linearPosteriorMeasure H γ_t σ_y x0Hat
  measurable' := by
    have hmean : Measurable (fun y : EuclideanSpace ℝ κ ↦
        lmmsePosteriorMean H γ_t σ_y x0Hat y) := by
      have hfun : (fun y : EuclideanSpace ℝ κ ↦ lmmsePosteriorMean H γ_t σ_y x0Hat y) =
          fun y ↦ x0Hat +
            (lmmseGainMatrix H γ_t σ_y).toEuclideanLin.toContinuousLinearMap
              (y - H.toEuclideanLin x0Hat) :=
        funext fun y ↦ lmmsePosteriorMean_def H γ_t σ_y x0Hat y
      rw [hfun]; fun_prop
    have hfun : linearPosteriorMeasure H γ_t σ_y x0Hat = fun y ↦
        multivariateGaussian (lmmsePosteriorMean H γ_t σ_y x0Hat y) (lmmsePosteriorCov H γ_t σ_y) :=
      funext fun y ↦ linearPosteriorMeasure_def H γ_t σ_y x0Hat y
    rw [hfun]
    exact measurable_multivariateGaussian.comp (hmean.prodMk measurable_const)

@[simp, grind =]
theorem linearPosteriorKernel_apply (H : Matrix κ ι ℝ) (γ_t σ_y : ℝ)
    (x0Hat : EuclideanSpace ℝ ι) (y : EuclideanSpace ℝ κ) :
    linearPosteriorKernel H γ_t σ_y x0Hat y = linearPosteriorMeasure H γ_t σ_y x0Hat y := by
  rfl

scoped instance isMarkovKernel_linearPosteriorKernel (H : Matrix κ ι ℝ) (γ_t σ_y : ℝ)
    (x0Hat : EuclideanSpace ℝ ι) :
    ProbabilityTheory.IsMarkovKernel (linearPosteriorKernel H γ_t σ_y x0Hat) :=
  ⟨fun y ↦ isProbabilityMeasure_linearPosteriorMeasure H γ_t σ_y x0Hat y⟩

@[simp, grind =]
theorem integral_id_linearPosteriorMeasure (H : Matrix κ ι ℝ) (γ_t : ℝ) {σ_y : ℝ}
    {_hσ : σ_y ≠ 0} (x0Hat : EuclideanSpace ℝ ι) (y : EuclideanSpace ℝ κ) :
    ∫ x0, x0 ∂(linearPosteriorMeasure H γ_t σ_y x0Hat y) =
      lmmsePosteriorMean H γ_t σ_y x0Hat y := by
  simp [linearPosteriorMeasure_def]

end LinearPosteriorMeasureDefs

end Papers.arxiv_2512_20108
