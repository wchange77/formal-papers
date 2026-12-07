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

public import Papers.arxiv_2512_20108.LinearPosterior.Disintegration
public import Papers.arxiv_2512_20108.PosteriorReverse.Mixture
public import TauCeti.Probability.Moments.Covariance

import Mathlib.Probability.Distributions.Gaussian.Fernique
import TauCeti.Probability.Distributions.Gaussian.Multivariate

/-!
# Linear-Gaussian Posterior Inference and LMMSE Gain Reduction

This module formalizes the linear-Gaussian posterior covariance, unique MMSE optimality, and
partial-isometry LMMSE gain-reduction theorems from Section III and Appendix A of *Generative
Spectrum Cartography: Unified Reconstruction
and Active Sensing via Diffusion Models* (`arXiv:2512.20108v2`,
`IEEE_TAES_regular_template_latex.tex`), re-exporting
`Papers.arxiv_2512_20108.LinearPosterior.Measure` and
`Papers.arxiv_2512_20108.LinearPosterior.Disintegration`, under standard Lean axioms. The
3-variable conditional-independence disintegration and the finite-$T$ fixed-variance plug-in
variance counterexample live in `Papers.arxiv_2512_20108.LinearPosterior.JointCondDistrib` and
`Papers.arxiv_2512_20108.LinearPosterior.PluginCounterexample`.

## Main declarations

* `Papers.arxiv_2512_20108.covMatrix_linearPosteriorMeasure`,
  `Papers.arxiv_2512_20108.lmmsePosteriorMean_unique_mmse`: posterior covariance identity and
  unique MMSE optimality of `lmmsePosteriorMean`.
* `Papers.arxiv_2512_20108.thm_linear_lmmse_posterior_mean`,
  `Papers.arxiv_2512_20108.thm_linear_lmmse_posterior_mean_maskMatrix`,
  `Papers.arxiv_2512_20108.thm_linear_lmmse_posterior_mean_rowSelectionMatrix`: full LMMSE
  posterior mean theorem and partial-isometry gain simplification
  $\mathbf{K}_t = \frac{\gamma_t^2}{\gamma_t^2 + \sigma_y^2}\mathbf{H}^T$, specialized to
  diagonal binary masks and rectangular sensor-selection matrices.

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

section LinearGaussianPosterior

variable {κ ι : Type*} [Fintype κ] [DecidableEq κ] [Fintype ι] [DecidableEq ι]

/-- For $\sigma_y \neq 0$, the covariance matrix of `linearPosteriorMeasure` equals
`lmmsePosteriorCov H γ_t σ_y`. -/
theorem covMatrix_linearPosteriorMeasure (H : Matrix κ ι ℝ) (γ_t : ℝ) {σ_y : ℝ} (hσ : σ_y ≠ 0)
    (x0Hat : EuclideanSpace ℝ ι) (y : EuclideanSpace ℝ κ) :
    TauCeti.covMatrix (linearPosteriorMeasure H γ_t σ_y x0Hat y) =
      lmmsePosteriorCov H γ_t σ_y := by
  rw [linearPosteriorMeasure_def]
  exact TauCeti.Probability.covMatrix_multivariateGaussian _ (posSemidef_lmmsePosteriorCov H γ_t hσ)

/-- Unique MMSE optimality of `lmmsePosteriorMean` under `linearPosteriorMeasure`: for
$\sigma_y \neq 0$ and every measurement $\mathbf{y}$, `lmmsePosteriorMean H γ_t σ_y x0Hat y`
uniquely minimizes the posterior mean-squared error over all point estimates in
`EuclideanSpace ℝ ι`. -/
theorem lmmsePosteriorMean_unique_mmse (H : Matrix κ ι ℝ) (γ_t : ℝ) {σ_y : ℝ} (hσ : σ_y ≠ 0)
    (x0Hat : EuclideanSpace ℝ ι) (y : EuclideanSpace ℝ κ) :
    (∀ xHat : EuclideanSpace ℝ ι,
      ∫ x0, ‖x0 - lmmsePosteriorMean H γ_t σ_y x0Hat y‖ ^ 2
          ∂(linearPosteriorMeasure H γ_t σ_y x0Hat y) ≤
        ∫ x0, ‖x0 - xHat‖ ^ 2 ∂(linearPosteriorMeasure H γ_t σ_y x0Hat y)) ∧
    (∀ xHat : EuclideanSpace ℝ ι,
      ∫ x0, ‖x0 - xHat‖ ^ 2 ∂(linearPosteriorMeasure H γ_t σ_y x0Hat y) =
        ∫ x0, ‖x0 - lmmsePosteriorMean H γ_t σ_y x0Hat y‖ ^ 2
          ∂(linearPosteriorMeasure H γ_t σ_y x0Hat y) ↔
        xHat = lmmsePosteriorMean H γ_t σ_y x0Hat y) := by
  have hL2 : MemLp (id : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) 2
      (linearPosteriorMeasure H γ_t σ_y x0Hat y) := by
    rw [linearPosteriorMeasure_def]; exact IsGaussian.memLp_two_id
  simpa only [integral_id_linearPosteriorMeasure H γ_t (_hσ := hσ) x0Hat y] using
    (posteriorMean_unique_mmse hL2).2

/-- Main Linear-Gaussian LMMSE posterior inference theorem: under the isotropic Gaussian conditional
prior $\mu_{\mathrm{prior}} = \mathcal{N}(\hat{\mathbf{x}}_{0|t}, \gamma_t^2 \mathbf{I})$, linear
Gaussian observation kernel `linearObsKernel H σ_y` with $\sigma_y \neq 0$, and partial-isometry
mask condition `IsPartialIsometryMask H` ($\mathbf{H}\mathbf{H}^T\mathbf{H} = \mathbf{H}$):
(1) the marginal observation distribution is $\mathcal{N}(\mathbf{H}\hat{\mathbf{x}}_{0|t},
\gamma_t^2 \mathbf{H}\mathbf{H}^T + \sigma_y^2 \mathbf{I})$;
(2) the exact Bayesian posterior `(linearObsKernel H σ_y)†μ_prior` agrees almost everywhere with
`linearPosteriorKernel H γ_t σ_y x0Hat`;
(3) the general LMMSE Kalman gain matrix reduces identically to
$\mathbf{K}_t = \frac{\gamma_t^2}{\gamma_t^2 + \sigma_y^2}\mathbf{H}^T$;
(4) for every measurement $\mathbf{y}$, the posterior mean reduces to
$\hat{\mathbf{x}}_{0|t} + \frac{\gamma_t^2}{\gamma_t^2 + \sigma_y^2}\mathbf{H}^T(\mathbf{y} -
\mathbf{H}\hat{\mathbf{x}}_{0|t})$; and
(5) this closed-form posterior mean uniquely minimizes the posterior mean-squared error over all
point estimators in `EuclideanSpace ℝ ι`. -/
theorem thm_linear_lmmse_posterior_mean {H : Matrix κ ι ℝ} (hH : IsPartialIsometryMask H)
    (γ_t : ℝ) {σ_y : ℝ} (hσ : σ_y ≠ 0) (x0Hat : EuclideanSpace ℝ ι) :
    let μ_prior := multivariateGaussian x0Hat ((γ_t ^ 2) • (1 : Matrix ι ι ℝ))
    linearObsKernel H σ_y ∘ₘ μ_prior =
      multivariateGaussian (H.toEuclideanLin x0Hat) (lmmseInnovCov H γ_t σ_y) ∧
    (linearPosteriorKernel H γ_t σ_y x0Hat =ᵐ[linearObsKernel H σ_y ∘ₘ μ_prior]
      (linearObsKernel H σ_y)†μ_prior) ∧
    lmmseGainMatrix H γ_t σ_y = maskedGainMatrix H γ_t σ_y ∧
    (∀ y : EuclideanSpace ℝ κ,
      ∫ x0, x0 ∂(linearPosteriorMeasure H γ_t σ_y x0Hat y) =
        x0Hat +
          ((γ_t ^ 2 / (γ_t ^ 2 + σ_y ^ 2)) • Hᵀ).toEuclideanLin (y - H.toEuclideanLin x0Hat)) ∧
    (∀ y : EuclideanSpace ℝ κ, ∀ xHat : EuclideanSpace ℝ ι,
      ∫ x0, ‖x0 - linearPosteriorMean H γ_t σ_y x0Hat y‖ ^ 2
          ∂(linearPosteriorMeasure H γ_t σ_y x0Hat y) ≤
        ∫ x0, ‖x0 - xHat‖ ^ 2 ∂(linearPosteriorMeasure H γ_t σ_y x0Hat y)) ∧
    (∀ y : EuclideanSpace ℝ κ, ∀ xHat : EuclideanSpace ℝ ι,
      ∫ x0, ‖x0 - xHat‖ ^ 2 ∂(linearPosteriorMeasure H γ_t σ_y x0Hat y) =
        ∫ x0, ‖x0 - linearPosteriorMean H γ_t σ_y x0Hat y‖ ^ 2
          ∂(linearPosteriorMeasure H γ_t σ_y x0Hat y) ↔
        xHat = linearPosteriorMean H γ_t σ_y x0Hat y) := by
  refine ⟨linearObsKernel_comp_multivariateGaussian H γ_t σ_y x0Hat,
    linearPosteriorKernel_ae_eq_posterior H γ_t hσ x0Hat,
    lmmseGainMatrix_eq_maskedGainMatrix hH γ_t hσ,
    fun y ↦ ?_, fun y xHat ↦ ?_, fun y xHat ↦ ?_⟩
  · rw [integral_id_linearPosteriorMeasure H γ_t (_hσ := hσ),
      lmmsePosteriorMean_eq_linearPosteriorMean hH γ_t hσ,
      linearPosteriorMean_def, maskedGainMatrix_def]
  · rw [← lmmsePosteriorMean_eq_linearPosteriorMean hH γ_t hσ]
    exact (lmmsePosteriorMean_unique_mmse H γ_t hσ x0Hat y).1 xHat
  · rw [← lmmsePosteriorMean_eq_linearPosteriorMean hH γ_t hσ]
    exact (lmmsePosteriorMean_unique_mmse H γ_t hσ x0Hat y).2 xHat

/-- Specialization of `thm_linear_lmmse_posterior_mean` to a binary diagonal spatial mask
`maskMatrix S`, including the intermediate diagonal-idempotent gain identity
$\mathbf{K}_t = \gamma_t^2 \mathbf{H}_S^T (\gamma_t^2 \mathbf{H}_S + \sigma_y^2 \mathbf{I})^{-1} =
\frac{\gamma_t^2}{\gamma_t^2 + \sigma_y^2}\mathbf{H}_S^T$. -/
theorem thm_linear_lmmse_posterior_mean_maskMatrix (S : Finset ι) (γ_t : ℝ)
    {σ_y : ℝ} (hσ : σ_y ≠ 0) (x0Hat : EuclideanSpace ℝ ι) :
    let H := maskMatrix S
    let μ_prior := multivariateGaussian x0Hat ((γ_t ^ 2) • (1 : Matrix ι ι ℝ))
    (linearPosteriorKernel H γ_t σ_y x0Hat =ᵐ[linearObsKernel H σ_y ∘ₘ μ_prior]
      (linearObsKernel H σ_y)†μ_prior) ∧
    lmmseGainMatrix H γ_t σ_y =
      (γ_t ^ 2) • (Hᵀ * ((γ_t ^ 2) • H + (σ_y ^ 2) • (1 : Matrix ι ι ℝ))⁻¹) ∧
    lmmseGainMatrix H γ_t σ_y = (γ_t ^ 2 / (γ_t ^ 2 + σ_y ^ 2)) • Hᵀ ∧
    ∀ y : EuclideanSpace ℝ ι,
      ∫ x0, x0 ∂(linearPosteriorMeasure H γ_t σ_y x0Hat y) =
        linearPosteriorMean H γ_t σ_y x0Hat y := by
  have hH := isPartialIsometryMask_maskMatrix S
  refine ⟨linearPosteriorKernel_ae_eq_posterior (maskMatrix S) γ_t hσ x0Hat,
    lmmseGainMatrix_maskMatrix_eq S γ_t σ_y,
    by rw [lmmseGainMatrix_eq_maskedGainMatrix hH γ_t hσ, maskedGainMatrix_def],
    fun y ↦ by rw [integral_id_linearPosteriorMeasure (maskMatrix S) γ_t (_hσ := hσ),
      lmmsePosteriorMean_eq_linearPosteriorMean hH γ_t hσ]⟩

/-- Specialization of `thm_linear_lmmse_posterior_mean` to a rectangular row-selection sampling
matrix `rowSelectionMatrix e` associated with an injective sensor-location embedding
$e : \kappa \hookrightarrow \iota$. -/
theorem thm_linear_lmmse_posterior_mean_rowSelectionMatrix (e : κ ↪ ι) (γ_t : ℝ)
    {σ_y : ℝ} (hσ : σ_y ≠ 0) (x0Hat : EuclideanSpace ℝ ι) :
    let H := rowSelectionMatrix e
    let μ_prior := multivariateGaussian x0Hat ((γ_t ^ 2) • (1 : Matrix ι ι ℝ))
    (linearPosteriorKernel H γ_t σ_y x0Hat =ᵐ[linearObsKernel H σ_y ∘ₘ μ_prior]
      (linearObsKernel H σ_y)†μ_prior) ∧
    lmmseGainMatrix H γ_t σ_y = (γ_t ^ 2 / (γ_t ^ 2 + σ_y ^ 2)) • Hᵀ ∧
    ∀ y : EuclideanSpace ℝ κ,
      ∫ x0, x0 ∂(linearPosteriorMeasure H γ_t σ_y x0Hat y) =
        linearPosteriorMean H γ_t σ_y x0Hat y := by
  have hH := isPartialIsometryMask_rowSelectionMatrix e
  refine ⟨linearPosteriorKernel_ae_eq_posterior (rowSelectionMatrix e) γ_t hσ x0Hat,
    by rw [lmmseGainMatrix_eq_maskedGainMatrix hH γ_t hσ, maskedGainMatrix_def],
    fun y ↦ by rw [integral_id_linearPosteriorMeasure (rowSelectionMatrix e) γ_t (_hσ := hσ),
      lmmsePosteriorMean_eq_linearPosteriorMean hH γ_t hσ]⟩

end LinearGaussianPosterior

end Papers.arxiv_2512_20108
