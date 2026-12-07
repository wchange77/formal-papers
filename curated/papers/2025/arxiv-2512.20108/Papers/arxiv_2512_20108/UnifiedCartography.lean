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

public import Papers.arxiv_2512_20108.ActiveSampling
public import Papers.arxiv_2512_20108.LinearPosterior.Measure
public import Papers.arxiv_2512_20108.PosteriorReverse.Mixture
public import Papers.arxiv_2512_20108.QuantizedInference

import TauCeti.Probability.Distributions.Gaussian.Affine

/-!
# Unified Generative Spectrum Cartography and Joint Domain Verification

This module formalizes the Unified Generative Spectrum Cartography (GSC) reconstruction procedure
(Algorithm 1), its closed-loop coupling with uncertainty-guided diversity-aware active sampling
(Algorithm 2, including the additive matrix-level mask update), and a comprehensive joint
intended-domain non-vacuity witness across Sections II–V of *Generative Spectrum Cartography:
Unified Reconstruction and Active Sensing via Diffusion Models* (`arXiv:2512.20108v2`,
`IEEE_TAES_regular_template_latex.tex`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2512_20108.gscInitPriorMeasure`,
  `Papers.arxiv_2512_20108.gscInitShortForwardMap`,
  `Papers.arxiv_2512_20108.gscInitShortForwardMeasure`,
  `Papers.arxiv_2512_20108.map_gscInitShortForwardMap_stdGaussian`: latent initialization laws
  for the reverse diffusion trajectory via standard normal sampling $\mathcal{N}(\mathbf{0},
  \mathbf{I})$ or short forward diffusion on the lifted observation $\mathbf{H}^T \mathbf{y}$.
* `Papers.arxiv_2512_20108.gscPosteriorMean`,
  `Papers.arxiv_2512_20108.gscStep`,
  `Papers.arxiv_2512_20108.gscStep_linear_eq_integral_linearPosteriorMeasure`,
  `Papers.arxiv_2512_20108.gscStep_quantized_eq_integral_quantizedPosteriorMeasure`,
  `Papers.arxiv_2512_20108.map_gscStep_fst_stdGaussian`,
  `Papers.arxiv_2512_20108.gscStep_one_fst_eq_snd`: single reverse diffusion step of Unified
  GSC parameterized directly by canonical `ddpmAlpha`, `ddpmAlphaBar`, and `ddpmReverseVar`, wired
  to the Bochner posterior expectations in both the linear-Gaussian and extended-real quantized
  regimes.
* `Papers.arxiv_2512_20108.gscRun`, `Papers.arxiv_2512_20108.gscRun_fst_eq_snd`,
  `Papers.arxiv_2512_20108.gscEnsembleMaps`: full $T$-step reverse loop (`for t = T downto 1`)
  and $N$-trajectory Monte Carlo posterior ensemble outputting the terminal sample $\mathbf{x}_0$.
* `Papers.arxiv_2512_20108.maskMatrix_union_of_disjoint`,
  `Papers.arxiv_2512_20108.maskMatrix_updateObservedSet`,
  `Papers.arxiv_2512_20108.gscEnsemble_activeSampling_closed_loop`: additive binary mask update
  $\mathbf{H}_{S_{\mathrm{obs}} \cup \mathcal{Q}} = \mathbf{H}_{S_{\mathrm{obs}}} +
  \mathbf{H}_{\mathcal{Q}}$ and end-to-end closed-loop active sensing guarantee coupling
  Monte Carlo GSC ensembles with Voronoi K-means clusters.
* `Papers.arxiv_2512_20108.exists_joint_gsc_domain_witness`: concrete non-degenerate $2 \times 2$
  intended-domain witness jointly instantiating Sections II–V without vacuous hypotheses.

## Source correspondence (`IEEE_TAES_regular_template_latex.tex`)

* Subsection III-A/B, `\label{alg:unified_spectrum}` (Algorithm 1, `lines 696–716`):
  Step 2 initialization (`gscInitPriorMeasure`, `gscInitShortForwardMap`,
  `gscInitShortForwardMeasure`, `map_gscInitShortForwardMap_stdGaussian`), Step 4 Tweedie prior
  mean + Steps 5–10 branch (`gscPosteriorMean`), Steps 11–12 DDPM reverse sampling step (`gscStep`,
  `map_gscStep_fst_stdGaussian`, `gscStep_one_fst_eq_snd`), and full `T`-to-`1` loop (`gscRun`,
  `gscRun_fst_eq_snd`, `gscEnsembleMaps`).
* Subsection IV-B/C, `\label{alg:uncertainty_guided}` (Algorithm 2, `lines 1139–1153`):
  Monte Carlo GSC ensemble variance, K-means WCSS descent, per-cluster representative selection, and
  mask update (`maskMatrix_updateObservedSet`, `gscEnsemble_activeSampling_closed_loop`).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Matrix
open scoped RealInnerProductSpace MatrixOrder NNReal ENNReal ProbabilityTheory

namespace Papers.arxiv_2512_20108

open scoped Papers.arxiv_2512_20108

/-! ### 1. Unified GSC Initialization Laws -/

/-- Standard isotropic Gaussian prior initialization law $\mathbf{x}_T \sim \mathcal{N}(\mathbf{0},
\mathbf{I})$ on `EuclideanSpace ℝ ι`. -/
def gscInitPriorMeasure (ι : Type*) [Fintype ι] : Measure (EuclideanSpace ℝ ι) :=
  ProbabilityTheory.stdGaussian (EuclideanSpace ℝ ι)

theorem gscInitPriorMeasure_def (ι : Type*) [Fintype ι] :
    gscInitPriorMeasure ι = ProbabilityTheory.stdGaussian (EuclideanSpace ℝ ι) := by
  rfl

scoped instance isProbabilityMeasure_gscInitPriorMeasure (ι : Type*) [Fintype ι] :
    IsProbabilityMeasure (gscInitPriorMeasure ι) := by
  rw [gscInitPriorMeasure_def]
  infer_instance

/-- Reparameterized short forward diffusion map initializing a latent state from the lifted
measurement $\mathbf{H}^T \mathbf{y}$ at diffusion step `t_init`:
$$\mathbf{x}_{t_{\mathrm{init}}}(\boldsymbol{\xi}) =
  \sqrt{\bar{\alpha}_{t_{\mathrm{init}}}}\,\mathbf{H}^T\mathbf{y} +
  \sqrt{1 - \bar{\alpha}_{t_{\mathrm{init}}}}\,\boldsymbol{\xi}.$$ -/
def gscInitShortForwardMap {κ ι : Type*} [Fintype κ] [DecidableEq κ]
    (β : ℕ → ℝ) (t_init : ℕ) (H : Matrix κ ι ℝ) (y : EuclideanSpace ℝ κ)
    (ξ : EuclideanSpace ℝ ι) : EuclideanSpace ℝ ι :=
  Real.sqrt (ddpmAlphaBar β t_init) • Hᵀ.toEuclideanLin y +
    Real.sqrt (1 - ddpmAlphaBar β t_init) • ξ

theorem gscInitShortForwardMap_def {κ ι : Type*} [Fintype κ] [DecidableEq κ]
    (β : ℕ → ℝ) (t_init : ℕ) (H : Matrix κ ι ℝ) (y : EuclideanSpace ℝ κ)
    (ξ : EuclideanSpace ℝ ι) :
    gscInitShortForwardMap β t_init H y ξ =
      Real.sqrt (ddpmAlphaBar β t_init) • Hᵀ.toEuclideanLin y +
        Real.sqrt (1 - ddpmAlphaBar β t_init) • ξ := by
  rfl

/-- Latent initialization distribution obtained by running a `t_init`-step forward diffusion
marginal on the lifted measurement $\mathbf{H}^T \mathbf{y}$. -/
def gscInitShortForwardMeasure {κ ι : Type*} [Fintype κ] [DecidableEq κ] [Fintype ι]
    [DecidableEq ι] (β : ℕ → ℝ) (t_init : ℕ) (H : Matrix κ ι ℝ) (y : EuclideanSpace ℝ κ) :
    Measure (EuclideanSpace ℝ ι) :=
  ddpmForwardMarginalMeasure (ddpmAlphaBar β t_init) (Hᵀ.toEuclideanLin y)

theorem gscInitShortForwardMeasure_def {κ ι : Type*} [Fintype κ] [DecidableEq κ] [Fintype ι]
    [DecidableEq ι] (β : ℕ → ℝ) (t_init : ℕ) (H : Matrix κ ι ℝ) (y : EuclideanSpace ℝ κ) :
    gscInitShortForwardMeasure β t_init H y =
      ddpmForwardMarginalMeasure (ddpmAlphaBar β t_init) (Hᵀ.toEuclideanLin y) := by
  rfl

scoped instance isProbabilityMeasure_gscInitShortForwardMeasure {κ ι : Type*} [Fintype κ]
    [DecidableEq κ] [Fintype ι] [DecidableEq ι] (β : ℕ → ℝ) (t_init : ℕ) (H : Matrix κ ι ℝ)
    (y : EuclideanSpace ℝ κ) :
    IsProbabilityMeasure (gscInitShortForwardMeasure β t_init H y) := by
  rw [gscInitShortForwardMeasure_def]
  infer_instance

/-- Pushing forward $\boldsymbol{\xi} \sim \mathcal{N}(\mathbf{0}, \mathbf{I})$ under
`gscInitShortForwardMap` yields `gscInitShortForwardMeasure` whenever
$0 \le \bar{\alpha}_{t_{\mathrm{init}}} \le 1$. -/
theorem map_gscInitShortForwardMap_stdGaussian {κ ι : Type*} [Fintype κ] [DecidableEq κ]
    [Fintype ι] [DecidableEq ι] {β : ℕ → ℝ} {t_init : ℕ}
    {_hα₀ : 0 ≤ ddpmAlphaBar β t_init} (hα : ddpmAlphaBar β t_init ≤ 1)
    (H : Matrix κ ι ℝ) (y : EuclideanSpace ℝ κ) :
    (ProbabilityTheory.stdGaussian (EuclideanSpace ℝ ι)).map
        (gscInitShortForwardMap β t_init H y) =
      gscInitShortForwardMeasure β t_init H y := by
  have h1α : 0 ≤ 1 - ddpmAlphaBar β t_init := sub_nonneg.mpr hα
  have h := TauCeti.Probability.map_add_smul_multivariateGaussian
    (0 : EuclideanSpace ℝ ι) Matrix.PosSemidef.one
    (Real.sqrt (ddpmAlphaBar β t_init) • Hᵀ.toEuclideanLin y)
    (Real.sqrt (1 - ddpmAlphaBar β t_init))
  rw [ProbabilityTheory.multivariateGaussian_zero_one, smul_zero, add_zero,
    Real.sq_sqrt h1α] at h
  have hfun : (fun z : EuclideanSpace ℝ ι ↦
      Real.sqrt (ddpmAlphaBar β t_init) • Hᵀ.toEuclideanLin y +
        Real.sqrt (1 - ddpmAlphaBar β t_init) • z) =
      gscInitShortForwardMap β t_init H y :=
    funext fun z ↦ (gscInitShortForwardMap_def β t_init H y z).symm
  rw [hfun] at h
  rw [h, gscInitShortForwardMeasure_def, ddpmForwardMarginalMeasure_def]

/-! ### 2. Unified GSC Reverse Step, Trajectory Loop, and Posterior Bridges -/

/-- Unified clean-signal posterior mean update switching between the closed-form quantized MMSE
update (`isQuantized = true`) and the closed-form linear-Gaussian posterior update
(`isQuantized = false`). -/
def gscPosteriorMean {κ ι : Type*} [Fintype κ] [DecidableEq κ] [Fintype ι] [DecidableEq ι]
    (isQuantized : Bool) (H : Matrix κ ι ℝ) (γ_t σ_obs : ℝ)
    (y : EuclideanSpace ℝ κ) (l u : κ → EReal)
    (x0Hat : EuclideanSpace ℝ ι) : EuclideanSpace ℝ ι :=
  if isQuantized then
    quantizedPosteriorMean H γ_t σ_obs l u x0Hat
  else
    linearPosteriorMean H γ_t σ_obs x0Hat y

theorem gscPosteriorMean_def {κ ι : Type*} [Fintype κ] [DecidableEq κ] [Fintype ι] [DecidableEq ι]
    (isQuantized : Bool) (H : Matrix κ ι ℝ) (γ_t σ_obs : ℝ)
    (y : EuclideanSpace ℝ κ) (l u : κ → EReal) (x0Hat : EuclideanSpace ℝ ι) :
    gscPosteriorMean isQuantized H γ_t σ_obs y l u x0Hat =
      if isQuantized then quantizedPosteriorMean H γ_t σ_obs l u x0Hat
      else linearPosteriorMean H γ_t σ_obs x0Hat y := by
  rfl

@[simp, grind =]
theorem gscPosteriorMean_false {κ ι : Type*} [Fintype κ] [DecidableEq κ]
    [Fintype ι] [DecidableEq ι] (H : Matrix κ ι ℝ) (γ_t σ_obs : ℝ)
    (y : EuclideanSpace ℝ κ) (l u : κ → EReal) (x0Hat : EuclideanSpace ℝ ι) :
    gscPosteriorMean false H γ_t σ_obs y l u x0Hat =
      linearPosteriorMean H γ_t σ_obs x0Hat y := by
  rfl

@[simp, grind =]
theorem gscPosteriorMean_true {κ ι : Type*} [Fintype κ] [DecidableEq κ]
    [Fintype ι] [DecidableEq ι] (H : Matrix κ ι ℝ) (γ_t σ_obs : ℝ)
    (y : EuclideanSpace ℝ κ) (l u : κ → EReal) (x0Hat : EuclideanSpace ℝ ι) :
    gscPosteriorMean true H γ_t σ_obs y l u x0Hat =
      quantizedPosteriorMean H γ_t σ_obs l u x0Hat := by
  rfl

/-- Single reverse diffusion step $t \ge 1$ of Unified GSC parameterized by the canonical forward
variance schedule $\beta : \mathbb{N} \to \mathbb{R}$ ($0 < \beta_s < 1$ for $1 \le s \le t$) and
conditional clean-signal prior standard deviation schedule $\gamma : \mathbb{N} \to \mathbb{R}$:
computes the Tweedie unconditional clean-signal estimate $\hat{\mathbf{x}}_{0|t}$, applies the
unified posterior mean update $\hat{\mathbf{x}}_0^{\mathrm{post}}$, and performs the DDPM reverse
sampling transition returning $(\mathbf{x}_{t-1}, \hat{\mathbf{x}}_0^{\mathrm{post}})$. -/
def gscStep {κ ι : Type*} [Fintype κ] [DecidableEq κ] [Fintype ι] [DecidableEq ι]
    (isQuantized : Bool) (H : Matrix κ ι ℝ) (β γ : ℕ → ℝ) (σ_obs : ℝ)
    (y : EuclideanSpace ℝ κ) (l u : κ → EReal)
    (eps_theta : ℕ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (t : ℕ) (_ht : 1 ≤ t) (_hβ₀ : ∀ s, 1 ≤ s → s ≤ t → 0 < β s)
    (_hβ₁ : ∀ s, 1 ≤ s → s ≤ t → β s < 1) (x_t z_t : EuclideanSpace ℝ ι) :
    EuclideanSpace ℝ ι × EuclideanSpace ℝ ι :=
  let x0Hat := tweedieCleanEstimate (ddpmAlphaBar β t) x_t (eps_theta t x_t)
  let x0Post := gscPosteriorMean isQuantized H (γ t) σ_obs y l u x0Hat
  let a_t := ddpmReverseCoeffA (ddpmAlphaBar β (t - 1)) (ddpmAlphaBar β t) (β t)
  let b_t := ddpmReverseCoeffB (ddpmAlpha (β t)) (ddpmAlphaBar β (t - 1)) (ddpmAlphaBar β t)
  let σTilde_t :=
    Real.sqrt (ddpmReverseVar (ddpmAlpha (β t)) (ddpmAlphaBar β (t - 1)) (ddpmAlphaBar β t))
  (ddpmSamplingStep a_t b_t σTilde_t x_t x0Post z_t, x0Post)

theorem gscStep_def {κ ι : Type*} [Fintype κ] [DecidableEq κ] [Fintype ι] [DecidableEq ι]
    (isQuantized : Bool) (H : Matrix κ ι ℝ) (β γ : ℕ → ℝ) (σ_obs : ℝ)
    (y : EuclideanSpace ℝ κ) (l u : κ → EReal)
    (eps_theta : ℕ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (t : ℕ) (ht : 1 ≤ t) (hβ₀ : ∀ s, 1 ≤ s → s ≤ t → 0 < β s)
    (hβ₁ : ∀ s, 1 ≤ s → s ≤ t → β s < 1) (x_t z_t : EuclideanSpace ℝ ι) :
    gscStep isQuantized H β γ σ_obs y l u eps_theta t ht hβ₀ hβ₁ x_t z_t =
      let x0Hat := tweedieCleanEstimate (ddpmAlphaBar β t) x_t (eps_theta t x_t)
      let x0Post := gscPosteriorMean isQuantized H (γ t) σ_obs y l u x0Hat
      let a_t := ddpmReverseCoeffA (ddpmAlphaBar β (t - 1)) (ddpmAlphaBar β t) (β t)
      let b_t := ddpmReverseCoeffB (ddpmAlpha (β t)) (ddpmAlphaBar β (t - 1)) (ddpmAlphaBar β t)
      let σTilde_t :=
        Real.sqrt (ddpmReverseVar (ddpmAlpha (β t)) (ddpmAlphaBar β (t - 1)) (ddpmAlphaBar β t))
      (ddpmSamplingStep a_t b_t σTilde_t x_t x0Post z_t, x0Post) := by
  rfl

/-- In the non-quantized branch (`isQuantized = false`), the clean-signal estimate produced by
`gscStep` is `linearPosteriorMean`. -/
theorem gscStep_linear {κ ι : Type*} [Fintype κ] [DecidableEq κ] [Fintype ι] [DecidableEq ι]
    (H : Matrix κ ι ℝ) (β γ : ℕ → ℝ) (σ_obs : ℝ) (y : EuclideanSpace ℝ κ)
    (l u : κ → EReal) (eps_theta : ℕ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (t : ℕ) (ht : 1 ≤ t) (hβ₀ : ∀ s, 1 ≤ s → s ≤ t → 0 < β s)
    (hβ₁ : ∀ s, 1 ≤ s → s ≤ t → β s < 1) (x_t z_t : EuclideanSpace ℝ ι) :
    (gscStep false H β γ σ_obs y l u eps_theta t ht hβ₀ hβ₁ x_t z_t).2 =
      linearPosteriorMean H (γ t) σ_obs
        (tweedieCleanEstimate (ddpmAlphaBar β t) x_t (eps_theta t x_t)) y := by
  rfl

/-- Under any partial-isometry mask `IsPartialIsometryMask H` and $\sigma_{\mathrm{obs}} \neq 0$,
the linear branch of `gscStep` computes the exact LMMSE posterior Bochner expectation
$\int \mathbf{x}_0\,\mathrm{d}(\mathrm{linearPosteriorMeasure})$. -/
theorem gscStep_linear_eq_integral_linearPosteriorMeasure {κ ι : Type*} [Fintype κ]
    [DecidableEq κ] [Fintype ι] [DecidableEq ι] {H : Matrix κ ι ℝ} (hH : IsPartialIsometryMask H)
    (β γ : ℕ → ℝ) {σ_obs : ℝ} (hσ : σ_obs ≠ 0) (y : EuclideanSpace ℝ κ)
    (l u : κ → EReal) (eps_theta : ℕ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (t : ℕ) (ht : 1 ≤ t) (hβ₀ : ∀ s, 1 ≤ s → s ≤ t → 0 < β s)
    (hβ₁ : ∀ s, 1 ≤ s → s ≤ t → β s < 1) (x_t z_t : EuclideanSpace ℝ ι) :
    (gscStep false H β γ σ_obs y l u eps_theta t ht hβ₀ hβ₁ x_t z_t).2 =
      ∫ x0, x0 ∂(linearPosteriorMeasure H (γ t) σ_obs
        (tweedieCleanEstimate (ddpmAlphaBar β t) x_t (eps_theta t x_t)) y) := by
  rw [gscStep_linear, integral_id_linearPosteriorMeasure H (γ t) (_hσ := hσ),
    lmmsePosteriorMean_eq_linearPosteriorMean hH (γ t) hσ]

/-- In the quantized branch (`isQuantized = true`), the clean-signal estimate produced by `gscStep`
is `quantizedPosteriorMean`. -/
theorem gscStep_quantized {κ ι : Type*} [Fintype κ] [DecidableEq κ] [Fintype ι] [DecidableEq ι]
    (H : Matrix κ ι ℝ) (β γ : ℕ → ℝ) (σ_obs : ℝ) (y : EuclideanSpace ℝ κ)
    (l u : κ → EReal) (eps_theta : ℕ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (t : ℕ) (ht : 1 ≤ t) (hβ₀ : ∀ s, 1 ≤ s → s ≤ t → 0 < β s)
    (hβ₁ : ∀ s, 1 ≤ s → s ≤ t → β s < 1) (x_t z_t : EuclideanSpace ℝ ι) :
    (gscStep true H β γ σ_obs y l u eps_theta t ht hβ₀ hβ₁ x_t z_t).2 =
      quantizedPosteriorMean H (γ t) σ_obs l u
        (tweedieCleanEstimate (ddpmAlphaBar β t) x_t (eps_theta t x_t)) := by
  rfl

/-- Under a binary diagonal spatial mask `maskMatrix S`, $\sigma_{\mathrm{obs}} > 0$, and non-empty
extended-real quantization intervals $l_i < u_i$ on $S$, the quantized branch of `gscStep` computes
the exact Bayesian posterior Bochner expectation
$\int \mathbf{x}_0\,\mathrm{d}(\mathrm{quantizedPosteriorMeasure})$. -/
theorem gscStep_quantized_eq_integral_quantizedPosteriorMeasure {ι : Type*} [Fintype ι]
    [DecidableEq ι] (S : Finset ι) (β γ : ℕ → ℝ) {σ_obs : ℝ} (hσ : 0 < σ_obs)
    (y : EuclideanSpace ℝ ι) (l u : ι → EReal) (hlu : ∀ i ∈ S, l i < u i)
    (eps_theta : ℕ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (t : ℕ) (ht : 1 ≤ t) (hβ₀ : ∀ s, 1 ≤ s → s ≤ t → 0 < β s)
    (hβ₁ : ∀ s, 1 ≤ s → s ≤ t → β s < 1) (x_t z_t : EuclideanSpace ℝ ι) :
    (gscStep true (maskMatrix S) β γ σ_obs y l u eps_theta t ht hβ₀ hβ₁ x_t z_t).2 =
      ∫ x0, x0 ∂(quantizedPosteriorMeasure S (γ t) σ_obs l u
        (tweedieCleanEstimate (ddpmAlphaBar β t) x_t (eps_theta t x_t))) := by
  rw [gscStep_quantized]
  exact (integral_id_quantizedPosteriorMeasure S (γ t) hσ l u hlu _).symm

/-- Pushing forward a standard normal noise vector $\mathbf{z}_t \sim \mathcal{N}(\mathbf{0},
\mathbf{I})$ through `gscStep` yields `posteriorPluginReverseMeasure` centered at the unified
posterior clean-signal estimate $\hat{\mathbf{x}}_0^{\mathrm{post}}$. -/
theorem map_gscStep_fst_stdGaussian {κ ι : Type*} [Fintype κ] [DecidableEq κ]
    [Fintype ι] [DecidableEq ι] (isQuantized : Bool) (H : Matrix κ ι ℝ) (β γ : ℕ → ℝ)
    (σ_obs : ℝ) (y : EuclideanSpace ℝ κ) (l u : κ → EReal)
    (eps_theta : ℕ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (t : ℕ) (ht : 1 ≤ t) (hβ₀ : ∀ s, 1 ≤ s → s ≤ t → 0 < β s)
    (hβ₁ : ∀ s, 1 ≤ s → s ≤ t → β s < 1) (x_t : EuclideanSpace ℝ ι) :
    (ProbabilityTheory.stdGaussian (EuclideanSpace ℝ ι)).map
        (fun z_t ↦
          (gscStep isQuantized H β γ σ_obs y l u eps_theta t ht hβ₀ hβ₁ x_t z_t).1) =
      posteriorPluginReverseMeasure
        (ddpmReverseCoeffA (ddpmAlphaBar β (t - 1)) (ddpmAlphaBar β t) (β t))
        (ddpmReverseCoeffB (ddpmAlpha (β t)) (ddpmAlphaBar β (t - 1)) (ddpmAlphaBar β t))
        (Real.sqrt (ddpmReverseVar (ddpmAlpha (β t)) (ddpmAlphaBar β (t - 1)) (ddpmAlphaBar β t)))
        x_t
        (gscPosteriorMean isQuantized H (γ t) σ_obs y l u
          (tweedieCleanEstimate (ddpmAlphaBar β t) x_t (eps_theta t x_t))) := by
  rw [posteriorPluginReverseMeasure_def]
  exact map_ddpmSamplingStep_stdGaussian _ _ _ _ _

/-- At the final reverse diffusion step $t = 1$, whenever $0 < \beta_1 < 1$, we have
$\bar{\alpha}_0 = 1$, $a_1 = 1$, $b_1 = 0$, and $\tilde{\sigma}_1^2 = 0$, so the DDPM sampling
step reduces deterministically to the clean-signal posterior mean $\mathbf{x}_0 =
\hat{\mathbf{x}}_0^{\mathrm{post}}$ regardless of the step-$1$ noise $\mathbf{z}_1$. -/
theorem gscStep_one_fst_eq_snd {κ ι : Type*} [Fintype κ] [DecidableEq κ]
    [Fintype ι] [DecidableEq ι] (isQuantized : Bool) (H : Matrix κ ι ℝ) (β γ : ℕ → ℝ)
    (σ_obs : ℝ) (y : EuclideanSpace ℝ κ) (l u : κ → EReal)
    (eps_theta : ℕ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (hβ₀ : ∀ s, 1 ≤ s → s ≤ 1 → 0 < β s) (hβ₁ : ∀ s, 1 ≤ s → s ≤ 1 → β s < 1)
    (x₁ z₁ : EuclideanSpace ℝ ι) :
    (gscStep isQuantized H β γ σ_obs y l u eps_theta 1 le_rfl hβ₀ hβ₁ x₁ z₁).1 =
      (gscStep isQuantized H β γ σ_obs y l u eps_theta 1 le_rfl hβ₀ hβ₁ x₁ z₁).2 := by
  have hαBar1 : ddpmAlphaBar β 1 = 1 - β 1 := by
    change ddpmAlphaBar β (0 + 1) = 1 - β 1
    rw [ddpmAlphaBar_succ, ddpmAlphaBar_zero, mul_one]
  have hβ1_ne : β 1 ≠ 0 := (hβ₀ 1 le_rfl le_rfl).ne'
  have ha1 : ddpmReverseCoeffA (ddpmAlphaBar β 0) (ddpmAlphaBar β 1) (β 1) = 1 := by
    rw [ddpmReverseCoeffA_def, ddpmAlphaBar_zero, Real.sqrt_one, one_mul, hαBar1,
      show (1 : ℝ) - (1 - β 1) = β 1 by ring, div_self hβ1_ne]
  have hb1 : ddpmReverseCoeffB (ddpmAlpha (β 1)) (ddpmAlphaBar β 0) (ddpmAlphaBar β 1) = 0 := by
    rw [ddpmReverseCoeffB_def, ddpmAlphaBar_zero, sub_self, mul_zero, zero_div]
  have hv1 : ddpmReverseVar (ddpmAlpha (β 1)) (ddpmAlphaBar β 0) (ddpmAlphaBar β 1) = 0 := by
    rw [ddpmReverseVar_def, ddpmAlphaBar_zero, sub_self, mul_zero, zero_div]
  rw [gscStep_def]
  dsimp only
  change ddpmSamplingStep
      (ddpmReverseCoeffA (ddpmAlphaBar β 0) (ddpmAlphaBar β 1) (β 1))
      (ddpmReverseCoeffB (ddpmAlpha (β 1)) (ddpmAlphaBar β 0) (ddpmAlphaBar β 1))
      (Real.sqrt (ddpmReverseVar (ddpmAlpha (β 1)) (ddpmAlphaBar β 0) (ddpmAlphaBar β 1)))
      x₁ (gscPosteriorMean isQuantized H (γ 1) σ_obs y l u
        (tweedieCleanEstimate (ddpmAlphaBar β 1) x₁ (eps_theta 1 x₁))) z₁ =
    gscPosteriorMean isQuantized H (γ 1) σ_obs y l u
      (tweedieCleanEstimate (ddpmAlphaBar β 1) x₁ (eps_theta 1 x₁))
  rw [ha1, hb1, hv1, Real.sqrt_zero, ddpmSamplingStep_def, ddpmReverseMean_def]
  simp only [one_smul, zero_smul, add_zero]

/-- Full $T$-step reverse diffusion trajectory (`for t = T downto 1`) of Unified GSC starting from
initial latent state $\mathbf{x}_T$ with noise realizations `z : Fin T → EuclideanSpace ℝ ι` and
valid diffusion schedule $0 < \beta_s < 1$ ($1 \le s \le T$), returning $(\mathbf{x}_0,
\hat{\mathbf{x}}_0^{\mathrm{post}})$ from the final step $t = 1$. -/
def gscRun {κ ι : Type*} [Fintype κ] [DecidableEq κ] [Fintype ι] [DecidableEq ι]
    (isQuantized : Bool) (H : Matrix κ ι ℝ) (β γ : ℕ → ℝ) (σ_obs : ℝ)
    (y : EuclideanSpace ℝ κ) (l u : κ → EReal)
    (eps_theta : ℕ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) :
    (T : ℕ) → (∀ s, 1 ≤ s → s ≤ T → 0 < β s) → (∀ s, 1 ≤ s → s ≤ T → β s < 1) →
      EuclideanSpace ℝ ι → (Fin T → EuclideanSpace ℝ ι) →
      EuclideanSpace ℝ ι × EuclideanSpace ℝ ι
  | 0, _, _, x_T, _ => (x_T, x_T)
  | 1, hβ₀, hβ₁, x_T, z =>
      gscStep isQuantized H β γ σ_obs y l u eps_theta 1 le_rfl hβ₀ hβ₁ x_T (z 0)
  | t + 2, hβ₀, hβ₁, x_T, z =>
      let next := gscStep isQuantized H β γ σ_obs y l u eps_theta (t + 2)
        (Nat.succ_pos (t + 1)) hβ₀ hβ₁ x_T (z (Fin.last (t + 1)))
      gscRun isQuantized H β γ σ_obs y l u eps_theta (t + 1)
        (fun s hs₁ hs₂ ↦ hβ₀ s hs₁ (Nat.le_succ_of_le hs₂))
        (fun s hs₁ hs₂ ↦ hβ₁ s hs₁ (Nat.le_succ_of_le hs₂))
        next.1 (fun i ↦ z i.castSucc)

@[simp, grind =]
theorem gscRun_zero {κ ι : Type*} [Fintype κ] [DecidableEq κ] [Fintype ι] [DecidableEq ι]
    (isQuantized : Bool) (H : Matrix κ ι ℝ) (β γ : ℕ → ℝ) (σ_obs : ℝ)
    (y : EuclideanSpace ℝ κ) (l u : κ → EReal)
    (eps_theta : ℕ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (hβ₀ : ∀ s, 1 ≤ s → s ≤ 0 → 0 < β s) (hβ₁ : ∀ s, 1 ≤ s → s ≤ 0 → β s < 1)
    (x0 : EuclideanSpace ℝ ι) (z : Fin 0 → EuclideanSpace ℝ ι) :
    gscRun isQuantized H β γ σ_obs y l u eps_theta 0 hβ₀ hβ₁ x0 z = (x0, x0) := by
  rfl

@[simp, grind =]
theorem gscRun_one {κ ι : Type*} [Fintype κ] [DecidableEq κ] [Fintype ι] [DecidableEq ι]
    (isQuantized : Bool) (H : Matrix κ ι ℝ) (β γ : ℕ → ℝ) (σ_obs : ℝ)
    (y : EuclideanSpace ℝ κ) (l u : κ → EReal)
    (eps_theta : ℕ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (hβ₀ : ∀ s, 1 ≤ s → s ≤ 1 → 0 < β s) (hβ₁ : ∀ s, 1 ≤ s → s ≤ 1 → β s < 1)
    (x1 : EuclideanSpace ℝ ι) (z : Fin 1 → EuclideanSpace ℝ ι) :
    gscRun isQuantized H β γ σ_obs y l u eps_theta 1 hβ₀ hβ₁ x1 z =
      gscStep isQuantized H β γ σ_obs y l u eps_theta 1 le_rfl hβ₀ hβ₁ x1 (z 0) := by
  rfl

theorem gscRun_succ_succ {κ ι : Type*} [Fintype κ] [DecidableEq κ] [Fintype ι] [DecidableEq ι]
    (isQuantized : Bool) (H : Matrix κ ι ℝ) (β γ : ℕ → ℝ) (σ_obs : ℝ)
    (y : EuclideanSpace ℝ κ) (l u : κ → EReal)
    (eps_theta : ℕ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (t : ℕ)
    (hβ₀ : ∀ s, 1 ≤ s → s ≤ t + 2 → 0 < β s) (hβ₁ : ∀ s, 1 ≤ s → s ≤ t + 2 → β s < 1)
    (xT : EuclideanSpace ℝ ι) (z : Fin (t + 2) → EuclideanSpace ℝ ι) :
    gscRun isQuantized H β γ σ_obs y l u eps_theta (t + 2) hβ₀ hβ₁ xT z =
      gscRun isQuantized H β γ σ_obs y l u eps_theta (t + 1)
        (fun s hs₁ hs₂ ↦ hβ₀ s hs₁ (Nat.le_succ_of_le hs₂))
        (fun s hs₁ hs₂ ↦ hβ₁ s hs₁ (Nat.le_succ_of_le hs₂))
        (gscStep isQuantized H β γ σ_obs y l u eps_theta (t + 2)
          (Nat.succ_pos (t + 1)) hβ₀ hβ₁ xT (z (Fin.last (t + 1)))).1
        (fun i ↦ z i.castSucc) := by
  rfl

/-- For any positive horizon $T \ge 1$ and valid diffusion schedule $0 < \beta_s < 1$
($1 \le s \le T$), the final sample $\mathbf{x}_0$ returned by `gscRun` coincides identically with
the final-step posterior clean-signal estimate $\hat{\mathbf{x}}_0^{\mathrm{post}}$. -/
theorem gscRun_fst_eq_snd {κ ι : Type*} [Fintype κ] [DecidableEq κ] [Fintype ι] [DecidableEq ι]
    (isQuantized : Bool) (H : Matrix κ ι ℝ) (β γ : ℕ → ℝ) (σ_obs : ℝ)
    (y : EuclideanSpace ℝ κ) (l u : κ → EReal)
    (eps_theta : ℕ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (T : ℕ) (hT : 1 ≤ T)
    (hβ₀ : ∀ s, 1 ≤ s → s ≤ T → 0 < β s) (hβ₁ : ∀ s, 1 ≤ s → s ≤ T → β s < 1)
    (xT : EuclideanSpace ℝ ι) (z : Fin T → EuclideanSpace ℝ ι) :
    (gscRun isQuantized H β γ σ_obs y l u eps_theta T hβ₀ hβ₁ xT z).1 =
      (gscRun isQuantized H β γ σ_obs y l u eps_theta T hβ₀ hβ₁ xT z).2 := by
  have hmain : ∀ (n : ℕ), 1 ≤ n →
      ∀ (h₀ : ∀ s, 1 ≤ s → s ≤ n → 0 < β s) (h₁ : ∀ s, 1 ≤ s → s ≤ n → β s < 1)
        (x : EuclideanSpace ℝ ι) (zn : Fin n → EuclideanSpace ℝ ι),
        (gscRun isQuantized H β γ σ_obs y l u eps_theta n h₀ h₁ x zn).1 =
          (gscRun isQuantized H β γ σ_obs y l u eps_theta n h₀ h₁ x zn).2 := by
    intro n
    induction n with
    | zero => intro hn; omega
    | succ k ih =>
      intro _ h₀ h₁ x zn
      cases k with
      | zero =>
        rw [gscRun_one]
        exact gscStep_one_fst_eq_snd isQuantized H β γ σ_obs y l u eps_theta h₀ h₁ x (zn 0)
      | succ m =>
        rw [gscRun_succ_succ]
        exact ih (Nat.succ_pos m)
          (fun s hs₁ hs₂ ↦ h₀ s hs₁ (Nat.le_succ_of_le hs₂))
          (fun s hs₁ hs₂ ↦ h₁ s hs₁ (Nat.le_succ_of_le hs₂)) _ _
  exact hmain T hT hβ₀ hβ₁ xT z

/-- Ensemble of $N$ Monte Carlo posterior spectrum reconstructions generated by running Unified GSC
across $N$ initial latents `xTEns` and reverse noise trajectories `zEns`, outputting the terminal
reconstructed spectrum map $\hat{\mathbf{x}}_0 = (\mathrm{gscRun}\,\dots).1$ (Algorithm 1, line
14). -/
def gscEnsembleMaps {κ ι : Type*} [Fintype κ] [DecidableEq κ] [Fintype ι] [DecidableEq ι]
    (isQuantized : Bool) (H : Matrix κ ι ℝ) (β γ : ℕ → ℝ) (σ_obs : ℝ)
    (y : EuclideanSpace ℝ κ) (l u : κ → EReal)
    (eps_theta : ℕ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (T N : ℕ)
    (hβ₀ : ∀ s, 1 ≤ s → s ≤ T → 0 < β s) (hβ₁ : ∀ s, 1 ≤ s → s ≤ T → β s < 1)
    (xTEns : Fin N → EuclideanSpace ℝ ι) (zEns : Fin N → Fin T → EuclideanSpace ℝ ι) :
    Fin N → ι → ℝ :=
  fun k i ↦ (gscRun isQuantized H β γ σ_obs y l u eps_theta T hβ₀ hβ₁ (xTEns k) (zEns k)).1 i

theorem gscEnsembleMaps_def {κ ι : Type*} [Fintype κ] [DecidableEq κ] [Fintype ι] [DecidableEq ι]
    (isQuantized : Bool) (H : Matrix κ ι ℝ) (β γ : ℕ → ℝ) (σ_obs : ℝ)
    (y : EuclideanSpace ℝ κ) (l u : κ → EReal)
    (eps_theta : ℕ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (T N : ℕ)
    (hβ₀ : ∀ s, 1 ≤ s → s ≤ T → 0 < β s) (hβ₁ : ∀ s, 1 ≤ s → s ≤ T → β s < 1)
    (xTEns : Fin N → EuclideanSpace ℝ ι) (zEns : Fin N → Fin T → EuclideanSpace ℝ ι) :
    gscEnsembleMaps isQuantized H β γ σ_obs y l u eps_theta T N hβ₀ hβ₁ xTEns zEns =
      fun k i ↦
        (gscRun isQuantized H β γ σ_obs y l u eps_theta T hβ₀ hβ₁ (xTEns k) (zEns k)).1 i := by
  rfl

@[simp, grind =]
theorem gscEnsembleMaps_apply {κ ι : Type*} [Fintype κ] [DecidableEq κ] [Fintype ι]
    [DecidableEq ι] (isQuantized : Bool) (H : Matrix κ ι ℝ) (β γ : ℕ → ℝ) (σ_obs : ℝ)
    (y : EuclideanSpace ℝ κ) (l u : κ → EReal)
    (eps_theta : ℕ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (T N : ℕ)
    (hβ₀ : ∀ s, 1 ≤ s → s ≤ T → 0 < β s) (hβ₁ : ∀ s, 1 ≤ s → s ≤ T → β s < 1)
    (xTEns : Fin N → EuclideanSpace ℝ ι) (zEns : Fin N → Fin T → EuclideanSpace ℝ ι)
    (k : Fin N) (i : ι) :
    gscEnsembleMaps isQuantized H β γ σ_obs y l u eps_theta T N hβ₀ hβ₁ xTEns zEns k i =
      (gscRun isQuantized H β γ σ_obs y l u eps_theta T hβ₀ hβ₁ (xTEns k) (zEns k)).1 i := by
  rfl

/-! ### 3. Matrix-Level Mask Update and Closed-Loop Active Sensing Guarantee -/

/-- For disjoint pixel subsets $S_1 \cap S_2 = \emptyset$, the binary diagonal spatial mask of
$S_1 \cup S_2$ decomposes additively as $\mathbf{H}_{S_1 \cup S_2} = \mathbf{H}_{S_1} +
\mathbf{H}_{S_2}$. -/
theorem maskMatrix_union_of_disjoint {ι : Type*} [DecidableEq ι] {S₁ S₂ : Finset ι}
    (hdisj : Disjoint S₁ S₂) :
    maskMatrix (S₁ ∪ S₂) = maskMatrix S₁ + maskMatrix S₂ := by
  ext i j
  by_cases hij : i = j
  · subst hij
    simp only [maskMatrix_apply_same, Matrix.add_apply, Finset.mem_union]
    by_cases h1 : i ∈ S₁
    · have h2 : i ∉ S₂ := Finset.disjoint_left.mp hdisj h1
      simp [h1, h2]
    · by_cases h2 : i ∈ S₂ <;> simp [h1, h2]
  · simp [maskMatrix_apply_of_ne _ hij]

/-- Updating the observed pixel set via `updateObservedSet` adds the newly selected active sensor
mask $\mathbf{H}_{\mathcal{Q}}$ directly to the existing mask $\mathbf{H}_{S_{\mathrm{obs}}}$ and
preserves `IsPartialIsometryMask`. -/
theorem maskMatrix_updateObservedSet {ι : Type*} [Fintype ι] [DecidableEq ι] {Q : ℕ}
    {S_obs : Finset ι} {C : Fin Q → Finset ι}
    (hPart : IsClusterPartition (unobsPixels S_obs) (Finset.univ : Finset (Fin Q)) C)
    (V : ι → ℝ) (hC : ∀ k : Fin Q, (C k).Nonempty) :
    maskMatrix (updateObservedSet S_obs V C hC) =
      maskMatrix S_obs + maskMatrix (activeSelectedBatch V C hC) ∧
    IsPartialIsometryMask (maskMatrix (updateObservedSet S_obs V C hC)) := by
  refine ⟨?_, isPartialIsometryMask_maskMatrix _⟩
  rw [updateObservedSet_apply]
  exact maskMatrix_union_of_disjoint (disjoint_activeSelectedBatch_of_isClusterPartition hPart V hC)

/-- End-to-end closed-loop active sensing guarantee coupling Unified GSC ensemble posterior
sampling with diversity-aware K-means active sensor selection: for an $I \times J$ grid
($I, J \ge 2$), reverse horizon $T \ge 1$ with valid noise schedule $0 < \beta_s < 1$, and
Monte Carlo ensemble size $N \ge 2$, running one Lloyd Voronoi-assignment and centroid-update step
from any initial partition `K` of `unobsPixels S_obs` produces nonempty Voronoi clusters `C_vor`
with nonincreasing WCSS, exact single-point coverage per Voronoi cluster, $|\mathcal{Q}| = Q$
non-redundant sensor selections disjoint from $S_{\mathrm{obs}}$, exact budget growth
$|S_{\mathrm{obs}} \cup \mathcal{Q}| = |S_{\mathrm{obs}}| + Q$, additive partial-isometry mask
update $\mathbf{H}_{S_{\mathrm{obs}} \cup \mathcal{Q}} = \mathbf{H}_{S_{\mathrm{obs}}} +
\mathbf{H}_{\mathcal{Q}}$, nonnegative uncertainty `V`, and exact terminal agreement
$\mathbf{x}_0 = \hat{\mathbf{x}}_0^{\mathrm{post}}$. -/
theorem gscEnsemble_activeSampling_closed_loop {I J Q : ℕ}
    (hI : 2 ≤ I) (hJ : 2 ≤ J)
    (S_obs : Finset (Fin I × Fin J))
    (isQuantized : Bool) (β γ : ℕ → ℝ) (σ_obs : ℝ)
    (y : EuclideanSpace ℝ (Fin I × Fin J)) (l u : Fin I × Fin J → EReal)
    (eps_theta : ℕ → EuclideanSpace ℝ (Fin I × Fin J) → EuclideanSpace ℝ (Fin I × Fin J))
    (T N : ℕ) (hT : 1 ≤ T) (hN : 2 ≤ N)
    (hβ₀ : ∀ s, 1 ≤ s → s ≤ T → 0 < β s) (hβ₁ : ∀ s, 1 ≤ s → s ≤ T → β s < 1)
    (xTEns : Fin N → EuclideanSpace ℝ (Fin I × Fin J))
    (zEns : Fin N → Fin T → EuclideanSpace ℝ (Fin I × Fin J))
    (hUnobs : (unobsPixels S_obs).Nonempty)
    (K : Fin Q → Finset (Fin I × Fin J))
    (hK : IsClusterPartition (unobsPixels S_obs) (Finset.univ : Finset (Fin Q)) K)
    (assign : Fin I × Fin J → Fin Q)
    (hC_vor : ∀ q : Fin Q, (voronoiCluster (unobsPixels S_obs) assign q).Nonempty)
    (μ : Fin Q → EuclideanSpace ℝ (Fin 3))
    (hvor : ∀ p ∈ unobsPixels S_obs, ∀ q : Fin Q,
      ‖uncertaintyFeatureVec (unobsPixels S_obs) hUnobs
          (uncertaintyMap N (gscEnsembleMaps isQuantized (maskMatrix S_obs) β γ σ_obs y l u
            eps_theta T N hβ₀ hβ₁ xTEns zEns)) p - μ (assign p)‖ ≤
        ‖uncertaintyFeatureVec (unobsPixels S_obs) hUnobs
          (uncertaintyMap N (gscEnsembleMaps isQuantized (maskMatrix S_obs) β γ σ_obs y l u
            eps_theta T N hβ₀ hβ₁ xTEns zEns)) p - μ q‖) :
    let V := uncertaintyMap N (gscEnsembleMaps isQuantized (maskMatrix S_obs) β γ σ_obs y l u
      eps_theta T N hβ₀ hβ₁ xTEns zEns)
    let C_vor := voronoiCluster (unobsPixels S_obs) assign
    partitionWCSS (Finset.univ : Finset (Fin Q)) C_vor
        (uncertaintyFeatureVec (unobsPixels S_obs) hUnobs V)
        (fun q ↦ (C_vor q).centroid ℝ
          (uncertaintyFeatureVec (unobsPixels S_obs) hUnobs V)) ≤
      partitionWCSS (Finset.univ : Finset (Fin Q)) K
        (uncertaintyFeatureVec (unobsPixels S_obs) hUnobs V) μ ∧
      (∀ q : Fin Q, activeSelectedBatch V C_vor hC_vor ∩ C_vor q =
        {selectClusterMax V (C_vor q) (hC_vor q)}) ∧
      (activeSelectedBatch V C_vor hC_vor).card = Q ∧
      Disjoint S_obs (activeSelectedBatch V C_vor hC_vor) ∧
      (updateObservedSet S_obs V C_vor hC_vor).card = S_obs.card + Q ∧
      maskMatrix (updateObservedSet S_obs V C_vor hC_vor) =
        maskMatrix S_obs + maskMatrix (activeSelectedBatch V C_vor hC_vor) ∧
      IsPartialIsometryMask (maskMatrix (updateObservedSet S_obs V C_vor hC_vor)) ∧
      (∀ p, 0 ≤ V p) ∧
      (∀ k : Fin N,
        (gscRun isQuantized (maskMatrix S_obs) β γ σ_obs y l u eps_theta T hβ₀ hβ₁
          (xTEns k) (zEns k)).1 =
        (gscRun isQuantized (maskMatrix S_obs) β γ σ_obs y l u eps_theta T hβ₀ hβ₁
          (xTEns k) (zEns k)).2) := by
  intro V C_vor
  have hPart_vor :
      IsClusterPartition (unobsPixels S_obs) (Finset.univ : Finset (Fin Q)) C_vor :=
    isClusterPartition_voronoiCluster (fun _ _ ↦ Finset.mem_univ _)
  have hmask := maskMatrix_updateObservedSet hPart_vor V hC_vor
  refine ⟨uncertaintyFeature_lloydStep_wcss_le hI hJ (unobsPixels S_obs) hUnobs V hK assign μ hvor,
    (activeSelectedBatch_inter_cluster_and_naiveTop_clumping hPart_vor V hC_vor).1,
    card_activeSelectedBatch_eq hPart_vor V hC_vor,
    disjoint_activeSelectedBatch_of_isClusterPartition hPart_vor V hC_vor,
    card_updateObservedSet_eq hPart_vor V hC_vor,
    hmask.1, hmask.2,
    fun p ↦ uncertaintyMap_nonneg hN _ p,
    fun k ↦ gscRun_fst_eq_snd isQuantized (maskMatrix S_obs) β γ σ_obs y l u eps_theta T hT
      hβ₀ hβ₁ (xTEns k) (zEns k)⟩

end Papers.arxiv_2512_20108
