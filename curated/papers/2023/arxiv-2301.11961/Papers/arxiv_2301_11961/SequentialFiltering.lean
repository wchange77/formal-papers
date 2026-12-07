module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuming Chen, Daniel Sanz-Alonso, Rebecca
   Willett, "Reduced-order autodifferentiable ensemble Kalman filters", arXiv:2301.11961,
   https://arxiv.org/abs/2301.11961, DOI: https://doi.org/10.1088/1361-6420/acff14. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Filtering.InnovationLikelihood
public import Papers.arxiv_2301_11961.StateSpaceModels

import PaperLib.Probability.Distributions.GaussianSum
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Gaussian.Sum

/-!
# Sequential Bayesian Filtering, Marginal Log-Likelihoods, and Gaussian Convolutions

Formalizes sequential Bayesian prediction-analysis density recursions, normalizing-constant
decomposition of the marginal observation log-likelihood, multivariate Gaussian
observation-likelihood pushforward and convolution identities ($C \succeq 0, R \succ 0$), and an
intended-domain reduced-order witness from Chen, Sanz-Alonso, and Willett, *Reduced-Order
Autodifferentiable Ensemble Kalman Filters* (`arXiv:2301.11961`, Sections 3.1–3.2).

## Main declarations

- `Papers.arxiv_2301_11961.bayesForecastDensity`,
  `Papers.arxiv_2301_11961.bayesMarginalLikelihood`,
  `Papers.arxiv_2301_11961.bayesAnalysisDensity`,
  `Papers.arxiv_2301_11961.seqFilterDensity`, `Papers.arxiv_2301_11961.seqForecastDensity`,
  `Papers.arxiv_2301_11961.seqNormalizingConst`,
  `Papers.arxiv_2301_11961.seqUnnormalizedFilterDensity`,
  `Papers.arxiv_2301_11961.ssmJointMarginalObsDensity`,
  `Papers.arxiv_2301_11961.log_ssmJointMarginalObsDensity_eq_sum`.
- `Papers.arxiv_2301_11961.integral_multivariateGaussianPDFReal_comp_eq_map`,
  `Papers.arxiv_2301_11961.integral_multivariateGaussianPDFReal_multivariateGaussian`,
  `Papers.arxiv_2301_11961.integral_multivariateGaussianPDFReal_mul_eq`,
  `Papers.arxiv_2301_11961.log_multivariateGaussianPDFReal_eq_gaussianInnovLogLikelihoodStep`,
  `Papers.arxiv_2301_11961.exists_reducedOrderSSM_filtering_and_realization_witness`.

## Source correspondence

Labels refer to `ROAD-EnKF.tex`:
- `\label{ssec:filtering}`: `\label{eq:forecast}`, `\label{eq:likecharacterization}`.
- `\label{ssec:enkf_loglike}`: `\label{eq:forecastdist}`, `\label{eq:EnKF_loglike}`.

## Formalization Notes

None.
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped ENNReal MatrixOrder RealInnerProductSpace

namespace Papers.arxiv_2301_11961

/-! ### Sequential Bayesian filtering and exact marginal log-likelihood decomposition -/

section SequentialBayesianFiltering

private lemma continuous_multivariateGaussianPDFReal_pair {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : Matrix ι ι ℝ) :
    Continuous (fun p : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦
      multivariateGaussianPDFReal p.1 S p.2) := by
  have hlin : Continuous S⁻¹.toEuclideanLin.toContinuousLinearMap :=
    S⁻¹.toEuclideanLin.toContinuousLinearMap.continuous
  have hdiff : Continuous (fun p : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦ p.2 - p.1) :=
    continuous_snd.sub continuous_fst
  have hexp : Continuous (fun p : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦
      Real.exp (-⟪p.2 - p.1, S⁻¹.toEuclideanLin (p.2 - p.1)⟫ / 2)) :=
    Real.continuous_exp.comp ((hdiff.inner (hlin.comp hdiff)).neg.div_const 2)
  have hfun : (fun p : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦
      multivariateGaussianPDFReal p.1 S p.2) =
      fun p ↦ (2 * Real.pi) ^ (-(Fintype.card ι : ℝ) / 2) * S.det ^ (-(1 : ℝ) / 2) *
        Real.exp (-⟪p.2 - p.1, S⁻¹.toEuclideanLin (p.2 - p.1)⟫ / 2) :=
    funext fun p ↦ congr_fun (multivariateGaussianPDFReal_def p.1 S) p.2
  rw [hfun]; exact continuous_const.mul hexp

private lemma multivariateGaussianPDFReal_le_const {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S : Matrix ι ι ℝ} (hS : S.PosDef) (m x : EuclideanSpace ℝ ι) :
    multivariateGaussianPDFReal m S x ≤
      (2 * Real.pi) ^ (-(Fintype.card ι : ℝ) / 2) * S.det ^ (-(1 : ℝ) / 2) := by
  rw [congr_fun (multivariateGaussianPDFReal_def m S) x]
  have happly : (S⁻¹.toEuclideanLin (x - m)).ofLp = S⁻¹ *ᵥ (x - m).ofLp := by
    simpa only [Matrix.toLin'_apply] using Matrix.ofLp_toLpLin (p := 2) (q := 2) S⁻¹ (x - m)
  have hquad_eq : ⟪x - m, S⁻¹.toEuclideanLin (x - m)⟫ = (x - m).ofLp ⬝ᵥ (S⁻¹ *ᵥ (x - m).ofLp) := by
    rw [PiLp.inner_apply, happly, dotProduct]
    exact Finset.sum_congr rfl fun i _ ↦ by simp [mul_comm]
  have hquad_nn : 0 ≤ ⟪x - m, S⁻¹.toEuclideanLin (x - m)⟫ := by
    rw [hquad_eq]; simpa using hS.inv.posSemidef.dotProduct_mulVec_nonneg (x - m).ofLp
  have hexp_le : Real.exp (-⟪x - m, S⁻¹.toEuclideanLin (x - m)⟫ / 2) ≤ 1 := by
    rw [Real.exp_le_one_iff]; linarith
  exact mul_le_of_le_one_right
    (mul_nonneg (Real.rpow_nonneg (by positivity) _) (Real.rpow_nonneg hS.det_pos.le _)) hexp_le

private lemma integrable_and_integral_multivariateGaussianPDFReal {ι : Type*} [Fintype ι]
    [DecidableEq ι] {S : Matrix ι ι ℝ} (hS : S.PosDef) (m : EuclideanSpace ℝ ι) :
    Integrable (multivariateGaussianPDFReal m S) volume ∧
      ∫ x, multivariateGaussianPDFReal m S x ∂volume = 1 := by
  have huniv : ∫⁻ x, multivariateGaussianPDF m S x ∂volume = 1 := by
    rw [← Measure.restrict_univ (μ := volume), ← withDensity_apply _ MeasurableSet.univ,
      ← multivariateGaussian_eq_withDensity hS m]; exact measure_univ
  have hmeas := measurable_multivariateGaussianPDFReal m S
  have hnn := multivariateGaussianPDFReal_nonneg m S
  have hlint : ∫⁻ x, ENNReal.ofReal (multivariateGaussianPDFReal m S x) ∂volume = 1 := by
    simpa only [multivariateGaussianPDF_def] using huniv
  refine ⟨⟨hmeas.aestronglyMeasurable, ?_⟩, ?_⟩
  · have heq : ∀ x, ‖multivariateGaussianPDFReal m S x‖ₑ =
        ENNReal.ofReal (multivariateGaussianPDFReal m S x) := fun x ↦ Real.eNorm_eq_ofReal (hnn x)
    simp_rw [HasFiniteIntegral, heq, hlint]; exact ENNReal.one_lt_top
  · rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall hnn)
      hmeas.aestronglyMeasurable, hlint, ENNReal.toReal_one]

private lemma gaussianKernelPushforward_props {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq β] {f : EuclideanSpace ℝ α → EuclideanSpace ℝ β} {C : Matrix β β ℝ}
    {p : EuclideanSpace ℝ α → ℝ} (hC : C.PosDef) (hf : Measurable f)
    (hp_nonneg : ∀ u, 0 ≤ p u) (hp_int : Integrable p volume) (hp_one : ∫ u, p u ∂volume = 1) :
    let q : EuclideanSpace ℝ β → ℝ :=
      fun x ↦ ∫ u, multivariateGaussianPDFReal (f u) C x * p u ∂volume
    (∀ x, 0 ≤ q x) ∧ Integrable q volume ∧ ∫ x, q x ∂volume = 1 := by
  intro q
  have hnn : ∀ x, 0 ≤ q x := fun x ↦
    integral_nonneg fun u ↦ mul_nonneg (multivariateGaussianPDFReal_nonneg (f u) C x) (hp_nonneg u)
  let F : EuclideanSpace ℝ β × EuclideanSpace ℝ α → ℝ :=
    fun r ↦ multivariateGaussianPDFReal (f r.2) C r.1 * p r.2
  have hKm : Measurable (fun r : EuclideanSpace ℝ β × EuclideanSpace ℝ α ↦
      multivariateGaussianPDFReal (f r.2) C r.1) :=
    (continuous_multivariateGaussianPDFReal_pair C).measurable.comp
      ((hf.comp measurable_snd).prodMk measurable_fst)
  have hFm : AEStronglyMeasurable F (volume.prod volume) :=
    hKm.aestronglyMeasurable.mul hp_int.aestronglyMeasurable.comp_snd
  have hProdInt : Integrable F (volume.prod volume) := by
    rw [integrable_prod_iff' hFm]
    refine ⟨Filter.Eventually.of_forall fun u ↦
      (integrable_and_integral_multivariateGaussianPDFReal hC (f u)).1.mul_const (p u), ?_⟩
    have hnorm_eq : (fun u ↦ ∫ x, ‖F (x, u)‖ ∂volume) = p := funext fun u ↦ by
      have hpt : (fun x ↦ ‖F (x, u)‖) = fun x ↦ multivariateGaussianPDFReal (f u) C x * p u :=
        funext fun x ↦ Real.norm_of_nonneg
          (mul_nonneg (multivariateGaussianPDFReal_nonneg (f u) C x) (hp_nonneg u))
      rw [hpt, integral_mul_const,
        (integrable_and_integral_multivariateGaussianPDFReal hC (f u)).2, one_mul]
    rwa [hnorm_eq]
  refine ⟨hnn, hProdInt.integral_prod_left, ?_⟩
  change ∫ x, (∫ u, F (x, u) ∂volume) ∂volume = 1
  rw [integral_integral_swap hProdInt]
  have hinner : (fun u ↦ ∫ x, F (x, u) ∂volume) = p := funext fun u ↦ by
    simp only [F, integral_mul_const,
      (integrable_and_integral_multivariateGaussianPDFReal hC (f u)).2, one_mul]
  rw [hinner, hp_one]

section OneStepForecast
variable {dz : Type*} [Fintype dz] [DecidableEq dz]

/-- Bayesian prediction-step forecast density
$p_\theta(z_t \mid y_{1:t-1}) = \int \mathcal{N}(z_t; G(z_{t-1}), S)\,p_{\mathrm{prev}}(z_{t-1})
\,\mathrm{d}z_{t-1}$. -/
noncomputable def bayesForecastDensity (G : EuclideanSpace ℝ dz → EuclideanSpace ℝ dz)
    (S : Matrix dz dz ℝ) (pPrev : EuclideanSpace ℝ dz → ℝ) (z : EuclideanSpace ℝ dz) : ℝ :=
  ∫ zPrev, multivariateGaussianPDFReal (G zPrev) S z * pPrev zPrev ∂volume
lemma bayesForecastDensity_def (G : EuclideanSpace ℝ dz → EuclideanSpace ℝ dz)
    (S : Matrix dz dz ℝ) (pPrev : EuclideanSpace ℝ dz → ℝ) :
    bayesForecastDensity G S pPrev =
      fun z ↦ ∫ zPrev, multivariateGaussianPDFReal (G zPrev) S z * pPrev zPrev ∂volume := rfl
@[simp, grind =] lemma bayesForecastDensity_apply (G : EuclideanSpace ℝ dz → EuclideanSpace ℝ dz)
    (S : Matrix dz dz ℝ) (pPrev : EuclideanSpace ℝ dz → ℝ) (z : EuclideanSpace ℝ dz) :
    bayesForecastDensity G S pPrev z =
      ∫ zPrev, multivariateGaussianPDFReal (G zPrev) S z * pPrev zPrev ∂volume := rfl

/-- Pointwise nonnegativity of `bayesForecastDensity` for nonnegative `pPrev`. -/
theorem bayesForecastDensity_nonneg (G : EuclideanSpace ℝ dz → EuclideanSpace ℝ dz)
    (S : Matrix dz dz ℝ) {pPrev : EuclideanSpace ℝ dz → ℝ} (hp : ∀ z, 0 ≤ pPrev z)
    (z : EuclideanSpace ℝ dz) : 0 ≤ bayesForecastDensity G S pPrev z :=
  integral_nonneg fun zPrev ↦ mul_nonneg (multivariateGaussianPDFReal_nonneg (G zPrev) S z)
    (hp zPrev)

/-- Integrability of `bayesForecastDensity G S pPrev` for $S \succ 0$ and normalized `pPrev`. -/
theorem integrable_bayesForecastDensity {G : EuclideanSpace ℝ dz → EuclideanSpace ℝ dz}
    {S : Matrix dz dz ℝ} {pPrev : EuclideanSpace ℝ dz → ℝ} (hS : S.PosDef) (hG : Measurable G)
    (hp_nonneg : ∀ z, 0 ≤ pPrev z) (hp_int : Integrable pPrev volume)
    (hp_one : ∫ z, pPrev z ∂volume = 1) : Integrable (bayesForecastDensity G S pPrev) volume :=
  (gaussianKernelPushforward_props hS hG hp_nonneg hp_int hp_one).2.1

/-- Mass conservation $\int p_\theta(z_t \mid y_{1:t-1})\,\mathrm{d}z_t = 1$ of
`bayesForecastDensity` when $S \succ 0$, `G` is measurable, and `pPrev` integrates to `1`. -/
theorem integral_bayesForecastDensity_eq_one {G : EuclideanSpace ℝ dz → EuclideanSpace ℝ dz}
    {S : Matrix dz dz ℝ} {pPrev : EuclideanSpace ℝ dz → ℝ} (hS : S.PosDef) (hG : Measurable G)
    (hp_nonneg : ∀ z, 0 ≤ pPrev z) (hp_int : Integrable pPrev volume)
    (hp_one : ∫ z, pPrev z ∂volume = 1) : ∫ z, bayesForecastDensity G S pPrev z ∂volume = 1 :=
  (gaussianKernelPushforward_props hS hG hp_nonneg hp_int hp_one).2.2
end OneStepForecast

section OneStepObsProperties
variable {dz dy : Type*} [Fintype dz] [Fintype dy] [DecidableEq dy]

/-- Bayesian marginal observation likelihood (normalizing constant)
$\mathcal{E}_t(\theta) = \int \mathcal{N}(y; \mathcal{H}(z), R)\,p_{\mathrm{pred}}(z)\,\mathrm{d}z$.
-/
noncomputable def bayesMarginalLikelihood (obsOp : EuclideanSpace ℝ dz → EuclideanSpace ℝ dy)
    (R : Matrix dy dy ℝ) (y : EuclideanSpace ℝ dy) (pPred : EuclideanSpace ℝ dz → ℝ) : ℝ :=
  ∫ z, multivariateGaussianPDFReal (obsOp z) R y * pPred z ∂volume
lemma bayesMarginalLikelihood_def (obsOp : EuclideanSpace ℝ dz → EuclideanSpace ℝ dy)
    (R : Matrix dy dy ℝ) (y : EuclideanSpace ℝ dy) (pPred : EuclideanSpace ℝ dz → ℝ) :
    bayesMarginalLikelihood obsOp R y pPred =
      ∫ z, multivariateGaussianPDFReal (obsOp z) R y * pPred z ∂volume := rfl

/-- Bayesian analysis-step posterior density
$p_\theta(z_t \mid y_{1:t}) = \mathcal{E}_t(\theta)^{-1}\,\mathcal{N}(y; \mathcal{H}(z), R)\,
p_{\mathrm{pred}}(z)$. -/
noncomputable def bayesAnalysisDensity (obsOp : EuclideanSpace ℝ dz → EuclideanSpace ℝ dy)
    (R : Matrix dy dy ℝ) (y : EuclideanSpace ℝ dy)
    (pPred : EuclideanSpace ℝ dz → ℝ) (z : EuclideanSpace ℝ dz) : ℝ :=
  (bayesMarginalLikelihood obsOp R y pPred)⁻¹ *
    (multivariateGaussianPDFReal (obsOp z) R y * pPred z)
lemma bayesAnalysisDensity_def (obsOp : EuclideanSpace ℝ dz → EuclideanSpace ℝ dy)
    (R : Matrix dy dy ℝ) (y : EuclideanSpace ℝ dy) (pPred : EuclideanSpace ℝ dz → ℝ) :
    bayesAnalysisDensity obsOp R y pPred =
      fun z ↦ (bayesMarginalLikelihood obsOp R y pPred)⁻¹ *
        (multivariateGaussianPDFReal (obsOp z) R y * pPred z) := rfl
@[simp, grind =] lemma bayesAnalysisDensity_apply
    (obsOp : EuclideanSpace ℝ dz → EuclideanSpace ℝ dy) (R : Matrix dy dy ℝ)
    (y : EuclideanSpace ℝ dy) (pPred : EuclideanSpace ℝ dz → ℝ) (z : EuclideanSpace ℝ dz) :
    bayesAnalysisDensity obsOp R y pPred z =
      (bayesMarginalLikelihood obsOp R y pPred)⁻¹ *
        (multivariateGaussianPDFReal (obsOp z) R y * pPred z) := rfl

private lemma integrable_obsLikelihood_mul {obsOp : EuclideanSpace ℝ dz → EuclideanSpace ℝ dy}
    {R : Matrix dy dy ℝ} (hR : R.PosDef) (hObs : Measurable obsOp)
    (y : EuclideanSpace ℝ dy) {pPred : EuclideanSpace ℝ dz → ℝ} (hp_int : Integrable pPred volume) :
    Integrable (fun z ↦ multivariateGaussianPDFReal (obsOp z) R y * pPred z) volume := by
  have hKm : Measurable (fun z ↦ multivariateGaussianPDFReal (obsOp z) R y) :=
    (continuous_multivariateGaussianPDFReal_pair R).measurable.comp
      (hObs.prodMk measurable_const)
  let B := (2 * Real.pi) ^ (-(Fintype.card dy : ℝ) / 2) * R.det ^ (-(1 : ℝ) / 2)
  refine (hp_int.norm.const_mul B).mono'
    (hKm.aestronglyMeasurable.mul hp_int.aestronglyMeasurable)
    (Filter.Eventually.of_forall fun z ↦ ?_)
  rw [norm_mul, Real.norm_of_nonneg (multivariateGaussianPDFReal_nonneg (obsOp z) R y)]
  exact mul_le_mul_of_nonneg_right (multivariateGaussianPDFReal_le_const hR (obsOp z) y)
    (norm_nonneg _)

/-- Strict positivity $\mathcal{E}_t(\theta) > 0$ of `bayesMarginalLikelihood` for every `y` when
$R \succ 0$, `obsOp` is measurable, and `pPred` integrates to `1`. -/
theorem bayesMarginalLikelihood_pos {obsOp : EuclideanSpace ℝ dz → EuclideanSpace ℝ dy}
    {R : Matrix dy dy ℝ} (hR : R.PosDef) (hObs : Measurable obsOp)
    (y : EuclideanSpace ℝ dy) {pPred : EuclideanSpace ℝ dz → ℝ}
    (hp_nonneg : ∀ z, 0 ≤ pPred z) (hp_int : Integrable pPred volume)
    (hp_one : ∫ z, pPred z ∂volume = 1) :
    0 < bayesMarginalLikelihood obsOp R y pPred := by
  have hsupp_pos : 0 < volume (Function.support pPred) := by
    rw [← integral_pos_iff_support_of_nonneg hp_nonneg hp_int, hp_one]; exact zero_lt_one
  have hint := integrable_obsLikelihood_mul hR hObs y hp_int
  have hnn : 0 ≤ fun z ↦ multivariateGaussianPDFReal (obsOp z) R y * pPred z :=
    fun z ↦ mul_nonneg (multivariateGaussianPDFReal_nonneg (obsOp z) R y) (hp_nonneg z)
  rw [bayesMarginalLikelihood_def, integral_pos_iff_support_of_nonneg hnn hint]
  have hsupp_eq : Function.support (fun z ↦ multivariateGaussianPDFReal (obsOp z) R y * pPred z) =
      Function.support pPred := by
    ext z; simp [(multivariateGaussianPDFReal_pos hR.det_pos (obsOp z) y).ne']
  rwa [hsupp_eq]

/-- Pointwise nonnegativity of `bayesAnalysisDensity` for nonnegative `pPred`. -/
theorem bayesAnalysisDensity_nonneg (obsOp : EuclideanSpace ℝ dz → EuclideanSpace ℝ dy)
    (R : Matrix dy dy ℝ) (y : EuclideanSpace ℝ dy)
    {pPred : EuclideanSpace ℝ dz → ℝ} (hp : ∀ z, 0 ≤ pPred z) (z : EuclideanSpace ℝ dz) :
    0 ≤ bayesAnalysisDensity obsOp R y pPred z :=
  mul_nonneg (inv_nonneg.mpr (integral_nonneg fun w ↦
      mul_nonneg (multivariateGaussianPDFReal_nonneg (obsOp w) R y) (hp w)))
    (mul_nonneg (multivariateGaussianPDFReal_nonneg (obsOp z) R y) (hp z))

/-- Integrability of `bayesAnalysisDensity obsOp R y pPred` for $R \succ 0$ and integrable `pPred`.
-/
theorem integrable_bayesAnalysisDensity {obsOp : EuclideanSpace ℝ dz → EuclideanSpace ℝ dy}
    {R : Matrix dy dy ℝ} (hR : R.PosDef) (hObs : Measurable obsOp)
    (y : EuclideanSpace ℝ dy) {pPred : EuclideanSpace ℝ dz → ℝ} (hp_int : Integrable pPred volume) :
    Integrable (bayesAnalysisDensity obsOp R y pPred) volume :=
  (integrable_obsLikelihood_mul hR hObs y hp_int).const_mul _

/-- Normalization $\int p_\theta(z_t \mid y_{1:t})\,\mathrm{d}z_t = 1$ of `bayesAnalysisDensity`. -/
theorem integral_bayesAnalysisDensity_eq_one {obsOp : EuclideanSpace ℝ dz → EuclideanSpace ℝ dy}
    {R : Matrix dy dy ℝ} (hR : R.PosDef) (hObs : Measurable obsOp)
    (y : EuclideanSpace ℝ dy) {pPred : EuclideanSpace ℝ dz → ℝ}
    (hp_nonneg : ∀ z, 0 ≤ pPred z) (hp_int : Integrable pPred volume)
    (hp_one : ∫ z, pPred z ∂volume = 1) :
    ∫ z, bayesAnalysisDensity obsOp R y pPred z ∂volume = 1 := by
  have hpos := bayesMarginalLikelihood_pos hR hObs y hp_nonneg hp_int hp_one
  rw [bayesAnalysisDensity_def, integral_const_mul, ← bayesMarginalLikelihood_def,
    inv_mul_cancel₀ hpos.ne']

/-- Integrability of `y ↦ bayesMarginalLikelihood obsOp R y pPred` over observation space. -/
theorem integrable_bayesMarginalLikelihood {obsOp : EuclideanSpace ℝ dz → EuclideanSpace ℝ dy}
    {R : Matrix dy dy ℝ} {pPred : EuclideanSpace ℝ dz → ℝ} (hR : R.PosDef) (hObs : Measurable obsOp)
    (hp_nonneg : ∀ z, 0 ≤ pPred z) (hp_int : Integrable pPred volume)
    (hp_one : ∫ z, pPred z ∂volume = 1) :
    Integrable (fun y ↦ bayesMarginalLikelihood obsOp R y pPred) volume :=
  (gaussianKernelPushforward_props hR hObs hp_nonneg hp_int hp_one).2.1

/-- Normalization $\int \mathcal{E}_t(\theta)\,\mathrm{d}y_t = 1$ of the predictive observation
density `y ↦ bayesMarginalLikelihood obsOp R y pPred`. -/
theorem integral_bayesMarginalLikelihood_eq_one {obsOp : EuclideanSpace ℝ dz → EuclideanSpace ℝ dy}
    {R : Matrix dy dy ℝ} {pPred : EuclideanSpace ℝ dz → ℝ} (hR : R.PosDef) (hObs : Measurable obsOp)
    (hp_nonneg : ∀ z, 0 ≤ pPred z) (hp_int : Integrable pPred volume)
    (hp_one : ∫ z, pPred z ∂volume = 1) :
    ∫ y, bayesMarginalLikelihood obsOp R y pPred ∂volume = 1 :=
  (gaussianKernelPushforward_props hR hObs hp_nonneg hp_int hp_one).2.2
end OneStepObsProperties

section SequentialAPIAndTheorems
variable {dz du dy : Type*} [Fintype dz] [Fintype du] [Fintype dy]
  [DecidableEq dz] [DecidableEq du] [DecidableEq dy]

/-- Sequential Bayesian filtering posterior density $p_\theta(z_t \mid y_{1:t})$. -/
noncomputable def seqFilterDensity (M : ReducedOrderSSM dz du dy)
    (p₀ : EuclideanSpace ℝ dz → ℝ) (y : ℕ → EuclideanSpace ℝ dy) :
    ℕ → EuclideanSpace ℝ dz → ℝ
  | 0 => p₀
  | t + 1 => bayesAnalysisDensity (M.combinedObsOp (t + 1)) (M.R (t + 1)) (y (t + 1))
      (bayesForecastDensity M.G M.S (seqFilterDensity M p₀ y t))

/-- Sequential Bayesian predictive density $p_\theta(z_t \mid y_{1:t-1})$ (`p₀` at `t = 0`). -/
noncomputable def seqForecastDensity (M : ReducedOrderSSM dz du dy)
    (p₀ : EuclideanSpace ℝ dz → ℝ) (y : ℕ → EuclideanSpace ℝ dy) :
    ℕ → EuclideanSpace ℝ dz → ℝ
  | 0 => p₀ | t + 1 => bayesForecastDensity M.G M.S (seqFilterDensity M p₀ y t)

/-- Sequential normalizing constant $\mathcal{E}_t(\theta) = p_\theta(y_t \mid y_{1:t-1})$. -/
noncomputable def seqNormalizingConst (M : ReducedOrderSSM dz du dy)
    (p₀ : EuclideanSpace ℝ dz → ℝ) (y : ℕ → EuclideanSpace ℝ dy) (t : ℕ) : ℝ :=
  bayesMarginalLikelihood (M.combinedObsOp t) (M.R t) (y t) (seqForecastDensity M p₀ y t)

/-- Unnormalized sequential joint-marginal filter density $q_T(z_T) = p_\theta(z_T, y_{1:T})$. -/
noncomputable def seqUnnormalizedFilterDensity (M : ReducedOrderSSM dz du dy)
    (p₀ : EuclideanSpace ℝ dz → ℝ) (y : ℕ → EuclideanSpace ℝ dy) :
    ℕ → EuclideanSpace ℝ dz → ℝ
  | 0 => p₀
  | t + 1 => fun z ↦
    multivariateGaussianPDFReal (M.combinedObsOp (t + 1) z) (M.R (t + 1)) (y (t + 1)) *
      bayesForecastDensity M.G M.S (seqUnnormalizedFilterDensity M p₀ y t) z

/-- Joint marginal observation density $p_\theta(y_{1:T}) = \int q_T(z_T)\,\mathrm{d}z_T$. -/
noncomputable def ssmJointMarginalObsDensity (M : ReducedOrderSSM dz du dy)
    (p₀ : EuclideanSpace ℝ dz → ℝ) (T : ℕ) (y : ℕ → EuclideanSpace ℝ dy) : ℝ :=
  ∫ zT, seqUnnormalizedFilterDensity M p₀ y T zT ∂volume

@[simp, grind =] lemma seqFilterDensity_zero (M : ReducedOrderSSM dz du dy)
    (p₀ : EuclideanSpace ℝ dz → ℝ) (y : ℕ → EuclideanSpace ℝ dy) :
    seqFilterDensity M p₀ y 0 = p₀ := rfl
@[simp, grind =] lemma seqForecastDensity_zero (M : ReducedOrderSSM dz du dy)
    (p₀ : EuclideanSpace ℝ dz → ℝ) (y : ℕ → EuclideanSpace ℝ dy) :
    seqForecastDensity M p₀ y 0 = p₀ := rfl
@[simp, grind =] lemma seqForecastDensity_succ (M : ReducedOrderSSM dz du dy)
    (p₀ : EuclideanSpace ℝ dz → ℝ) (y : ℕ → EuclideanSpace ℝ dy) (t : ℕ) :
    seqForecastDensity M p₀ y (t + 1) =
      bayesForecastDensity M.G M.S (seqFilterDensity M p₀ y t) := rfl
lemma seqNormalizingConst_def (M : ReducedOrderSSM dz du dy) (p₀ : EuclideanSpace ℝ dz → ℝ)
    (y : ℕ → EuclideanSpace ℝ dy) (t : ℕ) : seqNormalizingConst M p₀ y t =
      bayesMarginalLikelihood (M.combinedObsOp t) (M.R t) (y t) (seqForecastDensity M p₀ y t) := rfl
@[simp, grind =] lemma seqFilterDensity_succ (M : ReducedOrderSSM dz du dy)
    (p₀ : EuclideanSpace ℝ dz → ℝ) (y : ℕ → EuclideanSpace ℝ dy) (t : ℕ) :
    seqFilterDensity M p₀ y (t + 1) =
      bayesAnalysisDensity (M.combinedObsOp (t + 1)) (M.R (t + 1)) (y (t + 1))
        (seqForecastDensity M p₀ y (t + 1)) := rfl
@[simp, grind =] lemma seqUnnormalizedFilterDensity_zero (M : ReducedOrderSSM dz du dy)
    (p₀ : EuclideanSpace ℝ dz → ℝ) (y : ℕ → EuclideanSpace ℝ dy) :
    seqUnnormalizedFilterDensity M p₀ y 0 = p₀ := rfl
@[simp, grind =] lemma seqUnnormalizedFilterDensity_succ (M : ReducedOrderSSM dz du dy)
    (p₀ : EuclideanSpace ℝ dz → ℝ) (y : ℕ → EuclideanSpace ℝ dy) (t : ℕ)
    (z : EuclideanSpace ℝ dz) : seqUnnormalizedFilterDensity M p₀ y (t + 1) z =
      multivariateGaussianPDFReal (M.combinedObsOp (t + 1) z) (M.R (t + 1)) (y (t + 1)) *
        bayesForecastDensity M.G M.S (seqUnnormalizedFilterDensity M p₀ y t) z := rfl
lemma ssmJointMarginalObsDensity_def (M : ReducedOrderSSM dz du dy)
    (p₀ : EuclideanSpace ℝ dz → ℝ) (T : ℕ) (y : ℕ → EuclideanSpace ℝ dy) :
    ssmJointMarginalObsDensity M p₀ T y =
      ∫ zT, seqUnnormalizedFilterDensity M p₀ y T zT ∂volume := rfl

private lemma seqFilterDensity_mass_props {M : ReducedOrderSSM dz du dy}
    {p₀ : EuclideanSpace ℝ dz → ℝ} {y : ℕ → EuclideanSpace ℝ dy} {T : ℕ}
    (hS : M.S.PosDef) (hR : ∀ t ∈ Finset.Icc 1 T, (M.R t).PosDef)
    (hG : Measurable M.G) (hD : Measurable M.D) (hp₀_nonneg : ∀ z, 0 ≤ p₀ z)
    (hp₀_int : Integrable p₀ volume) (hp₀_one : ∫ z, p₀ z ∂volume = 1) :
    (∀ z, 0 ≤ seqFilterDensity M p₀ y T z) ∧ Integrable (seqFilterDensity M p₀ y T) volume ∧
      ∫ z, seqFilterDensity M p₀ y T z ∂volume = 1 := by
  induction T with
  | zero => exact ⟨hp₀_nonneg, hp₀_int, hp₀_one⟩
  | succ t ih =>
    obtain ⟨hfn, hfi, hf1⟩ := ih fun s hs ↦ hR s (Finset.mem_Icc.mpr
      ⟨(Finset.mem_Icc.mp hs).1, Nat.le_succ_of_le (Finset.mem_Icc.mp hs).2⟩)
    have hRt1 := hR (t + 1) (Finset.mem_Icc.mpr ⟨Nat.succ_pos t, le_rfl⟩)
    have hObs : Measurable (M.combinedObsOp (t + 1)) :=
      (M.H (t + 1)).toEuclideanLin.toContinuousLinearMap.measurable.comp hD
    exact ⟨bayesAnalysisDensity_nonneg _ _ _ (bayesForecastDensity_nonneg M.G M.S hfn),
      integrable_bayesAnalysisDensity hRt1 hObs (y (t + 1))
        (integrable_bayesForecastDensity hS hG hfn hfi hf1),
      integral_bayesAnalysisDensity_eq_one hRt1 hObs (y (t + 1))
        (bayesForecastDensity_nonneg M.G M.S hfn)
        (integrable_bayesForecastDensity hS hG hfn hfi hf1)
        (integral_bayesForecastDensity_eq_one hS hG hfn hfi hf1)⟩

/-- At every step `t ≤ T`, `seqFilterDensity M p₀ y t` integrates to `1`. -/
theorem integral_seqFilterDensity_eq_one {M : ReducedOrderSSM dz du dy}
    {p₀ : EuclideanSpace ℝ dz → ℝ} {y : ℕ → EuclideanSpace ℝ dy} {T t : ℕ} (ht : t ≤ T)
    (hS : M.S.PosDef) (hR : ∀ s ∈ Finset.Icc 1 T, (M.R s).PosDef)
    (hG : Measurable M.G) (hD : Measurable M.D) (hp₀_nonneg : ∀ z, 0 ≤ p₀ z)
    (hp₀_int : Integrable p₀ volume) (hp₀_one : ∫ z, p₀ z ∂volume = 1) :
    ∫ z, seqFilterDensity M p₀ y t z ∂volume = 1 :=
  (seqFilterDensity_mass_props hS
    (fun s hs ↦ hR s (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hs).1,
      Nat.le_trans (Finset.mem_Icc.mp hs).2 ht⟩))
    hG hD hp₀_nonneg hp₀_int hp₀_one).2.2

/-- Every sequential normalizing constant $\mathcal{E}_t(\theta)$ for `1 ≤ t ≤ T` is positive. -/
theorem seqNormalizingConst_pos {M : ReducedOrderSSM dz du dy}
    {p₀ : EuclideanSpace ℝ dz → ℝ} {y : ℕ → EuclideanSpace ℝ dy} {T t : ℕ}
    (ht : t ∈ Finset.Icc 1 T) (hS : M.S.PosDef) (hR : ∀ s ∈ Finset.Icc 1 T, (M.R s).PosDef)
    (hG : Measurable M.G) (hD : Measurable M.D) (hp₀_nonneg : ∀ z, 0 ≤ p₀ z)
    (hp₀_int : Integrable p₀ volume) (hp₀_one : ∫ z, p₀ z ∂volume = 1) :
    0 < seqNormalizingConst M p₀ y t := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt (Finset.mem_Icc.mp ht).1)
  have hkT : k ≤ T := Nat.le_of_succ_le (Finset.mem_Icc.mp ht).2
  obtain ⟨hfn, hfi, hf1⟩ := seqFilterDensity_mass_props (y := y) hS
    (fun s hs ↦ hR s (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hs).1,
      Nat.le_trans (Finset.mem_Icc.mp hs).2 hkT⟩))
    hG hD hp₀_nonneg hp₀_int hp₀_one
  exact bayesMarginalLikelihood_pos (hR (k + 1) ht)
    ((M.H (k + 1)).toEuclideanLin.toContinuousLinearMap.measurable.comp hD)
    (y (k + 1)) (bayesForecastDensity_nonneg M.G M.S hfn)
    (integrable_bayesForecastDensity hS hG hfn hfi hf1)
    (integral_bayesForecastDensity_eq_one hS hG hfn hfi hf1)

/-- Factorization of `seqUnnormalizedFilterDensity` as $\bigl(\prod_{t=1}^T \mathcal{E}_t(\theta)
\bigr) \cdot p_\theta(z_T \mid y_{1:T})$. -/
theorem seqUnnormalizedFilterDensity_eq_prod_mul {M : ReducedOrderSSM dz du dy}
    {p₀ : EuclideanSpace ℝ dz → ℝ} {y : ℕ → EuclideanSpace ℝ dy} {T : ℕ}
    (hS : M.S.PosDef) (hR : ∀ t ∈ Finset.Icc 1 T, (M.R t).PosDef)
    (hG : Measurable M.G) (hD : Measurable M.D) (hp₀_nonneg : ∀ z, 0 ≤ p₀ z)
    (hp₀_int : Integrable p₀ volume) (hp₀_one : ∫ z, p₀ z ∂volume = 1)
    (z : EuclideanSpace ℝ dz) : seqUnnormalizedFilterDensity M p₀ y T z =
      (∏ t ∈ Finset.Icc 1 T, seqNormalizingConst M p₀ y t) * seqFilterDensity M p₀ y T z := by
  induction T generalizing z with
  | zero => simp
  | succ t ih =>
    have hih : seqUnnormalizedFilterDensity M p₀ y t =
        fun w ↦ (∏ s ∈ Finset.Icc 1 t, seqNormalizingConst M p₀ y s) *
          seqFilterDensity M p₀ y t w :=
      funext (ih fun s hs ↦ hR s (Finset.mem_Icc.mpr
        ⟨(Finset.mem_Icc.mp hs).1, Nat.le_succ_of_le (Finset.mem_Icc.mp hs).2⟩))
    have hbf : bayesForecastDensity M.G M.S (seqUnnormalizedFilterDensity M p₀ y t) z =
        (∏ s ∈ Finset.Icc 1 t, seqNormalizingConst M p₀ y s) *
          seqForecastDensity M p₀ y (t + 1) z := by
      rw [hih, bayesForecastDensity_apply, seqForecastDensity_succ, bayesForecastDensity_apply]
      have hpull : (fun zPrev ↦ multivariateGaussianPDFReal (M.G zPrev) M.S z *
          ((∏ s ∈ Finset.Icc 1 t, seqNormalizingConst M p₀ y s) *
            seqFilterDensity M p₀ y t zPrev)) =
          fun zPrev ↦ (∏ s ∈ Finset.Icc 1 t, seqNormalizingConst M p₀ y s) *
            (multivariateGaussianPDFReal (M.G zPrev) M.S z *
              seqFilterDensity M p₀ y t zPrev) := funext fun _ ↦ by ring
      rw [hpull, integral_const_mul]
    have hEpos := seqNormalizingConst_pos (y := y)
      (Finset.mem_Icc.mpr ⟨Nat.succ_pos t, le_rfl⟩) hS hR hG hD hp₀_nonneg hp₀_int hp₀_one
    rw [seqUnnormalizedFilterDensity_succ, hbf, Finset.prod_Icc_succ_top (Nat.le_add_left 1 t),
      seqFilterDensity_succ, bayesAnalysisDensity_apply, ← seqNormalizingConst_def]
    calc
      multivariateGaussianPDFReal (M.combinedObsOp (t + 1) z) (M.R (t + 1)) (y (t + 1)) *
          ((∏ s ∈ Finset.Icc 1 t, seqNormalizingConst M p₀ y s) *
            seqForecastDensity M p₀ y (t + 1) z)
        = (∏ s ∈ Finset.Icc 1 t, seqNormalizingConst M p₀ y s) *
            (seqNormalizingConst M p₀ y (t + 1) * ((seqNormalizingConst M p₀ y (t + 1))⁻¹ *
              (multivariateGaussianPDFReal (M.combinedObsOp (t + 1) z) (M.R (t + 1)) (y (t + 1)) *
                seqForecastDensity M p₀ y (t + 1) z))) := by
          rw [mul_inv_cancel_left₀ hEpos.ne']; ring
      _ = ((∏ s ∈ Finset.Icc 1 t, seqNormalizingConst M p₀ y s) *
            seqNormalizingConst M p₀ y (t + 1)) *
            ((seqNormalizingConst M p₀ y (t + 1))⁻¹ *
              (multivariateGaussianPDFReal (M.combinedObsOp (t + 1) z) (M.R (t + 1)) (y (t + 1)) *
                seqForecastDensity M p₀ y (t + 1) z)) := by ring

/-- Exact product formula $p_\theta(y_{1:T}) = \prod_{t=1}^T \mathcal{E}_t(\theta)$ for the joint
marginal observation density. -/
theorem ssmJointMarginalObsDensity_eq_prod {M : ReducedOrderSSM dz du dy}
    {p₀ : EuclideanSpace ℝ dz → ℝ} {y : ℕ → EuclideanSpace ℝ dy} {T : ℕ}
    (hS : M.S.PosDef) (hR : ∀ t ∈ Finset.Icc 1 T, (M.R t).PosDef)
    (hG : Measurable M.G) (hD : Measurable M.D) (hp₀_nonneg : ∀ z, 0 ≤ p₀ z)
    (hp₀_int : Integrable p₀ volume) (hp₀_one : ∫ z, p₀ z ∂volume = 1) :
    ssmJointMarginalObsDensity M p₀ T y = ∏ t ∈ Finset.Icc 1 T, seqNormalizingConst M p₀ y t := by
  rw [ssmJointMarginalObsDensity_def]
  have hpt := seqUnnormalizedFilterDensity_eq_prod_mul (y := y) hS hR hG hD hp₀_nonneg hp₀_int
    hp₀_one
  simp_rw [hpt, integral_const_mul,
    integral_seqFilterDensity_eq_one le_rfl hS hR hG hD hp₀_nonneg hp₀_int hp₀_one, mul_one]

/-- Strict positivity $p_\theta(y_{1:T}) > 0$ of `ssmJointMarginalObsDensity`. -/
theorem ssmJointMarginalObsDensity_pos {M : ReducedOrderSSM dz du dy}
    {p₀ : EuclideanSpace ℝ dz → ℝ} {y : ℕ → EuclideanSpace ℝ dy} {T : ℕ}
    (hS : M.S.PosDef) (hR : ∀ t ∈ Finset.Icc 1 T, (M.R t).PosDef)
    (hG : Measurable M.G) (hD : Measurable M.D) (hp₀_nonneg : ∀ z, 0 ≤ p₀ z)
    (hp₀_int : Integrable p₀ volume) (hp₀_one : ∫ z, p₀ z ∂volume = 1) :
    0 < ssmJointMarginalObsDensity M p₀ T y := by
  rw [ssmJointMarginalObsDensity_eq_prod hS hR hG hD hp₀_nonneg hp₀_int hp₀_one]
  exact Finset.prod_pos fun t ht ↦
    seqNormalizingConst_pos ht hS hR hG hD hp₀_nonneg hp₀_int hp₀_one

/-- Exact sequential filtering log-likelihood identity
$\mathcal{L}(\theta) = \log p_\theta(y_{1:T}) = \sum_{t=1}^T \log \mathcal{E}_t(\theta)$. -/
theorem log_ssmJointMarginalObsDensity_eq_sum {M : ReducedOrderSSM dz du dy}
    {p₀ : EuclideanSpace ℝ dz → ℝ} {y : ℕ → EuclideanSpace ℝ dy} {T : ℕ}
    (hS : M.S.PosDef) (hR : ∀ t ∈ Finset.Icc 1 T, (M.R t).PosDef)
    (hG : Measurable M.G) (hD : Measurable M.D) (hp₀_nonneg : ∀ z, 0 ≤ p₀ z)
    (hp₀_int : Integrable p₀ volume) (hp₀_one : ∫ z, p₀ z ∂volume = 1) :
    Real.log (ssmJointMarginalObsDensity M p₀ T y) =
      ∑ t ∈ Finset.Icc 1 T, Real.log (seqNormalizingConst M p₀ y t) := by
  rw [ssmJointMarginalObsDensity_eq_prod hS hR hG hD hp₀_nonneg hp₀_int hp₀_one]
  exact Real.log_prod fun t ht ↦
    (seqNormalizingConst_pos ht hS hR hG hD hp₀_nonneg hp₀_int hp₀_one).ne'
end SequentialAPIAndTheorems

end SequentialBayesianFiltering

/-! ### Pushforward change of variables and multivariate Gaussian convolution density -/

section GaussianPushforwardAndConvolution
variable {dy : Type*} [Fintype dy] [DecidableEq dy]

/-- Change-of-variables pushforward identity for integrating the observation Gaussian likelihood
against any measure `μ` along an `AEMeasurable` observation operator `h`. -/
theorem integral_multivariateGaussianPDFReal_comp_eq_map {dz : Type*}
    (μ : Measure (EuclideanSpace ℝ dz)) {h : EuclideanSpace ℝ dz → EuclideanSpace ℝ dy}
    (hh : AEMeasurable h μ) (R : Matrix dy dy ℝ) (y : EuclideanSpace ℝ dy) :
    ∫ z, multivariateGaussianPDFReal (h z) R y ∂μ =
      ∫ w, multivariateGaussianPDFReal w R y ∂(μ.map h) := by
  have hcont : Continuous (fun w : EuclideanSpace ℝ dy ↦ multivariateGaussianPDFReal w R y) :=
    (continuous_multivariateGaussianPDFReal_pair R).comp (continuous_id.prodMk continuous_const)
  exact (integral_map hh hcont.measurable.aestronglyMeasurable).symm

/-- Pushforward representation of `bayesMarginalLikelihood` as an integral over
`(volume.withDensity (ENNReal.ofReal ∘ pPred)).map h`. -/
theorem bayesMarginalLikelihood_eq_integral_map_withDensity {dz : Type*} [Fintype dz]
    {h : EuclideanSpace ℝ dz → EuclideanSpace ℝ dy} (hh : Measurable h)
    (R : Matrix dy dy ℝ) (y : EuclideanSpace ℝ dy)
    {pPred : EuclideanSpace ℝ dz → ℝ} (hp_nonneg : ∀ z, 0 ≤ pPred z)
    (hp_meas : AEMeasurable pPred volume) :
    bayesMarginalLikelihood h R y pPred =
      ∫ w, multivariateGaussianPDFReal w R y ∂
        ((volume.withDensity fun z ↦ ENNReal.ofReal (pPred z)).map h) := by
  rw [← integral_multivariateGaussianPDFReal_comp_eq_map _ hh.aemeasurable R y,
    integral_withDensity_eq_integral_toReal_smul₀ hp_meas.ennreal_ofReal
      (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top),
    bayesMarginalLikelihood_def]
  refine integral_congr_ae (Filter.Eventually.of_forall fun z ↦ ?_)
  simp only [ENNReal.toReal_ofReal (hp_nonneg z), smul_eq_mul, mul_comm]

private lemma multivariateGaussianPDFReal_zero_sub (R : Matrix dy dy ℝ)
    (w y : EuclideanSpace ℝ dy) :
    multivariateGaussianPDFReal 0 R (y - w) = multivariateGaussianPDFReal w R y := by
  rw [congr_fun (multivariateGaussianPDFReal_def 0 R) (y - w),
    congr_fun (multivariateGaussianPDFReal_def w R) y, sub_zero]

/-- **Multivariate Gaussian Convolution Density Theorem**: integrating $\mathcal{N}(y; w, R)$ with
$R \succ 0$ against $\mathcal{N}(m, C)$ with **positive-semidefinite** (possibly rank-deficient)
covariance $C \succeq 0$ yields $\mathcal{N}(y; m, C + R)$. -/
theorem integral_multivariateGaussianPDFReal_multivariateGaussian (m y : EuclideanSpace ℝ dy)
    {C R : Matrix dy dy ℝ} (hC : C.PosSemidef) (hR : R.PosDef) :
    ∫ w, multivariateGaussianPDFReal w R y ∂(multivariateGaussian m C) =
      multivariateGaussianPDFReal m (C + R) y := by
  let μ : Measure (EuclideanSpace ℝ dy) := multivariateGaussian m C
  let ν : Measure (EuclideanSpace ℝ dy) := multivariateGaussian 0 R
  have hCR : (C + R).PosDef := add_comm C R ▸ hR.add_posSemidef hC
  let B : ℝ := (2 * Real.pi) ^ (-(Fintype.card dy : ℝ) / 2) * R.det ^ (-(1 : ℝ) / 2)
  have hF_cont := continuous_multivariateGaussianPDFReal_pair R
  have hint_w : ∀ y' : EuclideanSpace ℝ dy,
      Integrable (fun w ↦ multivariateGaussianPDFReal w R y') μ := fun y' ↦ by
    refine (integrable_const B).mono'
      (hF_cont.measurable.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun w ↦ ?_)
    rw [Real.norm_of_nonneg (multivariateGaussianPDFReal_nonneg w R y')]
    exact multivariateGaussianPDFReal_le_const hR w y'
  let p : EuclideanSpace ℝ dy → ℝ := fun y' ↦ ∫ w, multivariateGaussianPDFReal w R y' ∂μ
  have hp_cont : Continuous p := by
    refine continuous_of_dominated (fun y' ↦ (hint_w y').aestronglyMeasurable)
      (fun y' ↦ Filter.Eventually.of_forall fun w ↦ ?_) (integrable_const B)
      (Filter.Eventually.of_forall fun w ↦ hF_cont.comp (continuous_const.prodMk continuous_id))
    rw [Real.norm_of_nonneg (multivariateGaussianPDFReal_nonneg w R y')]
    exact multivariateGaussianPDFReal_le_const hR w y'
  have hp_nn : 0 ≤ p := fun y' ↦ integral_nonneg fun w ↦ multivariateGaussianPDFReal_nonneg w R y'
  have hq_cont : Continuous (multivariateGaussianPDFReal m (C + R)) :=
    (continuous_multivariateGaussianPDFReal_pair (C + R)).comp
      (continuous_const.prodMk continuous_id)
  have hq_nn := multivariateGaussianPDFReal_nonneg m (C + R)
  have hconv_left : μ ∗ ν = volume.withDensity (fun y' ↦ ENNReal.ofReal (p y')) := by
    ext s hs
    rw [← lintegral_indicator_one hs, Measure.lintegral_conv (measurable_one.indicator hs),
      withDensity_apply _ hs]
    have hshift : ∀ w : EuclideanSpace ℝ dy,
        (∫⁻ u, s.indicator 1 (w + u) ∂ν) =
          ∫⁻ y' in s, ENNReal.ofReal (multivariateGaussianPDFReal w R y') ∂volume := fun w ↦ by
      have hν_map : ν.map (fun u ↦ w + u) =
          volume.withDensity (fun y' ↦ ENNReal.ofReal (multivariateGaussianPDFReal w R y')) := by
        rw [show ν = volume.withDensity (multivariateGaussianPDF 0 R) from
          multivariateGaussian_eq_withDensity hR 0,
          ← MeasurableEquiv.coe_addLeft w, MeasurableEquiv.map_withDensity]
        simp only [MeasurableEquiv.coe_addLeft, MeasurableEquiv.symm_addLeft,
          map_add_left_eq_self, neg_add_eq_sub, multivariateGaussianPDF_def,
          multivariateGaussianPDFReal_zero_sub]
      rw [← lintegral_map (measurable_one.indicator hs) (measurable_const_add w), hν_map,
        lintegral_indicator_one hs, withDensity_apply _ hs]
    simp_rw [hshift]
    rw [lintegral_lintegral_swap hF_cont.measurable.ennreal_ofReal.aemeasurable]
    exact lintegral_congr fun y' ↦ (ofReal_integral_eq_lintegral_ofReal (hint_w y')
      (Filter.Eventually.of_forall fun w ↦ multivariateGaussianPDFReal_nonneg w R y')).symm
  have hconv_right : μ ∗ ν =
      volume.withDensity (fun y' ↦ ENNReal.ofReal (multivariateGaussianPDFReal m (C + R) y')) := by
    rw [show μ ∗ ν = multivariateGaussian (m + 0) (C + R) from
      multivariateGaussian_conv_multivariateGaussian m 0 hC hR.posSemidef,
      add_zero, multivariateGaussian_eq_withDensity hCR m, multivariateGaussianPDF_def]
  exact congr_fun (continuous_eq_of_withDensity_ofReal_eq hp_cont hq_cont hp_nn hq_nn
    (hconv_left.symm.trans hconv_right)) y

/-- Lebesgue-density form of the multivariate Gaussian convolution identity for $C, R \succ 0$. -/
theorem integral_multivariateGaussianPDFReal_mul_eq (m y : EuclideanSpace ℝ dy)
    {C R : Matrix dy dy ℝ} (hC : C.PosDef) (hR : R.PosDef) :
    ∫ w, multivariateGaussianPDFReal w R y * multivariateGaussianPDFReal m C w ∂volume =
      multivariateGaussianPDFReal m (C + R) y := by
  have hconv := integral_multivariateGaussianPDFReal_multivariateGaussian m y hC.posSemidef hR
  rw [multivariateGaussian_eq_withDensity hC m,
    integral_withDensity_eq_integral_toReal_smul (measurable_multivariateGaussianPDF m C)
      (Filter.Eventually.of_forall fun w ↦ multivariateGaussianPDF_lt_top m C w)] at hconv
  rw [← hconv]
  refine integral_congr_ae (Filter.Eventually.of_forall fun w ↦ ?_)
  simp only [toReal_multivariateGaussianPDF, smul_eq_mul, mul_comm]

/-- Exact log-density bridge: for $S \succ 0$, $\log \mathcal{N}(y; m, S)$ equals
`gaussianInnovLogLikelihoodStep S (y - m).ofLp`. -/
theorem log_multivariateGaussianPDFReal_eq_gaussianInnovLogLikelihoodStep
    (m y : EuclideanSpace ℝ dy) {S : Matrix dy dy ℝ} (hS : S.PosDef) :
    Real.log (multivariateGaussianPDFReal m S y) =
      gaussianInnovLogLikelihoodStep S (y - m).ofLp := by
  have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
  have hdet : 0 < S.det := hS.det_pos
  have hp1 : 0 < (2 * Real.pi) ^ (-(Fintype.card dy : ℝ) / 2) := Real.rpow_pos_of_pos h2pi _
  have hp2 : 0 < S.det ^ (-(1 : ℝ) / 2) := Real.rpow_pos_of_pos hdet _
  have hp3 : 0 < Real.exp (-⟪y - m, S⁻¹.toEuclideanLin (y - m)⟫ / 2) := Real.exp_pos _
  have happly : (S⁻¹.toEuclideanLin (y - m)).ofLp = S⁻¹ *ᵥ (y - m).ofLp := by
    simpa only [Matrix.toLin'_apply] using Matrix.ofLp_toLpLin (p := 2) (q := 2) S⁻¹ (y - m)
  have hquad : ⟪y - m, S⁻¹.toEuclideanLin (y - m)⟫ =
      dotProduct (y - m).ofLp (S⁻¹ *ᵥ (y - m).ofLp) := by
    rw [PiLp.inner_apply, happly, dotProduct]
    exact Finset.sum_congr rfl fun i _ ↦ by simp [mul_comm]
  rw [congr_fun (multivariateGaussianPDFReal_def m S) y,
    Real.log_mul (mul_pos hp1 hp2).ne' hp3.ne', Real.log_mul hp1.ne' hp2.ne',
    Real.log_rpow h2pi, Real.log_rpow hdet, Real.log_exp, hquad,
    gaussianInnovLogLikelihoodStep_def]
  ring

/-- Innovation log-likelihood bridge for the convolved EnKF observation covariance $C + R \succ 0$.
-/
theorem log_multivariateGaussianPDFReal_add_eq_gaussianInnovLogLikelihoodStep
    (m y : EuclideanSpace ℝ dy) {C R : Matrix dy dy ℝ} (hCR : (C + R).PosDef) :
    Real.log (multivariateGaussianPDFReal m (C + R) y) =
      gaussianInnovLogLikelihoodStep (C + R) (y - m).ofLp :=
  log_multivariateGaussianPDFReal_eq_gaussianInnovLogLikelihoodStep m y hCR

end GaussianPushforwardAndConvolution

/-! ### Joint non-vacuity witness on genuine reduced-order dimensions ($d_z = 1 < d_u = d_y = 2$) -/

section NonVacuityWitness

private def witnessCoupledObsCov : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j : Fin 2 ↦ if i = j then (2 : ℝ) else 1

private lemma posDef_witnessCoupledObsCov : witnessCoupledObsCov.PosDef := by
  refine Matrix.posDef_iff_dotProduct_mulVec.mpr
    ⟨by ext i j; fin_cases i <;> fin_cases j <;> simp [witnessCoupledObsCov], fun x hx ↦ ?_⟩
  have hne : x 0 ≠ 0 ∨ x 1 ≠ 0 := by
    by_contra! h; exact hx (funext fun i ↦ by fin_cases i <;> [exact h.1; exact h.2])
  have hquad : star x ⬝ᵥ witnessCoupledObsCov *ᵥ x = x 0 ^ 2 + x 1 ^ 2 + (x 0 + x 1) ^ 2 := by
    simp only [dotProduct, Matrix.mulVec, star_trivial, Fin.sum_univ_two, witnessCoupledObsCov,
      Matrix.of_apply, Fin.isValue]; norm_num; ring
  rw [hquad]
  rcases hne with h0 | h1
  · nlinarith [sq_pos_of_ne_zero h0, sq_nonneg (x 1), sq_nonneg (x 0 + x 1)]
  · nlinarith [sq_nonneg (x 0), sq_pos_of_ne_zero h1, sq_nonneg (x 0 + x 1)]

private def witnessSingularPredCov : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j : Fin 2 ↦ if i = 0 ∧ j = 0 then (1 : ℝ) else 0

private lemma posSemidef_witnessSingularPredCov : witnessSingularPredCov.PosSemidef := by
  refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr
    ⟨by ext i j; fin_cases i <;> fin_cases j <;> simp [witnessSingularPredCov], fun x ↦ ?_⟩
  have hquad : star x ⬝ᵥ witnessSingularPredCov *ᵥ x = x 0 ^ 2 := by
    simp only [dotProduct, Matrix.mulVec, star_trivial, Fin.sum_univ_two, witnessSingularPredCov,
      Matrix.of_apply, Fin.isValue]; norm_num; ring
  rw [hquad]; exact sq_nonneg (x 0)

private lemma not_posDef_witnessSingularPredCov : ¬ witnessSingularPredCov.PosDef := by
  intro hpd
  have hpos := hpd.dotProduct_mulVec_pos (x := ![0, 1])
    (fun h0 ↦ by have := congr_fun h0 1; norm_num at this)
  have hzero : star (![0, 1] : Fin 2 → ℝ) ⬝ᵥ witnessSingularPredCov *ᵥ ![0, 1] = 0 := by
    simp [dotProduct, Matrix.mulVec, Fin.sum_univ_two, witnessSingularPredCov]
  linarith

/-- Joint non-vacuity witness on genuine reduced-order dimensions `dz = Fin 1`, `du = Fin 2`,
`dy = Fin 2` ($d_z = 1 < 2 = d_u$): exhibits a nonlinearly decoded `ReducedOrderSSM` with coupled
non-diagonal observation covariance, a stochastic realization on `(Ω, P)` over `T = 2, Tf = 1`,
strictly positive sequential normalizing constants and joint marginal observation density satisfying
the log-likelihood sum identity, and a rank-deficient ($C \succeq 0$, $C \not\succ 0$) predictive
covariance realizing both the multivariate Gaussian convolution theorem and the innovation
log-likelihood bridge. -/
theorem exists_reducedOrderSSM_filtering_and_realization_witness :
    ∃ (M : ReducedOrderSSM (Fin 1) (Fin 2) (Fin 2)) (p₀ : EuclideanSpace ℝ (Fin 1) → ℝ)
      (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (z ζ : ℕ → Ω → EuclideanSpace ℝ (Fin 1)) (u : ℕ → Ω → EuclideanSpace ℝ (Fin 2))
      (y η : ℕ → Ω → EuclideanSpace ℝ (Fin 2))
      (yObs : ℕ → EuclideanSpace ℝ (Fin 2)) (mObs : EuclideanSpace ℝ (Fin 2))
      (C : Matrix (Fin 2) (Fin 2) ℝ),
      Fintype.card (Fin 1) < Fintype.card (Fin 2) ∧
      M.S.PosDef ∧ (∀ t ∈ Finset.Icc 1 2, (M.R t).PosDef) ∧
      (M.R 1) 0 1 ≠ 0 ∧ Measurable M.G ∧ Measurable M.D ∧
      (∀ w, 0 ≤ p₀ w) ∧ Integrable p₀ volume ∧ ∫ w, p₀ w ∂volume = 1 ∧
      IsReducedOrderSSMRealization M 2 1 P z ζ u y η ∧
      IsCombinedSSMRealization M 2 1 P z ζ y η ∧
      0 < ssmJointMarginalObsDensity M p₀ 2 yObs ∧
      Real.log (ssmJointMarginalObsDensity M p₀ 2 yObs) =
        ∑ t ∈ Finset.Icc 1 2, Real.log (seqNormalizingConst M p₀ yObs t) ∧
      C.PosSemidef ∧ ¬ C.PosDef ∧
      (∫ w, multivariateGaussianPDFReal w (M.R 1) (yObs 1) ∂(multivariateGaussian mObs C) =
        multivariateGaussianPDFReal mObs (C + M.R 1) (yObs 1)) ∧
      Real.log (multivariateGaussianPDFReal mObs (C + M.R 1) (yObs 1)) =
        gaussianInnovLogLikelihoodStep (C + M.R 1) (yObs 1 - mObs).ofLp := by
  let S₁ : Matrix (Fin 1) (Fin 1) ℝ := 1
  have hS₁ : S₁.PosDef := Matrix.PosDef.one
  let Dmap : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 2) :=
    fun z ↦ WithLp.toLp 2 ![z 0, z 0 ^ 3]
  have hDmap_cont : Continuous Dmap :=
    (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ by
      fin_cases i
      · exact PiLp.continuous_apply 2 _ 0
      · exact (PiLp.continuous_apply 2 _ 0).pow 3)
  let M : ReducedOrderSSM (Fin 1) (Fin 2) (Fin 2) :=
    { G := fun z ↦ (1 / 2 : ℝ) • z, S := S₁, D := Dmap, H := fun _ ↦ 1,
      R := fun _ ↦ witnessCoupledObsCov, initLaw := multivariateGaussian 0 S₁ }
  let p₀ : EuclideanSpace ℝ (Fin 1) → ℝ := multivariateGaussianPDFReal 0 S₁
  have hp₀_int_one := integrable_and_integral_multivariateGaussianPDFReal hS₁ 0
  have hG : Measurable M.G := (continuous_id.const_smul (1 / 2 : ℝ)).measurable
  have hD : Measurable M.D := hDmap_cont.measurable
  have hR : ∀ t ∈ Finset.Icc 1 2, (M.R t).PosDef := fun _ _ ↦ posDef_witnessCoupledObsCov
  have hInitProb : IsProbabilityMeasure M.initLaw :=
    inferInstanceAs (IsProbabilityMeasure (multivariateGaussian 0 S₁))
  obtain ⟨Ω, mΩ, P, hP, z, ζ, u, y, η, hReal⟩ := M.exists_realization 2 1
  have hComb :=
    (isReducedOrderSSMRealization_iff_isCombinedSSMRealization M 2 1 P z ζ u y η).mp hReal |>.1
  let yObs : ℕ → EuclideanSpace ℝ (Fin 2) := fun _ ↦ WithLp.toLp 2 ![1, -1]
  let mObs : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]
  have hCR : (witnessSingularPredCov + M.R 1).PosDef :=
    add_comm witnessSingularPredCov (M.R 1) ▸
      posDef_witnessCoupledObsCov.add_posSemidef posSemidef_witnessSingularPredCov
  exact ⟨M, p₀, Ω, mΩ, P, hP, z, ζ, u, y, η, yObs, mObs, witnessSingularPredCov,
    by decide, hS₁, hR, by simp [M, witnessCoupledObsCov], hG, hD,
    multivariateGaussianPDFReal_nonneg 0 S₁, hp₀_int_one.1, hp₀_int_one.2, hReal, hComb,
    ssmJointMarginalObsDensity_pos hS₁ hR hG hD
      (multivariateGaussianPDFReal_nonneg 0 S₁) hp₀_int_one.1 hp₀_int_one.2,
    log_ssmJointMarginalObsDensity_eq_sum hS₁ hR hG hD
      (multivariateGaussianPDFReal_nonneg 0 S₁) hp₀_int_one.1 hp₀_int_one.2,
    posSemidef_witnessSingularPredCov, not_posDef_witnessSingularPredCov,
    integral_multivariateGaussianPDFReal_multivariateGaussian mObs (yObs 1)
      posSemidef_witnessSingularPredCov posDef_witnessCoupledObsCov,
    log_multivariateGaussianPDFReal_add_eq_gaussianInnovLogLikelihoodStep mObs (yObs 1) hCR⟩

end NonVacuityWitness


end Papers.arxiv_2301_11961
