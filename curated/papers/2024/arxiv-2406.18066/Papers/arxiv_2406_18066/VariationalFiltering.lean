module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eviatar Bach, Ricardo Baptista, Enoch Luk,
   Andrew Stuart, "Learning Optimal Filters Using Variational Inference", arXiv:2406.18066 (v1),
   https://arxiv.org/abs/2406.18066. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.KullbackLeibler.GreedyMixture
public import PaperLib.InformationTheory.KullbackLeibler.MultivariateGaussian
public import PaperLib.Probability.Filtering.EnsembleFilter
public import TauCeti.Probability.Distributions.Gaussian.Density
public import TauCeti.Probability.Process.EmpiricalMeasure

/-!
# Variational Inference Framework for Parameterized Probabilistic Filters

This module formalizes under standard Lean axioms the probabilistic filtering framework and
variational Bayes inference formulations from Sections 1.2 and 2 (intro, 2.1, 2.2, 2.3) of
E. Bach, R. Baptista, E. Luk, and A. Stuart, *"Learning Optimal Filters Using Variational
Inference"* (`arXiv:2406.18066v1`):

1. **Probabilistic Filtering Setup** (Section 1.2): covariance-weighted norm squared `covNormSq`,
   state and observation dynamics `stateStep` and `obsStep`, transition kernels
   `gaussianTransitionKernelDensity` and `unnormTransitionKernel`, linear prediction operator
   `predictionOpDensity` with probability mass conservation `integral_predictionOpDensity`,
   observation likelihoods `unnormObsLikelihood` and `obsLikelihoodPDF`, nonlinear Bayesian
   analysis operator `analysisOpDensity` with scale invariance
   `analysisOpDensity_eq_of_obsLikelihoodPDF`, and exact filtering recursion `exactFilterPosterior`.
2. **Variational Formulation of Bayes' Theorem** (Section 2): density-level KL divergence
   `klDivDensity`, variational Bayes objective `varBayesDensityObj`, marginal evidence
   `bayesEvidence`, posterior density `bayesPosteriorDensity`, the fundamental identity
   `varBayesDensityObj_eq_klDivDensity_sub_log_evidence`, Gibbs optimality
   `varBayesDensityObj_bayesPosteriorDensity_le`, uniqueness
   `varBayesDensityObj_eq_bayesPosteriorDensity_iff`, and Gaussian KL optimality characterization.
3. **Offline and Online Parameterized Filter Recursions** (Sections 2.1–2.2): offline recursion
   `offlineFilterDensity`, `offlineStepObj`, `offlineTotalObj`, exact filter recovery
   `offlineFilterDensity_eq_exact`, single-step ($J = 1$) optimality
   `offlineTotalObj_one_min_at_exact`, evidence-corrected $J$-step optimality
   `evidenceCorrectedOfflineTotalObj_min_at_exact`, online recursion `onlineStepDensity`,
   `onlineStepObj`, `onlineFilterDensity`, online exact filter recovery
   `onlineFilterDensity_eq_exact`, per-step optimality `onlineStepObj_min_at_exact`, and
   parameter averaging `onlineAvgParam`.
4. **Sample-Based Formulation, Gaussian Projection, and Gaussian KL** (Section 2.3):
   `empiricalMeasure`, pushforward `map_empiricalMeasure_transport`, empirical log-likelihood
   `neg_integral_log_empiricalMeasure`, closed-form `gaussianKLDiv`, Gaussian projection
   `gaussianProjection` with permutation invariance, moment formulas, M-projection KL optimality,
   finite-sample maximum likelihood optimality, and the sample-based KL replacement objective
   `sampleOfflineStepObj` with closed-form evaluation
   `sampleOfflineStepObj_eq_gaussianKLDiv_sub_mean_log`.

## Source correspondence

* Section 1.2, Equations (1.1)–(1.5) in
  `ex_article.tex`.
* Section 2, Sections 2.1–2.3, Equations (2.1)–(2.6) in
  `ex_article.tex`.
-/

public section

open MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped ENNReal NNReal BigOperators Matrix MatrixOrder RealInnerProductSpace

namespace Papers.arxiv_2406_18066

local notation "Euc" => EuclideanSpace ℝ

/-! ### 1. Background on Probabilistic Filtering (Section 1.2) -/

section ProbabilisticFiltering

/-- Discrete-time state dynamics update $v_{j+1} = \Psi(v_j) + \xi_j$. -/
def stateStep {ι : Type*} (Ψ : Euc ι → Euc ι) (v ξ : Euc ι) : Euc ι := Ψ v + ξ
/-- Definitional unfolding of `stateStep`. -/
theorem stateStep_def {ι : Type*} (Ψ : Euc ι → Euc ι) : stateStep Ψ = fun v ξ ↦ Ψ v + ξ := by rfl
/-- Pointwise evaluation of `stateStep Ψ v ξ`. -/
@[simp, grind =] theorem stateStep_apply {ι : Type*} (Ψ : Euc ι → Euc ι) (v ξ : Euc ι) :
    stateStep Ψ v ξ = Ψ v + ξ := by rfl

/-- Observation model evaluation $y_{j+1} = h(v_{j+1}) + \eta_{j+1}$. -/
def obsStep {ι κ : Type*} (h : Euc ι → Euc κ) (v : Euc ι) (η : Euc κ) : Euc κ := h v + η
/-- Definitional unfolding of `obsStep`. -/
theorem obsStep_def {ι κ : Type*} (h : Euc ι → Euc κ) : obsStep h = fun v η ↦ h v + η := by rfl
/-- Pointwise evaluation of `obsStep h v η`. -/
@[simp, grind =] theorem obsStep_apply {ι κ : Type*} (h : Euc ι → Euc κ) (v : Euc ι) (η : Euc κ) :
    obsStep h v η = h v + η := by rfl

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Inner product with `M.toEuclideanLin` equals `x.ofLp ⬝ᵥ M.mulVec y.ofLp`. -/
theorem inner_toEuclideanLin_eq_dotProduct_mulVec (M : Matrix ι ι ℝ) (x y : Euc ι) :
    ⟪x, M.toEuclideanLin y⟫ = x.ofLp ⬝ᵥ (M.mulVec y.ofLp) := by
  have hmul : (M.toEuclideanLin y).ofLp = M.mulVec y.ofLp := by
    simpa only [Matrix.toLin'_apply] using Matrix.ofLp_toLpLin (p := 2) (q := 2) M y
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, hmul, dotProduct]
  exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _

/-- Covariance-weighted quadratic norm squared $\|x\|_C^2 = \langle x, C^{-1} x \rangle$. -/
noncomputable def covNormSq (C : Matrix ι ι ℝ) (x : Euc ι) : ℝ := ⟪x, C⁻¹.toEuclideanLin x⟫
/-- Definitional unfolding of `covNormSq`. -/
theorem covNormSq_def (C : Matrix ι ι ℝ) : covNormSq C = fun x ↦ ⟪x, C⁻¹.toEuclideanLin x⟫ := by rfl
/-- Pointwise evaluation of `covNormSq C x`. -/
@[simp, grind =] theorem covNormSq_apply (C : Matrix ι ι ℝ) (x : Euc ι) :
    covNormSq C x = ⟪x, C⁻¹.toEuclideanLin x⟫ := by rfl
/-- The covariance-weighted norm squared vanishes at the origin. -/
@[grind =] theorem covNormSq_zero (C : Matrix ι ι ℝ) : covNormSq C 0 = 0 := by simp [covNormSq]
/-- Negation invariance $\|{-x}\|_C^2 = \|x\|_C^2$. -/
@[grind =] theorem covNormSq_neg (C : Matrix ι ι ℝ) (x : Euc ι) :
    covNormSq C (-x) = covNormSq C x := by simp [covNormSq]
/-- Symmetry of the covariance-weighted distance $\|x - y\|_C^2 = \|y - x\|_C^2$. -/
theorem covNormSq_sub_comm (C : Matrix ι ι ℝ) (x y : Euc ι) :
    covNormSq C (x - y) = covNormSq C (y - x) := by rw [← covNormSq_neg, neg_sub]
/-- Homogeneous scaling $\|\alpha x\|_C^2 = \alpha^2 \|x\|_C^2$. -/
theorem covNormSq_smul (C : Matrix ι ι ℝ) (a : ℝ) (x : Euc ι) :
    covNormSq C (a • x) = a ^ 2 * covNormSq C x := by
  rw [covNormSq_apply, map_smul, inner_smul_left, inner_smul_right, RCLike.conj_to_real,
    covNormSq_apply]; ring
/-- Non-negativity $\|x\|_C^2 \ge 0$ for any positive-definite covariance matrix $C$. -/
theorem covNormSq_nonneg {C : Matrix ι ι ℝ} (hC : C.PosDef) (x : Euc ι) : 0 ≤ covNormSq C x := by
  rw [covNormSq_apply, inner_toEuclideanLin_eq_dotProduct_mulVec]
  simpa using hC.inv.posSemidef.dotProduct_mulVec_nonneg x.ofLp
/-- Strict positivity $\|x\|_C^2 > 0$ for any positive-definite $C$ and nonzero vector $x \ne 0$. -/
theorem covNormSq_pos {C : Matrix ι ι ℝ} (hC : C.PosDef) {x : Euc ι} (hx : x ≠ 0) :
    0 < covNormSq C x := by
  have hx' : x.ofLp ≠ 0 := fun h ↦ hx (WithLp.ofLp_injective 2 h)
  rw [covNormSq_apply, inner_toEuclideanLin_eq_dotProduct_mulVec]
  simpa using hC.inv.dotProduct_mulVec_pos hx'
/-- For positive-definite $C$, $\|x\|_C^2 = 0$ if and only if $x = 0$. -/
theorem covNormSq_eq_zero_iff {C : Matrix ι ι ℝ} (hC : C.PosDef) (x : Euc ι) :
    covNormSq C x = 0 ↔ x = 0 :=
  ⟨fun h ↦ by by_contra hx; exact (covNormSq_pos hC hx).ne' h, fun h ↦ by simp [h]⟩

/-- Normalized Markov transition kernel density $p(v \mid u) = \mathcal{N}(v; \Psi(u), S)$. -/
noncomputable def gaussianTransitionKernelDensity (Ψ : Euc ι → Euc ι) (S : Matrix ι ι ℝ)
    (u v : Euc ι) : ℝ := multivariateGaussianPDFReal (Ψ u) S v
/-- Definitional unfolding of `gaussianTransitionKernelDensity`. -/
theorem gaussianTransitionKernelDensity_def (Ψ : Euc ι → Euc ι) (S : Matrix ι ι ℝ) :
    gaussianTransitionKernelDensity Ψ S = fun u v ↦ multivariateGaussianPDFReal (Ψ u) S v := by rfl
/-- Pointwise evaluation of `gaussianTransitionKernelDensity Ψ S u v`. -/
@[simp, grind =] theorem gaussianTransitionKernelDensity_apply (Ψ : Euc ι → Euc ι)
    (S : Matrix ι ι ℝ) (u v : Euc ι) :
    gaussianTransitionKernelDensity Ψ S u v = multivariateGaussianPDFReal (Ψ u) S v := by rfl

/-- Unnormalized Gaussian transition kernel $\exp(-\frac{1}{2}\|v - \Psi(u)\|_S^2)$. -/
noncomputable def unnormTransitionKernel (Ψ : Euc ι → Euc ι) (S : Matrix ι ι ℝ)
    (u v : Euc ι) : ℝ := Real.exp (-(2⁻¹ * covNormSq S (v - Ψ u)))
/-- Definitional unfolding of `unnormTransitionKernel`. -/
theorem unnormTransitionKernel_def (Ψ : Euc ι → Euc ι) (S : Matrix ι ι ℝ) :
    unnormTransitionKernel Ψ S = fun u v ↦ Real.exp (-(2⁻¹ * covNormSq S (v - Ψ u))) := by rfl
/-- Pointwise evaluation of `unnormTransitionKernel Ψ S u v`. -/
@[simp, grind =] theorem unnormTransitionKernel_apply (Ψ : Euc ι → Euc ι) (S : Matrix ι ι ℝ)
    (u v : Euc ι) :
    unnormTransitionKernel Ψ S u v = Real.exp (-(2⁻¹ * covNormSq S (v - Ψ u))) := by rfl
/-- Strict positivity of `unnormTransitionKernel Ψ S u v`. -/
theorem unnormTransitionKernel_pos (Ψ : Euc ι → Euc ι) (S : Matrix ι ι ℝ) (u v : Euc ι) :
    0 < unnormTransitionKernel Ψ S u v := Real.exp_pos _
/-- Non-negativity of `gaussianTransitionKernelDensity Ψ S u v`. -/
theorem gaussianTransitionKernelDensity_nonneg (Ψ : Euc ι → Euc ι) (S : Matrix ι ι ℝ)
    (u v : Euc ι) : 0 ≤ gaussianTransitionKernelDensity Ψ S u v :=
  multivariateGaussianPDFReal_nonneg (Ψ u) S v
/-- Strict positivity of `gaussianTransitionKernelDensity Ψ S u v` when $\det S > 0$. -/
theorem gaussianTransitionKernelDensity_pos (Ψ : Euc ι → Euc ι) {S : Matrix ι ι ℝ}
    (hdet : 0 < S.det) (u v : Euc ι) : 0 < gaussianTransitionKernelDensity Ψ S u v :=
  multivariateGaussianPDFReal_pos hdet (Ψ u) v

/-- Exact proportionality between the normalized Gaussian transition kernel density and the
unnormalized exponential transition kernel. -/
theorem gaussianTransitionKernelDensity_eq_mul_unnormTransitionKernel
    (Ψ : Euc ι → Euc ι) (S : Matrix ι ι ℝ) (u v : Euc ι) :
    gaussianTransitionKernelDensity Ψ S u v =
      (2 * Real.pi) ^ (-(Fintype.card ι : ℝ) / 2) * S.det ^ (-(1 : ℝ) / 2) *
        unnormTransitionKernel Ψ S u v := by
  rw [gaussianTransitionKernelDensity_apply, multivariateGaussianPDFReal_def,
    unnormTransitionKernel_apply, covNormSq_apply]
  dsimp only; congr 2; ring

/-- Normalization factor representation
$p(v \mid u) = ((2\pi)^d \det S)^{-1/2} \exp(-\frac{1}{2}\|v - \Psi(u)\|_S^2)$ for $\det S > 0$. -/
theorem gaussianTransitionKernelDensity_eq_rpow_mul_unnormTransitionKernel
    (Ψ : Euc ι → Euc ι) {S : Matrix ι ι ℝ} (hdet : 0 < S.det) (u v : Euc ι) :
    gaussianTransitionKernelDensity Ψ S u v =
      ((2 * Real.pi) ^ (Fintype.card ι : ℝ) * S.det) ^ (-(2⁻¹ : ℝ)) *
        unnormTransitionKernel Ψ S u v := by
  have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
  rw [gaussianTransitionKernelDensity_eq_mul_unnormTransitionKernel,
    Real.mul_rpow (Real.rpow_nonneg h2pi.le _) hdet.le, ← Real.rpow_mul h2pi.le]
  congr 2 <;> (congr 1; ring)

/-- Lebesgue integrability of `multivariateGaussianPDFReal m S` for positive-definite `S`. -/
theorem integrable_multivariateGaussianPDFReal (m : Euc ι) {S : Matrix ι ι ℝ} (hS : S.PosDef) :
    Integrable (multivariateGaussianPDFReal m S) volume := by
  have hprob : IsProbabilityMeasure (volume.withDensity (multivariateGaussianPDF m S)) := by
    rw [← multivariateGaussian_eq_withDensity hS m]; infer_instance
  refine ⟨(measurable_multivariateGaussianPDFReal m S).aestronglyMeasurable,
    (hasFiniteIntegral_iff_ofReal (ae_of_all _ (multivariateGaussianPDFReal_nonneg m S))).mpr ?_⟩
  have h1 := hprob.measure_univ
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    multivariateGaussianPDF_def] at h1
  rw [h1]; exact ENNReal.one_lt_top

/-- Normalization `∫ x, multivariateGaussianPDFReal m S x = 1` for positive-definite `S`. -/
theorem integral_multivariateGaussianPDFReal_eq_one (m : Euc ι) {S : Matrix ι ι ℝ}
    (hS : S.PosDef) : ∫ x, multivariateGaussianPDFReal m S x = 1 := by
  have hprob : IsProbabilityMeasure (volume.withDensity (multivariateGaussianPDF m S)) := by
    rw [← multivariateGaussian_eq_withDensity hS m]; infer_instance
  have hint := integrable_multivariateGaussianPDFReal m hS
  have hu := hprob.measure_univ
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, multivariateGaussianPDF_def,
    ← ofReal_integral_eq_lintegral_ofReal hint
      (ae_of_all _ (multivariateGaussianPDFReal_nonneg m S))] at hu
  simpa [ENNReal.toReal_ofReal (integral_nonneg (multivariateGaussianPDFReal_nonneg m S))] using
    congrArg ENNReal.toReal hu

/-- For every state $u$ and positive-definite process noise covariance $S$, the Markov transition
kernel density `gaussianTransitionKernelDensity Ψ S u` integrates to $1$. -/
theorem integral_gaussianTransitionKernelDensity_eq_one (Ψ : Euc ι → Euc ι) {S : Matrix ι ι ℝ}
    (hS : S.PosDef) (u : Euc ι) : ∫ v, gaussianTransitionKernelDensity Ψ S u v = 1 :=
  integral_multivariateGaussianPDFReal_eq_one (Ψ u) hS

/-- Linear prediction operator $\mathsf{P}$ acting on a probability density function $p$:
$(\mathsf{P}p)(v) = \int_{\mathbb{R}^d} p(v \mid u)\,p(u)\,du$. -/
noncomputable def predictionOpDensity (Ψ : Euc ι → Euc ι) (S : Matrix ι ι ℝ)
    (p : Euc ι → ℝ) (v : Euc ι) : ℝ := ∫ u, gaussianTransitionKernelDensity Ψ S u v * p u
/-- Definitional unfolding of `predictionOpDensity`. -/
theorem predictionOpDensity_def (Ψ : Euc ι → Euc ι) (S : Matrix ι ι ℝ) (p : Euc ι → ℝ) :
    predictionOpDensity Ψ S p = fun v ↦ ∫ u, gaussianTransitionKernelDensity Ψ S u v * p u := by rfl
/-- Pointwise evaluation of `predictionOpDensity Ψ S p v`. -/
@[simp, grind =] theorem predictionOpDensity_apply (Ψ : Euc ι → Euc ι) (S : Matrix ι ι ℝ)
    (p : Euc ι → ℝ) (v : Euc ι) :
    predictionOpDensity Ψ S p v = ∫ u, gaussianTransitionKernelDensity Ψ S u v * p u := by rfl
/-- The prediction operator maps the zero density to the zero density. -/
@[simp, grind =] theorem predictionOpDensity_zero (Ψ : Euc ι → Euc ι) (S : Matrix ι ι ℝ) :
    predictionOpDensity Ψ S 0 = 0 := by ext v; simp [predictionOpDensity]
/-- Homogeneous scaling of `predictionOpDensity`: $\mathsf{P}(c \cdot p) = c \cdot \mathsf{P}p$. -/
theorem predictionOpDensity_smul (Ψ : Euc ι → Euc ι) (S : Matrix ι ι ℝ) (c : ℝ)
    (p : Euc ι → ℝ) (v : Euc ι) :
    predictionOpDensity Ψ S (fun u ↦ c * p u) v = c * predictionOpDensity Ψ S p v := by
  rw [predictionOpDensity_apply, predictionOpDensity_apply, ← integral_const_mul]
  exact integral_congr_ae (.of_forall fun u ↦ by ring)
/-- Additivity of `predictionOpDensity` for integrable kernel products. -/
theorem predictionOpDensity_add (Ψ : Euc ι → Euc ι) (S : Matrix ι ι ℝ) {p₁ p₂ : Euc ι → ℝ}
    {v : Euc ι} (h₁ : Integrable (fun u ↦ gaussianTransitionKernelDensity Ψ S u v * p₁ u) volume)
    (h₂ : Integrable (fun u ↦ gaussianTransitionKernelDensity Ψ S u v * p₂ u) volume) :
    predictionOpDensity Ψ S (fun u ↦ p₁ u + p₂ u) v =
      predictionOpDensity Ψ S p₁ v + predictionOpDensity Ψ S p₂ v := by
  rw [predictionOpDensity_apply, predictionOpDensity_apply, predictionOpDensity_apply,
    ← integral_add h₁ h₂]
  exact integral_congr_ae (.of_forall fun u ↦ by ring)
/-- Non-negativity of the forecast density $(\mathsf{P}p)(v) \ge 0$ whenever $p \ge 0$. -/
theorem predictionOpDensity_nonneg (Ψ : Euc ι → Euc ι) (S : Matrix ι ι ℝ) {p : Euc ι → ℝ}
    (hp : ∀ u, 0 ≤ p u) (v : Euc ι) : 0 ≤ predictionOpDensity Ψ S p v :=
  integral_nonneg fun u ↦ mul_nonneg (gaussianTransitionKernelDensity_nonneg Ψ S u v) (hp u)

/-- **Mass conservation of the linear prediction operator**: for any measurable state map $\Psi$,
positive-definite noise covariance $S$, and nonnegative measurable integrable density $p$,
$\int (\mathsf{P}p)(v)\,dv = \int p(u)\,du$. -/
theorem integral_predictionOpDensity {Ψ : Euc ι → Euc ι} (hΨ : Measurable Ψ)
    {S : Matrix ι ι ℝ} (hS : S.PosDef) {p : Euc ι → ℝ} (hp_meas : Measurable p)
    (hp_nonneg : ∀ u, 0 ≤ p u) (hp_int : Integrable p volume) :
    ∫ v, predictionOpDensity Ψ S p v = ∫ u, p u := by
  have hK_meas :
      Measurable (fun x : Euc ι × Euc ι ↦ gaussianTransitionKernelDensity Ψ S x.1 x.2) := by
    have hdiff : Measurable (fun x : Euc ι × Euc ι ↦ x.2 - Ψ x.1) :=
      measurable_snd.sub (hΨ.comp measurable_fst)
    have hlin : Continuous (S⁻¹.toEuclideanLin : Euc ι → Euc ι) :=
      LinearMap.continuous_of_finiteDimensional S⁻¹.toEuclideanLin
    have hquad : Measurable (fun x : Euc ι × Euc ι ↦
        ⟪x.2 - Ψ x.1, S⁻¹.toEuclideanLin (x.2 - Ψ x.1)⟫) :=
      continuous_inner.measurable.comp (hdiff.prodMk (hlin.measurable.comp hdiff))
    have hfun : (fun x : Euc ι × Euc ι ↦ gaussianTransitionKernelDensity Ψ S x.1 x.2) =
        fun x ↦ (2 * Real.pi) ^ (-(Fintype.card ι : ℝ) / 2) * S.det ^ (-(1 : ℝ) / 2) *
          Real.exp (-⟪x.2 - Ψ x.1, S⁻¹.toEuclideanLin (x.2 - Ψ x.1)⟫ / 2) :=
      funext fun x ↦ by rw [gaussianTransitionKernelDensity_apply, multivariateGaussianPDFReal_def]
    rw [hfun]
    exact measurable_const.mul (Real.measurable_exp.comp (hquad.neg.div_const 2))
  have hf_meas : Measurable (fun x : Euc ι × Euc ι ↦
      gaussianTransitionKernelDensity Ψ S x.1 x.2 * p x.1) :=
    hK_meas.mul (hp_meas.comp measurable_fst)
  have hf_nonneg : ∀ x : Euc ι × Euc ι, 0 ≤ gaussianTransitionKernelDensity Ψ S x.1 x.2 * p x.1 :=
    fun x ↦ mul_nonneg (gaussianTransitionKernelDensity_nonneg Ψ S x.1 x.2) (hp_nonneg x.1)
  have hf_int : Integrable
      (fun x : Euc ι × Euc ι ↦ gaussianTransitionKernelDensity Ψ S x.1 x.2 * p x.1)
      (volume.prod volume) := by
    refine ⟨hf_meas.aestronglyMeasurable,
      (hasFiniteIntegral_iff_ofReal (.of_forall hf_nonneg)).mpr ?_⟩
    rw [lintegral_prod _ hf_meas.ennreal_ofReal.aemeasurable]
    have hinner : ∀ u, ∫⁻ v, ENNReal.ofReal (gaussianTransitionKernelDensity Ψ S u v * p u) =
        ENNReal.ofReal (p u) := fun u ↦ by
      have heq : (fun v ↦ ENNReal.ofReal (gaussianTransitionKernelDensity Ψ S u v * p u)) =
          fun v ↦ ENNReal.ofReal (multivariateGaussianPDFReal (Ψ u) S v) *
            ENNReal.ofReal (p u) :=
        funext fun v ↦ ENNReal.ofReal_mul (gaussianTransitionKernelDensity_nonneg Ψ S u v)
      rw [heq,
        lintegral_mul_const _ (measurable_multivariateGaussianPDFReal (Ψ u) S).ennreal_ofReal,
        ← ofReal_integral_eq_lintegral_ofReal (integrable_multivariateGaussianPDFReal (Ψ u) hS)
          (.of_forall (multivariateGaussianPDFReal_nonneg (Ψ u) S)),
        integral_multivariateGaussianPDFReal_eq_one (Ψ u) hS, ENNReal.ofReal_one, one_mul]
    simp_rw [hinner]
    rw [← ofReal_integral_eq_lintegral_ofReal hp_int (.of_forall hp_nonneg)]
    exact ENNReal.ofReal_lt_top
  calc
    ∫ v, predictionOpDensity Ψ S p v
        = ∫ v, ∫ u, gaussianTransitionKernelDensity Ψ S u v * p u := rfl
    _ = ∫ u, ∫ v, gaussianTransitionKernelDensity Ψ S u v * p u :=
          (integral_integral_swap hf_int).symm
    _ = ∫ u, (∫ v, gaussianTransitionKernelDensity Ψ S u v) * p u :=
          integral_congr_ae (.of_forall fun u ↦ integral_mul_const _ _)
    _ = ∫ u, p u := by simp [integral_multivariateGaussianPDFReal_eq_one _ hS]

/-- The linear prediction operator maps normalized probability densities to normalized probability
densities: if $\int p = 1$, then $\int \mathsf{P}p = 1$. -/
theorem integral_predictionOpDensity_eq_one {Ψ : Euc ι → Euc ι} (hΨ : Measurable Ψ)
    {S : Matrix ι ι ℝ} (hS : S.PosDef) {p : Euc ι → ℝ} (hp_meas : Measurable p)
    (hp_nonneg : ∀ u, 0 ≤ p u) (hp_int : Integrable p volume) (hp_one : ∫ u, p u = 1) :
    ∫ v, predictionOpDensity Ψ S p v = 1 := by
  rw [integral_predictionOpDensity hΨ hS hp_meas hp_nonneg hp_int, hp_one]

end ProbabilisticFiltering

section ObservationAndAnalysis

variable {ι κ : Type*} [Fintype κ] [DecidableEq κ]

/-- Unnormalized Gaussian observation likelihood $\exp(-\frac{1}{2}\|y - h(u)\|_\Gamma^2)$. -/
noncomputable def unnormObsLikelihood (h : Euc ι → Euc κ) (Γ : Matrix κ κ ℝ) (y : Euc κ)
    (u : Euc ι) : ℝ := Real.exp (-(2⁻¹ * covNormSq Γ (y - h u)))
/-- Definitional unfolding of `unnormObsLikelihood`. -/
theorem unnormObsLikelihood_def (h : Euc ι → Euc κ) (Γ : Matrix κ κ ℝ) (y : Euc κ) :
    unnormObsLikelihood h Γ y = fun u ↦ Real.exp (-(2⁻¹ * covNormSq Γ (y - h u))) := by rfl
/-- Pointwise evaluation of `unnormObsLikelihood h Γ y u`. -/
@[simp, grind =] theorem unnormObsLikelihood_apply (h : Euc ι → Euc κ) (Γ : Matrix κ κ ℝ)
    (y : Euc κ) (u : Euc ι) :
    unnormObsLikelihood h Γ y u = Real.exp (-(2⁻¹ * covNormSq Γ (y - h u))) := by rfl
/-- Strict positivity of `unnormObsLikelihood h Γ y u`. -/
theorem unnormObsLikelihood_pos (h : Euc ι → Euc κ) (Γ : Matrix κ κ ℝ) (y : Euc κ) (u : Euc ι) :
    0 < unnormObsLikelihood h Γ y u := Real.exp_pos _

/-- Normalized Gaussian observation likelihood density $\mathcal{N}(y; h(u), \Gamma)$. -/
noncomputable def obsLikelihoodPDF (h : Euc ι → Euc κ) (Γ : Matrix κ κ ℝ) (y : Euc κ)
    (u : Euc ι) : ℝ := multivariateGaussianPDFReal (h u) Γ y
/-- Definitional unfolding of `obsLikelihoodPDF`. -/
theorem obsLikelihoodPDF_def (h : Euc ι → Euc κ) (Γ : Matrix κ κ ℝ) (y : Euc κ) :
    obsLikelihoodPDF h Γ y = fun u ↦ multivariateGaussianPDFReal (h u) Γ y := by rfl
/-- Pointwise evaluation of `obsLikelihoodPDF h Γ y u`. -/
@[simp, grind =] theorem obsLikelihoodPDF_apply (h : Euc ι → Euc κ) (Γ : Matrix κ κ ℝ)
    (y : Euc κ) (u : Euc ι) : obsLikelihoodPDF h Γ y u = multivariateGaussianPDFReal (h u) Γ y := by
  rfl

/-- Exact proportionality between `obsLikelihoodPDF` and `unnormObsLikelihood`. -/
theorem obsLikelihoodPDF_eq_mul_unnormObsLikelihood (h : Euc ι → Euc κ) (Γ : Matrix κ κ ℝ)
    (y : Euc κ) (u : Euc ι) :
    obsLikelihoodPDF h Γ y u =
      (2 * Real.pi) ^ (-(Fintype.card κ : ℝ) / 2) * Γ.det ^ (-(1 : ℝ) / 2) *
        unnormObsLikelihood h Γ y u := by
  rw [obsLikelihoodPDF_apply, multivariateGaussianPDFReal_def,
    unnormObsLikelihood_apply, covNormSq_apply]
  dsimp only; congr 2; ring

/-- Unnormalized analysis density $\nu_p(u, y) = \exp(-\frac{1}{2}\|y - h(u)\|_\Gamma^2)\,p(u)$. -/
noncomputable def unnormAnalysisDensity (h : Euc ι → Euc κ) (Γ : Matrix κ κ ℝ) (p : Euc ι → ℝ)
    (y : Euc κ) (u : Euc ι) : ℝ := unnormObsLikelihood h Γ y u * p u
/-- Definitional unfolding of `unnormAnalysisDensity`. -/
theorem unnormAnalysisDensity_def (h : Euc ι → Euc κ) (Γ : Matrix κ κ ℝ) (p : Euc ι → ℝ)
    (y : Euc κ) : unnormAnalysisDensity h Γ p y = fun u ↦ unnormObsLikelihood h Γ y u * p u := by
  rfl
/-- Pointwise evaluation of `unnormAnalysisDensity h Γ p y u`. -/
@[simp, grind =] theorem unnormAnalysisDensity_apply (h : Euc ι → Euc κ) (Γ : Matrix κ κ ℝ)
    (p : Euc ι → ℝ) (y : Euc κ) (u : Euc ι) :
    unnormAnalysisDensity h Γ p y u = unnormObsLikelihood h Γ y u * p u := by rfl

variable [Fintype ι]

/-- Normalizing marginal likelihood constant $\int_{\mathbb{R}^d} \nu_p(u, y)\,du$. -/
noncomputable def analysisEvidence (h : Euc ι → Euc κ) (Γ : Matrix κ κ ℝ) (p : Euc ι → ℝ)
    (y : Euc κ) : ℝ := ∫ u, unnormAnalysisDensity h Γ p y u
/-- Definitional unfolding of `analysisEvidence`. -/
theorem analysisEvidence_def (h : Euc ι → Euc κ) (Γ : Matrix κ κ ℝ) (p : Euc ι → ℝ) (y : Euc κ) :
    analysisEvidence h Γ p y = ∫ u, unnormAnalysisDensity h Γ p y u := by rfl

/-- Nonlinear Bayesian analysis operator $\mathsf{A}(p; y)(u) = \nu_p(u, y) /
\int_{\mathbb{R}^d} \nu_p(x, y)\,dx$. -/
noncomputable def analysisOpDensity (h : Euc ι → Euc κ) (Γ : Matrix κ κ ℝ) (p : Euc ι → ℝ)
    (y : Euc κ) (u : Euc ι) : ℝ := unnormAnalysisDensity h Γ p y u / analysisEvidence h Γ p y
/-- Definitional unfolding of `analysisOpDensity`. -/
theorem analysisOpDensity_def (h : Euc ι → Euc κ) (Γ : Matrix κ κ ℝ) (p : Euc ι → ℝ) (y : Euc κ) :
    analysisOpDensity h Γ p y =
      fun u ↦ unnormAnalysisDensity h Γ p y u / analysisEvidence h Γ p y := by rfl
/-- Pointwise evaluation of `analysisOpDensity h Γ p y u`. -/
@[simp, grind =] theorem analysisOpDensity_apply (h : Euc ι → Euc κ) (Γ : Matrix κ κ ℝ)
    (p : Euc ι → ℝ) (y : Euc κ) (u : Euc ι) :
    analysisOpDensity h Γ p y u = unnormAnalysisDensity h Γ p y u / analysisEvidence h Γ p y := by
  rfl

/-- Scale invariance of the Bayesian analysis operator: using `obsLikelihoodPDF` in numerator and
denominator yields the same posterior density as `unnormObsLikelihood` when $\det \Gamma > 0$. -/
theorem analysisOpDensity_eq_of_obsLikelihoodPDF (h : Euc ι → Euc κ) {Γ : Matrix κ κ ℝ}
    (hdet : 0 < Γ.det) (p : Euc ι → ℝ) (y : Euc κ) (u : Euc ι) :
    (obsLikelihoodPDF h Γ y u * p u) / (∫ x, obsLikelihoodPDF h Γ y x * p x) =
      analysisOpDensity h Γ p y u := by
  set c : ℝ := (2 * Real.pi) ^ (-(Fintype.card κ : ℝ) / 2) * Γ.det ^ (-(1 : ℝ) / 2)
  have hc : c ≠ 0 := by dsimp [c]; positivity
  have hfun : (fun x ↦ obsLikelihoodPDF h Γ y x * p x) =
      fun x ↦ c * unnormAnalysisDensity h Γ p y x :=
    funext fun x ↦ by
      rw [obsLikelihoodPDF_eq_mul_unnormObsLikelihood, unnormAnalysisDensity_apply, mul_assoc]
  rw [obsLikelihoodPDF_eq_mul_unnormObsLikelihood, hfun, integral_const_mul, mul_assoc,
    ← unnormAnalysisDensity_apply, ← analysisEvidence_def, mul_div_mul_left _ _ hc,
    analysisOpDensity_apply]

/-- Non-negativity of the posterior density $\mathsf{A}(p; y)(u) \ge 0$ when $p \ge 0$. -/
theorem analysisOpDensity_nonneg (h : Euc ι → Euc κ) (Γ : Matrix κ κ ℝ) {p : Euc ι → ℝ}
    (hp : ∀ u, 0 ≤ p u) (y : Euc κ) (u : Euc ι) : 0 ≤ analysisOpDensity h Γ p y u := by
  have hnum : ∀ x, 0 ≤ unnormAnalysisDensity h Γ p y x := fun x ↦
    mul_nonneg (unnormObsLikelihood_pos h Γ y x).le (hp x)
  exact div_nonneg (hnum u) (integral_nonneg hnum)

/-- Strict positivity of the posterior density $\mathsf{A}(p; y)(u) > 0$ when $p(u) > 0$ and
the marginal evidence is positive. -/
theorem analysisOpDensity_pos (h : Euc ι → Euc κ) (Γ : Matrix κ κ ℝ) {p : Euc ι → ℝ}
    {y : Euc κ} {u : Euc ι} (hp : 0 < p u) (hZ : 0 < analysisEvidence h Γ p y) :
    0 < analysisOpDensity h Γ p y u :=
  div_pos (mul_pos (unnormObsLikelihood_pos h Γ y u) hp) hZ

/-- The posterior density $\mathsf{A}(p; y)$ integrates to $1$ whenever the marginal evidence is
nonzero. -/
theorem integral_analysisOpDensity_eq_one (h : Euc ι → Euc κ) (Γ : Matrix κ κ ℝ)
    (p : Euc ι → ℝ) (y : Euc κ) (hZ : analysisEvidence h Γ p y ≠ 0) :
    ∫ u, analysisOpDensity h Γ p y u = 1 := by
  simp only [analysisOpDensity_apply]; rw [integral_div, ← analysisEvidence_def, div_self hZ]

variable [DecidableEq ι]
variable (Ψ : Euc ι → Euc ι) (S : Matrix ι ι ℝ) (h : Euc ι → Euc κ) (Γ : Matrix κ κ ℝ)
variable (p₀ : Euc ι → ℝ) (y : ℕ → Euc κ)

/-- Exact sequential Bayesian filtering distribution recursion $\Pi_j$:
$\Pi_0 = p_0$ and $\Pi_{j+1} = \mathsf{A}(\mathsf{P}\Pi_j; y^\dagger_{j+1})$. -/
noncomputable def exactFilterPosterior : ℕ → Euc ι → ℝ
  | 0 => p₀
  | j + 1 =>
      analysisOpDensity h Γ
        (predictionOpDensity Ψ S (exactFilterPosterior j)) (y (j + 1))
/-- Initial condition $\Pi_0 = p_0$ of the exact filtering recursion. -/
@[simp, grind =] theorem exactFilterPosterior_zero :
    exactFilterPosterior Ψ S h Γ p₀ y 0 = p₀ := by rfl
/-- Step recursion $\Pi_{j+1} = \mathsf{A}(\mathsf{P}\Pi_j; y^\dagger_{j+1})$ of the exact
filter. -/
@[simp, grind =] theorem exactFilterPosterior_succ (j : ℕ) :
    exactFilterPosterior Ψ S h Γ p₀ y (j + 1) =
      analysisOpDensity h Γ
        (predictionOpDensity Ψ S (exactFilterPosterior Ψ S h Γ p₀ y j)) (y (j + 1)) := by rfl

/-- Exact forecast (prior) distribution sequence $\widehat{\Pi}_{j+1} = \mathsf{P}\Pi_j$. -/
noncomputable def exactFilterForecast (j : ℕ) : Euc ι → ℝ :=
  predictionOpDensity Ψ S (exactFilterPosterior Ψ S h Γ p₀ y j)
/-- Definitional unfolding of `exactFilterForecast`. -/
theorem exactFilterForecast_def (j : ℕ) :
    exactFilterForecast Ψ S h Γ p₀ y j =
      predictionOpDensity Ψ S (exactFilterPosterior Ψ S h Γ p₀ y j) := by rfl
/-- The exact filtering posterior at step $j + 1$ is the Bayesian analysis operator applied to the
forecast distribution $\widehat{\Pi}_{j+1}$ and observation $y^\dagger_{j+1}$. -/
@[grind =] theorem exactFilterPosterior_succ_eq_analysis_forecast (j : ℕ) :
    exactFilterPosterior Ψ S h Γ p₀ y (j + 1) =
      analysisOpDensity h Γ (exactFilterForecast Ψ S h Γ p₀ y j) (y (j + 1)) := by rfl

end ObservationAndAnalysis

/-! ### 2. Variational Formulation of Bayes' Theorem (Section 2) -/

section VariationalBayes

variable {α : Type*} [MeasurableSpace α]

/-- Density-level Kullback–Leibler divergence
$\mathsf{D}_{\mathrm{KL}}(q \| p) = \int \log(q(u) / p(u))\,q(u)\,d\mu(u)$. -/
noncomputable def klDivDensity (q p : α → ℝ) (μ : Measure α) : ℝ :=
  ∫ u, Real.log (q u / p u) * q u ∂μ
/-- Definitional unfolding of `klDivDensity`. -/
theorem klDivDensity_def (q p : α → ℝ) (μ : Measure α) :
    klDivDensity q p μ = ∫ u, Real.log (q u / p u) * q u ∂μ := by rfl
/-- Self-divergence $\mathsf{D}_{\mathrm{KL}}(q \| q) = 0$. -/
@[simp, grind =] theorem klDivDensity_self (q : α → ℝ) (μ : Measure α) :
    klDivDensity q q μ = 0 := by
  rw [klDivDensity_def, show (fun u ↦ Real.log (q u / q u) * q u) = fun _ ↦ 0 from
    funext fun u ↦ by by_cases h : q u = 0 <;> simp [h], integral_zero]
/-- Bridge between `klDivDensity` and `InformationTheory.densityKLDiv`. -/
theorem klDivDensity_eq_densityKLDiv (q p : α → ℝ) (μ : Measure α) :
    klDivDensity q p μ = InformationTheory.densityKLDiv μ q p := by
  rw [klDivDensity_def, InformationTheory.densityKLDiv_def]
  exact integral_congr_ae (.of_forall fun u ↦ mul_comm _ _)

/-- Bridge from `klDivDensity` to the measure-theoretic `InformationTheory.klDiv` on
`Measure.withDensity`. -/
theorem toReal_klDiv_withDensity_eq_klDivDensity {μ : Measure α} [SigmaFinite μ] {q p : α → ℝ}
    (hq : Measurable q) (hp : Measurable p) (hq0 : ∀ u, 0 ≤ q u) (hp0 : ∀ u, 0 < p u)
    [IsProbabilityMeasure (μ.withDensity fun u ↦ ENNReal.ofReal (q u))]
    [IsProbabilityMeasure (μ.withDensity fun u ↦ ENNReal.ofReal (p u))]
    (hint : Integrable (fun u ↦ Real.log (q u / p u) * q u) μ) :
    (InformationTheory.klDiv (μ.withDensity fun u ↦ ENNReal.ofReal (q u))
        (μ.withDensity fun u ↦ ENNReal.ofReal (p u))).toReal = klDivDensity q p μ := by
  have hint' : Integrable (fun u ↦ q u * Real.log (q u / p u)) μ :=
    hint.congr (.of_forall fun u ↦ mul_comm _ _)
  rw [klDivDensity_eq_densityKLDiv,
    InformationTheory.toReal_klDiv_withDensity_eq_densityKLDiv hq hp hq0 hp0 hint']

/-- Pointwise Gibbs inequality $q(u) - p(u) \le \log(q(u) / p(u))\,q(u)$ for $q(u), p(u) > 0$. -/
theorem sub_le_log_div_mul {q_u p_u : ℝ} (hq : 0 < q_u) (hp : 0 < p_u) :
    q_u - p_u ≤ Real.log (q_u / p_u) * q_u := by
  have hlog := Real.log_le_sub_one_of_pos (div_pos hp hq)
  rw [show Real.log (p_u / q_u) = -Real.log (q_u / p_u) by rw [← Real.log_inv, inv_div]] at hlog
  have hmul := mul_le_mul_of_nonneg_right hlog hq.le
  rw [sub_mul, div_mul_cancel₀ _ hq.ne', one_mul, neg_mul] at hmul; linarith

/-- Strict pointwise Gibbs inequality: for $q_u, p_u > 0$ with $q_u \ne p_u$,
$q_u - p_u < \log(q_u / p_u)\,q_u$. -/
theorem sub_lt_log_div_mul {q_u p_u : ℝ} (hq : 0 < q_u) (hp : 0 < p_u) (hne : q_u ≠ p_u) :
    q_u - p_u < Real.log (q_u / p_u) * q_u := by
  have hdiv_ne : p_u / q_u ≠ 1 := fun h ↦ hne ((div_eq_one_iff_eq hq.ne').mp h).symm
  have hlog := Real.log_lt_sub_one_of_pos (div_pos hp hq) hdiv_ne
  rw [show Real.log (p_u / q_u) = -Real.log (q_u / p_u) by rw [← Real.log_inv, inv_div]] at hlog
  have hmul := mul_lt_mul_of_pos_right hlog hq
  rw [sub_mul, div_mul_cancel₀ _ hq.ne', one_mul, neg_mul] at hmul; linarith

/-- Non-negativity of `klDivDensity q p μ` for positive probability densities $q, p > 0$ with
$\int q\,d\mu = \int p\,d\mu = 1$. -/
theorem klDivDensity_nonneg {q p : α → ℝ} {μ : Measure α}
    (hq_pos : ∀ u, 0 < q u) (hp_pos : ∀ u, 0 < p u) (hq_int : Integrable q μ)
    (hp_int : Integrable p μ) (hq_one : ∫ u, q u ∂μ = 1) (hp_one : ∫ u, p u ∂μ = 1)
    (hkl_int : Integrable (fun u ↦ Real.log (q u / p u) * q u) μ) : 0 ≤ klDivDensity q p μ := by
  have hsub : ∫ u, (q u - p u) ∂μ = 0 := by
    rw [integral_sub hq_int hp_int, hq_one, hp_one, sub_self]
  rw [← hsub, klDivDensity_def]
  exact integral_mono (hq_int.sub hp_int) hkl_int fun u ↦ sub_le_log_div_mul (hq_pos u) (hp_pos u)

/-- Strict positivity / definiteness of `klDivDensity`: for positive probability densities $q, p$,
$\mathsf{D}_{\mathrm{KL}}(q \| p) = 0$ if and only if $q = p$ almost everywhere. -/
theorem klDivDensity_eq_zero_iff {q p : α → ℝ} {μ : Measure α}
    (hq_pos : ∀ u, 0 < q u) (hp_pos : ∀ u, 0 < p u) (hq_int : Integrable q μ)
    (hp_int : Integrable p μ) (hq_one : ∫ u, q u ∂μ = 1) (hp_one : ∫ u, p u ∂μ = 1)
    (hkl_int : Integrable (fun u ↦ Real.log (q u / p u) * q u) μ) :
    klDivDensity q p μ = 0 ↔ q =ᵐ[μ] p := by
  constructor
  · intro hkl0
    have hnonneg : ∀ᵐ u ∂μ, 0 ≤ Real.log (q u / p u) * q u - (q u - p u) :=
      .of_forall fun u ↦ sub_nonneg.mpr (sub_le_log_div_mul (hq_pos u) (hp_pos u))
    have hsub_int : Integrable (fun u ↦ q u - p u) μ := hq_int.sub hp_int
    have hint : Integrable (fun u ↦ Real.log (q u / p u) * q u - (q u - p u)) μ :=
      hkl_int.sub hsub_int
    have hzero : ∫ u, (Real.log (q u / p u) * q u - (q u - p u)) ∂μ = 0 := by
      rw [integral_sub hkl_int hsub_int, integral_sub hq_int hp_int, hq_one, hp_one,
        sub_self, sub_zero, ← klDivDensity_def, hkl0]
    filter_upwards [(integral_eq_zero_iff_of_nonneg_ae hnonneg hint).mp hzero] with u hu
    by_contra hne
    have hlt := sub_lt_log_div_mul (hq_pos u) (hp_pos u) hne
    have hu' : Real.log (q u / p u) * q u - (q u - p u) = 0 := hu
    linarith
  · intro hae
    rw [klDivDensity_def, ← klDivDensity_self p μ, klDivDensity_def]
    exact integral_congr_ae (hae.mono fun u hu ↦ by simp [hu])

/-- Density-level variational Bayes objective
$\mathsf{J}(q) = \mathsf{D}_{\mathrm{KL}}(q \| p) - \int \log L(u)\,q(u)\,d\mu(u)$. -/
noncomputable def varBayesDensityObj (p L q : α → ℝ) (μ : Measure α) : ℝ :=
  klDivDensity q p μ - ∫ u, Real.log (L u) * q u ∂μ
/-- Definitional unfolding of `varBayesDensityObj`. -/
theorem varBayesDensityObj_def (p L q : α → ℝ) (μ : Measure α) :
    varBayesDensityObj p L q μ = klDivDensity q p μ - ∫ u, Real.log (L u) * q u ∂μ := by rfl

/-- Marginal evidence (normalizing constant) $Z = \int L(x)\,p(x)\,d\mu(x)$. -/
noncomputable def bayesEvidence (p L : α → ℝ) (μ : Measure α) : ℝ := ∫ x, L x * p x ∂μ
/-- Definitional unfolding of `bayesEvidence`. -/
theorem bayesEvidence_def (p L : α → ℝ) (μ : Measure α) :
    bayesEvidence p L μ = ∫ x, L x * p x ∂μ := by rfl

/-- Normalized Bayesian posterior density
$p_{\mathrm{post}}(u) = L(u)\,p(u) / \int L(x)\,p(x)\,d\mu(x)$. -/
noncomputable def bayesPosteriorDensity (p L : α → ℝ) (μ : Measure α) (u : α) : ℝ :=
  (L u * p u) / bayesEvidence p L μ
/-- Definitional unfolding of `bayesPosteriorDensity`. -/
theorem bayesPosteriorDensity_def (p L : α → ℝ) (μ : Measure α) :
    bayesPosteriorDensity p L μ = fun u ↦ (L u * p u) / bayesEvidence p L μ := by rfl
/-- Pointwise evaluation of `bayesPosteriorDensity p L μ u`. -/
@[simp, grind =] theorem bayesPosteriorDensity_apply (p L : α → ℝ) (μ : Measure α) (u : α) :
    bayesPosteriorDensity p L μ u = (L u * p u) / bayesEvidence p L μ := by rfl
/-- Strict positivity of `bayesPosteriorDensity` when $p > 0$, $L > 0$, and $Z > 0$. -/
theorem bayesPosteriorDensity_pos {p L : α → ℝ} {μ : Measure α} (hp : ∀ u, 0 < p u)
    (hL : ∀ u, 0 < L u) (hZ : 0 < bayesEvidence p L μ) (u : α) :
    0 < bayesPosteriorDensity p L μ u := div_pos (mul_pos (hL u) (hp u)) hZ
/-- Integrability of `bayesPosteriorDensity` whenever $L \cdot p$ is integrable. -/
theorem integrable_bayesPosteriorDensity {p L : α → ℝ} {μ : Measure α}
    (hint : Integrable (fun u ↦ L u * p u) μ) : Integrable (bayesPosteriorDensity p L μ) μ :=
  hint.div_const (bayesEvidence p L μ)
/-- The Bayesian posterior density integrates to $1$ whenever $Z \ne 0$. -/
theorem integral_bayesPosteriorDensity_eq_one {p L : α → ℝ} {μ : Measure α}
    (hZ : bayesEvidence p L μ ≠ 0) : ∫ u, bayesPosteriorDensity p L μ u ∂μ = 1 := by
  simp only [bayesPosteriorDensity_apply]; rw [integral_div, ← bayesEvidence_def, div_self hZ]

/-- Compatibility with Section 1.2: for `L = unnormObsLikelihood h Γ y` and Lebesgue measure,
`bayesPosteriorDensity` coincides with `analysisOpDensity`. -/
theorem bayesPosteriorDensity_unnormObsLikelihood_eq_analysisOpDensity
    {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ] (h : Euc ι → Euc κ) (Γ : Matrix κ κ ℝ)
    (p : Euc ι → ℝ) (y : Euc κ) :
    bayesPosteriorDensity p (unnormObsLikelihood h Γ y) volume = analysisOpDensity h Γ p y := by rfl

/-- Pointwise log-ratio decomposition relating the variational Bayes integrand to the KL divergence
against the Bayesian posterior density and the log-evidence $\log Z$. -/
theorem log_div_bayesPosteriorDensity_mul {p L q : α → ℝ} {μ : Measure α}
    (hq : ∀ u, 0 < q u) (hp : ∀ u, 0 < p u) (hL : ∀ u, 0 < L u)
    (hZ : 0 < bayesEvidence p L μ) (u : α) :
    Real.log (q u / bayesPosteriorDensity p L μ u) * q u =
      Real.log (q u / p u) * q u - Real.log (L u) * q u +
        Real.log (bayesEvidence p L μ) * q u := by
  have hqu := (hq u).ne'; have hpu := (hp u).ne'; have hLu := (hL u).ne'; have hZu := hZ.ne'
  rw [bayesPosteriorDensity_apply,
    show q u / (L u * p u / bayesEvidence p L μ) =
      (q u / p u) / L u * bayesEvidence p L μ by field_simp [hpu, hLu, hZu],
    Real.log_mul (div_ne_zero (div_ne_zero hqu hpu) hLu) hZu,
    Real.log_div (div_ne_zero hqu hpu) hLu]; ring

/-- **Fundamental Variational Bayes Identity**: for any positive probability density $q$
($\int q\,d\mu = 1$), positive prior density $p$, and positive likelihood $L$ with marginal
evidence $Z = \int L p\,d\mu > 0$,
$\mathsf{J}(q) = \mathsf{D}_{\mathrm{KL}}(q \| p_{\mathrm{post}}) - \log Z$. -/
theorem varBayesDensityObj_eq_klDivDensity_sub_log_evidence {p L q : α → ℝ} {μ : Measure α}
    (hq_pos : ∀ u, 0 < q u) (hp_pos : ∀ u, 0 < p u) (hL_pos : ∀ u, 0 < L u)
    (hZ : 0 < bayesEvidence p L μ) (hq_int : Integrable q μ) (hq_one : ∫ u, q u ∂μ = 1)
    (hkl_int : Integrable (fun u ↦ Real.log (q u / p u) * q u) μ)
    (hL_int : Integrable (fun u ↦ Real.log (L u) * q u) μ) :
    varBayesDensityObj p L q μ =
      klDivDensity q (bayesPosteriorDensity p L μ) μ - Real.log (bayesEvidence p L μ) := by
  have hpt : (fun u ↦ Real.log (q u / bayesPosteriorDensity p L μ u) * q u) =
      fun u ↦ (Real.log (q u / p u) * q u - Real.log (L u) * q u) +
        Real.log (bayesEvidence p L μ) * q u :=
    funext fun u ↦ log_div_bayesPosteriorDensity_mul hq_pos hp_pos hL_pos hZ u
  rw [klDivDensity_def, hpt,
    integral_add (f := fun u ↦ Real.log (q u / p u) * q u - Real.log (L u) * q u)
      (hkl_int.sub hL_int) (hq_int.const_mul (Real.log (bayesEvidence p L μ))),
    integral_sub hkl_int hL_int, integral_const_mul, hq_one, mul_one,
    varBayesDensityObj_def, klDivDensity_def]; ring

/-- Integrability of the posterior-to-prior log-ratio under the Bayesian posterior density whenever
$L \cdot p$ and $(\log L) \cdot p_{\mathrm{post}}$ are integrable. -/
theorem integrable_log_div_bayesPosteriorDensity {p L : α → ℝ} {μ : Measure α}
    (hp_pos : ∀ u, 0 < p u) (hL_pos : ∀ u, 0 < L u) (hZ : 0 < bayesEvidence p L μ)
    (hLP_int : Integrable (fun u ↦ L u * p u) μ)
    (hL_post_int : Integrable (fun u ↦ Real.log (L u) * bayesPosteriorDensity p L μ u) μ) :
    Integrable
      (fun u ↦ Real.log (bayesPosteriorDensity p L μ u / p u) * bayesPosteriorDensity p L μ u)
      μ := by
  have hpt : (fun u ↦
      Real.log (bayesPosteriorDensity p L μ u / p u) * bayesPosteriorDensity p L μ u) =
    fun u ↦ Real.log (L u) * bayesPosteriorDensity p L μ u -
      Real.log (bayesEvidence p L μ) * bayesPosteriorDensity p L μ u := by
    ext u
    have hpu := (hp_pos u).ne'; have hLu := (hL_pos u).ne'; have hZu := hZ.ne'
    rw [bayesPosteriorDensity_apply,
      show (L u * p u / bayesEvidence p L μ) / p u = L u / bayesEvidence p L μ by
        field_simp [hpu, hZu],
      Real.log_div hLu hZu]; ring
  rw [hpt]
  exact hL_post_int.sub
    ((integrable_bayesPosteriorDensity hLP_int).const_mul (Real.log (bayesEvidence p L μ)))

/-- Evaluating the variational Bayes objective at the exact Bayesian posterior density yields
the negative log-evidence $-\log Z$. -/
theorem varBayesDensityObj_bayesPosteriorDensity {p L : α → ℝ} {μ : Measure α}
    (hp_pos : ∀ u, 0 < p u) (hL_pos : ∀ u, 0 < L u) (hZ : 0 < bayesEvidence p L μ)
    (hLP_int : Integrable (fun u ↦ L u * p u) μ)
    (hL_post_int : Integrable (fun u ↦ Real.log (L u) * bayesPosteriorDensity p L μ u) μ) :
    varBayesDensityObj p L (bayesPosteriorDensity p L μ) μ =
      -Real.log (bayesEvidence p L μ) := by
  rw [varBayesDensityObj_eq_klDivDensity_sub_log_evidence
    (bayesPosteriorDensity_pos hp_pos hL_pos hZ) hp_pos hL_pos hZ
    (integrable_bayesPosteriorDensity hLP_int) (integral_bayesPosteriorDensity_eq_one hZ.ne')
    (integrable_log_div_bayesPosteriorDensity hp_pos hL_pos hZ hLP_int hL_post_int) hL_post_int,
    klDivDensity_self, zero_sub]

/-- **Variational Bayes Gibbs Optimality Theorem**: the Bayesian posterior density
`bayesPosteriorDensity p L μ` is a global minimizer of `varBayesDensityObj p L · μ` over all
positive probability densities $q$ ($\int q\,d\mu = 1$). -/
theorem varBayesDensityObj_bayesPosteriorDensity_le {p L q : α → ℝ} {μ : Measure α}
    (hq_pos : ∀ u, 0 < q u) (hp_pos : ∀ u, 0 < p u) (hL_pos : ∀ u, 0 < L u)
    (hZ : 0 < bayesEvidence p L μ) (hq_int : Integrable q μ) (hq_one : ∫ u, q u ∂μ = 1)
    (hkl_int : Integrable (fun u ↦ Real.log (q u / p u) * q u) μ)
    (hL_int : Integrable (fun u ↦ Real.log (L u) * q u) μ)
    (hLP_int : Integrable (fun u ↦ L u * p u) μ)
    (hL_post_int : Integrable (fun u ↦ Real.log (L u) * bayesPosteriorDensity p L μ u) μ) :
    varBayesDensityObj p L (bayesPosteriorDensity p L μ) μ ≤ varBayesDensityObj p L q μ := by
  have hkl_post_q_int :
      Integrable (fun u ↦ Real.log (q u / bayesPosteriorDensity p L μ u) * q u) μ := by
    rw [funext fun u ↦ log_div_bayesPosteriorDensity_mul hq_pos hp_pos hL_pos hZ u]
    exact (hkl_int.sub hL_int).add (hq_int.const_mul (Real.log (bayesEvidence p L μ)))
  have hnonneg := klDivDensity_nonneg hq_pos (bayesPosteriorDensity_pos hp_pos hL_pos hZ) hq_int
    (integrable_bayesPosteriorDensity hLP_int) hq_one
    (integral_bayesPosteriorDensity_eq_one hZ.ne') hkl_post_q_int
  rw [varBayesDensityObj_bayesPosteriorDensity hp_pos hL_pos hZ hLP_int hL_post_int,
    varBayesDensityObj_eq_klDivDensity_sub_log_evidence hq_pos hp_pos hL_pos hZ hq_int hq_one
      hkl_int hL_int]; linarith

/-- **Uniqueness of the Variational Bayes Minimizer**: among positive probability densities $q$,
`varBayesDensityObj p L q μ` attains the global minimum at `bayesPosteriorDensity p L μ` if and
only if $q = p_{\mathrm{post}}$ almost everywhere. -/
theorem varBayesDensityObj_eq_bayesPosteriorDensity_iff {p L q : α → ℝ} {μ : Measure α}
    (hq_pos : ∀ u, 0 < q u) (hp_pos : ∀ u, 0 < p u) (hL_pos : ∀ u, 0 < L u)
    (hZ : 0 < bayesEvidence p L μ) (hq_int : Integrable q μ) (hq_one : ∫ u, q u ∂μ = 1)
    (hkl_int : Integrable (fun u ↦ Real.log (q u / p u) * q u) μ)
    (hL_int : Integrable (fun u ↦ Real.log (L u) * q u) μ)
    (hLP_int : Integrable (fun u ↦ L u * p u) μ)
    (hL_post_int : Integrable (fun u ↦ Real.log (L u) * bayesPosteriorDensity p L μ u) μ) :
    varBayesDensityObj p L q μ = varBayesDensityObj p L (bayesPosteriorDensity p L μ) μ ↔
      q =ᵐ[μ] bayesPosteriorDensity p L μ := by
  have hkl_post_q_int :
      Integrable (fun u ↦ Real.log (q u / bayesPosteriorDensity p L μ u) * q u) μ := by
    rw [funext fun u ↦ log_div_bayesPosteriorDensity_mul hq_pos hp_pos hL_pos hZ u]
    exact (hkl_int.sub hL_int).add (hq_int.const_mul (Real.log (bayesEvidence p L μ)))
  rw [varBayesDensityObj_bayesPosteriorDensity hp_pos hL_pos hZ hLP_int hL_post_int,
    varBayesDensityObj_eq_klDivDensity_sub_log_evidence hq_pos hp_pos hL_pos hZ hq_int hq_one
      hkl_int hL_int,
    sub_eq_neg_self,
    klDivDensity_eq_zero_iff hq_pos (bayesPosteriorDensity_pos hp_pos hL_pos hZ) hq_int
      (integrable_bayesPosteriorDensity hLP_int) hq_one
      (integral_bayesPosteriorDensity_eq_one hZ.ne') hkl_post_q_int]

/-- **Gaussian Variational Bayes Optimality Characterization**: for positive-definite covariance
matrices $C$ and $C^*$, `klDiv (multivariateGaussian m C) (multivariateGaussian m_star C_star) = 0`
if and only if $m = m^*$ and $C = C^*$. -/
theorem klDiv_multivariateGaussian_eq_zero_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    (m m_star : Euc ι) {C C_star : Matrix ι ι ℝ} (hC : C.PosDef) (hC_star : C_star.PosDef) :
    InformationTheory.klDiv (multivariateGaussian m C) (multivariateGaussian m_star C_star) = 0 ↔
      m = m_star ∧ C = C_star := by
  rw [InformationTheory.klDiv_eq_zero_iff]
  refine ⟨fun h ↦ ⟨?_, ?_⟩, fun ⟨hm, hCeq⟩ ↦ by rw [hm, hCeq]⟩
  · simpa [integral_id_multivariateGaussian] using
      congrArg (fun μ : Measure (Euc ι) ↦ ∫ x, x ∂μ) h
  · simpa [covMatrix_multivariateGaussian m hC.posSemidef,
      covMatrix_multivariateGaussian m_star hC_star.posSemidef] using
      congrArg TauCeti.covMatrix h

/-- Real-valued Gaussian relative entropy `(klDiv (multivariateGaussian m C)
(multivariateGaussian m_star C_star)).toReal` vanishes if and only if $m = m^*$ and $C = C^*$. -/
theorem toReal_klDiv_multivariateGaussian_eq_zero_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    (m m_star : Euc ι) {C C_star : Matrix ι ι ℝ} (hC : C.PosDef) (hC_star : C_star.PosDef) :
    (InformationTheory.klDiv
        (multivariateGaussian m C) (multivariateGaussian m_star C_star)).toReal = 0 ↔
      m = m_star ∧ C = C_star := by
  rw [ENNReal.toReal_eq_zero_iff,
    or_iff_left (InformationTheory.klDiv_multivariateGaussian_ne_top hC hC_star),
    klDiv_multivariateGaussian_eq_zero_iff m m_star hC hC_star]

end VariationalBayes

/-! ### 3. Offline and Online Parameterized Filter Recursions (Sections 2.1–2.2) -/

section OfflineRecursions

variable {α Θ obs : Type*}
variable (P_op : (α → ℝ) → (α → ℝ)) (A_param : Θ → obs → (α → ℝ) → (α → ℝ))
variable (L_obs : obs → α → ℝ) (p₀ : α → ℝ) (y : ℕ → obs)

/-- Offline $\theta$-parameterized filtering density recursion
$q_{j+1}(\theta) = \mathsf{A}_\theta(\mathsf{P}q_j(\theta); y^\dagger_{j+1})$. -/
def offlineFilterDensity (θ : Θ) : ℕ → (α → ℝ)
  | 0 => p₀
  | j + 1 => A_param θ (y (j + 1)) (P_op (offlineFilterDensity θ j))
/-- Initial density $q_0(\theta) = p_0$ of the offline parameterized filter recursion. -/
@[simp, grind =] theorem offlineFilterDensity_zero (θ : Θ) :
    offlineFilterDensity P_op A_param p₀ y θ 0 = p₀ := by rfl
/-- Step recursion $q_{j+1}(\theta) = \mathsf{A}_\theta(\mathsf{P}q_j(\theta); y^\dagger_{j+1})$
of the offline parameterized filter. -/
@[simp, grind =] theorem offlineFilterDensity_succ (θ : Θ) (j : ℕ) :
    offlineFilterDensity P_op A_param p₀ y θ (j + 1) =
      A_param θ (y (j + 1)) (P_op (offlineFilterDensity P_op A_param p₀ y θ j)) := by rfl

end OfflineRecursions

section OfflineObj

variable {α Θ obs : Type*} [MeasurableSpace α]
variable (P_op : (α → ℝ) → (α → ℝ)) (A_param : Θ → obs → (α → ℝ) → (α → ℝ))
variable (L_obs : obs → α → ℝ) (p₀ : α → ℝ) (y : ℕ → obs) (μ : Measure α)

/-- Single-step offline variational objective at assimilation step $j + 1$. -/
noncomputable def offlineStepObj (θ : Θ) (j : ℕ) : ℝ :=
  varBayesDensityObj (P_op (offlineFilterDensity P_op A_param p₀ y θ j)) (L_obs (y (j + 1)))
    (offlineFilterDensity P_op A_param p₀ y θ (j + 1)) μ
/-- Definitional unfolding of `offlineStepObj`. -/
theorem offlineStepObj_def (θ : Θ) (j : ℕ) :
    offlineStepObj P_op A_param L_obs p₀ y μ θ j =
      varBayesDensityObj (P_op (offlineFilterDensity P_op A_param p₀ y θ j)) (L_obs (y (j + 1)))
        (offlineFilterDensity P_op A_param p₀ y θ (j + 1)) μ := by rfl

/-- Cumulative $J$-step offline variational objective
$\mathsf{J}(\theta) = \sum_{j=1}^J \mathsf{J}_j(\theta)$. -/
noncomputable def offlineTotalObj (J : ℕ) (θ : Θ) : ℝ :=
  ∑ j ∈ Finset.range J, offlineStepObj P_op A_param L_obs p₀ y μ θ j
/-- Definitional unfolding of `offlineTotalObj`. -/
theorem offlineTotalObj_def (J : ℕ) (θ : Θ) :
    offlineTotalObj P_op A_param L_obs p₀ y μ J θ =
      ∑ j ∈ Finset.range J, offlineStepObj P_op A_param L_obs p₀ y μ θ j := by rfl
/-- At horizon $J = 0$, the cumulative offline objective is $0$. -/
@[simp, grind =] theorem offlineTotalObj_zero (θ : Θ) :
    offlineTotalObj P_op A_param L_obs p₀ y μ 0 θ = 0 := by simp [offlineTotalObj]
/-- At horizon $J = 1$, the cumulative offline objective equals $\mathsf{J}_1(\theta)$. -/
@[simp, grind =] theorem offlineTotalObj_one (θ : Θ) :
    offlineTotalObj P_op A_param L_obs p₀ y μ 1 θ =
      offlineStepObj P_op A_param L_obs p₀ y μ θ 0 := by simp [offlineTotalObj]

/-- **Single-Step ($J = 1$) Offline Global Optimality**: when $J = 1$, the forecast prior
$\mathsf{P}q_0(\theta) = \mathsf{P}p_0$ is independent of $\theta$, so any parameter $\theta^*$
realizing the exact Bayesian posterior at step $1$ is a global minimizer of
`offlineTotalObj P_op A_param L_obs p₀ y μ 1`. -/
theorem offlineTotalObj_one_min_at_exact {θ_star θ : Θ}
    (hexact : A_param θ_star (y 1) (P_op p₀) = bayesPosteriorDensity (P_op p₀) (L_obs (y 1)) μ)
    (hq_pos : ∀ u, 0 < A_param θ (y 1) (P_op p₀) u) (hp_pos : ∀ u, 0 < P_op p₀ u)
    (hL_pos : ∀ u, 0 < L_obs (y 1) u) (hZ : 0 < bayesEvidence (P_op p₀) (L_obs (y 1)) μ)
    (hq_int : Integrable (A_param θ (y 1) (P_op p₀)) μ)
    (hq_one : ∫ u, A_param θ (y 1) (P_op p₀) u ∂μ = 1)
    (hkl_int : Integrable (fun u ↦ Real.log (A_param θ (y 1) (P_op p₀) u / P_op p₀ u) *
      A_param θ (y 1) (P_op p₀) u) μ)
    (hL_int : Integrable (fun u ↦ Real.log (L_obs (y 1) u) * A_param θ (y 1) (P_op p₀) u) μ)
    (hLP_int : Integrable (fun u ↦ L_obs (y 1) u * P_op p₀ u) μ)
    (hL_post_int : Integrable (fun u ↦ Real.log (L_obs (y 1) u) *
      bayesPosteriorDensity (P_op p₀) (L_obs (y 1)) μ u) μ) :
    offlineTotalObj P_op A_param L_obs p₀ y μ 1 θ_star ≤
      offlineTotalObj P_op A_param L_obs p₀ y μ 1 θ := by
  rw [offlineTotalObj_one, offlineTotalObj_one, offlineStepObj_def, offlineStepObj_def,
    offlineFilterDensity_succ, offlineFilterDensity_succ, offlineFilterDensity_zero, hexact]
  exact varBayesDensityObj_bayesPosteriorDensity_le hq_pos hp_pos hL_pos hZ hq_int hq_one
    hkl_int hL_int hLP_int hL_post_int

/-- Evidence-corrected single-step offline objective
$\mathsf{J}_{j+1}^{\mathrm{corr}}(\theta) = \mathsf{J}_{j+1}(\theta) +
\log Z_{j+1}(\mathsf{P}q_j(\theta))$. -/
noncomputable def evidenceCorrectedOfflineStepObj (θ : Θ) (j : ℕ) : ℝ :=
  offlineStepObj P_op A_param L_obs p₀ y μ θ j +
    Real.log (bayesEvidence (P_op (offlineFilterDensity P_op A_param p₀ y θ j))
      (L_obs (y (j + 1))) μ)
/-- Definitional unfolding of `evidenceCorrectedOfflineStepObj`. -/
theorem evidenceCorrectedOfflineStepObj_def (θ : Θ) (j : ℕ) :
    evidenceCorrectedOfflineStepObj P_op A_param L_obs p₀ y μ θ j =
      offlineStepObj P_op A_param L_obs p₀ y μ θ j +
        Real.log (bayesEvidence (P_op (offlineFilterDensity P_op A_param p₀ y θ j))
          (L_obs (y (j + 1))) μ) := by rfl

/-- Evidence-corrected cumulative $J$-step offline objective
$\sum_{j=1}^J (\mathsf{J}_j(\theta) + \log Z_j(\mathsf{P}q_{j-1}(\theta)))$. -/
noncomputable def evidenceCorrectedOfflineTotalObj (J : ℕ) (θ : Θ) : ℝ :=
  ∑ j ∈ Finset.range J, evidenceCorrectedOfflineStepObj P_op A_param L_obs p₀ y μ θ j
/-- Definitional unfolding of `evidenceCorrectedOfflineTotalObj`. -/
theorem evidenceCorrectedOfflineTotalObj_def (J : ℕ) (θ : Θ) :
    evidenceCorrectedOfflineTotalObj P_op A_param L_obs p₀ y μ J θ =
      ∑ j ∈ Finset.range J, evidenceCorrectedOfflineStepObj P_op A_param L_obs p₀ y μ θ j := by rfl

/-- **Evidence-Corrected Multi-Step Offline Global Optimality**: for every horizon $J$,
if $\mathsf{A}_{\theta^*}(p; y) = \mathrm{bayesPosteriorDensity}\;p\;(L_{\mathrm{obs}}\;y)\;\mu$,
then $\theta^*$ is a global minimizer of
`evidenceCorrectedOfflineTotalObj P_op A_param L_obs p₀ y μ J`. -/
theorem evidenceCorrectedOfflineTotalObj_min_at_exact (J : ℕ) {θ_star θ : Θ}
    (hexact : ∀ j < J,
      A_param θ_star (y (j + 1)) (P_op (offlineFilterDensity P_op A_param p₀ y θ_star j)) =
        bayesPosteriorDensity (P_op (offlineFilterDensity P_op A_param p₀ y θ_star j))
          (L_obs (y (j + 1))) μ)
    (hstar_p_pos : ∀ j < J, ∀ u, 0 < P_op (offlineFilterDensity P_op A_param p₀ y θ_star j) u)
    (hstar_Z : ∀ j < J, 0 < bayesEvidence (P_op (offlineFilterDensity P_op A_param p₀ y θ_star j))
      (L_obs (y (j + 1))) μ)
    (hstar_LP_int : ∀ j < J, Integrable (fun u ↦ L_obs (y (j + 1)) u *
      P_op (offlineFilterDensity P_op A_param p₀ y θ_star j) u) μ)
    (hstar_L_post_int : ∀ j < J, Integrable (fun u ↦ Real.log (L_obs (y (j + 1)) u) *
      bayesPosteriorDensity (P_op (offlineFilterDensity P_op A_param p₀ y θ_star j))
        (L_obs (y (j + 1))) μ u) μ)
    (hL_pos : ∀ j < J, ∀ u, 0 < L_obs (y (j + 1)) u)
    (hq_pos : ∀ j < J, ∀ u, 0 < offlineFilterDensity P_op A_param p₀ y θ (j + 1) u)
    (hp_pos : ∀ j < J, ∀ u, 0 < P_op (offlineFilterDensity P_op A_param p₀ y θ j) u)
    (hZ : ∀ j < J, 0 < bayesEvidence (P_op (offlineFilterDensity P_op A_param p₀ y θ j))
      (L_obs (y (j + 1))) μ)
    (hq_int : ∀ j < J, Integrable (offlineFilterDensity P_op A_param p₀ y θ (j + 1)) μ)
    (hq_one : ∀ j < J, ∫ u, offlineFilterDensity P_op A_param p₀ y θ (j + 1) u ∂μ = 1)
    (hkl_int : ∀ j < J, Integrable (fun u ↦ Real.log
      (offlineFilterDensity P_op A_param p₀ y θ (j + 1) u /
        P_op (offlineFilterDensity P_op A_param p₀ y θ j) u) *
      offlineFilterDensity P_op A_param p₀ y θ (j + 1) u) μ)
    (hL_int : ∀ j < J, Integrable (fun u ↦ Real.log (L_obs (y (j + 1)) u) *
      offlineFilterDensity P_op A_param p₀ y θ (j + 1) u) μ)
    (hLP_int : ∀ j < J, Integrable (fun u ↦ L_obs (y (j + 1)) u *
      P_op (offlineFilterDensity P_op A_param p₀ y θ j) u) μ)
    (hL_post_int : ∀ j < J, Integrable (fun u ↦ Real.log (L_obs (y (j + 1)) u) *
      bayesPosteriorDensity (P_op (offlineFilterDensity P_op A_param p₀ y θ j))
        (L_obs (y (j + 1))) μ u) μ) :
    evidenceCorrectedOfflineTotalObj P_op A_param L_obs p₀ y μ J θ_star ≤
      evidenceCorrectedOfflineTotalObj P_op A_param L_obs p₀ y μ J θ := by
  rw [evidenceCorrectedOfflineTotalObj_def, evidenceCorrectedOfflineTotalObj_def]
  refine Finset.sum_le_sum fun j hj ↦ ?_
  have hjJ : j < J := Finset.mem_range.mp hj
  rw [evidenceCorrectedOfflineStepObj_def, evidenceCorrectedOfflineStepObj_def,
    offlineStepObj_def, offlineStepObj_def]
  have hstar_eq :
      varBayesDensityObj (P_op (offlineFilterDensity P_op A_param p₀ y θ_star j))
        (L_obs (y (j + 1))) (offlineFilterDensity P_op A_param p₀ y θ_star (j + 1)) μ =
      -Real.log (bayesEvidence (P_op (offlineFilterDensity P_op A_param p₀ y θ_star j))
        (L_obs (y (j + 1))) μ) := by
    rw [offlineFilterDensity_succ, hexact j hjJ]
    exact varBayesDensityObj_bayesPosteriorDensity (hstar_p_pos j hjJ) (hL_pos j hjJ)
      (hstar_Z j hjJ) (hstar_LP_int j hjJ) (hstar_L_post_int j hjJ)
  have hθ_ge :
      -Real.log (bayesEvidence (P_op (offlineFilterDensity P_op A_param p₀ y θ j))
        (L_obs (y (j + 1))) μ) ≤
      varBayesDensityObj (P_op (offlineFilterDensity P_op A_param p₀ y θ j))
        (L_obs (y (j + 1))) (offlineFilterDensity P_op A_param p₀ y θ (j + 1)) μ := by
    rw [← varBayesDensityObj_bayesPosteriorDensity (hp_pos j hjJ) (hL_pos j hjJ)
      (hZ j hjJ) (hLP_int j hjJ) (hL_post_int j hjJ)]
    exact varBayesDensityObj_bayesPosteriorDensity_le (hq_pos j hjJ) (hp_pos j hjJ)
      (hL_pos j hjJ) (hZ j hjJ) (hq_int j hjJ) (hq_one j hjJ) (hkl_int j hjJ)
      (hL_int j hjJ) (hLP_int j hjJ) (hL_post_int j hjJ)
  linarith

end OfflineObj

section OnlineAndExactRecovery

variable {α Θ obs : Type*}

/-- Exact offline filter recovery: if $\mathsf{A}_{\theta^*}(\cdot; y)$ coincides with the exact
Bayesian analysis operator $\mathsf{A}(\cdot; y)$ for all observations $y$, then the offline
parameterized recursion at $\theta^*$ recovers the exact filtering distribution $\Pi_j$. -/
theorem offlineFilterDensity_eq_exact
    {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (Ψ : Euc ι → Euc ι) (S : Matrix ι ι ℝ) (h : Euc ι → Euc κ) (Γ : Matrix κ κ ℝ)
    (A_param : Θ → Euc κ → (Euc ι → ℝ) → (Euc ι → ℝ)) (p₀ : Euc ι → ℝ) (y : ℕ → Euc κ)
    {θ_star : Θ} (hexact : ∀ obs_y p, A_param θ_star obs_y p = analysisOpDensity h Γ p obs_y)
    (j : ℕ) :
    offlineFilterDensity (predictionOpDensity Ψ S) A_param p₀ y θ_star j =
      exactFilterPosterior Ψ S h Γ p₀ y j := by
  induction j with
  | zero => rfl
  | succ k ih => rw [offlineFilterDensity_succ, ih, hexact, exactFilterPosterior_succ]

variable (P_op : (α → ℝ) → (α → ℝ)) (A_param : Θ → obs → (α → ℝ) → (α → ℝ))

/-- Online parameterized filtering step density
$q^*_{j+1}(\theta) = \mathsf{A}_\theta(\mathsf{P}q^*_j; y^\dagger_{j+1})$. -/
def onlineStepDensity (q_prev : α → ℝ) (y_curr : obs) (θ : Θ) : α → ℝ :=
  A_param θ y_curr (P_op q_prev)
/-- Definitional unfolding of `onlineStepDensity`. -/
theorem onlineStepDensity_def (q_prev : α → ℝ) (y_curr : obs) (θ : Θ) :
    onlineStepDensity P_op A_param q_prev y_curr θ = A_param θ y_curr (P_op q_prev) := by rfl
/-- Pointwise evaluation of `onlineStepDensity P_op A_param q_prev y_curr θ u`. -/
@[simp, grind =] theorem onlineStepDensity_apply (q_prev : α → ℝ) (y_curr : obs) (θ : Θ) (u : α) :
    onlineStepDensity P_op A_param q_prev y_curr θ u = A_param θ y_curr (P_op q_prev) u := by rfl

/-- Online per-step variational objective $\mathsf{J}_{j+1}^{\mathrm{online}}(\theta)$. -/
noncomputable def onlineStepObj [MeasurableSpace α] (L_obs : obs → α → ℝ) (q_prev : α → ℝ)
    (y_curr : obs) (μ : Measure α) (θ : Θ) : ℝ :=
  varBayesDensityObj (P_op q_prev) (L_obs y_curr)
    (onlineStepDensity P_op A_param q_prev y_curr θ) μ
/-- Definitional unfolding of `onlineStepObj`. -/
theorem onlineStepObj_def [MeasurableSpace α] (L_obs : obs → α → ℝ) (q_prev : α → ℝ) (y_curr : obs)
    (μ : Measure α) (θ : Θ) :
    onlineStepObj P_op A_param L_obs q_prev y_curr μ θ =
      varBayesDensityObj (P_op q_prev) (L_obs y_curr)
        (onlineStepDensity P_op A_param q_prev y_curr θ) μ := by rfl

/-- Online sequential filtering density recursion $q^*_j$ driven by a learned parameter sequence
$\theta^*_1, \theta^*_2, \ldots$. -/
def onlineFilterDensity (p₀ : α → ℝ) (y : ℕ → obs) (θ_seq : ℕ → Θ) : ℕ → (α → ℝ)
  | 0 => p₀
  | j + 1 =>
      onlineStepDensity P_op A_param
        (onlineFilterDensity p₀ y θ_seq j) (y (j + 1)) (θ_seq (j + 1))
/-- Initial condition $q^*_0 = p_0$ of the online filtering recursion. -/
@[simp, grind =] theorem onlineFilterDensity_zero (p₀ : α → ℝ) (y : ℕ → obs) (θ_seq : ℕ → Θ) :
    onlineFilterDensity P_op A_param p₀ y θ_seq 0 = p₀ := by rfl
/-- Step recursion $q^*_{j+1} = \mathsf{A}_{\theta^*_{j+1}}(\mathsf{P}q^*_j; y^\dagger_{j+1})$
of the online filtering recursion. -/
@[simp, grind =] theorem onlineFilterDensity_succ (p₀ : α → ℝ) (y : ℕ → obs)
    (θ_seq : ℕ → Θ) (j : ℕ) :
    onlineFilterDensity P_op A_param p₀ y θ_seq (j + 1) =
      onlineStepDensity P_op A_param
        (onlineFilterDensity P_op A_param p₀ y θ_seq j) (y (j + 1)) (θ_seq (j + 1)) := by rfl

/-- **Online Exact Filter Recovery** (Section 2.2): if the learned online parameters satisfy
$\mathsf{A}_{\theta^*_{j+1}}(\cdot; y) = \mathsf{A}(\cdot; y)$ at every step, then the online
filtering recursion recovers the exact Bayesian filtering posterior $\Pi_j$ for all $j$. -/
theorem onlineFilterDensity_eq_exact
    {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (Ψ : Euc ι → Euc ι) (S : Matrix ι ι ℝ) (h : Euc ι → Euc κ) (Γ : Matrix κ κ ℝ)
    (A_param : Θ → Euc κ → (Euc ι → ℝ) → (Euc ι → ℝ)) (p₀ : Euc ι → ℝ) (y : ℕ → Euc κ)
    {θ_seq : ℕ → Θ}
    (hexact : ∀ j obs_y p, A_param (θ_seq (j + 1)) obs_y p = analysisOpDensity h Γ p obs_y)
    (j : ℕ) :
    onlineFilterDensity (predictionOpDensity Ψ S) A_param p₀ y θ_seq j =
      exactFilterPosterior Ψ S h Γ p₀ y j := by
  induction j with
  | zero => rfl
  | succ k ih =>
      rw [onlineFilterDensity_succ, onlineStepDensity_def, ih, hexact, exactFilterPosterior_succ]

/-- **Online Per-Step Global Optimality**: in the online formulation, because $q^*_j$ is frozen
before optimizing $\mathsf{J}_{j+1}(\theta)$, any parameter $\theta^*$ realizing the exact Bayesian
posterior globally minimizes `onlineStepObj` at step $j + 1$. -/
theorem onlineStepObj_min_at_exact [MeasurableSpace α] (L_obs : obs → α → ℝ) (q_prev : α → ℝ)
    (y_curr : obs) (μ : Measure α) {θ_star θ : Θ}
    (hexact : A_param θ_star y_curr (P_op q_prev) =
      bayesPosteriorDensity (P_op q_prev) (L_obs y_curr) μ)
    (hq_pos : ∀ u, 0 < A_param θ y_curr (P_op q_prev) u) (hp_pos : ∀ u, 0 < P_op q_prev u)
    (hL_pos : ∀ u, 0 < L_obs y_curr u) (hZ : 0 < bayesEvidence (P_op q_prev) (L_obs y_curr) μ)
    (hq_int : Integrable (A_param θ y_curr (P_op q_prev)) μ)
    (hq_one : ∫ u, A_param θ y_curr (P_op q_prev) u ∂μ = 1)
    (hkl_int : Integrable (fun u ↦ Real.log (A_param θ y_curr (P_op q_prev) u / P_op q_prev u) *
      A_param θ y_curr (P_op q_prev) u) μ)
    (hL_int : Integrable (fun u ↦ Real.log (L_obs y_curr u) *
      A_param θ y_curr (P_op q_prev) u) μ)
    (hLP_int : Integrable (fun u ↦ L_obs y_curr u * P_op q_prev u) μ)
    (hL_post_int : Integrable (fun u ↦ Real.log (L_obs y_curr u) *
      bayesPosteriorDensity (P_op q_prev) (L_obs y_curr) μ u) μ) :
    onlineStepObj P_op A_param L_obs q_prev y_curr μ θ_star ≤
      onlineStepObj P_op A_param L_obs q_prev y_curr μ θ := by
  rw [onlineStepObj_def, onlineStepObj_def, onlineStepDensity_def, onlineStepDensity_def, hexact]
  exact varBayesDensityObj_bayesPosteriorDensity_le hq_pos hp_pos hL_pos hZ hq_int hq_one
    hkl_int hL_int hLP_int hL_post_int

/-- Time-averaged online parameter $\bar{\theta}^* = \frac{1}{J} \sum_{j=1}^J \theta^*_j$. -/
noncomputable def onlineAvgParam [AddCommGroup Θ] [Module ℝ Θ] (J : ℕ) (θ_seq : ℕ → Θ) : Θ :=
  (J : ℝ)⁻¹ • ∑ j ∈ Finset.range J, θ_seq (j + 1)
/-- Definitional unfolding of `onlineAvgParam`. -/
theorem onlineAvgParam_def [AddCommGroup Θ] [Module ℝ Θ] (J : ℕ) (θ_seq : ℕ → Θ) :
    onlineAvgParam J θ_seq = (J : ℝ)⁻¹ • ∑ j ∈ Finset.range J, θ_seq (j + 1) := by rfl

/-- If every online step recovers the same exact parameter $\theta^*_j = \theta^*$ for
$1 \le j \le J$ ($J > 0$), then `onlineAvgParam J θ_seq = θ_star`. -/
theorem onlineAvgParam_const [AddCommGroup Θ] [Module ℝ Θ] {J : ℕ} (hJ : 0 < J)
    {θ_seq : ℕ → Θ} {θ_star : Θ} (hconst : ∀ j < J, θ_seq (j + 1) = θ_star) :
    onlineAvgParam J θ_seq = θ_star := by
  have hsum : ∑ j ∈ Finset.range J, θ_seq (j + 1) = ∑ _j ∈ Finset.range J, θ_star :=
    Finset.sum_congr rfl fun j hj ↦ hconst j (Finset.mem_range.mp hj)
  rw [onlineAvgParam_def, hsum, Finset.sum_const, Finset.card_range,
    ← Nat.cast_smul_eq_nsmul ℝ J θ_star, smul_smul,
    inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hJ.ne'), one_smul]

end OnlineAndExactRecovery

/-! ### 4. Sample-Based Formulation, Gaussian KL, and Gaussian Projection (Section 2.3) -/

section SampleBasedAndGaussianKL

/-- Empirical measure $\frac{1}{N} \sum_{n=1}^N \delta_{v^{(n)}}$ of an $N$-particle ensemble
$v : \mathrm{Fin}\;N \to \alpha$. -/
noncomputable def empiricalMeasure {α : Type*} [MeasurableSpace α] {N : ℕ} (v : Fin N → α) :
    Measure α := (N : ℝ≥0∞)⁻¹ • ∑ n : Fin N, Measure.dirac (v n)
/-- Definitional unfolding of `empiricalMeasure`. -/
theorem empiricalMeasure_def {α : Type*} [MeasurableSpace α] {N : ℕ} (v : Fin N → α) :
    empiricalMeasure v = (N : ℝ≥0∞)⁻¹ • ∑ n : Fin N, Measure.dirac (v n) := by rfl
/-- Equivalence between `empiricalMeasure` and `TauCeti.Probability.empiricalFiniteMeasure`. -/
theorem empiricalMeasure_eq_empiricalFiniteMeasure {α : Type*} [MeasurableSpace α] {N : ℕ}
    (v : Fin N → α) :
    empiricalMeasure v = (TauCeti.Probability.empiricalFiniteMeasure v : Measure α) := by
  rw [empiricalMeasure_def, TauCeti.Probability.empiricalFiniteMeasure_toMeasure,
    Fintype.card_fin, Finset.smul_sum]
/-- For $N > 0$, `empiricalMeasure v` is a Borel probability measure. -/
theorem isProbabilityMeasure_empiricalMeasure {α : Type*} [MeasurableSpace α] {N : ℕ}
    (hN : 0 < N) (v : Fin N → α) : IsProbabilityMeasure (empiricalMeasure v) := by
  have _ : Nonempty (Fin N) := Fin.pos_iff_nonempty.mp hN
  rw [empiricalMeasure_eq_empiricalFiniteMeasure]; infer_instance
/-- Permutation invariance of `empiricalMeasure`. -/
theorem empiricalMeasure_comp_perm {α : Type*} [MeasurableSpace α] {N : ℕ}
    (σ : Equiv.Perm (Fin N)) (v : Fin N → α) :
    empiricalMeasure (v ∘ σ) = empiricalMeasure v := by
  rw [empiricalMeasure_eq_empiricalFiniteMeasure, empiricalMeasure_eq_empiricalFiniteMeasure,
    TauCeti.Probability.empiricalFiniteMeasure_comp_equiv σ v]

/-- Pushforward of an $N$-sample empirical measure under a measurable parameterized transport map
$T_\theta(\cdot; y)$ equals the empirical measure of the transported ensemble. -/
theorem map_empiricalMeasure_transport {α Θ obs : Type*} [MeasurableSpace α] {N : ℕ}
    (T : Θ → obs → α → α) (θ : Θ) (y : obs) (hT : Measurable (T θ y)) (v : Fin N → α) :
    (empiricalMeasure v).map (T θ y) = empiricalMeasure (fun n ↦ T θ y (v n)) := by
  rw [empiricalMeasure_eq_empiricalFiniteMeasure, empiricalMeasure_eq_empiricalFiniteMeasure]
  exact congrArg FiniteMeasure.toMeasure (TauCeti.Probability.map_empiricalFiniteMeasure hT v)

/-- Empirical expectation of a strongly measurable observable against `empiricalMeasure v`. -/
theorem integral_empiricalMeasure {α : Type*} [MeasurableSpace α] {N : ℕ}
    (v : Fin N → α) {f : α → ℝ} (hf : StronglyMeasurable f) :
    ∫ x, f x ∂(empiricalMeasure v) = (N : ℝ)⁻¹ * ∑ n : Fin N, f (v n) := by
  rw [empiricalMeasure_eq_empiricalFiniteMeasure,
    TauCeti.Probability.integral_empiricalFiniteMeasure hf, Fintype.card_fin, smul_eq_mul]

/-- Sample-based negative log-likelihood expectation identity for a measurable likelihood $L$. -/
theorem neg_integral_log_empiricalMeasure {α : Type*} [MeasurableSpace α] {N : ℕ}
    (v : Fin N → α) {L : α → ℝ} (hL : Measurable L) :
    -∫ x, Real.log (L x) ∂(empiricalMeasure v) =
      -((N : ℝ)⁻¹ * ∑ n : Fin N, Real.log (L (v n))) := by
  rw [integral_empiricalMeasure v (f := fun x ↦ Real.log (L x))
    (Real.measurable_log.comp hL).stronglyMeasurable]

variable {ι : Type*} [Fintype ι]

private lemma memLp_two_id_empiricalMeasure_aux {N : ℕ} (hN : 0 < N) (E : Fin N → Euc ι) :
    MemLp (id : Euc ι → Euc ι) 2 (empiricalMeasure E) := by
  rw [memLp_two_iff_integrable_sq_norm aestronglyMeasurable_id]
  have hcont : Continuous (fun x : Euc ι ↦ ‖x‖ ^ 2) := continuous_norm.pow 2
  refine ⟨hcont.stronglyMeasurable.aestronglyMeasurable, ?_⟩
  rw [HasFiniteIntegral, empiricalMeasure_eq_empiricalFiniteMeasure]
  simp only [id_eq]
  rw [TauCeti.Probability.lintegral_empiricalFiniteMeasure
    (f := fun x : Euc ι ↦ ‖‖x‖ ^ 2‖ₑ) hcont.measurable.eNorm, Fintype.card_fin]
  exact ENNReal.mul_lt_top (ENNReal.inv_lt_top.mpr (Nat.cast_pos.mpr hN))
    (ENNReal.sum_lt_top.mpr fun _ _ ↦ eNorm_lt_top)

variable [DecidableEq ι]

/-- Closed-form Kullback–Leibler divergence between two multivariate Gaussian distributions
$\mathcal{N}(m_1, C_1)$ and $\mathcal{N}(m_2, C_2)$ on `EuclideanSpace ℝ ι`. -/
noncomputable def gaussianKLDiv (m₁ : Euc ι) (C₁ : Matrix ι ι ℝ) (m₂ : Euc ι)
    (C₂ : Matrix ι ι ℝ) : ℝ :=
  2⁻¹ * (Real.log (C₂.det / C₁.det) - (Fintype.card ι : ℝ) +
    (C₂⁻¹ * C₁).trace + covNormSq C₂ (m₂ - m₁))
/-- Definitional unfolding of `gaussianKLDiv`. -/
theorem gaussianKLDiv_def (m₁ : Euc ι) (C₁ : Matrix ι ι ℝ) (m₂ : Euc ι) (C₂ : Matrix ι ι ℝ) :
    gaussianKLDiv m₁ C₁ m₂ C₂ =
      2⁻¹ * (Real.log (C₂.det / C₁.det) - (Fintype.card ι : ℝ) +
        (C₂⁻¹ * C₁).trace + covNormSq C₂ (m₂ - m₁)) := by rfl

/-- Exact agreement between `gaussianKLDiv` and
`(InformationTheory.klDiv (multivariateGaussian m₁ C₁) (multivariateGaussian m₂ C₂)).toReal`
for positive-definite covariance matrices $C_1, C_2$. -/
theorem toReal_klDiv_multivariateGaussian_eq_gaussianKLDiv
    (m₁ : Euc ι) {C₁ : Matrix ι ι ℝ} (hC₁ : C₁.PosDef)
    (m₂ : Euc ι) {C₂ : Matrix ι ι ℝ} (hC₂ : C₂.PosDef) :
    (InformationTheory.klDiv
        (multivariateGaussian m₁ C₁) (multivariateGaussian m₂ C₂)).toReal =
      gaussianKLDiv m₁ C₁ m₂ C₂ :=
  InformationTheory.toReal_klDiv_multivariateGaussian m₁ m₂ hC₁ hC₂

/-- Non-negativity of `gaussianKLDiv m₁ C₁ m₂ C₂` for positive-definite $C_1, C_2$. -/
theorem gaussianKLDiv_nonneg (m₁ : Euc ι) {C₁ : Matrix ι ι ℝ} (hC₁ : C₁.PosDef)
    (m₂ : Euc ι) {C₂ : Matrix ι ι ℝ} (hC₂ : C₂.PosDef) : 0 ≤ gaussianKLDiv m₁ C₁ m₂ C₂ := by
  rw [← toReal_klDiv_multivariateGaussian_eq_gaussianKLDiv m₁ hC₁ m₂ hC₂]
  exact ENNReal.toReal_nonneg

/-- Self-vanishing `gaussianKLDiv m C m C = 0` for positive-definite $C$. -/
@[simp, grind =] theorem gaussianKLDiv_self (m : Euc ι) {C : Matrix ι ι ℝ} (hC : C.PosDef) :
    gaussianKLDiv m C m C = 0 := by
  rw [← toReal_klDiv_multivariateGaussian_eq_gaussianKLDiv m hC m hC,
    InformationTheory.klDiv_self, ENNReal.toReal_zero]

/-- For positive-definite $C_1, C_2$, `gaussianKLDiv m₁ C₁ m₂ C₂ = 0` iff $m_1 = m_2$ and
$C_1 = C_2$. -/
theorem gaussianKLDiv_eq_zero_iff (m₁ : Euc ι) {C₁ : Matrix ι ι ℝ} (hC₁ : C₁.PosDef)
    (m₂ : Euc ι) {C₂ : Matrix ι ι ℝ} (hC₂ : C₂.PosDef) :
    gaussianKLDiv m₁ C₁ m₂ C₂ = 0 ↔ m₁ = m₂ ∧ C₁ = C₂ := by
  rw [← toReal_klDiv_multivariateGaussian_eq_gaussianKLDiv m₁ hC₁ m₂ hC₂,
    toReal_klDiv_multivariateGaussian_eq_zero_iff m₁ m₂ hC₁ hC₂]

/-- Equal-covariance specialization of `gaussianKLDiv`. -/
theorem gaussianKLDiv_same_cov (m₁ m₂ : Euc ι) {C : Matrix ι ι ℝ} (hC : C.PosDef) :
    gaussianKLDiv m₁ C m₂ C = 2⁻¹ * covNormSq C (m₂ - m₁) := by
  rw [← toReal_klDiv_multivariateGaussian_eq_gaussianKLDiv m₁ hC m₂ hC,
    InformationTheory.toReal_klDiv_multivariateGaussian_same_cov m₁ m₂ hC, covNormSq_apply]

/-- Gaussian projection density estimator $\mathcal{D}$ mapping an $N$-particle ensemble `E` to
the multivariate Gaussian distribution with its empirical mean and empirical covariance matrix. -/
noncomputable def gaussianProjection {N : ℕ} (E : Fin N → Euc ι) : Measure (Euc ι) :=
  multivariateGaussian (∫ x, x ∂(empiricalMeasure E)) (TauCeti.covMatrix (empiricalMeasure E))
/-- Definitional unfolding of `gaussianProjection`. -/
theorem gaussianProjection_def {N : ℕ} (E : Fin N → Euc ι) :
    gaussianProjection E =
      multivariateGaussian (∫ x, x ∂(empiricalMeasure E))
        (TauCeti.covMatrix (empiricalMeasure E)) := by rfl

/-- Permutation invariance of Gaussian projection:
$\mathcal{D}(E \circ \sigma) = \mathcal{D}(E)$. -/
theorem gaussianProjection_comp_perm {N : ℕ} (σ : Equiv.Perm (Fin N)) (E : Fin N → Euc ι) :
    gaussianProjection (E ∘ σ) = gaussianProjection E := by
  rw [gaussianProjection_def, gaussianProjection_def, empiricalMeasure_comp_perm]

/-- **Gaussian M-Projection KL Optimality**: for any square-integrable probability measure $P$
with positive-definite covariance matrix, the moment-matched Gaussian
$\mathcal{N}(\mathbb{E}[P], \mathrm{Cov}(P))$ minimizes $\mathsf{D}_{\mathrm{KL}}(P \| \cdot)$
over all nondegenerate Gaussian distributions $\mathcal{N}(m_0, S_0)$. -/
theorem klDiv_gaussianProjection_le {P : Measure (Euc ι)} [IsProbabilityMeasure P]
    (hP : MemLp id 2 P) (hS : (TauCeti.covMatrix P).PosDef)
    (m₀ : Euc ι) {S₀ : Matrix ι ι ℝ} (hS₀ : S₀.PosDef) :
    InformationTheory.klDiv P
        (multivariateGaussian (∫ x, x ∂P) (TauCeti.covMatrix P)) ≤
      InformationTheory.klDiv P (multivariateGaussian m₀ S₀) := by
  rw [InformationTheory.klDiv_eq_klDiv_multivariateGaussian_covMatrix_add hP hS m₀ hS₀]
  exact le_self_add

/-- **Uniqueness of Gaussian M-Projection**: when
$\mathsf{D}_{\mathrm{KL}}(P \| \mathcal{N}(\mathbb{E}[P], \mathrm{Cov}(P))) < \infty$,
a nondegenerate Gaussian $\mathcal{N}(m_0, S_0)$ achieves the minimum KL divergence from $P$
if and only if $m_0 = \mathbb{E}[P]$ and $S_0 = \mathrm{Cov}(P)$. -/
theorem klDiv_gaussianProjection_eq_iff {P : Measure (Euc ι)} [IsProbabilityMeasure P]
    (hP : MemLp id 2 P) (hS : (TauCeti.covMatrix P).PosDef)
    (hfin : InformationTheory.klDiv P
      (multivariateGaussian (∫ x, x ∂P) (TauCeti.covMatrix P)) ≠ ∞)
    (m₀ : Euc ι) {S₀ : Matrix ι ι ℝ} (hS₀ : S₀.PosDef) :
    InformationTheory.klDiv P (multivariateGaussian m₀ S₀) =
        InformationTheory.klDiv P
          (multivariateGaussian (∫ x, x ∂P) (TauCeti.covMatrix P)) ↔
      m₀ = ∫ x, x ∂P ∧ S₀ = TauCeti.covMatrix P := by
  rw [InformationTheory.klDiv_eq_klDiv_multivariateGaussian_covMatrix_add hP hS m₀ hS₀]
  nth_rw 2 [← add_zero (InformationTheory.klDiv P
    (multivariateGaussian (∫ x, x ∂P) (TauCeti.covMatrix P)))]
  rw [ENNReal.add_right_inj hfin,
    klDiv_multivariateGaussian_eq_zero_iff (∫ x, x ∂P) m₀ hS hS₀]
  exact ⟨fun ⟨hm, hC⟩ ↦ ⟨hm.symm, hC.symm⟩, fun ⟨hm, hC⟩ ↦ ⟨hm.symm, hC.symm⟩⟩

/-- Excess expected Gaussian negative log-likelihood equals `gaussianKLDiv`: for any
square-integrable probability measure $P$ with positive-definite covariance matrix,
$(-\mathbb{E}_P[\log \mathcal{N}(\cdot; m_0, S_0)]) -
(-\mathbb{E}_P[\log \mathcal{N}(\cdot; \mathbb{E}[P], \mathrm{Cov}(P))]) =
\mathsf{D}_{\mathrm{KL}}(\mathcal{N}(\mathbb{E}[P], \mathrm{Cov}(P)) \|
\mathcal{N}(m_0, S_0))$. -/
theorem neg_integral_log_multivariateGaussianPDFReal_sub_eq_gaussianKLDiv
    {P : Measure (Euc ι)} [IsProbabilityMeasure P] (hP : MemLp id 2 P)
    (hS : (TauCeti.covMatrix P).PosDef) (m₀ : Euc ι) {S₀ : Matrix ι ι ℝ} (hS₀ : S₀.PosDef) :
    (-∫ x, Real.log (multivariateGaussianPDFReal m₀ S₀ x) ∂P) -
        (-∫ x, Real.log (multivariateGaussianPDFReal
          (∫ y, y ∂P) (TauCeti.covMatrix P) x) ∂P) =
      gaussianKLDiv (∫ y, y ∂P) (TauCeti.covMatrix P) m₀ S₀ := by
  have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
  have heval : ∀ (m : Euc ι) {C : Matrix ι ι ℝ} (hC : C.PosDef),
      -∫ x, Real.log (multivariateGaussianPDFReal m C x) ∂P =
        (Fintype.card ι : ℝ) / 2 * Real.log (2 * Real.pi) + 2⁻¹ * Real.log C.det +
          2⁻¹ * ((C⁻¹ * TauCeti.covMatrix P).trace + covNormSq C (m - ∫ y, y ∂P)) := by
    intro m C hC
    have hpt : (fun x : Euc ι ↦ Real.log (multivariateGaussianPDFReal m C x)) =
        fun x ↦ -((Fintype.card ι : ℝ) / 2 * Real.log (2 * Real.pi) + 2⁻¹ * Real.log C.det) -
          2⁻¹ * ⟪x - m, C⁻¹.toEuclideanLin (x - m)⟫ := funext fun x ↦ by
      rw [multivariateGaussianPDFReal_def]; dsimp only
      rw [Real.log_mul
          (mul_pos (Real.rpow_pos_of_pos h2pi _) (Real.rpow_pos_of_pos hC.det_pos _)).ne'
          (Real.exp_pos _).ne',
        Real.log_mul (Real.rpow_pos_of_pos h2pi _).ne' (Real.rpow_pos_of_pos hC.det_pos _).ne',
        Real.log_rpow h2pi, Real.log_rpow hC.det_pos, Real.log_exp]; ring
    have hquad := InformationTheory.integrable_inner_toEuclideanLin_sub_of_memLp_two hP C⁻¹ m
    rw [hpt, integral_sub (integrable_const _) (hquad.const_mul _),
      integral_const, probReal_univ, one_smul, integral_const_mul,
      InformationTheory.integral_inner_toEuclideanLin_sub_eq_trace_add hP hC.inv.isHermitian m,
      ← covNormSq_apply, covNormSq_sub_comm]; ring
  have hS_inv_mul : (TauCeti.covMatrix P)⁻¹ * TauCeti.covMatrix P = 1 :=
    Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hS.det_pos.ne')
  rw [heval m₀ hS₀, heval (∫ y, y ∂P) hS, hS_inv_mul, Matrix.trace_one, sub_self, covNormSq_zero,
    add_zero, gaussianKLDiv_def, Real.log_div hS₀.det_pos.ne' hS.det_pos.ne']; ring

private lemma empirical_neg_meanLogLik_sub_eq_gaussianKLDiv {N : ℕ} (hN : 0 < N)
    (E : Fin N → Euc ι) (hS : (TauCeti.covMatrix (empiricalMeasure E)).PosDef)
    (m₀ : Euc ι) {S₀ : Matrix ι ι ℝ} (hS₀ : S₀.PosDef) :
    -((N : ℝ)⁻¹ * ∑ n : Fin N, Real.log (multivariateGaussianPDFReal m₀ S₀ (E n))) -
        (-((N : ℝ)⁻¹ * ∑ n : Fin N, Real.log (multivariateGaussianPDFReal
          (∫ x, x ∂(empiricalMeasure E)) (TauCeti.covMatrix (empiricalMeasure E)) (E n)))) =
      gaussianKLDiv (∫ x, x ∂(empiricalMeasure E)) (TauCeti.covMatrix (empiricalMeasure E))
        m₀ S₀ := by
  have _ : IsProbabilityMeasure (empiricalMeasure E) := isProbabilityMeasure_empiricalMeasure hN E
  have hdiff := neg_integral_log_multivariateGaussianPDFReal_sub_eq_gaussianKLDiv
    (memLp_two_id_empiricalMeasure_aux hN E) hS m₀ hS₀
  have h1 := integral_empiricalMeasure E
    (f := fun x ↦ Real.log (multivariateGaussianPDFReal m₀ S₀ x))
    (Real.measurable_log.comp (measurable_multivariateGaussianPDFReal m₀ S₀)).stronglyMeasurable
  have h2 := integral_empiricalMeasure E
    (f := fun x ↦ Real.log (multivariateGaussianPDFReal
      (∫ y, y ∂(empiricalMeasure E)) (TauCeti.covMatrix (empiricalMeasure E)) x))
    (Real.measurable_log.comp (measurable_multivariateGaussianPDFReal _ _)).stronglyMeasurable
  rw [h1, h2] at hdiff; exact hdiff

/-- **Maximum Likelihood Optimality of Gaussian Projection**: on any nonempty $N$-particle
ensemble `E` with positive-definite empirical covariance matrix, the empirical mean and covariance
defining `gaussianProjection E` maximize the average Gaussian log-likelihood over all
nondegenerate Gaussian distributions $\mathcal{N}(m_0, S_0)$. -/
theorem gaussianProjection_mle {N : ℕ} (hN : 0 < N) (E : Fin N → Euc ι)
    (hS : (TauCeti.covMatrix (empiricalMeasure E)).PosDef)
    (m₀ : Euc ι) {S₀ : Matrix ι ι ℝ} (hS₀ : S₀.PosDef) :
    (N : ℝ)⁻¹ * ∑ n : Fin N, Real.log (multivariateGaussianPDFReal m₀ S₀ (E n)) ≤
      (N : ℝ)⁻¹ * ∑ n : Fin N, Real.log (multivariateGaussianPDFReal
        (∫ x, x ∂(empiricalMeasure E)) (TauCeti.covMatrix (empiricalMeasure E)) (E n)) := by
  have hdiff := empirical_neg_meanLogLik_sub_eq_gaussianKLDiv hN E hS m₀ hS₀
  have hkl := gaussianKLDiv_nonneg (∫ x, x ∂(empiricalMeasure E)) hS m₀ hS₀
  linarith

/-- **Unique Attainment of the Gaussian Projection MLE**: the empirical mean and empirical
covariance uniquely maximize the sample Gaussian log-likelihood over all nondegenerate Gaussian
distributions $\mathcal{N}(m_0, S_0)$. -/
theorem gaussianProjection_mle_eq_iff {N : ℕ} (hN : 0 < N) (E : Fin N → Euc ι)
    (hS : (TauCeti.covMatrix (empiricalMeasure E)).PosDef)
    (m₀ : Euc ι) {S₀ : Matrix ι ι ℝ} (hS₀ : S₀.PosDef) :
    (N : ℝ)⁻¹ * ∑ n : Fin N, Real.log (multivariateGaussianPDFReal m₀ S₀ (E n)) =
        (N : ℝ)⁻¹ * ∑ n : Fin N, Real.log (multivariateGaussianPDFReal
          (∫ x, x ∂(empiricalMeasure E)) (TauCeti.covMatrix (empiricalMeasure E)) (E n)) ↔
      m₀ = ∫ x, x ∂(empiricalMeasure E) ∧ S₀ = TauCeti.covMatrix (empiricalMeasure E) := by
  have hdiff := empirical_neg_meanLogLik_sub_eq_gaussianKLDiv hN E hS m₀ hS₀
  have heq : ((N : ℝ)⁻¹ * ∑ n : Fin N, Real.log (multivariateGaussianPDFReal m₀ S₀ (E n)) =
      (N : ℝ)⁻¹ * ∑ n : Fin N, Real.log (multivariateGaussianPDFReal
        (∫ x, x ∂(empiricalMeasure E)) (TauCeti.covMatrix (empiricalMeasure E)) (E n))) ↔
      gaussianKLDiv (∫ x, x ∂(empiricalMeasure E)) (TauCeti.covMatrix (empiricalMeasure E))
        m₀ S₀ = 0 := by
    constructor <;> intro h <;> linarith
  rw [heq, gaussianKLDiv_eq_zero_iff (∫ x, x ∂(empiricalMeasure E)) hS m₀ hS₀]
  exact ⟨fun ⟨hm, hC⟩ ↦ ⟨hm.symm, hC.symm⟩, fun ⟨hm, hC⟩ ↦ ⟨hm.symm, hC.symm⟩⟩

/-- Sample-based single-step variational objective obtained by replacing the empirical measures
in the KL divergence term with their Gaussian projections $\mathcal{D}$ and integrating the
observation log-likelihood against the analysis empirical measure `empiricalMeasure E_ana`. -/
noncomputable def sampleOfflineStepObj {N : ℕ} (L : Euc ι → ℝ) (E_ana E_fore : Fin N → Euc ι) :
    ℝ :=
  (InformationTheory.klDiv (gaussianProjection E_ana) (gaussianProjection E_fore)).toReal -
    ∫ x, Real.log (L x) ∂(empiricalMeasure E_ana)
/-- Definitional unfolding of `sampleOfflineStepObj`. -/
theorem sampleOfflineStepObj_def {N : ℕ} (L : Euc ι → ℝ) (E_ana E_fore : Fin N → Euc ι) :
    sampleOfflineStepObj L E_ana E_fore =
      (InformationTheory.klDiv (gaussianProjection E_ana) (gaussianProjection E_fore)).toReal -
        ∫ x, Real.log (L x) ∂(empiricalMeasure E_ana) := by rfl

/-- **Closed-Form Sample-Based Replacement Objective** (Section 2.3): for any nonempty
$N$-particle ensembles `E_ana`, `E_fore` with positive-definite empirical covariance matrices and
any measurable observation likelihood `L`, `sampleOfflineStepObj L E_ana E_fore` equals the
closed-form `gaussianKLDiv` between their empirical moments minus the sample mean log-likelihood
$\frac{1}{N} \sum_{n=1}^N \log L(E_{\mathrm{ana}}^{(n)})$. -/
theorem sampleOfflineStepObj_eq_gaussianKLDiv_sub_mean_log {N : ℕ} (hN : 0 < N)
    {L : Euc ι → ℝ} (hL : Measurable L) (E_ana E_fore : Fin N → Euc ι)
    (hS_ana : (TauCeti.covMatrix (empiricalMeasure E_ana)).PosDef)
    (hS_fore : (TauCeti.covMatrix (empiricalMeasure E_fore)).PosDef) :
    sampleOfflineStepObj L E_ana E_fore =
      gaussianKLDiv (∫ x, x ∂(empiricalMeasure E_ana))
          (TauCeti.covMatrix (empiricalMeasure E_ana))
          (∫ x, x ∂(empiricalMeasure E_fore))
          (TauCeti.covMatrix (empiricalMeasure E_fore)) -
        (N : ℝ)⁻¹ * ∑ n : Fin N, Real.log (L (E_ana n)) := by
  have _ : IsProbabilityMeasure (empiricalMeasure E_ana) :=
    isProbabilityMeasure_empiricalMeasure hN E_ana
  rw [sampleOfflineStepObj_def, gaussianProjection_def, gaussianProjection_def,
    toReal_klDiv_multivariateGaussian_eq_gaussianKLDiv _ hS_ana _ hS_fore,
    integral_empiricalMeasure E_ana (f := fun x ↦ Real.log (L x))
      (Real.measurable_log.comp hL).stronglyMeasurable]

end SampleBasedAndGaussianKL

section EmpiricalMoments

variable {ι : Type*} [Fintype ι]

/-- The expectation of the identity under `empiricalMeasure E` equals the sample mean
$\frac{1}{N} \sum_{n=1}^N E_n$. -/
theorem integral_id_empiricalMeasure {N : ℕ} (E : Fin N → Euc ι) :
    ∫ x, x ∂(empiricalMeasure E) = (N : ℝ)⁻¹ • ∑ n : Fin N, E n := by
  rw [empiricalMeasure_eq_empiricalFiniteMeasure,
    TauCeti.Probability.integral_empiricalFiniteMeasure (f := fun x : Euc ι ↦ x)
      stronglyMeasurable_id,
    Fintype.card_fin]

/-- Entrywise formula for the empirical covariance matrix `TauCeti.covMatrix (empiricalMeasure E)`:
its $(i, j)$ entry equals $\frac{1}{N} \sum_{n=1}^N (E_n)_i - \bar{E}_i$ times
$(E_n)_j - \bar{E}_j$. -/
theorem covMatrix_empiricalMeasure_apply {N : ℕ} (E : Fin N → Euc ι) (i j : ι) :
    TauCeti.covMatrix (empiricalMeasure E) i j =
      (N : ℝ)⁻¹ * ∑ n : Fin N,
        ((E n).ofLp i - (∫ x, x ∂(empiricalMeasure E)).ofLp i) *
          ((E n).ofLp j - (∫ x, x ∂(empiricalMeasure E)).ofLp j) := by
  have hmean : ∀ k : ι, ∫ x : Euc ι, x.ofLp k ∂(empiricalMeasure E) =
      (∫ x, x ∂(empiricalMeasure E)).ofLp k := fun k ↦ by
    have hproj : StronglyMeasurable (fun x : Euc ι ↦ x.ofLp k) :=
      (EuclideanSpace.proj k).continuous.stronglyMeasurable
    rw [integral_empiricalMeasure E hproj, integral_id_empiricalMeasure,
      PiLp.smul_apply, smul_eq_mul]
    congr 1
    exact (map_sum (EuclideanSpace.proj k) E Finset.univ).symm
  have hcont : Continuous (fun x : Euc ι ↦
      (x.ofLp i - ∫ y, y.ofLp i ∂(empiricalMeasure E)) *
        (x.ofLp j - ∫ y, y.ofLp j ∂(empiricalMeasure E))) :=
    ((EuclideanSpace.proj i).continuous.sub continuous_const).mul
      ((EuclideanSpace.proj j).continuous.sub continuous_const)
  rw [TauCeti.covMatrix_apply, covariance, integral_empiricalMeasure E hcont.stronglyMeasurable]
  simp only [hmean]

end EmpiricalMoments

/-- `TauCeti.covMatrix (empiricalMeasure E)` agrees identically with the centered empirical
ensemble covariance matrix `ProbabilityTheory.centeredEnsembleCov`. -/
theorem covMatrix_empiricalMeasure_eq_centeredEnsembleCov {ι : Type*} [Finite ι] {N : ℕ}
    (E : Fin N → Euc ι) :
    TauCeti.covMatrix (empiricalMeasure E) =
      ProbabilityTheory.centeredEnsembleCov (fun n ↦ (E n).ofLp) := by
  have := Fintype.ofFinite ι
  ext i j
  rw [covMatrix_empiricalMeasure_apply, ProbabilityTheory.centeredEnsembleCov_apply,
    integral_id_empiricalMeasure]
  have hsum : ∀ k : ι, ((N : ℝ)⁻¹ • ∑ n : Fin N, E n).ofLp k =
      (N : ℝ)⁻¹ * ∑ n : Fin N, (E n).ofLp k := fun k ↦ by
    rw [PiLp.smul_apply, smul_eq_mul]
    congr 1
    exact map_sum (EuclideanSpace.proj k) E Finset.univ
  simp only [ProbabilityTheory.ensembleMean_apply, hsum]

end Papers.arxiv_2406_18066
