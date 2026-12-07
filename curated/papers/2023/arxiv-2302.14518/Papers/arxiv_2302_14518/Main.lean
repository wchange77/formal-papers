module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ibrahim Issa, Amedeo Roberto Esposito,
   Michael Gastpar, "Generalization Error Bounds for Noisy, Iterative Algorithms via Maximal
   Leakage", arXiv:2302.14518 (v1), https://arxiv.org/abs/2302.14518. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2302_14518.Defs
public import Papers.arxiv_2302_14518.Markov
public import Papers.arxiv_2302_14518.GeneralBound
public import Papers.arxiv_2302_14518.GaussianL2
public import Papers.arxiv_2302_14518.LInfOptimalNoise
public import Papers.arxiv_2302_14518.L1Bounds

import Mathlib.Probability.Distributions.Gaussian.Real

/-!
# Headline Generalization & Maximal Leakage Theorems (`arXiv:2302.14518v1`)

This module assembles the main theorems of Issa, Esposito, and Gastpar (2023),
*Generalization Error Bounds for Noisy, Iterative Algorithms via Maximal Leakage*,
combining the Markov chain conditional-independence reduction (`Markov`) and general
maximal-leakage bound (`GeneralBound`) with the closed-form and semi-closed-form evaluations
for $L_2$-bounded Gaussian noise (`GaussianL2`), $L_\infty$-bounded product unimodal noise and
optimal uniform noise (`LInfOptimalNoise`), and $L_1$-bounded Laplace and Gaussian noise
(`L1Bounds`), together with high-probability generalization error bounds under sub-Gaussian
losses (`ProbabilityTheory.HasSubgaussianMGF`), non-vacuity domain witnesses, and counterexamples
confirming the Laplace parameterization repair in Theorem 8.

## Main declarations

* `Papers.arxiv_2302_14518.thm_gaussian_ml`,
  `Papers.arxiv_2302_14518.thm_gaussian_ml_of_le_two`: Theorem 4,
  semi-closed-form maximal leakage bound for isotropic Gaussian noise under $L_p$-boundedness
  ($p \le 2$).
* `Papers.arxiv_2302_14518.thm_Linf`: Theorem 6, maximal leakage bound
  for i.i.d. symmetric unimodal noise under $L_\infty$-boundedness.
* `Papers.arxiv_2302_14518.thm_opt_noise`: Theorem 7, feasibility and
  optimality of the symmetric uniform distribution $\mathcal{U}(-\sigma\sqrt{3}, \sigma\sqrt{3})$
  under bounded variance.
* `Papers.arxiv_2302_14518.thm_l1_laplace`,
  `Papers.arxiv_2302_14518.thm_l1_laplace_limit`,
  `Papers.arxiv_2302_14518.thm_l1_laplace_limsup`,
  `Papers.arxiv_2302_14518.thm_l1_laplace_tendsto_le`: Theorem 8,
  maximal leakage bound for i.i.d. Laplace noise $\mathrm{Lap}(0, \sigma_t/\sqrt{2})$ under
  $L_1$-boundedness and its finite asymptotic limit as $d \to \infty$ (both for the upper-bound
  sequence and unconditionally via $\limsup$ on $\mathcal{L}(S \to W)$).
* `Papers.arxiv_2302_14518.thm_l1_gaussian`,
  `Papers.arxiv_2302_14518.thm_l1_gaussian_of_nonneg`: Theorem 9,
  semi-closed-form maximal leakage bound for isotropic Gaussian noise under $L_1$-boundedness.
* `Papers.arxiv_2302_14518.generalizationError_tail_gaussian_l2`,
  `Papers.arxiv_2302_14518.generalizationError_tail_linf`: high-probability generalization
  error tail bounds for $L_2$-Gaussian and $L_\infty$-unimodal regimes.
* `Papers.arxiv_2302_14518.exists_nondegenerate_noisyIterativeAlgorithm`,
  `Papers.arxiv_2302_14518.exists_nondegenerate_subGaussian_tail_bound`,
  `Papers.arxiv_2302_14518.exists_nondegenerate_uniform_symmetric_density`: joint-satisfiability
  non-vacuity witnesses on concrete non-degenerate domain objects.
* `Papers.arxiv_2302_14518.thm_l1_laplace_parameterization_counterexample`,
  `Papers.arxiv_2302_14518.thm_l1_laplace_literal_counterexample`: explicit
  step-level and end-to-end counterexamples to the inverted Laplace scale
  $b = \sqrt{2}/\sigma$ printed in `main.tex:526`.

## Source correspondence

* Theorem 4 (`main.tex:311-322`): `thm_gaussian_ml`, `thm_gaussian_ml_of_le_two`.
* Theorem 6 (`main.tex:443-448`): `thm_Linf`.
* Theorem 7 (`main.tex:453-461`): `thm_opt_noise`.
* Theorem 8 (`main.tex:524-534`): `thm_l1_laplace`, `thm_l1_laplace_limit`,
  `thm_l1_laplace_limsup`, `thm_l1_laplace_tendsto_le`.
* Theorem 9 (`main.tex:549-555`): `thm_l1_gaussian`, `thm_l1_gaussian_of_nonneg`.

## Formalization Notes

See `README.md#formalization-notes` for full details:
1. In Theorem 8 (`main.tex:526`) and Appendix E (`main.tex:820-831`),
   `arXiv:2302.14518v1` writes $\mathrm{Lap}(0, \sqrt{2}/\sigma_t)$ (which has variance
   $4/\sigma_t^2$), inverting the scale parameter $b = \sigma_t / \sqrt{2}$ required for variance
   $\sigma_t^2$. `thm_l1_laplace` uses the variance-$\sigma_t^2$ parameterization
   `TauCeti.Probability.laplacePDFReal 0 (σ t / Real.sqrt 2)`, while
   `thm_l1_laplace_parameterization_counterexample` and `thm_l1_laplace_literal_counterexample`
   prove that `b = Real.sqrt 2 / σ` violates both the single-step bound and the headline
   `maximalLeakage` inequality.
2. In Theorem 9 (`main.tex:553`) and Appendix F (`main.tex:876`),
   `arXiv:2302.14518v1` prints $R_t$ for $\eta_t L$ and omits the subscript $t$ in
   $(2\pi\sigma^2)^{d/2}$.
-/

public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_2302_14518

/-! ### 1. Measurability & Integrability Bridges for Ball Suprema -/

section Bridges

private lemma measurable_ballSup_of_continuous {d : ℕ} {p : ℝ≥0∞} (hp : 0 < p)
    {f : (Fin d → ℝ) → ℝ} (hf_cont : Continuous f) {R : ℝ} (hR : 0 ≤ R) :
    Measurable (fun w : Fin d → ℝ => ⨆ x : lpBall d p 0 R, f (w - x.1)) := by
  have hcomp : IsCompact (lpBall d p 0 R) := isCompact_lpBall hp 0 R
  have hne : Nonempty (lpBall d p 0 R) := ⟨⟨0, self_mem_lpBall hR⟩⟩
  refine Continuous.measurable ?_
  rw [Metric.continuous_iff]
  intro w₀ ε hε
  let M : ℝ := ⨆ x : lpBall d p 0 R, f (w₀ - x.1)
  have hbdd : ∀ w : Fin d → ℝ, BddAbove (Set.range fun x : lpBall d p 0 R => f (w - x.1)) := by
    intro w
    rw [show (Set.range fun x : lpBall d p 0 R => f (w - x.1)) =
        (fun x : Fin d → ℝ => f (w - x)) '' lpBall d p 0 R from by ext y; simp]
    exact hcomp.bddAbove_image (hf_cont.comp (continuous_const.sub continuous_id)).continuousOn
  have h_unif : ∃ δ > 0, ∀ w, dist w w₀ < δ → ∀ x : lpBall d p 0 R,
      |f (w - x.1) - f (w₀ - x.1)| ≤ ε / 2 := by
    have hunif := ((isCompact_closedBall w₀ 1).prod hcomp).uniformContinuousOn_of_continuous
      (hf_cont.comp (continuous_fst.sub continuous_snd)).continuousOn
    rw [Metric.uniformContinuousOn_iff] at hunif
    obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := hunif (ε / 2) (half_pos hε)
    refine ⟨min 1 δ₁, lt_min zero_lt_one hδ₁_pos, fun w hw x => (hδ₁ (w, x.1)
      ⟨Metric.mem_closedBall.mpr (lt_of_lt_of_le hw (min_le_left _ _)).le, x.2⟩
      (w₀, x.1) ⟨Metric.mem_closedBall.mpr (by simp), x.2⟩
      (by rw [Prod.dist_eq, dist_self]
          exact max_lt (lt_of_lt_of_le hw (min_le_right _ _)) hδ₁_pos)).le⟩
  obtain ⟨δ, hδ_pos, hδ⟩ := h_unif
  refine ⟨δ, hδ_pos, fun w hw => ?_⟩
  have h1 : (⨆ x : lpBall d p 0 R, f (w - x.1)) ≤ M + ε / 2 := by
    refine ciSup_le fun x => ?_
    have hx := (abs_le.mp (hδ w hw x)).2
    have hle : f (w₀ - x.1) ≤ M := le_ciSup (hbdd w₀) x
    linarith
  have h2 : M ≤ (⨆ x : lpBall d p 0 R, f (w - x.1)) + ε / 2 := by
    refine ciSup_le fun x => ?_
    have hx := (abs_le.mp (hδ w hw x)).1
    have hle : f (w - x.1) ≤ ⨆ y : lpBall d p 0 R, f (w - y.1) := le_ciSup (hbdd w) x
    linarith
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

private lemma continuous_isotropicGaussianDensity (d : ℕ) (σ : ℝ) :
    Continuous (isotropicGaussianDensity d σ) := by
  have heq : isotropicGaussianDensity d σ =
      fun x => (2 * Real.pi * σ ^ 2) ^ (-(d : ℝ) / 2) *
        Real.exp (-∑ i : Fin d, x i ^ 2 / (2 * σ ^ 2)) :=
    funext (isotropicGaussianDensity_def d σ)
  rw [heq]
  refine continuous_const.mul (Real.continuous_exp.comp (Continuous.neg ?_))
  induction (Finset.univ : Finset (Fin d)) using Finset.induction_on with
  | empty => simp [continuous_const]
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (((continuous_apply a).pow 2).div_const (2 * σ ^ 2)).add ih

private lemma continuous_product_laplacePDFReal (d : ℕ) {b : ℝ} (hb : 0 < b) :
    Continuous (productDensity d (TauCeti.Probability.laplacePDFReal 0 b)) := by
  have heq : productDensity d (TauCeti.Probability.laplacePDFReal 0 b) =
      fun x => ∏ i : Fin d, (2 * b)⁻¹ * Real.exp (-|x i - 0| / b) := by
    ext x
    simp only [productDensity_apply, TauCeti.Probability.laplacePDFReal_of_pos hb]
  rw [heq]
  induction (Finset.univ : Finset (Fin d)) using Finset.induction_on with
  | empty => simp [continuous_const]
  | @insert a s ha ih =>
    simp_rw [Finset.prod_insert ha]
    refine (continuous_const.mul (Real.continuous_exp.comp ?_)).mul ih
    have hcoord : Continuous (fun x : Fin d → ℝ => x a) := continuous_apply a
    exact ((continuous_abs.comp (hcoord.sub continuous_const)).neg).div_const b

private lemma measurable_ballSup_isotropicGaussian {d : ℕ} {σ R : ℝ} (hR : 0 ≤ R) :
    Measurable
      (fun w : Fin d → ℝ => ⨆ x : lpBall d 2 0 R, isotropicGaussianDensity d σ (w - x.1)) :=
  measurable_ballSup_of_continuous zero_lt_two (continuous_isotropicGaussianDensity d σ) hR

private lemma measurable_ballSup_laplace {d : ℕ} {b R : ℝ} (hb : 0 < b) (hR : 0 ≤ R) :
    Measurable (fun w : Fin d → ℝ =>
      ⨆ x : lpBall d 1 0 R, productDensity d (TauCeti.Probability.laplacePDFReal 0 b) (w - x.1)) :=
  measurable_ballSup_of_continuous zero_lt_one (continuous_product_laplacePDFReal d hb) hR

private lemma measurable_ballSup_gaussian_l1 {d : ℕ} {σ R : ℝ} (hR : 0 ≤ R) :
    Measurable (fun w : Fin d → ℝ =>
      ⨆ x : lpBall d 1 0 R, isotropicGaussianDensity d σ (w - x.1)) :=
  measurable_ballSup_of_continuous zero_lt_one (continuous_isotropicGaussianDensity d σ) hR

private lemma integrable_ballSup_gaussian_l1 {d : ℕ} (hd : 1 ≤ d) {σ R : ℝ}
    (hσ : 0 < σ) (hR : 0 ≤ R) :
    Integrable (fun w : Fin d → ℝ =>
      ⨆ x : lpBall d 1 0 R, isotropicGaussianDensity d σ (w - x.1)) volume := by
  have hmeas_ball : MeasurableSet (lpBall d 1 0 R) := measurableSet_lpBall d 1 0 R
  rw [← integrableOn_univ, ← Set.union_compl_self (lpBall d 1 0 R)]
  refine IntegrableOn.union ?_ (integrableOn_ballSup_gaussian_l1_compl hd hR hσ)
  have hcomp : IsCompact (lpBall d 1 0 R) := isCompact_lpBall zero_lt_one 0 R
  have hne : Nonempty (lpBall d 1 0 R) := ⟨⟨0, self_mem_lpBall hR⟩⟩
  have h_bdd : ∀ w ∈ lpBall d 1 0 R,
      ‖⨆ x : lpBall d 1 0 R, isotropicGaussianDensity d σ (w - x.1)‖ ≤
        isotropicGaussianDensity d σ 0 := by
    intro w _
    have hnonneg : 0 ≤ ⨆ x : lpBall d 1 0 R, isotropicGaussianDensity d σ (w - x.1) :=
      Real.iSup_nonneg fun x => isotropicGaussianDensity_nonneg d σ (w - x.1)
    rw [Real.norm_of_nonneg hnonneg]
    exact ciSup_le fun x => isMaximizedAtZero_isotropicGaussianDensity d σ (w - x.1)
  exact IntegrableOn.of_bound hcomp.measure_lt_top
    (measurable_ballSup_gaussian_l1 hR).aestronglyMeasurable (isotropicGaussianDensity d σ 0)
    (ae_restrict_of_forall_mem hmeas_ball h_bdd)

end Bridges

/-! ### 2. Headline Theorems of `arXiv:2302.14518v1` -/

/-- **Theorem 7 (`main.tex:453-461`)**:
The symmetric uniform distribution $\mathcal{U}(-\sigma\sqrt{3}, \sigma\sqrt{3})$ ($\sigma > 0$)
is a symmetric unimodal probability density with second moment at most $\sigma^2$, and over all
such densities $f_0$ it minimizes $f_0(0)$ (and hence minimizes the $L_\infty$ maximal-leakage
bound of Theorem 6). -/
theorem thm_opt_noise {σ : ℝ} (hσ : 0 < σ) :
    IsNormalizedDensity (productDensity 1 (uniformSymmetricDensity σ)) ∧
      IsSymmetricNonincreasing1D (uniformSymmetricDensity σ) ∧
      Integrable (fun x : ℝ => x ^ 2 * uniformSymmetricDensity σ x) volume ∧
      (∫ x : ℝ, x ^ 2 * uniformSymmetricDensity σ x) ≤ σ ^ 2 ∧
      ∀ {f₀ : ℝ → ℝ},
        (∀ x, 0 ≤ f₀ x) → Integrable f₀ volume → (∫ x, f₀ x = 1) →
        IsSymmetricNonincreasing1D f₀ →
        Integrable (fun x : ℝ => x ^ 2 * f₀ x) volume →
        (∫ x, x ^ 2 * f₀ x) ≤ σ ^ 2 →
        uniformSymmetricDensity σ 0 ≤ f₀ 0 := by
  refine ⟨isNormalizedDensity_productDensity 1
      (measurable_uniformSymmetricDensity σ) (uniformSymmetricDensity_nonneg hσ)
      (integral_uniformSymmetricDensity hσ),
    isSymmetricNonincreasing1D_uniformSymmetricDensity hσ,
    integrable_sq_mul_uniformSymmetricDensity σ,
    (integral_sq_mul_uniformSymmetricDensity hσ).le, ?_⟩
  intro f₀ hf_nonneg hf_int hf_one hf_sym hf_var_int hf_var
  rw [uniformSymmetricDensity_zero hσ]
  exact opt_noise_zero_density_ge hσ hf_nonneg hf_int hf_one hf_sym hf_var_int hf_var

section MainTheorems

variable {Ω 𝒵 ℬ : Type*} {d T n : ℕ}
  [MeasurableSpace Ω] [StandardBorelSpace Ω]
  {P : Measure Ω} [IsProbabilityMeasure P]
  [MeasurableSpace 𝒵] [StandardBorelSpace 𝒵] [Nonempty 𝒵]
  [MeasurableSpace ℬ] [StandardBorelSpace ℬ] [Nonempty ℬ]

/-- **Theorem 4 (Eq. (29), `main.tex:311-322`)**:
If Assumption 2 holds for $p = 2$ and $\xi_t \sim \mathcal{N}(0, \sigma_t^2 I_d)$ ($d \ge 1$), then
$\mathcal{L}(S \to W) \le \sum_{t=1}^T \log \left(\frac{V_2(d, \eta_t L)}{(2\pi\sigma_t^2)^{d/2}} +
\frac{1}{\Gamma(d/2)} \sum_{i=0}^{d-1} \binom{d-1}{i} \Gamma\left(\frac{i+1}{2}\right)
\left(\frac{\eta_t L}{\sigma_t\sqrt{2}}\right)^{d-1-i}\right)$. -/
theorem thm_gaussian_ml (hd : 1 ≤ d)
    (alg : NoisyIterativeAlgorithm Ω 𝒵 ℬ d T n P)
    (hp : alg.p = 2)
    (hW0 : IndepFun (alg.W 0) (fun ω => (fun s : Fin T => alg.Z s ω, alg.S ω)) P)
    {σ : Fin T → ℝ} (hσ : ∀ t, 0 < σ t)
    (hf : ∀ t, alg.f t = isotropicGaussianDensity d (σ t)) :
    InformationTheory.maximalLeakage (P.map alg.S) (condDistrib alg.output alg.S P) ≤
      ENNReal.ofReal (∑ t : Fin T,
        Real.log (lpBallVolume d 2 (alg.η t * alg.L) /
            (2 * Real.pi * (σ t) ^ 2) ^ ((d : ℝ) / 2) +
          (1 / Real.Gamma ((d : ℝ) / 2)) *
            ∑ i ∈ Finset.range d,
              (Nat.choose (d - 1) i : ℝ) * Real.Gamma (((i : ℝ) + 1) / 2) *
                (alg.η t * alg.L / (σ t * Real.sqrt 2)) ^ (d - 1 - i))) := by
  have hR : ∀ t : Fin T, 0 ≤ alg.η t * alg.L :=
    fun t => mul_nonneg (alg.stepSize_nonneg t) alg.assumption2.1
  have h_gen := alg.maximalLeakage_output_le_ofReal hW0
    (fun t => by rw [hf t]; exact isMaximizedAtZero_isotropicGaussianDensity d (σ t))
    (fun t => by rw [hp, hf t]; exact measurable_ballSup_isotropicGaussian (hR t))
    (fun t => by rw [hp, hf t]; exact integrable_ballSup_isotropicGaussian (hσ t) (hR t))
  refine h_gen.trans_eq ?_
  congr 1
  refine Finset.sum_congr rfl fun t _ => ?_
  congr 1
  rw [propGeneralStepTerm_def, hp, hf t]
  exact gaussianL2StepTerm_eq hd (hσ t) (hR t)

/-- **Theorem 4 for general $p \le 2$ (`main.tex:312, 341`)**:
extends `thm_gaussian_ml` to any $L_q$-bounded update rule with $0 < q \le 2$ via monotonicity
of the general maximal-leakage bound in $p$. -/
theorem thm_gaussian_ml_of_le_two (hd : 1 ≤ d)
    (alg : NoisyIterativeAlgorithm Ω 𝒵 ℬ d T n P)
    {q : ℝ} (hq : 0 < q) (hq2 : q ≤ 2)
    (hp : alg.p = ENNReal.ofReal q)
    (hW0 : IndepFun (alg.W 0) (fun ω => (fun s : Fin T => alg.Z s ω, alg.S ω)) P)
    {σ : Fin T → ℝ} (hσ : ∀ t, 0 < σ t)
    (hf : ∀ t, alg.f t = isotropicGaussianDensity d (σ t)) :
    InformationTheory.maximalLeakage (P.map alg.S) (condDistrib alg.output alg.S P) ≤
      ENNReal.ofReal (∑ t : Fin T,
        Real.log (lpBallVolume d 2 (alg.η t * alg.L) /
            (2 * Real.pi * (σ t) ^ 2) ^ ((d : ℝ) / 2) +
          (1 / Real.Gamma ((d : ℝ) / 2)) *
            ∑ i ∈ Finset.range d,
              (Nat.choose (d - 1) i : ℝ) * Real.Gamma (((i : ℝ) + 1) / 2) *
                (alg.η t * alg.L / (σ t * Real.sqrt 2)) ^ (d - 1 - i))) := by
  have hq_le_two : ENNReal.ofReal q ≤ (2 : ℝ≥0∞) := by
    have : (2 : ℝ≥0∞) = ENNReal.ofReal 2 := by norm_num
    rw [this]
    exact ENNReal.ofReal_le_ofReal hq2
  have hR : ∀ t : Fin T, 0 ≤ alg.η t * alg.L :=
    fun t => mul_nonneg (alg.stepSize_nonneg t) alg.assumption2.1
  have h2_bound := alg.maximalLeakage_output_le_of_le_p (p := 2) hq hq_le_two
    (hp ▸ alg.assumption2) hW0
    (fun t => by rw [hf t]; exact isMaximizedAtZero_isotropicGaussianDensity d (σ t))
    (fun t => by rw [hf t]; exact measurable_ballSup_isotropicGaussian (hR t))
    (fun t => by rw [hf t]; exact integrable_ballSup_isotropicGaussian (hσ t) (hR t))
  refine h2_bound.trans_eq ?_
  congr 1
  refine Finset.sum_congr rfl fun t _ => ?_
  congr 1
  rw [hf t]
  exact gaussianL2StepTerm_eq hd (hσ t) (hR t)

/-- **Theorem 6 (Eq. (36), `main.tex:443-448`)**:
If Assumption 2 holds for $p = \infty$ and each noise vector $\xi_t$ has i.i.d. components with
symmetric unimodal marginal density $f_{t0}$ ($d \ge 1$), then
$\mathcal{L}(S \to W) \le \sum_{t=1}^T d \log(1 + 2 \eta_t L f_{t0}(0))$. -/
theorem thm_Linf (hd : 1 ≤ d)
    (alg : NoisyIterativeAlgorithm Ω 𝒵 ℬ d T n P)
    (hp : alg.p = ⊤)
    (hW0 : IndepFun (alg.W 0) (fun ω => (fun s : Fin T => alg.Z s ω, alg.S ω)) P)
    {f₀ : Fin T → ℝ → ℝ}
    (hf_meas : ∀ t, Measurable (f₀ t))
    (hf_nonneg : ∀ t x, 0 ≤ f₀ t x)
    (hf_int : ∀ t, Integrable (f₀ t) volume)
    (hf_one : ∀ t, ∫ x, f₀ t x = 1)
    (hf_sym : ∀ t, IsSymmetricNonincreasing1D (f₀ t))
    (hf : ∀ t, alg.f t = productDensity d (f₀ t)) :
    InformationTheory.maximalLeakage (P.map alg.S) (condDistrib alg.output alg.S P) ≤
      ENNReal.ofReal (∑ t : Fin T, (d : ℝ) * Real.log (1 + 2 * alg.η t * alg.L * f₀ t 0)) := by
  have hR : ∀ t : Fin T, 0 ≤ alg.η t * alg.L :=
    fun t => mul_nonneg (alg.stepSize_nonneg t) alg.assumption2.1
  have h_gen := alg.maximalLeakage_output_le_ofReal hW0
    (fun t => by rw [hf t]; exact isMaximizedAtZero_productDensity d (hf_nonneg t) (hf_sym t))
    (fun t => by
      rw [hp, hf t]
      exact measurable_iSup_productDensity_lpBall_top d (hf_meas t) (hf_nonneg t) (hf_sym t) (hR t))
    (fun t => by
      rw [hp, hf t]
      exact integrable_iSup_productDensity_lpBall_top d (hf_nonneg t) (hf_sym t) (hf_int t) (hR t))
  refine h_gen.trans_eq ?_
  congr 1
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [propGeneralStepTerm_def, hp, hf t,
    log_linfStepTerm_eq hd (hf_nonneg t) (hf_sym t) (hf_int t) (hf_one t) (hR t)]
  ring_nf

/-- **Theorem 8a (Eq. (42), `main.tex:524-529`)**:
If Assumption 2 holds for $p = 1$ and $\xi_t$ has i.i.d. $\mathrm{Lap}(0, \sigma_t/\sqrt{2})$
components ($d \ge 1$), then
$\mathcal{L}(S \to W) \le \sum_{t=1}^T \log \left(\frac{V_1(d, \eta_t L)}{(\sigma_t\sqrt{2})^d} +
\sum_{i=0}^{d-1} \frac{(\sqrt{2}\eta_t L / \sigma_t)^i}{i!}\right)$. -/
theorem thm_l1_laplace (hd : 1 ≤ d)
    (alg : NoisyIterativeAlgorithm Ω 𝒵 ℬ d T n P)
    (hp : alg.p = 1)
    (hW0 : IndepFun (alg.W 0) (fun ω => (fun s : Fin T => alg.Z s ω, alg.S ω)) P)
    {σ : Fin T → ℝ} (hσ : ∀ t, 0 < σ t)
    (hf : ∀ t, alg.f t =
      productDensity d (TauCeti.Probability.laplacePDFReal 0 (σ t / Real.sqrt 2))) :
    InformationTheory.maximalLeakage (P.map alg.S) (condDistrib alg.output alg.S P) ≤
      ENNReal.ofReal (∑ t : Fin T,
        Real.log (lpBallVolume d 1 (alg.η t * alg.L) / (σ t * Real.sqrt 2) ^ d +
          ∑ i ∈ Finset.range d,
            (Real.sqrt 2 * alg.η t * alg.L / σ t) ^ i / (Nat.factorial i : ℝ))) := by
  have hb : ∀ t : Fin T, 0 < σ t / Real.sqrt 2 :=
    fun t => div_pos (hσ t) (Real.sqrt_pos.mpr zero_lt_two)
  have hR : ∀ t : Fin T, 0 ≤ alg.η t * alg.L :=
    fun t => mul_nonneg (alg.stepSize_nonneg t) alg.assumption2.1
  have h_gen := alg.maximalLeakage_output_le_ofReal hW0
    (fun t => by
      rw [hf t]
      exact isMaximizedAtZero_productDensity d
        (TauCeti.Probability.laplacePDFReal_nonneg 0 _)
        (isSymmetricNonincreasing1D_laplacePDFReal (hb t)))
    (fun t => by rw [hp, hf t]; exact measurable_ballSup_laplace (hb t) (hR t))
    (fun t => by rw [hp, hf t]; exact integrable_ballSup_laplace hd (hb t) (hR t))
  refine h_gen.trans_eq ?_
  congr 1
  refine Finset.sum_congr rfl fun t _ => ?_
  congr 1
  rw [propGeneralStepTerm_def, hp, hf t, l1LaplaceStepTerm_eq hd (hσ t) (hR t)]
  ring_nf

/-- **Theorem 8b, upper-bound convergence (Eq. (43), `main.tex:531-533, 766-774`)**:
As $d \to \infty$ with fixed $T$, the Laplace-$L_1$ upper bound converges to
$\sum_{t=1}^T \frac{\sqrt{2}\eta_t L}{\sigma_t}$. -/
theorem thm_l1_laplace_limit {η σ : Fin T → ℝ} {L : ℝ}
    (hη : ∀ t, 0 ≤ η t) (hL : 0 ≤ L) (hσ : ∀ t, 0 < σ t) :
    Tendsto (fun d : ℕ => ∑ t : Fin T,
      Real.log (lpBallVolume d 1 (η t * L) / (σ t * Real.sqrt 2) ^ d +
        ∑ i ∈ Finset.range d, (Real.sqrt 2 * η t * L / σ t) ^ i / (Nat.factorial i : ℝ)))
      atTop (𝓝 (∑ t : Fin T, Real.sqrt 2 * η t * L / σ t)) :=
  tendsto_l1LaplaceBound_atTop hη hL hσ

/-- **Theorem 8b, asymptotic $\limsup$ bound on maximal leakage (Eq. (43), `main.tex:531-533`)**:
For any sequence of $d$-dimensional $L_1$-bounded algorithms with fixed $T$, step sizes $\eta_t$,
Lipschitz constant $L$, and i.i.d. $\mathrm{Lap}(0, \sigma_t / \sqrt{2})$ noise,
$\limsup_{d \to \infty} \mathcal{L}(S^{(d)} \to W^{(d)}) \le
\sum_{t=1}^T \frac{\sqrt{2}\eta_t L}{\sigma_t}$ without assuming the limit exists. -/
theorem thm_l1_laplace_limsup
    {Ω 𝒵 ℬ : ℕ → Type*}
    [∀ d, MeasurableSpace (Ω d)] [∀ d, StandardBorelSpace (Ω d)]
    {P : (d : ℕ) → Measure (Ω d)} [∀ d, IsProbabilityMeasure (P d)]
    [∀ d, MeasurableSpace (𝒵 d)] [∀ d, StandardBorelSpace (𝒵 d)] [∀ d, Nonempty (𝒵 d)]
    [∀ d, MeasurableSpace (ℬ d)] [∀ d, StandardBorelSpace (ℬ d)] [∀ d, Nonempty (ℬ d)]
    (alg : (d : ℕ) → NoisyIterativeAlgorithm (Ω d) (𝒵 d) (ℬ d) d T n (P d))
    {η σ : Fin T → ℝ} {L : ℝ}
    (hη : ∀ t, 0 ≤ η t) (hL : 0 ≤ L) (hσ : ∀ t, 0 < σ t)
    (hη_eq : ∀ d t, (alg d).η t = η t)
    (hL_eq : ∀ d, (alg d).L = L)
    (hp : ∀ d, 1 ≤ d → (alg d).p = 1)
    (hW0 : ∀ d, 1 ≤ d → IndepFun ((alg d).W 0)
      (fun ω => (fun s : Fin T => (alg d).Z s ω, (alg d).S ω)) (P d))
    (hf : ∀ d, 1 ≤ d → ∀ t, (alg d).f t =
      productDensity d (TauCeti.Probability.laplacePDFReal 0 (σ t / Real.sqrt 2))) :
    Filter.limsup (fun d : ℕ =>
      InformationTheory.maximalLeakage ((P d).map (alg d).S)
        (condDistrib (alg d).output (alg d).S (P d))) atTop ≤
      ENNReal.ofReal (∑ t : Fin T, Real.sqrt 2 * η t * L / σ t) := by
  let u : ℕ → ℝ := fun d => ∑ t : Fin T,
    Real.log (lpBallVolume d 1 (η t * L) / (σ t * Real.sqrt 2) ^ d +
      ∑ i ∈ Finset.range d, (Real.sqrt 2 * η t * L / σ t) ^ i / (Nat.factorial i : ℝ))
  have h_le : ∀ᶠ d : ℕ in atTop,
      InformationTheory.maximalLeakage ((P d).map (alg d).S)
        (condDistrib (alg d).output (alg d).S (P d)) ≤ ENNReal.ofReal (u d) := by
    refine Filter.eventually_atTop.mpr ⟨1, fun d hd => ?_⟩
    have h_bound := thm_l1_laplace hd (alg d) (hp d hd) (hW0 d hd) hσ (hf d hd)
    simpa only [u, hη_eq d, hL_eq d] using h_bound
  have h_lim : Tendsto (fun d : ℕ => ENNReal.ofReal (u d)) atTop
      (𝓝 (ENNReal.ofReal (∑ t : Fin T, Real.sqrt 2 * η t * L / σ t))) :=
    (ENNReal.continuous_ofReal.tendsto _).comp (thm_l1_laplace_limit hη hL hσ)
  exact (Filter.limsup_le_limsup h_le).trans_eq h_lim.limsup_eq

/-- **Theorem 8b, conditional limit form (Eq. (43), `main.tex:531-533`)**:
Whenever $\lim_{d \to \infty} \mathcal{L}(S^{(d)} \to W^{(d)}) = \ell$ exists,
$\ell \le \sum_{t=1}^T \frac{\sqrt{2}\eta_t L}{\sigma_t}$. -/
theorem thm_l1_laplace_tendsto_le
    {Ω 𝒵 ℬ : ℕ → Type*}
    [∀ d, MeasurableSpace (Ω d)] [∀ d, StandardBorelSpace (Ω d)]
    {P : (d : ℕ) → Measure (Ω d)} [∀ d, IsProbabilityMeasure (P d)]
    [∀ d, MeasurableSpace (𝒵 d)] [∀ d, StandardBorelSpace (𝒵 d)] [∀ d, Nonempty (𝒵 d)]
    [∀ d, MeasurableSpace (ℬ d)] [∀ d, StandardBorelSpace (ℬ d)] [∀ d, Nonempty (ℬ d)]
    (alg : (d : ℕ) → NoisyIterativeAlgorithm (Ω d) (𝒵 d) (ℬ d) d T n (P d))
    {η σ : Fin T → ℝ} {L : ℝ}
    (hη : ∀ t, 0 ≤ η t) (hL : 0 ≤ L) (hσ : ∀ t, 0 < σ t)
    (hη_eq : ∀ d t, (alg d).η t = η t)
    (hL_eq : ∀ d, (alg d).L = L)
    (hp : ∀ d, 1 ≤ d → (alg d).p = 1)
    (hW0 : ∀ d, 1 ≤ d → IndepFun ((alg d).W 0)
      (fun ω => (fun s : Fin T => (alg d).Z s ω, (alg d).S ω)) (P d))
    (hf : ∀ d, 1 ≤ d → ∀ t, (alg d).f t =
      productDensity d (TauCeti.Probability.laplacePDFReal 0 (σ t / Real.sqrt 2)))
    {ℓ : ℝ≥0∞}
    (hℓ : Tendsto (fun d : ℕ =>
      InformationTheory.maximalLeakage ((P d).map (alg d).S)
        (condDistrib (alg d).output (alg d).S (P d))) atTop (𝓝 ℓ)) :
    ℓ ≤ ENNReal.ofReal (∑ t : Fin T, Real.sqrt 2 * η t * L / σ t) :=
  hℓ.limsup_eq.symm.trans_le
    (thm_l1_laplace_limsup alg hη hL hσ hη_eq hL_eq hp hW0 hf)

/-- **Theorem 9 (Eq. (45), `main.tex:549-555`)**:
If Assumption 2 holds for $p = 1$ and $\xi_t \sim \mathcal{N}(0, \sigma_t^2 I_d)$ ($d \ge 1$), then
$\mathcal{L}(S \to W) \le \sum_{t=1}^T \log \left(\frac{V_1(d, \eta_t L)}{(2\pi\sigma_t^2)^{d/2}} +
\frac{(2\eta_t L)^{d-1}(\sigma_t\sqrt{2d})}{(2\pi\sigma_t^2)^{d/2}(d-1)!}
\sum_{i=0}^{d-1} \binom{d-1}{i} \left(\frac{\sigma_t\sqrt{2d}}{\eta_t L}\right)^i
\Gamma\left(\frac{i+1}{2}\right)\right)$ for $\eta_t L > 0$. -/
theorem thm_l1_gaussian (hd : 1 ≤ d)
    (alg : NoisyIterativeAlgorithm Ω 𝒵 ℬ d T n P)
    (hp : alg.p = 1)
    (hR_pos : ∀ t, 0 < alg.η t * alg.L)
    (hW0 : IndepFun (alg.W 0) (fun ω => (fun s : Fin T => alg.Z s ω, alg.S ω)) P)
    {σ : Fin T → ℝ} (hσ : ∀ t, 0 < σ t)
    (hf : ∀ t, alg.f t = isotropicGaussianDensity d (σ t)) :
    InformationTheory.maximalLeakage (P.map alg.S) (condDistrib alg.output alg.S P) ≤
      ENNReal.ofReal (∑ t : Fin T,
        Real.log (lpBallVolume d 1 (alg.η t * alg.L) /
            (2 * Real.pi * (σ t) ^ 2) ^ ((d : ℝ) / 2) +
          (2 * (alg.η t * alg.L)) ^ (d - 1) * (σ t * Real.sqrt (2 * d)) /
            ((2 * Real.pi * (σ t) ^ 2) ^ ((d : ℝ) / 2) * (Nat.factorial (d - 1) : ℝ)) *
            ∑ i ∈ Finset.range d,
              (Nat.choose (d - 1) i : ℝ) *
                (σ t * Real.sqrt (2 * d) / (alg.η t * alg.L)) ^ i *
                Real.Gamma (((i : ℝ) + 1) / 2))) := by
  have h_gen := alg.maximalLeakage_output_le_ofReal hW0
    (fun t => by rw [hf t]; exact isMaximizedAtZero_isotropicGaussianDensity d (σ t))
    (fun t => by rw [hp, hf t]; exact measurable_ballSup_gaussian_l1 (hR_pos t).le)
    (fun t => by rw [hp, hf t]; exact integrable_ballSup_gaussian_l1 hd (hσ t) (hR_pos t).le)
  refine h_gen.trans ?_
  refine ENNReal.ofReal_le_ofReal ?_
  refine Finset.sum_le_sum fun t _ => ?_
  have h_step_pos : 0 < propGeneralStepTerm alg t := by
    rw [propGeneralStepTerm_def, hp, hf t, isotropicGaussianDensity_zero, neg_div,
      Real.rpow_neg (by positivity)]
    have h1 : 0 < ((2 * Real.pi * (σ t) ^ 2) ^ ((d : ℝ) / 2))⁻¹ *
        lpBallVolume d 1 (alg.η t * alg.L) := by
      have hv : 0 < lpBallVolume d 1 (alg.η t * alg.L) := by
        rw [lpBallVolume_one_eq hd (hR_pos t).le]
        have hpos : 0 < 2 * (alg.η t * alg.L) := mul_pos zero_lt_two (hR_pos t)
        exact div_pos (pow_pos hpos d) (Nat.cast_pos.mpr (Nat.factorial_pos d))
      have hden : 0 < (2 * Real.pi * (σ t) ^ 2) ^ ((d : ℝ) / 2) :=
        Real.rpow_pos_of_pos (mul_pos (mul_pos zero_lt_two Real.pi_pos) (sq_pos_of_pos (hσ t))) _
      exact mul_pos (inv_pos.mpr hden) hv
    have h2 : 0 ≤ ballLeakageIntegral d 1 (isotropicGaussianDensity d (σ t)) (alg.η t * alg.L) := by
      rw [ballLeakageIntegral_def]
      refine setIntegral_nonneg (measurableSet_lpBall d 1 0 _).compl fun w _ => ?_
      have : Nonempty (lpBall d 1 0 (alg.η t * alg.L)) := ⟨⟨0, self_mem_lpBall (hR_pos t).le⟩⟩
      exact Real.iSup_nonneg fun x => isotropicGaussianDensity_nonneg d (σ t) (w - x.1)
    linarith
  refine Real.log_le_log h_step_pos ?_
  rw [propGeneralStepTerm_def, hp, hf t]
  exact l1GaussianStepTerm_le hd (hR_pos t) (hσ t)

/-- **Theorem 9 for all $\eta_t L \ge 0$**:
extends `thm_l1_gaussian` to cover $\eta_t L = 0$ without dividing by $\eta_t L$. -/
theorem thm_l1_gaussian_of_nonneg (hd : 1 ≤ d)
    (alg : NoisyIterativeAlgorithm Ω 𝒵 ℬ d T n P)
    (hp : alg.p = 1)
    (hW0 : IndepFun (alg.W 0) (fun ω => (fun s : Fin T => alg.Z s ω, alg.S ω)) P)
    {σ : Fin T → ℝ} (hσ : ∀ t, 0 < σ t)
    (hf : ∀ t, alg.f t = isotropicGaussianDensity d (σ t)) :
    InformationTheory.maximalLeakage (P.map alg.S) (condDistrib alg.output alg.S P) ≤
      ENNReal.ofReal (∑ t : Fin T,
        Real.log (lpBallVolume d 1 (alg.η t * alg.L) /
            (2 * Real.pi * (σ t) ^ 2) ^ ((d : ℝ) / 2) +
          2 ^ (d - 1) * (σ t * Real.sqrt (2 * d)) /
            ((2 * Real.pi * (σ t) ^ 2) ^ ((d : ℝ) / 2) * (Nat.factorial (d - 1) : ℝ)) *
            ∑ i ∈ Finset.range d,
              (Nat.choose (d - 1) i : ℝ) * (alg.η t * alg.L) ^ (d - 1 - i) *
                (σ t * Real.sqrt (2 * d)) ^ i * Real.Gamma (((i : ℝ) + 1) / 2))) := by
  have hR : ∀ t : Fin T, 0 ≤ alg.η t * alg.L :=
    fun t => mul_nonneg (alg.stepSize_nonneg t) alg.assumption2.1
  have h_gen := alg.maximalLeakage_output_le_ofReal hW0
    (fun t => by rw [hf t]; exact isMaximizedAtZero_isotropicGaussianDensity d (σ t))
    (fun t => by rw [hp, hf t]; exact measurable_ballSup_gaussian_l1 (hR t))
    (fun t => by rw [hp, hf t]; exact integrable_ballSup_gaussian_l1 hd (hσ t) (hR t))
  refine h_gen.trans ?_
  refine ENNReal.ofReal_le_ofReal ?_
  refine Finset.sum_le_sum fun t _ => ?_
  have h_step_pos : 0 < propGeneralStepTerm alg t := by
    rw [propGeneralStepTerm_def, hp, hf t, isotropicGaussianDensity_zero, neg_div,
      Real.rpow_neg (by positivity)]
    have h2 : 0 ≤ ballLeakageIntegral d 1 (isotropicGaussianDensity d (σ t)) (alg.η t * alg.L) := by
      rw [ballLeakageIntegral_def]
      refine setIntegral_nonneg (measurableSet_lpBall d 1 0 _).compl fun w _ => ?_
      have : Nonempty (lpBall d 1 0 (alg.η t * alg.L)) := ⟨⟨0, self_mem_lpBall (hR t)⟩⟩
      exact Real.iSup_nonneg fun x => isotropicGaussianDensity_nonneg d (σ t) (w - x.1)
    rcases eq_or_lt_of_le (hR t) with h0 | hpos
    · have h0' : alg.η t * alg.L = 0 := h0.symm
      have hball0 : lpBall d 1 0 0 = ({0} : Set (Fin d → ℝ)) := by
        ext w
        simp only [mem_lpBall_iff, sub_zero, lpNorm_one, Set.mem_singleton_iff]
        refine ⟨fun h => funext fun i => ?_, fun h => by simp [h]⟩
        have hle : |w i| ≤ 0 :=
          (Finset.single_le_sum (fun j _ => abs_nonneg (w j)) (Finset.mem_univ i)).trans h
        exact abs_eq_zero.mp (le_antisymm hle (abs_nonneg _))
      have h1_ball : ballLeakageIntegral d 1 (isotropicGaussianDensity d (σ t)) 0 = 1 := by
        rw [ballLeakageIntegral_def, hball0]
        have h_congr : Set.EqOn
            (fun w : Fin d → ℝ =>
              ⨆ x : ({0} : Set (Fin d → ℝ)), isotropicGaussianDensity d (σ t) (w - x.1))
            (isotropicGaussianDensity d (σ t)) ({0} : Set (Fin d → ℝ))ᶜ := by
          intro w _
          have hne : Nonempty ({0} : Set (Fin d → ℝ)) := ⟨⟨0, rfl⟩⟩
          have : Subsingleton ({0} : Set (Fin d → ℝ)) :=
            ⟨fun a b => Subtype.ext (a.2.trans b.2.symm)⟩
          simp
        rw [setIntegral_congr_fun (measurableSet_singleton 0).compl h_congr]
        change ∫ x in ({0} : Set (Fin d → ℝ))ᶜ, isotropicGaussianDensity d (σ t) x = 1
        have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
        rw [setIntegral_compl (measurableSet_singleton 0)
              (isNormalizedDensity_isotropicGaussianDensity d (hσ t)).integrable,
            integral_singleton, Measure.real]
        simp only [measure_singleton, ENNReal.toReal_zero, zero_smul, sub_zero]
        exact (isNormalizedDensity_isotropicGaussianDensity d (hσ t)).2.2
      rw [h0', h1_ball]
      have hden_nn : 0 ≤ ((2 * Real.pi * (σ t) ^ 2) ^ ((d : ℝ) / 2))⁻¹ :=
        inv_nonneg.mpr (Real.rpow_nonneg
          (mul_nonneg (mul_nonneg zero_le_two Real.pi_nonneg) (sq_nonneg (σ t))) _)
      linarith [mul_nonneg hden_nn (lpBallVolume_nonneg d 1 0)]
    · have hv_pos : 0 < lpBallVolume d 1 (alg.η t * alg.L) := by
        rw [lpBallVolume_one_eq hd hpos.le]
        have h2pos : 0 < 2 * (alg.η t * alg.L) := mul_pos zero_lt_two hpos
        exact div_pos (pow_pos h2pos d) (Nat.cast_pos.mpr (Nat.factorial_pos d))
      have hden_pos : 0 < ((2 * Real.pi * (σ t) ^ 2) ^ ((d : ℝ) / 2))⁻¹ :=
        inv_pos.mpr (Real.rpow_pos_of_pos
          (mul_pos (mul_pos zero_lt_two Real.pi_pos) (sq_pos_of_pos (hσ t))) _)
      linarith [mul_pos hden_pos hv_pos]
  refine Real.log_le_log h_step_pos ?_
  rw [propGeneralStepTerm_def, hp, hf t]
  exact l1GaussianStepTerm_le_of_nonneg hd (hR t) (hσ t)

/-! ### 3. High-Probability Generalization Error Bounds -/

/-- High-probability generalization error tail bound for $L_2$-bounded noisy iterative algorithms
with isotropic Gaussian noise, combining Theorem 4 with Eq. (12) (`main.tex:194-196`). -/
theorem generalizationError_tail_gaussian_l2 (hd : 1 ≤ d)
    (alg : NoisyIterativeAlgorithm Ω 𝒵 ℬ d T n P)
    (hp : alg.p = 2)
    (hW0 : IndepFun (alg.W 0) (fun ω => (fun s : Fin T => alg.Z s ω, alg.S ω)) P)
    {σ : Fin T → ℝ} (hσ : ∀ t, 0 < σ t)
    (hf : ∀ t, alg.f t = isotropicGaussianDensity d (σ t))
    (P_Z : Measure 𝒵) [IsProbabilityMeasure P_Z]
    (hn : 1 ≤ n) {σSq : ℝ≥0} (hσSq : 0 < σSq) {t : ℝ} (ht : 0 ≤ t)
    {ℓ : (Fin d → ℝ) → 𝒵 → ℝ} (hℓ_meas : Measurable (Function.uncurry ℓ))
    (hS_iid : P.map alg.S = Measure.pi fun _ : Fin n => P_Z)
    (h_subg : ∀ w : Fin d → ℝ,
      ProbabilityTheory.HasSubgaussianMGF (fun z => ℓ w z - trueRisk P_Z ℓ w) σSq P_Z) :
    P.real {ω | t ≤ |generalizationError P_Z ℓ (alg.S ω) (alg.output ω)|} ≤
      2 * Real.exp (-((n : ℝ) * t ^ 2 / (2 * (σSq : ℝ)) -
        ∑ s : Fin T, Real.log (lpBallVolume d 2 (alg.η s * alg.L) /
            (2 * Real.pi * (σ s) ^ 2) ^ ((d : ℝ) / 2) +
          (1 / Real.Gamma ((d : ℝ) / 2)) *
            ∑ i ∈ Finset.range d,
              (Nat.choose (d - 1) i : ℝ) * Real.Gamma (((i : ℝ) + 1) / 2) *
                (alg.η s * alg.L / (σ s * Real.sqrt 2)) ^ (d - 1 - i)))) := by
  have hR : ∀ s : Fin T, 0 ≤ alg.η s * alg.L :=
    fun s => mul_nonneg (alg.stepSize_nonneg s) alg.assumption2.1
  have h_base := alg.prob_abs_generalizationError_ge_le P_Z hn hσSq ht hℓ_meas hS_iid
    h_subg hW0
    (fun s => by rw [hf s]; exact isMaximizedAtZero_isotropicGaussianDensity d (σ s))
    (fun s => by rw [hp, hf s]; exact measurable_ballSup_isotropicGaussian (hR s))
    (fun s => by rw [hp, hf s]; exact integrable_ballSup_isotropicGaussian (hσ s) (hR s))
  refine h_base.trans_eq ?_
  have h_sum : (∑ s : Fin T, Real.log (propGeneralStepTerm alg s)) =
      ∑ s : Fin T, Real.log (lpBallVolume d 2 (alg.η s * alg.L) /
          (2 * Real.pi * (σ s) ^ 2) ^ ((d : ℝ) / 2) +
        (1 / Real.Gamma ((d : ℝ) / 2)) *
          ∑ i ∈ Finset.range d,
            (Nat.choose (d - 1) i : ℝ) * Real.Gamma (((i : ℝ) + 1) / 2) *
              (alg.η s * alg.L / (σ s * Real.sqrt 2)) ^ (d - 1 - i)) := by
    refine Finset.sum_congr rfl fun s _ => ?_
    congr 1
    rw [propGeneralStepTerm_def, hp, hf s]
    exact gaussianL2StepTerm_eq hd (hσ s) (hR s)
  rw [h_sum]

/-- High-probability generalization error tail bound for $L_\infty$-bounded noisy iterative
algorithms with i.i.d. symmetric unimodal noise, combining Theorem 6 with Eq. (12)
(`main.tex:194-196`). -/
theorem generalizationError_tail_linf (hd : 1 ≤ d)
    (alg : NoisyIterativeAlgorithm Ω 𝒵 ℬ d T n P)
    (hp : alg.p = ⊤)
    (hW0 : IndepFun (alg.W 0) (fun ω => (fun s : Fin T => alg.Z s ω, alg.S ω)) P)
    {f₀ : Fin T → ℝ → ℝ}
    (hf_meas : ∀ s, Measurable (f₀ s))
    (hf_nonneg : ∀ s x, 0 ≤ f₀ s x)
    (hf_int : ∀ s, Integrable (f₀ s) volume)
    (hf_one : ∀ s, ∫ x, f₀ s x = 1)
    (hf_sym : ∀ s, IsSymmetricNonincreasing1D (f₀ s))
    (hf : ∀ s, alg.f s = productDensity d (f₀ s))
    (P_Z : Measure 𝒵) [IsProbabilityMeasure P_Z]
    (hn : 1 ≤ n) {σSq : ℝ≥0} (hσSq : 0 < σSq) {t : ℝ} (ht : 0 ≤ t)
    {ℓ : (Fin d → ℝ) → 𝒵 → ℝ} (hℓ_meas : Measurable (Function.uncurry ℓ))
    (hS_iid : P.map alg.S = Measure.pi fun _ : Fin n => P_Z)
    (h_subg : ∀ w : Fin d → ℝ,
      ProbabilityTheory.HasSubgaussianMGF (fun z => ℓ w z - trueRisk P_Z ℓ w) σSq P_Z) :
    P.real {ω | t ≤ |generalizationError P_Z ℓ (alg.S ω) (alg.output ω)|} ≤
      2 * Real.exp (-((n : ℝ) * t ^ 2 / (2 * (σSq : ℝ)) -
        ∑ s : Fin T, (d : ℝ) * Real.log (1 + 2 * alg.η s * alg.L * f₀ s 0))) := by
  have hR : ∀ s : Fin T, 0 ≤ alg.η s * alg.L :=
    fun s => mul_nonneg (alg.stepSize_nonneg s) alg.assumption2.1
  have h_base := alg.prob_abs_generalizationError_ge_le P_Z hn hσSq ht hℓ_meas hS_iid
    h_subg hW0
    (fun s => by rw [hf s]; exact isMaximizedAtZero_productDensity d (hf_nonneg s) (hf_sym s))
    (fun s => by
      rw [hp, hf s]
      exact measurable_iSup_productDensity_lpBall_top d (hf_meas s) (hf_nonneg s) (hf_sym s) (hR s))
    (fun s => by
      rw [hp, hf s]
      exact integrable_iSup_productDensity_lpBall_top d (hf_nonneg s) (hf_sym s) (hf_int s) (hR s))
  refine h_base.trans_eq ?_
  have h_sum : (∑ s : Fin T, Real.log (propGeneralStepTerm alg s)) =
      ∑ s : Fin T, (d : ℝ) * Real.log (1 + 2 * alg.η s * alg.L * f₀ s 0) := by
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [propGeneralStepTerm_def, hp, hf s,
      log_linfStepTerm_eq hd (hf_nonneg s) (hf_sym s) (hf_int s) (hf_one s) (hR s)]
    ring_nf
  rw [h_sum]

end MainTheorems

/-! ### 4. Joint Non-Vacuity Witnesses & Theorem 8 Parameterization Counterexamples -/

section NonVacuity

/-- Concrete non-degenerate domain witness for `thm_opt_noise`: the uniform density
`uniformSymmetricDensity 1` on $[-\sqrt{3}, \sqrt{3}]$ satisfies all symmetry, unimodality,
normalization, and variance constraints and achieves the exact minimum $(2\sqrt{3})^{-1}$. -/
theorem exists_nondegenerate_uniform_symmetric_density :
    ∃ (fStar : ℝ → ℝ),
      IsNormalizedDensity (productDensity 1 fStar) ∧
      IsSymmetricNonincreasing1D fStar ∧
      Integrable (fun x => x ^ 2 * fStar x) volume ∧
      (∫ x, x ^ 2 * fStar x ≤ 1 ^ 2) ∧
      fStar 0 = (2 * Real.sqrt 3 * 1)⁻¹ :=
  ⟨uniformSymmetricDensity 1,
    (thm_opt_noise zero_lt_one).1,
    (thm_opt_noise zero_lt_one).2.1,
    (thm_opt_noise zero_lt_one).2.2.1,
    (thm_opt_noise zero_lt_one).2.2.2.1,
    uniformSymmetricDensity_zero zero_lt_one⟩

private noncomputable def twoStepUpdate (w : Fin 2 → ℝ) (b : Fin 2 → ℝ) : Fin 2 → ℝ :=
  fun i => if i = 0 then Real.sin (w 0 + b 0) / Real.sqrt 2 else Real.cos (w 1 - b 1) / Real.sqrt 2

private lemma measurable_twoStepUpdate :
    Measurable (Function.uncurry twoStepUpdate) := by
  refine Measurable.of_eval fun i => ?_
  dsimp [Function.uncurry, twoStepUpdate]
  split_ifs
  · exact ((Real.measurable_sin.comp
      (((measurable_pi_apply 0).comp measurable_fst).add
        ((measurable_pi_apply 0).comp measurable_snd))).div_const _)
  · exact ((Real.measurable_cos.comp
      (((measurable_pi_apply 1).comp measurable_fst).sub
        ((measurable_pi_apply 1).comp measurable_snd))).div_const _)

private lemma lpNorm_two_twoStepUpdate_le_one (w : Fin 2 → ℝ) (b : Fin 2 → ℝ) :
    lpNorm 2 2 (twoStepUpdate w b) ≤ 1 := by
  rw [lpNorm_two, Fin.sum_univ_two]
  simp only [twoStepUpdate, ↓reduceIte, Fin.isValue, one_ne_zero]
  have h1 :
      (Real.sin (w 0 + b 0) / Real.sqrt 2) ^ 2 +
        (Real.cos (w 1 - b 1) / Real.sqrt 2) ^ 2 ≤ 1 := by
    rw [div_pow, div_pow, Real.sq_sqrt zero_le_two, ← add_div]
    have hs : Real.sin (w 0 + b 0) ^ 2 ≤ 1 := Real.sin_sq_le_one _
    have hc : Real.cos (w 1 - b 1) ^ 2 ≤ 1 := Real.cos_sq_le_one _
    linarith
  exact (Real.sqrt_le_sqrt h1).trans_eq Real.sqrt_one

private abbrev TwoStepSpace := (Fin 2 → ℝ) × (Fin 2 → Fin 2 → ℝ)

private noncomputable def twoStepIterate :
    Fin 3 → TwoStepSpace → Fin 2 → ℝ
  | ⟨0, _⟩ => fun _ => 0
  | ⟨1, _⟩ => fun ω => -twoStepUpdate 0 ω.1 + ω.2 0
  | ⟨2, _⟩ => fun ω =>
      let w1 := -twoStepUpdate 0 ω.1 + ω.2 0
      w1 - twoStepUpdate w1 (fun j => ω.1 (1 - j)) + ω.2 1

/-- Concrete non-degenerate multi-step, multi-dimensional noisy iterative algorithm witness
(`d = 2`, `T = 2`, `n = 2`, `𝒵 = ℝ`, separate mini-batch space `ℬ = Fin 2 → ℝ`, bounded
nonlinear update $F(w, b) = (\sin(w_0 + b_0), \cos(w_1 - b_1)) / \sqrt{2}$ with $L = 1$,
$\eta_t = 1$, i.i.d. data $S_0, S_1 \sim \mathcal{N}(0, 1)$, mini-batches $Z_0 = (S_0, S_1)$ and
$Z_1 = (S_1, S_0)$, and i.i.d. standard Gaussian noise $\xi_0, \xi_1 \sim \mathcal{N}(0, I_2)$)
proving that all hypotheses of `NoisyIterativeAlgorithm` (including non-trivial
`Assumption1Sampling` at $k = 0 < 1$) and `thm_gaussian_ml` are jointly inhabited. -/
theorem exists_nondegenerate_noisyIterativeAlgorithm :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (_ : StandardBorelSpace Ω)
      (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (alg : NoisyIterativeAlgorithm Ω ℝ (Fin 2 → ℝ) 2 2 2 P),
      alg.p = 2 ∧ alg.L = 1 ∧ (∀ t, alg.η t = 1) ∧
      P.map alg.S = Measure.pi (fun _ : Fin 2 => gaussianReal 0 1) ∧
      IndepFun (alg.W 0) (fun ω => (fun s : Fin 2 => alg.Z s ω, alg.S ω)) P ∧
      (∀ t, alg.f t = isotropicGaussianDensity 2 1) := by
  let P₀ : Measure ℝ := gaussianReal 0 1
  have : IsProbabilityMeasure P₀ := inferInstance
  let PS : Measure (Fin 2 → ℝ) := Measure.pi (fun _ : Fin 2 => P₀)
  let Pξ1 : Measure (Fin 2 → ℝ) := Measure.pi (fun _ : Fin 2 => P₀)
  let Pξ : Measure (Fin 2 → Fin 2 → ℝ) := Measure.pi (fun _ : Fin 2 => Pξ1)
  let P : Measure TwoStepSpace := PS.prod Pξ
  have hind_S_ξ : IndepFun (fun ω : TwoStepSpace => ω.1) (fun ω : TwoStepSpace => ω.2) P := by
    rw [indepFun_iff_map_prod_eq_prod_map_map measurable_fst.aemeasurable
      measurable_snd.aemeasurable]
    simp [P, Measure.map_fst_prod, Measure.map_snd_prod]
  let Z_fn : Fin 2 → TwoStepSpace → (Fin 2 → ℝ) :=
    fun t ω => if t = 0 then ω.1 else fun j => ω.1 (1 - j)
  let alg : NoisyIterativeAlgorithm TwoStepSpace ℝ (Fin 2 → ℝ) 2 2 2 P :=
    { S := fun ω => ω.1
      measurable_S := measurable_fst
      Z := Z_fn
      measurable_Z := fun t => by
        dsimp [Z_fn]
        split_ifs
        · exact measurable_fst
        · exact Measurable.of_eval fun j => (measurable_pi_apply (1 - j)).comp measurable_fst
      W := twoStepIterate
      measurable_W := fun k => by
        fin_cases k
        · exact measurable_const
        · exact ((measurable_twoStepUpdate.comp
              (measurable_const.prodMk measurable_fst)).neg).add
            ((measurable_pi_apply 0).comp measurable_snd)
        · have hw1 : Measurable (fun ω : TwoStepSpace => -twoStepUpdate 0 ω.1 + ω.2 0) :=
            ((measurable_twoStepUpdate.comp
              (measurable_const.prodMk measurable_fst)).neg).add
            ((measurable_pi_apply 0).comp measurable_snd)
          have hZ1 : Measurable (fun ω : TwoStepSpace => fun j : Fin 2 => ω.1 (1 - j)) :=
            Measurable.of_eval fun j => (measurable_pi_apply (1 - j)).comp measurable_fst
          exact (hw1.sub (measurable_twoStepUpdate.comp (hw1.prodMk hZ1))).add
            ((measurable_pi_apply 1).comp measurable_snd)
      φ := fun w => w 1
      measurable_φ := measurable_pi_apply 1
      g := id
      measurable_g := measurable_id
      F := twoStepUpdate
      measurable_F := measurable_twoStepUpdate
      η := fun _ => 1
      stepSize_nonneg := fun _ => zero_le_one
      ξ := fun t ω => ω.2 t
      measurable_ξ := fun t => (measurable_pi_apply t).comp measurable_snd
      f := fun _ => isotropicGaussianDensity 2 1
      noise_density := fun _ => isNormalizedDensity_isotropicGaussianDensity 2 zero_lt_one
      update_eq := fun t ω => by
        fin_cases t <;> simp [twoStepIterate, Z_fn]
      noise_indep := fun t => by
        fin_cases t
        · have hind_ξ0_S : IndepFun (fun ω : TwoStepSpace => ω.2 0)
              (fun ω : TwoStepSpace => ω.1) P :=
            (hind_S_ξ.symm).comp (measurable_pi_apply 0) measurable_id
          let ψ : (Fin 2 → ℝ) →
              (Fin 1 → (Fin 2 → ℝ)) × (Fin 1 → (Fin 2 → ℝ)) × (Fin 2 → ℝ) :=
            fun s => ((fun _ => 0), (fun _ => s), s)
          have hψ : Measurable ψ :=
            (Measurable.of_eval fun _ => measurable_const).prodMk
              ((Measurable.of_eval fun _ => measurable_id).prodMk measurable_id)
          have h_comp := hind_ξ0_S.comp measurable_id hψ
          have h_eq : (fun ω : TwoStepSpace =>
              (prefixIterates twoStepIterate ((fun i : Fin 2 => i) ⟨0, by decide⟩).castSucc ω,
                prefixBatches Z_fn ((fun i : Fin 2 => i) ⟨0, by decide⟩).succ ω,
                ω.1)) =
              fun ω : TwoStepSpace => ψ ω.1 := by
            ext ω : 1
            refine Prod.ext ?_ (Prod.ext ?_ rfl)
            · ext j i; fin_cases j; rfl
            · ext j k; fin_cases j; rfl
          rw [h_eq]
          exact h_comp
        · have hind_ξ1_rest : IndepFun (fun ω : TwoStepSpace => ω.2 1)
              (fun ω : TwoStepSpace => (ω.1, ω.2 0)) P := by
            rw [indepFun_iff_measure_inter_preimage_eq_mul]
            intro A B hA hB
            have hA_pre :
                P ((fun ω : TwoStepSpace => ω.2 1) ⁻¹' A) = Pξ1 A := by
              have heq : (fun ω : TwoStepSpace => ω.2 1) ⁻¹' A =
                  Set.univ ×ˢ ((fun ξ : Fin 2 → Fin 2 → ℝ => ξ 1) ⁻¹' A) := by
                ext ω; simp
              rw [heq, Measure.prod_prod, measure_univ, one_mul,
                ← Measure.map_apply (measurable_pi_apply 1) hA,
                (measurePreserving_eval (fun _ : Fin 2 => Pξ1) 1).map_eq]
            have hB_pre :
                P ((fun ω : TwoStepSpace => (ω.1, ω.2 0)) ⁻¹' B) =
                  (PS.prod Pξ1) B := by
              dsimp [P]
              have hB_meas : MeasurableSet ((fun ω : TwoStepSpace => (ω.1, ω.2 0)) ⁻¹' B) :=
                (measurable_fst.prodMk ((measurable_pi_apply 0).comp measurable_snd)) hB
              rw [Measure.prod_apply hB_meas, Measure.prod_apply hB]
              refine lintegral_congr fun s => ?_
              have hsec : Prod.mk s ⁻¹' ((fun ω : TwoStepSpace => (ω.1, ω.2 0)) ⁻¹' B) =
                  (fun ξ : Fin 2 → Fin 2 → ℝ => ξ 0) ⁻¹' (Prod.mk s ⁻¹' B) := by
                ext ξ; simp
              rw [hsec, ← Measure.map_apply (measurable_pi_apply 0) (measurable_prodMk_left hB),
                (measurePreserving_eval (fun _ : Fin 2 => Pξ1) 0).map_eq]
            have hAB_pre :
                P ((fun ω : TwoStepSpace => ω.2 1) ⁻¹' A ∩
                  (fun ω : TwoStepSpace => (ω.1, ω.2 0)) ⁻¹' B) =
                (PS.prod Pξ1) B * Pξ1 A := by
              dsimp [P]
              have hmeas_AB : MeasurableSet
                  ((fun ω : TwoStepSpace => ω.2 1) ⁻¹' A ∩
                    (fun ω : TwoStepSpace => (ω.1, ω.2 0)) ⁻¹' B) :=
                ((measurable_pi_apply 1).comp measurable_snd hA).inter
                  ((measurable_fst.prodMk ((measurable_pi_apply 0).comp measurable_snd)) hB)
              rw [Measure.prod_apply hmeas_AB, Measure.prod_apply hB,
                ← lintegral_mul_const _ (measurable_measure_prodMk_left hB)]
              refine lintegral_congr fun s => ?_
              have hsec_pi :
                  Prod.mk s ⁻¹' ((fun ω : TwoStepSpace => ω.2 1) ⁻¹' A ∩
                    (fun ω : TwoStepSpace => (ω.1, ω.2 0)) ⁻¹' B) =
                  Set.univ.pi (fun i : Fin 2 => if i = 0 then Prod.mk s ⁻¹' B else A) := by
                ext ξ
                simp only [Set.mem_preimage, Set.mem_inter_iff, Set.mem_pi, Set.mem_univ,
                  forall_true_left]
                constructor
                · intro h i
                  fin_cases i
                  · exact h.2
                  · exact h.1
                · intro h
                  exact ⟨h 1, h 0⟩
              rw [hsec_pi, Measure.pi_pi, Fin.prod_univ_two]
              simp
            rw [hAB_pre, hA_pre, hB_pre, mul_comm]
          let ψ : (Fin 2 → ℝ) × (Fin 2 → ℝ) →
              (Fin 2 → (Fin 2 → ℝ)) × (Fin 2 → (Fin 2 → ℝ)) × (Fin 2 → ℝ) :=
            fun p =>
              (Fin.cases (motive := fun _ => Fin 2 → ℝ) 0
                (fun _ => -twoStepUpdate 0 p.1 + p.2),
                Fin.cases (motive := fun _ => Fin 2 → ℝ) p.1
                  (fun _ j => p.1 (1 - j)),
                p.1)
          have hψ : Measurable ψ := by
            refine (Measurable.of_eval fun j => ?_).prodMk
              ((Measurable.of_eval fun j => ?_).prodMk measurable_fst)
            · fin_cases j
              · exact measurable_const
              · have h0 : Measurable (fun _ : (Fin 2 → ℝ) × (Fin 2 → ℝ) => (0 : Fin 2 → ℝ)) :=
                  measurable_const
                exact ((measurable_twoStepUpdate.comp
                  (h0.prodMk measurable_fst)).neg).add measurable_snd
            · fin_cases j
              · exact measurable_fst
              · exact Measurable.of_eval fun k => (measurable_pi_apply (1 - k)).comp measurable_fst
          have h_comp := hind_ξ1_rest.comp measurable_id hψ
          have h_eq : (fun ω : TwoStepSpace =>
              (prefixIterates twoStepIterate ((fun i : Fin 2 => i) ⟨1, by decide⟩).castSucc ω,
                prefixBatches Z_fn ((fun i : Fin 2 => i) ⟨1, by decide⟩).succ ω,
                ω.1)) =
              fun ω : TwoStepSpace => ψ (ω.1, ω.2 0) := by
            ext ω : 1
            refine Prod.ext ?_ (Prod.ext ?_ rfl)
            · ext j i
              fin_cases j
              · rfl
              · dsimp [ψ, twoStepIterate]
                rw [show (1 : Fin 2) = Fin.succ 0 from rfl, Fin.cases_succ]
                rfl
            · ext j k
              fin_cases j <;> rfl
          rw [h_eq]
          exact h_comp
      noise_law := fun t => by
        have h_snd : P.map Prod.snd = Pξ := by
          simp [P, Measure.map_snd_prod]
        have h_eval : P.map (fun ω : TwoStepSpace => ω.2 t) = Pξ1 := by
          change P.map ((fun x : Fin 2 → Fin 2 → ℝ => x t) ∘ Prod.snd) = Pξ1
          rw [← Measure.map_map (measurable_pi_apply t) measurable_snd, h_snd,
            (measurePreserving_eval (fun _ : Fin 2 => Pξ1) t).map_eq]
        rw [h_eval]
        have hP₀_dens : P₀ = volume.withDensity (gaussianPDF 0 1) :=
          gaussianReal_of_var_ne_zero 0 one_ne_zero
        ext s hs
        rw [withDensity_apply _ hs]
        have h_pi_dens : Pξ1 = volume.withDensity
            (fun x : Fin 2 → ℝ => ENNReal.ofReal (isotropicGaussianDensity 2 1 x)) := by
          have hvol_pi : (volume : Measure (Fin 2 → ℝ)) =
              Measure.pi (fun _ : Fin 2 => (volume : Measure ℝ)) := volume_pi.symm
          refine Measure.pi_eq fun E hE => ?_
          rw [withDensity_apply _ (MeasurableSet.univ_pi hE),
            ← lintegral_indicator (MeasurableSet.univ_pi hE)]
          have h_prod_eq :
              (fun x : Fin 2 → ℝ =>
                (Set.univ.pi E).indicator
                  (fun y => ENNReal.ofReal (isotropicGaussianDensity 2 1 y)) x) =
              fun x => ∏ i : Fin 2, (E i).indicator (gaussianPDF 0 1) (x i) := by
            ext x
            by_cases hx : x ∈ Set.univ.pi E
            · rw [Set.indicator_of_mem hx, Fin.prod_univ_two,
                Set.indicator_of_mem (hx 0 trivial), Set.indicator_of_mem (hx 1 trivial),
                gaussianPDF_def, gaussianPDFReal_def,
                isotropicGaussianDensity_apply, Fin.sum_univ_two,
                ← ENNReal.ofReal_mul (by positivity)]
              congr 1
              simp only [NNReal.coe_one, sub_zero, Nat.cast_ofNat]
              have h1 : (2 * Real.pi * (1 : ℝ) ^ 2) ^ (-(2 : ℝ) / 2) =
                  (Real.sqrt (2 * Real.pi * 1))⁻¹ * (Real.sqrt (2 * Real.pi * 1))⁻¹ := by
                have hpos : 0 < 2 * Real.pi * 1 := by positivity
                rw [← mul_inv, Real.mul_self_sqrt hpos.le, ← Real.rpow_neg_one (2 * Real.pi * 1)]
                congr 1 <;> norm_num
              rw [h1]
              calc ((Real.sqrt (2 * Real.pi * 1))⁻¹ * (Real.sqrt (2 * Real.pi * 1))⁻¹) *
                    Real.exp (-(x 0 ^ 2 / (2 * 1 ^ 2) + x 1 ^ 2 / (2 * 1 ^ 2)))
                  = ((Real.sqrt (2 * Real.pi * 1))⁻¹ * (Real.sqrt (2 * Real.pi * 1))⁻¹) *
                      (Real.exp (-x 0 ^ 2 / (2 * 1)) * Real.exp (-x 1 ^ 2 / (2 * 1))) := by
                      rw [← Real.exp_add]
                      congr 2
                      ring
                _ = (Real.sqrt (2 * Real.pi * 1))⁻¹ * Real.exp (-x 0 ^ 2 / (2 * 1)) *
                      ((Real.sqrt (2 * Real.pi * 1))⁻¹ * Real.exp (-x 1 ^ 2 / (2 * 1))) := by
                      ring
            · rw [Set.indicator_of_notMem hx]
              simp only [Set.mem_pi, Set.mem_univ, forall_true_left, not_forall] at hx
              obtain ⟨i, hi⟩ := hx
              symm
              exact Finset.prod_eq_zero (Finset.mem_univ i)
                (Set.indicator_of_notMem hi (gaussianPDF 0 1))
          rw [h_prod_eq, hvol_pi]
          have h_fub :
              (∫⁻ x : Fin 2 → ℝ, ∏ i : Fin 2, (E i).indicator (gaussianPDF 0 1) (x i)
                ∂Measure.pi fun _ : Fin 2 => (volume : Measure ℝ)) =
                ∏ i : Fin 2, ∫⁻ y : ℝ, (E i).indicator (gaussianPDF 0 1) y := by
            have hemp := (measurePreserving_finTwoArrow (volume : Measure ℝ)).symm
            rw [← hemp.lintegral_comp_emb MeasurableEquiv.finTwoArrow.symm.measurableEmbedding]
            simp only [Fin.prod_univ_two, MeasurableEquiv.finTwoArrow_symm_apply,
              Fin.cons_zero, Fin.cons_one]
            exact lintegral_prod_mul ((measurable_gaussianPDF 0 1).indicator (hE 0)).aemeasurable
              ((measurable_gaussianPDF 0 1).indicator (hE 1)).aemeasurable
          rw [h_fub, Fin.prod_univ_two, Fin.prod_univ_two]
          congr 1
          · rw [hP₀_dens, withDensity_apply _ (hE 0), ← lintegral_indicator (hE 0)]
          · rw [hP₀_dens, withDensity_apply _ (hE 1), ← lintegral_indicator (hE 1)]
        rw [h_pi_dens, withDensity_apply _ hs]
      p := 2
      p_pos := zero_lt_two
      L := 1
      assumption1 := fun k hk _ => by
        have hk0 : k = 0 := by omega
        subst hk0
        let g : TwoStepSpace → (Fin 1 → (Fin 2 → ℝ)) × (Fin 2 → ℝ) :=
          fun ω => (prefixBatches Z_fn ⟨0 + 1, Nat.lt_succ_of_lt hk⟩ ω, ω.1)
        have h_left : Measurable[MeasurableSpace.comap g inferInstance]
            (Z_fn ⟨0 + 1, hk⟩) := by
          let proj : (Fin 1 → (Fin 2 → ℝ)) × (Fin 2 → ℝ) → (Fin 2 → ℝ) :=
            fun p j => p.2 (1 - j)
          have hproj : Measurable proj :=
            Measurable.of_eval fun j => (measurable_pi_apply (1 - j)).comp measurable_snd
          have h_eq : Z_fn ⟨0 + 1, hk⟩ = proj ∘ g := by
            ext ω j; rfl
          rw [h_eq]
          exact hproj.comp (comap_measurable g)
        exact ProbabilityTheory.condIndepFun_of_measurable_left h_left
          (by
            refine Measurable.of_eval fun j => ?_
            fin_cases j
            · exact measurable_const
            · exact ((measurable_twoStepUpdate.comp
                (measurable_const.prodMk measurable_fst)).neg).add
                ((measurable_pi_apply 0).comp measurable_snd))
      assumption2 := ⟨zero_le_one, fun w b => lpNorm_two_twoStepUpdate_le_one w b⟩ }
  have h_w0_indep :
      IndepFun (alg.W 0) (fun ω => (fun s : Fin 2 => alg.Z s ω, alg.S ω)) P := by
    have h_w0 : alg.W 0 = fun _ : TwoStepSpace => (0 : Fin 2 → ℝ) := by
      ext ω i; rfl
    rw [h_w0]
    exact ProbabilityTheory.indepFun_const_left (0 : Fin 2 → ℝ) _
  exact ⟨TwoStepSpace, inferInstance, inferInstance, P, inferInstance, alg, rfl, rfl,
    fun t => by fin_cases t <;> rfl, by simp [alg, P, PS, P₀, Measure.map_fst_prod],
    h_w0_indep, fun t => by fin_cases t <;> rfl⟩

/-- Concrete non-degenerate joint domain witness for the high-probability generalization bound
`generalizationError_tail_gaussian_l2`: combining `exists_nondegenerate_noisyIterativeAlgorithm`
with bounded non-constant loss $\ell(w, z) = \frac{1}{2}\sin(w_0 + z) \in [-1/2, 1/2]$ (whose
centered version is sub-Gaussian with parameter $\sigma_{\mathrm{sub}}^2 = 1$ via
`ProbabilityTheory.hasSubgaussianMGF_of_mem_Icc_of_integral_eq_zero`), all hypotheses and the
conclusion of `generalizationError_tail_gaussian_l2` hold jointly at $t = 1$. -/
theorem exists_nondegenerate_subGaussian_tail_bound :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (_ : StandardBorelSpace Ω)
      (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (alg : NoisyIterativeAlgorithm Ω ℝ (Fin 2 → ℝ) 2 2 2 P)
      (ℓ : (Fin 2 → ℝ) → ℝ → ℝ),
      alg.p = 2 ∧ alg.L = 1 ∧ (∀ t, alg.η t = 1) ∧
      (∀ t, alg.f t = isotropicGaussianDensity 2 1) ∧
      P.map alg.S = Measure.pi (fun _ : Fin 2 => gaussianReal 0 1) ∧
      Measurable (Function.uncurry ℓ) ∧
      (∃ w z₁ z₂, ℓ w z₁ ≠ ℓ w z₂) ∧
      P.real {ω | 1 ≤ |generalizationError (gaussianReal 0 1) ℓ (alg.S ω) (alg.output ω)|} ≤
        2 * Real.exp (-((2 : ℝ) * 1 ^ 2 / (2 * ((1 : ℝ≥0) : ℝ)) -
          ∑ s : Fin 2, Real.log (lpBallVolume 2 2 (alg.η s * alg.L) /
              (2 * Real.pi * (1 : ℝ) ^ 2) ^ ((2 : ℝ) / 2) +
            (1 / Real.Gamma ((2 : ℝ) / 2)) *
              ∑ i ∈ Finset.range 2,
                (Nat.choose (2 - 1) i : ℝ) * Real.Gamma (((i : ℝ) + 1) / 2) *
                  (alg.η s * alg.L / (1 * Real.sqrt 2)) ^ (2 - 1 - i)))) := by
  obtain ⟨Ω, hΩ, hSB, P, hP, alg, hp, hL, hη, hS_iid, hW0, hf⟩ :=
    exists_nondegenerate_noisyIterativeAlgorithm
  let P_Z : Measure ℝ := gaussianReal 0 1
  let ℓ : (Fin 2 → ℝ) → ℝ → ℝ := fun w z => Real.sin (w 0 + z) / 2
  have hℓ_meas : Measurable (Function.uncurry ℓ) :=
    (Real.measurable_sin.comp
      (((measurable_pi_apply 0).comp measurable_fst).add measurable_snd)).div_const 2
  have hℓ_bdd : ∀ w z, ℓ w z ∈ Set.Icc (-(1 / 2 : ℝ)) (1 / 2) := by
    intro w z
    dsimp [ℓ]
    have h1 := Real.neg_one_le_sin (w 0 + z)
    have h2 := Real.sin_le_one (w 0 + z)
    constructor <;> linarith
  have h_subg : ∀ w : Fin 2 → ℝ,
      ProbabilityTheory.HasSubgaussianMGF (fun z => ℓ w z - trueRisk P_Z ℓ w) (1 : ℝ≥0) P_Z := by
    intro w
    have h_meas_w : Measurable (ℓ w) :=
      (Real.measurable_sin.comp (measurable_const.add measurable_id)).div_const 2
    have h_int_w : Integrable (ℓ w) P_Z :=
      Integrable.of_bound h_meas_w.aestronglyMeasurable (1 / 2)
        (Filter.Eventually.of_forall fun z => by
          rw [Real.norm_eq_abs, abs_le]
          exact hℓ_bdd w z)
    have h_mean_le : trueRisk P_Z ℓ w ∈ Set.Icc (-(1 / 2 : ℝ)) (1 / 2) := by
      rw [trueRisk_def]
      constructor
      · have h_const : -(1 / 2 : ℝ) = ∫ _ : ℝ, -(1 / 2 : ℝ) ∂P_Z := by simp
        rw [h_const]
        exact integral_mono (integrable_const _) h_int_w fun z => (hℓ_bdd w z).1
      · have h_const : (1 / 2 : ℝ) = ∫ _ : ℝ, (1 / 2 : ℝ) ∂P_Z := by simp
        rw [h_const]
        exact integral_mono h_int_w (integrable_const _) fun z => (hℓ_bdd w z).2
    have h_cent_bdd : ∀ᵐ z ∂P_Z,
        ℓ w z - trueRisk P_Z ℓ w ∈ Set.Icc (-(1 : ℝ)) 1 := by
      refine Filter.Eventually.of_forall fun z => ?_
      have h1 := hℓ_bdd w z
      rw [Set.mem_Icc] at h1 h_mean_le ⊢
      constructor <;> linarith
    have h_cent_zero : ∫ z, (ℓ w z - trueRisk P_Z ℓ w) ∂P_Z = 0 := by
      rw [integral_sub h_int_w (integrable_const _), trueRisk_def]
      simp
    have h_sg := ProbabilityTheory.hasSubgaussianMGF_of_mem_Icc_of_integral_eq_zero
      (h_meas_w.aemeasurable.sub aemeasurable_const) h_cent_bdd h_cent_zero
    have h_param : ((‖(1 : ℝ) - (-(1 : ℝ))‖₊ / 2) ^ 2 : ℝ≥0) = (1 : ℝ≥0) := by
      ext
      simp
      norm_num
    rwa [h_param] at h_sg
  have hℓ_nontriv : ∃ w z₁ z₂, ℓ w z₁ ≠ ℓ w z₂ :=
    ⟨0, Real.pi / 2, 0, by simp [ℓ]⟩
  exact ⟨Ω, hΩ, hSB, P, hP, alg, ℓ, hp, hL, hη, hf, hS_iid, hℓ_meas, hℓ_nontriv,
    generalizationError_tail_gaussian_l2 (by decide) alg hp hW0 (fun _ => zero_lt_one) hf
      P_Z (by decide) (by norm_num) zero_le_one hℓ_meas hS_iid h_subg⟩

/-- **Step-level counterexample to the inverted Laplace parameterization in Theorem 8
(`main.tex:526`)**:
At $d = 1$, $T = 1$, $\eta_0 = 1$, $L = 1$, and $\sigma_0 = 10$, the literal density
$\mathrm{Lap}(0, \sqrt{2}/\sigma_0)$ (`TauCeti.Probability.laplacePDFReal 0 (Real.sqrt 2 / 10)`)
is a valid symmetric unimodal probability density, yet its exact single-step leakage term
$f_0(0) V_1(1, 1) + h(1, 1, f_0, 1) = 1 + 5\sqrt{2}$ strictly exceeds the Theorem 8
upper bound $V_1(1, 1) / (10\sqrt{2}) + 1 = 1 + \sqrt{2}/10$. -/
theorem thm_l1_laplace_parameterization_counterexample :
    let f₀ : ℝ → ℝ := TauCeti.Probability.laplacePDFReal 0 (Real.sqrt 2 / 10)
    IsNormalizedDensity (productDensity 1 f₀) ∧
      IsMaximizedAtZero (productDensity 1 f₀) ∧
      Real.log (lpBallVolume 1 1 1 / (10 * Real.sqrt 2) ^ 1 +
        ∑ i ∈ Finset.range 1, (Real.sqrt 2 * 1 / 10) ^ i / (Nat.factorial i : ℝ)) <
      Real.log (productDensity 1 f₀ 0 * lpBallVolume 1 1 1 +
        ballLeakageIntegral 1 1 (productDensity 1 f₀) 1) := by
  dsimp only
  have hb : 0 < Real.sqrt 2 / 10 := by positivity
  have hsqrt2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr zero_lt_two
  have hsqrt2_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt zero_le_two
  refine ⟨isNormalizedDensity_laplacePDFReal 0 hb,
    isMaximizedAtZero_productDensity 1 (TauCeti.Probability.laplacePDFReal_nonneg 0 _)
      (isSymmetricNonincreasing1D_laplacePDFReal hb), ?_⟩
  have hvol : lpBallVolume 1 1 1 = 2 := by rw [lpBallVolume_one_eq le_rfl zero_le_one]; norm_num
  have h_scale : (1 / 5 : ℝ) / Real.sqrt 2 = Real.sqrt 2 / 10 := by
    rw [div_eq_div_iff (by positivity) (by positivity)]; ring_nf; rw [hsqrt2_sq]
  have h_leak : ballLeakageIntegral 1 1
      (productDensity 1 (TauCeti.Probability.laplacePDFReal 0 (Real.sqrt 2 / 10))) 1 = 1 := by
    rw [← h_scale]
    exact ballLeakageIntegral_laplace_one_div_sqrt_two (by positivity) zero_le_one
  have hf0_zero :
      productDensity 1 (TauCeti.Probability.laplacePDFReal 0 (Real.sqrt 2 / 10)) 0 *
        lpBallVolume 1 1 1 +
      ballLeakageIntegral 1 1
        (productDensity 1 (TauCeti.Probability.laplacePDFReal 0 (Real.sqrt 2 / 10))) 1 =
      1 + 5 * Real.sqrt 2 := by
    rw [hvol, h_leak, productDensity_def, Fin.prod_univ_one,
      TauCeti.Probability.laplacePDFReal_of_pos hb]
    simp only [Pi.zero_apply, sub_zero, abs_zero, neg_zero, zero_div, Real.exp_zero, mul_one]
    have hinv : (2 * (Real.sqrt 2 / 10))⁻¹ * 2 = 5 * Real.sqrt 2 := by
      field_simp; ring_nf; rw [hsqrt2_sq]; norm_num
    linarith
  have h_rhs :
      lpBallVolume 1 1 1 / (10 * Real.sqrt 2) ^ 1 +
        ∑ i ∈ Finset.range 1, (Real.sqrt 2 * 1 / 10) ^ i / (Nat.factorial i : ℝ) =
      1 + Real.sqrt 2 / 10 := by
    rw [hvol, Finset.sum_range_one]
    simp only [pow_one, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one]
    nth_rw 1 [← hsqrt2_sq]; rw [sq, mul_div_mul_right _ _ hsqrt2_pos.ne']; ring
  rw [hf0_zero, h_rhs]
  exact Real.log_lt_log (by positivity) (by linarith)

private lemma maximalLeakage_congr_ae_main {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) [IsProbabilityMeasure μ]
    {κ₁ κ₂ : ProbabilityTheory.Kernel X Y} [ProbabilityTheory.IsMarkovKernel κ₁]
    [ProbabilityTheory.IsMarkovKernel κ₂] (h : κ₁ =ᵐ[μ] κ₂) :
    InformationTheory.maximalLeakage μ κ₁ = InformationTheory.maximalLeakage μ κ₂ := by
  have hcomp : μ ⊗ₘ κ₁ = μ ⊗ₘ κ₂ := by
    refine Measure.ext_prod fun {s t} hs ht => ?_
    rw [Measure.compProd_apply_prod hs ht, Measure.compProd_apply_prod hs ht,
      ← lintegral_indicator hs, ← lintegral_indicator hs]
    refine lintegral_congr_ae ?_
    filter_upwards [h] with x hx
    by_cases hxs : x ∈ s <;> simp [hxs, hx]
  rw [InformationTheory.maximalLeakage_def, InformationTheory.sibsonMutualInfo_def ⊤,
    InformationTheory.maximalLeakage_def, InformationTheory.sibsonMutualInfo_def ⊤, hcomp]

private lemma iSup_eq_essSup_of_singleton_ne_zero {α : Type*} [MeasurableSpace α]
    (μ : Measure α) (hμ : ∀ a, μ {a} ≠ 0) (f : α → ℝ≥0∞) :
    ⨆ a, f a = essSup f μ := by
  refine le_antisymm (iSup_le fun a => ?_)
    (essSup_le_of_ae_le _ (Filter.Eventually.of_forall fun a => le_iSup f a))
  by_contra! hlt
  have hnull : μ {x | ¬ f x ≤ essSup f μ} = 0 := ae_iff.mp (ae_le_essSup (μ := μ))
  exact hμ a (measure_mono_null (fun x hx => by
    rw [Set.mem_singleton_iff.mp hx]; exact not_le.mpr hlt) hnull)

private lemma iSup_fin1_bool_eq_max (F : (Fin 1 → Bool) → ℝ≥0∞) :
    ⨆ s : Fin 1 → Bool, F s = max (F (fun _ => true)) (F (fun _ => false)) := by
  refine le_antisymm (iSup_le fun s => ?_)
    (max_le (le_iSup F (fun _ => true)) (le_iSup F (fun _ => false)))
  cases hs : s 0
  · rw [show s = fun _ => false from funext fun i => by fin_cases i; exact hs]
    exact le_max_right _ _
  · rw [show s = fun _ => true from funext fun i => by fin_cases i; exact hs]
    exact le_max_left _ _

/-- **End-to-end counterexample to the literal Laplace scale in Theorem 8 (`main.tex:526`)**:
There exists a concrete noisy iterative algorithm with $d = 1$, $T = 1$, $n = 1$, $p = 1$,
$L = 1$, $\eta_0 = 1$, initialization $W_0$ independent of $(Z_0, S)$, and i.i.d. noise
components $\xi_0 \sim \mathrm{Lap}(0, \sqrt{2}/\sigma_0)$ at $\sigma_0 = 10$ whose true
maximal leakage $\mathcal{L}(S \to W_{\mathrm{out}})$ strictly exceeds the claimed upper bound
in Eq. (42) (`main.tex:528`). -/
theorem thm_l1_laplace_literal_counterexample :
    ∃ (Ω 𝒵 ℬ : Type) (_ : MeasurableSpace Ω) (_ : StandardBorelSpace Ω)
      (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (_ : MeasurableSpace 𝒵) (_ : StandardBorelSpace 𝒵) (_ : Nonempty 𝒵)
      (_ : MeasurableSpace ℬ) (_ : StandardBorelSpace ℬ) (_ : Nonempty ℬ)
      (alg : NoisyIterativeAlgorithm Ω 𝒵 ℬ 1 1 1 P),
      alg.p = 1 ∧ alg.L = 1 ∧ (∀ t, alg.η t = 1) ∧
      IndepFun (alg.W 0) (fun ω => (fun s : Fin 1 => alg.Z s ω, alg.S ω)) P ∧
      (∀ t, alg.f t =
        productDensity 1 (TauCeti.Probability.laplacePDFReal 0 (Real.sqrt 2 / 10))) ∧
      ENNReal.ofReal (∑ t : Fin 1,
        Real.log (lpBallVolume 1 1 (alg.η t * alg.L) / (10 * Real.sqrt 2) ^ 1 +
          ∑ i ∈ Finset.range 1,
            (Real.sqrt 2 * alg.η t * alg.L / 10) ^ i / (Nat.factorial i : ℝ))) <
      InformationTheory.maximalLeakage (P.map alg.S) (condDistrib alg.output alg.S P) := by
  let b : ℝ := Real.sqrt 2 / 10
  have hb : 0 < b := by positivity
  let f₀ : ℝ → ℝ := TauCeti.Probability.laplacePDFReal 0 b
  let f₁ : (Fin 1 → ℝ) → ℝ := productDensity 1 f₀
  have hnorm : IsNormalizedDensity f₁ := isNormalizedDensity_laplacePDFReal 0 hb
  let PS : Measure Bool := (1 / 2 : ℝ≥0∞) • Measure.count
  have hPS_univ : PS Set.univ = 1 := by
    rw [smul_apply, smul_eq_mul, Measure.count_univ, ENat.card_eq_coe_fintype_card,
      Fintype.card_bool]
    simpa using ENNReal.inv_mul_cancel (by norm_num) (by norm_num)
  have hPS : IsProbabilityMeasure PS := ⟨hPS_univ⟩
  let Pξ1 : Measure (Fin 1 → ℝ) := volume.withDensity (fun x => ENNReal.ofReal (f₁ x))
  have hPξ1 : IsProbabilityMeasure Pξ1 := ⟨by
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      hnorm.lintegral_ofReal_eq_one]⟩
  let Space := Bool × (Fin 1 → ℝ)
  let P : Measure Space := PS.prod Pξ1
  have hind_S_ξ : IndepFun (fun ω : Space => ω.1) (fun ω : Space => ω.2) P := by
    rw [indepFun_iff_map_prod_eq_prod_map_map measurable_fst.aemeasurable
      measurable_snd.aemeasurable, show (fun ω : Space => (ω.1, ω.2)) = id from funext fun _ => rfl,
      Measure.map_id]
    change P = (P.map Prod.fst).prod (P.map Prod.snd)
    simp only [P, Measure.map_fst_prod, Measure.map_snd_prod, hPS_univ, measure_univ, one_smul]
  let F_fn : (Fin 1 → ℝ) → Bool → (Fin 1 → ℝ) := fun _ z _ => if z then -1 else 1
  let W_fn : Fin 2 → Space → (Fin 1 → ℝ)
    | ⟨0, _⟩ => fun _ => 0
    | ⟨1, _⟩ => fun ω => (fun _ => if ω.1 then 1 else -1) + ω.2
  let alg : NoisyIterativeAlgorithm Space Bool Bool 1 1 1 P :=
    { S := fun ω _ => ω.1
      measurable_S := Measurable.of_eval fun _ => measurable_fst
      Z := fun _ ω => ω.1
      measurable_Z := fun _ => measurable_fst
      W := W_fn
      measurable_W := fun k => by
        fin_cases k
        · exact measurable_const
        · exact (Measurable.of_eval fun _ =>
            (Measurable.of_discrete (f := fun b : Bool => if b then (1 : ℝ) else -1)).comp
              measurable_fst).add measurable_snd
      φ := fun w => w 0
      measurable_φ := measurable_pi_apply 0
      g := id
      measurable_g := measurable_id
      F := F_fn
      measurable_F := Measurable.of_eval fun _ =>
        (Measurable.of_discrete (f := fun z : Bool => if z then (-1 : ℝ) else 1)).comp
          measurable_snd
      η := fun _ => 1
      stepSize_nonneg := fun _ => zero_le_one
      ξ := fun _ ω => ω.2
      measurable_ξ := fun _ => measurable_snd
      f := fun _ => f₁
      noise_density := fun _ => hnorm
      update_eq := fun t ω => by
        obtain rfl : t = 0 := Fin.eq_zero t
        ext i; dsimp [W_fn, F_fn]; cases ω.1 <;> simp
      noise_indep := fun t => by
        obtain rfl : t = 0 := Fin.eq_zero t
        let ψ : Bool → (Fin 1 → (Fin 1 → ℝ)) × (Fin 1 → Bool) × (Fin 1 → Bool) :=
          fun s => ((fun _ => 0), (fun _ => s), (fun _ => s))
        have h_eq : (fun ω : Space =>
            (prefixIterates W_fn (0 : Fin 1).castSucc ω,
              prefixBatches (fun _ ω => ω.1) (0 : Fin 1).succ ω,
              fun _ : Fin 1 => ω.1)) = fun ω : Space => ψ ω.1 := by
          ext ω : 1
          refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> (ext j; fin_cases j; rfl)
        rw [h_eq]
        exact hind_S_ξ.symm.comp measurable_id (Measurable.of_discrete : Measurable ψ)
      noise_law := fun _ => by
        change P.map Prod.snd = Pξ1
        simp only [P, Measure.map_snd_prod, hPS_univ, one_smul]
      p := 1
      p_pos := zero_lt_one
      L := 1
      assumption1 := fun k hk _ => by omega
      assumption2 := ⟨zero_le_one, fun w z => by
        rw [lpNorm_one, Fin.sum_univ_one]; dsimp [F_fn]; cases z <;> norm_num⟩ }
  have hW0 : IndepFun (alg.W 0) (fun ω => (fun s : Fin 1 => alg.Z s ω, alg.S ω)) P := by
    have h0 : alg.W 0 = fun _ : Space => (0 : Fin 1 → ℝ) := by ext ω i; rfl
    rw [h0]; exact ProbabilityTheory.indepFun_const_left (0 : Fin 1 → ℝ) _
  let ψ_out : (Fin 1 → Bool) → (Fin 1 → ℝ) := fun s _ => if s 0 then 1 else -1
  let dens : (Fin 1 → Bool) → (Fin 1 → ℝ) → ℝ := fun s y => f₁ (y - ψ_out s)
  have hdens_meas : Measurable (Function.uncurry dens) :=
    hnorm.1.comp (measurable_snd.sub
      ((Measurable.of_discrete : Measurable ψ_out).comp measurable_fst))
  let κ : ProbabilityTheory.Kernel (Fin 1 → Bool) (Fin 1 → ℝ) :=
    { toFun := fun s => volume.withDensity (fun y => ENNReal.ofReal (dens s y))
      measurable' := by
        refine Measure.measurable_of_measurable_coe _ fun E hE => ?_
        have heq : (fun s => (volume.withDensity (fun y => ENNReal.ofReal (dens s y))) E) =
            fun s => ∫⁻ y, E.indicator 1 y * ENNReal.ofReal (dens s y) := by
          ext s; rw [withDensity_apply _ hE, ← lintegral_indicator hE]
          exact lintegral_congr fun y => by by_cases hy : y ∈ E <;> simp [hy]
        rw [heq]
        exact ((measurable_one.indicator hE).comp measurable_snd |>.mul
          (ENNReal.measurable_ofReal.comp hdens_meas)).lintegral_prod_right' }
  have hκ_eq : ∀ s : (Fin 1 → Bool),
      κ s = (P.map (alg.ξ 0)).map (fun u => ψ_out s + u) := by
    intro s
    have h_law : P.map (alg.ξ 0) = Pξ1 := by
      change P.map Prod.snd = Pξ1; simp only [P, Measure.map_snd_prod, hPS_univ, one_smul]
    rw [h_law]
    have hemp := measurePreserving_add_left (volume : Measure (Fin 1 → ℝ)) (ψ_out s)
    ext E hE
    rw [Measure.map_apply (measurable_const_add _) hE,
      withDensity_apply _ ((measurable_const_add _) hE),
      ← lintegral_indicator ((measurable_const_add _) hE)]
    have h_comp : ∫⁻ u, ((fun u => ψ_out s + u) ⁻¹' E).indicator
          (fun x => ENNReal.ofReal (f₁ x)) u =
        ∫⁻ y, E.indicator (fun y => ENNReal.ofReal (dens s y)) y := by
      have h_eq_pre : (fun u => ((fun u => ψ_out s + u) ⁻¹' E).indicator
            (fun x => ENNReal.ofReal (f₁ x)) u) =
          (fun u => E.indicator (fun y => ENNReal.ofReal (dens s y)) (ψ_out s + u)) := by
        ext u; by_cases hu : ψ_out s + u ∈ E <;> simp [hu, dens]
      rw [h_eq_pre]
      exact hemp.lintegral_comp ((ENNReal.measurable_ofReal.comp
        (hdens_meas.comp (measurable_const.prodMk measurable_id))).indicator hE)
    dsimp [κ]
    rw [h_comp, lintegral_indicator hE, withDensity_apply _ hE]
  have hκ_markov : ProbabilityTheory.IsMarkovKernel κ := ⟨fun s => ⟨by
    rw [hκ_eq s, Measure.map_apply (measurable_const_add _) MeasurableSet.univ,
      Set.preimage_univ, measure_univ]⟩⟩
  have hind_ξ0_S : IndepFun (alg.ξ 0) alg.S P :=
    hind_S_ξ.symm.comp measurable_id
      (Measurable.of_discrete (f := fun b : Bool => fun _ : Fin 1 => b))
  have h_cd : condDistrib alg.output alg.S P =ᵐ[P.map alg.S] κ := by
    have h_out : alg.output = fun ω => ψ_out (alg.S ω) + alg.ξ 0 ω := by
      ext ω i; simp [NoisyIterativeAlgorithm.output_apply, alg, W_fn, ψ_out]
    rw [h_out]
    exact NoisyIterativeAlgorithm.condDistrib_additive_noise alg.measurable_S
      (alg.measurable_ξ 0) hind_ξ0_S Measurable.of_discrete hκ_eq
  have h_prob_S : IsProbabilityMeasure (P.map alg.S) :=
    ⟨by rw [Measure.map_apply alg.measurable_S MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  have h_ml_eq : InformationTheory.maximalLeakage (P.map alg.S) (condDistrib alg.output alg.S P) =
      InformationTheory.maximalLeakage (P.map alg.S) κ :=
    maximalLeakage_congr_ae_main (P.map alg.S) h_cd
  have h_S_pos : ∀ s : Fin 1 → Bool, P.map alg.S {s} ≠ 0 := by
    intro s
    rw [Measure.map_apply alg.measurable_S (measurableSet_singleton s)]
    have hpre : alg.S ⁻¹' {s} = ({s 0} : Set Bool) ×ˢ Set.univ := by
      ext ω
      exact ⟨fun h => ⟨congrFun h 0, Set.mem_univ _⟩, fun ⟨h, _⟩ => funext fun i => by
        fin_cases i; exact h⟩
    rw [hpre, Measure.prod_prod, measure_univ, mul_one]; simp [PS]
  let g_max : (Fin 1 → ℝ) → ℝ := fun y => max (f₀ (y 0 - 1)) (f₀ (y 0 + 1))
  have hg_meas : Measurable g_max :=
    ((TauCeti.Probability.measurable_laplacePDFReal 0 b).comp
      ((measurable_pi_apply 0).sub measurable_const)).max
      ((TauCeti.Probability.measurable_laplacePDFReal 0 b).comp
        ((measurable_pi_apply 0).add measurable_const))
  have hg_eq : ∀ y : Fin 1 → ℝ,
      ENNReal.ofReal (g_max y) = essSup (fun s => ENNReal.ofReal (dens s y)) (P.map alg.S) := by
    intro y
    have ht : ENNReal.ofReal (dens (fun _ => true) y) = ENNReal.ofReal (f₀ (y 0 - 1)) := by
      simp [dens, f₁, ψ_out]
    have hf : ENNReal.ofReal (dens (fun _ => false) y) = ENNReal.ofReal (f₀ (y 0 + 1)) := by
      simp [dens, f₁, ψ_out, sub_neg_eq_add]
    rw [← iSup_eq_essSup_of_singleton_ne_zero (P.map alg.S) h_S_pos
        (fun s => ENNReal.ofReal (dens s y)),
      iSup_fin1_bool_eq_max (fun s => ENNReal.ofReal (dens s y)), ht, hf]
    rw [ENNReal.ofReal_max]
  have hg_nonneg : ∀ y, 0 ≤ g_max y :=
    fun y => le_max_of_le_left (TauCeti.Probability.laplacePDFReal_nonneg 0 b _)
  have hg_int : Integrable g_max volume := by
    let s1 : Fin 1 → ℝ := fun _ => 1
    refine Integrable.mono' ((hnorm.integrable.comp_sub_right s1).add
        (hnorm.integrable.comp_add_right s1)) hg_meas.aestronglyMeasurable
      (Filter.Eventually.of_forall fun y => ?_)
    rw [Real.norm_of_nonneg (hg_nonneg y),
      show g_max y = max (f₁ (y - s1)) (f₁ (y + s1)) from by simp [g_max, f₁, s1]]
    exact max_le (le_add_of_nonneg_right (hnorm.2.1 _)) (le_add_of_nonneg_left (hnorm.2.1 _))
  let Z : ℝ := ∫ y : Fin 1 → ℝ, g_max y
  have hZ_lower : 4 / 3 ≤ Z := by
    let e := MeasurableEquiv.funUnique (Fin 1) ℝ
    have he : MeasurePreserving e volume volume := volume_preserving_funUnique (Fin 1) ℝ
    let g₁ : ℝ → ℝ := fun u => max (f₀ (u - 1)) (f₀ (u + 1))
    have hZ_eq : Z = ∫ u : ℝ, g₁ u := he.integral_comp' g₁
    have hf₀_int : Integrable f₀ volume := TauCeti.Probability.integrable_laplacePDFReal 0
    have hg₁_int : Integrable g₁ volume := by
      rw [show g₁ = fun u => g_max (e.symm u) from by ext u; simp [g₁, g_max, e]]
      exact (he.symm.integrable_comp_emb e.symm.measurableEmbedding).2 hg_int
    have hf₀_pos_int : ∫ v in (0 : ℝ)..1, f₀ v = 1 / 2 - (1 / 2) * Real.exp (-1 / b) := by
      let F : ℝ → ℝ := fun v => -(1 / 2) * Real.exp (-v / b)
      have hderiv : ∀ v ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt F ((2 * b)⁻¹ * Real.exp (-v / b)) v := by
        intro v _
        have hd1 : HasDerivAt (fun x => -x / b) (-(1 / b)) v := by
          simpa [neg_div, one_div] using ((hasDerivAt_id v).neg).div_const b
        refine (((Real.hasDerivAt_exp (-v / b)).comp v hd1).const_mul (-(1 / 2 : ℝ))).congr_deriv ?_
        field_simp [hb.ne']
      have h_eq_on : Set.EqOn f₀ (fun v => (2 * b)⁻¹ * Real.exp (-v / b)) (Set.uIcc 0 1) := by
        intro v hv; rw [Set.uIcc_of_le zero_le_one] at hv
        rw [show f₀ v = TauCeti.Probability.laplacePDFReal 0 b v from rfl,
          TauCeti.Probability.laplacePDFReal_of_pos hb, sub_zero, abs_of_nonneg hv.1]
      rw [intervalIntegral.integral_congr h_eq_on, intervalIntegral.integral_eq_sub_of_hasDerivAt
        hderiv ((continuous_const.mul (Real.continuous_exp.comp
          (continuous_neg.div_const b))).intervalIntegrable 0 1)]
      dsimp [F]; simp [neg_div]; ring
    have hf₀_sym_int : ∫ v in (-1 : ℝ)..1, f₀ v = 1 - Real.exp (-1 / b) := by
      rw [← intervalIntegral.integral_add_adjacent_intervals
        (hf₀_int.intervalIntegrable : IntervalIntegrable f₀ volume (-1) 0)
        hf₀_int.intervalIntegrable]
      have h_neg : ∫ v in (-1 : ℝ)..0, f₀ v = ∫ v in (0 : ℝ)..1, f₀ v := by
        have h_even : ∀ v, f₀ (-v) = f₀ v := fun v => by
          simp [f₀, TauCeti.Probability.laplacePDFReal_of_pos hb]
        calc ∫ v in (-1 : ℝ)..0, f₀ v
            = ∫ v in (-1 : ℝ)..(-0 : ℝ), f₀ v := by rw [neg_zero]
          _ = ∫ v in (0 : ℝ)..1, f₀ (-v) :=
                (intervalIntegral.integral_comp_neg f₀ (a := 0) (b := 1)).symm
          _ = ∫ v in (0 : ℝ)..1, f₀ v := intervalIntegral.integral_congr fun v _ => h_even v
      rw [h_neg, hf₀_pos_int]; ring
    have h_right : 1 - Real.exp (-1 / b) ≤ ∫ u in (0 : ℝ)..2, g₁ u := by
      rw [← show ∫ u in (0 : ℝ)..2, f₀ (u - 1) = 1 - Real.exp (-1 / b) from by
        rw [intervalIntegral.integral_comp_sub_right f₀ 1]; norm_num; exact hf₀_sym_int]
      exact intervalIntegral.integral_mono_on (by norm_num)
        (hf₀_int.comp_sub_right 1).intervalIntegrable hg₁_int.intervalIntegrable
        fun u _ => le_max_left _ _
    have h_left : 1 - Real.exp (-1 / b) ≤ ∫ u in (-2 : ℝ)..0, g₁ u := by
      rw [← show ∫ u in (-2 : ℝ)..0, f₀ (u + 1) = 1 - Real.exp (-1 / b) from by
        rw [intervalIntegral.integral_comp_add_right f₀ 1]; norm_num; exact hf₀_sym_int]
      exact intervalIntegral.integral_mono_on (by norm_num)
        (hf₀_int.comp_add_right 1).intervalIntegrable hg₁_int.intervalIntegrable
        fun u _ => le_max_right _ _
    have h_both : 2 * (1 - Real.exp (-1 / b)) ≤ Z := by
      rw [hZ_eq]
      have h_ioc : ∫ u in (-2 : ℝ)..2, g₁ u ≤ ∫ u : ℝ, g₁ u := by
        rw [intervalIntegral.integral_of_le (by norm_num)]
        exact setIntegral_le_integral hg₁_int (Filter.Eventually.of_forall fun u =>
          le_max_of_le_left (TauCeti.Probability.laplacePDFReal_nonneg 0 b _))
      have h_add := intervalIntegral.integral_add_adjacent_intervals
        (hg₁_int.intervalIntegrable : IntervalIntegrable g₁ volume (-2) 0)
        (hg₁_int.intervalIntegrable : IntervalIntegrable g₁ volume 0 2)
      linarith
    have hexp_le : Real.exp (-1 / b) ≤ 1 / 3 := by
      have hsqrt2_lt : Real.sqrt 2 < 2 := Real.sqrt_lt' (by norm_num) |>.mpr (by norm_num)
      have hb_lt : b < 1 / 5 := by dsimp [b]; linarith
      have h2_lt : (2 : ℝ) < 1 / b := by rw [lt_div_iff₀ hb]; linarith
      have hexp2 : (3 : ℝ) ≤ Real.exp 2 := by linarith [Real.add_one_le_exp (2 : ℝ)]
      have hexp_neg2 : Real.exp (-2) ≤ 1 / 3 := by
        rw [Real.exp_neg, one_div]; exact inv_anti₀ (by norm_num) hexp2
      exact (Real.exp_le_exp.mpr (by rw [neg_div]; linarith)).trans hexp_neg2
    linarith
  have hZ_pos : 0 < Z := lt_of_lt_of_le (by norm_num) hZ_lower
  have h_ml_val : InformationTheory.maximalLeakage (P.map alg.S) κ = ENNReal.ofReal (Real.log Z) :=
    InformationTheory.maximalLeakage_eq_of_hasDensity (P.map alg.S) κ volume hdens_meas
      (fun _ => rfl) hg_meas hg_eq hZ_pos
      (ofReal_integral_eq_lintegral_ofReal hg_int (Filter.Eventually.of_forall hg_nonneg)).symm
  have h_rhs_lt :
      (∑ t : Fin 1, Real.log (lpBallVolume 1 1 (alg.η t * alg.L) / (10 * Real.sqrt 2) ^ 1 +
        ∑ i ∈ Finset.range 1,
          (Real.sqrt 2 * alg.η t * alg.L / 10) ^ i / (Nat.factorial i : ℝ))) < Real.log Z := by
    have hvol : lpBallVolume 1 1 1 = 2 := by rw [lpBallVolume_one_eq le_rfl zero_le_one]; norm_num
    have hsqrt2_lt : Real.sqrt 2 < 2 := Real.sqrt_lt' (by norm_num) |>.mpr (by norm_num)
    have hsqrt2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr zero_lt_two
    have hsqrt2_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt zero_le_two
    have h_inner : lpBallVolume 1 1 (1 * 1) / (10 * Real.sqrt 2) ^ 1 +
        ∑ i ∈ Finset.range 1, (Real.sqrt 2 * 1 * 1 / 10) ^ i / (Nat.factorial i : ℝ) =
        1 + Real.sqrt 2 / 10 := by
      rw [mul_one, hvol, Finset.sum_range_one]
      simp only [pow_one, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one]
      nth_rw 1 [← hsqrt2_sq]; rw [sq, mul_div_mul_right _ _ hsqrt2_pos.ne']; ring
    rw [Fin.sum_univ_one]
    change Real.log (lpBallVolume 1 1 (1 * 1) / (10 * Real.sqrt 2) ^ 1 +
      ∑ i ∈ Finset.range 1, (Real.sqrt 2 * 1 * 1 / 10) ^ i / (Nat.factorial i : ℝ)) < Real.log Z
    rw [h_inner]
    exact Real.log_lt_log (by positivity) (by linarith)
  refine ⟨Space, Bool, Bool, inferInstance, inferInstance, P, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    alg, rfl, rfl, fun t => by fin_cases t; rfl, hW0, fun t => by fin_cases t; rfl, ?_⟩
  rw [h_ml_eq, h_ml_val]
  exact (ENNReal.ofReal_lt_ofReal_iff (Real.log_pos (by linarith))).2 h_rhs_lt

end NonVacuity

end Papers.arxiv_2302_14518
