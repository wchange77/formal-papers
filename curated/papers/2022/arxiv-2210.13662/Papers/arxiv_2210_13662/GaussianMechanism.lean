module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chuan Guo, Alexandre Sablayrolles, Maziar
   Sanjabi, "Analyzing Privacy Leakage in Machine Learning via Multiple Hypothesis Testing: A
   Lesson From Fano", arXiv:2210.13662 (v2), https://arxiv.org/abs/2210.13662. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.DifferentialPrivacy.AdaptiveComposition
public import PaperLib.InformationTheory.Renyi.Gaussian
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Papers.arxiv_2210_13662.DataReconstruction
public import Papers.arxiv_2210_13662.Fano

import PaperLib.InformationTheory.DifferentialPrivacy.MultivariateGaussianMechanism
import PaperLib.InformationTheory.KullbackLeibler.MixtureCovering
import Mathlib.Probability.Kernel.Composition.RadonNikodym
import Papers.arxiv_2210_13662.Bounds
import TauCeti.InformationTheory.KullbackLeibler.ChainRule
import TauCeti.InformationTheory.KullbackLeibler.Pinsker
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Multivariate Gaussian Mechanism, MAP Log-Density Bridge, and DP-SGD Composition

This module formalizes Section 5.2 (Gaussian mechanism, Eq. 10), Section 6.2 (IWPC attribute
inference and $\sigma \to \infty$ asymptotics), Section 6.3 ($T$-step product and adaptive DP-SGD
Gaussian composition), Appendix A.3 (white-box Gaussian MAP log-posterior objective), and Appendix B
(proof of Theorem 2) of Chuan Guo, Alexandre Sablayrolles, and Maziar Sanjabi, *"Analyzing Privacy
Leakage in Machine Learning via Multiple Hypothesis Testing: A Lesson From Fano"*
(`arXiv:2210.13662v2`), under standard Lean axioms.

## Main declarations

- **Pairwise KL mixture bound (Appendix B)**: `toReal_klDiv_comp_le_neg_log_sum_exp`,
  `mutualInfoReal_le_neg_sum_log_sum_exp`.
- **Gaussian mechanism & Theorem 2 (Sec. 5.2 & App. B)**: `gaussianMechanismKernel`,
  `l2Sensitivity`, `norm_sub_le_l2Sensitivity`, `exists_eq_l2Sensitivity`,
  `renyiDiv_gaussianMechanismKernel`, `klDiv_gaussianMechanismKernel`,
  `isRenyiDPKernel_gaussianMechanismKernel`, `gaussianMIBound` (`_nonneg`, `_le_rdpBound`,
  `_lt_rdpBound`), `toReal_klDiv_comp_gaussianMechanismKernel_le`,
  `mutualInfoReal_gaussianMechanismKernel_le`, `isMutualInfoDP_gaussianMechanismKernel`,
  `randAttackAdvantage_gaussianMechanismKernel_le_fanoAdvantageBound`.
- **$\sigma \to \infty$ asymptotics & IWPC witness (Sec. 6.2 & App. A.3)**:
  `tendsto_gaussianMIBound_atTop`, `attackSuccessProb_gaussianMechanismKernel_le_baseline_add`,
  `attackAdvantage_gaussianMechanismKernel_le_div`,
  `tendsto_gaussianMechanism_advantage_bound_atTop`, `gaussianMAPScore`,
  `gaussianMAPScore_le_iff_mul_exp_le`, `log_prod_gaussianPDFReal_eq`,
  `log_prior_mul_prod_gaussianPDFReal_eq_gaussianMAPScore`,
  `iwpc_pharmacogenetics_gaussian_witness`, `iwpc_uniform_guess_neg_advantage`.
- **$T$-step DP-SGD product & adaptive composition (Sec. 6.3)**: `gaussianMechanismPiKernel`,
  `isRenyiDPKernel_gaussianMechanismPiKernel`, `isRenyiDPKernel_dpsgd_gaussian_pi`,
  `attackAdvantage_dpsgd_gaussian_pi_le_fanoAdvantageBound`,
  `randAttackAdvantage_dpsgd_gaussian_pi_le_fanoAdvantageBound`, `adaptiveGaussianStepKernel`,
  `adaptiveGaussianDPSGDKernel`, `renyiDiv_compProd_le_add`,
  `isRenyiDPKernel_adaptiveGaussianDPSGDKernel`,
  `attackAdvantage_adaptiveGaussianDPSGDKernel_le_fanoAdvantageBound`,
  `randAttackAdvantage_adaptiveGaussianDPSGDKernel_le_fanoAdvantageBound`,
  `dpsgd_gaussian_pi_witness`.

## Source correspondence

- Sec. 5.2 (, Eq. 10, `sections/bounds.tex:80-86`) & App. B (Thm. 2
  , `sections/appendix.tex:136-143`, ):
  pairwise KL, Gaussian RDP/MI/Fano bounds.
- Sec. 6.2 (, `sections/experiment.tex:53-66`) & App. A.3
  (, `sections/appendix.tex:89-101`): $\sigma \to \infty$
  asymptotics, Gaussian MAP log-density bridge, and IWPC witnesses.
- Sec. 6.3 (, `sections/experiment.tex:68-76`): $T$-step product and
  adaptive DP-SGD Gaussian composition, Fano advantage bounds, and DP-SGD witness.
-/

public section
noncomputable section

open scoped BigOperators ENNReal NNReal
open MeasureTheory ProbabilityTheory Set

namespace Papers.arxiv_2210_13662

/-! ### Appendix B: Pairwise Kullback–Leibler Mixture Bound -/

section PairwiseKLMixtureBound

variable {ι Y : Type*} [Fintype ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
  [MeasurableSpace Y]

private lemma ae_sum_pmf_mul_rnDeriv_eq_one (p : PMF ι) (κ : Kernel ι Y) [IsMarkovKernel κ]
    (hfin : ∀ m l : ι, InformationTheory.klDiv (κ m) (κ l) ≠ ∞) :
    (fun y : Y ↦ ∑ l : ι, p l * (κ l).rnDeriv (κ ∘ₘ p.toMeasure) y) =ᵐ[κ ∘ₘ p.toMeasure]
      fun _ : Y ↦ (1 : ℝ≥0∞) := by
  set μ : Measure Y := κ ∘ₘ p.toMeasure
  obtain ⟨l₀, hl₀⟩ := p.support_nonempty
  have hc₀ : 0 < (p l₀).toNNReal :=
    ENNReal.toNNReal_pos ((p.mem_support_iff l₀).1 hl₀) (p.apply_ne_top l₀)
  have hcoe₀ : ((p l₀).toNNReal : ℝ≥0∞) = p l₀ := ENNReal.coe_toNNReal (p.apply_ne_top l₀)
  have hac : ∀ l : ι, κ l ≪ μ := fun l ↦ (InformationTheory.klDiv_ne_top_iff.1
    (InformationTheory.klDiv_ne_top_of_smul_le_right hc₀
      (hcoe₀ ▸ smul_apply_le_comp_pmf p κ l₀) (hfin l l₀))).1
  refine ae_eq_of_forall_setLIntegral_eq_of_sigmaFinite (by fun_prop) (by fun_prop) fun A hA _ ↦ ?_
  rw [lintegral_finsetSum _ fun l _ ↦ ((κ l).measurable_rnDeriv μ).const_mul (p l)]
  have hterm : ∀ l : ι, (∫⁻ y in A, p l * (κ l).rnDeriv μ y ∂μ) = p l * κ l A := fun l ↦ by
    rw [lintegral_const_mul _ ((κ l).measurable_rnDeriv μ), Measure.setLIntegral_rnDeriv (hac l)]
  simp_rw [hterm]
  rw [setLIntegral_const, one_mul, Measure.bind_apply hA κ.aemeasurable, lintegral_fintype]
  exact Finset.sum_congr rfl fun l _ ↦ by
    rw [p.toMeasure_apply_singleton l (measurableSet_singleton l), mul_comm]

/-- **Pairwise Kullback–Leibler mixture bound**: for any finite candidate space $\iota$, arbitrary
measurable output space $Y$, prior $p : \mathrm{PMF}\,\iota$, and Markov kernel
$\kappa : \iota \leadsto Y$ with finite pairwise KL divergences
$D_1(\kappa(m) \Vert \kappa(l)) < \infty$, every candidate index $m \in \iota$ satisfies
$D_1(\kappa(m) \Vert \kappa \circ_m P_p) \le -\log \sum_{l \in \iota} \mathbf{p}_l
\exp(-D_1(\kappa(m) \Vert \kappa(l)))$. -/
theorem toReal_klDiv_comp_le_neg_log_sum_exp (p : PMF ι) (κ : Kernel ι Y) [IsMarkovKernel κ]
    (hfin : ∀ m l : ι, InformationTheory.klDiv (κ m) (κ l) ≠ ∞) (m : ι) :
    (InformationTheory.klDiv (κ m) (κ ∘ₘ p.toMeasure)).toReal ≤
      -Real.log (∑ l : ι, (p l).toReal *
        Real.exp (-(InformationTheory.klDiv (κ m) (κ l)).toReal)) := by
  set μ : Measure Y := κ ∘ₘ p.toMeasure
  obtain ⟨l₀, hl₀⟩ := p.support_nonempty
  have hl₀_ne : p l₀ ≠ 0 := (p.mem_support_iff l₀).1 hl₀
  have hc₀ : 0 < (p l₀).toNNReal := ENNReal.toNNReal_pos hl₀_ne (p.apply_ne_top l₀)
  have hcoe₀ : ((p l₀).toNNReal : ℝ≥0∞) = p l₀ := ENNReal.coe_toNNReal (p.apply_ne_top l₀)
  obtain ⟨hmμ, hint_mμ⟩ := InformationTheory.klDiv_ne_top_iff.1
    (InformationTheory.klDiv_ne_top_of_smul_le_right hc₀
      (hcoe₀ ▸ smul_apply_le_comp_pmf p κ l₀) (hfin m l₀))
  have hml : ∀ l : ι, κ m ≪ κ l := fun l ↦ (InformationTheory.klDiv_ne_top_iff.1 (hfin m l)).1
  have hint_ml : ∀ l : ι, Integrable (llr (κ m) (κ l)) (κ m) :=
    fun l ↦ (InformationTheory.klDiv_ne_top_iff.1 (hfin m l)).2
  let dm := (InformationTheory.klDiv (κ m) μ).toReal
  let d : ι → ℝ := fun l ↦ (InformationTheory.klDiv (κ m) (κ l)).toReal
  let c : ι → ℝ := fun l ↦ dm - d l
  let g : ι → Y → ℝ := fun l y ↦ llr (κ m) μ y - llr (κ m) (κ l) y
  have hae_exp : ∀ l : ι, ∀ᵐ y ∂(κ m), Real.exp (g l y) = ((κ l).rnDeriv μ y).toReal := fun l ↦ by
    filter_upwards [TauCeti.llr_add_llr (hml l) hmμ,
      hmμ.ae_le (Measure.rnDeriv_mul_rnDeriv (κ := μ) (hml l)),
      Measure.rnDeriv_pos hmμ, hmμ.ae_le (Measure.rnDeriv_lt_top (κ l) μ)] with y hadd hc hp hl
    have hne0 : (κ l).rnDeriv μ y ≠ 0 := fun h0 ↦ by
      rw [← hc, Pi.mul_apply, h0, mul_zero] at hp; exact lt_irrefl 0 hp
    have hdiff : g l y = llr (κ l) μ y := by dsimp [g]; rw [← hadd, Pi.add_apply]; ring
    rw [hdiff, llr_def, Real.exp_log (ENNReal.toReal_pos hne0 hl.ne)]
  have hae_sum1 : ∀ᵐ y ∂(κ m), ∑ l : ι, (p l).toReal * ((κ l).rnDeriv μ y).toReal = 1 := by
    filter_upwards [hmμ.ae_le (ae_sum_pmf_mul_rnDeriv_eq_one p κ hfin),
      Filter.eventually_all.2 fun l : ι ↦ hmμ.ae_le (Measure.rnDeriv_lt_top (κ l) μ)] with y hs hl
    have htr := congrArg ENNReal.toReal hs
    rw [ENNReal.toReal_one, ENNReal.toReal_sum fun l _ ↦
      ENNReal.mul_ne_top (p.apply_ne_top l) (hl l).ne] at htr
    simpa [ENNReal.toReal_mul] using htr
  have hae_le : ∀ᵐ y ∂(κ m),
      ∑ l : ι, (p l).toReal * Real.exp (c l) * (g l y - c l + 1) ≤ (1 : ℝ) := by
    filter_upwards [Filter.eventually_all.2 hae_exp, hae_sum1] with y hexp hsum1
    refine (Finset.sum_le_sum fun l _ ↦ ?_).trans_eq hsum1
    rw [← hexp l, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
    calc Real.exp (c l) * (g l y - c l + 1)
        ≤ Real.exp (c l) * Real.exp (g l y - c l) :=
          mul_le_mul_of_nonneg_left (Real.add_one_le_exp (g l y - c l)) (Real.exp_pos _).le
      _ = Real.exp (g l y) := by rw [← Real.exp_add, add_sub_cancel]
  have hint_g : ∀ l : ι, Integrable (g l) (κ m) := fun l ↦ hint_mμ.sub (hint_ml l)
  have hint_gc : ∀ l : ι, Integrable (fun y : Y ↦ g l y - c l) (κ m) :=
    fun l ↦ (hint_g l).sub (integrable_const (c l))
  have hint_term : ∀ l : ι,
      Integrable (fun y : Y ↦ (p l).toReal * Real.exp (c l) * (g l y - c l + 1)) (κ m) :=
    fun l ↦ ((hint_gc l).add (integrable_const 1)).const_mul ((p l).toReal * Real.exp (c l))
  have hint_ineq := integral_mono_ae (integrable_finsetSum _ fun l _ ↦ hint_term l)
    (integrable_const (1 : ℝ)) hae_le
  rw [integral_const, probReal_univ, smul_eq_mul, one_mul,
    integral_finsetSum _ fun l _ ↦ hint_term l] at hint_ineq
  have hterm_int : ∀ l : ι,
      (∫ y : Y, (p l).toReal * Real.exp (c l) * (g l y - c l + 1) ∂(κ m)) =
        (p l).toReal * Real.exp (c l) := fun l ↦ by
    rw [integral_const_mul, integral_add (hint_gc l) (integrable_const 1),
      integral_sub (hint_g l) (integrable_const (c l)),
      show g l = fun y : Y ↦ llr (κ m) μ y - llr (κ m) (κ l) y from rfl,
      integral_sub hint_mμ (hint_ml l), integral_const, integral_const, probReal_univ,
      smul_eq_mul, smul_eq_mul, one_mul, one_mul,
      ← InformationTheory.toReal_klDiv_of_measure_eq hmμ (by simp),
      ← InformationTheory.toReal_klDiv_of_measure_eq (hml l) (by simp)]
    dsimp [c, dm, d]; ring
  simp_rw [hterm_int] at hint_ineq
  rw [show (∑ l : ι, (p l).toReal * Real.exp (c l)) =
      Real.exp dm * ∑ l : ι, (p l).toReal * Real.exp (-d l) by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun l _ ↦ ?_
    dsimp [c]; rw [sub_eq_add_neg, Real.exp_add]; ring] at hint_ineq
  have hS_pos : 0 < ∑ l : ι, (p l).toReal * Real.exp (-d l) :=
    (mul_pos (ENNReal.toReal_pos hl₀_ne (p.apply_ne_top l₀)) (Real.exp_pos _)).trans_le
      (Finset.single_le_sum (f := fun l : ι ↦ (p l).toReal * Real.exp (-d l))
        (fun l _ ↦ mul_nonneg ENNReal.toReal_nonneg (Real.exp_pos _).le) (Finset.mem_univ l₀))
  have hlog := Real.log_le_log (mul_pos (Real.exp_pos dm) hS_pos) hint_ineq
  rw [Real.log_mul (Real.exp_pos dm).ne' hS_pos.ne', Real.log_exp, Real.log_one] at hlog
  linarith

/-- **Pairwise Kullback–Leibler mixture upper bound on mutual information**: if
$D_1(\kappa(m) \Vert \kappa(l)) < \infty$ for all $m, l \in \iota$, then
$I(X; Y) \le -\sum_{m \in \iota} \mathbf{p}_m \log \sum_{l \in \iota} \mathbf{p}_l
\exp(-D_1(\kappa(m) \Vert \kappa(l)))$. -/
theorem mutualInfoReal_le_neg_sum_log_sum_exp (p : PMF ι) (κ : Kernel ι Y) [IsMarkovKernel κ]
    (hfin : ∀ m l : ι, InformationTheory.klDiv (κ m) (κ l) ≠ ∞) :
    mutualInfoReal p κ ≤
      -∑ m : ι, (p m).toReal * Real.log (∑ l : ι, (p l).toReal *
        Real.exp (-(InformationTheory.klDiv (κ m) (κ l)).toReal)) := by
  rw [mutualInfoReal_eq_sum_klDiv, ← Finset.sum_neg_distrib]
  refine Finset.sum_le_sum fun m _ ↦ ?_
  rw [← mul_neg]
  exact mul_le_mul_of_nonneg_left (toReal_klDiv_comp_le_neg_log_sum_exp p κ hfin m)
    ENNReal.toReal_nonneg

end PairwiseKLMixtureBound

/-! ### Section 5.2: Multivariate Gaussian Mechanism and Theorem 2 -/

section GaussianMechanism

variable {ι : Type*} {d : ℕ}

/-- **Multivariate Gaussian mechanism kernel**: maps each candidate index $m \in \iota$ with
encoding $\mathbf{e}_m \in \mathbb{R}^d$ to the isotropic multivariate Gaussian distribution
$\mathcal{N}(\mathbf{e}_m, \sigma^2 \mathbf{I}_{d \times d})$. -/
noncomputable def gaussianMechanismKernel [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
    (e : ι → EuclideanSpace ℝ (Fin d)) (σ : ℝ) :
    Kernel ι (EuclideanSpace ℝ (Fin d)) where
  toFun m := multivariateGaussian (e m) ((σ ^ 2) • (1 : Matrix (Fin d) (Fin d) ℝ))
  measurable' := Measurable.of_discrete

/-- Definitional unfolding of `gaussianMechanismKernel`. -/
lemma gaussianMechanismKernel_def [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
    (e : ι → EuclideanSpace ℝ (Fin d)) (σ : ℝ) :
    gaussianMechanismKernel e σ =
      ⟨fun m ↦ multivariateGaussian (e m) ((σ ^ 2) • (1 : Matrix (Fin d) (Fin d) ℝ)),
        Measurable.of_discrete⟩ := by rfl

/-- Pointwise evaluation of `gaussianMechanismKernel` at candidate index $m \in \iota$. -/
@[simp, grind =]
lemma gaussianMechanismKernel_apply [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
    (e : ι → EuclideanSpace ℝ (Fin d)) (σ : ℝ) (m : ι) :
    gaussianMechanismKernel e σ m =
      multivariateGaussian (e m) ((σ ^ 2) • (1 : Matrix (Fin d) (Fin d) ℝ)) := by rfl

/-- `gaussianMechanismKernel e σ` is a Markov kernel for every encoding $e$ and scale $\sigma$. -/
instance isMarkovKernel_gaussianMechanismKernel [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
    (e : ι → EuclideanSpace ℝ (Fin d)) (σ : ℝ) :
    IsMarkovKernel (gaussianMechanismKernel e σ) :=
  ⟨fun m ↦ by rw [gaussianMechanismKernel_apply]; infer_instance⟩

/-- **$L_2$-sensitivity** $\Delta := \max_{(m, l) \in \iota \times \iota} \|\mathbf{e}_m -
\mathbf{e}_l\|_2$ of a finite family of record encodings $\mathbf{e} : \iota \to \mathbb{R}^d$. -/
noncomputable def l2Sensitivity [Fintype ι] [Nonempty ι]
    (e : ι → EuclideanSpace ℝ (Fin d)) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun pair : ι × ι ↦ ‖e pair.1 - e pair.2‖)

/-- Definitional unfolding of `l2Sensitivity`. -/
lemma l2Sensitivity_def [Fintype ι] [Nonempty ι] (e : ι → EuclideanSpace ℝ (Fin d)) :
    l2Sensitivity e =
      Finset.univ.sup' Finset.univ_nonempty (fun pair : ι × ι ↦ ‖e pair.1 - e pair.2‖) := by rfl

/-- Every pair of candidate encodings satisfies $\|\mathbf{e}_m - \mathbf{e}_l\|_2 \le \Delta$. -/
theorem norm_sub_le_l2Sensitivity [Fintype ι] [Nonempty ι]
    (e : ι → EuclideanSpace ℝ (Fin d)) (m l : ι) : ‖e m - e l‖ ≤ l2Sensitivity e :=
  Finset.le_sup' (fun pair : ι × ι ↦ ‖e pair.1 - e pair.2‖) (Finset.mem_univ (m, l))

/-- Nonnegativity $\Delta \ge 0$ of the $L_2$-sensitivity. -/
theorem l2Sensitivity_nonneg [Fintype ι] [Nonempty ι]
    (e : ι → EuclideanSpace ℝ (Fin d)) : 0 ≤ l2Sensitivity e := by
  obtain ⟨m₀⟩ := ‹Nonempty ι›
  exact (norm_nonneg (e m₀ - e m₀)).trans (norm_sub_le_l2Sensitivity e m₀ m₀)

/-- Attainment of the $L_2$-sensitivity $\Delta = \|\mathbf{e}_m - \mathbf{e}_l\|_2$ by some pair
of candidate indices $(m, l) \in \iota \times \iota$. -/
theorem exists_eq_l2Sensitivity [Fintype ι] [Nonempty ι]
    (e : ι → EuclideanSpace ℝ (Fin d)) : ∃ m l : ι, ‖e m - e l‖ = l2Sensitivity e := by
  obtain ⟨⟨m, l⟩, _, hml⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
    (fun pair : ι × ι ↦ ‖e pair.1 - e pair.2‖)
  exact ⟨m, l, hml.symm⟩

/-- **Exact pairwise Rényi divergence of the multivariate Gaussian mechanism**: for $\sigma \ne 0$
and $\alpha > 0$,
$D_\alpha(\kappa(m) \Vert \kappa(l)) = \frac{\alpha \|\mathbf{e}_m - \mathbf{e}_l\|_2^2}{2
\sigma^2}$. -/
theorem renyiDiv_gaussianMechanismKernel [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
    (e : ι → EuclideanSpace ℝ (Fin d)) {σ α : ℝ} (hσ : σ ≠ 0) (hα : 0 < α) (m l : ι) :
    InformationTheory.renyiDiv (ENNReal.ofReal α)
      (gaussianMechanismKernel e σ m) (gaussianMechanismKernel e σ l) =
        ENNReal.ofReal (α * ‖e m - e l‖ ^ 2 / (2 * σ ^ 2)) := by
  rw [gaussianMechanismKernel_apply, gaussianMechanismKernel_apply,
    InformationTheory.renyiDiv_multivariateGaussian_smul_one (e m) (e l) hσ hα]

/-- **Exact pairwise KL divergence of the multivariate Gaussian mechanism**: for $\sigma \ne 0$,
$D_1(\kappa(m) \Vert \kappa(l)) = \frac{\|\mathbf{e}_m - \mathbf{e}_l\|_2^2}{2\sigma^2}$. -/
theorem klDiv_gaussianMechanismKernel [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
    (e : ι → EuclideanSpace ℝ (Fin d)) {σ : ℝ} (hσ : σ ≠ 0) (m l : ι) :
    InformationTheory.klDiv (gaussianMechanismKernel e σ m) (gaussianMechanismKernel e σ l) =
      ENNReal.ofReal (‖e m - e l‖ ^ 2 / (2 * σ ^ 2)) := by
  simpa using renyiDiv_gaussianMechanismKernel e hσ zero_lt_one m l

/-- Pairwise KL divergence of the Gaussian mechanism is always finite for $\sigma \ne 0$. -/
theorem klDiv_gaussianMechanismKernel_ne_top [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
    (e : ι → EuclideanSpace ℝ (Fin d)) {σ : ℝ} (hσ : σ ≠ 0) (m l : ι) :
    InformationTheory.klDiv (gaussianMechanismKernel e σ m)
      (gaussianMechanismKernel e σ l) ≠ ∞ := by
  rw [klDiv_gaussianMechanismKernel e hσ m l]; exact ENNReal.ofReal_ne_top

/-- Real-valued pairwise KL divergence of the multivariate Gaussian mechanism: for $\sigma \ne 0$,
$(D_1(\kappa(m) \Vert \kappa(l)))_{\mathbb{R}} = \frac{\|\mathbf{e}_m -
\mathbf{e}_l\|_2^2}{2\sigma^2}$. -/
@[grind =]
theorem toReal_klDiv_gaussianMechanismKernel [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
    (e : ι → EuclideanSpace ℝ (Fin d)) {σ : ℝ} (hσ : σ ≠ 0) (m l : ι) :
    (InformationTheory.klDiv
      (gaussianMechanismKernel e σ m) (gaussianMechanismKernel e σ l)).toReal =
        ‖e m - e l‖ ^ 2 / (2 * σ ^ 2) := by
  rw [klDiv_gaussianMechanismKernel e hσ m l,
    ENNReal.toReal_ofReal (div_nonneg (sq_nonneg _) (mul_nonneg zero_le_two (sq_nonneg σ)))]

/-- **$(\alpha, \epsilon)$-RDP of the Gaussian mechanism**: for $\sigma \ne 0$ and $\alpha > 0$,
the multivariate Gaussian mechanism with encoding $L_2$-sensitivity
$\Delta = \mathrm{l2Sensitivity}\,e$ satisfies $(\alpha, \alpha \Delta^2 / (2\sigma^2))$-RDP. -/
theorem isRenyiDPKernel_gaussianMechanismKernel [Fintype ι] [Nonempty ι] [MeasurableSpace ι]
    [DiscreteMeasurableSpace ι] (e : ι → EuclideanSpace ℝ (Fin d)) {σ α : ℝ}
    (hσ : σ ≠ 0) (hα : 0 < α) :
    IsRenyiDPKernel (gaussianMechanismKernel e σ) α (α * (l2Sensitivity e) ^ 2 / (2 * σ ^ 2)) := by
  rw [isRenyiDPKernel_def]
  refine ⟨hα, by positivity, fun m l ↦ ?_⟩
  rw [renyiDiv_gaussianMechanismKernel e hσ hα m l]
  exact ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le_l2Sensitivity e m l) 2) hα.le) (by positivity))

/-- **Specialized Gaussian mutual information upper bound**:
$B_{\mathrm{Gauss}}(\mathbf{p}, \Delta, \sigma) := -\sum_{m \in \iota} \mathbf{p}_m
\log\bigl(\mathbf{p}_m + (1 - \mathbf{p}_m) \exp(-\Delta^2 / (2\sigma^2))\bigr)$. -/
noncomputable def gaussianMIBound [Fintype ι] (p : PMF ι) (Δ σ : ℝ) : ℝ :=
  -∑ m : ι, (p m).toReal *
    Real.log ((p m).toReal + (1 - (p m).toReal) * Real.exp (-Δ ^ 2 / (2 * σ ^ 2)))

/-- Definitional unfolding of `gaussianMIBound`. -/
lemma gaussianMIBound_def [Fintype ι] (p : PMF ι) (Δ σ : ℝ) :
    gaussianMIBound p Δ σ =
      -∑ m : ι, (p m).toReal *
        Real.log ((p m).toReal + (1 - (p m).toReal) * Real.exp (-Δ ^ 2 / (2 * σ ^ 2))) := by
  rfl

private lemma exp_neg_sq_div_le_pmf_mix (p : PMF ι) (Δ σ : ℝ) (m : ι) :
    Real.exp (-Δ ^ 2 / (2 * σ ^ 2)) ≤
      (p m).toReal + (1 - (p m).toReal) * Real.exp (-Δ ^ 2 / (2 * σ ^ 2)) ∧
    (p m).toReal + (1 - (p m).toReal) * Real.exp (-Δ ^ 2 / (2 * σ ^ 2)) ≤ 1 := by
  have hpm0 : 0 ≤ (p m).toReal := ENNReal.toReal_nonneg
  have hpm1 : (p m).toReal ≤ 1 := ENNReal.toReal_mono ENNReal.one_ne_top (p.coe_le_one m)
  have hexp_le1 : Real.exp (-Δ ^ 2 / (2 * σ ^ 2)) ≤ 1 :=
    Real.exp_le_one_iff.2 (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 (sq_nonneg Δ))
      (mul_nonneg zero_le_two (sq_nonneg σ)))
  exact ⟨by nlinarith, by nlinarith [Real.exp_pos (-Δ ^ 2 / (2 * σ ^ 2))]⟩

private lemma neg_pmf_mul_log_mix_le (p : PMF ι) (Δ σ : ℝ) (m : ι) :
    -((p m).toReal *
      Real.log ((p m).toReal + (1 - (p m).toReal) * Real.exp (-Δ ^ 2 / (2 * σ ^ 2)))) ≤
      (p m).toReal * (Δ ^ 2 / (2 * σ ^ 2)) := by
  rw [← mul_neg]
  refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
  have hlog := Real.log_le_log (Real.exp_pos _) (exp_neg_sq_div_le_pmf_mix p Δ σ m).1
  rw [Real.log_exp] at hlog
  exact (neg_le_neg hlog).trans_eq (by ring)

/-- Nonnegativity $0 \le B_{\mathrm{Gauss}}(\mathbf{p}, \Delta, \sigma)$ of the Gaussian mutual
information bound. -/
theorem gaussianMIBound_nonneg [Fintype ι] (p : PMF ι) (Δ σ : ℝ) :
    0 ≤ gaussianMIBound p Δ σ := by
  rw [gaussianMIBound_def, ← Finset.sum_neg_distrib]
  refine Finset.sum_nonneg fun m _ ↦ ?_
  rw [← mul_neg]
  have hb := exp_neg_sq_div_le_pmf_mix p Δ σ m
  exact mul_nonneg ENNReal.toReal_nonneg
    (neg_nonneg.2 (Real.log_nonpos ((Real.exp_pos _).trans_le hb.1).le hb.2))

/-- **Dominance of the specialized Gaussian MI bound over the $\alpha = 1$ RDP bound**: for every
prior $p : \mathrm{PMF}\,\iota$, sensitivity $\Delta$, and noise scale $\sigma$,
$B_{\mathrm{Gauss}}(\mathbf{p}, \Delta, \sigma) \le \Delta^2 / (2\sigma^2)$. -/
theorem gaussianMIBound_le_rdpBound [Fintype ι] (p : PMF ι) (Δ σ : ℝ) :
    gaussianMIBound p Δ σ ≤ Δ ^ 2 / (2 * σ ^ 2) := by
  rw [gaussianMIBound_def, ← Finset.sum_neg_distrib]
  calc ∑ m : ι, -((p m).toReal *
        Real.log ((p m).toReal + (1 - (p m).toReal) * Real.exp (-Δ ^ 2 / (2 * σ ^ 2))))
      ≤ ∑ m : ι, (p m).toReal * (Δ ^ 2 / (2 * σ ^ 2)) :=
        Finset.sum_le_sum fun m _ ↦ neg_pmf_mul_log_mix_le p Δ σ m
    _ = (∑ m : ι, (p m).toReal) * (Δ ^ 2 / (2 * σ ^ 2)) := (Finset.sum_mul ..).symm
    _ = Δ ^ 2 / (2 * σ ^ 2) := by rw [p.sum_toReal_eq_one, one_mul]

/-- **Strict improvement of the specialized Gaussian MI bound over the $\alpha = 1$ RDP bound** for
non-degenerate priors: if $\Delta \ne 0$, $\sigma \ne 0$, and there is at least one candidate index
$m_0 \in \iota$ with $0 < \mathbf{p}_{m_0} < 1$, then
$B_{\mathrm{Gauss}}(\mathbf{p}, \Delta, \sigma) < \Delta^2 / (2\sigma^2)$. -/
theorem gaussianMIBound_lt_rdpBound [Fintype ι] (p : PMF ι) {Δ σ : ℝ} (hΔ : Δ ≠ 0) (hσ : σ ≠ 0)
    (hnondeg : ∃ m₀ : ι, 0 < (p m₀).toReal ∧ (p m₀).toReal < 1) :
    gaussianMIBound p Δ σ < Δ ^ 2 / (2 * σ ^ 2) := by
  obtain ⟨m₀, hm₀_pos, hm₀_lt1⟩ := hnondeg
  rw [gaussianMIBound_def, ← Finset.sum_neg_distrib]
  have hlt :
      -((p m₀).toReal *
        Real.log ((p m₀).toReal + (1 - (p m₀).toReal) * Real.exp (-Δ ^ 2 / (2 * σ ^ 2)))) <
        (p m₀).toReal * (Δ ^ 2 / (2 * σ ^ 2)) := by
    rw [← mul_neg]
    refine mul_lt_mul_of_pos_left ?_ hm₀_pos
    have hexp_lt1 : Real.exp (-Δ ^ 2 / (2 * σ ^ 2)) < 1 := Real.exp_lt_one_iff.2
      (div_neg_of_neg_of_pos (neg_neg_of_pos (sq_pos_of_ne_zero hΔ))
        (mul_pos zero_lt_two (sq_pos_of_ne_zero hσ)))
    have hlog := Real.log_lt_log (Real.exp_pos _) (show Real.exp (-Δ ^ 2 / (2 * σ ^ 2)) <
      (p m₀).toReal + (1 - (p m₀).toReal) * Real.exp (-Δ ^ 2 / (2 * σ ^ 2)) by nlinarith)
    rw [Real.log_exp] at hlog
    exact (neg_lt_neg hlog).trans_eq (by ring)
  calc ∑ m : ι, -((p m).toReal *
        Real.log ((p m).toReal + (1 - (p m).toReal) * Real.exp (-Δ ^ 2 / (2 * σ ^ 2))))
      < ∑ m : ι, (p m).toReal * (Δ ^ 2 / (2 * σ ^ 2)) :=
        Finset.sum_lt_sum (fun m _ ↦ neg_pmf_mul_log_mix_le p Δ σ m)
          ⟨m₀, Finset.mem_univ m₀, hlt⟩
    _ = (∑ m : ι, (p m).toReal) * (Δ ^ 2 / (2 * σ ^ 2)) := (Finset.sum_mul ..).symm
    _ = Δ ^ 2 / (2 * σ ^ 2) := by rw [p.sum_toReal_eq_one, one_mul]

/-- Componentwise KL upper bound for the Gaussian mechanism against the output Gaussian mixture:
for $\sigma \ne 0$ and $\Delta = \mathrm{l2Sensitivity}\,e$, every candidate index $m \in \iota$
satisfies
$D_1(\kappa(m) \Vert \kappa \circ_m P_p) \le -\log\bigl(\mathbf{p}_m + (1 - \mathbf{p}_m)
\exp(-\Delta^2 / (2\sigma^2))\bigr)$. -/
theorem toReal_klDiv_comp_gaussianMechanismKernel_le [Fintype ι] [Nonempty ι] [MeasurableSpace ι]
    [DiscreteMeasurableSpace ι] (p : PMF ι) (e : ι → EuclideanSpace ℝ (Fin d))
    {σ : ℝ} (hσ : σ ≠ 0) (m : ι) :
    (InformationTheory.klDiv (gaussianMechanismKernel e σ m)
      (gaussianMechanismKernel e σ ∘ₘ p.toMeasure)).toReal ≤
        -Real.log ((p m).toReal +
          (1 - (p m).toReal) * Real.exp (-(l2Sensitivity e) ^ 2 / (2 * σ ^ 2))) := by
  classical
  refine (toReal_klDiv_comp_le_neg_log_sum_exp p (gaussianMechanismKernel e σ)
    (fun m' l' ↦ klDiv_gaussianMechanismKernel_ne_top e hσ m' l') m).trans
    (neg_le_neg (Real.log_le_log
      ((Real.exp_pos _).trans_le (exp_neg_sq_div_le_pmf_mix p (l2Sensitivity e) σ m).1) ?_))
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ m), InformationTheory.klDiv_self,
    ENNReal.toReal_zero, neg_zero, Real.exp_zero, mul_one]
  have herase : 1 - (p m).toReal = ∑ l ∈ Finset.univ.erase m, (p l).toReal := by
    have h1 := p.sum_toReal_eq_one
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ m)] at h1; linarith
  rw [herase, Finset.sum_mul]
  refine add_le_add le_rfl (Finset.sum_le_sum fun l _ ↦ mul_le_mul_of_nonneg_left ?_
    ENNReal.toReal_nonneg)
  rw [toReal_klDiv_gaussianMechanismKernel e hσ m l, Real.exp_le_exp, neg_div, neg_le_neg_iff]
  exact div_le_div_of_nonneg_right
    (pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le_l2Sensitivity e m l) 2) (by positivity)

/-- **Mutual information bound for the multivariate Gaussian mechanism (Theorem 2)**: for
encodings $\mathbf{e} : \iota \to \mathbb{R}^d$ with $L_2$-sensitivity
$\Delta = \mathrm{l2Sensitivity}\,e$ and noise standard deviation $\sigma \ne 0$,
$I(X; Y) \le -\sum_{m \in \iota} \mathbf{p}_m \log\bigl(\mathbf{p}_m + (1 - \mathbf{p}_m)
\exp(-\Delta^2 / (2\sigma^2))\bigr)$. -/
theorem mutualInfoReal_gaussianMechanismKernel_le [Fintype ι] [Nonempty ι] [MeasurableSpace ι]
    [DiscreteMeasurableSpace ι] (p : PMF ι) (e : ι → EuclideanSpace ℝ (Fin d))
    {σ : ℝ} (hσ : σ ≠ 0) :
    mutualInfoReal p (gaussianMechanismKernel e σ) ≤ gaussianMIBound p (l2Sensitivity e) σ := by
  rw [mutualInfoReal_eq_sum_klDiv, gaussianMIBound_def, ← Finset.sum_neg_distrib]
  refine Finset.sum_le_sum fun m _ ↦ ?_
  rw [← mul_neg]
  exact mul_le_mul_of_nonneg_left (toReal_klDiv_comp_gaussianMechanismKernel_le p e hσ m)
    ENNReal.toReal_nonneg

/-- The multivariate Gaussian mechanism satisfies $\epsilon$-MI-DP with respect to prior $p$ for
$\epsilon = B_{\mathrm{Gauss}}(\mathbf{p}, \Delta, \sigma)$. -/
theorem isMutualInfoDP_gaussianMechanismKernel [Fintype ι] [Nonempty ι] [MeasurableSpace ι]
    [DiscreteMeasurableSpace ι] (p : PMF ι) (e : ι → EuclideanSpace ℝ (Fin d))
    {σ : ℝ} (hσ : σ ≠ 0) :
    IsMutualInfoDP (gaussianMechanismKernel e σ) p (gaussianMIBound p (l2Sensitivity e) σ) :=
  (isMutualInfoDP_iff_mutualInfoReal_le
    (channelMutualInfo_pmf_ne_top p (gaussianMechanismKernel e σ))
    (gaussianMIBound_nonneg p (l2Sensitivity e) σ)).2
    (mutualInfoReal_gaussianMechanismKernel_le p e hσ)

/-- **Randomized-adversary Fano advantage bound for the multivariate Gaussian mechanism**:
for any candidate space $\iota$ with $|\iota| \ge 2$, any prior $p : \mathrm{PMF}\,\iota$ with
$p^* < 1$, any encodings $\mathbf{e} : \iota \to \mathbb{R}^d$ with $L_2$-sensitivity
$\Delta = \mathrm{l2Sensitivity}\,e$, any noise standard deviation $\sigma \ne 0$, and any Markov
decision kernel $\mathrm{adv} : \mathbb{R}^d \leadsto \iota$,
$\mathrm{Adv}(p, \kappa_{\mathrm{Gauss}}, \mathrm{adv}) \le
\mathrm{fanoAdvantageBound}(p, B_{\mathrm{Gauss}}(p, \Delta, \sigma)) \le
\mathrm{fanoAdvantageBound}(p, \Delta^2 / (2\sigma^2))$. -/
theorem randAttackAdvantage_gaussianMechanismKernel_le_fanoAdvantageBound
    [Fintype ι] [Nonempty ι] [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
    (hcard : 2 ≤ Fintype.card ι) {p : PMF ι} (hp : baselineSuccessProb p < 1)
    (e : ι → EuclideanSpace ℝ (Fin d)) {σ : ℝ} (hσ : σ ≠ 0)
    (adv : Kernel (EuclideanSpace ℝ (Fin d)) ι) [IsMarkovKernel adv] :
    randAttackAdvantage p (gaussianMechanismKernel e σ) adv ≤
        fanoAdvantageBound p (gaussianMIBound p (l2Sensitivity e) σ) ∧
      fanoAdvantageBound p (gaussianMIBound p (l2Sensitivity e) σ) ≤
        fanoAdvantageBound p ((l2Sensitivity e) ^ 2 / (2 * σ ^ 2)) :=
  ⟨randAttackAdvantage_le_fanoAdvantageBound hcard hp (gaussianMechanismKernel e σ)
      (isMutualInfoDP_gaussianMechanismKernel p e hσ) adv,
    fanoAdvantageBound_mono_eps hcard hp (gaussianMIBound_nonneg p (l2Sensitivity e) σ)
      (gaussianMIBound_le_rdpBound p (l2Sensitivity e) σ)⟩

/-- **Asymptotic vanishing of the Gaussian mutual information bound as $\sigma \to \infty$**:
for any prior $p : \mathrm{PMF}\,\iota$ and $L_2$-sensitivity $\Delta$,
$B_{\mathrm{Gauss}}(\mathbf{p}, \Delta, \sigma) \to 0$ as $\sigma \to \infty$. -/
theorem tendsto_gaussianMIBound_atTop [Fintype ι] (p : PMF ι) (Δ : ℝ) :
    Filter.Tendsto (fun σ : ℝ ↦ gaussianMIBound p Δ σ) Filter.atTop (nhds 0) := by
  have hhmul := (tendsto_const_nhds (x := Δ ^ 2 / 2)).mul
    (tendsto_inv_atTop_zero.comp (Filter.tendsto_pow_atTop (n := 2) (by decide)))
  rw [mul_zero] at hhmul
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (hhmul.congr fun σ ↦ by simp only [Function.comp_def, div_eq_mul_inv, mul_inv]; ring)
    (Filter.Eventually.of_forall (gaussianMIBound_nonneg p Δ))
    (Filter.Eventually.of_forall (gaussianMIBound_le_rdpBound p Δ))

private lemma gaussianMechanismKernel_measureReal_sub_le
    [Fintype ι] [Nonempty ι] [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
    (e : ι → EuclideanSpace ℝ (Fin d)) {σ : ℝ} (hσ : σ ≠ 0) (m l : ι)
    {S : Set (EuclideanSpace ℝ (Fin d))} (hS : MeasurableSet S) :
    (gaussianMechanismKernel e σ m).real S ≤
      (gaussianMechanismKernel e σ l).real S + l2Sensitivity e / (2 * |σ|) := by
  have hpinsker : ENNReal.ofReal
      (2 * ((gaussianMechanismKernel e σ m).real S -
        (gaussianMechanismKernel e σ l).real S) ^ 2) ≤
      ENNReal.ofReal (‖e m - e l‖ ^ 2 / (2 * σ ^ 2)) := by
    rw [← klDiv_gaussianMechanismKernel e hσ m l]
    exact TauCeti.two_mul_sq_measureReal_sub_le_klDiv hS
  have hle_kl := (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 hpinsker
  have hdiv : 2 * ((gaussianMechanismKernel e σ m).real S -
      (gaussianMechanismKernel e σ l).real S) ^ 2 ≤ l2Sensitivity e ^ 2 / (2 * σ ^ 2) :=
    hle_kl.trans (div_le_div_of_nonneg_right
      (pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le_l2Sensitivity e m l) 2) (by positivity))
  have hrhs : l2Sensitivity e ^ 2 / (2 * σ ^ 2) = 2 * (l2Sensitivity e / (2 * |σ|)) ^ 2 := by
    rw [div_pow, mul_pow, sq_abs]; ring
  have hsq : ((gaussianMechanismKernel e σ m).real S -
      (gaussianMechanismKernel e σ l).real S) ^ 2 ≤ (l2Sensitivity e / (2 * |σ|)) ^ 2 := by
    linarith
  have hlin := le_of_sq_le_sq hsq (div_nonneg (l2Sensitivity_nonneg e) (by positivity))
  linarith

/-- **Pinsker success-probability bound for the multivariate Gaussian mechanism (Section 6.2)**:
for any finite nonempty candidate space $\iota$, prior $p : \mathrm{PMF}\,\iota$, encodings
$\mathbf{e} : \iota \to \mathbb{R}^d$ with sensitivity $\Delta = \mathrm{l2Sensitivity}\,e$,
$\sigma \ne 0$, and measurable estimator $\hat{g} : \mathbb{R}^d \to \iota$,
$\mathbb{P}(\hat{g}(Y) = X) \le p^* + \Delta / (2|\sigma|)$. -/
theorem attackSuccessProb_gaussianMechanismKernel_le_baseline_add
    [Fintype ι] [Nonempty ι] [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
    (p : PMF ι) (e : ι → EuclideanSpace ℝ (Fin d)) {σ : ℝ} (hσ : σ ≠ 0)
    {gHat : EuclideanSpace ℝ (Fin d) → ι} (hg : Measurable gHat) :
    attackSuccessProb p (gaussianMechanismKernel e σ) gHat ≤
      baselineSuccessProb p + l2Sensitivity e / (2 * |σ|) := by
  obtain ⟨m₀⟩ := ‹Nonempty ι›
  let κ := gaussianMechanismKernel e σ
  have hsum_κ : ∑ m : ι, (κ m₀ {y | gHat y = m}).toReal = 1 := by
    have h1 : ∑ m : ι, κ m₀ {y | gHat y = m} = 1 := by
      have : IsProbabilityMeasure ((κ m₀).map gHat) :=
        (Measure.isProbabilityMeasure_map_iff hg.aemeasurable).2 inferInstance
      have hpre : ∀ m : ι, {y | gHat y = m} = gHat ⁻¹' {m} := fun _ ↦ rfl
      simp_rw [hpre, ← Measure.map_apply hg (measurableSet_singleton _)]
      rw [sum_measure_singleton, Finset.coe_univ, measure_univ]
    rw [← ENNReal.toReal_sum fun m _ ↦ measure_ne_top (κ m₀) _, h1, ENNReal.toReal_one]
  rw [attackSuccessProb_eq_sum_fiber p κ hg]
  calc ∑ m : ι, (p m).toReal * (κ m {y | gHat y = m}).toReal
      ≤ ∑ m : ι, (p m).toReal *
          ((κ m₀ {y | gHat y = m}).toReal + l2Sensitivity e / (2 * |σ|)) :=
        Finset.sum_le_sum fun m _ ↦ mul_le_mul_of_nonneg_left
          (gaussianMechanismKernel_measureReal_sub_le e hσ m m₀ (hg (measurableSet_singleton m)))
          ENNReal.toReal_nonneg
    _ = (∑ m : ι, (p m).toReal * (κ m₀ {y | gHat y = m}).toReal) +
          (∑ m : ι, (p m).toReal) * (l2Sensitivity e / (2 * |σ|)) := by
        simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul]
    _ ≤ (∑ m : ι, baselineSuccessProb p * (κ m₀ {y | gHat y = m}).toReal) +
          1 * (l2Sensitivity e / (2 * |σ|)) :=
        add_le_add (Finset.sum_le_sum fun m _ ↦ mul_le_mul_of_nonneg_right
          (le_baselineSuccessProb p m) ENNReal.toReal_nonneg) (by rw [p.sum_toReal_eq_one])
    _ = baselineSuccessProb p + l2Sensitivity e / (2 * |σ|) := by
        rw [← Finset.mul_sum, hsum_κ, mul_one, one_mul]

/-- **Pinsker reconstruction-advantage bound for the multivariate Gaussian mechanism
(Section 6.2)**: when $p^* < 1$ and $\sigma \ne 0$, every measurable adversary
$\hat{g} : \mathbb{R}^d \to \iota$ satisfies
$\mathrm{Adv}(p, \kappa_{\mathrm{Gauss}}, \hat{g}) \le \Delta / (2 |\sigma| (1 - p^*))$. -/
theorem attackAdvantage_gaussianMechanismKernel_le_div
    [Fintype ι] [Nonempty ι] [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
    {p : PMF ι} (hp : baselineSuccessProb p < 1)
    (e : ι → EuclideanSpace ℝ (Fin d)) {σ : ℝ} (hσ : σ ≠ 0)
    {gHat : EuclideanSpace ℝ (Fin d) → ι} (hg : Measurable gHat) :
    attackAdvantage p (gaussianMechanismKernel e σ) gHat ≤
      l2Sensitivity e / (2 * |σ| * (1 - baselineSuccessProb p)) := by
  rw [attackAdvantage_def, ← div_div]
  exact div_le_div_of_nonneg_right
    (sub_le_iff_le_add'.2 (attackSuccessProb_gaussianMechanismKernel_le_baseline_add p e hσ hg))
    (sub_pos.2 hp).le

/-- **Asymptotic vanishing of the Pinsker advantage upper bound as $\sigma \to \infty$ (Section 6.2,
`sections/experiment.tex:64`)**: for any prior $p$ and encodings $e$,
$\Delta / (2 |\sigma| (1 - p^*)) \to 0$ as $\sigma \to \infty$. -/
theorem tendsto_gaussianMechanism_advantage_bound_atTop [Fintype ι] [Nonempty ι]
    (p : PMF ι) (e : ι → EuclideanSpace ℝ (Fin d)) :
    Filter.Tendsto
      (fun σ : ℝ ↦ l2Sensitivity e / (2 * |σ| * (1 - baselineSuccessProb p)))
      Filter.atTop (nhds 0) := by
  have hmul := (tendsto_const_nhds (x := l2Sensitivity e / (2 * (1 - baselineSuccessProb p)))).mul
    (tendsto_inv_atTop_zero.comp
      (Filter.tendsto_atTop_mono (fun σ : ℝ ↦ le_abs_self σ) Filter.tendsto_id))
  rw [mul_zero] at hmul
  exact hmul.congr fun σ ↦ by simp only [Function.comp_def, div_eq_mul_inv, mul_inv]; ring

end GaussianMechanism

/-! ### Section 6.2 & Appendix A.3: White-Box Gaussian MAP Objective and IWPC Witness -/

section PharmacogeneticsAttributeInference

variable {ι : Type*} {d : ℕ}

/-- **Bayesian white-box Gaussian MAP log-posterior score**: for prior $p : \mathrm{PMF}\,\iota$,
candidate parameter vectors $\mathbf{w} : \iota \to \mathbb{R}^d$, noise standard deviation
$\sigma$, and observed perturbed parameter vector $\mathbf{y} \in \mathbb{R}^d$,
$\mathrm{score}_p(\mathbf{w}, \sigma, \mathbf{y}, m) =
-\|\mathbf{y} - \mathbf{w}_m\|_2^2 / (2\sigma^2) + \log \mathbf{p}_m$. -/
noncomputable def gaussianMAPScore (p : PMF ι) (w : ι → EuclideanSpace ℝ (Fin d)) (σ : ℝ)
    (y : EuclideanSpace ℝ (Fin d)) (m : ι) : ℝ :=
  -‖y - w m‖ ^ 2 / (2 * σ ^ 2) + Real.log (p m).toReal

/-- Definitional unfolding of `gaussianMAPScore`. -/
lemma gaussianMAPScore_def (p : PMF ι) (w : ι → EuclideanSpace ℝ (Fin d)) (σ : ℝ)
    (y : EuclideanSpace ℝ (Fin d)) (m : ι) :
    gaussianMAPScore p w σ y m = -‖y - w m‖ ^ 2 / (2 * σ ^ 2) + Real.log (p m).toReal := by
  rfl

/-- Ordering of `gaussianMAPScore` is equivalent to ordering of the unnormalized posterior
densities $\mathbf{p}_m \exp(-\|\mathbf{y} - \mathbf{w}_m\|_2^2 / (2\sigma^2))$ for candidate
indices with positive prior mass. -/
theorem gaussianMAPScore_le_iff_mul_exp_le (p : PMF ι) (w : ι → EuclideanSpace ℝ (Fin d)) (σ : ℝ)
    (y : EuclideanSpace ℝ (Fin d)) {m₁ m₂ : ι}
    (hm₁ : 0 < (p m₁).toReal) (hm₂ : 0 < (p m₂).toReal) :
    gaussianMAPScore p w σ y m₁ ≤ gaussianMAPScore p w σ y m₂ ↔
      (p m₁).toReal * Real.exp (-‖y - w m₁‖ ^ 2 / (2 * σ ^ 2)) ≤
        (p m₂).toReal * Real.exp (-‖y - w m₂‖ ^ 2 / (2 * σ ^ 2)) := by
  rw [gaussianMAPScore_def, gaussianMAPScore_def, ← Real.exp_le_exp, Real.exp_add, Real.exp_add,
    Real.exp_log hm₁, Real.exp_log hm₂, mul_comm _ (p m₁).toReal, mul_comm _ (p m₂).toReal]

/-- **Exact isotropic $d$-dimensional Gaussian log-density identity**: for mean
$\mathbf{w} \in \mathbb{R}^d$, observation $\mathbf{y} \in \mathbb{R}^d$, and nonzero noise scale
$\sigma \ne 0$, the logarithm of the product of coordinate univariate Gaussian densities equals
$-\|\mathbf{y} - \mathbf{w}\|_2^2 / (2\sigma^2) - \frac{d}{2} \log(2\pi\sigma^2)$. -/
theorem log_prod_gaussianPDFReal_eq (w y : EuclideanSpace ℝ (Fin d)) {σ : ℝ} (hσ : σ ≠ 0) :
    Real.log
        (∏ i : Fin d, ProbabilityTheory.gaussianPDFReal (w i) ⟨σ ^ 2, sq_nonneg σ⟩ (y i)) =
      -(‖y - w‖ ^ 2 / (2 * σ ^ 2)) - (d : ℝ) / 2 * Real.log (2 * Real.pi * σ ^ 2) := by
  let v : ℝ≥0 := ⟨σ ^ 2, sq_nonneg σ⟩
  have hv : v ≠ 0 := NNReal.coe_ne_zero.1 (pow_ne_zero 2 hσ)
  have h2pi : 0 < 2 * Real.pi * σ ^ 2 := by positivity
  have hpos : ∀ i ∈ (Finset.univ : Finset (Fin d)),
      ProbabilityTheory.gaussianPDFReal (w i) v (y i) ≠ 0 := fun i _ ↦
    (ProbabilityTheory.gaussianPDFReal_pos (w i) v (y i) hv).ne'
  rw [Real.log_prod hpos]
  have hterm : ∀ i : Fin d,
      Real.log (ProbabilityTheory.gaussianPDFReal (w i) v (y i)) =
        -(y i - w i) ^ 2 / (2 * σ ^ 2) - Real.log (2 * Real.pi * σ ^ 2) / 2 := fun i ↦ by
    rw [ProbabilityTheory.gaussianPDFReal_def]
    change Real.log ((Real.sqrt (2 * Real.pi * σ ^ 2))⁻¹ *
      Real.exp (-(y i - w i) ^ 2 / (2 * σ ^ 2))) = _
    rw [Real.log_mul (inv_ne_zero (Real.sqrt_pos.2 h2pi).ne') (Real.exp_pos _).ne',
      Real.log_inv, Real.log_sqrt h2pi.le, Real.log_exp]
    ring
  simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
  have hnorm : ∑ i : Fin d, -(y i - w i) ^ 2 / (2 * σ ^ 2) = -(‖y - w‖ ^ 2 / (2 * σ ^ 2)) := by
    rw [EuclideanSpace.norm_sq_eq (y - w)]
    simp only [PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
    rw [Finset.sum_div, ← Finset.sum_neg_distrib]
    simp_rw [neg_div]
  rw [hnorm]; ring

/-- **Exact bridge between the unnormalized Gaussian Bayes posterior log-density and
`gaussianMAPScore` (Appendix A.3)**: for every candidate $m \in \iota$ with positive prior mass
$\mathbf{p}_m > 0$ and nonzero noise scale $\sigma \ne 0$,
$\log\bigl(\mathbf{p}_m \prod_{i=0}^{d-1} \phi(y_i; w_{m,i}, \sigma^2)\bigr) =
\mathrm{score}_p(\mathbf{w}, \sigma, \mathbf{y}, m) - \frac{d}{2}\log(2\pi\sigma^2)$. -/
theorem log_prior_mul_prod_gaussianPDFReal_eq_gaussianMAPScore (p : PMF ι)
    (w : ι → EuclideanSpace ℝ (Fin d)) {σ : ℝ} (y : EuclideanSpace ℝ (Fin d)) (m : ι)
    (hm : 0 < (p m).toReal) (hσ : σ ≠ 0) :
    Real.log ((p m).toReal *
        ∏ i : Fin d, ProbabilityTheory.gaussianPDFReal (w m i) ⟨σ ^ 2, sq_nonneg σ⟩ (y i)) =
      gaussianMAPScore p w σ y m - (d : ℝ) / 2 * Real.log (2 * Real.pi * σ ^ 2) := by
  have hv : (⟨σ ^ 2, sq_nonneg σ⟩ : ℝ≥0) ≠ 0 := NNReal.coe_ne_zero.1 (pow_ne_zero 2 hσ)
  have hprod_ne :
      (∏ i : Fin d, ProbabilityTheory.gaussianPDFReal (w m i) ⟨σ ^ 2, sq_nonneg σ⟩ (y i)) ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun i _ ↦
      (ProbabilityTheory.gaussianPDFReal_pos (w m i) ⟨σ ^ 2, sq_nonneg σ⟩ (y i) hv).ne'
  rw [Real.log_mul hm.ne' hprod_ne, log_prod_gaussianPDFReal_eq (w m) y hσ,
    gaussianMAPScore_def, neg_div]
  ring

private lemma baselineSuccessProb_iwpc {p : PMF (Fin 3)} (hp0 : (p 0).toReal = 367 / 1000)
    (hp1 : (p 1).toReal = 339 / 1000) (hp2 : (p 2).toReal = 294 / 1000) :
    baselineSuccessProb p = 367 / 1000 := by
  refine le_antisymm ?_ (hp0 ▸ le_baselineSuccessProb p 0)
  rw [baselineSuccessProb_def]
  exact Finset.sup'_le Finset.univ_nonempty _ fun i _ ↦ by fin_cases i <;> dsimp <;> linarith

/-- **Intended-domain IWPC pharmacogenetics attribute-inference witness**: on the 3-genotype
VKORC1 candidate set `Fin 3` (`CC`, `CT`, `TT`) with empirically observed marginal prior
$\mathbf{p} = (0.367, 0.339, 0.294)$, standard basis parameter encodings in $\mathbb{R}^3$, and
output-perturbation noise standard deviation $\sigma = 1/10$, the baseline prior-only success
probability is $p^* = 367/1000 < 1$, the encoding $L_2$-sensitivity is $\Delta > 0$, and the
Gaussian mechanism's mutual information satisfies
$0 \le I(X; Y) \le B_{\mathrm{Gauss}}(\mathbf{p}, \Delta, \sigma) < \Delta^2 / (2\sigma^2)$. -/
theorem iwpc_pharmacogenetics_gaussian_witness :
    ∃ (p : PMF (Fin 3)) (e : Fin 3 → EuclideanSpace ℝ (Fin 3)),
      (p 0).toReal = 367 / 1000 ∧ (p 1).toReal = 339 / 1000 ∧ (p 2).toReal = 294 / 1000 ∧
      baselineSuccessProb p = 367 / 1000 ∧ baselineSuccessProb p < 1 ∧ 0 < l2Sensitivity e ∧
      mutualInfoReal p (gaussianMechanismKernel e (1 / 10)) ≤
        gaussianMIBound p (l2Sensitivity e) (1 / 10) ∧
      gaussianMIBound p (l2Sensitivity e) (1 / 10) <
        (l2Sensitivity e) ^ 2 / (2 * (1 / 10 : ℝ) ^ 2) := by
  let f : Fin 3 → ℝ≥0∞ := ![ENNReal.ofReal (367 / 1000), ENNReal.ofReal (339 / 1000),
    ENNReal.ofReal (294 / 1000)]
  have hf_sum : ∑ i : Fin 3, f i = 1 := by
    rw [Fin.sum_univ_three]; dsimp [f]
    rw [← ENNReal.ofReal_add (by norm_num) (by norm_num),
      ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
    norm_num
  let p : PMF (Fin 3) := PMF.ofFintype f hf_sum
  have hp0 : (p 0).toReal = 367 / 1000 := by
    change (f 0).toReal = _; dsimp [f]; rw [ENNReal.toReal_ofReal (by norm_num)]
  have hp1 : (p 1).toReal = 339 / 1000 := by
    change (f 1).toReal = _; dsimp [f]; rw [ENNReal.toReal_ofReal (by norm_num)]
  have hp2 : (p 2).toReal = 294 / 1000 := by
    change (f 2).toReal = _; dsimp [f]; rw [ENNReal.toReal_ofReal (by norm_num)]
  have hpstar := baselineSuccessProb_iwpc hp0 hp1 hp2
  let e : Fin 3 → EuclideanSpace ℝ (Fin 3) := fun i ↦ EuclideanSpace.single i 1
  have he_ne : e 0 ≠ e 1 := fun h ↦ by
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 0) h
    simp [e] at h0
  have hΔ_pos : 0 < l2Sensitivity e :=
    (norm_pos_iff.2 (sub_ne_zero.2 he_ne)).trans_le (norm_sub_le_l2Sensitivity e 0 1)
  have hσ_ne : (1 / 10 : ℝ) ≠ 0 := by norm_num
  refine ⟨p, e, hp0, hp1, hp2, hpstar, by linarith, hΔ_pos,
    mutualInfoReal_gaussianMechanismKernel_le p e hσ_ne,
    gaussianMIBound_lt_rdpBound p hΔ_pos.ne' hσ_ne ⟨0, by linarith, by linarith⟩⟩

/-- **Suboptimal and uniform guessing yields strictly negative advantage on the IWPC prior
(Section 6.2, `sections/experiment.tex:64`)**: for the non-uniform VKORC1 marginal prior
$\mathbf{p} = (0.367, 0.339, 0.294)$ ($p^* = 0.367$ at genotype `CC`), always guessing `CT` (`1`),
always guessing `TT` (`2`), or guessing uniformly at random over `Fin 3` gives strictly negative
reconstruction advantage ($\mathrm{Adv} < 0$) against any Gaussian mechanism. -/
theorem iwpc_uniform_guess_neg_advantage
    {p : PMF (Fin 3)} (hp0 : (p 0).toReal = 367 / 1000)
    (hp1 : (p 1).toReal = 339 / 1000) (hp2 : (p 2).toReal = 294 / 1000)
    (e : Fin 3 → EuclideanSpace ℝ (Fin d)) (σ : ℝ) :
    attackAdvantage p (gaussianMechanismKernel e σ) (fun _ ↦ 1) < 0 ∧
    attackAdvantage p (gaussianMechanismKernel e σ) (fun _ ↦ 2) < 0 ∧
    randAttackAdvantage p (gaussianMechanismKernel e σ)
      (Kernel.const (EuclideanSpace ℝ (Fin d)) (PMF.uniformFintype (Fin 3)).toMeasure) < 0 := by
  have hpstar := baselineSuccessProb_iwpc hp0 hp1 hp2
  have hp_lt1 : baselineSuccessProb p < 1 := by rw [hpstar]; norm_num
  let u : PMF (Fin 3) := PMF.uniformFintype (Fin 3)
  let adv : Kernel (EuclideanSpace ℝ (Fin d)) (Fin 3) := Kernel.const _ u.toMeasure
  have hcomp : adv ∘ₖ gaussianMechanismKernel e σ = Kernel.const (Fin 3) u.toMeasure := by
    ext m A hA
    rw [Kernel.comp_apply' _ _ _ hA]
    simp [adv, lintegral_const, measure_univ]
  have hterm : ∀ m : Fin 3,
      (u.toMeasure (Prod.mk m ⁻¹' {w : Fin 3 × Fin 3 | w.2 = w.1}) * p.toMeasure {m}).toReal =
        (1 / 3 : ℝ) * (p m).toReal := fun m ↦ by
    have hpre : Prod.mk m ⁻¹' {w : Fin 3 × Fin 3 | w.2 = w.1} = {m} := by ext x; simp [eq_comm]
    rw [hpre, u.toMeasure_apply_singleton m (measurableSet_singleton m),
      p.toMeasure_apply_singleton m (measurableSet_singleton m), ENNReal.toReal_mul,
      PMF.uniformFintype_apply, Fintype.card_fin, ENNReal.toReal_inv, ENNReal.toReal_natCast]
    norm_num
  have hsucc : randAttackSuccessProb p (gaussianMechanismKernel e σ) adv = 1 / 3 := by
    rw [randAttackSuccessProb_def, hcomp, Measure.compProd_const, Measure.real,
      Measure.prod_apply (measurableSet_eq_fun measurable_snd measurable_fst), lintegral_fintype,
      ENNReal.toReal_sum fun m _ ↦ ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _)]
    simp_rw [hterm]
    rw [← Finset.mul_sum, p.sum_toReal_eq_one, mul_one]
  refine ⟨attackAdvantage_const_neg_of_lt_baseline hp_lt1 _ (by rw [hp1, hpstar]; norm_num),
    attackAdvantage_const_neg_of_lt_baseline hp_lt1 _ (by rw [hp2, hpstar]; norm_num), ?_⟩
  rw [randAttackAdvantage_def, hsucc, hpstar]; norm_num

end PharmacogeneticsAttributeInference

/-! ### Section 6.3: $T$-Step DP-SGD Gaussian Product Mechanism and RDP Composition -/

section DPSGDGaussianComposition

variable {ι : Type*} {T d : ℕ}

/-- **$T$-step product Gaussian mechanism kernel**: maps each candidate index $m \in \iota$ and
step-encoding family $\mathbf{e} : \mathrm{Fin}\,T \to \iota \to \mathbb{R}^d$ to the product
multivariate Gaussian distribution
$\bigotimes_{t=0}^{T-1} \mathcal{N}(\mathbf{e}_{t,m}, \sigma^2 \mathbf{I}_{d \times d})$. -/
noncomputable def gaussianMechanismPiKernel [MeasurableSpace ι] [Countable ι]
    [MeasurableSingletonClass ι] (e : Fin T → ι → EuclideanSpace ℝ (Fin d)) (σ : ℝ) :
    Kernel ι (Fin T → EuclideanSpace ℝ (Fin d)) :=
  Kernel.ofFunOfCountable fun m ↦
    Measure.pi fun t : Fin T ↦
      multivariateGaussian (e t m) ((σ ^ 2) • (1 : Matrix (Fin d) (Fin d) ℝ))

/-- Definitional unfolding of `gaussianMechanismPiKernel`. -/
lemma gaussianMechanismPiKernel_def [MeasurableSpace ι] [Countable ι]
    [MeasurableSingletonClass ι] (e : Fin T → ι → EuclideanSpace ℝ (Fin d)) (σ : ℝ) :
    gaussianMechanismPiKernel e σ =
      Kernel.ofFunOfCountable fun m ↦
        Measure.pi fun t : Fin T ↦
          multivariateGaussian (e t m) ((σ ^ 2) • (1 : Matrix (Fin d) (Fin d) ℝ)) := by rfl

/-- Pointwise evaluation of `gaussianMechanismPiKernel` at candidate index $m \in \iota$. -/
@[simp, grind =]
lemma gaussianMechanismPiKernel_apply [MeasurableSpace ι] [Countable ι]
    [MeasurableSingletonClass ι] (e : Fin T → ι → EuclideanSpace ℝ (Fin d)) (σ : ℝ) (m : ι) :
    gaussianMechanismPiKernel e σ m =
      Measure.pi fun t : Fin T ↦
        multivariateGaussian (e t m) ((σ ^ 2) • (1 : Matrix (Fin d) (Fin d) ℝ)) := by
  rw [gaussianMechanismPiKernel_def]
  rfl

/-- `gaussianMechanismPiKernel e σ` is a Markov kernel for every step-encoding family $e$ and
noise scale $\sigma$. -/
instance isMarkovKernel_gaussianMechanismPiKernel [MeasurableSpace ι] [Countable ι]
    [MeasurableSingletonClass ι] (e : Fin T → ι → EuclideanSpace ℝ (Fin d)) (σ : ℝ) :
    IsMarkovKernel (gaussianMechanismPiKernel e σ) :=
  ⟨fun m ↦ by rw [gaussianMechanismPiKernel_apply]; infer_instance⟩

/-- **$T$-step RDP composition for the product Gaussian mechanism**: if each step encoding
$\mathbf{e}_t : \iota \to \mathbb{R}^d$ has $L_2$-sensitivity at most $C \ge 0$, $\sigma \ne 0$,
and $\alpha > 0$, then `gaussianMechanismPiKernel e σ` satisfies
$(\alpha, \alpha T C^2 / (2\sigma^2))$-RDP. -/
theorem isRenyiDPKernel_gaussianMechanismPiKernel [Fintype ι] [Nonempty ι] [MeasurableSpace ι]
    [MeasurableSingletonClass ι] (e : Fin T → ι → EuclideanSpace ℝ (Fin d)) {C σ α : ℝ}
    (hC : 0 ≤ C) (hσ : σ ≠ 0) (hα : 0 < α) (hsens : ∀ t : Fin T, l2Sensitivity (e t) ≤ C) :
    IsRenyiDPKernel (gaussianMechanismPiKernel e σ) α (α * (T : ℝ) * C ^ 2 / (2 * σ ^ 2)) := by
  have hCsq : 0 ≤ C ^ 2 := by rw [sq]; exact mul_nonneg hC hC
  rw [isRenyiDPKernel_def]
  refine ⟨hα, div_nonneg (mul_nonneg (mul_nonneg hα.le (Nat.cast_nonneg T)) hCsq)
    (by positivity), fun m l ↦ ?_⟩
  rw [gaussianMechanismPiKernel_apply, gaussianMechanismPiKernel_apply,
    InformationTheory.renyiDiv_pi _ _ (ENNReal.ofReal_pos.2 hα).ne']
  have hterm : ∀ t : Fin T,
      InformationTheory.renyiDiv (ENNReal.ofReal α)
        (multivariateGaussian (e t m) ((σ ^ 2) • (1 : Matrix (Fin d) (Fin d) ℝ)))
        (multivariateGaussian (e t l) ((σ ^ 2) • (1 : Matrix (Fin d) (Fin d) ℝ))) ≤
      ENNReal.ofReal (α * C ^ 2 / (2 * σ ^ 2)) := fun t ↦ by
    rw [InformationTheory.renyiDiv_multivariateGaussian_smul_one (e t m) (e t l) hσ hα]
    refine ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right ?_ (by positivity))
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) ((norm_sub_le_l2Sensitivity (e t) m l).trans (hsens t)) 2)
      hα.le
  calc ∑ t : Fin T,
        InformationTheory.renyiDiv (ENNReal.ofReal α)
          (multivariateGaussian (e t m) ((σ ^ 2) • (1 : Matrix (Fin d) (Fin d) ℝ)))
          (multivariateGaussian (e t l) ((σ ^ 2) • (1 : Matrix (Fin d) (Fin d) ℝ)))
      ≤ ∑ _t : Fin T, ENNReal.ofReal (α * C ^ 2 / (2 * σ ^ 2)) :=
        Finset.sum_le_sum fun t _ ↦ hterm t
    _ = ENNReal.ofReal (α * (T : ℝ) * C ^ 2 / (2 * σ ^ 2)) := by
        rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
          ← ENNReal.ofReal_mul (Nat.cast_nonneg T)]
        congr 1; ring

/-- **$T$-step unit-clipping DP-SGD Gaussian product RDP composition (Section 6.3)**: when every
step encoding $\mathbf{e}_t : \iota \to \mathbb{R}^d$ has $L_2$-sensitivity at most the unit
clipping norm $C = 1$, $\sigma \ne 0$, and $\alpha > 0$, `gaussianMechanismPiKernel e σ` satisfies
$(\alpha, \alpha T / (2\sigma^2))$-RDP. -/
theorem isRenyiDPKernel_dpsgd_gaussian_pi [Fintype ι] [Nonempty ι] [MeasurableSpace ι]
    [MeasurableSingletonClass ι] (e : Fin T → ι → EuclideanSpace ℝ (Fin d)) {σ α : ℝ}
    (hσ : σ ≠ 0) (hα : 0 < α) (hsens : ∀ t : Fin T, l2Sensitivity (e t) ≤ 1) :
    IsRenyiDPKernel (gaussianMechanismPiKernel e σ) α (α * (T : ℝ) / (2 * σ ^ 2)) := by
  simpa [one_pow, mul_one] using
    isRenyiDPKernel_gaussianMechanismPiKernel e zero_le_one hσ hα hsens

/-- **End-to-end Fano advantage bound for the $T$-step unit-clipping DP-SGD Gaussian product
mechanism (Section 6.3)**: for $|\iota| \ge 2$, prior $p : \mathrm{PMF}\,\iota$ with $p^* < 1$,
step encodings with $L_2$-sensitivity $\le 1$, noise scale $\sigma \ne 0$, and any measurable
estimator $\hat{g} : (\mathrm{Fin}\,T \to \mathbb{R}^d) \to \iota$,
$\mathrm{Adv}(p, \kappa_{\mathrm{DP-SGD}}, \hat{g}) \le
\mathrm{fanoAdvantageBound}(p, T / (2\sigma^2))$. -/
theorem attackAdvantage_dpsgd_gaussian_pi_le_fanoAdvantageBound
    [Fintype ι] [Nonempty ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
    (hcard : 2 ≤ Fintype.card ι) {p : PMF ι} (hp : baselineSuccessProb p < 1)
    (e : Fin T → ι → EuclideanSpace ℝ (Fin d)) {σ : ℝ} (hσ : σ ≠ 0)
    (hsens : ∀ t : Fin T, l2Sensitivity (e t) ≤ 1)
    {gHat : (Fin T → EuclideanSpace ℝ (Fin d)) → ι} (hg : Measurable gHat) :
    attackAdvantage p (gaussianMechanismPiKernel e σ) gHat ≤
      fanoAdvantageBound p ((T : ℝ) / (2 * σ ^ 2)) := by
  have hRDP : IsRenyiDPKernel (gaussianMechanismPiKernel e σ) 1 ((T : ℝ) / (2 * σ ^ 2)) := by
    simpa using isRenyiDPKernel_dpsgd_gaussian_pi e hσ zero_lt_one hsens
  exact attackAdvantage_le_fanoAdvantageBound hcard hp _ (hRDP.isMutualInfoDP le_rfl p) hg

/-- **End-to-end randomized-adversary Fano advantage bound for the $T$-step unit-clipping DP-SGD
Gaussian product mechanism (Section 6.3)**: for $|\iota| \ge 2$, $p^* < 1$, sensitivity $\le 1$,
$\sigma \ne 0$, and Markov kernel $\mathrm{adv}$,
$\mathrm{Adv}(p, \kappa_{\mathrm{DP-SGD}}, \mathrm{adv}) \le
\mathrm{fanoAdvantageBound}(p, T / (2\sigma^2))$. -/
theorem randAttackAdvantage_dpsgd_gaussian_pi_le_fanoAdvantageBound
    [Fintype ι] [Nonempty ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
    (hcard : 2 ≤ Fintype.card ι) {p : PMF ι} (hp : baselineSuccessProb p < 1)
    (e : Fin T → ι → EuclideanSpace ℝ (Fin d)) {σ : ℝ} (hσ : σ ≠ 0)
    (hsens : ∀ t : Fin T, l2Sensitivity (e t) ≤ 1)
    (adv : Kernel (Fin T → EuclideanSpace ℝ (Fin d)) ι) [IsMarkovKernel adv] :
    randAttackAdvantage p (gaussianMechanismPiKernel e σ) adv ≤
      fanoAdvantageBound p ((T : ℝ) / (2 * σ ^ 2)) := by
  have hRDP : IsRenyiDPKernel (gaussianMechanismPiKernel e σ) 1 ((T : ℝ) / (2 * σ ^ 2)) := by
    simpa using isRenyiDPKernel_dpsgd_gaussian_pi e hσ zero_lt_one hsens
  exact randAttackAdvantage_le_fanoAdvantageBound hcard hp _ (hRDP.isMutualInfoDP le_rfl p) adv

/-! ### Section 6.3 (Adaptive Transcript): $T$-Step Adaptive Gaussian DP-SGD Composition -/

/-- **One-step adaptive Gaussian mechanism kernel**: maps $a \in \alpha$ to
$\mathcal{N}(g(a), \sigma^2 \mathbf{I}_{d \times d})$ as a pushforward of `stdGaussian`. -/
noncomputable def adaptiveGaussianStepKernel {α : Type*} [MeasurableSpace α]
    (g : α → EuclideanSpace ℝ (Fin d)) (hg : Measurable g) (σ : ℝ) :
    Kernel α (EuclideanSpace ℝ (Fin d)) :=
  Kernel.mapOfMeasurable
    (Kernel.id ×ₖ Kernel.const α (stdGaussian (EuclideanSpace ℝ (Fin d))))
    (fun q ↦ g q.1 + σ • q.2) (by fun_prop)

/-- Definitional unfolding of `adaptiveGaussianStepKernel`. -/
lemma adaptiveGaussianStepKernel_def {α : Type*} [MeasurableSpace α]
    (g : α → EuclideanSpace ℝ (Fin d)) (hg : Measurable g) (σ : ℝ) :
    adaptiveGaussianStepKernel g hg σ =
      (Kernel.id ×ₖ Kernel.const α (stdGaussian (EuclideanSpace ℝ (Fin d)))).map
        (fun q ↦ g q.1 + σ • q.2) := by simp [adaptiveGaussianStepKernel]

/-- Pointwise evaluation `adaptiveGaussianStepKernel g hg σ a = N(g(a), σ² I)`. -/
@[simp, grind =]
lemma adaptiveGaussianStepKernel_apply {α : Type*} [MeasurableSpace α]
    (g : α → EuclideanSpace ℝ (Fin d)) (hg : Measurable g) (σ : ℝ) (a : α) :
    adaptiveGaussianStepKernel g hg σ a =
      multivariateGaussian (g a) ((σ ^ 2) • (1 : Matrix (Fin d) (Fin d) ℝ)) := by
  have hm : Measurable (fun q : α × EuclideanSpace ℝ (Fin d) ↦ g q.1 + σ • q.2) := by fun_prop
  rw [adaptiveGaussianStepKernel_def, Kernel.map_apply _ hm, Kernel.prod_apply, Kernel.id_apply,
    Kernel.const_apply, Measure.dirac_prod, Measure.map_map hm measurable_prodMk_left]
  exact (InformationTheory.multivariateGaussian_smul_one_eq_map_stdGaussian (g a) σ).symm

/-- `adaptiveGaussianStepKernel g hg σ` is a Markov kernel. -/
instance isMarkovKernel_adaptiveGaussianStepKernel {α : Type*} [MeasurableSpace α]
    (g : α → EuclideanSpace ℝ (Fin d)) (hg : Measurable g) (σ : ℝ) :
    IsMarkovKernel (adaptiveGaussianStepKernel g hg σ) :=
  ⟨fun a ↦ by rw [adaptiveGaussianStepKernel_apply]; infer_instance⟩

/-- **$T$-step adaptive DP-SGD Gaussian transcript kernel**: generates a $T$-round adaptive
transcript via sequential `Measure.compProd` of `adaptiveGaussianStepKernel`. -/
noncomputable def adaptiveGaussianDPSGDKernel [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
    (T : ℕ) (e : ∀ t : ℕ, ι → (Fin t → EuclideanSpace ℝ (Fin d)) → EuclideanSpace ℝ (Fin d))
    (he : ∀ t < T, ∀ m : ι, Measurable (e t m)) (σ : ℝ) :
    Kernel ι (Fin T → EuclideanSpace ℝ (Fin d)) where
  toFun m := InformationTheory.adaptiveTranscriptMeasure T
    (fun t m' ↦ if ht : t < T then adaptiveGaussianStepKernel (e t m') (he t ht m') σ else 0) m
  measurable' := Measurable.of_discrete

/-- Definitional unfolding of `adaptiveGaussianDPSGDKernel`. -/
lemma adaptiveGaussianDPSGDKernel_def [MeasurableSpace ι] [DiscreteMeasurableSpace ι] (T : ℕ)
    (e : ∀ t : ℕ, ι → (Fin t → EuclideanSpace ℝ (Fin d)) → EuclideanSpace ℝ (Fin d))
    (he : ∀ t < T, ∀ m : ι, Measurable (e t m)) (σ : ℝ) :
    adaptiveGaussianDPSGDKernel T e he σ =
      ⟨fun m ↦ InformationTheory.adaptiveTranscriptMeasure T
        (fun t m' ↦ if ht : t < T then adaptiveGaussianStepKernel (e t m') (he t ht m') σ else 0)
        m, Measurable.of_discrete⟩ := by rfl

/-- Pointwise evaluation of `adaptiveGaussianDPSGDKernel`. -/
@[simp, grind =]
lemma adaptiveGaussianDPSGDKernel_apply [MeasurableSpace ι] [DiscreteMeasurableSpace ι] (T : ℕ)
    (e : ∀ t : ℕ, ι → (Fin t → EuclideanSpace ℝ (Fin d)) → EuclideanSpace ℝ (Fin d))
    (he : ∀ t < T, ∀ m : ι, Measurable (e t m)) (σ : ℝ) (m : ι) :
    adaptiveGaussianDPSGDKernel T e he σ m =
      InformationTheory.adaptiveTranscriptMeasure T
        (fun t m' ↦ if ht : t < T then adaptiveGaussianStepKernel (e t m') (he t ht m') σ else 0)
        m := by rfl

/-- Zero-step base case of `adaptiveGaussianDPSGDKernel`. -/
@[grind =]
lemma adaptiveGaussianDPSGDKernel_zero [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
    (e : ∀ t : ℕ, ι → (Fin t → EuclideanSpace ℝ (Fin d)) → EuclideanSpace ℝ (Fin d))
    (he : ∀ t < 0, ∀ m : ι, Measurable (e t m)) (σ : ℝ) (m : ι) :
    adaptiveGaussianDPSGDKernel 0 e he σ m = Measure.dirac Fin.elim0 := by
  rw [adaptiveGaussianDPSGDKernel_apply, InformationTheory.adaptiveTranscriptMeasure_zero]

/-- One-step recursion for `adaptiveGaussianDPSGDKernel` via `Measure.compProd` and `Fin.snoc`. -/
lemma adaptiveGaussianDPSGDKernel_succ [MeasurableSpace ι] [DiscreteMeasurableSpace ι] (T : ℕ)
    (e : ∀ t : ℕ, ι → (Fin t → EuclideanSpace ℝ (Fin d)) → EuclideanSpace ℝ (Fin d))
    (he : ∀ t < T + 1, ∀ m : ι, Measurable (e t m)) (σ : ℝ) (m : ι) :
    adaptiveGaussianDPSGDKernel (T + 1) e he σ m =
      ((adaptiveGaussianDPSGDKernel T e (fun t ht ↦ he t (Nat.lt_succ_of_lt ht)) σ m) ⊗ₘ
        adaptiveGaussianStepKernel (e T m) (he T (Nat.lt_succ_self T) m) σ).map
        (fun q : (Fin T → EuclideanSpace ℝ (Fin d)) × EuclideanSpace ℝ (Fin d) ↦
          (Fin.snoc q.1 q.2 : Fin (T + 1) → EuclideanSpace ℝ (Fin d))) := by
  rw [adaptiveGaussianDPSGDKernel_apply, InformationTheory.adaptiveTranscriptMeasure_succ,
    adaptiveGaussianDPSGDKernel_apply]
  have hstepT :
      (if ht : T < T + 1 then adaptiveGaussianStepKernel (e T m) (he T ht m) σ else 0) =
        adaptiveGaussianStepKernel (e T m) (he T (Nat.lt_succ_self T) m) σ := by
    simp only [Nat.lt_succ_self, ↓reduceDIte]
  have hprev :
      InformationTheory.adaptiveTranscriptMeasure T
          (fun t m' ↦ if ht : t < T + 1 then adaptiveGaussianStepKernel (e t m') (he t ht m') σ
            else 0) m =
        InformationTheory.adaptiveTranscriptMeasure T
          (fun t m' ↦ if ht : t < T then
            adaptiveGaussianStepKernel (e t m') (he t (Nat.lt_succ_of_lt ht) m') σ else 0) m :=
    InformationTheory.adaptiveTranscriptMeasure_congr fun t ht ↦ by
      simp only [ht, Nat.lt_succ_of_lt ht, ↓reduceDIte]
  rw [hstepT, hprev]

/-- `adaptiveGaussianDPSGDKernel T e he σ` is a Markov kernel. -/
instance isMarkovKernel_adaptiveGaussianDPSGDKernel [MeasurableSpace ι]
    [DiscreteMeasurableSpace ι] (T : ℕ)
    (e : ∀ t : ℕ, ι → (Fin t → EuclideanSpace ℝ (Fin d)) → EuclideanSpace ℝ (Fin d))
    (he : ∀ t < T, ∀ m : ι, Measurable (e t m)) (σ : ℝ) :
    IsMarkovKernel (adaptiveGaussianDPSGDKernel T e he σ) :=
  ⟨fun m ↦ by
    rw [adaptiveGaussianDPSGDKernel_apply]
    exact InformationTheory.isProbabilityMeasure_adaptiveTranscriptMeasure_of_lt fun t ht ↦ by
      simp only [ht, ↓reduceDIte]; infer_instance⟩

private lemma hellingerIntegral_eq_lintegral_rnDeriv {Z : Type*} [MeasurableSpace Z]
    {μ ν : Measure Z} {α : ℝ} (hα : 0 < α) (h : α ≤ 1 ∨ μ ≪ ν) :
    InformationTheory.hellingerIntegral α μ ν = ∫⁻ z, μ.rnDeriv ν z ^ α ∂ν := by
  rcases le_or_gt α 1 with hle | hgt
  · exact InformationTheory.hellingerIntegral_of_pos_of_le_one hα hle _ _
  · exact InformationTheory.hellingerIntegral_of_one_lt_of_ac hgt (h.resolve_left hgt.not_ge)

private lemma hellingerIntegral_compProd_eq_lintegral {X Y : Type*}
    [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace.CountableOrCountablyGenerated X Y]
    (P Q : Measure X) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (κ η : Kernel X Y) [IsMarkovKernel κ] [IsMarkovKernel η]
    {α : ℝ} (hα : 0 < α) (hac : α ≤ 1 ∨ (P ≪ Q ∧ ∀ x : X, κ x ≪ η x)) :
    InformationTheory.hellingerIntegral α (P ⊗ₘ κ) (Q ⊗ₘ η) =
      ∫⁻ x, P.rnDeriv Q x ^ α * InformationTheory.hellingerIntegral α (κ x) (η x) ∂Q := by
  rw [hellingerIntegral_eq_lintegral_rnDeriv (Z := X × Y) hα
    (hac.imp id fun h ↦ h.1.compProd (Filter.Eventually.of_forall h.2))]
  calc ∫⁻ p, (P ⊗ₘ κ).rnDeriv (Q ⊗ₘ η) p ^ α ∂(Q ⊗ₘ η)
      = ∫⁻ p, P.rnDeriv Q p.1 ^ α * κ.rnDeriv η p.1 p.2 ^ α ∂(Q ⊗ₘ η) :=
        lintegral_congr_ae ((rnDeriv_measure_compProd P Q κ η).mono fun p hp ↦ by
          dsimp; rw [hp, ENNReal.mul_rpow_of_nonneg _ _ hα.le])
    _ = ∫⁻ x, ∫⁻ y, P.rnDeriv Q x ^ α * κ.rnDeriv η x y ^ α ∂(η x) ∂Q :=
        Measure.lintegral_compProd
          (((Measure.measurable_rnDeriv P Q).comp measurable_fst |>.pow_const α).mul
            ((Kernel.measurable_rnDeriv κ η).pow_const α))
    _ = ∫⁻ x, P.rnDeriv Q x ^ α * InformationTheory.hellingerIntegral α (κ x) (η x) ∂Q :=
        lintegral_congr fun x ↦ by
          have hm : Measurable (fun y : Y ↦ κ.rnDeriv η x y ^ α) :=
            ((Kernel.measurable_rnDeriv κ η).comp measurable_prodMk_left).pow_const α
          rw [lintegral_const_mul _ hm,
            hellingerIntegral_eq_lintegral_rnDeriv (Z := Y) hα (hac.imp id fun h ↦ h.2 x)]
          congr 1
          exact lintegral_congr_ae ((Kernel.rnDeriv_eq_rnDeriv_measure
            (κ := κ) (η := η) (a := x)).mono fun y hy ↦ by dsimp; rw [← hy])

private lemma hellingerIntegral_eq_ofReal_exp {Z : Type*} [MeasurableSpace Z]
    (μ ν : Measure Z) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {α : ℝ} (hα : 0 < α) (hα1 : α ≠ 1) {c : ℝ≥0∞} (hc : c ≠ ∞)
    (hle : InformationTheory.renyiDiv (ENNReal.ofReal α) μ ν ≤ c) :
    InformationTheory.hellingerIntegral α μ ν =
      ENNReal.ofReal (Real.exp ((α - 1) *
        (InformationTheory.renyiDiv (ENNReal.ofReal α) μ ν).toReal)) := by
  have h1 : ENNReal.ofReal α ≠ 1 := fun h ↦ hα1 (by simpa [hα.le] using congrArg ENNReal.toReal h)
  have hexp := InformationTheory.exp_mul_renyiDiv (μ := μ) (ν := ν)
    (ENNReal.ofReal_pos.2 hα).ne' h1 ENNReal.ofReal_ne_top
  rw [ENNReal.toReal_ofReal hα.le, ← EReal.coe_ennreal_toReal (ne_top_of_le_ne_top hc hle),
    ← EReal.coe_mul, EReal.exp_coe] at hexp
  exact hexp.symm

private lemma exp_le_hellingerIntegral_of_lt {Z : Type*} [MeasurableSpace Z]
    (μ ν : Measure Z) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {α : ℝ} (hα : 0 < α) (hlt : α < 1) {c : ℝ≥0∞} (hc : c ≠ ∞)
    (hle : InformationTheory.renyiDiv (ENNReal.ofReal α) μ ν ≤ c) :
    ENNReal.ofReal (Real.exp ((α - 1) * c.toReal)) ≤
      InformationTheory.hellingerIntegral α μ ν := by
  rw [hellingerIntegral_eq_ofReal_exp μ ν hα hlt.ne hc hle]
  exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (by nlinarith [ENNReal.toReal_mono hc hle]))

private lemma hellingerIntegral_le_exp_of_gt {Z : Type*} [MeasurableSpace Z]
    (μ ν : Measure Z) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {α : ℝ} (hgt : 1 < α) {c : ℝ≥0∞} (hc : c ≠ ∞)
    (hle : InformationTheory.renyiDiv (ENNReal.ofReal α) μ ν ≤ c) :
    InformationTheory.hellingerIntegral α μ ν ≤
      ENNReal.ofReal (Real.exp ((α - 1) * c.toReal)) := by
  rw [hellingerIntegral_eq_ofReal_exp μ ν (zero_lt_one.trans hgt) hgt.ne' hc hle]
  exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (by nlinarith [ENNReal.toReal_mono hc hle]))

private lemma ac_of_renyiDiv_le {Z : Type*} [MeasurableSpace Z] {μ ν : Measure Z}
    {α : ℝ} (hgt : 1 < α) {c : ℝ≥0∞} (hc : c ≠ ∞)
    (hle : InformationTheory.renyiDiv (ENNReal.ofReal α) μ ν ≤ c) : μ ≪ ν := by
  by_contra hnac
  have hR : InformationTheory.renyiDiv (ENNReal.ofReal α) μ ν = ∞ := by
    rw [InformationTheory.renyiDiv_ofReal (zero_lt_one.trans hgt) hgt.ne',
      InformationTheory.hellingerIntegral_of_one_lt_of_not_ac hgt hnac, ENNReal.log_top,
      EReal.coe_mul_top_of_pos (inv_pos.2 (sub_pos.2 hgt)), EReal.toENNReal_top]
  exact hc (top_unique (hR ▸ hle))

/-- **Two-step adaptive Rényi divergence composition**: on spaces satisfying
`CountableOrCountablyGenerated X Y`, for $\alpha > 0$, if $D_\alpha(P \Vert Q) \le c_1$ and
$D_\alpha(\kappa(x) \Vert \eta(x)) \le c_2$ for all $x \in X$, then
$D_\alpha(P \otimes_m \kappa \Vert Q \otimes_m \eta) \le c_1 + c_2$. -/
theorem renyiDiv_compProd_le_add {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace.CountableOrCountablyGenerated X Y]
    (P Q : Measure X) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (κ η : Kernel X Y) [IsMarkovKernel κ] [IsMarkovKernel η]
    {α : ℝ} (hα : 0 < α) {c₁ c₂ : ℝ≥0∞}
    (hPQ : InformationTheory.renyiDiv (ENNReal.ofReal α) P Q ≤ c₁)
    (hκη : ∀ x : X, InformationTheory.renyiDiv (ENNReal.ofReal α) (κ x) (η x) ≤ c₂) :
    InformationTheory.renyiDiv (ENNReal.ofReal α) (P ⊗ₘ κ) (Q ⊗ₘ η) ≤ c₁ + c₂ := by
  by_cases hc₁ : c₁ = ∞; · rw [hc₁, top_add]; exact le_top
  by_cases hc₂ : c₂ = ∞; · rw [hc₂, add_top]; exact le_top
  rcases eq_or_ne α 1 with rfl | hα1
  · simp_rw [ENNReal.ofReal_one, InformationTheory.renyiDiv_one] at hPQ hκη ⊢
    rw [TauCeti.klDiv_compProd_eq_add_lintegral]
    exact (add_le_add hPQ (lintegral_mono hκη)).trans_eq (by simp)
  · set r₁ := c₁.toReal; set r₂ := c₂.toReal
    have hc₁₂ : c₁ + c₂ = ENNReal.ofReal (r₁ + r₂) := by
      rw [← ENNReal.ofReal_toReal hc₁, ← ENNReal.ofReal_toReal hc₂,
        ← ENNReal.ofReal_add ENNReal.toReal_nonneg ENNReal.toReal_nonneg]
    have hM_mul : ENNReal.ofReal (Real.exp ((α - 1) * r₁)) *
        ENNReal.ofReal (Real.exp ((α - 1) * r₂)) =
        ENNReal.ofReal (Real.exp ((α - 1) * (r₁ + r₂))) := by
      rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]; congr 2; ring
    rcases lt_or_gt_of_ne hα1 with hlt | hgt
    · have hH_prod : ENNReal.ofReal (Real.exp ((α - 1) * (r₁ + r₂))) ≤
          InformationTheory.hellingerIntegral α (P ⊗ₘ κ) (Q ⊗ₘ η) := by
        rw [hellingerIntegral_compProd_eq_lintegral P Q κ η hα (Or.inl hlt.le), ← hM_mul]
        calc ENNReal.ofReal (Real.exp ((α - 1) * r₁)) * ENNReal.ofReal (Real.exp ((α - 1) * r₂))
            ≤ InformationTheory.hellingerIntegral α P Q *
                ENNReal.ofReal (Real.exp ((α - 1) * r₂)) := by
              gcongr; exact exp_le_hellingerIntegral_of_lt P Q hα hlt hc₁ hPQ
          _ = ∫⁻ x, P.rnDeriv Q x ^ α * ENNReal.ofReal (Real.exp ((α - 1) * r₂)) ∂Q := by
              rw [InformationTheory.hellingerIntegral_of_pos_of_le_one hα hlt.le,
                ← lintegral_mul_const _ ((Measure.measurable_rnDeriv P Q).pow_const α)]
          _ ≤ ∫⁻ x, P.rnDeriv Q x ^ α * InformationTheory.hellingerIntegral α (κ x) (η x) ∂Q :=
              lintegral_mono fun x ↦ mul_le_mul_of_nonneg_left
                (exp_le_hellingerIntegral_of_lt (κ x) (η x) hα hlt hc₂ (hκη x)) zero_le
      rw [InformationTheory.renyiDiv_ofReal hα hlt.ne, hc₁₂,
        show ((α - 1)⁻¹ : ℝ) = -((1 - α)⁻¹ : ℝ) by rw [← inv_neg, neg_sub],
        EReal.coe_neg, neg_mul, ← mul_neg]
      refine (EReal.toENNReal_le_toENNReal (mul_le_mul_of_nonneg_left
        (EReal.neg_le_neg_iff.2 (ENNReal.log_monotone hH_prod))
        (EReal.coe_nonneg.2 (inv_pos.2 (sub_pos.2 hlt)).le))).trans_eq ?_
      rw [ENNReal.log_ofReal_of_pos (Real.exp_pos _), Real.log_exp, ← EReal.coe_neg,
        ← EReal.coe_mul, show (1 - α)⁻¹ * -((α - 1) * (r₁ + r₂)) = r₁ + r₂ by
          have hsub : 1 - α ≠ 0 := (sub_pos.2 hlt).ne'; field_simp [hsub]; ring,
        EReal.real_coe_toENNReal]
    · have hH_prod : InformationTheory.hellingerIntegral α (P ⊗ₘ κ) (Q ⊗ₘ η) ≤
          ENNReal.ofReal (Real.exp ((α - 1) * (r₁ + r₂))) := by
        rw [hellingerIntegral_compProd_eq_lintegral P Q κ η hα
          (Or.inr ⟨ac_of_renyiDiv_le hgt hc₁ hPQ,
            fun x ↦ ac_of_renyiDiv_le hgt hc₂ (hκη x)⟩), ← hM_mul]
        calc ∫⁻ x, P.rnDeriv Q x ^ α * InformationTheory.hellingerIntegral α (κ x) (η x) ∂Q
            ≤ ∫⁻ x, P.rnDeriv Q x ^ α * ENNReal.ofReal (Real.exp ((α - 1) * r₂)) ∂Q :=
              lintegral_mono fun x ↦ mul_le_mul_of_nonneg_left
                (hellingerIntegral_le_exp_of_gt (κ x) (η x) hgt hc₂ (hκη x)) zero_le
          _ = InformationTheory.hellingerIntegral α P Q *
                ENNReal.ofReal (Real.exp ((α - 1) * r₂)) := by
              rw [lintegral_mul_const _ ((Measure.measurable_rnDeriv P Q).pow_const α),
                InformationTheory.hellingerIntegral_of_one_lt_of_ac hgt
                  (ac_of_renyiDiv_le hgt hc₁ hPQ)]
          _ ≤ ENNReal.ofReal (Real.exp ((α - 1) * r₁)) *
                ENNReal.ofReal (Real.exp ((α - 1) * r₂)) := by
              gcongr; exact hellingerIntegral_le_exp_of_gt P Q hgt hc₁ hPQ
      rw [InformationTheory.renyiDiv_ofReal hα hgt.ne', hc₁₂]
      refine (EReal.toENNReal_le_toENNReal (mul_le_mul_of_nonneg_left (ENNReal.log_monotone hH_prod)
        (EReal.coe_nonneg.2 (inv_pos.2 (sub_pos.2 hgt)).le))).trans_eq ?_
      rw [ENNReal.log_ofReal_of_pos (Real.exp_pos _), Real.log_exp, ← EReal.coe_mul, ← mul_assoc,
        inv_mul_cancel₀ (sub_pos.2 hgt).ne', one_mul, EReal.real_coe_toENNReal]

/-- **$T$-step adaptive RDP composition for DP-SGD with Gaussian noise (Section 6.3)**: if each
step's transcript-dependent encoding $e_t(m, \mathrm{hist})$ ($t < T$) is measurable with
$\|e_t(m, \mathrm{hist}) - e_t(l, \mathrm{hist})\|_2 \le C$, then for $C \ge 0$, $\sigma \ne 0$,
and $\alpha > 0$, `adaptiveGaussianDPSGDKernel T e he σ` is
$(\alpha, \alpha T C^2 / (2\sigma^2))$-RDP. -/
theorem isRenyiDPKernel_adaptiveGaussianDPSGDKernel [MeasurableSpace ι]
    [DiscreteMeasurableSpace ι] (T : ℕ)
    (e : ∀ t : ℕ, ι → (Fin t → EuclideanSpace ℝ (Fin d)) → EuclideanSpace ℝ (Fin d))
    (he : ∀ t < T, ∀ m : ι, Measurable (e t m)) {C σ α : ℝ}
    (hC : 0 ≤ C) (hσ : σ ≠ 0) (hα : 0 < α)
    (hsens : ∀ t < T, ∀ (m l : ι) (hist : Fin t → EuclideanSpace ℝ (Fin d)),
      ‖e t m hist - e t l hist‖ ≤ C) :
    IsRenyiDPKernel (adaptiveGaussianDPSGDKernel T e he σ) α
      (α * (T : ℝ) * C ^ 2 / (2 * σ ^ 2)) := by
  have hCsq : 0 ≤ C ^ 2 := by rw [sq]; exact mul_nonneg hC hC
  rw [isRenyiDPKernel_def]
  refine ⟨hα, div_nonneg (mul_nonneg (mul_nonneg hα.le (Nat.cast_nonneg T)) hCsq)
    (by positivity), fun m l ↦ ?_⟩
  induction T with
  | zero =>
    rw [adaptiveGaussianDPSGDKernel_zero, adaptiveGaussianDPSGDKernel_zero,
      InformationTheory.renyiDiv_self]; exact zero_le
  | succ T ih =>
    have hprev := ih (fun t ht ↦ he t (Nat.lt_succ_of_lt ht))
      (fun t ht ↦ hsens t (Nat.lt_succ_of_lt ht))
    have hstep : ∀ hist : Fin T → EuclideanSpace ℝ (Fin d),
        InformationTheory.renyiDiv (ENNReal.ofReal α)
          (adaptiveGaussianStepKernel (e T m) (he T (Nat.lt_succ_self T) m) σ hist)
          (adaptiveGaussianStepKernel (e T l) (he T (Nat.lt_succ_self T) l) σ hist) ≤
          ENNReal.ofReal (α * C ^ 2 / (2 * σ ^ 2)) := fun hist ↦ by
      rw [adaptiveGaussianStepKernel_apply, adaptiveGaussianStepKernel_apply,
        InformationTheory.renyiDiv_multivariateGaussian_smul_one (e T m hist) (e T l hist) hσ hα]
      exact ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (norm_nonneg _) (hsens T (Nat.lt_succ_self T) m l hist) 2) hα.le)
        (by positivity))
    have hsum : ENNReal.ofReal (α * (T : ℝ) * C ^ 2 / (2 * σ ^ 2)) +
        ENNReal.ofReal (α * C ^ 2 / (2 * σ ^ 2)) =
        ENNReal.ofReal (α * ((T + 1 : ℕ) : ℝ) * C ^ 2 / (2 * σ ^ 2)) := by
      rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; congr 1; push_cast; ring
    rw [adaptiveGaussianDPSGDKernel_succ, adaptiveGaussianDPSGDKernel_succ]
    exact (InformationTheory.renyiDiv_map_le (ENNReal.ofReal α)
      (InformationTheory.measurable_snoc_uncurry T)).trans
        ((renyiDiv_compProd_le_add _ _ _ _ hα hprev hstep).trans_eq hsum)

/-- **End-to-end Fano advantage bound for $T$-step adaptive DP-SGD (Section 6.3)**:
for $|\iota| \ge 2$, $p^* < 1$, sensitivity $\le C$, $\sigma \ne 0$, and measurable $\hat{g}$,
$\mathrm{Adv}(p, \kappa_{\mathrm{DP-SGD}}^{\mathrm{adapt}}, \hat{g}) \le
\mathrm{fanoAdvantageBound}(p, T C^2 / (2\sigma^2))$. -/
theorem attackAdvantage_adaptiveGaussianDPSGDKernel_le_fanoAdvantageBound
    [Fintype ι] [Nonempty ι] [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
    (hcard : 2 ≤ Fintype.card ι) {p : PMF ι} (hp : baselineSuccessProb p < 1) (T : ℕ)
    (e : ∀ t : ℕ, ι → (Fin t → EuclideanSpace ℝ (Fin d)) → EuclideanSpace ℝ (Fin d))
    (he : ∀ t < T, ∀ m : ι, Measurable (e t m)) {C σ : ℝ} (hC : 0 ≤ C) (hσ : σ ≠ 0)
    (hsens : ∀ t < T, ∀ (m l : ι) (hist : Fin t → EuclideanSpace ℝ (Fin d)),
      ‖e t m hist - e t l hist‖ ≤ C)
    {gHat : (Fin T → EuclideanSpace ℝ (Fin d)) → ι} (hg : Measurable gHat) :
    attackAdvantage p (adaptiveGaussianDPSGDKernel T e he σ) gHat ≤
      fanoAdvantageBound p ((T : ℝ) * C ^ 2 / (2 * σ ^ 2)) := by
  have hRDP := isRenyiDPKernel_adaptiveGaussianDPSGDKernel T e he hC hσ zero_lt_one hsens
  rw [one_mul] at hRDP
  exact attackAdvantage_le_fanoAdvantageBound hcard hp _ (hRDP.isMutualInfoDP le_rfl p) hg

/-- **Randomized-adversary Fano advantage bound for $T$-step adaptive DP-SGD (Section 6.3)**:
for $|\iota| \ge 2$, $p^* < 1$, sensitivity $\le C$, $\sigma \ne 0$, and Markov kernel
$\mathrm{adv}$, $\mathrm{Adv}(p, \kappa_{\mathrm{DP-SGD}}^{\mathrm{adapt}}, \mathrm{adv}) \le
\mathrm{fanoAdvantageBound}(p, T C^2 / (2\sigma^2))$. -/
theorem randAttackAdvantage_adaptiveGaussianDPSGDKernel_le_fanoAdvantageBound
    [Fintype ι] [Nonempty ι] [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
    (hcard : 2 ≤ Fintype.card ι) {p : PMF ι} (hp : baselineSuccessProb p < 1) (T : ℕ)
    (e : ∀ t : ℕ, ι → (Fin t → EuclideanSpace ℝ (Fin d)) → EuclideanSpace ℝ (Fin d))
    (he : ∀ t < T, ∀ m : ι, Measurable (e t m)) {C σ : ℝ} (hC : 0 ≤ C) (hσ : σ ≠ 0)
    (hsens : ∀ t < T, ∀ (m l : ι) (hist : Fin t → EuclideanSpace ℝ (Fin d)),
      ‖e t m hist - e t l hist‖ ≤ C)
    (adv : Kernel (Fin T → EuclideanSpace ℝ (Fin d)) ι) [IsMarkovKernel adv] :
    randAttackAdvantage p (adaptiveGaussianDPSGDKernel T e he σ) adv ≤
      fanoAdvantageBound p ((T : ℝ) * C ^ 2 / (2 * σ ^ 2)) := by
  have hRDP := isRenyiDPKernel_adaptiveGaussianDPSGDKernel T e he hC hσ zero_lt_one hsens
  rw [one_mul] at hRDP
  exact randAttackAdvantage_le_fanoAdvantageBound hcard hp _ (hRDP.isMutualInfoDP le_rfl p) adv

/-- **Non-degenerate joint-hypothesis witness for $T$-step DP-SGD Gaussian composition
(Section 6.3)** ($T = 2$, $d = 2$, $\iota = \mathrm{Fin}\,3$, $\sigma = 1$): verifies
$p^* < 1$, $0 < \Delta_t \le 1$, $(2, 2 \cdot 2 / 2)$-RDP of `gaussianMechanismPiKernel e 1`, and
a non-vacuous Fano advantage bound strictly below $1$. -/
theorem dpsgd_gaussian_pi_witness :
    ∃ (p : PMF (Fin 3)) (e : Fin 2 → Fin 3 → EuclideanSpace ℝ (Fin 2))
      (gHat : (Fin 2 → EuclideanSpace ℝ (Fin 2)) → Fin 3),
      2 ≤ Fintype.card (Fin 3) ∧ baselineSuccessProb p < 1 ∧
      (∀ t : Fin 2, 0 < l2Sensitivity (e t) ∧ l2Sensitivity (e t) ≤ 1) ∧
      Measurable gHat ∧ IsRenyiDPKernel (gaussianMechanismPiKernel e 1) 2 (2 * 2 / 2) ∧
      attackAdvantage p (gaussianMechanismPiKernel e 1) gHat ≤
        fanoAdvantageBound p ((2 : ℕ) / (2 * (1 : ℝ) ^ 2)) ∧
      fanoAdvantageBound p ((2 : ℕ) / (2 * (1 : ℝ) ^ 2)) < 1 := by
  let p : PMF (Fin 3) := PMF.uniformFintype (Fin 3)
  let e : Fin 2 → Fin 3 → EuclideanSpace ℝ (Fin 2) :=
    fun t m ↦ EuclideanSpace.single t ((m.1 : ℝ) / 2)
  let gHat : (Fin 2 → EuclideanSpace ℝ (Fin 2)) → Fin 3 :=
    fun y ↦ if (1 / 4 : ℝ) ≤ y 0 0 then 1 else 0
  have hcard : 2 ≤ Fintype.card (Fin 3) := by decide
  have hbase : baselineSuccessProb p = (3 : ℝ)⁻¹ := by simp [p]
  have hp : baselineSuccessProb p < 1 := by rw [hbase]; norm_num
  have hsens_le : ∀ t : Fin 2, l2Sensitivity (e t) ≤ 1 := fun t ↦ by
    rw [l2Sensitivity_def]
    refine Finset.sup'_le Finset.univ_nonempty _ fun ⟨m, l⟩ _ ↦ ?_
    have hdiff : e t m - e t l = EuclideanSpace.single t ((m.1 : ℝ) / 2 - (l.1 : ℝ) / 2) := by
      ext i; fin_cases t <;> fin_cases i <;> simp [e]
    rw [hdiff, PiLp.norm_single, Real.norm_eq_abs]; fin_cases m <;> fin_cases l <;> norm_num
  have hsens_pos : ∀ t : Fin 2, 0 < l2Sensitivity (e t) := fun t ↦ by
    have hdiff : e t 2 - e t 0 = EuclideanSpace.single t 1 := by
      ext i; fin_cases t <;> fin_cases i <;> simp [e]
    have hnorm : ‖e t 2 - e t 0‖ = 1 := by rw [hdiff, PiLp.norm_single, Real.norm_eq_abs]; norm_num
    exact (hnorm ▸ zero_lt_one).trans_le (norm_sub_le_l2Sensitivity (e t) 2 0)
  have hg : Measurable gHat :=
    Measurable.ite (measurableSet_le measurable_const (by fun_prop))
      measurable_const measurable_const
  have hRDP : IsRenyiDPKernel (gaussianMechanismPiKernel e 1) 2 (2 * 2 / 2) := by
    have h := isRenyiDPKernel_dpsgd_gaussian_pi e (σ := 1) (α := 2) one_ne_zero zero_lt_two hsens_le
    norm_num at h ⊢; exact h
  have h1_lt_log3 : (1 : ℝ) < Real.log 3 := by
    have h6 := pow_lt_pow_left₀ (Real.exp_bound_div_one_sub_of_interval' (x := 1 / 6)
      (by norm_num) (by norm_num)) (Real.exp_pos _).le (by norm_num : 6 ≠ 0)
    rw [← Real.exp_nat_mul] at h6
    have hexp : Real.exp 1 < 3 := by norm_num at h6; linarith
    exact (Real.log_exp 1).symm ▸ Real.log_lt_log (Real.exp_pos 1) hexp
  have hfano_lt : fanoAdvantageBound p ((2 : ℕ) / (2 * (1 : ℝ) ^ 2)) < 1 := by
    have hH : InformationTheory.pmfShannonEntropyReal p = Real.log 3 := by
      simpa [p] using (InformationTheory.pmfShannonEntropyReal_eq_log_card_iff p).2 rfl
    rw [show ((2 : ℕ) : ℝ) / (2 * (1 : ℝ) ^ 2) = 1 by norm_num,
      fanoAdvantageBound_of_lt (by rw [hH]; exact h1_lt_log3), advantageFromError_def, hH]
    have ht_pos : 0 < fanoMinError (Real.log 3) 1 (Fintype.card (Fin 3)) :=
      fanoMinError_pos hcard h1_lt_log3 (by rw [Fintype.card_fin]; norm_num)
    rw [div_lt_one (sub_pos.2 hp)]; linarith
  exact ⟨p, e, gHat, hcard, hp, fun t ↦ ⟨hsens_pos t, hsens_le t⟩, hg, hRDP,
    attackAdvantage_dpsgd_gaussian_pi_le_fanoAdvantageBound hcard hp e one_ne_zero hsens_le hg,
    hfano_lt⟩

end DPSGDGaussianComposition

end Papers.arxiv_2210_13662

end
