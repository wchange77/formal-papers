module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lei You, "Epistemic Throughput: Fundamental
   Limits of Attention-Constrained Inference", arXiv:2602.09127 (v1),
   https://arxiv.org/abs/2602.09127v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Statistics.Sequential.InformationBound
public import Papers.arxiv_2602_09127.Defs

import TauCeti.InformationTheory.KullbackLeibler.ChainRule
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Bayesian Posteriors, Gibbs Log-Loss Optimality, and Information Calculus

Prior probability mass functions, Radon–Nikodym regular Bayesian posteriors on arbitrary measurable
observation spaces, Gibbs cross-entropy optimality for base-$2$ expected and population log-loss
risk, the entropy–log-loss–mutual-information identity, data processing and prefix chain rules for
conditional mutual information, product entropy of independent tuples, and Bayesian screening score
conditional-expectation and binary-KL identities for `arXiv:2602.09127v1`.

## Main declarations

- `Papers.arxiv_2602_09127.priorPMF`, `bayesPosterior`, `bayesPosteriorKernel`: prior `PMF`,
  Radon–Nikodym regular posterior `PMF`, and posterior Markov kernel.
- `Papers.arxiv_2602_09127.expectedLogLossENNReal_eq_lintegral_pmfCrossEntropy`,
  `expectedLogLossENNReal_bayesPosterior_le`, `bayesLogLoss_eq_integral_pmfEntropyBits`,
  `sum_bayesLogLoss_div_le_populationLogLossRisk`, `populationLogLossRisk_bayesPosterior`: Gibbs
  optimality of `bayesPosterior` for single-decoder and multi-decoder population log-loss.
- `Papers.arxiv_2602_09127.mutualInfoRV_ne_top_left`,
  `entropyBits_sub_bayesLogLoss_eq_mutualInfoBits`, `bayesLogLoss_le_comp`,
  `condMutualInfoBits_chainRule_fin`, `entropyBits_pi_eq_sum`: mutual-information log-loss gap,
  post-processing monotonicity, finite chain rule, and independent tuple entropy additivity.
- `Papers.arxiv_2602_09127.bayesScore_ae_eq_bayesPosterior_true`,
  `integral_indicator_true_mul_eq_bayesScore`, `integral_bayesScore_eq`,
  `screeningQuality_eq_integral_binaryKLDiv`: conditional-expectation and binary-KL identities.

## Source correspondence

- `sections/system_model.tex`: `\label{eq:risk-pop}` (lines 51–60) and `\label{asmp:screening}`.
- `sections/theory.tex` and `sections/appendices.tex`: `\label{asmp:decoupled-claims}`, and
  `\label{thm:score-achievability}`.

## Formalization Notes

None in this module; see `README.md#formalization-notes` for paper-wide source notes.
-/

public section

namespace Papers.arxiv_2602_09127

open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal NNReal

private lemma funext_sum_indicator_preimage {α ι M : Type*} [Fintype ι] [AddCommMonoid M]
    (X : α → ι) (f : ι → α → M) :
    (fun a ↦ f (X a) a) = fun a ↦ ∑ i : ι, (X ⁻¹' {i}).indicator (f i) a := by
  classical ext a; symm; rw [Finset.sum_eq_single (X a)] <;>
    [simp; exact fun _ _ hne ↦ Set.indicator_of_notMem (by simpa using hne.symm) _;
      exact fun h ↦ absurd (Finset.mem_univ _) h]

/-! ### 1. Finite-target prior PMF, regular Bayesian posterior, and Gibbs optimality -/

section PriorPMF

variable {Ω 𝓣 : Type*} [MeasurableSpace Ω] [Fintype 𝓣] [MeasurableSpace 𝓣]

private lemma sum_fiber_measure_eq [MeasurableSingletonClass 𝓣] (P : Measure Ω) {Θ : Ω → 𝓣}
    (hΘ : Measurable Θ) (S : Set Ω) : ∑ θ : 𝓣, P ({ω | Θ ω = θ} ∩ S) = P S := by
  have hm : ∀ θ : 𝓣, MeasurableSet {ω | Θ ω = θ} := fun θ ↦ hΘ (measurableSet_singleton θ)
  have hdisj : Set.PairwiseDisjoint (↑(Finset.univ : Finset 𝓣)) (fun θ : 𝓣 ↦ {ω | Θ ω = θ}) :=
    fun _ _ _ _ hne ↦ Set.disjoint_left.2 fun _ h₁ h₂ ↦ hne (h₁.symm.trans h₂)
  have h := measure_biUnion_finset (μ := P.restrict S) hdisj fun θ _ ↦ hm θ
  rw [(show (⋃ θ ∈ (Finset.univ : Finset 𝓣), {ω | Θ ω = θ}) = Set.univ by ext; simp),
    Measure.restrict_apply_univ] at h
  exact h.symm ▸ Finset.sum_congr rfl fun θ _ ↦ (Measure.restrict_apply (hm θ)).symm

/-- Prior probability mass function $P_\Theta(\theta) = \mathbb{P}(\Theta = \theta)$. -/
noncomputable def priorPMF [MeasurableSingletonClass 𝓣] (P : Measure Ω) [IsProbabilityMeasure P]
    (Θ : Ω → 𝓣) (hΘ : Measurable Θ) : PMF 𝓣 :=
  PMF.ofFintype (fun θ ↦ P {ω | Θ ω = θ}) (by simpa using sum_fiber_measure_eq P hΘ Set.univ)

lemma priorPMF_def [MeasurableSingletonClass 𝓣] (P : Measure Ω) [IsProbabilityMeasure P]
    (Θ : Ω → 𝓣) (hΘ : Measurable Θ) : priorPMF P Θ hΘ = PMF.ofFintype (fun θ ↦ P {ω | Θ ω = θ})
      (by simpa using sum_fiber_measure_eq P hΘ Set.univ) := by rfl

@[simp] theorem priorPMF_apply [MeasurableSingletonClass 𝓣] (P : Measure Ω) [IsProbabilityMeasure P]
    (Θ : Ω → 𝓣) (hΘ : Measurable Θ) (θ : 𝓣) : priorPMF P Θ hΘ θ = P {ω | Θ ω = θ} := by rfl

@[simp] theorem priorPMF_toMeasure [MeasurableSingletonClass 𝓣] (P : Measure Ω)
    [IsProbabilityMeasure P] (Θ : Ω → 𝓣) (hΘ : Measurable Θ) :
    (priorPMF P Θ hΘ).toMeasure = P.map Θ := by
  ext A hA
  rw [PMF.toMeasure_apply_fintype, Measure.map_apply hΘ hA, ← sum_fiber_measure_eq P hΘ (Θ ⁻¹' A)]
  refine Finset.sum_congr rfl fun θ _ ↦ ?_
  by_cases hθ : θ ∈ A
  · rw [Set.indicator_of_mem hθ, priorPMF_apply, Set.inter_eq_left.2 fun ω hω ↦ by
      rw [Set.mem_preimage]; rw [Set.mem_ofPred_eq] at hω; rwa [hω]]
  · have hemp : {ω | Θ ω = θ} ∩ Θ ⁻¹' A = ∅ := by
      ext ω; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_preimage,
        Set.mem_empty_iff_false, iff_false, not_and]; rintro rfl; exact hθ
    rw [Set.indicator_of_notMem hθ, hemp, measure_empty]

@[simp] theorem pmfEntropyBits_priorPMF [MeasurableSingletonClass 𝓣] (P : Measure Ω)
    [IsProbabilityMeasure P] (Θ : Ω → 𝓣) (hΘ : Measurable Θ) :
    pmfEntropyBits (priorPMF P Θ hΘ) = entropyBits Θ P := by
  rw [pmfEntropyBits_def, entropyBits_def, shannonEntropyRVReal_def, ← priorPMF_toMeasure P Θ hΘ,
    shannonEntropyReal_toMeasure]

/-- Base-$2$ discrete Shannon entropy of a finite-valued random variable is nonnegative. -/
theorem entropyBits_nonneg (P : Measure Ω) [IsProbabilityMeasure P] (Θ : Ω → 𝓣) :
    0 ≤ entropyBits Θ P := by
  rw [entropyBits_def, shannonEntropyRVReal_def]
  exact div_nonneg (shannonEntropyReal_nonneg _) (Real.log_nonneg (by norm_num))

end PriorPMF

section BayesPosteriorBase

variable {Ω 𝓣 𝓦 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝓦]

/-- Regular Bayesian posterior $w \mapsto \mathbb{P}(\Theta = \cdot \mid W = w)$ constructed via
Radon–Nikodym derivatives of $((P \upharpoonright \{\Theta = \theta\})_\# W)$ with respect to
$P_\# W$, falling back to `PMF.uniformFintype 𝓣` off the normalized locus. -/
noncomputable def bayesPosterior [Fintype 𝓣] [Nonempty 𝓣] (P : Measure Ω) (Θ : Ω → 𝓣)
    (W : Ω → 𝓦) (w : 𝓦) : PMF 𝓣 := by
  classical
  exact if h : (∀ θ : 𝓣, ((P.restrict {ω | Θ ω = θ}).map W).rnDeriv (P.map W) w ≠ ⊤) ∧
      ∑ θ : 𝓣, ((P.restrict {ω | Θ ω = θ}).map W).rnDeriv (P.map W) w = 1
    then PMF.ofFintype (fun θ ↦ ((P.restrict {ω | Θ ω = θ}).map W).rnDeriv (P.map W) w) h.2
    else PMF.uniformFintype 𝓣

lemma bayesPosterior_def [Fintype 𝓣] [Nonempty 𝓣] (P : Measure Ω) (Θ : Ω → 𝓣) (W : Ω → 𝓦)
    (w : 𝓦) : bayesPosterior P Θ W w = by
      classical
      exact if h : (∀ θ : 𝓣, ((P.restrict {ω | Θ ω = θ}).map W).rnDeriv (P.map W) w ≠ ⊤) ∧
          ∑ θ : 𝓣, ((P.restrict {ω | Θ ω = θ}).map W).rnDeriv (P.map W) w = 1
        then PMF.ofFintype (fun θ ↦ ((P.restrict {ω | Θ ω = θ}).map W).rnDeriv (P.map W) w) h.2
        else PMF.uniformFintype 𝓣 := by rfl

/-- `bayesPosterior P Θ W` is a measurable predictor on any measurable observation space. -/
theorem isMeasurablePredictor_bayesPosterior [Fintype 𝓣] [Nonempty 𝓣] (P : Measure Ω)
    (Θ : Ω → 𝓣) (W : Ω → 𝓦) : IsMeasurablePredictor (bayesPosterior P Θ W) := by
  classical
  let r : 𝓣 → 𝓦 → ℝ≥0∞ := fun θ ↦ ((P.restrict {ω | Θ ω = θ}).map W).rnDeriv (P.map W)
  have hmr : ∀ θ, Measurable (r θ) := fun _ ↦ Measure.measurable_rnDeriv _ _
  have h1 : MeasurableSet {w : 𝓦 | ∀ θ' : 𝓣, r θ' w ≠ ⊤} := by
    rw [show {w : 𝓦 | ∀ θ' : 𝓣, r θ' w ≠ ⊤} = ⋂ θ' : 𝓣, r θ' ⁻¹' {(⊤ : ℝ≥0∞)}ᶜ by ext; simp]
    exact MeasurableSet.iInter fun θ' ↦ hmr θ' (measurableSet_singleton _).compl
  have h2 : MeasurableSet {w : 𝓦 | ∑ θ' : 𝓣, r θ' w = 1} :=
    (Finset.measurable_sum Finset.univ fun θ' _ ↦ hmr θ') (measurableSet_singleton 1)
  refine isMeasurablePredictor_iff.2 fun θ ↦ ?_
  rw [show (fun w ↦ bayesPosterior P Θ W w θ) = Set.piecewise
      ({w | ∀ θ', r θ' w ≠ ⊤} ∩ {w | ∑ θ', r θ' w = 1}) (r θ)
      (fun _ ↦ (Fintype.card 𝓣 : ℝ≥0∞)⁻¹) by
    ext w; rw [bayesPosterior_def]
    by_cases hw : (∀ θ', r θ' w ≠ ⊤) ∧ ∑ θ', r θ' w = 1 <;>
      simp [Set.piecewise, Set.mem_inter_iff, r, hw]]
  exact Measurable.piecewise (h1.inter h2) (hmr θ) measurable_const

private lemma measurable_pmfShannonEntropyReal_bayesPosterior [Fintype 𝓣] [Nonempty 𝓣]
    (P : Measure Ω) (Θ : Ω → 𝓣) (W : Ω → 𝓦) :
    Measurable fun w ↦ pmfShannonEntropyReal (bayesPosterior P Θ W w) := by
  simp_rw [pmfShannonEntropyReal_def]
  exact Finset.measurable_sum Finset.univ fun θ _ ↦ Real.continuous_negMulLog.measurable.comp
    (isMeasurablePredictor_iff.1 (isMeasurablePredictor_bayesPosterior P Θ W) θ).ennreal_toReal

private lemma measurable_bayesPosterior_indicator [Fintype 𝓣] [Nonempty 𝓣] (P : Measure Ω)
    (Θ : Ω → 𝓣) (W : Ω → 𝓦) (B : Set 𝓣) (θ : 𝓣) :
    Measurable fun w ↦ B.indicator (fun t ↦ bayesPosterior P Θ W w t) θ := by
  by_cases hθ : θ ∈ B
  · simpa [hθ] using isMeasurablePredictor_iff.1 (isMeasurablePredictor_bayesPosterior P Θ W) θ
  · simp [hθ]

private lemma restrict_map_ac_map (P : Measure Ω) (Θ : Ω → 𝓣) {W : Ω → 𝓦} (hW : Measurable W)
    (θ : 𝓣) : (P.restrict {ω | Θ ω = θ}).map W ≪ P.map W :=
  Measure.AbsolutelyContinuous.mk fun A _ h0 ↦
    nonpos_iff_eq_zero.1 (h0 ▸ (Measure.map_mono Measure.restrict_le_self hW) A)

/-- `bayesLogLoss` is at most the real expected log-loss of any finite-risk measurable predictor. -/
theorem bayesLogLoss_le_toReal_expectedLogLossENNReal (P : Measure Ω) (Θ : Ω → 𝓣) (W : Ω → 𝓦)
    {q : 𝓦 → PMF 𝓣} (hq : IsMeasurablePredictor q) (hfin : expectedLogLossENNReal P Θ W q ≠ ⊤) :
    bayesLogLoss P Θ W ≤ (expectedLogLossENNReal P Θ W q).toReal := by
  rw [bayesLogLoss_def]; exact ENNReal.toReal_mono hfin (iInf₂_le q hq)

/-- `bayesLogLoss` is nonnegative everywhere. -/
theorem bayesLogLoss_nonneg (P : Measure Ω) (Θ : Ω → 𝓣) (W : Ω → 𝓦) : 0 ≤ bayesLogLoss P Θ W := by
  rw [bayesLogLoss_def]; exact ENNReal.toReal_nonneg

/-- Population-average log-loss risk across $N > 0$ decoders is bounded below by the average of
per-decoder Bayes log-losses. -/
theorem sum_bayesLogLoss_div_le_populationLogLossRisk {N : ℕ} (hN : 0 < N) (P : Measure Ω)
    (Θ : Ω → 𝓣) (W : Fin N → Ω → 𝓦) {q : Fin N → 𝓦 → PMF 𝓣}
    (hq : ∀ j : Fin N, IsMeasurablePredictor (q j))
    (hfin : populationLogLossRiskENNReal P Θ W q ≠ ⊤) :
    (∑ j : Fin N, bayesLogLoss P Θ (W j)) / (N : ℝ) ≤ populationLogLossRisk P Θ W q := by
  rw [populationLogLossRisk_def, populationLogLossRiskENNReal_def]
  rw [populationLogLossRiskENNReal_def] at hfin
  have hsum : ∑ j, expectedLogLossENNReal P Θ (W j) (q j) ≠ ⊤ := fun htop ↦
    hfin (by rw [htop, ENNReal.top_div_of_ne_top (ENNReal.natCast_ne_top N)])
  have hj : ∀ j, expectedLogLossENNReal P Θ (W j) (q j) ≠ ⊤ := fun j ↦ ne_top_of_le_ne_top hsum
    (Finset.single_le_sum (f := fun k ↦ expectedLogLossENNReal P Θ (W k) (q k))
      (fun _ _ ↦ by positivity) (Finset.mem_univ j))
  rw [ENNReal.toReal_div, ENNReal.toReal_natCast, ENNReal.toReal_sum fun j _ ↦ hj j,
    div_le_div_iff_of_pos_right (Nat.cast_pos.2 hN)]
  exact Finset.sum_le_sum fun j _ ↦
    bayesLogLoss_le_toReal_expectedLogLossENNReal P Θ (W j) (hq j) (hj j)

end BayesPosteriorBase

section DisintegrationAndGibbs

variable {Ω 𝓣 𝓦 : Type*} [MeasurableSpace Ω] [Fintype 𝓣] [MeasurableSpace 𝓣]
  [MeasurableSingletonClass 𝓣]

private lemma expectedLogLossENNReal_const_priorPMF (P : Measure Ω) [IsProbabilityMeasure P]
    {Θ : Ω → 𝓣} (hΘ : Measurable Θ) (W : Ω → 𝓦) :
    expectedLogLossENNReal P Θ W (fun _ ↦ priorPMF P Θ hΘ) = ENNReal.ofReal (entropyBits Θ P) := by
  rw [expectedLogLossENNReal_def, ← lintegral_map
      (f := fun θ : 𝓣 ↦ (-ENNReal.log (priorPMF P Θ hΘ θ)).toENNReal) Measurable.of_discrete hΘ,
    ← priorPMF_toMeasure P Θ hΘ, lintegral_fintype,
    show (∑ θ : 𝓣, (-ENNReal.log (priorPMF P Θ hΘ θ)).toENNReal *
        (priorPMF P Θ hΘ).toMeasure {θ}) = pmfShannonEntropy (priorPMF P Θ hΘ) by
      rw [← pmfCrossEntropy_self, pmfCrossEntropy_def, tsum_fintype]
      exact Finset.sum_congr rfl fun θ _ ↦ by
        rw [(priorPMF P Θ hΘ).toMeasure_apply_singleton θ (measurableSet_singleton θ), mul_comm],
    pmfShannonEntropy_eq_ofReal_pmfShannonEntropyReal,
    ← ENNReal.ofReal_div_of_pos (Real.log_pos (by norm_num)), ← pmfEntropyBits_def,
    pmfEntropyBits_priorPMF]

variable [MeasurableSpace 𝓦]

/-- The finite sum of fiber-restricted pushforward laws of $W$ recovers $P_\# W$. -/
theorem sum_restrict_map_eq_map (P : Measure Ω) {Θ : Ω → 𝓣} {W : Ω → 𝓦}
    (hΘ : Measurable Θ) (hW : Measurable W) :
    ∑ θ : 𝓣, (P.restrict {ω | Θ ω = θ}).map W = P.map W := by
  ext A hA
  rw [← Measure.sum_fintype, Measure.sum_apply _ hA, tsum_fintype, Measure.map_apply hW hA,
    ← sum_fiber_measure_eq P hΘ (W ⁻¹' A)]
  exact Finset.sum_congr rfl fun _ _ ↦ by
    rw [Measure.map_apply hW hA, Measure.restrict_apply (hW hA), Set.inter_comm]

/-- Almost everywhere under $P_\# W$, the fiber Radon–Nikodym derivatives are finite and sum to $1$.
-/
theorem ae_rnDeriv_restrict_map_sum_eq_one (P : Measure Ω) [IsProbabilityMeasure P] {Θ : Ω → 𝓣}
    {W : Ω → 𝓦} (hΘ : Measurable Θ) (hW : Measurable W) :
    ∀ᵐ w ∂(P.map W), (∀ θ : 𝓣, ((P.restrict {ω | Θ ω = θ}).map W).rnDeriv (P.map W) w ≠ ⊤) ∧
      ∑ θ : 𝓣, ((P.restrict {ω | Θ ω = θ}).map W).rnDeriv (P.map W) w = 1 := by
  have hfin : ∀ᵐ w ∂(P.map W),
      ∀ θ : 𝓣, ((P.restrict {ω | Θ ω = θ}).map W).rnDeriv (P.map W) w ≠ ⊤ := by
    rw [ae_all_iff]; intro θ
    have _ : IsFiniteMeasure ((P.restrict {ω | Θ ω = θ}).map W) := Measure.isFiniteMeasure_map _ _
    exact (Measure.rnDeriv_lt_top _ _).mono fun _ hlt ↦ hlt.ne
  refine hfin.and (ae_eq_of_forall_setLIntegral_eq_of_sigmaFinite
    (Finset.measurable_sum Finset.univ fun _ _ ↦ Measure.measurable_rnDeriv _ _)
    measurable_const fun A hA _ ↦ ?_)
  rw [lintegral_finsetSum Finset.univ fun _ _ ↦ Measure.measurable_rnDeriv _ _]
  have htot := congrArg (fun μ : Measure 𝓦 ↦ μ A) (sum_restrict_map_eq_map P hΘ hW)
  rw [← Measure.sum_fintype, Measure.sum_apply _ hA, tsum_fintype] at htot
  rw [setLIntegral_one, ← htot]; refine Finset.sum_congr rfl fun θ _ ↦ ?_
  have _ : IsFiniteMeasure ((P.restrict {ω | Θ ω = θ}).map W) := Measure.isFiniteMeasure_map _ _
  exact Measure.setLIntegral_rnDeriv (restrict_map_ac_map P Θ hW θ) A

/-- Observing $W$ cannot increase expected log-loss beyond prior entropy $\mathrm{H}(\Theta)$. -/
theorem bayesLogLoss_le_entropyBits (P : Measure Ω) [IsProbabilityMeasure P] {Θ : Ω → 𝓣}
    (hΘ : Measurable Θ) (W : Ω → 𝓦) : bayesLogLoss P Θ W ≤ entropyBits Θ P := by
  have heq := expectedLogLossENNReal_const_priorPMF P hΘ W
  have hle := bayesLogLoss_le_toReal_expectedLogLossENNReal P Θ W
    (isMeasurablePredictor_const (priorPMF P Θ hΘ)) (heq ▸ ENNReal.ofReal_ne_top)
  rwa [heq, ENNReal.toReal_ofReal (entropyBits_nonneg P Θ)] at hle

section NonemptyTarget

variable [Nonempty 𝓣]

/-- Almost everywhere under $P_\# W$, `bayesPosterior P Θ W w θ` equals the fiber RN derivative. -/
theorem bayesPosterior_ae_eq_rnDeriv (P : Measure Ω) [IsProbabilityMeasure P] {Θ : Ω → 𝓣}
    {W : Ω → 𝓦} (hΘ : Measurable Θ) (hW : Measurable W) (θ : 𝓣) :
    (fun w ↦ bayesPosterior P Θ W w θ) =ᵐ[P.map W]
      ((P.restrict {ω | Θ ω = θ}).map W).rnDeriv (P.map W) := by
  filter_upwards [ae_rnDeriv_restrict_map_sum_eq_one P hΘ hW] with w hw
  classical rw [bayesPosterior_def, dite_eq_left hw]; rfl

/-- Set Lebesgue disintegration identity for `bayesPosterior`. -/
theorem lintegral_bayesPosterior_eq (P : Measure Ω) [IsProbabilityMeasure P] {Θ : Ω → 𝓣}
    {W : Ω → 𝓦} (hΘ : Measurable Θ) (hW : Measurable W) {A : Set 𝓦} (hA : MeasurableSet A)
    (θ : 𝓣) :
    ∫⁻ w in A, bayesPosterior P Θ W w θ ∂(P.map W) = P ({ω | Θ ω = θ} ∩ W ⁻¹' A) := by
  have _ : IsFiniteMeasure ((P.restrict {ω | Θ ω = θ}).map W) := Measure.isFiniteMeasure_map _ _
  rw [setLIntegral_congr_fun_ae hA ((bayesPosterior_ae_eq_rnDeriv P hΘ hW θ).mono fun _ h _ ↦ h),
    Measure.setLIntegral_rnDeriv (restrict_map_ac_map P Θ hW θ) A, Measure.map_apply hW hA,
    Measure.restrict_apply (hW hA), Set.inter_comm]

/-- Set Bochner tower identity for `bayesPosterior`. -/
theorem setIntegral_bayesPosterior_toReal (P : Measure Ω) [IsProbabilityMeasure P] {Θ : Ω → 𝓣}
    {W : Ω → 𝓦} (hΘ : Measurable Θ) (hW : Measurable W) {A : Set 𝓦} (hA : MeasurableSet A)
    (θ : 𝓣) : ∫ ω in W ⁻¹' A, (bayesPosterior P Θ W (W ω) θ).toReal ∂P =
      P.real ({ω | Θ ω = θ} ∩ W ⁻¹' A) := by
  have hmw := isMeasurablePredictor_iff.1 (isMeasurablePredictor_bayesPosterior P Θ W) θ
  have hm : Measurable fun ω ↦ bayesPosterior P Θ W (W ω) θ := hmw.comp hW
  rw [integral_toReal hm.aemeasurable
      (Filter.Eventually.of_forall fun ω ↦ ((bayesPosterior P Θ W (W ω)).apply_ne_top θ).lt_top),
    ← setLIntegral_map hA hmw hW, lintegral_bayesPosterior_eq P hΘ hW hA θ, measureReal_def]

/-- Full-space tower identity $\mathbb{E}[\mathrm{bayesPosterior}(W)(\theta)] =
\mathbb{P}(\Theta = \theta)$. -/
theorem integral_bayesPosterior_toReal (P : Measure Ω) [IsProbabilityMeasure P] {Θ : Ω → 𝓣}
    {W : Ω → 𝓦} (hΘ : Measurable Θ) (hW : Measurable W) (θ : 𝓣) :
    ∫ ω, (bayesPosterior P Θ W (W ω) θ).toReal ∂P = P.real {ω | Θ ω = θ} := by
  simpa using setIntegral_bayesPosterior_toReal P hΘ hW MeasurableSet.univ θ

/-- Markov kernel $w \mapsto (\mathrm{bayesPosterior}\,P\,\Theta\,W\,w).\mathrm{toMeasure}$. -/
noncomputable def bayesPosteriorKernel (P : Measure Ω) (Θ : Ω → 𝓣) (W : Ω → 𝓦) : Kernel 𝓦 𝓣 where
  toFun w := (bayesPosterior P Θ W w).toMeasure
  measurable' := Measure.measurable_of_measurable_coe _ fun B _ ↦ by
    rw [show (fun w ↦ (bayesPosterior P Θ W w).toMeasure B) = fun w ↦ ∑ θ : 𝓣,
        B.indicator (fun t ↦ bayesPosterior P Θ W w t) θ by ext; rw [PMF.toMeasure_apply_fintype]]
    exact Finset.measurable_sum Finset.univ fun θ _ ↦
      measurable_bayesPosterior_indicator P Θ W B θ

/-- `bayesPosteriorKernel P Θ W` is a Markov kernel. -/
instance instIsMarkovKernelBayesPosteriorKernel (P : Measure Ω) (Θ : Ω → 𝓣) (W : Ω → 𝓦) :
    IsMarkovKernel (bayesPosteriorKernel P Θ W) :=
  ⟨fun w ↦ by change IsProbabilityMeasure (bayesPosterior P Θ W w).toMeasure; infer_instance⟩

@[simp] theorem bayesPosteriorKernel_apply (P : Measure Ω) (Θ : Ω → 𝓣) (W : Ω → 𝓦) (w : 𝓦) :
    bayesPosteriorKernel P Θ W w = (bayesPosterior P Θ W w).toMeasure := by rfl

/-- Exact composition-product disintegration $(P_\# W) \otimes_m \kappa_{\Theta \mid W} =
P_\# (W, \Theta)$ on arbitrary measurable observation spaces. -/
theorem compProd_bayesPosterior_eq_map (P : Measure Ω) [IsProbabilityMeasure P] {Θ : Ω → 𝓣}
    {W : Ω → 𝓦} (hΘ : Measurable Θ) (hW : Measurable W) :
    (P.map W) ⊗ₘ bayesPosteriorKernel P Θ W = P.map (fun ω ↦ (W ω, Θ ω)) := by
  refine Measure.ext_prod fun {A B} hA hB ↦ ?_
  rw [Measure.compProd_apply_prod hA hB, Measure.map_apply (hW.prodMk hΘ) (hA.prod hB),
    show (fun w ↦ bayesPosteriorKernel P Θ W w B) = fun w ↦ ∑ θ : 𝓣,
      B.indicator (fun t ↦ bayesPosterior P Θ W w t) θ by ext; simp [PMF.toMeasure_apply_fintype],
    lintegral_finsetSum Finset.univ fun θ _ ↦ measurable_bayesPosterior_indicator P Θ W B θ,
    show (fun ω ↦ (W ω, Θ ω)) ⁻¹' (A ×ˢ B) = Θ ⁻¹' B ∩ W ⁻¹' A by ext; simp [and_comm],
    ← sum_fiber_measure_eq P hΘ (Θ ⁻¹' B ∩ W ⁻¹' A)]
  refine Finset.sum_congr rfl fun θ _ ↦ ?_
  by_cases hθ : θ ∈ B
  · have hsub : {ω | Θ ω = θ} ∩ (Θ ⁻¹' B ∩ W ⁻¹' A) = {ω | Θ ω = θ} ∩ W ⁻¹' A := by
      ext ω; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_preimage]
      exact ⟨fun ⟨h₁, _, h₃⟩ ↦ ⟨h₁, h₃⟩, fun ⟨h₁, h₃⟩ ↦ ⟨h₁, h₁.symm ▸ hθ, h₃⟩⟩
    simp [hθ, lintegral_bayesPosterior_eq P hΘ hW hA θ, hsub]
  · have hemp : {ω | Θ ω = θ} ∩ (Θ ⁻¹' B ∩ W ⁻¹' A) = ∅ := by
      ext ω; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_preimage,
        Set.mem_empty_iff_false, iff_false, not_and]; rintro rfl hB' _; exact hθ hB'
    simp [hθ, hemp]

/-- Cross-entropy disintegration of extended expected base-$2$ log-loss. -/
theorem expectedLogLossENNReal_eq_lintegral_pmfCrossEntropy (P : Measure Ω)
    [IsProbabilityMeasure P] {Θ : Ω → 𝓣} {W : Ω → 𝓦} {q : 𝓦 → PMF 𝓣} (hΘ : Measurable Θ)
    (hW : Measurable W) (hq : IsMeasurablePredictor q) :
    expectedLogLossENNReal P Θ W q =
      (∫⁻ w, pmfCrossEntropy (bayesPosterior P Θ W w) (q w) ∂(P.map W)) /
        ENNReal.ofReal (Real.log 2) := by
  rw [expectedLogLossENNReal_def]; congr 1
  have hm_nl : Measurable (fun x : ℝ≥0∞ ↦ (-ENNReal.log x).toENNReal) := by fun_prop
  have hmθ : ∀ θ : 𝓣, MeasurableSet (Θ ⁻¹' {θ}) := fun θ ↦ hΘ (measurableSet_singleton θ)
  have hf_m : ∀ θ : 𝓣, Measurable fun w ↦ (-ENNReal.log (q w θ)).toENNReal :=
    fun θ ↦ hm_nl.comp (isMeasurablePredictor_iff.1 hq θ)
  rw [funext_sum_indicator_preimage Θ (fun θ ω' ↦ (-ENNReal.log (q (W ω') θ)).toENNReal),
    lintegral_finsetSum (f := fun θ ω ↦ (Θ ⁻¹' {θ}).indicator
      (fun ω' ↦ (-ENNReal.log (q (W ω') θ)).toENNReal) ω) Finset.univ fun θ _ ↦
        ((hf_m θ).comp hW).indicator (hmθ θ)]
  have hterm : ∀ θ : 𝓣, ∫⁻ ω, (Θ ⁻¹' {θ}).indicator
      (fun ω' ↦ (-ENNReal.log (q (W ω') θ)).toENNReal) ω ∂P =
      ∫⁻ w, bayesPosterior P Θ W w θ * (-ENNReal.log (q w θ)).toENNReal ∂(P.map W) := fun θ ↦ by
    have _ : IsFiniteMeasure ((P.restrict {ω | Θ ω = θ}).map W) := Measure.isFiniteMeasure_map _ _
    rw [lintegral_indicator (hmθ θ), show Θ ⁻¹' {θ} = {ω | Θ ω = θ} from rfl,
      ← lintegral_map (hf_m θ) hW,
      ← Measure.withDensity_rnDeriv_eq _ _ (restrict_map_ac_map P Θ hW θ),
      lintegral_withDensity_eq_lintegral_mul _ (Measure.measurable_rnDeriv _ _) (hf_m θ)]
    refine lintegral_congr_ae ?_
    filter_upwards [bayesPosterior_ae_eq_rnDeriv P hΘ hW θ] with w hw; simp [Pi.mul_apply, hw]
  simp_rw [hterm]
  rw [← lintegral_finsetSum (f := fun θ w ↦
      bayesPosterior P Θ W w θ * (-ENNReal.log (q w θ)).toENNReal) Finset.univ fun θ _ ↦
    (isMeasurablePredictor_iff.1 (isMeasurablePredictor_bayesPosterior P Θ W) θ).mul (hf_m θ)]
  exact lintegral_congr fun _ ↦ by rw [pmfCrossEntropy_def, tsum_fintype]

/-- Gibbs' optimality: `bayesPosterior P Θ W` minimizes extended expected base-$2$ log-loss. -/
theorem expectedLogLossENNReal_bayesPosterior_le (P : Measure Ω) [IsProbabilityMeasure P]
    {Θ : Ω → 𝓣} {W : Ω → 𝓦} {q : 𝓦 → PMF 𝓣} (hΘ : Measurable Θ) (hW : Measurable W)
    (hq : IsMeasurablePredictor q) :
    expectedLogLossENNReal P Θ W (bayesPosterior P Θ W) ≤ expectedLogLossENNReal P Θ W q := by
  rw [expectedLogLossENNReal_eq_lintegral_pmfCrossEntropy P hΘ hW
      (isMeasurablePredictor_bayesPosterior P Θ W),
    expectedLogLossENNReal_eq_lintegral_pmfCrossEntropy P hΘ hW hq]
  refine ENNReal.div_le_div_right (lintegral_mono fun _ ↦ ?_) _
  rw [pmfCrossEntropy_self]; exact pmfShannonEntropy_le_pmfCrossEntropy _ _

/-- Extended expected log-loss of `bayesPosterior P Θ W` is finite on a finite target space. -/
theorem expectedLogLossENNReal_bayesPosterior_ne_top (P : Measure Ω) [IsProbabilityMeasure P]
    {Θ : Ω → 𝓣} {W : Ω → 𝓦} (hΘ : Measurable Θ) (hW : Measurable W) :
    expectedLogLossENNReal P Θ W (bayesPosterior P Θ W) ≠ ⊤ := by
  rw [expectedLogLossENNReal_eq_lintegral_pmfCrossEntropy P hΘ hW
      (isMeasurablePredictor_bayesPosterior P Θ W)]
  refine ENNReal.div_ne_top ?_ (ENNReal.ofReal_pos.2 (Real.log_pos (by norm_num))).ne'
  have hle : (∫⁻ w, pmfCrossEntropy (bayesPosterior P Θ W w) (bayesPosterior P Θ W w) ∂(P.map W)) ≤
      ∫⁻ _ : 𝓦, ENNReal.ofReal (Real.log (Fintype.card 𝓣)) ∂(P.map W) := lintegral_mono fun _ ↦ by
    rw [pmfCrossEntropy_self, pmfShannonEntropy_eq_ofReal_pmfShannonEntropyReal]
    exact ENNReal.ofReal_le_ofReal (pmfShannonEntropyReal_le_log_card _)
  rw [lintegral_const, measure_univ, mul_one] at hle
  exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top hle

/-- Extended expected log-loss of `bayesPosterior` equals `ENNReal.ofReal (bayesLogLoss P Θ W)`. -/
theorem expectedLogLossENNReal_bayesPosterior_eq_ofReal (P : Measure Ω) [IsProbabilityMeasure P]
    {Θ : Ω → 𝓣} {W : Ω → 𝓦} (hΘ : Measurable Θ) (hW : Measurable W) :
    expectedLogLossENNReal P Θ W (bayesPosterior P Θ W) = ENNReal.ofReal (bayesLogLoss P Θ W) := by
  have hinf : (⨅ (q : 𝓦 → PMF 𝓣) (_ : IsMeasurablePredictor q), expectedLogLossENNReal P Θ W q) =
      expectedLogLossENNReal P Θ W (bayesPosterior P Θ W) :=
    le_antisymm (iInf₂_le (bayesPosterior P Θ W) (isMeasurablePredictor_bayesPosterior P Θ W))
      (le_iInf₂ fun _ hq ↦ expectedLogLossENNReal_bayesPosterior_le P hΘ hW hq)
  rw [bayesLogLoss_def, hinf,
    ENNReal.ofReal_toReal (expectedLogLossENNReal_bayesPosterior_ne_top P hΘ hW)]

/-- `bayesLogLoss` equals the expected posterior base-$2$ Shannon entropy. -/
theorem bayesLogLoss_eq_integral_pmfEntropyBits (P : Measure Ω) [IsProbabilityMeasure P]
    {Θ : Ω → 𝓣} {W : Ω → 𝓦} (hΘ : Measurable Θ) (hW : Measurable W) :
    bayesLogLoss P Θ W = ∫ ω, pmfEntropyBits (bayesPosterior P Θ W (W ω)) ∂P := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hm_sh := measurable_pmfShannonEntropyReal_bayesPosterior P Θ W
  have hm_ent : Measurable fun w ↦ pmfEntropyBits (bayesPosterior P Θ W w) := by
    simp_rw [pmfEntropyBits_def]; exact hm_sh.div_const _
  have hnn : ∀ w : 𝓦, 0 ≤ pmfEntropyBits (bayesPosterior P Θ W w) := fun _ ↦ by
    rw [pmfEntropyBits_def]; exact div_nonneg (pmfShannonEntropyReal_nonneg _) hlog2.le
  have hint : Integrable (fun ω ↦ pmfEntropyBits (bayesPosterior P Θ W (W ω))) P :=
    Integrable.of_bound (hm_ent.comp hW).aestronglyMeasurable
      (Real.log (Fintype.card 𝓣) / Real.log 2) (Filter.Eventually.of_forall fun ω ↦ by
        rw [Real.norm_of_nonneg (hnn (W ω)), pmfEntropyBits_def]
        exact div_le_div_of_nonneg_right (pmfShannonEntropyReal_le_log_card _) hlog2.le)
  have hlhs : ENNReal.ofReal (bayesLogLoss P Θ W) =
      ∫⁻ ω, ENNReal.ofReal (pmfEntropyBits (bayesPosterior P Θ W (W ω))) ∂P := by
    rw [← expectedLogLossENNReal_bayesPosterior_eq_ofReal P hΘ hW,
      expectedLogLossENNReal_eq_lintegral_pmfCrossEntropy P hΘ hW
        (isMeasurablePredictor_bayesPosterior P Θ W),
      ← lintegral_map (f := fun w ↦ ENNReal.ofReal (pmfEntropyBits (bayesPosterior P Θ W w)))
        (ENNReal.measurable_ofReal.comp hm_ent) hW, ENNReal.div_eq_inv_mul,
      ← lintegral_const_mul _ (by
        simp_rw [pmfCrossEntropy_self, pmfShannonEntropy_eq_ofReal_pmfShannonEntropyReal]
        exact ENNReal.measurable_ofReal.comp hm_sh)]
    refine lintegral_congr fun _ ↦ ?_
    rw [pmfCrossEntropy_self, pmfShannonEntropy_eq_ofReal_pmfShannonEntropyReal, pmfEntropyBits_def,
      ENNReal.ofReal_div_of_pos hlog2, ENNReal.div_eq_inv_mul]
  rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall fun ω ↦ hnn (W ω))
      hint.aestronglyMeasurable, ← hlhs, ENNReal.toReal_ofReal (bayesLogLoss_nonneg P Θ W)]

/-- Extended population log-loss risk of the Bayesian posterior profile is finite for $N > 0$. -/
theorem populationLogLossRiskENNReal_bayesPosterior_ne_top {N : ℕ} (hN : 0 < N) (P : Measure Ω)
    [IsProbabilityMeasure P] {Θ : Ω → 𝓣} {W : Fin N → Ω → 𝓦} (hΘ : Measurable Θ)
    (hW : ∀ j : Fin N, Measurable (W j)) :
    populationLogLossRiskENNReal P Θ W (fun j ↦ bayesPosterior P Θ (W j)) ≠ ⊤ :=
  populationLogLossRiskENNReal_def P Θ W _ ▸ ENNReal.div_ne_top
    (ENNReal.sum_ne_top.2 fun j _ ↦ expectedLogLossENNReal_bayesPosterior_ne_top P hΘ (hW j))
    (Nat.cast_ne_zero.2 hN.ne')

/-- Population-average log-loss risk is achieved at the per-decoder Bayesian posterior profile. -/
theorem populationLogLossRisk_bayesPosterior {N : ℕ} (P : Measure Ω) [IsProbabilityMeasure P]
    {Θ : Ω → 𝓣} {W : Fin N → Ω → 𝓦} (hΘ : Measurable Θ) (hW : ∀ j : Fin N, Measurable (W j)) :
    populationLogLossRisk P Θ W (fun j ↦ bayesPosterior P Θ (W j)) =
      (∑ j : Fin N, bayesLogLoss P Θ (W j)) / (N : ℝ) := by
  rw [populationLogLossRisk_def, populationLogLossRiskENNReal_def, ENNReal.toReal_div,
    ENNReal.toReal_natCast,
    ENNReal.toReal_sum fun j _ ↦ expectedLogLossENNReal_bayesPosterior_ne_top P hΘ (hW j)]
  congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [expectedLogLossENNReal_bayesPosterior_eq_ofReal P hΘ (hW j),
    ENNReal.toReal_ofReal (bayesLogLoss_nonneg P Θ (W j))]

/-- Conditional KL representation of $\mathrm{I}_{\mathrm{nat}}(\Theta; W)$ via `bayesPosterior`. -/
theorem mutualInfoRV_eq_lintegral_klDiv_bayesPosterior (P : Measure Ω) [IsProbabilityMeasure P]
    {Θ : Ω → 𝓣} {W : Ω → 𝓦} (hΘ : Measurable Θ) (hW : Measurable W) :
    mutualInfoRV Θ W P =
      ∫⁻ w, klDiv (bayesPosterior P Θ W w).toMeasure (priorPMF P Θ hΘ).toMeasure ∂(P.map W) := by
  rw [mutualInfoRV_comm hΘ.aemeasurable hW.aemeasurable, mutualInfoRV_def, mutualInfo_def,
    Measure.fst_map_prodMk₀ hW.aemeasurable hΘ.aemeasurable,
    Measure.snd_map_prodMk₀ hW.aemeasurable hΘ.aemeasurable,
    ← compProd_bayesPosterior_eq_map P hΘ hW, ← priorPMF_toMeasure P Θ hΘ,
    ← Measure.compProd_const, TauCeti.klDiv_compProd_right]; rfl

end NonemptyTarget

end DisintegrationAndGibbs

/-! ### 2. Entropy–log-loss–mutual-information identity, data processing, and chain rule -/

section InformationCalculus

variable {Ω 𝓣 𝒳 𝒴 𝓦 𝓦₁ 𝓦₂ : Type*} [MeasurableSpace Ω]

private lemma measurable_negLog_eval [Finite 𝓣] [MeasurableSpace 𝓣] [MeasurableSingletonClass 𝓣]
    [MeasurableSpace 𝓦] {Θ : Ω → 𝓣} {W : Ω → 𝓦} {q : 𝓦 → PMF 𝓣} (hΘ : Measurable Θ)
    (hW : Measurable W) (hq : IsMeasurablePredictor q) :
    Measurable fun ω ↦ (-ENNReal.log (q (W ω) (Θ ω))).toENNReal := by
  let _ := Fintype.ofFinite 𝓣
  have hm : Measurable (fun x : ℝ≥0∞ ↦ (-ENNReal.log x).toENNReal) := by fun_prop
  rw [funext_sum_indicator_preimage Θ (fun θ ω' ↦ (-ENNReal.log (q (W ω') θ)).toENNReal)]
  exact Finset.measurable_sum Finset.univ fun θ _ ↦
    ((hm.comp (isMeasurablePredictor_iff.1 hq θ)).comp hW).indicator
      (hΘ (measurableSet_singleton θ))

private lemma ofReal_entropyBits_eq_add_mutualInfoRV [Fintype 𝓣] [MeasurableSpace 𝓣]
    [MeasurableSingletonClass 𝓣] [MeasurableSpace 𝓦] (P : Measure Ω) [IsProbabilityMeasure P]
    {Θ : Ω → 𝓣} {W : Ω → 𝓦} (hΘ : Measurable Θ) (hW : Measurable W) :
    ENNReal.ofReal (entropyBits Θ P) =
      ENNReal.ofReal (bayesLogLoss P Θ W) + mutualInfoRV Θ W P / ENNReal.ofReal (Real.log 2) := by
  let ⟨ω₀⟩ := nonempty_of_isProbabilityMeasure P; have _ : Nonempty 𝓣 := ⟨Θ ω₀⟩
  have h1 := expectedLogLossENNReal_const_priorPMF P hΘ W
  rw [expectedLogLossENNReal_eq_lintegral_pmfCrossEntropy P hΘ hW
      (isMeasurablePredictor_const (priorPMF P Θ hΘ)),
    show (fun w ↦ pmfCrossEntropy (bayesPosterior P Θ W w) (priorPMF P Θ hΘ)) = fun w ↦
      pmfShannonEntropy (bayesPosterior P Θ W w) +
        klDiv (bayesPosterior P Θ W w).toMeasure (priorPMF P Θ hΘ).toMeasure from
      funext fun _ ↦ pmfCrossEntropy_eq_pmfShannonEntropy_add_klDiv _ _,
    lintegral_add_left (by simp_rw [pmfShannonEntropy_eq_ofReal_pmfShannonEntropyReal]; exact
      ENNReal.measurable_ofReal.comp (measurable_pmfShannonEntropyReal_bayesPosterior P Θ W)),
    ENNReal.add_div, ← mutualInfoRV_eq_lintegral_klDiv_bayesPosterior P hΘ hW] at h1
  have hpost := expectedLogLossENNReal_eq_lintegral_pmfCrossEntropy P hΘ hW
    (isMeasurablePredictor_bayesPosterior P Θ W)
  simp_rw [pmfCrossEntropy_self] at hpost
  rw [← hpost, expectedLogLossENNReal_bayesPosterior_eq_ofReal P hΘ hW] at h1; exact h1.symm

/-- Mutual information between a finite target $\Theta$ and any measurable observation is finite. -/
theorem mutualInfoRV_ne_top_left [Finite 𝓣] [MeasurableSpace 𝓣] [MeasurableSingletonClass 𝓣]
    [MeasurableSpace 𝓦] (P : Measure Ω) [IsProbabilityMeasure P] {Θ : Ω → 𝓣} {W : Ω → 𝓦}
    (hΘ : Measurable Θ) (hW : Measurable W) : mutualInfoRV Θ W P ≠ ⊤ := by
  let _ := Fintype.ofFinite 𝓣; intro htop
  have hid := ofReal_entropyBits_eq_add_mutualInfoRV P hΘ hW
  rw [htop, ENNReal.top_div_of_ne_top ENNReal.ofReal_ne_top, add_top] at hid
  exact ENNReal.ofReal_ne_top hid

/-- Prior entropy minus Bayes log-loss equals base-$2$ mutual information $\mathrm{I}(\Theta; W)$.
-/
theorem entropyBits_sub_bayesLogLoss_eq_mutualInfoBits [Fintype 𝓣] [MeasurableSpace 𝓣]
    [MeasurableSingletonClass 𝓣] [MeasurableSpace 𝓦] (P : Measure Ω) [IsProbabilityMeasure P]
    {Θ : Ω → 𝓣} {W : Ω → 𝓦} (hΘ : Measurable Θ) (hW : Measurable W) :
    entropyBits Θ P - bayesLogLoss P Θ W = mutualInfoBits Θ W P := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hid := congrArg ENNReal.toReal (ofReal_entropyBits_eq_add_mutualInfoRV P hΘ hW)
  have hne := ENNReal.div_ne_top (mutualInfoRV_ne_top_left P hΘ hW) (ENNReal.ofReal_pos.2 hlog2).ne'
  rw [ENNReal.toReal_ofReal (entropyBits_nonneg P Θ), ENNReal.toReal_add ENNReal.ofReal_ne_top hne,
    ENNReal.toReal_ofReal (bayesLogLoss_nonneg P Θ W), ENNReal.toReal_div,
    ENNReal.toReal_ofReal hlog2.le, ← mutualInfoBits_def] at hid; linarith

/-- Base-$2$ mutual information is nonnegative everywhere. -/
theorem mutualInfoBits_nonneg [MeasurableSpace 𝒳] [MeasurableSpace 𝒴] (X : Ω → 𝒳) (Y : Ω → 𝒴)
    (P : Measure Ω) : 0 ≤ mutualInfoBits X Y P :=
  mutualInfoBits_def X Y P ▸ div_nonneg ENNReal.toReal_nonneg (Real.log_nonneg (by norm_num))

/-- Base-$2$ mutual information is symmetric for a.e.-measurable random variables. -/
theorem mutualInfoBits_comm [MeasurableSpace 𝒳] [MeasurableSpace 𝒴] {X : Ω → 𝒳} {Y : Ω → 𝒴}
    {P : Measure Ω} [IsProbabilityMeasure P] (hX : AEMeasurable X P) (hY : AEMeasurable Y P) :
    mutualInfoBits X Y P = mutualInfoBits Y X P := by
  rw [mutualInfoBits_def, mutualInfoBits_def, mutualInfoRV_comm hX hY]

/-- Base-$2$ mutual information vanishes on independent random variables. -/
theorem mutualInfoBits_eq_zero_of_indepFun [MeasurableSpace 𝒳] [MeasurableSpace 𝒴] {X : Ω → 𝒳}
    {Y : Ω → 𝒴} {P : Measure Ω} [IsProbabilityMeasure P] (hX : AEMeasurable X P)
    (hY : AEMeasurable Y P) (h : IndepFun X Y P) : mutualInfoBits X Y P = 0 := by
  rw [mutualInfoBits_def, (mutualInfoRV_eq_zero_iff_indepFun hX hY).2 h]; simp

/-- If $\Theta$ and $W$ are independent, expected log-loss given $W$ equals $\mathrm{H}(\Theta)$. -/
theorem bayesLogLoss_eq_entropyBits_of_indepFun [Fintype 𝓣] [MeasurableSpace 𝓣]
    [MeasurableSingletonClass 𝓣] [MeasurableSpace 𝓦] (P : Measure Ω) [IsProbabilityMeasure P]
    {Θ : Ω → 𝓣} {W : Ω → 𝓦} (hΘ : Measurable Θ) (hW : Measurable W) (hind : IndepFun Θ W P) :
    bayesLogLoss P Θ W = entropyBits Θ P := by
  linarith [entropyBits_sub_bayesLogLoss_eq_mutualInfoBits P hΘ hW,
    mutualInfoBits_eq_zero_of_indepFun hΘ.aemeasurable hW.aemeasurable hind]

/-- Conditional mutual information equals $\mathrm{I}(\Theta; (V, U)) - \mathrm{I}(\Theta; V)$. -/
theorem condMutualInfoBits_eq_mutualInfoBits_sub [Finite 𝓣] [MeasurableSpace 𝓣]
    [MeasurableSingletonClass 𝓣] [MeasurableSpace 𝒳] [MeasurableSpace 𝒴] (P : Measure Ω)
    [IsProbabilityMeasure P] {Θ : Ω → 𝓣} {U : Ω → 𝒳} {V : Ω → 𝒴} (hΘ : Measurable Θ)
    (hU : Measurable U) (hV : Measurable V) :
    condMutualInfoBits Θ U V P =
      mutualInfoBits Θ (fun ω ↦ (V ω, U ω)) P - mutualInfoBits Θ V P := by
  let _ := Fintype.ofFinite 𝓣
  linarith [condMutualInfoBits_def Θ U V P, entropyBits_sub_bayesLogLoss_eq_mutualInfoBits P hΘ hV,
    entropyBits_sub_bayesLogLoss_eq_mutualInfoBits P hΘ (hV.prodMk hU)]

/-- `bayesLogLoss` respects $P$-almost-everywhere equality of target and observation variables. -/
theorem bayesLogLoss_congr_ae [MeasurableSpace 𝓦] (P : Measure Ω) {Θ₁ Θ₂ : Ω → 𝓣}
    {W₁ W₂ : Ω → 𝓦} (hΘ : Θ₁ =ᵐ[P] Θ₂) (hW : W₁ =ᵐ[P] W₂) :
    bayesLogLoss P Θ₁ W₁ = bayesLogLoss P Θ₂ W₂ := by
  have heq : ∀ q : 𝓦 → PMF 𝓣, expectedLogLossENNReal P Θ₁ W₁ q = expectedLogLossENNReal P Θ₂ W₂ q :=
    fun q ↦ by
      rw [expectedLogLossENNReal_def, expectedLogLossENNReal_def]; congr 1
      refine lintegral_congr_ae ?_; filter_upwards [hΘ, hW] with _ hθ hw; rw [hθ, hw]
  simp_rw [bayesLogLoss_def, heq]

private lemma bayesLogLoss_eq_of_comp_eq [MeasurableSpace 𝓦₁] [MeasurableSpace 𝓦₂] (P : Measure Ω)
    (Θ : Ω → 𝓣) {W₁ : Ω → 𝓦₁} {W₂ : Ω → 𝓦₂} {f : 𝓦₁ → 𝓦₂} {g : 𝓦₂ → 𝓦₁} (hf : Measurable f)
    (hg : Measurable g) (hfW : ∀ ω, f (W₁ ω) = W₂ ω) (hgW : ∀ ω, g (W₂ ω) = W₁ ω) :
    bayesLogLoss P Θ W₁ = bayesLogLoss P Θ W₂ := by
  rw [bayesLogLoss_def, bayesLogLoss_def]; congr 1
  refine le_antisymm
    (le_iInf₂ fun q hq ↦ iInf₂_le_of_le (q ∘ f)
      (isMeasurablePredictor_iff.2 fun θ ↦ (isMeasurablePredictor_iff.1 hq θ).comp hf) ?_)
    (le_iInf₂ fun q hq ↦ iInf₂_le_of_le (q ∘ g)
      (isMeasurablePredictor_iff.2 fun θ ↦ (isMeasurablePredictor_iff.1 hq θ).comp hg) ?_)
  · rw [expectedLogLossENNReal_def, expectedLogLossENNReal_def]; simp [hfW]
  · rw [expectedLogLossENNReal_def, expectedLogLossENNReal_def]; simp [hgW]

/-- Data processing for Bayes log-loss: post-processing $W$ cannot decrease `bayesLogLoss`. -/
theorem bayesLogLoss_le_comp [Finite 𝓣] [MeasurableSpace 𝓦₁] [MeasurableSpace 𝓦₂] (P : Measure Ω)
    [IsProbabilityMeasure P] (Θ : Ω → 𝓣) (W : Ω → 𝓦₁) {f : 𝓦₁ → 𝓦₂} (hf : Measurable f) :
    bayesLogLoss P Θ W ≤ bayesLogLoss P Θ (f ∘ W) := by
  let _ := Fintype.ofFinite 𝓣; let ⟨ω₀⟩ := nonempty_of_isProbabilityMeasure P
  have _ : Nonempty 𝓣 := ⟨Θ ω₀⟩
  have hc0 : (Fintype.card 𝓣 : ℝ≥0∞)⁻¹ ≠ 0 := ENNReal.inv_ne_zero.2 (ENNReal.natCast_ne_top _)
  have hct := ENNReal.inv_ne_top.2 (Nat.cast_ne_zero.2 (Fintype.card_ne_zero (α := 𝓣)))
  have hunif : expectedLogLossENNReal P Θ (f ∘ W) (fun _ ↦ PMF.uniformFintype 𝓣) ≠ ⊤ := by
    rw [expectedLogLossENNReal_def]
    simp_rw [PMF.uniformFintype_apply, ENNReal.log_pos_real hc0 hct, ← EReal.coe_neg,
      EReal.real_coe_toENNReal, lintegral_const, measure_univ, mul_one]
    exact ENNReal.div_ne_top ENNReal.ofReal_ne_top
      (ENNReal.ofReal_pos.2 (Real.log_pos (by norm_num))).ne'
  rw [bayesLogLoss_def, bayesLogLoss_def]
  exact ENNReal.toReal_mono (ne_top_of_le_ne_top hunif (iInf₂_le _ (isMeasurablePredictor_const _)))
    (le_iInf₂ fun q hq ↦ iInf₂_le_of_le (q ∘ f)
      (isMeasurablePredictor_iff.2 fun θ ↦ (isMeasurablePredictor_iff.1 hq θ).comp hf)
      (by rw [expectedLogLossENNReal_def, expectedLogLossENNReal_def]; rfl))

/-- `bayesLogLoss` is invariant under post-composition with a measurable equivalence. -/
theorem bayesLogLoss_comp_measurableEquiv [MeasurableSpace 𝓦₁] [MeasurableSpace 𝓦₂] (P : Measure Ω)
    (Θ : Ω → 𝓣) (W : Ω → 𝓦₁) (e : 𝓦₁ ≃ᵐ 𝓦₂) : bayesLogLoss P Θ (e ∘ W) = bayesLogLoss P Θ W :=
  bayesLogLoss_eq_of_comp_eq P Θ e.symm.measurable e.measurable (fun ω ↦ e.symm_apply_apply (W ω))
    (fun _ ↦ rfl)

/-- Conditional mutual information $\mathrm{I}(\Theta; U \mid V)$ is nonnegative. -/
theorem condMutualInfoBits_nonneg [Finite 𝓣] [MeasurableSpace 𝒳] [MeasurableSpace 𝒴] (P : Measure Ω)
    [IsProbabilityMeasure P] (Θ : Ω → 𝓣) (U : Ω → 𝒳) (V : Ω → 𝒴) : 0 ≤ condMutualInfoBits Θ U V P :=
  (condMutualInfoBits_def Θ U V P).symm ▸
    sub_nonneg.2 (bayesLogLoss_le_comp P Θ (fun ω ↦ (V ω, U ω)) measurable_fst)

/-- If $U = g \circ V$ almost surely for measurable $g$, then $\mathrm{I}(\Theta; U \mid V) = 0$. -/
theorem condMutualInfoBits_eq_zero_of_ae_eq_comp [MeasurableSpace 𝒳] [MeasurableSpace 𝒴]
    (P : Measure Ω) (Θ : Ω → 𝓣) {U : Ω → 𝒳} (V : Ω → 𝒴) {g : 𝒴 → 𝒳}
    (hg : Measurable g) (hU : U =ᵐ[P] g ∘ V) : condMutualInfoBits Θ U V P = 0 := by
  rw [condMutualInfoBits_def, sub_eq_zero, bayesLogLoss_congr_ae P Filter.EventuallyEq.rfl
    (hU.mono fun ω hω ↦ (Prod.ext rfl hω : (V ω, U ω) = (V ω, g (V ω))))]
  exact bayesLogLoss_eq_of_comp_eq P Θ (measurable_id.prodMk hg) measurable_fst (fun _ ↦ rfl)
    (fun _ ↦ rfl)

/-- Conditional mutual information with a constant observation vanishes. -/
@[simp] theorem condMutualInfoBits_eq_zero_of_const [MeasurableSpace 𝒳]
    [MeasurableSpace 𝒴] (P : Measure Ω) (Θ : Ω → 𝓣) (c : 𝒳) (V : Ω → 𝒴) :
    condMutualInfoBits Θ (fun _ : Ω ↦ c) V P = 0 :=
  condMutualInfoBits_eq_zero_of_ae_eq_comp P Θ V measurable_const Filter.EventuallyEq.rfl

/-- Discrete conditioning decomposition of `bayesLogLoss` across a finite random variable $B$. -/
theorem bayesLogLoss_prod_fintype_eq_sum {β : Type*} [Finite 𝓣] [MeasurableSpace 𝓣]
    [MeasurableSingletonClass 𝓣] [Fintype β] [MeasurableSpace β] [MeasurableSingletonClass β]
    [MeasurableSpace 𝓦] (P : Measure Ω) [IsProbabilityMeasure P] {Θ : Ω → 𝓣} {B : Ω → β}
    {W : Ω → 𝓦} (hΘ : Measurable Θ) (hB : Measurable B) (hW : Measurable W) :
    bayesLogLoss P Θ (fun ω ↦ (B ω, W ω)) = ∑ b : β,
      P.real {ω | B ω = b} * bayesLogLoss (ProbabilityTheory.cond P {ω | B ω = b}) Θ W := by
  let _ := Fintype.ofFinite 𝓣; let ⟨ω₀⟩ := nonempty_of_isProbabilityMeasure P
  have _ : Nonempty 𝓣 := ⟨Θ ω₀⟩
  have hmB : ∀ b : β, MeasurableSet (B ⁻¹' {b}) := fun b ↦ hB (measurableSet_singleton b)
  have hpred : ∀ (q : β × 𝓦 → PMF 𝓣), IsMeasurablePredictor q →
      expectedLogLossENNReal P Θ (fun ω ↦ (B ω, W ω)) q = ∑ b : β, P {ω | B ω = b} *
        expectedLogLossENNReal (ProbabilityTheory.cond P {ω | B ω = b}) Θ W (fun w ↦ q (b, w)) :=
    fun q hq ↦ by
      have hqb : ∀ b, IsMeasurablePredictor (fun w ↦ q (b, w)) := fun b ↦
        isMeasurablePredictor_iff.2 fun θ ↦
          (isMeasurablePredictor_iff.1 hq θ).comp (measurable_const.prodMk measurable_id)
      rw [expectedLogLossENNReal_def,
        funext_sum_indicator_preimage B (fun b ω' ↦ (-ENNReal.log (q (b, W ω') (Θ ω'))).toENNReal),
        lintegral_finsetSum (f := fun b ω ↦ (B ⁻¹' {b}).indicator
          (fun ω' ↦ (-ENNReal.log (q (b, W ω') (Θ ω'))).toENNReal) ω) Finset.univ fun b _ ↦
            (measurable_negLog_eval hΘ hW (hqb b)).indicator (hmB b), ENNReal.sum_div]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      rw [lintegral_indicator (hmB b), show B ⁻¹' {b} = {ω | B ω = b} from rfl,
        expectedLogLossENNReal_def, ProbabilityTheory.cond, lintegral_smul_measure, smul_eq_mul,
        ENNReal.div_eq_inv_mul, ENNReal.div_eq_inv_mul, mul_left_comm (P {ω | B ω = b})]
      by_cases hb0 : P {ω | B ω = b} = 0
      · rw [Measure.restrict_eq_zero.2 hb0, hb0]; simp
      · rw [← mul_assoc (P {ω | B ω = b}), ENNReal.mul_inv_cancel hb0 (measure_ne_top P _), one_mul]
  let q_opt : β × 𝓦 → PMF 𝓣 := fun p ↦
    bayesPosterior (ProbabilityTheory.cond P {ω | B ω = p.1}) Θ W p.2
  have hq_opt : IsMeasurablePredictor q_opt := isMeasurablePredictor_iff.2 fun θ ↦ by
    rw [funext_sum_indicator_preimage Prod.fst
      (fun b (p' : β × 𝓦) ↦ bayesPosterior (ProbabilityTheory.cond P {ω | B ω = b}) Θ W p'.2 θ)]
    exact Finset.measurable_sum Finset.univ fun b _ ↦
      ((isMeasurablePredictor_iff.1 (isMeasurablePredictor_bayesPosterior _ Θ W) θ).comp
        measurable_snd).indicator (measurable_fst (measurableSet_singleton b))
  have hnn : ∀ b ∈ (Finset.univ : Finset β), 0 ≤ P.real {ω | B ω = b} *
      bayesLogLoss (ProbabilityTheory.cond P {ω | B ω = b}) Θ W :=
    fun b _ ↦ mul_nonneg measureReal_nonneg (bayesLogLoss_nonneg _ Θ W)
  have hinf : (⨅ (q : β × 𝓦 → PMF 𝓣) (_ : IsMeasurablePredictor q),
      expectedLogLossENNReal P Θ (fun ω ↦ (B ω, W ω)) q) = ENNReal.ofReal (∑ b : β,
        P.real {ω | B ω = b} * bayesLogLoss (ProbabilityTheory.cond P {ω | B ω = b}) Θ W) := by
    refine le_antisymm ((iInf₂_le q_opt hq_opt).trans_eq ?_) (le_iInf₂ fun q hq ↦ ?_)
    · rw [hpred q_opt hq_opt, ENNReal.ofReal_sum_of_nonneg hnn]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      by_cases hb0 : P {ω | B ω = b} = 0
      · simp [measureReal_def, hb0]
      · have _ := ProbabilityTheory.cond_isProbabilityMeasure (μ := P) hb0
        rw [expectedLogLossENNReal_bayesPosterior_eq_ofReal _ hΘ hW,
          ENNReal.ofReal_mul measureReal_nonneg, measureReal_def,
          ENNReal.ofReal_toReal (measure_ne_top P _)]
    · rw [hpred q hq, ENNReal.ofReal_sum_of_nonneg hnn]; refine Finset.sum_le_sum fun b _ ↦ ?_
      by_cases hb0 : P {ω | B ω = b} = 0
      · simp [measureReal_def, hb0]
      · have _ := ProbabilityTheory.cond_isProbabilityMeasure (μ := P) hb0
        rw [ENNReal.ofReal_mul measureReal_nonneg, measureReal_def,
          ENNReal.ofReal_toReal (measure_ne_top P _),
          ← expectedLogLossENNReal_bayesPosterior_eq_ofReal _ hΘ hW]
        exact mul_le_mul_right (expectedLogLossENNReal_bayesPosterior_le _ hΘ hW
          (isMeasurablePredictor_iff.2 fun θ ↦
            (isMeasurablePredictor_iff.1 hq θ).comp (measurable_const.prodMk measurable_id))) _
  rw [bayesLogLoss_def, hinf, ENNReal.toReal_ofReal (Finset.sum_nonneg hnn)]

/-- Event-local determinism for `condMutualInfoBits` when $U = g \circ V$ outside $V^{-1}(A)$. -/
theorem condMutualInfoBits_eq_mul_cond_of_eq_comp_on_compl [Finite 𝓣] [MeasurableSpace 𝓣]
    [MeasurableSingletonClass 𝓣] [MeasurableSpace 𝒳] [MeasurableSpace 𝒴]
    (P : Measure Ω) [IsProbabilityMeasure P] {Θ : Ω → 𝓣} {U : Ω → 𝒳} {V : Ω → 𝒴}
    {A : Set 𝒴} (hA : MeasurableSet A) {g : 𝒴 → 𝒳} (hg : Measurable g)
    (hΘ : Measurable Θ) (hU : Measurable U) (hV : Measurable V)
    (hcomp : ∀ ω : Ω, V ω ∉ A → U ω = g (V ω)) :
    condMutualInfoBits Θ U V P =
      P.real (V ⁻¹' A) * condMutualInfoBits Θ U V (ProbabilityTheory.cond P (V ⁻¹' A)) := by
  classical
  let φ : 𝒴 → Bool := fun y ↦ decide (y ∈ A)
  have hφ : Measurable φ := by
    rw [show φ = Set.piecewise A (fun _ ↦ true) (fun _ ↦ false) by
      ext y; by_cases hy : y ∈ A <;> simp [φ, Set.piecewise, hy]]
    exact Measurable.piecewise hA measurable_const measurable_const
  have hB : Measurable (fun ω ↦ φ (V ω)) := hφ.comp hV
  rw [condMutualInfoBits_def,
    bayesLogLoss_eq_of_comp_eq P Θ (W₁ := V) (W₂ := fun ω ↦ (φ (V ω), V ω))
      (hφ.prodMk measurable_id) measurable_snd (fun _ ↦ rfl) (fun _ ↦ rfl),
    bayesLogLoss_eq_of_comp_eq P Θ (W₁ := fun ω ↦ (V ω, U ω))
      (W₂ := fun ω ↦ (φ (V ω), (V ω, U ω))) ((hφ.comp measurable_fst).prodMk measurable_id)
      measurable_snd (fun _ ↦ rfl) (fun _ ↦ rfl),
    bayesLogLoss_prod_fintype_eq_sum (B := fun ω ↦ φ (V ω)) P hΘ hB hV,
    bayesLogLoss_prod_fintype_eq_sum (B := fun ω ↦ φ (V ω)) P hΘ hB (hV.prodMk hU),
    ← Finset.sum_sub_distrib, Fintype.sum_bool]
  simp_rw [← mul_sub, ← condMutualInfoBits_def]
  have hfalse : P.real {ω | φ (V ω) = false} *
      condMutualInfoBits Θ U V (ProbabilityTheory.cond P {ω | φ (V ω) = false}) = 0 := by
    by_cases h0 : P {ω | φ (V ω) = false} = 0
    · simp [measureReal_def, h0]
    · have _ := ProbabilityTheory.cond_isProbabilityMeasure (μ := P) h0
      have hmF : MeasurableSet {ω | φ (V ω) = false} := hB (measurableSet_singleton false)
      have hemp : {ω | φ (V ω) = false} ∩ {ω | ¬U ω = (g ∘ V) ω} = ∅ := by
        ext ω; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_empty_iff_false,
          iff_false, not_and, not_not]; intro hf; exact hcomp ω (by simpa [φ] using hf)
      have hae : U =ᵐ[ProbabilityTheory.cond P {ω | φ (V ω) = false}] g ∘ V := by
        rw [Filter.EventuallyEq, ae_iff, ProbabilityTheory.cond_apply hmF, hemp, measure_empty,
          mul_zero]
      rw [condMutualInfoBits_eq_zero_of_ae_eq_comp _ Θ V hg hae, mul_zero]
  rw [show {ω : Ω | φ (V ω) = true} = V ⁻¹' A by ext; simp [φ], hfalse, add_zero]

/-- Finite prefix chain rule for conditional mutual information:
$\mathrm{bayesLogLoss}(P, \Theta, W) - \mathrm{bayesLogLoss}(P, \Theta, (W, Y^K)) =
\sum_{i=1}^K \mathrm{I}(\Theta; Y_i \mid W, Y_{< i})$. -/
theorem condMutualInfoBits_chainRule_fin [MeasurableSpace 𝓦] [MeasurableSpace 𝒴] {K : ℕ}
    (P : Measure Ω) (Θ : Ω → 𝓣) (W : Ω → 𝓦) (Y : Fin K → Ω → 𝒴) :
    bayesLogLoss P Θ W - bayesLogLoss P Θ (fun ω ↦ (W ω, fun i ↦ Y i ω)) = ∑ i : Fin K,
      condMutualInfoBits Θ (Y i) (fun ω ↦ (W ω, fun j : {j : Fin K // j < i} ↦ Y j.1 ω)) P := by
  let u : ℕ → ℝ := fun m ↦
    bayesLogLoss P Θ (fun ω ↦ (W ω, fun j : {j : Fin K // j.1 < m} ↦ Y j.1 ω))
  have hu0 : u 0 = bayesLogLoss P Θ W := bayesLogLoss_eq_of_comp_eq P Θ (f := Prod.fst)
    (g := fun w ↦ (w, fun j : {j : Fin K // j.1 < 0} ↦ (Nat.not_lt_zero _ j.2).elim))
    measurable_fst
    (measurable_id.prodMk (measurable_pi_iff.2 fun j ↦ (Nat.not_lt_zero _ j.2).elim))
    (fun _ ↦ rfl) (fun _ ↦ Prod.ext rfl (funext fun j ↦ (Nat.not_lt_zero _ j.2).elim))
  have huK : u K = bayesLogLoss P Θ (fun ω ↦ (W ω, fun i ↦ Y i ω)) :=
    bayesLogLoss_eq_of_comp_eq P Θ
      (measurable_fst.prodMk (measurable_pi_iff.2 fun i ↦
        (measurable_pi_apply (⟨i, i.2⟩ : {j : Fin K // j.1 < K})).comp measurable_snd))
      (measurable_fst.prodMk (measurable_pi_iff.2 fun j ↦
        (measurable_pi_apply j.1).comp measurable_snd)) (fun _ ↦ rfl) (fun _ ↦ rfl)
  have hstep : ∀ i : Fin K,
      condMutualInfoBits Θ (Y i) (fun ω ↦ (W ω, fun j : {j : Fin K // j < i} ↦ Y j.1 ω)) P =
        u i.1 - u (i.1 + 1) := fun i ↦ by
    rw [condMutualInfoBits_def]; congr 1
    exact bayesLogLoss_eq_of_comp_eq P Θ
      (f := fun p ↦ (p.1.1, fun j ↦ if hj : j.1 < i then p.1.2 ⟨j.1, hj⟩ else p.2))
      (g := fun p ↦ ((p.1, fun j ↦ p.2 ⟨j.1, Nat.lt_succ_of_lt j.2⟩),
        p.2 ⟨i, Nat.lt_succ_self i.1⟩))
      (measurable_fst.fst.prodMk (measurable_pi_iff.2 fun j ↦ by
        by_cases hj : j.1 < i <;> simp only [hj, ↓reduceDIte]
        · exact (measurable_pi_apply (⟨j.1, hj⟩ : {k : Fin K // k < i})).comp measurable_fst.snd
        · exact measurable_snd))
      ((measurable_fst.prodMk (measurable_pi_iff.2 fun j ↦
        (measurable_pi_apply (⟨j.1, Nat.lt_succ_of_lt j.2⟩ :
          {k : Fin K // k.1 < i.1 + 1})).comp measurable_snd)).prodMk
        ((measurable_pi_apply (⟨i, Nat.lt_succ_self i.1⟩ :
          {k : Fin K // k.1 < i.1 + 1})).comp measurable_snd))
      (fun ω ↦ Prod.ext rfl (funext fun j ↦ by
        dsimp only; split_ifs with hj
        · rfl
        · exact congrArg (Y · ω)
            (Fin.ext (Nat.eq_of_lt_succ_of_not_lt j.2 (Fin.lt_def.not.1 hj)).symm)))
      (fun _ ↦ rfl)
  simp_rw [hstep]
  rw [Fin.sum_univ_eq_sum_range (fun m ↦ u m - u (m + 1)) K, Finset.sum_range_sub' u K, hu0, huK]

private lemma sum_measureReal_singleton {X : Type*} [Fintype X] [MeasurableSpace X]
    [MeasurableSingletonClass X] (μ : Measure X) [IsProbabilityMeasure μ] :
    ∑ x : X, μ.real {x} = 1 := by
  have h := sum_fiber_measure_eq μ measurable_id Set.univ
  simp only [id_eq, Set.inter_univ, Set.ofPred_eq_eq_singleton] at h
  simp_rw [measureReal_def]
  rw [← ENNReal.toReal_sum fun x _ ↦ measure_ne_top μ {x}, h, measure_univ, ENNReal.toReal_one]

private lemma shannonEntropyReal_prod {X₁ X₂ : Type*} [Fintype X₁] [Fintype X₂]
    [MeasurableSpace X₁] [MeasurableSpace X₂] [MeasurableSingletonClass X₁]
    [MeasurableSingletonClass X₂] (ν₁ : Measure X₁) (ν₂ : Measure X₂)
    [IsProbabilityMeasure ν₁] [IsProbabilityMeasure ν₂] :
    shannonEntropyReal (ν₁.prod ν₂) = shannonEntropyReal ν₁ + shannonEntropyReal ν₂ := by
  rw [shannonEntropyReal_def, Fintype.sum_prod_type]
  have hpt : ∀ (x₁ : X₁) (x₂ : X₂), Real.negMulLog ((ν₁.prod ν₂).real {(x₁, x₂)}) =
      ν₂.real {x₂} * Real.negMulLog (ν₁.real {x₁}) +
        ν₁.real {x₁} * Real.negMulLog (ν₂.real {x₂}) := fun x₁ x₂ ↦ by
    rw [measureReal_def,
      show ({(x₁, x₂)} : Set (X₁ × X₂)) = {x₁} ×ˢ {x₂} by ext; simp [Prod.ext_iff],
      Measure.prod_prod, ENNReal.toReal_mul, ← measureReal_def, ← measureReal_def,
      Real.negMulLog_mul]
  simp_rw [hpt, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum,
    sum_measureReal_singleton ν₂, one_mul, ← shannonEntropyReal_def]
  rw [← Finset.sum_mul, sum_measureReal_singleton ν₁, one_mul]

private lemma shannonEntropyReal_pi_fin :
    ∀ (K : ℕ) {𝓣₀ : Type*} [Fintype 𝓣₀] [MeasurableSpace 𝓣₀] [MeasurableSingletonClass 𝓣₀]
      (ν : Fin K → Measure 𝓣₀) [∀ i, IsProbabilityMeasure (ν i)],
      shannonEntropyReal (Measure.pi ν) = ∑ i : Fin K, shannonEntropyReal (ν i)
  | 0, 𝓣₀, _, _, _, ν, _ => by
    have huniv : ({Fin.elim0} : Set (Fin 0 → 𝓣₀)) = Set.univ := by
      ext f; simp only [Set.mem_singleton_iff, Set.mem_univ, iff_true]
      exact funext fun i ↦ Fin.elim0 i
    rw [Fin.sum_univ_zero, shannonEntropyReal_def, Finset.sum_eq_single (Fin.elim0 : Fin 0 → 𝓣₀)
        (fun _ _ hf ↦ (hf (funext fun i ↦ Fin.elim0 i)).elim)
        (fun h ↦ absurd (Finset.mem_univ _) h), huniv, probReal_univ, Real.negMulLog_one]
  | K + 1, 𝓣₀, _, _, _, ν, _ => by
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (K + 1) ↦ 𝓣₀) 0
    rw [← shannonEntropyReal_map_equiv e (Measure.pi ν),
      (measurePreserving_piFinSuccAbove ν 0).map_eq, shannonEntropyReal_prod,
      shannonEntropyReal_pi_fin K (fun j ↦ ν (Fin.succAbove 0 j)), Fin.sum_univ_succ]; rfl

/-- Base-$2$ Shannon entropy of a tuple of mutually independent finite random variables equals the
sum of their marginal entropies. -/
theorem entropyBits_pi_eq_sum {𝓣₀ : Type*} [Fintype 𝓣₀] [MeasurableSpace 𝓣₀]
    [MeasurableSingletonClass 𝓣₀] {K : ℕ} (P : Measure Ω) [IsProbabilityMeasure P]
    {Θ : Fin K → Ω → 𝓣₀} (hΘ : ∀ i : Fin K, Measurable (Θ i)) (hind : iIndepFun Θ P) :
    entropyBits (fun ω i ↦ Θ i ω) P = ∑ i : Fin K, entropyBits (Θ i) P := by
  rw [entropyBits_def, shannonEntropyRVReal_def,
    (iIndepFun_iff_map_fun_eq_pi_map fun i ↦ (hΘ i).aemeasurable).1 hind,
    shannonEntropyReal_pi_fin K (fun i ↦ P.map (Θ i)), Finset.sum_div]
  simp_rw [entropyBits_def, shannonEntropyRVReal_def]

end InformationCalculus

/-! ### 3. Bayesian screening score and binary KL representation of screening quality -/

section ScreeningScoreAndBinaryKL

variable {Ω 𝓩 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝓩]

/-- Almost everywhere under $P_\# Z$, `bayesScore P T Z` agrees with
`(bayesPosterior P T Z · true).toReal`. -/
theorem bayesScore_ae_eq_bayesPosterior_true (P : Measure Ω) [IsProbabilityMeasure P]
    {T : Ω → Bool} {Z : Ω → 𝓩} (hT : Measurable T) (hZ : Measurable Z) :
    bayesScore P T Z =ᵐ[P.map Z] fun z ↦ (bayesPosterior P T Z z true).toReal := by
  filter_upwards [ae_rnDeriv_restrict_map_sum_eq_one P hT hZ,
    bayesPosterior_ae_eq_rnDeriv P hT hZ true] with z hz hpost
  rw [bayesScore_def, hpost]
  exact min_eq_left (ENNReal.toReal_mono ENNReal.one_ne_top (hz.2 ▸ Finset.single_le_sum
    (f := fun b : Bool ↦ ((P.restrict {ω | T ω = b}).map Z).rnDeriv (P.map Z) z)
    (fun _ _ ↦ by positivity) (Finset.mem_univ true)))

/-- Conditional-expectation identity $\mathbb{E}[\mathbf{1}_{T = \mathrm{true}} \, g(Z)] =
\mathbb{E}[\eta(Z) \, g(Z)]$ for measurable $g : \mathcal{Z} \to \mathbb{R}$. -/
theorem integral_indicator_true_mul_eq_bayesScore (P : Measure Ω) [IsProbabilityMeasure P]
    {T : Ω → Bool} {Z : Ω → 𝓩} {g : 𝓩 → ℝ} (hT : Measurable T) (hZ : Measurable Z)
    (hg : Measurable g) :
    ∫ ω, (if T ω then g (Z ω) else 0) ∂P = ∫ ω, bayesScore P T Z (Z ω) * g (Z ω) ∂P := by
  have _ : IsFiniteMeasure ((P.restrict {ω | T ω = true}).map Z) := Measure.isFiniteMeasure_map _ _
  have hrn_ae : (fun z ↦ (((P.restrict {ω | T ω = true}).map Z).rnDeriv (P.map Z) z).toReal * g z)
      =ᵐ[P.map Z] fun z ↦ bayesScore P T Z z * g z := by
    filter_upwards [bayesScore_ae_eq_bayesPosterior_true P hT hZ,
      bayesPosterior_ae_eq_rnDeriv P hT hZ true] with z hs hp; rw [hs, hp]
  simp_rw [show ∀ ω : Ω, (if T ω then g (Z ω) else 0) =
      (T ⁻¹' {true}).indicator (fun ω' ↦ g (Z ω')) ω from fun ω ↦ by cases h : T ω <;> simp [h]]
  rw [integral_indicator (hT (measurableSet_singleton true)),
    show T ⁻¹' {true} = {ω | T ω = true} from rfl,
    ← integral_map hZ.aemeasurable hg.aestronglyMeasurable,
    ← MeasureTheory.integral_rnDeriv_smul (restrict_map_ac_map P T hZ true)]
  simp_rw [smul_eq_mul]; rw [integral_congr_ae hrn_ae,
    integral_map (f := fun z ↦ bayesScore P T Z z * g z) hZ.aemeasurable
      ((measurable_bayesScore P T Z).mul hg).aestronglyMeasurable]

/-- Set-integral specialization of `integral_indicator_true_mul_eq_bayesScore` on $Z^{-1}(A)$. -/
theorem setIntegral_bayesScore_eq (P : Measure Ω) [IsProbabilityMeasure P] {T : Ω → Bool}
    {Z : Ω → 𝓩} (hT : Measurable T) (hZ : Measurable Z) {A : Set 𝓩} (hA : MeasurableSet A) :
    ∫ ω in Z ⁻¹' A, bayesScore P T Z (Z ω) ∂P = P.real ({ω | T ω = true} ∩ Z ⁻¹' A) := by
  have h := integral_indicator_true_mul_eq_bayesScore P hT hZ
    (measurable_const.indicator hA : Measurable (A.indicator (fun _ ↦ (1 : ℝ))))
  simp_rw [show ∀ ω : Ω, (if T ω then A.indicator (fun _ ↦ (1 : ℝ)) (Z ω) else 0) =
      (T ⁻¹' {true} ∩ Z ⁻¹' A).indicator (fun _ ↦ (1 : ℝ)) ω from fun ω ↦ by
    by_cases h1 : T ω = true <;> by_cases h2 : Z ω ∈ A <;> simp [h1, h2],
    show ∀ ω : Ω, bayesScore P T Z (Z ω) * A.indicator (fun _ ↦ (1 : ℝ)) (Z ω) =
      (Z ⁻¹' A).indicator (fun ω' ↦ bayesScore P T Z (Z ω')) ω from fun ω ↦ by
    by_cases h2 : Z ω ∈ A <;> simp [h2]] at h
  rw [integral_indicator ((hT (measurableSet_singleton true)).inter (hZ hA)),
    integral_indicator (hZ hA), setIntegral_one_eq_measureReal] at h; exact h.symm

/-- Boolean-rule specialization $\mathbb{P}(T = \mathrm{true} \wedge s(Z) = \mathrm{true}) =
\mathbb{E}[\mathbf{1}_{s(Z)} \eta(Z)]$. -/
theorem probReal_true_and_eq_integral_bayesScore (P : Measure Ω) [IsProbabilityMeasure P]
    {T : Ω → Bool} {Z : Ω → 𝓩} {s : 𝓩 → Bool} (hT : Measurable T) (hZ : Measurable Z)
    (hs : Measurable s) : P.real {ω | T ω = true ∧ s (Z ω) = true} =
      ∫ ω, (if s (Z ω) then bayesScore P T Z (Z ω) else 0) ∂P := by
  have h := setIntegral_bayesScore_eq P hT hZ (hs (measurableSet_singleton true))
  rw [← integral_indicator (hZ (hs (measurableSet_singleton true))),
    show ({ω | T ω = true} ∩ Z ⁻¹' (s ⁻¹' {true})) = {ω | T ω = true ∧ s (Z ω) = true} by
      ext; simp] at h
  simp_rw [show ∀ ω : Ω, (Z ⁻¹' (s ⁻¹' {true})).indicator (fun ω' ↦ bayesScore P T Z (Z ω')) ω =
      (if s (Z ω) then bayesScore P T Z (Z ω) else 0) from fun ω ↦ by
    cases hsz : s (Z ω) <;> simp [hsz]] at h; exact h.symm

/-- Tower expectation $\mathbb{E}[\eta(Z)] = \mathbb{P}(T = \mathrm{true})$. -/
theorem integral_bayesScore_eq (P : Measure Ω) [IsProbabilityMeasure P] {T : Ω → Bool} {Z : Ω → 𝓩}
    (hT : Measurable T) (hZ : Measurable Z) :
    ∫ ω, bayesScore P T Z (Z ω) ∂P = P.real {ω | T ω = true} := by
  simpa using setIntegral_bayesScore_eq P hT hZ MeasurableSet.univ

private lemma mul_log_div_eq {x y : ℝ} (hy : y ≠ 0) :
    x * Real.log (x / y) = x * Real.log x - x * Real.log y := by
  by_cases hx : x = 0 <;> [simp [hx]; (rw [Real.log_div hx hy]; ring)]

private lemma klDiv_pmf_bool_eq_ofReal_binaryKLDiv (q r : PMF Bool) {p : ℝ}
    (hr_true : (r true).toReal = p) (hp : p ∈ Set.Ioo 0 1) :
    klDiv q.toMeasure r.toMeasure =
      ENNReal.ofReal (InformationTheory.binaryKLDiv (q true).toReal p) := by
  have hr_false : (r false).toReal = 1 - p := by
    have h1 := r.sum_toReal_eq_one; rw [Fintype.sum_bool, hr_true] at h1; linarith
  have hq_false : (q false).toReal = 1 - (q true).toReal := by
    have h1 := q.sum_toReal_eq_one; rw [Fintype.sum_bool] at h1; linarith
  have hsub : q.support ⊆ r.support := fun b _ ↦ by
    rw [PMF.mem_support_iff]; intro hrb; cases b <;>
      [linarith [hp.2, (show (r false).toReal = 0 by simp [hrb])];
        linarith [hp.1, (show (r true).toReal = 0 by simp [hrb])]]
  have hce := pmfCrossEntropy_eq_pmfShannonEntropy_add_klDiv q r
  rw [pmfCrossEntropy_fintype hsub, pmfShannonEntropy_eq_ofReal_pmfShannonEntropyReal] at hce
  have hu_mem : (q true).toReal ∈ Set.Icc 0 1 :=
    ⟨ENNReal.toReal_nonneg, ENNReal.toReal_mono ENNReal.one_ne_top (q.coe_le_one true)⟩
  have halg : (∑ b : Bool, -(q b).toReal * Real.log (r b).toReal) =
      pmfShannonEntropyReal q + InformationTheory.binaryKLDiv (q true).toReal p := by
    rw [Fintype.sum_bool, pmfShannonEntropyReal_def, Fintype.sum_bool,
      InformationTheory.binaryKLDiv_def, hr_true, hr_false, hq_false, mul_log_div_eq hp.1.ne',
      mul_log_div_eq (sub_pos.mpr hp.2).ne', Real.negMulLog, Real.negMulLog]; ring
  rw [halg, ENNReal.ofReal_add (pmfShannonEntropyReal_nonneg q)
    (InformationTheory.binaryKLDiv_nonneg hu_mem hp)] at hce
  exact (ENNReal.add_right_inj ENNReal.ofReal_ne_top).1 hce.symm

/-- Binary KL representation of screening quality: for prevalence
$p = \mathbb{P}(T = \mathrm{true}) \in (0, 1)$,
$\mathrm{I}(T; Z) = \mathbb{E}[\mathrm{kl}(\eta(Z) \Vert p)] / \ln 2$. -/
theorem screeningQuality_eq_integral_binaryKLDiv (P : Measure Ω) [IsProbabilityMeasure P]
    {T : Ω → Bool} {Z : Ω → 𝓩} {p : ℝ} (hT : Measurable T) (hZ : Measurable Z)
    (hp_eq : P.real {ω | T ω = true} = p) (hp : p ∈ Set.Ioo 0 1) :
    screeningQuality T Z P =
      (∫ ω, InformationTheory.binaryKLDiv (bayesScore P T Z (Z ω)) p ∂P) / Real.log 2 := by
  rw [screeningQuality_def, mutualInfoBits_def]; congr 1
  have hr_true : (priorPMF P T hT true).toReal = p := by
    rw [priorPMF_apply, ← measureReal_def, hp_eq]
  have hae : (fun z ↦ klDiv (bayesPosterior P T Z z).toMeasure (priorPMF P T hT).toMeasure)
      =ᵐ[P.map Z] fun z ↦
        ENNReal.ofReal (InformationTheory.binaryKLDiv (bayesScore P T Z z) p) := by
    filter_upwards [bayesScore_ae_eq_bayesPosterior_true P hT hZ] with z hz
    rw [klDiv_pmf_bool_eq_ofReal_binaryKLDiv (bayesPosterior P T Z z) (priorPMF P T hT) hr_true hp,
      hz]
  have hm_kl : Measurable fun z ↦ InformationTheory.binaryKLDiv (bayesScore P T Z z) p :=
    (InformationTheory.continuousOn_binaryKLDiv_prod.comp_continuous
      (continuous_id.prodMk continuous_const) fun _ ↦ ⟨trivial, hp⟩).measurable.comp
      (measurable_bayesScore P T Z)
  have hnn : ∀ z : 𝓩, 0 ≤ InformationTheory.binaryKLDiv (bayesScore P T Z z) p := fun z ↦
    InformationTheory.binaryKLDiv_nonneg ⟨bayesScore_nonneg P T Z z, bayesScore_le_one P T Z z⟩ hp
  have hint : Integrable (fun ω ↦ InformationTheory.binaryKLDiv (bayesScore P T Z (Z ω)) p) P := by
    refine Integrable.of_bound (hm_kl.comp hZ).aestronglyMeasurable
      (-Real.log p - Real.log (1 - p)) (Filter.Eventually.of_forall fun ω ↦ ?_)
    set u := bayesScore P T Z (Z ω)
    have hu0 : 0 ≤ u := bayesScore_nonneg P T Z (Z ω)
    have hu1 : u ≤ 1 := bayesScore_le_one P T Z (Z ω)
    rw [Real.norm_of_nonneg (hnn (Z ω)), InformationTheory.binaryKLDiv_def,
      mul_log_div_eq hp.1.ne', mul_log_div_eq (sub_pos.mpr hp.2).ne']
    nlinarith [mul_nonpos_of_nonneg_of_nonpos hu0 (Real.log_nonpos hu0 hu1),
      mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hu1)
        (Real.log_nonpos (sub_nonneg.mpr hu1) (by linarith)),
      Real.log_nonpos hp.1.le hp.2.le,
      Real.log_nonpos (sub_pos.mpr hp.2).le (by linarith [hp.1])]
  have hm_ofReal : Measurable fun z ↦
      ENNReal.ofReal (InformationTheory.binaryKLDiv (bayesScore P T Z z) p) :=
    ENNReal.measurable_ofReal.comp hm_kl
  rw [mutualInfoRV_eq_lintegral_klDiv_bayesPosterior P hT hZ, lintegral_congr_ae hae,
    lintegral_map hm_ofReal hZ,
    ← integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall fun ω ↦ hnn (Z ω))
      hint.aestronglyMeasurable]

end ScreeningScoreAndBinaryKL

end Papers.arxiv_2602_09127
