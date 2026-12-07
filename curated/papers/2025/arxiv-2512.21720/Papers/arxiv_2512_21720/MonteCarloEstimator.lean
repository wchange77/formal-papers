module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shizhe He, Avanika Narayan, Ishan S. Khare,
   Scott W. Linderman, Christopher Ré, Dan Biderman, "An Information Theoretic Perspective on
   Agentic System Design", arXiv:2512.21720 (v1), https://arxiv.org/abs/2512.21720v1. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.ChannelCapacity.Defs
public import PaperLib.InformationTheory.KullbackLeibler.MutualInformation
public import PaperLib.InformationTheory.RateDistortion.Defs
public import Mathlib.InformationTheory.KullbackLeibler.DataProcessing
public import Mathlib.Probability.Kernel.Composition.Comp
import Mathlib.Data.Fin.VecNotation
import Mathlib.Probability.Kernel.Composition.KernelLemmas
import Mathlib.Probability.ProbabilityMassFunction.Integrals
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Monte Carlo Mutual Information Estimator and Samplewise Upper Bounds

This module formalizes the two-stage compressor–predictor Markov channel cascade, the leave-one-in
Monte Carlo mutual information estimator $\hat{I}(X; Z)$ (along with its query-conditioned and
zero-clipped variants), and the samplewise $\log N$ upper bound, log-sum-exp shift decompositions,
equality characterization, and tightness results from He, Narayan, Khare, Linderman, Ré, and
Biderman, *"An Information Theoretic Perspective on Agentic System Design"* (`arXiv:2512.21720v1`).

All declarations are proved under standard Lean axioms on canonical Markov kernel and discrete
channel carriers without finite-alphabet restrictions on the samplewise estimator bounds.

## Main declarations

- `Papers.arxiv_2512_21720.mutualInfo_compKernel_le`,
  `Papers.arxiv_2512_21720.compDiscreteChannel`,
  `Papers.arxiv_2512_21720.channelMutualInfoNat_compDiscreteChannel_le`,
  `Papers.arxiv_2512_21720.channelMutualInfo_compDiscreteChannel_le`: two-stage compressor–
  predictor Markov cascade $X \to Z \to Y$ and its data processing inequalities.
- `Papers.arxiv_2512_21720.channelMutualInfoNat_eq_toReal_klDiv`,
  `Papers.arxiv_2512_21720.channelMutualInfoNat_eq_sum_log_div_marginal`: Kullback–Leibler and
  marginal-encoder expectation representations of discrete channel mutual information.
- `Papers.arxiv_2512_21720.mcMutualInfoEstimator`,
  `Papers.arxiv_2512_21720.pmfMCMutualInfoEstimator`,
  `Papers.arxiv_2512_21720.condMCMutualInfoEstimator`,
  `Papers.arxiv_2512_21720.clippedMCMutualInfoEstimator`: leave-one-in Monte Carlo mutual
  information estimator, discrete-channel specialization, query conditioning, and zero-clipping.
- `Papers.arxiv_2512_21720.mcMutualInfoEstimator_le_log`,
  `Papers.arxiv_2512_21720.pmfMCMutualInfoEstimator_le_log`,
  `Papers.arxiv_2512_21720.clippedMCMutualInfoEstimator_le_log`: samplewise $\log N$ upper bound
  across arbitrary alphabets.
- `Papers.arxiv_2512_21720.sum_eq_exp_mul_sum_exp_sub`,
  `Papers.arxiv_2512_21720.mcMutualInfoEstimator_eq_log_sub_avg_log_sum_exp`,
  `Papers.arxiv_2512_21720.mcMutualInfoEstimator_eq_log_sub_avg_log_one_add`,
  `Papers.arxiv_2512_21720.mcMutualInfoEstimator_eq_log_iff`,
  `Papers.arxiv_2512_21720.log_sub_log_one_add_le_mcMutualInfoEstimator`,
  `Papers.arxiv_2512_21720.pmfMCMutualInfoEstimator_idChannel_eq_log`,
  `Papers.arxiv_2512_21720.exists_pos_channel_pmfMCMutualInfoEstimator_gt`: log-sum-exp shift
  identities, exact equality condition, quantitative $\varepsilon$-tightness, and supremum
  tightness over strictly positive channels.
- `Papers.arxiv_2512_21720.mcMutualInfoEstimator_le_zero_of_diag_le_offDiag`,
  `Papers.arxiv_2512_21720.mcMutualInfoEstimator_lt_zero_of_diag_lt_offDiag`,
  `Papers.arxiv_2512_21720.erratum_preliminaries_offDiag_dominates_counterexample`,
  `Papers.arxiv_2512_21720.tendsto_pmfMCMutualInfoEstimator_bsc_flipped_atBot`: sharp negative
  regime and binary symmetric channel counterexample when off-diagonal likelihoods dominate.

## Source correspondence

- `sections/preliminaries.tex` (`\label{sec:info-theoretic-setup}`, lines 37–41, 69–86):
  two-stage cascade $X \to Z \to Y$, KL / marginal-likelihood representation, Monte Carlo estimator
  $\hat{I}(X; Z)$, query conditioning, and zero-clipping.
- `sections/appendix.tex` (`\label{sec:mutual-information-bounds}`, lines 85–124): samplewise upper
  bound $\hat{I}(X; Z) \le \log N$, log-sum-exp shift identity, and asymptotic tightness when
  $p(z_{ij} \mid x_i) \gg p(z_{ij} \mid x_l)$ for $l \ne i$.

## Formalization Notes

In `arXiv:2512.21720v1`, `sections/preliminaries.tex` (line 80) states that the upper bound
$\log N$ is achieved when $p(z_{ij} \mid x_i) \gg p(z_{ij} \mid x_l)$ *or*
$p(z_{ij} \mid x_i) \ll p(z_{ij} \mid x_l)$ for all $l \ne i$ (whereas Appendix B.2,
`sections/appendix.tex` lines 109 and 118, retains only the first regime). When
$p(z_{ij} \mid x_i) \le p(z_{ij} \mid x_l)$ for all $l \ne i$, we instead have
$\hat{I}(X; Z) \le 0$ (`mcMutualInfoEstimator_le_zero_of_diag_le_offDiag`), strictly negative for
$N \ge 2$ under strict inequality (`mcMutualInfoEstimator_lt_zero_of_diag_lt_offDiag`), and
diverging to $-\infty$ as $p(z_{ij} \mid x_i) / p(z_{ij} \mid x_l) \to 0^+$
(`erratum_preliminaries_offDiag_dominates_counterexample`,
`tendsto_pmfMCMutualInfoEstimator_bsc_flipped_atBot`). See `README.md#formalization-notes`.
-/

public section

noncomputable section

namespace Papers.arxiv_2512_21720

open scoped BigOperators ENNReal NNReal Topology
open Filter InformationTheory MeasureTheory ProbabilityTheory Set

/-! ### Section 1: Two-Stage Compressor–Predictor Cascade and Data Processing Inequality -/

private lemma parallelComp_id_comp_compProd {X Z Y : Type*} [MeasurableSpace X] [MeasurableSpace Z]
    [MeasurableSpace Y] (μ : Measure X) [SFinite μ] (κ : Kernel X Z) [IsSFiniteKernel κ]
    (η : Kernel Z Y) [IsSFiniteKernel η] : (Kernel.id ∥ₖ η) ∘ₘ (μ ⊗ₘ κ) = μ ⊗ₘ (η ∘ₖ κ) := by
  rw [Measure.compProd_eq_comp_prod, Measure.compProd_eq_comp_prod, Measure.comp_assoc,
    Kernel.parallelComp_comp_prod, Kernel.id_comp]

/-- Data processing inequality for a two-stage Markov kernel cascade $X \to Z \to Y$: composing a
compressor kernel `κ : Kernel X Z` with a predictor kernel `η : Kernel Z Y` cannot increase mutual
information with the source law `μ`. -/
theorem mutualInfo_compKernel_le {X Z Y : Type*} [MeasurableSpace X] [MeasurableSpace Z]
    [MeasurableSpace Y] (μ : Measure X) [IsProbabilityMeasure μ] (κ : Kernel X Z)
    [IsMarkovKernel κ] (η : Kernel Z Y) [IsMarkovKernel η] :
    mutualInfo (μ ⊗ₘ (η ∘ₖ κ)) ≤ mutualInfo (μ ⊗ₘ κ) := by
  rw [mutualInfo_def, mutualInfo_def, Measure.fst_compProd, Measure.snd_compProd,
    Measure.fst_compProd, Measure.snd_compProd, ← parallelComp_id_comp_compProd μ κ η]
  have hprod : (Kernel.id ∥ₖ η) ∘ₘ (μ.prod (κ ∘ₘ μ)) = μ.prod ((η ∘ₖ κ) ∘ₘ μ) := by
    rw [← Measure.compProd_const, parallelComp_id_comp_compProd, Kernel.comp_const,
      Measure.comp_assoc, Measure.compProd_const]
  rw [← hprod]
  exact klDiv_comp_right_le (μ ⊗ₘ κ) (μ.prod (κ ∘ₘ μ)) (Kernel.id ∥ₖ η)

private def discreteChannelToKernel {α β : Type*} [MeasurableSpace α] [Countable α]
    [MeasurableSingletonClass α] [MeasurableSpace β] (W : DiscreteChannel α β) : Kernel α β :=
  ⟨fun a ↦ (W a).toMeasure, measurable_of_countable _⟩

private lemma discreteChannelToKernel_apply {α β : Type*} [MeasurableSpace α] [Countable α]
    [MeasurableSingletonClass α] [MeasurableSpace β] (W : DiscreteChannel α β) (a : α) :
    discreteChannelToKernel W a = (W a).toMeasure := by rfl

private instance instIsMarkovKernelDiscreteChannelToKernel {α β : Type*} [MeasurableSpace α]
    [Countable α] [MeasurableSingletonClass α] [MeasurableSpace β] (W : DiscreteChannel α β) :
    IsMarkovKernel (discreteChannelToKernel W) :=
  ⟨fun a ↦ PMF.toMeasure.isProbabilityMeasure (W a)⟩

private lemma channelJointPMF_toMeasure_eq_compProd {X B : Type*} [Countable X] [Countable B]
    [MeasurableSpace X] [MeasurableSingletonClass X] [MeasurableSpace B]
    [MeasurableSingletonClass B] (p : PMF X) (W : DiscreteChannel X B) :
    (channelJointPMF p W).toMeasure = p.toMeasure ⊗ₘ discreteChannelToKernel W :=
  Measure.ext_of_singleton fun ⟨x, b⟩ ↦ by
    rw [PMF.toMeasure_apply_singleton _ (x, b) (measurableSet_singleton _), channelJointPMF_apply,
      ← Set.singleton_prod_singleton, Measure.compProd_apply_prod (measurableSet_singleton x)
        (measurableSet_singleton b), Measure.restrict_singleton, lintegral_smul_measure,
      lintegral_dirac, discreteChannelToKernel_apply,
      PMF.toMeasure_apply_singleton _ x (measurableSet_singleton x),
      PMF.toMeasure_apply_singleton _ b (measurableSet_singleton b), smul_eq_mul]

section Cascade

variable {X Z Y : Type*}

/-- Sequential composition $(W_1 \circ W_2)(x) = (W_1 x).\mathrm{bind}\, W_2$ of a discrete
compressor channel `W₁ : DiscreteChannel X Z` and predictor channel `W₂ : DiscreteChannel Z Y`. -/
def compDiscreteChannel (W₁ : DiscreteChannel X Z) (W₂ : DiscreteChannel Z Y) :
    DiscreteChannel X Y := fun x ↦ (W₁ x).bind W₂

/-- Definitional unfolding of `compDiscreteChannel`. -/
lemma compDiscreteChannel_def (W₁ : DiscreteChannel X Z) (W₂ : DiscreteChannel Z Y) :
    compDiscreteChannel W₁ W₂ = fun x ↦ (W₁ x).bind W₂ := by rfl

/-- Pointwise evaluation of `compDiscreteChannel W₁ W₂` at input `x`. -/
@[simp, grind =]
theorem compDiscreteChannel_apply (W₁ : DiscreteChannel X Z) (W₂ : DiscreteChannel Z Y) (x : X) :
    compDiscreteChannel W₁ W₂ x = (W₁ x).bind W₂ := by rfl

/-- Associativity of sequential discrete channel composition. -/
theorem compDiscreteChannel_assoc {W : Type*} (W₁ : DiscreteChannel X Z)
    (W₂ : DiscreteChannel Z Y) (W₃ : DiscreteChannel Y W) :
    compDiscreteChannel (compDiscreteChannel W₁ W₂) W₃ =
      compDiscreteChannel W₁ (compDiscreteChannel W₂ W₃) :=
  funext fun x ↦ by simp [compDiscreteChannel_def, PMF.bind_bind]

/-- Output marginal compatibility for sequential discrete channel composition. -/
theorem channelOutputPMF_compDiscreteChannel (p : PMF X) (W₁ : DiscreteChannel X Z)
    (W₂ : DiscreteChannel Z Y) :
    channelOutputPMF p (compDiscreteChannel W₁ W₂) =
      channelOutputPMF (channelOutputPMF p W₁) W₂ := by
  simp [channelOutputPMF_def, compDiscreteChannel_def, PMF.bind_bind]

/-- Natural-base channel mutual information equals the real Kullback–Leibler divergence between the
joint distribution `(channelJointPMF p W₁).toMeasure` and the product of its marginals. -/
theorem channelMutualInfoNat_eq_toReal_klDiv [Fintype X] [Fintype Z] [MeasurableSpace X]
    [MeasurableSingletonClass X] [MeasurableSpace Z] [MeasurableSingletonClass Z] (p : PMF X)
    (W₁ : DiscreteChannel X Z) :
    channelMutualInfoNat p W₁ =
      (klDiv (channelJointPMF p W₁).toMeasure
        (p.toMeasure.prod (channelOutputPMF p W₁).toMeasure)).toReal := by
  rw [← toReal_mutualInfo_channelJointPMF_eq_channelMutualInfoNat p W₁, mutualInfo_def,
    show (channelJointPMF p W₁).toMeasure.fst = p.toMeasure by
      rw [Measure.fst, PMF.toMeasure_map _ _ measurable_fst, map_fst_channelJointPMF],
    show (channelJointPMF p W₁).toMeasure.snd = (channelOutputPMF p W₁).toMeasure by
      rw [Measure.snd, PMF.toMeasure_map _ _ measurable_snd, map_snd_channelJointPMF]]

/-- Marginal-encoder expectation formula for natural-base discrete channel mutual information:
$I_{\mathrm{nat}}(p, W_1) = \sum_{x, z} p(x) W_1(z \mid x)
\log(W_1(z \mid x) / \sum_{x'} p(x') W_1(z \mid x'))$. -/
theorem channelMutualInfoNat_eq_sum_log_div_marginal [Fintype X] [Fintype Z] (p : PMF X)
    (W₁ : DiscreteChannel X Z) :
    channelMutualInfoNat p W₁ = ∑ x : X, ∑ z : Z, (p x).toReal * (W₁ x z).toReal *
      Real.log ((W₁ x z).toReal / ∑ x' : X, (p x').toReal * (W₁ x' z).toReal) := by
  rw [channelMutualInfoNat_def]; simp_rw [toReal_channelOutputPMF_apply]

/-- Discrete data processing inequality in nats for a two-stage compressor–predictor cascade. -/
theorem channelMutualInfoNat_compDiscreteChannel_le [Fintype X] [Fintype Z] [Fintype Y]
    (p : PMF X) (W₁ : DiscreteChannel X Z) (W₂ : DiscreteChannel Z Y) :
    channelMutualInfoNat p (compDiscreteChannel W₁ W₂) ≤ channelMutualInfoNat p W₁ := by
  let _ : MeasurableSpace X := ⊤; let _ : MeasurableSpace Z := ⊤; let _ : MeasurableSpace Y := ⊤
  have _ : MeasurableSingletonClass X := ⟨fun _ ↦ trivial⟩
  have _ : MeasurableSingletonClass Z := ⟨fun _ ↦ trivial⟩
  have _ : MeasurableSingletonClass Y := ⟨fun _ ↦ trivial⟩
  let κ := discreteChannelToKernel W₁; let η := discreteChannelToKernel W₂
  have hcomp : discreteChannelToKernel (compDiscreteChannel W₁ W₂) = η ∘ₖ κ := by
    ext x s _hs; refine congr_arg (fun μ : Measure Y ↦ μ s) (Measure.ext_of_singleton fun y ↦ ?_)
    rw [discreteChannelToKernel_apply,
      PMF.toMeasure_apply_singleton _ y (measurableSet_singleton _), compDiscreteChannel_apply,
      PMF.bind_apply, tsum_fintype, Kernel.comp_apply' _ _ x (measurableSet_singleton y)]
    change ∑ z : Z, W₁ x z * W₂ z y = ∫⁻ z, (η z) {y} ∂(W₁ x).toMeasure
    rw [lintegral_fintype]; refine Finset.sum_congr rfl fun z _ ↦ ?_
    rw [show η z = (W₂ z).toMeasure from discreteChannelToKernel_apply W₂ z,
      PMF.toMeasure_apply_singleton _ y (measurableSet_singleton y),
      PMF.toMeasure_apply_singleton _ z (measurableSet_singleton z), mul_comm]
  rw [← toReal_mutualInfo_channelJointPMF_eq_channelMutualInfoNat p (compDiscreteChannel W₁ W₂),
    ← toReal_mutualInfo_channelJointPMF_eq_channelMutualInfoNat p W₁]
  refine ENNReal.toReal_mono (mutualInfo_ne_top_of_fintype _) ?_
  rw [channelJointPMF_toMeasure_eq_compProd, channelJointPMF_toMeasure_eq_compProd, hcomp]
  exact mutualInfo_compKernel_le p.toMeasure κ η

/-- Base-$2$ discrete data processing inequality (in bits) for a two-stage cascade. -/
theorem channelMutualInfo_compDiscreteChannel_le [Fintype X] [Fintype Z] [Fintype Y] (p : PMF X)
    (W₁ : DiscreteChannel X Z) (W₂ : DiscreteChannel Z Y) :
    channelMutualInfo p (compDiscreteChannel W₁ W₂) ≤ channelMutualInfo p W₁ := by
  refine le_of_mul_le_mul_left ?_ (Real.log_pos one_lt_two)
  simpa only [channelMutualInfoNat_eq_log_two_mul_channelMutualInfo] using
    channelMutualInfoNat_compDiscreteChannel_le p W₁ W₂

end Cascade

/-! ### Section 2: Monte Carlo Mutual Information Estimator and Samplewise Bounds -/

section Estimators

variable {X Z : Type*} {N M : ℕ}

/-- Leave-one-in Monte Carlo mutual information estimator
$\hat{I}(X; Z) = \frac{1}{N M} \sum_{i=1}^N \sum_{j=1}^M \left[\log L(x_i, z_{ij}) -
\log\left(\frac{1}{N} \sum_{l=1}^N L(x_l, z_{ij})\right)\right]$. -/
def mcMutualInfoEstimator (L : X → Z → ℝ) (x : Fin N → X) (z : Fin N → Fin M → Z) : ℝ :=
  ((N : ℝ) * (M : ℝ))⁻¹ * ∑ i : Fin N, ∑ j : Fin M,
    (Real.log (L (x i) (z i j)) - Real.log ((N : ℝ)⁻¹ * ∑ l : Fin N, L (x l) (z i j)))

/-- Definitional unfolding of `mcMutualInfoEstimator`. -/
lemma mcMutualInfoEstimator_def (L : X → Z → ℝ) :
    mcMutualInfoEstimator (N := N) (M := M) L =
      fun x z ↦ ((N : ℝ) * (M : ℝ))⁻¹ * ∑ i : Fin N, ∑ j : Fin M,
        (Real.log (L (x i) (z i j)) - Real.log ((N : ℝ)⁻¹ * ∑ l : Fin N, L (x l) (z i j))) := by
  rfl

/-- Pointwise evaluation formula for `mcMutualInfoEstimator L x z`. -/
@[grind =]
theorem mcMutualInfoEstimator_apply (L : X → Z → ℝ) (x : Fin N → X)
    (z : Fin N → Fin M → Z) :
    mcMutualInfoEstimator L x z = ((N : ℝ) * (M : ℝ))⁻¹ * ∑ i : Fin N, ∑ j : Fin M,
      (Real.log (L (x i) (z i j)) - Real.log ((N : ℝ)⁻¹ * ∑ l : Fin N, L (x l) (z i j))) := by
  rfl

/-- Specialization of `mcMutualInfoEstimator` to a `PMF`-valued discrete channel `W`. -/
def pmfMCMutualInfoEstimator (W : DiscreteChannel X Z) (x : Fin N → X)
    (z : Fin N → Fin M → Z) : ℝ :=
  mcMutualInfoEstimator (fun x' z' ↦ (W x' z').toReal) x z

/-- Definitional unfolding of `pmfMCMutualInfoEstimator`. -/
lemma pmfMCMutualInfoEstimator_def (W : DiscreteChannel X Z) :
    pmfMCMutualInfoEstimator (N := N) (M := M) W =
      mcMutualInfoEstimator (fun x' z' ↦ (W x' z').toReal) := by rfl

/-- Pointwise reduction of `pmfMCMutualInfoEstimator` to `mcMutualInfoEstimator`. -/
@[simp, grind =]
theorem pmfMCMutualInfoEstimator_apply (W : DiscreteChannel X Z)
    (x : Fin N → X) (z : Fin N → Fin M → Z) :
    pmfMCMutualInfoEstimator W x z =
      mcMutualInfoEstimator (fun x' z' ↦ (W x' z').toReal) x z := by rfl

/-- Query-conditioned Monte Carlo mutual information estimator evaluated at query `q : Q`. -/
def condMCMutualInfoEstimator {Q : Type*} (L : Q → X → Z → ℝ) (q : Q) (x : Fin N → X)
    (z : Fin N → Fin M → Z) : ℝ :=
  mcMutualInfoEstimator (L q) x z

/-- Definitional unfolding of `condMCMutualInfoEstimator`. -/
lemma condMCMutualInfoEstimator_def {Q : Type*} (L : Q → X → Z → ℝ) (q : Q) :
    condMCMutualInfoEstimator (N := N) (M := M) L q = mcMutualInfoEstimator (L q) := by rfl

/-- Pointwise reduction of `condMCMutualInfoEstimator` to `mcMutualInfoEstimator`. -/
@[simp, grind =]
theorem condMCMutualInfoEstimator_apply {Q : Type*} (L : Q → X → Z → ℝ) (q : Q)
    (x : Fin N → X) (z : Fin N → Fin M → Z) :
    condMCMutualInfoEstimator L q x z = mcMutualInfoEstimator (L q) x z := by rfl

/-- Zero-clipped Monte Carlo mutual information estimator $\max(\hat{I}(X; Z), 0)$. -/
def clippedMCMutualInfoEstimator (L : X → Z → ℝ) (x : Fin N → X) (z : Fin N → Fin M → Z) : ℝ :=
  max (mcMutualInfoEstimator L x z) 0

/-- Definitional unfolding of `clippedMCMutualInfoEstimator`. -/
lemma clippedMCMutualInfoEstimator_def (L : X → Z → ℝ) :
    clippedMCMutualInfoEstimator (N := N) (M := M) L =
      fun x z ↦ max (mcMutualInfoEstimator L x z) 0 := by rfl

/-- Pointwise evaluation of `clippedMCMutualInfoEstimator`. -/
@[simp, grind =]
theorem clippedMCMutualInfoEstimator_apply (L : X → Z → ℝ) (x : Fin N → X)
    (z : Fin N → Fin M → Z) :
    clippedMCMutualInfoEstimator L x z = max (mcMutualInfoEstimator L x z) 0 := by rfl

/-- The zero-clipped Monte Carlo mutual information estimator is always nonnegative. -/
theorem clippedMCMutualInfoEstimator_nonneg (L : X → Z → ℝ) (x : Fin N → X)
    (z : Fin N → Fin M → Z) : 0 ≤ clippedMCMutualInfoEstimator L x z :=
  le_max_right _ _

/-- The unclipped Monte Carlo estimator never exceeds its zero-clipped counterpart. -/
theorem mcMutualInfoEstimator_le_clippedMCMutualInfoEstimator (L : X → Z → ℝ) (x : Fin N → X)
    (z : Fin N → Fin M → Z) :
    mcMutualInfoEstimator L x z ≤ clippedMCMutualInfoEstimator L x z :=
  le_max_left _ _

/-- When `mcMutualInfoEstimator L x z` is nonnegative, zero-clipping leaves it unchanged. -/
theorem clippedMCMutualInfoEstimator_eq_self_of_nonneg (L : X → Z → ℝ) (x : Fin N → X)
    (z : Fin N → Fin M → Z) (h : 0 ≤ mcMutualInfoEstimator L x z) :
    clippedMCMutualInfoEstimator L x z = mcMutualInfoEstimator L x z :=
  max_eq_left h

/-- Logarithmic expansion of the empirical marginal denominator when $N > 0$. -/
theorem mcMutualInfoEstimator_eq_avg_add_log (hN : 0 < N) (L : X → Z → ℝ) (x : Fin N → X)
    (z : Fin N → Fin M → Z) (hsum_pos : ∀ i j, 0 < ∑ l : Fin N, L (x l) (z i j)) :
    mcMutualInfoEstimator L x z = ((N : ℝ) * (M : ℝ))⁻¹ * ∑ i : Fin N, ∑ j : Fin M,
      (Real.log (L (x i) (z i j)) + Real.log N - Real.log (∑ l : Fin N, L (x l) (z i j))) := by
  rw [mcMutualInfoEstimator_apply]; refine congr_arg _ (Finset.sum_congr rfl fun i _ ↦
    Finset.sum_congr rfl fun j _ ↦ ?_)
  rw [Real.log_mul (inv_ne_zero (by positivity)) (hsum_pos i j).ne', Real.log_inv]; ring

/-- Diagonal likelihood is bounded by the context maximum, which is bounded by the context sum. -/
theorem le_sup_le_sum_likelihood (L : X → Z → ℝ) (x : Fin N → X) (z : Fin N → Fin M → Z)
    (i : Fin N) (j : Fin M) (hL_nonneg : ∀ l, 0 ≤ L (x l) (z i j)) :
    L (x i) (z i j) ≤ Finset.sup' Finset.univ ⟨i, Finset.mem_univ i⟩ (fun l ↦ L (x l) (z i j)) ∧
      Finset.sup' Finset.univ ⟨i, Finset.mem_univ i⟩ (fun l ↦ L (x l) (z i j)) ≤
        ∑ l : Fin N, L (x l) (z i j) :=
  ⟨Finset.le_sup' (fun l ↦ L (x l) (z i j)) (Finset.mem_univ i),
    Finset.sup'_le _ _ fun _ hl ↦ Finset.single_le_sum (fun k _ ↦ hL_nonneg k) hl⟩

/-- **Samplewise Upper Bound**: for $N > 0$, $M > 0$, nonnegative conditional likelihoods
`0 ≤ L (x l) (z i j)`, and positive diagonal likelihoods `0 < L (x i) (z i j)`, the Monte Carlo
mutual information estimator satisfies $\hat{I}(X; Z) \le \log N$. -/
theorem mcMutualInfoEstimator_le_log (hN : 0 < N) (hM : 0 < M) (L : X → Z → ℝ) (x : Fin N → X)
    (z : Fin N → Fin M → Z) (hL_nonneg : ∀ i j l, 0 ≤ L (x l) (z i j))
    (hL_pos : ∀ i j, 0 < L (x i) (z i j)) : mcMutualInfoEstimator L x z ≤ Real.log N := by
  have hle (i : Fin N) (j : Fin M) := (le_sup_le_sum_likelihood L x z i j (hL_nonneg i j)).1.trans
    (le_sup_le_sum_likelihood L x z i j (hL_nonneg i j)).2
  rw [mcMutualInfoEstimator_eq_avg_add_log hN L x z fun i j ↦ (hL_pos i j).trans_le (hle i j)]
  have hNM : 0 < (N : ℝ) * (M : ℝ) := mul_pos (Nat.cast_pos.mpr hN) (Nat.cast_pos.mpr hM)
  refine (mul_le_mul_of_nonneg_left ((Finset.sum_le_sum (g := fun _ ↦ ∑ _ : Fin M, Real.log N)
    fun i _ ↦ Finset.sum_le_sum (g := fun _ ↦ Real.log N) fun j _ ↦ by
      linarith [Real.log_le_log (hL_pos i j) (hle i j)]).trans_eq ?_)
    (inv_nonneg.mpr hNM.le)).trans_eq (inv_mul_cancel_left₀ hNM.ne' (Real.log N))
  simp [Finset.sum_const, nsmul_eq_mul, mul_assoc]

/-- Zero-clipped Monte Carlo estimator upper bound $\max(\hat{I}(X; Z), 0) \le \log N$ for
$N \ge 1$ and $M > 0$. -/
theorem clippedMCMutualInfoEstimator_le_log (hN : 1 ≤ N) (hM : 0 < M) (L : X → Z → ℝ)
    (x : Fin N → X) (z : Fin N → Fin M → Z) (hL_nonneg : ∀ i j l, 0 ≤ L (x l) (z i j))
    (hL_pos : ∀ i j, 0 < L (x i) (z i j)) : clippedMCMutualInfoEstimator L x z ≤ Real.log N :=
  max_le (mcMutualInfoEstimator_le_log hN hM L x z hL_nonneg hL_pos)
    (Real.log_nonneg (by exact_mod_cast hN))

/-- **Discrete-Channel Samplewise Upper Bound**: on any arbitrary (possibly infinite) context and
summary alphabets `X` and `Z`, whenever each sampled summary `z i j` lies in the support of
`W (x i)`, `pmfMCMutualInfoEstimator W x z ≤ Real.log N`. -/
theorem pmfMCMutualInfoEstimator_le_log (hN : 0 < N) (hM : 0 < M) (W : DiscreteChannel X Z)
    (x : Fin N → X) (z : Fin N → Fin M → Z) (hz : ∀ i j, z i j ∈ (W (x i)).support) :
    pmfMCMutualInfoEstimator W x z ≤ Real.log N :=
  mcMutualInfoEstimator_le_log hN hM _ x z (fun _ _ _ ↦ ENNReal.toReal_nonneg) fun i j ↦
    ENNReal.toReal_pos (((W (x i)).mem_support_iff (z i j)).mp (hz i j)) ((W (x i)).apply_ne_top _)

/-! ### Section 3: Log-Sum-Exp Shift Identities, Tightness, and Off-Diagonal Dominance -/

/-- Exact gap decomposition of `mcMutualInfoEstimator` via off-diagonal likelihood ratios. -/
theorem mcMutualInfoEstimator_eq_log_sub_avg_log_one_add (hN : 0 < N) (hM : 0 < M) (L : X → Z → ℝ)
    (x : Fin N → X) (z : Fin N → Fin M → Z) (hL_nonneg : ∀ i j l, 0 ≤ L (x l) (z i j))
    (hL_pos : ∀ i j, 0 < L (x i) (z i j)) :
    mcMutualInfoEstimator L x z = Real.log N - ((N : ℝ) * (M : ℝ))⁻¹ * ∑ i : Fin N, ∑ j : Fin M,
      Real.log (1 + ∑ l ∈ Finset.univ.erase i, L (x l) (z i j) / L (x i) (z i j)) := by
  let R (i : Fin N) (j : Fin M) := ∑ l ∈ Finset.univ.erase i, L (x l) (z i j) / L (x i) (z i j)
  have hsum_eq (i : Fin N) (j : Fin M) :
      ∑ l : Fin N, L (x l) (z i j) = L (x i) (z i j) * (1 + R i j) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), mul_add, mul_one, Finset.mul_sum]
    exact congr_arg _ (Finset.sum_congr rfl fun l _ ↦ (mul_div_cancel₀ _ (hL_pos i j).ne').symm)
  have hone (i : Fin N) (j : Fin M) : 0 < 1 + R i j := add_pos_of_pos_of_nonneg one_pos
    (Finset.sum_nonneg fun l _ ↦ div_nonneg (hL_nonneg i j l) (hL_pos i j).le)
  rw [mcMutualInfoEstimator_eq_avg_add_log hN L x z fun i j ↦
    (mul_pos (hL_pos i j) (hone i j)).trans_eq (hsum_eq i j).symm]
  simp_rw [hsum_eq, show ∀ i j, Real.log (L (x i) (z i j)) + Real.log N -
      Real.log (L (x i) (z i j) * (1 + R i j)) = Real.log N - Real.log (1 + R i j) from
    fun i j ↦ by rw [Real.log_mul (hL_pos i j).ne' (hone i j).ne']; ring,
    Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    mul_sub]
  congr 1; field_simp [Nat.cast_ne_zero.mpr hN.ne', Nat.cast_ne_zero.mpr hM.ne']

/-- Log-sum-exp shift decomposition of `mcMutualInfoEstimator` for strictly positive likelihoods
with shift $c_{ij} = \log L(x_i, z_{ij})$. -/
theorem mcMutualInfoEstimator_eq_log_sub_avg_log_sum_exp (hN : 0 < N) (hM : 0 < M) (L : X → Z → ℝ)
    (x : Fin N → X) (z : Fin N → Fin M → Z) (hL_pos : ∀ i j l, 0 < L (x l) (z i j)) :
    mcMutualInfoEstimator L x z = Real.log N - ((N : ℝ) * (M : ℝ))⁻¹ * ∑ i : Fin N, ∑ j : Fin M,
      Real.log (∑ l : Fin N, Real.exp (Real.log (L (x l) (z i j)) -
        Real.log (L (x i) (z i j)))) := by
  rw [mcMutualInfoEstimator_eq_log_sub_avg_log_one_add hN hM L x z (fun i j l ↦ (hL_pos i j l).le)
    fun i j ↦ hL_pos i j i]; congr 2; refine Finset.sum_congr rfl fun i _ ↦
    Finset.sum_congr rfl fun j _ ↦ congr_arg _ ?_
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), sub_self, Real.exp_zero]; congr 1
  exact Finset.sum_congr rfl fun l _ ↦ by
    rw [Real.exp_sub, Real.exp_log (hL_pos i j l), Real.exp_log (hL_pos i j i)]

/-- Equality condition $\hat{I}(X; Z) = \log N \iff \forall i, j, l \ne i,\, L(x_l, z_{ij}) = 0$. -/
theorem mcMutualInfoEstimator_eq_log_iff (hN : 0 < N) (hM : 0 < M) (L : X → Z → ℝ) (x : Fin N → X)
    (z : Fin N → Fin M → Z) (hL_nonneg : ∀ i j l, 0 ≤ L (x l) (z i j))
    (hL_pos : ∀ i j, 0 < L (x i) (z i j)) :
    mcMutualInfoEstimator L x z = Real.log N ↔ ∀ i j l, l ≠ i → L (x l) (z i j) = 0 := by
  rw [mcMutualInfoEstimator_eq_log_sub_avg_log_one_add hN hM L x z hL_nonneg hL_pos]
  have hNM : ((N : ℝ) * (M : ℝ))⁻¹ ≠ 0 := by positivity
  let S (i : Fin N) (j : Fin M) : ℝ := ∑ l ∈ Finset.univ.erase i, L (x l) (z i j) / L (x i) (z i j)
  have hS (i : Fin N) (j : Fin M) : 0 ≤ S i j :=
    Finset.sum_nonneg fun l _ ↦ div_nonneg (hL_nonneg i j l) (hL_pos i j).le
  have hlog_nn (i : Fin N) (j : Fin M) : 0 ≤ Real.log (1 + S i j) :=
    Real.log_nonneg (by linarith [hS i j])
  refine ⟨fun heq i j l hli ↦ ?_, fun hzero ↦ ?_⟩
  · have hsum0 : (∑ i' : Fin N, ∑ j' : Fin M, Real.log (1 + S i' j')) = 0 :=
      (mul_eq_zero.mp (by linarith : ((N : ℝ) * (M : ℝ))⁻¹ * _ = 0)).resolve_left hNM
    have hij0 := (Finset.sum_eq_zero_iff_of_nonneg fun j' _ ↦ hlog_nn i j').mp
      ((Finset.sum_eq_zero_iff_of_nonneg fun i' _ ↦ Finset.sum_nonneg fun j' _ ↦
        hlog_nn i' j').mp hsum0 i (Finset.mem_univ i)) j (Finset.mem_univ j)
    have hS0 : S i j = 0 := by rcases Real.log_eq_zero.mp hij0 with h | h | h <;> linarith [hS i j]
    exact (div_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg fun l' _ ↦
      div_nonneg (hL_nonneg i j l') (hL_pos i j).le).mp hS0 l
      (Finset.mem_erase.mpr ⟨hli, Finset.mem_univ l⟩))).resolve_right (hL_pos i j).ne'
  · simp_rw [show ∀ i j, (∑ l ∈ Finset.univ.erase i, L (x l) (z i j) / L (x i) (z i j)) = 0 from
      fun i j ↦ Finset.sum_eq_zero fun l hl ↦ by
        rw [hzero i j l (Finset.mem_erase.mp hl).1, zero_div],
      add_zero, Real.log_one, Finset.sum_const_zero, mul_zero, sub_zero]

/-- Quantitative tightness bound: whenever the off-diagonal likelihood-ratio sum is at most
$\varepsilon$, $\log N - \log(1 + \varepsilon) \le \hat{I}(X; Z)$. -/
theorem log_sub_log_one_add_le_mcMutualInfoEstimator (hN : 0 < N) (hM : 0 < M) (L : X → Z → ℝ)
    (x : Fin N → X) (z : Fin N → Fin M → Z) (hL_nonneg : ∀ i j l, 0 ≤ L (x l) (z i j))
    (hL_pos : ∀ i j, 0 < L (x i) (z i j)) {ε : ℝ}
    (hbound : ∀ i j, ∑ l ∈ Finset.univ.erase i, L (x l) (z i j) / L (x i) (z i j) ≤ ε) :
    Real.log N - Real.log (1 + ε) ≤ mcMutualInfoEstimator L x z := by
  rw [mcMutualInfoEstimator_eq_log_sub_avg_log_one_add hN hM L x z hL_nonneg hL_pos]
  have hNM : 0 < (N : ℝ) * (M : ℝ) := mul_pos (Nat.cast_pos.mpr hN) (Nat.cast_pos.mpr hM)
  refine sub_le_sub_left ((mul_le_mul_of_nonneg_left (Finset.sum_le_sum
    (g := fun _ ↦ ∑ _ : Fin M, Real.log (1 + ε)) fun i _ ↦
    Finset.sum_le_sum (g := fun _ ↦ Real.log (1 + ε)) fun j _ ↦ Real.log_le_log
      (add_pos_of_pos_of_nonneg one_pos
        (Finset.sum_nonneg fun l _ ↦ div_nonneg (hL_nonneg i j l) (hL_pos i j).le))
      (by linarith [hbound i j])) (inv_nonneg.mpr hNM.le)).trans_eq ?_) _
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp [Nat.cast_ne_zero.mpr hN.ne', Nat.cast_ne_zero.mpr hM.ne']

/-- When off-diagonal likelihoods dominate diagonal likelihoods (`L (x i) (z i j) ≤ L (x l) (z i j)`
for all `l ≠ i`), $\hat{I}(X; Z) \le 0$. -/
theorem mcMutualInfoEstimator_le_zero_of_diag_le_offDiag (hN : 0 < N) (L : X → Z → ℝ)
    (x : Fin N → X) (z : Fin N → Fin M → Z) (hL_pos : ∀ i j, 0 < L (x i) (z i j))
    (hdom : ∀ i j l, l ≠ i → L (x i) (z i j) ≤ L (x l) (z i j)) :
    mcMutualInfoEstimator L x z ≤ 0 := by
  rw [mcMutualInfoEstimator_apply]; refine mul_nonpos_of_nonneg_of_nonpos
    (inv_nonneg.mpr (mul_nonneg (Nat.cast_nonneg N) (Nat.cast_nonneg M)))
    (Finset.sum_nonpos fun i _ ↦ Finset.sum_nonpos fun j _ ↦ ?_)
  have hsum_ge : (N : ℝ) * L (x i) (z i j) ≤ ∑ l : Fin N, L (x l) (z i j) := by
    rw [show (N : ℝ) * L (x i) (z i j) = ∑ _l : Fin N, L (x i) (z i j) by simp [nsmul_eq_mul]]
    exact Finset.sum_le_sum fun l _ ↦ if hli : l = i then hli ▸ le_rfl else hdom i j l hli
  linarith [Real.log_le_log (hL_pos i j) ((le_inv_mul_iff₀ (Nat.cast_pos.mpr hN)).mpr hsum_ge)]

/-- Strict off-diagonal dominance for $N \ge 2$ and $M > 0$ implies
$\hat{I}(X; Z) < 0 < \log N$. -/
theorem mcMutualInfoEstimator_lt_zero_of_diag_lt_offDiag (hN : 2 ≤ N) (hM : 0 < M) (L : X → Z → ℝ)
    (x : Fin N → X) (z : Fin N → Fin M → Z) (hL_pos : ∀ i j, 0 < L (x i) (z i j))
    (hdom : ∀ i j l, l ≠ i → L (x i) (z i j) < L (x l) (z i j)) :
    mcMutualInfoEstimator L x z < 0 ∧ 0 < Real.log N := by
  have hN0 : 0 < N := Nat.zero_lt_of_lt hN; have hN_pos : 0 < (N : ℝ) := Nat.cast_pos.mpr hN0
  refine ⟨?_, Real.log_pos (by exact_mod_cast hN)⟩; rw [mcMutualInfoEstimator_apply]
  refine mul_neg_of_pos_of_neg (inv_pos.mpr (mul_pos hN_pos (Nat.cast_pos.mpr hM))) ?_
  have _ : Nonempty (Fin N) := ⟨⟨0, hN0⟩⟩; have _ : Nonempty (Fin M) := ⟨⟨0, hM⟩⟩
  refine Finset.sum_neg (fun i _ ↦ Finset.sum_neg (fun j _ ↦ ?_) Finset.univ_nonempty)
    Finset.univ_nonempty
  let l₀ : Fin N := if i.val = 0 then ⟨1, hN⟩ else ⟨0, hN0⟩
  have hl₀ : l₀ ≠ i := fun heq ↦ by
    have h := congr_arg Fin.val heq; dsimp only [l₀] at h; split_ifs at h <;> (dsimp at h; omega)
  have hsum_lt : (N : ℝ) * L (x i) (z i j) < ∑ l : Fin N, L (x l) (z i j) := by
    rw [show (N : ℝ) * L (x i) (z i j) = ∑ _l : Fin N, L (x i) (z i j) by simp [nsmul_eq_mul]]
    exact Finset.sum_lt_sum (fun l _ ↦ if hli : l = i then hli ▸ le_rfl else (hdom i j l hli).le)
      ⟨l₀, Finset.mem_univ l₀, hdom i j l₀ hl₀⟩
  linarith [Real.log_lt_log (hL_pos i j) ((lt_inv_mul_iff₀ hN_pos).mpr hsum_lt)]

end Estimators

/-- Exponential shift identity $\sum_{l=1}^N f(l) = e^c \sum_{l=1}^N e^{\log f(l) - c}$ for
strictly positive summands `0 < f l`. -/
theorem sum_eq_exp_mul_sum_exp_sub {N : ℕ} (f : Fin N → ℝ) (hf : ∀ l, 0 < f l) (c : ℝ) :
    ∑ l : Fin N, f l = Real.exp c * ∑ l : Fin N, Real.exp (Real.log (f l) - c) := by
  rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun l _ ↦ by
    rw [← Real.exp_add, add_sub_cancel, Real.exp_log (hf l)]

/-- Exact attainment of $\log N$ on the noiseless identity channel `fun i : Fin N ↦ PMF.pure i`. -/
theorem pmfMCMutualInfoEstimator_idChannel_eq_log {N M : ℕ} (hN : 0 < N) (hM : 0 < M) :
    pmfMCMutualInfoEstimator (fun i : Fin N ↦ PMF.pure i) id (fun i (_ : Fin M) ↦ i) =
      Real.log N :=
  (pmfMCMutualInfoEstimator_apply _ _ _).trans <| (mcMutualInfoEstimator_eq_log_iff hN hM _ id _
    (fun _ _ _ ↦ ENNReal.toReal_nonneg) fun i _ ↦ by simp [PMF.pure_apply]).mpr fun i _ l hli ↦ by
      simp [PMF.pure_apply, Ne.symm hli]

/-- Supremum tightness over strictly positive discrete channels on `Fin N`: for every $\delta > 0$,
there exists a channel `W : DiscreteChannel (Fin N) (Fin N)` with all transition probabilities
strictly positive such that `Real.log N - δ < pmfMCMutualInfoEstimator W id (fun i _ ↦ i)`. -/
theorem exists_pos_channel_pmfMCMutualInfoEstimator_gt {N M : ℕ} (hN : 0 < N) (hM : 0 < M)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ W : DiscreteChannel (Fin N) (Fin N), (∀ a b : Fin N, 0 < (W a b).toReal) ∧
      Real.log N - δ < pmfMCMutualInfoEstimator W id (fun i (_ : Fin M) ↦ i) := by
  have _ : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
  let s : ℝ≥0 := ⟨Real.exp (-δ), (Real.exp_pos _).le⟩
  let t : ℝ≥0 := ⟨1 - Real.exp (-δ), sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith))⟩
  have hst : s + t = 1 := by ext; change Real.exp (-δ) + (1 - Real.exp (-δ)) = 1; ring
  let W : DiscreteChannel (Fin N) (Fin N) := fun a ↦ (PMF.pure a).mix hst (PMF.uniformFintype _)
  have hW (a b : Fin N) :
      (W a b).toReal = (if b = a then (s : ℝ) else 0) + (t : ℝ) * (N : ℝ)⁻¹ := by
    rw [PMF.mix_apply, ENNReal.toReal_add
      (ENNReal.mul_ne_top ENNReal.coe_ne_top ((PMF.pure a).apply_ne_top b))
      (ENNReal.mul_ne_top ENNReal.coe_ne_top ((PMF.uniformFintype (Fin N)).apply_ne_top b))]
    by_cases hba : b = a <;> simp [hba, PMF.pure_apply, PMF.uniformFintype_apply]
  have hs_pos : 0 < (s : ℝ) := Real.exp_pos _; have hN_pos : 0 < (N : ℝ) := Nat.cast_pos.mpr hN
  have htail_pos : 0 < (t : ℝ) * (N : ℝ)⁻¹ :=
    mul_pos (sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))) (inv_pos.mpr hN_pos)
  have hcol (b : Fin N) : ∑ l : Fin N, (W l b).toReal = 1 := by
    simp_rw [show ∀ l, W l b = W b l from fun l ↦ by
      simp [W, PMF.mix_apply, PMF.pure_apply, PMF.uniformFintype_apply, eq_comm]]
    exact (W b).sum_toReal_eq_one
  refine ⟨W, fun a b ↦ by rw [hW]; split_ifs <;> linarith, ?_⟩
  rw [pmfMCMutualInfoEstimator_apply, mcMutualInfoEstimator_apply]
  simp_rw [id, hcol, mul_one, Real.log_inv, sub_neg_eq_add, show ∀ i : Fin N, (W i i).toReal =
    (s : ℝ) + (t : ℝ) * (N : ℝ)⁻¹ from fun i ↦ by simp [hW], Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  rw [← mul_assoc (N : ℝ) (M : ℝ),
    inv_mul_cancel_left₀ (mul_ne_zero hN_pos.ne' (Nat.cast_ne_zero.mpr hM.ne'))]
  linarith [Real.log_exp (-δ) ▸ Real.log_lt_log hs_pos (lt_add_of_pos_right (s : ℝ) htail_pos)]

private lemma pmfMCMutualInfoEstimator_bsc_flipped {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    pmfMCMutualInfoEstimator (binarySymmetricChannel ε hε0.le hε1.le) ![false, true]
      (fun (i : Fin 2) (_ : Fin 1) ↦ !(![false, true] i)) = Real.log (2 * ε) := by
  rw [pmfMCMutualInfoEstimator_apply, mcMutualInfoEstimator_apply, Fin.sum_univ_two]
  simp only [Fintype.sum_unique, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, toReal_binarySymmetricChannel_apply, Bool.not_false, Bool.not_true,
    reduceCtorEq, ↓reduceIte, add_sub_cancel, sub_add_cancel]
  norm_num; rw [one_div, Real.log_inv, Real.log_mul two_pos.ne' hε0.ne']; ring

/-- Binary symmetric channel counterexample (`ε = 1/4`, `N = 2`, `M = 1`) where every sampled
summary lies in the channel support and off-diagonal conditional probabilities strictly dominate
diagonal conditional probabilities (`1/4 < 3/4`), yielding $\hat{I}(X; Z) = -\log 2 < 0$ rather
than $\log 2$. -/
theorem erratum_preliminaries_offDiag_dominates_counterexample :
    let W := binarySymmetricChannel (1 / 4) (by norm_num) (by norm_num)
    let x : Fin 2 → Bool := ![false, true]
    let z : Fin 2 → Fin 1 → Bool := fun i _ ↦ !(x i)
    (∀ i j, z i j ∈ (W (x i)).support) ∧
      (∀ i j l, l ≠ i → (W (x i) (z i j)).toReal < (W (x l) (z i j)).toReal) ∧
      pmfMCMutualInfoEstimator W x z = -Real.log 2 ∧ pmfMCMutualInfoEstimator W x z < 0 := by
  dsimp only; let W := binarySymmetricChannel (1 / 4) (by norm_num) (by norm_num)
  have hval : pmfMCMutualInfoEstimator W ![false, true]
      (fun (i : Fin 2) (_ : Fin 1) ↦ !(![false, true] i)) = -Real.log 2 := by
    rw [pmfMCMutualInfoEstimator_bsc_flipped (ε := 1 / 4) (by norm_num) (by norm_num),
      show (2 : ℝ) * (1 / 4) = 2⁻¹ by norm_num, Real.log_inv]
  refine ⟨fun i _ ↦ ?_, fun i _ l hli ↦ ?_, hval, by linarith [Real.log_pos one_lt_two]⟩
  · rw [PMF.mem_support_iff, binarySymmetricChannel_apply]; fin_cases i <;> simp
  · simp_rw [toReal_binarySymmetricChannel_apply]
    fin_cases i <;> fin_cases l <;> simp_all <;> norm_num

/-- Concrete realization on `DiscreteChannel Bool Bool` in channel support where the unclipped
Monte Carlo estimator is strictly negative, motivating zero-clipping. -/
theorem exists_pmfMCMutualInfoEstimator_neg :
    ∃ (W : DiscreteChannel Bool Bool) (x : Fin 2 → Bool) (z : Fin 2 → Fin 1 → Bool),
      (∀ i j, z i j ∈ (W (x i)).support) ∧ pmfMCMutualInfoEstimator W x z < 0 :=
  let ⟨h1, _, _, h2⟩ := erratum_preliminaries_offDiag_dominates_counterexample; ⟨_, _, _, h1, h2⟩

/-- As the crossover probability $\varepsilon \to 0^+$ on `binarySymmetricChannel` (`p(z_{ij}|x_i)
\ll p(z_{ij}|x_l)` for $l \ne i$), `pmfMCMutualInfoEstimator` diverges to $-\infty$. -/
theorem tendsto_pmfMCMutualInfoEstimator_bsc_flipped_atBot :
    Filter.Tendsto (fun ε : ℝ ↦ pmfMCMutualInfoEstimator
      (binarySymmetricChannel (max 0 (min ε 1)) (le_max_left _ _)
        (max_le zero_le_one (min_le_right _ _)))
      ![false, true] (fun (i : Fin 2) (_ : Fin 1) ↦ !(![false, true] i)))
      (nhdsWithin 0 (Set.Ioi 0)) Filter.atBot := by
  refine (tendsto_atBot_add_const_left _ (Real.log 2) Real.tendsto_log_nhdsGT_zero).congr' ?_
  have hmem : Set.Ioo (0 : ℝ) 1 ∈ nhdsWithin (0 : ℝ) (Set.Ioi 0) :=
    mem_nhdsWithin.mpr ⟨Set.Iio 1, isOpen_Iio, Set.mem_Iio.mpr zero_lt_one, fun _ hε ↦ ⟨hε.2, hε.1⟩⟩
  filter_upwards [hmem] with ε hε
  rw [← Real.log_mul two_pos.ne' hε.1.ne']; symm
  convert pmfMCMutualInfoEstimator_bsc_flipped hε.1 hε.2 using 2
  ext a b; simp [binarySymmetricChannel_apply, min_eq_left hε.2.le, max_eq_right hε.1.le]

end Papers.arxiv_2512_21720
