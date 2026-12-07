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

public import PaperLib.InformationTheory.Entropy.Shannon
public import PaperLib.InformationTheory.KullbackLeibler.MutualInformation
public import Mathlib.MeasureTheory.MeasurableSpace.Constructions
public import Mathlib.Probability.ConditionalProbability
public import Mathlib.Probability.IdentDistrib
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Kernel.Composition.CompProd
public import TauCeti.MeasureTheory.MeasurableSpace.Option

/-!
# Core Information and Channel Definitions for Attention-Constrained Inference

Base-$2$ discrete Shannon entropy, mutual information, measurable probabilistic predictors,
Bayes-optimal expected log-loss, multi-decoder population log-loss risk, haystack screening and
verification channels, verification transcripts, and $(K, B)$-budget policies for Lei You,
*Epistemic Throughput: Fundamental Limits of Attention-Constrained Inference*
(`arXiv:2602.09127v1`).

## Main declarations

- `Papers.arxiv_2602_09127.pmfEntropyBits`, `measureEntropyBits`, `entropyBits`,
  `mutualInfoBits`: base-$2$ discrete Shannon entropy and general mutual information in bits.
- `Papers.arxiv_2602_09127.IsMeasurablePredictor`, `expectedLogLossENNReal`, `bayesLogLoss`,
  `condMutualInfoBits`, `populationLogLossRiskENNReal`, `populationLogLossRisk`,
  `DecoderRouting`: measurable probabilistic predictors, extended and Bayes-optimal expected
  base-$2$ log-loss, conditional mutual information, multi-decoder routing, and population risk.
- `Papers.arxiv_2602_09127.IsScreeningRecord`, `screeningQuality`, `bayesScore`,
  `IsVerificationChannel`, `verifInfo`: haystack screening and verification channel predicates and
  information parameters $J = \mathrm{I}(T; Z)$ and
  $I_{\mathrm{ver}} = \mathrm{I}(\Theta; V \mid T = 1)$.
- `Papers.arxiv_2602_09127.verifTranscript`, `policyTranscript`, `IsHaystackChannel`,
  `IsGlobalTargetChannel`, `IsDecoupledClaimChannel`, `IsBudgetPolicy`, `IsRandomizedBudgetKernel`,
  `policyBayesRisk`, `kernelBayesRisk`, `minBayesRisk`: verification transcripts, global and
  decoupled haystack channels, $(K, B)$-budget policies, and policy/optimal Bayes log-loss.

## Source correspondence

- `sections/system_model.tex`: population risk `\label{eq:risk-pop}`, screening assumption
  `\label{asmp:screening}`, verification channel `\label{asmp:verification-channel}` and
  `\label{eq:iver}`, shared public artifacts `\label{asmp:public-artifacts}`.
- `sections/theory.tex`: budgets `\label{def:budgets}`, decoupled claims
  `\label{asmp:decoupled-claims}`.

## Formalization Notes

None in this module; see `README.md#formalization-notes` for paper-wide source notes.
-/

public section

namespace Papers.arxiv_2602_09127

open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal NNReal

section BaseTwoInformation

variable {Ω 𝓣 𝒳 𝒴 𝓦 : Type*}

/-- Base-$2$ discrete Shannon entropy $\mathrm{H}_2(p) = \mathrm{H}(p) / \ln 2$ (in bits) of a
probability mass function on a finite type. -/
noncomputable def pmfEntropyBits [Fintype 𝓣] (p : PMF 𝓣) : ℝ :=
  pmfShannonEntropyReal p / Real.log 2

lemma pmfEntropyBits_def [Fintype 𝓣] (p : PMF 𝓣) :
    pmfEntropyBits p = pmfShannonEntropyReal p / Real.log 2 := by rfl

@[simp]
theorem pmfEntropyBits_pure [Fintype 𝓣] (a : 𝓣) :
    pmfEntropyBits (PMF.pure a) = 0 := by
  simp [pmfEntropyBits_def]

/-- Base-$2$ discrete Shannon entropy $\mathrm{H}_2(\mu) = \mathrm{H}(\mu) / \ln 2$ (in bits) of a
measure on a finite measurable space. -/
noncomputable def measureEntropyBits [Fintype 𝓣] [MeasurableSpace 𝓣] (μ : Measure 𝓣) : ℝ :=
  shannonEntropyReal μ / Real.log 2

lemma measureEntropyBits_def [Fintype 𝓣] [MeasurableSpace 𝓣] (μ : Measure 𝓣) :
    measureEntropyBits μ = shannonEntropyReal μ / Real.log 2 := by rfl

@[simp]
theorem measureEntropyBits_zero [Fintype 𝓣] [MeasurableSpace 𝓣] :
    measureEntropyBits (0 : Measure 𝓣) = 0 := by
  simp [measureEntropyBits_def]

/-- Base-$2$ discrete Shannon entropy $\mathrm{H}(\Theta)$ (in bits) of a random variable taking
values in a finite measurable space. -/
noncomputable def entropyBits [MeasurableSpace Ω] [Fintype 𝓣] [MeasurableSpace 𝓣]
    (Θ : Ω → 𝓣) (P : Measure Ω) : ℝ :=
  shannonEntropyRVReal Θ P / Real.log 2

lemma entropyBits_def [MeasurableSpace Ω] [Fintype 𝓣] [MeasurableSpace 𝓣]
    (Θ : Ω → 𝓣) (P : Measure Ω) :
    entropyBits Θ P = shannonEntropyRVReal Θ P / Real.log 2 := by rfl

@[simp]
theorem entropyBits_const [MeasurableSpace Ω] [Fintype 𝓣] [MeasurableSpace 𝓣]
    [MeasurableSingletonClass 𝓣] (c : 𝓣) (P : Measure Ω) [IsProbabilityMeasure P] :
    entropyBits (fun _ : Ω ↦ c) P = 0 := by
  simp [entropyBits_def]

/-- Base-$2$ mutual information $\mathrm{I}(X; Y) = \mathrm{I}_{\mathrm{nat}}(X; Y) / \ln 2$ (in
bits) between two random variables on arbitrary measurable spaces. -/
noncomputable def mutualInfoBits [MeasurableSpace Ω] [MeasurableSpace 𝒳] [MeasurableSpace 𝒴]
    (X : Ω → 𝒳) (Y : Ω → 𝒴) (P : Measure Ω) : ℝ :=
  (mutualInfoRV X Y P).toReal / Real.log 2

lemma mutualInfoBits_def [MeasurableSpace Ω] [MeasurableSpace 𝒳] [MeasurableSpace 𝒴]
    (X : Ω → 𝒳) (Y : Ω → 𝒴) (P : Measure Ω) :
    mutualInfoBits X Y P = (mutualInfoRV X Y P).toReal / Real.log 2 := by rfl

/-- Coordinatewise measurability of a probabilistic predictor
$q : \mathcal{W} \to \mathrm{PMF}\,\mathcal{T}$ from an observation space $\mathcal{W}$ into
probability mass functions on $\mathcal{T}$. -/
def IsMeasurablePredictor [MeasurableSpace 𝓦] (q : 𝓦 → PMF 𝓣) : Prop :=
  ∀ θ : 𝓣, Measurable fun w ↦ q w θ

lemma isMeasurablePredictor_def [MeasurableSpace 𝓦] (q : 𝓦 → PMF 𝓣) :
    IsMeasurablePredictor q = ∀ θ : 𝓣, Measurable fun w ↦ q w θ := by rfl

@[simp]
theorem isMeasurablePredictor_iff [MeasurableSpace 𝓦] {q : 𝓦 → PMF 𝓣} :
    IsMeasurablePredictor q ↔ ∀ θ : 𝓣, Measurable fun w ↦ q w θ := by rfl

/-- A constant predictor is measurable. -/
theorem isMeasurablePredictor_const [MeasurableSpace 𝓦] (p : PMF 𝓣) :
    IsMeasurablePredictor (fun _ : 𝓦 ↦ p) :=
  fun _ ↦ measurable_const

/-- Extended expected base-$2$ log-loss $\mathbb{E}[-\log_2 q(W)(\Theta)] \in [0, \infty]$ of a
predictor $q : \mathcal{W} \to \mathrm{PMF}\,\mathcal{T}$, assigning $+\infty$ whenever
$q(W)(\Theta) = 0$ occurs with positive probability. -/
noncomputable def expectedLogLossENNReal [MeasurableSpace Ω]
    (P : Measure Ω) (Θ : Ω → 𝓣) (W : Ω → 𝓦) (q : 𝓦 → PMF 𝓣) : ℝ≥0∞ :=
  (∫⁻ ω, (-ENNReal.log (q (W ω) (Θ ω))).toENNReal ∂P) / ENNReal.ofReal (Real.log 2)

lemma expectedLogLossENNReal_def [MeasurableSpace Ω]
    (P : Measure Ω) (Θ : Ω → 𝓣) (W : Ω → 𝓦) (q : 𝓦 → PMF 𝓣) :
    expectedLogLossENNReal P Θ W q =
      (∫⁻ ω, (-ENNReal.log (q (W ω) (Θ ω))).toENNReal ∂P) / ENNReal.ofReal (Real.log 2) := by rfl

/-- Minimum achievable expected base-$2$ log-loss $\inf_q \mathbb{E}[-\log_2 q(W)(\Theta)]$ over
all measurable predictors $q : \mathcal{W} \to \mathrm{PMF}\,\mathcal{T}$ observing $W$. -/
noncomputable def bayesLogLoss [MeasurableSpace Ω] [MeasurableSpace 𝓦]
    (P : Measure Ω) (Θ : Ω → 𝓣) (W : Ω → 𝓦) : ℝ :=
  (⨅ (q : 𝓦 → PMF 𝓣) (_ : IsMeasurablePredictor q), expectedLogLossENNReal P Θ W q).toReal

lemma bayesLogLoss_def [MeasurableSpace Ω] [MeasurableSpace 𝓦]
    (P : Measure Ω) (Θ : Ω → 𝓣) (W : Ω → 𝓦) :
    bayesLogLoss P Θ W =
      (⨅ (q : 𝓦 → PMF 𝓣) (_ : IsMeasurablePredictor q),
        expectedLogLossENNReal P Θ W q).toReal := by rfl

/-- Base-$2$ conditional mutual information $\mathrm{I}(\Theta; U \mid V)$ between a finite target
$\Theta$ and observation $U$ given $V$, defined as the reduction in Bayes-optimal expected
log-loss from observing $U$ in addition to $V$. -/
noncomputable def condMutualInfoBits [MeasurableSpace Ω] [MeasurableSpace 𝒳] [MeasurableSpace 𝒴]
    (Θ : Ω → 𝓣) (U : Ω → 𝒳) (V : Ω → 𝒴) (P : Measure Ω) : ℝ :=
  bayesLogLoss P Θ V - bayesLogLoss P Θ (fun ω ↦ (V ω, U ω))

lemma condMutualInfoBits_def [MeasurableSpace Ω] [MeasurableSpace 𝒳] [MeasurableSpace 𝒴]
    (Θ : Ω → 𝓣) (U : Ω → 𝒳) (V : Ω → 𝒴) (P : Measure Ω) :
    condMutualInfoBits Θ U V P =
      bayesLogLoss P Θ V - bayesLogLoss P Θ (fun ω ↦ (V ω, U ω)) := by rfl

/-- Extended population-average log-loss risk
$\frac{1}{N} \sum_{j=1}^N \mathbb{E}[-\log_2 q_j(\Theta)]$ across $N$ decoders (`eq:risk-pop`). -/
noncomputable def populationLogLossRiskENNReal [MeasurableSpace Ω] {N : ℕ}
    (P : Measure Ω) (Θ : Ω → 𝓣) (W : Fin N → Ω → 𝓦) (q : Fin N → 𝓦 → PMF 𝓣) : ℝ≥0∞ :=
  (∑ j : Fin N, expectedLogLossENNReal P Θ (W j) (q j)) / (N : ℝ≥0∞)

lemma populationLogLossRiskENNReal_def [MeasurableSpace Ω] {N : ℕ}
    (P : Measure Ω) (Θ : Ω → 𝓣) (W : Fin N → Ω → 𝓦) (q : Fin N → 𝓦 → PMF 𝓣) :
    populationLogLossRiskENNReal P Θ W q =
      (∑ j : Fin N, expectedLogLossENNReal P Θ (W j) (q j)) / (N : ℝ≥0∞) := by rfl

/-- Real-valued population-average log-loss risk across $N$ decoders (`eq:risk-pop`). -/
noncomputable def populationLogLossRisk [MeasurableSpace Ω] {N : ℕ}
    (P : Measure Ω) (Θ : Ω → 𝓣) (W : Fin N → Ω → 𝓦) (q : Fin N → 𝓦 → PMF 𝓣) : ℝ :=
  (populationLogLossRiskENNReal P Θ W q).toReal

lemma populationLogLossRisk_def [MeasurableSpace Ω] {N : ℕ}
    (P : Measure Ω) (Θ : Ω → 𝓣) (W : Fin N → Ω → 𝓦) (q : Fin N → 𝓦 → PMF 𝓣) :
    populationLogLossRisk P Θ W q = (populationLogLossRiskENNReal P Θ W q).toReal := by rfl

/-- Multi-decoder attention-constrained routing rule (`sections/system_model.tex`): $N$ decoders
with individual attention budgets $k_j$ and total capacity $\sum_j k_j = K$ select record subsets
$S_j \subseteq \{1, \dots, m\}$ with $|S_j| \le k_j$ from public metadata $U^m$, prior beliefs, and
private randomness independent of $(\Theta, E^m, U^m)$. -/
structure DecoderRouting (Ω 𝓣 𝓤 𝓠 : Type*) [MeasurableSpace Ω] [MeasurableSpace 𝓣]
    [MeasurableSpace 𝓤] [MeasurableSpace 𝓠] (m N : ℕ) where
  /-- Per-decoder attention budget $k_j \in \mathbb{N}$. -/
  budget : Fin N → ℕ
  /-- Public metadata signals $U^m : \Omega \to \mathrm{Fin}\,m \to \mathcal{U}$. -/
  publicSignal : Ω → Fin m → 𝓤
  /-- Private routing randomness $\omega_j : \Omega \to \mathcal{Q}$ for decoder $j$. -/
  privRand : Fin N → Ω → 𝓠
  /-- Selected subset $S_j(\omega) \subseteq \mathrm{Fin}\,m$ of inspected records. -/
  inspectedSet : Fin N → Ω → Finset (Fin m)
  /-- Every decoder respects its per-window attention budget $|S_j| \le k_j$. -/
  card_inspectedSet_le : ∀ (j : Fin N) (ω : Ω), (inspectedSet j ω).card ≤ budget j

/-- Total community attention capacity $K = \sum_{j=1}^N k_j$ of a multi-decoder routing rule. -/
def DecoderRouting.totalCapacity {Ω 𝓣 𝓤 𝓠 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝓣]
    [MeasurableSpace 𝓤] [MeasurableSpace 𝓠] {m N : ℕ}
    (R : DecoderRouting Ω 𝓣 𝓤 𝓠 m N) : ℕ :=
  ∑ j : Fin N, R.budget j

@[simp]
theorem DecoderRouting.totalCapacity_apply {Ω 𝓣 𝓤 𝓠 : Type*} [MeasurableSpace Ω]
    [MeasurableSpace 𝓣] [MeasurableSpace 𝓤] [MeasurableSpace 𝓠] {m N : ℕ}
    (R : DecoderRouting Ω 𝓣 𝓤 𝓠 m N) :
    R.totalCapacity = ∑ j : Fin N, R.budget j := by rfl

end BaseTwoInformation

section ScreeningAndVerification

variable {Ω 𝓣 𝓩 𝓥 𝓦 : Type*}

/-- Informative-record and screening assumption (`asmp:screening`): binary latent type
$T \in \{\mathrm{false}, \mathrm{true}\}$ with prevalence
$\mathbb{P}(T = \mathrm{true}) = p \in (0, 1)$, screening statistic $Z$, and joint independence
$(T, Z) \perp \Theta$. -/
def IsScreeningRecord [MeasurableSpace Ω] [MeasurableSpace 𝓣] [MeasurableSpace 𝓩]
    (P : Measure Ω) (Θ : Ω → 𝓣) (T : Ω → Bool) (Z : Ω → 𝓩) (p : ℝ) : Prop :=
  p ∈ Set.Ioo 0 1 ∧ Measurable Θ ∧ Measurable T ∧ Measurable Z ∧
    P.real {ω | T ω = true} = p ∧ IndepFun (fun ω ↦ (T ω, Z ω)) Θ P

lemma isScreeningRecord_def [MeasurableSpace Ω] [MeasurableSpace 𝓣] [MeasurableSpace 𝓩]
    (P : Measure Ω) (Θ : Ω → 𝓣) (T : Ω → Bool) (Z : Ω → 𝓩) (p : ℝ) :
    IsScreeningRecord P Θ T Z p =
      (p ∈ Set.Ioo 0 1 ∧ Measurable Θ ∧ Measurable T ∧ Measurable Z ∧
        P.real {ω | T ω = true} = p ∧ IndepFun (fun ω ↦ (T ω, Z ω)) Θ P) := by rfl

@[simp]
theorem isScreeningRecord_iff [MeasurableSpace Ω] [MeasurableSpace 𝓣] [MeasurableSpace 𝓩]
    {P : Measure Ω} {Θ : Ω → 𝓣} {T : Ω → Bool} {Z : Ω → 𝓩} {p : ℝ} :
    IsScreeningRecord P Θ T Z p ↔
      p ∈ Set.Ioo 0 1 ∧ Measurable Θ ∧ Measurable T ∧ Measurable Z ∧
        P.real {ω | T ω = true} = p ∧ IndepFun (fun ω ↦ (T ω, Z ω)) Θ P := by rfl

/-- Screening quality $J := \mathrm{I}(T; Z)$ measured in bits (`asmp:screening`). -/
noncomputable def screeningQuality [MeasurableSpace Ω] [MeasurableSpace 𝓩]
    (T : Ω → Bool) (Z : Ω → 𝓩) (P : Measure Ω) : ℝ :=
  mutualInfoBits T Z P

lemma screeningQuality_def [MeasurableSpace Ω] [MeasurableSpace 𝓩]
    (T : Ω → Bool) (Z : Ω → 𝓩) (P : Measure Ω) :
    screeningQuality T Z P = mutualInfoBits T Z P := by rfl

/-- Regular Bayesian screening score
$\eta(z) = \mathbb{P}(T = \mathrm{true} \mid Z = z) \in [0, 1]$, constructed via the Radon–Nikodym
derivative of $((P \upharpoonright \{T = \mathrm{true}\})_\# Z)$ with respect to $P_\# Z$ clamped
into $[0, 1]$. -/
noncomputable def bayesScore [MeasurableSpace Ω] [MeasurableSpace 𝓩]
    (P : Measure Ω) (T : Ω → Bool) (Z : Ω → 𝓩) (z : 𝓩) : ℝ :=
  min (((P.restrict {ω | T ω = true}).map Z).rnDeriv (P.map Z) z).toReal 1

lemma bayesScore_def [MeasurableSpace Ω] [MeasurableSpace 𝓩]
    (P : Measure Ω) (T : Ω → Bool) (Z : Ω → 𝓩) (z : 𝓩) :
    bayesScore P T Z z =
      min (((P.restrict {ω | T ω = true}).map Z).rnDeriv (P.map Z) z).toReal 1 := by rfl

/-- The Bayesian screening score $\eta(z)$ is measurable. -/
theorem measurable_bayesScore [MeasurableSpace Ω] [MeasurableSpace 𝓩]
    (P : Measure Ω) (T : Ω → Bool) (Z : Ω → 𝓩) :
    Measurable (bayesScore P T Z) :=
  (Measure.measurable_rnDeriv _ _).ennreal_toReal.min measurable_const

/-- The Bayesian screening score $\eta(z)$ is nonnegative everywhere. -/
theorem bayesScore_nonneg [MeasurableSpace Ω] [MeasurableSpace 𝓩]
    (P : Measure Ω) (T : Ω → Bool) (Z : Ω → 𝓩) (z : 𝓩) :
    0 ≤ bayesScore P T Z z :=
  le_min ENNReal.toReal_nonneg zero_le_one

/-- The Bayesian screening score $\eta(z)$ is at most $1$ everywhere. -/
theorem bayesScore_le_one [MeasurableSpace Ω] [MeasurableSpace 𝓩]
    (P : Measure Ω) (T : Ω → Bool) (Z : Ω → 𝓩) (z : 𝓩) :
    bayesScore P T Z z ≤ 1 :=
  min_le_right _ _

/-- Verification channel assumption (`asmp:verification-channel`): $V$ is conditionally independent
of $Z$ given $(\Theta, T)$, and conditioned on $T = \mathrm{false}$, $V$ is independent of
$\Theta$. -/
def IsVerificationChannel [MeasurableSpace Ω] [MeasurableSpace 𝓣] [MeasurableSpace 𝓩]
    [MeasurableSpace 𝓥] (P : Measure Ω) (Θ : Ω → 𝓣) (T : Ω → Bool) (Z : Ω → 𝓩) (V : Ω → 𝓥) :
    Prop :=
  Measurable V ∧
    (∀ (θ : 𝓣) (t : Bool),
      IndepFun V Z (ProbabilityTheory.cond P {ω | Θ ω = θ ∧ T ω = t})) ∧
    IndepFun V Θ (ProbabilityTheory.cond P {ω | T ω = false})

lemma isVerificationChannel_def [MeasurableSpace Ω] [MeasurableSpace 𝓣] [MeasurableSpace 𝓩]
    [MeasurableSpace 𝓥] (P : Measure Ω) (Θ : Ω → 𝓣) (T : Ω → Bool) (Z : Ω → 𝓩) (V : Ω → 𝓥) :
    IsVerificationChannel P Θ T Z V =
      (Measurable V ∧
        (∀ (θ : 𝓣) (t : Bool),
          IndepFun V Z (ProbabilityTheory.cond P {ω | Θ ω = θ ∧ T ω = t})) ∧
        IndepFun V Θ (ProbabilityTheory.cond P {ω | T ω = false})) := by rfl

@[simp]
theorem isVerificationChannel_iff [MeasurableSpace Ω] [MeasurableSpace 𝓣] [MeasurableSpace 𝓩]
    [MeasurableSpace 𝓥] {P : Measure Ω} {Θ : Ω → 𝓣} {T : Ω → Bool} {Z : Ω → 𝓩} {V : Ω → 𝓥} :
    IsVerificationChannel P Θ T Z V ↔
      Measurable V ∧
        (∀ (θ : 𝓣) (t : Bool),
          IndepFun V Z (ProbabilityTheory.cond P {ω | Θ ω = θ ∧ T ω = t})) ∧
        IndepFun V Θ (ProbabilityTheory.cond P {ω | T ω = false}) := by rfl

/-- Verification information $I_{\mathrm{ver}} := \mathrm{I}(\Theta; V \mid T = \mathrm{true})$ in
bits (`eq:iver`). -/
noncomputable def verifInfo [MeasurableSpace Ω] [MeasurableSpace 𝓣] [MeasurableSpace 𝓥]
    (P : Measure Ω) (Θ : Ω → 𝓣) (T : Ω → Bool) (V : Ω → 𝓥) : ℝ :=
  mutualInfoBits Θ V (ProbabilityTheory.cond P {ω | T ω = true})

lemma verifInfo_def [MeasurableSpace Ω] [MeasurableSpace 𝓣] [MeasurableSpace 𝓥]
    (P : Measure Ω) (Θ : Ω → 𝓣) (T : Ω → Bool) (V : Ω → 𝓥) :
    verifInfo P Θ T V = mutualInfoBits Θ V (ProbabilityTheory.cond P {ω | T ω = true}) := by rfl

/-- Single-record verification transcript
$Y_i \in \mathrm{Option}\,(\mathrm{Bool} \times \mathcal{V})$: `none` ($\bot$) when unverified
($s = \mathrm{false}$) and `some (t, v)` when verified ($s = \mathrm{true}$). -/
def verifTranscript (s : Bool) (t : Bool) (v : 𝓥) : Option (Bool × 𝓥) :=
  if s then some (t, v) else none

lemma verifTranscript_def (s : Bool) (t : Bool) (v : 𝓥) :
    verifTranscript s t v = if s then some (t, v) else none := by rfl

@[simp]
theorem verifTranscript_false (t : Bool) (v : 𝓥) :
    verifTranscript false t v = none := by rfl

@[simp]
theorem verifTranscript_true (t : Bool) (v : 𝓥) :
    verifTranscript true t v = some (t, v) := by rfl

/-- Window-level verification transcript $\bm{Y} = (Y_1, \dots, Y_K)$ produced under selection mask
$s : \mathrm{Fin}\,K \to \mathrm{Bool}$. -/
def policyTranscript {K : ℕ} (s : Fin K → Bool) (t : Fin K → Bool) (v : Fin K → 𝓥) :
    Fin K → Option (Bool × 𝓥) :=
  fun i ↦ verifTranscript (s i) (t i) (v i)

@[simp]
theorem policyTranscript_apply {K : ℕ} (s : Fin K → Bool) (t : Fin K → Bool) (v : Fin K → 𝓥)
    (i : Fin K) :
    policyTranscript s t v i = verifTranscript (s i) (t i) (v i) := by rfl

/-- $K$-record haystack screening and verification window (`sections/system_model.tex:95-106`),
unifying the global-target and decoupled-claim specializations: the screening pairs $(T_i, Z_i)$
are i.i.d. across $i$, have prevalence $p \in (0, 1)$ and screening quality $J$, and are jointly
independent of $\Theta$; conditioned on $(\Theta, T_i)$, each $V_i$ is independent of all screening
statistics, other types, and other verification outputs;
$V_i \perp \Theta \mid T_i = \mathrm{false}$; and
$\mathrm{I}(\Theta; V_i \mid T_i = \mathrm{true}) = I_{\mathrm{ver}}$. -/
structure IsHaystackChannel [MeasurableSpace Ω] [MeasurableSpace 𝓣] [MeasurableSpace 𝓩]
    [MeasurableSpace 𝓥] {K : ℕ} (P : Measure Ω) (Θ : Ω → 𝓣) (T : Fin K → Ω → Bool)
    (Z : Fin K → Ω → 𝓩) (V : Fin K → Ω → 𝓥) (p J Iver : ℝ) : Prop where
  /-- Informative prevalence $p \in (0, 1)$. -/
  hp : p ∈ Set.Ioo 0 1
  /-- Measurability of the latent target $\Theta$. -/
  measurable_theta : Measurable Θ
  /-- Measurability of each latent type $T_i$. -/
  measurable_type : ∀ i : Fin K, Measurable (T i)
  /-- Measurability of each screening statistic $Z_i$. -/
  measurable_screen : ∀ i : Fin K, Measurable (Z i)
  /-- Measurability of each verification output $V_i$. -/
  measurable_verif : ∀ i : Fin K, Measurable (V i)
  /-- Mutual independence of the $K$ screening pairs $(T_i, Z_i)$ across records. -/
  indep_records : iIndepFun (fun i ω ↦ (T i ω, Z i ω)) P
  /-- Identical prevalence across records: $\mathbb{P}(T_i = \mathrm{true}) = p$. -/
  prob_type_true : ∀ i : Fin K, P.real {ω | T i ω = true} = p
  /-- Identical screening quality $\mathrm{I}(T_i; Z_i) = J$ across records. -/
  screen_quality : ∀ i : Fin K, screeningQuality (T i) (Z i) P = J
  /-- Joint independence of $(T^K, Z^K)$ from the latent state $\Theta$. -/
  screen_indep_theta : IndepFun (fun ω i ↦ (T i ω, Z i ω)) Θ P
  /-- Conditional independence of $V_i$ from $(Z^K, T_{-i}, V_{-i})$ given $(\Theta, T_i)$. -/
  verif_condIndep : ∀ (i : Fin K) (θ : 𝓣) (b : Bool),
    IndepFun (V i)
      (fun ω ↦ (fun j : Fin K ↦ Z j ω, fun j : {j : Fin K // j ≠ i} ↦ (T j.1 ω, V j.1 ω)))
      (ProbabilityTheory.cond P {ω | Θ ω = θ ∧ T i ω = b})
  /-- Uninformative records ($T_i = \mathrm{false}$) carry zero information about $\Theta$. -/
  verif_uninformative : ∀ i : Fin K,
    IndepFun (V i) Θ (ProbabilityTheory.cond P {ω | T i ω = false})
  /-- Informative records ($T_i = \mathrm{true}$) carry verification information
  $I_{\mathrm{ver}}$. -/
  verif_informative : ∀ i : Fin K, verifInfo P Θ (T i) (V i) = Iver

/-- Global-$\Theta$ haystack specialization (`sections/system_model.tex:100`): all $K$ records
share a single target $\Theta$, and conditioned on $\Theta = \theta$ the triples $(T_i, Z_i, V_i)$
are independent across $i$, while marginally $(T_i, Z_i)$ are i.i.d. and independent of $\Theta$. -/
structure IsGlobalTargetChannel [MeasurableSpace Ω] [MeasurableSpace 𝓣] [MeasurableSpace 𝓩]
    [MeasurableSpace 𝓥] {K : ℕ} (P : Measure Ω) (Θ : Ω → 𝓣) (T : Fin K → Ω → Bool)
    (Z : Fin K → Ω → 𝓩) (V : Fin K → Ω → 𝓥) (p J Iver : ℝ) : Prop where
  /-- Informative prevalence $p \in (0, 1)$. -/
  hp : p ∈ Set.Ioo 0 1
  /-- Measurability of $\Theta$. -/
  measurable_theta : Measurable Θ
  /-- Single-record screening assumption for each $i$ with common $(p, J)$. -/
  screening : ∀ i : Fin K,
    IsScreeningRecord P Θ (T i) (Z i) p ∧ screeningQuality (T i) (Z i) P = J
  /-- Single-record verification channel for each $i$ with common $I_{\mathrm{ver}}$. -/
  verification : ∀ i : Fin K,
    IsVerificationChannel P Θ (T i) (Z i) (V i) ∧ verifInfo P Θ (T i) (V i) = Iver
  /-- Independence of $(T_i, Z_i)$ across records. -/
  indep_screen : iIndepFun (fun i ω ↦ (T i ω, Z i ω)) P
  /-- Joint independence of $(T^K, Z^K)$ from $\Theta$. -/
  screen_indep_theta : IndepFun (fun ω i ↦ (T i ω, Z i ω)) Θ P
  /-- Conditional independence of $(T_i, Z_i, V_i)$ across $i$ given $\Theta = \theta$. -/
  cond_iIndep_given_theta : ∀ θ : 𝓣,
    iIndepFun (fun i ω ↦ (T i ω, Z i ω, V i ω)) (ProbabilityTheory.cond P {ω | Θ ω = θ})

/-- Decoupled per-record claim model (`asmp:decoupled-claims`):
$\Theta = (\Theta_1, \dots, \Theta_K)$ consists of i.i.d. claims independent of $(T^K, Z^K)$,
$(T_i, Z_i)$ are i.i.d., and conditioned on $(\Theta, T^K)$, the verification outputs
$(V_i)_{i=1}^K$ are independent across $i$ and generated from $(\Theta_i, T_i)$ without using
$Z^K$. -/
structure IsDecoupledClaimChannel [MeasurableSpace Ω] {𝓣₀ : Type*} [MeasurableSpace 𝓣₀]
    [MeasurableSpace 𝓩] [MeasurableSpace 𝓥] {K : ℕ} (P : Measure Ω) (Θ : Fin K → Ω → 𝓣₀)
    (T : Fin K → Ω → Bool) (Z : Fin K → Ω → 𝓩) (V : Fin K → Ω → 𝓥) (p J Iver : ℝ) : Prop where
  /-- Informative prevalence $p \in (0, 1)$. -/
  hp : p ∈ Set.Ioo 0 1
  /-- Measurability of each coordinate claim $\Theta_i$. -/
  measurable_claim : ∀ i : Fin K, Measurable (Θ i)
  /-- Measurability of each latent type $T_i$. -/
  measurable_type : ∀ i : Fin K, Measurable (T i)
  /-- Measurability of each screening statistic $Z_i$. -/
  measurable_screen : ∀ i : Fin K, Measurable (Z i)
  /-- Measurability of each verification output $V_i$. -/
  measurable_verif : ∀ i : Fin K, Measurable (V i)
  /-- Mutual independence of the $K$ per-record claims $\Theta_1, \dots, \Theta_K$. -/
  indep_claims : iIndepFun Θ P
  /-- Identical prior distribution across claims $\Theta_i$ and $\Theta_j$. -/
  ident_claims : ∀ i j : Fin K, IdentDistrib (Θ i) (Θ j) P P
  /-- Mutual independence of the $K$ screening pairs $(T_i, Z_i)$ across records. -/
  indep_screen : iIndepFun (fun i ω ↦ (T i ω, Z i ω)) P
  /-- Identical joint screening distribution across records $(T_i, Z_i)$ and $(T_j, Z_j)$. -/
  ident_screen : ∀ i j : Fin K,
    IdentDistrib (fun ω ↦ (T i ω, Z i ω)) (fun ω ↦ (T j ω, Z j ω)) P P
  /-- Prevalence $\mathbb{P}(T_i = \mathrm{true}) = p$ for every record. -/
  prob_type_true : ∀ i : Fin K, P.real {ω | T i ω = true} = p
  /-- Screening quality $\mathrm{I}(T_i; Z_i) = J$ for every record. -/
  screen_quality : ∀ i : Fin K, screeningQuality (T i) (Z i) P = J
  /-- Joint independence of $\Theta = (\Theta_1, \dots, \Theta_K)$ and $(T^K, Z^K)$. -/
  claims_indep_screen : IndepFun (fun ω i ↦ Θ i ω) (fun ω i ↦ (T i ω, Z i ω)) P
  /-- Mutual independence of the full record tuples $(\Theta_i, T_i, Z_i, V_i)$ across $i$. -/
  indep_full_records : iIndepFun (fun i ω ↦ (Θ i ω, T i ω, Z i ω, V i ω)) P
  /-- Single-record verification channel structure on each record $i$. -/
  record_verif_channel : ∀ i : Fin K,
    IsVerificationChannel P (Θ i) (T i) (Z i) (V i) ∧ verifInfo P (Θ i) (T i) (V i) = Iver

/-- Randomized verification policy using budgets $(K, B)$ (`def:budgets`): selects a verification
mask $S : \Omega \to \mathrm{Fin}\,K \to \mathrm{Bool}$ as a measurable function of the $K$
screening statistics $(Z_1, \dots, Z_K)$ and private randomness $W_{\mathrm{priv}}$ independent of
$(\Theta, T^K, Z^K, V^K)$, verifying at most $B$ records almost surely. -/
structure IsBudgetPolicy [MeasurableSpace Ω] [MeasurableSpace 𝓣] [MeasurableSpace 𝓩]
    [MeasurableSpace 𝓥] [MeasurableSpace 𝓦] {K : ℕ} (B : ℕ) (P : Measure Ω) (Θ : Ω → 𝓣)
    (T : Fin K → Ω → Bool) (Z : Fin K → Ω → 𝓩) (V : Fin K → Ω → 𝓥)
    (Wpriv : Ω → 𝓦) (S : Ω → Fin K → Bool) : Prop where
  /-- Measurability of the private randomness $W_{\mathrm{priv}}$. -/
  measurable_priv : Measurable Wpriv
  /-- Private randomness is independent of $(\Theta, T^K, Z^K, V^K)$. -/
  priv_indep : IndepFun Wpriv (fun ω ↦ (Θ ω, fun i ↦ (T i ω, Z i ω, V i ω))) P
  /-- Selection rule factors measurably through $(Z^K, W_{\mathrm{priv}})$. -/
  exists_rule : ∃ g : (Fin K → 𝓩) × 𝓦 → (Fin K → Bool),
    Measurable g ∧ ∀ ω, S ω = g (fun i ↦ Z i ω, Wpriv ω)
  /-- Verification budget constraint $\sum_{i=1}^K S_i \le B$ almost surely. -/
  budget_ae : ∀ᵐ ω ∂P, (∑ i : Fin K, if S ω i then (1 : ℕ) else 0) ≤ B

/-- Bayes-optimal expected base-$2$ log-loss $D(K, B)$ after observing $(\bm{Z}, \bm{Y})$ under a
selection process $S : \Omega \to \mathrm{Fin}\,K \to \mathrm{Bool}$. -/
noncomputable def policyBayesRisk [MeasurableSpace Ω] [MeasurableSpace 𝓩] [MeasurableSpace 𝓥]
    {K : ℕ} (P : Measure Ω) (Θ : Ω → 𝓣) (T : Fin K → Ω → Bool) (Z : Fin K → Ω → 𝓩)
    (V : Fin K → Ω → 𝓥) (S : Ω → Fin K → Bool) : ℝ :=
  bayesLogLoss P Θ (fun ω ↦ (fun i ↦ Z i ω, policyTranscript (S ω) (T · ω) (V · ω)))

lemma policyBayesRisk_def [MeasurableSpace Ω] [MeasurableSpace 𝓩] [MeasurableSpace 𝓥]
    {K : ℕ} (P : Measure Ω) (Θ : Ω → 𝓣) (T : Fin K → Ω → Bool) (Z : Fin K → Ω → 𝓩)
    (V : Fin K → Ω → 𝓥) (S : Ω → Fin K → Bool) :
    policyBayesRisk P Θ T Z V S =
      bayesLogLoss P Θ (fun ω ↦ (fun i ↦ Z i ω, policyTranscript (S ω) (T · ω) (V · ω))) := by rfl

/-- Measurable randomized $(K, B)$-budget selection kernel
$\pi : \mathcal{Z}^K \to \mathrm{PMF}\,(\mathrm{Fin}\,K \to \mathrm{Bool})$ supported on masks with
at most $B$ verified coordinates. -/
structure IsRandomizedBudgetKernel [MeasurableSpace 𝓩] {K : ℕ} (B : ℕ)
    (π : (Fin K → 𝓩) → PMF (Fin K → Bool)) : Prop where
  /-- Pointwise measurability of mask probabilities $z \mapsto \pi(z)(s)$. -/
  measurable_pmf : ∀ s : Fin K → Bool, Measurable fun z ↦ π z s
  /-- Every supported mask verifies at most $B$ coordinates. -/
  card_le : ∀ (z : Fin K → 𝓩) (s : Fin K → Bool),
    π z s ≠ 0 → (∑ i : Fin K, if s i then (1 : ℕ) else 0) ≤ B

@[simp]
theorem isRandomizedBudgetKernel_iff [MeasurableSpace 𝓩] {K : ℕ} {B : ℕ}
    {π : (Fin K → 𝓩) → PMF (Fin K → Bool)} :
    IsRandomizedBudgetKernel B π ↔
      (∀ s : Fin K → Bool, Measurable fun z ↦ π z s) ∧
        ∀ (z : Fin K → 𝓩) (s : Fin K → Bool),
          π z s ≠ 0 → (∑ i : Fin K, if s i then (1 : ℕ) else 0) ≤ B :=
  ⟨fun h ↦ ⟨h.1, h.2⟩, fun h ↦ ⟨h.1, h.2⟩⟩

/-- Canonical Markov kernel on $\Omega \times (\mathrm{Fin}\,K \to \mathrm{Bool})$ induced by a
measurable randomized selection rule
$\pi : \mathcal{Z}^K \to \mathrm{PMF}\,(\mathrm{Fin}\,K \to \mathrm{Bool})$. -/
noncomputable def selectionMarkovKernel [MeasurableSpace Ω] [MeasurableSpace 𝓩] {K : ℕ}
    (Z : Fin K → Ω → 𝓩) (hZ : ∀ i, Measurable (Z i))
    (π : (Fin K → 𝓩) → PMF (Fin K → Bool))
    (hπ : ∀ s : Fin K → Bool, Measurable fun z ↦ π z s) :
    Kernel Ω (Fin K → Bool) where
  toFun ω := (π (fun i ↦ Z i ω)).toMeasure
  measurable' := by
    classical
    refine Measure.measurable_of_measurable_coe _ fun A _ ↦ ?_
    have hZvec : Measurable (fun ω i ↦ Z i ω) := measurable_pi_iff.2 hZ
    have hsum : (fun ω ↦ (π (fun i ↦ Z i ω)).toMeasure A) =
        fun ω ↦ ∑ s : Fin K → Bool, if s ∈ A then π (fun i ↦ Z i ω) s else 0 := by
      ext ω
      rw [PMF.toMeasure_apply_fintype]
      exact Finset.sum_congr rfl fun s _ ↦ by
        by_cases hs : s ∈ A <;> simp [hs]
    rw [hsum]
    refine Finset.measurable_sum Finset.univ fun s _ ↦ ?_
    by_cases hs : s ∈ A
    · simp only [hs, ↓reduceIte]
      exact (hπ s).comp hZvec
    · simp only [hs, ↓reduceIte]
      exact measurable_const

/-- Evaluation of `selectionMarkovKernel` at a point `ω`. -/
@[simp]
theorem selectionMarkovKernel_apply [MeasurableSpace Ω] [MeasurableSpace 𝓩] {K : ℕ}
    (Z : Fin K → Ω → 𝓩) (hZ : ∀ i, Measurable (Z i))
    (π : (Fin K → 𝓩) → PMF (Fin K → Bool))
    (hπ : ∀ s : Fin K → Bool, Measurable fun z ↦ π z s) (ω : Ω) :
    selectionMarkovKernel Z hZ π hπ ω = (π (fun i ↦ Z i ω)).toMeasure := by rfl

instance instIsMarkovKernelSelectionMarkovKernel [MeasurableSpace Ω] [MeasurableSpace 𝓩] {K : ℕ}
    (Z : Fin K → Ω → 𝓩) (hZ : ∀ i, Measurable (Z i))
    (π : (Fin K → 𝓩) → PMF (Fin K → Bool))
    (hπ : ∀ s : Fin K → Bool, Measurable fun z ↦ π z s) :
    IsMarkovKernel (selectionMarkovKernel Z hZ π hπ) :=
  ⟨fun ω ↦ by
    dsimp [selectionMarkovKernel]
    infer_instance⟩

/-- Bayes-optimal expected log-loss on the canonical product space
$\Omega \times (\mathrm{Fin}\,K \to \mathrm{Bool})$ induced by a randomized selection kernel
$\pi$. -/
noncomputable def kernelBayesRisk [MeasurableSpace Ω] [MeasurableSpace 𝓩] [MeasurableSpace 𝓥]
    {K : ℕ} (P : Measure Ω) (Θ : Ω → 𝓣) (T : Fin K → Ω → Bool) (Z : Fin K → Ω → 𝓩)
    (hZ : ∀ i, Measurable (Z i)) (V : Fin K → Ω → 𝓥)
    (π : (Fin K → 𝓩) → PMF (Fin K → Bool))
    (hπ : ∀ s : Fin K → Bool, Measurable fun z ↦ π z s) : ℝ :=
  policyBayesRisk (P ⊗ₘ selectionMarkovKernel Z hZ π hπ)
    (fun p ↦ Θ p.1) (fun i p ↦ T i p.1) (fun i p ↦ Z i p.1) (fun i p ↦ V i p.1) Prod.snd

lemma kernelBayesRisk_def [MeasurableSpace Ω] [MeasurableSpace 𝓩] [MeasurableSpace 𝓥]
    {K : ℕ} (P : Measure Ω) (Θ : Ω → 𝓣) (T : Fin K → Ω → Bool) (Z : Fin K → Ω → 𝓩)
    (hZ : ∀ i, Measurable (Z i)) (V : Fin K → Ω → 𝓥)
    (π : (Fin K → 𝓩) → PMF (Fin K → Bool))
    (hπ : ∀ s : Fin K → Bool, Measurable fun z ↦ π z s) :
    kernelBayesRisk P Θ T Z hZ V π hπ =
      policyBayesRisk (P ⊗ₘ selectionMarkovKernel Z hZ π hπ)
        (fun p ↦ Θ p.1) (fun i p ↦ T i p.1) (fun i p ↦ Z i p.1)
        (fun i p ↦ V i p.1) Prod.snd := by rfl

/-- Minimum Bayes log-loss $D^\star(K, B)$ over all randomized $(K, B)$-budget policies
(`cor:tight-sqrt`). -/
noncomputable def minBayesRisk [MeasurableSpace Ω] [MeasurableSpace 𝓩] [MeasurableSpace 𝓥]
    {K : ℕ} (B : ℕ) (P : Measure Ω) (Θ : Ω → 𝓣) (T : Fin K → Ω → Bool) (Z : Fin K → Ω → 𝓩)
    (hZ : ∀ i, Measurable (Z i)) (V : Fin K → Ω → 𝓥) : ℝ :=
  sInf {r : ℝ | ∃ (π : (Fin K → 𝓩) → PMF (Fin K → Bool)) (h : IsRandomizedBudgetKernel B π),
    r = kernelBayesRisk P Θ T Z hZ V π h.measurable_pmf}

lemma minBayesRisk_def [MeasurableSpace Ω] [MeasurableSpace 𝓩] [MeasurableSpace 𝓥]
    {K : ℕ} (B : ℕ) (P : Measure Ω) (Θ : Ω → 𝓣) (T : Fin K → Ω → Bool) (Z : Fin K → Ω → 𝓩)
    (hZ : ∀ i, Measurable (Z i)) (V : Fin K → Ω → 𝓥) :
    minBayesRisk B P Θ T Z hZ V =
      sInf {r : ℝ | ∃ (π : (Fin K → 𝓩) → PMF (Fin K → Bool))
        (h : IsRandomizedBudgetKernel B π),
        r = kernelBayesRisk P Θ T Z hZ V π h.measurable_pmf} := by rfl

end ScreeningAndVerification

end Papers.arxiv_2602_09127
