module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zexuan Liu, Yuning Yang, Tiancheng Zhao,
   "Curating Always-Loaded Context for LLM Agents: A Capacitated Assortment Model with Censored
   Feedback", arXiv:2610.11007 (v1), https://arxiv.org/abs/2610.11007. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Probability.Distributions.Bernoulli
public import Mathlib.Probability.ProductMeasure
public import Papers.arxiv_2610_11007.Model
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Dirac.Basic
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Censored Feedback Channel and Observation Probability Space

Formalizes the latent-variable session feedback model, censored transcript symbols, conditional
gain distributions, magnitude feedback, tied-load conditions, and the product observation and
compliance probability laws from Section 4.1 and Appendix C.1 of Zexuan Liu, Yuning Yang, and
Tiancheng Zhao, *Curating Always-Loaded Context for LLM Agents: A Capacitated Assortment Model with
Censored Feedback* (`arXiv:2610.11007v1`), under standard Lean axioms.

## Main declarations

- `FeedbackChannel`: parameter vector $\varpi = (p, q, h, r^+, r^-, \eta, \delta)$ of
  Assumption C.1 (`ass:obs`) with derived gains $r_i$, item values $w_i$, and typedness/shared
  dilution predicates.
- `GainLaws`, `HasMagnitudeFeedback`: conditional gain distributions $\mu_i^+, \mu_i^-$ given
  $\zeta_{i,t} \in \{0, 1\}$, and magnitude feedback bounds ($X_{i,t} \in [-1, 1]$,
  $p_i \ge p_{\min} > 0$).
- `TiedLoads`: tied-load condition $\theta_i = \lambda a_i$, $C^1$ dilution curve $g$, load bound
  $a_i \le a_{\max}$, and positivity of $G'(x) = (x g(x))'$ on $[0, s a_{\max}]$.
- `ObsSymbol`, `LatentDraw`, `cellMeasure`, `latentProcessMeasure`, `obsCellMeasure`, `obsLaw`:
  exact latent draw process and pushforward observation law under a deterministic file design
  $(S_t)_{t \ge 0}$.
- `obsLaw_eq_iff`: characterization of equal observation laws via observable rates.
- `complianceOfObs`, `complianceLaw`, `magObsLaw`: compliance-only observation channel and
  magnitude-feedback observation law.

## Source correspondence

- Setup and censored feedback: Section 4.1 (`\label{sec:setup}`, `\label{ass:feedback}`).
- Formal observation, magnitude, and tied-load assumptions: Appendix C.1 (`\label{app:assumptions}`,
  `\label{ass:obs}`, `\label{ass:mag}`, `\label{ass:tied}`).
-/

public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal unitInterval

namespace Papers.arxiv_2610_11007

/-! ### Channel Parameters and Assumptions -/

/-- Censored-feedback parameter vector $\varpi = (p, q, h, r^+, r^-, \eta, \delta)$ of
Assumption C.1 (`ass:obs`). -/
@[ext]
structure FeedbackChannel where
  /-- Relevance probability $p_i \in [0, 1]$ of instruction $i$. -/
  relevanceProb : ℕ → ℝ
  /-- Compliance probability $q_i(S) \in [0, 1]$ of instruction $i$ given file $S$. -/
  compliance : Finset ℕ → ℕ → ℝ
  /-- Harm probability $h_i \in [0, 1]$ when instruction $i$ is followed. -/
  harmProb : ℕ → ℝ
  /-- Conditional expected gain $r_i^+ \ge 0$ when following $i$ is helpful ($\zeta = 0$). -/
  gainPos : ℕ → ℝ
  /-- Conditional expected loss $r_i^- \ge 0$ when following $i$ is harmful ($\zeta = 1$). -/
  lossNeg : ℕ → ℝ
  /-- Harm-flag detection rate $\eta \in (0, 1]$. -/
  harmFlagRate : ℝ
  /-- Out-of-file gap-detection rate $\delta_i \in (0, 1]$ for instruction $i$. -/
  gapRate : ℕ → ℝ
  /-- Relevance probabilities are nonnegative. -/
  relevanceProb_nonneg : ∀ i, 0 ≤ relevanceProb i
  /-- Relevance probabilities are at most $1$. -/
  relevanceProb_le_one : ∀ i, relevanceProb i ≤ 1
  /-- Compliance probabilities are nonnegative. -/
  compliance_nonneg : ∀ S i, 0 ≤ compliance S i
  /-- Compliance probabilities are at most $1$. -/
  compliance_le_one : ∀ S i, compliance S i ≤ 1
  /-- Harm probabilities are nonnegative. -/
  harmProb_nonneg : ∀ i, 0 ≤ harmProb i
  /-- Harm probabilities are at most $1$. -/
  harmProb_le_one : ∀ i, harmProb i ≤ 1
  /-- Helpful conditional gains are nonnegative. -/
  gainPos_nonneg : ∀ i, 0 ≤ gainPos i
  /-- Harmful conditional losses are nonnegative. -/
  lossNeg_nonneg : ∀ i, 0 ≤ lossNeg i
  /-- Harm-flag rate $\eta$ is strictly positive. -/
  harmFlagRate_pos : 0 < harmFlagRate
  /-- Harm-flag rate $\eta$ is at most $1$. -/
  harmFlagRate_le_one : harmFlagRate ≤ 1
  /-- Gap-detection rates $\delta_i$ are strictly positive. -/
  gapRate_pos : ∀ i, 0 < gapRate i
  /-- Gap-detection rates $\delta_i$ are at most $1$. -/
  gapRate_le_one : ∀ i, gapRate i ≤ 1

namespace FeedbackChannel

/-- Expected conditional gain $r_i = (1 - h_i) r_i^+ - h_i r_i^-$ of instruction $i$. -/
@[expose]
def expectedGain (ϖ : FeedbackChannel) (i : ℕ) : ℝ :=
  (1 - ϖ.harmProb i) * ϖ.gainPos i - ϖ.harmProb i * ϖ.lossNeg i

/-- Definitional unfolding lemma for `FeedbackChannel.expectedGain`. -/
theorem expectedGain_def (ϖ : FeedbackChannel) (i : ℕ) :
    ϖ.expectedGain i = (1 - ϖ.harmProb i) * ϖ.gainPos i - ϖ.harmProb i * ϖ.lossNeg i := rfl

/-- Expected per-session value $w_i = p_i r_i$ of always following instruction $i$. -/
@[expose]
def itemValue (ϖ : FeedbackChannel) (i : ℕ) : ℝ :=
  ϖ.relevanceProb i * ϖ.expectedGain i

/-- Definitional unfolding lemma for `FeedbackChannel.itemValue`. -/
theorem itemValue_def (ϖ : FeedbackChannel) (i : ℕ) :
    ϖ.itemValue i = ϖ.relevanceProb i * ϖ.expectedGain i := rfl

/-- Gross per-session value $R_0(S) = \sum_{i \in S} w_i q_i(S)$ under channel `ϖ`. -/
@[expose]
def grossValue (ϖ : FeedbackChannel) (S : Finset ℕ) : ℝ :=
  Papers.arxiv_2610_11007.grossValue ϖ.itemValue ϖ.compliance S

/-- Definitional unfolding lemma for `FeedbackChannel.grossValue`. -/
theorem grossValue_def (ϖ : FeedbackChannel) (S : Finset ℕ) :
    ϖ.grossValue S = Papers.arxiv_2610_11007.grossValue ϖ.itemValue ϖ.compliance S := rfl

/-- Net per-session value $R(S) = R_0(S) - \kappa C(S)$ under channel `ϖ`. -/
@[expose]
def netValue (ϖ : FeedbackChannel) (c : ℕ → ℝ) (κ : ℝ) (S : Finset ℕ) : ℝ :=
  Papers.arxiv_2610_11007.netValue c ϖ.itemValue ϖ.compliance κ S

/-- Definitional unfolding lemma for `FeedbackChannel.netValue`. -/
theorem netValue_def (ϖ : FeedbackChannel) (c : ℕ → ℝ) (κ : ℝ) (S : Finset ℕ) :
    ϖ.netValue c κ S = Papers.arxiv_2610_11007.netValue c ϖ.itemValue ϖ.compliance κ S := rfl

/-- Typed instruction condition: $h_i \in \{0, 1\}$ with $r_i^+ > 0$ and $r_i^- > 0$ for all $i$. -/
@[expose]
def IsTyped (ϖ : FeedbackChannel) : Prop :=
  ∀ i, (ϖ.harmProb i = 0 ∨ ϖ.harmProb i = 1) ∧ 0 < ϖ.gainPos i ∧ 0 < ϖ.lossNeg i

/-- Definitional unfolding lemma for `FeedbackChannel.IsTyped`. -/
theorem isTyped_def (ϖ : FeedbackChannel) :
    ϖ.IsTyped ↔
      ∀ i, (ϖ.harmProb i = 0 ∨ ϖ.harmProb i = 1) ∧ 0 < ϖ.gainPos i ∧ 0 < ϖ.lossNeg i := Iff.rfl

/-- Shared-dilution realization predicate for a feedback channel `ϖ` with intrinsic compliances
$\theta$, attention loads $a$, and dilution curve $g$. -/
@[expose]
def HasSharedDilution (ϖ : FeedbackChannel) (θ a : ℕ → ℝ) (g : ℝ → ℝ) : Prop :=
  (∀ i, 0 < θ i) ∧ (∀ i, 0 < a i) ∧ (∀ x, 0 ≤ x → 0 < g x) ∧
    (∀ x, 0 ≤ x → g x ≤ 1) ∧ AntitoneOn g (Set.Ici 0) ∧ g 0 = 1 ∧
    (∀ i, θ i * g (a i) < 1) ∧ ∀ S, ∀ i ∈ S, ϖ.compliance S i = θ i * g (∑ j ∈ S, a j)

/-- Definitional unfolding lemma for `FeedbackChannel.HasSharedDilution`. -/
theorem hasSharedDilution_def (ϖ : FeedbackChannel) (θ a : ℕ → ℝ) (g : ℝ → ℝ) :
    ϖ.HasSharedDilution θ a g ↔
      (∀ i, 0 < θ i) ∧ (∀ i, 0 < a i) ∧ (∀ x, 0 ≤ x → 0 < g x) ∧
        (∀ x, 0 ≤ x → g x ≤ 1) ∧ AntitoneOn g (Set.Ici 0) ∧ g 0 = 1 ∧
        (∀ i, θ i * g (a i) < 1) ∧ ∀ S, ∀ i ∈ S, ϖ.compliance S i = θ i * g (∑ j ∈ S, a j) :=
  Iff.rfl

/-- Shared-dilution compliance of a singleton file $\{i\}$ equals $\theta_i g(a_i)$. -/
theorem compliance_singleton_of_hasSharedDilution {ϖ : FeedbackChannel} {θ a : ℕ → ℝ}
    {g : ℝ → ℝ} (hSD : ϖ.HasSharedDilution θ a g) (i : ℕ) :
    ϖ.compliance {i} i = θ i * g (a i) := by
  simpa using hSD.2.2.2.2.2.2.2 {i} i (Finset.mem_singleton_self i)

/-- Every `SharedDilutionModel` induces a `FeedbackChannel` with matching `relevanceProb` and
`compliance` when supplied with harm probabilities, conditional gains/losses, and flag rates. -/
@[expose]
def ofSharedDilutionModel (M : SharedDilutionModel) (h rPlus rMinus : ℕ → ℝ)
    (hh0 : ∀ i, 0 ≤ h i) (hh1 : ∀ i, h i ≤ 1)
    (hrPos : ∀ i, 0 ≤ rPlus i) (hrNeg : ∀ i, 0 ≤ rMinus i)
    (eta : ℝ) (heta0 : 0 < eta) (heta1 : eta ≤ 1)
    (delta : ℕ → ℝ) (hdelta0 : ∀ i, 0 < delta i) (hdelta1 : ∀ i, delta i ≤ 1) :
    FeedbackChannel where
  relevanceProb := M.relevanceProb
  compliance := M.compliance
  harmProb := h
  gainPos := rPlus
  lossNeg := rMinus
  harmFlagRate := eta
  gapRate := delta
  relevanceProb_nonneg := M.relevanceProb_nonneg
  relevanceProb_le_one := M.relevanceProb_le_one
  compliance_nonneg := M.compliance_nonneg
  compliance_le_one := fun S i ↦ (M.compliance_lt_one S i).le
  harmProb_nonneg := hh0
  harmProb_le_one := hh1
  gainPos_nonneg := hrPos
  lossNeg_nonneg := hrNeg
  harmFlagRate_pos := heta0
  harmFlagRate_le_one := heta1
  gapRate_pos := hdelta0
  gapRate_le_one := hdelta1

/-- When the gain/loss decomposition matches `M.conditionalGain`, `ofSharedDilutionModel`
preserves per-session item values $w_i = p_i r_i$. -/
theorem itemValue_ofSharedDilutionModel (M : SharedDilutionModel) (h rPlus rMinus : ℕ → ℝ)
    (hh0 : ∀ i, 0 ≤ h i) (hh1 : ∀ i, h i ≤ 1)
    (hrPos : ∀ i, 0 ≤ rPlus i) (hrNeg : ∀ i, 0 ≤ rMinus i)
    (eta : ℝ) (heta0 : 0 < eta) (heta1 : eta ≤ 1)
    (delta : ℕ → ℝ) (hdelta0 : ∀ i, 0 < delta i) (hdelta1 : ∀ i, delta i ≤ 1)
    (hrEq : ∀ i, (1 - h i) * rPlus i - h i * rMinus i = M.conditionalGain i) (i : ℕ) :
    (ofSharedDilutionModel M h rPlus rMinus hh0 hh1 hrPos hrNeg eta heta0 heta1
      delta hdelta0 hdelta1).itemValue i = M.toAssortmentModel.itemValue i := by
  simp [itemValue_def, expectedGain_def, ofSharedDilutionModel, hrEq,
    AssortmentModel.itemValue_def]

/-- The channel built from a `SharedDilutionModel` inherits its shared-dilution structure. -/
theorem hasSharedDilution_ofSharedDilutionModel (M : SharedDilutionModel) (h rPlus rMinus : ℕ → ℝ)
    (hh0 : ∀ i, 0 ≤ h i) (hh1 : ∀ i, h i ≤ 1)
    (hrPos : ∀ i, 0 ≤ rPlus i) (hrNeg : ∀ i, 0 ≤ rMinus i)
    (eta : ℝ) (heta0 : 0 < eta) (heta1 : eta ≤ 1)
    (delta : ℕ → ℝ) (hdelta0 : ∀ i, 0 < delta i) (hdelta1 : ∀ i, delta i ≤ 1) :
    (ofSharedDilutionModel M h rPlus rMinus hh0 hh1 hrPos hrNeg eta heta0 heta1
      delta hdelta0 hdelta1).HasSharedDilution
      M.intrinsicCompliance M.attentionLoad M.dilutionCurve := by
  refine ⟨M.intrinsicCompliance_pos, M.attentionLoad_pos, M.dilutionCurve_pos,
    M.dilutionCurve_le_one, M.dilutionCurve_antitone, M.dilutionCurve_zero,
    M.singleton_compliance_lt_one, fun S i hi ↦ M.compliance_of_mem hi⟩

/-- Projection simp lemma for `ofSharedDilutionModel.relevanceProb`. -/
@[simp]
theorem ofSharedDilutionModel_relevanceProb (M : SharedDilutionModel) (h rPlus rMinus : ℕ → ℝ)
    (hh0 : ∀ i, 0 ≤ h i) (hh1 : ∀ i, h i ≤ 1)
    (hrPos : ∀ i, 0 ≤ rPlus i) (hrNeg : ∀ i, 0 ≤ rMinus i)
    (eta : ℝ) (heta0 : 0 < eta) (heta1 : eta ≤ 1)
    (delta : ℕ → ℝ) (hdelta0 : ∀ i, 0 < delta i) (hdelta1 : ∀ i, delta i ≤ 1) :
    (ofSharedDilutionModel M h rPlus rMinus hh0 hh1 hrPos hrNeg eta heta0 heta1
      delta hdelta0 hdelta1).relevanceProb = M.relevanceProb := rfl

/-- Projection simp lemma for `ofSharedDilutionModel.compliance`. -/
@[simp]
theorem ofSharedDilutionModel_compliance (M : SharedDilutionModel) (h rPlus rMinus : ℕ → ℝ)
    (hh0 : ∀ i, 0 ≤ h i) (hh1 : ∀ i, h i ≤ 1)
    (hrPos : ∀ i, 0 ≤ rPlus i) (hrNeg : ∀ i, 0 ≤ rMinus i)
    (eta : ℝ) (heta0 : 0 < eta) (heta1 : eta ≤ 1)
    (delta : ℕ → ℝ) (hdelta0 : ∀ i, 0 < delta i) (hdelta1 : ∀ i, delta i ≤ 1) :
    (ofSharedDilutionModel M h rPlus rMinus hh0 hh1 hrPos hrNeg eta heta0 heta1
      delta hdelta0 hdelta1).compliance = M.compliance := rfl

/-- Projection simp lemma for `ofSharedDilutionModel.harmProb`. -/
@[simp]
theorem ofSharedDilutionModel_harmProb (M : SharedDilutionModel) (h rPlus rMinus : ℕ → ℝ)
    (hh0 : ∀ i, 0 ≤ h i) (hh1 : ∀ i, h i ≤ 1)
    (hrPos : ∀ i, 0 ≤ rPlus i) (hrNeg : ∀ i, 0 ≤ rMinus i)
    (eta : ℝ) (heta0 : 0 < eta) (heta1 : eta ≤ 1)
    (delta : ℕ → ℝ) (hdelta0 : ∀ i, 0 < delta i) (hdelta1 : ∀ i, delta i ≤ 1) :
    (ofSharedDilutionModel M h rPlus rMinus hh0 hh1 hrPos hrNeg eta heta0 heta1
      delta hdelta0 hdelta1).harmProb = h := rfl

/-- Projection simp lemma for `ofSharedDilutionModel.gainPos`. -/
@[simp]
theorem ofSharedDilutionModel_gainPos (M : SharedDilutionModel) (h rPlus rMinus : ℕ → ℝ)
    (hh0 : ∀ i, 0 ≤ h i) (hh1 : ∀ i, h i ≤ 1)
    (hrPos : ∀ i, 0 ≤ rPlus i) (hrNeg : ∀ i, 0 ≤ rMinus i)
    (eta : ℝ) (heta0 : 0 < eta) (heta1 : eta ≤ 1)
    (delta : ℕ → ℝ) (hdelta0 : ∀ i, 0 < delta i) (hdelta1 : ∀ i, delta i ≤ 1) :
    (ofSharedDilutionModel M h rPlus rMinus hh0 hh1 hrPos hrNeg eta heta0 heta1
      delta hdelta0 hdelta1).gainPos = rPlus := rfl

/-- Projection simp lemma for `ofSharedDilutionModel.lossNeg`. -/
@[simp]
theorem ofSharedDilutionModel_lossNeg (M : SharedDilutionModel) (h rPlus rMinus : ℕ → ℝ)
    (hh0 : ∀ i, 0 ≤ h i) (hh1 : ∀ i, h i ≤ 1)
    (hrPos : ∀ i, 0 ≤ rPlus i) (hrNeg : ∀ i, 0 ≤ rMinus i)
    (eta : ℝ) (heta0 : 0 < eta) (heta1 : eta ≤ 1)
    (delta : ℕ → ℝ) (hdelta0 : ∀ i, 0 < delta i) (hdelta1 : ∀ i, delta i ≤ 1) :
    (ofSharedDilutionModel M h rPlus rMinus hh0 hh1 hrPos hrNeg eta heta0 heta1
      delta hdelta0 hdelta1).lossNeg = rMinus := rfl

/-- Projection simp lemma for `ofSharedDilutionModel.harmFlagRate`. -/
@[simp]
theorem ofSharedDilutionModel_harmFlagRate (M : SharedDilutionModel) (h rPlus rMinus : ℕ → ℝ)
    (hh0 : ∀ i, 0 ≤ h i) (hh1 : ∀ i, h i ≤ 1)
    (hrPos : ∀ i, 0 ≤ rPlus i) (hrNeg : ∀ i, 0 ≤ rMinus i)
    (eta : ℝ) (heta0 : 0 < eta) (heta1 : eta ≤ 1)
    (delta : ℕ → ℝ) (hdelta0 : ∀ i, 0 < delta i) (hdelta1 : ∀ i, delta i ≤ 1) :
    (ofSharedDilutionModel M h rPlus rMinus hh0 hh1 hrPos hrNeg eta heta0 heta1
      delta hdelta0 hdelta1).harmFlagRate = eta := rfl

/-- Projection simp lemma for `ofSharedDilutionModel.gapRate`. -/
@[simp]
theorem ofSharedDilutionModel_gapRate (M : SharedDilutionModel) (h rPlus rMinus : ℕ → ℝ)
    (hh0 : ∀ i, 0 ≤ h i) (hh1 : ∀ i, h i ≤ 1)
    (hrPos : ∀ i, 0 ≤ rPlus i) (hrNeg : ∀ i, 0 ≤ rMinus i)
    (eta : ℝ) (heta0 : 0 < eta) (heta1 : eta ≤ 1)
    (delta : ℕ → ℝ) (hdelta0 : ∀ i, 0 < delta i) (hdelta1 : ∀ i, delta i ≤ 1) :
    (ofSharedDilutionModel M h rPlus rMinus hh0 hh1 hrPos hrNeg eta heta0 heta1
      delta hdelta0 hdelta1).gapRate = delta := rfl

end FeedbackChannel

/-- Conditional gain distributions $\mu_i^+$ (given $\zeta_{i,t} = 0$) and $\mu_i^-$ (given
$\zeta_{i,t} = 1$) matching the conditional expectations in Assumption C.1 (`ass:obs`). -/
structure GainLaws (ϖ : FeedbackChannel) where
  /-- Conditional distribution of $X_{i,t}$ given $\zeta_{i,t} = 0$. -/
  posLaw : ℕ → Measure ℝ
  /-- Conditional distribution of $X_{i,t}$ given $\zeta_{i,t} = 1$. -/
  negLaw : ℕ → Measure ℝ
  /-- Each `posLaw i` is a probability measure. -/
  posLaw_prob : ∀ i, IsProbabilityMeasure (posLaw i)
  /-- Each `negLaw i` is a probability measure. -/
  negLaw_prob : ∀ i, IsProbabilityMeasure (negLaw i)
  /-- The identity function is integrable under `posLaw i`. -/
  posLaw_integrable : ∀ i, Integrable id (posLaw i)
  /-- The identity function is integrable under `negLaw i`. -/
  negLaw_integrable : ∀ i, Integrable id (negLaw i)
  /-- Mean condition $\mathbb{E}[X_{i,t} \mid \zeta_{i,t} = 0] = r_i^+$. -/
  posLaw_integral : ∀ i, ∫ x, x ∂posLaw i = ϖ.gainPos i
  /-- Mean condition $\mathbb{E}[X_{i,t} \mid \zeta_{i,t} = 1] = -r_i^-$. -/
  negLaw_integral : ∀ i, ∫ x, x ∂negLaw i = -ϖ.lossNeg i

/-- Canonical Dirac gain distributions matching any `FeedbackChannel`. -/
noncomputable def diracGainLaws (ϖ : FeedbackChannel) : GainLaws ϖ where
  posLaw := fun i ↦ Measure.dirac (ϖ.gainPos i)
  negLaw := fun i ↦ Measure.dirac (-ϖ.lossNeg i)
  posLaw_prob := fun _ ↦ inferInstance
  negLaw_prob := fun _ ↦ inferInstance
  posLaw_integrable := fun _ ↦ integrable_dirac (by simp)
  negLaw_integrable := fun _ ↦ integrable_dirac (by simp)
  posLaw_integral := fun i ↦ integral_dirac id (ϖ.gainPos i)
  negLaw_integral := fun i ↦ integral_dirac id (-ϖ.lossNeg i)

/-- Projection simp lemma for `(diracGainLaws ϖ).posLaw`. -/
@[simp]
theorem diracGainLaws_posLaw (ϖ : FeedbackChannel) (i : ℕ) :
    (diracGainLaws ϖ).posLaw i = Measure.dirac (ϖ.gainPos i) := by
  unfold diracGainLaws; rfl

/-- Projection simp lemma for `(diracGainLaws ϖ).negLaw`. -/
@[simp]
theorem diracGainLaws_negLaw (ϖ : FeedbackChannel) (i : ℕ) :
    (diracGainLaws ϖ).negLaw i = Measure.dirac (-ϖ.lossNeg i) := by
  unfold diracGainLaws; rfl

/-- Magnitude-feedback assumption (Assumption C.3, `ass:mag`): observed gains lie a.e. in
$[-1, 1]$ and relevance probabilities satisfy $p_i \ge p_{\min} > 0$. -/
structure MagnitudeCondition (ϖ : FeedbackChannel) (laws : GainLaws ϖ) where
  /-- Positive lower bound $p_{\min} > 0$ on relevance probabilities. -/
  pMin : ℝ
  /-- $p_{\min}$ is strictly positive. -/
  pMin_pos : 0 < pMin
  /-- Every instruction has relevance probability at least $p_{\min}$. -/
  pMin_le : ∀ i, pMin ≤ ϖ.relevanceProb i
  /-- Conditional gains given $\zeta_{i,t} = 0$ lie a.e. in $[-1, 1]$. -/
  posLaw_mem_Icc : ∀ i, ∀ᵐ x ∂laws.posLaw i, x ∈ Set.Icc (-1 : ℝ) 1
  /-- Conditional gains given $\zeta_{i,t} = 1$ lie a.e. in $[-1, 1]$. -/
  negLaw_mem_Icc : ∀ i, ∀ᵐ x ∂laws.negLaw i, x ∈ Set.Icc (-1 : ℝ) 1

/-- Under magnitude feedback, $|w_i| \le 1$ for every instruction $i$. -/
theorem MagnitudeCondition.abs_itemValue_le_one {ϖ : FeedbackChannel} {laws : GainLaws ϖ}
    (hMag : MagnitudeCondition ϖ laws) (i : ℕ) : |ϖ.itemValue i| ≤ 1 := by
  have := laws.posLaw_prob i
  have := laws.negLaw_prob i
  have hPosAbs : |ϖ.gainPos i| ≤ 1 := by
    rw [← laws.posLaw_integral i]
    have hLe : ‖∫ x, x ∂laws.posLaw i‖ ≤ ∫ x, ‖x‖ ∂laws.posLaw i := norm_integral_le_integral_norm _
    have hNorm : ∫ x, ‖x‖ ∂laws.posLaw i ≤ ∫ _x, (1 : ℝ) ∂laws.posLaw i := by
      refine integral_mono_ae (laws.posLaw_integrable i).norm (integrable_const 1) ?_
      exact (hMag.posLaw_mem_Icc i).mono fun x hx ↦ abs_le.mpr hx
    have hOne : ∫ _x, (1 : ℝ) ∂laws.posLaw i = 1 := by simp
    simpa [Real.norm_eq_abs] using hLe.trans (hNorm.trans_eq hOne)
  have hNegAbs : |(-ϖ.lossNeg i)| ≤ 1 := by
    rw [← laws.negLaw_integral i]
    have hLe : ‖∫ x, x ∂laws.negLaw i‖ ≤ ∫ x, ‖x‖ ∂laws.negLaw i := norm_integral_le_integral_norm _
    have hNorm : ∫ x, ‖x‖ ∂laws.negLaw i ≤ ∫ _x, (1 : ℝ) ∂laws.negLaw i := by
      refine integral_mono_ae (laws.negLaw_integrable i).norm (integrable_const 1) ?_
      exact (hMag.negLaw_mem_Icc i).mono fun x hx ↦ abs_le.mpr hx
    have hOne : ∫ _x, (1 : ℝ) ∂laws.negLaw i = 1 := by simp
    simpa [Real.norm_eq_abs] using hLe.trans (hNorm.trans_eq hOne)
  have hrPosLe : ϖ.gainPos i ≤ 1 := (abs_le.mp hPosAbs).2
  have hrNegLe : ϖ.lossNeg i ≤ 1 := by
    have := (abs_le.mp (by simpa [abs_neg] using hNegAbs : |ϖ.lossNeg i| ≤ 1)).2; exact this
  have hGainAbs : |ϖ.expectedGain i| ≤ 1 := by
    rw [FeedbackChannel.expectedGain_def, abs_le]
    have hh0 := ϖ.harmProb_nonneg i
    have hh1 := ϖ.harmProb_le_one i
    have hr0 := ϖ.gainPos_nonneg i
    have hl0 := ϖ.lossNeg_nonneg i
    constructor <;> nlinarith
  rw [FeedbackChannel.itemValue_def, abs_mul]
  calc
    |ϖ.relevanceProb i| * |ϖ.expectedGain i|
        = ϖ.relevanceProb i * |ϖ.expectedGain i| := by
          rw [abs_of_nonneg (ϖ.relevanceProb_nonneg i)]
    _ ≤ 1 * 1 := mul_le_mul (ϖ.relevanceProb_le_one i) hGainAbs (abs_nonneg _) zero_le_one
    _ = 1 := mul_one 1

/-- Tied-loads condition (Assumption C.4, `ass:tied`) for a shared-dilution model with batch size
$s$: $\theta_i = \lambda a_i$ ($\lambda > 0$ known), $a_i \le a_{\max}$, $g$ is continuously
differentiable on $[0, \infty)$, and $G'(x) > 0$ on $[0, s a_{\max}]$ where $G(x) = x g(x)$. -/
structure TiedLoadsCondition (M : SharedDilutionModel) (s : ℕ) where
  /-- Known ratio $\lambda > 0$ tying intrinsic compliance to load: $\theta_i = \lambda a_i$. -/
  lambda : ℝ
  /-- Known uniform upper bound $a_{\max}$ on instruction loads. -/
  aMax : ℝ
  /-- Derivative $g'$ of the dilution curve $g$ on $[0, \infty)$. -/
  gDeriv : ℝ → ℝ
  /-- Ratio $\lambda$ is strictly positive. -/
  lambda_pos : 0 < lambda
  /-- Tied-loads identity $\theta_i = \lambda a_i$. -/
  tied_eq : ∀ i, M.intrinsicCompliance i = lambda * M.attentionLoad i
  /-- Every instruction load is bounded above by $a_{\max}$. -/
  attentionLoad_le_aMax : ∀ i, M.attentionLoad i ≤ aMax
  /-- Dilution curve $g$ has derivative `gDeriv` within $[0, \infty)$. -/
  hasDerivWithinAt_g :
    ∀ x ∈ Set.Ici (0 : ℝ), HasDerivWithinAt M.dilutionCurve (gDeriv x) (Set.Ici 0) x
  /-- Derivative `gDeriv` is continuous on $[0, \infty)$. -/
  continuousOn_gDeriv : ContinuousOn gDeriv (Set.Ici (0 : ℝ))
  /-- $G'(x) = g(x) + x g'(x) > 0$ on $[0, s a_{\max}]$. -/
  GDeriv_pos : ∀ x ∈ Set.Icc (0 : ℝ) ((s : ℝ) * aMax),
    0 < M.dilutionCurve x + x * gDeriv x

/-- Under `TiedLoadsCondition`, $a_{\max} > 0$. -/
theorem TiedLoadsCondition.aMax_pos {M : SharedDilutionModel} {s : ℕ}
    (hT : TiedLoadsCondition M s) : 0 < hT.aMax :=
  lt_of_lt_of_le (M.attentionLoad_pos 0) (hT.attentionLoad_le_aMax 0)

/-! ### Transcript Symbols, Latent Draws, and Observation Laws -/

/-- Censored single-item transcript symbol observed in a session under Assumption C.1
(`ass:obs`). -/
inductive ObsSymbol : Type
  /-- Loaded instruction was not relevant ($\xi_{i,t} = 0$). -/
  | notRelevant
  /-- Loaded instruction was relevant but ignored ($\xi_{i,t} = 1, F_{i,t} = 0$). -/
  | ignored
  /-- Loaded instruction was followed without a harm flag ($(\xi, F, H) = (1, 1, 0)$). -/
  | followedNoHarm
  /-- Loaded instruction was followed and triggered a harm flag ($(\xi, F, H) = (1, 1, 1)$). -/
  | followedHarm
  /-- Absent instruction produced no gap sighting ($\Gamma_{i,t} = 0$). -/
  | absentQuiet
  /-- Absent instruction produced a gap sighting ($\Gamma_{i,t} = 1$). -/
  | absentGap
  deriving DecidableEq

/-- Canonical equivalence between `ObsSymbol` and `Fin 6`. -/
private def obsSymbolEquivFin6 : ObsSymbol ≃ Fin 6 where
  toFun
    | .notRelevant => 0
    | .ignored => 1
    | .followedNoHarm => 2
    | .followedHarm => 3
    | .absentQuiet => 4
    | .absentGap => 5
  invFun
    | 0 => .notRelevant
    | 1 => .ignored
    | 2 => .followedNoHarm
    | 3 => .followedHarm
    | 4 => .absentQuiet
    | 5 => .absentGap
  left_inv x := by cases x <;> rfl
  right_inv i := by fin_cases i <;> rfl

/-- `ObsSymbol` is finite, hence countable. -/
instance instFiniteObsSymbol : Finite ObsSymbol := Finite.of_equiv (Fin 6) obsSymbolEquivFin6.symm

/-- Discrete measurable space on `ObsSymbol`. -/
instance instMeasurableSpaceObsSymbol : MeasurableSpace ObsSymbol := ⊤

/-- Singletons in `ObsSymbol` are measurable. -/
instance instMeasurableSingletonClassObsSymbol : MeasurableSingletonClass ObsSymbol :=
  ⟨fun _ ↦ trivial⟩

/-- Conditional joint distribution on $(\zeta_{i,t}, X_{i,t}) \in \mathrm{Bool} \times \mathbb{R}$
with $\zeta_{i,t} \sim \mathrm{Bern}(h_i)$ and $X_{i,t} \mid \zeta_{i,t} = 0 \sim \mu_0$,
$X_{i,t} \mid \zeta_{i,t} = 1 \sim \mu_1$. -/
noncomputable def condGainMeasure (h : unitInterval) (μ₀ μ₁ : Measure ℝ) : Measure (Bool × ℝ) :=
  (unitInterval.toNNReal (σ h) : ℝ≥0∞) • (Measure.dirac false).prod μ₀ +
    (unitInterval.toNNReal h : ℝ≥0∞) • (Measure.dirac true).prod μ₁

/-- Definitional unfolding lemma for `condGainMeasure`. -/
theorem condGainMeasure_def (h : unitInterval) (μ₀ μ₁ : Measure ℝ) :
    condGainMeasure h μ₀ μ₁ =
      (unitInterval.toNNReal (σ h) : ℝ≥0∞) • (Measure.dirac false).prod μ₀ +
        (unitInterval.toNNReal h : ℝ≥0∞) • (Measure.dirac true).prod μ₁ := by
  unfold condGainMeasure; rfl

/-- `condGainMeasure` is a probability measure whenever `μ₀` and `μ₁` are probability measures. -/
instance instIsProbabilityMeasureCondGainMeasure (h : unitInterval) (μ₀ μ₁ : Measure ℝ)
    [IsProbabilityMeasure μ₀] [IsProbabilityMeasure μ₁] :
    IsProbabilityMeasure (condGainMeasure h μ₀ μ₁) := by
  refine ⟨?_⟩
  rw [condGainMeasure_def]
  simp only [FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    measure_univ, mul_one, ← ENNReal.coe_add]
  have hSum : (unitInterval.toNNReal (σ h) : NNReal) + unitInterval.toNNReal h = 1 := by
    ext; simp
  rw [hSum, ENNReal.coe_one]

private lemma condGainMeasure_prod_univ (h : unitInterval) (μ₀ μ₁ : Measure ℝ)
    [IsProbabilityMeasure μ₀] [IsProbabilityMeasure μ₁] (b : Bool) :
    condGainMeasure h μ₀ μ₁ ({b} ×ˢ Set.univ) =
      if b then (unitInterval.toNNReal h : ℝ≥0∞) else (unitInterval.toNNReal (σ h) : ℝ≥0∞) := by
  cases b <;> simp [condGainMeasure_def, Measure.prod_prod]

/-- Latent per-(session, item) draw $(\xi, F, (\zeta, X), \vartheta, \gamma)$. -/
abbrev LatentDraw : Type := Bool × Bool × (Bool × ℝ) × Bool × Bool

/-- Relevance indicator $\xi_{i,t}$ extracted from a latent draw. -/
@[expose]
def LatentDraw.relevant (x : LatentDraw) : Bool := x.1

/-- Compliance indicator $F_{i,t}$ extracted from a latent draw. -/
@[expose]
def LatentDraw.complied (x : LatentDraw) : Bool := x.2.1

/-- Harm indicator $\zeta_{i,t}$ extracted from a latent draw. -/
@[expose]
def LatentDraw.harmful (x : LatentDraw) : Bool := x.2.2.1.1

/-- Realized gain $X_{i,t}$ extracted from a latent draw. -/
@[expose]
def LatentDraw.gain (x : LatentDraw) : ℝ := x.2.2.1.2

/-- Harm-flag indicator $\vartheta_{i,t}$ extracted from a latent draw. -/
@[expose]
def LatentDraw.harmFlagged (x : LatentDraw) : Bool := x.2.2.2.1

/-- Gap-detection indicator $\gamma_{i,t}$ extracted from a latent draw. -/
@[expose]
def LatentDraw.gapDetected (x : LatentDraw) : Bool := x.2.2.2.2

/-- Single-cell latent probability measure for item `i` when file `S` is loaded. -/
noncomputable def cellMeasure (ϖ : FeedbackChannel) (laws : GainLaws ϖ) (S : Finset ℕ)
    (i : ℕ) : Measure LatentDraw :=
  let pI : unitInterval := ⟨ϖ.relevanceProb i, ϖ.relevanceProb_nonneg i, ϖ.relevanceProb_le_one i⟩
  let qI : unitInterval := ⟨ϖ.compliance S i, ϖ.compliance_nonneg S i, ϖ.compliance_le_one S i⟩
  let hI : unitInterval := ⟨ϖ.harmProb i, ϖ.harmProb_nonneg i, ϖ.harmProb_le_one i⟩
  let etaI : unitInterval := ⟨ϖ.harmFlagRate, ϖ.harmFlagRate_pos.le, ϖ.harmFlagRate_le_one⟩
  let dI : unitInterval := ⟨ϖ.gapRate i, (ϖ.gapRate_pos i).le, ϖ.gapRate_le_one i⟩
  (bernoulliMeasure true false pI).prod
    ((bernoulliMeasure true false qI).prod
      ((condGainMeasure hI (laws.posLaw i) (laws.negLaw i)).prod
        ((bernoulliMeasure true false etaI).prod (bernoulliMeasure true false dI))))

/-- Definitional unfolding lemma for `cellMeasure`. -/
theorem cellMeasure_def (ϖ : FeedbackChannel) (laws : GainLaws ϖ) (S : Finset ℕ) (i : ℕ) :
    cellMeasure ϖ laws S i =
      (bernoulliMeasure true false
        ⟨ϖ.relevanceProb i, ϖ.relevanceProb_nonneg i, ϖ.relevanceProb_le_one i⟩).prod
        ((bernoulliMeasure true false
          ⟨ϖ.compliance S i, ϖ.compliance_nonneg S i, ϖ.compliance_le_one S i⟩).prod
          ((condGainMeasure
            ⟨ϖ.harmProb i, ϖ.harmProb_nonneg i, ϖ.harmProb_le_one i⟩
            (laws.posLaw i) (laws.negLaw i)).prod
            ((bernoulliMeasure true false
              ⟨ϖ.harmFlagRate, ϖ.harmFlagRate_pos.le, ϖ.harmFlagRate_le_one⟩).prod
              (bernoulliMeasure true false
                ⟨ϖ.gapRate i, (ϖ.gapRate_pos i).le, ϖ.gapRate_le_one i⟩)))) := by
  unfold cellMeasure; rfl

/-- Every single-cell latent measure is a probability measure. -/
instance instIsProbabilityMeasureCellMeasure (ϖ : FeedbackChannel) (laws : GainLaws ϖ)
    (S : Finset ℕ) (i : ℕ) : IsProbabilityMeasure (cellMeasure ϖ laws S i) := by
  have := laws.posLaw_prob i
  have := laws.negLaw_prob i
  rw [cellMeasure_def]
  infer_instance

/-- Joint probability law of the independent latent process across all `(t, i) : ℕ × ℕ` under a
deterministic design `design : ℕ → Finset ℕ`. -/
noncomputable def latentProcessMeasure (ϖ : FeedbackChannel) (laws : GainLaws ϖ)
    (design : ℕ → Finset ℕ) : Measure (ℕ × ℕ → LatentDraw) :=
  Measure.infinitePi fun ti : ℕ × ℕ ↦ cellMeasure ϖ laws (design ti.1) ti.2

/-- Definitional unfolding lemma for `latentProcessMeasure`. -/
theorem latentProcessMeasure_def (ϖ : FeedbackChannel) (laws : GainLaws ϖ)
    (design : ℕ → Finset ℕ) :
    latentProcessMeasure ϖ laws design =
      Measure.infinitePi fun ti : ℕ × ℕ ↦ cellMeasure ϖ laws (design ti.1) ti.2 := by
  unfold latentProcessMeasure; rfl

/-- Censored observation map sending a single latent draw to its `ObsSymbol`. -/
@[expose]
def observeCell (inFile : Bool) (x : LatentDraw) : ObsSymbol :=
  if inFile then
    if !x.relevant then .notRelevant
    else if !x.complied then .ignored
    else if x.harmful && x.harmFlagged then .followedHarm
    else .followedNoHarm
  else
    if x.relevant && x.gapDetected then .absentGap else .absentQuiet

/-- Definitional unfolding lemma for `observeCell`. -/
theorem observeCell_def (inFile : Bool) (x : LatentDraw) :
    observeCell inFile x =
      if inFile then
        if !x.relevant then .notRelevant
        else if !x.complied then .ignored
        else if x.harmful && x.harmFlagged then .followedHarm
        else .followedNoHarm
      else
        if x.relevant && x.gapDetected then .absentGap else .absentQuiet := rfl

/-- Measurability of `observeCell inFile`. -/
theorem measurable_observeCell (inFile : Bool) : Measurable (observeCell inFile) := by
  have hmRel : Measurable (fun x : LatentDraw ↦ x.relevant) := measurable_fst
  have hmComp : Measurable (fun x : LatentDraw ↦ x.complied) := measurable_fst.comp measurable_snd
  have hmHarm : Measurable (fun x : LatentDraw ↦ x.harmful) :=
    measurable_fst.comp (measurable_fst.comp (measurable_snd.comp measurable_snd))
  have hmFlag : Measurable (fun x : LatentDraw ↦ x.harmFlagged) :=
    measurable_fst.comp (measurable_snd.comp (measurable_snd.comp measurable_snd))
  have hmGap : Measurable (fun x : LatentDraw ↦ x.gapDetected) :=
    measurable_snd.comp (measurable_snd.comp (measurable_snd.comp measurable_snd))
  let proj : LatentDraw → Bool × Bool × Bool × Bool × Bool :=
    fun x ↦ (x.relevant, x.complied, x.harmful, x.harmFlagged, x.gapDetected)
  let decode : Bool × Bool × Bool × Bool × Bool → ObsSymbol := fun b ↦
    if inFile then
      if !b.1 then .notRelevant
      else if !b.2.1 then .ignored
      else if b.2.2.1 && b.2.2.2.1 then .followedHarm
      else .followedNoHarm
    else
      if b.1 && b.2.2.2.2 then .absentGap else .absentQuiet
  have hEq : observeCell inFile = decode ∘ proj := rfl
  rw [hEq]
  exact (measurable_of_countable decode).comp
    (hmRel.prodMk (hmComp.prodMk (hmHarm.prodMk (hmFlag.prodMk hmGap))))

/-- Marginal distribution of a single censored observation symbol $O_{i,t}$ when file `S` is
loaded (`inFile = true`) or not (`inFile = false`). -/
noncomputable def obsCellMeasure (ϖ : FeedbackChannel) (inFile : Bool) (S : Finset ℕ) (i : ℕ) :
    Measure ObsSymbol :=
  if inFile then
    ENNReal.ofReal (1 - ϖ.relevanceProb i) • Measure.dirac .notRelevant +
      ENNReal.ofReal (ϖ.relevanceProb i * (1 - ϖ.compliance S i)) • Measure.dirac .ignored +
      ENNReal.ofReal (ϖ.relevanceProb i * ϖ.compliance S i *
        (1 - ϖ.harmFlagRate * ϖ.harmProb i)) • Measure.dirac .followedNoHarm +
      ENNReal.ofReal (ϖ.relevanceProb i * ϖ.compliance S i *
        (ϖ.harmFlagRate * ϖ.harmProb i)) • Measure.dirac .followedHarm
  else
    ENNReal.ofReal (1 - ϖ.gapRate i * ϖ.relevanceProb i) • Measure.dirac .absentQuiet +
      ENNReal.ofReal (ϖ.gapRate i * ϖ.relevanceProb i) • Measure.dirac .absentGap

/-- Definitional unfolding lemma for `obsCellMeasure`. -/
theorem obsCellMeasure_def (ϖ : FeedbackChannel) (inFile : Bool) (S : Finset ℕ) (i : ℕ) :
    obsCellMeasure ϖ inFile S i =
      if inFile then
        ENNReal.ofReal (1 - ϖ.relevanceProb i) • Measure.dirac .notRelevant +
          ENNReal.ofReal (ϖ.relevanceProb i * (1 - ϖ.compliance S i)) • Measure.dirac .ignored +
          ENNReal.ofReal (ϖ.relevanceProb i * ϖ.compliance S i *
            (1 - ϖ.harmFlagRate * ϖ.harmProb i)) • Measure.dirac .followedNoHarm +
          ENNReal.ofReal (ϖ.relevanceProb i * ϖ.compliance S i *
            (ϖ.harmFlagRate * ϖ.harmProb i)) • Measure.dirac .followedHarm
      else
        ENNReal.ofReal (1 - ϖ.gapRate i * ϖ.relevanceProb i) • Measure.dirac .absentQuiet +
          ENNReal.ofReal (ϖ.gapRate i * ϖ.relevanceProb i) • Measure.dirac .absentGap := by
  unfold obsCellMeasure; rfl

/-- Singleton evaluation of `obsCellMeasure` when the instruction is in the loaded file. -/
theorem obsCellMeasure_singleton_true (ϖ : FeedbackChannel) (S : Finset ℕ) (i : ℕ)
    (sym : ObsSymbol) :
    obsCellMeasure ϖ true S i {sym} =
      match sym with
      | .notRelevant => ENNReal.ofReal (1 - ϖ.relevanceProb i)
      | .ignored => ENNReal.ofReal (ϖ.relevanceProb i * (1 - ϖ.compliance S i))
      | .followedNoHarm =>
          ENNReal.ofReal (ϖ.relevanceProb i * ϖ.compliance S i *
            (1 - ϖ.harmFlagRate * ϖ.harmProb i))
      | .followedHarm =>
          ENNReal.ofReal (ϖ.relevanceProb i * ϖ.compliance S i *
            (ϖ.harmFlagRate * ϖ.harmProb i))
      | .absentQuiet => 0
      | .absentGap => 0 := by
  cases sym <;> simp [obsCellMeasure_def]

/-- Singleton evaluation of `obsCellMeasure` when the instruction is absent from the file. -/
theorem obsCellMeasure_singleton_false (ϖ : FeedbackChannel) (S : Finset ℕ) (i : ℕ)
    (sym : ObsSymbol) :
    obsCellMeasure ϖ false S i {sym} =
      match sym with
      | .absentQuiet => ENNReal.ofReal (1 - ϖ.gapRate i * ϖ.relevanceProb i)
      | .absentGap => ENNReal.ofReal (ϖ.gapRate i * ϖ.relevanceProb i)
      | _ => 0 := by
  cases sym <;> simp [obsCellMeasure_def]

/-- Every `obsCellMeasure` is a probability measure. -/
instance instIsProbabilityMeasureObsCellMeasure (ϖ : FeedbackChannel) (inFile : Bool)
    (S : Finset ℕ) (i : ℕ) : IsProbabilityMeasure (obsCellMeasure ϖ inFile S i) := by
  refine ⟨?_⟩
  have hp0 := ϖ.relevanceProb_nonneg i; have hp1 := ϖ.relevanceProb_le_one i
  have hq0 := ϖ.compliance_nonneg S i; have hq1 := ϖ.compliance_le_one S i
  have hh0 := ϖ.harmProb_nonneg i; have hh1 := ϖ.harmProb_le_one i
  have heta0 := ϖ.harmFlagRate_pos.le; have heta1 := ϖ.harmFlagRate_le_one
  have hd0 := (ϖ.gapRate_pos i).le; have hd1 := ϖ.gapRate_le_one i
  cases inFile
  · rw [obsCellMeasure_def]
    simp only [Bool.false_eq_true, ↓reduceIte, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul, measure_univ, mul_one]
    rw [← ENNReal.ofReal_add (by nlinarith) (mul_nonneg hd0 hp0)]
    norm_num
  · rw [obsCellMeasure_def]
    simp only [↓reduceIte, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul, measure_univ, mul_one]
    have h1 : 0 ≤ 1 - ϖ.relevanceProb i := sub_nonneg.mpr hp1
    have h2 : 0 ≤ ϖ.relevanceProb i * (1 - ϖ.compliance S i) :=
      mul_nonneg hp0 (sub_nonneg.mpr hq1)
    have h3 : 0 ≤ ϖ.relevanceProb i * ϖ.compliance S i * (1 - ϖ.harmFlagRate * ϖ.harmProb i) :=
      mul_nonneg (mul_nonneg hp0 hq0) (by nlinarith)
    have h4 : 0 ≤ ϖ.relevanceProb i * ϖ.compliance S i * (ϖ.harmFlagRate * ϖ.harmProb i) :=
      mul_nonneg (mul_nonneg hp0 hq0) (mul_nonneg heta0 hh0)
    rw [← ENNReal.ofReal_add h1 h2, ← ENNReal.ofReal_add (add_nonneg h1 h2) h3,
      ← ENNReal.ofReal_add (add_nonneg (add_nonneg h1 h2) h3) h4]
    have hSum : (1 - ϖ.relevanceProb i) + ϖ.relevanceProb i * (1 - ϖ.compliance S i) +
        ϖ.relevanceProb i * ϖ.compliance S i * (1 - ϖ.harmFlagRate * ϖ.harmProb i) +
        ϖ.relevanceProb i * ϖ.compliance S i * (ϖ.harmFlagRate * ϖ.harmProb i) = 1 := by ring
    rw [hSum, ENNReal.ofReal_one]

/-- Pushing forward `cellMeasure` along `observeCell inFile` yields `obsCellMeasure`. -/
theorem cellMeasure_map_observeCell (ϖ : FeedbackChannel) (laws : GainLaws ϖ) (inFile : Bool)
    (S : Finset ℕ) (i : ℕ) :
    (cellMeasure ϖ laws S i).map (observeCell inFile) = obsCellMeasure ϖ inFile S i := by
  have := laws.posLaw_prob i
  have := laws.negLaw_prob i
  rw [Measure.ext_iff_singleton]
  intro sym
  rw [Measure.map_apply (measurable_observeCell inFile) (measurableSet_singleton sym)]
  let hI : unitInterval := ⟨ϖ.harmProb i, ϖ.harmProb_nonneg i, ϖ.harmProb_le_one i⟩
  have h1m : ∀ (x : ℝ) (hx0 : 0 ≤ x) (hx1 : x ≤ 1),
      (unitInterval.toNNReal (σ (⟨x, hx0, hx1⟩ : unitInterval)) : ℝ≥0∞) =
        ENNReal.ofReal (1 - x) := by
    intro x hx0 hx1
    rw [ENNReal.ofReal_eq_coe_nnreal (sub_nonneg.mpr hx1)]
    rfl
  have hcoe : ∀ (x : ℝ) (hx0 : 0 ≤ x) (hx1 : x ≤ 1),
      (unitInterval.toNNReal (⟨x, hx0, hx1⟩ : unitInterval) : ℝ≥0∞) = ENNReal.ofReal x := by
    intro x hx0 hx1
    rw [ENNReal.ofReal_eq_coe_nnreal hx0]
    rfl
  have hbTrue : ∀ (u : unitInterval),
      bernoulliMeasure true false u {true} = (unitInterval.toNNReal u : ℝ≥0∞) := fun u ↦
    bernoulliMeasure_apply_of_mem_of_notMem u MeasurableSet.of_discrete rfl (by simp)
  have hbFalse : ∀ (u : unitInterval),
      bernoulliMeasure true false u {false} = (unitInterval.toNNReal (σ u) : ℝ≥0∞) := fun u ↦
    bernoulliMeasure_apply_of_notMem_of_mem u MeasurableSet.of_discrete (by simp) rfl
  have hbUniv : ∀ (u : unitInterval), bernoulliMeasure true false u Set.univ = 1 :=
    fun u ↦ measure_univ
  have hcgUniv : condGainMeasure hI (laws.posLaw i) (laws.negLaw i) Set.univ = 1 := measure_univ
  cases inFile
  · rw [obsCellMeasure_singleton_false]
    cases sym
    case notRelevant | ignored | followedNoHarm | followedHarm =>
      convert (measure_empty : cellMeasure ϖ laws S i ∅ = 0)
      ext x; simp [observeCell]; split_ifs <;> simp
    case absentQuiet =>
      have hPre : observeCell false ⁻¹' {ObsSymbol.absentQuiet} =
          ({false} ×ˢ Set.univ) ∪
            ({true} ×ˢ (Set.univ ×ˢ (Set.univ ×ˢ (Set.univ ×ˢ {false})))) := by
        ext ⟨r, c, ⟨h, g⟩, f, d⟩
        simp only [Set.mem_preimage, Set.mem_singleton_iff, observeCell, LatentDraw.relevant,
          LatentDraw.gapDetected, Bool.false_eq_true, ↓reduceIte, Set.mem_union, Set.mem_prod,
          Set.mem_univ, and_true, true_and]
        cases r <;> cases d <;> simp
      have hDisj : Disjoint ({false} ×ˢ (Set.univ : Set (Bool × (Bool × ℝ) × Bool × Bool)))
          ({true} ×ˢ (Set.univ ×ˢ (Set.univ ×ˢ (Set.univ ×ˢ {false})))) := by
        rw [Set.disjoint_left]; intro x hx1 hx2
        simp only [Set.mem_prod, Set.mem_singleton_iff] at hx1 hx2
        exact Bool.false_ne_true (hx1.1.symm.trans hx2.1)
      have hMeas2 : MeasurableSet
          (({true} ×ˢ (Set.univ ×ˢ (Set.univ ×ˢ (Set.univ ×ˢ ({false} : Set Bool))))) :
            Set LatentDraw) :=
        (measurableSet_singleton true).prod (MeasurableSet.univ.prod (MeasurableSet.univ.prod
          (MeasurableSet.univ.prod (measurableSet_singleton false))))
      rw [hPre, measure_union hDisj hMeas2, cellMeasure_def]
      have hTailUniv :
          (bernoulliMeasure true false
            ⟨ϖ.compliance S i, ϖ.compliance_nonneg S i, ϖ.compliance_le_one S i⟩).prod
          ((condGainMeasure
            ⟨ϖ.harmProb i, ϖ.harmProb_nonneg i, ϖ.harmProb_le_one i⟩
            (laws.posLaw i) (laws.negLaw i)).prod
          ((bernoulliMeasure true false
            ⟨ϖ.harmFlagRate, ϖ.harmFlagRate_pos.le, ϖ.harmFlagRate_le_one⟩).prod
          (bernoulliMeasure true false
            ⟨ϖ.gapRate i, (ϖ.gapRate_pos i).le, ϖ.gapRate_le_one i⟩))) Set.univ = 1 :=
        measure_univ
      simp only [Measure.prod_prod, hbFalse, hbTrue, hbUniv, hTailUniv, one_mul, mul_one]
      rw [hcgUniv, one_mul, h1m _ (ϖ.relevanceProb_nonneg i) (ϖ.relevanceProb_le_one i),
        hcoe _ (ϖ.relevanceProb_nonneg i) (ϖ.relevanceProb_le_one i),
        h1m _ (ϖ.gapRate_pos i).le (ϖ.gapRate_le_one i),
        ← ENNReal.ofReal_mul (ϖ.relevanceProb_nonneg i),
        ← ENNReal.ofReal_add (sub_nonneg.mpr (ϖ.relevanceProb_le_one i))
          (mul_nonneg (ϖ.relevanceProb_nonneg i) (sub_nonneg.mpr (ϖ.gapRate_le_one i)))]
      congr 1; ring
    case absentGap =>
      have hPre : observeCell false ⁻¹' {ObsSymbol.absentGap} =
          {true} ×ˢ (Set.univ ×ˢ (Set.univ ×ˢ (Set.univ ×ˢ {true}))) := by
        ext ⟨r, c, ⟨h, g⟩, f, d⟩
        simp only [Set.mem_preimage, Set.mem_singleton_iff, observeCell, LatentDraw.relevant,
          LatentDraw.gapDetected, Bool.false_eq_true, ↓reduceIte, Set.mem_prod, Set.mem_univ,
          true_and]
        cases r <;> cases d <;> simp
      rw [hPre, cellMeasure_def]
      simp only [Measure.prod_prod, hbTrue, hbUniv, one_mul]
      rw [hcgUniv, one_mul, hcoe _ (ϖ.relevanceProb_nonneg i) (ϖ.relevanceProb_le_one i),
        hcoe _ (ϖ.gapRate_pos i).le (ϖ.gapRate_le_one i),
        ← ENNReal.ofReal_mul (ϖ.relevanceProb_nonneg i)]
      congr 1; ring
  · rw [obsCellMeasure_singleton_true]
    cases sym
    case absentQuiet | absentGap =>
      convert (measure_empty : cellMeasure ϖ laws S i ∅ = 0)
      ext x; simp [observeCell]; split_ifs <;> simp
    case notRelevant =>
      have hPre : observeCell true ⁻¹' {ObsSymbol.notRelevant} = {false} ×ˢ Set.univ := by
        ext ⟨r, c, ⟨h, g⟩, f, d⟩
        simp only [Set.mem_preimage, Set.mem_singleton_iff, observeCell, LatentDraw.relevant,
          ↓reduceIte, Set.mem_prod, Set.mem_univ, and_true]
        cases r <;> simp
        split_ifs <;> simp
      rw [hPre, cellMeasure_def, Measure.prod_prod, hbFalse, measure_univ, mul_one,
        h1m _ (ϖ.relevanceProb_nonneg i) (ϖ.relevanceProb_le_one i)]
    case ignored =>
      have hPre : observeCell true ⁻¹' {ObsSymbol.ignored} =
          {true} ×ˢ ({false} ×ˢ Set.univ) := by
        ext ⟨r, c, ⟨h, g⟩, f, d⟩
        simp only [Set.mem_preimage, Set.mem_singleton_iff, observeCell, LatentDraw.relevant,
          LatentDraw.complied, ↓reduceIte, Set.mem_prod, Set.mem_univ, and_true]
        cases r <;> cases c <;> simp
        split_ifs <;> simp
      rw [hPre, cellMeasure_def, Measure.prod_prod, Measure.prod_prod, hbTrue, hbFalse,
        measure_univ, mul_one,
        hcoe _ (ϖ.relevanceProb_nonneg i) (ϖ.relevanceProb_le_one i),
        h1m _ (ϖ.compliance_nonneg S i) (ϖ.compliance_le_one S i),
        ← ENNReal.ofReal_mul (ϖ.relevanceProb_nonneg i)]
    case followedHarm =>
      have hPre : observeCell true ⁻¹' {ObsSymbol.followedHarm} =
          {true} ×ˢ ({true} ×ˢ (({true} ×ˢ Set.univ) ×ˢ ({true} ×ˢ Set.univ))) := by
        ext ⟨r, c, ⟨h, g⟩, f, d⟩
        simp only [Set.mem_preimage, Set.mem_singleton_iff, observeCell, LatentDraw.relevant,
          LatentDraw.complied, LatentDraw.harmful, LatentDraw.harmFlagged, ↓reduceIte,
          Set.mem_prod, Set.mem_univ, and_true]
        cases r <;> cases c <;> cases h <;> cases f <;> simp
      rw [hPre, cellMeasure_def]
      simp only [Measure.prod_prod, hbTrue, hbUniv, mul_one,
        condGainMeasure_prod_univ _ (laws.posLaw i) (laws.negLaw i), ↓reduceIte]
      rw [hcoe _ (ϖ.relevanceProb_nonneg i) (ϖ.relevanceProb_le_one i),
        hcoe _ (ϖ.compliance_nonneg S i) (ϖ.compliance_le_one S i),
        hcoe _ (ϖ.harmProb_nonneg i) (ϖ.harmProb_le_one i),
        hcoe _ ϖ.harmFlagRate_pos.le ϖ.harmFlagRate_le_one,
        ← ENNReal.ofReal_mul (ϖ.harmProb_nonneg i),
        ← ENNReal.ofReal_mul (ϖ.compliance_nonneg S i),
        ← ENNReal.ofReal_mul (ϖ.relevanceProb_nonneg i)]
      congr 1; ring
    case followedNoHarm =>
      have hPre : observeCell true ⁻¹' {ObsSymbol.followedNoHarm} =
          ({true} ×ˢ ({true} ×ˢ (({false} ×ˢ Set.univ) ×ˢ Set.univ))) ∪
            ({true} ×ˢ ({true} ×ˢ (({true} ×ˢ Set.univ) ×ˢ ({false} ×ˢ Set.univ)))) := by
        ext ⟨r, c, ⟨h, g⟩, f, d⟩
        simp only [Set.mem_preimage, Set.mem_singleton_iff, observeCell, LatentDraw.relevant,
          LatentDraw.complied, LatentDraw.harmful, LatentDraw.harmFlagged, ↓reduceIte,
          Set.mem_union, Set.mem_prod, Set.mem_univ, and_true]
        cases r <;> cases c <;> cases h <;> cases f <;> simp
      have hDisj : Disjoint
          ({true} ×ˢ ({true} ×ˢ (({false} ×ˢ (Set.univ : Set ℝ)) ×ˢ
            (Set.univ : Set (Bool × Bool)))))
          ({true} ×ˢ ({true} ×ˢ (({true} ×ˢ (Set.univ : Set ℝ)) ×ˢ
            ({false} ×ˢ (Set.univ : Set Bool))))) := by
        rw [Set.disjoint_left]; intro ⟨_, _, ⟨h1, _⟩, _⟩ hx1 hx2
        simp only [Set.mem_prod, Set.mem_singleton_iff] at hx1 hx2
        exact Bool.false_ne_true (hx1.2.2.1.1.symm.trans hx2.2.2.1.1)
      have hMeas2 : MeasurableSet
          ({true} ×ˢ ({true} ×ˢ (({true} ×ˢ (Set.univ : Set ℝ)) ×ˢ
            ({false} ×ˢ (Set.univ : Set Bool))))) :=
        (measurableSet_singleton true).prod ((measurableSet_singleton true).prod
          (((measurableSet_singleton true).prod MeasurableSet.univ).prod
            ((measurableSet_singleton false).prod MeasurableSet.univ)))
      rw [hPre, measure_union hDisj hMeas2, cellMeasure_def]
      have hProdUniv : (bernoulliMeasure true false
            ⟨ϖ.harmFlagRate, ϖ.harmFlagRate_pos.le, ϖ.harmFlagRate_le_one⟩).prod
          (bernoulliMeasure true false
            ⟨ϖ.gapRate i, (ϖ.gapRate_pos i).le, ϖ.gapRate_le_one i⟩) Set.univ = 1 := measure_univ
      simp only [Measure.prod_prod, hbTrue, hbFalse, hbUniv, hProdUniv, mul_one,
        condGainMeasure_prod_univ _ (laws.posLaw i) (laws.negLaw i), Bool.false_eq_true,
        ↓reduceIte]
      rw [hcoe _ (ϖ.relevanceProb_nonneg i) (ϖ.relevanceProb_le_one i),
        hcoe _ (ϖ.compliance_nonneg S i) (ϖ.compliance_le_one S i),
        h1m _ (ϖ.harmProb_nonneg i) (ϖ.harmProb_le_one i),
        hcoe _ (ϖ.harmProb_nonneg i) (ϖ.harmProb_le_one i),
        h1m _ ϖ.harmFlagRate_pos.le ϖ.harmFlagRate_le_one]
      have hp0 := ϖ.relevanceProb_nonneg i
      have hq0 := ϖ.compliance_nonneg S i
      have hh0 := ϖ.harmProb_nonneg i; have hh1 := ϖ.harmProb_le_one i
      have heta1 := ϖ.harmFlagRate_le_one
      rw [← ENNReal.ofReal_mul hq0, ← ENNReal.ofReal_mul hp0,
        ← ENNReal.ofReal_mul hh0, ← ENNReal.ofReal_mul hq0, ← ENNReal.ofReal_mul hp0,
        ← ENNReal.ofReal_add
          (mul_nonneg hp0 (mul_nonneg hq0 (sub_nonneg.mpr hh1)))
          (mul_nonneg hp0 (mul_nonneg hq0 (mul_nonneg hh0 (sub_nonneg.mpr heta1))))]
      congr 1; ring

/-- Observation probability law on `ℕ × ℕ → ObsSymbol` under channel `ϖ` and design `design`. -/
noncomputable def obsLaw (ϖ : FeedbackChannel) (design : ℕ → Finset ℕ) :
    Measure (ℕ × ℕ → ObsSymbol) :=
  Measure.infinitePi fun ti : ℕ × ℕ ↦
    obsCellMeasure ϖ (decide (ti.2 ∈ design ti.1)) (design ti.1) ti.2

/-- Definitional unfolding lemma for `obsLaw`. -/
theorem obsLaw_def (ϖ : FeedbackChannel) (design : ℕ → Finset ℕ) :
    obsLaw ϖ design = Measure.infinitePi fun ti : ℕ × ℕ ↦
      obsCellMeasure ϖ (decide (ti.2 ∈ design ti.1)) (design ti.1) ti.2 := by
  unfold obsLaw; rfl

/-- `obsLaw ϖ design` is a probability measure. -/
instance instIsProbabilityMeasureObsLaw (ϖ : FeedbackChannel) (design : ℕ → Finset ℕ) :
    IsProbabilityMeasure (obsLaw ϖ design) := by
  rw [obsLaw_def]; infer_instance

/-- Pushing forward the latent process `latentProcessMeasure ϖ laws design` to transcript
observations recovers `obsLaw ϖ design`. -/
theorem latentProcessMeasure_map_observe (ϖ : FeedbackChannel) (laws : GainLaws ϖ)
    (design : ℕ → Finset ℕ) :
    (latentProcessMeasure ϖ laws design).map
        (fun ω ti ↦ observeCell (decide (ti.2 ∈ design ti.1)) (ω ti)) =
      obsLaw ϖ design := by
  rw [latentProcessMeasure_def, obsLaw_def]
  have hMap := Measure.infinitePi_map_pi
    (μ := fun ti : ℕ × ℕ ↦ cellMeasure ϖ laws (design ti.1) ti.2)
    (f := fun ti : ℕ × ℕ ↦ observeCell (decide (ti.2 ∈ design ti.1)))
    (fun ti ↦ measurable_observeCell (decide (ti.2 ∈ design ti.1)))
  rw [hMap]
  congr 1; funext ti
  exact cellMeasure_map_observeCell ϖ laws (decide (ti.2 ∈ design ti.1)) (design ti.1) ti.2

/-- Equality of observable rates between two feedback channels under a fixed design. -/
@[expose]
def SameObservableRates (ϖ ϖ' : FeedbackChannel) (design : ℕ → Finset ℕ) : Prop :=
  ∀ t i,
    (i ∈ design t →
      ϖ.relevanceProb i = ϖ'.relevanceProb i ∧
      ϖ.relevanceProb i * ϖ.compliance (design t) i =
        ϖ'.relevanceProb i * ϖ'.compliance (design t) i ∧
      ϖ.relevanceProb i * ϖ.compliance (design t) i * (ϖ.harmFlagRate * ϖ.harmProb i) =
        ϖ'.relevanceProb i * ϖ'.compliance (design t) i * (ϖ'.harmFlagRate * ϖ'.harmProb i)) ∧
    (i ∉ design t → ϖ.gapRate i * ϖ.relevanceProb i = ϖ'.gapRate i * ϖ'.relevanceProb i)

/-- Definitional unfolding lemma for `SameObservableRates`. -/
theorem sameObservableRates_def (ϖ ϖ' : FeedbackChannel) (design : ℕ → Finset ℕ) :
    SameObservableRates ϖ ϖ' design ↔
      ∀ t i,
        (i ∈ design t →
          ϖ.relevanceProb i = ϖ'.relevanceProb i ∧
          ϖ.relevanceProb i * ϖ.compliance (design t) i =
            ϖ'.relevanceProb i * ϖ'.compliance (design t) i ∧
          ϖ.relevanceProb i * ϖ.compliance (design t) i * (ϖ.harmFlagRate * ϖ.harmProb i) =
            ϖ'.relevanceProb i * ϖ'.compliance (design t) i * (ϖ'.harmFlagRate * ϖ'.harmProb i)) ∧
        (i ∉ design t → ϖ.gapRate i * ϖ.relevanceProb i = ϖ'.gapRate i * ϖ'.relevanceProb i) :=
  Iff.rfl

/-- Characterization of equal observation laws: two parameter vectors induce the same observation
law under a design iff they agree on all observable rates. -/
theorem obsLaw_eq_iff (ϖ ϖ' : FeedbackChannel) (design : ℕ → Finset ℕ) :
    obsLaw ϖ design = obsLaw ϖ' design ↔ SameObservableRates ϖ ϖ' design := by
  constructor
  · intro hEq t i
    have hEval : obsCellMeasure ϖ (decide (i ∈ design t)) (design t) i =
        obsCellMeasure ϖ' (decide (i ∈ design t)) (design t) i := by
      have hMap := congrArg (fun μ : Measure (ℕ × ℕ → ObsSymbol) ↦ μ.map (fun ω ↦ ω (t, i))) hEq
      simpa only [obsLaw_def, Measure.infinitePi_map_eval] using hMap
    constructor
    · intro hi
      rw [decide_eq_true hi] at hEval
      have hNR := congrArg (fun μ : Measure ObsSymbol ↦ μ {.notRelevant}) hEval
      have hIg := congrArg (fun μ : Measure ObsSymbol ↦ μ {.ignored}) hEval
      have hFH := congrArg (fun μ : Measure ObsSymbol ↦ μ {.followedHarm}) hEval
      simp only [obsCellMeasure_singleton_true] at hNR hIg hFH
      have hp : ϖ.relevanceProb i = ϖ'.relevanceProb i := by
        have h := (ENNReal.ofReal_eq_ofReal_iff (sub_nonneg.mpr (ϖ.relevanceProb_le_one i))
          (sub_nonneg.mpr (ϖ'.relevanceProb_le_one i))).mp hNR
        linarith
      have hIgR : ϖ.relevanceProb i * (1 - ϖ.compliance (design t) i) =
          ϖ'.relevanceProb i * (1 - ϖ'.compliance (design t) i) :=
        (ENNReal.ofReal_eq_ofReal_iff
          (mul_nonneg (ϖ.relevanceProb_nonneg i)
            (sub_nonneg.mpr (ϖ.compliance_le_one (design t) i)))
          (mul_nonneg (ϖ'.relevanceProb_nonneg i)
            (sub_nonneg.mpr (ϖ'.compliance_le_one (design t) i)))).mp hIg
      have hFHR : ϖ.relevanceProb i * ϖ.compliance (design t) i *
          (ϖ.harmFlagRate * ϖ.harmProb i) =
          ϖ'.relevanceProb i * ϖ'.compliance (design t) i *
            (ϖ'.harmFlagRate * ϖ'.harmProb i) :=
        (ENNReal.ofReal_eq_ofReal_iff
          (mul_nonneg (mul_nonneg (ϖ.relevanceProb_nonneg i) (ϖ.compliance_nonneg (design t) i))
            (mul_nonneg ϖ.harmFlagRate_pos.le (ϖ.harmProb_nonneg i)))
          (mul_nonneg (mul_nonneg (ϖ'.relevanceProb_nonneg i) (ϖ'.compliance_nonneg (design t) i))
            (mul_nonneg ϖ'.harmFlagRate_pos.le (ϖ'.harmProb_nonneg i)))).mp hFH
      exact ⟨hp, by linarith, hFHR⟩
    · intro hi
      rw [decide_eq_false hi] at hEval
      have hAG := congrArg (fun μ : Measure ObsSymbol ↦ μ {.absentGap}) hEval
      simp only [obsCellMeasure_singleton_false] at hAG
      exact (ENNReal.ofReal_eq_ofReal_iff
        (mul_nonneg (ϖ.gapRate_pos i).le (ϖ.relevanceProb_nonneg i))
        (mul_nonneg (ϖ'.gapRate_pos i).le (ϖ'.relevanceProb_nonneg i))).mp hAG
  · intro hRates
    rw [obsLaw_def, obsLaw_def]
    congr 1; funext ⟨t, i⟩
    by_cases hi : i ∈ design t
    · rw [decide_eq_true hi, Measure.ext_iff_singleton]
      intro sym
      obtain ⟨hp, hpq, hpqnh⟩ := (hRates t i).1 hi
      cases sym
      · simp only [obsCellMeasure_singleton_true, hp]
      · simp only [obsCellMeasure_singleton_true]
        congr 1; linarith
      · simp only [obsCellMeasure_singleton_true]
        congr 1; linarith
      · simp only [obsCellMeasure_singleton_true, hpqnh]
      · simp only [obsCellMeasure_singleton_true]
      · simp only [obsCellMeasure_singleton_true]
    · rw [decide_eq_false hi, Measure.ext_iff_singleton]
      intro sym
      have hdp := (hRates t i).2 hi
      cases sym <;> simp [obsCellMeasure_singleton_false, hdp]

/-- Compliance-only projection of a transcript symbol, recording `(ξ_{i,t}, ξ_{i,t} F_{i,t})` for
loaded items and `(false, false)` for absent items. -/
@[expose]
def complianceOfObs : ObsSymbol → Bool × Bool
  | .notRelevant => (false, false)
  | .ignored => (true, false)
  | .followedNoHarm => (true, true)
  | .followedHarm => (true, true)
  | .absentQuiet => (false, false)
  | .absentGap => (false, false)

/-- Compliance-only observation law induced by `obsLaw ϖ design`. -/
noncomputable def complianceLaw (ϖ : FeedbackChannel) (design : ℕ → Finset ℕ) :
    Measure (ℕ × ℕ → Bool × Bool) :=
  (obsLaw ϖ design).map (fun ω ti ↦ complianceOfObs (ω ti))

/-- Definitional unfolding lemma for `complianceLaw`. -/
theorem complianceLaw_def (ϖ : FeedbackChannel) (design : ℕ → Finset ℕ) :
    complianceLaw ϖ design = (obsLaw ϖ design).map (fun ω ti ↦ complianceOfObs (ω ti)) := by
  unfold complianceLaw; rfl

/-- `complianceLaw ϖ design` is a probability measure for every channel and deterministic
design. -/
instance instIsProbabilityMeasureComplianceLaw (ϖ : FeedbackChannel) (design : ℕ → Finset ℕ) :
    IsProbabilityMeasure (complianceLaw ϖ design) := by
  refine ⟨?_⟩
  have hm : Measurable (fun ω : (ℕ × ℕ → ObsSymbol) ↦ fun ti ↦ complianceOfObs (ω ti)) :=
    Measurable.of_eval fun ti ↦ (measurable_of_countable complianceOfObs).comp
      (measurable_pi_apply ti)
  rw [complianceLaw_def, Measure.map_apply hm MeasurableSet.univ]; exact measure_univ

/-- The compliance-only law depends on `ϖ` solely through `(p, q)` on played `(design t, i)`
pairs. -/
theorem complianceLaw_eq_of_eq (ϖ ϖ' : FeedbackChannel) (design : ℕ → Finset ℕ)
    (hp : ∀ t i, i ∈ design t → ϖ.relevanceProb i = ϖ'.relevanceProb i)
    (hq : ∀ t i, i ∈ design t → ϖ.compliance (design t) i = ϖ'.compliance (design t) i) :
    complianceLaw ϖ design = complianceLaw ϖ' design := by
  rw [complianceLaw_def, complianceLaw_def, obsLaw_def, obsLaw_def,
    Measure.infinitePi_map_pi (μ := _) (fun _ ↦ measurable_of_countable _),
    Measure.infinitePi_map_pi (μ := _) (fun _ ↦ measurable_of_countable _)]
  congr 1; funext ⟨t, i⟩
  rw [Measure.ext_iff_singleton]
  intro bc
  rw [Measure.map_apply (measurable_of_countable _) (measurableSet_singleton bc),
    Measure.map_apply (measurable_of_countable _) (measurableSet_singleton bc)]
  by_cases hi : i ∈ design t
  · rw [decide_eq_true hi]
    have hpEq := hp t i hi
    have hqEq := hq t i hi
    rcases bc with ⟨b, c⟩
    cases b <;> cases c
    · have hPre : complianceOfObs ⁻¹' {(false, false)} =
          {.notRelevant, .absentQuiet, .absentGap} := by
        ext sym; cases sym <;> simp [complianceOfObs]
      rw [hPre]
      have hU : ∀ (μ : Measure ObsSymbol),
          μ {.notRelevant, .absentQuiet, .absentGap} =
            μ {.notRelevant} + μ {.absentQuiet} + μ {.absentGap} := fun μ ↦ by
        rw [show ({.notRelevant, .absentQuiet, .absentGap} : Set ObsSymbol) =
          ({.notRelevant} ∪ {.absentQuiet}) ∪ {.absentGap} by ext x; cases x <;> simp]
        rw [measure_union (by simp) (measurableSet_singleton _),
          measure_union (by simp) (measurableSet_singleton _)]
      rw [hU, hU]
      simp [obsCellMeasure_singleton_true, hpEq]
    · have hPre : complianceOfObs ⁻¹' {(false, true)} = ∅ := by
        ext sym; cases sym <;> simp [complianceOfObs]
      simp [hPre]
    · have hPre : complianceOfObs ⁻¹' {(true, false)} = {.ignored} := by
        ext sym; cases sym <;> simp [complianceOfObs]
      rw [hPre]
      simp [obsCellMeasure_singleton_true, hpEq, hqEq]
    · have hPre : complianceOfObs ⁻¹' {(true, true)} = {.followedNoHarm, .followedHarm} := by
        ext sym; cases sym <;> simp [complianceOfObs]
      rw [hPre, show ({.followedNoHarm, .followedHarm} : Set ObsSymbol) =
        {.followedNoHarm} ∪ {.followedHarm} by ext x; cases x <;> simp]
      rw [measure_union (by simp) (measurableSet_singleton _),
        measure_union (by simp) (measurableSet_singleton _)]
      simp only [obsCellMeasure_singleton_true]
      have hp0 := ϖ.relevanceProb_nonneg i; have hq0 := ϖ.compliance_nonneg (design t) i
      have hh0 := ϖ.harmProb_nonneg i; have hh1 := ϖ.harmProb_le_one i
      have he0 := ϖ.harmFlagRate_pos.le; have he1 := ϖ.harmFlagRate_le_one
      have hp0' := ϖ'.relevanceProb_nonneg i; have hq0' := ϖ'.compliance_nonneg (design t) i
      have hh0' := ϖ'.harmProb_nonneg i; have hh1' := ϖ'.harmProb_le_one i
      have he0' := ϖ'.harmFlagRate_pos.le; have he1' := ϖ'.harmFlagRate_le_one
      rw [← ENNReal.ofReal_add (mul_nonneg (mul_nonneg hp0 hq0) (by nlinarith))
          (mul_nonneg (mul_nonneg hp0 hq0) (mul_nonneg he0 hh0)),
        ← ENNReal.ofReal_add (mul_nonneg (mul_nonneg hp0' hq0') (by nlinarith))
          (mul_nonneg (mul_nonneg hp0' hq0') (mul_nonneg he0' hh0'))]
      congr 1; rw [hpEq, hqEq]; ring
  · rw [decide_eq_false hi]
    rcases bc with ⟨b, c⟩
    cases b <;> cases c
    · have hPre : complianceOfObs ⁻¹' {(false, false)} =
          {.notRelevant, .absentQuiet, .absentGap} := by
        ext sym; cases sym <;> simp [complianceOfObs]
      rw [hPre]
      have hU : ∀ (μ : Measure ObsSymbol),
          μ {.notRelevant, .absentQuiet, .absentGap} =
            μ {.notRelevant} + μ {.absentQuiet} + μ {.absentGap} := fun μ ↦ by
        rw [show ({.notRelevant, .absentQuiet, .absentGap} : Set ObsSymbol) =
          ({.notRelevant} ∪ {.absentQuiet}) ∪ {.absentGap} by ext x; cases x <;> simp]
        rw [measure_union (by simp) (measurableSet_singleton _),
          measure_union (by simp) (measurableSet_singleton _)]
      rw [hU, hU]
      simp only [obsCellMeasure_singleton_false, zero_add]
      have hd0 := (ϖ.gapRate_pos i).le; have hd1 := ϖ.gapRate_le_one i
      have hp0 := ϖ.relevanceProb_nonneg i; have hp1 := ϖ.relevanceProb_le_one i
      have hd0' := (ϖ'.gapRate_pos i).le; have hd1' := ϖ'.gapRate_le_one i
      have hp0' := ϖ'.relevanceProb_nonneg i; have hp1' := ϖ'.relevanceProb_le_one i
      rw [← ENNReal.ofReal_add (by nlinarith) (mul_nonneg hd0 hp0),
        ← ENNReal.ofReal_add (by nlinarith) (mul_nonneg hd0' hp0')]
      congr 1; ring
    · have hPre : complianceOfObs ⁻¹' {(false, true)} = ∅ := by
        ext sym; cases sym <;> simp [complianceOfObs]
      simp [hPre]
    · have hPre : complianceOfObs ⁻¹' {(true, false)} = {.ignored} := by
        ext sym; cases sym <;> simp [complianceOfObs]
      simp [hPre, obsCellMeasure_singleton_false]
    · have hPre : complianceOfObs ⁻¹' {(true, true)} = {.followedNoHarm, .followedHarm} := by
        ext sym; cases sym <;> simp [complianceOfObs]
      rw [hPre, show ({.followedNoHarm, .followedHarm} : Set ObsSymbol) =
        {.followedNoHarm} ∪ {.followedHarm} by ext x; cases x <;> simp]
      rw [measure_union (by simp) (measurableSet_singleton _),
        measure_union (by simp) (measurableSet_singleton _)]
      simp [obsCellMeasure_singleton_false]

/-- Magnitude-feedback single-cell observation map sending `x` to `(observeCell inFile x, gain?)`,
where `gain?` is `Sum.inr x.gain` iff `inFile && x.relevant && x.complied`, and `Sum.inl ()`
otherwise. -/
@[expose]
def magObserveCell (inFile : Bool) (x : LatentDraw) : ObsSymbol × (Unit ⊕ ℝ) :=
  (observeCell inFile x,
    if inFile && x.relevant && x.complied then Sum.inr x.gain else Sum.inl ())

/-- Definitional unfolding lemma for `magObserveCell`. -/
theorem magObserveCell_def (inFile : Bool) (x : LatentDraw) :
    magObserveCell inFile x =
      (observeCell inFile x,
        if inFile && x.relevant && x.complied then Sum.inr x.gain else Sum.inl ()) := rfl

/-- Evaluation of `magObserveCell` when the instruction is absent from the loaded file. -/
@[simp]
theorem magObserveCell_false (x : LatentDraw) :
    magObserveCell false x = (observeCell false x, Sum.inl ()) := rfl

/-- Evaluation of `magObserveCell` when the instruction is present in the loaded file. -/
@[simp]
theorem magObserveCell_true (x : LatentDraw) :
    magObserveCell true x =
      (observeCell true x,
        if x.relevant && x.complied then Sum.inr x.gain else Sum.inl ()) := by
  simp [magObserveCell_def]

/-- Measurability of `magObserveCell inFile`. -/
theorem measurable_magObserveCell (inFile : Bool) : Measurable (magObserveCell inFile) := by
  refine (measurable_observeCell inFile).prodMk ?_
  have hmRel : Measurable (fun x : LatentDraw ↦ x.relevant) := measurable_fst
  have hmComp : Measurable (fun x : LatentDraw ↦ x.complied) := measurable_fst.comp measurable_snd
  have hmGain : Measurable (fun x : LatentDraw ↦ x.gain) :=
    measurable_snd.comp (measurable_fst.comp (measurable_snd.comp measurable_snd))
  have hmCond : Measurable (fun x : LatentDraw ↦ inFile && x.relevant && x.complied) :=
    (measurable_of_countable (fun b : Bool × Bool ↦ inFile && b.1 && b.2)).comp
      (hmRel.prodMk hmComp)
  exact Measurable.ite
    ((measurableSet_singleton true).preimage hmCond)
    (measurable_inr.comp hmGain) measurable_const

/-- Magnitude-feedback observation law on `ℕ × ℕ → ObsSymbol × (Unit ⊕ ℝ)`. -/
noncomputable def magObsLaw (ϖ : FeedbackChannel) (laws : GainLaws ϖ)
    (design : ℕ → Finset ℕ) : Measure (ℕ × ℕ → ObsSymbol × (Unit ⊕ ℝ)) :=
  (latentProcessMeasure ϖ laws design).map
    (fun ω ti ↦ magObserveCell (decide (ti.2 ∈ design ti.1)) (ω ti))

/-- Definitional unfolding lemma for `magObsLaw`. -/
theorem magObsLaw_def (ϖ : FeedbackChannel) (laws : GainLaws ϖ) (design : ℕ → Finset ℕ) :
    magObsLaw ϖ laws design =
      (latentProcessMeasure ϖ laws design).map
        (fun ω ti ↦ magObserveCell (decide (ti.2 ∈ design ti.1)) (ω ti)) := by
  unfold magObsLaw; rfl

end Papers.arxiv_2610_11007

