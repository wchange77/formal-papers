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

public import Mathlib.Data.Nat.Nth
public import Papers.arxiv_2610_11007.Policy
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Moments.SubGaussian

/-!
# Value-Blind Compliance Deletion and Necessity of Magnitude Feedback

Formalizes the value-blindness of compliance-only deletion policies, the two-item shared-dilution
counterexample, the exact independent Bernoulli law and Hoeffding concentration of empirical
compliance over the first $n$ relevant sessions, the failure of argmax and threshold compliance
deletion rules, harm-triggered deletion in the typed harmful regime, and the minimax necessity of
magnitude feedback across adaptive curation policies from Section 4.2 and Appendix C.3 of Zexuan
Liu, Yuning Yang, and Tiancheng Zhao, *Curating Always-Loaded Context for LLM Agents: A Capacitated
Assortment Model with Censored Feedback* (`arXiv:2610.11007v1`), under standard Lean axioms.

## Main declarations

- `complianceLaw_const_eq_of_eq_on`, `compliancePolicy_map_eq_of_eq_on`,
  `isProbabilityMeasure_map_compliancePolicy`: decision-law invariance of compliance-only deletion
  policies across parameter vectors sharing $(p, q)$ on a fixed loaded file $S$.
- `blindDeletionModel`, `blindDeletionChannel`, `blindHelpfulChannel`, `blindHarmfulChannel`:
  concrete shared-dilution models and censored feedback channels for $S = \{1, 2\}$ with exact
  compliance and net-value evaluations at $r_2 = 1/20$ and $r_2 = -1/20$.
- `relevantSessionTime`, `relevantComplianceVec`, `empiricalComplianceFirstN`,
  `ae_infinite_relevantSessions`, `complianceLaw_map_relevantComplianceVec`,
  `measureReal_empiricalComplianceFirstN_ge_le`, `measureReal_empiricalComplianceFirstN_le_le`:
  stopping times of relevant sessions, almost-sure infinitude of relevant sessions, exact i.i.d.
  $\mathrm{Bern}(q_i(S))$ pushforward law of the first $n$ relevant compliance draws, and upper and
  lower Hoeffding tail bounds $e^{-2 n \varepsilon^2}$.
- `deleteMostIgnoredPolicy`, `thresholdDeletionPolicy`, `harmFlagPolicy`: argmax non-compliance
  deletion, threshold non-compliance deletion, and first-harm-flag deletion policies together with
  their finite-sample probability bounds and $n \to \infty$ limits.
- `isFeasibleFile_pool_one_iff`, `magnitudeTypedChannel`, `max_policyRegret_ge_of_margin_pair`,
  `exists_same_obsLaw_max_policyRegret_ge`: characterization of one-item feasible files and the
  minimax regret lower bound $\max(\mathrm{Reg}_T(\varpi), \mathrm{Reg}_T(\varpi')) \ge
  T \min(\Delta, \Delta') / 2$ across all randomized adaptive policies under censored feedback.

## Source correspondence

- Value-blindness of compliance-based deletion: Section 4.2 (`\label{sec:deletion}`,
  `\label{prop:blind}`) and Appendix C.3 (`\label{app:deletion}`, proof of `\label{prop:blind}`).
- Necessity of magnitude feedback for adaptive curation: Appendix C.3 (`\label{app:deletion}`,
  `\label{prop:magnitude}`).

## Formalization notes

In the proof of `\label{prop:blind}` (`main.tex`, lines 1410 and 1430), the singleton net values
$R(\{2\}) = \pm 0.05 \cdot 0.5 \cdot (8/9) - 0.001$ are written to three decimal places as $0.021$
and $-0.023$; their exact rational values are $191/9000 \approx 0.02122$ and
$-209/9000 \approx -0.02322$. All stated comparisons ($R(\{1\}) = 249/1000 > R(\{2\})$ and
$-209/9000 < 0 = R(\emptyset)$) hold strictly and are formalized with exact rational values.
-/

public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal Topology unitInterval

namespace Papers.arxiv_2610_11007

/-! ### Decision-Law Invariance of Compliance-Only Deletion Policies -/

/-- Any measurable compliance-only policy induces a probability measure on its decision space. -/
theorem isProbabilityMeasure_map_compliancePolicy {α : Type*} [MeasurableSpace α]
    (ϖ : FeedbackChannel) (design : ℕ → Finset ℕ)
    {policy : (ℕ × ℕ → Bool × Bool) → α} (hPolicy : Measurable policy) :
    IsProbabilityMeasure ((complianceLaw ϖ design).map policy) :=
  ⟨by rw [Measure.map_apply hPolicy MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩

/-- Under a constant session design always loading file `S`, the compliance-only observation law
depends solely on the relevance probabilities and compliances of instructions in `S`. -/
theorem complianceLaw_const_eq_of_eq_on (ϖ ϖ' : FeedbackChannel) (S : Finset ℕ)
    (hp : ∀ i ∈ S, ϖ.relevanceProb i = ϖ'.relevanceProb i)
    (hq : ∀ i ∈ S, ϖ.compliance S i = ϖ'.compliance S i) :
    complianceLaw ϖ (fun _ ↦ S) = complianceLaw ϖ' (fun _ ↦ S) :=
  complianceLaw_eq_of_eq ϖ ϖ' (fun _ ↦ S) (fun _ i hi ↦ hp i hi) (fun _ i hi ↦ hq i hi)

/-- Any decision rule using only compliance data under a fixed loaded file `S` induces the exact
same decision law under all parameter vectors agreeing on `(p, q)` on `S`. -/
theorem compliancePolicy_map_eq_of_eq_on {α : Type*} [MeasurableSpace α]
    (ϖ ϖ' : FeedbackChannel) (S : Finset ℕ) (policy : (ℕ × ℕ → Bool × Bool) → α)
    (hp : ∀ i ∈ S, ϖ.relevanceProb i = ϖ'.relevanceProb i)
    (hq : ∀ i ∈ S, ϖ.compliance S i = ϖ'.compliance S i) :
    (complianceLaw ϖ (fun _ ↦ S)).map policy = (complianceLaw ϖ' (fun _ ↦ S)).map policy := by
  rw [complianceLaw_const_eq_of_eq_on ϖ ϖ' S hp hq]

/-! ### Two-Item Shared-Dilution Instance and Exact Net Values -/

/-- Shared-dilution assortment model for the two-item deletion instance on $S = \{1, 2\}$, with
token costs $c_i = 1$, setup price $\kappa = 1/1000$, relevance probabilities $p_i = 1/2$, gains
$r_1 = 1$ and $r_2$ arbitrary ($r_i = 1$ for $i \ne 2$), intrinsic compliances and loads
$\theta_1 = a_1 = 1$, $\theta_2 = a_2 = 8$, and dilution curve $g(x) = 1 / (1 + x)$. -/
noncomputable def blindDeletionModel (r2 : ℝ) : SharedDilutionModel where
  tokenCost := fun _ ↦ 1
  cMin := 1
  relevanceProb := fun _ ↦ 1 / 2
  conditionalGain := fun i ↦ if i = 2 then r2 else 1
  tokenPrice := 1 / 1000
  intrinsicCompliance := fun i ↦ if i = 2 then 8 else 1
  attentionLoad := fun i ↦ if i = 2 then 8 else 1
  dilutionCurve := fun x ↦ 1 / (1 + x)
  cMin_pos := by norm_num
  cMin_le := fun _ ↦ le_rfl
  relevanceProb_nonneg := fun _ ↦ by norm_num
  relevanceProb_le_one := fun _ ↦ by norm_num
  tokenPrice_pos := by norm_num
  bddAbove_itemValue := by
    refine ⟨max 1 r2, ?_⟩
    rintro _ ⟨i, rfl⟩
    dsimp; split_ifs
    · linarith [le_max_right (1 : ℝ) r2, le_max_left (1 : ℝ) r2]
    · exact le_trans (by norm_num : (1 / 2 : ℝ) * 1 ≤ 1) (le_max_left 1 r2)
  intrinsicCompliance_pos := fun _ ↦ by split_ifs <;> norm_num
  attentionLoad_pos := fun _ ↦ by split_ifs <;> norm_num
  dilutionCurve_pos := fun x hx ↦ by positivity
  dilutionCurve_le_one := fun x hx ↦ div_le_one_of_le₀ (by linarith) (by positivity)
  dilutionCurve_antitone := fun x hx _ _ hxy ↦ by
    have hx0 : 0 ≤ x := hx
    exact one_div_le_one_div_of_le (by linarith) (by linarith)
  dilutionCurve_zero := by norm_num
  singleton_compliance_lt_one := fun _ ↦ by split_ifs <;> norm_num

/-- Censored feedback channel realizing `blindDeletionModel ((1 - h2) * r2Pos - h2 * r2Neg)` with
helpful instruction $1$ ($h_1 = 0, r_1^+ = 1$) and configurable harm probability $h_2$, gains
$(r_2^+, r_2^-)$, and harm-flag rate $\eta$. -/
noncomputable def blindDeletionChannel (h2 r2Pos r2Neg η : ℝ)
    (hh20 : 0 ≤ h2) (hh21 : h2 ≤ 1) (hr2Pos : 0 ≤ r2Pos) (hr2Neg : 0 ≤ r2Neg)
    (hη0 : 0 < η) (hη1 : η ≤ 1) : FeedbackChannel :=
  FeedbackChannel.ofSharedDilutionModel
    (blindDeletionModel ((1 - h2) * r2Pos - h2 * r2Neg))
    (fun i ↦ if i = 2 then h2 else 0) (fun i ↦ if i = 2 then r2Pos else 1)
    (fun i ↦ if i = 2 then r2Neg else 1)
    (fun _ ↦ by split_ifs <;> linarith) (fun _ ↦ by split_ifs <;> linarith)
    (fun _ ↦ by split_ifs <;> linarith) (fun _ ↦ by split_ifs <;> linarith)
    η hη0 hη1 (fun _ ↦ 1) (fun _ ↦ zero_lt_one) (fun _ ↦ le_rfl)

/-- Typed low-value helpful channel instance ($h_2 = 0, r_2^+ = 1/20, r_2 = 1/20$). -/
noncomputable def blindHelpfulChannel (η : ℝ) (hη0 : 0 < η) (hη1 : η ≤ 1) : FeedbackChannel :=
  blindDeletionChannel 0 (1 / 20) 1 η le_rfl zero_le_one (by norm_num) zero_le_one hη0 hη1

/-- Typed harmful channel instance ($h_1 = 0, h_2 = 1, r_2^- = 1/20, r_2 = -1/20$). -/
noncomputable def blindHarmfulChannel (η : ℝ) (hη0 : 0 < η) (hη1 : η ≤ 1) : FeedbackChannel :=
  blindDeletionChannel 1 1 (1 / 20) η zero_le_one le_rfl zero_le_one (by norm_num) hη0 hη1

private lemma blindDeletionChannel_relevanceProb (h2 r2Pos r2Neg η : ℝ)
    (hh20 : 0 ≤ h2) (hh21 : h2 ≤ 1) (hr2Pos : 0 ≤ r2Pos) (hr2Neg : 0 ≤ r2Neg)
    (hη0 : 0 < η) (hη1 : η ≤ 1) (i : ℕ) :
    (blindDeletionChannel h2 r2Pos r2Neg η hh20 hh21 hr2Pos hr2Neg hη0 hη1).relevanceProb i =
      1 / 2 := by
  unfold blindDeletionChannel; rfl

private lemma blindDeletionChannel_compliance (h2 r2Pos r2Neg η : ℝ)
    (hh20 : 0 ≤ h2) (hh21 : h2 ≤ 1) (hr2Pos : 0 ≤ r2Pos) (hr2Neg : 0 ≤ r2Neg)
    (hη0 : 0 < η) (hη1 : η ≤ 1) :
    (blindDeletionChannel h2 r2Pos r2Neg η hh20 hh21 hr2Pos hr2Neg hη0 hη1).compliance =
      (blindDeletionModel ((1 - h2) * r2Pos - h2 * r2Neg)).compliance := by
  unfold blindDeletionChannel; rfl

private lemma blindDeletionChannel_harmProb (h2 r2Pos r2Neg η : ℝ)
    (hh20 : 0 ≤ h2) (hh21 : h2 ≤ 1) (hr2Pos : 0 ≤ r2Pos) (hr2Neg : 0 ≤ r2Neg)
    (hη0 : 0 < η) (hη1 : η ≤ 1) (i : ℕ) :
    (blindDeletionChannel h2 r2Pos r2Neg η hh20 hh21 hr2Pos hr2Neg hη0 hη1).harmProb i =
      if i = 2 then h2 else 0 := by
  unfold blindDeletionChannel; rfl

private lemma blindDeletionChannel_gainPos (h2 r2Pos r2Neg η : ℝ)
    (hh20 : 0 ≤ h2) (hh21 : h2 ≤ 1) (hr2Pos : 0 ≤ r2Pos) (hr2Neg : 0 ≤ r2Neg)
    (hη0 : 0 < η) (hη1 : η ≤ 1) (i : ℕ) :
    (blindDeletionChannel h2 r2Pos r2Neg η hh20 hh21 hr2Pos hr2Neg hη0 hη1).gainPos i =
      if i = 2 then r2Pos else 1 := by
  unfold blindDeletionChannel; rfl

private lemma blindDeletionChannel_lossNeg (h2 r2Pos r2Neg η : ℝ)
    (hh20 : 0 ≤ h2) (hh21 : h2 ≤ 1) (hr2Pos : 0 ≤ r2Pos) (hr2Neg : 0 ≤ r2Neg)
    (hη0 : 0 < η) (hη1 : η ≤ 1) (i : ℕ) :
    (blindDeletionChannel h2 r2Pos r2Neg η hh20 hh21 hr2Pos hr2Neg hη0 hη1).lossNeg i =
      if i = 2 then r2Neg else 1 := by
  unfold blindDeletionChannel; rfl

private lemma blindDeletionChannel_harmFlagRate (h2 r2Pos r2Neg η : ℝ)
    (hh20 : 0 ≤ h2) (hh21 : h2 ≤ 1) (hr2Pos : 0 ≤ r2Pos) (hr2Neg : 0 ≤ r2Neg)
    (hη0 : 0 < η) (hη1 : η ≤ 1) :
    (blindDeletionChannel h2 r2Pos r2Neg η hh20 hh21 hr2Pos hr2Neg hη0 hη1).harmFlagRate = η := by
  unfold blindDeletionChannel; rfl

/-- `blindDeletionChannel` satisfies the shared-dilution realization predicate. -/
theorem blindDeletionChannel_hasSharedDilution (h2 r2Pos r2Neg η : ℝ)
    (hh20 : 0 ≤ h2) (hh21 : h2 ≤ 1) (hr2Pos : 0 ≤ r2Pos) (hr2Neg : 0 ≤ r2Neg)
    (hη0 : 0 < η) (hη1 : η ≤ 1) :
    let M := blindDeletionModel ((1 - h2) * r2Pos - h2 * r2Neg)
    (blindDeletionChannel h2 r2Pos r2Neg η hh20 hh21 hr2Pos hr2Neg hη0 hη1).HasSharedDilution
      M.intrinsicCompliance M.attentionLoad M.dilutionCurve := by
  unfold blindDeletionChannel
  exact FeedbackChannel.hasSharedDilution_ofSharedDilutionModel _ _ _ _ _ _ _ _ _ _ _ _ _ _

/-- Both `blindHelpfulChannel` and `blindHarmfulChannel` satisfy the typed-instruction condition. -/
theorem blindChannels_isTyped (η : ℝ) (hη0 : 0 < η) (hη1 : η ≤ 1) :
    (blindHelpfulChannel η hη0 hη1).IsTyped ∧ (blindHarmfulChannel η hη0 hη1).IsTyped := by
  unfold blindHelpfulChannel blindHarmfulChannel
  rw [FeedbackChannel.isTyped_def, FeedbackChannel.isTyped_def]
  constructor <;> intro i <;>
    rw [blindDeletionChannel_harmProb, blindDeletionChannel_gainPos,
      blindDeletionChannel_lossNeg] <;> split_ifs <;> norm_num

/-- Net values of `blindDeletionChannel` at unit costs and $\kappa = 1/1000$ agree with those of
`blindDeletionModel`. -/
theorem blindDeletionChannel_netValue_eq (h2 r2Pos r2Neg η : ℝ)
    (hh20 : 0 ≤ h2) (hh21 : h2 ≤ 1) (hr2Pos : 0 ≤ r2Pos) (hr2Neg : 0 ≤ r2Neg)
    (hη0 : 0 < η) (hη1 : η ≤ 1) (S : Finset ℕ) :
    (blindDeletionChannel h2 r2Pos r2Neg η hh20 hh21 hr2Pos hr2Neg hη0 hη1).netValue
        (fun _ ↦ 1) (1 / 1000) S =
      (blindDeletionModel ((1 - h2) * r2Pos - h2 * r2Neg)).toAssortmentModel.netValue S := by
  let ϖ := blindDeletionChannel h2 r2Pos r2Neg η hh20 hh21 hr2Pos hr2Neg hη0 hη1
  let M := blindDeletionModel ((1 - h2) * r2Pos - h2 * r2Neg)
  have hValEq : ϖ.itemValue = M.toAssortmentModel.itemValue := by
    funext i; dsimp [ϖ, M, blindDeletionChannel]
    refine FeedbackChannel.itemValue_ofSharedDilutionModel _ _ _ _ _ _ _ _ _ _ _ _ _ _
      (fun j ↦ ?_) i
    dsimp [blindDeletionModel]; split_ifs <;> ring
  change ϖ.netValue (fun _ ↦ 1) (1 / 1000) S = M.toAssortmentModel.netValue S
  rw [FeedbackChannel.netValue_def, AssortmentModel.netValue_def, hValEq,
    blindDeletionChannel_compliance]
  rfl

/-- Exact singleton and pair compliance rates of `blindDeletionModel`:
$q_1(\{1\}) = 1/2$, $q_2(\{2\}) = 8/9$, $q_1(\{1, 2\}) = 1/10$, and $q_2(\{1, 2\}) = 4/5$. -/
theorem blindDeletionModel_compliances (r2 : ℝ) :
    (blindDeletionModel r2).compliance {1} 1 = 1 / 2 ∧
    (blindDeletionModel r2).compliance {2} 2 = 8 / 9 ∧
    (blindDeletionModel r2).compliance {1, 2} 1 = 1 / 10 ∧
    (blindDeletionModel r2).compliance {1, 2} 2 = 4 / 5 := by
  have h12 : (1 : ℕ) ≠ 2 := by decide
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [SharedDilutionModel.singleton_compliance_eq]; norm_num [blindDeletionModel]
  · rw [SharedDilutionModel.singleton_compliance_eq]; norm_num [blindDeletionModel]
  · rw [SharedDilutionModel.compliance_of_mem _ (by simp), SharedDilutionModel.fileLoad_def,
      Finset.sum_pair h12]; norm_num [blindDeletionModel]
  · rw [SharedDilutionModel.compliance_of_mem _ (by simp), SharedDilutionModel.fileLoad_def,
      Finset.sum_pair h12]; norm_num [blindDeletionModel]

/-- Exact net values of `blindDeletionModel r2` on $\{1\}$, $\{2\}$, and $\{1, 2\}$. -/
theorem blindDeletionModel_netValues (r2 : ℝ) :
    (blindDeletionModel r2).toAssortmentModel.netValue {1} = 249 / 1000 ∧
    (blindDeletionModel r2).toAssortmentModel.netValue {2} = 4 / 9 * r2 - 1 / 1000 ∧
    (blindDeletionModel r2).toAssortmentModel.netValue {1, 2} =
      1 / 20 + 2 / 5 * r2 - 1 / 500 := by
  obtain ⟨hq1, hq2, hq12_1, hq12_2⟩ := blindDeletionModel_compliances r2
  have h12 : (1 : ℕ) ≠ 2 := by decide
  refine ⟨?_, ?_, ?_⟩
  · rw [AssortmentModel.netValue_def, netValue_def, grossValue_singleton, fileCost_singleton,
      AssortmentModel.itemValue_def]
    simp only [SharedDilutionModel.toAssortmentModel_compliance,
      SharedDilutionModel.toAssortmentModel_relevanceProb,
      SharedDilutionModel.toAssortmentModel_conditionalGain,
      SharedDilutionModel.toAssortmentModel_tokenPrice,
      SharedDilutionModel.toAssortmentModel_tokenCost, hq1]
    norm_num [blindDeletionModel]
  · rw [AssortmentModel.netValue_def, netValue_def, grossValue_singleton, fileCost_singleton,
      AssortmentModel.itemValue_def]
    simp only [SharedDilutionModel.toAssortmentModel_compliance,
      SharedDilutionModel.toAssortmentModel_relevanceProb,
      SharedDilutionModel.toAssortmentModel_conditionalGain,
      SharedDilutionModel.toAssortmentModel_tokenPrice,
      SharedDilutionModel.toAssortmentModel_tokenCost, hq2]
    dsimp [blindDeletionModel]; ring
  · rw [AssortmentModel.netValue_def, netValue_def, grossValue_def, fileCost_def,
      Finset.sum_pair h12, Finset.sum_pair h12, AssortmentModel.itemValue_def,
      AssortmentModel.itemValue_def]
    simp only [SharedDilutionModel.toAssortmentModel_compliance,
      SharedDilutionModel.toAssortmentModel_relevanceProb,
      SharedDilutionModel.toAssortmentModel_conditionalGain,
      SharedDilutionModel.toAssortmentModel_tokenPrice,
      SharedDilutionModel.toAssortmentModel_tokenCost, hq12_1, hq12_2]
    dsimp [blindDeletionModel]; ring

/-- Exact net values and strict rankings at $r_2 = 1/20$ and $r_2 = -1/20$, recording that the
exact singleton values $191/9000$ and $-209/9000$ differ from the rounded $21/1000$ and
$-23/1000$ while satisfying $R(\{2\}) < R(\{1\}) = 249/1000$ and $-209/9000 < 0 = R(\emptyset)$. -/
theorem blindDeletionModel_helpful_and_harmful_values :
    (blindDeletionModel (1 / 20)).toAssortmentModel.netValue {1} = 249 / 1000 ∧
    (blindDeletionModel (1 / 20)).toAssortmentModel.netValue {2} = 191 / 9000 ∧
    (blindDeletionModel (1 / 20)).toAssortmentModel.netValue {2} ≠ 21 / 1000 ∧
    (blindDeletionModel (1 / 20)).toAssortmentModel.netValue {1, 2} = 34 / 500 ∧
    (blindDeletionModel (1 / 20)).toAssortmentModel.netValue {2} <
      (blindDeletionModel (1 / 20)).toAssortmentModel.netValue {1} ∧
    (blindDeletionModel (-1 / 20)).toAssortmentModel.netValue {1} = 249 / 1000 ∧
    (blindDeletionModel (-1 / 20)).toAssortmentModel.netValue {2} = -209 / 9000 ∧
    (blindDeletionModel (-1 / 20)).toAssortmentModel.netValue {2} ≠ -23 / 1000 ∧
    (blindDeletionModel (-1 / 20)).toAssortmentModel.netValue {1, 2} = 14 / 500 ∧
    (blindDeletionModel (-1 / 20)).toAssortmentModel.netValue {2} <
      (blindDeletionModel (-1 / 20)).toAssortmentModel.netValue ∅ := by
  obtain ⟨hPos1, hPos2, hPos12⟩ := blindDeletionModel_netValues (1 / 20)
  obtain ⟨hNeg1, hNeg2, hNeg12⟩ := blindDeletionModel_netValues (-1 / 20)
  have hEmpty : (blindDeletionModel (-1 / 20)).toAssortmentModel.netValue ∅ = 0 := by
    rw [AssortmentModel.netValue_def, netValue_empty]
  rw [hPos1, hPos2, hPos12, hNeg1, hNeg2, hNeg12, hEmpty]
  norm_num

/-- `blindHelpfulChannel` and `blindHarmfulChannel` induce the exact same compliance-only
observation law under the constant design loading $\{1, 2\}$. -/
theorem complianceLaw_blindHelpful_eq_blindHarmful
    (η η' : ℝ) (hη0 : 0 < η) (hη1 : η ≤ 1) (hη0' : 0 < η') (hη1' : η' ≤ 1) :
    complianceLaw (blindHelpfulChannel η hη0 hη1) (fun _ ↦ {1, 2}) =
      complianceLaw (blindHarmfulChannel η' hη0' hη1') (fun _ ↦ {1, 2}) := by
  refine complianceLaw_const_eq_of_eq_on _ _ {1, 2}
    (fun i _ ↦ by
      unfold blindHelpfulChannel blindHarmfulChannel
      rw [blindDeletionChannel_relevanceProb, blindDeletionChannel_relevanceProb])
    (fun i hi ↦ ?_)
  unfold blindHelpfulChannel blindHarmfulChannel
  rw [blindDeletionChannel_compliance, blindDeletionChannel_compliance,
    SharedDilutionModel.compliance_of_mem _ hi, SharedDilutionModel.compliance_of_mem _ hi]
  rfl

/-! ### Empirical Compliance Over the First `n` Relevant Sessions & Hoeffding Bounds -/

/-- Session index (0-indexed) of the `k`-th relevant session (`ξ_{i,t} = true`) for instruction `i`
in a compliance trajectory `ω` (`0` if fewer than `k + 1` relevant sessions occur). -/
noncomputable def relevantSessionTime (i k : ℕ) (ω : ℕ × ℕ → Bool × Bool) : ℕ :=
  Nat.nth (fun t ↦ (ω (t, i)).1 = true) k

/-- Definitional unfolding lemma for `relevantSessionTime`. -/
theorem relevantSessionTime_def (i k : ℕ) (ω : ℕ × ℕ → Bool × Bool) :
    relevantSessionTime i k ω = Nat.nth (fun t ↦ (ω (t, i)).1 = true) k := by
  unfold relevantSessionTime; rfl

/-- Vector of compliance indicators `(F_{i, τ_0}, ..., F_{i, τ_{n-1}})` across the first `n`
relevant sessions of instruction `i`. -/
noncomputable def relevantComplianceVec (i n : ℕ) (ω : ℕ × ℕ → Bool × Bool) : Fin n → Bool :=
  fun k ↦ (ω (relevantSessionTime i k ω, i)).2

/-- Definitional unfolding lemma for `relevantComplianceVec`. -/
theorem relevantComplianceVec_def (i n : ℕ) (ω : ℕ × ℕ → Bool × Bool) :
    relevantComplianceVec i n ω = fun (k : Fin n) ↦ (ω (relevantSessionTime i k ω, i)).2 := by
  unfold relevantComplianceVec; rfl

/-- Pointwise evaluation of `relevantComplianceVec`. -/
@[simp]
theorem relevantComplianceVec_apply (i n : ℕ) (ω : ℕ × ℕ → Bool × Bool) (k : Fin n) :
    relevantComplianceVec i n ω k = (ω (relevantSessionTime i k ω, i)).2 := by
  unfold relevantComplianceVec; rfl

/-- Empirical compliance rate $\hat q_i$ of instruction `i` averaged over its first `n` relevant
sessions. -/
noncomputable def empiricalComplianceFirstN (i n : ℕ) (ω : ℕ × ℕ → Bool × Bool) : ℝ :=
  (∑ k ∈ Finset.range n, if (ω (relevantSessionTime i k ω, i)).2 then (1 : ℝ) else 0) / (n : ℝ)

/-- Definitional unfolding lemma for `empiricalComplianceFirstN`. -/
theorem empiricalComplianceFirstN_def (i n : ℕ) (ω : ℕ × ℕ → Bool × Bool) :
    empiricalComplianceFirstN i n ω =
      (∑ k ∈ Finset.range n,
        if (ω (relevantSessionTime i k ω, i)).2 then (1 : ℝ) else 0) / (n : ℝ) := by
  unfold empiricalComplianceFirstN; rfl

private lemma nth_eq_of_mem_of_count_eq {p : ℕ → Prop} [DecidablePred p] {k m : ℕ}
    (hp : p m) (hc : Nat.count p m = k) : Nat.nth p k = m := by
  obtain ⟨r, hr, hnth⟩ := Nat.exists_lt_card_nth_eq hp
  have hcr : Nat.count p (Nat.nth p r) = r := Nat.count_nth hr
  rw [hnth, hc] at hcr; rwa [hcr]

private lemma nth_eq_iff_count {p : ℕ → Prop} [DecidablePred p] (k m : ℕ) :
    Nat.nth p k = m ↔ (p m ∧ Nat.count p m = k) ∨ (m = 0 ∧ ∀ N : ℕ, Nat.count p N ≤ k) := by
  constructor
  · intro hEq
    by_cases hFin : ∀ hf : (Set.ofPred p).Finite, k < hf.toFinset.card
    · exact Or.inl ⟨hEq ▸ Nat.nth_mem k hFin, by rw [← hEq, Nat.count_nth hFin]⟩
    · push Not at hFin; obtain ⟨hf, hle⟩ := hFin
      refine Or.inr ⟨by rw [← hEq, Nat.nth_of_card_le hf hle], fun N ↦ ?_⟩
      rw [Nat.count_eq_card_filter_range]
      exact (Finset.card_le_card fun t ht ↦ hf.mem_toFinset.mpr (Finset.mem_filter.mp ht).2).trans
        hle
  · rintro (⟨hp, hc⟩ | ⟨rfl, hAll⟩)
    · exact nth_eq_of_mem_of_count_eq hp hc
    · by_cases hFin : ∀ hf : (Set.ofPred p).Finite, k < hf.toFinset.card
      · exfalso
        have hpNth : p (Nat.nth p k) := Nat.nth_mem k hFin
        have hSucc : Nat.count p (Nat.nth p k + 1) = k + 1 := by
          simp [Nat.count_succ, Nat.count_nth hFin, hpNth]
        exact absurd (hAll (Nat.nth p k + 1)) (by omega)
      · push Not at hFin; obtain ⟨hf, hle⟩ := hFin; exact Nat.nth_of_card_le hf hle

private noncomputable def seqHit (k : ℕ) (z : ℕ → Bool × Bool) : ℕ :=
  Nat.nth (fun t ↦ (z t).1 = true) k

private noncomputable def seqFirstN (n : ℕ) (z : ℕ → Bool × Bool) : Fin n → Bool :=
  fun k ↦ (z (seqHit k z)).2

private lemma measurable_seqCount (N : ℕ) :
    Measurable fun z : ℕ → Bool × Bool ↦ Nat.count (fun t ↦ (z t).1 = true) N := by
  induction N with
  | zero => simp [measurable_const]
  | succ N ih =>
      have hEq : (fun z : ℕ → Bool × Bool ↦ Nat.count (fun t ↦ (z t).1 = true) (N + 1)) =
          fun z ↦ Nat.count (fun t ↦ (z t).1 = true) N +
            if (z N).1 = true then 1 else 0 := funext fun _ ↦ Nat.count_succ _ N
      rw [hEq]
      exact ih.add (Measurable.ite
        ((measurableSet_singleton true).preimage (measurable_fst.comp (measurable_pi_apply N)))
        measurable_const measurable_const)

private lemma measurable_seqHit (k : ℕ) : Measurable (seqHit k) := by
  refine measurable_to_countable' fun m ↦ ?_
  have hPre : seqHit k ⁻¹' {m} =
      ({z : ℕ → Bool × Bool | (z m).1 = true} ∩
        {z | Nat.count (fun t ↦ (z t).1 = true) m = k}) ∪
      ({z | m = 0} ∩ ⋂ N : ℕ, {z | Nat.count (fun t ↦ (z t).1 = true) N ≤ k}) := by
    ext z
    simp only [Set.mem_preimage, Set.mem_singleton_iff, seqHit, nth_eq_iff_count, Set.mem_union,
      Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_iInter]
  rw [hPre]
  have hm1 : MeasurableSet {z : ℕ → Bool × Bool | (z m).1 = true} :=
    (measurableSet_singleton true).preimage (measurable_fst.comp (measurable_pi_apply m))
  have hm2 : MeasurableSet {z : ℕ → Bool × Bool | Nat.count (fun t ↦ (z t).1 = true) m = k} :=
    (measurableSet_singleton k).preimage (measurable_seqCount m)
  have hm3 : MeasurableSet ({z : ℕ → Bool × Bool | m = 0}) := by
    by_cases hm0 : m = 0 <;> simp [hm0]
  have hm4 : MeasurableSet
      (⋂ N : ℕ, {z : ℕ → Bool × Bool | Nat.count (fun t ↦ (z t).1 = true) N ≤ k}) :=
    MeasurableSet.iInter fun N ↦
      (MeasurableSet.of_discrete (s := Set.Iic k)).preimage (measurable_seqCount N)
  exact (hm1.inter hm2).union (hm3.inter hm4)

private lemma measurable_seqFirstN (n : ℕ) : Measurable (seqFirstN n) := by
  refine Measurable.of_eval fun k ↦ measurable_to_bool ?_
  change MeasurableSet ((fun z : ℕ → Bool × Bool ↦ (z (seqHit k z)).2) ⁻¹' {true})
  have hPre : (fun z : ℕ → Bool × Bool ↦ (z (seqHit k z)).2) ⁻¹' {true} =
      ⋃ m : ℕ, (seqHit k ⁻¹' {m}) ∩ {z | (z m).2 = true} := by
    ext z
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_iUnion, Set.mem_inter_iff,
      Set.mem_ofPred_eq]
    exact ⟨fun hb ↦ ⟨seqHit k z, rfl, hb⟩, fun ⟨m, hm, hb⟩ ↦ hm.symm ▸ hb⟩
  rw [hPre]
  exact MeasurableSet.iUnion fun m ↦
    ((measurableSet_singleton m).preimage (measurable_seqHit k)).inter
      ((measurableSet_singleton true).preimage (measurable_snd.comp (measurable_pi_apply m)))

/-- `relevantSessionTime i k` is measurable for every instruction `i` and index `k`. -/
theorem measurable_relevantSessionTime (i k : ℕ) : Measurable (relevantSessionTime i k) := by
  unfold relevantSessionTime
  exact (measurable_seqHit k).comp
    (Measurable.of_eval (f := fun (ω : ℕ × ℕ → Bool × Bool) (t : ℕ) ↦ ω (t, i))
      fun t ↦ measurable_pi_apply (t, i))

/-- `relevantComplianceVec i n` is measurable for every instruction `i` and count `n`. -/
theorem measurable_relevantComplianceVec (i n : ℕ) : Measurable (relevantComplianceVec i n) := by
  unfold relevantComplianceVec relevantSessionTime
  exact (measurable_seqFirstN n).comp
    (Measurable.of_eval (f := fun (ω : ℕ × ℕ → Bool × Bool) (t : ℕ) ↦ ω (t, i))
      fun t ↦ measurable_pi_apply (t, i))

/-- `empiricalComplianceFirstN i n` is measurable for every instruction `i` and count `n`. -/
theorem measurable_empiricalComplianceFirstN (i n : ℕ) :
    Measurable (empiricalComplianceFirstN i n) := by
  unfold empiricalComplianceFirstN
  refine (Finset.measurable_fun_sum (Finset.range n) fun k _ ↦ ?_).div_const (n : ℝ)
  have hmBit : Measurable fun ω : ℕ × ℕ → Bool × Bool ↦ (ω (relevantSessionTime i k ω, i)).2 := by
    simpa [Function.comp_def] using
      (measurable_pi_apply (⟨k, Nat.lt_succ_self k⟩ : Fin (k + 1))).comp
        (measurable_relevantComplianceVec i (k + 1))
  exact Measurable.ite ((measurableSet_singleton true).preimage hmBit)
    measurable_const measurable_const

private noncomputable def itemCompCellMeasure (ϖ : FeedbackChannel) (S : Finset ℕ) (i : ℕ) :
    Measure (Bool × Bool) :=
  (obsCellMeasure ϖ (decide (i ∈ S)) S i).map complianceOfObs

private instance instIsProbabilityMeasureItemCompCell (ϖ : FeedbackChannel) (S : Finset ℕ)
    (i : ℕ) : IsProbabilityMeasure (itemCompCellMeasure ϖ S i) :=
  ⟨by
    unfold itemCompCellMeasure
    rw [Measure.map_apply (measurable_of_countable complianceOfObs) MeasurableSet.univ,
      Set.preimage_univ, measure_univ]⟩

private lemma complianceLaw_map_itemSeq (ϖ : FeedbackChannel) (S : Finset ℕ) (i : ℕ) :
    (complianceLaw ϖ (fun _ ↦ S)).map (fun ω t ↦ ω (t, i)) =
      Measure.infinitePi (fun _ : ℕ ↦ itemCompCellMeasure ϖ S i) := by
  have hMap1 : complianceLaw ϖ (fun _ ↦ S) =
      Measure.infinitePi (fun ti : ℕ × ℕ ↦ itemCompCellMeasure ϖ S ti.2) := by
    rw [complianceLaw_def, obsLaw_def,
      Measure.infinitePi_map_pi _ (fun _ ↦ measurable_of_countable complianceOfObs)]; rfl
  rw [hMap1]
  exact Measure.map_infinitePi_infinitePi_of_inj (f := fun t : ℕ ↦ (t, i))
    (fun _ _ h ↦ (Prod.mk.inj h).1)

private lemma itemCompCellMeasure_false_fst {ϖ : FeedbackChannel} {S : Finset ℕ} {i : ℕ}
    (hi : i ∈ S) :
    itemCompCellMeasure ϖ S i {x : Bool × Bool | x.1 = false} =
      ENNReal.ofReal (1 - ϖ.relevanceProb i) := by
  unfold itemCompCellMeasure
  rw [decide_eq_true hi,
    Measure.map_apply (measurable_of_countable complianceOfObs) MeasurableSet.of_discrete]
  have hPre : complianceOfObs ⁻¹' {x : Bool × Bool | x.1 = false} =
      {.notRelevant, .absentQuiet, .absentGap} := by
    ext sym
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
    cases sym <;> decide
  rw [hPre, show ({.notRelevant, .absentQuiet, .absentGap} : Set ObsSymbol) =
    ({.notRelevant} ∪ {.absentQuiet}) ∪ {.absentGap} by ext sym; cases sym <;> simp]
  rw [measure_union (by simp) (measurableSet_singleton _),
    measure_union (by simp) (measurableSet_singleton _)]
  simp [obsCellMeasure_singleton_true]

private lemma itemCompCellMeasure_true_pair {ϖ : FeedbackChannel} {S : Finset ℕ} {i : ℕ}
    (hi : i ∈ S) (b : Bool) :
    itemCompCellMeasure ϖ S i {(true, b)} =
      ENNReal.ofReal (ϖ.relevanceProb i) *
        bernoulliMeasure true false
          ⟨ϖ.compliance S i, ϖ.compliance_nonneg S i, ϖ.compliance_le_one S i⟩ {b} := by
  unfold itemCompCellMeasure
  rw [decide_eq_true hi,
    Measure.map_apply (measurable_of_countable complianceOfObs) (measurableSet_singleton _)]
  let qI : unitInterval := ⟨ϖ.compliance S i, ϖ.compliance_nonneg S i, ϖ.compliance_le_one S i⟩
  cases b
  · have hPre : complianceOfObs ⁻¹' {(true, false)} = {.ignored} := by
      ext sym; simp only [Set.mem_preimage, Set.mem_singleton_iff]; cases sym <;> decide
    rw [hPre, obsCellMeasure_singleton_true]
    have hbF : bernoulliMeasure true false qI {false} = ENNReal.ofReal (1 - ϖ.compliance S i) := by
      rw [bernoulliMeasure_apply_of_notMem_of_mem qI MeasurableSet.of_discrete (by simp) rfl,
        ENNReal.ofReal_eq_coe_nnreal (sub_nonneg.mpr (ϖ.compliance_le_one S i))]; rfl
    rw [hbF, ← ENNReal.ofReal_mul (ϖ.relevanceProb_nonneg i)]
  · have hPre : complianceOfObs ⁻¹' {(true, true)} = {.followedNoHarm, .followedHarm} := by
      ext sym
      simp only [Set.mem_preimage, Set.mem_insert_iff, Set.mem_singleton_iff]
      cases sym <;> decide
    rw [hPre, show ({.followedNoHarm, .followedHarm} : Set ObsSymbol) =
      {.followedNoHarm} ∪ {.followedHarm} by ext sym; cases sym <;> simp]
    rw [measure_union (by simp) (measurableSet_singleton _)]
    simp only [obsCellMeasure_singleton_true]
    have hp0 := ϖ.relevanceProb_nonneg i; have hq0 := ϖ.compliance_nonneg S i
    have hh0 := ϖ.harmProb_nonneg i; have hh1 := ϖ.harmProb_le_one i
    have he0 := ϖ.harmFlagRate_pos.le; have he1 := ϖ.harmFlagRate_le_one
    rw [← ENNReal.ofReal_add (mul_nonneg (mul_nonneg hp0 hq0) (by nlinarith))
      (mul_nonneg (mul_nonneg hp0 hq0) (mul_nonneg he0 hh0))]
    have hbT : bernoulliMeasure true false qI {true} = ENNReal.ofReal (ϖ.compliance S i) := by
      rw [bernoulliMeasure_apply_of_mem_of_notMem qI MeasurableSet.of_discrete rfl (by simp),
        ENNReal.ofReal_eq_coe_nnreal hq0]; rfl
    rw [hbT, ← ENNReal.ofReal_mul hp0]; congr 1; ring

private lemma measurableSet_infinite_hits :
    MeasurableSet ({z : ℕ → Bool × Bool | {t | (z t).1 = true}.Infinite}) := by
  have hEqInf : {z : ℕ → Bool × Bool | {t | (z t).1 = true}.Infinite} =
      ⋂ k : ℕ, ⋃ N : ℕ, {z | k + 1 ≤ Nat.count (fun t ↦ (z t).1 = true) N} := by
    ext z; simp only [Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_iUnion]
    refine ⟨fun hInf k ↦ ⟨seqHit (k + 1) z, (Nat.count_nth_of_infinite hInf (k + 1)).ge⟩,
      fun hAll hFin ↦ ?_⟩
    obtain ⟨N, hN⟩ := hAll hFin.toFinset.card
    rw [Nat.count_eq_card_filter_range] at hN
    have hSub : (Finset.range N).filter (fun t ↦ (z t).1 = true) ⊆ hFin.toFinset :=
      fun t ht ↦ hFin.mem_toFinset.mpr (Finset.mem_filter.mp ht).2
    exact absurd (hN.trans (Finset.card_le_card hSub)) (by omega)
  rw [hEqInf]
  exact MeasurableSet.iInter fun k ↦ MeasurableSet.iUnion fun N ↦
    (MeasurableSet.of_discrete (s := Set.Ici (k + 1))).preimage (measurable_seqCount N)

private lemma infinitePi_finite_hits_null {ν : Measure (Bool × Bool)} [IsProbabilityMeasure ν]
    {p : ℝ} (hp0 : 0 < p) (hFalse : ν {x : Bool × Bool | x.1 = false} = ENNReal.ofReal (1 - p)) :
    (Measure.infinitePi fun _ : ℕ ↦ ν) {z : ℕ → Bool × Bool | {t | (z t).1 = true}.Finite} = 0 := by
  let μ := Measure.infinitePi fun _ : ℕ ↦ ν
  have hSub : {z : ℕ → Bool × Bool | {t | (z t).1 = true}.Finite} ⊆
      ⋃ t₀ : ℕ, {z : ℕ → Bool × Bool | ∀ t ≥ t₀, (z t).1 = false} := fun z hz ↦ by
    rw [Set.mem_iUnion]
    refine ⟨hz.toFinset.sup id + 1, fun t ht ↦ ?_⟩
    cases hzt : (z t).1
    · rfl
    · have hLe : t ≤ hz.toFinset.sup id := Finset.le_sup (f := id) (hz.mem_toFinset.mpr hzt)
      omega
  refine measure_mono_null hSub (measure_iUnion_null fun t₀ ↦ ?_)
  have hBound (M : ℕ) :
      μ {z : ℕ → Bool × Bool | ∀ t ≥ t₀, (z t).1 = false} ≤ (ENNReal.ofReal (1 - p)) ^ M := by
    calc
      μ {z : ℕ → Bool × Bool | ∀ t ≥ t₀, (z t).1 = false}
          ≤ μ ((Finset.Ico t₀ (t₀ + M) : Set ℕ).pi (fun _ ↦ {x : Bool × Bool | x.1 = false})) :=
            measure_mono fun z hz t ht ↦ hz t (Finset.mem_Ico.mp ht).1
      _ = ∏ _t ∈ Finset.Ico t₀ (t₀ + M), ν {x : Bool × Bool | x.1 = false} :=
            Measure.infinitePi_pi _ (fun _ _ ↦ MeasurableSet.of_discrete)
      _ = (ENNReal.ofReal (1 - p)) ^ M := by
            rw [Finset.prod_const, Nat.card_Ico, Nat.add_sub_cancel_left, hFalse]
  have hLtOne : ENNReal.ofReal (1 - p) < 1 := by
    rw [← ENNReal.ofReal_one]; exact (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mpr (by linarith)
  exact nonpos_iff_eq_zero.mp
    (ge_of_tendsto' (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hLtOne) hBound)

/-- Under a constant design loading `S`, every instruction `i ∈ S` with `0 < ϖ.relevanceProb i`
experiences infinitely many relevant sessions almost surely. -/
theorem ae_infinite_relevantSessions (ϖ : FeedbackChannel) (S : Finset ℕ)
    {i : ℕ} (hi : i ∈ S) (hp : 0 < ϖ.relevanceProb i) :
    ∀ᵐ ω ∂complianceLaw ϖ (fun _ ↦ S), {t : ℕ | (ω (t, i)).1 = true}.Infinite := by
  rw [ae_iff]
  have hPre : {ω : ℕ × ℕ → Bool × Bool | ¬ {t : ℕ | (ω (t, i)).1 = true}.Infinite} =
      (fun ω t ↦ ω (t, i)) ⁻¹' {z : ℕ → Bool × Bool | {t | (z t).1 = true}.Finite} := by
    ext ω; exact Set.not_infinite
  have hmProj : Measurable (fun (ω : ℕ × ℕ → Bool × Bool) (t : ℕ) ↦ ω (t, i)) :=
    Measurable.of_eval fun t ↦ measurable_pi_apply (t, i)
  have hmFin : MeasurableSet {z : ℕ → Bool × Bool | {t | (z t).1 = true}.Finite} := by
    have hEq : {z : ℕ → Bool × Bool | {t | (z t).1 = true}.Finite} =
        {z : ℕ → Bool × Bool | {t | (z t).1 = true}.Infinite}ᶜ := by
      ext z; exact Set.not_infinite.symm
    rw [hEq]; exact measurableSet_infinite_hits.compl
  rw [hPre, ← Measure.map_apply hmProj hmFin, complianceLaw_map_itemSeq ϖ S i]
  exact infinitePi_finite_hits_null hp (itemCompCellMeasure_false_fst hi)

private noncomputable def hitCylCoord {m : ℕ} (ts : Fin (m + 1) → ℕ) (bs : Fin (m + 1) → Bool)
    (t : ℕ) : Set (Bool × Bool) := by
  classical
  exact if h : ∃ k : Fin (m + 1), ts k = t then {(true, bs (Classical.choose h))}
        else {x : Bool × Bool | x.1 = false}

private noncomputable def hitCylinder {m : ℕ} (ts : Fin (m + 1) → ℕ) (bs : Fin (m + 1) → Bool) :
    Set (ℕ → Bool × Bool) :=
  (Finset.Iic (ts ⟨m, Nat.lt_succ_self m⟩) : Set ℕ).pi (hitCylCoord ts bs)

private lemma measurableSet_hitCylinder {m : ℕ} (ts : Fin (m + 1) → ℕ) (bs : Fin (m + 1) → Bool) :
    MeasurableSet (hitCylinder ts bs) :=
  MeasurableSet.pi (Finset.countable_toSet _) fun _ _ ↦ MeasurableSet.of_discrete

private lemma hitCylCoord_apply_ts {m : ℕ} {ts : Fin (m + 1) → ℕ} (hts : StrictMono ts)
    (bs : Fin (m + 1) → Bool) (k : Fin (m + 1)) :
    hitCylCoord ts bs (ts k) = {(true, bs k)} := by
  classical
  have hex : ∃ j : Fin (m + 1), ts j = ts k := ⟨k, rfl⟩
  rw [hitCylCoord, dite_eq_left hex, hts.injective (Classical.choose_spec hex)]

private lemma hitCylCoord_of_notMem {m : ℕ} (ts : Fin (m + 1) → ℕ) (bs : Fin (m + 1) → Bool)
    {t : ℕ} (ht : ¬ ∃ k : Fin (m + 1), ts k = t) :
    hitCylCoord ts bs t = {x : Bool × Bool | x.1 = false} := by
  classical simp [hitCylCoord, ht]

private lemma mem_hitCylinder_imp {m : ℕ} {ts : Fin (m + 1) → ℕ} (hts : StrictMono ts)
    {bs : Fin (m + 1) → Bool} {z : ℕ → Bool × Bool} (hz : z ∈ hitCylinder ts bs) :
    (∀ k : Fin (m + 1), seqHit k z = ts k) ∧ seqFirstN (m + 1) z = bs := by
  have hzAt (k : Fin (m + 1)) : z (ts k) = (true, bs k) := by
    have hkLe : ts k ≤ ts ⟨m, Nat.lt_succ_self m⟩ :=
      hts.monotone (Fin.mk_le_mk.mpr (Nat.lt_succ_iff.mp k.2))
    have hMem := hz (ts k) (Finset.mem_Iic.mpr hkLe)
    rwa [hitCylCoord_apply_ts hts bs k, Set.mem_singleton_iff] at hMem
  have hHits (k : Fin (m + 1)) : seqHit k z = ts k := by
    refine nth_eq_of_mem_of_count_eq (p := fun t ↦ (z t).1 = true) (by simp [hzAt k]) ?_
    rw [Nat.count_eq_card_filter_range]
    have hSetEq : (Finset.range (ts k)).filter (fun t ↦ (z t).1 = true) =
        (Finset.Iio k).image ts := by
      ext t; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image, Finset.mem_Iio]
      refine ⟨fun ⟨htLt, htTrue⟩ ↦ ?_, fun ⟨j, hjLt, hEq⟩ ↦ ⟨hEq ▸ hts hjLt, by simp [← hEq, hzAt]⟩⟩
      have htLe : t ≤ ts ⟨m, Nat.lt_succ_self m⟩ :=
        le_of_lt (lt_of_lt_of_le htLt (hts.monotone (Fin.mk_le_mk.mpr (Nat.lt_succ_iff.mp k.2))))
      by_contra hNot
      have hNotEx : ¬ ∃ j : Fin (m + 1), ts j = t := fun ⟨j, hj⟩ ↦
        hNot ⟨j, hts.lt_iff_lt.mp (hj ▸ htLt), hj⟩
      have hMem := hz t (Finset.mem_Iic.mpr htLe)
      rw [hitCylCoord_of_notMem ts bs hNotEx, Set.mem_ofPred_eq] at hMem
      exact Bool.false_ne_true (hMem.symm.trans htTrue)
    rw [hSetEq, Finset.card_image_of_injective _ hts.injective, Fin.card_Iio]
  exact ⟨hHits, funext fun k ↦ by simp [seqFirstN, hHits k, hzAt k]⟩

private lemma iUnion_hitCylinder_eq {m : ℕ} (bs : Fin (m + 1) → Bool) :
    (⋃ ts : {ts : Fin (m + 1) → ℕ // StrictMono ts}, hitCylinder ts.1 bs) ∩
        {z : ℕ → Bool × Bool | {t | (z t).1 = true}.Infinite} =
      {z : ℕ → Bool × Bool | seqFirstN (m + 1) z = bs} ∩
        {z : ℕ → Bool × Bool | {t | (z t).1 = true}.Infinite} := by
  ext z; simp only [Set.mem_inter_iff, Set.mem_iUnion, Set.mem_ofPred_eq]
  refine ⟨fun ⟨⟨ts, hHz⟩, hInf⟩ ↦ ⟨(mem_hitCylinder_imp ts.2 hHz).2, hInf⟩, fun ⟨hBs, hInf⟩ ↦ ?_⟩
  let ts : Fin (m + 1) → ℕ := fun k ↦ seqHit k z
  have hMono : StrictMono ts := (Nat.nth_strictMono hInf).comp Fin.val_strictMono
  refine ⟨⟨⟨ts, hMono⟩, fun t ht ↦ ?_⟩, hInf⟩
  have htLe : t ≤ ts ⟨m, Nat.lt_succ_self m⟩ := Finset.mem_Iic.mp ht
  by_cases hex : ∃ k : Fin (m + 1), ts k = t
  · obtain ⟨k, rfl⟩ := hex
    rw [hitCylCoord_apply_ts hMono bs k, Set.mem_singleton_iff]
    exact Prod.ext (Nat.nth_mem_of_infinite hInf k.1)
      (by simpa [seqFirstN, ts] using congrFun hBs k)
  · rw [hitCylCoord_of_notMem ts bs hex, Set.mem_ofPred_eq]
    cases hzt : (z t).1
    · rfl
    · exfalso
      have hRange : t ∈ Set.range (Nat.nth fun s ↦ (z s).1 = true) := by
        rw [Nat.range_nth_of_infinite hInf]; exact hzt
      obtain ⟨j, hjEq⟩ := hRange
      have hjLe : j ≤ m := (Nat.nth_le_nth hInf).mp (by simpa [ts, seqHit, hjEq] using htLe)
      exact hex ⟨⟨j, Nat.lt_succ_of_le hjLe⟩, hjEq⟩

private lemma infinitePi_hitCylinder_eq {ν : Measure (Bool × Bool)} [IsProbabilityMeasure ν]
    {p : ℝ} {qI : unitInterval}
    (hFalse : ν {x : Bool × Bool | x.1 = false} = ENNReal.ofReal (1 - p))
    (hTrue : ∀ b : Bool, ν {(true, b)} = ENNReal.ofReal p * bernoulliMeasure true false qI {b})
    {m : ℕ} (ts : {ts : Fin (m + 1) → ℕ // StrictMono ts}) (bs : Fin (m + 1) → Bool) :
    (Measure.infinitePi fun _ : ℕ ↦ ν) (hitCylinder ts.1 bs) =
      ((ENNReal.ofReal (1 - p)) ^
          ((Finset.Iic (ts.1 ⟨m, Nat.lt_succ_self m⟩) \ Finset.univ.image ts.1).card) *
        (ENNReal.ofReal p) ^ (m + 1)) *
      (Measure.pi fun _ : Fin (m + 1) ↦ bernoulliMeasure true false qI) {bs} := by
  let T := ts.1 ⟨m, Nat.lt_succ_self m⟩
  let H : Finset ℕ := Finset.univ.image ts.1
  have hSub : H ⊆ Finset.Iic T := fun t ht ↦ by
    obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp ht
    exact Finset.mem_Iic.mpr (ts.2.monotone (Fin.mk_le_mk.mpr (Nat.lt_succ_iff.mp k.2)))
  rw [hitCylinder, Measure.infinitePi_pi _ (fun _ _ ↦ MeasurableSet.of_discrete),
    ← Finset.prod_sdiff hSub]
  have hMiss : ∏ t ∈ Finset.Iic T \ H, ν (hitCylCoord ts.1 bs t) =
      (ENNReal.ofReal (1 - p)) ^ (Finset.Iic T \ H).card := by
    refine (Finset.prod_congr rfl fun t ht ↦ ?_).trans (Finset.prod_const _)
    have hNot : ¬ ∃ k : Fin (m + 1), ts.1 k = t := fun ⟨k, hk⟩ ↦
      (Finset.mem_sdiff.mp ht).2 (hk ▸ Finset.mem_image_of_mem ts.1 (Finset.mem_univ k))
    rw [hitCylCoord_of_notMem ts.1 bs hNot, hFalse]
  have hHit : ∏ t ∈ H, ν (hitCylCoord ts.1 bs t) =
      (ENNReal.ofReal p) ^ (m + 1) *
        ∏ k : Fin (m + 1), bernoulliMeasure true false qI {bs k} := by
    rw [Finset.prod_image (fun _ _ _ _ hjk ↦ ts.2.injective hjk)]
    simp_rw [fun k ↦ (congrArg ν (hitCylCoord_apply_ts ts.2 bs k)).trans (hTrue (bs k))]
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hPiSing : (Measure.pi fun _ : Fin (m + 1) ↦ bernoulliMeasure true false qI) {bs} =
      ∏ k : Fin (m + 1), bernoulliMeasure true false qI {bs k} := by
    rw [← Set.univ_pi_singleton, Measure.pi_pi]
  rw [hMiss, hHit, hPiSing, mul_assoc]

/-- Under a constant design loading `S`, for any instruction `i ∈ S` with `0 < ϖ.relevanceProb i`,
the compliance indicators over the first `n` relevant sessions of `i` are i.i.d.
$\mathrm{Bern}(q_i(S))$. -/
theorem complianceLaw_map_relevantComplianceVec (ϖ : FeedbackChannel) (S : Finset ℕ)
    {i : ℕ} (hi : i ∈ S) (hp : 0 < ϖ.relevanceProb i) (n : ℕ) :
    (complianceLaw ϖ (fun _ ↦ S)).map (relevantComplianceVec i n) =
      Measure.pi fun _ : Fin n ↦ bernoulliMeasure true false
        ⟨ϖ.compliance S i, ϖ.compliance_nonneg S i, ϖ.compliance_le_one S i⟩ := by
  let qI : unitInterval := ⟨ϖ.compliance S i, ϖ.compliance_nonneg S i, ϖ.compliance_le_one S i⟩
  let ν := itemCompCellMeasure ϖ S i
  let μSeq := Measure.infinitePi fun _ : ℕ ↦ ν
  have hComp : relevantComplianceVec i n = seqFirstN n ∘ (fun ω t ↦ ω (t, i)) := by
    unfold relevantComplianceVec relevantSessionTime; rfl
  rw [hComp, ← Measure.map_map (measurable_seqFirstN n)
    (Measurable.of_eval (f := fun (ω : ℕ × ℕ → Bool × Bool) (t : ℕ) ↦ ω (t, i))
      fun t ↦ measurable_pi_apply (t, i)),
    complianceLaw_map_itemSeq ϖ S i]
  cases n with
  | zero =>
      rw [Measure.ext_iff_singleton]; intro bs
      have hUniv : ({bs} : Set (Fin 0 → Bool)) = Set.univ := by ext x; simp [Subsingleton.elim x bs]
      rw [hUniv, Measure.map_apply (measurable_seqFirstN 0) MeasurableSet.univ,
        Set.preimage_univ, measure_univ, measure_univ]
  | succ m =>
      let νEmp := μSeq.map (seqFirstN (m + 1))
      let νBern := Measure.pi fun _ : Fin (m + 1) ↦ bernoulliMeasure true false qI
      have hProbEmp : IsProbabilityMeasure νEmp :=
        ⟨by rw [Measure.map_apply (measurable_seqFirstN (m + 1)) MeasurableSet.univ,
          Set.preimage_univ, measure_univ]⟩
      let w : {ts : Fin (m + 1) → ℕ // StrictMono ts} → ℝ≥0∞ := fun ts ↦
        (ENNReal.ofReal (1 - ϖ.relevanceProb i)) ^
          ((Finset.Iic (ts.1 ⟨m, Nat.lt_succ_self m⟩) \ Finset.univ.image ts.1).card) *
          (ENNReal.ofReal (ϖ.relevanceProb i)) ^ (m + 1)
      let C : ℝ≥0∞ := ∑' ts, w ts
      let InfSet : Set (ℕ → Bool × Bool) := {z | {t | (z t).1 = true}.Infinite}
      have hFinNull : μSeq InfSetᶜ = 0 := by
        have hCompl : InfSetᶜ = {z : ℕ → Bool × Bool | {t | (z t).1 = true}.Finite} := by
          ext z; exact Set.not_infinite
        rw [hCompl]; exact infinitePi_finite_hits_null hp (itemCompCellMeasure_false_fst hi)
      have hInterEq (A : Set (ℕ → Bool × Bool)) : μSeq A = μSeq (A ∩ InfSet) := by
        have hNull : μSeq (A \ InfSet) = 0 :=
          measure_mono_null (s := A \ InfSet) (t := InfSetᶜ) (fun _ hz ↦ hz.2) hFinNull
        rw [← measure_inter_add_sdiff A measurableSet_infinite_hits, hNull, add_zero]
      have hFactor (bs : Fin (m + 1) → Bool) : νEmp {bs} = C * νBern {bs} := by
        have hDisj : Pairwise fun ts₁ ts₂ : {ts : Fin (m + 1) → ℕ // StrictMono ts} ↦
            Disjoint (hitCylinder ts₁.1 bs) (hitCylinder ts₂.1 bs) := fun ts₁ ts₂ hne ↦ by
          change Disjoint (hitCylinder ts₁.1 bs) (hitCylinder ts₂.1 bs)
          rw [Set.disjoint_left]
          exact fun z hz1 hz2 ↦ hne (Subtype.ext (funext fun k ↦
            ((mem_hitCylinder_imp ts₁.2 hz1).1 k).symm.trans
              ((mem_hitCylinder_imp ts₂.2 hz2).1 k)))
        dsimp only [νEmp]
        rw [Measure.map_apply (measurable_seqFirstN (m + 1)) (measurableSet_singleton bs),
          hInterEq (seqFirstN (m + 1) ⁻¹' {bs})]
        change μSeq ({z | seqFirstN (m + 1) z = bs} ∩ InfSet) = C * νBern {bs}
        rw [← iUnion_hitCylinder_eq bs,
          ← hInterEq (⋃ ts : {ts : Fin (m + 1) → ℕ // StrictMono ts}, hitCylinder ts.1 bs),
          measure_iUnion hDisj (fun ts ↦ measurableSet_hitCylinder ts.1 bs)]
        have hTerm (ts : {ts : Fin (m + 1) → ℕ // StrictMono ts}) :
            μSeq (hitCylinder ts.1 bs) = w ts * νBern {bs} :=
          infinitePi_hitCylinder_eq (itemCompCellMeasure_false_fst hi)
            (itemCompCellMeasure_true_pair hi) ts bs
        simp_rw [hTerm]; exact ENNReal.tsum_mul_right
      have hSumOne (μF : Measure (Fin (m + 1) → Bool)) [IsProbabilityMeasure μF] :
          ∑ bs : Fin (m + 1) → Bool, μF {bs} = 1 := by
        rw [← measure_biUnion_finset (fun _ _ _ _ hxy ↦ Set.disjoint_singleton.mpr hxy)
          (fun x _ ↦ measurableSet_singleton x)]
        have hU : (⋃ bs ∈ (Finset.univ : Finset (Fin (m + 1) → Bool)),
            ({bs} : Set (Fin (m + 1) → Bool))) = Set.univ := by ext x; simp
        rw [hU, measure_univ]
      have hCEq : C = 1 := by
        calc
          C = C * ∑ bs : Fin (m + 1) → Bool, νBern {bs} := by rw [hSumOne νBern, mul_one]
          _ = ∑ bs : Fin (m + 1) → Bool, C * νBern {bs} := Finset.mul_sum _ _ C
          _ = ∑ bs : Fin (m + 1) → Bool, νEmp {bs} := by simp_rw [← hFactor]
          _ = 1 := hSumOne νEmp
      rw [Measure.ext_iff_singleton]; intro bs
      change νEmp {bs} = νBern {bs}; rw [hFactor bs, hCEq, one_mul]

private lemma bernoulli_mean_indicator (qI : unitInterval) {n : ℕ} (k : Fin n) :
    ∫ bs : Fin n → Bool, (if bs k then (1 : ℝ) else 0)
      ∂(Measure.pi fun _ : Fin n ↦ bernoulliMeasure true false qI) = (qI : ℝ) := by
  let μPi := Measure.pi fun _ : Fin n ↦ bernoulliMeasure true false qI
  let ind : Bool → ℝ := fun b ↦ if b then 1 else 0
  have hEval : μPi.map (fun bs : Fin n → Bool ↦ bs k) = bernoulliMeasure true false qI :=
    (measurePreserving_eval (fun _ : Fin n ↦ bernoulliMeasure true false qI) k).map_eq
  have hf : Measurable ind := measurable_of_countable _
  have hInt : ∫ bs : Fin n → Bool, ind (bs k) ∂μPi =
      ∫ b : Bool, ind b ∂(μPi.map (fun bs : Fin n → Bool ↦ bs k)) :=
    (integral_map (measurable_pi_apply k).aemeasurable hf.aestronglyMeasurable).symm
  change ∫ bs : Fin n → Bool, ind (bs k) ∂μPi = (qI : ℝ)
  rw [hInt, hEval, integral_bernoulliMeasure]; simp [ind]

private lemma bernoulli_centered_sum_ge_le (qI : unitInterval) (upper : Bool)
    {n : ℕ} (hn : 1 ≤ n) {ε : ℝ} (hε : 0 ≤ ε) :
    let g : Bool → ℝ := fun b ↦
      if upper then (if b then (1 : ℝ) else 0) - (qI : ℝ)
      else (qI : ℝ) - (if b then (1 : ℝ) else 0)
    (Measure.pi fun _ : Fin n ↦ bernoulliMeasure true false qI).real
        {bs : Fin n → Bool | (n : ℝ) * ε ≤ ∑ k : Fin n, g (bs k)} ≤
      Real.exp (-2 * (n : ℝ) * ε ^ 2) := by
  intro g
  let μPi := Measure.pi fun _ : Fin n ↦ bernoulliMeasure true false qI
  let Y : Fin n → (Fin n → Bool) → ℝ := fun k bs ↦ g (bs k)
  have hnPos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hIndep : iIndepFun Y μPi := by
    change iIndepFun (fun k (bs : Fin n → Bool) ↦ g (bs k)) (Measure.pi _)
    rw [← Measure.infinitePi_eq_pi]
    exact iIndepFun_infinitePi (X := fun (_ : Fin n) (b : Bool) ↦ g b)
      fun _ ↦ measurable_of_countable _
  have hQuarter : ((‖(1 : ℝ) - 0‖₊ / 2) ^ 2 : ℝ≥0) = (1 / 4 : ℝ≥0) := by ext; norm_num
  have hSubG : ∀ k ∈ (Finset.univ : Finset (Fin n)), HasSubgaussianMGF (Y k) (1 / 4) μPi := by
    intro k _
    have hm : AEMeasurable (fun bs : Fin n → Bool ↦ if bs k then (1 : ℝ) else 0) μPi :=
      (measurable_of_countable (fun bs : Fin n → Bool ↦ if bs k then (1 : ℝ) else 0)).aemeasurable
    have hb : ∀ᵐ bs ∂μPi, (if bs k then (1 : ℝ) else 0) ∈ Set.Icc (0 : ℝ) 1 :=
      Filter.Eventually.of_forall fun bs ↦ by split_ifs <;> norm_num
    have hRaw := hasSubgaussianMGF_of_mem_Icc hm hb
    rw [bernoulli_mean_indicator qI k, hQuarter] at hRaw
    cases upper
    · exact hRaw.neg.congr (Filter.Eventually.of_forall fun bs ↦ by simp [Y, g])
    · exact hRaw.congr (Filter.Eventually.of_forall fun bs ↦ by simp [Y, g])
  have hHoeff := HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun hIndep hSubG
    (mul_nonneg hnPos.le hε)
  refine hHoeff.trans_eq ?_
  congr 1
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, NNReal.coe_mul,
    NNReal.coe_natCast, NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat]
  field_simp [hnPos.ne']; ring

/-- Upper Hoeffding tail bound for empirical compliance over the first `n` relevant sessions:
for `1 ≤ n` and `0 ≤ ε`, $\Pr(\hat q_i \ge q_i(S) + \varepsilon) \le e^{-2 n \varepsilon^2}$. -/
theorem measureReal_empiricalComplianceFirstN_ge_le (ϖ : FeedbackChannel) (S : Finset ℕ)
    {i : ℕ} (hi : i ∈ S) (hp : 0 < ϖ.relevanceProb i)
    {n : ℕ} (hn : 1 ≤ n) {ε : ℝ} (hε : 0 ≤ ε) :
    (complianceLaw ϖ (fun _ ↦ S)).real
        {ω | ϖ.compliance S i + ε ≤ empiricalComplianceFirstN i n ω} ≤
      Real.exp (-2 * (n : ℝ) * ε ^ 2) := by
  let q := ϖ.compliance S i
  let qI : unitInterval := ⟨q, ϖ.compliance_nonneg S i, ϖ.compliance_le_one S i⟩
  have hnPos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hEvent : {ω : ℕ × ℕ → Bool × Bool | q + ε ≤ empiricalComplianceFirstN i n ω} =
      relevantComplianceVec i n ⁻¹'
        {bs : Fin n → Bool | (n : ℝ) * ε ≤ ∑ k : Fin n, ((if bs k then (1 : ℝ) else 0) - q)} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, empiricalComplianceFirstN_def,
      relevantComplianceVec_apply, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    rw [← Fin.sum_univ_eq_sum_range
      (fun k ↦ if (ω (relevantSessionTime i k ω, i)).2 then (1 : ℝ) else 0) n, le_div_iff₀ hnPos]
    constructor <;> intro h <;> linarith
  rw [show ϖ.compliance S i = q from rfl, hEvent, measureReal_def,
    ← Measure.map_apply (measurable_relevantComplianceVec i n) MeasurableSet.of_discrete,
    complianceLaw_map_relevantComplianceVec ϖ S hi hp n, ← measureReal_def]
  simpa [qI, q] using bernoulli_centered_sum_ge_le qI true hn hε

/-- Lower Hoeffding tail bound for empirical compliance over the first `n` relevant sessions:
for `1 ≤ n` and `0 ≤ ε`, $\Pr(\hat q_i \le q_i(S) - \varepsilon) \le e^{-2 n \varepsilon^2}$. -/
theorem measureReal_empiricalComplianceFirstN_le_le (ϖ : FeedbackChannel) (S : Finset ℕ)
    {i : ℕ} (hi : i ∈ S) (hp : 0 < ϖ.relevanceProb i)
    {n : ℕ} (hn : 1 ≤ n) {ε : ℝ} (hε : 0 ≤ ε) :
    (complianceLaw ϖ (fun _ ↦ S)).real
        {ω | empiricalComplianceFirstN i n ω ≤ ϖ.compliance S i - ε} ≤
      Real.exp (-2 * (n : ℝ) * ε ^ 2) := by
  let q := ϖ.compliance S i
  let qI : unitInterval := ⟨q, ϖ.compliance_nonneg S i, ϖ.compliance_le_one S i⟩
  have hnPos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hEvent : {ω : ℕ × ℕ → Bool × Bool | empiricalComplianceFirstN i n ω ≤ q - ε} =
      relevantComplianceVec i n ⁻¹'
        {bs : Fin n → Bool | (n : ℝ) * ε ≤ ∑ k : Fin n, (q - (if bs k then (1 : ℝ) else 0))} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, empiricalComplianceFirstN_def,
      relevantComplianceVec_apply, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    rw [← Fin.sum_univ_eq_sum_range
      (fun k ↦ if (ω (relevantSessionTime i k ω, i)).2 then (1 : ℝ) else 0) n, div_le_iff₀ hnPos]
    constructor <;> intro h <;> linarith
  rw [show ϖ.compliance S i = q from rfl, hEvent, measureReal_def,
    ← Measure.map_apply (measurable_relevantComplianceVec i n) MeasurableSet.of_discrete,
    complianceLaw_map_relevantComplianceVec ϖ S hi hp n, ← measureReal_def]
  simpa [qI, q] using bernoulli_centered_sum_ge_le qI false hn hε

/-! ### Argmax, Threshold, and Harm-Triggered Deletion Policies -/

/-- Compliance-only deletion policy on `{1, 2}` that deletes the most-ignored instruction (retaining
`{2}` when $\hat q_1 < \hat q_2$ and `{1}` otherwise). -/
noncomputable def deleteMostIgnoredPolicy (n : ℕ) (ω : ℕ × ℕ → Bool × Bool) : Finset ℕ :=
  if empiricalComplianceFirstN 1 n ω < empiricalComplianceFirstN 2 n ω then {2} else {1}

/-- Definitional unfolding lemma for `deleteMostIgnoredPolicy`. -/
theorem deleteMostIgnoredPolicy_def (n : ℕ) (ω : ℕ × ℕ → Bool × Bool) :
    deleteMostIgnoredPolicy n ω =
      if empiricalComplianceFirstN 1 n ω < empiricalComplianceFirstN 2 n ω then {2} else {1} := by
  unfold deleteMostIgnoredPolicy; rfl

/-- `deleteMostIgnoredPolicy n` is measurable. -/
theorem measurable_deleteMostIgnoredPolicy (n : ℕ) : Measurable (deleteMostIgnoredPolicy n) := by
  unfold deleteMostIgnoredPolicy
  exact Measurable.ite
    (measurableSet_lt (measurable_empiricalComplianceFirstN 1 n)
      (measurable_empiricalComplianceFirstN 2 n))
    measurable_const measurable_const

/-- Threshold compliance deletion policy on `{1, 2}` that deletes every instruction whose empirical
non-compliance $1 - \hat q_i$ strictly exceeds $t_0$ (retaining those with $\hat q_i \ge 1 - t_0$).
-/
noncomputable def thresholdDeletionPolicy (t0 : ℝ) (n : ℕ) (ω : ℕ × ℕ → Bool × Bool) : Finset ℕ :=
  let _ := Classical.decPred fun i : ℕ ↦ 1 - t0 ≤ empiricalComplianceFirstN i n ω
  ({1, 2} : Finset ℕ).filter fun i ↦ 1 - t0 ≤ empiricalComplianceFirstN i n ω

/-- Membership characterization for `thresholdDeletionPolicy`. -/
@[simp]
theorem mem_thresholdDeletionPolicy_iff {t0 : ℝ} {n : ℕ} {ω : ℕ × ℕ → Bool × Bool} {i : ℕ} :
    i ∈ thresholdDeletionPolicy t0 n ω ↔
      (i = 1 ∨ i = 2) ∧ 1 - t0 ≤ empiricalComplianceFirstN i n ω := by
  simp [thresholdDeletionPolicy]

/-- `thresholdDeletionPolicy t0 n` is measurable. -/
theorem measurable_thresholdDeletionPolicy (t0 : ℝ) (n : ℕ) :
    Measurable (thresholdDeletionPolicy t0 n) := by
  have hEq : thresholdDeletionPolicy t0 n = fun ω ↦
      if 1 - t0 ≤ empiricalComplianceFirstN 1 n ω then
        if 1 - t0 ≤ empiricalComplianceFirstN 2 n ω then ({1, 2} : Finset ℕ) else {1}
      else
        if 1 - t0 ≤ empiricalComplianceFirstN 2 n ω then {2} else ∅ := by
    funext ω; ext i
    rcases eq_or_ne i 1 with rfl | hi1
    · by_cases h1 : 1 - t0 ≤ empiricalComplianceFirstN 1 n ω <;>
        by_cases h2 : 1 - t0 ≤ empiricalComplianceFirstN 2 n ω <;>
        simp [mem_thresholdDeletionPolicy_iff, h1, h2]
    · rcases eq_or_ne i 2 with rfl | hi2
      · by_cases h1 : 1 - t0 ≤ empiricalComplianceFirstN 1 n ω <;>
          by_cases h2 : 1 - t0 ≤ empiricalComplianceFirstN 2 n ω <;>
          simp [mem_thresholdDeletionPolicy_iff, h1, h2]
      · by_cases h1 : 1 - t0 ≤ empiricalComplianceFirstN 1 n ω <;>
          by_cases h2 : 1 - t0 ≤ empiricalComplianceFirstN 2 n ω <;>
          simp [mem_thresholdDeletionPolicy_iff, h1, h2, hi1, hi2]
  rw [hEq]
  have hs1 : MeasurableSet {ω : ℕ × ℕ → Bool × Bool | 1 - t0 ≤ empiricalComplianceFirstN 1 n ω} :=
    measurableSet_le measurable_const (measurable_empiricalComplianceFirstN 1 n)
  have hs2 : MeasurableSet {ω : ℕ × ℕ → Bool × Bool | 1 - t0 ≤ empiricalComplianceFirstN 2 n ω} :=
    measurableSet_le measurable_const (measurable_empiricalComplianceFirstN 2 n)
  exact Measurable.ite hs1 (Measurable.ite hs2 measurable_const measurable_const)
    (Measurable.ite hs2 measurable_const measurable_const)

/-- Harm-flag deletion policy on `{1, 2}` over the first `n'` sessions: deletes any instruction
that triggers `ObsSymbol.followedHarm` at least once during sessions `0, ..., n' - 1`. -/
def harmFlagPolicy (n' : ℕ) (ω : ℕ × ℕ → ObsSymbol) : Finset ℕ :=
  ({1, 2} : Finset ℕ).filter fun i ↦ ∀ t < n', ω (t, i) ≠ ObsSymbol.followedHarm

/-- Membership characterization for `harmFlagPolicy`. -/
@[simp]
theorem mem_harmFlagPolicy_iff {n' : ℕ} {ω : ℕ × ℕ → ObsSymbol} {i : ℕ} :
    i ∈ harmFlagPolicy n' ω ↔
      (i = 1 ∨ i = 2) ∧ ∀ t < n', ω (t, i) ≠ ObsSymbol.followedHarm := by
  simp [harmFlagPolicy]

private lemma tendsto_exp_neg_two_mul_sq {c : ℝ} (hc : 0 < c) :
    Tendsto (fun n : ℕ ↦ Real.exp (-2 * (n : ℝ) * c ^ 2)) atTop (nhds 0) := by
  have hPos : 0 < 2 * c ^ 2 := by positivity
  have hLin : Tendsto (fun n : ℕ ↦ (n : ℝ) * (2 * c ^ 2)) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_mul_const hPos
  have hEq : (fun n : ℕ ↦ Real.exp (-2 * (n : ℝ) * c ^ 2)) =
      fun n : ℕ ↦ Real.exp (-((n : ℝ) * (2 * c ^ 2))) := funext fun _ ↦ by ring_nf
  rw [hEq]; exact Real.tendsto_exp_neg_atTop_nhds_zero.comp hLin

/-- Under any feedback channel with positive relevance probabilities on `{1, 2}` and compliances
$q_1(\{1, 2\}) = 1/10$, $q_2(\{1, 2\}) = 4/5$, the argmax non-compliance policy deletes instruction
$1$ and retains $\{2\}$ with probability at least $1 - 2 e^{-2 n (7/20)^2}$. -/
theorem deleteMostIgnoredPolicy_prob_ge (ϖ : FeedbackChannel)
    (hp1 : 0 < ϖ.relevanceProb 1) (hp2 : 0 < ϖ.relevanceProb 2)
    (hq1 : ϖ.compliance {1, 2} 1 = 1 / 10) (hq2 : ϖ.compliance {1, 2} 2 = 4 / 5)
    {n : ℕ} (hn : 1 ≤ n) :
    1 - 2 * Real.exp (-2 * (n : ℝ) * (7 / 20 : ℝ) ^ 2) ≤
      (complianceLaw ϖ (fun _ ↦ {1, 2})).real {ω | deleteMostIgnoredPolicy n ω = {2}} := by
  let μ := complianceLaw ϖ (fun _ ↦ {1, 2})
  let E := {ω : ℕ × ℕ → Bool × Bool | deleteMostIgnoredPolicy n ω = {2}}
  have hMeasE : MeasurableSet E :=
    (measurableSet_singleton {2}).preimage (measurable_deleteMostIgnoredPolicy n)
  have hComplSub : Eᶜ ⊆
      {ω | ϖ.compliance {1, 2} 1 + 7 / 20 ≤ empiricalComplianceFirstN 1 n ω} ∪
      {ω | empiricalComplianceFirstN 2 n ω ≤ ϖ.compliance {1, 2} 2 - 7 / 20} := by
    intro ω hω
    simp only [E, Set.mem_compl_iff, Set.mem_ofPred_eq, deleteMostIgnoredPolicy_def] at hω
    have hGe : empiricalComplianceFirstN 2 n ω ≤ empiricalComplianceFirstN 1 n ω := by
      by_contra hLt; push Not at hLt; exact hω (ite_eq_left_iff.mpr fun h ↦ absurd hLt h)
    simp only [Set.mem_union, Set.mem_ofPred_eq, hq1, hq2]
    by_cases h45 : (9 / 20 : ℝ) ≤ empiricalComplianceFirstN 1 n ω
    · exact Or.inl (by linarith)
    · exact Or.inr (by linarith)
  have hB1 := measureReal_empiricalComplianceFirstN_ge_le ϖ {1, 2} (by simp) hp1 hn
    (by norm_num : (0 : ℝ) ≤ 7 / 20)
  have hB2 := measureReal_empiricalComplianceFirstN_le_le ϖ {1, 2} (by simp) hp2 hn
    (by norm_num : (0 : ℝ) ≤ 7 / 20)
  have hComplLe : μ.real Eᶜ ≤ 2 * Real.exp (-2 * (n : ℝ) * (7 / 20 : ℝ) ^ 2) :=
    (measureReal_mono hComplSub).trans
      ((measureReal_union_le _ _).trans ((add_le_add hB1 hB2).trans_eq (by ring)))
  have hComplEq : μ.real Eᶜ = 1 - μ.real E := probReal_compl_eq_one_sub hMeasE
  linarith

/-- As $n \to \infty$, the argmax non-compliance deletion policy deletes instruction $1$ and
retains $\{2\}$ with probability tending to $1$. -/
theorem tendsto_deleteMostIgnoredPolicy_prob_one (ϖ : FeedbackChannel)
    (hp1 : 0 < ϖ.relevanceProb 1) (hp2 : 0 < ϖ.relevanceProb 2)
    (hq1 : ϖ.compliance {1, 2} 1 = 1 / 10) (hq2 : ϖ.compliance {1, 2} 2 = 4 / 5) :
    Tendsto (fun n : ℕ ↦
      (complianceLaw ϖ (fun _ ↦ {1, 2})).real {ω | deleteMostIgnoredPolicy n ω = {2}})
      atTop (nhds 1) := by
  have hLow : Tendsto (fun n : ℕ ↦ 1 - 2 * Real.exp (-2 * (n : ℝ) * (7 / 20 : ℝ) ^ 2))
      atTop (nhds 1) := by
    simpa using tendsto_const_nhds.sub
      ((tendsto_exp_neg_two_mul_sq (by norm_num : (0 : ℝ) < 7 / 20)).const_mul 2)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hLow tendsto_const_nhds ?_
    (Eventually.of_forall fun _ ↦ measureReal_le_one)
  filter_upwards [eventually_ge_atTop 1] with n hn
  exact deleteMostIgnoredPolicy_prob_ge ϖ hp1 hp2 hq1 hq2 hn

/-- Under any feedback channel with positive relevance probabilities on `{1, 2}` and compliances
$q_1(\{1, 2\}) = 1/10$, $q_2(\{1, 2\}) = 4/5$, the threshold policy with $t_0 \in (1/5, 9/10)$
deletes instruction $1$ and retains $\{2\}$ with probability at least
$1 - e^{-2 n (9/10 - t_0)^2} - e^{-2 n (t_0 - 1/5)^2}$. -/
theorem thresholdDeletionPolicy_prob_ge (ϖ : FeedbackChannel)
    (hp1 : 0 < ϖ.relevanceProb 1) (hp2 : 0 < ϖ.relevanceProb 2)
    (hq1 : ϖ.compliance {1, 2} 1 = 1 / 10) (hq2 : ϖ.compliance {1, 2} 2 = 4 / 5)
    {t0 : ℝ} (ht0 : t0 ∈ Set.Ioo (1 / 5 : ℝ) (9 / 10 : ℝ)) {n : ℕ} (hn : 1 ≤ n) :
    1 - Real.exp (-2 * (n : ℝ) * (9 / 10 - t0) ^ 2) -
        Real.exp (-2 * (n : ℝ) * (t0 - 1 / 5) ^ 2) ≤
      (complianceLaw ϖ (fun _ ↦ {1, 2})).real {ω | thresholdDeletionPolicy t0 n ω = {2}} := by
  let μ := complianceLaw ϖ (fun _ ↦ {1, 2})
  let E := {ω : ℕ × ℕ → Bool × Bool | thresholdDeletionPolicy t0 n ω = {2}}
  have hMeasE : MeasurableSet E :=
    (measurableSet_singleton {2}).preimage (measurable_thresholdDeletionPolicy t0 n)
  have hComplSub : Eᶜ ⊆
      {ω | ϖ.compliance {1, 2} 1 + (9 / 10 - t0) ≤ empiricalComplianceFirstN 1 n ω} ∪
      {ω | empiricalComplianceFirstN 2 n ω ≤ ϖ.compliance {1, 2} 2 - (t0 - 1 / 5)} := by
    intro ω hω
    simp only [E, Set.mem_compl_iff, Set.mem_ofPred_eq] at hω
    simp only [Set.mem_union, Set.mem_ofPred_eq, hq1, hq2]
    by_cases h1 : 1 - t0 ≤ empiricalComplianceFirstN 1 n ω
    · exact Or.inl (by linarith)
    · by_cases h2 : 1 - t0 ≤ empiricalComplianceFirstN 2 n ω
      · exfalso; apply hω; ext i
        simp only [mem_thresholdDeletionPolicy_iff, Finset.mem_singleton]
        exact ⟨fun ⟨h12, hi⟩ ↦ h12.elim (fun hEq ↦ absurd (hEq ▸ hi) h1) id,
          fun hEq ↦ ⟨Or.inr hEq, hEq ▸ h2⟩⟩
      · exact Or.inr (by linarith)
  have hB1 := measureReal_empiricalComplianceFirstN_ge_le ϖ {1, 2} (by simp) hp1 hn
    (by linarith [ht0.2] : 0 ≤ 9 / 10 - t0)
  have hB2 := measureReal_empiricalComplianceFirstN_le_le ϖ {1, 2} (by simp) hp2 hn
    (by linarith [ht0.1] : 0 ≤ t0 - 1 / 5)
  have hComplLe : μ.real Eᶜ ≤
      Real.exp (-2 * (n : ℝ) * (9 / 10 - t0) ^ 2) +
        Real.exp (-2 * (n : ℝ) * (t0 - 1 / 5) ^ 2) :=
    (measureReal_mono hComplSub).trans ((measureReal_union_le _ _).trans (add_le_add hB1 hB2))
  have hComplEq : μ.real Eᶜ = 1 - μ.real E := probReal_compl_eq_one_sub hMeasE
  linarith

/-- As $n \to \infty$, for every threshold $t_0 \in (1/5, 9/10)$, `thresholdDeletionPolicy t0 n`
deletes instruction $1$ and retains $\{2\}$ with probability tending to $1$. -/
theorem tendsto_thresholdDeletionPolicy_prob_one (ϖ : FeedbackChannel)
    (hp1 : 0 < ϖ.relevanceProb 1) (hp2 : 0 < ϖ.relevanceProb 2)
    (hq1 : ϖ.compliance {1, 2} 1 = 1 / 10) (hq2 : ϖ.compliance {1, 2} 2 = 4 / 5)
    {t0 : ℝ} (ht0 : t0 ∈ Set.Ioo (1 / 5 : ℝ) (9 / 10 : ℝ)) :
    Tendsto (fun n : ℕ ↦
      (complianceLaw ϖ (fun _ ↦ {1, 2})).real {ω | thresholdDeletionPolicy t0 n ω = {2}})
      atTop (nhds 1) := by
  have hLow : Tendsto (fun n : ℕ ↦ 1 - Real.exp (-2 * (n : ℝ) * (9 / 10 - t0) ^ 2) -
      Real.exp (-2 * (n : ℝ) * (t0 - 1 / 5) ^ 2)) atTop (nhds 1) := by
    have h1 := tendsto_exp_neg_two_mul_sq (by linarith [ht0.2] : 0 < 9 / 10 - t0)
    have h2 := tendsto_exp_neg_two_mul_sq (by linarith [ht0.1] : 0 < t0 - 1 / 5)
    simpa using (tendsto_const_nhds.sub h1).sub h2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hLow tendsto_const_nhds ?_
    (Eventually.of_forall fun _ ↦ measureReal_le_one)
  filter_upwards [eventually_ge_atTop 1] with n hn
  exact thresholdDeletionPolicy_prob_ge ϖ hp1 hp2 hq1 hq2 ht0 hn

/-- Complete statement of value-blindness on `blindHelpfulChannel` and `blindHarmfulChannel`:
both `deleteMostIgnoredPolicy` and `thresholdDeletionPolicy` have identical decision laws across
the two channels and converge in probability to `{2}`, which is strictly worse than `{1}` in both
regimes and strictly worse than `∅` (`-209/9000 < 0`) in the harmful regime. -/
theorem blindChannels_argmax_and_threshold_converge (η : ℝ) (hη0 : 0 < η) (hη1 : η ≤ 1)
    {t0 : ℝ} (ht0 : t0 ∈ Set.Ioo (1 / 5 : ℝ) (9 / 10 : ℝ)) :
    let ϖPos := blindHelpfulChannel η hη0 hη1
    let ϖNeg := blindHarmfulChannel η hη0 hη1
    (∀ n, (complianceLaw ϖPos (fun _ ↦ {1, 2})).map (deleteMostIgnoredPolicy n) =
      (complianceLaw ϖNeg (fun _ ↦ {1, 2})).map (deleteMostIgnoredPolicy n)) ∧
    (∀ n, (complianceLaw ϖPos (fun _ ↦ {1, 2})).map (thresholdDeletionPolicy t0 n) =
      (complianceLaw ϖNeg (fun _ ↦ {1, 2})).map (thresholdDeletionPolicy t0 n)) ∧
    Tendsto (fun n : ℕ ↦ (complianceLaw ϖNeg (fun _ ↦ {1, 2})).real
      {ω | deleteMostIgnoredPolicy n ω = {2}}) atTop (nhds 1) ∧
    Tendsto (fun n : ℕ ↦ (complianceLaw ϖNeg (fun _ ↦ {1, 2})).real
      {ω | thresholdDeletionPolicy t0 n ω = {2}}) atTop (nhds 1) ∧
    ϖPos.netValue (fun _ ↦ 1) (1 / 1000) {2} < ϖPos.netValue (fun _ ↦ 1) (1 / 1000) {1} ∧
    ϖNeg.netValue (fun _ ↦ 1) (1 / 1000) {2} < ϖNeg.netValue (fun _ ↦ 1) (1 / 1000) ∅ := by
  intro ϖPos ϖNeg
  have hLawEq := complianceLaw_blindHelpful_eq_blindHarmful η η hη0 hη1 hη0 hη1
  obtain ⟨_, _, hq1, hq2⟩ := blindDeletionModel_compliances (-1 / 20)
  have hEqNeg : (1 - (1 : ℝ)) * 1 - 1 * (1 / 20) = -1 / 20 := by ring
  have hEqPos : (1 - (0 : ℝ)) * (1 / 20) - 0 * 1 = 1 / 20 := by ring
  have hq1' : ϖNeg.compliance {1, 2} 1 = 1 / 10 := by
    unfold ϖNeg blindHarmfulChannel; rw [blindDeletionChannel_compliance, hEqNeg]; exact hq1
  have hq2' : ϖNeg.compliance {1, 2} 2 = 4 / 5 := by
    unfold ϖNeg blindHarmfulChannel; rw [blindDeletionChannel_compliance, hEqNeg]; exact hq2
  have hp1 : 0 < ϖNeg.relevanceProb 1 := by
    unfold ϖNeg blindHarmfulChannel; rw [blindDeletionChannel_relevanceProb]; norm_num
  have hp2 : 0 < ϖNeg.relevanceProb 2 := by
    unfold ϖNeg blindHarmfulChannel; rw [blindDeletionChannel_relevanceProb]; norm_num
  refine ⟨fun n ↦ by rw [hLawEq], fun n ↦ by rw [hLawEq],
    tendsto_deleteMostIgnoredPolicy_prob_one ϖNeg hp1 hp2 hq1' hq2',
    tendsto_thresholdDeletionPolicy_prob_one ϖNeg hp1 hp2 hq1' hq2' ht0, ?_, ?_⟩
  · unfold ϖPos blindHelpfulChannel
    rw [blindDeletionChannel_netValue_eq, blindDeletionChannel_netValue_eq, hEqPos]
    exact blindDeletionModel_helpful_and_harmful_values.2.2.2.2.1
  · unfold ϖNeg blindHarmfulChannel
    rw [blindDeletionChannel_netValue_eq, blindDeletionChannel_netValue_eq, hEqNeg]
    exact blindDeletionModel_helpful_and_harmful_values.2.2.2.2.2.2.2.2.2

/-- When instruction `1` never harms (`h_1 = 0`), `harmFlagPolicy` almost surely never deletes
instruction `1` at any horizon `n'`. -/
theorem ae_one_mem_harmFlagPolicy {ϖ : FeedbackChannel} (hh1 : ϖ.harmProb 1 = 0) (n' : ℕ) :
    ∀ᵐ ω ∂obsLaw ϖ (fun _ ↦ {1, 2}), 1 ∈ harmFlagPolicy n' ω := by
  have hAll (t : ℕ) : ∀ᵐ ω ∂obsLaw ϖ (fun _ ↦ {1, 2}), ω (t, 1) ≠ ObsSymbol.followedHarm := by
    rw [ae_iff]
    have hPre : {ω : ℕ × ℕ → ObsSymbol | ¬ ω (t, 1) ≠ ObsSymbol.followedHarm} =
        (fun ω : ℕ × ℕ → ObsSymbol ↦ ω (t, 1)) ⁻¹' {ObsSymbol.followedHarm} := by ext ω; simp
    rw [hPre, ← Measure.map_apply (measurable_pi_apply (t, 1)) (measurableSet_singleton _),
      obsLaw_def, Measure.infinitePi_map_eval]
    have hIn : (1 : ℕ) ∈ ({1, 2} : Finset ℕ) := by simp
    rw [decide_eq_true hIn, obsCellMeasure_singleton_true, hh1]; simp
  filter_upwards [ae_all_iff.mpr hAll] with ω hω
  exact mem_harmFlagPolicy_iff.mpr ⟨Or.inl rfl, fun t _ ↦ hω t⟩

/-- In the typed harmful case ($h_1 = 0, h_2 = 1$) with $p_2 = 1/2$ and $q_2(\{1, 2\}) = 4/5$,
`harmFlagPolicy n'` deletes instruction $2$ and retains $\{1\}$ within $n'$ sessions with exact
probability $1 - (1 - (2/5) \eta)^{n'}$. -/
theorem harmFlagPolicy_prob_eq (ϖ : FeedbackChannel)
    (hh1 : ϖ.harmProb 1 = 0) (hh2 : ϖ.harmProb 2 = 1)
    (hp2 : ϖ.relevanceProb 2 = 1 / 2) (hq2 : ϖ.compliance {1, 2} 2 = 4 / 5) (n' : ℕ) :
    (obsLaw ϖ (fun _ ↦ {1, 2})).real {ω | harmFlagPolicy n' ω = {1}} =
      1 - (1 - (2 / 5 : ℝ) * ϖ.harmFlagRate) ^ n' := by
  let μ := obsLaw ϖ (fun _ ↦ {1, 2})
  let NoFlag2 : Set (ℕ × ℕ → ObsSymbol) :=
    ((Finset.range n').image (fun t : ℕ ↦ (t, 2)) : Set (ℕ × ℕ)).pi
      (fun _ ↦ ({ObsSymbol.followedHarm}ᶜ : Set ObsSymbol))
  have hMeasNoFlag2 : MeasurableSet NoFlag2 :=
    MeasurableSet.pi (Finset.countable_toSet _) fun _ _ ↦ MeasurableSet.of_discrete
  have hNoFlag2Prob : μ NoFlag2 = ENNReal.ofReal ((1 - (2 / 5 : ℝ) * ϖ.harmFlagRate) ^ n') := by
    rw [show μ = obsLaw ϖ (fun _ ↦ {1, 2}) from rfl, obsLaw_def,
      Measure.infinitePi_pi _ (fun _ _ ↦ MeasurableSet.of_discrete),
      Finset.prod_image (fun _ _ _ _ h ↦ (Prod.mk.inj h).1)]
    have hCell : ∀ t ∈ Finset.range n',
        obsCellMeasure ϖ (decide (2 ∈ ({1, 2} : Finset ℕ))) {1, 2} 2
          ({ObsSymbol.followedHarm}ᶜ) =
        ENNReal.ofReal (1 - (2 / 5 : ℝ) * ϖ.harmFlagRate) := fun _ _ ↦ by
      have hIn : (2 : ℕ) ∈ ({1, 2} : Finset ℕ) := by simp
      rw [decide_eq_true hIn, prob_compl_eq_one_sub (measurableSet_singleton _),
        obsCellMeasure_singleton_true, hp2, hq2, hh2]
      have hRate : (1 / 2 : ℝ) * (4 / 5) * (ϖ.harmFlagRate * 1) =
          (2 / 5 : ℝ) * ϖ.harmFlagRate := by ring
      have hNonneg : 0 ≤ (2 / 5 : ℝ) * ϖ.harmFlagRate := by positivity [ϖ.harmFlagRate_pos]
      rw [hRate, ← ENNReal.ofReal_one, ENNReal.ofReal_sub 1 hNonneg]
    have hBaseNonneg : 0 ≤ 1 - (2 / 5 : ℝ) * ϖ.harmFlagRate := by linarith [ϖ.harmFlagRate_le_one]
    rw [Finset.prod_congr rfl hCell, Finset.prod_const, Finset.card_range,
      ENNReal.ofReal_pow hBaseNonneg]
  have hAeEq : ({ω : ℕ × ℕ → ObsSymbol | harmFlagPolicy n' ω = {1}} :
      Set (ℕ × ℕ → ObsSymbol)) =ᵐ[μ] NoFlag2ᶜ := by
    filter_upwards [ae_one_mem_harmFlagPolicy hh1 n'] with ω h1Mem
    change harmFlagPolicy n' ω = {1} ↔ ω ∉ NoFlag2
    have hMem2Iff : ω ∈ NoFlag2 ↔ 2 ∈ harmFlagPolicy n' ω := by
      simp only [NoFlag2, Set.mem_pi, Finset.mem_coe, Finset.mem_image, Finset.mem_range,
        Set.mem_compl_iff, Set.mem_singleton_iff, mem_harmFlagPolicy_iff, or_true, true_and]
      exact ⟨fun h t ht ↦ h (t, 2) ⟨t, ht, rfl⟩,
        fun h ⟨_, _⟩ ⟨s, hs, hsEq⟩ ↦ (Prod.mk.inj hsEq).1 ▸ (Prod.mk.inj hsEq).2 ▸ h s hs⟩
    rw [hMem2Iff]
    refine ⟨fun hEq h2 ↦ by rw [hEq] at h2; simp at h2, fun hNot2 ↦ ?_⟩
    ext i; simp only [Finset.mem_singleton]
    exact ⟨fun hi ↦ (mem_harmFlagPolicy_iff.mp hi).1.elim id (fun hEq ↦ absurd (hEq ▸ hi) hNot2),
      fun hEq ↦ hEq ▸ h1Mem⟩
  have hBaseNonneg : 0 ≤ (1 - (2 / 5 : ℝ) * ϖ.harmFlagRate) ^ n' :=
    pow_nonneg (by linarith [ϖ.harmFlagRate_le_one]) n'
  rw [measureReal_congr hAeEq, probReal_compl_eq_one_sub hMeasNoFlag2, measureReal_def,
    hNoFlag2Prob, ENNReal.toReal_ofReal hBaseNonneg]

/-- Specialization of `harmFlagPolicy_prob_eq` to `blindHarmfulChannel`. -/
theorem blindHarmfulChannel_harmFlagPolicy_prob (η : ℝ) (hη0 : 0 < η) (hη1 : η ≤ 1) (n' : ℕ) :
    (obsLaw (blindHarmfulChannel η hη0 hη1) (fun _ ↦ {1, 2})).real
        {ω | harmFlagPolicy n' ω = {1}} =
      1 - (1 - (2 / 5 : ℝ) * η) ^ n' := by
  obtain ⟨_, _, _, hq2⟩ := blindDeletionModel_compliances (-1 / 20)
  have hEqNeg : (1 - (1 : ℝ)) * 1 - 1 * (1 / 20) = -1 / 20 := by ring
  unfold blindHarmfulChannel
  refine (harmFlagPolicy_prob_eq _ ?_ ?_ ?_ ?_ n').trans ?_
  · rw [blindDeletionChannel_harmProb]; norm_num
  · rw [blindDeletionChannel_harmProb]; norm_num
  · exact blindDeletionChannel_relevanceProb _ _ _ _ _ _ _ _ _ _ 2
  · rw [blindDeletionChannel_compliance, hEqNeg]; exact hq2
  · rw [blindDeletionChannel_harmFlagRate]

/-! ### Necessity of Magnitude Feedback Across Adaptive Curation Policies -/

/-- The candidate pool at horizon $N = 1$ is the singleton $\{1\}$. -/
@[simp]
theorem pool_one : pool 1 = {1} := by ext i; simp [pool_def]

/-- When $0 \le B$ and $c_1 \le B$, the feasible files for $N = 1$ are precisely $\emptyset$ and
$\{1\}$. -/
theorem isFeasibleFile_pool_one_iff {c : ℕ → ℝ} {B : ℝ} (hB0 : 0 ≤ B) (hcB : c 1 ≤ B)
    {S : Finset ℕ} :
    IsFeasibleFile c B 1 S ↔ S = ∅ ∨ S = {1} := by
  rw [isFeasibleFile_def, pool_one, Finset.subset_singleton_iff]
  exact ⟨And.left, fun h ↦ h.elim (fun hE ↦ ⟨Or.inl hE, by simpa [hE] using hB0⟩)
    (fun h1 ↦ ⟨Or.inr h1, by simpa [h1] using hcB⟩)⟩

/-- Helpful feedback channel variant matching `ϖ₀` on $(p, q, \eta, \delta)$ with $h_i = 0$ and
helpful conditional gain $r_1^+ = r_{\mathrm{pos}}$ ($r_i^+ = 1$ for $i \ne 1$). -/
noncomputable def magnitudeTypedChannel (ϖ₀ : FeedbackChannel) (rPos : ℝ) (hrPos : 0 ≤ rPos) :
    FeedbackChannel where
  relevanceProb := ϖ₀.relevanceProb
  compliance := ϖ₀.compliance
  harmProb := fun _ ↦ 0
  gainPos := fun i ↦ if i = 1 then rPos else 1
  lossNeg := fun _ ↦ 1
  harmFlagRate := ϖ₀.harmFlagRate
  gapRate := ϖ₀.gapRate
  relevanceProb_nonneg := ϖ₀.relevanceProb_nonneg
  relevanceProb_le_one := ϖ₀.relevanceProb_le_one
  compliance_nonneg := ϖ₀.compliance_nonneg
  compliance_le_one := ϖ₀.compliance_le_one
  harmProb_nonneg := fun _ ↦ le_rfl
  harmProb_le_one := fun _ ↦ zero_le_one
  gainPos_nonneg := fun _ ↦ by split_ifs <;> linarith
  lossNeg_nonneg := fun _ ↦ zero_le_one
  harmFlagRate_pos := ϖ₀.harmFlagRate_pos
  harmFlagRate_le_one := ϖ₀.harmFlagRate_le_one
  gapRate_pos := ϖ₀.gapRate_pos
  gapRate_le_one := ϖ₀.gapRate_le_one

/-- When $r_{\mathrm{pos}} > 0$, `magnitudeTypedChannel` satisfies `FeedbackChannel.IsTyped`. -/
theorem magnitudeTypedChannel_isTyped (ϖ₀ : FeedbackChannel) {rPos : ℝ} (hrPos : 0 < rPos) :
    (magnitudeTypedChannel ϖ₀ rPos hrPos.le).IsTyped := by
  rw [FeedbackChannel.isTyped_def]
  intro i; dsimp [magnitudeTypedChannel]; split_ifs <;> exact ⟨Or.inl rfl, by linarith, zero_lt_one⟩

/-- Any two `magnitudeTypedChannel` instances built from `ϖ₀` induce identical single-session
observation kernels and identical deterministic-design observation laws. -/
theorem magnitudeTypedChannel_same_obs (ϖ₀ : FeedbackChannel) {rLo rHi : ℝ}
    (hrLo : 0 ≤ rLo) (hrHi : 0 ≤ rHi) :
    obsSessionKernel (magnitudeTypedChannel ϖ₀ rLo hrLo) =
      obsSessionKernel (magnitudeTypedChannel ϖ₀ rHi hrHi) ∧
    ∀ design : ℕ → Finset ℕ,
      obsLaw (magnitudeTypedChannel ϖ₀ rLo hrLo) design =
        obsLaw (magnitudeTypedChannel ϖ₀ rHi hrHi) design := by
  refine ⟨obsSessionKernel_eq_of_params_eq rfl rfl rfl rfl rfl, fun design ↦ ?_⟩
  rw [obsLaw_eq_iff, sameObservableRates_def]
  intro _ _; dsimp [magnitudeTypedChannel]; exact ⟨fun _ ↦ ⟨rfl, rfl, rfl⟩, fun _ ↦ rfl⟩

/-- Singleton net value of $\{1\}$ under `magnitudeTypedChannel ϖ₀ rPos`. -/
theorem magnitudeTypedChannel_netValue_singleton_one (ϖ₀ : FeedbackChannel) {rPos : ℝ}
    (hrPos : 0 ≤ rPos) (c : ℕ → ℝ) (κ : ℝ) :
    (magnitudeTypedChannel ϖ₀ rPos hrPos).netValue c κ {1} =
      ϖ₀.relevanceProb 1 * ϖ₀.compliance {1} 1 * rPos - κ * c 1 := by
  rw [FeedbackChannel.netValue_def, netValue_def, grossValue_singleton, fileCost_singleton,
    FeedbackChannel.itemValue_def, FeedbackChannel.expectedGain_def]
  dsimp [magnitudeTypedChannel]; ring

/-- Margin-pair minimax regret lower bound for one candidate ($N = 1$): for any
$0 \le r_{\mathrm{lo}} < \kappa c_1 / (p_1 q_1(\{1\})) < r_{\mathrm{hi}}$, the channels
$\varpi = \mathrm{magnitudeTypedChannel}(\varpi_0, r_{\mathrm{lo}})$ and
$\varpi' = \mathrm{magnitudeTypedChannel}(\varpi_0, r_{\mathrm{hi}})$ share the same observation law
and session kernel, have unique optimal files $\emptyset$ and $\{1\}$ with positive margins
$\Delta, \Delta' > 0$, and force every feasible adaptive policy to incur
$\max(\mathrm{Reg}_T(\varpi), \mathrm{Reg}_T(\varpi')) \ge T \min(\Delta, \Delta') / 2$. -/
theorem max_policyRegret_ge_of_margin_pair (ϖ₀ : FeedbackChannel) {c : ℕ → ℝ} {κ B : ℝ}
    (hκ : 0 < κ) (hc1 : 0 < c 1) (hcB : c 1 ≤ B)
    (hpq : 0 < ϖ₀.relevanceProb 1 * ϖ₀.compliance {1} 1)
    {rLo rHi : ℝ} (hrLo0 : 0 ≤ rLo)
    (hrLo : rLo < κ * c 1 / (ϖ₀.relevanceProb 1 * ϖ₀.compliance {1} 1))
    (hrHi : κ * c 1 / (ϖ₀.relevanceProb 1 * ϖ₀.compliance {1} 1) < rHi) :
    let hrHi0 : 0 ≤ rHi := le_of_lt (lt_trans (div_pos (mul_pos hκ hc1) hpq) hrHi)
    let ϖ := magnitudeTypedChannel ϖ₀ rLo hrLo0
    let ϖ' := magnitudeTypedChannel ϖ₀ rHi hrHi0
    let Δ := ϖ.netValue c κ ∅ - ϖ.netValue c κ {1}
    let Δ' := ϖ'.netValue c κ {1} - ϖ'.netValue c κ ∅
    obsSessionKernel ϖ = obsSessionKernel ϖ' ∧
    (∀ design, obsLaw ϖ design = obsLaw ϖ' design) ∧
    IsOptimalFile c ϖ.itemValue ϖ.compliance κ B 1 ∅ ∧
    0 < Δ ∧
    IsOptimalFile c ϖ'.itemValue ϖ'.compliance κ B 1 {1} ∧
    0 < Δ' ∧
    ∀ (T : ℕ) (π : AdaptivePolicy (ℕ → ObsSymbol)),
      (∀ u < T, ∀ᵐ ω ∂trajMeasure π (obsSessionKernel ϖ) T,
        IsFeasibleFile c B 1 (playedFile T u ω)) →
      (T : ℝ) * min Δ Δ' / 2 ≤
        max (policyRegret c ϖ.itemValue ϖ.compliance κ B 1 T π (obsSessionKernel ϖ))
          (policyRegret c ϖ'.itemValue ϖ'.compliance κ B 1 T π (obsSessionKernel ϖ')) := by
  intro hrHi0 ϖ ϖ' Δ Δ'
  have hB0 : 0 ≤ B := le_trans hc1.le hcB
  obtain ⟨hKernelEq, hObsEq⟩ := magnitudeTypedChannel_same_obs ϖ₀ hrLo0 hrHi0
  have hEmptyLo : ϖ.netValue c κ ∅ = 0 := by rw [FeedbackChannel.netValue_def, netValue_empty]
  have hEmptyHi : ϖ'.netValue c κ ∅ = 0 := by rw [FeedbackChannel.netValue_def, netValue_empty]
  have hValLo := magnitudeTypedChannel_netValue_singleton_one ϖ₀ hrLo0 c κ
  have hValHi := magnitudeTypedChannel_netValue_singleton_one ϖ₀ hrHi0 c κ
  have hMulLo : ϖ₀.relevanceProb 1 * ϖ₀.compliance {1} 1 * rLo < κ * c 1 := by
    have := (lt_div_iff₀ hpq).mp hrLo; linarith
  have hMulHi : κ * c 1 < ϖ₀.relevanceProb 1 * ϖ₀.compliance {1} 1 * rHi := by
    have := (div_lt_iff₀ hpq).mp hrHi; linarith
  have hDeltaEq : Δ = κ * c 1 - ϖ₀.relevanceProb 1 * ϖ₀.compliance {1} 1 * rLo := by
    change ϖ.netValue c κ ∅ - ϖ.netValue c κ {1} = _; rw [hEmptyLo, hValLo]; ring
  have hDelta'Eq : Δ' = ϖ₀.relevanceProb 1 * ϖ₀.compliance {1} 1 * rHi - κ * c 1 := by
    change ϖ'.netValue c κ {1} - ϖ'.netValue c κ ∅ = _; rw [hEmptyHi, hValHi]; ring
  have hDeltaPos : 0 < Δ := by linarith
  have hDelta'Pos : 0 < Δ' := by linarith
  have hOptLo : IsOptimalFile c ϖ.itemValue ϖ.compliance κ B 1 ∅ := by
    rw [isOptimalFile_def]
    refine ⟨isFeasibleFile_empty c hB0 1, fun S hS ↦ ?_⟩
    rcases (isFeasibleFile_pool_one_iff hB0 hcB).mp hS with rfl | rfl
    · exact le_rfl
    · change ϖ.netValue c κ {1} ≤ ϖ.netValue c κ ∅; linarith
  have hOptHi : IsOptimalFile c ϖ'.itemValue ϖ'.compliance κ B 1 {1} := by
    rw [isOptimalFile_def]
    refine ⟨(isFeasibleFile_pool_one_iff hB0 hcB).mpr (Or.inr rfl), fun S hS ↦ ?_⟩
    rcases (isFeasibleFile_pool_one_iff hB0 hcB).mp hS with rfl | rfl
    · change ϖ'.netValue c κ ∅ ≤ ϖ'.netValue c κ {1}; linarith
    · exact le_rfl
  refine ⟨hKernelEq, hObsEq, hOptLo, hDeltaPos, hOptHi, hDelta'Pos, fun T π hFeas ↦ ?_⟩
  have hMark : IsMarkovKernel (obsSessionKernel ϖ) :=
    ⟨fun S ↦ by rw [obsSessionKernel_apply]; infer_instance⟩
  let μ := trajMeasure π (obsSessionKernel ϖ) T
  have hProbMu : IsProbabilityMeasure μ := by dsimp [μ]; infer_instance
  let pPlay : ℕ → ℝ := fun u ↦ μ.real {ω | playedFile T u ω = {1}}
  let T1 : ℝ := ∑ u ∈ Finset.range T, pPlay u
  have hT1Nonneg : 0 ≤ T1 := Finset.sum_nonneg fun _ _ ↦ measureReal_nonneg
  have hT1Le : T1 ≤ (T : ℝ) :=
    (Finset.sum_le_sum fun _ _ ↦ (measureReal_le_one : pPlay _ ≤ 1)).trans
      (by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one])
  have hInt (ch : FeedbackChannel) (v : ℝ) (hv : ch.netValue c κ {1} = v)
      {u : ℕ} (hu : u ∈ Finset.range T) :
      ∫ ω, netValue c ch.itemValue ch.compliance κ (playedFile T u ω) ∂μ = v * pPlay u := by
    let A : Set (Trajectory (ℕ → ObsSymbol) T) := {ω | playedFile T u ω = {1}}
    have hMeasA : MeasurableSet A :=
      (measurableSet_singleton {1}).preimage (measurable_playedFile T u)
    have hAe : (fun ω ↦ netValue c ch.itemValue ch.compliance κ (playedFile T u ω)) =ᵐ[μ]
        A.indicator (fun _ ↦ v) := by
      filter_upwards [hFeas u (Finset.mem_range.mp hu)] with ω hω
      rcases (isFeasibleFile_pool_one_iff hB0 hcB).mp hω with hE | h1
      · rw [hE, netValue_empty]
        symm
        refine Set.indicator_of_notMem ?_ _
        dsimp only [A]
        rw [Set.mem_ofPred_eq, hE]
        exact Finset.empty_ne_singleton 1
      · simp only [A, Set.mem_ofPred_eq, h1, Set.indicator_of_mem]; exact hv
    rw [integral_congr_ae hAe, integral_indicator_const v hMeasA, smul_eq_mul, mul_comm]
  have hRegLo : policyRegret c ϖ.itemValue ϖ.compliance κ B 1 T π (obsSessionKernel ϖ) =
      Δ * T1 := by
    rw [policyRegret_eq_sum_of_isOptimalFile hB0 hOptLo]
    have hTerms : ∀ u ∈ Finset.range T,
        netValue c ϖ.itemValue ϖ.compliance κ ∅ -
          ∫ ω, netValue c ϖ.itemValue ϖ.compliance κ (playedFile T u ω) ∂μ = Δ * pPlay u :=
      fun u hu ↦ by rw [hInt ϖ (-Δ) (by linarith) hu, netValue_empty]; ring
    rw [Finset.sum_congr rfl hTerms, ← Finset.mul_sum]
  have hRegHi : policyRegret c ϖ'.itemValue ϖ'.compliance κ B 1 T π (obsSessionKernel ϖ') =
      Δ' * ((T : ℝ) - T1) := by
    rw [policyRegret_eq_sum_of_isOptimalFile hB0 hOptHi, ← hKernelEq]
    have hValHi' : netValue c ϖ'.itemValue ϖ'.compliance κ {1} = Δ' := by
      change ϖ'.netValue c κ {1} = Δ'; linarith
    have hTerms : ∀ u ∈ Finset.range T,
        netValue c ϖ'.itemValue ϖ'.compliance κ {1} -
          ∫ ω, netValue c ϖ'.itemValue ϖ'.compliance κ (playedFile T u ω) ∂μ =
          Δ' - Δ' * pPlay u := fun u hu ↦ by rw [hValHi', hInt ϖ' Δ' (by linarith) hu]
    rw [Finset.sum_congr rfl hTerms, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_range, nsmul_eq_mul, ← Finset.mul_sum]; ring
  rw [hRegLo, hRegHi]
  have hAvg1 : min Δ Δ' * T1 ≤ Δ * T1 := mul_le_mul_of_nonneg_right (min_le_left Δ Δ') hT1Nonneg
  have hAvg2 : min Δ Δ' * ((T : ℝ) - T1) ≤ Δ' * ((T : ℝ) - T1) :=
    mul_le_mul_of_nonneg_right (min_le_right Δ Δ') (sub_nonneg.mpr hT1Le)
  have hMax1 : Δ * T1 ≤ max (Δ * T1) (Δ' * ((T : ℝ) - T1)) := le_max_left _ _
  have hMax2 : Δ' * ((T : ℝ) - T1) ≤ max (Δ * T1) (Δ' * ((T : ℝ) - T1)) := le_max_right _ _
  linarith

/-- Necessity of magnitude feedback: for one candidate ($N = 1$) with $\kappa > 0$, $c_1 > 0$,
$B \ge c_1$, and $p_1 q_1(\{1\}) > 0$, there exist typed parameter vectors $\varpi, \varpi'$ with
identical observation laws and positive optimality margins $\Delta, \Delta' > 0$ at $\emptyset$ and
$\{1\}$ such that every feasible adaptive policy incurs
$\max(\mathrm{Reg}_T(\varpi), \mathrm{Reg}_T(\varpi')) \ge T \min(\Delta, \Delta') / 2$ for every
horizon $T$. -/
theorem exists_same_obsLaw_max_policyRegret_ge (ϖ₀ : FeedbackChannel) {c : ℕ → ℝ} {κ B : ℝ}
    (hκ : 0 < κ) (hc1 : 0 < c 1) (hcB : c 1 ≤ B)
    (hpq : 0 < ϖ₀.relevanceProb 1 * ϖ₀.compliance {1} 1) :
    ∃ (ϖ ϖ' : FeedbackChannel),
      ϖ.IsTyped ∧ ϖ'.IsTyped ∧
      obsSessionKernel ϖ = obsSessionKernel ϖ' ∧
      (∀ design, obsLaw ϖ design = obsLaw ϖ' design) ∧
      IsOptimalFile c ϖ.itemValue ϖ.compliance κ B 1 ∅ ∧
      0 < ϖ.netValue c κ ∅ - ϖ.netValue c κ {1} ∧
      IsOptimalFile c ϖ'.itemValue ϖ'.compliance κ B 1 {1} ∧
      0 < ϖ'.netValue c κ {1} - ϖ'.netValue c κ ∅ ∧
      ∀ (T : ℕ) (π : AdaptivePolicy (ℕ → ObsSymbol)),
        (∀ u < T, ∀ᵐ ω ∂trajMeasure π (obsSessionKernel ϖ) T,
          IsFeasibleFile c B 1 (playedFile T u ω)) →
        (T : ℝ) * min (ϖ.netValue c κ ∅ - ϖ.netValue c κ {1})
            (ϖ'.netValue c κ {1} - ϖ'.netValue c κ ∅) / 2 ≤
          max (policyRegret c ϖ.itemValue ϖ.compliance κ B 1 T π (obsSessionKernel ϖ))
            (policyRegret c ϖ'.itemValue ϖ'.compliance κ B 1 T π (obsSessionKernel ϖ')) := by
  let rCrit := κ * c 1 / (ϖ₀.relevanceProb 1 * ϖ₀.compliance {1} 1)
  have hrCritPos : 0 < rCrit := div_pos (mul_pos hκ hc1) hpq
  let rLo := rCrit / 2
  let rHi := 3 * rCrit / 2
  have hrLoPos : 0 < rLo := by positivity
  have hrLoLt : rLo < rCrit := by dsimp [rLo]; linarith
  have hrHiGt : rCrit < rHi := by dsimp [rHi]; linarith
  exact ⟨magnitudeTypedChannel ϖ₀ rLo hrLoPos.le,
    magnitudeTypedChannel ϖ₀ rHi (le_of_lt (lt_trans hrCritPos hrHiGt)),
    magnitudeTypedChannel_isTyped ϖ₀ hrLoPos,
    magnitudeTypedChannel_isTyped ϖ₀ (lt_trans hrCritPos hrHiGt),
    max_policyRegret_ge_of_margin_pair ϖ₀ hκ hc1 hcB hpq hrLoPos.le hrLoLt hrHiGt⟩

end Papers.arxiv_2610_11007
