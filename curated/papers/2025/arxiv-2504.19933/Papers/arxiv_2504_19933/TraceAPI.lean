module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Riccardo Lo Bianco, Willem van Jaarsveld,
   Jeroen Middelhuis, Luca Begnardi, Remco Dijkman, "Automated decision-making for dynamic task
   assignment at scale", arXiv:2504.19933 (v1), https://arxiv.org/abs/2504.19933. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_19933.Trace

/-!
# DTAP Trace Constructor `@[simp]` Evaluation API

Cross-module `@[simp, grind =]` evaluation lemmas for all eight `DTAPTrace` step constructors
(`init`, `caseArrival`, `planActivity`, `startActivity`, `completeActivity`, `scheduleResources`,
`completeCase`, and `advanceToHorizon`), enabling O(1) symbolic evaluation of `currentTime`,
`state`, `completed`, `terminalSegment.startTime`, `terminalHorizonReward`,
`decisionStepSegments.length`, and `episodeDecisionReturn 1` without unfolding `DTAPPath` terms.

## Main declarations

- `Papers.arxiv_2504_19933.DTAPTrace.currentTime_init`..`advanceToHorizon`,
  `Papers.arxiv_2504_19933.DTAPTrace.state_init`..`advanceToHorizon`,
  `Papers.arxiv_2504_19933.DTAPTrace.completed_init`..`advanceToHorizon`.
- `Papers.arxiv_2504_19933.DTAPTrace.startTime_terminalSegment_init`..`advanceToHorizon`.
- `Papers.arxiv_2504_19933.DTAPTrace.terminalHorizonReward_init`..`advanceToHorizon`.
- `Papers.arxiv_2504_19933.DTAPTrace.decisionStepSegments_length_planActivity`.
- `Papers.arxiv_2504_19933.DTAPTrace.episodeDecisionReturn_one_init`..`advanceToHorizon`.

## Source correspondence

Supports cross-module evaluation of `DTAPTrace` constructions for Section 4.4 of
`04_method.tex` (`arXiv:2504.19933v1`).

## Formalization notes

See `README.md#formalization-notes`.
-/

public section
noncomputable section

namespace Papers.arxiv_2504_19933

section TraceEvalAPI
variable {M : Type*} {L : Type*} [Fintype M] [Fintype L] [DecidableEq (DTAPCase L)]
  {P : DTAPInstance M L}

@[simp, grind =] lemma DTAPTrace.currentTime_init (M₀ : Set M) :
    (DTAPTrace.init (P := P) M₀).currentTime = 0 := by
  rw [DTAPTrace.init_def]

@[simp, grind =] lemma DTAPTrace.state_init (M₀ : Set M) :
    (DTAPTrace.init (P := P) M₀).state = DTAPState.initial M₀ := by
  rw [DTAPTrace.init_def]

@[simp, grind =] lemma DTAPTrace.completed_init (M₀ : Set M) :
    (DTAPTrace.init (P := P) M₀).completed = 0 := by
  rw [DTAPTrace.init_def]

@[simp, grind =] lemma DTAPTrace.currentTime_caseArrival (tr : DTAPTrace P) (τ' : ℝ)
    (c : DTAPCase L) (hτ : tr.currentTime ≤ τ') (hact : c.activity = P.startAct)
    (harr : c.arrivalTime = τ') :
    (tr.caseArrival τ' c hτ hact harr).currentTime = τ' := by
  rw [DTAPTrace.caseArrival_def]

@[simp, grind =] lemma DTAPTrace.state_caseArrival (tr : DTAPTrace P) (τ' : ℝ)
    (c : DTAPCase L) (hτ : tr.currentTime ≤ τ') (hact : c.activity = P.startAct)
    (harr : c.arrivalTime = τ') :
    (tr.caseArrival τ' c hτ hact harr).state = tr.state.caseArrival c := by
  rw [DTAPTrace.caseArrival_def]

@[simp, grind =] lemma DTAPTrace.completed_caseArrival (tr : DTAPTrace P) (τ' : ℝ)
    (c : DTAPCase L) (hτ : tr.currentTime ≤ τ') (hact : c.activity = P.startAct)
    (harr : c.arrivalTime = τ') :
    (tr.caseArrival τ' c hτ hact harr).completed = tr.completed := by
  rw [DTAPTrace.caseArrival_def]

@[simp, grind =] lemma DTAPTrace.currentTime_planActivity (tr : DTAPTrace P) (m : M)
    (c : DTAPCase L) (hfeas : tr.state.IsFeasibleCaseAssignment P m c) :
    (tr.planActivity m c hfeas).currentTime = tr.currentTime := by
  rw [DTAPTrace.planActivity_def]

@[simp, grind =] lemma DTAPTrace.state_planActivity (tr : DTAPTrace P) (m : M)
    (c : DTAPCase L) (hfeas : tr.state.IsFeasibleCaseAssignment P m c) :
    (tr.planActivity m c hfeas).state = tr.state.planActivity m c := by
  rw [DTAPTrace.planActivity_def]

@[simp, grind =] lemma DTAPTrace.completed_planActivity (tr : DTAPTrace P) (m : M)
    (c : DTAPCase L) (hfeas : tr.state.IsFeasibleCaseAssignment P m c) :
    (tr.planActivity m c hfeas).completed = tr.completed := by
  rw [DTAPTrace.planActivity_def]

@[simp, grind =] lemma DTAPTrace.currentTime_startActivity (tr : DTAPTrace P)
    (b : DTAPAssignment M L) (hm : b.resource ∈ tr.state.busyResources)
    (hc : b.taskCase ∈ tr.state.busyCases) (hcomp : tr.currentTime ≤ b.completionTime) :
    (tr.startActivity b hm hc hcomp).currentTime = tr.currentTime := by
  rw [DTAPTrace.startActivity_def]

@[simp, grind =] lemma DTAPTrace.state_startActivity (tr : DTAPTrace P)
    (b : DTAPAssignment M L) (hm : b.resource ∈ tr.state.busyResources)
    (hc : b.taskCase ∈ tr.state.busyCases) (hcomp : tr.currentTime ≤ b.completionTime) :
    (tr.startActivity b hm hc hcomp).state = tr.state.startActivity b := by
  rw [DTAPTrace.startActivity_def]

@[simp, grind =] lemma DTAPTrace.completed_startActivity (tr : DTAPTrace P)
    (b : DTAPAssignment M L) (hm : b.resource ∈ tr.state.busyResources)
    (hc : b.taskCase ∈ tr.state.busyCases) (hcomp : tr.currentTime ≤ b.completionTime) :
    (tr.startActivity b hm hc hcomp).completed = tr.completed := by
  rw [DTAPTrace.startActivity_def]

@[simp, grind =] lemma DTAPTrace.currentTime_completeActivity (tr : DTAPTrace P) (τ' : ℝ)
    (b : DTAPAssignment M L) (r : Bool) (l' : L) (hτ : tr.currentTime ≤ τ')
    (hb : b ∈ tr.state.assignments) (hc : b.taskCase ∈ tr.state.busyCases)
    (htime : b.completionTime = τ') (hsupp : l' ∈ (P.fTrans b.taskCase.activity).support)
    (hne : l' ≠ P.endAct) :
    (tr.completeActivity τ' b r l' hτ hb hc htime hsupp hne).currentTime = τ' := by
  rw [DTAPTrace.completeActivity_def]

@[simp, grind =] lemma DTAPTrace.state_completeActivity (tr : DTAPTrace P) (τ' : ℝ)
    (b : DTAPAssignment M L) (r : Bool) (l' : L) (hτ : tr.currentTime ≤ τ')
    (hb : b ∈ tr.state.assignments) (hc : b.taskCase ∈ tr.state.busyCases)
    (htime : b.completionTime = τ') (hsupp : l' ∈ (P.fTrans b.taskCase.activity).support)
    (hne : l' ≠ P.endAct) :
    (tr.completeActivity τ' b r l' hτ hb hc htime hsupp hne).state =
      tr.state.completeActivity b r l' := by
  rw [DTAPTrace.completeActivity_def]

@[simp, grind =] lemma DTAPTrace.completed_completeActivity (tr : DTAPTrace P) (τ' : ℝ)
    (b : DTAPAssignment M L) (r : Bool) (l' : L) (hτ : tr.currentTime ≤ τ')
    (hb : b ∈ tr.state.assignments) (hc : b.taskCase ∈ tr.state.busyCases)
    (htime : b.completionTime = τ') (hsupp : l' ∈ (P.fTrans b.taskCase.activity).support)
    (hne : l' ≠ P.endAct) :
    (tr.completeActivity τ' b r l' hτ hb hc htime hsupp hne).completed = tr.completed := by
  rw [DTAPTrace.completeActivity_def]

@[simp, grind =] lemma DTAPTrace.currentTime_scheduleResources (tr : DTAPTrace P) (τ' : ℝ)
    (M_new : Set M) (hτ : tr.currentTime ≤ τ') (hdisj : Disjoint M_new tr.state.busyResources) :
    (tr.scheduleResources τ' M_new hτ hdisj).currentTime = τ' := by
  rw [DTAPTrace.scheduleResources_def]

@[simp, grind =] lemma DTAPTrace.state_scheduleResources (tr : DTAPTrace P) (τ' : ℝ)
    (M_new : Set M) (hτ : tr.currentTime ≤ τ') (hdisj : Disjoint M_new tr.state.busyResources) :
    (tr.scheduleResources τ' M_new hτ hdisj).state = tr.state.scheduleResources M_new := by
  rw [DTAPTrace.scheduleResources_def]

@[simp, grind =] lemma DTAPTrace.completed_scheduleResources (tr : DTAPTrace P) (τ' : ℝ)
    (M_new : Set M) (hτ : tr.currentTime ≤ τ') (hdisj : Disjoint M_new tr.state.busyResources) :
    (tr.scheduleResources τ' M_new hτ hdisj).completed = tr.completed := by
  rw [DTAPTrace.scheduleResources_def]

@[simp, grind =] lemma DTAPTrace.currentTime_completeCase (tr : DTAPTrace P) (τ' : ℝ)
    (b : DTAPAssignment M L) (r : Bool) (hτ : tr.currentTime ≤ τ')
    (hb : b ∈ tr.state.assignments) (hc : b.taskCase ∈ tr.state.busyCases)
    (htime : b.completionTime = τ') (hend : P.endAct ∈ (P.fTrans b.taskCase.activity).support) :
    (tr.completeCase τ' b r hτ hb hc htime hend).currentTime = τ' := by
  rw [DTAPTrace.completeCase_def]

@[simp, grind =] lemma DTAPTrace.state_completeCase (tr : DTAPTrace P) (τ' : ℝ)
    (b : DTAPAssignment M L) (r : Bool) (hτ : tr.currentTime ≤ τ')
    (hb : b ∈ tr.state.assignments) (hc : b.taskCase ∈ tr.state.busyCases)
    (htime : b.completionTime = τ') (hend : P.endAct ∈ (P.fTrans b.taskCase.activity).support) :
    (tr.completeCase τ' b r hτ hb hc htime hend).state = tr.state.completeCase b r := by
  rw [DTAPTrace.completeCase_def]

@[simp, grind =] lemma DTAPTrace.completed_completeCase (tr : DTAPTrace P) (τ' : ℝ)
    (b : DTAPAssignment M L) (r : Bool) (hτ : tr.currentTime ≤ τ')
    (hb : b ∈ tr.state.assignments) (hc : b.taskCase ∈ tr.state.busyCases)
    (htime : b.completionTime = τ') (hend : P.endAct ∈ (P.fTrans b.taskCase.activity).support) :
    (tr.completeCase τ' b r hτ hb hc htime hend).completed =
      ⟨b.taskCase, τ'⟩ ::ₘ tr.completed := by
  rw [DTAPTrace.completeCase_def]

@[simp, grind =] lemma DTAPTrace.currentTime_advanceToHorizon (tr : DTAPTrace P) (τ' : ℝ)
    (hτ : tr.currentTime ≤ τ') :
    (tr.advanceToHorizon τ' hτ).currentTime = τ' := by
  rw [DTAPTrace.advanceToHorizon_def]

@[simp, grind =] lemma DTAPTrace.state_advanceToHorizon (tr : DTAPTrace P) (τ' : ℝ)
    (hτ : tr.currentTime ≤ τ') :
    (tr.advanceToHorizon τ' hτ).state = tr.state := by
  rw [DTAPTrace.advanceToHorizon_def]

@[simp, grind =] lemma DTAPTrace.completed_advanceToHorizon (tr : DTAPTrace P) (τ' : ℝ)
    (hτ : tr.currentTime ≤ τ') :
    (tr.advanceToHorizon τ' hτ).completed = tr.completed := by
  rw [DTAPTrace.advanceToHorizon_def]

@[simp, grind =] lemma DTAPTrace.startTime_terminalSegment_init (M₀ : Set M) :
    (DTAPTrace.init (P := P) M₀).terminalSegment.startTime = 0 := by
  rw [DTAPTrace.terminalSegment_init, TransitionSegment.startTime_singleton]

@[simp, grind =] lemma DTAPTrace.startTime_terminalSegment_caseArrival (tr : DTAPTrace P)
    (τ' : ℝ) (c : DTAPCase L) (hτ : tr.currentTime ≤ τ') (hact : c.activity = P.startAct)
    (harr : c.arrivalTime = τ') :
    (tr.caseArrival τ' c hτ hact harr).terminalSegment.startTime =
      tr.terminalSegment.startTime := by
  rw [DTAPTrace.terminalSegment_caseArrival, TransitionSegment.startTime_snoc]

@[simp, grind =] lemma DTAPTrace.startTime_terminalSegment_planActivity (tr : DTAPTrace P)
    (m : M) (c : DTAPCase L) (hfeas : tr.state.IsFeasibleCaseAssignment P m c) :
    (tr.planActivity m c hfeas).terminalSegment.startTime = tr.currentTime := by
  rw [DTAPTrace.terminalSegment_planActivity, TransitionSegment.startTime_singleton]

@[simp, grind =] lemma DTAPTrace.startTime_terminalSegment_startActivity (tr : DTAPTrace P)
    (b : DTAPAssignment M L) (hm : b.resource ∈ tr.state.busyResources)
    (hc : b.taskCase ∈ tr.state.busyCases) (hcomp : tr.currentTime ≤ b.completionTime) :
    (tr.startActivity b hm hc hcomp).terminalSegment.startTime =
      tr.terminalSegment.startTime := by
  rw [DTAPTrace.terminalSegment_startActivity, TransitionSegment.startTime_snoc]

@[simp, grind =] lemma DTAPTrace.startTime_terminalSegment_completeActivity (tr : DTAPTrace P)
    (τ' : ℝ) (b : DTAPAssignment M L) (r : Bool) (l' : L) (hτ : tr.currentTime ≤ τ')
    (hb : b ∈ tr.state.assignments) (hc : b.taskCase ∈ tr.state.busyCases)
    (htime : b.completionTime = τ') (hsupp : l' ∈ (P.fTrans b.taskCase.activity).support)
    (hne : l' ≠ P.endAct) :
    (tr.completeActivity τ' b r l' hτ hb hc htime hsupp hne).terminalSegment.startTime =
      tr.terminalSegment.startTime := by
  rw [DTAPTrace.terminalSegment_completeActivity, TransitionSegment.startTime_snoc]

@[simp, grind =] lemma DTAPTrace.startTime_terminalSegment_scheduleResources (tr : DTAPTrace P)
    (τ' : ℝ) (M_new : Set M) (hτ : tr.currentTime ≤ τ')
    (hdisj : Disjoint M_new tr.state.busyResources) :
    (tr.scheduleResources τ' M_new hτ hdisj).terminalSegment.startTime =
      tr.terminalSegment.startTime := by
  rw [DTAPTrace.terminalSegment_scheduleResources, TransitionSegment.startTime_snoc]

@[simp, grind =] lemma DTAPTrace.startTime_terminalSegment_completeCase (tr : DTAPTrace P)
    (τ' : ℝ) (b : DTAPAssignment M L) (r : Bool) (hτ : tr.currentTime ≤ τ')
    (hb : b ∈ tr.state.assignments) (hc : b.taskCase ∈ tr.state.busyCases)
    (htime : b.completionTime = τ') (hend : P.endAct ∈ (P.fTrans b.taskCase.activity).support) :
    (tr.completeCase τ' b r hτ hb hc htime hend).terminalSegment.startTime =
      tr.terminalSegment.startTime := by
  rw [DTAPTrace.terminalSegment_completeCase, TransitionSegment.startTime_snoc]

@[simp, grind =] lemma DTAPTrace.startTime_terminalSegment_advanceToHorizon (tr : DTAPTrace P)
    (τ' : ℝ) (hτ : tr.currentTime ≤ τ') :
    (tr.advanceToHorizon τ' hτ).terminalSegment.startTime =
      tr.terminalSegment.startTime := by
  rw [DTAPTrace.terminalSegment_advanceToHorizon, TransitionSegment.startTime_snoc]

@[simp, grind =] lemma DTAPTrace.terminalHorizonReward_init (M₀ : Set M) :
    (DTAPTrace.init (P := P) M₀).terminalHorizonReward = 0 := by
  rw [DTAPTrace.terminalHorizonReward_def, DTAPTrace.terminalSegment_init,
    TransitionSegment.decisionReward_singleton]

@[simp, grind =] lemma DTAPTrace.terminalHorizonReward_caseArrival (tr : DTAPTrace P) (τ' : ℝ)
    (c : DTAPCase L) (hτ : tr.currentTime ≤ τ') (hact : c.activity = P.startAct)
    (harr : c.arrivalTime = τ') :
    (tr.caseArrival τ' c hτ hact harr).terminalHorizonReward =
      tr.terminalHorizonReward - (tr.state.systemCaseCount : ℝ) * (τ' - tr.currentTime) := by
  rw [DTAPTrace.terminalHorizonReward_def, DTAPTrace.terminalSegment_caseArrival,
    TransitionSegment.decisionReward_snoc, DTAPTrace.endState_terminalSegment,
    DTAPTrace.endTime_terminalSegment, DTAPTrace.terminalHorizonReward_def]

@[simp, grind =] lemma DTAPTrace.terminalHorizonReward_planActivity (tr : DTAPTrace P) (m : M)
    (c : DTAPCase L) (hfeas : tr.state.IsFeasibleCaseAssignment P m c) :
    (tr.planActivity m c hfeas).terminalHorizonReward = 0 := by
  rw [DTAPTrace.terminalHorizonReward_def, DTAPTrace.terminalSegment_planActivity,
    TransitionSegment.decisionReward_singleton]

@[simp, grind =] lemma DTAPTrace.terminalHorizonReward_startActivity (tr : DTAPTrace P)
    (b : DTAPAssignment M L) (hm : b.resource ∈ tr.state.busyResources)
    (hc : b.taskCase ∈ tr.state.busyCases) (hcomp : tr.currentTime ≤ b.completionTime) :
    (tr.startActivity b hm hc hcomp).terminalHorizonReward = tr.terminalHorizonReward := by
  rw [DTAPTrace.terminalHorizonReward_def, DTAPTrace.terminalSegment_startActivity,
    TransitionSegment.decisionReward_snoc, DTAPTrace.endTime_terminalSegment, sub_self, mul_zero,
    sub_zero, DTAPTrace.terminalHorizonReward_def]

@[simp, grind =] lemma DTAPTrace.terminalHorizonReward_completeActivity (tr : DTAPTrace P)
    (τ' : ℝ) (b : DTAPAssignment M L) (r : Bool) (l' : L) (hτ : tr.currentTime ≤ τ')
    (hb : b ∈ tr.state.assignments) (hc : b.taskCase ∈ tr.state.busyCases)
    (htime : b.completionTime = τ') (hsupp : l' ∈ (P.fTrans b.taskCase.activity).support)
    (hne : l' ≠ P.endAct) :
    (tr.completeActivity τ' b r l' hτ hb hc htime hsupp hne).terminalHorizonReward =
      tr.terminalHorizonReward - (tr.state.systemCaseCount : ℝ) * (τ' - tr.currentTime) := by
  rw [DTAPTrace.terminalHorizonReward_def, DTAPTrace.terminalSegment_completeActivity,
    TransitionSegment.decisionReward_snoc, DTAPTrace.endState_terminalSegment,
    DTAPTrace.endTime_terminalSegment, DTAPTrace.terminalHorizonReward_def]

@[simp, grind =] lemma DTAPTrace.terminalHorizonReward_scheduleResources (tr : DTAPTrace P)
    (τ' : ℝ) (M_new : Set M) (hτ : tr.currentTime ≤ τ')
    (hdisj : Disjoint M_new tr.state.busyResources) :
    (tr.scheduleResources τ' M_new hτ hdisj).terminalHorizonReward =
      tr.terminalHorizonReward - (tr.state.systemCaseCount : ℝ) * (τ' - tr.currentTime) := by
  rw [DTAPTrace.terminalHorizonReward_def, DTAPTrace.terminalSegment_scheduleResources,
    TransitionSegment.decisionReward_snoc, DTAPTrace.endState_terminalSegment,
    DTAPTrace.endTime_terminalSegment, DTAPTrace.terminalHorizonReward_def]

@[simp, grind =] lemma DTAPTrace.terminalHorizonReward_completeCase (tr : DTAPTrace P)
    (τ' : ℝ) (b : DTAPAssignment M L) (r : Bool) (hτ : tr.currentTime ≤ τ')
    (hb : b ∈ tr.state.assignments) (hc : b.taskCase ∈ tr.state.busyCases)
    (htime : b.completionTime = τ') (hend : P.endAct ∈ (P.fTrans b.taskCase.activity).support) :
    (tr.completeCase τ' b r hτ hb hc htime hend).terminalHorizonReward =
      tr.terminalHorizonReward - (tr.state.systemCaseCount : ℝ) * (τ' - tr.currentTime) := by
  rw [DTAPTrace.terminalHorizonReward_def, DTAPTrace.terminalSegment_completeCase,
    TransitionSegment.decisionReward_snoc, DTAPTrace.endState_terminalSegment,
    DTAPTrace.endTime_terminalSegment, DTAPTrace.terminalHorizonReward_def]

@[simp, grind =] lemma DTAPTrace.terminalHorizonReward_advanceToHorizon (tr : DTAPTrace P)
    (τ' : ℝ) (hτ : tr.currentTime ≤ τ') :
    (tr.advanceToHorizon τ' hτ).terminalHorizonReward =
      tr.terminalHorizonReward - (tr.state.systemCaseCount : ℝ) * (τ' - tr.currentTime) := by
  rw [DTAPTrace.terminalHorizonReward_def, DTAPTrace.terminalSegment_advanceToHorizon,
    TransitionSegment.decisionReward_snoc, DTAPTrace.endState_terminalSegment,
    DTAPTrace.endTime_terminalSegment, DTAPTrace.terminalHorizonReward_def]

@[simp, grind =] lemma DTAPTrace.decisionStepSegments_length_planActivity (tr : DTAPTrace P)
    (m : M) (c : DTAPCase L) (hfeas : tr.state.IsFeasibleCaseAssignment P m c) :
    (tr.planActivity m c hfeas).decisionStepSegments.length =
      tr.decisionStepSegments.length + 1 := by
  rw [DTAPTrace.decisionStepSegments_planActivity, List.length_append, List.length_singleton]

@[simp, grind =] lemma DTAPTrace.episodeDecisionReturn_one_init (M₀ : Set M) :
    (DTAPTrace.init (P := P) M₀).episodeDecisionReturn 1 = 0 := by
  simp [DTAPTrace.episodeDecisionReturn_one_eq_list_sum]

@[simp, grind =] lemma DTAPTrace.episodeDecisionReturn_one_caseArrival (tr : DTAPTrace P)
    (τ' : ℝ) (c : DTAPCase L) (hτ : tr.currentTime ≤ τ') (hact : c.activity = P.startAct)
    (harr : c.arrivalTime = τ') :
    (tr.caseArrival τ' c hτ hact harr).episodeDecisionReturn 1 =
      tr.episodeDecisionReturn 1 := by
  simp [DTAPTrace.episodeDecisionReturn_one_eq_list_sum]

@[simp, grind =] lemma DTAPTrace.episodeDecisionReturn_one_planActivity (tr : DTAPTrace P)
    (m : M) (c : DTAPCase L) (hfeas : tr.state.IsFeasibleCaseAssignment P m c) :
    (tr.planActivity m c hfeas).episodeDecisionReturn 1 =
      tr.episodeDecisionReturn 1 + tr.terminalHorizonReward := by
  rw [DTAPTrace.episodeDecisionReturn_one_eq_list_sum, DTAPTrace.decisionStepSegments_planActivity,
    List.map_append, List.sum_append, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    add_zero, TransitionSegment.decisionReward_snoc, DTAPTrace.endTime_terminalSegment, sub_self,
    mul_zero, sub_zero, ← DTAPTrace.episodeDecisionReturn_one_eq_list_sum,
    ← DTAPTrace.terminalHorizonReward_def]

@[simp, grind =] lemma DTAPTrace.episodeDecisionReturn_one_startActivity (tr : DTAPTrace P)
    (b : DTAPAssignment M L) (hm : b.resource ∈ tr.state.busyResources)
    (hc : b.taskCase ∈ tr.state.busyCases) (hcomp : tr.currentTime ≤ b.completionTime) :
    (tr.startActivity b hm hc hcomp).episodeDecisionReturn 1 = tr.episodeDecisionReturn 1 := by
  simp [DTAPTrace.episodeDecisionReturn_one_eq_list_sum]

@[simp, grind =] lemma DTAPTrace.episodeDecisionReturn_one_completeActivity (tr : DTAPTrace P)
    (τ' : ℝ) (b : DTAPAssignment M L) (r : Bool) (l' : L) (hτ : tr.currentTime ≤ τ')
    (hb : b ∈ tr.state.assignments) (hc : b.taskCase ∈ tr.state.busyCases)
    (htime : b.completionTime = τ') (hsupp : l' ∈ (P.fTrans b.taskCase.activity).support)
    (hne : l' ≠ P.endAct) :
    (tr.completeActivity τ' b r l' hτ hb hc htime hsupp hne).episodeDecisionReturn 1 =
      tr.episodeDecisionReturn 1 := by
  simp [DTAPTrace.episodeDecisionReturn_one_eq_list_sum]

@[simp, grind =] lemma DTAPTrace.episodeDecisionReturn_one_scheduleResources (tr : DTAPTrace P)
    (τ' : ℝ) (M_new : Set M) (hτ : tr.currentTime ≤ τ')
    (hdisj : Disjoint M_new tr.state.busyResources) :
    (tr.scheduleResources τ' M_new hτ hdisj).episodeDecisionReturn 1 =
      tr.episodeDecisionReturn 1 := by
  simp [DTAPTrace.episodeDecisionReturn_one_eq_list_sum]

@[simp, grind =] lemma DTAPTrace.episodeDecisionReturn_one_completeCase (tr : DTAPTrace P)
    (τ' : ℝ) (b : DTAPAssignment M L) (r : Bool) (hτ : tr.currentTime ≤ τ')
    (hb : b ∈ tr.state.assignments) (hc : b.taskCase ∈ tr.state.busyCases)
    (htime : b.completionTime = τ') (hend : P.endAct ∈ (P.fTrans b.taskCase.activity).support) :
    (tr.completeCase τ' b r hτ hb hc htime hend).episodeDecisionReturn 1 =
      tr.episodeDecisionReturn 1 := by
  simp [DTAPTrace.episodeDecisionReturn_one_eq_list_sum]

@[simp, grind =] lemma DTAPTrace.episodeDecisionReturn_one_advanceToHorizon (tr : DTAPTrace P)
    (τ' : ℝ) (hτ : tr.currentTime ≤ τ') :
    (tr.advanceToHorizon τ' hτ).episodeDecisionReturn 1 = tr.episodeDecisionReturn 1 := by
  simp [DTAPTrace.episodeDecisionReturn_one_eq_list_sum]

end TraceEvalAPI

end Papers.arxiv_2504_19933
