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

public import Papers.arxiv_2504_19933.Reward

/-!
# Horizon-Boundary Counterexample and Multi-Case Truncation Witnesses on `loanProcessDTAP`

Constructs concrete `loanProcessDTAP` execution traces exercising the Theorem 1
(Eq. (4)) horizon-boundary analysis from
`Papers.arxiv_2504_19933.Reward` strictly via the public `DTAPTrace` constructor and `@[simp]`
evaluation APIs:

- `counterexampleEpisode`: single-case (`C_max = 1`) trace ending at `τ_max = 10` whose final
  decision `t_max = 1` occurs at `θ_1 = 4 < 10`, with completion durations equal to exact mean
  `μ_{(l,1)} = 3` and completion at `τ = 7`, witnessing `R_{t_max} = -3 ≠ -6 = - C_max * W`.
- `atHorizonEpisode`: trace whose final decision occurs at `τ_max = 10`, directly instantiating
  `DTAPTrace.episodeDecisionReturn_one_eq_of_lastDecision_at_horizon`.
- `truncatedMultiCaseEpisode`: multi-case trace reaching `τ_max = 10` with simultaneously nonempty
  completed, active, and busy case multisets (`C_max = 3`, `W = 10/3`).

## Main declarations

- `Papers.arxiv_2504_19933.counterexampleEpisode`,
  `Papers.arxiv_2504_19933.counterexampleEpisode_episodeDecisionReturn_one_ne`.
- `Papers.arxiv_2504_19933.atHorizonEpisode`,
  `Papers.arxiv_2504_19933.atHorizonEpisode_eq_neg_mul_avgCycleTime`.
- `Papers.arxiv_2504_19933.truncatedMultiCaseEpisode`,
  `Papers.arxiv_2504_19933.truncatedMultiCaseEpisode_nonempty_all_and_cycleTime`.

## Source correspondence

Corresponds to `04_method.tex` (`arXiv:2504.19933v1`,
Section 4.4, Theorem 1, Eq. (4)).

## Formalization notes

Constructs `counterexampleEpisode` and proves `counterexampleEpisode_episodeDecisionReturn_one_ne`
disproving unadjusted Eq. (4) when `θ_{t_max} < τ_max`.
-/

public section
noncomputable section

namespace Papers.arxiv_2504_19933

/-! ### 1. Horizon-Boundary Counterexample Episode (`R_{t_max} = -3 ≠ -6 = - C_max * W`) -/

private abbrev loanCaseZero : DTAPCase (Fin 3) := ⟨0, 1, 0⟩
private abbrev loanAssignStageZero : DTAPAssignment (Fin 2) (Fin 3) := ⟨1, loanCaseZero, 4⟩
private abbrev loanAssignStageOne : DTAPAssignment (Fin 2) (Fin 3) :=
  ⟨1, loanCaseZero.withActivity 1, 7⟩

private def ce0 : DTAPTrace loanProcessDTAP :=
  DTAPTrace.init (P := loanProcessDTAP) Set.univ

private lemma ce0_time : ce0.currentTime = 0 := by simp [ce0]
private lemma ce0_state : ce0.state = DTAPState.initial Set.univ := by simp [ce0]

private def ce1 : DTAPTrace loanProcessDTAP :=
  ce0.caseArrival 1 loanCaseZero (by rw [ce0_time]; norm_num) (by simp) rfl

private lemma ce1_time : ce1.currentTime = 1 := by simp [ce1]
private lemma ce1_state : ce1.state = ce0.state.caseArrival loanCaseZero := by simp [ce1]

private def ce2 : DTAPTrace loanProcessDTAP :=
  ce1.planActivity 1 loanCaseZero
    (by rw [ce1_state, ce0_state]; simp [DTAPState.isFeasibleCaseAssignment_iff])

private lemma ce2_time : ce2.currentTime = 1 := by simp [ce2, ce1_time]
private lemma ce2_state : ce2.state = ce1.state.planActivity 1 loanCaseZero := by simp [ce2]

private def ce3 : DTAPTrace loanProcessDTAP :=
  ce2.startActivity loanAssignStageZero
    (by rw [ce2_state, ce1_state, ce0_state]; simp)
    (by rw [ce2_state]; simp)
    (by rw [ce2_time]; norm_num)

private lemma ce3_time : ce3.currentTime = 1 := by simp [ce3, ce2_time]
private lemma ce3_state : ce3.state = ce2.state.startActivity loanAssignStageZero := by
  simp [ce3]

private def ce4 : DTAPTrace loanProcessDTAP :=
  ce3.completeActivity 4 loanAssignStageZero true 1
    (by rw [ce3_time]; norm_num)
    (by rw [ce3_state]; simp)
    (by rw [ce3_state, ce2_state]; simp)
    rfl (by simp) (by simp)

private lemma ce4_time : ce4.currentTime = 4 := by simp [ce4]
private lemma ce4_state : ce4.state = ce3.state.completeActivity loanAssignStageZero true 1 := by
  simp [ce4]

private def ce5 : DTAPTrace loanProcessDTAP :=
  ce4.planActivity 1 (loanCaseZero.withActivity 1) (by
    rw [ce4_state, ce3_state, ce2_state, ce1_state, ce0_state]
    simp [DTAPState.isFeasibleCaseAssignment_iff])

private lemma ce5_time : ce5.currentTime = 4 := by simp [ce5, ce4_time]
private lemma ce5_state : ce5.state = ce4.state.planActivity 1 (loanCaseZero.withActivity 1) := by
  simp [ce5]

private def ce6 : DTAPTrace loanProcessDTAP :=
  ce5.startActivity loanAssignStageOne
    (by rw [ce5_state, ce4_state, ce3_state, ce2_state, ce1_state, ce0_state]; simp)
    (by rw [ce5_state]; simp)
    (by rw [ce5_time]; norm_num)

private lemma ce6_time : ce6.currentTime = 4 := by simp [ce6, ce5_time]
private lemma ce6_state : ce6.state = ce5.state.startActivity loanAssignStageOne := by
  simp [ce6]

private def ce7 : DTAPTrace loanProcessDTAP :=
  ce6.completeCase 7 loanAssignStageOne true
    (by rw [ce6_time]; norm_num)
    (by rw [ce6_state]; simp)
    (by rw [ce6_state, ce5_state]; simp)
    rfl (by simp)

private lemma ce7_time : ce7.currentTime = 7 := by simp [ce7]

/-- Explicit valid episode trace on `loanProcessDTAP` (`τ_max = 10`, initially empty case queues
with active resource pool `Set.univ` of size `2 = calendar 0`, eager decisions upon every arrival
and activity completion, and completion durations equal to exact mean `μ_{(l,1)} = 3`)
demonstrating that when the last decision `t_max = 1` occurs at `θ_1 = 4 < 10`, case completion at
`τ = 7` contributes `-3` to `terminalHorizonReward`, so `R_{t_max} = -3 ≠ -6 = - C_max * W`. -/
def counterexampleEpisode : DTAPTrace loanProcessDTAP :=
  ce7.advanceToHorizon 10 (by rw [ce7_time]; norm_num)

/-- Both assignment durations (`4 - 1 = 3` and `7 - 4 = 3`) in `counterexampleEpisode` equal the
exact mean completion times `μ_{(0,1)} = 3` and `μ_{(1,1)} = 3` of `loanProcessDTAP`. -/
theorem counterexampleEpisode_durations_eq_compMean :
    loanProcessDTAP.compMean ⟨(0, 1), by simp⟩ = 4 - 1 ∧
      loanProcessDTAP.compMean ⟨(1, 1), by simp⟩ = 7 - 4 := by
  simp
  norm_num

/-- `counterexampleEpisode` runs to the full horizon `τ_max = 10` of `loanProcessDTAP`. -/
theorem counterexampleEpisode_currentTime :
    counterexampleEpisode.currentTime = loanProcessDTAP.horizon := by
  simp [counterexampleEpisode]

/-- `counterexampleEpisode` takes `2` assignment decisions (`t = 0` at `τ = 1` and `t_max = 1` at
`τ = 4 < 10`). -/
theorem counterexampleEpisode_decisionStepSegments_length :
    counterexampleEpisode.decisionStepSegments.length = 2 := by
  simp [counterexampleEpisode, ce7, ce6, ce5, ce4, ce3, ce2, ce1, ce0]

/-- The final decision `t_max = 1` in `counterexampleEpisode` occurs strictly before `τ_max = 10`.
-/
theorem counterexampleEpisode_lastDecision_lt_horizon :
    counterexampleEpisode.terminalSegment.startTime < loanProcessDTAP.horizon := by
  simp [counterexampleEpisode, ce7, ce6, ce5, ce4_time]
  norm_num

/-- Exactly one case (`C_max = 1`) enters the system in `counterexampleEpisode`. -/
theorem counterexampleEpisode_totalEnteredCases :
    counterexampleEpisode.totalEnteredCases = 1 := by
  simp [DTAPTrace.totalEnteredCases_def, counterexampleEpisode, ce7, ce6, ce5, ce4, ce3, ce2, ce1,
    ce0]

/-- The single case in `counterexampleEpisode` arrives at `τ = 1` and completes at `τ = 7`, giving
average cycle time `W = 6`. -/
theorem counterexampleEpisode_avgCycleTime :
    counterexampleEpisode.avgCycleTime = 6 := by
  rw [DTAPTrace.avgCycleTime_def, DTAPTrace.totalCycleTime_def,
    counterexampleEpisode_totalEnteredCases]
  simp [counterexampleEpisode, ce7, ce6, ce5, ce4, ce3, ce2, ce1, ce0]
  norm_num

/-- Undiscounted sum of decision-step rewards in `counterexampleEpisode` equals `R_{t_max} = -3`. -/
theorem counterexampleEpisode_episodeDecisionReturn_one :
    counterexampleEpisode.episodeDecisionReturn 1 = -3 := by
  simp [counterexampleEpisode, ce7, ce6, ce5, ce4, ce3, ce2, ce1, ce0]
  norm_num

/-- Post-`t_max` horizon flush reward in `counterexampleEpisode` equals `-3` (covering `[4, 7]`). -/
theorem counterexampleEpisode_terminalHorizonReward :
    counterexampleEpisode.terminalHorizonReward = -3 := by
  simp [counterexampleEpisode, ce7, ce6, ce5, ce4, ce3, ce2, ce1, ce0]
  norm_num

/-- Counterexample to unadjusted Eq. (4) when `θ_{t_max} < τ_max`: on
`loanProcessDTAP`, `R_{t_max} = -3 ≠ -6 = - C_max * W`. -/
theorem counterexampleEpisode_episodeDecisionReturn_one_ne :
    counterexampleEpisode.episodeDecisionReturn 1 ≠
      - (counterexampleEpisode.totalEnteredCases : ℝ) * counterexampleEpisode.avgCycleTime := by
  rw [counterexampleEpisode_episodeDecisionReturn_one, counterexampleEpisode_totalEnteredCases,
    counterexampleEpisode_avgCycleTime]
  norm_num

/-! ### 2. At-Horizon Final-Decision Witness (`θ_{t_max} = τ_max`) -/

private abbrev atHorizonCase : DTAPCase (Fin 3) := ⟨0, 10, 0⟩

private def ah0 : DTAPTrace loanProcessDTAP :=
  DTAPTrace.init (P := loanProcessDTAP) Set.univ

private lemma ah0_time : ah0.currentTime = 0 := by simp [ah0]
private lemma ah0_state : ah0.state = DTAPState.initial Set.univ := by simp [ah0]

private def ah1 : DTAPTrace loanProcessDTAP :=
  ah0.caseArrival 10 atHorizonCase (by rw [ah0_time]; norm_num) (by simp) rfl

private lemma ah1_time : ah1.currentTime = 10 := by simp [ah1]
private lemma ah1_state : ah1.state = ah0.state.caseArrival atHorizonCase := by simp [ah1]

/-- Witness episode on `loanProcessDTAP` whose final assignment decision occurs at `τ_max = 10`,
verifying unadjusted `R_{t_max} = - C_max * W` via the public `DTAPTrace` API. -/
def atHorizonEpisode : DTAPTrace loanProcessDTAP :=
  ah1.planActivity 0 atHorizonCase
    (by rw [ah1_state, ah0_state]; simp [DTAPState.isFeasibleCaseAssignment_iff])

/-- For `atHorizonEpisode`, `episodeDecisionReturn_one_eq_of_lastDecision_at_horizon` directly
establishes `R_{t_max} = - C_max * W` (`= 0`) via the public `DTAPTrace` evaluation API. -/
theorem atHorizonEpisode_eq_neg_mul_avgCycleTime :
    atHorizonEpisode.episodeDecisionReturn 1 =
      - (atHorizonEpisode.totalEnteredCases : ℝ) * atHorizonEpisode.avgCycleTime := by
  refine DTAPTrace.episodeDecisionReturn_one_eq_of_lastDecision_at_horizon ?_ ?_
  · simp [atHorizonEpisode, ah1_time]
  · simp [atHorizonEpisode, ah1_time]

/-! ### 3. Multi-Case Truncation Witness (`C^c_{10} ≠ 0`, `C^a_{10} ≠ 0`, `C^b_{10} ≠ 0`) -/

private abbrev multiCaseZero : DTAPCase (Fin 3) := ⟨0, 1, 0⟩
private abbrev multiCaseOne : DTAPCase (Fin 3) := ⟨1, 6, 0⟩
private abbrev multiCaseTwo : DTAPCase (Fin 3) := ⟨2, 8, 0⟩

private abbrev multiAssignZeroA : DTAPAssignment (Fin 2) (Fin 3) := ⟨0, multiCaseZero, 3⟩
private abbrev multiAssignZeroB : DTAPAssignment (Fin 2) (Fin 3) :=
  ⟨0, multiCaseZero.withActivity 1, 5⟩
private abbrev multiAssignOne : DTAPAssignment (Fin 2) (Fin 3) := ⟨0, multiCaseOne, 12⟩

private def tmc0 : DTAPTrace loanProcessDTAP :=
  DTAPTrace.init (P := loanProcessDTAP) Set.univ

private lemma tmc0_time : tmc0.currentTime = 0 := by simp [tmc0]
private lemma tmc0_state : tmc0.state = DTAPState.initial Set.univ := by simp [tmc0]

private def tmc1 : DTAPTrace loanProcessDTAP :=
  tmc0.caseArrival 1 multiCaseZero (by rw [tmc0_time]; norm_num) (by simp) rfl

private lemma tmc1_time : tmc1.currentTime = 1 := by simp [tmc1]
private lemma tmc1_state : tmc1.state = tmc0.state.caseArrival multiCaseZero := by simp [tmc1]

private def tmc2 : DTAPTrace loanProcessDTAP :=
  tmc1.planActivity 0 multiCaseZero
    (by rw [tmc1_state, tmc0_state]; simp [DTAPState.isFeasibleCaseAssignment_iff])

private lemma tmc2_time : tmc2.currentTime = 1 := by simp [tmc2, tmc1_time]
private lemma tmc2_state : tmc2.state = tmc1.state.planActivity 0 multiCaseZero := by simp [tmc2]

private def tmc3 : DTAPTrace loanProcessDTAP :=
  tmc2.startActivity multiAssignZeroA
    (by rw [tmc2_state, tmc1_state, tmc0_state]; simp)
    (by rw [tmc2_state]; simp)
    (by rw [tmc2_time]; norm_num)

private lemma tmc3_time : tmc3.currentTime = 1 := by simp [tmc3, tmc2_time]
private lemma tmc3_state : tmc3.state = tmc2.state.startActivity multiAssignZeroA := by simp [tmc3]

private def tmc4 : DTAPTrace loanProcessDTAP :=
  tmc3.completeActivity 3 multiAssignZeroA true 1
    (by rw [tmc3_time]; norm_num)
    (by rw [tmc3_state]; simp)
    (by rw [tmc3_state, tmc2_state]; simp)
    rfl (by simp) (by simp)

private lemma tmc4_time : tmc4.currentTime = 3 := by simp [tmc4]
private lemma tmc4_state : tmc4.state = tmc3.state.completeActivity multiAssignZeroA true 1 := by
  simp [tmc4]

private def tmc5 : DTAPTrace loanProcessDTAP :=
  tmc4.scheduleResources 3 Set.univ
    (by rw [tmc4_time])
    (by rw [tmc4_state, tmc3_state, tmc2_state, tmc1_state, tmc0_state]; simp)

private lemma tmc5_time : tmc5.currentTime = 3 := by simp [tmc5]
private lemma tmc5_state : tmc5.state = tmc4.state.scheduleResources Set.univ := by simp [tmc5]

private def tmc6 : DTAPTrace loanProcessDTAP :=
  tmc5.planActivity 0 (multiCaseZero.withActivity 1)
    (by rw [tmc5_state, tmc4_state]; simp [DTAPState.isFeasibleCaseAssignment_iff])

private lemma tmc6_time : tmc6.currentTime = 3 := by simp [tmc6, tmc5_time]
private lemma tmc6_state :
    tmc6.state = tmc5.state.planActivity 0 (multiCaseZero.withActivity 1) := by
  simp [tmc6]

private def tmc7 : DTAPTrace loanProcessDTAP :=
  tmc6.startActivity multiAssignZeroB
    (by rw [tmc6_state, tmc5_state, tmc4_state, tmc3_state, tmc2_state, tmc1_state, tmc0_state]
        simp)
    (by rw [tmc6_state]; simp)
    (by rw [tmc6_time]; norm_num)

private lemma tmc7_time : tmc7.currentTime = 3 := by simp [tmc7, tmc6_time]
private lemma tmc7_state : tmc7.state = tmc6.state.startActivity multiAssignZeroB := by simp [tmc7]

private def tmc8 : DTAPTrace loanProcessDTAP :=
  tmc7.completeCase 5 multiAssignZeroB true
    (by rw [tmc7_time]; norm_num)
    (by rw [tmc7_state]; simp)
    (by rw [tmc7_state, tmc6_state]; simp)
    rfl (by simp)

private lemma tmc8_time : tmc8.currentTime = 5 := by simp [tmc8]
private lemma tmc8_state : tmc8.state = tmc7.state.completeCase multiAssignZeroB true := by
  simp [tmc8]

private def tmc9 : DTAPTrace loanProcessDTAP :=
  tmc8.scheduleResources 6 Set.univ
    (by rw [tmc8_time]; norm_num)
    (by
      rw [tmc8_state, tmc7_state, tmc6_state, tmc5_state, tmc4_state, tmc3_state, tmc2_state,
        tmc1_state, tmc0_state]
      simp)

private lemma tmc9_time : tmc9.currentTime = 6 := by simp [tmc9]
private lemma tmc9_state : tmc9.state = tmc8.state.scheduleResources Set.univ := by simp [tmc9]

private def tmc10 : DTAPTrace loanProcessDTAP :=
  tmc9.caseArrival 6 multiCaseOne (by rw [tmc9_time]) (by simp) rfl

private lemma tmc10_time : tmc10.currentTime = 6 := by simp [tmc10]
private lemma tmc10_state : tmc10.state = tmc9.state.caseArrival multiCaseOne := by simp [tmc10]

private def tmc11 : DTAPTrace loanProcessDTAP :=
  tmc10.planActivity 0 multiCaseOne
    (by rw [tmc10_state, tmc9_state]; simp [DTAPState.isFeasibleCaseAssignment_iff])

private lemma tmc11_time : tmc11.currentTime = 6 := by simp [tmc11, tmc10_time]
private lemma tmc11_state : tmc11.state = tmc10.state.planActivity 0 multiCaseOne := by simp [tmc11]

private def tmc12 : DTAPTrace loanProcessDTAP :=
  tmc11.startActivity multiAssignOne
    (by rw [tmc11_state, tmc10_state, tmc9_state, tmc8_state, tmc7_state, tmc6_state, tmc5_state,
          tmc4_state, tmc3_state, tmc2_state, tmc1_state, tmc0_state]
        simp)
    (by rw [tmc11_state]; simp)
    (by rw [tmc11_time]; norm_num)

private lemma tmc12_time : tmc12.currentTime = 6 := by simp [tmc12, tmc11_time]

private def tmc13 : DTAPTrace loanProcessDTAP :=
  tmc12.caseArrival 8 multiCaseTwo (by rw [tmc12_time]; norm_num) (by simp) rfl

private lemma tmc13_time : tmc13.currentTime = 8 := by simp [tmc13]

/-- Multi-case episode trace on `loanProcessDTAP` reaching `τ_max = 10` with simultaneously
nonempty `completed` (`C^c_{10}`), `activeCases` (`C^a_{10}`), and `busyCases` (`C^b_{10}`),
witnessing non-vacuous horizon truncation of both completed and in-progress cases. -/
def truncatedMultiCaseEpisode : DTAPTrace loanProcessDTAP :=
  tmc13.advanceToHorizon 10 (by rw [tmc13_time]; norm_num)

/-- At horizon `τ_max = 10`, `truncatedMultiCaseEpisode` has simultaneously nonempty completed,
active, and busy case multisets (`C_max = 3`) and total cycle time `10`. -/
theorem truncatedMultiCaseEpisode_nonempty_all_and_cycleTime :
    truncatedMultiCaseEpisode.currentTime = loanProcessDTAP.horizon ∧
      truncatedMultiCaseEpisode.completed ≠ 0 ∧
      truncatedMultiCaseEpisode.state.activeCases ≠ 0 ∧
      truncatedMultiCaseEpisode.state.busyCases ≠ 0 ∧
      truncatedMultiCaseEpisode.totalEnteredCases = 3 ∧
      truncatedMultiCaseEpisode.totalCycleTime = 10 := by
  refine ⟨by simp [truncatedMultiCaseEpisode], ?_, ?_, ?_, ?_, ?_⟩
  · simp [truncatedMultiCaseEpisode, tmc13, tmc12, tmc11, tmc10, tmc9, tmc8]
  · simp [truncatedMultiCaseEpisode, tmc13]
  · simp [truncatedMultiCaseEpisode, tmc13, tmc12, tmc11]
  · simp [DTAPTrace.totalEnteredCases_def, truncatedMultiCaseEpisode, tmc13, tmc12, tmc11, tmc10,
      tmc9, tmc8, tmc7, tmc6, tmc5, tmc4, tmc3, tmc2, tmc1, tmc0]
  · simp [DTAPTrace.totalCycleTime_def, truncatedMultiCaseEpisode, tmc13, tmc12, tmc11, tmc10,
      tmc9, tmc8, tmc7, tmc6, tmc5, tmc4, tmc3, tmc2, tmc1, tmc0]
    norm_num

end Papers.arxiv_2504_19933
