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

public import Papers.arxiv_2504_19933.TraceAPI

/-!
# Episode Reward–Cycle-Time Equivalence Theorems (Theorem 1)

Formalizes Theorem 1 (Eq. (4)) of Section 4.4 of
`arXiv:2504.19933v1` under standard Lean axioms on `DTAPTrace` from
`Papers.arxiv_2504_19933.Trace`:

- **Horizontal-vs-vertical sojourn-area invariance**: `DTAPTrace.cumulativeArea_eq_totalCycleTime`
  and `DTAPTrace.intervalIntegral_fullTraceSegment_eq_totalCycleTime`.
- **Sharp Theorem 1 decomposition**: `DTAPTrace.episodeDecisionReturn_one_add_terminalHorizonReward`
  proving `R_{t_max} + terminalHorizonReward = - C_max * W` unconditionally for every DTAP trace.
- **Exact criterion and optimization equivalence**:
  `DTAPTrace.episodeDecisionReturn_one_eq_neg_mul_avgCycleTime_iff` (`R_{t_max} = - C_max * W ↔
  terminalHorizonReward = 0`), `DTAPTrace.episodeDecisionReturn_one_eq_of_lastDecision_at_horizon`,
  `DTAPTrace.horizon_integral_stepCaseCount_eq_mul_avgCycleTime`, and
  `DTAPTrace.fullEpisodeReturn_le_iff_avgCycleTime_ge`.

## Main declarations

- `Papers.arxiv_2504_19933.DTAPTrace.cumulativeArea_eq_totalCycleTime`,
  `Papers.arxiv_2504_19933.DTAPTrace.intervalIntegral_fullTraceSegment_eq_totalCycleTime`.
- `Papers.arxiv_2504_19933.DTAPTrace.episodeDecisionReturn_one_add_terminalHorizonReward`
  and `DTAPTrace.episodeDecisionReturn_one_add_terminalHorizonReward_eq_neg_totalCycleTime`.
- `Papers.arxiv_2504_19933.DTAPTrace.avgCycleTime_eq_neg_div_of_pos`,
  `Papers.arxiv_2504_19933.DTAPTrace.episodeDecisionReturn_one_eq_neg_mul_avgCycleTime_iff`,
  `Papers.arxiv_2504_19933.DTAPTrace.episodeDecisionReturn_one_eq_of_lastDecision_at_horizon`,
  `Papers.arxiv_2504_19933.DTAPTrace.horizon_integral_stepCaseCount_eq_mul_avgCycleTime`,
  `Papers.arxiv_2504_19933.DTAPTrace.fullEpisodeReturn_le_iff_avgCycleTime_ge`.

## Source correspondence

Corresponds to `04_method.tex` (`arXiv:2504.19933v1`,
L168–237, Theorem 1, Eq. (4)).

## Formalization notes

In `04_method.tex:168-177` (Theorem 1, Eq. (4) of
`arXiv:2504.19933v1`), rewards `r_t` are emitted at assignment decisions `t = 0, …, t_max`. When
the last decision timestamp `θ_{t_max}` strictly precedes `τ_max`, case sojourn time on
`[θ_{t_max}, τ_max]` enters `- C_max * W` via `terminalHorizonReward` rather than `R_{t_max}`
alone (`counterexampleEpisode` in `Papers/arxiv_2504_19933/Episodes.lean` exhibits
`R_{t_max} = -3 ≠ -6 = - C_max * W` on `loanProcessDTAP`). In addition, prose line 171 retains the
phrase `"and the total simulation time"`, whereas display Eq. (4) and
`04_method.tex:207-237` involve `- C_max * W`. See `README.md#formalization-notes`.
-/

public section
noncomputable section

namespace Papers.arxiv_2504_19933

open MeasureTheory

universe u v

/-! ### 1. Sojourn-Area Invariance, Exact Decomposition, and Optimization Equivalence -/

private lemma sum_map_truncatedCycleTime_shift {L : Type v} (m : Multiset (DTAPCase L))
    (τ τ' : ℝ) :
    (m.map (DTAPCase.truncatedCycleTime τ')).sum =
      (m.map (DTAPCase.truncatedCycleTime τ)).sum + (Multiset.card m : ℝ) * (τ' - τ) := by
  induction m using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.card_cons, Nat.cast_add,
      Nat.cast_one, DTAPCase.truncatedCycleTime_apply] at ih ⊢
    linarith

private lemma sum_system_truncated_shift {M : Type u} {L : Type v}
    (s : DTAPState M L) (τ τ' : ℝ) :
    ((s.activeCases + s.busyCases).map (DTAPCase.truncatedCycleTime τ')).sum =
      ((s.activeCases + s.busyCases).map (DTAPCase.truncatedCycleTime τ)).sum +
        (s.systemCaseCount : ℝ) * (τ' - τ) := by
  rw [sum_map_truncatedCycleTime_shift _ τ τ', Multiset.card_add, DTAPState.systemCaseCount_apply]

section RewardTheorems
variable {M : Type u} {L : Type v} [Fintype M] [Fintype L] [DecidableEq (DTAPCase L)]
  {P : DTAPInstance M L}

/-- Horizontal-vs-vertical sojourn-time identity: for every valid DTAP trace `tr`, the horizontal
Riemann sum of active-plus-busy case counts across all transitions equals the vertical sum of
individual completed and horizon-truncated case cycle times. -/
theorem DTAPTrace.cumulativeArea_eq_totalCycleTime (tr : DTAPTrace P) :
    tr.cumulativeArea = tr.totalCycleTime := by
  rcases tr with ⟨_, _, _, path⟩
  induction path with
  | init M₀ =>
    rw [← DTAPTrace.init_def (P := P) M₀, DTAPTrace.cumulativeArea_init,
      DTAPTrace.totalCycleTime_def]
    simp
  | @caseArrival τ₀ s₀ comp p τ' c hτ hact harr ih =>
    let tr₀ : DTAPTrace P := ⟨τ₀, s₀, comp, p⟩
    have hsh := sum_system_truncated_shift s₀ τ₀ τ'
    simp only [DTAPCase.truncatedCycleTime_apply] at hsh
    rw [← DTAPTrace.caseArrival_def tr₀ τ' c hτ hact harr, DTAPTrace.cumulativeArea_caseArrival, ih]
    simp only [DTAPTrace.totalCycleTime_def, DTAPTrace.currentTime_caseArrival,
      DTAPTrace.state_caseArrival, DTAPTrace.completed_caseArrival,
      DTAPState.caseArrival_activeCases, DTAPState.caseArrival_busyCases, Multiset.cons_add,
      Multiset.map_cons, Multiset.sum_cons, DTAPCase.truncatedCycleTime_apply, harr, sub_self,
      zero_add, CompletedCase.cycleTime_apply, tr₀]
    linarith
  | @planActivity τ₀ s₀ comp p m c hfeas ih =>
    let tr₀ : DTAPTrace P := ⟨τ₀, s₀, comp, p⟩
    have hc_mem : c ∈ s₀.activeCases := ((s₀.isFeasibleCaseAssignment_iff P m c).mp hfeas).2.1
    have hperm : (s₀.planActivity m c).activeCases + (s₀.planActivity m c).busyCases =
        s₀.activeCases + s₀.busyCases := by
      rw [DTAPState.planActivity_activeCases, DTAPState.planActivity_busyCases,
        Multiset.add_cons, ← Multiset.cons_add, Multiset.cons_erase hc_mem]
    rw [← DTAPTrace.planActivity_def tr₀ m c hfeas, DTAPTrace.cumulativeArea_planActivity, ih,
      DTAPTrace.totalCycleTime_def, DTAPTrace.totalCycleTime_def,
      DTAPTrace.currentTime_planActivity, DTAPTrace.state_planActivity,
      DTAPTrace.completed_planActivity, hperm]
  | @startActivity τ₀ s₀ comp p b hm hc hcomp ih =>
    let tr₀ : DTAPTrace P := ⟨τ₀, s₀, comp, p⟩
    rw [← DTAPTrace.startActivity_def tr₀ b hm hc hcomp, DTAPTrace.cumulativeArea_startActivity, ih,
      DTAPTrace.totalCycleTime_def, DTAPTrace.totalCycleTime_def,
      DTAPTrace.currentTime_startActivity, DTAPTrace.state_startActivity,
      DTAPTrace.completed_startActivity, DTAPState.startActivity_activeCases,
      DTAPState.startActivity_busyCases]
  | @completeActivity τ₀ s₀ comp p τ' b r l' hτ hb hc htime hsupp hne ih =>
    let tr₀ : DTAPTrace P := ⟨τ₀, s₀, comp, p⟩
    have hsh := sum_system_truncated_shift s₀ τ₀ τ'
    have hbusy :
        (τ' - b.taskCase.arrivalTime) +
          ((s₀.activeCases + s₀.busyCases.erase b.taskCase).map
            (DTAPCase.truncatedCycleTime τ')).sum =
        ((s₀.activeCases + s₀.busyCases).map (DTAPCase.truncatedCycleTime τ')).sum := by
      conv_rhs => rw [← Multiset.cons_erase hc, Multiset.add_cons, Multiset.map_cons,
        Multiset.sum_cons, DTAPCase.truncatedCycleTime_apply]
    simp only [DTAPCase.truncatedCycleTime_apply] at hsh hbusy
    rw [← DTAPTrace.completeActivity_def tr₀ τ' b r l' hτ hb hc htime hsupp hne,
      DTAPTrace.cumulativeArea_completeActivity, ih]
    simp only [DTAPTrace.totalCycleTime_def, DTAPTrace.currentTime_completeActivity,
      DTAPTrace.state_completeActivity, DTAPTrace.completed_completeActivity,
      DTAPState.completeActivity_activeCases, DTAPState.completeActivity_busyCases,
      Multiset.cons_add, Multiset.map_cons, Multiset.sum_cons, DTAPCase.truncatedCycleTime_apply,
      DTAPCase.withActivity_arrivalTime, CompletedCase.cycleTime_apply, tr₀]
    linarith
  | @scheduleResources τ₀ s₀ comp p τ' M_new hτ hdisj ih =>
    let tr₀ : DTAPTrace P := ⟨τ₀, s₀, comp, p⟩
    have hsh := sum_system_truncated_shift s₀ τ₀ τ'
    rw [← DTAPTrace.scheduleResources_def tr₀ τ' M_new hτ hdisj,
      DTAPTrace.cumulativeArea_scheduleResources, ih]
    simp only [DTAPTrace.totalCycleTime_def, DTAPTrace.currentTime_scheduleResources,
      DTAPTrace.state_scheduleResources, DTAPTrace.completed_scheduleResources,
      DTAPState.scheduleResources_activeCases, DTAPState.scheduleResources_busyCases, tr₀]
    rw [hsh]
    ring
  | @completeCase τ₀ s₀ comp p τ' b r hτ hb hc htime hend ih =>
    let tr₀ : DTAPTrace P := ⟨τ₀, s₀, comp, p⟩
    have hsh := sum_system_truncated_shift s₀ τ₀ τ'
    have hbusy :
        (τ' - b.taskCase.arrivalTime) +
          ((s₀.activeCases + s₀.busyCases.erase b.taskCase).map
            (DTAPCase.truncatedCycleTime τ')).sum =
        ((s₀.activeCases + s₀.busyCases).map (DTAPCase.truncatedCycleTime τ')).sum := by
      conv_rhs => rw [← Multiset.cons_erase hc, Multiset.add_cons, Multiset.map_cons,
        Multiset.sum_cons, DTAPCase.truncatedCycleTime_apply]
    simp only [DTAPCase.truncatedCycleTime_apply] at hsh hbusy
    rw [← DTAPTrace.completeCase_def tr₀ τ' b r hτ hb hc htime hend,
      DTAPTrace.cumulativeArea_completeCase, ih]
    simp only [DTAPTrace.totalCycleTime_def, DTAPTrace.currentTime_completeCase,
      DTAPTrace.state_completeCase, DTAPTrace.completed_completeCase,
      DTAPState.completeCase_activeCases, DTAPState.completeCase_busyCases, Multiset.map_cons,
      Multiset.sum_cons, DTAPCase.truncatedCycleTime_apply, CompletedCase.cycleTime_apply, tr₀]
    linarith
  | @advanceToHorizon τ₀ s₀ comp p τ' hτ ih =>
    let tr₀ : DTAPTrace P := ⟨τ₀, s₀, comp, p⟩
    have hsh := sum_system_truncated_shift s₀ τ₀ τ'
    rw [← DTAPTrace.advanceToHorizon_def tr₀ τ' hτ, DTAPTrace.cumulativeArea_advanceToHorizon, ih]
    simp only [DTAPTrace.totalCycleTime_def, DTAPTrace.currentTime_advanceToHorizon,
      DTAPTrace.state_advanceToHorizon, DTAPTrace.completed_advanceToHorizon, tr₀]
    rw [hsh]
    ring

/-- End-to-end area-under-the-curve identity (`04_method.tex:142`): the `intervalIntegral` of the
system case-count step function over `[0, tr.currentTime]` equals `tr.totalCycleTime`. -/
theorem DTAPTrace.intervalIntegral_fullTraceSegment_eq_totalCycleTime (tr : DTAPTrace P) :
    (∫ x in (0 : ℝ)..tr.currentTime, tr.fullTraceSegment.stepCaseCount x) = tr.totalCycleTime := by
  have hseg := tr.fullTraceSegment.decisionReward_eq_neg_intervalIntegral_stepCaseCount
  rw [tr.startTime_fullTraceSegment, tr.endTime_fullTraceSegment] at hseg
  have hfull := tr.fullTraceSegment_decisionReward
  rw [tr.cumulativeArea_eq_totalCycleTime] at hfull
  linarith

/-- Partitioning of total cycle time across MDP decision steps and the post-`t_max` horizon
segment: `R_{t_max} + terminalHorizonReward = - totalCycleTime`. -/
theorem DTAPTrace.episodeDecisionReturn_one_add_terminalHorizonReward_eq_neg_totalCycleTime
    (tr : DTAPTrace P) :
    tr.episodeDecisionReturn 1 + tr.terminalHorizonReward = - tr.totalCycleTime := by
  rw [tr.episodeDecisionReturn_one_add_terminalHorizonReward_eq_neg_cumulativeArea,
    tr.cumulativeArea_eq_totalCycleTime]

/-- Whenever `totalEnteredCases = 0`, all three case multisets are empty and `totalCycleTime = 0`.
-/
theorem DTAPTrace.totalCycleTime_eq_zero_of_totalEnteredCases_eq_zero {tr : DTAPTrace P}
    (hzero : tr.totalEnteredCases = 0) : tr.totalCycleTime = 0 := by
  rw [DTAPTrace.totalEnteredCases_def] at hzero
  have ha : tr.state.activeCases = 0 := Multiset.card_eq_zero.mp (by omega)
  have hb : tr.state.busyCases = 0 := Multiset.card_eq_zero.mp (by omega)
  have hc : tr.completed = 0 := Multiset.card_eq_zero.mp (by omega)
  simp [DTAPTrace.totalCycleTime_def, ha, hb, hc]

/-- Unconditional product identity `C_max * W = totalCycleTime` (handling `C_max = 0` via empty
case multisets as well as `0 < C_max`). -/
theorem DTAPTrace.mul_avgCycleTime_eq_totalCycleTime (tr : DTAPTrace P) :
    (tr.totalEnteredCases : ℝ) * tr.avgCycleTime = tr.totalCycleTime := by
  rcases Nat.eq_zero_or_pos tr.totalEnteredCases with hzero | hpos
  · rw [tr.totalCycleTime_eq_zero_of_totalEnteredCases_eq_zero hzero, hzero]
    simp
  · rw [DTAPTrace.avgCycleTime_def, mul_div_cancel₀]
    exact Nat.cast_ne_zero.mpr hpos.ne'

/-- Exact Episode Reward–Cycle-Time Decomposition (sharp form of Theorem 1,
Eq. (4)): for discount factor `γ = 1`, the sum of MDP decision rewards `R_{t_max}`
plus the post-`t_max` horizon flush reward `terminalHorizonReward` equals `- C_max * W`. -/
theorem DTAPTrace.episodeDecisionReturn_one_add_terminalHorizonReward (tr : DTAPTrace P) :
    tr.episodeDecisionReturn 1 + tr.terminalHorizonReward =
      - (tr.totalEnteredCases : ℝ) * tr.avgCycleTime := by
  rw [tr.episodeDecisionReturn_one_add_terminalHorizonReward_eq_neg_totalCycleTime,
    neg_mul, tr.mul_avgCycleTime_eq_totalCycleTime]

/-- For every trace with `0 < C_max`, the average cycle time `W` equals the negated full episode
return divided by `C_max` (`04_method.tex:222`). -/
theorem DTAPTrace.avgCycleTime_eq_neg_div_of_pos {tr : DTAPTrace P}
    (hpos : 0 < tr.totalEnteredCases) :
    tr.avgCycleTime =
      - (tr.episodeDecisionReturn 1 + tr.terminalHorizonReward) / (tr.totalEnteredCases : ℝ) := by
  have hne : (tr.totalEnteredCases : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hpos.ne'
  rw [tr.episodeDecisionReturn_one_add_terminalHorizonReward, neg_mul, neg_neg,
    mul_div_cancel_left₀ _ hne]

/-- Necessary and sufficient criterion for unadjusted Eq. (4):
`R_{t_max} = - C_max * W` holds if and only if `terminalHorizonReward = 0`. -/
theorem DTAPTrace.episodeDecisionReturn_one_eq_neg_mul_avgCycleTime_iff (tr : DTAPTrace P) :
    tr.episodeDecisionReturn 1 = - (tr.totalEnteredCases : ℝ) * tr.avgCycleTime ↔
      tr.terminalHorizonReward = 0 := by
  have hdecomp := tr.episodeDecisionReturn_one_add_terminalHorizonReward
  constructor <;> intro h <;> linarith

/-- When an episode trace reaches `P.horizon` and its final assignment decision occurred at
`P.horizon` (`terminalSegment.startTime = P.horizon`), unadjusted `R_{t_max} = - C_max * W` holds.
-/
theorem DTAPTrace.episodeDecisionReturn_one_eq_of_lastDecision_at_horizon {tr : DTAPTrace P}
    (hhor : tr.currentTime = P.horizon) (hlast : tr.terminalSegment.startTime = P.horizon) :
    tr.episodeDecisionReturn 1 = - (tr.totalEnteredCases : ℝ) * tr.avgCycleTime := by
  rw [tr.episodeDecisionReturn_one_eq_neg_mul_avgCycleTime_iff, DTAPTrace.terminalHorizonReward_def,
    TransitionSegment.decisionReward_def]
  have hstart : tr.terminalSegment.time 0 = P.horizon :=
    (TransitionSegment.startTime_def _).symm.trans hlast
  have hend : tr.terminalSegment.time (Fin.last tr.terminalSegment.numIntervals) = P.horizon :=
    (TransitionSegment.endTime_def _).symm.trans (tr.endTime_terminalSegment.trans hhor)
  have hzero : ∀ i : Fin tr.terminalSegment.numIntervals,
      tr.terminalSegment.time i.succ - tr.terminalSegment.time i.castSucc = 0 := by
    intro i
    have hlo : P.horizon ≤ tr.terminalSegment.time i.castSucc :=
      hstart ▸ tr.terminalSegment.mono_time (Fin.zero_le i.castSucc)
    have hhi : tr.terminalSegment.time i.succ ≤ P.horizon :=
      hend ▸ tr.terminalSegment.mono_time (Fin.le_last i.succ)
    have hle := tr.terminalSegment.mono_time i.castSucc_le_succ
    linarith
  simp [hzero]

/-- At episode horizon `P.horizon`, the `intervalIntegral` of the case-count step function over
`[0, P.horizon]` equals `C_max * W`. -/
theorem DTAPTrace.horizon_integral_stepCaseCount_eq_mul_avgCycleTime {tr : DTAPTrace P}
    (hhor : tr.currentTime = P.horizon) :
    (∫ x in (0 : ℝ)..P.horizon, tr.fullTraceSegment.stepCaseCount x) =
      (tr.totalEnteredCases : ℝ) * tr.avgCycleTime := by
  rw [← hhor, tr.intervalIntegral_fullTraceSegment_eq_totalCycleTime,
    tr.mul_avgCycleTime_eq_totalCycleTime]

/-- Optimization equivalence (`04_method.tex:139, 154`): between any two traces with equal positive
total entered cases `C_max > 0`, higher full undiscounted episode return is equivalent to lower
average cycle time `W`. -/
theorem DTAPTrace.fullEpisodeReturn_le_iff_avgCycleTime_ge {tr₁ tr₂ : DTAPTrace P}
    (hcard : tr₁.totalEnteredCases = tr₂.totalEnteredCases) (hpos : 0 < tr₁.totalEnteredCases) :
    tr₂.episodeDecisionReturn 1 + tr₂.terminalHorizonReward ≤
      tr₁.episodeDecisionReturn 1 + tr₁.terminalHorizonReward ↔
      tr₁.avgCycleTime ≤ tr₂.avgCycleTime := by
  have hcpos : (0 : ℝ) < (tr₁.totalEnteredCases : ℝ) := Nat.cast_pos.mpr hpos
  rw [tr₁.episodeDecisionReturn_one_add_terminalHorizonReward,
    tr₂.episodeDecisionReturn_one_add_terminalHorizonReward, ← hcard, neg_mul, neg_mul,
    neg_le_neg_iff, mul_le_mul_iff_right₀ hcpos]

end RewardTheorems

end Papers.arxiv_2504_19933
