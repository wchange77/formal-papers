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

public import Papers.arxiv_2504_19933.Transitions
public import Papers.arxiv_2504_19933.RewardSegment

/-!
# DTAP Execution Traces, Cycle Times, and Return Accumulators

Formalizes chronological DTAP execution paths `DTAPPath` and traces `DTAPTrace`, case cycle-time
metrics (`totalEnteredCases`, `totalCycleTime`, `avgCycleTime`), episodic decision-return
accumulators (`episodeDecisionReturn`, `terminalHorizonReward`), public trace-step constructors,
and path-inductive area identities:

- **Completed and horizon-truncated cases**: `CompletedCase` (`τ_comp - τ_arr`) and
  `DTAPCase.truncatedCycleTime` (`τ - τ_arr`, `04_method.tex:141`).
- **Execution paths and traces**: inductive `DTAPPath` from `DTAPState.initial M₀` via all six
  DTAP transitions plus monotone `advanceToHorizon`, bundled `DTAPTrace`, and
  `DTAPTrace.exists_of_transition`.
- **Trace constructors and area identities**: public constructors `DTAPTrace.init` through
  `DTAPTrace.advanceToHorizon`, terminal-segment recurrence equations, and inductive identities
  `DTAPTrace.fullTraceSegment_decisionReward` and
  `DTAPTrace.episodeDecisionReturn_one_add_terminalHorizonReward_eq_neg_cumulativeArea`.

## Main declarations

- `Papers.arxiv_2504_19933.CompletedCase`, `Papers.arxiv_2504_19933.CompletedCase.cycleTime`,
  `Papers.arxiv_2504_19933.DTAPCase.truncatedCycleTime`.
- `Papers.arxiv_2504_19933.DTAPPath`, `Papers.arxiv_2504_19933.DTAPTrace`,
  `Papers.arxiv_2504_19933.DTAPTrace.exists_of_transition`,
  `Papers.arxiv_2504_19933.DTAPTrace.currentTime_nonneg`.
- `Papers.arxiv_2504_19933.DTAPTrace.cumulativeArea`,
  `Papers.arxiv_2504_19933.DTAPTrace.fullTraceSegment`,
  `Papers.arxiv_2504_19933.DTAPTrace.decisionStepSegments`,
  `Papers.arxiv_2504_19933.DTAPTrace.terminalSegment`.
- `Papers.arxiv_2504_19933.DTAPTrace.totalEnteredCases`,
  `Papers.arxiv_2504_19933.DTAPTrace.totalCycleTime`,
  `Papers.arxiv_2504_19933.DTAPTrace.avgCycleTime`,
  `Papers.arxiv_2504_19933.DTAPTrace.episodeDecisionReturn`,
  `Papers.arxiv_2504_19933.DTAPTrace.terminalHorizonReward`.
- `Papers.arxiv_2504_19933.DTAPTrace.init`, `Papers.arxiv_2504_19933.DTAPTrace.caseArrival`,
  `Papers.arxiv_2504_19933.DTAPTrace.planActivity`,
  `Papers.arxiv_2504_19933.DTAPTrace.startActivity`,
  `Papers.arxiv_2504_19933.DTAPTrace.completeActivity`,
  `Papers.arxiv_2504_19933.DTAPTrace.scheduleResources`,
  `Papers.arxiv_2504_19933.DTAPTrace.completeCase`,
  `Papers.arxiv_2504_19933.DTAPTrace.advanceToHorizon`.

## Source correspondence

Corresponds to `04_method.tex` (`arXiv:2504.19933v1`,
L135–177, L207–237).

## Formalization notes

`DTAPPath` provides the deterministic, support-level path abstraction over `DTAPTransition`
(together with `advanceToHorizon` to advance time cleanly to the episode cutoff `τ_max`); see
`IsStochasticTransition` in `Transitions.lean` for the refinement enforcing the Poisson
interarrival, folded-Gaussian completion, and hourly calendar rules, and see
`README.md#formalization-notes`.
-/

public section
noncomputable section

namespace Papers.arxiv_2504_19933

open scoped BigOperators

universe u v

/-! ### 1. Completed Cases, `DTAPPath`, and `DTAPTrace` -/

/-- Record of a completed DTAP case in `C^c_τ`, pairing the case record with its completion
timestamp. -/
@[ext]
structure CompletedCase (L : Type v) where
  /-- Underlying DTAP case that exited the system via `CompleteCase`. -/
  taskCase : DTAPCase L
  /-- Simulation timestamp `τ_comp` at which the case completed. -/
  completionTime : ℝ

/-- Realized cycle time `τ_comp - τ_arr` of a completed case in `C^c_τ`. -/
def CompletedCase.cycleTime {L : Type v} (rc : CompletedCase L) : ℝ :=
  rc.completionTime - rc.taskCase.arrivalTime

lemma CompletedCase.cycleTime_def {L : Type v} (rc : CompletedCase L) :
    rc.cycleTime = rc.completionTime - rc.taskCase.arrivalTime := by rfl

@[simp, grind =]
lemma CompletedCase.cycleTime_apply {L : Type v} (rc : CompletedCase L) :
    rc.cycleTime = rc.completionTime - rc.taskCase.arrivalTime := by rfl

/-- Horizon-truncated residual cycle time `τ - τ_arr` accumulated up to simulation timestamp `τ` by
an active or busy case in `C^a_τ + C^b_τ` (`04_method.tex:141`). -/
def DTAPCase.truncatedCycleTime {L : Type v} (τ : ℝ) (c : DTAPCase L) : ℝ := τ - c.arrivalTime

lemma DTAPCase.truncatedCycleTime_def {L : Type v} (τ : ℝ) (c : DTAPCase L) :
    c.truncatedCycleTime τ = τ - c.arrivalTime := by rfl

@[simp, grind =]
lemma DTAPCase.truncatedCycleTime_apply {L : Type v} (τ : ℝ) (c : DTAPCase L) :
    c.truncatedCycleTime τ = τ - c.arrivalTime := by rfl

/-- Inductive timed execution path of a DTAP instance `P` starting at `τ = 0` from
`DTAPState.initial M₀` with `C^c_0 = 0`, evolving via all six transition operations of
Definition 3.3 plus monotone time advancement. -/
inductive DTAPPath {M : Type u} {L : Type v} [Fintype M] [Fintype L] [DecidableEq (DTAPCase L)]
    (P : DTAPInstance M L) :
    ℝ → DTAPState M L → Multiset (CompletedCase L) → Type (max u v) where
  /-- Initial empty system at `τ = 0` with initial active resource pool `M₀ ⊆ M`. -/
  | init (M₀ : Set M) : DTAPPath P 0 (DTAPState.initial M₀) 0
  /-- Arrival of a new case `c` at `τ' ≥ τ` initialized at `P.startAct` with `arrivalTime = τ'`. -/
  | caseArrival {τ : ℝ} {s : DTAPState M L} {completed : Multiset (CompletedCase L)}
      (path : DTAPPath P τ s completed) (τ' : ℝ) (c : DTAPCase L)
      (hτ : τ ≤ τ') (hact : c.activity = P.startAct) (harr : c.arrivalTime = τ') :
      DTAPPath P τ' (s.caseArrival c) completed
  /-- Assignment decision (`t ↦ t + 1`) at fixed timestamp `τ`, assigning feasible `(m, c)`. -/
  | planActivity {τ : ℝ} {s : DTAPState M L} {completed : Multiset (CompletedCase L)}
      (path : DTAPPath P τ s completed) (m : M) (c : DTAPCase L)
      (hfeas : s.IsFeasibleCaseAssignment P m c) :
      DTAPPath P τ (s.planActivity m c) completed
  /-- Recording of sampled completion timestamp `b.completionTime ≥ τ` in `B_τ` at fixed `τ`. -/
  | startActivity {τ : ℝ} {s : DTAPState M L} {completed : Multiset (CompletedCase L)}
      (path : DTAPPath P τ s completed) (b : DTAPAssignment M L)
      (hm : b.resource ∈ s.busyResources) (hc : b.taskCase ∈ s.busyCases)
      (hcomp : τ ≤ b.completionTime) :
      DTAPPath P τ (s.startActivity b) completed
  /-- Non-terminal activity completion at `τ' ≥ τ`, moving `b.taskCase` to `l' ≠ P.endAct`. -/
  | completeActivity {τ : ℝ} {s : DTAPState M L} {completed : Multiset (CompletedCase L)}
      (path : DTAPPath P τ s completed) (τ' : ℝ) (b : DTAPAssignment M L)
      (retainResource : Bool) (l' : L)
      (hτ : τ ≤ τ') (hb : b ∈ s.assignments) (hc : b.taskCase ∈ s.busyCases)
      (htime : b.completionTime = τ')
      (hsupp : l' ∈ (P.fTrans b.taskCase.activity).support) (hne : l' ≠ P.endAct) :
      DTAPPath P τ' (s.completeActivity b retainResource l') completed
  /-- Calendar resource-pool update at `τ' ≥ τ` setting `M^a_{τ'} = M_new` disjointly from `M^b`. -/
  | scheduleResources {τ : ℝ} {s : DTAPState M L} {completed : Multiset (CompletedCase L)}
      (path : DTAPPath P τ s completed) (τ' : ℝ) (M_new : Set M)
      (hτ : τ ≤ τ') (hdisj : Disjoint M_new s.busyResources) :
      DTAPPath P τ' (s.scheduleResources M_new) completed
  /-- Terminal case completion reaching `P.endAct` at `τ' ≥ τ`, recording `⟨b.taskCase, τ'⟩`. -/
  | completeCase {τ : ℝ} {s : DTAPState M L} {completed : Multiset (CompletedCase L)}
      (path : DTAPPath P τ s completed) (τ' : ℝ) (b : DTAPAssignment M L) (retainResource : Bool)
      (hτ : τ ≤ τ') (hb : b ∈ s.assignments) (hc : b.taskCase ∈ s.busyCases)
      (htime : b.completionTime = τ') (hend : P.endAct ∈ (P.fTrans b.taskCase.activity).support) :
      DTAPPath P τ' (s.completeCase b retainResource) (⟨b.taskCase, τ'⟩ ::ₘ completed)
  /-- Monotone idle time advancement to `τ' ≥ τ` (e.g. advancing to `P.horizon` at episode end). -/
  | advanceToHorizon {τ : ℝ} {s : DTAPState M L} {completed : Multiset (CompletedCase L)}
      (path : DTAPPath P τ s completed) (τ' : ℝ) (hτ : τ ≤ τ') :
      DTAPPath P τ' s completed

/-- Bundled DTAP execution trace pairing a valid `DTAPPath` from `τ = 0` with its reached
timestamp `currentTime`, problem state `state`, and completed-case multiset `completed`. -/
structure DTAPTrace {M : Type u} {L : Type v} [Fintype M] [Fintype L] [DecidableEq (DTAPCase L)]
    (P : DTAPInstance M L) : Type (max u v) where
  /-- Current simulation timestamp `τ` at the end of the trace. -/
  currentTime : ℝ
  /-- Current DTAP problem state `s_τ` at the end of the trace. -/
  state : DTAPState M L
  /-- Multiset `C^c_τ` of completed cases and their completion timestamps. -/
  completed : Multiset (CompletedCase L)
  /-- Witnessing chronological transition path from `τ = 0`. -/
  path : DTAPPath P currentTime state completed

/-- Every `DTAPTransition` from a well-formed trace state extends `tr` to a valid `DTAPTrace` at
the target `(τ', s')`. -/
theorem DTAPTrace.exists_of_transition {M : Type u} {L : Type v} [Fintype M] [Fintype L]
    [DecidableEq (DTAPCase L)] {P : DTAPInstance M L} (tr : DTAPTrace P)
    (hwf : tr.state.WellFormed) {τ' : ℝ} {s' : DTAPState M L}
    (htr : DTAPTransition P tr.currentTime tr.state τ' s') :
    ∃ tr' : DTAPTrace P, tr'.currentTime = τ' ∧ tr'.state = s' := by
  rcases tr with ⟨τ, s, comp, path⟩
  cases htr with
  | caseArrival c hτ hact harr =>
    exact ⟨⟨τ', _, comp, path.caseArrival τ' c hτ hact harr⟩, rfl, rfl⟩
  | planActivity m c hfeas =>
    exact ⟨⟨τ, _, comp, path.planActivity m c hfeas⟩, rfl, rfl⟩
  | startActivity b hm hc hcomp =>
    exact ⟨⟨τ, _, comp, path.startActivity b hm hc hcomp⟩, rfl, rfl⟩
  | completeActivity b r l' hτ hb htime hsupp hne =>
    exact ⟨⟨τ', _, comp,
      path.completeActivity τ' b r l' hτ hb (hwf.assignment_case_mem b hb) htime hsupp hne⟩,
      rfl, rfl⟩
  | scheduleResources M_new hτ hdisj =>
    exact ⟨⟨τ', _, comp, path.scheduleResources τ' M_new hτ hdisj⟩, rfl, rfl⟩
  | completeCase b r hτ hb htime hend =>
    exact ⟨⟨τ', _, _,
      path.completeCase τ' b r hτ hb (hwf.assignment_case_mem b hb) htime hend⟩, rfl, rfl⟩

/-- Every stochastic-law-respecting transition `IsStochasticTransition` from a well-formed trace
state extends `tr` to a valid `DTAPTrace` at the target `(τ', s')`. -/
theorem DTAPTrace.exists_of_stochasticTransition {M : Type u} {L : Type v} [Fintype M] [Fintype L]
    [DecidableEq (DTAPCase L)] {P : DTAPInstance M L} (tr : DTAPTrace P)
    (hwf : tr.state.WellFormed) {τ' : ℝ} {s' : DTAPState M L}
    (htr : IsStochasticTransition P tr.currentTime tr.state τ' s') :
    ∃ tr' : DTAPTrace P, tr'.currentTime = τ' ∧ tr'.state = s' :=
  tr.exists_of_transition hwf htr.toDTAPTransition

/-! ### 2. Path Accumulators, Trace Metrics, and Episode Returns -/

private abbrev SegEnd {M : Type u} {L : Type v} (τ : ℝ) (s : DTAPState M L) :=
  { seg : TransitionSegment M L // seg.endTime = τ ∧ seg.endState = s }

private def snocSegEnd {M : Type u} {L : Type v} {τ τ' : ℝ} {s : DTAPState M L}
    (u : SegEnd τ s) (s' : DTAPState M L) (hτ : τ ≤ τ') : SegEnd τ' s' :=
  ⟨u.1.snoc τ' s' (by rw [u.2.1]; exact hτ), u.1.endTime_snoc _ _ _, u.1.endState_snoc _ _ _⟩

private lemma decisionReward_snocSegEnd {M : Type u} {L : Type v} {τ τ' : ℝ} {s s' : DTAPState M L}
    (u : SegEnd τ s) (hτ : τ ≤ τ') :
    (snocSegEnd u s' hτ).1.decisionReward =
      u.1.decisionReward - (s.systemCaseCount : ℝ) * (τ' - τ) := by
  rw [snocSegEnd, TransitionSegment.decisionReward_snoc, u.2.1, u.2.2]

private abbrev FullSegEnd {M : Type u} {L : Type v} (τ : ℝ) (s : DTAPState M L) :=
  { seg : TransitionSegment M L // seg.startTime = 0 ∧ seg.endTime = τ ∧ seg.endState = s }

private def snocFullSegEnd {M : Type u} {L : Type v} {τ τ' : ℝ} {s : DTAPState M L}
    (u : FullSegEnd τ s) (s' : DTAPState M L) (hτ : τ ≤ τ') : FullSegEnd τ' s' :=
  ⟨u.1.snoc τ' s' (by rw [u.2.2.1]; exact hτ), (u.1.startTime_snoc _ _ _).trans u.2.1,
    u.1.endTime_snoc _ _ _, u.1.endState_snoc _ _ _⟩

private lemma decisionReward_snocFullSegEnd {M : Type u} {L : Type v} {τ τ' : ℝ}
    {s s' : DTAPState M L} (u : FullSegEnd τ s) (hτ : τ ≤ τ') :
    (snocFullSegEnd u s' hτ).1.decisionReward =
      u.1.decisionReward - (s.systemCaseCount : ℝ) * (τ' - τ) := by
  rw [snocFullSegEnd, TransitionSegment.decisionReward_snoc, u.2.2.1, u.2.2.2]

section DTAPTraceAPI
variable {M : Type u} {L : Type v} [Fintype M] [Fintype L] [DecidableEq (DTAPCase L)]
  {P : DTAPInstance M L}

private def DTAPPath.cumulativeAreaAux {τ : ℝ} {s : DTAPState M L}
    {completed : Multiset (CompletedCase L)} : DTAPPath P τ s completed → ℝ
  | .init _ => 0
  | .caseArrival (τ := τ₀) (s := s₀) p τ' _ _ _ _ =>
    p.cumulativeAreaAux + (s₀.systemCaseCount : ℝ) * (τ' - τ₀)
  | .planActivity p _ _ _ => p.cumulativeAreaAux
  | .startActivity p _ _ _ _ => p.cumulativeAreaAux
  | .completeActivity (τ := τ₀) (s := s₀) p τ' _ _ _ _ _ _ _ _ _ =>
    p.cumulativeAreaAux + (s₀.systemCaseCount : ℝ) * (τ' - τ₀)
  | .scheduleResources (τ := τ₀) (s := s₀) p τ' _ _ _ =>
    p.cumulativeAreaAux + (s₀.systemCaseCount : ℝ) * (τ' - τ₀)
  | .completeCase (τ := τ₀) (s := s₀) p τ' _ _ _ _ _ _ _ =>
    p.cumulativeAreaAux + (s₀.systemCaseCount : ℝ) * (τ' - τ₀)
  | .advanceToHorizon (τ := τ₀) (s := s₀) p τ' _ =>
    p.cumulativeAreaAux + (s₀.systemCaseCount : ℝ) * (τ' - τ₀)

private def DTAPPath.terminalSegAux {τ : ℝ} {s : DTAPState M L}
    {completed : Multiset (CompletedCase L)} : DTAPPath P τ s completed → SegEnd τ s
  | .init M₀ => ⟨TransitionSegment.singleton 0 (DTAPState.initial M₀),
      TransitionSegment.endTime_singleton _ _, TransitionSegment.endState_singleton _ _⟩
  | .caseArrival (s := s₀) p _ c hτ _ _ => snocSegEnd p.terminalSegAux (s₀.caseArrival c) hτ
  | .planActivity (τ := τ₀) (s := s₀) _ m c _ =>
    ⟨TransitionSegment.singleton τ₀ (s₀.planActivity m c),
      TransitionSegment.endTime_singleton _ _, TransitionSegment.endState_singleton _ _⟩
  | .startActivity (s := s₀) p b _ _ _ => snocSegEnd p.terminalSegAux (s₀.startActivity b) le_rfl
  | .completeActivity (s := s₀) p _ b r l' hτ _ _ _ _ _ =>
    snocSegEnd p.terminalSegAux (s₀.completeActivity b r l') hτ
  | .scheduleResources (s := s₀) p _ M_new hτ _ =>
    snocSegEnd p.terminalSegAux (s₀.scheduleResources M_new) hτ
  | .completeCase (s := s₀) p _ b r hτ _ _ _ _ =>
    snocSegEnd p.terminalSegAux (s₀.completeCase b r) hτ
  | .advanceToHorizon (s := s₀) p _ hτ => snocSegEnd p.terminalSegAux s₀ hτ

private def DTAPPath.decisionSegsAux {τ : ℝ} {s : DTAPState M L}
    {completed : Multiset (CompletedCase L)} :
    DTAPPath P τ s completed → List (TransitionSegment M L)
  | .init _ => []
  | .caseArrival p _ _ _ _ _ => p.decisionSegsAux
  | .planActivity (s := s₀) p m c _ =>
    p.decisionSegsAux ++ [(snocSegEnd p.terminalSegAux (s₀.planActivity m c) le_rfl).1]
  | .startActivity p _ _ _ _ => p.decisionSegsAux
  | .completeActivity p _ _ _ _ _ _ _ _ _ _ => p.decisionSegsAux
  | .scheduleResources p _ _ _ _ => p.decisionSegsAux
  | .completeCase p _ _ _ _ _ _ _ _ => p.decisionSegsAux
  | .advanceToHorizon p _ _ => p.decisionSegsAux

private def DTAPPath.fullSegAux {τ : ℝ} {s : DTAPState M L}
    {completed : Multiset (CompletedCase L)} : DTAPPath P τ s completed → FullSegEnd τ s
  | .init M₀ => ⟨TransitionSegment.singleton 0 (DTAPState.initial M₀),
      TransitionSegment.startTime_singleton _ _, TransitionSegment.endTime_singleton _ _,
      TransitionSegment.endState_singleton _ _⟩
  | .caseArrival (s := s₀) p _ c hτ _ _ => snocFullSegEnd p.fullSegAux (s₀.caseArrival c) hτ
  | .planActivity (s := s₀) p m c _ => snocFullSegEnd p.fullSegAux (s₀.planActivity m c) le_rfl
  | .startActivity (s := s₀) p b _ _ _ => snocFullSegEnd p.fullSegAux (s₀.startActivity b) le_rfl
  | .completeActivity (s := s₀) p _ b r l' hτ _ _ _ _ _ =>
    snocFullSegEnd p.fullSegAux (s₀.completeActivity b r l') hτ
  | .scheduleResources (s := s₀) p _ M_new hτ _ =>
    snocFullSegEnd p.fullSegAux (s₀.scheduleResources M_new) hτ
  | .completeCase (s := s₀) p _ b r hτ _ _ _ _ =>
    snocFullSegEnd p.fullSegAux (s₀.completeCase b r) hτ
  | .advanceToHorizon (s := s₀) p _ hτ => snocFullSegEnd p.fullSegAux s₀ hτ

/-- Every valid DTAP execution trace has a nonnegative current timestamp (`0 ≤ tr.currentTime`). -/
theorem DTAPTrace.currentTime_nonneg (tr : DTAPTrace P) : 0 ≤ tr.currentTime := by
  rcases tr with ⟨_, _, _, path⟩
  induction path with
  | init _ => exact le_rfl
  | caseArrival _ _ _ hτ _ _ ih => exact ih.trans hτ
  | planActivity _ _ _ _ ih => exact ih
  | startActivity _ _ _ _ _ ih => exact ih
  | completeActivity _ _ _ _ _ hτ _ _ _ _ _ ih => exact ih.trans hτ
  | scheduleResources _ _ _ hτ _ ih => exact ih.trans hτ
  | completeCase _ _ _ _ hτ _ _ _ _ ih => exact ih.trans hτ
  | advanceToHorizon _ _ hτ ih => exact ih.trans hτ

/-- Cumulative active-plus-busy case-hours `∑ c_k (τ_{k+1} - τ_k)` integrated horizontally across
all transition steps of a trace. -/
def DTAPTrace.cumulativeArea (tr : DTAPTrace P) : ℝ := tr.path.cumulativeAreaAux

/-- End-to-end `TransitionSegment` recording all transitions along `tr` on `[0, tr.currentTime]`. -/
def DTAPTrace.fullTraceSegment (tr : DTAPTrace P) : TransitionSegment M L := tr.path.fullSegAux.1

@[simp, grind =]
lemma DTAPTrace.startTime_fullTraceSegment (tr : DTAPTrace P) :
    tr.fullTraceSegment.startTime = 0 := tr.path.fullSegAux.2.1

@[simp, grind =]
lemma DTAPTrace.endTime_fullTraceSegment (tr : DTAPTrace P) :
    tr.fullTraceSegment.endTime = tr.currentTime := tr.path.fullSegAux.2.2.1

/-- Chronological list of decision-step transition segments `T_0, …, T_{t_max}` emitted at each
`PlanActivity` decision step along `tr` (Eq. (3)). -/
def DTAPTrace.decisionStepSegments (tr : DTAPTrace P) : List (TransitionSegment M L) :=
  tr.path.decisionSegsAux

/-- Trailing post-`t_max` transition segment from the last decision step (or `0` if none) up to
`tr.currentTime`. -/
def DTAPTrace.terminalSegment (tr : DTAPTrace P) : TransitionSegment M L :=
  tr.path.terminalSegAux.1

@[simp, grind =]
lemma DTAPTrace.endTime_terminalSegment (tr : DTAPTrace P) :
    tr.terminalSegment.endTime = tr.currentTime := tr.path.terminalSegAux.2.1

@[simp, grind =]
lemma DTAPTrace.endState_terminalSegment (tr : DTAPTrace P) :
    tr.terminalSegment.endState = tr.state := tr.path.terminalSegAux.2.2

/-- Total number `C_max = |C^a_τ| + |C^b_τ| + |C^c_τ|` of cases that have entered the DTAP system
along `tr` (Theorem 1). -/
def DTAPTrace.totalEnteredCases (tr : DTAPTrace P) : ℕ :=
  Multiset.card tr.state.activeCases + Multiset.card tr.state.busyCases +
    Multiset.card tr.completed

lemma DTAPTrace.totalEnteredCases_def (tr : DTAPTrace P) :
    tr.totalEnteredCases = Multiset.card tr.state.activeCases + Multiset.card tr.state.busyCases +
      Multiset.card tr.completed := by rfl

/-- Genuine total cycle time accumulated across all active/busy cases (truncated at
`tr.currentTime`) and all completed cases (`04_method.tex:141, 220`). -/
def DTAPTrace.totalCycleTime (tr : DTAPTrace P) : ℝ :=
  ((tr.state.activeCases + tr.state.busyCases).map
      (DTAPCase.truncatedCycleTime tr.currentTime)).sum +
    (tr.completed.map CompletedCase.cycleTime).sum

lemma DTAPTrace.totalCycleTime_def (tr : DTAPTrace P) :
    tr.totalCycleTime =
      ((tr.state.activeCases + tr.state.busyCases).map
          (DTAPCase.truncatedCycleTime tr.currentTime)).sum +
        (tr.completed.map CompletedCase.cycleTime).sum := by rfl

/-- Average cycle time `W = totalCycleTime / C_max` of cases that entered the system along `tr`
(`04_method.tex:220-223`). -/
def DTAPTrace.avgCycleTime (tr : DTAPTrace P) : ℝ :=
  tr.totalCycleTime / (tr.totalEnteredCases : ℝ)

lemma DTAPTrace.avgCycleTime_def (tr : DTAPTrace P) :
    tr.avgCycleTime = tr.totalCycleTime / (tr.totalEnteredCases : ℝ) := by rfl

/-- Discounted MDP episode decision return `∑_{t=0}^{t_max} γ^t r_t` accumulated over all
`PlanActivity` decisions along `tr` (Eq. (4)). -/
def DTAPTrace.episodeDecisionReturn (tr : DTAPTrace P) (γ : ℝ) : ℝ :=
  ∑ t : Fin tr.decisionStepSegments.length,
    γ ^ (t : ℕ) * (tr.decisionStepSegments.get t).decisionReward

lemma DTAPTrace.episodeDecisionReturn_def (tr : DTAPTrace P) (γ : ℝ) :
    tr.episodeDecisionReturn γ = ∑ t : Fin tr.decisionStepSegments.length,
      γ ^ (t : ℕ) * (tr.decisionStepSegments.get t).decisionReward := by rfl

/-- Post-`t_max` horizon truncation flush reward on `[θ_{t_max}, τ]` accounting for residual case
sojourn time after the final assignment decision. -/
def DTAPTrace.terminalHorizonReward (tr : DTAPTrace P) : ℝ :=
  tr.terminalSegment.decisionReward

lemma DTAPTrace.terminalHorizonReward_def (tr : DTAPTrace P) :
    tr.terminalHorizonReward = tr.terminalSegment.decisionReward := by rfl

/-- The post-`t_max` horizon flush reward is always nonpositive (`terminalHorizonReward ≤ 0`). -/
theorem DTAPTrace.terminalHorizonReward_nonpos (tr : DTAPTrace P) :
    tr.terminalHorizonReward ≤ 0 :=
  tr.terminalSegment.decisionReward_nonpos

/-- Undiscounted (`γ = 1`) episode decision return `R_{t_max} = ∑_{t=0}^{t_max} r_t` expressed as
the list sum of segment decision rewards. -/
theorem DTAPTrace.episodeDecisionReturn_one_eq_list_sum (tr : DTAPTrace P) :
    tr.episodeDecisionReturn 1 =
      (tr.decisionStepSegments.map TransitionSegment.decisionReward).sum := by
  rw [DTAPTrace.episodeDecisionReturn_def]
  simp only [one_pow, one_mul]
  have hfn :
      List.ofFn (fun t : Fin tr.decisionStepSegments.length ↦
        (tr.decisionStepSegments.get t).decisionReward) =
      tr.decisionStepSegments.map TransitionSegment.decisionReward :=
    List.ext_getElem (by simp) (by simp)
  rw [← List.sum_ofFn, hfn]

/-! ### 3. Public `DTAPTrace` Constructors and Segment Recurrences -/

/-- Initial empty trace at timestamp `0` with initial active resource pool `M₀ ⊆ M`. -/
def DTAPTrace.init (M₀ : Set M) : DTAPTrace P :=
  ⟨0, DTAPState.initial M₀, 0, DTAPPath.init (P := P) M₀⟩

/-- Append a `CaseArrival` transition at `τ' ≥ tr.currentTime` to a trace `tr`. -/
def DTAPTrace.caseArrival (tr : DTAPTrace P) (τ' : ℝ) (c : DTAPCase L)
    (hτ : tr.currentTime ≤ τ') (hact : c.activity = P.startAct) (harr : c.arrivalTime = τ') :
    DTAPTrace P :=
  ⟨τ', tr.state.caseArrival c, tr.completed, tr.path.caseArrival τ' c hτ hact harr⟩

/-- Append a `PlanActivity` assignment decision at `tr.currentTime` to `tr`. -/
def DTAPTrace.planActivity (tr : DTAPTrace P) (m : M) (c : DTAPCase L)
    (hfeas : tr.state.IsFeasibleCaseAssignment P m c) : DTAPTrace P :=
  ⟨tr.currentTime, tr.state.planActivity m c, tr.completed, tr.path.planActivity m c hfeas⟩

/-- Append a `StartActivity` transition at `tr.currentTime` to `tr`. -/
def DTAPTrace.startActivity (tr : DTAPTrace P) (b : DTAPAssignment M L)
    (hm : b.resource ∈ tr.state.busyResources) (hc : b.taskCase ∈ tr.state.busyCases)
    (hcomp : tr.currentTime ≤ b.completionTime) : DTAPTrace P :=
  ⟨tr.currentTime, tr.state.startActivity b, tr.completed, tr.path.startActivity b hm hc hcomp⟩

/-- Append a non-terminal `CompleteActivity` transition at `τ' ≥ tr.currentTime` to `tr`. -/
def DTAPTrace.completeActivity (tr : DTAPTrace P) (τ' : ℝ) (b : DTAPAssignment M L)
    (retainResource : Bool) (l' : L) (hτ : tr.currentTime ≤ τ')
    (hb : b ∈ tr.state.assignments) (hc : b.taskCase ∈ tr.state.busyCases)
    (htime : b.completionTime = τ') (hsupp : l' ∈ (P.fTrans b.taskCase.activity).support)
    (hne : l' ≠ P.endAct) : DTAPTrace P :=
  ⟨τ', tr.state.completeActivity b retainResource l', tr.completed,
    tr.path.completeActivity τ' b retainResource l' hτ hb hc htime hsupp hne⟩

/-- Append a `ScheduleResources` transition at `τ' ≥ tr.currentTime` to `tr`. -/
def DTAPTrace.scheduleResources (tr : DTAPTrace P) (τ' : ℝ) (M_new : Set M)
    (hτ : tr.currentTime ≤ τ') (hdisj : Disjoint M_new tr.state.busyResources) :
    DTAPTrace P :=
  ⟨τ', tr.state.scheduleResources M_new, tr.completed,
    tr.path.scheduleResources τ' M_new hτ hdisj⟩

/-- Append a terminal `CompleteCase` transition at `τ' ≥ tr.currentTime` to `tr`. -/
def DTAPTrace.completeCase (tr : DTAPTrace P) (τ' : ℝ) (b : DTAPAssignment M L)
    (retainResource : Bool) (hτ : tr.currentTime ≤ τ') (hb : b ∈ tr.state.assignments)
    (hc : b.taskCase ∈ tr.state.busyCases) (htime : b.completionTime = τ')
    (hend : P.endAct ∈ (P.fTrans b.taskCase.activity).support) : DTAPTrace P :=
  ⟨τ', tr.state.completeCase b retainResource, ⟨b.taskCase, τ'⟩ ::ₘ tr.completed,
    tr.path.completeCase τ' b retainResource hτ hb hc htime hend⟩

/-- Advance `tr.currentTime` monotonically to `τ' ≥ tr.currentTime` without changing state. -/
def DTAPTrace.advanceToHorizon (tr : DTAPTrace P) (τ' : ℝ) (hτ : tr.currentTime ≤ τ') :
    DTAPTrace P :=
  ⟨τ', tr.state, tr.completed, tr.path.advanceToHorizon τ' hτ⟩

lemma DTAPTrace.init_def (M₀ : Set M) :
    DTAPTrace.init (P := P) M₀ = ⟨0, DTAPState.initial M₀, 0, DTAPPath.init (P := P) M₀⟩ := by rfl

lemma DTAPTrace.caseArrival_def (tr : DTAPTrace P) (τ' : ℝ) (c : DTAPCase L)
    (hτ : tr.currentTime ≤ τ') (hact : c.activity = P.startAct) (harr : c.arrivalTime = τ') :
    tr.caseArrival τ' c hτ hact harr =
      ⟨τ', tr.state.caseArrival c, tr.completed, tr.path.caseArrival τ' c hτ hact harr⟩ := by rfl

lemma DTAPTrace.planActivity_def (tr : DTAPTrace P) (m : M) (c : DTAPCase L)
    (hfeas : tr.state.IsFeasibleCaseAssignment P m c) :
    tr.planActivity m c hfeas =
      ⟨tr.currentTime, tr.state.planActivity m c, tr.completed, tr.path.planActivity m c hfeas⟩ :=
  by rfl

lemma DTAPTrace.startActivity_def (tr : DTAPTrace P) (b : DTAPAssignment M L)
    (hm : b.resource ∈ tr.state.busyResources) (hc : b.taskCase ∈ tr.state.busyCases)
    (hcomp : tr.currentTime ≤ b.completionTime) :
    tr.startActivity b hm hc hcomp =
      ⟨tr.currentTime, tr.state.startActivity b, tr.completed,
        tr.path.startActivity b hm hc hcomp⟩ := by rfl

lemma DTAPTrace.completeActivity_def (tr : DTAPTrace P) (τ' : ℝ) (b : DTAPAssignment M L)
    (retainResource : Bool) (l' : L) (hτ : tr.currentTime ≤ τ')
    (hb : b ∈ tr.state.assignments) (hc : b.taskCase ∈ tr.state.busyCases)
    (htime : b.completionTime = τ') (hsupp : l' ∈ (P.fTrans b.taskCase.activity).support)
    (hne : l' ≠ P.endAct) :
    tr.completeActivity τ' b retainResource l' hτ hb hc htime hsupp hne =
      ⟨τ', tr.state.completeActivity b retainResource l', tr.completed,
        tr.path.completeActivity τ' b retainResource l' hτ hb hc htime hsupp hne⟩ := by rfl

lemma DTAPTrace.scheduleResources_def (tr : DTAPTrace P) (τ' : ℝ) (M_new : Set M)
    (hτ : tr.currentTime ≤ τ') (hdisj : Disjoint M_new tr.state.busyResources) :
    tr.scheduleResources τ' M_new hτ hdisj =
      ⟨τ', tr.state.scheduleResources M_new, tr.completed,
        tr.path.scheduleResources τ' M_new hτ hdisj⟩ := by rfl

lemma DTAPTrace.completeCase_def (tr : DTAPTrace P) (τ' : ℝ) (b : DTAPAssignment M L)
    (retainResource : Bool) (hτ : tr.currentTime ≤ τ') (hb : b ∈ tr.state.assignments)
    (hc : b.taskCase ∈ tr.state.busyCases) (htime : b.completionTime = τ')
    (hend : P.endAct ∈ (P.fTrans b.taskCase.activity).support) :
    tr.completeCase τ' b retainResource hτ hb hc htime hend =
      ⟨τ', tr.state.completeCase b retainResource, ⟨b.taskCase, τ'⟩ ::ₘ tr.completed,
        tr.path.completeCase τ' b retainResource hτ hb hc htime hend⟩ := by rfl

lemma DTAPTrace.advanceToHorizon_def (tr : DTAPTrace P) (τ' : ℝ) (hτ : tr.currentTime ≤ τ') :
    tr.advanceToHorizon τ' hτ =
      ⟨τ', tr.state, tr.completed, tr.path.advanceToHorizon τ' hτ⟩ := by rfl

lemma DTAPTrace.terminalSegment_init (M₀ : Set M) :
    (DTAPTrace.init (P := P) M₀).terminalSegment =
      TransitionSegment.singleton 0 (DTAPState.initial M₀) := by rfl

lemma DTAPTrace.terminalSegment_caseArrival (tr : DTAPTrace P) (τ' : ℝ) (c : DTAPCase L)
    (hτ : tr.currentTime ≤ τ') (hact : c.activity = P.startAct) (harr : c.arrivalTime = τ') :
    (tr.caseArrival τ' c hτ hact harr).terminalSegment =
      tr.terminalSegment.snoc τ' (tr.state.caseArrival c)
        (tr.endTime_terminalSegment.trans_le hτ) := by rfl

lemma DTAPTrace.terminalSegment_planActivity (tr : DTAPTrace P) (m : M) (c : DTAPCase L)
    (hfeas : tr.state.IsFeasibleCaseAssignment P m c) :
    (tr.planActivity m c hfeas).terminalSegment =
      TransitionSegment.singleton tr.currentTime (tr.state.planActivity m c) := by rfl

lemma DTAPTrace.terminalSegment_startActivity (tr : DTAPTrace P) (b : DTAPAssignment M L)
    (hm : b.resource ∈ tr.state.busyResources) (hc : b.taskCase ∈ tr.state.busyCases)
    (hcomp : tr.currentTime ≤ b.completionTime) :
    (tr.startActivity b hm hc hcomp).terminalSegment =
      tr.terminalSegment.snoc tr.currentTime (tr.state.startActivity b)
        tr.endTime_terminalSegment.le := by rfl

lemma DTAPTrace.terminalSegment_completeActivity (tr : DTAPTrace P) (τ' : ℝ)
    (b : DTAPAssignment M L) (r : Bool) (l' : L) (hτ : tr.currentTime ≤ τ')
    (hb : b ∈ tr.state.assignments) (hc : b.taskCase ∈ tr.state.busyCases)
    (htime : b.completionTime = τ') (hsupp : l' ∈ (P.fTrans b.taskCase.activity).support)
    (hne : l' ≠ P.endAct) :
    (tr.completeActivity τ' b r l' hτ hb hc htime hsupp hne).terminalSegment =
      tr.terminalSegment.snoc τ' (tr.state.completeActivity b r l')
        (tr.endTime_terminalSegment.trans_le hτ) := by rfl

lemma DTAPTrace.terminalSegment_scheduleResources (tr : DTAPTrace P) (τ' : ℝ) (M_new : Set M)
    (hτ : tr.currentTime ≤ τ') (hdisj : Disjoint M_new tr.state.busyResources) :
    (tr.scheduleResources τ' M_new hτ hdisj).terminalSegment =
      tr.terminalSegment.snoc τ' (tr.state.scheduleResources M_new)
        (tr.endTime_terminalSegment.trans_le hτ) := by rfl

lemma DTAPTrace.terminalSegment_completeCase (tr : DTAPTrace P) (τ' : ℝ)
    (b : DTAPAssignment M L) (r : Bool) (hτ : tr.currentTime ≤ τ')
    (hb : b ∈ tr.state.assignments) (hc : b.taskCase ∈ tr.state.busyCases)
    (htime : b.completionTime = τ') (hend : P.endAct ∈ (P.fTrans b.taskCase.activity).support) :
    (tr.completeCase τ' b r hτ hb hc htime hend).terminalSegment =
      tr.terminalSegment.snoc τ' (tr.state.completeCase b r)
        (tr.endTime_terminalSegment.trans_le hτ) := by rfl

lemma DTAPTrace.terminalSegment_advanceToHorizon (tr : DTAPTrace P) (τ' : ℝ)
    (hτ : tr.currentTime ≤ τ') :
    (tr.advanceToHorizon τ' hτ).terminalSegment =
      tr.terminalSegment.snoc τ' tr.state (tr.endTime_terminalSegment.trans_le hτ) := by rfl

@[simp, grind =]
lemma DTAPTrace.decisionStepSegments_init (M₀ : Set M) :
    (DTAPTrace.init (P := P) M₀).decisionStepSegments = [] := by rfl

@[simp, grind =]
lemma DTAPTrace.decisionStepSegments_caseArrival (tr : DTAPTrace P) (τ' : ℝ) (c : DTAPCase L)
    (hτ : tr.currentTime ≤ τ') (hact : c.activity = P.startAct) (harr : c.arrivalTime = τ') :
    (tr.caseArrival τ' c hτ hact harr).decisionStepSegments = tr.decisionStepSegments := by rfl

lemma DTAPTrace.decisionStepSegments_planActivity (tr : DTAPTrace P) (m : M) (c : DTAPCase L)
    (hfeas : tr.state.IsFeasibleCaseAssignment P m c) :
    (tr.planActivity m c hfeas).decisionStepSegments =
      tr.decisionStepSegments ++ [tr.terminalSegment.snoc tr.currentTime
        (tr.state.planActivity m c) tr.endTime_terminalSegment.le] := by rfl

@[simp, grind =]
lemma DTAPTrace.decisionStepSegments_startActivity (tr : DTAPTrace P) (b : DTAPAssignment M L)
    (hm : b.resource ∈ tr.state.busyResources) (hc : b.taskCase ∈ tr.state.busyCases)
    (hcomp : tr.currentTime ≤ b.completionTime) :
    (tr.startActivity b hm hc hcomp).decisionStepSegments = tr.decisionStepSegments := by rfl

@[simp, grind =]
lemma DTAPTrace.decisionStepSegments_completeActivity (tr : DTAPTrace P) (τ' : ℝ)
    (b : DTAPAssignment M L) (r : Bool) (l' : L) (hτ : tr.currentTime ≤ τ')
    (hb : b ∈ tr.state.assignments) (hc : b.taskCase ∈ tr.state.busyCases)
    (htime : b.completionTime = τ') (hsupp : l' ∈ (P.fTrans b.taskCase.activity).support)
    (hne : l' ≠ P.endAct) :
    (tr.completeActivity τ' b r l' hτ hb hc htime hsupp hne).decisionStepSegments =
      tr.decisionStepSegments := by rfl

@[simp, grind =]
lemma DTAPTrace.decisionStepSegments_scheduleResources (tr : DTAPTrace P) (τ' : ℝ)
    (M_new : Set M) (hτ : tr.currentTime ≤ τ')
    (hdisj : Disjoint M_new tr.state.busyResources) :
    (tr.scheduleResources τ' M_new hτ hdisj).decisionStepSegments = tr.decisionStepSegments :=
  by rfl

@[simp, grind =]
lemma DTAPTrace.decisionStepSegments_completeCase (tr : DTAPTrace P) (τ' : ℝ)
    (b : DTAPAssignment M L) (r : Bool) (hτ : tr.currentTime ≤ τ')
    (hb : b ∈ tr.state.assignments) (hc : b.taskCase ∈ tr.state.busyCases)
    (htime : b.completionTime = τ') (hend : P.endAct ∈ (P.fTrans b.taskCase.activity).support) :
    (tr.completeCase τ' b r hτ hb hc htime hend).decisionStepSegments =
      tr.decisionStepSegments := by rfl

@[simp, grind =]
lemma DTAPTrace.decisionStepSegments_advanceToHorizon (tr : DTAPTrace P) (τ' : ℝ)
    (hτ : tr.currentTime ≤ τ') :
    (tr.advanceToHorizon τ' hτ).decisionStepSegments = tr.decisionStepSegments := by rfl

@[simp, grind =]
lemma DTAPTrace.cumulativeArea_init (M₀ : Set M) :
    (DTAPTrace.init (P := P) M₀).cumulativeArea = 0 := by rfl

@[simp, grind =]
lemma DTAPTrace.cumulativeArea_caseArrival (tr : DTAPTrace P) (τ' : ℝ) (c : DTAPCase L)
    (hτ : tr.currentTime ≤ τ') (hact : c.activity = P.startAct) (harr : c.arrivalTime = τ') :
    (tr.caseArrival τ' c hτ hact harr).cumulativeArea =
      tr.cumulativeArea + (tr.state.systemCaseCount : ℝ) * (τ' - tr.currentTime) := by rfl

@[simp, grind =]
lemma DTAPTrace.cumulativeArea_planActivity (tr : DTAPTrace P) (m : M) (c : DTAPCase L)
    (hfeas : tr.state.IsFeasibleCaseAssignment P m c) :
    (tr.planActivity m c hfeas).cumulativeArea = tr.cumulativeArea := by rfl

@[simp, grind =]
lemma DTAPTrace.cumulativeArea_startActivity (tr : DTAPTrace P) (b : DTAPAssignment M L)
    (hm : b.resource ∈ tr.state.busyResources) (hc : b.taskCase ∈ tr.state.busyCases)
    (hcomp : tr.currentTime ≤ b.completionTime) :
    (tr.startActivity b hm hc hcomp).cumulativeArea = tr.cumulativeArea := by rfl

@[simp, grind =]
lemma DTAPTrace.cumulativeArea_completeActivity (tr : DTAPTrace P) (τ' : ℝ)
    (b : DTAPAssignment M L) (r : Bool) (l' : L) (hτ : tr.currentTime ≤ τ')
    (hb : b ∈ tr.state.assignments) (hc : b.taskCase ∈ tr.state.busyCases)
    (htime : b.completionTime = τ') (hsupp : l' ∈ (P.fTrans b.taskCase.activity).support)
    (hne : l' ≠ P.endAct) :
    (tr.completeActivity τ' b r l' hτ hb hc htime hsupp hne).cumulativeArea =
      tr.cumulativeArea + (tr.state.systemCaseCount : ℝ) * (τ' - tr.currentTime) := by rfl

@[simp, grind =]
lemma DTAPTrace.cumulativeArea_scheduleResources (tr : DTAPTrace P) (τ' : ℝ)
    (M_new : Set M) (hτ : tr.currentTime ≤ τ')
    (hdisj : Disjoint M_new tr.state.busyResources) :
    (tr.scheduleResources τ' M_new hτ hdisj).cumulativeArea =
      tr.cumulativeArea + (tr.state.systemCaseCount : ℝ) * (τ' - tr.currentTime) := by rfl

@[simp, grind =]
lemma DTAPTrace.cumulativeArea_completeCase (tr : DTAPTrace P) (τ' : ℝ)
    (b : DTAPAssignment M L) (r : Bool) (hτ : tr.currentTime ≤ τ')
    (hb : b ∈ tr.state.assignments) (hc : b.taskCase ∈ tr.state.busyCases)
    (htime : b.completionTime = τ') (hend : P.endAct ∈ (P.fTrans b.taskCase.activity).support) :
    (tr.completeCase τ' b r hτ hb hc htime hend).cumulativeArea =
      tr.cumulativeArea + (tr.state.systemCaseCount : ℝ) * (τ' - tr.currentTime) := by rfl

@[simp, grind =]
lemma DTAPTrace.cumulativeArea_advanceToHorizon (tr : DTAPTrace P) (τ' : ℝ)
    (hτ : tr.currentTime ≤ τ') :
    (tr.advanceToHorizon τ' hτ).cumulativeArea =
      tr.cumulativeArea + (tr.state.systemCaseCount : ℝ) * (τ' - tr.currentTime) := by rfl

/-- For every trace `tr`, `tr.fullTraceSegment.decisionReward = - tr.cumulativeArea`. -/
theorem DTAPTrace.fullTraceSegment_decisionReward (tr : DTAPTrace P) :
    tr.fullTraceSegment.decisionReward = - tr.cumulativeArea := by
  rcases tr with ⟨_, _, _, path⟩
  change path.fullSegAux.1.decisionReward = - path.cumulativeAreaAux
  induction path with
  | init _ => simp [DTAPPath.fullSegAux, DTAPPath.cumulativeAreaAux]
  | caseArrival _ _ _ _ _ _ ih =>
    simp only [DTAPPath.fullSegAux, decisionReward_snocFullSegEnd,
      DTAPPath.cumulativeAreaAux] at ih ⊢; linarith
  | planActivity _ _ _ _ ih =>
    simp only [DTAPPath.fullSegAux, decisionReward_snocFullSegEnd, sub_self, mul_zero, sub_zero,
      DTAPPath.cumulativeAreaAux] at ih ⊢; exact ih
  | startActivity _ _ _ _ _ ih =>
    simp only [DTAPPath.fullSegAux, decisionReward_snocFullSegEnd, sub_self, mul_zero, sub_zero,
      DTAPPath.cumulativeAreaAux] at ih ⊢; exact ih
  | completeActivity _ _ _ _ _ _ _ _ _ _ _ ih =>
    simp only [DTAPPath.fullSegAux, decisionReward_snocFullSegEnd,
      DTAPPath.cumulativeAreaAux] at ih ⊢; linarith
  | scheduleResources _ _ _ _ _ ih =>
    simp only [DTAPPath.fullSegAux, decisionReward_snocFullSegEnd,
      DTAPPath.cumulativeAreaAux] at ih ⊢; linarith
  | completeCase _ _ _ _ _ _ _ _ _ ih =>
    simp only [DTAPPath.fullSegAux, decisionReward_snocFullSegEnd,
      DTAPPath.cumulativeAreaAux] at ih ⊢; linarith
  | advanceToHorizon _ _ _ ih =>
    simp only [DTAPPath.fullSegAux, decisionReward_snocFullSegEnd,
      DTAPPath.cumulativeAreaAux] at ih ⊢; linarith

/-- Sum of decision-step rewards plus `terminalHorizonReward` equals `- tr.cumulativeArea`. -/
theorem DTAPTrace.episodeDecisionReturn_one_add_terminalHorizonReward_eq_neg_cumulativeArea
    (tr : DTAPTrace P) :
    tr.episodeDecisionReturn 1 + tr.terminalHorizonReward = - tr.cumulativeArea := by
  rw [tr.episodeDecisionReturn_one_eq_list_sum, DTAPTrace.terminalHorizonReward_def]
  rcases tr with ⟨_, _, _, path⟩
  change (path.decisionSegsAux.map TransitionSegment.decisionReward).sum +
      path.terminalSegAux.1.decisionReward = - path.cumulativeAreaAux
  induction path with
  | init _ =>
    simp [DTAPPath.decisionSegsAux, DTAPPath.terminalSegAux, DTAPPath.cumulativeAreaAux]
  | caseArrival _ _ _ _ _ _ ih =>
    simp only [DTAPPath.decisionSegsAux, DTAPPath.terminalSegAux, decisionReward_snocSegEnd,
      DTAPPath.cumulativeAreaAux] at ih ⊢; linarith
  | planActivity _ _ _ _ ih =>
    simp only [DTAPPath.decisionSegsAux, DTAPPath.terminalSegAux, List.map_append, List.sum_append,
      List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, decisionReward_snocSegEnd,
      TransitionSegment.decisionReward_singleton, sub_self, mul_zero, sub_zero,
      DTAPPath.cumulativeAreaAux] at ih ⊢; exact ih
  | startActivity _ _ _ _ _ ih =>
    simp only [DTAPPath.decisionSegsAux, DTAPPath.terminalSegAux, decisionReward_snocSegEnd,
      sub_self, mul_zero, sub_zero, DTAPPath.cumulativeAreaAux] at ih ⊢; exact ih
  | completeActivity _ _ _ _ _ _ _ _ _ _ _ ih =>
    simp only [DTAPPath.decisionSegsAux, DTAPPath.terminalSegAux, decisionReward_snocSegEnd,
      DTAPPath.cumulativeAreaAux] at ih ⊢; linarith
  | scheduleResources _ _ _ _ _ ih =>
    simp only [DTAPPath.decisionSegsAux, DTAPPath.terminalSegAux, decisionReward_snocSegEnd,
      DTAPPath.cumulativeAreaAux] at ih ⊢; linarith
  | completeCase _ _ _ _ _ _ _ _ _ ih =>
    simp only [DTAPPath.decisionSegsAux, DTAPPath.terminalSegAux, decisionReward_snocSegEnd,
      DTAPPath.cumulativeAreaAux] at ih ⊢; linarith
  | advanceToHorizon _ _ _ ih =>
    simp only [DTAPPath.decisionSegsAux, DTAPPath.terminalSegAux, decisionReward_snocSegEnd,
      DTAPPath.cumulativeAreaAux] at ih ⊢; linarith

end DTAPTraceAPI

end Papers.arxiv_2504_19933
