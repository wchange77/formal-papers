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

public import Papers.arxiv_2504_19933.Problem

/-!
# Dynamic Task Assignment Problem: State Transitions and Invariants

Formalizes Section 3.3 of `arXiv:2504.19933v1` (*Problem Behavior*) under standard Lean axioms on
`DTAPInstance` and `DTAPState` from `Papers.arxiv_2504_19933.Problem`:

- **Transition operators**: state update functions `DTAPState.caseArrival`,
  `DTAPState.planActivity`, `DTAPState.startActivity`, `DTAPState.completeActivity`,
  `DTAPState.scheduleResources`, and `DTAPState.completeCase` with `@[simp, grind =]` field laws.
- **Timed single-step transition relation**: support-level inductive `DTAPTransition` encoding all
  six transition rules (Definition 3.3) and monotone simulation-time progression.
- **Stochastic and calendar-consistent refinement**: `DTAPState.IsCalendarConsistentSchedule`,
  `DTAPState.IsScheduleConsistentRetain`, and `IsStochasticTransition` enforcing positive
  interarrival/completion durations in the supports of `interarrivalMeasure` and
  `completionMeasure`, `fTrans` support routing, and hourly calendar scheduling (`P`, `V`), proved
  to embed into `DTAPTransition` via `IsStochasticTransition.toDTAPTransition`.
- **Invariants**: exact active-plus-busy case-count (`systemCaseCount`) laws and preservation of
  structural state well-formedness (`DTAPState.WellFormed`) across every transition.

## Main declarations

- `Papers.arxiv_2504_19933.DTAPState.caseArrival`,
  `Papers.arxiv_2504_19933.DTAPState.planActivity`,
  `Papers.arxiv_2504_19933.DTAPState.startActivity`,
  `Papers.arxiv_2504_19933.DTAPState.completeActivity`,
  `Papers.arxiv_2504_19933.DTAPState.scheduleResources`,
  `Papers.arxiv_2504_19933.DTAPState.completeCase`.
- `Papers.arxiv_2504_19933.DTAPTransition`, `Papers.arxiv_2504_19933.DTAPTransition.time_le`.
- `Papers.arxiv_2504_19933.DTAPState.IsCalendarConsistentSchedule`,
  `Papers.arxiv_2504_19933.DTAPState.IsScheduleConsistentRetain`,
  `Papers.arxiv_2504_19933.IsStochasticTransition`,
  `Papers.arxiv_2504_19933.IsStochasticTransition.toDTAPTransition`.
- `Papers.arxiv_2504_19933.DTAPState.systemCaseCount_caseArrival`,
  `Papers.arxiv_2504_19933.DTAPState.systemCaseCount_planActivity`,
  `Papers.arxiv_2504_19933.DTAPState.systemCaseCount_completeActivity`,
  `Papers.arxiv_2504_19933.DTAPState.systemCaseCount_completeCase`.
- `Papers.arxiv_2504_19933.DTAPState.WellFormed.caseArrival`,
  `Papers.arxiv_2504_19933.DTAPState.WellFormed.planActivity`,
  `Papers.arxiv_2504_19933.DTAPState.WellFormed.startActivity`,
  `Papers.arxiv_2504_19933.DTAPState.WellFormed.scheduleResources`,
  `Papers.arxiv_2504_19933.DTAPState.WellFormed.completeActivity`,
  `Papers.arxiv_2504_19933.DTAPState.WellFormed.completeCase`.

## Source correspondence

Corresponds to `03_problem_description.tex` (`arXiv:2504.19933v1`,
L87–108, Definition 3.3).
-/

public section
noncomputable section

namespace Papers.arxiv_2504_19933

universe u v

/-! ### 1. DTAP State Transition Operators (Definition 3.3) -/

section DTAPTransitions
variable {M : Type u} {L : Type v}

/-- **Case Arrival** (Definition 3.3): a new case `c` (initialized at `startAct`) enters the
active-case multiset `C^a_τ`. -/
def DTAPState.caseArrival (s : DTAPState M L) (c : DTAPCase L) : DTAPState M L :=
  { s with activeCases := c ::ₘ s.activeCases }

@[simp, grind =]
lemma DTAPState.caseArrival_activeCases (s : DTAPState M L) (c : DTAPCase L) :
    (s.caseArrival c).activeCases = c ::ₘ s.activeCases := by rfl

@[simp, grind =]
lemma DTAPState.caseArrival_busyCases (s : DTAPState M L) (c : DTAPCase L) :
    (s.caseArrival c).busyCases = s.busyCases := by rfl

@[simp, grind =]
lemma DTAPState.caseArrival_activeResources (s : DTAPState M L) (c : DTAPCase L) :
    (s.caseArrival c).activeResources = s.activeResources := by rfl

@[simp, grind =]
lemma DTAPState.caseArrival_busyResources (s : DTAPState M L) (c : DTAPCase L) :
    (s.caseArrival c).busyResources = s.busyResources := by rfl

@[simp, grind =]
lemma DTAPState.caseArrival_assignments (s : DTAPState M L) (c : DTAPCase L) :
    (s.caseArrival c).assignments = s.assignments := by rfl

@[simp, grind =]
lemma DTAPState.caseArrival_decisionStep (s : DTAPState M L) (c : DTAPCase L) :
    (s.caseArrival c).decisionStep = s.decisionStep := by rfl

/-- **Plan Activity** (Definition 3.3): assigns active resource `m` to active case `c`,
moving `m` from `M^a` to `M^b`, moving `c` from `C^a` to `C^b`, and advancing `t ↦ t + 1`. -/
def DTAPState.planActivity [DecidableEq (DTAPCase L)]
    (s : DTAPState M L) (m : M) (c : DTAPCase L) : DTAPState M L where
  activeResources := s.activeResources \ {m}
  busyResources := s.busyResources ∪ {m}
  activeCases := s.activeCases.erase c
  busyCases := c ::ₘ s.busyCases
  assignments := s.assignments
  decisionStep := s.decisionStep + 1

@[simp, grind =]
lemma DTAPState.planActivity_activeResources [DecidableEq (DTAPCase L)]
    (s : DTAPState M L) (m : M) (c : DTAPCase L) :
    (s.planActivity m c).activeResources = s.activeResources \ {m} := by rfl

@[simp, grind =]
lemma DTAPState.planActivity_busyResources [DecidableEq (DTAPCase L)]
    (s : DTAPState M L) (m : M) (c : DTAPCase L) :
    (s.planActivity m c).busyResources = s.busyResources ∪ {m} := by rfl

@[simp, grind =]
lemma DTAPState.planActivity_activeCases [DecidableEq (DTAPCase L)]
    (s : DTAPState M L) (m : M) (c : DTAPCase L) :
    (s.planActivity m c).activeCases = s.activeCases.erase c := by rfl

@[simp, grind =]
lemma DTAPState.planActivity_busyCases [DecidableEq (DTAPCase L)]
    (s : DTAPState M L) (m : M) (c : DTAPCase L) :
    (s.planActivity m c).busyCases = c ::ₘ s.busyCases := by rfl

@[simp, grind =]
lemma DTAPState.planActivity_assignments [DecidableEq (DTAPCase L)]
    (s : DTAPState M L) (m : M) (c : DTAPCase L) :
    (s.planActivity m c).assignments = s.assignments := by rfl

@[simp, grind =]
lemma DTAPState.planActivity_decisionStep [DecidableEq (DTAPCase L)]
    (s : DTAPState M L) (m : M) (c : DTAPCase L) :
    (s.planActivity m c).decisionStep = s.decisionStep + 1 := by rfl

/-- **Start Activity** (Definition 3.3): records the sampled completion timestamp `τ_comp` for
assignment `(m, c)` by inserting `(m, c, τ_comp)` into `B_τ` without advancing simulation time. -/
def DTAPState.startActivity (s : DTAPState M L) (b : DTAPAssignment M L) : DTAPState M L :=
  { s with assignments := s.assignments ∪ {b} }

@[simp, grind =]
lemma DTAPState.startActivity_assignments (s : DTAPState M L) (b : DTAPAssignment M L) :
    (s.startActivity b).assignments = s.assignments ∪ {b} := by rfl

@[simp, grind =]
lemma DTAPState.startActivity_activeCases (s : DTAPState M L) (b : DTAPAssignment M L) :
    (s.startActivity b).activeCases = s.activeCases := by rfl

@[simp, grind =]
lemma DTAPState.startActivity_busyCases (s : DTAPState M L) (b : DTAPAssignment M L) :
    (s.startActivity b).busyCases = s.busyCases := by rfl

@[simp, grind =]
lemma DTAPState.startActivity_activeResources (s : DTAPState M L) (b : DTAPAssignment M L) :
    (s.startActivity b).activeResources = s.activeResources := by rfl

@[simp, grind =]
lemma DTAPState.startActivity_busyResources (s : DTAPState M L) (b : DTAPAssignment M L) :
    (s.startActivity b).busyResources = s.busyResources := by rfl

@[simp, grind =]
lemma DTAPState.startActivity_decisionStep (s : DTAPState M L) (b : DTAPAssignment M L) :
    (s.startActivity b).decisionStep = s.decisionStep := by rfl

/-- **Complete Activity** (non-terminal next activity `l' ≠ endAct`, Definition 3.3): removes
`b` from `B_τ`, frees `b.resource` from `M^b_τ` (returning it to `M^a_τ` iff `retainResource`), and
moves `b.taskCase` from `C^b_τ` back to `C^a_τ` with updated current activity `l'`. -/
def DTAPState.completeActivity [DecidableEq (DTAPCase L)]
    (s : DTAPState M L) (b : DTAPAssignment M L) (retainResource : Bool) (l' : L) :
    DTAPState M L where
  activeResources := if retainResource then s.activeResources ∪ {b.resource} else s.activeResources
  busyResources := s.busyResources \ {b.resource}
  activeCases := b.taskCase.withActivity l' ::ₘ s.activeCases
  busyCases := s.busyCases.erase b.taskCase
  assignments := s.assignments \ {b}
  decisionStep := s.decisionStep

@[simp, grind =]
lemma DTAPState.completeActivity_activeResources [DecidableEq (DTAPCase L)]
    (s : DTAPState M L) (b : DTAPAssignment M L) (retainResource : Bool) (l' : L) :
    (s.completeActivity b retainResource l').activeResources =
      if retainResource then s.activeResources ∪ {b.resource} else s.activeResources := by rfl

@[simp, grind =]
lemma DTAPState.completeActivity_busyResources [DecidableEq (DTAPCase L)]
    (s : DTAPState M L) (b : DTAPAssignment M L) (retainResource : Bool) (l' : L) :
    (s.completeActivity b retainResource l').busyResources = s.busyResources \ {b.resource} :=
  by rfl

@[simp, grind =]
lemma DTAPState.completeActivity_activeCases [DecidableEq (DTAPCase L)]
    (s : DTAPState M L) (b : DTAPAssignment M L) (retainResource : Bool) (l' : L) :
    (s.completeActivity b retainResource l').activeCases =
      b.taskCase.withActivity l' ::ₘ s.activeCases := by rfl

@[simp, grind =]
lemma DTAPState.completeActivity_busyCases [DecidableEq (DTAPCase L)]
    (s : DTAPState M L) (b : DTAPAssignment M L) (retainResource : Bool) (l' : L) :
    (s.completeActivity b retainResource l').busyCases = s.busyCases.erase b.taskCase := by rfl

@[simp, grind =]
lemma DTAPState.completeActivity_assignments [DecidableEq (DTAPCase L)]
    (s : DTAPState M L) (b : DTAPAssignment M L) (retainResource : Bool) (l' : L) :
    (s.completeActivity b retainResource l').assignments = s.assignments \ {b} := by rfl

@[simp, grind =]
lemma DTAPState.completeActivity_decisionStep [DecidableEq (DTAPCase L)]
    (s : DTAPState M L) (b : DTAPAssignment M L) (retainResource : Bool) (l' : L) :
    (s.completeActivity b retainResource l').decisionStep = s.decisionStep := by rfl

/-- **Schedule Resources** (Definition 3.3): adjusts the active-resource pool to a resampled
subset `M_new ⊆ M \ M^b_τ` according to calendar `P` and weights `V`. -/
def DTAPState.scheduleResources (s : DTAPState M L) (M_new : Set M) : DTAPState M L :=
  { s with activeResources := M_new }

@[simp, grind =]
lemma DTAPState.scheduleResources_activeResources (s : DTAPState M L) (M_new : Set M) :
    (s.scheduleResources M_new).activeResources = M_new := by rfl

@[simp, grind =]
lemma DTAPState.scheduleResources_busyResources (s : DTAPState M L) (M_new : Set M) :
    (s.scheduleResources M_new).busyResources = s.busyResources := by rfl

@[simp, grind =]
lemma DTAPState.scheduleResources_activeCases (s : DTAPState M L) (M_new : Set M) :
    (s.scheduleResources M_new).activeCases = s.activeCases := by rfl

@[simp, grind =]
lemma DTAPState.scheduleResources_busyCases (s : DTAPState M L) (M_new : Set M) :
    (s.scheduleResources M_new).busyCases = s.busyCases := by rfl

@[simp, grind =]
lemma DTAPState.scheduleResources_assignments (s : DTAPState M L) (M_new : Set M) :
    (s.scheduleResources M_new).assignments = s.assignments := by rfl

@[simp, grind =]
lemma DTAPState.scheduleResources_decisionStep (s : DTAPState M L) (M_new : Set M) :
    (s.scheduleResources M_new).decisionStep = s.decisionStep := by rfl

/-- **Complete Case** (Definition 3.3): when a completed activity reaches `endAct`, removes
`b` from `B_τ`, releases `b.resource` from `M^b_τ` (returning it to `M^a_τ` iff `retainResource`),
and removes `b.taskCase` from `C^b_τ` without reinserting it into `C^a_τ`. -/
def DTAPState.completeCase [DecidableEq (DTAPCase L)]
    (s : DTAPState M L) (b : DTAPAssignment M L) (retainResource : Bool) : DTAPState M L where
  activeResources := if retainResource then s.activeResources ∪ {b.resource} else s.activeResources
  busyResources := s.busyResources \ {b.resource}
  activeCases := s.activeCases
  busyCases := s.busyCases.erase b.taskCase
  assignments := s.assignments \ {b}
  decisionStep := s.decisionStep

@[simp, grind =]
lemma DTAPState.completeCase_activeResources [DecidableEq (DTAPCase L)]
    (s : DTAPState M L) (b : DTAPAssignment M L) (retainResource : Bool) :
    (s.completeCase b retainResource).activeResources =
      if retainResource then s.activeResources ∪ {b.resource} else s.activeResources := by rfl

@[simp, grind =]
lemma DTAPState.completeCase_busyResources [DecidableEq (DTAPCase L)]
    (s : DTAPState M L) (b : DTAPAssignment M L) (retainResource : Bool) :
    (s.completeCase b retainResource).busyResources = s.busyResources \ {b.resource} := by rfl

@[simp, grind =]
lemma DTAPState.completeCase_activeCases [DecidableEq (DTAPCase L)]
    (s : DTAPState M L) (b : DTAPAssignment M L) (retainResource : Bool) :
    (s.completeCase b retainResource).activeCases = s.activeCases := by rfl

@[simp, grind =]
lemma DTAPState.completeCase_busyCases [DecidableEq (DTAPCase L)]
    (s : DTAPState M L) (b : DTAPAssignment M L) (retainResource : Bool) :
    (s.completeCase b retainResource).busyCases = s.busyCases.erase b.taskCase := by rfl

@[simp, grind =]
lemma DTAPState.completeCase_assignments [DecidableEq (DTAPCase L)]
    (s : DTAPState M L) (b : DTAPAssignment M L) (retainResource : Bool) :
    (s.completeCase b retainResource).assignments = s.assignments \ {b} := by rfl

@[simp, grind =]
lemma DTAPState.completeCase_decisionStep [DecidableEq (DTAPCase L)]
    (s : DTAPState M L) (b : DTAPAssignment M L) (retainResource : Bool) :
    (s.completeCase b retainResource).decisionStep = s.decisionStep := by rfl

/-! ### 2. Timed Single-Step Transition Relation and Invariants -/

/-- Timed single-step transition relation `(τ, s_τ) → (τ', s_{τ'})` of a DTAP instance `P`,
collecting all six transition types of Definition 3.3. -/
inductive DTAPTransition [Fintype M] [Fintype L] [DecidableEq (DTAPCase L)]
    (P : DTAPInstance M L) : ℝ → DTAPState M L → ℝ → DTAPState M L → Prop where
  /-- Arrival of a new case initialized at `P.startAct` with arrival timestamp `τ'`. -/
  | caseArrival {τ τ' : ℝ} {s : DTAPState M L} (c : DTAPCase L)
      (hτ : τ ≤ τ') (hact : c.activity = P.startAct) (harr : c.arrivalTime = τ') :
      DTAPTransition P τ s τ' (s.caseArrival c)
  /-- Agent selection of a feasible `(resource, case)` assignment at fixed time `τ' = τ`. -/
  | planActivity {τ : ℝ} {s : DTAPState M L} (m : M) (c : DTAPCase L)
      (hfeas : s.IsFeasibleCaseAssignment P m c) :
      DTAPTransition P τ s τ (s.planActivity m c)
  /-- Creation of assignment tuple `(m, c, τ_comp)` in `B_τ` at fixed time `τ' = τ`. -/
  | startActivity {τ : ℝ} {s : DTAPState M L} (b : DTAPAssignment M L)
      (hm : b.resource ∈ s.busyResources) (hc : b.taskCase ∈ s.busyCases)
      (hcomp : τ ≤ b.completionTime) :
      DTAPTransition P τ s τ (s.startActivity b)
  /-- Completion of `b ∈ B_τ` transitioning to a non-terminal next activity `l' ≠ P.endAct`. -/
  | completeActivity {τ τ' : ℝ} {s : DTAPState M L} (b : DTAPAssignment M L)
      (retainResource : Bool) (l' : L)
      (hτ : τ ≤ τ') (hb : b ∈ s.assignments) (htime : b.completionTime = τ')
      (hsupp : l' ∈ (P.fTrans b.taskCase.activity).support) (hne : l' ≠ P.endAct) :
      DTAPTransition P τ s τ' (s.completeActivity b retainResource l')
  /-- Hourly/periodic resource-calendar update adjusting `M^a` disjointly from `M^b`. -/
  | scheduleResources {τ τ' : ℝ} {s : DTAPState M L} (M_new : Set M)
      (hτ : τ ≤ τ') (hdisj : Disjoint M_new s.busyResources) :
      DTAPTransition P τ s τ' (s.scheduleResources M_new)
  /-- Completion of `b ∈ B_τ` reaching `P.endAct` and removing `b.taskCase` from the system. -/
  | completeCase {τ τ' : ℝ} {s : DTAPState M L} (b : DTAPAssignment M L)
      (retainResource : Bool)
      (hτ : τ ≤ τ') (hb : b ∈ s.assignments) (htime : b.completionTime = τ')
      (hend : P.endAct ∈ (P.fTrans b.taskCase.activity).support) :
      DTAPTransition P τ s τ' (s.completeCase b retainResource)

/-- Every `DTAPTransition` advances simulation time monotonically (`τ ≤ τ'`). -/
theorem DTAPTransition.time_le [Fintype M] [Fintype L] [DecidableEq (DTAPCase L)]
    {P : DTAPInstance M L} {τ τ' : ℝ} {s s' : DTAPState M L}
    (htr : DTAPTransition P τ s τ' s') : τ ≤ τ' := by
  cases htr with
  | caseArrival _ hτ _ _ => exact hτ
  | planActivity _ _ _ => exact le_rfl
  | startActivity _ _ _ _ => exact le_rfl
  | completeActivity _ _ _ hτ _ _ _ _ => exact hτ
  | scheduleResources _ hτ _ => exact hτ
  | completeCase _ _ hτ _ _ _ => exact hτ

/-- `Case Arrival` increments the active-plus-busy case count `|C^a| + |C^b|` by `1`. -/
theorem DTAPState.systemCaseCount_caseArrival (s : DTAPState M L) (c : DTAPCase L) :
    (s.caseArrival c).systemCaseCount = s.systemCaseCount + 1 := by
  cases c
  rw [DTAPState.systemCaseCount_apply (s.caseArrival _), DTAPState.systemCaseCount_apply s]
  simp only [DTAPState.caseArrival_activeCases, DTAPState.caseArrival_busyCases,
    Multiset.card_cons]
  omega

/-- `Plan Activity` preserves the total active-plus-busy case count `|C^a| + |C^b|` whenever
`c ∈ C^a_τ`. -/
theorem DTAPState.systemCaseCount_planActivity [DecidableEq (DTAPCase L)]
    {s : DTAPState M L} {c : DTAPCase L} (m : M) (hc : c ∈ s.activeCases) :
    (s.planActivity m c).systemCaseCount = s.systemCaseCount := by
  simp only [DTAPState.systemCaseCount_apply, DTAPState.planActivity, Multiset.card_cons]
  have hcard : Multiset.card (s.activeCases.erase c) + 1 = Multiset.card s.activeCases := by
    rw [← Multiset.card_cons, Multiset.cons_erase hc]
  omega

/-- `Start Activity` preserves the total active-plus-busy case count `|C^a| + |C^b|`. -/
theorem DTAPState.systemCaseCount_startActivity (s : DTAPState M L) (b : DTAPAssignment M L) :
    (s.startActivity b).systemCaseCount = s.systemCaseCount := by
  cases b
  rw [DTAPState.systemCaseCount_apply (s.startActivity _), DTAPState.systemCaseCount_apply s,
    DTAPState.startActivity_activeCases, DTAPState.startActivity_busyCases]

/-- Non-terminal `Complete Activity` preserves `|C^a| + |C^b|` whenever `b.taskCase ∈ C^b_τ`. -/
theorem DTAPState.systemCaseCount_completeActivity [DecidableEq (DTAPCase L)]
    {s : DTAPState M L} {b : DTAPAssignment M L} (retainResource : Bool) (l' : L)
    (hc : b.taskCase ∈ s.busyCases) :
    (s.completeActivity b retainResource l').systemCaseCount = s.systemCaseCount := by
  simp only [DTAPState.systemCaseCount_apply, DTAPState.completeActivity, Multiset.card_cons]
  have hcard : Multiset.card (s.busyCases.erase b.taskCase) + 1 = Multiset.card s.busyCases := by
    rw [← Multiset.card_cons, Multiset.cons_erase hc]
  omega

/-- `Schedule Resources` preserves the total active-plus-busy case count `|C^a| + |C^b|`. -/
theorem DTAPState.systemCaseCount_scheduleResources (s : DTAPState M L) (M_new : Set M) :
    (s.scheduleResources M_new).systemCaseCount = s.systemCaseCount := by
  rw [DTAPState.systemCaseCount_apply (s.scheduleResources M_new),
    DTAPState.systemCaseCount_apply s, DTAPState.scheduleResources_activeCases,
    DTAPState.scheduleResources_busyCases]

/-- `Complete Case` decrements `|C^a| + |C^b|` by `1` whenever `b.taskCase ∈ C^b_τ`. -/
theorem DTAPState.systemCaseCount_completeCase [DecidableEq (DTAPCase L)]
    {s : DTAPState M L} {b : DTAPAssignment M L} (retainResource : Bool)
    (hc : b.taskCase ∈ s.busyCases) :
    (s.completeCase b retainResource).systemCaseCount + 1 = s.systemCaseCount := by
  simp only [DTAPState.systemCaseCount_apply, DTAPState.completeCase]
  have hcard : Multiset.card (s.busyCases.erase b.taskCase) + 1 = Multiset.card s.busyCases := by
    rw [← Multiset.card_cons, Multiset.cons_erase hc]
  omega

/-- `Case Arrival` preserves structural state well-formedness `DTAPState.WellFormed`. -/
theorem DTAPState.WellFormed.caseArrival {s : DTAPState M L} (hs : s.WellFormed)
    (c : DTAPCase L) : (s.caseArrival c).WellFormed :=
  ⟨hs.disjoint_resources, hs.assignment_resource_mem, hs.assignment_case_mem⟩

/-- `Plan Activity` preserves structural state well-formedness `DTAPState.WellFormed`. -/
theorem DTAPState.WellFormed.planActivity [DecidableEq (DTAPCase L)]
    {s : DTAPState M L} (hs : s.WellFormed) (m : M) (c : DTAPCase L) :
    (s.planActivity m c).WellFormed where
  disjoint_resources := by
    rw [Set.disjoint_left]
    rintro x ⟨hxA, hxne⟩ (hxB | rfl)
    · exact Set.disjoint_left.mp hs.disjoint_resources hxA hxB
    · exact hxne rfl
  assignment_resource_mem := fun b hb ↦ Or.inl (hs.assignment_resource_mem b hb)
  assignment_case_mem := fun b hb ↦ Multiset.mem_cons_of_mem (hs.assignment_case_mem b hb)

/-- `Start Activity` preserves structural state well-formedness `DTAPState.WellFormed`. -/
theorem DTAPState.WellFormed.startActivity
    {s : DTAPState M L} (hs : s.WellFormed) {b : DTAPAssignment M L}
    (hm : b.resource ∈ s.busyResources) (hc : b.taskCase ∈ s.busyCases) :
    (s.startActivity b).WellFormed where
  disjoint_resources := hs.disjoint_resources
  assignment_resource_mem := by
    rintro b' (hb' | rfl)
    · exact hs.assignment_resource_mem b' hb'
    · exact hm
  assignment_case_mem := by
    rintro b' (hb' | rfl)
    · exact hs.assignment_case_mem b' hb'
    · exact hc

/-- `Schedule Resources` preserves `DTAPState.WellFormed` whenever `Disjoint M_new s.busyResources`.
-/
theorem DTAPState.WellFormed.scheduleResources
    {s : DTAPState M L} (hs : s.WellFormed) {M_new : Set M}
    (hdisj : Disjoint M_new s.busyResources) :
    (s.scheduleResources M_new).WellFormed where
  disjoint_resources := hdisj
  assignment_resource_mem := hs.assignment_resource_mem
  assignment_case_mem := hs.assignment_case_mem

/-- `Complete Activity` preserves `DTAPState.WellFormed` when no remaining assignment in `B_τ \ {b}`
aliases `b.resource` or `b.taskCase`. -/
theorem DTAPState.WellFormed.completeActivity [DecidableEq (DTAPCase L)]
    {s : DTAPState M L} (hs : s.WellFormed) {b : DTAPAssignment M L}
    (retainResource : Bool) (l' : L)
    (hres : ∀ b' ∈ s.assignments, b' ≠ b → b'.resource ≠ b.resource)
    (hcase : ∀ b' ∈ s.assignments, b' ≠ b → b'.taskCase ≠ b.taskCase) :
    (s.completeActivity b retainResource l').WellFormed where
  disjoint_resources := by
    rw [DTAPState.completeActivity_activeResources, DTAPState.completeActivity_busyResources,
      Set.disjoint_left]
    intro x hxA hxB
    split_ifs at hxA with hret
    · rcases hxA with hxA | rfl
      · exact Set.disjoint_left.mp hs.disjoint_resources hxA hxB.1
      · exact hxB.2 rfl
    · exact Set.disjoint_left.mp hs.disjoint_resources hxA hxB.1
  assignment_resource_mem := fun b' hb' ↦
    ⟨hs.assignment_resource_mem b' hb'.1, hres b' hb'.1 hb'.2⟩
  assignment_case_mem := fun b' hb' ↦
    (Multiset.mem_erase_of_ne (hcase b' hb'.1 hb'.2)).mpr (hs.assignment_case_mem b' hb'.1)

/-- `Complete Case` preserves `DTAPState.WellFormed` when no remaining assignment in `B_τ \ {b}`
aliases `b.resource` or `b.taskCase`. -/
theorem DTAPState.WellFormed.completeCase [DecidableEq (DTAPCase L)]
    {s : DTAPState M L} (hs : s.WellFormed) {b : DTAPAssignment M L} (retainResource : Bool)
    (hres : ∀ b' ∈ s.assignments, b' ≠ b → b'.resource ≠ b.resource)
    (hcase : ∀ b' ∈ s.assignments, b' ≠ b → b'.taskCase ≠ b.taskCase) :
    (s.completeCase b retainResource).WellFormed where
  disjoint_resources := by
    rw [DTAPState.completeCase_activeResources, DTAPState.completeCase_busyResources,
      Set.disjoint_left]
    intro x hxA hxB
    split_ifs at hxA with hret
    · rcases hxA with hxA | rfl
      · exact Set.disjoint_left.mp hs.disjoint_resources hxA hxB.1
      · exact hxB.2 rfl
    · exact Set.disjoint_left.mp hs.disjoint_resources hxA hxB.1
  assignment_resource_mem := fun b' hb' ↦
    ⟨hs.assignment_resource_mem b' hb'.1, hres b' hb'.1 hb'.2⟩
  assignment_case_mem := fun b' hb' ↦
    (Multiset.mem_erase_of_ne (hcase b' hb'.1 hb'.2)).mpr (hs.assignment_case_mem b' hb'.1)

end DTAPTransitions

/-! ### 3. Stochastic Transition Laws and Calendar Consistency (`03_problem_description.tex`) -/

section StochasticTransitions

variable {M : Type u} {L : Type v} [Fintype M] [Fintype L]

/-- Finite set of resources currently present in the system (`M^a_τ ∪ M^b_τ`). -/
def DTAPState.presentResourceFinset (s : DTAPState M L) : Finset M := by
  classical exact Finset.univ.filter (fun m ↦ m ∈ s.activeResources ∪ s.busyResources)

/-- Finite set of active resources `M^a_τ`. -/
def DTAPState.activeResourceFinset (s : DTAPState M L) : Finset M := by
  classical exact Finset.univ.filter (fun m ↦ m ∈ s.activeResources)

/-- Finite set of busy resources `M^b_τ`. -/
def DTAPState.busyResourceFinset (s : DTAPState M L) : Finset M := by
  classical exact Finset.univ.filter (fun m ↦ m ∈ s.busyResources)

omit [Fintype L] in
@[simp, grind =] lemma DTAPState.mem_presentResourceFinset (s : DTAPState M L) (m : M) :
    m ∈ s.presentResourceFinset ↔ m ∈ s.activeResources ∪ s.busyResources := by
  classical simp [DTAPState.presentResourceFinset]

omit [Fintype L] in
@[simp, grind =] lemma DTAPState.mem_activeResourceFinset (s : DTAPState M L) (m : M) :
    m ∈ s.activeResourceFinset ↔ m ∈ s.activeResources := by
  classical simp [DTAPState.activeResourceFinset]

omit [Fintype L] in
@[simp, grind =] lemma DTAPState.mem_busyResourceFinset (s : DTAPState M L) (m : M) :
    m ∈ s.busyResourceFinset ↔ m ∈ s.busyResources := by
  classical simp [DTAPState.busyResourceFinset]

/-- Calendar-consistent active-resource adjustment (Section 3.3, item 4):
at re-evaluation time `τ'` with expected count `target = P.calendarTarget τ'`,
if `present ≥ target`, excess resources are removed from `M^a` (down to `∅` if `|M^b| ≥ target`,
leaving excess busy resources to exit upon completion); if `present < target`, inactive resources
from `M \ (M^a ∪ M^b)` are added to `M^a` up to `min target |M|`. -/
def DTAPState.IsCalendarConsistentSchedule (P : DTAPInstance M L) (s : DTAPState M L)
    (τ' : ℝ) (M_new : Set M) : Prop := by
  classical
  exact
    let M_new_fin : Finset M := Finset.univ.filter (fun m ↦ m ∈ M_new)
    let present := s.presentResourceFinset.card
    let target := P.calendarTarget τ'
    Disjoint M_new s.busyResources ∧
      if target ≤ present then
        M_new ⊆ s.activeResources ∧ M_new_fin.card = target - s.busyResourceFinset.card
      else
        s.activeResources ⊆ M_new ∧
          (M_new_fin ∪ s.busyResourceFinset).card = min target (Fintype.card M)

lemma DTAPState.isCalendarConsistentSchedule_def (P : DTAPInstance M L) (s : DTAPState M L)
    (τ' : ℝ) (M_new : Set M) :
    s.IsCalendarConsistentSchedule P τ' M_new ↔ by
      classical
      exact
        let M_new_fin : Finset M := Finset.univ.filter (fun m ↦ m ∈ M_new)
        let present := s.presentResourceFinset.card
        let target := P.calendarTarget τ'
        Disjoint M_new s.busyResources ∧
          if target ≤ present then
            M_new ⊆ s.activeResources ∧ M_new_fin.card = target - s.busyResourceFinset.card
          else
            s.activeResources ⊆ M_new ∧
              (M_new_fin ∪ s.busyResourceFinset).card = min target (Fintype.card M) := by rfl

/-- Calendar-consistent resource retention upon activity/case completion (Section 3.3,
item 3): a freed busy resource returns to `M^a` iff total present resources do not exceed
`P.calendarTarget τ'`. -/
def DTAPState.IsScheduleConsistentRetain (P : DTAPInstance M L) (s : DTAPState M L)
    (τ' : ℝ) (retainResource : Bool) : Prop :=
  retainResource = true ↔ s.presentResourceFinset.card ≤ P.calendarTarget τ'

lemma DTAPState.isScheduleConsistentRetain_iff (P : DTAPInstance M L) (s : DTAPState M L)
    (τ' : ℝ) (retainResource : Bool) :
    s.IsScheduleConsistentRetain P τ' retainResource ↔
      (retainResource = true ↔ s.presentResourceFinset.card ≤ P.calendarTarget τ') := by rfl

/-- Every well-formed DTAP state admits a calendar-consistent active-resource adjustment `M_new`
for any schedule timestamp `τ'`. -/
theorem DTAPState.exists_isCalendarConsistentSchedule (P : DTAPInstance M L)
    {s : DTAPState M L} (hs : s.WellFormed) (τ' : ℝ) :
    ∃ M_new : Set M, s.IsCalendarConsistentSchedule P τ' M_new := by
  classical
  let target := P.calendarTarget τ'
  by_cases hle : target ≤ s.presentResourceFinset.card
  · have hdisjFin : Disjoint s.activeResourceFinset s.busyResourceFinset := by
      rw [Finset.disjoint_left]
      intro m hmA hmB
      exact Set.disjoint_left.mp hs.disjoint_resources
        ((s.mem_activeResourceFinset m).mp hmA) ((s.mem_busyResourceFinset m).mp hmB)
    have hpres : s.presentResourceFinset = s.activeResourceFinset ∪ s.busyResourceFinset := by
      ext m; simp [Set.mem_union]
    have hcard_pres : s.presentResourceFinset.card =
        s.activeResourceFinset.card + s.busyResourceFinset.card := by
      rw [hpres, Finset.card_union_of_disjoint hdisjFin]
    have hneed : target - s.busyResourceFinset.card ≤ s.activeResourceFinset.card := by omega
    obtain ⟨T, hTA, hTcard⟩ := Finset.exists_subset_card_eq hneed
    refine ⟨(T : Set M), ?_⟩
    have hTsub : (T : Set M) ⊆ s.activeResources := fun m hm ↦
      (s.mem_activeResourceFinset m).mp (hTA hm)
    have hTdisj : Disjoint (T : Set M) s.busyResources :=
      hs.disjoint_resources.mono_left hTsub
    unfold DTAPState.IsCalendarConsistentSchedule
    refine ⟨hTdisj, ?_⟩
    split_ifs with h
    · refine ⟨hTsub, ?_⟩
      convert hTcard
      ext m; simp
    · exact absurd hle h
  · have hlt : s.presentResourceFinset.card < target := Nat.lt_of_not_le hle
    let inactive : Finset M := Finset.univ.filter (fun m ↦ m ∉ s.activeResources ∪ s.busyResources)
    have hdisj_inact : Disjoint s.presentResourceFinset inactive := by
      rw [Finset.disjoint_left]
      intro m hmP hmI
      exact (Finset.mem_filter.mp hmI).2 ((s.mem_presentResourceFinset m).mp hmP)
    have hunion_univ : s.presentResourceFinset ∪ inactive = Finset.univ := by
      ext m
      simp only [Finset.mem_union, DTAPState.mem_presentResourceFinset, Finset.mem_filter,
        Finset.mem_univ, true_and, inactive]
      exact iff_true_intro (em _)
    have hcard_tot : s.presentResourceFinset.card + inactive.card = Fintype.card M := by
      rw [← Finset.card_union_of_disjoint hdisj_inact, hunion_univ, Finset.card_univ]
    let addCount := min inactive.card (target - s.presentResourceFinset.card)
    have hadd_le : addCount ≤ inactive.card := min_le_left _ _
    obtain ⟨T, hTI, hTcard⟩ := Finset.exists_subset_card_eq hadd_le
    let M_new : Set M := s.activeResources ∪ (T : Set M)
    have hdisj_Mnew : Disjoint M_new s.busyResources := by
      rw [Set.disjoint_left]
      rintro m (hmA | hmT) hmB
      · exact Set.disjoint_left.mp hs.disjoint_resources hmA hmB
      · exact (Finset.mem_filter.mp (hTI hmT)).2 (Or.inr hmB)
    have hpres_eq : s.presentResourceFinset = s.activeResourceFinset ∪ s.busyResourceFinset := by
      ext m; simp [Set.mem_union]
    have hdisj_PT : Disjoint s.presentResourceFinset T := hdisj_inact.mono_right hTI
    have hunion_eq : (s.activeResourceFinset ∪ T) ∪ s.busyResourceFinset =
        s.presentResourceFinset ∪ T := by
      rw [hpres_eq]; ext m; simp only [Finset.mem_union]; tauto
    refine ⟨M_new, ?_⟩
    unfold DTAPState.IsCalendarConsistentSchedule
    refine ⟨hdisj_Mnew, ?_⟩
    split_ifs with h
    · exact absurd h hle
    · refine ⟨Set.subset_union_left, ?_⟩
      have hcard_eq : (Finset.univ.filter (fun m ↦ m ∈ M_new) ∪ s.busyResourceFinset).card =
          (s.presentResourceFinset ∪ T).card := by
        congr 1
        convert hunion_eq
        ext m; simp [M_new]
      convert hcard_eq.trans (by rw [Finset.card_union_of_disjoint hdisj_PT, hTcard])
      omega

/-- Stochastic single-step transition relation `(τ, s_τ) → (τ', s_{τ'})` strengthening
`DTAPTransition` with the positive-measure support of `interarrivalMeasure` (`Exp(λ)`),
positive-measure support of `completionMeasure` (`|N(μ, σ²)|`), `fTrans` support routing, and
hourly calendar consistency (`P`, `V`). -/
inductive IsStochasticTransition [DecidableEq (DTAPCase L)]
    (P : DTAPInstance M L) : ℝ → DTAPState M L → ℝ → DTAPState M L → Prop where
  /-- Poisson arrival with strictly positive interarrival duration `τ' - τ ∈ (0, ∞)` (where
  `P.interarrivalMeasure (0, ∞) = 1`). -/
  | caseArrival {τ τ' : ℝ} {s : DTAPState M L} (c : DTAPCase L)
      (hτ : τ < τ') (hact : c.activity = P.startAct) (harr : c.arrivalTime = τ') :
      IsStochasticTransition P τ s τ' (s.caseArrival c)
  /-- Agent selection of a feasible `(resource, case)` assignment at fixed timestamp `τ`. -/
  | planActivity {τ : ℝ} {s : DTAPState M L} (m : M) (c : DTAPCase L)
      (hfeas : s.IsFeasibleCaseAssignment P m c) :
      IsStochasticTransition P τ s τ (s.planActivity m c)
  /-- Sampling a strictly positive folded-Gaussian completion duration `τ_comp - τ ∈ (0, ∞)`
  (where `P.completionMeasure g (0, ∞) = 1`) for an eligible pair `g = (c.activity, m) ∈ G`. -/
  | startActivity {τ : ℝ} {s : DTAPState M L} (b : DTAPAssignment M L)
      (hg : (b.taskCase.activity, b.resource) ∈ P.resourcePairs)
      (hm : b.resource ∈ s.busyResources) (hc : b.taskCase ∈ s.busyCases)
      (hcomp : τ < b.completionTime) :
      IsStochasticTransition P τ s τ (s.startActivity b)
  /-- Completion of `b ∈ B_τ` routing to `l' ∈ (P.fTrans _).support` (`l' ≠ P.endAct`) with
  schedule-consistent resource retention. -/
  | completeActivity {τ τ' : ℝ} {s : DTAPState M L} (b : DTAPAssignment M L)
      (retainResource : Bool) (l' : L)
      (hτ : τ ≤ τ') (hb : b ∈ s.assignments) (htime : b.completionTime = τ')
      (hsupp : l' ∈ (P.fTrans b.taskCase.activity).support) (hne : l' ≠ P.endAct)
      (hret : s.IsScheduleConsistentRetain P τ' retainResource) :
      IsStochasticTransition P τ s τ' (s.completeActivity b retainResource l')
  /-- Hourly resource re-evaluation at `DTAPInstance.IsHourlyTime τ'` adjusting `M^a` consistently
  with calendar `P`. -/
  | scheduleResources {τ τ' : ℝ} {s : DTAPState M L} (M_new : Set M)
      (hτ : τ ≤ τ') (hhr : DTAPInstance.IsHourlyTime τ')
      (hcal : s.IsCalendarConsistentSchedule P τ' M_new) :
      IsStochasticTransition P τ s τ' (s.scheduleResources M_new)
  /-- Terminal completion reaching `P.endAct ∈ (P.fTrans _).support` with schedule-consistent
  resource retention. -/
  | completeCase {τ τ' : ℝ} {s : DTAPState M L} (b : DTAPAssignment M L)
      (retainResource : Bool)
      (hτ : τ ≤ τ') (hb : b ∈ s.assignments) (htime : b.completionTime = τ')
      (hend : P.endAct ∈ (P.fTrans b.taskCase.activity).support)
      (hret : s.IsScheduleConsistentRetain P τ' retainResource) :
      IsStochasticTransition P τ s τ' (s.completeCase b retainResource)

/-- Soundness of the support-level abstraction: every stochastic-law-respecting transition
`IsStochasticTransition` is a valid `DTAPTransition`. -/
theorem IsStochasticTransition.toDTAPTransition [DecidableEq (DTAPCase L)]
    {P : DTAPInstance M L} {τ τ' : ℝ} {s s' : DTAPState M L}
    (h : IsStochasticTransition P τ s τ' s') : DTAPTransition P τ s τ' s' := by
  cases h with
  | caseArrival c hτ hact harr => exact DTAPTransition.caseArrival c hτ.le hact harr
  | planActivity m c hfeas => exact DTAPTransition.planActivity m c hfeas
  | startActivity b _ hm hc hcomp => exact DTAPTransition.startActivity b hm hc hcomp.le
  | completeActivity b r l' hτ hb htime hsupp hne _ =>
    exact DTAPTransition.completeActivity b r l' hτ hb htime hsupp hne
  | scheduleResources M_new hτ _ hcal =>
    exact DTAPTransition.scheduleResources M_new hτ hcal.1
  | completeCase b r hτ hb htime hend _ =>
    exact DTAPTransition.completeCase b r hτ hb htime hend

/-- Non-vacuous witness showing that `loanProcessDTAP` admits valid `IsStochasticTransition` steps
for hourly calendar scheduling and Poisson case arrival. -/
theorem exists_loanProcessDTAP_stochasticTransitions :
    let s₀ : DTAPState (Fin 2) (Fin 3) := DTAPState.initial Set.univ
    IsStochasticTransition loanProcessDTAP 0 s₀ 1 (s₀.scheduleResources Set.univ) ∧
      IsStochasticTransition loanProcessDTAP 0 s₀ 1 (s₀.caseArrival ⟨0, 1, 0⟩) := by
  intro s₀
  refine ⟨?_, ?_⟩
  · refine IsStochasticTransition.scheduleResources Set.univ (by norm_num)
      ((DTAPInstance.isHourlyTime_iff 1).mpr ⟨1, by norm_num⟩) ?_
    classical
    unfold DTAPState.IsCalendarConsistentSchedule
    refine ⟨by simp [s₀], ?_⟩
    have hcard_pres : s₀.presentResourceFinset.card = 2 := by
      have : s₀.presentResourceFinset = Finset.univ := by ext m; simp [s₀]
      rw [this, Finset.card_univ, Fintype.card_fin]
    have htarget : loanProcessDTAP.calendarTarget 1 = 2 := by
      simp [DTAPInstance.calendarTarget_def]
    have hle : loanProcessDTAP.calendarTarget 1 ≤ s₀.presentResourceFinset.card := by
      rw [hcard_pres, htarget]
    split_ifs
    refine ⟨by simp [s₀], ?_⟩
    convert (by simp [htarget] :
      (Finset.univ : Finset (Fin 2)).card =
        loanProcessDTAP.calendarTarget 1 - (∅ : Finset (Fin 2)).card)
    · ext m; simp
    · ext m; simp [s₀]
  · exact IsStochasticTransition.caseArrival ⟨0, 1, 0⟩ (by norm_num) (by simp) rfl

end StochasticTransitions

end Papers.arxiv_2504_19933
