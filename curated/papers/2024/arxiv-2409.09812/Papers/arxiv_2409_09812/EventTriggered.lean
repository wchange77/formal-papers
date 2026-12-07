module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pio Ong, Manuel Mazo, Aaron D. Ames,
   "Hierarchical Event-Triggered Systems: Safe Learning of Quasi-Optimal Deadline Policies",
   arXiv:2409.09812 (v1), https://arxiv.org/abs/2409.09812. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Add
public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.Topology.Order.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Event-Triggered Control Systems and Deadline Triggering Safety

This module formalizes the event-triggered control (ETC) preliminaries, the general impulsive
control system formulation, objective-based and dominating triggering conditions, minimum
inter-event times (MIET), and the hierarchical safety layer propositions of Ong, Mazo, and Ames
(`arXiv:2409.09812v1`, Sections II, III, and IV.A).

## Main declarations

- `Papers.arxiv_2409_09812.lieDerivative`: Lie derivative $\mathcal{L}_f h(x) = D h(x)(f(x))$ of a
  scalar function $h$ along a vector field $f$.
- `Papers.arxiv_2409_09812.sampleAndHoldFlow`, `Papers.arxiv_2409_09812.sampleAndHoldDeltaU`,
  `Papers.arxiv_2409_09812.sampleAndHoldJump`: sample-and-hold flow and impulsive controller
  update on $\eta$ and $u$.
- `Papers.arxiv_2409_09812.impulsiveFlowRHS`, `Papers.arxiv_2409_09812.closedLoopJump`:
  impulsive control system flow $\dot{x} = f(x) + d(x)$ and state-feedback jump
  $x^+ = g(x, \Pi(x))$.
- `Papers.arxiv_2409_09812.triggerElapsedSet`,
  `Papers.arxiv_2409_09812.interEventTimeWithDeadline`,
  `Papers.arxiv_2409_09812.interEventTime`: inter-event time $\tau_\Xi(x)$ and deadline-capped
  inter-event time $\min\{\inf\{\tau \ge 0 \mid \Xi(\phi(\tau, x), x) \ge 0\}, \delta\}$.
- `Papers.arxiv_2409_09812.nextEventTime`, `Papers.arxiv_2409_09812.nextEventTimeWithDeadline`,
  `Papers.arxiv_2409_09812.nominalEventSeq`, `Papers.arxiv_2409_09812.deadlineEventSeq`:
  iterative event-time and state sequences under nominal and dynamic-deadline triggering.
- `Papers.arxiv_2409_09812.IsObjectiveBasedTrigger`: objective-based triggering predicate.
- `Papers.arxiv_2409_09812.minInterEventTime`: minimum inter-event time $\tau^*_\Xi$.
- `Papers.arxiv_2409_09812.DominatesTrigger`: domination preorder on triggering conditions.
- `Papers.arxiv_2409_09812.equivalent_deadline_policy`: existence of a deadline policy
  $\mathcal{D}(x) = \tau_{\Xi'}(x)$ reproducing the triggering sequence of any dominated
  triggering condition $\Xi'$.
- `Papers.arxiv_2409_09812.trigger_with_deadlines_enforces_objectives`: safety and positive MIET
  of dynamic-deadline triggering for any deadline policy $\mathcal{D} : \mathcal{X} \to
  [\delta_{\min}, \delta_{\max}]$ with $\delta_{\min} > 0$, plus equivalence with an elapsed-time
  dominated triggering condition $\Xi'$.
- `Papers.arxiv_2409_09812.no_stateOnly_equiv_trigger_at_equilibrium`: counterexample showing
  that at a stationary flow point $x_0$ with $\Xi(x_0, x_0) < 0$ and
  $0 < \mathcal{D}(x_0) < \delta_{\max}$, no state-only function $\Xi' : \mathcal{X} \times
  \mathcal{X} \to \mathbb{R}$ without elapsed-time dependence can produce the deadline
  inter-event time $\mathcal{D}(x_0)$.

## Source correspondence

- Footnote 1 (`main.tex:183`): `lieDerivative`
- Equations (1a)–(1b) (`main.tex:184-198`): `sampleAndHoldFlow`, `sampleAndHoldDeltaU`,
  `sampleAndHoldJump`
- Equation (2) (`main.tex:202-204`): `sampleAndHoldLieDeriv`, `lyapunovTriggerSet`,
  `lyapunovNextEventTime`
- Equations (3a)–(3b) & Footnote 2 (`main.tex:210-219`): `impulsiveFlowRHS`, `closedLoopJump`,
  `sampleAndHold_as_impulsive_flow`, `sampleAndHold_as_impulsive_jump`
- Equation (4) (`main.tex:221-223`): `interEventTime`, `nextEventTime`, `nominalEventSeq`
- Definition 1 (`main.tex:226-228`): `IsObjectiveBasedTrigger`
- Assumption 1 (`main.tex:232-239`): `closedLoopJump`, `nominalEventTime_sub`
- Equation (5) & Assumption 2 (`main.tex:241-249`): `minInterEventTime`,
  `minInterEventTime_le_interEventTime`
- Definition 2 (`main.tex:282-285`): `DominatesTrigger`
- Equation (8) (`main.tex:287-290`): `interEventTimeWithDeadline`, `nextEventTimeWithDeadline`,
  `deadlineEventSeq`
- Proposition 1 (`main.tex:292-299`): `equivalent_deadline_policy`,
  `deadlineEventSeq_eq_nominalEventSeq_of_dominates`
- Proposition 2 (`main.tex:302-311`):
  `interEventTimeWithDeadline_eq_min_interEventTime`,
  `trigger_with_deadlines_miet_pos`,
  `trigger_with_deadlines_neg_on_intervals`,
  `trigger_with_deadlines_enforces_objectives`,
  `trigger_with_deadlines_equiv_dominated`
-/

public section

namespace Papers.arxiv_2409_09812

section LieDerivative

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The Lie derivative $\mathcal{L}_f h(x) = D h(x)(f(x))$ of a scalar function
$h : E \to \mathbb{R}$ along a vector field $f : E \to E$, evaluated via the Fréchet derivative. -/
noncomputable def lieDerivative (f : E → E) (h : E → ℝ) (x : E) : ℝ :=
  fderiv ℝ h x (f x)

theorem lieDerivative_def (f : E → E) (h : E → ℝ) (x : E) :
    lieDerivative f h x = fderiv ℝ h x (f x) := by rfl

@[simp]
theorem lieDerivative_zero_field (h : E → ℝ) (x : E) :
    lieDerivative (0 : E → E) h x = 0 := by
  simp [lieDerivative]

@[simp]
theorem lieDerivative_const (f : E → E) (c : ℝ) (x : E) :
    lieDerivative f (fun _ ↦ c) x = 0 := by
  simp [lieDerivative]

/-- If $h$ has Fréchet derivative $h'$ at $x$, then $\mathcal{L}_f h(x) = h'(f(x))$. -/
theorem HasFDerivAt.lieDerivative_eq {h : E → ℝ} {h' : E →L[ℝ] ℝ} {x : E}
    (hh : HasFDerivAt h h' x) (f : E → E) :
    lieDerivative f h x = h' (f x) := by
  rw [lieDerivative, hh.fderiv]

/-- Linearity of the Lie derivative in the vector field argument. -/
theorem lieDerivative_add_field (f₁ f₂ : E → E) (h : E → ℝ) (x : E) :
    lieDerivative (fun y ↦ f₁ y + f₂ y) h x = lieDerivative f₁ h x + lieDerivative f₂ h x := by
  simp [lieDerivative, map_add]

end LieDerivative

section SampleAndHoldAlgebra

variable {Eq Em : Type*}

/-- Continuous flow vector field $(\dot{\eta}, \dot{u}) = (F(\eta, u) + d, 0)$ of a sample-and-hold
control system with state $\eta \in E_q$, held control $u \in E_m$, and disturbance $d \in E_q$. -/
def sampleAndHoldFlow [Add Eq] [Zero Em] (F : Eq → Em → Eq) (d : Eq) (x : Eq × Em) : Eq × Em :=
  (F x.1 x.2 + d, 0)

@[simp]
theorem sampleAndHoldFlow_fst [Add Eq] [Zero Em] (F : Eq → Em → Eq) (d : Eq) (x : Eq × Em) :
    (sampleAndHoldFlow F d x).1 = F x.1 x.2 + d := by rfl

@[simp]
theorem sampleAndHoldFlow_snd [Add Eq] [Zero Em] (F : Eq → Em → Eq) (d : Eq) (x : Eq × Em) :
    (sampleAndHoldFlow F d x).2 = 0 := by rfl

/-- Control update increment $\Delta u = \kappa(\eta) - u$ at a sampling instant of a
sample-and-hold system with state-feedback controller $\kappa : E_q \to E_m$. -/
def sampleAndHoldDeltaU [Sub Em] (κ : Eq → Em) (x : Eq × Em) : Em :=
  κ x.1 - x.2

@[simp]
theorem sampleAndHoldDeltaU_apply [Sub Em] (κ : Eq → Em) (η : Eq) (u : Em) :
    sampleAndHoldDeltaU κ (η, u) = κ η - u := by rfl

/-- Impulsive jump map $(\eta^+, u^+) = (\eta, u + (\kappa(\eta) - u))$ updating the held control
input to $\kappa(\eta)$ at a sampling instant. -/
def sampleAndHoldJump [AddCommGroup Em] (κ : Eq → Em) (x : Eq × Em) : Eq × Em :=
  (x.1, x.2 + sampleAndHoldDeltaU κ x)

@[simp]
theorem sampleAndHoldJump_fst [AddCommGroup Em] (κ : Eq → Em) (x : Eq × Em) :
    (sampleAndHoldJump κ x).1 = x.1 := by rfl

@[simp]
theorem sampleAndHoldJump_snd [AddCommGroup Em] (κ : Eq → Em) (x : Eq × Em) :
    (sampleAndHoldJump κ x).2 = κ x.1 := by
  simp [sampleAndHoldJump, sampleAndHoldDeltaU]

@[simp]
theorem sampleAndHoldJump_eq [AddCommGroup Em] (κ : Eq → Em) (η : Eq) (u : Em) :
    sampleAndHoldJump κ (η, u) = (η, κ η) := by
  ext <;> simp

/-- Applying the sample-and-hold jump map twice at the same instant is idempotent. -/
@[simp]
theorem sampleAndHoldJump_idem [AddCommGroup Em] (κ : Eq → Em) (x : Eq × Em) :
    sampleAndHoldJump κ (sampleAndHoldJump κ x) = sampleAndHoldJump κ x := by
  ext <;> simp

end SampleAndHoldAlgebra

section SampleAndHoldCalculus

variable {Eq Em : Type*} [NormedAddCommGroup Eq] [NormedSpace ℝ Eq]

/-- Directional derivative $\mathcal{L}_F W(\eta, u) = D W(\eta)(F(\eta, u))$ of a candidate
Lyapunov function $W : E_q \to \mathbb{R}$ along the controlled vector field $F(\eta, u)$. -/
noncomputable def sampleAndHoldLieDeriv (F : Eq → Em → Eq) (W : Eq → ℝ) (η : Eq) (u : Em) : ℝ :=
  fderiv ℝ W η (F η u)

theorem sampleAndHoldLieDeriv_def (F : Eq → Em → Eq) (W : Eq → ℝ) (η : Eq) (u : Em) :
    sampleAndHoldLieDeriv F W η u = fderiv ℝ W η (F η u) := by rfl

/-- When $W$ is differentiable at $\eta$ and the disturbance is zero ($d = 0$), the Lie derivative
of $(\eta, u) \mapsto W(\eta)$ along the augmented sample-and-hold vector field $(F(\eta, u), 0)$
coincides with $\mathcal{L}_F W(\eta, u)$. -/
theorem lieDerivative_sampleAndHoldFlow_zero [NormedAddCommGroup Em] [NormedSpace ℝ Em]
    (F : Eq → Em → Eq) {W : Eq → ℝ} {η : Eq} (u : Em) (hW : DifferentiableAt ℝ W η) :
    lieDerivative (sampleAndHoldFlow F 0) (fun x : Eq × Em ↦ W x.1) (η, u) =
      sampleAndHoldLieDeriv F W η u := by
  have hcomp : HasFDerivAt (fun x : Eq × Em ↦ W x.1)
      ((fderiv ℝ W η).comp (ContinuousLinearMap.fst ℝ Eq Em)) (η, u) :=
    hW.hasFDerivAt.comp (η, u) (hasFDerivAt_fst (𝕜 := ℝ))
  rw [HasFDerivAt.lieDerivative_eq hcomp]
  simp [sampleAndHoldFlow, sampleAndHoldLieDeriv]

/-- The set of candidate triggering instants
$\{t \ge t_i \mid \mathcal{L}_F W(\eta(t), u(t)) \ge 0\}$ for a Lyapunov-based event-triggered
sample-and-hold controller. -/
def lyapunovTriggerSet (F : Eq → Em → Eq) (W : Eq → ℝ) (η : ℝ → Eq) (u : ℝ → Em) (t_i : ℝ) :
    Set ℝ :=
  {t : ℝ | t_i ≤ t ∧ 0 ≤ sampleAndHoldLieDeriv F W (η t) (u t)}

/-- The next update time $t_{i+1} = \inf\{t \ge t_i \mid \mathcal{L}_F W(\eta(t), u(t)) \ge 0\}$
for a Lyapunov-based event-triggered controller. -/
noncomputable def lyapunovNextEventTime (F : Eq → Em → Eq) (W : Eq → ℝ) (η : ℝ → Eq) (u : ℝ → Em)
    (t_i : ℝ) : ℝ :=
  sInf (lyapunovTriggerSet F W η u t_i)

/-- The Lyapunov trigger candidate set is always bounded below by $t_i$. -/
theorem lyapunovTriggerSet_bddBelow (F : Eq → Em → Eq) (W : Eq → ℝ) (η : ℝ → Eq) (u : ℝ → Em)
    (t_i : ℝ) :
    BddBelow (lyapunovTriggerSet F W η u t_i) :=
  ⟨t_i, fun _ ht ↦ ht.1⟩

/-- Along any trajectory where the Lyapunov trigger candidate set is nonempty, the next event time
satisfies $t_i \le t_{i+1}$ and $\mathcal{L}_F W(\eta(t), u(t)) < 0$ for all
$t \in [t_i, t_{i+1})$. -/
theorem lyapunovNextEventTime_neg_before (F : Eq → Em → Eq) (W : Eq → ℝ) (η : ℝ → Eq)
    (u : ℝ → Em) (t_i : ℝ) (hne : (lyapunovTriggerSet F W η u t_i).Nonempty) :
    t_i ≤ lyapunovNextEventTime F W η u t_i ∧
      ∀ t ∈ Set.Ico t_i (lyapunovNextEventTime F W η u t_i),
        sampleAndHoldLieDeriv F W (η t) (u t) < 0 := by
  refine ⟨le_csInf hne (fun _ ht ↦ ht.1), fun t ht ↦ ?_⟩
  by_contra hnot
  push Not at hnot
  have hmem : t ∈ lyapunovTriggerSet F W η u t_i := ⟨ht.1, hnot⟩
  exact not_lt_of_ge (csInf_le (lyapunovTriggerSet_bddBelow F W η u t_i) hmem) ht.2

end SampleAndHoldCalculus

section ImpulsiveSystem

variable {E V : Type*}

/-- Flow right-hand side $\dot{x} = f(x) + d(x)$ of an impulsive control system with nominal
vector field $f$ and state-dependent disturbance $d$. -/
def impulsiveFlowRHS [Add E] (f d : E → E) (x : E) : E :=
  f x + d x

@[simp]
theorem impulsiveFlowRHS_apply [Add E] (f d : E → E) (x : E) :
    impulsiveFlowRHS f d x = f x + d x := by rfl

/-- Closed-loop impulsive jump map $x^+ = g(x, \Pi(x))$ under a deterministic state-feedback
impulse policy $\Pi : E \to V$. -/
def closedLoopJump (g : E → V → E) (policy : E → V) (x : E) : E :=
  g x (policy x)

@[simp]
theorem closedLoopJump_apply (g : E → V → E) (policy : E → V) (x : E) :
    closedLoopJump g policy x = g x (policy x) := by rfl

/-- Embedding of the sample-and-hold flow $(\dot{\eta}, \dot{u}) = (F(\eta, u) + d, 0)$ into the
general impulsive flow $\dot{x} = f(x) + d(x)$ on augmented state $x = (\eta, u)$. -/
theorem sampleAndHold_as_impulsive_flow {Eq Em : Type*} [AddCommGroup Eq] [AddCommGroup Em]
    (F : Eq → Em → Eq) (d : Eq) (x : Eq × Em) :
    sampleAndHoldFlow F d x =
      impulsiveFlowRHS (fun z : Eq × Em ↦ (F z.1 z.2, (0 : Em)))
        (fun _ : Eq × Em ↦ (d, (0 : Em))) x := by
  ext <;> simp [impulsiveFlowRHS]

/-- Embedding of the sample-and-hold jump $(\eta^+, u^+) = (\eta, \kappa(\eta))$ into the general
impulsive jump $g(x, \Pi(x))$ with $g((\eta, u), \Delta u) = (\eta, u + \Delta u)$ and
$\Pi(\eta, u) = \kappa(\eta) - u$. -/
theorem sampleAndHold_as_impulsive_jump {Eq Em : Type*} [AddCommGroup Em]
    (κ : Eq → Em) (x : Eq × Em) :
    sampleAndHoldJump κ x =
      closedLoopJump (fun (z : Eq × Em) (Δu : Em) ↦ (z.1, z.2 + Δu))
        (sampleAndHoldDeltaU κ) x := by rfl

end ImpulsiveSystem

section TriggeringAndDeadlines

variable {E : Type*}

/-- The set of raw non-negative elapsed times $\{\tau \ge 0 \mid \Xi(\phi(\tau, x), x) \ge 0\}$ at
which a triggering condition $\Xi : E \to E \to \mathbb{R}$ becomes non-negative along the flow
$\tau \mapsto \phi(\tau, x)$ starting from $x$. -/
def rawTriggerElapsedSet (Ξ : E → E → ℝ) (φ : ℝ → E → E) (x : E) : Set ℝ :=
  {τ : ℝ | 0 ≤ τ ∧ 0 ≤ Ξ (φ τ x) x}

/-- The deadline-capped set of candidate elapsed times
$\{\tau \ge 0 \mid \Xi(\phi(\tau, x), x) \ge 0\} \cup \{\delta\}$. Including the deadline $\delta$
in the set ensures nonemptiness even when $\Xi(\phi(\tau, x), x) < 0$ for all $\tau \ge 0$,
matching $\min\{\inf\{\tau \ge 0 \mid \Xi(\phi(\tau, x), x) \ge 0\}, \delta\}$ under the convention
$\inf \emptyset = +\infty$. -/
def triggerElapsedSet (Ξ : E → E → ℝ) (φ : ℝ → E → E) (δ : ℝ) (x : E) : Set ℝ :=
  rawTriggerElapsedSet Ξ φ x ∪ {δ}

@[simp]
theorem mem_rawTriggerElapsedSet (Ξ : E → E → ℝ) (φ : ℝ → E → E) (x : E) (τ : ℝ) :
    τ ∈ rawTriggerElapsedSet Ξ φ x ↔ 0 ≤ τ ∧ 0 ≤ Ξ (φ τ x) x := Iff.rfl

@[simp]
theorem mem_triggerElapsedSet (Ξ : E → E → ℝ) (φ : ℝ → E → E) (δ : ℝ) (x : E) (τ : ℝ) :
    τ ∈ triggerElapsedSet Ξ φ δ x ↔ (0 ≤ τ ∧ 0 ≤ Ξ (φ τ x) x) ∨ τ = δ := Iff.rfl

theorem deadline_mem_triggerElapsedSet (Ξ : E → E → ℝ) (φ : ℝ → E → E) (δ : ℝ) (x : E) :
    δ ∈ triggerElapsedSet Ξ φ δ x :=
  Or.inr rfl

theorem triggerElapsedSet_nonempty (Ξ : E → E → ℝ) (φ : ℝ → E → E) (δ : ℝ) (x : E) :
    (triggerElapsedSet Ξ φ δ x).Nonempty :=
  ⟨δ, deadline_mem_triggerElapsedSet Ξ φ δ x⟩

theorem rawTriggerElapsedSet_bddBelow (Ξ : E → E → ℝ) (φ : ℝ → E → E) (x : E) :
    BddBelow (rawTriggerElapsedSet Ξ φ x) :=
  ⟨0, fun _ hτ ↦ hτ.1⟩

theorem triggerElapsedSet_bddBelow (Ξ : E → E → ℝ) (φ : ℝ → E → E) {δ : ℝ} (hδ : 0 ≤ δ) (x : E) :
    BddBelow (triggerElapsedSet Ξ φ δ x) := by
  refine ⟨0, fun τ hτ ↦ ?_⟩
  rcases hτ with hraw | rfl
  · exact hraw.1
  · exact hδ

/-- Inter-event time $\inf(\{\tau \ge 0 \mid \Xi(\phi(\tau, x), x) \ge 0\} \cup \{\delta\})$ from
state $x$ under triggering condition $\Xi$, flow $\phi$, and deadline $\delta$. -/
noncomputable def interEventTimeWithDeadline (Ξ : E → E → ℝ) (φ : ℝ → E → E) (δ : ℝ) (x : E) :
    ℝ :=
  sInf (triggerElapsedSet Ξ φ δ x)

/-- Nominal inter-event time
$\tau_\Xi(x) = \min\{\inf\{\tau \ge 0 \mid \Xi(\phi(\tau, x), x) \ge 0\}, \delta_{\max}\}$
with maximum allowable heartbeat deadline $\delta_{\max}$. -/
noncomputable def interEventTime (Ξ : E → E → ℝ) (φ : ℝ → E → E) (δ_max : ℝ) (x : E) : ℝ :=
  interEventTimeWithDeadline Ξ φ δ_max x

theorem interEventTime_def (Ξ : E → E → ℝ) (φ : ℝ → E → E) (δ_max : ℝ) (x : E) :
    interEventTime Ξ φ δ_max x = interEventTimeWithDeadline Ξ φ δ_max x := by rfl

/-- Dynamic-deadline next event time $\Gamma(x(t), x(t_i), \delta_i) =
\min\{\inf\{t \ge t_i \mid \Xi(x(t), x(t_i)) \ge 0\}, t_i + \delta_i\}$. -/
noncomputable def nextEventTimeWithDeadline (Ξ : E → E → ℝ) (φ : ℝ → E → E) (t_i : ℝ) (x_i : E)
    (δ_i : ℝ) : ℝ :=
  t_i + interEventTimeWithDeadline Ξ φ δ_i x_i

/-- Nominal next event time $t_{i+1} = \min\{\inf\{t \ge t_i \mid \Xi(x(t), x(t_i)) \ge 0\},
t_i + \delta_{\max}\}$. -/
noncomputable def nextEventTime (Ξ : E → E → ℝ) (φ : ℝ → E → E) (δ_max : ℝ) (t_i : ℝ) (x_i : E) :
    ℝ :=
  nextEventTimeWithDeadline Ξ φ t_i x_i δ_max

@[simp]
theorem nextEventTimeWithDeadline_sub (Ξ : E → E → ℝ) (φ : ℝ → E → E) (t_i : ℝ) (x_i : E)
    (δ_i : ℝ) :
    nextEventTimeWithDeadline Ξ φ t_i x_i δ_i - t_i = interEventTimeWithDeadline Ξ φ δ_i x_i :=
  add_sub_cancel_left t_i _

@[simp]
theorem nextEventTime_sub (Ξ : E → E → ℝ) (φ : ℝ → E → E) (δ_max : ℝ) (t_i : ℝ) (x_i : E) :
    nextEventTime Ξ φ δ_max t_i x_i - t_i = interEventTime Ξ φ δ_max x_i :=
  add_sub_cancel_left t_i _

/-- For any non-negative deadline $\delta \ge 0$, the deadline-capped inter-event time is
non-negative. -/
theorem interEventTimeWithDeadline_nonneg (Ξ : E → E → ℝ) (φ : ℝ → E → E) {δ : ℝ} (hδ : 0 ≤ δ)
    (x : E) :
    0 ≤ interEventTimeWithDeadline Ξ φ δ x := by
  refine le_csInf (triggerElapsedSet_nonempty Ξ φ δ x) (fun τ hτ ↦ ?_)
  rcases hτ with hraw | rfl
  · exact hraw.1
  · exact hδ

/-- For any non-negative deadline $\delta \ge 0$, the deadline-capped inter-event time is at most
$\delta$. -/
theorem interEventTimeWithDeadline_le_deadline (Ξ : E → E → ℝ) (φ : ℝ → E → E) {δ : ℝ}
    (hδ : 0 ≤ δ) (x : E) :
    interEventTimeWithDeadline Ξ φ δ x ≤ δ :=
  csInf_le (triggerElapsedSet_bddBelow Ξ φ hδ x) (deadline_mem_triggerElapsedSet Ξ φ δ x)

theorem interEventTime_nonneg (Ξ : E → E → ℝ) (φ : ℝ → E → E) {δ_max : ℝ} (hδ : 0 ≤ δ_max)
    (x : E) :
    0 ≤ interEventTime Ξ φ δ_max x :=
  interEventTimeWithDeadline_nonneg Ξ φ hδ x

theorem interEventTime_le_deadline (Ξ : E → E → ℝ) (φ : ℝ → E → E) {δ_max : ℝ} (hδ : 0 ≤ δ_max)
    (x : E) :
    interEventTime Ξ φ δ_max x ≤ δ_max :=
  interEventTimeWithDeadline_le_deadline Ξ φ hδ x

/-- If $\Xi(\phi(\tau, x), x) \ge 0$ for some $\tau \ge 0$, then the deadline-capped inter-event
time is at most $\tau$. -/
theorem interEventTimeWithDeadline_le_of_trigger (Ξ : E → E → ℝ) (φ : ℝ → E → E) {δ : ℝ}
    (hδ : 0 ≤ δ) {x : E} {τ : ℝ} (hτ : 0 ≤ τ) (hΞ : 0 ≤ Ξ (φ τ x) x) :
    interEventTimeWithDeadline Ξ φ δ x ≤ τ :=
  csInf_le (triggerElapsedSet_bddBelow Ξ φ hδ x) (Or.inl ⟨hτ, hΞ⟩)

/-- For every elapsed time $\tau \in [0, \text{interEventTimeWithDeadline } \Xi\ \phi\ \delta\ x)$,
the triggering condition remains strictly negative: $\Xi(\phi(\tau, x), x) < 0$. -/
theorem trigger_neg_before_interEventTimeWithDeadline (Ξ : E → E → ℝ) (φ : ℝ → E → E) {δ : ℝ}
    (hδ : 0 ≤ δ) (x : E) {τ : ℝ} (hτ₀ : 0 ≤ τ)
    (hτ : τ < interEventTimeWithDeadline Ξ φ δ x) :
    Ξ (φ τ x) x < 0 := by
  by_contra hnot
  push Not at hnot
  exact not_lt_of_ge (interEventTimeWithDeadline_le_of_trigger Ξ φ hδ hτ₀ hnot) hτ

/-- When the raw trigger set is nonempty, `interEventTimeWithDeadline` equals the minimum of the
first hitting time $\inf\{\tau \ge 0 \mid \Xi(\phi(\tau, x), x) \ge 0\}$ and $\delta$. -/
theorem interEventTimeWithDeadline_eq_min_of_nonempty (Ξ : E → E → ℝ) (φ : ℝ → E → E) {δ : ℝ}
    (hδ : 0 ≤ δ) {x : E} (hne : (rawTriggerElapsedSet Ξ φ x).Nonempty) :
    interEventTimeWithDeadline Ξ φ δ x = min (sInf (rawTriggerElapsedSet Ξ φ x)) δ := by
  apply le_antisymm
  · refine le_min ?_ (interEventTimeWithDeadline_le_deadline Ξ φ hδ x)
    refine le_csInf hne (fun τ hτ ↦ ?_)
    exact csInf_le (triggerElapsedSet_bddBelow Ξ φ hδ x) (Or.inl hτ)
  · refine le_csInf (triggerElapsedSet_nonempty Ξ φ δ x) (fun τ hτ ↦ ?_)
    rcases hτ with hraw | rfl
    · exact le_trans (min_le_left _ _) (csInf_le (rawTriggerElapsedSet_bddBelow Ξ φ x) hraw)
    · exact min_le_right _ _

/-- When $\Xi(\phi(\tau, x), x) < 0$ for all $\tau \ge 0$, the trigger occurs at the deadline
$\delta$. -/
theorem interEventTimeWithDeadline_eq_of_empty (Ξ : E → E → ℝ) (φ : ℝ → E → E) (δ : ℝ) {x : E}
    (hemp : rawTriggerElapsedSet Ξ φ x = ∅) :
    interEventTimeWithDeadline Ξ φ δ x = δ := by
  unfold interEventTimeWithDeadline triggerElapsedSet
  rw [hemp, Set.empty_union, csInf_singleton]

/-- Fundamental deadline-reduction identity: for any $0 \le \delta \le \delta_{\max}$,
$\text{interEventTimeWithDeadline } \Xi\ \phi\ \delta\ x = \min(\tau_\Xi(x), \delta)$. -/
theorem interEventTimeWithDeadline_eq_min_interEventTime (Ξ : E → E → ℝ) (φ : ℝ → E → E)
    {δ δ_max : ℝ} (hδ : 0 ≤ δ) (hle : δ ≤ δ_max) (x : E) :
    interEventTimeWithDeadline Ξ φ δ x = min (interEventTime Ξ φ δ_max x) δ := by
  have hδ_max : 0 ≤ δ_max := le_trans hδ hle
  by_cases hne : (rawTriggerElapsedSet Ξ φ x).Nonempty
  · rw [interEventTime, interEventTimeWithDeadline_eq_min_of_nonempty Ξ φ hδ hne,
      interEventTimeWithDeadline_eq_min_of_nonempty Ξ φ hδ_max hne, min_assoc,
      min_eq_right hle]
  · have hemp : rawTriggerElapsedSet Ξ φ x = ∅ := Set.not_nonempty_iff_eq_empty.mp hne
    rw [interEventTime, interEventTimeWithDeadline_eq_of_empty Ξ φ δ hemp,
      interEventTimeWithDeadline_eq_of_empty Ξ φ δ_max hemp, min_eq_right hle]

/-- Monotonicity of `interEventTimeWithDeadline` in the deadline parameter $\delta \ge 0$. -/
theorem interEventTimeWithDeadline_mono_deadline (Ξ : E → E → ℝ) (φ : ℝ → E → E)
    {δ₁ δ₂ : ℝ} (hδ₁ : 0 ≤ δ₁) (hle : δ₁ ≤ δ₂) (x : E) :
    interEventTimeWithDeadline Ξ φ δ₁ x ≤ interEventTimeWithDeadline Ξ φ δ₂ x := by
  rw [interEventTimeWithDeadline_eq_min_interEventTime Ξ φ hδ₁ hle x, interEventTime]
  exact min_le_left _ _

/-- Iterative event sequence $(t_i, x(t_i))$ generated by the dynamic-deadline triggering scheme
$t_{i+1} = \Gamma(x(t), x(t_i), \mathcal{D}(x(t_i)))$ and closed-loop jump map $J : E \to E$
starting from $(t_0, x_0)$. -/
noncomputable def deadlineEventSeq (Ξ : E → E → ℝ) (φ : ℝ → E → E) (J : E → E) (D : E → ℝ)
    (t₀ : ℝ) (x₀ : E) : ℕ → ℝ × E
  | 0 => (t₀, x₀)
  | i + 1 =>
    let cur := deadlineEventSeq Ξ φ J D t₀ x₀ i
    let Δt := interEventTimeWithDeadline Ξ φ (D cur.2) cur.2
    (cur.1 + Δt, J (φ Δt cur.2))

/-- The $i$-th triggering time $t_i$ under deadline policy $\mathcal{D}$. -/
noncomputable def deadlineEventTime (Ξ : E → E → ℝ) (φ : ℝ → E → E) (J : E → E) (D : E → ℝ)
    (t₀ : ℝ) (x₀ : E) (i : ℕ) : ℝ :=
  (deadlineEventSeq Ξ φ J D t₀ x₀ i).1

/-- The system state $x(t_i)$ at the $i$-th triggering instant under deadline policy
$\mathcal{D}$. -/
noncomputable def deadlineEventState (Ξ : E → E → ℝ) (φ : ℝ → E → E) (J : E → E) (D : E → ℝ)
    (t₀ : ℝ) (x₀ : E) (i : ℕ) : E :=
  (deadlineEventSeq Ξ φ J D t₀ x₀ i).2

/-- Iterative event sequence $(t_i, x(t_i))$ generated by the nominal ETC scheme with constant
heartbeat deadline $\delta_{\max}$. -/
noncomputable def nominalEventSeq (Ξ : E → E → ℝ) (φ : ℝ → E → E) (J : E → E) (δ_max : ℝ)
    (t₀ : ℝ) (x₀ : E) : ℕ → ℝ × E :=
  deadlineEventSeq Ξ φ J (fun _ ↦ δ_max) t₀ x₀

/-- The $i$-th triggering time $t_i$ under the nominal ETC scheme with heartbeat
$\delta_{\max}$. -/
noncomputable def nominalEventTime (Ξ : E → E → ℝ) (φ : ℝ → E → E) (J : E → E) (δ_max : ℝ)
    (t₀ : ℝ) (x₀ : E) (i : ℕ) : ℝ :=
  (nominalEventSeq Ξ φ J δ_max t₀ x₀ i).1

/-- The system state $x(t_i)$ at the $i$-th triggering instant under the nominal ETC scheme with
heartbeat $\delta_{\max}$. -/
noncomputable def nominalEventState (Ξ : E → E → ℝ) (φ : ℝ → E → E) (J : E → E) (δ_max : ℝ)
    (t₀ : ℝ) (x₀ : E) (i : ℕ) : E :=
  (nominalEventSeq Ξ φ J δ_max t₀ x₀ i).2

@[simp]
theorem deadlineEventTime_zero (Ξ : E → E → ℝ) (φ : ℝ → E → E) (J : E → E) (D : E → ℝ)
    (t₀ : ℝ) (x₀ : E) :
    deadlineEventTime Ξ φ J D t₀ x₀ 0 = t₀ := by rfl

@[simp]
theorem deadlineEventState_zero (Ξ : E → E → ℝ) (φ : ℝ → E → E) (J : E → E) (D : E → ℝ)
    (t₀ : ℝ) (x₀ : E) :
    deadlineEventState Ξ φ J D t₀ x₀ 0 = x₀ := by rfl

@[simp]
theorem nominalEventTime_zero (Ξ : E → E → ℝ) (φ : ℝ → E → E) (J : E → E) (δ_max : ℝ)
    (t₀ : ℝ) (x₀ : E) :
    nominalEventTime Ξ φ J δ_max t₀ x₀ 0 = t₀ := by rfl

@[simp]
theorem nominalEventState_zero (Ξ : E → E → ℝ) (φ : ℝ → E → E) (J : E → E) (δ_max : ℝ)
    (t₀ : ℝ) (x₀ : E) :
    nominalEventState Ξ φ J δ_max t₀ x₀ 0 = x₀ := by rfl

theorem deadlineEventTime_succ (Ξ : E → E → ℝ) (φ : ℝ → E → E) (J : E → E) (D : E → ℝ)
    (t₀ : ℝ) (x₀ : E) (i : ℕ) :
    deadlineEventTime Ξ φ J D t₀ x₀ (i + 1) =
      deadlineEventTime Ξ φ J D t₀ x₀ i +
        interEventTimeWithDeadline Ξ φ (D (deadlineEventState Ξ φ J D t₀ x₀ i))
          (deadlineEventState Ξ φ J D t₀ x₀ i) := by rfl

theorem deadlineEventState_succ (Ξ : E → E → ℝ) (φ : ℝ → E → E) (J : E → E) (D : E → ℝ)
    (t₀ : ℝ) (x₀ : E) (i : ℕ) :
    deadlineEventState Ξ φ J D t₀ x₀ (i + 1) =
      J (φ (interEventTimeWithDeadline Ξ φ (D (deadlineEventState Ξ φ J D t₀ x₀ i))
        (deadlineEventState Ξ φ J D t₀ x₀ i))
        (deadlineEventState Ξ φ J D t₀ x₀ i)) := by rfl

/-- Deterministic inter-event time identity $\tau_\Xi(x(t_i)) = t_{i+1} - t_i$ for the nominal
event-triggered control scheme. -/
@[simp]
theorem nominalEventTime_sub (Ξ : E → E → ℝ) (φ : ℝ → E → E) (J : E → E) (δ_max : ℝ)
    (t₀ : ℝ) (x₀ : E) (i : ℕ) :
    nominalEventTime Ξ φ J δ_max t₀ x₀ (i + 1) - nominalEventTime Ξ φ J δ_max t₀ x₀ i =
      interEventTime Ξ φ δ_max (nominalEventState Ξ φ J δ_max t₀ x₀ i) := by
  change (nominalEventTime Ξ φ J δ_max t₀ x₀ i +
    interEventTime Ξ φ δ_max (nominalEventState Ξ φ J δ_max t₀ x₀ i)) -
      nominalEventTime Ξ φ J δ_max t₀ x₀ i = _
  exact add_sub_cancel_left _ _

/-- A triggering condition $\Xi$ is objective-based with respect to a system control objective
`Obj` if maintaining $\Xi(\phi(t - t_i, x(t_i)), x(t_i)) < 0$ across all inter-event intervals
$t \in [t_i, t_{i+1})$ guarantees that `Obj` holds for the trajectory. -/
def IsObjectiveBasedTrigger (Ξ : E → E → ℝ) (φ : ℝ → E → E) (Obj : (ℕ → ℝ × E) → Prop) : Prop :=
  ∀ seq : ℕ → ℝ × E,
    (∀ i : ℕ, ∀ t ∈ Set.Ico (seq i).1 (seq (i + 1)).1,
      Ξ (φ (t - (seq i).1) (seq i).2) (seq i).2 < 0) →
    Obj seq

@[simp]
theorem isObjectiveBasedTrigger_iff (Ξ : E → E → ℝ) (φ : ℝ → E → E) (Obj : (ℕ → ℝ × E) → Prop) :
    IsObjectiveBasedTrigger Ξ φ Obj ↔
      ∀ seq : ℕ → ℝ × E,
        (∀ i : ℕ, ∀ t ∈ Set.Ico (seq i).1 (seq (i + 1)).1,
          Ξ (φ (t - (seq i).1) (seq i).2) (seq i).2 < 0) →
        Obj seq := Iff.rfl

/-- Minimum inter-event time (MIET) $\tau^*_\Xi = \inf_{x \in E} \tau_\Xi(x)$ over all states. -/
noncomputable def minInterEventTime (Ξ : E → E → ℝ) (φ : ℝ → E → E) (δ_max : ℝ) : ℝ :=
  sInf (Set.range (interEventTime Ξ φ δ_max))

theorem minInterEventTime_def (Ξ : E → E → ℝ) (φ : ℝ → E → E) (δ_max : ℝ) :
    minInterEventTime Ξ φ δ_max = sInf (Set.range (interEventTime Ξ φ δ_max)) := by rfl

theorem range_interEventTime_bddBelow (Ξ : E → E → ℝ) (φ : ℝ → E → E) {δ_max : ℝ}
    (hδ : 0 ≤ δ_max) :
    BddBelow (Set.range (interEventTime Ξ φ δ_max)) := by
  refine ⟨0, fun y hy ↦ ?_⟩
  rcases hy with ⟨x, rfl⟩
  exact interEventTime_nonneg Ξ φ hδ x

/-- The MIET $\tau^*_\Xi$ bounds the inter-event time $\tau_\Xi(x)$ from below at every state
$x \in E$. -/
theorem minInterEventTime_le_interEventTime (Ξ : E → E → ℝ) (φ : ℝ → E → E) {δ_max : ℝ}
    (hδ : 0 ≤ δ_max) (x : E) :
    minInterEventTime Ξ φ δ_max ≤ interEventTime Ξ φ δ_max x :=
  csInf_le (range_interEventTime_bddBelow Ξ φ hδ) (Set.mem_range_self x)

theorem minInterEventTime_nonneg [Nonempty E] (Ξ : E → E → ℝ) (φ : ℝ → E → E) {δ_max : ℝ}
    (hδ : 0 ≤ δ_max) :
    0 ≤ minInterEventTime Ξ φ δ_max := by
  refine le_csInf (Set.range_nonempty _) (fun y hy ↦ ?_)
  rcases hy with ⟨x, rfl⟩
  exact interEventTime_nonneg Ξ φ hδ x

end TriggeringAndDeadlines

section DominationAndSafetyLayer

variable {E : Type*}

/-- A triggering condition $\Xi$ dominates a triggering condition $\Xi'$ if
$\Xi'(x, \bar{x}) < 0 \implies \Xi(x, \bar{x}) < 0$ for all $x, \bar{x} \in E$. -/
def DominatesTrigger (Ξ Ξ' : E → E → ℝ) : Prop :=
  ∀ x x_bar : E, Ξ' x x_bar < 0 → Ξ x x_bar < 0

@[simp]
theorem dominatesTrigger_iff (Ξ Ξ' : E → E → ℝ) :
    DominatesTrigger Ξ Ξ' ↔ ∀ x x_bar : E, Ξ' x x_bar < 0 → Ξ x x_bar < 0 := Iff.rfl

@[refl]
theorem DominatesTrigger.refl (Ξ : E → E → ℝ) : DominatesTrigger Ξ Ξ :=
  fun _ _ h ↦ h

theorem DominatesTrigger.trans {Ξ₁ Ξ₂ Ξ₃ : E → E → ℝ}
    (h₁₂ : DominatesTrigger Ξ₁ Ξ₂) (h₂₃ : DominatesTrigger Ξ₂ Ξ₃) :
    DominatesTrigger Ξ₁ Ξ₃ :=
  fun x x_bar h ↦ h₁₂ x x_bar (h₂₃ x x_bar h)

/-- Contrapositive characterization of domination: if $\Xi$ dominates $\Xi'$, then whenever
$\Xi(x, \bar{x}) \ge 0$ we also have $\Xi'(x, \bar{x}) \ge 0$. -/
theorem DominatesTrigger.nonneg_of_nonneg {Ξ Ξ' : E → E → ℝ} (hdom : DominatesTrigger Ξ Ξ')
    {x x_bar : E} (hΞ : 0 ≤ Ξ x x_bar) :
    0 ≤ Ξ' x x_bar := by
  by_contra hnot
  push Not at hnot
  exact not_lt_of_ge hΞ (hdom x x_bar hnot)

/-- If $\Xi$ dominates $\Xi'$, then every trigger candidate time for $\Xi$ is also a trigger
candidate time for $\Xi'$. -/
theorem DominatesTrigger.triggerElapsedSet_subset {Ξ Ξ' : E → E → ℝ}
    (hdom : DominatesTrigger Ξ Ξ') (φ : ℝ → E → E) (δ : ℝ) (x : E) :
    triggerElapsedSet Ξ φ δ x ⊆ triggerElapsedSet Ξ' φ δ x := by
  intro τ hτ
  rcases hτ with ⟨hτ₀, hΞ⟩ | rfl
  · exact Or.inl ⟨hτ₀, hdom.nonneg_of_nonneg hΞ⟩
  · exact Or.inr rfl

/-- If $\Xi$ dominates $\Xi'$, then the inter-event time under $\Xi'$ is bounded above by the
inter-event time under $\Xi$: $\tau_{\Xi'}(x) \le \tau_\Xi(x)$ for all $x \in E$. -/
theorem DominatesTrigger.interEventTimeWithDeadline_le {Ξ Ξ' : E → E → ℝ}
    (hdom : DominatesTrigger Ξ Ξ') (φ : ℝ → E → E) {δ : ℝ} (hδ : 0 ≤ δ) (x : E) :
    interEventTimeWithDeadline Ξ' φ δ x ≤ interEventTimeWithDeadline Ξ φ δ x :=
  csInf_le_csInf (triggerElapsedSet_bddBelow Ξ' φ hδ x) (triggerElapsedSet_nonempty Ξ φ δ x)
    (hdom.triggerElapsedSet_subset φ δ x)

theorem DominatesTrigger.interEventTime_le {Ξ Ξ' : E → E → ℝ} (hdom : DominatesTrigger Ξ Ξ')
    (φ : ℝ → E → E) {δ_max : ℝ} (hδ : 0 ≤ δ_max) (x : E) :
    interEventTime Ξ' φ δ_max x ≤ interEventTime Ξ φ δ_max x :=
  hdom.interEventTimeWithDeadline_le φ hδ x

/-- If $\Xi$ dominates $\Xi'$, then using the deadline policy $\mathcal{D}(x) := \tau_{\Xi'}(x)$
with the dominating triggering condition $\Xi$ evaluates at every state $x$ to the exact
inter-event time $\tau_{\Xi'}(x)$. -/
theorem DominatesTrigger.interEventTimeWithDeadline_self {Ξ Ξ' : E → E → ℝ}
    (hdom : DominatesTrigger Ξ Ξ') (φ : ℝ → E → E) {δ_max : ℝ} (hδ : 0 ≤ δ_max) (x : E) :
    interEventTimeWithDeadline Ξ φ (interEventTime Ξ' φ δ_max x) x =
      interEventTime Ξ' φ δ_max x := by
  rw [interEventTimeWithDeadline_eq_min_interEventTime Ξ φ
    (interEventTime_nonneg Ξ' φ hδ x) (interEventTime_le_deadline Ξ' φ hδ x) x]
  exact min_eq_right (hdom.interEventTime_le φ hδ x)

/-- If $\Xi$ dominates $\Xi'$, then the dynamic-deadline ETC scheme using $\Xi$ with feedback
$\delta_i = \tau_{\Xi'}(x(t_i))$ produces the exact same sequence of triggering instants and
states $(t_i, x(t_i))$ as the nominal ETC scheme using $\Xi'$. -/
theorem deadlineEventSeq_eq_nominalEventSeq_of_dominates {Ξ Ξ' : E → E → ℝ}
    (hdom : DominatesTrigger Ξ Ξ') (φ : ℝ → E → E) (J : E → E) {δ_max : ℝ} (hδ : 0 ≤ δ_max)
    (t₀ : ℝ) (x₀ : E) (i : ℕ) :
    deadlineEventSeq Ξ φ J (interEventTime Ξ' φ δ_max) t₀ x₀ i =
      nominalEventSeq Ξ' φ J δ_max t₀ x₀ i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    unfold nominalEventSeq at ih ⊢
    simp only [deadlineEventSeq]
    rw [ih, hdom.interEventTimeWithDeadline_self φ hδ]
    rfl

/-- Equivalent deadline policy existence: for any triggering conditions $\Xi$ and $\Xi'$ such that
$\Xi$ dominates $\Xi'$, there exists a non-negative deadline policy
$\mathcal{D} : E \to \mathbb{R}$ (namely $\mathcal{D}(x) = \tau_{\Xi'}(x)$) such that the nominal
ETC scheme using $\Xi'$ and the dynamic-deadline ETC scheme using $\Xi$ with feedback
$\delta_i = \mathcal{D}(x(t_i))$ determine the same triggering times $\{t_i\}_{i=0}^\infty$ and
states $\{x(t_i)\}_{i=0}^\infty$. -/
theorem equivalent_deadline_policy {Ξ Ξ' : E → E → ℝ} (hdom : DominatesTrigger Ξ Ξ')
    (φ : ℝ → E → E) (J : E → E) {δ_max : ℝ} (hδ : 0 ≤ δ_max) :
    ∃ D : E → ℝ, (∀ x : E, 0 ≤ D x ∧ D x ≤ δ_max) ∧
      ∀ (t₀ : ℝ) (x₀ : E) (i : ℕ),
        deadlineEventSeq Ξ φ J D t₀ x₀ i = nominalEventSeq Ξ' φ J δ_max t₀ x₀ i ∧
        deadlineEventTime Ξ φ J D t₀ x₀ i = nominalEventTime Ξ' φ J δ_max t₀ x₀ i := by
  refine ⟨interEventTime Ξ' φ δ_max,
    fun x ↦ ⟨interEventTime_nonneg Ξ' φ hδ x, interEventTime_le_deadline Ξ' φ hδ x⟩,
    fun t₀ x₀ i ↦ ?_⟩
  have hseq := deadlineEventSeq_eq_nominalEventSeq_of_dominates hdom φ J hδ t₀ x₀ i
  exact ⟨hseq, congrArg Prod.fst hseq⟩

/-- Under any deadline policy $\mathcal{D} : E \to [\delta_{\min}, \delta_{\max}]$ with
$0 < \delta_{\min}$, the dynamic-deadline triggering scheme determines each triggering instant as
$t_{i+1} = t_i + \min\{\tau_\Xi(x(t_i)), \mathcal{D}(x(t_i))\}$. -/
theorem deadlineEventTime_succ_eq_min (Ξ : E → E → ℝ) (φ : ℝ → E → E) (J : E → E)
    {δ_min δ_max : ℝ} (hδ_min : 0 < δ_min) {D : E → ℝ}
    (hD : ∀ x : E, δ_min ≤ D x ∧ D x ≤ δ_max) (t₀ : ℝ) (x₀ : E) (i : ℕ) :
    deadlineEventTime Ξ φ J D t₀ x₀ (i + 1) =
      deadlineEventTime Ξ φ J D t₀ x₀ i +
        min (interEventTime Ξ φ δ_max (deadlineEventState Ξ φ J D t₀ x₀ i))
          (D (deadlineEventState Ξ φ J D t₀ x₀ i)) := by
  rw [deadlineEventTime_succ]
  set x_i := deadlineEventState Ξ φ J D t₀ x₀ i
  have hD₀ : 0 ≤ D x_i := le_trans (le_of_lt hδ_min) (hD x_i).1
  rw [interEventTimeWithDeadline_eq_min_interEventTime Ξ φ hD₀ (hD x_i).2 x_i]

/-- Non-Zeno positive MIET lower bound for dynamic-deadline triggering: if $\tau^*_\Xi > 0$ and
$\mathcal{D}(x) \in [\delta_{\min}, \delta_{\max}]$ with $\delta_{\min} > 0$, then every
inter-event interval satisfies $t_{i+1} - t_i \ge \min\{\tau^*_\Xi, \delta_{\min}\} > 0$, and
$t_i \ge t_0 + i \cdot \min\{\tau^*_\Xi, \delta_{\min}\}$. -/
theorem trigger_with_deadlines_miet_pos (Ξ : E → E → ℝ) (φ : ℝ → E → E) (J : E → E)
    {δ_min δ_max : ℝ} (hδ_min : 0 < δ_min) (hmiet : 0 < minInterEventTime Ξ φ δ_max)
    {D : E → ℝ} (hD : ∀ x : E, δ_min ≤ D x ∧ D x ≤ δ_max) (t₀ : ℝ) (x₀ : E) :
    0 < min (minInterEventTime Ξ φ δ_max) δ_min ∧
      (∀ i : ℕ,
        min (minInterEventTime Ξ φ δ_max) δ_min ≤
          deadlineEventTime Ξ φ J D t₀ x₀ (i + 1) - deadlineEventTime Ξ φ J D t₀ x₀ i) ∧
      (∀ i : ℕ,
        t₀ + (i : ℝ) * min (minInterEventTime Ξ φ δ_max) δ_min ≤
          deadlineEventTime Ξ φ J D t₀ x₀ i) := by
  have hpos : 0 < min (minInterEventTime Ξ φ δ_max) δ_min := lt_min hmiet hδ_min
  have hstep : ∀ i : ℕ,
      min (minInterEventTime Ξ φ δ_max) δ_min ≤
        deadlineEventTime Ξ φ J D t₀ x₀ (i + 1) - deadlineEventTime Ξ φ J D t₀ x₀ i := by
    intro i
    rw [deadlineEventTime_succ_eq_min Ξ φ J hδ_min hD t₀ x₀ i, add_sub_cancel_left]
    set x_i := deadlineEventState Ξ φ J D t₀ x₀ i
    have hδ_max : 0 ≤ δ_max := le_trans (le_of_lt hδ_min) (le_trans (hD x_i).1 (hD x_i).2)
    exact min_le_min (minInterEventTime_le_interEventTime Ξ φ hδ_max x_i) (hD x_i).1
  refine ⟨hpos, hstep, fun i ↦ ?_⟩
  induction i with
  | zero => simp
  | succ i ih =>
    have hi := hstep i
    push_cast
    linarith

/-- Along every inter-event interval $t \in [t_i, t_{i+1})$ of the dynamic-deadline triggering
scheme with $\mathcal{D}(x) \in [\delta_{\min}, \delta_{\max}]$ and $\delta_{\min} > 0$, the
nominal triggering condition remains strictly negative:
$\Xi(\phi(t - t_i, x(t_i)), x(t_i)) < 0$. -/
theorem trigger_with_deadlines_neg_on_intervals (Ξ : E → E → ℝ) (φ : ℝ → E → E) (J : E → E)
    {δ_min δ_max : ℝ} (hδ_min : 0 < δ_min) {D : E → ℝ}
    (hD : ∀ x : E, δ_min ≤ D x ∧ D x ≤ δ_max) (t₀ : ℝ) (x₀ : E) (i : ℕ)
    {t : ℝ} (ht : t ∈ Set.Ico (deadlineEventTime Ξ φ J D t₀ x₀ i)
      (deadlineEventTime Ξ φ J D t₀ x₀ (i + 1))) :
    Ξ (φ (t - deadlineEventTime Ξ φ J D t₀ x₀ i) (deadlineEventState Ξ φ J D t₀ x₀ i))
      (deadlineEventState Ξ φ J D t₀ x₀ i) < 0 := by
  set t_i := deadlineEventTime Ξ φ J D t₀ x₀ i
  set x_i := deadlineEventState Ξ φ J D t₀ x₀ i
  have hD₀ : 0 ≤ D x_i := le_trans (le_of_lt hδ_min) (hD x_i).1
  have hτ₀ : 0 ≤ t - t_i := sub_nonneg.mpr ht.1
  have hτ_lt : t - t_i < interEventTimeWithDeadline Ξ φ (D x_i) x_i := by
    have hsucc : deadlineEventTime Ξ φ J D t₀ x₀ (i + 1) =
        t_i + interEventTimeWithDeadline Ξ φ (D x_i) x_i :=
      deadlineEventTime_succ Ξ φ J D t₀ x₀ i
    linarith [ht.2]
  exact trigger_neg_before_interEventTimeWithDeadline Ξ φ hD₀ x_i hτ₀ hτ_lt

/-- Triggering with deadlines enforces control objectives: for any objective-based triggering
condition $\Xi$ and any deadline policy $\mathcal{D} : E \to [\delta_{\min}, \delta_{\max}]$ with
$\delta_{\min} > 0$, the dynamic-deadline ETC scheme enforces $\Xi(\phi(t - t_i, x(t_i)), x(t_i))
< 0$ across all inter-event intervals and satisfies the system control objective `Obj`. -/
theorem trigger_with_deadlines_enforces_objectives (Ξ : E → E → ℝ) (φ : ℝ → E → E) (J : E → E)
    {Obj : (ℕ → ℝ × E) → Prop} (hObj : IsObjectiveBasedTrigger Ξ φ Obj)
    {δ_min δ_max : ℝ} (hδ_min : 0 < δ_min) {D : E → ℝ}
    (hD : ∀ x : E, δ_min ≤ D x ∧ D x ≤ δ_max) (t₀ : ℝ) (x₀ : E) :
    (∀ i : ℕ, ∀ t ∈ Set.Ico (deadlineEventTime Ξ φ J D t₀ x₀ i)
      (deadlineEventTime Ξ φ J D t₀ x₀ (i + 1)),
      Ξ (φ (t - deadlineEventTime Ξ φ J D t₀ x₀ i) (deadlineEventState Ξ φ J D t₀ x₀ i))
        (deadlineEventState Ξ φ J D t₀ x₀ i) < 0) ∧
    Obj (deadlineEventSeq Ξ φ J D t₀ x₀) := by
  have hneg : ∀ i : ℕ, ∀ t ∈ Set.Ico (deadlineEventTime Ξ φ J D t₀ x₀ i)
      (deadlineEventTime Ξ φ J D t₀ x₀ (i + 1)),
      Ξ (φ (t - deadlineEventTime Ξ φ J D t₀ x₀ i) (deadlineEventState Ξ φ J D t₀ x₀ i))
        (deadlineEventState Ξ φ J D t₀ x₀ i) < 0 :=
    fun i _ ht ↦ trigger_with_deadlines_neg_on_intervals Ξ φ J hδ_min hD t₀ x₀ i ht
  exact ⟨hneg, hObj (deadlineEventSeq Ξ φ J D t₀ x₀) hneg⟩

/-- Elapsed-time augmented triggering condition $\Xi'(x, \bar{x}) = \max(\Xi(x, \bar{x}),
T(x, \bar{x}) - \mathcal{D}(\bar{x}))$ associated to an elapsed-time functional
$T : E \to E \to \mathbb{R}$ and deadline policy $\mathcal{D} : E \to \mathbb{R}$. -/
def deadlineInducedTrigger (Ξ : E → E → ℝ) (T : E → E → ℝ) (D : E → ℝ) (x x_bar : E) : ℝ :=
  max (Ξ x x_bar) (T x x_bar - D x_bar)

/-- The nominal triggering condition $\Xi$ dominates the deadline-induced triggering condition
$\Xi'(x, \bar{x}) = \max(\Xi(x, \bar{x}), T(x, \bar{x}) - \mathcal{D}(\bar{x}))$. -/
theorem dominatesTrigger_deadlineInducedTrigger (Ξ : E → E → ℝ) (T : E → E → ℝ) (D : E → ℝ) :
    DominatesTrigger Ξ (deadlineInducedTrigger Ξ T D) := by
  intro x x_bar hlt
  exact lt_of_le_of_lt (le_max_left _ _) hlt

/-- When the flow carries an elapsed-time functional $T(\phi(\tau, \bar{x}), \bar{x}) = \tau$ for
all $\tau \ge 0$ (e.g. on time-augmented states), the dominated triggering condition
$\Xi' = \text{deadlineInducedTrigger } \Xi\ T\ \mathcal{D}$ has inter-event time
$\tau_{\Xi'}(x) = \min\{\tau_\Xi(x), \mathcal{D}(x)\}$ and generates the identical triggering
sequence $(t_i, x(t_i))$ as the dynamic-deadline scheme using $\Xi$ and $\mathcal{D}$. -/
theorem trigger_with_deadlines_equiv_dominated (Ξ : E → E → ℝ) (φ : ℝ → E → E) (J : E → E)
    {T : E → E → ℝ} (hT : ∀ (x : E) {τ : ℝ}, 0 ≤ τ → T (φ τ x) x = τ)
    {δ_min δ_max : ℝ} (hδ_min : 0 < δ_min) {D : E → ℝ}
    (hD : ∀ x : E, δ_min ≤ D x ∧ D x ≤ δ_max) :
    ∃ Ξ' : E → E → ℝ, DominatesTrigger Ξ Ξ' ∧
      (∀ x : E, interEventTime Ξ' φ δ_max x = interEventTimeWithDeadline Ξ φ (D x) x) ∧
      (∀ (t₀ : ℝ) (x₀ : E) (i : ℕ),
        nominalEventSeq Ξ' φ J δ_max t₀ x₀ i = deadlineEventSeq Ξ φ J D t₀ x₀ i) := by
  have htau : ∀ x : E,
      interEventTimeWithDeadline (deadlineInducedTrigger Ξ T D) φ δ_max x =
        interEventTimeWithDeadline Ξ φ (D x) x := by
    intro x
    have hDx₀ : 0 ≤ D x := le_trans (le_of_lt hδ_min) (hD x).1
    have hδ_max₀ : 0 ≤ δ_max := le_trans hDx₀ (hD x).2
    have hne : (rawTriggerElapsedSet (deadlineInducedTrigger Ξ T D) φ x).Nonempty := by
      refine ⟨D x, hDx₀, ?_⟩
      simp [deadlineInducedTrigger, hT x hDx₀]
    rw [interEventTimeWithDeadline_eq_min_of_nonempty
      (deadlineInducedTrigger Ξ T D) φ hδ_max₀ hne]
    have hinf_le : sInf (rawTriggerElapsedSet (deadlineInducedTrigger Ξ T D) φ x) ≤ D x := by
      refine csInf_le (rawTriggerElapsedSet_bddBelow _ φ x) ⟨hDx₀, ?_⟩
      simp [deadlineInducedTrigger, hT x hDx₀]
    rw [min_eq_left (le_trans hinf_le (hD x).2)]
    apply le_antisymm
    · refine le_csInf (triggerElapsedSet_nonempty Ξ φ (D x) x) (fun τ hτ ↦ ?_)
      rcases hτ with ⟨hτ₀, hΞ⟩ | rfl
      · refine csInf_le (rawTriggerElapsedSet_bddBelow _ φ x) ⟨hτ₀, ?_⟩
        exact le_trans hΞ (le_max_left _ _)
      · exact hinf_le
    · refine le_csInf hne (fun τ hτ ↦ ?_)
      rcases hτ with ⟨hτ₀, hmax⟩
      simp only [deadlineInducedTrigger, le_max_iff, hT x hτ₀, sub_nonneg] at hmax
      rcases hmax with hΞ | hDle
      · exact csInf_le (triggerElapsedSet_bddBelow Ξ φ hDx₀ x) (Or.inl ⟨hτ₀, hΞ⟩)
      · exact le_trans (interEventTimeWithDeadline_le_deadline Ξ φ hDx₀ x) hDle
  refine ⟨deadlineInducedTrigger Ξ T D, dominatesTrigger_deadlineInducedTrigger Ξ T D, htau, ?_⟩
  intro t₀ x₀ i
  induction i with
  | zero => rfl
  | succ i ih =>
    unfold nominalEventSeq at ih ⊢
    simp only [deadlineEventSeq]
    rw [ih, htau]

/-- Stationary-state counterexample for state-only $\Xi'$ in Proposition 2: if $x_0$ is an
equilibrium point of the flow ($\phi(\tau, x_0) = x_0$ for all $\tau \ge 0$) with
$\Xi(x_0, x_0) < 0$ and the deadline policy selects $\mathcal{D}(x_0) \in (0, \delta_{\max})$, then
the dynamic-deadline scheme triggers at elapsed time $\mathcal{D}(x_0)$, whereas for ANY purely
state-dependent triggering condition $\Xi' : E \to E \to \mathbb{R}$, the nominal scheme triggers at
elapsed time $0$ (if $\Xi'(x_0, x_0) \ge 0$) or $\delta_{\max}$ (if $\Xi'(x_0, x_0) < 0$), and
therefore never equals $\mathcal{D}(x_0)$. -/
theorem no_stateOnly_equiv_trigger_at_equilibrium (Ξ : E → E → ℝ) (φ : ℝ → E → E)
    {x₀ : E} (heq : ∀ τ : ℝ, 0 ≤ τ → φ τ x₀ = x₀) (hΞ : Ξ x₀ x₀ < 0)
    {δ_min δ_max : ℝ} (hδ_min : 0 < δ_min) (hδ_lt : δ_min < δ_max)
    {D : E → ℝ} (hD : ∀ x : E, δ_min ≤ D x ∧ D x ≤ δ_max) (hDx₀ : D x₀ < δ_max) :
    interEventTimeWithDeadline Ξ φ (D x₀) x₀ = D x₀ ∧
      ∀ Ξ' : E → E → ℝ,
        (interEventTime Ξ' φ δ_max x₀ = 0 ∨ interEventTime Ξ' φ δ_max x₀ = δ_max) ∧
        interEventTime Ξ' φ δ_max x₀ ≠ interEventTimeWithDeadline Ξ φ (D x₀) x₀ := by
  have hemp : rawTriggerElapsedSet Ξ φ x₀ = ∅ := by
    ext τ
    simp only [mem_rawTriggerElapsedSet, Set.mem_empty_iff_false, iff_false, not_and, not_le]
    intro hτ
    rw [heq τ hτ]
    exact hΞ
  have hdeadline : interEventTimeWithDeadline Ξ φ (D x₀) x₀ = D x₀ :=
    interEventTimeWithDeadline_eq_of_empty Ξ φ (D x₀) hemp
  refine ⟨hdeadline, fun Ξ' ↦ ?_⟩
  have hδ_max₀ : 0 ≤ δ_max := le_of_lt (lt_trans hδ_min hδ_lt)
  have hDx₀_pos : 0 < D x₀ := lt_of_lt_of_le hδ_min (hD x₀).1
  by_cases hΞ' : 0 ≤ Ξ' x₀ x₀
  · have hzero : interEventTime Ξ' φ δ_max x₀ = 0 := by
      apply le_antisymm
      · have h0 : (0 : ℝ) ≤ 0 := le_rfl
        have hΞ'0 : 0 ≤ Ξ' (φ 0 x₀) x₀ := by rwa [heq 0 h0]
        exact interEventTimeWithDeadline_le_of_trigger Ξ' φ hδ_max₀ h0 hΞ'0
      · exact interEventTime_nonneg Ξ' φ hδ_max₀ x₀
    refine ⟨Or.inl hzero, ?_⟩
    rw [hzero, hdeadline]
    exact ne_of_lt hDx₀_pos
  · push Not at hΞ'
    have hemp' : rawTriggerElapsedSet Ξ' φ x₀ = ∅ := by
      ext τ
      simp only [mem_rawTriggerElapsedSet, Set.mem_empty_iff_false, iff_false, not_and, not_le]
      intro hτ
      rw [heq τ hτ]
      exact hΞ'
    have hmax : interEventTime Ξ' φ δ_max x₀ = δ_max :=
      interEventTimeWithDeadline_eq_of_empty Ξ' φ δ_max hemp'
    refine ⟨Or.inr hmax, ?_⟩
    rw [hmax, hdeadline]
    exact ne_of_gt hDx₀

end DominationAndSafetyLayer

end Papers.arxiv_2409_09812
