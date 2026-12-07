module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shaun Azzopardi, Gordon Pace, "Sound
   Conflict Analysis for Timed Contract Automata", arXiv:2410.12585,
   https://arxiv.org/abs/2410.12585. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Foundations.Semantics.LTS.Basic
public import Mathlib.Algebra.Order.Group.Defs
public import Mathlib.Data.List.Pairwise
public import Mathlib.Data.Set.Basic
import Mathlib.Tactic.Common

/-!
# Timed Contract Automata: Syntax, Semantics, and Normative Conflicts

This module formalizes Section 2 (Background) and Section 3 (Normative Conflicts) of
Shaun Azzopardi and Gordon J. Pace, *Sound Conflict Analysis for Timed Contract Automata*
(`arXiv:2410.12585`).

## Main definitions

- `ClockValuation`, `ClockPredicate`, `ClockReset`, `shift`, `exceeds`, `override`:
  clock valuations, time advancement `v ≫ δ`, latest-satisfaction exceedance `v > max(τ)`,
  and partial clock resets `v ⊕ ρ` (`main.tex:265`).
- `ObservedAction`, `TimedEvent`, `TimedTrace`: enriched observed alphabet `A_attempted`
  distinguishing performed and attempted actions, timed events, and timed traces with
  non-negative non-decreasing timestamps (`main.tex:268`).
- `TimedNorm`, `vio`, `sat`, `active`: obligations `O_τ(p:a)`, permissions `P_τ(p:a)`,
  and prohibitions `F_τ(p:a)` together with their violation, satisfaction, and active-norm
  semantics (`main.tex:316-323, 385`).
- `TimedContractAutomaton`, `IsGlobalClockPreserving`, `IsDeterministic`, `IsWellFormed`,
  `syntacticLTS`, `SyntacticallyReachable`: timed contract automata, well-formedness, and
  syntactic reachability via `Cslib.LTS` (`main.tex:271-280`).
- `RunningConfig`, `Config`, `initConfig`, `TempStep`, `NormStep`, `Step`, `configLTS`,
  `Reaches`, `IsViolated`: operational configuration transition system (`main.tex:285-343`).
- `ConflictAt`, `IsConflictFree`, `LocalConflict`: pointwise normative conflicts,
  semantic conflict-freedom (`def:conflictfree`), and state-level local conflict
  (`main.tex:348-371, 531`).

## Main results

- `not_vio_and_sat`: no timed norm is simultaneously violated and satisfied at the same
  event and valuation.
- `active_union`, `active_empty`, `active_subset`: algebraic laws for `active`.
- `configLTS_deterministic`: the operational LTS `M.configLTS` of a deterministic timed
  contract automaton is deterministic in the sense of `Cslib.LTS.Deterministic`.
- `globalClock_eq_of_step`: in a global-clock-preserving automaton, each non-violating step
  with timestamp `t` updates the global clock value to `t`.

## Implementation notes

The time domain `T` is parameterized by any linearly ordered additive commutative group
`[AddCommGroup T] [LinearOrder T] [IsOrderedAddMonoid T]`, strictly generalizing continuous
real time `ℝ`. Transition labels range over `ObservedAction A` (`A_attempted`) so that both
original automata (whose transitions typically trigger on `.performed a`) and their
ephemeral flattenings (which complete implicit transitions on all observed events, including
`.attempted a`) share the same carrier; see `ConflictAnalysis.lean` and `README.md`
(`## Formalization Notes`).
-/

public section

namespace Papers.arxiv_2410_12585

universe uQ uP uA uC uT

section Clocks

variable {C : Type uC} {T : Type uT}

/-- A clock valuation assigns a time value in `T` to each clock in `C` (`val_C`, `main.tex:265`). -/
public abbrev ClockValuation (C : Type uC) (T : Type uT) := C → T

/-- A clock predicate over clock valuations (`pred_C`, `main.tex:265`). -/
public abbrev ClockPredicate (C : Type uC) (T : Type uT) := ClockValuation C T → Prop

/-- A partial clock valuation used to reset selected clocks on a transition (`main.tex:274`). -/
public abbrev ClockReset (C : Type uC) (T : Type uT) := C → Option T

/-- The identity (empty-domain) clock reset `ρ_id` resetting no clocks (`main.tex:457`). -/
@[expose]
public def idReset : ClockReset C T := fun _ ↦ none

/-- The domain of a partial clock reset `ρ`: clocks explicitly assigned a reset value. -/
public def resetDom (ρ : ClockReset C T) : Set C := {c | (ρ c).isSome}

/-- Overriding clock valuation `v` by a partial clock reset `ρ` (`v ⊕ ρ`, `main.tex:265`). -/
@[expose]
public def override (v : ClockValuation C T) (ρ : ClockReset C T) : ClockValuation C T :=
  fun c ↦ (ρ c).getD (v c)

/-- Advancing all clocks in valuation `v` by `δ` (`v ≫ δ`, `main.tex:265`). -/
@[expose]
public def shift [Add T] (v : ClockValuation C T) (δ : T) : ClockValuation C T :=
  fun c ↦ v c + δ

/-- Valuation `v` exceeds the latest satisfaction of `τ` (`v > max(τ)`, `main.tex:265`):
for every non-negative time progress `δ ≥ 0`, `τ (v ≫ δ)` is false. -/
public def exceeds [Add T] [Zero T] [LE T]
    (v : ClockValuation C T) (τ : ClockPredicate C T) : Prop :=
  ∀ δ : T, 0 ≤ δ → ¬ τ (shift v δ)

/-- Semantic characterization of `exceeds`. -/
public theorem exceeds_iff [Add T] [Zero T] [LE T]
    {v : ClockValuation C T} {τ : ClockPredicate C T} :
    exceeds v τ ↔ ∀ δ : T, 0 ≤ δ → ¬ τ (shift v δ) := Iff.rfl

/-- Membership in `resetDom ρ` characterizes clocks assigned `some _` by `ρ`. -/
public theorem mem_resetDom_iff {ρ : ClockReset C T} {c : C} :
    c ∈ resetDom ρ ↔ (ρ c).isSome := Iff.rfl

/-- A clock is outside `resetDom ρ` iff `ρ c = none`. -/
public theorem not_mem_resetDom_iff {ρ : ClockReset C T} {c : C} :
    c ∉ resetDom ρ ↔ ρ c = none := by
  simp [resetDom]

/-- The identity reset has empty domain. -/
@[simp]
public theorem resetDom_idReset : resetDom (idReset : ClockReset C T) = ∅ := by
  ext c
  simp [resetDom, idReset]

/-- No clock belongs to the domain of `idReset`. -/
public theorem not_mem_resetDom_idReset (c : C) : c ∉ resetDom (idReset : ClockReset C T) := by
  simp [resetDom, idReset]

/-- Overriding by `idReset` leaves a clock valuation unchanged. -/
@[simp]
public theorem override_idReset (v : ClockValuation C T) : override v idReset = v := rfl

/-- Overriding preserves the value of any clock outside the reset domain. -/
public theorem override_of_not_mem_resetDom {v : ClockValuation C T} {ρ : ClockReset C T} {c : C}
    (hc : c ∉ resetDom ρ) : override v ρ c = v c := by
  rw [not_mem_resetDom_iff] at hc
  simp [override, hc]

/-- Overriding assigns the reset value to any clock mapped to `some t`. -/
public theorem override_of_eq_some {v : ClockValuation C T} {ρ : ClockReset C T} {c : C} {t : T}
    (hc : ρ c = some t) : override v ρ c = t := by
  simp [override, hc]

/-- Pointwise evaluation of `shift`. -/
public theorem shift_apply [Add T] (v : ClockValuation C T) (δ : T) (c : C) :
    shift v δ c = v c + δ := rfl

/-- Advancing all clocks by `0` leaves a clock valuation unchanged. -/
@[simp]
public theorem shift_zero [AddMonoid T] (v : ClockValuation C T) : shift v 0 = v := by
  funext c
  exact add_zero (v c)

/-- Shifting twice adds the time increments. -/
public theorem shift_shift [AddSemigroup T] (v : ClockValuation C T) (δ₁ δ₂ : T) :
    shift (shift v δ₁) δ₂ = shift v (δ₁ + δ₂) := by
  funext c
  exact add_assoc (v c) δ₁ δ₂

/-- If `v` exceeds `τ`, then `τ` does not hold at `v`. -/
public theorem not_of_exceeds [AddMonoid T] [Preorder T]
    {v : ClockValuation C T} {τ : ClockPredicate C T} (h : exceeds v τ) : ¬ τ v := by
  simpa only [shift_zero] using h 0 le_rfl

/-- Exceeding `τ` is preserved under non-negative time shifts. -/
public theorem exceeds_shift [AddCommMonoid T] [Preorder T] [IsOrderedAddMonoid T]
    {v : ClockValuation C T} {τ : ClockPredicate C T} {δ : T}
    (hδ : 0 ≤ δ) (h : exceeds v τ) : exceeds (shift v δ) τ := by
  intro δ' hδ'
  rw [shift_shift]
  exact h (δ + δ') (add_nonneg hδ hδ')

end Clocks

section ActionsAndTraces

variable {P : Type uP} {A : Type uA} {T : Type uT}

/-- Enriched action alphabet `A_attempted = A ∪ {a_attempt | a ∈ A}` (`main.tex:268`). -/
public inductive ObservedAction (A : Type uA) : Type uA where
  /-- A performed action `a ∈ A`. -/
  | performed (a : A)
  /-- An attempted action `a_attempt`. -/
  | attempted (a : A)
  deriving DecidableEq

/-- An observed timed event `(p, a, t)` consisting of a party, an observed action, and a
global-clock timestamp (`main.tex:268`). -/
@[ext]
public structure TimedEvent (P : Type uP) (A : Type uA) (T : Type uT) where
  /-- The party performing or attempting the action. -/
  party : P
  /-- The performed or attempted action. -/
  action : ObservedAction A
  /-- The timestamp according to the global clock. -/
  time : T

/-- A timed trace (`TimedTrace`, `main.tex:268`): a finite sequence of observed timed events
with non-negative, monotonically non-decreasing timestamps. -/
@[ext]
public structure TimedTrace (P : Type uP) (A : Type uA) (T : Type uT) [Zero T] [LE T] where
  /-- The sequence of timed events. -/
  events : List (TimedEvent P A T)
  /-- Every event timestamp is non-negative. -/
  nonneg : ∀ e ∈ events, 0 ≤ e.time
  /-- Event timestamps are monotonically non-decreasing. -/
  mono : (events.map TimedEvent.time).Pairwise (· ≤ ·)

/-- The empty timed trace. -/
@[expose]
public def TimedTrace.empty [Zero T] [LE T] : TimedTrace P A T where
  events := []
  nonneg := by intro e he; cases he
  mono := List.Pairwise.nil

/-- A single-event timed trace with a non-negative timestamp. -/
@[expose]
public def TimedTrace.singleton [Zero T] [LE T] (e : TimedEvent P A T) (he : 0 ≤ e.time) :
    TimedTrace P A T where
  events := [e]
  nonneg := by
    intro e' he'
    simp only [List.mem_singleton] at he'
    exact he' ▸ he
  mono := by simp

end ActionsAndTraces

section Norms

variable {P : Type uP} {A : Type uA} {C : Type uC} {T : Type uT}

/-- A timed deontic norm: an obligation `O_τ(p:a)`, permission `P_τ(p:a)`, or prohibition
`F_τ(p:a)` (`main.tex:316-323`). -/
public inductive TimedNorm (P : Type uP) (A : Type uA) (C : Type uC) (T : Type uT) :
    Type (max uP uA uC uT) where
  /-- Obligation `O_τ(p:a)`: party `p` is obliged to perform `a` while `τ` can still hold. -/
  | obligation (party : P) (action : A) (pred : ClockPredicate C T)
  /-- Permission `P_τ(p:a)`: party `p` is permitted to perform `a` while `τ` holds. -/
  | permission (party : P) (action : A) (pred : ClockPredicate C T)
  /-- Prohibition `F_τ(p:a)`: party `p` is prohibited from performing `a` while `τ` holds. -/
  | prohibition (party : P) (action : A) (pred : ClockPredicate C T)

/-- Violation predicate `vio(n, (p:a, v))` for individual timed norms (`main.tex:317-322`). -/
public def vio [Add T] [Zero T] [LE T] :
    TimedNorm P A C T → P → ObservedAction A → ClockValuation C T → Prop
  | .permission p a τ, p', ev, v => p' = p ∧ ev = .attempted a ∧ τ v
  | .prohibition p a τ, p', ev, v => p' = p ∧ ev = .performed a ∧ τ v
  | .obligation _ _ τ, _, _, v => exceeds v τ

/-- Satisfaction predicate `sat(n, (p:a, v))` for individual timed norms (`main.tex:318-323`). -/
public def sat [Add T] [Zero T] [LE T] :
    TimedNorm P A C T → P → ObservedAction A → ClockValuation C T → Prop
  | .permission _ _ τ, _, _, v => exceeds v τ
  | .prohibition _ _ τ, _, _, v => exceeds v τ
  | .obligation p a τ, p', ev, v => p' = p ∧ ev = .performed a ∧ τ v

/-- Active norms remaining from `N` after observing `(p:a, v)`: all norms in `N` not satisfied
by `(p:a, v)` (`active(N, (p:a, v))`, `main.tex:385`). -/
public def active [Add T] [Zero T] [LE T]
    (N : Set (TimedNorm P A C T)) (p : P) (ev : ObservedAction A) (v : ClockValuation C T) :
    Set (TimedNorm P A C T) :=
  {n ∈ N | ¬ sat n p ev v}

/-- Characterization of `vio` on a permission. -/
public theorem vio_permission_iff [Add T] [Zero T] [LE T]
    {p p' : P} {a : A} {ev : ObservedAction A} {τ : ClockPredicate C T} {v : ClockValuation C T} :
    vio (.permission p a τ) p' ev v ↔ p' = p ∧ ev = .attempted a ∧ τ v := Iff.rfl

/-- Characterization of `vio` on a prohibition. -/
public theorem vio_prohibition_iff [Add T] [Zero T] [LE T]
    {p p' : P} {a : A} {ev : ObservedAction A} {τ : ClockPredicate C T} {v : ClockValuation C T} :
    vio (.prohibition p a τ) p' ev v ↔ p' = p ∧ ev = .performed a ∧ τ v := Iff.rfl

/-- Characterization of `vio` on an obligation. -/
@[simp]
public theorem vio_obligation_iff [Add T] [Zero T] [LE T]
    {p p' : P} {a : A} {ev : ObservedAction A} {τ : ClockPredicate C T} {v : ClockValuation C T} :
    vio (.obligation p a τ) p' ev v ↔ exceeds v τ := Iff.rfl

/-- Characterization of `sat` on a permission. -/
@[simp]
public theorem sat_permission_iff [Add T] [Zero T] [LE T]
    {p p' : P} {a : A} {ev : ObservedAction A} {τ : ClockPredicate C T} {v : ClockValuation C T} :
    sat (.permission p a τ) p' ev v ↔ exceeds v τ := Iff.rfl

/-- Characterization of `sat` on a prohibition. -/
@[simp]
public theorem sat_prohibition_iff [Add T] [Zero T] [LE T]
    {p p' : P} {a : A} {ev : ObservedAction A} {τ : ClockPredicate C T} {v : ClockValuation C T} :
    sat (.prohibition p a τ) p' ev v ↔ exceeds v τ := Iff.rfl

/-- Characterization of `sat` on an obligation. -/
public theorem sat_obligation_iff [Add T] [Zero T] [LE T]
    {p p' : P} {a : A} {ev : ObservedAction A} {τ : ClockPredicate C T} {v : ClockValuation C T} :
    sat (.obligation p a τ) p' ev v ↔ p' = p ∧ ev = .performed a ∧ τ v := Iff.rfl

/-- A norm cannot be simultaneously violated and satisfied by the same event and valuation. -/
public theorem not_vio_and_sat [AddMonoid T] [Preorder T]
    (n : TimedNorm P A C T) (p : P) (ev : ObservedAction A) (v : ClockValuation C T) :
    ¬ (vio n p ev v ∧ sat n p ev v) := by
  rintro ⟨hvio, hsat⟩
  cases n with
  | permission p' a' τ =>
      exact not_of_exceeds hsat hvio.2.2
  | prohibition p' a' τ =>
      exact not_of_exceeds hsat hvio.2.2
  | obligation p' a' τ =>
      exact not_of_exceeds hvio hsat.2.2

/-- Membership characterization for `active`. -/
public theorem mem_active_iff [Add T] [Zero T] [LE T]
    {N : Set (TimedNorm P A C T)} {p : P} {ev : ObservedAction A} {v : ClockValuation C T}
    {n : TimedNorm P A C T} :
    n ∈ active N p ev v ↔ n ∈ N ∧ ¬ sat n p ev v := Iff.rfl

/-- The active norms after an event form a subset of the original set. -/
public theorem active_subset [Add T] [Zero T] [LE T]
    (N : Set (TimedNorm P A C T)) (p : P) (ev : ObservedAction A) (v : ClockValuation C T) :
    active N p ev v ⊆ N := fun _ hn ↦ hn.1

/-- The active norms of the empty set are empty. -/
@[simp]
public theorem active_empty [Add T] [Zero T] [LE T]
    (p : P) (ev : ObservedAction A) (v : ClockValuation C T) :
    active (∅ : Set (TimedNorm P A C T)) p ev v = ∅ := by
  ext n
  simp [active]

/-- Distributivity of `active` over set union (`main.tex:667`). -/
public theorem active_union [Add T] [Zero T] [LE T]
    (N₁ N₂ : Set (TimedNorm P A C T)) (p : P) (ev : ObservedAction A) (v : ClockValuation C T) :
    active (N₁ ∪ N₂) p ev v = active N₁ p ev v ∪ active N₂ p ev v := by
  ext n
  simp only [active, Set.mem_ofPred_eq, Set.mem_union]
  tauto

end Norms

section Automata

variable {Q : Type uQ} {P : Type uP} {A : Type uA} {C : Type uC} {T : Type uT}

/-- A timed contract automaton `M = ⟨Q, q₀, →, pers, eph⟩` with distinguished global clock
`γ ∈ C` (`main.tex:265, 271-276`). -/
@[ext]
public structure TimedContractAutomaton
    (Q : Type uQ) (P : Type uP) (A : Type uA) (C : Type uC) (T : Type uT) where
  /-- Initial state `q₀`. -/
  init : Q
  /-- Distinguished global clock `γ ∈ C`. -/
  globalClock : C
  /-- Transition relation `q --[p:a | τ ↦ ρ]--> q'`. -/
  trans : Q → P → ObservedAction A → ClockPredicate C T → ClockReset C T → Q → Prop
  /-- Persistent norms activated upon entering a state. -/
  pers : Q → Set (TimedNorm P A C T)
  /-- Ephemeral norms active while in a state. -/
  eph : Q → Set (TimedNorm P A C T)

/-- Well-formedness condition (i): the global clock `γ` is never reset by any transition
(`main.tex:278`). -/
public def TimedContractAutomaton.IsGlobalClockPreserving
    (M : TimedContractAutomaton Q P A C T) : Prop :=
  ∀ q p ev τ ρ q', M.trans q p ev τ ρ q' → M.globalClock ∉ resetDom ρ

/-- Well-formedness condition (ii): determinism (`main.tex:278`): any two transitions from
the same state on the same observed action either agree on target state and reset, or have
disjoint clock guards. -/
public def TimedContractAutomaton.IsDeterministic
    (M : TimedContractAutomaton Q P A C T) : Prop :=
  ∀ q p ev τ₁ ρ₁ q₁ τ₂ ρ₂ q₂,
    M.trans q p ev τ₁ ρ₁ q₁ → M.trans q p ev τ₂ ρ₂ q₂ →
    (q₁ = q₂ ∧ ρ₁ = ρ₂) ∨ ∀ v, ¬ (τ₁ v ∧ τ₂ v)

/-- A timed contract automaton is well-formed if it never resets the global clock and is
deterministic (`main.tex:278`). -/
public def TimedContractAutomaton.IsWellFormed
    (M : TimedContractAutomaton Q P A C T) : Prop :=
  M.IsGlobalClockPreserving ∧ M.IsDeterministic

/-- Semantic characterization of `IsGlobalClockPreserving`. -/
public theorem TimedContractAutomaton.isGlobalClockPreserving_iff
    {M : TimedContractAutomaton Q P A C T} :
    M.IsGlobalClockPreserving ↔
      ∀ q p ev τ ρ q', M.trans q p ev τ ρ q' → M.globalClock ∉ resetDom ρ := Iff.rfl

/-- Semantic characterization of `IsDeterministic`. -/
public theorem TimedContractAutomaton.isDeterministic_iff
    {M : TimedContractAutomaton Q P A C T} :
    M.IsDeterministic ↔
      ∀ q p ev τ₁ ρ₁ q₁ τ₂ ρ₂ q₂,
        M.trans q p ev τ₁ ρ₁ q₁ → M.trans q p ev τ₂ ρ₂ q₂ →
        (q₁ = q₂ ∧ ρ₁ = ρ₂) ∨ ∀ v, ¬ (τ₁ v ∧ τ₂ v) := Iff.rfl

/-- Semantic characterization of `IsWellFormed`. -/
public theorem TimedContractAutomaton.isWellFormed_iff
    {M : TimedContractAutomaton Q P A C T} :
    M.IsWellFormed ↔ M.IsGlobalClockPreserving ∧ M.IsDeterministic := Iff.rfl

/-- The syntactic state-transition LTS underlying a timed contract automaton, reusing
`Cslib.LTS`. -/
@[expose]
public def TimedContractAutomaton.syntacticLTS
    (M : TimedContractAutomaton Q P A C T) :
    Cslib.LTS Q (P × ObservedAction A × ClockPredicate C T × ClockReset C T) where
  Tr q lbl q' := M.trans q lbl.1 lbl.2.1 lbl.2.2.1 lbl.2.2.2 q'

/-- Syntactic reachability `reachable(q)` from the initial state `q₀` (`main.tex:280`), defined
directly via `Cslib.LTS.CanReach`. -/
public def TimedContractAutomaton.SyntacticallyReachable
    (M : TimedContractAutomaton Q P A C T) (q : Q) : Prop :=
  M.syntacticLTS.CanReach M.init q

/-- Semantic characterization of `SyntacticallyReachable`. -/
public theorem TimedContractAutomaton.syntacticallyReachable_iff
    {M : TimedContractAutomaton Q P A C T} {q : Q} :
    M.SyntacticallyReachable q ↔ M.syntacticLTS.CanReach M.init q := Iff.rfl

/-- The initial state is syntactically reachable. -/
public theorem TimedContractAutomaton.syntacticallyReachable_init
    (M : TimedContractAutomaton Q P A C T) : M.SyntacticallyReachable M.init :=
  Cslib.LTS.CanReach.refl M.syntacticLTS M.init

/-- Syntactic reachability is closed under automaton transitions. -/
public theorem TimedContractAutomaton.syntacticallyReachable_step
    {M : TimedContractAutomaton Q P A C T} {q q' : Q} {p : P} {ev : ObservedAction A}
    {τ : ClockPredicate C T} {ρ : ClockReset C T}
    (hq : M.SyntacticallyReachable q) (htr : M.trans q p ev τ ρ q') :
    M.SyntacticallyReachable q' := by
  rcases hq with ⟨μs, hμs⟩
  exact ⟨μs ++ [(p, ev, τ, ρ)], Cslib.LTS.MTr.stepR M.syntacticLTS hμs htr⟩

/-- A non-violated (running) configuration `(q, v, P, E)` (`main.tex:285`). -/
@[ext]
public structure RunningConfig
    (Q : Type uQ) (P : Type uP) (A : Type uA) (C : Type uC) (T : Type uT) where
  /-- Current automaton state `q`. -/
  state : Q
  /-- Current clock valuation `v`. -/
  val : ClockValuation C T
  /-- Currently active persistent norms `P`. -/
  persNorms : Set (TimedNorm P A C T)
  /-- Currently active ephemeral norms `E`. -/
  ephNorms : Set (TimedNorm P A C T)

/-- Configurations of a timed contract automaton: either a running configuration `(q, v, P, E)`
or the violation sink `⊥` (`main.tex:285, 334`). -/
public inductive Config
    (Q : Type uQ) (P : Type uP) (A : Type uA) (C : Type uC) (T : Type uT) :
    Type (max uQ uP uA uC uT) where
  /-- A non-violated running configuration `(q, v, P, E)`. -/
  | running (cfg : RunningConfig Q P A C T)
  /-- The violated configuration `⊥`. -/
  | violated

/-- The initial running configuration `(q₀, λ c ↦ 0, pers(q₀), eph(q₀))` (`main.tex:285`). -/
@[expose]
public def TimedContractAutomaton.initRunningConfig [Zero T]
    (M : TimedContractAutomaton Q P A C T) : RunningConfig Q P A C T where
  state := M.init
  val := fun _ ↦ 0
  persNorms := M.pers M.init
  ephNorms := M.eph M.init

/-- The initial configuration `conf₀` of `M` (`main.tex:285`). -/
@[expose]
public def TimedContractAutomaton.initConfig [Zero T]
    (M : TimedContractAutomaton Q P A C T) : Config Q P A C T :=
  .running M.initRunningConfig

/-- Whether some explicit transition from `q` on `(p, ev)` is enabled at valuation `v'`. -/
public def TimedContractAutomaton.HasEnabledTrans
    (M : TimedContractAutomaton Q P A C T) (q : Q) (p : P) (ev : ObservedAction A)
    (v' : ClockValuation C T) : Prop :=
  ∃ τ ρ q', M.trans q p ev τ ρ q' ∧ τ v'

/-- Semantic characterization of `HasEnabledTrans`. -/
public theorem TimedContractAutomaton.hasEnabledTrans_iff
    {M : TimedContractAutomaton Q P A C T} {q : Q} {p : P} {ev : ObservedAction A}
    {v' : ClockValuation C T} :
    M.HasEnabledTrans q p ev v' ↔ ∃ τ ρ q', M.trans q p ev τ ρ q' ∧ τ v' := Iff.rfl

/-- Temporal transition relation `⇒_temp` (`main.tex:290-313`): takes an enabled explicit
transition if one exists, otherwise stays in the same state advancing all clocks by
`δ = t - v(γ)`. -/
public inductive TimedContractAutomaton.TempStep [AddGroup T]
    (M : TimedContractAutomaton Q P A C T) :
    RunningConfig Q P A C T → TimedEvent P A T → RunningConfig Q P A C T → Prop where
  /-- Explicit transition rule (`main.tex:294-299`). -/
  | explicit {q q' : Q} {v : ClockValuation C T} {Pset Eset : Set (TimedNorm P A C T)}
      {e : TimedEvent P A T} {τ : ClockPredicate C T} {ρ : ClockReset C T}
      (htr : M.trans q e.party e.action τ ρ q')
      (hguard : τ (shift v (e.time - v M.globalClock))) :
      M.TempStep ⟨q, v, Pset, Eset⟩ e
        ⟨q', override (shift v (e.time - v M.globalClock)) ρ,
          Pset ∪ M.pers q', M.eph q'⟩
  /-- Implicit (do-nothing) rule when no explicit transition matches (`main.tex:303-312`). -/
  | implicit {q : Q} {v : ClockValuation C T} {Pset Eset : Set (TimedNorm P A C T)}
      {e : TimedEvent P A T}
      (hnone : ¬ M.HasEnabledTrans q e.party e.action (shift v (e.time - v M.globalClock))) :
      M.TempStep ⟨q, v, Pset, Eset⟩ e
        ⟨q, shift v (e.time - v M.globalClock), Pset, Eset⟩

/-- Deontic (norm) transition relation `⇒_norm` (`main.tex:326-343`): transitions to `⊥` if
any active norm in `P ∪ E` is violated at `v ≫ (t - v(γ))`, otherwise filters out satisfied
norms while leaving state and clock valuation unchanged. -/
public inductive TimedContractAutomaton.NormStep [AddGroup T] [LE T]
    (M : TimedContractAutomaton Q P A C T) :
    RunningConfig Q P A C T → TimedEvent P A T → Config Q P A C T → Prop where
  /-- Violation rule (`main.tex:330-335`). -/
  | violated {q : Q} {v : ClockValuation C T} {Pset Eset : Set (TimedNorm P A C T)}
      {e : TimedEvent P A T}
      (hvio : ∃ n ∈ Pset ∪ Eset, vio n e.party e.action (shift v (e.time - v M.globalClock))) :
      M.NormStep ⟨q, v, Pset, Eset⟩ e .violated
  /-- Satisfaction / survival rule (`main.tex:336-341`). -/
  | satisfied {q : Q} {v : ClockValuation C T} {Pset Eset : Set (TimedNorm P A C T)}
      {e : TimedEvent P A T}
      (hnvio : ¬ ∃ n ∈ Pset ∪ Eset, vio n e.party e.action (shift v (e.time - v M.globalClock))) :
      M.NormStep ⟨q, v, Pset, Eset⟩ e
        (.running ⟨q, v,
          active Pset e.party e.action (shift v (e.time - v M.globalClock)),
          active Eset e.party e.action (shift v (e.time - v M.globalClock))⟩)

/-- Combined single-step configuration transition `⇒` (`main.tex:287, 682-686`): a deontic
step followed (if non-violating) by a temporal step. -/
public inductive TimedContractAutomaton.Step [AddGroup T] [LE T]
    (M : TimedContractAutomaton Q P A C T) :
    Config Q P A C T → TimedEvent P A T → Config Q P A C T → Prop where
  /-- A norm violation terminates execution in `⊥`. -/
  | violated {c : RunningConfig Q P A C T} {e : TimedEvent P A T}
      (hnorm : M.NormStep c e .violated) :
      M.Step (.running c) e .violated
  /-- A non-violating deontic step followed by a temporal step. -/
  | running {c c₁ c₂ : RunningConfig Q P A C T} {e : TimedEvent P A T}
      (hnorm : M.NormStep c e (.running c₁))
      (htemp : M.TempStep c₁ e c₂) :
      M.Step (.running c) e (.running c₂)

/-- The operational configuration LTS of `M`, reusing `Cslib.LTS`. -/
@[expose]
public def TimedContractAutomaton.configLTS [AddGroup T] [LE T]
    (M : TimedContractAutomaton Q P A C T) :
    Cslib.LTS (Config Q P A C T) (TimedEvent P A T) where
  Tr := M.Step

/-- Reachability of configuration `c` along timed trace `ts` from `conf₀` (`conf₀ ⟹^ts c`,
defined via `Cslib.LTS.MTr`). -/
public def TimedContractAutomaton.Reaches [AddGroup T] [LE T]
    (M : TimedContractAutomaton Q P A C T) (ts : TimedTrace P A T) (c : Config Q P A C T) : Prop :=
  M.configLTS.MTr M.initConfig ts.events c

/-- Semantic characterization of `Reaches`. -/
public theorem TimedContractAutomaton.reaches_iff [AddGroup T] [LE T]
    {M : TimedContractAutomaton Q P A C T} {ts : TimedTrace P A T} {c : Config Q P A C T} :
    M.Reaches ts c ↔ M.configLTS.MTr M.initConfig ts.events c := Iff.rfl

/-- A timed contract automaton is violated if some timed trace leads to `⊥` (`main.tex:512`). -/
public def TimedContractAutomaton.IsViolated [AddGroup T] [LE T]
    (M : TimedContractAutomaton Q P A C T) : Prop :=
  ∃ ts : TimedTrace P A T, M.Reaches ts .violated

/-- Semantic characterization of `IsViolated`. -/
public theorem TimedContractAutomaton.isViolated_iff [AddGroup T] [LE T]
    {M : TimedContractAutomaton Q P A C T} :
    M.IsViolated ↔ ∃ ts : TimedTrace P A T, M.Reaches ts .violated := Iff.rfl

/-- The violated sink `⊥` is terminal in `M.configLTS`. -/
public theorem TimedContractAutomaton.isTerminal_violated [AddGroup T] [LE T]
    (M : TimedContractAutomaton Q P A C T) : M.configLTS.IsTerminal .violated := by
  intro e c hstep
  cases hstep

/-- Every `NormStep` is deterministic. -/
public theorem TimedContractAutomaton.normStep_unique [AddGroup T] [LE T]
    {M : TimedContractAutomaton Q P A C T} {c : RunningConfig Q P A C T}
    {e : TimedEvent P A T} {d₁ d₂ : Config Q P A C T}
    (h₁ : M.NormStep c e d₁) (h₂ : M.NormStep c e d₂) : d₁ = d₂ := by
  cases h₁ with
  | violated hvio =>
      cases h₂ with
      | violated _ => rfl
      | satisfied hnvio => exact False.elim (hnvio hvio)
  | satisfied hnvio =>
      cases h₂ with
      | violated hvio => exact False.elim (hnvio hvio)
      | satisfied _ => rfl

/-- If `M` is deterministic, then `TempStep` is deterministic. -/
public theorem TimedContractAutomaton.tempStep_unique [AddGroup T]
    {M : TimedContractAutomaton Q P A C T} (hdet : M.IsDeterministic)
    {c c₁ c₂ : RunningConfig Q P A C T} {e : TimedEvent P A T}
    (h₁ : M.TempStep c e c₁) (h₂ : M.TempStep c e c₂) : c₁ = c₂ := by
  cases h₁ with
  | explicit htr₁ hguard₁ =>
      cases h₂ with
      | explicit htr₂ hguard₂ =>
          rcases hdet _ _ _ _ _ _ _ _ _ htr₁ htr₂ with ⟨rfl, rfl⟩ | hdisj
          · rfl
          · exact False.elim (hdisj _ ⟨hguard₁, hguard₂⟩)
      | implicit hnone =>
          exact False.elim (hnone ⟨_, _, _, htr₁, hguard₁⟩)
  | implicit hnone =>
      cases h₂ with
      | explicit htr₂ hguard₂ =>
          exact False.elim (hnone ⟨_, _, _, htr₂, hguard₂⟩)
      | implicit _ => rfl

/-- The operational LTS `M.configLTS` of any deterministic timed contract automaton is
deterministic (`Cslib.LTS.Deterministic`). -/
public theorem TimedContractAutomaton.configLTS_deterministic [AddGroup T] [LE T]
    {M : TimedContractAutomaton Q P A C T} (hdet : M.IsDeterministic) :
    M.configLTS.Deterministic := by
  refine ⟨fun c e c₁ c₂ h₁ h₂ ↦ ?_⟩
  cases h₁ with
  | violated hnorm₁ =>
      cases h₂ with
      | violated _ => rfl
      | running hnorm₂ _ =>
          exact False.elim (by cases M.normStep_unique hnorm₁ hnorm₂)
  | running hnorm₁ htemp₁ =>
      cases h₂ with
      | violated hnorm₂ =>
          exact False.elim (by cases M.normStep_unique hnorm₁ hnorm₂)
      | running hnorm₂ htemp₂ =>
          have hmid := M.normStep_unique hnorm₁ hnorm₂
          cases hmid
          exact congrArg Config.running (M.tempStep_unique hdet htemp₁ htemp₂)

/-- Every non-violating step preserves syntactic reachability of the automaton state. -/
public theorem TimedContractAutomaton.syntacticallyReachable_of_step [AddGroup T] [LE T]
    {M : TimedContractAutomaton Q P A C T} {c c' : RunningConfig Q P A C T}
    {e : TimedEvent P A T}
    (hq : M.SyntacticallyReachable c.state)
    (hstep : M.Step (.running c) e (.running c')) :
    M.SyntacticallyReachable c'.state := by
  cases hstep with
  | running hnorm htemp =>
      cases hnorm with
      | satisfied _ =>
          cases htemp with
          | explicit htr _ => exact M.syntacticallyReachable_step hq htr
          | implicit _ => exact hq

/-- Every non-violated configuration reachable along a trace has a syntactically reachable state. -/
public theorem TimedContractAutomaton.syntacticallyReachable_of_mTr [AddGroup T] [LE T]
    {M : TimedContractAutomaton Q P A C T} {es : List (TimedEvent P A T)}
    {c : RunningConfig Q P A C T}
    (hreach : M.configLTS.MTr M.initConfig es (.running c)) :
    M.SyntacticallyReachable c.state := by
  have hinv : M.configLTS.MTrInv (fun cfg ↦ match cfg with
      | .running r => M.SyntacticallyReachable r.state
      | .violated => True) := by
    refine Cslib.LTS.mtrInv_of_trInv fun cfg₁ e cfg₂ htr h₁ ↦ ?_
    cases htr with
    | violated _ => trivial
    | running hnorm htemp =>
        exact M.syntacticallyReachable_of_step h₁ (.running hnorm htemp)
  exact hinv M.initConfig es (.running c) hreach M.syntacticallyReachable_init

/-- In a global-clock-preserving automaton, each non-violating step updates `v γ` to `e.time`. -/
public theorem TimedContractAutomaton.globalClock_eq_of_step [AddCommGroup T] [LE T]
    {M : TimedContractAutomaton Q P A C T} (hg : M.IsGlobalClockPreserving)
    {c c' : RunningConfig Q P A C T} {e : TimedEvent P A T}
    (hstep : M.Step (.running c) e (.running c')) :
    c'.val M.globalClock = e.time := by
  cases hstep with
  | running hnorm htemp =>
      cases hnorm with
      | satisfied _ =>
          cases htemp with
          | explicit htr _ =>
              dsimp only
              rw [override_of_not_mem_resetDom (hg _ _ _ _ _ _ htr)]
              simp [shift]
          | implicit _ =>
              simp [shift]

end Automata

section Conflicts

variable {Q : Type uQ} {P : Type uP} {A : Type uA} {C : Type uC} {T : Type uT}

/-- Pointwise normative conflict `✠(N, v)` (`main.tex:348-356`): `N` contains either an
obligation or a permission together with a prohibition on the same party and action whose
clock predicates both hold at `v`. -/
public def ConflictAt (N : Set (TimedNorm P A C T)) (v : ClockValuation C T) : Prop :=
  (∃ p a τ τ', TimedNorm.obligation p a τ ∈ N ∧ TimedNorm.prohibition p a τ' ∈ N ∧
    τ v ∧ τ' v) ∨
  (∃ p a τ τ', TimedNorm.permission p a τ ∈ N ∧ TimedNorm.prohibition p a τ' ∈ N ∧
    τ v ∧ τ' v)

/-- A timed contract automaton `M` is conflict-free (`conflict-free(M)`, `def:conflictfree`,
`main.tex:361-371`) if every running configuration reached along any timed trace has no
pointwise conflict among its active persistent and ephemeral norms. -/
public def TimedContractAutomaton.IsConflictFree [AddGroup T] [LE T]
    (M : TimedContractAutomaton Q P A C T) : Prop :=
  ∀ (ts : TimedTrace P A T) (c : RunningConfig Q P A C T),
    M.Reaches ts (.running c) → ¬ ConflictAt (c.persNorms ∪ c.ephNorms) c.val

/-- State-level local conflict `local-conflict(N) = ∃ v, ✠(N, v)` (`main.tex:531`). -/
public def LocalConflict (N : Set (TimedNorm P A C T)) : Prop :=
  ∃ v : ClockValuation C T, ConflictAt N v

/-- Semantic characterization of `ConflictAt`. -/
public theorem conflictAt_iff {N : Set (TimedNorm P A C T)} {v : ClockValuation C T} :
    ConflictAt N v ↔
      (∃ p a τ τ', TimedNorm.obligation p a τ ∈ N ∧ TimedNorm.prohibition p a τ' ∈ N ∧
        τ v ∧ τ' v) ∨
      (∃ p a τ τ', TimedNorm.permission p a τ ∈ N ∧ TimedNorm.prohibition p a τ' ∈ N ∧
        τ v ∧ τ' v) := Iff.rfl

/-- Semantic characterization of `IsConflictFree`. -/
public theorem TimedContractAutomaton.isConflictFree_iff [AddGroup T] [LE T]
    {M : TimedContractAutomaton Q P A C T} :
    M.IsConflictFree ↔
      ∀ (ts : TimedTrace P A T) (c : RunningConfig Q P A C T),
        M.Reaches ts (.running c) → ¬ ConflictAt (c.persNorms ∪ c.ephNorms) c.val := Iff.rfl

/-- Semantic characterization of `LocalConflict`. -/
public theorem localConflict_iff {N : Set (TimedNorm P A C T)} :
    LocalConflict N ↔ ∃ v : ClockValuation C T, ConflictAt N v := Iff.rfl

/-- Pointwise conflict is invariant under set equality (in particular commutativity of union). -/
public theorem conflictAt_union_comm {N₁ N₂ : Set (TimedNorm P A C T)} {v : ClockValuation C T} :
    ConflictAt (N₁ ∪ N₂) v ↔ ConflictAt (N₂ ∪ N₁) v := by
  rw [Set.union_comm]

/-- Absence of a local conflict in `N` implies absence of a pointwise conflict at every
valuation `v`. -/
public theorem not_conflictAt_of_not_localConflict {N : Set (TimedNorm P A C T)}
    (h : ¬ LocalConflict N) (v : ClockValuation C T) : ¬ ConflictAt N v :=
  fun hc ↦ h ⟨v, hc⟩

end Conflicts

end Papers.arxiv_2410_12585
