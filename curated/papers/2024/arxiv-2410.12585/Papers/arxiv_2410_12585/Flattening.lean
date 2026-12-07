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

public import Papers.arxiv_2410_12585.Defs
public import Mathlib.Data.Set.Lattice.Indexed
import Mathlib.Tactic.Common

/-!
# From Persistent Norms to Ephemeral Norms (Ephemeral Flattening)

This module formalizes Section 4 (and its Appendix proofs) of Shaun Azzopardi and
Gordon J. Pace, *Sound Conflict Analysis for Timed Contract Automata* (`arXiv:2410.12585`).

## Main definitions

- `activeAbstract`: abstract active-norm set `active_α(N, p:a)` (`main.tex:387`).
- `tc`, `matchesAction`, `tauCond`: per-norm discharge timing condition `tc(n)` and
  satisfaction/non-satisfaction timing constraint `Τ(p:a, N_sat, N_¬sat)` (`main.tex:394-408`).
- `FlatteningState`, `FlatteningTrans`, `TimedContractAutomaton.flattening`: the ephemeral
  flattening `M⁺ = ⟨Q⁺, q₀⁺, →⁺, ∅, eph⁺⟩` (`main.tex:433-463`).

## Main results

- `active_mem_activeAbstract`: Lemma 1 (`lem:correctactive`, `main.tex:390-392`).
- `tauCond_mutually_exclusive`: Lemma 2 (`lem:mutexcl`, `main.tex:412-414, 625-635`).
- `tc_of_sat`: Lemma 3 (`lem:tcsat`, `main.tex:423-425, 637-646`).
- `TimedContractAutomaton.flattening_isDeterministic` and `flattening_isWellFormed`:
  Lemma 4 (`main.tex:467-469, 648-659`).
- `TimedContractAutomaton.normStep_violated_flattening`: Lemma 5 (`lem:viol`,
  `main.tex:479-484`).
- `TimedContractAutomaton.normStep_running_flattening`: Lemma 6 (`lem:sat`,
  `main.tex:488-493, 661-668`).
- `TimedContractAutomaton.semantics_correspondence`, `semantics_correspondence_state`,
  `semantics_correspondence_exists`, `violated_correspondence`: Theorem 1
  (`thm:semanticscorres`, `main.tex:497-499, 670-699`).
- `TimedContractAutomaton.isViolated_iff_flattening`: Corollary 1 (`main.tex:511-513`).
- `TimedContractAutomaton.isConflictFree_iff_flattening`: Corollary 2
  (`lem:conflictmaintained`, `main.tex:516-521`).

## Implementation notes

The leftover symbol `τ_to` in the displayed implicit-transition rule at `main.tex:457` is
omitted (equivalent to `True`), matching Footnote 1 (`main.tex:257`, "we do not cover
timeouts in this paper") and the Appendix proofs (`main.tex:657, 698`). Implicit transitions
are generated for every `p : P` and `ev : ObservedAction A` so that `M⁺` is complete on all
timed-trace events (`flattening_hasEnabledTrans`).
-/

public section

namespace Papers.arxiv_2410_12585

universe uQ uP uA uC uT

section AbstractActiveAndTiming

variable {P : Type uP} {A : Type uA} {C : Type uC} {T : Type uT}

/-- Abstract active norms `active_α(N, p:a)` (`main.tex:387`): all subsets `N' ⊆ N` that
retain every obligation in `N` not over `(p, ev)`. -/
public def activeAbstract (N : Set (TimedNorm P A C T)) (p : P) (ev : ObservedAction A) :
    Set (Set (TimedNorm P A C T)) :=
  {N' | N' ⊆ N ∧ ∀ p' a' τ, TimedNorm.obligation p' a' τ ∈ N →
    (p' ≠ p ∨ ObservedAction.performed a' ≠ ev) → TimedNorm.obligation p' a' τ ∈ N'}

/-- Semantic characterization of membership in `activeAbstract`. -/
public theorem mem_activeAbstract_iff {N N' : Set (TimedNorm P A C T)}
    {p : P} {ev : ObservedAction A} :
    N' ∈ activeAbstract N p ev ↔
      N' ⊆ N ∧ ∀ p' a' τ, TimedNorm.obligation p' a' τ ∈ N →
        (p' ≠ p ∨ ObservedAction.performed a' ≠ ev) → TimedNorm.obligation p' a' τ ∈ N' :=
  Iff.rfl

/-- Every set in `active_α(N, p:ev)` is a subset of `N`. -/
public theorem subset_of_mem_activeAbstract {N N' : Set (TimedNorm P A C T)}
    {p : P} {ev : ObservedAction A} (hN' : N' ∈ activeAbstract N p ev) : N' ⊆ N :=
  (mem_activeAbstract_iff.1 hN').1

/-- **Lemma 1** (`lem:correctactive`, `main.tex:390-392`): for every clock valuation `v` and
observed action `(p, ev)`, the concrete active set `active(N, (p:ev, v))` belongs to
`active_α(N, p:ev)`. -/
public theorem active_mem_activeAbstract [Add T] [Zero T] [LE T]
    (N : Set (TimedNorm P A C T)) (p : P) (ev : ObservedAction A) (v : ClockValuation C T) :
    active N p ev v ∈ activeAbstract N p ev := by
  refine mem_activeAbstract_iff.2 ⟨active_subset N p ev v, fun p' a' τ hmem hne ↦ ?_⟩
  refine mem_active_iff.2 ⟨hmem, fun hsat ↦ ?_⟩
  rw [sat_obligation_iff] at hsat
  rcases hne with hp | ha
  · exact hp hsat.1.symm
  · exact ha hsat.2.1.symm

/-- Timing condition `tc(n)` required to discharge a timed norm `n` (`main.tex:395-399`). -/
public def tc [Add T] [Zero T] [LE T] : TimedNorm P A C T → ClockPredicate C T
  | .obligation _ _ τ => τ
  | .permission _ _ τ => fun v ↦ exceeds v τ
  | .prohibition _ _ τ => fun v ↦ exceeds v τ

/-- Discharge timing condition of an obligation. -/
@[simp]
public theorem tc_obligation [Add T] [Zero T] [LE T]
    (p : P) (a : A) (τ : ClockPredicate C T) (v : ClockValuation C T) :
    tc (.obligation p a τ) v ↔ τ v := Iff.rfl

/-- Discharge timing condition of a permission. -/
@[simp]
public theorem tc_permission [Add T] [Zero T] [LE T]
    (p : P) (a : A) (τ : ClockPredicate C T) (v : ClockValuation C T) :
    tc (.permission p a τ) v ↔ exceeds v τ := Iff.rfl

/-- Discharge timing condition of a prohibition. -/
@[simp]
public theorem tc_prohibition [Add T] [Zero T] [LE T]
    (p : P) (a : A) (τ : ClockPredicate C T) (v : ClockValuation C T) :
    tc (.prohibition p a τ) v ↔ exceeds v τ := Iff.rfl

/-- **Lemma 3** (`lem:tcsat`, `main.tex:423-425, 637-646`): if a norm `n` is satisfied by
`(p:ev, v)`, then its timing condition `tc(n)(v)` holds. -/
public theorem tc_of_sat [Add T] [Zero T] [LE T]
    {n : TimedNorm P A C T} {p : P} {ev : ObservedAction A} {v : ClockValuation C T}
    (hsat : sat n p ev v) : tc n v := by
  cases n with
  | obligation p' a' τ =>
      rw [sat_obligation_iff] at hsat
      exact hsat.2.2
  | permission p' a' τ =>
      rw [sat_permission_iff] at hsat
      exact (tc_permission p' a' τ v).2 hsat
  | prohibition p' a' τ =>
      rw [sat_prohibition_iff] at hsat
      exact (tc_prohibition p' a' τ v).2 hsat

/-- Predicate identifying the norms that can potentially be satisfied by `(p, ev)` at some
valuation: all permissions, all prohibitions, and all obligations over `(p, ev)`
(`main.tex:406`). -/
public def matchesAction (p : P) (ev : ObservedAction A) : TimedNorm P A C T → Prop
  | .permission _ _ _ => True
  | .prohibition _ _ _ => True
  | .obligation p' a' _ => p' = p ∧ ObservedAction.performed a' = ev

/-- Exact factorization of `sat` into `matchesAction` and `tc`. -/
public theorem sat_iff_matchesAction_and_tc [Add T] [Zero T] [LE T]
    {n : TimedNorm P A C T} {p : P} {ev : ObservedAction A} {v : ClockValuation C T} :
    sat n p ev v ↔ matchesAction p ev n ∧ tc n v := by
  cases n with
  | obligation p' a' τ =>
      rw [sat_obligation_iff, tc_obligation]
      simp only [matchesAction]
      constructor
      · rintro ⟨rfl, rfl, hτ⟩
        exact ⟨⟨rfl, rfl⟩, hτ⟩
      · rintro ⟨⟨rfl, rfl⟩, hτ⟩
        exact ⟨rfl, rfl, hτ⟩
  | permission p' a' τ =>
      simp [matchesAction]
  | prohibition p' a' τ =>
      simp [matchesAction]

/-- Timing constraint `Τ(p:ev, N_sat, N_¬sat)` (`main.tex:405-406`): every norm in `N_sat`
satisfies `tc`, and no norm in `N_¬sat` matching `(p, ev)` (permission, prohibition, or
obligation over `(p, ev)`) satisfies `tc`. -/
public def tauCond [Add T] [Zero T] [LE T]
    (p : P) (ev : ObservedAction A)
    (Nsat Nnsat : Set (TimedNorm P A C T)) : ClockPredicate C T :=
  fun v ↦ (∀ n ∈ Nsat, tc n v) ∧ ¬ ∃ n ∈ Nnsat, matchesAction p ev n ∧ tc n v

/-- Semantic characterization of `tauCond`. -/
public theorem tauCond_iff [Add T] [Zero T] [LE T]
    {p : P} {ev : ObservedAction A} {Nsat Nnsat : Set (TimedNorm P A C T)}
    {v : ClockValuation C T} :
    tauCond p ev Nsat Nnsat v ↔
      (∀ n ∈ Nsat, tc n v) ∧ ¬ ∃ n ∈ Nnsat, matchesAction p ev n ∧ tc n v := Iff.rfl

/-- For any `N' ∈ active_α(N, p:ev)`, every norm in `N \ N'` matches `(p, ev)`. -/
public theorem matchesAction_of_mem_diff_activeAbstract
    {N N' : Set (TimedNorm P A C T)} {p : P} {ev : ObservedAction A}
    (hN' : N' ∈ activeAbstract N p ev) {n : TimedNorm P A C T} (hn : n ∈ N \ N') :
    matchesAction p ev n := by
  cases n with
  | permission _ _ _ => trivial
  | prohibition _ _ _ => trivial
  | obligation p' a' τ =>
      by_contra hnot
      have hne : p' ≠ p ∨ ObservedAction.performed a' ≠ ev := by
        simp only [matchesAction] at hnot
        tauto
      exact hn.2 ((mem_activeAbstract_iff.1 hN').2 p' a' τ hn.1 hne)

/-- Key characterization of `Τ`: for `N' ∈ active_α(N, p:ev)`, the constraint
`Τ(p:ev, N \ N', N')(v)` holds if and only if `N' = active(N, (p:ev, v))` (`main.tex:403`). -/
public theorem tauCond_iff_eq_active [Add T] [Zero T] [LE T]
    {N N' : Set (TimedNorm P A C T)} {p : P} {ev : ObservedAction A}
    (hN' : N' ∈ activeAbstract N p ev) (v : ClockValuation C T) :
    tauCond p ev (N \ N') N' v ↔ N' = active N p ev v := by
  constructor
  · rintro ⟨hsatAll, hnsatNone⟩
    ext n
    rw [mem_active_iff]
    constructor
    · intro hn
      refine ⟨subset_of_mem_activeAbstract hN' hn, fun hsat ↦ ?_⟩
      rw [sat_iff_matchesAction_and_tc] at hsat
      exact hnsatNone ⟨n, hn, hsat⟩
    · rintro ⟨hnN, hnsat⟩
      by_contra hnN'
      have hmatch := matchesAction_of_mem_diff_activeAbstract hN' ⟨hnN, hnN'⟩
      have htc := hsatAll n ⟨hnN, hnN'⟩
      exact hnsat (sat_iff_matchesAction_and_tc.2 ⟨hmatch, htc⟩)
  · rintro rfl
    refine ⟨fun n hn ↦ ?_, ?_⟩
    · have hsat : sat n p ev v := by
        by_contra hnsat
        exact hn.2 (mem_active_iff.2 ⟨hn.1, hnsat⟩)
      exact tc_of_sat hsat
    · rintro ⟨n, hn, hmatch, htc⟩
      exact (mem_active_iff.1 hn).2 (sat_iff_matchesAction_and_tc.2 ⟨hmatch, htc⟩)

/-- **Lemma 2** (`lem:mutexcl`, `main.tex:412-414, 625-635`): for distinct
`N₁, N₂ ∈ active_α(N, p:ev)`, the timing constraints `Τ(p:ev, N \ N₁, N₁)` and
`Τ(p:ev, N \ N₂, N₂)` are mutually exclusive. -/
public theorem tauCond_mutually_exclusive [Add T] [Zero T] [LE T]
    {N N₁ N₂ : Set (TimedNorm P A C T)} {p : P} {ev : ObservedAction A}
    (h₁ : N₁ ∈ activeAbstract N p ev) (h₂ : N₂ ∈ activeAbstract N p ev)
    (hne : N₁ ≠ N₂) (v : ClockValuation C T) :
    ¬ (tauCond p ev (N \ N₁) N₁ v ∧ tauCond p ev (N \ N₂) N₂ v) := by
  rintro ⟨ht₁, ht₂⟩
  rw [tauCond_iff_eq_active h₁] at ht₁
  rw [tauCond_iff_eq_active h₂] at ht₂
  exact hne (ht₁.trans ht₂.symm)

end AbstractActiveAndTiming

section FlatteningConstruction

variable {Q : Type uQ} {P : Type uP} {A : Type uA} {C : Type uC} {T : Type uT}

/-- States `Q⁺` of the ephemeral flattening `M⁺` (`main.tex:435`): triples `(q, E, P)` with
`E ⊆ eph(q)` and `P ⊆ ⋃ q', pers(q')`. -/
@[ext]
public structure FlatteningState (M : TimedContractAutomaton Q P A C T) where
  /-- Underlying state `q ∈ Q`. -/
  state : Q
  /-- Tracked active ephemeral norms `E ⊆ eph(q)`. -/
  ephemeral : Set (TimedNorm P A C T)
  /-- Tracked active persistent norms `P ⊆ ⋃ q', pers(q')`. -/
  persistent : Set (TimedNorm P A C T)
  /-- Invariant `E ⊆ eph(q)`. -/
  ephemeral_subset : ephemeral ⊆ M.eph state
  /-- Invariant `P ⊆ ⋃ q', pers(q')`. -/
  persistent_subset : persistent ⊆ ⋃ q', M.pers q'

/-- Initial state `q₀⁺ = (q₀, eph(q₀), pers(q₀))` of `M⁺` (`main.tex:436`). -/
@[expose]
public def TimedContractAutomaton.initFlatteningState
    (M : TimedContractAutomaton Q P A C T) : FlatteningState M where
  state := M.init
  ephemeral := M.eph M.init
  persistent := M.pers M.init
  ephemeral_subset := Set.Subset.rfl
  persistent_subset := Set.subset_iUnion M.pers M.init

/-- Transition relation `→⁺` of the ephemeral flattening `M⁺` (`main.tex:438-461`), generated
inductively by explicit transitions (preserving resets and guessing surviving persistent
norms `P'`) and completed implicit self-loops (guessing surviving `E'` and `P'`). -/
public inductive FlatteningTrans [Add T] [Zero T] [LE T]
    (M : TimedContractAutomaton Q P A C T) :
    FlatteningState M → P → ObservedAction A → ClockPredicate C T → ClockReset C T →
      FlatteningState M → Prop where
  /-- Explicit transition rule (`main.tex:443-447`). -/
  | explicit {s : FlatteningState M} {p : P} {ev : ObservedAction A}
      {τ : ClockPredicate C T} {ρ : ClockReset C T} {q' : Q}
      {P' : Set (TimedNorm P A C T)}
      (htr : M.trans s.state p ev τ ρ q')
      (hP' : P' ∈ activeAbstract s.persistent p ev) :
      FlatteningTrans M s p ev
        (fun v ↦ τ v ∧ tauCond p ev (s.persistent \ P') P' v) ρ
        ⟨q', M.eph q', P' ∪ M.pers q', Set.Subset.rfl,
          Set.union_subset ((subset_of_mem_activeAbstract hP').trans s.persistent_subset)
            (Set.subset_iUnion M.pers q')⟩
  /-- Implicit transition rule (`main.tex:452-458`). -/
  | implicit {s : FlatteningState M} {p : P} {ev : ObservedAction A}
      {E' P' : Set (TimedNorm P A C T)}
      (hE' : E' ∈ activeAbstract s.ephemeral p ev)
      (hP' : P' ∈ activeAbstract s.persistent p ev) :
      FlatteningTrans M s p ev
        (fun v ↦ ¬ M.HasEnabledTrans s.state p ev v ∧
          tauCond p ev (s.ephemeral \ E') E' v ∧
          tauCond p ev (s.persistent \ P') P' v) idReset
        ⟨s.state, E', P', (subset_of_mem_activeAbstract hE').trans s.ephemeral_subset,
          (subset_of_mem_activeAbstract hP').trans s.persistent_subset⟩

/-- The ephemeral flattening `M⁺ = ⟨Q⁺, q₀⁺, →⁺, ∅, eph⁺⟩` (`main.tex:433-463`). -/
@[expose]
public def TimedContractAutomaton.flattening [Add T] [Zero T] [LE T]
    (M : TimedContractAutomaton Q P A C T) :
    TimedContractAutomaton (FlatteningState M) P A C T where
  init := M.initFlatteningState
  globalClock := M.globalClock
  trans := FlatteningTrans M
  pers _ := ∅
  eph s := s.ephemeral ∪ s.persistent

/-- `M⁺` preserves the global clock whenever `M` does. -/
public theorem TimedContractAutomaton.flattening_isGlobalClockPreserving [Add T] [Zero T] [LE T]
    {M : TimedContractAutomaton Q P A C T} (hg : M.IsGlobalClockPreserving) :
    M.flattening.IsGlobalClockPreserving := by
  rw [TimedContractAutomaton.isGlobalClockPreserving_iff] at hg ⊢
  intro s p ev σ ρ s' htr
  cases htr with
  | explicit htrM _ => exact hg _ _ _ _ _ _ htrM
  | implicit _ _ => exact not_mem_resetDom_idReset M.globalClock

/-- **Lemma 4** (`main.tex:467-469, 648-659`): if `M` is deterministic, then its ephemeral
flattening `M⁺` is deterministic. -/
public theorem TimedContractAutomaton.flattening_isDeterministic [Add T] [Zero T] [LE T]
    {M : TimedContractAutomaton Q P A C T} (hdet : M.IsDeterministic) :
    M.flattening.IsDeterministic := by
  rw [TimedContractAutomaton.isDeterministic_iff] at hdet ⊢
  intro s p ev σ₁ ρ₁ s₁ σ₂ ρ₂ s₂ h₁ h₂
  cases h₁ with
  | @explicit _ _ q'₁ P'₁ htr₁ hP₁ =>
      cases h₂ with
      | @explicit _ _ q'₂ P'₂ htr₂ hP₂ =>
          rw [or_iff_not_imp_right]
          intro hnot
          push Not at hnot
          rcases hnot with ⟨v, ⟨hτ₁, hTau₁⟩, ⟨hτ₂, hTau₂⟩⟩
          obtain ⟨hqeq, hρeq⟩ :=
            (hdet _ _ _ _ _ _ _ _ _ htr₁ htr₂).resolve_right fun hdisj ↦ hdisj v ⟨hτ₁, hτ₂⟩
          have hPeq : P'₁ = P'₂ := by
            by_contra hne
            exact tauCond_mutually_exclusive hP₁ hP₂ hne v ⟨hTau₁, hTau₂⟩
          refine ⟨?_, hρeq⟩
          ext <;> simp [hqeq, hPeq]
      | implicit _ _ =>
          right
          rintro v ⟨⟨hτ₁, _⟩, ⟨hnone, _, _⟩⟩
          exact hnone (TimedContractAutomaton.hasEnabledTrans_iff.2 ⟨_, _, _, htr₁, hτ₁⟩)
  | @implicit E'₁ P'₁ hE₁ hP₁ =>
      cases h₂ with
      | explicit htr₂ _ =>
          right
          rintro v ⟨⟨hnone, _, _⟩, ⟨hτ₂, _⟩⟩
          exact hnone (TimedContractAutomaton.hasEnabledTrans_iff.2 ⟨_, _, _, htr₂, hτ₂⟩)
      | @implicit E'₂ P'₂ hE₂ hP₂ =>
          rw [or_iff_not_imp_right]
          intro hnot
          push Not at hnot
          rcases hnot with ⟨v, ⟨_, hTauE₁, hTauP₁⟩, ⟨_, hTauE₂, hTauP₂⟩⟩
          have hEeq : E'₁ = E'₂ := by
            by_contra hne
            exact tauCond_mutually_exclusive hE₁ hE₂ hne v ⟨hTauE₁, hTauE₂⟩
          have hPeq : P'₁ = P'₂ := by
            by_contra hne
            exact tauCond_mutually_exclusive hP₁ hP₂ hne v ⟨hTauP₁, hTauP₂⟩
          refine ⟨?_, rfl⟩
          ext <;> simp [hEeq, hPeq]

/-- The ephemeral flattening `M⁺` of a well-formed timed contract automaton is well-formed. -/
public theorem TimedContractAutomaton.flattening_isWellFormed [Add T] [Zero T] [LE T]
    {M : TimedContractAutomaton Q P A C T} (hwf : M.IsWellFormed) :
    M.flattening.IsWellFormed := by
  rw [TimedContractAutomaton.isWellFormed_iff] at hwf ⊢
  exact ⟨M.flattening_isGlobalClockPreserving hwf.1, M.flattening_isDeterministic hwf.2⟩

/-- `M⁺` is complete: for every state `s ∈ Q⁺`, observed action `(p, ev)`, and valuation `v'`,
some explicit transition of `M⁺` is enabled at `v'` (so the do-nothing rule is never
triggered in `M⁺`, `main.tex:380`). -/
public theorem TimedContractAutomaton.flattening_hasEnabledTrans [Add T] [Zero T] [LE T]
    (M : TimedContractAutomaton Q P A C T) (s : FlatteningState M)
    (p : P) (ev : ObservedAction A) (v' : ClockValuation C T) :
    M.flattening.HasEnabledTrans s p ev v' := by
  rw [TimedContractAutomaton.hasEnabledTrans_iff]
  by_cases hen : M.HasEnabledTrans s.state p ev v'
  · rcases TimedContractAutomaton.hasEnabledTrans_iff.1 hen with ⟨τ, ρ, q', htr, hτ⟩
    have hP' := active_mem_activeAbstract s.persistent p ev v'
    refine ⟨_, ρ, _, FlatteningTrans.explicit htr hP', hτ, ?_⟩
    exact (tauCond_iff_eq_active hP' v').2 rfl
  · have hE' := active_mem_activeAbstract s.ephemeral p ev v'
    have hP' := active_mem_activeAbstract s.persistent p ev v'
    refine ⟨_, idReset, _, FlatteningTrans.implicit hE' hP', hen, ?_, ?_⟩
    · exact (tauCond_iff_eq_active hE' v').2 rfl
    · exact (tauCond_iff_eq_active hP' v').2 rfl

end FlatteningConstruction

section SemanticsCorrespondence

variable {Q : Type uQ} {P : Type uP} {A : Type uA} {C : Type uC} {T : Type uT}
variable [AddGroup T] [LE T]

/-- **Lemma 5** (`lem:viol`, `main.tex:479-484`): a norm violation in `(q, v, P, E)` induces
a norm violation in `((q, E, P), v, ∅, E ∪ P)` (bidirectional characterization). -/
public theorem TimedContractAutomaton.normStep_violated_flattening_iff
    (M : TimedContractAutomaton Q P A C T) (s : FlatteningState M)
    (v : ClockValuation C T) (e : TimedEvent P A T) :
    M.NormStep ⟨s.state, v, s.persistent, s.ephemeral⟩ e .violated ↔
      M.flattening.NormStep ⟨s, v, ∅, s.ephemeral ∪ s.persistent⟩ e .violated := by
  constructor
  · intro h
    cases h with
    | violated hvio =>
        refine TimedContractAutomaton.NormStep.violated ?_
        dsimp only [TimedContractAutomaton.flattening]
        simpa only [Set.empty_union, Set.union_comm s.ephemeral s.persistent] using hvio
  · intro h
    cases h with
    | violated hvio =>
        refine TimedContractAutomaton.NormStep.violated ?_
        dsimp only [TimedContractAutomaton.flattening] at hvio
        simpa only [Set.empty_union, Set.union_comm s.ephemeral s.persistent] using hvio

/-- **Lemma 5** (`lem:viol`, `main.tex:479-484`, forward direction). -/
public theorem TimedContractAutomaton.normStep_violated_flattening
    (M : TimedContractAutomaton Q P A C T) (s : FlatteningState M)
    (v : ClockValuation C T) (e : TimedEvent P A T)
    (h : M.NormStep ⟨s.state, v, s.persistent, s.ephemeral⟩ e .violated) :
    M.flattening.NormStep ⟨s, v, ∅, s.ephemeral ∪ s.persistent⟩ e .violated :=
  (M.normStep_violated_flattening_iff s v e).1 h

/-- **Lemma 6** (`lem:sat`, `main.tex:488-493, 661-668`): a non-violating norm transition in
`(q, v, P, E)` corresponds to the matching non-violating norm transition in
`((q, E, P), v, ∅, E ∪ P)`. -/
public theorem TimedContractAutomaton.normStep_running_flattening
    (M : TimedContractAutomaton Q P A C T) (s : FlatteningState M)
    (v : ClockValuation C T) (e : TimedEvent P A T)
    {P' E' : Set (TimedNorm P A C T)}
    (h : M.NormStep ⟨s.state, v, s.persistent, s.ephemeral⟩ e
      (.running ⟨s.state, v, P', E'⟩)) :
    M.flattening.NormStep ⟨s, v, ∅, s.ephemeral ∪ s.persistent⟩ e
      (.running ⟨s, v, ∅, E' ∪ P'⟩) := by
  have hgc : M.flattening.globalClock = M.globalClock := rfl
  cases h with
  | satisfied hnvio =>
      have hnvio' : ¬ ∃ n ∈ (∅ : Set (TimedNorm P A C T)) ∪ (s.ephemeral ∪ s.persistent),
          vio n e.party e.action (shift v (e.time - v M.flattening.globalClock)) := by
        rw [hgc]
        simpa only [Set.empty_union, Set.union_comm s.ephemeral s.persistent] using hnvio
      have hstep := TimedContractAutomaton.NormStep.satisfied (M := M.flattening) (q := s) (v := v)
        (Pset := ∅) (Eset := s.ephemeral ∪ s.persistent) (e := e) hnvio'
      rw [hgc, active_empty, active_union] at hstep
      exact hstep

/-- Every running configuration produced by a single step of `M⁺` from a canonical flattening
configuration `((q, E, P), v, ∅, E ∪ P)` is again canonical. -/
private theorem step_flattening_canonical
    (M : TimedContractAutomaton Q P A C T) (s : FlatteningState M)
    (v : ClockValuation C T) (e : TimedEvent P A T)
    {d : RunningConfig (FlatteningState M) P A C T}
    (hstep : M.flattening.Step (.running ⟨s, v, ∅, s.ephemeral ∪ s.persistent⟩) e (.running d)) :
    d.persNorms = ∅ ∧ d.ephNorms = d.state.ephemeral ∪ d.state.persistent := by
  cases hstep with
  | running hnorm htemp =>
      cases hnorm with
      | satisfied _ =>
          cases htemp with
          | explicit _ _ =>
              simp [TimedContractAutomaton.flattening]
          | implicit hnone =>
              exact False.elim (hnone (M.flattening_hasEnabledTrans s e.party e.action _))

/-- Single-step violation equivalence between `M` and `M⁺` from a matched configuration pair. -/
private theorem step_violated_iff_flattening
    (M : TimedContractAutomaton Q P A C T) (s : FlatteningState M)
    (v : ClockValuation C T) (e : TimedEvent P A T) :
    M.Step (.running ⟨s.state, v, s.persistent, s.ephemeral⟩) e .violated ↔
      M.flattening.Step (.running ⟨s, v, ∅, s.ephemeral ∪ s.persistent⟩) e .violated := by
  constructor
  · intro h
    cases h with
    | violated hnorm =>
        exact TimedContractAutomaton.Step.violated (M.normStep_violated_flattening s v e hnorm)
  · intro h
    cases h with
    | violated hnorm =>
        exact TimedContractAutomaton.Step.violated
          ((M.normStep_violated_flattening_iff s v e).2 hnorm)

/-- Single-step running equivalence between `M` and `M⁺` from a matched configuration pair. -/
private theorem step_running_iff_flattening
    (M : TimedContractAutomaton Q P A C T) (s : FlatteningState M)
    (v : ClockValuation C T) (e : TimedEvent P A T)
    (s' : FlatteningState M) (v' : ClockValuation C T) :
    M.Step (.running ⟨s.state, v, s.persistent, s.ephemeral⟩) e
        (.running ⟨s'.state, v', s'.persistent, s'.ephemeral⟩) ↔
      M.flattening.Step (.running ⟨s, v, ∅, s.ephemeral ∪ s.persistent⟩) e
        (.running ⟨s', v', ∅, s'.ephemeral ∪ s'.persistent⟩) := by
  have hgc : M.flattening.globalClock = M.globalClock := rfl
  set δ := e.time - v M.globalClock
  set vShift := shift v δ
  set P' := active s.persistent e.party e.action vShift
  set E' := active s.ephemeral e.party e.action vShift
  constructor
  · intro hstep
    generalize hc :
      (⟨s'.state, v', s'.persistent, s'.ephemeral⟩ : RunningConfig Q P A C T) = c₂ at hstep
    cases hstep with
    | running hnorm htemp =>
        cases hnorm with
        | satisfied hnvio =>
            have hnormF := M.normStep_running_flattening s v e
              (TimedContractAutomaton.NormStep.satisfied hnvio)
            cases htemp with
            | explicit htr hguard =>
                obtain ⟨hq, hv, hP, hE⟩ := RunningConfig.mk.inj hc
                have hP'abs := active_mem_activeAbstract s.persistent e.party e.action vShift
                have hTauP := (tauCond_iff_eq_active hP'abs vShift).2 rfl
                have htrF := FlatteningTrans.explicit (s := s) htr hP'abs
                have htempF := TimedContractAutomaton.TempStep.explicit (M := M.flattening)
                  (q := s) (v := v) (Pset := ∅) (Eset := E' ∪ P') (e := e) htrF ⟨hguard, hTauP⟩
                have hs' :
                    (⟨_, M.eph _, P' ∪ M.pers _, Set.Subset.rfl,
                      Set.union_subset
                        ((subset_of_mem_activeAbstract hP'abs).trans s.persistent_subset)
                        (Set.subset_iUnion M.pers _)⟩ : FlatteningState M) = s' :=
                  FlatteningState.ext hq.symm hE.symm hP.symm
                have hstepF := TimedContractAutomaton.Step.running hnormF htempF
                have hpersF : ∀ x, M.flattening.pers x = ∅ := fun _ ↦ rfl
                have hephF : ∀ x, M.flattening.eph x = x.ephemeral ∪ x.persistent := fun _ ↦ rfl
                rw [hgc, hpersF, hephF, Set.empty_union, hs', hv.symm] at hstepF
                exact hstepF
            | implicit hnone =>
                obtain ⟨hq, hv, hP, hE⟩ := RunningConfig.mk.inj hc
                have hE'abs := active_mem_activeAbstract s.ephemeral e.party e.action vShift
                have hP'abs := active_mem_activeAbstract s.persistent e.party e.action vShift
                have hTauE := (tauCond_iff_eq_active hE'abs vShift).2 rfl
                have hTauP := (tauCond_iff_eq_active hP'abs vShift).2 rfl
                have htrF := FlatteningTrans.implicit (s := s) hE'abs hP'abs
                have htempF := TimedContractAutomaton.TempStep.explicit (M := M.flattening)
                  (q := s) (v := v) (Pset := ∅) (Eset := E' ∪ P') (e := e)
                  htrF ⟨hnone, hTauE, hTauP⟩
                have hs' :
                    (⟨s.state, E', P',
                      (subset_of_mem_activeAbstract hE'abs).trans s.ephemeral_subset,
                      (subset_of_mem_activeAbstract hP'abs).trans s.persistent_subset⟩ :
                      FlatteningState M) = s' :=
                  FlatteningState.ext hq.symm hE.symm hP.symm
                have hstepF := TimedContractAutomaton.Step.running hnormF htempF
                have hpersF : ∀ x, M.flattening.pers x = ∅ := fun _ ↦ rfl
                have hephF : ∀ x, M.flattening.eph x = x.ephemeral ∪ x.persistent := fun _ ↦ rfl
                rw [hgc, hpersF, hephF, Set.empty_union, override_idReset, hs', hv.symm] at hstepF
                exact hstepF
  · intro hstepF
    generalize hd :
      (⟨s', v', ∅, s'.ephemeral ∪ s'.persistent⟩ :
        RunningConfig (FlatteningState M) P A C T) = d₂ at hstepF
    cases hstepF with
    | running hnormF htempF =>
        cases hnormF with
        | satisfied hnvioF =>
            have hnvio : ¬ ∃ n ∈ s.persistent ∪ s.ephemeral,
                vio n e.party e.action vShift := by
              rw [hgc] at hnvioF
              simpa only [Set.empty_union, Set.union_comm s.ephemeral s.persistent] using hnvioF
            have hnorm := TimedContractAutomaton.NormStep.satisfied (M := M) (q := s.state)
              (v := v) (Pset := s.persistent) (Eset := s.ephemeral) (e := e) hnvio
            cases htempF with
            | explicit htrF hguardF =>
                obtain ⟨hs, hv, _, _⟩ := RunningConfig.mk.inj hd
                rw [hgc] at hguardF hv
                cases htrF with
                | explicit htrM hP'abs =>
                    rcases hguardF with ⟨hτ, hTauP⟩
                    have hPeq : _ = P' := (tauCond_iff_eq_active hP'abs vShift).1 hTauP
                    have htemp := TimedContractAutomaton.TempStep.explicit (M := M)
                      (q := s.state) (v := v) (Pset := P') (Eset := E') (e := e) htrM hτ
                    have hstep := TimedContractAutomaton.Step.running hnorm htemp
                    subst hs
                    simpa only [hv, hPeq] using hstep
                | implicit hE'abs hP'abs =>
                    rcases hguardF with ⟨hnone, hTauE, hTauP⟩
                    have hEeq : _ = E' := (tauCond_iff_eq_active hE'abs vShift).1 hTauE
                    have hPeq : _ = P' := (tauCond_iff_eq_active hP'abs vShift).1 hTauP
                    have htemp := TimedContractAutomaton.TempStep.implicit (M := M)
                      (q := s.state) (v := v) (Pset := P') (Eset := E') (e := e) hnone
                    have hstep := TimedContractAutomaton.Step.running hnorm htemp
                    rw [override_idReset] at hv
                    subst hs
                    simpa only [hv, hEeq, hPeq] using hstep
            | implicit hnoneF =>
                exact False.elim (hnoneF (M.flattening_hasEnabledTrans s e.party e.action _))

/-- Single-step invariant showing that any running successor in `M` from a valid flattening
state remains inside `Q⁺`. -/
private theorem step_preserves_flattening_bounds
    (M : TimedContractAutomaton Q P A C T) (s : FlatteningState M)
    (v : ClockValuation C T) (e : TimedEvent P A T)
    {c' : RunningConfig Q P A C T}
    (hstep : M.Step (.running ⟨s.state, v, s.persistent, s.ephemeral⟩) e (.running c')) :
    c'.ephNorms ⊆ M.eph c'.state ∧ c'.persNorms ⊆ ⋃ q', M.pers q' := by
  cases hstep with
  | running hnorm htemp =>
      cases hnorm with
      | satisfied _ =>
          cases htemp with
          | explicit _ _ =>
              refine ⟨Set.Subset.rfl, ?_⟩
              exact Set.union_subset
                ((active_subset s.persistent _ _ _).trans s.persistent_subset)
                (Set.subset_iUnion M.pers _)
          | implicit _ =>
              exact ⟨(active_subset s.ephemeral _ _ _).trans s.ephemeral_subset,
                (active_subset s.persistent _ _ _).trans s.persistent_subset⟩

/-- Every running configuration reachable in `M⁺` from `conf₀⁺` has `persNorms = ∅` and
`ephNorms = s.ephemeral ∪ s.persistent`. -/
public theorem TimedContractAutomaton.flattening_mTr_canonical
    (M : TimedContractAutomaton Q P A C T) {es : List (TimedEvent P A T)}
    {d : RunningConfig (FlatteningState M) P A C T}
    (hreach : M.flattening.configLTS.MTr M.flattening.initConfig es (.running d)) :
    d.persNorms = ∅ ∧ d.ephNorms = d.state.ephemeral ∪ d.state.persistent := by
  have hinv : M.flattening.configLTS.MTrInv (fun cfg ↦ match cfg with
      | .running r => r.persNorms = ∅ ∧ r.ephNorms = r.state.ephemeral ∪ r.state.persistent
      | .violated => True) := by
    refine Cslib.LTS.mtrInv_of_trInv fun cfg₁ e cfg₂ htr h₁ ↦ ?_
    cases htr with
    | violated _ => trivial
    | running hnorm htemp =>
        rename_i c₁ _ _
        rcases c₁ with ⟨s₁, v₁, P₁, E₁⟩
        rcases h₁ with ⟨hP₁, hE₁⟩
        dsimp only at hP₁ hE₁
        subst hP₁
        subst hE₁
        exact step_flattening_canonical M s₁ v₁ e
          (TimedContractAutomaton.Step.running hnorm htemp)
  exact hinv M.flattening.initConfig es (.running d) hreach ⟨rfl, rfl⟩

/-- Generalized multi-step running correspondence starting from any matched pair
`(⟨s.state, v, s.persistent, s.ephemeral⟩, ⟨s, v, ∅, s.ephemeral ∪ s.persistent⟩)`. -/
private theorem mTr_running_iff_flattening
    (M : TimedContractAutomaton Q P A C T) :
    ∀ (es : List (TimedEvent P A T)) (s : FlatteningState M) (v : ClockValuation C T)
      (s' : FlatteningState M) (v' : ClockValuation C T),
      M.configLTS.MTr (.running ⟨s.state, v, s.persistent, s.ephemeral⟩) es
          (.running ⟨s'.state, v', s'.persistent, s'.ephemeral⟩) ↔
        M.flattening.configLTS.MTr (.running ⟨s, v, ∅, s.ephemeral ∪ s.persistent⟩) es
          (.running ⟨s', v', ∅, s'.ephemeral ∪ s'.persistent⟩)
  | [], s, v, s', v' => by
      simp only [Cslib.LTS.MTr.nil_iff, Config.running.injEq, RunningConfig.mk.injEq]
      constructor
      · rintro ⟨hq, hv, hP, hE⟩
        have hs : s = s' := FlatteningState.ext hq hE hP
        subst hs
        exact ⟨rfl, hv, trivial, rfl⟩
      · rintro ⟨hs, hv, _, _⟩
        subst hs
        exact ⟨rfl, hv, rfl, rfl⟩
  | e :: es, s, v, s', v' => by
      simp only [Cslib.LTS.MTr.cons_iff]
      constructor
      · rintro ⟨mid, hstep, hrest⟩
        cases mid with
        | violated =>
            cases hrest with
            | stepL hbad _ => exact False.elim (M.isTerminal_violated _ _ hbad)
        | running c₁ =>
            obtain ⟨hE₁, hP₁⟩ := step_preserves_flattening_bounds M s v e hstep
            let s₁ : FlatteningState M := ⟨c₁.state, c₁.ephNorms, c₁.persNorms, hE₁, hP₁⟩
            have hstepF := (step_running_iff_flattening M s v e s₁ c₁.val).1 hstep
            have hrestF := (mTr_running_iff_flattening M es s₁ c₁.val s' v').1 hrest
            exact ⟨.running ⟨s₁, c₁.val, ∅, s₁.ephemeral ∪ s₁.persistent⟩, hstepF, hrestF⟩
      · rintro ⟨midF, hstepF, hrestF⟩
        cases midF with
        | violated =>
            cases hrestF with
            | stepL hbad _ => exact False.elim (M.flattening.isTerminal_violated _ _ hbad)
        | running d₁ =>
            obtain ⟨hP₁, hE₁⟩ := step_flattening_canonical M s v e hstepF
            rcases d₁ with ⟨s₁, v₁, P₁, E₁⟩
            dsimp only at hP₁ hE₁
            subst hP₁
            subst hE₁
            have hstep := (step_running_iff_flattening M s v e s₁ v₁).2 hstepF
            have hrest := (mTr_running_iff_flattening M es s₁ v₁ s' v').2 hrestF
            exact ⟨.running ⟨s₁.state, v₁, s₁.persistent, s₁.ephemeral⟩, hstep, hrest⟩

/-- Generalized multi-step violation correspondence starting from any matched pair. -/
private theorem mTr_violated_iff_flattening
    (M : TimedContractAutomaton Q P A C T) :
    ∀ (es : List (TimedEvent P A T)) (s : FlatteningState M) (v : ClockValuation C T),
      M.configLTS.MTr (.running ⟨s.state, v, s.persistent, s.ephemeral⟩) es .violated ↔
        M.flattening.configLTS.MTr (.running ⟨s, v, ∅, s.ephemeral ∪ s.persistent⟩) es .violated
  | [], s, v => by
      simp [Cslib.LTS.MTr.nil_iff]
  | e :: es, s, v => by
      simp only [Cslib.LTS.MTr.cons_iff]
      constructor
      · rintro ⟨mid, hstep, hrest⟩
        cases mid with
        | violated =>
            cases hrest with
            | refl =>
                exact ⟨.violated, (step_violated_iff_flattening M s v e).1 hstep, .refl⟩
            | stepL hbad _ =>
                exact False.elim (M.isTerminal_violated _ _ hbad)
        | running c₁ =>
            obtain ⟨hE₁, hP₁⟩ := step_preserves_flattening_bounds M s v e hstep
            let s₁ : FlatteningState M := ⟨c₁.state, c₁.ephNorms, c₁.persNorms, hE₁, hP₁⟩
            have hstepF := (step_running_iff_flattening M s v e s₁ c₁.val).1 hstep
            have hrestF := (mTr_violated_iff_flattening M es s₁ c₁.val).1 hrest
            exact ⟨.running ⟨s₁, c₁.val, ∅, s₁.ephemeral ∪ s₁.persistent⟩, hstepF, hrestF⟩
      · rintro ⟨midF, hstepF, hrestF⟩
        cases midF with
        | violated =>
            cases hrestF with
            | refl =>
                exact ⟨.violated, (step_violated_iff_flattening M s v e).2 hstepF, .refl⟩
            | stepL hbad _ =>
                exact False.elim (M.flattening.isTerminal_violated _ _ hbad)
        | running d₁ =>
            obtain ⟨hP₁, hE₁⟩ := step_flattening_canonical M s v e hstepF
            rcases d₁ with ⟨s₁, v₁, P₁, E₁⟩
            dsimp only at hP₁ hE₁
            subst hP₁
            subst hE₁
            have hstep := (step_running_iff_flattening M s v e s₁ v₁).2 hstepF
            have hrest := (mTr_violated_iff_flattening M es s₁ v₁).2 hrestF
            exact ⟨.running ⟨s₁.state, v₁, s₁.persistent, s₁.ephemeral⟩, hstep, hrest⟩

/-- Every running configuration reachable in `M` satisfies the `Q⁺` norm-bound invariants
`E ⊆ eph(q)` and `P ⊆ ⋃ q', pers(q')`. -/
public theorem TimedContractAutomaton.mTr_norm_bounds
    (M : TimedContractAutomaton Q P A C T) {es : List (TimedEvent P A T)}
    {c : RunningConfig Q P A C T}
    (hreach : M.configLTS.MTr M.initConfig es (.running c)) :
    c.ephNorms ⊆ M.eph c.state ∧ c.persNorms ⊆ ⋃ q', M.pers q' := by
  have hinv : M.configLTS.MTrInv (fun cfg ↦ match cfg with
      | .running r => r.ephNorms ⊆ M.eph r.state ∧ r.persNorms ⊆ ⋃ q', M.pers q'
      | .violated => True) := by
    refine Cslib.LTS.mtrInv_of_trInv fun cfg₁ e cfg₂ htr h₁ ↦ ?_
    cases htr with
    | violated _ => trivial
    | running hnorm htemp =>
        rename_i c₁ _ _
        rcases c₁ with ⟨q₁, v₁, P₁, E₁⟩
        exact step_preserves_flattening_bounds M ⟨q₁, E₁, P₁, h₁.1, h₁.2⟩ v₁ e
          (TimedContractAutomaton.Step.running hnorm htemp)
  exact hinv M.initConfig es (.running c) hreach
    ⟨Set.Subset.rfl, Set.subset_iUnion M.pers M.init⟩

/-- **Theorem 1** (`thm:semanticscorres`, `main.tex:497-499, 670-699`, state-indexed form):
for every timed trace `ts`, flattening state `s = (q, E, P) ∈ Q⁺`, and valuation `v`,
`M` reaches `(q, v, P, E)` along `ts` iff `M⁺` reaches `((q, E, P), v, ∅, E ∪ P)` along `ts`. -/
public theorem TimedContractAutomaton.semantics_correspondence_state
    (M : TimedContractAutomaton Q P A C T) (ts : TimedTrace P A T)
    (s : FlatteningState M) (v : ClockValuation C T) :
    M.Reaches ts (.running ⟨s.state, v, s.persistent, s.ephemeral⟩) ↔
      M.flattening.Reaches ts (.running ⟨s, v, ∅, s.ephemeral ∪ s.persistent⟩) := by
  rw [reaches_iff, reaches_iff]
  exact mTr_running_iff_flattening M ts.events M.initFlatteningState (fun _ ↦ 0) s v

/-- **Theorem 1** (`thm:semanticscorres`, `main.tex:497-499, 670-699`, unrestricted universal
form): for every timed trace `ts`, state `q`, valuation `v`, and norm sets `Pset, Eset`,
`M` reaches `(q, v, Pset, Eset)` along `ts` iff `(q, Eset, Pset) ∈ Q⁺` and `M⁺` reaches
`((q, Eset, Pset), v, ∅, Eset ∪ Pset)` along `ts`. -/
public theorem TimedContractAutomaton.semantics_correspondence
    (M : TimedContractAutomaton Q P A C T) (ts : TimedTrace P A T)
    (q : Q) (v : ClockValuation C T) (Pset Eset : Set (TimedNorm P A C T)) :
    M.Reaches ts (.running ⟨q, v, Pset, Eset⟩) ↔
      ∃ (hE : Eset ⊆ M.eph q) (hP : Pset ⊆ ⋃ q', M.pers q'),
        M.flattening.Reaches ts
          (.running ⟨⟨q, Eset, Pset, hE, hP⟩, v, ∅, Eset ∪ Pset⟩) := by
  constructor
  · intro h
    obtain ⟨hE, hP⟩ := M.mTr_norm_bounds (reaches_iff.1 h)
    exact ⟨hE, hP, (M.semantics_correspondence_state ts ⟨q, Eset, Pset, hE, hP⟩ v).1 h⟩
  · rintro ⟨hE, hP, hF⟩
    exact (M.semantics_correspondence_state ts ⟨q, Eset, Pset, hE, hP⟩ v).2 hF

/-- **Theorem 1** (`thm:semanticscorres`, literal existential phrasing at `main.tex:498`). -/
public theorem TimedContractAutomaton.semantics_correspondence_exists
    (M : TimedContractAutomaton Q P A C T) (ts : TimedTrace P A T)
    (q : Q) (v : ClockValuation C T) :
    ∃ (Pset Eset : Set (TimedNorm P A C T)),
      M.Reaches ts (.running ⟨q, v, Pset, Eset⟩) ↔
        ∃ (hE : Eset ⊆ M.eph q) (hP : Pset ⊆ ⋃ q', M.pers q'),
          M.flattening.Reaches ts
            (.running ⟨⟨q, Eset, Pset, hE, hP⟩, v, ∅, Eset ∪ Pset⟩) :=
  ⟨∅, ∅, M.semantics_correspondence ts q v ∅ ∅⟩

/-- Trace-level violation correspondence between `M` and `M⁺`. -/
public theorem TimedContractAutomaton.violated_correspondence
    (M : TimedContractAutomaton Q P A C T) (ts : TimedTrace P A T) :
    M.Reaches ts .violated ↔ M.flattening.Reaches ts .violated := by
  rw [reaches_iff, reaches_iff]
  exact mTr_violated_iff_flattening M ts.events M.initFlatteningState (fun _ ↦ 0)

/-- **Corollary 1** (`main.tex:511-513`): a timed contract automaton is violated if and only
if its ephemeral flattening is violated. -/
public theorem TimedContractAutomaton.isViolated_iff_flattening
    (M : TimedContractAutomaton Q P A C T) :
    M.IsViolated ↔ M.flattening.IsViolated := by
  simp only [isViolated_iff]
  constructor
  · rintro ⟨ts, h⟩
    exact ⟨ts, (M.violated_correspondence ts).1 h⟩
  · rintro ⟨ts, h⟩
    exact ⟨ts, (M.violated_correspondence ts).2 h⟩

/-- **Corollary 2** (`lem:conflictmaintained`, `main.tex:516-521`): a timed contract automaton
is conflict-free if and only if its ephemeral flattening is conflict-free. -/
public theorem TimedContractAutomaton.isConflictFree_iff_flattening
    (M : TimedContractAutomaton Q P A C T) :
    M.IsConflictFree ↔ M.flattening.IsConflictFree := by
  simp only [isConflictFree_iff]
  constructor
  · intro hcf ts d hreachF
    obtain ⟨hP, hE⟩ := M.flattening_mTr_canonical (reaches_iff.1 hreachF)
    rcases d with ⟨s, v, Pplus, Eplus⟩
    dsimp only at hP hE
    subst hP
    subst hE
    have hreachM := (M.semantics_correspondence_state ts s v).2 hreachF
    have hnc := hcf ts ⟨s.state, v, s.persistent, s.ephemeral⟩ hreachM
    simpa only [Set.empty_union, Set.union_comm s.ephemeral s.persistent] using hnc
  · intro hcfF ts c hreachM
    rcases c with ⟨q, v, Pset, Eset⟩
    obtain ⟨hE, hP, hreachF⟩ := (M.semantics_correspondence ts q v Pset Eset).1 hreachM
    have hncF := hcfF ts ⟨⟨q, Eset, Pset, hE, hP⟩, v, ∅, Eset ∪ Pset⟩ hreachF
    simpa only [Set.empty_union, Set.union_comm Eset Pset] using hncF

end SemanticsCorrespondence

end Papers.arxiv_2410_12585
