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

public import Papers.arxiv_2410_12585.Flattening
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Sound Conflict Analysis and Attempted-Action Completeness Witness

This module formalizes Section 5 (Conflict Analysis) of Shaun Azzopardi and Gordon J. Pace,
*Sound Conflict Analysis for Timed Contract Automata* (`arXiv:2410.12585`), together with a
formal counterexample documenting why implicit transitions in the ephemeral flattening `M⁺`
must cover attempted actions (`ObservedAction.attempted`) as well as performed actions.

## Main definitions

- `ActionOnlyFlatteningTrans`, `TimedContractAutomaton.actionOnlyFlattening`: variant of
  `M⁺` whose implicit transitions range only over performed actions `A` (excluding attempted
  actions `a_attempt`).
- `attemptedActionCounterexampleAutomaton`: concrete well-formed timed contract automaton
  over `ℝ` witnessing the failure of `thm:semanticscorres` under `actionOnlyFlattening`.

## Main results

- `TimedContractAutomaton.isConflictFree_of_no_reachable_localConflict`: sharpened form of
  Theorem 2 requiring absence of local conflicts only on syntactically reachable states of
  `M⁺`.
- `TimedContractAutomaton.isConflictFree_of_no_localConflict`: **Theorem 2**
  (`main.tex:535-537`): if no state `(q, E, P) ∈ Q⁺` has a local conflict in `E ∪ P`, then
  `M` is conflict-free.
- `actionOnlyFlattening_semantics_counterexample`: concrete disproof showing that
  restricting `M⁺`'s implicit transitions to non-attempted actions falsifies Theorem 1
  (`thm:semanticscorres`, `main.tex:497-499`) on a well-formed automaton and valid timed
  trace (`README.md`, `## Formalization Notes`).
-/

public section

namespace Papers.arxiv_2410_12585

universe uQ uP uA uC uT

section ConflictAnalysis

variable {Q : Type uQ} {P : Type uP} {A : Type uA} {C : Type uC} {T : Type uT}
variable [AddGroup T] [LE T]

/-- Sharpened soundness theorem for conflict analysis: if no syntactically reachable state
`(q, E, P)` of `M⁺` admits a local conflict in `E ∪ P`, then `M` is conflict-free. -/
public theorem TimedContractAutomaton.isConflictFree_of_no_reachable_localConflict
    {M : TimedContractAutomaton Q P A C T}
    (hno : ∀ s : FlatteningState M,
      M.flattening.SyntacticallyReachable s → ¬ LocalConflict (s.ephemeral ∪ s.persistent)) :
    M.IsConflictFree := by
  rw [TimedContractAutomaton.isConflictFree_iff]
  intro ts c hreachM
  rcases c with ⟨q, v, Pset, Eset⟩
  obtain ⟨hE, hP, hreachF⟩ := (M.semantics_correspondence ts q v Pset Eset).1 hreachM
  let s : FlatteningState M := ⟨q, Eset, Pset, hE, hP⟩
  have hsyn : M.flattening.SyntacticallyReachable s :=
    M.flattening.syntacticallyReachable_of_mTr (TimedContractAutomaton.reaches_iff.1 hreachF)
  have hnc := not_conflictAt_of_not_localConflict (hno s hsyn) v
  exact fun hc ↦ hnc (conflictAt_union_comm.1 hc)

/-- **Theorem 2** (`main.tex:535-537`): if for all states `(q, E, P) ∈ Q_{M⁺}`,
`¬ local-conflict(E ∪ P)` holds, then `M` is conflict-free. -/
public theorem TimedContractAutomaton.isConflictFree_of_no_localConflict
    {M : TimedContractAutomaton Q P A C T}
    (hno : ∀ s : FlatteningState M, ¬ LocalConflict (s.ephemeral ∪ s.persistent)) :
    M.IsConflictFree :=
  M.isConflictFree_of_no_reachable_localConflict fun s _ ↦ hno s

end ConflictAnalysis

section AttemptedActionDiscrepancy

variable {Q : Type uQ} {P : Type uP} {A : Type uA} {C : Type uC} {T : Type uT}

/-- Restricted flattening transition relation matching a literal reading of `main.tex:274`
where automaton transitions (and hence `M⁺`'s implicit transitions) range only over
non-attempted actions `ObservedAction.performed a`. -/
public inductive ActionOnlyFlatteningTrans [Add T] [Zero T] [LE T]
    (M : TimedContractAutomaton Q P A C T) :
    FlatteningState M → P → ObservedAction A → ClockPredicate C T → ClockReset C T →
      FlatteningState M → Prop where
  /-- Explicit transition inherited from `M` on a performed action. -/
  | explicit {s : FlatteningState M} {p : P} {a : A}
      {τ : ClockPredicate C T} {ρ : ClockReset C T} {q' : Q}
      {P' : Set (TimedNorm P A C T)}
      (htr : M.trans s.state p (.performed a) τ ρ q')
      (hP' : P' ∈ activeAbstract s.persistent p (.performed a)) :
      ActionOnlyFlatteningTrans M s p (.performed a)
        (fun v ↦ τ v ∧ tauCond p (.performed a) (s.persistent \ P') P' v) ρ
        ⟨q', M.eph q', P' ∪ M.pers q', Set.Subset.rfl,
          Set.union_subset ((subset_of_mem_activeAbstract hP').trans s.persistent_subset)
            (Set.subset_iUnion M.pers q')⟩
  /-- Implicit transition generated only on performed actions `ObservedAction.performed a`. -/
  | implicit {s : FlatteningState M} {p : P} {a : A}
      {E' P' : Set (TimedNorm P A C T)}
      (hE' : E' ∈ activeAbstract s.ephemeral p (.performed a))
      (hP' : P' ∈ activeAbstract s.persistent p (.performed a)) :
      ActionOnlyFlatteningTrans M s p (.performed a)
        (fun v ↦ ¬ M.HasEnabledTrans s.state p (.performed a) v ∧
          tauCond p (.performed a) (s.ephemeral \ E') E' v ∧
          tauCond p (.performed a) (s.persistent \ P') P' v) idReset
        ⟨s.state, E', P', (subset_of_mem_activeAbstract hE').trans s.ephemeral_subset,
          (subset_of_mem_activeAbstract hP').trans s.persistent_subset⟩

/-- Variant ephemeral flattening whose transitions are restricted to `ObservedAction.performed`
(omitting implicit transitions for `ObservedAction.attempted`). -/
@[expose]
public def TimedContractAutomaton.actionOnlyFlattening [Add T] [Zero T] [LE T]
    (M : TimedContractAutomaton Q P A C T) :
    TimedContractAutomaton (FlatteningState M) P A C T where
  init := M.initFlatteningState
  globalClock := M.globalClock
  trans := ActionOnlyFlatteningTrans M
  pers _ := ∅
  eph s := s.ephemeral ∪ s.persistent

/-- The single persistent prohibition `F_{γ ≤ 1}(() : ())` used in the attempted-action
counterexample. -/
public def counterexampleProhibition : TimedNorm Unit Unit Unit ℝ :=
  .prohibition () () (fun v ↦ v () ≤ 1)

/-- A concrete 1-state well-formed timed contract automaton over `ℝ` with no transitions and
one persistent prohibition `F_{γ ≤ 1}(() : ())`. -/
@[expose]
public def attemptedActionCounterexampleAutomaton :
    TimedContractAutomaton Unit Unit Unit Unit ℝ where
  init := ()
  globalClock := ()
  trans _ _ _ _ _ _ := False
  pers _ := {counterexampleProhibition}
  eph _ := ∅

/-- `attemptedActionCounterexampleAutomaton` satisfies all standing well-formedness hypotheses
(`main.tex:278`). -/
public theorem attemptedActionCounterexampleAutomaton_isWellFormed :
    attemptedActionCounterexampleAutomaton.IsWellFormed := by
  rw [TimedContractAutomaton.isWellFormed_iff,
    TimedContractAutomaton.isGlobalClockPreserving_iff,
    TimedContractAutomaton.isDeterministic_iff]
  refine ⟨fun _ _ _ _ _ _ h ↦ False.elim h, fun _ _ _ _ _ _ _ _ _ h ↦ False.elim h⟩

/-- Concrete single-event timed trace observing an attempted action at timestamp `2`. -/
@[expose]
public def attemptedActionTrace : TimedTrace Unit Unit ℝ :=
  TimedTrace.singleton ⟨(), .attempted (), 2⟩ (by norm_num)

/-- **Counterexample for `ActionOnlyFlatteningTrans` (`main.tex:274, 450, 498`)**:
on the well-formed automaton `attemptedActionCounterexampleAutomaton` and valid timed trace
`attemptedActionTrace`, `M` discharges `counterexampleProhibition` and reaches
`((), λ _ ↦ 2, ∅, ∅)`, whereas `M.actionOnlyFlattening` has no transition on
`ObservedAction.attempted ()`, falls back to the do-nothing rule, and therefore does not
reach `(((), ∅, ∅), λ _ ↦ 2, ∅, ∅)`. -/
public theorem actionOnlyFlattening_semantics_counterexample :
    let M := attemptedActionCounterexampleAutomaton
    M.Reaches attemptedActionTrace (.running ⟨(), fun _ ↦ 2, ∅, ∅⟩) ∧
      ∀ (hE : (∅ : Set (TimedNorm Unit Unit Unit ℝ)) ⊆ M.eph ())
        (hP : (∅ : Set (TimedNorm Unit Unit Unit ℝ)) ⊆ ⋃ q', M.pers q'),
        ¬ M.actionOnlyFlattening.Reaches attemptedActionTrace
            (.running ⟨⟨(), ∅, ∅, hE, hP⟩, fun _ ↦ 2, ∅, ∅ ∪ ∅⟩) := by
  let M := attemptedActionCounterexampleAutomaton
  have hvShift : shift (fun _ : Unit ↦ (0 : ℝ)) (2 - 0) = fun _ ↦ 2 := by
    funext _
    rw [shift_apply]
    norm_num
  have hexceeds : exceeds (fun _ : Unit ↦ (2 : ℝ)) (fun v ↦ v () ≤ 1) := by
    rw [exceeds_iff]
    intro δ hδ hle
    rw [shift_apply] at hle
    linarith
  have hnvio : ¬ ∃ n ∈ M.pers () ∪ M.eph (),
      vio n () (.attempted ()) (shift (fun _ : Unit ↦ (0 : ℝ)) (2 - (0 : ℝ))) := by
    rintro ⟨n, hn, hvio⟩
    simp only [M, attemptedActionCounterexampleAutomaton, Set.union_empty,
      Set.mem_singleton_iff] at hn
    subst hn
    rw [counterexampleProhibition, vio_prohibition_iff] at hvio
    cases hvio.2.1
  have hactP : active (M.pers ()) () (.attempted ()) (fun _ ↦ 2) = ∅ := by
    ext n
    rw [mem_active_iff]
    simp only [M, attemptedActionCounterexampleAutomaton, Set.mem_singleton_iff,
      Set.mem_empty_iff_false, iff_false, not_and, not_not]
    rintro rfl
    rw [counterexampleProhibition, sat_prohibition_iff]
    exact hexceeds
  constructor
  · rw [TimedContractAutomaton.reaches_iff]
    refine Cslib.LTS.MTr.single M.configLTS ?_
    have hnorm := TimedContractAutomaton.NormStep.satisfied (M := M) (q := ())
      (v := fun _ ↦ 0) (Pset := M.pers ()) (Eset := M.eph ())
      (e := ⟨(), .attempted (), 2⟩) hnvio
    have htemp := TimedContractAutomaton.TempStep.implicit (M := M) (q := ())
      (v := fun _ ↦ 0) (Pset := ∅) (Eset := ∅) (e := ⟨(), .attempted (), 2⟩)
      (by
        rw [TimedContractAutomaton.hasEnabledTrans_iff]
        rintro ⟨_, _, _, htr, _⟩
        exact htr)
    have hnorm' : M.NormStep M.initRunningConfig ⟨(), .attempted (), 2⟩
        (.running ⟨(), fun _ ↦ 0, ∅, ∅⟩) := by
      dsimp only at hnorm
      have heph : M.eph () = ∅ := rfl
      rw [hvShift, hactP, heph, active_empty] at hnorm
      exact hnorm
    have htemp' : M.TempStep ⟨(), fun _ ↦ 0, ∅, ∅⟩ ⟨(), .attempted (), 2⟩
        ⟨(), fun _ ↦ 2, ∅, ∅⟩ := by
      dsimp only at htemp
      rw [hvShift] at htemp
      exact htemp
    exact TimedContractAutomaton.Step.running hnorm' htemp'
  · intro hE hP hreachF
    rw [TimedContractAutomaton.reaches_iff] at hreachF
    have hstepF := Cslib.LTS.MTr.single_invert M.actionOnlyFlattening.configLTS
      M.actionOnlyFlattening.initConfig ⟨(), .attempted (), 2⟩ _ hreachF
    cases hstepF with
    | running hnormF htempF =>
        cases hnormF with
        | satisfied _ =>
            generalize hd :
              (⟨⟨(), ∅, ∅, hE, hP⟩, fun _ ↦ 2, ∅, ∅ ∪ ∅⟩ :
                RunningConfig (FlatteningState M) Unit Unit Unit ℝ) = d₂ at htempF
            cases htempF with
            | explicit htrF _ =>
                cases htrF
            | implicit _ =>
                obtain ⟨hs, _, _, _⟩ := RunningConfig.mk.inj hd
                have hpers : M.initFlatteningState.persistent = ∅ :=
                  (congrArg FlatteningState.persistent hs).symm
                have hmem : counterexampleProhibition ∈ (∅ : Set (TimedNorm Unit Unit Unit ℝ)) := by
                  rw [← hpers]
                  exact Set.mem_singleton counterexampleProhibition
                exact hmem

end AttemptedActionDiscrepancy

end Papers.arxiv_2410_12585
