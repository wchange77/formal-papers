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

public import Papers.arxiv_2410_12585.ConflictAnalysis
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Case Study, Incompleteness, and Non-Vacuity Witnesses

This module formalizes Section 6 (Case Study, Figure 1, `main.tex:544-610`) of Shaun Azzopardi
and Gordon J. Pace, *Sound Conflict Analysis for Timed Contract Automata* (`arXiv:2410.12585`),
together with formal proofs of:

1. Well-formedness of the Figure 1 resource-release / high-priority-transaction automaton over
   continuous real time `ℝ` with clock reset `t := 0`.
2. Detection of the local conflict at state `q₄` in `M⁺` (`main.tex:555-556`) and reachability
   of a genuine semantic conflict along a concrete timed trace.
3. Conflict resolution by adding ephemeral prohibition `F(A : start)` in state `q₃`
   (`main.tex:558`), proving the modified automaton is conflict-free while its flattening `M⁺`
   still contains a syntactically reachable locally conflicting state at `q₄` — establishing
   incompleteness of the static conflict analysis (`main.tex:242, 539`).
4. A non-degenerate well-formed 5-state timed contract automaton over `ℝ` (with clock reset,
   persistent obligation, and ephemeral prohibition) whose flattening has no local conflict at
   all, witnessing joint non-vacuity of Theorem 2 (`isConflictFree_of_no_localConflict`).

## Main definitions

- `CaseParty`, `CaseAction`, `CaseClock`, `CaseState`: domain types for Figure 1.
- `caseStudyAutomaton`: the Figure 1 timed contract automaton (`main.tex:564-610`).
- `resolvedCaseStudyAutomaton`: the Figure 1 automaton augmented with `F(A : start)` in `q₃`
  (`main.tex:558`).
- `conflictFreeWitnessAutomaton`: non-degenerate conflict-free witness satisfying the full
  hypotheses of Theorem 2.

## Main results

- `caseStudyAutomaton_isWellFormed`: Figure 1 is well-formed (global-clock-preserving and
  deterministic).
- `caseStudyAutomaton_q4_localConflict`: the flattening of Figure 1 has a syntactically
  reachable local conflict at `q₄`.
- `caseStudyAutomaton_not_isConflictFree`: Figure 1 is not conflict-free.
- `resolvedCaseStudyAutomaton_isWellFormed`, `resolvedCaseStudyAutomaton_isConflictFree`:
  adding `F(A : start)` in `q₃` preserves well-formedness and resolves the conflict.
- `conflictAnalysis_incomplete`: the static local-conflict check of Theorem 2 is not complete.
- `conflictFreeWitnessAutomaton_no_localConflict`,
  `conflictFreeWitnessAutomaton_isConflictFree`: non-degenerate intended-domain witness for
  Theorem 2.
-/

public section

namespace Papers.arxiv_2410_12585

section CaseStudyTypes

/-- Parties in the Section 6 case study (`main.tex:548-551`). -/
public inductive CaseParty : Type where
  /-- Party `A` (resource holder / transaction initiator). -/
  | partyA
  /-- Party `B` (resource requester). -/
  | partyB
  deriving DecidableEq

/-- Actions in the Section 6 case study (`main.tex:553`). -/
public inductive CaseAction : Type where
  /-- Obtaining the resource (`get`). -/
  | get
  /-- Releasing the resource (`release`). -/
  | release
  /-- Requesting the resource (`request`). -/
  | request
  /-- Starting a high-priority transaction (`start`). -/
  | start
  /-- Ending a high-priority transaction (`end`). -/
  | endTx
  deriving DecidableEq

/-- Clocks in the Section 6 case study: global clock `γ` and request timer `t`
(`main.tex:265, 553, 580, 593`). -/
public inductive CaseClock : Type where
  /-- Global clock `γ`. -/
  | global
  /-- Request clock `t`. -/
  | timer
  deriving DecidableEq

/-- States `q₁, …, q₅` of the Figure 1 automaton (`main.tex:575-588`). -/
public inductive CaseState : Type where
  /-- Initial state `q₁`: `A` does not hold the resource. -/
  | q1
  /-- State `q₂`: `A` holds the resource, no pending request. -/
  | q2
  /-- State `q₃`: `B` requested the resource; persistent `O_{t ≤ 15}(A:release)` active. -/
  | q3
  /-- State `q₄`: high-priority transaction active; ephemeral `F(A:release), F(B:request)`. -/
  | q4
  /-- State `q₅`: transaction ended; `A` still holds the resource. -/
  | q5
  deriving DecidableEq

/-- Partial clock reset `reset(t)` setting `timer` to `0` and leaving `global` unchanged
(`main.tex:593`). -/
@[expose]
public def resetTimer : ClockReset CaseClock ℝ
  | .global => none
  | .timer => some 0

/-- Persistent obligation `O_{t ≤ 15}(A : release)` in state `q₃` (`main.tex:580`). -/
@[expose]
public def releaseOblig : TimedNorm CaseParty CaseAction CaseClock ℝ :=
  .obligation .partyA .release (fun v ↦ v .timer ≤ 15)

/-- Ephemeral prohibition `F_{true}(A : release)` in state `q₄` (`main.tex:583`). -/
@[expose]
public def releaseProhib : TimedNorm CaseParty CaseAction CaseClock ℝ :=
  .prohibition .partyA .release (fun _ ↦ True)

/-- Ephemeral prohibition `F_{true}(B : request)` in state `q₄` (`main.tex:584`). -/
@[expose]
public def requestProhib : TimedNorm CaseParty CaseAction CaseClock ℝ :=
  .prohibition .partyB .request (fun _ ↦ True)

/-- Ephemeral prohibition `F_{true}(A : start)` added in `q₃` to resolve the conflict
(`main.tex:558`). -/
@[expose]
public def startProhib : TimedNorm CaseParty CaseAction CaseClock ℝ :=
  .prohibition .partyA .start (fun _ ↦ True)

/-- Transition relation of Figure 1 (`main.tex:590-599`). -/
public inductive CaseTrans :
    CaseState → CaseParty → ObservedAction CaseAction →
      ClockPredicate CaseClock ℝ → ClockReset CaseClock ℝ → CaseState → Prop where
  /-- `q₁ --[A : get]--> q₂`. -/
  | q1_get : CaseTrans .q1 .partyA (.performed .get) (fun _ ↦ True) idReset .q2
  /-- `q₂ --[A : release]--> q₁`. -/
  | q2_release : CaseTrans .q2 .partyA (.performed .release) (fun _ ↦ True) idReset .q1
  /-- `q₂ --[B : request ↦ reset(t)]--> q₃`. -/
  | q2_request : CaseTrans .q2 .partyB (.performed .request) (fun _ ↦ True) resetTimer .q3
  /-- `q₃ --[A : release]--> q₁`. -/
  | q3_release : CaseTrans .q3 .partyA (.performed .release) (fun _ ↦ True) idReset .q1
  /-- `q₃ --[A : start]--> q₄`. -/
  | q3_start : CaseTrans .q3 .partyA (.performed .start) (fun _ ↦ True) idReset .q4
  /-- `q₄ --[A : end]--> q₅`. -/
  | q4_end : CaseTrans .q4 .partyA (.performed .endTx) (fun _ ↦ True) idReset .q5
  /-- `q₅ --[A : start]--> q₄`. -/
  | q5_start : CaseTrans .q5 .partyA (.performed .start) (fun _ ↦ True) idReset .q4
  /-- `q₅ --[A : release]--> q₁`. -/
  | q5_release : CaseTrans .q5 .partyA (.performed .release) (fun _ ↦ True) idReset .q1

/-- The Section 6 Figure 1 timed contract automaton (`main.tex:564-610`). -/
@[expose]
public def caseStudyAutomaton :
    TimedContractAutomaton CaseState CaseParty CaseAction CaseClock ℝ where
  init := .q1
  globalClock := .global
  trans := CaseTrans
  pers
    | .q3 => {releaseOblig}
    | _ => ∅
  eph
    | .q4 => {releaseProhib, requestProhib}
    | _ => ∅

/-- Well-formedness helper shared by all automata using `CaseTrans` and `globalClock = .global`. -/
private theorem caseTrans_isWellFormed
    {M : TimedContractAutomaton CaseState CaseParty CaseAction CaseClock ℝ}
    (hgc : M.globalClock = .global) (htr : M.trans = CaseTrans) :
    M.IsWellFormed := by
  rw [TimedContractAutomaton.isWellFormed_iff,
    TimedContractAutomaton.isGlobalClockPreserving_iff,
    TimedContractAutomaton.isDeterministic_iff]
  constructor
  · intro q p ev τ ρ q' h
    rw [htr] at h
    rw [hgc, not_mem_resetDom_iff]
    cases h <;> rfl
  · intro q p ev τ₁ ρ₁ q₁ τ₂ ρ₂ q₂ h₁ h₂
    rw [htr] at h₁ h₂
    left
    cases h₁ <;> cases h₂ <;> exact ⟨rfl, rfl⟩

/-- Shared helper proving that no norm set contained in `{releaseOblig, F_τ(p:a)}` conflicts
when `(p, a) ≠ (partyA, release)`. -/
private theorem not_conflictAt_of_subset_releaseOblig_prohib
    {p₀ : CaseParty} {a₀ : CaseAction} {τ₀ : ClockPredicate CaseClock ℝ}
    (hne : p₀ ≠ .partyA ∨ a₀ ≠ .release)
    {N : Set (TimedNorm CaseParty CaseAction CaseClock ℝ)}
    (hsub : N ⊆ {releaseOblig, .prohibition p₀ a₀ τ₀})
    (v : ClockValuation CaseClock ℝ) : ¬ ConflictAt N v := by
  rw [conflictAt_iff]
  rintro (⟨p, a, τ, τ', ho, hf, _, _⟩ | ⟨p, a, τ, τ', hp, _, _, _⟩)
  · have ho' := hsub ho
    have hf' := hsub hf
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ho' hf'
    rcases ho' with hoEq | hoEq
    · rcases hf' with hfEq | hfEq
      · cases hfEq
      · cases hoEq
        cases hfEq
        exact hne.elim (fun h ↦ h rfl) (fun h ↦ h rfl)
    · cases hoEq
  · have hp' := hsub hp
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp'
    rcases hp' with hpEq | hpEq <;> cases hpEq

/-- Shared helper proving that for any `CaseTrans`-based automaton with `pers(q₃) = {releaseOblig}`
(and `pers = ∅` elsewhere) and `releaseProhib ∈ eph(q₄)`, the flattening state
`(q₄, eph(q₄), {releaseOblig})` is syntactically reachable in `M⁺` and has a local conflict. -/
private theorem q4_conflict_reachable_of_caseTrans
    {M : TimedContractAutomaton CaseState CaseParty CaseAction CaseClock ℝ}
    (hinit : M.init = .q1) (htr : M.trans = CaseTrans)
    (hpers : M.pers = fun q ↦ match q with | .q3 => {releaseOblig} | _ => ∅)
    (hrel : releaseProhib ∈ M.eph .q4)
    (s4 : FlatteningState M)
    (hs4q : s4.state = .q4) (hs4e : s4.ephemeral = M.eph .q4)
    (hs4p : s4.persistent = {releaseOblig}) :
    M.flattening.SyntacticallyReachable s4 ∧
      LocalConflict (s4.ephemeral ∪ s4.persistent) := by
  have hp1 : M.pers .q1 = ∅ := by rw [hpers]
  have hp2 : M.pers .q2 = ∅ := by rw [hpers]
  have hp3 : M.pers .q3 = {releaseOblig} := by rw [hpers]
  have hp4 : M.pers .q4 = ∅ := by rw [hpers]
  constructor
  · let s1 : FlatteningState M := M.initFlatteningState
    have hs1q : s1.state = .q1 := hinit
    have hs1p : s1.persistent = ∅ := by
      change M.pers M.init = ∅
      rw [hinit, hp1]
    have htr12 : M.trans s1.state .partyA (.performed .get) (fun _ ↦ True) idReset .q2 := by
      rw [hs1q, htr]; exact CaseTrans.q1_get
    have hP12 : (∅ : Set _) ∈ activeAbstract s1.persistent .partyA (.performed .get) := by
      rw [hs1p]; exact mem_activeAbstract_iff.2 ⟨Set.Subset.rfl, fun _ _ _ h _ ↦ h⟩
    have h12 := FlatteningTrans.explicit (s := s1) htr12 hP12
    set s2 : FlatteningState M :=
      ⟨.q2, M.eph .q2, ∅ ∪ M.pers .q2, Set.Subset.rfl,
        Set.union_subset ((subset_of_mem_activeAbstract hP12).trans s1.persistent_subset)
          (Set.subset_iUnion M.pers .q2)⟩
    have hs2p : s2.persistent = ∅ := by
      change ∅ ∪ M.pers .q2 = ∅
      rw [hp2, Set.empty_union]
    have htr23 : M.trans s2.state .partyB (.performed .request) (fun _ ↦ True) resetTimer .q3 := by
      change M.trans .q2 _ _ _ _ _
      rw [htr]; exact CaseTrans.q2_request
    have hP23 : (∅ : Set _) ∈ activeAbstract s2.persistent .partyB (.performed .request) := by
      rw [hs2p]; exact mem_activeAbstract_iff.2 ⟨Set.Subset.rfl, fun _ _ _ h _ ↦ h⟩
    have h23 := FlatteningTrans.explicit (s := s2) htr23 hP23
    set s3 : FlatteningState M :=
      ⟨.q3, M.eph .q3, ∅ ∪ M.pers .q3, Set.Subset.rfl,
        Set.union_subset ((subset_of_mem_activeAbstract hP23).trans s2.persistent_subset)
          (Set.subset_iUnion M.pers .q3)⟩
    have hs3p : s3.persistent = {releaseOblig} := by
      change ∅ ∪ M.pers .q3 = {releaseOblig}
      rw [hp3, Set.empty_union]
    have htr34 : M.trans s3.state .partyA (.performed .start) (fun _ ↦ True) idReset .q4 := by
      change M.trans .q3 _ _ _ _ _
      rw [htr]; exact CaseTrans.q3_start
    have hP34 : ({releaseOblig} : Set _) ∈
        activeAbstract s3.persistent .partyA (.performed .start) := by
      rw [hs3p]; exact mem_activeAbstract_iff.2 ⟨Set.Subset.rfl, fun _ _ _ h _ ↦ h⟩
    have h34 := FlatteningTrans.explicit (s := s3) htr34 hP34
    have heq4 :
        (⟨.q4, M.eph .q4, {releaseOblig} ∪ M.pers .q4, Set.Subset.rfl,
          Set.union_subset ((subset_of_mem_activeAbstract hP34).trans s3.persistent_subset)
            (Set.subset_iUnion M.pers .q4)⟩ : FlatteningState M) = s4 := by
      refine FlatteningState.ext hs4q.symm hs4e.symm ?_
      dsimp only
      rw [hp4, Set.union_empty, hs4p]
    rw [heq4] at h34
    have hr1 := M.flattening.syntacticallyReachable_init
    have hr2 := M.flattening.syntacticallyReachable_step hr1 h12
    have hr3 := M.flattening.syntacticallyReachable_step hr2 h23
    exact M.flattening.syntacticallyReachable_step hr3 h34
  · rw [localConflict_iff]
    refine ⟨fun _ ↦ 0, conflictAt_iff.2 (Or.inl ?_)⟩
    refine ⟨.partyA, .release, (fun v ↦ v .timer ≤ 15), (fun _ ↦ True), ?_, ?_, ?_, trivial⟩
    · rw [hs4p]
      exact Set.mem_union_right _ (Set.mem_singleton releaseOblig)
    · rw [hs4e]
      exact Set.mem_union_left _ hrel
    · norm_num

/-- Figure 1 (`caseStudyAutomaton`) is well-formed. -/
public theorem caseStudyAutomaton_isWellFormed : caseStudyAutomaton.IsWellFormed :=
  caseTrans_isWellFormed rfl rfl

/-- The flattening state `(q₄, {F(A:release), F(B:request)}, {O_{t ≤ 15}(A:release)}) ∈ Q⁺`
identified in Section 6 (`main.tex:555-556`). -/
@[expose]
public def caseStudyQ4ConflictState : FlatteningState caseStudyAutomaton where
  state := .q4
  ephemeral := caseStudyAutomaton.eph .q4
  persistent := {releaseOblig}
  ephemeral_subset := Set.Subset.rfl
  persistent_subset :=
    Set.singleton_subset_iff.2 (Set.mem_iUnion.2 ⟨.q3, Set.mem_singleton releaseOblig⟩)

/-- The flattening of Figure 1 has a syntactically reachable state `caseStudyQ4ConflictState`
with a local conflict (`main.tex:555-556`). -/
public theorem caseStudyAutomaton_q4_localConflict :
    caseStudyAutomaton.flattening.SyntacticallyReachable caseStudyQ4ConflictState ∧
      LocalConflict (caseStudyQ4ConflictState.ephemeral ∪ caseStudyQ4ConflictState.persistent) :=
  q4_conflict_reachable_of_caseTrans rfl rfl rfl (Set.mem_insert releaseProhib _)
    caseStudyQ4ConflictState rfl rfl rfl

/-- Concrete timed trace `[(A:get, 1), (B:request, 2), (A:start, 5)]` leading Figure 1 into a
conflicting configuration at `q₄` with `t = 3 ≤ 15`. -/
@[expose]
public def caseStudyConflictTrace : TimedTrace CaseParty CaseAction ℝ where
  events :=
    [⟨.partyA, .performed .get, 1⟩,
     ⟨.partyB, .performed .request, 2⟩,
     ⟨.partyA, .performed .start, 5⟩]
  nonneg := by
    intro e he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl <;> norm_num
  mono := by
    simp only [List.map_cons, List.map_nil, List.pairwise_cons, List.mem_cons,
      List.not_mem_nil, or_false, List.Pairwise.nil, and_true, forall_eq_or_imp, forall_eq]
    norm_num

/-- Figure 1 (`caseStudyAutomaton`) is not conflict-free: `caseStudyConflictTrace` reaches
`(q₄, [γ ↦ 5, t ↦ 3], {O_{t ≤ 15}(A:release)}, {F(A:release), F(B:request)})`, where both
`O_{t ≤ 15}(A:release)` and `F(A:release)` are active. -/
public theorem caseStudyAutomaton_not_isConflictFree : ¬ caseStudyAutomaton.IsConflictFree := by
  rw [TimedContractAutomaton.isConflictFree_iff]
  intro hcf
  have hgc : caseStudyAutomaton.globalClock = .global := rfl
  let v1 : ClockValuation CaseClock ℝ := fun _ ↦ 1
  let v2 : ClockValuation CaseClock ℝ
    | .global => 2
    | .timer => 0
  let v3 : ClockValuation CaseClock ℝ
    | .global => 5
    | .timer => 3
  -- Step 1: (q1, v0, ∅, ∅) ==[A:get, 1]==> (q2, v1, ∅, ∅)
  have hstep1 : caseStudyAutomaton.Step caseStudyAutomaton.initConfig
      ⟨.partyA, .performed .get, 1⟩ (.running ⟨.q2, v1, ∅, ∅⟩) := by
    have hnorm := TimedContractAutomaton.NormStep.satisfied (M := caseStudyAutomaton)
      (q := .q1) (v := fun _ ↦ 0) (Pset := ∅) (Eset := ∅)
      (e := ⟨.partyA, .performed .get, 1⟩) (by simp)
    rw [active_empty] at hnorm
    have htemp := TimedContractAutomaton.TempStep.explicit (M := caseStudyAutomaton)
      (q := .q1) (v := fun _ ↦ 0) (Pset := ∅) (Eset := ∅)
      (e := ⟨.partyA, .performed .get, 1⟩) CaseTrans.q1_get trivial
    have hv1 : override (shift (fun _ : CaseClock ↦ (0 : ℝ)) (1 - 0)) idReset = v1 := by
      rw [override_idReset]
      funext c
      rw [shift_apply]
      norm_num [v1]
    have htemp' : caseStudyAutomaton.TempStep ⟨.q1, fun _ ↦ 0, ∅, ∅⟩
        ⟨.partyA, .performed .get, 1⟩ ⟨.q2, v1, ∅, ∅⟩ := by
      dsimp only at htemp
      have hpers : caseStudyAutomaton.pers .q2 = ∅ := rfl
      have heph : caseStudyAutomaton.eph .q2 = ∅ := rfl
      rw [hv1, hpers, heph, Set.empty_union] at htemp
      exact htemp
    exact TimedContractAutomaton.Step.running hnorm htemp'
  -- Step 2: (q2, v1, ∅, ∅) ==[B:request, 2]==> (q3, v2, {releaseOblig}, ∅)
  have hstep2 : caseStudyAutomaton.Step (.running ⟨.q2, v1, ∅, ∅⟩)
      ⟨.partyB, .performed .request, 2⟩ (.running ⟨.q3, v2, {releaseOblig}, ∅⟩) := by
    have hnorm := TimedContractAutomaton.NormStep.satisfied (M := caseStudyAutomaton)
      (q := .q2) (v := v1) (Pset := ∅) (Eset := ∅)
      (e := ⟨.partyB, .performed .request, 2⟩) (by simp)
    rw [active_empty] at hnorm
    have htemp := TimedContractAutomaton.TempStep.explicit (M := caseStudyAutomaton)
      (q := .q2) (v := v1) (Pset := ∅) (Eset := ∅)
      (e := ⟨.partyB, .performed .request, 2⟩) CaseTrans.q2_request trivial
    have hv2 : override (shift v1 (2 - v1 .global)) resetTimer = v2 := by
      funext c
      cases c with
      | global =>
          rw [override_of_not_mem_resetDom (not_mem_resetDom_iff.2 rfl), shift_apply]
          norm_num [v1, v2]
      | timer =>
          exact override_of_eq_some (ρ := resetTimer) (c := .timer) (t := 0) rfl
    have htemp' : caseStudyAutomaton.TempStep ⟨.q2, v1, ∅, ∅⟩
        ⟨.partyB, .performed .request, 2⟩ ⟨.q3, v2, {releaseOblig}, ∅⟩ := by
      dsimp only at htemp
      have hpers : caseStudyAutomaton.pers .q3 = {releaseOblig} := rfl
      have heph : caseStudyAutomaton.eph .q3 = ∅ := rfl
      rw [hgc, hv2, hpers, heph, Set.empty_union] at htemp
      exact htemp
    exact TimedContractAutomaton.Step.running hnorm htemp'
  -- Step 3: (q3, v2, {releaseOblig}, ∅) ==[A:start, 5]==> (q4, v3, {releaseOblig}, eph q4)
  have hstep3 : caseStudyAutomaton.Step (.running ⟨.q3, v2, {releaseOblig}, ∅⟩)
      ⟨.partyA, .performed .start, 5⟩
      (.running ⟨.q4, v3, {releaseOblig}, {releaseProhib, requestProhib}⟩) := by
    have hvShift3 : shift v2 (5 - v2 .global) = v3 := by
      funext c
      rw [shift_apply]
      cases c <;> norm_num [v2, v3]
    have hnvio3 : ¬ ∃ n ∈ ({releaseOblig} : Set _) ∪ ∅,
        vio n .partyA (.performed .start) (shift v2 (5 - v2 .global)) := by
      rw [hvShift3]
      rintro ⟨n, hn, hvio⟩
      simp only [Set.union_empty, Set.mem_singleton_iff] at hn
      subst hn
      rw [releaseOblig, vio_obligation_iff] at hvio
      have hnot := not_of_exceeds hvio
      have hle : v3 .timer ≤ 15 := by norm_num [v3]
      exact hnot hle
    have hact3 : active {releaseOblig} .partyA (.performed .start) v3 = {releaseOblig} := by
      ext n
      rw [mem_active_iff]
      simp only [Set.mem_singleton_iff, and_iff_left_iff_imp]
      rintro rfl hsat
      rw [releaseOblig, sat_obligation_iff] at hsat
      cases hsat.2.1
    have hnorm := TimedContractAutomaton.NormStep.satisfied (M := caseStudyAutomaton)
      (q := .q3) (v := v2) (Pset := {releaseOblig}) (Eset := ∅)
      (e := ⟨.partyA, .performed .start, 5⟩) hnvio3
    have hnorm' : caseStudyAutomaton.NormStep ⟨.q3, v2, {releaseOblig}, ∅⟩
        ⟨.partyA, .performed .start, 5⟩ (.running ⟨.q3, v2, {releaseOblig}, ∅⟩) := by
      dsimp only at hnorm
      rw [hgc, hvShift3, hact3, active_empty] at hnorm
      exact hnorm
    have htemp := TimedContractAutomaton.TempStep.explicit (M := caseStudyAutomaton)
      (q := .q3) (v := v2) (Pset := {releaseOblig}) (Eset := ∅)
      (e := ⟨.partyA, .performed .start, 5⟩) CaseTrans.q3_start trivial
    have htemp' : caseStudyAutomaton.TempStep ⟨.q3, v2, {releaseOblig}, ∅⟩
        ⟨.partyA, .performed .start, 5⟩
        ⟨.q4, v3, {releaseOblig}, {releaseProhib, requestProhib}⟩ := by
      dsimp only at htemp
      have hpers : caseStudyAutomaton.pers .q4 = ∅ := rfl
      have heph : caseStudyAutomaton.eph .q4 = {releaseProhib, requestProhib} := rfl
      rw [hgc, hvShift3, override_idReset, hpers, heph, Set.union_empty] at htemp
      exact htemp
    exact TimedContractAutomaton.Step.running hnorm' htemp'
  -- Assemble the 3-step execution and derive the conflict at q4
  have hreach : caseStudyAutomaton.Reaches caseStudyConflictTrace
      (.running ⟨.q4, v3, {releaseOblig}, {releaseProhib, requestProhib}⟩) := by
    rw [TimedContractAutomaton.reaches_iff]
    exact Cslib.LTS.MTr.stepL hstep1 (Cslib.LTS.MTr.stepL hstep2 (Cslib.LTS.MTr.stepL hstep3 .refl))
  have hnc := hcf caseStudyConflictTrace _ hreach
  apply hnc
  rw [conflictAt_iff]
  left
  refine ⟨.partyA, .release, (fun v ↦ v .timer ≤ 15), (fun _ ↦ True), ?_, ?_, ?_, trivial⟩
  · exact Set.mem_union_left _ (Set.mem_singleton releaseOblig)
  · exact Set.mem_union_right _ (Set.mem_insert releaseProhib _)
  · norm_num [v3]

end CaseStudyTypes

section ResolvedCaseStudyAndIncompleteness

/-- The resolved Section 6 automaton obtained by adding ephemeral prohibition `F(A : start)`
in state `q₃` (`main.tex:558`). -/
@[expose]
public def resolvedCaseStudyAutomaton :
    TimedContractAutomaton CaseState CaseParty CaseAction CaseClock ℝ where
  init := .q1
  globalClock := .global
  trans := CaseTrans
  pers
    | .q3 => {releaseOblig}
    | _ => ∅
  eph
    | .q3 => {startProhib}
    | .q4 => {releaseProhib, requestProhib}
    | _ => ∅

/-- `resolvedCaseStudyAutomaton` is well-formed. -/
public theorem resolvedCaseStudyAutomaton_isWellFormed :
    resolvedCaseStudyAutomaton.IsWellFormed :=
  caseTrans_isWellFormed rfl rfl

/-- Adding `F(A : start)` in state `q₃` resolves the conflict (`main.tex:558`):
`resolvedCaseStudyAutomaton` is conflict-free. -/
public theorem resolvedCaseStudyAutomaton_isConflictFree :
    resolvedCaseStudyAutomaton.IsConflictFree := by
  let inv : Config CaseState CaseParty CaseAction CaseClock ℝ → Prop := fun cfg ↦
    match cfg with
    | .violated => True
    | .running r =>
        (r.state = .q1 ∨ r.state = .q2 ∨ (r.state = .q3 ∧ startProhib ∈ r.ephNorms)) ∧
        r.persNorms ⊆ {releaseOblig} ∧ r.ephNorms ⊆ {startProhib}
  have htrInv : resolvedCaseStudyAutomaton.configLTS.TrInv inv := by
    intro cfg₁ e cfg₂ hstep h₁
    rcases e with ⟨ep, eact, et⟩
    cases hstep with
    | violated _ => trivial
    | running hnorm htemp =>
        cases hnorm with
        | satisfied hnvio =>
            rcases h₁ with ⟨hstate, hPsub, hEsub⟩
            cases htemp with
            | explicit htr _ =>
                cases htr with
                | q1_get =>
                    refine ⟨Or.inr (Or.inl rfl), ?_, Set.empty_subset _⟩
                    rw [show resolvedCaseStudyAutomaton.pers .q2 = ∅ from rfl, Set.union_empty]
                    exact (active_subset _ _ _ _).trans hPsub
                | q2_release =>
                    refine ⟨Or.inl rfl, ?_, Set.empty_subset _⟩
                    rw [show resolvedCaseStudyAutomaton.pers .q1 = ∅ from rfl, Set.union_empty]
                    exact (active_subset _ _ _ _).trans hPsub
                | q2_request =>
                    refine ⟨Or.inr (Or.inr ⟨rfl, Set.mem_singleton _⟩), ?_, Set.Subset.rfl⟩
                    exact Set.union_subset ((active_subset _ _ _ _).trans hPsub) Set.Subset.rfl
                | q3_release =>
                    refine ⟨Or.inl rfl, ?_, Set.empty_subset _⟩
                    rw [show resolvedCaseStudyAutomaton.pers .q1 = ∅ from rfl, Set.union_empty]
                    exact (active_subset _ _ _ _).trans hPsub
                | q3_start =>
                    rcases hstate with h | h | ⟨_, hstart⟩
                    · cases h
                    · cases h
                    · exfalso
                      apply hnvio
                      refine ⟨startProhib, Set.mem_union_right _ hstart, ?_⟩
                      rw [startProhib, vio_prohibition_iff]
                      exact ⟨rfl, rfl, trivial⟩
                | q4_end =>
                    rcases hstate with h | h | ⟨h, _⟩ <;> cases h
                | q5_start =>
                    rcases hstate with h | h | ⟨h, _⟩ <;> cases h
                | q5_release =>
                    rcases hstate with h | h | ⟨h, _⟩ <;> cases h
            | implicit _ =>
                refine ⟨?_, (active_subset _ _ _ _).trans hPsub,
                  (active_subset _ _ _ _).trans hEsub⟩
                rcases hstate with h | h | ⟨h, hs⟩
                · exact Or.inl h
                · exact Or.inr (Or.inl h)
                · refine Or.inr (Or.inr ⟨h, mem_active_iff.2 ⟨hs, fun hsat ↦ ?_⟩⟩)
                  rw [startProhib, sat_prohibition_iff] at hsat
                  exact not_of_exceeds hsat trivial
  have hmInv := Cslib.LTS.mtrInv_of_trInv htrInv
  rw [TimedContractAutomaton.isConflictFree_iff]
  intro ts c hreach
  have hc := hmInv resolvedCaseStudyAutomaton.initConfig ts.events (.running c)
    (TimedContractAutomaton.reaches_iff.1 hreach)
    ⟨Or.inl rfl, Set.empty_subset _, Set.empty_subset _⟩
  rcases hc with ⟨_, hPsub, hEsub⟩
  have hsub : c.persNorms ∪ c.ephNorms ⊆ {releaseOblig, startProhib} :=
    Set.union_subset
      (hPsub.trans (Set.singleton_subset_iff.2 (Set.mem_insert _ _)))
      (hEsub.trans (Set.singleton_subset_iff.2 (Set.mem_insert_of_mem _ (Set.mem_singleton _))))
  exact not_conflictAt_of_subset_releaseOblig_prohib (Or.inr (by decide)) hsub c.val

/-- Even though `resolvedCaseStudyAutomaton` is conflict-free, its ephemeral flattening `M⁺`
still contains a syntactically reachable state at `q₄` with a local conflict (`main.tex:539`). -/
public theorem resolvedCaseStudyAutomaton_flattening_has_localConflict :
    ∃ s : FlatteningState resolvedCaseStudyAutomaton,
      resolvedCaseStudyAutomaton.flattening.SyntacticallyReachable s ∧
      LocalConflict (s.ephemeral ∪ s.persistent) := by
  let s4 : FlatteningState resolvedCaseStudyAutomaton :=
    ⟨.q4, resolvedCaseStudyAutomaton.eph .q4, {releaseOblig}, Set.Subset.rfl,
      Set.singleton_subset_iff.2 (Set.mem_iUnion.2 ⟨.q3, Set.mem_singleton releaseOblig⟩)⟩
  exact ⟨s4, q4_conflict_reachable_of_caseTrans rfl rfl rfl
    (Set.mem_insert releaseProhib ({requestProhib} : Set _)) s4 rfl rfl rfl⟩

/-- **Incompleteness of Theorem 2 (`main.tex:242, 539`)**: there exists a well-formed timed
contract automaton over `ℝ` that is conflict-free even though its ephemeral flattening has a
syntactically reachable state with a local conflict. -/
public theorem conflictAnalysis_incomplete :
    ∃ M : TimedContractAutomaton CaseState CaseParty CaseAction CaseClock ℝ,
      M.IsWellFormed ∧ M.IsConflictFree ∧
        ∃ s : FlatteningState M,
          M.flattening.SyntacticallyReachable s ∧ LocalConflict (s.ephemeral ∪ s.persistent) :=
  ⟨resolvedCaseStudyAutomaton,
    resolvedCaseStudyAutomaton_isWellFormed,
    resolvedCaseStudyAutomaton_isConflictFree,
    resolvedCaseStudyAutomaton_flattening_has_localConflict⟩

end ResolvedCaseStudyAndIncompleteness

section NonVacuityWitness

/-- Non-degenerate well-formed 5-state timed contract automaton over `ℝ` with clock reset
`t := 0`, persistent obligation `O_{t ≤ 15}(A:release)` in `q₃`, and non-conflicting ephemeral
prohibition `F_{true}(B:request)` in `q₄`. -/
@[expose]
public def conflictFreeWitnessAutomaton :
    TimedContractAutomaton CaseState CaseParty CaseAction CaseClock ℝ where
  init := .q1
  globalClock := .global
  trans := CaseTrans
  pers
    | .q3 => {releaseOblig}
    | _ => ∅
  eph
    | .q4 => {requestProhib}
    | _ => ∅

/-- `conflictFreeWitnessAutomaton` is well-formed. -/
public theorem conflictFreeWitnessAutomaton_isWellFormed :
    conflictFreeWitnessAutomaton.IsWellFormed :=
  caseTrans_isWellFormed rfl rfl

/-- No state in the flattening `Q⁺` of `conflictFreeWitnessAutomaton` has a local conflict
(joint non-vacuity witness for the hypotheses of Theorem 2). -/
public theorem conflictFreeWitnessAutomaton_no_localConflict :
    ∀ s : FlatteningState conflictFreeWitnessAutomaton,
      ¬ LocalConflict (s.ephemeral ∪ s.persistent) := by
  intro s
  have hPsub : s.persistent ⊆ {releaseOblig} := by
    intro n hn
    rcases Set.mem_iUnion.1 (s.persistent_subset hn) with ⟨q, hq⟩
    cases q with
    | q3 => exact hq
    | q1 | q2 | q4 | q5 => exact False.elim hq
  have hEsub : s.ephemeral ⊆ {requestProhib} := by
    intro n hn
    have hq := s.ephemeral_subset hn
    cases hs : s.state with
    | q4 => rw [hs] at hq; exact hq
    | q1 | q2 | q3 | q5 => rw [hs] at hq; exact False.elim hq
  have hsub : s.ephemeral ∪ s.persistent ⊆ {releaseOblig, requestProhib} :=
    Set.union_subset
      (hEsub.trans (Set.singleton_subset_iff.2 (Set.mem_insert_of_mem _ (Set.mem_singleton _))))
      (hPsub.trans (Set.singleton_subset_iff.2 (Set.mem_insert _ _)))
  rw [localConflict_iff]
  rintro ⟨v, hc⟩
  exact not_conflictAt_of_subset_releaseOblig_prohib (Or.inl (by decide)) hsub v hc

/-- `conflictFreeWitnessAutomaton` is conflict-free, derived directly via Theorem 2
(`isConflictFree_of_no_localConflict`). -/
public theorem conflictFreeWitnessAutomaton_isConflictFree :
    conflictFreeWitnessAutomaton.IsConflictFree :=
  conflictFreeWitnessAutomaton.isConflictFree_of_no_localConflict
    conflictFreeWitnessAutomaton_no_localConflict

end NonVacuityWitness

end Papers.arxiv_2410_12585
