module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: William Schultz, Ian Dardik, Stavros
   Tripakis, "Formal Verification of a Distributed Dynamic Reconfiguration Protocol",
   arXiv:2109.11987, https://arxiv.org/abs/2109.11987, DOI:
   https://doi.org/10.1145/3497775.3503688. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2109_11987.ConfigActions
public import Papers.arxiv_2109_11987.LogActions

import Mathlib.Data.Fintype.Fin

/-!
# Inductive Invariance and Safety Theorems for *MongoRaftReconfig*

Main verification theorems of William Schultz, Ian Dardik, and Stavros Tripakis, *"Formal
Verification of a Distributed Dynamic Reconfiguration Protocol"* (`arXiv:2109.11987`, DOI
`10.1145/3497775.3503688`):

## Main results

* `Papers.arxiv_2109_11987.indE1_is_inductive_invariant`: Self-inductiveness of the `E₁`
  election/configuration block (Section 4.3), yielding `spec_implies_electionSafety`.
* `Papers.arxiv_2109_11987.mrrInd_next`: Consecution half of Lemma 1 (`eq:ind:consecution`).
* `Papers.arxiv_2109_11987.mrrInd_is_inductive_invariant`: **Lemma 1**
  (`lemma:ind-is-inductive-inv`, combining initiation `eq:ind:initiation` and consecution
  `eq:ind:consecution`).
* `Papers.arxiv_2109_11987.mrrInd_trInv`, `mrrInd_mtrInv`, `mrrInd_always`: Integration with
  `Cslib.LTS.TrInv`, `Cslib.LTS.MTrInv`, and `Cslib.ωSequence`.
* `Papers.arxiv_2109_11987.mrrInd_implies_leaderCompleteness`: **Lemma 2**
  (`lemma:ind-implies-lc`).
* `Papers.arxiv_2109_11987.commits_are_log_entries`: Auxiliary lemma from Section 5.2 / Figure 5.
* `Papers.arxiv_2109_11987.mrrInd_implies_stateMachineSafety`: **Lemma 3**
  (`lemma:ind-implies-sms`, Figure 5).
* `Papers.arxiv_2109_11987.spec_implies_leaderCompleteness`: **Theorem 1**
  (`thm:spec-implies-lc`).
* `Papers.arxiv_2109_11987.spec_implies_stateMachineSafety`: **Theorem 2**
  (`thm:spec-implies-sms`).
* `Papers.arxiv_2109_11987.nonvacuity_execution_witness`: Unconditional non-degenerate 4-server
  witness execution exercising all eight protocol actions, dynamic reconfiguration, commitment,
  higher-term leader election, and divergent-entry rollback.
-/

public section

namespace Papers.arxiv_2109_11987

section InductiveInvariance

variable {Server : Type*} [DecidableEq Server]

/-- Consecution for the self-inductive `E₁` block across all eight actions of `MRRNext`
(Section 4.3). -/
theorem indE1_next {st st' : State Server} (hE1 : IndE1 st) (hnext : MRRNext st st') :
    IndE1 st' := by
  obtain ⟨a, ha⟩ := mrrNext_iff.mp hnext
  cases a with
  | clientRequest s =>
    obtain ⟨_, hst'⟩ := clientRequest_iff.mp (actionStep_clientRequest.mp ha)
    exact indE1_of_nonlog_eq hE1
      (by rw [hst']) (by rw [hst']) (by rw [hst']) (by rw [hst']) (by rw [hst'])
  | getEntries s t =>
    obtain ⟨_, _, _, _, _, hst'⟩ := getEntries_iff.mp (actionStep_getEntries.mp ha)
    exact indE1_of_nonlog_eq hE1
      (by rw [hst']) (by rw [hst']) (by rw [hst']) (by rw [hst']) (by rw [hst'])
  | rollbackEntries s t =>
    obtain ⟨_, _, _, _, hst'⟩ := rollbackEntries_iff.mp (actionStep_rollbackEntries.mp ha)
    exact indE1_of_nonlog_eq hE1
      (by rw [hst']) (by rw [hst']) (by rw [hst']) (by rw [hst']) (by rw [hst'])
  | commitEntry s Q ind =>
    obtain ⟨_, _, _, _, hst'⟩ := commitEntry_iff.mp (actionStep_commitEntry.mp ha)
    exact indE1_of_nonlog_eq hE1
      (by rw [hst']) (by rw [hst']) (by rw [hst']) (by rw [hst']) (by rw [hst'])
  | sendConfig s t => exact indE1_sendConfig hE1 (actionStep_sendConfig.mp ha)
  | reconfig s newConfig => exact indE1_reconfig hE1 (actionStep_reconfig.mp ha)
  | becomeLeader s Q => exact indE1_becomeLeader hE1 (actionStep_becomeLeader.mp ha)
  | updateTerms s t => exact indE1_updateTerms hE1 (actionStep_updateTerms.mp ha)

/-- Section 4.3: The six-conjunct group `E₁` is itself an inductive invariant of
*MongoRaftReconfig*. -/
theorem indE1_is_inductive_invariant :
    (∀ st : State Server, MRRInit st → IndE1 st) ∧
    (∀ st st' : State Server, IndE1 st → MRRNext st st' → IndE1 st') :=
  ⟨fun _ h ↦ indE1_init h, fun _ _ hE1 hnext ↦ indE1_next hE1 hnext⟩

/-- `IndE1` holds at every state along any behavior satisfying `MRRSpec`. -/
theorem indE1_always {ss : Cslib.ωSequence (State Server)} (hspec : MRRSpec ss) :
    Always IndE1 ss := by
  obtain ⟨hinit, hstep⟩ := mrrSpec_iff.mp hspec
  rw [always_iff]
  intro i
  induction i with
  | zero => exact indE1_init hinit
  | succ k ih =>
    rcases mrrNextOrStutter_iff.mp (hstep k) with hnext | heq
    · exact indE1_next ih hnext
    · exact heq ▸ ih

/-- Corollary of Section 4.3: `MRRSpec ⇒ □ ElectionSafety`. -/
theorem spec_implies_electionSafety {ss : Cslib.ωSequence (State Server)} (hspec : MRRSpec ss) :
    Always ElectionSafety ss := by
  rw [always_iff]
  intro i
  exact (always_iff.mp (indE1_always hspec) i).election_safety

/-- **Lemma 1b (`eq:ind:consecution`)**: Every protocol step in `MRRNext` preserves `MRRInd`. -/
theorem mrrInd_next {st st' : State Server} (hInd : MRRInd st) (hnext : MRRNext st st') :
    MRRInd st' := by
  obtain ⟨a, ha⟩ := mrrNext_iff.mp hnext
  cases a with
  | clientRequest s => exact mrrInd_clientRequest hInd (actionStep_clientRequest.mp ha)
  | getEntries s t => exact mrrInd_getEntries hInd (actionStep_getEntries.mp ha)
  | rollbackEntries s t => exact mrrInd_rollbackEntries hInd (actionStep_rollbackEntries.mp ha)
  | commitEntry s Q ind => exact mrrInd_commitEntry hInd (actionStep_commitEntry.mp ha)
  | sendConfig s t => exact mrrInd_sendConfig hInd (actionStep_sendConfig.mp ha)
  | reconfig s newConfig => exact mrrInd_reconfig hInd (actionStep_reconfig.mp ha)
  | becomeLeader s Q => exact mrrInd_becomeLeader hInd (actionStep_becomeLeader.mp ha)
  | updateTerms s t => exact mrrInd_updateTerms hInd (actionStep_updateTerms.mp ha)

/-- Every step of `[MRRNext]_vars` (including stuttering) preserves `MRRInd`. -/
theorem mrrInd_nextOrStutter {st st' : State Server} (hInd : MRRInd st)
    (hstep : MRRNextOrStutter st st') : MRRInd st' := by
  rcases mrrNextOrStutter_iff.mp hstep with hnext | heq
  · exact mrrInd_next hInd hnext
  · exact heq ▸ hInd

/-- **Lemma 1 (`lemma:ind-is-inductive-inv`)**: `MRRInd` is an inductive invariant of
*MongoRaftReconfig*, satisfying both initiation (`eq:ind:initiation`) and consecution
(`eq:ind:consecution`). -/
theorem mrrInd_is_inductive_invariant :
    (∀ st : State Server, MRRInit st → MRRInd st) ∧
    (∀ st st' : State Server, MRRInd st → MRRNext st st' → MRRInd st') :=
  ⟨fun _ h ↦ mrrInd_init h, fun _ _ hInd hnext ↦ mrrInd_next hInd hnext⟩

/-- `MRRInd` is a single-step `Cslib.LTS.TrInv` invariant of `mrrLTS`. -/
theorem mrrInd_trInv : (mrrLTS (Server := Server)).TrInv MRRInd := by
  intro st μ st' htr hInd
  cases μ with
  | none =>
    have heq : st' = st := mrrLTS_tr_none.mp htr
    exact heq ▸ hInd
  | some a =>
    have ha : ActionStep a st st' := mrrLTS_tr_some.mp htr
    exact mrrInd_next hInd (mrrNext_iff.mpr ⟨a, ha⟩)

/-- `MRRInd` is a multi-step `Cslib.LTS.MTrInv` invariant of `mrrLTS`. -/
theorem mrrInd_mtrInv : (mrrLTS (Server := Server)).MTrInv MRRInd :=
  Cslib.LTS.mtrInv_of_trInv mrrInd_trInv

/-- `MRRInd` holds at every step of any behavior satisfying `MRRSpec`. -/
theorem mrrInd_always {ss : Cslib.ωSequence (State Server)} (hspec : MRRSpec ss) :
    Always MRRInd ss := by
  obtain ⟨hinit, μs, hω⟩ := mrrSpec_iff_omegaExecution.mp hspec
  rw [always_iff]
  intro i
  exact mrrInd_mtrInv (ss 0) (μs.extract 0 i) (ss i) (hω.extract_mTr (Nat.zero_le i))
    (mrrInd_init hinit)

end InductiveInvariance

section SafetyProofs

variable {Server : Type*}

/-- **Lemma 2 (`lemma:ind-implies-lc`)**: `MRRInd ⇒ LeaderCompleteness`. -/
theorem mrrInd_implies_leaderCompleteness {st : State Server} (hInd : MRRInd st) :
    LeaderCompleteness st :=
  hInd.leader_completeness

/-- Auxiliary lemma `CommitsAreLogEntries` (Section 5.2 and Figure 5): under `MRRInd` on a finite
nonempty server set, every committed entry is present in at least one server's log. -/
theorem commits_are_log_entries [Finite Server] [Nonempty Server]
    {st : State Server} (hInd : MRRInd st) :
    ∀ c ∈ st.committed, ∃ s : Server, InLog st c.index c.entryTerm s := by
  intro c hc
  have hne : ∀ s : Server, (st.config s).Nonempty := configsNonEmpty_iff.mp hInd.configs_non_empty
  obtain ⟨smax, hsmax⟩ := activeConfigSet_nonempty hne
  have hQ : st.config smax ∈ Quorums (st.config smax) := self_mem_quorums (hne smax)
  obtain ⟨n, _, hin⟩ :=
    activeConfigsOverlapWithCommittedEntry_iff.mp
      hInd.active_configs_overlap_with_committed_entry c hc smax hsmax (st.config smax) hQ
  exact ⟨n, hin⟩

/-- **Lemma 3 (`lemma:ind-implies-sms`, Figure 5)**: `MRRInd ⇒ StateMachineSafety` on any finite
nonempty server set. -/
theorem mrrInd_implies_stateMachineSafety [Finite Server] [Nonempty Server]
    {st : State Server} (hInd : MRRInd st) : StateMachineSafety st := by
  rw [stateMachineSafety_iff]
  intro c₁ hc₁ c₂ hc₂ hidx
  have hmatch := committedTermMatchesEntry_iff.mp hInd.committed_term_matches_entry
  have hlat :=
    logsLaterThanCommittedMustHaveCommitted_iff.mp
      hInd.logs_later_than_committed_must_have_committed
  have hm₁ : c₁.entryTerm = c₁.commitTerm := hmatch c₁ hc₁
  have hm₂ : c₂.entryTerm = c₂.commitTerm := hmatch c₂ hc₂
  by_cases hteq : c₁.commitTerm = c₂.commitTerm
  · exact CommittedEntry.ext hidx (hm₁.trans (hteq.trans hm₂.symm)) hteq
  · rcases lt_or_gt_of_ne hteq with hlt | hgt
    · obtain ⟨s₂, hs₂⟩ := commits_are_log_entries hInd c₂ hc₂
      have hmem₂ : c₂.entryTerm ∈ st.log s₂ := inLog_mem_log hs₂
      have hs₂_has_c₁ : InLog st c₁.index c₁.entryTerm s₂ :=
        hlat s₂ c₁ hc₁ ⟨c₂.entryTerm, hmem₂, by omega⟩
      rw [hidx] at hs₂_has_c₁
      have heq_entry : c₁.entryTerm = c₂.entryTerm := inLog_term_unique hs₂_has_c₁ hs₂
      exact False.elim (hteq (hm₁.symm.trans (heq_entry.trans hm₂)))
    · obtain ⟨s₁, hs₁⟩ := commits_are_log_entries hInd c₁ hc₁
      have hmem₁ : c₁.entryTerm ∈ st.log s₁ := inLog_mem_log hs₁
      have hs₁_has_c₂ : InLog st c₂.index c₂.entryTerm s₁ :=
        hlat s₁ c₂ hc₂ ⟨c₁.entryTerm, hmem₁, by omega⟩
      rw [← hidx] at hs₁_has_c₂
      have heq_entry : c₂.entryTerm = c₁.entryTerm := inLog_term_unique hs₁_has_c₂ hs₁
      exact False.elim (hteq (hm₁.symm.trans (heq_entry.symm.trans hm₂)))

/-- **Theorem 1 (`thm:spec-implies-lc`)**: `MRRSpec ⇒ □ LeaderCompleteness`. Every behavior of
*MongoRaftReconfig* always satisfies *Leader Completeness*. -/
theorem spec_implies_leaderCompleteness [DecidableEq Server]
    {ss : Cslib.ωSequence (State Server)} (hspec : MRRSpec ss) :
    Always LeaderCompleteness ss := by
  rw [always_iff]
  intro i
  exact mrrInd_implies_leaderCompleteness (always_iff.mp (mrrInd_always hspec) i)

/-- **Theorem 2 (`thm:spec-implies-sms`)**: `MRRSpec ⇒ □ StateMachineSafety`. Every behavior of
*MongoRaftReconfig* over a finite server set always satisfies *State Machine Safety*. -/
theorem spec_implies_stateMachineSafety [DecidableEq Server] [Finite Server]
    {ss : Cslib.ωSequence (State Server)} (hspec : MRRSpec ss) :
    Always StateMachineSafety ss := by
  have _ : Nonempty Server := nonempty_of_mrrInit (mrrSpec_iff.mp hspec).1
  rw [always_iff]
  intro i
  exact mrrInd_implies_stateMachineSafety (always_iff.mp (mrrInd_always hspec) i)

/-- Reachable-state formulation of Theorem 1 via `Cslib.LTS.CanReach`. -/
theorem reachable_leaderCompleteness [DecidableEq Server] {st₀ st : State Server}
    (hinit : MRRInit st₀) (hreach : (mrrLTS (Server := Server)).CanReach st₀ st) :
    LeaderCompleteness st := by
  obtain ⟨μs, hmtr⟩ := hreach
  exact mrrInd_implies_leaderCompleteness (mrrInd_mtrInv st₀ μs st hmtr (mrrInd_init hinit))

/-- Reachable-state formulation of Theorem 2 via `Cslib.LTS.CanReach`. -/
theorem reachable_stateMachineSafety [DecidableEq Server] [Finite Server] {st₀ st : State Server}
    (hinit : MRRInit st₀) (hreach : (mrrLTS (Server := Server)).CanReach st₀ st) :
    StateMachineSafety st := by
  have _ : Nonempty Server := nonempty_of_mrrInit hinit
  obtain ⟨μs, hmtr⟩ := hreach
  exact mrrInd_implies_stateMachineSafety (mrrInd_mtrInv st₀ μs st hmtr (mrrInd_init hinit))

end SafetyProofs

section NonVacuityWitness

/-! ### Non-Degenerate Intended-Domain Execution Witness

We construct a concrete 4-server execution (`Server = Fin 4`) that starts from a 3-node initial
configuration `{0, 1, 2}`, elects server `0` in term 1, appends and commits an entry `(1, 1)`,
propagates the configuration, dynamically reconfigures to the 4-node cluster `{0, 1, 2, 3}`,
appends an uncommitted entry on server `0`, elects server `1` in term 2 over quorum `{1, 2, 3}`,
appends a new term-2 entry on server `1`, updates server `0`'s term, and rolls back server `0`'s
divergent uncommitted entry — exercising all eight actions of `MRRNext` and demonstrating
non-vacuous application of both `LeaderCompleteness` and `StateMachineSafety`.
-/

private def cfg3 : Finset (Fin 4) := {0, 1, 2}
private def cfg4 : Finset (Fin 4) := {0, 1, 2, 3}
private def q01 : Finset (Fin 4) := {0, 1}
private def q123 : Finset (Fin 4) := {1, 2, 3}

private lemma cfg3_quorum_q01 : q01 ∈ Quorums cfg3 := by
  rw [mem_quorums_iff]
  decide

private lemma cfg4_quorum_q123 : q123 ∈ Quorums cfg4 := by
  rw [mem_quorums_iff]
  decide

private lemma mem_q01_iff {t : Fin 4} : t ∈ q01 ↔ t = 0 ∨ t = 1 := by
  simp only [q01, Finset.mem_insert, Finset.mem_singleton]

private lemma mem_q123_iff {v : Fin 4} : v ∈ q123 ↔ v = 1 ∨ v = 2 ∨ v = 3 := by
  simp only [q123, Finset.mem_insert, Finset.mem_singleton]

private lemma cfg3_cfg4_overlap : QuorumsOverlap cfg3 cfg4 := by
  rw [quorumsOverlap_iff]
  intro Q₁ hQ₁ Q₂ hQ₂
  have h1 := mem_quorums_iff.mp hQ₁
  have h2 := mem_quorums_iff.mp hQ₂
  have hcard3 : cfg3.card = 3 := by decide
  have hcard4 : cfg4.card = 4 := by decide
  have hunion : Q₁ ∪ Q₂ ⊆ cfg4 := by
    refine Finset.union_subset ?_ h2.1
    exact Finset.Subset.trans h1.1 (by decide)
  have hle : (Q₁ ∪ Q₂).card ≤ cfg4.card := Finset.card_le_card hunion
  have hadd : (Q₁ ∪ Q₂).card + (Q₁ ∩ Q₂).card = Q₁.card + Q₂.card :=
    Finset.card_union_add_card_inter Q₁ Q₂
  have hpos : 0 < (Q₁ ∩ Q₂).card := by omega
  obtain ⟨n, hn⟩ := Finset.card_pos.mp hpos
  exact ⟨n, Finset.mem_inter.mp hn⟩

private def wSt0 : State (Fin 4) where
  log := fun _ ↦ []
  committed := ∅
  currentTerm := fun _ ↦ 0
  state := fun _ ↦ .secondary
  config := fun _ ↦ cfg3
  configVersion := fun _ ↦ 1
  configTerm := fun _ ↦ 0

private def wSt1 : State (Fin 4) :=
  { wSt0 with
    currentTerm := fun v ↦ if v ∈ q01 then 1 else 0
    state := fun v ↦ if v = 0 then .primary else if v ∈ q01 then .secondary else .secondary
    configTerm := Function.update wSt0.configTerm 0 1 }

private def wSt2 : State (Fin 4) :=
  { wSt1 with log := Function.update wSt1.log 0 [1] }

private def wSt3 : State (Fin 4) :=
  { wSt2 with log := Function.update wSt2.log 1 [1] }

private def wSt4 : State (Fin 4) :=
  { wSt3 with committed := insert ⟨1, 1, 1⟩ ∅ }

private def wSt5 : State (Fin 4) :=
  { wSt4 with
    config := Function.update wSt4.config 1 cfg3
    configVersion := Function.update wSt4.configVersion 1 1
    configTerm := Function.update wSt4.configTerm 1 1 }

private def wSt6 : State (Fin 4) :=
  { wSt5 with
    config := Function.update wSt5.config 0 cfg4
    configVersion := Function.update wSt5.configVersion 0 2
    configTerm := Function.update wSt5.configTerm 0 1 }

private def wSt7 : State (Fin 4) :=
  { wSt6 with
    config := Function.update wSt6.config 1 cfg4
    configVersion := Function.update wSt6.configVersion 1 2
    configTerm := Function.update wSt6.configTerm 1 1 }

private def wSt8 : State (Fin 4) :=
  { wSt7 with log := Function.update wSt7.log 0 [1, 1] }

private def wSt9 : State (Fin 4) :=
  { wSt8 with
    currentTerm := fun v ↦ if v ∈ q123 then 2 else wSt8.currentTerm v
    state := fun v ↦ if v = 1 then .primary else if v ∈ q123 then .secondary else wSt8.state v
    configTerm := Function.update wSt8.configTerm 1 2 }

private def wSt10 : State (Fin 4) :=
  { wSt9 with log := Function.update wSt9.log 1 [1, 2] }

private def wSt11 : State (Fin 4) :=
  { wSt10 with
    currentTerm := Function.update wSt10.currentTerm 0 2
    state := Function.update wSt10.state 0 .secondary }

private def wSt12 : State (Fin 4) :=
  { wSt11 with log := Function.update wSt11.log 0 [1] }

private def witnessFn : ℕ → State (Fin 4)
  | 0 => wSt0
  | 1 => wSt1
  | 2 => wSt2
  | 3 => wSt3
  | 4 => wSt4
  | 5 => wSt5
  | 6 => wSt6
  | 7 => wSt7
  | 8 => wSt8
  | 9 => wSt9
  | 10 => wSt10
  | 11 => wSt11
  | _ => wSt12

private def witnessSeq : Cslib.ωSequence (State (Fin 4)) :=
  ⟨witnessFn⟩

private lemma witness_step_0 : BecomeLeader (0 : Fin 4) q01 wSt0 wSt1 := by
  rw [becomeLeader_iff]
  refine ⟨by decide, cfg3_quorum_q01, ?_, ?_, ?_, rfl⟩
  · intro v _
    exact Nat.zero_lt_one
  · intro v _
    exact newerOrEqualConfig_iff.mpr (Or.inr ⟨rfl, le_rfl⟩)
  · intro v _
    exact logUpToDate_refl []

private lemma witness_step_1 : ClientRequest (0 : Fin 4) wSt1 wSt2 := by
  rw [clientRequest_iff]
  exact ⟨rfl, rfl⟩

private lemma witness_step_2 : GetEntries (1 : Fin 4) 0 wSt2 wSt3 := by
  rw [getEntries_iff]
  refine ⟨rfl, by decide, ?_, ⟨1, rfl, rfl⟩⟩
  intro h
  cases h

private lemma witness_step_3 : CommitEntry (0 : Fin 4) q01 1 wSt3 wSt4 := by
  rw [commitEntry_iff]
  refine ⟨rfl, cfg3_quorum_q01, inLog_iff.mpr ⟨Nat.zero_lt_one, rfl⟩, ?_, rfl⟩
  intro t ht
  rcases mem_q01_iff.mp ht with rfl | rfl
  · exact ⟨inLog_iff.mpr ⟨Nat.zero_lt_one, rfl⟩, rfl⟩
  · exact ⟨inLog_iff.mpr ⟨Nat.zero_lt_one, rfl⟩, rfl⟩

private lemma witness_step_4 : SendConfig (0 : Fin 4) 1 wSt4 wSt5 := by
  rw [sendConfig_iff]
  refine ⟨rfl, newerConfig_iff.mpr (Or.inl Nat.zero_lt_one), rfl⟩

private lemma witness_step_5 : Reconfig (0 : Fin 4) cfg4 wSt5 wSt6 := by
  rw [reconfig_iff]
  refine ⟨rfl, by decide, cfg3_cfg4_overlap, ?_, ?_, ?_, rfl⟩
  · rw [configQuorumCheck_iff]
    refine ⟨q01, cfg3_quorum_q01, fun t ht ↦ ?_⟩
    rcases mem_q01_iff.mp ht with rfl | rfl <;> exact ⟨rfl, rfl⟩
  · rw [termQuorumCheck_iff]
    refine ⟨q01, cfg3_quorum_q01, fun t ht ↦ ?_⟩
    rcases mem_q01_iff.mp ht with rfl | rfl <;> rfl
  · rw [oplogCommitment_iff]
    intro c hc
    have heq : c = ⟨1, 1, 1⟩ := by
      rcases Set.mem_insert_iff.mp hc with rfl | hfalse
      · rfl
      · cases hfalse
    subst heq
    refine ⟨q01, cfg3_quorum_q01, fun t ht ↦ ?_⟩
    rcases mem_q01_iff.mp ht with rfl | rfl
    · exact inLog_iff.mpr ⟨Nat.zero_lt_one, rfl⟩
    · exact inLog_iff.mpr ⟨Nat.zero_lt_one, rfl⟩

private lemma witness_step_6 : SendConfig (0 : Fin 4) 1 wSt6 wSt7 := by
  rw [sendConfig_iff]
  refine ⟨rfl, newerConfig_iff.mpr (Or.inr ⟨rfl, Nat.lt_succ_self 1⟩), rfl⟩

private lemma witness_step_7 : ClientRequest (0 : Fin 4) wSt7 wSt8 := by
  rw [clientRequest_iff]
  exact ⟨rfl, rfl⟩

private lemma witness_step_8 : BecomeLeader (1 : Fin 4) q123 wSt8 wSt9 := by
  rw [becomeLeader_iff]
  refine ⟨by decide, cfg4_quorum_q123, ?_, ?_, ?_, rfl⟩
  · intro v hv
    rcases mem_q123_iff.mp hv with rfl | rfl | rfl <;> decide
  · intro v hv
    rcases mem_q123_iff.mp hv with rfl | rfl | rfl
    · exact newerOrEqualConfig_iff.mpr (Or.inr ⟨rfl, le_rfl⟩)
    · exact newerOrEqualConfig_iff.mpr (Or.inl Nat.zero_lt_one)
    · exact newerOrEqualConfig_iff.mpr (Or.inl Nat.zero_lt_one)
  · intro v hv
    rcases mem_q123_iff.mp hv with rfl | rfl | rfl
    · exact logUpToDate_refl _
    · exact logUpToDate_iff.mpr (Or.inl (by
        change lastTerm [] < lastTerm [1]
        have h1 : lastTerm [1] = 1 := lastTerm_eq_getElem (by decide)
        rw [h1, lastTerm_nil]; exact Nat.zero_lt_one))
    · exact logUpToDate_iff.mpr (Or.inl (by
        change lastTerm [] < lastTerm [1]
        have h1 : lastTerm [1] = 1 := lastTerm_eq_getElem (by decide)
        rw [h1, lastTerm_nil]; exact Nat.zero_lt_one))

private lemma witness_step_9 : ClientRequest (1 : Fin 4) wSt9 wSt10 := by
  rw [clientRequest_iff]
  exact ⟨rfl, rfl⟩

private lemma witness_step_10 : UpdateTerms (1 : Fin 4) 0 wSt10 wSt11 := by
  rw [updateTerms_iff]
  exact ⟨Nat.lt_succ_self 1, rfl⟩

private lemma witness_step_11 : RollbackEntries (0 : Fin 4) 1 wSt11 wSt12 := by
  rw [rollbackEntries_iff]
  have hlt0 : lastTerm [1, 1] = 1 := lastTerm_eq_getElem (by decide)
  have hlt1 : lastTerm [1, 2] = 2 := lastTerm_eq_getElem (by decide)
  refine ⟨rfl, by decide, ?_, ?_, rfl⟩
  · change lastTerm [1, 1] < lastTerm [1, 2]
    rw [hlt0, hlt1]
    exact Nat.lt_succ_self 1
  · intro h
    have h2 : ([1, 2] : List ℕ)[1]? = some (lastTerm [1, 1]) := h.2
    rw [hlt0] at h2
    have hneq : some 2 = some 1 := h2
    cases hneq

/-- Unconditional non-degenerate witness showing that `MRRSpec`, `MRRInd`, `LeaderCompleteness`,
and `StateMachineSafety` are jointly inhabited on a 4-server dynamic reconfiguration trace that
exercises all eight protocol actions, commits an entry in term 1, reconfigures from 3 to 4
servers, elects a new primary in term 2, and rolls back a divergent entry. -/
theorem nonvacuity_execution_witness :
    ∃ ss : Cslib.ωSequence (State (Fin 4)),
      MRRSpec ss ∧
      Always MRRInd ss ∧
      Always LeaderCompleteness ss ∧
      Always StateMachineSafety ss ∧
      (ss 12).config 0 = ({0, 1, 2, 3} : Finset (Fin 4)) ∧
      (ss 12).state 1 = .primary ∧
      (ss 12).currentTerm 1 = 2 ∧
      (⟨1, 1, 1⟩ : CommittedEntry) ∈ (ss 12).committed ∧
      InLog (ss 12) 1 1 1 := by
  have hspec : MRRSpec witnessSeq := by
    rw [mrrSpec_iff]
    refine ⟨?_, ?_⟩
    · rw [mrrInit_iff]
      exact ⟨cfg3, by decide, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    · intro i
      rw [mrrNextOrStutter_iff]
      match i with
      | 0 => exact Or.inl (mrrNext_iff.mpr ⟨.becomeLeader 0 q01,
          actionStep_becomeLeader.mpr witness_step_0⟩)
      | 1 => exact Or.inl (mrrNext_iff.mpr ⟨.clientRequest 0,
          actionStep_clientRequest.mpr witness_step_1⟩)
      | 2 => exact Or.inl (mrrNext_iff.mpr ⟨.getEntries 1 0,
          actionStep_getEntries.mpr witness_step_2⟩)
      | 3 => exact Or.inl (mrrNext_iff.mpr ⟨.commitEntry 0 q01 1,
          actionStep_commitEntry.mpr witness_step_3⟩)
      | 4 => exact Or.inl (mrrNext_iff.mpr ⟨.sendConfig 0 1,
          actionStep_sendConfig.mpr witness_step_4⟩)
      | 5 => exact Or.inl (mrrNext_iff.mpr ⟨.reconfig 0 cfg4,
          actionStep_reconfig.mpr witness_step_5⟩)
      | 6 => exact Or.inl (mrrNext_iff.mpr ⟨.sendConfig 0 1,
          actionStep_sendConfig.mpr witness_step_6⟩)
      | 7 => exact Or.inl (mrrNext_iff.mpr ⟨.clientRequest 0,
          actionStep_clientRequest.mpr witness_step_7⟩)
      | 8 => exact Or.inl (mrrNext_iff.mpr ⟨.becomeLeader 1 q123,
          actionStep_becomeLeader.mpr witness_step_8⟩)
      | 9 => exact Or.inl (mrrNext_iff.mpr ⟨.clientRequest 1,
          actionStep_clientRequest.mpr witness_step_9⟩)
      | 10 => exact Or.inl (mrrNext_iff.mpr ⟨.updateTerms 1 0,
          actionStep_updateTerms.mpr witness_step_10⟩)
      | 11 => exact Or.inl (mrrNext_iff.mpr ⟨.rollbackEntries 0 1,
          actionStep_rollbackEntries.mpr witness_step_11⟩)
      | n + 12 => exact Or.inr (show witnessFn (n + 13) = witnessFn (n + 12) from rfl)
  have hlc := spec_implies_leaderCompleteness hspec
  have hcomm : (⟨1, 1, 1⟩ : CommittedEntry) ∈ (witnessSeq 12).committed := Set.mem_insert _ _
  refine ⟨witnessSeq, hspec, mrrInd_always hspec, hlc, spec_implies_stateMachineSafety hspec,
    rfl, rfl, rfl, hcomm, ?_⟩
  exact leaderCompleteness_iff.mp (always_iff.mp hlc 12) 1 ⟨1, 1, 1⟩ hcomm rfl (by decide)

end NonVacuityWitness

end Papers.arxiv_2109_11987
