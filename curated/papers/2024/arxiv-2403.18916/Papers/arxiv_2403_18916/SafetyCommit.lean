module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Parth Bora, Pham Duc Minh, Tim A. C.
   Willemse, "Modelling the Raft Distributed Consensus Protocol in mCRL2", arXiv:2403.18916,
   https://arxiv.org/abs/2403.18916, DOI: https://doi.org/10.4204/EPTCS.399.4. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2403_18916.SafetyCoreStep

import Mathlib.Data.Finset.Card

/-!
# Raft Layer-2 Commit Invariant and Multi-Step Reachability

This module defines the stratified Layer-2 invariant `CommitInv`, proves its single-step
preservation (`commitInv_step`) using `leader_completeness_of_coreInv`, and lifts
`CoreInv ∧ CommitInv` to multi-step executions (`fullInv_mTr`, `fullInv_reachable`).

## Main definitions

- `CommitBound`, `CommitInv`: Layer-2 invariant certifying every server's `commitIndex` and
  every in-flight `AppendEntriesRequest`'s `leaderCommit`.

## Main results

- `commitInv_init`, `commitInv_step`: inductive preservation of `CommitInv`.
- `fullInv_mTr`, `fullInv_reachable`: reachability preservation of `CoreInv ∧ CommitInv`.
-/

public section

namespace Papers.arxiv_2403_18916

open Cslib

/-- Any positive commit index `ci` on a log at term at most `tUpper` is certified by a
quorum-replicated leader prefix of some term `t₁ ≤ tUpper`. -/
@[expose] def CommitBound (n : ℕ) (h : ProofHistory) (tUpper ci : ℕ) (log : LogType) : Prop :=
  0 < ci → ∃ t₁ k, t₁ ≤ tUpper ∧ IsQuorumReplicated n h t₁ k ∧ ci ≤ k ∧
    HasPrefix log (h.leaderLog t₁) ci

private theorem commitBound_of_histExtends {n : ℕ} {h₁ h₂ : ProofHistory}
    {tUpper ci : ℕ} {log : LogType} (hc : CommitBound n h₁ tUpper ci log)
    (hext : HistExtends h₁ h₂) : CommitBound n h₂ tUpper ci log := by
  intro hpos
  obtain ⟨t₁, k, hleT, hq, hleK, hp⟩ := hc hpos
  rcases hext.2.2.2.2.2.1 t₁ with ⟨sfx, hsfx⟩
  exact ⟨t₁, k, hleT, isQuorumReplicated_of_histExtends hq hext, hleK,
    by rw [← hsfx]; exact hasPrefix_append_right hp⟩

/-- Layer-2 inductive invariant certifying every node's `commitIndex` and every in-flight
`AppendEntriesRequest`'s `leaderCommit`. -/
structure CommitInv (cfg : RaftConfig) (s : GlobalState) (h : ProofHistory) : Prop where
  /-- Every server's `commitIndex` is certified by a quorum-replicated leader prefix. -/
  node_commit : ∀ i < cfg.numberOfServers,
    CommitBound cfg.numberOfServers h (s.nodes i).currentTerm (s.nodes i).commitIndex
      (s.nodes i).log
  /-- Every `AppendEntriesRequest`'s `leaderCommit` is certified in its leader's log. -/
  ae_commit : ∀ msg ∈ s.network, ∀ t prevIdx prevTerm entries leaderCommit,
    msg.rpc = .appendEntriesRequest t prevIdx prevTerm entries leaderCommit →
    CommitBound cfg.numberOfServers h t leaderCommit (h.leaderLog t)
  /-- Pending replies in `replyToBeSent` are never `AppendEntriesRequest` messages. -/
  reply_not_ae : ∀ i < cfg.numberOfServers, ∀ msg,
    (s.nodes i).replyToBeSent = some msg →
    ∀ t prevIdx prevTerm entries leaderCommit,
      msg.rpc ≠ .appendEntriesRequest t prevIdx prevTerm entries leaderCommit

/-- `CommitInv` holds at `initState cfg` with `initHistory`. -/
theorem commitInv_init (cfg : RaftConfig) :
    CommitInv cfg (initState cfg) initHistory where
  node_commit _ _ hpos := by simp at hpos
  ae_commit _ hm := by simp at hm
  reply_not_ae _ _ _ hr := by simp at hr

/-- Every `RaftStep` transition preserves `CommitInv` given `CoreInv` and `HistExtends`. -/
theorem commitInv_step {cfg : RaftConfig} {s s' : GlobalState} {a : Action}
    {h h' : ProofHistory} (inv : CoreInv cfg s h) (cinv : CommitInv cfg s h)
    (hext : HistExtends h h') (hstep : RaftStep cfg s a s') :
    CommitInv cfg s' h' := by
  have hcb_ext : ∀ {tU ci log}, CommitBound cfg.numberOfServers h tU ci log →
      CommitBound cfg.numberOfServers h' tU ci log :=
    fun hc => commitBound_of_histExtends hc hext
  have hae_of_mem : ∀ {msg}, msg ∈ s.network → ∀ t prevIdx prevTerm entries leaderCommit,
      msg.rpc = .appendEntriesRequest t prevIdx prevTerm entries leaderCommit →
      CommitBound cfg.numberOfServers h' t leaderCommit (h'.leaderLog t) := by
    intro msg hm t pi pt es lc hrpc hpos
    obtain ⟨t₁, k, hleT, hq, hleK, hp⟩ := cinv.ae_commit msg hm t pi pt es lc hrpc hpos
    rcases hext.2.2.2.2.2.1 t with ⟨sfx, hsfx⟩
    rcases hext.2.2.2.2.2.1 t₁ with ⟨sfx₁, hsfx₁⟩
    refine ⟨t₁, k, hleT, isQuorumReplicated_of_histExtends hq hext, hleK, ?_⟩
    rw [← hsfx, ← hsfx₁]
    exact hasPrefix_append_right (hasPrefix_symm (hasPrefix_append_right (hasPrefix_symm hp)))
  cases hstep with
  | @timeout u hu _ _ _ =>
    refine ⟨fun i hi => ?_, fun m hm => hae_of_mem hm, fun i hi m hrep => ?_⟩
    · by_cases hEq : i = u
      · subst hEq; simp only [Function.update_self]
        intro hpos
        obtain ⟨t₁, k, hleT, hq, hleK, hp⟩ := hcb_ext (cinv.node_commit i hu) hpos
        exact ⟨t₁, k, by omega, hq, hleK, hp⟩
      · simp only [Function.update_of_ne hEq]; exact hcb_ext (cinv.node_commit i hi)
    · by_cases hEq : i = u
      · subst hEq; simp at hrep
      · exact cinv.reply_not_ae i hi m (by simpa [Function.update_of_ne hEq] using hrep)
  | @sendReply u msg hu _ hrep _ =>
    refine ⟨fun i hi => ?_, fun m hm t pi pt es lc hrpc => ?_, fun i hi m hrm => ?_⟩
    · by_cases hEq : i = u
      · subst hEq; simpa using hcb_ext (cinv.node_commit i hu)
      · simpa [Function.update_of_ne hEq] using hcb_ext (cinv.node_commit i hi)
    · rw [Finset.mem_insert] at hm
      rcases hm with rfl | hm
      · exact (cinv.reply_not_ae u hu m hrep t pi pt es lc hrpc).elim
      · exact hae_of_mem hm t pi pt es lc hrpc
    · by_cases hEq : i = u
      · subst hEq; simp at hrm
      · exact cinv.reply_not_ae i hi m (by simpa [Function.update_of_ne hEq] using hrm)
  | @sendRequestVoteSet _ _ _ _ _ =>
    refine ⟨fun i hi => hcb_ext (cinv.node_commit i hi), fun m hm t pi pt es lc hrpc => ?_,
      cinv.reply_not_ae⟩
    rw [Finset.mem_union] at hm
    rcases hm with hm | hm
    · exact hae_of_mem hm t pi pt es lc hrpc
    · rw [mem_createRequestVoteSet_iff] at hm
      rcases hm with ⟨_, _, _, _, rfl⟩; simp at hrpc
  | @clientCommand u hu _ _ _ =>
    refine ⟨fun i hi => ?_, fun m hm => hae_of_mem hm, fun i hi m hrep => ?_⟩
    · by_cases hEq : i = u
      · subst hEq; simp only [Function.update_self]
        intro hpos
        obtain ⟨t₁, k, hleT, hq, hleK, hp⟩ := hcb_ext (cinv.node_commit i hu) hpos
        exact ⟨t₁, k, hleT, hq, hleK,
          hasPrefix_symm (hasPrefix_append_right (hasPrefix_symm hp))⟩
      · simp only [Function.update_of_ne hEq]; exact hcb_ext (cinv.node_commit i hi)
    · by_cases hEq : i = u
      · subst hEq; exact cinv.reply_not_ae i hu m (by simpa using hrep)
      · exact cinv.reply_not_ae i hi m (by simpa [Function.update_of_ne hEq] using hrep)
  | @sendAppendEntriesSet u hu hlead _ _ =>
    refine ⟨fun i hi => hcb_ext (cinv.node_commit i hi), fun m hm t pi pt es lc hrpc => ?_,
      cinv.reply_not_ae⟩
    rw [Finset.mem_union] at hm
    rcases hm with hm | hm
    · exact hae_of_mem hm t pi pt es lc hrpc
    · rw [mem_createAppendEntriesSet_iff] at hm
      rcases hm with ⟨r, _, _, rfl⟩
      rw [createAppendEntriesMsg_eq] at hrpc; cases hrpc
      intro hpos
      have hciPos : 0 < (s.nodes u).commitIndex := by omega
      obtain ⟨t₁, k, hleT, hq, hleK, hp⟩ := hcb_ext (cinv.node_commit u hu) hciPos
      obtain ⟨_, hlogEq, _, _, _⟩ := inv.leader_eq u hu hlead
      rcases hext.2.2.2.2.2.1 (s.nodes u).currentTerm with ⟨sfx, hsfx⟩
      have hleMin : min (min (s.nodes u).log.length ((s.nodes u).nextIndex r))
          (s.nodes u).commitIndex ≤ (s.nodes u).commitIndex := Nat.min_le_right _ _
      refine ⟨t₁, k, hleT, hq, le_trans hleMin hleK, ?_⟩
      rw [← hsfx, ← hlogEq]
      exact hasPrefix_mono hleMin (hasPrefix_symm (hasPrefix_append_right (hasPrefix_symm hp)))
  | @advanceCommitIndex u hu hlead _ hok =>
    rw [isAdvanceCommitIndexOk_iff] at hok
    refine ⟨fun i hi => ?_, fun m hm => hae_of_mem hm, fun i hi m hrep => ?_⟩
    · by_cases hEq : i = u
      · subst hEq; simp only [Function.update_self]
        intro hpos
        obtain ⟨hel, hlogEq, _, hmi0, hmiAck⟩ := inv.leader_eq i hu hlead
        let nextCI := findMaxAgreeIndex cfg.numberOfServers (s.nodes i).log.length
          (s.nodes i).matchIndex
        have hagree := majority_le_findNoOfServersAgree_findMaxAgreeIndex hpos
        rw [findNoOfServersAgree_eq] at hagree
        have hnotMem : i ∉ (Finset.range cfg.numberOfServers).filter
            (fun j => nextCI ≤ (s.nodes i).matchIndex j) := by
          simp only [Finset.mem_filter, hmi0]; omega
        have hsub : insert i ((Finset.range cfg.numberOfServers).filter
            (fun j => nextCI ≤ (s.nodes i).matchIndex j)) ⊆
            (Finset.range cfg.numberOfServers).filter
              (fun v => nextCI ≤ h.ackedInTerm (s.nodes i).currentTerm v) := by
          intro v hv; rw [Finset.mem_insert] at hv
          simp only [Finset.mem_filter, Finset.mem_range] at hv ⊢
          rcases hv with rfl | ⟨hvR, hvM⟩
          · refine ⟨hu, ?_⟩
            rw [(inv.leaderLog_prop _).2.2.2.2 v hel, ← hlogEq]; exact hok.2.1
          · exact ⟨hvR, le_trans hvM (hmiAck v hvR)⟩
        have hcard : majority cfg.numberOfServers ≤
            ((Finset.range cfg.numberOfServers).filter
              (fun v => nextCI ≤ h.ackedInTerm (s.nodes i).currentTerm v)).card := by
          have h1 : (insert i ((Finset.range cfg.numberOfServers).filter
              (fun j => nextCI ≤ (s.nodes i).matchIndex j))).card =
              1 + ((Finset.range cfg.numberOfServers).filter
                (fun j => nextCI ≤ (s.nodes i).matchIndex j)).card := by
            rw [Finset.card_insert_of_notMem hnotMem]; omega
          exact le_trans hagree (h1 ▸ Finset.card_le_card hsub)
        have hq : IsQuorumReplicated cfg.numberOfServers h (s.nodes i).currentTerm nextCI :=
          ⟨by rw [hel]; simp, hpos, hlogEq ▸ hok.2.1, hlogEq ▸ hok.2.2, hcard⟩
        rcases hext.2.2.2.2.2.1 (s.nodes i).currentTerm with ⟨sfx, hsfx⟩
        refine ⟨(s.nodes i).currentTerm, nextCI, le_rfl,
          isQuorumReplicated_of_histExtends hq hext, le_rfl, ?_⟩
        rw [← hsfx, ← hlogEq]
        exact hasPrefix_append_right (hasPrefix_refl hok.2.1)
      · simp only [Function.update_of_ne hEq]; exact hcb_ext (cinv.node_commit i hi)
    · by_cases hEq : i = u
      · subst hEq; exact cinv.reply_not_ae i hu m (by simpa using hrep)
      · exact cinv.reply_not_ae i hi m (by simpa [Function.update_of_ne hEq] using hrep)
  | @receiveStale _ _ _ _ _ _ _ _ =>
    exact ⟨fun i hi => hcb_ext (cinv.node_commit i hi),
      fun m hm => hae_of_mem (Finset.mem_of_mem_erase hm), cinv.reply_not_ae⟩
  | @receiveRequestVoteHigher u msg t endIdx endTerm hu _ _ _ _ _ hgt =>
    have hnodeEq := handleRequestVoteHigher_eq u (s.nodes u) msg.senderID t endIdx endTerm
    refine ⟨fun i hi => ?_, fun m hm => hae_of_mem (Finset.mem_of_mem_erase hm),
      fun i hi m hrep => ?_⟩
    · by_cases hEq : i = u
      · subst hEq; simp only [Function.update_self, hnodeEq]
        intro hpos
        obtain ⟨t₁, k, hleT, hq, hleK, hp⟩ := hcb_ext (cinv.node_commit i hu) hpos
        exact ⟨t₁, k, by omega, hq, hleK, hp⟩
      · simp only [Function.update_of_ne hEq]; exact hcb_ext (cinv.node_commit i hi)
    · by_cases hEq : i = u
      · subst hEq; simp only [Function.update_self, hnodeEq] at hrep; cases hrep
        intro _ _ _ _ _; simp
      · exact cinv.reply_not_ae i hi m (by simpa [Function.update_of_ne hEq] using hrep)
  | @receiveRequestVoteSame u msg t endIdx endTerm hu _ _ _ _ _ _ =>
    have hnodeEq := handleRequestVoteSame_eq u (s.nodes u) msg.senderID t endIdx endTerm
    refine ⟨fun i hi => ?_, fun m hm => hae_of_mem (Finset.mem_of_mem_erase hm),
      fun i hi m hrep => ?_⟩
    · by_cases hEq : i = u
      · subst hEq; simpa [hnodeEq] using hcb_ext (cinv.node_commit i hu)
      · simpa [Function.update_of_ne hEq] using hcb_ext (cinv.node_commit i hi)
    · by_cases hEq : i = u
      · subst hEq; simp only [Function.update_self, hnodeEq] at hrep; cases hrep
        intro _ _ _ _ _; simp
      · exact cinv.reply_not_ae i hi m (by simpa [Function.update_of_ne hEq] using hrep)
  | @receiveRequestVoteResponse u msg t granted hu _ _ _ _ _ _ =>
    have hnodeEq := handleRequestVoteResponse_eq cfg (s.nodes u) msg.senderID t granted
    refine ⟨fun i hi => ?_, fun m hm => hae_of_mem (Finset.mem_of_mem_erase hm),
      fun i hi m hrep => ?_⟩
    · by_cases hEq : i = u
      · subst hEq; simp only [Function.update_self, hnodeEq]
        split_ifs with hlt _ _
        · intro hpos; dsimp only at hpos ⊢
          obtain ⟨t₁, k, hleT, hq, hleK, hp⟩ := hcb_ext (cinv.node_commit i hu) hpos
          exact ⟨t₁, k, by omega, hq, hleK, hp⟩
        · exact hcb_ext (cinv.node_commit i hu)
        · exact hcb_ext (cinv.node_commit i hu)
        · exact hcb_ext (cinv.node_commit i hu)
      · simp only [Function.update_of_ne hEq]; exact hcb_ext (cinv.node_commit i hi)
    · by_cases hEq : i = u
      · subst hEq; simp only [Function.update_self, hnodeEq] at hrep
        split_ifs at hrep <;> exact cinv.reply_not_ae i hu m hrep
      · exact cinv.reply_not_ae i hi m (by simpa [Function.update_of_ne hEq] using hrep)
  | @receiveAppendEntriesRequest u msg t prevIdx prevTerm leaderCommit entries hu _ _
      hmem _ hrpc hge =>
    have hnodeEq := handleAppendEntriesRequest_eq u (s.nodes u) msg.senderID t prevIdx prevTerm
      entries leaderCommit
    obtain ⟨_, _, _, _, hbody⟩ := inv.net_valid msg hmem
    rw [hrpc] at hbody
    rcases hbody with ⟨_, hel, hlen, hpt, hent, _⟩
    refine ⟨fun i hi => ?_, fun m hm => hae_of_mem (Finset.mem_of_mem_erase hm),
      fun i hi m hrep => ?_⟩
    · by_cases hEq : i = u
      · subst hEq; simp only [Function.update_self, hnodeEq]
        by_cases hok : logOK (s.nodes i).log prevIdx prevTerm = true
        · simp only [hok, ↓reduceIte]
          obtain ⟨hlogMono, hlogMatch, hlogUpper⟩ := inv.node_log_prop i hu
          obtain ⟨_, hleadMono, hleadMatch, hleadUpper, _⟩ := inv.leaderLog_prop t
          have hrp := reconcileLog_props hlogMono hlogMatch (logUpperTerm_mono hlogUpper hge)
            hleadMono hleadMatch hleadUpper hlen hpt hent hok
          intro hpos
          by_cases hmax : min leaderCommit (prevIdx + entries.length) ≤ (s.nodes i).commitIndex
          · rw [max_eq_left hmax] at hpos ⊢
            obtain ⟨t₁, k, hleT, hq, hleK, hp⟩ := cinv.node_commit i hu hpos
            have hleadPref : HasPrefix (h.leaderLog t) (h.leaderLog t₁)
                (s.nodes i).commitIndex := by
              by_cases heqT : t₁ = t
              · subst heqT; exact hasPrefix_refl (le_trans hleK hq.2.2.1)
              · exact hasPrefix_mono hleK
                  (leader_completeness_of_coreInv inv hq t (by omega) (by rw [hel]; simp))
            have hnewPref := hrp.2.2.2.2 (h.leaderLog t₁) (s.nodes i).commitIndex hp hleadPref
            rcases hext.2.2.2.2.2.1 t₁ with ⟨sfx₁, hsfx₁⟩
            exact ⟨t₁, k, le_trans hleT hge, isQuorumReplicated_of_histExtends hq hext, hleK,
              by rw [← hsfx₁]; exact hasPrefix_append_right hnewPref⟩
          · have hltM : (s.nodes i).commitIndex < min leaderCommit (prevIdx + entries.length) := by
              omega
            rw [max_eq_right (le_of_lt hltM)] at hpos ⊢
            have hlcPos : 0 < leaderCommit := by omega
            obtain ⟨t₁, k, hleT, hq, hleK, hpLead⟩ :=
              cinv.ae_commit msg hmem t prevIdx prevTerm entries leaderCommit hrpc hlcPos
            have hminLe1 : min leaderCommit (prevIdx + entries.length) ≤ leaderCommit :=
              Nat.min_le_left _ _
            have hminLe2 : min leaderCommit (prevIdx + entries.length) ≤
                prevIdx + entries.length := Nat.min_le_right _ _
            have hnewPref : HasPrefix (reconcileLog (s.nodes i).log prevIdx entries)
                (h.leaderLog t₁) (min leaderCommit (prevIdx + entries.length)) :=
              hasPrefix_trans (hasPrefix_mono hminLe2 hrp.2.2.2.1) (hasPrefix_mono hminLe1 hpLead)
            rcases hext.2.2.2.2.2.1 t₁ with ⟨sfx₁, hsfx₁⟩
            exact ⟨t₁, k, hleT, isQuorumReplicated_of_histExtends hq hext, le_trans hminLe1 hleK,
              by rw [← hsfx₁]; exact hasPrefix_append_right hnewPref⟩
        · have hokF : logOK (s.nodes i).log prevIdx prevTerm = false := Bool.eq_false_iff.mpr hok
          simp only [hokF, Bool.false_eq_true, ↓reduceIte]
          intro hpos
          obtain ⟨t₁, k, hleT, hq, hleK, hp⟩ := hcb_ext (cinv.node_commit i hu) hpos
          exact ⟨t₁, k, le_trans hleT hge, hq, hleK, hp⟩
      · simp only [Function.update_of_ne hEq]; exact hcb_ext (cinv.node_commit i hi)
    · by_cases hEq : i = u
      · subst hEq; simp only [Function.update_self, hnodeEq] at hrep; cases hrep
        by_cases hok : logOK (s.nodes i).log prevIdx prevTerm = true <;> simp [hok]
      · exact cinv.reply_not_ae i hi m (by simpa [Function.update_of_ne hEq] using hrep)
  | @receiveAppendEntriesResponse u msg t matchIdx success hu _ _ _ _ _ _ =>
    have hnodeEq := handleAppendEntriesResponse_eq (s.nodes u) msg.senderID t success matchIdx
    refine ⟨fun i hi => ?_, fun m hm => hae_of_mem (Finset.mem_of_mem_erase hm),
      fun i hi m hrep => ?_⟩
    · by_cases hEq : i = u
      · subst hEq; simp only [Function.update_self, hnodeEq]
        split_ifs with hlt _ _
        · intro hpos; dsimp only at hpos ⊢
          obtain ⟨t₁, k, hleT, hq, hleK, hp⟩ := hcb_ext (cinv.node_commit i hu) hpos
          exact ⟨t₁, k, by omega, hq, hleK, hp⟩
        · exact hcb_ext (cinv.node_commit i hu)
        · exact hcb_ext (cinv.node_commit i hu)
        · exact hcb_ext (cinv.node_commit i hu)
      · simp only [Function.update_of_ne hEq]; exact hcb_ext (cinv.node_commit i hi)
    · by_cases hEq : i = u
      · subst hEq; simp only [Function.update_self, hnodeEq] at hrep
        split_ifs at hrep <;> exact cinv.reply_not_ae i hu m hrep
      · exact cinv.reply_not_ae i hi m (by simpa [Function.update_of_ne hEq] using hrep)
  | @crash u _ hu _ =>
    refine ⟨fun i hi => ?_, fun m hm => hae_of_mem hm, fun i hi m hrep => ?_⟩
    · by_cases hEq : i = u
      · subst hEq; simpa using hcb_ext (cinv.node_commit i hu)
      · simpa [Function.update_of_ne hEq] using hcb_ext (cinv.node_commit i hi)
    · by_cases hEq : i = u
      · subst hEq; exact cinv.reply_not_ae i hu m (by simpa using hrep)
      · exact cinv.reply_not_ae i hi m (by simpa [Function.update_of_ne hEq] using hrep)
  | @resume u _ hu _ =>
    refine ⟨fun i hi => ?_, fun m hm => hae_of_mem hm, fun i hi m hrep => ?_⟩
    · by_cases hEq : i = u
      · subst hEq; intro hpos; simp at hpos
      · simpa [Function.update_of_ne hEq] using hcb_ext (cinv.node_commit i hi)
    · by_cases hEq : i = u
      · subst hEq; simp at hrep
      · exact cinv.reply_not_ae i hi m (by simpa [Function.update_of_ne hEq] using hrep)
  | @lose _ _ _ =>
    exact ⟨fun i hi => hcb_ext (cinv.node_commit i hi),
      fun m hm => hae_of_mem (Finset.mem_of_mem_erase hm), cinv.reply_not_ae⟩
  | exposeLeader _ _ =>
    exact ⟨fun i hi => hcb_ext (cinv.node_commit i hi), fun m hm => hae_of_mem hm,
      cinv.reply_not_ae⟩
  | exposeLog _ _ =>
    exact ⟨fun i hi => hcb_ext (cinv.node_commit i hi), fun m hm => hae_of_mem hm,
      cinv.reply_not_ae⟩
  | exposeLogLeader _ _ =>
    exact ⟨fun i hi => hcb_ext (cinv.node_commit i hi), fun m hm => hae_of_mem hm,
      cinv.reply_not_ae⟩

/-- Multi-step preservation of `CoreInv ∧ CommitInv` with monotone `HistExtends`. -/
theorem fullInv_mTr {cfg : RaftConfig} {s₁ s₂ : GlobalState} {μs : List Action}
    {h₁ : ProofHistory} (inv₁ : CoreInv cfg s₁ h₁) (cinv₁ : CommitInv cfg s₁ h₁)
    (hmtr : (raftLTS cfg).MTr s₁ μs s₂) :
    ∃ h₂, CoreInv cfg s₂ h₂ ∧ CommitInv cfg s₂ h₂ ∧ HistExtends h₁ h₂ := by
  induction hmtr generalizing h₁ with
  | refl => exact ⟨h₁, inv₁, cinv₁, histExtends_refl h₁⟩
  | stepL htr _ ih =>
    rw [raftLTS_tr] at htr
    obtain ⟨hMid, invMid, hext1⟩ := coreInv_step inv₁ htr
    have cinvMid := commitInv_step inv₁ cinv₁ hext1 htr
    obtain ⟨h₂, inv₂, cinv₂, hext2⟩ := ih invMid cinvMid
    exact ⟨h₂, inv₂, cinv₂, histExtends_trans hext1 hext2⟩

/-- Every state reachable from `initState cfg` admits a `ProofHistory` satisfying both
`CoreInv` and `CommitInv`. -/
theorem fullInv_reachable {cfg : RaftConfig} {s : GlobalState} {μs : List Action}
    (hmtr : (raftLTS cfg).MTr (initState cfg) μs s) :
    ∃ h, CoreInv cfg s h ∧ CommitInv cfg s h := by
  obtain ⟨h, inv, cinv, _⟩ := fullInv_mTr (coreInv_init cfg) (commitInv_init cfg) hmtr
  exact ⟨h, inv, cinv⟩

end Papers.arxiv_2403_18916
