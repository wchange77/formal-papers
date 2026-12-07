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

public import Papers.arxiv_2403_18916.Defs
import Papers.arxiv_2403_18916.Liveness

/-!
# Indexing Counterexample and Non-Inevitability of Leader Election

This module establishes two classes of negative results from Sections 3 and 5 of `arXiv:2403.18916`:

## Main results

- `literal_zero_indexed_leader_completeness_false` (`main.tex:548-555`): concrete reachable
  counterexample on `table1Config5` (3 nodes, 2 commands, 2 terms, reliable network, no crashes)
  refuting the literal 0-indexed reading `log1.index` of Leader Completeness on an in-bounds
  uncommitted entry.
- `not_always_leader_reachable` (`main.tex:652-655`): for every `cfg : RaftConfig`, there exists
  a reachable state from which no leader can ever be elected (refuting `[true*] ⟨true*⟩ leader`
  and strong inevitability due to the finite `MaxTerm` bound).
- `leaderless_crash_cycle` (`main.tex:654`): arbitrarily long leader-free crash/resume cycles
  whenever crashing is enabled (`cfg.crashing = true`).
- `leaderless_lossy_cycle` (`main.tex:654`): arbitrarily long leader-free `sendRPCset`/`lose`
  cycles whenever message loss is enabled (`cfg.lossy = true`).
-/

public section

namespace Papers.arxiv_2403_18916

open Cslib

/-! ## Private Reachability Helpers -/

private def Reachable (cfg : RaftConfig) (s₁ s₂ : GlobalState) : Prop :=
  ∃ μs, (raftLTS cfg).MTr s₁ μs s₂

private theorem reachable_refl {cfg : RaftConfig} (s : GlobalState) : Reachable cfg s s :=
  ⟨[], LTS.MTr.refl⟩

private theorem reachable_step {cfg : RaftConfig} {s₁ s₂ : GlobalState} {a : Action}
    (h : RaftStep cfg s₁ a s₂) : Reachable cfg s₁ s₂ :=
  ⟨[a], LTS.MTr.stepL ((raftLTS_tr ..).mpr h) LTS.MTr.refl⟩

private theorem mTr_trans {State Label : Type*} {lts : LTS State Label}
    {s₁ s₂ s₃ : State} {μs₁ μs₂ : List Label}
    (h1 : lts.MTr s₁ μs₁ s₂) (h2 : lts.MTr s₂ μs₂ s₃) :
    lts.MTr s₁ (μs₁ ++ μs₂) s₃ := by
  induction h1 with
  | refl => exact h2
  | stepL htr _ ih => exact LTS.MTr.stepL htr (ih h2)

private theorem reachable_trans {cfg : RaftConfig} {s₁ s₂ s₃ : GlobalState}
    (h1 : Reachable cfg s₁ s₂) (h2 : Reachable cfg s₂ s₃) : Reachable cfg s₁ s₃ := by
  rcases h1 with ⟨μs₁, hm1⟩
  rcases h2 with ⟨μs₂, hm2⟩
  exact ⟨μs₁ ++ μs₂, mTr_trans hm1 hm2⟩

/-! ## Concrete Reachable Counterexample for Literal 0-Indexed Leader Completeness -/

/-- **Refutation of the literal 0-indexed reading of Leader Completeness** (`main.tex:548-555`):
on `table1Config5` (3 nodes, 2 client commands, 2 terms, network capacity 3, reliable network,
no crashes), there is a reachable execution in which leader `0` commits entry `1` while holding
log `[⟨1, 1⟩, ⟨1, 2⟩]` (`advanceCommitIndex 0 1 1 [⟨1, 1⟩, ⟨1, 2⟩]`), and node `1` is
subsequently elected leader in term `2` with log `[⟨1, 1⟩]`. Thus at `index = 1`, the 0-indexed
element `log1[1]? = some ⟨1, 2⟩` is strictly in-bounds yet absent from `log2 = [⟨1, 1⟩]`. -/
theorem literal_zero_indexed_leader_completeness_false :
    initState table1Config5 ∉ literalZeroIndexedLeaderCompletenessFormula table1Config5 := by
  classical
  let cfg := table1Config5
  have hcfg5 : cfg = ⟨3, 2, 2, 3, false, false⟩ := table1Config5_eq
  have hN : cfg.numberOfServers = 3 := by rw [hcfg5]
  have hC : cfg.numberOfClientRequests = 2 := by rw [hcfg5]
  have hT : cfg.maxTerm = 2 := by rw [hcfg5]
  have hK : cfg.networkSize = 3 := by rw [hcfg5]
  -- Step 1: Elect node 0 in term 1
  obtain ⟨s₁, μsInit, hmInit, hnet1, hcid1, hbasic1, hlead1, _, hni1, hmi1⟩ :=
    reach_clean_leader cfg (by omega) (by omega) (by omega)
  have hreach1 : Reachable cfg (initState cfg) s₁ := ⟨μsInit, hmInit⟩
  have hnoRep1 : ∀ i < cfg.numberOfServers, (s₁.nodes i).replyToBeSent = none :=
    fun i hi => (hbasic1 i hi).1
  have hnc1 : ∀ i < cfg.numberOfServers, (s₁.nodes i).role ≠ .crashed :=
    fun i hi => (hbasic1 i hi).2.1
  have hterm1 : ∀ i < cfg.numberOfServers, (s₁.nodes i).currentTerm = 1 :=
    fun i hi => (hbasic1 i hi).2.2.1
  have hlog1 : ∀ i < cfg.numberOfServers, (s₁.nodes i).log = [] :=
    fun i hi => (hbasic1 i hi).2.2.2.1
  have hci1 : ∀ i < cfg.numberOfServers, (s₁.nodes i).commitIndex = 0 :=
    fun i hi => (hbasic1 i hi).2.2.2.2
  -- Step 2: Node 0 accepts client command 1, then client command 2
  let e1 : LogEntry := ⟨1, 1⟩
  let e2 : LogEntry := ⟨1, 2⟩
  have hstepCmd1 := RaftStep.clientCommand (cfg := cfg) (s := s₁) (id := 0)
    (by omega) hlead1 (hnoRep1 0 (by omega)) (by rw [hcid1]; omega)
  set s₂ : GlobalState :=
    { s₁ with
      clientNextID := s₁.clientNextID + 1
      nodes := Function.update s₁.nodes 0
        { s₁.nodes 0 with
          log := (s₁.nodes 0).log ++ [⟨(s₁.nodes 0).currentTerm, s₁.clientNextID⟩] } }
  have hstepCmd2 := RaftStep.clientCommand (cfg := cfg) (s := s₂) (id := 0)
    (by omega) (by simp [s₂, hlead1]) (by simp [s₂, hnoRep1 0 (by omega)])
    (by simp [s₂, hcid1]; omega)
  set s₃ : GlobalState :=
    { s₂ with
      clientNextID := s₂.clientNextID + 1
      nodes := Function.update s₂.nodes 0
        { s₂.nodes 0 with
          log := (s₂.nodes 0).log ++ [⟨(s₂.nodes 0).currentTerm, s₂.clientNextID⟩] } }
  have hs3Log0 : (s₃.nodes 0).log = [e1, e2] := by
    simp [s₃, s₂, hlog1 0 (by omega), hterm1 0 (by omega), hcid1, e1, e2]
  -- Step 3: Node 0 broadcasts AppendEntriesRequest([e1]) to nodes 1 and 2
  have hstepAE := RaftStep.sendAppendEntriesSet (cfg := cfg) (s := s₃) (id := 0)
    (by omega) (by simp [s₃, s₂, hlead1]) (by simp [s₃, s₂, hnoRep1 0 (by omega)])
    (by simp [s₃, s₂, hnet1]; omega)
  set s₄ : GlobalState :=
    { s₃ with
      network := s₃.network ∪ createAppendEntriesSet cfg.numberOfServers 0
        (s₃.nodes 0).nextIndex (s₃.nodes 0).currentTerm (s₃.nodes 0).log
        (s₃.nodes 0).commitIndex }
  let ae1 : NetworkPayload := ⟨0, .appendEntriesRequest 1 0 0 [e1] 0, 1⟩
  let ae2 : NetworkPayload := ⟨0, .appendEntriesRequest 1 0 0 [e1] 0, 2⟩
  have hnet4 : s₄.network = {ae1, ae2} := by
    ext m
    have hsl : slice [e1, e2] 0 1 = [e1] :=
      slice_singleton_of_lt (log := [e1, e2]) (k := 0) (by simp)
    simp only [s₄, s₃, s₂, hnet1, Finset.empty_union, Function.update_self, hni1,
      hterm1 0 (by omega), hlog1 0 (by omega), hcid1, List.nil_append,
      List.singleton_append, hci1 0 (by omega), mem_createAppendEntriesSet_iff,
      createAppendEntriesMsg_eq, Finset.mem_insert, Finset.mem_singleton,
      List.length_cons, List.length_nil, Nat.sub_self, lt_irrefl, ↓reduceIte,
      Nat.min_zero]
    change (∃ r, r < cfg.numberOfServers ∧ r ≠ 0 ∧
        m = ⟨0, .appendEntriesRequest 1 0 0 (slice [e1, e2] 0 (min 2 1)) 0, r⟩) ↔ _
    have hmin21 : min 2 1 = 1 := by decide
    rw [hmin21, hsl]
    constructor
    · rintro ⟨r, hr, hne, rfl⟩
      have hrCases : r = 1 ∨ r = 2 := by omega
      rcases hrCases with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr rfl
    · rintro (rfl | rfl)
      · exact ⟨1, by omega, by decide, rfl⟩
      · exact ⟨2, by omega, by decide, rfl⟩
  -- Step 4: Node 1 receives ae1, sends reply, node 0 receives reply
  have hstepR1 := RaftStep.receiveAppendEntriesRequest (cfg := cfg) (s := s₄) (id := 1)
    (msg := ae1) (t := 1) (prevIdx := 0) (prevTerm := 0) (leaderCommit := 0) (entries := [e1])
    (by omega) (by simp [s₄, s₃, s₂, hnc1 1 (by omega)])
    (by simp [s₄, s₃, s₂, hnoRep1 1 (by omega)])
    (by rw [hnet4]; simp) rfl rfl (by simp [s₄, s₃, s₂, hterm1 1 (by omega)])
  set s₅ : GlobalState :=
    { s₄ with
      nodes := Function.update s₄.nodes 1
        (handleAppendEntriesRequest 1 (s₄.nodes 1) 0 1 0 0 [e1] 0)
      network := s₄.network.erase ae1 }
  have hnet5 : s₅.network = {ae2} := by
    change s₄.network.erase ae1 = {ae2}
    rw [hnet4, Finset.erase_insert (by simp [ae1, ae2])]
  let aer1 : NetworkPayload := ⟨1, .appendEntriesResponse 1 true 1, 0⟩
  have hs5Node1 : s₅.nodes 1 =
      { s₁.nodes 1 with
        role := .follower
        currentTerm := 1
        log := [e1]
        commitIndex := 0
        replyToBeSent := some aer1 } := by
    have hlog1' : (s₄.nodes 1).log = [] := by simp [s₄, s₃, s₂, hlog1 1 (by omega)]
    have hok : logOK (s₄.nodes 1).log 0 0 = true := by rw [logOK_eq_true_iff]; exact Or.inl rfl
    have hrec : reconcileLog (s₄.nodes 1).log 0 [e1] = [e1] := by
      rw [hlog1', reconcileLog_singleton]; simp
    simp only [s₅, Function.update_self, handleAppendEntriesRequest_eq, hok, hrec,
      List.length_singleton, zero_add, Nat.zero_min, ↓reduceIte, aer1]
    simp [s₄, s₃, s₂, hterm1 1 (by omega), hci1 1 (by omega)]
  have hstepSR1 := RaftStep.sendReply (cfg := cfg) (s := s₅) (id := 1) (msg := aer1)
    (by omega) (by rw [hs5Node1]; simp) (by rw [hs5Node1])
    (by rw [hnet5]; simp [hK])
  set s₆ : GlobalState :=
    { s₅ with
      nodes := Function.update s₅.nodes 1 { s₅.nodes 1 with replyToBeSent := none }
      network := insert aer1 s₅.network }
  have hstepAR0 := RaftStep.receiveAppendEntriesResponse (cfg := cfg) (s := s₆) (id := 0)
    (msg := aer1) (t := 1) (matchIdx := 1) (success := true)
    (by omega) (by simp [s₆, s₅, s₄, s₃, s₂, hnc1 0 (by omega)])
    (by simp [s₆, s₅, s₄, s₃, s₂, hnoRep1 0 (by omega)])
    (Finset.mem_insert_self aer1 _) rfl rfl
    (by simp [s₆, s₅, s₄, s₃, s₂, hterm1 0 (by omega)])
  set s₇ : GlobalState :=
    { s₆ with
      nodes := Function.update s₆.nodes 0
        (handleAppendEntriesResponse (s₆.nodes 0) 1 1 true 1)
      network := s₆.network.erase aer1 }
  have hnet7 : s₇.network = {ae2} := by
    change (insert aer1 s₅.network).erase aer1 = {ae2}
    rw [hnet5, Finset.erase_insert (by simp [aer1, ae2])]
  have hs7Node0 : s₇.nodes 0 =
      { s₃.nodes 0 with
        nextIndex := Function.update (s₁.nodes 0).nextIndex 1 2
        matchIndex := Function.update (s₁.nodes 0).matchIndex 1 1 } := by
    have hs6Zero : s₆.nodes 0 = s₃.nodes 0 := by simp [s₆, s₅, s₄]
    simp only [s₇, Function.update_self, hs6Zero, handleAppendEntriesResponse_eq]
    simp only [s₃, s₂, Function.update_self, hterm1 0 (by omega), lt_irrefl, hlead1,
      hni1, hmi1, ↓reduceIte]
    rfl
  -- Step 5: Node 0 fires advanceCommitIndex 0 1 1 [e1, e2]
  have hagree2 : findNoOfServersAgree 3 2 (s₇.nodes 0).matchIndex = 1 := by
    rw [findNoOfServersAgree_eq, hs7Node0]
    have hempty : (Finset.range 3).filter
        (fun j => 2 ≤ Function.update (s₁.nodes 0).matchIndex 1 1 j) = ∅ := by
      ext j; simp only [Finset.mem_filter, Finset.mem_range, Finset.notMem_empty, iff_false,
        not_and]
      intro _ hge
      by_cases h1 : j = 1
      · subst h1; simp at hge
      · simp [Function.update_of_ne h1, hmi1] at hge
    simp [hempty]
  have hagree1 : findNoOfServersAgree 3 1 (s₇.nodes 0).matchIndex = 2 := by
    rw [findNoOfServersAgree_eq, hs7Node0]
    have hsing : (Finset.range 3).filter
        (fun j => 1 ≤ Function.update (s₁.nodes 0).matchIndex 1 1 j) = {1} := by
      ext j; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]
      constructor
      · rintro ⟨_, hge⟩
        by_contra h1; simp [Function.update_of_ne h1, hmi1] at hge
      · rintro rfl; exact ⟨by omega, by simp⟩
    simp [hsing]
  have hmaxIdx7 : findMaxAgreeIndex cfg.numberOfServers (s₇.nodes 0).log.length
      (s₇.nodes 0).matchIndex = 1 := by
    have hlog7 : (s₇.nodes 0).log = [e1, e2] := by rw [hs7Node0]; exact hs3Log0
    rw [hN, hlog7, List.length_cons, List.length_singleton,
      findMaxAgreeIndex_succ, hagree2, majority_eq]
    simp only [show (1 : ℕ) < 3 / 2 + 1 by decide, ↓reduceIte,
      findMaxAgreeIndex_succ, hagree1, majority_eq]
    simp
  have hokCI7 : isAdvanceCommitIndexOk (s₇.nodes 0).log (s₇.nodes 0).commitIndex
      (findMaxAgreeIndex cfg.numberOfServers (s₇.nodes 0).log.length (s₇.nodes 0).matchIndex)
      (s₇.nodes 0).currentTerm := by
    rw [isAdvanceCommitIndexOk_iff, hmaxIdx7, hs7Node0]
    refine ⟨by simp [s₃, s₂, hci1 0 (by omega)], by simp [hs3Log0], ?_⟩
    change getTerm (s₃.nodes 0).log 1 = (s₃.nodes 0).currentTerm
    rw [hs3Log0]
    simp only [s₃, s₂, Function.update_self, hterm1 0 (by omega)]
    rw [getTerm_of_pos_le (by omega) (by simp)]; rfl
  have hstepCI7 := RaftStep.advanceCommitIndex (cfg := cfg) (s := s₇) (id := 0)
    (by omega) (by rw [hs7Node0]; simp [s₃, s₂, hlead1])
    (by rw [hs7Node0]; simp [s₃, s₂, hnoRep1 0 (by omega)]) hokCI7
  set s₈ : GlobalState :=
    { s₇ with
      nodes := Function.update s₇.nodes 0
        { s₇.nodes 0 with
          commitIndex := findMaxAgreeIndex cfg.numberOfServers (s₇.nodes 0).log.length
            (s₇.nodes 0).matchIndex } }
  -- Step 6: Node 2 receives ae2, replies, and node 0 receives reply (emptying network)
  have hstepR2 := RaftStep.receiveAppendEntriesRequest (cfg := cfg) (s := s₈) (id := 2)
    (msg := ae2) (t := 1) (prevIdx := 0) (prevTerm := 0) (leaderCommit := 0) (entries := [e1])
    (by omega) (by simp [s₈, s₇, s₆, s₅, s₄, s₃, s₂, hnc1 2 (by omega)])
    (by simp [s₈, s₇, s₆, s₅, s₄, s₃, s₂, hnoRep1 2 (by omega)])
    (by change ae2 ∈ s₇.network; rw [hnet7]; simp) rfl rfl
    (by simp [s₈, s₇, s₆, s₅, s₄, s₃, s₂, hterm1 2 (by omega)])
  set s₉ : GlobalState :=
    { s₈ with
      nodes := Function.update s₈.nodes 2
        (handleAppendEntriesRequest 2 (s₈.nodes 2) 0 1 0 0 [e1] 0)
      network := s₈.network.erase ae2 }
  have hnet9 : s₉.network = ∅ := by
    change s₇.network.erase ae2 = ∅; rw [hnet7]; simp
  let aer2 : NetworkPayload := ⟨2, .appendEntriesResponse 1 true 1, 0⟩
  have hs9Node2 : s₉.nodes 2 =
      { s₁.nodes 2 with
        role := .follower
        currentTerm := 1
        log := [e1]
        commitIndex := 0
        replyToBeSent := some aer2 } := by
    have hlog2 : (s₈.nodes 2).log = [] := by
      simp [s₈, s₇, s₆, s₅, s₄, s₃, s₂, hlog1 2 (by omega)]
    have hok : logOK (s₈.nodes 2).log 0 0 = true := by rw [logOK_eq_true_iff]; exact Or.inl rfl
    have hrec : reconcileLog (s₈.nodes 2).log 0 [e1] = [e1] := by
      rw [hlog2, reconcileLog_singleton]; simp
    simp only [s₉, Function.update_self, handleAppendEntriesRequest_eq, hok, hrec,
      List.length_singleton, zero_add, Nat.zero_min, ↓reduceIte, aer2]
    simp [s₈, s₇, s₆, s₅, s₄, s₃, s₂, hterm1 2 (by omega), hci1 2 (by omega)]
  have hstepSR2 := RaftStep.sendReply (cfg := cfg) (s := s₉) (id := 2) (msg := aer2)
    (by omega) (by rw [hs9Node2]; simp) (by rw [hs9Node2])
    (by rw [hnet9]; simp [hK])
  set s₁₀ : GlobalState :=
    { s₉ with
      nodes := Function.update s₉.nodes 2 { s₉.nodes 2 with replyToBeSent := none }
      network := insert aer2 s₉.network }
  have hstepAR0b := RaftStep.receiveAppendEntriesResponse (cfg := cfg) (s := s₁₀) (id := 0)
    (msg := aer2) (t := 1) (matchIdx := 1) (success := true)
    (by omega)
    (by simp [s₁₀, s₉, s₈, hs7Node0, s₃, s₂, hnc1 0 (by omega)])
    (by simp [s₁₀, s₉, s₈, hs7Node0, s₃, s₂, hnoRep1 0 (by omega)])
    (Finset.mem_insert_self aer2 _) rfl rfl
    (by simp [s₁₀, s₉, s₈, hs7Node0, s₃, s₂, hterm1 0 (by omega)])
  set s₁₁ : GlobalState :=
    { s₁₀ with
      nodes := Function.update s₁₀.nodes 0
        (handleAppendEntriesResponse (s₁₀.nodes 0) 2 1 true 1)
      network := s₁₀.network.erase aer2 }
  have hnet11 : s₁₁.network = ∅ := by
    change (insert aer2 s₉.network).erase aer2 = ∅; rw [hnet9]; simp
  have hs11Node1 : s₁₁.nodes 1 =
      { s₁.nodes 1 with
        role := .follower
        currentTerm := 1
        log := [e1]
        commitIndex := 0
        replyToBeSent := none } := by
    simp [s₁₁, s₁₀, s₉, s₈, s₇, s₆, hs5Node1]
  have hs11Node2 : s₁₁.nodes 2 =
      { s₁.nodes 2 with
        role := .follower
        currentTerm := 1
        log := [e1]
        commitIndex := 0
        replyToBeSent := none } := by
    simp [s₁₁, s₁₀, hs9Node2]
  -- Step 7: Node 1 times out to term 2, broadcasts RequestVoteRequest, gets node 2's vote
  have hstepTO1 := RaftStep.timeout (cfg := cfg) (s := s₁₁) (id := 1)
    (by omega) (by rw [hs11Node1]; simp) (by rw [hs11Node1]; simp)
    (by rw [hs11Node1]; simp [hT])
  set s₁₂ : GlobalState :=
    { s₁₁ with
      nodes := Function.update s₁₁.nodes 1
        { s₁₁.nodes 1 with
          role := .candidate
          currentTerm := (s₁₁.nodes 1).currentTerm + 1
          votedFor := some 1
          voterLog := {1}
          replyToBeSent := none } }
  have hstepRV1 := RaftStep.sendRequestVoteSet (cfg := cfg) (s := s₁₂) (id := 1)
    (by omega) (by simp [s₁₂]) (by simp [s₁₂])
    (by simp [s₁₂, hnet11, hN, hK])
  set s₁₃ : GlobalState :=
    { s₁₂ with
      network := s₁₂.network ∪ createRequestVoteSet cfg.numberOfServers 1
        (s₁₂.nodes 1).currentTerm (s₁₂.nodes 1).log.length (lastTerm (s₁₂.nodes 1).log)
        (s₁₂.nodes 1).voterLog }
  let rvr12 : NetworkPayload := ⟨1, .requestVoteRequest 2 1 1, 2⟩
  have hlastE1 : lastTerm [e1] = 1 := by
    rw [lastTerm_eq_getLast (by simp)]; rfl
  have hrvr12Mem : rvr12 ∈ s₁₃.network := by
    simp only [s₁₃, s₁₂, hnet11, Finset.empty_union, Function.update_self, hs11Node1,
      List.length_singleton, hlastE1, mem_createRequestVoteSet_iff]
    exact ⟨2, by omega, by decide, by decide, rfl⟩
  have hcard13 : s₁₃.network.card ≤ 2 := by
    have hsub13 : s₁₃.network ⊆ {⟨1, .requestVoteRequest 2 1 1, 0⟩, rvr12} := by
      intro m hm
      simp only [s₁₃, s₁₂, hnet11, Finset.empty_union, Function.update_self, hs11Node1,
        List.length_singleton, hlastE1, mem_createRequestVoteSet_iff] at hm
      rcases hm with ⟨r, hr, hne, _, rfl⟩
      have hrCases : r = 0 ∨ r = 2 := by omega
      rcases hrCases with rfl | rfl <;> simp [rvr12]
    exact le_trans (Finset.card_le_card hsub13) (Finset.card_le_two)
  have hstepRVRecv2 := RaftStep.receiveRequestVoteHigher (cfg := cfg) (s := s₁₃) (id := 2)
    (msg := rvr12) (t := 2) (endIdx := 1) (endTerm := 1)
    (by omega) (by simp [s₁₃, s₁₂, hs11Node2]) (by simp [s₁₃, s₁₂, hs11Node2])
    hrvr12Mem rfl rfl (by simp [s₁₃, s₁₂, hs11Node2])
  set s₁₄ : GlobalState :=
    { s₁₃ with
      nodes := Function.update s₁₃.nodes 2
        (handleRequestVoteHigher 2 (s₁₃.nodes 2) 1 2 1 1)
      network := s₁₃.network.erase rvr12 }
  let rvp21 : NetworkPayload := ⟨2, .requestVoteResponse 2 true, 1⟩
  have hs14Node2 : s₁₄.nodes 2 =
      { s₁₁.nodes 2 with
        role := .follower
        currentTerm := 2
        votedFor := some 1
        voterLog := ∅
        replyToBeSent := some rvp21 } := by
    have hutd : logUpToDate [e1] 1 1 = true := by
      rw [logUpToDate_eq_true_iff, hlastE1]; exact Or.inr ⟨rfl, by simp⟩
    simp only [s₁₄, Function.update_self, handleRequestVoteHigher_eq, s₁₃, s₁₂,
      Function.update_of_ne (by decide : (2 : ℕ) ≠ 1)]
    have hlog14 : (s₁₁.nodes 2).log = [e1] := by rw [hs11Node2]
    simp only [hlog14, hutd, ↓reduceIte, rvp21]
  have hcard14 : s₁₄.network.card < cfg.networkSize := by
    have : s₁₄.network.card = s₁₃.network.card - 1 := Finset.card_erase_of_mem hrvr12Mem
    omega
  have hstepSR21 := RaftStep.sendReply (cfg := cfg) (s := s₁₄) (id := 2) (msg := rvp21)
    (by omega) (by rw [hs14Node2]; simp) (by rw [hs14Node2]) hcard14
  set s₁₅ : GlobalState :=
    { s₁₄ with
      nodes := Function.update s₁₄.nodes 2 { s₁₄.nodes 2 with replyToBeSent := none }
      network := insert rvp21 s₁₄.network }
  have hstepRVResp1 := RaftStep.receiveRequestVoteResponse (cfg := cfg) (s := s₁₅) (id := 1)
    (msg := rvp21) (t := 2) (granted := true)
    (by omega) (by simp [s₁₅, s₁₄, s₁₃, s₁₂]) (by simp [s₁₅, s₁₄, s₁₃, s₁₂])
    (Finset.mem_insert_self rvp21 _) rfl rfl (by simp [s₁₅, s₁₄, s₁₃, s₁₂, hs11Node1])
  set s₁₆ : GlobalState :=
    { s₁₅ with
      nodes := Function.update s₁₅.nodes 1
        (handleRequestVoteResponse cfg (s₁₅.nodes 1) 2 2 true)
      network := s₁₅.network.erase rvp21 }
  have hs16Lead1 : (s₁₆.nodes 1).role = .leader := by
    simp only [s₁₆, Function.update_self, handleRequestVoteResponse_eq, s₁₅, s₁₄, s₁₃, s₁₂,
      Function.update_of_ne (by decide : (1 : ℕ) ≠ 2), Function.update_self, hs11Node1,
      lt_irrefl, ↓reduceIte, hN, majority_eq]
    have hcardPair : (insert (2 : ℕ) ({1} : Finset ℕ)).card = 2 := by decide
    simp [hcardPair]
  have hs16Term1 : (s₁₆.nodes 1).currentTerm = 2 := by
    simp only [s₁₆, Function.update_self, handleRequestVoteResponse_eq, s₁₅, s₁₄, s₁₃, s₁₂,
      Function.update_of_ne (by decide : (1 : ℕ) ≠ 2), Function.update_self, hs11Node1,
      lt_irrefl, ↓reduceIte, hN, majority_eq]
    have hcardPair : (insert (2 : ℕ) ({1} : Finset ℕ)).card = 2 := by decide
    simp [hcardPair]
  have hs16Log1 : (s₁₆.nodes 1).log = [e1] := by
    simp only [s₁₆, Function.update_self, handleRequestVoteResponse_eq, s₁₅, s₁₄, s₁₃, s₁₂,
      Function.update_of_ne (by decide : (1 : ℕ) ≠ 2), Function.update_self, hs11Node1,
      lt_irrefl, ↓reduceIte, hN, majority_eq]
    have hcardPair : (insert (2 : ℕ) ({1} : Finset ℕ)).card = 2 := by decide
    simp [hcardPair]
  -- Refute the literal 0-indexed Leader Completeness formula
  have hreach7 : Reachable cfg (initState cfg) s₇ :=
    reachable_trans hreach1
      (reachable_trans (reachable_step hstepCmd1)
        (reachable_trans (reachable_step hstepCmd2)
          (reachable_trans (reachable_step hstepAE)
            (reachable_trans (reachable_step hstepR1)
              (reachable_trans (reachable_step hstepSR1) (reachable_step hstepAR0))))))
  have hreach8_16 : Reachable cfg s₈ s₁₆ :=
    reachable_trans (reachable_step hstepR2)
      (reachable_trans (reachable_step hstepSR2)
        (reachable_trans (reachable_step hstepAR0b)
          (reachable_trans (reachable_step hstepTO1)
            (reachable_trans (reachable_step hstepRV1)
              (reachable_trans (reachable_step hstepRVRecv2)
                (reachable_trans (reachable_step hstepSR21) (reachable_step hstepRVResp1)))))))
  rcases hreach7 with ⟨μs₁, hm₁⟩
  rcases hreach8_16 with ⟨μs₂, hm₂⟩
  intro hlit
  rw [mem_literalZeroIndexedLeaderCompletenessFormula_iff] at hlit
  have htrCI : (raftLTS cfg).Tr s₇ (.advanceCommitIndex 0 1 1 [e1, e2]) s₈ := by
    rw [raftLTS_tr]
    have hci0 : (s₇.nodes 0).commitIndex = 0 := by
      rw [hs7Node0]; simp [s₃, s₂, hci1 0 (by omega)]
    have htm0 : (s₇.nodes 0).currentTerm = 1 := by
      rw [hs7Node0]; simp [s₃, s₂, hterm1 0 (by omega)]
    have hlg0 : (s₇.nodes 0).log = [e1, e2] := by rw [hs7Node0]; exact hs3Log0
    have hstepCI7' := hstepCI7
    rw [hmaxIdx7, hci0, htm0, hlg0] at hstepCI7'
    exact hstepCI7'
  have htrExp : (raftLTS cfg).Tr s₁₆ (.exposeLogLeader 2 [e1]) s₁₆ := by
    rw [raftLTS_tr, ← hs16Term1, ← hs16Log1]
    exact RaftStep.exposeLogLeader (by omega) hs16Lead1
  obtain ⟨e, heIdx, heMem⟩ := hlit μs₁ s₇ hm₁ 0 1 1 [e1, e2] s₈ htrCI μs₂ s₁₆ hm₂
    2 1 [e1] (by omega) (by omega) (by omega) s₁₆ htrExp
  simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at heIdx
  subst heIdx
  simp [e1, e2] at heMem

/-! ## Non-Inevitability of Leader Election (`main.tex:652-655`) -/

private def ZeroTermTrap (cfg : RaftConfig) (s : GlobalState) : Prop :=
  (∀ i < cfg.numberOfServers,
    (s.nodes i).currentTerm = 0 ∧ (s.nodes i).role ≠ .leader ∧
    (s.nodes i).role ≠ .candidate ∧ (s.nodes i).replyToBeSent = none) ∧
  s.network = ∅

private theorem zeroTermTrap_step {cfg : RaftConfig} {s s' : GlobalState} {a : Action}
    (hT : cfg.maxTerm = 0) (htrap : ZeroTermTrap cfg s) (hstep : RaftStep cfg s a s') :
    ZeroTermTrap cfg s' := by
  cases hstep with
  | @timeout u hu _ _ hterm =>
    have := (htrap.1 u hu).1; omega
  | @sendReply u _ hu _ hrep _ =>
    rw [(htrap.1 u hu).2.2.2] at hrep; simp at hrep
  | @sendRequestVoteSet u hu hcand _ _ =>
    exact ((htrap.1 u hu).2.2.1 hcand).elim
  | @clientCommand u hu hlead _ _ =>
    exact ((htrap.1 u hu).2.1 hlead).elim
  | @sendAppendEntriesSet u hu hlead _ _ =>
    exact ((htrap.1 u hu).2.1 hlead).elim
  | @advanceCommitIndex u hu hlead _ _ =>
    exact ((htrap.1 u hu).2.1 hlead).elim
  | @receiveStale _ _ _ _ _ hmem _ _ =>
    rw [htrap.2] at hmem; simp at hmem
  | @receiveRequestVoteHigher _ _ _ _ _ _ _ _ hmem _ _ _ =>
    rw [htrap.2] at hmem; simp at hmem
  | @receiveRequestVoteSame _ _ _ _ _ _ _ _ hmem _ _ _ =>
    rw [htrap.2] at hmem; simp at hmem
  | @receiveRequestVoteResponse _ _ _ _ _ _ _ hmem _ _ _ =>
    rw [htrap.2] at hmem; simp at hmem
  | @receiveAppendEntriesRequest _ _ _ _ _ _ _ _ _ _ hmem _ _ _ =>
    rw [htrap.2] at hmem; simp at hmem
  | @receiveAppendEntriesResponse _ _ _ _ _ _ _ _ hmem _ _ _ =>
    rw [htrap.2] at hmem; simp at hmem
  | @crash u _ hu _ =>
    refine ⟨fun i hi => ?_, htrap.2⟩
    by_cases hEq : i = u
    · subst hEq; simp [(htrap.1 i hu).1, (htrap.1 i hu).2.2.2]
    · simpa [Function.update_of_ne hEq] using htrap.1 i hi
  | @resume u _ hu _ =>
    refine ⟨fun i hi => ?_, htrap.2⟩
    by_cases hEq : i = u
    · subst hEq; simp [(htrap.1 i hu).1]
    · simpa [Function.update_of_ne hEq] using htrap.1 i hi
  | @lose _ _ hmem =>
    rw [htrap.2] at hmem; simp at hmem
  | exposeLeader _ _ => exact htrap
  | exposeLog _ _ => exact htrap
  | exposeLogLeader _ _ => exact htrap

private def DeadMsg (cfg : RaftConfig) (m : NetworkPayload) : Prop :=
  m.senderID < cfg.numberOfServers ∧
  m.senderID ≠ m.receiverID ∧
  m.rpc.term ≤ cfg.maxTerm ∧
  (∀ t b, m.rpc = .requestVoteResponse t b → b = false) ∧
  (∀ t pi pt es lc, m.rpc ≠ .appendEntriesRequest t pi pt es lc)

private def DeadTrap (cfg : RaftConfig) (s : GlobalState) : Prop :=
  (∀ i < cfg.numberOfServers,
    (s.nodes i).currentTerm = cfg.maxTerm ∧
    (s.nodes i).votedFor = some i ∧
    (s.nodes i).role ≠ .leader) ∧
  (∀ m ∈ s.network, DeadMsg cfg m) ∧
  (∀ i < cfg.numberOfServers, ∀ m, (s.nodes i).replyToBeSent = some m → DeadMsg cfg m)

private theorem deadTrap_step {cfg : RaftConfig} {s s' : GlobalState} {a : Action}
    (htrap : DeadTrap cfg s) (hstep : RaftStep cfg s a s') :
    DeadTrap cfg s' := by
  cases hstep with
  | @timeout u hu _ _ hterm =>
    have := (htrap.1 u hu).1; omega
  | @sendReply u msg hu _ hrep _ =>
    refine ⟨fun i hi => ?_, fun m hm => ?_, fun i hi m hrm => ?_⟩
    · by_cases hEq : i = u
      · subst hEq; simpa using htrap.1 i hu
      · simpa [Function.update_of_ne hEq] using htrap.1 i hi
    · rw [Finset.mem_insert] at hm
      rcases hm with rfl | hm
      · exact htrap.2.2 u hu m hrep
      · exact htrap.2.1 m hm
    · by_cases hEq : i = u
      · subst hEq; simp at hrm
      · exact htrap.2.2 i hi m (by simpa [Function.update_of_ne hEq] using hrm)
  | @sendRequestVoteSet u hu _ _ _ =>
    refine ⟨htrap.1, fun m hm => ?_, htrap.2.2⟩
    rw [Finset.mem_union] at hm
    rcases hm with hm | hm
    · exact htrap.2.1 m hm
    · rw [mem_createRequestVoteSet_iff] at hm
      rcases hm with ⟨r, _, hne, _, rfl⟩
      exact ⟨hu, hne.symm, by simp [(htrap.1 u hu).1], fun _ _ h => by simp at h,
        fun _ _ _ _ _ h => by simp at h⟩
  | @clientCommand u hu hlead _ _ =>
    exact ((htrap.1 u hu).2.2 hlead).elim
  | @sendAppendEntriesSet u hu hlead _ _ =>
    exact ((htrap.1 u hu).2.2 hlead).elim
  | @advanceCommitIndex u hu hlead _ _ =>
    exact ((htrap.1 u hu).2.2 hlead).elim
  | @receiveStale _ _ _ _ _ _ _ _ =>
    exact ⟨htrap.1, fun m hm => htrap.2.1 m (Finset.mem_of_mem_erase hm), htrap.2.2⟩
  | @receiveRequestVoteHigher u msg t _ _ hu _ _ hmem _ hrpc hgt =>
    have hm := htrap.2.1 msg hmem
    have htm := hm.2.2.1
    rw [hrpc, RPC.term_requestVoteRequest] at htm
    have := (htrap.1 u hu).1
    omega
  | @receiveRequestVoteSame u msg t endIdx endTerm hu _ _ hmem hrec hrpc heq =>
    have hm := htrap.2.1 msg hmem
    have hvf : (s.nodes u).votedFor = some u := (htrap.1 u hu).2.1
    have hne : msg.senderID ≠ u := hrec ▸ hm.2.1
    have hnode : handleRequestVoteSame u (s.nodes u) msg.senderID t endIdx endTerm =
        { s.nodes u with
          replyToBeSent := some ⟨u, .requestVoteResponse t false, msg.senderID⟩ } := by
      rw [handleRequestVoteSame_eq]
      have hdec : decide ((s.nodes u).votedFor = none ∨
          (s.nodes u).votedFor = some msg.senderID) = false := by
        rw [hvf]; simp [hne.symm]
      simp [hdec]
    rw [hnode]
    refine ⟨fun i hi => ?_, fun m hm' => htrap.2.1 m (Finset.mem_of_mem_erase hm'),
      fun i hi m hrm => ?_⟩
    · by_cases hEq : i = u
      · subst hEq; simpa using htrap.1 i hu
      · simpa [Function.update_of_ne hEq] using htrap.1 i hi
    · by_cases hEq : i = u
      · subst hEq; simp only [Function.update_self] at hrm; cases hrm
        exact ⟨hu, hne.symm, by simp [heq, (htrap.1 i hu).1],
          fun _ _ h => (RPC.requestVoteResponse.inj h).2.symm,
          fun _ _ _ _ _ h => by simp at h⟩
      · exact htrap.2.2 i hi m (by simpa [Function.update_of_ne hEq] using hrm)
  | @receiveRequestVoteResponse u msg t granted hu _ _ hmem _ hrpc _ =>
    have hm := htrap.2.1 msg hmem
    have htm := hm.2.2.1
    rw [hrpc, RPC.term_requestVoteResponse] at htm
    have hbf : granted = false := hm.2.2.2.1 t granted hrpc
    have hnotLt : ¬ (s.nodes u).currentTerm < t := by have := (htrap.1 u hu).1; omega
    have hnode : handleRequestVoteResponse cfg (s.nodes u) msg.senderID t granted =
        s.nodes u := by
      rw [handleRequestVoteResponse_eq]; simp [hnotLt, hbf]
    rw [hnode, Function.update_eq_self]
    exact ⟨htrap.1, fun m hm' => htrap.2.1 m (Finset.mem_of_mem_erase hm'), htrap.2.2⟩
  | @receiveAppendEntriesRequest _ msg t pi pt lc es _ _ _ hmem _ hrpc _ =>
    exact ((htrap.2.1 msg hmem).2.2.2.2 t pi pt es lc hrpc).elim
  | @receiveAppendEntriesResponse u msg t matchIdx success hu _ _ hmem _ hrpc _ =>
    have hm := htrap.2.1 msg hmem
    have htm := hm.2.2.1
    rw [hrpc, RPC.term_appendEntriesResponse] at htm
    have hnotLt : ¬ (s.nodes u).currentTerm < t := by have := (htrap.1 u hu).1; omega
    have hnode : handleAppendEntriesResponse (s.nodes u) msg.senderID t success matchIdx =
        s.nodes u := by
      rw [handleAppendEntriesResponse_eq]; simp [hnotLt, (htrap.1 u hu).2.2]
    rw [hnode, Function.update_eq_self]
    exact ⟨htrap.1, fun m hm' => htrap.2.1 m (Finset.mem_of_mem_erase hm'), htrap.2.2⟩
  | @crash u _ hu _ =>
    refine ⟨fun i hi => ?_, htrap.2.1, fun i hi m hrm => ?_⟩
    · by_cases hEq : i = u
      · subst hEq; simp [(htrap.1 i hu).1, (htrap.1 i hu).2.1]
      · simpa [Function.update_of_ne hEq] using htrap.1 i hi
    · by_cases hEq : i = u
      · subst hEq; exact htrap.2.2 i hu m (by simpa using hrm)
      · exact htrap.2.2 i hi m (by simpa [Function.update_of_ne hEq] using hrm)
  | @resume u _ hu _ =>
    refine ⟨fun i hi => ?_, htrap.2.1, fun i hi m hrm => ?_⟩
    · by_cases hEq : i = u
      · subst hEq; simp [(htrap.1 i hu).1, (htrap.1 i hu).2.1]
      · simpa [Function.update_of_ne hEq] using htrap.1 i hi
    · by_cases hEq : i = u
      · subst hEq; simp at hrm
      · exact htrap.2.2 i hi m (by simpa [Function.update_of_ne hEq] using hrm)
  | @lose _ _ _ =>
    exact ⟨htrap.1, fun m hm => htrap.2.1 m (Finset.mem_of_mem_erase hm), htrap.2.2⟩
  | exposeLeader _ _ => exact htrap
  | exposeLog _ _ => exact htrap
  | exposeLogLeader _ _ => exact htrap

private theorem timeout_node_to_max {cfg : RaftConfig} {u : ℕ} (hu : u < cfg.numberOfServers) :
    ∀ m s, (s.nodes u).role ≠ .crashed → (s.nodes u).role ≠ .leader →
      (s.nodes u).currentTerm + (m + 1) = cfg.maxTerm →
      ∃ s', Reachable cfg s s' ∧
        s'.network = s.network ∧
        (∀ j, j ≠ u → s'.nodes j = s.nodes j) ∧
        (s'.nodes u).currentTerm = cfg.maxTerm ∧
        (s'.nodes u).role ≠ .crashed ∧
        (s'.nodes u).role ≠ .leader ∧
        (s'.nodes u).replyToBeSent = none ∧
        (s'.nodes u).votedFor = some u := by
  intro m
  induction m with
  | zero =>
    intro s hnc hnl hsum
    have hstep := RaftStep.timeout (cfg := cfg) (s := s) (id := u) hu hnc hnl (by omega)
    set s₁ : GlobalState :=
      { s with
        nodes := Function.update s.nodes u
          { s.nodes u with
            role := .candidate
            currentTerm := (s.nodes u).currentTerm + 1
            votedFor := some u
            voterLog := {u}
            replyToBeSent := none } }
    exact ⟨s₁, reachable_step hstep, rfl, fun j hj => by simp [s₁, Function.update_of_ne hj],
      by simp [s₁]; omega, by simp [s₁], by simp [s₁], by simp [s₁], by simp [s₁]⟩
  | succ m' ih =>
    intro s hnc hnl hsum
    have hstep := RaftStep.timeout (cfg := cfg) (s := s) (id := u) hu hnc hnl (by omega)
    set s₁ : GlobalState :=
      { s with
        nodes := Function.update s.nodes u
          { s.nodes u with
            role := .candidate
            currentTerm := (s.nodes u).currentTerm + 1
            votedFor := some u
            voterLog := {u}
            replyToBeSent := none } }
    obtain ⟨s', hr', hnet', hoth', htm', hnc', hnl', hnr', hvf'⟩ :=
      ih s₁ (by simp [s₁]) (by simp [s₁]) (by simp [s₁]; omega)
    refine ⟨s', reachable_trans (reachable_step hstep) hr', hnet', fun j hj => ?_,
      htm', hnc', hnl', hnr', hvf'⟩
    rw [hoth' j hj]; simp [s₁, Function.update_of_ne hj]

private theorem reach_deadTrap {cfg : RaftConfig} (hT : 1 ≤ cfg.maxTerm) :
    ∀ k ≤ cfg.numberOfServers, ∃ s, Reachable cfg (initState cfg) s ∧
      s.network = ∅ ∧
      (∀ i < k, (s.nodes i).currentTerm = cfg.maxTerm ∧
        (s.nodes i).votedFor = some i ∧ (s.nodes i).role ≠ .leader ∧
        (s.nodes i).replyToBeSent = none) ∧
      (∀ i, k ≤ i → s.nodes i = initNodeState) := by
  intro k
  induction k with
  | zero =>
    intro _
    exact ⟨initState cfg, reachable_refl _, by simp, fun _ h => by omega, fun _ _ => by simp⟩
  | succ m ih =>
    intro hle
    obtain ⟨s, hr, hnet, hdone, hrest⟩ := ih (by omega)
    have hmInit : s.nodes m = initNodeState := hrest m le_rfl
    obtain ⟨s', hr', hnet', hoth', htm', _, hnl', hnr', hvf'⟩ :=
      timeout_node_to_max (cfg := cfg) (by omega : m < cfg.numberOfServers) (cfg.maxTerm - 1) s
        (by rw [hmInit]; simp) (by rw [hmInit]; simp) (by rw [hmInit]; simp; omega)
    refine ⟨s', reachable_trans hr hr', hnet'.trans hnet, fun i hi => ?_, fun i hi => ?_⟩
    · by_cases hEq : i = m
      · subst hEq; exact ⟨htm', hvf', hnl', hnr'⟩
      · rw [hoth' i hEq]; exact hdone i (by omega)
    · rw [hoth' i (by omega)]; exact hrest i (by omega)

private theorem zeroTermTrap_mTr {cfg : RaftConfig} {s₁ s₂ : GlobalState} {μs : List Action}
    (hT : cfg.maxTerm = 0) (htrap : ZeroTermTrap cfg s₁) (hm : (raftLTS cfg).MTr s₁ μs s₂) :
    ZeroTermTrap cfg s₂ := by
  induction hm with
  | refl => exact htrap
  | stepL hstep _ ih => exact ih (zeroTermTrap_step hT htrap ((raftLTS_tr ..).mp hstep))

private theorem deadTrap_mTr {cfg : RaftConfig} {s₁ s₂ : GlobalState} {μs : List Action}
    (htrap : DeadTrap cfg s₁) (hm : (raftLTS cfg).MTr s₁ μs s₂) :
    DeadTrap cfg s₂ := by
  induction hm with
  | refl => exact htrap
  | stepL hstep _ ih => exact ih (deadTrap_step htrap ((raftLTS_tr ..).mp hstep))

/-- **Failure of Inevitable Leader Election due to Finite `MaxTerm`** (`main.tex:652-655`):
for EVERY configuration `cfg : RaftConfig`, there exists a reachable state from which no leader
can ever be elected (`initState cfg ∉ [true*] ⟨true*⟩ ∃ id t. ⟨exposeLeader(id, t)⟩ true`). -/
theorem not_always_leader_reachable (cfg : RaftConfig) :
    initState cfg ∉ boxStar (raftLTS cfg) (leaderReachableFormula cfg) := by
  intro hall
  rw [mem_boxStar_iff] at hall
  by_cases hT : cfg.maxTerm = 0
  · have hlr := hall [] (initState cfg) LTS.MTr.refl
    rw [mem_leaderReachableFormula_iff] at hlr
    rcases hlr with ⟨μs, s', id1, termx, s'', hm, htr⟩
    have htrap0 : ZeroTermTrap cfg (initState cfg) :=
      ⟨fun _ _ => ⟨by simp, by simp, by simp, by simp⟩, by simp⟩
    have htrap' : ZeroTermTrap cfg s' := zeroTermTrap_mTr hT htrap0 hm
    rw [raftLTS_tr, raftStep_exposeLeader_iff] at htr
    exact (htrap'.1 id1 htr.2.1).2.1 htr.2.2.1
  · obtain ⟨s, ⟨μs₁, hm₁⟩, hnet, hdone, _⟩ :=
      reach_deadTrap (cfg := cfg) (by omega) cfg.numberOfServers le_rfl
    have htrap : DeadTrap cfg s :=
      ⟨fun i hi => ⟨(hdone i hi).1, (hdone i hi).2.1, (hdone i hi).2.2.1⟩,
       fun _ hm => by rw [hnet] at hm; simp at hm,
       fun i hi _ hrep => by rw [(hdone i hi).2.2.2] at hrep; simp at hrep⟩
    have hlr := hall μs₁ s hm₁
    rw [mem_leaderReachableFormula_iff] at hlr
    rcases hlr with ⟨μs₂, s', id1, termx, s'', hm₂, htr⟩
    have htrap' : DeadTrap cfg s' := deadTrap_mTr htrap hm₂
    rw [raftLTS_tr, raftStep_exposeLeader_iff] at htr
    exact (htrap'.1 id1 htr.2.1).2.2 htr.2.2.1

/-- **Arbitrarily Long Leaderless Execution under Crashes** (`main.tex:654`): whenever crashing
is enabled and `0 < numberOfServers`, node `0` can crash and resume arbitrarily many times
(`2 * n` steps), returning to `initState cfg` without any leader ever being elected. -/
theorem leaderless_crash_cycle (cfg : RaftConfig)
    (hcrash : cfg.crashing = true) (hN : 0 < cfg.numberOfServers) (n : ℕ) :
    ∃ μs : List Action, μs.length = 2 * n ∧
      (∀ a ∈ μs, a = .crash ∨ a = .resume) ∧
      (raftLTS cfg).MTr (initState cfg) μs (initState cfg) := by
  have h1 := RaftStep.crash (cfg := cfg) (s := initState cfg) (id := 0) hcrash hN (by simp)
  set sC : GlobalState :=
    { initState cfg with
      nodes := Function.update (initState cfg).nodes 0
        { (initState cfg).nodes 0 with role := .crashed } }
  have h2 := RaftStep.resume (cfg := cfg) (s := sC) (id := 0) hcrash hN (by simp [sC])
  have hback :
      { sC with
        nodes := Function.update sC.nodes 0
          { sC.nodes 0 with
            role := .follower
            commitIndex := 0
            voterLog := ∅
            nextIndex := fun _ => 0
            matchIndex := fun _ => 0
            replyToBeSent := none } } = initState cfg := by
    ext i : 2
    · rfl
    · by_cases hi : i = 0
      · subst hi
        simp only [sC, Function.update_self, initState_nodes]
        ext <;> simp
      · simp [sC, Function.update_of_ne hi]
    · rfl
  rw [hback] at h2
  have hcycle : (raftLTS cfg).MTr (initState cfg) [.crash, .resume] (initState cfg) :=
    LTS.MTr.stepL ((raftLTS_tr ..).mpr h1)
      (LTS.MTr.stepL ((raftLTS_tr ..).mpr h2) LTS.MTr.refl)
  induction n with
  | zero => exact ⟨[], rfl, fun _ h => by simp at h, LTS.MTr.refl⟩
  | succ m ih =>
    rcases ih with ⟨μs, hlen, hact, hm⟩
    refine ⟨[.crash, .resume] ++ μs, by simp [hlen]; omega, fun a ha => ?_, mTr_trans hcycle hm⟩
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with (rfl | rfl) | ha
    · exact Or.inl rfl
    · exact Or.inr rfl
    · exact hact a ha

private theorem lose_all_messages {cfg : RaftConfig} (hlossy : cfg.lossy = true) :
    ∀ (net : Finset NetworkPayload) (s : GlobalState), s.network = net →
      ∃ μs : List Action, μs.length = net.card ∧
        (∀ a ∈ μs, a = .lose) ∧
        (raftLTS cfg).MTr s μs { s with network := ∅ } := by
  classical
  intro net
  induction net using Finset.induction_on with
  | empty =>
    intro s hs
    have hEq : { s with network := ∅ } = s := by cases s; simpa using hs.symm
    rw [hEq]
    exact ⟨[], rfl, fun _ h => by simp at h, LTS.MTr.refl⟩
  | @insert m net' hnotMem ih =>
    intro s hs
    have hstep := RaftStep.lose (cfg := cfg) (s := s) (msg := m) hlossy
      (by rw [hs]; exact Finset.mem_insert_self m net')
    set s₁ : GlobalState := { s with network := s.network.erase m }
    have hs1Net : s₁.network = net' := by
      change s.network.erase m = net'; rw [hs, Finset.erase_insert hnotMem]
    obtain ⟨μs, hlen, hact, hm⟩ := ih s₁ hs1Net
    have hs1Empty : { s₁ with network := ∅ } = { s with network := ∅ } := rfl
    rw [hs1Empty] at hm
    refine ⟨.lose :: μs, by simp [hlen, Finset.card_insert_of_notMem hnotMem],
      fun a ha => ?_, LTS.MTr.stepL ((raftLTS_tr ..).mpr hstep) hm⟩
    rcases List.mem_cons.mp ha with rfl | ha
    · rfl
    · exact hact a ha

/-- **Arbitrarily Long Leaderless Execution under Message Loss** (`main.tex:654`): whenever
message loss is enabled, `2 ≤ numberOfServers ≤ networkSize`, and `1 ≤ maxTerm`, node `0` can
become a candidate and cycle arbitrarily many times (`n` rounds of `sendRPCset` followed by
losing all `N - 1` messages), staying strictly leader-free throughout. -/
theorem leaderless_lossy_cycle (cfg : RaftConfig)
    (hlossy : cfg.lossy = true) (hN : 2 ≤ cfg.numberOfServers)
    (hT : 1 ≤ cfg.maxTerm) (hK : cfg.numberOfServers ≤ cfg.networkSize) (n : ℕ) :
    ∃ s μs, (raftLTS cfg).MTr (initState cfg) [.timeout] s ∧
      (∀ i < cfg.numberOfServers, (s.nodes i).role ≠ .leader) ∧
      μs.length = n * cfg.numberOfServers ∧
      (∀ a ∈ μs, (∃ ps, a = .sendRPCset ps) ∨ a = .lose) ∧
      (raftLTS cfg).MTr s μs s := by
  classical
  have hto := RaftStep.timeout (cfg := cfg) (s := initState cfg) (id := 0)
    (by omega) (by simp) (by simp) (by simp; omega)
  set s₀ : GlobalState :=
    { initState cfg with
      nodes := Function.update (initState cfg).nodes 0
        { (initState cfg).nodes 0 with
          role := .candidate
          currentTerm := (initState cfg).nodes 0 |>.currentTerm |>.succ
          votedFor := some 0
          voterLog := {0}
          replyToBeSent := none } }
  have hs0NoLead : ∀ i < cfg.numberOfServers, (s₀.nodes i).role ≠ .leader := by
    intro i _
    by_cases h0 : i = 0
    · subst h0; simp [s₀]
    · simp [s₀, Function.update_of_ne h0]
  have hsend := RaftStep.sendRequestVoteSet (cfg := cfg) (s := s₀) (id := 0)
    (by omega) (by simp [s₀]) (by simp [s₀]) (by simp [s₀]; omega)
  let rvs := createRequestVoteSet cfg.numberOfServers 0 (s₀.nodes 0).currentTerm
    (s₀.nodes 0).log.length (lastTerm (s₀.nodes 0).log) (s₀.nodes 0).voterLog
  set s₁ : GlobalState := { s₀ with network := s₀.network ∪ rvs }
  have hrvsCard : rvs.card = cfg.numberOfServers - 1 := by
    let f : ℕ → NetworkPayload := fun r => ⟨0, .requestVoteRequest 1 0 0, r⟩
    have hfInj : Function.Injective f := fun x y h => (NetworkPayload.mk.inj h).2.2
    have hEq : rvs = (Finset.range cfg.numberOfServers \ {0}).image f := by
      ext m
      simp only [rvs, s₀, Function.update_self, initState_nodes, initNodeState_currentTerm,
        initNodeState_log, List.length_nil, lastTerm_nil, mem_createRequestVoteSet_iff,
        Finset.mem_image, Finset.mem_sdiff, Finset.mem_range, Finset.mem_singleton, f]
      constructor
      · rintro ⟨r, h1, h2, _, h3⟩; exact ⟨r, ⟨h1, h2⟩, h3.symm⟩
      · rintro ⟨r, ⟨h1, h2⟩, h3⟩; exact ⟨r, h1, h2, h2, h3.symm⟩
    rw [hEq, Finset.card_image_of_injective _ hfInj,
      Finset.card_sdiff_of_subset
        (Finset.singleton_subset_iff.mpr (Finset.mem_range.mpr (by omega))),
      Finset.card_range, Finset.card_singleton]
  have hs1Net : s₁.network = rvs := by simp [s₁, s₀]
  obtain ⟨μsLose, hlenLose, hactLose, hmLose⟩ := lose_all_messages hlossy rvs s₁ hs1Net
  have hs1Back : { s₁ with network := ∅ } = s₀ := by
    ext : 1 <;> simp [s₁, s₀]
  rw [hs1Back] at hmLose
  have hround : (raftLTS cfg).MTr s₀ (.sendRPCset rvs :: μsLose) s₀ :=
    LTS.MTr.stepL ((raftLTS_tr ..).mpr hsend) hmLose
  have hroundLen : (.sendRPCset rvs :: μsLose).length = cfg.numberOfServers := by
    simp [hlenLose, hrvsCard]; omega
  refine ⟨s₀, ?_⟩
  suffices hloop : ∀ k, ∃ μs, μs.length = k * cfg.numberOfServers ∧
      (∀ a ∈ μs, (∃ ps, a = .sendRPCset ps) ∨ a = .lose) ∧
      (raftLTS cfg).MTr s₀ μs s₀ by
    obtain ⟨μs, hlen, hact, hm⟩ := hloop n
    exact ⟨μs, LTS.MTr.stepL ((raftLTS_tr ..).mpr hto) LTS.MTr.refl, hs0NoLead, hlen, hact, hm⟩
  intro k
  induction k with
  | zero => exact ⟨[], by simp, fun _ h => by simp at h, LTS.MTr.refl⟩
  | succ m ih =>
    obtain ⟨μs, hlen, hact, hm⟩ := ih
    refine ⟨(.sendRPCset rvs :: μsLose) ++ μs, by
      rw [List.length_append, hroundLen, hlen, Nat.succ_mul, Nat.add_comm],
      fun a ha => ?_, mTr_trans hround hm⟩
    rw [List.mem_append, List.mem_cons] at ha
    rcases ha with (rfl | haL) | haM
    · exact Or.inl ⟨rvs, rfl⟩
    · exact Or.inr (hactLose a haL)
    · exact hact a haM

end Papers.arxiv_2403_18916
