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

import Mathlib.Data.Finset.Card

/-!
# Raft Inductive Safety Invariants and Leader Completeness

This module defines the stratified history-indexed safety invariants (`CoreInv`) for the
Raft protocol modelled in `Defs.lean` (`arXiv:2403.18916`, Section 2–3), proves that
`CoreInv` implies Leader Completeness by strong induction on terms
(`leader_completeness_of_coreInv`), and establishes factored single-node update lemmas used
by `SafetyStep.lean`.

## Main definitions

- `HasPrefix`, `LogTermMono`, `LogUpperTerm`, `LogStrictUpperTerm`: structural log predicates.
- `ProofHistory`, `HistExtends`: proof-level execution history tracking per-term votes,
  elected leaders, leader logs, and replication acknowledgements without modifying `GlobalState`.
- `CoreInv`: inductive core invariant independent of `commitIndex`.

## Main results

- `coreInv_init`: `CoreInv` holds at `initState cfg`.
- `leader_completeness_of_coreInv`: any quorum-replicated current-term prefix is preserved
  in every leader's log for all strictly higher terms.
- `coreInv_update_node_same_hist`, `coreInv_update_vote`: factored single-node update lemmas.
-/

public section

namespace Papers.arxiv_2403_18916

open Cslib

/-! ## Log and Prefix Helpers -/

/-- Logs `l₁` and `l₂` both have length at least `k` and agree on their first `k` entries. -/
@[expose] def HasPrefix (l₁ l₂ : LogType) (k : ℕ) : Prop :=
  k ≤ l₁.length ∧ k ≤ l₂.length ∧ l₁.take k = l₂.take k

/-- Reflexivity of `HasPrefix` for `k ≤ l.length`. -/
theorem hasPrefix_refl {l : LogType} {k : ℕ} (hk : k ≤ l.length) :
    HasPrefix l l k := ⟨hk, hk, rfl⟩

/-- Symmetry of `HasPrefix`. -/
theorem hasPrefix_symm {l₁ l₂ : LogType} {k : ℕ} (h : HasPrefix l₁ l₂ k) :
    HasPrefix l₂ l₁ k := ⟨h.2.1, h.1, h.2.2.symm⟩

/-- Transitivity of `HasPrefix`. -/
theorem hasPrefix_trans {l₁ l₂ l₃ : LogType} {k : ℕ}
    (h₁ : HasPrefix l₁ l₂ k) (h₂ : HasPrefix l₂ l₃ k) : HasPrefix l₁ l₃ k :=
  ⟨h₁.1, h₂.2.1, h₁.2.2.trans h₂.2.2⟩

/-- Prefix agreement at length `k` restricts to any smaller length `j ≤ k`. -/
theorem hasPrefix_mono {l₁ l₂ : LogType} {j k : ℕ}
    (hjk : j ≤ k) (h : HasPrefix l₁ l₂ k) : HasPrefix l₁ l₂ j := by
  refine ⟨le_trans hjk h.1, le_trans hjk h.2.1, ?_⟩
  have h1 := congrArg (List.take j) h.2.2
  simp only [List.take_take, Nat.min_eq_left hjk] at h1
  exact h1

/-- Elementwise equality below `k` from `HasPrefix l₁ l₂ k`. -/
theorem hasPrefix_getElem {l₁ l₂ : LogType} {k i : ℕ}
    (h : HasPrefix l₁ l₂ k) (hi : i < k) :
    l₁[i]'(Nat.lt_of_lt_of_le hi h.1) = l₂[i]'(Nat.lt_of_lt_of_le hi h.2.1) := by
  have h1 : (l₁.take k)[i]'(by simp [h.1, hi]) = (l₂.take k)[i]'(by simp [h.2.1, hi]) := by
    simp [h.2.2]
  simpa [List.getElem_take] using h1

/-- Appending entries on the right preserves `HasPrefix`. -/
theorem hasPrefix_append_right {l₁ l₂ l₃ : LogType} {k : ℕ}
    (h : HasPrefix l₁ l₂ k) : HasPrefix l₁ (l₂ ++ l₃) k := by
  refine ⟨h.1, Nat.le_trans h.2.1 (by simp), ?_⟩
  rw [List.take_append_of_le_length h.2.1]
  exact h.2.2

/-- A prefix `l.take m` agrees with `l` up to any `k ≤ m ≤ l.length`. -/
theorem hasPrefix_take_left {l : LogType} {m k : ℕ}
    (hkm : k ≤ m) (hm : m ≤ l.length) : HasPrefix (l.take m) l k := by
  refine ⟨by simp [hm, hkm], le_trans hkm hm, ?_⟩
  rw [List.take_take, Nat.min_eq_left hkm]

/-- List prefix `l₁ <+: l₂` yields `HasPrefix l₁ l₂ l₁.length`. -/
theorem hasPrefix_of_isPrefix {l₁ l₂ : LogType} (h : l₁ <+: l₂) :
    HasPrefix l₁ l₂ l₁.length := by
  rcases h with ⟨t, rfl⟩
  exact hasPrefix_append_right (hasPrefix_refl le_rfl)

/-- Every entry in `l` has positive term and entry terms are monotonically non-decreasing. -/
@[expose] def LogTermMono (l : LogType) : Prop :=
  (∀ i j (hj : j < l.length) (hij : i ≤ j),
    (l[i]'(Nat.lt_of_le_of_lt hij hj)).term ≤ (l[j]'hj).term) ∧
    (∀ e ∈ l, 0 < e.term)

/-- Every entry in `l` has term at most `t`. -/
@[expose] def LogUpperTerm (l : LogType) (t : ℕ) : Prop :=
  ∀ e ∈ l, e.term ≤ t

/-- Every entry in `l` has term strictly less than `t`. -/
@[expose] def LogStrictUpperTerm (l : LogType) (t : ℕ) : Prop :=
  ∀ e ∈ l, e.term < t

/-- The empty log satisfies `LogTermMono`. -/
theorem logTermMono_nil : LogTermMono [] := by
  refine ⟨fun _ _ hj _ => by simp at hj, fun _ he => by simp at he⟩

/-- Taking a prefix preserves `LogTermMono`. -/
theorem logTermMono_take {l : LogType} (h : LogTermMono l) (n : ℕ) :
    LogTermMono (l.take n) := by
  refine ⟨fun i j hj hij => ?_, fun e he => h.2 e (List.mem_of_mem_take he)⟩
  have hjn : j < n ∧ j < l.length := by rw [List.length_take] at hj; omega
  simp only [List.getElem_take]
  exact h.1 i j hjn.2 hij

/-- Appending an entry whose term dominates all existing entries preserves `LogTermMono`. -/
theorem logTermMono_append_singleton {l : LogType} {e : LogEntry}
    (hm : LogTermMono l) (hu : LogUpperTerm l e.term) (hpos : 0 < e.term) :
    LogTermMono (l ++ [e]) := by
  constructor
  · intro i j hj hij
    rw [List.length_append, List.length_singleton] at hj
    by_cases hjlt : j < l.length
    · have hilt : i < l.length := Nat.lt_of_le_of_lt hij hjlt
      rw [List.getElem_append_left hilt, List.getElem_append_left hjlt]
      exact hm.1 i j hjlt hij
    · have hjeq : j = l.length := by omega
      subst hjeq
      rw [List.getElem_append_right le_rfl]
      simp only [Nat.sub_self, List.getElem_singleton]
      by_cases hilt : i < l.length
      · rw [List.getElem_append_left hilt]
        exact hu _ (List.getElem_mem hilt)
      · have hieq : i = l.length := by omega
        subst hieq; simp
  · intro x hx
    simp only [List.mem_append, List.mem_singleton] at hx
    rcases hx with hx | rfl
    · exact hm.2 x hx
    · exact hpos

/-- In a `LogTermMono` log, every entry's term is at most `lastTerm l`. -/
theorem logTermMono_lastTerm_ge {l : LogType} {k : ℕ}
    (hm : LogTermMono l) (hk : k < l.length) :
    (l[k]'hk).term ≤ lastTerm l := by
  have hne : l ≠ [] := by intro h; subst h; simp at hk
  rw [lastTerm_eq_getLast hne]
  exact hm.1 k (l.length - 1) (by omega) (by omega)

/-- Weakening the upper bound in `LogUpperTerm`. -/
theorem logUpperTerm_mono {l : LogType} {t₁ t₂ : ℕ}
    (h : LogUpperTerm l t₁) (hle : t₁ ≤ t₂) : LogUpperTerm l t₂ :=
  fun e he => le_trans (h e he) hle

/-- Taking a prefix preserves `LogUpperTerm`. -/
theorem logUpperTerm_take {l : LogType} {t : ℕ}
    (h : LogUpperTerm l t) (n : ℕ) : LogUpperTerm (l.take n) t :=
  fun e he => h e (List.mem_of_mem_take he)

/-- Under `LogStrictUpperTerm l t` with `0 < t`, `lastTerm l < t`. -/
theorem lastTerm_lt_of_strict {l : LogType} {t : ℕ} (ht : 0 < t)
    (hs : LogStrictUpperTerm l t) : lastTerm l < t := by
  by_cases hne : l = []
  · subst hne; simpa
  · rw [lastTerm_eq_getLast hne]
    exact hs _ (List.getElem_mem _)

/-! ## Proof History and Core Inductive Invariant -/

/-- Auxiliary proof history tracking per-term votes, candidate logs, elected leaders,
election quorums, leader logs, and replication acknowledgements along a Raft execution. -/
structure ProofHistory where
  /-- Write-once record of which candidate server `v` voted for in term `t`. -/
  votedIn : ℕ → ℕ → Option ℕ
  /-- Records that server `v` voted for `c` in term `t` before any leader was elected in `t`. -/
  votedBeforeElection : ℕ → ℕ → ℕ → Bool
  /-- Write-once log snapshot of candidate `c` when it timed out into term `t`. -/
  candLog : ℕ → ℕ → Option LogType
  /-- Write-once unique leader elected in term `t`. -/
  electedLeader : ℕ → Option ℕ
  /-- Majority quorum that elected the leader of term `t`. -/
  electionQuorum : ℕ → Finset ℕ
  /-- Monotonically appended log of the leader of term `t`. -/
  leaderLog : ℕ → LogType
  /-- Maximum 1-indexed prefix length server `v` has acknowledged in term `t`. -/
  ackedInTerm : ℕ → ℕ → ℕ

/-- Initial empty proof history corresponding to `initState`. -/
@[expose] def initHistory : ProofHistory where
  votedIn := fun _ _ => none
  votedBeforeElection := fun _ _ _ => false
  candLog := fun _ _ => none
  electedLeader := fun _ => none
  electionQuorum := fun _ => ∅
  leaderLog := fun _ => []
  ackedInTerm := fun _ _ => 0

/-- Monotonicity relation between successive proof histories along an execution. -/
@[expose] def HistExtends (h₁ h₂ : ProofHistory) : Prop :=
  (∀ t v c, h₁.votedIn t v = some c → h₂.votedIn t v = some c) ∧
  (∀ t v c, h₁.votedBeforeElection t v c = true → h₂.votedBeforeElection t v c = true) ∧
  (∀ t c L, h₁.candLog t c = some L → h₂.candLog t c = some L) ∧
  (∀ t c, h₁.electedLeader t = some c → h₂.electedLeader t = some c) ∧
  (∀ t, h₁.electedLeader t ≠ none → h₂.electionQuorum t = h₁.electionQuorum t) ∧
  (∀ t, h₁.leaderLog t <+: h₂.leaderLog t) ∧
  (∀ t v, h₁.ackedInTerm t v ≤ h₂.ackedInTerm t v)

/-- Reflexivity of `HistExtends`. -/
theorem histExtends_refl (h : ProofHistory) : HistExtends h h :=
  ⟨fun _ _ _ x => x, fun _ _ _ x => x, fun _ _ _ x => x, fun _ _ x => x,
   fun _ _ => rfl, fun _ => List.prefix_refl _, fun _ _ => le_rfl⟩

/-- Transitivity of `HistExtends`. -/
theorem histExtends_trans {h₁ h₂ h₃ : ProofHistory}
    (h12 : HistExtends h₁ h₂) (h23 : HistExtends h₂ h₃) : HistExtends h₁ h₃ := by
  refine ⟨fun t v c hx => h23.1 t v c (h12.1 t v c hx),
    fun t v c hx => h23.2.1 t v c (h12.2.1 t v c hx),
    fun t c L hx => h23.2.2.1 t c L (h12.2.2.1 t c L hx),
    fun t c hx => h23.2.2.2.1 t c (h12.2.2.2.1 t c hx),
    ?_, fun t => (h12.2.2.2.2.2.1 t).trans (h23.2.2.2.2.2.1 t),
    fun t v => le_trans (h12.2.2.2.2.2.2 t v) (h23.2.2.2.2.2.2 t v)⟩
  intro t hne
  have hne2 : h₂.electedLeader t ≠ none := by
    cases hEq : h₁.electedLeader t with
    | none => exact (hne hEq).elim
    | some c => rw [h12.2.2.2.1 t c hEq]; simp
  rw [h23.2.2.2.2.1 t hne2, h12.2.2.2.2.1 t hne]

/-- Every entry `l[k]` of `l` with term `t` matches the prefix `0 .. k` of `h.leaderLog t`. -/
@[expose] def LogMatchesLeader (l : LogType) (h : ProofHistory) : Prop :=
  ∀ k (hk : k < l.length),
    let t := (l[k]'hk).term
    h.electedLeader t ≠ none ∧ HasPrefix l (h.leaderLog t) (k + 1)

/-- The empty log satisfies `LogMatchesLeader`. -/
theorem logMatchesLeader_nil (h : ProofHistory) : LogMatchesLeader [] h := by
  intro _ hk; simp at hk

/-- Taking a prefix preserves `LogMatchesLeader`. -/
theorem logMatchesLeader_take {l : LogType} {h : ProofHistory}
    (hm : LogMatchesLeader l h) (n : ℕ) : LogMatchesLeader (l.take n) h := by
  intro k hk
  have hkn : k < n ∧ k < l.length := by rw [List.length_take] at hk; omega
  have hml := hm k hkn.2
  simp only [List.getElem_take]
  refine ⟨hml.1, hasPrefix_trans ⟨?_, hkn.2, ?_⟩ hml.2⟩
  · rw [List.length_take]; omega
  · rw [List.take_take, Nat.min_eq_left (by omega)]

/-- Extending `h₁` to `h₂` preserves `LogMatchesLeader`. -/
theorem logMatchesLeader_of_histExtends {l : LogType} {h₁ h₂ : ProofHistory}
    (hm : LogMatchesLeader l h₁) (hext : HistExtends h₁ h₂) : LogMatchesLeader l h₂ := by
  intro k hk
  obtain ⟨hne, hp⟩ := hm k hk
  cases hEq : h₁.electedLeader (l[k]'hk).term with
  | none => exact (hne hEq).elim
  | some c =>
    refine ⟨by rw [hext.2.2.2.1 _ c hEq]; simp, ?_⟩
    rcases hext.2.2.2.2.2.1 (l[k]'hk).term with ⟨sfx, hsfx⟩
    rw [← hsfx]
    exact hasPrefix_append_right hp

/-- Pre-election log-up-to-dateness condition linking a voter's earlier term-`t₁` prefix `k`
to a candidate `c` that received its vote in term `t₂ > t₁`. -/
@[expose] def PreVoteLogCond (h : ProofHistory) (t₂ c t₁ k : ℕ) : Prop :=
  (∃ L, h.candLog t₂ c = some L ∧ (t₁ < lastTerm L ∨ (lastTerm L = t₁ ∧ k ≤ L.length))) ∨
  (∃ t', t₁ < t' ∧ t' < t₂ ∧ h.electedLeader t' ≠ none ∧
    ¬HasPrefix (h.leaderLog t') (h.leaderLog t₁) k)

/-- Validity invariant for every message in `s.network` or pending in `replyToBeSent`. -/
@[expose] def MsgValid (cfg : RaftConfig) (h : ProofHistory) (msg : NetworkPayload) : Prop :=
  msg.senderID < cfg.numberOfServers ∧
  msg.receiverID < cfg.numberOfServers ∧
  msg.senderID ≠ msg.receiverID ∧
  msg.rpc.term ≤ cfg.maxTerm ∧
  match msg.rpc with
  | .requestVoteRequest t endIdx endTerm =>
    0 < t ∧ ∃ L, h.candLog t msg.senderID = some L ∧ endIdx = L.length ∧ endTerm = lastTerm L
  | .requestVoteResponse t granted =>
    granted = true →
      h.votedIn t msg.senderID = some msg.receiverID ∧
      (h.electedLeader t = none → h.votedBeforeElection t msg.senderID msg.receiverID = true)
  | .appendEntriesRequest t prevIdx prevTerm entries leaderCommit =>
    0 < t ∧
    h.electedLeader t = some msg.senderID ∧
    prevIdx + entries.length ≤ (h.leaderLog t).length ∧
    (0 < prevIdx → prevTerm = getTerm (h.leaderLog t) prevIdx) ∧
    (entries = [] ∨ ∃ e, entries = [e] ∧ (h.leaderLog t)[prevIdx]? = some e) ∧
    leaderCommit ≤ prevIdx + entries.length
  | .appendEntriesResponse t success matchIdx =>
    success = true → matchIdx ≤ h.ackedInTerm t msg.senderID

/-- Extending `h₁` to `h₂` preserves `MsgValid`. -/
theorem msgValid_of_histExtends {cfg : RaftConfig} {h₁ h₂ : ProofHistory}
    {msg : NetworkPayload} (hv : MsgValid cfg h₁ msg) (hext : HistExtends h₁ h₂) :
    MsgValid cfg h₂ msg := by
  rcases hv with ⟨hs, hr, hne, htm, hbody⟩
  refine ⟨hs, hr, hne, htm, ?_⟩
  cases hrpc : msg.rpc with
  | requestVoteRequest t endIdx endTerm =>
    rw [hrpc] at hbody
    rcases hbody with ⟨ht, L, hL, hlen, hlt⟩
    exact ⟨ht, L, hext.2.2.1 t msg.senderID L hL, hlen, hlt⟩
  | requestVoteResponse t granted =>
    rw [hrpc] at hbody
    intro hg
    obtain ⟨hvot, hpre⟩ := hbody hg
    refine ⟨hext.1 t msg.senderID msg.receiverID hvot, fun hnone2 => ?_⟩
    have hnone1 : h₁.electedLeader t = none := by
      cases hEq : h₁.electedLeader t with
      | none => rfl
      | some c => rw [hext.2.2.2.1 t c hEq] at hnone2; simp at hnone2
    exact hext.2.1 t msg.senderID msg.receiverID (hpre hnone1)
  | appendEntriesRequest t prevIdx prevTerm entries leaderCommit =>
    rw [hrpc] at hbody
    rcases hbody with ⟨ht, hel, hlen, hpt, hent, hlc⟩
    rcases hext.2.2.2.2.2.1 t with ⟨sfx, hsfx⟩
    refine ⟨ht, hext.2.2.2.1 t msg.senderID hel, ?_, ?_, ?_, hlc⟩
    · rw [← hsfx, List.length_append]; omega
    · intro hpos
      rw [hpt hpos, getTerm_of_pos_le hpos (by omega),
        getTerm_of_pos_le hpos (by rw [← hsfx, List.length_append]; omega)]
      have h1 : (h₂.leaderLog t)[prevIdx - 1]'(by rw [← hsfx, List.length_append]; omega) =
          (h₁.leaderLog t)[prevIdx - 1]'(by omega) := by
        simp [← hsfx, List.getElem_append_left (by omega : prevIdx - 1 < (h₁.leaderLog t).length)]
      rw [h1]
    · rcases hent with rfl | ⟨e, rfl, hget⟩
      · exact Or.inl rfl
      · right
        refine ⟨e, rfl, ?_⟩
        rw [← hsfx, List.getElem?_append_left (by simp at hlen; omega)]
        exact hget
  | appendEntriesResponse t success matchIdx =>
    rw [hrpc] at hbody
    intro hsuc
    exact le_trans (hbody hsuc) (hext.2.2.2.2.2.2 t msg.senderID)

/-- A 1-indexed entry `c` of term `t` is quorum-replicated if `leaderLog t` has term `t` at
index `c` and at least `majority n` servers have acknowledged index `c` in term `t`. -/
@[expose] def IsQuorumReplicated (n : ℕ) (h : ProofHistory) (t c : ℕ) : Prop :=
  h.electedLeader t ≠ none ∧
  0 < c ∧ c ≤ (h.leaderLog t).length ∧
  getTerm (h.leaderLog t) c = t ∧
  majority n ≤ ((Finset.range n).filter (fun v => c ≤ h.ackedInTerm t v)).card

/-- Extending `h₁` to `h₂` preserves `IsQuorumReplicated`. -/
theorem isQuorumReplicated_of_histExtends {n : ℕ} {h₁ h₂ : ProofHistory} {t c : ℕ}
    (hq : IsQuorumReplicated n h₁ t c) (hext : HistExtends h₁ h₂) :
    IsQuorumReplicated n h₂ t c := by
  rcases hq with ⟨hne, hpos, hle, hgt, hcard⟩
  cases hEq : h₁.electedLeader t with
  | none => exact (hne hEq).elim
  | some lead =>
    rcases hext.2.2.2.2.2.1 t with ⟨sfx, hsfx⟩
    refine ⟨by rw [hext.2.2.2.1 t lead hEq]; simp, hpos,
      by rw [← hsfx, List.length_append]; omega, ?_, ?_⟩
    · rw [getTerm_of_pos_le hpos (by rw [← hsfx, List.length_append]; omega)]
      have hidx : c - 1 < (h₁.leaderLog t).length := by omega
      have h1 : (h₂.leaderLog t)[c - 1]'(by rw [← hsfx, List.length_append]; omega) =
          (h₁.leaderLog t)[c - 1]'hidx := by
        simp [← hsfx, List.getElem_append_left hidx]
      rw [h1, ← getTerm_of_pos_le hpos hle, hgt]
    · refine le_trans hcard (Finset.card_le_card ?_)
      intro v hv
      simp only [Finset.mem_filter] at hv ⊢
      exact ⟨hv.1, le_trans hv.2 (hext.2.2.2.2.2.2 t v)⟩

/-- Layer-1 inductive invariant relating a Raft `GlobalState` to its `ProofHistory` without
referencing `commitIndex`. -/
structure CoreInv (cfg : RaftConfig) (s : GlobalState) (h : ProofHistory) : Prop where
  /-- Every server's current term is bounded by `cfg.maxTerm`. -/
  term_le_max : ∀ i < cfg.numberOfServers, (s.nodes i).currentTerm ≤ cfg.maxTerm
  /-- A server's current `votedFor` agrees with `h.votedIn`. -/
  voted_cur : ∀ i < cfg.numberOfServers, ∀ c,
    (s.nodes i).votedFor = some c → h.votedIn (s.nodes i).currentTerm i = some c
  /-- An unvoted server in its current term has `h.votedIn = none`. -/
  voted_none : ∀ i < cfg.numberOfServers,
    (s.nodes i).votedFor = none → h.votedIn (s.nodes i).currentTerm i = none
  /-- No server has voted in any term strictly above its `currentTerm`. -/
  voted_future : ∀ i < cfg.numberOfServers, ∀ t,
    (s.nodes i).currentTerm < t → h.votedIn t i = none
  /-- No server ever votes in term `0`. -/
  voted_zero : ∀ i < cfg.numberOfServers, h.votedIn 0 i = none
  /-- Any vote recorded before an election in term `t` is tracked in `votedBeforeElection`. -/
  voted_preElection : ∀ t v c, h.votedIn t v = some c →
    h.electedLeader t = none → h.votedBeforeElection t v c = true
  /-- Every `votedBeforeElection` entry corresponds to a valid server and `votedIn`. -/
  votedBefore_eq : ∀ t v c, h.votedBeforeElection t v c = true →
    v < cfg.numberOfServers ∧ h.votedIn t v = some c
  /-- Every candidate has positive term, recorded `candLog`, and is not yet elected in that term. -/
  cand_eq : ∀ i < cfg.numberOfServers, (s.nodes i).role = .candidate →
    0 < (s.nodes i).currentTerm ∧ h.candLog (s.nodes i).currentTerm i = some (s.nodes i).log ∧
      h.electedLeader (s.nodes i).currentTerm ≠ some i
  /-- Structural properties of every recorded candidate log. -/
  cand_prop : ∀ t c L, h.candLog t c = some L →
    0 < t ∧ t ≤ cfg.maxTerm ∧ c < cfg.numberOfServers ∧ h.votedIn t c = some c ∧
      LogTermMono L ∧ LogMatchesLeader L h ∧ LogStrictUpperTerm L t
  /-- Every voter in a candidate's `voterLog` voted for that candidate in that term. -/
  voterLog_ok : ∀ c < cfg.numberOfServers, (s.nodes c).role = .candidate →
    ∀ v ∈ (s.nodes c).voterLog,
      v < cfg.numberOfServers ∧ h.votedIn (s.nodes c).currentTerm v = some c ∧
      (h.electedLeader (s.nodes c).currentTerm = none →
        h.votedBeforeElection (s.nodes c).currentTerm v c = true)
  /-- Properties of every elected leader and its election quorum. -/
  elected_prop : ∀ t c, h.electedLeader t = some c →
    0 < t ∧ t ≤ cfg.maxTerm ∧ c < cfg.numberOfServers ∧
      t ≤ (s.nodes c).currentTerm ∧
      h.electionQuorum t ⊆ Finset.range cfg.numberOfServers ∧
      majority cfg.numberOfServers ≤ (h.electionQuorum t).card ∧
      (∀ v ∈ h.electionQuorum t, h.votedIn t v = some c ∧ h.votedBeforeElection t v c = true) ∧
      (∃ L, h.candLog t c = some L ∧ L <+: h.leaderLog t)
  /-- Active leaders match `electedLeader`, `leaderLog`, and `ackedInTerm`. -/
  leader_eq : ∀ i < cfg.numberOfServers, (s.nodes i).role = .leader →
    h.electedLeader (s.nodes i).currentTerm = some i ∧
      (s.nodes i).log = h.leaderLog (s.nodes i).currentTerm ∧
      (∀ j, 1 ≤ (s.nodes i).nextIndex j ∧ (s.nodes i).nextIndex j ≤ (s.nodes i).log.length + 1) ∧
      (s.nodes i).matchIndex i = 0 ∧
      (∀ j < cfg.numberOfServers,
        (s.nodes i).matchIndex j ≤ h.ackedInTerm (s.nodes i).currentTerm j)
  /-- Structural properties of `h.leaderLog`. -/
  leaderLog_prop : ∀ t,
    (h.electedLeader t = none → h.leaderLog t = []) ∧
      LogTermMono (h.leaderLog t) ∧
      LogMatchesLeader (h.leaderLog t) h ∧
      LogUpperTerm (h.leaderLog t) t ∧
      (∀ c, h.electedLeader t = some c → h.ackedInTerm t c = (h.leaderLog t).length)
  /-- Structural properties of every server's local log. -/
  node_log_prop : ∀ i < cfg.numberOfServers,
    LogTermMono (s.nodes i).log ∧ LogMatchesLeader (s.nodes i).log h ∧
      LogUpperTerm (s.nodes i).log (s.nodes i).currentTerm
  /-- Bounds on every positive `ackedInTerm` entry. -/
  acked_prop : ∀ t v, 0 < h.ackedInTerm t v →
    v < cfg.numberOfServers ∧ h.electedLeader t ≠ none ∧
      h.ackedInTerm t v ≤ (h.leaderLog t).length ∧ t ≤ (s.nodes v).currentTerm
  /-- Acknowledged prefix persistence unless overwritten by a conflicting higher-term leader. -/
  log_preserved : ∀ v < cfg.numberOfServers, ∀ t₁ k,
    0 < k → k ≤ h.ackedInTerm t₁ v → k ≤ (h.leaderLog t₁).length →
      getTerm (h.leaderLog t₁) k = t₁ →
      HasPrefix (s.nodes v).log (h.leaderLog t₁) k ∨
      ∃ t', t₁ < t' ∧ t' ≤ (s.nodes v).currentTerm ∧ h.electedLeader t' ≠ none ∧
        ¬HasPrefix (h.leaderLog t') (h.leaderLog t₁) k
  /-- Pre-election vote up-to-dateness invariant enabling strong induction for Leader
  Completeness. -/
  preVote_ok : ∀ t₂ v c, h.votedBeforeElection t₂ v c = true →
    ∀ t₁ < t₂, ∀ k, 0 < k → k ≤ h.ackedInTerm t₁ v → k ≤ (h.leaderLog t₁).length →
      getTerm (h.leaderLog t₁) k = t₁ →
      PreVoteLogCond h t₂ c t₁ k
  /-- Every message in `s.network` satisfies `MsgValid`. -/
  net_valid : ∀ msg ∈ s.network, MsgValid cfg h msg
  /-- Every pending `replyToBeSent` satisfies `MsgValid`. -/
  reply_valid : ∀ i < cfg.numberOfServers, ∀ msg,
    (s.nodes i).replyToBeSent = some msg → MsgValid cfg h msg

/-- Any server that has voted in term `t` has `currentTerm ≥ t`. -/
theorem coreInv_voted_le_term {cfg : RaftConfig} {s : GlobalState} {h : ProofHistory}
    (inv : CoreInv cfg s h) {t v c : ℕ} (hv : v < cfg.numberOfServers)
    (hvt : h.votedIn t v = some c) : t ≤ (s.nodes v).currentTerm := by
  by_contra hlt
  have hnone := inv.voted_future v hv t (by omega)
  rw [hnone] at hvt
  simp at hvt

/-- `CoreInv` holds at `initState cfg` with `initHistory`. -/
theorem coreInv_init (cfg : RaftConfig) :
    CoreInv cfg (initState cfg) initHistory where
  term_le_max _ _ := by simp
  voted_cur _ _ _ h := by simp at h
  voted_none _ _ _ := rfl
  voted_future _ _ _ _ := rfl
  voted_zero _ _ := rfl
  voted_preElection _ _ _ h := by simp [initHistory] at h
  votedBefore_eq _ _ _ h := by simp [initHistory] at h
  cand_eq _ _ h := by simp at h
  cand_prop _ _ _ h := by simp [initHistory] at h
  voterLog_ok _ _ h := by simp at h
  elected_prop _ _ h := by simp [initHistory] at h
  leader_eq _ _ h := by simp at h
  leaderLog_prop _ := ⟨fun _ => rfl, logTermMono_nil, logMatchesLeader_nil _,
    fun _ h => by simp [initHistory] at h, fun _ h => by simp [initHistory] at h⟩
  node_log_prop _ _ := by
    simp only [initState_nodes, initNodeState_log]
    exact ⟨logTermMono_nil, logMatchesLeader_nil _, fun _ h => by simp at h⟩
  acked_prop _ _ h := by dsimp [initHistory] at h; omega
  log_preserved _ _ _ _ hk ha := by dsimp [initHistory] at ha; omega
  preVote_ok _ _ _ h := by simp [initHistory] at h
  net_valid _ h := by simp at h
  reply_valid _ _ _ h := by simp at h

/-! ## Leader Completeness Derived from `CoreInv` (Strong Induction on Term) -/

/-- **Structural Leader Completeness**: under `CoreInv`, any prefix up to a quorum-replicated
entry of term `t₁` is a prefix of `h.leaderLog t₂` for every higher term `t₂ > t₁` in which
a leader is elected. -/
theorem leader_completeness_of_coreInv {cfg : RaftConfig} {s : GlobalState}
    {h : ProofHistory} (inv : CoreInv cfg s h) {t₁ k : ℕ}
    (hq : IsQuorumReplicated cfg.numberOfServers h t₁ k) :
    ∀ t₂, t₁ < t₂ → h.electedLeader t₂ ≠ none →
      HasPrefix (h.leaderLog t₂) (h.leaderLog t₁) k := by
  intro t₂
  induction t₂ using Nat.strong_induction_on with
  | _ t₂ ih =>
    intro hlt hne2
    cases hEq2 : h.electedLeader t₂ with
    | none => exact (hne2 hEq2).elim
    | some c =>
      obtain ⟨_, _, _, _, hQsub, hQcard, hQvotes, L, hcandL, hLpref⟩ := inv.elected_prop t₂ c hEq2
      obtain ⟨_, hkpos, hkle, hgt1, hQ1card⟩ := hq
      let Q₁ := (Finset.range cfg.numberOfServers).filter (fun v => k ≤ h.ackedInTerm t₁ v)
      have hQ1sub : Q₁ ⊆ Finset.range cfg.numberOfServers := Finset.filter_subset _ _
      obtain ⟨v, hv⟩ := majority_inter_nonempty hQ1sub hQsub hQ1card hQcard
      rw [Finset.mem_inter] at hv
      have hv1 : k ≤ h.ackedInTerm t₁ v := (Finset.mem_filter.mp hv.1).2
      have hvPre : h.votedBeforeElection t₂ v c = true := (hQvotes v hv.2).2
      have hcond := inv.preVote_ok t₂ v c hvPre t₁ hlt k hkpos hv1 hkle hgt1
      rcases hcond with ⟨L', hcandL', hup⟩ | ⟨t', ht1', ht2', hne', hnot⟩
      · rw [hcandL] at hcandL'
        cases hcandL'
        obtain ⟨_, _, _, _, _, hLmatch, hLstrict⟩ := inv.cand_prop t₂ c L hcandL
        have hLpref_t₁ : HasPrefix L (h.leaderLog t₁) k := by
          rcases hup with hltLast | ⟨heqLast, hlenGe⟩
          · have hneL : L ≠ [] := by intro hnil; subst hnil; simp at hltLast
            let t' := lastTerm L
            have ht'lt2 : t' < t₂ := lastTerm_lt_of_strict (by omega) hLstrict
            have hlastIdx : L.length - 1 < L.length := by
              have := List.length_pos_of_ne_nil hneL; omega
            have hlastTermEq : (L[L.length - 1]'hlastIdx).term = t' :=
              (lastTerm_eq_getLast hneL).symm
            have hml := hLmatch (L.length - 1) hlastIdx
            rw [hlastTermEq] at hml
            have hSubEq : L.length - 1 + 1 = L.length := by omega
            rw [hSubEq] at hml
            have hlt'pref : HasPrefix (h.leaderLog t') (h.leaderLog t₁) k :=
              ih t' ht'lt2 hltLast hml.1
            have hk_le_L : k ≤ L.length := by
              by_contra hltL
              have hlt1 : L.length - 1 < k := by omega
              have hget := hasPrefix_getElem hml.2 (by omega : L.length - 1 < L.length)
              have hget2 := hasPrefix_getElem hlt'pref hlt1
              have htEq : (L[L.length - 1]'hlastIdx).term =
                  ((h.leaderLog t₁)[L.length - 1]'(Nat.lt_of_lt_of_le hlt1 hkle)).term := by
                rw [hget, hget2]
              have hmono1 := (inv.leaderLog_prop t₁).2.1
              have hleT1 : ((h.leaderLog t₁)[L.length - 1]'(Nat.lt_of_lt_of_le hlt1 hkle)).term ≤
                  ((h.leaderLog t₁)[k - 1]'(by omega)).term :=
                hmono1.1 (L.length - 1) (k - 1) (by omega) (by omega)
              rw [← getTerm_of_pos_le hkpos hkle, hgt1, ← htEq, hlastTermEq] at hleT1
              omega
            exact hasPrefix_trans (hasPrefix_mono hk_le_L hml.2) hlt'pref
          · have hneL : L ≠ [] := by intro hnil; subst hnil; simp at hlenGe; omega
            have hlastIdx : L.length - 1 < L.length := by
              have := List.length_pos_of_ne_nil hneL; omega
            have hlastTermEq : (L[L.length - 1]'hlastIdx).term = t₁ := by
              rw [← lastTerm_eq_getLast hneL, heqLast]
            have hml := hLmatch (L.length - 1) hlastIdx
            rw [hlastTermEq] at hml
            have hSubEq : L.length - 1 + 1 = L.length := by omega
            rw [hSubEq] at hml
            exact hasPrefix_mono hlenGe hml.2
        exact hasPrefix_trans (hasPrefix_symm (hasPrefix_mono hLpref_t₁.1
          (hasPrefix_of_isPrefix hLpref))) hLpref_t₁
      · exact (hnot (ih t' ht2' ht1' hne')).elim

/-! ## Log Comparison, Reconciliation, and Factored Single-Node Update Lemmas -/

/-- If a voter's log `vLog` agrees with `l₁` up to `k` (with term `t₁` at `k`) and `cLog` is
at least as up-to-date as `vLog`, then `cLog` either ends in a term `> t₁` or ends in `t₁`
with length `≥ k`. -/
theorem logUpToDate_implies_cond {vLog cLog l₁ : LogType} {t₁ k : ℕ}
    (hvMono : LogTermMono vLog) (hpref : HasPrefix vLog l₁ k) (hgt1 : getTerm l₁ k = t₁)
    (hk : 0 < k) (hup : logUpToDate vLog cLog.length (lastTerm cLog) = true) :
    t₁ < lastTerm cLog ∨ (lastTerm cLog = t₁ ∧ k ≤ cLog.length) := by
  have hge_len : k ≤ vLog.length := hpref.1
  have hidx : k - 1 < vLog.length := by omega
  have hget := hasPrefix_getElem hpref (by omega : k - 1 < k)
  have ht_k : (vLog[k - 1]'hidx).term = t₁ := by
    rw [congrArg LogEntry.term hget, ← getTerm_of_pos_le hk hpref.2.1, hgt1]
  have hle_last : t₁ ≤ lastTerm vLog := by
    rw [← ht_k]
    exact logTermMono_lastTerm_ge hvMono hidx
  rw [logUpToDate_eq_true_iff] at hup
  rcases hup with hlt | ⟨heq, hlen⟩
  · exact Or.inl (Nat.lt_of_le_of_lt hle_last hlt)
  · by_cases heq1 : t₁ = lastTerm vLog
    · exact Or.inr ⟨heq.trans heq1.symm, le_trans hge_len hlen⟩
    · exact Or.inl (by omega)

/-- Structural preservation properties of `reconcileLog` when `logOK` holds for a valid
`AppendEntriesRequest` from leader term `t`. -/
theorem reconcileLog_props {h : ProofHistory} {log : LogType} {t prevIdx prevTerm : ℕ}
    {entries : LogType}
    (hlogMono : LogTermMono log) (hlogMatch : LogMatchesLeader log h)
    (hlogUpper : LogUpperTerm log t)
    (hleadMono : LogTermMono (h.leaderLog t))
    (hleadMatch : LogMatchesLeader (h.leaderLog t) h)
    (hleadUpper : LogUpperTerm (h.leaderLog t) t)
    (hlen : prevIdx + entries.length ≤ (h.leaderLog t).length)
    (hpt : 0 < prevIdx → prevTerm = getTerm (h.leaderLog t) prevIdx)
    (hent : entries = [] ∨ ∃ e, entries = [e] ∧ (h.leaderLog t)[prevIdx]? = some e)
    (hok : logOK log prevIdx prevTerm = true) :
    let newLog := reconcileLog log prevIdx entries
    LogTermMono newLog ∧
    LogMatchesLeader newLog h ∧
    LogUpperTerm newLog t ∧
    HasPrefix newLog (h.leaderLog t) (prevIdx + entries.length) ∧
    (∀ l₁ k, HasPrefix log l₁ k → HasPrefix (h.leaderLog t) l₁ k → HasPrefix newLog l₁ k) := by
  have hpref_prev : HasPrefix log (h.leaderLog t) prevIdx := by
    rw [logOK_eq_true_iff] at hok
    rcases hok with rfl | ⟨hle, hgt⟩
    · exact ⟨Nat.zero_le _, Nat.zero_le _, by simp⟩
    · by_cases hpos : 0 < prevIdx
      · have hptEq := hpt hpos
        have hidx : prevIdx - 1 < log.length := by omega
        have hidxL : prevIdx - 1 < (h.leaderLog t).length := by omega
        have htermEq : (log[prevIdx - 1]'hidx).term =
            ((h.leaderLog t)[prevIdx - 1]'hidxL).term := by
          rw [← getTerm_of_pos_le hpos hle, hgt, hptEq, getTerm_of_pos_le hpos (by omega)]
        have hm1 := (hlogMatch (prevIdx - 1) hidx).2
        have hm2 := (hleadMatch (prevIdx - 1) hidxL).2
        rw [htermEq] at hm1
        have hsub : prevIdx - 1 + 1 = prevIdx := by omega
        rw [hsub] at hm1 hm2
        exact hasPrefix_trans hm1 (hasPrefix_symm hm2)
      · have h0 : prevIdx = 0 := by omega
        subst h0; exact ⟨Nat.zero_le _, Nat.zero_le _, by simp⟩
  rcases hent with rfl | ⟨e, rfl, hget⟩
  · simp only [reconcileLog_nil, List.length_nil, add_zero]
    exact ⟨hlogMono, hlogMatch, hlogUpper, hpref_prev, fun _ _ hp _ => hp⟩
  · simp only [reconcileLog_singleton, List.length_singleton]
    have hltL : prevIdx < (h.leaderLog t).length := by simp at hlen; omega
    have heEq : (h.leaderLog t)[prevIdx]'hltL = e := by
      rw [List.getElem?_eq_getElem hltL] at hget
      exact Option.some.inj hget
    have htake_eq : log.take prevIdx ++ [e] = (h.leaderLog t).take (prevIdx + 1) := by
      rw [hpref_prev.2.2, List.take_add_one, List.getElem?_eq_getElem hltL, heEq]
      simp
    split_ifs with hlt heqTerm
    · refine ⟨hlogMono, hlogMatch, hlogUpper, ?_, fun _ _ hp _ => hp⟩
      have hm1 := (hlogMatch prevIdx hlt).2
      have hm2 := (hleadMatch prevIdx hltL).2
      rw [heqTerm, ← heEq] at hm1
      exact hasPrefix_trans hm1 (hasPrefix_symm hm2)
    · rw [htake_eq]
      refine ⟨logTermMono_take hleadMono _, logMatchesLeader_take hleadMatch _,
        logUpperTerm_take hleadUpper _,
        hasPrefix_take_left le_rfl (by omega), ?_⟩
      intro l₁ k hpLog hpLead
      exact hasPrefix_trans (by
        by_cases hkle : k ≤ prevIdx + 1
        · exact hasPrefix_take_left hkle (by omega)
        · exfalso
          have hidx : prevIdx < k := by omega
          have h1 := hasPrefix_getElem hpLog hidx
          have h2 := hasPrefix_getElem hpLead hidx
          have heqE : log[prevIdx]'hlt = e := by rw [h1, ← h2, heEq]
          exact heqTerm (congrArg LogEntry.term heqE)) hpLead
    · rw [htake_eq]
      refine ⟨logTermMono_take hleadMono _, logMatchesLeader_take hleadMatch _,
        logUpperTerm_take hleadUpper _,
        hasPrefix_take_left le_rfl (by omega), ?_⟩
      intro l₁ k hpLog hpLead
      have hkle : k ≤ prevIdx := le_trans hpLog.1 (by omega)
      exact hasPrefix_trans (hasPrefix_take_left (by omega) (by omega)) hpLead

/-- Factored `CoreInv` preservation for any single-node update leaving `ProofHistory` and the
node's log unchanged. -/
theorem coreInv_update_node_same_hist {cfg : RaftConfig} {s : GlobalState}
    {h : ProofHistory} (inv : CoreInv cfg s h)
    {u : ℕ} (hu : u < cfg.numberOfServers)
    {newNode : NodeState} {newNet : Finset NetworkPayload}
    (htermMax : newNode.currentTerm ≤ cfg.maxTerm)
    (htermGe : (s.nodes u).currentTerm ≤ newNode.currentTerm)
    (hlogEq : newNode.log = (s.nodes u).log)
    (hvotedCur : ∀ c, newNode.votedFor = some c → h.votedIn newNode.currentTerm u = some c)
    (hvotedNone : newNode.votedFor = none → h.votedIn newNode.currentTerm u = none)
    (hcandEq : newNode.role = .candidate →
      0 < newNode.currentTerm ∧ h.candLog newNode.currentTerm u = some newNode.log ∧
        h.electedLeader newNode.currentTerm ≠ some u)
    (hvoterLog : newNode.role = .candidate → ∀ v ∈ newNode.voterLog,
      v < cfg.numberOfServers ∧ h.votedIn newNode.currentTerm v = some u ∧
        (h.electedLeader newNode.currentTerm = none →
          h.votedBeforeElection newNode.currentTerm v u = true))
    (hleaderEq : newNode.role = .leader →
      h.electedLeader newNode.currentTerm = some u ∧
        newNode.log = h.leaderLog newNode.currentTerm ∧
        (∀ j, 1 ≤ newNode.nextIndex j ∧ newNode.nextIndex j ≤ newNode.log.length + 1) ∧
        newNode.matchIndex u = 0 ∧
        (∀ j < cfg.numberOfServers, newNode.matchIndex j ≤ h.ackedInTerm newNode.currentTerm j))
    (hnet : ∀ msg ∈ newNet, MsgValid cfg h msg)
    (hrepU : ∀ msg, newNode.replyToBeSent = some msg → MsgValid cfg h msg) :
    CoreInv cfg { s with nodes := Function.update s.nodes u newNode, network := newNet } h := by
  refine
    { term_le_max := fun i hi => by
        by_cases hEq : i = u
        · subst hEq; simpa using htermMax
        · simpa [Function.update_of_ne hEq] using inv.term_le_max i hi
      voted_cur := fun i hi c hc => by
        by_cases hEq : i = u
        · subst hEq; simp only [Function.update_self] at hc ⊢; exact hvotedCur c hc
        · simpa [Function.update_of_ne hEq] using
            inv.voted_cur i hi c (by simpa [Function.update_of_ne hEq] using hc)
      voted_none := fun i hi hn => by
        by_cases hEq : i = u
        · subst hEq; simp only [Function.update_self] at hn ⊢; exact hvotedNone hn
        · simpa [Function.update_of_ne hEq] using
            inv.voted_none i hi (by simpa [Function.update_of_ne hEq] using hn)
      voted_future := fun i hi t' ht' => by
        by_cases hEq : i = u
        · subst hEq
          simp only [Function.update_self] at ht'
          exact inv.voted_future i hu t' (by omega)
        · exact inv.voted_future i hi t' (by simpa [Function.update_of_ne hEq] using ht')
      voted_zero := inv.voted_zero
      voted_preElection := inv.voted_preElection
      votedBefore_eq := inv.votedBefore_eq
      cand_eq := fun i hi hc => by
        by_cases hEq : i = u
        · subst hEq; simp only [Function.update_self] at hc ⊢; exact hcandEq hc
        · simpa [Function.update_of_ne hEq] using
            inv.cand_eq i hi (by simpa [Function.update_of_ne hEq] using hc)
      cand_prop := inv.cand_prop
      voterLog_ok := fun c hc hca v hv => by
        by_cases hEq : c = u
        · subst hEq; simp only [Function.update_self] at hca hv ⊢; exact hvoterLog hca v hv
        · simpa [Function.update_of_ne hEq] using
            inv.voterLog_ok c hc (by simpa [Function.update_of_ne hEq] using hca) v
              (by simpa [Function.update_of_ne hEq] using hv)
      elected_prop := fun t' c hel => by
        obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := inv.elected_prop t' c hel
        refine ⟨h1, h2, h3, ?_, h5, h6, h7, h8⟩
        by_cases hEq : c = u
        · subst hEq; simp only [Function.update_self]; exact le_trans h4 htermGe
        · simp only [Function.update_of_ne hEq]; exact h4
      leader_eq := fun i hi hl => by
        by_cases hEq : i = u
        · subst hEq; simp only [Function.update_self] at hl ⊢; exact hleaderEq hl
        · simpa [Function.update_of_ne hEq] using
            inv.leader_eq i hi (by simpa [Function.update_of_ne hEq] using hl)
      leaderLog_prop := inv.leaderLog_prop
      node_log_prop := fun i hi => by
        by_cases hEq : i = u
        · subst hEq
          simp only [Function.update_self, hlogEq]
          obtain ⟨h1, h2, h3⟩ := inv.node_log_prop i hu
          exact ⟨h1, h2, logUpperTerm_mono h3 htermGe⟩
        · simpa [Function.update_of_ne hEq] using inv.node_log_prop i hi
      acked_prop := fun t' v ha => by
        obtain ⟨hv, h1, h2, h3⟩ := inv.acked_prop t' v ha
        refine ⟨hv, h1, h2, ?_⟩
        by_cases hEq : v = u
        · subst hEq; simp only [Function.update_self]; exact le_trans h3 htermGe
        · simp only [Function.update_of_ne hEq]; exact h3
      log_preserved := fun v hv t₁ k hk ha hkl hgt => by
        rcases inv.log_preserved v hv t₁ k hk ha hkl hgt with hp | ⟨t', ht1', hle, hne, hnot⟩
        · left
          by_cases hEq : v = u
          · subst hEq; simpa [hlogEq] using hp
          · simpa [Function.update_of_ne hEq] using hp
        · right
          refine ⟨t', ht1', ?_, hne, hnot⟩
          by_cases hEq : v = u
          · subst hEq; simp only [Function.update_self]; exact le_trans hle htermGe
          · simp only [Function.update_of_ne hEq]; exact hle
      preVote_ok := inv.preVote_ok
      net_valid := hnet
      reply_valid := fun i hi msg hrep => by
        by_cases hEq : i = u
        · subst hEq; exact hrepU msg (by simpa using hrep)
        · exact inv.reply_valid i hi msg (by simpa [Function.update_of_ne hEq] using hrep) }

/-- Factored `CoreInv` preservation for any single-node update that records a new vote
(and optionally a new candidate log) at server `u` in term `t`. -/
theorem coreInv_update_vote {cfg : RaftConfig} {s : GlobalState}
    {h : ProofHistory} (inv : CoreInv cfg s h)
    {u t cand : ℕ} (hu : u < cfg.numberOfServers)
    (htpos : 0 < t) (htmax : t ≤ cfg.maxTerm)
    (hnone_v : h.votedIn t u = none)
    {newNode : NodeState} {newNet : Finset NetworkPayload}
    {addCand : Bool}
    (htermEq : newNode.currentTerm = t)
    (htermGe : (s.nodes u).currentTerm ≤ t)
    (hlogEq : newNode.log = (s.nodes u).log)
    (hvotedEq : newNode.votedFor = some cand)
    (haddCand_ok : addCand = true →
      cand = u ∧ h.candLog t u = none ∧ LogStrictUpperTerm (s.nodes u).log t)
    (hcandEq : newNode.role = .candidate →
      (addCand = true ∨ h.candLog t u = some (s.nodes u).log) ∧
        h.electedLeader t ≠ some u)
    (hvoterLog : newNode.role = .candidate → ∀ v ∈ newNode.voterLog,
      v < cfg.numberOfServers ∧
      ((v = u ∧ cand = u) ∨ h.votedIn t v = some u) ∧
      (h.electedLeader t = none → (v = u ∧ cand = u) ∨ h.votedBeforeElection t v u = true))
    (hleaderEq : newNode.role = .leader →
      h.electedLeader t = some u ∧
        (s.nodes u).log = h.leaderLog t ∧
        (∀ j, 1 ≤ newNode.nextIndex j ∧ newNode.nextIndex j ≤ (s.nodes u).log.length + 1) ∧
        newNode.matchIndex u = 0 ∧
        (∀ j < cfg.numberOfServers, newNode.matchIndex j ≤ h.ackedInTerm t j))
    (hpreCond : h.electedLeader t = none →
      ∀ t₁ < t, ∀ k, 0 < k → k ≤ h.ackedInTerm t₁ u → k ≤ (h.leaderLog t₁).length →
        getTerm (h.leaderLog t₁) k = t₁ →
        PreVoteLogCond
          { h with
            votedIn := fun t' v => if t' = t ∧ v = u then some cand else h.votedIn t' v
            votedBeforeElection := fun t' v c =>
              h.votedBeforeElection t' v c ||
                decide (t' = t ∧ v = u ∧ c = cand ∧ h.electedLeader t = none)
            candLog := fun t' c =>
              if addCand = true ∧ t' = t ∧ c = u then some (s.nodes u).log else h.candLog t' c }
          t cand t₁ k)
    (hnetSub : ∀ msg ∈ newNet, msg ∈ s.network)
    (hrepU : ∀ msg, newNode.replyToBeSent = some msg →
      MsgValid cfg
        { h with
          votedIn := fun t' v => if t' = t ∧ v = u then some cand else h.votedIn t' v
          votedBeforeElection := fun t' v c =>
            h.votedBeforeElection t' v c ||
              decide (t' = t ∧ v = u ∧ c = cand ∧ h.electedLeader t = none)
          candLog := fun t' c =>
            if addCand = true ∧ t' = t ∧ c = u then some (s.nodes u).log else h.candLog t' c }
        msg) :
    let h' : ProofHistory :=
      { h with
        votedIn := fun t' v => if t' = t ∧ v = u then some cand else h.votedIn t' v
        votedBeforeElection := fun t' v c =>
          h.votedBeforeElection t' v c ||
            decide (t' = t ∧ v = u ∧ c = cand ∧ h.electedLeader t = none)
        candLog := fun t' c =>
          if addCand = true ∧ t' = t ∧ c = u then some (s.nodes u).log else h.candLog t' c }
    CoreInv cfg { s with nodes := Function.update s.nodes u newNode, network := newNet } h' ∧
      HistExtends h h' := by
  intro h'
  have hext : HistExtends h h' := by
    refine ⟨?_, fun _ _ _ x => by simp [h', x], ?_, fun _ _ x => x, fun _ _ => rfl,
      fun _ => List.prefix_refl _, fun _ _ => le_rfl⟩
    · intro t' v c hv
      simp only [h']; split_ifs with hcond
      · rcases hcond with ⟨rfl, rfl⟩; rw [hnone_v] at hv; simp at hv
      · exact hv
    · intro t' c L hc
      simp only [h']; split_ifs with hcond
      · rcases hcond with ⟨ha, rfl, rfl⟩
        rw [(haddCand_ok ha).2.1] at hc; simp at hc
      · exact hc
  refine ⟨?_, hext⟩
  refine
    { term_le_max := fun i hi => by
        by_cases hEq : i = u
        · subst hEq; simp only [Function.update_self, htermEq]; exact htmax
        · simpa [Function.update_of_ne hEq] using inv.term_le_max i hi
      voted_cur := fun i hi c hc => by
        by_cases hEq : i = u
        · subst hEq
          simp only [Function.update_self, htermEq, hvotedEq] at hc ⊢
          cases hc; simp [h']
        · simp only [Function.update_of_ne hEq] at hc ⊢
          exact hext.1 _ _ _ (inv.voted_cur i hi c hc)
      voted_none := fun i hi hn => by
        by_cases hEq : i = u
        · subst hEq; simp [hvotedEq] at hn
        · simp only [Function.update_of_ne hEq] at hn ⊢
          simp only [h']; split_ifs with hcond
          · exact (hEq hcond.2).elim
          · exact inv.voted_none i hi hn
      voted_future := fun i hi t' ht' => by
        by_cases hEq : i = u
        · subst hEq
          simp only [Function.update_self, htermEq] at ht'
          simp only [h']; split_ifs with hcond
          · omega
          · exact inv.voted_future i hu t' (by omega)
        · simp only [Function.update_of_ne hEq] at ht'
          simp only [h']; split_ifs with hcond
          · exact (hEq hcond.2).elim
          · exact inv.voted_future i hi t' ht'
      voted_zero := fun i hi => by
        simp only [h']; split_ifs with hcond
        · omega
        · exact inv.voted_zero i hi
      voted_preElection := fun t' v c hv hnone => by
        simp only [h', Bool.or_eq_true, decide_eq_true_eq] at hv hnone ⊢
        split_ifs at hv with hcond
        · rcases hcond with ⟨rfl, rfl⟩; cases hv; exact Or.inr ⟨rfl, rfl, rfl, hnone⟩
        · exact Or.inl (inv.voted_preElection t' v c hv hnone)
      votedBefore_eq := fun t' v c hvb => by
        simp only [h', Bool.or_eq_true, decide_eq_true_eq] at hvb ⊢
        rcases hvb with hvb | ⟨rfl, rfl, rfl, _⟩
        · obtain ⟨hv, hvt⟩ := inv.votedBefore_eq t' v c hvb
          exact ⟨hv, hext.1 t' v c hvt⟩
        · exact ⟨hu, by simp⟩
      cand_eq := fun i hi hca => by
        by_cases hEq : i = u
        · subst hEq
          simp only [Function.update_self, htermEq, hlogEq] at hca ⊢
          obtain ⟨h1, h2⟩ := hcandEq hca
          refine ⟨htpos, ?_, h2⟩
          rcases h1 with ha | hcl
          · simp [h', ha]
          · exact hext.2.2.1 t i _ hcl
        · simp only [Function.update_of_ne hEq] at hca ⊢
          obtain ⟨h1, h2, h3⟩ := inv.cand_eq i hi hca
          exact ⟨h1, hext.2.2.1 _ _ _ h2, h3⟩
      cand_prop := fun t' c L hc => by
        simp only [h'] at hc
        split_ifs at hc with hcond
        · rcases hcond with ⟨ha, rfl, rfl⟩
          cases hc
          obtain ⟨hcU, _, hstrict⟩ := haddCand_ok ha
          obtain ⟨h1, h2, _⟩ := inv.node_log_prop c hu
          refine ⟨htpos, htmax, hu, by simp [h', hcU], h1,
            logMatchesLeader_of_histExtends h2 hext, hstrict⟩
        · obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := inv.cand_prop t' c L hc
          exact ⟨h1, h2, h3, hext.1 t' c c h4, h5, logMatchesLeader_of_histExtends h6 hext, h7⟩
      voterLog_ok := fun c hc hca v hv => by
        by_cases hEq : c = u
        · subst hEq
          simp only [Function.update_self, htermEq] at hca hv ⊢
          obtain ⟨hvlt, hvt, hpre⟩ := hvoterLog hca v hv
          refine ⟨hvlt, ?_, fun hnone => ?_⟩
          · rcases hvt with ⟨rfl, rfl⟩ | hvt
            · simp [h']
            · exact hext.1 t v c hvt
          · rcases hpre hnone with ⟨rfl, rfl⟩ | hvb
            · simp only [h'] at hnone; simp [h', hnone]
            · simp [h', hvb]
        · simp only [Function.update_of_ne hEq] at hca hv ⊢
          obtain ⟨h1, h2, h3⟩ := inv.voterLog_ok c hc hca v hv
          exact ⟨h1, hext.1 _ _ _ h2, fun hnone => by simp [h', h3 hnone]⟩
      elected_prop := fun t' c hel => by
        obtain ⟨h1, h2, h3, h4, h5, h6, h7, L, hL, hLp⟩ := inv.elected_prop t' c hel
        refine ⟨h1, h2, h3, ?_, h5, h6,
          fun v hv => ⟨hext.1 _ _ _ (h7 v hv).1, by simp [h', (h7 v hv).2]⟩,
          L, hext.2.2.1 _ _ _ hL, hLp⟩
        by_cases hEq : c = u
        · subst hEq; simp only [Function.update_self, htermEq]; exact le_trans h4 htermGe
        · simp only [Function.update_of_ne hEq]; exact h4
      leader_eq := fun i hi hl => by
        by_cases hEq : i = u
        · subst hEq
          simp only [Function.update_self, htermEq, hlogEq] at hl ⊢
          exact hleaderEq hl
        · simpa [Function.update_of_ne hEq] using
            inv.leader_eq i hi (by simpa [Function.update_of_ne hEq] using hl)
      leaderLog_prop := fun t' => by
        obtain ⟨h1, h2, h3, h4, h5⟩ := inv.leaderLog_prop t'
        exact ⟨h1, h2, logMatchesLeader_of_histExtends h3 hext, h4, h5⟩
      node_log_prop := fun i hi => by
        by_cases hEq : i = u
        · subst hEq
          simp only [Function.update_self, htermEq, hlogEq]
          obtain ⟨h1, h2, h3⟩ := inv.node_log_prop i hu
          exact ⟨h1, logMatchesLeader_of_histExtends h2 hext, logUpperTerm_mono h3 htermGe⟩
        · simp only [Function.update_of_ne hEq]
          obtain ⟨h1, h2, h3⟩ := inv.node_log_prop i hi
          exact ⟨h1, logMatchesLeader_of_histExtends h2 hext, h3⟩
      acked_prop := fun t' v ha => by
        obtain ⟨hv, h1, h2, h3⟩ := inv.acked_prop t' v ha
        refine ⟨hv, h1, h2, ?_⟩
        by_cases hEq : v = u
        · subst hEq; simp only [Function.update_self, htermEq]; exact le_trans h3 htermGe
        · simp only [Function.update_of_ne hEq]; exact h3
      log_preserved := fun v hv t₁ k hk ha hkl hgt => by
        rcases inv.log_preserved v hv t₁ k hk ha hkl hgt with hp | ⟨t', ht1', hle, hne, hnot⟩
        · left
          by_cases hEq : v = u
          · subst hEq; simpa [hlogEq] using hp
          · simpa [Function.update_of_ne hEq] using hp
        · right
          refine ⟨t', ht1', ?_, hne, hnot⟩
          by_cases hEq : v = u
          · subst hEq; simp only [Function.update_self, htermEq]; exact le_trans hle htermGe
          · simp only [Function.update_of_ne hEq]; exact hle
      preVote_ok := fun t₂ v c hvb t₁ hlt k hk ha hkl hgt => by
        simp only [h', Bool.or_eq_true, decide_eq_true_eq] at hvb
        rcases hvb with hvb | ⟨rfl, rfl, rfl, hnone⟩
        · rcases inv.preVote_ok t₂ v c hvb t₁ hlt k hk ha hkl hgt with
            ⟨L, hL, hup⟩ | ⟨t', h1, h2, h3, h4⟩
          · exact Or.inl ⟨L, hext.2.2.1 t₂ c L hL, hup⟩
          · exact Or.inr ⟨t', h1, h2, h3, h4⟩
        · exact hpreCond hnone t₁ hlt k hk ha hkl hgt
      net_valid := fun msg hm => msgValid_of_histExtends (inv.net_valid msg (hnetSub msg hm)) hext
      reply_valid := fun i hi msg hrep => by
        by_cases hEq : i = u
        · subst hEq; exact hrepU msg (by simpa using hrep)
        · exact msgValid_of_histExtends
            (inv.reply_valid i hi msg (by simpa [Function.update_of_ne hEq] using hrep)) hext }

end Papers.arxiv_2403_18916
