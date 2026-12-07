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

public import Papers.arxiv_2403_18916.MuCalculus
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Range

import Mathlib.Tactic.Tauto

/-!
# Raft Distributed Consensus Protocol Model and Modal μ-Calculus Specifications

This module defines the labelled transition system (`Cslib.LTS`) for the Raft distributed
consensus protocol as modelled in mCRL2 in Section 2 (`sec:model`, `main.tex:145-462`) of
`arXiv:2403.18916`, together with the modal μ-calculus specifications of Section 3
(`sec:properties`, `main.tex:463-588`).

## Main definitions

- `RaftConfig`, `table1Config1` .. `table1Config8`: cluster configurations matching Table 1
  (`main.tex:440-460`) and arbitrary finite clusters.
- `NodeRole`, `LogEntry`, `LogType`, `RPC`, `NetworkPayload`, `NodeState`, `GlobalState`,
  `Action`: data types and process parameters from Section 2 (`main.tex:215-345`).
- `majority`, `getTerm`, `lastTerm`, `slice`, `findNoOfServersAgree`, `findMaxAgreeIndex`,
  `createRequestVoteSet`, `createAppendEntriesSet`, `logUpToDate`, `logOK`, `reconcileLog`,
  `isAdvanceCommitIndexOk`: protocol auxiliary functions (`main.tex:346-429`).
- `RaftStep`, `raftLTS`, `initState`: operational semantics of the `Client || Node* || Network`
  mCRL2 composition (`main.tex:159-429`).
- `electionSafetyFormula`, `leaderReachableFormula`, `twoDistinctLeadersFormula`,
  `alternatingLeadersFormula`, `logMatchingFullFormula`, `logMatchingFormula`,
  `leaderCompletenessFormula`, `literalZeroIndexedLeaderCompletenessFormula`,
  `stateMachineSafetyFullFormula`, `stateMachineSafetyFormula`,
  `stateMachineSafetyLivenessFormula`: modal μ-calculus formulas from Section 3
  (`main.tex:491-587`).
-/

public section

namespace Papers.arxiv_2403_18916

open Cslib

/-! ## Configuration and Majority Quorums -/

/-- Configuration parameters for an instance of the Raft mCRL2 model
(`main.tex:181-185, 440-460`). -/
@[ext]
structure RaftConfig where
  /-- Number of server nodes (`NumberOfServers`). -/
  numberOfServers : ℕ
  /-- Maximum number of client commands (`NumberOfClientRequests`). -/
  numberOfClientRequests : ℕ
  /-- Maximum election term bound (`MaxTerm`). -/
  maxTerm : ℕ
  /-- Maximum number of messages buffered in the network (`NetworkSize`). -/
  networkSize : ℕ
  /-- Whether the network may non-deterministically lose messages (`main.tex:251-265`). -/
  lossy : Bool
  /-- Whether server nodes may crash and resume (`main.tex:277, 291, 333-337`). -/
  crashing : Bool
  deriving DecidableEq, Repr

/-- Row 1 of Table 1 (`main.tex:447`): 3 nodes, 2 commands, 1 term, capacity 3, reliable,
no crashes. -/
def table1Config1 : RaftConfig := ⟨3, 2, 1, 3, false, false⟩

/-- Row 2 of Table 1 (`main.tex:448`): 3 nodes, 1 command, 2 terms, capacity 3, reliable,
no crashes. -/
def table1Config2 : RaftConfig := ⟨3, 1, 2, 3, false, false⟩

/-- Row 3 of Table 1 (`main.tex:449`): 3 nodes, 1 command, 3 terms, capacity 3, reliable,
no crashes. -/
def table1Config3 : RaftConfig := ⟨3, 1, 3, 3, false, false⟩

/-- Row 4 of Table 1 (`main.tex:450`): 3 nodes, 2 commands, 1 term, capacity 3, reliable,
with crashes. -/
def table1Config4 : RaftConfig := ⟨3, 2, 1, 3, false, true⟩

/-- Row 5 of Table 1 (`main.tex:451`): 3 nodes, 2 commands, 2 terms, capacity 3, reliable,
no crashes. -/
def table1Config5 : RaftConfig := ⟨3, 2, 2, 3, false, false⟩

/-- Row 6 of Table 1 (`main.tex:452`): 3 nodes, 2 commands, 1 term, capacity 3, lossy,
with crashes. -/
def table1Config6 : RaftConfig := ⟨3, 2, 1, 3, true, true⟩

/-- Row 7 of Table 1 (`main.tex:453`): 3 nodes, 1 command, 2 terms, capacity 3, reliable,
with crashes. -/
def table1Config7 : RaftConfig := ⟨3, 1, 2, 3, false, true⟩

/-- Row 8 of Table 1 (`main.tex:454`): 3 nodes, 1 command, 3 terms, capacity 3, reliable,
with crashes. -/
def table1Config8 : RaftConfig := ⟨3, 1, 3, 3, false, true⟩

/-- All eight configurations evaluated in Table 1 (`main.tex:447-454`). -/
def table1Configs : List RaftConfig :=
  [table1Config1, table1Config2, table1Config3, table1Config4,
   table1Config5, table1Config6, table1Config7, table1Config8]

/-- Strict majority threshold `⌊n / 2⌋ + 1` for a cluster of `n` servers. -/
def majority (n : ℕ) : ℕ := n / 2 + 1

/-- Explicit equation for `majority`. -/
theorem majority_eq (n : ℕ) : majority n = n / 2 + 1 := by rfl

/-- Any strict majority threshold is positive. -/
theorem majority_pos (n : ℕ) : 0 < majority n := by
  rw [majority_eq]; omega

/-- For any `n ≥ 1`, `majority n ≤ n`. -/
theorem majority_le (n : ℕ) (hn : 1 ≤ n) : majority n ≤ n := by
  rw [majority_eq]; omega

/-- Majority quorum intersection: any two majority subsets of `{0, ..., n - 1}` intersect. -/
theorem majority_inter_nonempty {n : ℕ} {A B : Finset ℕ}
    (hA : A ⊆ Finset.range n) (hB : B ⊆ Finset.range n)
    (hcA : majority n ≤ A.card) (hcB : majority n ≤ B.card) :
    (A ∩ B).Nonempty := by
  rw [Finset.nonempty_iff_ne_empty]
  intro hemp
  have hdisj : Disjoint A B := Finset.disjoint_iff_inter_eq_empty.mpr hemp
  have hunion : (A ∪ B).card = A.card + B.card := Finset.card_union_of_disjoint hdisj
  have hsub : A ∪ B ⊆ Finset.range n := Finset.union_subset hA hB
  have hle : (A ∪ B).card ≤ (Finset.range n).card := Finset.card_le_card hsub
  rw [Finset.card_range] at hle
  rw [majority_eq] at hcA hcB
  omega

/-! ## Raft Data Types (`main.tex:215-345`) -/

/-- The four node states (`sort State = struct Leader | Candidate | Follower | Crashed`,
`main.tex:336`). -/
inductive NodeRole
  /-- Active cluster leader accepting client commands and replicating log entries. -/
  | leader
  /-- Candidate campaigning for votes in an election. -/
  | candidate
  /-- Follower passively responding to RPCs. -/
  | follower
  /-- Crashed node awaiting recovery (preserving persistent state). -/
  | crashed
  deriving DecidableEq, Repr

/-- A single replicated log entry (`sort logEntry = struct Command(term: Nat, commandID: Nat)`,
`main.tex:343`). -/
@[ext]
structure LogEntry where
  /-- Term in which the entry was received by the leader. -/
  term : ℕ
  /-- Abstract client command identifier. -/
  commandID : ℕ
  deriving DecidableEq, Repr

/-- Replicated log type (`sort LogType = List(logEntry)`, `main.tex:344`). -/
abbrev LogType := List LogEntry

/-- Remote Procedure Call payloads (`sort RPC`, `main.tex:216-220, 397-428`). -/
inductive RPC
  /-- Vote request from a candidate (`RequestVoteRequest`). -/
  | requestVoteRequest (currentTermRPC endLogIndex endLogTerm : ℕ)
  /-- Vote reply to a candidate (`RequestVoteResponse`). -/
  | requestVoteResponse (currentTermRPC : ℕ) (isVoteGranted : Bool)
  /-- Append-entries or heartbeat request from a leader (`AppendEntriesRequest`). -/
  | appendEntriesRequest (currentTermRPC prevLogIndex prevLogTerm : ℕ)
      (entries : LogType) (leaderCommit : ℕ)
  /-- Append-entries reply to a leader (`AppendEntriesResponse`). -/
  | appendEntriesResponse (currentTermRPC : ℕ) (success : Bool) (matchIndexRPC : ℕ)
  deriving DecidableEq, Repr

/-- Extract the sender's term carried by an `RPC` (`currentTermRPC`). -/
def RPC.term : RPC → ℕ
  | .requestVoteRequest t _ _ => t
  | .requestVoteResponse t _ => t
  | .appendEntriesRequest t _ _ _ _ => t
  | .appendEntriesResponse t _ _ => t

@[simp]
theorem RPC.term_requestVoteRequest (t i lt : ℕ) :
    (RPC.requestVoteRequest t i lt).term = t := by rfl

@[simp]
theorem RPC.term_requestVoteResponse (t : ℕ) (g : Bool) :
    (RPC.requestVoteResponse t g).term = t := by rfl

@[simp]
theorem RPC.term_appendEntriesRequest (t pi pt : ℕ) (es : LogType) (lc : ℕ) :
    (RPC.appendEntriesRequest t pi pt es lc).term = t := by rfl

@[simp]
theorem RPC.term_appendEntriesResponse (t : ℕ) (s : Bool) (m : ℕ) :
    (RPC.appendEntriesResponse t s m).term = t := by rfl

/-- Network message envelope (`sort NetworkPayload = struct Message(senderID, rpc, receiverID)`,
`main.tex:224`). -/
@[ext]
structure NetworkPayload where
  /-- Identifier of the sending server. -/
  senderID : ℕ
  /-- RPC payload. -/
  rpc : RPC
  /-- Identifier of the intended receiving server. -/
  receiverID : ℕ
  deriving DecidableEq, Repr

/-- Local state of a single Raft `Node` process (`main.tex:274-276`). -/
@[ext]
structure NodeState where
  /-- Current role (`currentState`). -/
  role : NodeRole
  /-- Latest term seen by this node (`currentTerm`, persistent across crashes). -/
  currentTerm : ℕ
  /-- Local replicated log (`log`, persistent across crashes). -/
  log : LogType
  /-- Highest 1-indexed log entry known to be committed (`commitIndex`, volatile). -/
  commitIndex : ℕ
  /-- Candidate voted for in `currentTerm`, if any (`votedFor`, persistent across crashes). -/
  votedFor : Option ℕ
  /-- Set of servers that granted votes to this node in `currentTerm` (`voterLog`, volatile). -/
  voterLog : Finset ℕ
  /-- For a leader, next 1-indexed log entry to send to each server (`nextIndex`, volatile). -/
  nextIndex : ℕ → ℕ
  /-- For a leader, highest log entry known replicated on each server (`matchIndex`, volatile). -/
  matchIndex : ℕ → ℕ
  /-- Pending RPC reply awaiting transmission to the network (`replyToBeSent`, volatile). -/
  replyToBeSent : Option NetworkPayload

/-- Global state of the composed `Client || Node* || Network` mCRL2 system (`main.tex:159-167`). -/
@[ext]
structure GlobalState where
  /-- Next client command ID to be issued by `Client` (starts at `1`, `main.tex:200-205`). -/
  clientNextID : ℕ
  /-- Local state of each server node indexed by its ID `0, ..., numberOfServers - 1`. -/
  nodes : ℕ → NodeState
  /-- Finite set of messages currently buffered in `Network` (`messageCollection`,
  `main.tex:233`). -/
  network : Finset NetworkPayload

/-- Observable action labels of the Raft LTS (`main.tex:160, 261, 475`). -/
inductive Action
  /-- A server sends a single RPC message to the network (`sendRPC`). -/
  | sendRPC (msg : NetworkPayload)
  /-- A server receives an RPC message from the network (`receiveRPC`). -/
  | receiveRPC (msg : NetworkPayload)
  /-- A candidate or leader broadcasts a finite set of RPC messages (`sendRPCset`). -/
  | sendRPCset (msgs : Finset NetworkPayload)
  /-- A client synchronously submits a command to the leader (`clientCommand`). -/
  | clientCommand (cmdID : ℕ)
  /-- A leader advances its commit index (`advanceCommitIndex`). -/
  | advanceCommitIndex (currentCommitIndex nextCommitIndex term : ℕ) (log : LogType)
  /-- A non-leader node experiences an election timeout (`timeout`). -/
  | timeout
  /-- A node crashes (`crash`). -/
  | crash
  /-- A crashed node resumes as a follower (`resume`). -/
  | resume
  /-- A lossy network drops a buffered message (`lose`, `main.tex:261`). -/
  | lose
  /-- Verification self-loop exposing a leader's ID and term (`exposeLeader`, `main.tex:488`). -/
  | exposeLeader (id term : ℕ)
  /-- Verification self-loop exposing a node's state and log (`exposeLog`, `main.tex:527`). -/
  | exposeLog (id term commitIndex : ℕ) (log : LogType)
  /-- Verification self-loop exposing a leader's term and log (`exposeLogLeader`,
  `main.tex:544`). -/
  | exposeLogLeader (term : ℕ) (log : LogType)
  deriving DecidableEq

/-! ## Auxiliary Protocol Functions (`main.tex:346-429`) -/

/-- 1-indexed lookup of the term of a log entry (`0` for index `0` or out of bounds). -/
def getTerm (log : LogType) : ℕ → ℕ
  | 0 => 0
  | k + 1 =>
    match log[k]? with
    | some e => e.term
    | none => 0

@[simp]
theorem getTerm_zero (log : LogType) : getTerm log 0 = 0 := by rfl

/-- `getTerm` at a valid 1-indexed position `k + 1` returns `(log[k]).term`. -/
theorem getTerm_succ_of_lt {log : LogType} {k : ℕ} (hk : k < log.length) :
    getTerm log (k + 1) = (log[k]'hk).term := by
  simp [getTerm, List.getElem?_eq_getElem hk]

/-- `getTerm` at any valid 1-indexed position `1 ≤ i ≤ log.length`. -/
theorem getTerm_of_pos_le {log : LogType} {i : ℕ} (hpos : 0 < i) (hle : i ≤ log.length) :
    getTerm log i = (log[i - 1]'(by omega)).term := by
  cases i with
  | zero => omega
  | succ k => exact getTerm_succ_of_lt (by omega)

/-- Term of the last entry in a log (`0` for the empty log). -/
def lastTerm (log : LogType) : ℕ :=
  getTerm log log.length

@[simp]
theorem lastTerm_nil : lastTerm [] = 0 := by rfl

/-- `lastTerm` of a non-empty log is the term of its last element. -/
theorem lastTerm_eq_getLast {log : LogType} (hne : log ≠ []) :
    lastTerm log = (log[log.length - 1]'(by cases log <;> simp_all)).term := by
  have hpos : 0 < log.length := List.length_pos_of_ne_nil hne
  exact getTerm_of_pos_le hpos le_rfl

/-- `lastTerm` after appending a single entry `e` is `e.term`. -/
@[simp]
theorem lastTerm_append_singleton (log : LogType) (e : LogEntry) :
    lastTerm (log ++ [e]) = e.term := by
  rw [lastTerm_eq_getLast (by simp)]
  simp

/-- 0-indexed half-open sublist `log[start : finish]` (`slice(log, start, finish)` in
`main.tex:535, 572`). -/
def slice (log : LogType) (start finish : ℕ) : LogType :=
  (log.drop start).take (finish - start)

/-- `slice log 0 n` equals `log.take n`. -/
@[simp]
theorem slice_zero (log : LogType) (n : ℕ) : slice log 0 n = log.take n := by
  simp [slice]

/-- `slice log start finish` equals `(log.take finish).drop start`. -/
theorem slice_eq_drop_take (log : LogType) (start finish : ℕ) :
    slice log start finish = (log.take finish).drop start := by
  simp [slice, List.drop_take]

/-- Equal prefixes `log₁.take n = log₂.take n` imply equal sub-slices `slice log₁ a n =
slice log₂ a n` for every starting offset `a`. -/
theorem slice_eq_of_take_eq {log₁ log₂ : LogType} {a n : ℕ}
    (h : log₁.take n = log₂.take n) :
    slice log₁ a n = slice log₂ a n := by
  rw [slice_eq_drop_take, slice_eq_drop_take, h]

/-- One-element slice at an in-bounds 0-indexed position `k`. -/
theorem slice_singleton_of_lt {log : LogType} {k : ℕ} (hk : k < log.length) :
    slice log k (k + 1) = [log[k]'hk] := by
  rw [slice]
  have hsub : k + 1 - k = 1 := by omega
  rw [hsub]
  have hdrop : log.drop k = (log[k]'hk) :: log.drop (k + 1) :=
    List.drop_eq_getElem_cons hk
  rw [hdrop]
  rfl

/-- Empty slice whenever `finish ≤ start`. -/
theorem slice_eq_nil_of_le {log : LogType} {start finish : ℕ} (h : finish ≤ start) :
    slice log start finish = [] := by
  have hsub : finish - start = 0 := by omega
  simp [slice, hsub]

/-- Number of servers agreeing on 1-indexed entry `idx`: `1` for the leader itself plus all
servers `j < n` with `idx ≤ matchIndex j`. -/
def findNoOfServersAgree (n idx : ℕ) (matchIndex : ℕ → ℕ) : ℕ :=
  1 + ((Finset.range n).filter (fun j => idx ≤ matchIndex j)).card

/-- Explicit equation for `findNoOfServersAgree`. -/
theorem findNoOfServersAgree_eq (n idx : ℕ) (matchIndex : ℕ → ℕ) :
    findNoOfServersAgree n idx matchIndex =
      1 + ((Finset.range n).filter (fun j => idx ≤ matchIndex j)).card := by rfl

/-- Highest 1-indexed log position `≤ lenLog` replicated on at least `majority n` servers
(`MaxAgreeIndex`, `main.tex:423`). -/
def findMaxAgreeIndex (n : ℕ) : ℕ → (ℕ → ℕ) → ℕ
  | 0, _ => 0
  | k + 1, matchIndex =>
    if findNoOfServersAgree n (k + 1) matchIndex < majority n then
      findMaxAgreeIndex n k matchIndex
    else
      k + 1

@[simp]
theorem findMaxAgreeIndex_zero (n : ℕ) (matchIndex : ℕ → ℕ) :
    findMaxAgreeIndex n 0 matchIndex = 0 := by rfl

/-- Unfolding equation for `findMaxAgreeIndex` on a successor length. -/
theorem findMaxAgreeIndex_succ (n k : ℕ) (matchIndex : ℕ → ℕ) :
    findMaxAgreeIndex n (k + 1) matchIndex =
      if findNoOfServersAgree n (k + 1) matchIndex < majority n then
        findMaxAgreeIndex n k matchIndex
      else
        k + 1 := by rfl

/-- `findMaxAgreeIndex` never exceeds the log length. -/
theorem findMaxAgreeIndex_le (n : ℕ) (lenLog : ℕ) (matchIndex : ℕ → ℕ) :
    findMaxAgreeIndex n lenLog matchIndex ≤ lenLog := by
  induction lenLog with
  | zero => simp
  | succ k ih =>
    rw [findMaxAgreeIndex_succ]
    split_ifs <;> omega

/-- Whenever `findMaxAgreeIndex` is positive, at least `majority n` servers agree on it. -/
theorem majority_le_findNoOfServersAgree_findMaxAgreeIndex {n lenLog : ℕ}
    {matchIndex : ℕ → ℕ} (hpos : 0 < findMaxAgreeIndex n lenLog matchIndex) :
    majority n ≤ findNoOfServersAgree n (findMaxAgreeIndex n lenLog matchIndex) matchIndex := by
  induction lenLog with
  | zero => simp at hpos
  | succ k ih =>
    rw [findMaxAgreeIndex_succ] at hpos ⊢
    split_ifs at hpos ⊢ with hlt
    · exact ih hpos
    · omega

/-- If `k ≤ lenLog` has at least `majority n` agreeing servers, then
`k ≤ findMaxAgreeIndex n lenLog matchIndex`. -/
theorem le_findMaxAgreeIndex_of_majority {n lenLog k : ℕ} {matchIndex : ℕ → ℕ}
    (hk : k ≤ lenLog) (hagree : majority n ≤ findNoOfServersAgree n k matchIndex) :
    k ≤ findMaxAgreeIndex n lenLog matchIndex := by
  induction lenLog with
  | zero => omega
  | succ m ih =>
    rw [findMaxAgreeIndex_succ]
    split_ifs with hlt
    · have hne : k ≠ m + 1 := by
        intro heq; subst heq; omega
      exact ih (by omega)
    · exact hk

/-- Condition `isAdvanceCommitIndexOk` (`main.tex:428`): the new commit index strictly
advances the current commit index and the entry at `nextCommitIndex` belongs to `currentTerm`. -/
def isAdvanceCommitIndexOk (log : LogType) (commitIndex nextCommitIndex currentTerm : ℕ) : Prop :=
  commitIndex < nextCommitIndex ∧ nextCommitIndex ≤ log.length ∧
    getTerm log nextCommitIndex = currentTerm

/-- Characterization of `isAdvanceCommitIndexOk`. -/
theorem isAdvanceCommitIndexOk_iff {log : LogType} {ci nextCI term : ℕ} :
    isAdvanceCommitIndexOk log ci nextCI term ↔
      ci < nextCI ∧ nextCI ≤ log.length ∧ getTerm log nextCI = term := by rfl

/-- Auxiliary recursive builder `CreateRequestVoteSetHelper` (`main.tex:376-386`). -/
def createRequestVoteSetHelper (n sender : ℕ) (rvr : RPC) (voterLog : Finset ℕ)
    (receiver : ℕ) : Finset NetworkPayload :=
  if _h : receiver < n then
    createRequestVoteSetHelper n sender rvr voterLog (receiver + 1) ∪
      if receiver ≠ sender ∧ receiver ∉ voterLog then
        {⟨sender, rvr, receiver⟩}
      else
        ∅
  else
    ∅
termination_by n - receiver

/-- Set of `RequestVoteRequest` messages broadcast by a candidate (`CreateRequestVoteSet`,
`main.tex:368-375`). -/
def createRequestVoteSet (n sender termNode lengthLog lastTermLog : ℕ)
    (voterLog : Finset ℕ) : Finset NetworkPayload :=
  createRequestVoteSetHelper n sender
    (.requestVoteRequest termNode lengthLog lastTermLog) voterLog 0

private theorem mem_createRequestVoteSetHelper_iff (n sender : ℕ) (rvr : RPC)
    (voterLog : Finset ℕ) (receiver : ℕ) (msg : NetworkPayload) :
    msg ∈ createRequestVoteSetHelper n sender rvr voterLog receiver ↔
      ∃ r, receiver ≤ r ∧ r < n ∧ r ≠ sender ∧ r ∉ voterLog ∧
        msg = ⟨sender, rvr, r⟩ := by
  induction hk : n - receiver generalizing receiver with
  | zero =>
    have hge : ¬ receiver < n := by omega
    rw [createRequestVoteSetHelper, dite_eq_right_iff.mpr (fun h => (hge h).elim)]
    simp only [Finset.notMem_empty, false_iff, not_exists, not_and]
    intro r h1 h2; omega
  | succ m ih =>
    have hlt : receiver < n := by omega
    rw [createRequestVoteSetHelper, dite_eq_left_of_eq_true (eq_true hlt)]
    rw [Finset.mem_union, ih (receiver + 1) (by omega)]
    constructor
    · rintro (⟨r, hr1, hr2, hr3, hr4, hr5⟩ | hhere)
      · exact ⟨r, by omega, hr2, hr3, hr4, hr5⟩
      · split_ifs at hhere with hcond
        · rw [Finset.mem_singleton] at hhere
          exact ⟨receiver, le_rfl, hlt, hcond.1, hcond.2, hhere⟩
        · simp at hhere
    · rintro ⟨r, hr1, hr2, hr3, hr4, hr5⟩
      by_cases heq : r = receiver
      · subst heq
        right
        simp [hr3, hr4, hr5]
      · left
        exact ⟨r, by omega, hr2, hr3, hr4, hr5⟩

/-- Exact membership characterization of `createRequestVoteSet`. -/
theorem mem_createRequestVoteSet_iff {n sender termNode lengthLog lastTermLog : ℕ}
    {voterLog : Finset ℕ} {msg : NetworkPayload} :
    msg ∈ createRequestVoteSet n sender termNode lengthLog lastTermLog voterLog ↔
      ∃ r, r < n ∧ r ≠ sender ∧ r ∉ voterLog ∧
        msg = ⟨sender, .requestVoteRequest termNode lengthLog lastTermLog, r⟩ := by
  unfold createRequestVoteSet
  rw [mem_createRequestVoteSetHelper_iff]
  constructor
  · rintro ⟨r, _, h1, h2, h3, h4⟩; exact ⟨r, h1, h2, h3, h4⟩
  · rintro ⟨r, h1, h2, h3, h4⟩; exact ⟨r, Nat.zero_le r, h1, h2, h3, h4⟩

/-- Single `AppendEntriesRequest` message from leader `sender` to `receiver`
(`main.tex:408-416, 634`). -/
def createAppendEntriesMsg (sender nextIdx termNode : ℕ) (log : LogType)
    (commitIndex receiver : ℕ) : NetworkPayload :=
  let prevIdx := nextIdx - 1
  let recvIdx := min log.length nextIdx
  let prevTerm := if 1 < nextIdx then getTerm log prevIdx else 0
  let entries := slice log prevIdx recvIdx
  let lc := min recvIdx commitIndex
  ⟨sender, .appendEntriesRequest termNode prevIdx prevTerm entries lc, receiver⟩

/-- Explicit field characterization of `createAppendEntriesMsg`. -/
theorem createAppendEntriesMsg_eq (sender nextIdx termNode : ℕ) (log : LogType)
    (commitIndex receiver : ℕ) :
    createAppendEntriesMsg sender nextIdx termNode log commitIndex receiver =
      ⟨sender,
        .appendEntriesRequest termNode (nextIdx - 1)
          (if 1 < nextIdx then getTerm log (nextIdx - 1) else 0)
          (slice log (nextIdx - 1) (min log.length nextIdx))
          (min (min log.length nextIdx) commitIndex),
        receiver⟩ := by rfl

/-- Auxiliary recursive builder for a leader's `AppendEntriesRequest` broadcast set. -/
def createAppendEntriesSetHelper (n sender : ℕ) (nextIndex : ℕ → ℕ) (termNode : ℕ)
    (log : LogType) (commitIndex receiver : ℕ) : Finset NetworkPayload :=
  if _h : receiver < n then
    createAppendEntriesSetHelper n sender nextIndex termNode log commitIndex (receiver + 1) ∪
      if receiver ≠ sender then
        {createAppendEntriesMsg sender (nextIndex receiver) termNode log commitIndex receiver}
      else
        ∅
  else
    ∅
termination_by n - receiver

/-- Set of `AppendEntriesRequest` messages broadcast by a leader to all other servers
(`main.tex:408-416`). -/
def createAppendEntriesSet (n sender : ℕ) (nextIndex : ℕ → ℕ) (termNode : ℕ)
    (log : LogType) (commitIndex : ℕ) : Finset NetworkPayload :=
  createAppendEntriesSetHelper n sender nextIndex termNode log commitIndex 0

private theorem mem_createAppendEntriesSetHelper_iff (n sender : ℕ) (nextIndex : ℕ → ℕ)
    (termNode : ℕ) (log : LogType) (commitIndex receiver : ℕ) (msg : NetworkPayload) :
    msg ∈ createAppendEntriesSetHelper n sender nextIndex termNode log commitIndex receiver ↔
      ∃ r, receiver ≤ r ∧ r < n ∧ r ≠ sender ∧
        msg = createAppendEntriesMsg sender (nextIndex r) termNode log commitIndex r := by
  induction hk : n - receiver generalizing receiver with
  | zero =>
    have hge : ¬ receiver < n := by omega
    rw [createAppendEntriesSetHelper, dite_eq_right_iff.mpr (fun h => (hge h).elim)]
    simp only [Finset.notMem_empty, false_iff, not_exists, not_and]
    intro r h1 h2; omega
  | succ m ih =>
    have hlt : receiver < n := by omega
    rw [createAppendEntriesSetHelper, dite_eq_left_of_eq_true (eq_true hlt)]
    rw [Finset.mem_union, ih (receiver + 1) (by omega)]
    constructor
    · rintro (⟨r, hr1, hr2, hr3, hr4⟩ | hhere)
      · exact ⟨r, by omega, hr2, hr3, hr4⟩
      · split_ifs at hhere with hcond
        · rw [Finset.mem_singleton] at hhere
          exact ⟨receiver, le_rfl, hlt, hcond, hhere⟩
        · simp at hhere
    · rintro ⟨r, hr1, hr2, hr3, hr4⟩
      by_cases heq : r = receiver
      · subst heq
        right
        simp [hr3, hr4]
      · left
        exact ⟨r, by omega, hr2, hr3, hr4⟩

/-- Exact membership characterization of `createAppendEntriesSet`. -/
theorem mem_createAppendEntriesSet_iff {n sender : ℕ} {nextIndex : ℕ → ℕ} {termNode : ℕ}
    {log : LogType} {commitIndex : ℕ} {msg : NetworkPayload} :
    msg ∈ createAppendEntriesSet n sender nextIndex termNode log commitIndex ↔
      ∃ r, r < n ∧ r ≠ sender ∧
        msg = createAppendEntriesMsg sender (nextIndex r) termNode log commitIndex r := by
  unfold createAppendEntriesSet
  rw [mem_createAppendEntriesSetHelper_iff]
  constructor
  · rintro ⟨r, _, h1, h2, h3⟩; exact ⟨r, h1, h2, h3⟩
  · rintro ⟨r, h1, h2, h3⟩; exact ⟨r, Nat.zero_le r, h1, h2, h3⟩

/-- Log up-to-dateness comparison for `RequestVote` (`main.tex:398-399`): a candidate's log
`(endLogIndex, endLogTerm)` is at least as up-to-date as `log`. -/
def logUpToDate (log : LogType) (endLogIndex endLogTerm : ℕ) : Bool :=
  decide (lastTerm log < endLogTerm ∨ (endLogTerm = lastTerm log ∧ log.length ≤ endLogIndex))

/-- Propositional characterization of `logUpToDate`. -/
theorem logUpToDate_eq_true_iff {log : LogType} {endLogIndex endLogTerm : ℕ} :
    logUpToDate log endLogIndex endLogTerm = true ↔
      lastTerm log < endLogTerm ∨ (endLogTerm = lastTerm log ∧ log.length ≤ endLogIndex) := by
  simp [logUpToDate]

/-- Log consistency check for `AppendEntries` (`main.tex:412-413`): either `prevLogIndex = 0`,
or `log` has an entry at 1-indexed `prevLogIndex` with term `prevLogTerm`. -/
def logOK (log : LogType) (prevLogIndex prevLogTerm : ℕ) : Bool :=
  decide (prevLogIndex = 0 ∨ (prevLogIndex ≤ log.length ∧ getTerm log prevLogIndex = prevLogTerm))

/-- Propositional characterization of `logOK`. -/
theorem logOK_eq_true_iff {log : LogType} {prevLogIndex prevLogTerm : ℕ} :
    logOK log prevLogIndex prevLogTerm = true ↔
      prevLogIndex = 0 ∨ (prevLogIndex ≤ log.length ∧ getTerm log prevLogIndex = prevLogTerm) := by
  simp [logOK]

/-- Log reconciliation when a follower accepts `AppendEntries` (`main.tex:418-419`):
heartbeats (`entries = []`) leave `log` unchanged; for a non-empty entry batch starting at
0-indexed `prevIdx`, conflicting subsequent entries are removed and `entries` are appended,
whereas a matching entry already present at `prevIdx` leaves `log` intact. -/
def reconcileLog (log : LogType) (prevIdx : ℕ) (entries : LogType) : LogType :=
  match entries with
  | [] => log
  | e :: _ =>
    if h : prevIdx < log.length then
      if (log[prevIdx]'h).term = e.term then log
      else log.take prevIdx ++ entries
    else
      log.take prevIdx ++ entries

@[simp]
theorem reconcileLog_nil (log : LogType) (prevIdx : ℕ) :
    reconcileLog log prevIdx [] = log := by rfl

/-- Characterization of `reconcileLog` on a singleton entry `[e]`. -/
theorem reconcileLog_singleton (log : LogType) (prevIdx : ℕ) (e : LogEntry) :
    reconcileLog log prevIdx [e] =
      if h : prevIdx < log.length then
        if (log[prevIdx]'h).term = e.term then log
        else log.take prevIdx ++ [e]
      else
        log.take prevIdx ++ [e] := by rfl

/-! ## Operational Semantics: The Raft Labelled Transition System (`main.tex:155-429`) -/

/-- Initial state of a single Raft node (`Follower`, term `0`, empty log, `main.tex:351`). -/
def initNodeState : NodeState where
  role := .follower
  currentTerm := 0
  log := []
  commitIndex := 0
  votedFor := none
  voterLog := ∅
  nextIndex := fun _ => 0
  matchIndex := fun _ => 0
  replyToBeSent := none

@[simp] theorem initNodeState_role : initNodeState.role = .follower := by rfl
@[simp] theorem initNodeState_currentTerm : initNodeState.currentTerm = 0 := by rfl
@[simp] theorem initNodeState_log : initNodeState.log = [] := by rfl
@[simp] theorem initNodeState_commitIndex : initNodeState.commitIndex = 0 := by rfl
@[simp] theorem initNodeState_votedFor : initNodeState.votedFor = none := by rfl
@[simp] theorem initNodeState_voterLog : initNodeState.voterLog = ∅ := by rfl
@[simp] theorem initNodeState_nextIndex (j : ℕ) : initNodeState.nextIndex j = 0 := by rfl
@[simp] theorem initNodeState_matchIndex (j : ℕ) : initNodeState.matchIndex j = 0 := by rfl
@[simp] theorem initNodeState_replyToBeSent : initNodeState.replyToBeSent = none := by rfl

/-- Initial global state of `Client(1) || Node(0) || ... || Node(N-1) || Network({})`
(`main.tex:159-167, 204, 351`). -/
def initState (_cfg : RaftConfig) : GlobalState where
  clientNextID := 1
  nodes := fun _ => initNodeState
  network := ∅

@[simp]
theorem initState_clientNextID (cfg : RaftConfig) : (initState cfg).clientNextID = 1 := by rfl

@[simp]
theorem initState_nodes (cfg : RaftConfig) (id : ℕ) :
    (initState cfg).nodes id = initNodeState := by rfl

@[simp]
theorem initState_network (cfg : RaftConfig) : (initState cfg).network = ∅ := by rfl

/-- Node update helper for receiving a `RequestVoteRequest` with a strictly higher term. -/
def handleRequestVoteHigher (id : ℕ) (node : NodeState) (sender t endIdx endTerm : ℕ) :
    NodeState :=
  let granted := logUpToDate node.log endIdx endTerm
  { node with
    role := .follower
    currentTerm := t
    votedFor := if granted then some sender else none
    voterLog := ∅
    replyToBeSent := some ⟨id, .requestVoteResponse t granted, sender⟩ }

/-- Explicit equation for `handleRequestVoteHigher`. -/
theorem handleRequestVoteHigher_eq (id : ℕ) (node : NodeState) (sender t endIdx endTerm : ℕ) :
    handleRequestVoteHigher id node sender t endIdx endTerm =
      { node with
        role := .follower
        currentTerm := t
        votedFor := if logUpToDate node.log endIdx endTerm then some sender else none
        voterLog := ∅
        replyToBeSent :=
          some ⟨id, .requestVoteResponse t (logUpToDate node.log endIdx endTerm), sender⟩ } := by
  rfl

/-- Node update helper for receiving a `RequestVoteRequest` in the same term. -/
def handleRequestVoteSame (id : ℕ) (node : NodeState) (sender t endIdx endTerm : ℕ) :
    NodeState :=
  let granted := logUpToDate node.log endIdx endTerm &&
    decide (node.votedFor = none ∨ node.votedFor = some sender)
  { node with
    votedFor := if granted then some sender else node.votedFor
    replyToBeSent := some ⟨id, .requestVoteResponse t granted, sender⟩ }

/-- Explicit equation for `handleRequestVoteSame`. -/
theorem handleRequestVoteSame_eq (id : ℕ) (node : NodeState) (sender t endIdx endTerm : ℕ) :
    handleRequestVoteSame id node sender t endIdx endTerm =
      let granted := logUpToDate node.log endIdx endTerm &&
        decide (node.votedFor = none ∨ node.votedFor = some sender)
      { node with
        votedFor := if granted then some sender else node.votedFor
        replyToBeSent := some ⟨id, .requestVoteResponse t granted, sender⟩ } := by rfl

/-- Node update helper for receiving a `RequestVoteResponse` with term `≥ currentTerm`. -/
def handleRequestVoteResponse (cfg : RaftConfig) (node : NodeState) (sender t : ℕ)
    (granted : Bool) : NodeState :=
  if node.currentTerm < t then
    { node with role := .follower, currentTerm := t, votedFor := none, voterLog := ∅ }
  else if node.role = .candidate ∧ granted = true then
    let vl := insert sender node.voterLog
    if majority cfg.numberOfServers ≤ vl.card then
      { node with
        role := .leader
        voterLog := vl
        nextIndex := fun _ => node.log.length + 1
        matchIndex := fun _ => 0 }
    else
      { node with voterLog := vl }
  else
    node

/-- Explicit equation for `handleRequestVoteResponse`. -/
theorem handleRequestVoteResponse_eq (cfg : RaftConfig) (node : NodeState) (sender t : ℕ)
    (granted : Bool) :
    handleRequestVoteResponse cfg node sender t granted =
      if node.currentTerm < t then
        { node with role := .follower, currentTerm := t, votedFor := none, voterLog := ∅ }
      else if node.role = .candidate ∧ granted = true then
        let vl := insert sender node.voterLog
        if majority cfg.numberOfServers ≤ vl.card then
          { node with
            role := .leader
            voterLog := vl
            nextIndex := fun _ => node.log.length + 1
            matchIndex := fun _ => 0 }
        else
          { node with voterLog := vl }
      else
        node := by rfl

/-- Node update helper for receiving an `AppendEntriesRequest` with term `≥ currentTerm`. -/
def handleAppendEntriesRequest (id : ℕ) (node : NodeState)
    (sender t prevIdx prevTerm : ℕ) (entries : LogType) (leaderCommit : ℕ) : NodeState :=
  let stepDown := decide (node.currentTerm < t)
  let ok := logOK node.log prevIdx prevTerm
  let newLog := if ok then reconcileLog node.log prevIdx entries else node.log
  let newMatch := prevIdx + entries.length
  let newCI := if ok then max node.commitIndex (min leaderCommit newMatch) else node.commitIndex
  let resp :=
    if ok then RPC.appendEntriesResponse t true newMatch
    else RPC.appendEntriesResponse t false 0
  { node with
    role := .follower
    currentTerm := t
    votedFor := if stepDown then none else node.votedFor
    voterLog := if stepDown then ∅ else node.voterLog
    log := newLog
    commitIndex := newCI
    replyToBeSent := some ⟨id, resp, sender⟩ }

/-- Explicit equation for `handleAppendEntriesRequest`. -/
theorem handleAppendEntriesRequest_eq (id : ℕ) (node : NodeState)
    (sender t prevIdx prevTerm : ℕ) (entries : LogType) (leaderCommit : ℕ) :
    handleAppendEntriesRequest id node sender t prevIdx prevTerm entries leaderCommit =
      let stepDown := decide (node.currentTerm < t)
      let ok := logOK node.log prevIdx prevTerm
      let newLog := if ok then reconcileLog node.log prevIdx entries else node.log
      let newMatch := prevIdx + entries.length
      let newCI := if ok then max node.commitIndex (min leaderCommit newMatch) else node.commitIndex
      let resp :=
        if ok then RPC.appendEntriesResponse t true newMatch
        else RPC.appendEntriesResponse t false 0
      { node with
        role := .follower
        currentTerm := t
        votedFor := if stepDown then none else node.votedFor
        voterLog := if stepDown then ∅ else node.voterLog
        log := newLog
        commitIndex := newCI
        replyToBeSent := some ⟨id, resp, sender⟩ } := by rfl

/-- Node update helper for receiving an `AppendEntriesResponse` with term `≥ currentTerm`. -/
def handleAppendEntriesResponse (node : NodeState) (sender t : ℕ)
    (success : Bool) (matchIdx : ℕ) : NodeState :=
  if node.currentTerm < t then
    { node with role := .follower, currentTerm := t, votedFor := none, voterLog := ∅ }
  else if node.role = .leader then
    if success then
      { node with
        nextIndex := Function.update node.nextIndex sender
          (max (node.nextIndex sender) (matchIdx + 1))
        matchIndex := Function.update node.matchIndex sender
          (max (node.matchIndex sender) matchIdx) }
    else
      { node with
        nextIndex := Function.update node.nextIndex sender
          (max 1 (node.nextIndex sender - 1)) }
  else
    node

/-- Explicit equation for `handleAppendEntriesResponse`. -/
theorem handleAppendEntriesResponse_eq (node : NodeState) (sender t : ℕ)
    (success : Bool) (matchIdx : ℕ) :
    handleAppendEntriesResponse node sender t success matchIdx =
      if node.currentTerm < t then
        { node with role := .follower, currentTerm := t, votedFor := none, voterLog := ∅ }
      else if node.role = .leader then
        if success then
          { node with
            nextIndex := Function.update node.nextIndex sender
              (max (node.nextIndex sender) (matchIdx + 1))
            matchIndex := Function.update node.matchIndex sender
              (max (node.matchIndex sender) matchIdx) }
        else
          { node with
            nextIndex := Function.update node.nextIndex sender
              (max 1 (node.nextIndex sender - 1)) }
      else
        node := by rfl

/-- Single-step labelled transition relation of the mCRL2 Raft cluster
(`main.tex:159-429, 475`). -/
inductive RaftStep (cfg : RaftConfig) : GlobalState → Action → GlobalState → Prop
  /-- Election timeout: a non-crashed, non-leader node increments its term (`< maxTerm`),
  becomes `candidate`, votes for itself, and resets `replyToBeSent` (`main.tex:286-288`). -/
  | timeout {s : GlobalState} {id : ℕ}
      (hid : id < cfg.numberOfServers)
      (hnc : (s.nodes id).role ≠ .crashed)
      (hnl : (s.nodes id).role ≠ .leader)
      (hterm : (s.nodes id).currentTerm < cfg.maxTerm) :
      RaftStep cfg s .timeout
        { s with
          nodes := Function.update s.nodes id
            { s.nodes id with
              role := .candidate
              currentTerm := (s.nodes id).currentTerm + 1
              votedFor := some id
              voterLog := {id}
              replyToBeSent := none } }
  /-- Send a pending RPC reply to the network (`sendRPC`, `main.tex:162, 234-236, 393`). -/
  | sendReply {s : GlobalState} {id : ℕ} {msg : NetworkPayload}
      (hid : id < cfg.numberOfServers)
      (hnc : (s.nodes id).role ≠ .crashed)
      (hrep : (s.nodes id).replyToBeSent = some msg)
      (hcap : s.network.card < cfg.networkSize) :
      RaftStep cfg s (.sendRPC msg)
        { s with
          nodes := Function.update s.nodes id { s.nodes id with replyToBeSent := none }
          network := insert msg s.network }
  /-- Candidate broadcasts `RequestVoteRequest` to all other servers not in `voterLog`
  (`sendRPCset`, `main.tex:164, 238-240, 364-386`). -/
  | sendRequestVoteSet {s : GlobalState} {id : ℕ}
      (hid : id < cfg.numberOfServers)
      (hcand : (s.nodes id).role = .candidate)
      (hnone : (s.nodes id).replyToBeSent = none)
      (hcap : s.network.card + cfg.numberOfServers < cfg.networkSize + 1) :
      RaftStep cfg s
        (.sendRPCset (createRequestVoteSet cfg.numberOfServers id (s.nodes id).currentTerm
          (s.nodes id).log.length (lastTerm (s.nodes id).log) (s.nodes id).voterLog))
        { s with
          network := s.network ∪ createRequestVoteSet cfg.numberOfServers id
            (s.nodes id).currentTerm (s.nodes id).log.length (lastTerm (s.nodes id).log)
            (s.nodes id).voterLog }
  /-- Synchronous client command accepted by a `leader` (`clientCommand`,
  `main.tex:161, 200-203, 353, 408`). -/
  | clientCommand {s : GlobalState} {id : ℕ}
      (hid : id < cfg.numberOfServers)
      (hlead : (s.nodes id).role = .leader)
      (hnone : (s.nodes id).replyToBeSent = none)
      (hcmd : s.clientNextID ≤ cfg.numberOfClientRequests) :
      RaftStep cfg s (.clientCommand s.clientNextID)
        { s with
          clientNextID := s.clientNextID + 1
          nodes := Function.update s.nodes id
            { s.nodes id with
              log := (s.nodes id).log ++ [⟨(s.nodes id).currentTerm, s.clientNextID⟩] } }
  /-- Leader broadcasts `AppendEntriesRequest` (or heartbeats) to all other servers
  (`sendRPCset`, `main.tex:164, 238-240, 408-416`). -/
  | sendAppendEntriesSet {s : GlobalState} {id : ℕ}
      (hid : id < cfg.numberOfServers)
      (hlead : (s.nodes id).role = .leader)
      (hnone : (s.nodes id).replyToBeSent = none)
      (hcap : s.network.card + cfg.numberOfServers < cfg.networkSize + 1) :
      RaftStep cfg s
        (.sendRPCset (createAppendEntriesSet cfg.numberOfServers id (s.nodes id).nextIndex
          (s.nodes id).currentTerm (s.nodes id).log (s.nodes id).commitIndex))
        { s with
          network := s.network ∪ createAppendEntriesSet cfg.numberOfServers id
            (s.nodes id).nextIndex (s.nodes id).currentTerm (s.nodes id).log
            (s.nodes id).commitIndex }
  /-- Leader advances its commit index when a current-term entry is replicated on a majority
  (`advanceCommitIndex`, `main.tex:160, 421-428, 545-555`). -/
  | advanceCommitIndex {s : GlobalState} {id : ℕ}
      (hid : id < cfg.numberOfServers)
      (hlead : (s.nodes id).role = .leader)
      (hnone : (s.nodes id).replyToBeSent = none)
      (hok : isAdvanceCommitIndexOk (s.nodes id).log (s.nodes id).commitIndex
        (findMaxAgreeIndex cfg.numberOfServers (s.nodes id).log.length (s.nodes id).matchIndex)
        (s.nodes id).currentTerm) :
      RaftStep cfg s
        (.advanceCommitIndex (s.nodes id).commitIndex
          (findMaxAgreeIndex cfg.numberOfServers (s.nodes id).log.length (s.nodes id).matchIndex)
          (s.nodes id).currentTerm (s.nodes id).log)
        { s with
          nodes := Function.update s.nodes id
            { s.nodes id with
              commitIndex := findMaxAgreeIndex cfg.numberOfServers
                (s.nodes id).log.length (s.nodes id).matchIndex } }
  /-- Discard a stale RPC whose term is strictly smaller than `currentTerm`
  (`main.tex:390, 631-633`). -/
  | receiveStale {s : GlobalState} {id : ℕ} {msg : NetworkPayload}
      (hid : id < cfg.numberOfServers)
      (hnc : (s.nodes id).role ≠ .crashed)
      (hnone : (s.nodes id).replyToBeSent = none)
      (hmem : msg ∈ s.network)
      (hrec : msg.receiverID = id)
      (hstale : msg.rpc.term < (s.nodes id).currentTerm) :
      RaftStep cfg s (.receiveRPC msg) { s with network := s.network.erase msg }
  /-- Receive a `RequestVoteRequest` with a strictly higher term (`main.tex:391-399`). -/
  | receiveRequestVoteHigher {s : GlobalState} {id : ℕ} {msg : NetworkPayload}
      {t endIdx endTerm : ℕ}
      (hid : id < cfg.numberOfServers)
      (hnc : (s.nodes id).role ≠ .crashed)
      (hnone : (s.nodes id).replyToBeSent = none)
      (hmem : msg ∈ s.network)
      (hrec : msg.receiverID = id)
      (hrpc : msg.rpc = .requestVoteRequest t endIdx endTerm)
      (hgt : (s.nodes id).currentTerm < t) :
      RaftStep cfg s (.receiveRPC msg)
        { s with
          nodes := Function.update s.nodes id
            (handleRequestVoteHigher id (s.nodes id) msg.senderID t endIdx endTerm)
          network := s.network.erase msg }
  /-- Receive a `RequestVoteRequest` with the same term (`main.tex:397-399`). -/
  | receiveRequestVoteSame {s : GlobalState} {id : ℕ} {msg : NetworkPayload}
      {t endIdx endTerm : ℕ}
      (hid : id < cfg.numberOfServers)
      (hnc : (s.nodes id).role ≠ .crashed)
      (hnone : (s.nodes id).replyToBeSent = none)
      (hmem : msg ∈ s.network)
      (hrec : msg.receiverID = id)
      (hrpc : msg.rpc = .requestVoteRequest t endIdx endTerm)
      (heq : t = (s.nodes id).currentTerm) :
      RaftStep cfg s (.receiveRPC msg)
        { s with
          nodes := Function.update s.nodes id
            (handleRequestVoteSame id (s.nodes id) msg.senderID t endIdx endTerm)
          network := s.network.erase msg }
  /-- Receive a `RequestVoteResponse` with term `≥ currentTerm` (`main.tex:400-401`, Fig. 1). -/
  | receiveRequestVoteResponse {s : GlobalState} {id : ℕ} {msg : NetworkPayload}
      {t : ℕ} {granted : Bool}
      (hid : id < cfg.numberOfServers)
      (hnc : (s.nodes id).role ≠ .crashed)
      (hnone : (s.nodes id).replyToBeSent = none)
      (hmem : msg ∈ s.network)
      (hrec : msg.receiverID = id)
      (hrpc : msg.rpc = .requestVoteResponse t granted)
      (hge : (s.nodes id).currentTerm ≤ t) :
      RaftStep cfg s (.receiveRPC msg)
        { s with
          nodes := Function.update s.nodes id
            (handleRequestVoteResponse cfg (s.nodes id) msg.senderID t granted)
          network := s.network.erase msg }
  /-- Receive an `AppendEntriesRequest` with term `≥ currentTerm`
  (`main.tex:391, 402, 412-420`). -/
  | receiveAppendEntriesRequest {s : GlobalState} {id : ℕ} {msg : NetworkPayload}
      {t prevIdx prevTerm leaderCommit : ℕ} {entries : LogType}
      (hid : id < cfg.numberOfServers)
      (hnc : (s.nodes id).role ≠ .crashed)
      (hnone : (s.nodes id).replyToBeSent = none)
      (hmem : msg ∈ s.network)
      (hrec : msg.receiverID = id)
      (hrpc : msg.rpc = .appendEntriesRequest t prevIdx prevTerm entries leaderCommit)
      (hge : (s.nodes id).currentTerm ≤ t) :
      RaftStep cfg s (.receiveRPC msg)
        { s with
          nodes := Function.update s.nodes id
            (handleAppendEntriesRequest id (s.nodes id) msg.senderID t prevIdx prevTerm
              entries leaderCommit)
          network := s.network.erase msg }
  /-- Receive an `AppendEntriesResponse` with term `≥ currentTerm` (`main.tex:414-420`). -/
  | receiveAppendEntriesResponse {s : GlobalState} {id : ℕ} {msg : NetworkPayload}
      {t matchIdx : ℕ} {success : Bool}
      (hid : id < cfg.numberOfServers)
      (hnc : (s.nodes id).role ≠ .crashed)
      (hnone : (s.nodes id).replyToBeSent = none)
      (hmem : msg ∈ s.network)
      (hrec : msg.receiverID = id)
      (hrpc : msg.rpc = .appendEntriesResponse t success matchIdx)
      (hge : (s.nodes id).currentTerm ≤ t) :
      RaftStep cfg s (.receiveRPC msg)
        { s with
          nodes := Function.update s.nodes id
            (handleAppendEntriesResponse (s.nodes id) msg.senderID t success matchIdx)
          network := s.network.erase msg }
  /-- Node crash when crashing is enabled (`main.tex:277, 291, 333-337`, Fig. 1). -/
  | crash {s : GlobalState} {id : ℕ}
      (hcrash : cfg.crashing = true)
      (hid : id < cfg.numberOfServers)
      (hnc : (s.nodes id).role ≠ .crashed) :
      RaftStep cfg s .crash
        { s with nodes := Function.update s.nodes id { s.nodes id with role := .crashed } }
  /-- Crashed node resumes as a `follower`, retaining persistent `(currentTerm, votedFor, log)`
  and resetting volatile fields (`main.tex:291, 298, 395`, Fig. 1). -/
  | resume {s : GlobalState} {id : ℕ}
      (hcrash : cfg.crashing = true)
      (hid : id < cfg.numberOfServers)
      (hcr : (s.nodes id).role = .crashed) :
      RaftStep cfg s .resume
        { s with
          nodes := Function.update s.nodes id
            { s.nodes id with
              role := .follower
              commitIndex := 0
              voterLog := ∅
              nextIndex := fun _ => 0
              matchIndex := fun _ => 0
              replyToBeSent := none } }
  /-- Lossy network drops a buffered message (`lose`, `main.tex:253-265`). -/
  | lose {s : GlobalState} {msg : NetworkPayload}
      (hlossy : cfg.lossy = true)
      (hmem : msg ∈ s.network) :
      RaftStep cfg s .lose { s with network := s.network.erase msg }
  /-- Verification self-loop exposing a leader's ID and term (`exposeLeader`, `main.tex:488`). -/
  | exposeLeader {s : GlobalState} {id : ℕ}
      (hid : id < cfg.numberOfServers)
      (hlead : (s.nodes id).role = .leader) :
      RaftStep cfg s (.exposeLeader id (s.nodes id).currentTerm) s
  /-- Verification self-loop exposing a non-crashed node's log (`exposeLog`, `main.tex:527`). -/
  | exposeLog {s : GlobalState} {id : ℕ}
      (hid : id < cfg.numberOfServers)
      (hnc : (s.nodes id).role ≠ .crashed) :
      RaftStep cfg s
        (.exposeLog id (s.nodes id).currentTerm (s.nodes id).commitIndex (s.nodes id).log) s
  /-- Verification self-loop exposing a leader's term and log (`exposeLogLeader`,
  `main.tex:544`). -/
  | exposeLogLeader {s : GlobalState} {id : ℕ}
      (hid : id < cfg.numberOfServers)
      (hlead : (s.nodes id).role = .leader) :
      RaftStep cfg s (.exposeLogLeader (s.nodes id).currentTerm (s.nodes id).log) s

/-- The Raft protocol as a canonical `Cslib.LTS` (`main.tex:145-429`). -/
def raftLTS (cfg : RaftConfig) : LTS GlobalState Action where
  Tr := RaftStep cfg

@[simp]
theorem raftLTS_tr (cfg : RaftConfig) (s : GlobalState) (a : Action) (s' : GlobalState) :
    (raftLTS cfg).Tr s a s' ↔ RaftStep cfg s a s' := by rfl

/-- Inversion lemma for `exposeLeader` transitions. -/
theorem raftStep_exposeLeader_iff {cfg : RaftConfig} {s s' : GlobalState} {id term : ℕ} :
    RaftStep cfg s (.exposeLeader id term) s' ↔
      s' = s ∧ id < cfg.numberOfServers ∧ (s.nodes id).role = .leader ∧
        (s.nodes id).currentTerm = term := by
  constructor
  · intro h
    cases h with
    | exposeLeader hid hlead => exact ⟨rfl, hid, hlead, rfl⟩
  · rintro ⟨rfl, hid, hlead, rfl⟩
    exact RaftStep.exposeLeader hid hlead

/-- Inversion lemma for `exposeLog` transitions. -/
theorem raftStep_exposeLog_iff {cfg : RaftConfig} {s s' : GlobalState}
    {id term ci : ℕ} {log : LogType} :
    RaftStep cfg s (.exposeLog id term ci log) s' ↔
      s' = s ∧ id < cfg.numberOfServers ∧ (s.nodes id).role ≠ .crashed ∧
        (s.nodes id).currentTerm = term ∧ (s.nodes id).commitIndex = ci ∧
        (s.nodes id).log = log := by
  constructor
  · intro h
    cases h with
    | exposeLog hid hnc => exact ⟨rfl, hid, hnc, rfl, rfl, rfl⟩
  · rintro ⟨rfl, hid, hnc, rfl, rfl, rfl⟩
    exact RaftStep.exposeLog hid hnc

/-- Inversion lemma for `exposeLogLeader` transitions. -/
theorem raftStep_exposeLogLeader_iff {cfg : RaftConfig} {s s' : GlobalState}
    {term : ℕ} {log : LogType} :
    RaftStep cfg s (.exposeLogLeader term log) s' ↔
      s' = s ∧ ∃ id, id < cfg.numberOfServers ∧ (s.nodes id).role = .leader ∧
        (s.nodes id).currentTerm = term ∧ (s.nodes id).log = log := by
  constructor
  · intro h
    cases h with
    | exposeLogLeader hid hlead => exact ⟨rfl, _, hid, hlead, rfl, rfl⟩
  · rintro ⟨rfl, id, hid, hlead, rfl, rfl⟩
    exact RaftStep.exposeLogLeader hid hlead

/-! ## Modal μ-Calculus Specifications (`main.tex:485-588`) -/

/-- **Election Safety** (`main.tex:491-494`):
`[true*] ∀ id1 termx. [exposeLeader(id1, termx)] [true*] ∀ id2. (id1 ≠ id2) →
[exposeLeader(id2, termx)] false`. -/
def electionSafetyFormula (cfg : RaftConfig) : Set GlobalState :=
  boxStar (raftLTS cfg)
    {s | ∀ id1 termx, s ∈ boxLabel (raftLTS cfg) (.exposeLeader id1 termx)
      (boxStar (raftLTS cfg)
        {s' | ∀ id2, id1 ≠ id2 →
          s' ∈ boxLabel (raftLTS cfg) (.exposeLeader id2 termx) ∅})}

/-- **Leader Reachability** (`main.tex:501-503`):
`⟨true*⟩ ∃ id1 termx. ⟨exposeLeader(id1, termx)⟩ true`. -/
def leaderReachableFormula (cfg : RaftConfig) : Set GlobalState :=
  diamondStar (raftLTS cfg)
    {s | ∃ id1 termx, s ∈ diamondLabel (raftLTS cfg) (.exposeLeader id1 termx) Set.univ}

/-- **Two Distinct Leaders Reachability** (`main.tex:507-510`):
`⟨true*⟩ ∃ id1 termx. ⟨exposeLeader(id1, termx)⟩ ⟨true*⟩ ∃ id2 termy.
val(id1 ≠ id2) ∧ ⟨exposeLeader(id2, termy)⟩ true`. -/
def twoDistinctLeadersFormula (cfg : RaftConfig) : Set GlobalState :=
  diamondStar (raftLTS cfg)
    {s | ∃ id1 termx, s ∈ diamondLabel (raftLTS cfg) (.exposeLeader id1 termx)
      (diamondStar (raftLTS cfg)
        {s' | ∃ id2 termy, id1 ≠ id2 ∧
          s' ∈ diamondLabel (raftLTS cfg) (.exposeLeader id2 termy) Set.univ})}

/-- Monotone fixed-point operator for the parameterized least fixed point `μ X(id, n)`
of `main.tex:515-518`. -/
def alternatingLeadersOp (cfg : RaftConfig) :
    ((ℕ × ℕ) → Set GlobalState) →o ((ℕ × ℕ) → Set GlobalState) where
  toFun X p :=
    {s | cfg.maxTerm ≤ p.2 ∨
      s ∈ diamondAny (raftLTS cfg) (X p) ∨
      ∃ id2 termy, p.1 ≠ id2 ∧
        s ∈ diamondLabel (raftLTS cfg) (.exposeLeader id2 termy) (X (id2, p.2 + 1))}
  monotone' X Y hXY p s hs := by
    rcases hs with hge | hstep | ⟨id2, termy, hne, hlab⟩
    · exact Or.inl hge
    · exact Or.inr (Or.inl (diamondAny_mono (raftLTS cfg) (hXY p) hstep))
    · exact Or.inr (Or.inr
        ⟨id2, termy, hne, diamondLabel_mono (raftLTS cfg) _ (hXY (id2, p.2 + 1)) hlab⟩)

/-- Membership characterization for one application of `alternatingLeadersOp`. -/
theorem mem_alternatingLeadersOp_iff {cfg : RaftConfig}
    {X : (ℕ × ℕ) → Set GlobalState} {p : ℕ × ℕ} {s : GlobalState} :
    s ∈ alternatingLeadersOp cfg X p ↔
      cfg.maxTerm ≤ p.2 ∨
      s ∈ diamondAny (raftLTS cfg) (X p) ∨
      ∃ id2 termy, p.1 ≠ id2 ∧
        s ∈ diamondLabel (raftLTS cfg) (.exposeLeader id2 termy) (X (id2, p.2 + 1)) := by rfl

/-- **Alternating Leaders Least Fixed Point** (`main.tex:515-518`):
`μ X(id = 1, n = 0). (val(n ≥ MaxTerm) ∨ ⟨true⟩ X(id, n) ∨
∃ id2 termy. val(id ≠ id2) ∧ ⟨exposeLeader(id2, termy)⟩ X(id2, n + 1))`. -/
def alternatingLeadersFormula (cfg : RaftConfig) : Set GlobalState :=
  muParam (alternatingLeadersOp cfg) (1, 0)

/-- **Full 0-indexed Log Matching** (`main.tex:523-539`): if two exposed logs share an entry
with the same term at 0-indexed position `index`, then they coincide on `slice(_, 0, index + 1)`
(all entries `0 .. index`). -/
def logMatchingFullFormula (cfg : RaftConfig) : Set GlobalState :=
  boxStar (raftLTS cfg)
    {s | ∀ id1 term1 ci1 log1, log1 ≠ [] →
      s ∈ boxLabel (raftLTS cfg) (.exposeLog id1 term1 ci1 log1)
        (boxStar (raftLTS cfg)
          {s' | ∀ id2 term2 index ci2 log2,
            (h1 : index < log1.length) → (h2 : index < log2.length) →
            id1 ≠ id2 → log2 ≠ [] →
            (log1[index]'h1).term = (log2[index]'h2).term →
            s' ∈ boxLabel (raftLTS cfg) (.exposeLog id2 term2 ci2 log2)
              { _s'' | slice log1 0 (index + 1) = slice log2 0 (index + 1) }})}

/-- **Literal Log Matching Formula** (`main.tex:529-536`):
matches the paper's literal mCRL2 formula comparing `log1.index == log2.index` and
`slice(log1, 1, index + 1) == slice(log2, 1, index + 1)`. -/
def logMatchingFormula (cfg : RaftConfig) : Set GlobalState :=
  boxStar (raftLTS cfg)
    {s | ∀ id1 term1 ci1 log1, log1 ≠ [] →
      s ∈ boxLabel (raftLTS cfg) (.exposeLog id1 term1 ci1 log1)
        (boxStar (raftLTS cfg)
          {s' | ∀ id2 term2 index ci2 log2,
            (h1 : index < log1.length) → (h2 : index < log2.length) →
            id1 ≠ id2 → log2 ≠ [] →
            log1[index]'h1 = log2[index]'h2 →
            s' ∈ boxLabel (raftLTS cfg) (.exposeLog id2 term2 ci2 log2)
              { _s'' | slice log1 1 (index + 1) = slice log2 1 (index + 1) }})}

/-- **Leader Completeness (1-indexed committed entries)** (`main.tex:541-556`):
invariantly, after `advanceCommitIndex(currentCommitIndex, nextCommitIndex, term1, log1)`,
every leader in any future term `term2 > term1` contains every newly committed 1-indexed entry
`log1[index - 1]` (`currentCommitIndex < index ≤ nextCommitIndex`) at the same index (and in
particular as a member of `log2`). -/
def leaderCompletenessFormula (cfg : RaftConfig) : Set GlobalState :=
  boxStar (raftLTS cfg)
    {s | ∀ curCI nextCI term1 log1,
      s ∈ boxLabel (raftLTS cfg) (.advanceCommitIndex curCI nextCI term1 log1)
        (boxStar (raftLTS cfg)
          {s' | ∀ term2 index log2,
            term1 < term2 → curCI < index → index ≤ nextCI →
            s' ∈ boxLabel (raftLTS cfg) (.exposeLogLeader term2 log2)
              { _s'' | ∃ e, log1[index - 1]? = some e ∧
                log2[index - 1]? = some e ∧ e ∈ log2 }})}

/-- **Literal 0-indexed reading of the Leader Completeness formula** (`main.tex:548-554`):
uses 0-indexed `log1[index]?` directly for `currentCommitIndex < index ≤ nextCommitIndex`.
As shown in `literal_zero_indexed_leader_completeness_false`, this literal 0-indexed reading
fails on `table1Config5` because `log1[index]` addresses an uncommitted entry (or is out of
bounds when `index = log1.length`). -/
def literalZeroIndexedLeaderCompletenessFormula (cfg : RaftConfig) : Set GlobalState :=
  boxStar (raftLTS cfg)
    {s | ∀ curCI nextCI term1 log1,
      s ∈ boxLabel (raftLTS cfg) (.advanceCommitIndex curCI nextCI term1 log1)
        (boxStar (raftLTS cfg)
          {s' | ∀ term2 index log2,
            term1 < term2 → curCI < index → index ≤ nextCI →
            s' ∈ boxLabel (raftLTS cfg) (.exposeLogLeader term2 log2)
              { _s'' | ∃ e, log1[index]? = some e ∧ e ∈ log2 }})}

/-- **Full 0-indexed State Machine Safety** (`main.tex:557-576`):
invariantly, if a node exposes a log with `commitIndex1 > 0` and later another node exposes
a log with `commitIndex2 ≥ commitIndex1`, then their full committed prefixes
`slice(log1, 0, commitIndex1)` and `slice(log2, 0, commitIndex1)` coincide. -/
def stateMachineSafetyFullFormula (cfg : RaftConfig) : Set GlobalState :=
  boxStar (raftLTS cfg)
    {s | ∀ id1 term1 ci1 log1, 0 < ci1 →
      s ∈ boxLabel (raftLTS cfg) (.exposeLog id1 term1 ci1 log1)
        (boxStar (raftLTS cfg)
          {s' | ∀ id2 term2 ci2 log2, id1 ≠ id2 → ci1 ≤ ci2 →
            s' ∈ boxLabel (raftLTS cfg) (.exposeLog id2 term2 ci2 log2)
              { _s'' | slice log1 0 ci1 = slice log2 0 ci1 }})}

/-- **Literal State Machine Safety Formula** (`main.tex:564-573`):
matches the paper's literal mCRL2 formula asserting
`slice(log1, 1, commitIndex1) == slice(log2, 1, commitIndex1)`. -/
def stateMachineSafetyFormula (cfg : RaftConfig) : Set GlobalState :=
  boxStar (raftLTS cfg)
    {s | ∀ id1 term1 ci1 log1, 0 < ci1 →
      s ∈ boxLabel (raftLTS cfg) (.exposeLog id1 term1 ci1 log1)
        (boxStar (raftLTS cfg)
          {s' | ∀ id2 term2 ci2 log2, id1 ≠ id2 → ci1 ≤ ci2 →
            s' ∈ boxLabel (raftLTS cfg) (.exposeLog id2 term2 ci2 log2)
              { _s'' | slice log1 1 ci1 = slice log2 1 ci1 }})}

/-- **State Machine Safety Liveness** (`main.tex:580-586`):
`⟨true*⟩ ∃ id1 term1 ci1 log1. val(ci1 > 0) ∧ ⟨exposeLog(id1, term1, ci1, log1)⟩
⟨true*⟩ ∃ id2 term2 ci2 log2. val(id1 ≠ id2 ∧ ci2 ≥ ci1) ∧
⟨exposeLog(id2, term2, ci2, log2)⟩ true`. -/
def stateMachineSafetyLivenessFormula (cfg : RaftConfig) : Set GlobalState :=
  diamondStar (raftLTS cfg)
    {s | ∃ id1 term1 ci1 log1, 0 < ci1 ∧
      s ∈ diamondLabel (raftLTS cfg) (.exposeLog id1 term1 ci1 log1)
        (diamondStar (raftLTS cfg)
          {s' | ∃ id2 term2 ci2 log2, id1 ≠ id2 ∧ ci1 ≤ ci2 ∧
            s' ∈ diamondLabel (raftLTS cfg) (.exposeLog id2 term2 ci2 log2) Set.univ})}

/-! ## Semantic Characterization Lemmas for Formulas and Configurations -/

/-- Membership characterization for `electionSafetyFormula`. -/
theorem mem_electionSafetyFormula_iff {cfg : RaftConfig} {s : GlobalState} :
    s ∈ electionSafetyFormula cfg ↔
      ∀ μs₁ s₁, (raftLTS cfg).MTr s μs₁ s₁ →
        ∀ id1 termx s₁', (raftLTS cfg).Tr s₁ (.exposeLeader id1 termx) s₁' →
          ∀ μs₂ s₂, (raftLTS cfg).MTr s₁' μs₂ s₂ →
            ∀ id2, id1 ≠ id2 → ∀ s₂', ¬(raftLTS cfg).Tr s₂ (.exposeLeader id2 termx) s₂' := by
  simp only [electionSafetyFormula, mem_boxStar_iff, Set.mem_ofPred_eq, mem_boxLabel_iff,
    Set.mem_empty_iff_false]

/-- Membership characterization for `leaderReachableFormula`. -/
theorem mem_leaderReachableFormula_iff {cfg : RaftConfig} {s : GlobalState} :
    s ∈ leaderReachableFormula cfg ↔
      ∃ μs s' id1 termx s'', (raftLTS cfg).MTr s μs s' ∧
        (raftLTS cfg).Tr s' (.exposeLeader id1 termx) s'' := by
  simp only [leaderReachableFormula, mem_diamondStar_iff, Set.mem_ofPred_eq,
    mem_diamondLabel_iff, Set.mem_univ, and_true]
  tauto

/-- Membership characterization for `twoDistinctLeadersFormula`. -/
theorem mem_twoDistinctLeadersFormula_iff {cfg : RaftConfig} {s : GlobalState} :
    s ∈ twoDistinctLeadersFormula cfg ↔
      ∃ μs₁ s₁ id1 termx s₁' μs₂ s₂ id2 termy s₂',
        (raftLTS cfg).MTr s μs₁ s₁ ∧
        (raftLTS cfg).Tr s₁ (.exposeLeader id1 termx) s₁' ∧
        (raftLTS cfg).MTr s₁' μs₂ s₂ ∧
        id1 ≠ id2 ∧
        (raftLTS cfg).Tr s₂ (.exposeLeader id2 termy) s₂' := by
  simp only [twoDistinctLeadersFormula, mem_diamondStar_iff, Set.mem_ofPred_eq,
    mem_diamondLabel_iff, Set.mem_univ, and_true]
  constructor
  · rintro ⟨μs₁, s₁, h1, id1, termx, s₁', htr1, μs₂, s₂, h2, id2, termy, hne, s₂', htr2⟩
    exact ⟨μs₁, s₁, id1, termx, s₁', μs₂, s₂, id2, termy, s₂', h1, htr1, h2, hne, htr2⟩
  · rintro ⟨μs₁, s₁, id1, termx, s₁', μs₂, s₂, id2, termy, s₂', h1, htr1, h2, hne, htr2⟩
    exact ⟨μs₁, s₁, h1, id1, termx, s₁', htr1, μs₂, s₂, h2, id2, termy, hne, s₂', htr2⟩

/-- Membership characterization for `alternatingLeadersFormula`. -/
theorem mem_alternatingLeadersFormula_iff {cfg : RaftConfig} {s : GlobalState} :
    s ∈ alternatingLeadersFormula cfg ↔ s ∈ muParam (alternatingLeadersOp cfg) (1, 0) := by rfl

/-- Membership characterization for `logMatchingFullFormula`. -/
theorem mem_logMatchingFullFormula_iff {cfg : RaftConfig} {s : GlobalState} :
    s ∈ logMatchingFullFormula cfg ↔
      ∀ μs₁ s₁, (raftLTS cfg).MTr s μs₁ s₁ →
        ∀ id1 term1 ci1 log1, log1 ≠ [] →
          ∀ s₁', (raftLTS cfg).Tr s₁ (.exposeLog id1 term1 ci1 log1) s₁' →
            ∀ μs₂ s₂, (raftLTS cfg).MTr s₁' μs₂ s₂ →
              ∀ id2 term2 index ci2 log2 (h1 : index < log1.length) (h2 : index < log2.length),
                id1 ≠ id2 → log2 ≠ [] →
                (log1[index]'h1).term = (log2[index]'h2).term →
                ∀ s₂', (raftLTS cfg).Tr s₂ (.exposeLog id2 term2 ci2 log2) s₂' →
                  slice log1 0 (index + 1) = slice log2 0 (index + 1) := by
  simp only [logMatchingFullFormula, mem_boxStar_iff, Set.mem_ofPred_eq, mem_boxLabel_iff]

/-- Membership characterization for `logMatchingFormula`. -/
theorem mem_logMatchingFormula_iff {cfg : RaftConfig} {s : GlobalState} :
    s ∈ logMatchingFormula cfg ↔
      ∀ μs₁ s₁, (raftLTS cfg).MTr s μs₁ s₁ →
        ∀ id1 term1 ci1 log1, log1 ≠ [] →
          ∀ s₁', (raftLTS cfg).Tr s₁ (.exposeLog id1 term1 ci1 log1) s₁' →
            ∀ μs₂ s₂, (raftLTS cfg).MTr s₁' μs₂ s₂ →
              ∀ id2 term2 index ci2 log2 (h1 : index < log1.length) (h2 : index < log2.length),
                id1 ≠ id2 → log2 ≠ [] →
                log1[index]'h1 = log2[index]'h2 →
                ∀ s₂', (raftLTS cfg).Tr s₂ (.exposeLog id2 term2 ci2 log2) s₂' →
                  slice log1 1 (index + 1) = slice log2 1 (index + 1) := by
  simp only [logMatchingFormula, mem_boxStar_iff, Set.mem_ofPred_eq, mem_boxLabel_iff]

/-- Membership characterization for `leaderCompletenessFormula`. -/
theorem mem_leaderCompletenessFormula_iff {cfg : RaftConfig} {s : GlobalState} :
    s ∈ leaderCompletenessFormula cfg ↔
      ∀ μs₁ s₁, (raftLTS cfg).MTr s μs₁ s₁ →
        ∀ curCI nextCI term1 log1 s₁',
          (raftLTS cfg).Tr s₁ (.advanceCommitIndex curCI nextCI term1 log1) s₁' →
          ∀ μs₂ s₂, (raftLTS cfg).MTr s₁' μs₂ s₂ →
            ∀ term2 index log2, term1 < term2 → curCI < index → index ≤ nextCI →
              ∀ s₂', (raftLTS cfg).Tr s₂ (.exposeLogLeader term2 log2) s₂' →
                ∃ e, log1[index - 1]? = some e ∧ log2[index - 1]? = some e ∧ e ∈ log2 := by
  simp only [leaderCompletenessFormula, mem_boxStar_iff, Set.mem_ofPred_eq, mem_boxLabel_iff]

/-- Membership characterization for `literalZeroIndexedLeaderCompletenessFormula`. -/
theorem mem_literalZeroIndexedLeaderCompletenessFormula_iff {cfg : RaftConfig} {s : GlobalState} :
    s ∈ literalZeroIndexedLeaderCompletenessFormula cfg ↔
      ∀ μs₁ s₁, (raftLTS cfg).MTr s μs₁ s₁ →
        ∀ curCI nextCI term1 log1 s₁',
          (raftLTS cfg).Tr s₁ (.advanceCommitIndex curCI nextCI term1 log1) s₁' →
          ∀ μs₂ s₂, (raftLTS cfg).MTr s₁' μs₂ s₂ →
            ∀ term2 index log2, term1 < term2 → curCI < index → index ≤ nextCI →
              ∀ s₂', (raftLTS cfg).Tr s₂ (.exposeLogLeader term2 log2) s₂' →
                ∃ e, log1[index]? = some e ∧ e ∈ log2 := by
  simp only [literalZeroIndexedLeaderCompletenessFormula, mem_boxStar_iff, Set.mem_ofPred_eq,
    mem_boxLabel_iff]

/-- Membership characterization for `stateMachineSafetyFullFormula`. -/
theorem mem_stateMachineSafetyFullFormula_iff {cfg : RaftConfig} {s : GlobalState} :
    s ∈ stateMachineSafetyFullFormula cfg ↔
      ∀ μs₁ s₁, (raftLTS cfg).MTr s μs₁ s₁ →
        ∀ id1 term1 ci1 log1, 0 < ci1 →
          ∀ s₁', (raftLTS cfg).Tr s₁ (.exposeLog id1 term1 ci1 log1) s₁' →
            ∀ μs₂ s₂, (raftLTS cfg).MTr s₁' μs₂ s₂ →
              ∀ id2 term2 ci2 log2, id1 ≠ id2 → ci1 ≤ ci2 →
                ∀ s₂', (raftLTS cfg).Tr s₂ (.exposeLog id2 term2 ci2 log2) s₂' →
                  slice log1 0 ci1 = slice log2 0 ci1 := by
  simp only [stateMachineSafetyFullFormula, mem_boxStar_iff, Set.mem_ofPred_eq, mem_boxLabel_iff]

/-- Membership characterization for `stateMachineSafetyFormula`. -/
theorem mem_stateMachineSafetyFormula_iff {cfg : RaftConfig} {s : GlobalState} :
    s ∈ stateMachineSafetyFormula cfg ↔
      ∀ μs₁ s₁, (raftLTS cfg).MTr s μs₁ s₁ →
        ∀ id1 term1 ci1 log1, 0 < ci1 →
          ∀ s₁', (raftLTS cfg).Tr s₁ (.exposeLog id1 term1 ci1 log1) s₁' →
            ∀ μs₂ s₂, (raftLTS cfg).MTr s₁' μs₂ s₂ →
              ∀ id2 term2 ci2 log2, id1 ≠ id2 → ci1 ≤ ci2 →
                ∀ s₂', (raftLTS cfg).Tr s₂ (.exposeLog id2 term2 ci2 log2) s₂' →
                  slice log1 1 ci1 = slice log2 1 ci1 := by
  simp only [stateMachineSafetyFormula, mem_boxStar_iff, Set.mem_ofPred_eq, mem_boxLabel_iff]

/-- Membership characterization for `stateMachineSafetyLivenessFormula`. -/
theorem mem_stateMachineSafetyLivenessFormula_iff {cfg : RaftConfig} {s : GlobalState} :
    s ∈ stateMachineSafetyLivenessFormula cfg ↔
      ∃ μs₁ s₁ id1 term1 ci1 log1 s₁' μs₂ s₂ id2 term2 ci2 log2 s₂',
        (raftLTS cfg).MTr s μs₁ s₁ ∧
        0 < ci1 ∧
        (raftLTS cfg).Tr s₁ (.exposeLog id1 term1 ci1 log1) s₁' ∧
        (raftLTS cfg).MTr s₁' μs₂ s₂ ∧
        id1 ≠ id2 ∧ ci1 ≤ ci2 ∧
        (raftLTS cfg).Tr s₂ (.exposeLog id2 term2 ci2 log2) s₂' := by
  simp only [stateMachineSafetyLivenessFormula, mem_diamondStar_iff, Set.mem_ofPred_eq,
    mem_diamondLabel_iff, Set.mem_univ, and_true]
  constructor
  · rintro ⟨μs₁, s₁, h1, id1, term1, ci1, log1, hpos, s₁', htr1,
      μs₂, s₂, h2, id2, term2, ci2, log2, hne, hle, s₂', htr2⟩
    exact ⟨μs₁, s₁, id1, term1, ci1, log1, s₁', μs₂, s₂, id2, term2, ci2, log2, s₂',
      h1, hpos, htr1, h2, hne, hle, htr2⟩
  · rintro ⟨μs₁, s₁, id1, term1, ci1, log1, s₁', μs₂, s₂, id2, term2, ci2, log2, s₂',
      h1, hpos, htr1, h2, hne, hle, htr2⟩
    exact ⟨μs₁, s₁, h1, id1, term1, ci1, log1, hpos, s₁', htr1,
      μs₂, s₂, h2, id2, term2, ci2, log2, hne, hle, s₂', htr2⟩

/-- Explicit field equations for `table1Config1` through `table1Config8`. -/
theorem table1Configs_params :
    ∀ cfg ∈ table1Configs,
      cfg.numberOfServers = 3 ∧ 1 ≤ cfg.numberOfClientRequests ∧
        1 ≤ cfg.maxTerm ∧ cfg.networkSize = 3 := by
  intro cfg hcfg
  simp only [table1Configs, List.mem_cons, List.not_mem_nil, or_false] at hcfg
  rcases hcfg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact ⟨rfl, by decide, by decide, rfl⟩

/-- Explicit equation for `table1Config1`. -/
theorem table1Config1_eq : table1Config1 = ⟨3, 2, 1, 3, false, false⟩ := by rfl

/-- Explicit equation for `table1Config2`. -/
theorem table1Config2_eq : table1Config2 = ⟨3, 1, 2, 3, false, false⟩ := by rfl

/-- Explicit equation for `table1Config3`. -/
theorem table1Config3_eq : table1Config3 = ⟨3, 1, 3, 3, false, false⟩ := by rfl

/-- Explicit equation for `table1Config4`. -/
theorem table1Config4_eq : table1Config4 = ⟨3, 2, 1, 3, false, true⟩ := by rfl

/-- Explicit equation for `table1Config5`. -/
theorem table1Config5_eq : table1Config5 = ⟨3, 2, 2, 3, false, false⟩ := by rfl

/-- Explicit equation for `table1Config6`. -/
theorem table1Config6_eq : table1Config6 = ⟨3, 2, 1, 3, true, true⟩ := by rfl

/-- Explicit equation for `table1Config7`. -/
theorem table1Config7_eq : table1Config7 = ⟨3, 1, 2, 3, false, true⟩ := by rfl

/-- Explicit equation for `table1Config8`. -/
theorem table1Config8_eq : table1Config8 = ⟨3, 1, 3, 3, false, true⟩ := by rfl

end Papers.arxiv_2403_18916
