module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Panagiota Fatourou, Eric Ruppert, Ioannis
   Xiradakis, "Concurrent Double-Ended Priority Queues", arXiv:2508.13399,
   https://arxiv.org/abs/2508.13399. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_13399.Combining

/-!
# Section 5: List-Based Concurrent DEPQ — Data Types & Operational Semantics (`arXiv:2508.13399`)

This module formalizes Algorithms 2 and 3 (`main.tex:751–892`): the shared-node singly-linked
list DEPQ combining Lindén–Jonsson logical-deletion marking with the Section 4 two-combiner
CC-Synch wrapper (`C_min`, `C_max`).

Each inserted element is represented by a single shared `ListNode` (`main.tex:757–761`) storing its
key, `reserved` bit, and two `(Option ℕ × Bool)` marked next-pointers `next .min` (for `L_min`,
sorted ascending) and `next .max` (for `L_max`, sorted descending). Node `0` is the initial dummy
node (`key = none`), logically deleted from the start, with `Head[e] = LastDeleted[e] = 0`.

## Main definitions

* `Papers.arxiv_2508_13399.ListNode`: shared node record (`key`, `reserved`, `next`).
* `Papers.arxiv_2508_13399.ListPhase`, `Papers.arxiv_2508_13399.ListState`,
  `Papers.arxiv_2508_13399.listInit`, `Papers.arxiv_2508_13399.ListAction`,
  `Papers.arxiv_2508_13399.ListStep`, `Papers.arxiv_2508_13399.ListExec`: faithful step-by-step
  operational model of Algorithm 3 (`Insert`, `SL-Insert`, `SL-Extract`, `SL-UpdateHead`) under
  dual-consumer exclusivity (`C_min`, `C_max`).
* `Papers.arxiv_2508_13399.IsListChain`: exact finite cycle-free linked-list chain starting from
  `Head[e]` to `nil`.
* `Papers.arxiv_2508_13399.DistinctInsertedKeys`: standing distinct-key hypothesis of Section 5
  (`main.tex:453, 1048`).
* `Papers.arxiv_2508_13399.listDualSystem`: Algorithm 3 packaged as a `DualConsumerSystem` for
  direct composition with the Section 4 `CombiningExec` multi-consumer CC-Synch wrapper.
-/

public section

namespace Papers.arxiv_2508_13399

open Cslib.Distributed.ConcurrentObjects

universe u

/-! ### 1. Shared Node & Helper Comparisons (`main.tex:757–766, 857–861`) -/

/-- Shared node structure (`list-type`, `main.tex:757–761`) linking into both `L_min` and `L_max`.
Node `0` is the initial dummy node with `key = none`; all allocated nodes `id ≥ 1` carry `some k`.
Each `next e` stores `(ptr, marked)` atomically in a single word. -/
@[ext]
structure ListNode (Key : Type u) where
  /-- Key stored in the node (`none` for the initial dummy sentinel node `0`). -/
  key : Option Key
  /-- Shared reservation bit accessed by `TestAndSet` in `SL-Extract`. -/
  reserved : Bool
  /-- Marked next-pointer `(ptr, marked)` in `L_min` (`next .min`) and `L_max` (`next .max`). -/
  next : End → Option ℕ × Bool

/-- Initial dummy node `0` (`main.tex:912–914`). -/
@[expose]
def dummyNode (Key : Type u) : ListNode Key where
  key := none
  reserved := false
  next := fun _ => (none, false)

@[simp] theorem dummyNode_key (Key : Type u) : (dummyNode Key).key = none := rfl
@[simp] theorem dummyNode_reserved (Key : Type u) : (dummyNode Key).reserved = false := rfl
@[simp] theorem dummyNode_next (Key : Type u) (e : End) : (dummyNode Key).next e = (none, false) :=
  rfl

/-- Freshly allocated node for key `k` (`L:newNode`, `main.tex:821`). -/
@[expose]
def newListNode {Key : Type u} (k : Key) : ListNode Key where
  key := some k
  reserved := false
  next := fun _ => (none, false)

@[simp] theorem newListNode_key {Key : Type u} (k : Key) : (newListNode k).key = some k := rfl
@[simp] theorem newListNode_reserved {Key : Type u} (k : Key) : (newListNode k).reserved = false :=
  rfl
@[simp] theorem newListNode_next {Key : Type u} (k : Key) (e : End) : (newListNode k).next e =
  (none, false) := rfl

/-- Evaluates `Before(curr->key, k, e)` for the `while` test at `L:ins-while` (`main.tex:846`),
with `nil` (`none`) acting as the tail sentinel (`Before(nil, k, e) = false`). -/
@[expose]
def beforeCurr {Key : Type u} [LinearOrder Key] (nodes : ℕ → ListNode Key)
    (curr : Option ℕ) (k : Key) (e : End) : Bool :=
  match curr with
  | none => false
  | some cid =>
    match (nodes cid).key with
    | none => true
    | some ck => decide (before ck k e)

@[simp]
theorem beforeCurr_none {Key : Type u} [LinearOrder Key] (nodes : ℕ → ListNode Key) (k : Key)
    (e : End) : beforeCurr nodes none k e = false := rfl

theorem beforeCurr_some_none {Key : Type u} [LinearOrder Key] {nodes : ℕ → ListNode Key}
    {cid : ℕ} {k : Key} {e : End} (h : (nodes cid).key = none) :
    beforeCurr nodes (some cid) k e = true := by
  simp [beforeCurr, h]

theorem beforeCurr_some_some {Key : Type u} [LinearOrder Key] {nodes : ℕ → ListNode Key}
    {cid : ℕ} {ck k : Key} {e : End} (h : (nodes cid).key = some ck) :
    beforeCurr nodes (some cid) k e = before ck k e := by
  simp [beforeCurr, h]

/-- Evaluates `Before(k, curr->key, e)` for Lemma 2 item 2 (`main.tex:1029`), with `nil` (`none`)
acting as the tail sentinel (`Before(k, nil, e) = True`). -/
@[expose]
def afterCurr {Key : Type u} [LinearOrder Key] (nodes : ℕ → ListNode Key)
    (k : Key) (curr : Option ℕ) (e : End) : Prop :=
  match curr with
  | none => True
  | some cid => ∃ ck, (nodes cid).key = some ck ∧ before k ck e

/-! ### 2. Per-Thread Phases, Global State, & Atomic Steps (`main.tex:820–889`) -/

/-- Local execution phase of a thread executing Algorithm 3 (`list-code`). -/
inductive ListPhase (Key : Type u) where
  /-- Idle between operations. -/
  | idle
  /-- Invoked `Insert(k)`; ready for `L:newNode`. -/
  | insAlloc (k : Key)
  /-- Inside `SL-Insert(node, e)`; ready for `L:init-pred` (`pred := Head[e]`). -/
  | insInit (e : End) (nid : ℕ) (k : Key)
  /-- Inside `SL-Insert(node, e)` repeat loop; ready for `L:readcurr1` (`pred->next[e]`). -/
  | insRead1 (e : End) (nid : ℕ) (k : Key) (pred : ℕ)
  /-- Inside `SL-Insert(node, e)` while loop (`L:ins-while` / `L:readcurr2`). -/
  | insWhile (e : End) (nid : ℕ) (k : Key) (pred : ℕ) (curr : Option ℕ) (marked : Bool)
  /-- Exited while loop; ready for `L:ins0-newSucc` (`node->next[e] := ⟨curr, 0⟩`). -/
  | insNewSucc (e : End) (nid : ℕ) (k : Key) (pred : ℕ) (curr : Option ℕ)
  /-- Set `node->next[e]`; ready for `L:ins0-cas` (`CAS(&pred->next[e], ⟨curr,0⟩, ⟨node,0⟩)`). -/
  | insCAS (e : End) (nid : ℕ) (k : Key) (pred : ℕ) (curr : Option ℕ)
  /-- Inside `SL-Extract(e)`; ready for `L:readLastDel` (`last := LastDeleted[e]`). -/
  | exReadLast (e : End)
  /-- Read `last`; ready for `L:readLastNext` (`if last->next[e] = nil`). -/
  | exReadNext (e : End) (last : ℕ)
  /-- Saw non-nil `last->next[e]`; ready for `L:mark` (`last := FAO(&last->next[e], 1)`). -/
  | exMark (e : End) (last : ℕ)
  /-- Executed `FAO` obtaining logically deleted node `nxt`; ready for `L:writeLastDel`. -/
  | exWriteLast (e : End) (nxt : ℕ)
  /-- Updated `LastDeleted[e]`; ready for `L:reserve` (`TestAndSet(nxt->reserved)`). -/
  | exReserve (e : End) (nxt : ℕ)
  /-- Computed response `resp` for `op`; ready to return to `idle`. -/
  | returning (op : DEPQOp Key) (resp : DEPQResp Key)

namespace ListPhase

/-- Whether a phase belongs to an active `SL-Extract(e)` operation on end `e`. -/
@[expose]
def isActiveExtract {Key : Type u} (e : End) : ListPhase Key → Prop
  | .exReadLast e' => e' = e
  | .exReadNext e' _ => e' = e
  | .exMark e' _ => e' = e
  | .exWriteLast e' _ => e' = e
  | .exReserve e' _ => e' = e
  | .returning (.extract e') _ => e' = e
  | _ => False

@[simp] theorem isActiveExtract_idle {Key : Type u} (e : End) :
    ¬ (ListPhase.idle (Key := Key)).isActiveExtract e := id
@[simp] theorem isActiveExtract_insAlloc {Key : Type u} (e : End) (k : Key) :
    ¬ (ListPhase.insAlloc k).isActiveExtract e := id
@[simp] theorem isActiveExtract_insInit {Key : Type u} (e e' : End) (nid : ℕ) (k : Key) :
    ¬ (ListPhase.insInit e' nid k).isActiveExtract e := id
@[simp] theorem isActiveExtract_insRead1 {Key : Type u} (e e' : End) (nid : ℕ) (k : Key)
    (pred : ℕ) : ¬ (ListPhase.insRead1 e' nid k pred).isActiveExtract e := id
@[simp] theorem isActiveExtract_insWhile {Key : Type u} (e e' : End) (nid : ℕ) (k : Key)
    (pred : ℕ) (curr : Option ℕ) (m : Bool) :
    ¬ (ListPhase.insWhile e' nid k pred curr m).isActiveExtract e := id
@[simp] theorem isActiveExtract_insNewSucc {Key : Type u} (e e' : End) (nid : ℕ) (k : Key)
    (pred : ℕ) (curr : Option ℕ) :
    ¬ (ListPhase.insNewSucc e' nid k pred curr).isActiveExtract e := id
@[simp] theorem isActiveExtract_insCAS {Key : Type u} (e e' : End) (nid : ℕ) (k : Key)
    (pred : ℕ) (curr : Option ℕ) :
    ¬ (ListPhase.insCAS e' nid k pred curr).isActiveExtract e := id
@[simp] theorem isActiveExtract_exReadLast {Key : Type u} (e e' : End) :
    (ListPhase.exReadLast (Key := Key) e').isActiveExtract e ↔ e' = e := Iff.rfl
@[simp] theorem isActiveExtract_exReadNext {Key : Type u} (e e' : End) (last : ℕ) :
    (ListPhase.exReadNext (Key := Key) e' last).isActiveExtract e ↔ e' = e := Iff.rfl
@[simp] theorem isActiveExtract_exMark {Key : Type u} (e e' : End) (last : ℕ) :
    (ListPhase.exMark (Key := Key) e' last).isActiveExtract e ↔ e' = e := Iff.rfl
@[simp] theorem isActiveExtract_exWriteLast {Key : Type u} (e e' : End) (nxt : ℕ) :
    (ListPhase.exWriteLast (Key := Key) e' nxt).isActiveExtract e ↔ e' = e := Iff.rfl
@[simp] theorem isActiveExtract_exReserve {Key : Type u} (e e' : End) (nxt : ℕ) :
    (ListPhase.exReserve (Key := Key) e' nxt).isActiveExtract e ↔ e' = e := Iff.rfl
@[simp] theorem isActiveExtract_returning_insert {Key : Type u} (e : End) (k : Key)
    (r : DEPQResp Key) : ¬ (ListPhase.returning (.insert k) r).isActiveExtract e := id
@[simp] theorem isActiveExtract_returning_extract {Key : Type u} (e e' : End) (r : DEPQResp Key) :
    (ListPhase.returning (.extract e') r).isActiveExtract e ↔ e' = e := Iff.rfl

end ListPhase

/-- Global configuration of Algorithm 3 (`list-code`). -/
structure ListState (P Key : Type u) where
  /-- Heap mapping node IDs to `ListNode Key` (`0` is the initial dummy node). -/
  nodes : ℕ → ListNode Key
  /-- Next fresh node ID to allocate (starts at `1`). -/
  nextId : ℕ
  /-- Shared array `Head[min..max]` (`main.tex:763`). -/
  head : End → ℕ
  /-- Shared array `LastDeleted[min..max]` (`main.tex:764`). -/
  lastDeleted : End → ℕ
  /-- Ghost set of nodes logically deleted from `L_e` (`{0}` initially; updated at `L:mark`). -/
  logDeleted : End → Finset ℕ
  /-- Ghost set of real nodes ever linked into `L_e` by a successful `L:ins0-cas`. -/
  inserted : End → Finset ℕ
  /-- Per-process execution phase. -/
  threads : P → ListPhase Key
  /-- Number of completed operations per process. -/
  completed : P → ℕ
  /-- Concurrent invocation/response history. -/
  history : History P (fun _ : Unit => DEPQOp Key) (fun _ : Unit => DEPQResp Key)

/-- Initial configuration of Algorithm 3 (`main.tex:912–914`). -/
@[expose]
def listInit (P Key : Type u) : ListState P Key where
  nodes := fun _ => dummyNode Key
  nextId := 1
  head := fun _ => 0
  lastDeleted := fun _ => 0
  logDeleted := fun _ => {0}
  inserted := fun _ => ∅
  threads := fun _ => .idle
  completed := fun _ => 0
  history := []

@[simp] theorem listInit_nodes (P Key : Type u) (u : ℕ) :
    (listInit P Key).nodes u = dummyNode Key := rfl
@[simp] theorem listInit_nextId (P Key : Type u) : (listInit P Key).nextId = 1 := rfl
@[simp] theorem listInit_head (P Key : Type u) (e : End) : (listInit P Key).head e = 0 := rfl
@[simp] theorem listInit_lastDeleted (P Key : Type u) (e : End) :
    (listInit P Key).lastDeleted e = 0 := rfl
@[simp] theorem listInit_logDeleted (P Key : Type u) (e : End) :
    (listInit P Key).logDeleted e = {0} := rfl
@[simp] theorem listInit_inserted (P Key : Type u) (e : End) :
    (listInit P Key).inserted e = ∅ := rfl
@[simp] theorem listInit_threads (P Key : Type u) (p : P) :
    (listInit P Key).threads p = .idle := rfl
@[simp] theorem listInit_completed (P Key : Type u) (p : P) :
    (listInit P Key).completed p = 0 := rfl
@[simp] theorem listInit_history (P Key : Type u) : (listInit P Key).history = [] := rfl

/-- Atomic actions of Algorithm 3 (`list-code`, `main.tex:820–889`). -/
inductive ListAction (P Key : Type u) where
  | invoke (p : P) (op : DEPQOp Key)
  | insAlloc (p : P) (k : Key) (nid : ℕ)
  | insInitPred (p : P) (e : End) (nid : ℕ) (pred : ℕ)
  | insRead1 (p : P) (e : End) (nid : ℕ) (pred : ℕ) (curr : Option ℕ) (marked : Bool)
  | insAdvance (p : P) (e : End) (nid : ℕ) (prev curr_id : ℕ) (nxt : Option ℕ) (marked : Bool)
  | insExitWhile (p : P) (e : End) (nid : ℕ) (pred : ℕ) (curr : Option ℕ)
  | insNewSucc (p : P) (e : End) (nid : ℕ) (pred : ℕ) (curr : Option ℕ)
  | insCASSucc (p : P) (e : End) (nid : ℕ) (pred : ℕ) (curr : Option ℕ)
  | insCASFail (p : P) (e : End) (nid : ℕ) (pred : ℕ) (curr : Option ℕ)
  | exReadLast (p : P) (e : End) (last : ℕ)
  | exReadNextEmpty (p : P) (e : End) (last : ℕ)
  | exReadNextSome (p : P) (e : End) (last : ℕ)
  | exMark (p : P) (e : End) (last nxt : ℕ)
  | exWriteLast (p : P) (e : End) (nxt : ℕ)
  | exReserveSucc (p : P) (e : End) (nxt : ℕ) (k : Key)
  | exReserveFail (p : P) (e : End) (nxt : ℕ)
  | updateHead (e : End)
  | ret (p : P) (resp : DEPQResp Key)

/-- Helper updating the `next[e]` field of node `u` in `nodes`. -/
@[expose]
def updateNodeNext {Key : Type u} (nodes : ℕ → ListNode Key) (u : ℕ) (e : End)
    (val : Option ℕ × Bool) : ℕ → ListNode Key :=
  Function.update nodes u { nodes u with next := Function.update (nodes u).next e val }

@[simp]
theorem updateNodeNext_key {Key : Type u} (nodes : ℕ → ListNode Key) (u v : ℕ) (e : End)
    (val : Option ℕ × Bool) : (updateNodeNext nodes u e val v).key = (nodes v).key := by
  by_cases h : v = u <;> simp [updateNodeNext, h]

@[simp]
theorem updateNodeNext_reserved {Key : Type u} (nodes : ℕ → ListNode Key) (u v : ℕ) (e : End)
    (val : Option ℕ × Bool) : (updateNodeNext nodes u e val v).reserved = (nodes v).reserved := by
  by_cases h : v = u <;> simp [updateNodeNext, h]

@[simp]
theorem updateNodeNext_self_next_self {Key : Type u} (nodes : ℕ → ListNode Key) (u : ℕ) (e : End)
    (val : Option ℕ × Bool) : (updateNodeNext nodes u e val u).next e = val := by
  simp [updateNodeNext]

theorem updateNodeNext_of_ne {Key : Type u} (nodes : ℕ → ListNode Key) {u v : ℕ}
    (hne : v ≠ u) (e : End) (val : Option ℕ × Bool) :
    updateNodeNext nodes u e val v = nodes v := by
  simp [updateNodeNext, hne]

theorem updateNodeNext_next_of_ne_end {Key : Type u} (nodes : ℕ → ListNode Key) (u v : ℕ)
    {e e' : End} (hne : e' ≠ e) (val : Option ℕ × Bool) :
    (updateNodeNext nodes u e val v).next e' = (nodes v).next e' := by
  by_cases h : v = u <;> simp [updateNodeNext, h, hne]

theorem updateNodeNext_next_self {Key : Type u} (nodes : ℕ → ListNode Key) (u v : ℕ) (e : End)
    (val : Option ℕ × Bool) :
    (updateNodeNext nodes u e val v).next e = if v = u then val else (nodes v).next e := by
  by_cases h : v = u <;> simp [updateNodeNext, h]

/-- Helper setting the `reserved` bit of node `u` to `true` in `nodes`. -/
@[expose]
def updateNodeReserved {Key : Type u} (nodes : ℕ → ListNode Key) (u : ℕ) : ℕ → ListNode Key :=
  Function.update nodes u { nodes u with reserved := true }

@[simp]
theorem updateNodeReserved_key {Key : Type u} (nodes : ℕ → ListNode Key) (u v : ℕ) :
    (updateNodeReserved nodes u v).key = (nodes v).key := by
  by_cases h : v = u <;> simp [updateNodeReserved, h]

@[simp]
theorem updateNodeReserved_next {Key : Type u} (nodes : ℕ → ListNode Key) (u v : ℕ) (e : End) :
    (updateNodeReserved nodes u v).next e = (nodes v).next e := by
  by_cases h : v = u <;> simp [updateNodeReserved, h]

@[simp]
theorem updateNodeReserved_self_reserved {Key : Type u} (nodes : ℕ → ListNode Key) (u : ℕ) :
    (updateNodeReserved nodes u u).reserved = true := by
  simp [updateNodeReserved]

theorem updateNodeReserved_of_ne {Key : Type u} (nodes : ℕ → ListNode Key) {u v : ℕ}
    (hne : v ≠ u) : updateNodeReserved nodes u v = nodes v := by
  simp [updateNodeReserved, hne]

/-- Atomic transition relation of Algorithm 3 (`list-code`, `main.tex:820–889`) under dual-consumer
exclusivity (as enforced by `C_min` and `C_max`). -/
inductive ListStep {P Key : Type u} [DecidableEq P] [LinearOrder Key] :
    ListState P Key → ListAction P Key → ListState P Key → Prop where
  | invokeInsert (s : ListState P Key) (p : P) (k : Key)
      (hph : s.threads p = .idle) :
      ListStep s (.invoke p (.insert k))
        { s with
          threads := Function.update s.threads p (.insAlloc k)
          history := s.history ++ [.inv p () (.insert k)] }
  | invokeExtract (s : ListState P Key) (p : P) (e : End)
      (hph : s.threads p = .idle)
      (hdc : ∀ q, ¬ (s.threads q).isActiveExtract e) :
      ListStep s (.invoke p (.extract e))
        { s with
          threads := Function.update s.threads p (.exReadLast e)
          history := s.history ++ [.inv p () (.extract e)] }
  /-- `L:newNode`: allocate a fresh node with key `k` and `reserved = false`. -/
  | insAlloc (s : ListState P Key) (p : P) (k : Key)
      (hph : s.threads p = .insAlloc k) :
      ListStep s (.insAlloc p k s.nextId)
        { s with
          nodes := Function.update s.nodes s.nextId (newListNode k)
          nextId := s.nextId + 1
          threads := Function.update s.threads p (.insInit .min s.nextId k) }
  /-- `L:init-pred`: initialize `pred := Head[e]`. -/
  | insInitPred (s : ListState P Key) (p : P) (e : End) (nid : ℕ) (k : Key)
      (hph : s.threads p = .insInit e nid k) :
      ListStep s (.insInitPred p e nid (s.head e))
        { s with threads := Function.update s.threads p (.insRead1 e nid k (s.head e)) }
  /-- `L:readcurr1`: read `⟨curr, marked⟩ := pred->next[e]`. -/
  | insRead1 (s : ListState P Key) (p : P) (e : End) (nid : ℕ) (k : Key) (pred : ℕ)
      (hph : s.threads p = .insRead1 e nid k pred) :
      ListStep s (.insRead1 p e nid pred ((s.nodes pred).next e).1 ((s.nodes pred).next e).2)
        { s with
          threads := Function.update s.threads p
            (.insWhile e nid k pred ((s.nodes pred).next e).1 ((s.nodes pred).next e).2) }
  /-- `L:ins-while` (true branch) + `L:readcurr2`: advance `pred := cid`, read `cid->next[e]`. -/
  | insAdvance (s : ListState P Key) (p : P) (e : End) (nid : ℕ) (k : Key)
      (pred cid : ℕ) (marked : Bool)
      (hph : s.threads p = .insWhile e nid k pred (some cid) marked)
      (hcond : beforeCurr s.nodes (some cid) k e = true ∨ marked = true) :
      ListStep s (.insAdvance p e nid pred cid ((s.nodes cid).next e).1 ((s.nodes cid).next e).2)
        { s with
          threads := Function.update s.threads p
            (.insWhile e nid k cid ((s.nodes cid).next e).1 ((s.nodes cid).next e).2) }
  /-- `L:ins-while` (false branch): exit while loop when `¬ Before(curr->key, k, e) ∧ ¬ marked`. -/
  | insExitWhile (s : ListState P Key) (p : P) (e : End) (nid : ℕ) (k : Key)
      (pred : ℕ) (curr : Option ℕ)
      (hph : s.threads p = .insWhile e nid k pred curr false)
      (hcond : beforeCurr s.nodes curr k e = false) :
      ListStep s (.insExitWhile p e nid pred curr)
        { s with threads := Function.update s.threads p (.insNewSucc e nid k pred curr) }
  /-- `L:ins0-newSucc`: write `node->next[e] := ⟨curr, false⟩`. -/
  | insNewSucc (s : ListState P Key) (p : P) (e : End) (nid : ℕ) (k : Key)
      (pred : ℕ) (curr : Option ℕ)
      (hph : s.threads p = .insNewSucc e nid k pred curr) :
      ListStep s (.insNewSucc p e nid pred curr)
        { s with
          nodes := updateNodeNext s.nodes nid e (curr, false)
          threads := Function.update s.threads p (.insCAS e nid k pred curr) }
  /-- `L:ins0-cas` (success): `CAS(&pred->next[e], ⟨curr, false⟩, ⟨some nid, false⟩)`. -/
  | insCASSucc (s : ListState P Key) (p : P) (e : End) (nid : ℕ) (k : Key)
      (pred : ℕ) (curr : Option ℕ)
      (hph : s.threads p = .insCAS e nid k pred curr)
      (hcas : (s.nodes pred).next e = (curr, false)) :
      ListStep s (.insCASSucc p e nid pred curr)
        { s with
          nodes := updateNodeNext s.nodes pred e (some nid, false)
          inserted := Function.update s.inserted e (insert nid (s.inserted e))
          threads := Function.update s.threads p
            (match e with
             | .min => .insInit .max nid k
             | .max => .returning (.insert k) .insertAck) }
  /-- `L:ins0-cas` (failure): retry repeat loop from current `pred`. -/
  | insCASFail (s : ListState P Key) (p : P) (e : End) (nid : ℕ) (k : Key)
      (pred : ℕ) (curr : Option ℕ)
      (hph : s.threads p = .insCAS e nid k pred curr)
      (hcas : (s.nodes pred).next e ≠ (curr, false)) :
      ListStep s (.insCASFail p e nid pred curr)
        { s with threads := Function.update s.threads p (.insRead1 e nid k pred) }
  /-- `L:readLastDel`: read `last := LastDeleted[e]`. -/
  | exReadLast (s : ListState P Key) (p : P) (e : End)
      (hph : s.threads p = .exReadLast e) :
      ListStep s (.exReadLast p e (s.lastDeleted e))
        { s with threads := Function.update s.threads p (.exReadNext e (s.lastDeleted e)) }
  /-- `L:readLastNext` (nil branch) + `L:return-nil`: return `none` when `last->next[e] = nil`. -/
  | exReadNextEmpty (s : ListState P Key) (p : P) (e : End) (last : ℕ)
      (hph : s.threads p = .exReadNext e last)
      (hnil : ((s.nodes last).next e).1 = none) :
      ListStep s (.exReadNextEmpty p e last)
        { s with
          threads := Function.update s.threads p (.returning (.extract e) (.extractRet none)) }
  /-- `L:readLastNext` (non-nil branch): proceed to `L:mark`. -/
  | exReadNextSome (s : ListState P Key) (p : P) (e : End) (last nxt : ℕ)
      (hph : s.threads p = .exReadNext e last)
      (hsome : ((s.nodes last).next e).1 = some nxt) :
      ListStep s (.exReadNextSome p e last)
        { s with threads := Function.update s.threads p (.exMark e last) }
  /-- `L:mark`: `last := FAO(&last->next[e], 1)` atomically marks `last->next[e]` and logically
  deletes the target node `nxt`. -/
  | exMark (s : ListState P Key) (p : P) (e : End) (last nxt : ℕ)
      (hph : s.threads p = .exMark e last)
      (hptr : ((s.nodes last).next e).1 = some nxt) :
      ListStep s (.exMark p e last nxt)
        { s with
          nodes := updateNodeNext s.nodes last e (some nxt, true)
          logDeleted := Function.update s.logDeleted e (insert nxt (s.logDeleted e))
          threads := Function.update s.threads p (.exWriteLast e nxt) }
  /-- `L:writeLastDel`: update `LastDeleted[e] := nxt`. -/
  | exWriteLast (s : ListState P Key) (p : P) (e : End) (nxt : ℕ)
      (hph : s.threads p = .exWriteLast e nxt) :
      ListStep s (.exWriteLast p e nxt)
        { s with
          lastDeleted := Function.update s.lastDeleted e nxt
          threads := Function.update s.threads p (.exReserve e nxt) }
  /-- `L:reserve` (success): `TestAndSet(nxt->reserved)` changes `false` to `true` and returns
  `nxt->key`. -/
  | exReserveSucc (s : ListState P Key) (p : P) (e : End) (nxt : ℕ) (k : Key)
      (hph : s.threads p = .exReserve e nxt)
      (hkey : (s.nodes nxt).key = some k)
      (hres : (s.nodes nxt).reserved = false) :
      ListStep s (.exReserveSucc p e nxt k)
        { s with
          nodes := updateNodeReserved s.nodes nxt
          threads := Function.update s.threads p
            (.returning (.extract e) (.extractRet (some k))) }
  /-- `L:reserve` (failure): `nxt->reserved` was already `true`; retry `SL-Extract(e)` loop. -/
  | exReserveFail (s : ListState P Key) (p : P) (e : End) (nxt : ℕ)
      (hph : s.threads p = .exReserve e nxt)
      (hres : (s.nodes nxt).reserved = true) :
      ListStep s (.exReserveFail p e nxt)
        { s with threads := Function.update s.threads p (.exReadLast e) }
  /-- `SL-UpdateHead` (`L:writeHead`, `main.tex:883–888`): combiner physically removes the logically
  deleted prefix at the end of a batch (when no `SL-Extract(e)` is active). -/
  | updateHead (s : ListState P Key) (e : End)
      (hno_ex : ∀ q, ¬ (s.threads q).isActiveExtract e) :
      ListStep s (.updateHead e)
        { s with head := Function.update s.head e (s.lastDeleted e) }
  /-- Operation response event. -/
  | ret (s : ListState P Key) (p : P) (op : DEPQOp Key) (resp : DEPQResp Key)
      (hph : s.threads p = .returning op resp) :
      ListStep s (.ret p resp)
        { s with
          threads := Function.update s.threads p .idle
          completed := Function.update s.completed p (s.completed p + 1)
          history := s.history ++ [.resp p () resp] }

/-- Finite execution of the dual-consumer core of Algorithm 3 (`list-code`). -/
structure ListExec (P Key : Type u) [DecidableEq P] [LinearOrder Key] where
  /-- Number of atomic steps. -/
  len : ℕ
  /-- Sequence of global configurations. -/
  states : Fin (len + 1) → ListState P Key
  /-- Sequence of atomic actions. -/
  actions : Fin len → ListAction P Key
  /-- Execution starts from `listInit P Key`. -/
  init_eq : states ⟨0, Nat.zero_lt_succ len⟩ = listInit P Key
  /-- Every step satisfies `ListStep`. -/
  valid : ∀ t : Fin len,
    ListStep (states ⟨t.1, Nat.lt_succ_of_lt t.2⟩) (actions t)
      (states ⟨t.1 + 1, Nat.succ_lt_succ t.2⟩)

namespace ListExec

variable {P Key : Type u} [DecidableEq P] [LinearOrder Key]

/-- Final configuration of `exec`. -/
@[expose]
def finalState (exec : ListExec P Key) : ListState P Key :=
  exec.states ⟨exec.len, Nat.lt_succ_self exec.len⟩

theorem finalState_eq_states_last (exec : ListExec P Key) :
    exec.finalState = exec.states ⟨exec.len, Nat.lt_succ_self exec.len⟩ := rfl

end ListExec

/-! ### 3. Linked-List Chain Definition & Distinct-Key Hypothesis -/

/-- `IsListChain s e L` asserts that `L : List ℕ` is the exact finite cycle-free linked list
starting from `s.head e` obtained by following `next[e]` pointers to `nil` (`main.tex:1053–1054,
1071`). -/
@[expose]
def IsListChain {P Key : Type u} (s : ListState P Key) (e : End) (L : List ℕ) : Prop :=
  L ≠ [] ∧ L.Nodup ∧
  L.head? = some (s.head e) ∧
  (∀ i (hi : i + 1 < L.length), ((s.nodes L[i]).next e).1 = some L[i + 1]) ∧
  (∀ w, L.getLast? = some w → ((s.nodes w).next e).1 = none)

/-- Uniqueness of the finite linked list starting at `s.head e`. -/
theorem IsListChain.unique {P Key : Type u} {s : ListState P Key} {e : End}
    {L₁ L₂ : List ℕ} (h₁ : IsListChain s e L₁) (h₂ : IsListChain s e L₂) : L₁ = L₂ := by
  have hget : ∀ k : ℕ, L₁[k]? = L₂[k]? := by
    intro k
    induction k with
    | zero =>
      rw [← List.head?_eq_getElem?, ← List.head?_eq_getElem?, h₁.2.2.1, h₂.2.2.1]
    | succ m ih =>
      cases hm₁ : L₁[m]? with
      | none =>
        have hlen₁ : L₁.length ≤ m := List.getElem?_eq_none_iff.mp hm₁
        have hlen₂ : L₂.length ≤ m := List.getElem?_eq_none_iff.mp (ih.symm.trans hm₁)
        rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]
      | some u =>
        have hm₂ : L₂[m]? = some u := ih.symm.trans hm₁
        have hlt₁ : m < L₁.length := (List.getElem?_eq_some_iff.mp hm₁).1
        have hlt₂ : m < L₂.length := (List.getElem?_eq_some_iff.mp hm₂).1
        have hu₁ : L₁[m] = u := Option.some.inj ((List.getElem?_eq_getElem hlt₁).symm.trans hm₁)
        have hu₂ : L₂[m] = u := Option.some.inj ((List.getElem?_eq_getElem hlt₂).symm.trans hm₂)
        by_cases hs₁ : m + 1 < L₁.length
        · have hptr₁ : ((s.nodes u).next e).1 = some L₁[m + 1] := hu₁ ▸ h₁.2.2.2.1 m hs₁
          by_cases hs₂ : m + 1 < L₂.length
          · have hptr₂ : ((s.nodes u).next e).1 = some L₂[m + 1] := hu₂ ▸ h₂.2.2.2.1 m hs₂
            rw [List.getElem?_eq_getElem hs₁, List.getElem?_eq_getElem hs₂]
            exact hptr₁.symm.trans hptr₂
          · have hlast₂ : L₂.getLast? = some u := by
              rw [List.getLast?_eq_getElem?, show L₂.length - 1 = m by omega]; exact hm₂
            have hnone := h₂.2.2.2.2 u hlast₂
            rw [hptr₁] at hnone; nomatch hnone
        · have hlast₁ : L₁.getLast? = some u := by
            rw [List.getLast?_eq_getElem?, show L₁.length - 1 = m by omega]; exact hm₁
          have hnone := h₁.2.2.2.2 u hlast₁
          by_cases hs₂ : m + 1 < L₂.length
          · have hptr₂ : ((s.nodes u).next e).1 = some L₂[m + 1] := hu₂ ▸ h₂.2.2.2.1 m hs₂
            rw [hnone] at hptr₂; nomatch hptr₂
          · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]
  exact List.ext_getElem? hget

/-- Standing distinct-keys hypothesis of Section 5 (`main.tex:453, 1048`): distinct allocated nodes
in `exec` carry distinct keys (equivalently, all keys inserted into the DEPQ are unique). -/
@[expose]
def DistinctInsertedKeys {P Key : Type u} [DecidableEq P] [LinearOrder Key]
    (exec : ListExec P Key) : Prop :=
  ∀ (t₁ t₂ : Fin exec.len) (p₁ p₂ : P) (k₁ k₂ : Key) (id₁ id₂ : ℕ),
    exec.actions t₁ = .insAlloc p₁ k₁ id₁ →
    exec.actions t₂ = .insAlloc p₂ k₂ id₂ →
    k₁ = k₂ → t₁ = t₂

/-! ### 4. Packaging Algorithm 3 for the Section 4 Combining Wrapper -/

/-- Dual-consumer core of Algorithm 3 (`list-code`) viewed as a `DualConsumerSystem`, ready to be
wrapped by the Section 4 two-combiner CC-Synch wrapper (`CombiningExec`). -/
@[expose]
def listDualSystem (P Key : Type u) [DecidableEq P] [LinearOrder Key] :
    DualConsumerSystem P Key where
  State := ListState P Key
  Act := ListAction P Key
  init := listInit P Key
  Step s l s' :=
    match l with
    | .inv p op => ListStep s (.invoke p op) s'
    | .resp p r => ListStep s (.ret p r) s'
    | .internal a =>
      (∀ p op, a ≠ .invoke p op) ∧ (∀ p r, a ≠ .ret p r) ∧ ListStep s a s'

@[simp] theorem listDualSystem_init (P Key : Type u) [DecidableEq P] [LinearOrder Key] :
    (listDualSystem P Key).init = listInit P Key := rfl

/-- Distinct-keys condition on a combined multi-consumer execution of Algorithm 3 (`list-code`). -/
@[expose]
def CombinedDistinctKeys {P Key : Type u} [DecidableEq P] [LinearOrder Key]
    (exec : CombiningExec (listDualSystem P Key)) : Prop :=
  ∀ (t₁ t₂ : Fin exec.len) (p₁ p₂ : P) (k₁ k₂ : Key) (id₁ id₂ : ℕ),
    exec.actions t₁ = .innerInternal (.insAlloc p₁ k₁ id₁) →
    exec.actions t₂ = .innerInternal (.insAlloc p₂ k₂ id₂) →
    k₁ = k₂ → t₁ = t₂

end Papers.arxiv_2508_13399
