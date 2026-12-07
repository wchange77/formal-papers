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

public import Papers.arxiv_2508_13399.ListDefs

/-!
# Section 5: Inductive Invariant Definitions & Frame Lemmas (`arXiv:2508.13399`)

This module defines the inductive configuration invariant for Algorithm 3 (`list-code`,
`main.tex:994–1147`) together with monotonicity, linked-list splice/prefix-drop, and single-step
preservation lemmas for the two core list-mutating actions (`L:ins0-cas` and `L:mark`).

## Main definitions

* `Papers.arxiv_2508_13399.ValidPred`: stability invariant on `pred` during `SL-Insert`.
* `Papers.arxiv_2508_13399.ownedNode`, `Papers.arxiv_2508_13399.extractLastVar`: per-thread
  node ownership and active `SL-Extract` `last` pointer accessors.
* `Papers.arxiv_2508_13399.EndListInvWith`, `Papers.arxiv_2508_13399.EndListInv`: exact
  per-end decomposition `L_e = del ++ act` capturing Invariant 2 (`big-inv`) and Lemma 3
  (`unmarked-reachable`).
* `Papers.arxiv_2508_13399.InsPhaseInv`, `Papers.arxiv_2508_13399.ListStateInv`: full
  inductive configuration invariant for Algorithm 3.

## Main results

* `Papers.arxiv_2508_13399.nextId_mono`, `Papers.arxiv_2508_13399.exists_insAlloc_of_lt_nextId`:
  allocation monotonicity and origin of allocated nodes.
* `Papers.arxiv_2508_13399.endListInv_insCASSucc`, `Papers.arxiv_2508_13399.endListInv_exMark`:
  preservation of `EndListInv` under successful `L:ins0-cas` and `L:mark`.
-/

public section

namespace Papers.arxiv_2508_13399

universe u

/-! ### 1. Inductive Invariant Definitions -/

/-- Stability predicate for `pred` during `SL-Insert(nid, e)` with key `k`: `pred` is reachable
(either dummy `0` or previously inserted into `L_e`) and is either logically deleted or has a key
strictly before `k` in `L_e` (Lemma 2 item 1). -/
@[expose]
def ValidPred {P Key : Type u} [LinearOrder Key] (s : ListState P Key) (e : End) (k : Key)
    (pred : ℕ) : Prop :=
  (pred = 0 ∨ pred ∈ s.inserted e) ∧
  (pred ∈ s.logDeleted e ∨ ∃ kp, (s.nodes pred).key = some kp ∧ before kp k e)

/-- Node ID currently owned (allocated and in-flight inside `SL-Insert`) by a thread phase. -/
@[expose]
def ownedNode {Key : Type u} : ListPhase Key → Option ℕ
  | .insInit _ nid _ | .insRead1 _ nid _ _ | .insWhile _ nid _ _ _ _
  | .insNewSucc _ nid _ _ _ | .insCAS _ nid _ _ _ => some nid
  | _ => none

@[simp] theorem ownedNode_idle {Key : Type u} :
    ownedNode (ListPhase.idle (Key := Key)) = none := rfl
@[simp] theorem ownedNode_insAlloc {Key : Type u} (k : Key) :
    ownedNode (ListPhase.insAlloc k) = none := rfl
@[simp] theorem ownedNode_insInit {Key : Type u} (e : End) (nid : ℕ) (k : Key) :
    ownedNode (ListPhase.insInit e nid k) = some nid := rfl
@[simp] theorem ownedNode_insRead1 {Key : Type u} (e : End) (nid : ℕ) (k : Key) (pred : ℕ) :
    ownedNode (ListPhase.insRead1 e nid k pred) = some nid := rfl
@[simp] theorem ownedNode_insWhile {Key : Type u} (e : End) (nid : ℕ) (k : Key) (pred : ℕ)
    (curr : Option ℕ) (m : Bool) : ownedNode (ListPhase.insWhile e nid k pred curr m) = some nid :=
  rfl
@[simp] theorem ownedNode_insNewSucc {Key : Type u} (e : End) (nid : ℕ) (k : Key) (pred : ℕ)
    (curr : Option ℕ) : ownedNode (ListPhase.insNewSucc e nid k pred curr) = some nid := rfl
@[simp] theorem ownedNode_insCAS {Key : Type u} (e : End) (nid : ℕ) (k : Key) (pred : ℕ)
    (curr : Option ℕ) : ownedNode (ListPhase.insCAS e nid k pred curr) = some nid := rfl
@[simp] theorem ownedNode_exReadLast {Key : Type u} (e : End) :
    ownedNode (ListPhase.exReadLast (Key := Key) e) = none := rfl
@[simp] theorem ownedNode_exReadNext {Key : Type u} (e : End) (last : ℕ) :
    ownedNode (ListPhase.exReadNext (Key := Key) e last) = none := rfl
@[simp] theorem ownedNode_exMark {Key : Type u} (e : End) (last : ℕ) :
    ownedNode (ListPhase.exMark (Key := Key) e last) = none := rfl
@[simp] theorem ownedNode_exWriteLast {Key : Type u} (e : End) (nxt : ℕ) :
    ownedNode (ListPhase.exWriteLast (Key := Key) e nxt) = none := rfl
@[simp] theorem ownedNode_exReserve {Key : Type u} (e : End) (nxt : ℕ) :
    ownedNode (ListPhase.exReserve (Key := Key) e nxt) = none := rfl
@[simp] theorem ownedNode_returning {Key : Type u} (op : DEPQOp Key) (r : DEPQResp Key) :
    ownedNode (ListPhase.returning op r) = none := rfl

/-- Local variable `last` held by an active `SL-Extract(e)` phase, if any. -/
@[expose]
def extractLastVar {Key : Type u} (e : End) : ListPhase Key → Option ℕ
  | .exReadNext e' last => if e' = e then some last else none
  | .exMark e' last => if e' = e then some last else none
  | .exWriteLast e' nxt => if e' = e then some nxt else none
  | .exReserve e' nxt => if e' = e then some nxt else none
  | _ => none

@[simp] theorem extractLastVar_idle {Key : Type u} (e : End) :
    extractLastVar e (ListPhase.idle (Key := Key)) = none := rfl
@[simp] theorem extractLastVar_insAlloc {Key : Type u} (e : End) (k : Key) :
    extractLastVar e (ListPhase.insAlloc k) = none := rfl
@[simp] theorem extractLastVar_insInit {Key : Type u} (e e' : End) (nid : ℕ) (k : Key) :
    extractLastVar e (ListPhase.insInit e' nid k) = none := rfl
@[simp] theorem extractLastVar_insRead1 {Key : Type u} (e e' : End) (nid : ℕ) (k : Key) (pred : ℕ) :
    extractLastVar e (ListPhase.insRead1 e' nid k pred) = none := rfl
@[simp] theorem extractLastVar_insWhile {Key : Type u} (e e' : End) (nid : ℕ) (k : Key) (pred : ℕ)
    (curr : Option ℕ) (m : Bool) :
    extractLastVar e (ListPhase.insWhile e' nid k pred curr m) = none := rfl
@[simp] theorem extractLastVar_insNewSucc {Key : Type u} (e e' : End) (nid : ℕ) (k : Key)
    (pred : ℕ) (curr : Option ℕ) :
    extractLastVar e (ListPhase.insNewSucc e' nid k pred curr) = none := rfl
@[simp] theorem extractLastVar_insCAS {Key : Type u} (e e' : End) (nid : ℕ) (k : Key) (pred : ℕ)
    (curr : Option ℕ) : extractLastVar e (ListPhase.insCAS e' nid k pred curr) = none := rfl
@[simp] theorem extractLastVar_exReadLast {Key : Type u} (e e' : End) :
    extractLastVar e (ListPhase.exReadLast (Key := Key) e') = none := rfl
@[simp] theorem extractLastVar_exReadNext {Key : Type u} (e e' : End) (last : ℕ) :
    extractLastVar e (ListPhase.exReadNext (Key := Key) e' last) =
      if e' = e then some last else none := rfl
@[simp] theorem extractLastVar_exMark {Key : Type u} (e e' : End) (last : ℕ) :
    extractLastVar e (ListPhase.exMark (Key := Key) e' last) =
      if e' = e then some last else none := rfl
@[simp] theorem extractLastVar_exWriteLast {Key : Type u} (e e' : End) (nxt : ℕ) :
    extractLastVar e (ListPhase.exWriteLast (Key := Key) e' nxt) =
      if e' = e then some nxt else none := rfl
@[simp] theorem extractLastVar_exReserve {Key : Type u} (e e' : End) (nxt : ℕ) :
    extractLastVar e (ListPhase.exReserve (Key := Key) e' nxt) =
      if e' = e then some nxt else none := rfl
@[simp] theorem extractLastVar_returning {Key : Type u} (e : End) (op : DEPQOp Key)
    (r : DEPQResp Key) : extractLastVar e (ListPhase.returning op r) = none := rfl

/-- Per-end structural invariant for a concrete decomposition `L_e = del ++ act`, capturing
Invariant 2 (`big-inv`) and Lemma 3 (`unmarked-reachable`) simultaneously. -/
structure EndListInvWith {P Key : Type u} [LinearOrder Key] (s : ListState P Key) (e : End)
    (del act : List ℕ) : Prop where
  del_ne : del ≠ []
  chain : IsListChain s e (del ++ act)
  chain_nodes : ∀ u ∈ del ++ act, u = 0 ∨ u ∈ s.inserted e
  del_eq : ∀ u ∈ del ++ act, u ∈ s.logDeleted e ↔ u ∈ del
  act_sorted : act.Pairwise fun u v =>
    ∃ ku kv, (s.nodes u).key = some ku ∧ (s.nodes v).key = some kv ∧ before ku kv e
  act_real : ∀ u ∈ act, u ∈ s.inserted e
  del_internal_marked : ∀ i (hi : i + 1 < del.length), ((s.nodes del[i]).next e).2 = true
  del_last_unmarked : ((s.nodes (del.getLast del_ne)).next e).2 = false
  act_unmarked : ∀ u ∈ act, ((s.nodes u).next e).2 = false
  unreached_marked : ∀ u, (u = 0 ∨ u ∈ s.inserted e) → u ∉ del ++ act →
    ((s.nodes u).next e).2 = true
  lastDel_postMark : ∀ p nxt, s.threads p = .exWriteLast e nxt →
    ∃ init last₂, del = init ++ [last₂, nxt] ∧ s.lastDeleted e = last₂ ∧ nxt ∈ s.inserted e
  lastDel_normal : (∀ p nxt, s.threads p ≠ .exWriteLast e nxt) →
    s.lastDeleted e = del.getLast del_ne
  exReadNext_var : ∀ p last, s.threads p = .exReadNext e last → last = s.lastDeleted e
  exMark_var : ∀ p last, s.threads p = .exMark e last → last = s.lastDeleted e ∧ act ≠ []
  exReserve_var : ∀ p nxt, s.threads p = .exReserve e nxt →
    nxt = s.lastDeleted e ∧ nxt ∈ s.inserted e

/-- Existential wrapper asserting `EndListInvWith s e del act` for some `del, act`. -/
@[expose]
def EndListInv {P Key : Type u} [LinearOrder Key] (s : ListState P Key) (e : End) : Prop :=
  ∃ del act, EndListInvWith s e del act

/-- Per-thread invariant for `Insert` phases (`insInit` through `insCAS`). -/
@[expose]
def InsPhaseInv {P Key : Type u} [LinearOrder Key] (s : ListState P Key) :
    ListPhase Key → Prop
  | .insInit e nid k =>
    1 ≤ nid ∧ nid < s.nextId ∧ (s.nodes nid).key = some k ∧ nid ∉ s.inserted e ∧
    (e = .max → nid ∈ s.inserted .min)
  | .insRead1 e nid k pred =>
    1 ≤ nid ∧ nid < s.nextId ∧ (s.nodes nid).key = some k ∧ nid ∉ s.inserted e ∧
    (e = .max → nid ∈ s.inserted .min) ∧ ValidPred s e k pred
  | .insWhile e nid k pred curr marked =>
    1 ≤ nid ∧ nid < s.nextId ∧ (s.nodes nid).key = some k ∧ nid ∉ s.inserted e ∧
    (e = .max → nid ∈ s.inserted .min) ∧ ValidPred s e k pred ∧
    (marked = true → ∃ cid, curr = some cid ∧ cid ∈ s.logDeleted e ∧ cid ∈ s.inserted e) ∧
    (∀ cid, curr = some cid → cid ∈ s.inserted e)
  | .insNewSucc e nid k pred curr =>
    1 ≤ nid ∧ nid < s.nextId ∧ (s.nodes nid).key = some k ∧ nid ∉ s.inserted e ∧
    (e = .max → nid ∈ s.inserted .min) ∧ ValidPred s e k pred ∧ afterCurr s.nodes k curr e ∧
    (∀ cid, curr = some cid → cid ∈ s.inserted e)
  | .insCAS e nid k pred curr =>
    1 ≤ nid ∧ nid < s.nextId ∧ (s.nodes nid).key = some k ∧ nid ∉ s.inserted e ∧
    (e = .max → nid ∈ s.inserted .min) ∧ ValidPred s e k pred ∧ afterCurr s.nodes k curr e ∧
    (∀ cid, curr = some cid → cid ∈ s.inserted e) ∧ (s.nodes nid).next e = (curr, false)
  | _ => True

@[simp] theorem insPhaseInv_idle {P Key : Type u} [LinearOrder Key] (s : ListState P Key) :
    InsPhaseInv s .idle := trivial
@[simp] theorem insPhaseInv_insAlloc {P Key : Type u} [LinearOrder Key] (s : ListState P Key)
    (k : Key) : InsPhaseInv s (.insAlloc k) := trivial
@[simp] theorem insPhaseInv_exReadLast {P Key : Type u} [LinearOrder Key] (s : ListState P Key)
    (e : End) : InsPhaseInv s (.exReadLast e) := trivial
@[simp] theorem insPhaseInv_exReadNext {P Key : Type u} [LinearOrder Key] (s : ListState P Key)
    (e : End) (last : ℕ) : InsPhaseInv s (.exReadNext e last) := trivial
@[simp] theorem insPhaseInv_exMark {P Key : Type u} [LinearOrder Key] (s : ListState P Key)
    (e : End) (last : ℕ) : InsPhaseInv s (.exMark e last) := trivial
@[simp] theorem insPhaseInv_exWriteLast {P Key : Type u} [LinearOrder Key] (s : ListState P Key)
    (e : End) (nxt : ℕ) : InsPhaseInv s (.exWriteLast e nxt) := trivial
@[simp] theorem insPhaseInv_exReserve {P Key : Type u} [LinearOrder Key] (s : ListState P Key)
    (e : End) (nxt : ℕ) : InsPhaseInv s (.exReserve e nxt) := trivial
@[simp] theorem insPhaseInv_returning {P Key : Type u} [LinearOrder Key] (s : ListState P Key)
    (op : DEPQOp Key) (r : DEPQResp Key) : InsPhaseInv s (.returning op r) := trivial

theorem insPhaseInv_insInit_mk {P Key : Type u} [LinearOrder Key] {s : ListState P Key}
    {e : End} {nid : ℕ} {k : Key}
    (h1 : 1 ≤ nid) (h2 : nid < s.nextId) (h3 : (s.nodes nid).key = some k)
    (h4 : nid ∉ s.inserted e) (h5 : e = .max → nid ∈ s.inserted .min) :
    InsPhaseInv s (.insInit e nid k) := ⟨h1, h2, h3, h4, h5⟩

theorem insPhaseInv_insCAS_of_insNewSucc {P Key : Type u} [LinearOrder Key] {s : ListState P Key}
    {e : End} {nid : ℕ} {k : Key} {pred : ℕ} {curr : Option ℕ}
    (h : InsPhaseInv s (.insNewSucc e nid k pred curr))
    (hnext : (s.nodes nid).next e = (curr, false)) :
    InsPhaseInv s (.insCAS e nid k pred curr) :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1,
    h.2.2.2.2.2.2.2, hnext⟩

/-- Full inductive configuration invariant for Algorithm 3 (`list-code`). -/
structure ListStateInv {P Key : Type u} [LinearOrder Key] (s : ListState P Key) : Prop where
  nextId_pos : 1 ≤ s.nextId
  dummy_key : (s.nodes 0).key = none
  alloc_key : ∀ u, 1 ≤ u → u < s.nextId → ∃ k, (s.nodes u).key = some k
  distinct_keys : ∀ u v ku kv, 1 ≤ u → u < s.nextId → 1 ≤ v → v < s.nextId →
    (s.nodes u).key = some ku → (s.nodes v).key = some kv → ku = kv → u = v
  inserted_bounds : ∀ e u, u ∈ s.inserted e → 1 ≤ u ∧ u < s.nextId
  max_sub_min : ∀ u, u ∈ s.inserted .max → u ∈ s.inserted .min
  logDel_subset : ∀ e u, u ∈ s.logDeleted e → u = 0 ∨ u ∈ s.inserted e
  zero_logDel : ∀ e, 0 ∈ s.logDeleted e
  edge_target_inserted : ∀ e u cid, (u = 0 ∨ u ∈ s.inserted e) →
    ((s.nodes u).next e).1 = some cid → cid ∈ s.inserted e
  marked_target_logDel : ∀ e u, (u = 0 ∨ u ∈ s.inserted e) →
    ((s.nodes u).next e).2 = true → ∃ cid, ((s.nodes u).next e).1 = some cid ∧ cid ∈ s.logDeleted e
  dual_ex : ∀ e p q, (s.threads p).isActiveExtract e → (s.threads q).isActiveExtract e → p = q
  endInv : ∀ e, EndListInv s e
  owner_inj : ∀ p q nid, ownedNode (s.threads p) = some nid →
    ownedNode (s.threads q) = some nid → p = q
  ins_phase : ∀ p, InsPhaseInv s (s.threads p)

/-! ### 2. Monotonicity & Allocation Helpers -/

theorem step_nextId_and_keys {P Key : Type u} [DecidableEq P] [LinearOrder Key]
    {s s' : ListState P Key} {a : ListAction P Key} (h : ListStep s a s') :
    s.nextId ≤ s'.nextId ∧
    (∀ u, u < s.nextId → (s'.nodes u).key = (s.nodes u).key) ∧
    (∀ u, s.nextId ≤ u → u < s'.nextId →
      ∃ p k, a = .insAlloc p k u ∧ (s'.nodes u).key = some k) := by
  cases h with
  | insAlloc p k _ =>
    refine ⟨Nat.le_succ _, fun u hu => by
      simp [Function.update_of_ne (Nat.ne_of_lt hu)], fun u h1 h2 => ?_⟩
    dsimp only at h2
    have hu : u = s.nextId := by omega
    subst hu
    exact ⟨p, k, rfl, by simp⟩
  | insNewSucc _ _ nid _ _ _ _ =>
    refine ⟨le_refl _, fun u _ => ?_, fun _ h1 h2 => by dsimp only at h2; omega⟩
    simp
  | insCASSucc _ _ _ _ pred _ _ _ =>
    refine ⟨le_refl _, fun u _ => ?_, fun _ h1 h2 => by dsimp only at h2; omega⟩
    simp
  | exMark _ _ last _ _ _ =>
    refine ⟨le_refl _, fun u _ => ?_, fun _ h1 h2 => by dsimp only at h2; omega⟩
    simp
  | exReserveSucc _ _ nxt _ _ _ _ =>
    refine ⟨le_refl _, fun u _ => ?_, fun _ h1 h2 => by dsimp only at h2; omega⟩
    simp
  | invokeInsert _ _ _ | invokeExtract _ _ _ _ | insInitPred _ _ _ _ _ | insRead1 _ _ _ _ _ _
  | insAdvance _ _ _ _ _ _ _ _ _ | insExitWhile _ _ _ _ _ _ _ _ | insCASFail _ _ _ _ _ _ _ _
  | exReadLast _ _ _ | exReadNextEmpty _ _ _ _ _ | exReadNextSome _ _ _ _ _ _
  | exWriteLast _ _ _ _ | exReserveFail _ _ _ _ _ | updateHead _ _ | ret _ _ _ _ =>
    exact ⟨le_refl _, fun _ _ => rfl, fun _ h1 h2 => by dsimp only at h2; omega⟩

theorem nextId_mono {P Key : Type u} [DecidableEq P] [LinearOrder Key]
    (exec : ListExec P Key) {t₁ t₂ : Fin (exec.len + 1)} (hle : t₁.1 ≤ t₂.1) :
    (exec.states t₁).nextId ≤ (exec.states t₂).nextId ∧
    ∀ u, u < (exec.states t₁).nextId →
      ((exec.states t₂).nodes u).key = ((exec.states t₁).nodes u).key := by
  rcases t₁ with ⟨i, hi⟩
  rcases t₂ with ⟨j, hj⟩
  dsimp only at hle ⊢
  induction j with
  | zero =>
    have : i = 0 := by omega
    subst this; exact ⟨le_refl _, fun _ _ => rfl⟩
  | succ m ih =>
    rcases Nat.eq_or_lt_of_le hle with rfl | hlt
    · exact ⟨le_refl _, fun _ _ => rfl⟩
    · have hm : m < exec.len := Nat.lt_of_succ_lt_succ hj
      obtain ⟨h1, h2⟩ := ih (Nat.lt_succ_of_lt hm) (Nat.le_of_lt_succ hlt)
      obtain ⟨hs1, hs2, _⟩ := step_nextId_and_keys (exec.valid ⟨m, hm⟩)
      exact ⟨le_trans h1 hs1, fun u hu => (hs2 u (lt_of_lt_of_le hu h1)).trans (h2 u hu)⟩

theorem exists_insAlloc_of_lt_nextId {P Key : Type u} [DecidableEq P] [LinearOrder Key]
    (exec : ListExec P Key) {t : Fin (exec.len + 1)} {u : ℕ}
    (hu1 : 1 ≤ u) (hu2 : u < (exec.states t).nextId) :
    ∃ (s : Fin exec.len) (p : P) (k : Key),
      s.1 < t.1 ∧ exec.actions s = .insAlloc p k u ∧ ((exec.states t).nodes u).key = some k := by
  rcases t with ⟨n, hn⟩
  dsimp only at hu2 ⊢
  induction n with
  | zero => rw [exec.init_eq, listInit_nextId] at hu2; omega
  | succ m ih =>
    have hm : m < exec.len := Nat.lt_of_succ_lt_succ hn
    obtain ⟨hs1, hs2, hs3⟩ := step_nextId_and_keys (exec.valid ⟨m, hm⟩)
    by_cases hlt : u < (exec.states ⟨m, Nat.lt_succ_of_lt hm⟩).nextId
    · obtain ⟨s, p, k, hslt, hact, hkey⟩ := ih (Nat.lt_succ_of_lt hm) hlt
      exact ⟨s, p, k, Nat.lt_succ_of_lt hslt, hact, (hs2 u hlt).trans hkey⟩
    · push Not at hlt
      obtain ⟨p, k, hact, hkey⟩ := hs3 u hlt hu2
      exact ⟨⟨m, hm⟩, p, k, Nat.lt_succ_self m, hact, hkey⟩

/-! ### 3. List-Chain Splice & Prefix-Drop Helpers -/

theorem isListChain_update_unreached {P Key : Type u} {s s' : ListState P Key} {e : End}
    {L : List ℕ} (hc : IsListChain s e L) (hhead : s'.head e = s.head e)
    (hnodes : ∀ u ∈ L, ((s'.nodes u).next e).1 = ((s.nodes u).next e).1) :
    IsListChain s' e L := by
  refine ⟨hc.1, hc.2.1, hhead ▸ hc.2.2.1, fun i hi => ?_, fun w hw => ?_⟩
  · rw [hnodes L[i] (List.getElem_mem _)]; exact hc.2.2.2.1 i hi
  · rw [hnodes w (List.mem_of_getLast? hw)]; exact hc.2.2.2.2 w hw

theorem isListChain_insert_after {P Key : Type u} {s s' : ListState P Key} {e : End}
    {L : List ℕ} (hc : IsListChain s e L) (hhead : s'.head e = s.head e)
    {idx : ℕ} (hidx : idx < L.length) {nid : ℕ} (hnid : nid ∉ L)
    (hpred : ((s'.nodes L[idx]).next e).1 = some nid)
    (hnid_next : ((s'.nodes nid).next e).1 = ((s.nodes L[idx]).next e).1)
    (hother : ∀ u ∈ L, u ≠ L[idx] → ((s'.nodes u).next e).1 = ((s.nodes u).next e).1) :
    IsListChain s' e (L.take (idx + 1) ++ nid :: L.drop (idx + 1)) := by
  set pre := L.take (idx + 1)
  set suf := L.drop (idx + 1)
  have hL : pre ++ suf = L := List.take_append_drop (idx + 1) L
  have hpre_len : pre.length = idx + 1 := List.length_take_of_le (Nat.succ_le_of_lt hidx)
  have hsuf_len : suf.length = L.length - (idx + 1) := List.length_drop
  have hne : pre ++ nid :: suf ≠ [] := by simp [pre]
  have hnodup : (pre ++ nid :: suf).Nodup := by
    have hnd : (pre ++ suf).Nodup := hL ▸ hc.2.1
    rw [List.nodup_append] at hnd ⊢
    obtain ⟨hnd1, hnd2, hdisj⟩ := hnd
    refine ⟨hnd1, List.nodup_cons.mpr ⟨fun h => hnid (hL ▸ List.mem_append_right _ h), hnd2⟩, ?_⟩
    intro x hx y hy
    rcases List.mem_cons.mp hy with rfl | hy'
    · intro heq; subst heq; exact hnid (hL ▸ List.mem_append_left _ hx)
    · exact hdisj x hx y hy'
  have hhd : (pre ++ nid :: suf).head? = some (s'.head e) := by
    have hpre_ne : pre ≠ [] := by intro h; simp [h] at hpre_len
    rw [List.head?_append_of_ne_nil _ hpre_ne, hhead, ← hc.2.2.1, ← hL,
      List.head?_append_of_ne_nil _ hpre_ne]
  have hget_pre : ∀ k (hk : k < pre.length), pre[k] = L[k]'(by omega) := fun k hk => by
    simp [pre]
  have hget_suf : ∀ k (hk : k < suf.length), suf[k] = L[idx + 1 + k]'(by omega) := fun k hk => by
    simp [suf]
  have hstep : ∀ i (hi : i + 1 < (pre ++ nid :: suf).length),
      ((s'.nodes (pre ++ nid :: suf)[i]).next e).1 = some (pre ++ nid :: suf)[i + 1] := by
    intro i hi
    have hi_bound : i + 1 < L.length + 1 := by
      simp only [List.length_append, List.length_cons, hpre_len, hsuf_len] at hi; omega
    by_cases h1 : i < idx
    · have hi_pre : i < pre.length := by omega
      have hi1_pre : i + 1 < pre.length := by omega
      rw [List.getElem_append_left hi_pre, List.getElem_append_left hi1_pre,
        hget_pre i hi_pre, hget_pre (i + 1) hi1_pre]
      have hne_u : L[i]'(by omega) ≠ L[idx] := fun heq => by
        have := (List.Nodup.getElem_inj_iff hc.2.1).mp heq; omega
      rw [hother _ (List.getElem_mem _) hne_u]
      exact hc.2.2.2.1 i (by omega)
    · by_cases h2 : i = idx
      · subst h2
        have hi_pre : i < pre.length := by omega
        rw [List.getElem_append_left hi_pre, hget_pre i hi_pre,
          List.getElem_append_right (by omega : pre.length ≤ i + 1)]
        simp [hpre_len, hpred]
      · by_cases h3 : i = idx + 1
        · subst h3
          rw [List.getElem_append_right (by omega : pre.length ≤ idx + 1),
            List.getElem_append_right (by omega : pre.length ≤ idx + 2)]
          have hsuf_pos : 0 < suf.length := by
            simp only [List.length_append, List.length_cons, hpre_len] at hi; omega
          have hidx1 : idx + 1 < L.length := by omega
          have hlhs : (nid :: suf)[idx + 1 - pre.length]'(by
              simp only [List.length_cons]; omega) = nid := by
            have hsub : idx + 1 - pre.length = 0 := by omega
            simp [hsub]
          have hrhs : (nid :: suf)[idx + 1 + 1 - pre.length]'(by
              simp only [List.length_cons]; omega) = L[idx + 1] := by
            have hsub : idx + 1 + 1 - pre.length = 1 := by omega
            simp [hsub, suf]
          rw [hlhs, hrhs, hnid_next]
          exact hc.2.2.2.1 idx hidx1
        · rw [List.getElem_append_right (by omega : pre.length ≤ i),
            List.getElem_append_right (by omega : pre.length ≤ i + 1)]
          set m := i - (idx + 2)
          have hm1 : m + 1 < suf.length := by
            simp only [List.length_append, List.length_cons, hpre_len] at hi; omega
          have hlhs : (nid :: suf)[i - pre.length]'(by
              simp only [List.length_cons]; omega) = L[idx + 1 + m]'(by omega) := by
            have hsub : i - pre.length = m + 1 := by omega
            simp [hsub, suf]
          have hrhs : (nid :: suf)[i + 1 - pre.length]'(by
              simp only [List.length_cons]; omega) = L[idx + 1 + m + 1]'(by omega) := by
            have hsub : i + 1 - pre.length = m + 2 := by omega
            have h1' : (nid :: suf)[m + 2]'(by simp only [List.length_cons]; omega) =
                suf[m + 1]'hm1 := rfl
            simp only [hsub, h1', hget_suf (m + 1) hm1, Nat.add_assoc]
          rw [hlhs, hrhs]
          have hne_u : L[idx + 1 + m]'(by omega) ≠ L[idx] := fun heq => by
            have := (List.Nodup.getElem_inj_iff hc.2.1).mp heq; omega
          rw [hother _ (List.getElem_mem _) hne_u]
          exact hc.2.2.2.1 (idx + 1 + m) (by omega)
  have hlast : ∀ w, (pre ++ nid :: suf).getLast? = some w → ((s'.nodes w).next e).1 = none := by
    intro w hw
    cases hsuf_eq : suf with
    | nil =>
      rw [hsuf_eq, List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)] at hw
      simp only [List.getLast?_singleton, Option.some.injEq] at hw
      subst hw
      have hidx_last : idx + 1 = L.length := by
        have := congrArg List.length hsuf_eq; rw [hsuf_len] at this; simp at this; omega
      have hL_last : L.getLast? = some L[idx] := by
        rw [List.getLast?_eq_getElem?, show L.length - 1 = idx by omega,
          List.getElem?_eq_getElem hidx]
      rw [hnid_next]; exact hc.2.2.2.2 _ hL_last
    | cons y ys =>
      rw [hsuf_eq, List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _),
        List.getLast?_cons_cons] at hw
      have hL_last : L.getLast? = some w := by
        rw [← hL, hsuf_eq, List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)]; exact hw
      have hw_mem : w ∈ L := List.mem_of_getLast? hL_last
      have hw_ne : w ≠ L[idx] := by
        have hw_suf : w ∈ suf := hsuf_eq ▸ List.mem_of_getLast? hw
        intro heq
        have hnd : (pre ++ suf).Nodup := hL ▸ hc.2.1
        have hidx_pre : L[idx] ∈ pre := by
          have : pre[idx]'(by omega) = L[idx] := hget_pre idx (by omega)
          rw [← this]; exact List.getElem_mem _
        exact (List.nodup_append.mp hnd).2.2 _ hidx_pre _ hw_suf heq.symm
      rw [hother w hw_mem hw_ne]; exact hc.2.2.2.2 w hL_last
  exact ⟨hne, hnodup, hhd, hstep, hlast⟩

theorem isListChain_drop_prefix {P Key : Type u} {s s' : ListState P Key} {e : End}
    {del act : List ℕ} (hne : del ≠ []) (hc : IsListChain s e (del ++ act))
    (hhead : s'.head e = del.getLast hne)
    (hnodes : ∀ u, s'.nodes u = s.nodes u) :
    IsListChain s' e ([del.getLast hne] ++ act) := by
  have hdel_eq : del = del.dropLast ++ [del.getLast hne] := (List.dropLast_append_getLast hne).symm
  have hL : del ++ act = del.dropLast ++ ([del.getLast hne] ++ act) := by
    rw [← List.append_assoc, ← hdel_eq]
  set k := del.dropLast.length
  set L' := [del.getLast hne] ++ act
  have hL'_ne : L' ≠ [] := List.cons_ne_nil _ _
  have hnodup : L'.Nodup := by
    have hnd := hc.2.1; rw [hL, List.nodup_append] at hnd; exact hnd.2.1
  have hget : ∀ i (hi : i < L'.length), (del ++ act)[k + i]'(by
      rw [hL, List.length_append]; omega) = L'[i] := by
    intro i hi
    have h1 : (del.dropLast ++ L')[k + i]'(by rw [List.length_append]; omega) = L'[i] := by
      simp [k]
    simpa only [hL] using h1
  refine ⟨List.cons_ne_nil _ _, hnodup, by simp [L', hhead], fun i hi => ?_, fun w hw => ?_⟩
  · rw [hnodes, ← hget i (Nat.lt_of_succ_lt hi), ← hget (i + 1) hi]
    have hi' : k + i + 1 < (del ++ act).length := by rw [hL, List.length_append]; omega
    simpa [Nat.add_assoc] using hc.2.2.2.1 (k + i) hi'
  · rw [hnodes]
    have hL_last : (del ++ act).getLast? = some w := by
      rw [hL, List.getLast?_append_of_ne_nil _ hL'_ne]; exact hw
    exact hc.2.2.2.2 w hL_last

/-! ### 4. Frame Helpers & Core List-Mutation Preservation -/

theorem endListInvWith_frame {P Key : Type u} [LinearOrder Key]
    {s s' : ListState P Key} {e : End} {del act : List ℕ} (he : EndListInvWith s e del act)
    (hnodes : ∀ u, (u = 0 ∨ u ∈ s.inserted e) →
      (s'.nodes u).key = (s.nodes u).key ∧ (s'.nodes u).next e = (s.nodes u).next e)
    (hhead : s'.head e = s.head e) (hlast : s'.lastDeleted e = s.lastDeleted e)
    (hlog : s'.logDeleted e = s.logDeleted e) (hins : s'.inserted e = s.inserted e)
    (hpost : ∀ p nxt, s'.threads p = .exWriteLast e nxt → s.threads p = .exWriteLast e nxt)
    (hpost_rev : (∀ p nxt, s'.threads p ≠ .exWriteLast e nxt) →
      ∀ p nxt, s.threads p ≠ .exWriteLast e nxt)
    (hrn : ∀ p last, s'.threads p = .exReadNext e last → s.threads p = .exReadNext e last)
    (hm : ∀ p last, s'.threads p = .exMark e last → s.threads p = .exMark e last)
    (hr : ∀ p nxt, s'.threads p = .exReserve e nxt → s.threads p = .exReserve e nxt) :
    EndListInvWith s' e del act where
  del_ne := he.del_ne
  chain := isListChain_update_unreached he.chain hhead fun u hu =>
    congrArg Prod.fst (hnodes u (he.chain_nodes u hu)).2
  chain_nodes := fun u hu => hins ▸ he.chain_nodes u hu
  del_eq := fun u hu => hlog ▸ he.del_eq u hu
  act_sorted := he.act_sorted.imp_of_mem fun {u v} hu hv ⟨ku, kv, hku, hkv, hb⟩ =>
    ⟨ku, kv, (hnodes u (Or.inr (he.act_real u hu))).1.trans hku,
      (hnodes v (Or.inr (he.act_real v hv))).1.trans hkv, hb⟩
  act_real := fun u hu => hins ▸ he.act_real u hu
  del_internal_marked := fun i hi => by
    have hmem : del[i] ∈ del ++ act := List.mem_append_left _ (List.getElem_mem _)
    rw [(hnodes _ (he.chain_nodes _ hmem)).2]; exact he.del_internal_marked i hi
  del_last_unmarked := by
    have hmem : del.getLast he.del_ne ∈ del ++ act :=
      List.mem_append_left _ (List.getLast_mem he.del_ne)
    rw [(hnodes _ (he.chain_nodes _ hmem)).2]; exact he.del_last_unmarked
  act_unmarked := fun u hu => by
    rw [(hnodes u (Or.inr (he.act_real u hu))).2]; exact he.act_unmarked u hu
  unreached_marked := fun u hu hnot => by
    rw [hins] at hu; rw [(hnodes u hu).2]; exact he.unreached_marked u hu hnot
  lastDel_postMark := fun p nxt hp => by
    obtain ⟨init, last₂, hdel, hld, hreal⟩ := he.lastDel_postMark p nxt (hpost p nxt hp)
    exact ⟨init, last₂, hdel, hlast.trans hld, hins ▸ hreal⟩
  lastDel_normal := fun hno => hlast.trans (he.lastDel_normal (hpost_rev hno))
  exReadNext_var := fun p last hp => (he.exReadNext_var p last (hrn p last hp)).trans hlast.symm
  exMark_var := fun p last hp => by
    obtain ⟨h1, h2⟩ := he.exMark_var p last (hm p last hp)
    exact ⟨h1.trans hlast.symm, h2⟩
  exReserve_var := fun p nxt hp => by
    obtain ⟨h1, h2⟩ := he.exReserve_var p nxt (hr p nxt hp)
    exact ⟨h1.trans hlast.symm, hins ▸ h2⟩

theorem insPhaseInv_mono {P Key : Type u} [LinearOrder Key]
    {s₁ s₂ : ListState P Key} {ph : ListPhase Key} (h : InsPhaseInv s₁ ph)
    (hnid : s₁.nextId ≤ s₂.nextId)
    (hkeys : ∀ u, u < s₁.nextId → (s₂.nodes u).key = (s₁.nodes u).key)
    (hins_sub : ∀ e u, u ∈ s₁.inserted e → u ∈ s₂.inserted e)
    (hins_not : ∀ e nid, ownedNode ph = some nid → nid ∉ s₁.inserted e → nid ∉ s₂.inserted e)
    (hlog_sub : ∀ e u, u ∈ s₁.logDeleted e → u ∈ s₂.logDeleted e)
    (hnext_own : ∀ e nid k pred curr, ph = .insCAS e nid k pred curr →
      (s₂.nodes nid).next e = (s₁.nodes nid).next e)
    (hins_bds : ∀ e u, u ∈ s₁.inserted e → 1 ≤ u ∧ u < s₁.nextId)
    (hnpos : 1 ≤ s₁.nextId) :
    InsPhaseInv s₂ ph := by
  have hvp : ∀ {e k pred}, ValidPred s₁ e k pred → ValidPred s₂ e k pred := fun {e k pred} hv => by
    refine ⟨hv.1.elim Or.inl (fun hi => Or.inr (hins_sub e _ hi)),
      hv.2.elim (fun hl => Or.inl (hlog_sub e _ hl)) fun ⟨kp, hkp, hb⟩ => ?_⟩
    have hlt : pred < s₁.nextId := hv.1.elim (fun h0 => by omega) (fun hi => (hins_bds e _ hi).2)
    exact Or.inr ⟨kp, (hkeys pred hlt).trans hkp, hb⟩
  have hac : ∀ {e k curr}, afterCurr s₁.nodes k curr e →
      (∀ cid, curr = some cid → cid ∈ s₁.inserted e) → afterCurr s₂.nodes k curr e := by
    intro e k curr ha hm
    cases curr with
    | none => trivial
    | some cid =>
      obtain ⟨ck, hck, hb⟩ := ha
      exact ⟨ck, (hkeys cid (hins_bds e cid (hm cid rfl)).2).trans hck, hb⟩
  cases ph with
  | insInit e nid k =>
    obtain ⟨a1, a2, a3, a4, a5⟩ := h
    exact ⟨a1, lt_of_lt_of_le a2 hnid, (hkeys nid a2).trans a3,
      hins_not e nid rfl a4, fun hm => hins_sub .min nid (a5 hm)⟩
  | insRead1 e nid k pred =>
    obtain ⟨a1, a2, a3, a4, a5, a6⟩ := h
    exact ⟨a1, lt_of_lt_of_le a2 hnid, (hkeys nid a2).trans a3,
      hins_not e nid rfl a4, fun hm => hins_sub .min nid (a5 hm), hvp a6⟩
  | insWhile e nid k pred curr marked =>
    obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8⟩ := h
    exact ⟨a1, lt_of_lt_of_le a2 hnid, (hkeys nid a2).trans a3,
      hins_not e nid rfl a4, fun hm => hins_sub .min nid (a5 hm), hvp a6,
      fun hmk => by obtain ⟨c, hc1, hc2, hc3⟩ := a7 hmk; exact ⟨c, hc1, hlog_sub e c hc2,
        hins_sub e c hc3⟩, fun c hc => hins_sub e c (a8 c hc)⟩
  | insNewSucc e nid k pred curr =>
    obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8⟩ := h
    exact ⟨a1, lt_of_lt_of_le a2 hnid, (hkeys nid a2).trans a3,
      hins_not e nid rfl a4, fun hm => hins_sub .min nid (a5 hm), hvp a6, hac a7 a8,
      fun c hc => hins_sub e c (a8 c hc)⟩
  | insCAS e nid k pred curr =>
    obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9⟩ := h
    exact ⟨a1, lt_of_lt_of_le a2 hnid, (hkeys nid a2).trans a3,
      hins_not e nid rfl a4, fun hm => hins_sub .min nid (a5 hm), hvp a6, hac a7 a8,
      fun c hc => hins_sub e c (a8 c hc), (hnext_own e nid k pred curr rfl).trans a9⟩
  | _ => trivial

/-- Unified frame lemma for any step that leaves `nodes`, `nextId`, `head`, `lastDeleted`,
`logDeleted`, and `inserted` unchanged, updating only `threads p := newPh` (plus optionally
`completed` and `history`). -/
theorem listStateInv_update_thread {P Key : Type u} [DecidableEq P] [LinearOrder Key]
    {s s' : ListState P Key} (hinv : ListStateInv s) (p : P) (newPh : ListPhase Key)
    (hnodes : s'.nodes = s.nodes) (hnid : s'.nextId = s.nextId)
    (hhead : s'.head = s.head) (hlast : s'.lastDeleted = s.lastDeleted)
    (hlog : s'.logDeleted = s.logDeleted) (hins : s'.inserted = s.inserted)
    (hth : s'.threads = Function.update s.threads p newPh)
    (hdual : ∀ e q₁ q₂, (s'.threads q₁).isActiveExtract e → (s'.threads q₂).isActiveExtract e →
      q₁ = q₂)
    (hown : ∀ nid, ownedNode newPh = some nid → ownedNode (s.threads p) = some nid)
    (hins_p : InsPhaseInv s newPh)
    (hnot_post_new : ∀ e nxt, newPh ≠ .exWriteLast e nxt)
    (hnot_post_old : ∀ e nxt, s.threads p ≠ .exWriteLast e nxt)
    (hrn_new : ∀ e last, newPh = .exReadNext e last → last = s.lastDeleted e)
    (hm_new : ∀ e last, newPh = .exMark e last →
      ∀ del act, EndListInvWith s e del act → last = s.lastDeleted e ∧ act ≠ [])
    (hr_new : ∀ e nxt, newPh = .exReserve e nxt → False) :
    ListStateInv s' := by
  have hins_eq : ∀ ph, InsPhaseInv s' ph ↔ InsPhaseInv s ph := fun ph => by
    constructor
    · intro h; exact insPhaseInv_mono h (le_of_eq hnid)
        (fun u _ => by rw [hnodes]) (fun e u hu => by rwa [← hins])
        (fun e _ _ hnot hi => hnot (by rwa [hins]))
        (fun e u hu => by rwa [← hlog])
        (fun e nid _ _ _ _ => by rw [hnodes])
        (fun e u hu => by rw [hnid]; exact hinv.inserted_bounds e u (by rwa [← hins]))
        (hnid ▸ hinv.nextId_pos)
    · intro h; exact insPhaseInv_mono h (le_of_eq hnid.symm)
        (fun u _ => by rw [hnodes]) (fun e u hu => by rwa [hins])
        (fun e _ _ hnot hi => hnot (by rwa [← hins]))
        (fun e u hu => by rwa [hlog])
        (fun e nid _ _ _ _ => by rw [hnodes])
        hinv.inserted_bounds hinv.nextId_pos
  refine {
    nextId_pos := hnid ▸ hinv.nextId_pos
    dummy_key := hnodes ▸ hinv.dummy_key
    alloc_key := fun u h1 h2 => hnodes ▸ hinv.alloc_key u h1 (hnid ▸ h2)
    distinct_keys := fun u v ku kv h1 h2 h3 h4 =>
      hnodes ▸ hinv.distinct_keys u v ku kv h1 (hnid ▸ h2) h3 (hnid ▸ h4)
    inserted_bounds := fun e u hu => hnid ▸ hinv.inserted_bounds e u (hins ▸ hu)
    max_sub_min := fun u hu => hins ▸ hinv.max_sub_min u (hins ▸ hu)
    logDel_subset := fun e u hu => hins ▸ hinv.logDel_subset e u (hlog ▸ hu)
    zero_logDel := fun e => hlog ▸ hinv.zero_logDel e
    edge_target_inserted := fun e u cid hu h =>
      hins ▸ hinv.edge_target_inserted e u cid (hins ▸ hu) (hnodes ▸ h)
    marked_target_logDel := fun e u hu h => by
      obtain ⟨cid, h1, h2⟩ := hinv.marked_target_logDel e u (hins ▸ hu) (hnodes ▸ h)
      exact ⟨cid, hnodes ▸ h1, hlog ▸ h2⟩
    dual_ex := hdual
    endInv := fun e => by
      obtain ⟨del, act, he⟩ := hinv.endInv e
      refine ⟨del, act, {
        del_ne := he.del_ne
        chain := isListChain_update_unreached he.chain (congrFun hhead e)
          (fun _ _ => by rw [hnodes])
        chain_nodes := fun u hu => hins ▸ he.chain_nodes u hu
        del_eq := fun u hu => hlog ▸ he.del_eq u hu
        act_sorted := hnodes ▸ he.act_sorted
        act_real := fun u hu => hins ▸ he.act_real u hu
        del_internal_marked := fun i hi => hnodes ▸ he.del_internal_marked i hi
        del_last_unmarked := hnodes ▸ he.del_last_unmarked
        act_unmarked := fun u hu => hnodes ▸ he.act_unmarked u hu
        unreached_marked := fun u hu hnot => hnodes ▸ he.unreached_marked u (hins ▸ hu) hnot
        lastDel_postMark := fun q nxt hq => by
          rw [hth] at hq
          by_cases hqp : q = p
          · subst hqp; simp only [Function.update_self] at hq; exact absurd hq (hnot_post_new e nxt)
          · simp only [Function.update_of_ne hqp] at hq
            obtain ⟨init, l2, hd, hld, hr⟩ := he.lastDel_postMark q nxt hq
            exact ⟨init, l2, hd, (congrFun hlast e).trans hld, hins ▸ hr⟩
        lastDel_normal := fun hno => (congrFun hlast e).trans (he.lastDel_normal fun q nxt hq => by
          by_cases hqp : q = p
          · subst hqp; exact hnot_post_old e nxt hq
          · exact hno q nxt (by rw [hth, Function.update_of_ne hqp]; exact hq))
        exReadNext_var := fun q last hq => by
          rw [hth] at hq
          by_cases hqp : q = p
          · subst hqp; simp only [Function.update_self] at hq
            exact (hrn_new e last hq).trans (congrFun hlast e).symm
          · simp only [Function.update_of_ne hqp] at hq
            exact (he.exReadNext_var q last hq).trans (congrFun hlast e).symm
        exMark_var := fun q last hq => by
          rw [hth] at hq
          by_cases hqp : q = p
          · subst hqp; simp only [Function.update_self] at hq
            obtain ⟨h1, h2⟩ := hm_new e last hq del act he
            exact ⟨h1.trans (congrFun hlast e).symm, h2⟩
          · simp only [Function.update_of_ne hqp] at hq
            obtain ⟨h1, h2⟩ := he.exMark_var q last hq
            exact ⟨h1.trans (congrFun hlast e).symm, h2⟩
        exReserve_var := fun q nxt hq => by
          rw [hth] at hq
          by_cases hqp : q = p
          · subst hqp; simp only [Function.update_self] at hq; exact (hr_new e nxt hq).elim
          · simp only [Function.update_of_ne hqp] at hq
            obtain ⟨h1, h2⟩ := he.exReserve_var q nxt hq
            exact ⟨h1.trans (congrFun hlast e).symm, hins ▸ h2⟩ }⟩
    owner_inj := fun q₁ q₂ nid h1 h2 => by
      have hsub : ∀ q, ownedNode (s'.threads q) = some nid →
          ownedNode (s.threads q) = some nid := by
        intro q hq; rw [hth] at hq
        by_cases hqp : q = p
        · subst hqp; simp only [Function.update_self] at hq; exact hown nid hq
        · simpa [Function.update_of_ne hqp] using hq
      exact hinv.owner_inj q₁ q₂ nid (hsub q₁ h1) (hsub q₂ h2)
    ins_phase := fun q => by
      rw [hth]
      by_cases hqp : q = p
      · subst hqp; simp only [Function.update_self]; exact (hins_eq newPh).mpr hins_p
      · simp only [Function.update_of_ne hqp]; exact (hins_eq _).mpr (hinv.ins_phase q) }

/-- Core preservation of `EndListInv s e` under a successful `L:ins0-cas` inserting `nid`. -/
theorem endListInv_insCASSucc {P Key : Type u} [DecidableEq P] [LinearOrder Key]
    {s : ListState P Key} (hinv : ListStateInv s) {p : P} {e : End} {nid : ℕ} {k : Key}
    {pred : ℕ} {curr : Option ℕ}
    (hph : s.threads p = .insCAS e nid k pred curr)
    (hcas : (s.nodes pred).next e = (curr, false)) :
    EndListInv
      { s with
        nodes := updateNodeNext s.nodes pred e (some nid, false)
        inserted := Function.update s.inserted e (insert nid (s.inserted e))
        threads := Function.update s.threads p
          (match e with
           | .min => .insInit .max nid k
           | .max => .returning (.insert k) .insertAck) } e := by
  let s' : ListState P Key :=
    { s with
      nodes := updateNodeNext s.nodes pred e (some nid, false)
      inserted := Function.update s.inserted e (insert nid (s.inserted e))
      threads := Function.update s.threads p
        (match e with
         | .min => .insInit .max nid k
         | .max => .returning (.insert k) .insertAck) }
  change EndListInv s' e
  obtain ⟨del, act, he⟩ := hinv.endInv e
  have hp_inv := hinv.ins_phase p; rw [hph] at hp_inv
  obtain ⟨hnid1, _, hnid_key, hnid_notins, _, hvp, hafter, _, hnid_next⟩ := hp_inv
  have hnid_ne0 : nid ≠ 0 := by omega
  have hpred_mem : pred ∈ del ++ act := by
    by_contra hnot
    have hmk := he.unreached_marked pred hvp.1 hnot
    rw [hcas] at hmk; cases hmk
  have hnid_not_mem : nid ∉ del ++ act := fun h => by
    rcases he.chain_nodes nid h with h0 | hi
    · exact hnid_ne0 h0
    · exact hnid_notins hi
  obtain ⟨idx, hidx_lt, hidx_eq⟩ := List.getElem_of_mem hpred_mem
  have hpred_ge : del.length - 1 ≤ idx := by
    by_contra hlt
    have hmk := he.del_internal_marked idx (by omega)
    have hget_del : (del ++ act)[idx] = del[idx]'(by omega) := List.getElem_append_left (by omega)
    rw [hget_del] at hidx_eq; rw [hidx_eq, hcas] at hmk; cases hmk
  have hcurr_eq : curr = (del ++ act)[idx + 1]? := by
    by_cases hlt1 : idx + 1 < (del ++ act).length
    · have hptr := he.chain.2.2.2.1 idx hlt1
      rw [hidx_eq, hcas] at hptr; rw [List.getElem?_eq_getElem hlt1]; exact hptr
    · have hlast : (del ++ act).getLast? = some pred := by
        rw [List.getLast?_eq_getElem?, show (del ++ act).length - 1 = idx by omega,
          List.getElem?_eq_getElem hidx_lt, hidx_eq]
      have hnone := he.chain.2.2.2.2 pred hlast
      rw [hcas] at hnone; rw [List.getElem?_eq_none (by omega)]; exact hnone
  have hnew_chain : IsListChain s' e
      ((del ++ act).take (idx + 1) ++ nid :: (del ++ act).drop (idx + 1)) := by
    refine isListChain_insert_after (s' := s') he.chain rfl hidx_lt hnid_not_mem ?_ ?_ ?_
    · rw [hidx_eq]; simp [s']
    · have hne_pn : nid ≠ pred := fun h => hnid_not_mem (h ▸ hpred_mem)
      rw [hidx_eq]
      simp [s', updateNodeNext_of_ne _ hne_pn, hnid_next, hcas]
    · intro u _ hne; rw [hidx_eq] at hne; simp [s', updateNodeNext_of_ne _ hne]
  set k_off := idx + 1 - del.length
  have hdel_pos : 0 < del.length := List.length_pos_iff.mpr he.del_ne
  have htake : (del ++ act).take (idx + 1) = del ++ act.take k_off := by
    rw [List.take_append, List.take_of_length_le (by omega)]
  have hdrop : (del ++ act).drop (idx + 1) = act.drop k_off := by
    rw [List.drop_append, List.drop_eq_nil_of_le (by omega), List.nil_append]
  set act' := act.take k_off ++ nid :: act.drop k_off
  have hchain_eq : (del ++ act).take (idx + 1) ++ nid :: (del ++ act).drop (idx + 1) =
      del ++ act' := by rw [htake, hdrop, List.append_assoc]
  rw [hchain_eq] at hnew_chain
  have hact_split : act = act.take k_off ++ act.drop k_off := (List.take_append_drop k_off act).symm
  have hmem_act' : ∀ u, u ∈ act' ↔ u = nid ∨ u ∈ act := fun u => by
    simp only [act', List.mem_append, List.mem_cons]
    constructor
    · rintro (h | rfl | h)
      · exact Or.inr (List.mem_of_mem_take h)
      · exact Or.inl rfl
      · exact Or.inr (List.mem_of_mem_drop h)
    · rintro (rfl | h)
      · exact Or.inr (Or.inl rfl)
      · rw [hact_split, List.mem_append] at h
        exact h.elim Or.inl (fun h2 => Or.inr (Or.inr h2))
  have hs'_key : ∀ u, (s'.nodes u).key = (s.nodes u).key := fun u => by
    simp [s']
  have hact'_sorted : act'.Pairwise fun u v =>
      ∃ ku kv, (s'.nodes u).key = some ku ∧ (s'.nodes v).key = some kv ∧ before ku kv e := by
    have hbase : (act.take k_off ++ act.drop k_off).Pairwise fun u v =>
        ∃ ku kv, (s.nodes u).key = some ku ∧ (s.nodes v).key = some kv ∧ before ku kv e :=
      hact_split ▸ he.act_sorted
    rw [List.pairwise_append] at hbase
    obtain ⟨hp_take, hp_drop, hp_cross⟩ := hbase
    have hlt_left : ∀ u ∈ act.take k_off, ∃ ku, (s.nodes u).key = some ku ∧ before ku k e := by
      intro u hu
      have hk_pos : 0 < k_off := by
        by_contra hk0
        have : k_off = 0 := by omega
        simp [this] at hu
      have hidx_len : idx < del.length + act.length := by rwa [List.length_append] at hidx_lt
      have hpred_in_act : pred = act[k_off - 1]'(by omega) := by
        have hget : (del ++ act)[idx]'hidx_lt = act[idx - del.length]'(by omega) :=
          List.getElem_append_right (by omega : del.length ≤ idx)
        rw [hidx_eq] at hget
        have : idx - del.length = k_off - 1 := by omega
        simpa [this] using hget
      have hpred_not_del : pred ∉ s.logDeleted e := by
        intro hld
        have hmem_del := (he.del_eq pred hpred_mem).mp hld
        exact (List.nodup_append.mp he.chain.2.1).2.2 pred hmem_del pred
          (hpred_in_act ▸ List.getElem_mem _) rfl
      obtain ⟨kp, hkp, hbp⟩ := hvp.2.resolve_left hpred_not_del
      obtain ⟨j, hj_lt, hj_eq⟩ := List.getElem_of_mem hu
      have hj_lt_k : j < k_off := by have := List.length_take_le k_off act; omega
      have hu_eq : u = act[j]'(by omega) := by rw [← hj_eq]; simp
      rcases Nat.eq_or_lt_of_le (Nat.le_pred_of_lt hj_lt_k) with hjeq | hjlt
      · have : u = pred := by rw [hu_eq, hpred_in_act]; congr 1
        subst this; exact ⟨kp, hkp, hbp⟩
      · have hpair := List.pairwise_iff_getElem.mp he.act_sorted j (k_off - 1) (by omega) (by omega)
          hjlt
        rw [← hu_eq, ← hpred_in_act] at hpair
        obtain ⟨ku, kp', hku, hkp', hbu⟩ := hpair
        rw [hkp] at hkp'; injection hkp' with hkeq; subst hkeq
        exact ⟨ku, hku, before_trans hbu hbp⟩
    have hlt_right : ∀ v ∈ act.drop k_off, ∃ kv, (s.nodes v).key = some kv ∧ before k kv e := by
      intro v hv
      cases hdr : act.drop k_off with
      | nil => rw [hdr] at hv; nomatch hv
      | cons c cs =>
        have hcurr_c : curr = some c := by
          rw [hcurr_eq, List.getElem?_append_right (by omega : del.length ≤ idx + 1)]
          have h2 : (act.drop k_off)[0]? = act[k_off]? := by simp
          rw [← h2, hdr]; rfl
        rw [hcurr_c] at hafter
        obtain ⟨kc, hkc, hbc⟩ := hafter
        rw [hdr, List.mem_cons] at hv
        rcases hv with rfl | hv_cs
        · exact ⟨kc, hkc, hbc⟩
        · rw [hdr] at hp_drop
          obtain ⟨kc', kv, hkc', hkv, hbv⟩ := (List.pairwise_cons.mp hp_drop).1 v hv_cs
          rw [hkc] at hkc'; injection hkc' with hkeq; subst hkeq
          exact ⟨kv, hkv, before_trans hbc hbv⟩
    rw [List.pairwise_append]
    refine ⟨hp_take.imp fun ⟨ku, kv, h1, h2, hb⟩ => ⟨ku, kv, by rw [hs'_key]; exact h1,
      by rw [hs'_key]; exact h2, hb⟩, ?_, ?_⟩
    · rw [List.pairwise_cons]
      refine ⟨fun v hv => ?_, hp_drop.imp fun ⟨ku, kv, h1, h2, hb⟩ =>
        ⟨ku, kv, by rw [hs'_key]; exact h1, by rw [hs'_key]; exact h2, hb⟩⟩
      obtain ⟨kv, hkv, hbv⟩ := hlt_right v hv
      exact ⟨k, kv, by rw [hs'_key]; exact hnid_key, by rw [hs'_key]; exact hkv, hbv⟩
    · intro u hu v hv
      rcases List.mem_cons.mp hv with rfl | hv'
      · obtain ⟨ku, hku, hbu⟩ := hlt_left u hu
        exact ⟨ku, k, by rw [hs'_key]; exact hku, by rw [hs'_key]; exact hnid_key, hbu⟩
      · obtain ⟨ku, kv, h1, h2, hb⟩ := hp_cross u hu v hv'
        exact ⟨ku, kv, by rw [hs'_key]; exact h1, by rw [hs'_key]; exact h2, hb⟩
  have hpost_same : ∀ q nxt, s'.threads q = .exWriteLast e nxt ↔
      s.threads q = .exWriteLast e nxt := fun q nxt => by
    by_cases hqp : q = p
    · subst hqp; simp only [s', Function.update_self, hph]; cases e <;> simp
    · simp [s', Function.update_of_ne hqp]
  have hrn_same : ∀ q last, s'.threads q = .exReadNext e last ↔
      s.threads q = .exReadNext e last := fun q last => by
    by_cases hqp : q = p
    · subst hqp; simp only [s', Function.update_self, hph]; cases e <;> simp
    · simp [s', Function.update_of_ne hqp]
  have hm_same : ∀ q last, s'.threads q = .exMark e last ↔
      s.threads q = .exMark e last := fun q last => by
    by_cases hqp : q = p
    · subst hqp; simp only [s', Function.update_self, hph]; cases e <;> simp
    · simp [s', Function.update_of_ne hqp]
  have hr_same : ∀ q nxt, s'.threads q = .exReserve e nxt ↔
      s.threads q = .exReserve e nxt := fun q nxt => by
    by_cases hqp : q = p
    · subst hqp; simp only [s', Function.update_self, hph]; cases e <;> simp
    · simp [s', Function.update_of_ne hqp]
  refine ⟨del, act', {
    del_ne := he.del_ne
    chain := hnew_chain
    chain_nodes := fun u hu => by
      simp only [s', Function.update_self, Finset.mem_insert]
      rcases List.mem_append.mp hu with hd | ha
      · exact (he.chain_nodes u (List.mem_append_left _ hd)).elim
          Or.inl (fun hi => Or.inr (Or.inr hi))
      · exact ((hmem_act' u).mp ha).elim (fun h => Or.inr (Or.inl h))
          (fun hi => Or.inr (Or.inr (he.act_real u hi)))
    del_eq := fun u hu => by
      rcases List.mem_append.mp hu with hd | ha
      · exact he.del_eq u (List.mem_append_left _ hd)
      · rcases (hmem_act' u).mp ha with hu_eq | hi
        · rw [hu_eq]
          exact ⟨fun hld => (hinv.logDel_subset e nid hld).elim
            (fun h0 => absurd h0 hnid_ne0) (fun hi' => absurd hi' hnid_notins),
            fun hmd => absurd (List.mem_append_left _ hmd) hnid_not_mem⟩
        · exact he.del_eq u (List.mem_append_right _ hi)
    act_sorted := hact'_sorted
    act_real := fun u hu => by
      simp only [s', Function.update_self, Finset.mem_insert]
      exact ((hmem_act' u).mp hu).elim Or.inl (fun hi => Or.inr (he.act_real u hi))
    del_internal_marked := fun i hi => by
      have hne_p : del[i] ≠ pred := fun heq => by
        have hmk := he.del_internal_marked i hi; rw [heq, hcas] at hmk; cases hmk
      simp only [s', updateNodeNext_of_ne _ hne_p]
      exact he.del_internal_marked i hi
    del_last_unmarked := by
      by_cases hlp : del.getLast he.del_ne = pred
      · rw [hlp]; simp [s']
      · simp [s', updateNodeNext_of_ne _ hlp, he.del_last_unmarked]
    act_unmarked := fun u hu => by
      rcases (hmem_act' u).mp hu with hu_eq | hi
      · rw [hu_eq]
        have hne_pn : nid ≠ pred := fun h => hnid_not_mem (h ▸ hpred_mem)
        simp [s', updateNodeNext_of_ne _ hne_pn, hnid_next]
      · by_cases hup : u = pred
        · rw [hup]; simp [s']
        · simp [s', updateNodeNext_of_ne _ hup, he.act_unmarked u hi]
    unreached_marked := fun u hu hnot => by
      simp only [s', Function.update_self, Finset.mem_insert] at hu
      have hne_nid : u ≠ nid := fun h =>
        hnot (List.mem_append_right _ ((hmem_act' u).mpr (Or.inl h)))
      have hu_old : u = 0 ∨ u ∈ s.inserted e := by
        rcases hu with h0 | hu_eq | hi
        · exact Or.inl h0
        · exact absurd hu_eq hne_nid
        · exact Or.inr hi
      have hnot_old : u ∉ del ++ act := fun hm =>
        (List.mem_append.mp hm).elim (fun hd => hnot (List.mem_append_left _ hd))
          (fun ha => hnot (List.mem_append_right _ ((hmem_act' u).mpr (Or.inr ha))))
      have hne_p : u ≠ pred := fun h => hnot_old (h ▸ hpred_mem)
      simp only [s', updateNodeNext_of_ne _ hne_p]
      exact he.unreached_marked u hu_old hnot_old
    lastDel_postMark := fun q nxt hq => by
      obtain ⟨init, l2, hd, hld, hr⟩ := he.lastDel_postMark q nxt ((hpost_same q nxt).mp hq)
      exact ⟨init, l2, hd, hld, by simp [s', Function.update_self, hr]⟩
    lastDel_normal := fun hno =>
      he.lastDel_normal fun q nxt hq => hno q nxt ((hpost_same q nxt).mpr hq)
    exReadNext_var := fun q last hq => he.exReadNext_var q last ((hrn_same q last).mp hq)
    exMark_var := fun q last hq =>
      ⟨(he.exMark_var q last ((hm_same q last).mp hq)).1, by simp [act']⟩
    exReserve_var := fun q nxt hq =>
      ⟨(he.exReserve_var q nxt ((hr_same q nxt).mp hq)).1,
        by simp [s', Function.update_self, (he.exReserve_var q nxt ((hr_same q nxt).mp hq)).2]⟩ }⟩

/-- Core preservation of `EndListInv s e` under `L:mark` (FAO) logically deleting the head of
`act`. -/
theorem endListInv_exMark {P Key : Type u} [DecidableEq P] [LinearOrder Key]
    {s : ListState P Key} (hinv : ListStateInv s) {p : P} {e : End} {last nxt : ℕ}
    (hph : s.threads p = .exMark e last)
    (hptr : ((s.nodes last).next e).1 = some nxt) :
    EndListInv
      { s with
        nodes := updateNodeNext s.nodes last e (some nxt, true)
        logDeleted := Function.update s.logDeleted e (insert nxt (s.logDeleted e))
        threads := Function.update s.threads p (.exWriteLast e nxt) } e := by
  let s' : ListState P Key :=
    { s with
      nodes := updateNodeNext s.nodes last e (some nxt, true)
      logDeleted := Function.update s.logDeleted e (insert nxt (s.logDeleted e))
      threads := Function.update s.threads p (.exWriteLast e nxt) }
  change EndListInv s' e
  obtain ⟨del, act, he⟩ := hinv.endInv e
  obtain ⟨hlast_eq, hact_ne⟩ := he.exMark_var p last hph
  have hno_post : ∀ q nxt', s.threads q ≠ .exWriteLast e nxt' := fun q nxt' hq => by
    have hqp : p = q := hinv.dual_ex e p q (by rw [hph]; rfl) (by rw [hq]; rfl)
    subst hqp; rw [hph] at hq; nomatch hq
  have hlast_del : last = del.getLast he.del_ne := hlast_eq.trans (he.lastDel_normal hno_post)
  cases hact_eq : act with
  | nil => exact absurd hact_eq hact_ne
  | cons a act' =>
    have hlast_idx : del.length - 1 + 1 < (del ++ act).length := by
      rw [hact_eq, List.length_append, List.length_cons]
      have := List.length_pos_iff.mpr he.del_ne; omega
    have hnext_a : ((s.nodes last).next e).1 = some a := by
      have h1 := he.chain.2.2.2.1 (del.length - 1) hlast_idx
      have hlhs : (del ++ act)[del.length - 1]'(Nat.lt_of_succ_lt hlast_idx) = last := by
        have hpos := List.length_pos_iff.mpr he.del_ne
        rw [List.getElem_append_left (by omega : del.length - 1 < del.length),
          ← List.getLast_eq_getElem he.del_ne, ← hlast_del]
      have hrhs : (del ++ act)[del.length - 1 + 1]'hlast_idx = a := by
        have hpos := List.length_pos_iff.mpr he.del_ne
        have : del.length - 1 + 1 = del.length := by omega
        simp only [this, hact_eq, List.getElem_append_right (le_refl _), Nat.sub_self,
          List.getElem_cons_zero]
      rw [hlhs, hrhs] at h1; exact h1
    have ha_eq : a = nxt := Option.some.inj (hnext_a.symm.trans hptr)
    rw [ha_eq] at hact_eq
    set del' := del ++ [nxt]
    have hlist_eq : del' ++ act' = del ++ act := by rw [hact_eq]; simp [del', List.append_assoc]
    have hs'_fst : ∀ u, ((s'.nodes u).next e).1 = ((s.nodes u).next e).1 := fun u => by
      by_cases hul : u = last
      · subst hul; simp [s', hptr]
      · simp [s', updateNodeNext_of_ne _ hul]
    have hs'_key : ∀ u, (s'.nodes u).key = (s.nodes u).key := fun u => by
      simp [s']
    have hact_sorted' : act'.Pairwise fun u v =>
        ∃ ku kv, (s'.nodes u).key = some ku ∧ (s'.nodes v).key = some kv ∧ before ku kv e := by
      have hpw := he.act_sorted; rw [hact_eq, List.pairwise_cons] at hpw
      exact hpw.2.imp fun ⟨ku, kv, h1, h2, hb⟩ =>
        ⟨ku, kv, by rw [hs'_key]; exact h1, by rw [hs'_key]; exact h2, hb⟩
    have hne_last_nxt : nxt ≠ last := by
      intro heq
      exact (List.nodup_append.mp he.chain.2.1).2.2 last
        (hlast_del ▸ List.getLast_mem he.del_ne) nxt (hact_eq ▸ List.mem_cons_self) heq.symm
    have hdel'_ne : del' ≠ [] := List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _)
    refine ⟨del', act', {
      del_ne := hdel'_ne
      chain := hlist_eq.symm ▸ isListChain_update_unreached he.chain rfl (fun u _ => hs'_fst u)
      chain_nodes := fun u hu => he.chain_nodes u (hlist_eq ▸ hu)
      del_eq := fun u hu => by
        simp only [s', Function.update_self, Finset.mem_insert, del', List.mem_append,
          List.mem_singleton]
        rw [he.del_eq u (hlist_eq ▸ hu)]; tauto
      act_sorted := hact_sorted'
      act_real := fun u hu => he.act_real u (hact_eq ▸ List.mem_cons_of_mem _ hu)
      del_internal_marked := fun i hi => by
        have hlen : del'.length = del.length + 1 := by simp [del']
        by_cases hlt : i + 1 < del.length
        · have hget : del'[i]'(by omega) = del[i]'(by omega) :=
            List.getElem_append_left (by omega)
          rw [hget]
          by_cases hEq : del[i]'(by omega) = last
          · rw [hEq]; simp [s']
          · simp [s', updateNodeNext_of_ne _ hEq, he.del_internal_marked i hlt]
        · have hi_eq : i = del.length - 1 := by
            have := List.length_pos_iff.mpr he.del_ne; omega
          have hget : del'[i]'(by omega) = last := by
            have hi_lt : i < del.length := by have := List.length_pos_iff.mpr he.del_ne; omega
            rw [List.getElem_append_left hi_lt, hlast_del, List.getLast_eq_getElem he.del_ne]
            congr 1
          rw [hget]; simp [s']
      del_last_unmarked := by
        have hgl : del'.getLast hdel'_ne = nxt := List.getLast_append_singleton del
        rw [hgl]; simp only [s', updateNodeNext_of_ne _ hne_last_nxt]
        exact he.act_unmarked nxt (hact_eq ▸ List.mem_cons_self)
      act_unmarked := fun u hu => by
        have hne_u : u ≠ last := fun heq =>
          (List.nodup_append.mp he.chain.2.1).2.2 last (hlast_del ▸ List.getLast_mem he.del_ne) u
            (hact_eq ▸ List.mem_cons_of_mem _ hu) heq.symm
        simp only [s', updateNodeNext_of_ne _ hne_u]
        exact he.act_unmarked u (hact_eq ▸ List.mem_cons_of_mem _ hu)
      unreached_marked := fun u hu hnot => by
        have hnot' : u ∉ del ++ act := hlist_eq ▸ hnot
        have hne_u : u ≠ last := fun heq =>
          hnot' (List.mem_append_left _ (heq ▸ hlast_del ▸ List.getLast_mem he.del_ne))
        simp only [s', updateNodeNext_of_ne _ hne_u]
        exact he.unreached_marked u hu hnot'
      lastDel_postMark := fun q nxt' hq => by
        have hqp : q = p := by
          by_contra hne
          simp only [s', Function.update_of_ne hne] at hq
          exact hno_post q nxt' hq
        subst hqp
        simp only [s', Function.update_self, ListPhase.exWriteLast.injEq, true_and] at hq
        subst hq
        refine ⟨del.dropLast, last, ?_, hlast_eq.symm,
          he.act_real nxt (hact_eq ▸ List.mem_cons_self)⟩
        have hd := (List.dropLast_append_getLast he.del_ne).symm
        rw [← hlast_del] at hd
        change del ++ [nxt] = del.dropLast ++ [last, nxt]
        conv_lhs => rw [hd]
        simp [List.append_assoc]
      lastDel_normal := fun hno => absurd (by simp [s', Function.update_self]) (hno p nxt)
      exReadNext_var := fun q l hq => by
        by_cases hqp : q = p
        · subst hqp; simp [s', Function.update_self] at hq
        · simp only [s', Function.update_of_ne hqp] at hq
          exact absurd (hinv.dual_ex e p q (by rw [hph]; rfl) (by rw [hq]; rfl)).symm hqp
      exMark_var := fun q l hq => by
        by_cases hqp : q = p
        · subst hqp; simp [s', Function.update_self] at hq
        · simp only [s', Function.update_of_ne hqp] at hq
          exact absurd (hinv.dual_ex e p q (by rw [hph]; rfl) (by rw [hq]; rfl)).symm hqp
      exReserve_var := fun q l hq => by
        by_cases hqp : q = p
        · subst hqp; simp [s', Function.update_self] at hq
        · simp only [s', Function.update_of_ne hqp] at hq
          exact absurd (hinv.dual_ex e p q (by rw [hph]; rfl) (by rw [hq]; rfl)).symm hqp }⟩

theorem dual_ex_update_nonex {P Key : Type u} [DecidableEq P]
    {th : P → ListPhase Key} (hdual : ∀ e q₁ q₂, (th q₁).isActiveExtract e →
      (th q₂).isActiveExtract e → q₁ = q₂)
    (p : P) (newPh : ListPhase Key) (hno : ∀ e, ¬ newPh.isActiveExtract e) :
    ∀ e q₁ q₂, (Function.update th p newPh q₁).isActiveExtract e →
      (Function.update th p newPh q₂).isActiveExtract e → q₁ = q₂ := by
  intro e q₁ q₂ h1 h2
  have h1p : q₁ ≠ p := fun h => by subst h; simp only [Function.update_self] at h1; exact hno e h1
  have h2p : q₂ ≠ p := fun h => by subst h; simp only [Function.update_self] at h2; exact hno e h2
  simp only [Function.update_of_ne h1p] at h1; simp only [Function.update_of_ne h2p] at h2
  exact hdual e q₁ q₂ h1 h2

theorem dual_ex_update_same {P Key : Type u} [DecidableEq P]
    {th : P → ListPhase Key} (hdual : ∀ e q₁ q₂, (th q₁).isActiveExtract e →
      (th q₂).isActiveExtract e → q₁ = q₂)
    (p : P) (newPh : ListPhase Key)
    (hsame : ∀ e, newPh.isActiveExtract e ↔ (th p).isActiveExtract e) :
    ∀ e q₁ q₂, (Function.update th p newPh q₁).isActiveExtract e →
      (Function.update th p newPh q₂).isActiveExtract e → q₁ = q₂ := by
  intro e q₁ q₂ h1 h2
  have himp : ∀ q, (Function.update th p newPh q).isActiveExtract e → (th q).isActiveExtract e := by
    intro q hq
    by_cases hqp : q = p
    · subst hqp; simp only [Function.update_self] at hq; exact (hsame e).mp hq
    · simpa [Function.update_of_ne hqp] using hq
  exact hdual e q₁ q₂ (himp q₁ h1) (himp q₂ h2)

end Papers.arxiv_2508_13399
