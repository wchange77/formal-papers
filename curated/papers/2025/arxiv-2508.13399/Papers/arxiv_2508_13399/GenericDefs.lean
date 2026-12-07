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

public import Papers.arxiv_2508_13399.Spec
import CslibFrontier.Computability.Distributed.ConcurrentObjects.Linearizability.CallIndex

/-!
# Operational Model of Algorithm 1 (Dual-Consumer DEPQ from Two Priority Queues)

This module defines the fine-grained transition system and finite execution traces for Algorithm 1
(`generic-alg`) of `arXiv:2508.13399` (§3), which constructs a dual-consumer double-ended priority
queue from two single-consumer priority queues `MinPQ` and `MaxPQ`, supporting both the variant
without optional deletions (`withDelete = false`) and the variant with optional lines `mindel` /
`maxdel` (`withDelete = true`).

Setting `dualConsumer = true` enforces the dual-consumer precondition (at most one active
`ExtractMin` and at most one active `ExtractMax` at any configuration); setting
`dualConsumer = false` allows multiple concurrent `Extract` operations at the same end, enabling
the non-linearizability counterexample of §3.1 on the exact same operational semantics.

## Main definitions

* `Papers.arxiv_2508_13399.GenericPhase`: per-process program counter for Algorithm 1.
* `Papers.arxiv_2508_13399.GenericState`: global configuration (the two atomic priority queues
  `pq .min` and `pq .max`, `reserved` bits, item allocator, per-process phases, completed call
  counts, and observed external history).
* `Papers.arxiv_2508_13399.GenericAction`, `Papers.arxiv_2508_13399.GenericStep`: labeled
  step semantics of Algorithm 1 parameterized by `withDelete` and `dualConsumer`.
* `Papers.arxiv_2508_13399.GenericExec`: finite valid execution trace starting from `genericInit`.

## Main results

* Structural trace invariants on `GenericExec`: process history well-formedness, step-to-operation
  interval bounds, monotonic `completed` counters, unique item allocation and insertion,
  irreversible `reserved` bits, and dual-consumer serialization of same-end `Extract` operations.
-/

public section

namespace Papers.arxiv_2508_13399

open Cslib.Distributed.ConcurrentObjects

universe u

/-! ### Program Counter, Global Configuration, and Step Relation -/

/-- Fine-grained local execution phase of a process in Algorithm 1 (`generic-alg`). -/
inductive GenericPhase (Key : Type u) where
  /-- Process has no active DEPQ operation. -/
  | idle
  /-- Invoked `Insert(k)`: ready to allocate a fresh `item` with `key = k` and `reserved = 0`. -/
  | insAlloc (k : Key)
  /-- Allocated item `it`: ready to execute `MinPQ.Insert(it)` (line `minins`). -/
  | insMin (it : PQItem Key)
  /-- Inserted `it` into `MinPQ`: ready to execute `MaxPQ.Insert(it)` (line `maxins`). -/
  | insMax (it : PQItem Key)
  /-- Inside `Extract(e)` loop (`exmin-loop`/`exmax-loop`): ready for `PQ(e).ExtractMin`. -/
  | exLoop (e : End)
  /-- Extracted `it` from `PQ(e)`: ready for `TestAndSet(it.reserved)` (line `mints`/`maxts`). -/
  | exTAS (e : End) (it : PQItem Key)
  /-- Succeeded `TestAndSet(it.reserved)`: ready for optional `PQ(e.other).Delete(it)`. -/
  | exDel (e : End) (it : PQItem Key)
  /-- Operation has computed its response `resp` for `op` and is ready to return to `idle`. -/
  | returning (op : DEPQOp Key) (resp : DEPQResp Key)
  deriving @[expose] DecidableEq

namespace GenericPhase

variable {Key : Type u}

/-- The DEPQ operation currently being executed by a non-idle phase (`none` when `idle`). -/
@[expose]
def currentOp : GenericPhase Key → Option (DEPQOp Key)
  | .idle => none
  | .insAlloc k => some (.insert k)
  | .insMin it => some (.insert it.key)
  | .insMax it => some (.insert it.key)
  | .exLoop e => some (.extract e)
  | .exTAS e _ => some (.extract e)
  | .exDel e _ => some (.extract e)
  | .returning op _ => some op

/-- Whether this phase is an active `Extract` operation on end `e`. -/
@[expose]
def isActiveExtract (e : End) : GenericPhase Key → Prop
  | .exLoop e' => e' = e
  | .exTAS e' _ => e' = e
  | .exDel e' _ => e' = e
  | .returning (.extract e') _ => e' = e
  | _ => False

@[simp] theorem currentOp_idle : (GenericPhase.idle (Key := Key)).currentOp = none := rfl
@[simp] theorem currentOp_insAlloc (k : Key) : (GenericPhase.insAlloc k).currentOp =
  some (.insert k) := rfl
@[simp] theorem currentOp_insMin (it : PQItem Key) : (GenericPhase.insMin it).currentOp =
  some (.insert it.key) := rfl
@[simp] theorem currentOp_insMax (it : PQItem Key) : (GenericPhase.insMax it).currentOp =
  some (.insert it.key) := rfl
@[simp] theorem currentOp_exLoop (e : End) : (GenericPhase.exLoop (Key :=
  Key) e).currentOp = some (.extract e) := rfl
@[simp] theorem currentOp_exTAS (e : End) (it : PQItem Key) : (GenericPhase.exTAS e it).currentOp =
  some (.extract e) := rfl
@[simp] theorem currentOp_exDel (e : End) (it : PQItem Key) : (GenericPhase.exDel e it).currentOp =
  some (.extract e) := rfl
@[simp] theorem currentOp_returning (op : DEPQOp Key) (r : DEPQResp Key)
  : (GenericPhase.returning op r).currentOp = some op := rfl

@[simp] theorem isActiveExtract_idle (e : End) : ¬ (GenericPhase.idle (Key :=
  Key)).isActiveExtract e := id
@[simp] theorem isActiveExtract_insAlloc (e : End) (k : Key)
  : ¬ (GenericPhase.insAlloc k).isActiveExtract e := id
@[simp] theorem isActiveExtract_insMin (e : End) (it : PQItem Key)
  : ¬ (GenericPhase.insMin it).isActiveExtract e := id
@[simp] theorem isActiveExtract_insMax (e : End) (it : PQItem Key)
  : ¬ (GenericPhase.insMax it).isActiveExtract e := id
@[simp] theorem isActiveExtract_exLoop (e e' : End) : (GenericPhase.exLoop (Key :=
  Key) e').isActiveExtract e ↔ e' = e := Iff.rfl
@[simp] theorem isActiveExtract_exTAS (e e' : End) (it : PQItem Key)
  : (GenericPhase.exTAS e' it).isActiveExtract e ↔ e' = e := Iff.rfl
@[simp] theorem isActiveExtract_exDel (e e' : End) (it : PQItem Key)
  : (GenericPhase.exDel e' it).isActiveExtract e ↔ e' = e := Iff.rfl
@[simp] theorem isActiveExtract_returning_insert (e : End) (k : Key) (r : DEPQResp Key)
  : ¬ (GenericPhase.returning (.insert k) r).isActiveExtract e := id
@[simp] theorem isActiveExtract_returning_extract (e e' : End) (r : DEPQResp Key)
  : (GenericPhase.returning (.extract e') r).isActiveExtract e ↔ e' = e := Iff.rfl

theorem currentOp_eq_none_iff {ph : GenericPhase Key} :
    ph.currentOp = none ↔ ph = .idle := by
  cases ph <;> simp [currentOp]

theorem isActiveExtract_iff_currentOp {ph : GenericPhase Key} {e : End} :
    ph.isActiveExtract e ↔ ph.currentOp = some (.extract e) := by
  cases ph with
  | returning op _ => cases op <;> simp [isActiveExtract, currentOp]
  | _ => simp [isActiveExtract, currentOp]

end GenericPhase

/-- Global configuration of Algorithm 1 (`generic-alg`) over processes `P` and keys `Key`. -/
structure GenericState (P Key : Type u) where
  /-- Current contents of `MinPQ` (`pq .min`) and `MaxPQ` (`pq .max`). -/
  pq : End → Finset (PQItem Key)
  /-- Shared `reserved` bit for each allocated item identifier (`false` initially). -/
  reserved : ℕ → Bool
  /-- Next fresh item identifier to allocate. -/
  nextId : ℕ
  /-- Per-process execution phase. -/
  threads : P → GenericPhase Key
  /-- Number of DEPQ operations completed so far by each process. -/
  completed : P → ℕ
  /-- Observed external concurrent invocation/response history on the DEPQ (`Obj = Unit`). -/
  history : History P (fun _ : Unit => DEPQOp Key) (fun _ : Unit => DEPQResp Key)

/-- Initial empty configuration of Algorithm 1. -/
@[expose]
def genericInit (P Key : Type u) : GenericState P Key where
  pq := fun _ => ∅
  reserved := fun _ => false
  nextId := 0
  threads := fun _ => .idle
  completed := fun _ => 0
  history := []

@[simp] theorem genericInit_pq (P Key : Type u) (e : End) : (genericInit P Key).pq e = ∅ := rfl
@[simp] theorem genericInit_reserved (P Key : Type u) (id : ℕ) : (genericInit P Key).reserved id =
  false := rfl
@[simp] theorem genericInit_nextId (P Key : Type u) : (genericInit P Key).nextId = 0 := rfl
@[simp] theorem genericInit_threads (P Key : Type u) (p : P) : (genericInit P Key).threads p =
  .idle := rfl
@[simp] theorem genericInit_completed (P Key : Type u) (p : P) : (genericInit P Key).completed p =
  0 := rfl
@[simp] theorem genericInit_history (P Key : Type u) : (genericInit P Key).history = [] := rfl

/-- Labeled single step of Algorithm 1 (`generic-alg`). -/
inductive GenericAction (P Key : Type u) where
  /-- Idle process `p` invokes `op`. -/
  | invoke (p : P) (op : DEPQOp Key)
  /-- `Insert` allocates fresh item `⟨id, k⟩` with `reserved = false`. -/
  | insAlloc (p : P) (k : Key) (id : ℕ)
  /-- `Insert` executes `PQ(e).Insert(it)` (`minins` for `.min`, `maxins` for `.max`). -/
  | insPQ (p : P) (e : End) (it : PQItem Key)
  /-- `Extract(e)` executes `PQ(e).ExtractMin` observing an empty queue (`minnil`/`maxnil`). -/
  | exPQEmpty (p : P) (e : End)
  /-- `Extract(e)` executes `PQ(e).ExtractMin` removing extremal item `it` (`minex`/`maxex`). -/
  | exPQSome (p : P) (e : End) (it : PQItem Key)
  /-- `Extract(e)` executes `TestAndSet(it.reserved)` returning `0` (success). -/
  | exTASSucc (p : P) (e : End) (it : PQItem Key)
  /-- `Extract(e)` executes `TestAndSet(it.reserved)` returning `1` (failure, retries loop). -/
  | exTASFail (p : P) (e : End) (it : PQItem Key)
  /-- `Extract(e)` executes optional `PQ(e.other).Delete(it)` (`mindel`/`maxdel`). -/
  | exDelete (p : P) (e : End) (it : PQItem Key)
  /-- Returning process `p` emits `.resp p () resp` and returns to `idle`. -/
  | ret (p : P) (resp : DEPQResp Key)
  deriving @[expose] DecidableEq

namespace GenericAction

variable {P Key : Type u}

/-- Process performing the action. -/
@[expose]
def proc : GenericAction P Key → P
  | .invoke p _ => p
  | .insAlloc p _ _ => p
  | .insPQ p _ _ => p
  | .exPQEmpty p _ => p
  | .exPQSome p _ _ => p
  | .exTASSucc p _ _ => p
  | .exTASFail p _ _ => p
  | .exDelete p _ _ => p
  | .ret p _ => p

@[simp] theorem proc_invoke (p : P) (op : DEPQOp Key) : (GenericAction.invoke p op).proc = p := rfl
@[simp] theorem proc_insAlloc (p : P) (k : Key) (id : ℕ) : (GenericAction.insAlloc p k id).proc =
  p := rfl
@[simp] theorem proc_insPQ (p : P) (e : End) (it : PQItem Key) : (GenericAction.insPQ p e it).proc =
  p := rfl
@[simp] theorem proc_exPQEmpty (p : P) (e : End) : (GenericAction.exPQEmpty (Key :=
  Key) p e).proc = p := rfl
@[simp] theorem proc_exPQSome (p : P) (e : End) (it : PQItem Key)
  : (GenericAction.exPQSome p e it).proc = p := rfl
@[simp] theorem proc_exTASSucc (p : P) (e : End) (it : PQItem Key)
  : (GenericAction.exTASSucc p e it).proc = p := rfl
@[simp] theorem proc_exTASFail (p : P) (e : End) (it : PQItem Key)
  : (GenericAction.exTASFail p e it).proc = p := rfl
@[simp] theorem proc_exDelete (p : P) (e : End) (it : PQItem Key)
  : (GenericAction.exDelete p e it).proc = p := rfl
@[simp] theorem proc_ret (p : P) (r : DEPQResp Key) : (GenericAction.ret p r).proc = p := rfl

end GenericAction

/-- Single-step operational semantics of Algorithm 1 (`generic-alg`).
* `withDelete = true` includes optional lines `mindel`/`maxdel`; `withDelete = false` omits them.
* `dualConsumer = true` enforces that at most one `Extract(e)` is active per end `e`. -/
inductive GenericStep {P Key : Type u} [DecidableEq P] [LinearOrder Key]
    (withDelete dualConsumer : Bool) :
    GenericState P Key → GenericAction P Key → GenericState P Key → Prop
  | invokeInsert (s : GenericState P Key) (p : P) (k : Key)
      (hidle : s.threads p = .idle) :
      GenericStep withDelete dualConsumer s (.invoke p (.insert k))
        { s with
          threads := Function.update s.threads p (.insAlloc k)
          history := s.history ++ [.inv p () (.insert k)] }
  | invokeExtract (s : GenericState P Key) (p : P) (e : End)
      (hidle : s.threads p = .idle)
      (hdual : dualConsumer = true → ∀ q, ¬ (s.threads q).isActiveExtract e) :
      GenericStep withDelete dualConsumer s (.invoke p (.extract e))
        { s with
          threads := Function.update s.threads p (.exLoop e)
          history := s.history ++ [.inv p () (.extract e)] }
  | insAlloc (s : GenericState P Key) (p : P) (k : Key)
      (hph : s.threads p = .insAlloc k) :
      GenericStep withDelete dualConsumer s (.insAlloc p k s.nextId)
        { s with
          nextId := s.nextId + 1
          threads := Function.update s.threads p (.insMin ⟨s.nextId, k⟩) }
  | insMin (s : GenericState P Key) (p : P) (it : PQItem Key)
      (hph : s.threads p = .insMin it) :
      GenericStep withDelete dualConsumer s (.insPQ p .min it)
        { s with
          pq := Function.update s.pq .min (insert it (s.pq .min))
          threads := Function.update s.threads p (.insMax it) }
  | insMax (s : GenericState P Key) (p : P) (it : PQItem Key)
      (hph : s.threads p = .insMax it) :
      GenericStep withDelete dualConsumer s (.insPQ p .max it)
        { s with
          pq := Function.update s.pq .max (insert it (s.pq .max))
          threads := Function.update s.threads p (.returning (.insert it.key) .insertAck) }
  | exPQEmpty (s : GenericState P Key) (p : P) (e : End)
      (hph : s.threads p = .exLoop e)
      (hempty : s.pq e = ∅) :
      GenericStep withDelete dualConsumer s (.exPQEmpty p e)
        { s with
          threads := Function.update s.threads p (.returning (.extract e) (.extractRet none)) }
  | exPQSome (s : GenericState P Key) (p : P) (e : End) (it : PQItem Key)
      (hph : s.threads p = .exLoop e)
      (hmem : it ∈ s.pq e)
      (hext : ∀ y ∈ s.pq e, beforeLe it.key y.key e) :
      GenericStep withDelete dualConsumer s (.exPQSome p e it)
        { s with
          pq := Function.update s.pq e ((s.pq e).erase it)
          threads := Function.update s.threads p (.exTAS e it) }
  | exTASSucc (s : GenericState P Key) (p : P) (e : End) (it : PQItem Key)
      (hph : s.threads p = .exTAS e it)
      (hunres : s.reserved it.id = false) :
      GenericStep withDelete dualConsumer s (.exTASSucc p e it)
        { s with
          reserved := Function.update s.reserved it.id true
          threads := Function.update s.threads p
            (if withDelete then .exDel e it
             else .returning (.extract e) (.extractRet (some it.key))) }
  | exTASFail (s : GenericState P Key) (p : P) (e : End) (it : PQItem Key)
      (hph : s.threads p = .exTAS e it)
      (hres : s.reserved it.id = true) :
      GenericStep withDelete dualConsumer s (.exTASFail p e it)
        { s with
          threads := Function.update s.threads p (.exLoop e) }
  | exDelete (s : GenericState P Key) (p : P) (e : End) (it : PQItem Key)
      (hph : s.threads p = .exDel e it) :
      GenericStep withDelete dualConsumer s (.exDelete p e it)
        { s with
          pq := Function.update s.pq e.other ((s.pq e.other).filter fun y => y.id ≠ it.id)
          threads := Function.update s.threads p
            (.returning (.extract e) (.extractRet (some it.key))) }
  | ret (s : GenericState P Key) (p : P) (op : DEPQOp Key) (resp : DEPQResp Key)
      (hph : s.threads p = .returning op resp) :
      GenericStep withDelete dualConsumer s (.ret p resp)
        { s with
          threads := Function.update s.threads p .idle
          completed := Function.update s.completed p (s.completed p + 1)
          history := s.history ++ [.resp p () resp] }

/-- A finite execution trace of Algorithm 1 starting from `genericInit P Key`. -/
structure GenericExec (P Key : Type u) [DecidableEq P] [LinearOrder Key]
    (withDelete dualConsumer : Bool) where
  /-- Number of steps in the execution. -/
  len : ℕ
  /-- Sequence of global configurations (`0` is initial, `len` is final). -/
  states : Fin (len + 1) → GenericState P Key
  /-- Sequence of labeled transitions. -/
  actions : Fin len → GenericAction P Key
  /-- Execution starts from `genericInit P Key`. -/
  init_eq : states ⟨0, Nat.zero_lt_succ len⟩ = genericInit P Key
  /-- Each step satisfies `GenericStep`. -/
  valid : ∀ t : Fin len,
    GenericStep withDelete dualConsumer
      (states ⟨t.1, Nat.lt_succ_of_lt t.2⟩) (actions t) (states ⟨t.1 + 1, Nat.succ_lt_succ t.2⟩)

namespace GenericExec

variable {P Key : Type u} [DecidableEq P] [LinearOrder Key] {wd dc : Bool}

/-- Configuration at step index `t ≤ exec.len`. -/
@[expose]
def stateAt (exec : GenericExec P Key wd dc) (t : ℕ) (ht : t ≤ exec.len := by omega) :
    GenericState P Key :=
  exec.states ⟨t, Nat.lt_succ_of_le ht⟩

/-- Final configuration reached by `exec`. -/
@[expose]
def finalState (exec : GenericExec P Key wd dc) : GenericState P Key :=
  exec.states ⟨exec.len, Nat.lt_succ_self exec.len⟩

theorem finalState_eq_states_last (exec : GenericExec P Key wd dc) :
    exec.finalState = exec.states ⟨exec.len, Nat.lt_succ_self exec.len⟩ := rfl

/-- Observed external history at the end of `exec`. -/
@[expose]
def history (exec : GenericExec P Key wd dc) :
    History P (fun _ : Unit => DEPQOp Key) (fun _ : Unit => DEPQResp Key) :=
  exec.finalState.history

theorem history_eq_states_last (exec : GenericExec P Key wd dc) :
    exec.history = (exec.states ⟨exec.len, Nat.lt_succ_self exec.len⟩).history := rfl

/-- Operation identifier `⟨proc, idx⟩` executing step `t`. -/
@[expose]
def stepOp (exec : GenericExec P Key wd dc) (t : Fin exec.len) : OpId P :=
  let p := (exec.actions t).proc
  ⟨p, (exec.states ⟨t.1, Nat.lt_succ_of_lt t.2⟩).completed p⟩

@[simp]
theorem stepOp_proc (exec : GenericExec P Key wd dc) (t : Fin exec.len) :
    (exec.stepOp t).proc = (exec.actions t).proc := rfl

@[simp]
theorem stepOp_idx (exec : GenericExec P Key wd dc) (t : Fin exec.len) :
    (exec.stepOp t).idx =
      (exec.states ⟨t.1, Nat.lt_succ_of_lt t.2⟩).completed (exec.actions t).proc := rfl

theorem stepOp_eq_mk (exec : GenericExec P Key wd dc) (t : Fin exec.len) :
    exec.stepOp t = ⟨(exec.actions t).proc,
      (exec.states ⟨t.1, Nat.lt_succ_of_lt t.2⟩).completed (exec.actions t).proc⟩ := rfl

/-- Helper to prove a state invariant at all configurations of `exec` by induction on `t`. -/
theorem state_induction (exec : GenericExec P Key wd dc)
    {I : GenericState P Key → Prop}
    (h0 : I (genericInit P Key))
    (hstep : ∀ t : Fin exec.len,
      I (exec.states ⟨t.1, Nat.lt_succ_of_lt t.2⟩) →
      GenericStep wd dc (exec.states ⟨t.1, Nat.lt_succ_of_lt t.2⟩) (exec.actions t)
        (exec.states ⟨t.1 + 1, Nat.succ_lt_succ t.2⟩) →
      I (exec.states ⟨t.1 + 1, Nat.succ_lt_succ t.2⟩)) :
    ∀ t : Fin (exec.len + 1), I (exec.states t) := by
  rintro ⟨t, ht⟩
  induction t with
  | zero => rw [exec.init_eq]; exact h0
  | succ k ih =>
    have hk : k < exec.len := Nat.lt_of_succ_lt_succ ht
    exact hstep ⟨k, hk⟩ (ih (Nat.lt_succ_of_lt hk)) (exec.valid ⟨k, hk⟩)

/-! ### Basic Monotonicity and Frame Lemmas for `GenericStep` -/

theorem completed_step_le {s s' : GenericState P Key} {a : GenericAction P Key}
    (h : GenericStep wd dc s a s') (p : P) : s.completed p ≤ s'.completed p := by
  cases h with
  | ret q _ _ _ =>
    by_cases hpq : p = q
    · subst hpq; simp [Function.update_self]
    · simp [Function.update_of_ne hpq]
  | _ => exact le_refl _

private theorem state_nat_mono (exec : GenericExec P Key wd dc)
    (f : GenericState P Key → ℕ)
    (hstep : ∀ t : Fin exec.len,
      f (exec.states ⟨t.1, Nat.lt_succ_of_lt t.2⟩) ≤
        f (exec.states ⟨t.1 + 1, Nat.succ_lt_succ t.2⟩))
    {t₁ t₂ : Fin (exec.len + 1)} (hle : t₁.1 ≤ t₂.1) :
    f (exec.states t₁) ≤ f (exec.states t₂) := by
  rcases t₁ with ⟨i, hi⟩
  rcases t₂ with ⟨j, hj⟩
  dsimp only at hle ⊢
  induction j with
  | zero =>
    have : i = 0 := by omega
    subst this; exact le_refl _
  | succ k ih =>
    rcases Nat.eq_or_lt_of_le hle with rfl | hlt
    · exact le_refl _
    · have hk : k < exec.len := Nat.lt_of_succ_lt_succ hj
      exact le_trans (ih (Nat.lt_succ_of_lt hk) (Nat.le_of_lt_succ hlt)) (hstep ⟨k, hk⟩)

theorem completed_mono (exec : GenericExec P Key wd dc) (p : P)
    {t₁ t₂ : Fin (exec.len + 1)} (hle : t₁.1 ≤ t₂.1) :
    (exec.states t₁).completed p ≤ (exec.states t₂).completed p :=
  exec.state_nat_mono (fun s => s.completed p) (fun t => completed_step_le (exec.valid t) p) hle

theorem nextId_step_le {s s' : GenericState P Key} {a : GenericAction P Key}
    (h : GenericStep wd dc s a s') : s.nextId ≤ s'.nextId := by
  cases h <;> simp

theorem nextId_mono (exec : GenericExec P Key wd dc)
    {t₁ t₂ : Fin (exec.len + 1)} (hle : t₁.1 ≤ t₂.1) :
    (exec.states t₁).nextId ≤ (exec.states t₂).nextId :=
  exec.state_nat_mono (fun s => s.nextId) (fun t => nextId_step_le (exec.valid t)) hle

theorem reserved_step_mono {s s' : GenericState P Key} {a : GenericAction P Key}
    (h : GenericStep wd dc s a s') {id : ℕ} (hres : s.reserved id = true) :
    s'.reserved id = true := by
  cases h with
  | exTASSucc _ _ it _ _ =>
    by_cases hid : id = it.id
    · subst hid; simp [Function.update_self]
    · simp [Function.update_of_ne hid, hres]
  | _ => exact hres

theorem reserved_mono (exec : GenericExec P Key wd dc) {id : ℕ}
    {t₁ t₂ : Fin (exec.len + 1)} (hle : t₁.1 ≤ t₂.1)
    (hres : (exec.states t₁).reserved id = true) :
    (exec.states t₂).reserved id = true := by
  rcases t₁ with ⟨i, hi⟩
  rcases t₂ with ⟨j, hj⟩
  dsimp only at hle hres ⊢
  induction j with
  | zero =>
    have : i = 0 := by omega
    subst this; exact hres
  | succ k ih =>
    rcases Nat.eq_or_lt_of_le hle with rfl | hlt
    · exact hres
    · have hk : k < exec.len := Nat.lt_of_succ_lt_succ hj
      exact reserved_step_mono (exec.valid ⟨k, hk⟩)
        (ih (Nat.lt_succ_of_lt hk) (Nat.le_of_lt_succ hlt))

theorem history_step_prefix {s s' : GenericState P Key} {a : GenericAction P Key}
    (h : GenericStep wd dc s a s') : s.history <+: s'.history := by
  cases h <;> simp [List.prefix_append]

theorem history_len_mono (exec : GenericExec P Key wd dc)
    {t₁ t₂ : Fin (exec.len + 1)} (hle : t₁.1 ≤ t₂.1) :
    (exec.states t₁).history.length ≤ (exec.states t₂).history.length :=
  exec.state_nat_mono (fun s => s.history.length)
    (fun t => (history_step_prefix (exec.valid t)).length_le) hle

/-! ### Process-History Correspondence and Well-Formedness -/

/-- Process subhistory invariant: `s.history | p` consists of `s.completed p` completed `OpCall`s
plus a single trailing pending invocation iff `s.threads p` is non-idle. -/
def ProcHistInv (s : GenericState P Key) : Prop :=
  ∀ p : P, ∃ cs : List (OpCall P (fun _ : Unit => DEPQOp Key) (fun _ : Unit => DEPQResp Key)),
    cs.length = s.completed p ∧
    match (s.threads p).currentOp with
    | none => History.procSubhistory s.history p = cs.flatMap OpCall.toEvents
    | some op => History.procSubhistory s.history p = cs.flatMap OpCall.toEvents ++ [.inv p () op]

omit [LinearOrder Key] in
theorem procHistInv_init : ProcHistInv (genericInit P Key) := by
  intro p
  exact ⟨[], rfl, rfl⟩

theorem procHistInv_step {s s' : GenericState P Key} {a : GenericAction P Key}
    (h : GenericStep wd dc s a s') (hinv : ProcHistInv s) : ProcHistInv s' := by
  intro q
  obtain ⟨cs, hlen, hmatch⟩ := hinv q
  cases h with
  | invokeInsert p k hidle =>
    by_cases hqp : q = p
    · subst hqp
      rw [hidle] at hmatch
      dsimp only [GenericPhase.currentOp] at hmatch
      refine ⟨cs, hlen, ?_⟩
      simp only [Function.update_self, GenericPhase.currentOp, History.procSubhistory_append,
        History.procSubhistory_cons, Event.proc_inv, ↓reduceIte, History.procSubhistory_nil, hmatch]
    · refine ⟨cs, hlen, ?_⟩
      simp only [Function.update_of_ne hqp, History.procSubhistory_append,
        History.procSubhistory_cons, Event.proc_inv, Ne.symm hqp, ↓reduceIte,
        History.procSubhistory_nil, List.append_nil]
      exact hmatch
  | invokeExtract p e hidle _ =>
    by_cases hqp : q = p
    · subst hqp
      rw [hidle] at hmatch
      dsimp only [GenericPhase.currentOp] at hmatch
      refine ⟨cs, hlen, ?_⟩
      simp only [Function.update_self, GenericPhase.currentOp, History.procSubhistory_append,
        History.procSubhistory_cons, Event.proc_inv, ↓reduceIte, History.procSubhistory_nil, hmatch]
    · refine ⟨cs, hlen, ?_⟩
      simp only [Function.update_of_ne hqp, History.procSubhistory_append,
        History.procSubhistory_cons, Event.proc_inv, Ne.symm hqp, ↓reduceIte,
        History.procSubhistory_nil, List.append_nil]
      exact hmatch
  | insAlloc p k hph =>
    by_cases hqp : q = p
    · subst hqp; rw [hph] at hmatch
      exact ⟨cs, hlen, by simpa only [Function.update_self, GenericPhase.currentOp] using hmatch⟩
    · exact ⟨cs, hlen, by simpa only [Function.update_of_ne hqp] using hmatch⟩
  | insMin p it hph =>
    by_cases hqp : q = p
    · subst hqp; rw [hph] at hmatch
      exact ⟨cs, hlen, by simpa only [Function.update_self, GenericPhase.currentOp] using hmatch⟩
    · exact ⟨cs, hlen, by simpa only [Function.update_of_ne hqp] using hmatch⟩
  | insMax p it hph =>
    by_cases hqp : q = p
    · subst hqp; rw [hph] at hmatch
      exact ⟨cs, hlen, by simpa only [Function.update_self, GenericPhase.currentOp] using hmatch⟩
    · exact ⟨cs, hlen, by simpa only [Function.update_of_ne hqp] using hmatch⟩
  | exPQEmpty p e hph _ =>
    by_cases hqp : q = p
    · subst hqp; rw [hph] at hmatch
      exact ⟨cs, hlen, by simpa only [Function.update_self, GenericPhase.currentOp] using hmatch⟩
    · exact ⟨cs, hlen, by simpa only [Function.update_of_ne hqp] using hmatch⟩
  | exPQSome p e it hph _ _ =>
    by_cases hqp : q = p
    · subst hqp; rw [hph] at hmatch
      exact ⟨cs, hlen, by simpa only [Function.update_self, GenericPhase.currentOp] using hmatch⟩
    · exact ⟨cs, hlen, by simpa only [Function.update_of_ne hqp] using hmatch⟩
  | exTASSucc p e it hph _ =>
    by_cases hqp : q = p
    · subst hqp; rw [hph] at hmatch
      refine ⟨cs, hlen, ?_⟩
      cases wd <;> simpa only [Function.update_self, GenericPhase.currentOp, ↓reduceIte,
        Bool.false_eq_true] using hmatch
    · exact ⟨cs, hlen, by simpa only [Function.update_of_ne hqp] using hmatch⟩
  | exTASFail p e it hph _ =>
    by_cases hqp : q = p
    · subst hqp; rw [hph] at hmatch
      exact ⟨cs, hlen, by simpa only [Function.update_self, GenericPhase.currentOp] using hmatch⟩
    · exact ⟨cs, hlen, by simpa only [Function.update_of_ne hqp] using hmatch⟩
  | exDelete p e it hph =>
    by_cases hqp : q = p
    · subst hqp; rw [hph] at hmatch
      exact ⟨cs, hlen, by simpa only [Function.update_self, GenericPhase.currentOp] using hmatch⟩
    · exact ⟨cs, hlen, by simpa only [Function.update_of_ne hqp] using hmatch⟩
  | ret p op resp hph =>
    by_cases hqp : q = p
    · subst hqp
      rw [hph] at hmatch
      dsimp only [GenericPhase.currentOp] at hmatch
      refine ⟨cs ++ [⟨q, (), op, resp⟩], by simp [hlen], ?_⟩
      simp only [Function.update_self, GenericPhase.currentOp, History.procSubhistory_append,
        History.procSubhistory_cons, Event.proc_resp, ↓reduceIte, History.procSubhistory_nil,
        List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil, OpCall.toEvents]
      rw [hmatch, List.append_assoc, List.singleton_append]
    · refine ⟨cs, by simp [Function.update_of_ne hqp, hlen], ?_⟩
      simp only [Function.update_of_ne hqp, History.procSubhistory_append,
        History.procSubhistory_cons, Event.proc_resp, Ne.symm hqp, ↓reduceIte,
        History.procSubhistory_nil, List.append_nil]
      exact hmatch

theorem procHistInv (exec : GenericExec P Key wd dc) (t : Fin (exec.len + 1)) :
    ProcHistInv (exec.states t) :=
  exec.state_induction procHistInv_init (fun _ hi hs => procHistInv_step hs hi) t

omit [LinearOrder Key] in
theorem ProcHistInv.of_proc {s : GenericState P Key} (h : ProcHistInv s) (p : P) :
    ∃ cs : List (OpCall P (fun _ : Unit => DEPQOp Key) (fun _ : Unit => DEPQResp Key)),
      cs.length = s.completed p ∧
      match (s.threads p).currentOp with
      | none => History.procSubhistory s.history p = cs.flatMap OpCall.toEvents
      | some op =>
        History.procSubhistory s.history p = cs.flatMap OpCall.toEvents ++ [.inv p () op] :=
  h p

theorem wellFormed_history (exec : GenericExec P Key wd dc) (t : Fin (exec.len + 1)) :
    History.WellFormed (exec.states t).history := by
  intro p
  obtain ⟨cs, _, hmatch⟩ := exec.procHistInv t p
  cases hcur : (exec.states t).threads p |>.currentOp with
  | none =>
    rw [hcur] at hmatch
    rw [hmatch]
    exact History.isSequential_flatMap_toEvents cs
  | some op =>
    rw [hcur] at hmatch
    rw [hmatch]
    exact History.isSequential_flatMap_toEvents_append_inv cs p () op

/-! ### Dual-Consumer Mutual Exclusion Invariant -/

/-- At most one process has an active `Extract` on end `e` at any configuration when
`dualConsumer = true`. -/
def DualConsumerInv (s : GenericState P Key) : Prop :=
  ∀ (e : End) (p q : P),
    (s.threads p).isActiveExtract e → (s.threads q).isActiveExtract e → p = q

theorem dualConsumerInv_step {s s' : GenericState P Key} {a : GenericAction P Key}
    (h : GenericStep wd true s a s') (hinv : DualConsumerInv s) : DualConsumerInv s' := by
  have hrefl : ∀ {r : P} {ph : GenericPhase Key},
      (∀ e, ph.isActiveExtract e → (s.threads r).isActiveExtract e) →
      ∀ e p q, (Function.update s.threads r ph p).isActiveExtract e →
        (Function.update s.threads r ph q).isActiveExtract e → p = q := by
    intro r ph himp e p q hp hq
    apply hinv e p q
    · by_cases hpr : p = r
      · subst hpr; exact himp e (by simpa only [Function.update_self] using hp)
      · simpa only [Function.update_of_ne hpr] using hp
    · by_cases hqr : q = r
      · subst hqr; exact himp e (by simpa only [Function.update_self] using hq)
      · simpa only [Function.update_of_ne hqr] using hq
  cases h with
  | invokeExtract r e' _ hdual =>
    intro e p q hp hq
    dsimp only at hp hq
    by_cases hpr : p = r
    · subst hpr
      simp only [Function.update_self, GenericPhase.isActiveExtract] at hp
      subst hp
      by_cases hqr : q = p
      · exact hqr.symm
      · simp only [Function.update_of_ne hqr] at hq
        exact False.elim (hdual rfl q hq)
    · by_cases hqr : q = r
      · subst hqr
        simp only [Function.update_self, GenericPhase.isActiveExtract] at hq
        subst hq
        simp only [Function.update_of_ne hpr] at hp
        exact False.elim (hdual rfl p hp)
      · simp only [Function.update_of_ne hpr] at hp
        simp only [Function.update_of_ne hqr] at hq
        exact hinv e p q hp hq
  | invokeInsert _ _ _ => exact hrefl (fun _ h => False.elim h)
  | insAlloc _ _ _ => exact hrefl (fun _ h => False.elim h)
  | insMin _ _ _ => exact hrefl (fun _ h => False.elim h)
  | insMax _ _ _ => exact hrefl (fun _ h => False.elim h)
  | ret _ _ _ _ => exact hrefl (fun _ h => False.elim h)
  | exPQEmpty _ _ hph _ => exact hrefl (fun _ h => by rw [hph]; exact h)
  | exPQSome _ _ _ hph _ _ => exact hrefl (fun _ h => by rw [hph]; exact h)
  | exTASFail _ _ _ hph _ => exact hrefl (fun _ h => by rw [hph]; exact h)
  | exDelete _ _ _ hph => exact hrefl (fun _ h => by rw [hph]; exact h)
  | exTASSucc _ _ _ hph _ =>
    exact hrefl (fun _ h => by
      rw [hph]
      cases wd <;>
        simpa only [↓reduceIte, Bool.false_eq_true, GenericPhase.isActiveExtract] using h)

theorem dualConsumerInv (exec : GenericExec P Key wd true) (t : Fin (exec.len + 1)) :
    DualConsumerInv (exec.states t) :=
  exec.state_induction (fun _ _ _ h => False.elim h)
    (fun _ hi hs => dualConsumerInv_step hs hi) t

omit [DecidableEq P] [LinearOrder Key] in
theorem DualConsumerInv.proc_eq {s : GenericState P Key} (h : DualConsumerInv s)
    {e : End} {p q : P} (hp : (s.threads p).isActiveExtract e)
    (hq : (s.threads q).isActiveExtract e) : p = q :=
  h e p q hp hq

/-! ### Item Allocation Ownership and Bounded-ID Invariant -/

/-- Every item referenced in a queue or thread phase has `id < s.nextId`, unallocated IDs are
unreserved, and `insMin`/`insMax` phases hold strictly distinct item IDs not yet in `pq .min`
(for `insMin`) or `pq .max` (for `insMax`), and distinct from `pq` entries on those IDs. -/
structure ItemInv (s : GenericState P Key) : Prop where
  pq_lt : ∀ e it, it ∈ s.pq e → it.id < s.nextId
  res_lt : ∀ id, s.reserved id = true → id < s.nextId
  phase_lt : ∀ p, match s.threads p with
    | .insMin it => it.id < s.nextId
    | .insMax it => it.id < s.nextId
    | .exTAS _ it => it.id < s.nextId
    | .exDel _ it => it.id < s.nextId
    | _ => True
  insMin_not_mem : ∀ p it, s.threads p = .insMin it →
    (∀ y ∈ s.pq .min, y.id ≠ it.id) ∧ (∀ y ∈ s.pq .max, y.id ≠ it.id) ∧ s.reserved it.id = false
  insMax_not_mem : ∀ p it, s.threads p = .insMax it → ∀ y ∈ s.pq .max, y.id ≠ it.id
  ins_disj : ∀ p q, p ≠ q →
    (∀ it₁ it₂, s.threads p = .insMin it₁ → s.threads q = .insMin it₂ → it₁.id ≠ it₂.id) ∧
    (∀ it₁ it₂, s.threads p = .insMin it₁ → s.threads q = .insMax it₂ → it₁.id ≠ it₂.id) ∧
    (∀ it₁ it₂, s.threads p = .insMax it₁ → s.threads q = .insMax it₂ → it₁.id ≠ it₂.id)
  insMin_ne_ex : ∀ p q e it₁ it₂, s.threads p = .insMin it₁ →
    (s.threads q = .exTAS e it₂ ∨ s.threads q = .exDel e it₂) → it₁.id ≠ it₂.id
  pq_id_uniq : ∀ e it₁ it₂, it₁ ∈ s.pq e → it₂ ∈ s.pq e → it₁.id = it₂.id → it₁ = it₂

omit [DecidableEq P] [LinearOrder Key] in
theorem itemInv_init : ItemInv (genericInit P Key) where
  pq_lt := fun _ _ h => False.elim (Finset.notMem_empty _ h)
  res_lt := fun _ h => Bool.noConfusion h
  phase_lt := fun _ => trivial
  insMin_not_mem := fun _ _ h => nomatch h
  insMax_not_mem := fun _ _ h => nomatch h
  ins_disj := fun _ _ _ =>
    ⟨(fun _ _ h => nomatch h), (fun _ _ h => nomatch h), (fun _ _ h => nomatch h)⟩
  insMin_ne_ex := fun _ _ _ _ _ h => nomatch h
  pq_id_uniq := fun _ _ _ h => False.elim (Finset.notMem_empty _ h)

omit [LinearOrder Key] in
/-- Helper for transitions that only shrink `pq` (or keep it equal) and move thread `p` to a phase
that is neither `insMin`, `insMax`, `exTAS`, nor `exDel`. -/
private theorem itemInv_of_shrink_nonItem {s : GenericState P Key} (hi : ItemInv s)
    {pq' : End → Finset (PQItem Key)} (hsub : ∀ e y, y ∈ pq' e → y ∈ s.pq e)
    {p : P} {ph : GenericPhase Key}
    (hph_no : (∀ it, ph ≠ .insMin it) ∧ (∀ it, ph ≠ .insMax it) ∧
      (∀ e it, ph ≠ .exTAS e it) ∧ (∀ e it, ph ≠ .exDel e it))
    {comp' : P → ℕ}
    {hist' : History P (fun _ : Unit => DEPQOp Key) (fun _ : Unit => DEPQResp Key)} :
    ItemInv
      { s with
        pq := pq'
        threads := Function.update s.threads p ph
        completed := comp'
        history := hist' } := by
  have hne_insMin {q it} (hq : Function.update s.threads p ph q = .insMin it) :
      q ≠ p ∧ s.threads q = .insMin it := by
    have hqp : q ≠ p := by
      rintro rfl; exact hph_no.1 it (by simpa only [Function.update_self] using hq)
    exact ⟨hqp, by simpa only [Function.update_of_ne hqp] using hq⟩
  have hne_insMax {q it} (hq : Function.update s.threads p ph q = .insMax it) :
      q ≠ p ∧ s.threads q = .insMax it := by
    have hqp : q ≠ p := by
      rintro rfl; exact hph_no.2.1 it (by simpa only [Function.update_self] using hq)
    exact ⟨hqp, by simpa only [Function.update_of_ne hqp] using hq⟩
  have hne_ex {q e it}
      (hq : Function.update s.threads p ph q = .exTAS e it ∨
        Function.update s.threads p ph q = .exDel e it) :
      q ≠ p ∧ (s.threads q = .exTAS e it ∨ s.threads q = .exDel e it) := by
    have hqp : q ≠ p := by
      rintro rfl
      rcases hq with hq | hq
      · exact hph_no.2.2.1 e it (by simpa only [Function.update_self] using hq)
      · exact hph_no.2.2.2 e it (by simpa only [Function.update_self] using hq)
    exact ⟨hqp, by simpa only [Function.update_of_ne hqp] using hq⟩
  refine ⟨fun e y hy => hi.pq_lt e y (hsub e y hy), hi.res_lt, ?_, ?_, ?_, ?_, ?_,
    fun e y₁ y₂ h₁ h₂ => hi.pq_id_uniq e y₁ y₂ (hsub e y₁ h₁) (hsub e y₂ h₂)⟩
  · intro q; dsimp only
    by_cases hqp : q = p
    · subst hqp; simp only [Function.update_self]
      cases ph with
      | insMin it => exact absurd rfl (hph_no.1 it)
      | insMax it => exact absurd rfl (hph_no.2.1 it)
      | exTAS e it => exact absurd rfl (hph_no.2.2.1 e it)
      | exDel e it => exact absurd rfl (hph_no.2.2.2 e it)
      | _ => trivial
    · simp only [Function.update_of_ne hqp]; exact hi.phase_lt q
  · intro q it hq; dsimp only at hq ⊢
    obtain ⟨_, hq'⟩ := hne_insMin hq
    obtain ⟨h1, h2, hr⟩ := hi.insMin_not_mem q it hq'
    exact ⟨fun y hy => h1 y (hsub .min y hy), fun y hy => h2 y (hsub .max y hy), hr⟩
  · intro q it hq; dsimp only at hq ⊢
    exact fun y hy => hi.insMax_not_mem q it (hne_insMax hq).2 y (hsub .max y hy)
  · intro q r hqr; dsimp only
    exact ⟨fun _ _ hq hr => (hi.ins_disj q r hqr).1 _ _ (hne_insMin hq).2 (hne_insMin hr).2,
      fun _ _ hq hr => (hi.ins_disj q r hqr).2.1 _ _ (hne_insMin hq).2 (hne_insMax hr).2,
      fun _ _ hq hr => (hi.ins_disj q r hqr).2.2 _ _ (hne_insMax hq).2 (hne_insMax hr).2⟩
  · intro q r e _ _ hq hr; dsimp only at hq hr
    exact hi.insMin_ne_ex q r e _ _ (hne_insMin hq).2 (hne_ex hr).2

private theorem itemInv_step {s s' : GenericState P Key} {a : GenericAction P Key}
    (h : GenericStep wd dc s a s') (hi : ItemInv s) : ItemInv s' := by
  cases h with
  | invokeInsert p k _ =>
    exact itemInv_of_shrink_nonItem hi (fun _ _ hy => hy)
      ⟨by rintro _ ⟨⟩, by rintro _ ⟨⟩, by rintro _ _ ⟨⟩, by rintro _ _ ⟨⟩⟩
  | invokeExtract p e _ _ =>
    exact itemInv_of_shrink_nonItem hi (fun _ _ hy => hy)
      ⟨by rintro _ ⟨⟩, by rintro _ ⟨⟩, by rintro _ _ ⟨⟩, by rintro _ _ ⟨⟩⟩
  | exPQEmpty p e _ _ =>
    exact itemInv_of_shrink_nonItem hi (fun _ _ hy => hy)
      ⟨by rintro _ ⟨⟩, by rintro _ ⟨⟩, by rintro _ _ ⟨⟩, by rintro _ _ ⟨⟩⟩
  | exTASFail p e _ _ _ =>
    exact itemInv_of_shrink_nonItem hi (fun _ _ hy => hy)
      ⟨by rintro _ ⟨⟩, by rintro _ ⟨⟩, by rintro _ _ ⟨⟩, by rintro _ _ ⟨⟩⟩
  | exDelete p e it _ =>
    refine itemInv_of_shrink_nonItem hi (fun e' y hy => ?_)
      ⟨by rintro _ ⟨⟩, by rintro _ ⟨⟩, by rintro _ _ ⟨⟩, by rintro _ _ ⟨⟩⟩
    by_cases hee : e' = e.other
    · subst hee; rw [Function.update_self] at hy; exact (Finset.mem_filter.mp hy).1
    · rwa [Function.update_of_ne hee] at hy
  | ret p _ _ _ =>
    exact itemInv_of_shrink_nonItem hi (fun _ _ hy => hy)
      ⟨by rintro _ ⟨⟩, by rintro _ ⟨⟩, by rintro _ _ ⟨⟩, by rintro _ _ ⟨⟩⟩
  | insAlloc p k _ =>
    refine ⟨fun e it hm => Nat.lt_succ_of_lt (hi.pq_lt e it hm),
      fun id hr => Nat.lt_succ_of_lt (hi.res_lt id hr), ?_, ?_, ?_, ?_, ?_, hi.pq_id_uniq⟩
    · intro q; dsimp only; by_cases hqp : q = p
      · subst hqp; simp [Function.update_self]
      · simp only [Function.update_of_ne hqp]
        have hq := hi.phase_lt q
        cases hth : s.threads q <;> rw [hth] at hq <;> first | trivial | exact Nat.lt_succ_of_lt hq
    · intro q it hq; dsimp only at hq ⊢
      by_cases hqp : q = p
      · subst hqp
        simp only [Function.update_self, GenericPhase.insMin.injEq] at hq; subst hq
        refine ⟨fun y hy => Nat.ne_of_lt (hi.pq_lt .min y hy),
          fun y hy => Nat.ne_of_lt (hi.pq_lt .max y hy), ?_⟩
        cases hres : s.reserved s.nextId with
        | false => rfl
        | true => exact absurd (hi.res_lt _ hres) (Nat.lt_irrefl _)
      · simp only [Function.update_of_ne hqp] at hq; exact hi.insMin_not_mem q it hq
    · intro q it hq; dsimp only at hq ⊢
      have hqp : q ≠ p := by rintro rfl; simp [Function.update_self] at hq
      simp only [Function.update_of_ne hqp] at hq; exact hi.insMax_not_mem q it hq
    · intro q r hqr; dsimp only
      refine ⟨fun it₁ it₂ hq hr => ?_, fun it₁ it₂ hq hr => ?_, fun it₁ it₂ hq hr => ?_⟩
      · by_cases hqp : q = p
        · subst hqp
          simp only [Function.update_self, GenericPhase.insMin.injEq] at hq; subst hq
          simp only [Function.update_of_ne hqr.symm] at hr
          have hlt := hi.phase_lt r; rw [hr] at hlt; exact (Nat.ne_of_lt hlt).symm
        · by_cases hrp : r = p
          · subst hrp
            simp only [Function.update_self, GenericPhase.insMin.injEq] at hr; subst hr
            simp only [Function.update_of_ne hqp] at hq
            have hlt := hi.phase_lt q; rw [hq] at hlt; exact Nat.ne_of_lt hlt
          · simp only [Function.update_of_ne hqp] at hq
            simp only [Function.update_of_ne hrp] at hr
            exact (hi.ins_disj q r hqr).1 it₁ it₂ hq hr
      · have hrp : r ≠ p := by rintro rfl; simp [Function.update_self] at hr
        simp only [Function.update_of_ne hrp] at hr
        by_cases hqp : q = p
        · subst hqp
          simp only [Function.update_self, GenericPhase.insMin.injEq] at hq; subst hq
          have hlt := hi.phase_lt r; rw [hr] at hlt; exact (Nat.ne_of_lt hlt).symm
        · simp only [Function.update_of_ne hqp] at hq
          exact (hi.ins_disj q r hqr).2.1 it₁ it₂ hq hr
      · have hqp : q ≠ p := by rintro rfl; simp [Function.update_self] at hq
        have hrp : r ≠ p := by rintro rfl; simp [Function.update_self] at hr
        simp only [Function.update_of_ne hqp] at hq
        simp only [Function.update_of_ne hrp] at hr
        exact (hi.ins_disj q r hqr).2.2 it₁ it₂ hq hr
    · intro q r e it₁ it₂ hq hr; dsimp only at hq hr
      have hrp : r ≠ p := by rintro rfl; simp [Function.update_self] at hr
      simp only [Function.update_of_ne hrp] at hr
      by_cases hqp : q = p
      · subst hqp
        simp only [Function.update_self, GenericPhase.insMin.injEq] at hq; subst hq
        have hlt := hi.phase_lt r
        rcases hr with hr | hr <;> rw [hr] at hlt <;> exact (Nat.ne_of_lt hlt).symm
      · simp only [Function.update_of_ne hqp] at hq
        exact hi.insMin_ne_ex q r e it₁ it₂ hq hr
  | insMin p it hph =>
    have hit_lt : it.id < s.nextId := by have h := hi.phase_lt p; rwa [hph] at h
    have ⟨hnotmin, hnotmax, _⟩ := hi.insMin_not_mem p it hph
    refine ⟨?_, hi.res_lt, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro e y hy; dsimp only at hy
      cases e
      · rw [Function.update_self] at hy
        rcases Finset.mem_insert.mp hy with rfl | hy'
        · exact hit_lt
        · exact hi.pq_lt .min y hy'
      · rw [Function.update_of_ne (by decide)] at hy
        exact hi.pq_lt .max y hy
    · intro q; dsimp only; by_cases hqp : q = p
      · subst hqp; simp [Function.update_self, hit_lt]
      · simp only [Function.update_of_ne hqp]; exact hi.phase_lt q
    · intro q it' hq; dsimp only at hq ⊢
      have hqp : q ≠ p := by rintro rfl; simp [Function.update_self] at hq
      simp only [Function.update_of_ne hqp] at hq
      have ⟨hm1, hm2, hres⟩ := hi.insMin_not_mem q it' hq
      have hne_it : it'.id ≠ it.id := (hi.ins_disj q p hqp).1 it' it hq hph
      refine ⟨fun y hy => ?_, fun y hy => ?_, hres⟩
      · rw [Function.update_self] at hy
        rcases Finset.mem_insert.mp hy with rfl | hy'
        · exact hne_it.symm
        · exact hm1 y hy'
      · rw [Function.update_of_ne (by decide)] at hy; exact hm2 y hy
    · intro q it' hq; dsimp only at hq ⊢
      by_cases hqp : q = p
      · subst hqp
        simp only [Function.update_self, GenericPhase.insMax.injEq] at hq; subst hq
        intro y hy; rw [Function.update_of_ne (by decide)] at hy; exact hnotmax y hy
      · simp only [Function.update_of_ne hqp] at hq
        intro y hy; rw [Function.update_of_ne (by decide)] at hy
        exact hi.insMax_not_mem q it' hq y hy
    · intro q r hqr; dsimp only
      refine ⟨fun it₁ it₂ hq hr => ?_, fun it₁ it₂ hq hr => ?_, fun it₁ it₂ hq hr => ?_⟩
      · have hqp : q ≠ p := by rintro rfl; simp [Function.update_self] at hq
        have hrp : r ≠ p := by rintro rfl; simp [Function.update_self] at hr
        simp only [Function.update_of_ne hqp] at hq; simp only [Function.update_of_ne hrp] at hr
        exact (hi.ins_disj q r hqr).1 it₁ it₂ hq hr
      · have hqp : q ≠ p := by rintro rfl; simp [Function.update_self] at hq
        simp only [Function.update_of_ne hqp] at hq
        by_cases hrp : r = p
        · subst hrp
          simp only [Function.update_self, GenericPhase.insMax.injEq] at hr; subst hr
          exact (hi.ins_disj q r hqr).1 it₁ it hq hph
        · simp only [Function.update_of_ne hrp] at hr
          exact (hi.ins_disj q r hqr).2.1 it₁ it₂ hq hr
      · by_cases hqp : q = p
        · subst hqp
          simp only [Function.update_self, GenericPhase.insMax.injEq] at hq; subst hq
          simp only [Function.update_of_ne hqr.symm] at hr
          exact (hi.ins_disj q r hqr).2.1 it it₂ hph hr
        · by_cases hrp : r = p
          · subst hrp
            simp only [Function.update_self, GenericPhase.insMax.injEq] at hr; subst hr
            simp only [Function.update_of_ne hqp] at hq
            exact ((hi.ins_disj r q hqr.symm).2.1 it it₁ hph hq).symm
          · simp only [Function.update_of_ne hqp] at hq; simp only [Function.update_of_ne hrp] at hr
            exact (hi.ins_disj q r hqr).2.2 it₁ it₂ hq hr
    · intro q r e it₁ it₂ hq hr; dsimp only at hq hr
      have hqp : q ≠ p := by rintro rfl; simp [Function.update_self] at hq
      have hrp : r ≠ p := by rintro rfl; simp [Function.update_self] at hr
      simp only [Function.update_of_ne hqp] at hq; simp only [Function.update_of_ne hrp] at hr
      exact hi.insMin_ne_ex q r e it₁ it₂ hq hr
    · intro e it₁ it₂ h₁ h₂ hid; dsimp only at h₁ h₂
      cases e
      · rw [Function.update_self] at h₁ h₂
        rcases Finset.mem_insert.mp h₁ with rfl | h₁' <;>
          rcases Finset.mem_insert.mp h₂ with rfl | h₂'
        · rfl
        · exact absurd hid.symm (hnotmin it₂ h₂')
        · exact absurd hid (hnotmin it₁ h₁')
        · exact hi.pq_id_uniq .min it₁ it₂ h₁' h₂' hid
      · rw [Function.update_of_ne (by decide)] at h₁ h₂
        exact hi.pq_id_uniq .max it₁ it₂ h₁ h₂ hid
  | insMax p it hph =>
    have hit_lt : it.id < s.nextId := by have h := hi.phase_lt p; rwa [hph] at h
    have hnotmax := hi.insMax_not_mem p it hph
    refine ⟨?_, hi.res_lt, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro e y hy; dsimp only at hy
      cases e
      · rw [Function.update_of_ne (by decide)] at hy; exact hi.pq_lt .min y hy
      · rw [Function.update_self] at hy
        rcases Finset.mem_insert.mp hy with rfl | hy'
        · exact hit_lt
        · exact hi.pq_lt .max y hy'
    · intro q; dsimp only; by_cases hqp : q = p
      · subst hqp; simp [Function.update_self]
      · simp only [Function.update_of_ne hqp]; exact hi.phase_lt q
    · intro q it' hq; dsimp only at hq ⊢
      have hqp : q ≠ p := by rintro rfl; simp [Function.update_self] at hq
      simp only [Function.update_of_ne hqp] at hq
      have ⟨hm1, hm2, hres⟩ := hi.insMin_not_mem q it' hq
      have hne_it : it'.id ≠ it.id := (hi.ins_disj q p hqp).2.1 it' it hq hph
      refine ⟨fun y hy => ?_, fun y hy => ?_, hres⟩
      · rw [Function.update_of_ne (by decide)] at hy; exact hm1 y hy
      · rw [Function.update_self] at hy
        rcases Finset.mem_insert.mp hy with rfl | hy'
        · exact hne_it.symm
        · exact hm2 y hy'
    · intro q it' hq; dsimp only at hq ⊢
      have hqp : q ≠ p := by rintro rfl; simp [Function.update_self] at hq
      simp only [Function.update_of_ne hqp] at hq
      have hne_it : it'.id ≠ it.id := (hi.ins_disj q p hqp).2.2 it' it hq hph
      intro y hy
      rw [Function.update_self] at hy
      rcases Finset.mem_insert.mp hy with rfl | hy'
      · exact hne_it.symm
      · exact hi.insMax_not_mem q it' hq y hy'
    · intro q r hqr; dsimp only
      refine ⟨fun it₁ it₂ hq hr => ?_, fun it₁ it₂ hq hr => ?_, fun it₁ it₂ hq hr => ?_⟩
      · have hqp : q ≠ p := by rintro rfl; simp [Function.update_self] at hq
        have hrp : r ≠ p := by rintro rfl; simp [Function.update_self] at hr
        simp only [Function.update_of_ne hqp] at hq; simp only [Function.update_of_ne hrp] at hr
        exact (hi.ins_disj q r hqr).1 it₁ it₂ hq hr
      · have hqp : q ≠ p := by rintro rfl; simp [Function.update_self] at hq
        have hrp : r ≠ p := by rintro rfl; simp [Function.update_self] at hr
        simp only [Function.update_of_ne hqp] at hq; simp only [Function.update_of_ne hrp] at hr
        exact (hi.ins_disj q r hqr).2.1 it₁ it₂ hq hr
      · have hqp : q ≠ p := by rintro rfl; simp [Function.update_self] at hq
        have hrp : r ≠ p := by rintro rfl; simp [Function.update_self] at hr
        simp only [Function.update_of_ne hqp] at hq; simp only [Function.update_of_ne hrp] at hr
        exact (hi.ins_disj q r hqr).2.2 it₁ it₂ hq hr
    · intro q r e it₁ it₂ hq hr; dsimp only at hq hr
      have hqp : q ≠ p := by rintro rfl; simp [Function.update_self] at hq
      have hrp : r ≠ p := by rintro rfl; simp [Function.update_self] at hr
      simp only [Function.update_of_ne hqp] at hq; simp only [Function.update_of_ne hrp] at hr
      exact hi.insMin_ne_ex q r e it₁ it₂ hq hr
    · intro e it₁ it₂ h₁ h₂ hid; dsimp only at h₁ h₂
      cases e
      · rw [Function.update_of_ne (by decide)] at h₁ h₂
        exact hi.pq_id_uniq .min it₁ it₂ h₁ h₂ hid
      · rw [Function.update_self] at h₁ h₂
        rcases Finset.mem_insert.mp h₁ with rfl | h₁' <;>
          rcases Finset.mem_insert.mp h₂ with rfl | h₂'
        · rfl
        · exact absurd hid.symm (hnotmax it₂ h₂')
        · exact absurd hid (hnotmax it₁ h₁')
        · exact hi.pq_id_uniq .max it₁ it₂ h₁' h₂' hid
  | exPQSome p e it _ hmem _ =>
    have hsub : ∀ e' y, y ∈ Function.update s.pq e ((s.pq e).erase it) e' → y ∈ s.pq e' := by
      intro e' y hy
      by_cases hee : e' = e
      · subst hee; rw [Function.update_self] at hy; exact Finset.mem_of_mem_erase hy
      · rwa [Function.update_of_ne hee] at hy
    refine ⟨fun e' y hy => hi.pq_lt e' y (hsub e' y hy), hi.res_lt, ?_, ?_, ?_, ?_, ?_,
      fun e' y₁ y₂ h₁ h₂ => hi.pq_id_uniq e' y₁ y₂ (hsub e' y₁ h₁) (hsub e' y₂ h₂)⟩
    · intro q; dsimp only; by_cases hqp : q = p
      · subst hqp; simp [Function.update_self, hi.pq_lt e it hmem]
      · simp only [Function.update_of_ne hqp]; exact hi.phase_lt q
    · intro q it' hq; dsimp only at hq ⊢
      have hqp : q ≠ p := by rintro rfl; simp [Function.update_self] at hq
      simp only [Function.update_of_ne hqp] at hq
      have ⟨hm1, hm2, hres⟩ := hi.insMin_not_mem q it' hq
      exact ⟨fun y hy => hm1 y (hsub .min y hy), fun y hy => hm2 y (hsub .max y hy), hres⟩
    · intro q it' hq; dsimp only at hq ⊢
      have hqp : q ≠ p := by rintro rfl; simp [Function.update_self] at hq
      simp only [Function.update_of_ne hqp] at hq
      exact fun y hy => hi.insMax_not_mem q it' hq y (hsub .max y hy)
    · intro q r hqr; dsimp only
      refine ⟨fun it₁ it₂ hq hr => ?_, fun it₁ it₂ hq hr => ?_, fun it₁ it₂ hq hr => ?_⟩
      · have hqp : q ≠ p := by rintro rfl; simp [Function.update_self] at hq
        have hrp : r ≠ p := by rintro rfl; simp [Function.update_self] at hr
        simp only [Function.update_of_ne hqp] at hq; simp only [Function.update_of_ne hrp] at hr
        exact (hi.ins_disj q r hqr).1 it₁ it₂ hq hr
      · have hqp : q ≠ p := by rintro rfl; simp [Function.update_self] at hq
        have hrp : r ≠ p := by rintro rfl; simp [Function.update_self] at hr
        simp only [Function.update_of_ne hqp] at hq; simp only [Function.update_of_ne hrp] at hr
        exact (hi.ins_disj q r hqr).2.1 it₁ it₂ hq hr
      · have hqp : q ≠ p := by rintro rfl; simp [Function.update_self] at hq
        have hrp : r ≠ p := by rintro rfl; simp [Function.update_self] at hr
        simp only [Function.update_of_ne hqp] at hq; simp only [Function.update_of_ne hrp] at hr
        exact (hi.ins_disj q r hqr).2.2 it₁ it₂ hq hr
    · intro q r e' it₁ it₂ hq hr; dsimp only at hq hr
      have hqp : q ≠ p := by rintro rfl; simp [Function.update_self] at hq
      simp only [Function.update_of_ne hqp] at hq
      by_cases hrp : r = p
      · subst hrp
        simp only [Function.update_self, GenericPhase.exTAS.injEq, reduceCtorEq, or_false] at hr
        rcases hr with ⟨rfl, rfl⟩
        have ⟨hm1, hm2, _⟩ := hi.insMin_not_mem q it₁ hq
        cases e
        · exact (hm1 it hmem).symm
        · exact (hm2 it hmem).symm
      · simp only [Function.update_of_ne hrp] at hr
        exact hi.insMin_ne_ex q r e' it₁ it₂ hq hr
  | exTASSucc p e it hph _ =>
    have hit_lt : it.id < s.nextId := by have h := hi.phase_lt p; rwa [hph] at h
    refine ⟨hi.pq_lt, ?_, ?_, ?_, ?_, ?_, ?_, hi.pq_id_uniq⟩
    · intro id hres; dsimp only at hres ⊢
      by_cases hid : id = it.id
      · subst hid; exact hit_lt
      · simp only [Function.update_of_ne hid] at hres; exact hi.res_lt id hres
    · intro q; dsimp only; by_cases hqp : q = p
      · subst hqp; cases wd <;> simp [Function.update_self, hit_lt]
      · simp only [Function.update_of_ne hqp]; exact hi.phase_lt q
    · intro q it' hq; dsimp only at hq ⊢
      have hqp : q ≠ p := by rintro rfl; cases wd <;> simp [Function.update_self] at hq
      simp only [Function.update_of_ne hqp] at hq
      have ⟨hm1, hm2, hres⟩ := hi.insMin_not_mem q it' hq
      have hne : it'.id ≠ it.id := hi.insMin_ne_ex q p e it' it hq (Or.inl hph)
      exact ⟨hm1, hm2, by simp only [Function.update_of_ne hne]; exact hres⟩
    · intro q it' hq; dsimp only at hq ⊢
      have hqp : q ≠ p := by rintro rfl; cases wd <;> simp [Function.update_self] at hq
      simp only [Function.update_of_ne hqp] at hq; exact hi.insMax_not_mem q it' hq
    · intro q r hqr; dsimp only
      refine ⟨fun it₁ it₂ hq hr => ?_, fun it₁ it₂ hq hr => ?_, fun it₁ it₂ hq hr => ?_⟩
      · have hqp : q ≠ p := by rintro rfl; cases wd <;> simp [Function.update_self] at hq
        have hrp : r ≠ p := by rintro rfl; cases wd <;> simp [Function.update_self] at hr
        simp only [Function.update_of_ne hqp] at hq; simp only [Function.update_of_ne hrp] at hr
        exact (hi.ins_disj q r hqr).1 it₁ it₂ hq hr
      · have hqp : q ≠ p := by rintro rfl; cases wd <;> simp [Function.update_self] at hq
        have hrp : r ≠ p := by rintro rfl; cases wd <;> simp [Function.update_self] at hr
        simp only [Function.update_of_ne hqp] at hq; simp only [Function.update_of_ne hrp] at hr
        exact (hi.ins_disj q r hqr).2.1 it₁ it₂ hq hr
      · have hqp : q ≠ p := by rintro rfl; cases wd <;> simp [Function.update_self] at hq
        have hrp : r ≠ p := by rintro rfl; cases wd <;> simp [Function.update_self] at hr
        simp only [Function.update_of_ne hqp] at hq; simp only [Function.update_of_ne hrp] at hr
        exact (hi.ins_disj q r hqr).2.2 it₁ it₂ hq hr
    · intro q r e' it₁ it₂ hq hr; dsimp only at hq hr
      have hqp : q ≠ p := by rintro rfl; cases wd <;> simp [Function.update_self] at hq
      simp only [Function.update_of_ne hqp] at hq
      by_cases hrp : r = p
      · subst hrp
        cases wd
        · simp [Function.update_self] at hr
        · simp only [Function.update_self, ↓reduceIte, reduceCtorEq, GenericPhase.exDel.injEq,
            false_or] at hr
          rcases hr with ⟨rfl, rfl⟩
          exact hi.insMin_ne_ex q r e it₁ it hq (Or.inl hph)
      · simp only [Function.update_of_ne hrp] at hr
        exact hi.insMin_ne_ex q r e' it₁ it₂ hq hr

theorem itemInv (exec : GenericExec P Key wd dc) (t : Fin (exec.len + 1)) :
    ItemInv (exec.states t) :=
  exec.state_induction itemInv_init (fun _ hi hs => itemInv_step hs hi) t

/-! ### Step-Interval and History-Position Bridges -/

theorem step_invoke_spec {s s' : GenericState P Key} {p : P} {op : DEPQOp Key}
    (h : GenericStep wd dc s (.invoke p op) s') :
    s.threads p = .idle ∧ s'.history = s.history ++ [.inv p () op] ∧
      s'.completed p = s.completed p := by
  cases h <;> exact ⟨‹_›, rfl, rfl⟩

theorem step_ret_spec {s s' : GenericState P Key} {p : P} {resp : DEPQResp Key}
    (h : GenericStep wd dc s (.ret p resp) s') :
    ∃ op, s.threads p = .returning op resp ∧ s'.history = s.history ++ [.resp p () resp] ∧
      s'.completed p = s.completed p + 1 ∧ s'.threads p = .idle := by
  cases h with
  | ret _ op _ hph =>
    exact ⟨op, hph, rfl, by simp [Function.update_self], by simp [Function.update_self]⟩

theorem step_insAlloc_spec {s s' : GenericState P Key} {p : P} {k : Key} {id : ℕ}
    (h : GenericStep wd dc s (.insAlloc p k id) s') :
    s.threads p = .insAlloc k ∧ s.nextId = id ∧ s'.nextId = id + 1 ∧
      s'.threads p = .insMin ⟨id, k⟩ ∧ s'.completed p = s.completed p := by
  cases h with
  | insAlloc _ _ hph => exact ⟨hph, rfl, rfl, by simp [Function.update_self], rfl⟩

theorem step_insMin_spec {s s' : GenericState P Key} {p : P} {it : PQItem Key}
    (h : GenericStep wd dc s (.insPQ p .min it) s') :
    s.threads p = .insMin it ∧ s'.threads p = .insMax it ∧
      s'.pq .min = insert it (s.pq .min) ∧ s'.completed p = s.completed p := by
  cases h with
  | insMin _ _ hph =>
    exact ⟨hph, by simp [Function.update_self], by simp [Function.update_self], rfl⟩

theorem step_insMax_spec {s s' : GenericState P Key} {p : P} {it : PQItem Key}
    (h : GenericStep wd dc s (.insPQ p .max it) s') :
    s.threads p = .insMax it ∧ s'.threads p = .returning (.insert it.key) .insertAck ∧
      s'.pq .max = insert it (s.pq .max) ∧ s'.completed p = s.completed p := by
  cases h with
  | insMax _ _ hph =>
    exact ⟨hph, by simp [Function.update_self], by simp [Function.update_self], rfl⟩

theorem step_exPQEmpty_spec {s s' : GenericState P Key} {p : P} {e : End}
    (h : GenericStep wd dc s (.exPQEmpty p e) s') :
    s.threads p = .exLoop e ∧ s.pq e = ∅ ∧
      s'.threads p = .returning (.extract e) (.extractRet none) ∧
      s'.completed p = s.completed p := by
  cases h with
  | exPQEmpty _ _ hph hempty => exact ⟨hph, hempty, by simp [Function.update_self], rfl⟩

theorem step_exPQSome_spec {s s' : GenericState P Key} {p : P} {e : End} {it : PQItem Key}
    (h : GenericStep wd dc s (.exPQSome p e it) s') :
    s.threads p = .exLoop e ∧ it ∈ s.pq e ∧ (∀ y ∈ s.pq e, beforeLe it.key y.key e) ∧
      s'.pq e = (s.pq e).erase it ∧ s'.threads p = .exTAS e it ∧
      s'.completed p = s.completed p := by
  cases h with
  | exPQSome _ _ _ hph hmem hext =>
    exact ⟨hph, hmem, hext, by simp [Function.update_self], by simp [Function.update_self], rfl⟩

theorem step_exTASSucc_spec {s s' : GenericState P Key} {p : P} {e : End} {it : PQItem Key}
    (h : GenericStep wd dc s (.exTASSucc p e it) s') :
    s.threads p = .exTAS e it ∧ s.reserved it.id = false ∧ s'.reserved it.id = true ∧
      s'.threads p = (if wd then .exDel e it
        else .returning (.extract e) (.extractRet (some it.key))) ∧
      s'.completed p = s.completed p := by
  cases h with
  | exTASSucc _ _ _ hph hunres =>
    exact ⟨hph, hunres, by simp [Function.update_self], by simp [Function.update_self], rfl⟩

theorem step_exTASFail_spec {s s' : GenericState P Key} {p : P} {e : End} {it : PQItem Key}
    (h : GenericStep wd dc s (.exTASFail p e it) s') :
    s.threads p = .exTAS e it ∧ s.reserved it.id = true ∧ s'.threads p = .exLoop e ∧
      s'.completed p = s.completed p := by
  cases h with
  | exTASFail _ _ _ hph hres => exact ⟨hph, hres, by simp [Function.update_self], rfl⟩

theorem step_exDelete_spec {s s' : GenericState P Key} {p : P} {e : End} {it : PQItem Key}
    (h : GenericStep wd dc s (.exDelete p e it) s') :
    s.threads p = .exDel e it ∧
      s'.threads p = .returning (.extract e) (.extractRet (some it.key)) ∧
      s'.completed p = s.completed p := by
  cases h with
  | exDelete _ _ _ hph => exact ⟨hph, by simp [Function.update_self], rfl⟩

/-- Exact position of the event appended at an `invoke` or `ret` step `t` inside `exec.history`. -/
theorem step_event_pos (exec : GenericExec P Key wd dc) (t : Fin exec.len) :
    (∀ p op, exec.actions t = .invoke p op →
      History.invPos exec.history (exec.stepOp t) =
        some (exec.states ⟨t.1, Nat.lt_succ_of_lt t.2⟩).history.length) ∧
    (∀ p resp, exec.actions t = .ret p resp →
      History.respPos exec.history (exec.stepOp t) =
        some (exec.states ⟨t.1, Nat.lt_succ_of_lt t.2⟩).history.length) := by
  have hpref : ∀ t₁ t₂ : Fin (exec.len + 1), t₁.1 ≤ t₂.1 →
      ∃ suf, (exec.states t₂).history = (exec.states t₁).history ++ suf := by
    rintro ⟨i, hi⟩ ⟨j, hj⟩ hle
    dsimp only at hle ⊢
    induction j with
    | zero =>
      have : i = 0 := by omega
      subst this; exact ⟨[], (List.append_nil _).symm⟩
    | succ k ih =>
      rcases Nat.eq_or_lt_of_le hle with rfl | hlt
      · exact ⟨[], (List.append_nil _).symm⟩
      · have hk : k < exec.len := Nat.lt_of_succ_lt_succ hj
        obtain ⟨s1, hs1⟩ := ih (Nat.lt_succ_of_lt hk) (Nat.le_of_lt_succ hlt)
        obtain ⟨s2, hs2⟩ := history_step_prefix (exec.valid ⟨k, hk⟩)
        exact ⟨s1 ++ s2, by rw [← hs2, hs1, List.append_assoc]⟩
  obtain ⟨suf, hsuf⟩ := hpref ⟨t.1 + 1, Nat.succ_lt_succ t.2⟩ ⟨exec.len, Nat.lt_succ_self _⟩ t.2
  have hstep := exec.valid t
  set s := exec.states ⟨t.1, Nat.lt_succ_of_lt t.2⟩
  set s' := exec.states ⟨t.1 + 1, Nat.succ_lt_succ t.2⟩
  constructor
  · intro p op ha
    obtain ⟨hidle, hs'_hist, _⟩ := step_invoke_spec (ha ▸ hstep)
    obtain ⟨cs, hlen, hmatch⟩ := exec.procHistInv ⟨t.1, Nat.lt_succ_of_lt t.2⟩ p
    rw [hidle] at hmatch
    dsimp only [GenericPhase.currentOp] at hmatch
    have hplen : (History.procSubhistory s.history p).length = 2 * s.completed p := by
      rw [hmatch, History.length_flatMap_toEvents, hlen]
    have hstepOp : exec.stepOp t = ⟨p, s.completed p⟩ := by
      simp only [stepOp, ha, GenericAction.proc]; rfl
    rw [hstepOp, History.invPos]
    dsimp only [history, finalState]
    rw [hsuf, hs'_hist, List.append_assoc]
    rw [History.nthProcPos_append_right s.history _ (by omega)]
    rw [hplen, Nat.sub_self]
    simp only [History.nthProcPos, List.cons_append, List.nthFilterPos, Event.proc_inv,
      decide_true, ↓reduceIte, Option.map_some, Nat.zero_add]
  · intro p resp ha
    obtain ⟨op, hph, hs'_hist, _, _⟩ := step_ret_spec (ha ▸ hstep)
    obtain ⟨cs, hlen, hmatch⟩ := exec.procHistInv ⟨t.1, Nat.lt_succ_of_lt t.2⟩ p
    rw [hph] at hmatch
    dsimp only [GenericPhase.currentOp] at hmatch
    have hplen : (History.procSubhistory s.history p).length = 2 * s.completed p + 1 := by
      rw [hmatch, List.length_append, History.length_flatMap_toEvents, List.length_singleton, hlen]
    have hstepOp : exec.stepOp t = ⟨p, s.completed p⟩ := by
      simp only [stepOp, ha, GenericAction.proc]; rfl
    rw [hstepOp, History.respPos]
    dsimp only [history, finalState]
    rw [hsuf, hs'_hist, List.append_assoc]
    rw [History.nthProcPos_append_right s.history _ (by omega)]
    rw [hplen, Nat.sub_self]
    simp only [History.nthProcPos, List.cons_append, List.nthFilterPos, Event.proc_resp,
      decide_true, ↓reduceIte, Option.map_some, Nat.zero_add]

private theorem step_nonidle_of_noninvoke {s s' : GenericState P Key} {a : GenericAction P Key}
    (h : GenericStep wd dc s a s') (hni : ∀ p op, a ≠ .invoke p op) :
    s.threads a.proc ≠ .idle := by
  cases h with
  | invokeInsert p k _ => exact absurd rfl (hni p (.insert k))
  | invokeExtract p e _ _ => exact absurd rfl (hni p (.extract e))
  | insAlloc _ _ hph | insMin _ _ hph | insMax _ _ hph | exPQEmpty _ _ hph _
  | exPQSome _ _ _ hph _ _ | exTASSucc _ _ _ hph _ | exTASFail _ _ _ hph _
  | exDelete _ _ _ hph | ret _ _ _ hph =>
    simp [GenericAction.proc, hph]

private theorem step_active_preserve {s s' : GenericState P Key} {a : GenericAction P Key}
    (h : GenericStep wd dc s a s') {p : P} (hne : s'.threads p ≠ .idle) :
    (∃ op, a = .invoke p op ∧ s'.completed p = s.completed p ∧
      (s'.threads p).currentOp = some op) ∨
    (s.threads p ≠ .idle ∧ s'.completed p = s.completed p ∧
      (s'.threads p).currentOp = (s.threads p).currentOp) := by
  cases h with
  | invokeInsert q k _ =>
    by_cases hpq : p = q
    · subst hpq; exact Or.inl ⟨.insert k, rfl, rfl,
        by simp [Function.update_self, GenericPhase.currentOp]⟩
    · simp only [Function.update_of_ne hpq] at hne
      exact Or.inr ⟨hne, rfl, by simp [Function.update_of_ne hpq]⟩
  | invokeExtract q e _ _ =>
    by_cases hpq : p = q
    · subst hpq; exact Or.inl ⟨.extract e, rfl, rfl,
        by simp [Function.update_self, GenericPhase.currentOp]⟩
    · simp only [Function.update_of_ne hpq] at hne
      exact Or.inr ⟨hne, rfl, by simp [Function.update_of_ne hpq]⟩
  | ret q _ _ _ =>
    have hpq : p ≠ q := by rintro rfl; simp [Function.update_self] at hne
    simp only [Function.update_of_ne hpq] at hne
    exact Or.inr ⟨hne, by simp [Function.update_of_ne hpq], by simp [Function.update_of_ne hpq]⟩
  | insAlloc q _ hph | insMin q _ hph | insMax q _ hph | exPQEmpty q _ hph _
  | exPQSome q _ _ hph _ _ | exTASFail q _ _ hph _ | exDelete q _ _ hph =>
    by_cases hpq : p = q
    · subst hpq; exact Or.inr ⟨by rw [hph]; exact nofun, rfl, by
        simp [Function.update_self, hph, GenericPhase.currentOp]⟩
    · simp only [Function.update_of_ne hpq] at hne
      exact Or.inr ⟨hne, rfl, by simp [Function.update_of_ne hpq]⟩
  | exTASSucc q e it hph _ =>
    by_cases hpq : p = q
    · subst hpq
      refine Or.inr ⟨by rw [hph]; exact nofun, rfl, ?_⟩
      cases wd <;> simp [Function.update_self, hph, GenericPhase.currentOp]
    · simp only [Function.update_of_ne hpq] at hne
      exact Or.inr ⟨hne, rfl, by simp [Function.update_of_ne hpq]⟩

/-- Every step `t` performed by operation `e` lies strictly after `e`'s `invoke` step (or is that
`invoke` step itself). -/
theorem exists_invoke_le (exec : GenericExec P Key wd dc) (t : Fin exec.len) :
    ∃ (t_inv : Fin exec.len) (op : DEPQOp Key),
      t_inv.1 ≤ t.1 ∧ exec.stepOp t_inv = exec.stepOp t ∧
      exec.actions t_inv = .invoke (exec.stepOp t).proc op ∧
      (∀ u : Fin exec.len, t_inv.1 < u.1 → u.1 ≤ t.1 →
        (exec.states ⟨u.1, Nat.lt_succ_of_lt u.2⟩).completed (exec.stepOp t).proc =
          (exec.stepOp t).idx) := by
  have aux : ∀ (n : ℕ) (hn : n ≤ exec.len) (p : P),
      (exec.states ⟨n, Nat.lt_succ_of_le hn⟩).threads p ≠ .idle →
      ∃ (t_inv : Fin exec.len) (op : DEPQOp Key),
        t_inv.1 < n ∧ exec.stepOp t_inv = ⟨p, (exec.states ⟨n, Nat.lt_succ_of_le hn⟩).completed p⟩ ∧
        exec.actions t_inv = .invoke p op ∧
        ((exec.states ⟨n, Nat.lt_succ_of_le hn⟩).threads p).currentOp = some op := by
    intro n
    induction n with
    | zero =>
      intro hn p hne
      rw [exec.init_eq] at hne
      exact absurd rfl hne
    | succ k ih =>
      intro hn p hne
      have hk : k < exec.len := Nat.lt_of_succ_le hn
      rcases step_active_preserve (exec.valid ⟨k, hk⟩) hne with
        ⟨op, hact, hcomp, hcur⟩ | ⟨hne_prev, hcomp, hcur⟩
      · refine ⟨⟨k, hk⟩, op, Nat.lt_succ_self k, ?_, hact, hcur⟩
        simp only [stepOp, hact, GenericAction.proc, hcomp]
      · obtain ⟨ti, op, hlt, hso, hact, hcur_prev⟩ := ih (Nat.le_of_lt hk) p hne_prev
        exact ⟨ti, op, Nat.lt_succ_of_lt hlt, by rw [hcomp]; exact hso, hact,
          hcur.trans hcur_prev⟩
  cases hact : exec.actions t with
  | invoke p op =>
    refine ⟨t, op, le_refl _, rfl, by simp [stepOp, hact, GenericAction.proc], fun u hu₁ hu₂ =>
      by omega⟩
  | _ =>
    have hne : (exec.states ⟨t.1, Nat.lt_succ_of_lt t.2⟩).threads (exec.actions t).proc ≠ .idle :=
      step_nonidle_of_noninvoke (exec.valid t) (fun _ _ heq => by rw [hact] at heq; nomatch heq)
    obtain ⟨ti, op, hlt, hso, hact_i, _⟩ := aux t.1 (Nat.le_of_lt t.2) (exec.actions t).proc hne
    refine ⟨ti, op, Nat.le_of_lt hlt, hso, hact_i, fun u hu₁ hu₂ => ?_⟩
    have h1 := exec.completed_mono (exec.stepOp t).proc (t₁ := ⟨ti.1, Nat.lt_succ_of_lt ti.2⟩)
      (t₂ := ⟨u.1, Nat.lt_succ_of_lt u.2⟩) (Nat.le_of_lt hu₁)
    have h2 := exec.completed_mono (exec.stepOp t).proc (t₁ := ⟨u.1, Nat.lt_succ_of_lt u.2⟩)
      (t₂ := ⟨t.1, Nat.lt_succ_of_lt t.2⟩) hu₂
    have hti_idx : (exec.states ⟨ti.1, Nat.lt_succ_of_lt ti.2⟩).completed (exec.stepOp t).proc =
        (exec.stepOp t).idx := by
      have := congrArg OpId.idx hso
      simpa only [stepOp, hact_i, GenericAction.proc] using this
    dsimp only [stepOp] at hti_idx h1 h2 ⊢
    omega

end GenericExec

end Papers.arxiv_2508_13399
