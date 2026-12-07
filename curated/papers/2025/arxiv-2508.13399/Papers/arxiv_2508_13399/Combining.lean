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

public import Papers.arxiv_2508_13399.GenericLinearizabilityProof

/-!
# Section 4: Multi-Consumer DEPQ via Two-Combiner CC-Synch Wrapper (`arXiv:2508.13399`)

This module formalizes Section 4 (`main.tex:677–726`): transforming any linearizable
dual-consumer DEPQ (such as Algorithm 1) into a linearizable multi-consumer DEPQ using two
CC-Synch combining instances `C_min` and `C_max` (one per end):

* `Insert` operations proceed directly on the underlying DEPQ without acquiring either lock.
* `Extract(e)` operations announce their requests into the FIFO combining queue `C_e` and wait
  locally until the active combiner for end `e` executes their `Extract(e)` on the underlying
  dual-consumer DEPQ and posts the response.
* At most one process serves as combiner for each end `e` at any time, executing queued
  `Extract(e)` requests one by one, thereby strictly enforcing the dual-consumer requirement
  (`combiningExec_dualConsumer`).
* Every delegated operation's underlying `[inv, resp]` interval nests strictly inside the
  requester's external `[inv, resp]` interval, so linearizability of the underlying dual-consumer
  history lifts directly to linearizability of the multi-consumer external history
  (`combining_preserves_linearizability`).
* Instantiating the wrapper with Algorithm 1 (`genericDualSystem wd`) and composing with
  Theorem 1 (`genericDEPQ_isLinearizable`) yields a linearizable multi-consumer DEPQ
  (`combinedGenericDEPQ_isLinearizable`).

## Main definitions

* `Papers.arxiv_2508_13399.DualLabel`, `Papers.arxiv_2508_13399.DualConsumerSystem`:
  transition-system interface for an underlying dual-consumer DEPQ.
* `Papers.arxiv_2508_13399.CombinerProcPhase`, `Papers.arxiv_2508_13399.CombiningState`,
  `Papers.arxiv_2508_13399.CombiningAction`, `Papers.arxiv_2508_13399.CombiningStep`,
  `Papers.arxiv_2508_13399.CombiningExec`: faithful operational model of the two-combiner
  CC-Synch wrapper (`C_min`, `C_max`).
* `Papers.arxiv_2508_13399.genericDualSystem`: Algorithm 1 (`GenericStep wd true`) viewed as a
  `DualConsumerSystem`.

## Main results

* `Papers.arxiv_2508_13399.combiningExec_dualConsumer`: at every configuration and each end `e`,
  at most one process is executing an `Extract(e)` on the underlying DEPQ.
* `Papers.arxiv_2508_13399.combining_preserves_linearizability`: if the underlying dual-consumer
  history of a `CombiningExec` is linearizable w.r.t. `depqSeqSpec Key`, then its multi-consumer
  external history is also linearizable w.r.t. `depqSeqSpec Key`.
* `Papers.arxiv_2508_13399.combinedGenericDEPQ_isLinearizable`: composing the Section 4
  two-combiner wrapper with Algorithm 1 (Theorem 1) yields a linearizable multi-consumer DEPQ.
-/

public section

namespace Papers.arxiv_2508_13399

open Cslib.Distributed.ConcurrentObjects

universe u

/-! ### 1. Underlying Dual-Consumer System Interface -/

/-- Transition label of an underlying dual-consumer DEPQ implementation. -/
inductive DualLabel (P Key Act : Type u) where
  /-- Process `p` invokes `op` on the underlying DEPQ. -/
  | inv (p : P) (op : DEPQOp Key)
  /-- Process `p` receives response `r` from the underlying DEPQ. -/
  | resp (p : P) (r : DEPQResp Key)
  /-- Internal atomic step `a` of the underlying DEPQ. -/
  | internal (a : Act)

/-- Transition-system interface for an underlying dual-consumer DEPQ implementation. -/
structure DualConsumerSystem (P Key : Type u) where
  /-- Internal state type of the underlying dual-consumer DEPQ. -/
  State : Type u
  /-- Internal action label type. -/
  Act : Type u
  /-- Initial state of the underlying DEPQ. -/
  init : State
  /-- Labeled atomic step relation. -/
  Step : State → DualLabel P Key Act → State → Prop

/-! ### 2. Two-Combiner CC-Synch Wrapper State Machine (`main.tex:677–726`) -/

/-- Per-process phase in the Section 4 two-combiner CC-Synch wrapper. -/
inductive CombinerProcPhase (Key : Type u) where
  /-- Process is idle externally and internally. -/
  | idle
  /-- Process invoked `Insert(k)` externally and is about to invoke the underlying DEPQ. -/
  | directInsertPending (k : Key)
  /-- Process is executing `Insert(k)` directly on the underlying DEPQ (lock-free). -/
  | directInsertActive (k : Key)
  /-- Underlying `Insert` completed with response `r`; ready to return externally. -/
  | directInsertDone (r : DEPQResp Key)
  /-- Process announced `Extract(e)` into FIFO queue `C_e` and is waiting to be combined. -/
  | enqueued (e : End)
  /-- Active combiner for `e` is currently executing this process's `Extract(e)` on `inner`. -/
  | combining (e : End)
  /-- Combiner finished this process's `Extract(e)` with response `r`; ready to return. -/
  | serviced (e : End) (r : DEPQResp Key)

/-- Global configuration of the two-combiner CC-Synch wrapper over an underlying system `S`. -/
structure CombiningState (P Key S : Type u) where
  /-- Underlying dual-consumer DEPQ state. -/
  inner : S
  /-- History of invocation/response events on the underlying dual-consumer DEPQ. -/
  innerHist : History P (fun _ : Unit => DEPQOp Key) (fun _ : Unit => DEPQResp Key)
  /-- External multi-consumer DEPQ history. -/
  extHist : History P (fun _ : Unit => DEPQOp Key) (fun _ : Unit => DEPQResp Key)
  /-- Per-process wrapper phase. -/
  procPhase : P → CombinerProcPhase Key
  /-- FIFO request queues for `C_min` (`queue .min`) and `C_max` (`queue .max`). -/
  queue : End → List P
  /-- Active combiner at each end: `none` (unlocked), `some (c, none)` (`c` holds combiner lock
  between requests), or `some (c, some q)` (`c` is currently executing `q`'s `Extract`). -/
  combiner : End → Option (P × Option P)

/-- Initial state of the two-combiner CC-Synch wrapper over `sys`. -/
@[expose]
def combiningInit {P Key : Type u} (sys : DualConsumerSystem P Key) :
    CombiningState P Key sys.State where
  inner := sys.init
  innerHist := []
  extHist := []
  procPhase := fun _ => .idle
  queue := fun _ => []
  combiner := fun _ => none

@[simp] theorem combiningInit_inner {P Key : Type u} (sys : DualConsumerSystem P Key) :
    (combiningInit sys).inner = sys.init := rfl
@[simp] theorem combiningInit_innerHist {P Key : Type u} (sys : DualConsumerSystem P Key) :
    (combiningInit sys).innerHist = [] := rfl
@[simp] theorem combiningInit_extHist {P Key : Type u} (sys : DualConsumerSystem P Key) :
    (combiningInit sys).extHist = [] := rfl
@[simp] theorem combiningInit_procPhase {P Key : Type u} (sys : DualConsumerSystem P Key) (p : P) :
    (combiningInit sys).procPhase p = .idle := rfl
@[simp] theorem combiningInit_queue {P Key : Type u} (sys : DualConsumerSystem P Key) (e : End) :
    (combiningInit sys).queue e = [] := rfl
@[simp] theorem combiningInit_combiner {P Key : Type u} (sys : DualConsumerSystem P Key) (e : End) :
    (combiningInit sys).combiner e = none := rfl

/-- Atomic actions of the two-combiner CC-Synch wrapper. -/
inductive CombiningAction (P Key Act : Type u) where
  | extInvokeInsert (p : P) (k : Key)
  | innerInvokeInsert (p : P) (k : Key)
  | innerRetInsert (p : P) (r : DEPQResp Key)
  | extRetInsert (p : P) (r : DEPQResp Key)
  | extInvokeExtract (p : P) (e : End)
  | acquireCombiner (c : P) (e : End)
  | beginCombineExtract (c q : P) (e : End)
  | finishCombineExtract (c q : P) (e : End) (r : DEPQResp Key)
  | releaseCombiner (c : P) (e : End)
  | extRetExtract (p : P) (e : End) (r : DEPQResp Key)
  | innerInternal (a : Act)

/-- Atomic step relation of the two-combiner CC-Synch wrapper (`main.tex:677–726`). -/
inductive CombiningStep {P Key : Type u} [DecidableEq P] (sys : DualConsumerSystem P Key) :
    CombiningState P Key sys.State → CombiningAction P Key sys.Act →
      CombiningState P Key sys.State → Prop where
  /-- Process `p` invokes `Insert(k)` externally without acquiring any lock. -/
  | extInvokeInsert (s : CombiningState P Key sys.State) (p : P) (k : Key)
      (hph : s.procPhase p = .idle) :
      CombiningStep sys s (.extInvokeInsert p k)
        { s with
          extHist := s.extHist ++ [.inv p () (.insert k)]
          procPhase := Function.update s.procPhase p (.directInsertPending k) }
  /-- Process `p` invokes `Insert(k)` on the underlying DEPQ directly. -/
  | innerInvokeInsert (s : CombiningState P Key sys.State) (p : P) (k : Key) (inner' : sys.State)
      (hph : s.procPhase p = .directInsertPending k)
      (hstep : sys.Step s.inner (.inv p (.insert k)) inner') :
      CombiningStep sys s (.innerInvokeInsert p k)
        { s with
          inner := inner'
          innerHist := s.innerHist ++ [.inv p () (.insert k)]
          procPhase := Function.update s.procPhase p (.directInsertActive k) }
  /-- Process `p`'s direct `Insert` completes on the underlying DEPQ. -/
  | innerRetInsert (s : CombiningState P Key sys.State) (p : P) (k : Key) (r : DEPQResp Key)
      (inner' : sys.State)
      (hph : s.procPhase p = .directInsertActive k)
      (hstep : sys.Step s.inner (.resp p r) inner') :
      CombiningStep sys s (.innerRetInsert p r)
        { s with
          inner := inner'
          innerHist := s.innerHist ++ [.resp p () r]
          procPhase := Function.update s.procPhase p (.directInsertDone r) }
  /-- Process `p` returns externally from its direct `Insert`. -/
  | extRetInsert (s : CombiningState P Key sys.State) (p : P) (r : DEPQResp Key)
      (hph : s.procPhase p = .directInsertDone r) :
      CombiningStep sys s (.extRetInsert p r)
        { s with
          extHist := s.extHist ++ [.resp p () r]
          procPhase := Function.update s.procPhase p .idle }
  /-- Process `p` invokes `Extract(e)` externally and appends itself to FIFO queue `C_e`. -/
  | extInvokeExtract (s : CombiningState P Key sys.State) (p : P) (e : End)
      (hph : s.procPhase p = .idle) :
      CombiningStep sys s (.extInvokeExtract p e)
        { s with
          extHist := s.extHist ++ [.inv p () (.extract e)]
          procPhase := Function.update s.procPhase p (.enqueued e)
          queue := Function.update s.queue e (s.queue e ++ [p]) }
  /-- Head process `c` of `C_e` acquires the combiner role for end `e` (CC-Synch). -/
  | acquireCombiner (s : CombiningState P Key sys.State) (c : P) (e : End) (rest : List P)
      (hcomb : s.combiner e = none)
      (hq : s.queue e = c :: rest) :
      CombiningStep sys s (.acquireCombiner c e)
        { s with combiner := Function.update s.combiner e (some (c, none)) }
  /-- Combiner `c` dequeues the next waiting requester `q` from `C_e` and invokes `Extract(e)` on
  the underlying dual-consumer DEPQ on `q`'s behalf. -/
  | beginCombineExtract (s : CombiningState P Key sys.State) (c q : P) (e : End) (rest : List P)
      (inner' : sys.State)
      (hcomb : s.combiner e = some (c, none))
      (hq : s.queue e = q :: rest)
      (hph : s.procPhase q = .enqueued e)
      (hstep : sys.Step s.inner (.inv q (.extract e)) inner') :
      CombiningStep sys s (.beginCombineExtract c q e)
        { s with
          inner := inner'
          innerHist := s.innerHist ++ [.inv q () (.extract e)]
          procPhase := Function.update s.procPhase q (.combining e)
          queue := Function.update s.queue e rest
          combiner := Function.update s.combiner e (some (c, some q)) }
  /-- Combiner `c` finishes executing `q`'s `Extract(e)` on the underlying DEPQ and writes the
  response `r` back for `q`. -/
  | finishCombineExtract (s : CombiningState P Key sys.State) (c q : P) (e : End)
      (r : DEPQResp Key) (inner' : sys.State)
      (hcomb : s.combiner e = some (c, some q))
      (hph : s.procPhase q = .combining e)
      (hstep : sys.Step s.inner (.resp q r) inner') :
      CombiningStep sys s (.finishCombineExtract c q e r)
        { s with
          inner := inner'
          innerHist := s.innerHist ++ [.resp q () r]
          procPhase := Function.update s.procPhase q (.serviced e r)
          combiner := Function.update s.combiner e (some (c, none)) }
  /-- Combiner `c` finishes its batch and releases the combiner lock for end `e`. -/
  | releaseCombiner (s : CombiningState P Key sys.State) (c : P) (e : End)
      (hcomb : s.combiner e = some (c, none)) :
      CombiningStep sys s (.releaseCombiner c e)
        { s with combiner := Function.update s.combiner e none }
  /-- Waiting process `p` observes response `r` stored by the combiner and returns externally. -/
  | extRetExtract (s : CombiningState P Key sys.State) (p : P) (e : End) (r : DEPQResp Key)
      (hph : s.procPhase p = .serviced e r) :
      CombiningStep sys s (.extRetExtract p e r)
        { s with
          extHist := s.extHist ++ [.resp p () r]
          procPhase := Function.update s.procPhase p .idle }
  /-- Internal step of the underlying dual-consumer DEPQ. -/
  | innerInternal (s : CombiningState P Key sys.State) (a : sys.Act) (inner' : sys.State)
      (hstep : sys.Step s.inner (.internal a) inner') :
      CombiningStep sys s (.innerInternal a) { s with inner := inner' }

/-- Finite execution of the Section 4 two-combiner CC-Synch wrapper over `sys`. -/
structure CombiningExec {P Key : Type u} [DecidableEq P] (sys : DualConsumerSystem P Key) where
  /-- Number of atomic steps. -/
  len : ℕ
  /-- Sequence of global configurations. -/
  states : Fin (len + 1) → CombiningState P Key sys.State
  /-- Sequence of atomic actions. -/
  actions : Fin len → CombiningAction P Key sys.Act
  /-- Execution starts from `combiningInit sys`. -/
  init_eq : states ⟨0, Nat.zero_lt_succ len⟩ = combiningInit sys
  /-- Every transition is a valid `CombiningStep`. -/
  valid : ∀ t : Fin len,
    CombiningStep sys (states ⟨t.1, Nat.lt_succ_of_lt t.2⟩) (actions t)
      (states ⟨t.1 + 1, Nat.succ_lt_succ t.2⟩)

private theorem isSequential_append_inv {P : Type u} {Op Resp : Unit → Type u}
    {S : History P Op Resp} (hseq : History.IsSequential S) (hev : S.length % 2 = 0)
    (p : P) (op : Op ()) :
    History.IsSequential (S ++ [.inv p () op]) := by
  obtain ⟨cs, rfl⟩ := History.exists_calls_of_isSequential_even hseq hev
  clear hseq hev
  induction cs with
  | nil => trivial
  | cons c rest ih =>
    simp only [List.flatMap_cons, OpCall.toEvents, List.cons_append, List.nil_append]
    exact ⟨rfl, rfl, ih⟩

namespace CombiningExec

variable {P Key : Type u} [DecidableEq P] {sys : DualConsumerSystem P Key}

/-- Final global configuration of `exec`. -/
@[expose]
def finalState (exec : CombiningExec sys) : CombiningState P Key sys.State :=
  exec.states ⟨exec.len, Nat.lt_succ_self exec.len⟩

theorem finalState_eq_states_last (exec : CombiningExec sys) :
    exec.finalState = exec.states ⟨exec.len, Nat.lt_succ_self exec.len⟩ := rfl

/-! ### 3. Dual-Consumer Invariant & Per-Process History Coupling -/

/-- Combined state invariant tracking dual-consumer exclusivity on `inner` and the exact
per-process coupling between `extHist` and `innerHist`. -/
private structure StateInv (s : CombiningState P Key sys.State) : Prop where
  combiner_match : ∀ e q, s.procPhase q = .combining e ↔ ∃ c, s.combiner e = some (c, some q)
  hist_rel : ∀ p,
    match s.procPhase p with
    | .idle =>
      History.IsSequential (History.procSubhistory s.innerHist p) ∧
      (History.procSubhistory s.innerHist p).length % 2 = 0 ∧
      History.procSubhistory s.extHist p = History.procSubhistory s.innerHist p
    | .directInsertPending k =>
      History.IsSequential (History.procSubhistory s.innerHist p) ∧
      (History.procSubhistory s.innerHist p).length % 2 = 0 ∧
      History.procSubhistory s.extHist p =
        History.procSubhistory s.innerHist p ++ [.inv p () (.insert k)]
    | .directInsertActive k =>
      ∃ base, History.IsSequential base ∧ base.length % 2 = 0 ∧
      History.procSubhistory s.innerHist p = base ++ [.inv p () (.insert k)] ∧
      History.procSubhistory s.extHist p = base ++ [.inv p () (.insert k)]
    | .directInsertDone r =>
      ∃ base op, History.IsSequential base ∧ base.length % 2 = 0 ∧
      History.procSubhistory s.extHist p = base ++ [.inv p () op] ∧
      History.procSubhistory s.innerHist p = base ++ [.inv p () op, .resp p () r]
    | .enqueued e =>
      History.IsSequential (History.procSubhistory s.innerHist p) ∧
      (History.procSubhistory s.innerHist p).length % 2 = 0 ∧
      History.procSubhistory s.extHist p =
        History.procSubhistory s.innerHist p ++ [.inv p () (.extract e)]
    | .combining e =>
      ∃ base, History.IsSequential base ∧ base.length % 2 = 0 ∧
      History.procSubhistory s.innerHist p = base ++ [.inv p () (.extract e)] ∧
      History.procSubhistory s.extHist p = base ++ [.inv p () (.extract e)]
    | .serviced e r =>
      ∃ base, History.IsSequential base ∧ base.length % 2 = 0 ∧
      History.procSubhistory s.extHist p = base ++ [.inv p () (.extract e)] ∧
      History.procSubhistory s.innerHist p = base ++ [.inv p () (.extract e), .resp p () r]

private theorem stateInv_init : StateInv (combiningInit sys) where
  combiner_match e q := by simp [combiningInit]
  hist_rel p := by simp [combiningInit, History.IsSequential]

private theorem stateInv_step {s s' : CombiningState P Key sys.State}
    {a : CombiningAction P Key sys.Act}
    (hstep : CombiningStep sys s a s') (hinv : StateInv s) : StateInv s' := by
  cases hstep with
  | extInvokeInsert p k hph =>
    refine ⟨fun e q => ?_, fun r => ?_⟩
    · by_cases hr : q = p
      · subst hr; simp only [Function.update_self, reduceCtorEq, false_iff]
        intro h; have := (hinv.combiner_match e q).mpr h; rw [hph] at this; nomatch this
      · simp only [Function.update_of_ne hr]; exact hinv.combiner_match e q
    · by_cases hr : r = p
      · subst hr
        have h := hinv.hist_rel r; rw [hph] at h
        obtain ⟨hseq, hev, heq⟩ := h
        simp only [Function.update_self, History.procSubhistory_append, History.procSubhistory_cons,
          History.procSubhistory_nil, Event.proc_inv, ↓reduceIte, heq]
        exact ⟨hseq, hev, trivial⟩
      · have h := hinv.hist_rel r
        simp only [Function.update_of_ne hr, History.procSubhistory_append,
          History.procSubhistory_cons, History.procSubhistory_nil, Event.proc_inv,
          Ne.symm hr, ↓reduceIte, List.append_nil]
        exact h
  | innerInvokeInsert p k inner' hph _ =>
    refine ⟨fun e q => ?_, fun r => ?_⟩
    · by_cases hr : q = p
      · subst hr; simp only [Function.update_self, reduceCtorEq, false_iff]
        intro h; have := (hinv.combiner_match e q).mpr h; rw [hph] at this; nomatch this
      · simp only [Function.update_of_ne hr]; exact hinv.combiner_match e q
    · by_cases hr : r = p
      · subst hr
        have h := hinv.hist_rel r; rw [hph] at h
        obtain ⟨hseq, hev, heq⟩ := h
        simp only [Function.update_self, History.procSubhistory_append, History.procSubhistory_cons,
          History.procSubhistory_nil, Event.proc_inv, ↓reduceIte]
        exact ⟨History.procSubhistory s.innerHist r, hseq, hev, rfl, heq⟩
      · have h := hinv.hist_rel r
        simp only [Function.update_of_ne hr, History.procSubhistory_append,
          History.procSubhistory_cons, History.procSubhistory_nil, Event.proc_inv,
          Ne.symm hr, ↓reduceIte, List.append_nil]
        exact h
  | innerRetInsert p k resp inner' hph _ =>
    refine ⟨fun e q => ?_, fun r => ?_⟩
    · by_cases hr : q = p
      · subst hr; simp only [Function.update_self, reduceCtorEq, false_iff]
        intro h; have := (hinv.combiner_match e q).mpr h; rw [hph] at this; nomatch this
      · simp only [Function.update_of_ne hr]; exact hinv.combiner_match e q
    · by_cases hr : r = p
      · subst hr
        have h := hinv.hist_rel r; rw [hph] at h
        obtain ⟨base, hseq, hev, hin, hex⟩ := h
        simp only [Function.update_self, History.procSubhistory_append, History.procSubhistory_cons,
          History.procSubhistory_nil, Event.proc_resp, ↓reduceIte, hin, List.append_assoc,
          List.singleton_append]
        exact ⟨base, .insert k, hseq, hev, hex, rfl⟩
      · have h := hinv.hist_rel r
        simp only [Function.update_of_ne hr, History.procSubhistory_append,
          History.procSubhistory_cons, History.procSubhistory_nil, Event.proc_resp,
          Ne.symm hr, ↓reduceIte, List.append_nil]
        exact h
  | extRetInsert p resp hph =>
    refine ⟨fun e q => ?_, fun r => ?_⟩
    · by_cases hr : q = p
      · subst hr; simp only [Function.update_self, reduceCtorEq, false_iff]
        intro h; have := (hinv.combiner_match e q).mpr h; rw [hph] at this; nomatch this
      · simp only [Function.update_of_ne hr]; exact hinv.combiner_match e q
    · by_cases hr : r = p
      · subst hr
        have h := hinv.hist_rel r; rw [hph] at h
        obtain ⟨base, op, hseq, hev, hex, hin⟩ := h
        simp only [Function.update_self, History.procSubhistory_append, History.procSubhistory_cons,
          History.procSubhistory_nil, Event.proc_resp, ↓reduceIte, hex, hin, List.append_assoc,
          List.singleton_append]
        exact ⟨History.isSequential_append_pair hseq hev r () op resp,
          by simp only [List.length_append, List.length_cons, List.length_nil]; omega, trivial⟩
      · have h := hinv.hist_rel r
        simp only [Function.update_of_ne hr, History.procSubhistory_append,
          History.procSubhistory_cons, History.procSubhistory_nil, Event.proc_resp,
          Ne.symm hr, ↓reduceIte, List.append_nil]
        exact h
  | extInvokeExtract p e hph =>
    refine ⟨fun d q => ?_, fun r => ?_⟩
    · by_cases hr : q = p
      · subst hr; simp only [Function.update_self, reduceCtorEq, false_iff]
        intro h; have := (hinv.combiner_match d q).mpr h; rw [hph] at this; nomatch this
      · simp only [Function.update_of_ne hr]; exact hinv.combiner_match d q
    · by_cases hr : r = p
      · subst hr
        have h := hinv.hist_rel r; rw [hph] at h
        obtain ⟨hseq, hev, heq⟩ := h
        simp only [Function.update_self, History.procSubhistory_append, History.procSubhistory_cons,
          History.procSubhistory_nil, Event.proc_inv, ↓reduceIte, heq]
        exact ⟨hseq, hev, trivial⟩
      · have h := hinv.hist_rel r
        simp only [Function.update_of_ne hr, History.procSubhistory_append,
          History.procSubhistory_cons, History.procSubhistory_nil, Event.proc_inv,
          Ne.symm hr, ↓reduceIte, List.append_nil]
        exact h
  | acquireCombiner c e rest hcomb _ =>
    refine ⟨fun d q => ?_, hinv.hist_rel⟩
    by_cases hd : d = e
    · subst hd
      simp only [Function.update_self, Option.some.injEq, Prod.mk.injEq, reduceCtorEq, and_false,
        exists_false, iff_false]
      intro hq; obtain ⟨c', hc'⟩ := (hinv.combiner_match d q).mp hq
      rw [hcomb] at hc'; nomatch hc'
    · simp only [Function.update_of_ne hd]; exact hinv.combiner_match d q
  | beginCombineExtract c q e rest inner' hcomb _ hph _ =>
    refine ⟨fun d r => ?_, fun r => ?_⟩
    · by_cases hd : d = e
      · subst hd
        simp only [Function.update_self, Option.some.injEq, Prod.mk.injEq, exists_eq_left']
        by_cases hr : r = q
        · subst hr; simp [Function.update_self]
        · simp only [Function.update_of_ne hr, Ne.symm hr, iff_false]
          intro hrc; obtain ⟨c', hc'⟩ := (hinv.combiner_match d r).mp hrc
          rw [hcomb] at hc'; cases hc'
      · simp only [Function.update_of_ne hd]
        by_cases hr : r = q
        · subst hr
          simp only [Function.update_self, CombinerProcPhase.combining.injEq, Ne.symm hd, false_iff]
          intro hc; have := (hinv.combiner_match d r).mpr hc; rw [hph] at this; nomatch this
        · simp only [Function.update_of_ne hr]; exact hinv.combiner_match d r
    · by_cases hr : r = q
      · subst hr
        have h := hinv.hist_rel r; rw [hph] at h
        obtain ⟨hseq, hev, heq⟩ := h
        simp only [Function.update_self, History.procSubhistory_append, History.procSubhistory_cons,
          History.procSubhistory_nil, Event.proc_inv, ↓reduceIte]
        exact ⟨History.procSubhistory s.innerHist r, hseq, hev, rfl, heq⟩
      · have h := hinv.hist_rel r
        simp only [Function.update_of_ne hr, History.procSubhistory_append,
          History.procSubhistory_cons, History.procSubhistory_nil, Event.proc_inv,
          Ne.symm hr, ↓reduceIte, List.append_nil]
        exact h
  | finishCombineExtract c q e resp inner' hcomb hph _ =>
    refine ⟨fun d r => ?_, fun r => ?_⟩
    · by_cases hd : d = e
      · subst hd
        simp only [Function.update_self, Option.some.injEq, Prod.mk.injEq, reduceCtorEq, and_false,
          exists_false, iff_false]
        by_cases hr : r = q
        · subst hr; simp [Function.update_self]
        · simp only [Function.update_of_ne hr]
          intro hrc; obtain ⟨c', hc'⟩ := (hinv.combiner_match d r).mp hrc
          rw [hcomb] at hc'; cases hc'; exact hr rfl
      · simp only [Function.update_of_ne hd]
        by_cases hr : r = q
        · subst hr; simp only [Function.update_self, reduceCtorEq, false_iff]
          intro hc; have := (hinv.combiner_match d r).mpr hc
          rw [hph] at this; cases this; exact hd rfl
        · simp only [Function.update_of_ne hr]; exact hinv.combiner_match d r
    · by_cases hr : r = q
      · subst hr
        have h := hinv.hist_rel r; rw [hph] at h
        obtain ⟨base, hseq, hev, hin, hex⟩ := h
        simp only [Function.update_self, History.procSubhistory_append, History.procSubhistory_cons,
          History.procSubhistory_nil, Event.proc_resp, ↓reduceIte, hin, List.append_assoc,
          List.singleton_append]
        exact ⟨base, hseq, hev, hex, rfl⟩
      · have h := hinv.hist_rel r
        simp only [Function.update_of_ne hr, History.procSubhistory_append,
          History.procSubhistory_cons, History.procSubhistory_nil, Event.proc_resp,
          Ne.symm hr, ↓reduceIte, List.append_nil]
        exact h
  | releaseCombiner c e hcomb =>
    refine ⟨fun d q => ?_, hinv.hist_rel⟩
    by_cases hd : d = e
    · subst hd
      simp only [Function.update_self, reduceCtorEq, exists_false, iff_false]
      intro hq; obtain ⟨c', hc'⟩ := (hinv.combiner_match d q).mp hq
      rw [hcomb] at hc'; cases hc'
    · simp only [Function.update_of_ne hd]; exact hinv.combiner_match d q
  | extRetExtract p e resp hph =>
    refine ⟨fun d q => ?_, fun r => ?_⟩
    · by_cases hr : q = p
      · subst hr; simp only [Function.update_self, reduceCtorEq, false_iff]
        intro h; have := (hinv.combiner_match d q).mpr h; rw [hph] at this; nomatch this
      · simp only [Function.update_of_ne hr]; exact hinv.combiner_match d q
    · by_cases hr : r = p
      · subst hr
        have h := hinv.hist_rel r; rw [hph] at h
        obtain ⟨base, hseq, hev, hex, hin⟩ := h
        simp only [Function.update_self, History.procSubhistory_append, History.procSubhistory_cons,
          History.procSubhistory_nil, Event.proc_resp, ↓reduceIte, hex, hin, List.append_assoc,
          List.singleton_append]
        exact ⟨History.isSequential_append_pair hseq hev r () (.extract e) resp,
          by simp only [List.length_append, List.length_cons, List.length_nil]; omega, trivial⟩
      · have h := hinv.hist_rel r
        simp only [Function.update_of_ne hr, History.procSubhistory_append,
          History.procSubhistory_cons, History.procSubhistory_nil, Event.proc_resp,
          Ne.symm hr, ↓reduceIte, List.append_nil]
        exact h
  | innerInternal a inner' _ =>
    exact ⟨hinv.combiner_match, hinv.hist_rel⟩

private theorem stateInv_at (exec : CombiningExec sys) (t : Fin (exec.len + 1)) :
    StateInv (exec.states t) := by
  rcases t with ⟨n, hn⟩
  induction n with
  | zero => exact exec.init_eq ▸ stateInv_init
  | succ k ih =>
    have hk : k < exec.len := Nat.lt_of_succ_lt_succ hn
    exact stateInv_step (exec.valid ⟨k, hk⟩) (ih (Nat.lt_succ_of_lt hk))

/-- **Section 4 Dual-Consumer Enforcement (`main.tex:712–716`)**: in every reachable configuration
of the two-combiner CC-Synch wrapper, at most one process is executing an `Extract(e)` on the
underlying DEPQ for each end `e`. -/
theorem combiningExec_dualConsumer (exec : CombiningExec sys) (t : Fin (exec.len + 1))
    (e : End) {p q : P}
    (hp : (exec.states t).procPhase p = .combining e)
    (hq : (exec.states t).procPhase q = .combining e) : p = q := by
  obtain ⟨c₁, h₁⟩ := ((exec.stateInv_at t).combiner_match e p).mp hp
  obtain ⟨c₂, h₂⟩ := ((exec.stateInv_at t).combiner_match e q).mp hq
  rw [h₁] at h₂; cases h₂; rfl

/-! ### 4. Prefix Monotonicity & Interval-Nesting Linearizability Preservation -/

private theorem hist_prefix_step {s s' : CombiningState P Key sys.State}
    {a : CombiningAction P Key sys.Act} (h : CombiningStep sys s a s') :
    s.extHist <+: s'.extHist ∧ s.innerHist <+: s'.innerHist := by
  cases h <;> exact ⟨by first | exact List.prefix_refl _ | exact List.prefix_append _ _,
    by first | exact List.prefix_refl _ | exact List.prefix_append _ _⟩

private theorem hist_prefix_mono (exec : CombiningExec sys) {t₁ t₂ : Fin (exec.len + 1)}
    (hle : t₁.1 ≤ t₂.1) :
    (exec.states t₁).extHist <+: (exec.states t₂).extHist ∧
    (exec.states t₁).innerHist <+: (exec.states t₂).innerHist := by
  rcases t₁ with ⟨i, hi⟩
  rcases t₂ with ⟨j, hj⟩
  dsimp only at hle ⊢
  induction j with
  | zero =>
    have : i = 0 := by omega
    subst this; exact ⟨List.prefix_refl _, List.prefix_refl _⟩
  | succ k ih =>
    rcases Nat.eq_or_lt_of_le hle with rfl | hlt
    · exact ⟨List.prefix_refl _, List.prefix_refl _⟩
    · have hk : k < exec.len := Nat.lt_of_succ_lt_succ hj
      obtain ⟨h1, h2⟩ := ih (Nat.lt_succ_of_lt hk) (Nat.le_of_lt_succ hlt)
      obtain ⟨h1', h2'⟩ := hist_prefix_step (exec.valid ⟨k, hk⟩)
      exact ⟨h1.trans h1', h2.trans h2'⟩

private theorem innerHist_wellFormed (exec : CombiningExec sys) (t : Fin (exec.len + 1)) :
    History.WellFormed (exec.states t).innerHist := by
  intro p
  have h := (exec.stateInv_at t).hist_rel p
  cases hph : (exec.states t).procPhase p with
  | idle | directInsertPending _ | enqueued _ => rw [hph] at h; exact h.1
  | directInsertActive k =>
    rw [hph] at h; obtain ⟨base, hseq, hev, hin, _⟩ := h
    rw [hin]; exact isSequential_append_inv hseq hev p (.insert k)
  | combining e =>
    rw [hph] at h; obtain ⟨base, hseq, hev, hin, _⟩ := h
    rw [hin]; exact isSequential_append_inv hseq hev p (.extract e)
  | directInsertDone r =>
    rw [hph] at h; obtain ⟨base, op, hseq, hev, _, hin⟩ := h
    rw [hin]; exact History.isSequential_append_pair hseq hev p () op r
  | serviced e r =>
    rw [hph] at h; obtain ⟨base, hseq, hev, _, hin⟩ := h
    rw [hin]; exact History.isSequential_append_pair hseq hev p () (.extract e) r

private theorem extHist_wellFormed (exec : CombiningExec sys) (t : Fin (exec.len + 1)) :
    History.WellFormed (exec.states t).extHist := by
  intro p
  have h := (exec.stateInv_at t).hist_rel p
  cases hph : (exec.states t).procPhase p with
  | idle => rw [hph] at h; rw [h.2.2]; exact h.1
  | directInsertPending k =>
    rw [hph] at h; rw [h.2.2]; exact isSequential_append_inv h.1 h.2.1 p (.insert k)
  | enqueued e =>
    rw [hph] at h; rw [h.2.2]; exact isSequential_append_inv h.1 h.2.1 p (.extract e)
  | directInsertActive k =>
    rw [hph] at h; obtain ⟨base, hseq, hev, _, hex⟩ := h
    rw [hex]; exact isSequential_append_inv hseq hev p (.insert k)
  | combining e =>
    rw [hph] at h; obtain ⟨base, hseq, hev, _, hex⟩ := h
    rw [hex]; exact isSequential_append_inv hseq hev p (.extract e)
  | directInsertDone _ =>
    rw [hph] at h; obtain ⟨base, op, hseq, hev, hex, _⟩ := h
    rw [hex]; exact isSequential_append_inv hseq hev p op
  | serviced e _ =>
    rw [hph] at h; obtain ⟨base, hseq, hev, hex, _⟩ := h
    rw [hex]; exact isSequential_append_inv hseq hev p (.extract e)

/-- Find the unique step where a monotone Boolean predicate on `Fin (n + 1)` first becomes true. -/
private theorem exists_first_fin {n : ℕ} (P : Fin (n + 1) → Prop)
    (h0 : ¬ P ⟨0, Nat.zero_lt_succ n⟩) (hN : P ⟨n, Nat.lt_succ_self n⟩) :
    ∃ t : Fin n, ¬ P ⟨t.1, Nat.lt_succ_of_lt t.2⟩ ∧ P ⟨t.1 + 1, Nat.succ_lt_succ t.2⟩ := by
  classical
  have aux : ∀ k (hk : k ≤ n), P ⟨k, Nat.lt_succ_of_le hk⟩ →
      ∃ t : Fin n, t.1 < k ∧ ¬ P ⟨t.1, Nat.lt_succ_of_lt t.2⟩ ∧
        P ⟨t.1 + 1, Nat.succ_lt_succ t.2⟩ := by
    intro k
    induction k with
    | zero => intro _ hP; exact absurd hP h0
    | succ m ih =>
      intro hm hP
      by_cases hPm : P ⟨m, Nat.lt_succ_of_le (Nat.le_of_succ_le hm)⟩
      · obtain ⟨t, hlt, h1, h2⟩ := ih (Nat.le_of_succ_le hm) hPm
        exact ⟨t, Nat.lt_succ_of_lt hlt, h1, h2⟩
      · exact ⟨⟨m, hm⟩, Nat.lt_succ_self m, hPm, hP⟩
  obtain ⟨t, _, h1, h2⟩ := aux n (le_refl n) hN
  exact ⟨t, h1, h2⟩

private theorem step_extHist_len_le {s s' : CombiningState P Key sys.State}
    {a : CombiningAction P Key sys.Act} (h : CombiningStep sys s a s') :
    s'.extHist.length ≤ s.extHist.length + 1 := by
  cases h <;> simp

private theorem step_extHist_resp_implies_inner {s s' : CombiningState P Key sys.State}
    {a : CombiningAction P Key sys.Act} (h : CombiningStep sys s a s') (hinv : StateInv s)
    {e₀ : OpId P}
    (hno : ¬ (2 * e₀.idx + 1 < (History.procSubhistory s.extHist e₀.proc).length))
    (hyes : 2 * e₀.idx + 1 < (History.procSubhistory s'.extHist e₀.proc).length) :
    2 * e₀.idx + 1 < (History.procSubhistory s.innerHist e₀.proc).length := by
  have hrel := hinv.hist_rel e₀.proc
  cases h with
  | extRetInsert p r hph =>
    by_cases hp : p = e₀.proc
    · subst hp; rw [hph] at hrel
      obtain ⟨base, op, _, _, hex, hin⟩ := hrel
      simp only [History.procSubhistory_append, History.procSubhistory_cons,
        History.procSubhistory_nil, Event.proc_resp, ↓reduceIte, hex, List.length_append,
        List.length_singleton] at hyes
      rw [hin]; simp only [List.length_append, List.length_cons, List.length_nil]; omega
    · exfalso
      simp only [History.procSubhistory_append, History.procSubhistory_cons,
        History.procSubhistory_nil, Event.proc_resp, hp, ↓reduceIte, List.append_nil] at hyes
      exact hno hyes
  | extRetExtract p e r hph =>
    by_cases hp : p = e₀.proc
    · subst hp; rw [hph] at hrel
      obtain ⟨base, _, _, hex, hin⟩ := hrel
      simp only [History.procSubhistory_append, History.procSubhistory_cons,
        History.procSubhistory_nil, Event.proc_resp, ↓reduceIte, hex, List.length_append,
        List.length_singleton] at hyes
      rw [hin]; simp only [List.length_append, List.length_cons, List.length_nil]; omega
    · exfalso
      simp only [History.procSubhistory_append, History.procSubhistory_cons,
        History.procSubhistory_nil, Event.proc_resp, hp, ↓reduceIte, List.append_nil] at hyes
      exact hno hyes
  | extInvokeInsert p k hph =>
    exfalso
    by_cases hp : p = e₀.proc
    · subst hp; rw [hph] at hrel
      obtain ⟨_, hev, heq⟩ := hrel
      simp only [History.procSubhistory_append, History.procSubhistory_cons,
        History.procSubhistory_nil, Event.proc_inv, ↓reduceIte, List.length_append,
        List.length_singleton] at hyes
      rw [heq] at hno hyes
      omega
    · simp only [History.procSubhistory_append, History.procSubhistory_cons,
        History.procSubhistory_nil, Event.proc_inv, hp, ↓reduceIte, List.append_nil] at hyes
      exact hno hyes
  | extInvokeExtract p e hph =>
    exfalso
    by_cases hp : p = e₀.proc
    · subst hp; rw [hph] at hrel
      obtain ⟨_, hev, heq⟩ := hrel
      simp only [History.procSubhistory_append, History.procSubhistory_cons,
        History.procSubhistory_nil, Event.proc_inv, ↓reduceIte, List.length_append,
        List.length_singleton] at hyes
      rw [heq] at hno hyes
      omega
    · simp only [History.procSubhistory_append, History.procSubhistory_cons,
        History.procSubhistory_nil, Event.proc_inv, hp, ↓reduceIte, List.append_nil] at hyes
      exact hno hyes
  | innerInvokeInsert _ _ _ _ _ | innerRetInsert _ _ _ _ _ _ | acquireCombiner _ _ _ _ _
  | beginCombineExtract _ _ _ _ _ _ _ _ _ | finishCombineExtract _ _ _ _ _ _ _ _
  | releaseCombiner _ _ _ | innerInternal _ _ _ =>
    exact absurd hyes hno

private theorem step_extHist_inv_implies_not_inner {s s' : CombiningState P Key sys.State}
    {a : CombiningAction P Key sys.Act} (h : CombiningStep sys s a s') (hinv : StateInv s)
    {e₁ : OpId P}
    (hno : ¬ (2 * e₁.idx < (History.procSubhistory s.extHist e₁.proc).length))
    (hyes : 2 * e₁.idx < (History.procSubhistory s'.extHist e₁.proc).length) :
    ¬ (2 * e₁.idx < (History.procSubhistory s.innerHist e₁.proc).length) := by
  have hrel := hinv.hist_rel e₁.proc
  cases h with
  | extInvokeInsert p k hph =>
    by_cases hp : p = e₁.proc
    · subst hp; rw [hph] at hrel; rw [← hrel.2.2]; exact hno
    · exfalso
      simp only [History.procSubhistory_append, History.procSubhistory_cons,
        History.procSubhistory_nil, Event.proc_inv, hp, ↓reduceIte, List.append_nil] at hyes
      exact hno hyes
  | extInvokeExtract p e hph =>
    by_cases hp : p = e₁.proc
    · subst hp; rw [hph] at hrel; rw [← hrel.2.2]; exact hno
    · exfalso
      simp only [History.procSubhistory_append, History.procSubhistory_cons,
        History.procSubhistory_nil, Event.proc_inv, hp, ↓reduceIte, List.append_nil] at hyes
      exact hno hyes
  | extRetInsert p r hph =>
    exfalso
    by_cases hp : p = e₁.proc
    · subst hp; rw [hph] at hrel
      obtain ⟨base, op, _, hev, hex, _⟩ := hrel
      simp only [History.procSubhistory_append, History.procSubhistory_cons,
        History.procSubhistory_nil, Event.proc_resp, ↓reduceIte, List.length_append,
        List.length_singleton] at hyes
      rw [hex] at hno hyes
      simp only [List.length_append, List.length_singleton] at hno hyes
      omega
    · simp only [History.procSubhistory_append, History.procSubhistory_cons,
        History.procSubhistory_nil, Event.proc_resp, hp, ↓reduceIte, List.append_nil] at hyes
      exact hno hyes
  | extRetExtract p e r hph =>
    exfalso
    by_cases hp : p = e₁.proc
    · subst hp; rw [hph] at hrel
      obtain ⟨base, _, hev, hex, _⟩ := hrel
      simp only [History.procSubhistory_append, History.procSubhistory_cons,
        History.procSubhistory_nil, Event.proc_resp, ↓reduceIte, List.length_append,
        List.length_singleton] at hyes
      rw [hex] at hno hyes
      simp only [List.length_append, List.length_singleton] at hno hyes
      omega
    · simp only [History.procSubhistory_append, History.procSubhistory_cons,
        History.procSubhistory_nil, Event.proc_resp, hp, ↓reduceIte, List.append_nil] at hyes
      exact hno hyes
  | innerInvokeInsert _ _ _ _ _ | innerRetInsert _ _ _ _ _ _ | acquireCombiner _ _ _ _ _
  | beginCombineExtract _ _ _ _ _ _ _ _ _ | finishCombineExtract _ _ _ _ _ _ _ _
  | releaseCombiner _ _ _ | innerInternal _ _ _ =>
    exact absurd hyes hno

/-- Real-time precedence in `extHist` implies real-time precedence in `innerHist` for every
operation `e₁` whose inner invocation has already occurred. -/
private theorem inner_prec_of_ext_prec (exec : CombiningExec sys) {e₀ e₁ : OpId P}
    (hprec : History.prec exec.finalState.extHist e₀ e₁)
    (hinv₁ : (History.invPos exec.finalState.innerHist e₁).isSome = true) :
    History.prec exec.finalState.innerHist e₀ e₁ := by
  obtain ⟨r_ex, i_ex, hr_ex, hi_ex, hlt_ex⟩ := hprec
  have hr_len : 2 * e₀.idx + 1 < (History.procSubhistory exec.finalState.extHist e₀.proc).length :=
    (History.isCompletedOp_iff_lt_length _ _).mp (by rw [History.IsCompletedOp, hr_ex]; rfl)
  have hi_ex_len : 2 * e₁.idx < (History.procSubhistory exec.finalState.extHist e₁.proc).length :=
    (List.nthFilterPos_isSome_iff _ _ _).mp (by
      change (History.invPos exec.finalState.extHist e₁).isSome = true
      rw [hi_ex]; rfl)
  obtain ⟨t_r_ex, hno_r_ex, hyes_r_ex⟩ := exists_first_fin
    (fun t : Fin (exec.len + 1) =>
      2 * e₀.idx + 1 < (History.procSubhistory (exec.states t).extHist e₀.proc).length)
    (by rw [exec.init_eq]; simp [combiningInit]) hr_len
  obtain ⟨t_i_ex, hno_i_ex, hyes_i_ex⟩ := exists_first_fin
    (fun t : Fin (exec.len + 1) =>
      2 * e₁.idx < (History.procSubhistory (exec.states t).extHist e₁.proc).length)
    (by rw [exec.init_eq]; simp [combiningInit]) hi_ex_len
  have htr_lt_ti_ex : t_r_ex.1 < t_i_ex.1 := by
    by_contra hge
    push Not at hge
    have hpre_i := (exec.hist_prefix_mono (t₁ := ⟨t_i_ex.1 + 1, Nat.succ_lt_succ t_i_ex.2⟩)
      (t₂ := ⟨exec.len, Nat.lt_succ_self exec.len⟩) (Nat.succ_le_of_lt t_i_ex.2)).1
    obtain ⟨suf_i, hsuf_i⟩ := hpre_i
    have hi_in_pref : History.invPos (exec.states ⟨t_i_ex.1 + 1, Nat.succ_lt_succ t_i_ex.2⟩).extHist
        e₁ = some i_ex := by
      have hi_ex' : History.invPos (exec.states ⟨exec.len, Nat.lt_succ_self exec.len⟩).extHist
          e₁ = some i_ex := hi_ex
      rw [← hi_ex', ← hsuf_i]
      exact (List.nthFilterPos_append_left suf_i hyes_i_ex).symm
    have hi_lt : i_ex < (exec.states ⟨t_i_ex.1 + 1, Nat.succ_lt_succ t_i_ex.2⟩).extHist.length :=
      (List.nthFilterPos_lt_length hi_in_pref).1
    have hpre_r := (exec.hist_prefix_mono (t₁ := ⟨t_r_ex.1, Nat.lt_succ_of_lt t_r_ex.2⟩)
      (t₂ := ⟨exec.len, Nat.lt_succ_self exec.len⟩) (Nat.le_of_lt t_r_ex.2)).1
    obtain ⟨suf_r, hsuf_r⟩ := hpre_r
    have hr_ge : (exec.states ⟨t_r_ex.1, Nat.lt_succ_of_lt t_r_ex.2⟩).extHist.length ≤ r_ex := by
      have hge_len : (History.procSubhistory (exec.states ⟨t_r_ex.1,
          Nat.lt_succ_of_lt t_r_ex.2⟩).extHist e₀.proc).length ≤ 2 * e₀.idx + 1 := by omega
      have hright := List.nthFilterPos_append_right
        (exec.states ⟨t_r_ex.1, Nat.lt_succ_of_lt t_r_ex.2⟩).extHist suf_r
        (pred := fun ev => decide (ev.proc = e₀.proc)) (n := 2 * e₀.idx + 1) hge_len
      rw [hsuf_r] at hright
      have hr' : List.nthFilterPos (fun ev => decide (ev.proc = e₀.proc))
          (exec.states ⟨exec.len, Nat.lt_succ_self exec.len⟩).extHist (2 * e₀.idx + 1) =
            some r_ex := hr_ex
      rw [hright, Option.map_eq_some_iff] at hr'
      obtain ⟨_, _, rfl⟩ := hr'
      omega
    rcases Nat.eq_or_lt_of_le hge with heq | hlt
    · have hfin : t_i_ex = t_r_ex := Fin.ext heq
      subst hfin
      have hlen_step := step_extHist_len_le (exec.valid t_i_ex)
      omega
    · have hmono_len :
          (exec.states ⟨t_i_ex.1 + 1, Nat.succ_lt_succ t_i_ex.2⟩).extHist.length ≤
            (exec.states ⟨t_r_ex.1, Nat.lt_succ_of_lt t_r_ex.2⟩).extHist.length :=
        (exec.hist_prefix_mono (t₁ := ⟨t_i_ex.1 + 1, Nat.succ_lt_succ t_i_ex.2⟩)
          (t₂ := ⟨t_r_ex.1, Nat.lt_succ_of_lt t_r_ex.2⟩) (Nat.succ_le_of_lt hlt)).1.length_le
      omega
  have hr_in_at : 2 * e₀.idx + 1 <
      (History.procSubhistory (exec.states ⟨t_r_ex.1, Nat.lt_succ_of_lt t_r_ex.2⟩).innerHist
        e₀.proc).length :=
    step_extHist_resp_implies_inner (exec.valid t_r_ex)
      (exec.stateInv_at ⟨t_r_ex.1, Nat.lt_succ_of_lt t_r_ex.2⟩) hno_r_ex hyes_r_ex
  have hi_not_in_at : ¬ (2 * e₁.idx <
      (History.procSubhistory (exec.states ⟨t_i_ex.1, Nat.lt_succ_of_lt t_i_ex.2⟩).innerHist
        e₁.proc).length) :=
    step_extHist_inv_implies_not_inner (exec.valid t_i_ex)
      (exec.stateInv_at ⟨t_i_ex.1, Nat.lt_succ_of_lt t_i_ex.2⟩) hno_i_ex hyes_i_ex
  obtain ⟨r_in, hr_in_at_eq⟩ := Option.isSome_iff_exists.mp
    ((List.nthFilterPos_isSome_iff (fun ev : Event P (fun _ : Unit => DEPQOp Key)
      (fun _ : Unit => DEPQResp Key) => decide (ev.proc = e₀.proc))
      (exec.states ⟨t_r_ex.1, Nat.lt_succ_of_lt t_r_ex.2⟩).innerHist (2 * e₀.idx + 1)).mpr hr_in_at)
  have hr_in_lt : r_in < (exec.states ⟨t_r_ex.1, Nat.lt_succ_of_lt t_r_ex.2⟩).innerHist.length :=
    (List.nthFilterPos_lt_length hr_in_at_eq).1
  obtain ⟨suf_r_in, hsuf_r_in⟩ := (exec.hist_prefix_mono
    (t₁ := ⟨t_r_ex.1, Nat.lt_succ_of_lt t_r_ex.2⟩)
    (t₂ := ⟨exec.len, Nat.lt_succ_self exec.len⟩) (Nat.le_of_lt t_r_ex.2)).2
  have hr_in_final : History.respPos exec.finalState.innerHist e₀ = some r_in := by
    change History.respPos (exec.states ⟨exec.len, Nat.lt_succ_self exec.len⟩).innerHist e₀ = _
    rw [← hsuf_r_in]
    exact (List.nthFilterPos_append_left suf_r_in hr_in_at).trans hr_in_at_eq
  obtain ⟨i_in, hi_in_final⟩ := Option.isSome_iff_exists.mp hinv₁
  obtain ⟨suf_i_in, hsuf_i_in⟩ := (exec.hist_prefix_mono
    (t₁ := ⟨t_i_ex.1, Nat.lt_succ_of_lt t_i_ex.2⟩)
    (t₂ := ⟨exec.len, Nat.lt_succ_self exec.len⟩) (Nat.le_of_lt t_i_ex.2)).2
  have hi_in_ge : (exec.states ⟨t_i_ex.1, Nat.lt_succ_of_lt t_i_ex.2⟩).innerHist.length ≤ i_in := by
    have hge_len : (History.procSubhistory (exec.states ⟨t_i_ex.1,
        Nat.lt_succ_of_lt t_i_ex.2⟩).innerHist e₁.proc).length ≤ 2 * e₁.idx := by omega
    have hright := List.nthFilterPos_append_right
      (exec.states ⟨t_i_ex.1, Nat.lt_succ_of_lt t_i_ex.2⟩).innerHist suf_i_in
      (pred := fun ev => decide (ev.proc = e₁.proc)) (n := 2 * e₁.idx) hge_len
    rw [hsuf_i_in] at hright
    have hi' : List.nthFilterPos (fun ev => decide (ev.proc = e₁.proc))
        (exec.states ⟨exec.len, Nat.lt_succ_self exec.len⟩).innerHist (2 * e₁.idx) =
          some i_in := hi_in_final
    rw [hright, Option.map_eq_some_iff] at hi'
    obtain ⟨_, _, rfl⟩ := hi'
    omega
  have hlen_le :
      (exec.states ⟨t_r_ex.1, Nat.lt_succ_of_lt t_r_ex.2⟩).innerHist.length ≤
        (exec.states ⟨t_i_ex.1, Nat.lt_succ_of_lt t_i_ex.2⟩).innerHist.length :=
    (exec.hist_prefix_mono (t₁ := ⟨t_r_ex.1, Nat.lt_succ_of_lt t_r_ex.2⟩)
      (t₂ := ⟨t_i_ex.1, Nat.lt_succ_of_lt t_i_ex.2⟩) (Nat.le_of_lt htr_lt_ti_ex)).2.length_le
  exact ⟨r_in, i_in, hr_in_final, hi_in_final, by omega⟩

omit [DecidableEq P] in
private theorem not_isSequential_append_resp_of_even {Op Resp : Unit → Type u}
    (L : History P Op Resp) {q : P} {res : Resp ()} {rest : History P Op Resp}
    (hs : History.IsSequential (L ++ Event.resp q () res :: rest)) (hl : L.length % 2 = 0) :
    False := by
  match L with
  | [] => exact hs
  | [_] => simp at hl
  | .inv _ _ _ :: .resp _ _ _ :: L' =>
    exact not_isSequential_append_resp_of_even L' hs.2.2 (by simp at hl; omega)
  | .resp _ _ _ :: _ :: _ | .inv _ _ _ :: .inv _ _ _ :: _ => exact hs

private theorem isRespList_procSubhistory_nil_of_even {Op Resp : Unit → Type u}
    {H R : History P Op Resp} {p : P} (hR : History.IsRespList R)
    (hwf : History.WellFormed (H ++ R))
    (hev : (History.procSubhistory H p).length % 2 = 0) :
    History.procSubhistory R p = [] := by
  have hseq := hwf p
  rw [History.procSubhistory_append] at hseq
  cases hRp : History.procSubhistory R p with
  | nil => rfl
  | cons e rest =>
    exfalso
    have hmem : e ∈ R := (List.mem_filter.mp (hRp ▸ List.mem_cons_self)).1
    have hresp : e.isResp = true := hR e hmem
    cases e with
    | inv _ _ _ => simp at hresp
    | resp q x res =>
      exact not_isSequential_append_resp_of_even (History.procSubhistory H p) (hRp ▸ hseq) hev

omit [DecidableEq P] in
private theorem not_isSequential_append_two_resp {Op Resp : Unit → Type u}
    (L : History P Op Resp) {e₁ e₂ : Event P Op Resp} {rest : History P Op Resp}
    (hr₁ : e₁.isResp = true) (hr₂ : e₂.isResp = true)
    (hs : History.IsSequential (L ++ e₁ :: e₂ :: rest)) : False := by
  match L with
  | [] =>
    cases e₁ with
    | inv _ _ _ => simp at hr₁
    | resp _ _ _ => exact hs
  | [a] =>
    cases a with
    | resp _ _ _ => exact hs
    | inv _ _ _ =>
      cases e₁ with
      | inv _ _ _ => simp at hr₁
      | resp _ _ _ =>
        cases e₂ with
        | inv _ _ _ => simp at hr₂
        | resp _ _ _ => exact hs.2.2
  | .inv _ _ _ :: .resp _ _ _ :: L' =>
    exact not_isSequential_append_two_resp L' hr₁ hr₂ hs.2.2
  | .resp _ _ _ :: _ :: _ | .inv _ _ _ :: .inv _ _ _ :: _ => exact hs

private theorem isRespList_procSubhistory_le_one {Op Resp : Unit → Type u}
    {H R : History P Op Resp} {p : P} (hR : History.IsRespList R)
    (hwf : History.WellFormed (H ++ R)) :
    (History.procSubhistory R p).length ≤ 1 := by
  have hseq := hwf p
  rw [History.procSubhistory_append] at hseq
  cases hRp : History.procSubhistory R p with
  | nil => simp
  | cons e₁ rest =>
    cases rest with
    | nil => simp
    | cons e₂ rest' =>
      exfalso
      have hr₁ : e₁.isResp = true := hR e₁ (List.mem_filter.mp (hRp ▸ List.mem_cons_self)).1
      have hr₂ : e₂.isResp = true := hR e₂
        (List.mem_filter.mp (hRp ▸ List.mem_cons_of_mem _ List.mem_cons_self)).1
      exact not_isSequential_append_two_resp (History.procSubhistory H p) hr₁ hr₂ (hRp ▸ hseq)

private theorem complete_append_inv_of_even {Op Resp : Unit → Type u}
    {L : History P Op Resp} (hseq : History.IsSequential L) (hev : L.length % 2 = 0)
    (p : P) (op : Op ()) :
    History.complete (L ++ [.inv p () op]) = L := by
  obtain ⟨cs, rfl⟩ := History.exists_calls_of_isSequential_even hseq hev
  clear hseq hev
  induction cs with
  | nil => simp [History.complete]
  | cons c rest ih =>
    simp only [List.flatMap_cons, OpCall.toEvents, List.cons_append, List.nil_append,
      History.complete, List.any_cons, Event.proc_resp, decide_true, Bool.true_or, ↓reduceIte]
    exact congrArg
      (fun t : History P Op Resp =>
        Event.inv c.proc c.obj c.op :: Event.resp c.proc c.obj c.res :: t)
      ih

/-- **Section 4 Linearizability Preservation Theorem (`main.tex:677–726`)**: if the underlying
dual-consumer history `exec.finalState.innerHist` of a two-combiner CC-Synch execution is
linearizable with respect to `depqSeqSpec Key`, then the external multi-consumer history
`exec.finalState.extHist` is also linearizable with respect to `depqSeqSpec Key`. -/
theorem combining_preserves_linearizability [LinearOrder Key] (exec : CombiningExec sys)
    (hlin : IsLinearizable (fun _ : Unit => depqSeqSpec (P := P) Key) exec.finalState.innerHist) :
    IsLinearizable (fun _ : Unit => depqSeqSpec (P := P) Key) exec.finalState.extHist := by
  obtain ⟨H_in', ⟨R_in, hR_in_resp, rfl, hwf_in'⟩, S, hS_seq, hS_leg, hEq_in, hPrec_in⟩ := hlin
  set st := exec.finalState
  have hinv : StateInv st := exec.stateInv_at ⟨exec.len, Nat.lt_succ_self exec.len⟩
  -- Build the finite list of pending external responses for processes that have already returned
  -- on `inner` (`.directInsertDone r` or `.serviced e r`), enumerating only processes that appear
  -- in `st.innerHist` (requiring no `Fintype P`).
  let procs : List P := (st.innerHist.map Event.proc).dedup
  let R_pend : History P (fun _ : Unit => DEPQOp Key) (fun _ : Unit => DEPQResp Key) :=
    procs.filterMap fun p =>
      match st.procPhase p with
      | .directInsertDone r => some (.resp p () r)
      | .serviced _ r => some (.resp p () r)
      | _ => none
  have hR_pend_resp : History.IsRespList R_pend := by
    intro e he
    obtain ⟨p, _, hp⟩ := List.mem_filterMap.mp he
    cases hph : st.procPhase p <;> rw [hph] at hp <;> cases hp <;> rfl
  have hR_pend_proc : ∀ p,
      History.procSubhistory R_pend p =
        match st.procPhase p with
        | .directInsertDone r => [.resp p () r]
        | .serviced _ r => [.resp p () r]
        | _ => [] := by
    intro p
    have hnodup : procs.Nodup := List.nodup_dedup _
    have hmem_procs : ∀ (hdone : (∃ r, st.procPhase p = .directInsertDone r) ∨
        (∃ e r, st.procPhase p = .serviced e r)), p ∈ procs := by
      intro hdone
      rw [List.mem_dedup]
      have hrel := hinv.hist_rel p
      have hne : History.procSubhistory st.innerHist p ≠ [] := by
        rcases hdone with ⟨r, hph⟩ | ⟨e, r, hph⟩ <;> rw [hph] at hrel
        · obtain ⟨base, op, _, _, _, hin⟩ := hrel; rw [hin]; simp
        · obtain ⟨base, _, _, _, hin⟩ := hrel; rw [hin]; simp
      obtain ⟨e, he⟩ := List.exists_mem_of_ne_nil _ hne
      obtain ⟨he_in, hep⟩ := List.mem_filter.mp he
      exact List.mem_map.mpr ⟨e, he_in, of_decide_eq_true hep⟩
    have aux : ∀ (l : List P), l.Nodup →
        History.procSubhistory (l.filterMap (fun q =>
          match st.procPhase q with
          | .directInsertDone r => some (Event.resp q () r)
          | .serviced _ r => some (Event.resp q () r)
          | _ => none : P → Option (Event P (fun _ : Unit => DEPQOp Key)
              (fun _ : Unit => DEPQResp Key)))) p =
        if p ∈ l then
          match st.procPhase p with
          | .directInsertDone r => [Event.resp p () r]
          | .serviced _ r => [Event.resp p () r]
          | _ => []
        else [] := by
      intro l hl
      induction l with
      | nil => simp [History.procSubhistory]
      | cons q rest ih =>
        obtain ⟨hq_not, hrest⟩ := List.nodup_cons.mp hl
        simp only [List.filterMap_cons]
        by_cases hqp : q = p
        · subst hqp
          have hnot : q ∉ rest := hq_not
          have ih' := ih hrest
          simp only [hnot, ↓reduceIte] at ih'
          cases hph : st.procPhase q <;>
            simp [History.procSubhistory_cons, ih']
        · have ih' := ih hrest
          have hmem_iff : (p ∈ q :: rest) ↔ p ∈ rest := by simp [Ne.symm hqp]
          cases hph : st.procPhase q <;>
            simp [History.procSubhistory_cons, hqp, hmem_iff, ih']
    rw [aux procs hnodup]
    cases hph : st.procPhase p with
    | directInsertDone r => simp [hmem_procs (Or.inl ⟨r, hph⟩)]
    | serviced e r => simp [hmem_procs (Or.inr ⟨e, r, hph⟩)]
    | idle | directInsertPending _ | directInsertActive _ | enqueued _ | combining _ =>
      split_ifs <;> rfl
  let R_ex := R_in ++ R_pend
  have hR_ex_resp : History.IsRespList R_ex := fun e he => by
    rcases List.mem_append.mp he with h | h
    · exact hR_in_resp e h
    · exact hR_pend_resp e h
  -- Verify per-process well-formedness and complete equivalence of `st.extHist ++ R_ex` with
  -- `st.innerHist ++ R_in`.
  have hproc_eq : ∀ p,
      History.IsSequential (History.procSubhistory (st.extHist ++ R_ex) p) ∧
      History.complete (History.procSubhistory (st.extHist ++ R_ex) p) =
        History.complete (History.procSubhistory (st.innerHist ++ R_in) p) := by
    intro p
    have hrel := hinv.hist_rel p
    have hRp := hR_pend_proc p
    rw [History.procSubhistory_append, History.procSubhistory_append,
      History.procSubhistory_append, hRp]
    cases hph : st.procPhase p with
    | idle =>
      rw [hph] at hrel
      obtain ⟨hseq, hev, heq⟩ := hrel
      have hRin_nil := isRespList_procSubhistory_nil_of_even hR_in_resp hwf_in' hev
      simp only [List.append_nil, heq, hRin_nil]
      exact ⟨hseq, trivial⟩
    | directInsertPending k =>
      rw [hph] at hrel
      obtain ⟨hseq, hev, heq⟩ := hrel
      have hRin_nil := isRespList_procSubhistory_nil_of_even hR_in_resp hwf_in' hev
      simp only [List.append_nil, heq, hRin_nil]
      exact ⟨isSequential_append_inv hseq hev p (.insert k), by
        rw [complete_append_inv_of_even hseq hev p (.insert k),
          History.complete_eq_self_of_isSequential_even hseq hev]⟩
    | directInsertActive k =>
      rw [hph] at hrel
      obtain ⟨base, hseq, hev, hin, hex⟩ := hrel
      have hwf_p := hwf_in' p
      rw [History.procSubhistory_append, hin] at hwf_p
      simp only [List.append_nil, hex, hin]
      exact ⟨hwf_p, trivial⟩
    | directInsertDone r =>
      rw [hph] at hrel
      obtain ⟨base, op, hseq, hev, hex, hin⟩ := hrel
      have hev_in : (History.procSubhistory st.innerHist p).length % 2 = 0 := by
        rw [hin]; simp only [List.length_append, List.length_cons, List.length_nil]; omega
      have hRin_nil := isRespList_procSubhistory_nil_of_even hR_in_resp hwf_in' hev_in
      simp only [hRin_nil, List.nil_append, List.append_nil, hex, hin, List.append_assoc,
        List.singleton_append]
      exact ⟨History.isSequential_append_pair hseq hev p () op r, trivial⟩
    | enqueued e =>
      rw [hph] at hrel
      obtain ⟨hseq, hev, heq⟩ := hrel
      have hRin_nil := isRespList_procSubhistory_nil_of_even hR_in_resp hwf_in' hev
      simp only [List.append_nil, heq, hRin_nil]
      exact ⟨isSequential_append_inv hseq hev p (.extract e), by
        rw [complete_append_inv_of_even hseq hev p (.extract e),
          History.complete_eq_self_of_isSequential_even hseq hev]⟩
    | combining e =>
      rw [hph] at hrel
      obtain ⟨base, hseq, hev, hin, hex⟩ := hrel
      have hwf_p := hwf_in' p
      rw [History.procSubhistory_append, hin] at hwf_p
      simp only [List.append_nil, hex, hin]
      exact ⟨hwf_p, trivial⟩
    | serviced e r =>
      rw [hph] at hrel
      obtain ⟨base, hseq, hev, hex, hin⟩ := hrel
      have hev_in : (History.procSubhistory st.innerHist p).length % 2 = 0 := by
        rw [hin]; simp only [List.length_append, List.length_cons, List.length_nil]; omega
      have hRin_nil := isRespList_procSubhistory_nil_of_even hR_in_resp hwf_in' hev_in
      simp only [hRin_nil, List.nil_append, List.append_nil, hex, hin, List.append_assoc,
        List.singleton_append]
      exact ⟨History.isSequential_append_pair hseq hev p () (.extract e) r, trivial⟩
  have hwf_ex' : History.WellFormed (st.extHist ++ R_ex) := fun p => (hproc_eq p).1
  have hEq_comp : History.Equivalent (History.complete (st.extHist ++ R_ex))
      (History.complete (st.innerHist ++ R_in)) := fun p => by
    rw [History.procSubhistory_complete, History.procSubhistory_complete]
    exact (hproc_eq p).2
  -- Helper: `IsCompletedOp H' e ↔ IsCompletedOp (complete H') e` for well-formed `H'`.
  have hcomp_op_iff : ∀ {H : History P (fun _ : Unit => DEPQOp Key) (fun _ : Unit => DEPQResp Key)}
      (hwf : History.WellFormed H) (e : OpId P),
      History.IsCompletedOp H e ↔ History.IsCompletedOp (History.complete H) e := by
    intro H hwf e
    rw [History.isCompletedOp_iff_lt_length, History.isCompletedOp_iff_lt_length,
      History.procSubhistory_complete]
    rcases History.isSequential_decomp (hwf e.proc) with ⟨cs, hcs⟩ | ⟨cs, q, x, op, hcs⟩
    · have hev : (History.procSubhistory H e.proc).length % 2 = 0 := by
        rw [hcs, History.length_flatMap_toEvents]; omega
      rw [History.complete_eq_self_of_isSequential_even (hwf e.proc) hev]
    · have hseq_cs := History.isSequential_flatMap_toEvents cs
      have hev_cs : (cs.flatMap OpCall.toEvents).length % 2 = 0 := by
        rw [History.length_flatMap_toEvents]; omega
      rw [hcs, complete_append_inv_of_even hseq_cs hev_cs q op]
      simp only [List.length_append, History.length_flatMap_toEvents, List.length_singleton]
      omega
  refine ⟨st.extHist ++ R_ex, ⟨R_ex, hR_ex_resp, rfl, hwf_ex'⟩, S, hS_seq, hS_leg,
    hEq_comp.trans hEq_in, ?_⟩
  intro e₀ e₁ hc₀ hc₁ hprec_ex
  have hc₀_in : History.IsCompletedOp (st.innerHist ++ R_in) e₀ :=
    (hcomp_op_iff hwf_in' e₀).mpr
      ((hEq_comp.isCompletedOp_iff e₀).mp ((hcomp_op_iff hwf_ex' e₀).mp hc₀))
  have hc₁_in : History.IsCompletedOp (st.innerHist ++ R_in) e₁ :=
    (hcomp_op_iff hwf_in' e₁).mpr
      ((hEq_comp.isCompletedOp_iff e₁).mp ((hcomp_op_iff hwf_ex' e₁).mp hc₁))
  -- Since `e₁` is completed in `st.innerHist ++ R_in` and `R_in` has at most 1 response for
  -- `e₁.proc`, `inv(e₁)` MUST already appear in `st.innerHist`!
  have hinv₁ : (History.invPos st.innerHist e₁).isSome = true := by
    rw [History.isCompletedOp_iff_lt_length, History.procSubhistory_append,
      List.length_append] at hc₁_in
    have hR1 := isRespList_procSubhistory_le_one (p := e₁.proc) hR_in_resp hwf_in'
    unfold History.procSubhistory at hc₁_in hR1
    exact (List.nthFilterPos_isSome_iff _ _ _).mpr (by omega)
  exact hPrec_in e₀ e₁ hc₀_in hc₁_in (exec.inner_prec_of_ext_prec hprec_ex hinv₁)

end CombiningExec

/-! ### 5. Instantiation with Algorithm 1 (Composing Section 3 + Section 4) -/

/-- Algorithm 1 (`GenericStep wd true`) viewed as a `DualConsumerSystem` for the Section 4
two-combiner CC-Synch wrapper. -/
@[expose]
def genericDualSystem (P Key : Type u) [DecidableEq P] [LinearOrder Key] (wd : Bool) :
    DualConsumerSystem P Key where
  State := GenericState P Key
  Act := GenericAction P Key
  init := genericInit P Key
  Step s l s' :=
    match l with
    | .inv p op => GenericStep wd true s (.invoke p op) s'
    | .resp p r => GenericStep wd true s (.ret p r) s'
    | .internal a =>
      (∀ p op, a ≠ .invoke p op) ∧ (∀ p r, a ≠ .ret p r) ∧ GenericStep wd true s a s'

/-- Extract the underlying `GenericAction` for every non-stuttering step of
`CombiningExec (genericDualSystem P Key wd)`. -/
private def innerActionOf {P Key : Type u} :
    CombiningAction P Key (GenericAction P Key) → Option (GenericAction P Key)
  | .innerInvokeInsert p k => some (.invoke p (.insert k))
  | .innerRetInsert p r => some (.ret p r)
  | .beginCombineExtract _ q e => some (.invoke q (.extract e))
  | .finishCombineExtract _ q _ r => some (.ret q r)
  | .innerInternal a => some a
  | .extInvokeInsert _ _ | .extRetInsert _ _ | .extInvokeExtract _ _
  | .acquireCombiner _ _ | .releaseCombiner _ _ | .extRetExtract _ _ _ => none

private theorem genericStep_invoke_hist {P Key : Type u} [DecidableEq P] [LinearOrder Key]
    {wd : Bool} {s s' : GenericState P Key} {p : P} {op : DEPQOp Key}
    (h : GenericStep wd true s (.invoke p op) s') :
    s'.history = s.history ++ [.inv p () op] := by
  cases h <;> rfl

private theorem genericStep_ret_hist {P Key : Type u} [DecidableEq P] [LinearOrder Key]
    {wd : Bool} {s s' : GenericState P Key} {p : P} {r : DEPQResp Key}
    (h : GenericStep wd true s (.ret p r) s') :
    s'.history = s.history ++ [.resp p () r] := by
  cases h; rfl

private theorem genericStep_internal_hist {P Key : Type u} [DecidableEq P] [LinearOrder Key]
    {wd : Bool} {s s' : GenericState P Key} {a : GenericAction P Key}
    (h1 : ∀ p op, a ≠ .invoke p op) (h2 : ∀ p r, a ≠ .ret p r)
    (h : GenericStep wd true s a s') : s'.history = s.history := by
  cases h with
  | invokeInsert p k _ => exact absurd rfl (h1 p (.insert k))
  | invokeExtract p e _ _ => exact absurd rfl (h1 p (.extract e))
  | ret p _ r _ => exact absurd rfl (h2 p r)
  | insAlloc _ _ _ | insMin _ _ _ | insMax _ _ _ | exPQEmpty _ _ _ _
  | exPQSome _ _ _ _ _ _ | exTASSucc _ _ _ _ _ | exTASFail _ _ _ _ _ | exDelete _ _ _ _ => rfl

private theorem combining_generic_inner_step {P Key : Type u} [DecidableEq P] [LinearOrder Key]
    {wd : Bool} {s s' : CombiningState P Key (genericDualSystem P Key wd).State}
    {a : CombiningAction P Key (genericDualSystem P Key wd).Act}
    (h : CombiningStep (genericDualSystem P Key wd) s a s') :
    (match innerActionOf a with
     | none => s'.inner = s.inner
     | some ga => GenericStep wd true s.inner ga s'.inner) ∧
    (s.inner.history = s.innerHist → s'.inner.history = s'.innerHist) := by
  cases h with
  | extInvokeInsert _ _ _ | extRetInsert _ _ _ | extInvokeExtract _ _ _
  | acquireCombiner _ _ _ _ _ | releaseCombiner _ _ _ | extRetExtract _ _ _ _ =>
    exact ⟨rfl, id⟩
  | innerInvokeInsert p k _ _ hstep =>
    exact ⟨hstep, fun heq => (genericStep_invoke_hist hstep).trans (by rw [heq])⟩
  | innerRetInsert p k r _ _ hstep =>
    exact ⟨hstep, fun heq => (genericStep_ret_hist hstep).trans (by rw [heq])⟩
  | beginCombineExtract c q e _ _ _ _ _ hstep =>
    exact ⟨hstep, fun heq => (genericStep_invoke_hist hstep).trans (by rw [heq])⟩
  | finishCombineExtract c q e r _ _ _ hstep =>
    exact ⟨hstep, fun heq => (genericStep_ret_hist hstep).trans (by rw [heq])⟩
  | innerInternal ga _ hstep =>
    obtain ⟨h1, h2, hg⟩ := hstep
    exact ⟨hg, fun heq => (genericStep_internal_hist h1 h2 hg).trans heq⟩

private theorem combining_generic_hist_eq {P Key : Type u} [DecidableEq P] [LinearOrder Key]
    {wd : Bool} (exec : CombiningExec (genericDualSystem P Key wd)) (t : Fin (exec.len + 1)) :
    (exec.states t).inner.history = (exec.states t).innerHist := by
  rcases t with ⟨n, hn⟩
  induction n with
  | zero => rw [exec.init_eq]; rfl
  | succ k ih =>
    have hk : k < exec.len := Nat.lt_of_succ_lt_succ hn
    exact (combining_generic_inner_step (exec.valid ⟨k, hk⟩)).2 (ih (Nat.lt_succ_of_lt hk))

/-- Project any `CombiningExec (genericDualSystem P Key wd)` to a valid `GenericExec P Key wd true`
with the same final underlying state and history (filtering wrapper-only stuttering steps). -/
private def projectGenericExec {P Key : Type u} [DecidableEq P] [LinearOrder Key] {wd : Bool}
    (exec : CombiningExec (genericDualSystem P Key wd)) :
    { g : GenericExec P Key wd true // g.finalState = exec.finalState.inner } := by
  -- Build by recursion on prefixes `n ≤ exec.len`.
  have aux : ∀ (n : ℕ) (hn : n ≤ exec.len),
      { g : GenericExec P Key wd true //
          g.finalState = (exec.states ⟨n, Nat.lt_succ_of_le hn⟩).inner } := by
    intro n
    induction n with
    | zero =>
      intro _
      refine ⟨{
        len := 0
        states := fun _ => genericInit P Key
        actions := fun i => Fin.elim0 i
        init_eq := rfl
        valid := fun i => Fin.elim0 i }, ?_⟩
      change genericInit P Key = (exec.states ⟨0, _⟩).inner
      rw [exec.init_eq]; rfl
    | succ k ih =>
      intro hk
      have hk_lt : k < exec.len := Nat.lt_of_succ_le hk
      obtain ⟨g, hg⟩ := ih (Nat.le_of_lt hk_lt)
      have hst := (combining_generic_inner_step (exec.valid ⟨k, hk_lt⟩)).1
      cases ha : innerActionOf (exec.actions ⟨k, hk_lt⟩) with
      | none =>
        rw [ha] at hst
        exact ⟨g, hg.trans hst.symm⟩
      | some ga =>
        rw [ha] at hst
        let s_next := (exec.states ⟨k + 1, Nat.lt_succ_of_le hk⟩).inner
        refine ⟨{
          len := g.len + 1
          states := fun i =>
            if h : i.1 < g.len + 1 then g.states ⟨i.1, h⟩ else s_next
          actions := fun i =>
            if h : i.1 < g.len then g.actions ⟨i.1, h⟩ else ga
          init_eq := by
            simp only [Nat.zero_lt_succ, ↓reduceDIte]
            exact g.init_eq
          valid := fun i => by
            by_cases hi : i.1 < g.len
            · have hi1 : i.1 + 1 < g.len + 1 := Nat.succ_lt_succ hi
              have hi0 : i.1 < g.len + 1 := Nat.lt_succ_of_lt hi
              simp only [hi, hi0, hi1, ↓reduceDIte]
              exact g.valid ⟨i.1, hi⟩
            · have heq : i.1 = g.len := by omega
              have hi0 : i.1 < g.len + 1 := by omega
              have hi1 : ¬ i.1 + 1 < g.len + 1 := by omega
              simp only [hi, hi0, hi1, ↓reduceDIte]
              have hg_eq : g.states ⟨i.1, hi0⟩ =
                  (exec.states ⟨k, Nat.lt_succ_of_lt hk_lt⟩).inner := by
                have : (⟨i.1, hi0⟩ : Fin (g.len + 1)) = ⟨g.len, Nat.lt_succ_self g.len⟩ :=
                  Fin.ext heq
                rw [this]; exact hg
              rw [hg_eq]
              exact hst }, ?_⟩
        rw [GenericExec.finalState_eq_states_last]
        simp only [lt_irrefl, ↓reduceDIte, s_next]
        rfl
  exact aux exec.len (le_refl exec.len)

/-- **Section 4 Multi-Consumer Linearizability Theorem (`main.tex:677–726`)**: composing the
two-combiner CC-Synch wrapper (`C_min`, `C_max`) with Algorithm 1 (`GenericStep wd true`, Theorem 1)
yields a linearizable multi-consumer DEPQ for arbitrary `wd : Bool`. -/
theorem combinedGenericDEPQ_isLinearizable {P Key : Type u} [DecidableEq P] [LinearOrder Key]
    {wd : Bool} (exec : CombiningExec (genericDualSystem P Key wd)) :
    IsLinearizable (fun _ : Unit => depqSeqSpec (P := P) Key) exec.finalState.extHist := by
  obtain ⟨g, hg⟩ := projectGenericExec exec
  have hlin_in :
      IsLinearizable (fun _ : Unit => depqSeqSpec (P := P) Key) exec.finalState.innerHist := by
    have hhist : g.finalState.history = exec.finalState.innerHist := by
      rw [hg]; exact combining_generic_hist_eq exec ⟨exec.len, Nat.lt_succ_self exec.len⟩
    rw [← hhist]
    exact genericDEPQ_isLinearizable g
  exact exec.combining_preserves_linearizability hlin_in

end Papers.arxiv_2508_13399
