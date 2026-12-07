module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fedor Ryabinin, Alexey Gotsman, Pierre
   Sutra, "Revisiting Lower Bounds for Two-Step Consensus", arXiv:2505.03627,
   https://arxiv.org/abs/2505.03627. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_03627.ProtocolLinearizability

/-!
# Unified Run Semantics and Internal `Ω` Eventual Leader Election

Provides a unified operational view (`LiveState` / `LiveRun`) shared by `fastTaskProtocol`
(`isObj = false`) and `fastObjectProtocol` (`isObj = true`), proves local-state monotonicity and
heartbeat invariants, and establishes that the integrated timestamped-heartbeat mechanism satisfies
`Cslib.Distributed.FailureDetectors.IsEventuallyLeader` (`Ω`) in every valid partially synchronous
run with `0 < Δ` and `2 * f + 1 ≤ |Π|`.

## Main definitions

* `LiveState`, `LiveRun`, `liveStep`, `liveStepList`, `LiveRun.Valid`: unified operational run
  abstraction embedding both `TaskRun` (`liveRunOfTask`) and `ObjectRun` (`liveRunOfObj`).

## Main results

* `liveRun_omega_strong`: after a finite stabilization time `T_Ω`, every correct process agrees on
  the same correct leader `ℓ` at `stateBefore t` and at every intermediate step of timestamp `t`.
* `fastTask_omega_isEventuallyLeader`: `taskLeaderHistory` satisfies `IsEventuallyLeader`.
* `fastObject_omega_isEventuallyLeader`: `objectLeaderHistory` satisfies `IsEventuallyLeader`.
-/

public section

namespace Papers.arxiv_2505_03627

open Cslib.Distributed.FailureDetectors

/-! ### Part 1: Unified `LiveState` and `LiveRun` Abstraction -/

/-- Unified global configuration shared by task and object runs of the Figure 1 / Section C.1
protocol. -/
@[ext]
structure LiveState (P V : Type*) where
  /-- Current local state of each process. -/
  proc : P → FastLocalState P V
  /-- Append-only log of all packets sent so far. -/
  sent : List (TimedPacket P (FastMsg P V))
  /-- Set of packet IDs already delivered. -/
  delivered : Finset ℕ
  /-- Set of processes that have crashed. -/
  crashed : Finset P

/-- Apply a protocol step output to a `LiveState`. -/
@[expose, simps] def liveApplyOut {P V : Type*} [DecidableEq P]
    (s : LiveState P V) (p : P) (t : ℕ)
    (out : StepOut P (FastLocalState P V) (FastMsg P V) V) : LiveState P V where
  proc q := if q = p then out.nextState else s.proc q
  sent := s.sent ++ mkTimedPackets p t out.outgoing
  delivered := s.delivered
  crashed := s.crashed

/-- Single atomic transition on a `LiveState` parameterized by `isObj : Bool`. -/
@[expose] def liveStep {P V : Type*} [Fintype P] [DecidableEq P] [LinearOrder V]
    (isObj : Bool) (ord : P ≃ Fin (Fintype.card P)) (Δ f e : ℕ) (t : ℕ)
    (s : LiveState P V) : ObjectAction P V → LiveState P V
  | .crash p => { s with crashed := insert p s.crashed }
  | .tick p => liveApplyOut s p t (fastOnTick isObj ord Δ e p t (s.proc p))
  | .propose p v => liveApplyOut s p t (fastOnPropose ord e p t v (s.proc p))
  | .deliver id =>
    match s.sent[id]? with
    | none => s
    | some pkt =>
      let s' : LiveState P V := { s with delivered := insert id s.delivered }
      liveApplyOut s' pkt.pkt.dest t
        (fastOnRecv isObj ord f e pkt.pkt.dest t pkt.pkt.src pkt.pkt.body (s.proc pkt.pkt.dest))

theorem liveStep_crash {P V : Type*} [Fintype P] [DecidableEq P] [LinearOrder V]
    (isObj : Bool) (ord : P ≃ Fin (Fintype.card P)) (Δ f e t : ℕ)
    (s : LiveState P V) (p : P) :
    liveStep isObj ord Δ f e t s (.crash p) = { s with crashed := insert p s.crashed } := rfl

theorem liveStep_tick {P V : Type*} [Fintype P] [DecidableEq P] [LinearOrder V]
    (isObj : Bool) (ord : P ≃ Fin (Fintype.card P)) (Δ f e t : ℕ)
    (s : LiveState P V) (p : P) :
    liveStep isObj ord Δ f e t s (.tick p) =
      liveApplyOut s p t (fastOnTick isObj ord Δ e p t (s.proc p)) := rfl

theorem liveStep_propose {P V : Type*} [Fintype P] [DecidableEq P] [LinearOrder V]
    (isObj : Bool) (ord : P ≃ Fin (Fintype.card P)) (Δ f e t : ℕ)
    (s : LiveState P V) (p : P) (v : V) :
    liveStep isObj ord Δ f e t s (.propose p v) =
      liveApplyOut s p t (fastOnPropose ord e p t v (s.proc p)) := rfl

theorem liveStep_deliver_none {P V : Type*} [Fintype P] [DecidableEq P] [LinearOrder V]
    (isObj : Bool) (ord : P ≃ Fin (Fintype.card P)) (Δ f e t : ℕ)
    {s : LiveState P V} {id : ℕ} (hget : s.sent[id]? = none) :
    liveStep isObj ord Δ f e t s (.deliver id) = s := by
  simp [liveStep, hget]

theorem liveStep_deliver_some {P V : Type*} [Fintype P] [DecidableEq P] [LinearOrder V]
    (isObj : Bool) (ord : P ≃ Fin (Fintype.card P)) (Δ f e t : ℕ)
    {s : LiveState P V} {id : ℕ} {pkt : TimedPacket P (FastMsg P V)}
    (hget : s.sent[id]? = some pkt) :
    liveStep isObj ord Δ f e t s (.deliver id) =
      liveApplyOut { s with delivered := insert id s.delivered } pkt.pkt.dest t
        (fastOnRecv isObj ord f e pkt.pkt.dest t pkt.pkt.src pkt.pkt.body
          (s.proc pkt.pkt.dest)) := by
  simp [liveStep, hget]

/-- Execute a finite list of atomic actions on a `LiveState` at timestamp `t`. -/
@[expose] def liveStepList {P V : Type*} [Fintype P] [DecidableEq P] [LinearOrder V]
    (isObj : Bool) (ord : P ≃ Fin (Fintype.card P)) (Δ f e : ℕ) (t : ℕ)
    (s : LiveState P V) (acts : List (ObjectAction P V)) : LiveState P V :=
  acts.foldl (liveStep isObj ord Δ f e t) s

/-- Action enabledness on a `LiveState` (restricting `.propose` to `isObj = true`). -/
@[expose] def LiveActionEnabled {P V : Type*}
    (isObj : Bool) (s : LiveState P V) : ObjectAction P V → Prop
  | .crash p => p ∉ s.crashed
  | .tick p => p ∉ s.crashed
  | .propose p _ => isObj = true ∧ p ∉ s.crashed
  | .deliver id =>
    ∃ pkt, s.sent[id]? = some pkt ∧ id ∉ s.delivered ∧ pkt.pkt.dest ∉ s.crashed

/-- List enabledness for `liveStepList`. -/
@[expose] def LiveListEnabled {P V : Type*} [Fintype P] [DecidableEq P] [LinearOrder V]
    (isObj : Bool) (ord : P ≃ Fin (Fintype.card P)) (Δ f e : ℕ) (t : ℕ) :
    LiveState P V → List (ObjectAction P V) → Prop
  | _, [] => True
  | s, a :: rest =>
    LiveActionEnabled isObj s a ∧
      LiveListEnabled isObj ord Δ f e t (liveStep isObj ord Δ f e t s a) rest

theorem liveStepList_nil {P V : Type*} [Fintype P] [DecidableEq P] [LinearOrder V]
    (isObj : Bool) (ord : P ≃ Fin (Fintype.card P)) (Δ f e t : ℕ) (s : LiveState P V) :
    liveStepList isObj ord Δ f e t s [] = s := rfl

theorem liveStepList_cons {P V : Type*} [Fintype P] [DecidableEq P] [LinearOrder V]
    (isObj : Bool) (ord : P ≃ Fin (Fintype.card P)) (Δ f e t : ℕ) (s : LiveState P V)
    (a : ObjectAction P V) (rest : List (ObjectAction P V)) :
    liveStepList isObj ord Δ f e t s (a :: rest) =
      liveStepList isObj ord Δ f e t (liveStep isObj ord Δ f e t s a) rest := rfl

theorem liveStepList_append {P V : Type*} [Fintype P] [DecidableEq P] [LinearOrder V]
    (isObj : Bool) (ord : P ≃ Fin (Fintype.card P)) (Δ f e t : ℕ) (s : LiveState P V)
    (xs ys : List (ObjectAction P V)) :
    liveStepList isObj ord Δ f e t s (xs ++ ys) =
      liveStepList isObj ord Δ f e t (liveStepList isObj ord Δ f e t s xs) ys :=
  List.foldl_append

theorem liveListEnabled_append {P V : Type*} [Fintype P] [DecidableEq P] [LinearOrder V]
    {isObj : Bool} {ord : P ≃ Fin (Fintype.card P)} {Δ f e t : ℕ}
    {s : LiveState P V} {xs ys : List (ObjectAction P V)} :
    LiveListEnabled isObj ord Δ f e t s (xs ++ ys) ↔
      LiveListEnabled isObj ord Δ f e t s xs ∧
        LiveListEnabled isObj ord Δ f e t (liveStepList isObj ord Δ f e t s xs) ys := by
  induction xs generalizing s with
  | nil => simp [LiveListEnabled, liveStepList_nil]
  | cons a rest ih =>
    simp only [List.cons_append, LiveListEnabled, liveStepList_cons, ih, and_assoc]

/-- Unified timed execution structure shared by `fastTaskProtocol` and `fastObjectProtocol`. -/
structure LiveRun (P V : Type*) where
  /-- Initial per-process local states at `t = 0`. -/
  initProc : P → FastLocalState P V
  /-- Atomic actions executed at timestamp `t`. -/
  events : ℕ → List (ObjectAction P V)

namespace LiveRun

variable {P V : Type*} [Fintype P] [DecidableEq P] [LinearOrder V]

/-- Initial `LiveState` of `L` at `t = 0`. -/
@[expose, simps] def initState (L : LiveRun P V) : LiveState P V where
  proc := L.initProc
  sent := []
  delivered := ∅
  crashed := ∅

/-- `LiveState` immediately before timestamp `t`. -/
@[expose] def stateBefore (isObj : Bool) (ord : P ≃ Fin (Fintype.card P)) (Δ f e : ℕ)
    (L : LiveRun P V) : ℕ → LiveState P V
  | 0 => L.initState
  | t + 1 => liveStepList isObj ord Δ f e t (L.stateBefore isObj ord Δ f e t) (L.events t)

/-- `LiveState` immediately after timestamp `t`. -/
@[expose] def stateAfter (isObj : Bool) (ord : P ≃ Fin (Fintype.card P)) (Δ f e : ℕ)
    (L : LiveRun P V) (t : ℕ) : LiveState P V :=
  L.stateBefore isObj ord Δ f e (t + 1)

theorem stateBefore_zero (isObj : Bool) (ord : P ≃ Fin (Fintype.card P)) (Δ f e : ℕ)
    (L : LiveRun P V) : L.stateBefore isObj ord Δ f e 0 = L.initState := rfl

theorem stateBefore_succ (isObj : Bool) (ord : P ≃ Fin (Fintype.card P)) (Δ f e : ℕ)
    (L : LiveRun P V) (t : ℕ) :
    L.stateBefore isObj ord Δ f e (t + 1) =
      liveStepList isObj ord Δ f e t (L.stateBefore isObj ord Δ f e t) (L.events t) := rfl

theorem stateAfter_eq (isObj : Bool) (ord : P ≃ Fin (Fintype.card P)) (Δ f e : ℕ)
    (L : LiveRun P V) (t : ℕ) :
    L.stateAfter isObj ord Δ f e t = L.stateBefore isObj ord Δ f e (t + 1) := rfl

/-- Processes that crash at some timestamp in `L`. -/
@[expose] def Faulty (isObj : Bool) (ord : P ≃ Fin (Fintype.card P)) (Δ f e : ℕ)
    (L : LiveRun P V) : Set P :=
  { p | ∃ t, p ∈ (L.stateAfter isObj ord Δ f e t).crashed }

/-- Processes that never crash in `L`. -/
@[expose] def Correct (isObj : Bool) (ord : P ≃ Fin (Fintype.card P)) (Δ f e : ℕ)
    (L : LiveRun P V) : Set P :=
  { p | ∀ t, p ∉ (L.stateAfter isObj ord Δ f e t).crashed }

theorem mem_faulty_iff (isObj : Bool) (ord : P ≃ Fin (Fintype.card P)) (Δ f e : ℕ)
    (L : LiveRun P V) (p : P) :
    p ∈ L.Faulty isObj ord Δ f e ↔ ∃ t, p ∈ (L.stateAfter isObj ord Δ f e t).crashed := Iff.rfl

theorem mem_correct_iff (isObj : Bool) (ord : P ≃ Fin (Fintype.card P)) (Δ f e : ℕ)
    (L : LiveRun P V) (p : P) :
    p ∈ L.Correct isObj ord Δ f e ↔ ∀ t, p ∉ (L.stateAfter isObj ord Δ f e t).crashed := Iff.rfl

/-- Validity conditions of a partially synchronous `LiveRun`. -/
structure Valid (isObj : Bool) (ord : P ≃ Fin (Fintype.card P)) (Δ f e : ℕ)
    (L : LiveRun P V) : Prop where
  /-- Initial states have clean control fields (`bal = 0`, `started = false`, `decided = none`,
  `lastHeard = none`, `oneBs = none`, `sent2A = false`, `twoBs = false`). -/
  init_clean : ∀ p,
    (L.initProc p).bal = 0 ∧ (L.initProc p).started = false ∧ (L.initProc p).decided = none ∧
      (∀ q, (L.initProc p).lastHeard q = none) ∧
      (∀ b q, (L.initProc p).oneBs b q = none) ∧
      (∀ b, (L.initProc p).sent2A b = false) ∧
      (∀ b v q, (L.initProc p).twoBs b v q = false)
  /-- Every action list is enabled at every timestamp. -/
  enabled : ∀ t, LiveListEnabled isObj ord Δ f e t (L.stateBefore isObj ord Δ f e t) (L.events t)
  /-- Each process ticks at most once per timestamp. -/
  tick_nodup : ∀ t p, (L.events t).countP (ObjectAction.isTick p) ≤ 1
  /-- Every correct process ticks at every timestamp. -/
  tick_live : ∀ t p, p ∈ L.Correct isObj ord Δ f e → .tick p ∈ L.events t
  /-- At most `f` processes ever crash. -/
  fault_bound : ∃ F : Finset P, F.card ≤ f ∧ ∀ p, p ∈ L.Faulty isObj ord Δ f e → p ∈ F
  /-- Partial synchrony & reliable links (PL1). -/
  partial_sync : ∃ gst : ℕ, ∀ t id pkt,
    (L.stateAfter isObj ord Δ f e t).sent[id]? = some pkt →
    pkt.pkt.src ∈ L.Correct isObj ord Δ f e → pkt.pkt.dest ∈ L.Correct isObj ord Δ f e →
    max pkt.sendTime gst + Δ ≤ t → id ∈ (L.stateAfter isObj ord Δ f e t).delivered

end LiveRun

/-! ### Part 2: Embeddings from `TaskRun` and `ObjectRun` into `LiveRun` -/

/-- Map a `TaskAction` to the corresponding `ObjectAction`. -/
@[expose] def taskActToObjAct {P V : Type*} : TaskAction P → ObjectAction P V
  | .tick p => .tick p
  | .deliver id => .deliver id
  | .crash p => .crash p

@[simp] theorem taskActToObjAct_tick {P V : Type*} (p : P) :
    (taskActToObjAct (.tick p) : ObjectAction P V) = .tick p := rfl

@[simp] theorem taskActToObjAct_deliver {P V : Type*} (id : ℕ) :
    (taskActToObjAct (.deliver id) : ObjectAction P V) = .deliver id := rfl

@[simp] theorem taskActToObjAct_crash {P V : Type*} (p : P) :
    (taskActToObjAct (.crash p) : ObjectAction P V) = .crash p := rfl

/-- Embed a `TaskRun` of `fastTaskProtocol` as a `LiveRun` (`isObj = false`). -/
@[expose, simps] def liveRunOfTask {P V : Type*} [Fintype P] [DecidableEq P] [LinearOrder V]
    (ord : P ≃ Fin (Fintype.card P)) (Δ f e : ℕ) (r : TaskRun P V) : LiveRun P V where
  initProc p := (fastTaskProtocol ord Δ f e).init p (r.inp p)
  events t := (r.events t).map taskActToObjAct

/-- Embed an `ObjectRun` of `fastObjectProtocol` as a `LiveRun` (`isObj = true`). -/
@[expose, simps] def liveRunOfObj {P V : Type*} [Fintype P] [DecidableEq P] [LinearOrder V]
    (ord : P ≃ Fin (Fintype.card P)) (Δ f e : ℕ) (r : ObjectRun P V) : LiveRun P V where
  initProc p := (fastObjectProtocol ord Δ f e).init p
  events := r.events

private theorem liveStep_sync_task {P V : Type*} [Fintype P] [DecidableEq P] [LinearOrder V]
    (ord : P ≃ Fin (Fintype.card P)) (Δ f e k : ℕ) (a : TaskAction P) (ls : LiveState P V)
    (ts : TaskState P (FastLocalState P V) (FastMsg P V) V)
    (hp' : ls.proc = ts.proc) (hs' : ls.sent = ts.sent)
    (hd' : ls.delivered = ts.delivered) (hc' : ls.crashed = ts.crashed) :
    let π := fastTaskProtocol (V := V) ord Δ f e
    let ls' := liveStep false ord Δ f e k ls (taskActToObjAct a)
    let ts' := π.stepAction k ts a
    ls'.proc = ts'.proc ∧ ls'.sent = ts'.sent ∧ ls'.delivered = ts'.delivered ∧
      ls'.crashed = ts'.crashed := by
  dsimp only []
  cases a with
  | crash p =>
    exact ⟨hp', hs', hd', by simp [liveStep_crash, TaskProtocol.stepAction_crash, hc']⟩
  | tick p =>
    refine ⟨?_, ?_, hd', hc'⟩
    · funext q; by_cases hqp : q = p <;>
        simp [liveStep_tick, TaskProtocol.stepAction_tick, hp', hqp]
    · simp [liveStep_tick, TaskProtocol.stepAction_tick, hp', hs']
  | deliver id =>
    cases hget : ts.sent[id]? with
    | none =>
      have hget' : ls.sent[id]? = none := hs' ▸ hget
      rw [taskActToObjAct_deliver, liveStep_deliver_none _ _ _ _ _ _ hget',
        TaskProtocol.stepAction_deliver_none (fastTaskProtocol ord Δ f e) hget]
      exact ⟨hp', hs', hd', hc'⟩
    | some pkt =>
      have hget' : ls.sent[id]? = some pkt := hs' ▸ hget
      rw [taskActToObjAct_deliver, liveStep_deliver_some _ _ _ _ _ _ hget',
        TaskProtocol.stepAction_deliver_some (fastTaskProtocol ord Δ f e) hget]
      refine ⟨?_, by simp [hp', hs'], by simp [hd'], by simp [hc']⟩
      funext q; by_cases hqp : q = pkt.pkt.dest <;> simp [hp', hqp]

theorem liveRunOfTask_stateBefore {P V : Type*} [Fintype P] [DecidableEq P] [LinearOrder V]
    (ord : P ≃ Fin (Fintype.card P)) (Δ f e : ℕ) (r : TaskRun P V) (t : ℕ) :
    let ls := (liveRunOfTask ord Δ f e r).stateBefore false ord Δ f e t
    let ts := r.stateBefore (fastTaskProtocol ord Δ f e) t
    ls.proc = ts.proc ∧ ls.sent = ts.sent ∧ ls.delivered = ts.delivered ∧
      ls.crashed = ts.crashed := by
  let π := fastTaskProtocol (V := V) ord Δ f e
  induction t with
  | zero => exact ⟨rfl, rfl, rfl, rfl⟩
  | succ k ih =>
    obtain ⟨hp, hs, hd, hc⟩ := ih
    have hstep : ∀ (acts : List (TaskAction P)) (ls : LiveState P V)
        (ts : TaskState P (FastLocalState P V) (FastMsg P V) V),
        ls.proc = ts.proc → ls.sent = ts.sent → ls.delivered = ts.delivered →
        ls.crashed = ts.crashed →
        let ls' := liveStepList false ord Δ f e k ls (acts.map taskActToObjAct)
        let ts' := π.stepList k ts acts
        ls'.proc = ts'.proc ∧ ls'.sent = ts'.sent ∧ ls'.delivered = ts'.delivered ∧
          ls'.crashed = ts'.crashed := by
      intro acts
      induction acts with
      | nil => intro _ _ hp' hs' hd' hc'; exact ⟨hp', hs', hd', hc'⟩
      | cons a rest iha =>
        intro ls ts hp' hs' hd' hc'
        obtain ⟨h1, h2, h3, h4⟩ := liveStep_sync_task ord Δ f e k a ls ts hp' hs' hd' hc'
        exact iha _ _ h1 h2 h3 h4
    exact hstep (r.events k) _ _ hp hs hd hc

theorem liveRunOfTask_valid {P V : Type*} [Fintype P] [DecidableEq P] [LinearOrder V]
    (ord : P ≃ Fin (Fintype.card P)) (Δ f e : ℕ) {r : TaskRun P V}
    (hval : r.Valid (fastTaskProtocol ord Δ f e) Δ f) :
    (liveRunOfTask ord Δ f e r).Valid false ord Δ f e := by
  let π := fastTaskProtocol (V := V) ord Δ f e
  let L := liveRunOfTask ord Δ f e r
  have hcorr : ∀ p, p ∈ L.Correct false ord Δ f e ↔ p ∈ r.Correct π := by
    intro p
    simp only [LiveRun.Correct, LiveRun.stateAfter, Set.mem_ofPred_eq, TaskRun.mem_correct_iff,
      TaskRun.stateAfter_eq, ← TaskRun.stateBefore_succ]
    constructor <;> intro h t
    · rw [← (liveRunOfTask_stateBefore ord Δ f e r (t + 1)).2.2.2]; exact h t
    · rw [(liveRunOfTask_stateBefore ord Δ f e r (t + 1)).2.2.2]; exact h t
  have hfault : ∀ p, p ∈ L.Faulty false ord Δ f e ↔ p ∈ r.Faulty π := by
    intro p
    simp only [LiveRun.Faulty, LiveRun.stateAfter, Set.mem_ofPred_eq, TaskRun.mem_faulty_iff,
      TaskRun.stateAfter_eq, ← TaskRun.stateBefore_succ]
    constructor <;> rintro ⟨t, ht⟩
    · exact ⟨t, by rw [← (liveRunOfTask_stateBefore ord Δ f e r (t + 1)).2.2.2]; exact ht⟩
    · exact ⟨t, by rw [(liveRunOfTask_stateBefore ord Δ f e r (t + 1)).2.2.2]; exact ht⟩
  refine {
    init_clean := fun _ => ⟨rfl, rfl, rfl, fun _ => rfl, fun _ _ => rfl, fun _ => rfl,
      fun _ _ _ => rfl⟩
    enabled := fun t => by
      have hsync := liveRunOfTask_stateBefore ord Δ f e r t
      have hen : ∀ (acts : List (TaskAction P)) (ls : LiveState P V)
          (ts : TaskState P (FastLocalState P V) (FastMsg P V) V),
          π.ListEnabled t ts acts → ls.proc = ts.proc → ls.sent = ts.sent →
          ls.delivered = ts.delivered → ls.crashed = ts.crashed →
          LiveListEnabled false ord Δ f e t ls (acts.map taskActToObjAct) := by
        intro acts
        induction acts with
        | nil => intro _ _ _ _ _ _ _; trivial
        | cons a rest iha =>
          intro ls ts hle hp' hs' hd' hc'
          obtain ⟨h1, h2, h3, h4⟩ := liveStep_sync_task ord Δ f e t a ls ts hp' hs' hd' hc'
          refine ⟨?_, iha _ _ hle.2 h1 h2 h3 h4⟩
          cases a with
          | crash p => dsimp only [LiveActionEnabled]; rw [hc']; exact hle.1
          | tick p => dsimp only [LiveActionEnabled]; rw [hc']; exact hle.1
          | deliver id =>
            obtain ⟨pkt, ha1, ha2, ha3⟩ := hle.1
            exact ⟨pkt, hs'.symm ▸ ha1, hd'.symm ▸ ha2, hc'.symm ▸ ha3⟩
      exact hen (r.events t) _ _ (hval.enabled t) hsync.1 hsync.2.1 hsync.2.2.1 hsync.2.2.2
    tick_nodup := fun t p => by
      have hcnt : ((r.events t).map (taskActToObjAct (V := V))).countP (ObjectAction.isTick p) =
          (r.events t).count (.tick p) := by
        rw [List.countP_map, List.count]
        congr 1; funext a; cases a with
        | tick q =>
          by_cases hqp : q = p <;> simp [hqp]
        | deliver _ => rfl
        | crash _ => rfl
      rw [show L.events t = (r.events t).map taskActToObjAct from rfl, hcnt]
      exact hval.tick_nodup t p
    tick_live := fun t p hp =>
      List.mem_map.mpr ⟨.tick p, hval.tick_live t p ((hcorr p).mp hp), rfl⟩
    fault_bound := by
      obtain ⟨F, hFc, hF⟩ := hval.fault_bound
      exact ⟨F, hFc, fun p hp => hF p ((hfault p).mp hp)⟩
    partial_sync := by
      obtain ⟨gst, hps⟩ := hval.partial_sync
      refine ⟨gst, fun t id pkt hget hsrc hdst htime => ?_⟩
      have hsync := liveRunOfTask_stateBefore ord Δ f e r (t + 1)
      change id ∈ (L.stateBefore false ord Δ f e (t + 1)).delivered
      rw [hsync.2.2.1]
      exact hps t id pkt (hsync.2.1 ▸ hget) ((hcorr _).mp hsrc) ((hcorr _).mp hdst) htime }

private theorem liveStep_sync_obj {P V : Type*} [Fintype P] [DecidableEq P] [LinearOrder V]
    (ord : P ≃ Fin (Fintype.card P)) (Δ f e k : ℕ) (a : ObjectAction P V) (ls : LiveState P V)
    (os : ObjectState P (FastLocalState P V) (FastMsg P V) V)
    (hp' : ls.proc = os.proc) (hs' : ls.sent = os.sent)
    (hd' : ls.delivered = os.delivered) (hc' : ls.crashed = os.crashed) :
    let π := fastObjectProtocol (V := V) ord Δ f e
    let ls' := liveStep true ord Δ f e k ls a
    let os' := π.stepAction k os a
    ls'.proc = os'.proc ∧ ls'.sent = os'.sent ∧ ls'.delivered = os'.delivered ∧
      ls'.crashed = os'.crashed := by
  dsimp only []
  cases a with
  | crash p =>
    exact ⟨hp', hs', hd', by simp [liveStep_crash, ObjectProtocol.stepAction_crash, hc']⟩
  | tick p =>
    refine ⟨?_, ?_, hd', hc'⟩
    · funext q; by_cases hqp : q = p <;>
        simp [liveStep_tick, ObjectProtocol.stepAction_tick, hp', hqp]
    · simp [liveStep_tick, ObjectProtocol.stepAction_tick, hp', hs']
  | propose p v =>
    refine ⟨?_, ?_, hd', hc'⟩
    · funext q; by_cases hqp : q = p <;>
        simp [liveStep_propose, ObjectProtocol.stepAction_propose, hp', hqp]
    · simp [liveStep_propose, ObjectProtocol.stepAction_propose, hp', hs']
  | deliver id =>
    cases hget : os.sent[id]? with
    | none =>
      have hget' : ls.sent[id]? = none := hs' ▸ hget
      rw [liveStep_deliver_none _ _ _ _ _ _ hget',
        ObjectProtocol.stepAction_deliver_none (fastObjectProtocol ord Δ f e) hget]
      exact ⟨hp', hs', hd', hc'⟩
    | some pkt =>
      have hget' : ls.sent[id]? = some pkt := hs' ▸ hget
      rw [liveStep_deliver_some _ _ _ _ _ _ hget',
        ObjectProtocol.stepAction_deliver_some (fastObjectProtocol ord Δ f e) hget]
      refine ⟨?_, by simp [hp', hs'], by simp [hd'], by simp [hc']⟩
      funext q; by_cases hqp : q = pkt.pkt.dest <;> simp [hp', hqp]

theorem liveRunOfObj_stateBefore {P V : Type*} [Fintype P] [DecidableEq P] [LinearOrder V]
    (ord : P ≃ Fin (Fintype.card P)) (Δ f e : ℕ) (r : ObjectRun P V) (t : ℕ) :
    let ls := (liveRunOfObj ord Δ f e r).stateBefore true ord Δ f e t
    let os := r.stateBefore (fastObjectProtocol ord Δ f e) t
    ls.proc = os.proc ∧ ls.sent = os.sent ∧ ls.delivered = os.delivered ∧
      ls.crashed = os.crashed := by
  let π := fastObjectProtocol (V := V) ord Δ f e
  induction t with
  | zero => exact ⟨rfl, rfl, rfl, rfl⟩
  | succ k ih =>
    obtain ⟨hp, hs, hd, hc⟩ := ih
    have hstep : ∀ (acts : List (ObjectAction P V)) (ls : LiveState P V)
        (os : ObjectState P (FastLocalState P V) (FastMsg P V) V),
        ls.proc = os.proc → ls.sent = os.sent → ls.delivered = os.delivered →
        ls.crashed = os.crashed →
        let ls' := liveStepList true ord Δ f e k ls acts
        let os' := π.stepList k os acts
        ls'.proc = os'.proc ∧ ls'.sent = os'.sent ∧ ls'.delivered = os'.delivered ∧
          ls'.crashed = os'.crashed := by
      intro acts
      induction acts with
      | nil => intro _ _ hp' hs' hd' hc'; exact ⟨hp', hs', hd', hc'⟩
      | cons a rest iha =>
        intro ls os hp' hs' hd' hc'
        obtain ⟨h1, h2, h3, h4⟩ := liveStep_sync_obj ord Δ f e k a ls os hp' hs' hd' hc'
        exact iha _ _ h1 h2 h3 h4
    exact hstep (r.events k) _ _ hp hs hd hc

theorem liveRunOfObj_valid {P V : Type*} [Fintype P] [DecidableEq P] [LinearOrder V]
    (ord : P ≃ Fin (Fintype.card P)) (Δ f e : ℕ) {r : ObjectRun P V}
    (hval : r.Valid (fastObjectProtocol ord Δ f e) Δ f) :
    (liveRunOfObj ord Δ f e r).Valid true ord Δ f e := by
  let π := fastObjectProtocol (V := V) ord Δ f e
  let L := liveRunOfObj ord Δ f e r
  have hcorr : ∀ p, p ∈ L.Correct true ord Δ f e ↔ p ∈ r.Correct π := by
    intro p
    simp only [LiveRun.Correct, LiveRun.stateAfter, Set.mem_ofPred_eq, ObjectRun.mem_correct_iff,
      ObjectRun.stateAfter_eq, ← ObjectRun.stateBefore_succ]
    constructor <;> intro h t
    · rw [← (liveRunOfObj_stateBefore ord Δ f e r (t + 1)).2.2.2]; exact h t
    · rw [(liveRunOfObj_stateBefore ord Δ f e r (t + 1)).2.2.2]; exact h t
  have hfault : ∀ p, p ∈ L.Faulty true ord Δ f e ↔ p ∈ r.Faulty π := by
    intro p
    simp only [LiveRun.Faulty, LiveRun.stateAfter, Set.mem_ofPred_eq, ObjectRun.mem_faulty_iff,
      ObjectRun.stateAfter_eq, ← ObjectRun.stateBefore_succ]
    constructor <;> rintro ⟨t, ht⟩
    · exact ⟨t, by rw [← (liveRunOfObj_stateBefore ord Δ f e r (t + 1)).2.2.2]; exact ht⟩
    · exact ⟨t, by rw [(liveRunOfObj_stateBefore ord Δ f e r (t + 1)).2.2.2]; exact ht⟩
  refine {
    init_clean := fun _ => ⟨rfl, rfl, rfl, fun _ => rfl, fun _ _ => rfl, fun _ => rfl,
      fun _ _ _ => rfl⟩
    enabled := fun t => by
      have hsync := liveRunOfObj_stateBefore ord Δ f e r t
      have hen : ∀ (acts : List (ObjectAction P V)) (ls : LiveState P V)
          (os : ObjectState P (FastLocalState P V) (FastMsg P V) V),
          π.ListEnabled t os acts → ls.proc = os.proc → ls.sent = os.sent →
          ls.delivered = os.delivered → ls.crashed = os.crashed →
          LiveListEnabled true ord Δ f e t ls acts := by
        intro acts
        induction acts with
        | nil => intro _ _ _ _ _ _ _; trivial
        | cons a rest iha =>
          intro ls os hle hp' hs' hd' hc'
          obtain ⟨h1, h2, h3, h4⟩ := liveStep_sync_obj ord Δ f e t a ls os hp' hs' hd' hc'
          refine ⟨?_, iha _ _ hle.2 h1 h2 h3 h4⟩
          cases a with
          | crash p => dsimp only [LiveActionEnabled]; rw [hc']; exact hle.1
          | tick p => dsimp only [LiveActionEnabled]; rw [hc']; exact hle.1
          | propose p v => exact ⟨rfl, hc'.symm ▸ hle.1.1⟩
          | deliver id =>
            obtain ⟨pkt, ha1, ha2, ha3⟩ := hle.1
            exact ⟨pkt, hs'.symm ▸ ha1, hd'.symm ▸ ha2, hc'.symm ▸ ha3⟩
      exact hen (r.events t) _ _ (hval.enabled t) hsync.1 hsync.2.1 hsync.2.2.1 hsync.2.2.2
    tick_nodup := hval.tick_nodup
    tick_live := fun t p hp => hval.tick_live t p ((hcorr p).mp hp)
    fault_bound := by
      obtain ⟨F, hFc, hF⟩ := hval.fault_bound
      exact ⟨F, hFc, fun p hp => hF p ((hfault p).mp hp)⟩
    partial_sync := by
      obtain ⟨gst, hps⟩ := hval.partial_sync
      refine ⟨gst, fun t id pkt hget hsrc hdst htime => ?_⟩
      have hsync := liveRunOfObj_stateBefore ord Δ f e r (t + 1)
      change id ∈ (L.stateBefore true ord Δ f e (t + 1)).delivered
      rw [hsync.2.2.1]
      exact hps t id pkt (hsync.2.1 ▸ hget) ((hcorr _).mp hsrc) ((hcorr _).mp hdst) htime }

/-! ### Part 3: Basic Monotonicity & Prefix Lemmas on `LiveState` -/

theorem liveStep_sent_prefix {P V : Type*} [Fintype P] [DecidableEq P] [LinearOrder V]
    (isObj : Bool) (ord : P ≃ Fin (Fintype.card P)) (Δ f e t : ℕ)
    (s : LiveState P V) (a : ObjectAction P V) :
    s.sent <+: (liveStep isObj ord Δ f e t s a).sent := by
  cases a with
  | crash _ => exact List.prefix_refl _
  | tick _ | propose _ _ => exact List.prefix_append _ _
  | deliver id =>
    dsimp only [liveStep]
    cases s.sent[id]? with
    | none => exact List.prefix_refl _
    | some _ => exact List.prefix_append _ _

theorem liveStepList_sent_prefix {P V : Type*} [Fintype P] [DecidableEq P] [LinearOrder V]
    (isObj : Bool) (ord : P ≃ Fin (Fintype.card P)) (Δ f e t : ℕ)
    (s : LiveState P V) (acts : List (ObjectAction P V)) :
    s.sent <+: (liveStepList isObj ord Δ f e t s acts).sent := by
  induction acts generalizing s with
  | nil => exact List.prefix_refl _
  | cons a rest ih => exact (liveStep_sent_prefix isObj ord Δ f e t s a).trans (ih _)

theorem liveStep_delivered_subset {P V : Type*} [Fintype P] [DecidableEq P] [LinearOrder V]
    (isObj : Bool) (ord : P ≃ Fin (Fintype.card P)) (Δ f e t : ℕ)
    (s : LiveState P V) (a : ObjectAction P V) :
    s.delivered ⊆ (liveStep isObj ord Δ f e t s a).delivered := by
  cases a with
  | crash _ | tick _ | propose _ _ => exact Finset.Subset.refl _
  | deliver id =>
    dsimp only [liveStep]
    cases s.sent[id]? with
    | none => exact Finset.Subset.refl _
    | some _ => exact Finset.subset_insert _ _

theorem liveStepList_delivered_subset {P V : Type*} [Fintype P] [DecidableEq P] [LinearOrder V]
    (isObj : Bool) (ord : P ≃ Fin (Fintype.card P)) (Δ f e t : ℕ)
    (s : LiveState P V) (acts : List (ObjectAction P V)) :
    s.delivered ⊆ (liveStepList isObj ord Δ f e t s acts).delivered := by
  induction acts generalizing s with
  | nil => exact Finset.Subset.refl _
  | cons a rest ih => exact (liveStep_delivered_subset isObj ord Δ f e t s a).trans (ih _)

theorem liveStep_crashed_subset {P V : Type*} [Fintype P] [DecidableEq P] [LinearOrder V]
    (isObj : Bool) (ord : P ≃ Fin (Fintype.card P)) (Δ f e t : ℕ)
    (s : LiveState P V) (a : ObjectAction P V) :
    s.crashed ⊆ (liveStep isObj ord Δ f e t s a).crashed := by
  cases a with
  | crash _ => exact Finset.subset_insert _ _
  | tick _ | propose _ _ => exact Finset.Subset.refl _
  | deliver id =>
    dsimp only [liveStep]
    cases s.sent[id]? <;> exact Finset.Subset.refl _

theorem liveStepList_crashed_subset {P V : Type*} [Fintype P] [DecidableEq P] [LinearOrder V]
    (isObj : Bool) (ord : P ≃ Fin (Fintype.card P)) (Δ f e t : ℕ)
    (s : LiveState P V) (acts : List (ObjectAction P V)) :
    s.crashed ⊆ (liveStepList isObj ord Δ f e t s acts).crashed := by
  induction acts generalizing s with
  | nil => exact Finset.Subset.refl _
  | cons a rest ih => exact (liveStep_crashed_subset isObj ord Δ f e t s a).trans (ih _)

theorem liveRun_stateBefore_sent_prefix {P V : Type*} [Fintype P] [DecidableEq P] [LinearOrder V]
    (isObj : Bool) (ord : P ≃ Fin (Fintype.card P)) (Δ f e : ℕ) (L : LiveRun P V)
    {t₁ t₂ : ℕ} (h : t₁ ≤ t₂) :
    (L.stateBefore isObj ord Δ f e t₁).sent <+: (L.stateBefore isObj ord Δ f e t₂).sent := by
  induction h with
  | refl => exact List.prefix_refl _
  | step _ ih => exact ih.trans (liveStepList_sent_prefix isObj ord Δ f e _ _ _)

theorem liveRun_stateBefore_crashed_subset {P V : Type*} [Fintype P] [DecidableEq P] [LinearOrder V]
    (isObj : Bool) (ord : P ≃ Fin (Fintype.card P)) (Δ f e : ℕ) (L : LiveRun P V)
    {t₁ t₂ : ℕ} (h : t₁ ≤ t₂) :
    (L.stateBefore isObj ord Δ f e t₁).crashed ⊆ (L.stateBefore isObj ord Δ f e t₂).crashed := by
  induction h with
  | refl => exact Finset.Subset.refl _
  | step _ ih => exact ih.trans (liveStepList_crashed_subset isObj ord Δ f e _ _ _)

/-- Helper: extracting a packet from `sent[id]?` under a list prefix preserves `id` and `pkt`. -/
theorem getElem?_of_prefix {α : Type*} {l₁ l₂ : List α} (hp : l₁ <+: l₂) {id : ℕ} {x : α}
    (h : l₁[id]? = some x) : l₂[id]? = some x := by
  obtain ⟨rest, rfl⟩ := hp
  have hlt : id < l₁.length := by
    by_contra hge
    rw [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at h
    cases h
  rw [List.getElem?_append_left hlt]; exact h

/-- Monotonicity relation on per-process local states across protocol steps. -/
abbrev LocalStateMono {P V : Type*} (st st' : FastLocalState P V) : Prop :=
  (st.started = true → st'.started = true) ∧
  (st.bal ≤ st'.bal) ∧
  (∀ w, st.decided = some w → st'.decided = some w) ∧
  (st.knownVal.isSome = true → st'.knownVal.isSome = true) ∧
  (st.initial.isSome = true → st'.initial.isSome = true) ∧
  (∀ q n, st.lastHeard q = some n → ∃ m, st'.lastHeard q = some m ∧ n ≤ m) ∧
  (∀ b v q, st.twoBs b v q = true → st'.twoBs b v q = true) ∧
  (∀ b, st.sent2A b = true → st'.sent2A b = true)

private theorem localStateMono_refl {P V : Type*} (st : FastLocalState P V) :
    LocalStateMono st st :=
  ⟨id, le_rfl, fun _ h => h, id, id, fun _ n h => ⟨n, h, le_rfl⟩,
    fun _ _ _ h => h, fun _ h => h⟩

private theorem localStateMono_trans {P V : Type*} {s₁ s₂ s₃ : FastLocalState P V}
    (h1 : LocalStateMono s₁ s₂) (h2 : LocalStateMono s₂ s₃) : LocalStateMono s₁ s₃ :=
  ⟨fun h => h2.1 (h1.1 h), h1.2.1.trans h2.2.1,
    fun w h => h2.2.2.1 w (h1.2.2.1 w h),
    fun h => h2.2.2.2.1 (h1.2.2.2.1 h),
    fun h => h2.2.2.2.2.1 (h1.2.2.2.2.1 h),
    fun q n h => by
      obtain ⟨m₁, hm₁, hle₁⟩ := h1.2.2.2.2.2.1 q n h
      obtain ⟨m₂, hm₂, hle₂⟩ := h2.2.2.2.2.2.1 q m₁ hm₁
      exact ⟨m₂, hm₂, hle₁.trans hle₂⟩,
    fun b v q h => h2.2.2.2.2.2.2.1 b v q (h1.2.2.2.2.2.2.1 b v q h),
    fun b h => h2.2.2.2.2.2.2.2 b (h1.2.2.2.2.2.2.2 b h)⟩

/-- Monotonicity of `started`, `bal`, `decided`, `knownVal.isSome`, `initial.isSome`,
`lastHeard`, `twoBs`, and `sent2A` across a single `liveStep`. -/
theorem liveStep_local_mono {P V : Type*} [Fintype P] [DecidableEq P] [LinearOrder V]
    (isObj : Bool) (ord : P ≃ Fin (Fintype.card P)) (Δ f e t : ℕ)
    (s : LiveState P V) (a : ObjectAction P V) (p : P) :
    LocalStateMono (s.proc p) ((liveStep isObj ord Δ f e t s a).proc p) := by
  cases a with
  | crash _ => exact localStateMono_refl (s.proc p)
  | tick r =>
    by_cases hpr : p = r
    · subst hpr
      rw [liveStep_tick, liveApplyOut_proc]; simp only [ite_true]
      by_cases h1 : (!isObj) = true ∧ (!(s.proc p).started) = true
      · have hobj : isObj = false := by cases isObj <;> simp at h1 ⊢
        have hst0 : (s.proc p).started = false := by
          cases h : (s.proc p).started <;> simp [h] at h1 ⊢
        subst hobj
        rw [fastOnTick_task_not_started ord Δ e p t (s.proc p) hst0]
        dsimp only []
        cases hi : (s.proc p).initial with
        | none =>
          exact ⟨fun _ => rfl, le_rfl, fun _ h => h, id, fun h => by simp [hi] at h,
            fun _ n h => ⟨n, h, le_rfl⟩, fun _ _ _ h => h, fun _ h => h⟩
        | some v =>
          split_ifs with hfd
          · refine ⟨fun _ => rfl, le_rfl, ?_, id, fun _ => by simp,
              fun _ n h => ⟨n, h, le_rfl⟩, fun _ _ _ h => h, fun _ h => h⟩
            intro w hw
            have := Option.isNone_iff_eq_none.mp hfd.2.2.1
            rw [this] at hw; cases hw
          · exact ⟨fun _ => rfl, le_rfl, fun _ h => h, id, fun _ => by simp,
              fun _ n h => ⟨n, h, le_rfl⟩, fun _ _ _ h => h, fun _ h => h⟩
      · rw [fastOnTick_of_not_start isObj ord Δ e p t (s.proc p) h1]
        split_ifs <;> exact localStateMono_refl (s.proc p)
    · simpa [liveStep_tick, hpr] using localStateMono_refl (s.proc p)
  | propose r v =>
    by_cases hpr : p = r
    · subst hpr
      rw [liveStep_propose, liveApplyOut_proc]; simp only [ite_true]
      have hkv : ∀ (kv : Option V), kv.isSome = true → (kv.or (some v)).isSome = true := by
        intro kv h; cases kv <;> simp [Option.or] at h ⊢
      cases hv : (s.proc p).val with
      | none =>
        rw [fastOnPropose_of_val_none ord e p t v (s.proc p) hv]
        split_ifs with h2
        · refine ⟨id, le_rfl, ?_, hkv _, fun _ => rfl, fun _ n h => ⟨n, h, le_rfl⟩,
            fun _ _ _ h => h, fun _ h => h⟩
          intro w hw
          have := Option.isNone_iff_eq_none.mp h2.2.1
          rw [this] at hw; cases hw
        · exact ⟨id, le_rfl, fun _ h => h, hkv _, fun _ => rfl, fun _ n h => ⟨n, h, le_rfl⟩,
            fun _ _ _ h => h, fun _ h => h⟩
      | some v0 =>
        rw [fastOnPropose_of_val_some ord e p t v v0 (s.proc p) hv]
        exact ⟨id, le_rfl, fun _ h => h, hkv _, id, fun _ n h => ⟨n, h, le_rfl⟩,
          fun _ _ _ h => h, fun _ h => h⟩
    · simpa [liveStep_propose, hpr] using localStateMono_refl (s.proc p)
  | deliver pid =>
    cases hget : s.sent[pid]? with
    | none =>
      rw [liveStep_deliver_none _ _ _ _ _ _ hget]; exact localStateMono_refl (s.proc p)
    | some pkt =>
      rw [liveStep_deliver_some _ _ _ _ _ _ hget, liveApplyOut_proc]
      by_cases hpd : p = pkt.pkt.dest
      · subst hpd
        simp only [ite_true]
        cases pkt.pkt.body with
        | propose v =>
          rw [fastOnRecv_propose]; dsimp only []
          split_ifs <;> exact localStateMono_refl (s.proc pkt.pkt.dest)
        | oneA b =>
          rw [fastOnRecv_oneA]
          split_ifs with hlt
          · exact ⟨id, Nat.le_of_lt hlt, fun _ h => h, id, id, fun _ n h => ⟨n, h, le_rfl⟩,
              fun _ _ _ h => h, fun _ h => h⟩
          · exact localStateMono_refl (s.proc pkt.pkt.dest)
        | oneB b vb vl pr dc =>
          rw [fastOnRecv_oneB]; dsimp only []
          split_ifs <;>
            first
            | exact localStateMono_refl (s.proc pkt.pkt.dest)
            | (split
               · exact ⟨id, le_rfl, fun _ h => h, id, id, fun _ n h => ⟨n, h, le_rfl⟩,
                   fun _ _ _ h => h, fun b' hb' => by by_cases hbb : b' = b <;> simp [hbb, hb']⟩
               · exact localStateMono_refl (s.proc pkt.pkt.dest))
        | twoA b v =>
          rw [fastOnRecv_twoA]
          split_ifs with hle
          · exact ⟨id, hle.1, fun _ h => h, id, id, fun _ n h => ⟨n, h, le_rfl⟩,
              fun _ _ _ h => h, fun _ h => h⟩
          · exact localStateMono_refl (s.proc pkt.pkt.dest)
        | twoB b v =>
          rw [fastOnRecv_twoB]; dsimp only []
          split_ifs with htr
          · refine ⟨id, le_rfl, ?_, id, id, fun _ n h => ⟨n, h, le_rfl⟩,
              fun b' v' q htb => by
                by_cases h : b' = b ∧ v' = v ∧ q = pkt.pkt.src <;> simp [h, htb],
              fun _ h => h⟩
            intro w hw
            have := Option.isNone_iff_eq_none.mp htr.1
            rw [this] at hw; cases hw
          · exact ⟨id, le_rfl, fun _ h => h, id, id, fun _ n h => ⟨n, h, le_rfl⟩,
              fun b' v' q htb => by
                by_cases h : b' = b ∧ v' = v ∧ q = pkt.pkt.src <;> simp [h, htb],
              fun _ h => h⟩
        | decide v =>
          rw [fastOnRecv_decide]
          split_ifs with hdec
          · refine ⟨id, le_rfl, ?_, id, id, fun _ n h => ⟨n, h, le_rfl⟩,
              fun _ _ _ h => h, fun _ h => h⟩
            intro w hw
            have := Option.isNone_iff_eq_none.mp hdec
            rw [this] at hw; cases hw
          · exact localStateMono_refl (s.proc pkt.pkt.dest)
        | heartbeat ts =>
          rw [fastOnRecv_heartbeat]
          refine ⟨id, le_rfl, fun _ h => h, id, id, ?_, fun _ _ _ h => h, fun _ h => h⟩
          intro q n hq
          by_cases hqs : q = pkt.pkt.src
          · rw [hqs] at hq ⊢
            refine ⟨max (((s.proc pkt.pkt.dest).lastHeard pkt.pkt.src).getD 0) ts,
              by simp [Function.update], ?_⟩
            simp [hq]
          · exact ⟨n, by simp [Function.update, hqs, hq], le_rfl⟩
        | wakeup v =>
          rw [fastOnRecv_wakeup]
          refine ⟨id, le_rfl, fun _ h => h, ?_, id, fun _ n h => ⟨n, h, le_rfl⟩,
            fun _ _ _ h => h, fun _ h => h⟩
          intro h; cases (s.proc pkt.pkt.dest).knownVal <;> simp [Option.or] at h ⊢
      · simp only [hpd, ite_false]; exact localStateMono_refl (s.proc p)

theorem liveStepList_local_mono {P V : Type*} [Fintype P] [DecidableEq P] [LinearOrder V]
    (isObj : Bool) (ord : P ≃ Fin (Fintype.card P)) (Δ f e t : ℕ)
    (s : LiveState P V) (acts : List (ObjectAction P V)) (p : P) :
    LocalStateMono (s.proc p) ((liveStepList isObj ord Δ f e t s acts).proc p) := by
  induction acts generalizing s with
  | nil => exact localStateMono_refl (s.proc p)
  | cons a rest ih =>
    exact localStateMono_trans (liveStep_local_mono isObj ord Δ f e t s a p)
      (ih (liveStep isObj ord Δ f e t s a))

theorem liveRun_local_mono {P V : Type*} [Fintype P] [DecidableEq P] [LinearOrder V]
    (isObj : Bool) (ord : P ≃ Fin (Fintype.card P)) (Δ f e : ℕ) (L : LiveRun P V)
    {t₁ t₂ : ℕ} (hle : t₁ ≤ t₂) (p : P) :
    LocalStateMono ((L.stateBefore isObj ord Δ f e t₁).proc p)
      ((L.stateBefore isObj ord Δ f e t₂).proc p) := by
  induction hle with
  | refl => exact localStateMono_refl _
  | @step k _ ih =>
    exact localStateMono_trans ih
      (liveStepList_local_mono isObj ord Δ f e k (L.stateBefore isObj ord Δ f e k) (L.events k) p)

/-! ### Part 4: Packet Delivery Witness & Heartbeat / `Ω` Stabilization -/

/-- If packet `id` is present in `s.sent`, not yet delivered in `s.delivered`, and becomes
delivered after `liveStepList t s acts`, then `acts` splits as `xs ++ .deliver id :: ys` with
`id ∉ (stepList xs).delivered`. -/
theorem liveStepList_delivered_split {P V : Type*} [Fintype P] [DecidableEq P] [LinearOrder V]
    {isObj : Bool} {ord : P ≃ Fin (Fintype.card P)} {Δ f e t : ℕ}
    {s : LiveState P V} {acts : List (ObjectAction P V)} {id : ℕ}
    (hnot : id ∉ s.delivered)
    (hmem : id ∈ (liveStepList isObj ord Δ f e t s acts).delivered) :
    ∃ xs ys, acts = xs ++ .deliver id :: ys ∧
      id ∉ (liveStepList isObj ord Δ f e t s xs).delivered := by
  induction acts generalizing s with
  | nil => exact False.elim (hnot hmem)
  | cons a rest ih =>
    by_cases hin : id ∈ (liveStep isObj ord Δ f e t s a).delivered
    · have ha : a = .deliver id := by
        cases a with
        | crash _ | tick _ | propose _ _ => exact False.elim (hnot hin)
        | deliver id' =>
          dsimp only [liveStep] at hin
          cases hget : s.sent[id']? with
          | none => rw [hget] at hin; exact False.elim (hnot hin)
          | some _ =>
            rw [hget] at hin
            simp only [liveApplyOut, Finset.mem_insert] at hin
            rcases hin with rfl | hold
            · rfl
            · exact False.elim (hnot hold)
      subst ha
      exact ⟨[], rest, rfl, hnot⟩
    · obtain ⟨xs, ys, hsplit, hnot'⟩ := ih hin hmem
      exact ⟨a :: xs, ys, by simp [hsplit], hnot'⟩

/-- If packet `id` is delivered at or before `stateBefore T`, then there exist `t < T` and a split
`L.events t = xs ++ .deliver id :: ys` where `id` is delivered to `pkt.pkt.dest` at `t`. -/
theorem liveRun_delivered_witness {P V : Type*} [Fintype P] [DecidableEq P] [LinearOrder V]
    {isObj : Bool} {ord : P ≃ Fin (Fintype.card P)} {Δ f e : ℕ} {L : LiveRun P V}
    {T id : ℕ} (hdel : id ∈ (L.stateBefore isObj ord Δ f e T).delivered) :
    ∃ t < T, ∃ xs ys, L.events t = xs ++ .deliver id :: ys ∧
      id ∉ (liveStepList isObj ord Δ f e t (L.stateBefore isObj ord Δ f e t) xs).delivered := by
  induction T with
  | zero => exact False.elim (Finset.notMem_empty id hdel)
  | succ k ih =>
    by_cases hprev : id ∈ (L.stateBefore isObj ord Δ f e k).delivered
    · obtain ⟨t, ht, xs, ys, heq, hnot⟩ := ih hprev
      exact ⟨t, Nat.lt_succ_of_lt ht, xs, ys, heq, hnot⟩
    · obtain ⟨xs, ys, heq, hnot⟩ := liveStepList_delivered_split hprev hdel
      exact ⟨k, Nat.lt_succ_self k, xs, ys, heq, hnot⟩

/-- Every packet in `(L.stateBefore t).sent` has `pkt.sendTime < t`, and if `pkt.pkt.src` was
already crashed by `stateAfter tc`, then `pkt.sendTime ≤ tc`. Moreover, every `.heartbeat ts`
packet satisfies `ts = pkt.sendTime`, and every `lastHeard q = some ts` comes from a sent
`.heartbeat ts` packet from `q`. -/
theorem liveRun_heartbeat_sound {P V : Type*} [Fintype P] [DecidableEq P] [LinearOrder V]
    {isObj : Bool} {ord : P ≃ Fin (Fintype.card P)} {Δ f e : ℕ} {L : LiveRun P V}
    (hval : L.Valid isObj ord Δ f e) (T : ℕ) :
    (∀ pkt ∈ (L.stateBefore isObj ord Δ f e T).sent,
      pkt.sendTime < T ∧
      (∀ ts, pkt.pkt.body = .heartbeat ts → ts = pkt.sendTime) ∧
      (∀ tc, pkt.pkt.src ∈ (L.stateAfter isObj ord Δ f e tc).crashed → pkt.sendTime ≤ tc)) ∧
    (∀ p q ts, ((L.stateBefore isObj ord Δ f e T).proc p).lastHeard q = some ts →
      ∃ pkt ∈ (L.stateBefore isObj ord Δ f e T).sent,
        pkt.pkt.src = q ∧ pkt.pkt.body = .heartbeat ts) := by
  have hstep : ∀ (k : ℕ) (acts : List (ObjectAction P V)) (s : LiveState P V),
      LiveListEnabled isObj ord Δ f e k s acts →
      (∀ p tc, p ∈ (L.stateAfter isObj ord Δ f e tc).crashed → tc < k → p ∈ s.crashed) →
      (∀ pkt ∈ s.sent,
        pkt.sendTime ≤ k ∧
        (∀ ts, pkt.pkt.body = .heartbeat ts → ts = pkt.sendTime) ∧
        (∀ tc, pkt.pkt.src ∈ (L.stateAfter isObj ord Δ f e tc).crashed → pkt.sendTime ≤ tc)) →
      (∀ p q ts, (s.proc p).lastHeard q = some ts →
        ∃ pkt ∈ s.sent, pkt.pkt.src = q ∧ pkt.pkt.body = .heartbeat ts) →
      (∀ pkt ∈ (liveStepList isObj ord Δ f e k s acts).sent,
        pkt.sendTime ≤ k ∧
        (∀ ts, pkt.pkt.body = .heartbeat ts → ts = pkt.sendTime) ∧
        (∀ tc, pkt.pkt.src ∈ (L.stateAfter isObj ord Δ f e tc).crashed → pkt.sendTime ≤ tc)) ∧
      (∀ p q ts, ((liveStepList isObj ord Δ f e k s acts).proc p).lastHeard q = some ts →
        ∃ pkt ∈ (liveStepList isObj ord Δ f e k s acts).sent,
          pkt.pkt.src = q ∧ pkt.pkt.body = .heartbeat ts) := by
    intro k acts
    induction acts with
    | nil => intro _ _ _ h1 h2; exact ⟨h1, h2⟩
    | cons a rest iha =>
      intro s hen hcr h1 h2
      have hcr' : ∀ p tc, p ∈ (L.stateAfter isObj ord Δ f e tc).crashed → tc < k →
          p ∈ (liveStep isObj ord Δ f e k s a).crashed :=
        fun p tc hp hlt => liveStep_crashed_subset isObj ord Δ f e k s a (hcr p tc hp hlt)
      have h1' : ∀ pkt ∈ (liveStep isObj ord Δ f e k s a).sent,
          pkt.sendTime ≤ k ∧
          (∀ ts, pkt.pkt.body = .heartbeat ts → ts = pkt.sendTime) ∧
          (∀ tc, pkt.pkt.src ∈ (L.stateAfter isObj ord Δ f e tc).crashed → pkt.sendTime ≤ tc) := by
        intro pkt hm
        cases a with
        | crash _ => exact h1 pkt hm
        | tick p =>
          rcases List.mem_append.mp hm with ho | hn
          · exact h1 pkt ho
          · obtain ⟨hsrc, hst, hpair⟩ := mem_mkTimedPackets_iff.mp hn
            refine ⟨le_of_eq hst, ?_, fun tc htc => ?_⟩
            · intro ts hts
              by_cases hst0 : (!isObj) = true ∧ (!(s.proc p).started) = true
              · have hobj : isObj = false := by cases isObj <;> simp at hst0 ⊢
                have hstf : (s.proc p).started = false := by
                  cases h : (s.proc p).started <;> simp [h] at hst0 ⊢
                subst hobj
                rw [fastOnTick_task_not_started ord Δ e p k (s.proc p) hstf] at hpair
                cases hi : (s.proc p).initial with
                | none => rw [hi] at hpair; cases hpair
                | some v =>
                  rw [hi] at hpair
                  split_ifs at hpair
                  · rcases List.mem_append.mp hpair with ha | hb
                    · have hbd : pkt.pkt.body = _ := ((mem_broadcastOthers_iff ord p _ _).mp ha).2
                      rw [hts] at hbd; cases hbd
                    · have hbd : pkt.pkt.body = _ := ((mem_broadcastOthers_iff ord p _ _).mp hb).2
                      rw [hts] at hbd; cases hbd
                  · have hbd : pkt.pkt.body = _ := ((mem_broadcastOthers_iff ord p _ _).mp hpair).2
                    rw [hts] at hbd; cases hbd
              · rw [fastOnTick_of_not_start isObj ord Δ e p k (s.proc p) hst0] at hpair
                by_cases h2d : 2 * Δ ≤ k
                · simp only [h2d, ↓reduceIte] at hpair
                  split_ifs at hpair
                  · rcases List.mem_append.mp hpair with ha | hb
                    · have hbd : pkt.pkt.body = _ := ((mem_broadcastOthers_iff ord p _ _).mp ha).2
                      rw [hts] at hbd; injection hbd with heq; exact heq.trans hst.symm
                    · have hbd : pkt.pkt.body = _ := (mem_broadcastAll_iff ord _ _).mp hb
                      rw [hts] at hbd; cases hbd
                  · have hbd : pkt.pkt.body = _ := ((mem_broadcastOthers_iff ord p _ _).mp hpair).2
                    rw [hts] at hbd; injection hbd with heq; exact heq.trans hst.symm
                · simp only [h2d, ↓reduceIte] at hpair; cases hpair
            · by_contra hgt
              exact hen.1 (hcr p tc (hsrc ▸ htc) (Nat.lt_of_not_ge (fun h => hgt (hst.symm ▸ h))))
        | propose p v =>
          rcases List.mem_append.mp hm with ho | hn
          · exact h1 pkt ho
          · obtain ⟨hsrc, hst, hpair⟩ := mem_mkTimedPackets_iff.mp hn
            refine ⟨le_of_eq hst, ?_, fun tc htc => ?_⟩
            · intro ts hts
              cases hv : (s.proc p).val with
              | none =>
                rw [fastOnPropose_of_val_none ord e p k v (s.proc p) hv] at hpair
                split_ifs at hpair
                · dsimp only [] at hpair
                  rcases List.mem_append.mp hpair with h12 | hc
                  · rcases List.mem_append.mp h12 with ha | hb
                    · have hbd : pkt.pkt.body = _ := ((mem_broadcastOthers_iff ord p _ _).mp ha).2
                      rw [hts] at hbd; cases hbd
                    · have hbd : pkt.pkt.body = _ := ((mem_broadcastOthers_iff ord p _ _).mp hb).2
                      rw [hts] at hbd; cases hbd
                  · have hbd : pkt.pkt.body = _ := ((mem_broadcastOthers_iff ord p _ _).mp hc).2
                    rw [hts] at hbd; cases hbd
                · dsimp only [] at hpair
                  rcases List.mem_append.mp hpair with ha | hb
                  · have hbd : pkt.pkt.body = _ := ((mem_broadcastOthers_iff ord p _ _).mp ha).2
                    rw [hts] at hbd; cases hbd
                  · have hbd : pkt.pkt.body = _ := ((mem_broadcastOthers_iff ord p _ _).mp hb).2
                    rw [hts] at hbd; cases hbd
              | some v0 =>
                rw [fastOnPropose_of_val_some ord e p k v v0 (s.proc p) hv] at hpair
                have hbd : pkt.pkt.body = _ := ((mem_broadcastOthers_iff ord p _ _).mp hpair).2
                rw [hts] at hbd; cases hbd
            · by_contra hgt
              exact hen.1.2 (hcr p tc (hsrc ▸ htc) (Nat.lt_of_not_ge (fun h => hgt (hst.symm ▸ h))))
        | deliver id =>
          obtain ⟨pkt0, hget, _, hnc⟩ := hen.1
          simp only [liveStep, hget, liveApplyOut, List.mem_append] at hm
          rcases hm with ho | hn
          · exact h1 pkt ho
          · obtain ⟨hsrc, hst, hpair⟩ := mem_mkTimedPackets_iff.mp hn
            refine ⟨le_of_eq hst, ?_, fun tc htc => ?_⟩
            · intro ts hts
              cases hbd0 : pkt0.pkt.body with
              | heartbeat _ =>
                rw [hbd0, fastOnRecv_heartbeat] at hpair; cases hpair
              | wakeup _ =>
                rw [hbd0, fastOnRecv_wakeup] at hpair; cases hpair
              | propose _ | oneA _ | twoA _ _ =>
                rw [hbd0] at hpair
                first
                | (rw [fastOnRecv_propose] at hpair; dsimp only [] at hpair)
                | rw [fastOnRecv_oneA] at hpair
                | rw [fastOnRecv_twoA] at hpair
                split_ifs at hpair <;>
                  first
                  | cases hpair
                  | (simp only [List.mem_singleton, Prod.mk.injEq] at hpair
                     rw [hts] at hpair; cases hpair.2)
              | twoB _ _ | decide _ =>
                rw [hbd0] at hpair
                first
                | (rw [fastOnRecv_twoB] at hpair; dsimp only [] at hpair)
                | rw [fastOnRecv_decide] at hpair
                split_ifs at hpair
                · have hbd : pkt.pkt.body = _ :=
                    ((mem_broadcastOthers_iff ord pkt0.pkt.dest _ _).mp hpair).2
                  rw [hts] at hbd; cases hbd
                · cases hpair
              | oneB _ _ _ _ _ =>
                rw [hbd0, fastOnRecv_oneB] at hpair; dsimp only [] at hpair
                split_ifs at hpair <;>
                  first
                  | cases hpair
                  | (split at hpair
                     · have hbd : pkt.pkt.body = _ := (mem_broadcastAll_iff ord _ _).mp hpair
                       rw [hts] at hbd; cases hbd
                     · cases hpair)
            · by_contra hgt
              exact hnc (hcr pkt0.pkt.dest tc (hsrc ▸ htc)
                (Nat.lt_of_not_ge (fun h => hgt (hst.symm ▸ h))))
      have h2' : ∀ p q ts, ((liveStep isObj ord Δ f e k s a).proc p).lastHeard q = some ts →
          ∃ pkt ∈ (liveStep isObj ord Δ f e k s a).sent,
            pkt.pkt.src = q ∧ pkt.pkt.body = .heartbeat ts := by
        intro p q ts hlh
        have hlift : ∀ (h0 : (s.proc p).lastHeard q = some ts),
            ∃ pkt ∈ (liveStep isObj ord Δ f e k s a).sent,
              pkt.pkt.src = q ∧ pkt.pkt.body = .heartbeat ts := by
          intro h0
          obtain ⟨pkt0, hm0, a1, a2⟩ := h2 p q ts h0
          exact ⟨pkt0, (liveStep_sent_prefix isObj ord Δ f e k s a).subset hm0, a1, a2⟩
        cases a with
        | crash _ => exact hlift hlh
        | tick r =>
          by_cases hpr : p = r
          · subst hpr
            have heq : (fastOnTick isObj ord Δ e p k (s.proc p)).nextState.lastHeard =
                (s.proc p).lastHeard := by
              by_cases h1 : (!isObj) = true ∧ (!(s.proc p).started) = true
              · have hobj : isObj = false := by cases isObj <;> simp at h1 ⊢
                have hstf : (s.proc p).started = false := by
                  cases h : (s.proc p).started <;> simp [h] at h1 ⊢
                subst hobj
                rw [fastOnTick_task_not_started ord Δ e p k (s.proc p) hstf]
                cases (s.proc p).initial with
                | none => rfl
                | some _ => split_ifs <;> rfl
              · rw [fastOnTick_of_not_start isObj ord Δ e p k (s.proc p) h1]; split_ifs <;> rfl
            exact hlift (by simpa [liveStep, liveApplyOut, heq] using hlh)
          · exact hlift (by simpa [liveStep, liveApplyOut, hpr] using hlh)
        | propose r v =>
          by_cases hpr : p = r
          · subst hpr
            have heq : (fastOnPropose ord e p k v (s.proc p)).nextState.lastHeard =
                (s.proc p).lastHeard := by
              cases hv : (s.proc p).val with
              | none => rw [fastOnPropose_of_val_none ord e p k v (s.proc p) hv]; split_ifs <;> rfl
              | some v0 => rw [fastOnPropose_of_val_some ord e p k v v0 (s.proc p) hv]
            exact hlift (by simpa [liveStep, liveApplyOut, heq] using hlh)
          · exact hlift (by simpa [liveStep, liveApplyOut, hpr] using hlh)
        | deliver id =>
          obtain ⟨pkt0, hget, _, _⟩ := hen.1
          simp only [liveStep, hget, liveApplyOut] at hlh
          by_cases hpd : p = pkt0.pkt.dest
          · subst hpd
            simp only [ite_true] at hlh
            cases hbd : pkt0.pkt.body with
            | heartbeat ts0 =>
              rw [hbd, fastOnRecv_heartbeat] at hlh
              by_cases hqs : q = pkt0.pkt.src
              · subst hqs
                simp only [Function.update_self, Option.some.injEq] at hlh
                cases hprev : (s.proc pkt0.pkt.dest).lastHeard pkt0.pkt.src with
                | none =>
                  rw [hprev] at hlh
                  simp only [Option.getD_none, Nat.zero_max] at hlh
                  subst hlh
                  exact ⟨pkt0, (liveStep_sent_prefix isObj ord Δ f e k s (.deliver id)).subset
                    (List.mem_of_getElem? hget), rfl, hbd⟩
                | some prev =>
                  rw [hprev] at hlh
                  simp only [Option.getD_some] at hlh
                  rcases max_choice prev ts0 with hm | hm
                  · rw [hm] at hlh; subst hlh; exact hlift hprev
                  · rw [hm] at hlh; subst hlh
                    exact ⟨pkt0, (liveStep_sent_prefix isObj ord Δ f e k s (.deliver id)).subset
                      (List.mem_of_getElem? hget), rfl, hbd⟩
              · simp only [Function.update_of_ne hqs] at hlh
                exact hlift hlh
            | wakeup _ =>
              rw [hbd] at hlh
              exact hlift hlh
            | propose _ | oneA _ | twoA _ | twoB _ _ | decide _ =>
              rw [hbd] at hlh
              first
              | (rw [fastOnRecv_propose] at hlh; dsimp only [] at hlh)
              | rw [fastOnRecv_oneA] at hlh
              | rw [fastOnRecv_twoA] at hlh
              | (rw [fastOnRecv_twoB] at hlh; dsimp only [] at hlh)
              | rw [fastOnRecv_decide] at hlh
              split_ifs at hlh <;> exact hlift hlh
            | oneB _ _ _ _ _ =>
              rw [hbd, fastOnRecv_oneB] at hlh; dsimp only [] at hlh
              split_ifs at hlh <;> first | exact hlift hlh | (split at hlh <;> exact hlift hlh)
          · simp only [hpd, ite_false] at hlh; exact hlift hlh
      exact iha _ hen.2 hcr' h1' h2'
  induction T with
  | zero =>
    refine ⟨fun _ h => (by cases h), fun p q ts h => ?_⟩
    dsimp only [LiveRun.stateBefore, LiveRun.initState] at h
    rw [(hval.init_clean p).2.2.2.1 q] at h; cases h
  | succ k ih =>
    have hprev : ∀ pkt ∈ (L.stateBefore isObj ord Δ f e k).sent,
        pkt.sendTime ≤ k ∧
        (∀ ts, pkt.pkt.body = .heartbeat ts → ts = pkt.sendTime) ∧
        (∀ tc, pkt.pkt.src ∈ (L.stateAfter isObj ord Δ f e tc).crashed → pkt.sendTime ≤ tc) :=
      fun pkt hm => ⟨Nat.le_of_lt (ih.1 pkt hm).1, (ih.1 pkt hm).2.1, (ih.1 pkt hm).2.2⟩
    have hcr : ∀ p tc, p ∈ (L.stateAfter isObj ord Δ f e tc).crashed → tc < k →
        p ∈ (L.stateBefore isObj ord Δ f e k).crashed :=
      fun p tc hp hlt => liveRun_stateBefore_crashed_subset isObj ord Δ f e L hlt hp
    obtain ⟨h1, h2⟩ := hstep k (L.events k) (L.stateBefore isObj ord Δ f e k) (hval.enabled k)
      hcr hprev ih.2
    exact ⟨fun pkt hm => ⟨Nat.lt_succ_of_le (h1 pkt hm).1, (h1 pkt hm).2.1, (h1 pkt hm).2.2⟩, h2⟩

/-- In a valid task run (`isObj = false`), every correct process has `started = true` from time `1`
onward (after executing its initial `.tick` at `t = 0`). -/
theorem liveRun_started_of_pos {P V : Type*} [Fintype P] [DecidableEq P] [LinearOrder V]
    {ord : P ≃ Fin (Fintype.card P)} {Δ f e : ℕ} {L : LiveRun P V}
    (hval : L.Valid false ord Δ f e) {p : P} (hp : p ∈ L.Correct false ord Δ f e)
    {t : ℕ} (ht : 1 ≤ t) :
    ((L.stateBefore false ord Δ f e t).proc p).started = true := by
  have h1 : ((L.stateBefore false ord Δ f e 1).proc p).started = true := by
    have hmem : ObjectAction.tick p ∈ L.events 0 := hval.tick_live 0 p hp
    obtain ⟨xs, ys, hsplit⟩ := List.append_of_mem hmem
    have heq : L.stateBefore false ord Δ f e 1 =
        liveStepList false ord Δ f e 0
          (liveStep false ord Δ f e 0
            (liveStepList false ord Δ f e 0
              (L.stateBefore false ord Δ f e 0) xs) (.tick p)) ys := by
      change liveStepList false ord Δ f e 0 (L.stateBefore false ord Δ f e 0) (L.events 0) = _
      rw [hsplit, liveStepList_append, liveStepList_cons]
    rw [heq]
    apply (liveStepList_local_mono false ord Δ f e 0 _ ys p).1
    rw [liveStep_tick, liveApplyOut_proc]; simp only [ite_true]
    by_cases hst : ((liveStepList false ord Δ f e 0 (L.stateBefore false ord Δ f e 0) xs).proc
        p).started = true
    · rw [fastOnTick_of_not_start false ord Δ e p 0 _ (by simp [hst])]
      split_ifs <;> exact hst
    · have hstf : ((liveStepList false ord Δ f e 0 (L.stateBefore false ord Δ f e 0) xs).proc
          p).started = false := Bool.eq_false_iff.mpr hst
      rw [fastOnTick_task_not_started ord Δ e p 0 _ hstf]
      cases ((liveStepList false ord Δ f e 0 (L.stateBefore false ord Δ f e 0) xs).proc
          p).initial <;> first | rfl | (split_ifs <;> rfl)
  exact (liveRun_local_mono false ord Δ f e L ht p).1 h1

/-- At any timestamp `t ≥ 2 * Δ` (with `0 < Δ`), every correct process `q` broadcasts
`.heartbeat t` to every `p ≠ q` during timestamp `t`. -/
theorem liveRun_emits_heartbeat {P V : Type*} [Fintype P] [DecidableEq P] [LinearOrder V]
    {isObj : Bool} {ord : P ≃ Fin (Fintype.card P)} {Δ f e : ℕ} (hΔ : 0 < Δ)
    {L : LiveRun P V} (hval : L.Valid isObj ord Δ f e)
    {q p : P} (hq : q ∈ L.Correct isObj ord Δ f e) (hqp : p ≠ q)
    {t : ℕ} (ht : 2 * Δ ≤ t) :
    ∃ (id : ℕ) (pkt : TimedPacket P (FastMsg P V)),
      (L.stateAfter isObj ord Δ f e t).sent[id]? = some pkt ∧
      pkt.pkt.src = q ∧ pkt.pkt.dest = p ∧ pkt.pkt.body = .heartbeat t ∧ pkt.sendTime = t := by
  have hmem : ObjectAction.tick q ∈ L.events t := hval.tick_live t q hq
  obtain ⟨xs, ys, hsplit⟩ := List.append_of_mem hmem
  let s0 := liveStepList isObj ord Δ f e t (L.stateBefore isObj ord Δ f e t) xs
  have hnot_start : ¬ ((!isObj) = true ∧ (!(s0.proc q).started) = true) := by
    rintro ⟨hobj, hst⟩
    cases isObj with
    | true => cases hobj
    | false =>
      have hst1 : ((L.stateBefore false ord Δ f e t).proc q).started = true :=
        liveRun_started_of_pos hval hq (by omega)
      have hst2 : (s0.proc q).started = true :=
        (liveStepList_local_mono false ord Δ f e t _ xs q).1 hst1
      rw [hst2] at hst; cases hst
  have hhb_out :
      (p, FastMsg.heartbeat t) ∈ (fastOnTick isObj ord Δ e q t (s0.proc q)).outgoing := by
    rw [fastOnTick_of_not_start isObj ord Δ e q t (s0.proc q) hnot_start]
    simp only [ht, ↓reduceIte]
    split_ifs
    · exact List.mem_append_left _ ((mem_broadcastOthers_iff ord q _ _).mpr ⟨hqp, rfl⟩)
    · exact (mem_broadcastOthers_iff ord q _ _).mpr ⟨hqp, rfl⟩
  have hhb_pkt : (⟨⟨q, p, .heartbeat t⟩, t⟩ : TimedPacket P (FastMsg P V)) ∈
      (liveStep isObj ord Δ f e t s0 (.tick q)).sent := by
    exact List.mem_append_right _ (mem_mkTimedPackets_iff.mpr ⟨rfl, rfl, hhb_out⟩)
  have hpref : (liveStep isObj ord Δ f e t s0 (.tick q)).sent <+:
      (L.stateAfter isObj ord Δ f e t).sent := by
    change _ <+:
      (liveStepList isObj ord Δ f e t (L.stateBefore isObj ord Δ f e t) (L.events t)).sent
    rw [hsplit, liveStepList_append, liveStepList_cons]
    exact liveStepList_sent_prefix isObj ord Δ f e t _ ys
  obtain ⟨id, hid, hget⟩ := List.getElem_of_mem (hpref.subset hhb_pkt)
  exact ⟨id, ⟨⟨q, p, .heartbeat t⟩, t⟩, by rw [List.getElem?_eq_getElem hid, hget],
    rfl, rfl, rfl, rfl⟩

/-- **Strong Internal `Ω` Stabilization**: under `0 < Δ` and `2 * f + 1 ≤ |Π|`, there exist a
stabilization timestamp `T_Ω` and a correct process `ℓ` such that for every `t ≥ T_Ω`, every
correct `p`, and every prefix `xs` of `L.events t`, `p` outputs `omegaLeader ... = ℓ`! -/
theorem liveRun_omega_strong {P V : Type*} [Fintype P] [DecidableEq P] [LinearOrder V]
    {isObj : Bool} {ord : P ≃ Fin (Fintype.card P)} {Δ f e : ℕ}
    (hΔ : 0 < Δ) (hf : 2 * f + 1 ≤ Fintype.card P)
    {L : LiveRun P V} (hval : L.Valid isObj ord Δ f e) :
    ∃ T_Ω : ℕ, ∃ ℓ ∈ L.Correct isObj ord Δ f e,
      ∀ p ∈ L.Correct isObj ord Δ f e, ∀ t, T_Ω ≤ t →
        ∀ xs ys, L.events t = xs ++ ys →
          omegaLeader ord Δ p t
            ((liveStepList isObj ord Δ f e t (L.stateBefore isObj ord Δ f e t) xs).proc p).lastHeard
            = ℓ := by
  classical
  -- Step 1: Collect faulty processes into a Finset and bound their crash times by `T_crash`.
  let FaultySet : Finset P := Finset.univ.filter fun q => q ∈ L.Faulty isObj ord Δ f e
  let CorrectSet : Finset P := Finset.univ.filter fun q => q ∈ L.Correct isObj ord Δ f e
  have hmem_corr : ∀ q, q ∈ CorrectSet ↔ q ∈ L.Correct isObj ord Δ f e := by
    intro q; simp [CorrectSet]
  have hmem_fault : ∀ q, q ∈ FaultySet ↔ q ∈ L.Faulty isObj ord Δ f e := by
    intro q; simp [FaultySet]
  have hcorr_compl : ∀ q, q ∉ FaultySet ↔ q ∈ CorrectSet := by
    intro q
    simp only [hmem_fault, hmem_corr, LiveRun.Faulty, LiveRun.Correct, Set.mem_ofPred_eq,
      not_exists]
  have hF_le : FaultySet.card ≤ f := by
    obtain ⟨F, hFc, hF⟩ := hval.fault_bound
    exact (Finset.card_le_card fun q hq => hF q ((hmem_fault q).mp hq)).trans hFc
  have hC_ge : Fintype.card P - f ≤ CorrectSet.card := by
    have hunion : FaultySet ∪ CorrectSet = Finset.univ := by
      ext q; simp only [Finset.mem_union, Finset.mem_univ, iff_true]
      by_cases hq : q ∈ FaultySet
      · exact Or.inl hq
      · exact Or.inr ((hcorr_compl q).mp hq)
    have hdisj : Disjoint FaultySet CorrectSet :=
      Finset.disjoint_left.mpr fun q h1 h2 => ((hcorr_compl q).mpr h2) h1
    have hcard := Finset.card_union_of_disjoint hdisj
    rw [hunion, Finset.card_univ] at hcard
    omega
  have hC_ne : CorrectSet.Nonempty := Finset.card_pos.mp (by omega)
  let ℓ : P := ord.symm ((CorrectSet.image ord).min' (hC_ne.image ord))
  have hℓ_mem : ℓ ∈ CorrectSet := by
    have hmin := Finset.min'_mem (CorrectSet.image ord) (hC_ne.image ord)
    obtain ⟨q, hq, heq⟩ := Finset.mem_image.mp hmin
    have : ℓ = q := by dsimp only [ℓ]; rw [← heq, ord.symm_apply_apply]
    exact this ▸ hq
  -- Upper bound `T_crash` on crash times of all faulty processes.
  let crashTime : P → ℕ := fun q =>
    if h : ∃ tc, q ∈ (L.stateAfter isObj ord Δ f e tc).crashed then Classical.choose h else 0
  let T_crash : ℕ := FaultySet.sup crashTime
  have hcrash_le : ∀ q, q ∈ L.Faulty isObj ord Δ f e →
      ∃ tc ≤ T_crash, q ∈ (L.stateAfter isObj ord Δ f e tc).crashed := by
    intro q hq
    have hq' : ∃ tc, q ∈ (L.stateAfter isObj ord Δ f e tc).crashed := hq
    refine ⟨crashTime q, Finset.le_sup (f := crashTime) ((hmem_fault q).mpr hq), ?_⟩
    dsimp only [crashTime]
    simp only [hq', ↓reduceDIte]
    exact Classical.choose_spec hq'
  obtain ⟨gst, hps⟩ := hval.partial_sync
  let T_Ω : ℕ := max (max gst (2 * Δ)) (T_crash + 2 * Δ + 1) + Δ + 1
  refine ⟨T_Ω, ℓ, (hmem_corr ℓ).mp hℓ_mem, fun p hp t ht xs ys hsplit => ?_⟩
  let sMid := liveStepList isObj ord Δ f e t (L.stateBefore isObj ord Δ f e t) xs
  have halive : omegaAlive Δ p t (sMid.proc p).lastHeard = CorrectSet := by
    ext q
    rw [mem_omegaAlive_iff, hmem_corr]
    constructor
    · intro hq_alive
      by_contra hnot_corr
      have hqf : q ∈ L.Faulty isObj ord Δ f e := by
        have : q ∈ FaultySet := by
          by_contra hnf; exact hnot_corr ((hmem_corr q).mp ((hcorr_compl q).mp hnf))
        exact (hmem_fault q).mp this
      have hqp : q ≠ p := fun h => hnot_corr (h ▸ hp)
      rcases hq_alive with rfl | ⟨ts, hlh, hle_t⟩
      · exact hqp rfl
      · -- Lift `lastHeard` from `sMid` to `stateAfter t` (`stateBefore (t + 1)`).
        have hlh_after : ∃ m, ((L.stateBefore isObj ord Δ f e (t + 1)).proc p).lastHeard q =
            some m ∧ ts ≤ m := by
          change ∃ m, ((liveStepList isObj ord Δ f e t (L.stateBefore isObj ord Δ f e t)
            (L.events t)).proc p).lastHeard q = some m ∧ ts ≤ m
          rw [hsplit, liveStepList_append]
          exact (liveStepList_local_mono isObj ord Δ f e t sMid ys p).2.2.2.2.2.1 q ts hlh
        obtain ⟨m, hm, hts_m⟩ := hlh_after
        obtain ⟨pkt, hpkt_mem, hsrc, hhb⟩ := (liveRun_heartbeat_sound hval (t + 1)).2 p q m hm
        have hm_eq := (liveRun_heartbeat_sound hval (t + 1)).1 pkt hpkt_mem |>.2.1 m hhb
        obtain ⟨tc, htc_le, hq_cr⟩ := hcrash_le q hqf
        have hsend_le := (liveRun_heartbeat_sound hval (t + 1)).1 pkt hpkt_mem |>.2.2 tc
          (hsrc.symm ▸ hq_cr)
        omega
    · intro hq_corr
      by_cases hqp : q = p
      · exact Or.inl hqp
      · right
        -- `q` sent `heartbeat (t - Δ - 1)` which arrived at `p` by `t - 1` (`stateBefore t`).
        let t_send := t - Δ - 1
        have ht_send_ge : 2 * Δ ≤ t_send := by omega
        obtain ⟨id, pkt, hget_send, hsrc, hdst, hbody, hstime⟩ :=
          liveRun_emits_heartbeat hΔ hval hq_corr (Ne.symm hqp) ht_send_ge
        have hget_arr : (L.stateAfter isObj ord Δ f e (t - 1)).sent[id]? = some pkt :=
          getElem?_of_prefix
            (liveRun_stateBefore_sent_prefix isObj ord Δ f e L (by omega)) hget_send
        have hdel_arr : id ∈ (L.stateAfter isObj ord Δ f e (t - 1)).delivered :=
          hps (t - 1) id pkt hget_arr (hsrc ▸ hq_corr) (hdst ▸ hp) (by omega)
        have hdel_before : id ∈ (L.stateBefore isObj ord Δ f e t).delivered := by
          have : t - 1 + 1 = t := by omega
          simpa [LiveRun.stateAfter, this] using hdel_arr
        obtain ⟨td, htd_lt, dxs, dys, hd_split, _⟩ := liveRun_delivered_witness hdel_before
        -- At delivery of `id` during timestamp `td < t`, `p` updated `lastHeard q ≥ t_send`!
        let sD := liveStepList isObj ord Δ f e td (L.stateBefore isObj ord Δ f e td) dxs
        have hen_d : LiveActionEnabled isObj sD (.deliver id) := by
          have hle := hval.enabled td
          rw [hd_split, liveListEnabled_append] at hle
          exact hle.2.1
        obtain ⟨pktD, hgetD, _, _⟩ := hen_d
        have hpktD_eq : pktD = pkt := by
          have hpref1 : sD.sent <+: (L.stateBefore isObj ord Δ f e t).sent := by
            have h1 : sD.sent <+: (L.stateBefore isObj ord Δ f e (td + 1)).sent := by
              change sD.sent <+:
                (liveStepList isObj ord Δ f e td (L.stateBefore isObj ord Δ f e td)
                  (L.events td)).sent
              rw [hd_split, liveStepList_append]
              exact liveStepList_sent_prefix isObj ord Δ f e td sD (.deliver id :: dys)
            exact h1.trans (liveRun_stateBefore_sent_prefix isObj ord Δ f e L htd_lt)
          have h1 := getElem?_of_prefix hpref1 hgetD
          have h2 : (L.stateBefore isObj ord Δ f e t).sent[id]? = some pkt := by
            have : t - 1 + 1 = t := by omega
            simpa [LiveRun.stateAfter, this] using hget_arr
          exact Option.some.inj (h1.symm.trans h2)
        subst hpktD_eq
        have hlh_after_d : ∃ m0, ((liveStep isObj ord Δ f e td sD (.deliver id)).proc p).lastHeard q
            = some m0 ∧ t_send ≤ m0 := by
          refine ⟨max (((sD.proc p).lastHeard q).getD 0) t_send, ?_, le_max_right _ _⟩
          rw [liveStep_deliver_some _ _ _ _ _ _ hgetD, liveApplyOut_proc]
          simp [hdst, hsrc, hbody, fastOnRecv_heartbeat, Function.update]
        obtain ⟨m0, hm0, hle0⟩ := hlh_after_d
        -- Lift `lastHeard q` from `td` to `stateBefore (td + 1)` → `stateBefore t` → `sMid`.
        have hlh_td1 : ∃ m1, ((L.stateBefore isObj ord Δ f e (td + 1)).proc p).lastHeard q =
            some m1 ∧ m0 ≤ m1 := by
          change ∃ m1, ((liveStepList isObj ord Δ f e td (L.stateBefore isObj ord Δ f e td)
            (L.events td)).proc p).lastHeard q = some m1 ∧ m0 ≤ m1
          rw [hd_split, liveStepList_append, liveStepList_cons]
          exact (liveStepList_local_mono isObj ord Δ f e td _ dys p).2.2.2.2.2.1 q m0 hm0
        obtain ⟨m1, hm1, hle1⟩ := hlh_td1
        obtain ⟨m2, hm2, hle2⟩ :=
          (liveRun_local_mono isObj ord Δ f e L htd_lt p).2.2.2.2.2.1 q m1 hm1
        obtain ⟨m3, hm3, hle3⟩ :=
          (liveStepList_local_mono isObj ord Δ f e t _ xs p).2.2.2.2.2.1 q m2 hm2
        exact ⟨m3, hm3, by omega⟩
  exact omegaLeader_eq_of_alive_eq ord hC_ne halive

/-- **Internal `Ω` Correctness (Consensus Task)**: in every valid partially synchronous run of
`fastTaskProtocol` with `0 < Δ` and `2 * f + 1 ≤ |Π|`, `taskLeaderHistory` satisfies
`Cslib.Distributed.FailureDetectors.IsEventuallyLeader`. -/
theorem fastTask_omega_isEventuallyLeader {P V : Type*} [Fintype P] [DecidableEq P] [LinearOrder V]
    {ord : P ≃ Fin (Fintype.card P)} {Δ f e : ℕ}
    (hΔ : 0 < Δ) (hf : 2 * f + 1 ≤ Fintype.card P)
    {r : TaskRun P V} (hval : r.Valid (fastTaskProtocol ord Δ f e) Δ f) :
    IsEventuallyLeader (r.failurePattern (fastTaskProtocol ord Δ f e))
      (taskLeaderHistory ord Δ f e r) := by
  let π := fastTaskProtocol (V := V) ord Δ f e
  let L := liveRunOfTask ord Δ f e r
  obtain ⟨T_Ω, ℓ, hℓ, hstab⟩ := liveRun_omega_strong hΔ hf (liveRunOfTask_valid ord Δ f e hval)
  have hcorr : ∀ p, p ∈ L.Correct false ord Δ f e ↔ p ∈ (r.failurePattern π).Correct := by
    intro p
    rw [TaskRun.failurePattern_correct_eq]
    simp only [LiveRun.Correct, LiveRun.stateAfter, Set.mem_ofPred_eq, TaskRun.mem_correct_iff,
      TaskRun.stateAfter_eq, ← TaskRun.stateBefore_succ]
    constructor <;> intro h t
    · rw [← (liveRunOfTask_stateBefore ord Δ f e r (t + 1)).2.2.2]; exact h t
    · rw [(liveRunOfTask_stateBefore ord Δ f e r (t + 1)).2.2.2]; exact h t
  refine ⟨T_Ω, ℓ, (hcorr ℓ).mp hℓ, fun p hp t ht => ?_⟩
  have h1 := hstab p ((hcorr p).mpr hp) t ht [] (L.events t) rfl
  rw [liveStepList_nil] at h1
  rw [taskLeaderHistory_eq, ← (liveRunOfTask_stateBefore ord Δ f e r t).1]
  exact h1

/-- **Internal `Ω` Correctness (Consensus Object)**: in every valid partially synchronous run of
`fastObjectProtocol` with `0 < Δ` and `2 * f + 1 ≤ |Π|`, `objectLeaderHistory` satisfies
`Cslib.Distributed.FailureDetectors.IsEventuallyLeader`. -/
theorem fastObject_omega_isEventuallyLeader {P V : Type*} [Fintype P] [DecidableEq P]
    [LinearOrder V] {ord : P ≃ Fin (Fintype.card P)} {Δ f e : ℕ}
    (hΔ : 0 < Δ) (hf : 2 * f + 1 ≤ Fintype.card P)
    {r : ObjectRun P V} (hval : r.Valid (fastObjectProtocol ord Δ f e) Δ f) :
    IsEventuallyLeader (r.failurePattern (fastObjectProtocol ord Δ f e))
      (objectLeaderHistory ord Δ f e r) := by
  let π := fastObjectProtocol (V := V) ord Δ f e
  let L := liveRunOfObj ord Δ f e r
  obtain ⟨T_Ω, ℓ, hℓ, hstab⟩ := liveRun_omega_strong hΔ hf (liveRunOfObj_valid ord Δ f e hval)
  have hcorr : ∀ p, p ∈ L.Correct true ord Δ f e ↔ p ∈ (r.failurePattern π).Correct := by
    intro p
    rw [ObjectRun.failurePattern_correct_eq]
    simp only [LiveRun.Correct, LiveRun.stateAfter, Set.mem_ofPred_eq, ObjectRun.mem_correct_iff,
      ObjectRun.stateAfter_eq, ← ObjectRun.stateBefore_succ]
    constructor <;> intro h t
    · rw [← (liveRunOfObj_stateBefore ord Δ f e r (t + 1)).2.2.2]; exact h t
    · rw [(liveRunOfObj_stateBefore ord Δ f e r (t + 1)).2.2.2]; exact h t
  refine ⟨T_Ω, ℓ, (hcorr ℓ).mp hℓ, fun p hp t ht => ?_⟩
  have h1 := hstab p ((hcorr p).mpr hp) t ht [] (L.events t) rfl
  rw [liveStepList_nil] at h1
  rw [objectLeaderHistory_eq, ← (liveRunOfObj_stateBefore ord Δ f e r t).1]
  exact h1

end Papers.arxiv_2505_03627
