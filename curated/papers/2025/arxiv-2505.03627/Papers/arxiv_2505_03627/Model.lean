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

public import CslibFrontier.Computability.Distributed.Paxos.Liveness.AsyncQuorumProtocol
public import CslibFrontier.Computability.Distributed.FailureDetectors.Hierarchy
public import CslibFrontier.Computability.Distributed.ConcurrentObjects.Linearizability.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Card

/-!
# Partially Synchronous Crash-Stop Consensus Models (Task and Atomic Object)

Formalizes the partially synchronous crash-stop message-passing system model and definitions from
Section 2 (`sec:results`) and Appendix A (`section:object-def`) of Ryabinin, Gotsman, and Sutra,
*Revisiting Lower Bounds for Two-Step Consensus* (`arXiv:2505.03627`).

## Main definitions

* `TimedPacket`, `StepOut`: timestamped point-to-point packets (wrapping
  `Cslib.Distributed.Paxos.Packet`) and single-step local outputs.
* `TaskProtocol`, `TaskAction`, `TaskState`, `TaskRun`, `ValidTaskRun`: deterministic partially
  synchronous consensus task protocols and discrete-time timed-event executions with reliable links
  (post-GST delay bound `Δ`) and crash failures.
* `TaskRun.IsEFaultySync`, `TaskRun.IsTwoStepFor`, `TaskProtocol.IsFResilient`,
  `TaskProtocol.IsETwoStep`: Definitions 1–4 (`def:fast-task`) for consensus tasks.
* `consensusStep`, `consensusSeqSpec`, `ObjectProtocol`, `ObjectAction`, `ObjectState`,
  `ObjectRun`, `ValidObjectRun`: deterministic partially synchronous consensus object protocols
  with Herlihy–Wing linearizability (`Cslib.Distributed.ConcurrentObjects.IsLinearizable`) over the
  sequential consensus specification `consensusSeqSpec`.
* `ObjectRun.IsEFaultySync`, `ObjectRun.IsTwoStepFor`, `ObjectProtocol.IsFResilient`,
  `ObjectProtocol.IsETwoStep`: Definitions 1–3 and Definition 5 (`def:ets-obj`) for consensus
  objects.

## Main results

* `isLinearizable_consensus_agreement`, `isLinearizable_consensus_validity`: linearizability with
  respect to `consensusSeqSpec` implies consensus agreement and validity.
* `validObjectRun_history_wellFormed`: every valid object run generates a well-formed concurrent
  history.
* `taskRun_failurePattern`, `objectRun_failurePattern`: extraction of monotone
  `Cslib.Distributed.FailureDetectors.FailurePattern`s from runs.
-/

public section

namespace Papers.arxiv_2505_03627

open Cslib.Distributed.Paxos (Packet)
open Cslib.Distributed.FailureDetectors (FailurePattern LeaderHistory IsEventuallyLeader)
open Cslib.Distributed.ConcurrentObjects (Event History SeqSpec IsLinearizable)

/-! ### Shared Network Primitives -/

/-- A point-to-point network packet tagged with the discrete timestamp at which it was sent. -/
@[ext]
structure TimedPacket (P M : Type*) where
  /-- Underlying point-to-point packet (`src`, `dest`, `body`). -/
  pkt : Packet P M
  /-- Discrete timestamp when the packet was emitted. -/
  sendTime : ℕ

/-- Local output of a single atomic step at a process: updated local state, outgoing `(dest, msg)`
packets to send, and an optional decision value emitted during the step. -/
@[ext]
structure StepOut (P S M V : Type*) where
  /-- Updated local process state. -/
  nextState : S
  /-- Outgoing `(dest, body)` pairs sent by this process at the current timestamp. -/
  outgoing : List (P × M)
  /-- Optional decision value produced by this step. -/
  decideVal : Option V

/-- Package outgoing `(dest, msg)` pairs emitted by `src` at time `t` into `TimedPacket`s. -/
@[expose] def mkTimedPackets {P M : Type*} (src : P) (t : ℕ)
    (outgoing : List (P × M)) : List (TimedPacket P M) :=
  outgoing.map fun dm => ⟨⟨src, dm.1, dm.2⟩, t⟩

@[simp]
theorem mkTimedPackets_nil {P M : Type*} (src : P) (t : ℕ) :
    mkTimedPackets src t ([] : List (P × M)) = [] := rfl

@[simp]
theorem length_mkTimedPackets {P M : Type*} (src : P) (t : ℕ) (outgoing : List (P × M)) :
    (mkTimedPackets src t outgoing).length = outgoing.length :=
  List.length_map _

@[simp]
theorem mkTimedPackets_cons {P M : Type*} (src : P) (t : ℕ) (dm : P × M)
    (rest : List (P × M)) :
    mkTimedPackets src t (dm :: rest) = ⟨⟨src, dm.1, dm.2⟩, t⟩ :: mkTimedPackets src t rest := rfl

@[simp]
theorem mkTimedPackets_append {P M : Type*} (src : P) (t : ℕ) (xs ys : List (P × M)) :
    mkTimedPackets src t (xs ++ ys) = mkTimedPackets src t xs ++ mkTimedPackets src t ys :=
  List.map_append

theorem mkTimedPackets_eq_map {P M : Type*} (src : P) (t : ℕ) (outgoing : List (P × M)) :
    mkTimedPackets src t outgoing = outgoing.map fun dm => ⟨⟨src, dm.1, dm.2⟩, t⟩ := rfl

/-- Round index `t / Δ` containing timestamp `t` (round 0 is `[0, Δ)`, round 1 is `[Δ, 2Δ)`,
matching "first round `[0, Δ)`", "second round `[Δ, 2Δ)`", etc.). -/
@[expose] def roundOf (Δ t : ℕ) : ℕ := t / Δ

theorem roundOf_eq_div (Δ t : ℕ) : roundOf Δ t = t / Δ := rfl

/-! ### Consensus Task Model (Definitions 1–4) -/

/-- A deterministic crash-stop partially synchronous protocol for the consensus decision task over
processes `P`, values `V`, local state `S`, and messages `M`. -/
structure TaskProtocol (P V S M : Type*) where
  /-- Initial local state of process `p` given its input proposal `v : V`. -/
  init : P → V → S
  /-- Local clock-tick / timer handler of process `p` at discrete timestamp `t`. -/
  onTick : P → ℕ → S → StepOut P S M V
  /-- Message-delivery handler when `dest` receives `body` from `src` at timestamp `t`. -/
  onRecv : P → ℕ → P → M → S → StepOut P S M V

/-- Atomic events that may occur at a discrete timestamp in a consensus task run. -/
inductive TaskAction (P : Type*) where
  /-- Process `p` executes its clock-tick handler at the current timestamp. -/
  | tick (p : P)
  /-- Previously sent packet with global index `id` is delivered to its destination. -/
  | deliver (id : ℕ)
  /-- Process `p` crashes permanently. -/
  | crash (p : P)
  deriving @[expose] DecidableEq

/-- Global configuration of a consensus task execution. -/
@[ext]
structure TaskState (P S M V : Type*) where
  /-- Current local state of each process. -/
  proc : P → S
  /-- Append-only log of all packets sent so far; packet `id` is `sent[id]?`. -/
  sent : List (TimedPacket P M)
  /-- Set of packet IDs that have already been delivered. -/
  delivered : Finset ℕ
  /-- Set of processes that have crashed. -/
  crashed : Finset P
  /-- Append-only log of `(p, v)` decision events emitted by processes. -/
  decisions : List (P × V)

namespace TaskState

variable {P S M V : Type*}

/-- Apply a `StepOut` emitted by process `p` at timestamp `t` to a `TaskState`. -/
@[expose, simps] def applyOut [DecidableEq P] (p : P) (t : ℕ) (out : StepOut P S M V)
    (s : TaskState P S M V) : TaskState P S M V where
  proc q := if q = p then out.nextState else s.proc q
  sent := s.sent ++ mkTimedPackets p t out.outgoing
  delivered := s.delivered
  crashed := s.crashed
  decisions := match out.decideVal with
    | none => s.decisions
    | some v => s.decisions ++ [(p, v)]

/-- Whether atomic action `act` is enabled in task configuration `s`. -/
@[expose] def ActionEnabled (s : TaskState P S M V) : TaskAction P → Prop
  | .tick p => p ∉ s.crashed
  | .deliver id =>
    ∃ pkt, s.sent[id]? = some pkt ∧ id ∉ s.delivered ∧ pkt.pkt.dest ∉ s.crashed
  | .crash p => p ∉ s.crashed

@[simp]
theorem actionEnabled_tick (s : TaskState P S M V) (p : P) :
    s.ActionEnabled (.tick p) ↔ p ∉ s.crashed := Iff.rfl

@[simp]
theorem actionEnabled_crash (s : TaskState P S M V) (p : P) :
    s.ActionEnabled (.crash p) ↔ p ∉ s.crashed := Iff.rfl

theorem actionEnabled_deliver (s : TaskState P S M V) (id : ℕ) :
    s.ActionEnabled (.deliver id) ↔
      ∃ pkt, s.sent[id]? = some pkt ∧ id ∉ s.delivered ∧ pkt.pkt.dest ∉ s.crashed := Iff.rfl

theorem applyOut_sent_prefix [DecidableEq P] (p : P) (t : ℕ) (out : StepOut P S M V)
    (s : TaskState P S M V) :
    s.sent <+: (s.applyOut p t out).sent :=
  List.prefix_append _ _

end TaskState

namespace TaskProtocol

variable {P V S M : Type*} (π : TaskProtocol P V S M)

/-- Initial global configuration for input assignment `inp : P → V`. -/
@[expose, simps] def initState (inp : P → V) : TaskState P S M V where
  proc p := π.init p (inp p)
  sent := []
  delivered := ∅
  crashed := ∅
  decisions := []

/-- Deterministic effect of executing action `act` at timestamp `t` from task configuration `s`. -/
@[expose] def stepAction [DecidableEq P] (t : ℕ) (s : TaskState P S M V) :
    TaskAction P → TaskState P S M V
  | .tick p => s.applyOut p t (π.onTick p t (s.proc p))
  | .deliver id =>
    match s.sent[id]? with
    | none => s
    | some pkt =>
      let s' : TaskState P S M V := { s with delivered := insert id s.delivered }
      s'.applyOut pkt.pkt.dest t
        (π.onRecv pkt.pkt.dest t pkt.pkt.src pkt.pkt.body (s.proc pkt.pkt.dest))
  | .crash p => { s with crashed := insert p s.crashed }

theorem stepAction_tick [DecidableEq P] (t : ℕ) (s : TaskState P S M V) (p : P) :
    π.stepAction t s (.tick p) = s.applyOut p t (π.onTick p t (s.proc p)) := rfl

theorem stepAction_crash [DecidableEq P] (t : ℕ) (s : TaskState P S M V) (p : P) :
    π.stepAction t s (.crash p) = { s with crashed := insert p s.crashed } := rfl

theorem stepAction_deliver [DecidableEq P] (t : ℕ) (s : TaskState P S M V) (id : ℕ) :
    π.stepAction t s (.deliver id) =
      match s.sent[id]? with
      | none => s
      | some pkt =>
        ({ s with delivered := insert id s.delivered } : TaskState P S M V).applyOut pkt.pkt.dest t
          (π.onRecv pkt.pkt.dest t pkt.pkt.src pkt.pkt.body (s.proc pkt.pkt.dest)) := rfl

theorem stepAction_deliver_none [DecidableEq P] {t : ℕ} {s : TaskState P S M V} {id : ℕ}
    (h : s.sent[id]? = none) :
    π.stepAction t s (.deliver id) = s := by
  simp [stepAction, h]

theorem stepAction_deliver_some [DecidableEq P] {t : ℕ} {s : TaskState P S M V} {id : ℕ}
    {pkt : TimedPacket P M} (h : s.sent[id]? = some pkt) :
    π.stepAction t s (.deliver id) =
      ({ s with delivered := insert id s.delivered } : TaskState P S M V).applyOut pkt.pkt.dest t
        (π.onRecv pkt.pkt.dest t pkt.pkt.src pkt.pkt.body (s.proc pkt.pkt.dest)) := by
  simp [stepAction, h]

/-- Execute a finite list of instantaneous actions at timestamp `t`. -/
@[expose] def stepList [DecidableEq P] (t : ℕ) (s : TaskState P S M V)
    (acts : List (TaskAction P)) : TaskState P S M V :=
  acts.foldl (π.stepAction t) s

/-- Every action in `acts` is enabled at the intermediate state where it executes at time `t`. -/
@[expose] def ListEnabled [DecidableEq P] (π : TaskProtocol P V S M) (t : ℕ) :
    TaskState P S M V → List (TaskAction P) → Prop
  | _, [] => True
  | s, a :: rest => s.ActionEnabled a ∧ ListEnabled π t (π.stepAction t s a) rest

@[simp]
theorem listEnabled_nil [DecidableEq P] (t : ℕ) (s : TaskState P S M V) :
    π.ListEnabled t s [] ↔ True := Iff.rfl

theorem listEnabled_cons [DecidableEq P] (t : ℕ) (s : TaskState P S M V) (a : TaskAction P)
    (rest : List (TaskAction P)) :
    π.ListEnabled t s (a :: rest) ↔
      s.ActionEnabled a ∧ π.ListEnabled t (π.stepAction t s a) rest := Iff.rfl

theorem stepList_nil [DecidableEq P] (t : ℕ) (s : TaskState P S M V) :
    π.stepList t s [] = s := rfl

theorem stepList_cons [DecidableEq P] (t : ℕ) (s : TaskState P S M V) (a : TaskAction P)
    (rest : List (TaskAction P)) :
    π.stepList t s (a :: rest) = π.stepList t (π.stepAction t s a) rest := rfl

theorem stepList_append [DecidableEq P] (t : ℕ) (s : TaskState P S M V)
    (xs ys : List (TaskAction P)) :
    π.stepList t s (xs ++ ys) = π.stepList t (π.stepList t s xs) ys :=
  List.foldl_append

theorem listEnabled_append [DecidableEq P] {t : ℕ} {s : TaskState P S M V}
    {xs ys : List (TaskAction P)} :
    π.ListEnabled t s (xs ++ ys) ↔
      π.ListEnabled t s xs ∧ π.ListEnabled t (π.stepList t s xs) ys := by
  induction xs generalizing s with
  | nil => simp [ListEnabled, stepList_nil]
  | cons a rest ih =>
    simp only [List.cons_append, ListEnabled, stepList_cons, ih, and_assoc]

theorem stepAction_sent_prefix [DecidableEq P] (t : ℕ) (s : TaskState P S M V) (a : TaskAction P) :
    s.sent <+: (π.stepAction t s a).sent := by
  cases a with
  | tick p => exact s.applyOut_sent_prefix p t _
  | deliver id =>
    dsimp only [stepAction]
    cases s.sent[id]? with
    | none => exact List.prefix_refl _
    | some pkt => exact List.prefix_append _ _
  | crash p => exact List.prefix_refl _

theorem stepAction_delivered_subset [DecidableEq P] (t : ℕ) (s : TaskState P S M V)
    (a : TaskAction P) :
    s.delivered ⊆ (π.stepAction t s a).delivered := by
  cases a with
  | tick _ | crash _ => exact Finset.Subset.refl _
  | deliver id =>
    dsimp only [stepAction]
    cases s.sent[id]? with
    | none => exact Finset.Subset.refl _
    | some _ => exact Finset.subset_insert _ _

theorem stepAction_crashed_subset [DecidableEq P] (t : ℕ) (s : TaskState P S M V)
    (a : TaskAction P) :
    s.crashed ⊆ (π.stepAction t s a).crashed := by
  cases a with
  | tick _ => exact Finset.Subset.refl _
  | deliver id =>
    dsimp only [stepAction]
    cases s.sent[id]? <;> exact Finset.Subset.refl _
  | crash p => exact Finset.subset_insert _ _

theorem stepAction_decisions_prefix [DecidableEq P] (t : ℕ) (s : TaskState P S M V)
    (a : TaskAction P) :
    s.decisions <+: (π.stepAction t s a).decisions := by
  cases a with
  | tick p =>
    dsimp only [stepAction, TaskState.applyOut]
    cases (π.onTick p t (s.proc p)).decideVal <;> simp
  | deliver id =>
    dsimp only [stepAction]
    cases s.sent[id]? with
    | none => exact List.prefix_refl _
    | some pkt =>
      dsimp only [TaskState.applyOut]
      cases (π.onRecv pkt.pkt.dest t pkt.pkt.src pkt.pkt.body (s.proc pkt.pkt.dest)).decideVal <;>
        simp
  | crash _ => exact List.prefix_refl _

theorem stepList_sent_prefix [DecidableEq P] (t : ℕ) (s : TaskState P S M V)
    (acts : List (TaskAction P)) :
    s.sent <+: (π.stepList t s acts).sent := by
  induction acts generalizing s with
  | nil => exact List.prefix_refl _
  | cons a rest ih => exact (π.stepAction_sent_prefix t s a).trans (ih _)

theorem stepList_delivered_subset [DecidableEq P] (t : ℕ) (s : TaskState P S M V)
    (acts : List (TaskAction P)) :
    s.delivered ⊆ (π.stepList t s acts).delivered := by
  induction acts generalizing s with
  | nil => exact Finset.Subset.refl _
  | cons a rest ih => exact (π.stepAction_delivered_subset t s a).trans (ih _)

theorem stepList_crashed_subset [DecidableEq P] (t : ℕ) (s : TaskState P S M V)
    (acts : List (TaskAction P)) :
    s.crashed ⊆ (π.stepList t s acts).crashed := by
  induction acts generalizing s with
  | nil => exact Finset.Subset.refl _
  | cons a rest ih => exact (π.stepAction_crashed_subset t s a).trans (ih _)

theorem stepList_decisions_prefix [DecidableEq P] (t : ℕ) (s : TaskState P S M V)
    (acts : List (TaskAction P)) :
    s.decisions <+: (π.stepList t s acts).decisions := by
  induction acts generalizing s with
  | nil => exact List.prefix_refl _
  | cons a rest ih => exact (π.stepAction_decisions_prefix t s a).trans (ih _)

end TaskProtocol

/-- A timed schedule for a consensus task run: initial proposal assignment `inp` together with the
finite list of instantaneous events occurring at each discrete timestamp `t : ℕ`. -/
structure TaskRun (P V : Type*) where
  /-- Initial input proposal of each process. -/
  inp : P → V
  /-- Finite list of atomic actions executed instantaneously at timestamp `t`. -/
  events : ℕ → List (TaskAction P)

namespace TaskRun

variable {P V S M : Type*} [DecidableEq P]

/-- Global task configuration immediately *before* executing timestamp `t` (`stateAt 0` is the
initial configuration). -/
@[expose] def stateBefore (π : TaskProtocol P V S M) (r : TaskRun P V) : ℕ → TaskState P S M V
  | 0 => π.initState r.inp
  | t + 1 => π.stepList t (stateBefore π r t) (r.events t)

/-- Global task configuration immediately *after* executing all events at timestamp `t`. -/
@[expose] def stateAfter (π : TaskProtocol P V S M) (r : TaskRun P V) (t : ℕ) :
    TaskState P S M V :=
  stateBefore π r (t + 1)

theorem stateBefore_zero (π : TaskProtocol P V S M) (r : TaskRun P V) :
    r.stateBefore π 0 = π.initState r.inp := rfl

theorem stateBefore_succ (π : TaskProtocol P V S M) (r : TaskRun P V) (t : ℕ) :
    r.stateBefore π (t + 1) = π.stepList t (r.stateBefore π t) (r.events t) := rfl

theorem stateAfter_eq (π : TaskProtocol P V S M) (r : TaskRun P V) (t : ℕ) :
    r.stateAfter π t = π.stepList t (r.stateBefore π t) (r.events t) := rfl

theorem stateBefore_sent_prefix_mono (π : TaskProtocol P V S M) (r : TaskRun P V)
    {t₁ t₂ : ℕ} (h : t₁ ≤ t₂) :
    (r.stateBefore π t₁).sent <+: (r.stateBefore π t₂).sent := by
  induction h with
  | refl => exact List.prefix_refl _
  | step _ ih => exact ih.trans (π.stepList_sent_prefix _ _ _)

theorem stateBefore_delivered_mono (π : TaskProtocol P V S M) (r : TaskRun P V)
    {t₁ t₂ : ℕ} (h : t₁ ≤ t₂) :
    (r.stateBefore π t₁).delivered ⊆ (r.stateBefore π t₂).delivered := by
  induction h with
  | refl => exact Finset.Subset.refl _
  | step _ ih => exact ih.trans (π.stepList_delivered_subset _ _ _)

theorem stateBefore_crashed_mono (π : TaskProtocol P V S M) (r : TaskRun P V)
    {t₁ t₂ : ℕ} (h : t₁ ≤ t₂) :
    (r.stateBefore π t₁).crashed ⊆ (r.stateBefore π t₂).crashed := by
  induction h with
  | refl => exact Finset.Subset.refl _
  | step _ ih => exact ih.trans (π.stepList_crashed_subset _ _ _)

theorem stateBefore_decisions_prefix_mono (π : TaskProtocol P V S M) (r : TaskRun P V)
    {t₁ t₂ : ℕ} (h : t₁ ≤ t₂) :
    (r.stateBefore π t₁).decisions <+: (r.stateBefore π t₂).decisions := by
  induction h with
  | refl => exact List.prefix_refl _
  | step _ ih => exact ih.trans (π.stepList_decisions_prefix _ _ _)

/-- The monotone `Cslib.Distributed.FailureDetectors.FailurePattern` induced by task run `r`,
recording the crashed processes immediately after each timestamp `t`. -/
def failurePattern (π : TaskProtocol P V S M) (r : TaskRun P V) : FailurePattern P :=
  FailurePattern.ofSucc (fun t => (r.stateAfter π t).crashed)
    (fun t => π.stepList_crashed_subset (t + 1) _ _)

/-- Set of processes that crash at some point during task run `r`. -/
def Faulty (π : TaskProtocol P V S M) (r : TaskRun P V) : Set P :=
  (r.failurePattern π).Crashed

/-- Set of processes that never crash during task run `r`. -/
def Correct (π : TaskProtocol P V S M) (r : TaskRun P V) : Set P :=
  (r.failurePattern π).Correct

/-- The `Correct` set of `r.failurePattern π` equals `r.Correct π`. -/
theorem failurePattern_correct_eq (π : TaskProtocol P V S M) (r : TaskRun P V) :
    (r.failurePattern π).Correct = r.Correct π := by
  rfl

/-- The `Crashed` set of `r.failurePattern π` equals `r.Faulty π`. -/
theorem failurePattern_crashed_eq (π : TaskProtocol P V S M) (r : TaskRun P V) :
    (r.failurePattern π).Crashed = r.Faulty π := by
  rfl

theorem mem_faulty_iff (π : TaskProtocol P V S M) (r : TaskRun P V) (p : P) :
    p ∈ r.Faulty π ↔ ∃ t, p ∈ (r.stateAfter π t).crashed := by
  simp only [Faulty, failurePattern, FailurePattern.mem_crashed_iff, FailurePattern.ofSucc]

theorem mem_correct_iff (π : TaskProtocol P V S M) (r : TaskRun P V) (p : P) :
    p ∈ r.Correct π ↔ ∀ t, p ∉ (r.stateAfter π t).crashed := by
  simp only [Correct, failurePattern, FailurePattern.mem_correct_iff, FailurePattern.ofSucc]

theorem not_mem_faulty_iff_mem_correct (π : TaskProtocol P V S M) (r : TaskRun P V) (p : P) :
    p ∉ r.Faulty π ↔ p ∈ r.Correct π := by
  rw [mem_faulty_iff, mem_correct_iff]
  push Not
  rfl

/-- Validity of a partially synchronous consensus task run with post-GST message delay bound `Δ`
and at most `f` process crashes (reliable links PL1: every message sent by a correct process to a
correct process at time `t_send` is delivered by time `max t_send gst + Δ`). -/
structure Valid (π : TaskProtocol P V S M) (Δ f : ℕ) (r : TaskRun P V) : Prop where
  /-- Every scheduled event at every timestamp is enabled when executed. -/
  enabled : ∀ t, π.ListEnabled t (r.stateBefore π t) (r.events t)
  /-- Each process executes `tick p` at most once per timestamp. -/
  tick_nodup : ∀ t p, (r.events t).count (.tick p) ≤ 1
  /-- Every correct process executes `tick p` at every timestamp `t`. -/
  tick_live : ∀ t p, p ∈ r.Correct π → .tick p ∈ r.events t
  /-- At most `f` processes ever crash (witnessed by a finite faulty set `F` of size `≤ f`). -/
  fault_bound : ∃ F : Finset P, F.card ≤ f ∧ ∀ p, p ∈ r.Faulty π → p ∈ F
  /-- Partial synchrony & reliable links: after some `gst`, every packet sent by a correct
  process to a correct process at `sendTime` is delivered by `max sendTime gst + Δ`. -/
  partial_sync : ∃ gst : ℕ, ∀ t id pkt,
    (r.stateAfter π t).sent[id]? = some pkt →
    pkt.pkt.src ∈ r.Correct π → pkt.pkt.dest ∈ r.Correct π →
    max pkt.sendTime gst + Δ ≤ t → id ∈ (r.stateAfter π t).delivered

/-- Definition 2 (`main.tex:248-256`): an `E`-faulty synchronous run of task protocol `π`.
1. Processes in `E` are faulty and processes in `Π \ E` are correct.
2. Processes in `E` crash at the beginning of round 1 (`t = 0`), before taking any tick or delivery.
3. All messages sent during a round `[kΔ, (k+1)Δ)` are delivered precisely at `(k+1)Δ` (before
   ticks at `(k+1)Δ`).
4. Local computations are instantaneous (represented by lists at each discrete timestamp). -/
structure IsEFaultySync (π : TaskProtocol P V S M) (Δ : ℕ) (E : Finset P)
    (r : TaskRun P V) : Prop where
  /-- The run is a valid partially synchronous run (tolerating `|E|` crashes). -/
  valid : r.Valid π Δ E.card
  /-- Processes in `E` crash immediately at `t = 0`, and no other process ever crashes. -/
  crashed_eq : ∀ t, (r.stateAfter π t).crashed = E
  /-- Processes in `E` take no `tick` or `deliver` step even at `t = 0` (they crash at the
  beginning of round 1). -/
  no_step_faulty : ∀ p ∈ E, ∀ t, .tick p ∉ r.events t
  /-- Every delivery at time `t` delivers a packet from the immediately preceding round, precisely
  at the beginning of the next round `(pkt.sendTime / Δ + 1) * Δ`. -/
  deliver_exact_round : ∀ t id, .deliver id ∈ r.events t →
    ∃ pkt, (r.stateBefore π t).sent[id]? = some pkt ∧ t = (roundOf Δ pkt.sendTime + 1) * Δ
  /-- Every packet sent during round `k` to a correct process is delivered by `(k + 1) * Δ`. -/
  deliver_all_prev_round : ∀ k id pkt,
    (r.stateAfter π ((k + 1) * Δ)).sent[id]? = some pkt →
    pkt.pkt.dest ∉ E → roundOf Δ pkt.sendTime ≤ k →
    id ∈ (r.stateAfter π ((k + 1) * Δ)).delivered
  /-- At every timestamp `t`, all `deliver` events precede all `tick` events (messages arriving at
  the start of a round are delivered before local timers/ticks at that timestamp). -/
  deliver_before_tick : ∀ t, ∃ (ds ts : List (TaskAction P)),
    (∀ a ∈ ds, (∃ id, a = .deliver id) ∨ (∃ p, a = .crash p)) ∧
    (∀ a ∈ ts, ∃ p, a = .tick p) ∧
    r.events t = ds ++ ts

/-- Definition 3 (`main.tex:261-263`): a task run is two-step for process `p` if `p` decides a
value by time `2Δ` (specifically, after all round-2 messages are delivered at `2Δ`, captured in
`stateAfter π (2 * Δ)`). -/
@[expose] def IsTwoStepFor (π : TaskProtocol P V S M) (Δ : ℕ) (p : P) (r : TaskRun P V) : Prop :=
  ∃ v : V, (p, v) ∈ (r.stateAfter π (2 * Δ)).decisions

/-- A task run is two-step for process `p` deciding the specific value `v`. -/
@[expose] def IsTwoStepDeciding (π : TaskProtocol P V S M) (Δ : ℕ) (p : P) (v : V)
    (r : TaskRun P V) : Prop :=
  (p, v) ∈ (r.stateAfter π (2 * Δ)).decisions

theorem isTwoStepDeciding_iff (π : TaskProtocol P V S M) (Δ : ℕ) (p : P) (v : V)
    (r : TaskRun P V) :
    r.IsTwoStepDeciding π Δ p v ↔ (p, v) ∈ (r.stateAfter π (2 * Δ)).decisions := Iff.rfl

end TaskRun

namespace TaskProtocol

variable {P V S M : Type*} [DecidableEq P] (π : TaskProtocol P V S M)

/-- Definition 1 (`main.tex:240-242`): consensus task protocol `π` is `f`-resilient if every valid
partially synchronous run with at most `f` process crashes satisfies Validity, Agreement, and
Termination. -/
structure IsFResilient (Δ f : ℕ) : Prop where
  /-- Validity: every decided value is the initial proposal of some process. -/
  validity : ∀ r : TaskRun P V, r.Valid π Δ f →
    ∀ t p v, (p, v) ∈ (r.stateAfter π t).decisions → ∃ q, r.inp q = v
  /-- Agreement: no two decisions are different. -/
  agreement : ∀ r : TaskRun P V, r.Valid π Δ f →
    ∀ t p₁ p₂ v₁ v₂,
      (p₁, v₁) ∈ (r.stateAfter π t).decisions →
      (p₂, v₂) ∈ (r.stateAfter π t).decisions → v₁ = v₂
  /-- Termination: every correct process eventually decides. -/
  termination : ∀ r : TaskRun P V, r.Valid π Δ f →
    ∀ p, p ∈ r.Correct π → ∃ t v, (p, v) ∈ (r.stateAfter π t).decisions

/-- Definition 4 (`main.tex:264-274`, `def:fast-task`): consensus task protocol `π` is `e`-two-step
if for every `E ⊆ Π` of size `e`:
1. For every initial configuration `I`, some `E`-faulty synchronous run starting from `I` is
   two-step for some process.
2. For every initial configuration `I` in which all processes in `Π \ E` propose the same value,
   for each `p ∈ Π \ E`, some `E`-faulty synchronous run starting from `I` is two-step for `p`. -/
structure IsETwoStep (Δ e : ℕ) : Prop where
  /-- Item 1 (`two-step-one`): from any initial configuration, some process can decide by `2Δ`. -/
  exists_twoStep : ∀ E : Finset P, E.card = e → ∀ I : P → V,
    ∃ r : TaskRun P V, r.inp = I ∧ r.IsEFaultySync π Δ E ∧
      ∃ p, r.IsTwoStepFor π Δ p
  /-- Item 2 (`two-step-two`): when all correct processes propose the same value, every correct
  process can decide by `2Δ`. -/
  unanimous_twoStep : ∀ E : Finset P, E.card = e → ∀ (I : P → V) (v : V),
    (∀ q, q ∉ E → I q = v) → ∀ p, p ∉ E →
      ∃ r : TaskRun P V, r.inp = I ∧ r.IsEFaultySync π Δ E ∧ r.IsTwoStepFor π Δ p

theorem IsFResilient.mono {Δ f f' : ℕ} (h : π.IsFResilient Δ f) (hle : f' ≤ f) :
    π.IsFResilient Δ f' where
  validity r hr := h.validity r {
    hr with
    fault_bound := by
      obtain ⟨F, hFcard, hF⟩ := hr.fault_bound
      exact ⟨F, hFcard.trans hle, hF⟩ }
  agreement r hr := h.agreement r {
    hr with
    fault_bound := by
      obtain ⟨F, hFcard, hF⟩ := hr.fault_bound
      exact ⟨F, hFcard.trans hle, hF⟩ }
  termination r hr := h.termination r {
    hr with
    fault_bound := by
      obtain ⟨F, hFcard, hF⟩ := hr.fault_bound
      exact ⟨F, hFcard.trans hle, hF⟩ }

end TaskProtocol

/-! ### Consensus Atomic Object Model (Definitions 1–3, Definition 5, Linearizability) -/

/-- Sequential transition function of a single-shot consensus atomic object: the first
`propose(v)` fixes the object's decision to `v`, and all subsequent calls return that fixed
value. -/
@[expose] def consensusStep {V : Type*} : Option V → V → Option V × V
  | none, v => (some v, v)
  | some w, _ => (some w, w)

/-- Sequential specification (`Cslib.Distributed.ConcurrentObjects.SeqSpec`) of a consensus atomic
object over process type `P` and value domain `V`. -/
@[expose] def consensusSeqSpec (P V : Type*) :
    ∀ _ : Unit, SeqSpec P (fun _ : Unit => V) (fun _ : Unit => V) () :=
  fun _ => SeqSpec.ofMachine () (none : Option V) consensusStep

theorem consensusSeqSpec_apply (P V : Type*) (u : Unit) :
    consensusSeqSpec P V u = SeqSpec.ofMachine () (none : Option V) consensusStep := rfl

/-- A deterministic crash-stop partially synchronous protocol implementing a consensus atomic
object over processes `P`, values `V`, local state `S`, and messages `M`. Processes start without
an input value and explicitly invoke `propose(v)` via `onPropose`. -/
structure ObjectProtocol (P V S M : Type*) where
  /-- Initial local state of process `p` before any invocation. -/
  init : P → S
  /-- Handler when process `p` invokes `propose(v)` at timestamp `t`. -/
  onPropose : P → ℕ → V → S → StepOut P S M V
  /-- Local clock-tick / timer handler of process `p` at discrete timestamp `t`. -/
  onTick : P → ℕ → S → StepOut P S M V
  /-- Message-delivery handler when `dest` receives `body` from `src` at timestamp `t`. -/
  onRecv : P → ℕ → P → M → S → StepOut P S M V

/-- Atomic events that may occur at a discrete timestamp in a consensus object run. -/
inductive ObjectAction (P V : Type*) where
  /-- Process `p` invokes `propose(v)` on the consensus object. -/
  | propose (p : P) (v : V)
  /-- Process `p` executes its clock-tick handler at the current timestamp. -/
  | tick (p : P)
  /-- Previously sent packet with global index `id` is delivered to its destination. -/
  | deliver (id : ℕ)
  /-- Process `p` crashes permanently. -/
  | crash (p : P)
  deriving @[expose] DecidableEq

/-- Boolean test checking whether an `ObjectAction` is `tick p` (without requiring
`DecidableEq V`). -/
@[expose] def ObjectAction.isTick {P V : Type*} [DecidableEq P] (p : P) :
    ObjectAction P V → Bool
  | .tick q => decide (q = p)
  | _ => false

@[simp]
theorem ObjectAction.isTick_propose {P V : Type*} [DecidableEq P] (p q : P) (v : V) :
    ObjectAction.isTick p (.propose q v) = false := rfl

@[simp]
theorem ObjectAction.isTick_tick {P V : Type*} [DecidableEq P] (p q : P) :
    ObjectAction.isTick (V := V) p (.tick q) = decide (q = p) := rfl

@[simp]
theorem ObjectAction.isTick_deliver {P V : Type*} [DecidableEq P] (p : P) (id : ℕ) :
    ObjectAction.isTick (V := V) p (.deliver id) = false := rfl

@[simp]
theorem ObjectAction.isTick_crash {P V : Type*} [DecidableEq P] (p q : P) :
    ObjectAction.isTick (V := V) p (.crash q) = false := rfl

/-- Global configuration of a consensus object execution, tracking both network state and the
concurrent invocation/response history (`Cslib.Distributed.ConcurrentObjects.History`). -/
@[ext]
structure ObjectState (P S M V : Type*) where
  /-- Current local state of each process. -/
  proc : P → S
  /-- Append-only log of all packets sent so far; packet `id` is `sent[id]?`. -/
  sent : List (TimedPacket P M)
  /-- Set of packet IDs that have already been delivered. -/
  delivered : Finset ℕ
  /-- Set of processes that have crashed. -/
  crashed : Finset P
  /-- Proposal value invoked by each process (`none` if `propose` has not yet been called). -/
  proposed : P → Option V
  /-- Decision value returned to each process (`none` if its `propose` has not yet returned). -/
  returned : P → Option V
  /-- Concurrent invocation/response history of the consensus object. -/
  history : History P (fun _ : Unit => V) (fun _ : Unit => V)

namespace ObjectState

variable {P S M V : Type*}

/-- Apply a `StepOut` emitted by process `p` at timestamp `t` to an `ObjectState`, recording a
response event in `history` if `p` has a pending `propose` call and `out.decideVal = some v`. -/
@[expose, simps] def applyOut [DecidableEq P] (p : P) (t : ℕ) (out : StepOut P S M V)
    (s : ObjectState P S M V) : ObjectState P S M V where
  proc q := if q = p then out.nextState else s.proc q
  sent := s.sent ++ mkTimedPackets p t out.outgoing
  delivered := s.delivered
  crashed := s.crashed
  proposed := s.proposed
  returned q :=
    if q = p then
      match s.proposed p, s.returned p, out.decideVal with
      | some _, none, some v => some v
      | _, cur, _ => cur
    else s.returned q
  history :=
    match s.proposed p, s.returned p, out.decideVal with
    | some _, none, some v => s.history ++ [.resp p () v]
    | _, _, _ => s.history

/-- Whether atomic action `act` is enabled in object configuration `s`. -/
@[expose] def ActionEnabled (s : ObjectState P S M V) : ObjectAction P V → Prop
  | .propose p _ => p ∉ s.crashed ∧ s.proposed p = none
  | .tick p => p ∉ s.crashed
  | .deliver id =>
    ∃ pkt, s.sent[id]? = some pkt ∧ id ∉ s.delivered ∧ pkt.pkt.dest ∉ s.crashed
  | .crash p => p ∉ s.crashed

/-- Invariant linking `proposed`, `returned`, and `procSubhistory history` at every process `q`:
each process has `[]` if it has not proposed, `[inv q () v]` if it proposed `v` without returning,
and `[inv q () v, resp q () w]` if it proposed `v` and returned `w`. -/
def HistorySyncInv [DecidableEq P] (s : ObjectState P S M V) : Prop :=
  ∀ q : P,
    match s.proposed q, s.returned q with
    | none, none => History.procSubhistory s.history q = []
    | some v, none => History.procSubhistory s.history q = [.inv q () v]
    | some v, some w => History.procSubhistory s.history q = [.inv q () v, .resp q () w]
    | none, some _ => False

theorem applyOut_historySyncInv [DecidableEq P] (p : P) (t : ℕ) (out : StepOut P S M V)
    {s : ObjectState P S M V} (hinv : s.HistorySyncInv) :
    (s.applyOut p t out).HistorySyncInv := by
  intro q
  have hq := hinv q
  dsimp only [applyOut]
  by_cases hqp : q = p
  · subst hqp
    simp only [↓reduceIte]
    cases hp : s.proposed q <;> cases hr : s.returned q <;> cases hd : out.decideVal <;>
      simp only [hp, hr] at hq <;> try exact hq
    · simp only [History.procSubhistory_append, History.procSubhistory_cons,
        History.procSubhistory_nil, Event.proc_resp, ↓reduceIte, hq, List.singleton_append]
  · simp only [hqp, ↓reduceIte]
    cases hp : s.proposed p <;> cases hr : s.returned p <;> cases hd : out.decideVal <;>
      simp only []
    · exact hq
    · exact hq
    · exact hq
    · exact hq
    · exact hq
    · cases hqp_prop : s.proposed q <;> cases hqp_ret : s.returned q <;>
        simp only [hqp_prop, hqp_ret] at hq
      · simp only [History.procSubhistory_append, History.procSubhistory_cons,
          History.procSubhistory_nil, Event.proc_resp, Ne.symm hqp, ↓reduceIte, hq,
          List.append_nil]
      · simp only [History.procSubhistory_append, History.procSubhistory_cons,
          History.procSubhistory_nil, Event.proc_resp, Ne.symm hqp, ↓reduceIte, hq,
          List.append_nil]
      · simp only [History.procSubhistory_append, History.procSubhistory_cons,
          History.procSubhistory_nil, Event.proc_resp, Ne.symm hqp, ↓reduceIte, hq,
          List.append_nil]
    · exact hq
    · exact hq

theorem HistorySyncInv.wellFormed [DecidableEq P] {s : ObjectState P S M V}
    (hinv : s.HistorySyncInv) : History.WellFormed s.history := by
  intro q
  have hq := hinv q
  rcases hp : s.proposed q with _ | v <;> rcases hr : s.returned q with _ | w <;>
    simp only [hp, hr] at hq
  · rw [hq]; trivial
  · rw [hq]; trivial
  · rw [hq]; exact ⟨rfl, rfl, trivial⟩

theorem HistorySyncInv.mem_resp_iff [DecidableEq P] {s : ObjectState P S M V}
    (hinv : s.HistorySyncInv) (q : P) (w : V) :
    Event.resp q () w ∈ s.history ↔ s.returned q = some w := by
  have hmem_sub : Event.resp q () w ∈ s.history ↔
      Event.resp q () w ∈ History.procSubhistory s.history q := by
    simp [History.procSubhistory]
  rw [hmem_sub]
  have hq := hinv q
  rcases hp : s.proposed q with _ | v <;> rcases hr : s.returned q with _ | w' <;>
    simp only [hp, hr] at hq
  · simp [hq]
  · simp [hq]
  · simp [hq, eq_comm]

theorem HistorySyncInv.mem_inv_iff [DecidableEq P] {s : ObjectState P S M V}
    (hinv : s.HistorySyncInv) (q : P) (v : V) :
    Event.inv q () v ∈ s.history ↔ s.proposed q = some v := by
  have hmem_sub : Event.inv q () v ∈ s.history ↔
      Event.inv q () v ∈ History.procSubhistory s.history q := by
    simp [History.procSubhistory]
  rw [hmem_sub]
  have hq := hinv q
  rcases hp : s.proposed q with _ | v' <;> rcases hr : s.returned q with _ | w <;>
    simp only [hp, hr] at hq
  · simp [hq]
  · simp [hq, eq_comm]
  · simp [hq, eq_comm]

end ObjectState

namespace ObjectProtocol

variable {P V S M : Type*} (π : ObjectProtocol P V S M)

/-- Initial global configuration of a consensus object execution (no process has proposed yet). -/
@[expose, simps] def initState : ObjectState P S M V where
  proc := π.init
  sent := []
  delivered := ∅
  crashed := ∅
  proposed := fun _ => none
  returned := fun _ => none
  history := []

/-- Deterministic effect of executing action `act` at timestamp `t` from object
configuration `s`. -/
@[expose] def stepAction [DecidableEq P] (t : ℕ) (s : ObjectState P S M V) :
    ObjectAction P V → ObjectState P S M V
  | .propose p v =>
    let sInv : ObjectState P S M V := {
      s with
      proposed := fun q => if q = p then some v else s.proposed q
      history := s.history ++ [.inv p () v] }
    sInv.applyOut p t (π.onPropose p t v (s.proc p))
  | .tick p => s.applyOut p t (π.onTick p t (s.proc p))
  | .deliver id =>
    match s.sent[id]? with
    | none => s
    | some pkt =>
      let s' : ObjectState P S M V := { s with delivered := insert id s.delivered }
      s'.applyOut pkt.pkt.dest t
        (π.onRecv pkt.pkt.dest t pkt.pkt.src pkt.pkt.body (s.proc pkt.pkt.dest))
  | .crash p => { s with crashed := insert p s.crashed }

theorem stepAction_propose [DecidableEq P] (t : ℕ) (s : ObjectState P S M V) (p : P) (v : V) :
    π.stepAction t s (.propose p v) =
      ({ s with
          proposed := fun q => if q = p then some v else s.proposed q
          history := s.history ++ [.inv p () v] } : ObjectState P S M V).applyOut p t
        (π.onPropose p t v (s.proc p)) := rfl

theorem stepAction_tick [DecidableEq P] (t : ℕ) (s : ObjectState P S M V) (p : P) :
    π.stepAction t s (.tick p) = s.applyOut p t (π.onTick p t (s.proc p)) := rfl

theorem stepAction_crash [DecidableEq P] (t : ℕ) (s : ObjectState P S M V) (p : P) :
    π.stepAction t s (.crash p) = { s with crashed := insert p s.crashed } := rfl

theorem stepAction_deliver [DecidableEq P] (t : ℕ) (s : ObjectState P S M V) (id : ℕ) :
    π.stepAction t s (.deliver id) =
      match s.sent[id]? with
      | none => s
      | some pkt =>
        ({ s with delivered := insert id s.delivered } : ObjectState P S M V).applyOut pkt.pkt.dest
          t (π.onRecv pkt.pkt.dest t pkt.pkt.src pkt.pkt.body (s.proc pkt.pkt.dest)) := rfl

theorem stepAction_deliver_none [DecidableEq P] {t : ℕ} {s : ObjectState P S M V} {id : ℕ}
    (h : s.sent[id]? = none) :
    π.stepAction t s (.deliver id) = s := by
  simp [stepAction, h]

theorem stepAction_deliver_some [DecidableEq P] {t : ℕ} {s : ObjectState P S M V} {id : ℕ}
    {pkt : TimedPacket P M} (h : s.sent[id]? = some pkt) :
    π.stepAction t s (.deliver id) =
      ({ s with delivered := insert id s.delivered } : ObjectState P S M V).applyOut pkt.pkt.dest t
        (π.onRecv pkt.pkt.dest t pkt.pkt.src pkt.pkt.body (s.proc pkt.pkt.dest)) := by
  simp [stepAction, h]

/-- Execute a finite list of instantaneous object actions at timestamp `t`. -/
@[expose] def stepList [DecidableEq P] (t : ℕ) (s : ObjectState P S M V)
    (acts : List (ObjectAction P V)) : ObjectState P S M V :=
  acts.foldl (π.stepAction t) s

/-- Every action in `acts` is enabled at the intermediate state where it executes at time `t`. -/
@[expose] def ListEnabled [DecidableEq P] (π : ObjectProtocol P V S M) (t : ℕ) :
    ObjectState P S M V → List (ObjectAction P V) → Prop
  | _, [] => True
  | s, a :: rest => s.ActionEnabled a ∧ ListEnabled π t (π.stepAction t s a) rest

theorem stepList_nil [DecidableEq P] (t : ℕ) (s : ObjectState P S M V) :
    π.stepList t s [] = s := rfl

theorem stepList_cons [DecidableEq P] (t : ℕ) (s : ObjectState P S M V) (a : ObjectAction P V)
    (rest : List (ObjectAction P V)) :
    π.stepList t s (a :: rest) = π.stepList t (π.stepAction t s a) rest := rfl

theorem stepList_append [DecidableEq P] (t : ℕ) (s : ObjectState P S M V)
    (xs ys : List (ObjectAction P V)) :
    π.stepList t s (xs ++ ys) = π.stepList t (π.stepList t s xs) ys :=
  List.foldl_append

theorem listEnabled_append [DecidableEq P] {t : ℕ} {s : ObjectState P S M V}
    {xs ys : List (ObjectAction P V)} :
    π.ListEnabled t s (xs ++ ys) ↔
      π.ListEnabled t s xs ∧ π.ListEnabled t (π.stepList t s xs) ys := by
  induction xs generalizing s with
  | nil => simp [ListEnabled, stepList_nil]
  | cons a rest ih =>
    simp only [List.cons_append, ListEnabled, stepList_cons, ih, and_assoc]

theorem stepAction_sent_prefix [DecidableEq P] (t : ℕ) (s : ObjectState P S M V)
    (a : ObjectAction P V) :
    s.sent <+: (π.stepAction t s a).sent := by
  cases a with
  | propose _ _ => exact List.prefix_append _ _
  | tick _ => exact List.prefix_append _ _
  | deliver id =>
    dsimp only [stepAction]
    cases s.sent[id]? with
    | none => exact List.prefix_refl _
    | some _ => exact List.prefix_append _ _
  | crash _ => exact List.prefix_refl _

theorem stepAction_delivered_subset [DecidableEq P] (t : ℕ) (s : ObjectState P S M V)
    (a : ObjectAction P V) :
    s.delivered ⊆ (π.stepAction t s a).delivered := by
  cases a with
  | propose _ _ | tick _ | crash _ => exact Finset.Subset.refl _
  | deliver id =>
    dsimp only [stepAction]
    cases s.sent[id]? with
    | none => exact Finset.Subset.refl _
    | some _ => exact Finset.subset_insert _ _

theorem stepAction_crashed_subset [DecidableEq P] (t : ℕ) (s : ObjectState P S M V)
    (a : ObjectAction P V) :
    s.crashed ⊆ (π.stepAction t s a).crashed := by
  cases a with
  | propose _ _ | tick _ => exact Finset.Subset.refl _
  | deliver id =>
    dsimp only [stepAction]
    cases s.sent[id]? <;> exact Finset.Subset.refl _
  | crash p => exact Finset.subset_insert _ _

theorem stepAction_history_prefix [DecidableEq P] (t : ℕ) (s : ObjectState P S M V)
    (a : ObjectAction P V) :
    s.history <+: (π.stepAction t s a).history := by
  cases a with
  | propose p v =>
    dsimp only [stepAction, ObjectState.applyOut]
    have h1 : s.history <+: s.history ++ [.inv p () v] := List.prefix_append _ _
    split <;> [exact h1.trans (List.prefix_append _ _); exact h1]
  | tick _ =>
    dsimp only [stepAction, ObjectState.applyOut]
    split <;> [exact List.prefix_append _ _; exact List.prefix_refl _]
  | deliver id =>
    dsimp only [stepAction]
    cases s.sent[id]? with
    | none => exact List.prefix_refl _
    | some _ =>
      dsimp only [ObjectState.applyOut]
      split <;> [exact List.prefix_append _ _; exact List.prefix_refl _]
  | crash _ => exact List.prefix_refl _

theorem stepList_sent_prefix [DecidableEq P] (t : ℕ) (s : ObjectState P S M V)
    (acts : List (ObjectAction P V)) :
    s.sent <+: (π.stepList t s acts).sent := by
  induction acts generalizing s with
  | nil => exact List.prefix_refl _
  | cons a rest ih => exact (π.stepAction_sent_prefix t s a).trans (ih _)

theorem stepList_delivered_subset [DecidableEq P] (t : ℕ) (s : ObjectState P S M V)
    (acts : List (ObjectAction P V)) :
    s.delivered ⊆ (π.stepList t s acts).delivered := by
  induction acts generalizing s with
  | nil => exact Finset.Subset.refl _
  | cons a rest ih => exact (π.stepAction_delivered_subset t s a).trans (ih _)

theorem stepList_crashed_subset [DecidableEq P] (t : ℕ) (s : ObjectState P S M V)
    (acts : List (ObjectAction P V)) :
    s.crashed ⊆ (π.stepList t s acts).crashed := by
  induction acts generalizing s with
  | nil => exact Finset.Subset.refl _
  | cons a rest ih => exact (π.stepAction_crashed_subset t s a).trans (ih _)

theorem stepList_history_prefix [DecidableEq P] (t : ℕ) (s : ObjectState P S M V)
    (acts : List (ObjectAction P V)) :
    s.history <+: (π.stepList t s acts).history := by
  induction acts generalizing s with
  | nil => exact List.prefix_refl _
  | cons a rest ih => exact (π.stepAction_history_prefix t s a).trans (ih _)

theorem initState_historySyncInv [DecidableEq P] : π.initState.HistorySyncInv := by
  intro q
  simp [initState]

theorem stepAction_historySyncInv [DecidableEq P] (t : ℕ) {s : ObjectState P S M V}
    {a : ObjectAction P V} (hen : s.ActionEnabled a) (hinv : s.HistorySyncInv) :
    (π.stepAction t s a).HistorySyncInv := by
  cases a with
  | propose p v =>
    obtain ⟨_, hnone⟩ := hen
    apply ObjectState.applyOut_historySyncInv
    intro q
    by_cases hqp : q = p
    · subst hqp
      have hq := hinv q
      cases hr : s.returned q with
      | none =>
        rw [hnone, hr] at hq
        simp only [↓reduceIte, History.procSubhistory_append, History.procSubhistory_cons,
          History.procSubhistory_nil, Event.proc_inv, hq, List.nil_append]
      | some w =>
        rw [hnone, hr] at hq
        exact False.elim hq
    · have hq := hinv q
      simp only [hqp, ↓reduceIte, History.procSubhistory_append, History.procSubhistory_cons,
        History.procSubhistory_nil, Event.proc_inv, Ne.symm hqp, List.append_nil]
      exact hq
  | tick _ => exact ObjectState.applyOut_historySyncInv _ _ _ hinv
  | deliver id =>
    dsimp only [stepAction]
    cases s.sent[id]? with
    | none => exact hinv
    | some pkt =>
      exact ObjectState.applyOut_historySyncInv pkt.pkt.dest t _ hinv
  | crash _ => exact hinv

theorem stepList_historySyncInv [DecidableEq P] (t : ℕ) {s : ObjectState P S M V}
    {acts : List (ObjectAction P V)} (hen : π.ListEnabled t s acts) (hinv : s.HistorySyncInv) :
    (π.stepList t s acts).HistorySyncInv := by
  induction acts generalizing s with
  | nil => exact hinv
  | cons a rest ih =>
    exact ih hen.2 (π.stepAction_historySyncInv t hen.1 hinv)

end ObjectProtocol

/-- A timed schedule for a consensus object run: the finite list of atomic events occurring at
each discrete timestamp `t : ℕ`. -/
structure ObjectRun (P V : Type*) where
  /-- Finite list of atomic actions executed instantaneously at timestamp `t`. -/
  events : ℕ → List (ObjectAction P V)

namespace ObjectRun

variable {P V S M : Type*} [DecidableEq P]

/-- Global object configuration immediately *before* executing timestamp `t`. -/
@[expose] def stateBefore (π : ObjectProtocol P V S M) (r : ObjectRun P V) :
    ℕ → ObjectState P S M V
  | 0 => π.initState
  | t + 1 => π.stepList t (stateBefore π r t) (r.events t)

/-- Global object configuration immediately *after* executing all events at timestamp `t`. -/
@[expose] def stateAfter (π : ObjectProtocol P V S M) (r : ObjectRun P V) (t : ℕ) :
    ObjectState P S M V :=
  stateBefore π r (t + 1)

theorem stateBefore_zero (π : ObjectProtocol P V S M) (r : ObjectRun P V) :
    r.stateBefore π 0 = π.initState := rfl

theorem stateBefore_succ (π : ObjectProtocol P V S M) (r : ObjectRun P V) (t : ℕ) :
    r.stateBefore π (t + 1) = π.stepList t (r.stateBefore π t) (r.events t) := rfl

theorem stateAfter_eq (π : ObjectProtocol P V S M) (r : ObjectRun P V) (t : ℕ) :
    r.stateAfter π t = π.stepList t (r.stateBefore π t) (r.events t) := rfl

theorem stateBefore_sent_prefix_mono (π : ObjectProtocol P V S M) (r : ObjectRun P V)
    {t₁ t₂ : ℕ} (h : t₁ ≤ t₂) :
    (r.stateBefore π t₁).sent <+: (r.stateBefore π t₂).sent := by
  induction h with
  | refl => exact List.prefix_refl _
  | step _ ih => exact ih.trans (π.stepList_sent_prefix _ _ _)

theorem stateBefore_delivered_mono (π : ObjectProtocol P V S M) (r : ObjectRun P V)
    {t₁ t₂ : ℕ} (h : t₁ ≤ t₂) :
    (r.stateBefore π t₁).delivered ⊆ (r.stateBefore π t₂).delivered := by
  induction h with
  | refl => exact Finset.Subset.refl _
  | step _ ih => exact ih.trans (π.stepList_delivered_subset _ _ _)

theorem stateBefore_crashed_mono (π : ObjectProtocol P V S M) (r : ObjectRun P V)
    {t₁ t₂ : ℕ} (h : t₁ ≤ t₂) :
    (r.stateBefore π t₁).crashed ⊆ (r.stateBefore π t₂).crashed := by
  induction h with
  | refl => exact Finset.Subset.refl _
  | step _ ih => exact ih.trans (π.stepList_crashed_subset _ _ _)

theorem stateBefore_history_prefix_mono (π : ObjectProtocol P V S M) (r : ObjectRun P V)
    {t₁ t₂ : ℕ} (h : t₁ ≤ t₂) :
    (r.stateBefore π t₁).history <+: (r.stateBefore π t₂).history := by
  induction h with
  | refl => exact List.prefix_refl _
  | step _ ih => exact ih.trans (π.stepList_history_prefix _ _ _)

/-- The monotone `Cslib.Distributed.FailureDetectors.FailurePattern` induced by object run `r`. -/
def failurePattern (π : ObjectProtocol P V S M) (r : ObjectRun P V) : FailurePattern P :=
  FailurePattern.ofSucc (fun t => (r.stateAfter π t).crashed)
    (fun t => π.stepList_crashed_subset (t + 1) _ _)

/-- Set of processes that crash at some point during object run `r`. -/
def Faulty (π : ObjectProtocol P V S M) (r : ObjectRun P V) : Set P :=
  (r.failurePattern π).Crashed

/-- Set of processes that never crash during object run `r`. -/
def Correct (π : ObjectProtocol P V S M) (r : ObjectRun P V) : Set P :=
  (r.failurePattern π).Correct

/-- The `Correct` set of `r.failurePattern π` equals `r.Correct π`. -/
theorem failurePattern_correct_eq (π : ObjectProtocol P V S M) (r : ObjectRun P V) :
    (r.failurePattern π).Correct = r.Correct π := by
  rfl

/-- The `Crashed` set of `r.failurePattern π` equals `r.Faulty π`. -/
theorem failurePattern_crashed_eq (π : ObjectProtocol P V S M) (r : ObjectRun P V) :
    (r.failurePattern π).Crashed = r.Faulty π := by
  rfl

theorem mem_faulty_iff (π : ObjectProtocol P V S M) (r : ObjectRun P V) (p : P) :
    p ∈ r.Faulty π ↔ ∃ t, p ∈ (r.stateAfter π t).crashed := by
  simp only [Faulty, failurePattern, FailurePattern.mem_crashed_iff, FailurePattern.ofSucc]

theorem mem_correct_iff (π : ObjectProtocol P V S M) (r : ObjectRun P V) (p : P) :
    p ∈ r.Correct π ↔ ∀ t, p ∉ (r.stateAfter π t).crashed := by
  simp only [Correct, failurePattern, FailurePattern.mem_correct_iff, FailurePattern.ofSucc]

theorem not_mem_faulty_iff_mem_correct (π : ObjectProtocol P V S M) (r : ObjectRun P V) (p : P) :
    p ∉ r.Faulty π ↔ p ∈ r.Correct π := by
  rw [mem_faulty_iff, mem_correct_iff]
  push Not
  rfl

/-- Validity of a partially synchronous consensus object run with post-GST delay bound `Δ` and at
most `f` process crashes. -/
structure Valid (π : ObjectProtocol P V S M) (Δ f : ℕ) (r : ObjectRun P V) : Prop where
  /-- Every scheduled event at every timestamp is enabled when executed. -/
  enabled : ∀ t, π.ListEnabled t (r.stateBefore π t) (r.events t)
  /-- Each process executes `tick p` at most once per timestamp. -/
  tick_nodup : ∀ t p, (r.events t).countP (ObjectAction.isTick p) ≤ 1
  /-- Every correct process executes `tick p` at every timestamp `t`. -/
  tick_live : ∀ t p, p ∈ r.Correct π → .tick p ∈ r.events t
  /-- At most `f` processes ever crash. -/
  fault_bound : ∃ F : Finset P, F.card ≤ f ∧ ∀ p, p ∈ r.Faulty π → p ∈ F
  /-- Partial synchrony & reliable links (PL1). -/
  partial_sync : ∃ gst : ℕ, ∀ t id pkt,
    (r.stateAfter π t).sent[id]? = some pkt →
    pkt.pkt.src ∈ r.Correct π → pkt.pkt.dest ∈ r.Correct π →
    max pkt.sendTime gst + Δ ≤ t → id ∈ (r.stateAfter π t).delivered

theorem Valid.historySyncInv {π : ObjectProtocol P V S M} {Δ f : ℕ} {r : ObjectRun P V}
    (hv : r.Valid π Δ f) (t : ℕ) : (r.stateBefore π t).HistorySyncInv := by
  induction t with
  | zero => exact π.initState_historySyncInv
  | succ k ih => exact π.stepList_historySyncInv k (hv.enabled k) ih

/-- Every valid consensus object run produces a well-formed concurrent history at every time `t`. -/
theorem validObjectRun_history_wellFormed {π : ObjectProtocol P V S M} {Δ f : ℕ}
    {r : ObjectRun P V} (hv : r.Valid π Δ f) (t : ℕ) :
    History.WellFormed (r.stateAfter π t).history :=
  (hv.historySyncInv (t + 1)).wellFormed

/-- Definition 2 (`main.tex:248-256`) for consensus object runs: an `E`-faulty synchronous run of
object protocol `π`. -/
structure IsEFaultySync (π : ObjectProtocol P V S M) (Δ : ℕ) (E : Finset P)
    (r : ObjectRun P V) : Prop where
  /-- The run is a valid partially synchronous object run tolerating `|E|` crashes. -/
  valid : r.Valid π Δ E.card
  /-- Processes in `E` crash at `t = 0`, and no other process ever crashes. -/
  crashed_eq : ∀ t, (r.stateAfter π t).crashed = E
  /-- Processes in `E` take no `tick` or `propose` steps. -/
  no_step_faulty : ∀ p ∈ E, ∀ t, .tick p ∉ r.events t ∧ ∀ v, .propose p v ∉ r.events t
  /-- Every delivery at time `t` delivers a packet from the immediately preceding round precisely
  at `(pkt.sendTime / Δ + 1) * Δ`. -/
  deliver_exact_round : ∀ t id, .deliver id ∈ r.events t →
    ∃ pkt, (r.stateBefore π t).sent[id]? = some pkt ∧ t = (roundOf Δ pkt.sendTime + 1) * Δ
  /-- Every packet sent during round `k` to a correct process is delivered by `(k + 1) * Δ`. -/
  deliver_all_prev_round : ∀ k id pkt,
    (r.stateAfter π ((k + 1) * Δ)).sent[id]? = some pkt →
    pkt.pkt.dest ∉ E → roundOf Δ pkt.sendTime ≤ k →
    id ∈ (r.stateAfter π ((k + 1) * Δ)).delivered
  /-- At every timestamp `t`, all `deliver`/`crash` events precede all `propose`/`tick` events. -/
  deliver_before_local : ∀ t, ∃ (ds ts : List (ObjectAction P V)),
    (∀ a ∈ ds, (∃ id, a = .deliver id) ∨ (∃ p, a = .crash p)) ∧
    (∀ a ∈ ts, (∃ p, a = .tick p) ∨ (∃ p v, a = .propose p v)) ∧
    r.events t = ds ++ ts

/-- Definition 3 (`main.tex:261-263`) for consensus objects: process `p` decides (returns from
`propose`) by time `2Δ`. -/
@[expose] def IsTwoStepFor (π : ObjectProtocol P V S M) (Δ : ℕ) (p : P)
    (r : ObjectRun P V) : Prop :=
  ∃ v : V, (r.stateAfter π (2 * Δ)).returned p = some v

/-- Predicate asserting that in run `r`, process `p` is the only process to invoke `propose`,
invoking `propose(v)` at `t = 0` (the beginning of the first round). -/
@[expose] def OnlyProposes (p : P) (v : V) (r : ObjectRun P V) : Prop :=
  .propose p v ∈ r.events 0 ∧
    ∀ t q w, .propose q w ∈ r.events t → t = 0 ∧ q = p ∧ w = v

/-- Predicate asserting that in run `r`, all processes in `Π \ E` invoke `propose(v)` at `t = 0`
(the beginning of the first round), and no other `propose` invocations occur. -/
@[expose] def AllCorrectPropose (E : Finset P) (v : V) (r : ObjectRun P V) : Prop :=
  (∀ q, q ∉ E → .propose q v ∈ r.events 0) ∧
    ∀ t q w, .propose q w ∈ r.events t → t = 0 ∧ q ∉ E ∧ w = v

end ObjectRun

namespace ObjectProtocol

variable {P V S M : Type*} [DecidableEq P] (π : ObjectProtocol P V S M)

/-- Definition 1 (`main.tex:240-242` & `main.tex:205-208`): consensus object protocol `π` is
`f`-resilient if every valid partially synchronous run with at most `f` crashes is linearizable
with respect to `consensusSeqSpec` at every finite prefix and wait-free (every correct process that
invokes `propose` eventually returns a decision). -/
structure IsFResilient (Δ f : ℕ) : Prop where
  /-- Linearizability (`Cslib.Distributed.ConcurrentObjects.IsLinearizable`) of every finite
  prefix with respect to `consensusSeqSpec`. -/
  linearizable : ∀ r : ObjectRun P V, r.Valid π Δ f →
    ∀ t, IsLinearizable (consensusSeqSpec P V) (r.stateAfter π t).history
  /-- Wait-free termination under at most `f` crashes: every correct process that invokes `propose`
  eventually returns a decision. -/
  termination : ∀ r : ObjectRun P V, r.Valid π Δ f →
    ∀ p t₀ v, p ∈ r.Correct π → (r.stateAfter π t₀).proposed p = some v →
      ∃ t w, (r.stateAfter π t).returned p = some w

/-- Definition 5 (`main.tex:538-547`, `def:ets-obj`) item 1 (`def:ets-obj-one`): solo-proposer
two-step property (sufficient by itself for the lower bound of Theorem 2, per `main.tex:548`). -/
@[expose] def IsETwoStepItem1 (Δ e : ℕ) : Prop :=
  ∀ E : Finset P, E.card = e → ∀ (v : V) (p : P), p ∉ E →
    ∃ r : ObjectRun P V, r.IsEFaultySync π Δ E ∧ r.OnlyProposes p v ∧ r.IsTwoStepFor π Δ p

/-- Definition 5 (`main.tex:538-547`, `def:ets-obj`): consensus object protocol `π` is `e`-two-step
if for every `E ⊆ Π` of size `e`:
1. For every `v` and `p ∈ Π \ E`, there exists an `E`-faulty synchronous run in which only `p`
   calls `propose(v)` and the run is two-step for `p`.
2. For every `v` and `p ∈ Π \ E`, there exists an `E`-faulty synchronous run in which all processes
   in `Π \ E` call `propose(v)` at the beginning of round 1 and the run is two-step for `p`. -/
structure IsETwoStep (Δ e : ℕ) : Prop where
  /-- Item 1 (`def:ets-obj-one`): solo proposer decides in two steps. -/
  solo_twoStep : π.IsETwoStepItem1 Δ e
  /-- Item 2 (`def:ets-obj-two`): unanimous proposers allow any correct process to decide in two
  steps. -/
  unanimous_twoStep : ∀ E : Finset P, E.card = e → ∀ (v : V) (p : P), p ∉ E →
    ∃ r : ObjectRun P V, r.IsEFaultySync π Δ E ∧ r.AllCorrectPropose E v ∧ r.IsTwoStepFor π Δ p

theorem IsFResilient.mono {Δ f f' : ℕ} (h : π.IsFResilient Δ f) (hle : f' ≤ f) :
    π.IsFResilient Δ f' where
  linearizable r hr := h.linearizable r {
    hr with
    fault_bound := by
      obtain ⟨F, hFcard, hF⟩ := hr.fault_bound
      exact ⟨F, hFcard.trans hle, hF⟩ }
  termination r hr := h.termination r {
    hr with
    fault_bound := by
      obtain ⟨F, hFcard, hF⟩ := hr.fault_bound
      exact ⟨F, hFcard.trans hle, hF⟩ }

end ObjectProtocol

/-! ### Linearizability Bridge Lemmas for `consensusSeqSpec` -/

private theorem evalMachine_consensus_some {P V : Type*} {w : V}
    {S : History P (fun _ : Unit => V) (fun _ : Unit => V)}
    (heval : SeqSpec.evalMachine () consensusStep (some w) S) :
    ∀ p r, Event.resp p () r ∈ S → r = w := by
  match S with
  | [] => intro _ _ h; cases h
  | [.inv _ _ _] => intro _ _ h; simp at h
  | [.resp _ _ _] | .inv _ _ _ :: .inv _ _ _ :: _ | .resp _ _ _ :: _ :: _ =>
    exact False.elim heval
  | .inv p₁ y₁ op :: .resp p₂ y₂ res :: rest =>
    obtain ⟨hx₁, hx₂, _, hres, hrest⟩ := heval
    cases hx₁; cases hx₂
    dsimp only [consensusStep] at hres hrest
    intro p r hmem
    rcases List.mem_cons.mp hmem with h1 | h1
    · cases h1
    · rcases List.mem_cons.mp h1 with h2 | h2
      · injection h2 with _ _ hrew
        exact hrew.trans hres.symm
      · exact evalMachine_consensus_some hrest p r h2

private theorem evalMachine_consensus_none {P V : Type*}
    {S : History P (fun _ : Unit => V) (fun _ : Unit => V)}
    (heval : SeqSpec.evalMachine () consensusStep (none : Option V) S) :
    (∀ p₁ p₂ r₁ r₂, Event.resp p₁ () r₁ ∈ S → Event.resp p₂ () r₂ ∈ S → r₁ = r₂) ∧
    (∀ p r, Event.resp p () r ∈ S → ∃ q, Event.inv q () r ∈ S) := by
  match S with
  | [] => exact ⟨fun _ _ _ _ h => (by cases h), fun _ _ h => (by cases h)⟩
  | [.inv _ _ _] =>
    exact ⟨fun _ _ _ _ h => by simp at h, fun _ _ h => by simp at h⟩
  | [.resp _ _ _] | .inv _ _ _ :: .inv _ _ _ :: _ | .resp _ _ _ :: _ :: _ =>
    exact False.elim heval
  | .inv p₁ y₁ op :: .resp p₂ y₂ res :: rest =>
    obtain ⟨hx₁, hx₂, _, hres, hrest⟩ := heval
    cases hx₁; cases hx₂
    dsimp only [consensusStep] at hres hrest
    have hrest_eq := evalMachine_consensus_some hrest
    have hall : ∀ p r, Event.resp p () r ∈
        (Event.inv p₁ () op :: Event.resp p₂ () res :: rest :
          History P (fun _ : Unit => V) (fun _ : Unit => V)) → r = op := by
      intro p r hmem
      rcases List.mem_cons.mp hmem with h1 | h1
      · cases h1
      · rcases List.mem_cons.mp h1 with h2 | h2
        · injection h2 with _ _ hrew
          exact hrew.trans hres.symm
        · exact hrest_eq p r h2
    refine ⟨fun p₁' p₂' r₁ r₂ h₁ h₂ => (hall p₁' r₁ h₁).trans (hall p₂' r₂ h₂).symm,
      fun p r hmem => ?_⟩
    rw [hall p r hmem]
    exact ⟨p₁, List.mem_cons_self⟩

private theorem mem_complete_of_resp {P V : Type*} [DecidableEq P]
    {H : History P (fun _ : Unit => V) (fun _ : Unit => V)} {p : P} {r : V}
    (hmem : Event.resp p () r ∈ H) : Event.resp p () r ∈ History.complete H := by
  induction H with
  | nil => cases hmem
  | cons e rest ih =>
    rcases List.mem_cons.mp hmem with rfl | hrest
    · simp [History.complete]
    · cases e with
      | resp _ _ _ => exact List.mem_cons_of_mem _ (ih hrest)
      | inv q _ _ =>
        dsimp only [History.complete]
        split
        · exact List.mem_cons_of_mem _ (ih hrest)
        · exact ih hrest

private theorem mem_of_mem_complete {P V : Type*} [DecidableEq P]
    {H : History P (fun _ : Unit => V) (fun _ : Unit => V)}
    {e : Event P (fun _ : Unit => V) (fun _ : Unit => V)}
    (hmem : e ∈ History.complete H) : e ∈ H := by
  induction H with
  | nil => cases hmem
  | cons a rest ih =>
    cases a with
    | resp _ _ _ =>
      rcases List.mem_cons.mp hmem with rfl | hr
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (ih hr)
    | inv q _ _ =>
      dsimp only [History.complete] at hmem
      split at hmem
      · rcases List.mem_cons.mp hmem with rfl | hr
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (ih hr)
      · exact List.mem_cons_of_mem _ (ih hmem)

private theorem mem_equiv_iff {P V : Type*} [DecidableEq P]
    {H₁ H₂ : History P (fun _ : Unit => V) (fun _ : Unit => V)}
    (heq : History.Equivalent H₁ H₂)
    (e : Event P (fun _ : Unit => V) (fun _ : Unit => V)) :
    e ∈ H₁ ↔ e ∈ H₂ := by
  have hsub := congrArg (e ∈ ·) (heq e.proc)
  simpa [History.procSubhistory] using hsub

/-- Any history linearizable with respect to `consensusSeqSpec` satisfies Consensus Agreement: all
response events in `H` return the same value. -/
theorem isLinearizable_consensus_agreement {P V : Type*} [DecidableEq P]
    {H : History P (fun _ : Unit => V) (fun _ : Unit => V)}
    (hlin : IsLinearizable (consensusSeqSpec P V) H)
    {p₁ p₂ : P} {v₁ v₂ : V}
    (h₁ : Event.resp p₁ () v₁ ∈ H) (h₂ : Event.resp p₂ () v₂ ∈ H) : v₁ = v₂ := by
  obtain ⟨H', ⟨R, _, rfl, _⟩, S, _, hleg, heq, _⟩ := hlin
  have hS : SeqSpec.evalMachine () consensusStep (none : Option V) S := by
    have hleg0 := hleg ()
    have hobj : History.objSubhistory S () = S := by
      rw [History.objSubhistory, List.filter_eq_self]
      intro e _; cases e.obj; exact decide_eq_true rfl
    rw [hobj] at hleg0
    dsimp only [consensusSeqSpec] at hleg0
    exact (SeqSpec.mem_ofMachine_allowed () (none : Option V) consensusStep S).mp hleg0
  have hm₁ : Event.resp p₁ () v₁ ∈ S :=
    (mem_equiv_iff heq _).mp (mem_complete_of_resp (List.mem_append_left R h₁))
  have hm₂ : Event.resp p₂ () v₂ ∈ S :=
    (mem_equiv_iff heq _).mp (mem_complete_of_resp (List.mem_append_left R h₂))
  exact (evalMachine_consensus_none hS).1 p₁ p₂ v₁ v₂ hm₁ hm₂

/-- Any history linearizable with respect to `consensusSeqSpec` satisfies Consensus Validity: every
returned value was invoked by some process in `H`. -/
theorem isLinearizable_consensus_validity {P V : Type*} [DecidableEq P]
    {H : History P (fun _ : Unit => V) (fun _ : Unit => V)}
    (hlin : IsLinearizable (consensusSeqSpec P V) H)
    {p : P} {v : V} (h : Event.resp p () v ∈ H) :
    ∃ q : P, Event.inv q () v ∈ H := by
  obtain ⟨H', ⟨R, hR, rfl, _⟩, S, _, hleg, heq, _⟩ := hlin
  have hS : SeqSpec.evalMachine () consensusStep (none : Option V) S := by
    have hleg0 := hleg ()
    have hobj : History.objSubhistory S () = S := by
      rw [History.objSubhistory, List.filter_eq_self]
      intro e _; cases e.obj; exact decide_eq_true rfl
    rw [hobj] at hleg0
    dsimp only [consensusSeqSpec] at hleg0
    exact (SeqSpec.mem_ofMachine_allowed () (none : Option V) consensusStep S).mp hleg0
  have hm : Event.resp p () v ∈ S :=
    (mem_equiv_iff heq _).mp (mem_complete_of_resp (List.mem_append_left R h))
  obtain ⟨q, hqS⟩ := (evalMachine_consensus_none hS).2 p v hm
  have hqHR : Event.inv q () v ∈ H ++ R := mem_of_mem_complete ((mem_equiv_iff heq _).mpr hqS)
  rcases List.mem_append.mp hqHR with hqH | hqR
  · exact ⟨q, hqH⟩
  · have htrue := hR (.inv q () v) hqR
    simp at htrue

/-- Agreement for any valid run of an `f`-resilient consensus object protocol. -/
theorem ObjectProtocol.IsFResilient.agreement {P V S M : Type*} [DecidableEq P]
    {π : ObjectProtocol P V S M} {Δ f : ℕ} (hres : π.IsFResilient Δ f)
    {r : ObjectRun P V} (hv : r.Valid π Δ f) {t : ℕ} {p₁ p₂ : P} {v₁ v₂ : V}
    (h₁ : (r.stateAfter π t).returned p₁ = some v₁)
    (h₂ : (r.stateAfter π t).returned p₂ = some v₂) : v₁ = v₂ := by
  have hsync := hv.historySyncInv (t + 1)
  exact isLinearizable_consensus_agreement (hres.linearizable r hv t)
    ((hsync.mem_resp_iff p₁ v₁).mpr h₁) ((hsync.mem_resp_iff p₂ v₂).mpr h₂)

/-- Validity for any valid run of an `f`-resilient consensus object protocol. -/
theorem ObjectProtocol.IsFResilient.validity {P V S M : Type*} [DecidableEq P]
    {π : ObjectProtocol P V S M} {Δ f : ℕ} (hres : π.IsFResilient Δ f)
    {r : ObjectRun P V} (hv : r.Valid π Δ f) {t : ℕ} {p : P} {v : V}
    (h : (r.stateAfter π t).returned p = some v) :
    ∃ q : P, (r.stateAfter π t).proposed q = some v := by
  have hsync := hv.historySyncInv (t + 1)
  obtain ⟨q, hq⟩ := isLinearizable_consensus_validity (hres.linearizable r hv t)
    ((hsync.mem_resp_iff p v).mpr h)
  exact ⟨q, (hsync.mem_inv_iff q v).mp hq⟩

end Papers.arxiv_2505_03627
