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

public import Papers.arxiv_2505_03627.Protocol

/-!
# Unified Trace Semantics and Invariants for the Figure 1 Protocol

Provides a shared trace model (`ProtoState`, `ProtoAct`, `ValidTrace`) covering both
`fastTaskProtocol` (`isObj = false`) and `fastObjectProtocol` (`isObj = true`), proves all
inductive state invariants (`StateInv`: ballot monotonicity, ballot-0 vote uniqueness,
`2A` per-ballot uniqueness, `1B` soundness, fast-decision lock, and validity), and lifts any
valid prefix of a `TaskRun` or `ObjectRun` into `ValidTrace`.

## Main definitions

* `ProtoState`, `ProtoAct`, `stepProto`, `ValidTrace`, `runTrace`: unified single-step protocol
  execution model.
* `StateInv`: inductive safety invariant bundle preserved by every valid protocol step.

## Main results

* `stateInv_init_task`, `stateInv_init_obj`, `stateInv_trace`: `StateInv` holds along every valid
  trace of both task and object protocols.
* `taskRun_to_validTrace`, `objectRun_to_validTrace`: exact embedding of valid `TaskRun` and
  `ObjectRun` prefixes into `ValidTrace`.
-/

public section

namespace Papers.arxiv_2505_03627

/-! ### Unified Trace State & Transitions -/

/-- Unified execution state for both `fastTaskProtocol` (`isObj = false`) and
`fastObjectProtocol` (`isObj = true`). -/
structure ProtoState (P V : Type*) where
  /-- Current per-process local states. -/
  proc : P → FastLocalState P V
  /-- Network packet log emitted so far. -/
  sent : List (TimedPacket P (FastMsg P V))
  /-- Recorded proposals (`some (I p)` from start for tasks; updated on `propose` for objects). -/
  proposed : P → Option V
  /-- Log of `(p, v)` decisions emitted via `decideVal = some v`. -/
  decisions : List (P × V)
  /-- Processes that have decided on the fast path (`bal = 0`) and their decided value. -/
  fastDecided : P → Option V

/-- Initial unified state for a consensus task with initial configuration `I`. -/
@[expose] def protoInitTask {P V : Type*} (I : P → V) : ProtoState P V where
  proc _p := { initial := some (I _p), knownVal := some (I _p) }
  sent := []
  proposed p := some (I p)
  decisions := []
  fastDecided _ := none

/-- Initial unified state for a consensus object (no proposals yet). -/
@[expose] def protoInitObj {P V : Type*} : ProtoState P V where
  proc _ := {}
  sent := []
  proposed _ := none
  decisions := []
  fastDecided _ := none

/-- Single-process event in the unified protocol trace. -/
inductive ProtoAct (P V : Type*) where
  /-- Local clock tick at process `p` and time `t`. -/
  | tick (p : P) (t : ℕ)
  /-- Delivery of `msg` from `src` to `p` at time `t`. -/
  | recv (p : P) (t : ℕ) (src : P) (msg : FastMsg P V)
  /-- Consensus object invocation `propose(v)` at `p` and time `t` (`isObj = true` only). -/
  | propose (p : P) (t : ℕ) (v : V)

/-- Enabledness predicate for a `ProtoAct` in state `u`. -/
@[expose] def ValidAct {P V : Type*} (isObj : Bool) (u : ProtoState P V) : ProtoAct P V → Prop
  | .tick _ _ => True
  | .recv p _ src msg =>
    ∃ pkt ∈ u.sent, pkt.pkt.src = src ∧ pkt.pkt.dest = p ∧ pkt.pkt.body = msg
  | .propose p _ _ => isObj = true ∧ u.proposed p = none

/-- Apply a `StepOut` to a `ProtoState`, recording `fastDecided` if `fastVal = some v`. -/
@[expose, simps] def applyProtoOut {P V : Type*} [DecidableEq P]
    (u : ProtoState P V) (p : P) (t : ℕ)
    (out : StepOut P (FastLocalState P V) (FastMsg P V) V)
    (fastVal : Option V) : ProtoState P V where
  proc q := if q = p then out.nextState else u.proc q
  sent := u.sent ++ mkTimedPackets p t out.outgoing
  proposed := u.proposed
  decisions := u.decisions ++ match out.decideVal with | some v => [(p, v)] | none => []
  fastDecided q := match fastVal with
    | some v => if q = p then some v else u.fastDecided q
    | none => u.fastDecided q

theorem applyProtoOut_noop {P V : Type*} [DecidableEq P] (u : ProtoState P V) (p : P) (t : ℕ) :
    applyProtoOut u p t { nextState := u.proc p, outgoing := [], decideVal := none } none = u := by
  cases u; simp only [applyProtoOut, mkTimedPackets_nil, List.append_nil]
  congr 1; funext q; by_cases hqp : q = p <;> simp [hqp]

/-- Single-step transition function of the unified trace model. -/
@[expose] def stepProto {P V : Type*} [Fintype P] [DecidableEq P] [LinearOrder V]
    (isObj : Bool) (ord : P ≃ Fin (Fintype.card P)) (Δ f e : ℕ)
    (u : ProtoState P V) : ProtoAct P V → ProtoState P V
  | .tick p t =>
    let st := u.proc p
    let out := fastOnTick isObj ord Δ e p t st
    let fv :=
      if !isObj ∧ !st.started ∧ st.bal = 0 ∧ st.val.isNone ∧ st.decided.isNone ∧
          Fintype.card P - e ≤ 1 then st.initial
      else none
    applyProtoOut u p t out fv
  | .recv p t src msg =>
    let st := u.proc p
    let out := fastOnRecv isObj ord f e p t src msg st
    let fv :=
      match msg with
      | .twoB 0 v =>
        let twoBs' : ℕ → V → P → Bool := fun b' w r =>
          if b' = 0 ∧ w = v ∧ r = src then true else st.twoBs b' w r
        let voters := twoBVoters { st with twoBs := twoBs' } 0 v
        if st.decided.isNone ∧ st.bal = 0 ∧ st.initial = some v ∧
            Fintype.card P - e ≤ (insert p voters).card ∧ (st.val = none ∨ st.val = some v)
        then some v else none
      | _ => none
    applyProtoOut u p t out fv
  | .propose p t v =>
    let st := u.proc p
    let out := fastOnPropose ord e p t v st
    let fv :=
      if st.val.isNone ∧ st.bal = 0 ∧ st.decided.isNone ∧ Fintype.card P - e ≤ 1 then some v
      else none
    let u' := { u with proposed := fun q => if q = p then some v else u.proposed q }
    applyProtoOut u' p t out fv

theorem stepProto_tick {P V : Type*} [Fintype P] [DecidableEq P] [LinearOrder V]
    (isObj : Bool) (ord : P ≃ Fin (Fintype.card P)) (Δ f e : ℕ)
    (u : ProtoState P V) (p : P) (t : ℕ) :
    stepProto isObj ord Δ f e u (.tick p t) =
      let st := u.proc p
      let out := fastOnTick isObj ord Δ e p t st
      let fv :=
        if !isObj ∧ !st.started ∧ st.bal = 0 ∧ st.val.isNone ∧ st.decided.isNone ∧
            Fintype.card P - e ≤ 1 then st.initial
        else none
      applyProtoOut u p t out fv := rfl

theorem stepProto_recv {P V : Type*} [Fintype P] [DecidableEq P] [LinearOrder V]
    (isObj : Bool) (ord : P ≃ Fin (Fintype.card P)) (Δ f e : ℕ)
    (u : ProtoState P V) (p : P) (t : ℕ) (src : P) (msg : FastMsg P V) :
    stepProto isObj ord Δ f e u (.recv p t src msg) =
      let st := u.proc p
      let out := fastOnRecv isObj ord f e p t src msg st
      let fv :=
        match msg with
        | .twoB 0 v =>
          let twoBs' : ℕ → V → P → Bool := fun b' w r =>
            if b' = 0 ∧ w = v ∧ r = src then true else st.twoBs b' w r
          let voters := twoBVoters { st with twoBs := twoBs' } 0 v
          if st.decided.isNone ∧ st.bal = 0 ∧ st.initial = some v ∧
              Fintype.card P - e ≤ (insert p voters).card ∧ (st.val = none ∨ st.val = some v)
          then some v else none
        | _ => none
      applyProtoOut u p t out fv := rfl

theorem stepProto_propose {P V : Type*} [Fintype P] [DecidableEq P] [LinearOrder V]
    (isObj : Bool) (ord : P ≃ Fin (Fintype.card P)) (Δ f e : ℕ)
    (u : ProtoState P V) (p : P) (t : ℕ) (v : V) :
    stepProto isObj ord Δ f e u (.propose p t v) =
      let st := u.proc p
      let out := fastOnPropose ord e p t v st
      let fv :=
        if st.val.isNone ∧ st.bal = 0 ∧ st.decided.isNone ∧ Fintype.card P - e ≤ 1 then some v
        else none
      let u' := { u with proposed := fun q => if q = p then some v else u.proposed q }
      applyProtoOut u' p t out fv := rfl

/-- Execute a list of unified protocol actions from state `u`. -/
@[expose] def runTrace {P V : Type*} [Fintype P] [DecidableEq P] [LinearOrder V]
    (isObj : Bool) (ord : P ≃ Fin (Fintype.card P)) (Δ f e : ℕ)
    (u : ProtoState P V) : List (ProtoAct P V) → ProtoState P V
  | [] => u
  | a :: rest => runTrace isObj ord Δ f e (stepProto isObj ord Δ f e u a) rest

/-- Validity of an action list from state `u`. -/
@[expose] def ValidTrace {P V : Type*} [Fintype P] [DecidableEq P] [LinearOrder V]
    (isObj : Bool) (ord : P ≃ Fin (Fintype.card P)) (Δ f e : ℕ)
    (u : ProtoState P V) : List (ProtoAct P V) → Prop
  | [] => True
  | a :: rest =>
    ValidAct isObj u a ∧ ValidTrace isObj ord Δ f e (stepProto isObj ord Δ f e u a) rest

theorem runTrace_append {P V : Type*} [Fintype P] [DecidableEq P] [LinearOrder V]
    (isObj : Bool) (ord : P ≃ Fin (Fintype.card P)) (Δ f e : ℕ)
    (u : ProtoState P V) (xs ys : List (ProtoAct P V)) :
    runTrace isObj ord Δ f e u (xs ++ ys) =
      runTrace isObj ord Δ f e (runTrace isObj ord Δ f e u xs) ys := by
  induction xs generalizing u with
  | nil => rfl
  | cons a rest ih => exact ih _

theorem validTrace_append {P V : Type*} [Fintype P] [DecidableEq P] [LinearOrder V]
    (isObj : Bool) (ord : P ≃ Fin (Fintype.card P)) (Δ f e : ℕ)
    (u : ProtoState P V) (xs ys : List (ProtoAct P V)) :
    ValidTrace isObj ord Δ f e u (xs ++ ys) ↔
      ValidTrace isObj ord Δ f e u xs ∧
        ValidTrace isObj ord Δ f e (runTrace isObj ord Δ f e u xs) ys := by
  induction xs generalizing u with
  | nil => simp [ValidTrace, runTrace]
  | cons a rest ih => simp only [List.cons_append, ValidTrace, runTrace, ih, and_assoc]

/-! ### Packet Predicates on `ProtoState` -/

/-- Process `p` has emitted `Propose(v)` in `u.sent`. -/
@[expose] def SentPropose {P V : Type*} (u : ProtoState P V) (p : P) (v : V) : Prop :=
  ∃ pkt ∈ u.sent, pkt.pkt.src = p ∧ pkt.pkt.body = .propose v

/-- Process `q` has emitted `2B(b, v)` to `coord` in `u.sent`. -/
@[expose] def SentTwoB {P V : Type*} (u : ProtoState P V) (q : P) (b : ℕ) (v : V) (coord : P) :
    Prop :=
  ∃ pkt ∈ u.sent, pkt.pkt.src = q ∧ pkt.pkt.dest = coord ∧ pkt.pkt.body = .twoB b v

theorem sentTwoB_iff {P V : Type*} {u : ProtoState P V} {q : P} {b : ℕ} {v : V} {coord : P} :
    SentTwoB u q b v coord ↔
      ∃ pkt ∈ u.sent, pkt.pkt.src = q ∧ pkt.pkt.dest = coord ∧ pkt.pkt.body = .twoB b v := Iff.rfl

/-- Some process has emitted `2A(b, v)` in `u.sent`. -/
@[expose] def SentTwoA {P V : Type*} (u : ProtoState P V) (b : ℕ) (v : V) : Prop :=
  ∃ pkt ∈ u.sent, pkt.pkt.body = .twoA b v

/-- Process `q` has emitted `1B(b, vbal, val, proposer, decided)` in `u.sent`. -/
@[expose] def SentOneB {P V : Type*} (u : ProtoState P V) (q : P) (b : ℕ) (r : OneBEntry P V) :
    Prop :=
  ∃ pkt ∈ u.sent, pkt.pkt.src = q ∧ pkt.pkt.body = .oneB b r.vbal r.val r.proposer r.decided

/-- Some process has emitted `Decide(v)` in `u.sent`. -/
@[expose] def SentDecide {P V : Type*} (u : ProtoState P V) (v : V) : Prop :=
  ∃ pkt ∈ u.sent, pkt.pkt.body = .decide v

/-- A value `v` has been genuinely proposed by some process in `u`. -/
@[expose] def IsProposed {P V : Type*} (u : ProtoState P V) (v : V) : Prop :=
  ∃ p, u.proposed p = some v

/-- The set of processes supporting `p`'s fast-ballot proposal `v`: `p` itself together with all
processes `q` that emitted `2B(0, v)` to `p`. -/
@[expose] def FastVoteSet {P V : Type*} [Fintype P] [DecidableEq P] [DecidableEq V]
    (u : ProtoState P V) (p : P) (v : V) : Finset P :=
  insert p (Finset.univ.filter fun q =>
    decide (∃ pkt ∈ u.sent, pkt.pkt.src = q ∧ pkt.pkt.dest = p ∧ pkt.pkt.body = .twoB 0 v))

theorem mem_fastVoteSet_iff {P V : Type*} [Fintype P] [DecidableEq P] [DecidableEq V]
    {u : ProtoState P V} {p q : P} {v : V} :
    q ∈ FastVoteSet u p v ↔
      q = p ∨ ∃ pkt ∈ u.sent, pkt.pkt.src = q ∧ pkt.pkt.dest = p ∧ pkt.pkt.body = .twoB 0 v := by
  simp [FastVoteSet]

/-- Fast-ballot decision witness: `p` has fast-decided `v` (`u.fastDecided p = some v`). -/
@[expose] def FastChosen {P V : Type*} (u : ProtoState P V) (p : P) (v : V) : Prop :=
  u.fastDecided p = some v

theorem fastChosen_iff {P V : Type*} {u : ProtoState P V} {p : P} {v : V} :
    FastChosen u p v ↔ u.fastDecided p = some v := Iff.rfl

/-- Slow-ballot decision witness: at least `n - f` processes have emitted `2B(b, v)` (`b > 0`). -/
@[expose] def SlowChosen {P V : Type*} [Fintype P] [DecidableEq P] [DecidableEq V]
    (f : ℕ) (u : ProtoState P V) (b : ℕ) (v : V) : Prop :=
  0 < b ∧ Fintype.card P - f ≤
    (Finset.univ.filter fun q =>
      decide (∃ pkt ∈ u.sent, pkt.pkt.src = q ∧ pkt.pkt.body = .twoB b v)).card

/-! ### Comprehensive Inductive Safety Invariant (`StateInv`) -/

/-- Inductive safety invariant bundle for the Figure 1 protocol (unified across tasks and
objects). Every field is preserved by every valid `ProtoAct`. -/
structure StateInv {P V : Type*} [Fintype P] [DecidableEq P] [LinearOrder V]
    (isObj : Bool) (ord : P ≃ Fin (Fintype.card P)) (f e : ℕ) (u : ProtoState P V) : Prop where
  /-- Every process satisfies `vbal ≤ bal`. -/
  vbal_le_bal : ∀ p, (u.proc p).vbal ≤ (u.proc p).bal
  /-- Every `initial = some v` agrees with `u.proposed p = some v`. -/
  initial_eq_proposed : ∀ p v, (u.proc p).initial = some v → u.proposed p = some v
  /-- Every `knownVal = some v` is genuinely proposed. -/
  knownVal_proposed : ∀ p v, (u.proc p).knownVal = some v → IsProposed u v
  /-- Every `val = some v` is genuinely proposed. -/
  val_proposed : ∀ p v, (u.proc p).val = some v → IsProposed u v
  /-- Every `decided = some v` is genuinely proposed. -/
  decided_proposed : ∀ p v, (u.proc p).decided = some v → IsProposed u v
  /-- Every decision logged in `u.decisions` has `decided = some v` and is genuinely proposed. -/
  decisions_sound : ∀ p v, (p, v) ∈ u.decisions → IsProposed u v ∧ (u.proc p).decided = some v
  /-- Every `Propose(v)` emitted by `p` has `(u.proc p).initial = some v` (and is proposed). -/
  propose_sound : ∀ p v, SentPropose u p v → (u.proc p).initial = some v
  /-- Every `Wakeup(v)` emitted in `u.sent` is genuinely proposed. -/
  wakeup_proposed : ∀ pkt ∈ u.sent, ∀ v, pkt.pkt.body = .wakeup v → IsProposed u v
  /-- Every `Decide(v)` emitted in `u.sent` is genuinely proposed. -/
  decide_proposed : ∀ v, SentDecide u v → IsProposed u v
  /-- Every `2A(b, v)` in `u.sent` has `0 < b`, owner `b % n = ord src`, `sent2A b = true` at
  `src`, and `IsProposed u v`. -/
  twoA_sound : ∀ pkt ∈ u.sent, ∀ b v, pkt.pkt.body = .twoA b v →
    0 < b ∧ b % Fintype.card P = (ord pkt.pkt.src).1 ∧
      (u.proc pkt.pkt.src).sent2A b = true ∧ IsProposed u v
  /-- Per-ballot uniqueness of `2A`: at most one value `v` is ever proposed in a slow ballot `b`. -/
  twoA_unique : ∀ b v₁ v₂, SentTwoA u b v₁ → SentTwoA u b v₂ → v₁ = v₂
  /-- Recorded `twoBs b v q = true` at `p` implies `q` emitted `2B(b, v)` to `p`. -/
  twoBs_sound : ∀ p b v q, (u.proc p).twoBs b v q = true → SentTwoB u q b v p
  /-- Recorded `oneBs b q = some r` at `p` implies `q` emitted `1B(b, r)`. -/
  oneBs_sound : ∀ p b q r, (u.proc p).oneBs b q = some r → SentOneB u q b r
  /-- Ballot-0 `2B(0, v)` soundness: if `q` emitted `2B(0, v)` to `p`, then `p` emitted
  `Propose(v)`, `q` has `val.isSome`, if `vbal = 0 ∧ decided = none` at `q` then
  `val = some v ∧ proposer = some p`, and `q` satisfies the task (`initial ≤ v`) or object
  (`initial = some v' → v' = v`) value guard. -/
  twoB0_sound : ∀ q v p, SentTwoB u q 0 v p →
    SentPropose u p v ∧ (u.proc q).val.isSome = true ∧
    ((u.proc q).vbal = 0 → (u.proc q).decided = none →
      (u.proc q).val = some v ∧ (u.proc q).proposer = some p) ∧
    (∀ v0, (u.proc q).initial = some v0 → if isObj then v = v0 else v0 ≤ v)
  /-- Slow-ballot `2B(b, v)` (`b > 0`) soundness: `SentTwoA u b v` and `b ≤ (u.proc q).vbal`. -/
  twoB_pos_sound : ∀ q b v coord, 0 < b → SentTwoB u q b v coord →
    SentTwoA u b v ∧ b ≤ (u.proc q).vbal
  /-- Local `vbal > 0` soundness: if `decided = none` and `vbal > 0`, then `val = some v` with
  `SentTwoA u vbal v`. -/
  vbal_pos_sound : ∀ p, (u.proc p).decided = none → 0 < (u.proc p).vbal →
    ∃ v, (u.proc p).val = some v ∧ SentTwoA u (u.proc p).vbal v
  /-- Local `vbal = 0` soundness: if `decided = none`, `vbal = 0`, and `val = some v`, then
  `proposer = some pr` with `SentTwoB u p 0 v pr`. -/
  vbal_zero_sound : ∀ p v, (u.proc p).decided = none → (u.proc p).vbal = 0 →
    (u.proc p).val = some v → ∃ pr, (u.proc p).proposer = some pr ∧ SentTwoB u p 0 v pr
  /-- Fast-decision soundness: if `FastChosen u p v`, then `n - e ≤ (FastVoteSet u p v).card`,
  `initial = some v`, `val.isSome`, `decided = some v`, and any `2B(0, w)` ever sent by `p`
  has `w = v`. -/
  fastChosen_sound : ∀ p v, FastChosen u p v →
    Fintype.card P - e ≤ (FastVoteSet u p v).card ∧
    (u.proc p).initial = some v ∧ (u.proc p).val.isSome = true ∧ (u.proc p).decided = some v ∧
    (∀ w p', SentTwoB u p 0 w p' → w = v)
  /-- `1B(b, r)` soundness: every `1B(b, r)` emitted by `q` has `0 < b ≤ bal q`, `r.vbal < b`,
  respects every `2B(0, v)` / `FastChosen` / `2B(b₀, v)` (`0 < b₀ < b`) emitted by `q`, and
  satisfies validity & origin of `r.decided`, `r.vbal`, `r.val`, `r.proposer`. -/
  oneB_sound : ∀ q b r, SentOneB u q b r →
    0 < b ∧ b ≤ (u.proc q).bal ∧ r.vbal < b ∧
    (∀ w, r.decided = some w → IsProposed u w) ∧
    (∀ w, r.val = some w → IsProposed u w) ∧
    (r.decided = none → 0 < r.vbal → ∃ v, r.val = some v ∧ SentTwoA u r.vbal v) ∧
    (r.decided = none → r.vbal = 0 → ∀ v, r.val = some v →
      ∃ pr, r.proposer = some pr ∧ SentTwoB u q 0 v pr) ∧
    (∀ v p, SentTwoB u q 0 v p →
      r.decided.isSome = true ∨ 0 < r.vbal ∨ (r.vbal = 0 ∧ r.val = some v ∧ r.proposer = some p)) ∧
    (∀ v, FastChosen u q v → r.decided = some v) ∧
    (∀ b₀ v coord, 0 < b₀ → b₀ < b → SentTwoB u q b₀ v coord → b₀ ≤ r.vbal)

/-! ### Initial State Invariants -/

theorem stateInv_init_task {P V : Type*} [Fintype P] [DecidableEq P] [LinearOrder V]
    (ord : P ≃ Fin (Fintype.card P)) (f e : ℕ) (I : P → V) :
    StateInv false ord f e (protoInitTask I) where
  vbal_le_bal _ := Nat.le_refl 0
  initial_eq_proposed _ _ h := h
  knownVal_proposed p _ h := ⟨p, h⟩
  val_proposed _ _ h := by cases h
  decided_proposed _ _ h := by cases h
  decisions_sound _ _ h := by cases h
  propose_sound _ _ h := by obtain ⟨_, hm, _⟩ := h; cases hm
  wakeup_proposed _ hm := by cases hm
  decide_proposed _ h := by obtain ⟨_, hm, _⟩ := h; cases hm
  twoA_sound _ hm := by cases hm
  twoA_unique _ _ _ h := by obtain ⟨_, hm, _⟩ := h; cases hm
  twoBs_sound _ _ _ _ h := by cases h
  oneBs_sound _ _ _ _ h := by cases h
  twoB0_sound _ _ _ h := by obtain ⟨_, hm, _⟩ := h; cases hm
  twoB_pos_sound _ _ _ _ _ h := by obtain ⟨_, hm, _⟩ := h; cases hm
  vbal_pos_sound _ _ h := by cases h
  vbal_zero_sound _ _ _ _ h := by cases h
  fastChosen_sound _ _ h := by cases h
  oneB_sound _ _ _ h := by obtain ⟨_, hm, _⟩ := h; cases hm

theorem stateInv_init_obj {P V : Type*} [Fintype P] [DecidableEq P] [LinearOrder V]
    (ord : P ≃ Fin (Fintype.card P)) (f e : ℕ) :
    StateInv true ord f e (protoInitObj (P := P) (V := V)) where
  vbal_le_bal _ := Nat.le_refl 0
  initial_eq_proposed _ _ h := by cases h
  knownVal_proposed _ _ h := by cases h
  val_proposed _ _ h := by cases h
  decided_proposed _ _ h := by cases h
  decisions_sound _ _ h := by cases h
  propose_sound _ _ h := by obtain ⟨_, hm, _⟩ := h; cases hm
  wakeup_proposed _ hm := by cases hm
  decide_proposed _ h := by obtain ⟨_, hm, _⟩ := h; cases hm
  twoA_sound _ hm := by cases hm
  twoA_unique _ _ _ h := by obtain ⟨_, hm, _⟩ := h; cases hm
  twoBs_sound _ _ _ _ h := by cases h
  oneBs_sound _ _ _ _ h := by cases h
  twoB0_sound _ _ _ h := by obtain ⟨_, hm, _⟩ := h; cases hm
  twoB_pos_sound _ _ _ _ _ h := by obtain ⟨_, hm, _⟩ := h; cases hm
  vbal_pos_sound _ _ h := by cases h
  vbal_zero_sound _ _ _ _ h := by cases h
  fastChosen_sound _ _ h := by cases h
  oneB_sound _ _ _ h := by obtain ⟨_, hm, _⟩ := h; cases hm

/-! ### Helper: `chooseProposal` Validity -/

/-- Every value returned by `chooseProposal` is genuinely proposed under `StateInv`. -/
theorem chooseProposal_proposed {P V : Type*} [Fintype P] [DecidableEq P] [LinearOrder V]
    {isObj : Bool} {ord : P ≃ Fin (Fintype.card P)} {f e : ℕ} {u : ProtoState P V}
    (hinv : StateInv isObj ord f e u)
    {p : P} {b : ℕ} {Q : Finset P} {entry : P → Option (OneBEntry P V)}
    (hentry : ∀ q ∈ Q, ∀ r, entry q = some r → SentOneB u q b r)
    {v : V} (hch : chooseProposal isObj f e Q entry (u.proc p).initial (u.proc p).knownVal =
      some v) : IsProposed u v := by
  have hfb : ∀ w, (if isObj then (u.proc p).initial.or (u.proc p).knownVal
      else (u.proc p).initial) = some w → IsProposed u w := by
    intro w hw
    cases isObj with
    | false => exact ⟨p, hinv.initial_eq_proposed p w hw⟩
    | true =>
      simp only [↓reduceIte] at hw
      cases hi : (u.proc p).initial with
      | some w0 =>
        rw [hi] at hw; simp only [Option.or, Option.some.injEq] at hw
        exact ⟨p, hinv.initial_eq_proposed p w (hw ▸ hi)⟩
      | none =>
        rw [hi] at hw; simp only [Option.or] at hw
        exact hinv.knownVal_proposed p w hw
  by_cases hdec : (decidedValsIn Q entry).Nonempty
  · rw [chooseProposal_of_decided_nonempty _ _ _ _ _ _ _ hdec] at hch
    simp only [Option.some.injEq] at hch
    have hmem : v ∈ decidedValsIn Q entry := hch ▸ Finset.max'_mem _ hdec
    obtain ⟨q, hq, r, hr, hd⟩ := mem_decidedValsIn_iff.mp hmem
    exact (hinv.oneB_sound q b r (hentry q hq r hr)).2.2.2.1 v hd
  · by_cases hb : 0 < maxVBalIn Q entry
    · rw [chooseProposal_of_maxVBal_pos _ _ _ _ _ _ _ hdec hb] at hch
      by_cases hmv : (maxVBalValsIn Q entry (maxVBalIn Q entry)).Nonempty
      · simp only [hmv, ↓reduceDIte, Option.some.injEq] at hch
        have hmem : v ∈ maxVBalValsIn Q entry (maxVBalIn Q entry) := hch ▸ Finset.max'_mem _ hmv
        obtain ⟨q, hq, r, hr, _, hval⟩ := mem_maxVBalValsIn_iff.mp hmem
        exact (hinv.oneB_sound q b r (hentry q hq r hr)).2.2.2.2.1 v hval
      · simp only [hmv, ↓reduceDIte] at hch; exact hfb v hch
    · rw [chooseProposal_of_maxVBal_zero _ _ _ _ _ _ _ hdec hb] at hch
      dsimp only [] at hch
      by_cases hgt : ((fastValsIn Q entry).filter
          fun w => Fintype.card P - f - e < fastVoteCount Q entry w).Nonempty
      · simp only [hgt, ↓reduceDIte, Option.some.injEq] at hch
        have hmem : v ∈ fastValsIn Q entry :=
          (Finset.mem_filter.mp (hch ▸ Finset.max'_mem _ hgt)).1
        obtain ⟨q, hqR, r, hr, hval⟩ := mem_fastValsIn_iff.mp hmem
        exact (hinv.oneB_sound q b r (hentry q (mem_filteredFastSet_iff.mp hqR).1 r hr)).2.2.2.2.1
          v hval
      · simp only [hgt, ↓reduceDIte] at hch
        by_cases heq : ((fastValsIn Q entry).filter
            fun w => fastVoteCount Q entry w = Fintype.card P - f - e).Nonempty
        · simp only [heq, ↓reduceDIte, Option.some.injEq] at hch
          have hmem : v ∈ fastValsIn Q entry :=
            (Finset.mem_filter.mp (hch ▸ Finset.max'_mem _ heq)).1
          obtain ⟨q, hqR, r, hr, hval⟩ := mem_fastValsIn_iff.mp hmem
          exact (hinv.oneB_sound q b r
            (hentry q (mem_filteredFastSet_iff.mp hqR).1 r hr)).2.2.2.2.1 v hval
        · simp only [heq, ↓reduceDIte] at hch; exact hfb v hch

/-! ### Generic Preservation Helper for `applyProtoOut` -/

/-- Membership characterization for `mkTimedPackets`. -/
theorem mem_mkTimedPackets_iff {P M : Type*} {p : P} {t : ℕ}
    {outs : List (P × M)} {pkt : TimedPacket P M} :
    pkt ∈ mkTimedPackets p t outs ↔
      pkt.pkt.src = p ∧ pkt.sendTime = t ∧ (pkt.pkt.dest, pkt.pkt.body) ∈ outs := by
  rw [mkTimedPackets_eq_map, List.mem_map]
  constructor
  · rintro ⟨⟨d, m⟩, hm, rfl⟩; exact ⟨rfl, rfl, hm⟩
  · rintro ⟨hs, ht, hm⟩
    refine ⟨(pkt.pkt.dest, pkt.pkt.body), hm, ?_⟩
    cases pkt with
    | mk inner st => cases inner; simp only at hs ht; subst hs; subst ht; rfl

/-- `FastVoteSet` is monotone under growing the sent packet log. -/
theorem fastVoteSet_mono {P V : Type*} [Fintype P] [DecidableEq P] [DecidableEq V]
    {u u' : ProtoState P V} (hsub : ∀ pkt ∈ u.sent, pkt ∈ u'.sent) (p : P) (v : V) :
    FastVoteSet u p v ⊆ FastVoteSet u' p v := by
  intro q hq
  simp only [FastVoteSet, Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and,
    decide_eq_true_eq] at hq ⊢
  rcases hq with rfl | ⟨pkt, hm, hs, hd, hb⟩
  · exact Or.inl rfl
  · exact Or.inr ⟨pkt, hsub pkt hm, hs, hd, hb⟩

/-- `IsProposed` is monotone under growing the recorded proposal map. -/
theorem isProposed_mono {P V : Type*} {u u' : ProtoState P V}
    (hprop : ∀ q w, u.proposed q = some w → u'.proposed q = some w) {v : V}
    (h : IsProposed u v) : IsProposed u' v := by
  obtain ⟨q, hq⟩ := h; exact ⟨q, hprop q v hq⟩

/-- Generic frame lemma: any transition that preserves the core consensus fields
(`bal`, `vbal`, `initial`, `val`, `proposer`, `decided`, `decisions`, `fastDecided`), grows
`proposed` and `sent` monotonically, only adds harmless packets (`heartbeat`, `oneA`, or valid
`wakeup`), and keeps `knownVal`/`twoBs`/`oneBs` sound preserves `StateInv`. -/
theorem stateInv_of_harmless {P V : Type*} [Fintype P] [DecidableEq P] [LinearOrder V]
    {isObj : Bool} {ord : P ≃ Fin (Fintype.card P)} {f e : ℕ}
    {u u' : ProtoState P V} (hinv : StateInv isObj ord f e u)
    (hbal : ∀ q, (u'.proc q).bal = (u.proc q).bal)
    (hvbal : ∀ q, (u'.proc q).vbal = (u.proc q).vbal)
    (hinit : ∀ q, (u'.proc q).initial = (u.proc q).initial)
    (hval : ∀ q, (u'.proc q).val = (u.proc q).val)
    (hproposer : ∀ q, (u'.proc q).proposer = (u.proc q).proposer)
    (hdec : ∀ q, (u'.proc q).decided = (u.proc q).decided)
    (hsent2A : ∀ q b, (u.proc q).sent2A b = true → (u'.proc q).sent2A b = true)
    (hprop_mono : ∀ q w, u.proposed q = some w → u'.proposed q = some w)
    (hdecisions : u'.decisions = u.decisions)
    (hfast : u'.fastDecided = u.fastDecided)
    (hsent_old : ∀ pkt ∈ u.sent, pkt ∈ u'.sent)
    (hsent_new : ∀ pkt ∈ u'.sent, pkt ∉ u.sent →
      (∃ ts, pkt.pkt.body = .heartbeat ts) ∨ (∃ b, pkt.pkt.body = .oneA b) ∨
      (∃ v, pkt.pkt.body = .wakeup v ∧ IsProposed u' v))
    (hknown : ∀ q w, (u'.proc q).knownVal = some w → IsProposed u' w)
    (htwoBs : ∀ q b w r, (u'.proc q).twoBs b w r = true → SentTwoB u r b w q)
    (honeBs : ∀ q b r ent, (u'.proc q).oneBs b r = some ent → SentOneB u r b ent) :
    StateInv isObj ord f e u' := by
  have hno_other : ∀ pkt ∈ u'.sent,
      (∀ ts, pkt.pkt.body ≠ .heartbeat ts) → (∀ b, pkt.pkt.body ≠ .oneA b) →
      (∀ v, pkt.pkt.body ≠ .wakeup v) → pkt ∈ u.sent := by
    intro pkt hm h1 h2 h3
    by_contra hnot
    rcases hsent_new pkt hm hnot with ⟨ts, heq⟩ | ⟨b, heq⟩ | ⟨v, heq, _⟩
    · exact h1 ts heq
    · exact h2 b heq
    · exact h3 v heq
  refine {
    vbal_le_bal := fun q => by rw [hvbal, hbal]; exact hinv.vbal_le_bal q
    initial_eq_proposed := fun q w h => by
      rw [hinit] at h; exact hprop_mono q w (hinv.initial_eq_proposed q w h)
    knownVal_proposed := hknown
    val_proposed := fun q w h => by
      rw [hval] at h; exact isProposed_mono hprop_mono (hinv.val_proposed q w h)
    decided_proposed := fun q w h => by
      rw [hdec] at h; exact isProposed_mono hprop_mono (hinv.decided_proposed q w h)
    decisions_sound := fun q w h => by
      rw [hdecisions] at h
      have hs := hinv.decisions_sound q w h
      exact ⟨isProposed_mono hprop_mono hs.1, by rw [hdec]; exact hs.2⟩
    propose_sound := fun q w ⟨pkt, hm, h1, h2⟩ => by
      rw [hinit]
      exact hinv.propose_sound q w
        ⟨pkt, hno_other pkt hm (fun _ hc => by rw [h2] at hc; cases hc)
          (fun _ hc => by rw [h2] at hc; cases hc)
          (fun _ hc => by rw [h2] at hc; cases hc), h1, h2⟩
    wakeup_proposed := fun pkt hm w hb => by
      by_cases hold : pkt ∈ u.sent
      · exact isProposed_mono hprop_mono (hinv.wakeup_proposed pkt hold w hb)
      · rcases hsent_new pkt hm hold with ⟨_, hc⟩ | ⟨_, hc⟩ | ⟨v, hc, hvp⟩
        · rw [hb] at hc; cases hc
        · rw [hb] at hc; cases hc
        · rw [hb] at hc; injection hc with hvw; exact hvw ▸ hvp
    decide_proposed := fun w ⟨pkt, hm, hb⟩ =>
      isProposed_mono hprop_mono (hinv.decide_proposed w
        ⟨pkt, hno_other pkt hm (fun _ hc => by rw [hb] at hc; cases hc)
          (fun _ hc => by rw [hb] at hc; cases hc)
          (fun _ hc => by rw [hb] at hc; cases hc), hb⟩)
    twoA_sound := fun pkt hm b w hb => by
      have hs := hinv.twoA_sound pkt
        (hno_other pkt hm (fun _ hc => by rw [hb] at hc; cases hc)
          (fun _ hc => by rw [hb] at hc; cases hc)
          (fun _ hc => by rw [hb] at hc; cases hc)) b w hb
      exact ⟨hs.1, hs.2.1, hsent2A pkt.pkt.src b hs.2.2.1, isProposed_mono hprop_mono hs.2.2.2⟩
    twoA_unique := fun b v₁ v₂ ⟨p1, h1, hb1⟩ ⟨p2, h2, hb2⟩ =>
      hinv.twoA_unique b v₁ v₂
        ⟨p1, hno_other p1 h1 (fun _ hc => by rw [hb1] at hc; cases hc)
          (fun _ hc => by rw [hb1] at hc; cases hc)
          (fun _ hc => by rw [hb1] at hc; cases hc), hb1⟩
        ⟨p2, hno_other p2 h2 (fun _ hc => by rw [hb2] at hc; cases hc)
          (fun _ hc => by rw [hb2] at hc; cases hc)
          (fun _ hc => by rw [hb2] at hc; cases hc), hb2⟩
    twoBs_sound := fun q b w r h => by
      obtain ⟨pkt, hm, a1, a2, a3⟩ := htwoBs q b w r h
      exact ⟨pkt, hsent_old pkt hm, a1, a2, a3⟩
    oneBs_sound := fun q b r ent h => by
      obtain ⟨pkt, hm, a1, a2⟩ := honeBs q b r ent h
      exact ⟨pkt, hsent_old pkt hm, a1, a2⟩
    twoB0_sound := fun q w r ⟨pkt, hm, a1, a2, a3⟩ => by
      have hs := hinv.twoB0_sound q w r
        ⟨pkt, hno_other pkt hm (fun _ hc => by rw [a3] at hc; cases hc)
          (fun _ hc => by rw [a3] at hc; cases hc)
          (fun _ hc => by rw [a3] at hc; cases hc), a1, a2, a3⟩
      refine ⟨by obtain ⟨p0, hm0, b1, b2⟩ := hs.1; exact ⟨p0, hsent_old p0 hm0, b1, b2⟩,
        by rw [hval]; exact hs.2.1,
        fun hv hd => by
          rw [hvbal] at hv; rw [hdec] at hd; rw [hval, hproposer]; exact hs.2.2.1 hv hd,
        fun v0 hi => by rw [hinit] at hi; exact hs.2.2.2 v0 hi⟩
    twoB_pos_sound := fun q b w coord hb ⟨pkt, hm, a1, a2, a3⟩ => by
      have hs := hinv.twoB_pos_sound q b w coord hb
        ⟨pkt, hno_other pkt hm (fun _ hc => by rw [a3] at hc; cases hc)
          (fun _ hc => by rw [a3] at hc; cases hc)
          (fun _ hc => by rw [a3] at hc; cases hc), a1, a2, a3⟩
      exact ⟨by obtain ⟨p0, hm0, h2a⟩ := hs.1; exact ⟨p0, hsent_old p0 hm0, h2a⟩,
        by rw [hvbal]; exact hs.2⟩
    vbal_pos_sound := fun q hd hv => by
      rw [hdec] at hd; rw [hvbal] at hv
      obtain ⟨w, hw, p0, hm0, h2a⟩ := hinv.vbal_pos_sound q hd hv
      exact ⟨w, by rw [hval]; exact hw, p0, hsent_old p0 hm0, by rw [hvbal]; exact h2a⟩
    vbal_zero_sound := fun q w hd hv hval' => by
      rw [hdec] at hd; rw [hvbal] at hv; rw [hval] at hval'
      obtain ⟨pr, hpr, p0, hm0, a1, a2, a3⟩ := hinv.vbal_zero_sound q w hd hv hval'
      exact ⟨pr, by rw [hproposer]; exact hpr, p0, hsent_old p0 hm0, a1, a2, a3⟩
    fastChosen_sound := fun q w h => by
      have h' : FastChosen u q w := by simpa [FastChosen, hfast] using h
      have hs := hinv.fastChosen_sound q w h'
      refine ⟨hs.1.trans (Finset.card_le_card (fastVoteSet_mono hsent_old q w)),
        by rw [hinit]; exact hs.2.1, by rw [hval]; exact hs.2.2.1,
        by rw [hdec]; exact hs.2.2.2.1,
        fun w' p' ⟨p0, hm0, a1, a2, a3⟩ => hs.2.2.2.2 w' p'
          ⟨p0, hno_other p0 hm0 (fun _ hc => by rw [a3] at hc; cases hc)
            (fun _ hc => by rw [a3] at hc; cases hc)
            (fun _ hc => by rw [a3] at hc; cases hc), a1, a2, a3⟩⟩
    oneB_sound := fun q b r ⟨pkt, hm, a1, a2⟩ => by
      have hs := hinv.oneB_sound q b r
        ⟨pkt, hno_other pkt hm (fun _ hc => by rw [a2] at hc; cases hc)
          (fun _ hc => by rw [a2] at hc; cases hc)
          (fun _ hc => by rw [a2] at hc; cases hc), a1, a2⟩
      exact ⟨hs.1, by rw [hbal]; exact hs.2.1, hs.2.2.1,
        fun w hw => isProposed_mono hprop_mono (hs.2.2.2.1 w hw),
        fun w hw => isProposed_mono hprop_mono (hs.2.2.2.2.1 w hw),
        fun hd hv => by
          obtain ⟨w, hw, p0, hm0, h2a⟩ := hs.2.2.2.2.2.1 hd hv
          exact ⟨w, hw, p0, hsent_old p0 hm0, h2a⟩,
        fun hd hv w hval' => by
          obtain ⟨pr, hpr, p0, hm0, b1, b2, b3⟩ := hs.2.2.2.2.2.2.1 hd hv w hval'
          exact ⟨pr, hpr, p0, hsent_old p0 hm0, b1, b2, b3⟩,
        fun w pr ⟨p0, hm0, b1, b2, b3⟩ => hs.2.2.2.2.2.2.2.1 w pr
          ⟨p0, hno_other p0 hm0 (fun _ hc => by rw [b3] at hc; cases hc)
            (fun _ hc => by rw [b3] at hc; cases hc)
            (fun _ hc => by rw [b3] at hc; cases hc), b1, b2, b3⟩,
        fun v hv => hs.2.2.2.2.2.2.2.2.1 v (by simpa [FastChosen, hfast] using hv),
        fun b₀ w coord hb0 hlt ⟨p0, hm0, b1, b2, b3⟩ =>
          hs.2.2.2.2.2.2.2.2.2 b₀ w coord hb0 hlt
            ⟨p0, hno_other p0 hm0 (fun _ hc => by rw [b3] at hc; cases hc)
              (fun _ hc => by rw [b3] at hc; cases hc)
              (fun _ hc => by rw [b3] at hc; cases hc), b1, b2, b3⟩⟩ }

end Papers.arxiv_2505_03627
