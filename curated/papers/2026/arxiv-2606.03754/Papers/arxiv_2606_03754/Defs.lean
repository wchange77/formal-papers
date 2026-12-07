module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antonio J. Fernández-Pinto, Manuel Bravo,
   Gregory Chockler, Alexey Gotsman, "Fast TetraBFT: Optimizing Latency Where It Matters",
   arXiv:2606.03754, https://arxiv.org/abs/2606.03754. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2606_03754.TetraDefs
import Mathlib.Tactic.Simps.Basic

/-!
# Fast TetraBFT Definitions and Execution Model

This module defines the local bounded-memory state (`FastProcState`), protocol events
(`FastEvent`), preconditions, single-step transition relation (`FastStep`), and asynchronous /
partially synchronous timed execution structures (`FastExecution`, `FastPartialSync`) for Fast
TetraBFT (Figures 1–3, §4.1 of `arXiv:2606.03754`), building directly on the quorum helpers,
bounded-memory `TwoLatestVote2` store, Figure 2 safety predicates, and original TetraBFT
definitions in `Papers.arxiv_2606_03754.TetraDefs`.
-/

public section

namespace Papers.arxiv_2606_03754

open Cslib.Distributed.AsyncByzantine (Envelope)

/-! ### Fast TetraBFT state, events, transitions, and executions -/

/-- Local bounded-memory state of a process running Fast TetraBFT (Figures 1–3, §4.1). -/
@[ext]
structure FastProcState (P V : Type*) where
  /-- Underlying TetraBFT local state (active once `startedTetra = true`). -/
  tetra : TetraProcState P V
  /-- Whether the `3Δ` timer has expired and TetraBFT has been started (`started_tetra`). -/
  startedTetra : Bool
  /-- Value currently locked in view `0` (`lock`, cleared to `none` on unlocking). -/
  lock : Option V
  /-- Whether the initial leader has already broadcast `FAST_PROPOSE`. -/
  sentFastPropose : Bool
  /-- Whether `VOTE0` has already been cast in view `0` (`voted` during view `0`). -/
  voted0 : Bool
  /-- Whether the process has already locked and sent `COMMIT` in view `0`. -/
  committed0 : Bool
  /-- Whether `decide` has already fired in view `0`. -/
  decided0 : Bool
  /-- `FAST_PROPOSE` value received from the initial leader in view `0`. -/
  rcvdFastPropose : Option V
  /-- View-0 `VOTE0` value received per sender. -/
  rcvdVote0 : P → Option V
  /-- View-0 `COMMIT` value received per sender. -/
  rcvdCommit : P → Option V
  /-- Bounded-memory retention of the two latest distinct-value `VOTE2`s per sender (§4.1),
  updated from direct `VOTE2` and embedded `SUGGEST` messages. -/
  unlockVote2 : P → TwoLatestVote2 V

namespace FastProcState

/-- Initial Fast TetraBFT local state after `consensus(x)` (Figure 3, lines 444–448). -/
@[expose, simps] def init {P V : Type*} (x : V) : FastProcState P V where
  tetra := TetraProcState.init x
  startedTetra := false
  lock := none
  sentFastPropose := false
  voted0 := false
  committed0 := false
  decided0 := false
  rcvdFastPropose := none
  rcvdVote0 := fun _ ↦ none
  rcvdCommit := fun _ ↦ none
  unlockVote2 := fun _ ↦ TwoLatestVote2.empty V

/-- Receive a view-0 message from `src` (keeping the first view-0 message per type and sender). -/
@[expose] def receiveView0 {P V : Type*} [DecidableEq P]
    (initLeader : P) (st : FastProcState P V) (src : P) (msg : View0Msg V) :
    FastProcState P V :=
  match msg with
  | .fastPropose x =>
    if src = initLeader then
      match st.rcvdFastPropose with
      | none => { st with rcvdFastPropose := some x }
      | some _ => st
    else st
  | .vote0 x =>
    match st.rcvdVote0 src with
    | none => { st with rcvdVote0 := Function.update st.rcvdVote0 src (some x) }
    | some _ => st
  | .commit x =>
    match st.rcvdCommit src with
    | none => { st with rcvdCommit := Function.update st.rcvdCommit src (some x) }
    | some _ => st

/-- Receive a TetraBFT message from `src`, updating both the TetraBFT highest-view store and the
§4.1 bounded-memory `unlockVote2` store. -/
@[expose] def receiveTetra {P V : Type*} [DecidableEq P] [DecidableEq V]
    (st : FastProcState P V) (src : P) (msg : TetraMsg V) : FastProcState P V :=
  let tetra' := st.tetra.receiveMsg src msg
  let unlock' :=
    match msg with
    | .vote2 entry =>
      Function.update st.unlockVote2 src ((st.unlockVote2 src).insert entry)
    | .suggest payload =>
      Function.update st.unlockVote2 src
        (((st.unlockVote2 src).insertOpt payload.v2).insertOpt payload.prevV2)
    | _ => st.unlockVote2
  { st with tetra := tetra', unlockVote2 := unlock' }

/-- Timer expiration transitioning from view `0` into TetraBFT (`init_tetra(val)`, Figure 3, lines
453–457). -/
@[expose, simps] def startTetra {P V : Type*} (st : FastProcState P V) : FastProcState P V :=
  { st with startedTetra := true }

/-- Lock `x` in view `0` (`lock := val := x`, Figure 3, line `line:lock`). -/
@[expose, simps] def lockVal {P V : Type*} (st : FastProcState P V) (x : V) : FastProcState P V :=
  { st with
    tetra := { st.tetra with val := x }
    lock := some x
    committed0 := true }

@[simp] theorem receiveView0_fastPropose {P V : Type*} [DecidableEq P]
    (initLeader : P) (st : FastProcState P V) (src : P) (x : V) :
    st.receiveView0 initLeader src (.fastPropose x) =
      if src = initLeader then
        match st.rcvdFastPropose with
        | none => { st with rcvdFastPropose := some x }
        | some _ => st
      else st := rfl

@[simp] theorem receiveView0_vote0 {P V : Type*} [DecidableEq P]
    (initLeader : P) (st : FastProcState P V) (src : P) (x : V) :
    st.receiveView0 initLeader src (.vote0 x) =
      match st.rcvdVote0 src with
      | none => { st with rcvdVote0 := Function.update st.rcvdVote0 src (some x) }
      | some _ => st := rfl

@[simp] theorem receiveView0_commit {P V : Type*} [DecidableEq P]
    (initLeader : P) (st : FastProcState P V) (src : P) (x : V) :
    st.receiveView0 initLeader src (.commit x) =
      match st.rcvdCommit src with
      | none => { st with rcvdCommit := Function.update st.rcvdCommit src (some x) }
      | some _ => st := rfl

@[simp] theorem receiveView0_sentFastPropose {P V : Type*} [DecidableEq P]
    (initLeader : P) (st : FastProcState P V) (src : P) (m : View0Msg V) :
    (st.receiveView0 initLeader src m).sentFastPropose = st.sentFastPropose := by
  cases m <;> simp only [receiveView0]
  · split_ifs <;> cases st.rcvdFastPropose <;> rfl
  · cases st.rcvdVote0 src <;> rfl
  · cases st.rcvdCommit src <;> rfl

@[simp] theorem receiveView0_tetra {P V : Type*} [DecidableEq P]
    (initLeader : P) (st : FastProcState P V) (src : P) (m : View0Msg V) :
    (st.receiveView0 initLeader src m).tetra = st.tetra := by
  cases m <;> simp only [receiveView0]
  · split_ifs <;> cases st.rcvdFastPropose <;> rfl
  · cases st.rcvdVote0 src <;> rfl
  · cases st.rcvdCommit src <;> rfl

@[simp] theorem receiveView0_startedTetra {P V : Type*} [DecidableEq P]
    (initLeader : P) (st : FastProcState P V) (src : P) (m : View0Msg V) :
    (st.receiveView0 initLeader src m).startedTetra = st.startedTetra := by
  cases m <;> simp only [receiveView0]
  · split_ifs <;> cases st.rcvdFastPropose <;> rfl
  · cases st.rcvdVote0 src <;> rfl
  · cases st.rcvdCommit src <;> rfl

@[simp] theorem receiveView0_lock {P V : Type*} [DecidableEq P]
    (initLeader : P) (st : FastProcState P V) (src : P) (m : View0Msg V) :
    (st.receiveView0 initLeader src m).lock = st.lock := by
  cases m <;> simp only [receiveView0]
  · split_ifs <;> cases st.rcvdFastPropose <;> rfl
  · cases st.rcvdVote0 src <;> rfl
  · cases st.rcvdCommit src <;> rfl

@[simp] theorem receiveView0_voted0 {P V : Type*} [DecidableEq P]
    (initLeader : P) (st : FastProcState P V) (src : P) (m : View0Msg V) :
    (st.receiveView0 initLeader src m).voted0 = st.voted0 := by
  cases m <;> simp only [receiveView0]
  · split_ifs <;> cases st.rcvdFastPropose <;> rfl
  · cases st.rcvdVote0 src <;> rfl
  · cases st.rcvdCommit src <;> rfl

@[simp] theorem receiveView0_committed0 {P V : Type*} [DecidableEq P]
    (initLeader : P) (st : FastProcState P V) (src : P) (m : View0Msg V) :
    (st.receiveView0 initLeader src m).committed0 = st.committed0 := by
  cases m <;> simp only [receiveView0]
  · split_ifs <;> cases st.rcvdFastPropose <;> rfl
  · cases st.rcvdVote0 src <;> rfl
  · cases st.rcvdCommit src <;> rfl

@[simp] theorem receiveView0_decided0 {P V : Type*} [DecidableEq P]
    (initLeader : P) (st : FastProcState P V) (src : P) (m : View0Msg V) :
    (st.receiveView0 initLeader src m).decided0 = st.decided0 := by
  cases m <;> simp only [receiveView0]
  · split_ifs <;> cases st.rcvdFastPropose <;> rfl
  · cases st.rcvdVote0 src <;> rfl
  · cases st.rcvdCommit src <;> rfl

@[simp] theorem receiveView0_unlockVote2 {P V : Type*} [DecidableEq P]
    (initLeader : P) (st : FastProcState P V) (src : P) (m : View0Msg V) :
    (st.receiveView0 initLeader src m).unlockVote2 = st.unlockVote2 := by
  cases m <;> simp only [receiveView0]
  · split_ifs <;> cases st.rcvdFastPropose <;> rfl
  · cases st.rcvdVote0 src <;> rfl
  · cases st.rcvdCommit src <;> rfl

@[simp] theorem receiveTetra_startedTetra {P V : Type*} [DecidableEq P] [DecidableEq V]
    (st : FastProcState P V) (src : P) (m : TetraMsg V) :
    (st.receiveTetra src m).startedTetra = st.startedTetra := rfl

@[simp] theorem receiveTetra_lock {P V : Type*} [DecidableEq P] [DecidableEq V]
    (st : FastProcState P V) (src : P) (m : TetraMsg V) :
    (st.receiveTetra src m).lock = st.lock := rfl

@[simp] theorem receiveTetra_tetra {P V : Type*} [DecidableEq P] [DecidableEq V]
    (st : FastProcState P V) (src : P) (m : TetraMsg V) :
    (st.receiveTetra src m).tetra = st.tetra.receiveMsg src m := rfl

@[simp] theorem receiveTetra_voted0 {P V : Type*} [DecidableEq P] [DecidableEq V]
    (st : FastProcState P V) (src : P) (m : TetraMsg V) :
    (st.receiveTetra src m).voted0 = st.voted0 := rfl

@[simp] theorem receiveTetra_rcvdFastPropose {P V : Type*} [DecidableEq P] [DecidableEq V]
    (st : FastProcState P V) (src : P) (m : TetraMsg V) :
    (st.receiveTetra src m).rcvdFastPropose = st.rcvdFastPropose := rfl

@[simp] theorem receiveTetra_rcvdVote0 {P V : Type*} [DecidableEq P] [DecidableEq V]
    (st : FastProcState P V) (src : P) (m : TetraMsg V) :
    (st.receiveTetra src m).rcvdVote0 = st.rcvdVote0 := rfl

@[simp] theorem receiveTetra_rcvdCommit {P V : Type*} [DecidableEq P] [DecidableEq V]
    (st : FastProcState P V) (src : P) (m : TetraMsg V) :
    (st.receiveTetra src m).rcvdCommit = st.rcvdCommit := rfl

@[simp] theorem receiveTetra_sentFastPropose {P V : Type*} [DecidableEq P] [DecidableEq V]
    (st : FastProcState P V) (src : P) (m : TetraMsg V) :
    (st.receiveTetra src m).sentFastPropose = st.sentFastPropose := rfl

@[simp] theorem receiveTetra_committed0 {P V : Type*} [DecidableEq P] [DecidableEq V]
    (st : FastProcState P V) (src : P) (m : TetraMsg V) :
    (st.receiveTetra src m).committed0 = st.committed0 := rfl

@[simp] theorem receiveTetra_decided0 {P V : Type*} [DecidableEq P] [DecidableEq V]
    (st : FastProcState P V) (src : P) (m : TetraMsg V) :
    (st.receiveTetra src m).decided0 = st.decided0 := rfl

@[simp] theorem receiveTetra_unlockVote2_vote2 {P V : Type*} [DecidableEq P] [DecidableEq V]
    (st : FastProcState P V) (src : P) (entry : VoteEntry V) :
    (st.receiveTetra src (.vote2 entry)).unlockVote2 =
      Function.update st.unlockVote2 src ((st.unlockVote2 src).insert entry) := rfl

@[simp] theorem receiveTetra_unlockVote2_suggest {P V : Type*} [DecidableEq P] [DecidableEq V]
    (st : FastProcState P V) (src : P) (payload : SuggestPayload V) :
    (st.receiveTetra src (.suggest payload)).unlockVote2 =
      Function.update st.unlockVote2 src
        (((st.unlockVote2 src).insertOpt payload.v2).insertOpt payload.prevV2) := rfl

@[simp] theorem receiveTetra_unlockVote2_proof {P V : Type*} [DecidableEq P] [DecidableEq V]
    (st : FastProcState P V) (src : P) (payload : ProofPayload V) :
    (st.receiveTetra src (.proof payload)).unlockVote2 = st.unlockVote2 := rfl

@[simp] theorem receiveTetra_unlockVote2_propose {P V : Type*} [DecidableEq P] [DecidableEq V]
    (st : FastProcState P V) (src : P) (entry : VoteEntry V) :
    (st.receiveTetra src (.propose entry)).unlockVote2 = st.unlockVote2 := rfl

@[simp] theorem receiveTetra_unlockVote2_vote1 {P V : Type*} [DecidableEq P] [DecidableEq V]
    (st : FastProcState P V) (src : P) (entry : VoteEntry V) :
    (st.receiveTetra src (.vote1 entry)).unlockVote2 = st.unlockVote2 := rfl

@[simp] theorem receiveTetra_unlockVote2_vote3 {P V : Type*} [DecidableEq P] [DecidableEq V]
    (st : FastProcState P V) (src : P) (entry : VoteEntry V) :
    (st.receiveTetra src (.vote3 entry)).unlockVote2 = st.unlockVote2 := rfl

@[simp] theorem receiveTetra_unlockVote2_vote4 {P V : Type*} [DecidableEq P] [DecidableEq V]
    (st : FastProcState P V) (src : P) (entry : VoteEntry V) :
    (st.receiveTetra src (.vote4 entry)).unlockVote2 = st.unlockVote2 := rfl

end FastProcState

/-- Events of an execution of Fast TetraBFT. -/
inductive FastEvent (P V : Type*) where
  /-- Initial leader broadcasts `FAST_PROPOSE(val)` at the start of view `0` (Figure 3, line
  `line:send-fast-propose`). -/
  | sendFastPropose (p : P)
  /-- Delivery of a view-0 message. -/
  | deliverView0 (env : Envelope P (View0Msg V))
  /-- Process `p` accepts `FAST_PROPOSE(x)` and broadcasts `VOTE0(x)` (Figure 3, line
  `line:vote`). -/
  | vote0 (p : P) (x : V)
  /-- Process `p` locks `x` and broadcasts `COMMIT(x)` upon `n - f` `VOTE0(x)`s (Figure 3, lines
  `line:lock`–`line:vote-end`). -/
  | lockCommit (p : P) (x : V)
  /-- Process `p` decides `x` in view `0` upon `n - f` `COMMIT(x)`s (Figure 3, line
  `line:early-decide`). -/
  | decideView0 (p : P) (x : V)
  /-- The `3Δ` timer expires at `p`, setting `started_tetra := true` and calling
  `init_tetra(val)` (Figure 3, lines `line:timeout`–`line:init-tetra`). -/
  | timeout (p : P)
  /-- Process `p` unlocks (`lock := ⊥`) upon receiving `f + 1` `VOTE2`s for values `≠ lock`
  (Figure 1, lines `line:witness`–`line:unlock2`). -/
  | unlock (p : P)
  /-- TetraBFT event (active only when `started_tetra = true`, Figure 1 red header). -/
  | tetra (ev : TetraEvent P V)
  deriving @[expose] DecidableEq

/-- Precondition for `sendFastPropose p` (Figure 3, line `line:send-fast-propose`). -/
@[expose] def FastSendProposePre {P V : Type*} (initLeader : P) (p : P)
    (st : FastProcState P V) : Prop :=
  p = initLeader ∧ st.startedTetra = false ∧ st.sentFastPropose = false

/-- Precondition for `vote0 p x` (Figure 3, line `line:pre-vote`). -/
@[expose] def FastVote0Pre {P V : Type*} (valid : V → Prop) (st : FastProcState P V) (x : V) :
    Prop :=
  st.startedTetra = false ∧ st.voted0 = false ∧ valid x ∧ st.rcvdFastPropose = some x

/-- Precondition for `lockCommit p x` (Figure 3, lines `line:receive-vote`–`line:pre-lock`). -/
@[expose] def FastLockCommitPre {P V : Type*} [Fintype P]
    (f : ℕ) (st : FastProcState P V) (x : V) : Prop :=
  st.startedTetra = false ∧ st.committed0 = false ∧
    ∃ Q : Finset P, quorumSize P f ≤ Q.card ∧ ∀ s ∈ Q, st.rcvdVote0 s = some x

/-- Precondition for `decideView0 p x` (Figure 3, line `line:receive-final-vote`). -/
@[expose] def FastDecideView0Pre {P V : Type*} [Fintype P]
    (f : ℕ) (st : FastProcState P V) (x : V) : Prop :=
  st.decided0 = false ∧
    ∃ Q : Finset P, quorumSize P f ≤ Q.card ∧ ∀ s ∈ Q, st.rcvdCommit s = some x

/-- Precondition for `unlock p` (Figure 1, lines `line:witness`–`line:pre-unlock`). -/
@[expose] def FastUnlockPre {P V : Type*} (f : ℕ) (st : FastProcState P V) : Prop :=
  st.startedTetra = true ∧
    ∃ l, st.lock = some l ∧
      ∃ S : Finset P, f + 1 ≤ S.card ∧ ∀ s ∈ S, (st.unlockVote2 s).HasValNe l

/-- Precondition for leader `p` to propose `x` in Fast TetraBFT (Figure 1 + red lock check). -/
@[expose] def FastProposePre {P V : Type*} [Fintype P]
    (valid : V → Prop) (leader : ℕ → P) (f : ℕ) (p : P) (st : FastProcState P V) (x : V) : Prop :=
  st.startedTetra = true ∧ (∀ l, st.lock = some l → l = x) ∧
    TetraProposePre valid leader f p st.tetra x

/-- Precondition for follower `p` to send `VOTE1(view, x)` in Fast TetraBFT (Figure 1 + red lock
check). -/
@[expose] def FastVote1Pre {P V : Type*} [Fintype P]
    (valid : V → Prop) (leader : ℕ → P) (f : ℕ) (st : FastProcState P V) (x : V) : Prop :=
  st.startedTetra = true ∧ (∀ l, st.lock = some l → l = x) ∧
    TetraVote1Pre valid leader f st.tetra x

/-- Outgoing view-0 message envelopes emitted by a `FastEvent`. -/
@[expose] def FastSentView0At {P V : Type*}
    (procs : P → FastProcState P V) (ev : FastEvent P V)
    (env : Envelope P (View0Msg V)) : Prop :=
  match ev with
  | .sendFastPropose p => env.src = p ∧ env.body = .fastPropose (procs p).tetra.val
  | .vote0 p x => env.src = p ∧ env.body = .vote0 x
  | .lockCommit p x => env.src = p ∧ env.body = .commit x
  | _ => False

theorem FastSentView0At_sendFastPropose {P V : Type*}
    (procs : P → FastProcState P V) (p : P) (env : Envelope P (View0Msg V)) :
    FastSentView0At procs (.sendFastPropose p) env ↔
      env.src = p ∧ env.body = .fastPropose (procs p).tetra.val := Iff.rfl

theorem FastSentView0At_vote0 {P V : Type*}
    (procs : P → FastProcState P V) (p : P) (x : V) (env : Envelope P (View0Msg V)) :
    FastSentView0At procs (.vote0 p x) env ↔ env.src = p ∧ env.body = .vote0 x := Iff.rfl

theorem FastSentView0At_lockCommit {P V : Type*}
    (procs : P → FastProcState P V) (p : P) (x : V) (env : Envelope P (View0Msg V)) :
    FastSentView0At procs (.lockCommit p x) env ↔ env.src = p ∧ env.body = .commit x := Iff.rfl

@[simp] theorem FastSentView0At_deliverView0 {P V : Type*}
    (procs : P → FastProcState P V) (e env : Envelope P (View0Msg V)) :
    FastSentView0At procs (.deliverView0 e) env ↔ False := Iff.rfl

@[simp] theorem FastSentView0At_decideView0 {P V : Type*}
    (procs : P → FastProcState P V) (p : P) (x : V) (env : Envelope P (View0Msg V)) :
    FastSentView0At procs (.decideView0 p x) env ↔ False := Iff.rfl

@[simp] theorem FastSentView0At_timeout {P V : Type*}
    (procs : P → FastProcState P V) (p : P) (env : Envelope P (View0Msg V)) :
    FastSentView0At procs (.timeout p) env ↔ False := Iff.rfl

@[simp] theorem FastSentView0At_unlock {P V : Type*}
    (procs : P → FastProcState P V) (p : P) (env : Envelope P (View0Msg V)) :
    FastSentView0At procs (.unlock p) env ↔ False := Iff.rfl

@[simp] theorem FastSentView0At_tetra {P V : Type*}
    (procs : P → FastProcState P V) (tev : TetraEvent P V) (env : Envelope P (View0Msg V)) :
    FastSentView0At procs (.tetra tev) env ↔ False := Iff.rfl

/-- Outgoing TetraBFT message envelopes emitted by a `FastEvent`. -/
@[expose] def FastSentTetraAt {P V : Type*}
    (leader : ℕ → P) (procs : P → FastProcState P V) (ev : FastEvent P V)
    (env : Envelope P (TetraMsg V)) : Prop :=
  match ev with
  | .tetra tev => TetraSentAt leader (fun p ↦ (procs p).tetra) tev env
  | _ => False

@[simp] theorem FastSentTetraAt_tetra {P V : Type*}
    (leader : ℕ → P) (procs : P → FastProcState P V) (tev : TetraEvent P V)
    (env : Envelope P (TetraMsg V)) :
    FastSentTetraAt leader procs (.tetra tev) env ↔
      TetraSentAt leader (fun p ↦ (procs p).tetra) tev env := Iff.rfl

@[simp] theorem FastSentTetraAt_sendFastPropose {P V : Type*}
    (leader : ℕ → P) (procs : P → FastProcState P V) (p : P) (env : Envelope P (TetraMsg V)) :
    FastSentTetraAt leader procs (.sendFastPropose p) env ↔ False := Iff.rfl

@[simp] theorem FastSentTetraAt_deliverView0 {P V : Type*}
    (leader : ℕ → P) (procs : P → FastProcState P V) (e : Envelope P (View0Msg V))
    (env : Envelope P (TetraMsg V)) :
    FastSentTetraAt leader procs (.deliverView0 e) env ↔ False := Iff.rfl

@[simp] theorem FastSentTetraAt_vote0 {P V : Type*}
    (leader : ℕ → P) (procs : P → FastProcState P V) (p : P) (x : V)
    (env : Envelope P (TetraMsg V)) :
    FastSentTetraAt leader procs (.vote0 p x) env ↔ False := Iff.rfl

@[simp] theorem FastSentTetraAt_lockCommit {P V : Type*}
    (leader : ℕ → P) (procs : P → FastProcState P V) (p : P) (x : V)
    (env : Envelope P (TetraMsg V)) :
    FastSentTetraAt leader procs (.lockCommit p x) env ↔ False := Iff.rfl

@[simp] theorem FastSentTetraAt_decideView0 {P V : Type*}
    (leader : ℕ → P) (procs : P → FastProcState P V) (p : P) (x : V)
    (env : Envelope P (TetraMsg V)) :
    FastSentTetraAt leader procs (.decideView0 p x) env ↔ False := Iff.rfl

@[simp] theorem FastSentTetraAt_timeout {P V : Type*}
    (leader : ℕ → P) (procs : P → FastProcState P V) (p : P) (env : Envelope P (TetraMsg V)) :
    FastSentTetraAt leader procs (.timeout p) env ↔ False := Iff.rfl

@[simp] theorem FastSentTetraAt_unlock {P V : Type*}
    (leader : ℕ → P) (procs : P → FastProcState P V) (p : P) (env : Envelope P (TetraMsg V)) :
    FastSentTetraAt leader procs (.unlock p) env ↔ False := Iff.rfl

/-- Single-step state transition relation of Fast TetraBFT (Figures 1–3). -/
@[expose] def FastStep {P V : Type*} [Fintype P] [DecidableEq P] [DecidableEq V]
    (valid : V → Prop) (initLeader : P) (leader : ℕ → P) (f : ℕ) (F : Finset P)
    (s : P → FastProcState P V) (ev : FastEvent P V) (s' : P → FastProcState P V) : Prop :=
  match ev with
  | .sendFastPropose p =>
    p ∉ F ∧ FastSendProposePre initLeader p (s p) ∧
      s' = Function.update s p { s p with sentFastPropose := true }
  | .deliverView0 env =>
    env.dest ∉ F ∧
      s' = Function.update s env.dest ((s env.dest).receiveView0 initLeader env.src env.body)
  | .vote0 p x =>
    p ∉ F ∧ FastVote0Pre valid (s p) x ∧
      s' = Function.update s p { s p with voted0 := true }
  | .lockCommit p x =>
    p ∉ F ∧ FastLockCommitPre f (s p) x ∧
      s' = Function.update s p ((s p).lockVal x)
  | .decideView0 p x =>
    p ∉ F ∧ FastDecideView0Pre f (s p) x ∧
      s' = Function.update s p { s p with decided0 := true }
  | .timeout p =>
    p ∉ F ∧ (s p).startedTetra = false ∧
      s' = Function.update s p ((s p).startTetra)
  | .unlock p =>
    p ∉ F ∧ FastUnlockPre f (s p) ∧
      s' = Function.update s p { s p with lock := none }
  | .tetra tev =>
    match tev with
    | .newView p v =>
      p ∉ F ∧ (s p).startedTetra = true ∧ 1 ≤ v ∧ (s p).tetra.view < v ∧
        s' = Function.update s p { s p with tetra := (s p).tetra.enterView v }
    | .deliver env =>
      env.dest ∉ F ∧ (s env.dest).startedTetra = true ∧
        s' = Function.update s env.dest ((s env.dest).receiveTetra env.src env.body)
    | .propose p x =>
      p ∉ F ∧ FastProposePre valid leader f p (s p) x ∧
        s' = Function.update s p { s p with tetra := { (s p).tetra with proposed := true } }
    | .vote1 p x =>
      p ∉ F ∧ FastVote1Pre valid leader f (s p) x ∧
        s' = Function.update s p { s p with tetra := (s p).tetra.castVote1 x }
    | .vote2 p x =>
      p ∉ F ∧ (s p).startedTetra = true ∧ TetraVote2Pre f (s p).tetra x ∧
        s' = Function.update s p { s p with tetra := (s p).tetra.castVote2 x }
    | .vote3 p x =>
      p ∉ F ∧ (s p).startedTetra = true ∧ TetraVote3Pre f (s p).tetra x ∧
        s' = Function.update s p { s p with tetra := (s p).tetra.castVote3 x }
    | .vote4 p x =>
      p ∉ F ∧ (s p).startedTetra = true ∧ TetraVote4Pre f (s p).tetra x ∧
        s' = Function.update s p { s p with tetra := (s p).tetra.castVote4 x }
    | .decide p x =>
      p ∉ F ∧ (s p).startedTetra = true ∧ TetraDecidePre f (s p).tetra x ∧
        s' = Function.update s p { s p with tetra := { (s p).tetra with decidedInView := true } }
    | .stutter =>
      s' = s

theorem FastStep_sendFastPropose {P V : Type*} [Fintype P] [DecidableEq P] [DecidableEq V]
    {valid : V → Prop} {initLeader : P} {leader : ℕ → P} {f : ℕ} {F : Finset P}
    {s s' : P → FastProcState P V} {p : P} :
    FastStep valid initLeader leader f F s (.sendFastPropose p) s' ↔
      p ∉ F ∧ FastSendProposePre initLeader p (s p) ∧
        s' = Function.update s p { s p with sentFastPropose := true } := Iff.rfl

theorem FastStep_deliverView0 {P V : Type*} [Fintype P] [DecidableEq P] [DecidableEq V]
    {valid : V → Prop} {initLeader : P} {leader : ℕ → P} {f : ℕ} {F : Finset P}
    {s s' : P → FastProcState P V} {env : Envelope P (View0Msg V)} :
    FastStep valid initLeader leader f F s (.deliverView0 env) s' ↔
      env.dest ∉ F ∧
        s' = Function.update s env.dest ((s env.dest).receiveView0 initLeader env.src env.body) :=
  Iff.rfl

theorem FastStep_vote0 {P V : Type*} [Fintype P] [DecidableEq P] [DecidableEq V]
    {valid : V → Prop} {initLeader : P} {leader : ℕ → P} {f : ℕ} {F : Finset P}
    {s s' : P → FastProcState P V} {p : P} {x : V} :
    FastStep valid initLeader leader f F s (.vote0 p x) s' ↔
      p ∉ F ∧ FastVote0Pre valid (s p) x ∧
        s' = Function.update s p { s p with voted0 := true } := Iff.rfl

theorem FastStep_lockCommit {P V : Type*} [Fintype P] [DecidableEq P] [DecidableEq V]
    {valid : V → Prop} {initLeader : P} {leader : ℕ → P} {f : ℕ} {F : Finset P}
    {s s' : P → FastProcState P V} {p : P} {x : V} :
    FastStep valid initLeader leader f F s (.lockCommit p x) s' ↔
      p ∉ F ∧ FastLockCommitPre f (s p) x ∧
        s' = Function.update s p ((s p).lockVal x) := Iff.rfl

theorem FastStep_decideView0 {P V : Type*} [Fintype P] [DecidableEq P] [DecidableEq V]
    {valid : V → Prop} {initLeader : P} {leader : ℕ → P} {f : ℕ} {F : Finset P}
    {s s' : P → FastProcState P V} {p : P} {x : V} :
    FastStep valid initLeader leader f F s (.decideView0 p x) s' ↔
      p ∉ F ∧ FastDecideView0Pre f (s p) x ∧
        s' = Function.update s p { s p with decided0 := true } := Iff.rfl

theorem FastStep_timeout {P V : Type*} [Fintype P] [DecidableEq P] [DecidableEq V]
    {valid : V → Prop} {initLeader : P} {leader : ℕ → P} {f : ℕ} {F : Finset P}
    {s s' : P → FastProcState P V} {p : P} :
    FastStep valid initLeader leader f F s (.timeout p) s' ↔
      p ∉ F ∧ (s p).startedTetra = false ∧
        s' = Function.update s p ((s p).startTetra) := Iff.rfl

theorem FastStep_tetra_newView {P V : Type*} [Fintype P] [DecidableEq P] [DecidableEq V]
    {valid : V → Prop} {initLeader : P} {leader : ℕ → P} {f : ℕ} {F : Finset P}
    {s s' : P → FastProcState P V} {p : P} {v : ℕ} :
    FastStep valid initLeader leader f F s (.tetra (.newView p v)) s' ↔
      p ∉ F ∧ (s p).startedTetra = true ∧ 1 ≤ v ∧ (s p).tetra.view < v ∧
        s' = Function.update s p { s p with tetra := (s p).tetra.enterView v } := Iff.rfl

theorem FastStep_tetra_deliver {P V : Type*} [Fintype P] [DecidableEq P] [DecidableEq V]
    {valid : V → Prop} {initLeader : P} {leader : ℕ → P} {f : ℕ} {F : Finset P}
    {s s' : P → FastProcState P V} {env : Envelope P (TetraMsg V)} :
    FastStep valid initLeader leader f F s (.tetra (.deliver env)) s' ↔
      env.dest ∉ F ∧ (s env.dest).startedTetra = true ∧
        s' = Function.update s env.dest ((s env.dest).receiveTetra env.src env.body) := Iff.rfl

theorem FastStep_tetra_propose {P V : Type*} [Fintype P] [DecidableEq P] [DecidableEq V]
    {valid : V → Prop} {initLeader : P} {leader : ℕ → P} {f : ℕ} {F : Finset P}
    {s s' : P → FastProcState P V} {p : P} {x : V} :
    FastStep valid initLeader leader f F s (.tetra (.propose p x)) s' ↔
      p ∉ F ∧ FastProposePre valid leader f p (s p) x ∧
        s' = Function.update s p { s p with tetra := { (s p).tetra with proposed := true } } :=
  Iff.rfl

theorem FastStep_tetra_vote1 {P V : Type*} [Fintype P] [DecidableEq P] [DecidableEq V]
    {valid : V → Prop} {initLeader : P} {leader : ℕ → P} {f : ℕ} {F : Finset P}
    {s s' : P → FastProcState P V} {p : P} {x : V} :
    FastStep valid initLeader leader f F s (.tetra (.vote1 p x)) s' ↔
      p ∉ F ∧ FastVote1Pre valid leader f (s p) x ∧
        s' = Function.update s p { s p with tetra := (s p).tetra.castVote1 x } := Iff.rfl

theorem FastStep_tetra_vote2 {P V : Type*} [Fintype P] [DecidableEq P] [DecidableEq V]
    {valid : V → Prop} {initLeader : P} {leader : ℕ → P} {f : ℕ} {F : Finset P}
    {s s' : P → FastProcState P V} {p : P} {x : V} :
    FastStep valid initLeader leader f F s (.tetra (.vote2 p x)) s' ↔
      p ∉ F ∧ (s p).startedTetra = true ∧ TetraVote2Pre f (s p).tetra x ∧
        s' = Function.update s p { s p with tetra := (s p).tetra.castVote2 x } := Iff.rfl

theorem FastStep_tetra_vote3 {P V : Type*} [Fintype P] [DecidableEq P] [DecidableEq V]
    {valid : V → Prop} {initLeader : P} {leader : ℕ → P} {f : ℕ} {F : Finset P}
    {s s' : P → FastProcState P V} {p : P} {x : V} :
    FastStep valid initLeader leader f F s (.tetra (.vote3 p x)) s' ↔
      p ∉ F ∧ (s p).startedTetra = true ∧ TetraVote3Pre f (s p).tetra x ∧
        s' = Function.update s p { s p with tetra := (s p).tetra.castVote3 x } := Iff.rfl

theorem FastStep_tetra_vote4 {P V : Type*} [Fintype P] [DecidableEq P] [DecidableEq V]
    {valid : V → Prop} {initLeader : P} {leader : ℕ → P} {f : ℕ} {F : Finset P}
    {s s' : P → FastProcState P V} {p : P} {x : V} :
    FastStep valid initLeader leader f F s (.tetra (.vote4 p x)) s' ↔
      p ∉ F ∧ (s p).startedTetra = true ∧ TetraVote4Pre f (s p).tetra x ∧
        s' = Function.update s p { s p with tetra := (s p).tetra.castVote4 x } := Iff.rfl

theorem FastStep_tetra_decide {P V : Type*} [Fintype P] [DecidableEq P] [DecidableEq V]
    {valid : V → Prop} {initLeader : P} {leader : ℕ → P} {f : ℕ} {F : Finset P}
    {s s' : P → FastProcState P V} {p : P} {x : V} :
    FastStep valid initLeader leader f F s (.tetra (.decide p x)) s' ↔
      p ∉ F ∧ (s p).startedTetra = true ∧ TetraDecidePre f (s p).tetra x ∧
        s' = Function.update s p { s p with tetra := { (s p).tetra with decidedInView := true } } :=
  Iff.rfl

theorem FastStep_tetra_stutter {P V : Type*} [Fintype P] [DecidableEq P] [DecidableEq V]
    {valid : V → Prop} {initLeader : P} {leader : ℕ → P} {f : ℕ} {F : Finset P}
    {s s' : P → FastProcState P V} :
    FastStep valid initLeader leader f F s (.tetra .stutter) s' ↔ s' = s := Iff.rfl

/-- An asynchronous timed execution of Fast TetraBFT (Figures 1–3). -/
structure FastExecution {P V : Type*} [Fintype P] [DecidableEq P] [DecidableEq V]
    (valid : V → Prop) (initLeader : P) (leader : ℕ → P)
    (f : ℕ) (F : Finset P) (initVal : P → V) where
  /-- Local state of every process before step `k`. -/
  states : ℕ → P → FastProcState P V
  /-- Protocol event executed at step `k`. -/
  events : ℕ → FastEvent P V
  /-- Real-time timestamp of event `k`. -/
  times : ℕ → ℝ
  /-- Every correct process starts initialized with its input proposal. -/
  init_eq : ∀ p ∉ F, states 0 p = FastProcState.init (initVal p)
  /-- Timestamps are monotonically non-decreasing. -/
  times_mono : Monotone times
  /-- Every step follows `FastStep`. -/
  step_valid : ∀ k, FastStep valid initLeader leader f F (states k) (events k) (states (k + 1))
  /-- Authenticated point-to-point channels for view-0 messages (§2). -/
  auth_view0 : ∀ k env, events k = .deliverView0 env → env.src ∉ F →
    ∃ j < k, FastSentView0At (states j) (events j) env
  /-- Authenticated point-to-point channels for TetraBFT messages (§2). -/
  auth_tetra : ∀ k env, events k = .tetra (.deliver env) → env.src ∉ F →
    ∃ j < k, FastSentTetraAt leader (states j) (events j) env
  /-- Zero-delay local reaction for view-0 `VOTE0`. -/
  prompt_vote0 : ∀ k p x, p ∉ F → FastVote0Pre valid (states (k + 1) p) x →
    ∃ k' > k, times k' = times k ∧
      (events k' = .vote0 p x ∨ (states k' p).startedTetra = true)
  /-- Zero-delay local reaction for view-0 locking and `COMMIT`. -/
  prompt_lockCommit : ∀ k p x, p ∉ F → FastLockCommitPre f (states (k + 1) p) x →
    ∃ k' > k, times k' = times k ∧
      (events k' = .lockCommit p x ∨ (states k' p).startedTetra = true)
  /-- Zero-delay local reaction for view-0 `decide`. -/
  prompt_decideView0 : ∀ k p x, p ∉ F → FastDecideView0Pre f (states (k + 1) p) x →
    ∃ k' > k, times k' = times k ∧ events k' = .decideView0 p x
  /-- Zero-delay local reaction for unlocking (`lock := ⊥`). -/
  prompt_unlock : ∀ k p, p ∉ F → FastUnlockPre f (states (k + 1) p) →
    ∃ k' > k, times k' = times k ∧
      (events k' = .unlock p ∨ (states k' p).lock = none)
  /-- Zero-delay local reaction for TetraBFT leader proposals. -/
  prompt_propose : ∀ k p x, p ∉ F → FastProposePre valid leader f p (states (k + 1) p) x →
    ∃ k' > k, times k' = times k ∧
      ((∃ y, events k' = .tetra (.propose p y)) ∨
        (states k' p).tetra.view ≠ (states (k + 1) p).tetra.view)
  /-- Zero-delay local reaction for TetraBFT `VOTE1`. -/
  prompt_vote1 : ∀ k p x, p ∉ F → FastVote1Pre valid leader f (states (k + 1) p) x →
    ∃ k' > k, times k' = times k ∧
      ((∃ y, events k' = .tetra (.vote1 p y)) ∨
        (states k' p).tetra.view ≠ (states (k + 1) p).tetra.view)
  /-- Zero-delay local reaction for TetraBFT `VOTE2`. -/
  prompt_vote2 : ∀ k p x, p ∉ F → (states (k + 1) p).startedTetra = true →
    TetraVote2Pre f (states (k + 1) p).tetra x →
    ∃ k' > k, times k' = times k ∧
      (events k' = .tetra (.vote2 p x) ∨
        (states k' p).tetra.view ≠ (states (k + 1) p).tetra.view)
  /-- Zero-delay local reaction for TetraBFT `VOTE3`. -/
  prompt_vote3 : ∀ k p x, p ∉ F → (states (k + 1) p).startedTetra = true →
    TetraVote3Pre f (states (k + 1) p).tetra x →
    ∃ k' > k, times k' = times k ∧
      (events k' = .tetra (.vote3 p x) ∨
        (states k' p).tetra.view ≠ (states (k + 1) p).tetra.view)
  /-- Zero-delay local reaction for TetraBFT `VOTE4`. -/
  prompt_vote4 : ∀ k p x, p ∉ F → (states (k + 1) p).startedTetra = true →
    TetraVote4Pre f (states (k + 1) p).tetra x →
    ∃ k' > k, times k' = times k ∧
      (events k' = .tetra (.vote4 p x) ∨
        (states k' p).tetra.view ≠ (states (k + 1) p).tetra.view)
  /-- Zero-delay local reaction for TetraBFT `decide`. -/
  prompt_decide : ∀ k p x, p ∉ F → (states (k + 1) p).startedTetra = true →
    TetraDecidePre f (states (k + 1) p).tetra x →
    ∃ k' > k, times k' = times k ∧
      (events k' = .tetra (.decide p x) ∨
        (states k' p).tetra.view ≠ (states (k + 1) p).tetra.view)

/-- Process `p` locks value `x` in view `0` in a `FastExecution`. -/
@[expose] def FastExecution.Locked {P V : Type*} [Fintype P] [DecidableEq P] [DecidableEq V]
    {valid : V → Prop} {initLeader : P} {leader : ℕ → P}
    {f : ℕ} {F : Finset P} {initVal : P → V}
    (E : FastExecution valid initLeader leader f F initVal) (p : P) (x : V) : Prop :=
  ∃ k, E.events k = .lockCommit p x

/-- Process `p` unlocks value `x` at step `k` in a `FastExecution`. -/
@[expose] def FastExecution.UnlockedAt {P V : Type*} [Fintype P] [DecidableEq P] [DecidableEq V]
    {valid : V → Prop} {initLeader : P} {leader : ℕ → P}
    {f : ℕ} {F : Finset P} {initVal : P → V}
    (E : FastExecution valid initLeader leader f F initVal) (p : P) (x : V) (k : ℕ) : Prop :=
  E.events k = .unlock p ∧ (E.states k p).lock = some x

/-- Process `p` decides `x` in view `0` in a `FastExecution`. -/
@[expose] def FastExecution.DecidedView0 {P V : Type*} [Fintype P] [DecidableEq P] [DecidableEq V]
    {valid : V → Prop} {initLeader : P} {leader : ℕ → P}
    {f : ℕ} {F : Finset P} {initVal : P → V}
    (E : FastExecution valid initLeader leader f F initVal) (p : P) (x : V) : Prop :=
  ∃ k, E.events k = .decideView0 p x

/-- Process `p` decides `x` in TetraBFT view `v` (`v > 0`) in a `FastExecution`. -/
@[expose] def FastExecution.DecidedHigherView {P V : Type*}
    [Fintype P] [DecidableEq P] [DecidableEq V]
    {valid : V → Prop} {initLeader : P} {leader : ℕ → P}
    {f : ℕ} {F : Finset P} {initVal : P → V}
    (E : FastExecution valid initLeader leader f F initVal) (p : P) (v : ℕ) (x : V) : Prop :=
  ∃ k, E.events k = .tetra (.decide p x) ∧ (E.states k p).tetra.view = v

/-- Process `p` decides `x` in view `v` (`v = 0` or `v > 0`) in a `FastExecution`. -/
@[expose] def FastExecution.DecidedInView {P V : Type*} [Fintype P] [DecidableEq P] [DecidableEq V]
    {valid : V → Prop} {initLeader : P} {leader : ℕ → P}
    {f : ℕ} {F : Finset P} {initVal : P → V}
    (E : FastExecution valid initLeader leader f F initVal) (p : P) (v : ℕ) (x : V) : Prop :=
  if v = 0 then E.DecidedView0 p x else E.DecidedHigherView p v x

/-- Process `p` decides `x` (in view `0` or in a higher view) in a `FastExecution`. -/
@[expose] def FastExecution.Decided {P V : Type*} [Fintype P] [DecidableEq P] [DecidableEq V]
    {valid : V → Prop} {initLeader : P} {leader : ℕ → P}
    {f : ℕ} {F : Finset P} {initVal : P → V}
    (E : FastExecution valid initLeader leader f F initVal) (p : P) (x : V) : Prop :=
  E.DecidedView0 p x ∨ ∃ v, E.DecidedHigherView p v x

/-- Partial synchrony, `3Δ` timer, and view-synchronizer guarantees for Fast TetraBFT (§2–§4). -/
structure FastPartialSync {P V : Type*} [Fintype P] [DecidableEq P] [DecidableEq V]
    {valid : V → Prop} {initLeader : P} {leader : ℕ → P}
    {f : ℕ} {F : Finset P} {initVal : P → V}
    (E : FastExecution valid initLeader leader f F initVal) where
  /-- Global Stabilization Time (`GST`). -/
  gst : ℝ
  /-- Post-GST message delay bound (`δ > 0`). -/
  δ : ℝ
  /-- Known upper bound on `δ` (`δ < Δ`, §2). -/
  Δ : ℝ
  /-- Positivity of the delay duration `δ`. -/
  delta_pos : 0 < δ
  /-- Known upper bound `δ < Δ` (§2). -/
  delta_lt_Delta : δ < Δ
  /-- Synchronized view threshold `𝒱 ≥ 1` entered after `GST` (§3). -/
  syncView : ℕ
  /-- `syncView` is a TetraBFT view (`≥ 1`). -/
  sync_view_pos : 1 ≤ syncView
  /-- Every correct process eventually times out and calls `init_tetra` (§4, Theorem 1). -/
  eventually_timeout : ∀ p ∉ F, ∃ k, E.events k = .timeout p
  /-- Post-GST timely delivery for view-0 messages (§2). -/
  timely_view0 : ∀ k env, gst ≤ E.times k → env.src ∉ F → env.dest ∉ F →
    FastSentView0At (E.states k) (E.events k) env →
    ∃ k' > k, E.events k' = .deliverView0 env ∧ E.times k' ≤ E.times k + δ
  /-- Post-GST timely delivery for TetraBFT messages once the recipient has started TetraBFT
  (§2, §4). -/
  timely_tetra : ∀ k env, gst ≤ E.times k → env.src ∉ F → env.dest ∉ F →
    (E.states k env.dest).startedTetra = true →
    FastSentTetraAt leader (E.states k) (E.events k) env →
    ∃ k' > k, E.events k' = .tetra (.deliver env) ∧ E.times k' ≤ E.times k + δ
  /-- View synchronizer (§3): for every view `v ≥ syncView`, there is a time `t₀ ≥ GST` by which
  all correct processes have entered `v` (at or after `GST`), and none enters a higher view until
  strictly after `t₀ + 6 * δ`. -/
  view_sync : ∀ v, syncView ≤ v → ∃ t₀, gst ≤ t₀ ∧
    (∀ p ∉ F, ∃ k, E.events k = .tetra (.newView p v) ∧ gst ≤ E.times k ∧ E.times k ≤ t₀) ∧
    (∀ p ∉ F, ∀ k v', E.events k = .tetra (.newView p v') → v < v' → t₀ + 6 * δ < E.times k)

end Papers.arxiv_2606_03754
