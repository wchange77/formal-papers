module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Yu Cheng Chan, Vassos Hadzilacos,
   Xing Hu, Sam Toueg, "An Impossibility Result on Strong Linearizability in Message-Passing
   Systems", arXiv:2108.01651, https://arxiv.org/abs/2108.01651. Original paper copyright (c)
   2021 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Cslib.Foundations.Semantics.LTS.OmegaExecution
public import CslibFrontier.Computability.Distributed.ConcurrentObjects.Linearizability.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Multiset.Filter
public import Mathlib.Data.Set.Card
import CslibFrontier.Computability.Distributed.ConcurrentObjects.Linearizability.CallIndex
import CslibFrontier.Computability.Distributed.ConcurrentObjects.Linearizability.Locality
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Asynchronous Message-Passing Implementations, Linearizability, and Strong Linearizability

Core formalization of Section 2 of Chan, Hadzilacos, Hu, and Toueg,
*"On Strong Linearizability and Write Strong Linearizability in Message-Passing"*
(`arXiv:2108.01651`), built directly on `Cslib.LTS`, `Cslib.ωSequence`, and
`Cslib.Distributed.ConcurrentObjects`.

## Main definitions

* `Papers.arxiv_2108_01651.Msg`, `Papers.arxiv_2108_01651.ImplConfig`,
  `Papers.arxiv_2108_01651.ImplAction`, `Papers.arxiv_2108_01651.Impl`:
  deterministic asynchronous FLP message-passing object implementations with null receives
  (`m = none`), reliable communication (`Reliable`), crash faults (`Correct`, `AtMostOneCrash`),
  and induced concurrent object histories (`Impl.objHistory`).
* `Papers.arxiv_2108_01651.Impl.IsOneResilientLockFree`:
  Definition `OneResilient` (1-resilient lock-freedom).
* `Papers.arxiv_2108_01651.Impl.IsLinearizationFn`,
  `Papers.arxiv_2108_01651.Impl.IsLinearizableImpl`,
  `Papers.arxiv_2108_01651.Impl.IsStrongLinearizationFn`,
  `Papers.arxiv_2108_01651.Impl.IsStronglyLinearizable`:
  Definitions `def-T`, `L-T`, `def:SL`, and `L-ToS`.
* `Papers.arxiv_2108_01651.ToSOp`, `Papers.arxiv_2108_01651.ToSResp`,
  `Papers.arxiv_2108_01651.tosSpec`, `Papers.arxiv_2108_01651.tosCanInvoke`:
  Test-or-Set (ToS) sequential specification and access policy.
* `Papers.arxiv_2108_01651.RegOp`, `Papers.arxiv_2108_01651.RegResp`,
  `Papers.arxiv_2108_01651.regSpec`, `Papers.arxiv_2108_01651.writeSubhistory`,
  `Papers.arxiv_2108_01651.Impl.IsWriteStrongLinearizationFn`,
  `Papers.arxiv_2108_01651.Impl.IsWriteStronglyLinearizable`:
  Definitions `def-Reg`, `def:WSL`, and `L-Reag`.
-/

public section

namespace Papers.arxiv_2108_01651

open Cslib Cslib.Distributed.ConcurrentObjects

/-! ### Asynchronous FLP message-passing object implementations -/

/-- A message in the asynchronous network buffer, addressed to destination process `dest`. -/
@[ext]
structure Msg (P M : Type*) where
  /-- Recipient process. -/
  dest : P
  /-- Message payload. -/
  body : M
  deriving @[expose] DecidableEq

/-- Local transition output of a process in a message-passing object implementation. -/
@[ext]
structure StepOut (P M S Resp : Type*) where
  /-- Updated local state of the stepping process. -/
  nextState : S
  /-- Finite multiset of messages sent onto the network. -/
  outgoing : Multiset (Msg P M)
  /-- Optional response completing the process's active operation. -/
  resp : Option Resp

/-- Local configuration of a single process in an object implementation. -/
@[ext]
structure ImplProcState (S Op : Type*) where
  /-- Internal implementation state. -/
  state : S
  /-- Currently pending operation (`none` if the process is idle). -/
  pending : Option Op
  /-- Sequence of operations invoked by this process so far. -/
  invoked : List Op
  /-- Number of operations completed by this process so far. -/
  completed : ℕ

/-- Global configuration of an asynchronous message-passing object implementation. -/
@[ext]
structure ImplConfig (P M S Op : Type*) where
  /-- Unordered multiset of messages sent but not yet received. -/
  msgs : Multiset (Msg P M)
  /-- Per-process local configuration. -/
  proc : P → ImplProcState S Op

/-- Transition label of an asynchronous message-passing object implementation. -/
inductive ImplAction (P M Op : Type*) where
  /-- Idle process `proc` invokes operation `op`. -/
  | invoke (proc : P) (op : Op)
  /-- Process `proc` takes a step attempting to receive `msg` (`none` models `m = ⊥`). -/
  | step (proc : P) (msg : Option M)
  deriving @[expose] DecidableEq

namespace ImplAction

variable {P M Op : Type*}

/-- The process taking the action. -/
@[expose]
def proc : ImplAction P M Op → P
  | .invoke p _ => p
  | .step p _ => p

@[simp]
theorem proc_invoke (p : P) (op : Op) : (ImplAction.invoke p op : ImplAction P M Op).proc = p :=
  rfl

@[simp]
theorem proc_step (p : P) (m? : Option M) : (ImplAction.step p m? : ImplAction P M Op).proc = p :=
  rfl

end ImplAction

/-- Access policy specifying when an idle process `p`, having previously invoked `past`, is
permitted to invoke operation `op`. -/
abbrev CanInvoke (P Op : Type*) : Type _ :=
  P → List Op → Op → Prop

/-- Deterministic asynchronous FLP message-passing implementation of an object with operation type
`Op` and response type `Resp` over processes `P`, message payloads `M`, and local states `S`. -/
structure Impl (P M S Op Resp : Type*) where
  /-- Initial local state of each process. -/
  init : P → S
  /-- Transition executed when idle process `p` in local state `s` invokes `op`. -/
  onInvoke : P → S → Op → StepOut P M S Resp
  /-- Transition executed when process `p` in local state `s` receives `m?` (`none` for `⊥`). -/
  onStep : P → S → Option M → StepOut P M S Resp

/-- Single-object concurrent history over processes `P`, operations `Op`, and responses `Resp`,
instantiating `Cslib.Distributed.ConcurrentObjects.History` at `Obj := Unit`. -/
abbrev SingleObjHist (P Op Resp : Type*) : Type _ :=
  History P (fun _ : Unit => Op) (fun _ : Unit => Resp)

/-- Single-object sequential specification over processes `P`, operations `Op`, and responses
`Resp`, instantiating `Cslib.Distributed.ConcurrentObjects.SeqSpec` at `Obj := Unit`. -/
abbrev SingleObjSpec (P Op Resp : Type*) : Type _ :=
  SeqSpec P (fun _ : Unit => Op) (fun _ : Unit => Resp) ()

namespace Impl

variable {P M S Op Resp : Type*}

/-- Initial global configuration of `I`: empty message buffer and all processes idle at `I.init`. -/
@[expose]
def initConfig (I : Impl P M S Op Resp) : ImplConfig P M S Op where
  msgs := 0
  proc p := ⟨I.init p, none, [], 0⟩

/-- Total number of completed operations across all processes in configuration `c`. -/
@[expose]
def totalCompleted [Fintype P] (c : ImplConfig P M S Op) : ℕ :=
  ∑ p : P, (c.proc p).completed

/-- Global configuration reached when idle process `p` invokes `op` from configuration `c`. -/
@[expose]
def doInvoke [DecidableEq P] (I : Impl P M S Op Resp) (p : P) (op : Op)
    (c : ImplConfig P M S Op) : ImplConfig P M S Op :=
  let ps := c.proc p
  let out := I.onInvoke p ps.state op
  let ps' : ImplProcState S Op :=
    match out.resp with
    | some _ => ⟨out.nextState, none, ps.invoked ++ [op], ps.completed + 1⟩
    | none => ⟨out.nextState, some op, ps.invoked ++ [op], ps.completed⟩
  { msgs := c.msgs + out.outgoing
    proc := Function.update c.proc p ps' }

/-- Global configuration reached when process `p` takes a message-passing step receiving `m?`
(`none` = `⊥`) from configuration `c`. -/
@[expose]
def doStep [DecidableEq P] [DecidableEq M] (I : Impl P M S Op Resp) (p : P) (m? : Option M)
    (c : ImplConfig P M S Op) : ImplConfig P M S Op :=
  let ps := c.proc p
  let out := I.onStep p ps.state m?
  let msgs' :=
    match m? with
    | some m => c.msgs.erase ⟨p, m⟩ + out.outgoing
    | none => c.msgs + out.outgoing
  let ps' : ImplProcState S Op :=
    match ps.pending, out.resp with
    | some _, some _ => ⟨out.nextState, none, ps.invoked, ps.completed + 1⟩
    | pend, _ => ⟨out.nextState, pend, ps.invoked, ps.completed⟩
  { msgs := msgs'
    proc := Function.update c.proc p ps' }

/-- Apply a single `ImplAction` deterministically to a configuration. -/
@[expose]
def applyAction [DecidableEq P] [DecidableEq M] (I : Impl P M S Op Resp)
    (a : ImplAction P M Op) (c : ImplConfig P M S Op) : ImplConfig P M S Op :=
  match a with
  | .invoke p op => I.doInvoke p op c
  | .step p m? => I.doStep p m? c

/-- Labelled transition system of implementation `I` under access policy `canInvoke`. -/
@[expose]
def lts [DecidableEq P] [DecidableEq M] (I : Impl P M S Op Resp)
    (canInvoke : CanInvoke P Op) : LTS (ImplConfig P M S Op) (ImplAction P M Op) where
  Tr c a c' :=
    match a with
    | .invoke p op =>
      (c.proc p).pending = none ∧ canInvoke p (c.proc p).invoked op ∧ c' = I.doInvoke p op c
    | .step p m? =>
      (∀ m, m? = some m → ⟨p, m⟩ ∈ c.msgs) ∧ c' = I.doStep p m? c

/-- Reachability from `I.initConfig` under `I.lts canInvoke`. -/
@[expose]
def Reachable [DecidableEq P] [DecidableEq M] (I : Impl P M S Op Resp)
    (canInvoke : CanInvoke P Op) (c : ImplConfig P M S Op) : Prop :=
  (I.lts canInvoke).CanReach I.initConfig c

/-- Validity of a finite step history `xs` starting from `I.initConfig`. -/
@[expose]
def ValidHist [DecidableEq P] [DecidableEq M] (I : Impl P M S Op Resp)
    (canInvoke : CanInvoke P Op) (xs : List (ImplAction P M Op)) : Prop :=
  ∃ c, (I.lts canInvoke).MTr I.initConfig xs c

/-- High-level invocation/response events emitted by a single action `a` at configuration `c`. -/
@[expose]
def stepEvents (I : Impl P M S Op Resp) (c : ImplConfig P M S Op)
    (a : ImplAction P M Op) : SingleObjHist P Op Resp :=
  match a with
  | .invoke p op =>
    match (I.onInvoke p (c.proc p).state op).resp with
    | some r => [.inv p () op, .resp p () r]
    | none => [.inv p () op]
  | .step p m? =>
    match (c.proc p).pending, (I.onStep p (c.proc p).state m?).resp with
    | some _, some r => [.resp p () r]
    | _, _ => []

/-- High-level concurrent object history induced by applying `xs` starting from `c`. -/
@[expose]
def objHistoryFrom [DecidableEq P] [DecidableEq M] (I : Impl P M S Op Resp) :
    ImplConfig P M S Op → List (ImplAction P M Op) → SingleObjHist P Op Resp
  | _, [] => []
  | c, a :: xs => I.stepEvents c a ++ I.objHistoryFrom (I.applyAction a c) xs

/-- High-level concurrent object history induced by a finite step history `xs` from
`I.initConfig`. -/
@[expose]
def objHistory [DecidableEq P] [DecidableEq M] (I : Impl P M S Op Resp)
    (xs : List (ImplAction P M Op)) : SingleObjHist P Op Resp :=
  I.objHistoryFrom I.initConfig xs

/-! #### Semantic projection lemmas for `Impl` transitions and histories -/

@[simp]
theorem initConfig_msgs (I : Impl P M S Op Resp) : I.initConfig.msgs = 0 :=
  rfl

@[simp]
theorem initConfig_proc (I : Impl P M S Op Resp) (p : P) :
    I.initConfig.proc p = ⟨I.init p, none, [], 0⟩ :=
  rfl

@[simp]
theorem doInvoke_msgs [DecidableEq P] (I : Impl P M S Op Resp) (p : P) (op : Op)
    (c : ImplConfig P M S Op) :
    (I.doInvoke p op c).msgs = c.msgs + (I.onInvoke p (c.proc p).state op).outgoing :=
  rfl

theorem doInvoke_proc_self [DecidableEq P] (I : Impl P M S Op Resp) (p : P) (op : Op)
    (c : ImplConfig P M S Op) :
    (I.doInvoke p op c).proc p =
      match (I.onInvoke p (c.proc p).state op).resp with
      | some _ => ⟨(I.onInvoke p (c.proc p).state op).nextState, none,
          (c.proc p).invoked ++ [op], (c.proc p).completed + 1⟩
      | none => ⟨(I.onInvoke p (c.proc p).state op).nextState, some op,
          (c.proc p).invoked ++ [op], (c.proc p).completed⟩ := by
  simp [doInvoke]

@[simp]
theorem doInvoke_proc_ne [DecidableEq P] (I : Impl P M S Op Resp) {p q : P} (h : q ≠ p)
    (op : Op) (c : ImplConfig P M S Op) :
    (I.doInvoke p op c).proc q = c.proc q := by
  simp [doInvoke, Function.update_of_ne h]

@[simp]
theorem doStep_msgs_none [DecidableEq P] [DecidableEq M] (I : Impl P M S Op Resp) (p : P)
    (c : ImplConfig P M S Op) :
    (I.doStep p none c).msgs = c.msgs + (I.onStep p (c.proc p).state none).outgoing :=
  rfl

@[simp]
theorem doStep_msgs_some [DecidableEq P] [DecidableEq M] (I : Impl P M S Op Resp) (p : P) (m : M)
    (c : ImplConfig P M S Op) :
    (I.doStep p (some m) c).msgs =
      c.msgs.erase ⟨p, m⟩ + (I.onStep p (c.proc p).state (some m)).outgoing :=
  rfl

theorem doStep_proc_self [DecidableEq P] [DecidableEq M] (I : Impl P M S Op Resp) (p : P)
    (m? : Option M) (c : ImplConfig P M S Op) :
    (I.doStep p m? c).proc p =
      match (c.proc p).pending, (I.onStep p (c.proc p).state m?).resp with
      | some _, some _ => ⟨(I.onStep p (c.proc p).state m?).nextState, none,
          (c.proc p).invoked, (c.proc p).completed + 1⟩
      | pend, _ => ⟨(I.onStep p (c.proc p).state m?).nextState, pend,
          (c.proc p).invoked, (c.proc p).completed⟩ := by
  simp [doStep]

@[simp]
theorem doStep_proc_ne [DecidableEq P] [DecidableEq M] (I : Impl P M S Op Resp) {p q : P}
    (h : q ≠ p) (m? : Option M) (c : ImplConfig P M S Op) :
    (I.doStep p m? c).proc q = c.proc q := by
  simp [doStep, Function.update_of_ne h]

@[simp]
theorem applyAction_invoke [DecidableEq P] [DecidableEq M] (I : Impl P M S Op Resp) (p : P)
    (op : Op) (c : ImplConfig P M S Op) :
    I.applyAction (.invoke p op) c = I.doInvoke p op c :=
  rfl

@[simp]
theorem applyAction_step [DecidableEq P] [DecidableEq M] (I : Impl P M S Op Resp) (p : P)
    (m? : Option M) (c : ImplConfig P M S Op) :
    I.applyAction (.step p m?) c = I.doStep p m? c :=
  rfl

theorem stepEvents_invoke (I : Impl P M S Op Resp) (c : ImplConfig P M S Op) (p : P) (op : Op) :
    I.stepEvents c (.invoke p op) =
      match (I.onInvoke p (c.proc p).state op).resp with
      | some r => [.inv p () op, .resp p () r]
      | none => [.inv p () op] :=
  rfl

theorem stepEvents_step (I : Impl P M S Op Resp) (c : ImplConfig P M S Op) (p : P)
    (m? : Option M) :
    I.stepEvents c (.step p m?) =
      match (c.proc p).pending, (I.onStep p (c.proc p).state m?).resp with
      | some _, some r => [.resp p () r]
      | _, _ => [] :=
  rfl

@[simp]
theorem objHistoryFrom_nil [DecidableEq P] [DecidableEq M] (I : Impl P M S Op Resp)
    (c : ImplConfig P M S Op) :
    I.objHistoryFrom c [] = [] :=
  rfl

@[simp]
theorem objHistoryFrom_cons [DecidableEq P] [DecidableEq M] (I : Impl P M S Op Resp)
    (c : ImplConfig P M S Op) (a : ImplAction P M Op) (xs : List (ImplAction P M Op)) :
    I.objHistoryFrom c (a :: xs) = I.stepEvents c a ++ I.objHistoryFrom (I.applyAction a c) xs :=
  rfl

@[simp]
theorem objHistory_nil [DecidableEq P] [DecidableEq M] (I : Impl P M S Op Resp) :
    I.objHistory [] = [] :=
  rfl

/-- Total completed count equals the sum of per-process completed counts. -/
theorem totalCompleted_eq_sum [Fintype P] (c : ImplConfig P M S Op) :
    totalCompleted c = ∑ p : P, (c.proc p).completed :=
  rfl

/-- Transition determinism for `I.lts`. -/
theorem tr_det [DecidableEq P] [DecidableEq M] {I : Impl P M S Op Resp}
    {canInvoke : CanInvoke P Op} {c c₁ c₂ : ImplConfig P M S Op} {a : ImplAction P M Op}
    (h₁ : (I.lts canInvoke).Tr c a c₁) (h₂ : (I.lts canInvoke).Tr c a c₂) : c₁ = c₂ := by
  cases a with
  | invoke p op => exact h₁.2.2.trans h₂.2.2.symm
  | step p m? => exact h₁.2.trans h₂.2.symm

/-- Every `I.lts` transition computes `I.applyAction a c`. -/
theorem tr_eq_applyAction [DecidableEq P] [DecidableEq M] {I : Impl P M S Op Resp}
    {canInvoke : CanInvoke P Op} {c c' : ImplConfig P M S Op} {a : ImplAction P M Op}
    (h : (I.lts canInvoke).Tr c a c') : c' = I.applyAction a c := by
  cases a with
  | invoke _ _ => exact h.2.2
  | step _ _ => exact h.2

/-- Multistep determinism for `I.lts`. -/
theorem mTr_det [DecidableEq P] [DecidableEq M] {I : Impl P M S Op Resp}
    {canInvoke : CanInvoke P Op} {c c₁ c₂ : ImplConfig P M S Op}
    {xs : List (ImplAction P M Op)}
    (h₁ : (I.lts canInvoke).MTr c xs c₁) (h₂ : (I.lts canInvoke).MTr c xs c₂) : c₁ = c₂ := by
  induction h₁ generalizing c₂ with
  | refl => cases h₂; rfl
  | stepL htr _ ih =>
    cases h₂ with
    | stepL htr' hmtr' =>
      obtain rfl := tr_det htr htr'
      exact ih hmtr'

/-- `objHistoryFrom` distributes over list concatenation along valid transitions. -/
theorem objHistoryFrom_append [DecidableEq P] [DecidableEq M] {I : Impl P M S Op Resp}
    {canInvoke : CanInvoke P Op} {c c₁ c₂ : ImplConfig P M S Op}
    {xs ys : List (ImplAction P M Op)}
    (h₁ : (I.lts canInvoke).MTr c xs c₁) (h₂ : (I.lts canInvoke).MTr c₁ ys c₂) :
    I.objHistoryFrom c (xs ++ ys) = I.objHistoryFrom c xs ++ I.objHistoryFrom c₁ ys := by
  induction h₁ with
  | refl => rfl
  | stepL htr hmtr ih =>
    obtain rfl := tr_eq_applyAction htr
    simp only [List.cons_append, objHistoryFrom, List.append_assoc, ih h₂]

/-- `objHistory` distributes over concatenation along valid executions from `I.initConfig`. -/
theorem objHistory_append [DecidableEq P] [DecidableEq M] {I : Impl P M S Op Resp}
    {canInvoke : CanInvoke P Op} {c₁ c₂ : ImplConfig P M S Op}
    {xs ys : List (ImplAction P M Op)}
    (h₁ : (I.lts canInvoke).MTr I.initConfig xs c₁) (h₂ : (I.lts canInvoke).MTr c₁ ys c₂) :
    I.objHistory (xs ++ ys) = I.objHistory xs ++ I.objHistoryFrom c₁ ys :=
  objHistoryFrom_append h₁ h₂

/-- Appending a single valid action appends its `stepEvents` to `I.objHistory`. -/
theorem objHistory_append_singleton [DecidableEq P] [DecidableEq M] {I : Impl P M S Op Resp}
    {canInvoke : CanInvoke P Op} {c₁ c₂ : ImplConfig P M S Op}
    {xs : List (ImplAction P M Op)} {a : ImplAction P M Op}
    (h₁ : (I.lts canInvoke).MTr I.initConfig xs c₁) (htr : (I.lts canInvoke).Tr c₁ a c₂) :
    I.objHistory (xs ++ [a]) = I.objHistory xs ++ I.stepEvents c₁ a := by
  rw [objHistory_append h₁ (LTS.MTr.single _ htr), objHistoryFrom_cons, objHistoryFrom_nil,
    List.append_nil]

/-- Prefix closure of `ValidHist`. -/
theorem validHist_of_prefix [DecidableEq P] [DecidableEq M] {I : Impl P M S Op Resp}
    {canInvoke : CanInvoke P Op} {xs ys : List (ImplAction P M Op)}
    (hpre : xs <+: ys) (hy : I.ValidHist canInvoke ys) : I.ValidHist canInvoke xs := by
  obtain ⟨zs, rfl⟩ := hpre
  obtain ⟨c, hmtr⟩ := hy
  obtain ⟨c₁, h₁, _⟩ := (LTS.MTr.append_iff (I.lts canInvoke)).mp hmtr
  exact ⟨c₁, h₁⟩

/-- Per-process completed counts never decrease across a single transition. -/
theorem tr_completed_le [DecidableEq P] [DecidableEq M] {I : Impl P M S Op Resp}
    {canInvoke : CanInvoke P Op} {c c' : ImplConfig P M S Op} {a : ImplAction P M Op}
    (htr : (I.lts canInvoke).Tr c a c') (q : P) :
    (c.proc q).completed ≤ (c'.proc q).completed := by
  cases a with
  | invoke p op =>
    obtain ⟨_, _, rfl⟩ := htr
    dsimp only [doInvoke]
    by_cases hqp : q = p
    · subst hqp
      simp only [Function.update_self]
      cases (I.onInvoke q (c.proc q).state op).resp <;> simp
    · simp [Function.update_of_ne hqp]
  | step p m? =>
    obtain ⟨_, rfl⟩ := htr
    dsimp only [doStep]
    by_cases hqp : q = p
    · subst hqp
      simp only [Function.update_self]
      cases (c.proc q).pending <;> cases (I.onStep q (c.proc q).state m?).resp <;> simp
    · simp [Function.update_of_ne hqp]

/-- `totalCompleted` never decreases across a single transition. -/
theorem tr_totalCompleted_le [Fintype P] [DecidableEq P] [DecidableEq M]
    {I : Impl P M S Op Resp} {canInvoke : CanInvoke P Op}
    {c c' : ImplConfig P M S Op} {a : ImplAction P M Op}
    (htr : (I.lts canInvoke).Tr c a c') : totalCompleted c ≤ totalCompleted c' :=
  Finset.sum_le_sum fun q _ => tr_completed_le htr q

/-- `totalCompleted` never decreases across a finite sequence of transitions. -/
theorem mTr_totalCompleted_le [Fintype P] [DecidableEq P] [DecidableEq M]
    {I : Impl P M S Op Resp} {canInvoke : CanInvoke P Op}
    {c c' : ImplConfig P M S Op} {xs : List (ImplAction P M Op)}
    (hmtr : (I.lts canInvoke).MTr c xs c') : totalCompleted c ≤ totalCompleted c' := by
  induction hmtr with
  | refl => exact le_rfl
  | stepL htr _ ih => exact (tr_totalCompleted_le htr).trans ih

/-- Every `stepEvents` emitted by action `a` belongs to process `a.proc`. -/
theorem stepEvents_proc [DecidableEq P] (I : Impl P M S Op Resp) (c : ImplConfig P M S Op)
    (a : ImplAction P M Op) {q : P} (hq : q ≠ a.proc) :
    History.procSubhistory (I.stepEvents c a) q = [] := by
  cases a with
  | invoke p op =>
    simp only [ImplAction.proc_invoke] at hq
    dsimp only [stepEvents]
    cases (I.onInvoke p (c.proc p).state op).resp <;>
      simp [History.procSubhistory_cons, Ne.symm hq]
  | step p m? =>
    simp only [ImplAction.proc_step] at hq
    dsimp only [stepEvents]
    cases (c.proc p).pending <;> cases (I.onStep p (c.proc p).state m?).resp <;>
      simp [History.procSubhistory_cons, Ne.symm hq]

/-- Per-process structural invariant relating `objHistory` to `pending` and `completed`:
for every reachable state `c` reached by `xs` from `I.initConfig`, the process subhistory
`H | q` is a list of `(c.proc q).completed` completed calls optionally followed by one pending
invocation matching `(c.proc q).pending`. -/
theorem objHistory_proc_decomp [DecidableEq P] [DecidableEq M] {I : Impl P M S Op Resp}
    {canInvoke : CanInvoke P Op} {xs : List (ImplAction P M Op)} {c : ImplConfig P M S Op}
    (hmtr : (I.lts canInvoke).MTr I.initConfig xs c) (q : P) :
    match (c.proc q).pending with
    | none =>
      ∃ calls : List (OpCall P (fun _ : Unit => Op) (fun _ : Unit => Resp)),
        History.procSubhistory (I.objHistory xs) q = calls.flatMap OpCall.toEvents ∧
        calls.length = (c.proc q).completed
    | some op =>
      ∃ calls : List (OpCall P (fun _ : Unit => Op) (fun _ : Unit => Resp)),
        History.procSubhistory (I.objHistory xs) q =
          calls.flatMap OpCall.toEvents ++ [.inv q () op] ∧
        calls.length = (c.proc q).completed := by
  have aux : ∀ {ys c'}, (I.lts canInvoke).MTr I.initConfig ys c' →
      (match (c'.proc q).pending with
      | none =>
        ∃ calls : List (OpCall P (fun _ : Unit => Op) (fun _ : Unit => Resp)),
          History.procSubhistory (I.objHistory ys) q = calls.flatMap OpCall.toEvents ∧
          calls.length = (c'.proc q).completed
      | some op =>
        ∃ calls : List (OpCall P (fun _ : Unit => Op) (fun _ : Unit => Resp)),
          History.procSubhistory (I.objHistory ys) q =
            calls.flatMap OpCall.toEvents ++ [.inv q () op] ∧
          calls.length = (c'.proc q).completed) := by
    intro ys
    induction ys using List.reverseRecOn with
    | nil =>
      intro c' h'
      cases h'
      exact ⟨[], rfl, rfl⟩
    | append_singleton ys a ih =>
      intro c' h'
      obtain ⟨c₁, h₁, hsingle⟩ := (LTS.MTr.append_iff (I.lts canInvoke)).mp h'
      cases hsingle with
      | stepL htr hrefl =>
        cases hrefl
        have hih := ih h₁
        have hhist : I.objHistory (ys ++ [a]) = I.objHistory ys ++ I.stepEvents c₁ a := by
          unfold objHistory
          rw [objHistoryFrom_append h₁ (LTS.MTr.single _ htr)]
          simp [objHistoryFrom]
        rw [hhist, History.procSubhistory_append]
        by_cases hqp : q = a.proc
        · cases a with
          | invoke p op =>
            simp only [ImplAction.proc_invoke] at hqp
            subst hqp
            obtain ⟨hpend, _, rfl⟩ := htr
            rw [hpend] at hih
            obtain ⟨calls, hcalls, hlen⟩ := hih
            dsimp only [doInvoke, stepEvents]
            simp only [Function.update_self]
            cases hres : (I.onInvoke q (c₁.proc q).state op).resp with
            | none =>
              refine ⟨calls, ?_, hlen⟩
              simp [hcalls, History.procSubhistory_cons]
            | some r =>
              refine ⟨calls ++ [⟨q, (), op, r⟩], ?_, by simp [hlen]⟩
              simp [hcalls, History.procSubhistory_cons, List.flatMap_append, OpCall.toEvents]
          | step p m? =>
            simp only [ImplAction.proc_step] at hqp
            subst hqp
            obtain ⟨_, rfl⟩ := htr
            dsimp only [doStep, stepEvents]
            simp only [Function.update_self]
            cases hpend : (c₁.proc q).pending with
            | none =>
              rw [hpend] at hih
              obtain ⟨calls, hcalls, hlen⟩ := hih
              cases (I.onStep q (c₁.proc q).state m?).resp <;>
                exact ⟨calls, by simp [hcalls], hlen⟩
            | some op =>
              rw [hpend] at hih
              obtain ⟨calls, hcalls, hlen⟩ := hih
              cases hres : (I.onStep q (c₁.proc q).state m?).resp with
              | none =>
                exact ⟨calls, by simp [hcalls], hlen⟩
              | some r =>
                refine ⟨calls ++ [⟨q, (), op, r⟩], ?_, by simp [hlen]⟩
                simp [hcalls, History.procSubhistory_cons, List.flatMap_append, OpCall.toEvents,
                  List.append_assoc]
        · have hne : I.stepEvents c₁ a |> fun h => History.procSubhistory h q = [] :=
            stepEvents_proc I c₁ a hqp
          have hproc : c'.proc q = c₁.proc q := by
            cases a with
            | invoke p op =>
              simp only [ImplAction.proc_invoke] at hqp
              obtain ⟨_, _, rfl⟩ := htr
              simp [doInvoke, Function.update_of_ne hqp]
            | step p m? =>
              simp only [ImplAction.proc_step] at hqp
              obtain ⟨_, rfl⟩ := htr
              simp [doStep, Function.update_of_ne hqp]
          rw [hne, List.append_nil, hproc]
          exact hih
  exact aux hmtr

/-- Every valid finite execution of `I` produces a `WellFormed` concurrent object history. -/
theorem objHistory_wellFormed [DecidableEq P] [DecidableEq M] {I : Impl P M S Op Resp}
    {canInvoke : CanInvoke P Op} {xs : List (ImplAction P M Op)}
    (hvalid : I.ValidHist canInvoke xs) : History.WellFormed (I.objHistory xs) := by
  obtain ⟨c, hmtr⟩ := hvalid
  intro q
  have hdec := objHistory_proc_decomp hmtr q
  cases hpend : (c.proc q).pending with
  | none =>
    rw [hpend] at hdec
    obtain ⟨calls, hcalls, _⟩ := hdec
    rw [hcalls]
    exact History.isSequential_flatMap_toEvents calls
  | some op =>
    rw [hpend] at hdec
    obtain ⟨calls, hcalls, _⟩ := hdec
    rw [hcalls]
    exact History.isSequential_flatMap_toEvents_append_inv calls q () op

/-- Process `p` is *correct* in an infinite execution `xs` if it takes infinitely many steps. -/
@[expose]
def Correct (p : P) (xs : ωSequence (ImplAction P M Op)) : Prop :=
  ∀ k : ℕ, ∃ j ≥ k, (xs j).proc = p

/-- Characterization of `Correct`. -/
theorem correct_iff {p : P} {xs : ωSequence (ImplAction P M Op)} :
    Correct p xs ↔ ∀ k : ℕ, ∃ j ≥ k, (xs j).proc = p :=
  Iff.rfl

/-- Communication is *reliable* if every message in-flight to a correct process is eventually
received. -/
@[expose]
def Reliable (ss : ωSequence (ImplConfig P M S Op))
    (xs : ωSequence (ImplAction P M Op)) : Prop :=
  ∀ (m : Msg P M) (k : ℕ), m ∈ (ss k).msgs → Correct m.dest xs →
    ∃ j ≥ k, xs j = .step m.dest (some m.body)

/-- At most one process crashes (i.e., fails to be correct) in infinite execution `xs`. -/
@[expose]
def AtMostOneCrash (xs : ωSequence (ImplAction P M Op)) : Prop :=
  {q : P | ¬ Correct q xs}.ncard ≤ 1

/-- Characterization of `AtMostOneCrash`. -/
theorem atMostOneCrash_iff {xs : ωSequence (ImplAction P M Op)} :
    AtMostOneCrash xs ↔ {q : P | ¬ Correct q xs}.ncard ≤ 1 :=
  Iff.rfl

/-- **Definition `OneResilient` (1-resilient lock-freedom)**: from any reachable configuration `C`
having a pending operation by some process `p`, in every infinite admissible execution `H` from `C`
where at most one process crashes and `p` is correct, some finite prefix completes strictly more
operations than `C`. -/
@[expose]
def IsOneResilientLockFree [Fintype P] [DecidableEq P] [DecidableEq M]
    (I : Impl P M S Op Resp) (canInvoke : CanInvoke P Op) : Prop :=
  ∀ (C : ImplConfig P M S Op) (p : P),
    I.Reachable canInvoke C → (C.proc p).pending.isSome = true →
    ∀ (ss : ωSequence (ImplConfig P M S Op)) (xs : ωSequence (ImplAction P M Op)),
      ss 0 = C → (I.lts canInvoke).OmegaExecution ss xs →
      Reliable ss xs → AtMostOneCrash xs → Correct p xs →
      ∃ k : ℕ, totalCompleted C < totalCompleted (ss k)

/-! ### Linearizability, Strong Linearizability, and Write Strong-Linearizability -/

/-- Sequential history `S` is a valid linearization of concurrent history `H` with respect to
sequential specification `spec` (Definition `def-T` items 1–3). -/
@[expose]
def IsLinearizationOf [DecidableEq P]
    (spec : SingleObjSpec P Op Resp) (H S : SingleObjHist P Op Resp) : Prop :=
  ∃ H' : SingleObjHist P Op Resp, History.IsExtension H H' ∧
    History.IsSequential S ∧ S ∈ spec.allowed ∧
    History.Equivalent (History.complete H') S ∧
    ∀ e₀ e₁, History.IsCompletedOp H' e₀ → History.IsCompletedOp H' e₁ →
      History.prec H' e₀ e₁ → History.prec S e₀ e₁

/-- Every `IsLinearizationOf` witness induces `Cslib.Distributed.ConcurrentObjects.IsLinearizable`
for a well-formed history `H`. -/
theorem isLinearizable_of_isLinearizationOf [DecidableEq P]
    {spec : SingleObjSpec P Op Resp} {H S : SingleObjHist P Op Resp}
    (hwf : History.WellFormed H) (hlin : IsLinearizationOf spec H S) :
    IsLinearizable (fun _ : Unit => spec) H := by
  obtain ⟨H', hExt, hSeq, hMem, hEq, hPrec⟩ := hlin
  obtain ⟨R, hR, rfl, hwf'⟩ := hExt
  refine ⟨H ++ R, ⟨R, hR, rfl, hwf'⟩, S, hSeq, ?_, hEq, ?_⟩
  · intro x
    cases x
    have hall : ∀ e ∈ S, e.obj = () := fun e _ => Unit.ext _ _
    rw [History.objSubhistory_eq_self_of_forall_obj hall]
    exact hMem
  · intro e₀ e₁ hc₀ hc₁ hp
    exact hPrec e₀ e₁ hc₀ hc₁
      ((History.prec_append_resp_iff hwf hR hwf' hc₁).mpr hp)

/-- **Definition `def-T`**: `f` is a linearization function for the set of histories of `I`
with respect to sequential specification `spec`. -/
@[expose]
def IsLinearizationFn [DecidableEq P] [DecidableEq M] (I : Impl P M S Op Resp)
    (canInvoke : CanInvoke P Op) (spec : SingleObjSpec P Op Resp)
    (f : List (ImplAction P M Op) → SingleObjHist P Op Resp) : Prop :=
  ∀ xs, I.ValidHist canInvoke xs → IsLinearizationOf spec (I.objHistory xs) (f xs)

/-- **Definition `L-T`**: implementation `I` is linearizable with respect to `spec`. -/
@[expose]
def IsLinearizableImpl [DecidableEq P] [DecidableEq M] (I : Impl P M S Op Resp)
    (canInvoke : CanInvoke P Op) (spec : SingleObjSpec P Op Resp) : Prop :=
  ∃ f, I.IsLinearizationFn canInvoke spec f

/-- **Definition `def:SL`** (Golab–Higham–Woelfel 2011): `f` is a strong linearization function
for the set of histories of `I` with respect to `spec`. -/
@[expose]
def IsStrongLinearizationFn [DecidableEq P] [DecidableEq M] (I : Impl P M S Op Resp)
    (canInvoke : CanInvoke P Op) (spec : SingleObjSpec P Op Resp)
    (f : List (ImplAction P M Op) → SingleObjHist P Op Resp) : Prop :=
  I.IsLinearizationFn canInvoke spec f ∧
  ∀ xs ys, I.ValidHist canInvoke xs → I.ValidHist canInvoke ys → xs <+: ys → f xs <+: f ys

/-- **Definition `L-ToS`** (generalized to any object specification `spec`): implementation `I` is
strongly linearizable with respect to `spec`. -/
@[expose]
def IsStronglyLinearizable [DecidableEq P] [DecidableEq M] (I : Impl P M S Op Resp)
    (canInvoke : CanInvoke P Op) (spec : SingleObjSpec P Op Resp) : Prop :=
  ∃ f, I.IsStrongLinearizationFn canInvoke spec f

/-- Every strongly linearizable implementation is linearizable. -/
theorem IsStronglyLinearizable.isLinearizableImpl [DecidableEq P] [DecidableEq M]
    {I : Impl P M S Op Resp} {canInvoke : CanInvoke P Op} {spec : SingleObjSpec P Op Resp}
    (hsl : I.IsStronglyLinearizable canInvoke spec) : I.IsLinearizableImpl canInvoke spec :=
  let ⟨f, hf, _⟩ := hsl
  ⟨f, hf⟩

/-! ### Linearization helper lemmas on `SingleObjHist` -/

/-- If `S` is a linearization of a well-formed history `H` with `H | q = calls ++ [...]`, then
`calls` appears as a prefix of `S | q`. -/
theorem procSubhistory_prefix_of_isLinearizationOf [DecidableEq P]
    {spec : SingleObjSpec P Op Resp} {H S : SingleObjHist P Op Resp}
    (hlin : IsLinearizationOf spec H S) (q : P) :
    History.procSubhistory (History.complete H) q <+: History.procSubhistory S q := by
  obtain ⟨H', ⟨R, hR, rfl, hwf'⟩, _, _, hEq, _⟩ := hlin
  rw [← hEq q, History.procSubhistory_complete, History.procSubhistory_complete,
    History.procSubhistory_append]
  have hseq' : History.IsSequential (History.procSubhistory H q ++ History.procSubhistory R q) := by
    rw [← History.procSubhistory_append]
    exact hwf' q
  have hR' : History.IsRespList (History.procSubhistory R q) := fun e he =>
    hR e (List.mem_filter.mp he).1
  have hseqH : History.IsSequential (History.procSubhistory H q) :=
    History.isSequential_append_left hseq'
  rcases History.isRespList_le_one_of_isSequential hseqH hR' hseq' with
      hnil | ⟨cs, p, x, op, res, hL, hRq⟩
  · rw [hnil, List.append_nil]
  · rw [hL, hRq, History.complete_flatMap_append_inv]
    let cLast : OpCall P (fun _ : Unit => Op) (fun _ : Unit => Resp) := ⟨p, x, op, res⟩
    have heq2 : cs.flatMap OpCall.toEvents ++ [.inv p x op] ++ [.resp p x res] =
        (cs ++ [cLast]).flatMap OpCall.toEvents := by
      simp [cLast, List.flatMap_append, OpCall.toEvents, List.append_assoc]
    rw [heq2, History.complete_eq_self_of_isSequential_even
      (History.isSequential_flatMap_toEvents _)
      (by rw [History.length_flatMap_toEvents]; omega)]
    simp only [List.flatMap_append]
    exact List.prefix_append _ _

/-- In a complete sequential history `S = calls.flatMap OpCall.toEvents`, any `S` that is a
linearization of a well-formed history `H` decomposes into a list of completed `OpCall`s. -/
theorem exists_calls_of_isLinearizationOf [DecidableEq P]
    {spec : SingleObjSpec P Op Resp} {H S : SingleObjHist P Op Resp}
    (hlin : IsLinearizationOf spec H S) :
    ∃ calls : List (OpCall P (fun _ : Unit => Op) (fun _ : Unit => Resp)),
      S = calls.flatMap OpCall.toEvents := by
  obtain ⟨H', ⟨_, _, _, hwf'⟩, hSeq, _, hEq, _⟩ := hlin
  exact History.exists_calls_of_isSequential_even hSeq
    (History.even_length_of_equivalent_complete hwf' hSeq hEq)

/-- If process `q` has no events in `H`, then `q` has no events in any linearization `S` of `H`. -/
theorem procSubhistory_eq_nil_of_isLinearizationOf [DecidableEq P]
    {spec : SingleObjSpec P Op Resp} {H S : SingleObjHist P Op Resp}
    (hlin : IsLinearizationOf spec H S) {q : P}
    (hnil : History.procSubhistory H q = []) :
    History.procSubhistory S q = [] := by
  obtain ⟨H', ⟨R, hR, rfl, hwf'⟩, _, _, hEq, _⟩ := hlin
  rw [← hEq q, History.procSubhistory_complete, History.procSubhistory_append, hnil,
    List.nil_append]
  have hseqR : History.IsSequential (History.procSubhistory R q) := by
    have h := hwf' q
    rw [History.procSubhistory_append, hnil, List.nil_append] at h
    exact h
  have hR' : History.IsRespList (History.procSubhistory R q) := fun e he =>
    hR e (List.mem_filter.mp he).1
  cases hRq : History.procSubhistory R q with
  | nil => rfl
  | cons e rest =>
    have heResp : e.isResp = true := hR' e (hRq ▸ List.mem_cons_self)
    rw [hRq] at hseqR
    cases e with
    | inv _ _ _ => cases heResp
    | resp _ _ _ => cases rest <;> exact False.elim hseqR

end Impl

/-! ### Test-or-Set (ToS) specification and access policy -/

/-- Operations of the Test-or-Set (ToS) object (`Section 2.2`). -/
inductive ToSOp where
  /-- Read the single bit `b`. -/
  | test
  /-- Set the single bit `b` to `1` (`true`). -/
  | set
  deriving @[expose] DecidableEq

/-- Responses of the Test-or-Set (ToS) object (`Section 2.2`). -/
inductive ToSResp where
  /-- Value returned by `test` (`false` = `0`, `true` = `1`). -/
  | testVal (val : Bool)
  /-- Acknowledgement returned by `set` (`done`). -/
  | setDone
  deriving @[expose] DecidableEq

/-- Deterministic sequential state transition of Test-or-Set (initial bit `false`). -/
@[expose]
def tosStep (b : Bool) : ToSOp → Bool × ToSResp
  | .test => (b, .testVal b)
  | .set => (true, .setDone)

/-- Sequential specification of the Test-or-Set (ToS) object (`Definition def-ToS`). -/
def tosSpec (P : Type*) : SingleObjSpec P ToSOp ToSResp :=
  SeqSpec.ofMachine () false tosStep

/-- Access policy for Test-or-Set: distinguished process `p₀` invokes `test` at most once,
distinguished process `p₁` invokes `set` at most once, and other processes invoke no operations. -/
@[expose]
def tosCanInvoke {P : Type*} (p₀ p₁ : P) : CanInvoke P ToSOp :=
  fun p past op => (p = p₀ ∧ past = [] ∧ op = .test) ∨ (p = p₁ ∧ past = [] ∧ op = .set)

/-- **Definition `def-ToS`**: linearization function with respect to the ToS type. -/
abbrev IsToSLinearizationFn {P M S : Type*} [DecidableEq P] [DecidableEq M]
    (I : Impl P M S ToSOp ToSResp) (p₀ p₁ : P)
    (f : List (ImplAction P M ToSOp) → SingleObjHist P ToSOp ToSResp) : Prop :=
  I.IsLinearizationFn (tosCanInvoke p₀ p₁) (tosSpec P) f

/-- **Definition `L-ToS`**: strongly linearizable implementation of the ToS object. -/
abbrev IsStronglyLinearizableToS {P M S : Type*} [DecidableEq P] [DecidableEq M]
    (I : Impl P M S ToSOp ToSResp) (p₀ p₁ : P) : Prop :=
  I.IsStronglyLinearizable (tosCanInvoke p₀ p₁) (tosSpec P)

/-- Evaluating `tosStep` on a complete call list starting from state `b`: any `test` before all
`set` calls returns `b`, and once a `set` occurs every subsequent `test` returns `true`. -/
theorem evalMachine_tos_calls {P : Type*} (b : Bool)
    (calls : List (OpCall P (fun _ : Unit => ToSOp) (fun _ : Unit => ToSResp))) :
    SeqSpec.evalMachine () tosStep b (calls.flatMap OpCall.toEvents) ↔
      (∀ i (hi : i < calls.length),
        match calls[i].op with
        | .set => calls[i].res = .setDone
        | .test =>
          calls[i].res = .testVal (b || (calls.take i).any (fun c => decide (c.op = .set)))) := by
  induction calls generalizing b with
  | nil =>
    simp [SeqSpec.evalMachine]
  | cons c rest ih =>
    simp only [List.flatMap_cons, OpCall.toEvents, List.cons_append, List.nil_append,
      SeqSpec.evalMachine]
    constructor
    · rintro ⟨hx₁, hx₂, _, hres, hrest⟩ i hi
      cases hx₁; cases hx₂
      cases i with
      | zero =>
        cases hop : c.op <;>
          simpa only [hop, tosStep, List.getElem_cons_zero, List.take_zero, List.any_nil,
            Bool.or_false, eq_comm] using hres
      | succ j =>
        have hj : j < rest.length := by simpa using hi
        have hstep := (ih (tosStep b c.op).1).mp hrest j hj
        cases hop : c.op <;>
          simpa only [hop, tosStep, List.getElem_cons_succ, List.take_succ_cons, List.any_cons,
            reduceCtorEq, decide_false, decide_true, Bool.false_or, Bool.true_or, Bool.or_false,
            Bool.or_true] using hstep
    · intro hall
      have h0 := hall 0 (by simp)
      refine ⟨trivial, trivial, trivial, ?_, (ih (tosStep b c.op).1).mpr ?_⟩
      · cases hop : c.op <;>
          simpa only [hop, tosStep, List.getElem_cons_zero, List.take_zero, List.any_nil,
            Bool.or_false, eq_comm] using h0
      · intro j hj
        have hsucc := hall (j + 1) (by simpa using hj)
        cases hop : c.op <;>
          simpa only [hop, tosStep, List.getElem_cons_succ, List.take_succ_cons, List.any_cons,
            reduceCtorEq, decide_false, decide_true, Bool.false_or, Bool.true_or, Bool.or_false,
            Bool.or_true] using hsucc

/-- Direct characterization of `tosSpec` matching Definition `def-ToS` item 3:
in any legal complete sequential ToS history `calls.flatMap OpCall.toEvents`, every `set` returns
`setDone`, and every `test` returns `testVal false` if no `set` occurs before it and
`testVal true` otherwise. -/
theorem mem_tosSpec_flatMap_iff {P : Type*}
    (calls : List (OpCall P (fun _ : Unit => ToSOp) (fun _ : Unit => ToSResp))) :
    calls.flatMap OpCall.toEvents ∈ (tosSpec P).allowed ↔
      (∀ i (hi : i < calls.length),
        match calls[i].op with
        | .set => calls[i].res = .setDone
        | .test =>
          calls[i].res = .testVal ((calls.take i).any (fun c => decide (c.op = .set)))) := by
  simp only [tosSpec, SeqSpec.mem_ofMachine_allowed, evalMachine_tos_calls, Bool.false_or]

/-! ### Registers and Write Strong-Linearizability -/

/-- Operations of a read/write register over value type `V`. -/
inductive RegOp (V : Type*) where
  /-- Read the current register value. -/
  | read
  /-- Write value `val` to the register. -/
  | write (val : V)
  deriving @[expose] DecidableEq

/-- Responses of a read/write register over value type `V`. -/
inductive RegResp (V : Type*) where
  /-- Value returned by a `read` operation. -/
  | readVal (val : V)
  /-- Acknowledgement returned by a `write` operation. -/
  | writeAck
  deriving @[expose] DecidableEq

/-- Whether a register operation is a `write`. -/
@[expose]
def RegOp.isWrite {V : Type*} : RegOp V → Bool
  | .read => false
  | .write _ => true

/-- Deterministic sequential state transition of a register over value type `V`. -/
@[expose]
def regStep {V : Type*} (cur : V) : RegOp V → V × RegResp V
  | .read => (cur, .readVal cur)
  | .write v => (v, .writeAck)

@[simp]
theorem regStep_read {V : Type*} (cur : V) : regStep cur .read = (cur, .readVal cur) :=
  rfl

@[simp]
theorem regStep_write {V : Type*} (cur v : V) : regStep cur (.write v) = (v, .writeAck) :=
  rfl

/-- Sequential specification of a register over value type `V` with initial value `v₀`
(`Definition def-Reg`). -/
def regSpec (P V : Type*) (v₀ : V) : SingleObjSpec P (RegOp V) (RegResp V) :=
  SeqSpec.ofMachine () v₀ regStep

/-- Access policy for a Single-Writer Single-Reader (SWSR) register with reader `p₀` and
writer `p₁`. -/
@[expose]
def swsrCanInvoke {P V : Type*} (p₀ p₁ : P) : CanInvoke P (RegOp V) :=
  fun p _ op => (p = p₀ ∧ op = .read) ∨ (p = p₁ ∧ op.isWrite = true)

/-- Access policy for a 2-Writer 1-Reader (2W1R) register with reader/writer `p₀` and writer `p₁`.
-/
@[expose]
def reg2w1rCanInvoke {P V : Type*} (p₀ p₁ : P) : CanInvoke P (RegOp V) :=
  fun p _ op => (p = p₀ ∧ op = .read) ∨ ((p = p₀ ∨ p = p₁) ∧ op.isWrite = true)

/-- Whether an event in a register history belongs to a `write` operation. -/
@[expose]
def isWriteEvent {P V : Type*} :
    Event P (fun _ : Unit => RegOp V) (fun _ : Unit => RegResp V) → Bool
  | .inv _ _ (.write _) => true
  | .resp _ _ .writeAck => true
  | _ => false

/-- Subsequence of write operations in a register history (`Definition def:WSL`). -/
@[expose]
def writeSubhistory {P V : Type*} (H : SingleObjHist P (RegOp V) (RegResp V)) :
    SingleObjHist P (RegOp V) (RegResp V) :=
  H.filter isWriteEvent

@[simp]
theorem writeSubhistory_nil {P V : Type*} :
    writeSubhistory ([] : SingleObjHist P (RegOp V) (RegResp V)) = [] :=
  rfl

@[simp]
theorem writeSubhistory_append {P V : Type*}
    (H₁ H₂ : SingleObjHist P (RegOp V) (RegResp V)) :
    writeSubhistory (H₁ ++ H₂) = writeSubhistory H₁ ++ writeSubhistory H₂ :=
  List.filter_append _ _

@[simp]
theorem writeSubhistory_cons {P V : Type*}
    (e : Event P (fun _ : Unit => RegOp V) (fun _ : Unit => RegResp V))
    (H : SingleObjHist P (RegOp V) (RegResp V)) :
    writeSubhistory (e :: H) =
      if isWriteEvent e then e :: writeSubhistory H else writeSubhistory H :=
  List.filter_cons

/-- Membership characterization for `writeSubhistory`. -/
theorem mem_writeSubhistory {P V : Type*}
    {e : Event P (fun _ : Unit => RegOp V) (fun _ : Unit => RegResp V)}
    {H : SingleObjHist P (RegOp V) (RegResp V)} :
    e ∈ writeSubhistory H ↔ e ∈ H ∧ isWriteEvent e = true :=
  List.mem_filter

/-- **Definition `def:WSL`** (Hadzilacos–Hu–Toueg 2021): `f` is a write strong-linearization
function for `I` with respect to the register type with initial value `v₀`. -/
@[expose]
def Impl.IsWriteStrongLinearizationFn {P M S V : Type*} [DecidableEq P] [DecidableEq M]
    (I : Impl P M S (RegOp V) (RegResp V)) (canInvoke : CanInvoke P (RegOp V)) (v₀ : V)
    (f : List (ImplAction P M (RegOp V)) → SingleObjHist P (RegOp V) (RegResp V)) : Prop :=
  I.IsLinearizationFn canInvoke (regSpec P V v₀) f ∧
  ∀ xs ys, I.ValidHist canInvoke xs → I.ValidHist canInvoke ys → xs <+: ys →
    writeSubhistory (f xs) <+: writeSubhistory (f ys)

/-- **Definition `L-Reag`**: implementation `I` is write strongly-linearizable for a register
with initial value `v₀`. -/
@[expose]
def Impl.IsWriteStronglyLinearizable {P M S V : Type*} [DecidableEq P] [DecidableEq M]
    (I : Impl P M S (RegOp V) (RegResp V)) (canInvoke : CanInvoke P (RegOp V)) (v₀ : V) : Prop :=
  ∃ f, I.IsWriteStrongLinearizationFn canInvoke v₀ f

/-- Value of a register after executing a list of sequential calls starting from `cur`. -/
@[expose]
def regValAfter {P V : Type*} (cur : V) :
    List (OpCall P (fun _ : Unit => RegOp V) (fun _ : Unit => RegResp V)) → V
  | [] => cur
  | c :: rest => regValAfter (regStep cur c.op).1 rest

@[simp]
theorem regValAfter_nil {P V : Type*} (cur : V) :
    regValAfter cur ([] : List (OpCall P (fun _ : Unit => RegOp V) (fun _ : Unit => RegResp V))) =
      cur :=
  rfl

@[simp]
theorem regValAfter_cons {P V : Type*} (cur : V)
    (c : OpCall P (fun _ : Unit => RegOp V) (fun _ : Unit => RegResp V))
    (rest : List (OpCall P (fun _ : Unit => RegOp V) (fun _ : Unit => RegResp V))) :
    regValAfter cur (c :: rest) = regValAfter (regStep cur c.op).1 rest :=
  rfl

/-- Characterization of `regSpec` on complete sequential call lists matching Definition `def-Reg`
item 3: every `write` returns `writeAck`, and every `read` returns the value of the last preceding
`write` (or `v₀` if no write preceded it). -/
theorem evalMachine_reg_calls {P V : Type*} (cur : V)
    (calls : List (OpCall P (fun _ : Unit => RegOp V) (fun _ : Unit => RegResp V))) :
    SeqSpec.evalMachine () regStep cur (calls.flatMap OpCall.toEvents) ↔
      (∀ i (hi : i < calls.length),
        match calls[i].op with
        | .write _ => calls[i].res = .writeAck
        | .read => calls[i].res = .readVal (regValAfter cur (calls.take i))) := by
  induction calls generalizing cur with
  | nil => simp [SeqSpec.evalMachine]
  | cons c rest ih =>
    simp only [List.flatMap_cons, OpCall.toEvents, List.cons_append, List.nil_append,
      SeqSpec.evalMachine]
    constructor
    · rintro ⟨hx₁, hx₂, _, hres, hrest⟩ i hi
      cases hx₁; cases hx₂
      cases i with
      | zero =>
        cases hop : c.op <;>
          simpa only [hop, regStep, regValAfter, List.getElem_cons_zero, List.take_zero,
            eq_comm] using hres
      | succ j =>
        have hj : j < rest.length := by simpa using hi
        have hstep := (ih (regStep cur c.op).1).mp hrest j hj
        cases hop : c.op <;>
          simpa only [hop, regStep, regValAfter, List.getElem_cons_succ,
            List.take_succ_cons] using hstep
    · intro hall
      have h0 := hall 0 (by simp)
      refine ⟨trivial, trivial, trivial, ?_, (ih (regStep cur c.op).1).mpr ?_⟩
      · cases hop : c.op <;>
          simpa only [hop, regStep, regValAfter, List.getElem_cons_zero, List.take_zero,
            eq_comm] using h0
      · intro j hj
        have hsucc := hall (j + 1) (by simpa using hj)
        cases hop : c.op <;>
          simpa only [hop, regStep, regValAfter, List.getElem_cons_succ,
            List.take_succ_cons] using hsucc

/-- Direct characterization of `regSpec` on complete sequential call lists. -/
theorem mem_regSpec_flatMap_iff {P V : Type*} (v₀ : V)
    (calls : List (OpCall P (fun _ : Unit => RegOp V) (fun _ : Unit => RegResp V))) :
    calls.flatMap OpCall.toEvents ∈ (regSpec P V v₀).allowed ↔
      (∀ i (hi : i < calls.length),
        match calls[i].op with
        | .write _ => calls[i].res = .writeAck
        | .read => calls[i].res = .readVal (regValAfter v₀ (calls.take i))) := by
  simp only [regSpec, SeqSpec.mem_ofMachine_allowed, evalMachine_reg_calls]

end Papers.arxiv_2108_01651
