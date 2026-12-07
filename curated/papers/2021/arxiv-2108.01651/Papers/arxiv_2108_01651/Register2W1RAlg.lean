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

public import Papers.arxiv_2108_01651.TestOrSetAlg
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Algorithm `A` and Simulation Machinery for 1-Bit 2W1R Registers

Defines Algorithm `A` (`algo:A`, Figure 2 of `arXiv:2108.01651`) wrapping a candidate 1-bit 2W1R
register implementation `I` over message alphabet `M ⊕ Unit` (where `Sum.inl m` carries `I`'s
messages and `Sum.inr ()` carries the `"OK"` notification from `p₁` to `p₀`), together with its
structural invariant `Reg2W1RInv`, stability lemmas, and finite/infinite execution projections
into `I`.
-/

public section

namespace Papers.arxiv_2108_01651

open Cslib Cslib.Distributed.ConcurrentObjects

/-! ### Algorithm `A` (`algo:A`) wrapping a 1-bit 2W1R register implementation `I` -/

/-- Local process state in Algorithm `A` (`algo:A`, Figure 2) for a 1-bit 2W1R register. -/
@[ext]
structure Reg2W1RWrapState (S : Type*) where
  /-- Underlying `Impl` process state. -/
  ist : ImplProcState S (RegOp Bool)
  /-- Whether `p₀` has received the `"OK"` control message from `p₁`. -/
  gotOK : Bool
  /-- Whether `p₁` has sent the `"OK"` control message to `p₀` after completing `write true`. -/
  sentOK : Bool
  /-- Write-once response observed by `p₀`'s `read` operation (`none` before completion). -/
  readResp : Option (RegResp Bool)

/-- Value returned by `p₀`'s `read` operation in configuration `c` (`some b` once `.readVal b`
has been returned, `none` otherwise). -/
@[expose]
def reg2w1rOutcome {P M S : Type*} (p₀ : P)
    (c : AsyncConfig P (M ⊕ Unit) (Reg2W1RWrapState S)) : Option Bool :=
  match (c.proc p₀).readResp with
  | some (.readVal b) => some b
  | _ => none

/-- Extract the underlying `I`-message payload from an Algorithm-`A` message payload (`none` for
the `"OK"` control message `Sum.inr ()`). -/
@[expose]
def reg2w1rStripMsg {M : Type*} : Option (M ⊕ Unit) → Option M
  | some (.inl m) => some m
  | _ => none

/-- Lift outgoing `I`-messages into the `M ⊕ Unit` payload space of Algorithm `A`. -/
@[expose]
def reg2w1rLiftMsgs {P M : Type*} (ms : Multiset (Msg P M)) : Multiset (Msg P (M ⊕ Unit)) :=
  ms.map fun m => ⟨m.dest, .inl m.body⟩

/-- Project a message buffer of Algorithm `A` onto the underlying `I`-message buffer by discarding
`"OK"` control messages. -/
@[expose]
def reg2w1rProjectMsgs {P M : Type*} (ms : Multiset (Msg P (M ⊕ Unit))) : Multiset (Msg P M) :=
  ms.filterMap fun m =>
    match m.body with
    | .inl b => some ⟨m.dest, b⟩
    | .inr () => none

/-- Project an Algorithm-`A` configuration onto the underlying `ImplConfig` of `I`. -/
@[expose]
def reg2w1rProjectConfig {P M S : Type*}
    (c : AsyncConfig P (M ⊕ Unit) (Reg2W1RWrapState S)) :
    ImplConfig P M S (RegOp Bool) where
  msgs := reg2w1rProjectMsgs c.msgs
  proc p := (c.proc p).ist

/-- Whether at least one operation has completed in Algorithm-`A` configuration `c`. -/
@[expose]
def reg2w1rCompleted {P M S : Type*} [Fintype P]
    (c : AsyncConfig P (M ⊕ Unit) (Reg2W1RWrapState S)) : Prop :=
  0 < Impl.totalCompleted (reg2w1rProjectConfig c)

@[simp]
lemma reg2w1rProjectConfig_msgs {P M S : Type*}
    (c : AsyncConfig P (M ⊕ Unit) (Reg2W1RWrapState S)) :
    (reg2w1rProjectConfig c).msgs = reg2w1rProjectMsgs c.msgs :=
  rfl

@[simp]
lemma reg2w1rProjectConfig_proc {P M S : Type*}
    (c : AsyncConfig P (M ⊕ Unit) (Reg2W1RWrapState S)) (p : P) :
    (reg2w1rProjectConfig c).proc p = (c.proc p).ist :=
  rfl

/-- Characterization of `reg2w1rCompleted` in terms of `Impl.totalCompleted`. -/
lemma reg2w1rCompleted_iff {P M S : Type*} [Fintype P]
    (c : AsyncConfig P (M ⊕ Unit) (Reg2W1RWrapState S)) :
    reg2w1rCompleted c ↔ 0 < Impl.totalCompleted (reg2w1rProjectConfig c) :=
  Iff.rfl

/-- When `p₀` has not yet recorded a `read` response, `reg2w1rOutcome p₀ c = none`. -/
lemma reg2w1rOutcome_none {P M S : Type*} {p₀ : P}
    {c : AsyncConfig P (M ⊕ Unit) (Reg2W1RWrapState S)}
    (h : (c.proc p₀).readResp = none) : reg2w1rOutcome p₀ c = none := by
  simp [reg2w1rOutcome, h]

/-- When `p₀` has recorded `.readVal b`, `reg2w1rOutcome p₀ c = some b`. -/
lemma reg2w1rOutcome_readVal {P M S : Type*} {p₀ : P}
    {c : AsyncConfig P (M ⊕ Unit) (Reg2W1RWrapState S)} {b : Bool}
    (h : (c.proc p₀).readResp = some (.readVal b)) : reg2w1rOutcome p₀ c = some b := by
  simp [reg2w1rOutcome, h]

/-- Characterization of `reg2w1rOutcome p₀ c = some b`. -/
lemma reg2w1rOutcome_eq_some_iff {P M S : Type*} {p₀ : P}
    {c : AsyncConfig P (M ⊕ Unit) (Reg2W1RWrapState S)} {b : Bool} :
    reg2w1rOutcome p₀ c = some b ↔ (c.proc p₀).readResp = some (.readVal b) := by
  unfold reg2w1rOutcome
  cases h : (c.proc p₀).readResp with
  | none => simp
  | some r => cases r <;> simp

/-- Helper computing the `ImplProcState` update for a single `onStep` call on `RegOp Bool`. -/
@[expose]
def regStepProc {P M S : Type*} (I : Impl P M S (RegOp Bool) (RegResp Bool)) (p : P)
    (ps : ImplProcState S (RegOp Bool)) (m? : Option M) : ImplProcState S (RegOp Bool) :=
  let out := I.onStep p ps.state m?
  match ps.pending, out.resp with
  | some _, some _ => ⟨out.nextState, none, ps.invoked, ps.completed + 1⟩
  | pend, _ => ⟨out.nextState, pend, ps.invoked, ps.completed⟩

/-- Helper computing the `ImplProcState` update for a single `onInvoke` call on `RegOp Bool`. -/
@[expose]
def regInvokeProc {P M S : Type*} (I : Impl P M S (RegOp Bool) (RegResp Bool)) (p : P)
    (ps : ImplProcState S (RegOp Bool)) (op : RegOp Bool) : ImplProcState S (RegOp Bool) :=
  let out := I.onInvoke p ps.state op
  match out.resp with
  | some _ => ⟨out.nextState, none, ps.invoked ++ [op], ps.completed + 1⟩
  | none => ⟨out.nextState, some op, ps.invoked ++ [op], ps.completed⟩

/-- Helper updating `gotOK` when process `p` receives `m?` (`true` once `p₀` receives `"OK"`). -/
@[expose]
def reg2w1rNextGotOK {P M : Type*} [DecidableEq P] (p₀ p : P) (gotOK : Bool)
    (m? : Option (M ⊕ Unit)) : Bool :=
  match m? with
  | some (.inr ()) => if p = p₀ then true else gotOK
  | _ => gotOK

/-- Write-once helper updating `readResp` after an `I.onStep` call. -/
@[expose]
def reg2w1rNextReadResp {P : Type*} [DecidableEq P] (p₀ p : P) (cur : Option (RegResp Bool))
    (pend : Option (RegOp Bool)) (stepResp : Option (RegResp Bool)) : Option (RegResp Bool) :=
  match cur with
  | some r => some r
  | none =>
    if p = p₀ then
      match pend, stepResp with
      | some .read, some r => some r
      | _, _ => none
    else none

/-- Single local transition of Algorithm `A` (`algo:A`, Figure 2):
* `p₀` invokes `write false` on its first step, records `"OK"` upon receiving `Sum.inr ()`, and
  invokes `read` once `write false` has completed and `"OK"` has been received;
* `p₁` invokes `write true` on its first step, and sends `"OK"` (`Sum.inr ()`) to `p₀` as soon as
  `write true` completes;
* all other processes execute `I.onStep` without invoking operations. -/
@[expose]
def reg2w1rAlgStep {P M S : Type*} [DecidableEq P]
    (I : Impl P M S (RegOp Bool) (RegResp Bool)) (p₀ p₁ : P) (p : P)
    (w : Reg2W1RWrapState S) (m? : Option (M ⊕ Unit)) :
    Reg2W1RWrapState S × Multiset (Msg P (M ⊕ Unit)) :=
  let iMsg := reg2w1rStripMsg m?
  let gotOK₁ := reg2w1rNextGotOK p₀ p w.gotOK m?
  let out₁ := I.onStep p w.ist.state iMsg
  let ist₁ := regStepProc I p w.ist iMsg
  let rr₁ := reg2w1rNextReadResp p₀ p w.readResp w.ist.pending out₁.resp
  if p = p₀ ∧ w.ist.invoked = [] then
    let out₂ := I.onInvoke p₀ ist₁.state (.write false)
    let ist₂ := regInvokeProc I p₀ ist₁ (.write false)
    (⟨ist₂, gotOK₁, w.sentOK, rr₁⟩, reg2w1rLiftMsgs (out₁.outgoing + out₂.outgoing))
  else if p = p₀ ∧ w.ist.invoked = [.write false] ∧ ist₁.pending = none ∧ gotOK₁ = true then
    let out₂ := I.onInvoke p₀ ist₁.state .read
    let ist₂ := regInvokeProc I p₀ ist₁ .read
    let rr₂ : Option (RegResp Bool) :=
      match rr₁, out₂.resp with
      | some r, _ => some r
      | none, some r => some r
      | none, none => none
    (⟨ist₂, gotOK₁, w.sentOK, rr₂⟩, reg2w1rLiftMsgs (out₁.outgoing + out₂.outgoing))
  else if p = p₁ ∧ w.ist.invoked = [] then
    let out₂ := I.onInvoke p₁ ist₁.state (.write true)
    let ist₂ := regInvokeProc I p₁ ist₁ (.write true)
    if ist₂.completed = 1 then
      (⟨ist₂, gotOK₁, true, rr₁⟩,
        reg2w1rLiftMsgs (out₁.outgoing + out₂.outgoing) + {⟨p₀, .inr ()⟩})
    else
      (⟨ist₂, gotOK₁, w.sentOK, rr₁⟩, reg2w1rLiftMsgs (out₁.outgoing + out₂.outgoing))
  else if p = p₁ ∧ w.ist.invoked = [.write true] ∧ w.sentOK = false ∧ ist₁.completed = 1 then
    (⟨ist₁, gotOK₁, true, rr₁⟩, reg2w1rLiftMsgs out₁.outgoing + {⟨p₀, .inr ()⟩})
  else
    (⟨ist₁, gotOK₁, w.sentOK, rr₁⟩, reg2w1rLiftMsgs out₁.outgoing)

/-- Algorithm `A` (`algo:A`, Figure 2) packaged as a deterministic `AsyncSystem`. -/
@[expose]
def reg2w1rAlg {P M S : Type*} [DecidableEq P]
    (I : Impl P M S (RegOp Bool) (RegResp Bool)) (p₀ p₁ : P) :
    AsyncSystem P (M ⊕ Unit) (Reg2W1RWrapState S) where
  init p := ⟨⟨I.init p, none, [], 0⟩, false, false, none⟩
  step := reg2w1rAlgStep I p₀ p₁

/-- Projection of a single Algorithm-`A` step onto 1 or 2 actions of `I`. -/
@[expose]
def reg2w1rProjectStep {P M S : Type*} [DecidableEq P]
    (I : Impl P M S (RegOp Bool) (RegResp Bool)) (p₀ p₁ : P)
    (c : AsyncConfig P (M ⊕ Unit) (Reg2W1RWrapState S)) (e : AsyncStep P (M ⊕ Unit)) :
    List (ImplAction P M (RegOp Bool)) :=
  let w := c.proc e.proc
  let iMsg := reg2w1rStripMsg e.msg
  let gotOK₁ := reg2w1rNextGotOK p₀ e.proc w.gotOK e.msg
  let ist₁ := regStepProc I e.proc w.ist iMsg
  if e.proc = p₀ ∧ w.ist.invoked = [] then
    [.step e.proc iMsg, .invoke p₀ (.write false)]
  else if e.proc = p₀ ∧ w.ist.invoked = [.write false] ∧ ist₁.pending = none ∧ gotOK₁ = true then
    [.step e.proc iMsg, .invoke p₀ .read]
  else if e.proc = p₁ ∧ w.ist.invoked = [] then
    [.step e.proc iMsg, .invoke p₁ (.write true)]
  else
    [.step e.proc iMsg]

/-- Projection of a finite Algorithm-`A` step history onto a finite `I`-action history. -/
@[expose]
def reg2w1rProjectHist {P M S : Type*} [DecidableEq P] [DecidableEq M]
    (I : Impl P M S (RegOp Bool) (RegResp Bool)) (p₀ p₁ : P) :
    AsyncConfig P (M ⊕ Unit) (Reg2W1RWrapState S) → List (AsyncStep P (M ⊕ Unit)) →
      List (ImplAction P M (RegOp Bool))
  | _, [] => []
  | c, e :: es =>
    reg2w1rProjectStep I p₀ p₁ c e ++
      reg2w1rProjectHist I p₀ p₁ ((reg2w1rAlg I p₀ p₁).applyStep e c) es

@[simp]
lemma reg2w1rProjectHist_nil {P M S : Type*} [DecidableEq P] [DecidableEq M]
    (I : Impl P M S (RegOp Bool) (RegResp Bool)) (p₀ p₁ : P)
    (c : AsyncConfig P (M ⊕ Unit) (Reg2W1RWrapState S)) :
    reg2w1rProjectHist I p₀ p₁ c [] = [] :=
  rfl

@[simp]
lemma reg2w1rProjectHist_cons {P M S : Type*} [DecidableEq P] [DecidableEq M]
    (I : Impl P M S (RegOp Bool) (RegResp Bool)) (p₀ p₁ : P)
    (c : AsyncConfig P (M ⊕ Unit) (Reg2W1RWrapState S))
    (e : AsyncStep P (M ⊕ Unit)) (es : List (AsyncStep P (M ⊕ Unit))) :
    reg2w1rProjectHist I p₀ p₁ c (e :: es) =
      reg2w1rProjectStep I p₀ p₁ c e ++
        reg2w1rProjectHist I p₀ p₁ ((reg2w1rAlg I p₀ p₁).applyStep e c) es :=
  rfl

/-! ### Message-buffer projection helpers -/

private lemma mem_reg2w1rProjectMsgs {P M : Type*}
    {ms : Multiset (Msg P (M ⊕ Unit))} {m : Msg P M} :
    m ∈ reg2w1rProjectMsgs ms ↔ ⟨m.dest, .inl m.body⟩ ∈ ms := by
  induction ms using Quotient.inductionOn with
  | h l =>
    change m ∈ l.filterMap (fun x =>
      match x.body with | .inl b => some ⟨x.dest, b⟩ | .inr () => none) ↔ _
    rw [List.mem_filterMap]
    constructor
    · rintro ⟨⟨d, b⟩, hmem, hfx⟩
      cases b with
      | inr u => cases hfx
      | inl b' =>
        injection hfx with hmeq
        cases m; injection hmeq with hd hb; subst hd hb; exact hmem
    · intro hmem
      exact ⟨⟨m.dest, .inl m.body⟩, hmem, rfl⟩

private lemma reg2w1rProjectMsgs_add {P M : Type*} (a b : Multiset (Msg P (M ⊕ Unit))) :
    reg2w1rProjectMsgs (a + b) = reg2w1rProjectMsgs a + reg2w1rProjectMsgs b :=
  Multiset.filterMap_add _ a b

private lemma reg2w1rProjectMsgs_lift {P M : Type*} (ms : Multiset (Msg P M)) :
    reg2w1rProjectMsgs (reg2w1rLiftMsgs ms) = ms := by
  induction ms using Quotient.inductionOn with
  | h l =>
    change (Quot.mk _ (List.filterMap _ (List.map _ l)) : Multiset (Msg P M)) = Quot.mk _ l
    apply congrArg (Quot.mk _)
    induction l with
    | nil => rfl
    | cons x rest ih => exact congrArg (x :: ·) ih

private lemma reg2w1rProjectMsgs_singleton_ok {P M : Type*} (p₀ : P) :
    reg2w1rProjectMsgs ({⟨p₀, .inr ()⟩} : Multiset (Msg P (M ⊕ Unit))) = 0 :=
  rfl

private lemma reg2w1rProjectMsgs_erase_inl {P M : Type*} [DecidableEq P] [DecidableEq M]
    (ms : Multiset (Msg P (M ⊕ Unit))) (p : P) (m : M) :
    reg2w1rProjectMsgs (ms.erase ⟨p, .inl m⟩) = (reg2w1rProjectMsgs ms).erase ⟨p, m⟩ := by
  by_cases hmem : (⟨p, .inl m⟩ : Msg P (M ⊕ Unit)) ∈ ms
  · obtain ⟨s, rfl⟩ := Multiset.exists_cons_of_mem hmem
    rw [Multiset.erase_cons_head]
    have hcons : reg2w1rProjectMsgs (⟨p, .inl m⟩ ::ₘ s) = ⟨p, m⟩ ::ₘ reg2w1rProjectMsgs s := by
      induction s using Quotient.inductionOn with
      | h l => rfl
    rw [hcons, Multiset.erase_cons_head]
  · rw [Multiset.erase_of_notMem hmem,
      Multiset.erase_of_notMem (mt mem_reg2w1rProjectMsgs.mp hmem)]

private lemma reg2w1rProjectMsgs_erase_inr {P M : Type*} [DecidableEq P] [DecidableEq M]
    (ms : Multiset (Msg P (M ⊕ Unit))) (p : P) :
    reg2w1rProjectMsgs (ms.erase ⟨p, .inr ()⟩) = reg2w1rProjectMsgs ms := by
  by_cases hmem : (⟨p, .inr ()⟩ : Msg P (M ⊕ Unit)) ∈ ms
  · obtain ⟨s, rfl⟩ := Multiset.exists_cons_of_mem hmem
    rw [Multiset.erase_cons_head]
    induction s using Quotient.inductionOn with
    | h l => rfl
  · rw [Multiset.erase_of_notMem hmem]

private lemma reg2w1rProjectMsgs_doStep {P M S : Type*} [DecidableEq P] [DecidableEq M]
    (I : Impl P M S (RegOp Bool) (RegResp Bool)) (p : P) (em : Option (M ⊕ Unit))
    (c : AsyncConfig P (M ⊕ Unit) (Reg2W1RWrapState S)) :
    (I.doStep p (reg2w1rStripMsg em) (reg2w1rProjectConfig c)).msgs =
      reg2w1rProjectMsgs (match em with
        | some m => c.msgs.erase ⟨p, m⟩
        | none => c.msgs) + (I.onStep p (c.proc p).ist.state (reg2w1rStripMsg em)).outgoing := by
  cases em with
  | none => simp [reg2w1rStripMsg]
  | some b =>
    cases b with
    | inl m => simp [reg2w1rStripMsg, reg2w1rProjectMsgs_erase_inl]
    | inr u => cases u; simp [reg2w1rStripMsg, reg2w1rProjectMsgs_erase_inr]

private lemma not_mem_liftMsgs_inr {P M : Type*} {ms : Multiset (Msg P M)} {d : P} :
    (⟨d, .inr ()⟩ : Msg P (M ⊕ Unit)) ∉ reg2w1rLiftMsgs ms := by
  intro hm
  obtain ⟨m, _, hmeq⟩ := Multiset.mem_map.mp hm
  cases hmeq

private lemma regStepProc_invoked {P M S : Type*} (I : Impl P M S (RegOp Bool) (RegResp Bool))
    (p : P) (ps : ImplProcState S (RegOp Bool)) (m? : Option M) :
    (regStepProc I p ps m?).invoked = ps.invoked := by
  dsimp only [regStepProc]
  cases ps.pending <;> cases (I.onStep p ps.state m?).resp <;> rfl

/-- Projecting the initial configuration of `reg2w1rAlg` yields `I.initConfig`. -/
lemma reg2w1rProjectConfig_init {P M S : Type*} [DecidableEq P]
    {I : Impl P M S (RegOp Bool) (RegResp Bool)} {p₀ p₁ : P} :
    reg2w1rProjectConfig (reg2w1rAlg I p₀ p₁).initConfig = I.initConfig := by
  ext1
  · rfl
  · funext p; rfl

section Reg2W1RAlgProof

variable {P M S : Type*} [DecidableEq P] [DecidableEq M]

/-- Structural invariant of reachable configurations of `reg2w1rAlg I p₀ p₁`. -/
structure Reg2W1RInv (p₀ p₁ : P) (c : AsyncConfig P (M ⊕ Unit) (Reg2W1RWrapState S)) : Prop where
  /-- State invariant for `p₀` (executes `write false`, waits for `"OK"`, then executes `read`). -/
  inv_p₀ :
    ((c.proc p₀).ist.invoked = [] ∧ (c.proc p₀).ist.pending = none ∧
      (c.proc p₀).ist.completed = 0 ∧ (c.proc p₀).readResp = none) ∨
    ((c.proc p₀).ist.invoked = [.write false] ∧ (c.proc p₀).ist.pending = some (.write false) ∧
      (c.proc p₀).ist.completed = 0 ∧ (c.proc p₀).readResp = none) ∨
    ((c.proc p₀).ist.invoked = [.write false] ∧ (c.proc p₀).ist.pending = none ∧
      (c.proc p₀).ist.completed = 1 ∧ (c.proc p₀).readResp = none) ∨
    ((c.proc p₀).ist.invoked = [.write false, .read] ∧ (c.proc p₀).ist.pending = some .read ∧
      (c.proc p₀).ist.completed = 1 ∧ (c.proc p₀).readResp = none) ∨
    ((c.proc p₀).ist.invoked = [.write false, .read] ∧ (c.proc p₀).ist.pending = none ∧
      (c.proc p₀).ist.completed = 2 ∧ (c.proc p₀).readResp.isSome = true)
  /-- State invariant for `p₁` (executes `write true`, then sends `"OK"` to `p₀`). -/
  inv_p₁ :
    ((c.proc p₁).ist.invoked = [] ∧ (c.proc p₁).ist.pending = none ∧
      (c.proc p₁).ist.completed = 0 ∧ (c.proc p₁).sentOK = false) ∨
    ((c.proc p₁).ist.invoked = [.write true] ∧ (c.proc p₁).ist.pending = some (.write true) ∧
      (c.proc p₁).ist.completed = 0 ∧ (c.proc p₁).sentOK = false) ∨
    ((c.proc p₁).ist.invoked = [.write true] ∧ (c.proc p₁).ist.pending = none ∧
      (c.proc p₁).ist.completed = 1 ∧ (c.proc p₁).sentOK = true)
  /-- State invariant for all helper processes other than `p₀` and `p₁`. -/
  inv_other : ∀ p, p ≠ p₀ → p ≠ p₁ →
    (c.proc p).ist.invoked = [] ∧ (c.proc p).ist.pending = none ∧ (c.proc p).ist.completed = 0
  /-- Causal `"OK"` invariant: any `"OK"` message in flight or received by `p₀` witnesses that `p₁`
  has already completed `write true`. -/
  inv_ok : ((∃ d, ⟨d, .inr ()⟩ ∈ c.msgs) ∨ (c.proc p₀).gotOK = true) →
    (c.proc p₁).ist.completed = 1
  /-- Liveness `"OK"` invariant: once `p₁` has sent `"OK"`, either `p₀` has already received it or
  `⟨p₀, .inr ()⟩` is currently in the message buffer. -/
  inv_sent : (c.proc p₁).sentOK = true →
    (c.proc p₀).gotOK = true ∨ ⟨p₀, .inr ()⟩ ∈ c.msgs

omit [DecidableEq M] in
/-- The initial configuration of `reg2w1rAlg` satisfies `Reg2W1RInv`. -/
lemma reg2w1rInv_init (I : Impl P M S (RegOp Bool) (RegResp Bool)) (p₀ p₁ : P) :
    Reg2W1RInv p₀ p₁ (reg2w1rAlg I p₀ p₁).initConfig where
  inv_p₀ := Or.inl ⟨rfl, rfl, rfl, rfl⟩
  inv_p₁ := Or.inl ⟨rfl, rfl, rfl, rfl⟩
  inv_other := fun _ _ _ => ⟨rfl, rfl, rfl⟩
  inv_ok := fun h => by
    rcases h with ⟨_, hm⟩ | h
    · cases hm
    · cases h
  inv_sent := fun h => by cases h

/-- `Reg2W1RInv` is preserved by every single transition of `reg2w1rAlg`. -/
lemma reg2w1rInv_step {I : Impl P M S (RegOp Bool) (RegResp Bool)} {p₀ p₁ : P} (hne : p₀ ≠ p₁)
    {c c' : AsyncConfig P (M ⊕ Unit) (Reg2W1RWrapState S)} {e : AsyncStep P (M ⊕ Unit)}
    (hinv : Reg2W1RInv p₀ p₁ c) (htr : (reg2w1rAlg I p₀ p₁).lts.Tr c e c') :
    Reg2W1RInv p₀ p₁ c' := by
  obtain ⟨hen, rfl⟩ := htr
  have hinv_p₀' : ((reg2w1rAlg I p₀ p₁).applyStep e c |>.proc p₀).ist.invoked = [] ∧
      ((reg2w1rAlg I p₀ p₁).applyStep e c |>.proc p₀).ist.pending = none ∧
      ((reg2w1rAlg I p₀ p₁).applyStep e c |>.proc p₀).ist.completed = 0 ∧
      ((reg2w1rAlg I p₀ p₁).applyStep e c |>.proc p₀).readResp = none ∨
      ((reg2w1rAlg I p₀ p₁).applyStep e c |>.proc p₀).ist.invoked = [.write false] ∧
      ((reg2w1rAlg I p₀ p₁).applyStep e c |>.proc p₀).ist.pending = some (.write false) ∧
      ((reg2w1rAlg I p₀ p₁).applyStep e c |>.proc p₀).ist.completed = 0 ∧
      ((reg2w1rAlg I p₀ p₁).applyStep e c |>.proc p₀).readResp = none ∨
      ((reg2w1rAlg I p₀ p₁).applyStep e c |>.proc p₀).ist.invoked = [.write false] ∧
      ((reg2w1rAlg I p₀ p₁).applyStep e c |>.proc p₀).ist.pending = none ∧
      ((reg2w1rAlg I p₀ p₁).applyStep e c |>.proc p₀).ist.completed = 1 ∧
      ((reg2w1rAlg I p₀ p₁).applyStep e c |>.proc p₀).readResp = none ∨
      ((reg2w1rAlg I p₀ p₁).applyStep e c |>.proc p₀).ist.invoked = [.write false, .read] ∧
      ((reg2w1rAlg I p₀ p₁).applyStep e c |>.proc p₀).ist.pending = some .read ∧
      ((reg2w1rAlg I p₀ p₁).applyStep e c |>.proc p₀).ist.completed = 1 ∧
      ((reg2w1rAlg I p₀ p₁).applyStep e c |>.proc p₀).readResp = none ∨
      ((reg2w1rAlg I p₀ p₁).applyStep e c |>.proc p₀).ist.invoked = [.write false, .read] ∧
      ((reg2w1rAlg I p₀ p₁).applyStep e c |>.proc p₀).ist.pending = none ∧
      ((reg2w1rAlg I p₀ p₁).applyStep e c |>.proc p₀).ist.completed = 2 ∧
      ((reg2w1rAlg I p₀ p₁).applyStep e c |>.proc p₀).readResp.isSome = true := by
    rw [AsyncSystem.applyStep_proc]
    dsimp only [reg2w1rAlg]
    by_cases h0 : e.proc = p₀
    · rw [h0, Function.update_self]
      dsimp only [reg2w1rAlgStep, regStepProc, regInvokeProc, reg2w1rNextReadResp]
      rcases hinv.inv_p₀ with ⟨hi, hp, hc, hr⟩ | ⟨hi, hp, hc, hr⟩ | ⟨hi, hp, hc, hr⟩ |
        ⟨hi, hp, hc, hr⟩ | ⟨hi, hp, hc, hr⟩
      · simp only [hi, hp, hc, hr, List.nil_append, true_and, ↓reduceIte]
        cases (I.onInvoke p₀ (I.onStep p₀ (c.proc p₀).ist.state
            (reg2w1rStripMsg e.msg)).nextState (.write false)).resp with
        | none => exact Or.inr (Or.inl (by simp))
        | some _ => exact Or.inr (Or.inr (Or.inl (by simp)))
      · simp only [hi, hp, hc, hr, List.cons_ne_nil, and_false, ↓reduceIte]
        cases (I.onStep p₀ (c.proc p₀).ist.state (reg2w1rStripMsg e.msg)).resp with
        | none =>
          simp only [reduceCtorEq, false_and, and_false, ↓reduceIte]
          exact Or.inr (Or.inl (by simp))
        | some _ =>
          cases hg : reg2w1rNextGotOK p₀ p₀ (c.proc p₀).gotOK e.msg with
          | true =>
            simp only [true_and, ↓reduceIte]
            cases (I.onInvoke p₀ (I.onStep p₀ (c.proc p₀).ist.state
                (reg2w1rStripMsg e.msg)).nextState .read).resp with
            | none => exact Or.inr (Or.inr (Or.inr (Or.inl (by simp))))
            | some _ => exact Or.inr (Or.inr (Or.inr (Or.inr (by simp))))
          | false =>
            simp only [Bool.false_eq_true, and_false, ↓reduceIte]
            exact Or.inr (Or.inr (Or.inl (by simp [hne])))
      · simp only [hi, hp, hc, hr, List.cons_ne_nil, and_false, ↓reduceIte]
        cases hg : reg2w1rNextGotOK p₀ p₀ (c.proc p₀).gotOK e.msg with
        | true =>
          simp only [true_and, ↓reduceIte]
          cases (I.onInvoke p₀ (I.onStep p₀ (c.proc p₀).ist.state
              (reg2w1rStripMsg e.msg)).nextState .read).resp with
          | none => exact Or.inr (Or.inr (Or.inr (Or.inl (by simp))))
          | some _ => exact Or.inr (Or.inr (Or.inr (Or.inr (by simp))))
        | false =>
          simp only [Bool.false_eq_true, and_false, ↓reduceIte]
          exact Or.inr (Or.inr (Or.inl (by simp [hne])))
      · simp only [hi, hp, hc, hr, List.cons_ne_nil, List.cons.injEq, and_false, false_and,
          ↓reduceIte]
        cases (I.onStep p₀ (c.proc p₀).ist.state (reg2w1rStripMsg e.msg)).resp with
        | none => exact Or.inr (Or.inr (Or.inr (Or.inl (by simp))))
        | some _ => exact Or.inr (Or.inr (Or.inr (Or.inr (by simp))))
      · obtain ⟨r, hr_eq⟩ := Option.isSome_iff_exists.mp hr
        simp only [hi, hp, hc, hr_eq, List.cons_ne_nil, List.cons.injEq, and_false, false_and,
          ↓reduceIte]
        exact Or.inr (Or.inr (Or.inr (Or.inr (by simp))))
    · rw [Function.update_of_ne (Ne.symm h0)]
      exact hinv.inv_p₀
  have hinv_p₁' : ((reg2w1rAlg I p₀ p₁).applyStep e c |>.proc p₁).ist.invoked = [] ∧
      ((reg2w1rAlg I p₀ p₁).applyStep e c |>.proc p₁).ist.pending = none ∧
      ((reg2w1rAlg I p₀ p₁).applyStep e c |>.proc p₁).ist.completed = 0 ∧
      ((reg2w1rAlg I p₀ p₁).applyStep e c |>.proc p₁).sentOK = false ∨
      ((reg2w1rAlg I p₀ p₁).applyStep e c |>.proc p₁).ist.invoked = [.write true] ∧
      ((reg2w1rAlg I p₀ p₁).applyStep e c |>.proc p₁).ist.pending = some (.write true) ∧
      ((reg2w1rAlg I p₀ p₁).applyStep e c |>.proc p₁).ist.completed = 0 ∧
      ((reg2w1rAlg I p₀ p₁).applyStep e c |>.proc p₁).sentOK = false ∨
      ((reg2w1rAlg I p₀ p₁).applyStep e c |>.proc p₁).ist.invoked = [.write true] ∧
      ((reg2w1rAlg I p₀ p₁).applyStep e c |>.proc p₁).ist.pending = none ∧
      ((reg2w1rAlg I p₀ p₁).applyStep e c |>.proc p₁).ist.completed = 1 ∧
      ((reg2w1rAlg I p₀ p₁).applyStep e c |>.proc p₁).sentOK = true := by
    rw [AsyncSystem.applyStep_proc]
    dsimp only [reg2w1rAlg]
    by_cases h1 : e.proc = p₁
    · rw [h1, Function.update_self]
      dsimp only [reg2w1rAlgStep, regStepProc, regInvokeProc]
      rcases hinv.inv_p₁ with ⟨hi, hp, hc, hs⟩ | ⟨hi, hp, hc, hs⟩ | ⟨hi, hp, hc, hs⟩
      · simp only [hi, hp, hc, hs, hne.symm, false_and, List.nil_append, true_and, ↓reduceIte]
        cases (I.onInvoke p₁ (I.onStep p₁ (c.proc p₁).ist.state
            (reg2w1rStripMsg e.msg)).nextState (.write true)).resp with
        | none =>
          simp only [Nat.zero_ne_one, ↓reduceIte]
          exact Or.inr (Or.inl (by simp))
        | some _ =>
          simp only [↓reduceIte]
          exact Or.inr (Or.inr (by simp))
      · simp only [hi, hp, hc, hs, hne.symm, false_and, List.cons_ne_nil, and_false, ↓reduceIte]
        cases (I.onStep p₁ (c.proc p₁).ist.state (reg2w1rStripMsg e.msg)).resp with
        | none =>
          simp only [Nat.zero_ne_one, and_false, ↓reduceIte]
          exact Or.inr (Or.inl (by simp))
        | some _ =>
          simp only [true_and, ↓reduceIte]
          exact Or.inr (Or.inr (by simp))
      · simp only [hi, hp, hc, hs, hne.symm, false_and, List.cons_ne_nil, Bool.true_eq_false,
          and_false, ↓reduceIte]
        exact Or.inr (Or.inr (by simp))
    · rw [Function.update_of_ne (Ne.symm h1)]
      exact hinv.inv_p₁
  have hp1_mono : (c.proc p₁).ist.completed = 1 →
      ((reg2w1rAlg I p₀ p₁).applyStep e c |>.proc p₁).ist.completed = 1 := by
    intro hc1
    rcases hinv.inv_p₁ with ⟨_, _, hc0, _⟩ | ⟨_, _, hc0, _⟩ | ⟨hi, hp, _, hs⟩
    · omega
    · omega
    · rw [AsyncSystem.applyStep_proc]
      dsimp only [reg2w1rAlg]
      by_cases h1 : e.proc = p₁
      · rw [h1, Function.update_self]
        dsimp only [reg2w1rAlgStep, regStepProc]
        simp only [hi, hp, hc1, hs, hne.symm, false_and, List.cons_ne_nil, Bool.true_eq_false,
          and_false, ↓reduceIte]
      · rw [Function.update_of_ne (Ne.symm h1)]; exact hc1
  refine ⟨hinv_p₀', hinv_p₁', ?_, ?_, ?_⟩
  · intro q hq0 hq1
    rw [AsyncSystem.applyStep_proc]
    dsimp only [reg2w1rAlg]
    by_cases hqe : q = e.proc
    · rw [hqe, Function.update_self]
      dsimp only [reg2w1rAlgStep, regStepProc]
      obtain ⟨hi, hp, hc⟩ := hinv.inv_other q hq0 hq1
      rw [← hqe]
      simp only [hq0, hq1, false_and, ↓reduceIte, hp]
      exact ⟨hi, trivial, hc⟩
    · rw [Function.update_of_ne hqe]
      exact hinv.inv_other q hq0 hq1
  · rintro (⟨d, hmem⟩ | hgot)
    · rw [AsyncSystem.applyStep_msgs] at hmem
      dsimp only [reg2w1rAlg] at hmem
      have hsplit : (⟨d, .inr ()⟩ : Msg P (M ⊕ Unit)) ∈ c.msgs ∨
          (⟨d, .inr ()⟩ : Msg P (M ⊕ Unit)) ∈
            (reg2w1rAlgStep I p₀ p₁ e.proc (c.proc e.proc) e.msg).2 := by
        cases hm : e.msg with
        | none =>
          rw [hm] at hmem
          exact Multiset.mem_add.mp hmem
        | some b =>
          rw [hm] at hmem
          rcases Multiset.mem_add.mp hmem with h1 | h2
          · exact Or.inl (Multiset.mem_of_mem_erase h1)
          · exact Or.inr h2
      rcases hsplit with hmem_c | hout
      · exact hp1_mono (hinv.inv_ok (Or.inl ⟨d, hmem_c⟩))
      · dsimp only [reg2w1rAlgStep] at hout
        split_ifs at hout with hb1 hb2 hb3 hc1 hb4
        · exact False.elim (not_mem_liftMsgs_inr hout)
        · exact False.elim (not_mem_liftMsgs_inr hout)
        · rw [AsyncSystem.applyStep_proc]
          dsimp only [reg2w1rAlg]
          rw [hb3.1, Function.update_self]
          dsimp only [reg2w1rAlgStep]
          have hi1 : (c.proc p₁).ist.invoked = [] := hb3.1 ▸ hb3.2
          have hc1' : (regInvokeProc I p₁ (regStepProc I p₁ (c.proc p₁).ist
              (reg2w1rStripMsg e.msg)) (.write true)).completed = 1 := hb3.1 ▸ hc1
          simp only [hne.symm, false_and, hi1, true_and, hc1', ↓reduceIte]
        · exact False.elim (not_mem_liftMsgs_inr hout)
        · rw [AsyncSystem.applyStep_proc]
          dsimp only [reg2w1rAlg]
          rw [hb4.1, Function.update_self]
          dsimp only [reg2w1rAlgStep]
          have hi1 : (c.proc p₁).ist.invoked = [.write true] := hb4.1 ▸ hb4.2.1
          have hs1 : (c.proc p₁).sentOK = false := hb4.1 ▸ hb4.2.2.1
          have hc1' : (regStepProc I p₁ (c.proc p₁).ist (reg2w1rStripMsg e.msg)).completed = 1 :=
            hb4.1 ▸ hb4.2.2.2
          simp only [hne.symm, false_and, hi1, List.cons_ne_nil, and_false, hs1, hc1', true_and,
            ↓reduceIte]
        · exact False.elim (not_mem_liftMsgs_inr hout)
    · rw [AsyncSystem.applyStep_proc] at hgot
      dsimp only [reg2w1rAlg] at hgot
      by_cases h0 : e.proc = p₀
      · rw [h0, Function.update_self] at hgot
        dsimp only [reg2w1rAlgStep] at hgot
        have hgot' : reg2w1rNextGotOK p₀ p₀ (c.proc p₀).gotOK e.msg = true := by
          split_ifs at hgot <;> exact hgot
        dsimp only [reg2w1rNextGotOK] at hgot'
        cases hm : e.msg with
        | none => rw [hm] at hgot'; exact hp1_mono (hinv.inv_ok (Or.inr hgot'))
        | some b =>
          cases b with
          | inl _ => rw [hm] at hgot'; exact hp1_mono (hinv.inv_ok (Or.inr hgot'))
          | inr u =>
            cases u
            have hmem : (⟨p₀, .inr ()⟩ : Msg P (M ⊕ Unit)) ∈ c.msgs := h0 ▸ hen (.inr ()) hm
            exact hp1_mono (hinv.inv_ok (Or.inl ⟨p₀, hmem⟩))
      · rw [Function.update_of_ne (Ne.symm h0)] at hgot
        exact hp1_mono (hinv.inv_ok (Or.inr hgot))
  · intro hsent'
    by_cases hsent_old : (c.proc p₁).sentOK = true
    · rcases hinv.inv_sent hsent_old with hgot_old | hmem_old
      · left
        rw [AsyncSystem.applyStep_proc]
        dsimp only [reg2w1rAlg]
        by_cases h0 : e.proc = p₀
        · rw [h0, Function.update_self]
          dsimp only [reg2w1rAlgStep]
          have hg1 : reg2w1rNextGotOK p₀ p₀ (c.proc p₀).gotOK e.msg = true := by
            dsimp only [reg2w1rNextGotOK]
            cases e.msg with
            | none => exact hgot_old
            | some b => cases b <;> simp [hgot_old]
          split_ifs <;> exact hg1
        · rw [Function.update_of_ne (Ne.symm h0)]; exact hgot_old
      · by_cases hconsume : e = ⟨p₀, some (.inr ())⟩
        · left
          subst hconsume
          rw [AsyncSystem.applyStep_proc_self]
          dsimp only [reg2w1rAlg, reg2w1rAlgStep]
          split_ifs <;> simp [reg2w1rNextGotOK]
        · right
          rw [AsyncSystem.applyStep_msgs]
          cases hm : e.msg with
          | none => exact Multiset.mem_add.mpr (Or.inl hmem_old)
          | some b =>
            have hne_msg : (⟨p₀, .inr ()⟩ : Msg P (M ⊕ Unit)) ≠ ⟨e.proc, b⟩ := by
              intro heq; apply hconsume
              cases e with
              | mk ep em =>
                dsimp only at hm heq
                subst hm
                injection heq with h1 h2
                rw [h1, h2]
            exact Multiset.mem_add.mpr (Or.inl ((Multiset.mem_erase_of_ne hne_msg).mpr hmem_old))
    · right
      have h1 : e.proc = p₁ := by
        by_contra hne1
        rw [AsyncSystem.applyStep_proc_ne _ e c (Ne.symm hne1)] at hsent'
        exact hsent_old hsent'
      rw [AsyncSystem.applyStep_proc] at hsent'
      rw [AsyncSystem.applyStep_msgs]
      dsimp only [reg2w1rAlg] at hsent' ⊢
      rw [h1, Function.update_self] at hsent'
      have hout_mem : (⟨p₀, .inr ()⟩ : Msg P (M ⊕ Unit)) ∈
          (reg2w1rAlgStep I p₀ p₁ e.proc (c.proc e.proc) e.msg).2 := by
        rw [h1]
        dsimp only [reg2w1rAlgStep] at hsent' ⊢
        simp only [hne.symm, false_and, ↓reduceIte] at hsent' ⊢
        by_cases hb3 : (c.proc p₁).ist.invoked = []
        · simp only [hb3, true_and, ↓reduceIte] at hsent' ⊢
          by_cases hc1 : (regInvokeProc I p₁ (regStepProc I p₁ (c.proc p₁).ist
              (reg2w1rStripMsg e.msg)) (.write true)).completed = 1
          · simp only [hc1, ↓reduceIte]; exact Multiset.mem_add.mpr (Or.inr (by simp))
          · simp only [hc1, ↓reduceIte] at hsent'; exact absurd hsent' hsent_old
        · simp only [hb3, and_false, ↓reduceIte] at hsent' ⊢
          by_cases hb4 : (c.proc p₁).ist.invoked = [.write true] ∧ (c.proc p₁).sentOK = false ∧
              (regStepProc I p₁ (c.proc p₁).ist (reg2w1rStripMsg e.msg)).completed = 1
          · simp only [hb4, true_and, ↓reduceIte]; exact Multiset.mem_add.mpr (Or.inr (by simp))
          · simp only [hb4, true_and, ↓reduceIte] at hsent'; exact absurd hsent' hsent_old
      cases hm : e.msg with
      | none => rw [hm] at hout_mem; exact Multiset.mem_add.mpr (Or.inr hout_mem)
      | some _ => rw [hm] at hout_mem; exact Multiset.mem_add.mpr (Or.inr hout_mem)

/-- `Reg2W1RInv` is preserved by multi-step transitions of `reg2w1rAlg`. -/
lemma reg2w1rInv_mTr {I : Impl P M S (RegOp Bool) (RegResp Bool)} {p₀ p₁ : P} (hne : p₀ ≠ p₁)
    {c c' : AsyncConfig P (M ⊕ Unit) (Reg2W1RWrapState S)} {xs : List (AsyncStep P (M ⊕ Unit))}
    (hinv : Reg2W1RInv p₀ p₁ c) (hmtr : (reg2w1rAlg I p₀ p₁).lts.MTr c xs c') :
    Reg2W1RInv p₀ p₁ c' := by
  induction hmtr with
  | refl => exact hinv
  | stepL htr _ ih => exact ih (reg2w1rInv_step hne hinv htr)

/-- Every reachable configuration of `reg2w1rAlg` satisfies `Reg2W1RInv`. -/
lemma reg2w1rInv_of_reachable {I : Impl P M S (RegOp Bool) (RegResp Bool)} {p₀ p₁ : P}
    (hne : p₀ ≠ p₁) {c : AsyncConfig P (M ⊕ Unit) (Reg2W1RWrapState S)}
    (hr : (reg2w1rAlg I p₀ p₁).Reachable c) : Reg2W1RInv p₀ p₁ c := by
  obtain ⟨xs, hmtr⟩ := hr
  exact reg2w1rInv_mTr hne (reg2w1rInv_init I p₀ p₁) hmtr

/-- Unconditional write-once stability of `(c.proc p₀).readResp`. -/
lemma reg2w1rReadResp_stable {I : Impl P M S (RegOp Bool) (RegResp Bool)} {p₀ p₁ : P}
    {c₁ c₂ : AsyncConfig P (M ⊕ Unit) (Reg2W1RWrapState S)} {xs : List (AsyncStep P (M ⊕ Unit))}
    {r : RegResp Bool} (hmtr : (reg2w1rAlg I p₀ p₁).lts.MTr c₁ xs c₂)
    (hr : (c₁.proc p₀).readResp = some r) :
    (c₂.proc p₀).readResp = some r := by
  induction hmtr with
  | refl => exact hr
  | @stepL s₁ e s₂ es s₃ htr _ ih =>
    obtain ⟨_, rfl⟩ := htr
    apply ih
    rw [AsyncSystem.applyStep_proc]
    dsimp only [reg2w1rAlg]
    by_cases h0 : e.proc = p₀
    · rw [h0, Function.update_self]
      dsimp only [reg2w1rAlgStep, reg2w1rNextReadResp]
      rw [hr]
      split_ifs <;> rfl
    · rw [Function.update_of_ne (Ne.symm h0)]
      exact hr

/-- Unconditional write-once stability of `reg2w1rOutcome p₀`. -/
lemma reg2w1rOutcome_stable {I : Impl P M S (RegOp Bool) (RegResp Bool)} {p₀ p₁ : P}
    {c₁ c₂ : AsyncConfig P (M ⊕ Unit) (Reg2W1RWrapState S)} {xs : List (AsyncStep P (M ⊕ Unit))}
    {v : Bool} (hmtr : (reg2w1rAlg I p₀ p₁).lts.MTr c₁ xs c₂)
    (hout : reg2w1rOutcome p₀ c₁ = some v) :
    reg2w1rOutcome p₀ c₂ = some v := by
  cases hr0 : (c₁.proc p₀).readResp with
  | none => simp [reg2w1rOutcome, hr0] at hout
  | some r =>
    have hfin := reg2w1rReadResp_stable hmtr hr0
    simpa [reg2w1rOutcome, hr0, hfin] using hout

/-- Unconditional write-once stability of `(c.proc p₀).gotOK`. -/
lemma reg2w1rGotOK_stable {I : Impl P M S (RegOp Bool) (RegResp Bool)} {p₀ p₁ : P}
    {c₁ c₂ : AsyncConfig P (M ⊕ Unit) (Reg2W1RWrapState S)} {xs : List (AsyncStep P (M ⊕ Unit))}
    (hmtr : (reg2w1rAlg I p₀ p₁).lts.MTr c₁ xs c₂) (hg : (c₁.proc p₀).gotOK = true) :
    (c₂.proc p₀).gotOK = true := by
  induction hmtr with
  | refl => exact hg
  | @stepL s₁ e s₂ es s₃ htr _ ih =>
    obtain ⟨_, rfl⟩ := htr
    apply ih
    rw [AsyncSystem.applyStep_proc]
    dsimp only [reg2w1rAlg]
    by_cases h0 : e.proc = p₀
    · rw [h0, Function.update_self]
      dsimp only [reg2w1rAlgStep]
      have hg1 : reg2w1rNextGotOK p₀ p₀ (s₁.proc p₀).gotOK e.msg = true := by
        dsimp only [reg2w1rNextGotOK]
        cases e.msg with
        | none => exact hg
        | some b => cases b <;> simp [hg]
      split_ifs <;> exact hg1
    · rw [Function.update_of_ne (Ne.symm h0)]; exact hg

/-- If process `q` takes no steps in `xs`, its local state is unchanged. -/
lemma reg2w1r_proc_eq_of_not_step {I : Impl P M S (RegOp Bool) (RegResp Bool)} {p₀ p₁ : P}
    {c c' : AsyncConfig P (M ⊕ Unit) (Reg2W1RWrapState S)} {xs : List (AsyncStep P (M ⊕ Unit))}
    {q : P} (hfree : ∀ e ∈ xs, e.proc ≠ q) (hmtr : (reg2w1rAlg I p₀ p₁).lts.MTr c xs c') :
    c'.proc q = c.proc q := by
  induction hmtr with
  | refl => rfl
  | @stepL s₁ e s₂ es s₃ htr _ ih =>
    have he_ne : e.proc ≠ q := hfree e List.mem_cons_self
    obtain ⟨_, rfl⟩ := htr
    have hstep : ((reg2w1rAlg I p₀ p₁).applyStep e s₁).proc q = s₁.proc q :=
      AsyncSystem.applyStep_proc_ne _ e s₁ (Ne.symm he_ne)
    exact (ih (fun x hx => hfree x (List.mem_cons_of_mem _ hx))).trans hstep

/-- After `q ∈ {p₀, p₁}` takes a step in `reg2w1rAlg`, `(c'.proc q).ist.invoked ≠ []`. -/
lemma reg2w1r_invoked_ne_nil_after_step {I : Impl P M S (RegOp Bool) (RegResp Bool)} {p₀ p₁ : P}
    (hne : p₀ ≠ p₁) {c c' : AsyncConfig P (M ⊕ Unit) (Reg2W1RWrapState S)}
    {e : AsyncStep P (M ⊕ Unit)} (htr : (reg2w1rAlg I p₀ p₁).lts.Tr c e c')
    (hq : e.proc = p₀ ∨ e.proc = p₁) :
    (c'.proc e.proc).ist.invoked ≠ [] := by
  cases e with
  | mk ep em =>
    obtain ⟨_, rfl⟩ := htr
    rw [AsyncSystem.applyStep_proc_self]
    dsimp only [reg2w1rAlg, reg2w1rAlgStep, regInvokeProc] at hq ⊢
    rcases hq with rfl | rfl
    · by_cases hi : (c.proc ep).ist.invoked = []
      · simp only [hi, true_and, ↓reduceIte]
        cases (I.onInvoke ep (regStepProc I ep (c.proc ep).ist
          (reg2w1rStripMsg em)).state (.write false)).resp <;> simp
      · simp only [hi, hne, false_and, and_false, ↓reduceIte]
        split_ifs
        · cases (I.onInvoke ep _ .read).resp <;> simp
        · rw [regStepProc_invoked]; exact hi
    · by_cases hi : (c.proc ep).ist.invoked = []
      · simp only [hi, hne.symm, false_and, true_and, ↓reduceIte]
        split_ifs <;>
          cases (I.onInvoke ep (regStepProc I ep (c.proc ep).ist
            (reg2w1rStripMsg em)).state (.write true)).resp <;> simp
      · simp only [hi, hne.symm, false_and, and_false, ↓reduceIte]
        split_ifs <;> rw [regStepProc_invoked] <;> exact hi

/-- Once `(c.proc q).ist.invoked ≠ []`, it remains nonempty across all subsequent transitions. -/
lemma reg2w1r_invoked_ne_nil_stable {I : Impl P M S (RegOp Bool) (RegResp Bool)} {p₀ p₁ : P}
    {c₁ c₂ : AsyncConfig P (M ⊕ Unit) (Reg2W1RWrapState S)} {xs : List (AsyncStep P (M ⊕ Unit))}
    {q : P} (hmtr : (reg2w1rAlg I p₀ p₁).lts.MTr c₁ xs c₂) (hne : (c₁.proc q).ist.invoked ≠ []) :
    (c₂.proc q).ist.invoked ≠ [] := by
  induction hmtr with
  | refl => exact hne
  | @stepL s₁ e s₂ es s₃ htr _ ih =>
    obtain ⟨_, rfl⟩ := htr
    apply ih
    rw [AsyncSystem.applyStep_proc]
    dsimp only [reg2w1rAlg]
    by_cases hqe : q = e.proc
    · rw [hqe, Function.update_self]
      dsimp only [reg2w1rAlgStep, regInvokeProc]
      have hne' : (s₁.proc e.proc).ist.invoked ≠ [] := hqe ▸ hne
      simp only [hne', and_false, ↓reduceIte]
      split_ifs
      · cases (I.onInvoke p₀ _ .read).resp <;> simp
      · rw [regStepProc_invoked]; exact hne'
      · rw [regStepProc_invoked]; exact hne'
    · rw [Function.update_of_ne hqe]; exact hne

/-- A single transition of `reg2w1rAlg` projects to a 1- or 2-step `MTr` of `I`. -/
lemma reg2w1rProjectStep_mTr {I : Impl P M S (RegOp Bool) (RegResp Bool)} {p₀ p₁ : P}
    (hne : p₀ ≠ p₁) {c c' : AsyncConfig P (M ⊕ Unit) (Reg2W1RWrapState S)}
    {e : AsyncStep P (M ⊕ Unit)} (hinv : Reg2W1RInv p₀ p₁ c)
    (htr : (reg2w1rAlg I p₀ p₁).lts.Tr c e c') :
    (I.lts (reg2w1rCanInvoke p₀ p₁)).MTr (reg2w1rProjectConfig c)
      (reg2w1rProjectStep I p₀ p₁ c e) (reg2w1rProjectConfig c') := by
  obtain ⟨hen, rfl⟩ := htr
  cases e with
  | mk ep em =>
    have hstep1 : (I.lts (reg2w1rCanInvoke p₀ p₁)).Tr (reg2w1rProjectConfig c)
        (.step ep (reg2w1rStripMsg em)) (I.doStep ep (reg2w1rStripMsg em)
          (reg2w1rProjectConfig c)) := by
      refine ⟨?_, rfl⟩
      intro m hm
      cases em with
      | none => cases hm
      | some b =>
        cases b with
        | inr u => cases hm
        | inl m' =>
          injection hm with hmm
          subst hmm
          have hmem := hen (.inl m') rfl
          exact mem_reg2w1rProjectMsgs.mpr hmem
    dsimp only [reg2w1rProjectStep]
    by_cases h0 : ep = p₀ ∧ (c.proc ep).ist.invoked = []
    · obtain ⟨rfl, hinv0⟩ := h0
      simp only [hinv0, true_and, ↓reduceIte]
      have hpend0 : (c.proc ep).ist.pending = none := by
        rcases hinv.inv_p₀ with ⟨_, hp, _, _⟩ | ⟨hi, _, _, _⟩ | ⟨hi, _, _, _⟩ |
          ⟨hi, _, _, _⟩ | ⟨hi, _, _, _⟩
        · exact hp
        · rw [hinv0] at hi; cases hi
        · rw [hinv0] at hi; cases hi
        · rw [hinv0] at hi; cases hi
        · rw [hinv0] at hi; cases hi
      have hinv2 : (I.lts (reg2w1rCanInvoke ep p₁)).Tr
          (I.doStep ep (reg2w1rStripMsg em) (reg2w1rProjectConfig c)) (.invoke ep (.write false))
          (reg2w1rProjectConfig ((reg2w1rAlg I ep p₁).applyStep ⟨ep, em⟩ c)) := by
        refine ⟨?_, ?_, ?_⟩
        · rw [Impl.doStep_proc_self, reg2w1rProjectConfig_proc, hpend0]
        · right; exact ⟨Or.inl rfl, rfl⟩
        · ext1
          · rw [reg2w1rProjectConfig_msgs, Impl.doInvoke_msgs, Impl.doStep_proc_self,
              reg2w1rProjectConfig_proc, hpend0, AsyncSystem.applyStep_msgs]
            dsimp only [reg2w1rAlg, reg2w1rAlgStep, regStepProc]
            simp only [hinv0, hpend0, true_and, ↓reduceIte, reg2w1rProjectMsgs_add,
              reg2w1rProjectMsgs_lift, reg2w1rProjectMsgs_doStep, add_assoc]
            cases em <;> rfl
          · funext q
            rw [reg2w1rProjectConfig_proc, AsyncSystem.applyStep_proc]
            dsimp only [reg2w1rAlg, reg2w1rAlgStep, regStepProc, regInvokeProc]
            simp only [hinv0, hpend0, true_and, ↓reduceIte]
            by_cases hqp : q = ep
            · subst hqp
              simp only [Function.update_self, Impl.doInvoke_proc_self, Impl.doStep_proc_self,
                reg2w1rProjectConfig_proc, hpend0, hinv0]
              cases (I.onInvoke q (I.onStep q (c.proc q).ist.state
                (reg2w1rStripMsg em)).nextState (.write false)).resp <;> rfl
            · simp [hqp]
      exact LTS.MTr.stepL hstep1 (LTS.MTr.single _ hinv2)
    · simp only [h0, ↓reduceIte]
      by_cases h0r : ep = p₀ ∧ (c.proc ep).ist.invoked = [.write false] ∧
          (regStepProc I ep (c.proc ep).ist (reg2w1rStripMsg em)).pending = none ∧
          reg2w1rNextGotOK p₀ ep (c.proc ep).gotOK em = true
      · obtain ⟨rfl, hinv0, hpend1, hgot1⟩ := h0r
        simp only [hinv0, hpend1, hgot1, true_and, ↓reduceIte]
        have hstep_proc : (I.doStep ep (reg2w1rStripMsg em) (reg2w1rProjectConfig c)).proc ep =
            regStepProc I ep (c.proc ep).ist (reg2w1rStripMsg em) := by
          rw [Impl.doStep_proc_self, reg2w1rProjectConfig_proc]
          dsimp only [regStepProc]
          cases (c.proc ep).ist.pending <;>
            cases (I.onStep ep (c.proc ep).ist.state (reg2w1rStripMsg em)).resp <;> rfl
        have hinv2 : (I.lts (reg2w1rCanInvoke ep p₁)).Tr
            (I.doStep ep (reg2w1rStripMsg em) (reg2w1rProjectConfig c)) (.invoke ep .read)
            (reg2w1rProjectConfig ((reg2w1rAlg I ep p₁).applyStep ⟨ep, em⟩ c)) := by
          refine ⟨by rw [hstep_proc]; exact hpend1, Or.inl ⟨rfl, rfl⟩, ?_⟩
          ext1
          · rw [reg2w1rProjectConfig_msgs, Impl.doInvoke_msgs, hstep_proc,
              AsyncSystem.applyStep_msgs]
            dsimp only [reg2w1rAlg, reg2w1rAlgStep]
            simp only [hinv0, hpend1, hgot1, List.cons_ne_nil, and_false, true_and, ↓reduceIte,
              reg2w1rProjectMsgs_add, reg2w1rProjectMsgs_lift, reg2w1rProjectMsgs_doStep, add_assoc]
            cases em <;> rfl
          · funext q
            rw [reg2w1rProjectConfig_proc, AsyncSystem.applyStep_proc]
            dsimp only [reg2w1rAlg, reg2w1rAlgStep, regInvokeProc]
            simp only [hinv0, hpend1, hgot1, List.cons_ne_nil, and_false, true_and, ↓reduceIte]
            by_cases hqp : q = ep
            · subst hqp
              rw [Function.update_self, Impl.doInvoke_proc_self, hstep_proc]
              cases (I.onInvoke q (regStepProc I q (c.proc q).ist
                (reg2w1rStripMsg em)).state .read).resp <;> rfl
            · simp [hqp]
        exact LTS.MTr.stepL hstep1 (LTS.MTr.single _ hinv2)
      · simp only [h0r, ↓reduceIte]
        by_cases h1 : ep = p₁ ∧ (c.proc ep).ist.invoked = []
        · obtain ⟨rfl, hinv1⟩ := h1
          simp only [hinv1, true_and, ↓reduceIte]
          have hpend1 : (c.proc ep).ist.pending = none := by
            rcases hinv.inv_p₁ with ⟨_, hp, _, _⟩ | ⟨hi, _, _, _⟩ | ⟨hi, _, _, _⟩
            · exact hp
            · rw [hinv1] at hi; cases hi
            · rw [hinv1] at hi; cases hi
          have hinv2 : (I.lts (reg2w1rCanInvoke p₀ ep)).Tr
              (I.doStep ep (reg2w1rStripMsg em) (reg2w1rProjectConfig c))
              (.invoke ep (.write true))
              (reg2w1rProjectConfig ((reg2w1rAlg I p₀ ep).applyStep ⟨ep, em⟩ c)) := by
            refine ⟨?_, ?_, ?_⟩
            · rw [Impl.doStep_proc_self, reg2w1rProjectConfig_proc, hpend1]
            · right; exact ⟨Or.inr rfl, rfl⟩
            · ext1
              · rw [reg2w1rProjectConfig_msgs, Impl.doInvoke_msgs, Impl.doStep_proc_self,
                  reg2w1rProjectConfig_proc, hpend1, AsyncSystem.applyStep_msgs]
                dsimp only [reg2w1rAlg, reg2w1rAlgStep, regStepProc]
                simp only [hinv1, hpend1, hne.symm, false_and, true_and, ↓reduceIte]
                split_ifs <;>
                  (simp only [reg2w1rProjectMsgs_add, reg2w1rProjectMsgs_lift,
                    reg2w1rProjectMsgs_singleton_ok, add_zero, reg2w1rProjectMsgs_doStep,
                    add_assoc]; cases em <;> rfl)
              · funext q
                rw [reg2w1rProjectConfig_proc, AsyncSystem.applyStep_proc]
                dsimp only [reg2w1rAlg, reg2w1rAlgStep, regStepProc, regInvokeProc]
                simp only [hinv1, hpend1, hne.symm, false_and, true_and, ↓reduceIte]
                by_cases hqp : q = ep
                · subst hqp
                  simp only [Function.update_self, Impl.doInvoke_proc_self, Impl.doStep_proc_self,
                    reg2w1rProjectConfig_proc, hpend1, hinv1]
                  split_ifs <;>
                    cases (I.onInvoke q (I.onStep q (c.proc q).ist.state
                      (reg2w1rStripMsg em)).nextState (.write true)).resp <;> rfl
                · split_ifs <;> simp [hqp]
          exact LTS.MTr.stepL hstep1 (LTS.MTr.single _ hinv2)
        · simp only [h1, ↓reduceIte]
          have heq : I.doStep ep (reg2w1rStripMsg em) (reg2w1rProjectConfig c) =
              reg2w1rProjectConfig ((reg2w1rAlg I p₀ p₁).applyStep ⟨ep, em⟩ c) := by
            ext1
            · rw [reg2w1rProjectConfig_msgs, AsyncSystem.applyStep_msgs]
              dsimp only [reg2w1rAlg, reg2w1rAlgStep]
              simp only [h0, h0r, h1, ↓reduceIte]
              split_ifs <;>
                (simp only [reg2w1rProjectMsgs_add, reg2w1rProjectMsgs_lift,
                  reg2w1rProjectMsgs_singleton_ok, add_zero, reg2w1rProjectMsgs_doStep];
                 cases em <;> rfl)
            · funext q
              rw [reg2w1rProjectConfig_proc, AsyncSystem.applyStep_proc]
              dsimp only [reg2w1rAlg, reg2w1rAlgStep]
              simp only [h0, h0r, h1, ↓reduceIte]
              by_cases hqe : q = ep
              · subst hqe
                rw [Function.update_self, Impl.doStep_proc_self, reg2w1rProjectConfig_proc]
                split_ifs <;>
                  (dsimp only [regStepProc];
                   cases (c.proc q).ist.pending <;>
                   cases (I.onStep q (c.proc q).ist.state (reg2w1rStripMsg em)).resp <;> rfl)
              · split_ifs <;> simp [hqe]
          rw [← heq]
          exact LTS.MTr.single _ hstep1

/-- A finite execution of `reg2w1rAlg` projects to a finite execution of `I`. -/
lemma reg2w1rProjectHist_mTr {I : Impl P M S (RegOp Bool) (RegResp Bool)} {p₀ p₁ : P}
    (hne : p₀ ≠ p₁) {c c' : AsyncConfig P (M ⊕ Unit) (Reg2W1RWrapState S)}
    {xs : List (AsyncStep P (M ⊕ Unit))} (hinv : Reg2W1RInv p₀ p₁ c)
    (hmtr : (reg2w1rAlg I p₀ p₁).lts.MTr c xs c') :
    (I.lts (reg2w1rCanInvoke p₀ p₁)).MTr (reg2w1rProjectConfig c)
      (reg2w1rProjectHist I p₀ p₁ c xs) (reg2w1rProjectConfig c') := by
  induction hmtr with
  | refl => exact LTS.MTr.refl
  | stepL htr _ ih =>
    obtain ⟨hen, rfl⟩ := htr
    exact LTS.MTr.comp _ (reg2w1rProjectStep_mTr hne hinv ⟨hen, rfl⟩)
      (ih (reg2w1rInv_step hne hinv ⟨hen, rfl⟩))

/-- Projection of concatenated Algorithm-`A` histories distributes over append. -/
lemma reg2w1rProjectHist_append {I : Impl P M S (RegOp Bool) (RegResp Bool)} {p₀ p₁ : P}
    {c c₁ c₂ : AsyncConfig P (M ⊕ Unit) (Reg2W1RWrapState S)}
    {xs ys : List (AsyncStep P (M ⊕ Unit))}
    (h₁ : (reg2w1rAlg I p₀ p₁).lts.MTr c xs c₁)
    (h₂ : (reg2w1rAlg I p₀ p₁).lts.MTr c₁ ys c₂) :
    reg2w1rProjectHist I p₀ p₁ c (xs ++ ys) =
      reg2w1rProjectHist I p₀ p₁ c xs ++ reg2w1rProjectHist I p₀ p₁ c₁ ys := by
  induction h₁ with
  | refl => rfl
  | stepL htr _ ih =>
    obtain ⟨_, rfl⟩ := htr
    simp only [List.cons_append, reg2w1rProjectHist, List.append_assoc, ih h₂]

/-- Project an infinite execution of `reg2w1rAlg` onto an infinite execution of `I`. -/
lemma reg2w1rProject_omega {I : Impl P M S (RegOp Bool) (RegResp Bool)} {p₀ p₁ : P}
    (hne : p₀ ≠ p₁) {c₀ : AsyncConfig P (M ⊕ Unit) (Reg2W1RWrapState S)}
    {ss : ωSequence (AsyncConfig P (M ⊕ Unit) (Reg2W1RWrapState S))}
    {xs : ωSequence (AsyncStep P (M ⊕ Unit))}
    (hinv0 : Reg2W1RInv p₀ p₁ c₀) (h0 : ss 0 = c₀)
    (homega : (reg2w1rAlg I p₀ p₁).lts.OmegaExecution ss xs) :
    ∃ (ssI : ωSequence (ImplConfig P M S (RegOp Bool)))
      (xsI : ωSequence (ImplAction P M (RegOp Bool))) (cum : ℕ → ℕ),
      ssI 0 = reg2w1rProjectConfig c₀ ∧
      (I.lts (reg2w1rCanInvoke p₀ p₁)).OmegaExecution ssI xsI ∧
      StrictMono cum ∧ cum 0 = 0 ∧
      (∀ k, ssI (cum k) = reg2w1rProjectConfig (ss k)) ∧
      (∀ q : P, Impl.Correct q xsI ↔ AsyncCorrect q xs) ∧
      (AsyncReliable ss xs → Impl.Reliable ssI xsI) := by
  have : Inhabited (ImplAction P M (RegOp Bool)) := ⟨.step p₀ none⟩
  have hinv : ∀ k, Reg2W1RInv p₀ p₁ (ss k) := fun k => by
    induction k with
    | zero => rw [h0]; exact hinv0
    | succ k ih => exact reg2w1rInv_step hne ih (homega k)
  let segs : ωSequence (List (ImplAction P M (RegOp Bool))) :=
    ωSequence.mk fun k => reg2w1rProjectStep I p₀ p₁ (ss k) (xs k)
  have hsegs_eq : ∀ k, segs k = reg2w1rProjectStep I p₀ p₁ (ss k) (xs k) := fun _ => rfl
  have hpos : ∀ k, 0 < (segs k).length := fun k => by
    rw [hsegs_eq k]; dsimp only [reg2w1rProjectStep]; split_ifs <;> simp
  have hmtr : ∀ k, (I.lts (reg2w1rCanInvoke p₀ p₁)).MTr (reg2w1rProjectConfig (ss k)) (segs k)
      (reg2w1rProjectConfig (ss (k + 1))) := fun k =>
    reg2w1rProjectStep_mTr hne (hinv k) (homega k)
  have hhead : ∀ k, (segs k)[0]'(hpos k) =
      .step (xs k).proc (reg2w1rStripMsg (xs k).msg) := fun k => by
    have h := hsegs_eq k
    dsimp only [reg2w1rProjectStep] at h
    split_ifs at h <;> simp [h]
  have hproc_seg : ∀ k a, a ∈ segs k → a.proc = (xs k).proc := by
    intro k a ha
    rw [hsegs_eq k] at ha
    dsimp only [reg2w1rProjectStep] at ha
    split_ifs at ha with h0' h0r' h1'
    · rcases List.mem_cons.mp ha with rfl | h'
      · rfl
      · rw [List.mem_singleton.mp h']; exact h0'.1.symm
    · rcases List.mem_cons.mp ha with rfl | h'
      · rfl
      · rw [List.mem_singleton.mp h']; exact h0r'.1.symm
    · rcases List.mem_cons.mp ha with rfl | h'
      · rfl
      · rw [List.mem_singleton.mp h']; exact h1'.1.symm
    · rw [List.mem_singleton.mp ha]; rfl
  obtain ⟨ssI, homegaI, hcum⟩ :=
    LTS.OmegaExecution.flatten_mTr
      (ts := ωSequence.mk (fun k => reg2w1rProjectConfig (ss k))) hmtr hpos
  have hmono : StrictMono segs.cumLen := ωSequence.cumLen_strictMono hpos
  have hcorr_iff : ∀ q : P, Impl.Correct q segs.flatten ↔ AsyncCorrect q xs := by
    intro q
    constructor
    · intro hcorr k
      obtain ⟨j, hj, hjp⟩ := hcorr (segs.cumLen k)
      set n := Nat.segment segs.cumLen j
      have hlb : segs.cumLen n ≤ j := Nat.segment_lower_bound hmono ωSequence.cumLen_zero j
      have hub : j < segs.cumLen (n + 1) := Nat.segment_upper_bound hmono ωSequence.cumLen_zero j
      have hsucc := ωSequence.cumLen_succ (ls := segs) n
      have hr : j - segs.cumLen n < (segs n).length := by omega
      have hjeq : j = segs.cumLen n + (j - segs.cumLen n) := by omega
      have hflat : segs.flatten j = (segs n)[j - segs.cumLen n]'hr := by
        conv_lhs => rw [hjeq]
        exact ωSequence.flatten_get_add _ hr hpos
      have hn_ge : k ≤ n := by
        by_contra hlt
        push Not at hlt
        have : segs.cumLen (n + 1) ≤ segs.cumLen k := hmono.monotone (by omega)
        omega
      refine ⟨n, hn_ge, ?_⟩
      rw [← hjp, hflat]
      exact (hproc_seg n _ (List.getElem_mem hr)).symm
    · intro hcorr k
      obtain ⟨n, hn, hnp⟩ := hcorr k
      refine ⟨segs.cumLen n, le_trans hn (hmono.id_le n), ?_⟩
      have h0' : segs.flatten (segs.cumLen n) = (segs n)[0]'(hpos n) := by
        simpa only [Nat.add_zero] using
          ωSequence.flatten_get_add (ls := segs) (n := n) (hpos n) hpos
      rw [h0', hhead n]
      exact hnp
  refine ⟨ssI, segs.flatten, segs.cumLen, ?_, homegaI, hmono, ωSequence.cumLen_zero,
    hcum, hcorr_iff, ?_⟩
  · have h := hcum 0
    simpa only [ωSequence.cumLen_zero] using h.trans (congrArg reg2w1rProjectConfig h0)
  · intro hrel m k hm hcorrI
    by_cases hhit : ∃ j, k ≤ j ∧ j < segs.cumLen (k + 1) ∧
        segs.flatten j = .step m.dest (some m.body)
    · obtain ⟨j, hj, _, hjeq⟩ := hhit; exact ⟨j, hj, hjeq⟩
    · have hk_le : k ≤ segs.cumLen (k + 1) := le_trans (Nat.le_succ k) (hmono.id_le (k + 1))
      have hm_at : m ∈ (ssI (segs.cumLen (k + 1))).msgs := by
        have hpres : ∀ d, k + d ≤ segs.cumLen (k + 1) → m ∈ (ssI (k + d)).msgs := by
          intro d
          induction d with
          | zero => intro _; simpa using hm
          | succ d ih =>
            intro hle
            have hm' := ih (by omega)
            have htr := homegaI (k + d)
            have hne_del : segs.flatten (k + d) ≠ .step m.dest (some m.body) :=
              fun heq => hhit ⟨k + d, by omega, by omega, heq⟩
            cases ha : segs.flatten (k + d) with
            | invoke p op =>
              rw [ha] at htr; obtain ⟨_, _, hnext⟩ := htr
              rw [← Nat.add_assoc, hnext]
              exact Multiset.mem_add.mpr (Or.inl hm')
            | step p m? =>
              rw [ha] at htr hne_del; obtain ⟨_, hnext⟩ := htr
              rw [← Nat.add_assoc, hnext]
              cases m? with
              | none =>
                rw [Impl.doStep_msgs_none]
                exact Multiset.mem_add.mpr (Or.inl hm')
              | some b =>
                rw [Impl.doStep_msgs_some]
                have hne_msg : m ≠ ⟨p, b⟩ := by
                  intro heq; apply hne_del; cases m; cases heq; rfl
                exact Multiset.mem_add.mpr (Or.inl ((Multiset.mem_erase_of_ne hne_msg).mpr hm'))
        have h := hpres (segs.cumLen (k + 1) - k) (by omega)
        rwa [Nat.add_sub_of_le hk_le] at h
      rw [hcum (k + 1)] at hm_at
      have hx : (⟨m.dest, .inl m.body⟩ : Msg P (M ⊕ Unit)) ∈ (ss (k + 1)).msgs :=
        mem_reg2w1rProjectMsgs.mp hm_at
      obtain ⟨n, hn, hxn⟩ := hrel ⟨m.dest, .inl m.body⟩ (k + 1) hx ((hcorr_iff m.dest).mp hcorrI)
      refine ⟨segs.cumLen n, le_trans (by omega : k ≤ n) (hmono.id_le n), ?_⟩
      have h0' : segs.flatten (segs.cumLen n) = (segs n)[0]'(hpos n) := by
        simpa only [Nat.add_zero] using
          ωSequence.flatten_get_add (ls := segs) (n := n) (hpos n) hpos
      rw [h0', hhead n, hxn]
      rfl

/-! ### Phase-transition API lemmas for `reg2w1rAlg` -/

/-- Once `p₀` has invoked `.read`, `(c.proc p₀).ist.invoked` stays `[.write false, .read]`. -/
lemma reg2w1r_read_invoked_stable {I : Impl P M S (RegOp Bool) (RegResp Bool)} {p₀ p₁ : P}
    (hne : p₀ ≠ p₁) {c₁ c₂ : AsyncConfig P (M ⊕ Unit) (Reg2W1RWrapState S)}
    {xs : List (AsyncStep P (M ⊕ Unit))} (hinv₁ : Reg2W1RInv p₀ p₁ c₁)
    (hmtr : (reg2w1rAlg I p₀ p₁).lts.MTr c₁ xs c₂)
    (hinv_r : (c₁.proc p₀).ist.invoked = [.write false, .read]) :
    (c₂.proc p₀).ist.invoked = [.write false, .read] := by
  induction hmtr with
  | refl => exact hinv_r
  | @stepL s₁ e s₂ es s₃ htr _ ih =>
    apply ih (reg2w1rInv_step hne hinv₁ htr)
    obtain ⟨_, rfl⟩ := htr
    rw [AsyncSystem.applyStep_proc]
    dsimp only [reg2w1rAlg]
    by_cases h0 : e.proc = p₀
    · rw [h0, Function.update_self]
      dsimp only [reg2w1rAlgStep, regStepProc]
      simp only [hinv_r, List.cons_ne_nil, List.cons.injEq, and_false, false_and, ↓reduceIte]
      cases (s₁.proc p₀).ist.pending <;>
        cases (I.onStep p₀ (s₁.proc p₀).ist.state (reg2w1rStripMsg e.msg)).resp <;> rfl
    · rw [Function.update_of_ne (Ne.symm h0)]
      exact hinv_r

/-- Receiving the `"OK"` control message `Sum.inr ()` sets `(c'.proc p₀).gotOK = true`. -/
lemma reg2w1r_gotOK_after_recv_ok {I : Impl P M S (RegOp Bool) (RegResp Bool)} {p₀ p₁ : P}
    {c c' : AsyncConfig P (M ⊕ Unit) (Reg2W1RWrapState S)}
    (htr : (reg2w1rAlg I p₀ p₁).lts.Tr c ⟨p₀, some (.inr ())⟩ c') :
    (c'.proc p₀).gotOK = true := by
  obtain ⟨_, rfl⟩ := htr
  rw [AsyncSystem.applyStep_proc_self]
  dsimp only [reg2w1rAlg, reg2w1rAlgStep, reg2w1rNextGotOK]
  simp only [↓reduceIte]
  split_ifs <;> rfl

/-- When `p₀` has completed `write false` and received `"OK"`, its next step invokes `.read`. -/
lemma reg2w1r_invokes_read_of_gotOK {I : Impl P M S (RegOp Bool) (RegResp Bool)} {p₀ p₁ : P}
    {c c' : AsyncConfig P (M ⊕ Unit) (Reg2W1RWrapState S)} {e : AsyncStep P (M ⊕ Unit)}
    (htr : (reg2w1rAlg I p₀ p₁).lts.Tr c e c') (h0 : e.proc = p₀)
    (hi : (c.proc p₀).ist.invoked = [.write false]) (hp : (c.proc p₀).ist.pending = none)
    (hg : (c.proc p₀).gotOK = true) :
    (c'.proc p₀).ist.invoked = [.write false, .read] := by
  obtain ⟨_, rfl⟩ := htr
  rw [AsyncSystem.applyStep_proc]
  dsimp only [reg2w1rAlg]
  rw [h0, Function.update_self]
  dsimp only [reg2w1rAlgStep, regStepProc, regInvokeProc]
  have hgot1 : reg2w1rNextGotOK p₀ p₀ (c.proc p₀).gotOK e.msg = true := by
    dsimp only [reg2w1rNextGotOK]
    cases e.msg with
    | none => exact hg
    | some b => cases b <;> simp [hg]
  simp only [hi, hp, hgot1, List.cons_ne_nil, and_false, and_self, ↓reduceIte]
  cases (I.onInvoke p₀ _ .read).resp <;> rfl

omit [DecidableEq M] in
/-- If `p₀`'s updated `gotOK` is `true` on an enabled step, `p₁` has already completed
`write true`. -/
lemma reg2w1r_p1_completed_of_nextGotOK {p₀ p₁ : P}
    {c : AsyncConfig P (M ⊕ Unit) (Reg2W1RWrapState S)} {e : AsyncStep P (M ⊕ Unit)}
    (hinv : Reg2W1RInv p₀ p₁ c) (hen : AsyncSystem.Enabled e c) (h0 : e.proc = p₀)
    (hg : reg2w1rNextGotOK p₀ p₀ (c.proc p₀).gotOK e.msg = true) :
    (c.proc p₁).ist.completed = 1 := by
  dsimp only [reg2w1rNextGotOK] at hg
  cases hm : e.msg with
  | none => rw [hm] at hg; exact hinv.inv_ok (Or.inr hg)
  | some b =>
    cases b with
    | inl _ => rw [hm] at hg; exact hinv.inv_ok (Or.inr hg)
    | inr u =>
      cases u
      exact hinv.inv_ok (Or.inl ⟨p₀, h0 ▸ hen (.inr ()) hm⟩)

/-- Phase-0 transition of `p₀` (`invoked = []`): projects to `step` then `invoke (.write false)`. -/
lemma reg2w1r_step_p0_phase0 {I : Impl P M S (RegOp Bool) (RegResp Bool)} {p₀ p₁ : P}
    {c : AsyncConfig P (M ⊕ Unit) (Reg2W1RWrapState S)} {e : AsyncStep P (M ⊕ Unit)}
    (h0 : e.proc = p₀) (hi : (c.proc p₀).ist.invoked = []) (hp : (c.proc p₀).ist.pending = none)
    (hr : (c.proc p₀).readResp = none) :
    reg2w1rProjectStep I p₀ p₁ c e =
      [.step p₀ (reg2w1rStripMsg e.msg), .invoke p₀ (.write false)] ∧
    let next := ((reg2w1rAlg I p₀ p₁).applyStep e c).proc p₀
    let r := (I.onInvoke p₀ (I.onStep p₀ (c.proc p₀).ist.state
      (reg2w1rStripMsg e.msg)).nextState (.write false)).resp
    next.ist.invoked = [.write false] ∧ next.readResp = none ∧
    next.ist.pending = match r with | some _ => none | none => some (.write false) := by
  refine ⟨by simp [reg2w1rProjectStep, h0, hi], ?_⟩
  rw [AsyncSystem.applyStep_proc]
  dsimp only [reg2w1rAlg]
  rw [h0, Function.update_self]
  dsimp only [reg2w1rAlgStep, regStepProc, regInvokeProc, reg2w1rNextReadResp]
  simp only [hi, hp, hr, List.nil_append, true_and, ↓reduceIte]
  cases (I.onInvoke p₀ (I.onStep p₀ (c.proc p₀).ist.state
    (reg2w1rStripMsg e.msg)).nextState (.write false)).resp <;> simp

/-- Phase-1 transition of `p₀` when `write false` does not yet return. -/
lemma reg2w1r_step_p0_phase1_none {I : Impl P M S (RegOp Bool) (RegResp Bool)} {p₀ p₁ : P}
    {c : AsyncConfig P (M ⊕ Unit) (Reg2W1RWrapState S)} {e : AsyncStep P (M ⊕ Unit)}
    (h0 : e.proc = p₀) (hi : (c.proc p₀).ist.invoked = [.write false])
    (hp : (c.proc p₀).ist.pending = some (.write false)) (hr : (c.proc p₀).readResp = none)
    (hres : (I.onStep p₀ (c.proc p₀).ist.state (reg2w1rStripMsg e.msg)).resp = none) :
    reg2w1rProjectStep I p₀ p₁ c e = [.step p₀ (reg2w1rStripMsg e.msg)] ∧
    let next := ((reg2w1rAlg I p₀ p₁).applyStep e c).proc p₀
    next.ist.invoked = [.write false] ∧ next.ist.pending = some (.write false) ∧
    next.readResp = none := by
  refine ⟨by simp [reg2w1rProjectStep, regStepProc, h0, hi, hp, hres], ?_⟩
  rw [AsyncSystem.applyStep_proc]
  dsimp only [reg2w1rAlg]
  rw [h0, Function.update_self]
  dsimp only [reg2w1rAlgStep, regStepProc, reg2w1rNextReadResp]
  simp [hi, hp, hr, hres]

/-- Phase-1 transition of `p₀` when `write false` returns and `"OK"` is available (`read` is
invoked). -/
lemma reg2w1r_step_p0_phase1_some_ok {I : Impl P M S (RegOp Bool) (RegResp Bool)} {p₀ p₁ : P}
    {c : AsyncConfig P (M ⊕ Unit) (Reg2W1RWrapState S)} {e : AsyncStep P (M ⊕ Unit)}
    {r₀ : RegResp Bool}
    (h0 : e.proc = p₀) (hi : (c.proc p₀).ist.invoked = [.write false])
    (hp : (c.proc p₀).ist.pending = some (.write false)) (hr : (c.proc p₀).readResp = none)
    (hres : (I.onStep p₀ (c.proc p₀).ist.state (reg2w1rStripMsg e.msg)).resp = some r₀)
    (hg : reg2w1rNextGotOK p₀ p₀ (c.proc p₀).gotOK e.msg = true) :
    reg2w1rProjectStep I p₀ p₁ c e = [.step p₀ (reg2w1rStripMsg e.msg), .invoke p₀ .read] ∧
    let next := ((reg2w1rAlg I p₀ p₁).applyStep e c).proc p₀
    let r₂ := (I.onInvoke p₀ (I.onStep p₀ (c.proc p₀).ist.state
      (reg2w1rStripMsg e.msg)).nextState .read).resp
    next.ist.invoked = [.write false, .read] ∧
    next.ist.pending = (match r₂ with | some _ => none | none => some .read) ∧
    next.readResp = r₂ := by
  refine ⟨by simp [reg2w1rProjectStep, regStepProc, h0, hi, hp, hres, hg], ?_⟩
  rw [AsyncSystem.applyStep_proc]
  dsimp only [reg2w1rAlg]
  rw [h0, Function.update_self]
  dsimp only [reg2w1rAlgStep, regStepProc, regInvokeProc, reg2w1rNextReadResp]
  simp only [hi, hp, hr, hres, hg, List.cons_ne_nil, and_false, true_and, ↓reduceIte]
  cases (I.onInvoke p₀ (I.onStep p₀ (c.proc p₀).ist.state
    (reg2w1rStripMsg e.msg)).nextState .read).resp <;> simp

/-- Phase-1 transition of `p₀` when `write false` returns while still waiting for `"OK"`. -/
lemma reg2w1r_step_p0_phase1_some_wait {I : Impl P M S (RegOp Bool) (RegResp Bool)} {p₀ p₁ : P}
    (hne : p₀ ≠ p₁) {c : AsyncConfig P (M ⊕ Unit) (Reg2W1RWrapState S)}
    {e : AsyncStep P (M ⊕ Unit)} {r₀ : RegResp Bool}
    (h0 : e.proc = p₀) (hi : (c.proc p₀).ist.invoked = [.write false])
    (hp : (c.proc p₀).ist.pending = some (.write false)) (hr : (c.proc p₀).readResp = none)
    (hres : (I.onStep p₀ (c.proc p₀).ist.state (reg2w1rStripMsg e.msg)).resp = some r₀)
    (hg : reg2w1rNextGotOK p₀ p₀ (c.proc p₀).gotOK e.msg = false) :
    reg2w1rProjectStep I p₀ p₁ c e = [.step p₀ (reg2w1rStripMsg e.msg)] ∧
    let next := ((reg2w1rAlg I p₀ p₁).applyStep e c).proc p₀
    next.ist.invoked = [.write false] ∧ next.ist.pending = none ∧ next.readResp = none := by
  refine ⟨by simp [reg2w1rProjectStep, regStepProc, h0, hi, hp, hres, hg], ?_⟩
  rw [AsyncSystem.applyStep_proc]
  dsimp only [reg2w1rAlg]
  rw [h0, Function.update_self]
  dsimp only [reg2w1rAlgStep, regStepProc, reg2w1rNextReadResp]
  simp [hi, hp, hr, hres, hg, hne]

/-- Phase-2 transition of `p₀` when `"OK"` is available (`read` invoked). -/
lemma reg2w1r_step_p0_phase2_ok {I : Impl P M S (RegOp Bool) (RegResp Bool)} {p₀ p₁ : P}
    {c : AsyncConfig P (M ⊕ Unit) (Reg2W1RWrapState S)} {e : AsyncStep P (M ⊕ Unit)}
    (h0 : e.proc = p₀) (hi : (c.proc p₀).ist.invoked = [.write false])
    (hp : (c.proc p₀).ist.pending = none) (hr : (c.proc p₀).readResp = none)
    (hg : reg2w1rNextGotOK p₀ p₀ (c.proc p₀).gotOK e.msg = true) :
    reg2w1rProjectStep I p₀ p₁ c e = [.step p₀ (reg2w1rStripMsg e.msg), .invoke p₀ .read] ∧
    let next := ((reg2w1rAlg I p₀ p₁).applyStep e c).proc p₀
    let r₂ := (I.onInvoke p₀ (I.onStep p₀ (c.proc p₀).ist.state
      (reg2w1rStripMsg e.msg)).nextState .read).resp
    next.ist.invoked = [.write false, .read] ∧
    next.ist.pending = (match r₂ with | some _ => none | none => some .read) ∧
    next.readResp = r₂ := by
  refine ⟨by simp [reg2w1rProjectStep, regStepProc, h0, hi, hp, hg], ?_⟩
  rw [AsyncSystem.applyStep_proc]
  dsimp only [reg2w1rAlg]
  rw [h0, Function.update_self]
  dsimp only [reg2w1rAlgStep, regStepProc, regInvokeProc, reg2w1rNextReadResp]
  simp only [hi, hp, hr, hg, List.cons_ne_nil, and_false, true_and, ↓reduceIte]
  cases (I.onInvoke p₀ (I.onStep p₀ (c.proc p₀).ist.state
    (reg2w1rStripMsg e.msg)).nextState .read).resp <;> simp

/-- Phase-2 transition of `p₀` while still waiting for `"OK"`. -/
lemma reg2w1r_step_p0_phase2_wait {I : Impl P M S (RegOp Bool) (RegResp Bool)} {p₀ p₁ : P}
    (hne : p₀ ≠ p₁) {c : AsyncConfig P (M ⊕ Unit) (Reg2W1RWrapState S)}
    {e : AsyncStep P (M ⊕ Unit)}
    (h0 : e.proc = p₀) (hi : (c.proc p₀).ist.invoked = [.write false])
    (hp : (c.proc p₀).ist.pending = none) (hr : (c.proc p₀).readResp = none)
    (hg : reg2w1rNextGotOK p₀ p₀ (c.proc p₀).gotOK e.msg = false) :
    reg2w1rProjectStep I p₀ p₁ c e = [.step p₀ (reg2w1rStripMsg e.msg)] ∧
    let next := ((reg2w1rAlg I p₀ p₁).applyStep e c).proc p₀
    next.ist.invoked = [.write false] ∧ next.ist.pending = none ∧ next.readResp = none := by
  refine ⟨by simp [reg2w1rProjectStep, regStepProc, h0, hi, hp, hg], ?_⟩
  rw [AsyncSystem.applyStep_proc]
  dsimp only [reg2w1rAlg]
  rw [h0, Function.update_self]
  dsimp only [reg2w1rAlgStep, regStepProc, reg2w1rNextReadResp]
  simp [hi, hp, hr, hg, hne]

/-- Phase-3 transition of `p₀` (`read` pending). -/
lemma reg2w1r_step_p0_phase3 {I : Impl P M S (RegOp Bool) (RegResp Bool)} {p₀ p₁ : P}
    {c : AsyncConfig P (M ⊕ Unit) (Reg2W1RWrapState S)} {e : AsyncStep P (M ⊕ Unit)}
    (h0 : e.proc = p₀) (hi : (c.proc p₀).ist.invoked = [.write false, .read])
    (hp : (c.proc p₀).ist.pending = some .read) (hr : (c.proc p₀).readResp = none) :
    reg2w1rProjectStep I p₀ p₁ c e = [.step p₀ (reg2w1rStripMsg e.msg)] ∧
    let next := ((reg2w1rAlg I p₀ p₁).applyStep e c).proc p₀
    let r₂ := (I.onStep p₀ (c.proc p₀).ist.state (reg2w1rStripMsg e.msg)).resp
    next.ist.invoked = [.write false, .read] ∧
    next.ist.pending = (match r₂ with | some _ => none | none => some .read) ∧
    next.readResp = r₂ := by
  refine ⟨by simp [reg2w1rProjectStep, h0, hi], ?_⟩
  rw [AsyncSystem.applyStep_proc]
  dsimp only [reg2w1rAlg]
  rw [h0, Function.update_self]
  dsimp only [reg2w1rAlgStep, regStepProc, reg2w1rNextReadResp]
  simp only [hi, hp, hr, List.cons_ne_nil, List.cons.injEq, and_false, false_and, ↓reduceIte]
  cases (I.onStep p₀ (c.proc p₀).ist.state (reg2w1rStripMsg e.msg)).resp <;> simp

/-- Phase-4 transition of `p₀` (`read` completed). -/
lemma reg2w1r_step_p0_phase4 {I : Impl P M S (RegOp Bool) (RegResp Bool)} {p₀ p₁ : P}
    {c : AsyncConfig P (M ⊕ Unit) (Reg2W1RWrapState S)} {e : AsyncStep P (M ⊕ Unit)}
    {r₂ : RegResp Bool}
    (h0 : e.proc = p₀) (hi : (c.proc p₀).ist.invoked = [.write false, .read])
    (hp : (c.proc p₀).ist.pending = none) (hr : (c.proc p₀).readResp = some r₂) :
    reg2w1rProjectStep I p₀ p₁ c e = [.step p₀ (reg2w1rStripMsg e.msg)] ∧
    let next := ((reg2w1rAlg I p₀ p₁).applyStep e c).proc p₀
    next.ist.invoked = [.write false, .read] ∧ next.ist.pending = none ∧
    next.readResp = some r₂ := by
  refine ⟨by simp [reg2w1rProjectStep, h0, hi], ?_⟩
  rw [AsyncSystem.applyStep_proc]
  dsimp only [reg2w1rAlg]
  rw [h0, Function.update_self]
  dsimp only [reg2w1rAlgStep, regStepProc, reg2w1rNextReadResp]
  simp [hi, hp, hr]

/-- Phase-0 transition of `p₁` (`invoked = []`): projects to `step` then `invoke (.write true)`. -/
lemma reg2w1r_step_p1_phase0 {I : Impl P M S (RegOp Bool) (RegResp Bool)} {p₀ p₁ : P}
    (hne : p₀ ≠ p₁) {c : AsyncConfig P (M ⊕ Unit) (Reg2W1RWrapState S)}
    {e : AsyncStep P (M ⊕ Unit)}
    (h1 : e.proc = p₁) (hi : (c.proc p₁).ist.invoked = []) (hp : (c.proc p₁).ist.pending = none)
    (hc : (c.proc p₁).ist.completed = 0) (hs : (c.proc p₁).sentOK = false) :
    reg2w1rProjectStep I p₀ p₁ c e =
      [.step p₁ (reg2w1rStripMsg e.msg), .invoke p₁ (.write true)] ∧
    let next := ((reg2w1rAlg I p₀ p₁).applyStep e c).proc p₁
    let r₁ := (I.onInvoke p₁ (I.onStep p₁ (c.proc p₁).ist.state
      (reg2w1rStripMsg e.msg)).nextState (.write true)).resp
    next.ist.invoked = [.write true] ∧
    next.ist.pending = match r₁ with | some _ => none | none => some (.write true) := by
  refine ⟨by simp [reg2w1rProjectStep, h1, hi, hne.symm], ?_⟩
  rw [AsyncSystem.applyStep_proc]
  dsimp only [reg2w1rAlg]
  rw [h1, Function.update_self]
  dsimp only [reg2w1rAlgStep, regStepProc, regInvokeProc]
  simp only [hi, hp, hc, hs, hne.symm, false_and, List.nil_append, true_and, ↓reduceIte]
  cases (I.onInvoke p₁ (I.onStep p₁ (c.proc p₁).ist.state
    (reg2w1rStripMsg e.msg)).nextState (.write true)).resp <;> simp

/-- Phase-1 transition of `p₁` (`write true` pending). -/
lemma reg2w1r_step_p1_phase1 {I : Impl P M S (RegOp Bool) (RegResp Bool)} {p₀ p₁ : P}
    (hne : p₀ ≠ p₁) {c : AsyncConfig P (M ⊕ Unit) (Reg2W1RWrapState S)}
    {e : AsyncStep P (M ⊕ Unit)}
    (h1 : e.proc = p₁) (hi : (c.proc p₁).ist.invoked = [.write true])
    (hp : (c.proc p₁).ist.pending = some (.write true))
    (hc : (c.proc p₁).ist.completed = 0) (hs : (c.proc p₁).sentOK = false) :
    reg2w1rProjectStep I p₀ p₁ c e = [.step p₁ (reg2w1rStripMsg e.msg)] ∧
    let next := ((reg2w1rAlg I p₀ p₁).applyStep e c).proc p₁
    let r₁ := (I.onStep p₁ (c.proc p₁).ist.state (reg2w1rStripMsg e.msg)).resp
    next.ist.invoked = [.write true] ∧
    next.ist.pending = match r₁ with | some _ => none | none => some (.write true) := by
  refine ⟨by simp [reg2w1rProjectStep, h1, hi, hne.symm], ?_⟩
  rw [AsyncSystem.applyStep_proc]
  dsimp only [reg2w1rAlg]
  rw [h1, Function.update_self]
  dsimp only [reg2w1rAlgStep, regStepProc]
  simp only [hi, hp, hc, hs, hne.symm, false_and, List.cons_ne_nil, and_false, ↓reduceIte]
  cases (I.onStep p₁ (c.proc p₁).ist.state (reg2w1rStripMsg e.msg)).resp <;> simp

/-- Phase-2 transition of `p₁` (`write true` completed). -/
lemma reg2w1r_step_p1_phase2 {I : Impl P M S (RegOp Bool) (RegResp Bool)} {p₀ p₁ : P}
    (hne : p₀ ≠ p₁) {c : AsyncConfig P (M ⊕ Unit) (Reg2W1RWrapState S)}
    {e : AsyncStep P (M ⊕ Unit)}
    (h1 : e.proc = p₁) (hi : (c.proc p₁).ist.invoked = [.write true])
    (hp : (c.proc p₁).ist.pending = none)
    (hc : (c.proc p₁).ist.completed = 1) (hs : (c.proc p₁).sentOK = true) :
    reg2w1rProjectStep I p₀ p₁ c e = [.step p₁ (reg2w1rStripMsg e.msg)] ∧
    let next := ((reg2w1rAlg I p₀ p₁).applyStep e c).proc p₁
    next.ist.invoked = [.write true] ∧ next.ist.pending = none := by
  refine ⟨by simp [reg2w1rProjectStep, h1, hi, hne.symm], ?_⟩
  rw [AsyncSystem.applyStep_proc]
  dsimp only [reg2w1rAlg]
  rw [h1, Function.update_self]
  dsimp only [reg2w1rAlgStep, regStepProc]
  simp [hi, hp, hc, hs, hne.symm]

/-- A step by a process other than `p₀` emits no `p₀`-events in the projected object history. -/
lemma reg2w1r_step_procSubhistory_ne_p0 {I : Impl P M S (RegOp Bool) (RegResp Bool)} {p₀ p₁ : P}
    (hne : p₀ ≠ p₁) {c : AsyncConfig P (M ⊕ Unit) (Reg2W1RWrapState S)}
    {e : AsyncStep P (M ⊕ Unit)} (h0 : e.proc ≠ p₀) :
    History.procSubhistory (I.objHistoryFrom (reg2w1rProjectConfig c)
      (reg2w1rProjectStep I p₀ p₁ c e)) p₀ = [] := by
  dsimp only [reg2w1rProjectStep]
  split_ifs with hb1 hb2 hb3
  · exact absurd hb1.1 h0
  · exact absurd hb2.1 h0
  · simp only [Impl.objHistoryFrom_cons, Impl.objHistoryFrom_nil, List.append_nil,
      History.procSubhistory_append]
    rw [Impl.stepEvents_proc I _ (.step e.proc _) (Ne.symm h0),
      Impl.stepEvents_proc I _ (.invoke p₁ (.write true)) hne]
    rfl
  · simp only [Impl.objHistoryFrom_cons, Impl.objHistoryFrom_nil, List.append_nil]
    exact Impl.stepEvents_proc I _ (.step e.proc _) (Ne.symm h0)

/-- A step by a process other than `p₁` emits no `p₁`-events in the projected object history. -/
lemma reg2w1r_step_procSubhistory_ne_p1 {I : Impl P M S (RegOp Bool) (RegResp Bool)} {p₀ p₁ : P}
    (hne : p₀ ≠ p₁) {c : AsyncConfig P (M ⊕ Unit) (Reg2W1RWrapState S)}
    {e : AsyncStep P (M ⊕ Unit)} (h1 : e.proc ≠ p₁) :
    History.procSubhistory (I.objHistoryFrom (reg2w1rProjectConfig c)
      (reg2w1rProjectStep I p₀ p₁ c e)) p₁ = [] := by
  dsimp only [reg2w1rProjectStep]
  split_ifs with hb1 hb2 hb3
  · simp only [Impl.objHistoryFrom_cons, Impl.objHistoryFrom_nil, List.append_nil,
      History.procSubhistory_append]
    rw [Impl.stepEvents_proc I _ (.step e.proc _) (Ne.symm h1),
      Impl.stepEvents_proc I _ (.invoke p₀ (.write false)) hne.symm]
    rfl
  · simp only [Impl.objHistoryFrom_cons, Impl.objHistoryFrom_nil, List.append_nil,
      History.procSubhistory_append]
    rw [Impl.stepEvents_proc I _ (.step e.proc _) (Ne.symm h1),
      Impl.stepEvents_proc I _ (.invoke p₀ .read) hne.symm]
    rfl
  · exact absurd hb3.1 h1
  · simp only [Impl.objHistoryFrom_cons, Impl.objHistoryFrom_nil, List.append_nil]
    exact Impl.stepEvents_proc I _ (.step e.proc _) (Ne.symm h1)

end Reg2W1RAlgProof

end Papers.arxiv_2108_01651
