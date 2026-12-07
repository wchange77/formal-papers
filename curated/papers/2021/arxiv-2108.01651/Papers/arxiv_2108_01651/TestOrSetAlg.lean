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

public import Papers.arxiv_2108_01651.Bivalency
public import CslibFrontier.Computability.Distributed.ConcurrentObjects.Linearizability.CallIndex
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Algorithm `A` and Simulation Machinery for Test-or-Set

Defines Algorithm `A` (`algo:ToSA`, Figure 1 of `arXiv:2108.01651`) wrapping a candidate
Test-or-Set implementation `I`, together with its structural invariant `ToSInv`, finite and
infinite execution projections into `I`, and history/outcome correspondence lemmas used by
`Papers.arxiv_2108_01651.TestOrSet` and `Papers.arxiv_2108_01651.Register2W1R`.
-/

public section

namespace Papers.arxiv_2108_01651

open Cslib Cslib.Distributed.ConcurrentObjects

/-! ### Algorithm `A` (`algo:ToSA`) wrapping a ToS implementation `I` -/

/-- Local process state in Algorithm `A` (`algo:ToSA`) for Test-or-Set: embeds the underlying
implementation state `ist` together with the write-once response observed by `p₀`'s `test`. -/
@[ext]
structure ToSWrapState (S : Type*) where
  /-- Underlying `Impl` process state. -/
  ist : ImplProcState S ToSOp
  /-- Write-once response received by `p₀`'s `test` operation (`none` before completion). -/
  testResp : Option ToSResp

/-- Value returned by `p₀`'s `test` operation in configuration `c` (`some b` once `.testVal b`
has been returned, `none` otherwise). -/
@[expose]
def tosOutcome {P M S : Type*} (p₀ : P) (c : AsyncConfig P M (ToSWrapState S)) : Option Bool :=
  match (c.proc p₀).testResp with
  | some (.testVal b) => some b
  | _ => none

/-- Project an Algorithm-`A` configuration onto the underlying `ImplConfig` of `I`. -/
@[expose]
def tosProjectConfig {P M S : Type*} (c : AsyncConfig P M (ToSWrapState S)) :
    ImplConfig P M S ToSOp where
  msgs := c.msgs
  proc p := (c.proc p).ist

/-- Whether at least one operation has completed in Algorithm-`A` configuration `c`. -/
@[expose]
def tosCompleted {P M S : Type*} [Fintype P] (c : AsyncConfig P M (ToSWrapState S)) : Prop :=
  0 < Impl.totalCompleted (tosProjectConfig c)

@[simp]
lemma tosProjectConfig_msgs {P M S : Type*} (c : AsyncConfig P M (ToSWrapState S)) :
    (tosProjectConfig c).msgs = c.msgs :=
  rfl

@[simp]
lemma tosProjectConfig_proc {P M S : Type*} (c : AsyncConfig P M (ToSWrapState S)) (p : P) :
    (tosProjectConfig c).proc p = (c.proc p).ist :=
  rfl

/-- Characterization of `tosCompleted` in terms of `Impl.totalCompleted`. -/
lemma tosCompleted_iff {P M S : Type*} [Fintype P] (c : AsyncConfig P M (ToSWrapState S)) :
    tosCompleted c ↔ 0 < Impl.totalCompleted (tosProjectConfig c) :=
  Iff.rfl

/-- When `p₀` has not yet recorded a `test` response, `tosOutcome p₀ c = none`. -/
lemma tosOutcome_none {P M S : Type*} {p₀ : P} {c : AsyncConfig P M (ToSWrapState S)}
    (h : (c.proc p₀).testResp = none) : tosOutcome p₀ c = none := by
  simp [tosOutcome, h]

/-- When `p₀` has recorded `.testVal b`, `tosOutcome p₀ c = some b`. -/
lemma tosOutcome_testVal {P M S : Type*} {p₀ : P} {c : AsyncConfig P M (ToSWrapState S)}
    {b : Bool} (h : (c.proc p₀).testResp = some (.testVal b)) : tosOutcome p₀ c = some b := by
  simp [tosOutcome, h]

/-- Characterization of `tosOutcome p₀ c = some b`. -/
lemma tosOutcome_eq_some_iff {P M S : Type*} {p₀ : P} {c : AsyncConfig P M (ToSWrapState S)}
    {b : Bool} : tosOutcome p₀ c = some b ↔ (c.proc p₀).testResp = some (.testVal b) := by
  unfold tosOutcome
  cases h : (c.proc p₀).testResp with
  | none => simp
  | some r => cases r <;> simp

/-- Helper computing the `ImplProcState` update for a single `onStep` call. -/
@[expose]
def tosStepProc {P M S : Type*} (I : Impl P M S ToSOp ToSResp) (p : P)
    (ps : ImplProcState S ToSOp) (m? : Option M) : ImplProcState S ToSOp :=
  let out := I.onStep p ps.state m?
  match ps.pending, out.resp with
  | some _, some _ => ⟨out.nextState, none, ps.invoked, ps.completed + 1⟩
  | pend, _ => ⟨out.nextState, pend, ps.invoked, ps.completed⟩

/-- Helper computing the `ImplProcState` update for a single `onInvoke` call. -/
@[expose]
def tosInvokeProc {P M S : Type*} (I : Impl P M S ToSOp ToSResp) (p : P)
    (ps : ImplProcState S ToSOp) (op : ToSOp) : ImplProcState S ToSOp :=
  let out := I.onInvoke p ps.state op
  match out.resp with
  | some _ => ⟨out.nextState, none, ps.invoked ++ [op], ps.completed + 1⟩
  | none => ⟨out.nextState, some op, ps.invoked ++ [op], ps.completed⟩

/-- Single local transition of Algorithm `A` (`algo:ToSA`): process `p` executes `I.onStep` on
`m?`, and if `p = p₀` (resp. `p = p₁`) has not yet invoked its operation, immediately invokes
`test` (resp. `set`). -/
@[expose]
def tosAlgStep {P M S : Type*} [DecidableEq P] (I : Impl P M S ToSOp ToSResp) (p₀ p₁ : P)
    (p : P) (w : ToSWrapState S) (m? : Option M) : ToSWrapState S × Multiset (Msg P M) :=
  let out₁ := I.onStep p w.ist.state m?
  let ist₁ := tosStepProc I p w.ist m?
  let tr₁ : Option ToSResp :=
    match w.testResp with
    | some r => some r
    | none =>
      if p = p₀ then
        match w.ist.pending, out₁.resp with
        | some .test, some r => some r
        | _, _ => none
      else none
  if p = p₀ ∧ w.ist.invoked = [] then
    let out₂ := I.onInvoke p₀ ist₁.state .test
    let ist₂ := tosInvokeProc I p₀ ist₁ .test
    let tr₂ : Option ToSResp :=
      match tr₁, out₂.resp with
      | some r, _ => some r
      | none, some r => some r
      | none, none => none
    (⟨ist₂, tr₂⟩, out₁.outgoing + out₂.outgoing)
  else if p = p₁ ∧ w.ist.invoked = [] then
    let out₂ := I.onInvoke p₁ ist₁.state .set
    let ist₂ := tosInvokeProc I p₁ ist₁ .set
    (⟨ist₂, tr₁⟩, out₁.outgoing + out₂.outgoing)
  else
    (⟨ist₁, tr₁⟩, out₁.outgoing)

/-- Algorithm `A` (`algo:ToSA`, Figure 1) packaged as a deterministic `AsyncSystem`. -/
@[expose]
def tosAlg {P M S : Type*} [DecidableEq P] (I : Impl P M S ToSOp ToSResp) (p₀ p₁ : P) :
    AsyncSystem P M (ToSWrapState S) where
  init p := ⟨⟨I.init p, none, [], 0⟩, none⟩
  step := tosAlgStep I p₀ p₁

/-- Projection of a single Algorithm-`A` step onto 1 or 2 actions of `I`. -/
@[expose]
def tosProjectStep {P M S : Type*} [DecidableEq P] (p₀ p₁ : P)
    (c : AsyncConfig P M (ToSWrapState S)) (e : AsyncStep P M) : List (ImplAction P M ToSOp) :=
  if e.proc = p₀ ∧ (c.proc e.proc).ist.invoked = [] then
    [.step e.proc e.msg, .invoke p₀ .test]
  else if e.proc = p₁ ∧ (c.proc e.proc).ist.invoked = [] then
    [.step e.proc e.msg, .invoke p₁ .set]
  else
    [.step e.proc e.msg]

/-- Projection of a finite Algorithm-`A` step history onto a finite `I`-action history. -/
@[expose]
def tosProjectHist {P M S : Type*} [DecidableEq P] [DecidableEq M]
    (I : Impl P M S ToSOp ToSResp) (p₀ p₁ : P) :
    AsyncConfig P M (ToSWrapState S) → List (AsyncStep P M) → List (ImplAction P M ToSOp)
  | _, [] => []
  | c, e :: es =>
    tosProjectStep p₀ p₁ c e ++
      tosProjectHist I p₀ p₁ ((tosAlg I p₀ p₁).applyStep e c) es

/-! ### Shared `OpCall` and `Impl` helper lemmas -/

/-- The number of calls by process `p` in `calls` equals `countProcCalls p calls`. -/
lemma length_filter_proc_eq_countProcCalls {P Op Resp : Type*} [DecidableEq P] (p : P)
    (calls : List (OpCall P (fun _ : Unit => Op) (fun _ : Unit => Resp))) :
    (calls.filter fun c => decide (c.proc = p)).length = countProcCalls p calls := by
  induction calls with
  | nil => rfl
  | cons c rest ih =>
    simp only [List.filter, countProcCalls_cons]
    by_cases h : c.proc = p <;> simp [h, ih]

/-- Odd index `2 * j + 1` in `calls.flatMap OpCall.toEvents` holds the response of `calls[j]`. -/
lemma flatMap_toEvents_getElem?_odd {P Op Resp : Type*}
    (calls : List (OpCall P (fun _ : Unit => Op) (fun _ : Unit => Resp)))
    (j : ℕ) (hj : j < calls.length) :
    (calls.flatMap OpCall.toEvents)[2 * j + 1]? =
      some (.resp calls[j].proc calls[j].obj calls[j].res) := by
  induction calls generalizing j with
  | nil => simp at hj
  | cons c rest ih =>
    cases j with
    | zero => simp [OpCall.toEvents]
    | succ j' =>
      simp only [List.flatMap_cons, OpCall.toEvents, List.cons_append, List.nil_append,
        List.getElem_cons_succ]
      have h := ih j' (by simpa using hj)
      simpa [Nat.mul_succ, Nat.add_assoc] using h

/-- Extract the first operation call of process `p` from a two-event prefix of its subhistory. -/
lemma extract_first_proc_call {P Op Resp : Type*} [DecidableEq P]
    {calls : List (OpCall P (fun _ : Unit => Op) (fun _ : Unit => Resp))}
    {p : P} {op : Op} {res : Resp}
    (hpre : [.inv p () op, .resp p () res] <+:
      (calls.filter fun c => decide (c.proc = p)).flatMap OpCall.toEvents) :
    ∃ c0 rest, calls.filter (fun c => decide (c.proc = p)) = c0 :: rest ∧
      c0.proc = p ∧ c0.op = op ∧ c0.res = res := by
  cases hflt : calls.filter (fun c => decide (c.proc = p)) with
  | nil =>
    have hmem := hpre.subset List.mem_cons_self
    rw [hflt] at hmem; cases hmem
  | cons c0 rest =>
    rw [hflt] at hpre
    simp only [List.flatMap_cons, OpCall.toEvents, List.cons_append, List.nil_append] at hpre
    obtain ⟨t, ht⟩ := hpre
    simp only [List.cons_append] at ht
    injection ht with h1 htail
    injection htail with h2 _
    injection h1 with hp _ hop
    injection h2 with _ _ hres
    exact ⟨c0, rest, rfl, hp.symm, hop.symm, hres.symm⟩

/-- Per-process completed operation counts are monotone along multi-step `Impl` transitions. -/
lemma impl_mTr_completed_le {P M S Op Resp : Type*} [DecidableEq P] [DecidableEq M]
    {I : Impl P M S Op Resp} {canInvoke : CanInvoke P Op}
    {c c' : ImplConfig P M S Op} {xs : List (ImplAction P M Op)}
    (hmtr : (I.lts canInvoke).MTr c xs c') (q : P) :
    (c.proc q).completed ≤ (c'.proc q).completed := by
  induction hmtr with
  | refl => exact le_rfl
  | stepL htr _ ih => exact (Impl.tr_completed_le htr q).trans ih

/-! ### Structural invariant and projection lemmas for `tosAlg` -/

private lemma tosStepProc_invoked {P M S : Type*} (I : Impl P M S ToSOp ToSResp) (p : P)
    (ps : ImplProcState S ToSOp) (m? : Option M) :
    (tosStepProc I p ps m?).invoked = ps.invoked := by
  dsimp only [tosStepProc]
  cases ps.pending <;> cases (I.onStep p ps.state m?).resp <;> rfl

/-- Projecting the initial configuration of `tosAlg` yields `I.initConfig`. -/
lemma tosProjectConfig_init {P M S : Type*} [DecidableEq P]
    {I : Impl P M S ToSOp ToSResp} {p₀ p₁ : P} :
    tosProjectConfig (tosAlg I p₀ p₁).initConfig = I.initConfig := by
  ext1
  · rfl
  · funext p; rfl

section ToSAlgProof

variable {P M S : Type*} [DecidableEq P] [DecidableEq M]

/-- Structural invariant of reachable configurations of `tosAlg I p₀ p₁`. -/
structure ToSInv (p₀ p₁ : P) (c : AsyncConfig P M (ToSWrapState S)) : Prop where
  /-- State invariant for `p₀` (`test` process). -/
  inv_p₀ : (c.proc p₀).ist.invoked = [] ∧ (c.proc p₀).ist.pending = none ∧
      (c.proc p₀).ist.completed = 0 ∧ (c.proc p₀).testResp = none ∨
    (c.proc p₀).ist.invoked = [.test] ∧ (c.proc p₀).ist.pending = some .test ∧
      (c.proc p₀).ist.completed = 0 ∧ (c.proc p₀).testResp = none ∨
    (c.proc p₀).ist.invoked = [.test] ∧ (c.proc p₀).ist.pending = none ∧
      (c.proc p₀).ist.completed = 1 ∧ (c.proc p₀).testResp.isSome = true
  /-- State invariant for `p₁` (`set` process). -/
  inv_p₁ : (c.proc p₁).ist.invoked = [] ∧ (c.proc p₁).ist.pending = none ∧
      (c.proc p₁).ist.completed = 0 ∨
    (c.proc p₁).ist.invoked = [.set] ∧ (c.proc p₁).ist.pending = some .set ∧
      (c.proc p₁).ist.completed = 0 ∨
    (c.proc p₁).ist.invoked = [.set] ∧ (c.proc p₁).ist.pending = none ∧
      (c.proc p₁).ist.completed = 1
  /-- State invariant for all helper processes other than `p₀` and `p₁`. -/
  inv_other : ∀ p, p ≠ p₀ → p ≠ p₁ →
    (c.proc p).ist.invoked = [] ∧ (c.proc p).ist.pending = none ∧ (c.proc p).ist.completed = 0

omit [DecidableEq M] in
/-- The initial configuration of `tosAlg` satisfies `ToSInv`. -/
lemma tosInv_init (I : Impl P M S ToSOp ToSResp) (p₀ p₁ : P) :
    ToSInv p₀ p₁ (tosAlg I p₀ p₁).initConfig :=
  ⟨Or.inl ⟨rfl, rfl, rfl, rfl⟩, Or.inl ⟨rfl, rfl, rfl⟩, fun _ _ _ => ⟨rfl, rfl, rfl⟩⟩

/-- `ToSInv` is preserved by every single transition of `tosAlg`. -/
lemma tosInv_step {I : Impl P M S ToSOp ToSResp} {p₀ p₁ : P} (hne : p₀ ≠ p₁)
    {c c' : AsyncConfig P M (ToSWrapState S)} {e : AsyncStep P M}
    (hinv : ToSInv p₀ p₁ c) (htr : (tosAlg I p₀ p₁).lts.Tr c e c') : ToSInv p₀ p₁ c' := by
  obtain ⟨_, rfl⟩ := htr
  refine ⟨?_, ?_, ?_⟩
  · rw [AsyncSystem.applyStep_proc]
    dsimp only [tosAlg]
    by_cases h0 : e.proc = p₀
    · rw [h0, Function.update_self]
      dsimp only [tosAlgStep, tosStepProc, tosInvokeProc]
      rcases hinv.inv_p₀ with ⟨hi, hp, hc, hr⟩ | ⟨hi, hp, hc, hr⟩ | ⟨hi, hp, hc, hr⟩
      · simp only [hi, hp, hc, hr, List.nil_append, true_and, ↓reduceIte]
        cases (I.onInvoke p₀ (I.onStep p₀ (c.proc p₀).ist.state e.msg).nextState .test).resp with
        | none => exact Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl⟩)
        | some _ => exact Or.inr (Or.inr ⟨rfl, rfl, rfl, rfl⟩)
      · simp only [hi, hp, hc, hr, List.cons_ne_nil, and_false, ↓reduceIte]
        cases (I.onStep p₀ (c.proc p₀).ist.state e.msg).resp with
        | none => exact Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl⟩)
        | some _ => exact Or.inr (Or.inr ⟨rfl, rfl, rfl, rfl⟩)
      · obtain ⟨r, hr_eq⟩ := Option.isSome_iff_exists.mp hr
        simp only [hi, hp, hc, hr_eq, List.cons_ne_nil, and_false, ↓reduceIte]
        exact Or.inr (Or.inr ⟨trivial, trivial, trivial, rfl⟩)
    · rw [Function.update_of_ne (Ne.symm h0)]
      exact hinv.inv_p₀
  · rw [AsyncSystem.applyStep_proc]
    dsimp only [tosAlg]
    by_cases h1 : e.proc = p₁
    · rw [h1, Function.update_self]
      dsimp only [tosAlgStep, tosStepProc, tosInvokeProc]
      rcases hinv.inv_p₁ with ⟨hi, hp, hc⟩ | ⟨hi, hp, hc⟩ | ⟨hi, hp, hc⟩
      · simp only [hi, hp, hc, hne.symm, false_and, List.nil_append, true_and, ↓reduceIte]
        cases (I.onInvoke p₁ (I.onStep p₁ (c.proc p₁).ist.state e.msg).nextState .set).resp with
        | none => exact Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)
        | some _ => exact Or.inr (Or.inr ⟨rfl, rfl, rfl⟩)
      · simp only [hi, hp, hc, List.cons_ne_nil, and_false, ↓reduceIte]
        cases (I.onStep p₁ (c.proc p₁).ist.state e.msg).resp with
        | none => exact Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)
        | some _ => exact Or.inr (Or.inr ⟨rfl, rfl, rfl⟩)
      · simp only [hi, hp, hc, List.cons_ne_nil, and_false, ↓reduceIte]
        exact Or.inr (Or.inr ⟨trivial, trivial, trivial⟩)
    · rw [Function.update_of_ne (Ne.symm h1)]
      exact hinv.inv_p₁
  · intro q hq0 hq1
    rw [AsyncSystem.applyStep_proc]
    dsimp only [tosAlg]
    by_cases hqe : q = e.proc
    · rw [hqe, Function.update_self]
      dsimp only [tosAlgStep, tosStepProc]
      obtain ⟨hi, hp, hc⟩ := hinv.inv_other q hq0 hq1
      rw [← hqe]
      simp only [hq0, hq1, false_and, ↓reduceIte, hp]
      exact ⟨hi, trivial, hc⟩
    · rw [Function.update_of_ne hqe]
      exact hinv.inv_other q hq0 hq1

/-- `ToSInv` is preserved by multi-step transitions of `tosAlg`. -/
lemma tosInv_mTr {I : Impl P M S ToSOp ToSResp} {p₀ p₁ : P} (hne : p₀ ≠ p₁)
    {c c' : AsyncConfig P M (ToSWrapState S)} {xs : List (AsyncStep P M)}
    (hinv : ToSInv p₀ p₁ c) (hmtr : (tosAlg I p₀ p₁).lts.MTr c xs c') : ToSInv p₀ p₁ c' := by
  induction hmtr with
  | refl => exact hinv
  | stepL htr _ ih => exact ih (tosInv_step hne hinv htr)

/-- Every reachable configuration of `tosAlg` satisfies `ToSInv`. -/
lemma tosInv_of_reachable {I : Impl P M S ToSOp ToSResp} {p₀ p₁ : P} (hne : p₀ ≠ p₁)
    {c : AsyncConfig P M (ToSWrapState S)} (hr : (tosAlg I p₀ p₁).Reachable c) :
    ToSInv p₀ p₁ c := by
  obtain ⟨xs, hmtr⟩ := hr
  exact tosInv_mTr hne (tosInv_init I p₀ p₁) hmtr

/-- Unconditional write-once stability of `(c.proc p₀).testResp`. -/
lemma tosTestResp_stable {I : Impl P M S ToSOp ToSResp} {p₀ p₁ : P}
    {c₁ c₂ : AsyncConfig P M (ToSWrapState S)} {xs : List (AsyncStep P M)} {r : ToSResp}
    (hmtr : (tosAlg I p₀ p₁).lts.MTr c₁ xs c₂) (hr : (c₁.proc p₀).testResp = some r) :
    (c₂.proc p₀).testResp = some r := by
  induction hmtr with
  | refl => exact hr
  | @stepL s₁ e s₂ es s₃ htr _ ih =>
    obtain ⟨_, rfl⟩ := htr
    apply ih
    rw [AsyncSystem.applyStep_proc]
    dsimp only [tosAlg]
    by_cases h0 : e.proc = p₀
    · rw [h0, Function.update_self]
      dsimp only [tosAlgStep]
      rw [hr]
      split_ifs <;> rfl
    · rw [Function.update_of_ne (Ne.symm h0)]
      exact hr

/-- Unconditional write-once stability of `tosOutcome p₀`. -/
lemma tosOutcome_stable {I : Impl P M S ToSOp ToSResp} {p₀ p₁ : P}
    {c₁ c₂ : AsyncConfig P M (ToSWrapState S)} {xs : List (AsyncStep P M)} {v : Bool}
    (hmtr : (tosAlg I p₀ p₁).lts.MTr c₁ xs c₂) (hout : tosOutcome p₀ c₁ = some v) :
    tosOutcome p₀ c₂ = some v := by
  cases hr0 : (c₁.proc p₀).testResp with
  | none => simp [tosOutcome, hr0] at hout
  | some r =>
    have hfin := tosTestResp_stable hmtr hr0
    simpa [tosOutcome, hr0, hfin] using hout

/-- If process `q` takes no steps in `xs`, its local state is unchanged. -/
lemma tos_proc_eq_of_not_step {I : Impl P M S ToSOp ToSResp} {p₀ p₁ : P}
    {c c' : AsyncConfig P M (ToSWrapState S)} {xs : List (AsyncStep P M)} {q : P}
    (hfree : ∀ e ∈ xs, e.proc ≠ q) (hmtr : (tosAlg I p₀ p₁).lts.MTr c xs c') :
    c'.proc q = c.proc q := by
  induction hmtr with
  | refl => rfl
  | @stepL s₁ e s₂ es s₃ htr _ ih =>
    have he_ne : e.proc ≠ q := hfree e List.mem_cons_self
    obtain ⟨_, rfl⟩ := htr
    have hstep : ((tosAlg I p₀ p₁).applyStep e s₁).proc q = s₁.proc q :=
      AsyncSystem.applyStep_proc_ne _ e s₁ (Ne.symm he_ne)
    exact (ih (fun x hx => hfree x (List.mem_cons_of_mem _ hx))).trans hstep

/-- After `q ∈ {p₀, p₁}` takes a step in `tosAlg`, `(c'.proc q).ist.invoked ≠ []`. -/
lemma tos_invoked_ne_nil_after_step {I : Impl P M S ToSOp ToSResp} {p₀ p₁ : P}
    (hne : p₀ ≠ p₁) {c c' : AsyncConfig P M (ToSWrapState S)} {e : AsyncStep P M}
    (htr : (tosAlg I p₀ p₁).lts.Tr c e c') (hq : e.proc = p₀ ∨ e.proc = p₁) :
    (c'.proc e.proc).ist.invoked ≠ [] := by
  cases e with
  | mk ep em =>
    obtain ⟨_, rfl⟩ := htr
    rw [AsyncSystem.applyStep_proc_self]
    dsimp only [tosAlg, tosAlgStep, tosInvokeProc] at hq ⊢
    rcases hq with rfl | rfl
    · by_cases hi : (c.proc ep).ist.invoked = []
      · simp only [hi, true_and, ↓reduceIte]
        cases (I.onInvoke ep (tosStepProc I ep (c.proc ep).ist em).state .test).resp <;> simp
      · simp only [hi, and_false, ↓reduceIte, tosStepProc_invoked]
        exact hi
    · by_cases hi : (c.proc ep).ist.invoked = []
      · simp only [hi, hne.symm, false_and, true_and, ↓reduceIte]
        cases (I.onInvoke ep (tosStepProc I ep (c.proc ep).ist em).state .set).resp <;> simp
      · simp only [hi, and_false, ↓reduceIte, tosStepProc_invoked]
        exact hi

/-- Once `(c.proc q).ist.invoked ≠ []`, it remains nonempty across all subsequent transitions. -/
lemma tos_invoked_ne_nil_stable {I : Impl P M S ToSOp ToSResp} {p₀ p₁ : P}
    {c₁ c₂ : AsyncConfig P M (ToSWrapState S)} {xs : List (AsyncStep P M)} {q : P}
    (hmtr : (tosAlg I p₀ p₁).lts.MTr c₁ xs c₂) (hne : (c₁.proc q).ist.invoked ≠ []) :
    (c₂.proc q).ist.invoked ≠ [] := by
  induction hmtr with
  | refl => exact hne
  | @stepL s₁ e s₂ es s₃ htr _ ih =>
    obtain ⟨_, rfl⟩ := htr
    apply ih
    rw [AsyncSystem.applyStep_proc]
    dsimp only [tosAlg]
    by_cases hqe : q = e.proc
    · rw [hqe, Function.update_self]
      dsimp only [tosAlgStep]
      have hne' : (s₁.proc e.proc).ist.invoked ≠ [] := hqe ▸ hne
      simp only [hne', and_false, ↓reduceIte, tosStepProc_invoked]
      exact hne'
    · rw [Function.update_of_ne hqe]; exact hne

/-- Every invocation event by `p₁` in any valid `tosCanInvoke p₀ p₁` history has `op = .set`. -/
lemma tos_p1_inv_eq_set {I : Impl P M S ToSOp ToSResp} {p₀ p₁ : P} (hne : p₀ ≠ p₁)
    {ys : List (ImplAction P M ToSOp)} {c' : ImplConfig P M S ToSOp}
    (hmtr : (I.lts (tosCanInvoke p₀ p₁)).MTr I.initConfig ys c') :
    ∀ e ∈ I.objHistory ys, ∀ op, e = .inv p₁ () op → op = .set := by
  induction ys using List.reverseRecOn generalizing c' with
  | nil => intro e hm; cases hmtr; cases hm
  | append_singleton ys a ih =>
    intro e hm op heq
    obtain ⟨ca, ha, hsingle⟩ := (LTS.MTr.append_iff _).mp hmtr
    cases hsingle with
    | stepL ht hrfl =>
      cases hrfl
      have hh : I.objHistory (ys ++ [a]) = I.objHistory ys ++ I.stepEvents ca a :=
        Impl.objHistory_append_singleton ha ht
      rw [hh] at hm
      rcases List.mem_append.mp hm with hm1 | hm2
      · exact ih ha e hm1 op heq
      · cases a with
        | invoke p op' =>
          obtain ⟨_, hcan, _⟩ := ht
          rw [Impl.stepEvents_invoke] at hm2
          cases hres : (I.onInvoke p (ca.proc p).state op').resp with
          | none =>
            rw [hres, List.mem_singleton] at hm2
            rw [hm2] at heq
            injection heq with hp _ hop
            subst hp hop
            rcases hcan with ⟨h0', _, _⟩ | ⟨_, _, hset⟩
            · exact absurd h0' hne.symm
            · exact hset
          | some _ =>
            rw [hres] at hm2
            rcases List.mem_cons.mp hm2 with rfl | hm3
            · injection heq with hp _ hop
              subst hp hop
              rcases hcan with ⟨h0', _, _⟩ | ⟨_, _, hset⟩
              · exact absurd h0' hne.symm
              · exact hset
            · rw [List.mem_singleton.mp hm3] at heq; cases heq
        | step p m? =>
          rw [Impl.stepEvents_step] at hm2
          cases hpd : (ca.proc p).pending with
          | none => rw [hpd] at hm2; cases hm2
          | some _ =>
            cases hres : (I.onStep p (ca.proc p).state m?).resp with
            | none => rw [hpd, hres] at hm2; cases hm2
            | some r =>
              rw [hpd, hres] at hm2
              rw [List.mem_singleton.mp hm2] at heq
              cases heq

/-- A single transition of `tosAlg` projects to a 1- or 2-step `MTr` of `I`. -/
lemma tosProjectStep_mTr {I : Impl P M S ToSOp ToSResp} {p₀ p₁ : P} (hne : p₀ ≠ p₁)
    {c c' : AsyncConfig P M (ToSWrapState S)} {e : AsyncStep P M}
    (hinv : ToSInv p₀ p₁ c) (htr : (tosAlg I p₀ p₁).lts.Tr c e c') :
    (I.lts (tosCanInvoke p₀ p₁)).MTr (tosProjectConfig c)
      (tosProjectStep p₀ p₁ c e) (tosProjectConfig c') := by
  obtain ⟨hen, rfl⟩ := htr
  cases e with
  | mk ep em =>
    have hstep1 : (I.lts (tosCanInvoke p₀ p₁)).Tr (tosProjectConfig c) (.step ep em)
        (I.doStep ep em (tosProjectConfig c)) := ⟨hen, rfl⟩
    dsimp only [tosProjectStep]
    by_cases h0 : ep = p₀ ∧ (c.proc ep).ist.invoked = []
    · obtain ⟨rfl, hinv0⟩ := h0
      simp only [hinv0, true_and, ↓reduceIte]
      have hpend0 : (c.proc ep).ist.pending = none := by
        rcases hinv.inv_p₀ with ⟨_, hp, _, _⟩ | ⟨hi, _, _, _⟩ | ⟨hi, _, _, _⟩
        · exact hp
        · rw [hinv0] at hi; cases hi
        · rw [hinv0] at hi; cases hi
      have hinv2 : (I.lts (tosCanInvoke ep p₁)).Tr
          (I.doStep ep em (tosProjectConfig c)) (.invoke ep .test)
          (tosProjectConfig ((tosAlg I ep p₁).applyStep ⟨ep, em⟩ c)) := by
        refine ⟨?_, ?_, ?_⟩
        · rw [Impl.doStep_proc_self, tosProjectConfig_proc, hpend0]
        · left
          rw [Impl.doStep_proc_self, tosProjectConfig_proc, hpend0]
          exact ⟨rfl, hinv0, rfl⟩
        · ext1
          · rw [tosProjectConfig_msgs, Impl.doInvoke_msgs, Impl.doStep_proc_self,
              tosProjectConfig_proc, hpend0, AsyncSystem.applyStep_msgs]
            dsimp only [tosAlg, tosAlgStep, tosStepProc]
            simp only [hinv0, hpend0, true_and, ↓reduceIte]
            cases em <;> simp [add_assoc]
          · funext q
            rw [tosProjectConfig_proc, AsyncSystem.applyStep_proc]
            dsimp only [tosAlg, tosAlgStep, tosStepProc, tosInvokeProc]
            simp only [hinv0, hpend0, true_and, ↓reduceIte]
            by_cases hqp : q = ep
            · subst hqp
              simp only [Function.update_self, Impl.doInvoke_proc_self, Impl.doStep_proc_self,
                tosProjectConfig_proc, hpend0, hinv0]
              cases (I.onInvoke q (I.onStep q (c.proc q).ist.state em).nextState .test).resp <;> rfl
            · simp [hqp]
      exact LTS.MTr.stepL hstep1 (LTS.MTr.single _ hinv2)
    · simp only [h0, ↓reduceIte]
      by_cases h1 : ep = p₁ ∧ (c.proc ep).ist.invoked = []
      · obtain ⟨rfl, hinv1⟩ := h1
        simp only [hinv1, true_and, ↓reduceIte]
        have hpend1 : (c.proc ep).ist.pending = none := by
          rcases hinv.inv_p₁ with ⟨_, hp, _⟩ | ⟨hi, _, _⟩ | ⟨hi, _, _⟩
          · exact hp
          · rw [hinv1] at hi; cases hi
          · rw [hinv1] at hi; cases hi
        have hinv2 : (I.lts (tosCanInvoke p₀ ep)).Tr
            (I.doStep ep em (tosProjectConfig c)) (.invoke ep .set)
            (tosProjectConfig ((tosAlg I p₀ ep).applyStep ⟨ep, em⟩ c)) := by
          refine ⟨?_, ?_, ?_⟩
          · rw [Impl.doStep_proc_self, tosProjectConfig_proc, hpend1]
          · right
            rw [Impl.doStep_proc_self, tosProjectConfig_proc, hpend1]
            exact ⟨rfl, hinv1, rfl⟩
          · ext1
            · rw [tosProjectConfig_msgs, Impl.doInvoke_msgs, Impl.doStep_proc_self,
                tosProjectConfig_proc, hpend1, AsyncSystem.applyStep_msgs]
              dsimp only [tosAlg, tosAlgStep, tosStepProc]
              simp only [hinv1, hpend1, hne.symm, false_and, true_and, ↓reduceIte]
              cases em <;> simp [add_assoc]
            · funext q
              rw [tosProjectConfig_proc, AsyncSystem.applyStep_proc]
              dsimp only [tosAlg, tosAlgStep, tosStepProc, tosInvokeProc]
              simp only [hinv1, hpend1, hne.symm, false_and, true_and, ↓reduceIte]
              by_cases hqp : q = ep
              · subst hqp
                simp only [Function.update_self, Impl.doInvoke_proc_self, Impl.doStep_proc_self,
                  tosProjectConfig_proc, hpend1, hinv1]
                cases (I.onInvoke q (I.onStep q (c.proc q).ist.state em).nextState .set).resp <;>
                  rfl
              · simp [hqp]
        exact LTS.MTr.stepL hstep1 (LTS.MTr.single _ hinv2)
      · simp only [h1, ↓reduceIte]
        have heq : I.doStep ep em (tosProjectConfig c) =
            tosProjectConfig ((tosAlg I p₀ p₁).applyStep ⟨ep, em⟩ c) := by
          ext1
          · rw [tosProjectConfig_msgs, AsyncSystem.applyStep_msgs]
            dsimp only [tosAlg, tosAlgStep]
            simp only [h0, h1, ↓reduceIte]
            cases em <;> simp
          · funext q
            rw [tosProjectConfig_proc, AsyncSystem.applyStep_proc]
            dsimp only [tosAlg, tosAlgStep, tosStepProc]
            simp only [h0, h1, ↓reduceIte]
            by_cases hqe : q = ep
            · subst hqe
              rw [Function.update_self, Impl.doStep_proc_self, tosProjectConfig_proc]
              cases (c.proc q).ist.pending <;>
                cases (I.onStep q (c.proc q).ist.state em).resp <;> rfl
            · simp [hqe]
        rw [← heq]
        exact LTS.MTr.single _ hstep1

/-- A finite execution of `tosAlg` projects to a finite execution of `I`. -/
lemma tosProjectHist_mTr {I : Impl P M S ToSOp ToSResp} {p₀ p₁ : P} (hne : p₀ ≠ p₁)
    {c c' : AsyncConfig P M (ToSWrapState S)} {xs : List (AsyncStep P M)}
    (hinv : ToSInv p₀ p₁ c) (hmtr : (tosAlg I p₀ p₁).lts.MTr c xs c') :
    (I.lts (tosCanInvoke p₀ p₁)).MTr (tosProjectConfig c)
      (tosProjectHist I p₀ p₁ c xs) (tosProjectConfig c') := by
  induction hmtr with
  | refl => exact LTS.MTr.refl
  | stepL htr _ ih =>
    obtain ⟨hen, rfl⟩ := htr
    exact LTS.MTr.comp _ (tosProjectStep_mTr hne hinv ⟨hen, rfl⟩)
      (ih (tosInv_step hne hinv ⟨hen, rfl⟩))

/-- Projection of concatenated Algorithm-`A` histories distributes over append. -/
lemma tosProjectHist_append {I : Impl P M S ToSOp ToSResp} {p₀ p₁ : P}
    {c c₁ c₂ : AsyncConfig P M (ToSWrapState S)} {xs ys : List (AsyncStep P M)}
    (h₁ : (tosAlg I p₀ p₁).lts.MTr c xs c₁) (h₂ : (tosAlg I p₀ p₁).lts.MTr c₁ ys c₂) :
    tosProjectHist I p₀ p₁ c (xs ++ ys) =
      tosProjectHist I p₀ p₁ c xs ++ tosProjectHist I p₀ p₁ c₁ ys := by
  induction h₁ with
  | refl => rfl
  | stepL htr _ ih =>
    obtain ⟨_, rfl⟩ := htr
    simp only [List.cons_append, tosProjectHist, List.append_assoc, ih h₂]

/-- Project an infinite execution of `tosAlg` onto an infinite execution of `I`. -/
lemma tosProject_omega {I : Impl P M S ToSOp ToSResp} {p₀ p₁ : P} (hne : p₀ ≠ p₁)
    {c₀ : AsyncConfig P M (ToSWrapState S)}
    {ss : ωSequence (AsyncConfig P M (ToSWrapState S))} {xs : ωSequence (AsyncStep P M)}
    (hinv0 : ToSInv p₀ p₁ c₀) (h0 : ss 0 = c₀)
    (homega : (tosAlg I p₀ p₁).lts.OmegaExecution ss xs) :
    ∃ (ssI : ωSequence (ImplConfig P M S ToSOp)) (xsI : ωSequence (ImplAction P M ToSOp))
      (cum : ℕ → ℕ),
      ssI 0 = tosProjectConfig c₀ ∧
      (I.lts (tosCanInvoke p₀ p₁)).OmegaExecution ssI xsI ∧
      StrictMono cum ∧ cum 0 = 0 ∧
      (∀ k, ssI (cum k) = tosProjectConfig (ss k)) ∧
      (∀ q : P, Impl.Correct q xsI ↔ AsyncCorrect q xs) ∧
      (AsyncReliable ss xs → Impl.Reliable ssI xsI) := by
  have : Inhabited (ImplAction P M ToSOp) := ⟨.step p₀ none⟩
  have hinv : ∀ k, ToSInv p₀ p₁ (ss k) := fun k => by
    induction k with
    | zero => rw [h0]; exact hinv0
    | succ k ih => exact tosInv_step hne ih (homega k)
  let segs : ωSequence (List (ImplAction P M ToSOp)) :=
    ωSequence.mk fun k => tosProjectStep p₀ p₁ (ss k) (xs k)
  have hsegs_eq : ∀ k, segs k = tosProjectStep p₀ p₁ (ss k) (xs k) := fun _ => rfl
  have hpos : ∀ k, 0 < (segs k).length := fun k => by
    rw [hsegs_eq k]; dsimp only [tosProjectStep]; split_ifs <;> simp
  have hmtr : ∀ k, (I.lts (tosCanInvoke p₀ p₁)).MTr (tosProjectConfig (ss k)) (segs k)
      (tosProjectConfig (ss (k + 1))) := fun k =>
    tosProjectStep_mTr hne (hinv k) (homega k)
  have hhead : ∀ k, (segs k)[0]'(hpos k) = .step (xs k).proc (xs k).msg := fun k => by
    have h := hsegs_eq k
    dsimp only [tosProjectStep] at h
    split_ifs at h <;> simp [h]
  have hproc_seg : ∀ k a, a ∈ segs k → a.proc = (xs k).proc := by
    intro k a ha
    rw [hsegs_eq k] at ha
    dsimp only [tosProjectStep] at ha
    split_ifs at ha with h0' h1'
    · rcases List.mem_cons.mp ha with rfl | h'
      · rfl
      · rw [List.mem_singleton.mp h']; exact h0'.1.symm
    · rcases List.mem_cons.mp ha with rfl | h'
      · rfl
      · rw [List.mem_singleton.mp h']; exact h1'.1.symm
    · rw [List.mem_singleton.mp ha]; rfl
  obtain ⟨ssI, homegaI, hcum⟩ :=
    LTS.OmegaExecution.flatten_mTr (ts := ωSequence.mk (fun k => tosProjectConfig (ss k))) hmtr hpos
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
    simpa only [ωSequence.cumLen_zero] using h.trans (congrArg tosProjectConfig h0)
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
      obtain ⟨n, hn, hxn⟩ := hrel m (k + 1) hm_at ((hcorr_iff m.dest).mp hcorrI)
      refine ⟨segs.cumLen n, le_trans (by omega : k ≤ n) (hmono.id_le n), ?_⟩
      have h0' : segs.flatten (segs.cumLen n) = (segs n)[0]'(hpos n) := by
        simpa only [Nat.add_zero] using
          ωSequence.flatten_get_add (ls := segs) (n := n) (hpos n) hpos
      rw [h0', hhead n, hxn]

/-- Given a reachable infinite execution `(ss, xs)` of `tosAlg` where at most one process crashes,
`q` is correct, and `q` has a pending operation at `ss t`, 1-resilient lock-freedom forces strictly
more completed operations at some `ss (t + k)`. -/
lemma tos_suffix_inc_completed [Fintype P] {I : Impl P M S ToSOp ToSResp} {p₀ p₁ : P}
    (hne : p₀ ≠ p₁) (hlf : I.IsOneResilientLockFree (tosCanInvoke p₀ p₁))
    {ss : ωSequence (AsyncConfig P M (ToSWrapState S))} {xs : ωSequence (AsyncStep P M)}
    {t : ℕ} {q : P}
    (hr_t : (tosAlg I p₀ p₁).Reachable (ss t))
    (homega : (tosAlg I p₀ p₁).lts.OmegaExecution ss xs)
    (hrel : AsyncReliable ss xs)
    (hcrash : {p : P | ¬ AsyncCorrect p xs}.ncard ≤ 1)
    (hcorr_q : AsyncCorrect q xs)
    (hpend_q : ((tosProjectConfig (ss t)).proc q).pending.isSome = true) :
    ∃ k : ℕ, Impl.totalCompleted (tosProjectConfig (ss t)) <
      Impl.totalCompleted (tosProjectConfig (ss (t + k))) := by
  let ss' : ωSequence (AsyncConfig P M (ToSWrapState S)) := ωSequence.mk fun i => ss (t + i)
  let xs' : ωSequence (AsyncStep P M) := ωSequence.mk fun i => xs (t + i)
  have homega' : (tosAlg I p₀ p₁).lts.OmegaExecution ss' xs' := fun i => by
    change (tosAlg I p₀ p₁).lts.Tr (ss (t + i)) (xs (t + i)) (ss (t + (i + 1)))
    rw [← Nat.add_assoc]
    exact homega (t + i)
  have hcorr_drop : ∀ p, AsyncCorrect p xs' ↔ AsyncCorrect p xs := fun p => by
    constructor
    · intro h k
      obtain ⟨j, hj, hjp⟩ := h k
      exact ⟨t + j, by omega, hjp⟩
    · intro h k
      obtain ⟨j, hj, hjp⟩ := h (t + k)
      exact ⟨j - t, by omega, by simpa [xs', Nat.add_sub_of_le (by omega : t ≤ j)] using hjp⟩
  have hrel' : AsyncReliable ss' xs' := fun m k hm hcm => by
    obtain ⟨j, hj, hjm⟩ := hrel m (t + k) hm ((hcorr_drop m.dest).mp hcm)
    exact ⟨j - t, by omega, by simpa [xs', Nat.add_sub_of_le (by omega : t ≤ j)] using hjm⟩
  obtain ⟨ssI, xsI, cum, hI0, homegaI, hmono, _, hcum, hcorrI, hrelI⟩ :=
    tosProject_omega hne (tosInv_of_reachable hne hr_t) rfl homega'
  have hreachI : I.Reachable (tosCanInvoke p₀ p₁) (tosProjectConfig (ss t)) := by
    obtain ⟨ys, hys⟩ := hr_t
    refine ⟨tosProjectHist I p₀ p₁ (tosAlg I p₀ p₁).initConfig ys, ?_⟩
    rw [← tosProjectConfig_init (I := I) (p₀ := p₀) (p₁ := p₁)]
    exact tosProjectHist_mTr hne (tosInv_init I p₀ p₁) hys
  have hcrashI : Impl.AtMostOneCrash xsI := by
    have hset : {p : P | ¬ Impl.Correct p xsI} = {p : P | ¬ AsyncCorrect p xs} := by
      ext p; simp [hcorrI p, hcorr_drop p]
    rw [Impl.atMostOneCrash_iff, hset]
    exact hcrash
  have hI0' : ssI 0 = tosProjectConfig (ss t) := hI0
  obtain ⟨k, hk⟩ := hlf (tosProjectConfig (ss t)) q hreachI hpend_q ssI xsI hI0' homegaI
    (hrelI hrel') hcrashI ((hcorrI q).mpr ((hcorr_drop q).mpr hcorr_q))
  have hmono_c : Impl.totalCompleted (ssI k) ≤ Impl.totalCompleted (ssI (cum k)) :=
    Impl.mTr_totalCompleted_le (homegaI.extract_mTr (hmono.id_le k))
  have hcum_k : ssI (cum k) = tosProjectConfig (ss (t + k)) := hcum k
  rw [hcum_k] at hmono_c
  exact ⟨k, lt_of_lt_of_le hk hmono_c⟩

/-- In any reachable configuration of `tosAlg`, `(c.proc p₀).testResp = some r` implies
`I.objHistory | p₀ = [.inv p₀ () .test, .resp p₀ () r]`. -/
lemma tosTestResp_eq_objHistory {I : Impl P M S ToSOp ToSResp} {p₀ p₁ : P} (hne : p₀ ≠ p₁)
    {xs : List (AsyncStep P M)} {c : AsyncConfig P M (ToSWrapState S)}
    (hmtr : (tosAlg I p₀ p₁).lts.MTr (tosAlg I p₀ p₁).initConfig xs c) :
    ∀ r, (c.proc p₀).testResp = some r →
      History.procSubhistory (I.objHistory (tosProjectHist I p₀ p₁ (tosAlg I p₀ p₁).initConfig xs))
        p₀ = [.inv p₀ () .test, .resp p₀ () r] := by
  have aux : ∀ {ys c'}, (tosAlg I p₀ p₁).lts.MTr (tosAlg I p₀ p₁).initConfig ys c' →
      match (c'.proc p₀).ist.invoked, (c'.proc p₀).ist.pending, (c'.proc p₀).testResp with
      | [], none, none =>
        History.procSubhistory
          (I.objHistory (tosProjectHist I p₀ p₁ (tosAlg I p₀ p₁).initConfig ys)) p₀ = []
      | [.test], some .test, none =>
        History.procSubhistory
          (I.objHistory (tosProjectHist I p₀ p₁ (tosAlg I p₀ p₁).initConfig ys)) p₀ =
          [.inv p₀ () .test]
      | [.test], none, some r =>
        History.procSubhistory
          (I.objHistory (tosProjectHist I p₀ p₁ (tosAlg I p₀ p₁).initConfig ys)) p₀ =
          [.inv p₀ () .test, .resp p₀ () r]
      | _, _, _ => True := by
    intro ys
    induction ys using List.reverseRecOn with
    | nil => intro c' h'; cases h'; rfl
    | append_singleton ys e ih =>
      intro c' h'
      obtain ⟨c₁, h₁, hsingle⟩ := (LTS.MTr.append_iff _).mp h'
      cases hsingle with
      | stepL htr hrefl =>
        cases hrefl
        have hinv₁ := tosInv_mTr hne (tosInv_init I p₀ p₁) h₁
        have hih := ih h₁
        have hpmtr₁ : (I.lts (tosCanInvoke p₀ p₁)).MTr I.initConfig
            (tosProjectHist I p₀ p₁ (tosAlg I p₀ p₁).initConfig ys) (tosProjectConfig c₁) := by
          rw [← tosProjectConfig_init (I := I) (p₀ := p₀) (p₁ := p₁)]
          exact tosProjectHist_mTr hne (tosInv_init I p₀ p₁) h₁
        have hpmtr₂ := tosProjectStep_mTr hne hinv₁ htr
        have hhist : I.objHistory (tosProjectHist I p₀ p₁ (tosAlg I p₀ p₁).initConfig (ys ++ [e])) =
            I.objHistory (tosProjectHist I p₀ p₁ (tosAlg I p₀ p₁).initConfig ys) ++
              I.objHistoryFrom (tosProjectConfig c₁) (tosProjectStep p₀ p₁ c₁ e) := by
          rw [tosProjectHist_append h₁ (LTS.MTr.single _ htr)]
          simp only [tosProjectHist, List.append_nil]
          exact Impl.objHistory_append hpmtr₁ hpmtr₂
        obtain ⟨_, rfl⟩ := htr
        by_cases h0 : e.proc = p₀
        · rcases hinv₁.inv_p₀ with ⟨hi, hp, hc, hr⟩ | ⟨hi, hp, hc, hr⟩ | ⟨hi, hp, hc, hr⟩
          · rw [hi, hp, hr] at hih
            have hstep_eq : tosProjectStep p₀ p₁ c₁ e = [.step p₀ e.msg, .invoke p₀ .test] := by
              simp [tosProjectStep, h0, hi]
            rw [hhist, hstep_eq, History.procSubhistory_append, hih]
            rw [AsyncSystem.applyStep_proc]
            dsimp only [tosAlg]
            rw [h0, Function.update_self]
            dsimp only [tosAlgStep, tosStepProc, tosInvokeProc]
            simp only [hi, hp, hc, hr, List.nil_append, true_and, ↓reduceIte]
            cases hres :
                (I.onInvoke p₀ (I.onStep p₀ (c₁.proc p₀).ist.state e.msg).nextState .test).resp <;>
              simp [Impl.stepEvents_step, Impl.stepEvents_invoke, Impl.doStep_proc_self,
                hp, hres, History.procSubhistory_cons]
          · rw [hi, hp, hr] at hih
            have hstep_eq : tosProjectStep p₀ p₁ c₁ e = [.step p₀ e.msg] := by
              simp [tosProjectStep, h0, hi]
            rw [hhist, hstep_eq, History.procSubhistory_append, hih]
            rw [AsyncSystem.applyStep_proc]
            dsimp only [tosAlg]
            rw [h0, Function.update_self]
            dsimp only [tosAlgStep, tosStepProc]
            simp only [hi, hp, hc, hr, List.cons_ne_nil, and_false, ↓reduceIte]
            cases hres : (I.onStep p₀ (c₁.proc p₀).ist.state e.msg).resp <;>
              simp [Impl.stepEvents_step, hp, hres, History.procSubhistory_cons]
          · obtain ⟨r, hr_eq⟩ := Option.isSome_iff_exists.mp hr
            rw [hi, hp, hr_eq] at hih
            have hstep_eq : tosProjectStep p₀ p₁ c₁ e = [.step p₀ e.msg] := by
              simp [tosProjectStep, h0, hi]
            rw [hhist, hstep_eq, History.procSubhistory_append, hih]
            rw [AsyncSystem.applyStep_proc]
            dsimp only [tosAlg]
            rw [h0, Function.update_self]
            dsimp only [tosAlgStep, tosStepProc]
            simp only [hi, hp, hc, hr_eq, List.cons_ne_nil, and_false, ↓reduceIte]
            simp [Impl.stepEvents_step, hp]
        · have hno_ev : History.procSubhistory
              (I.objHistoryFrom (tosProjectConfig c₁) (tosProjectStep p₀ p₁ c₁ e)) p₀ = [] := by
            dsimp only [tosProjectStep]
            split_ifs with h0' h1'
            · exact absurd h0'.1 h0
            · simp only [Impl.objHistoryFrom_cons, Impl.objHistoryFrom_nil, List.append_nil,
                History.procSubhistory_append]
              rw [Impl.stepEvents_proc I _ (.step e.proc e.msg) (Ne.symm h0),
                Impl.stepEvents_proc I _ (.invoke p₁ .set) hne]
              rfl
            · simp only [Impl.objHistoryFrom_cons, Impl.objHistoryFrom_nil, List.append_nil]
              exact Impl.stepEvents_proc I _ (.step e.proc e.msg) (Ne.symm h0)
          rw [hhist, History.procSubhistory_append, hno_ev, List.append_nil]
          rw [AsyncSystem.applyStep_proc_ne _ e c₁ (Ne.symm h0)]
          exact hih
  intro r hr
  have hinv := tosInv_mTr hne (tosInv_init I p₀ p₁) hmtr
  have h := aux hmtr
  rcases hinv.inv_p₀ with ⟨_, _, _, hnone⟩ | ⟨_, _, _, hnone⟩ | ⟨hi, hp, _, _⟩
  · rw [hr] at hnone; cases hnone
  · rw [hr] at hnone; cases hnone
  · simpa only [hi, hp, hr] using h

/-- Under linearizability against `tosSpec`, once `p₀` completes its `test`, `tosOutcome p₀ c` is
`some b` for a Boolean `b`. -/
lemma tosOutcome_isSome_of_completed {I : Impl P M S ToSOp ToSResp} {p₀ p₁ : P}
    (hne : p₀ ≠ p₁) (hlin : I.IsLinearizableImpl (tosCanInvoke p₀ p₁) (tosSpec P))
    {c : AsyncConfig P M (ToSWrapState S)}
    (hr : (tosAlg I p₀ p₁).Reachable c) (hcomp : (c.proc p₀).ist.completed = 1) :
    ∃ b : Bool, tosOutcome p₀ c = some b := by
  obtain ⟨xs, hmtr⟩ := hr
  have hinv := tosInv_mTr hne (tosInv_init I p₀ p₁) hmtr
  rcases hinv.inv_p₀ with ⟨_, _, hc0, _⟩ | ⟨_, _, hc0, _⟩ | ⟨_, _, _, hsome⟩
  · omega
  · omega
  · obtain ⟨r, hr_eq⟩ := Option.isSome_iff_exists.mp hsome
    have hsub := tosTestResp_eq_objHistory hne hmtr r hr_eq
    obtain ⟨f, hf⟩ := hlin
    have hvalid : I.ValidHist (tosCanInvoke p₀ p₁)
        (tosProjectHist I p₀ p₁ (tosAlg I p₀ p₁).initConfig xs) := by
      refine ⟨tosProjectConfig c, ?_⟩
      rw [← tosProjectConfig_init (I := I) (p₀ := p₀) (p₁ := p₁)]
      exact tosProjectHist_mTr hne (tosInv_init I p₀ p₁) hmtr
    have hflin := hf _ hvalid
    obtain ⟨calls, hcalls⟩ := Impl.exists_calls_of_isLinearizationOf hflin
    have hpre := Impl.procSubhistory_prefix_of_isLinearizationOf hflin p₀
    rw [History.procSubhistory_complete, hsub, hcalls,
      History.procSubhistory_flatMap_toEvents] at hpre
    have hcomp_eq : History.complete
        ([.inv p₀ () .test, .resp p₀ () r] : SingleObjHist P ToSOp ToSResp) =
        [.inv p₀ () .test, .resp p₀ () r] := by simp [History.complete]
    rw [hcomp_eq] at hpre
    obtain ⟨c0, _, hflt, _, hop, hres⟩ := extract_first_proc_call hpre
    have hc0_mem : c0 ∈ calls := (List.mem_filter.mp (hflt ▸ List.mem_cons_self)).1
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hc0_mem
    obtain ⟨_, _, _, hmem_spec, _, _⟩ := hflin
    rw [hcalls, mem_tosSpec_flatMap_iff] at hmem_spec
    have hspec_i := hmem_spec i hi
    rw [hop, hres] at hspec_i
    exact ⟨(calls.take i).any (fun c => decide (c.op = .set)), by simp [tosOutcome, hr_eq, hspec_i]⟩

end ToSAlgProof

end Papers.arxiv_2108_01651
