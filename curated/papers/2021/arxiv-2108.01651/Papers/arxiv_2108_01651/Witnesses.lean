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

public import Papers.arxiv_2108_01651.ProgressComparison
import Papers.arxiv_2108_01651.TestOrSetAlg
import CslibFrontier.Computability.Distributed.ConcurrentObjects.Linearizability.CallIndex
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FinCases

/-!
# Non-Vacuity and Sharpness Witnesses

Constructs concrete intended-domain asynchronous message-passing implementations witnessing:
* Non-vacuity of `Impl.IsNonblocking` and Observation `obs:one` on `Fin 4`;
* Sharpness of Theorem 1 (`thm:ToS`) when dropping strong linearizability (`immediateImpl` is
  1-resilient lock-free on `Fin 2`);
* Sharpness of Theorems 1 and 2 (`thm:ToS`, `thm:2W1R`) when dropping 1-resilient lock-freedom
  (`centralCoordImpl` on `Fin 2` is strongly linearizable for any deterministic sequential state
  machine, hence strongly linearizable for Test-or-Set and write strongly-linearizable for a
  2W1R register).
-/

public section

namespace Papers.arxiv_2108_01651

open Cslib Cslib.Distributed.ConcurrentObjects

private lemma fin2_eq_zero_or_one (p : Fin 2) : p = 0 ∨ p = 1 := by
  fin_cases p <;> simp

/-! ### Immediate-Response Witness -/

/-- Immediate-response implementation returning a fixed `defaultResp` on every invocation without
sending messages. -/
@[expose]
def immediateImpl (P Op Resp : Type*) (defaultResp : Resp) : Impl P Empty Unit Op Resp where
  init _ := ()
  onInvoke _ _ _ := ⟨(), 0, some defaultResp⟩
  onStep _ _ _ := ⟨(), 0, none⟩

/-- Every `immediateImpl` satisfies `IsNonblocking`: every active client step is an immediate
completing invocation. -/
theorem immediateImpl_isNonblocking {P Op Resp : Type*} [Fintype P] [DecidableEq P]
    (defaultResp : Resp) (clients servers : Finset P) :
    (immediateImpl P Op Resp defaultResp).IsNonblocking clients servers := by
  intro ss xs h0 homega _ ⟨p, _, hact⟩ _ k _
  have hno_pend : ∀ n, ((ss n).proc p).pending = none := by
    intro n
    induction n with
    | zero => rw [h0]; rfl
    | succ n ih =>
      have htr := homega n
      cases ha : xs n with
      | invoke q op =>
        rw [ha] at htr; obtain ⟨_, _, hnext⟩ := htr; rw [hnext]
        by_cases hpq : p = q
        · subst hpq; rw [Impl.doInvoke_proc_self]; rfl
        · rw [Impl.doInvoke_proc_ne _ hpq]; exact ih
      | step q m? =>
        rw [ha] at htr; obtain ⟨_, hnext⟩ := htr; rw [hnext]
        by_cases hpq : p = q
        · subst hpq; rw [Impl.doStep_proc_self, ih]
        · rw [Impl.doStep_proc_ne _ hpq]; exact ih
  obtain ⟨j, hj, hjp, hinv_or_pend⟩ := hact k
  rcases hinv_or_pend with ⟨op, hj_eq⟩ | hpend_some
  · refine ⟨j + 1, by omega, ?_⟩
    have htr := homega j; rw [hj_eq] at htr; obtain ⟨_, _, hnext⟩ := htr
    have hle := Impl.mTr_totalCompleted_le (homega.extract_mTr hj)
    have hlt : Impl.totalCompleted (ss j) < Impl.totalCompleted (ss (j + 1)) := by
      refine Finset.sum_lt_sum (fun q _ => Impl.tr_completed_le (homega j) q)
        ⟨p, Finset.mem_univ p, ?_⟩
      rw [hnext, Impl.doInvoke_proc_self]
      exact Nat.lt_succ_self _
    omega
  · rw [hno_pend j] at hpend_some; cases hpend_some

/-- Non-vacuity of Observation `obs:one`: there exists a concrete nonblocking implementation on
`Fin 4` (`c = 2` clients, `s = 2` servers). -/
theorem witness_nonblocking_fin4 :
    let clients : Finset (Fin 4) := {0, 1}
    let servers : Finset (Fin 4) := {2, 3}
    (immediateImpl (Fin 4) Unit ℕ 0).IsNonblocking clients servers :=
  immediateImpl_isNonblocking 0 {0, 1} {2, 3}

/-- Sharpness witness dropping strong linearizability from Theorem 1 (`thm:ToS`): `immediateImpl`
is 1-resilient lock-free on `Fin 2`. -/
theorem witness_tos_lockFree_without_strongLin :
    (immediateImpl (Fin 2) ToSOp ToSResp (.testVal false)).IsOneResilientLockFree
      (tosCanInvoke 0 1) := by
  intro C p hreach hpend
  obtain ⟨xs, hmtr⟩ := hreach
  have hno_pend : ∀ (ys : List (ImplAction (Fin 2) Empty ToSOp))
      (c : ImplConfig (Fin 2) Empty Unit ToSOp),
      ((immediateImpl (Fin 2) ToSOp ToSResp (.testVal false)).lts (tosCanInvoke 0 1)).MTr
        (immediateImpl (Fin 2) ToSOp ToSResp (.testVal false)).initConfig ys c →
      (c.proc p).pending = none := by
    intro ys c hm
    induction ys using List.reverseRecOn generalizing c with
    | nil => cases hm; rfl
    | append_singleton zs a ih =>
      obtain ⟨c₁, h₁, hs⟩ := (LTS.MTr.append_iff _).mp hm
      cases hs with
      | stepL htr hrefl =>
        cases hrefl
        have ih' := ih c₁ h₁
        cases a with
        | invoke q op =>
          obtain ⟨_, _, rfl⟩ := htr
          by_cases hpq : p = q
          · subst hpq; rw [Impl.doInvoke_proc_self]; rfl
          · rw [Impl.doInvoke_proc_ne _ hpq]; exact ih'
        | step q m? =>
          obtain ⟨_, rfl⟩ := htr
          by_cases hpq : p = q
          · subst hpq; rw [Impl.doStep_proc_self, ih']
          · rw [Impl.doStep_proc_ne _ hpq]; exact ih'
  rw [hno_pend xs C hmtr] at hpend
  cases hpend

/-! ### Centralized Coordinator Witness (Strongly Linearizable, Not 1-Resilient) -/

/-- Messages of the 2-process centralized coordinator implementation (`p₁ = 1` is coordinator,
`p₀ = 0` sends RPC requests). -/
inductive CoordMsg (Op Resp : Type*) where
  /-- Request from process `0` to coordinator `1`. -/
  | req (op : Op)
  /-- Reply from coordinator `1` back to process `0`. -/
  | reply (res : Resp)
  deriving @[expose] DecidableEq

/-- Centralized coordinator implementation on `Fin 2` for any deterministic sequential state machine
`(State, initState, step)`: process `1` executes its own operations locally and serializes process
`0`'s operations via request/reply messages. Strongly linearizable (not 1-resilient lock-free if
process `1` crashes). -/
@[expose]
def centralCoordImpl {State Op Resp : Type*} (initState : State)
    (step : State → Op → State × Resp) :
    Impl (Fin 2) (CoordMsg Op Resp) State Op Resp where
  init _ := initState
  onInvoke p st op :=
    if p = 1 then
      let sr := step st op
      ⟨sr.1, 0, some sr.2⟩
    else
      ⟨st, {⟨1, .req op⟩}, none⟩
  onStep p st m? :=
    if p = 1 then
      match m? with
      | some (.req op) =>
        let sr := step st op
        ⟨sr.1, {⟨0, .reply sr.2⟩}, none⟩
      | _ => ⟨st, 0, none⟩
    else
      match m? with
      | some (.reply r) => ⟨st, 0, some r⟩
      | _ => ⟨st, 0, none⟩

/-- Strong linearization function for `centralCoordImpl`: appends each call at its exact
linearization point (coordinator `1`'s `.invoke 1 op` or `.step 1 (some (.req op))`), returning
the call list along with the current coordinator state. -/
@[expose]
def coordLinAux {State Op Resp : Type*} (step : State → Op → State × Resp) :
    State → List (ImplAction (Fin 2) (CoordMsg Op Resp) Op) →
      State × List (OpCall (Fin 2) (fun _ : Unit => Op) (fun _ : Unit => Resp))
  | st, [] => (st, [])
  | st, .invoke 1 op :: rest =>
    let sr := step st op
    let res := coordLinAux step sr.1 rest
    (res.1, ⟨1, (), op, sr.2⟩ :: res.2)
  | st, .step 1 (some (.req op)) :: rest =>
    let sr := step st op
    let res := coordLinAux step sr.1 rest
    (res.1, ⟨0, (), op, sr.2⟩ :: res.2)
  | st, _ :: rest => coordLinAux step st rest

private lemma coordLinAux_append {State Op Resp : Type*} (step : State → Op → State × Resp)
    (st : State) (xs ys : List (ImplAction (Fin 2) (CoordMsg Op Resp) Op)) :
    coordLinAux step st (xs ++ ys) =
      let r1 := coordLinAux step st xs
      let r2 := coordLinAux step r1.1 ys
      (r2.1, r1.2 ++ r2.2) := by
  induction xs generalizing st with
  | nil => simp [coordLinAux]
  | cons a rest ih =>
    cases a with
    | invoke p op =>
      rcases fin2_eq_zero_or_one p with rfl | rfl <;> simp [coordLinAux, ih]
    | step p m? =>
      rcases fin2_eq_zero_or_one p with rfl | rfl
      · simp [coordLinAux, ih]
      · cases m? with
        | none => simp [coordLinAux, ih]
        | some msg => cases msg <;> simp [coordLinAux, ih]

private lemma coordLinAux_evalMachine {State Op Resp : Type*} (step : State → Op → State × Resp)
    (st : State) (xs : List (ImplAction (Fin 2) (CoordMsg Op Resp) Op)) :
    SeqSpec.evalMachine () step st ((coordLinAux step st xs).2.flatMap OpCall.toEvents) := by
  induction xs generalizing st with
  | nil => simp [coordLinAux, SeqSpec.evalMachine]
  | cons a rest ih =>
    cases a with
    | invoke p op =>
      rcases fin2_eq_zero_or_one p with rfl | rfl
      · exact ih st
      · change SeqSpec.evalMachine () step st
          (.inv 1 () op :: .resp 1 () (step st op).2 ::
            (coordLinAux step (step st op).1 rest).2.flatMap OpCall.toEvents)
        exact ⟨rfl, rfl, rfl, rfl, ih (step st op).1⟩
    | step p m? =>
      rcases fin2_eq_zero_or_one p with rfl | rfl
      · exact ih st
      · cases m? with
        | none => exact ih st
        | some msg =>
          cases msg with
          | req op =>
            change SeqSpec.evalMachine () step st
              (.inv 0 () op :: .resp 0 () (step st op).2 ::
                (coordLinAux step (step st op).1 rest).2.flatMap OpCall.toEvents)
            exact ⟨rfl, rfl, rfl, rfl, ih (step st op).1⟩
          | reply r => exact ih st

section CentralCoordProof

variable {State Op Resp : Type*} [DecidableEq Op] [DecidableEq Resp]

private lemma coord_inv {initState : State} {step : State → Op → State × Resp}
    {canInvoke : CanInvoke (Fin 2) Op}
    {xs : List (ImplAction (Fin 2) (CoordMsg Op Resp) Op)}
    {c : ImplConfig (Fin 2) (CoordMsg Op Resp) State Op}
    (hmtr : ((centralCoordImpl initState step).lts canInvoke).MTr
      (centralCoordImpl initState step).initConfig xs c) :
    let lin := coordLinAux step initState xs
    let H := (centralCoordImpl initState step).objHistory xs
    lin.1 = (c.proc 1).state ∧
    (c.proc 1).pending = none ∧
    History.procSubhistory (lin.2.flatMap OpCall.toEvents) 1 = History.procSubhistory H 1 ∧
    (((c.proc 0).pending = none ∧ c.msgs = 0 ∧
        History.procSubhistory (lin.2.flatMap OpCall.toEvents) 0 = History.procSubhistory H 0) ∨
      (∃ op, (c.proc 0).pending = some op ∧ c.msgs = {⟨1, .req op⟩} ∧
        History.procSubhistory (lin.2.flatMap OpCall.toEvents) 0 ++ [.inv 0 () op] =
          History.procSubhistory H 0) ∨
      (∃ op r, (c.proc 0).pending = some op ∧ c.msgs = {⟨0, .reply r⟩} ∧
        History.procSubhistory (lin.2.flatMap OpCall.toEvents) 0 =
          History.procSubhistory H 0 ++ [.resp 0 () r])) := by
  induction xs using List.reverseRecOn generalizing c with
  | nil =>
    cases hmtr
    exact ⟨rfl, rfl, rfl, Or.inl ⟨rfl, rfl, rfl⟩⟩
  | append_singleton ys a ih =>
    obtain ⟨c₁, h₁, hsingle⟩ := (LTS.MTr.append_iff _).mp hmtr
    cases hsingle with
    | stepL htr hrefl =>
      cases hrefl
      obtain ⟨hst, hp1, hsub1, h0cases⟩ := ih h₁
      have hhist : (centralCoordImpl initState step).objHistory (ys ++ [a]) =
          (centralCoordImpl initState step).objHistory ys ++
            (centralCoordImpl initState step).stepEvents c₁ a :=
        Impl.objHistory_append_singleton h₁ htr
      dsimp only
      rw [coordLinAux_append, hhist]
      dsimp only
      rw [hst]
      cases a with
      | invoke p op =>
        obtain ⟨hp_none, _, rfl⟩ := htr
        rcases fin2_eq_zero_or_one p with rfl | rfl
        · rcases h0cases with ⟨_, hmsgs, hsub0⟩ | ⟨_, hp0, _, _⟩ | ⟨_, _, hp0, _, _⟩
          · refine ⟨rfl, hp1, ?_, Or.inr (Or.inl ⟨op, ?_, ?_, ?_⟩)⟩
            · simp [coordLinAux, History.procSubhistory_append, Impl.stepEvents_invoke,
                centralCoordImpl, History.procSubhistory_cons, hsub1]
            · simp [Impl.doInvoke_proc_self, centralCoordImpl]
            · simp [centralCoordImpl, hmsgs]
            · simp [coordLinAux, History.procSubhistory_append, Impl.stepEvents_invoke,
                centralCoordImpl, History.procSubhistory_cons, hsub0]
          · rw [hp_none] at hp0; cases hp0
          · rw [hp_none] at hp0; cases hp0
        · refine ⟨by simp [coordLinAux, Impl.doInvoke_proc_self, centralCoordImpl],
            by simp [Impl.doInvoke_proc_self, centralCoordImpl], ?_, ?_⟩
          · simp [coordLinAux, List.flatMap_append, OpCall.toEvents,
              History.procSubhistory_append, Impl.stepEvents_invoke, centralCoordImpl,
              History.procSubhistory_cons, hsub1]
          · rcases h0cases with ⟨hp0, hmsgs, hsub0⟩ | ⟨op', hp0, hmsgs, hsub0⟩ |
              ⟨op', r, hp0, hmsgs, hsub0⟩
            · left
              refine ⟨by simp [hp0], by simp [centralCoordImpl, hmsgs],
                by simp [coordLinAux, List.flatMap_append, OpCall.toEvents,
                  History.procSubhistory_append, Impl.stepEvents_invoke, centralCoordImpl,
                  History.procSubhistory_cons, hsub0]⟩
            · right; left
              refine ⟨op', by simp [hp0], by simp [centralCoordImpl, hmsgs],
                by simp [coordLinAux, List.flatMap_append, OpCall.toEvents,
                  History.procSubhistory_append, Impl.stepEvents_invoke, centralCoordImpl,
                  History.procSubhistory_cons, hsub0]⟩
            · right; right
              refine ⟨op', r, by simp [hp0], by simp [centralCoordImpl, hmsgs],
                by simp [coordLinAux, List.flatMap_append, OpCall.toEvents,
                  History.procSubhistory_append, Impl.stepEvents_invoke, centralCoordImpl,
                  History.procSubhistory_cons, hsub0]⟩
      | step p m? =>
        obtain ⟨hen, rfl⟩ := htr
        rcases fin2_eq_zero_or_one p with rfl | rfl
        · cases m? with
          | none =>
            refine ⟨rfl, hp1, ?_, ?_⟩
            · simp [coordLinAux, Impl.stepEvents_step, centralCoordImpl, hsub1]
            · rcases h0cases with ⟨hp0, hmsgs, hsub0⟩ | ⟨op', hp0, hmsgs, hsub0⟩ |
                ⟨op', r, hp0, hmsgs, hsub0⟩
              · left
                exact ⟨by simp [Impl.doStep_proc_self, centralCoordImpl, hp0],
                  by simp [centralCoordImpl, hmsgs],
                  by simp [coordLinAux, Impl.stepEvents_step, centralCoordImpl, hp0, hsub0]⟩
              · right; left
                exact ⟨op', by simp [Impl.doStep_proc_self, centralCoordImpl, hp0],
                  by simp [centralCoordImpl, hmsgs],
                  by simp [coordLinAux, Impl.stepEvents_step, centralCoordImpl, hp0, hsub0]⟩
              · right; right
                exact ⟨op', r, by simp [Impl.doStep_proc_self, centralCoordImpl, hp0],
                  by simp [centralCoordImpl, hmsgs],
                  by simp [coordLinAux, Impl.stepEvents_step, centralCoordImpl, hp0, hsub0]⟩
          | some msg =>
            have hmem := hen msg rfl
            rcases h0cases with ⟨_, hmsgs, _⟩ | ⟨_, _, hmsgs, _⟩ | ⟨op', r, hp0, hmsgs, hsub0⟩
            · rw [hmsgs] at hmem; cases hmem
            · rw [hmsgs] at hmem
              have heq := Multiset.mem_singleton.mp hmem
              cases heq
            · rw [hmsgs] at hmem
              have heq := Multiset.mem_singleton.mp hmem
              injection heq with _ hmsg; subst hmsg
              refine ⟨rfl, hp1, ?_, Or.inl ⟨?_, ?_, ?_⟩⟩
              · simp [coordLinAux, History.procSubhistory_append, Impl.stepEvents_step,
                  centralCoordImpl, hp0, History.procSubhistory_cons, hsub1]
              · simp [Impl.doStep_proc_self, centralCoordImpl, hp0]
              · simp [centralCoordImpl, hmsgs]
              · simp [coordLinAux, History.procSubhistory_append, Impl.stepEvents_step,
                  centralCoordImpl, hp0, History.procSubhistory_cons, hsub0]
        · cases m? with
          | none =>
            refine ⟨by simp [coordLinAux, Impl.doStep_proc_self, centralCoordImpl],
              by simp [Impl.doStep_proc_self, centralCoordImpl, hp1], ?_, ?_⟩
            · simp [coordLinAux, Impl.stepEvents_step, centralCoordImpl, hp1, hsub1]
            · rcases h0cases with ⟨hp0, hmsgs, hsub0⟩ | ⟨op', hp0, hmsgs, hsub0⟩ |
                ⟨op', r, hp0, hmsgs, hsub0⟩
              · left
                exact ⟨by simp [hp0], by simp [centralCoordImpl, hmsgs],
                  by simp [coordLinAux, Impl.stepEvents_step, centralCoordImpl, hp1, hsub0]⟩
              · right; left
                exact ⟨op', by simp [hp0], by simp [centralCoordImpl, hmsgs],
                  by simp [coordLinAux, Impl.stepEvents_step, centralCoordImpl, hp1, hsub0]⟩
              · right; right
                exact ⟨op', r, by simp [hp0], by simp [centralCoordImpl, hmsgs],
                  by simp [coordLinAux, Impl.stepEvents_step, centralCoordImpl, hp1, hsub0]⟩
          | some msg =>
            have hmem := hen msg rfl
            rcases h0cases with ⟨_, hmsgs, _⟩ | ⟨op', hp0, hmsgs, hsub0⟩ | ⟨_, _, _, hmsgs, _⟩
            · rw [hmsgs] at hmem; cases hmem
            · rw [hmsgs] at hmem
              have heq := Multiset.mem_singleton.mp hmem
              injection heq with _ hmsg; subst hmsg
              refine ⟨by simp [coordLinAux, Impl.doStep_proc_self, centralCoordImpl],
                by simp [Impl.doStep_proc_self, centralCoordImpl, hp1], ?_,
                Or.inr (Or.inr ⟨op', (step (c₁.proc 1).state op').2, ?_, ?_, ?_⟩)⟩
              · simp [coordLinAux, List.flatMap_append, OpCall.toEvents,
                  History.procSubhistory_append, Impl.stepEvents_step, centralCoordImpl, hp1,
                  History.procSubhistory_cons, hsub1]
              · simp [hp0]
              · simp [centralCoordImpl, hmsgs]
              · simp only [coordLinAux, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
                  OpCall.toEvents, List.append_nil, History.procSubhistory_append,
                  History.procSubhistory_cons, Event.proc_inv, Event.proc_resp, ↓reduceIte,
                  History.procSubhistory_nil, Impl.stepEvents_step, hp1]
                rw [← hsub0, List.append_assoc]
                rfl
            · rw [hmsgs] at hmem
              have heq := Multiset.mem_singleton.mp hmem
              cases heq

private lemma coord_prec_order {initState : State} {step : State → Op → State × Resp}
    {canInvoke : CanInvoke (Fin 2) Op}
    {xs : List (ImplAction (Fin 2) (CoordMsg Op Resp) Op)}
    {c : ImplConfig (Fin 2) (CoordMsg Op Resp) State Op}
    (hmtr : ((centralCoordImpl initState step).lts canInvoke).MTr
      (centralCoordImpl initState step).initConfig xs c) :
    let lin := (coordLinAux step initState xs).2
    let H := (centralCoordImpl initState step).objHistory xs
    ∀ e₀ e₁ : OpId (Fin 2), History.IsCompletedOp H e₀ →
      History.IsCompletedOp (lin.flatMap OpCall.toEvents) e₁ →
      History.prec H e₀ e₁ → History.prec (lin.flatMap OpCall.toEvents) e₀ e₁ := by
  induction xs using List.reverseRecOn generalizing c with
  | nil =>
    cases hmtr
    dsimp only
    intro e₀ _ hc₀ _ _
    rw [History.isCompletedOp_iff_lt_length] at hc₀
    simp at hc₀
  | append_singleton ys a ih =>
    obtain ⟨c₁, h₁, hsingle⟩ := (LTS.MTr.append_iff _).mp hmtr
    cases hsingle with
    | stepL htr hrefl =>
      cases hrefl
      obtain ⟨hst, hp1, hsub1, h0cases⟩ := coord_inv h₁
      have hhist : (centralCoordImpl initState step).objHistory (ys ++ [a]) =
          (centralCoordImpl initState step).objHistory ys ++
            (centralCoordImpl initState step).stepEvents c₁ a :=
        Impl.objHistory_append_singleton h₁ htr
      set Hy := (centralCoordImpl initState step).objHistory ys
      set ly := (coordLinAux step initState ys).2
      dsimp only
      rw [coordLinAux_append, hhist]
      dsimp only
      rw [hst]
      change History.procSubhistory (ly.flatMap OpCall.toEvents) 1 =
        History.procSubhistory Hy 1 at hsub1
      change ((c₁.proc 0).pending = none ∧ c₁.msgs = 0 ∧
          History.procSubhistory (ly.flatMap OpCall.toEvents) 0 = History.procSubhistory Hy 0) ∨
        (∃ op, (c₁.proc 0).pending = some op ∧ c₁.msgs = {⟨1, .req op⟩} ∧
          History.procSubhistory (ly.flatMap OpCall.toEvents) 0 ++ [.inv 0 () op] =
            History.procSubhistory Hy 0) ∨
        (∃ op r, (c₁.proc 0).pending = some op ∧ c₁.msgs = {⟨0, .reply r⟩} ∧
          History.procSubhistory (ly.flatMap OpCall.toEvents) 0 =
            History.procSubhistory Hy 0 ++ [.resp 0 () r]) at h0cases
      have hprec_append : ∀ (L₁ L₂ : SingleObjHist (Fin 2) Op Resp) (u w : OpId (Fin 2)),
          History.prec L₁ u w → History.prec (L₁ ++ L₂) u w := by
        intro L₁ L₂ u w ⟨r, i, hr, hi, hlt⟩
        dsimp only [History.respPos, History.invPos] at hr hi
        have hlr := (History.nthProcPos_isSome_iff u.proc L₁ (2 * u.idx + 1)).mp (by rw [hr]; rfl)
        have hli := (History.nthProcPos_isSome_iff w.proc L₁ (2 * w.idx)).mp (by rw [hi]; rfl)
        exact ⟨r, i, (History.nthProcPos_append_left L₂ hlr).trans hr,
          (History.nthProcPos_append_left L₂ hli).trans hi, hlt⟩
      have hprec_new_call : ∀ (ca : OpCall (Fin 2) (fun _ : Unit => Op) (fun _ : Unit => Resp))
          (u w : OpId (Fin 2)),
          History.IsCompletedOp (ly.flatMap OpCall.toEvents) u →
          ¬ History.IsCompletedOp (ly.flatMap OpCall.toEvents) w →
          History.IsCompletedOp ((ly ++ [ca]).flatMap OpCall.toEvents) w →
          History.prec ((ly ++ [ca]).flatMap OpCall.toEvents) u w := by
        intro ca u w hcu hnw hcw
        rw [History.isCompletedOp_iff_lt_length, History.procSubhistory_flatMap_toEvents,
          History.length_flatMap_toEvents, length_filter_proc_eq_countProcCalls] at hcu hnw hcw
        have hu_lt : u.idx < countProcCalls u.proc ly := by omega
        obtain ⟨iu, hiu, hopu⟩ := exists_opIdAt_of_lt_countProcCalls ly u hu_lt
        have hw_eq : w = opIdAt (ly ++ [ca]) ly.length (by simp) := by
          have hwp : w.proc = ca.proc := by
            by_contra hne
            have hcnt : countProcCalls w.proc (ly ++ [ca]) = countProcCalls w.proc ly := by
              rw [← length_filter_proc_eq_countProcCalls, ← length_filter_proc_eq_countProcCalls,
                List.filter_append]
              simp [List.filter, Ne.symm hne]
            omega
          have hcnt : countProcCalls w.proc (ly ++ [ca]) = countProcCalls w.proc ly + 1 := by
            rw [← length_filter_proc_eq_countProcCalls, ← length_filter_proc_eq_countProcCalls,
              List.filter_append]
            simp [List.filter, hwp]
          unfold opIdAt
          simp only [List.getElem_append_right (le_refl _), Nat.sub_self, List.getElem_cons_zero,
            List.take_left]
          cases w with
          | mk wp wi =>
            dsimp only at hwp hcu hnw hcw hcnt ⊢
            subst hwp
            congr 1; omega
        have hu_eq : u = opIdAt (ly ++ [ca]) iu (by simp; omega) := by
          unfold opIdAt at hopu ⊢
          rw [List.getElem_append_left hiu, List.take_append_of_le_length (Nat.le_of_lt hiu)]
          exact hopu.symm
        rw [hu_eq, hw_eq, prec_flatMap_toEvents_opIdAt_iff]
        exact hiu
      have hHy_sub_ly : ∀ u : OpId (Fin 2),
          History.IsCompletedOp Hy u → History.IsCompletedOp (ly.flatMap OpCall.toEvents) u := by
        intro u hcu
        rw [History.isCompletedOp_iff_lt_length] at hcu ⊢
        rcases fin2_eq_zero_or_one u.proc with hu0 | hu1
        · rw [hu0] at hcu ⊢
          rcases h0cases with ⟨_, _, hsub0⟩ | ⟨op, _, _, hsub0⟩ | ⟨_, _, _, _, hsub0⟩
          · rw [hsub0]; exact hcu
          · rw [← hsub0, List.length_append] at hcu
            have heven :
                (History.procSubhistory (ly.flatMap OpCall.toEvents) 0).length % 2 = 0 := by
              rw [History.procSubhistory_flatMap_toEvents, History.length_flatMap_toEvents]; omega
            simp at hcu; omega
          · rw [hsub0, List.length_append]; simp; omega
        · rw [hu1] at hcu ⊢; rw [hsub1]; exact hcu
      intro e₀ e₁ hc₀ hc₁ hprec
      cases a with
      | invoke p op =>
        obtain ⟨hp_none, _, rfl⟩ := htr
        rcases fin2_eq_zero_or_one p with rfl | rfl
        · simp only [coordLinAux, List.append_nil] at hc₁ ⊢
          have hstep_ev : (centralCoordImpl initState step).stepEvents c₁ (.invoke 0 op) =
              [.inv 0 () op] := rfl
          rw [hstep_ev] at hc₀ hprec
          have hc₀_old : History.IsCompletedOp Hy e₀ := by
            rw [History.isCompletedOp_iff_lt_length, History.procSubhistory_append] at hc₀
            rw [History.isCompletedOp_iff_lt_length]
            rcases fin2_eq_zero_or_one e₀.proc with he0 | he0 <;> rw [he0] at hc₀ ⊢
            · simp only [History.procSubhistory_cons, Event.proc_inv, ↓reduceIte,
                History.procSubhistory_nil, List.length_append, List.length_cons,
                List.length_nil] at hc₀
              have hlen_even : (History.procSubhistory Hy 0).length % 2 = 0 := by
                have hdec := Impl.objHistory_proc_decomp h₁ 0
                rw [hp_none] at hdec
                obtain ⟨cs, hcs, _⟩ := hdec
                rw [hcs, History.length_flatMap_toEvents]; omega
              omega
            · simpa [History.procSubhistory_cons] using hc₀
          have hprec_old : History.prec Hy e₀ e₁ := by
            obtain ⟨r, i, hr, hi, hlt⟩ := hprec
            dsimp only [History.respPos, History.invPos] at hr hi
            have hr_old : History.respPos Hy e₀ = some r := by
              have hl := (History.isCompletedOp_iff_lt_length Hy e₀).mp hc₀_old
              exact ((History.nthProcPos_append_left [.inv 0 () op] hl).symm.trans hr)
            have hi_old : History.invPos Hy e₁ = some i := by
              have hinv_e1 : 2 * e₁.idx < (History.procSubhistory Hy e₁.proc).length := by
                rw [History.isCompletedOp_iff_lt_length] at hc₁
                dsimp only [ly] at h0cases hsub1
                rcases fin2_eq_zero_or_one e₁.proc with he1 | he1 <;> rw [he1] at hc₁ ⊢
                · rcases h0cases with ⟨_, _, hsub0⟩ | ⟨_, hp0, _, _⟩ | ⟨_, _, hp0, _, _⟩
                  · rw [← hsub0]; omega
                  · rw [hp_none] at hp0; cases hp0
                  · rw [hp_none] at hp0; cases hp0
                · rw [← hsub1]; omega
              exact ((History.nthProcPos_append_left [.inv 0 () op] hinv_e1).symm.trans hi)
            exact ⟨r, i, hr_old, hi_old, hlt⟩
          exact ih h₁ e₀ e₁ hc₀_old hc₁ hprec_old
        · simp only [coordLinAux] at hc₁ ⊢
          have hstep_ev : (centralCoordImpl initState step).stepEvents c₁ (.invoke 1 op) =
              [.inv 1 () op, .resp 1 () (step (c₁.proc 1).state op).2] := rfl
          rw [hstep_ev] at hc₀ hprec
          by_cases hc1_old : History.IsCompletedOp (ly.flatMap OpCall.toEvents) e₁
          · have hc₀_old : History.IsCompletedOp Hy e₀ := by
              by_contra hnot
              obtain ⟨r, i, hr, hi, hlt⟩ := hprec
              dsimp only [History.respPos, History.invPos] at hr hi
              have hr_ge : Hy.length ≤ r := by
                have hle : (History.procSubhistory Hy e₀.proc).length ≤ 2 * e₀.idx + 1 := by
                  rw [History.isCompletedOp_iff_lt_length] at hnot; omega
                rw [History.nthProcPos_append_right _ _ hle] at hr
                obtain ⟨k, _, hk⟩ := Option.map_eq_some_iff.mp hr; omega
              have hi_lt : i < Hy.length := by
                have hinv_e1 : 2 * e₁.idx < (History.procSubhistory Hy e₁.proc).length := by
                  rw [History.isCompletedOp_iff_lt_length] at hc1_old
                  rcases fin2_eq_zero_or_one e₁.proc with he1 | he1 <;> rw [he1] at hc1_old ⊢
                  · rcases h0cases with ⟨_, _, hsub0⟩ | ⟨_, _, _, hsub0⟩ | ⟨_, _, _, _, hsub0⟩
                    · rw [← hsub0]; omega
                    · rw [← hsub0, List.length_append]; omega
                    · rw [hsub0, List.length_append] at hc1_old; simp at hc1_old; omega
                  · rw [← hsub1]; omega
                have hi_old := (History.nthProcPos_append_left _ hinv_e1).symm.trans hi
                exact (History.nthProcPos_lt_length hi_old).1
              omega
            have hprec_old : History.prec Hy e₀ e₁ := by
              obtain ⟨r, i, hr, hi, hlt⟩ := hprec
              dsimp only [History.respPos, History.invPos] at hr hi
              have hr_old : History.respPos Hy e₀ = some r :=
                (History.nthProcPos_append_left _
                  ((History.isCompletedOp_iff_lt_length Hy e₀).mp hc₀_old)).symm.trans hr
              have hinv_e1 : 2 * e₁.idx < (History.procSubhistory Hy e₁.proc).length := by
                rw [History.isCompletedOp_iff_lt_length] at hc1_old
                rcases fin2_eq_zero_or_one e₁.proc with he1 | he1 <;> rw [he1] at hc1_old ⊢
                · rcases h0cases with ⟨_, _, hsub0⟩ | ⟨_, _, _, hsub0⟩ | ⟨_, _, _, _, hsub0⟩
                  · rw [← hsub0]; omega
                  · rw [← hsub0, List.length_append]; omega
                  · rw [hsub0, List.length_append] at hc1_old; simp at hc1_old; omega
                · rw [← hsub1]; omega
              have hi_old := (History.nthProcPos_append_left _ hinv_e1).symm.trans hi
              exact ⟨r, i, hr_old, hi_old, hlt⟩
            rw [List.flatMap_append]
            exact hprec_append _ _ _ _ (ih h₁ e₀ e₁ hc₀_old hc1_old hprec_old)
          · have hc₀_old : History.IsCompletedOp Hy e₀ := by
              by_contra hnot
              have he0_p : e₀.proc = 1 := by
                rw [History.isCompletedOp_iff_lt_length] at hc₀ hnot
                rcases fin2_eq_zero_or_one e₀.proc with he0 | he0
                · rw [he0] at hc₀ hnot
                  exact absurd
                    (by simpa [History.procSubhistory_append,
                      History.procSubhistory_cons] using hc₀)
                    hnot
                · exact he0
              have he1_p : e₁.proc = 1 := by
                rw [History.isCompletedOp_iff_lt_length] at hc₁ hc1_old
                rcases fin2_eq_zero_or_one e₁.proc with he1 | he1
                · rw [he1] at hc₁ hc1_old
                  exact absurd
                    (by simpa [List.flatMap_append, OpCall.toEvents,
                      History.procSubhistory_append, History.procSubhistory_cons] using hc₁)
                    hc1_old
                · exact he1
              rw [History.isCompletedOp_iff_lt_length, History.procSubhistory_append] at hc₀
              rw [History.isCompletedOp_iff_lt_length] at hnot hc₁ hc1_old
              rw [he0_p] at hc₀ hnot
              rw [he1_p] at hc₁ hc1_old
              simp only [History.procSubhistory_cons, Event.proc_inv, Event.proc_resp, ↓reduceIte,
                History.procSubhistory_nil, List.length_append, List.length_cons,
                List.length_nil] at hc₀
              simp only [List.flatMap_append, List.flatMap_cons, List.flatMap_nil, OpCall.toEvents,
                List.append_nil, History.procSubhistory_append, History.procSubhistory_cons,
                Event.proc_inv, Event.proc_resp, ↓reduceIte, History.procSubhistory_nil,
                List.length_append, List.length_cons, List.length_nil] at hc₁ hc1_old
              dsimp only [ly] at hsub1 hc1_old
              rw [hsub1] at hc₁ hc1_old
              have hidx_eq : e₀.idx = e₁.idx := by omega
              have heq : e₀ = e₁ := by cases e₀; cases e₁; simp_all
              exact History.prec_irrefl _ e₁ (heq ▸ hprec)
            exact hprec_new_call _ e₀ e₁ (hHy_sub_ly e₀ hc₀_old) hc1_old hc₁
      | step p m? =>
        obtain ⟨hen, rfl⟩ := htr
        rcases fin2_eq_zero_or_one p with rfl | rfl
        · simp only [coordLinAux, List.append_nil] at hc₁ ⊢
          cases m? with
          | none =>
            have hse : (centralCoordImpl initState step).stepEvents c₁ (.step 0 none) = [] := by
              rw [Impl.stepEvents_step]; dsimp only [centralCoordImpl]
              cases (c₁.proc 0).pending <;> rfl
            rw [hse, List.append_nil] at hc₀ hprec
            exact ih h₁ e₀ e₁ hc₀ hc₁ hprec
          | some msg =>
            have hmem := hen msg rfl
            rcases h0cases with ⟨_, hmsgs, _⟩ | ⟨_, _, hmsgs, _⟩ | ⟨op', r, hp0, hmsgs, hsub0⟩
            · rw [hmsgs] at hmem; cases hmem
            · rw [hmsgs] at hmem; cases Multiset.mem_singleton.mp hmem
            · rw [hmsgs] at hmem
              have heq := Multiset.mem_singleton.mp hmem
              injection heq with _ hmsg; subst hmsg
              have hse : (centralCoordImpl initState step).stepEvents c₁
                  (.step 0 (some (.reply r))) = [.resp 0 () r] := by
                simp [Impl.stepEvents_step, centralCoordImpl, hp0]
              rw [hse] at hc₀ hprec
              have hc₀_old : History.IsCompletedOp Hy e₀ := by
                by_contra hnot
                obtain ⟨r_p, i_p, hr_p, hi_p, hlt⟩ := hprec
                dsimp only [History.respPos, History.invPos] at hr_p hi_p
                have hr_ge : Hy.length ≤ r_p := by
                  have hle : (History.procSubhistory Hy e₀.proc).length ≤ 2 * e₀.idx + 1 := by
                    rw [History.isCompletedOp_iff_lt_length] at hnot; omega
                  rw [History.nthProcPos_append_right _ _ hle] at hr_p
                  obtain ⟨k, _, hk⟩ := Option.map_eq_some_iff.mp hr_p; omega
                have hi_lt : i_p < Hy.length := by
                  have hinv_e1 : 2 * e₁.idx < (History.procSubhistory Hy e₁.proc).length := by
                    rw [History.isCompletedOp_iff_lt_length] at hc₁
                    dsimp only [ly] at hsub0 hsub1
                    rcases fin2_eq_zero_or_one e₁.proc with he1 | he1 <;> rw [he1] at hc₁ ⊢
                    · rw [hsub0, List.length_append] at hc₁; simp at hc₁; omega
                    · rw [← hsub1]; omega
                  exact (History.nthProcPos_lt_length
                    ((History.nthProcPos_append_left _ hinv_e1).symm.trans hi_p)).1
                omega
              have hprec_old : History.prec Hy e₀ e₁ := by
                obtain ⟨r_p, i_p, hr_p, hi_p, hlt⟩ := hprec
                dsimp only [History.respPos, History.invPos] at hr_p hi_p
                have hr_old := (History.nthProcPos_append_left [.resp 0 () r]
                  ((History.isCompletedOp_iff_lt_length Hy e₀).mp hc₀_old)).symm.trans hr_p
                have hinv_e1 : 2 * e₁.idx < (History.procSubhistory Hy e₁.proc).length := by
                  rw [History.isCompletedOp_iff_lt_length] at hc₁
                  dsimp only [ly] at hsub0 hsub1
                  rcases fin2_eq_zero_or_one e₁.proc with he1 | he1 <;> rw [he1] at hc₁ ⊢
                  · rw [hsub0, List.length_append] at hc₁; simp at hc₁; omega
                  · rw [← hsub1]; omega
                have hi_old :=
                  (History.nthProcPos_append_left [.resp 0 () r] hinv_e1).symm.trans hi_p
                exact ⟨r_p, i_p, hr_old, hi_old, hlt⟩
              exact ih h₁ e₀ e₁ hc₀_old hc₁ hprec_old
        · have hse : (centralCoordImpl initState step).stepEvents c₁ (.step 1 m?) = [] := by
            simp [Impl.stepEvents_step, hp1]
          rw [hse, List.append_nil] at hc₀ hprec
          cases m? with
          | none =>
            simp only [coordLinAux, List.append_nil] at hc₁ ⊢
            exact ih h₁ e₀ e₁ hc₀ hc₁ hprec
          | some msg =>
            cases msg with
            | reply _ =>
              simp only [coordLinAux, List.append_nil] at hc₁ ⊢
              exact ih h₁ e₀ e₁ hc₀ hc₁ hprec
            | req op =>
              simp only [coordLinAux] at hc₁ ⊢
              by_cases hc1_old : History.IsCompletedOp (ly.flatMap OpCall.toEvents) e₁
              · rw [List.flatMap_append]
                exact hprec_append _ _ _ _ (ih h₁ e₀ e₁ hc₀ hc1_old hprec)
              · exact hprec_new_call _ e₀ e₁ (hHy_sub_ly e₀ hc₀) hc1_old hc₁

/-- `centralCoordImpl` is strongly linearizable against any sequential specification `spec`
containing all valid `SeqSpec.evalMachine () step initState` call sequences on `Fin 2`. -/
theorem centralCoordImpl_isStronglyLinearizable_spec (initState : State)
    (step : State → Op → State × Resp) (canInvoke : CanInvoke (Fin 2) Op)
    {spec : SingleObjSpec (Fin 2) Op Resp}
    (hspec : ∀ calls : List (OpCall (Fin 2) (fun _ : Unit => Op) (fun _ : Unit => Resp)),
      SeqSpec.evalMachine () step initState (calls.flatMap OpCall.toEvents) →
      calls.flatMap OpCall.toEvents ∈ spec.allowed) :
    (centralCoordImpl initState step).IsStronglyLinearizable canInvoke spec := by
  refine ⟨fun xs => (coordLinAux step initState xs).2.flatMap OpCall.toEvents, ?_, ?_⟩
  · intro xs ⟨c, hmtr⟩
    obtain ⟨_, hp1, hsub1, h0cases⟩ := coord_inv hmtr
    set H := (centralCoordImpl initState step).objHistory xs
    set lin := (coordLinAux step initState xs).2
    have hwfH := (centralCoordImpl initState step).objHistory_wellFormed ⟨c, hmtr⟩
    have hmem : lin.flatMap OpCall.toEvents ∈ spec.allowed :=
      hspec lin (coordLinAux_evalMachine step initState xs)
    have hseq : History.IsSequential (lin.flatMap OpCall.toEvents) :=
      History.isSequential_flatMap_toEvents lin
    rcases h0cases with ⟨_, _, hsub0⟩ | ⟨op, _, _, hsub0⟩ | ⟨op, r, hp0, _, hsub0⟩
    · refine ⟨H, History.IsExtension.refl hwfH, hseq, hmem, ?_, ?_⟩
      · intro p
        rw [History.procSubhistory_complete]
        rcases fin2_eq_zero_or_one p with rfl | rfl
        · rw [← hsub0]
          exact History.complete_eq_self_of_isSequential_even
            (by rw [History.procSubhistory_flatMap_toEvents]
                exact History.isSequential_flatMap_toEvents _)
            (by rw [History.procSubhistory_flatMap_toEvents, History.length_flatMap_toEvents]
                omega)
        · rw [← hsub1]
          exact History.complete_eq_self_of_isSequential_even
            (by rw [History.procSubhistory_flatMap_toEvents]
                exact History.isSequential_flatMap_toEvents _)
            (by rw [History.procSubhistory_flatMap_toEvents, History.length_flatMap_toEvents]
                omega)
      · intro e₀ e₁ hc₀ hc₁ hprec
        have hc₁_lin : History.IsCompletedOp (lin.flatMap OpCall.toEvents) e₁ := by
          rw [History.isCompletedOp_iff_lt_length] at hc₁ ⊢
          rcases fin2_eq_zero_or_one e₁.proc with he1 | he1 <;> rw [he1] at hc₁ ⊢
          · rw [hsub0]; exact hc₁
          · rw [hsub1]; exact hc₁
        exact coord_prec_order hmtr e₀ e₁ hc₀ hc₁_lin hprec
    · refine ⟨H, History.IsExtension.refl hwfH, hseq, hmem, ?_, ?_⟩
      · intro p
        rw [History.procSubhistory_complete]
        rcases fin2_eq_zero_or_one p with rfl | rfl
        · rw [← hsub0, History.procSubhistory_flatMap_toEvents,
            complete_flatMap_toEvents_append_inv]
        · rw [← hsub1]
          exact History.complete_eq_self_of_isSequential_even
            (by rw [History.procSubhistory_flatMap_toEvents]
                exact History.isSequential_flatMap_toEvents _)
            (by rw [History.procSubhistory_flatMap_toEvents, History.length_flatMap_toEvents]
                omega)
      · intro e₀ e₁ hc₀ hc₁ hprec
        have hc₁_lin : History.IsCompletedOp (lin.flatMap OpCall.toEvents) e₁ := by
          rw [History.isCompletedOp_iff_lt_length] at hc₁ ⊢
          rcases fin2_eq_zero_or_one e₁.proc with he1 | he1 <;> rw [he1] at hc₁ ⊢
          · rw [← hsub0, List.length_append] at hc₁
            have heven :
                (History.procSubhistory (lin.flatMap OpCall.toEvents) 0).length % 2 = 0 := by
              rw [History.procSubhistory_flatMap_toEvents, History.length_flatMap_toEvents]; omega
            simp at hc₁; omega
          · rw [hsub1]; exact hc₁
        exact coord_prec_order hmtr e₀ e₁ hc₀ hc₁_lin hprec
    · have hwf' : History.WellFormed (H ++ [.resp 0 () r]) := by
        intro p
        rw [History.procSubhistory_append]
        rcases fin2_eq_zero_or_one p with rfl | rfl
        · have hsub0' : History.procSubhistory H 0 ++
              History.procSubhistory [.resp 0 () r] 0 =
              History.procSubhistory (lin.flatMap OpCall.toEvents) 0 := by
            simpa [History.procSubhistory_cons] using hsub0.symm
          rw [hsub0', History.procSubhistory_flatMap_toEvents]
          exact History.isSequential_flatMap_toEvents _
        · simpa [History.procSubhistory_cons] using hwfH 1
      have hExt : History.IsExtension H (H ++ [.resp 0 () r]) :=
        ⟨[.resp 0 () r], fun e he => by rw [List.mem_singleton.mp he]; rfl, rfl, hwf'⟩
      refine ⟨H ++ [.resp 0 () r], hExt, hseq, hmem, ?_, ?_⟩
      · intro p
        rw [History.procSubhistory_complete, History.procSubhistory_append]
        rcases fin2_eq_zero_or_one p with rfl | rfl
        · have hsub0' : History.procSubhistory H 0 ++
              History.procSubhistory [.resp 0 () r] 0 =
              History.procSubhistory (lin.flatMap OpCall.toEvents) 0 := by
            simpa [History.procSubhistory_cons] using hsub0.symm
          rw [hsub0']
          exact History.complete_eq_self_of_isSequential_even
            (by rw [History.procSubhistory_flatMap_toEvents]
                exact History.isSequential_flatMap_toEvents _)
            (by rw [History.procSubhistory_flatMap_toEvents, History.length_flatMap_toEvents]
                omega)
        · simp only [History.procSubhistory_cons, Event.proc_resp, Fin.isValue, Fin.reduceEq,
            ↓reduceIte, History.procSubhistory_nil, List.append_nil]
          rw [← hsub1]
          exact History.complete_eq_self_of_isSequential_even
            (by rw [History.procSubhistory_flatMap_toEvents]
                exact History.isSequential_flatMap_toEvents _)
            (by rw [History.procSubhistory_flatMap_toEvents, History.length_flatMap_toEvents]
                omega)
      · intro e₀ e₁ hc₀ hc₁ hprec
        have hc₁_lin : History.IsCompletedOp (lin.flatMap OpCall.toEvents) e₁ := by
          rw [History.isCompletedOp_iff_lt_length, History.procSubhistory_append] at hc₁
          rw [History.isCompletedOp_iff_lt_length]
          rcases fin2_eq_zero_or_one e₁.proc with he1 | he1 <;> rw [he1] at hc₁ ⊢
          · rw [hsub0]; simpa [History.procSubhistory_cons] using hc₁
          · rw [hsub1]; simpa [History.procSubhistory_cons] using hc₁
        have hc₀_H : History.IsCompletedOp H e₀ := by
          by_contra hnot
          obtain ⟨r_p, i_p, hr_p, hi_p, hlt⟩ := hprec
          dsimp only [History.respPos, History.invPos] at hr_p hi_p
          have hr_ge : H.length ≤ r_p := by
            have hle : (History.procSubhistory H e₀.proc).length ≤ 2 * e₀.idx + 1 := by
              rw [History.isCompletedOp_iff_lt_length] at hnot; omega
            rw [History.nthProcPos_append_right _ _ hle] at hr_p
            obtain ⟨k, _, hk⟩ := Option.map_eq_some_iff.mp hr_p; omega
          have hi_lt : i_p < H.length := by
            have hinv_e1 : 2 * e₁.idx < (History.procSubhistory H e₁.proc).length := by
              rw [History.isCompletedOp_iff_lt_length] at hc₁_lin
              rcases fin2_eq_zero_or_one e₁.proc with he1 | he1 <;> rw [he1] at hc₁_lin ⊢
              · rw [hsub0, List.length_append] at hc₁_lin; simp at hc₁_lin; omega
              · rw [← hsub1]; omega
            exact (History.nthProcPos_lt_length
              ((History.nthProcPos_append_left _ hinv_e1).symm.trans hi_p)).1
          omega
        have hprec_H : History.prec H e₀ e₁ := by
          obtain ⟨r_p, i_p, hr_p, hi_p, hlt⟩ := hprec
          dsimp only [History.respPos, History.invPos] at hr_p hi_p
          have hr_H := (History.nthProcPos_append_left [.resp 0 () r]
            ((History.isCompletedOp_iff_lt_length H e₀).mp hc₀_H)).symm.trans hr_p
          have hinv_e1 : 2 * e₁.idx < (History.procSubhistory H e₁.proc).length := by
            rw [History.isCompletedOp_iff_lt_length] at hc₁_lin
            rcases fin2_eq_zero_or_one e₁.proc with he1 | he1 <;> rw [he1] at hc₁_lin ⊢
            · rw [hsub0, List.length_append] at hc₁_lin; simp at hc₁_lin; omega
            · rw [← hsub1]; omega
          have hi_H := (History.nthProcPos_append_left [.resp 0 () r] hinv_e1).symm.trans hi_p
          exact ⟨r_p, i_p, hr_H, hi_H, hlt⟩
        exact coord_prec_order hmtr e₀ e₁ hc₀_H hc₁_lin hprec_H
  · intro xs ys _ _ hpre
    dsimp only
    obtain ⟨zs, rfl⟩ := hpre
    rw [coordLinAux_append]
    dsimp only
    rw [List.flatMap_append]
    exact List.prefix_append _ _

/-- `centralCoordImpl` is strongly linearizable against `SeqSpec.ofMachine () initState step`
under any access policy on `Fin 2`. -/
theorem centralCoordImpl_isStronglyLinearizable (initState : State)
    (step : State → Op → State × Resp) (canInvoke : CanInvoke (Fin 2) Op) :
    (centralCoordImpl initState step).IsStronglyLinearizable canInvoke
      (SeqSpec.ofMachine () initState step) :=
  centralCoordImpl_isStronglyLinearizable_spec initState step canInvoke
    (spec := SeqSpec.ofMachine () initState step) fun _ h => by
      rw [SeqSpec.mem_ofMachine_allowed]
      exact h

end CentralCoordProof

/-- Sharpness witness dropping 1-resilient lock-freedom from Theorem 1 (`thm:ToS`):
`centralCoordImpl false tosStep` is a strongly linearizable Test-or-Set implementation on `Fin 2`.
-/
theorem witness_tos_stronglyLinearizable_without_lockFree :
    IsStronglyLinearizableToS (centralCoordImpl false tosStep) 0 1 :=
  centralCoordImpl_isStronglyLinearizable_spec false tosStep (tosCanInvoke 0 1) fun calls h =>
    (mem_tosSpec_flatMap_iff calls).mpr (by simpa using (evalMachine_tos_calls false calls).mp h)

/-- Sharpness witness dropping 1-resilient lock-freedom from Theorem 2 (`thm:2W1R`):
`centralCoordImpl false regStep` is a write strongly-linearizable 2W1R register implementation on
`Fin 2`. -/
theorem witness_2w1r_writeStronglyLinearizable_without_lockFree :
    (centralCoordImpl false regStep).IsWriteStronglyLinearizable (reg2w1rCanInvoke 0 1) false := by
  obtain ⟨f, hlin, hpre⟩ :=
    centralCoordImpl_isStronglyLinearizable_spec false regStep (reg2w1rCanInvoke 0 1)
      (spec := regSpec (Fin 2) Bool false) fun calls h =>
        (mem_regSpec_flatMap_iff false calls).mpr ((evalMachine_reg_calls false calls).mp h)
  refine ⟨f, hlin, fun xs ys hx hy hxy => ?_⟩
  obtain ⟨t, ht⟩ := hpre xs ys hx hy hxy
  rw [← ht, writeSubhistory_append]
  exact List.prefix_append _ _

end Papers.arxiv_2108_01651
