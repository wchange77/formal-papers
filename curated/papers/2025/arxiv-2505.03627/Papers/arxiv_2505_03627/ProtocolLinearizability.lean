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

public import Papers.arxiv_2505_03627.ProtocolSafety

/-!
# Consensus Object Linearizability (`fastObject_linearizable`)

Proves that every finite history produced by `fastObjectProtocol` under
`max (2 * e + f - 1) (2 * f + 1) ≤ |Π|` and `e ≤ f` is Herlihy–Wing linearizable
(`Cslib.Distributed.ConcurrentObjects.IsLinearizable`) with respect to `consensusSeqSpec`.

## Main results

* `objectRun_history_inv_before_resp`: every response in a valid run of `fastObjectProtocol` is
  preceded in the history by an invocation proposing the returned value.
* `consensus_isLinearizable_of_agreement_invBeforeResp`: generic one-shot consensus linearizability
  theorem constructed via response-order linearization (`linTail`).
* `fastObject_linearizable`: Linearizability of `fastObjectProtocol`.
-/

public section

namespace Papers.arxiv_2505_03627

open Cslib.Distributed.ConcurrentObjects

/-! ### Part 4: Consensus Object Linearizability (`fastObject_linearizable`) -/

/-- Transparent one-shot history synchronization invariant on an `ObjectState`: each process `q`
has subhistory `[]`, `[.inv q () v]`, or `[.inv q () v, .resp q () w]` matching
`(os.proposed q, os.returned q)`. -/
@[expose] def OneShotHistorySync {P S M V : Type*} [DecidableEq P]
    (os : ObjectState P S M V) : Prop :=
  ∀ q : P,
    match os.proposed q, os.returned q with
    | none, none => History.procSubhistory os.history q = []
    | some v, none => History.procSubhistory os.history q = [.inv q () v]
    | some v, some w => History.procSubhistory os.history q = [.inv q () v, .resp q () w]
    | none, some _ => False

private theorem OneShotHistorySync.wellFormed {P S M V : Type*} [DecidableEq P]
    {os : ObjectState P S M V} (hs : OneShotHistorySync os) : History.WellFormed os.history := by
  intro q
  have hq := hs q
  cases hp : os.proposed q <;> cases hr : os.returned q <;> simp only [hp, hr] at hq
  · rw [hq]; trivial
  · rw [hq]; trivial
  · rw [hq]; exact ⟨rfl, rfl, trivial⟩

private theorem OneShotHistorySync.mem_inv_iff {P S M V : Type*} [DecidableEq P]
    {os : ObjectState P S M V} (hs : OneShotHistorySync os) (q : P) (v : V) :
    Event.inv q () v ∈ os.history ↔ os.proposed q = some v := by
  have hq := hs q
  have hmem : Event.inv q () v ∈ os.history ↔
      Event.inv q () v ∈ History.procSubhistory os.history q := by
    simp [History.procSubhistory]
  rw [hmem]
  cases hp : os.proposed q <;> cases hr : os.returned q <;> simp only [hp, hr] at hq
  · rw [hq]; simp
  · rw [hq]; simp [eq_comm]
  · rw [hq]; simp [eq_comm]

private theorem OneShotHistorySync.mem_resp_iff {P S M V : Type*} [DecidableEq P]
    {os : ObjectState P S M V} (hs : OneShotHistorySync os) (q : P) (w : V) :
    Event.resp q () w ∈ os.history ↔ os.returned q = some w := by
  have hq := hs q
  have hmem : Event.resp q () w ∈ os.history ↔
      Event.resp q () w ∈ History.procSubhistory os.history q := by
    simp [History.procSubhistory]
  rw [hmem]
  cases hp : os.proposed q <;> cases hr : os.returned q <;> simp only [hp, hr] at hq
  · rw [hq]; simp
  · rw [hq]; simp
  · rw [hq]; simp [eq_comm]

private theorem OneShotHistorySync.applyOut {P S M V : Type*} [DecidableEq P]
    (p : P) (t : ℕ) (out : StepOut P S M V) {os : ObjectState P S M V}
    (hs : OneShotHistorySync os) : OneShotHistorySync (os.applyOut p t out) := by
  intro q
  have hq := hs q
  simp only [ObjectState.applyOut_history, ObjectState.applyOut_proposed,
    ObjectState.applyOut_returned]
  by_cases hqp : q = p
  · subst hqp; simp only [↓reduceIte]
    cases hp : os.proposed q <;> cases hr : os.returned q <;> cases hd : out.decideVal <;>
      simp only [hp, hr] at hq <;> try exact hq
    simp only [History.procSubhistory_append, History.procSubhistory_cons,
      History.procSubhistory_nil, Event.proc_resp, ↓reduceIte, hq, List.singleton_append]
  · simp only [hqp, ↓reduceIte]
    cases hp : os.proposed p <;> cases hr : os.returned p <;> cases hd : out.decideVal <;>
      simp only []
    all_goals try exact hq
    cases hqp_p : os.proposed q <;> cases hqp_r : os.returned q <;>
      simp only [hqp_p, hqp_r] at hq <;>
      simp only [History.procSubhistory_append, History.procSubhistory_cons,
        History.procSubhistory_nil, Event.proc_resp, Ne.symm hqp, ↓reduceIte, hq, List.append_nil]

private theorem OneShotHistorySync.stepAction {P S M V : Type*} [DecidableEq P]
    (π : ObjectProtocol P V S M) (t : ℕ) (act : ObjectAction P V) {os : ObjectState P S M V}
    (hen : os.ActionEnabled act) (hs : OneShotHistorySync os) :
    OneShotHistorySync (π.stepAction t os act) := by
  cases act with
  | crash c => exact hs
  | tick p => exact hs.applyOut p t _
  | deliver id =>
    obtain ⟨pkt, hget, _, _⟩ := hen
    rw [ObjectProtocol.stepAction_deliver_some π hget]
    exact hs.applyOut pkt.pkt.dest t _
  | propose p v =>
    rw [ObjectProtocol.stepAction_propose]
    apply OneShotHistorySync.applyOut
    intro q
    have hq := hs q
    by_cases hqp : q = p
    · subst hqp
      have hret_none : os.returned q = none := by
        cases hr : os.returned q with
        | none => rfl
        | some w => simp [hen.2, hr] at hq
      simp only [↓reduceIte, hret_none, History.procSubhistory_append,
        History.procSubhistory_cons, History.procSubhistory_nil, Event.proc_inv]
      simp only [hen.2, hret_none] at hq
      rw [hq]; rfl
    · simp only [hqp, ↓reduceIte, History.procSubhistory_append,
        History.procSubhistory_cons, History.procSubhistory_nil, Event.proc_inv]
      cases hp : os.proposed q <;> cases hr : os.returned q <;> simp only [hp, hr] at hq <;>
        simp [hq, Ne.symm hqp]

/-- Every state before round `t` in a valid object run satisfies `OneShotHistorySync`. -/
theorem objectRun_oneShotHistorySync {P S M V : Type*} [DecidableEq P]
    (π : ObjectProtocol P V S M) {Δ f : ℕ} {r : ObjectRun P V} (hval : r.Valid π Δ f) (t : ℕ) :
    OneShotHistorySync (r.stateBefore π t) := by
  induction t with
  | zero => intro q; rfl
  | succ k ih =>
    have hlist : ∀ (acts : List (ObjectAction P V)) (os : ObjectState P S M V),
        π.ListEnabled k os acts → OneShotHistorySync os →
        OneShotHistorySync (π.stepList k os acts) := by
      intro acts
      induction acts with
      | nil => intro _ _ hs; exact hs
      | cons a rest iha =>
        intro os hen hs
        exact iha _ hen.2 (hs.stepAction π k a hen.1)
    exact hlist (r.events k) (r.stateBefore π k) (hval.enabled k) ih

/-- Pre-response invocation validity for `fastObjectProtocol`: every `.resp p () v` appearing at
index `i` in the object history is preceded by some `.inv q () v` at a strictly earlier index
`j < i`. -/
theorem objectRun_history_inv_before_resp {P V : Type*} [Fintype P] [DecidableEq P] [LinearOrder V]
    (ord : P ≃ Fin (Fintype.card P)) (Δ f e : ℕ)
    {r : ObjectRun P V} (hval : r.Valid (fastObjectProtocol ord Δ f e) Δ f) (t : ℕ) :
    ∀ (i : ℕ) (hi : i < (r.stateBefore (fastObjectProtocol ord Δ f e) t).history.length)
      (p : P) (v : V),
      (r.stateBefore (fastObjectProtocol ord Δ f e) t).history[i]'hi = .resp p () v →
      ∃ j, ∃ hj : j < i, ∃ q,
        (r.stateBefore (fastObjectProtocol ord Δ f e) t).history[j]'(Nat.lt_trans hj hi) =
          .inv q () v := by
  let π := fastObjectProtocol (V := V) ord Δ f e
  suffices ∃ tr : List (ProtoAct P V),
      ValidTrace true ord Δ f e protoInitObj tr ∧
      let u := runTrace true ord Δ f e protoInitObj tr
      let os := r.stateBefore π t
      u.proc = os.proc ∧ u.sent = os.sent ∧ u.proposed = os.proposed ∧
      (∀ i (hi : i < os.history.length) p v, os.history[i]'hi = .resp p () v →
        ∃ j, ∃ hj : j < i, ∃ q, os.history[j]'(Nat.lt_trans hj hi) = .inv q () v) by
    obtain ⟨_, _, _, _, _, h⟩ := this; exact h
  -- Helper for `applyOut` appending at most one `.resp p () v` to `os.history`.
  have happend_resp : ∀ (os : ObjectState P (FastLocalState P V) (FastMsg P V) V)
      (u' : ProtoState P V) (hinv' : StateInv true ord f e u')
      (hsync : OneShotHistorySync os)
      (hpr_eq : u'.proposed = os.proposed)
      (hpre : ∀ i (hi : i < os.history.length) q w, os.history[i]'hi = .resp q () w →
        ∃ j, ∃ hj : j < i, ∃ r0, os.history[j]'(Nat.lt_trans hj hi) = .inv r0 () w)
      (p : P) (t0 : ℕ) (out : StepOut P (FastLocalState P V) (FastMsg P V) V)
      (hdec_mem : ∀ v, out.decideVal = some v → (p, v) ∈ u'.decisions),
      ∀ i (hi : i < (os.applyOut p t0 out).history.length) q w,
        (os.applyOut p t0 out).history[i]'hi = .resp q () w →
        ∃ j, ∃ hj : j < i, ∃ r0,
          (os.applyOut p t0 out).history[j]'(Nat.lt_trans hj hi) = .inv r0 () w := by
    intro os u' hinv' hsync hpr_eq hpre p t0 out hdec_mem i hi q w hget
    generalize hhist_eq : (os.applyOut p t0 out).history = H' at hi hget ⊢
    rw [ObjectState.applyOut_history] at hhist_eq
    cases h1 : os.proposed p <;> cases h2 : os.returned p <;> cases h3 : out.decideVal <;>
      simp only [h1, h2, h3] at hhist_eq <;> subst hhist_eq
    all_goals try exact hpre i hi q w hget
    rename_i v0 vdec
    by_cases hlt : i < os.history.length
    · rw [List.getElem_append_left hlt] at hget
      obtain ⟨j, hj, r0, hj_eq⟩ := hpre i hlt q w hget
      exact ⟨j, hj, r0, by rw [List.getElem_append_left (Nat.lt_trans hj hlt)]; exact hj_eq⟩
    · have hi_eq : i = os.history.length := by
        simp only [List.length_append, List.length_singleton] at hi; omega
      have hget_last : (os.history ++ [.resp p () vdec])[i]'hi = .resp p () vdec := by
        simp [hi_eq]
      rw [hget_last] at hget; injection hget with _ _ hw_eq; subst hw_eq
      obtain ⟨r0, hr0⟩ := (hinv'.decisions_sound p vdec (hdec_mem vdec h3)).1
      have hmem_inv : Event.inv r0 () vdec ∈ os.history :=
        (hsync.mem_inv_iff r0 vdec).mpr (hpr_eq ▸ hr0)
      obtain ⟨j, hj_len, hj_eq⟩ := List.getElem_of_mem hmem_inv
      exact ⟨j, by omega, r0, by rw [List.getElem_append_left hj_len]; exact hj_eq⟩
  induction t with
  | zero => exact ⟨[], trivial, rfl, rfl, rfl, fun _ hi => by cases hi⟩
  | succ k ih =>
    obtain ⟨tr, htr, hp, hs, hpr, hhist⟩ := ih
    let u₀ := runTrace true ord Δ f e protoInitObj tr
    have hinv₀ : StateInv true ord f e u₀ := stateInv_trace (stateInv_init_obj ord f e) htr
    have hsync₀ : OneShotHistorySync (r.stateBefore π k) := objectRun_oneShotHistorySync π hval k
    have hstep_list : ∀ (acts : List (ObjectAction P V))
        (os : ObjectState P (FastLocalState P V) (FastMsg P V) V) (u : ProtoState P V),
        π.ListEnabled k os acts → StateInv true ord f e u → OneShotHistorySync os →
        u.proc = os.proc → u.sent = os.sent → u.proposed = os.proposed →
        (∀ i (hi : i < os.history.length) q w, os.history[i]'hi = .resp q () w →
          ∃ j, ∃ hj : j < i, ∃ r0, os.history[j]'(Nat.lt_trans hj hi) = .inv r0 () w) →
        ∃ tr2 : List (ProtoAct P V),
          ValidTrace true ord Δ f e u tr2 ∧
          let u' := runTrace true ord Δ f e u tr2
          u'.proc = (π.stepList k os acts).proc ∧
          u'.sent = (π.stepList k os acts).sent ∧
          u'.proposed = (π.stepList k os acts).proposed ∧
          (∀ i (hi : i < (π.stepList k os acts).history.length) q w,
            (π.stepList k os acts).history[i]'hi = .resp q () w →
            ∃ j, ∃ hj : j < i, ∃ r0,
              (π.stepList k os acts).history[j]'(Nat.lt_trans hj hi) = .inv r0 () w) := by
      intro acts
      induction acts with
      | nil => intro os u _ _ _ hp' hs' hpr' hh'; exact ⟨[], trivial, hp', hs', hpr', hh'⟩
      | cons a rest iha =>
        intro os u hen hinv_u hsync_os hp' hs' hpr' hh'
        have hsync_next : OneShotHistorySync (π.stepAction k os a) :=
          hsync_os.stepAction π k a hen.1
        cases a with
        | crash c =>
          exact iha (π.stepAction k os (.crash c)) u hen.2 hinv_u hsync_next hp' hs' hpr' hh'
        | tick p =>
          have hv1 : ValidAct true u (.tick p k) := trivial
          have hinv1 := stateInv_step (Δ := Δ) hinv_u hv1
          have hpr1 : (stepProto true ord Δ f e u (.tick p k)).proposed = os.proposed := hpr'
          have hh1 := happend_resp os _ hinv1 hsync_os hpr1 hh' p k (π.onTick p k (os.proc p))
            (fun v hv => by
              simp only [π, fastObjectProtocol_onTick] at hv
              simp [stepProto_tick, hp', hv])
          obtain ⟨tr2, htr2, hp2, hs2, hpr2, hh2⟩ := iha (π.stepAction k os (.tick p))
            (stepProto true ord Δ f e u (.tick p k)) hen.2 hinv1 hsync_next
            (by funext q; by_cases hqp : q = p <;>
              simp [stepProto_tick, ObjectProtocol.stepAction_tick, π, hp', hqp])
            (by simp [stepProto_tick, ObjectProtocol.stepAction_tick, π, hp', hs'])
            hpr1 hh1
          exact ⟨.tick p k :: tr2, ⟨hv1, htr2⟩, hp2, hs2, hpr2, hh2⟩
        | propose p v =>
          have hv1 : ValidAct true u (.propose p k v) := ⟨rfl, hpr'.symm ▸ hen.1.2⟩
          have hinv1 := stateInv_step (Δ := Δ) hinv_u hv1
          let sInv : ObjectState P (FastLocalState P V) (FastMsg P V) V :=
            { os with
              proposed := fun q => if q = p then some v else os.proposed q
              history := os.history ++ [.inv p () v] }
          have hsync_sInv : OneShotHistorySync sInv := by
            intro q
            have hq := hsync_os q
            by_cases hqp : q = p
            · subst hqp
              have hret_none : os.returned q = none := by
                cases hr : os.returned q with
                | none => rfl
                | some w => simp [hen.1.2, hr] at hq
              simp only [sInv, ite_true, hret_none, History.procSubhistory_append,
                History.procSubhistory_cons, History.procSubhistory_nil, Event.proc_inv]
              simp only [hen.1.2, hret_none] at hq
              rw [hq]; rfl
            · simp only [sInv, hqp, ite_false, History.procSubhistory_append,
                History.procSubhistory_cons, History.procSubhistory_nil, Event.proc_inv]
              cases hp0 : os.proposed q <;> cases hr0 : os.returned q <;>
                simp only [hp0, hr0] at hq <;> simp [hq, Ne.symm hqp]
          have hh_sInv : ∀ i (hi : i < sInv.history.length) q w,
              sInv.history[i]'hi = .resp q () w →
              ∃ j, ∃ hj : j < i, ∃ r0,
                sInv.history[j]'(Nat.lt_trans hj hi) = .inv r0 () w := by
            intro i hi q w hget
            dsimp only [sInv] at hi hget ⊢
            by_cases hlt : i < os.history.length
            · rw [List.getElem_append_left hlt] at hget
              obtain ⟨j, hj, r0, hj_eq⟩ := hh' i hlt q w hget
              exact ⟨j, hj, r0, by
                rw [List.getElem_append_left (Nat.lt_trans hj hlt)]; exact hj_eq⟩
            · have hi_eq : i = os.history.length := by
                simp only [List.length_append, List.length_singleton] at hi; omega
              have hlast : (os.history ++ [.inv p () v])[i]'hi = .inv p () v := by simp [hi_eq]
              rw [hlast] at hget; cases hget
          have hpr1 : (stepProto true ord Δ f e u (.propose p k v)).proposed = sInv.proposed := by
            funext q; by_cases hqp : q = p <;> simp [stepProto_propose, sInv, hpr', hqp]
          have hh1 := happend_resp sInv _ hinv1 hsync_sInv hpr1 hh_sInv p k
            (π.onPropose p k v (os.proc p))
            (fun w hw => by
              simp only [π, fastObjectProtocol_onPropose] at hw
              simp [stepProto_propose, hp', hw])
          obtain ⟨tr2, htr2, hp2, hs2, hpr2, hh2⟩ := iha (π.stepAction k os (.propose p v))
            (stepProto true ord Δ f e u (.propose p k v)) hen.2 hinv1 hsync_next
            (by funext q; by_cases hqp : q = p <;>
              simp [stepProto_propose, ObjectProtocol.stepAction_propose, π, hp', hqp])
            (by simp [stepProto_propose, ObjectProtocol.stepAction_propose, π, hp', hs'])
            hpr1 hh1
          exact ⟨.propose p k v :: tr2, ⟨hv1, htr2⟩, hp2, hs2, hpr2, hh2⟩
        | deliver id =>
          obtain ⟨pkt, hget, _, _⟩ := hen.1
          have hv1 : ValidAct true u (.recv pkt.pkt.dest k pkt.pkt.src pkt.pkt.body) :=
            ⟨pkt, hs'.symm ▸ List.mem_of_getElem? hget, rfl, rfl, rfl⟩
          have hinv1 := stateInv_step (Δ := Δ) hinv_u hv1
          let os' : ObjectState P (FastLocalState P V) (FastMsg P V) V :=
            { os with delivered := insert id os.delivered }
          have hpr1 : (stepProto true ord Δ f e u (.recv pkt.pkt.dest k pkt.pkt.src
              pkt.pkt.body)).proposed = os'.proposed := hpr'
          have hh1 := happend_resp os' _ hinv1 hsync_os hpr1 hh' pkt.pkt.dest k
            (π.onRecv pkt.pkt.dest k pkt.pkt.src pkt.pkt.body (os.proc pkt.pkt.dest))
            (fun w hw => by
              simp only [π, fastObjectProtocol_onRecv] at hw
              simp [stepProto_recv, hp', hw])
          obtain ⟨tr2, htr2, hp2, hs2, hpr2, hh2⟩ := iha (π.stepAction k os (.deliver id))
            (stepProto true ord Δ f e u (.recv pkt.pkt.dest k pkt.pkt.src pkt.pkt.body)) hen.2
            hinv1 hsync_next
            (by funext q; by_cases hqp : q = pkt.pkt.dest <;>
              simp [stepProto_recv, ObjectProtocol.stepAction_deliver_some π hget,
                π, hp', hqp])
            (by simp [stepProto_recv, ObjectProtocol.stepAction_deliver_some π hget,
              π, hp', hs'])
            (by rw [ObjectProtocol.stepAction_deliver_some π hget]; exact hpr1)
            (by simpa [ObjectProtocol.stepAction_deliver_some π hget, os'] using hh1)
          exact ⟨.recv pkt.pkt.dest k pkt.pkt.src pkt.pkt.body :: tr2, ⟨hv1, htr2⟩, hp2, hs2,
            hpr2, hh2⟩
    obtain ⟨tr2, htr2, hp2, hs2, hpr2, hh2⟩ := hstep_list (r.events k) (r.stateBefore π k) u₀
      (hval.enabled k) hinv₀ hsync₀ hp hs hpr hhist
    refine ⟨tr ++ tr2, (validTrace_append true ord Δ f e _ tr tr2).mpr ⟨htr, htr2⟩, ?_, ?_, ?_, ?_⟩
    · rw [runTrace_append]; exact hp2
    · rw [runTrace_append]; exact hs2
    · rw [runTrace_append]; exact hpr2
    · exact hh2

/-- Linearization tail generator: converts each response event in `L` for any process `q ≠ pStar`
into a sequential pair `[.inv q () (inpOf q), .resp q () vStar]` preserving response order. -/
private def linTail {P V : Type*} [DecidableEq P] (pStar : P) (vStar : V) (inpOf : P → V) :
    History P (fun _ : Unit => V) (fun _ : Unit => V) →
    History P (fun _ : Unit => V) (fun _ : Unit => V)
  | [] => []
  | .inv _ _ _ :: rest => linTail pStar vStar inpOf rest
  | .resp q _ _ :: rest =>
    if q = pStar then linTail pStar vStar inpOf rest
    else .inv q () (inpOf q) :: .resp q () vStar :: linTail pStar vStar inpOf rest

private theorem linTail_evalMachine {P V : Type*} [DecidableEq P] (pStar : P) (vStar : V)
    (inpOf : P → V) (L : History P (fun _ : Unit => V) (fun _ : Unit => V)) :
    SeqSpec.evalMachine () consensusStep (some vStar) (linTail pStar vStar inpOf L) := by
  induction L with
  | nil => trivial
  | cons e rest ih =>
    cases e with
    | inv _ _ _ => exact ih
    | resp q u _ =>
      cases u
      dsimp only [linTail]
      split_ifs
      · exact ih
      · exact ⟨rfl, rfl, rfl, rfl, ih⟩

private theorem linTail_isSequential {P V : Type*} [DecidableEq P] (pStar : P) (vStar : V)
    (inpOf : P → V) (L : History P (fun _ : Unit => V) (fun _ : Unit => V)) :
    History.IsSequential (linTail pStar vStar inpOf L) := by
  induction L with
  | nil => trivial
  | cons e rest ih =>
    cases e with
    | inv _ _ _ => exact ih
    | resp q u _ =>
      cases u
      dsimp only [linTail]
      split_ifs
      · exact ih
      · exact ⟨rfl, rfl, ih⟩

private theorem procSubhistory_linTail {P V : Type*} [DecidableEq P] (pStar : P) (vStar : V)
    (inpOf : P → V) (L : History P (fun _ : Unit => V) (fun _ : Unit => V)) (q : P) :
    History.procSubhistory (linTail pStar vStar inpOf L) q =
      if q = pStar then []
      else (L.filter fun e => decide (e.proc = q ∧ e.isResp = true)).flatMap fun _ =>
        [.inv q () (inpOf q), .resp q () vStar] := by
  induction L with
  | nil => simp [linTail, History.procSubhistory]
  | cons e rest ih =>
    cases e with
    | inv r u v =>
      cases u
      simp [linTail, ih]
    | resp r u v =>
      cases u
      dsimp only [linTail]
      by_cases hrp : r = pStar
      · subst hrp
        simp only [↓reduceIte, ih]
        by_cases hqp : q = r
        · simp [hqp]
        · simp [hqp, Ne.symm hqp]
      · simp only [hrp, ↓reduceIte, History.procSubhistory_cons, Event.proc_inv, Event.proc_resp,
          ih]
        by_cases hqp : q = pStar
        · subst hqp
          simp [hrp]
        · simp only [hqp, ↓reduceIte, List.filter_cons, Event.proc_resp, Event.isResp_resp,
            and_true]
          by_cases hqr : r = q
          · subst hqr; simp
          · simp [hqr]

/-- If `q ≠ pStar` has `.resp q () w` appearing before `.resp q' () w'` in `L` (each occurring
once), then `respPos (linTail ...) ⟨q, 0⟩ < invPos (linTail ...) ⟨q', 0⟩`. -/
private theorem linTail_prec_of_resp_lt {P V : Type*} [DecidableEq P]
    (pStar : P) (vStar : V) (inpOf : P → V)
    (L : History P (fun _ : Unit => V) (fun _ : Unit => V))
    {q₀ q₁ : P} (hq₀ : q₀ ≠ pStar) (hq₁ : q₁ ≠ pStar) (hne : q₀ ≠ q₁)
    {r₀ r₁ : ℕ} (hr₀ : r₀ < L.length) (hr₁ : r₁ < L.length) (hlt : r₀ < r₁)
    (hget₀ : ∃ w₀, L[r₀]'hr₀ = .resp q₀ () w₀) (hget₁ : ∃ w₁, L[r₁]'hr₁ = .resp q₁ () w₁)
    (huniq₀ : ∀ i (hi : i < L.length), i < r₀ → ∀ w, L[i]'hi ≠ .resp q₀ () w)
    (huniq₁ : ∀ i (hi : i < L.length), i < r₁ → ∀ w, L[i]'hi ≠ .resp q₁ () w) :
    History.prec (linTail pStar vStar inpOf L) ⟨q₀, 0⟩ ⟨q₁, 0⟩ := by
  induction L generalizing r₀ r₁ with
  | nil => cases hr₀
  | cons e rest ih =>
    cases r₁ with
    | zero => omega
    | succ r₁' =>
      cases r₀ with
      | zero =>
        obtain ⟨w₀, heq₀⟩ := hget₀
        simp only [List.getElem_cons_zero] at heq₀
        subst heq₀
        dsimp only [linTail]
        rw [ite_eq_right_iff.mpr fun h => False.elim (hq₀ h)]
        -- Now `linTail` starts with `.inv q₀ () (inpOf q₀) :: .resp q₀ () vStar :: ...`.
        have hresp₀ : History.respPos
            (.inv q₀ () (inpOf q₀) :: .resp q₀ () vStar :: linTail pStar vStar inpOf rest)
            ⟨q₀, 0⟩ = some 1 := by
          simp [History.respPos, History.nthProcPos, List.nthFilterPos]
        -- And `q₁` appears in `linTail ... rest` (since `L[r₁'+1] = .resp q₁ () w₁`).
        have hmem_q₁ : Event.inv q₁ () (inpOf q₁) ∈ linTail pStar vStar inpOf rest := by
          have hsub := procSubhistory_linTail pStar vStar inpOf rest q₁
          have hr₁_mem : Event.resp q₁ () hget₁.choose ∈ rest := by
            have := hget₁.choose_spec; simp only [List.getElem_cons_succ] at this
            rw [← this]; exact List.getElem_mem _
          have hflt_ne : (rest.filter fun ev => decide (ev.proc = q₁ ∧ ev.isResp = true)) ≠ [] :=
            List.ne_nil_of_mem (List.mem_filter.mpr ⟨hr₁_mem, by simp⟩)
          obtain ⟨a, l, hal⟩ := List.exists_cons_of_ne_nil hflt_ne
          have hmem_sub : Event.inv q₁ () (inpOf q₁) ∈
              History.procSubhistory (linTail pStar vStar inpOf rest) q₁ := by
            rw [hsub, ite_eq_right_iff.mpr fun h => False.elim (hq₁ h), hal]
            simp
          exact (List.mem_filter.mp hmem_sub).1
        have hpos_sub : 0 < ((linTail pStar vStar inpOf rest).filter
            fun ev => decide (ev.proc = q₁)).length :=
          List.length_pos_of_mem (List.mem_filter.mpr ⟨hmem_q₁, by simp⟩)
        obtain ⟨i₁, hi₁⟩ := Option.isSome_iff_exists.mp
          ((List.nthFilterPos_isSome_iff
            (fun ev : Event P (fun _ : Unit => V) (fun _ : Unit => V) => decide (ev.proc = q₁))
            (linTail pStar vStar inpOf rest) 0).mpr hpos_sub)
        have hinv₁ : History.invPos
            (.inv q₀ () (inpOf q₀) :: .resp q₀ () vStar :: linTail pStar vStar inpOf rest)
            ⟨q₁, 0⟩ = some (i₁ + 2) := by
          simp [History.invPos, History.nthProcPos, List.nthFilterPos, hne, hi₁]
        exact ⟨1, i₁ + 2, hresp₀, hinv₁, by omega⟩
      | succ r₀' =>
        have hrec := ih (r₀ := r₀') (r₁ := r₁')
          (Nat.lt_of_succ_lt_succ hr₀) (Nat.lt_of_succ_lt_succ hr₁) (Nat.lt_of_succ_lt_succ hlt)
          (by simpa using hget₀) (by simpa using hget₁)
          (fun i hi hlt' w => huniq₀ (i + 1) (Nat.succ_lt_succ hi) (Nat.succ_lt_succ hlt') w)
          (fun i hi hlt' w => huniq₁ (i + 1) (Nat.succ_lt_succ hi) (Nat.succ_lt_succ hlt') w)
        cases e with
        | inv _ _ _ => exact hrec
        | resp r u w =>
          cases u
          dsimp only [linTail]
          split_ifs
          · exact hrec
          · have hr_ne₀ : r ≠ q₀ := fun h =>
              huniq₀ 0 (Nat.zero_lt_succ _) (Nat.zero_lt_succ _) w (by simp [h])
            have hr_ne₁ : r ≠ q₁ := fun h =>
              huniq₁ 0 (Nat.zero_lt_succ _) (Nat.zero_lt_succ _) w (by simp [h])
            obtain ⟨p₀, p₁, hp₀, hp₁, hlt'⟩ := hrec
            refine ⟨p₀ + 2, p₁ + 2, ?_, ?_, by omega⟩
            · simpa [History.respPos, History.nthProcPos, List.nthFilterPos, hr_ne₀] using hp₀
            · simpa [History.invPos, History.nthProcPos, List.nthFilterPos, hr_ne₁] using hp₁

/-- Generic one-shot consensus linearizability criterion: any `ObjectState` history satisfying
`OneShotHistorySync`, Agreement across all responses, and pre-response invocation validity is
Herlihy–Wing linearizable (`IsLinearizable`) with respect to `consensusSeqSpec`. -/
theorem consensus_isLinearizable_of_agreement_invBeforeResp {P V : Type*} [DecidableEq P]
    {S M : Type*} {os : ObjectState P S M V} (hsync : OneShotHistorySync os)
    (hagree : ∀ p₁ p₂ v₁ v₂, Event.resp p₁ () v₁ ∈ os.history →
      Event.resp p₂ () v₂ ∈ os.history → v₁ = v₂)
    (hinv_before : ∀ i (hi : i < os.history.length) p v, os.history[i]'hi = .resp p () v →
      ∃ j, ∃ hj : j < i, ∃ q, os.history[j]'(Nat.lt_trans hj hi) = .inv q () v) :
    IsLinearizable (consensusSeqSpec P V) os.history := by
  let H := os.history
  have hwf : History.WellFormed H := hsync.wellFormed
  by_cases hex_resp : ∃ i, ∃ hi : i < H.length, (H[i]'hi).isResp = true
  · classical
    -- Pick the FIRST response index `i_min` in `H`!
    let i_min := Nat.find hex_resp
    obtain ⟨hi_min, his_resp⟩ := Nat.find_spec hex_resp
    have hi_min_le : ∀ i (hi : i < H.length), (H[i]'hi).isResp = true → i_min ≤ i :=
      fun i hi hr => Nat.find_min' hex_resp ⟨hi, hr⟩
    cases he_min : H[i_min]'hi_min with
    | inv _ _ _ => rw [he_min] at his_resp; cases his_resp
    | resp p₀ u₀ vStar =>
      cases u₀
      have hv_min_mem : Event.resp p₀ () vStar ∈ H := by
        rw [← he_min]; exact List.getElem_mem _
      have hall_vStar : ∀ q w, Event.resp q () w ∈ H → w = vStar :=
        fun q w hm => hagree q p₀ w vStar hm hv_min_mem
      -- Pre-response invocation at `j < i_min` for some `pStar` proposing `vStar`!
      obtain ⟨j, hj_lt, pStar, hj_eq⟩ := hinv_before i_min hi_min p₀ vStar he_min
      have hj_len : j < H.length := Nat.lt_trans hj_lt hi_min
      have hpStar_inv_mem : Event.inv pStar () vStar ∈ H := by
        rw [← hj_eq]; exact List.getElem_mem _
      have hpStar_prop : os.proposed pStar = some vStar :=
        (hsync.mem_inv_iff pStar vStar).mp hpStar_inv_mem
      -- Define `inpOf q`: the value proposed by `q` (defaulting to `vStar`).
      let inpOf : P → V := fun q => (os.proposed q).getD vStar
      -- Define completion extension `H'`: complete `pStar` if still pending, else `H' = H`.
      let R : History P (fun _ : Unit => V) (fun _ : Unit => V) :=
        match os.returned pStar with
        | none => [.resp pStar () vStar]
        | some _ => []
      let H' := H ++ R
      have hR_resp : History.IsRespList R := by
        intro e he; dsimp only [R] at he
        cases hrp : os.returned pStar with
        | none => simp only [hrp, List.mem_singleton] at he; subst he; rfl
        | some _ => simp only [hrp] at he; cases he
      have hproc_H' : ∀ q,
          History.procSubhistory H' q =
            if q = pStar then [.inv pStar () vStar, .resp pStar () vStar]
            else match os.proposed q, os.returned q with
              | none, none => []
              | some v, none => [.inv q () v]
              | some v, some _ => [.inv q () v, .resp q () vStar]
              | none, some _ => [] := by
        intro q
        have hq := hsync q
        dsimp only [H', R]
        rw [History.procSubhistory_append]
        by_cases hqp : q = pStar
        · subst hqp
          simp only [↓reduceIte]
          cases hr : os.returned q with
          | none =>
            simp only [hpStar_prop, hr] at hq
            change History.procSubhistory os.history q ++
              History.procSubhistory [.resp q () vStar] q = _
            rw [hq]; simp [History.procSubhistory]
          | some w =>
            have hw : w = vStar := hall_vStar q w ((hsync.mem_resp_iff q w).mpr hr)
            subst hw
            simp only [hpStar_prop, hr] at hq
            change History.procSubhistory os.history q ++ History.procSubhistory [] q = _
            rw [hq]; simp [History.procSubhistory]
        · simp only [hqp, ↓reduceIte]
          have hR_q : History.procSubhistory R q = [] := by
            dsimp only [R]
            cases os.returned pStar with
            | none => simp [History.procSubhistory, Ne.symm hqp]
            | some _ => rfl
          rw [hR_q, List.append_nil]
          cases hp : os.proposed q <;> cases hr : os.returned q <;> simp only [hp, hr] at hq
          · exact hq
          · exact hq
          · have hw := hall_vStar q _ ((hsync.mem_resp_iff q _).mpr hr)
            subst hw; exact hq
      have hwf' : History.WellFormed H' := by
        intro q; rw [hproc_H' q]
        split_ifs
        · exact ⟨rfl, rfl, trivial⟩
        · cases os.proposed q <;> cases os.returned q <;> simp [History.IsSequential]
      have hExt : History.IsExtension H H' := ⟨R, hR_resp, rfl, hwf'⟩
      -- Construct sequential linearization `S`.
      let S : History P (fun _ : Unit => V) (fun _ : Unit => V) :=
        .inv pStar () vStar :: .resp pStar () vStar :: linTail pStar vStar inpOf H
      have hSeq : History.IsSequential S := ⟨rfl, rfl, linTail_isSequential pStar vStar inpOf H⟩
      have hLeg : History.IsLegal (consensusSeqSpec P V) S := by
        intro x; cases x
        have hobj : History.objSubhistory S () = S := by
          rw [History.objSubhistory, List.filter_eq_self]
          intro e _; cases e.obj; exact decide_eq_true rfl
        rw [hobj, consensusSeqSpec_apply, SeqSpec.mem_ofMachine_allowed]
        exact ⟨rfl, rfl, rfl, rfl, linTail_evalMachine pStar vStar inpOf H⟩
      -- Prove `History.Equivalent (History.complete H') S`.
      have hEq : History.Equivalent (History.complete H') S := by
        intro q
        rw [History.procSubhistory_complete, hproc_H' q]
        dsimp only [S]
        rw [History.procSubhistory_cons, History.procSubhistory_cons, Event.proc_inv,
          Event.proc_resp, procSubhistory_linTail]
        by_cases hqp : q = pStar
        · subst hqp; simp [History.complete]
        · simp only [hqp, Ne.symm hqp, ↓reduceIte]
          have hq := hsync q
          -- Relate `(H.filter fun e => decide (e.proc = q ∧ e.isResp))` to `os.returned q`.
          have hflt_eq : (H.filter fun e => decide (e.proc = q ∧ e.isResp = true)) =
              (History.procSubhistory H q).filter fun e => e.isResp := by
            simp only [History.procSubhistory, List.filter_filter]
            congr 1; funext e; cases e with
            | inv _ _ _ => simp
            | resp r _ _ => simp only [Event.proc_resp, Event.isResp_resp, and_true, Bool.true_and]
                            exact decide_eq_decide.mpr Iff.rfl
          rw [hflt_eq]
          cases hp : os.proposed q <;> cases hr : os.returned q <;> simp only [hp, hr] at hq
          · change History.complete ([] : History P (fun _ : Unit => V) (fun _ : Unit => V)) =
              ((History.procSubhistory os.history q).filter _).flatMap _
            rw [hq]; rfl
          · rename_i v0
            change History.complete
                ([.inv q () v0] : History P (fun _ : Unit => V) (fun _ : Unit => V)) =
              ((History.procSubhistory os.history q).filter _).flatMap _
            rw [hq]; simp [History.complete]
          · rename_i v0 w0
            change History.complete
                ([.inv q () v0, .resp q () vStar] :
                  History P (fun _ : Unit => V) (fun _ : Unit => V)) =
              ((History.procSubhistory os.history q).filter _).flatMap _
            rw [hq]; simp [History.complete, inpOf, hp]; rfl
      -- Prove L2 precedence preservation for completed ops in `H'`.
      have hL2 : ∀ e₀ e₁, History.IsCompletedOp H' e₀ → History.IsCompletedOp H' e₁ →
          History.prec H e₀ e₁ → History.prec S e₀ e₁ := by
        intro e₀ e₁ hc₀ hc₁ hprec
        -- Every completed op in `H'` has `idx = 0` (since each proc has at most 2 events).
        have hidx_zero : ∀ e, History.IsCompletedOp H' e → e.idx = 0 := by
          intro e hc
          rw [History.isCompletedOp_iff_lt_length, hproc_H' e.proc] at hc
          split_ifs at hc
          · simp only [List.length_cons, List.length_nil] at hc; omega
          · cases hp : os.proposed e.proc <;> cases hr : os.returned e.proc <;>
              simp only [hp, hr, List.length_cons, List.length_nil] at hc <;> omega
        have hi₀ : e₀.idx = 0 := hidx_zero e₀ hc₀
        have hi₁ : e₁.idx = 0 := hidx_zero e₁ hc₁
        obtain ⟨r₀, i₁, hr₀_pos, hi₁_pos, hlt_r₀_i₁⟩ := hprec
        have hne_proc : e₀.proc ≠ e₁.proc := by
          intro heq
          have he : e₀ = e₁ := by
            cases e₀; cases e₁; simp only at heq hi₀ hi₁; subst heq; simp [hi₀, hi₁]
          subst he
          exact History.prec_irrefl H e₀ ⟨r₀, i₁, hr₀_pos, hi₁_pos, hlt_r₀_i₁⟩
        -- `r₀` is the index of a `.resp e₀.proc () _` in `H`, so `i_min ≤ r₀`.
        obtain ⟨hr₀_lt, hr₀_sub_eq, _⟩ := List.nthFilterPos_lt_length hr₀_pos
        have hr₀_get : ∃ w₀, H[r₀]'hr₀_lt = .resp e₀.proc () w₀ := by
          have hsub_r₀ : (History.procSubhistory H e₀.proc)[1]? = some (H[r₀]'hr₀_lt) := by
            rw [List.getElem?_eq_getElem hr₀_lt, hi₀] at hr₀_sub_eq
            exact hr₀_sub_eq.symm
          have hq₀ := hsync e₀.proc
          cases hp0 : os.proposed e₀.proc <;> cases hr0 : os.returned e₀.proc <;>
            simp only [hp0, hr0] at hq₀ <;> rw [hq₀] at hsub_r₀
          · simp at hsub_r₀
          · simp at hsub_r₀
          · simp only [List.getElem?_cons_succ, List.getElem?_cons_zero,
              Option.some.injEq] at hsub_r₀
            exact ⟨_, hsub_r₀.symm⟩
        have hi_min_le_r₀ : i_min ≤ r₀ :=
          hi_min_le r₀ hr₀_lt (by obtain ⟨w₀, hw₀⟩ := hr₀_get; simp [hw₀])
        -- `e₁.proc ≠ pStar` because `invPos H ⟨pStar, 0⟩ = some j` and `j < i_min ≤ r₀ < i₁`!
        have he₁_ne_pStar : e₁.proc ≠ pStar := by
          intro hpe₁
          have hi₁_eq_j : i₁ = j := by
            have hcnt_j : ((H.take j).filter fun e => decide (e.proc = pStar)).length = 0 := by
              by_contra hne0
              obtain ⟨e', he'⟩ := List.exists_mem_of_length_pos (Nat.pos_of_ne_zero hne0)
              have hmem_take := (List.mem_filter.mp he').1
              have hproc_e' : e'.proc = pStar := of_decide_eq_true (List.mem_filter.mp he').2
              obtain ⟨k, hk, hk_eq⟩ := List.getElem_of_mem hmem_take
              have hk_lt : k < j := by rw [List.length_take] at hk; omega
              have hk_H : H[k]'(Nat.lt_trans hk_lt hj_len) = e' := by
                simpa [List.getElem_take] using hk_eq
              -- So `pStar` has an event at `k < j` AND `.inv pStar () vStar` at `j`.
              -- So `procSubhistory H pStar` has length ≥ 2 with a second `.inv`, impossible!
              have hsub_len : 2 ≤ (History.procSubhistory H pStar).length := by
                have h2 : (H.filter fun e => decide (e.proc = pStar)) =
                    ((H.take j).filter fun e => decide (e.proc = pStar)) ++
                    ((H.drop j).filter fun e => decide (e.proc = pStar)) := by
                  rw [← List.filter_append, List.take_append_drop]
                have h1a : 1 ≤ ((H.take j).filter fun e => decide (e.proc = pStar)).length :=
                  Nat.pos_of_ne_zero hne0
                have h1b : 1 ≤ ((H.drop j).filter fun e => decide (e.proc = pStar)).length := by
                  have hdj : (H.drop j)[0]'(by simp; omega) = Event.inv pStar () vStar := by
                    simpa [List.getElem_drop] using hj_eq
                  have hmem_dj : Event.inv pStar () vStar ∈
                      (H.drop j).filter fun e => decide (e.proc = pStar) :=
                    List.mem_filter.mpr ⟨by rw [← hdj]; exact List.getElem_mem _, by simp⟩
                  exact List.length_pos_of_mem hmem_dj
                simp only [History.procSubhistory, h2, List.length_append]; omega
              -- The event before `j` cannot be `.resp` (by `i_min` minimality), so it is `.inv`.
              have hfirst_inv : Event.inv pStar () vStar ∈ (H.take j).filter fun e =>
                  decide (e.proc = pStar) := by
                have hp_sub := hsync pStar
                cases hrp : os.returned pStar with
                | none =>
                  simp only [hpStar_prop, hrp] at hp_sub
                  have hlen1 : (History.procSubhistory H pStar).length = 1 := by
                    change (History.procSubhistory os.history pStar).length = 1
                    rw [hp_sub]; rfl
                  omega
                | some w =>
                  simp only [hpStar_prop, hrp] at hp_sub
                  -- If `H[k]` were `.resp`, then `k < j < i_min`, contradicting minimality.
                  cases he_k : e' with
                  | resp r' u' w' =>
                    have := hi_min_le k (Nat.lt_trans hk_lt hj_len) (by rw [hk_H, he_k]; rfl)
                    omega
                  | inv r' u' v' =>
                    cases u'
                    rw [he_k] at hproc_e'
                    have hr'_eq : r' = pStar := hproc_e'
                    rcases hr'_eq with rfl
                    have hmem_H : Event.inv r' () v' ∈ H := by
                      rw [← he_k, ← hk_H]; exact List.getElem_mem _
                    have hv'_eq : v' = vStar := Option.some.inj
                      (((hsync.mem_inv_iff r' v').mp hmem_H).symm.trans hpStar_prop)
                    rcases hv'_eq with rfl
                    exact he_k ▸ he'
              -- `inv pStar () vStar` occurs in `H.take j` and at `H[j]`, giving `count ≥ 2`.
              have hcount_ge2 :
                  2 ≤ (History.procSubhistory H pStar).count (.inv pStar () vStar) := by
                have h2 : History.procSubhistory H pStar =
                    ((H.take j).filter fun e => decide (e.proc = pStar)) ++
                    ((H.drop j).filter fun e => decide (e.proc = pStar)) := by
                  simp only [History.procSubhistory, ← List.filter_append, List.take_append_drop]
                rw [h2, List.count_append]
                have c1 : 1 ≤ ((H.take j).filter fun e => decide (e.proc = pStar)).count
                    (.inv pStar () vStar) := List.count_pos_iff.mpr hfirst_inv
                have c2 : 1 ≤ ((H.drop j).filter fun e => decide (e.proc = pStar)).count
                    (.inv pStar () vStar) := List.count_pos_iff.mpr (by
                  refine List.mem_filter.mpr ⟨?_, by simp⟩
                  have : (H.drop j)[0]'(by simp; omega) = Event.inv pStar () vStar := by
                    simpa [List.getElem_drop] using hj_eq
                  rw [← this]; exact List.getElem_mem _)
                omega
              have hp_sub := hsync pStar
              cases hrp : os.returned pStar <;> simp only [hpStar_prop, hrp] at hp_sub <;>
                rw [hp_sub] at hcount_ge2 <;> simp at hcount_ge2
            have hj_pos : List.nthFilterPos (fun e => decide (e.proc = pStar)) H 0 = some j := by
              rw [← List.take_append_drop j H,
                List.nthFilterPos_append_right (H.take j) (H.drop j) (by omega)]
              have hdrop : H.drop j = .inv pStar () vStar :: H.drop (j + 1) := by
                rw [← hj_eq]; exact List.drop_eq_getElem_cons hj_len
              rw [hdrop, hcnt_j, Nat.sub_zero,
                List.nthFilterPos_cons_zero_of_true (H.drop (j + 1)) (by simp)]
              simp [Nat.min_eq_left (Nat.le_of_lt hj_len)]
            have hi₁_pos' : List.nthFilterPos (fun e => decide (e.proc = pStar)) H 0 = some i₁ := by
              simpa [History.invPos, History.nthProcPos, hi₁, hpe₁] using hi₁_pos
            exact Option.some.inj (hi₁_pos'.symm.trans hj_pos)
          omega
        -- Now handle `e₀.proc = pStar` vs `e₀.proc ≠ pStar`.
        have he₁_ret : os.returned e₁.proc = some vStar := by
          rw [History.isCompletedOp_iff_lt_length, hproc_H' e₁.proc,
            ite_eq_right_iff.mpr fun h => False.elim (he₁_ne_pStar h)] at hc₁
          cases hp1 : os.proposed e₁.proc <;> cases hr1 : os.returned e₁.proc <;>
            simp only [hp1, hr1, List.length_nil, List.length_cons] at hc₁
          · omega
          · omega
          · omega
          · rename_i v1 w1
            have hw1 := hall_vStar e₁.proc w1 ((hsync.mem_resp_iff e₁.proc w1).mpr hr1)
            exact congrArg some hw1
        have he₁_in_tail : Event.inv e₁.proc () (inpOf e₁.proc) ∈ linTail pStar vStar inpOf H := by
          have hsub := procSubhistory_linTail pStar vStar inpOf H e₁.proc
          have hrm : Event.resp e₁.proc () vStar ∈ H :=
            (hsync.mem_resp_iff e₁.proc vStar).mpr he₁_ret
          have hflt_ne : (H.filter fun ev => decide (ev.proc = e₁.proc ∧ ev.isResp = true)) ≠ [] :=
            List.ne_nil_of_mem (List.mem_filter.mpr ⟨hrm, by simp⟩)
          obtain ⟨a, l, hal⟩ := List.exists_cons_of_ne_nil hflt_ne
          have hms : Event.inv e₁.proc () (inpOf e₁.proc) ∈
              History.procSubhistory (linTail pStar vStar inpOf H) e₁.proc := by
            rw [hsub, ite_eq_right_iff.mpr fun h => False.elim (he₁_ne_pStar h), hal]; simp
          exact (List.mem_filter.mp hms).1
        by_cases he₀_pStar : e₀.proc = pStar
        · -- `e₀.proc = pStar`: `e₀` is at `(0, 1)` in `S`, while `e₁` starts at `≥ 2`!
          have hresp₀_S : History.respPos S e₀ = some 1 := by
            simp [S, History.respPos, History.nthProcPos, List.nthFilterPos, hi₀, he₀_pStar]
          have hpos_t : 0 < ((linTail pStar vStar inpOf H).filter
              fun ev => decide (ev.proc = e₁.proc)).length :=
            List.length_pos_of_mem (List.mem_filter.mpr ⟨he₁_in_tail, by simp⟩)
          obtain ⟨i₁', hi₁'⟩ := Option.isSome_iff_exists.mp
            ((List.nthFilterPos_isSome_iff
              (fun ev : Event P (fun _ : Unit => V) (fun _ : Unit => V) =>
                decide (ev.proc = e₁.proc))
              (linTail pStar vStar inpOf H) 0).mpr hpos_t)
          have hinv₁_S : History.invPos S e₁ = some (i₁' + 2) := by
            simp [S, History.invPos, History.nthProcPos, List.nthFilterPos, hi₁,
              Ne.symm he₁_ne_pStar, hi₁']
          exact ⟨1, i₁' + 2, hresp₀_S, hinv₁_S, by omega⟩
        · -- Both `e₀.proc ≠ pStar` and `e₁.proc ≠ pStar`: `r₀ < i₁ < r₁`!
          have hc₁_H : History.IsCompletedOp H e₁ := by
            rw [History.isCompletedOp_iff_lt_length]
            have hq₁ := hsync e₁.proc
            cases hp1 : os.proposed e₁.proc with
            | none => simp [hp1, he₁_ret] at hq₁
            | some v1 => simp only [hp1, he₁_ret] at hq₁; rw [hq₁]; simp [hi₁]
          obtain ⟨r₁, hr₁_pos⟩ := Option.isSome_iff_exists.mp hc₁_H
          obtain ⟨i₁', hi₁'_pos, hi₁'_lt_r₁⟩ := History.invPos_of_respPos hr₁_pos
          have hi₁_eq : i₁ = i₁' := Option.some.inj (hi₁_pos.symm.trans hi₁'_pos)
          have hr₀_lt_r₁ : r₀ < r₁ := by omega
          obtain ⟨hr₁_lt, hr₁_sub_eq, _⟩ := List.nthFilterPos_lt_length hr₁_pos
          have hr₁_get : ∃ w₁, H[r₁]'hr₁_lt = .resp e₁.proc () w₁ := by
            have hsub_r₁ : (History.procSubhistory H e₁.proc)[1]? = some (H[r₁]'hr₁_lt) := by
              rw [List.getElem?_eq_getElem hr₁_lt, hi₁] at hr₁_sub_eq
              exact hr₁_sub_eq.symm
            have hq₁ := hsync e₁.proc
            cases hp1 : os.proposed e₁.proc with
            | none => simp [hp1, he₁_ret] at hq₁
            | some v1 =>
              simp only [hp1, he₁_ret] at hq₁
              rw [hq₁] at hsub_r₁
              simp only [List.getElem?_cons_succ, List.getElem?_cons_zero,
                Option.some.injEq] at hsub_r₁
              exact ⟨vStar, hsub_r₁.symm⟩
          -- Uniqueness of `.resp q () _` in `H` (from `HistorySyncInv`).
          have huniq_resp : ∀ q r (hr : r < H.length), (∃ w, H[r]'hr = .resp q () w) →
              ∀ i (hi : i < H.length), i < r → ∀ w, H[i]'hi ≠ .resp q () w := by
            intro q r hr ⟨wr, hwr⟩ i hi hlt_ir wi hwi
            have hcnt : 2 ≤ (History.procSubhistory H q).countP (fun e => e.isResp) := by
              have h2 : History.procSubhistory H q =
                  ((H.take r).filter fun e => decide (e.proc = q)) ++
                  ((H.drop r).filter fun e => decide (e.proc = q)) := by
                simp only [History.procSubhistory, ← List.filter_append, List.take_append_drop]
              rw [h2, List.countP_append]
              have c1 : 1 ≤ ((H.take r).filter fun e => decide (e.proc = q)).countP
                  (fun e => e.isResp) :=
                List.countP_pos_iff.mpr ⟨.resp q () wi, List.mem_filter.mpr ⟨by
                  have : (H.take r)[i]'(by rw [List.length_take]; omega) = .resp q () wi := by
                    simpa [List.getElem_take] using hwi
                  rw [← this]; exact List.getElem_mem _, by simp⟩, rfl⟩
              have c2 : 1 ≤ ((H.drop r).filter fun e => decide (e.proc = q)).countP
                  (fun e => e.isResp) :=
                List.countP_pos_iff.mpr ⟨.resp q () wr, List.mem_filter.mpr ⟨by
                  have : (H.drop r)[0]'(by simp; omega) = .resp q () wr := by
                    simpa [List.getElem_drop] using hwr
                  rw [← this]; exact List.getElem_mem _, by simp⟩, rfl⟩
              omega
            have hq := hsync q
            cases hpq : os.proposed q <;> cases hrq : os.returned q <;>
              simp only [hpq, hrq] at hq
            · rw [hq] at hcnt; simp at hcnt
            · rw [hq] at hcnt; simp at hcnt
            · rw [hq] at hcnt; simp at hcnt
          have hprec_tail := linTail_prec_of_resp_lt pStar vStar inpOf H he₀_pStar he₁_ne_pStar
            hne_proc hr₀_lt hr₁_lt hr₀_lt_r₁ hr₀_get hr₁_get
            (huniq_resp e₀.proc r₀ hr₀_lt hr₀_get) (huniq_resp e₁.proc r₁ hr₁_lt hr₁_get)
          obtain ⟨p₀, p₁, hp₀, hp₁, hlt'⟩ := hprec_tail
          refine ⟨p₀ + 2, p₁ + 2, ?_, ?_, by omega⟩
          · simpa [S, History.respPos, History.nthProcPos, List.nthFilterPos, hi₀,
              Ne.symm he₀_pStar] using hp₀
          · simpa [S, History.invPos, History.nthProcPos, List.nthFilterPos, hi₁,
              Ne.symm he₁_ne_pStar] using hp₁
      exact ⟨H', hExt, S, hSeq, hLeg, hEq, hL2⟩
  · -- No response event in `H` at all: `H' = H`, `S = []`!
    have hno_ret : ∀ q, os.returned q = none := by
      intro q
      cases hr : os.returned q with
      | none => rfl
      | some w =>
        have hm : Event.resp q () w ∈ H := (hsync.mem_resp_iff q w).mpr hr
        obtain ⟨i, hi, heq⟩ := List.getElem_of_mem hm
        exact False.elim (hex_resp ⟨i, hi, by simp [heq]⟩)
    refine ⟨H, History.IsExtension.refl hwf, [], trivial,
      fun x => by
        cases x
        rw [History.objSubhistory, List.filter_nil, consensusSeqSpec_apply,
          SeqSpec.mem_ofMachine_allowed]
        trivial,
      ?_, ?_⟩
    · intro q
      rw [History.procSubhistory_complete]
      have hq := hsync q
      change History.complete (History.procSubhistory os.history q) = []
      cases hp : os.proposed q <;> simp only [hp, hno_ret q] at hq <;>
        rw [hq] <;> simp [History.complete]
    · intro e₀ _ hc₀ _ _
      rw [History.isCompletedOp_iff_lt_length] at hc₀
      have hq := hsync e₀.proc
      cases hp : os.proposed e₀.proc <;> simp only [hp, hno_ret e₀.proc] at hq <;>
        rw [hq] at hc₀ <;> simp at hc₀

/-- **Linearizability for `fastObjectProtocol`**: under `2 * e + f - 1 ≤ |Π|`, `2 * f + 1 ≤ |Π|`,
`e ≤ f`, every finite history `(r.stateAfter (fastObjectProtocol ord Δ f e) t).history` of any
valid partially synchronous run with at most `f` crashes is linearizable with respect to
`consensusSeqSpec`. -/
theorem fastObject_linearizable {P V : Type*} [Fintype P] [DecidableEq P] [LinearOrder V]
    {ord : P ≃ Fin (Fintype.card P)} {Δ f e : ℕ}
    (hef_n : 2 * e + f - 1 ≤ Fintype.card P) (hf : 2 * f + 1 ≤ Fintype.card P) (hef : e ≤ f)
    {r : ObjectRun P V} (hval : r.Valid (fastObjectProtocol ord Δ f e) Δ f) (t : ℕ) :
    IsLinearizable (consensusSeqSpec P V)
      (r.stateAfter (fastObjectProtocol ord Δ f e) t).history := by
  have hsync := objectRun_oneShotHistorySync (fastObjectProtocol ord Δ f e) hval (t + 1)
  obtain ⟨tr, htr, _, _, _, hret⟩ := objectRun_to_validTrace ord Δ f e hval (t + 1)
  have hagree_tr := (proto_lock_agreement (by simpa using hef_n) hf hef
    (stateInv_init_obj ord f e) rfl rfl (fun _ => rfl) htr).2
  have hagree : ∀ p₁ p₂ v₁ v₂,
      Event.resp p₁ () v₁ ∈ (r.stateAfter (fastObjectProtocol ord Δ f e) t).history →
      Event.resp p₂ () v₂ ∈ (r.stateAfter (fastObjectProtocol ord Δ f e) t).history → v₁ = v₂ :=
    fun p₁ p₂ v₁ v₂ h1 h2 =>
      hagree_tr p₁ p₂ v₁ v₂ (hret p₁ v₁ ((hsync.mem_resp_iff p₁ v₁).mp h1))
        (hret p₂ v₂ ((hsync.mem_resp_iff p₂ v₂).mp h2))
  exact consensus_isLinearizable_of_agreement_invBeforeResp hsync hagree
    (objectRun_history_inv_before_resp ord Δ f e hval (t + 1))

end Papers.arxiv_2505_03627
