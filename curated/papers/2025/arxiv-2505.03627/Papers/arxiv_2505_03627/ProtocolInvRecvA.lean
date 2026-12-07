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

public import Papers.arxiv_2505_03627.ProtocolInvDefs

/-!
# Trace Invariant Preservation for Receive Steps (Part 1)

Proves `StateInv` preservation under `.recv` for `heartbeat`, `wakeup`, `propose`, `decide`,
`oneA`, and `twoA` messages.

## Main results

* `stateInv_step_recv_heartbeat`, `stateInv_step_recv_wakeup`, `stateInv_step_recv_propose`,
  `stateInv_step_recv_decide`, `stateInv_step_recv_oneA`, `stateInv_step_recv_twoA`.
-/

public section

namespace Papers.arxiv_2505_03627

private theorem applyProtoOut_field_lift {P V α : Type*} [DecidableEq P]
    {u : ProtoState P V} {p : P} {t : ℕ}
    {out : StepOut P (FastLocalState P V) (FastMsg P V) V} {fv : Option V}
    {f : FastLocalState P V → α} (hf : f out.nextState = f (u.proc p)) (q : P) :
    f ((applyProtoOut u p t out fv).proc q) = f (u.proc q) := by
  by_cases hqp : q = p <;> simp [hqp, hf]

private theorem applyProtoOut_initial_eq_proposed {P V : Type*} [Fintype P] [DecidableEq P]
    [LinearOrder V] {isObj : Bool} {ord : P ≃ Fin (Fintype.card P)} {f e : ℕ}
    {u : ProtoState P V} (hinv : StateInv isObj ord f e u)
    {p : P} {t : ℕ} {out : StepOut P (FastLocalState P V) (FastMsg P V) V} {fv : Option V}
    (hinit : out.nextState.initial = (u.proc p).initial) :
    ∀ q w, ((applyProtoOut u p t out fv).proc q).initial = some w →
      (applyProtoOut u p t out fv).proposed q = some w :=
  fun q w h => hinv.initial_eq_proposed q w (by rwa [applyProtoOut_field_lift hinit] at h)

private theorem applyProtoOut_knownVal_proposed {P V : Type*} [Fintype P] [DecidableEq P]
    [LinearOrder V] {isObj : Bool} {ord : P ≃ Fin (Fintype.card P)} {f e : ℕ}
    {u : ProtoState P V} (hinv : StateInv isObj ord f e u)
    {p : P} {t : ℕ} {out : StepOut P (FastLocalState P V) (FastMsg P V) V} {fv : Option V}
    (hkv : out.nextState.knownVal = (u.proc p).knownVal) :
    ∀ q w, ((applyProtoOut u p t out fv).proc q).knownVal = some w →
      IsProposed (applyProtoOut u p t out fv) w :=
  fun q w h => hinv.knownVal_proposed q w (by rwa [applyProtoOut_field_lift hkv] at h)

private theorem applyProtoOut_decided_proposed {P V : Type*} [Fintype P] [DecidableEq P]
    [LinearOrder V] {isObj : Bool} {ord : P ≃ Fin (Fintype.card P)} {f e : ℕ}
    {u : ProtoState P V} (hinv : StateInv isObj ord f e u)
    {p : P} {t : ℕ} {out : StepOut P (FastLocalState P V) (FastMsg P V) V} {fv : Option V}
    (hdec : out.nextState.decided = (u.proc p).decided) :
    ∀ q w, ((applyProtoOut u p t out fv).proc q).decided = some w →
      IsProposed (applyProtoOut u p t out fv) w :=
  fun q w h => hinv.decided_proposed q w (by rwa [applyProtoOut_field_lift hdec] at h)

private theorem applyProtoOut_decisions_sound_none {P V : Type*} [Fintype P] [DecidableEq P]
    [LinearOrder V] {isObj : Bool} {ord : P ≃ Fin (Fintype.card P)} {f e : ℕ}
    {u : ProtoState P V} (hinv : StateInv isObj ord f e u)
    {p : P} {t : ℕ} {out : StepOut P (FastLocalState P V) (FastMsg P V) V} {fv : Option V}
    (hdv : out.decideVal = none) (hdec : out.nextState.decided = (u.proc p).decided) :
    ∀ q w, (q, w) ∈ (applyProtoOut u p t out fv).decisions →
      IsProposed (applyProtoOut u p t out fv) w ∧
        ((applyProtoOut u p t out fv).proc q).decided = some w := by
  intro q w h
  simp only [applyProtoOut_decisions, hdv, List.append_nil] at h
  have hs := hinv.decisions_sound q w h
  exact ⟨hs.1, by rw [applyProtoOut_field_lift hdec]; exact hs.2⟩

private theorem applyProtoOut_propose_sound {P V : Type*} [Fintype P] [DecidableEq P]
    [LinearOrder V] {isObj : Bool} {ord : P ≃ Fin (Fintype.card P)} {f e : ℕ}
    {u : ProtoState P V} (hinv : StateInv isObj ord f e u)
    {p : P} {t : ℕ} {out : StepOut P (FastLocalState P V) (FastMsg P V) V} {fv : Option V}
    (hinit : out.nextState.initial = (u.proc p).initial)
    (hno : ∀ pkt ∈ (applyProtoOut u p t out fv).sent, ∀ w,
      pkt.pkt.body = .propose w → pkt ∈ u.sent) :
    ∀ q w, SentPropose (applyProtoOut u p t out fv) q w →
      ((applyProtoOut u p t out fv).proc q).initial = some w := by
  intro q w ⟨pkt, hm, h1, h2⟩
  rw [applyProtoOut_field_lift hinit]
  exact hinv.propose_sound q w ⟨pkt, hno pkt hm w h2, h1, h2⟩

private theorem applyProtoOut_twoA_sound {P V : Type*} [Fintype P] [DecidableEq P]
    [LinearOrder V] {isObj : Bool} {ord : P ≃ Fin (Fintype.card P)} {f e : ℕ}
    {u : ProtoState P V} (hinv : StateInv isObj ord f e u)
    {p : P} {t : ℕ} {out : StepOut P (FastLocalState P V) (FastMsg P V) V} {fv : Option V}
    (hs2a : out.nextState.sent2A = (u.proc p).sent2A)
    (hno : ∀ pkt ∈ (applyProtoOut u p t out fv).sent, ∀ b w,
      pkt.pkt.body = .twoA b w → pkt ∈ u.sent) :
    ∀ pkt ∈ (applyProtoOut u p t out fv).sent, ∀ b w, pkt.pkt.body = .twoA b w →
      0 < b ∧ b % Fintype.card P = (ord pkt.pkt.src).1 ∧
        ((applyProtoOut u p t out fv).proc pkt.pkt.src).sent2A b = true ∧
        IsProposed (applyProtoOut u p t out fv) w := by
  intro pkt hm b w hb
  have hs := hinv.twoA_sound pkt (hno pkt hm b w hb) b w hb
  exact ⟨hs.1, hs.2.1, (by
    rw [applyProtoOut_field_lift (f := fun s => s.sent2A b) (congrFun hs2a b)]
    exact hs.2.2.1), hs.2.2.2⟩

private theorem applyProtoOut_twoBs_sound {P V : Type*} [Fintype P] [DecidableEq P]
    [LinearOrder V] {isObj : Bool} {ord : P ≃ Fin (Fintype.card P)} {f e : ℕ}
    {u : ProtoState P V} (hinv : StateInv isObj ord f e u)
    {p : P} {t : ℕ} {out : StepOut P (FastLocalState P V) (FastMsg P V) V} {fv : Option V}
    (h2bs : out.nextState.twoBs = (u.proc p).twoBs) :
    ∀ q b w r, ((applyProtoOut u p t out fv).proc q).twoBs b w r = true →
      SentTwoB (applyProtoOut u p t out fv) r b w q := by
  intro q b w r h
  rw [applyProtoOut_field_lift (f := fun s => s.twoBs b w r)
    (congrFun (congrFun (congrFun h2bs b) w) r)] at h
  obtain ⟨pkt, hm, a1, a2, a3⟩ := hinv.twoBs_sound q b w r h
  exact ⟨pkt, List.mem_append_left _ hm, a1, a2, a3⟩

private theorem applyProtoOut_oneBs_sound {P V : Type*} [Fintype P] [DecidableEq P]
    [LinearOrder V] {isObj : Bool} {ord : P ≃ Fin (Fintype.card P)} {f e : ℕ}
    {u : ProtoState P V} (hinv : StateInv isObj ord f e u)
    {p : P} {t : ℕ} {out : StepOut P (FastLocalState P V) (FastMsg P V) V} {fv : Option V}
    (h1bs : out.nextState.oneBs = (u.proc p).oneBs) :
    ∀ q b r ent, ((applyProtoOut u p t out fv).proc q).oneBs b r = some ent →
      SentOneB (applyProtoOut u p t out fv) r b ent := by
  intro q b r ent h
  rw [applyProtoOut_field_lift (f := fun s => s.oneBs b r) (congrFun (congrFun h1bs b) r)] at h
  obtain ⟨pkt, hm, a1, a2⟩ := hinv.oneBs_sound q b r ent h
  exact ⟨pkt, List.mem_append_left _ hm, a1, a2⟩

private theorem applyProtoOut_val_proposed {P V : Type*} [Fintype P] [DecidableEq P] [LinearOrder V]
    {isObj : Bool} {ord : P ≃ Fin (Fintype.card P)} {f e : ℕ}
    {u : ProtoState P V} (hinv : StateInv isObj ord f e u)
    {p : P} {t : ℕ} {out : StepOut P (FastLocalState P V) (FastMsg P V) V} {fv : Option V}
    {v : V} (hval : out.nextState.val = some v) (hv : IsProposed u v) :
    ∀ q w, ((applyProtoOut u p t out fv).proc q).val = some w →
      IsProposed (applyProtoOut u p t out fv) w := by
  intro q w h
  by_cases hqp : q = p
  · subst hqp; simp only [applyProtoOut_proc, ite_true, hval, Option.some.injEq] at h
    exact h ▸ hv
  · simp only [applyProtoOut_proc, hqp, ite_false] at h
    exact hinv.val_proposed q w h

/-- `StateInv` is preserved by receiving `.heartbeat ts`. -/
theorem stateInv_step_recv_heartbeat {P V : Type*} [Fintype P] [DecidableEq P] [LinearOrder V]
    {isObj : Bool} {ord : P ≃ Fin (Fintype.card P)} {Δ f e : ℕ}
    {u : ProtoState P V} (hinv : StateInv isObj ord f e u)
    {p : P} {t : ℕ} {src : P} (ts : ℕ)
    (_hva : ValidAct isObj u (.recv p t src (.heartbeat ts))) :
    StateInv isObj ord f e (stepProto isObj ord Δ f e u (.recv p t src (.heartbeat ts))) := by
  rw [stepProto_recv]; dsimp only []; rw [fastOnRecv_heartbeat]; dsimp only []
  exact stateInv_of_harmless hinv
    (fun q => by by_cases h : q = p <;> simp [h])
    (fun q => by by_cases h : q = p <;> simp [h])
    (fun q => by by_cases h : q = p <;> simp [h])
    (fun q => by by_cases h : q = p <;> simp [h])
    (fun q => by by_cases h : q = p <;> simp [h])
    (fun q => by by_cases h : q = p <;> simp [h])
    (fun q b hb => by
      by_cases h : q = p
      · subst h; simpa using hb
      · simpa [h] using hb)
    (fun _ _ h => h) (by simp) rfl
    (fun _ hm => List.mem_append_left _ hm)
    (fun pkt hm hnot => by
      simp only [applyProtoOut_sent, mkTimedPackets_nil, List.append_nil] at hm
      exact False.elim (hnot hm))
    (fun q w hw => by
      rcases eq_or_ne q p with rfl | h
      · exact hinv.knownVal_proposed q w (by simpa using hw)
      · exact hinv.knownVal_proposed q w (by simpa [h] using hw))
    (fun q b w r hr => by
      rcases eq_or_ne q p with rfl | h
      · exact hinv.twoBs_sound q b w r (by simpa using hr)
      · exact hinv.twoBs_sound q b w r (by simpa [h] using hr))
    (fun q b r ent he => by
      rcases eq_or_ne q p with rfl | h
      · exact hinv.oneBs_sound q b r ent (by simpa using he)
      · exact hinv.oneBs_sound q b r ent (by simpa [h] using he))

/-- `StateInv` is preserved by receiving `.wakeup v`. -/
theorem stateInv_step_recv_wakeup {P V : Type*} [Fintype P] [DecidableEq P] [LinearOrder V]
    {isObj : Bool} {ord : P ≃ Fin (Fintype.card P)} {Δ f e : ℕ}
    {u : ProtoState P V} (hinv : StateInv isObj ord f e u)
    {p : P} {t : ℕ} {src : P} (v : V)
    (hva : ValidAct isObj u (.recv p t src (.wakeup v))) :
    StateInv isObj ord f e (stepProto isObj ord Δ f e u (.recv p t src (.wakeup v))) := by
  obtain ⟨pkt_in, hpkt_mem, _, _, hpkt_body⟩ := hva
  have hv_prop : IsProposed u v := hinv.wakeup_proposed pkt_in hpkt_mem v hpkt_body
  rw [stepProto_recv]; dsimp only []; rw [fastOnRecv_wakeup]
  exact stateInv_of_harmless hinv
    (fun q => by by_cases h : q = p <;> simp [h])
    (fun q => by by_cases h : q = p <;> simp [h])
    (fun q => by by_cases h : q = p <;> simp [h])
    (fun q => by by_cases h : q = p <;> simp [h])
    (fun q => by by_cases h : q = p <;> simp [h])
    (fun q => by by_cases h : q = p <;> simp [h])
    (fun q b hb => by
      by_cases h : q = p
      · subst h; simpa using hb
      · simpa [h] using hb)
    (fun _ _ h => h) (by simp) rfl
    (fun _ hm => List.mem_append_left _ hm)
    (fun pkt hm hnot => by
      simp only [applyProtoOut_sent, mkTimedPackets_nil, List.append_nil] at hm
      exact False.elim (hnot hm))
    (fun q w hw => by
      rcases eq_or_ne q p with rfl | h
      · simp only [applyProtoOut_proc, ite_true] at hw
        cases hk : (u.proc q).knownVal with
        | some w0 =>
          rw [hk] at hw; simp only [Option.or, Option.some.injEq] at hw
          exact hinv.knownVal_proposed q w (hw ▸ hk)
        | none =>
          rw [hk] at hw; simp only [Option.or, Option.some.injEq] at hw; exact hw ▸ hv_prop
      · exact hinv.knownVal_proposed q w (by simpa [h] using hw))
    (fun q b w r hr => by
      rcases eq_or_ne q p with rfl | h
      · exact hinv.twoBs_sound q b w r (by simpa using hr)
      · exact hinv.twoBs_sound q b w r (by simpa [h] using hr))
    (fun q b r ent he => by
      rcases eq_or_ne q p with rfl | h
      · exact hinv.oneBs_sound q b r ent (by simpa using he)
      · exact hinv.oneBs_sound q b r ent (by simpa [h] using he))

private theorem applyProtoOut_sent_of_ne_singleton {P V : Type*} [DecidableEq P]
    {u : ProtoState P V} {p : P} {t : ℕ} {out : StepOut P (FastLocalState P V) (FastMsg P V) V}
    {fv : Option V} {dst : P} {body : FastMsg P V} (hout : out.outgoing = [(dst, body)])
    {pkt : TimedPacket P (FastMsg P V)} (hm : pkt ∈ (applyProtoOut u p t out fv).sent)
    (hne : pkt.pkt.body ≠ body) : pkt ∈ u.sent := by
  rcases List.mem_append.mp hm with h1 | h2
  · exact h1
  · obtain ⟨_, _, ho⟩ := mem_mkTimedPackets_iff.mp h2
    rw [hout] at ho; simp only [List.mem_singleton, Prod.mk.injEq] at ho
    exact False.elim (hne ho.2)

private theorem not_basic_twoB {P V : Type*} (b : ℕ) (v : V) :
    (∀ w : V, FastMsg.twoB (P := P) b v ≠ .propose w) ∧
    (∀ w : V, FastMsg.twoB (P := P) b v ≠ .wakeup w) ∧
    (∀ w : V, FastMsg.twoB (P := P) b v ≠ .decide w) ∧
    (∀ b' w, FastMsg.twoB (P := P) b v ≠ .twoA b' w) :=
  ⟨fun _ h => (by cases h), fun _ h => (by cases h),
    fun _ h => (by cases h), fun _ _ h => (by cases h)⟩

private theorem not_basic_oneB {P V : Type*} (b vb : ℕ) (vo : Option V) (pr : Option P)
    (do_ : Option V) :
    (∀ w : V, FastMsg.oneB b vb vo pr do_ ≠ .propose w) ∧
    (∀ w : V, FastMsg.oneB b vb vo pr do_ ≠ .wakeup w) ∧
    (∀ w : V, FastMsg.oneB b vb vo pr do_ ≠ .decide w) ∧
    (∀ b' w, FastMsg.oneB b vb vo pr do_ ≠ .twoA b' w) :=
  ⟨fun _ h => (by cases h), fun _ h => (by cases h),
    fun _ h => (by cases h), fun _ _ h => (by cases h)⟩

private theorem stateInv_mk_common {P V : Type*} [Fintype P] [DecidableEq P] [LinearOrder V]
    {isObj : Bool} {ord : P ≃ Fin (Fintype.card P)} {f e : ℕ}
    {u u' : ProtoState P V} (hinv : StateInv isObj ord f e u)
    {p : P} {t : ℕ} {out : StepOut P (FastLocalState P V) (FastMsg P V) V}
    {dst : P} {body : FastMsg P V}
    (hu' : u' = applyProtoOut u p t out none)
    (hout : out.outgoing = [(dst, body)])
    (hinit : out.nextState.initial = (u.proc p).initial)
    (hk : out.nextState.knownVal = (u.proc p).knownVal)
    (hdec : out.nextState.decided = (u.proc p).decided)
    (hdec_out : out.decideVal = none)
    (hs2a : out.nextState.sent2A = (u.proc p).sent2A)
    (h2bs : out.nextState.twoBs = (u.proc p).twoBs)
    (h1bs : out.nextState.oneBs = (u.proc p).oneBs)
    (hnot_basic : (∀ w, body ≠ .propose w) ∧ (∀ w, body ≠ .wakeup w) ∧
      (∀ w, body ≠ .decide w) ∧ (∀ b w, body ≠ .twoA b w))
    (hvbal : ∀ q, (u'.proc q).vbal ≤ (u'.proc q).bal)
    (hvalp : ∀ q w, (u'.proc q).val = some w → IsProposed u' w)
    (h2b0 : ∀ q w r, SentTwoB u' q 0 w r →
      SentPropose u' r w ∧ (u'.proc q).val.isSome = true ∧
      ((u'.proc q).vbal = 0 → (u'.proc q).decided = none →
        (u'.proc q).val = some w ∧ (u'.proc q).proposer = some r) ∧
      (∀ v0, (u'.proc q).initial = some v0 → if isObj = true then w = v0 else v0 ≤ w))
    (h2bpos : ∀ q b v coord, 0 < b → SentTwoB u' q b v coord →
      SentTwoA u' b v ∧ b ≤ (u'.proc q).vbal)
    (hvpos : ∀ q, (u'.proc q).decided = none → 0 < (u'.proc q).vbal →
      ∃ v, (u'.proc q).val = some v ∧ SentTwoA u' (u'.proc q).vbal v)
    (hvzero : ∀ q v, (u'.proc q).decided = none → (u'.proc q).vbal = 0 →
      (u'.proc q).val = some v →
      ∃ pr, (u'.proc q).proposer = some pr ∧ SentTwoB u' q 0 v pr)
    (hfc : ∀ q v, FastChosen u' q v →
      Fintype.card P - e ≤ (FastVoteSet u' q v).card ∧
      (u'.proc q).initial = some v ∧ (u'.proc q).val.isSome = true ∧
      (u'.proc q).decided = some v ∧ (∀ w p', SentTwoB u' q 0 w p' → w = v))
    (h1b : ∀ q b r, SentOneB u' q b r →
      0 < b ∧ b ≤ (u'.proc q).bal ∧ r.vbal < b ∧
      (∀ w, r.decided = some w → IsProposed u' w) ∧
      (∀ w, r.val = some w → IsProposed u' w) ∧
      (r.decided = none → 0 < r.vbal → ∃ v, r.val = some v ∧ SentTwoA u' r.vbal v) ∧
      (r.decided = none → r.vbal = 0 → ∀ v, r.val = some v →
        ∃ pr, r.proposer = some pr ∧ SentTwoB u' q 0 v pr) ∧
      (∀ v p', SentTwoB u' q 0 v p' →
        r.decided.isSome = true ∨ 0 < r.vbal ∨
          (r.vbal = 0 ∧ r.val = some v ∧ r.proposer = some p')) ∧
      (∀ v, FastChosen u' q v → r.decided = some v) ∧
      (∀ b₀ v coord, 0 < b₀ → b₀ < b → SentTwoB u' q b₀ v coord → b₀ ≤ r.vbal)) :
    StateInv isObj ord f e u' := by
  subst hu'
  have hno_prop : ∀ pkt ∈ (applyProtoOut u p t out none).sent,
      ∀ w, pkt.pkt.body = .propose w → pkt ∈ u.sent := fun _ hm w hb =>
    applyProtoOut_sent_of_ne_singleton hout hm (by rw [hb]; exact (hnot_basic.1 w).symm)
  have hno_wake : ∀ pkt ∈ (applyProtoOut u p t out none).sent,
      ∀ w, pkt.pkt.body = .wakeup w → pkt ∈ u.sent := fun _ hm w hb =>
    applyProtoOut_sent_of_ne_singleton hout hm (by rw [hb]; exact (hnot_basic.2.1 w).symm)
  have hno_dec : ∀ pkt ∈ (applyProtoOut u p t out none).sent,
      ∀ w, pkt.pkt.body = .decide w → pkt ∈ u.sent := fun _ hm w hb =>
    applyProtoOut_sent_of_ne_singleton hout hm (by rw [hb]; exact (hnot_basic.2.2.1 w).symm)
  have hno_2a : ∀ pkt ∈ (applyProtoOut u p t out none).sent,
      ∀ b w, pkt.pkt.body = .twoA b w → pkt ∈ u.sent := fun _ hm b w hb =>
    applyProtoOut_sent_of_ne_singleton hout hm (by rw [hb]; exact (hnot_basic.2.2.2 b w).symm)
  exact
    { vbal_le_bal := hvbal
      initial_eq_proposed := applyProtoOut_initial_eq_proposed hinv hinit
      knownVal_proposed := applyProtoOut_knownVal_proposed hinv hk
      val_proposed := hvalp
      decided_proposed := applyProtoOut_decided_proposed hinv hdec
      decisions_sound := applyProtoOut_decisions_sound_none hinv hdec_out hdec
      propose_sound := applyProtoOut_propose_sound hinv hinit hno_prop
      wakeup_proposed := fun pkt hm w hb => hinv.wakeup_proposed pkt (hno_wake pkt hm w hb) w hb
      decide_proposed := fun w ⟨pkt, hm, hb⟩ =>
        hinv.decide_proposed w ⟨pkt, hno_dec pkt hm w hb, hb⟩
      twoA_sound := applyProtoOut_twoA_sound hinv hs2a hno_2a
      twoA_unique := fun b v₁ v₂ ⟨p1, h1, hb1⟩ ⟨p2, h2, hb2⟩ =>
        hinv.twoA_unique b v₁ v₂ ⟨p1, hno_2a p1 h1 b v₁ hb1, hb1⟩
          ⟨p2, hno_2a p2 h2 b v₂ hb2, hb2⟩
      twoBs_sound := applyProtoOut_twoBs_sound hinv h2bs
      oneBs_sound := applyProtoOut_oneBs_sound hinv h1bs
      twoB0_sound := h2b0
      twoB_pos_sound := h2bpos
      vbal_pos_sound := hvpos
      vbal_zero_sound := hvzero
      fastChosen_sound := hfc
      oneB_sound := h1b }

/-- `StateInv` is preserved by receiving `.propose v`. -/
theorem stateInv_step_recv_propose {P V : Type*} [Fintype P] [DecidableEq P] [LinearOrder V]
    {isObj : Bool} {ord : P ≃ Fin (Fintype.card P)} {Δ f e : ℕ}
    {u : ProtoState P V} (hinv : StateInv isObj ord f e u)
    {p : P} {t : ℕ} {src : P} (v : V)
    (hva : ValidAct isObj u (.recv p t src (.propose v))) :
    StateInv isObj ord f e (stepProto isObj ord Δ f e u (.recv p t src (.propose v))) := by
  obtain ⟨pkt_in, hpkt_mem, hpkt_src, hpkt_dest, hpkt_body⟩ := hva
  rw [stepProto_recv]; dsimp only []; rw [fastOnRecv_propose]; dsimp only []
  set st := u.proc p
  have hnoop : StateInv isObj ord f e
      (applyProtoOut u p t { nextState := st, outgoing := [], decideVal := none } none) := by
    rw [applyProtoOut_noop]; exact hinv
  change StateInv isObj ord f e
    (applyProtoOut u p t
      (if st.bal = 0 ∧ st.val.isNone = true ∧
          (match st.initial with
          | none => true
          | some v0 => if isObj = true then decide (v = v0) else decide (v0 ≤ v)) = true then
        { nextState := { st with val := some v, proposer := some src }
          outgoing := [(src, .twoB 0 v)], decideVal := none }
      else { nextState := st, outgoing := [], decideVal := none }) none)
  by_cases hcond : st.bal = 0 ∧ st.val.isNone = true ∧
      (match st.initial with
      | none => true
      | some v0 => if isObj = true then decide (v = v0) else decide (v0 ≤ v)) = true
  · rw [ite_eq_left_iff.mpr (fun hn => False.elim (hn hcond))]
    have hval_none : st.val = none := Option.isNone_iff_eq_none.mp hcond.2.1
    have hsp : SentPropose u src v := ⟨pkt_in, hpkt_mem, hpkt_src, hpkt_body⟩
    have hv_prop : IsProposed u v :=
      ⟨src, hinv.initial_eq_proposed src v (hinv.propose_sound src v hsp)⟩
    have hvbal0 : st.vbal = 0 := by have := hinv.vbal_le_bal p; dsimp only [st] at *; omega
    set u' := applyProtoOut u p t
      { nextState := { st with val := some v, proposer := some src }
        outgoing := [(src, .twoB 0 v)], decideVal := none } none
    have hsent_old : ∀ pkt ∈ u.sent, pkt ∈ u'.sent := fun _ hm => List.mem_append_left _ hm
    have hno_other : ∀ pkt ∈ u'.sent, pkt.pkt.body ≠ .twoB 0 v → pkt ∈ u.sent :=
      fun _ hm hne => applyProtoOut_sent_of_ne_singleton rfl hm hne
    refine stateInv_mk_common (u' := u') hinv rfl rfl rfl rfl rfl rfl rfl rfl rfl
      (not_basic_twoB 0 v)
      (fun q => by
        by_cases hqp : q = p
        · subst hqp; simpa [u', st] using hinv.vbal_le_bal q
        · simpa [u', hqp] using hinv.vbal_le_bal q)
      (applyProtoOut_val_proposed hinv rfl hv_prop)
      (fun q w r ⟨pkt, hm, h1, h2, h3⟩ => by
        rcases List.mem_append.mp hm with hm_old | hm_new
        · have hs := hinv.twoB0_sound q w r ⟨pkt, hm_old, h1, h2, h3⟩
          by_cases hqp : q = p
          · subst hqp; have := hs.2.1; rw [hval_none] at this; cases this
          · exact ⟨by obtain ⟨p0, hm0, b1, b2⟩ := hs.1; exact ⟨p0, hsent_old p0 hm0, b1, b2⟩,
              by simp [u', hqp, hs.2.1],
              fun hv hd => by simp only [u', applyProtoOut_proc, hqp, ite_false] at hv hd ⊢
                              exact hs.2.2.1 hv hd,
              fun v0 hi => by simp only [u', applyProtoOut_proc, hqp, ite_false] at hi
                              exact hs.2.2.2 v0 hi⟩
        · obtain ⟨hsrc, _, ho⟩ := mem_mkTimedPackets_iff.mp hm_new
          simp only [List.mem_singleton, Prod.mk.injEq] at ho
          have hqp : q = p := h1.symm.trans hsrc
          have hr : r = src := h2.symm.trans ho.1
          have hw : w = v := by rw [h3] at ho; injection ho.2
          subst hqp; subst hr; subst hw
          refine ⟨⟨pkt_in, hsent_old pkt_in hpkt_mem, hpkt_src, hpkt_body⟩,
            by simp [u'], fun _ _ => by simp [u'], fun v0 hi => ?_⟩
          simp only [u', applyProtoOut_proc, ite_true] at hi
          have hok := hcond.2.2; simp only [hi] at hok
          cases isObj with
          | true => simp only [↓reduceIte, decide_eq_true_eq] at hok ⊢; exact hok
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq] at hok ⊢; exact hok)
      (fun q b w coord hb ⟨pkt, hm, a1, a2, a3⟩ => by
        have hs := hinv.twoB_pos_sound q b w coord hb
          ⟨pkt, hno_other pkt hm (by rw [a3]; intro h; injection h with h0; omega), a1, a2, a3⟩
        exact ⟨by obtain ⟨p0, hm0, h2a⟩ := hs.1; exact ⟨p0, hsent_old p0 hm0, h2a⟩,
          (by
            by_cases hqp : q = p
            · simpa [u', st, hqp] using hs.2
            · simpa [u', hqp] using hs.2)⟩)
      (fun q hd hv => by
        by_cases hqp : q = p
        · subst hqp; simp only [u', applyProtoOut_proc, ite_true] at hv; omega
        · simp only [u', applyProtoOut_proc, hqp, ite_false] at hd hv ⊢
          obtain ⟨w, hw, p0, hm0, h2a⟩ := hinv.vbal_pos_sound q hd hv
          exact ⟨w, hw, p0, hsent_old p0 hm0, h2a⟩)
      (fun q w hd hv hval' => by
        by_cases hqp : q = p
        · subst hqp; simp only [u', applyProtoOut_proc, ite_true, Option.some.injEq] at hval' ⊢
          subst hval'
          refine ⟨src, rfl, ?_⟩
          exact ⟨⟨⟨q, src, .twoB 0 v⟩, t⟩,
            List.mem_append_right _ (by simp [mkTimedPackets_cons]), rfl, rfl, rfl⟩
        · simp only [u', applyProtoOut_proc, hqp, ite_false] at hd hv hval' ⊢
          obtain ⟨pr, hpr, p0, hm0, a1, a2, a3⟩ := hinv.vbal_zero_sound q w hd hv hval'
          exact ⟨pr, hpr, p0, hsent_old p0 hm0, a1, a2, a3⟩)
      (fun q w h => by
        have hs := hinv.fastChosen_sound q w h
        by_cases hqp : q = p
        · subst hqp; have := hs.2.2.1; rw [hval_none] at this; cases this
        · refine ⟨hs.1.trans (Finset.card_le_card (fastVoteSet_mono hsent_old q w)),
            by simp [u', hqp, hs.2.1],
            by simp [u', hqp, hs.2.2.1],
            by simp [u', hqp, hs.2.2.2.1],
            fun w' p' ⟨p0, hm0, a1, a2, a3⟩ => ?_⟩
          rcases List.mem_append.mp hm0 with h1 | h2
          · exact hs.2.2.2.2 w' p' ⟨p0, h1, a1, a2, a3⟩
          · obtain ⟨hsrc, _, _⟩ := mem_mkTimedPackets_iff.mp h2
            exact False.elim (hqp (a1.symm.trans hsrc)))
      (fun q b r ⟨pkt, hm, a1, a2⟩ => by
        have hs := hinv.oneB_sound q b r
          ⟨pkt, hno_other pkt hm (by rw [a2]; intro h; cases h), a1, a2⟩
        refine ⟨hs.1, (by
          by_cases hqp : q = p
          · simpa [u', st, hqp] using hs.2.1
          · simpa [u', hqp] using hs.2.1),
          hs.2.2.1, hs.2.2.2.1, hs.2.2.2.2.1,
          fun hd hv => by
            obtain ⟨w, hw, p0, hm0, h2a⟩ := hs.2.2.2.2.2.1 hd hv
            exact ⟨w, hw, p0, hsent_old p0 hm0, h2a⟩,
          fun hd hv w hval' => by
            obtain ⟨pr, hpr, p0, hm0, b1, b2, b3⟩ := hs.2.2.2.2.2.2.1 hd hv w hval'
            exact ⟨pr, hpr, p0, hsent_old p0 hm0, b1, b2, b3⟩,
          fun w pr ⟨p0, hm0, b1, b2, b3⟩ => ?_,
          hs.2.2.2.2.2.2.2.2.1,
          fun b₀ w coord hb0 hlt ⟨p0, hm0, b1, b2, b3⟩ =>
            hs.2.2.2.2.2.2.2.2.2 b₀ w coord hb0 hlt
              ⟨p0, hno_other p0 hm0 (by rw [b3]; intro h; injection h with h0; omega),
                b1, b2, b3⟩⟩
        rcases List.mem_append.mp hm0 with h1 | h2
        · exact hs.2.2.2.2.2.2.2.1 w pr ⟨p0, h1, b1, b2, b3⟩
        · obtain ⟨hsrc, _, _⟩ := mem_mkTimedPackets_iff.mp h2
          have hqp : q = p := b1.symm.trans hsrc
          subst hqp; have := hs.1; have := hs.2.1; rw [hcond.1] at this; omega)
  · rw [ite_eq_right_iff.mpr (fun hc => False.elim (hcond hc))]; exact hnoop

/-- `StateInv` is preserved by receiving `.decide v`. -/
theorem stateInv_step_recv_decide {P V : Type*} [Fintype P] [DecidableEq P] [LinearOrder V]
    {isObj : Bool} {ord : P ≃ Fin (Fintype.card P)} {Δ f e : ℕ}
    {u : ProtoState P V} (hinv : StateInv isObj ord f e u)
    {p : P} {t : ℕ} {src : P} (v : V)
    (hva : ValidAct isObj u (.recv p t src (.decide v))) :
    StateInv isObj ord f e (stepProto isObj ord Δ f e u (.recv p t src (.decide v))) := by
  obtain ⟨pkt_in, hpkt_mem, hpkt_src, hpkt_dest, hpkt_body⟩ := hva
  rw [stepProto_recv]; dsimp only []; rw [fastOnRecv_decide]
  set st := u.proc p
  have hnoop : StateInv isObj ord f e
      (applyProtoOut u p t { nextState := st, outgoing := [], decideVal := none } none) := by
    rw [applyProtoOut_noop]; exact hinv
  have hv_prop : IsProposed u v := hinv.decide_proposed v ⟨pkt_in, hpkt_mem, hpkt_body⟩
  by_cases hdec : st.decided.isNone = true
  · simp only [hdec, ↓reduceIte]
    have hdec_none : st.decided = none := Option.isNone_iff_eq_none.mp hdec
    set u' := applyProtoOut u p t
      { nextState := { st with val := some v, decided := some v }
        outgoing := broadcastOthers ord p (.decide v), decideVal := some v } none
    have hsent_old : ∀ pkt ∈ u.sent, pkt ∈ u'.sent := fun _ hm => List.mem_append_left _ hm
    have hno_other : ∀ pkt ∈ u'.sent, pkt.pkt.body ≠ .decide v → pkt ∈ u.sent := by
      intro pkt hm hne
      rcases List.mem_append.mp hm with h1 | h2
      · exact h1
      · obtain ⟨_, _, ho⟩ := mem_mkTimedPackets_iff.mp h2
        exact False.elim (hne ((mem_broadcastOthers_iff ord p _ _).mp ho).2)
    refine {
      vbal_le_bal := fun q => (by
        by_cases hqp : q = p
        · subst hqp; simpa [u', st] using hinv.vbal_le_bal q
        · simpa [u', hqp] using hinv.vbal_le_bal q)
      initial_eq_proposed := applyProtoOut_initial_eq_proposed hinv rfl
      knownVal_proposed := applyProtoOut_knownVal_proposed hinv rfl
      val_proposed := applyProtoOut_val_proposed hinv rfl hv_prop
      decided_proposed := fun q w h => by
        by_cases hqp : q = p
        · subst hqp; simp only [u', applyProtoOut_proc, ite_true, Option.some.injEq] at h
          exact h ▸ hv_prop
        · simp only [u', applyProtoOut_proc, hqp, ite_false] at h; exact hinv.decided_proposed q w h
      decisions_sound := fun q w h => by
        rcases List.mem_append.mp h with h1 | h2
        · have hs := hinv.decisions_sound q w h1
          refine ⟨hs.1, ?_⟩
          by_cases hqp : q = p
          · subst hqp; rw [hdec_none] at hs; cases hs.2
          · simp [u', hqp, hs.2]
        · simp only [List.mem_singleton, Prod.mk.injEq] at h2
          obtain ⟨rfl, rfl⟩ := h2; exact ⟨hv_prop, by simp [u']⟩
      propose_sound := fun q w ⟨pkt, hm, a1, a2⟩ => by
        have hp := hinv.propose_sound q w
          ⟨pkt, hno_other pkt hm (by rw [a2]; intro h; cases h), a1, a2⟩
        by_cases hqp : q = p
        · simpa [u', st, hqp] using hp
        · simp [u', hqp, hp]
      wakeup_proposed := fun pkt hm w hb =>
        hinv.wakeup_proposed pkt (hno_other pkt hm (by rw [hb]; intro h; cases h)) w hb
      decide_proposed := fun w ⟨pkt, hm, hb⟩ => by
        rcases List.mem_append.mp hm with h1 | h2
        · exact hinv.decide_proposed w ⟨pkt, h1, hb⟩
        · obtain ⟨_, _, ho⟩ := mem_mkTimedPackets_iff.mp h2
          have := (mem_broadcastOthers_iff ord p _ _).mp ho
          rw [hb] at this; injection this.2 with hw; exact hw ▸ hv_prop
      twoA_sound := fun pkt hm b w hb => by
        have hs := hinv.twoA_sound pkt (hno_other pkt hm (by rw [hb]; intro h; cases h)) b w hb
        exact ⟨hs.1, hs.2.1,
          by by_cases hqp : pkt.pkt.src = p <;> simpa [u', st, hqp] using hs.2.2.1,
          hs.2.2.2⟩
      twoA_unique := fun b v₁ v₂ ⟨p1, h1, hb1⟩ ⟨p2, h2, hb2⟩ =>
        hinv.twoA_unique b v₁ v₂
          ⟨p1, hno_other p1 h1 (by rw [hb1]; intro h; cases h), hb1⟩
          ⟨p2, hno_other p2 h2 (by rw [hb2]; intro h; cases h), hb2⟩
      twoBs_sound := fun q b w r h => by
        have h' : (u.proc q).twoBs b w r = true := by
          by_cases hqp : q = p
          · subst hqp; simpa [u', st] using h
          · simpa [u', hqp] using h
        obtain ⟨pkt, hm, a1, a2, a3⟩ := hinv.twoBs_sound q b w r h'
        exact ⟨pkt, hsent_old pkt hm, a1, a2, a3⟩
      oneBs_sound := fun q b r ent h => by
        have h' : (u.proc q).oneBs b r = some ent := by
          by_cases hqp : q = p
          · subst hqp; simpa [u', st] using h
          · simpa [u', hqp] using h
        obtain ⟨pkt, hm, a1, a2⟩ := hinv.oneBs_sound q b r ent h'
        exact ⟨pkt, hsent_old pkt hm, a1, a2⟩
      twoB0_sound := fun q w r ⟨pkt, hm, a1, a2, a3⟩ => by
        have hs := hinv.twoB0_sound q w r
          ⟨pkt, hno_other pkt hm (by rw [a3]; intro h; cases h), a1, a2, a3⟩
        exact ⟨by obtain ⟨p0, hm0, b1, b2⟩ := hs.1; exact ⟨p0, hsent_old p0 hm0, b1, b2⟩,
          by
            by_cases hqp : q = p
            · rw [hqp]; simp [u']
            · simp [u', hqp, hs.2.1],
          fun hv hd => by
            by_cases hqp : q = p
            · subst hqp; simp [u'] at hd
            · simp only [u', applyProtoOut_proc, hqp, ite_false] at hv hd ⊢; exact hs.2.2.1 hv hd,
          fun v0 hi => by
            by_cases hqp : q = p
            · rw [hqp] at hs; simp only [u', applyProtoOut_proc, st, hqp, ite_true] at hi
              exact hs.2.2.2 v0 hi
            · simp only [u', applyProtoOut_proc, hqp, ite_false] at hi
              exact hs.2.2.2 v0 hi⟩
      twoB_pos_sound := fun q b w coord hb ⟨pkt, hm, a1, a2, a3⟩ => by
        have hs := hinv.twoB_pos_sound q b w coord hb
          ⟨pkt, hno_other pkt hm (by rw [a3]; intro h; cases h), a1, a2, a3⟩
        exact ⟨by obtain ⟨p0, hm0, h2a⟩ := hs.1; exact ⟨p0, hsent_old p0 hm0, h2a⟩,
          (by
            by_cases hqp : q = p
            · simpa [u', st, hqp] using hs.2
            · simpa [u', hqp] using hs.2)⟩
      vbal_pos_sound := fun q hd hv => by
        by_cases hqp : q = p
        · subst hqp; simp [u'] at hd
        · simp only [u', applyProtoOut_proc, hqp, ite_false] at hd hv ⊢
          obtain ⟨w, hw, p0, hm0, h2a⟩ := hinv.vbal_pos_sound q hd hv
          exact ⟨w, hw, p0, hsent_old p0 hm0, h2a⟩
      vbal_zero_sound := fun q w hd hv hval' => by
        by_cases hqp : q = p
        · subst hqp; simp [u'] at hd
        · simp only [u', applyProtoOut_proc, hqp, ite_false] at hd hv hval' ⊢
          obtain ⟨pr, hpr, p0, hm0, a1, a2, a3⟩ := hinv.vbal_zero_sound q w hd hv hval'
          exact ⟨pr, hpr, p0, hsent_old p0 hm0, a1, a2, a3⟩
      fastChosen_sound := fun q w h => by
        have hs := hinv.fastChosen_sound q w h
        by_cases hqp : q = p
        · subst hqp; have := hs.2.2.2.1; rw [hdec_none] at this; cases this
        · exact ⟨hs.1.trans (Finset.card_le_card (fastVoteSet_mono hsent_old q w)),
            by simp [u', hqp, hs.2.1],
            by simp [u', hqp, hs.2.2.1],
            by simp [u', hqp, hs.2.2.2.1],
            fun w' p' ⟨p0, hm0, a1, a2, a3⟩ => hs.2.2.2.2 w' p'
              ⟨p0, hno_other p0 hm0 (by rw [a3]; intro h; cases h), a1, a2, a3⟩⟩
      oneB_sound := fun q b r ⟨pkt, hm, a1, a2⟩ => by
        have hs := hinv.oneB_sound q b r
          ⟨pkt, hno_other pkt hm (by rw [a2]; intro h; cases h), a1, a2⟩
        exact ⟨hs.1, (by
          by_cases hqp : q = p
          · simpa [u', st, hqp] using hs.2.1
          · simpa [u', hqp] using hs.2.1),
          hs.2.2.1, hs.2.2.2.1, hs.2.2.2.2.1,
          fun hd hv => by
            obtain ⟨w, hw, p0, hm0, h2a⟩ := hs.2.2.2.2.2.1 hd hv
            exact ⟨w, hw, p0, hsent_old p0 hm0, h2a⟩,
          fun hd hv w hval' => by
            obtain ⟨pr, hpr, p0, hm0, b1, b2, b3⟩ := hs.2.2.2.2.2.2.1 hd hv w hval'
            exact ⟨pr, hpr, p0, hsent_old p0 hm0, b1, b2, b3⟩,
          fun w pr ⟨p0, hm0, b1, b2, b3⟩ => hs.2.2.2.2.2.2.2.1 w pr
            ⟨p0, hno_other p0 hm0 (by rw [b3]; intro h; cases h), b1, b2, b3⟩,
          hs.2.2.2.2.2.2.2.2.1,
          fun b₀ w coord hb0 hlt ⟨p0, hm0, b1, b2, b3⟩ =>
            hs.2.2.2.2.2.2.2.2.2 b₀ w coord hb0 hlt
              ⟨p0, hno_other p0 hm0 (by rw [b3]; intro h; cases h), b1, b2, b3⟩⟩ }
  · simp only [hdec]; exact hnoop

/-- `StateInv` is preserved by receiving `.oneA b`. -/
theorem stateInv_step_recv_oneA {P V : Type*} [Fintype P] [DecidableEq P] [LinearOrder V]
    {isObj : Bool} {ord : P ≃ Fin (Fintype.card P)} {Δ f e : ℕ}
    {u : ProtoState P V} (hinv : StateInv isObj ord f e u)
    {p : P} {t : ℕ} {src : P} (b : ℕ)
    (hva : ValidAct isObj u (.recv p t src (.oneA b))) :
    StateInv isObj ord f e (stepProto isObj ord Δ f e u (.recv p t src (.oneA b))) := by
  obtain ⟨pkt_in, hpkt_mem, hpkt_src, hpkt_dest, hpkt_body⟩ := hva
  rw [stepProto_recv]; dsimp only []; rw [fastOnRecv_oneA]
  set st := u.proc p
  have hnoop : StateInv isObj ord f e
      (applyProtoOut u p t { nextState := st, outgoing := [], decideVal := none } none) := by
    rw [applyProtoOut_noop]; exact hinv
  by_cases hlt : st.bal < b
  · simp only [hlt, ↓reduceIte]
    have hb_pos : 0 < b := Nat.lt_of_le_of_lt (Nat.zero_le st.bal) hlt
    have hvbal_lt : st.vbal < b := Nat.lt_of_le_of_lt (hinv.vbal_le_bal p) hlt
    set u' := applyProtoOut u p t
      { nextState := { st with bal := b }
        outgoing := [(src, .oneB b st.vbal st.val st.proposer st.decided)], decideVal := none }
      none
    have hsent_old : ∀ pkt ∈ u.sent, pkt ∈ u'.sent := fun _ hm => List.mem_append_left _ hm
    have hno_other : ∀ pkt ∈ u'.sent,
        pkt.pkt.body ≠ .oneB b st.vbal st.val st.proposer st.decided → pkt ∈ u.sent :=
      fun _ hm hne => applyProtoOut_sent_of_ne_singleton rfl hm hne
    refine stateInv_mk_common (u' := u') hinv rfl rfl rfl rfl rfl rfl rfl rfl rfl
      (not_basic_oneB b st.vbal st.val st.proposer st.decided)
      (fun q => by
        by_cases hqp : q = p
        · subst hqp; simp only [u', applyProtoOut_proc, ite_true]; omega
        · simp only [u', applyProtoOut_proc, hqp, ite_false]; exact hinv.vbal_le_bal q)
      (fun q w h =>
        hinv.val_proposed q w (by rwa [applyProtoOut_field_lift (f := (·.val)) rfl] at h))
      (fun q w r ⟨pkt, hm, a1, a2, a3⟩ => by
        have hs := hinv.twoB0_sound q w r
          ⟨pkt, hno_other pkt hm (by rw [a3]; intro h; cases h), a1, a2, a3⟩
        exact ⟨by obtain ⟨p0, hm0, b1, b2⟩ := hs.1; exact ⟨p0, hsent_old p0 hm0, b1, b2⟩,
          by
            by_cases hqp : q = p
            · simpa [u', st, hqp] using hs.2.1
            · simp [u', hqp, hs.2.1],
          fun hv hd => by
            by_cases hqp : q = p
            · rw [hqp] at hs; simp only [u', applyProtoOut_proc, st, hqp, ite_true] at hv hd ⊢
              exact hs.2.2.1 hv hd
            · simp only [u', applyProtoOut_proc, hqp, ite_false] at hv hd ⊢
              exact hs.2.2.1 hv hd,
          fun v0 hi => by
            by_cases hqp : q = p
            · rw [hqp] at hs; simp only [u', applyProtoOut_proc, st, hqp, ite_true] at hi
              exact hs.2.2.2 v0 hi
            · simp only [u', applyProtoOut_proc, hqp, ite_false] at hi
              exact hs.2.2.2 v0 hi⟩)
      (fun q b' w coord hb ⟨pkt, hm, a1, a2, a3⟩ => by
        have hs := hinv.twoB_pos_sound q b' w coord hb
          ⟨pkt, hno_other pkt hm (by rw [a3]; intro h; cases h), a1, a2, a3⟩
        exact ⟨by obtain ⟨p0, hm0, h2a⟩ := hs.1; exact ⟨p0, hsent_old p0 hm0, h2a⟩,
          (by
            by_cases hqp : q = p
            · simpa [u', st, hqp] using hs.2
            · simpa [u', hqp] using hs.2)⟩)
      (fun q hd hv => by
        by_cases hqp : q = p
        · subst hqp; simp only [u', applyProtoOut_proc, st, ite_true] at hd hv ⊢
          obtain ⟨w, hw, p0, hm0, h2a⟩ := hinv.vbal_pos_sound q hd hv
          exact ⟨w, hw, p0, hsent_old p0 hm0, h2a⟩
        · simp only [u', applyProtoOut_proc, hqp, ite_false] at hd hv ⊢
          obtain ⟨w, hw, p0, hm0, h2a⟩ := hinv.vbal_pos_sound q hd hv
          exact ⟨w, hw, p0, hsent_old p0 hm0, h2a⟩)
      (fun q w hd hv hval' => by
        by_cases hqp : q = p
        · subst hqp; simp only [u', applyProtoOut_proc, st, ite_true] at hd hv hval' ⊢
          obtain ⟨pr, hpr, p0, hm0, a1, a2, a3⟩ := hinv.vbal_zero_sound q w hd hv hval'
          exact ⟨pr, hpr, p0, hsent_old p0 hm0, a1, a2, a3⟩
        · simp only [u', applyProtoOut_proc, hqp, ite_false] at hd hv hval' ⊢
          obtain ⟨pr, hpr, p0, hm0, a1, a2, a3⟩ := hinv.vbal_zero_sound q w hd hv hval'
          exact ⟨pr, hpr, p0, hsent_old p0 hm0, a1, a2, a3⟩)
      (fun q w h => by
        have hs := hinv.fastChosen_sound q w h
        exact ⟨hs.1.trans (Finset.card_le_card (fastVoteSet_mono hsent_old q w)),
          by
            by_cases hqp : q = p
            · simpa [u', st, hqp] using hs.2.1
            · simp [u', hqp, hs.2.1],
          by
            by_cases hqp : q = p
            · simpa [u', st, hqp] using hs.2.2.1
            · simp [u', hqp, hs.2.2.1],
          by
            by_cases hqp : q = p
            · simpa [u', st, hqp] using hs.2.2.2.1
            · simp [u', hqp, hs.2.2.2.1],
          fun w' p' ⟨p0, hm0, a1, a2, a3⟩ => hs.2.2.2.2 w' p'
            ⟨p0, hno_other p0 hm0 (by rw [a3]; intro h; cases h), a1, a2, a3⟩⟩)
      (fun q b' r ⟨pkt, hm, a1, a2⟩ => by
        rcases List.mem_append.mp hm with hm_old | hm_new
        · have hs := hinv.oneB_sound q b' r ⟨pkt, hm_old, a1, a2⟩
          refine ⟨hs.1, ?_, hs.2.2.1, hs.2.2.2.1, hs.2.2.2.2.1,
            fun hd hv => by
              obtain ⟨w, hw, p0, hm0, h2a⟩ := hs.2.2.2.2.2.1 hd hv
              exact ⟨w, hw, p0, hsent_old p0 hm0, h2a⟩,
            fun hd hv w hval' => by
              obtain ⟨pr, hpr, p0, hm0, c1, c2, c3⟩ := hs.2.2.2.2.2.2.1 hd hv w hval'
              exact ⟨pr, hpr, p0, hsent_old p0 hm0, c1, c2, c3⟩,
            fun w pr ⟨p0, hm0, c1, c2, c3⟩ => hs.2.2.2.2.2.2.2.1 w pr
              ⟨p0, hno_other p0 hm0 (by rw [c3]; intro h; cases h), c1, c2, c3⟩,
            hs.2.2.2.2.2.2.2.2.1,
            fun b₀ w coord hb0 hlt' ⟨p0, hm0, c1, c2, c3⟩ =>
              hs.2.2.2.2.2.2.2.2.2 b₀ w coord hb0 hlt'
                ⟨p0, hno_other p0 hm0 (by rw [c3]; intro h; cases h), c1, c2, c3⟩⟩
          by_cases hqp : q = p
          · subst hqp; simp only [u', applyProtoOut_proc, ite_true]
            have := hs.2.1; dsimp only [st] at *; omega
          · simp only [u', applyProtoOut_proc, hqp, ite_false]; exact hs.2.1
        · obtain ⟨hsrc, _, ho⟩ := mem_mkTimedPackets_iff.mp hm_new
          simp only [List.mem_singleton, Prod.mk.injEq] at ho
          have hqp : q = p := a1.symm.trans hsrc
          rw [a2] at ho; injection ho.2 with hb_eq hv_eq hval_eq hpr_eq hdec_eq
          subst hqp; subst hb_eq
          cases r with
          | mk rv rval rpr rdec =>
            simp only at hv_eq hval_eq hpr_eq hdec_eq
            subst hv_eq; subst hval_eq; subst hpr_eq; subst hdec_eq
            refine ⟨hb_pos, by simp [u'], hvbal_lt,
              fun w hw => hinv.decided_proposed q w hw,
              fun w hw => hinv.val_proposed q w hw,
              fun hd hv => by
                obtain ⟨w, hw, p0, hm0, h2a⟩ := hinv.vbal_pos_sound q hd hv
                exact ⟨w, hw, p0, hsent_old p0 hm0, h2a⟩,
              fun hd hv w hval' => by
                obtain ⟨pr, hpr, p0, hm0, c1, c2, c3⟩ := hinv.vbal_zero_sound q w hd hv hval'
                exact ⟨pr, hpr, p0, hsent_old p0 hm0, c1, c2, c3⟩,
              fun w pr ⟨p0, hm0, c1, c2, c3⟩ => ?_,
              fun w hfc => (hinv.fastChosen_sound q w hfc).2.2.2.1,
              fun b₀ w coord hb0 _ ⟨p0, hm0, c1, c2, c3⟩ =>
                (hinv.twoB_pos_sound q b₀ w coord hb0
                  ⟨p0, hno_other p0 hm0 (by rw [c3]; intro h; cases h), c1, c2, c3⟩).2⟩
            have hs2 := hinv.twoB0_sound q w pr
              ⟨p0, hno_other p0 hm0 (by rw [c3]; intro h; cases h), c1, c2, c3⟩
            cases hd : st.decided with
            | some _ => exact Or.inl (by simp)
            | none =>
              by_cases hv : 0 < st.vbal
              · exact Or.inr (Or.inl hv)
              · have hv0 : st.vbal = 0 := by omega
                obtain ⟨h1, h2⟩ := hs2.2.2.1 hv0 hd
                exact Or.inr (Or.inr ⟨hv0, h1, h2⟩))
  · simp only [hlt, ↓reduceIte]; exact hnoop

/-- `StateInv` is preserved by receiving `.twoA b v`. -/
theorem stateInv_step_recv_twoA {P V : Type*} [Fintype P] [DecidableEq P] [LinearOrder V]
    {isObj : Bool} {ord : P ≃ Fin (Fintype.card P)} {Δ f e : ℕ}
    {u : ProtoState P V} (hinv : StateInv isObj ord f e u)
    {p : P} {t : ℕ} {src : P} (b : ℕ) (v : V)
    (hva : ValidAct isObj u (.recv p t src (.twoA b v))) :
    StateInv isObj ord f e (stepProto isObj ord Δ f e u (.recv p t src (.twoA b v))) := by
  obtain ⟨pkt_in, hpkt_mem, hpkt_src, hpkt_dest, hpkt_body⟩ := hva
  rw [stepProto_recv]; dsimp only []; rw [fastOnRecv_twoA]
  set st := u.proc p
  have hnoop : StateInv isObj ord f e
      (applyProtoOut u p t { nextState := st, outgoing := [], decideVal := none } none) := by
    rw [applyProtoOut_noop]; exact hinv
  have h2a_in := hinv.twoA_sound pkt_in hpkt_mem b v hpkt_body
  by_cases hcond : st.bal ≤ b ∧ 0 < b
  · simp only [hcond, and_self, ↓reduceIte]
    set u' := applyProtoOut u p t
      { nextState := { st with val := some v, bal := b, vbal := b }
        outgoing := [(src, .twoB b v)], decideVal := none } none
    have hsent_old : ∀ pkt ∈ u.sent, pkt ∈ u'.sent := fun _ hm => List.mem_append_left _ hm
    have hno_other : ∀ pkt ∈ u'.sent, pkt.pkt.body ≠ .twoB b v → pkt ∈ u.sent :=
      fun _ hm hne => applyProtoOut_sent_of_ne_singleton rfl hm hne
    refine stateInv_mk_common (u' := u') hinv rfl rfl rfl rfl rfl rfl rfl rfl rfl
      (not_basic_twoB b v)
      (fun q => by
        by_cases hqp : q = p
        · subst hqp; simp [u']
        · simp [u', hqp, hinv.vbal_le_bal])
      (applyProtoOut_val_proposed hinv rfl h2a_in.2.2.2)
      (fun q w r ⟨pkt, hm, a1, a2, a3⟩ => by
        have hs := hinv.twoB0_sound q w r
          ⟨pkt, hno_other pkt hm (by rw [a3]; intro h; injection h with h0; omega), a1, a2, a3⟩
        refine ⟨by obtain ⟨p0, hm0, b1, b2⟩ := hs.1; exact ⟨p0, hsent_old p0 hm0, b1, b2⟩,
          by
            by_cases hqp : q = p
            · rw [hqp]; simp [u']
            · simp [u', hqp, hs.2.1],
          fun hv hd => by
            by_cases hqp : q = p
            · subst hqp; simp only [u', applyProtoOut_proc, ite_true] at hv; omega
            · simp only [u', applyProtoOut_proc, hqp, ite_false] at hv hd ⊢; exact hs.2.2.1 hv hd,
          fun v0 hi => by
            by_cases hqp : q = p
            · rw [hqp] at hs; simp only [u', applyProtoOut_proc, st, hqp, ite_true] at hi
              exact hs.2.2.2 v0 hi
            · simp only [u', applyProtoOut_proc, hqp, ite_false] at hi
              exact hs.2.2.2 v0 hi⟩)
      (fun q b' w coord hb ⟨pkt, hm, a1, a2, a3⟩ => by
        rcases List.mem_append.mp hm with hm_old | hm_new
        · have hs := hinv.twoB_pos_sound q b' w coord hb ⟨pkt, hm_old, a1, a2, a3⟩
          refine ⟨by obtain ⟨p0, hm0, h2a⟩ := hs.1; exact ⟨p0, hsent_old p0 hm0, h2a⟩, ?_⟩
          by_cases hqp : q = p
          · subst hqp; simp only [u', applyProtoOut_proc, ite_true]
            have := hinv.vbal_le_bal q; have := hs.2; dsimp only [st] at *; omega
          · simp only [u', applyProtoOut_proc, hqp, ite_false]; exact hs.2
        · obtain ⟨hsrc, _, ho⟩ := mem_mkTimedPackets_iff.mp hm_new
          simp only [List.mem_singleton, Prod.mk.injEq] at ho
          have hqp : q = p := a1.symm.trans hsrc
          rw [a3] at ho; injection ho.2 with hb_eq hw_eq
          subst hqp; subst hb_eq; subst hw_eq
          exact ⟨⟨pkt_in, hsent_old pkt_in hpkt_mem, hpkt_body⟩, by simp [u']⟩)
      (fun q hd hv => by
        by_cases hqp : q = p
        · subst hqp; simp only [u', applyProtoOut_proc, ite_true]
          exact ⟨v, rfl, pkt_in, hsent_old pkt_in hpkt_mem, hpkt_body⟩
        · simp only [u', applyProtoOut_proc, hqp, ite_false] at hd hv ⊢
          obtain ⟨w, hw, p0, hm0, h2a⟩ := hinv.vbal_pos_sound q hd hv
          exact ⟨w, hw, p0, hsent_old p0 hm0, h2a⟩)
      (fun q w hd hv hval' => by
        by_cases hqp : q = p
        · subst hqp; simp only [u', applyProtoOut_proc, ite_true] at hv; omega
        · simp only [u', applyProtoOut_proc, hqp, ite_false] at hd hv hval' ⊢
          obtain ⟨pr, hpr, p0, hm0, a1, a2, a3⟩ := hinv.vbal_zero_sound q w hd hv hval'
          exact ⟨pr, hpr, p0, hsent_old p0 hm0, a1, a2, a3⟩)
      (fun q w h => by
        have hs := hinv.fastChosen_sound q w h
        exact ⟨hs.1.trans (Finset.card_le_card (fastVoteSet_mono hsent_old q w)),
          by
            by_cases hqp : q = p
            · simpa [u', st, hqp] using hs.2.1
            · simp [u', hqp, hs.2.1],
          by
            by_cases hqp : q = p
            · simp [u', hqp]
            · simp [u', hqp, hs.2.2.1],
          by
            by_cases hqp : q = p
            · simpa [u', st, hqp] using hs.2.2.2.1
            · simp [u', hqp, hs.2.2.2.1],
          fun w' p' ⟨p0, hm0, a1, a2, a3⟩ => hs.2.2.2.2 w' p'
            ⟨p0, hno_other p0 hm0 (by rw [a3]; intro h; injection h with h0; omega), a1, a2, a3⟩⟩)
      (fun q b' r ⟨pkt, hm, a1, a2⟩ => by
        have hs := hinv.oneB_sound q b' r
          ⟨pkt, hno_other pkt hm (by rw [a2]; intro h; cases h), a1, a2⟩
        refine ⟨hs.1, ?_, hs.2.2.1, hs.2.2.2.1, hs.2.2.2.2.1,
          fun hd hv => by
            obtain ⟨w, hw, p0, hm0, h2a⟩ := hs.2.2.2.2.2.1 hd hv
            exact ⟨w, hw, p0, hsent_old p0 hm0, h2a⟩,
          fun hd hv w hval' => by
            obtain ⟨pr, hpr, p0, hm0, c1, c2, c3⟩ := hs.2.2.2.2.2.2.1 hd hv w hval'
            exact ⟨pr, hpr, p0, hsent_old p0 hm0, c1, c2, c3⟩,
          fun w pr ⟨p0, hm0, c1, c2, c3⟩ => hs.2.2.2.2.2.2.2.1 w pr
            ⟨p0, hno_other p0 hm0 (by rw [c3]; intro h; injection h with h0; omega), c1, c2, c3⟩,
          hs.2.2.2.2.2.2.2.2.1,
          fun b₀ w coord hb0 hlt' ⟨p0, hm0, c1, c2, c3⟩ => ?_⟩
        · by_cases hqp : q = p
          · subst hqp; simp only [u', applyProtoOut_proc, ite_true]
            have := hs.2.1; dsimp only [st] at *; omega
          · simp only [u', applyProtoOut_proc, hqp, ite_false]; exact hs.2.1
        · rcases List.mem_append.mp hm0 with h1 | h2
          · exact hs.2.2.2.2.2.2.2.2.2 b₀ w coord hb0 hlt' ⟨p0, h1, c1, c2, c3⟩
          · obtain ⟨hsrc, _, ho⟩ := mem_mkTimedPackets_iff.mp h2
            simp only [List.mem_singleton, Prod.mk.injEq] at ho
            have hqp : q = p := c1.symm.trans hsrc
            rw [c3] at ho; injection ho.2 with hb_eq _
            subst hqp; subst hb_eq; have := hs.2.1; dsimp only [st] at *; omega)
  · rw [ite_eq_right_iff.mpr (fun hc => False.elim (hcond hc))]; exact hnoop

end Papers.arxiv_2505_03627
