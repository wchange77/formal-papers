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

public import Papers.arxiv_2505_03627.ProtocolFastRecovery

/-!
# Slow-Path Lock (Lemma 4), Task Validity, and Task Agreement

Proves **Lemma 4** (`fastTask_slowPath_lock`, `fastObject_slowPath_lock`, `main.tex:772-813`) via
the unified minimum-chosen-ballot lock invariant (`proto_lock_agreement`), and derives Validity and
Agreement for `fastTaskProtocol`.

## Main results

* `proto_lock_agreement`: unified lock invariant and decision agreement across all valid traces.
* `fastTask_slowPath_lock`, `fastObject_slowPath_lock`: Lemma 4 for tasks and objects.
* `fastTask_validity`, `fastTask_agreement`: Validity and Agreement for `fastTaskProtocol`.
-/

public section

namespace Papers.arxiv_2505_03627

private def LockInv {P V : Type*} (bStar : ℕ) (vStar : V) (u : ProtoState P V) : Prop :=
  (∀ b' v', bStar ≤ b' → SentTwoA u b' v' → v' = vStar) ∧
  (∀ w, SentDecide u w → w = vStar) ∧
  (∀ q w, (q, w) ∈ u.decisions → w = vStar) ∧
  (∀ q w, (u.proc q).decided = some w → w = vStar) ∧
  (∀ q b' r, SentOneB u q b' r → ∀ w, r.decided = some w → w = vStar)

/-- Single-step preservation of `LockInv bStar vStar` along any prefix of a valid trace ending
at `uF` where `bStar` is the minimum ballot chosen in `uF` with unique chosen value `vStar`. -/
private theorem lockInv_step {P V : Type*} [Fintype P] [DecidableEq P] [LinearOrder V]
    {isObj : Bool} {ord : P ≃ Fin (Fintype.card P)} {Δ f e : ℕ}
    (hef_n : (if isObj then 2 * e + f - 1 else 2 * e + f) ≤ Fintype.card P)
    (hf : 2 * f + 1 ≤ Fintype.card P) (hef : e ≤ f)
    {u uF : ProtoState P V}
    (hinv : StateInv isObj ord f e u) (hinvF : StateInv isObj ord f e uF)
    {bStar : ℕ} {vStar : V}
    (hchosen : ChosenAt f uF bStar vStar)
    (hmin : ∀ b w, ChosenAt f uF b w → bStar ≤ b)
    (huniq : ∀ w, ChosenAt f uF bStar w → w = vStar)
    {a : ProtoAct P V} (hva : ValidAct isObj u a)
    (hsub_sent : ∀ pkt ∈ (stepProto isObj ord Δ f e u a).sent, pkt ∈ uF.sent)
    (hsub_fc : ∀ q w, FastChosen (stepProto isObj ord Δ f e u a) q w → FastChosen uF q w)
    (hlock : LockInv bStar vStar u) :
    LockInv bStar vStar (stepProto isObj ord Δ f e u a) := by
  set u' := stepProto isObj ord Δ f e u a
  have hsub_u_uF : ∀ pkt ∈ u.sent, pkt ∈ uF.sent :=
    fun pkt hm => hsub_sent pkt (stepProto_sent_mono isObj ord Δ f e u a pkt hm)
  -- Helper when no new `2A`, `Decide`, `decisions`, `decided`, or `1B` is created.
  have htriv_step :
      (∀ pkt ∈ u'.sent, pkt ∉ u.sent →
        (∀ b' v', pkt.pkt.body ≠ .twoA b' v') ∧ (∀ w, pkt.pkt.body ≠ .decide w) ∧
        (∀ b' vb vl pr dc, pkt.pkt.body ≠ .oneB b' vb vl pr dc)) →
      (∀ q w, (q, w) ∈ u'.decisions → (q, w) ∈ u.decisions) →
      (∀ q w, (u'.proc q).decided = some w → (u.proc q).decided = some w) →
      LockInv bStar vStar u' := by
    intro hnew hdecs hdec
    refine ⟨fun b' v' hle ⟨pkt, hm, hb⟩ => ?_, fun w ⟨pkt, hm, hb⟩ => ?_,
      fun q w h => hlock.2.2.1 q w (hdecs q w h),
      fun q w h => hlock.2.2.2.1 q w (hdec q w h),
      fun q b' r ⟨pkt, hm, hs, hb⟩ w hw => ?_⟩
    · by_cases ho : pkt ∈ u.sent
      · exact hlock.1 b' v' hle ⟨pkt, ho, hb⟩
      · exact False.elim ((hnew pkt hm ho).1 b' v' hb)
    · by_cases ho : pkt ∈ u.sent
      · exact hlock.2.1 w ⟨pkt, ho, hb⟩
      · exact False.elim ((hnew pkt hm ho).2.1 w hb)
    · by_cases ho : pkt ∈ u.sent
      · exact hlock.2.2.2.2 q b' r ⟨pkt, ho, hs, hb⟩ w hw
      · exact False.elim ((hnew pkt hm ho).2.2 b' r.vbal r.val r.proposer r.decided hb)
  -- Helper when a step only adds `Decide(v)`, `(p, v) ∈ decisions`, and `decided = some v`.
  -- with `v = vStar`, and adds no `2A` or `1B`.
  have hdecide_step : ∀ (p : P) (v : V), v = vStar →
      (∀ pkt ∈ u'.sent, pkt ∉ u.sent →
        (∀ b' v', pkt.pkt.body ≠ .twoA b' v') ∧
        (∀ w, pkt.pkt.body = .decide w → w = v) ∧
        (∀ b' vb vl pr dc, pkt.pkt.body ≠ .oneB b' vb vl pr dc)) →
      (∀ q w, (q, w) ∈ u'.decisions → (q, w) ∈ u.decisions ∨ w = v) →
      (∀ q w, (u'.proc q).decided = some w → (u.proc q).decided = some w ∨ w = v) →
      LockInv bStar vStar u' := by
    intro p v hv hnew hdecs hdec
    subst hv
    refine ⟨fun b' v' hle ⟨pkt, hm, hb⟩ => ?_, fun w ⟨pkt, hm, hb⟩ => ?_,
      fun q w h => (hdecs q w h).elim (hlock.2.2.1 q w) id,
      fun q w h => (hdec q w h).elim (hlock.2.2.2.1 q w) id,
      fun q b' r ⟨pkt, hm, hs, hb⟩ w hw => ?_⟩
    · by_cases ho : pkt ∈ u.sent
      · exact hlock.1 b' v' hle ⟨pkt, ho, hb⟩
      · exact False.elim ((hnew pkt hm ho).1 b' v' hb)
    · by_cases ho : pkt ∈ u.sent
      · exact hlock.2.1 w ⟨pkt, ho, hb⟩
      · exact (hnew pkt hm ho).2.1 w hb
    · by_cases ho : pkt ∈ u.sent
      · exact hlock.2.2.2.2 q b' r ⟨pkt, ho, hs, hb⟩ w hw
      · exact False.elim ((hnew pkt hm ho).2.2 b' r.vbal r.val r.proposer r.decided hb)
  -- Helper: if `FastChosen u' p v`, then `v = vStar`.
  have hfc_eq_vStar : ∀ p v, FastChosen u' p v → v = vStar := by
    intro p v hfc
    have hch0 : ChosenAt f uF 0 v := chosenAt_zero.mpr ⟨p, hsub_fc p v hfc⟩
    have hb0 : bStar = 0 := Nat.eq_zero_of_le_zero (hmin 0 v hch0)
    subst hb0; exact huniq v hch0
  cases a with
  | tick p t =>
    set st := u.proc p
    by_cases hfd : (!isObj) = true ∧ (!st.started) = true ∧ st.bal = 0 ∧
        st.val.isNone = true ∧ st.decided.isNone = true ∧ Fintype.card P - e ≤ 1
    · have hobj : isObj = false := by cases isObj <;> simp at hfd ⊢
      have hst0 : st.started = false := by cases h : st.started <;> simp [h] at hfd ⊢
      subst hobj
      cases hinit : st.initial with
      | none =>
        have htick : fastOnTick false ord Δ e p t st =
            { nextState := { st with started := true }, outgoing := [], decideVal := none } := by
          rw [fastOnTick_task_not_started ord Δ e p t st hst0]; simp [hinit]
        apply htriv_step
        · intro pkt hm ho
          have hmem : pkt ∈ mkTimedPackets p t
              (fastOnTick false ord Δ e p t st).outgoing :=
            (List.mem_append.mp hm).resolve_left ho
          obtain ⟨_, _, hpair⟩ := mem_mkTimedPackets_iff.mp hmem
          rw [htick] at hpair; cases hpair
        · intro q w h
          simpa [u', stepProto_tick, htick, st] using h
        · intro q w h
          by_cases hqp : q = p
          · subst hqp
            simpa [u', stepProto_tick, htick, st] using h
          · simpa [u', stepProto_tick, hqp] using h
      | some v =>
        have htick : fastOnTick false ord Δ e p t st =
            { nextState := { st with started := true, val := some v, decided := some v }
              outgoing := broadcastOthers ord p (.propose v) ++ broadcastOthers ord p (.decide v)
              decideVal := some v } := by
          rw [fastOnTick_task_not_started ord Δ e p t st hst0]
          simp [hinit, hfd.2.2.1, hfd.2.2.2.1, hfd.2.2.2.2.1, hfd.2.2.2.2.2]
        have hfc : FastChosen u' p v := by
          simp [u', fastChosen_iff, stepProto_tick, hfd, hinit, st]
        apply hdecide_step p v (hfc_eq_vStar p v hfc)
        · intro pkt hm ho
          have hmem : pkt ∈ mkTimedPackets p t (fastOnTick false ord Δ e p t st).outgoing :=
            (List.mem_append.mp hm).resolve_left ho
          obtain ⟨_, _, hpair⟩ := mem_mkTimedPackets_iff.mp hmem
          rw [htick] at hpair
          rcases List.mem_append.mp hpair with h1 | h2
          · have hb : pkt.pkt.body = _ := ((mem_broadcastOthers_iff ord p _ _).mp h1).2
            exact ⟨fun _ _ hc => (by rw [hb] at hc; cases hc),
              fun _ hc => (by rw [hb] at hc; cases hc),
              fun _ _ _ _ _ hc => (by rw [hb] at hc; cases hc)⟩
          · have hb : pkt.pkt.body = _ := ((mem_broadcastOthers_iff ord p _ _).mp h2).2
            exact ⟨fun _ _ hc => (by rw [hb] at hc; cases hc),
              fun _ hc => (by rw [hb] at hc; injection hc with h; exact h.symm),
              fun _ _ _ _ _ hc => (by rw [hb] at hc; cases hc)⟩
        · intro q w h
          simp only [u', stepProto_tick, applyProtoOut_decisions, st, htick,
            List.mem_append, List.mem_singleton, Prod.mk.injEq] at h
          exact h.imp id (fun h2 => h2.2)
        · intro q w h
          by_cases hqp : q = p
          · subst hqp
            simp only [u', stepProto_tick, applyProtoOut_proc, ite_true, st, htick,
              Option.some.injEq] at h
            exact Or.inr h.symm
          · exact Or.inl (by simpa [u', stepProto_tick, hqp] using h)
    · apply htriv_step
      · intro pkt hm ho
        have hmem : pkt ∈ mkTimedPackets p t (fastOnTick isObj ord Δ e p t st).outgoing :=
          (List.mem_append.mp hm).resolve_left ho
        obtain ⟨_, _, hpair⟩ := mem_mkTimedPackets_iff.mp hmem
        by_cases h1 : (!isObj) = true ∧ (!st.started) = true
        · have hobj : isObj = false := by cases isObj <;> simp at h1 ⊢
          have hst0 : st.started = false := by cases h : st.started <;> simp [h] at h1 ⊢
          subst hobj
          rw [fastOnTick_task_not_started ord Δ e p t st hst0] at hpair
          cases hinit : st.initial with
          | none => simp [hinit] at hpair
          | some v =>
            simp only [hinit] at hpair
            have hnot : ¬ (st.bal = 0 ∧ st.val.isNone = true ∧ st.decided.isNone = true ∧
                Fintype.card P - e ≤ 1) :=
              fun hc => hfd ⟨h1.1, h1.2, hc.1, hc.2.1, hc.2.2.1, hc.2.2.2⟩
            simp only [hnot, ↓reduceIte] at hpair
            have hb : pkt.pkt.body = _ := ((mem_broadcastOthers_iff ord p _ _).mp hpair).2
            exact ⟨fun _ _ hc => (by rw [hb] at hc; cases hc),
              fun _ hc => (by rw [hb] at hc; cases hc),
              fun _ _ _ _ _ hc => (by rw [hb] at hc; cases hc)⟩
        · rw [fastOnTick_of_not_start isObj ord Δ e p t st h1] at hpair
          split_ifs at hpair
          · rcases List.mem_append.mp hpair with ha | hb'
            · have hb : pkt.pkt.body = _ := ((mem_broadcastOthers_iff ord p _ _).mp ha).2
              exact ⟨fun _ _ hc => (by rw [hb] at hc; cases hc),
                fun _ hc => (by rw [hb] at hc; cases hc),
                fun _ _ _ _ _ hc => (by rw [hb] at hc; cases hc)⟩
            · have hb : pkt.pkt.body = _ := (mem_broadcastAll_iff ord _ _).mp hb'
              exact ⟨fun _ _ hc => (by rw [hb] at hc; cases hc),
                fun _ hc => (by rw [hb] at hc; cases hc),
                fun _ _ _ _ _ hc => (by rw [hb] at hc; cases hc)⟩
          · have hb : pkt.pkt.body = _ := ((mem_broadcastOthers_iff ord p _ _).mp hpair).2
            exact ⟨fun _ _ hc => (by rw [hb] at hc; cases hc),
              fun _ hc => (by rw [hb] at hc; cases hc),
              fun _ _ _ _ _ hc => (by rw [hb] at hc; cases hc)⟩
          · cases hpair
      · intro q w h
        have hnone : (fastOnTick isObj ord Δ e p t st).decideVal = none := by
          by_cases h1 : (!isObj) = true ∧ (!st.started) = true
          · have hobj : isObj = false := by cases isObj <;> simp at h1 ⊢
            have hst0 : st.started = false := by cases h : st.started <;> simp [h] at h1 ⊢
            subst hobj
            rw [fastOnTick_task_not_started ord Δ e p t st hst0]
            cases hinit : st.initial with
            | none => rfl
            | some v =>
              have hnot : ¬ (st.bal = 0 ∧ st.val.isNone = true ∧ st.decided.isNone = true ∧
                  Fintype.card P - e ≤ 1) :=
                fun hc => hfd ⟨h1.1, h1.2, hc.1, hc.2.1, hc.2.2.1, hc.2.2.2⟩
              simp only [hnot, ↓reduceIte]
          · rw [fastOnTick_of_not_start isObj ord Δ e p t st h1]; split_ifs <;> rfl
        simpa [u', stepProto_tick, hnone, st] using h
      · intro q w h
        by_cases hqp : q = p
        · subst hqp
          have hdec_eq : (fastOnTick isObj ord Δ e q t st).nextState.decided = st.decided := by
            by_cases h1 : (!isObj) = true ∧ (!st.started) = true
            · have hobj : isObj = false := by cases isObj <;> simp at h1 ⊢
              have hst0 : st.started = false := by cases h : st.started <;> simp [h] at h1 ⊢
              subst hobj
              rw [fastOnTick_task_not_started ord Δ e q t st hst0]
              cases hinit : st.initial with
              | none => rfl
              | some v =>
                have hnot : ¬ (st.bal = 0 ∧ st.val.isNone = true ∧ st.decided.isNone = true ∧
                    Fintype.card P - e ≤ 1) :=
                  fun hc => hfd ⟨h1.1, h1.2, hc.1, hc.2.1, hc.2.2.1, hc.2.2.2⟩
                simp only [hnot, ↓reduceIte]
            · rw [fastOnTick_of_not_start isObj ord Δ e q t st h1]; split_ifs <;> rfl
          simpa [u', stepProto_tick, hdec_eq, st] using h
        · simpa [u', stepProto_tick, hqp] using h
  | propose p t v =>
    set st := u.proc p
    by_cases hfd : st.val.isNone = true ∧ st.bal = 0 ∧ st.decided.isNone = true ∧
        Fintype.card P - e ≤ 1
    · have hvn : st.val = none := Option.isNone_iff_eq_none.mp hfd.1
      have hprop : fastOnPropose ord e p t v st =
          { nextState := { st with
              knownVal := st.knownVal.or (some v), initial := some v,
              val := some v, decided := some v }
            outgoing := broadcastOthers ord p (.propose v) ++ broadcastOthers ord p (.wakeup v) ++
              broadcastOthers ord p (.decide v)
            decideVal := some v } := by
        rw [fastOnPropose_of_val_none ord e p t v st hvn]
        simp [hfd.2.1, hfd.2.2.1, hfd.2.2.2]
      have hfc : FastChosen u' p v := by
        simp [u', fastChosen_iff, stepProto_propose, hfd, st]
      apply hdecide_step p v (hfc_eq_vStar p v hfc)
      · intro pkt hm ho
        have hmem : pkt ∈ mkTimedPackets p t (fastOnPropose ord e p t v st).outgoing :=
          (List.mem_append.mp hm).resolve_left ho
        obtain ⟨_, _, hpair⟩ := mem_mkTimedPackets_iff.mp hmem
        rw [hprop] at hpair
        simp only [List.mem_append] at hpair
        rcases hpair with (h1 | h2) | h3
        · have hb : pkt.pkt.body = _ := ((mem_broadcastOthers_iff ord p _ _).mp h1).2
          exact ⟨fun _ _ hc => (by rw [hb] at hc; cases hc),
            fun _ hc => (by rw [hb] at hc; cases hc),
            fun _ _ _ _ _ hc => (by rw [hb] at hc; cases hc)⟩
        · have hb : pkt.pkt.body = _ := ((mem_broadcastOthers_iff ord p _ _).mp h2).2
          exact ⟨fun _ _ hc => (by rw [hb] at hc; cases hc),
            fun _ hc => (by rw [hb] at hc; cases hc),
            fun _ _ _ _ _ hc => (by rw [hb] at hc; cases hc)⟩
        · have hb : pkt.pkt.body = _ := ((mem_broadcastOthers_iff ord p _ _).mp h3).2
          exact ⟨fun _ _ hc => (by rw [hb] at hc; cases hc),
            fun _ hc => (by rw [hb] at hc; injection hc with h; exact h.symm),
            fun _ _ _ _ _ hc => (by rw [hb] at hc; cases hc)⟩
      · intro q w h
        simp only [u', stepProto_propose, applyProtoOut_decisions, st, hprop,
          List.mem_append, List.mem_singleton, Prod.mk.injEq] at h
        exact h.imp id (fun h2 => h2.2)
      · intro q w h
        by_cases hqp : q = p
        · subst hqp
          simp only [u', stepProto_propose, applyProtoOut_proc, ite_true, st, hprop,
            Option.some.injEq] at h
          exact Or.inr h.symm
        · exact Or.inl (by simpa [u', stepProto_propose, hqp] using h)
    · have hno_msgs : ∀ pkt ∈ u'.sent, pkt ∉ u.sent →
          (∀ b' v', pkt.pkt.body ≠ .twoA b' v') ∧ (∀ w, pkt.pkt.body ≠ .decide w) ∧
          (∀ b' vb vl pr dc, pkt.pkt.body ≠ .oneB b' vb vl pr dc) := by
        intro pkt hm ho
        have hmem : pkt ∈ mkTimedPackets p t (fastOnPropose ord e p t v st).outgoing :=
          (List.mem_append.mp hm).resolve_left ho
        obtain ⟨_, _, hpair⟩ := mem_mkTimedPackets_iff.mp hmem
        cases hv : st.val with
        | none =>
          rw [fastOnPropose_of_val_none ord e p t v st hv] at hpair
          split_ifs at hpair with h2
          · exact False.elim (hfd ⟨by simp [hv], h2.1, h2.2.1, h2.2.2⟩)
          · rcases List.mem_append.mp hpair with ha | hb'
            · have hb : pkt.pkt.body = _ := ((mem_broadcastOthers_iff ord p _ _).mp ha).2
              exact ⟨fun _ _ hc => (by rw [hb] at hc; cases hc),
                fun _ hc => (by rw [hb] at hc; cases hc),
                fun _ _ _ _ _ hc => (by rw [hb] at hc; cases hc)⟩
            · have hb : pkt.pkt.body = _ := ((mem_broadcastOthers_iff ord p _ _).mp hb').2
              exact ⟨fun _ _ hc => (by rw [hb] at hc; cases hc),
                fun _ hc => (by rw [hb] at hc; cases hc),
                fun _ _ _ _ _ hc => (by rw [hb] at hc; cases hc)⟩
        | some v0 =>
          rw [fastOnPropose_of_val_some ord e p t v v0 st hv] at hpair
          have hb : pkt.pkt.body = _ := ((mem_broadcastOthers_iff ord p _ _).mp hpair).2
          exact ⟨fun _ _ hc => (by rw [hb] at hc; cases hc),
            fun _ hc => (by rw [hb] at hc; cases hc),
            fun _ _ _ _ _ hc => (by rw [hb] at hc; cases hc)⟩
      have hdec_pres : ∀ q w, (u'.proc q).decided = some w → (u.proc q).decided = some w := by
        intro q w h
        by_cases hqp : q = p
        · subst hqp
          have hdec_eq : (fastOnPropose ord e q t v st).nextState.decided = st.decided := by
            cases hv : st.val with
            | none =>
              rw [fastOnPropose_of_val_none ord e q t v st hv]
              split_ifs with h2
              · exact False.elim (hfd ⟨by simp [hv], h2.1, h2.2.1, h2.2.2⟩)
              · rfl
            | some v0 => rw [fastOnPropose_of_val_some ord e q t v v0 st hv]
          simpa [u', stepProto_propose, hdec_eq, st] using h
        · simpa [u', stepProto_propose, hqp] using h
      cases hd : st.decided with
      | none =>
        apply htriv_step hno_msgs _ hdec_pres
        intro q w h
        have hnone : (fastOnPropose ord e p t v st).decideVal = none := by
          cases hv : st.val with
          | none =>
            rw [fastOnPropose_of_val_none ord e p t v st hv]
            split_ifs with h2
            · exact False.elim (hfd ⟨by simp [hv], h2.1, h2.2.1, h2.2.2⟩)
            · rfl
          | some v0 => rw [fastOnPropose_of_val_some ord e p t v v0 st hv]; exact hd
        simpa [u', stepProto_propose, hnone, st] using h
      | some w0 =>
        apply hdecide_step p w0 (hlock.2.2.2.1 p w0 hd)
        · intro pkt hm ho
          have hnm := hno_msgs pkt hm ho
          exact ⟨hnm.1, fun w hc => False.elim (hnm.2.1 w hc), hnm.2.2⟩
        · intro q w h
          have hdv : (fastOnPropose ord e p t v st).decideVal = none ∨
              (fastOnPropose ord e p t v st).decideVal = some w0 := by
            cases hv : st.val with
            | none =>
              rw [fastOnPropose_of_val_none ord e p t v st hv]
              split_ifs with h2
              · exact False.elim (hfd ⟨by simp [hv], h2.1, h2.2.1, h2.2.2⟩)
              · exact Or.inl rfl
            | some v0 =>
              rw [fastOnPropose_of_val_some ord e p t v v0 st hv]; exact Or.inr hd
          rcases hdv with hnone | hsome
          · exact Or.inl (by simpa [u', stepProto_propose, hnone, st] using h)
          · simp only [u', stepProto_propose, applyProtoOut_decisions, st, hsome,
              List.mem_append, List.mem_singleton, Prod.mk.injEq] at h
            exact h.imp id (fun h2 => h2.2)
        · intro q w h; exact Or.inl (hdec_pres q w h)
  | recv p t src msg =>
    obtain ⟨pkt_in, hpkt_mem, hpkt_src, _, hpkt_body⟩ := hva
    set st := u.proc p
    cases msg with
    | heartbeat ts =>
      apply htriv_step
      · intro pkt hm ho
        simp only [u', stepProto_recv, fastOnRecv_heartbeat, applyProtoOut_sent,
          mkTimedPackets_nil, List.append_nil] at hm
        exact False.elim (ho hm)
      · intro q w h; simpa [u', stepProto_recv, fastOnRecv_heartbeat] using h
      · intro q w h
        by_cases hqp : q = p
        · subst hqp; simpa [u', stepProto_recv, fastOnRecv_heartbeat] using h
        · simpa [u', stepProto_recv, fastOnRecv_heartbeat, hqp] using h
    | wakeup v =>
      apply htriv_step
      · intro pkt hm ho
        simp only [u', stepProto_recv, fastOnRecv_wakeup, applyProtoOut_sent,
          mkTimedPackets_nil, List.append_nil] at hm
        exact False.elim (ho hm)
      · intro q w h; simpa [u', stepProto_recv, fastOnRecv_wakeup] using h
      · intro q w h
        by_cases hqp : q = p
        · subst hqp; simpa [u', stepProto_recv, fastOnRecv_wakeup] using h
        · simpa [u', stepProto_recv, fastOnRecv_wakeup, hqp] using h
    | propose v =>
      apply htriv_step
      · intro pkt hm ho
        have hmem : pkt ∈ mkTimedPackets p t (fastOnRecv isObj ord f e p t src (.propose v)
            st).outgoing := (List.mem_append.mp hm).resolve_left ho
        obtain ⟨_, _, hpair⟩ := mem_mkTimedPackets_iff.mp hmem
        rw [fastOnRecv_propose] at hpair; dsimp only [] at hpair
        split_ifs at hpair <;>
          first
          | cases hpair
          | (dsimp only [] at hpair
             simp only [List.mem_singleton, Prod.mk.injEq] at hpair
             exact ⟨fun _ _ hc => (by rw [hpair.2] at hc; cases hc),
               fun _ hc => (by rw [hpair.2] at hc; cases hc),
               fun _ _ _ _ _ hc => (by rw [hpair.2] at hc; cases hc)⟩)
      · intro q w h
        have hnone : (fastOnRecv isObj ord f e p t src (.propose v) st).decideVal = none := by
          rw [fastOnRecv_propose]; dsimp only []; split_ifs <;> rfl
        simpa [u', stepProto_recv, hnone, st] using h
      · intro q w h
        by_cases hqp : q = p
        · subst hqp
          have hdec_eq : (fastOnRecv isObj ord f e q t src (.propose v) st).nextState.decided =
              st.decided := by rw [fastOnRecv_propose]; dsimp only []; split_ifs <;> rfl
          simpa [u', stepProto_recv, hdec_eq, st] using h
        · simpa [u', stepProto_recv, hqp] using h
    | twoA b v =>
      apply htriv_step
      · intro pkt hm ho
        have hmem : pkt ∈ mkTimedPackets p t (fastOnRecv isObj ord f e p t src (.twoA b v)
            st).outgoing := (List.mem_append.mp hm).resolve_left ho
        obtain ⟨_, _, hpair⟩ := mem_mkTimedPackets_iff.mp hmem
        rw [fastOnRecv_twoA] at hpair
        split_ifs at hpair
        · dsimp only [] at hpair
          simp only [List.mem_singleton, Prod.mk.injEq] at hpair
          exact ⟨fun _ _ hc => (by rw [hpair.2] at hc; cases hc),
            fun _ hc => (by rw [hpair.2] at hc; cases hc),
            fun _ _ _ _ _ hc => (by rw [hpair.2] at hc; cases hc)⟩
        · cases hpair
      · intro q w h
        have hnone : (fastOnRecv isObj ord f e p t src (.twoA b v) st).decideVal = none := by
          rw [fastOnRecv_twoA]; split_ifs <;> rfl
        simpa [u', stepProto_recv, hnone, st] using h
      · intro q w h
        by_cases hqp : q = p
        · subst hqp
          have hdec_eq : (fastOnRecv isObj ord f e q t src (.twoA b v) st).nextState.decided =
              st.decided := by rw [fastOnRecv_twoA]; split_ifs <;> rfl
          simpa [u', stepProto_recv, hdec_eq, st] using h
        · simpa [u', stepProto_recv, hqp] using h
    | decide v =>
      have hv_eq : v = vStar := hlock.2.1 v ⟨pkt_in, hpkt_mem, hpkt_body⟩
      by_cases hdec : st.decided.isNone = true
      · apply hdecide_step p v hv_eq
        · intro pkt hm ho
          have hmem : pkt ∈ mkTimedPackets p t (fastOnRecv isObj ord f e p t src (.decide v)
              st).outgoing := (List.mem_append.mp hm).resolve_left ho
          obtain ⟨_, _, hpair⟩ := mem_mkTimedPackets_iff.mp hmem
          simp only [fastOnRecv_decide, hdec, ↓reduceIte] at hpair
          have hb : pkt.pkt.body = _ := ((mem_broadcastOthers_iff ord p _ _).mp hpair).2
          exact ⟨fun _ _ hc => (by rw [hb] at hc; cases hc),
            fun _ hc => (by rw [hb] at hc; injection hc with h; exact h.symm),
            fun _ _ _ _ _ hc => (by rw [hb] at hc; cases hc)⟩
        · intro q w h
          simp only [u', stepProto_recv, fastOnRecv_decide, applyProtoOut_decisions, hdec,
            ↓reduceIte, st, List.mem_append, List.mem_singleton, Prod.mk.injEq] at h
          exact h.imp id (fun h2 => h2.2)
        · intro q w h
          by_cases hqp : q = p
          · subst hqp
            simp only [u', stepProto_recv, fastOnRecv_decide, applyProtoOut_proc, hdec,
              ↓reduceIte, st, Option.some.injEq] at h
            exact Or.inr h.symm
          · exact Or.inl (by simpa [u', stepProto_recv, hqp] using h)
      · apply htriv_step
        · intro pkt hm ho
          have hmem : pkt ∈ mkTimedPackets p t (fastOnRecv isObj ord f e p t src (.decide v)
              st).outgoing := (List.mem_append.mp hm).resolve_left ho
          obtain ⟨_, _, hpair⟩ := mem_mkTimedPackets_iff.mp hmem
          simp [fastOnRecv_decide, hdec] at hpair
        · intro q w h; simpa [u', stepProto_recv, fastOnRecv_decide, hdec, st] using h
        · intro q w h
          by_cases hqp : q = p
          · subst hqp; simpa [u', stepProto_recv, fastOnRecv_decide, hdec, st] using h
          · simpa [u', stepProto_recv, hqp] using h
    | oneA b =>
      -- Only adds `oneB b st.vbal st.val st.proposer st.decided` where `st.decided` is locked!
      have hno_dec_chg : ∀ q w, (u'.proc q).decided = some w → (u.proc q).decided = some w := by
        intro q w h
        by_cases hqp : q = p
        · subst hqp
          have hdec_eq : (fastOnRecv isObj ord f e q t src (.oneA b) st).nextState.decided =
              st.decided := by rw [fastOnRecv_oneA]; split_ifs <;> rfl
          simpa [u', stepProto_recv, hdec_eq, st] using h
        · simpa [u', stepProto_recv, hqp] using h
      have hno_decs : ∀ q w, (q, w) ∈ u'.decisions → (q, w) ∈ u.decisions := by
        intro q w h
        have hnone : (fastOnRecv isObj ord f e p t src (.oneA b) st).decideVal = none := by
          rw [fastOnRecv_oneA]; split_ifs <;> rfl
        simpa [u', stepProto_recv, hnone, st] using h
      refine ⟨fun b' v' hle ⟨pkt, hm, hb⟩ => ?_, fun w ⟨pkt, hm, hb⟩ => ?_,
        fun q w h => hlock.2.2.1 q w (hno_decs q w h),
        fun q w h => hlock.2.2.2.1 q w (hno_dec_chg q w h),
        fun q b' r ⟨pkt, hm, hs, hb⟩ w hw => ?_⟩
      · rcases List.mem_append.mp hm with ho | hn
        · exact hlock.1 b' v' hle ⟨pkt, ho, hb⟩
        · obtain ⟨_, _, hpair⟩ := mem_mkTimedPackets_iff.mp hn
          rw [fastOnRecv_oneA] at hpair; split_ifs at hpair
          · simp only [List.mem_singleton, Prod.mk.injEq] at hpair
            rw [hb] at hpair; cases hpair.2
          · cases hpair
      · rcases List.mem_append.mp hm with ho | hn
        · exact hlock.2.1 w ⟨pkt, ho, hb⟩
        · obtain ⟨_, _, hpair⟩ := mem_mkTimedPackets_iff.mp hn
          rw [fastOnRecv_oneA] at hpair; split_ifs at hpair
          · simp only [List.mem_singleton, Prod.mk.injEq] at hpair
            rw [hb] at hpair; cases hpair.2
          · cases hpair
      · rcases List.mem_append.mp hm with ho | hn
        · exact hlock.2.2.2.2 q b' r ⟨pkt, ho, hs, hb⟩ w hw
        · obtain ⟨_, _, hpair⟩ := mem_mkTimedPackets_iff.mp hn
          rw [fastOnRecv_oneA] at hpair; split_ifs at hpair
          · simp only [List.mem_singleton, Prod.mk.injEq] at hpair
            rw [hb] at hpair; injection hpair.2 with _ _ _ _ hdec_eq
            exact hlock.2.2.2.1 p w (hdec_eq.symm.trans hw)
          · cases hpair
    | twoB b v =>
      -- If `twoB` triggers a decision, either `b = 0` (`FastChosen`) or `b > 0` (`SlowChosen`).
      let twoBs' : ℕ → V → P → Bool := fun b' v' q =>
        if b' = b ∧ v' = v ∧ q = src then true else st.twoBs b' v' q
      let st1 : FastLocalState P V := { st with twoBs := twoBs' }
      let voters := twoBVoters st1 b v
      let fastCond : Prop :=
        b = 0 ∧ st.bal = 0 ∧ st.initial = some v ∧ Fintype.card P - e ≤ (insert p voters).card ∧
          (st.val = none ∨ st.val = some v)
      let slowCond : Prop := 0 < b ∧ Fintype.card P - f ≤ voters.card
      by_cases htrig : st.decided.isNone = true ∧ (fastCond ∨ slowCond)
      · have hv_eq : v = vStar := by
          rcases htrig.2 with hf_c | hs_c
          · have hb0 : b = 0 := hf_c.1
            subst hb0
            have hfc : FastChosen u' p v := by
              have hcond0 : st.decided.isNone = true ∧ st.bal = 0 ∧ st.initial = some v ∧
                  Fintype.card P - e ≤ (insert p voters).card ∧
                  (st.val = none ∨ st.val = some v) :=
                ⟨htrig.1, hf_c.2.1, hf_c.2.2.1, hf_c.2.2.2.1, hf_c.2.2.2.2⟩
              rw [fastChosen_iff]
              dsimp only [u']
              rw [stepProto_recv]; dsimp only []; rw [applyProtoOut_fastDecided]
              have heq_ite : (if st.decided.isNone = true ∧ st.bal = 0 ∧ st.initial = some v ∧
                  Fintype.card P - e ≤ (insert p (twoBVoters { st with twoBs := fun b' w r =>
                    if b' = 0 ∧ w = v ∧ r = src then true else st.twoBs b' w r } 0 v)).card ∧
                  (st.val = none ∨ st.val = some v) then some v else none) = some v :=
                ite_eq_left_iff.mpr fun hn => False.elim (hn hcond0)
              dsimp only [st] at heq_ite
              simp only []
              rw [heq_ite]; simp
            exact hfc_eq_vStar p v hfc
          · -- Slow decision at `b > 0`: `voters ⊆ slowVoters u b v`, so `SlowChosen f u b v`!
            have hsub_slow : voters ⊆ Finset.univ.filter fun q =>
                decide (∃ pkt ∈ u.sent, pkt.pkt.src = q ∧ pkt.pkt.body = .twoB b v) := by
              intro q hq
              simp only [voters, st1, mem_twoBVoters_iff, twoBs'] at hq
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq]
              by_cases hqs : q = src
              · subst hqs; exact ⟨pkt_in, hpkt_mem, hpkt_src, hpkt_body⟩
              · have htb : st.twoBs b v q = true := by simpa [hqs] using hq
                obtain ⟨pkt0, hm0, a1, _, a3⟩ := hinv.twoBs_sound p b v q htb
                exact ⟨pkt0, hm0, a1, a3⟩
            have hsc_u : SlowChosen f u b v :=
              ⟨hs_c.1, hs_c.2.trans (Finset.card_le_card hsub_slow)⟩
            have hsc_F : SlowChosen f uF b v := slowChosen_mono hsub_u_uF hsc_u
            have hch_F : ChosenAt f uF b v := (chosenAt_of_ne_zero (by omega)).mpr hsc_F
            have hle_b : bStar ≤ b := hmin b v hch_F
            have h2a_u : SentTwoA u b v := slowChosen_sentTwoA hf hinv hsc_u
            exact hlock.1 b v hle_b h2a_u
        have hstep_2b : fastOnRecv isObj ord f e p t src (.twoB b v) st =
            { nextState := { st1 with val := some v, decided := some v }
              outgoing := broadcastOthers ord p (.decide v)
              decideVal := some v } := by
          rw [fastOnRecv_twoB]
          exact ite_eq_left_iff.mpr fun hn => False.elim (hn htrig)
        apply hdecide_step p v hv_eq
        · intro pkt hm ho
          have hmem : pkt ∈ mkTimedPackets p t (fastOnRecv isObj ord f e p t src (.twoB b v)
              st).outgoing := (List.mem_append.mp hm).resolve_left ho
          obtain ⟨_, _, hpair⟩ := mem_mkTimedPackets_iff.mp hmem
          rw [hstep_2b] at hpair
          have hb : pkt.pkt.body = _ := ((mem_broadcastOthers_iff ord p _ _).mp hpair).2
          exact ⟨fun _ _ hc => (by rw [hb] at hc; cases hc),
            fun _ hc => (by rw [hb] at hc; injection hc with h; exact h.symm),
            fun _ _ _ _ _ hc => (by rw [hb] at hc; cases hc)⟩
        · intro q w h
          have h' : (q, w) ∈ u.decisions ++ [(p, v)] := by
            simpa [u', stepProto_recv, hstep_2b, st] using h
          rcases List.mem_append.mp h' with h1 | h2
          · exact Or.inl h1
          · simp only [List.mem_singleton, Prod.mk.injEq] at h2; exact Or.inr h2.2
        · intro q w h
          by_cases hqp : q = p
          · subst hqp
            have h' : some v = some w := by
              simpa [u', stepProto_recv, hstep_2b, st] using h
            exact Or.inr (Option.some.inj h').symm
          · exact Or.inl (by simpa [u', stepProto_recv, hqp] using h)
      · have hstep_2b : fastOnRecv isObj ord f e p t src (.twoB b v) st =
            { nextState := st1, outgoing := [], decideVal := none } := by
          rw [fastOnRecv_twoB]
          exact ite_eq_right_iff.mpr fun hc => False.elim (htrig hc)
        apply htriv_step
        · intro pkt hm ho
          have hmem : pkt ∈ mkTimedPackets p t (fastOnRecv isObj ord f e p t src (.twoB b v)
              st).outgoing := (List.mem_append.mp hm).resolve_left ho
          obtain ⟨_, _, hpair⟩ := mem_mkTimedPackets_iff.mp hmem
          rw [hstep_2b] at hpair; cases hpair
        · intro q w h; simpa [u', stepProto_recv, hstep_2b, st] using h
        · intro q w h
          by_cases hqp : q = p
          · subst hqp; simpa [u', stepProto_recv, hstep_2b, st1, st] using h
          · simpa [u', stepProto_recv, hqp] using h
    | oneB b vb vl pr dc =>
      -- **THE HEART (Lemma 4, `main.tex:772-813`)**: only new `2A(b, v)` is possible!
      let ent : OneBEntry P V := ⟨vb, vl, pr, dc⟩
      have h1b_in : SentOneB u src b ent := ⟨pkt_in, hpkt_mem, hpkt_src, hpkt_body⟩
      let oneBs' : ℕ → P → Option (OneBEntry P V) :=
        if (st.oneBs b src).isNone then
          fun b' q => if b' = b ∧ q = src then some ent else st.oneBs b' q
        else st.oneBs
      have honeBs'_sound : ∀ q r, oneBs' b q = some r → SentOneB u q b r := by
        intro q r hr
        dsimp only [oneBs'] at hr
        by_cases hn : (st.oneBs b src).isNone = true
        · simp only [hn, ↓reduceIte] at hr
          by_cases hqs : q = src
          · subst hqs; simp only [and_self, ↓reduceIte, Option.some.injEq] at hr
            exact hr ▸ h1b_in
          · simp only [hqs, and_false, ↓reduceIte] at hr; exact hinv.oneBs_sound p b q r hr
        · simp only [hn] at hr; exact hinv.oneBs_sound p b q r hr
      let st1 : FastLocalState P V := { st with oneBs := oneBs' }
      let Q := oneBQuorum st1 b
      have hQ_some : ∀ q ∈ Q, (oneBs' b q).isSome = true := fun q hq => by
        simpa [Q, st1] using hq
      -- `decideVal = none` and `decided` unchanged in `oneB`.
      have hdec_eq : ∀ q w, (u'.proc q).decided = some w → (u.proc q).decided = some w := by
        intro q w h
        by_cases hqp : q = p
        · subst hqp
          have hd : (fastOnRecv isObj ord f e q t src (.oneB b vb vl pr dc) st).nextState.decided =
              st.decided := by
            rw [fastOnRecv_oneB]; dsimp only []
            split_ifs <;> first | rfl | (split <;> rfl)
          simpa [u', stepProto_recv, hd, st] using h
        · simpa [u', stepProto_recv, hqp] using h
      have hdecs_eq : ∀ q w, (q, w) ∈ u'.decisions → (q, w) ∈ u.decisions := by
        intro q w h
        have hn : (fastOnRecv isObj ord f e p t src (.oneB b vb vl pr dc) st).decideVal = none := by
          rw [fastOnRecv_oneB]; dsimp only []
          split_ifs <;> first | rfl | (split <;> rfl)
        simpa [u', stepProto_recv, hn, st] using h
      refine ⟨fun b' v' hle ⟨pkt, hm, hb⟩ => ?_, fun w ⟨pkt, hm, hb⟩ => ?_,
        fun q w h => hlock.2.2.1 q w (hdecs_eq q w h),
        fun q w h => hlock.2.2.2.1 q w (hdec_eq q w h),
        fun q b' r ⟨pkt, hm, hs, hb⟩ w hw => ?_⟩
      · rcases List.mem_append.mp hm with ho | hn
        · exact hlock.1 b' v' hle ⟨pkt, ho, hb⟩
        · obtain ⟨_, _, hpair⟩ := mem_mkTimedPackets_iff.mp hn
          have hcond_ch : 0 < b ∧ b % Fintype.card P = (ord p).1 ∧ (!st.sent2A b) = true ∧
              Q.card = Fintype.card P - f ∧
              ∃ v, chooseProposal isObj f e Q (oneBs' b) st.initial st.knownVal = some v ∧
                pkt.pkt.body = .twoA b v := by
            have hstep_eq : (fastOnRecv isObj ord f e p t src (.oneB b vb vl pr dc) st).outgoing =
                (if 0 < b ∧ b % Fintype.card P = (ord p).1 ∧ (!st.sent2A b) = true ∧
                    Q.card = Fintype.card P - f then
                  match chooseProposal isObj f e Q (oneBs' b) st.initial st.knownVal with
                  | some v => broadcastAll ord (.twoA b v)
                  | none => []
                else []) := by
              rw [fastOnRecv_oneB]; dsimp only [Q, st1, oneBs', ent]
              by_cases hc : 0 < b ∧ b % Fintype.card P = (ord p).1 ∧ (!st.sent2A b) = true ∧
                  (oneBQuorum { st with oneBs := if (st.oneBs b src).isNone then
                    fun b' q => if b' = b ∧ q = src then some ⟨vb, vl, pr, dc⟩ else st.oneBs b' q
                    else st.oneBs } b).card = Fintype.card P - f
              · simp only [hc.1, hc.2.1, hc.2.2.1, hc.2.2.2, and_self, ↓reduceIte]
                split <;> rename_i heq <;> simp only [heq]
              · simp only [hc, ↓reduceIte]
            rw [hstep_eq] at hpair
            by_cases hc : 0 < b ∧ b % Fintype.card P = (ord p).1 ∧ (!st.sent2A b) = true ∧
                Q.card = Fintype.card P - f
            · simp only [hc.1, hc.2.1, hc.2.2.1, hc.2.2.2, and_self, ↓reduceIte] at hpair
              cases hch : chooseProposal isObj f e Q (oneBs' b) st.initial st.knownVal with
              | none => simp [hch] at hpair
              | some v =>
                simp only [hch] at hpair
                have hbd : pkt.pkt.body = .twoA b v := (mem_broadcastAll_iff ord _ _).mp hpair
                exact ⟨hc.1, hc.2.1, hc.2.2.1, hc.2.2.2, ⟨v, rfl, hbd⟩⟩
            · simp only [hc, ↓reduceIte] at hpair; cases hpair
          obtain ⟨hb_pos, _, _, hQ_card, v, hch, hbody_eq⟩ := hcond_ch
          rw [hb] at hbody_eq; injection hbody_eq with hbb' hvv'
          rcases hbb'.symm with rfl; rcases hvv'.symm with rfl
          -- Now `bStar ≤ b`, `0 < b`, `Q.card = n - f`, and `chooseProposal ... = some v`.
          by_cases heqb : b = bStar
          · -- Case `b = bStar` (`> 0`): unique `2A` at `bStar` in `uF`!
            subst heqb
            have hsc_F : SlowChosen f uF b vStar := (chosenAt_of_ne_zero (by omega)).mp hchosen
            have h2a_vStar : SentTwoA uF b vStar := slowChosen_sentTwoA hf hinvF hsc_F
            have h2a_v : SentTwoA uF b v := ⟨pkt, hsub_sent pkt hm, hb⟩
            exact hinvF.twoA_unique b v vStar h2a_v h2a_vStar
          · -- Case `bStar < b`: analyze `chooseProposal` on `(Q, oneBs' b)`.
            have hlt : bStar < b := Nat.lt_of_le_of_ne hle (Ne.symm heqb)
            by_cases hdec_ne : (decidedValsIn Q (oneBs' b)).Nonempty
            · -- Branch 1: `decidedValsIn` nonempty → locked by `LockInv.2.2.2.2`!
              have hv_in : v ∈ decidedValsIn Q (oneBs' b) := by
                rw [chooseProposal_of_decided_nonempty isObj f e Q (oneBs' b) st.initial
                  st.knownVal hdec_ne] at hch
                injection hch with hch
                exact hch ▸ Finset.max'_mem _ hdec_ne
              obtain ⟨q, _, r, hr, hdec_v⟩ := mem_decidedValsIn_iff.mp hv_in
              exact hlock.2.2.2.2 q b r (honeBs'_sound q r hr) v hdec_v
            · have hdec_emp : decidedValsIn Q (oneBs' b) = ∅ :=
                Finset.not_nonempty_iff_eq_empty.mp hdec_ne
              -- If `bStar > 0`, `Q` meets `slowVoters uF bStar vStar`, forcing `bStar ≤ maxVBalIn`.
              have hbStar_le_max : 0 < bStar → bStar ≤ maxVBalIn Q (oneBs' b) := by
                intro hbS_pos
                have hsc_F : SlowChosen f uF bStar vStar :=
                  (chosenAt_of_ne_zero (by omega)).mp hchosen
                let Sstar := Finset.univ.filter fun q =>
                  decide (∃ pkt ∈ uF.sent, pkt.pkt.src = q ∧ pkt.pkt.body = .twoB bStar vStar)
                have hS_ge : Fintype.card P - f ≤ Sstar.card := hsc_F.2
                have hne_inter : (Q ∩ Sstar).Nonempty :=
                  inter_nonempty_of_card_gt Q Sstar (by omega)
                obtain ⟨q₀, hq₀⟩ := hne_inter
                obtain ⟨hq₀Q, hq₀S⟩ := Finset.mem_inter.mp hq₀
                obtain ⟨r₀, hr₀⟩ := Option.isSome_iff_exists.mp (hQ_some q₀ hq₀Q)
                have h1b_F : SentOneB uF q₀ b r₀ := by
                  obtain ⟨p0, hm0, a1, a2⟩ := honeBs'_sound q₀ r₀ hr₀
                  exact ⟨p0, hsub_u_uF p0 hm0, a1, a2⟩
                simp only [Sstar, Finset.mem_filter, Finset.mem_univ, true_and,
                  decide_eq_true_eq] at hq₀S
                obtain ⟨p2, hm2, hs2, hb2⟩ := hq₀S
                have h2b_F : SentTwoB uF q₀ bStar vStar p2.pkt.dest :=
                  ⟨p2, hm2, hs2, rfl, hb2⟩
                have hle_r₀ : bStar ≤ r₀.vbal :=
                  (hinvF.oneB_sound q₀ b r₀ h1b_F).2.2.2.2.2.2.2.2.2 bStar vStar p2.pkt.dest
                    hbS_pos hlt h2b_F
                exact hle_r₀.trans (le_maxVBalIn hq₀Q hr₀)
              by_cases hmax_pos : 0 < maxVBalIn Q (oneBs' b)
              · -- Branch 2: `0 < maxVBalIn Q (oneBs' b)`.
                -- First, `maxVBalValsIn` is nonempty!
                obtain ⟨q₁, hq₁Q, r₁, hr₁, hr₁_vb⟩ := exists_eq_maxVBalIn hmax_pos
                have hr₁_dec : r₁.decided = none := by
                  cases hd : r₁.decided with
                  | none => rfl
                  | some w =>
                    have : w ∈ decidedValsIn Q (oneBs' b) :=
                      mem_decidedValsIn_iff.mpr ⟨q₁, hq₁Q, r₁, hr₁, hd⟩
                    rw [hdec_emp] at this; exact False.elim (Finset.notMem_empty w this)
                obtain ⟨w₁, hw₁, _⟩ :=
                  (hinv.oneB_sound q₁ b r₁ (honeBs'_sound q₁ r₁ hr₁)).2.2.2.2.2.1 hr₁_dec (by omega)
                have hmv_ne : (maxVBalValsIn Q (oneBs' b) (maxVBalIn Q (oneBs' b))).Nonempty :=
                  ⟨w₁, mem_maxVBalValsIn_iff.mpr ⟨q₁, hq₁Q, r₁, hr₁, hr₁_vb, hw₁⟩⟩
                have hv_in : v ∈ maxVBalValsIn Q (oneBs' b) (maxVBalIn Q (oneBs' b)) := by
                  rw [chooseProposal_of_maxVBal_pos isObj f e Q (oneBs' b) st.initial
                    st.knownVal hdec_ne hmax_pos] at hch
                  simp only [hmv_ne, ↓reduceDIte, Option.some.injEq] at hch
                  exact hch ▸ Finset.max'_mem _ hmv_ne
                obtain ⟨q₂, hq₂Q, r₂, hr₂, hr₂_vb, hr₂_val⟩ := mem_maxVBalValsIn_iff.mp hv_in
                have hr₂_dec : r₂.decided = none := by
                  cases hd : r₂.decided with
                  | none => rfl
                  | some w =>
                    have : w ∈ decidedValsIn Q (oneBs' b) :=
                      mem_decidedValsIn_iff.mpr ⟨q₂, hq₂Q, r₂, hr₂, hd⟩
                    rw [hdec_emp] at this; exact False.elim (Finset.notMem_empty w this)
                obtain ⟨w₂, hw₂, h2a_r₂⟩ :=
                  (hinv.oneB_sound q₂ b r₂ (honeBs'_sound q₂ r₂ hr₂)).2.2.2.2.2.1 hr₂_dec (by omega)
                have hw₂_eq : w₂ = v := Option.some.inj (hw₂.symm.trans hr₂_val)
                subst hw₂_eq
                have hbStar_le : bStar ≤ r₂.vbal := by
                  rw [hr₂_vb]
                  by_cases hb0 : bStar = 0
                  · omega
                  · exact hbStar_le_max (Nat.pos_of_ne_zero hb0)
                exact hlock.1 r₂.vbal w₂ hbStar_le h2a_r₂
              · -- Branch 3: `maxVBalIn = 0` → `bStar = 0` → **Lemma 1 or Lemma 5** in `uF`!
                have hmax_zero : maxVBalIn Q (oneBs' b) = 0 := by omega
                have hbStar_zero : bStar = 0 := by
                  by_contra hbne
                  have := hbStar_le_max (Nat.pos_of_ne_zero hbne)
                  omega
                subst hbStar_zero
                obtain ⟨pStar, hfc_F⟩ : ∃ pStar, FastChosen uF pStar vStar :=
                  chosenAt_zero.mp hchosen
                have hentry_F : ∀ q ∈ Q, ∀ r, oneBs' b q = some r → SentOneB uF q b r :=
                  fun q _ r hr => by
                    obtain ⟨p0, hm0, a1, a2⟩ := honeBs'_sound q r hr
                    exact ⟨p0, hsub_u_uF p0 hm0, a1, a2⟩
                have hch_vStar :
                    chooseProposal isObj f e Q (oneBs' b) st.initial st.knownVal = some vStar := by
                  cases isObj with
                  | false =>
                    simp only [Bool.false_eq_true, ↓reduceIte] at hef_n
                    exact fastTask_fastPath_recovery hef_n hf hef hinvF hfc_F hQ_card hQ_some
                      hentry_F hdec_emp hmax_zero st.initial st.knownVal
                  | true =>
                    simp only [↓reduceIte] at hef_n
                    exact fastObject_fastPath_recovery hef_n hf hef hinvF hfc_F hQ_card hQ_some
                      hentry_F hdec_emp hmax_zero st.initial st.knownVal
                exact Option.some.inj (hch.symm.trans hch_vStar)
      · rcases List.mem_append.mp hm with ho | hn
        · exact hlock.2.1 w ⟨pkt, ho, hb⟩
        · obtain ⟨_, _, hpair⟩ := mem_mkTimedPackets_iff.mp hn
          rw [fastOnRecv_oneB] at hpair; dsimp only [] at hpair
          split_ifs at hpair <;>
            first
            | cases hpair
            | (split at hpair
               · have hbd : pkt.pkt.body = _ := (mem_broadcastAll_iff ord _ _).mp hpair
                 rw [hb] at hbd; cases hbd
               · cases hpair)
      · rcases List.mem_append.mp hm with ho | hn
        · exact hlock.2.2.2.2 q b' r ⟨pkt, ho, hs, hb⟩ w hw
        · obtain ⟨_, _, hpair⟩ := mem_mkTimedPackets_iff.mp hn
          rw [fastOnRecv_oneB] at hpair; dsimp only [] at hpair
          split_ifs at hpair <;>
            first
            | cases hpair
            | (split at hpair
               · have hbd : pkt.pkt.body = _ := (mem_broadcastAll_iff ord _ _).mp hpair
                 rw [hb] at hbd; cases hbd
               · cases hpair)

/-- **Master Lock Theorem (Lemma 4, `lem:slow-path`, `main.tex:772-813`)**: Along any valid trace
`tr` starting from an empty initial state (`sent = []`, `decisions = []`, `decided = none`,
`fastDecided = none`), if some value is chosen at minimum ballot `b*` in the endpoint `uF`, then
`LockInv bStar vStar uF` holds — in particular every `2A(b', v')` with `bStar ≤ b'` carries `v*`
and every decision in `uF.decisions` equals `v*`. Moreover, if no ballot is chosen in `uF`, then
`uF.decisions = []`. -/
theorem proto_lock_agreement {P V : Type*} [Fintype P] [DecidableEq P] [LinearOrder V]
    {isObj : Bool} {ord : P ≃ Fin (Fintype.card P)} {Δ f e : ℕ}
    (hef_n : (if isObj then 2 * e + f - 1 else 2 * e + f) ≤ Fintype.card P)
    (hf : 2 * f + 1 ≤ Fintype.card P) (hef : e ≤ f)
    {u₀ : ProtoState P V} (hinv0 : StateInv isObj ord f e u₀)
    (hsent0 : u₀.sent = []) (hdecs0 : u₀.decisions = [])
    (hdec0 : ∀ q, (u₀.proc q).decided = none)
    {tr : List (ProtoAct P V)} (hv : ValidTrace isObj ord Δ f e u₀ tr) :
    (∀ bStar vStar, ChosenAt f (runTrace isObj ord Δ f e u₀ tr) bStar vStar →
      (∀ b w, ChosenAt f (runTrace isObj ord Δ f e u₀ tr) b w → bStar ≤ b) →
      (∀ b' v', bStar ≤ b' → SentTwoA (runTrace isObj ord Δ f e u₀ tr) b' v' → v' = vStar) ∧
      (∀ q w, (q, w) ∈ (runTrace isObj ord Δ f e u₀ tr).decisions → w = vStar)) ∧
    (∀ p₁ p₂ v₁ v₂,
      (p₁, v₁) ∈ (runTrace isObj ord Δ f e u₀ tr).decisions →
      (p₂, v₂) ∈ (runTrace isObj ord Δ f e u₀ tr).decisions → v₁ = v₂) := by
  let uF := runTrace isObj ord Δ f e u₀ tr
  have hinvF : StateInv isObj ord f e uF := stateInv_trace hinv0 hv
  have h2b0_uniq := twoB0_unique_of_validTrace hinv0 hsent0 hv
  -- Uniqueness of chosen value at any single ballot `b`.
  have hchosen_uniq : ∀ b v₁ v₂, ChosenAt f uF b v₁ → ChosenAt f uF b v₂ → v₁ = v₂ := by
    intro b v₁ v₂ h1 h2
    by_cases hb0 : b = 0
    · subst hb0
      rw [chosenAt_zero] at h1 h2
      obtain ⟨p₁, hp₁⟩ := h1; obtain ⟨p₂, hp₂⟩ := h2
      exact fastChosen_unique hf hef hinvF h2b0_uniq hp₁ hp₂
    · rw [chosenAt_of_ne_zero hb0] at h1 h2
      exact hinvF.twoA_unique b v₁ v₂ (slowChosen_sentTwoA hf hinvF h1)
        (slowChosen_sentTwoA hf hinvF h2)
  -- Helper: given a minimum chosen `(bStar, vStar)` in `uF`, prove `LockInv bStar vStar uF`.
  have hlock_of_min : ∀ bStar vStar, ChosenAt f uF bStar vStar →
      (∀ b w, ChosenAt f uF b w → bStar ≤ b) → LockInv bStar vStar uF := by
    intro bStar vStar hch hmin
    have huniq : ∀ w, ChosenAt f uF bStar w → w = vStar :=
      fun w hw => hchosen_uniq bStar w vStar hw hch
    have hlock0 : LockInv bStar vStar u₀ :=
      ⟨fun _ _ _ ⟨_, hm, _⟩ => (by rw [hsent0] at hm; cases hm),
       fun _ ⟨_, hm, _⟩ => (by rw [hsent0] at hm; cases hm),
       fun _ _ h => (by rw [hdecs0] at h; cases h),
       fun q _ h => (by rw [hdec0 q] at h; cases h),
       fun _ _ _ ⟨_, hm, _⟩ => (by rw [hsent0] at hm; cases hm)⟩
    -- Induction on `tr`: walk any valid suffix `rest` from `u` to `uF`.
    suffices ∀ (u : ProtoState P V) (rest : List (ProtoAct P V)),
        StateInv isObj ord f e u → ValidTrace isObj ord Δ f e u rest →
        runTrace isObj ord Δ f e u rest = uF → LockInv bStar vStar u →
        LockInv bStar vStar uF from this u₀ tr hinv0 hv rfl hlock0
    intro u rest
    induction rest generalizing u with
    | nil => intro _ _ heq hl; exact heq ▸ hl
    | cons a tail ih =>
      intro hinv_u htr_u heq hl
      have hinv_u' := stateInv_step (Δ := Δ) hinv_u htr_u.1
      have hsub_sent : ∀ pkt ∈ (stepProto isObj ord Δ f e u a).sent, pkt ∈ uF.sent :=
        fun pkt hm => heq ▸ runTrace_sent_mono isObj ord Δ f e _ tail pkt hm
      have hsub_fc : ∀ q w, FastChosen (stepProto isObj ord Δ f e u a) q w → FastChosen uF q w :=
        fun q w hfc => heq ▸ runTrace_fastDecided_mono hinv_u' htr_u.2 hfc
      exact ih _ hinv_u' htr_u.2 heq
        (lockInv_step hef_n hf hef hinv_u hinvF hch hmin huniq htr_u.1 hsub_sent hsub_fc hl)
  refine ⟨fun bStar vStar hch hmin =>
    let hl := hlock_of_min bStar vStar hch hmin; ⟨hl.1, hl.2.2.1⟩, ?_⟩
  -- Agreement: either some ballot is chosen in `uF`, or no decision ever occurs in `uF`.
  intro p₁ p₂ v₁ v₂ hd₁ hd₂
  by_cases hex : ∃ b, ∃ v, ChosenAt f uF b v
  · classical
    let bStar := Nat.find hex
    obtain ⟨vStar, hch⟩ := Nat.find_spec hex
    have hmin : ∀ b w, ChosenAt f uF b w → bStar ≤ b :=
      fun b w hw => Nat.find_min' hex ⟨w, hw⟩
    have hl := hlock_of_min bStar vStar hch hmin
    exact (hl.2.2.1 p₁ v₁ hd₁).trans (hl.2.2.1 p₂ v₂ hd₂).symm
  · -- If no ballot is chosen in `uF`, then `uF.decisions = []` (contradicting `hd₁`).
    have hno_dec : ∀ (u : ProtoState P V) (rest : List (ProtoAct P V)),
        StateInv isObj ord f e u → ValidTrace isObj ord Δ f e u rest →
        runTrace isObj ord Δ f e u rest = uF →
        (∀ w, ¬ SentDecide u w) → u.decisions = [] → (∀ q, (u.proc q).decided = none) →
        uF.decisions = [] := by
      intro u rest
      induction rest generalizing u with
      | nil => intro _ _ heq _ hds _; exact heq ▸ hds
      | cons a tail ih =>
        intro hinv_u htr_u heq hnsd hds hnd
        have hinv_u' := stateInv_step (Δ := Δ) hinv_u htr_u.1
        have hsub_sent : ∀ pkt ∈ (stepProto isObj ord Δ f e u a).sent, pkt ∈ uF.sent :=
          fun pkt hm => heq ▸ runTrace_sent_mono isObj ord Δ f e _ tail pkt hm
        have hsub_fc : ∀ q w, FastChosen (stepProto isObj ord Δ f e u a) q w → FastChosen uF q w :=
          fun q w hfc => heq ▸ runTrace_fastDecided_mono hinv_u' htr_u.2 hfc
        have hno_fc : ∀ q w, ¬ FastChosen (stepProto isObj ord Δ f e u a) q w :=
          fun q w hfc => hex ⟨0, w, chosenAt_zero.mpr ⟨q, hsub_fc q w hfc⟩⟩
        have hno_sc : ∀ b w, ¬ SlowChosen f u b w := fun b w hsc =>
          hex ⟨b, w, (chosenAt_of_ne_zero (by have := hsc.1; omega)).mpr
            (slowChosen_mono (fun pkt hm =>
              hsub_sent pkt (stepProto_sent_mono isObj ord Δ f e u a pkt hm)) hsc)⟩
        -- Show `a` cannot emit `Decide`, add to `decisions`, or set `decided`.
        have hstep_clean :
            (∀ w, ¬ SentDecide (stepProto isObj ord Δ f e u a) w) ∧
            (stepProto isObj ord Δ f e u a).decisions = [] ∧
            (∀ q, ((stepProto isObj ord Δ f e u a).proc q).decided = none) := by
          cases a with
          | tick p t =>
            have hnot_fd : ¬ ((!isObj) = true ∧ (!(u.proc p).started) = true ∧ (u.proc p).bal = 0 ∧
                (u.proc p).val.isNone = true ∧ (u.proc p).decided.isNone = true ∧
                Fintype.card P - e ≤ 1 ∧ (u.proc p).initial.isSome = true) := by
              rintro ⟨h1, h2, h3, h4, h5, h6, h7⟩
              obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp h7
              exact hno_fc p v (by
                simp [fastChosen_iff, stepProto_tick, h1, h2, h3, h4, h5, h6, hv])
            refine ⟨fun w ⟨pkt, hm, hb⟩ => ?_, ?_, ?_⟩
            · rcases List.mem_append.mp hm with ho | hn
              · exact hnsd w ⟨pkt, ho, hb⟩
              · obtain ⟨_, _, hp⟩ := mem_mkTimedPackets_iff.mp hn
                by_cases h1 : (!isObj) = true ∧ (!(u.proc p).started) = true
                · have hobj : isObj = false := by cases isObj <;> simp at h1 ⊢
                  have hst0 : (u.proc p).started = false := by
                    cases h : (u.proc p).started <;> simp [h] at h1 ⊢
                  subst hobj
                  rw [fastOnTick_task_not_started ord Δ e p t (u.proc p) hst0] at hp
                  cases hi : (u.proc p).initial with
                  | none => simp [hi] at hp
                  | some v =>
                    simp only [hi] at hp; split_ifs at hp with h4
                    · exact hnot_fd ⟨h1.1, h1.2, h4.1, h4.2.1, h4.2.2.1, h4.2.2.2, by simp [hi]⟩
                    · have hbd : pkt.pkt.body = _ := ((mem_broadcastOthers_iff ord p _ _).mp hp).2
                      rw [hb] at hbd; cases hbd
                · rw [fastOnTick_of_not_start isObj ord Δ e p t (u.proc p) h1] at hp
                  split_ifs at hp
                  · rcases List.mem_append.mp hp with ha | hb'
                    · have hbd : pkt.pkt.body = _ := ((mem_broadcastOthers_iff ord p _ _).mp ha).2
                      rw [hb] at hbd; cases hbd
                    · have hbd : pkt.pkt.body = _ := (mem_broadcastAll_iff ord _ _).mp hb'
                      rw [hb] at hbd; cases hbd
                  · have hbd : pkt.pkt.body = _ := ((mem_broadcastOthers_iff ord p _ _).mp hp).2
                    rw [hb] at hbd; cases hbd
                  · cases hp
            · have hdv : (fastOnTick isObj ord Δ e p t (u.proc p)).decideVal = none := by
                by_cases h1 : (!isObj) = true ∧ (!(u.proc p).started) = true
                · have hobj : isObj = false := by cases isObj <;> simp at h1 ⊢
                  have hst0 : (u.proc p).started = false := by
                    cases h : (u.proc p).started <;> simp [h] at h1 ⊢
                  subst hobj
                  rw [fastOnTick_task_not_started ord Δ e p t (u.proc p) hst0]
                  cases hi : (u.proc p).initial with
                  | none => rfl
                  | some v =>
                    split_ifs with h4
                    · exact False.elim
                        (hnot_fd ⟨h1.1, h1.2, h4.1, h4.2.1, h4.2.2.1, h4.2.2.2, by simp [hi]⟩)
                    · rfl
                · rw [fastOnTick_of_not_start isObj ord Δ e p t (u.proc p) h1]; split_ifs <;> rfl
              simp [stepProto_tick, hds, hdv]
            · intro q
              by_cases hqp : q = p
              · subst hqp
                have hd : (fastOnTick isObj ord Δ e q t (u.proc q)).nextState.decided = none := by
                  by_cases h1 : (!isObj) = true ∧ (!(u.proc q).started) = true
                  · have hobj : isObj = false := by cases isObj <;> simp at h1 ⊢
                    have hst0 : (u.proc q).started = false := by
                      cases h : (u.proc q).started <;> simp [h] at h1 ⊢
                    subst hobj
                    rw [fastOnTick_task_not_started ord Δ e q t (u.proc q) hst0]
                    cases hi : (u.proc q).initial with
                    | none => exact hnd q
                    | some v =>
                      split_ifs with h4
                      · exact False.elim
                          (hnot_fd ⟨h1.1, h1.2, h4.1, h4.2.1, h4.2.2.1, h4.2.2.2, by simp [hi]⟩)
                      · exact hnd q
                  · rw [fastOnTick_of_not_start isObj ord Δ e q t (u.proc q) h1]
                    split_ifs <;> exact hnd q
                simpa [stepProto_tick] using hd
              · simp [stepProto_tick, hqp, hnd q]
          | propose p t v =>
            have hnot_fd : ¬ ((u.proc p).val.isNone = true ∧ (u.proc p).bal = 0 ∧
                (u.proc p).decided.isNone = true ∧ Fintype.card P - e ≤ 1) := fun hc =>
              hno_fc p v (by simp [fastChosen_iff, stepProto_propose, hc])
            refine ⟨fun w ⟨pkt, hm, hb⟩ => ?_, ?_, ?_⟩
            · rcases List.mem_append.mp hm with ho | hn
              · exact hnsd w ⟨pkt, ho, hb⟩
              · obtain ⟨_, _, hp⟩ := mem_mkTimedPackets_iff.mp hn
                cases hv : (u.proc p).val with
                | none =>
                  rw [fastOnPropose_of_val_none ord e p t v (u.proc p) hv] at hp
                  split_ifs at hp with h2
                  · exact hnot_fd ⟨by simp [hv], h2.1, h2.2.1, h2.2.2⟩
                  · rcases List.mem_append.mp hp with ha | hb'
                    · have hbd : pkt.pkt.body = _ := ((mem_broadcastOthers_iff ord p _ _).mp ha).2
                      rw [hb] at hbd; cases hbd
                    · have hbd : pkt.pkt.body = _ := ((mem_broadcastOthers_iff ord p _ _).mp hb').2
                      rw [hb] at hbd; cases hbd
                | some v0 =>
                  rw [fastOnPropose_of_val_some ord e p t v v0 (u.proc p) hv] at hp
                  have hbd : pkt.pkt.body = _ := ((mem_broadcastOthers_iff ord p _ _).mp hp).2
                  rw [hb] at hbd; cases hbd
            · have hdv : (fastOnPropose ord e p t v (u.proc p)).decideVal = none := by
                cases hv : (u.proc p).val with
                | none =>
                  rw [fastOnPropose_of_val_none ord e p t v (u.proc p) hv]
                  split_ifs with h2
                  · exact False.elim (hnot_fd ⟨by simp [hv], h2.1, h2.2.1, h2.2.2⟩)
                  · rfl
                | some v0 =>
                  rw [fastOnPropose_of_val_some ord e p t v v0 (u.proc p) hv]; exact hnd p
              simp [stepProto_propose, hds, hdv]
            · intro q
              by_cases hqp : q = p
              · subst hqp
                have hd : (fastOnPropose ord e q t v (u.proc q)).nextState.decided = none := by
                  cases hv : (u.proc q).val with
                  | none =>
                    rw [fastOnPropose_of_val_none ord e q t v (u.proc q) hv]
                    split_ifs with h2
                    · exact False.elim (hnot_fd ⟨by simp [hv], h2.1, h2.2.1, h2.2.2⟩)
                    · exact hnd q
                  | some v0 =>
                    rw [fastOnPropose_of_val_some ord e q t v v0 (u.proc q) hv]; exact hnd q
                simpa [stepProto_propose] using hd
              · simp [stepProto_propose, hqp, hnd q]
          | recv p t src msg =>
            obtain ⟨pkt_in, hpkt_mem, hpkt_src, _, hpkt_body⟩ := htr_u.1
            cases msg with
            | decide v => exact False.elim (hnsd v ⟨pkt_in, hpkt_mem, hpkt_body⟩)
            | twoB b v =>
              set st := u.proc p
              let twoBs' : ℕ → V → P → Bool := fun b' v' q =>
                if b' = b ∧ v' = v ∧ q = src then true else st.twoBs b' v' q
              let st1 : FastLocalState P V := { st with twoBs := twoBs' }
              let voters := twoBVoters st1 b v
              have hnot_trig : ¬ (st.decided.isNone = true ∧
                  ((b = 0 ∧ st.bal = 0 ∧ st.initial = some v ∧
                    Fintype.card P - e ≤ (insert p voters).card ∧
                    (st.val = none ∨ st.val = some v)) ∨
                   (0 < b ∧ Fintype.card P - f ≤ voters.card))) := by
                rintro ⟨h1, hf_c | hs_c⟩
                · obtain ⟨rfl, h2, h3, h4, h5⟩ := hf_c
                  apply hno_fc p v
                  rw [fastChosen_iff, stepProto_recv]; dsimp only []; rw [applyProtoOut_fastDecided]
                  have heq_ite : (if st.decided.isNone = true ∧ st.bal = 0 ∧ st.initial = some v ∧
                      Fintype.card P - e ≤ (insert p (twoBVoters { st with twoBs := fun b' w r =>
                        if b' = 0 ∧ w = v ∧ r = src then true else st.twoBs b' w r } 0 v)).card ∧
                      (st.val = none ∨ st.val = some v) then some v else none) = some v :=
                    ite_eq_left_iff.mpr fun hn => False.elim (hn ⟨h1, h2, h3, h4, h5⟩)
                  dsimp only [st] at heq_ite
                  simp only []
                  rw [heq_ite]; simp
                · apply hno_sc b v
                  refine ⟨hs_c.1, hs_c.2.trans (Finset.card_le_card ?_)⟩
                  intro q hq
                  simp only [voters, st1, mem_twoBVoters_iff, twoBs'] at hq
                  simp only [Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq]
                  by_cases hqs : q = src
                  · subst hqs; exact ⟨pkt_in, hpkt_mem, hpkt_src, hpkt_body⟩
                  · have htb : st.twoBs b v q = true := by simpa [hqs] using hq
                    obtain ⟨pkt0, hm0, a1, _, a3⟩ := hinv_u.twoBs_sound p b v q htb
                    exact ⟨pkt0, hm0, a1, a3⟩
              have hstep_2b : fastOnRecv isObj ord f e p t src (.twoB b v) st =
                  { nextState := st1, outgoing := [], decideVal := none } := by
                rw [fastOnRecv_twoB]
                exact ite_eq_right_iff.mpr fun hc => False.elim (hnot_trig hc)
              refine ⟨fun w ⟨pkt, hm, hb⟩ => ?_, ?_, ?_⟩
              · rcases List.mem_append.mp hm with ho | hn
                · exact hnsd w ⟨pkt, ho, hb⟩
                · obtain ⟨_, _, hp⟩ := mem_mkTimedPackets_iff.mp hn
                  rw [hstep_2b] at hp; cases hp
              · simp [stepProto_recv, hds, hstep_2b, st]
              · intro q
                by_cases hqp : q = p
                · subst hqp; simp [stepProto_recv, hstep_2b, st1, st, hnd q]
                · simp [stepProto_recv, hqp, hnd q]
            | heartbeat _ =>
              refine ⟨fun w ⟨pkt, hm, hb⟩ => ?_,
                by simp [stepProto_recv, fastOnRecv_heartbeat, hds],
                fun q => (by
                  by_cases hqp : q = p <;>
                    simp [stepProto_recv, fastOnRecv_heartbeat, hqp, hnd])⟩
              simp only [stepProto_recv, fastOnRecv_heartbeat, applyProtoOut_sent,
                mkTimedPackets_nil, List.append_nil] at hm
              exact hnsd w ⟨pkt, hm, hb⟩
            | wakeup _ =>
              refine ⟨fun w ⟨pkt, hm, hb⟩ => ?_,
                by simp [stepProto_recv, fastOnRecv_wakeup, hds],
                fun q => (by
                  by_cases hqp : q = p <;>
                    simp [stepProto_recv, fastOnRecv_wakeup, hqp, hnd])⟩
              simp only [stepProto_recv, fastOnRecv_wakeup, applyProtoOut_sent,
                mkTimedPackets_nil, List.append_nil] at hm
              exact hnsd w ⟨pkt, hm, hb⟩
            | propose _ | oneA _ | twoA _ =>
              refine ⟨fun w ⟨pkt, hm, hb⟩ => ?_, ?_, ?_⟩
              · rcases List.mem_append.mp hm with ho | hn
                · exact hnsd w ⟨pkt, ho, hb⟩
                · obtain ⟨_, _, hp⟩ := mem_mkTimedPackets_iff.mp hn
                  first
                  | (rw [fastOnRecv_propose] at hp; dsimp only [] at hp)
                  | rw [fastOnRecv_oneA] at hp
                  | rw [fastOnRecv_twoA] at hp
                  split_ifs at hp <;>
                    first
                    | cases hp
                    | (dsimp only [] at hp
                       simp only [List.mem_singleton, Prod.mk.injEq] at hp
                       rw [hb] at hp; cases hp.2)
              · rw [stepProto_recv]; dsimp only []
                first
                | (rw [fastOnRecv_propose]; dsimp only [])
                | rw [fastOnRecv_oneA]
                | rw [fastOnRecv_twoA]
                split_ifs <;> simp [hds]
              · intro q
                by_cases hqp : q = p
                · subst hqp
                  rw [stepProto_recv]; dsimp only []
                  first
                  | (rw [fastOnRecv_propose]; dsimp only [])
                  | rw [fastOnRecv_oneA]
                  | rw [fastOnRecv_twoA]
                  split_ifs <;> simp [hnd q]
                · simp [stepProto_recv, hqp, hnd q]
            | oneB b vb vl pr dc =>
              refine ⟨fun w ⟨pkt, hm, hb⟩ => ?_, ?_, ?_⟩
              · rcases List.mem_append.mp hm with ho | hn
                · exact hnsd w ⟨pkt, ho, hb⟩
                · obtain ⟨_, _, hp⟩ := mem_mkTimedPackets_iff.mp hn
                  rw [fastOnRecv_oneB] at hp; dsimp only [] at hp
                  split_ifs at hp <;>
                    first
                    | cases hp
                    | (split at hp
                       · have hbd : pkt.pkt.body = _ := (mem_broadcastAll_iff ord _ _).mp hp
                         rw [hb] at hbd; cases hbd
                       · cases hp)
              · have hdv : (fastOnRecv isObj ord f e p t src (.oneB b vb vl pr dc)
                    (u.proc p)).decideVal = none := by
                  rw [fastOnRecv_oneB]; dsimp only []
                  split_ifs <;> first | rfl | (split <;> rfl)
                simp [stepProto_recv, hds, hdv]
              · intro q
                by_cases hqp : q = p
                · subst hqp
                  have hd : (fastOnRecv isObj ord f e q t src (.oneB b vb vl pr dc)
                      (u.proc q)).nextState.decided = none := by
                    rw [fastOnRecv_oneB]; dsimp only []
                    split_ifs <;> first | exact hnd q | (split <;> exact hnd q)
                  simpa [stepProto_recv] using hd
                · simp [stepProto_recv, hqp, hnd q]
        exact ih _ hinv_u' htr_u.2 heq hstep_clean.1 hstep_clean.2.1 hstep_clean.2.2
    have hemp := hno_dec u₀ tr hinv0 hv rfl
      (fun _ ⟨_, hm, _⟩ => by rw [hsent0] at hm; cases hm) hdecs0 hdec0
    rw [hemp] at hd₁; cases hd₁

/-- **Lemma 4 (Task Version, `lem:slow-path`, `main.tex:772-813`)**: Along any valid trace of the
consensus task protocol under `2 * e + f ≤ |Π|`, `2 * f + 1 ≤ |Π|`, `e ≤ f`, once `v*` is chosen
at minimum ballot `b*`, every slow `2A(b', v')` at `bStar ≤ b'` carries `v*` and every decision
equals `v*`. -/
theorem fastTask_slowPath_lock {P V : Type*} [Fintype P] [DecidableEq P] [LinearOrder V]
    {ord : P ≃ Fin (Fintype.card P)} {Δ f e : ℕ}
    (hef_n : 2 * e + f ≤ Fintype.card P) (hf : 2 * f + 1 ≤ Fintype.card P) (hef : e ≤ f)
    {I : P → V} {tr : List (ProtoAct P V)}
    (hv : ValidTrace false ord Δ f e (protoInitTask I) tr)
    {bStar : ℕ} {vStar : V}
    (hch : ChosenAt f (runTrace false ord Δ f e (protoInitTask I) tr) bStar vStar)
    (hmin : ∀ b w, ChosenAt f (runTrace false ord Δ f e (protoInitTask I) tr) b w → bStar ≤ b) :
    (∀ b' v', bStar ≤ b' → SentTwoA (runTrace false ord Δ f e (protoInitTask I) tr) b' v' →
      v' = vStar) ∧
    (∀ q w, (q, w) ∈ (runTrace false ord Δ f e (protoInitTask I) tr).decisions → w = vStar) :=
  (proto_lock_agreement (by simpa using hef_n) hf hef (stateInv_init_task ord f e I)
    rfl rfl (fun _ => rfl) hv).1 bStar vStar hch hmin

/-- **Lemma 4 (Object Version, `lem:slow-path`, `main.tex:772-813`)**: Same slow-path lock for the
consensus object protocol under `2 * e + f - 1 ≤ |Π|`, `2 * f + 1 ≤ |Π|`, `e ≤ f`. -/
theorem fastObject_slowPath_lock {P V : Type*} [Fintype P] [DecidableEq P] [LinearOrder V]
    {ord : P ≃ Fin (Fintype.card P)} {Δ f e : ℕ}
    (hef_n : 2 * e + f - 1 ≤ Fintype.card P) (hf : 2 * f + 1 ≤ Fintype.card P) (hef : e ≤ f)
    {tr : List (ProtoAct P V)}
    (hv : ValidTrace true ord Δ f e protoInitObj tr)
    {bStar : ℕ} {vStar : V}
    (hch : ChosenAt f (runTrace true ord Δ f e protoInitObj tr) bStar vStar)
    (hmin : ∀ b w, ChosenAt f (runTrace true ord Δ f e protoInitObj tr) b w → bStar ≤ b) :
    (∀ b' v', bStar ≤ b' → SentTwoA (runTrace true ord Δ f e protoInitObj tr) b' v' →
      v' = vStar) ∧
    (∀ q w, (q, w) ∈ (runTrace true ord Δ f e protoInitObj tr).decisions → w = vStar) :=
  (proto_lock_agreement (by simpa using hef_n) hf hef (stateInv_init_obj ord f e)
    rfl rfl (fun _ => rfl) hv).1 bStar vStar hch hmin

/-- **Validity for `fastTaskProtocol`**: every decided value in any valid run is an initial input
`r.inp q`. -/
theorem fastTask_validity {P V : Type*} [Fintype P] [DecidableEq P] [LinearOrder V]
    (ord : P ≃ Fin (Fintype.card P)) (Δ f e : ℕ)
    {r : TaskRun P V} (hval : r.Valid (fastTaskProtocol ord Δ f e) Δ f)
    (t : ℕ) (p : P) (v : V)
    (hdec : (p, v) ∈ (r.stateAfter (fastTaskProtocol ord Δ f e) t).decisions) :
    ∃ q, r.inp q = v := by
  obtain ⟨tr, htr, _, _, hdecs⟩ := taskRun_to_validTrace ord Δ f e hval (t + 1)
  have hinv := stateInv_trace (stateInv_init_task ord f e r.inp) htr
  have hmem : (p, v) ∈ (runTrace false ord Δ f e (protoInitTask r.inp) tr).decisions := by
    rw [hdecs]; exact hdec
  obtain ⟨q, hq⟩ := (hinv.decisions_sound p v hmem).1
  -- In task traces (`isObj = false`), `proposed` never changes from `some (r.inp _)`.
  have hprop_eq : ∀ (u : ProtoState P V) (tr' : List (ProtoAct P V)),
      ValidTrace false ord Δ f e u tr' →
      (runTrace false ord Δ f e u tr').proposed = u.proposed := by
    intro u tr'
    induction tr' generalizing u with
    | nil => intro _; rfl
    | cons a rest ih =>
      intro hv'
      have hstep : (stepProto false ord Δ f e u a).proposed = u.proposed := by
        cases a with
        | tick _ _ | recv _ _ _ _ => rfl
        | propose _ _ _ => exact False.elim (Bool.false_ne_true hv'.1.1)
      exact (ih _ hv'.2).trans hstep
  rw [hprop_eq _ tr htr] at hq
  exact ⟨q, Option.some.inj hq⟩

/-- **Agreement for `fastTaskProtocol`**: under `2 * e + f ≤ |Π|`, `2 * f + 1 ≤ |Π|`, `e ≤ f`,
no two decisions in any valid run differ. -/
theorem fastTask_agreement {P V : Type*} [Fintype P] [DecidableEq P] [LinearOrder V]
    {ord : P ≃ Fin (Fintype.card P)} {Δ f e : ℕ}
    (hef_n : 2 * e + f ≤ Fintype.card P) (hf : 2 * f + 1 ≤ Fintype.card P) (hef : e ≤ f)
    {r : TaskRun P V} (hval : r.Valid (fastTaskProtocol ord Δ f e) Δ f)
    (t : ℕ) (p₁ p₂ : P) (v₁ v₂ : V)
    (h1 : (p₁, v₁) ∈ (r.stateAfter (fastTaskProtocol ord Δ f e) t).decisions)
    (h2 : (p₂, v₂) ∈ (r.stateAfter (fastTaskProtocol ord Δ f e) t).decisions) :
    v₁ = v₂ := by
  obtain ⟨tr, htr, _, _, hdecs⟩ := taskRun_to_validTrace ord Δ f e hval (t + 1)
  exact (proto_lock_agreement (by simpa using hef_n) hf hef (stateInv_init_task ord f e r.inp)
    rfl rfl (fun _ => rfl) htr).2 p₁ p₂ v₁ v₂ (hdecs ▸ h1) (hdecs ▸ h2)


end Papers.arxiv_2505_03627
