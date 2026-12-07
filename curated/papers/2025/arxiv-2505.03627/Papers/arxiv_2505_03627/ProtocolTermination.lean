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

public import Papers.arxiv_2505_03627.ProtocolTerminationCore

/-!
# Slow-Path Termination of `fastTaskProtocol` and `fastObjectProtocol`

Specializes the unified slow-path convergence theorem `liveRun_termination` to prove
`TaskProtocol.IsFResilient.termination` (`fastTask_termination`) and
`ObjectProtocol.IsFResilient.termination` (`fastObject_termination`).

## Main results

* `fastTask_termination`: every correct process eventually decides in every valid run of
  `fastTaskProtocol` with `0 < Δ` and `2 * f + 1 ≤ |Π|`.
* `fastObject_termination`: every correct process that invokes `propose` eventually returns a
  decision in every valid run of `fastObjectProtocol` with `0 < Δ` and `2 * f + 1 ≤ |Π|`.
-/

public section

namespace Papers.arxiv_2505_03627

/-! ### Part 5: Concrete Task & Object Termination Theorems -/

/-- Task-state invariant: whenever `proc q` has `decided = some w`, `(q, w) ∈ ts.decisions`. -/
theorem fastTask_decided_mem_decisions {P V : Type*} [Fintype P] [DecidableEq P] [LinearOrder V]
    (ord : P ≃ Fin (Fintype.card P)) (Δ f e : ℕ) (r : TaskRun P V) (T : ℕ) :
    ∀ q w, ((r.stateBefore (fastTaskProtocol ord Δ f e) T).proc q).decided = some w →
      (q, w) ∈ (r.stateBefore (fastTaskProtocol ord Δ f e) T).decisions := by
  let π := fastTaskProtocol (V := V) ord Δ f e
  have hstep : ∀ k (ts : TaskState P (FastLocalState P V) (FastMsg P V) V) (a : TaskAction P),
      (∀ q w, (ts.proc q).decided = some w → (q, w) ∈ ts.decisions) →
      ∀ q w, ((π.stepAction k ts a).proc q).decided = some w →
        (q, w) ∈ (π.stepAction k ts a).decisions := by
    intro k ts a hinv q w hdec
    have hlift : (ts.proc q).decided = some w → (q, w) ∈ (π.stepAction k ts a).decisions :=
      fun h0 => (π.stepAction_decisions_prefix k ts a).subset (hinv q w h0)
    have happly : ∀ (p : P) (out : StepOut P (FastLocalState P V) (FastMsg P V) V),
        (q, w) ∈ ts.decisions → (q, w) ∈ (ts.applyOut p k out).decisions := by
      intro p out hm
      rw [TaskState.applyOut_decisions]
      cases out.decideVal <;> simp [hm]
    cases a with
    | crash _ => exact hlift hdec
    | tick p =>
      by_cases hqp : q = p
      · subst hqp
        rw [TaskProtocol.stepAction_tick] at hdec ⊢
        change ((ts.applyOut q k (fastOnTick false ord Δ e q k (ts.proc q))).proc q).decided =
            some w at hdec
        change (q, w) ∈
            (ts.applyOut q k (fastOnTick false ord Δ e q k (ts.proc q))).decisions
        by_cases hst0 : (!(ts.proc q).started) = true
        · have hstf : (ts.proc q).started = false := by
            cases h : (ts.proc q).started <;> simp [h] at hst0 ⊢
          cases hi : (ts.proc q).initial with
          | none =>
            have h0 : (ts.proc q).decided = some w := by
              simp only [TaskState.applyOut_proc, ite_true] at hdec
              rw [fastOnTick_task_not_started ord Δ e q k (ts.proc q) hstf] at hdec
              dsimp only [] at hdec; rw [hi] at hdec; exact hdec
            exact happly q _ (hinv q w h0)
          | some v0 =>
            by_cases hfc : (ts.proc q).bal = 0 ∧ (ts.proc q).val.isNone = true ∧
                (ts.proc q).decided.isNone = true ∧ Fintype.card P - e ≤ 1
            · let st0 := ts.proc q
              let st1 : FastLocalState P V :=
                { st0 with started := true, val := some v0, decided := some v0 }
              have hout : fastOnTick false ord Δ e q k st0 =
                  { nextState := st1
                    outgoing := broadcastOthers ord q (.propose v0) ++
                      broadcastOthers ord q (.decide v0)
                    decideVal := some v0 } := by
                rw [fastOnTick_task_not_started ord Δ e q k st0 hstf]
                dsimp only []
                simp only [hi, hfc.1, hfc.2.1, hfc.2.2.1, hfc.2.2.2, and_self, ↓reduceIte,
                  st0, st1]
              rw [hout] at hdec ⊢
              simp only [TaskState.applyOut_proc, TaskState.applyOut_decisions, ite_true, st1,
                Option.some.injEq] at hdec ⊢
              subst hdec; simp
            · have h0 : (ts.proc q).decided = some w := by
                have heq : (fastOnTick false ord Δ e q k (ts.proc q)).nextState.decided =
                    (ts.proc q).decided := by
                  rw [fastOnTick_task_not_started ord Δ e q k (ts.proc q) hstf]
                  dsimp only []; simp only [hi, hfc, ↓reduceIte]
                simp only [TaskState.applyOut_proc, ite_true, heq] at hdec; exact hdec
              exact happly q _ (hinv q w h0)
        · have h0 : (ts.proc q).decided = some w := by
            have heq : (fastOnTick false ord Δ e q k (ts.proc q)).nextState.decided =
                (ts.proc q).decided := by
              rw [fastOnTick_of_not_start _ _ _ _ _ _ _ (fun h => hst0 h.2)]
              split_ifs <;> rfl
            simp only [TaskState.applyOut_proc, ite_true, heq] at hdec; exact hdec
          exact happly q _ (hinv q w h0)
      · simp only [TaskProtocol.stepAction_tick, TaskState.applyOut_proc, hqp, ↓reduceIte] at hdec
        exact hlift hdec
    | deliver id =>
      cases hget : ts.sent[id]? with
      | none =>
        rw [TaskProtocol.stepAction_deliver_none π hget] at hdec
        exact hlift hdec
      | some pkt0 =>
        rw [TaskProtocol.stepAction_deliver_some π hget] at hdec ⊢
        have happlyD : ∀ (out : StepOut P (FastLocalState P V) (FastMsg P V) V),
            (q, w) ∈ ts.decisions →
            (q, w) ∈ ({ ts with delivered := insert id ts.delivered }.applyOut
              pkt0.pkt.dest k out).decisions := by
          intro out hm; rw [TaskState.applyOut_decisions]; cases out.decideVal <;> simp [hm]
        by_cases hqd : q = pkt0.pkt.dest
        · subst hqd
          simp only [TaskState.applyOut_proc, ite_true] at hdec
          change (fastOnRecv false ord f e pkt0.pkt.dest k pkt0.pkt.src pkt0.pkt.body
            (ts.proc pkt0.pkt.dest)).nextState.decided = some w at hdec
          change (pkt0.pkt.dest, w) ∈
            ({ ts with delivered := insert id ts.delivered }.applyOut pkt0.pkt.dest k
              (fastOnRecv false ord f e pkt0.pkt.dest k pkt0.pkt.src pkt0.pkt.body
                (ts.proc pkt0.pkt.dest))).decisions
          cases hbd : pkt0.pkt.body with
          | propose _ | oneA _ | twoA _ _ =>
            rw [hbd] at hdec
            first
            | (rw [fastOnRecv_propose] at hdec; dsimp only [] at hdec)
            | rw [fastOnRecv_oneA] at hdec
            | rw [fastOnRecv_twoA] at hdec
            split_ifs at hdec <;> exact happlyD _ (hinv pkt0.pkt.dest w hdec)
          | heartbeat _ | wakeup _ =>
            rw [hbd] at hdec; exact happlyD _ (hinv pkt0.pkt.dest w hdec)
          | oneB _ _ _ _ _ =>
            rw [hbd, fastOnRecv_oneB] at hdec; dsimp only [] at hdec
            split_ifs at hdec <;>
              first
              | exact happlyD _ (hinv pkt0.pkt.dest w hdec)
              | (split at hdec <;> exact happlyD _ (hinv pkt0.pkt.dest w hdec))
          | twoB b v0 =>
            rw [hbd, fastOnRecv_twoB] at hdec; dsimp only [] at hdec
            split_ifs at hdec with htr
            · injection hdec with hw; subst hw
              have hdval : (fastOnRecv false ord f e pkt0.pkt.dest k pkt0.pkt.src
                  (.twoB b v0) (ts.proc pkt0.pkt.dest)).decideVal = some v0 := by
                rw [fastOnRecv_twoB]; dsimp only []; split_ifs; rfl
              rw [TaskState.applyOut_decisions, hdval]; simp
            · exact happlyD _ (hinv pkt0.pkt.dest w hdec)
          | decide v0 =>
            rw [hbd, fastOnRecv_decide] at hdec
            split_ifs at hdec with htr
            · injection hdec with hw; subst hw
              have hdval : (fastOnRecv false ord f e pkt0.pkt.dest k pkt0.pkt.src
                  (.decide v0) (ts.proc pkt0.pkt.dest)).decideVal = some v0 := by
                rw [fastOnRecv_decide]; split_ifs; rfl
              rw [TaskState.applyOut_decisions, hdval]; simp
            · exact happlyD _ (hinv pkt0.pkt.dest w hdec)
        · simp only [TaskState.applyOut_proc, hqd, ↓reduceIte] at hdec
          exact happlyD _ (hinv q w hdec)
  induction T with
  | zero => intro q w h; cases h
  | succ k ih =>
    have hlist : ∀ (acts : List (TaskAction P))
        (ts : TaskState P (FastLocalState P V) (FastMsg P V) V),
        (∀ q w, (ts.proc q).decided = some w → (q, w) ∈ ts.decisions) →
        ∀ q w, ((π.stepList k ts acts).proc q).decided = some w →
          (q, w) ∈ (π.stepList k ts acts).decisions := by
      intro acts; induction acts with
      | nil => intro _ h; exact h
      | cons a rest iha => intro ts h; exact iha _ (hstep k ts a h)
    exact hlist (r.events k) _ ih

/-- **Termination of `fastTaskProtocol`** (`main.tex:724-760`): in every valid partially
synchronous run with `0 < Δ` and `2 * f + 1 ≤ |Π|`, every correct process eventually decides. -/
theorem fastTask_termination {P V : Type*} [Fintype P] [DecidableEq P] [LinearOrder V]
    {ord : P ≃ Fin (Fintype.card P)} {Δ f e : ℕ}
    (hΔ : 0 < Δ) (hf : 2 * f + 1 ≤ Fintype.card P)
    {r : TaskRun P V} (hval : r.Valid (fastTaskProtocol ord Δ f e) Δ f)
    {p : P} (hp : p ∈ r.Correct (fastTaskProtocol ord Δ f e)) :
    ∃ t v, (p, v) ∈ (r.stateAfter (fastTaskProtocol ord Δ f e) t).decisions := by
  let π := fastTaskProtocol (V := V) ord Δ f e
  let L := liveRunOfTask ord Δ f e r
  have hLval := liveRunOfTask_valid ord Δ f e hval
  have hpL : p ∈ L.Correct false ord Δ f e := by
    intro t
    have h0 := (TaskRun.mem_correct_iff π r p).mp hp t
    rw [LiveRun.stateAfter_eq, (liveRunOfTask_stateBefore ord Δ f e r (t + 1)).2.2.2]; exact h0
  have hfb : ∀ ℓ ∈ L.Correct false ord Δ f e, ∃ T_w, ∀ t, T_w ≤ t →
      ((L.stateBefore false ord Δ f e t).proc ℓ).initial.isSome = true := by
    intro ℓ _
    refine ⟨0, fun t _ =>
      (liveRun_local_mono false ord Δ f e L (Nat.zero_le t) ℓ).2.2.2.2.1 ?_⟩
    rfl
  obtain ⟨t, v, hdec⟩ := liveRun_termination hΔ hf hLval hfb p hpL
  have hdec_t : ((r.stateBefore π t).proc p).decided = some v := by
    rw [← (liveRunOfTask_stateBefore ord Δ f e r t).1]; exact hdec
  have hmem := fastTask_decided_mem_decisions ord Δ f e r t p v hdec_t
  exact ⟨t, v, (π.stepList_decisions_prefix t _ _).subset hmem⟩

/-- Object-state invariant linking `proposed`, `wakeup` dissemination, `decided → val`, and
`decided ∧ proposed → returned`. -/
theorem fastObject_state_liveness_inv {P V : Type*} [Fintype P] [DecidableEq P] [LinearOrder V]
    (ord : P ≃ Fin (Fintype.card P)) (Δ f e : ℕ) (r : ObjectRun P V) (T : ℕ) :
    let os := r.stateBefore (fastObjectProtocol ord Δ f e) T
    (∀ q, (os.proc q).decided.isSome = true → (os.proc q).val.isSome = true) ∧
    (∀ q, (os.proposed q).isSome = true → (os.proc q).decided.isSome = true →
      (os.returned q).isSome = true) ∧
    (∀ q v, os.proposed q = some v →
      (os.proc q).knownVal.isSome = true ∧
      ∀ p, p ≠ q → ∃ pkt ∈ os.sent, pkt.pkt.src = q ∧ pkt.pkt.dest = p ∧
        pkt.pkt.body = .wakeup v) := by
  let π := fastObjectProtocol (V := V) ord Δ f e
  have hret_mono : ∀ k (os : ObjectState P (FastLocalState P V) (FastMsg P V) V)
      (a : ObjectAction P V) q,
      (os.returned q).isSome = true → ((π.stepAction k os a).returned q).isSome = true := by
    intro k os a q hret
    cases hr : os.returned q with
    | none => simp [hr] at hret
    | some w =>
      cases a with
      | crash _ => rw [ObjectProtocol.stepAction_crash]; simp [hr]
      | tick p =>
        rw [ObjectProtocol.stepAction_tick, ObjectState.applyOut_returned]
        by_cases hqp : q = p
        · subst hqp; cases os.proposed q <;> cases (π.onTick q k (os.proc q)).decideVal <;>
            simp [hr]
        · simp [hqp, hr]
      | propose p v =>
        rw [ObjectProtocol.stepAction_propose, ObjectState.applyOut_returned]
        by_cases hqp : q = p
        · subst hqp; cases (π.onPropose q k v (os.proc q)).decideVal <;> simp [hr]
        · simp [hqp, hr]
      | deliver id =>
        cases hget : os.sent[id]? with
        | none => rw [ObjectProtocol.stepAction_deliver_none π hget]; simp [hr]
        | some pkt =>
          rw [ObjectProtocol.stepAction_deliver_some π hget, ObjectState.applyOut_returned]
          by_cases hqd : q = pkt.pkt.dest
          · subst hqd; cases os.proposed pkt.pkt.dest <;>
              cases (π.onRecv pkt.pkt.dest k pkt.pkt.src pkt.pkt.body
                (os.proc pkt.pkt.dest)).decideVal <;> simp [hr]
          · simp [hqd, hr]
  have hstep :
      ∀ k (os : ObjectState P (FastLocalState P V) (FastMsg P V) V) (a : ObjectAction P V),
      ((∀ q, (os.proc q).decided.isSome = true → (os.proc q).val.isSome = true) ∧
       (∀ q, (os.proposed q).isSome = true → (os.proc q).decided.isSome = true →
         (os.returned q).isSome = true) ∧
       (∀ q v, os.proposed q = some v → (os.proc q).knownVal.isSome = true ∧
         ∀ p, p ≠ q → ∃ pkt ∈ os.sent, pkt.pkt.src = q ∧ pkt.pkt.dest = p ∧
           pkt.pkt.body = .wakeup v)) →
      let os' := π.stepAction k os a
      (∀ q, (os'.proc q).decided.isSome = true → (os'.proc q).val.isSome = true) ∧
      (∀ q, (os'.proposed q).isSome = true → (os'.proc q).decided.isSome = true →
        (os'.returned q).isSome = true) ∧
      (∀ q v, os'.proposed q = some v → (os'.proc q).knownVal.isSome = true ∧
        ∀ p, p ≠ q → ∃ pkt ∈ os'.sent, pkt.pkt.src = q ∧ pkt.pkt.dest = p ∧
          pkt.pkt.body = .wakeup v) := by
    intro k os a ⟨h1, h2, h3⟩
    refine ⟨?_, ?_, ?_⟩
    · -- `decided.isSome → val.isSome`
      intro q hd
      cases a with
      | crash _ => exact h1 q hd
      | tick p =>
        by_cases hqp : q = p
        · subst hqp
          have heq : (fastOnTick true ord Δ e q k (os.proc q)).nextState = os.proc q := by
            rw [fastOnTick_true]; split_ifs <;> rfl
          simp only [ObjectProtocol.stepAction_tick, ObjectState.applyOut_proc, ite_true] at hd ⊢
          change (fastOnTick true ord Δ e q k (os.proc q)).nextState.decided.isSome = true at hd
          change (fastOnTick true ord Δ e q k (os.proc q)).nextState.val.isSome = true
          rw [heq] at hd ⊢; exact h1 q hd
        · simp only [ObjectProtocol.stepAction_tick, ObjectState.applyOut_proc, hqp,
            ↓reduceIte] at hd ⊢
          exact h1 q hd
      | propose p v =>
        by_cases hqp : q = p
        · subst hqp
          simp only [ObjectProtocol.stepAction_propose, ObjectState.applyOut_proc, ite_true] at hd ⊢
          change (fastOnPropose ord e q k v (os.proc q)).nextState.decided.isSome = true at hd
          change (fastOnPropose ord e q k v (os.proc q)).nextState.val.isSome = true
          cases hv : (os.proc q).val with
          | none =>
            rw [fastOnPropose_of_val_none _ _ _ _ _ _ hv] at hd ⊢
            split_ifs at hd ⊢
            · rfl
            · exact h1 q hd
          | some u =>
            rw [fastOnPropose_of_val_some _ _ _ _ _ u _ hv] at hd ⊢
            exact h1 q hd
        · simp only [ObjectProtocol.stepAction_propose, ObjectState.applyOut_proc, hqp,
            ↓reduceIte] at hd ⊢
          exact h1 q hd
      | deliver id =>
        cases hget : os.sent[id]? with
        | none =>
          rw [ObjectProtocol.stepAction_deliver_none π hget] at hd ⊢
          exact h1 q hd
        | some pkt0 =>
          rw [ObjectProtocol.stepAction_deliver_some π hget] at hd ⊢
          by_cases hqd : q = pkt0.pkt.dest
          · subst hqd
            simp only [ObjectState.applyOut_proc, ite_true] at hd ⊢
            change (fastOnRecv true ord f e pkt0.pkt.dest k pkt0.pkt.src pkt0.pkt.body
              (os.proc pkt0.pkt.dest)).nextState.decided.isSome = true at hd
            change (fastOnRecv true ord f e pkt0.pkt.dest k pkt0.pkt.src pkt0.pkt.body
              (os.proc pkt0.pkt.dest)).nextState.val.isSome = true
            cases hbd : pkt0.pkt.body with
            | propose v =>
              rw [hbd] at hd; rw [fastOnRecv_propose] at hd ⊢; dsimp only [] at hd ⊢
              split_ifs at hd ⊢ <;> first | rfl | exact h1 pkt0.pkt.dest hd
            | twoB b v =>
              rw [hbd] at hd; rw [fastOnRecv_twoB] at hd ⊢; dsimp only [] at hd ⊢
              split_ifs at hd ⊢
              · rfl
              · exact h1 pkt0.pkt.dest hd
            | decide v =>
              rw [hbd] at hd; rw [fastOnRecv_decide] at hd ⊢
              split_ifs at hd ⊢
              · rfl
              · exact h1 pkt0.pkt.dest hd
            | oneA b =>
              rw [hbd] at hd; rw [fastOnRecv_oneA] at hd ⊢
              split_ifs at hd ⊢ <;> exact h1 pkt0.pkt.dest hd
            | oneB b vb vl pr dc =>
              rw [hbd] at hd
              have hsame_dec : (fastOnRecv true ord f e pkt0.pkt.dest k pkt0.pkt.src
                  (.oneB b vb vl pr dc) (os.proc pkt0.pkt.dest)).nextState.decided =
                  (os.proc pkt0.pkt.dest).decided := by
                rw [fastOnRecv_oneB]; dsimp only []; split_ifs <;> first | rfl | (split <;> rfl)
              have hsame_val : (fastOnRecv true ord f e pkt0.pkt.dest k pkt0.pkt.src
                  (.oneB b vb vl pr dc) (os.proc pkt0.pkt.dest)).nextState.val =
                  (os.proc pkt0.pkt.dest).val := by
                rw [fastOnRecv_oneB]; dsimp only []; split_ifs <;> first | rfl | (split <;> rfl)
              rw [hsame_dec] at hd; rw [hsame_val]; exact h1 pkt0.pkt.dest hd
            | twoA b v =>
              rw [hbd] at hd; rw [fastOnRecv_twoA] at hd ⊢
              split_ifs at hd ⊢
              · rfl
              · exact h1 pkt0.pkt.dest hd
            | heartbeat _ =>
              rw [hbd] at hd; rw [fastOnRecv_heartbeat] at hd ⊢; exact h1 pkt0.pkt.dest hd
            | wakeup _ =>
              rw [hbd] at hd; rw [fastOnRecv_wakeup] at hd ⊢; exact h1 pkt0.pkt.dest hd
          · simp only [ObjectState.applyOut_proc, hqd, ↓reduceIte] at hd ⊢
            exact h1 q hd
    · -- `proposed.isSome → decided.isSome → returned.isSome`
      intro q hpr hd
      cases a with
      | crash _ => exact h2 q hpr hd
      | tick p =>
        by_cases hqp : q = p
        · subst hqp
          have heq : (fastOnTick true ord Δ e q k (os.proc q)).nextState = os.proc q := by
            rw [fastOnTick_true]; split_ifs <;> rfl
          simp only [ObjectProtocol.stepAction_tick, ObjectState.applyOut_proc, ite_true] at hd
          change (fastOnTick true ord Δ e q k (os.proc q)).nextState.decided.isSome = true at hd
          rw [heq] at hd
          exact hret_mono k os (.tick q) q (h2 q hpr hd)
        · simp only [ObjectProtocol.stepAction_tick, ObjectState.applyOut_proc, hqp,
            ↓reduceIte] at hd
          exact hret_mono k os (.tick p) q (h2 q hpr hd)
      | propose p v =>
        by_cases hqp : q = p
        · subst hqp
          simp only [ObjectProtocol.stepAction_propose, ObjectState.applyOut_proc, ite_true,
            π, fastObjectProtocol_onPropose] at hd
          simp only [ObjectProtocol.stepAction_propose, ObjectState.applyOut_returned, ite_true,
            π, fastObjectProtocol_onPropose]
          cases hr0 : os.returned q with
          | some w => simp
          | none =>
            cases hv : (os.proc q).val with
            | none =>
              rw [fastOnPropose_of_val_none _ _ _ _ _ _ hv] at hd ⊢
              split_ifs at hd ⊢
              · rfl
              · have hv1 := h1 q hd; rw [hv] at hv1; cases hv1
            | some u =>
              rw [fastOnPropose_of_val_some _ _ _ _ _ u _ hv] at hd ⊢
              cases hd0 : (os.proc q).decided with
              | none => simp [hd0] at hd
              | some w => simp
        · simp only [ObjectProtocol.stepAction_propose, ObjectState.applyOut_proposed, hqp,
            ↓reduceIte] at hpr
          simp only [ObjectProtocol.stepAction_propose, ObjectState.applyOut_proc, hqp,
            ↓reduceIte] at hd
          exact hret_mono k os (.propose p v) q (h2 q hpr hd)
      | deliver id =>
        cases hget : os.sent[id]? with
        | none =>
          rw [ObjectProtocol.stepAction_deliver_none π hget] at hpr hd ⊢
          exact h2 q hpr hd
        | some pkt0 =>
          rw [ObjectProtocol.stepAction_deliver_some π hget] at hpr hd ⊢
          by_cases hqd : q = pkt0.pkt.dest
          · subst hqd
            rw [ObjectState.applyOut_proposed] at hpr
            simp only [ObjectState.applyOut_proc, ite_true, π, fastObjectProtocol_onRecv] at hd
            simp only [ObjectState.applyOut_returned, ite_true, π, fastObjectProtocol_onRecv]
            cases hpr0 : os.proposed pkt0.pkt.dest with
            | none => simp [hpr0] at hpr
            | some vp =>
              cases hr0 : os.returned pkt0.pkt.dest with
              | some wr => simp
              | none =>
                cases hd0 : (os.proc pkt0.pkt.dest).decided with
                | some wd =>
                  have hr_some := h2 pkt0.pkt.dest (by simp [hpr0]) (by simp [hd0])
                  simp [hr0] at hr_some
                | none =>
                  cases hbd : pkt0.pkt.body with
                  | propose _ | oneA _ | twoA _ _ =>
                    rw [hbd] at hd
                    first
                    | (rw [fastOnRecv_propose] at hd; dsimp only [] at hd)
                    | rw [fastOnRecv_oneA] at hd
                    | rw [fastOnRecv_twoA] at hd
                    split_ifs at hd <;> simp [hd0] at hd
                  | heartbeat _ =>
                    rw [hbd, fastOnRecv_heartbeat, hd0] at hd; cases hd
                  | wakeup _ =>
                    rw [hbd, fastOnRecv_wakeup, hd0] at hd; cases hd
                  | oneB b vb vl pr dc =>
                    rw [hbd] at hd
                    have hsame_dec : (fastOnRecv true ord f e pkt0.pkt.dest k pkt0.pkt.src
                        (.oneB b vb vl pr dc) (os.proc pkt0.pkt.dest)).nextState.decided =
                        (os.proc pkt0.pkt.dest).decided := by
                      rw [fastOnRecv_oneB]; dsimp only []
                      split_ifs <;> first | rfl | (split <;> rfl)
                    rw [hsame_dec, hd0] at hd; cases hd
                  | twoB b v0 =>
                    rw [hbd, fastOnRecv_twoB] at hd; dsimp only [] at hd
                    split_ifs at hd with htr
                    · have hdval : (fastOnRecv true ord f e pkt0.pkt.dest k pkt0.pkt.src
                          (.twoB b v0) (os.proc pkt0.pkt.dest)).decideVal = some v0 := by
                        rw [fastOnRecv_twoB]; dsimp only []; split_ifs; rfl
                      rw [hdval]; rfl
                    · rw [hd0] at hd; cases hd
                  | decide v0 =>
                    rw [hbd, fastOnRecv_decide] at hd
                    split_ifs at hd with htr
                    · have hdval : (fastOnRecv true ord f e pkt0.pkt.dest k pkt0.pkt.src
                          (.decide v0) (os.proc pkt0.pkt.dest)).decideVal = some v0 := by
                        rw [fastOnRecv_decide]; split_ifs; rfl
                      rw [hdval]; rfl
                    · rw [hd0] at hd; cases hd
          · rw [ObjectState.applyOut_proposed] at hpr
            simp only [ObjectState.applyOut_proc, hqd, ↓reduceIte] at hd
            simp only [ObjectState.applyOut_returned, hqd, ↓reduceIte]
            exact h2 q hpr hd
    · -- `proposed q = some v → knownVal.isSome ∧ ∀ p ≠ q, wakeup v sent`
      intro q v hpr
      have hlift : os.proposed q = some v →
          ((π.stepAction k os a).proc q).knownVal.isSome = true ∧
          ∀ p, p ≠ q → ∃ pkt ∈ (π.stepAction k os a).sent,
            pkt.pkt.src = q ∧ pkt.pkt.dest = p ∧ pkt.pkt.body = .wakeup v := by
        intro h0
        obtain ⟨hk, hw⟩ := h3 q v h0
        refine ⟨?_, fun p hpq => by
          obtain ⟨pkt, hm, a1, a2, a3⟩ := hw p hpq
          exact ⟨pkt, (π.stepAction_sent_prefix k os a).subset hm, a1, a2, a3⟩⟩
        -- `knownVal.isSome` is preserved by `stepAction`
        have hstep_ls := liveStep_local_mono true ord Δ f e k
          ⟨os.proc, os.sent, os.delivered, os.crashed⟩ a q
        have hproc_eq : (π.stepAction k os a).proc q =
            (liveStep true ord Δ f e k
              ⟨os.proc, os.sent, os.delivered, os.crashed⟩ a).proc q := by
          cases a with
          | crash _ => rfl
          | tick r =>
            rw [ObjectProtocol.stepAction_tick, liveStep_tick, ObjectState.applyOut_proc,
              liveApplyOut_proc]
            by_cases hqr : q = r <;> simp [hqr, π]
          | propose r w =>
            rw [ObjectProtocol.stepAction_propose, liveStep_propose, ObjectState.applyOut_proc,
              liveApplyOut_proc]
            by_cases hqr : q = r <;> simp [hqr, π]
          | deliver id =>
            cases hget : os.sent[id]? with
            | none =>
              rw [ObjectProtocol.stepAction_deliver_none π hget,
                liveStep_deliver_none _ _ _ _ _ _ hget]
            | some pkt =>
              rw [ObjectProtocol.stepAction_deliver_some π hget,
                liveStep_deliver_some _ _ _ _ _ _ hget,
                ObjectState.applyOut_proc, liveApplyOut_proc]
              by_cases hqd : q = pkt.pkt.dest <;> simp [hqd, π]
        rw [hproc_eq]; exact hstep_ls.2.2.2.1 hk
      cases a with
      | crash _ => exact hlift hpr
      | tick _ => exact hlift hpr
      | deliver id =>
        cases hget : os.sent[id]? with
        | none => rw [ObjectProtocol.stepAction_deliver_none π hget] at hpr; exact hlift hpr
        | some _ => rw [ObjectProtocol.stepAction_deliver_some π hget] at hpr; exact hlift hpr
      | propose r w =>
        by_cases hqr : q = r
        · subst hqr
          simp only [ObjectProtocol.stepAction_propose, ObjectState.applyOut_proposed,
            ite_true] at hpr
          injection hpr with hvw; subst hvw
          refine ⟨?_, fun p hpq => ⟨⟨⟨q, p, .wakeup w⟩, k⟩, ?_, rfl, rfl, rfl⟩⟩
          · simp only [ObjectProtocol.stepAction_propose, ObjectState.applyOut_proc, ite_true]
            change (fastOnPropose ord e q k w (os.proc q)).nextState.knownVal.isSome = true
            cases hv : (os.proc q).val with
            | none =>
              rw [fastOnPropose_of_val_none _ _ _ _ _ _ hv]
              split_ifs <;> (cases (os.proc q).knownVal <;> rfl)
            | some u =>
              rw [fastOnPropose_of_val_some _ _ _ _ _ u _ hv]
              cases (os.proc q).knownVal <;> rfl
          · rw [ObjectProtocol.stepAction_propose, ObjectState.applyOut_sent]
            refine List.mem_append_right _ (mem_mkTimedPackets_iff.mpr ⟨rfl, rfl, ?_⟩)
            change (p, FastMsg.wakeup w) ∈ (fastOnPropose ord e q k w (os.proc q)).outgoing
            cases hv : (os.proc q).val with
            | none =>
              rw [fastOnPropose_of_val_none _ _ _ _ _ _ hv]; split_ifs
              · exact List.mem_append_left _ (List.mem_append_right _
                  ((mem_broadcastOthers_iff ord q _ _).mpr ⟨hpq, rfl⟩))
              · exact List.mem_append_right _
                  ((mem_broadcastOthers_iff ord q _ _).mpr ⟨hpq, rfl⟩)
            | some u =>
              rw [fastOnPropose_of_val_some _ _ _ _ _ u _ hv]
              exact (mem_broadcastOthers_iff ord q _ _).mpr ⟨hpq, rfl⟩
        · simp only [ObjectProtocol.stepAction_propose, ObjectState.applyOut_proposed, hqr,
            ↓reduceIte] at hpr
          exact hlift hpr
  induction T with
  | zero =>
    refine ⟨fun q h => (by cases h), fun q h _ => (by cases h), fun q v h => (by cases h)⟩
  | succ k ih =>
    have hlist : ∀ (acts : List (ObjectAction P V))
        (os : ObjectState P (FastLocalState P V) (FastMsg P V) V),
        ((∀ q, (os.proc q).decided.isSome = true → (os.proc q).val.isSome = true) ∧
         (∀ q, (os.proposed q).isSome = true → (os.proc q).decided.isSome = true →
           (os.returned q).isSome = true) ∧
         (∀ q v, os.proposed q = some v → (os.proc q).knownVal.isSome = true ∧
           ∀ p, p ≠ q → ∃ pkt ∈ os.sent, pkt.pkt.src = q ∧ pkt.pkt.dest = p ∧
             pkt.pkt.body = .wakeup v)) →
        let os' := π.stepList k os acts
        (∀ q, (os'.proc q).decided.isSome = true → (os'.proc q).val.isSome = true) ∧
        (∀ q, (os'.proposed q).isSome = true → (os'.proc q).decided.isSome = true →
          (os'.returned q).isSome = true) ∧
        (∀ q v, os'.proposed q = some v → (os'.proc q).knownVal.isSome = true ∧
          ∀ p, p ≠ q → ∃ pkt ∈ os'.sent, pkt.pkt.src = q ∧ pkt.pkt.dest = p ∧
            pkt.pkt.body = .wakeup v) := by
      intro acts; induction acts with
      | nil => intro _ h; exact h
      | cons a rest iha => intro os h; exact iha _ (hstep k os a h)
    exact hlist (r.events k) _ ih

/-- **Termination of `fastObjectProtocol`** (`main.tex:724-760`): in every valid partially
synchronous run with `0 < Δ` and `2 * f + 1 ≤ |Π|`, every correct process that invokes `propose`
eventually returns a decision. -/
theorem fastObject_termination {P V : Type*} [Fintype P] [DecidableEq P] [LinearOrder V]
    {ord : P ≃ Fin (Fintype.card P)} {Δ f e : ℕ}
    (hΔ : 0 < Δ) (hf : 2 * f + 1 ≤ Fintype.card P)
    {r : ObjectRun P V} (hval : r.Valid (fastObjectProtocol ord Δ f e) Δ f)
    {p : P} {t₀ : ℕ} {v : V} (hp : p ∈ r.Correct (fastObjectProtocol ord Δ f e))
    (hprop : (r.stateAfter (fastObjectProtocol ord Δ f e) t₀).proposed p = some v) :
    ∃ t w, (r.stateAfter (fastObjectProtocol ord Δ f e) t).returned p = some w := by
  let π := fastObjectProtocol (V := V) ord Δ f e
  let L := liveRunOfObj ord Δ f e r
  have hLval := liveRunOfObj_valid ord Δ f e hval
  have hpL : p ∈ L.Correct true ord Δ f e := by
    intro t
    have h0 := (ObjectRun.mem_correct_iff π r p).mp hp t
    rw [LiveRun.stateAfter_eq, (liveRunOfObj_stateBefore ord Δ f e r (t + 1)).2.2.2]; exact h0
  obtain ⟨gst, hps⟩ := hLval.partial_sync
  have hinv_t0 := fastObject_state_liveness_inv ord Δ f e r (t₀ + 1)
  obtain ⟨hp_kv, hp_wake⟩ := hinv_t0.2.2 p v hprop
  -- Every correct `ℓ` eventually has `knownVal.isSome = true`.
  have hfb : ∀ ℓ ∈ L.Correct true ord Δ f e, ∃ T_w, ∀ t, T_w ≤ t →
      (((L.stateBefore true ord Δ f e t).proc ℓ).initial.or
        ((L.stateBefore true ord Δ f e t).proc ℓ).knownVal).isSome = true := by
    intro ℓ hℓ
    have hkv_eventually : ∃ T_w, ((L.stateBefore true ord Δ f e T_w).proc ℓ).knownVal.isSome =
      true := by
      by_cases hlp : ℓ = p
      · subst hlp
        exact ⟨t₀ + 1,
          by rw [(liveRunOfObj_stateBefore ord Δ f e r (t₀ + 1)).1]; exact hp_kv⟩
      · obtain ⟨pkt, hm, hsrc, hdst, hbd⟩ := hp_wake ℓ hlp
        have hmL : pkt ∈ (L.stateBefore true ord Δ f e (t₀ + 1)).sent := by
          rw [(liveRunOfObj_stateBefore ord Δ f e r (t₀ + 1)).2.1]; exact hm
        obtain ⟨id, hid, hget0⟩ := List.getElem_of_mem hmL
        have hget : (L.stateBefore true ord Δ f e (t₀ + 1)).sent[id]? = some pkt := by
          rw [List.getElem?_eq_getElem hid, hget0]
        let tArr := max (t₀ + 1) (max pkt.sendTime gst + Δ)
        have hget_arr : (L.stateAfter true ord Δ f e tArr).sent[id]? = some pkt :=
          getElem?_of_prefix (liveRun_stateBefore_sent_prefix true ord Δ f e L (by omega)) hget
        have hdel : id ∈ (L.stateBefore true ord Δ f e (tArr + 1)).delivered :=
          hps tArr id pkt hget_arr (hsrc ▸ hpL) (hdst ▸ hℓ) (by omega)
        obtain ⟨td, htd_lt, dxs, dys, hd_split, _⟩ := liveRun_delivered_witness hdel
        let sD := liveStepList true ord Δ f e td (L.stateBefore true ord Δ f e td) dxs
        have hen_d : LiveActionEnabled true sD (.deliver id) := by
          have hle := hLval.enabled td; rw [hd_split, liveListEnabled_append] at hle; exact hle.2.1
        obtain ⟨pktD, hgetD, _, _⟩ := hen_d
        have hpktD : pktD = pkt := by
          have hpref1 : sD.sent <+: (L.stateBefore true ord Δ f e (tArr + 1)).sent := by
            have h1 : sD.sent <+: (L.stateBefore true ord Δ f e (td + 1)).sent := by
              change sD.sent <+: (liveStepList true ord Δ f e td
                (L.stateBefore true ord Δ f e td) (L.events td)).sent
              rw [hd_split, liveStepList_append]
              exact liveStepList_sent_prefix true ord Δ f e td sD (.deliver id :: dys)
            exact h1.trans (liveRun_stateBefore_sent_prefix true ord Δ f e L htd_lt)
          exact Option.some.inj ((getElem?_of_prefix hpref1 hgetD).symm.trans hget_arr)
        subst hpktD
        have hkv_d :
            ((liveStep true ord Δ f e td sD (.deliver id)).proc ℓ).knownVal.isSome = true := by
          simp only [liveStep_deliver_some _ _ _ _ _ _ hgetD, liveApplyOut_proc, hdst, ite_true,
            hbd, fastOnRecv_wakeup]
          cases (sD.proc ℓ).knownVal <;> rfl
        have hkv_td1 :
            ((L.stateBefore true ord Δ f e (td + 1)).proc ℓ).knownVal.isSome = true := by
          change ((liveStepList true ord Δ f e td (L.stateBefore true ord Δ f e td)
            (L.events td)).proc ℓ).knownVal.isSome = true
          rw [hd_split, liveStepList_append, liveStepList_cons]
          exact (liveStepList_local_mono true ord Δ f e td _ dys ℓ).2.2.2.1 hkv_d
        exact ⟨td + 1, hkv_td1⟩
    obtain ⟨T_w, hkv⟩ := hkv_eventually
    refine ⟨T_w, fun t ht => ?_⟩
    have hkv_t := (liveRun_local_mono true ord Δ f e L ht ℓ).2.2.2.1 hkv
    cases ((L.stateBefore true ord Δ f e t).proc ℓ).initial <;>
      cases h2 : ((L.stateBefore true ord Δ f e t).proc ℓ).knownVal <;>
      simp [h2] at hkv_t ⊢
  obtain ⟨t₁, w₁, hdec₁⟩ := liveRun_termination hΔ hf hLval hfb p hpL
  let T := max (t₀ + 1) t₁
  have hdec_T : ((r.stateAfter π T).proc p).decided = some w₁ := by
    have h1 := (liveRun_local_mono true ord Δ f e L (t₁ := t₁) (t₂ := T + 1)
      (by omega) p).2.2.1 w₁ hdec₁
    rw [ObjectRun.stateAfter_eq, ← ObjectRun.stateBefore_succ]
    rw [← (liveRunOfObj_stateBefore ord Δ f e r (T + 1)).1]; exact h1
  have hprop_T : (r.stateAfter π T).proposed p = some v := by
    -- `proposed` is monotone across `ObjectRun` (via `HistorySyncInv` and `history` prefix).
    have hinv1 := hval.historySyncInv (t₀ + 1)
    have hinv2 := hval.historySyncInv (T + 1)
    have hmem1 := (hinv1.mem_inv_iff p v).mpr hprop
    have hpref := r.stateBefore_history_prefix_mono π (t₁ := t₀ + 1) (t₂ := T + 1) (by omega)
    exact (hinv2.mem_inv_iff p v).mp (hpref.subset hmem1)
  have hret_some := (fastObject_state_liveness_inv ord Δ f e r (T + 1)).2.1 p
    (by rw [ObjectRun.stateAfter_eq, ← ObjectRun.stateBefore_succ] at hprop_T; rw [hprop_T]; rfl)
    (by rw [ObjectRun.stateAfter_eq, ← ObjectRun.stateBefore_succ] at hdec_T; rw [hdec_T]; rfl)
  cases hret : (r.stateAfter π T).returned p with
  | none =>
    rw [ObjectRun.stateAfter_eq, ← ObjectRun.stateBefore_succ] at hret
    rw [hret] at hret_some; cases hret_some
  | some w => exact ⟨T, w, hret⟩

end Papers.arxiv_2505_03627
