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
# Trace Invariant Preservation for Tick and Propose Steps

Proves that `StateInv` is preserved by `.tick` and `.propose` actions of the unified trace
semantics (`ProtocolInvDefs`).

## Main results

* `stateInv_step_tick`: `StateInv` preservation under `.tick`.
* `stateInv_step_propose`: `StateInv` preservation under `.propose`.
-/

public section

namespace Papers.arxiv_2505_03627

/-- `StateInv` is preserved by any `.tick` step. -/
theorem stateInv_step_tick {P V : Type*} [Fintype P] [DecidableEq P] [LinearOrder V]
    {isObj : Bool} {ord : P ≃ Fin (Fintype.card P)} {Δ f e : ℕ}
    {u : ProtoState P V} (hinv : StateInv isObj ord f e u)
    (p : P) (t : ℕ) :
    StateInv isObj ord f e (stepProto isObj ord Δ f e u (.tick p t)) := by
  rw [stepProto_tick]
  dsimp only []
  set st := u.proc p
  by_cases hstart : !isObj ∧ !st.started
  · have hobj : isObj = false := by cases isObj <;> simp at hstart ⊢
    have hst : st.started = false := by cases h : st.started <;> simp [h] at hstart ⊢
    subst hobj
    rw [fastOnTick_task_not_started ord Δ e p t st hst]
    simp only [hst, Bool.not_false, true_and]
    cases hinit : st.initial with
    | none =>
      simp only [ite_self]
      exact stateInv_of_harmless hinv
        (fun q => by by_cases h : q = p <;> simp [h, st])
        (fun q => by by_cases h : q = p <;> simp [h, st])
        (fun q => by by_cases h : q = p <;> simp [h, st, hinit])
        (fun q => by by_cases h : q = p <;> simp [h, st])
        (fun q => by by_cases h : q = p <;> simp [h, st])
        (fun q => by by_cases h : q = p <;> simp [h, st])
        (fun q b hb => by
          by_cases h : q = p
          · subst h; simpa [st] using hb
          · simpa [h] using hb)
        (fun _ _ h => h) (by simp) rfl
        (fun _ hm => List.mem_append_left _ hm)
        (fun pkt hm hnot => by
          simp only [applyProtoOut_sent, mkTimedPackets_nil, List.append_nil] at hm
          exact False.elim (hnot hm))
        (fun q w hw => by
          by_cases h : q = p
          · subst h; exact hinv.knownVal_proposed q w (by simpa [st] using hw)
          · exact hinv.knownVal_proposed q w (by simpa [h] using hw))
        (fun q b w r hr => by
          by_cases h : q = p
          · subst h; exact hinv.twoBs_sound q b w r (by simpa [st] using hr)
          · exact hinv.twoBs_sound q b w r (by simpa [h] using hr))
        (fun q b r ent he => by
          by_cases h : q = p
          · subst h; exact hinv.oneBs_sound q b r ent (by simpa [st] using he)
          · exact hinv.oneBs_sound q b r ent (by simpa [h] using he))
    | some v =>
      have hv_prop : IsProposed u v := ⟨p, hinv.initial_eq_proposed p v hinit⟩
      by_cases hfd : st.bal = 0 ∧ st.val.isNone = true ∧ st.decided.isNone = true ∧
          Fintype.card P - e ≤ 1
      · simp only [hfd, ↓reduceIte, and_self]
        have hval_none : st.val = none := Option.isNone_iff_eq_none.mp hfd.2.1
        have hdec_none : st.decided = none := Option.isNone_iff_eq_none.mp hfd.2.2.1
        have hsent_old : ∀ pkt ∈ u.sent, pkt ∈ (applyProtoOut u p t
            { nextState := { st with started := true, val := some v, decided := some v }
              outgoing := broadcastOthers ord p (.propose v) ++ broadcastOthers ord p (.decide v)
              decideVal := some v } (some v)).sent :=
          fun _ hm => List.mem_append_left _ hm
        have hno_new_2b : ∀ q b w coord,
            SentTwoB (applyProtoOut u p t
              { nextState := { st with started := true, val := some v, decided := some v }
                outgoing := broadcastOthers ord p (.propose v) ++ broadcastOthers ord p (.decide v)
                decideVal := some v } (some v)) q b w coord → SentTwoB u q b w coord := by
          rintro q b w coord ⟨pkt, hm, hs, hd, hb⟩
          rcases List.mem_append.mp hm with h1 | h2
          · exact ⟨pkt, h1, hs, hd, hb⟩
          · obtain ⟨_, _, ho⟩ := mem_mkTimedPackets_iff.mp h2
            rcases List.mem_append.mp ho with h2a | h2b
            · have := (mem_broadcastOthers_iff ord p _ _).mp h2a; rw [hb] at this; cases this.2
            · have := (mem_broadcastOthers_iff ord p _ _).mp h2b; rw [hb] at this; cases this.2
        have hno_new_2a : ∀ pkt ∈ (applyProtoOut u p t
            { nextState := { st with started := true, val := some v, decided := some v }
              outgoing := broadcastOthers ord p (.propose v) ++ broadcastOthers ord p (.decide v)
              decideVal := some v } (some v)).sent, ∀ b w, pkt.pkt.body = .twoA b w →
            pkt ∈ u.sent := by
          intro pkt hm b w hb
          rcases List.mem_append.mp hm with h1 | h2
          · exact h1
          · obtain ⟨_, _, ho⟩ := mem_mkTimedPackets_iff.mp h2
            rcases List.mem_append.mp ho with h2a | h2b
            · have := (mem_broadcastOthers_iff ord p _ _).mp h2a; rw [hb] at this; cases this.2
            · have := (mem_broadcastOthers_iff ord p _ _).mp h2b; rw [hb] at this; cases this.2
        have hno_new_1b : ∀ q b r,
            SentOneB (applyProtoOut u p t
              { nextState := { st with started := true, val := some v, decided := some v }
                outgoing := broadcastOthers ord p (.propose v) ++ broadcastOthers ord p (.decide v)
                decideVal := some v } (some v)) q b r → SentOneB u q b r := by
          rintro q b r ⟨pkt, hm, hs, hb⟩
          rcases List.mem_append.mp hm with h1 | h2
          · exact ⟨pkt, h1, hs, hb⟩
          · obtain ⟨_, _, ho⟩ := mem_mkTimedPackets_iff.mp h2
            rcases List.mem_append.mp ho with h2a | h2b
            · have := (mem_broadcastOthers_iff ord p _ _).mp h2a; rw [hb] at this; cases this.2
            · have := (mem_broadcastOthers_iff ord p _ _).mp h2b; rw [hb] at this; cases this.2
        refine {
          vbal_le_bal := fun q => by
            by_cases hqp : q = p
            · subst hqp; simp only [applyProtoOut_proc, ite_true]
              have := hinv.vbal_le_bal q; dsimp only [st] at *; omega
            · simp [hqp, hinv.vbal_le_bal]
          initial_eq_proposed := fun q w h => by
            by_cases hqp : q = p
            · subst hqp; simp only [applyProtoOut_proc, ite_true] at h
              exact hinv.initial_eq_proposed q w (hinit.trans h)
            · simp only [applyProtoOut_proc, hqp, ite_false] at h
              exact hinv.initial_eq_proposed q w h
          knownVal_proposed := fun q w h => by
            by_cases hqp : q = p
            · subst hqp; simp only [applyProtoOut_proc, ite_true] at h
              exact hinv.knownVal_proposed q w h
            · simp only [applyProtoOut_proc, hqp, ite_false] at h
              exact hinv.knownVal_proposed q w h
          val_proposed := fun q w h => by
            by_cases hqp : q = p
            · subst hqp; simp only [applyProtoOut_proc, ite_true, Option.some.injEq] at h
              exact h ▸ hv_prop
            · simp only [applyProtoOut_proc, hqp, ite_false] at h; exact hinv.val_proposed q w h
          decided_proposed := fun q w h => by
            by_cases hqp : q = p
            · subst hqp; simp only [applyProtoOut_proc, ite_true, Option.some.injEq] at h
              exact h ▸ hv_prop
            · simp only [applyProtoOut_proc, hqp, ite_false] at h; exact hinv.decided_proposed q w h
          decisions_sound := fun q w h => by
            rcases List.mem_append.mp h with h1 | h2
            · have hs := hinv.decisions_sound q w h1
              refine ⟨hs.1, ?_⟩
              by_cases hqp : q = p
              · subst hqp; rw [hdec_none] at hs; cases hs.2
              · simp [hqp, hs.2]
            · simp only [List.mem_singleton, Prod.mk.injEq] at h2
              obtain ⟨rfl, rfl⟩ := h2; exact ⟨hv_prop, by simp⟩
          propose_sound := fun q w h => by
            obtain ⟨pkt, hm, hs, hb⟩ := h
            rcases List.mem_append.mp hm with h1 | h2
            · have hp := hinv.propose_sound q w ⟨pkt, h1, hs, hb⟩
              by_cases hqp : q = p
              · simpa [st, hqp, hinit] using hp
              · simp [hqp, hp]
            · obtain ⟨hsrc, _, ho⟩ := mem_mkTimedPackets_iff.mp h2
              rcases List.mem_append.mp ho with h2a | h2b
              · have := (mem_broadcastOthers_iff ord p _ _).mp h2a
                rw [hb] at this; injection this.2 with hw; subst hw
                rw [← hs, hsrc]; simp
              · have := (mem_broadcastOthers_iff ord p _ _).mp h2b; rw [hb] at this; cases this.2
          wakeup_proposed := fun pkt hm w hb => by
            rcases List.mem_append.mp hm with h1 | h2
            · exact hinv.wakeup_proposed pkt h1 w hb
            · obtain ⟨_, _, ho⟩ := mem_mkTimedPackets_iff.mp h2
              rcases List.mem_append.mp ho with h2a | h2b
              · have := (mem_broadcastOthers_iff ord p _ _).mp h2a; rw [hb] at this; cases this.2
              · have := (mem_broadcastOthers_iff ord p _ _).mp h2b; rw [hb] at this; cases this.2
          decide_proposed := fun w h => by
            obtain ⟨pkt, hm, hb⟩ := h
            rcases List.mem_append.mp hm with h1 | h2
            · exact hinv.decide_proposed w ⟨pkt, h1, hb⟩
            · obtain ⟨_, _, ho⟩ := mem_mkTimedPackets_iff.mp h2
              rcases List.mem_append.mp ho with h2a | h2b
              · have := (mem_broadcastOthers_iff ord p _ _).mp h2a; rw [hb] at this; cases this.2
              · have := (mem_broadcastOthers_iff ord p _ _).mp h2b
                rw [hb] at this; injection this.2 with hw; exact hw ▸ hv_prop
          twoA_sound := fun pkt hm b w hb => by
            have hs := hinv.twoA_sound pkt (hno_new_2a pkt hm b w hb) b w hb
            refine ⟨hs.1, hs.2.1, ?_, hs.2.2.2⟩
            by_cases hqp : pkt.pkt.src = p <;> simpa [st, hqp] using hs.2.2.1
          twoA_unique := fun b v₁ v₂ ⟨p1, h1, hb1⟩ ⟨p2, h2, hb2⟩ =>
            hinv.twoA_unique b v₁ v₂ ⟨p1, hno_new_2a p1 h1 b v₁ hb1, hb1⟩
              ⟨p2, hno_new_2a p2 h2 b v₂ hb2, hb2⟩
          twoBs_sound := fun q b w r h => by
            have h' : (u.proc q).twoBs b w r = true := by
              by_cases hqp : q = p
              · subst hqp; simpa [st] using h
              · simpa [hqp] using h
            obtain ⟨pkt, hm, hs, hd, hb⟩ := hinv.twoBs_sound q b w r h'
            exact ⟨pkt, hsent_old pkt hm, hs, hd, hb⟩
          oneBs_sound := fun q b r ent h => by
            have h' : (u.proc q).oneBs b r = some ent := by
              by_cases hqp : q = p
              · subst hqp; simpa [st] using h
              · simpa [hqp] using h
            obtain ⟨pkt, hm, hs, hb⟩ := hinv.oneBs_sound q b r ent h'
            exact ⟨pkt, hsent_old pkt hm, hs, hb⟩
          twoB0_sound := fun q w r h => by
            have h0 := hno_new_2b q 0 w r h
            have hs := hinv.twoB0_sound q w r h0
            refine ⟨by obtain ⟨pkt, hm, h1, h2⟩ := hs.1; exact ⟨pkt, hsent_old pkt hm, h1, h2⟩,
              by
                by_cases hqp : q = p
                · simp [hqp]
                · simp [hqp, hs.2.1],
              fun hv hd => by
                by_cases hqp : q = p
                · subst hqp; simp at hd
                · simp only [applyProtoOut_proc, hqp, ite_false] at hv hd ⊢
                  exact hs.2.2.1 hv hd,
              fun v0 hi => by
                by_cases hqp : q = p
                · subst hqp; simp only [applyProtoOut_proc, ite_true] at hi
                  exact hs.2.2.2 v0 (hinit.trans hi)
                · simp only [applyProtoOut_proc, hqp, ite_false] at hi; exact hs.2.2.2 v0 hi⟩
          twoB_pos_sound := fun q b w coord hb h => by
            have hs := hinv.twoB_pos_sound q b w coord hb (hno_new_2b q b w coord h)
            exact ⟨by obtain ⟨pkt, hm, h2a⟩ := hs.1; exact ⟨pkt, hsent_old pkt hm, h2a⟩,
              (by
                by_cases hqp : q = p
                · simpa [st, hqp] using hs.2
                · simpa [hqp] using hs.2)⟩
          vbal_pos_sound := fun q hd hv => by
            by_cases hqp : q = p
            · subst hqp; simp at hd
            · simp only [applyProtoOut_proc, hqp, ite_false] at hd hv ⊢
              obtain ⟨w, hw, pkt, hm, h2a⟩ := hinv.vbal_pos_sound q hd hv
              exact ⟨w, hw, pkt, hsent_old pkt hm, h2a⟩
          vbal_zero_sound := fun q w hd hv hval => by
            by_cases hqp : q = p
            · subst hqp; simp at hd
            · simp only [applyProtoOut_proc, hqp, ite_false] at hd hv hval ⊢
              obtain ⟨pr, hpr, pkt, hm, h1, h2, h3⟩ := hinv.vbal_zero_sound q w hd hv hval
              exact ⟨pr, hpr, pkt, hsent_old pkt hm, h1, h2, h3⟩
          fastChosen_sound := fun q w h => by
            by_cases hqp : q = p
            · subst hqp
              simp only [fastChosen_iff, applyProtoOut_fastDecided, ite_true,
                Option.some.injEq] at h
              subst h
              refine ⟨hfd.2.2.2.trans (Finset.one_le_card.mpr ⟨q, Finset.mem_insert_self _ _⟩),
                by simp, by simp,
                by simp, fun w' p' h2b => ?_⟩
              have h2b0 := (hinv.twoB0_sound q w' p' (hno_new_2b q 0 w' p' h2b)).2.1
              rw [hval_none] at h2b0; cases h2b0
            · simp only [fastChosen_iff, applyProtoOut_fastDecided, hqp, ite_false] at h
              have hs := hinv.fastChosen_sound q w h
              refine ⟨hs.1.trans (Finset.card_le_card (fastVoteSet_mono hsent_old q w)),
                by simp [hqp, hs.2.1],
                by simp [hqp, hs.2.2.1],
                by simp [hqp, hs.2.2.2.1],
                fun w' p' h2b => hs.2.2.2.2 w' p' (hno_new_2b q 0 w' p' h2b)⟩
          oneB_sound := fun q b r h => by
            have h0 := hno_new_1b q b r h
            have hs := hinv.oneB_sound q b r h0
            refine ⟨hs.1,
              (by
                by_cases hqp : q = p
                · subst hqp; simp only [applyProtoOut_proc, ite_true]
                  have := hs.2.1; dsimp only [st] at *; omega
                · simpa [hqp] using hs.2.1),
              hs.2.2.1, hs.2.2.2.1, hs.2.2.2.2.1,
              fun hd hv => by
                obtain ⟨w, hw, pkt, hm, h2a⟩ := hs.2.2.2.2.2.1 hd hv
                exact ⟨w, hw, pkt, hsent_old pkt hm, h2a⟩,
              fun hd hv w hval => by
                obtain ⟨pr, hpr, pkt, hm, h1, h2, h3⟩ := hs.2.2.2.2.2.2.1 hd hv w hval
                exact ⟨pr, hpr, pkt, hsent_old pkt hm, h1, h2, h3⟩,
              fun w pr h2b => hs.2.2.2.2.2.2.2.1 w pr (hno_new_2b q 0 w pr h2b),
              fun w hfc => by
                by_cases hqp : q = p
                · subst hqp; have := hs.2.1; have := hs.1; dsimp only [st] at *; omega
                · simp only [fastChosen_iff, applyProtoOut_fastDecided, hqp, ite_false] at hfc
                  exact hs.2.2.2.2.2.2.2.2.1 w hfc,
              fun b₀ w coord hb0 hlt h2b =>
                hs.2.2.2.2.2.2.2.2.2 b₀ w coord hb0 hlt (hno_new_2b q b₀ w coord h2b)⟩ }
      · -- `hfd` false: only sets `started := true` and broadcasts `Propose(v)`.
        simp only [hfd, ↓reduceIte]
        have hsent_old : ∀ pkt ∈ u.sent, pkt ∈ (applyProtoOut u p t
            { nextState := { st with started := true }
              outgoing := broadcastOthers ord p (.propose v), decideVal := none } none).sent :=
          fun _ hm => List.mem_append_left _ hm
        have hno_new : ∀ pkt ∈ (applyProtoOut u p t
            { nextState := { st with started := true }
              outgoing := broadcastOthers ord p (.propose v), decideVal := none } none).sent,
            (∀ w, pkt.pkt.body ≠ .propose w) → pkt ∈ u.sent := by
          intro pkt hm hnp
          rcases List.mem_append.mp hm with h1 | h2
          · exact h1
          · obtain ⟨_, _, ho⟩ := mem_mkTimedPackets_iff.mp h2
            exact False.elim (hnp v ((mem_broadcastOthers_iff ord p _ _).mp ho).2)
        refine {
          vbal_le_bal := fun q => by
            by_cases hqp : q = p
            · subst hqp; simp [hinv.vbal_le_bal, st]
            · simp [hqp, hinv.vbal_le_bal]
          initial_eq_proposed := fun q w h => by
            by_cases hqp : q = p
            · subst hqp; simp only [applyProtoOut_proc, st, ite_true] at h
              exact hinv.initial_eq_proposed q w (hinit.trans h)
            · simp only [applyProtoOut_proc, hqp, ite_false] at h
              exact hinv.initial_eq_proposed q w h
          knownVal_proposed := fun q w h => by
            by_cases hqp : q = p
            · subst hqp; simp only [applyProtoOut_proc, st, ite_true] at h
              exact hinv.knownVal_proposed q w h
            · simp only [applyProtoOut_proc, hqp, ite_false] at h
              exact hinv.knownVal_proposed q w h
          val_proposed := fun q w h => by
            by_cases hqp : q = p
            · subst hqp; simp only [applyProtoOut_proc, st, ite_true] at h
              exact hinv.val_proposed q w h
            · simp only [applyProtoOut_proc, hqp, ite_false] at h
              exact hinv.val_proposed q w h
          decided_proposed := fun q w h => by
            by_cases hqp : q = p
            · subst hqp; simp only [applyProtoOut_proc, st, ite_true] at h
              exact hinv.decided_proposed q w h
            · simp only [applyProtoOut_proc, hqp, ite_false] at h
              exact hinv.decided_proposed q w h
          decisions_sound := fun q w h => by
            simp only [applyProtoOut_decisions, List.append_nil] at h
            have hs := hinv.decisions_sound q w h
            exact ⟨hs.1, (by
              by_cases hqp : q = p
              · simpa [st, hqp] using hs.2
              · simpa [hqp] using hs.2)⟩
          propose_sound := fun q w ⟨pkt, hm, hs, hb⟩ => by
            rcases List.mem_append.mp hm with h1 | h2
            · have hp := hinv.propose_sound q w ⟨pkt, h1, hs, hb⟩
              by_cases hqp : q = p
              · simpa [st, hqp, hinit] using hp
              · simp [hqp, hp]
            · obtain ⟨hsrc, _, ho⟩ := mem_mkTimedPackets_iff.mp h2
              have := (mem_broadcastOthers_iff ord p _ _).mp ho
              rw [hb] at this; injection this.2 with hw; subst hw
              rw [← hs, hsrc]; simp [st]
          wakeup_proposed := fun pkt hm w hb =>
            hinv.wakeup_proposed pkt (hno_new pkt hm fun _ hc => by rw [hb] at hc; cases hc) w hb
          decide_proposed := fun w ⟨pkt, hm, hb⟩ =>
            hinv.decide_proposed w
              ⟨pkt, hno_new pkt hm (fun _ hc => by rw [hb] at hc; cases hc), hb⟩
          twoA_sound := fun pkt hm b w hb => by
            have hs := hinv.twoA_sound pkt
              (hno_new pkt hm fun _ hc => by rw [hb] at hc; cases hc) b w hb
            exact ⟨hs.1, hs.2.1,
              by by_cases hqp : pkt.pkt.src = p <;> simpa [st, hqp] using hs.2.2.1,
              hs.2.2.2⟩
          twoA_unique := fun b v₁ v₂ ⟨p1, h1, hb1⟩ ⟨p2, h2, hb2⟩ =>
            hinv.twoA_unique b v₁ v₂
              ⟨p1, hno_new p1 h1 (fun _ hc => by rw [hb1] at hc; cases hc), hb1⟩
              ⟨p2, hno_new p2 h2 (fun _ hc => by rw [hb2] at hc; cases hc), hb2⟩
          twoBs_sound := fun q b w r h => by
            have h' : (u.proc q).twoBs b w r = true := by
              by_cases hqp : q = p
              · subst hqp; simpa [st] using h
              · simpa [hqp] using h
            obtain ⟨pkt, hm, hs, hd, hb⟩ := hinv.twoBs_sound q b w r h'
            exact ⟨pkt, hsent_old pkt hm, hs, hd, hb⟩
          oneBs_sound := fun q b r ent h => by
            have h' : (u.proc q).oneBs b r = some ent := by
              by_cases hqp : q = p
              · subst hqp; simpa [st] using h
              · simpa [hqp] using h
            obtain ⟨pkt, hm, hs, hb⟩ := hinv.oneBs_sound q b r ent h'
            exact ⟨pkt, hsent_old pkt hm, hs, hb⟩
          twoB0_sound := fun q w r ⟨pkt, hm, hs, hd, hb⟩ => by
            have hs0 := hinv.twoB0_sound q w r
              ⟨pkt, hno_new pkt hm (fun _ hc => by rw [hb] at hc; cases hc), hs, hd, hb⟩
            refine ⟨by obtain ⟨p0, hm0, h1, h2⟩ := hs0.1; exact ⟨p0, hsent_old p0 hm0, h1, h2⟩,
              by
                by_cases hqp : q = p
                · simpa [st, hqp] using hs0.2.1
                · simp [hqp, hs0.2.1],
              fun hv hd => by
                by_cases hqp : q = p
                · subst hqp; simp only [applyProtoOut_proc, st, ite_true] at hv hd ⊢
                  exact hs0.2.2.1 hv hd
                · simp only [applyProtoOut_proc, hqp, ite_false] at hv hd ⊢
                  exact hs0.2.2.1 hv hd,
              fun v0 hi => by
                by_cases hqp : q = p
                · subst hqp; simp only [applyProtoOut_proc, st, ite_true] at hi
                  exact hs0.2.2.2 v0 (hinit.trans hi)
                · simp only [applyProtoOut_proc, hqp, ite_false] at hi
                  exact hs0.2.2.2 v0 hi⟩
          twoB_pos_sound := fun q b w coord hb ⟨pkt, hm, hs, hd, hbody⟩ => by
            have hs0 := hinv.twoB_pos_sound q b w coord hb
              ⟨pkt, hno_new pkt hm (fun _ hc => by rw [hbody] at hc; cases hc), hs, hd, hbody⟩
            exact ⟨by obtain ⟨p0, hm0, h2a⟩ := hs0.1; exact ⟨p0, hsent_old p0 hm0, h2a⟩,
              (by
                by_cases hqp : q = p
                · simpa [st, hqp] using hs0.2
                · simpa [hqp] using hs0.2)⟩
          vbal_pos_sound := fun q hd hv => by
            by_cases hqp : q = p
            · subst hqp; simp only [applyProtoOut_proc, st, ite_true] at hd hv ⊢
              obtain ⟨w, hw, pkt, hm, h2a⟩ := hinv.vbal_pos_sound q hd hv
              exact ⟨w, hw, pkt, hsent_old pkt hm, h2a⟩
            · simp only [applyProtoOut_proc, hqp, ite_false] at hd hv ⊢
              obtain ⟨w, hw, pkt, hm, h2a⟩ := hinv.vbal_pos_sound q hd hv
              exact ⟨w, hw, pkt, hsent_old pkt hm, h2a⟩
          vbal_zero_sound := fun q w hd hv hval => by
            by_cases hqp : q = p
            · subst hqp; simp only [applyProtoOut_proc, st, ite_true] at hd hv hval ⊢
              obtain ⟨pr, hpr, pkt, hm, h1, h2, h3⟩ := hinv.vbal_zero_sound q w hd hv hval
              exact ⟨pr, hpr, pkt, hsent_old pkt hm, h1, h2, h3⟩
            · simp only [applyProtoOut_proc, hqp, ite_false] at hd hv hval ⊢
              obtain ⟨pr, hpr, pkt, hm, h1, h2, h3⟩ := hinv.vbal_zero_sound q w hd hv hval
              exact ⟨pr, hpr, pkt, hsent_old pkt hm, h1, h2, h3⟩
          fastChosen_sound := fun q w h => by
            have hs := hinv.fastChosen_sound q w h
            refine ⟨hs.1.trans (Finset.card_le_card (fastVoteSet_mono hsent_old q w)),
              by
                by_cases hqp : q = p
                · simpa [st, hqp, hinit] using hs.2.1
                · simp [hqp, hs.2.1],
              by
                by_cases hqp : q = p
                · simpa [st, hqp] using hs.2.2.1
                · simp [hqp, hs.2.2.1],
              by
                by_cases hqp : q = p
                · simpa [st, hqp] using hs.2.2.2.1
                · simp [hqp, hs.2.2.2.1],
              fun w' p' ⟨pkt, hm, h1, h2, h3⟩ => hs.2.2.2.2 w' p'
                ⟨pkt, hno_new pkt hm (fun _ hc => by rw [h3] at hc; cases hc), h1, h2, h3⟩⟩
          oneB_sound := fun q b r ⟨pkt, hm, h1, h2⟩ => by
            have hs := hinv.oneB_sound q b r
              ⟨pkt, hno_new pkt hm (fun _ hc => by rw [h2] at hc; cases hc), h1, h2⟩
            refine ⟨hs.1,
              (by
                by_cases hqp : q = p
                · subst hqp; simp only [applyProtoOut_proc, ite_true]
                  have := hs.2.1; dsimp only [st] at *; omega
                · simpa [hqp] using hs.2.1),
              hs.2.2.1, hs.2.2.2.1, hs.2.2.2.2.1,
              fun hd hv => by
                obtain ⟨w, hw, p0, hm0, h2a⟩ := hs.2.2.2.2.2.1 hd hv
                exact ⟨w, hw, p0, hsent_old p0 hm0, h2a⟩,
              fun hd hv w hval => by
                obtain ⟨pr, hpr, p0, hm0, a1, a2, a3⟩ := hs.2.2.2.2.2.2.1 hd hv w hval
                exact ⟨pr, hpr, p0, hsent_old p0 hm0, a1, a2, a3⟩,
              fun w pr ⟨p0, hm0, a1, a2, a3⟩ => hs.2.2.2.2.2.2.2.1 w pr
                ⟨p0, hno_new p0 hm0 (fun _ hc => by rw [a3] at hc; cases hc), a1, a2, a3⟩,
              hs.2.2.2.2.2.2.2.2.1,
              fun b₀ w coord hb0 hlt ⟨p0, hm0, a1, a2, a3⟩ =>
                hs.2.2.2.2.2.2.2.2.2 b₀ w coord hb0 hlt
                  ⟨p0, hno_new p0 hm0 (fun _ hc => by rw [a3] at hc; cases hc), a1, a2, a3⟩⟩ }
  · -- `!hstart`: `proc` unchanged, only emits `heartbeat` and/or `oneA`
    rw [fastOnTick_of_not_start isObj ord Δ e p t st hstart]
    dsimp only []
    have hfd' : ¬ ((!isObj) = true ∧ (!st.started) = true ∧ st.bal = 0 ∧
        st.val.isNone = true ∧ st.decided.isNone = true ∧ Fintype.card P - e ≤ 1) :=
      fun hc => hstart ⟨hc.1, hc.2.1⟩
    simp only [hfd', ↓reduceIte]
    have hbody_ok : ∀ (outs : List (P × FastMsg P V)),
        (∀ pair ∈ outs, (∃ ts, pair.2 = .heartbeat ts) ∨ ∃ b, pair.2 = .oneA b) →
        StateInv isObj ord f e
          (applyProtoOut u p t { nextState := st, outgoing := outs, decideVal := none } none) := by
      intro outs houts
      have hproc_eq : (applyProtoOut u p t
          { nextState := st, outgoing := outs, decideVal := none } none).proc = u.proc := by
        funext q; by_cases h : q = p <;> simp [h, st]
      exact stateInv_of_harmless hinv
        (fun q => by rw [hproc_eq]) (fun q => by rw [hproc_eq]) (fun q => by rw [hproc_eq])
        (fun q => by rw [hproc_eq]) (fun q => by rw [hproc_eq]) (fun q => by rw [hproc_eq])
        (fun q b hb => by rw [hproc_eq]; exact hb)
        (fun _ _ h => h) (by simp) rfl
        (fun _ hm => List.mem_append_left _ hm)
        (fun pkt hm hnot => by
          rcases List.mem_append.mp hm with h1 | h2
          · exact False.elim (hnot h1)
          · obtain ⟨_, _, ho⟩ := mem_mkTimedPackets_iff.mp h2
            rcases houts _ ho with ⟨ts, heq⟩ | ⟨b, heq⟩
            · exact Or.inl ⟨ts, heq⟩
            · exact Or.inr (Or.inl ⟨b, heq⟩))
        (fun q w hw => by rw [hproc_eq] at hw; exact hinv.knownVal_proposed q w hw)
        (fun q b w r hr => by rw [hproc_eq] at hr; exact hinv.twoBs_sound q b w r hr)
        (fun q b r ent he => by rw [hproc_eq] at he; exact hinv.oneBs_sound q b r ent he)
    by_cases ht : 2 * Δ ≤ t
    · simp only [ht, ↓reduceIte]
      by_cases htm : st.decided.isNone = true ∧ (t - 2 * Δ) % (5 * Δ) = 0 ∧
          omegaLeader ord Δ p t st.lastHeard = p
      · simp only [htm, and_self, ↓reduceIte]
        exact hbody_ok _ fun pair hp => by
          rcases List.mem_append.mp hp with h1 | h2
          · exact Or.inl ⟨t, ((mem_broadcastOthers_iff ord p _ _).mp h1).2⟩
          · exact Or.inr ⟨_, (mem_broadcastAll_iff ord _ _).mp h2⟩
      · simp only [htm, ↓reduceIte]
        exact hbody_ok _ fun pair hp => Or.inl ⟨t, ((mem_broadcastOthers_iff ord p _ _).mp hp).2⟩
    · simp only [ht, ↓reduceIte]
      exact hbody_ok [] (fun _ h => by cases h)

/-- `StateInv` is preserved by any valid `.propose` step. -/
theorem stateInv_step_propose {P V : Type*} [Fintype P] [DecidableEq P] [LinearOrder V]
    {isObj : Bool} {ord : P ≃ Fin (Fintype.card P)} {Δ f e : ℕ}
    {u : ProtoState P V} (hinv : StateInv isObj ord f e u)
    {p : P} {t : ℕ} {v : V} (hva : ValidAct isObj u (.propose p t v)) :
    StateInv isObj ord f e (stepProto isObj ord Δ f e u (.propose p t v)) := by
  obtain ⟨hisObj, hprop_none⟩ := hva
  have hinit_none : (u.proc p).initial = none := by
    cases hi : (u.proc p).initial with
    | none => rfl
    | some w => have := hinv.initial_eq_proposed p w hi; rw [hprop_none] at this; cases this
  have hprop_mono : ∀ q w, u.proposed q = some w →
      (fun q' => if q' = p then some v else u.proposed q') q = some w := by
    intro q w hq
    by_cases hqp : q = p
    · subst hqp; rw [hprop_none] at hq; cases hq
    · simp [hqp, hq]
  have hv_prop : IsProposed
      { u with proposed := fun q => if q = p then some v else u.proposed q } v :=
    ⟨p, by simp⟩
  rw [stepProto_propose]
  dsimp only []
  set st := u.proc p
  by_cases hval : st.val.isNone = true
  · have hval_none : st.val = none := Option.isNone_iff_eq_none.mp hval
    rw [fastOnPropose_of_val_none ord e p t v st hval_none]
    simp only [hval, true_and]
    by_cases hfd : st.bal = 0 ∧ st.decided.isNone = true ∧ Fintype.card P - e ≤ 1
    · simp only [hfd, ↓reduceIte, true_and]
      have hdec_none : st.decided = none := Option.isNone_iff_eq_none.mp hfd.2.1
      let stF : FastLocalState P V :=
        { st with
          knownVal := st.knownVal.or (some v)
          initial := some v
          val := some v
          decided := some v }
      set u' := applyProtoOut
        { u with proposed := fun q => if q = p then some v else u.proposed q } p t
        { nextState := stF
          outgoing := broadcastOthers ord p (.propose v) ++ broadcastOthers ord p (.wakeup v) ++
            broadcastOthers ord p (.decide v)
          decideVal := some v } (some v)
      have hsent_old : ∀ pkt ∈ u.sent, pkt ∈ u'.sent := fun _ hm => List.mem_append_left _ hm
      have hno_other : ∀ pkt ∈ u'.sent,
          (∀ w, pkt.pkt.body ≠ .propose w) → (∀ w, pkt.pkt.body ≠ .wakeup w) →
          (∀ w, pkt.pkt.body ≠ .decide w) → pkt ∈ u.sent := by
        intro pkt hm h1 h2 h3
        rcases List.mem_append.mp hm with ha | hb
        · exact ha
        · obtain ⟨_, _, ho⟩ := mem_mkTimedPackets_iff.mp hb
          rcases List.mem_append.mp ho with h12 | h3'
          · rcases List.mem_append.mp h12 with h1' | h2'
            · exact False.elim (h1 v ((mem_broadcastOthers_iff ord p _ _).mp h1').2)
            · exact False.elim (h2 v ((mem_broadcastOthers_iff ord p _ _).mp h2').2)
          · exact False.elim (h3 v ((mem_broadcastOthers_iff ord p _ _).mp h3').2)
      have hno_new_2b : ∀ q b w coord, SentTwoB u' q b w coord → SentTwoB u q b w coord :=
        fun q b w coord ⟨pkt, hm, a1, a2, a3⟩ =>
          ⟨pkt, hno_other pkt hm (fun _ hc => by rw [a3] at hc; cases hc)
            (fun _ hc => by rw [a3] at hc; cases hc) (fun _ hc => by rw [a3] at hc; cases hc),
            a1, a2, a3⟩
      refine {
        vbal_le_bal := fun q => by
          by_cases hqp : q = p
          · subst hqp; simp only [applyProtoOut_proc, ite_true]
            have := hinv.vbal_le_bal q; dsimp only [st] at *; omega
          · simpa [hqp] using hinv.vbal_le_bal q
        initial_eq_proposed := fun q w h => by
          by_cases hqp : q = p
          · subst hqp
            simp only [applyProtoOut_proc, applyProtoOut_proposed, ite_true,
              Option.some.injEq] at h ⊢
            exact h
          · simp only [applyProtoOut_proc, applyProtoOut_proposed, hqp, ite_false] at h ⊢
            exact hinv.initial_eq_proposed q w h
        knownVal_proposed := fun q w h => by
          by_cases hqp : q = p
          · subst hqp; simp only [applyProtoOut_proc, ite_true] at h
            cases hk : st.knownVal with
            | some w0 =>
              rw [hk] at h; simp only [Option.or, Option.some.injEq] at h
              exact isProposed_mono hprop_mono (hinv.knownVal_proposed q w (h ▸ hk))
            | none =>
              rw [hk] at h; simp only [Option.or, Option.some.injEq] at h
              exact h ▸ hv_prop
          · simp only [applyProtoOut_proc, hqp, ite_false] at h
            exact isProposed_mono hprop_mono (hinv.knownVal_proposed q w h)
        val_proposed := fun q w h => by
          by_cases hqp : q = p
          · subst hqp; simp only [applyProtoOut_proc, ite_true, Option.some.injEq] at h
            exact h ▸ hv_prop
          · simp only [applyProtoOut_proc, hqp, ite_false] at h
            exact isProposed_mono hprop_mono (hinv.val_proposed q w h)
        decided_proposed := fun q w h => by
          by_cases hqp : q = p
          · subst hqp; simp only [applyProtoOut_proc, ite_true, Option.some.injEq] at h
            exact h ▸ hv_prop
          · simp only [applyProtoOut_proc, hqp, ite_false] at h
            exact isProposed_mono hprop_mono (hinv.decided_proposed q w h)
        decisions_sound := fun q w h => by
          rcases List.mem_append.mp h with h1 | h2
          · have hs := hinv.decisions_sound q w h1
            refine ⟨isProposed_mono hprop_mono hs.1, ?_⟩
            by_cases hqp : q = p
            · subst hqp; rw [hdec_none] at hs; cases hs.2
            · simp [hqp, hs.2]
          · simp only [List.mem_singleton, Prod.mk.injEq] at h2
            obtain ⟨rfl, rfl⟩ := h2; exact ⟨hv_prop, by simp⟩
        propose_sound := fun q w ⟨pkt, hm, hs, hb⟩ => by
          rcases List.mem_append.mp hm with h1 | h2
          · have hp := hinv.propose_sound q w ⟨pkt, h1, hs, hb⟩
            by_cases hqp : q = p
            · subst hqp; rw [hinit_none] at hp; cases hp
            · simp [hqp, hp]
          · obtain ⟨hsrc, _, ho⟩ := mem_mkTimedPackets_iff.mp h2
            rcases List.mem_append.mp ho with h12 | h3'
            · rcases List.mem_append.mp h12 with h1' | h2'
              · have := (mem_broadcastOthers_iff ord p _ _).mp h1'
                rw [hb] at this; injection this.2 with hw; subst hw
                rw [← hs, hsrc]; simp
              · have := (mem_broadcastOthers_iff ord p _ _).mp h2'; rw [hb] at this; cases this.2
            · have := (mem_broadcastOthers_iff ord p _ _).mp h3'; rw [hb] at this; cases this.2
        wakeup_proposed := fun pkt hm w hb => by
          rcases List.mem_append.mp hm with h1 | h2
          · exact isProposed_mono hprop_mono (hinv.wakeup_proposed pkt h1 w hb)
          · obtain ⟨_, _, ho⟩ := mem_mkTimedPackets_iff.mp h2
            rcases List.mem_append.mp ho with h12 | h3'
            · rcases List.mem_append.mp h12 with h1' | h2'
              · have := (mem_broadcastOthers_iff ord p _ _).mp h1'; rw [hb] at this; cases this.2
              · have := (mem_broadcastOthers_iff ord p _ _).mp h2'
                rw [hb] at this; injection this.2 with hw; exact hw ▸ hv_prop
            · have := (mem_broadcastOthers_iff ord p _ _).mp h3'; rw [hb] at this; cases this.2
        decide_proposed := fun w ⟨pkt, hm, hb⟩ => by
          rcases List.mem_append.mp hm with h1 | h2
          · exact isProposed_mono hprop_mono (hinv.decide_proposed w ⟨pkt, h1, hb⟩)
          · obtain ⟨_, _, ho⟩ := mem_mkTimedPackets_iff.mp h2
            rcases List.mem_append.mp ho with h12 | h3'
            · rcases List.mem_append.mp h12 with h1' | h2'
              · have := (mem_broadcastOthers_iff ord p _ _).mp h1'; rw [hb] at this; cases this.2
              · have := (mem_broadcastOthers_iff ord p _ _).mp h2'; rw [hb] at this; cases this.2
            · have := (mem_broadcastOthers_iff ord p _ _).mp h3'
              rw [hb] at this; injection this.2 with hw; exact hw ▸ hv_prop
        twoA_sound := fun pkt hm b w hb => by
          have hs := hinv.twoA_sound pkt
            (hno_other pkt hm (fun _ hc => by rw [hb] at hc; cases hc)
              (fun _ hc => by rw [hb] at hc; cases hc) (fun _ hc => by rw [hb] at hc; cases hc))
            b w hb
          exact ⟨hs.1, hs.2.1,
            by by_cases hqp : pkt.pkt.src = p <;> simpa [st, hqp] using hs.2.2.1,
            isProposed_mono hprop_mono hs.2.2.2⟩
        twoA_unique := fun b v₁ v₂ ⟨p1, h1, hb1⟩ ⟨p2, h2, hb2⟩ =>
          hinv.twoA_unique b v₁ v₂
            ⟨p1, hno_other p1 h1 (fun _ hc => by rw [hb1] at hc; cases hc)
              (fun _ hc => by rw [hb1] at hc; cases hc) (fun _ hc => by rw [hb1] at hc; cases hc),
              hb1⟩
            ⟨p2, hno_other p2 h2 (fun _ hc => by rw [hb2] at hc; cases hc)
              (fun _ hc => by rw [hb2] at hc; cases hc) (fun _ hc => by rw [hb2] at hc; cases hc),
              hb2⟩
        twoBs_sound := fun q b w r h => by
          have h' : (u.proc q).twoBs b w r = true := by
            by_cases hqp : q = p
            · subst hqp; simpa [st] using h
            · simpa [hqp] using h
          obtain ⟨pkt, hm, a1, a2, a3⟩ := hinv.twoBs_sound q b w r h'
          exact ⟨pkt, hsent_old pkt hm, a1, a2, a3⟩
        oneBs_sound := fun q b r ent h => by
          have h' : (u.proc q).oneBs b r = some ent := by
            by_cases hqp : q = p
            · subst hqp; simpa [st] using h
            · simpa [hqp] using h
          obtain ⟨pkt, hm, a1, a2⟩ := hinv.oneBs_sound q b r ent h'
          exact ⟨pkt, hsent_old pkt hm, a1, a2⟩
        twoB0_sound := fun q w r h => by
          have h0 := hno_new_2b q 0 w r h
          have hs := hinv.twoB0_sound q w r h0
          by_cases hqp : q = p
          · subst hqp; have := hs.2.1; rw [hval_none] at this; cases this
          · refine ⟨by obtain ⟨p0, hm0, a1, a2⟩ := hs.1; exact ⟨p0, hsent_old p0 hm0, a1, a2⟩,
              by simp [hqp, hs.2.1],
              fun hv hd => by simp only [applyProtoOut_proc, hqp, ite_false] at hv hd ⊢
                              exact hs.2.2.1 hv hd,
              fun v0 hi => by simp only [applyProtoOut_proc, hqp, ite_false] at hi
                              exact hs.2.2.2 v0 hi⟩
        twoB_pos_sound := fun q b w coord hb h => by
          have hs := hinv.twoB_pos_sound q b w coord hb (hno_new_2b q b w coord h)
          exact ⟨by obtain ⟨p0, hm0, h2a⟩ := hs.1; exact ⟨p0, hsent_old p0 hm0, h2a⟩,
            (by
              by_cases hqp : q = p
              · simpa [st, hqp] using hs.2
              · simpa [hqp] using hs.2)⟩
        vbal_pos_sound := fun q hd hv => by
          by_cases hqp : q = p
          · subst hqp; simp at hd
          · simp only [applyProtoOut_proc, hqp, ite_false] at hd hv ⊢
            obtain ⟨w, hw, p0, hm0, h2a⟩ := hinv.vbal_pos_sound q hd hv
            exact ⟨w, hw, p0, hsent_old p0 hm0, h2a⟩
        vbal_zero_sound := fun q w hd hv hval' => by
          by_cases hqp : q = p
          · subst hqp; simp at hd
          · simp only [applyProtoOut_proc, hqp, ite_false] at hd hv hval' ⊢
            obtain ⟨pr, hpr, p0, hm0, a1, a2, a3⟩ := hinv.vbal_zero_sound q w hd hv hval'
            exact ⟨pr, hpr, p0, hsent_old p0 hm0, a1, a2, a3⟩
        fastChosen_sound := fun q w h => by
          by_cases hqp : q = p
          · subst hqp
            simp only [fastChosen_iff, applyProtoOut_fastDecided, ite_true, Option.some.injEq] at h
            subst h
            refine ⟨hfd.2.2.trans (Finset.one_le_card.mpr ⟨q, Finset.mem_insert_self _ _⟩),
              by simp, by simp,
              by simp, fun w' p' h2b => ?_⟩
            have := (hinv.twoB0_sound q w' p' (hno_new_2b q 0 w' p' h2b)).2.1
            rw [hval_none] at this; cases this
          · simp only [fastChosen_iff, applyProtoOut_fastDecided, hqp, ite_false] at h
            have hs := hinv.fastChosen_sound q w h
            exact ⟨hs.1.trans (Finset.card_le_card (fastVoteSet_mono hsent_old q w)),
              by simp [hqp, hs.2.1],
              by simp [hqp, hs.2.2.1],
              by simp [hqp, hs.2.2.2.1],
              fun w' p' h2b => hs.2.2.2.2 w' p' (hno_new_2b q 0 w' p' h2b)⟩
        oneB_sound := fun q b r ⟨pkt, hm, a1, a2⟩ => by
          have hs := hinv.oneB_sound q b r
            ⟨pkt, hno_other pkt hm (fun _ hc => by rw [a2] at hc; cases hc)
              (fun _ hc => by rw [a2] at hc; cases hc) (fun _ hc => by rw [a2] at hc; cases hc),
              a1, a2⟩
          refine ⟨hs.1,
            (by
              by_cases hqp : q = p
              · subst hqp; simp only [applyProtoOut_proc, ite_true]
                have := hs.2.1; dsimp only [st] at *; omega
              · simpa [hqp] using hs.2.1),
            hs.2.2.1, fun w hw => isProposed_mono hprop_mono (hs.2.2.2.1 w hw),
            fun w hw => isProposed_mono hprop_mono (hs.2.2.2.2.1 w hw),
            fun hd hv => by
              obtain ⟨w, hw, p0, hm0, h2a⟩ := hs.2.2.2.2.2.1 hd hv
              exact ⟨w, hw, p0, hsent_old p0 hm0, h2a⟩,
            fun hd hv w hval' => by
              obtain ⟨pr, hpr, p0, hm0, b1, b2, b3⟩ := hs.2.2.2.2.2.2.1 hd hv w hval'
              exact ⟨pr, hpr, p0, hsent_old p0 hm0, b1, b2, b3⟩,
            fun w pr h2b => hs.2.2.2.2.2.2.2.1 w pr (hno_new_2b q 0 w pr h2b),
            fun w hfc => by
              by_cases hqp : q = p
              · subst hqp; have := hs.2.1; have := hs.1; dsimp only [st] at *; omega
              · simp only [fastChosen_iff, applyProtoOut_fastDecided, hqp, ite_false] at hfc
                exact hs.2.2.2.2.2.2.2.2.1 w hfc,
            fun b₀ w coord hb0 hlt h2b =>
              hs.2.2.2.2.2.2.2.2.2 b₀ w coord hb0 hlt (hno_new_2b q b₀ w coord h2b)⟩ }
    · -- `st.val = none`, `¬ hfd`: sets `initial := some v`, `knownVal`, emits `Propose` + `Wakeup`
      simp only [hfd, ↓reduceIte]
      set u' := applyProtoOut
        { u with proposed := fun q => if q = p then some v else u.proposed q } p t
        { nextState := { st with knownVal := st.knownVal.or (some v), initial := some v }
          outgoing := broadcastOthers ord p (.propose v) ++ broadcastOthers ord p (.wakeup v)
          decideVal := none } none
      have hsent_old : ∀ pkt ∈ u.sent, pkt ∈ u'.sent := fun _ hm => List.mem_append_left _ hm
      have hno_other : ∀ pkt ∈ u'.sent,
          (∀ w, pkt.pkt.body ≠ .propose w) → (∀ w, pkt.pkt.body ≠ .wakeup w) → pkt ∈ u.sent := by
        intro pkt hm h1 h2
        rcases List.mem_append.mp hm with ha | hb
        · exact ha
        · obtain ⟨_, _, ho⟩ := mem_mkTimedPackets_iff.mp hb
          rcases List.mem_append.mp ho with h1' | h2'
          · exact False.elim (h1 v ((mem_broadcastOthers_iff ord p _ _).mp h1').2)
          · exact False.elim (h2 v ((mem_broadcastOthers_iff ord p _ _).mp h2').2)
      have hno_new_2b : ∀ q b w coord, SentTwoB u' q b w coord → SentTwoB u q b w coord :=
        fun q b w coord ⟨pkt, hm, a1, a2, a3⟩ =>
          ⟨pkt, hno_other pkt hm (fun _ hc => by rw [a3] at hc; cases hc)
            (fun _ hc => by rw [a3] at hc; cases hc), a1, a2, a3⟩
      refine {
        vbal_le_bal := fun q => by
          by_cases hqp : q = p
          · subst hqp; simp only [u', applyProtoOut_proc, ite_true]
            have := hinv.vbal_le_bal q; dsimp only [st] at *; omega
          · simpa [u', hqp] using hinv.vbal_le_bal q
        initial_eq_proposed := fun q w h => by
          by_cases hqp : q = p
          · subst hqp
            simp only [u', applyProtoOut_proc, applyProtoOut_proposed, ite_true,
              Option.some.injEq] at h ⊢
            exact h
          · simp only [u', applyProtoOut_proc, applyProtoOut_proposed, hqp, ite_false] at h ⊢
            exact hinv.initial_eq_proposed q w h
        knownVal_proposed := fun q w h => by
          by_cases hqp : q = p
          · subst hqp; simp only [u', applyProtoOut_proc, ite_true] at h
            cases hk : st.knownVal with
            | some w0 =>
              rw [hk] at h; simp only [Option.or, Option.some.injEq] at h
              exact isProposed_mono hprop_mono (hinv.knownVal_proposed q w (h ▸ hk))
            | none =>
              rw [hk] at h; simp only [Option.or, Option.some.injEq] at h; exact h ▸ hv_prop
          · simp only [u', applyProtoOut_proc, hqp, ite_false] at h
            exact isProposed_mono hprop_mono (hinv.knownVal_proposed q w h)
        val_proposed := fun q w h => by
          by_cases hqp : q = p
          · subst hqp; simp only [u', applyProtoOut_proc, st, ite_true] at h
            exact isProposed_mono hprop_mono (hinv.val_proposed q w h)
          · simp only [u', applyProtoOut_proc, hqp, ite_false] at h
            exact isProposed_mono hprop_mono (hinv.val_proposed q w h)
        decided_proposed := fun q w h => by
          by_cases hqp : q = p
          · subst hqp; simp only [u', applyProtoOut_proc, st, ite_true] at h
            exact isProposed_mono hprop_mono (hinv.decided_proposed q w h)
          · simp only [u', applyProtoOut_proc, hqp, ite_false] at h
            exact isProposed_mono hprop_mono (hinv.decided_proposed q w h)
        decisions_sound := fun q w h => by
          simp only [u', applyProtoOut_decisions, List.append_nil] at h
          have hs := hinv.decisions_sound q w h
          exact ⟨isProposed_mono hprop_mono hs.1,
            (by
              by_cases hqp : q = p
              · simpa [u', st, hqp] using hs.2
              · simpa [u', hqp] using hs.2)⟩
        propose_sound := fun q w ⟨pkt, hm, hs, hb⟩ => by
          rcases List.mem_append.mp hm with h1 | h2
          · have hp := hinv.propose_sound q w ⟨pkt, h1, hs, hb⟩
            by_cases hqp : q = p
            · subst hqp; rw [hinit_none] at hp; cases hp
            · simp [u', hqp, hp]
          · obtain ⟨hsrc, _, ho⟩ := mem_mkTimedPackets_iff.mp h2
            rcases List.mem_append.mp ho with h1' | h2'
            · have := (mem_broadcastOthers_iff ord p _ _).mp h1'
              rw [hb] at this; injection this.2 with hw; subst hw
              rw [← hs, hsrc]; simp [u']
            · have := (mem_broadcastOthers_iff ord p _ _).mp h2'; rw [hb] at this; cases this.2
        wakeup_proposed := fun pkt hm w hb => by
          rcases List.mem_append.mp hm with h1 | h2
          · exact isProposed_mono hprop_mono (hinv.wakeup_proposed pkt h1 w hb)
          · obtain ⟨_, _, ho⟩ := mem_mkTimedPackets_iff.mp h2
            rcases List.mem_append.mp ho with h1' | h2'
            · have := (mem_broadcastOthers_iff ord p _ _).mp h1'; rw [hb] at this; cases this.2
            · have := (mem_broadcastOthers_iff ord p _ _).mp h2'
              rw [hb] at this; injection this.2 with hw; exact hw ▸ hv_prop
        decide_proposed := fun w ⟨pkt, hm, hb⟩ =>
          isProposed_mono hprop_mono (hinv.decide_proposed w
            ⟨pkt, hno_other pkt hm (fun _ hc => by rw [hb] at hc; cases hc)
              (fun _ hc => by rw [hb] at hc; cases hc), hb⟩)
        twoA_sound := fun pkt hm b w hb => by
          have hs := hinv.twoA_sound pkt
            (hno_other pkt hm (fun _ hc => by rw [hb] at hc; cases hc)
              (fun _ hc => by rw [hb] at hc; cases hc)) b w hb
          exact ⟨hs.1, hs.2.1,
            by by_cases hqp : pkt.pkt.src = p <;> simpa [u', st, hqp] using hs.2.2.1,
            isProposed_mono hprop_mono hs.2.2.2⟩
        twoA_unique := fun b v₁ v₂ ⟨p1, h1, hb1⟩ ⟨p2, h2, hb2⟩ =>
          hinv.twoA_unique b v₁ v₂
            ⟨p1, hno_other p1 h1 (fun _ hc => by rw [hb1] at hc; cases hc)
              (fun _ hc => by rw [hb1] at hc; cases hc), hb1⟩
            ⟨p2, hno_other p2 h2 (fun _ hc => by rw [hb2] at hc; cases hc)
              (fun _ hc => by rw [hb2] at hc; cases hc), hb2⟩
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
        twoB0_sound := fun q w r h => by
          have hs := hinv.twoB0_sound q w r (hno_new_2b q 0 w r h)
          by_cases hqp : q = p
          · subst hqp; have := hs.2.1; rw [hval_none] at this; cases this
          · exact ⟨by obtain ⟨p0, hm0, a1, a2⟩ := hs.1; exact ⟨p0, hsent_old p0 hm0, a1, a2⟩,
              by simp [u', hqp, hs.2.1],
              fun hv hd => by simp only [u', applyProtoOut_proc, hqp, ite_false] at hv hd ⊢
                              exact hs.2.2.1 hv hd,
              fun v0 hi => by simp only [u', applyProtoOut_proc, hqp, ite_false] at hi
                              exact hs.2.2.2 v0 hi⟩
        twoB_pos_sound := fun q b w coord hb h => by
          have hs := hinv.twoB_pos_sound q b w coord hb (hno_new_2b q b w coord h)
          exact ⟨by obtain ⟨p0, hm0, h2a⟩ := hs.1; exact ⟨p0, hsent_old p0 hm0, h2a⟩,
            (by
              by_cases hqp : q = p
              · simpa [u', st, hqp] using hs.2
              · simpa [u', hqp] using hs.2)⟩
        vbal_pos_sound := fun q hd hv => by
          by_cases hqp : q = p
          · subst hqp; simp only [u', applyProtoOut_proc, st, ite_true] at hd hv ⊢
            obtain ⟨w, hw, p0, hm0, h2a⟩ := hinv.vbal_pos_sound q hd hv
            exact ⟨w, hw, p0, hsent_old p0 hm0, h2a⟩
          · simp only [u', applyProtoOut_proc, hqp, ite_false] at hd hv ⊢
            obtain ⟨w, hw, p0, hm0, h2a⟩ := hinv.vbal_pos_sound q hd hv
            exact ⟨w, hw, p0, hsent_old p0 hm0, h2a⟩
        vbal_zero_sound := fun q w hd hv hval' => by
          by_cases hqp : q = p
          · subst hqp; simp only [u', applyProtoOut_proc, st, ite_true] at hd hv hval' ⊢
            obtain ⟨pr, hpr, p0, hm0, a1, a2, a3⟩ := hinv.vbal_zero_sound q w hd hv hval'
            exact ⟨pr, hpr, p0, hsent_old p0 hm0, a1, a2, a3⟩
          · simp only [u', applyProtoOut_proc, hqp, ite_false] at hd hv hval' ⊢
            obtain ⟨pr, hpr, p0, hm0, a1, a2, a3⟩ := hinv.vbal_zero_sound q w hd hv hval'
            exact ⟨pr, hpr, p0, hsent_old p0 hm0, a1, a2, a3⟩
        fastChosen_sound := fun q w h => by
          have hs := hinv.fastChosen_sound q w h
          by_cases hqp : q = p
          · subst hqp; have := hs.2.2.1; rw [hval_none] at this; cases this
          · exact ⟨hs.1.trans (Finset.card_le_card (fastVoteSet_mono hsent_old q w)),
              by simp [u', hqp, hs.2.1],
              by simp [u', hqp, hs.2.2.1],
              by simp [u', hqp, hs.2.2.2.1],
              fun w' p' h2b => hs.2.2.2.2 w' p' (hno_new_2b q 0 w' p' h2b)⟩
        oneB_sound := fun q b r ⟨pkt, hm, a1, a2⟩ => by
          have hs := hinv.oneB_sound q b r
            ⟨pkt, hno_other pkt hm (fun _ hc => by rw [a2] at hc; cases hc)
              (fun _ hc => by rw [a2] at hc; cases hc), a1, a2⟩
          exact ⟨hs.1, (by
            by_cases hqp : q = p
            · simpa [u', st, hqp] using hs.2.1
            · simpa [u', hqp] using hs.2.1),
            hs.2.2.1, fun w hw => isProposed_mono hprop_mono (hs.2.2.2.1 w hw),
            fun w hw => isProposed_mono hprop_mono (hs.2.2.2.2.1 w hw),
            fun hd hv => by
              obtain ⟨w, hw, p0, hm0, h2a⟩ := hs.2.2.2.2.2.1 hd hv
              exact ⟨w, hw, p0, hsent_old p0 hm0, h2a⟩,
            fun hd hv w hval' => by
              obtain ⟨pr, hpr, p0, hm0, b1, b2, b3⟩ := hs.2.2.2.2.2.2.1 hd hv w hval'
              exact ⟨pr, hpr, p0, hsent_old p0 hm0, b1, b2, b3⟩,
            fun w pr h2b => hs.2.2.2.2.2.2.2.1 w pr (hno_new_2b q 0 w pr h2b),
            hs.2.2.2.2.2.2.2.2.1,
            fun b₀ w coord hb0 hlt h2b =>
              hs.2.2.2.2.2.2.2.2.2 b₀ w coord hb0 hlt (hno_new_2b q b₀ w coord h2b)⟩ }
  · -- `st.val.isSome`: updates `knownVal`, emits `Wakeup(v)`, and relays existing `st.decided`.
    obtain ⟨w, hvw⟩ : ∃ w, st.val = some w :=
      Option.ne_none_iff_exists'.mp (fun h => by simp [h] at hval)
    rw [fastOnPropose_of_val_some ord e p t v w st hvw]
    simp only [hval, Bool.false_eq_true, false_and, ↓reduceIte]
    have hbase : StateInv isObj ord f e (applyProtoOut
        { u with proposed := fun q => if q = p then some v else u.proposed q } p t
        { nextState := { st with knownVal := st.knownVal.or (some v) }
          outgoing := broadcastOthers ord p (.wakeup v)
          decideVal := none } none) :=
      stateInv_of_harmless hinv
        (fun q => by by_cases h : q = p <;> simp [h, st])
        (fun q => by by_cases h : q = p <;> simp [h, st])
        (fun q => by by_cases h : q = p <;> simp [h, st])
        (fun q => by by_cases h : q = p <;> simp [h, st])
        (fun q => by by_cases h : q = p <;> simp [h, st])
        (fun q => by by_cases h : q = p <;> simp [h, st])
        (fun q b hb => by
          by_cases h : q = p
          · subst h; simpa [st] using hb
          · simpa [h] using hb)
        hprop_mono (by simp) rfl
        (fun _ hm => List.mem_append_left _ hm)
        (fun pkt hm hnot => by
          rcases List.mem_append.mp hm with h1 | h2
          · exact False.elim (hnot h1)
          · obtain ⟨_, _, ho⟩ := mem_mkTimedPackets_iff.mp h2
            exact Or.inr (Or.inr ⟨v, ((mem_broadcastOthers_iff ord p _ _).mp ho).2, hv_prop⟩))
        (fun q w hw => by
          by_cases h : q = p
          · subst h; simp only [applyProtoOut_proc, ite_true] at hw
            cases hk : st.knownVal with
            | some w0 =>
              rw [hk] at hw; simp only [Option.or] at hw
              exact isProposed_mono hprop_mono (hinv.knownVal_proposed q w (hk.trans hw))
            | none =>
              rw [hk] at hw; simp only [Option.or] at hw
              injection hw with hw; subst hw; exact hv_prop
          · simp only [applyProtoOut_proc, h, ite_false] at hw
            exact isProposed_mono hprop_mono (hinv.knownVal_proposed q w hw))
        (fun q b w r hr => by
          by_cases h : q = p
          · subst h; exact hinv.twoBs_sound q b w r (by simpa [st] using hr)
          · exact hinv.twoBs_sound q b w r (by simpa [h] using hr))
        (fun q b r ent he => by
          by_cases h : q = p
          · subst h; exact hinv.oneBs_sound q b r ent (by simpa [st] using he)
          · exact hinv.oneBs_sound q b r ent (by simpa [h] using he))
    refine { hbase with
      decisions_sound := fun q z hz => by
        cases hd : st.decided with
        | none =>
          have h1 : (q, z) ∈ u.decisions := by simpa [hd] using hz
          have hs := hinv.decisions_sound q z h1
          exact ⟨isProposed_mono hprop_mono hs.1, by
            by_cases hqp : q = p
            · subst hqp; have := hs.2; rw [show u.proc q = st from rfl, hd] at this; cases this
            · simp [hqp, hs.2]⟩
        | some w =>
          simp only [applyProtoOut_decisions, hd, List.mem_append, List.mem_singleton,
            Prod.mk.injEq] at hz
          rcases hz with h1 | ⟨hqp, hwz⟩
          · have hs := hinv.decisions_sound q z h1
            exact ⟨isProposed_mono hprop_mono hs.1, by
              by_cases hqp' : q = p
              · subst hqp'
                simp only [applyProtoOut_proc, ite_true]
                exact hd.symm.trans hs.2
              · simp [hqp', hs.2]⟩
          · subst hqp; subst hwz
            exact ⟨isProposed_mono hprop_mono (hinv.decided_proposed q z hd), by
              simp⟩ }

end Papers.arxiv_2505_03627
