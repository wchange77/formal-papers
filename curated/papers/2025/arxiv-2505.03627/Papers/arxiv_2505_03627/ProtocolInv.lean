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
import Papers.arxiv_2505_03627.ProtocolInvTick
import Papers.arxiv_2505_03627.ProtocolInvRecvA

/-!
# Unified Trace Invariants and Run Embeddings for the Figure 1 Protocol

Completes `StateInv` preservation for `oneB` and `twoB` messages, proves `stateInv_step` and
`stateInv_trace` across all valid traces, and embeds every valid prefix of a `TaskRun` or
`ObjectRun` into `ValidTrace`.

## Main results

* `stateInv_step`, `stateInv_trace`: `StateInv` holds along every valid protocol trace.
* `taskRun_to_validTrace`, `objectRun_to_validTrace`: embeddings of `TaskRun` and `ObjectRun`
  executions into `ValidTrace`.
-/

public section

namespace Papers.arxiv_2505_03627

private theorem stateInv_step_recv_oneB {P V : Type*} [Fintype P] [DecidableEq P] [LinearOrder V]
    {isObj : Bool} {ord : P ≃ Fin (Fintype.card P)} {Δ f e : ℕ}
    {u : ProtoState P V} (hinv : StateInv isObj ord f e u)
    {p : P} {t : ℕ} {src : P} (b vbal_q : ℕ) (val_q : Option V) (prop_q : Option P)
    (dec_q : Option V)
    (hva : ValidAct isObj u (.recv p t src (.oneB b vbal_q val_q prop_q dec_q))) :
    StateInv isObj ord f e
      (stepProto isObj ord Δ f e u (.recv p t src (.oneB b vbal_q val_q prop_q dec_q))) := by
  obtain ⟨pkt_in, hpkt_mem, hpkt_src, hpkt_dest, hpkt_body⟩ := hva
  rw [stepProto_recv]; dsimp only []; rw [fastOnRecv_oneB]; dsimp only []
  set st := u.proc p
  let ent : OneBEntry P V := ⟨vbal_q, val_q, prop_q, dec_q⟩
  have h1b_in : SentOneB u src b ent := ⟨pkt_in, hpkt_mem, hpkt_src, hpkt_body⟩
  let oneBs' : ℕ → P → Option (OneBEntry P V) :=
    if (st.oneBs b src).isNone then
      fun b' q => if b' = b ∧ q = src then some ent else st.oneBs b' q
    else st.oneBs
  have honeBs'_sound : ∀ b' q r, oneBs' b' q = some r → SentOneB u q b' r := by
    intro b' q r h
    dsimp only [oneBs'] at h
    by_cases hn : (st.oneBs b src).isNone = true
    · simp only [hn, ↓reduceIte] at h
      by_cases hmatch : b' = b ∧ q = src
      · simp only [hmatch, and_self, ↓reduceIte, Option.some.injEq] at h
        exact hmatch.1 ▸ hmatch.2 ▸ h ▸ h1b_in
      · simp only [hmatch, ↓reduceIte] at h; exact hinv.oneBs_sound p b' q r h
    · simp only [hn] at h; exact hinv.oneBs_sound p b' q r h
  set st1 : FastLocalState P V := { st with oneBs := oneBs' }
  let Q := oneBQuorum st1 b
  -- Helper for updating only `oneBs` (no outgoing messages).
  have hst1_only : StateInv isObj ord f e
      (applyProtoOut u p t { nextState := st1, outgoing := [], decideVal := none } none) :=
    stateInv_of_harmless hinv
      (fun q => by by_cases h : q = p <;> simp [h, st1, st])
      (fun q => by by_cases h : q = p <;> simp [h, st1, st])
      (fun q => by by_cases h : q = p <;> simp [h, st1, st])
      (fun q => by by_cases h : q = p <;> simp [h, st1, st])
      (fun q => by by_cases h : q = p <;> simp [h, st1, st])
      (fun q => by by_cases h : q = p <;> simp [h, st1, st])
      (fun q b' hb => by
        by_cases h : q = p
        · subst h; simpa [st1, st] using hb
        · simpa [h] using hb)
      (fun _ _ h => h) (by simp) rfl
      (fun _ hm => List.mem_append_left _ hm)
      (fun pkt hm hnot => by
        simp only [applyProtoOut_sent, mkTimedPackets_nil, List.append_nil] at hm
        exact False.elim (hnot hm))
      (fun q w hw => by
        by_cases h : q = p
        · subst h; exact hinv.knownVal_proposed q w (by simpa [st1, st] using hw)
        · exact hinv.knownVal_proposed q w (by simpa [h] using hw))
      (fun q b' w r hr => by
        by_cases h : q = p
        · subst h; exact hinv.twoBs_sound q b' w r (by simpa [st1, st] using hr)
        · exact hinv.twoBs_sound q b' w r (by simpa [h] using hr))
      (fun q b' r ent he => by
        by_cases h : q = p
        · subst h; exact honeBs'_sound b' r ent (by simpa [st1] using he)
        · exact hinv.oneBs_sound q b' r ent (by simpa [h] using he))
  change StateInv isObj ord f e
    (applyProtoOut u p t
      (if 0 < b ∧ b % Fintype.card P = (ord p).1 ∧ (!st.sent2A b) = true ∧
          Q.card = Fintype.card P - f then
        match chooseProposal isObj f e Q (oneBs' b) st.initial st.knownVal with
        | some v =>
          let sent2A' : ℕ → Bool := fun b' => if b' = b then true else st.sent2A b'
          { nextState := { st1 with sent2A := sent2A' }
            outgoing := broadcastAll ord (.twoA b v), decideVal := none }
        | none => { nextState := st1, outgoing := [], decideVal := none }
      else { nextState := st1, outgoing := [], decideVal := none }) none)
  by_cases hcond : 0 < b ∧ b % Fintype.card P = (ord p).1 ∧ (!st.sent2A b) = true ∧
      Q.card = Fintype.card P - f
  · rw [ite_eq_left_iff.mpr (fun hn => False.elim (hn hcond))]
    cases hch : chooseProposal isObj f e Q (oneBs' b) st.initial st.knownVal with
    | none => exact hst1_only
    | some v =>
      dsimp only []
      have hv_prop : IsProposed u v := chooseProposal_proposed hinv
        (fun q _ r hr => honeBs'_sound b q r hr) hch
      have hno_prior_2a : ∀ w, ¬ SentTwoA u b w := by
        rintro w ⟨pkt, hm, hb⟩
        have hs := hinv.twoA_sound pkt hm b w hb
        have hsrc_eq : pkt.pkt.src = p := ballotOwner_unique ord hs.2.1 hcond.2.1
        have hs2 := hs.2.2.1; rw [hsrc_eq] at hs2
        have hns := hcond.2.2.1; rw [hs2] at hns; cases hns
      let sent2A' : ℕ → Bool := fun b' => if b' = b then true else st.sent2A b'
      set u' := applyProtoOut u p t
        { nextState := { st1 with sent2A := sent2A' }
          outgoing := broadcastAll ord (.twoA b v), decideVal := none } none
      have hsent_old : ∀ pkt ∈ u.sent, pkt ∈ u'.sent := fun _ hm => List.mem_append_left _ hm
      have hno_other : ∀ pkt ∈ u'.sent, pkt.pkt.body ≠ .twoA b v → pkt ∈ u.sent := by
        intro pkt hm hne
        rcases List.mem_append.mp hm with h1 | h2
        · exact h1
        · obtain ⟨_, _, ho⟩ := mem_mkTimedPackets_iff.mp h2
          exact False.elim (hne ((mem_broadcastAll_iff ord _ _).mp ho))
      refine {
        vbal_le_bal := fun q => by
          by_cases hqp : q = p
          · subst hqp; simp [u', st1, st, hinv.vbal_le_bal]
          · simp [u', hqp, hinv.vbal_le_bal]
        initial_eq_proposed := fun q w h => by
          by_cases hqp : q = p
          · subst hqp; simp only [u', applyProtoOut_proc, st1, st, ite_true] at h
            exact hinv.initial_eq_proposed q w h
          · simp only [u', applyProtoOut_proc, hqp, ite_false] at h
            exact hinv.initial_eq_proposed q w h
        knownVal_proposed := fun q w h => by
          by_cases hqp : q = p
          · subst hqp; simp only [u', applyProtoOut_proc, st1, st, ite_true] at h
            exact hinv.knownVal_proposed q w h
          · simp only [u', applyProtoOut_proc, hqp, ite_false] at h
            exact hinv.knownVal_proposed q w h
        val_proposed := fun q w h => by
          by_cases hqp : q = p
          · subst hqp; simp only [u', applyProtoOut_proc, st1, st, ite_true] at h
            exact hinv.val_proposed q w h
          · simp only [u', applyProtoOut_proc, hqp, ite_false] at h
            exact hinv.val_proposed q w h
        decided_proposed := fun q w h => by
          by_cases hqp : q = p
          · subst hqp; simp only [u', applyProtoOut_proc, st1, st, ite_true] at h
            exact hinv.decided_proposed q w h
          · simp only [u', applyProtoOut_proc, hqp, ite_false] at h
            exact hinv.decided_proposed q w h
        decisions_sound := fun q w h => by
          simp only [u', applyProtoOut_decisions, List.append_nil] at h
          have hs := hinv.decisions_sound q w h
          exact ⟨hs.1, (by
            by_cases hqp : q = p
            · simpa [u', st1, st, hqp] using hs.2
            · simpa [u', hqp] using hs.2)⟩
        propose_sound := fun q w ⟨pkt, hm, a1, a2⟩ => by
          have hp := hinv.propose_sound q w
            ⟨pkt, hno_other pkt hm (by rw [a2]; intro h; cases h), a1, a2⟩
          by_cases hqp : q = p
          · simpa [u', st1, st, hqp] using hp
          · simp [u', hqp, hp]
        wakeup_proposed := fun pkt hm w hb =>
          hinv.wakeup_proposed pkt (hno_other pkt hm (by rw [hb]; intro h; cases h)) w hb
        decide_proposed := fun w ⟨pkt, hm, hb⟩ =>
          hinv.decide_proposed w ⟨pkt, hno_other pkt hm (by rw [hb]; intro h; cases h), hb⟩
        twoA_sound := fun pkt hm b' w hb => by
          rcases List.mem_append.mp hm with hm_old | hm_new
          · have hs := hinv.twoA_sound pkt hm_old b' w hb
            refine ⟨hs.1, hs.2.1, ?_, hs.2.2.2⟩
            by_cases hqp : pkt.pkt.src = p
            · simp only [u', applyProtoOut_proc, hqp, ite_true, sent2A']
              by_cases hbb : b' = b
              · simp [hbb]
              · simpa [hbb, hqp, st] using hs.2.2.1
            · simp only [u', applyProtoOut_proc, hqp, ite_false]; exact hs.2.2.1
          · obtain ⟨hsrc, _, ho⟩ := mem_mkTimedPackets_iff.mp hm_new
            have heq := (mem_broadcastAll_iff ord _ _).mp ho
            rw [hb] at heq; injection heq with hb_eq hw_eq
            subst hb_eq; subst hw_eq
            exact ⟨hcond.1, hsrc.symm ▸ hcond.2.1, by rw [hsrc]; simp [u', sent2A'],
              hv_prop⟩
        twoA_unique := fun b' v₁ v₂ ⟨p1, h1, hb1⟩ ⟨p2, h2, hb2⟩ => by
          by_cases hbb : b' = b
          · subst hbb
            have hv1 : v₁ = v := by
              rcases List.mem_append.mp h1 with h1' | h1'
              · exact False.elim (hno_prior_2a v₁ ⟨p1, h1', hb1⟩)
              · obtain ⟨_, _, ho⟩ := mem_mkTimedPackets_iff.mp h1'
                have heq := (mem_broadcastAll_iff ord _ _).mp ho
                rw [hb1] at heq; injection heq
            have hv2 : v₂ = v := by
              rcases List.mem_append.mp h2 with h2' | h2'
              · exact False.elim (hno_prior_2a v₂ ⟨p2, h2', hb2⟩)
              · obtain ⟨_, _, ho⟩ := mem_mkTimedPackets_iff.mp h2'
                have heq := (mem_broadcastAll_iff ord _ _).mp ho
                rw [hb2] at heq; injection heq
            exact hv1.trans hv2.symm
          · exact hinv.twoA_unique b' v₁ v₂
              ⟨p1, hno_other p1 h1 (by rw [hb1]; intro h; injection h with h0; exact hbb h0), hb1⟩
              ⟨p2, hno_other p2 h2 (by rw [hb2]; intro h; injection h with h0; exact hbb h0), hb2⟩
        twoBs_sound := fun q b' w r h => by
          have h' : (u.proc q).twoBs b' w r = true := by
            by_cases hqp : q = p
            · subst hqp; simpa [u', st1, st] using h
            · simpa [u', hqp] using h
          obtain ⟨pkt, hm, a1, a2, a3⟩ := hinv.twoBs_sound q b' w r h'
          exact ⟨pkt, hsent_old pkt hm, a1, a2, a3⟩
        oneBs_sound := fun q b' r ent' h => by
          have h0 : SentOneB u r b' ent' := by
            by_cases hqp : q = p
            · subst hqp; simp only [u', applyProtoOut_proc, st1, st, ite_true] at h
              exact honeBs'_sound b' r ent' h
            · simp only [u', applyProtoOut_proc, hqp, ite_false] at h
              exact hinv.oneBs_sound q b' r ent' h
          obtain ⟨pkt, hm, a1, a2⟩ := h0; exact ⟨pkt, hsent_old pkt hm, a1, a2⟩
        twoB0_sound := fun q w r ⟨pkt, hm, a1, a2, a3⟩ => by
          have hs := hinv.twoB0_sound q w r
            ⟨pkt, hno_other pkt hm (by rw [a3]; intro h; cases h), a1, a2, a3⟩
          exact ⟨by obtain ⟨p0, hm0, b1, b2⟩ := hs.1; exact ⟨p0, hsent_old p0 hm0, b1, b2⟩,
            by
              by_cases hqp : q = p
              · simpa [u', st1, st, hqp] using hs.2.1
              · simp [u', hqp, hs.2.1],
            fun hv hd => by
              by_cases hqp : q = p
              · subst hqp; simp only [u', applyProtoOut_proc, st1, st, ite_true] at hv hd ⊢
                exact hs.2.2.1 hv hd
              · simp only [u', applyProtoOut_proc, hqp, ite_false] at hv hd ⊢
                exact hs.2.2.1 hv hd,
            fun v0 hi => by
              by_cases hqp : q = p
              · subst hqp; simp only [u', applyProtoOut_proc, st1, st, ite_true] at hi
                exact hs.2.2.2 v0 hi
              · simp only [u', applyProtoOut_proc, hqp, ite_false] at hi
                exact hs.2.2.2 v0 hi⟩
        twoB_pos_sound := fun q b' w coord hb ⟨pkt, hm, a1, a2, a3⟩ => by
          have hs := hinv.twoB_pos_sound q b' w coord hb
            ⟨pkt, hno_other pkt hm (by rw [a3]; intro h; cases h), a1, a2, a3⟩
          exact ⟨by obtain ⟨p0, hm0, h2a⟩ := hs.1; exact ⟨p0, hsent_old p0 hm0, h2a⟩,
            (by
              by_cases hqp : q = p
              · simpa [u', st1, st, hqp] using hs.2
              · simpa [u', hqp] using hs.2)⟩
        vbal_pos_sound := fun q hd hv => by
          by_cases hqp : q = p
          · subst hqp; simp only [u', applyProtoOut_proc, st1, st, ite_true] at hd hv ⊢
            obtain ⟨w, hw, p0, hm0, h2a⟩ := hinv.vbal_pos_sound q hd hv
            exact ⟨w, hw, p0, hsent_old p0 hm0, h2a⟩
          · simp only [u', applyProtoOut_proc, hqp, ite_false] at hd hv ⊢
            obtain ⟨w, hw, p0, hm0, h2a⟩ := hinv.vbal_pos_sound q hd hv
            exact ⟨w, hw, p0, hsent_old p0 hm0, h2a⟩
        vbal_zero_sound := fun q w hd hv hval' => by
          by_cases hqp : q = p
          · subst hqp; simp only [u', applyProtoOut_proc, st1, st, ite_true] at hd hv hval' ⊢
            obtain ⟨pr, hpr, p0, hm0, a1, a2, a3⟩ := hinv.vbal_zero_sound q w hd hv hval'
            exact ⟨pr, hpr, p0, hsent_old p0 hm0, a1, a2, a3⟩
          · simp only [u', applyProtoOut_proc, hqp, ite_false] at hd hv hval' ⊢
            obtain ⟨pr, hpr, p0, hm0, a1, a2, a3⟩ := hinv.vbal_zero_sound q w hd hv hval'
            exact ⟨pr, hpr, p0, hsent_old p0 hm0, a1, a2, a3⟩
        fastChosen_sound := fun q w h => by
          have hs := hinv.fastChosen_sound q w h
          exact ⟨hs.1.trans (Finset.card_le_card (fastVoteSet_mono hsent_old q w)),
            by
              by_cases hqp : q = p
              · simpa [u', st1, st, hqp] using hs.2.1
              · simp [u', hqp, hs.2.1],
            by
              by_cases hqp : q = p
              · simpa [u', st1, st, hqp] using hs.2.2.1
              · simp [u', hqp, hs.2.2.1],
            by
              by_cases hqp : q = p
              · simpa [u', st1, st, hqp] using hs.2.2.2.1
              · simp [u', hqp, hs.2.2.2.1],
            fun w' p' ⟨p0, hm0, a1, a2, a3⟩ => hs.2.2.2.2 w' p'
              ⟨p0, hno_other p0 hm0 (by rw [a3]; intro h; cases h), a1, a2, a3⟩⟩
        oneB_sound := fun q b' r ⟨pkt, hm, a1, a2⟩ => by
          have hs := hinv.oneB_sound q b' r
            ⟨pkt, hno_other pkt hm (by rw [a2]; intro h; cases h), a1, a2⟩
          exact ⟨hs.1, (by
            by_cases hqp : q = p
            · simpa [u', st1, st, hqp] using hs.2.1
            · simpa [u', hqp] using hs.2.1),
            hs.2.2.1, hs.2.2.2.1, hs.2.2.2.2.1,
            fun hd hv => by
              obtain ⟨w, hw, p0, hm0, h2a⟩ := hs.2.2.2.2.2.1 hd hv
              exact ⟨w, hw, p0, hsent_old p0 hm0, h2a⟩,
            fun hd hv w hval' => by
              obtain ⟨pr, hpr, p0, hm0, c1, c2, c3⟩ := hs.2.2.2.2.2.2.1 hd hv w hval'
              exact ⟨pr, hpr, p0, hsent_old p0 hm0, c1, c2, c3⟩,
            fun w pr ⟨p0, hm0, c1, c2, c3⟩ => hs.2.2.2.2.2.2.2.1 w pr
              ⟨p0, hno_other p0 hm0 (by rw [c3]; intro h; cases h), c1, c2, c3⟩,
            hs.2.2.2.2.2.2.2.2.1,
            fun b₀ w coord hb0 hlt ⟨p0, hm0, c1, c2, c3⟩ =>
              hs.2.2.2.2.2.2.2.2.2 b₀ w coord hb0 hlt
                ⟨p0, hno_other p0 hm0 (by rw [c3]; intro h; cases h), c1, c2, c3⟩⟩ }
  · rw [ite_eq_right_iff.mpr (fun hc => False.elim (hcond hc))]; exact hst1_only

private theorem stateInv_step_recv_twoB {P V : Type*} [Fintype P] [DecidableEq P] [LinearOrder V]
    {isObj : Bool} {ord : P ≃ Fin (Fintype.card P)} {Δ f e : ℕ}
    {u : ProtoState P V} (hinv : StateInv isObj ord f e u)
    {p : P} {t : ℕ} {src : P} (b : ℕ) (v : V)
    (hva : ValidAct isObj u (.recv p t src (.twoB b v))) :
    StateInv isObj ord f e (stepProto isObj ord Δ f e u (.recv p t src (.twoB b v))) := by
  obtain ⟨pkt_in, hpkt_mem, hpkt_src, hpkt_dest, hpkt_body⟩ := hva
  rw [stepProto_recv]; dsimp only []; rw [fastOnRecv_twoB]; dsimp only []
  set st := u.proc p
  have h2b_in : SentTwoB u src b v p := ⟨pkt_in, hpkt_mem, hpkt_src, hpkt_dest, hpkt_body⟩
  let twoBs' : ℕ → V → P → Bool := fun b' v' q =>
    if b' = b ∧ v' = v ∧ q = src then true else st.twoBs b' v' q
  have htwoBs'_sound : ∀ b' v' q, twoBs' b' v' q = true → SentTwoB u q b' v' p := by
    intro b' v' q h
    dsimp only [twoBs'] at h
    by_cases hm : b' = b ∧ v' = v ∧ q = src
    · exact hm.1 ▸ hm.2.1 ▸ hm.2.2 ▸ h2b_in
    · simp only [hm, ↓reduceIte] at h; exact hinv.twoBs_sound p b' v' q h
  set st1 : FastLocalState P V := { st with twoBs := twoBs' }
  let voters := twoBVoters st1 b v
  have hv_prop : IsProposed u v := by
    by_cases hb0 : b = 0
    · subst hb0
      have hsp := (hinv.twoB0_sound src v p h2b_in).1
      exact ⟨p, hinv.initial_eq_proposed p v (hinv.propose_sound p v hsp)⟩
    · obtain ⟨pkt2a, hm2a, hb2a⟩ := (hinv.twoB_pos_sound src b v p (by omega) h2b_in).1
      exact (hinv.twoA_sound pkt2a hm2a b v hb2a).2.2.2
  let fastCond : Prop :=
    b = 0 ∧ st.bal = 0 ∧ st.initial = some v ∧ Fintype.card P - e ≤ (insert p voters).card ∧
      (st.val = none ∨ st.val = some v)
  let slowCond : Prop := 0 < b ∧ Fintype.card P - f ≤ voters.card
  by_cases htrig : st.decided.isNone = true ∧ (fastCond ∨ slowCond)
  · have hdec_none : st.decided = none := Option.isNone_iff_eq_none.mp htrig.1
    have hfast_iff : ∀ hb0 : b = 0,
        (st.decided.isNone = true ∧ st.bal = 0 ∧ st.initial = some v ∧
          Fintype.card P - e ≤ (insert p (twoBVoters { st with twoBs := fun b' w r =>
            if b' = 0 ∧ w = v ∧ r = src then true else st.twoBs b' w r } 0 v)).card ∧
          (st.val = none ∨ st.val = some v)) := by
      intro hb0; subst hb0
      rcases htrig.2 with hf | hs
      · exact ⟨htrig.1, hf.2.1, hf.2.2.1, hf.2.2.2.1, hf.2.2.2.2⟩
      · omega
    -- Unify both `b = 0` (fast decision) and `b > 0` (slow decision).
    suffices StateInv isObj ord f e (applyProtoOut u p t
        { nextState := { st1 with val := some v, decided := some v }
          outgoing := broadcastOthers ord p (.decide v), decideVal := some v }
        (if b = 0 then some v else none)) by
      convert this using 2
      · exact ite_eq_left_iff.mpr (fun hn => False.elim (hn htrig))
      · cases b with
        | zero =>
          simp only [↓reduceIte, ite_eq_left_iff]
          intro hn; exact False.elim (hn (hfast_iff rfl))
        | succ m => rfl
    set u' := applyProtoOut u p t
      { nextState := { st1 with val := some v, decided := some v }
        outgoing := broadcastOthers ord p (.decide v), decideVal := some v }
      (if b = 0 then some v else none)
    have hsent_old : ∀ pkt ∈ u.sent, pkt ∈ u'.sent := fun _ hm => List.mem_append_left _ hm
    have hno_other : ∀ pkt ∈ u'.sent, pkt.pkt.body ≠ .decide v → pkt ∈ u.sent := by
      intro pkt hm hne
      rcases List.mem_append.mp hm with h1 | h2
      · exact h1
      · obtain ⟨_, _, ho⟩ := mem_mkTimedPackets_iff.mp h2
        exact False.elim (hne ((mem_broadcastOthers_iff ord p _ _).mp ho).2)
    refine {
      vbal_le_bal := fun q => by
        by_cases hqp : q = p
        · subst hqp; simp [u', st1, st, hinv.vbal_le_bal]
        · simp [u', hqp, hinv.vbal_le_bal]
      initial_eq_proposed := fun q w h => by
        by_cases hqp : q = p
        · subst hqp; simp only [u', applyProtoOut_proc, st1, st, ite_true] at h
          exact hinv.initial_eq_proposed q w h
        · simp only [u', applyProtoOut_proc, hqp, ite_false] at h
          exact hinv.initial_eq_proposed q w h
      knownVal_proposed := fun q w h => by
        by_cases hqp : q = p
        · subst hqp; simp only [u', applyProtoOut_proc, st1, st, ite_true] at h
          exact hinv.knownVal_proposed q w h
        · simp only [u', applyProtoOut_proc, hqp, ite_false] at h
          exact hinv.knownVal_proposed q w h
      val_proposed := fun q w h => by
        by_cases hqp : q = p
        · subst hqp; simp only [u', applyProtoOut_proc, ite_true, Option.some.injEq] at h
          exact h ▸ hv_prop
        · simp only [u', applyProtoOut_proc, hqp, ite_false] at h; exact hinv.val_proposed q w h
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
        · simpa [u', st1, st, hqp] using hp
        · simp [u', hqp, hp]
      wakeup_proposed := fun pkt hm w hb =>
        hinv.wakeup_proposed pkt (hno_other pkt hm (by rw [hb]; intro h; cases h)) w hb
      decide_proposed := fun w ⟨pkt, hm, hb⟩ => by
        rcases List.mem_append.mp hm with h1 | h2
        · exact hinv.decide_proposed w ⟨pkt, h1, hb⟩
        · obtain ⟨_, _, ho⟩ := mem_mkTimedPackets_iff.mp h2
          have := (mem_broadcastOthers_iff ord p _ _).mp ho
          rw [hb] at this; injection this.2 with hw; exact hw ▸ hv_prop
      twoA_sound := fun pkt hm b' w hb => by
        have hs := hinv.twoA_sound pkt (hno_other pkt hm (by rw [hb]; intro h; cases h)) b' w hb
        exact ⟨hs.1, hs.2.1,
          by
            by_cases hqp : pkt.pkt.src = p <;>
              simpa [u', st1, st, hqp] using hs.2.2.1,
          hs.2.2.2⟩
      twoA_unique := fun b' v₁ v₂ ⟨p1, h1, hb1⟩ ⟨p2, h2, hb2⟩ =>
        hinv.twoA_unique b' v₁ v₂
          ⟨p1, hno_other p1 h1 (by rw [hb1]; intro h; cases h), hb1⟩
          ⟨p2, hno_other p2 h2 (by rw [hb2]; intro h; cases h), hb2⟩
      twoBs_sound := fun q b' w r h => by
        have h0 : SentTwoB u r b' w q := by
          by_cases hqp : q = p
          · subst hqp; simp only [u', applyProtoOut_proc, st1, st, ite_true] at h
            exact htwoBs'_sound b' w r h
          · simp only [u', applyProtoOut_proc, hqp, ite_false] at h
            exact hinv.twoBs_sound q b' w r h
        obtain ⟨pkt, hm, a1, a2, a3⟩ := h0; exact ⟨pkt, hsent_old pkt hm, a1, a2, a3⟩
      oneBs_sound := fun q b' r ent h => by
        have h' : (u.proc q).oneBs b' r = some ent := by
          by_cases hqp : q = p
          · subst hqp; simpa [u', st1, st] using h
          · simpa [u', hqp] using h
        obtain ⟨pkt, hm, a1, a2⟩ := hinv.oneBs_sound q b' r ent h'
        exact ⟨pkt, hsent_old pkt hm, a1, a2⟩
      twoB0_sound := fun q w r ⟨pkt, hm, a1, a2, a3⟩ => by
        have hs := hinv.twoB0_sound q w r
          ⟨pkt, hno_other pkt hm (by rw [a3]; intro h; cases h), a1, a2, a3⟩
        exact ⟨by obtain ⟨p0, hm0, b1, b2⟩ := hs.1; exact ⟨p0, hsent_old p0 hm0, b1, b2⟩,
          by
            by_cases hqp : q = p
            · simp [u', hqp]
            · simp [u', hqp, hs.2.1],
          fun hv hd => by
            by_cases hqp : q = p
            · subst hqp; simp [u'] at hd
            · simp only [u', applyProtoOut_proc, hqp, ite_false] at hv hd ⊢; exact hs.2.2.1 hv hd,
          fun v0 hi => by
            by_cases hqp : q = p
            · subst hqp; simp only [u', applyProtoOut_proc, st1, st, ite_true] at hi
              exact hs.2.2.2 v0 hi
            · simp only [u', applyProtoOut_proc, hqp, ite_false] at hi
              exact hs.2.2.2 v0 hi⟩
      twoB_pos_sound := fun q b' w coord hb ⟨pkt, hm, a1, a2, a3⟩ => by
        have hs := hinv.twoB_pos_sound q b' w coord hb
          ⟨pkt, hno_other pkt hm (by rw [a3]; intro h; cases h), a1, a2, a3⟩
        exact ⟨by obtain ⟨p0, hm0, h2a⟩ := hs.1; exact ⟨p0, hsent_old p0 hm0, h2a⟩,
          (by
            by_cases hqp : q = p
            · simpa [u', st1, st, hqp] using hs.2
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
        by_cases hb0 : b = 0
        · subst hb0
          have hf := hfast_iff rfl
          by_cases hqp : q = p
          · subst hqp
            simp only [fastChosen_iff, u', applyProtoOut_fastDecided, ↓reduceIte,
              Option.some.injEq] at h
            subst h
            have hsub_fv : insert q (twoBVoters st1 0 v) ⊆ FastVoteSet u' q v := by
              intro r hr
              rw [Finset.mem_insert, mem_twoBVoters_iff] at hr
              rw [mem_fastVoteSet_iff]
              rcases hr with rfl | htb
              · exact Or.inl rfl
              · obtain ⟨pkt0, hm0, a1, a2, a3⟩ := htwoBs'_sound 0 v r htb
                exact Or.inr ⟨pkt0, hsent_old pkt0 hm0, a1, a2, a3⟩
            refine ⟨hf.2.2.2.1.trans (Finset.card_le_card hsub_fv),
              by simp [u', st1, st, hf.2.2.1],
              by simp [u'], by simp [u'],
              fun w' p' ⟨p0, hm0, a1, a2, a3⟩ => ?_⟩
            have hs2 := hinv.twoB0_sound q w' p'
              ⟨p0, hno_other p0 hm0 (by rw [a3]; intro h; cases h), a1, a2, a3⟩
            have hvbal0 : st.vbal = 0 := by
              have := hinv.vbal_le_bal q; have := hf.2.1; dsimp only [st] at *; omega
            have hval_w' : st.val = some w' := (hs2.2.2.1 hvbal0 hdec_none).1
            rcases hf.2.2.2.2 with hnone | hsome
            · rw [hnone] at hval_w'; cases hval_w'
            · rw [hsome] at hval_w'; injection hval_w' with hvw; exact hvw.symm
          · simp only [fastChosen_iff, u', applyProtoOut_fastDecided, ↓reduceIte, hqp] at h
            have hs := hinv.fastChosen_sound q w h
            exact ⟨hs.1.trans (Finset.card_le_card (fastVoteSet_mono hsent_old q w)),
              by simp [u', hqp, hs.2.1],
              by simp [u', hqp, hs.2.2.1],
              by simp [u', hqp, hs.2.2.2.1],
              fun w' p' ⟨p0, hm0, a1, a2, a3⟩ => hs.2.2.2.2 w' p'
                ⟨p0, hno_other p0 hm0 (by rw [a3]; intro h; cases h), a1, a2, a3⟩⟩
        · simp only [fastChosen_iff, u', applyProtoOut_fastDecided, hb0, ↓reduceIte] at h
          have hs := hinv.fastChosen_sound q w h
          by_cases hqp : q = p
          · subst hqp; have := hs.2.2.2.1; rw [hdec_none] at this; cases this
          · exact ⟨hs.1.trans (Finset.card_le_card (fastVoteSet_mono hsent_old q w)),
              by simp [u', hqp, hs.2.1],
              by simp [u', hqp, hs.2.2.1],
              by simp [u', hqp, hs.2.2.2.1],
              fun w' p' ⟨p0, hm0, a1, a2, a3⟩ => hs.2.2.2.2 w' p'
                ⟨p0, hno_other p0 hm0 (by rw [a3]; intro h; cases h), a1, a2, a3⟩⟩
      oneB_sound := fun q b' r ⟨pkt, hm, a1, a2⟩ => by
        have hs := hinv.oneB_sound q b' r
          ⟨pkt, hno_other pkt hm (by rw [a2]; intro h; cases h), a1, a2⟩
        refine ⟨hs.1, (by
          by_cases hqp : q = p
          · simpa [u', st1, st, hqp] using hs.2.1
          · simpa [u', hqp] using hs.2.1),
          hs.2.2.1, hs.2.2.2.1, hs.2.2.2.2.1,
          fun hd hv => by
            obtain ⟨w, hw, p0, hm0, h2a⟩ := hs.2.2.2.2.2.1 hd hv
            exact ⟨w, hw, p0, hsent_old p0 hm0, h2a⟩,
          fun hd hv w hval' => by
            obtain ⟨pr, hpr, p0, hm0, c1, c2, c3⟩ := hs.2.2.2.2.2.2.1 hd hv w hval'
            exact ⟨pr, hpr, p0, hsent_old p0 hm0, c1, c2, c3⟩,
          fun w pr ⟨p0, hm0, c1, c2, c3⟩ => hs.2.2.2.2.2.2.2.1 w pr
            ⟨p0, hno_other p0 hm0 (by rw [c3]; intro h; cases h), c1, c2, c3⟩,
          fun w hfc => ?_,
          fun b₀ w coord hb0 hlt ⟨p0, hm0, c1, c2, c3⟩ =>
            hs.2.2.2.2.2.2.2.2.2 b₀ w coord hb0 hlt
              ⟨p0, hno_other p0 hm0 (by rw [c3]; intro h; cases h), c1, c2, c3⟩⟩
        by_cases hb0 : b = 0
        · subst hb0
          have hf := hfast_iff rfl
          by_cases hqp : q = p
          · subst hqp; have := hs.1; have := hs.2.1; rw [hf.2.1] at this; omega
          · simp only [fastChosen_iff, u', applyProtoOut_fastDecided, ↓reduceIte, hqp] at hfc
            exact hs.2.2.2.2.2.2.2.2.1 w hfc
        · simp only [fastChosen_iff, u', applyProtoOut_fastDecided, hb0, ↓reduceIte] at hfc
          exact hs.2.2.2.2.2.2.2.2.1 w hfc }
  · -- `¬ htrig`: only updates `twoBs`!
    suffices StateInv isObj ord f e
        (applyProtoOut u p t { nextState := st1, outgoing := [], decideVal := none } none) by
      convert this using 2
      · exact ite_eq_right_iff.mpr (fun hc => False.elim (htrig hc))
      · cases b with
        | zero =>
          simp only [ite_eq_right_iff]
          intro hc
          exact False.elim (htrig ⟨hc.1, Or.inl ⟨rfl, hc.2.1, hc.2.2.1, hc.2.2.2.1, hc.2.2.2.2⟩⟩)
        | succ _ => rfl
    exact stateInv_of_harmless hinv
      (fun q => by by_cases h : q = p <;> simp [h, st1, st])
      (fun q => by by_cases h : q = p <;> simp [h, st1, st])
      (fun q => by by_cases h : q = p <;> simp [h, st1, st])
      (fun q => by by_cases h : q = p <;> simp [h, st1, st])
      (fun q => by by_cases h : q = p <;> simp [h, st1, st])
      (fun q => by by_cases h : q = p <;> simp [h, st1, st])
      (fun q b' hb => by
        by_cases h : q = p
        · subst h; simpa [st1, st] using hb
        · simpa [h] using hb)
      (fun _ _ h => h) (by simp) rfl
      (fun _ hm => List.mem_append_left _ hm)
      (fun pkt hm hnot => by
        simp only [applyProtoOut_sent, mkTimedPackets_nil, List.append_nil] at hm
        exact False.elim (hnot hm))
      (fun q w hw => by
        by_cases h : q = p
        · subst h; exact hinv.knownVal_proposed q w (by simpa [st1, st] using hw)
        · exact hinv.knownVal_proposed q w (by simpa [h] using hw))
      (fun q b' w r hr => by
        by_cases h : q = p
        · subst h; exact htwoBs'_sound b' w r (by simpa [st1] using hr)
        · exact hinv.twoBs_sound q b' w r (by simpa [h] using hr))
      (fun q b' r ent he => by
        by_cases h : q = p
        · subst h; exact hinv.oneBs_sound q b' r ent (by simpa [st1, st] using he)
        · exact hinv.oneBs_sound q b' r ent (by simpa [h] using he))

/-- Every valid single-step `ProtoAct` preserves `StateInv`. -/
theorem stateInv_step {P V : Type*} [Fintype P] [DecidableEq P] [LinearOrder V]
    {isObj : Bool} {ord : P ≃ Fin (Fintype.card P)} {Δ f e : ℕ}
    {u : ProtoState P V} (hinv : StateInv isObj ord f e u)
    {a : ProtoAct P V} (hva : ValidAct isObj u a) :
    StateInv isObj ord f e (stepProto isObj ord Δ f e u a) := by
  cases a with
  | tick p t => exact stateInv_step_tick hinv p t
  | propose p t v => exact stateInv_step_propose hinv hva
  | recv p t src msg =>
    cases msg with
    | heartbeat ts => exact stateInv_step_recv_heartbeat hinv ts hva
    | wakeup v => exact stateInv_step_recv_wakeup hinv v hva
    | propose v => exact stateInv_step_recv_propose hinv v hva
    | decide v => exact stateInv_step_recv_decide hinv v hva
    | oneA b => exact stateInv_step_recv_oneA hinv b hva
    | twoA b v => exact stateInv_step_recv_twoA hinv b v hva
    | oneB b vbal_q val_q prop_q dec_q =>
      exact stateInv_step_recv_oneB hinv b vbal_q val_q prop_q dec_q hva
    | twoB b v => exact stateInv_step_recv_twoB hinv b v hva

/-- `StateInv` is preserved across any valid trace `tr`. -/
theorem stateInv_trace {P V : Type*} [Fintype P] [DecidableEq P] [LinearOrder V]
    {isObj : Bool} {ord : P ≃ Fin (Fintype.card P)} {Δ f e : ℕ}
    {u₀ : ProtoState P V} (h0 : StateInv isObj ord f e u₀)
    {tr : List (ProtoAct P V)} (hv : ValidTrace isObj ord Δ f e u₀ tr) :
    StateInv isObj ord f e (runTrace isObj ord Δ f e u₀ tr) := by
  induction tr generalizing u₀ with
  | nil => exact h0
  | cons a rest ih => exact ih (stateInv_step h0 hv.1) hv.2

/-! ### Embeddings from `TaskRun` and `ObjectRun` into `ValidTrace` -/

/-- Every reachable state of `fastTaskProtocol` is the endpoint of a `ValidTrace` from
`protoInitTask r.inp` with identical `proc`, `sent`, and `decisions`. -/
theorem taskRun_to_validTrace {P V : Type*} [Fintype P] [DecidableEq P] [LinearOrder V]
    (ord : P ≃ Fin (Fintype.card P)) (Δ f e : ℕ)
    {r : TaskRun P V} (hval : r.Valid (fastTaskProtocol ord Δ f e) Δ f) (t : ℕ) :
    ∃ tr : List (ProtoAct P V),
      ValidTrace false ord Δ f e (protoInitTask r.inp) tr ∧
      let u := runTrace false ord Δ f e (protoInitTask r.inp) tr
      u.proc = (r.stateBefore (fastTaskProtocol ord Δ f e) t).proc ∧
      u.sent = (r.stateBefore (fastTaskProtocol ord Δ f e) t).sent ∧
      u.decisions = (r.stateBefore (fastTaskProtocol ord Δ f e) t).decisions := by
  let π := fastTaskProtocol (V := V) ord Δ f e
  induction t with
  | zero => exact ⟨[], trivial, rfl, rfl, rfl⟩
  | succ k ih =>
    obtain ⟨tr, htr_val, hp, hs, hd⟩ := ih
    let u₀ := runTrace false ord Δ f e (protoInitTask r.inp) tr
    have hstep_list : ∀ (acts : List (TaskAction P))
        (ts : TaskState P (FastLocalState P V) (FastMsg P V) V) (u : ProtoState P V),
        π.ListEnabled k ts acts → u.proc = ts.proc → u.sent = ts.sent →
        u.decisions = ts.decisions →
        ∃ tr2 : List (ProtoAct P V),
          ValidTrace false ord Δ f e u tr2 ∧
          let u' := runTrace false ord Δ f e u tr2
          u'.proc = (π.stepList k ts acts).proc ∧
          u'.sent = (π.stepList k ts acts).sent ∧
          u'.decisions = (π.stepList k ts acts).decisions := by
      intro acts
      induction acts with
      | nil => intro ts u _ hp' hs' hd'; exact ⟨[], trivial, hp', hs', hd'⟩
      | cons a rest iha =>
        intro ts u hen hp' hs' hd'
        cases a with
        | crash _ =>
          exact iha (π.stepAction k ts (.crash _)) u hen.2 hp' hs' hd'
        | tick p =>
          have hv1 : ValidAct false u (.tick p k) := trivial
          obtain ⟨tr2, htr2, hp2, hs2, hd2⟩ := iha (π.stepAction k ts (.tick p))
            (stepProto false ord Δ f e u (.tick p k)) hen.2
            (by funext q; by_cases hqp : q = p <;>
              simp [stepProto_tick, TaskProtocol.stepAction_tick, π, hp', hqp])
            (by simp [stepProto_tick, TaskProtocol.stepAction_tick, π, hp', hs'])
            (by
              rw [stepProto_tick, TaskProtocol.stepAction_tick]
              simp only [applyProtoOut_decisions, TaskState.applyOut_decisions, π,
                fastTaskProtocol_onTick, hp', hd']
              cases (fastOnTick false ord Δ e p k (ts.proc p)).decideVal <;> simp)
          exact ⟨.tick p k :: tr2, ⟨hv1, htr2⟩, hp2, hs2, hd2⟩
        | deliver id =>
          obtain ⟨pkt, hget, _, _⟩ := hen.1
          have hv1 : ValidAct false u (.recv pkt.pkt.dest k pkt.pkt.src pkt.pkt.body) :=
            ⟨pkt, hs'.symm ▸ List.mem_of_getElem? hget, rfl, rfl, rfl⟩
          obtain ⟨tr2, htr2, hp2, hs2, hd2⟩ := iha (π.stepAction k ts (.deliver id))
            (stepProto false ord Δ f e u (.recv pkt.pkt.dest k pkt.pkt.src pkt.pkt.body)) hen.2
            (by funext q; by_cases hqp : q = pkt.pkt.dest <;>
              simp [stepProto_recv, TaskProtocol.stepAction_deliver_some π hget,
                π, hp', hqp])
            (by simp [stepProto_recv, TaskProtocol.stepAction_deliver_some π hget,
              π, hp', hs'])
            (by
              rw [stepProto_recv, TaskProtocol.stepAction_deliver_some π hget]
              simp only [applyProtoOut_decisions, TaskState.applyOut_decisions, π,
                fastTaskProtocol_onRecv, hp', hd']
              cases (fastOnRecv false ord f e pkt.pkt.dest k pkt.pkt.src pkt.pkt.body
                (ts.proc pkt.pkt.dest)).decideVal <;> simp)
          exact ⟨.recv pkt.pkt.dest k pkt.pkt.src pkt.pkt.body :: tr2, ⟨hv1, htr2⟩, hp2, hs2, hd2⟩
    obtain ⟨tr2, htr2, hp2, hs2, hd2⟩ := hstep_list (r.events k) (r.stateBefore π k) u₀
      (hval.enabled k) hp hs hd
    refine ⟨tr ++ tr2, (validTrace_append false ord Δ f e _ tr tr2).mpr ⟨htr_val, htr2⟩, ?_, ?_, ?_⟩
    · rw [runTrace_append]; exact hp2
    · rw [runTrace_append]; exact hs2
    · rw [runTrace_append]; exact hd2

/-- Every reachable state of `fastObjectProtocol` is the endpoint of a `ValidTrace` from
`protoInitObj` with identical `proc`, `sent`, `proposed`, and with every `returned p = some v`
recorded in `decisions` (and every response in `history` backed by `decisions`). -/
theorem objectRun_to_validTrace {P V : Type*} [Fintype P] [DecidableEq P] [LinearOrder V]
    (ord : P ≃ Fin (Fintype.card P)) (Δ f e : ℕ)
    {r : ObjectRun P V} (hval : r.Valid (fastObjectProtocol ord Δ f e) Δ f) (t : ℕ) :
    ∃ tr : List (ProtoAct P V),
      ValidTrace true ord Δ f e protoInitObj tr ∧
      let u := runTrace true ord Δ f e protoInitObj tr
      u.proc = (r.stateBefore (fastObjectProtocol ord Δ f e) t).proc ∧
      u.sent = (r.stateBefore (fastObjectProtocol ord Δ f e) t).sent ∧
      u.proposed = (r.stateBefore (fastObjectProtocol ord Δ f e) t).proposed ∧
      (∀ p v, (r.stateBefore (fastObjectProtocol ord Δ f e) t).returned p = some v →
        (p, v) ∈ u.decisions) := by
  let π := fastObjectProtocol (V := V) ord Δ f e
  induction t with
  | zero => exact ⟨[], trivial, rfl, rfl, rfl, fun _ _ h => by cases h⟩
  | succ k ih =>
    obtain ⟨tr, htr_val, hp, hs, hpr, hret⟩ := ih
    let u₀ := runTrace true ord Δ f e protoInitObj tr
    have hstep_list : ∀ (acts : List (ObjectAction P V))
        (os : ObjectState P (FastLocalState P V) (FastMsg P V) V) (u : ProtoState P V),
        π.ListEnabled k os acts → u.proc = os.proc → u.sent = os.sent →
        u.proposed = os.proposed → (∀ p v, os.returned p = some v → (p, v) ∈ u.decisions) →
        ∃ tr2 : List (ProtoAct P V),
          ValidTrace true ord Δ f e u tr2 ∧
          let u' := runTrace true ord Δ f e u tr2
          u'.proc = (π.stepList k os acts).proc ∧
          u'.sent = (π.stepList k os acts).sent ∧
          u'.proposed = (π.stepList k os acts).proposed ∧
          (∀ p v, (π.stepList k os acts).returned p = some v → (p, v) ∈ u'.decisions) := by
      intro acts
      induction acts with
      | nil => intro os u _ hp' hs' hpr' hret'; exact ⟨[], trivial, hp', hs', hpr', hret'⟩
      | cons a rest iha =>
        intro os u hen hp' hs' hpr' hret'
        cases a with
        | crash _ =>
          exact iha (π.stepAction k os (.crash _)) u hen.2 hp' hs' hpr' hret'
        | tick p =>
          have hv1 : ValidAct true u (.tick p k) := trivial
          obtain ⟨tr2, htr2, hp2, hs2, hpr2, hret2⟩ := iha (π.stepAction k os (.tick p))
            (stepProto true ord Δ f e u (.tick p k)) hen.2
            (by funext q; by_cases hqp : q = p <;>
              simp [stepProto_tick, ObjectProtocol.stepAction_tick, π, hp', hqp])
            (by simp [stepProto_tick, ObjectProtocol.stepAction_tick, π, hp', hs'])
            hpr'
            (fun q w hqw => by
              rw [stepProto_tick]
              simp only [applyProtoOut_decisions, List.mem_append]
              by_cases hqp : q = p
              · subst hqp
                rw [ObjectProtocol.stepAction_tick] at hqw
                simp only [ObjectState.applyOut_returned, ite_true] at hqw
                cases h1 : os.proposed q <;> cases h2 : os.returned q <;>
                  cases h3 : (π.onTick q k (os.proc q)).decideVal <;>
                  simp only [h1, h2, h3] at hqw
                · cases hqw
                · cases hqw
                · exact Or.inl (hret' q w (hqw ▸ h2))
                · exact Or.inl (hret' q w (hqw ▸ h2))
                · cases hqw
                · injection hqw with hw; subst hw
                  simp only [π, fastObjectProtocol_onTick] at h3
                  exact Or.inr (by simp [hp', h3])
                · exact Or.inl (hret' q w (hqw ▸ h2))
                · exact Or.inl (hret' q w (hqw ▸ h2))
              · rw [ObjectProtocol.stepAction_tick] at hqw
                simp only [ObjectState.applyOut_returned, hqp, ite_false] at hqw
                exact Or.inl (hret' q w hqw))
          exact ⟨.tick p k :: tr2, ⟨hv1, htr2⟩, hp2, hs2, hpr2, hret2⟩
        | propose p v =>
          have hv1 : ValidAct true u (.propose p k v) := ⟨rfl, hpr'.symm ▸ hen.1.2⟩
          obtain ⟨tr2, htr2, hp2, hs2, hpr2, hret2⟩ := iha (π.stepAction k os (.propose p v))
            (stepProto true ord Δ f e u (.propose p k v)) hen.2
            (by funext q; by_cases hqp : q = p <;>
              simp [stepProto_propose, ObjectProtocol.stepAction_propose, π, hp', hqp])
            (by simp [stepProto_propose, ObjectProtocol.stepAction_propose, π, hp', hs'])
            (by funext q; by_cases hqp : q = p <;>
              simp [stepProto_propose, ObjectProtocol.stepAction_propose, hpr', hqp])
            (fun q w hqw => by
              rw [stepProto_propose]
              simp only [applyProtoOut_decisions, List.mem_append]
              by_cases hqp : q = p
              · subst hqp
                rw [ObjectProtocol.stepAction_propose] at hqw
                simp only [ObjectState.applyOut_returned, ite_true] at hqw
                cases h2 : os.returned q <;>
                  cases h3 : (π.onPropose q k v (os.proc q)).decideVal <;>
                  simp only [h2, h3] at hqw
                · cases hqw
                · injection hqw with hw; subst hw
                  simp only [π, fastObjectProtocol_onPropose] at h3
                  exact Or.inr (by simp [hp', h3])
                · exact Or.inl (hret' q w (hqw ▸ h2))
                · exact Or.inl (hret' q w (hqw ▸ h2))
              · rw [ObjectProtocol.stepAction_propose] at hqw
                simp only [ObjectState.applyOut_returned, hqp, ite_false] at hqw
                exact Or.inl (hret' q w hqw))
          exact ⟨.propose p k v :: tr2, ⟨hv1, htr2⟩, hp2, hs2, hpr2, hret2⟩
        | deliver id =>
          obtain ⟨pkt, hget, _, _⟩ := hen.1
          have hv1 : ValidAct true u (.recv pkt.pkt.dest k pkt.pkt.src pkt.pkt.body) :=
            ⟨pkt, hs'.symm ▸ List.mem_of_getElem? hget, rfl, rfl, rfl⟩
          obtain ⟨tr2, htr2, hp2, hs2, hpr2, hret2⟩ := iha (π.stepAction k os (.deliver id))
            (stepProto true ord Δ f e u (.recv pkt.pkt.dest k pkt.pkt.src pkt.pkt.body)) hen.2
            (by funext q; by_cases hqp : q = pkt.pkt.dest <;>
              simp [stepProto_recv, ObjectProtocol.stepAction_deliver_some π hget,
                π, hp', hqp])
            (by simp [stepProto_recv, ObjectProtocol.stepAction_deliver_some π hget,
              π, hp', hs'])
            (by rw [stepProto_recv, ObjectProtocol.stepAction_deliver_some π hget]; exact hpr')
            (fun q w hqw => by
              rw [stepProto_recv]
              simp only [applyProtoOut_decisions, List.mem_append]
              by_cases hqp : q = pkt.pkt.dest
              · subst hqp
                rw [ObjectProtocol.stepAction_deliver_some π hget] at hqw
                simp only [ObjectState.applyOut_returned, ite_true] at hqw
                cases h1 : os.proposed pkt.pkt.dest <;> cases h2 : os.returned pkt.pkt.dest <;>
                  cases h3 : (π.onRecv pkt.pkt.dest k pkt.pkt.src pkt.pkt.body
                    (os.proc pkt.pkt.dest)).decideVal <;>
                  simp only [h1, h2, h3] at hqw
                · cases hqw
                · cases hqw
                · exact Or.inl (hret' pkt.pkt.dest w (hqw ▸ h2))
                · exact Or.inl (hret' pkt.pkt.dest w (hqw ▸ h2))
                · cases hqw
                · injection hqw with hw; subst hw
                  simp only [π, fastObjectProtocol_onRecv] at h3
                  exact Or.inr (by simp [hp', h3])
                · exact Or.inl (hret' pkt.pkt.dest w (hqw ▸ h2))
                · exact Or.inl (hret' pkt.pkt.dest w (hqw ▸ h2))
              · rw [ObjectProtocol.stepAction_deliver_some π hget] at hqw
                simp only [ObjectState.applyOut_returned, hqp, ite_false] at hqw
                exact Or.inl (hret' q w hqw))
          exact ⟨.recv pkt.pkt.dest k pkt.pkt.src pkt.pkt.body :: tr2, ⟨hv1, htr2⟩, hp2, hs2, hpr2,
            hret2⟩
    obtain ⟨tr2, htr2, hp2, hs2, hpr2, hret2⟩ := hstep_list (r.events k) (r.stateBefore π k) u₀
      (hval.enabled k) hp hs hpr hret
    refine ⟨tr ++ tr2, (validTrace_append true ord Δ f e _ tr tr2).mpr ⟨htr_val, htr2⟩,
      ?_, ?_, ?_, ?_⟩
    · rw [runTrace_append]; exact hp2
    · rw [runTrace_append]; exact hs2
    · rw [runTrace_append]; exact hpr2
    · rw [runTrace_append]; exact hret2

end Papers.arxiv_2505_03627
