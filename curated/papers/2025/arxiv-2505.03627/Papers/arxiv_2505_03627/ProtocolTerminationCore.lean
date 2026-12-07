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

public import Papers.arxiv_2505_03627.ProtocolTerminationInv
import Mathlib.Tactic.Ring

/-!
# Unified Slow-Path Convergence for the Figure 1 / Section C.1 Consensus Protocol

Proves the unified slow-path termination theorem `liveRun_termination` for `LiveRun` under
`0 < Δ` and `2 * f + 1 ≤ |Π|`, using internal `Ω` stabilization (`liveRun_omega_strong`) and
fresh-ballot completion within a `5Δ` leader window (`main.tex:724-760`).

## Main results

* `liveRun_termination`: every correct process in a valid `LiveRun` with eventual fallback value
  availability eventually decides.
-/

public section

namespace Papers.arxiv_2505_03627

/-! ### Part 4: Unified Slow-Path Convergence Theorem (`liveRun_termination`) -/

/-- Helper: if `countP (isTick ℓ) (xs ++ .tick ℓ :: ys) ≤ 1`, then neither `xs` nor `ys`
contains `.tick ℓ`. -/
theorem not_mem_tick_of_split_countP {P V : Type*} [DecidableEq P]
    {ℓ : P} {xs ys : List (ObjectAction P V)}
    (hc : (xs ++ .tick ℓ :: ys).countP (ObjectAction.isTick ℓ) ≤ 1) :
    .tick ℓ ∉ xs ∧ .tick ℓ ∉ ys := by
  rw [List.countP_append, List.countP_cons] at hc
  have htick : ObjectAction.isTick (V := V) ℓ (.tick ℓ) = true := by simp
  simp only [htick, ↓reduceIte] at hc
  have hxs : xs.countP (ObjectAction.isTick ℓ) = 0 := by omega
  have hys : ys.countP (ObjectAction.isTick ℓ) = 0 := by omega
  constructor
  · intro hmem
    have hpos : 0 < xs.countP (ObjectAction.isTick ℓ) :=
      List.countP_pos_iff.mpr ⟨.tick ℓ, hmem, htick⟩
    omega
  · intro hmem
    have hpos : 0 < ys.countP (ObjectAction.isTick ℓ) :=
      List.countP_pos_iff.mpr ⟨.tick ℓ, hmem, htick⟩
    omega

/-- Helper invariant for Phase 1 of fresh ballot `b*`: if `AllBalBounded s b*`, no `.twoA b* _`
exists in `s.sent`, and every `.oneA b*` in `s.sent` comes from `ℓ`, then any process `q` whose
`bal` reaches `b*` has emitted `.oneB b*` to `ℓ`. -/
theorem liveStep_bal_eq_implies_oneB {P V : Type*} [Fintype P] [DecidableEq P] [LinearOrder V]
    (isObj : Bool) (ord : P ≃ Fin (Fintype.card P)) (Δ f e t : ℕ)
    {ℓ : P} {bStar : ℕ} {s : LiveState P V} {a : ObjectAction P V}
    (hbnd : AllBalBounded s bStar)
    (h1a_src : ∀ pkt ∈ s.sent, pkt.pkt.body = .oneA bStar → pkt.pkt.src = ℓ)
    (hno2a : ∀ pkt ∈ s.sent, ∀ v, pkt.pkt.body ≠ .twoA bStar v)
    (hinv : ∀ q, (s.proc q).bal = bStar →
      ∃ pkt ∈ s.sent, pkt.pkt.src = q ∧ pkt.pkt.dest = ℓ ∧
        ∃ vb vl pr dc, pkt.pkt.body = .oneB bStar vb vl pr dc) :
    ∀ q, ((liveStep isObj ord Δ f e t s a).proc q).bal = bStar →
      ∃ pkt ∈ (liveStep isObj ord Δ f e t s a).sent, pkt.pkt.src = q ∧ pkt.pkt.dest = ℓ ∧
        ∃ vb vl pr dc, pkt.pkt.body = .oneB bStar vb vl pr dc := by
  intro q hbal
  have hlift : (s.proc q).bal = bStar →
      ∃ pkt ∈ (liveStep isObj ord Δ f e t s a).sent, pkt.pkt.src = q ∧ pkt.pkt.dest = ℓ ∧
        ∃ vb vl pr dc, pkt.pkt.body = .oneB bStar vb vl pr dc := by
    intro h0
    obtain ⟨pkt, hm, a1, a2, rest⟩ := hinv q h0
    exact ⟨pkt, (liveStep_sent_prefix isObj ord Δ f e t s a).subset hm, a1, a2, rest⟩
  cases a with
  | crash _ => exact hlift hbal
  | tick p =>
    by_cases hqp : q = p
    · subst hqp
      have heq : (fastOnTick isObj ord Δ e q t (s.proc q)).nextState.bal = (s.proc q).bal := by
        by_cases hns : (!isObj) = true ∧ (!(s.proc q).started) = true
        · cases isObj with
          | true => exact False.elim (by cases hns.1)
          | false =>
            have hstf : (s.proc q).started = false := Bool.eq_false_iff.mpr (by
              intro h; rw [h] at hns; cases hns.2)
            rw [fastOnTick_task_not_started ord Δ e q t (s.proc q) hstf]; dsimp only []
            cases (s.proc q).initial <;> (split_ifs <;> rfl)
        · rw [fastOnTick_of_not_start _ _ _ _ _ _ _ hns]; split_ifs <;> rfl
      simp only [liveStep_tick, liveApplyOut_proc, ite_true, heq] at hbal
      exact hlift hbal
    · simp only [liveStep_tick, liveApplyOut_proc, hqp, ↓reduceIte] at hbal
      exact hlift hbal
  | propose p w =>
    by_cases hqp : q = p
    · subst hqp
      have heq : (fastOnPropose ord e q t w (s.proc q)).nextState.bal = (s.proc q).bal := by
        cases hv : (s.proc q).val with
        | none => rw [fastOnPropose_of_val_none _ _ _ _ _ _ hv]; split_ifs <;> rfl
        | some u => rw [fastOnPropose_of_val_some _ _ _ _ _ u _ hv]
      simp only [liveStep_propose, liveApplyOut_proc, ite_true, heq] at hbal
      exact hlift hbal
    · simp only [liveStep_propose, liveApplyOut_proc, hqp, ↓reduceIte] at hbal
      exact hlift hbal
  | deliver id =>
    cases hget : s.sent[id]? with
    | none =>
      rw [liveStep_deliver_none _ _ _ _ _ _ hget] at hbal
      exact hlift hbal
    | some pkt0 =>
      rw [liveStep_deliver_some _ _ _ _ _ _ hget] at hbal ⊢
      have hliftS : ∀ (xs : List (TimedPacket P (FastMsg P V))),
          (s.proc q).bal = bStar →
          ∃ pkt ∈ s.sent ++ xs, pkt.pkt.src = q ∧ pkt.pkt.dest = ℓ ∧
            ∃ vb vl pr dc, pkt.pkt.body = .oneB bStar vb vl pr dc := by
        intro xs h0
        obtain ⟨pkt, hm, a1, a2, rest⟩ := hinv q h0
        exact ⟨pkt, List.mem_append_left _ hm, a1, a2, rest⟩
      by_cases hqd : q = pkt0.pkt.dest
      · subst hqd; simp only [liveApplyOut_proc, ite_true] at hbal; rw [liveApplyOut_sent]
        cases hbd : pkt0.pkt.body with
        | propose _ | twoB _ _ | decide _ =>
          rw [hbd] at hbal
          first
          | (rw [fastOnRecv_propose] at hbal; dsimp only [] at hbal)
          | (rw [fastOnRecv_twoB] at hbal; dsimp only [] at hbal)
          | rw [fastOnRecv_decide] at hbal
          split_ifs at hbal <;> exact hliftS _ hbal
        | heartbeat _ | wakeup _ => rw [hbd] at hbal; exact hliftS _ hbal
        | oneB _ _ _ _ _ =>
          rw [hbd, fastOnRecv_oneB] at hbal; dsimp only [] at hbal
          split_ifs at hbal <;>
            first | exact hliftS _ hbal | (split at hbal <;> exact hliftS _ hbal)
        | twoA b0 v0 =>
          rw [hbd, fastOnRecv_twoA] at hbal
          split_ifs at hbal
          · subst hbal
            exact False.elim (hno2a pkt0 (List.mem_of_getElem? hget) v0 hbd)
          · exact hliftS _ hbal
        | oneA b0 =>
          rw [hbd] at hbal
          rw [fastOnRecv_oneA] at hbal ⊢
          split_ifs at hbal with hlt
          · subst hbal
            have hsrc_eq : pkt0.pkt.src = ℓ := h1a_src pkt0 (List.mem_of_getElem? hget) hbd
            refine ⟨⟨⟨pkt0.pkt.dest, pkt0.pkt.src,
                .oneB b0 (s.proc pkt0.pkt.dest).vbal (s.proc pkt0.pkt.dest).val
                  (s.proc pkt0.pkt.dest).proposer (s.proc pkt0.pkt.dest).decided⟩, t⟩,
              List.mem_append_right _ (mem_mkTimedPackets_iff.mpr ⟨rfl, rfl, ?_⟩),
              rfl, hsrc_eq, _, _, _, _, rfl⟩
            simp only [hlt, ↓reduceIte, List.mem_singleton]
          · exact hliftS _ hbal
      · simp only [liveApplyOut_proc, hqd, ↓reduceIte] at hbal; rw [liveApplyOut_sent]
        exact hliftS _ hbal

/-- **Unified Slow-Path Termination**: under `0 < Δ`, `2 * f + 1 ≤ |Π|`, and eventual fallback
value availability at correct processes, every correct process in a valid `LiveRun` eventually
decides. -/
theorem liveRun_termination {P V : Type*} [Fintype P] [DecidableEq P] [LinearOrder V]
    {isObj : Bool} {ord : P ≃ Fin (Fintype.card P)} {Δ f e : ℕ}
    (hΔ : 0 < Δ) (hf : 2 * f + 1 ≤ Fintype.card P)
    {L : LiveRun P V} (hval : L.Valid isObj ord Δ f e)
    (hfallback : ∀ ℓ ∈ L.Correct isObj ord Δ f e, ∃ T_w, ∀ t, T_w ≤ t →
      (if isObj then (((L.stateBefore isObj ord Δ f e t).proc ℓ).initial.or
        ((L.stateBefore isObj ord Δ f e t).proc ℓ).knownVal)
       else ((L.stateBefore isObj ord Δ f e t).proc ℓ).initial).isSome = true) :
    ∀ p ∈ L.Correct isObj ord Δ f e,
      ∃ t v, ((L.stateBefore isObj ord Δ f e t).proc p).decided = some v := by
  classical
  -- Step 1: Suffices to show SOME correct process decides (then `liveRun_decide_relay` finishes).
  suffices hsome : ∃ p ∈ L.Correct isObj ord Δ f e, ∃ t v,
      ((L.stateBefore isObj ord Δ f e t).proc p).decided = some v by
    obtain ⟨p₀, hp₀, t₀, v₀, hdec₀⟩ := hsome
    intro p hp
    exact liveRun_decide_relay hval hp₀ hp hdec₀
  by_contra hno_dec_ex
  have hno_dec : ∀ p ∈ L.Correct isObj ord Δ f e, ∀ t,
      ((L.stateBefore isObj ord Δ f e t).proc p).decided = none := by
    intro p hp t
    cases hd : ((L.stateBefore isObj ord Δ f e t).proc p).decided with
    | none => rfl
    | some v => exact False.elim (hno_dec_ex ⟨p, hp, t, v, hd⟩)
  -- Step 2: Gather `Ω` stabilization, faulty set bound, GST, and leader fallback time.
  obtain ⟨T_Ω, ℓ, hℓ_corr, hstab⟩ := liveRun_omega_strong hΔ hf hval
  obtain ⟨T_w, hTw⟩ := hfallback ℓ hℓ_corr
  obtain ⟨gst, hps⟩ := hval.partial_sync
  let FaultySet : Finset P := Finset.univ.filter fun q => q ∈ L.Faulty isObj ord Δ f e
  let CorrectSet : Finset P := Finset.univ.filter fun q => q ∈ L.Correct isObj ord Δ f e
  have hmem_corr : ∀ q, q ∈ CorrectSet ↔ q ∈ L.Correct isObj ord Δ f e :=
    fun q => by simp [CorrectSet]
  have hmem_fault : ∀ q, q ∈ FaultySet ↔ q ∈ L.Faulty isObj ord Δ f e :=
    fun q => by simp [FaultySet]
  have hcorr_compl : ∀ q, q ∉ FaultySet ↔ q ∈ CorrectSet := by
    intro q
    simp only [hmem_fault, hmem_corr, LiveRun.mem_faulty_iff, LiveRun.mem_correct_iff, not_exists]
  have hC_ge : Fintype.card P - f ≤ CorrectSet.card := by
    obtain ⟨F, hFc, hF⟩ := hval.fault_bound
    have hF_le : FaultySet.card ≤ f :=
      (Finset.card_le_card fun q hq => hF q ((hmem_fault q).mp hq)).trans hFc
    have hunion : FaultySet ∪ CorrectSet = Finset.univ := by
      ext q; simp only [Finset.mem_union, Finset.mem_univ, iff_true]
      by_cases hq : q ∈ FaultySet
      · exact Or.inl hq
      · exact Or.inr ((hcorr_compl q).mp hq)
    have hdisj : Disjoint FaultySet CorrectSet :=
      Finset.disjoint_left.mpr fun q h1 h2 => ((hcorr_compl q).mpr h2) h1
    have hcard := Finset.card_union_of_disjoint hdisj
    rw [hunion, Finset.card_univ] at hcard; omega
  let crashTime : P → ℕ := fun q =>
    if h : ∃ tc, q ∈ (L.stateAfter isObj ord Δ f e tc).crashed then Classical.choose h else 0
  let T_crash : ℕ := FaultySet.sup crashTime
  have hcorr_of_not_cr : ∀ t xs, T_crash + 1 ≤ t → ∀ p,
      p ∉ (liveStepList isObj ord Δ f e t (L.stateBefore isObj ord Δ f e t) xs).crashed →
      p ∈ L.Correct isObj ord Δ f e := by
    intro t xs ht p hnc
    by_contra hnot
    have hpf : p ∈ L.Faulty isObj ord Δ f e := by
      have : p ∈ FaultySet := by
        by_contra hnf; exact hnot ((hmem_corr p).mp ((hcorr_compl p).mp hnf))
      exact (hmem_fault p).mp this
    have hp' : ∃ tc, p ∈ (L.stateAfter isObj ord Δ f e tc).crashed := hpf
    have htc_le : crashTime p ≤ T_crash := Finset.le_sup (f := crashTime) ((hmem_fault p).mpr hpf)
    have hp_cr : p ∈ (L.stateAfter isObj ord Δ f e (crashTime p)).crashed := by
      dsimp only [crashTime]; simp only [hp', ↓reduceDIte]; exact Classical.choose_spec hp'
    have hsub1 : (L.stateBefore isObj ord Δ f e (crashTime p + 1)).crashed ⊆
        (L.stateBefore isObj ord Δ f e t).crashed :=
      liveRun_stateBefore_crashed_subset isObj ord Δ f e L (by omega)
    have hsub2 := liveStepList_crashed_subset isObj ord Δ f e t
      (L.stateBefore isObj ord Δ f e t) xs
    exact hnc (hsub2 (hsub1 hp_cr))
  let T₁ : ℕ := max (max T_Ω T_w) (max gst (max (T_crash + 1) (2 * Δ)))
  have hTΩ_le : T_Ω ≤ T₁ := (le_max_left _ _).trans (le_max_left _ _)
  have hTw_le : T_w ≤ T₁ := (le_max_right _ _).trans (le_max_left _ _)
  have hgst_le : gst ≤ T₁ := (le_max_left _ _).trans (le_max_right _ _)
  have hcr_le : T_crash + 1 ≤ T₁ :=
    (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have h2d_le : 2 * Δ ≤ T₁ :=
    (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  -- Step 3: After `T₁`, only `.tick ℓ` at `(t - 2 * Δ) % (5 * Δ) = 0` emits `.oneA`.
  have hno_oneA_step : ∀ t, T₁ ≤ t → ∀ xs a ys, L.events t = xs ++ a :: ys →
      (a ≠ .tick ℓ ∨ (t - 2 * Δ) % (5 * Δ) ≠ 0) →
      let s := liveStepList isObj ord Δ f e t (L.stateBefore isObj ord Δ f e t) xs
      ∀ pkt ∈ (liveStep isObj ord Δ f e t s a).sent,
        pkt ∉ s.sent → ∀ b, pkt.pkt.body ≠ .oneA b := by
    intro t ht xs a ys hsplit hcond s pkt hm hnot b hbd
    have hen_a : LiveActionEnabled isObj s a := by
      have hle := hval.enabled t; rw [hsplit, liveListEnabled_append] at hle; exact hle.2.1
    cases a with
    | crash _ => exact hnot hm
    | propose p w =>
      rw [liveStep_propose, liveApplyOut_sent] at hm
      rcases List.mem_append.mp hm with ho | hn
      · exact hnot ho
      · obtain ⟨_, _, hpair⟩ := mem_mkTimedPackets_iff.mp hn
        cases hv : (s.proc p).val with
        | none =>
          rw [fastOnPropose_of_val_none _ _ _ _ _ _ hv] at hpair; split_ifs at hpair
          · rcases List.mem_append.mp hpair with h12 | hc
            · rcases List.mem_append.mp h12 with ha | hb
              · have h0 : pkt.pkt.body = _ := ((mem_broadcastOthers_iff ord p _ _).mp ha).2
                rw [hbd] at h0; cases h0
              · have h0 : pkt.pkt.body = _ := ((mem_broadcastOthers_iff ord p _ _).mp hb).2
                rw [hbd] at h0; cases h0
            · have h0 : pkt.pkt.body = _ := ((mem_broadcastOthers_iff ord p _ _).mp hc).2
              rw [hbd] at h0; cases h0
          · rcases List.mem_append.mp hpair with ha | hb
            · have h0 : pkt.pkt.body = _ := ((mem_broadcastOthers_iff ord p _ _).mp ha).2
              rw [hbd] at h0; cases h0
            · have h0 : pkt.pkt.body = _ := ((mem_broadcastOthers_iff ord p _ _).mp hb).2
              rw [hbd] at h0; cases h0
        | some u =>
          rw [fastOnPropose_of_val_some _ _ _ _ _ u _ hv] at hpair
          have h0 : pkt.pkt.body = _ := ((mem_broadcastOthers_iff ord p _ _).mp hpair).2
          rw [hbd] at h0; cases h0
    | deliver id =>
      obtain ⟨pkt0, hget, _, _⟩ := hen_a
      rw [liveStep_deliver_some _ _ _ _ _ _ hget, liveApplyOut_sent] at hm
      rcases List.mem_append.mp hm with ho | hn
      · exact hnot ho
      · obtain ⟨_, _, hpair⟩ := mem_mkTimedPackets_iff.mp hn
        cases hbd0 : pkt0.pkt.body with
        | heartbeat _ => rw [hbd0, fastOnRecv_heartbeat] at hpair; cases hpair
        | wakeup _ => rw [hbd0, fastOnRecv_wakeup] at hpair; cases hpair
        | propose _ | oneA _ | twoA _ _ =>
          rw [hbd0] at hpair
          first
          | (rw [fastOnRecv_propose] at hpair; dsimp only [] at hpair)
          | rw [fastOnRecv_oneA] at hpair
          | rw [fastOnRecv_twoA] at hpair
          split_ifs at hpair <;> first | cases hpair |
            (simp only [List.mem_singleton, Prod.mk.injEq] at hpair; rw [hbd] at hpair;
             cases hpair.2)
        | twoB _ _ | decide _ =>
          rw [hbd0] at hpair
          first
          | (rw [fastOnRecv_twoB] at hpair; dsimp only [] at hpair)
          | rw [fastOnRecv_decide] at hpair
          split_ifs at hpair
          · have h0 : pkt.pkt.body = _ :=
              ((mem_broadcastOthers_iff ord pkt0.pkt.dest _ _).mp hpair).2
            rw [hbd] at h0; cases h0
          · cases hpair
        | oneB _ _ _ _ _ =>
          rw [hbd0, fastOnRecv_oneB] at hpair; dsimp only [] at hpair
          split_ifs at hpair <;> first | cases hpair |
            (split at hpair
             · have h0 : pkt.pkt.body = _ := (mem_broadcastAll_iff ord _ _).mp hpair
               rw [hbd] at h0; cases h0
             · cases hpair)
    | tick p =>
      rw [liveStep_tick, liveApplyOut_sent] at hm
      rcases List.mem_append.mp hm with ho | hn
      · exact hnot ho
      · obtain ⟨_, _, hpair⟩ := mem_mkTimedPackets_iff.mp hn
        have hp_corr : p ∈ L.Correct isObj ord Δ f e := hcorr_of_not_cr t xs (by omega) p hen_a
        have hnot_start : ¬ ((!isObj) = true ∧ (!(s.proc p).started) = true) := by
          rintro ⟨hobj, hst⟩
          cases isObj with
          | true => cases hobj
          | false =>
            have hst1 := liveRun_started_of_pos hval hp_corr (t := t) (by omega)
            have hst2 := (liveStepList_local_mono false ord Δ f e t _ xs p).1 hst1
            rw [hst2] at hst; cases hst
        have h2d : 2 * Δ ≤ t := by omega
        have hlead : omegaLeader ord Δ p t (s.proc p).lastHeard = ℓ :=
          hstab p hp_corr t (by omega) xs (.tick p :: ys) hsplit
        have hno_emit : ¬ ((s.proc p).decided.isNone = true ∧ (t - 2 * Δ) % (5 * Δ) = 0 ∧
            omegaLeader ord Δ p t (s.proc p).lastHeard = p) := by
          rintro ⟨_, hmod, heq_p⟩
          rcases hcond with hne | hmod_ne
          · exact hne (congrArg ObjectAction.tick (heq_p.symm.trans hlead))
          · exact hmod_ne hmod
        rw [fastOnTick_of_not_start _ _ _ _ _ _ _ hnot_start] at hpair
        simp only [h2d, hno_emit, ↓reduceIte] at hpair
        have h0 : pkt.pkt.body = _ := ((mem_broadcastOthers_iff ord p _ _).mp hpair).2
        rw [hbd] at h0; cases h0
  have hno_oneA_sublist : ∀ t, T₁ ≤ t → ∀ xs mid ys, L.events t = xs ++ mid ++ ys →
      (.tick ℓ ∉ mid ∨ (t - 2 * Δ) % (5 * Δ) ≠ 0) →
      let s0 := liveStepList isObj ord Δ f e t (L.stateBefore isObj ord Δ f e t) xs
      ∀ pkt ∈ (liveStepList isObj ord Δ f e t s0 mid).sent,
        pkt ∉ s0.sent → ∀ b, pkt.pkt.body ≠ .oneA b := by
    intro t ht xs mid
    induction mid generalizing xs with
    | nil => intro ys _ _ _ pkt hm hnot; exact False.elim (hnot hm)
    | cons a rest ih =>
      intro ys hsplit hcond s0 pkt hm hnot b hbd
      have hsplit1 : L.events t = xs ++ a :: (rest ++ ys) := by
        simpa [List.append_assoc] using hsplit
      have hcond1 : a ≠ .tick ℓ ∨ (t - 2 * Δ) % (5 * Δ) ≠ 0 := by
        rcases hcond with hnm | hmod
        · exact Or.inl fun ha => hnm (ha ▸ List.mem_cons_self)
        · exact Or.inr hmod
      have hcond2 : .tick ℓ ∉ rest ∨ (t - 2 * Δ) % (5 * Δ) ≠ 0 := by
        rcases hcond with hnm | hmod
        · exact Or.inl fun hm' => hnm (List.mem_cons_of_mem a hm')
        · exact Or.inr hmod
      let s1 := liveStep isObj ord Δ f e t s0 a
      by_cases hm1 : pkt ∈ s1.sent
      · exact hno_oneA_step t ht xs a (rest ++ ys) hsplit1 hcond1 pkt hm1 hnot b hbd
      · have hsplit2 : L.events t = (xs ++ [a]) ++ rest ++ ys := by
          simpa [List.append_assoc] using hsplit
        have hs1_eq : s1 = liveStepList isObj ord Δ f e t (L.stateBefore isObj ord Δ f e t)
            (xs ++ [a]) := by
          simp [s1, s0, liveStepList_append, liveStepList_cons, liveStepList_nil]
        exact ih (xs ++ [a]) ys hsplit2 hcond2 pkt (hs1_eq ▸ hm) (hs1_eq ▸ hm1) b hbd
  -- Step 4: Periodic leader windows `tickTime k = 2 * Δ + 5 * (T₁ + k) * Δ`.
  let tickTime : ℕ → ℕ := fun k => 2 * Δ + 5 * (T₁ + k) * Δ
  have htick_ge : ∀ k, T₁ ≤ tickTime k := by
    intro k; dsimp only [tickTime]
    have h1 : T₁ ≤ 5 * (T₁ + k) := by omega
    have h2 : 5 * (T₁ + k) ≤ 5 * (T₁ + k) * Δ := Nat.le_mul_of_pos_right _ hΔ
    omega
  have htick_mod : ∀ k, (tickTime k - 2 * Δ) % (5 * Δ) = 0 := by
    intro k; dsimp only [tickTime]
    have heq : 2 * Δ + 5 * (T₁ + k) * Δ - 2 * Δ = (T₁ + k) * (5 * Δ) := by
      have : 5 * (T₁ + k) * Δ = (T₁ + k) * (5 * Δ) := by ring
      omega
    rw [heq, Nat.mul_mod_left]
  have hbetween_mod : ∀ k t', tickTime k < t' → t' < tickTime (k + 1) →
      (t' - 2 * Δ) % (5 * Δ) ≠ 0 := by
    intro k t' hgt hlt
    dsimp only [tickTime] at hgt hlt
    have h1 : 5 * (T₁ + k) * Δ = (5 * Δ) * (T₁ + k) := by ring
    have h2 : 5 * (T₁ + (k + 1)) * Δ = (5 * Δ) * (T₁ + k) + 5 * Δ := by ring
    have hr : ∃ r, 0 < r ∧ r < 5 * Δ ∧ t' - 2 * Δ = (5 * Δ) * (T₁ + k) + r :=
      ⟨t' - 2 * Δ - (5 * Δ) * (T₁ + k), by omega, by omega, by omega⟩
    obtain ⟨r, hr_pos, hr_lt, hreq⟩ := hr
    rw [hreq, Nat.mul_add_mod, Nat.mod_eq_of_lt hr_lt]; omega
  -- For each `k`, split `L.events (tickTime k)` uniquely at `.tick ℓ`.
  have hsplit_ex : ∀ k, ∃ xs ys, L.events (tickTime k) = xs ++ .tick ℓ :: ys ∧
      .tick ℓ ∉ xs ∧ .tick ℓ ∉ ys := by
    intro k
    obtain ⟨xs, ys, hsp⟩ := List.append_of_mem (hval.tick_live (tickTime k) ℓ hℓ_corr)
    have hnd := hval.tick_nodup (tickTime k) ℓ
    rw [hsp] at hnd
    have ⟨hnx, hny⟩ := not_mem_tick_of_split_countP hnd
    exact ⟨xs, ys, hsp, hnx, hny⟩
  let xsOf : ℕ → List (ObjectAction P V) := fun k => Classical.choose (hsplit_ex k)
  let ysOf : ℕ → List (ObjectAction P V) :=
    fun k => Classical.choose (Classical.choose_spec (hsplit_ex k))
  have hsplit_spec : ∀ k, L.events (tickTime k) = xsOf k ++ .tick ℓ :: ysOf k ∧
      .tick ℓ ∉ xsOf k ∧ .tick ℓ ∉ ysOf k :=
    fun k => Classical.choose_spec (Classical.choose_spec (hsplit_ex k))
  let sPre : ℕ → LiveState P V := fun k =>
    liveStepList isObj ord Δ f e (tickTime k)
      (L.stateBefore isObj ord Δ f e (tickTime k)) (xsOf k)
  let bOf : ℕ → ℕ := fun k => nextOwnedBallot ord ℓ ((sPre k).proc ℓ).bal
  -- At `.tick ℓ` in `tickTime k`, `ℓ` emits `broadcastAll ord (.oneA (bOf k))`.
  have htick_emits_1A : ∀ k q,
      (q, FastMsg.oneA (bOf k)) ∈
        (fastOnTick isObj ord Δ e ℓ (tickTime k) ((sPre k).proc ℓ)).outgoing := by
    intro k q
    have hnot_start : ¬ ((!isObj) = true ∧ (!((sPre k).proc ℓ).started) = true) := by
      rintro ⟨hobj, hst⟩
      cases isObj with
      | true => cases hobj
      | false =>
        have hst1 := liveRun_started_of_pos hval hℓ_corr (t := tickTime k)
          (by have := htick_ge k; omega)
        have hst2 := (liveStepList_local_mono false ord Δ f e (tickTime k) _ (xsOf k) ℓ).1 hst1
        rw [hst2] at hst; cases hst
    have hdec_none : ((sPre k).proc ℓ).decided.isNone = true := by
      cases hd : ((sPre k).proc ℓ).decided with
      | none => rfl
      | some w =>
        have hw1 :
            ((L.stateBefore isObj ord Δ f e (tickTime k + 1)).proc ℓ).decided = some w := by
          change ((liveStepList isObj ord Δ f e (tickTime k)
            (L.stateBefore isObj ord Δ f e (tickTime k))
            (L.events (tickTime k))).proc ℓ).decided = some w
          rw [(hsplit_spec k).1, liveStepList_append]
          exact (liveStepList_local_mono isObj ord Δ f e (tickTime k) (sPre k)
            (.tick ℓ :: ysOf k) ℓ).2.2.1 w hd
        rw [hno_dec ℓ hℓ_corr (tickTime k + 1)] at hw1; cases hw1
    have hlead : omegaLeader ord Δ ℓ (tickTime k) ((sPre k).proc ℓ).lastHeard = ℓ :=
      hstab ℓ hℓ_corr (tickTime k) (by have := htick_ge k; omega)
        (xsOf k) (.tick ℓ :: ysOf k) (hsplit_spec k).1
    have h2d : 2 * Δ ≤ tickTime k := by have := htick_ge k; omega
    have hcond : ((sPre k).proc ℓ).decided.isNone = true ∧
        (tickTime k - 2 * Δ) % (5 * Δ) = 0 ∧
        omegaLeader ord Δ ℓ (tickTime k) ((sPre k).proc ℓ).lastHeard = ℓ :=
      ⟨hdec_none, htick_mod k, hlead⟩
    rw [fastOnTick_of_not_start _ _ _ _ _ _ _ hnot_start]
    simp only [h2d, hcond, ↓reduceIte]
    exact List.mem_append_right _ ((mem_broadcastAll_iff ord _ _).mpr rfl)
  -- Moreover, ANY `.oneA b` emitted by `.tick ℓ` at `tickTime k` has `b = bOf k` and `src = ℓ`.
  have htick_only_1A : ∀ k pkt,
      pkt ∈ (liveStep isObj ord Δ f e (tickTime k) (sPre k) (.tick ℓ)).sent →
      pkt ∉ (sPre k).sent → ∀ b, pkt.pkt.body = .oneA b →
        pkt.pkt.src = ℓ ∧ b = bOf k := by
    intro k pkt hm hnot b hbd
    rw [liveStep_tick, liveApplyOut_sent] at hm
    rcases List.mem_append.mp hm with ho | hn
    · exact False.elim (hnot ho)
    · obtain ⟨hsrc, _, hpair⟩ := mem_mkTimedPackets_iff.mp hn
      have hnot_start : ¬ ((!isObj) = true ∧ (!((sPre k).proc ℓ).started) = true) := by
        rintro ⟨hobj, hst⟩
        cases isObj with
        | true => cases hobj
        | false =>
          have hst1 := liveRun_started_of_pos hval hℓ_corr (t := tickTime k)
            (by have := htick_ge k; omega)
          have hst2 := (liveStepList_local_mono false ord Δ f e (tickTime k) _ (xsOf k) ℓ).1 hst1
          rw [hst2] at hst; cases hst
      have h2d : 2 * Δ ≤ tickTime k := by have := htick_ge k; omega
      rw [fastOnTick_of_not_start _ _ _ _ _ _ _ hnot_start] at hpair
      simp only [h2d, ↓reduceIte] at hpair
      split_ifs at hpair
      · rcases List.mem_append.mp hpair with ha | hb
        · have h0 : pkt.pkt.body = _ := ((mem_broadcastOthers_iff ord ℓ _ _).mp ha).2
          rw [hbd] at h0; cases h0
        · have h0 : pkt.pkt.body = _ := (mem_broadcastAll_iff ord _ _).mp hb
          rw [hbd] at h0; injection h0 with hb_eq; exact ⟨hsrc, hb_eq⟩
      · have h0 : pkt.pkt.body = _ := ((mem_broadcastOthers_iff ord ℓ _ _).mp hpair).2
        rw [hbd] at h0; cases h0
  -- Step 5: Self-delivery of `.oneA (bOf k)` guarantees `k ≤ ((L.stateBefore (tickTime k)).proc
  -- ℓ).bal`.
  have hbal_step : ∀ k, ((L.stateBefore isObj ord Δ f e (tickTime k)).proc ℓ).bal <
      ((L.stateBefore isObj ord Δ f e (tickTime (k + 1))).proc ℓ).bal := by
    intro k
    have hpkt_post :
        (⟨⟨ℓ, ℓ, .oneA (bOf k)⟩, tickTime k⟩ : TimedPacket P (FastMsg P V)) ∈
        (liveStep isObj ord Δ f e (tickTime k) (sPre k) (.tick ℓ)).sent :=
      List.mem_append_right _ (mem_mkTimedPackets_iff.mpr ⟨rfl, rfl, htick_emits_1A k ℓ⟩)
    have hpref_after : (liveStep isObj ord Δ f e (tickTime k) (sPre k) (.tick ℓ)).sent <+:
        (L.stateAfter isObj ord Δ f e (tickTime k)).sent := by
      change _ <+: (liveStepList isObj ord Δ f e (tickTime k)
        (L.stateBefore isObj ord Δ f e (tickTime k)) (L.events (tickTime k))).sent
      rw [(hsplit_spec k).1, liveStepList_append, liveStepList_cons]
      exact liveStepList_sent_prefix isObj ord Δ f e (tickTime k) _ (ysOf k)
    obtain ⟨id, hid, hget0⟩ := List.getElem_of_mem (hpref_after.subset hpkt_post)
    have hget_after : (L.stateAfter isObj ord Δ f e (tickTime k)).sent[id]? =
        some ⟨⟨ℓ, ℓ, .oneA (bOf k)⟩, tickTime k⟩ := by
      rw [List.getElem?_eq_getElem hid, hget0]
    let tArr := tickTime k + Δ
    have htArr_lt : tArr + 1 ≤ tickTime (k + 1) := by
      dsimp only [tArr, tickTime]
      have : 5 * (T₁ + (k + 1)) * Δ = 5 * (T₁ + k) * Δ + 5 * Δ := by ring
      omega
    have hget_arr : (L.stateAfter isObj ord Δ f e tArr).sent[id]? =
        some ⟨⟨ℓ, ℓ, .oneA (bOf k)⟩, tickTime k⟩ :=
      getElem?_of_prefix (liveRun_stateBefore_sent_prefix isObj ord Δ f e L (by omega)) hget_after
    have hdel : id ∈ (L.stateBefore isObj ord Δ f e (tArr + 1)).delivered :=
      hps tArr id _ hget_arr hℓ_corr hℓ_corr (by have := htick_ge k; dsimp only [tArr]; omega)
    obtain ⟨td, htd_lt, dxs, dys, hd_split, _⟩ := liveRun_delivered_witness hdel
    let sD := liveStepList isObj ord Δ f e td (L.stateBefore isObj ord Δ f e td) dxs
    have hen_d : LiveActionEnabled isObj sD (.deliver id) := by
      have hle := hval.enabled td; rw [hd_split, liveListEnabled_append] at hle; exact hle.2.1
    obtain ⟨pktD, hgetD, _, _⟩ := hen_d
    have hpktD : pktD = ⟨⟨ℓ, ℓ, .oneA (bOf k)⟩, tickTime k⟩ := by
      have hpref1 : sD.sent <+: (L.stateBefore isObj ord Δ f e (tArr + 1)).sent := by
        have h1 : sD.sent <+: (L.stateBefore isObj ord Δ f e (td + 1)).sent := by
          change sD.sent <+:
            (liveStepList isObj ord Δ f e td (L.stateBefore isObj ord Δ f e td)
              (L.events td)).sent
          rw [hd_split, liveStepList_append]
          exact liveStepList_sent_prefix isObj ord Δ f e td sD (.deliver id :: dys)
        exact h1.trans (liveRun_stateBefore_sent_prefix isObj ord Δ f e L htd_lt)
      exact Option.some.inj ((getElem?_of_prefix hpref1 hgetD).symm.trans hget_arr)
    subst hpktD
    have hbal_d : bOf k ≤ ((liveStep isObj ord Δ f e td sD (.deliver id)).proc ℓ).bal := by
      simp only [liveStep_deliver_some _ _ _ _ _ _ hgetD, liveApplyOut_proc, ite_true,
        fastOnRecv_oneA]
      split_ifs with hlt
      · exact le_rfl
      · exact Nat.le_of_not_lt hlt
    have hbal_td1 : bOf k ≤ ((L.stateBefore isObj ord Δ f e (td + 1)).proc ℓ).bal := by
      change bOf k ≤ ((liveStepList isObj ord Δ f e td (L.stateBefore isObj ord Δ f e td)
        (L.events td)).proc ℓ).bal
      rw [hd_split, liveStepList_append, liveStepList_cons]
      exact hbal_d.trans (liveStepList_local_mono isObj ord Δ f e td _ dys ℓ).2.1
    have hbal_next : bOf k ≤ ((L.stateBefore isObj ord Δ f e (tickTime (k + 1))).proc ℓ).bal :=
      hbal_td1.trans (liveRun_local_mono isObj ord Δ f e L (by omega) ℓ).2.1
    have hbal_pre : ((L.stateBefore isObj ord Δ f e (tickTime k)).proc ℓ).bal ≤
        ((sPre k).proc ℓ).bal :=
      (liveStepList_local_mono isObj ord Δ f e (tickTime k) _ (xsOf k) ℓ).2.1
    exact Nat.lt_of_le_of_lt hbal_pre ((lt_nextOwnedBallot ord ℓ _).trans_le hbal_next)
  have hbal_ge : ∀ k, k ≤ ((L.stateBefore isObj ord Δ f e (tickTime k)).proc ℓ).bal := by
    intro k; induction k with
    | zero => exact Nat.zero_le _
    | succ k ih => exact Nat.succ_le_of_lt (ih.trans_lt (hbal_step k))
  -- Step 6: Find a fresh ballot window `kStar` where `maxOneA (sPre kStar) < bOf kStar`!
  have hno_1A_range : ∀ k t', tickTime k + 1 ≤ t' → t' ≤ tickTime (k + 1) →
      ∀ pkt ∈ (L.stateBefore isObj ord Δ f e t').sent,
        pkt ∉ (L.stateAfter isObj ord Δ f e (tickTime k)).sent →
        ∀ b, pkt.pkt.body ≠ .oneA b := by
    intro k t' hlo hhi
    induction t' with
    | zero => omega
    | succ m ih =>
      intro pkt hm hnot b hbd
      by_cases hmeq : m = tickTime k
      · subst hmeq; exact hnot hm
      · have hlo_m : tickTime k + 1 ≤ m := by omega
        by_cases hm_prev : pkt ∈ (L.stateBefore isObj ord Δ f e m).sent
        · exact ih hlo_m (by omega) pkt hm_prev hnot b hbd
        · have hmod := hbetween_mod k m (by omega) (by omega)
          have hsub := hno_oneA_sublist m (by have := htick_ge k; omega) [] (L.events m) []
            (by simp) (Or.inr hmod) pkt
            (by change pkt ∈ (liveStepList isObj ord Δ f e m
                  (L.stateBefore isObj ord Δ f e m) (L.events m)).sent at hm
                exact hm)
            hm_prev b
          exact hsub hbd
  have hmax_step :
      ∀ k B, maxOneA (sPre k) ≤ B → bOf k ≤ B → maxOneA (sPre (k + 1)) ≤ B := by
    intro k B hB hbB
    rw [maxOneA_le_iff]
    intro pkt hm b hbd
    by_cases hm_t : pkt ∈ (L.stateBefore isObj ord Δ f e (tickTime (k + 1))).sent
    · by_cases hm_after : pkt ∈ (L.stateAfter isObj ord Δ f e (tickTime k)).sent
      · let sPost := liveStep isObj ord Δ f e (tickTime k) (sPre k) (.tick ℓ)
        by_cases hm_post : pkt ∈ sPost.sent
        · by_cases hm_pre : pkt ∈ (sPre k).sent
          · exact (le_maxOneA_of_mem hm_pre hbd).trans hB
          · exact (htick_only_1A k pkt hm_post hm_pre b hbd).2 ▸ hbB
        · have hsub := hno_oneA_sublist (tickTime k) (htick_ge k) (xsOf k ++ [.tick ℓ])
            (ysOf k) [] (by simpa [List.append_assoc] using (hsplit_spec k).1)
            (Or.inl (hsplit_spec k).2.2) pkt
          have hsPost_eq : sPost = liveStepList isObj ord Δ f e (tickTime k)
              (L.stateBefore isObj ord Δ f e (tickTime k)) (xsOf k ++ [.tick ℓ]) := by
            simp [sPost, sPre, liveStepList_append, liveStepList_cons, liveStepList_nil]
          have hm_after' :
              pkt ∈ (liveStepList isObj ord Δ f e (tickTime k) sPost (ysOf k)).sent := by
            change pkt ∈ (liveStepList isObj ord Δ f e (tickTime k)
              (L.stateBefore isObj ord Δ f e (tickTime k))
              (L.events (tickTime k))).sent at hm_after
            rw [(hsplit_spec k).1, liveStepList_append, liveStepList_cons] at hm_after
            exact hm_after
          exact False.elim (hsub (hsPost_eq ▸ hm_after') (hsPost_eq ▸ hm_post) b hbd)
      · exact False.elim (hno_1A_range k (tickTime (k + 1)) (by
            dsimp only [tickTime]
            have : 5 * (T₁ + (k + 1)) * Δ = 5 * (T₁ + k) * Δ + 5 * Δ := by ring
            omega)
          le_rfl pkt hm_t hm_after b hbd)
    · have hsub := hno_oneA_sublist (tickTime (k + 1)) (htick_ge (k + 1)) [] (xsOf (k + 1))
        (.tick ℓ :: ysOf (k + 1)) (by simpa using (hsplit_spec (k + 1)).1)
        (Or.inl (hsplit_spec (k + 1)).2.1) pkt (by simpa [liveStepList_nil] using hm)
        (by simpa [liveStepList_nil] using hm_t) b
      exact False.elim (hsub hbd)
  have hfresh_ex : ∃ kStar, maxOneA (sPre kStar) < bOf kStar := by
    by_contra hall
    push Not at hall
    have hbound : ∀ k, maxOneA (sPre k) ≤ maxOneA (sPre 0) := by
      intro k; induction k with
      | zero => exact le_rfl
      | succ k ih => exact hmax_step k (maxOneA (sPre 0)) ih ((hall k).trans ih)
    let k0 := maxOneA (sPre 0) + 1
    have h1 := hbal_ge k0
    have h2 : ((L.stateBefore isObj ord Δ f e (tickTime k0)).proc ℓ).bal ≤
        ((sPre k0).proc ℓ).bal :=
      (liveStepList_local_mono isObj ord Δ f e (tickTime k0) _ (xsOf k0) ℓ).2.1
    have h3 := lt_nextOwnedBallot ord ℓ ((sPre k0).proc ℓ).bal
    have h4 : nextOwnedBallot ord ℓ ((sPre k0).proc ℓ).bal ≤ maxOneA (sPre 0) :=
      (hall k0).trans (hbound k0)
    omega
  obtain ⟨kStar, hfresh⟩ := hfresh_ex
  let tStar := tickTime kStar
  let bStar := bOf kStar
  let sPostStar := liveStep isObj ord Δ f e tStar (sPre kStar) (.tick ℓ)
  have hbStar_pos : 0 < bStar := nextOwnedBallot_pos ord ℓ _
  have hbStar_own : bStar % Fintype.card P = (ord ℓ).1 := nextOwnedBallot_mod ord ℓ _
  -- Step 7: Throughout `[sPostStar, stateBefore (tickTime (kStar + 1))]`, every `.oneA b` has
  -- `b ≤ bStar` and every `.oneA bStar` has `src = ℓ`, so `AllBalBounded _ bStar` holds!
  have h1A_in_window : ∀ t', tStar + 1 ≤ t' → t' ≤ tickTime (kStar + 1) →
      ∀ pkt ∈ (L.stateBefore isObj ord Δ f e t').sent,
        (∀ b, pkt.pkt.body = .oneA b → b ≤ bStar) ∧
        (pkt.pkt.body = .oneA bStar → pkt.pkt.src = ℓ) := by
    intro t' hlo hhi pkt hm
    have h1 : pkt ∈ (L.stateAfter isObj ord Δ f e tStar).sent →
        (∀ b, pkt.pkt.body = .oneA b → b ≤ bStar) ∧
        (pkt.pkt.body = .oneA bStar → pkt.pkt.src = ℓ) := by
      intro hm_after
      by_cases hm_post : pkt ∈ sPostStar.sent
      · by_cases hm_pre : pkt ∈ (sPre kStar).sent
        · refine ⟨fun b hbd => (le_maxOneA_of_mem hm_pre hbd).trans (Nat.le_of_lt hfresh),
            fun hbd => by have := le_maxOneA_of_mem hm_pre hbd; omega⟩
        · exact ⟨fun b hbd => le_of_eq (htick_only_1A kStar pkt hm_post hm_pre b hbd).2,
            fun hbd => (htick_only_1A kStar pkt hm_post hm_pre bStar hbd).1⟩
      · have hsub := hno_oneA_sublist tStar (htick_ge kStar) (xsOf kStar ++ [.tick ℓ])
          (ysOf kStar) [] (by simpa [List.append_assoc] using (hsplit_spec kStar).1)
          (Or.inl (hsplit_spec kStar).2.2) pkt
        have hsPost_eq : sPostStar = liveStepList isObj ord Δ f e tStar
            (L.stateBefore isObj ord Δ f e tStar) (xsOf kStar ++ [.tick ℓ]) := by
          dsimp only [sPostStar, sPre, tStar]
          simp [liveStepList_append, liveStepList_cons, liveStepList_nil]
        have hm_after' :
            pkt ∈ (liveStepList isObj ord Δ f e tStar sPostStar (ysOf kStar)).sent := by
          change pkt ∈ (liveStepList isObj ord Δ f e tStar
            (L.stateBefore isObj ord Δ f e tStar) (L.events tStar)).sent at hm_after
          rw [(hsplit_spec kStar).1, liveStepList_append, liveStepList_cons] at hm_after
          exact hm_after
        exact ⟨fun b hbd =>
            False.elim (hsub (hsPost_eq ▸ hm_after') (hsPost_eq ▸ hm_post) b hbd),
          fun hbd =>
            False.elim (hsub (hsPost_eq ▸ hm_after') (hsPost_eq ▸ hm_post) bStar hbd)⟩
    by_cases hm_after : pkt ∈ (L.stateAfter isObj ord Δ f e tStar).sent
    · exact h1 hm_after
    · exact ⟨fun b hbd => False.elim (hno_1A_range kStar t' hlo hhi pkt hm hm_after b hbd),
        fun hbd => False.elim (hno_1A_range kStar t' hlo hhi pkt hm hm_after bStar hbd)⟩
  have hbnd_window : ∀ t', t' ≤ tickTime (kStar + 1) →
      AllBalBounded (L.stateBefore isObj ord Δ f e t') bStar := by
    intro t' hhi
    have hmax_le : maxOneA (L.stateBefore isObj ord Δ f e t') ≤ bStar := by
      rw [maxOneA_le_iff]
      intro pkt hm b hbd
      by_cases hlo : tStar + 1 ≤ t'
      · exact (h1A_in_window t' hlo hhi pkt hm).1 b hbd
      · have hm_pre : pkt ∈ (sPre kStar).sent :=
          (liveStepList_sent_prefix isObj ord Δ f e tStar _ (xsOf kStar)).subset
            ((liveRun_stateBefore_sent_prefix isObj ord Δ f e L (by omega)).subset hm)
        exact (le_maxOneA_of_mem hm_pre hbd).trans (Nat.le_of_lt hfresh)
    exact (liveRun_allBalBounded_maxOneA hval t').mono hmax_le
  -- Step 8: Show `((L.stateBefore (tStar + 2 * Δ + 1)).proc ℓ).sent2A bStar = true`!
  have hs2a_true : ((L.stateBefore isObj ord Δ f e (tStar + 2 * Δ + 1)).proc ℓ).sent2A bStar =
    true := by
    by_contra hnot_s2a
    have hs2a_false :
        ((L.stateBefore isObj ord Δ f e (tStar + 2 * Δ + 1)).proc ℓ).sent2A bStar = false :=
      Bool.eq_false_iff.mpr hnot_s2a
    -- No `.twoA bStar _` exists before `tStar + 2 * Δ + 1`.
    have hno2a : ∀ pkt ∈ (L.stateBefore isObj ord Δ f e (tStar + 2 * Δ + 1)).sent,
        ∀ v, pkt.pkt.body ≠ .twoA bStar v := by
      intro pkt hm v hbd
      obtain ⟨hs2a_src, hmod_src⟩ :=
        (liveRun_sent2AInv hval (tStar + 2 * Δ + 1)).2 pkt hm bStar v hbd
      have hsrc_eq : pkt.pkt.src = ℓ := ballotOwner_unique ord hmod_src hbStar_own
      rw [hsrc_eq, hs2a_false] at hs2a_src; cases hs2a_src
    -- Invariant `BalEqImpliesOneB` holds at `tStar + Δ + 1`:
    have hbal_oneB :
        ∀ q, ((L.stateBefore isObj ord Δ f e (tStar + Δ + 1)).proc q).bal = bStar →
        ∃ pkt ∈ (L.stateBefore isObj ord Δ f e (tStar + Δ + 1)).sent,
          pkt.pkt.src = q ∧ pkt.pkt.dest = ℓ ∧
          ∃ vb vl pr dc, pkt.pkt.body = .oneB bStar vb vl pr dc := by
      -- Prove by induction from `tStar` (via `sPostStar`) up to `tStar + Δ + 1`.
      have hpre_lt : ∀ q, ((sPre kStar).proc q).bal < bStar := by
        intro q
        have hbnd_pre := liveStepList_allBalBounded_maxOneA isObj ord Δ f e tStar
          (L.stateBefore isObj ord Δ f e tStar) (xsOf kStar)
            (liveRun_allBalBounded_maxOneA hval tStar)
        exact Nat.lt_of_le_of_lt (hbnd_pre.2.2.2.1 q) hfresh
      have hpost_inv : ∀ q, (sPostStar.proc q).bal = bStar →
          ∃ pkt ∈ sPostStar.sent, pkt.pkt.src = q ∧ pkt.pkt.dest = ℓ ∧
            ∃ vb vl pr dc, pkt.pkt.body = .oneB bStar vb vl pr dc := by
        intro q hq
        have heq : (sPostStar.proc q).bal = ((sPre kStar).proc q).bal := by
          by_cases hql : q = ℓ
          · subst hql; dsimp only [sPostStar]
            simp only [liveStep_tick, liveApplyOut_proc, ite_true]
            by_cases hns : (!isObj) = true ∧ (!((sPre kStar).proc q).started) = true
            · cases isObj with
              | true => exact False.elim (by cases hns.1)
              | false =>
                have hstf : ((sPre kStar).proc q).started = false := Bool.eq_false_iff.mpr (by
                  intro h; rw [h] at hns; cases hns.2)
                rw [fastOnTick_task_not_started ord Δ e q tStar ((sPre kStar).proc q) hstf]
                dsimp only []; cases ((sPre kStar).proc q).initial <;> (split_ifs <;> rfl)
            · rw [fastOnTick_of_not_start _ _ _ _ _ _ _ hns]; split_ifs <;> rfl
          · dsimp only [sPostStar]; simp only [liveStep_tick, liveApplyOut_proc, hql, ↓reduceIte]
        have := hpre_lt q; omega
      have hstep_list_inv : ∀ t' (s0 : LiveState P V) (acts : List (ObjectAction P V)),
          (liveStepList isObj ord Δ f e t' s0 acts).sent <+:
            (L.stateBefore isObj ord Δ f e (tStar + 2 * Δ + 1)).sent →
          AllBalBounded s0 bStar →
          (∀ q, (s0.proc q).bal = bStar →
            ∃ pkt ∈ s0.sent, pkt.pkt.src = q ∧ pkt.pkt.dest = ℓ ∧
              ∃ vb vl pr dc, pkt.pkt.body = .oneB bStar vb vl pr dc) →
          ∀ q, ((liveStepList isObj ord Δ f e t' s0 acts).proc q).bal = bStar →
            ∃ pkt ∈ (liveStepList isObj ord Δ f e t' s0 acts).sent,
              pkt.pkt.src = q ∧ pkt.pkt.dest = ℓ ∧
              ∃ vb vl pr dc, pkt.pkt.body = .oneB bStar vb vl pr dc := by
        intro t' s0 acts
        induction acts generalizing s0 with
        | nil => intro _ _ h; exact h
        | cons a rest ih =>
          intro hpref hbnd0 hinv0
          have hpref_s0 : s0.sent <+: (L.stateBefore isObj ord Δ f e (tStar + 2 * Δ + 1)).sent :=
            (liveStepList_sent_prefix isObj ord Δ f e t' s0 (a :: rest)).trans hpref
          have hpref_s1 : (liveStep isObj ord Δ f e t' s0 a).sent <+:
              (L.stateBefore isObj ord Δ f e (tStar + 2 * Δ + 1)).sent :=
            (liveStepList_sent_prefix isObj ord Δ f e t' _ rest).trans hpref
          have ht2d_le : tStar + 2 * Δ + 1 ≤ tickTime (kStar + 1) := by
            dsimp only [tStar, tickTime]
            have : 5 * (T₁ + (kStar + 1)) * Δ = 5 * (T₁ + kStar) * Δ + 5 * Δ := by ring
            omega
          have h1a_s0 : ∀ pkt ∈ s0.sent, pkt.pkt.body = .oneA bStar → pkt.pkt.src = ℓ :=
            fun pkt hm hbd => (h1A_in_window (tStar + 2 * Δ + 1) (by omega) ht2d_le pkt
              (hpref_s0.subset hm)).2 hbd
          have h1a_s1 : ∀ pkt ∈ (liveStep isObj ord Δ f e t' s0 a).sent,
              ∀ b, pkt.pkt.body = .oneA b → b ≤ bStar :=
            fun pkt hm b hbd => (h1A_in_window (tStar + 2 * Δ + 1) (by omega) ht2d_le pkt
              (hpref_s1.subset hm)).1 b hbd
          have hno2a_s0 : ∀ pkt ∈ s0.sent, ∀ v, pkt.pkt.body ≠ .twoA bStar v :=
            fun pkt hm v => hno2a pkt (hpref_s0.subset hm) v
          exact ih _ hpref (liveStep_allBalBounded isObj ord Δ f e t' hbnd0 h1a_s1)
            (liveStep_bal_eq_implies_oneB isObj ord Δ f e t' hbnd0 h1a_s0 hno2a_s0 hinv0)
      have hafter_inv : ∀ q, ((L.stateAfter isObj ord Δ f e tStar).proc q).bal = bStar →
          ∃ pkt ∈ (L.stateAfter isObj ord Δ f e tStar).sent,
            pkt.pkt.src = q ∧ pkt.pkt.dest = ℓ ∧
            ∃ vb vl pr dc, pkt.pkt.body = .oneB bStar vb vl pr dc := by
        have hpref_ys : (liveStepList isObj ord Δ f e tStar sPostStar (ysOf kStar)).sent <+:
            (L.stateBefore isObj ord Δ f e (tStar + 2 * Δ + 1)).sent := by
          have heq : liveStepList isObj ord Δ f e tStar sPostStar (ysOf kStar) =
              L.stateBefore isObj ord Δ f e (tStar + 1) := by
            change _ = liveStepList isObj ord Δ f e tStar
              (L.stateBefore isObj ord Δ f e tStar) (L.events tStar)
            rw [(hsplit_spec kStar).1, liveStepList_append, liveStepList_cons]
          rw [heq]; exact liveRun_stateBefore_sent_prefix isObj ord Δ f e L (by omega)
        have hbnd_post : AllBalBounded sPostStar bStar := by
          have hbnd_pre := liveStepList_allBalBounded_maxOneA isObj ord Δ f e tStar
            (L.stateBefore isObj ord Δ f e tStar) (xsOf kStar)
            (liveRun_allBalBounded_maxOneA hval tStar)
          apply liveStep_allBalBounded isObj ord Δ f e tStar (hbnd_pre.mono (Nat.le_of_lt hfresh))
          intro pkt hm b hbd
          by_cases hpre : pkt ∈ (sPre kStar).sent
          · exact (le_maxOneA_of_mem hpre hbd).trans (Nat.le_of_lt hfresh)
          · exact le_of_eq (htick_only_1A kStar pkt hm hpre b hbd).2
        have hres := hstep_list_inv tStar sPostStar (ysOf kStar) hpref_ys hbnd_post hpost_inv
        have heq : liveStepList isObj ord Δ f e tStar sPostStar (ysOf kStar) =
            L.stateAfter isObj ord Δ f e tStar := by
          change _ = liveStepList isObj ord Δ f e tStar
            (L.stateBefore isObj ord Δ f e tStar) (L.events tStar)
          rw [(hsplit_spec kStar).1, liveStepList_append, liveStepList_cons]
        exact heq ▸ hres
      -- Induct from `tStar + 1` to `tStar + Δ + 1`.
      have hrun_inv : ∀ d, d ≤ Δ →
          ∀ q, ((L.stateBefore isObj ord Δ f e (tStar + 1 + d)).proc q).bal = bStar →
            ∃ pkt ∈ (L.stateBefore isObj ord Δ f e (tStar + 1 + d)).sent,
              pkt.pkt.src = q ∧ pkt.pkt.dest = ℓ ∧
              ∃ vb vl pr dc, pkt.pkt.body = .oneB bStar vb vl pr dc := by
        intro d; induction d with
        | zero => intro _; exact hafter_inv
        | succ d ihd =>
          intro hle
          have hpref_d : (L.stateBefore isObj ord Δ f e (tStar + 1 + (d + 1))).sent <+:
              (L.stateBefore isObj ord Δ f e (tStar + 2 * Δ + 1)).sent :=
            liveRun_stateBefore_sent_prefix isObj ord Δ f e L (by omega)
          have hbnd_d : AllBalBounded (L.stateBefore isObj ord Δ f e (tStar + 1 + d)) bStar :=
            hbnd_window (tStar + 1 + d) (by
              dsimp only [tStar, tickTime]
              have : 5 * (T₁ + (kStar + 1)) * Δ = 5 * (T₁ + kStar) * Δ + 5 * Δ := by ring
              omega)
          exact hstep_list_inv (tStar + 1 + d) _ (L.events (tStar + 1 + d)) hpref_d hbnd_d
            (ihd (by omega))
      have heq_t : tStar + 1 + Δ = tStar + Δ + 1 := by omega
      exact heq_t ▸ hrun_inv Δ le_rfl
    -- Every `q ∈ CorrectSet` receives `.oneA bStar` by `tStar + Δ`, reaches `bal = bStar`,
    -- sends `.oneB bStar` to `ℓ` by `tStar + Δ`, and `ℓ` records it by `tStar + 2 * Δ`.
    have hq_sub : CorrectSet ⊆
        oneBQuorum ((L.stateBefore isObj ord Δ f e (tStar + 2 * Δ + 1)).proc ℓ) bStar := by
      intro q hq_mem
      have hq_corr : q ∈ L.Correct isObj ord Δ f e := (hmem_corr q).mp hq_mem
      -- `ℓ` sent `.oneA bStar` to `q` at `tStar`.
      have hpkt_post : (⟨⟨ℓ, q, .oneA bStar⟩, tStar⟩ : TimedPacket P (FastMsg P V)) ∈
          sPostStar.sent :=
        List.mem_append_right _ (mem_mkTimedPackets_iff.mpr ⟨rfl, rfl, htick_emits_1A kStar q⟩)
      have hpref_after : sPostStar.sent <+: (L.stateAfter isObj ord Δ f e tStar).sent := by
        change _ <+: (liveStepList isObj ord Δ f e tStar
          (L.stateBefore isObj ord Δ f e tStar) (L.events tStar)).sent
        rw [(hsplit_spec kStar).1, liveStepList_append, liveStepList_cons]
        exact liveStepList_sent_prefix isObj ord Δ f e tStar _ (ysOf kStar)
      obtain ⟨id1, hid1, hget1⟩ := List.getElem_of_mem (hpref_after.subset hpkt_post)
      have hget1_after : (L.stateAfter isObj ord Δ f e tStar).sent[id1]? =
          some ⟨⟨ℓ, q, .oneA bStar⟩, tStar⟩ := by
        rw [List.getElem?_eq_getElem hid1, hget1]
      have hget1_d : (L.stateAfter isObj ord Δ f e (tStar + Δ)).sent[id1]? =
          some ⟨⟨ℓ, q, .oneA bStar⟩, tStar⟩ :=
        getElem?_of_prefix
          (liveRun_stateBefore_sent_prefix isObj ord Δ f e L (by omega)) hget1_after
      have hdel1 : id1 ∈ (L.stateBefore isObj ord Δ f e (tStar + Δ + 1)).delivered :=
        hps (tStar + Δ) id1 _ hget1_d hℓ_corr hq_corr
          (by have := htick_ge kStar; dsimp only []; omega)
      obtain ⟨td1, htd1_lt, dxs1, dys1, hd1_split, _⟩ := liveRun_delivered_witness hdel1
      let sD1 := liveStepList isObj ord Δ f e td1 (L.stateBefore isObj ord Δ f e td1) dxs1
      have hen_d1 : LiveActionEnabled isObj sD1 (.deliver id1) := by
        have hle := hval.enabled td1; rw [hd1_split, liveListEnabled_append] at hle; exact hle.2.1
      obtain ⟨pktD1, hgetD1, _, _⟩ := hen_d1
      have hpktD1 : pktD1 = ⟨⟨ℓ, q, .oneA bStar⟩, tStar⟩ := by
        have hpref1 : sD1.sent <+: (L.stateBefore isObj ord Δ f e (tStar + Δ + 1)).sent := by
          have h1 : sD1.sent <+: (L.stateBefore isObj ord Δ f e (td1 + 1)).sent := by
            change sD1.sent <+: (liveStepList isObj ord Δ f e td1
              (L.stateBefore isObj ord Δ f e td1) (L.events td1)).sent
            rw [hd1_split, liveStepList_append]
            exact liveStepList_sent_prefix isObj ord Δ f e td1 sD1 (.deliver id1 :: dys1)
          exact h1.trans (liveRun_stateBefore_sent_prefix isObj ord Δ f e L htd1_lt)
        exact Option.some.inj ((getElem?_of_prefix hpref1 hgetD1).symm.trans hget1_d)
      subst hpktD1
      have hbal_q_ge :
          bStar ≤ ((L.stateBefore isObj ord Δ f e (tStar + Δ + 1)).proc q).bal := by
        have h0 : bStar ≤ ((liveStep isObj ord Δ f e td1 sD1 (.deliver id1)).proc q).bal := by
          simp only [liveStep_deliver_some _ _ _ _ _ _ hgetD1, liveApplyOut_proc, ite_true,
            fastOnRecv_oneA]
          split_ifs with hlt
          · exact le_rfl
          · exact Nat.le_of_not_lt hlt
        have h1 : bStar ≤ ((L.stateBefore isObj ord Δ f e (td1 + 1)).proc q).bal := by
          change bStar ≤ ((liveStepList isObj ord Δ f e td1
            (L.stateBefore isObj ord Δ f e td1) (L.events td1)).proc q).bal
          rw [hd1_split, liveStepList_append, liveStepList_cons]
          exact h0.trans (liveStepList_local_mono isObj ord Δ f e td1 _ dys1 q).2.1
        exact h1.trans (liveRun_local_mono isObj ord Δ f e L htd1_lt q).2.1
      have hbal_q_le : ((L.stateBefore isObj ord Δ f e (tStar + Δ + 1)).proc q).bal ≤ bStar :=
        (hbnd_window (tStar + Δ + 1) (by
          dsimp only [tStar, tickTime]
          have : 5 * (T₁ + (kStar + 1)) * Δ = 5 * (T₁ + kStar) * Δ + 5 * Δ := by ring
          omega)).2.2.2.1 q
      obtain ⟨pkt1B, hm1B, hsrc1B, hdst1B, vb, vl, pr, dc, hbd1B⟩ :=
        hbal_oneB q (Nat.le_antisymm hbal_q_le hbal_q_ge)
      have hstime1B : pkt1B.sendTime < tStar + Δ + 1 :=
        ((liveRun_heartbeat_sound hval (tStar + Δ + 1)).1 pkt1B hm1B).1
      obtain ⟨id1B, hid1B, hget1B_0⟩ := List.getElem_of_mem hm1B
      have hget1B : (L.stateBefore isObj ord Δ f e (tStar + Δ + 1)).sent[id1B]? = some pkt1B := by
        rw [List.getElem?_eq_getElem hid1B, hget1B_0]
      have hget1B_2d : (L.stateAfter isObj ord Δ f e (tStar + 2 * Δ)).sent[id1B]? = some pkt1B :=
        getElem?_of_prefix (liveRun_stateBefore_sent_prefix isObj ord Δ f e L (by omega)) hget1B
      have hdel1B : id1B ∈ (L.stateBefore isObj ord Δ f e (tStar + 2 * Δ + 1)).delivered :=
        hps (tStar + 2 * Δ) id1B pkt1B hget1B_2d (hsrc1B ▸ hq_corr) (hdst1B ▸ hℓ_corr)
          (by have := htick_ge kStar; omega)
      obtain ⟨td2, htd2_lt, dxs2, dys2, hd2_split, _⟩ := liveRun_delivered_witness hdel1B
      let sD2 := liveStepList isObj ord Δ f e td2 (L.stateBefore isObj ord Δ f e td2) dxs2
      have hen_d2 : LiveActionEnabled isObj sD2 (.deliver id1B) := by
        have hle := hval.enabled td2; rw [hd2_split, liveListEnabled_append] at hle; exact hle.2.1
      obtain ⟨pktD2, hgetD2, _, _⟩ := hen_d2
      have hpktD2 : pktD2 = pkt1B := by
        have hpref2 : sD2.sent <+: (L.stateBefore isObj ord Δ f e (tStar + 2 * Δ + 1)).sent := by
          have h1 : sD2.sent <+: (L.stateBefore isObj ord Δ f e (td2 + 1)).sent := by
            change sD2.sent <+: (liveStepList isObj ord Δ f e td2
              (L.stateBefore isObj ord Δ f e td2) (L.events td2)).sent
            rw [hd2_split, liveStepList_append]
            exact liveStepList_sent_prefix isObj ord Δ f e td2 sD2 (.deliver id1B :: dys2)
          exact h1.trans (liveRun_stateBefore_sent_prefix isObj ord Δ f e L htd2_lt)
        exact Option.some.inj ((getElem?_of_prefix hpref2 hgetD2).symm.trans hget1B_2d)
      subst hpktD2
      have honeb_d2 :
          (((liveStep isObj ord Δ f e td2 sD2 (.deliver id1B)).proc ℓ).oneBs bStar q).isSome =
          true := by
        simp only [liveStep_deliver_some _ _ _ _ _ _ hgetD2, liveApplyOut_proc, hdst1B, ite_true,
          hbd1B]
        let oneBs' : ℕ → P → Option (OneBEntry P V) :=
          if ((sD2.proc ℓ).oneBs bStar pktD2.pkt.src).isNone = true then
            fun b' r' => if b' = bStar ∧ r' = pktD2.pkt.src then some ⟨vb, vl, pr, dc⟩
              else (sD2.proc ℓ).oneBs b' r'
          else (sD2.proc ℓ).oneBs
        have hsame : (fastOnRecv isObj ord f e ℓ td2 pktD2.pkt.src (.oneB bStar vb vl pr dc)
            (sD2.proc ℓ)).nextState.oneBs = oneBs' := by
          rw [fastOnRecv_oneB]; dsimp only [oneBs']
          split_ifs <;> first | rfl | (split <;> rfl)
        rw [hsame]; dsimp only [oneBs']; rw [hsrc1B]
        by_cases hnone : ((sD2.proc ℓ).oneBs bStar q).isNone = true
        · simp [hnone]
        · have hnf : ((sD2.proc ℓ).oneBs bStar q).isNone = false := Bool.eq_false_iff.mpr hnone
          simp only [hnf, Bool.false_eq_true, ↓reduceIte]
          exact Option.isSome_iff_ne_none.mpr fun h => hnone (by simp [h])
      have honeb_td2 :
          (((L.stateBefore isObj ord Δ f e (td2 + 1)).proc ℓ).oneBs bStar q).isSome = true := by
        change (((liveStepList isObj ord Δ f e td2 (L.stateBefore isObj ord Δ f e td2)
          (L.events td2)).proc ℓ).oneBs bStar q).isSome = true
        rw [hd2_split, liveStepList_append, liveStepList_cons]
        exact liveStepList_oneBs_mono isObj ord Δ f e td2 _ dys2 ℓ bStar q honeb_d2
      have honeb_2d := liveRun_oneBs_mono isObj ord Δ f e L htd2_lt ℓ bStar q honeb_td2
      simp [honeb_2d]
    have hq_empty :
        (oneBQuorum ((L.stateBefore isObj ord Δ f e tStar).proc ℓ) bStar).card = 0 := by
      have hempty : oneBQuorum ((L.stateBefore isObj ord Δ f e tStar).proc ℓ) bStar = ∅ := by
        ext q; simp only [mem_oneBQuorum_iff, Finset.notMem_empty, iff_false]
        intro hsome
        have hle1 := (liveRun_allBalBounded_maxOneA hval tStar).2.2.2.2.1 ℓ bStar q hsome
        have hle2 : maxOneA (L.stateBefore isObj ord Δ f e tStar) ≤ maxOneA (sPre kStar) :=
          maxOneA_le_of_prefix
            (liveStepList_sent_prefix isObj ord Δ f e tStar
              (L.stateBefore isObj ord Δ f e tStar) (xsOf kStar))
        omega
      rw [hempty, Finset.card_empty]
    have htrig := liveRun_oneB_quorum_triggers_sent2A hbStar_pos hbStar_own
      (t₁ := tStar) (t₂ := tStar + 2 * Δ + 1) (by omega)
      (fun t ht => hTw t (by have := htick_ge kStar; omega))
      (by rw [hq_empty]; omega)
      (hC_ge.trans (Finset.card_le_card hq_sub))
    exact hnot_s2a htrig
  -- Step 9: From `sent2A bStar = true` at `tStar + 2 * Δ + 1`, broadcast `.twoA bStar v` to all
  -- `q ∈ CorrectSet`, collect `.twoB bStar v` at `ℓ` by `tStar + 4 * Δ + 1`, and decide!
  obtain ⟨v, hv2A⟩ := (liveRun_sent2AInv hval (tStar + 2 * Δ + 1)).1 ℓ bStar hs2a_true
  have h2b_sub : CorrectSet ⊆
      twoBVoters ((L.stateBefore isObj ord Δ f e (tStar + 4 * Δ + 1)).proc ℓ) bStar v := by
    intro q hq_mem
    have hq_corr : q ∈ L.Correct isObj ord Δ f e := (hmem_corr q).mp hq_mem
    obtain ⟨pkt2A, hm2A, hsrc2A, hdst2A, hbd2A⟩ := hv2A q
    have hstime2A : pkt2A.sendTime < tStar + 2 * Δ + 1 :=
      ((liveRun_heartbeat_sound hval (tStar + 2 * Δ + 1)).1 pkt2A hm2A).1
    obtain ⟨id2A, hid2A, hget2A_0⟩ := List.getElem_of_mem hm2A
    have hget2A :
        (L.stateBefore isObj ord Δ f e (tStar + 2 * Δ + 1)).sent[id2A]? = some pkt2A := by
      rw [List.getElem?_eq_getElem hid2A, hget2A_0]
    have hget2A_3d : (L.stateAfter isObj ord Δ f e (tStar + 3 * Δ)).sent[id2A]? = some pkt2A :=
      getElem?_of_prefix (liveRun_stateBefore_sent_prefix isObj ord Δ f e L (by omega)) hget2A
    have hdel2A : id2A ∈ (L.stateBefore isObj ord Δ f e (tStar + 3 * Δ + 1)).delivered :=
      hps (tStar + 3 * Δ) id2A pkt2A hget2A_3d (hsrc2A ▸ hℓ_corr) (hdst2A ▸ hq_corr)
        (by have := htick_ge kStar; omega)
    obtain ⟨td3, htd3_lt, dxs3, dys3, hd3_split, _⟩ := liveRun_delivered_witness hdel2A
    let sD3 := liveStepList isObj ord Δ f e td3 (L.stateBefore isObj ord Δ f e td3) dxs3
    have hen_d3 : LiveActionEnabled isObj sD3 (.deliver id2A) := by
      have hle := hval.enabled td3; rw [hd3_split, liveListEnabled_append] at hle; exact hle.2.1
    obtain ⟨pktD3, hgetD3, _, _⟩ := hen_d3
    have hpktD3 : pktD3 = pkt2A := by
      have hpref3 : sD3.sent <+: (L.stateBefore isObj ord Δ f e (tStar + 3 * Δ + 1)).sent := by
        have h1 : sD3.sent <+: (L.stateBefore isObj ord Δ f e (td3 + 1)).sent := by
          change sD3.sent <+: (liveStepList isObj ord Δ f e td3
            (L.stateBefore isObj ord Δ f e td3) (L.events td3)).sent
          rw [hd3_split, liveStepList_append]
          exact liveStepList_sent_prefix isObj ord Δ f e td3 sD3 (.deliver id2A :: dys3)
        exact h1.trans (liveRun_stateBefore_sent_prefix isObj ord Δ f e L htd3_lt)
      exact Option.some.inj ((getElem?_of_prefix hpref3 hgetD3).symm.trans hget2A_3d)
    subst hpktD3
    -- At `sD3`, `(sD3.proc q).bal ≤ bStar` since `td3 < tStar + 3 * Δ + 1`.
    have hq_bal_le : (sD3.proc q).bal ≤ bStar := by
      have hmono1 :
          (sD3.proc q).bal ≤ ((L.stateBefore isObj ord Δ f e (td3 + 1)).proc q).bal := by
        change (sD3.proc q).bal ≤ ((liveStepList isObj ord Δ f e td3
          (L.stateBefore isObj ord Δ f e td3) (L.events td3)).proc q).bal
        rw [hd3_split, liveStepList_append]
        exact (liveStepList_local_mono isObj ord Δ f e td3 sD3 (.deliver id2A :: dys3) q).2.1
      have hmono2 : ((L.stateBefore isObj ord Δ f e (td3 + 1)).proc q).bal ≤
          ((L.stateBefore isObj ord Δ f e (tStar + 3 * Δ + 1)).proc q).bal :=
        (liveRun_local_mono isObj ord Δ f e L htd3_lt q).2.1
      have hle_b := (hbnd_window (tStar + 3 * Δ + 1) (by
        dsimp only [tStar, tickTime]
        have : 5 * (T₁ + (kStar + 1)) * Δ = 5 * (T₁ + kStar) * Δ + 5 * Δ := by ring
        omega)).2.2.2.1 q
      omega
    have h2b_emitted : (⟨⟨q, ℓ, .twoB bStar v⟩, td3⟩ : TimedPacket P (FastMsg P V)) ∈
        (liveStep isObj ord Δ f e td3 sD3 (.deliver id2A)).sent := by
      rw [liveStep_deliver_some _ _ _ _ _ _ hgetD3, liveApplyOut_sent]
      refine List.mem_append_right _ (mem_mkTimedPackets_iff.mpr ⟨hdst2A.symm, rfl, ?_⟩)
      rw [hdst2A, hsrc2A, hbd2A, fastOnRecv_twoA]
      have hcond : (sD3.proc q).bal ≤ bStar ∧ 0 < bStar := ⟨hq_bal_le, hbStar_pos⟩
      simp only [hcond.1, hcond.2, and_self, ↓reduceIte, List.mem_singleton]
    have hpref_3d : (liveStep isObj ord Δ f e td3 sD3 (.deliver id2A)).sent <+:
        (L.stateBefore isObj ord Δ f e (tStar + 3 * Δ + 1)).sent := by
      have h1 : (liveStep isObj ord Δ f e td3 sD3 (.deliver id2A)).sent <+:
          (L.stateBefore isObj ord Δ f e (td3 + 1)).sent := by
        change _ <+: (liveStepList isObj ord Δ f e td3
          (L.stateBefore isObj ord Δ f e td3) (L.events td3)).sent
        rw [hd3_split, liveStepList_append, liveStepList_cons]
        exact liveStepList_sent_prefix isObj ord Δ f e td3 _ dys3
      exact h1.trans (liveRun_stateBefore_sent_prefix isObj ord Δ f e L htd3_lt)
    obtain ⟨id2B, hid2B, hget2B_0⟩ := List.getElem_of_mem (hpref_3d.subset h2b_emitted)
    have hget2B : (L.stateBefore isObj ord Δ f e (tStar + 3 * Δ + 1)).sent[id2B]? =
        some ⟨⟨q, ℓ, .twoB bStar v⟩, td3⟩ := by
      rw [List.getElem?_eq_getElem hid2B, hget2B_0]
    have hget2B_4d : (L.stateAfter isObj ord Δ f e (tStar + 4 * Δ)).sent[id2B]? =
        some ⟨⟨q, ℓ, .twoB bStar v⟩, td3⟩ :=
      getElem?_of_prefix (liveRun_stateBefore_sent_prefix isObj ord Δ f e L (by omega)) hget2B
    have hdel2B : id2B ∈ (L.stateBefore isObj ord Δ f e (tStar + 4 * Δ + 1)).delivered :=
      hps (tStar + 4 * Δ) id2B _ hget2B_4d hq_corr hℓ_corr
        (by have := htick_ge kStar; dsimp only []; omega)
    obtain ⟨td4, htd4_lt, dxs4, dys4, hd4_split, _⟩ := liveRun_delivered_witness hdel2B
    let sD4 := liveStepList isObj ord Δ f e td4 (L.stateBefore isObj ord Δ f e td4) dxs4
    have hen_d4 : LiveActionEnabled isObj sD4 (.deliver id2B) := by
      have hle := hval.enabled td4; rw [hd4_split, liveListEnabled_append] at hle; exact hle.2.1
    obtain ⟨pktD4, hgetD4, _, _⟩ := hen_d4
    have hpktD4 : pktD4 = ⟨⟨q, ℓ, .twoB bStar v⟩, td3⟩ := by
      have hpref4 : sD4.sent <+: (L.stateBefore isObj ord Δ f e (tStar + 4 * Δ + 1)).sent := by
        have h1 : sD4.sent <+: (L.stateBefore isObj ord Δ f e (td4 + 1)).sent := by
          change sD4.sent <+: (liveStepList isObj ord Δ f e td4
            (L.stateBefore isObj ord Δ f e td4) (L.events td4)).sent
          rw [hd4_split, liveStepList_append]
          exact liveStepList_sent_prefix isObj ord Δ f e td4 sD4 (.deliver id2B :: dys4)
        exact h1.trans (liveRun_stateBefore_sent_prefix isObj ord Δ f e L htd4_lt)
      exact Option.some.inj ((getElem?_of_prefix hpref4 hgetD4).symm.trans hget2B_4d)
    subst hpktD4
    have h2b_d4 : ((liveStep isObj ord Δ f e td4 sD4 (.deliver id2B)).proc ℓ).twoBs bStar v q =
        true := by
      simp only [liveStep_deliver_some _ _ _ _ _ _ hgetD4, liveApplyOut_proc, ite_true,
        fastOnRecv_twoB]
      split_ifs <;> simp
    have h2b_td4 :
        ((L.stateBefore isObj ord Δ f e (td4 + 1)).proc ℓ).twoBs bStar v q = true := by
      change ((liveStepList isObj ord Δ f e td4 (L.stateBefore isObj ord Δ f e td4)
        (L.events td4)).proc ℓ).twoBs bStar v q = true
      rw [hd4_split, liveStepList_append, liveStepList_cons]
      exact (liveStepList_local_mono isObj ord Δ f e td4 _ dys4 ℓ).2.2.2.2.2.2.1 bStar v q h2b_d4
    have h2b_4d :=
      (liveRun_local_mono isObj ord Δ f e L htd4_lt ℓ).2.2.2.2.2.2.1 bStar v q h2b_td4
    simp [h2b_4d]
  have h2b_init : (twoBVoters ((L.stateBefore isObj ord Δ f e 0).proc ℓ) bStar v).card = 0 := by
    have hempty : twoBVoters ((L.stateBefore isObj ord Δ f e 0).proc ℓ) bStar v = ∅ := by
      ext q; simp only [mem_twoBVoters_iff, Finset.notMem_empty, iff_false]
      rw [LiveRun.stateBefore_zero, LiveRun.initState_proc]
      rw [(hval.init_clean ℓ).2.2.2.2.2.2 bStar v q]; simp
    rw [hempty, Finset.card_empty]
  have hdec_final := liveRun_twoB_quorum_triggers_decide (L := L) hbStar_pos
    (T := tStar + 4 * Δ + 1) (by rw [h2b_init]; omega)
    (hC_ge.trans (Finset.card_le_card h2b_sub))
  rw [hno_dec ℓ hℓ_corr (tStar + 4 * Δ + 1)] at hdec_final
  cases hdec_final

end Papers.arxiv_2505_03627

