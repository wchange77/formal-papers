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

public import Papers.arxiv_2505_03627.ProtocolOmega

/-!
# Slow-Path Liveness Invariants and Threshold-Crossing Lemmas

Supporting invariants and threshold-crossing lemmas for slow-path termination of the Figure 1 /
Section C.1 consensus protocol (`ProtocolTermination.lean`):

## Main definitions

* `DecideRelayInv`: whenever a process has `decided = some v`, it has sent `.decide v` to all
  other processes.
* `maxOneA`, `AllBalBounded`: global upper bound across all `1A`/`1B`/`2A` packets and local
  ballot/quorum fields.
* `Sent2AInv`: correspondence between `sent2A b = true` and `.twoA b v` broadcasts.

## Main results

* `liveRun_decide_relay`: once any correct process decides, every correct process eventually
  decides via one-time `Decide` relay and partial synchrony.
* `liveRun_allBalBounded_maxOneA`: every reachable `LiveState` satisfies
  `AllBalBounded s (maxOneA s)`.
* `liveRun_oneB_quorum_triggers_sent2A`, `liveRun_twoB_quorum_triggers_decide`: crossing the
  `n - f` quorum threshold for `1B(b)` or `2B(b, v)` forces `sent2A b = true` or a decision.
-/

public section

namespace Papers.arxiv_2505_03627

private theorem ite_true_of {P : Prop} [Decidable P] {α : Sort*} {x y : α} (h : P) :
    (if P then x else y) = x := by
  split_ifs
  rfl

private theorem ite_false_of {P : Prop} [Decidable P] {α : Sort*} {x y : α} (h : ¬ P) :
    (if P then x else y) = y := by
  split_ifs
  rfl

private theorem fastOnTick_fields_unchanged {P V : Type*} [Fintype P] [DecidableEq P]
    (isObj : Bool) (ord : P ≃ Fin (Fintype.card P)) (Δ e : ℕ) (p : P) (t : ℕ)
    (st : FastLocalState P V) :
    let st' := (fastOnTick isObj ord Δ e p t st).nextState
    st'.oneBs = st.oneBs ∧ st'.bal = st.bal ∧ st'.sent2A = st.sent2A ∧ st'.twoBs = st.twoBs := by
  by_cases h1 : (!isObj) = true ∧ (!st.started) = true
  · have hobj : isObj = false := by cases isObj <;> simp at h1 ⊢
    have hst : st.started = false := by cases h : st.started <;> simp [h] at h1 ⊢
    subst hobj; rw [fastOnTick_task_not_started ord Δ e p t st hst]; dsimp only []
    cases st.initial with
    | none => exact ⟨rfl, rfl, rfl, rfl⟩
    | some _ => split_ifs <;> exact ⟨rfl, rfl, rfl, rfl⟩
  · rw [fastOnTick_of_not_start isObj ord Δ e p t st h1]
    split_ifs <;> exact ⟨rfl, rfl, rfl, rfl⟩

private theorem fastOnPropose_fields_unchanged {P V : Type*} [Fintype P] [DecidableEq P]
    (ord : P ≃ Fin (Fintype.card P)) (e : ℕ) (p : P) (t : ℕ) (v : V) (st : FastLocalState P V) :
    let st' := (fastOnPropose ord e p t v st).nextState
    st'.oneBs = st.oneBs ∧ st'.bal = st.bal ∧ st'.sent2A = st.sent2A ∧ st'.twoBs = st.twoBs := by
  cases hv : st.val with
  | none =>
    rw [fastOnPropose_of_val_none ord e p t v st hv]; dsimp only []
    split_ifs <;> exact ⟨rfl, rfl, rfl, rfl⟩
  | some w =>
    rw [fastOnPropose_of_val_some ord e p t v w st hv]; exact ⟨rfl, rfl, rfl, rfl⟩

private theorem fastOnTick_no_1b_2a {P V : Type*} [Fintype P] [DecidableEq P]
    (isObj : Bool) (ord : P ≃ Fin (Fintype.card P)) (Δ e : ℕ) (p : P) (t : ℕ)
    (st : FastLocalState P V) {pair : P × FastMsg P V}
    (hpair : pair ∈ (fastOnTick isObj ord Δ e p t st).outgoing) :
    (∀ b vb vl pr dc, pair.2 ≠ .oneB b vb vl pr dc) ∧ (∀ b v, pair.2 ≠ .twoA b v) := by
  by_cases h1 : (!isObj) = true ∧ (!st.started) = true
  · have hobj : isObj = false := by cases isObj <;> simp at h1 ⊢
    have hst : st.started = false := by cases h : st.started <;> simp [h] at h1 ⊢
    subst hobj; rw [fastOnTick_task_not_started ord Δ e p t st hst] at hpair
    cases hi : st.initial with
    | none => rw [hi] at hpair; cases hpair
    | some w =>
      rw [hi] at hpair; dsimp only [] at hpair; split_ifs at hpair
      · rcases List.mem_append.mp hpair with ha | hb
        · have h0 := ((mem_broadcastOthers_iff ord p _ _).mp ha).2
          exact ⟨fun _ _ _ _ _ h => (by rw [h0] at h; cases h),
            fun _ _ h => (by rw [h0] at h; cases h)⟩
        · have h0 := ((mem_broadcastOthers_iff ord p _ _).mp hb).2
          exact ⟨fun _ _ _ _ _ h => (by rw [h0] at h; cases h),
            fun _ _ h => (by rw [h0] at h; cases h)⟩
      · have h0 := ((mem_broadcastOthers_iff ord p _ _).mp hpair).2
        exact ⟨fun _ _ _ _ _ h => (by rw [h0] at h; cases h),
          fun _ _ h => (by rw [h0] at h; cases h)⟩
  · rw [fastOnTick_of_not_start isObj ord Δ e p t st h1] at hpair
    split_ifs at hpair
    · rcases List.mem_append.mp hpair with ha | hb
      · have h0 := ((mem_broadcastOthers_iff ord p _ _).mp ha).2
        exact ⟨fun _ _ _ _ _ h => (by rw [h0] at h; cases h),
          fun _ _ h => (by rw [h0] at h; cases h)⟩
      · have h0 := (mem_broadcastAll_iff ord _ _).mp hb
        exact ⟨fun _ _ _ _ _ h => (by rw [h0] at h; cases h),
          fun _ _ h => (by rw [h0] at h; cases h)⟩
    · have h0 := ((mem_broadcastOthers_iff ord p _ _).mp hpair).2
      exact ⟨fun _ _ _ _ _ h => (by rw [h0] at h; cases h),
        fun _ _ h => (by rw [h0] at h; cases h)⟩
    · cases hpair

private theorem fastOnPropose_no_1b_2a {P V : Type*} [Fintype P] [DecidableEq P]
    (ord : P ≃ Fin (Fintype.card P)) (e : ℕ) (p : P) (t : ℕ) (w : V)
    (st : FastLocalState P V) {pair : P × FastMsg P V}
    (hpair : pair ∈ (fastOnPropose ord e p t w st).outgoing) :
    (∀ b vb vl pr dc, pair.2 ≠ .oneB b vb vl pr dc) ∧ (∀ b v, pair.2 ≠ .twoA b v) := by
  cases hv : st.val with
  | none =>
    rw [fastOnPropose_of_val_none ord e p t w st hv] at hpair
    dsimp only [] at hpair; split_ifs at hpair
    · rcases List.mem_append.mp hpair with h12 | hc
      · rcases List.mem_append.mp h12 with ha | hb
        · have h0 := ((mem_broadcastOthers_iff ord p _ _).mp ha).2
          exact ⟨fun _ _ _ _ _ h => (by rw [h0] at h; cases h),
            fun _ _ h => (by rw [h0] at h; cases h)⟩
        · have h0 := ((mem_broadcastOthers_iff ord p _ _).mp hb).2
          exact ⟨fun _ _ _ _ _ h => (by rw [h0] at h; cases h),
            fun _ _ h => (by rw [h0] at h; cases h)⟩
      · have h0 := ((mem_broadcastOthers_iff ord p _ _).mp hc).2
        exact ⟨fun _ _ _ _ _ h => (by rw [h0] at h; cases h),
          fun _ _ h => (by rw [h0] at h; cases h)⟩
    · rcases List.mem_append.mp hpair with ha | hb
      · have h0 := ((mem_broadcastOthers_iff ord p _ _).mp ha).2
        exact ⟨fun _ _ _ _ _ h => (by rw [h0] at h; cases h),
          fun _ _ h => (by rw [h0] at h; cases h)⟩
      · have h0 := ((mem_broadcastOthers_iff ord p _ _).mp hb).2
        exact ⟨fun _ _ _ _ _ h => (by rw [h0] at h; cases h),
          fun _ _ h => (by rw [h0] at h; cases h)⟩
  | some v0 =>
    rw [fastOnPropose_of_val_some ord e p t w v0 st hv] at hpair
    have h0 := ((mem_broadcastOthers_iff ord p _ _).mp hpair).2
    exact ⟨fun _ _ _ _ _ h => (by rw [h0] at h; cases h),
      fun _ _ h => (by rw [h0] at h; cases h)⟩

/-! ### Part 1: `oneBs` Monotonicity & Decision Relay -/

theorem liveStep_oneBs_mono {P V : Type*} [Fintype P] [DecidableEq P] [LinearOrder V]
    (isObj : Bool) (ord : P ≃ Fin (Fintype.card P)) (Δ f e t : ℕ)
    (s : LiveState P V) (a : ObjectAction P V) (p : P) (b : ℕ) (q : P)
    (h : ((s.proc p).oneBs b q).isSome = true) :
    (((liveStep isObj ord Δ f e t s a).proc p).oneBs b q).isSome = true := by
  cases a with
  | crash _ => exact h
  | tick r =>
    by_cases hpr : p = r
    · subst hpr
      have heq := (fastOnTick_fields_unchanged isObj ord Δ e p t (s.proc p)).1
      simpa [liveStep_tick, heq] using h
    · simpa [liveStep_tick, hpr] using h
  | propose r v =>
    by_cases hpr : p = r
    · subst hpr
      have heq := (fastOnPropose_fields_unchanged ord e p t v (s.proc p)).1
      simpa [liveStep_propose, heq] using h
    · simpa [liveStep_propose, hpr] using h
  | deliver id =>
    cases hget : s.sent[id]? with
    | none => rw [liveStep_deliver_none _ _ _ _ _ _ hget]; exact h
    | some pkt =>
      rw [liveStep_deliver_some _ _ _ _ _ _ hget, liveApplyOut_proc]
      by_cases hpd : p = pkt.pkt.dest
      · subst hpd
        simp only [ite_true]
        cases pkt.pkt.body with
        | propose _ | oneA _ | twoA _ _ | twoB _ _ | decide _ =>
          first
          | (rw [fastOnRecv_propose]; dsimp only [])
          | rw [fastOnRecv_oneA]
          | rw [fastOnRecv_twoA]
          | (rw [fastOnRecv_twoB]; dsimp only [])
          | rw [fastOnRecv_decide]
          split_ifs <;> exact h
        | heartbeat _ | wakeup _ => exact h
        | oneB b0 vb vl pr dc =>
          let oneBs' : ℕ → P → Option (OneBEntry P V) :=
            if ((s.proc pkt.pkt.dest).oneBs b0 pkt.pkt.src).isNone = true then
              fun b' q' =>
                if b' = b0 ∧ q' = pkt.pkt.src then some ⟨vb, vl, pr, dc⟩
                else (s.proc pkt.pkt.dest).oneBs b' q'
            else (s.proc pkt.pkt.dest).oneBs
          have hsame : (fastOnRecv isObj ord f e pkt.pkt.dest t pkt.pkt.src
              (.oneB b0 vb vl pr dc) (s.proc pkt.pkt.dest)).nextState.oneBs = oneBs' := by
            rw [fastOnRecv_oneB]; dsimp only [oneBs']
            split_ifs <;> first | rfl | (split <;> rfl)
          rw [hsame]
          dsimp only [oneBs']
          by_cases hnone : ((s.proc pkt.pkt.dest).oneBs b0 pkt.pkt.src).isNone = true
          · simp only [hnone, ↓reduceIte]
            by_cases heq : b = b0 ∧ q = pkt.pkt.src
            · simp [heq]
            · simp [heq, h]
          · simp [hnone, h]
      · simp only [hpd, ite_false]; exact h

theorem liveStepList_oneBs_mono {P V : Type*} [Fintype P] [DecidableEq P] [LinearOrder V]
    (isObj : Bool) (ord : P ≃ Fin (Fintype.card P)) (Δ f e t : ℕ)
    (s : LiveState P V) (acts : List (ObjectAction P V)) (p : P) (b : ℕ) (q : P)
    (h : ((s.proc p).oneBs b q).isSome = true) :
    (((liveStepList isObj ord Δ f e t s acts).proc p).oneBs b q).isSome = true := by
  induction acts generalizing s with
  | nil => exact h
  | cons a rest ih => exact ih _ (liveStep_oneBs_mono isObj ord Δ f e t s a p b q h)

theorem liveRun_oneBs_mono {P V : Type*} [Fintype P] [DecidableEq P] [LinearOrder V]
    (isObj : Bool) (ord : P ≃ Fin (Fintype.card P)) (Δ f e : ℕ) (L : LiveRun P V)
    {t₁ t₂ : ℕ} (hle : t₁ ≤ t₂) (p : P) (b : ℕ) (q : P)
    (h : (((L.stateBefore isObj ord Δ f e t₁).proc p).oneBs b q).isSome = true) :
    (((L.stateBefore isObj ord Δ f e t₂).proc p).oneBs b q).isSome = true := by
  induction hle with
  | refl => exact h
  | step _ ih => exact liveStepList_oneBs_mono isObj ord Δ f e _ _ _ p b q ih

/-- Decision-relay invariant: whenever `p` has `decided = some v`, `p` has already sent `.decide v`
to every `q ≠ p`. -/
@[expose] def DecideRelayInv {P V : Type*} (s : LiveState P V) : Prop :=
  ∀ p v, (s.proc p).decided = some v → ∀ q, q ≠ p →
    ∃ pkt ∈ s.sent, pkt.pkt.src = p ∧ pkt.pkt.dest = q ∧ pkt.pkt.body = .decide v

theorem liveStep_decideRelayInv {P V : Type*} [Fintype P] [DecidableEq P] [LinearOrder V]
    (isObj : Bool) (ord : P ≃ Fin (Fintype.card P)) (Δ f e t : ℕ)
    {s : LiveState P V} {a : ObjectAction P V}
    (hinv : DecideRelayInv s) :
    DecideRelayInv (liveStep isObj ord Δ f e t s a) := by
  intro p v hdec q hqp
  have hlift : (s.proc p).decided = some v →
      ∃ pkt ∈ (liveStep isObj ord Δ f e t s a).sent,
        pkt.pkt.src = p ∧ pkt.pkt.dest = q ∧ pkt.pkt.body = .decide v := by
    intro h0
    obtain ⟨pkt, hm, a1, a2, a3⟩ := hinv p v h0 q hqp
    exact ⟨pkt, (liveStep_sent_prefix isObj ord Δ f e t s a).subset hm, a1, a2, a3⟩
  cases a with
  | crash _ => exact hlift hdec
  | tick r =>
    by_cases hpr : p = r
    · subst hpr
      rw [liveStep_tick, liveApplyOut_proc] at hdec
      rw [liveStep_tick, liveApplyOut_sent]
      simp only [ite_true] at hdec
      by_cases hst0 : (!isObj) = true ∧ (!(s.proc p).started) = true
      · have hobj : isObj = false := by cases isObj <;> simp at hst0 ⊢
        have hstf : (s.proc p).started = false := by
          cases h : (s.proc p).started <;> simp [h] at hst0 ⊢
        subst hobj
        rw [fastOnTick_task_not_started ord Δ e p t (s.proc p) hstf] at hdec ⊢
        cases hi : (s.proc p).initial with
        | none =>
          have h0 : (s.proc p).decided = some v := by simpa [hi] using hdec
          have ⟨pkt, hm, a1, a2, a3⟩ := hinv p v h0 q hqp
          exact ⟨pkt, List.mem_append_left _ hm, a1, a2, a3⟩
        | some w =>
          rw [hi] at hdec; dsimp only [] at hdec ⊢
          by_cases hfc : (s.proc p).bal = 0 ∧ (s.proc p).val.isNone = true ∧
              (s.proc p).decided.isNone = true ∧ Fintype.card P - e ≤ 1
          · rw [ite_true_of hfc] at hdec ⊢
            injection hdec with hw; subst hw
            refine ⟨⟨⟨p, q, .decide w⟩, t⟩, List.mem_append_right _
              (mem_mkTimedPackets_iff.mpr ⟨rfl, rfl, ?_⟩), rfl, rfl, rfl⟩
            exact List.mem_append_right _ ((mem_broadcastOthers_iff ord p _ _).mpr ⟨hqp, rfl⟩)
          · rw [ite_false_of hfc] at hdec
            have ⟨pkt, hm, a1, a2, a3⟩ := hinv p v hdec q hqp
            exact ⟨pkt, List.mem_append_left _ hm, a1, a2, a3⟩
      · rw [fastOnTick_of_not_start isObj ord Δ e p t (s.proc p) hst0] at hdec
        split_ifs at hdec <;> (have ⟨pkt, hm, a1, a2, a3⟩ := hinv p v hdec q hqp
                               exact ⟨pkt, List.mem_append_left _ hm, a1, a2, a3⟩)
    · exact hlift (by simpa [liveStep_tick, hpr] using hdec)
  | propose r w =>
    by_cases hpr : p = r
    · subst hpr
      rw [liveStep_propose, liveApplyOut_proc] at hdec
      rw [liveStep_propose, liveApplyOut_sent]
      simp only [ite_true] at hdec
      cases hv : (s.proc p).val with
      | none =>
        rw [fastOnPropose_of_val_none ord e p t w (s.proc p) hv] at hdec ⊢
        dsimp only [] at hdec ⊢
        split_ifs at hdec with hfc
        · injection hdec with hw; subst hw
          refine ⟨⟨⟨p, q, .decide w⟩, t⟩, List.mem_append_right _
            (mem_mkTimedPackets_iff.mpr ⟨rfl, rfl, ?_⟩), rfl, rfl, rfl⟩
          simp only [hfc]
          exact List.mem_append_right _ ((mem_broadcastOthers_iff ord p _ _).mpr ⟨hqp, rfl⟩)
        · have ⟨pkt, hm, a1, a2, a3⟩ := hinv p v hdec q hqp
          exact ⟨pkt, List.mem_append_left _ hm, a1, a2, a3⟩
      | some v0 =>
        rw [fastOnPropose_of_val_some ord e p t w v0 (s.proc p) hv] at hdec
        have ⟨pkt, hm, a1, a2, a3⟩ := hinv p v hdec q hqp
        exact ⟨pkt, List.mem_append_left _ hm, a1, a2, a3⟩
    · exact hlift (by simpa [liveStep_propose, hpr] using hdec)
  | deliver id =>
    cases hget : s.sent[id]? with
    | none => exact hlift (by simpa [liveStep_deliver_none _ _ _ _ _ _ hget] using hdec)
    | some pkt0 =>
      rw [liveStep_deliver_some _ _ _ _ _ _ hget] at hdec ⊢
      by_cases hpd : p = pkt0.pkt.dest
      · subst hpd
        rw [liveApplyOut_proc] at hdec; rw [liveApplyOut_sent]
        simp only [ite_true] at hdec
        cases hbd : pkt0.pkt.body with
        | propose _ | oneA _ | twoA _ _ =>
          rw [hbd] at hdec
          first
          | (rw [fastOnRecv_propose] at hdec; dsimp only [] at hdec)
          | rw [fastOnRecv_oneA] at hdec
          | rw [fastOnRecv_twoA] at hdec
          split_ifs at hdec <;>
            (have ⟨pkt, hm, a1, a2, a3⟩ := hinv pkt0.pkt.dest v hdec q hqp
             exact ⟨pkt, List.mem_append_left _ hm, a1, a2, a3⟩)
        | heartbeat _ | wakeup _ =>
          rw [hbd] at hdec
          have ⟨pkt, hm, a1, a2, a3⟩ := hinv pkt0.pkt.dest v hdec q hqp
          exact ⟨pkt, List.mem_append_left _ hm, a1, a2, a3⟩
        | oneB _ _ _ _ _ =>
          rw [hbd, fastOnRecv_oneB] at hdec; dsimp only [] at hdec
          split_ifs at hdec <;>
            first
            | (have ⟨pkt, hm, a1, a2, a3⟩ := hinv pkt0.pkt.dest v hdec q hqp
               exact ⟨pkt, List.mem_append_left _ hm, a1, a2, a3⟩)
            | (split at hdec <;>
               (have ⟨pkt, hm, a1, a2, a3⟩ := hinv pkt0.pkt.dest v hdec q hqp
                exact ⟨pkt, List.mem_append_left _ hm, a1, a2, a3⟩))
        | twoB b w =>
          rw [hbd] at hdec
          rw [fastOnRecv_twoB] at hdec ⊢; dsimp only [] at hdec ⊢
          split_ifs at hdec with htr
          · injection hdec with hw; subst hw
            refine ⟨⟨⟨pkt0.pkt.dest, q, .decide w⟩, t⟩, List.mem_append_right _
              (mem_mkTimedPackets_iff.mpr ⟨rfl, rfl, ?_⟩), rfl, rfl, rfl⟩
            rw [ite_true_of htr]
            exact (mem_broadcastOthers_iff ord pkt0.pkt.dest _ _).mpr ⟨hqp, rfl⟩
          · have ⟨pkt, hm, a1, a2, a3⟩ := hinv pkt0.pkt.dest v hdec q hqp
            exact ⟨pkt, List.mem_append_left _ hm, a1, a2, a3⟩
        | decide w =>
          rw [hbd] at hdec
          rw [fastOnRecv_decide] at hdec ⊢
          split_ifs at hdec with htr
          · injection hdec with hw; subst hw
            refine ⟨⟨⟨pkt0.pkt.dest, q, .decide w⟩, t⟩, List.mem_append_right _
              (mem_mkTimedPackets_iff.mpr ⟨rfl, rfl, ?_⟩), rfl, rfl, rfl⟩
            rw [ite_true_of htr]
            exact (mem_broadcastOthers_iff ord pkt0.pkt.dest _ _).mpr ⟨hqp, rfl⟩
          · have ⟨pkt, hm, a1, a2, a3⟩ := hinv pkt0.pkt.dest v hdec q hqp
            exact ⟨pkt, List.mem_append_left _ hm, a1, a2, a3⟩
      · have h0 : (s.proc p).decided = some v := by simpa [hpd] using hdec
        have ⟨pkt, hm, a1, a2, a3⟩ := hinv p v h0 q hqp
        exact ⟨pkt, List.mem_append_left _ hm, a1, a2, a3⟩

theorem liveRun_decideRelayInv {P V : Type*} [Fintype P] [DecidableEq P] [LinearOrder V]
    {isObj : Bool} {ord : P ≃ Fin (Fintype.card P)} {Δ f e : ℕ} {L : LiveRun P V}
    (hval : L.Valid isObj ord Δ f e) (T : ℕ) :
    DecideRelayInv (L.stateBefore isObj ord Δ f e T) := by
  induction T with
  | zero =>
    intro p v hdec
    rw [LiveRun.stateBefore_zero, LiveRun.initState_proc] at hdec
    rw [(hval.init_clean p).2.2.1] at hdec; cases hdec
  | succ k ih =>
    have hlist : ∀ (acts : List (ObjectAction P V)) (s : LiveState P V),
        DecideRelayInv s → DecideRelayInv (liveStepList isObj ord Δ f e k s acts) := by
      intro acts; induction acts with
      | nil => intro _ h; exact h
      | cons a rest iha =>
        intro s h; exact iha _ (liveStep_decideRelayInv isObj ord Δ f e k h)
    exact hlist (L.events k) (L.stateBefore isObj ord Δ f e k) ih

/-- If any correct process `p` has decided by time `t₀`, then every correct process `q` eventually
has `decided.isSome = true`. -/
theorem liveRun_decide_relay {P V : Type*} [Fintype P] [DecidableEq P] [LinearOrder V]
    {isObj : Bool} {ord : P ≃ Fin (Fintype.card P)} {Δ f e : ℕ} {L : LiveRun P V}
    (hval : L.Valid isObj ord Δ f e)
    {p q : P} (hp : p ∈ L.Correct isObj ord Δ f e) (hq : q ∈ L.Correct isObj ord Δ f e)
    {t₀ : ℕ} {v : V} (hdec : ((L.stateBefore isObj ord Δ f e t₀).proc p).decided = some v) :
    ∃ t w, ((L.stateBefore isObj ord Δ f e t).proc q).decided = some w := by
  by_cases hqp : q = p
  · subst hqp; exact ⟨t₀, v, hdec⟩
  · obtain ⟨pkt, hm, hsrc, hdst, hbody⟩ := liveRun_decideRelayInv hval t₀ p v hdec q hqp
    obtain ⟨id, hid, hget0⟩ := List.getElem_of_mem hm
    have hget : (L.stateBefore isObj ord Δ f e t₀).sent[id]? = some pkt := by
      rw [List.getElem?_eq_getElem hid, hget0]
    obtain ⟨gst, hps⟩ := hval.partial_sync
    let tArr := max t₀ (max pkt.sendTime gst + Δ)
    have hget_arr : (L.stateAfter isObj ord Δ f e tArr).sent[id]? = some pkt :=
      getElem?_of_prefix (liveRun_stateBefore_sent_prefix isObj ord Δ f e L (by omega)) hget
    have hdel : id ∈ (L.stateBefore isObj ord Δ f e (tArr + 1)).delivered :=
      hps tArr id pkt hget_arr (hsrc ▸ hp) (hdst ▸ hq) (by omega)
    obtain ⟨td, htd_lt, dxs, dys, hd_split, _⟩ := liveRun_delivered_witness hdel
    let sD := liveStepList isObj ord Δ f e td (L.stateBefore isObj ord Δ f e td) dxs
    have hen_d : LiveActionEnabled isObj sD (.deliver id) := by
      have hle := hval.enabled td
      rw [hd_split, liveListEnabled_append] at hle
      exact hle.2.1
    obtain ⟨pktD, hgetD, _, _⟩ := hen_d
    have hpktD : pktD = pkt := by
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
    have hdec_d :
        ∃ w, ((liveStep isObj ord Δ f e td sD (.deliver id)).proc q).decided = some w := by
      rw [liveStep_deliver_some _ _ _ _ _ _ hgetD, liveApplyOut_proc]
      simp only [hdst, ite_true, hbody, fastOnRecv_decide]
      cases hd0 : (sD.proc q).decided with
      | none => exact ⟨v, by simp⟩
      | some w0 => exact ⟨w0, by simp [hd0]⟩
    obtain ⟨w, hw⟩ := hdec_d
    have hw_td1 : ((L.stateBefore isObj ord Δ f e (td + 1)).proc q).decided = some w := by
      change ((liveStepList isObj ord Δ f e td (L.stateBefore isObj ord Δ f e td)
        (L.events td)).proc q).decided = some w
      rw [hd_split, liveStepList_append, liveStepList_cons]
      exact (liveStepList_local_mono isObj ord Δ f e td _ dys q).2.2.1 w hw
    exact ⟨td + 1, w, hw_td1⟩

/-! ### Part 2: Ballot-Bound Invariant (`AllBalBounded`) & Phase-2 Bookkeeping -/

/-- Maximum ballot appearing in any `.oneA b` packet in `s.sent` (or `0` if none). -/
@[expose] def maxOneA {P V : Type*} (s : LiveState P V) : ℕ :=
  s.sent.foldl (fun acc pkt => match pkt.pkt.body with | .oneA b => max acc b | _ => acc) 0

theorem foldl_max_mono {α : Type*} (f : α → ℕ) (l : List α) {a b : ℕ} (h : a ≤ b) :
    l.foldl (fun acc x => max acc (f x)) a ≤ l.foldl (fun acc x => max acc (f x)) b := by
  induction l generalizing a b with
  | nil => exact h
  | cons x rest ih => exact ih (max_le_max h le_rfl)

theorem foldl_max_ge_init {α : Type*} (f : α → ℕ) (l : List α) (a : ℕ) :
    a ≤ l.foldl (fun acc x => max acc (f x)) a := by
  induction l generalizing a with
  | nil => exact le_rfl
  | cons x rest ih => exact (le_max_left a (f x)).trans (ih _)

theorem foldl_max_ge_mem {α : Type*} (f : α → ℕ) (l : List α) (a : ℕ) {x : α}
    (hx : x ∈ l) :
    f x ≤ l.foldl (fun acc y => max acc (f y)) a := by
  induction l generalizing a with
  | nil => cases hx
  | cons y rest ih =>
    rcases List.mem_cons.mp hx with rfl | hmem
    · exact (le_max_right a (f x)).trans (foldl_max_ge_init f rest _)
    · exact ih _ hmem

theorem foldl_max_le {α : Type*} (f : α → ℕ) (l : List α) (a B : ℕ)
    (ha : a ≤ B) (hl : ∀ x ∈ l, f x ≤ B) :
    l.foldl (fun acc y => max acc (f y)) a ≤ B := by
  induction l generalizing a with
  | nil => exact ha
  | cons y rest ih =>
    exact ih (max a (f y)) (max_le ha (hl y List.mem_cons_self))
      (fun x hx => hl x (List.mem_cons_of_mem y hx))

theorem maxOneA_eq_foldl {P V : Type*} (s : LiveState P V) :
    maxOneA s = s.sent.foldl (fun acc pkt => max acc (match pkt.pkt.body with
      | .oneA b => b | _ => 0)) 0 := by
  unfold maxOneA
  congr 1; funext acc pkt
  cases pkt.pkt.body <;> simp

theorem le_maxOneA_of_mem {P V : Type*} {s : LiveState P V}
    {pkt : TimedPacket P (FastMsg P V)} (hm : pkt ∈ s.sent) {b : ℕ}
    (hb : pkt.pkt.body = .oneA b) :
    b ≤ maxOneA s := by
  rw [maxOneA_eq_foldl]
  have h := foldl_max_ge_mem (fun p : TimedPacket P (FastMsg P V) =>
    match p.pkt.body with | .oneA b' => b' | _ => 0) s.sent 0 hm
  change (match pkt.pkt.body with | .oneA b' => b' | _ => 0) ≤ _ at h
  rw [hb] at h
  exact h

theorem maxOneA_le_of_prefix {P V : Type*} {s₁ s₂ : LiveState P V}
    (hp : s₁.sent <+: s₂.sent) :
    maxOneA s₁ ≤ maxOneA s₂ := by
  obtain ⟨rest, hrest⟩ := hp
  rw [maxOneA_eq_foldl, maxOneA_eq_foldl, ← hrest, List.foldl_append]
  exact foldl_max_ge_init _ rest _

theorem maxOneA_le_iff {P V : Type*} {s : LiveState P V} {B : ℕ} :
    maxOneA s ≤ B ↔ ∀ pkt ∈ s.sent, ∀ b, pkt.pkt.body = .oneA b → b ≤ B := by
  constructor
  · intro h pkt hm b hb; exact (le_maxOneA_of_mem hm hb).trans h
  · intro h
    rw [maxOneA_eq_foldl]
    apply foldl_max_le _ s.sent 0 B (Nat.zero_le B)
    intro pkt hm
    cases hbd : pkt.pkt.body with
    | oneA b => exact h pkt hm b hbd
    | propose _ | twoB _ _ | decide _ | oneB _ _ _ _ _ | twoA _ _ | heartbeat _ | wakeup _ =>
      exact Nat.zero_le B

/-- Global ballot upper-bound invariant: every `1A`, `1B`, `2A`, local `bal`, recorded `oneBs`
entry, and `sent2A` flag in `s` has ballot `≤ B`. -/
@[expose] def AllBalBounded {P V : Type*} (s : LiveState P V) (B : ℕ) : Prop :=
  (∀ pkt ∈ s.sent, ∀ b, pkt.pkt.body = .oneA b → b ≤ B) ∧
  (∀ pkt ∈ s.sent, ∀ b vb vl pr dc, pkt.pkt.body = .oneB b vb vl pr dc → b ≤ B) ∧
  (∀ pkt ∈ s.sent, ∀ b v, pkt.pkt.body = .twoA b v → b ≤ B) ∧
  (∀ q, (s.proc q).bal ≤ B) ∧
  (∀ q b r, ((s.proc q).oneBs b r).isSome = true → b ≤ B) ∧
  (∀ q b, (s.proc q).sent2A b = true → b ≤ B)

theorem AllBalBounded.mono {P V : Type*} {s : LiveState P V} {B₁ B₂ : ℕ}
    (h : AllBalBounded s B₁) (hle : B₁ ≤ B₂) : AllBalBounded s B₂ :=
  ⟨fun p hm b hb => (h.1 p hm b hb).trans hle,
   fun p hm b vb vl pr dc hb => (h.2.1 p hm b vb vl pr dc hb).trans hle,
   fun p hm b v hb => (h.2.2.1 p hm b v hb).trans hle,
   fun q => (h.2.2.2.1 q).trans hle,
   fun q b r hr => (h.2.2.2.2.1 q b r hr).trans hle,
   fun q b hb => (h.2.2.2.2.2 q b hb).trans hle⟩

theorem liveStep_allBalBounded {P V : Type*} [Fintype P] [DecidableEq P] [LinearOrder V]
    (isObj : Bool) (ord : P ≃ Fin (Fintype.card P)) (Δ f e t : ℕ)
    {s : LiveState P V} {a : ObjectAction P V} {B : ℕ}
    (hinv : AllBalBounded s B)
    (h1a : ∀ pkt ∈ (liveStep isObj ord Δ f e t s a).sent,
      ∀ b, pkt.pkt.body = .oneA b → b ≤ B) :
    AllBalBounded (liveStep isObj ord Δ f e t s a) B := by
  refine ⟨h1a, ?_, ?_, ?_, ?_, ?_⟩
  · -- `1B` packets
    intro pkt hm b vb vl pr dc hbd
    cases a with
    | crash _ => exact hinv.2.1 pkt hm b vb vl pr dc hbd
    | tick p =>
      rcases List.mem_append.mp hm with ho | hn
      · exact hinv.2.1 pkt ho b vb vl pr dc hbd
      · obtain ⟨_, _, hpair⟩ := mem_mkTimedPackets_iff.mp hn
        exact False.elim ((fastOnTick_no_1b_2a isObj ord Δ e p t (s.proc p) hpair).1
          b vb vl pr dc hbd)
    | propose p w =>
      rcases List.mem_append.mp hm with ho | hn
      · exact hinv.2.1 pkt ho b vb vl pr dc hbd
      · obtain ⟨_, _, hpair⟩ := mem_mkTimedPackets_iff.mp hn
        exact False.elim ((fastOnPropose_no_1b_2a ord e p t w (s.proc p) hpair).1
          b vb vl pr dc hbd)
    | deliver id =>
      cases hget : s.sent[id]? with
      | none =>
        rw [liveStep_deliver_none _ _ _ _ _ _ hget] at hm
        exact hinv.2.1 pkt hm b vb vl pr dc hbd
      | some pkt0 =>
        rw [liveStep_deliver_some _ _ _ _ _ _ hget, liveApplyOut_sent] at hm
        rcases List.mem_append.mp hm with ho | hn
        · exact hinv.2.1 pkt ho b vb vl pr dc hbd
        · obtain ⟨_, _, hpair⟩ := mem_mkTimedPackets_iff.mp hn
          cases hbd0 : pkt0.pkt.body with
          | heartbeat _ => rw [hbd0, fastOnRecv_heartbeat] at hpair; cases hpair
          | wakeup _ => rw [hbd0, fastOnRecv_wakeup] at hpair; cases hpair
          | propose _ | twoA _ _ =>
            rw [hbd0] at hpair
            first
            | (rw [fastOnRecv_propose] at hpair; dsimp only [] at hpair)
            | rw [fastOnRecv_twoA] at hpair
            split_ifs at hpair <;> first | cases hpair |
              (simp only [List.mem_singleton, Prod.mk.injEq] at hpair; rw [hbd] at hpair;
               cases hpair.2)
          | oneA b0 =>
            rw [hbd0, fastOnRecv_oneA] at hpair
            split_ifs at hpair
            · simp only [List.mem_singleton, Prod.mk.injEq] at hpair
              rw [hbd] at hpair; injection hpair.2 with hb_eq; subst hb_eq
              exact hinv.1 pkt0 (List.mem_of_getElem? hget) b hbd0
            · cases hpair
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
  · -- `2A` packets
    intro pkt hm b v hbd
    cases a with
    | crash _ => exact hinv.2.2.1 pkt hm b v hbd
    | tick p =>
      rcases List.mem_append.mp hm with ho | hn
      · exact hinv.2.2.1 pkt ho b v hbd
      · obtain ⟨_, _, hpair⟩ := mem_mkTimedPackets_iff.mp hn
        exact False.elim ((fastOnTick_no_1b_2a isObj ord Δ e p t (s.proc p) hpair).2 b v hbd)
    | propose p w =>
      rcases List.mem_append.mp hm with ho | hn
      · exact hinv.2.2.1 pkt ho b v hbd
      · obtain ⟨_, _, hpair⟩ := mem_mkTimedPackets_iff.mp hn
        exact False.elim ((fastOnPropose_no_1b_2a ord e p t w (s.proc p) hpair).2 b v hbd)
    | deliver id =>
      cases hget : s.sent[id]? with
      | none =>
        rw [liveStep_deliver_none _ _ _ _ _ _ hget] at hm
        exact hinv.2.2.1 pkt hm b v hbd
      | some pkt0 =>
        rw [liveStep_deliver_some _ _ _ _ _ _ hget, liveApplyOut_sent] at hm
        rcases List.mem_append.mp hm with ho | hn
        · exact hinv.2.2.1 pkt ho b v hbd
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
          | oneB b0 vb0 vl0 pr0 dc0 =>
            rw [hbd0, fastOnRecv_oneB] at hpair; dsimp only [] at hpair
            split_ifs at hpair <;> first | cases hpair |
              (split at hpair
               · have h0 : pkt.pkt.body = _ := (mem_broadcastAll_iff ord _ _).mp hpair
                 rw [hbd] at h0; injection h0 with hb_eq; subst hb_eq
                 exact hinv.2.1 pkt0 (List.mem_of_getElem? hget) b vb0 vl0 pr0 dc0 hbd0
               · cases hpair)
  · -- `bal`
    intro q
    cases a with
    | crash _ => exact hinv.2.2.2.1 q
    | tick p =>
      by_cases hqp : q = p
      · subst hqp
        have heq := (fastOnTick_fields_unchanged isObj ord Δ e q t (s.proc q)).2.1
        simpa [liveStep_tick, heq] using hinv.2.2.2.1 q
      · simpa [liveStep_tick, hqp] using hinv.2.2.2.1 q
    | propose p w =>
      by_cases hqp : q = p
      · subst hqp
        have heq := (fastOnPropose_fields_unchanged ord e q t w (s.proc q)).2.1
        simpa [liveStep_propose, heq] using hinv.2.2.2.1 q
      · simpa [liveStep_propose, hqp] using hinv.2.2.2.1 q
    | deliver id =>
      cases hget : s.sent[id]? with
      | none => rw [liveStep_deliver_none _ _ _ _ _ _ hget]; exact hinv.2.2.2.1 q
      | some pkt0 =>
        rw [liveStep_deliver_some _ _ _ _ _ _ hget, liveApplyOut_proc]
        by_cases hqd : q = pkt0.pkt.dest
        · subst hqd; simp only [ite_true]
          cases hbd0 : pkt0.pkt.body with
          | propose _ | twoB _ _ | decide _ =>
            first
            | (rw [fastOnRecv_propose]; dsimp only [])
            | (rw [fastOnRecv_twoB]; dsimp only [])
            | rw [fastOnRecv_decide]
            split_ifs <;> exact hinv.2.2.2.1 pkt0.pkt.dest
          | heartbeat _ | wakeup _ => exact hinv.2.2.2.1 pkt0.pkt.dest
          | oneB _ _ _ _ _ =>
            rw [fastOnRecv_oneB]; dsimp only []
            split_ifs <;> first | exact hinv.2.2.2.1 pkt0.pkt.dest |
              (split <;> exact hinv.2.2.2.1 pkt0.pkt.dest)
          | oneA b0 =>
            rw [fastOnRecv_oneA]; split_ifs
            · exact hinv.1 pkt0 (List.mem_of_getElem? hget) b0 hbd0
            · exact hinv.2.2.2.1 pkt0.pkt.dest
          | twoA b0 v0 =>
            rw [fastOnRecv_twoA]; split_ifs
            · exact hinv.2.2.1 pkt0 (List.mem_of_getElem? hget) b0 v0 hbd0
            · exact hinv.2.2.2.1 pkt0.pkt.dest
        · simp only [hqd, ite_false]; exact hinv.2.2.2.1 q
  · -- `oneBs`
    intro q b r hr
    cases a with
    | crash _ => exact hinv.2.2.2.2.1 q b r hr
    | tick p =>
      by_cases hqp : q = p
      · subst hqp
        have heq := (fastOnTick_fields_unchanged isObj ord Δ e q t (s.proc q)).1
        exact hinv.2.2.2.2.1 q b r (by simpa [liveStep_tick, heq] using hr)
      · exact hinv.2.2.2.2.1 q b r (by simpa [liveStep_tick, hqp] using hr)
    | propose p w =>
      by_cases hqp : q = p
      · subst hqp
        have heq := (fastOnPropose_fields_unchanged ord e q t w (s.proc q)).1
        exact hinv.2.2.2.2.1 q b r (by simpa [liveStep_propose, heq] using hr)
      · exact hinv.2.2.2.2.1 q b r (by simpa [liveStep_propose, hqp] using hr)
    | deliver id =>
      cases hget : s.sent[id]? with
      | none =>
        rw [liveStep_deliver_none _ _ _ _ _ _ hget] at hr
        exact hinv.2.2.2.2.1 q b r hr
      | some pkt0 =>
        rw [liveStep_deliver_some _ _ _ _ _ _ hget, liveApplyOut_proc] at hr
        by_cases hqd : q = pkt0.pkt.dest
        · subst hqd; simp only [ite_true] at hr
          cases hbd0 : pkt0.pkt.body with
          | propose _ | oneA _ | twoA _ _ | twoB _ _ | decide _ =>
            rw [hbd0] at hr
            first
            | (rw [fastOnRecv_propose] at hr; dsimp only [] at hr)
            | rw [fastOnRecv_oneA] at hr
            | rw [fastOnRecv_twoA] at hr
            | (rw [fastOnRecv_twoB] at hr; dsimp only [] at hr)
            | rw [fastOnRecv_decide] at hr
            split_ifs at hr <;> exact hinv.2.2.2.2.1 pkt0.pkt.dest b r hr
          | heartbeat _ | wakeup _ =>
            rw [hbd0] at hr; exact hinv.2.2.2.2.1 pkt0.pkt.dest b r hr
          | oneB b0 vb0 vl0 pr0 dc0 =>
            rw [hbd0] at hr
            have hmem0 := List.mem_of_getElem? hget
            let oneBs' : ℕ → P → Option (OneBEntry P V) :=
              if ((s.proc pkt0.pkt.dest).oneBs b0 pkt0.pkt.src).isNone = true then
                fun b' r' =>
                  if b' = b0 ∧ r' = pkt0.pkt.src then some ⟨vb0, vl0, pr0, dc0⟩
                  else (s.proc pkt0.pkt.dest).oneBs b' r'
              else (s.proc pkt0.pkt.dest).oneBs
            have hsame : (fastOnRecv isObj ord f e pkt0.pkt.dest t pkt0.pkt.src
                (.oneB b0 vb0 vl0 pr0 dc0) (s.proc pkt0.pkt.dest)).nextState.oneBs = oneBs' := by
              rw [fastOnRecv_oneB]; dsimp only [oneBs']
              split_ifs <;> first | rfl | (split <;> rfl)
            rw [hsame] at hr
            dsimp only [oneBs'] at hr
            by_cases hnone : ((s.proc pkt0.pkt.dest).oneBs b0 pkt0.pkt.src).isNone = true
            · simp only [hnone, ↓reduceIte] at hr
              by_cases heq : b = b0 ∧ r = pkt0.pkt.src
              · exact heq.1 ▸ hinv.2.1 pkt0 hmem0 b0 vb0 vl0 pr0 dc0 hbd0
              · simp only [heq, ↓reduceIte] at hr
                exact hinv.2.2.2.2.1 pkt0.pkt.dest b r hr
            · simp only [hnone] at hr
              exact hinv.2.2.2.2.1 pkt0.pkt.dest b r hr
        · simp only [hqd, ite_false] at hr; exact hinv.2.2.2.2.1 q b r hr
  · -- `sent2A`
    intro q b hb
    cases a with
    | crash _ => exact hinv.2.2.2.2.2 q b hb
    | tick p =>
      by_cases hqp : q = p
      · subst hqp
        have heq := (fastOnTick_fields_unchanged isObj ord Δ e q t (s.proc q)).2.2.1
        exact hinv.2.2.2.2.2 q b (by simpa [liveStep_tick, heq] using hb)
      · exact hinv.2.2.2.2.2 q b (by simpa [liveStep_tick, hqp] using hb)
    | propose p w =>
      by_cases hqp : q = p
      · subst hqp
        have heq := (fastOnPropose_fields_unchanged ord e q t w (s.proc q)).2.2.1
        exact hinv.2.2.2.2.2 q b (by simpa [liveStep_propose, heq] using hb)
      · exact hinv.2.2.2.2.2 q b (by simpa [liveStep_propose, hqp] using hb)
    | deliver id =>
      cases hget : s.sent[id]? with
      | none =>
        rw [liveStep_deliver_none _ _ _ _ _ _ hget] at hb
        exact hinv.2.2.2.2.2 q b hb
      | some pkt0 =>
        rw [liveStep_deliver_some _ _ _ _ _ _ hget, liveApplyOut_proc] at hb
        by_cases hqd : q = pkt0.pkt.dest
        · subst hqd; simp only [ite_true] at hb
          cases hbd0 : pkt0.pkt.body with
          | propose _ | oneA _ | twoA _ _ | twoB _ _ | decide _ =>
            rw [hbd0] at hb
            first
            | (rw [fastOnRecv_propose] at hb; dsimp only [] at hb)
            | rw [fastOnRecv_oneA] at hb
            | rw [fastOnRecv_twoA] at hb
            | (rw [fastOnRecv_twoB] at hb; dsimp only [] at hb)
            | rw [fastOnRecv_decide] at hb
            split_ifs at hb <;> exact hinv.2.2.2.2.2 pkt0.pkt.dest b hb
          | heartbeat _ | wakeup _ =>
            rw [hbd0] at hb; exact hinv.2.2.2.2.2 pkt0.pkt.dest b hb
          | oneB b0 vb0 vl0 pr0 dc0 =>
            rw [hbd0, fastOnRecv_oneB] at hb; dsimp only [] at hb
            have hmem0 := List.mem_of_getElem? hget
            split_ifs at hb <;> first | exact hinv.2.2.2.2.2 pkt0.pkt.dest b hb |
              (split at hb
               · by_cases hbb : b = b0
                 · exact hbb ▸ hinv.2.1 pkt0 hmem0 b0 vb0 vl0 pr0 dc0 hbd0
                 · simp only [hbb, ite_false] at hb; exact hinv.2.2.2.2.2 pkt0.pkt.dest b hb
               · exact hinv.2.2.2.2.2 pkt0.pkt.dest b hb)
        · simp only [hqd, ite_false] at hb; exact hinv.2.2.2.2.2 q b hb

theorem liveStepList_allBalBounded_maxOneA {P V : Type*} [Fintype P] [DecidableEq P]
    [LinearOrder V] (isObj : Bool) (ord : P ≃ Fin (Fintype.card P)) (Δ f e t : ℕ)
    (s : LiveState P V) (acts : List (ObjectAction P V))
    (hinv : AllBalBounded s (maxOneA s)) :
    AllBalBounded (liveStepList isObj ord Δ f e t s acts)
      (maxOneA (liveStepList isObj ord Δ f e t s acts)) := by
  induction acts generalizing s with
  | nil => exact hinv
  | cons a rest ih =>
    apply ih
    have hle := maxOneA_le_of_prefix (liveStep_sent_prefix isObj ord Δ f e t s a)
    exact liveStep_allBalBounded isObj ord Δ f e t (hinv.mono hle)
      (fun pkt hm b hb => le_maxOneA_of_mem hm hb)

theorem liveRun_allBalBounded_maxOneA {P V : Type*} [Fintype P] [DecidableEq P] [LinearOrder V]
    {isObj : Bool} {ord : P ≃ Fin (Fintype.card P)} {Δ f e : ℕ} {L : LiveRun P V}
    (hval : L.Valid isObj ord Δ f e) (T : ℕ) :
    AllBalBounded (L.stateBefore isObj ord Δ f e T)
      (maxOneA (L.stateBefore isObj ord Δ f e T)) := by
  induction T with
  | zero =>
    refine ⟨fun _ h => (by cases h), fun _ h => (by cases h), fun _ h => (by cases h),
      fun q => ?_, fun q b r hr => ?_, fun q b hb => ?_⟩
    · rw [LiveRun.stateBefore_zero, LiveRun.initState_proc]
      rw [(hval.init_clean q).1]; exact Nat.zero_le _
    · rw [LiveRun.stateBefore_zero, LiveRun.initState_proc] at hr
      rw [(hval.init_clean q).2.2.2.2.1 b r] at hr; cases hr
    · rw [LiveRun.stateBefore_zero, LiveRun.initState_proc] at hb
      rw [(hval.init_clean q).2.2.2.2.2.1 b] at hb; cases hb
  | succ k ih => exact liveStepList_allBalBounded_maxOneA isObj ord Δ f e k _ _ ih

/-- Phase-2 bookkeeping invariant: `sent2A b = true` implies `p` broadcast `.twoA b v` to all
processes, and every `.twoA b v` packet was sent by ballot `b`'s owner with `sent2A b = true`. -/
@[expose] def Sent2AInv {P V : Type*} [Fintype P] (ord : P ≃ Fin (Fintype.card P))
    (s : LiveState P V) : Prop :=
  (∀ p b, (s.proc p).sent2A b = true →
    ∃ v, ∀ q, ∃ pkt ∈ s.sent,
      pkt.pkt.src = p ∧ pkt.pkt.dest = q ∧ pkt.pkt.body = .twoA b v) ∧
  (∀ pkt ∈ s.sent, ∀ b v, pkt.pkt.body = .twoA b v →
    (s.proc pkt.pkt.src).sent2A b = true ∧ b % Fintype.card P = (ord pkt.pkt.src).1)

theorem liveStep_sent2AInv {P V : Type*} [Fintype P] [DecidableEq P] [LinearOrder V]
    (isObj : Bool) (ord : P ≃ Fin (Fintype.card P)) (Δ f e t : ℕ)
    {s : LiveState P V} {a : ObjectAction P V}
    (hinv : Sent2AInv ord s) :
    Sent2AInv ord (liveStep isObj ord Δ f e t s a) := by
  have hpref := liveStep_sent_prefix isObj ord Δ f e t s a
  have hmono_s2a : ∀ p b, (s.proc p).sent2A b = true →
      ((liveStep isObj ord Δ f e t s a).proc p).sent2A b = true :=
    fun p b hb => (liveStep_local_mono isObj ord Δ f e t s a p).2.2.2.2.2.2.2 b hb
  constructor
  · intro p b hb
    have hlift : (s.proc p).sent2A b = true →
        ∃ v, ∀ q, ∃ pkt ∈ (liveStep isObj ord Δ f e t s a).sent,
          pkt.pkt.src = p ∧ pkt.pkt.dest = q ∧ pkt.pkt.body = .twoA b v := by
      intro h0
      obtain ⟨v, hv⟩ := hinv.1 p b h0
      refine ⟨v, fun q => ?_⟩
      obtain ⟨pkt, hm, a1, a2, a3⟩ := hv q
      exact ⟨pkt, hpref.subset hm, a1, a2, a3⟩
    cases a with
    | crash _ => exact hlift hb
    | tick r =>
      by_cases hpr : p = r
      · subst hpr
        have heq := (fastOnTick_fields_unchanged isObj ord Δ e p t (s.proc p)).2.2.1
        exact hlift (by simpa [liveStep_tick, heq] using hb)
      · exact hlift (by simpa [liveStep_tick, hpr] using hb)
    | propose r w =>
      by_cases hpr : p = r
      · subst hpr
        have heq := (fastOnPropose_fields_unchanged ord e p t w (s.proc p)).2.2.1
        exact hlift (by simpa [liveStep_propose, heq] using hb)
      · exact hlift (by simpa [liveStep_propose, hpr] using hb)
    | deliver id =>
      cases hget : s.sent[id]? with
      | none => exact hlift (by simpa [liveStep_deliver_none _ _ _ _ _ _ hget] using hb)
      | some pkt0 =>
        rw [liveStep_deliver_some _ _ _ _ _ _ hget] at hb ⊢
        have hliftS : ∀ (xs : List (TimedPacket P (FastMsg P V))),
            (s.proc p).sent2A b = true →
            ∃ v, ∀ q, ∃ pkt ∈ s.sent ++ xs,
              pkt.pkt.src = p ∧ pkt.pkt.dest = q ∧ pkt.pkt.body = .twoA b v := by
          intro xs h0
          obtain ⟨v, hv⟩ := hinv.1 p b h0
          refine ⟨v, fun q => ?_⟩
          obtain ⟨pkt, hm, a1, a2, a3⟩ := hv q
          exact ⟨pkt, List.mem_append_left _ hm, a1, a2, a3⟩
        by_cases hpd : p = pkt0.pkt.dest
        · subst hpd
          rw [liveApplyOut_proc] at hb; rw [liveApplyOut_sent]; simp only [ite_true] at hb
          cases hbd : pkt0.pkt.body with
          | propose _ | oneA _ | twoA _ _ | twoB _ _ | decide _ =>
            rw [hbd] at hb
            first
            | (rw [fastOnRecv_propose] at hb; dsimp only [] at hb)
            | rw [fastOnRecv_oneA] at hb
            | rw [fastOnRecv_twoA] at hb
            | (rw [fastOnRecv_twoB] at hb; dsimp only [] at hb)
            | rw [fastOnRecv_decide] at hb
            split_ifs at hb <;> exact hliftS _ hb
          | heartbeat _ | wakeup _ => rw [hbd] at hb; exact hliftS _ hb
          | oneB b0 vb0 vl0 pr0 dc0 =>
            rw [hbd] at hb
            let oneBs' : ℕ → P → Option (OneBEntry P V) :=
              if ((s.proc pkt0.pkt.dest).oneBs b0 pkt0.pkt.src).isNone = true then
                fun b' q => if b' = b0 ∧ q = pkt0.pkt.src then some ⟨vb0, vl0, pr0, dc0⟩
                  else (s.proc pkt0.pkt.dest).oneBs b' q
              else (s.proc pkt0.pkt.dest).oneBs
            let st1 : FastLocalState P V := { s.proc pkt0.pkt.dest with oneBs := oneBs' }
            by_cases hcond : 0 < b0 ∧ b0 % Fintype.card P = (ord pkt0.pkt.dest).1 ∧
                (!(s.proc pkt0.pkt.dest).sent2A b0) = true ∧
                (oneBQuorum st1 b0).card = Fintype.card P - f
            · cases hch : chooseProposal isObj f e (oneBQuorum st1 b0) (oneBs' b0)
                  (s.proc pkt0.pkt.dest).initial (s.proc pkt0.pkt.dest).knownVal with
              | none =>
                have hsame : (fastOnRecv isObj ord f e pkt0.pkt.dest t pkt0.pkt.src
                    (.oneB b0 vb0 vl0 pr0 dc0) (s.proc pkt0.pkt.dest)).nextState.sent2A =
                    (s.proc pkt0.pkt.dest).sent2A := by
                  change (if 0 < b0 ∧ b0 % Fintype.card P = (ord pkt0.pkt.dest).1 ∧
                      (!(s.proc pkt0.pkt.dest).sent2A b0) = true ∧
                      (oneBQuorum st1 b0).card = Fintype.card P - f then
                    match chooseProposal isObj f e (oneBQuorum st1 b0) (oneBs' b0)
                        (s.proc pkt0.pkt.dest).initial (s.proc pkt0.pkt.dest).knownVal with
                    | some v =>
                      ({ nextState := { st1 with sent2A := fun b' =>
                          if b' = b0 then true else (s.proc pkt0.pkt.dest).sent2A b' }
                         outgoing := broadcastAll ord (.twoA b0 v), decideVal := none } :
                        StepOut P (FastLocalState P V) (FastMsg P V) V)
                    | none => { nextState := st1, outgoing := [], decideVal := none }
                  else { nextState := st1, outgoing := [], decideVal := none }).nextState.sent2A = _
                  rw [ite_true_of hcond, hch]
                rw [hsame] at hb; exact hliftS _ hb
              | some v =>
                have hout : (fastOnRecv isObj ord f e pkt0.pkt.dest t pkt0.pkt.src
                    (.oneB b0 vb0 vl0 pr0 dc0) (s.proc pkt0.pkt.dest)) =
                    { nextState := { st1 with sent2A := fun b' =>
                        if b' = b0 then true else (s.proc pkt0.pkt.dest).sent2A b' }
                      outgoing := broadcastAll ord (.twoA b0 v), decideVal := none } := by
                  change (if 0 < b0 ∧ b0 % Fintype.card P = (ord pkt0.pkt.dest).1 ∧
                      (!(s.proc pkt0.pkt.dest).sent2A b0) = true ∧
                      (oneBQuorum st1 b0).card = Fintype.card P - f then
                    match chooseProposal isObj f e (oneBQuorum st1 b0) (oneBs' b0)
                        (s.proc pkt0.pkt.dest).initial (s.proc pkt0.pkt.dest).knownVal with
                    | some v =>
                      ({ nextState := { st1 with sent2A := fun b' =>
                          if b' = b0 then true else (s.proc pkt0.pkt.dest).sent2A b' }
                         outgoing := broadcastAll ord (.twoA b0 v), decideVal := none } :
                        StepOut P (FastLocalState P V) (FastMsg P V) V)
                    | none => { nextState := st1, outgoing := [], decideVal := none }
                  else { nextState := st1, outgoing := [], decideVal := none }) = _
                  rw [ite_true_of hcond, hch]
                rw [hout] at hb ⊢
                by_cases hbb : b = b0
                · subst hbb
                  exact ⟨v, fun q => ⟨⟨⟨pkt0.pkt.dest, q, .twoA b v⟩, t⟩,
                    List.mem_append_right _ (mem_mkTimedPackets_iff.mpr
                      ⟨rfl, rfl, (mem_broadcastAll_iff ord _ _).mpr rfl⟩),
                    rfl, rfl, rfl⟩⟩
                · simp only [hbb, ite_false] at hb; exact hliftS _ hb
            · have hsame : (fastOnRecv isObj ord f e pkt0.pkt.dest t pkt0.pkt.src
                  (.oneB b0 vb0 vl0 pr0 dc0) (s.proc pkt0.pkt.dest)).nextState.sent2A =
                  (s.proc pkt0.pkt.dest).sent2A := by
                change (if 0 < b0 ∧ b0 % Fintype.card P = (ord pkt0.pkt.dest).1 ∧
                    (!(s.proc pkt0.pkt.dest).sent2A b0) = true ∧
                    (oneBQuorum st1 b0).card = Fintype.card P - f then
                  match chooseProposal isObj f e (oneBQuorum st1 b0) (oneBs' b0)
                      (s.proc pkt0.pkt.dest).initial (s.proc pkt0.pkt.dest).knownVal with
                  | some v =>
                    ({ nextState := { st1 with sent2A := fun b' =>
                        if b' = b0 then true else (s.proc pkt0.pkt.dest).sent2A b' }
                       outgoing := broadcastAll ord (.twoA b0 v), decideVal := none } :
                      StepOut P (FastLocalState P V) (FastMsg P V) V)
                  | none => { nextState := st1, outgoing := [], decideVal := none }
                else { nextState := st1, outgoing := [], decideVal := none }).nextState.sent2A = _
                rw [ite_false_of hcond]
              rw [hsame] at hb; exact hliftS _ hb
        · exact hliftS _ (by simpa [hpd] using hb)
  · intro pkt hm b v hbd
    cases a with
    | crash _ => exact hinv.2 pkt hm b v hbd
    | tick r =>
      rcases List.mem_append.mp hm with ho | hn
      · have h0 := hinv.2 pkt ho b v hbd
        exact ⟨hmono_s2a _ _ h0.1, h0.2⟩
      · obtain ⟨_, _, hpair⟩ := mem_mkTimedPackets_iff.mp hn
        exact False.elim ((fastOnTick_no_1b_2a isObj ord Δ e r t (s.proc r) hpair).2 b v hbd)
    | propose r w =>
      rcases List.mem_append.mp hm with ho | hn
      · have h0 := hinv.2 pkt ho b v hbd
        exact ⟨hmono_s2a _ _ h0.1, h0.2⟩
      · obtain ⟨_, _, hpair⟩ := mem_mkTimedPackets_iff.mp hn
        exact False.elim ((fastOnPropose_no_1b_2a ord e r t w (s.proc r) hpair).2 b v hbd)
    | deliver id =>
      cases hget : s.sent[id]? with
      | none =>
        rw [liveStep_deliver_none _ _ _ _ _ _ hget] at hm ⊢
        exact hinv.2 pkt hm b v hbd
      | some pkt0 =>
        rw [liveStep_deliver_some _ _ _ _ _ _ hget] at hm ⊢
        rcases List.mem_append.mp hm with ho | hn
        · have h0 := hinv.2 pkt ho b v hbd
          have h1 := hmono_s2a pkt.pkt.src b h0.1
          rw [liveStep_deliver_some _ _ _ _ _ _ hget] at h1
          exact ⟨h1, h0.2⟩
        · obtain ⟨hsrc, _, hpair⟩ := mem_mkTimedPackets_iff.mp hn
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
          | oneB b0 vb0 vl0 pr0 dc0 =>
            rw [hbd0] at hpair
            let oneBs' : ℕ → P → Option (OneBEntry P V) :=
              if ((s.proc pkt0.pkt.dest).oneBs b0 pkt0.pkt.src).isNone = true then
                fun b' q => if b' = b0 ∧ q = pkt0.pkt.src then some ⟨vb0, vl0, pr0, dc0⟩
                  else (s.proc pkt0.pkt.dest).oneBs b' q
              else (s.proc pkt0.pkt.dest).oneBs
            let st1 : FastLocalState P V := { s.proc pkt0.pkt.dest with oneBs := oneBs' }
            by_cases hcond : 0 < b0 ∧ b0 % Fintype.card P = (ord pkt0.pkt.dest).1 ∧
                (!(s.proc pkt0.pkt.dest).sent2A b0) = true ∧
                (oneBQuorum st1 b0).card = Fintype.card P - f
            · cases hch : chooseProposal isObj f e (oneBQuorum st1 b0) (oneBs' b0)
                  (s.proc pkt0.pkt.dest).initial (s.proc pkt0.pkt.dest).knownVal with
              | none =>
                have hout : (fastOnRecv isObj ord f e pkt0.pkt.dest t pkt0.pkt.src
                    (.oneB b0 vb0 vl0 pr0 dc0) (s.proc pkt0.pkt.dest)).outgoing = [] := by
                  change (if 0 < b0 ∧ b0 % Fintype.card P = (ord pkt0.pkt.dest).1 ∧
                      (!(s.proc pkt0.pkt.dest).sent2A b0) = true ∧
                      (oneBQuorum st1 b0).card = Fintype.card P - f then
                    match chooseProposal isObj f e (oneBQuorum st1 b0) (oneBs' b0)
                        (s.proc pkt0.pkt.dest).initial (s.proc pkt0.pkt.dest).knownVal with
                    | some v =>
                      ({ nextState := { st1 with sent2A := fun b' =>
                          if b' = b0 then true else (s.proc pkt0.pkt.dest).sent2A b' }
                         outgoing := broadcastAll ord (.twoA b0 v), decideVal := none } :
                        StepOut P (FastLocalState P V) (FastMsg P V) V)
                    | none => { nextState := st1, outgoing := [], decideVal := none }
                  else { nextState := st1, outgoing := [], decideVal := none }).outgoing = []
                  rw [ite_true_of hcond, hch]
                rw [hout] at hpair; cases hpair
              | some v0 =>
                have hout : (fastOnRecv isObj ord f e pkt0.pkt.dest t pkt0.pkt.src
                    (.oneB b0 vb0 vl0 pr0 dc0) (s.proc pkt0.pkt.dest)) =
                    { nextState := { st1 with sent2A := fun b' =>
                        if b' = b0 then true else (s.proc pkt0.pkt.dest).sent2A b' }
                      outgoing := broadcastAll ord (.twoA b0 v0), decideVal := none } := by
                  change (if 0 < b0 ∧ b0 % Fintype.card P = (ord pkt0.pkt.dest).1 ∧
                      (!(s.proc pkt0.pkt.dest).sent2A b0) = true ∧
                      (oneBQuorum st1 b0).card = Fintype.card P - f then
                    match chooseProposal isObj f e (oneBQuorum st1 b0) (oneBs' b0)
                        (s.proc pkt0.pkt.dest).initial (s.proc pkt0.pkt.dest).knownVal with
                    | some v =>
                      ({ nextState := { st1 with sent2A := fun b' =>
                          if b' = b0 then true else (s.proc pkt0.pkt.dest).sent2A b' }
                         outgoing := broadcastAll ord (.twoA b0 v), decideVal := none } :
                        StepOut P (FastLocalState P V) (FastMsg P V) V)
                    | none => { nextState := st1, outgoing := [], decideVal := none }
                  else { nextState := st1, outgoing := [], decideVal := none }) = _
                  rw [ite_true_of hcond, hch]
                rw [hout] at hpair ⊢
                have h0 : pkt.pkt.body = _ := (mem_broadcastAll_iff ord _ _).mp hpair
                rw [hbd] at h0; injection h0 with hb_eq _; subst hb_eq
                rw [hsrc, liveApplyOut_proc]; simp only [ite_true]
                exact ⟨trivial, hcond.2.1⟩
            · have hout : (fastOnRecv isObj ord f e pkt0.pkt.dest t pkt0.pkt.src
                  (.oneB b0 vb0 vl0 pr0 dc0) (s.proc pkt0.pkt.dest)).outgoing = [] := by
                change (if 0 < b0 ∧ b0 % Fintype.card P = (ord pkt0.pkt.dest).1 ∧
                    (!(s.proc pkt0.pkt.dest).sent2A b0) = true ∧
                    (oneBQuorum st1 b0).card = Fintype.card P - f then
                  match chooseProposal isObj f e (oneBQuorum st1 b0) (oneBs' b0)
                      (s.proc pkt0.pkt.dest).initial (s.proc pkt0.pkt.dest).knownVal with
                  | some v =>
                    ({ nextState := { st1 with sent2A := fun b' =>
                        if b' = b0 then true else (s.proc pkt0.pkt.dest).sent2A b' }
                       outgoing := broadcastAll ord (.twoA b0 v), decideVal := none } :
                      StepOut P (FastLocalState P V) (FastMsg P V) V)
                  | none => { nextState := st1, outgoing := [], decideVal := none }
                else { nextState := st1, outgoing := [], decideVal := none }).outgoing = []
                rw [ite_false_of hcond]
              rw [hout] at hpair; cases hpair

theorem liveRun_sent2AInv {P V : Type*} [Fintype P] [DecidableEq P] [LinearOrder V]
    {isObj : Bool} {ord : P ≃ Fin (Fintype.card P)} {Δ f e : ℕ} {L : LiveRun P V}
    (hval : L.Valid isObj ord Δ f e) (T : ℕ) :
    Sent2AInv ord (L.stateBefore isObj ord Δ f e T) := by
  induction T with
  | zero =>
    refine ⟨fun p b hb => ?_, fun _ h => (by cases h)⟩
    rw [LiveRun.stateBefore_zero, LiveRun.initState_proc] at hb
    rw [(hval.init_clean p).2.2.2.2.2.1 b] at hb; cases hb
  | succ k ih =>
    have hlist : ∀ (acts : List (ObjectAction P V)) (s : LiveState P V),
        Sent2AInv ord s → Sent2AInv ord (liveStepList isObj ord Δ f e k s acts) := by
      intro acts; induction acts with
      | nil => intro _ h; exact h
      | cons a rest iha => intro s h; exact iha _ (liveStep_sent2AInv isObj ord Δ f e k h)
    exact hlist (L.events k) (L.stateBefore isObj ord Δ f e k) ih

/-! ### Part 3: Threshold Crossing Lemmas (`oneBQuorum` & `twoBVoters`) -/

/-- If `oneBQuorum` at `ℓ` for ballot `b` crosses from `< n - f` to `≥ n - f` across `acts`
while `ℓ` has a fallback value and owns `b > 0`, then `sent2A b` becomes `true`. -/
theorem liveStepList_oneB_quorum_triggers_sent2A {P V : Type*} [Fintype P] [DecidableEq P]
    [LinearOrder V] (isObj : Bool) (ord : P ≃ Fin (Fintype.card P)) (Δ f e t : ℕ)
    {ℓ : P} {b : ℕ} (hb_pos : 0 < b) (hb_own : b % Fintype.card P = (ord ℓ).1)
    {s : LiveState P V} {acts : List (ObjectAction P V)}
    (hfb : (if isObj then ((s.proc ℓ).initial.or (s.proc ℓ).knownVal)
      else (s.proc ℓ).initial).isSome = true)
    (hlt : (oneBQuorum (s.proc ℓ) b).card < Fintype.card P - f)
    (hge : Fintype.card P - f ≤
      (oneBQuorum ((liveStepList isObj ord Δ f e t s acts).proc ℓ) b).card) :
    ((liveStepList isObj ord Δ f e t s acts).proc ℓ).sent2A b = true := by
  induction acts generalizing s with
  | nil => exact False.elim (Nat.not_lt.mpr hge hlt)
  | cons a rest ih =>
    let s1 := liveStep isObj ord Δ f e t s a
    have hfb1 : (if isObj then ((s1.proc ℓ).initial.or (s1.proc ℓ).knownVal)
        else (s1.proc ℓ).initial).isSome = true := by
      have hm := liveStep_local_mono isObj ord Δ f e t s a ℓ
      cases isObj with
      | false => exact hm.2.2.2.2.1 hfb
      | true =>
        simp only [ite_true] at hfb ⊢
        cases hi : (s.proc ℓ).initial with
        | some v =>
          have hi1 : (s1.proc ℓ).initial.isSome = true := hm.2.2.2.2.1 (by simp [hi])
          cases hi' : (s1.proc ℓ).initial with
          | none => simp [hi'] at hi1
          | some _ => rfl
        | none =>
          simp only [hi, Option.none_or] at hfb
          have hk1 : (s1.proc ℓ).knownVal.isSome = true := hm.2.2.2.1 hfb
          cases (s1.proc ℓ).initial <;> cases hk' : (s1.proc ℓ).knownVal <;>
            simp [hk'] at hk1 ⊢
    by_cases hlt1 : (oneBQuorum (s1.proc ℓ) b).card < Fintype.card P - f
    · exact ih hfb1 hlt1 hge
    · -- Crossing occurs right at step `a`!
      have hge1 : Fintype.card P - f ≤ (oneBQuorum (s1.proc ℓ) b).card := Nat.le_of_not_lt hlt1
      have hs2a1 : (s1.proc ℓ).sent2A b = true := by
        by_cases hold : (s.proc ℓ).sent2A b = true
        · exact (liveStep_local_mono isObj ord Δ f e t s a ℓ).2.2.2.2.2.2.2 b hold
        · have holdf : (s.proc ℓ).sent2A b = false := Bool.eq_false_iff.mpr hold
          cases a with
          | crash _ => exact False.elim (Nat.not_lt.mpr hge1 hlt)
          | tick r =>
            have heq : (s1.proc ℓ).oneBs = (s.proc ℓ).oneBs := by
              by_cases hlr : ℓ = r
              · subst hlr; simp only [s1, liveStep_tick, liveApplyOut_proc, ite_true]
                exact (fastOnTick_fields_unchanged isObj ord Δ e ℓ t (s.proc ℓ)).1
              · simp [s1, liveStep_tick, hlr]
            have hqeq : oneBQuorum (s1.proc ℓ) b = oneBQuorum (s.proc ℓ) b := by
              ext q; simp [heq]
            rw [hqeq] at hge1; exact False.elim (Nat.not_lt.mpr hge1 hlt)
          | propose r w =>
            have heq : (s1.proc ℓ).oneBs = (s.proc ℓ).oneBs := by
              by_cases hlr : ℓ = r
              · subst hlr; simp only [s1, liveStep_propose, liveApplyOut_proc, ite_true]
                exact (fastOnPropose_fields_unchanged ord e ℓ t w (s.proc ℓ)).1
              · simp [s1, liveStep_propose, hlr]
            have hqeq : oneBQuorum (s1.proc ℓ) b = oneBQuorum (s.proc ℓ) b := by
              ext q; simp [heq]
            rw [hqeq] at hge1; exact False.elim (Nat.not_lt.mpr hge1 hlt)
          | deliver id =>
            cases hget : s.sent[id]? with
            | none =>
              simp only [s1, liveStep_deliver_none _ _ _ _ _ _ hget] at hge1
              exact False.elim (Nat.not_lt.mpr hge1 hlt)
            | some pkt0 =>
              simp only [s1, liveStep_deliver_some _ _ _ _ _ _ hget, liveApplyOut_proc] at hge1 ⊢
              by_cases hld : ℓ = pkt0.pkt.dest
              · subst hld; simp only [ite_true] at hge1 ⊢
                cases hbd : pkt0.pkt.body with
                | propose _ | oneA _ | twoA _ _ | twoB _ _ | decide _ =>
                  rw [hbd] at hge1
                  first
                  | (rw [fastOnRecv_propose] at hge1; dsimp only [] at hge1)
                  | rw [fastOnRecv_oneA] at hge1
                  | rw [fastOnRecv_twoA] at hge1
                  | (rw [fastOnRecv_twoB] at hge1; dsimp only [] at hge1)
                  | rw [fastOnRecv_decide] at hge1
                  split_ifs at hge1 <;> exact False.elim (Nat.not_lt.mpr hge1 hlt)
                | heartbeat _ | wakeup _ =>
                  rw [hbd] at hge1; exact False.elim (Nat.not_lt.mpr hge1 hlt)
                | oneB b0 vb0 vl0 pr0 dc0 =>
                  rw [hbd] at hge1
                  by_cases hbb : b0 = b
                  · subst hbb
                    let oneBs' : ℕ → P → Option (OneBEntry P V) :=
                      if ((s.proc pkt0.pkt.dest).oneBs b0 pkt0.pkt.src).isNone = true then
                        fun b' q => if b' = b0 ∧ q = pkt0.pkt.src then
                          some ⟨vb0, vl0, pr0, dc0⟩ else (s.proc pkt0.pkt.dest).oneBs b' q
                      else (s.proc pkt0.pkt.dest).oneBs
                    let st1 : FastLocalState P V := { s.proc pkt0.pkt.dest with oneBs := oneBs' }
                    have hq_sub : oneBQuorum st1 b0 ⊆
                        insert pkt0.pkt.src (oneBQuorum (s.proc pkt0.pkt.dest) b0) := by
                      intro q hq
                      simp only [mem_oneBQuorum_iff, Finset.mem_insert, st1, oneBs'] at hq ⊢
                      by_cases hqs : q = pkt0.pkt.src
                      · exact Or.inl hqs
                      · right
                        by_cases hnone : ((s.proc pkt0.pkt.dest).oneBs b0 pkt0.pkt.src).isNone =
                            true
                        · rw [ite_true_of hnone] at hq
                          have heq : ¬ (b0 = b0 ∧ q = pkt0.pkt.src) := fun h => hqs h.2
                          rw [ite_false_of heq] at hq; exact hq
                        · rw [ite_false_of hnone] at hq; exact hq
                    have hq_le : (oneBQuorum st1 b0).card ≤
                        (oneBQuorum (s.proc pkt0.pkt.dest) b0).card + 1 :=
                      (Finset.card_le_card hq_sub).trans (Finset.card_insert_le _ _)
                    have hq_eq_ge : Fintype.card P - f ≤ (oneBQuorum st1 b0).card := by
                      have hsame_oneBs :
                          (fastOnRecv isObj ord f e pkt0.pkt.dest t pkt0.pkt.src
                            (.oneB b0 vb0 vl0 pr0 dc0) (s.proc pkt0.pkt.dest)).nextState.oneBs =
                          oneBs' := by
                        rw [fastOnRecv_oneB]; dsimp only [oneBs']
                        split_ifs <;> first | rfl | (split <;> rfl)
                      have hq_eq :
                          oneBQuorum (fastOnRecv isObj ord f e pkt0.pkt.dest t pkt0.pkt.src
                            (.oneB b0 vb0 vl0 pr0 dc0) (s.proc pkt0.pkt.dest)).nextState b0 =
                          oneBQuorum st1 b0 := by
                        ext q; simp [hsame_oneBs, st1]
                      rw [hq_eq] at hge1; exact hge1
                    have hcard_eq : (oneBQuorum st1 b0).card = Fintype.card P - f := by omega
                    have hcond : 0 < b0 ∧ b0 % Fintype.card P = (ord pkt0.pkt.dest).1 ∧
                        (!(s.proc pkt0.pkt.dest).sent2A b0) = true ∧
                        (oneBQuorum st1 b0).card = Fintype.card P - f :=
                      ⟨hb_pos, hb_own, by simp [holdf], hcard_eq⟩
                    have hch_some := chooseProposal_isSome_of_fallback isObj f e
                      (oneBQuorum st1 b0) (oneBs' b0) (s.proc pkt0.pkt.dest).initial
                      (s.proc pkt0.pkt.dest).knownVal hfb
                    change (if 0 < b0 ∧ b0 % Fintype.card P = (ord pkt0.pkt.dest).1 ∧
                        (!(s.proc pkt0.pkt.dest).sent2A b0) = true ∧
                        (oneBQuorum st1 b0).card = Fintype.card P - f then
                      match chooseProposal isObj f e (oneBQuorum st1 b0) (oneBs' b0)
                          (s.proc pkt0.pkt.dest).initial (s.proc pkt0.pkt.dest).knownVal with
                      | some v =>
                        ({ nextState := { st1 with sent2A := fun b' =>
                            if b' = b0 then true else (s.proc pkt0.pkt.dest).sent2A b' }
                           outgoing := broadcastAll ord (.twoA b0 v), decideVal := none } :
                          StepOut P (FastLocalState P V) (FastMsg P V) V)
                      | none => { nextState := st1, outgoing := [], decideVal := none }
                    else { nextState := st1, outgoing := [], decideVal := none }
                      ).nextState.sent2A b0 = true
                    rw [ite_true_of hcond]
                    cases hch : chooseProposal isObj f e (oneBQuorum st1 b0) (oneBs' b0)
                        (s.proc pkt0.pkt.dest).initial (s.proc pkt0.pkt.dest).knownVal with
                    | none => rw [hch] at hch_some; cases hch_some
                    | some v => simp
                  · let oneBs' : ℕ → P → Option (OneBEntry P V) :=
                      if ((s.proc pkt0.pkt.dest).oneBs b0 pkt0.pkt.src).isNone = true then
                        fun b' q' => if b' = b0 ∧ q' = pkt0.pkt.src then
                          some ⟨vb0, vl0, pr0, dc0⟩ else (s.proc pkt0.pkt.dest).oneBs b' q'
                      else (s.proc pkt0.pkt.dest).oneBs
                    have hsame : ∀ q, oneBs' b q = (s.proc pkt0.pkt.dest).oneBs b q := by
                      intro q; dsimp only [oneBs']
                      by_cases h1 : ((s.proc pkt0.pkt.dest).oneBs b0 pkt0.pkt.src).isNone = true
                      · rw [ite_true_of h1]
                        have h2 : ¬ (b = b0 ∧ q = pkt0.pkt.src) := fun h => hbb h.1.symm
                        rw [ite_false_of h2]
                      · rw [ite_false_of h1]
                    have hqeq :
                        oneBQuorum (fastOnRecv isObj ord f e pkt0.pkt.dest t pkt0.pkt.src
                          (.oneB b0 vb0 vl0 pr0 dc0) (s.proc pkt0.pkt.dest)).nextState b =
                        oneBQuorum (s.proc pkt0.pkt.dest) b := by
                      ext q; simp only [mem_oneBQuorum_iff]
                      have hsame_oneBs :
                          (fastOnRecv isObj ord f e pkt0.pkt.dest t pkt0.pkt.src
                            (.oneB b0 vb0 vl0 pr0 dc0) (s.proc pkt0.pkt.dest)).nextState.oneBs =
                          oneBs' := by
                        rw [fastOnRecv_oneB]; dsimp only [oneBs']
                        split_ifs <;> first | rfl | (split <;> rfl)
                      rw [hsame_oneBs, hsame q]
                    rw [hqeq] at hge1
                    exact False.elim (Nat.not_lt.mpr hge1 hlt)
              · simp only [hld, ite_false] at hge1
                exact False.elim (Nat.not_lt.mpr hge1 hlt)
      exact (liveStepList_local_mono isObj ord Δ f e t s1 rest ℓ).2.2.2.2.2.2.2 b hs2a1

/-- If `oneBQuorum` at `ℓ` for ballot `b` crosses from `< n - f` at `t₁` to `≥ n - f` at
`t₂ ≥ t₁` while `ℓ` has a fallback value from `t₁` onward and owns `b > 0`, then
`sent2A b = true` at `t₂`. -/
theorem liveRun_oneB_quorum_triggers_sent2A {P V : Type*} [Fintype P] [DecidableEq P]
    [LinearOrder V] {isObj : Bool} {ord : P ≃ Fin (Fintype.card P)} {Δ f e : ℕ}
    {L : LiveRun P V} {ℓ : P} {b : ℕ} (hb_pos : 0 < b)
    (hb_own : b % Fintype.card P = (ord ℓ).1)
    {t₁ t₂ : ℕ} (hle : t₁ ≤ t₂)
    (hfb : ∀ t, t₁ ≤ t →
      (if isObj then (((L.stateBefore isObj ord Δ f e t).proc ℓ).initial.or
        ((L.stateBefore isObj ord Δ f e t).proc ℓ).knownVal)
       else ((L.stateBefore isObj ord Δ f e t).proc ℓ).initial).isSome = true)
    (hlt : (oneBQuorum ((L.stateBefore isObj ord Δ f e t₁).proc ℓ) b).card <
      Fintype.card P - f)
    (hge : Fintype.card P - f ≤
      (oneBQuorum ((L.stateBefore isObj ord Δ f e t₂).proc ℓ) b).card) :
    ((L.stateBefore isObj ord Δ f e t₂).proc ℓ).sent2A b = true := by
  induction hle with
  | refl => exact False.elim (Nat.not_lt.mpr hge hlt)
  | @step k hk ih =>
    by_cases hge_k : Fintype.card P - f ≤
        (oneBQuorum ((L.stateBefore isObj ord Δ f e k).proc ℓ) b).card
    · exact (liveStepList_local_mono isObj ord Δ f e k _ _ ℓ).2.2.2.2.2.2.2 b (ih hge_k)
    · exact liveStepList_oneB_quorum_triggers_sent2A isObj ord Δ f e k hb_pos hb_own
        (hfb k hk) (Nat.lt_of_not_ge hge_k) hge

/-- If `twoBVoters` at `ℓ` for slow ballot `b > 0` and value `v` crosses from `< n - f` to
`≥ n - f` across `acts`, then `ℓ` has `decided.isSome = true` at the end of `acts`. -/
theorem liveStepList_twoB_quorum_triggers_decide {P V : Type*} [Fintype P] [DecidableEq P]
    [LinearOrder V] (isObj : Bool) (ord : P ≃ Fin (Fintype.card P)) (Δ f e t : ℕ)
    {ℓ : P} {b : ℕ} {v : V} (hb_pos : 0 < b)
    {s : LiveState P V} {acts : List (ObjectAction P V)}
    (hlt : (twoBVoters (s.proc ℓ) b v).card < Fintype.card P - f)
    (hge : Fintype.card P - f ≤
      (twoBVoters ((liveStepList isObj ord Δ f e t s acts).proc ℓ) b v).card) :
    ((liveStepList isObj ord Δ f e t s acts).proc ℓ).decided.isSome = true := by
  induction acts generalizing s with
  | nil => exact False.elim (Nat.not_lt.mpr hge hlt)
  | cons a rest ih =>
    let s1 := liveStep isObj ord Δ f e t s a
    by_cases hlt1 : (twoBVoters (s1.proc ℓ) b v).card < Fintype.card P - f
    · exact ih hlt1 hge
    · have hge1 : Fintype.card P - f ≤ (twoBVoters (s1.proc ℓ) b v).card :=
        Nat.le_of_not_lt hlt1
      have hdec1 : ∃ w, (s1.proc ℓ).decided = some w := by
        cases h0 : (s.proc ℓ).decided with
        | some w => exact ⟨w, (liveStep_local_mono isObj ord Δ f e t s a ℓ).2.2.1 w h0⟩
        | none =>
          cases a with
          | crash _ => exact False.elim (Nat.not_lt.mpr hge1 hlt)
          | tick r =>
            have heq : (s1.proc ℓ).twoBs = (s.proc ℓ).twoBs := by
              by_cases hlr : ℓ = r
              · subst hlr; simp only [s1, liveStep_tick, liveApplyOut_proc, ite_true]
                exact (fastOnTick_fields_unchanged isObj ord Δ e ℓ t (s.proc ℓ)).2.2.2
              · simp [s1, liveStep_tick, hlr]
            have hv_eq : twoBVoters (s1.proc ℓ) b v = twoBVoters (s.proc ℓ) b v := by
              ext q; simp [heq]
            rw [hv_eq] at hge1; exact False.elim (Nat.not_lt.mpr hge1 hlt)
          | propose r w =>
            have heq : (s1.proc ℓ).twoBs = (s.proc ℓ).twoBs := by
              by_cases hlr : ℓ = r
              · subst hlr; simp only [s1, liveStep_propose, liveApplyOut_proc, ite_true]
                exact (fastOnPropose_fields_unchanged ord e ℓ t w (s.proc ℓ)).2.2.2
              · simp [s1, liveStep_propose, hlr]
            have hv_eq : twoBVoters (s1.proc ℓ) b v = twoBVoters (s.proc ℓ) b v := by
              ext q; simp [heq]
            rw [hv_eq] at hge1; exact False.elim (Nat.not_lt.mpr hge1 hlt)
          | deliver id =>
            cases hget : s.sent[id]? with
            | none =>
              simp only [s1, liveStep_deliver_none _ _ _ _ _ _ hget] at hge1
              exact False.elim (Nat.not_lt.mpr hge1 hlt)
            | some pkt0 =>
              simp only [s1, liveStep_deliver_some _ _ _ _ _ _ hget, liveApplyOut_proc] at hge1 ⊢
              by_cases hld : ℓ = pkt0.pkt.dest
              · subst hld; simp only [ite_true] at hge1 ⊢
                cases hbd : pkt0.pkt.body with
                | propose _ | oneA _ | twoA _ _ | decide _ =>
                  rw [hbd] at hge1
                  first
                  | (rw [fastOnRecv_propose] at hge1; dsimp only [] at hge1)
                  | rw [fastOnRecv_oneA] at hge1
                  | rw [fastOnRecv_twoA] at hge1
                  | rw [fastOnRecv_decide] at hge1
                  split_ifs at hge1 <;> exact False.elim (Nat.not_lt.mpr hge1 hlt)
                | heartbeat _ | wakeup _ =>
                  rw [hbd] at hge1; exact False.elim (Nat.not_lt.mpr hge1 hlt)
                | oneB _ _ _ _ _ =>
                  rw [hbd, fastOnRecv_oneB] at hge1; dsimp only [] at hge1
                  split_ifs at hge1 <;> first | exact False.elim (Nat.not_lt.mpr hge1 hlt) |
                    (split at hge1 <;> exact False.elim (Nat.not_lt.mpr hge1 hlt))
                | twoB b0 v0 =>
                  rw [hbd] at hge1
                  by_cases hbv : b0 = b ∧ v0 = v
                  · rcases hbv with ⟨rfl, rfl⟩
                    let twoBs' : ℕ → V → P → Bool := fun b' v' q =>
                      if b' = b0 ∧ v' = v0 ∧ q = pkt0.pkt.src then true
                      else (s.proc pkt0.pkt.dest).twoBs b' v' q
                    let st1 : FastLocalState P V := { s.proc pkt0.pkt.dest with twoBs := twoBs' }
                    have hv_ge : Fintype.card P - f ≤ (twoBVoters st1 b0 v0).card := by
                      have hsame :
                          (fastOnRecv isObj ord f e pkt0.pkt.dest t pkt0.pkt.src
                            (.twoB b0 v0) (s.proc pkt0.pkt.dest)).nextState.twoBs = twoBs' := by
                        rw [fastOnRecv_twoB]; dsimp only [twoBs']; split_ifs <;> rfl
                      have hveq :
                          twoBVoters (fastOnRecv isObj ord f e pkt0.pkt.dest t pkt0.pkt.src
                            (.twoB b0 v0) (s.proc pkt0.pkt.dest)).nextState b0 v0 =
                          twoBVoters st1 b0 v0 := by ext q; simp [hsame, st1]
                      rw [hveq] at hge1; exact hge1
                    refine ⟨v0, ?_⟩
                    rw [fastOnRecv_twoB]; dsimp only []
                    have hcond : (s.proc pkt0.pkt.dest).decided.isNone = true ∧
                        ((b0 = 0 ∧ (s.proc pkt0.pkt.dest).bal = 0 ∧
                            (s.proc pkt0.pkt.dest).initial = some v0 ∧
                            Fintype.card P - e ≤
                              (insert pkt0.pkt.dest (twoBVoters st1 b0 v0)).card ∧
                            ((s.proc pkt0.pkt.dest).val = none ∨
                              (s.proc pkt0.pkt.dest).val = some v0)) ∨
                         (0 < b0 ∧ Fintype.card P - f ≤ (twoBVoters st1 b0 v0).card)) :=
                      ⟨by simp [h0], Or.inr ⟨hb_pos, hv_ge⟩⟩
                    simp only [st1, twoBs'] at hcond
                    rw [ite_true_of hcond]
                  · have hsame : ∀ q,
                        (if b = b0 ∧ v = v0 ∧ q = pkt0.pkt.src then true
                         else (s.proc pkt0.pkt.dest).twoBs b v q) =
                        (s.proc pkt0.pkt.dest).twoBs b v q := by
                      intro q; split_ifs with h1
                      · exact False.elim (hbv ⟨h1.1.symm, h1.2.1.symm⟩)
                      · rfl
                    have hveq :
                        twoBVoters (fastOnRecv isObj ord f e pkt0.pkt.dest t pkt0.pkt.src
                          (.twoB b0 v0) (s.proc pkt0.pkt.dest)).nextState b v =
                        twoBVoters (s.proc pkt0.pkt.dest) b v := by
                      ext q; simp only [mem_twoBVoters_iff]
                      have htb :
                          (fastOnRecv isObj ord f e pkt0.pkt.dest t pkt0.pkt.src
                            (.twoB b0 v0) (s.proc pkt0.pkt.dest)).nextState.twoBs b v q =
                          (s.proc pkt0.pkt.dest).twoBs b v q := by
                        rw [fastOnRecv_twoB]; dsimp only []; split_ifs <;> exact hsame q
                      rw [htb]
                    rw [hveq] at hge1
                    exact False.elim (Nat.not_lt.mpr hge1 hlt)
              · simp only [hld, ite_false] at hge1
                exact False.elim (Nat.not_lt.mpr hge1 hlt)
      obtain ⟨w, hw⟩ := hdec1
      have hw' := (liveStepList_local_mono isObj ord Δ f e t s1 rest ℓ).2.2.1 w hw
      rw [liveStepList_cons, hw']; rfl

theorem liveRun_twoB_quorum_triggers_decide {P V : Type*} [Fintype P] [DecidableEq P]
    [LinearOrder V] {isObj : Bool} {ord : P ≃ Fin (Fintype.card P)} {Δ f e : ℕ}
    {L : LiveRun P V} {ℓ : P} {b : ℕ} {v : V} (hb_pos : 0 < b)
    {T : ℕ}
    (hlt : (twoBVoters ((L.stateBefore isObj ord Δ f e 0).proc ℓ) b v).card < Fintype.card P - f)
    (hge : Fintype.card P - f ≤
      (twoBVoters ((L.stateBefore isObj ord Δ f e T).proc ℓ) b v).card) :
    ((L.stateBefore isObj ord Δ f e T).proc ℓ).decided.isSome = true := by
  induction T with
  | zero => exact False.elim (Nat.not_lt.mpr hge hlt)
  | succ k ih =>
    by_cases hge_k : Fintype.card P - f ≤
        (twoBVoters ((L.stateBefore isObj ord Δ f e k).proc ℓ) b v).card
    · have h0 := ih hge_k
      cases hd : ((L.stateBefore isObj ord Δ f e k).proc ℓ).decided with
      | none => simp [hd] at h0
      | some w =>
        have hw := (liveStepList_local_mono isObj ord Δ f e k
          (L.stateBefore isObj ord Δ f e k) (L.events k) ℓ).2.2.1 w hd
        rw [LiveRun.stateBefore_succ, hw]; rfl
    · exact liveStepList_twoB_quorum_triggers_decide isObj ord Δ f e k hb_pos
        (Nat.lt_of_not_ge hge_k) hge


end Papers.arxiv_2505_03627

