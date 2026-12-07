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

public import Papers.arxiv_2505_03627.TaskReplay
import Mathlib.Data.Finset.Card

/-!
# Lemma 2 (`lem:init`) and the DLS `2f + 1` Lower Bound for Consensus Tasks

Formalizes Lemma 2 (`lem:init`, `main.tex:565-568`) and the classical Dwork–Lynch–Stockmeyer
`n ≥ 2f + 1` lower bound cited in Appendix B.1 (`main.tex:558`) of Ryabinin, Gotsman, and Sutra,
*Revisiting Lower Bounds for Two-Step Consensus* (`arXiv:2505.03627`).

## Main results

* `eFaultySync_deliver_dest_not_mem`: every message delivered in an `E`-faulty synchronous run has
  destination outside `E`.
* `eFaultySync_start_of_agree_compl` (Lemma 2, `lem:init`): any `E`-faulty synchronous run starting
  from `I` can also start from any `I'` agreeing with `I` outside `E`.
* `task_resilient_card_ge` (DLS bound): any `f`-resilient consensus task protocol over a nontrivial
  value domain with `2 ≤ |Π|` requires `2f + 1 ≤ |Π|`.
-/

public section

namespace Papers.arxiv_2505_03627

/-! ### Lemma 2 (`lem:init`, `main.tex:565-568`) -/

private theorem stepAction_agree_compl {P V S M : Type*} [DecidableEq P]
    (π : TaskProtocol P V S M) (E : Finset P) (t : ℕ)
    {s₁ s₂ : TaskState P S M V} {a : TaskAction P}
    (hproc : ∀ p, p ∉ E → s₁.proc p = s₂.proc p)
    (hsent : s₁.sent = s₂.sent)
    (hdeliv : s₁.delivered = s₂.delivered)
    (hcrash : s₁.crashed = s₂.crashed)
    (hdec : s₁.decisions = s₂.decisions)
    (hnoTick : ∀ p, a = .tick p → p ∉ E)
    (hnoDeliv : ∀ id pkt, a = .deliver id → s₂.sent[id]? = some pkt → pkt.pkt.dest ∉ E) :
    (∀ p, p ∉ E → (π.stepAction t s₁ a).proc p = (π.stepAction t s₂ a).proc p) ∧
    (π.stepAction t s₁ a).sent = (π.stepAction t s₂ a).sent ∧
    (π.stepAction t s₁ a).delivered = (π.stepAction t s₂ a).delivered ∧
    (π.stepAction t s₁ a).crashed = (π.stepAction t s₂ a).crashed ∧
    (π.stepAction t s₁ a).decisions = (π.stepAction t s₂ a).decisions := by
  cases a with
  | tick p =>
    have hp := hproc p (hnoTick p rfl)
    refine ⟨fun q hq => ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp only [TaskProtocol.stepAction_tick, TaskState.applyOut_proc, TaskState.applyOut_sent,
        TaskState.applyOut_delivered, TaskState.applyOut_crashed, TaskState.applyOut_decisions,
        hp, hsent, hdeliv, hcrash, hdec]
    by_cases hqp : q = p <;> simp [hqp, hproc q hq]
  | deliver id =>
    cases hget : s₂.sent[id]? with
    | none =>
      have hget₁ : s₁.sent[id]? = none := by rw [hsent, hget]
      rw [TaskProtocol.stepAction_deliver_none π hget₁,
        TaskProtocol.stepAction_deliver_none π hget]
      exact ⟨hproc, hsent, hdeliv, hcrash, hdec⟩
    | some pkt =>
      have hget₁ : s₁.sent[id]? = some pkt := by rw [hsent, hget]
      have hdest : pkt.pkt.dest ∉ E := hnoDeliv id pkt rfl hget
      have hp := hproc pkt.pkt.dest hdest
      rw [TaskProtocol.stepAction_deliver_some π hget₁,
        TaskProtocol.stepAction_deliver_some π hget]
      refine ⟨fun q hq => ?_, ?_, ?_, ?_, ?_⟩ <;>
        simp only [TaskState.applyOut_proc, TaskState.applyOut_sent,
          TaskState.applyOut_delivered, TaskState.applyOut_crashed, TaskState.applyOut_decisions,
          hp, hsent, hdeliv, hcrash, hdec]
      by_cases hqp : q = pkt.pkt.dest <;> simp [hqp, hproc q hq]
  | crash _ =>
    refine ⟨hproc, hsent, hdeliv, ?_, hdec⟩
    simp [TaskProtocol.stepAction_crash, hcrash]

private theorem stepList_agree_compl {P V S M : Type*} [DecidableEq P]
    (π : TaskProtocol P V S M) (E : Finset P) (t : ℕ)
    {s₁ s₂ : TaskState P S M V} {acts : List (TaskAction P)}
    (hproc : ∀ p, p ∉ E → s₁.proc p = s₂.proc p)
    (hsent : s₁.sent = s₂.sent)
    (hdeliv : s₁.delivered = s₂.delivered)
    (hcrash : s₁.crashed = s₂.crashed)
    (hdec : s₁.decisions = s₂.decisions)
    (hen : π.ListEnabled t s₂ acts)
    (hnoTick : ∀ p, .tick p ∈ acts → p ∉ E)
    (hnoDeliv : ∀ id, .deliver id ∈ acts → ∃ pkt, s₂.sent[id]? = some pkt ∧ pkt.pkt.dest ∉ E) :
    π.ListEnabled t s₁ acts ∧
    (∀ p, p ∉ E → (π.stepList t s₁ acts).proc p = (π.stepList t s₂ acts).proc p) ∧
    (π.stepList t s₁ acts).sent = (π.stepList t s₂ acts).sent ∧
    (π.stepList t s₁ acts).delivered = (π.stepList t s₂ acts).delivered ∧
    (π.stepList t s₁ acts).crashed = (π.stepList t s₂ acts).crashed ∧
    (π.stepList t s₁ acts).decisions = (π.stepList t s₂ acts).decisions := by
  induction acts generalizing s₁ s₂ with
  | nil => exact ⟨trivial, hproc, hsent, hdeliv, hcrash, hdec⟩
  | cons a rest ih =>
    have ha_en : s₁.ActionEnabled a := by
      cases a with
      | tick p => simpa [hcrash] using hen.1
      | deliver id =>
        obtain ⟨pkt, hget, hnd, hnc⟩ := hen.1
        exact ⟨pkt, hsent.symm ▸ hget, hdeliv.symm ▸ hnd, hcrash.symm ▸ hnc⟩
      | crash p => simpa [hcrash] using hen.1
    obtain ⟨hp', hs', hd', hc', hdec'⟩ :=
      stepAction_agree_compl π E t hproc hsent hdeliv hcrash hdec
        (fun p hp => hnoTick p (hp ▸ List.mem_cons_self))
        (fun id pkt hid hget => by
          obtain ⟨pkt₀, hget₀, hdest₀⟩ := hnoDeliv id (hid ▸ List.mem_cons_self)
          rw [hget₀] at hget; injection hget with heq; exact heq ▸ hdest₀)
    obtain ⟨hle', hp'', hs'', hd'', hc'', hdec''⟩ := ih hp' hs' hd' hc' hdec' hen.2
      (fun p hp => hnoTick p (List.mem_cons_of_mem a hp))
      (fun id hid => by
        obtain ⟨pkt, hget, hdest⟩ := hnoDeliv id (List.mem_cons_of_mem a hid)
        exact ⟨pkt, list_prefix_getElem?_eq_some (π.stepAction_sent_prefix t s₂ a) hget, hdest⟩)
    exact ⟨⟨ha_en, hle'⟩, hp'', hs'', hd'', hc'', hdec''⟩

/-- Every `deliver id` scheduled in an `E`-faulty synchronous run delivers a packet already present
in `stateBefore π t` whose destination lies outside `E`. -/
theorem eFaultySync_deliver_dest_not_mem {P V S M : Type*} [DecidableEq P]
    {π : TaskProtocol P V S M} {Δ : ℕ} (hΔ : 0 < Δ) {E : Finset P} {r : TaskRun P V}
    (hsync : r.IsEFaultySync π Δ E) :
    ∀ t id, .deliver id ∈ r.events t →
      ∃ pkt, (r.stateBefore π t).sent[id]? = some pkt ∧ pkt.pkt.dest ∉ E := by
  intro t id hmem
  obtain ⟨pkt, hget, ht_eq⟩ := hsync.deliver_exact_round t id hmem
  refine ⟨pkt, hget, ?_⟩
  have ht_pos : 0 < t := by rw [ht_eq]; exact Nat.mul_pos (Nat.succ_pos _) hΔ
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt ht_pos)
  have hc_before : (r.stateBefore π (k + 1)).crashed = E := hsync.crashed_eq k
  have hgo : ∀ (s : TaskState P S M V) (acts : List (TaskAction P)),
      π.ListEnabled (k + 1) s acts → .deliver id ∈ acts → E ⊆ s.crashed →
      s.sent[id]? = some pkt → pkt.pkt.dest ∉ E := by
    intro s acts hle hma hEc hsget
    induction acts generalizing s with
    | nil => cases hma
    | cons a rest ih =>
      rcases List.mem_cons.mp hma with rfl | hrest
      · obtain ⟨pkt'', hs'', _, hnotc⟩ := hle.1
        rw [hsget] at hs''
        injection hs'' with heq
        subst heq
        exact fun hE => hnotc (hEc hE)
      · exact ih (π.stepAction (k + 1) s a) hle.2 hrest
          (hEc.trans (π.stepAction_crashed_subset (k + 1) s a))
          (list_prefix_getElem?_eq_some (π.stepAction_sent_prefix (k + 1) s a) hsget)
  exact hgo (r.stateBefore π (k + 1)) (r.events (k + 1)) (hsync.valid.enabled (k + 1)) hmem
    (hc_before ▸ Finset.Subset.refl _) hget

/-- **Lemma 2 (`lem:init`, `main.tex:565-568`)**: Any `E`-faulty synchronous run starting from
configuration `I` can also start from any configuration `I'` in which all processes outside `E`
propose the same value as in `I`, yielding identical sent packets, crashes, and decisions. -/
theorem eFaultySync_start_of_agree_compl {P V S M : Type*} [DecidableEq P]
    {π : TaskProtocol P V S M} {Δ : ℕ} (hΔ : 0 < Δ) {E : Finset P} {r : TaskRun P V}
    (hsync : r.IsEFaultySync π Δ E) {I' : P → V}
    (hagree : ∀ p, p ∉ E → I' p = r.inp p) :
    let r' : TaskRun P V := { r with inp := I' }
    r'.IsEFaultySync π Δ E ∧
      ∀ t, (r'.stateAfter π t).decisions = (r.stateAfter π t).decisions := by
  intro r'
  have hdeliv_ok := eFaultySync_deliver_dest_not_mem hΔ hsync
  have hinv : ∀ t,
      (∀ p, p ∉ E → (r'.stateBefore π t).proc p = (r.stateBefore π t).proc p) ∧
      (r'.stateBefore π t).sent = (r.stateBefore π t).sent ∧
      (r'.stateBefore π t).delivered = (r.stateBefore π t).delivered ∧
      (r'.stateBefore π t).crashed = (r.stateBefore π t).crashed ∧
      (r'.stateBefore π t).decisions = (r.stateBefore π t).decisions := by
    intro t
    induction t with
    | zero =>
      refine ⟨fun p hp => ?_, rfl, rfl, rfl, rfl⟩
      simp [TaskRun.stateBefore_zero, r', hagree p hp]
    | succ k ih =>
      obtain ⟨hp, hs, hd, hc, hdec⟩ := ih
      have hstep := stepList_agree_compl π E k hp hs hd hc hdec (hsync.valid.enabled k)
        (fun p hm hpE => hsync.no_step_faulty p hpE k hm) (hdeliv_ok k)
      exact ⟨hstep.2.1, hstep.2.2.1, hstep.2.2.2.1, hstep.2.2.2.2.1, hstep.2.2.2.2.2⟩
  have hcorr_eq : ∀ p, p ∈ r'.Correct π ↔ p ∈ r.Correct π := by
    intro p
    simp only [TaskRun.mem_correct_iff, TaskRun.stateAfter_eq, ← TaskRun.stateBefore_succ,
      (hinv _).2.2.2.1]
  have hfault_eq : ∀ p, p ∈ r'.Faulty π ↔ p ∈ r.Faulty π := by
    intro p
    simp only [TaskRun.mem_faulty_iff, TaskRun.stateAfter_eq, ← TaskRun.stateBefore_succ,
      (hinv _).2.2.2.1]
  refine ⟨{
    valid := {
      enabled := fun t => by
        obtain ⟨hp, hs, hd, hc, hdec⟩ := hinv t
        exact (stepList_agree_compl π E t hp hs hd hc hdec (hsync.valid.enabled t)
          (fun p hm hpE => hsync.no_step_faulty p hpE t hm) (hdeliv_ok t)).1
      tick_nodup := hsync.valid.tick_nodup
      tick_live := fun t p hp => hsync.valid.tick_live t p ((hcorr_eq p).mp hp)
      fault_bound := by
        obtain ⟨F, hFc, hF⟩ := hsync.valid.fault_bound
        exact ⟨F, hFc, fun p hp => hF p ((hfault_eq p).mp hp)⟩
      partial_sync := by
        obtain ⟨gst, hgst⟩ := hsync.valid.partial_sync
        refine ⟨gst, fun t id pkt hget hsrc hdest hle => ?_⟩
        rw [TaskRun.stateAfter_eq, ← TaskRun.stateBefore_succ, (hinv (t + 1)).2.1] at hget
        rw [TaskRun.stateAfter_eq, ← TaskRun.stateBefore_succ, (hinv (t + 1)).2.2.1]
        exact hgst t id pkt hget ((hcorr_eq _).mp hsrc) ((hcorr_eq _).mp hdest) hle }
    crashed_eq := fun t => by
      rw [TaskRun.stateAfter_eq, ← TaskRun.stateBefore_succ, (hinv (t + 1)).2.2.2.1]
      exact hsync.crashed_eq t
    no_step_faulty := hsync.no_step_faulty
    deliver_exact_round := fun t id hm => by
      rw [(hinv t).2.1]
      exact hsync.deliver_exact_round t id hm
    deliver_all_prev_round := fun k id pkt hget hne hle => by
      rw [TaskRun.stateAfter_eq, ← TaskRun.stateBefore_succ, (hinv _).2.1] at hget
      rw [TaskRun.stateAfter_eq, ← TaskRun.stateBefore_succ, (hinv _).2.2.1]
      exact hsync.deliver_all_prev_round k id pkt hget hne hle
    deliver_before_tick := hsync.deliver_before_tick },
    fun t => (hinv (t + 1)).2.2.2.2⟩

/-! ### DLS `n ≥ 2f + 1` Lower Bound (`main.tex:558`) -/

private def isolatedRec {P V S M : Type*} [DecidableEq P]
    (π : TaskProtocol P V S M) (inp : P → V) (Alive : Finset P)
    (aliveOrder crashOrder : List P) : ℕ → TaskState P S M V × List (TaskAction P)
  | 0 => (π.initState inp, crashList crashOrder ++ aliveOrder.map TaskAction.tick)
  | t + 1 =>
    let prev := isolatedRec π inp Alive aliveOrder crashOrder t
    let s' := π.stepList t prev.1 prev.2
    (s', canonicalSyncEvents Alive aliveOrder s')

private def isolatedRun {P V S M : Type*} [DecidableEq P]
    (π : TaskProtocol P V S M) (inp : P → V) (Alive : Finset P)
    (aliveOrder crashOrder : List P) : TaskRun P V where
  inp := inp
  events t := (isolatedRec π inp Alive aliveOrder crashOrder t).2

private theorem isolatedRun_stateBefore {P V S M : Type*} [DecidableEq P]
    (π : TaskProtocol P V S M) (inp : P → V) (Alive : Finset P)
    (aliveOrder crashOrder : List P) (t : ℕ) :
    (isolatedRun π inp Alive aliveOrder crashOrder).stateBefore π t =
      (isolatedRec π inp Alive aliveOrder crashOrder t).1 := by
  induction t with
  | zero => rfl
  | succ k ih => rw [TaskRun.stateBefore_succ, ih]; rfl

private theorem isolatedRun_valid {P V S M : Type*} [Fintype P] [DecidableEq P]
    (π : TaskProtocol P V S M) {Δ f : ℕ} (hΔ : 0 < Δ) (inp : P → V)
    (Alive : Finset P) (aliveOrder crashOrder : List P)
    (hndA : aliveOrder.Nodup) (hmemA : ∀ p, p ∈ aliveOrder ↔ p ∈ Alive)
    (hndC : crashOrder.Nodup) (hmemC : ∀ p, p ∈ crashOrder ↔ p ∉ Alive)
    (hf : (Finset.univ \ Alive).card ≤ f) :
    let r := isolatedRun π inp Alive aliveOrder crashOrder
    r.Valid π Δ f ∧
    (∀ t, (r.stateAfter π t).crashed = Finset.univ \ Alive) ∧
    (∀ p, p ∈ r.Correct π ↔ p ∈ Alive) ∧
    (∀ t, ∀ id ∈ (r.stateBefore π t).delivered, id < (r.stateBefore π t).sent.length) := by
  intro r
  have hC_eq : crashOrder.toFinset = Finset.univ \ Alive := by ext p; simp [hmemC]
  have hstep : ∀ t,
      π.ListEnabled t (r.stateBefore π t) (r.events t) ∧
      (r.stateAfter π t).crashed = Finset.univ \ Alive ∧
      (∀ p, (r.events t).count (.tick p) ≤ 1) ∧
      (∀ p ∈ Alive, .tick p ∈ r.events t) ∧
      (∀ id ∈ (r.stateBefore π t).delivered, id < (r.stateBefore π t).sent.length) := by
    intro t
    induction t with
    | zero =>
      have hcr := crashList_enabled π 0 (π.initState inp) crashOrder hndC (by simp)
      have htk := tickList_enabled π 0 (π.stepList 0 (π.initState inp) (crashList crashOrder))
        aliveOrder (fun p hp => by rw [hcr.2.1, hC_eq]; simp [(hmemA p).mp hp])
      refine ⟨?_, ?_, ?_, ?_, by simp [TaskRun.stateBefore_zero]⟩
      · change π.ListEnabled 0 (π.initState inp)
          (crashList crashOrder ++ aliveOrder.map TaskAction.tick)
        rw [TaskProtocol.listEnabled_append]
        exact ⟨hcr.1, htk.1⟩
      · change (π.stepList 0 (π.initState inp)
          (crashList crashOrder ++ aliveOrder.map TaskAction.tick)).crashed = _
        rw [TaskProtocol.stepList_append, htk.2.1, hcr.2.1, hC_eq]
        simp
      · intro p
        change (crashList crashOrder ++ aliveOrder.map TaskAction.tick).count (.tick p) ≤ 1
        rw [List.count_append]
        have hc1 : (crashList crashOrder).count (.tick p) = 0 := by
          rw [List.count_eq_zero]; intro hm; obtain ⟨_, _, h⟩ := List.mem_map.mp hm; cases h
        have hc2 : (aliveOrder.map TaskAction.tick).count (.tick p) ≤ 1 :=
          List.nodup_iff_count_le_one.mp
            (hndA.map (f := TaskAction.tick) fun _ _ h => by injection h) (.tick p)
        omega
      · intro p hp
        exact List.mem_append_right _ (List.mem_map.mpr ⟨p, (hmemA p).mpr hp, rfl⟩)
    | succ k ih =>
      have hdisj : ∀ p ∈ Alive, p ∉ (r.stateBefore π (k + 1)).crashed := by
        intro p hp; rw [show r.stateBefore π (k + 1) = r.stateAfter π k from rfl, ih.2.1]
        simp [hp]
      have hcan := canonicalSyncEvents_valid π Alive aliveOrder hndA hmemA (k + 1)
        (r.stateBefore π (k + 1)) hdisj
      have hev : r.events (k + 1) =
          canonicalSyncEvents Alive aliveOrder (r.stateBefore π (k + 1)) := by
        change (isolatedRec π inp Alive aliveOrder crashOrder (k + 1)).2 = _
        rw [isolatedRun_stateBefore]; rfl
      refine ⟨hev ▸ hcan.1, ?_, hev ▸ hcan.2.2.2.1, hev ▸ hcan.2.2.2.2,
        stepList_delivered_lt π k ih.1 ih.2.2.2.2⟩
      rw [TaskRun.stateAfter_eq, hev, hcan.2.1]
      exact ih.2.1
  have hcorr : ∀ p, p ∈ r.Correct π ↔ p ∈ Alive := by
    intro p; rw [TaskRun.mem_correct_iff]
    simp only [(hstep _).2.1, Finset.mem_sdiff, Finset.mem_univ, true_and, not_not]
    exact ⟨fun h => h 0, fun hp _ => hp⟩
  have hfault : ∀ p, p ∈ r.Faulty π ↔ p ∈ Finset.univ \ Alive := by
    intro p; rw [← not_iff_not, TaskRun.not_mem_faulty_iff_mem_correct, hcorr p]; simp
  refine ⟨{
    enabled := fun t => (hstep t).1
    tick_nodup := fun t => (hstep t).2.2.1
    tick_live := fun t p hp => (hstep t).2.2.2.1 p ((hcorr p).mp hp)
    fault_bound := ⟨Finset.univ \ Alive, hf, fun p hp => (hfault p).mp hp⟩
    partial_sync := ⟨0, fun t id pkt hget hsrc hdest hle => by
      have hsrcA := (hcorr _).mp hsrc
      have hdestA := (hcorr _).mp hdest
      have ht_pos : 0 < t := by omega
      have hsent_before : (r.stateBefore π t).sent[id]? = some pkt :=
        sent_before_of_sendTime_lt π t (r.stateBefore π t) (r.events t) hget (by omega)
      obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt ht_pos)
      have hdisj : ∀ p ∈ Alive, p ∉ (r.stateBefore π (k + 1)).crashed := by
        intro p hp; rw [show r.stateBefore π (k + 1) = r.stateAfter π k from rfl, (hstep k).2.1]
        simp [hp]
      have hcan := canonicalSyncEvents_valid π Alive aliveOrder hndA hmemA (k + 1)
        (r.stateBefore π (k + 1)) hdisj
      have hev : r.events (k + 1) =
          canonicalSyncEvents Alive aliveOrder (r.stateBefore π (k + 1)) := by
        change (isolatedRec π inp Alive aliveOrder crashOrder (k + 1)).2 = _
        rw [isolatedRun_stateBefore]; rfl
      rw [TaskRun.stateAfter_eq, hev]
      exact hcan.2.2.1 id pkt hsent_before hsrcA hdestA⟩ },
    fun t => (hstep t).2.1, hcorr, fun t => (hstep t).2.2.2.2⟩

private def splitHybridRec {P V S M : Type*} [DecidableEq P]
    (π : TaskProtocol P V S M) (inp : P → V) (A B : Finset P)
    (orderA orderB : List P) (T : ℕ) : ℕ → TaskState P S M V × List (TaskAction P)
  | 0 => (π.initState inp, orderA.map TaskAction.tick ++ orderB.map TaskAction.tick)
  | t + 1 =>
    let prev := splitHybridRec π inp A B orderA orderB T t
    let s' := π.stepList t prev.1 prev.2
    let acts :=
      if t + 1 < T then
        canonicalSyncEvents A orderA s' ++ canonicalSyncEvents B orderB s'
      else
        canonicalSyncEvents (A ∪ B) (orderA ++ orderB) s'
    (s', acts)

private def splitHybridRun {P V S M : Type*} [DecidableEq P]
    (π : TaskProtocol P V S M) (inp : P → V) (A B : Finset P)
    (orderA orderB : List P) (T : ℕ) : TaskRun P V where
  inp := inp
  events t := (splitHybridRec π inp A B orderA orderB T t).2

private theorem splitHybridRun_stateBefore {P V S M : Type*} [DecidableEq P]
    (π : TaskProtocol P V S M) (inp : P → V) (A B : Finset P)
    (orderA orderB : List P) (T t : ℕ) :
    (splitHybridRun π inp A B orderA orderB T).stateBefore π t =
      (splitHybridRec π inp A B orderA orderB T t).1 := by
  induction t with
  | zero => rfl
  | succ k ih => rw [TaskRun.stateBefore_succ, ih]; rfl

private theorem pendingAliveIds_unchanged_by_disjoint_sync {P V S M : Type*} [DecidableEq P]
    (π : TaskProtocol P V S M) (A B : Finset P) (hdisj : Disjoint A B)
    (orderA : List P) (hmemA : ∀ p, p ∈ orderA ↔ p ∈ A)
    (t : ℕ) (s : TaskState P S M V) :
    pendingAliveIds (π.stepList t s (canonicalSyncEvents A orderA s)) B =
      pendingAliveIds s B := by
  have hgo : ∀ (acts : List (TaskAction P)) (u : TaskState P S M V),
      (∀ a ∈ acts, (∃ p ∈ A, a = .tick p) ∨
        (∃ id pkt, a = .deliver id ∧ u.sent[id]? = some pkt ∧ pkt.pkt.src ∈ A ∧ pkt.pkt.dest ∈ A)) →
      pendingAliveIds (π.stepList t u acts) B = pendingAliveIds u B := by
    intro acts
    induction acts with
    | nil => intro u _; rfl
    | cons a rest ih =>
      intro u ha
      have h1 : pendingAliveIds (π.stepAction t u a) B = pendingAliveIds u B := by
        rcases ha a List.mem_cons_self with ⟨p, hpA, rfl⟩ | ⟨id₀, pkt₀, rfl, hget₀, hsrcA, hdestA⟩
        · have hp_notB : p ∉ B := Finset.disjoint_left.mp hdisj hpA
          let out := π.onTick p t (u.proc p)
          rw [pendingAliveIds_eq, TaskProtocol.stepAction_tick, TaskState.applyOut_sent,
            TaskState.applyOut_delivered]
          rw [List.length_append, List.range_add, ← List.range'_eq_map_range, List.filter_append]
          have hleft : (List.range u.sent.length).filter (fun id =>
              match (u.sent ++ mkTimedPackets p t out.outgoing)[id]? with
              | some pkt => decide (id ∉ u.delivered ∧ pkt.pkt.src ∈ B ∧ pkt.pkt.dest ∈ B)
              | none => false) = pendingAliveIds u B := by
            rw [pendingAliveIds_eq]
            apply List.filter_congr; intro id hid
            rw [List.getElem?_append_left (List.mem_range.mp hid)]; rfl
          have hright :
              (List.range' u.sent.length (mkTimedPackets p t out.outgoing).length).filter (fun id =>
                match (u.sent ++ mkTimedPackets p t out.outgoing)[id]? with
                | some pkt => decide (id ∉ u.delivered ∧ pkt.pkt.src ∈ B ∧ pkt.pkt.dest ∈ B)
                | none => false) = [] := by
            rw [List.filter_eq_nil_iff]; intro id hid
            obtain ⟨i, _, rfl⟩ := List.mem_range'.mp hid
            rw [List.getElem?_append_right (by omega)]
            cases hg : (mkTimedPackets p t out.outgoing)[
                u.sent.length + 1 * i - u.sent.length]? with
            | none => simp
            | some pkt =>
              have hmem := List.mem_of_getElem? hg
              rw [mkTimedPackets_eq_map, List.mem_map] at hmem
              obtain ⟨_, _, rfl⟩ := hmem
              simp [hp_notB]
          exact (congrArg₂ (· ++ ·) hleft hright).trans (List.append_nil _)
        · have hsrc_notB : pkt₀.pkt.src ∉ B := Finset.disjoint_left.mp hdisj hsrcA
          have hdest_notB : pkt₀.pkt.dest ∉ B := Finset.disjoint_left.mp hdisj hdestA
          let out := π.onRecv pkt₀.pkt.dest t pkt₀.pkt.src pkt₀.pkt.body (u.proc pkt₀.pkt.dest)
          rw [pendingAliveIds_eq, TaskProtocol.stepAction_deliver_some π hget₀,
            TaskState.applyOut_sent, TaskState.applyOut_delivered]
          rw [List.length_append, List.range_add, ← List.range'_eq_map_range, List.filter_append]
          have hleft : (List.range u.sent.length).filter (fun id =>
              match (u.sent ++ mkTimedPackets pkt₀.pkt.dest t out.outgoing)[id]? with
              | some pkt =>
                decide (id ∉ insert id₀ u.delivered ∧ pkt.pkt.src ∈ B ∧ pkt.pkt.dest ∈ B)
              | none => false) = pendingAliveIds u B := by
            rw [pendingAliveIds_eq]
            apply List.filter_congr; intro id hid
            rw [List.getElem?_append_left (List.mem_range.mp hid)]
            by_cases hxe : id = id₀
            · subst hxe; simp [hget₀, hsrc_notB]
            · cases u.sent[id]? <;> simp [Finset.mem_insert, hxe]
          have hright :
              (List.range' u.sent.length
                  (mkTimedPackets pkt₀.pkt.dest t out.outgoing).length).filter
                (fun id =>
                  match (u.sent ++ mkTimedPackets pkt₀.pkt.dest t out.outgoing)[id]? with
                  | some pkt =>
                    decide (id ∉ insert id₀ u.delivered ∧ pkt.pkt.src ∈ B ∧ pkt.pkt.dest ∈ B)
                  | none => false) = [] := by
            rw [List.filter_eq_nil_iff]; intro id hid
            obtain ⟨i, _, rfl⟩ := List.mem_range'.mp hid
            rw [List.getElem?_append_right (by omega)]
            cases hg : (mkTimedPackets pkt₀.pkt.dest t out.outgoing)[
                u.sent.length + 1 * i - u.sent.length]? with
            | none => simp
            | some pkt =>
              have hmem := List.mem_of_getElem? hg
              rw [mkTimedPackets_eq_map, List.mem_map] at hmem
              obtain ⟨_, _, rfl⟩ := hmem
              simp [hdest_notB]
          exact (congrArg₂ (· ++ ·) hleft hright).trans (List.append_nil _)
      rw [TaskProtocol.stepList_cons, ih (π.stepAction t u a) (fun b hb => by
        rcases ha b (List.mem_cons_of_mem a hb) with h | ⟨id, pkt, rfl, hg, hs, hd⟩
        · exact Or.inl h
        · exact Or.inr ⟨id, pkt, rfl,
            list_prefix_getElem?_eq_some (π.stepAction_sent_prefix t u a) hg, hs, hd⟩), h1]
  exact hgo (canonicalSyncEvents A orderA s) s fun a ha => by
    rcases List.mem_append.mp ha with h1 | h2
    · obtain ⟨id, hid, rfl⟩ := List.mem_map.mp h1
      obtain ⟨pkt, hg, _, hs, hd⟩ := mem_pendingAliveIds_iff.mp hid
      exact Or.inr ⟨id, pkt, rfl, hg, hs, hd⟩
    · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp h2
      exact Or.inl ⟨p, (hmemA p).mp hp, rfl⟩

private theorem splitHybridRun_valid {P V S M : Type*} [Fintype P] [DecidableEq P]
    (π : TaskProtocol P V S M) {Δ f : ℕ} (hΔ : 0 < Δ) (inpH : P → V)
    (A B : Finset P) (hdisj : Disjoint A B) (hAB_union : A ∪ B = Finset.univ)
    (orderA orderB : List P)
    (hndA : orderA.Nodup) (hmemA : ∀ p, p ∈ orderA ↔ p ∈ A)
    (hndB : orderB.Nodup) (hmemB : ∀ p, p ∈ orderB ↔ p ∈ B) (T : ℕ) :
    let rH := splitHybridRun π inpH A B orderA orderB T
    rH.Valid π Δ f ∧
    (∀ t, (rH.stateAfter π t).crashed = ∅) ∧
    (∀ t, ∀ id ∈ (rH.stateBefore π t).delivered, id < (rH.stateBefore π t).sent.length) := by
  intro rH
  have hndAB : (orderA ++ orderB).Nodup := by
    rw [List.nodup_append]
    exact ⟨hndA, hndB, fun x hxA y hyB hxy =>
      Finset.disjoint_left.mp hdisj ((hmemA x).mp hxA) (hxy ▸ (hmemB y).mp hyB)⟩
  have hmemAB : ∀ p, p ∈ orderA ++ orderB ↔ p ∈ A ∪ B := by intro p; simp [hmemA, hmemB]
  have hrH_step : ∀ t,
      π.ListEnabled t (rH.stateBefore π t) (rH.events t) ∧
      (rH.stateAfter π t).crashed = ∅ ∧
      (∀ p, (rH.events t).count (.tick p) ≤ 1) ∧
      (∀ p, .tick p ∈ rH.events t) ∧
      (∀ id ∈ (rH.stateBefore π t).delivered, id < (rH.stateBefore π t).sent.length) := by
    intro t
    induction t with
    | zero =>
      have htk := tickList_enabled π 0 (π.initState inpH) (orderA ++ orderB) (by simp)
      have hev0 : rH.events 0 = (orderA ++ orderB).map TaskAction.tick := by
        simp [rH, splitHybridRun, splitHybridRec]
      refine ⟨hev0 ▸ htk.1, ?_, ?_, ?_, by simp [TaskRun.stateBefore_zero]⟩
      · rw [TaskRun.stateAfter_eq, hev0]; exact htk.2.1
      · intro p; rw [hev0]
        exact List.nodup_iff_count_le_one.mp
          (hndAB.map (f := TaskAction.tick) fun _ _ h => by injection h) (.tick p)
      · intro p; rw [hev0]
        exact List.mem_map.mpr ⟨p, (hmemAB p).mpr (by rw [hAB_union]; exact Finset.mem_univ p), rfl⟩
    | succ k ih =>
      have hcr_before : (rH.stateBefore π (k + 1)).crashed = ∅ := ih.2.1
      have hlu_before := stepList_delivered_lt π k ih.1 ih.2.2.2.2
      have hev_eq : rH.events (k + 1) =
          if k + 1 < T then
            canonicalSyncEvents A orderA (rH.stateBefore π (k + 1)) ++
              canonicalSyncEvents B orderB (rH.stateBefore π (k + 1))
          else canonicalSyncEvents (A ∪ B) (orderA ++ orderB) (rH.stateBefore π (k + 1)) := by
        change (splitHybridRec π inpH A B orderA orderB T (k + 1)).2 = _
        rw [splitHybridRun_stateBefore]; rfl
      by_cases hkT : k + 1 < T
      · simp only [hkT, ↓reduceIte] at hev_eq
        set s := rH.stateBefore π (k + 1)
        have hcanA := canonicalSyncEvents_valid π A orderA hndA hmemA (k + 1) s
          (fun _ _ => by simp [hcr_before])
        set s1 := π.stepList (k + 1) s (canonicalSyncEvents A orderA s)
        have hs1_cr : s1.crashed = ∅ := hcanA.2.1.trans hcr_before
        have hpendB :=
          pendingAliveIds_unchanged_by_disjoint_sync π A B hdisj orderA hmemA (k + 1) s
        have hcanB := canonicalSyncEvents_valid π B orderB hndB hmemB (k + 1) s1
          (fun _ _ => by simp [hs1_cr])
        have hcanB_eq : canonicalSyncEvents B orderB s = canonicalSyncEvents B orderB s1 :=
          congrArg (fun ids => ids.map TaskAction.deliver ++ orderB.map TaskAction.tick)
            hpendB.symm
        refine ⟨?_, ?_, ?_, ?_, hlu_before⟩
        · rw [hev_eq, TaskProtocol.listEnabled_append, hcanB_eq]
          exact ⟨hcanA.1, hcanB.1⟩
        · rw [TaskRun.stateAfter_eq, hev_eq, TaskProtocol.stepList_append, hcanB_eq,
            hcanB.2.1, hs1_cr]
        · intro p
          rw [hev_eq, List.count_append, canonicalSyncEvents_eq, canonicalSyncEvents_eq,
            List.count_append, List.count_append]
          have hd0 : ∀ (l : List ℕ), (l.map TaskAction.deliver).count (.tick p) = 0 := by
            intro l; rw [List.count_eq_zero]; intro hm
            obtain ⟨_, _, h⟩ := List.mem_map.mp hm; cases h
          rw [hd0, hd0, Nat.zero_add, Nat.zero_add, ← List.count_append, ← List.map_append]
          exact List.nodup_iff_count_le_one.mp
            (hndAB.map (f := TaskAction.tick) fun _ _ h => by injection h) (.tick p)
        · intro p
          rw [hev_eq]
          rcases Finset.mem_union.mp (hAB_union.symm ▸ Finset.mem_univ p) with hpA | hpB
          · exact List.mem_append_left _ (hcanA.2.2.2.2 p hpA)
          · exact List.mem_append_right _
              (List.mem_append_right _ (List.mem_map.mpr ⟨p, (hmemB p).mpr hpB, rfl⟩))
      · simp only [hkT, ↓reduceIte] at hev_eq
        have hcan := canonicalSyncEvents_valid π (A ∪ B) (orderA ++ orderB) hndAB hmemAB (k + 1)
          (rH.stateBefore π (k + 1)) (fun _ _ => by simp [hcr_before])
        refine ⟨hev_eq ▸ hcan.1, ?_, hev_eq ▸ hcan.2.2.2.1, ?_, hlu_before⟩
        · rw [TaskRun.stateAfter_eq, hev_eq, hcan.2.1, hcr_before]
        · intro p; rw [hev_eq]
          exact hcan.2.2.2.2 p (by rw [hAB_union]; exact Finset.mem_univ p)
  refine ⟨{
    enabled := fun t => (hrH_step t).1
    tick_nodup := fun t => (hrH_step t).2.2.1
    tick_live := fun t p _ => (hrH_step t).2.2.2.1 p
    fault_bound := ⟨∅, Nat.zero_le f, fun p hp => by
      obtain ⟨t, ht⟩ := (TaskRun.mem_faulty_iff π rH p).mp hp
      rw [(hrH_step t).2.1] at ht; cases ht⟩
    partial_sync := ⟨T, fun t id pkt hget _ _ hle => by
      have hsent_before : (rH.stateBefore π t).sent[id]? = some pkt :=
        sent_before_of_sendTime_lt π t (rH.stateBefore π t) (rH.events t) hget (by omega)
      have ht_pos : 0 < t := by omega
      obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt ht_pos)
      have hev : rH.events (k + 1) =
          canonicalSyncEvents (A ∪ B) (orderA ++ orderB) (rH.stateBefore π (k + 1)) := by
        change (splitHybridRec π inpH A B orderA orderB T (k + 1)).2 = _
        rw [splitHybridRun_stateBefore]
        dsimp only [splitHybridRec]
        simp [show ¬ (k + 1 < T) by omega]
      have hcan := canonicalSyncEvents_valid π (A ∪ B) (orderA ++ orderB) hndAB hmemAB (k + 1)
        (rH.stateBefore π (k + 1)) (fun _ _ => by
          rw [show rH.stateBefore π (k + 1) = rH.stateAfter π k from rfl, (hrH_step k).2.1]; simp)
      rw [TaskRun.stateAfter_eq, hev]
      exact hcan.2.2.1 id pkt hsent_before (by rw [hAB_union]; exact Finset.mem_univ _)
        (by rw [hAB_union]; exact Finset.mem_univ _)⟩ },
    fun t => (hrH_step t).2.1, fun t => (hrH_step t).2.2.2.2⟩

/-- **DLS Bound (`main.tex:558`)**: Every `f`-resilient partially synchronous consensus task
protocol over a nontrivial value domain with at least `2` processes requires `2f + 1 ≤ |Π|`. -/
theorem task_resilient_card_ge {P V S M : Type*} [Fintype P] [DecidableEq P] [Nontrivial V]
    {π : TaskProtocol P V S M} {Δ f : ℕ} (hΔ : 0 < Δ) (h2 : 2 ≤ Fintype.card P)
    (hres : π.IsFResilient Δ f) : 2 * f + 1 ≤ Fintype.card P := by
  by_contra hlt
  push Not at hlt
  obtain ⟨v₀, v₁, hne⟩ := exists_pair_ne V
  obtain ⟨A, _, hA_card⟩ :=
    Finset.exists_subset_card_eq (s := (Finset.univ : Finset P)) (n := Fintype.card P / 2)
      (by rw [Finset.card_univ]; omega)
  let B : Finset P := Finset.univ \ A
  have hdisj : Disjoint A B := Finset.disjoint_sdiff
  have hAB_union : A ∪ B = Finset.univ := Finset.union_sdiff_of_subset (Finset.subset_univ A)
  have hB_card : B.card = Fintype.card P - Fintype.card P / 2 := by
    simp [B, Finset.card_sdiff, hA_card]
  have hA_le : A.card ≤ f := by omega
  have hB_le : B.card ≤ f := by omega
  have hA_ne : A.Nonempty := Finset.card_pos.mp (by omega)
  have hB_ne : B.Nonempty := Finset.card_pos.mp (by omega)
  let orderA := A.toList
  let orderB := B.toList
  have hndA : orderA.Nodup := Finset.nodup_toList A
  have hndB : orderB.Nodup := Finset.nodup_toList B
  have hmemA : ∀ p, p ∈ orderA ↔ p ∈ A := fun _ => Finset.mem_toList
  have hmemB : ∀ p, p ∈ orderB ↔ p ∈ B := fun _ => Finset.mem_toList
  have hA_eq : A = Finset.univ \ B := by ext p; simp [B]
  let r₀ := isolatedRun π (fun _ => v₀) A orderA orderB
  let r₁ := isolatedRun π (fun _ => v₁) B orderB orderA
  have hr₀ := isolatedRun_valid π (f := f) hΔ (fun _ => v₀) A orderA orderB hndA hmemA hndB
    (fun p => by simp [hmemB, B]) hB_le
  have hr₁ := isolatedRun_valid π (f := f) hΔ (fun _ => v₁) B orderB orderA hndB hmemB hndA
    (fun p => by simp [hmemA, B]) (by rw [← hA_eq]; exact hA_le)
  obtain ⟨p₀, hp₀A⟩ := hA_ne
  obtain ⟨p₁, hp₁B⟩ := hB_ne
  obtain ⟨T₀, w₀, hw₀⟩ := hres.termination r₀ hr₀.1 p₀ ((hr₀.2.2.1 p₀).mpr hp₀A)
  obtain ⟨_, rfl⟩ := hres.validity r₀ hr₀.1 T₀ p₀ w₀ hw₀
  obtain ⟨T₁, w₁, hw₁⟩ := hres.termination r₁ hr₁.1 p₁ ((hr₁.2.2.1 p₁).mpr hp₁B)
  obtain ⟨_, rfl⟩ := hres.validity r₁ hr₁.1 T₁ p₁ w₁ hw₁
  let T := max T₀ T₁ + 1
  let inpH : P → V := fun p => if p ∈ A then v₀ else v₁
  let rH := splitHybridRun π inpH A B orderA orderB T
  obtain ⟨hrH_valid, hrH_cr, hrH_lu⟩ := splitHybridRun_valid π (f := f) hΔ inpH A B hdisj hAB_union
    orderA orderB hndA hmemA hndB hmemB T
  have hagree_lt : ∀ t, t < T →
      AliveAgree A (r₀.stateAfter π t) (rH.stateAfter π t) ∧
      AliveAgree B (r₁.stateAfter π t) (rH.stateAfter π t) := by
    intro t
    induction t with
    | zero =>
      intro _
      have hcr0 := crashList_enabled π 0 (π.initState (fun _ => v₀)) orderB hndB (by simp)
      have hcr1 := crashList_enabled π 0 (π.initState (fun _ => v₁)) orderA hndA (by simp)
      have hag0A : AliveAgree A
          (π.stepList 0 (π.initState (fun _ => v₀)) (crashList orderB)) (π.initState inpH) := {
        proc_eq := fun p hp => by rw [hcr0.2.2.1]; simp [inpH, hp]
        decs_eq := fun _ _ => by rw [hcr0.2.2.2.2.2]; rfl
        pending_eq := by
          rw [pendingAlivePkts_eq, pendingAlivePkts_eq, pendingAliveIds_eq, pendingAliveIds_eq,
            hcr0.2.2.2.1]; rfl
        crashed_disj₁ := fun p hp => by rw [hcr0.2.1]; simp [hmemB, B, hp]
        crashed_disj₂ := fun _ _ => by simp }
      have hag0A' := tickAlive_agree π A 0 orderA (fun p hp => (hmemA p).mp hp) hag0A
        (by rw [hcr0.2.2.2.2.1]; simp) (by simp)
      have htkA0 := tickList_enabled π 0 (π.initState inpH) orderA (by simp)
      have hlt_A := stepList_delivered_lt π 0 htkA0.1 (by simp)
      have htkB0 := tickList_enabled π 0 _ orderB (fun _ _ => by rw [htkA0.2.1]; simp)
      have hkeepA := stepList_outside_preserves π A 0 _ (orderB.map TaskAction.tick) htkB0.1 hlt_A
        (fun a ha => by
          obtain ⟨q, hq, rfl⟩ := List.mem_map.mp ha
          exact Finset.disjoint_right.mp hdisj ((hmemB q).mp hq))
      have hr0_0 : r₀.stateAfter π 0 = π.stepList 0
          (π.stepList 0 (π.initState (fun _ => v₀)) (crashList orderB))
          (orderA.map TaskAction.tick) := by
        change π.stepList 0 _ (crashList orderB ++ orderA.map TaskAction.tick) = _
        exact TaskProtocol.stepList_append _ _ _ _ _
      have hrH_0 : rH.stateAfter π 0 = π.stepList 0
          (π.stepList 0 (π.initState inpH) (orderA.map TaskAction.tick))
          (orderB.map TaskAction.tick) := by
        change π.stepList 0 _ (orderA.map TaskAction.tick ++ orderB.map TaskAction.tick) = _
        exact TaskProtocol.stepList_append _ _ _ _ _
      have hresA : AliveAgree A (r₀.stateAfter π 0) (rH.stateAfter π 0) := by
        rw [hr0_0, hrH_0]
        exact {
          proc_eq := fun p hp => (hag0A'.proc_eq p hp).trans (hkeepA.1 p hp).symm
          decs_eq := fun p hp => (hag0A'.decs_eq p hp).trans (hkeepA.2.1 p hp).symm
          pending_eq := hag0A'.pending_eq.trans hkeepA.2.2.symm
          crashed_disj₁ := hag0A'.crashed_disj₁
          crashed_disj₂ := fun p hp => by rw [htkB0.2.1]; exact hag0A'.crashed_disj₂ p hp }
      have hkeepB0 := stepList_outside_preserves π B 0 (π.initState inpH)
        (orderA.map TaskAction.tick) htkA0.1 (by simp) (fun a ha => by
          obtain ⟨q, hq, rfl⟩ := List.mem_map.mp ha
          exact Finset.disjoint_left.mp hdisj ((hmemA q).mp hq))
      have hag0B : AliveAgree B
          (π.stepList 0 (π.initState (fun _ => v₁)) (crashList orderA))
          (π.stepList 0 (π.initState inpH) (orderA.map TaskAction.tick)) := {
        proc_eq := fun p hp => by
          rw [hcr1.2.2.1, hkeepB0.1 p hp]
          simp [inpH, Finset.disjoint_right.mp hdisj hp]
        decs_eq := fun p hp => by rw [hcr1.2.2.2.2.2, hkeepB0.2.1 p hp]; rfl
        pending_eq := by
          rw [hkeepB0.2.2, pendingAlivePkts_eq, pendingAlivePkts_eq, pendingAliveIds_eq,
            pendingAliveIds_eq, hcr1.2.2.2.1]; rfl
        crashed_disj₁ := fun p hp => by
          rw [hcr1.2.1]; simp [hmemA, Finset.disjoint_right.mp hdisj hp]
        crashed_disj₂ := fun _ _ => by rw [htkA0.2.1]; simp }
      have hag0B' := tickAlive_agree π B 0 orderB (fun p hp => (hmemB p).mp hp) hag0B
        (by rw [hcr1.2.2.2.2.1]; simp) hlt_A
      have hr1_0 : r₁.stateAfter π 0 = π.stepList 0
          (π.stepList 0 (π.initState (fun _ => v₁)) (crashList orderA))
          (orderB.map TaskAction.tick) := by
        change π.stepList 0 _ (crashList orderA ++ orderB.map TaskAction.tick) = _
        exact TaskProtocol.stepList_append _ _ _ _ _
      exact ⟨hresA, by rw [hr1_0, hrH_0]; exact hag0B'⟩
    | succ k ih =>
      intro hkT
      obtain ⟨hagA, hagB⟩ := ih (by omega)
      have hevH : rH.events (k + 1) =
          canonicalSyncEvents A orderA (rH.stateBefore π (k + 1)) ++
          canonicalSyncEvents B orderB (rH.stateBefore π (k + 1)) := by
        change (splitHybridRec π inpH A B orderA orderB T (k + 1)).2 = _
        rw [splitHybridRun_stateBefore]
        dsimp only [splitHybridRec]
        simp [hkT]
      have hev0 : r₀.events (k + 1) = canonicalSyncEvents A orderA (r₀.stateBefore π (k + 1)) := by
        change (isolatedRec π (fun _ => v₀) A orderA orderB (k + 1)).2 = _
        rw [isolatedRun_stateBefore]; rfl
      have hev1 : r₁.events (k + 1) = canonicalSyncEvents B orderB (r₁.stateBefore π (k + 1)) := by
        change (isolatedRec π (fun _ => v₁) B orderB orderA (k + 1)).2 = _
        rw [isolatedRun_stateBefore]; rfl
      set sH := rH.stateBefore π (k + 1)
      set sH1 := π.stepList (k + 1) sH (canonicalSyncEvents A orderA sH)
      have hlu0 := hr₀.2.2.2 (k + 1)
      have hlu1 := hr₁.2.2.2 (k + 1)
      have hluH := hrH_lu (k + 1)
      have hcanA := canonicalSyncEvents_valid π A orderA hndA hmemA (k + 1) sH
        (fun _ _ => by rw [show sH = rH.stateAfter π k from rfl, hrH_cr k]; simp)
      have hstepA := canonicalSyncEvents_agree π A orderA (fun p hp => (hmemA p).mp hp) (k + 1)
        hagA hlu0 hluH
      have hkeepB := stepList_outside_preserves π B (k + 1) sH (canonicalSyncEvents A orderA sH)
        hcanA.1 hluH (fun a ha => by
          rcases List.mem_append.mp ha with h1 | h2
          · obtain ⟨id, hid, rfl⟩ := List.mem_map.mp h1
            obtain ⟨pkt, hg, _, _, hd⟩ := mem_pendingAliveIds_iff.mp hid
            exact ⟨pkt, hg, Finset.disjoint_left.mp hdisj hd⟩
          · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp h2
            exact Finset.disjoint_left.mp hdisj ((hmemA q).mp hq))
      have hpendB_ids :=
        pendingAliveIds_unchanged_by_disjoint_sync π A B hdisj orderA hmemA (k + 1) sH
      have hcanB_eq : canonicalSyncEvents B orderB sH = canonicalSyncEvents B orderB sH1 :=
        congrArg (fun ids => ids.map TaskAction.deliver ++ orderB.map TaskAction.tick)
          hpendB_ids.symm
      have hluH1 := stepList_delivered_lt π (k + 1) hcanA.1 hluH
      have hcanB := canonicalSyncEvents_valid π B orderB hndB hmemB (k + 1) sH1
        (fun _ _ => by rw [hcanA.2.1, show sH = rH.stateAfter π k from rfl, hrH_cr k]; simp)
      have hagB1 : AliveAgree B (r₁.stateBefore π (k + 1)) sH1 := {
        proc_eq := fun p hp => (hagB.proc_eq p hp).trans (hkeepB.1 p hp).symm
        decs_eq := fun p hp => (hagB.decs_eq p hp).trans (hkeepB.2.1 p hp).symm
        pending_eq := hagB.pending_eq.trans hkeepB.2.2.symm
        crashed_disj₁ := hagB.crashed_disj₁
        crashed_disj₂ := fun p hp => by rw [hcanA.2.1]; exact hagB.crashed_disj₂ p hp }
      have hstepB := canonicalSyncEvents_agree π B orderB (fun p hp => (hmemB p).mp hp) (k + 1)
        hagB1 hlu1 hluH1
      have hkeepA := stepList_outside_preserves π A (k + 1) sH1 (canonicalSyncEvents B orderB sH1)
        hcanB.1 hluH1 (fun a ha => by
          rcases List.mem_append.mp ha with h1 | h2
          · obtain ⟨id, hid, rfl⟩ := List.mem_map.mp h1
            obtain ⟨pkt, hg, _, _, hd⟩ := mem_pendingAliveIds_iff.mp hid
            exact ⟨pkt, hg, Finset.disjoint_right.mp hdisj hd⟩
          · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp h2
            exact Finset.disjoint_right.mp hdisj ((hmemB q).mp hq))
      refine ⟨?_, ?_⟩
      · rw [TaskRun.stateAfter_eq, TaskRun.stateAfter_eq, hev0, hevH, TaskProtocol.stepList_append,
          hcanB_eq]
        exact {
          proc_eq := fun p hp => (hstepA.proc_eq p hp).trans (hkeepA.1 p hp).symm
          decs_eq := fun p hp => (hstepA.decs_eq p hp).trans (hkeepA.2.1 p hp).symm
          pending_eq := hstepA.pending_eq.trans hkeepA.2.2.symm
          crashed_disj₁ := hstepA.crashed_disj₁
          crashed_disj₂ := fun p hp => by rw [hcanB.2.1]; exact hstepA.crashed_disj₂ p hp }
      · rw [TaskRun.stateAfter_eq, TaskRun.stateAfter_eq, hev1, hevH, TaskProtocol.stepList_append,
          hcanB_eq]
        exact hstepB
  have hdec0_H : (p₀, v₀) ∈ (rH.stateAfter π T₀).decisions := by
    rw [← mem_decsBy_iff, ← (hagree_lt T₀ (by omega)).1.decs_eq p₀ hp₀A, mem_decsBy_iff]
    exact hw₀
  have hdec1_H : (p₁, v₁) ∈ (rH.stateAfter π T₁).decisions := by
    rw [← mem_decsBy_iff, ← (hagree_lt T₁ (by omega)).2.decs_eq p₁ hp₁B, mem_decsBy_iff]
    exact hw₁
  have hdec0_T : (p₀, v₀) ∈ (rH.stateAfter π T).decisions :=
    (TaskRun.stateBefore_decisions_prefix_mono π rH (by omega : T₀ + 1 ≤ T + 1)).subset hdec0_H
  have hdec1_T : (p₁, v₁) ∈ (rH.stateAfter π T).decisions :=
    (TaskRun.stateBefore_decisions_prefix_mono π rH (by omega : T₁ + 1 ≤ T + 1)).subset hdec1_H
  exact hne (hres.agreement rH hrH_valid T p₀ p₁ v₀ v₁ hdec0_T hdec1_T)

end Papers.arxiv_2505_03627
