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

public import Papers.arxiv_2505_03627.ObjectReplay
import Mathlib.Data.Finset.Card

/-!
# DLS `2f + 1` Lower Bound for Consensus Objects

Formalizes the classical Dwork–Lynch–Stockmeyer `n ≥ 2f + 1` lower bound for partially
synchronous consensus atomic objects cited in Appendix B.2 (`main.tex:662`) of Ryabinin, Gotsman,
and Sutra, *Revisiting Lower Bounds for Two-Step Consensus* (`arXiv:2505.03627`).

## Main results

* `object_resilient_card_ge`: any `f`-resilient consensus object protocol over a nontrivial value
  domain with `2 ≤ |Π|` requires `2f + 1 ≤ |Π|`.
-/

public section

namespace Papers.arxiv_2505_03627

/-! ### DLS `n ≥ 2f + 1` Lower Bound for Consensus Objects (`main.tex:662`) -/

private def objIsolatedRec {P V S M : Type*} [DecidableEq P]
    (π : ObjectProtocol P V S M) (p₀ : P) (v₀ : V) (Alive : Finset P)
    (aliveOrder crashOrder : List P) : ℕ → ObjectState P S M V × List (ObjectAction P V)
  | 0 =>
    (π.initState, objCrashList crashOrder ++ [.propose p₀ v₀] ++ aliveOrder.map ObjectAction.tick)
  | t + 1 =>
    let prev := objIsolatedRec π p₀ v₀ Alive aliveOrder crashOrder t
    let s' := π.stepList t prev.1 prev.2
    (s', canonicalObjSyncEvents Alive aliveOrder s')

private def objIsolatedRun {P V S M : Type*} [DecidableEq P]
    (π : ObjectProtocol P V S M) (p₀ : P) (v₀ : V) (Alive : Finset P)
    (aliveOrder crashOrder : List P) : ObjectRun P V where
  events t := (objIsolatedRec π p₀ v₀ Alive aliveOrder crashOrder t).2

private theorem objIsolatedRun_stateBefore {P V S M : Type*} [DecidableEq P]
    (π : ObjectProtocol P V S M) (p₀ : P) (v₀ : V) (Alive : Finset P)
    (aliveOrder crashOrder : List P) (t : ℕ) :
    (objIsolatedRun π p₀ v₀ Alive aliveOrder crashOrder).stateBefore π t =
      (objIsolatedRec π p₀ v₀ Alive aliveOrder crashOrder t).1 := by
  induction t with
  | zero => rfl
  | succ k ih => rw [ObjectRun.stateBefore_succ, ih]; rfl

private theorem objIsolatedRun_valid {P V S M : Type*} [Fintype P] [DecidableEq P]
    (π : ObjectProtocol P V S M) {Δ f : ℕ} (hΔ : 0 < Δ) (p₀ : P) (v₀ : V)
    (Alive : Finset P) (hp₀A : p₀ ∈ Alive) (aliveOrder crashOrder : List P)
    (hndA : aliveOrder.Nodup) (hmemA : ∀ p, p ∈ aliveOrder ↔ p ∈ Alive)
    (hndC : crashOrder.Nodup) (hmemC : ∀ p, p ∈ crashOrder ↔ p ∉ Alive)
    (hf : (Finset.univ \ Alive).card ≤ f) :
    let r := objIsolatedRun π p₀ v₀ Alive aliveOrder crashOrder
    r.Valid π Δ f ∧
    (∀ t, (r.stateAfter π t).crashed = Finset.univ \ Alive) ∧
    (∀ p, p ∈ r.Correct π ↔ p ∈ Alive) ∧
    (∀ t, ∀ id ∈ (r.stateBefore π t).delivered, id < (r.stateBefore π t).sent.length) ∧
    (∀ t q w, (r.stateAfter π t).proposed q = some w → q = p₀ ∧ w = v₀) ∧
    (r.stateAfter π 0).proposed p₀ = some v₀ := by
  intro r
  have hC_eq : crashOrder.toFinset = Finset.univ \ Alive := by ext p; simp [hmemC]
  have hstep : ∀ t,
      π.ListEnabled t (r.stateBefore π t) (r.events t) ∧
      (r.stateAfter π t).crashed = Finset.univ \ Alive ∧
      (∀ p, (r.events t).countP (ObjectAction.isTick p) ≤ 1) ∧
      (∀ p ∈ Alive, .tick p ∈ r.events t) ∧
      (∀ id ∈ (r.stateBefore π t).delivered, id < (r.stateBefore π t).sent.length) ∧
      (∀ q, (r.stateAfter π t).proposed q = if q = p₀ then some v₀ else none) := by
    intro t
    induction t with
    | zero =>
      have hcr := obj_crashList_enabled π (V := V) 0 π.initState crashOrder hndC (by simp)
      set s1 := π.stepList 0 π.initState (objCrashList (V := V) crashOrder)
      have hp0_en : s1.ActionEnabled (.propose p₀ v₀) :=
        ⟨by rw [hcr.2.1, hC_eq]; simp [hp₀A],
         by rw [hcr.2.2.2.2.2.1]; rfl⟩
      set s2 := π.stepAction 0 s1 (.propose p₀ v₀)
      have hs2_cr : s2.crashed = Finset.univ \ Alive := by
        dsimp only [s2]
        rw [ObjectProtocol.stepAction_propose, ObjectState.applyOut_crashed, hcr.2.1, hC_eq]
        simp
      have htk := obj_tickList_enabled π 0 s2 aliveOrder (fun p hp => by
        rw [hs2_cr]; simp [(hmemA p).mp hp])
      refine ⟨?_, ?_, ?_, ?_, by simp [ObjectRun.stateBefore_zero], ?_⟩
      · change π.ListEnabled 0 π.initState
          (objCrashList crashOrder ++ [.propose p₀ v₀] ++ aliveOrder.map ObjectAction.tick)
        rw [ObjectProtocol.listEnabled_append, ObjectProtocol.listEnabled_append]
        refine ⟨⟨hcr.1, hp0_en, trivial⟩, ?_⟩
        simpa [ObjectProtocol.stepList_append, ObjectProtocol.stepList_cons,
          ObjectProtocol.stepList_nil, s2, s1] using htk.1
      · change (π.stepList 0 π.initState
          (objCrashList crashOrder ++ [.propose p₀ v₀] ++ aliveOrder.map ObjectAction.tick)).crashed
          = _
        rw [ObjectProtocol.stepList_append, ObjectProtocol.stepList_append,
          ObjectProtocol.stepList_cons, ObjectProtocol.stepList_nil, htk.2.1, hs2_cr]
      · intro p
        change (objCrashList crashOrder ++ [ObjectAction.propose p₀ v₀] ++
          aliveOrder.map ObjectAction.tick).countP (ObjectAction.isTick p) ≤ 1
        rw [List.countP_append, List.countP_append]
        have h1 : (objCrashList (V := V) crashOrder).countP (ObjectAction.isTick p) = 0 := by
          rw [List.countP_eq_zero]; intro a ha; obtain ⟨_, _, rfl⟩ := List.mem_map.mp ha
          simp [ObjectAction.isTick_crash]
        have h2 : ([ObjectAction.propose p₀ v₀]).countP (ObjectAction.isTick p) = 0 := rfl
        rw [h1, h2, Nat.zero_add]
        exact countP_isTick_map_tick_le_one hndA p
      · intro p hp
        exact List.mem_append_right _ (List.mem_map.mpr ⟨p, (hmemA p).mpr hp, rfl⟩)
      · intro q
        change (π.stepList 0 π.initState
          (objCrashList crashOrder ++ [.propose p₀ v₀] ++
            aliveOrder.map ObjectAction.tick)).proposed q = _
        rw [ObjectProtocol.stepList_append, ObjectProtocol.stepList_append,
          ObjectProtocol.stepList_cons, ObjectProtocol.stepList_nil, htk.2.2.2]
        dsimp only [s2]
        rw [ObjectProtocol.stepAction_propose, ObjectState.applyOut_proposed, hcr.2.2.2.2.2.1]
        rfl
    | succ k ih =>
      have hdisj : ∀ p ∈ Alive, p ∉ (r.stateBefore π (k + 1)).crashed := by
        intro p hp; rw [show r.stateBefore π (k + 1) = r.stateAfter π k from rfl, ih.2.1]
        simp [hp]
      have hcan := obj_canonicalSyncEvents_valid π Alive aliveOrder hndA hmemA (k + 1)
        (r.stateBefore π (k + 1)) hdisj
      have hev : r.events (k + 1) =
          canonicalObjSyncEvents Alive aliveOrder (r.stateBefore π (k + 1)) := by
        change (objIsolatedRec π p₀ v₀ Alive aliveOrder crashOrder (k + 1)).2 = _
        rw [objIsolatedRun_stateBefore]; rfl
      have hprop_keep : ∀ (acts : List (ObjectAction P V)) (u : ObjectState P S M V),
          (∀ p w, .propose p w ∉ acts) → (π.stepList (k + 1) u acts).proposed = u.proposed := by
        intro acts
        induction acts with
        | nil => intro u _; rfl
        | cons a rest iha =>
          intro u hnp
          cases a with
          | propose p w => exact False.elim (hnp p w List.mem_cons_self)
          | tick _ | crash _ =>
            exact iha _ (fun p w hm => hnp p w (List.mem_cons_of_mem _ hm))
          | deliver id =>
            rw [ObjectProtocol.stepList_cons,
              iha _ (fun p w hm => hnp p w (List.mem_cons_of_mem _ hm))]
            cases h0 : u.sent[id]? with
            | none => rw [ObjectProtocol.stepAction_deliver_none π h0]
            | some pkt => rw [ObjectProtocol.stepAction_deliver_some π h0]; rfl
      refine ⟨hev ▸ hcan.1, ?_, hev ▸ hcan.2.2.2.1, hev ▸ hcan.2.2.2.2,
        obj_stepList_delivered_lt π k ih.1 ih.2.2.2.2.1, ?_⟩
      · rw [ObjectRun.stateAfter_eq, hev, hcan.2.1]; exact ih.2.1
      · intro q
        rw [ObjectRun.stateAfter_eq, hev, hprop_keep _ _ (fun p w hm => by
          rcases List.mem_append.mp hm with h1 | h2
          · obtain ⟨_, _, h⟩ := List.mem_map.mp h1; cases h
          · obtain ⟨_, _, h⟩ := List.mem_map.mp h2; cases h)]
        exact ih.2.2.2.2.2 q
  have hcorr : ∀ p, p ∈ r.Correct π ↔ p ∈ Alive := by
    intro p; rw [ObjectRun.mem_correct_iff]
    simp only [(hstep _).2.1, Finset.mem_sdiff, Finset.mem_univ, true_and, not_not]
    exact ⟨fun h => h 0, fun hp _ => hp⟩
  have hfault : ∀ p, p ∈ r.Faulty π ↔ p ∈ Finset.univ \ Alive := by
    intro p; rw [← not_iff_not, ObjectRun.not_mem_faulty_iff_mem_correct, hcorr p]; simp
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
        obj_sent_before_of_sendTime_lt π t (r.stateBefore π t) (r.events t) hget (by omega)
      obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt ht_pos)
      have hdisj : ∀ p ∈ Alive, p ∉ (r.stateBefore π (k + 1)).crashed := by
        intro p hp; rw [show r.stateBefore π (k + 1) = r.stateAfter π k from rfl, (hstep k).2.1]
        simp [hp]
      have hcan := obj_canonicalSyncEvents_valid π Alive aliveOrder hndA hmemA (k + 1)
        (r.stateBefore π (k + 1)) hdisj
      have hev : r.events (k + 1) =
          canonicalObjSyncEvents Alive aliveOrder (r.stateBefore π (k + 1)) := by
        change (objIsolatedRec π p₀ v₀ Alive aliveOrder crashOrder (k + 1)).2 = _
        rw [objIsolatedRun_stateBefore]; rfl
      rw [ObjectRun.stateAfter_eq, hev]
      exact hcan.2.2.1 id pkt hsent_before hsrcA hdestA⟩ },
    fun t => (hstep t).2.1, hcorr, fun t => (hstep t).2.2.2.2.1,
    fun t q w hq => by
      rw [(hstep t).2.2.2.2.2 q] at hq
      by_cases hqp : q = p₀
      · simp only [hqp, ↓reduceIte, Option.some.injEq] at hq; exact ⟨hqp, hq.symm⟩
      · simp [hqp] at hq,
    by rw [(hstep 0).2.2.2.2.2 p₀]; simp⟩

private def objSplitHybridRec {P V S M : Type*} [DecidableEq P]
    (π : ObjectProtocol P V S M) (p₀ p₁ : P) (v₀ v₁ : V) (A B : Finset P)
    (orderA orderB : List P) (T : ℕ) : ℕ → ObjectState P S M V × List (ObjectAction P V)
  | 0 => (π.initState, [.propose p₀ v₀] ++ orderA.map ObjectAction.tick ++
      [.propose p₁ v₁] ++ orderB.map ObjectAction.tick)
  | t + 1 =>
    let prev := objSplitHybridRec π p₀ p₁ v₀ v₁ A B orderA orderB T t
    let s' := π.stepList t prev.1 prev.2
    let acts :=
      if t + 1 < T then
        canonicalObjSyncEvents A orderA s' ++ canonicalObjSyncEvents B orderB s'
      else
        canonicalObjSyncEvents (A ∪ B) (orderA ++ orderB) s'
    (s', acts)

private def objSplitHybridRun {P V S M : Type*} [DecidableEq P]
    (π : ObjectProtocol P V S M) (p₀ p₁ : P) (v₀ v₁ : V) (A B : Finset P)
    (orderA orderB : List P) (T : ℕ) : ObjectRun P V where
  events t := (objSplitHybridRec π p₀ p₁ v₀ v₁ A B orderA orderB T t).2

private theorem objSplitHybridRun_stateBefore {P V S M : Type*} [DecidableEq P]
    (π : ObjectProtocol P V S M) (p₀ p₁ : P) (v₀ v₁ : V) (A B : Finset P)
    (orderA orderB : List P) (T t : ℕ) :
    (objSplitHybridRun π p₀ p₁ v₀ v₁ A B orderA orderB T).stateBefore π t =
      (objSplitHybridRec π p₀ p₁ v₀ v₁ A B orderA orderB T t).1 := by
  induction t with
  | zero => rfl
  | succ k ih => rw [ObjectRun.stateBefore_succ, ih]; rfl

private theorem objPendingAliveIds_unchanged_by_disjoint_sync {P V S M : Type*} [DecidableEq P]
    (π : ObjectProtocol P V S M) (A B : Finset P) (hdisj : Disjoint A B)
    (orderA : List P) (hmemA : ∀ p, p ∈ orderA ↔ p ∈ A)
    (t : ℕ) (s : ObjectState P S M V) :
    objPendingAliveIds (π.stepList t s (canonicalObjSyncEvents A orderA s)) B =
      objPendingAliveIds s B := by
  have hgo : ∀ (acts : List (ObjectAction P V)) (u : ObjectState P S M V),
      (∀ a ∈ acts, (∃ p ∈ A, a = .tick p) ∨
        (∃ id pkt, a = .deliver id ∧ u.sent[id]? = some pkt ∧
          pkt.pkt.src ∈ A ∧ pkt.pkt.dest ∈ A)) →
      objPendingAliveIds (π.stepList t u acts) B = objPendingAliveIds u B := by
    intro acts
    induction acts with
    | nil => intro u _; rfl
    | cons a rest ih =>
      intro u ha
      have h1 : objPendingAliveIds (π.stepAction t u a) B = objPendingAliveIds u B := by
        rcases ha a List.mem_cons_self with ⟨p, hpA, rfl⟩ | ⟨id₀, pkt₀, rfl, hget₀, hsrcA, hdestA⟩
        · have hp_notB : p ∉ B := Finset.disjoint_left.mp hdisj hpA
          let out := π.onTick p t (u.proc p)
          rw [objPendingAliveIds_eq, ObjectProtocol.stepAction_tick, ObjectState.applyOut_sent,
            ObjectState.applyOut_delivered]
          rw [List.length_append, List.range_add, ← List.range'_eq_map_range, List.filter_append]
          have hleft : (List.range u.sent.length).filter (fun id =>
              match (u.sent ++ mkTimedPackets p t out.outgoing)[id]? with
              | some pkt => decide (id ∉ u.delivered ∧ pkt.pkt.src ∈ B ∧ pkt.pkt.dest ∈ B)
              | none => false) = objPendingAliveIds u B := by
            rw [objPendingAliveIds_eq]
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
              obtain ⟨_, _, rfl⟩ := List.mem_map.mp (List.mem_of_getElem? hg)
              simp [hp_notB]
          exact (congrArg₂ (· ++ ·) hleft hright).trans (List.append_nil _)
        · have hsrc_notB : pkt₀.pkt.src ∉ B := Finset.disjoint_left.mp hdisj hsrcA
          have hdest_notB : pkt₀.pkt.dest ∉ B := Finset.disjoint_left.mp hdisj hdestA
          let out := π.onRecv pkt₀.pkt.dest t pkt₀.pkt.src pkt₀.pkt.body (u.proc pkt₀.pkt.dest)
          rw [objPendingAliveIds_eq, ObjectProtocol.stepAction_deliver_some π hget₀,
            ObjectState.applyOut_sent, ObjectState.applyOut_delivered]
          rw [List.length_append, List.range_add, ← List.range'_eq_map_range, List.filter_append]
          have hleft : (List.range u.sent.length).filter (fun id =>
              match (u.sent ++ mkTimedPackets pkt₀.pkt.dest t out.outgoing)[id]? with
              | some pkt =>
                decide (id ∉ insert id₀ u.delivered ∧ pkt.pkt.src ∈ B ∧ pkt.pkt.dest ∈ B)
              | none => false) = objPendingAliveIds u B := by
            rw [objPendingAliveIds_eq]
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
              obtain ⟨_, _, rfl⟩ := List.mem_map.mp (List.mem_of_getElem? hg)
              simp [hdest_notB]
          exact (congrArg₂ (· ++ ·) hleft hright).trans (List.append_nil _)
      rw [ObjectProtocol.stepList_cons, ih (π.stepAction t u a) (fun b hb => by
        rcases ha b (List.mem_cons_of_mem a hb) with h | ⟨id, pkt, rfl, hg, hs, hd⟩
        · exact Or.inl h
        · exact Or.inr ⟨id, pkt, rfl,
            list_prefix_getElem?_eq_some (π.stepAction_sent_prefix t u a) hg, hs, hd⟩), h1]
  exact hgo (canonicalObjSyncEvents A orderA s) s fun a ha => by
    rcases List.mem_append.mp ha with h1 | h2
    · obtain ⟨id, hid, rfl⟩ := List.mem_map.mp h1
      obtain ⟨pkt, hg, _, hs, hd⟩ := mem_objPendingAliveIds_iff.mp hid
      exact Or.inr ⟨id, pkt, rfl, hg, hs, hd⟩
    · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp h2
      exact Or.inl ⟨p, (hmemA p).mp hp, rfl⟩

private theorem objSplitHybridRun_valid {P V S M : Type*} [Fintype P] [DecidableEq P]
    (π : ObjectProtocol P V S M) {Δ f : ℕ} (hΔ : 0 < Δ)
    (p₀ p₁ : P) (hp0_ne_p1 : p₀ ≠ p₁) (v₀ v₁ : V)
    (A B : Finset P) (hdisj : Disjoint A B) (hAB_union : A ∪ B = Finset.univ)
    (orderA orderB : List P)
    (hndA : orderA.Nodup) (hmemA : ∀ p, p ∈ orderA ↔ p ∈ A)
    (hndB : orderB.Nodup) (hmemB : ∀ p, p ∈ orderB ↔ p ∈ B) (T : ℕ) :
    let rH := objSplitHybridRun π p₀ p₁ v₀ v₁ A B orderA orderB T
    rH.Valid π Δ f ∧
    (∀ t, (rH.stateAfter π t).crashed = ∅) ∧
    (∀ t id, id ∈ (rH.stateBefore π t).delivered → id < (rH.stateBefore π t).sent.length) := by
  intro rH
  have hndAB : (orderA ++ orderB).Nodup := by
    rw [List.nodup_append]
    exact ⟨hndA, hndB, fun x hxA y hyB hxy =>
      Finset.disjoint_left.mp hdisj ((hmemA x).mp hxA) (hxy ▸ (hmemB y).mp hyB)⟩
  have hmemAB : ∀ p, p ∈ orderA ++ orderB ↔ p ∈ A ∪ B := by intro p; simp [hmemA, hmemB]
  have hrH_step : ∀ t,
      π.ListEnabled t (rH.stateBefore π t) (rH.events t) ∧
      (rH.stateAfter π t).crashed = ∅ ∧
      (∀ p, (rH.events t).countP (ObjectAction.isTick p) ≤ 1) ∧
      (∀ p, .tick p ∈ rH.events t) ∧
      (∀ id ∈ (rH.stateBefore π t).delivered, id < (rH.stateBefore π t).sent.length) := by
    intro t
    induction t with
    | zero =>
      set s1 := π.stepAction 0 π.initState (.propose p₀ v₀)
      have htkA := obj_tickList_enabled π 0 s1 orderA
        (by simp [s1, ObjectProtocol.stepAction_propose])
      set s2 := π.stepList 0 s1 (orderA.map ObjectAction.tick)
      have hs2_cr : s2.crashed = ∅ := htkA.2.1
      have hs2_p1 : s2.proposed p₁ = none := by
        rw [htkA.2.2.2]; simp [s1, ObjectProtocol.stepAction_propose, Ne.symm hp0_ne_p1]
      set s3 := π.stepAction 0 s2 (.propose p₁ v₁)
      have hs3_cr : s3.crashed = ∅ := hs2_cr
      have htkB := obj_tickList_enabled π 0 s3 orderB (by simp [hs3_cr])
      refine ⟨?_, ?_, ?_, ?_, by simp [ObjectRun.stateBefore_zero]⟩
      · change π.ListEnabled 0 π.initState
          ([.propose p₀ v₀] ++ orderA.map ObjectAction.tick ++
            [.propose p₁ v₁] ++ orderB.map ObjectAction.tick)
        rw [ObjectProtocol.listEnabled_append, ObjectProtocol.listEnabled_append,
          ObjectProtocol.listEnabled_append]
        refine ⟨⟨⟨⟨⟨by simp, rfl⟩, trivial⟩, ?_⟩, ?_⟩, ?_⟩
        · simpa [ObjectProtocol.stepList_cons, ObjectProtocol.stepList_nil, s1] using htkA.1
        · simpa [ObjectProtocol.stepList_append, ObjectProtocol.stepList_cons,
            ObjectProtocol.stepList_nil, s2, s1] using
            (show π.ListEnabled 0 s2 [.propose p₁ v₁] from ⟨⟨by simp [hs2_cr], hs2_p1⟩, trivial⟩)
        · simpa [ObjectProtocol.stepList_append, ObjectProtocol.stepList_cons,
            ObjectProtocol.stepList_nil, s3, s2, s1] using htkB.1
      · change (π.stepList 0 π.initState
          ([.propose p₀ v₀] ++ orderA.map ObjectAction.tick ++
            [.propose p₁ v₁] ++ orderB.map ObjectAction.tick)).crashed = ∅
        rw [ObjectProtocol.stepList_append, ObjectProtocol.stepList_append,
          ObjectProtocol.stepList_append, ObjectProtocol.stepList_cons, ObjectProtocol.stepList_nil,
          ObjectProtocol.stepList_cons, ObjectProtocol.stepList_nil, htkB.2.1, hs3_cr]
      · intro p
        change ([ObjectAction.propose p₀ v₀] ++ orderA.map ObjectAction.tick ++
          [ObjectAction.propose p₁ v₁] ++ orderB.map ObjectAction.tick).countP
            (ObjectAction.isTick p) ≤ 1
        rw [List.countP_append, List.countP_append, List.countP_append]
        have h1 : ([ObjectAction.propose p₀ v₀]).countP (ObjectAction.isTick p) = 0 := rfl
        have h2 : ([ObjectAction.propose p₁ v₁]).countP (ObjectAction.isTick p) = 0 := rfl
        rw [h1, h2, Nat.zero_add, Nat.add_zero, ← List.countP_append, ← List.map_append]
        exact countP_isTick_map_tick_le_one hndAB p
      · intro p
        change .tick p ∈ [.propose p₀ v₀] ++ orderA.map ObjectAction.tick ++
          [.propose p₁ v₁] ++ orderB.map ObjectAction.tick
        rcases Finset.mem_union.mp (hAB_union.symm ▸ Finset.mem_univ p) with hpA | hpB
        · exact List.mem_append_left _ (List.mem_append_left _
            (List.mem_append_right _ (List.mem_map.mpr ⟨p, (hmemA p).mpr hpA, rfl⟩)))
        · exact List.mem_append_right _ (List.mem_map.mpr ⟨p, (hmemB p).mpr hpB, rfl⟩)
    | succ k ih =>
      have hcr_before : (rH.stateBefore π (k + 1)).crashed = ∅ := ih.2.1
      have hlu_before := obj_stepList_delivered_lt π k ih.1 ih.2.2.2.2
      have hev_eq : rH.events (k + 1) =
          if k + 1 < T then
            canonicalObjSyncEvents A orderA (rH.stateBefore π (k + 1)) ++
              canonicalObjSyncEvents B orderB (rH.stateBefore π (k + 1))
          else canonicalObjSyncEvents (A ∪ B) (orderA ++ orderB) (rH.stateBefore π (k + 1)) := by
        change (objSplitHybridRec π p₀ p₁ v₀ v₁ A B orderA orderB T (k + 1)).2 = _
        rw [objSplitHybridRun_stateBefore]; rfl
      by_cases hkT : k + 1 < T
      · simp only [hkT, ↓reduceIte] at hev_eq
        set s := rH.stateBefore π (k + 1)
        have hcanA := obj_canonicalSyncEvents_valid π A orderA hndA hmemA (k + 1) s
          (fun _ _ => by simp [hcr_before])
        set s1 := π.stepList (k + 1) s (canonicalObjSyncEvents A orderA s)
        have hs1_cr : s1.crashed = ∅ := hcanA.2.1.trans hcr_before
        have hpendB :=
          objPendingAliveIds_unchanged_by_disjoint_sync π A B hdisj orderA hmemA (k + 1) s
        have hcanB := obj_canonicalSyncEvents_valid π B orderB hndB hmemB (k + 1) s1
          (fun _ _ => by simp [hs1_cr])
        have hcanB_eq : canonicalObjSyncEvents B orderB s = canonicalObjSyncEvents B orderB s1 :=
          congrArg (fun ids : List ℕ =>
              ids.map (ObjectAction.deliver (V := V)) ++ orderB.map ObjectAction.tick)
            hpendB.symm
        refine ⟨?_, ?_, ?_, ?_, hlu_before⟩
        · rw [hev_eq, ObjectProtocol.listEnabled_append, hcanB_eq]; exact ⟨hcanA.1, hcanB.1⟩
        · rw [ObjectRun.stateAfter_eq, hev_eq, ObjectProtocol.stepList_append, hcanB_eq,
            hcanB.2.1, hs1_cr]
        · intro p
          rw [hev_eq, List.countP_append, canonicalObjSyncEvents_eq, canonicalObjSyncEvents_eq,
            List.countP_append, List.countP_append]
          have hd0 : ∀ (l : List ℕ),
              (l.map (ObjectAction.deliver (P := P) (V := V))).countP
                (ObjectAction.isTick p) = 0 := by
            intro l; rw [List.countP_eq_zero]; intro a ha
            obtain ⟨_, _, rfl⟩ := List.mem_map.mp ha; simp [ObjectAction.isTick_deliver]
          rw [hd0, hd0, Nat.zero_add, Nat.zero_add, ← List.countP_append, ← List.map_append]
          exact countP_isTick_map_tick_le_one hndAB p
        · intro p
          rw [hev_eq]
          rcases Finset.mem_union.mp (hAB_union.symm ▸ Finset.mem_univ p) with hpA | hpB
          · exact List.mem_append_left _ (hcanA.2.2.2.2 p hpA)
          · exact List.mem_append_right _
              (List.mem_append_right _ (List.mem_map.mpr ⟨p, (hmemB p).mpr hpB, rfl⟩))
      · simp only [hkT, ↓reduceIte] at hev_eq
        have hcan := obj_canonicalSyncEvents_valid π (A ∪ B) (orderA ++ orderB) hndAB hmemAB
          (k + 1) (rH.stateBefore π (k + 1)) (fun _ _ => by simp [hcr_before])
        refine ⟨hev_eq ▸ hcan.1, ?_, hev_eq ▸ hcan.2.2.2.1, ?_, hlu_before⟩
        · rw [ObjectRun.stateAfter_eq, hev_eq, hcan.2.1, hcr_before]
        · intro p; rw [hev_eq]
          exact hcan.2.2.2.2 p (by rw [hAB_union]; exact Finset.mem_univ p)
  refine ⟨{
    enabled := fun t => (hrH_step t).1
    tick_nodup := fun t => (hrH_step t).2.2.1
    tick_live := fun t p _ => (hrH_step t).2.2.2.1 p
    fault_bound := ⟨∅, Nat.zero_le f, fun p hp => by
      obtain ⟨t, ht⟩ := (ObjectRun.mem_faulty_iff π rH p).mp hp
      rw [(hrH_step t).2.1] at ht; cases ht⟩
    partial_sync := ⟨T, fun t id pkt hget _ _ hle => by
      have hsent_before : (rH.stateBefore π t).sent[id]? = some pkt :=
        obj_sent_before_of_sendTime_lt π t (rH.stateBefore π t) (rH.events t) hget (by omega)
      have ht_pos : 0 < t := by omega
      obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt ht_pos)
      have hev : rH.events (k + 1) =
          canonicalObjSyncEvents (A ∪ B) (orderA ++ orderB) (rH.stateBefore π (k + 1)) := by
        change (objSplitHybridRec π p₀ p₁ v₀ v₁ A B orderA orderB T (k + 1)).2 = _
        rw [objSplitHybridRun_stateBefore]; dsimp only [objSplitHybridRec]
        simp [show ¬ (k + 1 < T) by omega]
      have hcan := obj_canonicalSyncEvents_valid π (A ∪ B) (orderA ++ orderB) hndAB hmemAB
        (k + 1) (rH.stateBefore π (k + 1)) (fun _ _ => by
          rw [show rH.stateBefore π (k + 1) = rH.stateAfter π k from rfl, (hrH_step k).2.1]; simp)
      rw [ObjectRun.stateAfter_eq, hev]
      exact hcan.2.2.1 id pkt hsent_before (by rw [hAB_union]; exact Finset.mem_univ _)
        (by rw [hAB_union]; exact Finset.mem_univ _)⟩ },
    fun t => (hrH_step t).2.1, fun t => (hrH_step t).2.2.2.2⟩

/-- **DLS Bound for Consensus Objects (`main.tex:662`)**: Every `f`-resilient partially synchronous
consensus object protocol over a nontrivial value domain with `2 ≤ |Π|` requires `2f + 1 ≤ |Π|`. -/
theorem object_resilient_card_ge {P V S M : Type*} [Fintype P] [DecidableEq P] [Nontrivial V]
    {π : ObjectProtocol P V S M} {Δ f : ℕ} (hΔ : 0 < Δ) (h2 : 2 ≤ Fintype.card P)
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
  obtain ⟨p₀, hp₀A⟩ := Finset.card_pos.mp (by omega : 0 < A.card)
  obtain ⟨p₁, hp₁B⟩ := Finset.card_pos.mp (by omega : 0 < B.card)
  have hp0_ne_p1 : p₀ ≠ p₁ := fun h => Finset.disjoint_left.mp hdisj hp₀A (h ▸ hp₁B)
  let orderA := A.toList
  let orderB := B.toList
  have hndA : orderA.Nodup := Finset.nodup_toList A
  have hndB : orderB.Nodup := Finset.nodup_toList B
  have hmemA : ∀ p, p ∈ orderA ↔ p ∈ A := fun _ => Finset.mem_toList
  have hmemB : ∀ p, p ∈ orderB ↔ p ∈ B := fun _ => Finset.mem_toList
  have hA_eq : A = Finset.univ \ B := by ext p; simp [B]
  let r₀ := objIsolatedRun π p₀ v₀ A orderA orderB
  let r₁ := objIsolatedRun π p₁ v₁ B orderB orderA
  have hr₀ := objIsolatedRun_valid π (f := f) hΔ p₀ v₀ A hp₀A orderA orderB hndA hmemA hndB
    (fun p => by simp [hmemB, B]) hB_le
  have hr₁ := objIsolatedRun_valid π (f := f) hΔ p₁ v₁ B hp₁B orderB orderA hndB hmemB hndA
    (fun p => by simp [hmemA, B]) (by rw [← hA_eq]; exact hA_le)
  obtain ⟨T₀, w₀, hw₀⟩ := hres.termination r₀ hr₀.1 p₀ 0 v₀ ((hr₀.2.2.1 p₀).mpr hp₀A) hr₀.2.2.2.2.2
  obtain ⟨q₀, hq₀⟩ := hres.validity hr₀.1 hw₀
  have hw₀_eq : w₀ = v₀ := (hr₀.2.2.2.2.1 T₀ q₀ w₀ hq₀).2
  rw [hw₀_eq] at hw₀
  obtain ⟨T₁, w₁, hw₁⟩ := hres.termination r₁ hr₁.1 p₁ 0 v₁ ((hr₁.2.2.1 p₁).mpr hp₁B) hr₁.2.2.2.2.2
  obtain ⟨q₁, hq₁⟩ := hres.validity hr₁.1 hw₁
  have hw₁_eq : w₁ = v₁ := (hr₁.2.2.2.2.1 T₁ q₁ w₁ hq₁).2
  rw [hw₁_eq] at hw₁
  let T := max T₀ T₁ + 1
  let rH := objSplitHybridRun π p₀ p₁ v₀ v₁ A B orderA orderB T
  have hrH := objSplitHybridRun_valid π (f := f) hΔ p₀ p₁ hp0_ne_p1 v₀ v₁ A B hdisj hAB_union
    orderA orderB hndA hmemA hndB hmemB T
  have hrH_valid : rH.Valid π Δ f := hrH.1
  have hrH_cr : ∀ t, (rH.stateAfter π t).crashed = ∅ := hrH.2.1
  have hrH_lu : ∀ t id, id ∈ (rH.stateBefore π t).delivered →
      id < (rH.stateBefore π t).sent.length := hrH.2.2
  have hagree_lt : ∀ t, t < T →
      ObjAliveAgree A (r₀.stateAfter π t) (rH.stateAfter π t) ∧
      ObjAliveAgree B (r₁.stateAfter π t) (rH.stateAfter π t) := by
    intro t
    induction t with
    | zero =>
      intro _
      have hcr0 := obj_crashList_enabled π (V := V) 0 π.initState orderB hndB (by simp)
      have hcr1 := obj_crashList_enabled π (V := V) 0 π.initState orderA hndA (by simp)
      have hag0A : ObjAliveAgree A
          (π.stepList 0 π.initState (objCrashList orderB)) π.initState := {
        proc_eq := fun p _ => by rw [hcr0.2.2.1]
        proposed_eq := fun p _ => by rw [hcr0.2.2.2.2.2.1]
        returned_eq := fun p _ => by rw [hcr0.2.2.2.2.2.2]
        pending_eq := by
          rw [objPendingAlivePkts_eq, objPendingAlivePkts_eq, objPendingAliveIds_eq,
            objPendingAliveIds_eq, hcr0.2.2.2.1, hcr0.2.2.2.2.1]
        crashed_disj₁ := fun p hp => by
          rw [hcr0.2.1]; simp [hmemB, B, hp]
        crashed_disj₂ := fun _ _ => by simp }
      have hag0A1 := obj_propose_agree π A 0 p₀ v₀ hp₀A hag0A
        (by rw [hcr0.2.2.2.2.1]; simp) (by simp)
      have hag0A2 := obj_tickAlive_agree π A 0 orderA (fun p hp => (hmemA p).mp hp) hag0A1
        (obj_stepAction_delivered_lt π 0
          ⟨by rw [hcr0.2.1]; simp [hmemB, B, hp₀A],
            by rw [hcr0.2.2.2.2.2.1]; rfl⟩
          (by rw [hcr0.2.2.2.2.1]; simp))
        (obj_stepAction_delivered_lt π 0 ⟨by simp, rfl⟩ (by simp))
      set sH_A := π.stepList 0 (π.stepAction 0 π.initState (.propose p₀ v₀))
        (orderA.map ObjectAction.tick)
      have hlt_A : ∀ id ∈ sH_A.delivered, id < sH_A.sent.length := by
        have htk := obj_tickList_enabled π 0 (π.stepAction 0 π.initState (.propose p₀ v₀)) orderA
          (by simp [ObjectProtocol.stepAction_propose])
        exact obj_stepList_delivered_lt π 0 htk.1 (obj_stepAction_delivered_lt π 0
          ⟨by simp, rfl⟩ (by simp))
      have hsH_A_cr : sH_A.crashed = ∅ := by
        have htk := obj_tickList_enabled π 0 (π.stepAction 0 π.initState (.propose p₀ v₀)) orderA
          (by simp [ObjectProtocol.stepAction_propose])
        exact htk.2.1
      have hsH_A_p1 : sH_A.proposed p₁ = none := by
        have htk := obj_tickList_enabled π 0 (π.stepAction 0 π.initState (.propose p₀ v₀)) orderA
          (by simp [ObjectProtocol.stepAction_propose])
        rw [htk.2.2.2]; simp [ObjectProtocol.stepAction_propose, Ne.symm hp0_ne_p1]
      have henB_tail : π.ListEnabled 0 sH_A ([.propose p₁ v₁] ++ orderB.map ObjectAction.tick) := by
        rw [ObjectProtocol.listEnabled_append]
        exact ⟨⟨⟨by simp [hsH_A_cr], hsH_A_p1⟩, trivial⟩,
          (obj_tickList_enabled π 0 (π.stepList 0 sH_A [.propose p₁ v₁]) orderB (by
            simp [ObjectProtocol.stepList_cons, ObjectProtocol.stepList_nil,
              ObjectProtocol.stepAction_propose, hsH_A_cr])).1⟩
      have hkeepA := obj_stepList_outside_preserves π A 0 sH_A
        ([.propose p₁ v₁] ++ orderB.map ObjectAction.tick) henB_tail hlt_A (fun a ha => by
          rcases List.mem_append.mp ha with h1 | h2
          · simp only [List.mem_singleton] at h1; subst h1
            exact Finset.disjoint_right.mp hdisj hp₁B
          · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp h2
            exact Finset.disjoint_right.mp hdisj ((hmemB q).mp hq))
      have hr0_0 : r₀.stateAfter π 0 =
          π.stepList 0 (π.stepAction 0 (π.stepList 0 π.initState (objCrashList orderB))
            (.propose p₀ v₀)) (orderA.map ObjectAction.tick) := by
        change π.stepList 0 π.initState
          (objCrashList orderB ++ [.propose p₀ v₀] ++ orderA.map ObjectAction.tick) = _
        rw [ObjectProtocol.stepList_append, ObjectProtocol.stepList_append,
          ObjectProtocol.stepList_cons, ObjectProtocol.stepList_nil]
      have hrH_0 : rH.stateAfter π 0 =
          π.stepList 0 sH_A ([.propose p₁ v₁] ++ orderB.map ObjectAction.tick) := by
        change π.stepList 0 π.initState
          ([.propose p₀ v₀] ++ orderA.map ObjectAction.tick ++
            [.propose p₁ v₁] ++ orderB.map ObjectAction.tick) = _
        rw [ObjectProtocol.stepList_append, ObjectProtocol.stepList_append,
          ObjectProtocol.stepList_append, ObjectProtocol.stepList_cons,
          ObjectProtocol.stepList_nil, ObjectProtocol.stepList_append,
          ObjectProtocol.stepList_cons, ObjectProtocol.stepList_nil,
          ObjectProtocol.stepList_cons, ObjectProtocol.stepList_nil]
      have hresA : ObjAliveAgree A (r₀.stateAfter π 0) (rH.stateAfter π 0) := by
        rw [hr0_0, hrH_0]
        exact {
          proc_eq := fun p hp => (hag0A2.proc_eq p hp).trans (hkeepA.1 p hp).symm
          proposed_eq := fun p hp => (hag0A2.proposed_eq p hp).trans (hkeepA.2.1 p hp).symm
          returned_eq := fun p hp => (hag0A2.returned_eq p hp).trans (hkeepA.2.2.1 p hp).symm
          pending_eq := hag0A2.pending_eq.trans hkeepA.2.2.2.symm
          crashed_disj₁ := hag0A2.crashed_disj₁
          crashed_disj₂ := fun _ _ => by rw [← hrH_0, hrH_cr 0]; simp }
      have henA_init : π.ListEnabled 0 π.initState
          ([.propose p₀ v₀] ++ orderA.map ObjectAction.tick) := by
        rw [ObjectProtocol.listEnabled_append]
        exact ⟨⟨⟨by simp, rfl⟩, trivial⟩,
          (obj_tickList_enabled π 0 (π.stepList 0 π.initState [.propose p₀ v₀]) orderA (by
            simp [ObjectProtocol.stepList_cons, ObjectProtocol.stepList_nil,
              ObjectProtocol.stepAction_propose])).1⟩
      have hkeepB0 := obj_stepList_outside_preserves π B 0 π.initState
        ([.propose p₀ v₀] ++ orderA.map ObjectAction.tick) henA_init
        (by simp) (fun a ha => by
          rcases List.mem_append.mp ha with h1 | h2
          · simp only [List.mem_singleton] at h1; subst h1
            exact Finset.disjoint_left.mp hdisj hp₀A
          · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp h2
            exact Finset.disjoint_left.mp hdisj ((hmemA q).mp hq))
      have hsH_A_eq : sH_A =
          π.stepList 0 π.initState ([.propose p₀ v₀] ++ orderA.map ObjectAction.tick) := by
        rw [ObjectProtocol.stepList_append, ObjectProtocol.stepList_cons,
          ObjectProtocol.stepList_nil]
      have hag0B : ObjAliveAgree B
          (π.stepList 0 π.initState (objCrashList orderA)) sH_A := {
        proc_eq := fun p hp => by rw [hcr1.2.2.1, hsH_A_eq, hkeepB0.1 p hp]
        proposed_eq := fun p hp => by rw [hcr1.2.2.2.2.2.1, hsH_A_eq, hkeepB0.2.1 p hp]
        returned_eq := fun p hp => by rw [hcr1.2.2.2.2.2.2, hsH_A_eq, hkeepB0.2.2.1 p hp]
        pending_eq := by
          rw [hsH_A_eq, hkeepB0.2.2.2, objPendingAlivePkts_eq, objPendingAlivePkts_eq,
            objPendingAliveIds_eq, objPendingAliveIds_eq, hcr1.2.2.2.1, hcr1.2.2.2.2.1]
        crashed_disj₁ := fun p hp => by
          rw [hcr1.2.1]; simp [hmemA, Finset.disjoint_right.mp hdisj hp]
        crashed_disj₂ := fun _ _ => by simp [hsH_A_cr] }
      have hag0B1 := obj_propose_agree π B 0 p₁ v₁ hp₁B hag0B
        (by rw [hcr1.2.2.2.2.1]; simp) hlt_A
      have hag0B2 := obj_tickAlive_agree π B 0 orderB (fun p hp => (hmemB p).mp hp) hag0B1
        (obj_stepAction_delivered_lt π 0 ⟨by rw [hcr1.2.1]; simp [hmemA,
            Finset.disjoint_right.mp hdisj hp₁B], by rw [hcr1.2.2.2.2.2.1]; rfl⟩
          (by rw [hcr1.2.2.2.2.1]; simp))
        (obj_stepAction_delivered_lt π 0 ⟨by simp [hsH_A_cr], hsH_A_p1⟩ hlt_A)
      have hr1_0 : r₁.stateAfter π 0 =
          π.stepList 0 (π.stepAction 0 (π.stepList 0 π.initState (objCrashList orderA))
            (.propose p₁ v₁)) (orderB.map ObjectAction.tick) := by
        change π.stepList 0 π.initState
          (objCrashList orderA ++ [.propose p₁ v₁] ++ orderB.map ObjectAction.tick) = _
        rw [ObjectProtocol.stepList_append, ObjectProtocol.stepList_append,
          ObjectProtocol.stepList_cons, ObjectProtocol.stepList_nil]
      have hrH_0' : rH.stateAfter π 0 =
          π.stepList 0 (π.stepAction 0 sH_A (.propose p₁ v₁)) (orderB.map ObjectAction.tick) := by
        rw [hrH_0, ObjectProtocol.stepList_append, ObjectProtocol.stepList_cons,
          ObjectProtocol.stepList_nil]
      exact ⟨hresA, by rw [hr1_0, hrH_0']; exact hag0B2⟩
    | succ k ih =>
      intro hkT
      obtain ⟨hagA, hagB⟩ := ih (by omega)
      generalize hsH_eq : rH.stateBefore π (k + 1) = sH
      have hevH : rH.events (k + 1) =
          canonicalObjSyncEvents A orderA sH ++ canonicalObjSyncEvents B orderB sH := by
        rw [← hsH_eq]
        change (objSplitHybridRec π p₀ p₁ v₀ v₁ A B orderA orderB T (k + 1)).2 = _
        rw [objSplitHybridRun_stateBefore]; dsimp only [objSplitHybridRec]; simp [hkT]
      have hev0 : r₀.events (k + 1) =
          canonicalObjSyncEvents A orderA (r₀.stateBefore π (k + 1)) := by
        change (objIsolatedRec π p₀ v₀ A orderA orderB (k + 1)).2 = _
        rw [objIsolatedRun_stateBefore]; rfl
      have hev1 : r₁.events (k + 1) =
          canonicalObjSyncEvents B orderB (r₁.stateBefore π (k + 1)) := by
        change (objIsolatedRec π p₁ v₁ B orderB orderA (k + 1)).2 = _
        rw [objIsolatedRun_stateBefore]; rfl
      have hsH_cr : sH.crashed = ∅ := by rw [← hsH_eq]; exact hrH_cr k
      have hlu0 := hr₀.2.2.2.1 (k + 1)
      have hlu1 := hr₁.2.2.2.1 (k + 1)
      have hluH : ∀ id ∈ sH.delivered, id < sH.sent.length := by rw [← hsH_eq]; exact hrH_lu (k + 1)
      have hagA' : ObjAliveAgree A (r₀.stateBefore π (k + 1)) sH := by
        rw [← hsH_eq]; exact hagA
      have hagB' : ObjAliveAgree B (r₁.stateBefore π (k + 1)) sH := by
        rw [← hsH_eq]; exact hagB
      have hcanA := obj_canonicalSyncEvents_valid π A orderA hndA hmemA (k + 1) sH
        (fun _ _ => by simp [hsH_cr])
      have hstepA := obj_canonicalSyncEvents_agree π A orderA (fun p hp => (hmemA p).mp hp)
        (k + 1) hagA' hlu0 hluH
      have hkeepB := obj_stepList_outside_preserves π B (k + 1) sH
        (canonicalObjSyncEvents A orderA sH) hcanA.1 hluH (fun a ha => by
          rcases List.mem_append.mp ha with h1 | h2
          · obtain ⟨id, hid, rfl⟩ := List.mem_map.mp h1
            obtain ⟨pkt, hg, _, _, hd⟩ := mem_objPendingAliveIds_iff.mp hid
            exact ⟨pkt, hg, Finset.disjoint_left.mp hdisj hd⟩
          · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp h2
            exact Finset.disjoint_left.mp hdisj ((hmemA q).mp hq))
      have hpendB_ids :=
        objPendingAliveIds_unchanged_by_disjoint_sync π A B hdisj orderA hmemA (k + 1) sH
      generalize hsH1_eq : π.stepList (k + 1) sH (canonicalObjSyncEvents A orderA sH) = sH1
      dsimp only at hcanA
      rw [hsH1_eq] at hcanA hstepA hkeepB hpendB_ids
      have hcanB_eq : canonicalObjSyncEvents B orderB sH = canonicalObjSyncEvents B orderB sH1 :=
        congrArg (fun ids : List ℕ =>
            ids.map (ObjectAction.deliver (V := V)) ++ orderB.map ObjectAction.tick)
          hpendB_ids.symm
      have hluH1 : ∀ id ∈ sH1.delivered, id < sH1.sent.length := by
        rw [← hsH1_eq]; exact obj_stepList_delivered_lt π (k + 1) hcanA.1 hluH
      have hcanB := obj_canonicalSyncEvents_valid π B orderB hndB hmemB (k + 1) sH1
        (fun _ _ => by rw [hcanA.2.1, hsH_cr]; simp)
      have hagB1 : ObjAliveAgree B (r₁.stateBefore π (k + 1)) sH1 := {
        proc_eq := fun p hp => (hagB'.proc_eq p hp).trans (hkeepB.1 p hp).symm
        proposed_eq := fun p hp => (hagB'.proposed_eq p hp).trans (hkeepB.2.1 p hp).symm
        returned_eq := fun p hp => (hagB'.returned_eq p hp).trans (hkeepB.2.2.1 p hp).symm
        pending_eq := hagB'.pending_eq.trans hkeepB.2.2.2.symm
        crashed_disj₁ := hagB'.crashed_disj₁
        crashed_disj₂ := fun p hp => by rw [hcanA.2.1]; exact hagB'.crashed_disj₂ p hp }
      have hstepB := obj_canonicalSyncEvents_agree π B orderB (fun p hp => (hmemB p).mp hp)
        (k + 1) hagB1 hlu1 hluH1
      have hkeepA := obj_stepList_outside_preserves π A (k + 1) sH1
        (canonicalObjSyncEvents B orderB sH1) hcanB.1 hluH1 (fun a ha => by
          rcases List.mem_append.mp ha with h1 | h2
          · obtain ⟨id, hid, rfl⟩ := List.mem_map.mp h1
            obtain ⟨pkt, hg, _, _, hd⟩ := mem_objPendingAliveIds_iff.mp hid
            exact ⟨pkt, hg, Finset.disjoint_right.mp hdisj hd⟩
          · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp h2
            exact Finset.disjoint_right.mp hdisj ((hmemB q).mp hq))
      have hrH_after : rH.stateAfter π (k + 1) =
          π.stepList (k + 1) sH1 (canonicalObjSyncEvents B orderB sH1) := by
        rw [ObjectRun.stateAfter_eq, hsH_eq, hevH, ObjectProtocol.stepList_append, hsH1_eq,
          hcanB_eq]
      refine ⟨?_, ?_⟩
      · rw [ObjectRun.stateAfter_eq, hev0, hrH_after]
        exact {
          proc_eq := fun p hp => (hstepA.proc_eq p hp).trans (hkeepA.1 p hp).symm
          proposed_eq := fun p hp => (hstepA.proposed_eq p hp).trans (hkeepA.2.1 p hp).symm
          returned_eq := fun p hp => (hstepA.returned_eq p hp).trans (hkeepA.2.2.1 p hp).symm
          pending_eq := hstepA.pending_eq.trans hkeepA.2.2.2.symm
          crashed_disj₁ := hstepA.crashed_disj₁
          crashed_disj₂ := fun p hp => by rw [hcanB.2.1]; exact hstepA.crashed_disj₂ p hp }
      · rw [ObjectRun.stateAfter_eq, hev1, hrH_after]
        exact hstepB
  have hret0_H : (rH.stateAfter π T₀).returned p₀ = some v₀ := by
    rw [← (hagree_lt T₀ (by omega)).1.returned_eq p₀ hp₀A]; exact hw₀
  have hret1_H : (rH.stateAfter π T₁).returned p₁ = some v₁ := by
    rw [← (hagree_lt T₁ (by omega)).2.returned_eq p₁ hp₁B]; exact hw₁
  have hret0_T : (rH.stateAfter π T).returned p₀ = some v₀ :=
    obj_stateBefore_returned_mono π rH (by omega : T₀ + 1 ≤ T + 1) hret0_H
  have hret1_T : (rH.stateAfter π T).returned p₁ = some v₁ :=
    obj_stateBefore_returned_mono π rH (by omega : T₁ + 1 ≤ T + 1) hret1_H
  exact hne (hres.agreement hrH_valid hret0_T hret1_T)

end Papers.arxiv_2505_03627
