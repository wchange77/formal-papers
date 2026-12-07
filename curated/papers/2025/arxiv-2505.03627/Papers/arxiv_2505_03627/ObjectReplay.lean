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

public import Papers.arxiv_2505_03627.TaskExtract
import Mathlib.Data.Finset.Card

/-!
# Replay, Indistinguishability, and DLS Bound for Consensus Objects

Provides the canonical synchronous continuation, `ObjAliveAgree` indistinguishability invariant,
monotonicity lemmas for `proposed`/`returned`, and the classical Dwork–Lynch–Stockmeyer
`2f + 1 ≤ |Π|` lower bound for consensus atomic objects (`main.tex:662`) of Ryabinin, Gotsman,
and Sutra, *Revisiting Lower Bounds for Two-Step Consensus* (`arXiv:2505.03627`).

## Main definitions

* `objPendingAliveIds`, `objPendingAlivePkts`, `canonicalObjSyncEvents`, `objCrashList`:
  canonical synchronous continuation primitives for consensus objects.
* `ObjAliveAgree`: indistinguishability invariant between two object configurations on `Alive`.

## Main results

* `obj_canonicalSyncEvents_agree`, `obj_canonicalSyncEvents_valid`: canonical synchronous object
  steps preserve `ObjAliveAgree` and satisfy enabledness and post-GST delivery.
* `obj_stepList_outside_preserves`: actions outside `A` preserve `proc`, `proposed`, `returned`,
  and `objPendingAlivePkts` on `A`.
* `object_resilient_card_ge` (DLS bound): every `f`-resilient consensus object protocol over a
  nontrivial value domain with `2 ≤ |Π|` requires `2f + 1 ≤ |Π|`.
-/

public section

namespace Papers.arxiv_2505_03627

/-! ### Per-Process Projections & Monotonicity for `ObjectState` -/

/-- `ObjectState.applyOut` at process `p` appends `mkTimedPackets p t out.outgoing` to `sentBy`. -/
theorem obj_sentBy_applyOut_self {P S M V : Type*} [DecidableEq P]
    (s : ObjectState P S M V) (p : P) (t : ℕ) (out : StepOut P S M V) :
    (sentBy (s.applyOut p t out).sent p).map Prod.snd =
      (sentBy s.sent p).map Prod.snd ++ mkTimedPackets p t out.outgoing := by
  rw [sentBy_map_snd_eq_filter, sentBy_map_snd_eq_filter, ObjectState.applyOut_sent,
    List.filter_append]
  congr 1
  rw [List.filter_eq_self]
  intro pkt hmem
  rw [mkTimedPackets_eq_map, List.mem_map] at hmem
  obtain ⟨_, _, rfl⟩ := hmem
  exact decide_eq_true rfl

/-- `ObjectState.applyOut` at process `p` leaves `sentBy _ q` unchanged for `q ≠ p`. -/
theorem obj_sentBy_applyOut_ne {P S M V : Type*} [DecidableEq P]
    (s : ObjectState P S M V) {p q : P} (hne : q ≠ p) (t : ℕ) (out : StepOut P S M V) :
    sentBy (s.applyOut p t out).sent q = sentBy s.sent q := by
  rw [ObjectState.applyOut_sent]
  simp only [sentBy_eq, List.zipIdx_append, Nat.zero_add, List.map_append, List.filter_append]
  suffices hnil : (((mkTimedPackets p t out.outgoing).zipIdx s.sent.length).map Prod.swap).filter
      (fun ip => decide (ip.2.pkt.src = q)) = [] by
    rw [hnil, List.append_nil]
  rw [List.filter_eq_nil_iff]
  intro ip hmem
  rw [List.mem_map] at hmem
  obtain ⟨⟨pkt, id⟩, hzip, rfl⟩ := hmem
  have hpkt : pkt ∈ mkTimedPackets p t out.outgoing := by
    have hgo : ∀ (l : List (TimedPacket P M)) (k : ℕ), (pkt, id) ∈ l.zipIdx k → pkt ∈ l := by
      intro l
      induction l with
      | nil => intro _ h; cases h
      | cons x xs ih =>
        intro k h
        rw [List.zipIdx_cons, List.mem_cons] at h
        rcases h with h1 | h2
        · injection h1 with hx _; exact hx ▸ List.mem_cons_self
        · exact List.mem_cons_of_mem x (ih (k + 1) h2)
    exact hgo _ _ hzip
  obtain ⟨_, _, rfl⟩ := List.mem_map.mp hpkt
  simp [Ne.symm hne]

/-- Once `s.returned q = some v`, `ObjectState.applyOut` preserves `returned q = some v`. -/
theorem obj_returned_mono_applyOut {P S M V : Type*} [DecidableEq P]
    (s : ObjectState P S M V) (p : P) (t : ℕ) (out : StepOut P S M V) {q : P} {v : V}
    (h : s.returned q = some v) : (s.applyOut p t out).returned q = some v := by
  rw [ObjectState.applyOut_returned]
  by_cases hqp : q = p
  · subst hqp; simp [h]
  · simp [hqp, h]

/-- Once `s.returned q = some v`, any single object step preserves `returned q = some v`. -/
theorem obj_returned_mono_stepAction {P V S M : Type*} [DecidableEq P]
    (π : ObjectProtocol P V S M) (t : ℕ) (s : ObjectState P S M V) (a : ObjectAction P V)
    {q : P} {v : V} (h : s.returned q = some v) :
    (π.stepAction t s a).returned q = some v := by
  cases a with
  | propose p w => exact obj_returned_mono_applyOut _ p t _ h
  | tick p => exact obj_returned_mono_applyOut _ p t _ h
  | deliver id =>
    cases h0 : s.sent[id]? with
    | none => rwa [ObjectProtocol.stepAction_deliver_none π h0]
    | some pkt =>
      rw [ObjectProtocol.stepAction_deliver_some π h0]
      exact obj_returned_mono_applyOut _ pkt.pkt.dest t _ h
  | crash _ => exact h

/-- Once `s.returned q = some v`, any list of object steps preserves `returned q = some v`. -/
theorem obj_returned_mono_stepList {P V S M : Type*} [DecidableEq P]
    (π : ObjectProtocol P V S M) (t : ℕ) (s : ObjectState P S M V) (acts : List (ObjectAction P V))
    {q : P} {v : V} (h : s.returned q = some v) :
    (π.stepList t s acts).returned q = some v := by
  induction acts generalizing s with
  | nil => exact h
  | cons a rest ih => exact ih _ (obj_returned_mono_stepAction π t s a h)

/-- `returned q = some v` is monotone in timestamp along any object run. -/
theorem obj_stateBefore_returned_mono {P V S M : Type*} [DecidableEq P]
    (π : ObjectProtocol P V S M) (r : ObjectRun P V) {t₁ t₂ : ℕ} (hle : t₁ ≤ t₂)
    {q : P} {v : V} (h : (r.stateBefore π t₁).returned q = some v) :
    (r.stateBefore π t₂).returned q = some v := by
  induction hle with
  | refl => exact h
  | step _ ih => exact obj_returned_mono_stepList π _ _ _ ih

/-- Count of `ObjectAction.isTick p` in `ps.map ObjectAction.tick` is at most `1` for `Nodup ps`. -/
theorem countP_isTick_map_tick_le_one {P V : Type*} [DecidableEq P]
    {ps : List P} (hnd : ps.Nodup) (p : P) :
    (ps.map (ObjectAction.tick (V := V))).countP (ObjectAction.isTick p) ≤ 1 := by
  induction ps with
  | nil => simp
  | cons x xs ih =>
    rw [List.nodup_cons] at hnd
    simp only [List.map_cons, List.countP_cons, ObjectAction.isTick_tick]
    by_cases hxp : x = p
    · subst hxp
      have hzero : (xs.map (ObjectAction.tick (V := V))).countP (ObjectAction.isTick x) = 0 := by
        rw [List.countP_eq_zero]
        intro a ha
        obtain ⟨y, hy, rfl⟩ := List.mem_map.mp ha
        simp only [ObjectAction.isTick_tick, decide_eq_true_eq]
        exact fun h => hnd.1 (h ▸ hy)
      simp [hzero]
    · simp only [hxp, decide_false, Bool.false_eq_true, ↓reduceIte]
      exact ih hnd.2

/-! ### Canonical Synchronous Continuation & `ObjAliveAgree` -/

/-- Global IDs of undelivered packets whose source and destination both lie in `Alive`. -/
@[expose] def objPendingAliveIds {P S M V : Type*} [DecidableEq P]
    (s : ObjectState P S M V) (Alive : Finset P) : List ℕ :=
  (List.range s.sent.length).filter fun id =>
    match s.sent[id]? with
    | some pkt => decide (id ∉ s.delivered ∧ pkt.pkt.src ∈ Alive ∧ pkt.pkt.dest ∈ Alive)
    | none => false

/-- Chronological list of undelivered `TimedPacket`s between processes in `Alive`. -/
@[expose] def objPendingAlivePkts {P S M V : Type*} [DecidableEq P]
    (s : ObjectState P S M V) (Alive : Finset P) : List (TimedPacket P M) :=
  (objPendingAliveIds s Alive).filterMap fun id => s.sent[id]?

/-- Canonical synchronous object step on `Alive`: deliver all pending packets among `Alive`, then
tick every process in `aliveOrder`. -/
@[expose] def canonicalObjSyncEvents {P S M V : Type*} [DecidableEq P]
    (Alive : Finset P) (aliveOrder : List P) (s : ObjectState P S M V) :
    List (ObjectAction P V) :=
  (objPendingAliveIds s Alive).map ObjectAction.deliver ++ aliveOrder.map ObjectAction.tick

/-- List of `ObjectAction.crash` events for a list of processes. -/
@[expose] def objCrashList {P V : Type*} (ps : List P) : List (ObjectAction P V) :=
  ps.map ObjectAction.crash

/-- Characterization of `objPendingAliveIds` via `List.range` and `List.filter`. -/
theorem objPendingAliveIds_eq {P S M V : Type*} [DecidableEq P]
    (s : ObjectState P S M V) (Alive : Finset P) :
    objPendingAliveIds s Alive =
      (List.range s.sent.length).filter fun id =>
        match s.sent[id]? with
        | some pkt => decide (id ∉ s.delivered ∧ pkt.pkt.src ∈ Alive ∧ pkt.pkt.dest ∈ Alive)
        | none => false := rfl

/-- Characterization of `objPendingAlivePkts` via `List.filterMap`. -/
theorem objPendingAlivePkts_eq {P S M V : Type*} [DecidableEq P]
    (s : ObjectState P S M V) (Alive : Finset P) :
    objPendingAlivePkts s Alive =
      (objPendingAliveIds s Alive).filterMap fun id => s.sent[id]? := rfl

/-- Characterization of `canonicalObjSyncEvents`. -/
theorem canonicalObjSyncEvents_eq {P S M V : Type*} [DecidableEq P]
    (Alive : Finset P) (aliveOrder : List P) (s : ObjectState P S M V) :
    canonicalObjSyncEvents (V := V) Alive aliveOrder s =
      (objPendingAliveIds s Alive).map ObjectAction.deliver ++
        aliveOrder.map ObjectAction.tick := rfl

/-- Indistinguishability invariant between two object configurations on surviving set `Alive`. -/
structure ObjAliveAgree {P S M V : Type*} [DecidableEq P]
    (Alive : Finset P) (s₁ s₂ : ObjectState P S M V) : Prop where
  /-- Surviving processes have identical local states. -/
  proc_eq : ∀ p ∈ Alive, s₁.proc p = s₂.proc p
  /-- Surviving processes have identical proposal statuses. -/
  proposed_eq : ∀ p ∈ Alive, s₁.proposed p = s₂.proposed p
  /-- Surviving processes have identical return statuses. -/
  returned_eq : ∀ p ∈ Alive, s₁.returned p = s₂.returned p
  /-- Identical chronological sequence of undelivered packets among surviving processes. -/
  pending_eq : objPendingAlivePkts s₁ Alive = objPendingAlivePkts s₂ Alive
  /-- No process in `Alive` is crashed in `s₁`. -/
  crashed_disj₁ : ∀ p ∈ Alive, p ∉ s₁.crashed
  /-- No process in `Alive` is crashed in `s₂`. -/
  crashed_disj₂ : ∀ p ∈ Alive, p ∉ s₂.crashed

/-- Membership characterization for `objPendingAliveIds`. -/
theorem mem_objPendingAliveIds_iff {P S M V : Type*} [DecidableEq P]
    {s : ObjectState P S M V} {Alive : Finset P} {id : ℕ} :
    id ∈ objPendingAliveIds s Alive ↔
      ∃ pkt, s.sent[id]? = some pkt ∧ id ∉ s.delivered ∧
        pkt.pkt.src ∈ Alive ∧ pkt.pkt.dest ∈ Alive := by
  simp only [objPendingAliveIds, List.mem_filter, List.mem_range]
  constructor
  · rintro ⟨_, hcond⟩
    cases hget : s.sent[id]? with
    | none => rw [hget] at hcond; cases hcond
    | some pkt =>
      rw [hget] at hcond
      obtain ⟨hnd, hsrc, hdest⟩ := of_decide_eq_true hcond
      exact ⟨pkt, rfl, hnd, hsrc, hdest⟩
  · rintro ⟨pkt, hget, hnd, hsrc, hdest⟩
    have hlt : id < s.sent.length := by
      by_contra hge
      rw [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at hget; cases hget
    exact ⟨hlt, by simp [hget, hnd, hsrc, hdest]⟩

/-- Delivering a `Nodup` list of undelivered packets to uncrashed destinations is enabled. -/
theorem obj_deliverIds_enabled {P V S M : Type*} [DecidableEq P]
    (π : ObjectProtocol P V S M) (t : ℕ) (s : ObjectState P S M V) (ids : List ℕ)
    (hnd : ids.Nodup)
    (hok : ∀ id ∈ ids, ∃ pkt, s.sent[id]? = some pkt ∧ id ∉ s.delivered ∧
      pkt.pkt.dest ∉ s.crashed) :
    π.ListEnabled t s (ids.map ObjectAction.deliver) ∧
    (π.stepList t s (ids.map ObjectAction.deliver)).crashed = s.crashed ∧
    (∀ id ∈ ids, id ∈ (π.stepList t s (ids.map ObjectAction.deliver)).delivered) := by
  have hgo : ∀ (l : List ℕ) (u : ObjectState P S M V),
      l.Nodup → s.sent <+: u.sent → u.crashed = s.crashed →
      (∀ id ∈ l, ∃ pkt, s.sent[id]? = some pkt ∧ id ∉ u.delivered ∧ pkt.pkt.dest ∉ s.crashed) →
      π.ListEnabled t u (l.map ObjectAction.deliver) ∧
      (π.stepList t u (l.map ObjectAction.deliver)).crashed = s.crashed ∧
      (∀ id ∈ l, id ∈ (π.stepList t u (l.map ObjectAction.deliver)).delivered) := by
    intro l
    induction l with
    | nil => intro u _ _ hcr _; exact ⟨trivial, hcr, fun _ h => by cases h⟩
    | cons id rest ih =>
      intro u hnd_l hpre hcr hok_l
      rw [List.nodup_cons] at hnd_l
      obtain ⟨pkt, hget_s, hnotd, hnotc⟩ := hok_l id List.mem_cons_self
      have hget_u : u.sent[id]? = some pkt := list_prefix_getElem?_eq_some hpre hget_s
      have ha_en : u.ActionEnabled (.deliver id) := ⟨pkt, hget_u, hnotd, hcr ▸ hnotc⟩
      set u1 := π.stepAction t u (.deliver id)
      have hu1_cr : u1.crashed = s.crashed := by
        dsimp only [u1]
        rw [ObjectProtocol.stepAction_deliver_some π hget_u, ObjectState.applyOut_crashed]
        exact hcr
      have hu1_del : u1.delivered = insert id u.delivered := by
        dsimp only [u1]
        rw [ObjectProtocol.stepAction_deliver_some π hget_u, ObjectState.applyOut_delivered]
      have hih := ih u1 hnd_l.2 (hpre.trans (π.stepAction_sent_prefix t u (.deliver id))) hu1_cr
        (fun id' hid' => by
          obtain ⟨pkt', hg', hnd', hnc'⟩ := hok_l id' (List.mem_cons_of_mem id hid')
          refine ⟨pkt', hg', ?_, hnc'⟩
          rw [hu1_del, Finset.mem_insert]
          rintro (rfl | hm)
          · exact hnd_l.1 hid'
          · exact hnd' hm)
      refine ⟨⟨ha_en, hih.1⟩, hih.2.1, fun id' hid' => ?_⟩
      rcases List.mem_cons.mp hid' with rfl | hrest
      · exact (π.stepList_delivered_subset t u1 _)
          (by rw [hu1_del]; exact Finset.mem_insert_self _ _)
      · exact hih.2.2 id' hrest
  exact hgo ids s hnd (List.prefix_refl _) rfl hok

/-- Ticking uncrashed processes is enabled and preserves `crashed`, `delivered`, `proposed`. -/
theorem obj_tickList_enabled {P V S M : Type*} [DecidableEq P]
    (π : ObjectProtocol P V S M) (t : ℕ) (s : ObjectState P S M V) (ps : List P)
    (hok : ∀ p ∈ ps, p ∉ s.crashed) :
    π.ListEnabled t s (ps.map ObjectAction.tick) ∧
    (π.stepList t s (ps.map ObjectAction.tick)).crashed = s.crashed ∧
    (π.stepList t s (ps.map ObjectAction.tick)).delivered = s.delivered ∧
    (π.stepList t s (ps.map ObjectAction.tick)).proposed = s.proposed := by
  induction ps generalizing s with
  | nil => exact ⟨trivial, rfl, rfl, rfl⟩
  | cons p rest ih =>
    have hih := ih (π.stepAction t s (.tick p)) (fun q hq => hok q (List.mem_cons_of_mem p hq))
    exact ⟨⟨hok p List.mem_cons_self, hih.1⟩, hih.2.1, hih.2.2.1, hih.2.2.2⟩

/-- Crashing a `Nodup` list of uncrashed processes is enabled and touches only `crashed`. -/
theorem obj_crashList_enabled {P V S M : Type*} [DecidableEq P]
    (π : ObjectProtocol P V S M) (t : ℕ) (s : ObjectState P S M V) (ps : List P)
    (hnd : ps.Nodup) (hok : ∀ p ∈ ps, p ∉ s.crashed) :
    π.ListEnabled t s (objCrashList (V := V) ps) ∧
    (π.stepList t s (objCrashList (V := V) ps)).crashed = s.crashed ∪ ps.toFinset ∧
    (π.stepList t s (objCrashList (V := V) ps)).proc = s.proc ∧
    (π.stepList t s (objCrashList (V := V) ps)).sent = s.sent ∧
    (π.stepList t s (objCrashList (V := V) ps)).delivered = s.delivered ∧
    (π.stepList t s (objCrashList (V := V) ps)).proposed = s.proposed ∧
    (π.stepList t s (objCrashList (V := V) ps)).returned = s.returned := by
  induction ps generalizing s with
  | nil =>
    exact ⟨trivial, by simp [objCrashList, ObjectProtocol.stepList_nil], rfl, rfl, rfl, rfl, rfl⟩
  | cons p rest ih =>
    rw [List.nodup_cons] at hnd
    have hp : p ∉ s.crashed := hok p List.mem_cons_self
    have hih := ih (π.stepAction t s (.crash p)) hnd.2 (fun q hq => by
      rw [ObjectProtocol.stepAction_crash]
      rw [Finset.mem_insert]
      rintro (rfl | hm)
      · exact hnd.1 hq
      · exact hok q (List.mem_cons_of_mem p hq) hm)
    refine ⟨⟨hp, hih.1⟩, ?_, hih.2.2.1, hih.2.2.2.1, hih.2.2.2.2.1, hih.2.2.2.2.2.1,
      hih.2.2.2.2.2.2⟩
    rw [objCrashList, List.map_cons, ObjectProtocol.stepList_cons, ← objCrashList, hih.2.1,
      ObjectProtocol.stepAction_crash]
    ext q; simp [Finset.mem_union, Finset.mem_insert]

/-- If packet `id` is in `(π.stepList t s acts).sent` with `sendTime < t`, it was already in `s`. -/
theorem obj_sent_before_of_sendTime_lt {P V S M : Type*} [DecidableEq P]
    (π : ObjectProtocol P V S M) (t : ℕ) (s : ObjectState P S M V) (acts : List (ObjectAction P V))
    {id : ℕ} {pkt : TimedPacket P M}
    (hget : (π.stepList t s acts).sent[id]? = some pkt) (hlt : pkt.sendTime < t) :
    s.sent[id]? = some pkt := by
  induction acts generalizing s with
  | nil => exact hget
  | cons a rest ih =>
    have h1 := ih (π.stepAction t s a) hget
    cases a with
    | crash _ => exact h1
    | propose p w =>
      rw [ObjectProtocol.stepAction_propose, ObjectState.applyOut_sent] at h1
      by_cases hlen : id < s.sent.length
      · rwa [List.getElem?_append_left hlen] at h1
      · rw [List.getElem?_append_right (Nat.le_of_not_lt hlen)] at h1
        obtain ⟨_, _, hpk⟩ := List.mem_map.mp (List.mem_of_getElem? h1)
        rw [← hpk] at hlt; simp at hlt
    | tick p =>
      rw [ObjectProtocol.stepAction_tick, ObjectState.applyOut_sent] at h1
      by_cases hlen : id < s.sent.length
      · rwa [List.getElem?_append_left hlen] at h1
      · rw [List.getElem?_append_right (Nat.le_of_not_lt hlen)] at h1
        obtain ⟨_, _, hpk⟩ := List.mem_map.mp (List.mem_of_getElem? h1)
        rw [← hpk] at hlt; simp at hlt
    | deliver id₀ =>
      cases h0 : s.sent[id₀]? with
      | none => rwa [ObjectProtocol.stepAction_deliver_none π h0] at h1
      | some pkt₀ =>
        rw [ObjectProtocol.stepAction_deliver_some π h0, ObjectState.applyOut_sent] at h1
        by_cases hlen : id < s.sent.length
        · rwa [List.getElem?_append_left hlen] at h1
        · rw [List.getElem?_append_right (Nat.le_of_not_lt hlen)] at h1
          obtain ⟨_, _, hpk⟩ := List.mem_map.mp (List.mem_of_getElem? h1)
          rw [← hpk] at hlt; simp at hlt

/-- Effect of `ObjectState.applyOut` on `objPendingAlivePkts`. -/
theorem obj_pendingAlivePkts_append_step {P S M V : Type*} [DecidableEq P]
    (s : ObjectState P S M V) (Alive : Finset P) (p : P) (t : ℕ) (out : StepOut P S M V)
    (hlt : ∀ id ∈ s.delivered, id < s.sent.length) :
    objPendingAlivePkts (s.applyOut p t out) Alive =
      objPendingAlivePkts s Alive ++
        if p ∈ Alive then
          (mkTimedPackets p t out.outgoing).filter (fun pkt => decide (pkt.pkt.dest ∈ Alive))
        else [] := by
  dsimp only [objPendingAlivePkts, objPendingAliveIds]
  rw [ObjectState.applyOut_sent, ObjectState.applyOut_delivered]
  rw [List.length_append, List.range_add, ← List.range'_eq_map_range, List.filter_append,
    List.filterMap_append]
  congr 1
  · have hids : (List.range s.sent.length).filter (fun id =>
        match (s.sent ++ mkTimedPackets p t out.outgoing)[id]? with
        | some pkt => decide (id ∉ s.delivered ∧ pkt.pkt.src ∈ Alive ∧ pkt.pkt.dest ∈ Alive)
        | none => false) = objPendingAliveIds s Alive := by
      apply List.filter_congr; intro id hid
      rw [List.getElem?_append_left (List.mem_range.mp hid)]
    rw [hids]
    apply list_filterMap_congr; intro id hid
    have hlt' : id < s.sent.length := by
      obtain ⟨pkt, hget, _, _, _⟩ := mem_objPendingAliveIds_iff.mp hid
      by_contra hge; rw [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at hget; cases hget
    rw [List.getElem?_append_left hlt']
  · have hgo : ∀ (pkts : List (TimedPacket P M)) (base : ℕ),
        (∀ x ∈ s.delivered, x < base) →
        (∀ pkt ∈ pkts, pkt.pkt.src = p) →
        ∀ (pref : List (TimedPacket P M)), pref.length = base →
          ((List.range' base pkts.length).filter fun id =>
            match (pref ++ pkts)[id]? with
            | some pkt => decide (id ∉ s.delivered ∧ pkt.pkt.src ∈ Alive ∧ pkt.pkt.dest ∈ Alive)
            | none => false).filterMap (fun id => (pref ++ pkts)[id]?) =
          if p ∈ Alive then pkts.filter (fun pkt => decide (pkt.pkt.dest ∈ Alive)) else [] := by
      intro pkts
      induction pkts with
      | nil => intro _ _ _ _ _; simp
      | cons pkt rest ih =>
        intro base hbase hsrc pref hplen
        rw [List.length_cons, List.range'_succ, List.filter_cons]
        have hget0 : (pref ++ pkt :: rest)[base]? = some pkt := by
          rw [← hplen, List.getElem?_append_right (Nat.le_refl _)]; simp
        have hnotd : base ∉ s.delivered := fun hm => Nat.lt_irrefl base (hbase base hm)
        have hsrc0 : pkt.pkt.src = p := hsrc pkt List.mem_cons_self
        have hih := ih (base + 1) (fun x hx => Nat.lt_succ_of_lt (hbase x hx))
          (fun q hq => hsrc q (List.mem_cons_of_mem pkt hq)) (pref ++ [pkt]) (by simp [hplen])
        have hassoc : pref ++ pkt :: rest = (pref ++ [pkt]) ++ rest := by simp
        simp only [hget0, hsrc0]
        by_cases hpA : p ∈ Alive
        · simp only [hpA, ↓reduceIte, hnotd, not_false_eq_true, true_and, List.filter_cons]
          by_cases hdA : pkt.pkt.dest ∈ Alive
          · simp only [hdA, decide_true, ↓reduceIte, List.filterMap_cons, hget0]
            rw [hassoc]
            exact congrArg (pkt :: ·) (by simpa only [hpA, ↓reduceIte] using hih)
          · simp only [hdA, decide_false, Bool.false_eq_true, ↓reduceIte]
            rw [hassoc]
            simpa only [hpA, ↓reduceIte] using hih
        · simp only [hpA, ↓reduceIte, false_and, and_false, decide_false, Bool.false_eq_true]
          rw [hassoc]
          simpa only [hpA, ↓reduceIte] using hih
    exact hgo (mkTimedPackets p t out.outgoing) s.sent.length hlt
      (fun pkt hm => by obtain ⟨_, _, rfl⟩ := List.mem_map.mp hm; rfl) s.sent rfl

/-- Enabled object steps preserve the invariant `∀ id ∈ delivered, id < sent.length`. -/
theorem obj_stepAction_delivered_lt {P V S M : Type*} [DecidableEq P]
    (π : ObjectProtocol P V S M) (t : ℕ) {s : ObjectState P S M V} {a : ObjectAction P V}
    (hen : s.ActionEnabled a) (hlt : ∀ id ∈ s.delivered, id < s.sent.length) :
    ∀ id ∈ (π.stepAction t s a).delivered, id < (π.stepAction t s a).sent.length := by
  have hpre := List.IsPrefix.length_le (π.stepAction_sent_prefix t s a)
  cases a with
  | propose _ _ | tick _ | crash _ =>
    intro id hid; exact Nat.lt_of_lt_of_le (hlt id hid) hpre
  | deliver id₀ =>
    obtain ⟨pkt, hget, _, _⟩ := hen
    intro id hid
    rw [ObjectProtocol.stepAction_deliver_some π hget, ObjectState.applyOut_delivered] at hid
    rcases Finset.mem_insert.mp hid with rfl | hm
    · have hlt0 : id < s.sent.length := by
        by_contra hge; rw [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at hget; cases hget
      exact Nat.lt_of_lt_of_le hlt0 hpre
    · exact Nat.lt_of_lt_of_le (hlt id hm) hpre

/-- Enabled lists of object steps preserve `∀ id ∈ delivered, id < sent.length`. -/
theorem obj_stepList_delivered_lt {P V S M : Type*} [DecidableEq P]
    (π : ObjectProtocol P V S M) (t : ℕ) {s : ObjectState P S M V} {acts : List (ObjectAction P V)}
    (hen : π.ListEnabled t s acts) (hlt : ∀ id ∈ s.delivered, id < s.sent.length) :
    ∀ id ∈ (π.stepList t s acts).delivered, id < (π.stepList t s acts).sent.length := by
  induction acts generalizing s with
  | nil => exact hlt
  | cons a rest ih => exact ih hen.2 (obj_stepAction_delivered_lt π t hen.1 hlt)

/-- Executing `.propose p v` at `p ∈ Alive` preserves `ObjAliveAgree Alive`. -/
theorem obj_propose_agree {P V S M : Type*} [DecidableEq P]
    (π : ObjectProtocol P V S M) (Alive : Finset P) (t : ℕ) (p : P) (v : V) (hp : p ∈ Alive)
    {s₁ s₂ : ObjectState P S M V} (hag : ObjAliveAgree Alive s₁ s₂)
    (hlt₁ : ∀ id ∈ s₁.delivered, id < s₁.sent.length)
    (hlt₂ : ∀ id ∈ s₂.delivered, id < s₂.sent.length) :
    ObjAliveAgree Alive (π.stepAction t s₁ (.propose p v)) (π.stepAction t s₂ (.propose p v)) := by
  have hproc_p := hag.proc_eq p hp
  have hret_p := hag.returned_eq p hp
  refine {
    proc_eq := fun q hq => by
      rw [ObjectProtocol.stepAction_propose, ObjectProtocol.stepAction_propose,
        ObjectState.applyOut_proc, ObjectState.applyOut_proc]
      by_cases hqp : q = p <;> simp [hqp, hproc_p, hag.proc_eq q hq]
    proposed_eq := fun q hq => by
      rw [ObjectProtocol.stepAction_propose, ObjectProtocol.stepAction_propose,
        ObjectState.applyOut_proposed, ObjectState.applyOut_proposed]
      by_cases hqp : q = p <;> simp [hqp, hag.proposed_eq q hq]
    returned_eq := fun q hq => by
      rw [ObjectProtocol.stepAction_propose, ObjectProtocol.stepAction_propose,
        ObjectState.applyOut_returned, ObjectState.applyOut_returned]
      by_cases hqp : q = p
      · subst hqp; simp [hproc_p, hret_p]
      · simp [hqp, hag.returned_eq q hq]
    pending_eq := by
      rw [ObjectProtocol.stepAction_propose, ObjectProtocol.stepAction_propose]
      let s₁' : ObjectState P S M V :=
        { s₁ with proposed := fun q => if q = p then some v else s₁.proposed q,
                  history := s₁.history ++ [.inv p () v] }
      let s₂' : ObjectState P S M V :=
        { s₂ with proposed := fun q => if q = p then some v else s₂.proposed q,
                  history := s₂.history ++ [.inv p () v] }
      change objPendingAlivePkts (s₁'.applyOut p t _) Alive =
        objPendingAlivePkts (s₂'.applyOut p t _) Alive
      rw [obj_pendingAlivePkts_append_step s₁' Alive p t _ hlt₁,
        obj_pendingAlivePkts_append_step s₂' Alive p t _ hlt₂]
      exact congrArg₂ (· ++ ·) hag.pending_eq (by rw [hproc_p])
    crashed_disj₁ := hag.crashed_disj₁
    crashed_disj₂ := hag.crashed_disj₂ }

/-- `objPendingAliveIds` has no duplicate IDs. -/
theorem objPendingAliveIds_nodup {P S M V : Type*} [DecidableEq P]
    (s : ObjectState P S M V) (Alive : Finset P) : (objPendingAliveIds s Alive).Nodup :=
  List.Nodup.filter _ List.nodup_range

/-- Delivering all `objPendingAliveIds` in two `ObjAliveAgree` states preserves `ObjAliveAgree`. -/
theorem obj_deliverPendingAlive_agree {P V S M : Type*} [DecidableEq P]
    (π : ObjectProtocol P V S M) (Alive : Finset P) (t : ℕ)
    {s₁ s₂ : ObjectState P S M V} (hag : ObjAliveAgree Alive s₁ s₂)
    (hlt₁ : ∀ id ∈ s₁.delivered, id < s₁.sent.length)
    (hlt₂ : ∀ id ∈ s₂.delivered, id < s₂.sent.length) :
    ObjAliveAgree Alive
      (π.stepList t s₁ ((objPendingAliveIds s₁ Alive).map ObjectAction.deliver))
      (π.stepList t s₂ ((objPendingAliveIds s₂ Alive).map ObjectAction.deliver)) := by
  have hgo : ∀ (ids₁ ids₂ : List ℕ) (u₁ u₂ : ObjectState P S M V),
      ids₁.Nodup → ids₂.Nodup →
      (∀ id ∈ ids₁, ∃ pkt, u₁.sent[id]? = some pkt ∧ id ∉ u₁.delivered ∧
        pkt.pkt.src ∈ Alive ∧ pkt.pkt.dest ∈ Alive) →
      (∀ id ∈ ids₂, ∃ pkt, u₂.sent[id]? = some pkt ∧ id ∉ u₂.delivered ∧
        pkt.pkt.src ∈ Alive ∧ pkt.pkt.dest ∈ Alive) →
      ids₁.filterMap (fun id => u₁.sent[id]?) = ids₂.filterMap (fun id => u₂.sent[id]?) →
      (∀ p ∈ Alive, u₁.proc p = u₂.proc p) →
      (∀ p ∈ Alive, u₁.proposed p = u₂.proposed p) →
      (∀ p ∈ Alive, u₁.returned p = u₂.returned p) →
      (∀ p ∈ Alive, p ∉ u₁.crashed) → (∀ p ∈ Alive, p ∉ u₂.crashed) →
      (∀ id ∈ u₁.delivered, id < u₁.sent.length) →
      (∀ id ∈ u₂.delivered, id < u₂.sent.length) →
      ((objPendingAliveIds u₁ Alive).filter (fun id => decide (id ∉ ids₁))).filterMap
          (fun id => u₁.sent[id]?) =
        ((objPendingAliveIds u₂ Alive).filter (fun id => decide (id ∉ ids₂))).filterMap
          (fun id => u₂.sent[id]?) →
      ObjAliveAgree Alive
        (π.stepList t u₁ (ids₁.map ObjectAction.deliver))
        (π.stepList t u₂ (ids₂.map ObjectAction.deliver)) := by
    intro ids₁
    induction ids₁ with
    | nil =>
      intro ids₂ u₁ u₂ _ _ _ hok₂ hfm hp hprop hret hc₁ hc₂ _ _ htail
      cases ids₂ with
      | nil =>
        exact ⟨hp, hprop, hret, by
          simpa [objPendingAlivePkts, ObjectProtocol.stepList_nil] using htail, hc₁, hc₂⟩
      | cons id₂ _ =>
        obtain ⟨pkt₂, hget₂, _⟩ := hok₂ id₂ List.mem_cons_self
        simp [hget₂] at hfm
    | cons id₁ rest₁ ih =>
      intro ids₂ u₁ u₂ hnd₁ hnd₂ hok₁ hok₂ hfm hp hprop hret hc₁ hc₂ hlu₁ hlu₂ htail
      cases ids₂ with
      | nil =>
        obtain ⟨pkt₁, hget₁, _⟩ := hok₁ id₁ List.mem_cons_self
        simp [hget₁] at hfm
      | cons id₂ rest₂ =>
        rw [List.nodup_cons] at hnd₁ hnd₂
        obtain ⟨pkt₁, hget₁, hnotd₁, _, hdest₁⟩ := hok₁ id₁ List.mem_cons_self
        obtain ⟨pkt₂, hget₂, hnotd₂, _, _⟩ := hok₂ id₂ List.mem_cons_self
        simp only [List.filterMap_cons, hget₁, hget₂, List.cons.injEq] at hfm
        obtain ⟨hpkt_eq, hfm_rest⟩ := hfm
        subst hpkt_eq
        set u₁' := π.stepAction t u₁ (.deliver id₁)
        set u₂' := π.stepAction t u₂ (.deliver id₂)
        have hout_eq :
            π.onRecv pkt₁.pkt.dest t pkt₁.pkt.src pkt₁.pkt.body (u₁.proc pkt₁.pkt.dest) =
            π.onRecv pkt₁.pkt.dest t pkt₁.pkt.src pkt₁.pkt.body (u₂.proc pkt₁.pkt.dest) := by
          rw [hp pkt₁.pkt.dest hdest₁]
        have hstep₁_eq : u₁' =
            ({ u₁ with delivered := insert id₁ u₁.delivered } : ObjectState _ _ _ _).applyOut
              pkt₁.pkt.dest t
              (π.onRecv pkt₁.pkt.dest t pkt₁.pkt.src pkt₁.pkt.body (u₁.proc pkt₁.pkt.dest)) :=
          ObjectProtocol.stepAction_deliver_some π hget₁
        have hstep₂_eq : u₂' =
            ({ u₂ with delivered := insert id₂ u₂.delivered } : ObjectState _ _ _ _).applyOut
              pkt₁.pkt.dest t
              (π.onRecv pkt₁.pkt.dest t pkt₁.pkt.src pkt₁.pkt.body (u₁.proc pkt₁.pkt.dest)) := by
          dsimp only [u₂']
          rw [ObjectProtocol.stepAction_deliver_some π hget₂, hout_eq]
        have hlt_id₁ : id₁ < u₁.sent.length := by
          by_contra hge; rw [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at hget₁; cases hget₁
        have hlt_id₂ : id₂ < u₂.sent.length := by
          by_contra hge; rw [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at hget₂; cases hget₂
        have hlu₁_ins : ∀ id ∈ insert id₁ u₁.delivered, id < u₁.sent.length := by
          intro id hid
          rcases Finset.mem_insert.mp hid with rfl | hm
          · exact hlt_id₁
          · exact hlu₁ id hm
        have hlu₂_ins : ∀ id ∈ insert id₂ u₂.delivered, id < u₂.sent.length := by
          intro id hid
          rcases Finset.mem_insert.mp hid with rfl | hm
          · exact hlt_id₂
          · exact hlu₂ id hm
        have hpre₁ := π.stepAction_sent_prefix t u₁ (.deliver id₁)
        have hpre₂ := π.stepAction_sent_prefix t u₂ (.deliver id₂)
        have hok₁' : ∀ id ∈ rest₁, ∃ pkt, u₁'.sent[id]? = some pkt ∧ id ∉ u₁'.delivered ∧
            pkt.pkt.src ∈ Alive ∧ pkt.pkt.dest ∈ Alive := by
          intro id hid
          obtain ⟨pkt, hg, hnd, hs, hd⟩ := hok₁ id (List.mem_cons_of_mem id₁ hid)
          refine ⟨pkt, list_prefix_getElem?_eq_some hpre₁ hg, ?_, hs, hd⟩
          rw [hstep₁_eq, ObjectState.applyOut_delivered, Finset.mem_insert]
          rintro (rfl | hm)
          · exact hnd₁.1 hid
          · exact hnd hm
        have hok₂' : ∀ id ∈ rest₂, ∃ pkt, u₂'.sent[id]? = some pkt ∧ id ∉ u₂'.delivered ∧
            pkt.pkt.src ∈ Alive ∧ pkt.pkt.dest ∈ Alive := by
          intro id hid
          obtain ⟨pkt, hg, hnd, hs, hd⟩ := hok₂ id (List.mem_cons_of_mem id₂ hid)
          refine ⟨pkt, list_prefix_getElem?_eq_some hpre₂ hg, ?_, hs, hd⟩
          rw [hstep₂_eq, ObjectState.applyOut_delivered, Finset.mem_insert]
          rintro (rfl | hm)
          · exact hnd₂.1 hid
          · exact hnd hm
        have hfm_rest' :
            rest₁.filterMap (fun id => u₁'.sent[id]?) =
              rest₂.filterMap (fun id => u₂'.sent[id]?) := by
          have hc1 : rest₁.filterMap (fun id => u₁'.sent[id]?) =
              rest₁.filterMap (fun id => u₁.sent[id]?) :=
            list_filterMap_congr fun id hid => by
              obtain ⟨pkt, hg, _⟩ := hok₁ id (List.mem_cons_of_mem id₁ hid)
              rw [hg, list_prefix_getElem?_eq_some hpre₁ hg]
          have hc2 : rest₂.filterMap (fun id => u₂'.sent[id]?) =
              rest₂.filterMap (fun id => u₂.sent[id]?) :=
            list_filterMap_congr fun id hid => by
              obtain ⟨pkt, hg, _⟩ := hok₂ id (List.mem_cons_of_mem id₂ hid)
              rw [hg, list_prefix_getElem?_eq_some hpre₂ hg]
          rw [hc1, hc2, hfm_rest]
        have htail_step : ∀ (u : ObjectState P S M V) (id₀ : ℕ) (rest : List ℕ)
            (out : StepOut P S M V)
            (hlu : ∀ id ∈ insert id₀ u.delivered, id < u.sent.length)
            (hrest_lt : ∀ id ∈ rest, id < u.sent.length),
            let u' := ({ u with delivered := insert id₀ u.delivered } :
              ObjectState _ _ _ _).applyOut pkt₁.pkt.dest t out
            ((objPendingAliveIds u' Alive).filter (fun id => decide (id ∉ rest))).filterMap
                (fun id => u'.sent[id]?) =
              ((objPendingAliveIds u Alive).filter
                  (fun id => decide (id ∉ id₀ :: rest))).filterMap (fun id => u.sent[id]?) ++
              if pkt₁.pkt.dest ∈ Alive then
                (mkTimedPackets pkt₁.pkt.dest t out.outgoing).filter
                  (fun pkt => decide (pkt.pkt.dest ∈ Alive))
              else [] := by
          intro u id₀ rest out hlu hrest_lt
          set uIns : ObjectState P S M V := { u with delivered := insert id₀ u.delivered }
          set u' := uIns.applyOut pkt₁.pkt.dest t out
          let newPkts := mkTimedPackets pkt₁.pkt.dest t out.outgoing
          have hlen' : u'.sent.length = u.sent.length + newPkts.length := by
            simp [u', uIns, newPkts]
          have hrange' : List.range (u.sent.length + newPkts.length) =
              List.range u.sent.length ++ List.range' u.sent.length newPkts.length := by
            rw [List.range_add, List.range'_eq_map_range]
          have hleft :
              (((List.range u.sent.length).filter (fun id =>
                match u'.sent[id]? with
                | some pkt =>
                  decide (id ∉ u'.delivered ∧ pkt.pkt.src ∈ Alive ∧ pkt.pkt.dest ∈ Alive)
                | none => false)).filter (fun id => decide (id ∉ rest))).filterMap
                (fun id => u'.sent[id]?) =
              ((objPendingAliveIds u Alive).filter
                  (fun id => decide (id ∉ id₀ :: rest))).filterMap (fun id => u.sent[id]?) := by
            have hf : ((List.range u.sent.length).filter (fun id =>
                match u'.sent[id]? with
                | some pkt =>
                  decide (id ∉ u'.delivered ∧ pkt.pkt.src ∈ Alive ∧ pkt.pkt.dest ∈ Alive)
                | none => false)).filter (fun id => decide (id ∉ rest)) =
              (objPendingAliveIds u Alive).filter (fun id => decide (id ∉ id₀ :: rest)) := by
              simp only [objPendingAliveIds, List.filter_filter]
              apply List.filter_congr; intro id hid
              have hlt := List.mem_range.mp hid
              have hget : u'.sent[id]? = u.sent[id]? := by
                simp only [u', ObjectState.applyOut_sent, uIns]
                exact List.getElem?_append_left hlt
              rw [hget]
              cases u.sent[id]? with
              | none => simp
              | some pkt =>
                simp only [u', ObjectState.applyOut_delivered, uIns, Finset.mem_insert,
                  List.mem_cons, not_or]
                by_cases h1 : id = id₀ <;> by_cases h2 : id ∈ u.delivered <;>
                  by_cases h3 : id ∈ rest <;> by_cases h4 : pkt.pkt.src ∈ Alive <;>
                  by_cases h5 : pkt.pkt.dest ∈ Alive <;> simp [h1, h2, h3, h4, h5]
            rw [hf]
            apply list_filterMap_congr; intro id hid
            have hlt : id < u.sent.length :=
              List.mem_range.mp (List.mem_filter.mp (List.mem_filter.mp hid).1).1
            simp only [u', ObjectState.applyOut_sent, uIns]
            exact List.getElem?_append_left hlt
          have hright :
              (((List.range' u.sent.length newPkts.length).filter (fun id =>
                match u'.sent[id]? with
                | some pkt =>
                  decide (id ∉ u'.delivered ∧ pkt.pkt.src ∈ Alive ∧ pkt.pkt.dest ∈ Alive)
                | none => false)).filter (fun id => decide (id ∉ rest))).filterMap
                (fun id => u'.sent[id]?) =
              if pkt₁.pkt.dest ∈ Alive then
                newPkts.filter (fun pkt => decide (pkt.pkt.dest ∈ Alive))
              else [] := by
            have hdrop : ((List.range' u.sent.length newPkts.length).filter (fun id =>
                match u'.sent[id]? with
                | some pkt =>
                  decide (id ∉ u'.delivered ∧ pkt.pkt.src ∈ Alive ∧ pkt.pkt.dest ∈ Alive)
                | none => false)).filter (fun id => decide (id ∉ rest)) =
              (List.range' u.sent.length newPkts.length).filter (fun id =>
                match u'.sent[id]? with
                | some pkt =>
                  decide (id ∉ u'.delivered ∧ pkt.pkt.src ∈ Alive ∧ pkt.pkt.dest ∈ Alive)
                | none => false) := by
              rw [List.filter_eq_self]; intro id hid
              obtain ⟨i, _, rfl⟩ := List.mem_range'.mp (List.mem_filter.mp hid).1
              exact decide_eq_true fun hm => Nat.not_lt.mpr (by omega) (hrest_lt _ hm)
            rw [hdrop]
            have hfull := obj_pendingAlivePkts_append_step uIns Alive pkt₁.pkt.dest t out hlu
            have hfull' : objPendingAlivePkts u' Alive = objPendingAlivePkts uIns Alive ++
                if pkt₁.pkt.dest ∈ Alive then
                  newPkts.filter (fun pkt => decide (pkt.pkt.dest ∈ Alive))
                else [] := hfull
            rw [objPendingAlivePkts, objPendingAliveIds, hlen', hrange', List.filter_append,
              List.filterMap_append] at hfull'
            have hpref_eq : ((List.range uIns.sent.length).filter (fun id =>
                match u'.sent[id]? with
                | some pkt =>
                  decide (id ∉ u'.delivered ∧ pkt.pkt.src ∈ Alive ∧ pkt.pkt.dest ∈ Alive)
                | none => false)).filterMap (fun id => u'.sent[id]?) =
              objPendingAlivePkts uIns Alive := by
              have hf : (List.range uIns.sent.length).filter (fun id =>
                  match u'.sent[id]? with
                  | some pkt =>
                    decide (id ∉ u'.delivered ∧ pkt.pkt.src ∈ Alive ∧ pkt.pkt.dest ∈ Alive)
                  | none => false) = objPendingAliveIds uIns Alive := by
                apply List.filter_congr; intro id hid
                dsimp only [u']
                rw [ObjectState.applyOut_sent, ObjectState.applyOut_delivered,
                  List.getElem?_append_left (List.mem_range.mp hid)]
              rw [hf]
              apply list_filterMap_congr; intro id hid
              simp only [u', ObjectState.applyOut_sent]
              exact List.getElem?_append_left (List.mem_range.mp (List.mem_filter.mp hid).1)
            rw [hpref_eq] at hfull'
            exact List.append_cancel_left hfull'
          simp only [objPendingAliveIds, hlen', hrange', List.filter_append, List.filterMap_append]
          rw [hleft, hright]; rfl
        have hrest₁_lt : ∀ id ∈ rest₁, id < u₁.sent.length := by
          intro id hid
          obtain ⟨_, hg, _⟩ := hok₁ id (List.mem_cons_of_mem id₁ hid)
          by_contra hge; rw [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at hg; cases hg
        have hrest₂_lt : ∀ id ∈ rest₂, id < u₂.sent.length := by
          intro id hid
          obtain ⟨_, hg, _⟩ := hok₂ id (List.mem_cons_of_mem id₂ hid)
          by_contra hge; rw [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at hg; cases hg
        have htail' :
            ((objPendingAliveIds u₁' Alive).filter (fun id => decide (id ∉ rest₁))).filterMap
                (fun id => u₁'.sent[id]?) =
            ((objPendingAliveIds u₂' Alive).filter (fun id => decide (id ∉ rest₂))).filterMap
                (fun id => u₂'.sent[id]?) := by
          rw [hstep₁_eq, hstep₂_eq,
            htail_step u₁ id₁ rest₁ _ hlu₁_ins hrest₁_lt,
            htail_step u₂ id₂ rest₂ _ hlu₂_ins hrest₂_lt, htail]
        refine ih rest₂ u₁' u₂' hnd₁.2 hnd₂.2 hok₁' hok₂' hfm_rest' ?_ ?_ ?_ ?_ ?_ ?_ ?_ htail'
        · intro q hq
          rw [hstep₁_eq, hstep₂_eq, ObjectState.applyOut_proc, ObjectState.applyOut_proc]
          by_cases hqp : q = pkt₁.pkt.dest <;> simp [hqp, hp q hq]
        · intro q hq
          rw [hstep₁_eq, hstep₂_eq]; exact hprop q hq
        · intro q hq
          rw [hstep₁_eq, hstep₂_eq, ObjectState.applyOut_returned, ObjectState.applyOut_returned]
          by_cases hqp : q = pkt₁.pkt.dest
          · subst hqp; simp [hprop _ hq, hret _ hq]
          · simp [hqp, hret q hq]
        · intro q hq; rw [hstep₁_eq]; exact hc₁ q hq
        · intro q hq; rw [hstep₂_eq]; exact hc₂ q hq
        · exact obj_stepAction_delivered_lt π t ⟨pkt₁, hget₁, hnotd₁, hc₁ _ hdest₁⟩ hlu₁
        · exact obj_stepAction_delivered_lt π t ⟨pkt₁, hget₂, hnotd₂, hc₂ _ hdest₁⟩ hlu₂
  have htail_nil : ∀ (u : ObjectState P S M V),
      ((objPendingAliveIds u Alive).filter
          (fun id => decide (id ∉ objPendingAliveIds u Alive))).filterMap
        (fun id => u.sent[id]?) = [] := by
    intro u
    have hflt : (objPendingAliveIds u Alive).filter
        (fun id => decide (id ∉ objPendingAliveIds u Alive)) = [] := by
      rw [List.filter_eq_nil_iff]; intro id hid; simp [hid]
    rw [hflt]; rfl
  exact hgo (objPendingAliveIds s₁ Alive) (objPendingAliveIds s₂ Alive) s₁ s₂
    (objPendingAliveIds_nodup s₁ Alive) (objPendingAliveIds_nodup s₂ Alive)
    (fun _ hid => mem_objPendingAliveIds_iff.mp hid)
    (fun _ hid => mem_objPendingAliveIds_iff.mp hid)
    hag.pending_eq hag.proc_eq hag.proposed_eq hag.returned_eq
    hag.crashed_disj₁ hag.crashed_disj₂ hlt₁ hlt₂ (by rw [htail_nil, htail_nil])

/-- Ticking processes in `Alive` preserves `ObjAliveAgree`. -/
theorem obj_tickAlive_agree {P V S M : Type*} [DecidableEq P]
    (π : ObjectProtocol P V S M) (Alive : Finset P) (t : ℕ) (ps : List P)
    (hps : ∀ p ∈ ps, p ∈ Alive)
    {s₁ s₂ : ObjectState P S M V} (hag : ObjAliveAgree Alive s₁ s₂)
    (hlt₁ : ∀ id ∈ s₁.delivered, id < s₁.sent.length)
    (hlt₂ : ∀ id ∈ s₂.delivered, id < s₂.sent.length) :
    ObjAliveAgree Alive
      (π.stepList t s₁ (ps.map ObjectAction.tick))
      (π.stepList t s₂ (ps.map ObjectAction.tick)) := by
  induction ps generalizing s₁ s₂ with
  | nil => exact hag
  | cons p rest ih =>
    have hpA : p ∈ Alive := hps p List.mem_cons_self
    have hout_eq : π.onTick p t (s₁.proc p) = π.onTick p t (s₂.proc p) := by
      rw [hag.proc_eq p hpA]
    set s₁' := π.stepAction t s₁ (.tick p)
    set s₂' := π.stepAction t s₂ (.tick p)
    have hag' : ObjAliveAgree Alive s₁' s₂' := {
      proc_eq := fun q hq => by
        dsimp only [s₁', s₂']
        rw [ObjectProtocol.stepAction_tick, ObjectProtocol.stepAction_tick,
          ObjectState.applyOut_proc, ObjectState.applyOut_proc, hout_eq]
        by_cases hqp : q = p <;> simp [hqp, hag.proc_eq q hq]
      proposed_eq := fun q hq => hag.proposed_eq q hq
      returned_eq := fun q hq => by
        dsimp only [s₁', s₂']
        rw [ObjectProtocol.stepAction_tick, ObjectProtocol.stepAction_tick,
          ObjectState.applyOut_returned, ObjectState.applyOut_returned, hout_eq]
        by_cases hqp : q = p
        · subst hqp; simp [hag.proposed_eq _ hq, hag.returned_eq _ hq]
        · simp [hqp, hag.returned_eq q hq]
      pending_eq := by
        dsimp only [s₁', s₂']
        rw [ObjectProtocol.stepAction_tick, ObjectProtocol.stepAction_tick,
          obj_pendingAlivePkts_append_step s₁ Alive p t _ hlt₁,
          obj_pendingAlivePkts_append_step s₂ Alive p t _ hlt₂, hag.pending_eq, hout_eq]
      crashed_disj₁ := hag.crashed_disj₁
      crashed_disj₂ := hag.crashed_disj₂ }
    exact ih (fun q hq => hps q (List.mem_cons_of_mem p hq)) hag'
      (obj_stepAction_delivered_lt π t (hag.crashed_disj₁ p hpA) hlt₁)
      (obj_stepAction_delivered_lt π t (hag.crashed_disj₂ p hpA) hlt₂)

/-- One full canonical synchronous object step preserves `ObjAliveAgree`. -/
theorem obj_canonicalSyncEvents_agree {P V S M : Type*} [DecidableEq P]
    (π : ObjectProtocol P V S M) (Alive : Finset P) (aliveOrder : List P)
    (halive : ∀ p ∈ aliveOrder, p ∈ Alive) (t : ℕ)
    {s₁ s₂ : ObjectState P S M V} (hag : ObjAliveAgree Alive s₁ s₂)
    (hlt₁ : ∀ id ∈ s₁.delivered, id < s₁.sent.length)
    (hlt₂ : ∀ id ∈ s₂.delivered, id < s₂.sent.length) :
    ObjAliveAgree Alive
      (π.stepList t s₁ (canonicalObjSyncEvents Alive aliveOrder s₁))
      (π.stepList t s₂ (canonicalObjSyncEvents Alive aliveOrder s₂)) := by
  simp only [canonicalObjSyncEvents, ObjectProtocol.stepList_append]
  have hen₁ : π.ListEnabled t s₁ ((objPendingAliveIds s₁ Alive).map ObjectAction.deliver) :=
    (obj_deliverIds_enabled π t s₁ _ (objPendingAliveIds_nodup s₁ Alive) fun _ hid => by
      obtain ⟨pkt, hg, hnd, _, hd⟩ := mem_objPendingAliveIds_iff.mp hid
      exact ⟨pkt, hg, hnd, hag.crashed_disj₁ _ hd⟩).1
  have hen₂ : π.ListEnabled t s₂ ((objPendingAliveIds s₂ Alive).map ObjectAction.deliver) :=
    (obj_deliverIds_enabled π t s₂ _ (objPendingAliveIds_nodup s₂ Alive) fun _ hid => by
      obtain ⟨pkt, hg, hnd, _, hd⟩ := mem_objPendingAliveIds_iff.mp hid
      exact ⟨pkt, hg, hnd, hag.crashed_disj₂ _ hd⟩).1
  exact obj_tickAlive_agree π Alive t aliveOrder halive
    (obj_deliverPendingAlive_agree π Alive t hag hlt₁ hlt₂)
    (obj_stepList_delivered_lt π t hen₁ hlt₁)
    (obj_stepList_delivered_lt π t hen₂ hlt₂)

/-- Validity of one canonical synchronous object step on `Alive`. -/
theorem obj_canonicalSyncEvents_valid {P V S M : Type*} [DecidableEq P]
    (π : ObjectProtocol P V S M) (Alive : Finset P) (aliveOrder : List P)
    (hnd : aliveOrder.Nodup) (hmem : ∀ p, p ∈ aliveOrder ↔ p ∈ Alive)
    (t : ℕ) (s : ObjectState P S M V) (hdisj : ∀ p ∈ Alive, p ∉ s.crashed) :
    let acts := canonicalObjSyncEvents (V := V) Alive aliveOrder s
    π.ListEnabled t s acts ∧
    (π.stepList t s acts).crashed = s.crashed ∧
    (∀ id pkt, s.sent[id]? = some pkt → pkt.pkt.src ∈ Alive → pkt.pkt.dest ∈ Alive →
      id ∈ (π.stepList t s acts).delivered) ∧
    (∀ p, acts.countP (ObjectAction.isTick p) ≤ 1) ∧
    (∀ p ∈ Alive, .tick p ∈ acts) := by
  have hd := obj_deliverIds_enabled π t s (objPendingAliveIds s Alive)
    (objPendingAliveIds_nodup s Alive) (fun _ hid => by
      obtain ⟨pkt, hg, hnd', _, hdest⟩ := mem_objPendingAliveIds_iff.mp hid
      exact ⟨pkt, hg, hnd', hdisj _ hdest⟩)
  have ht := obj_tickList_enabled π t
    (π.stepList t s ((objPendingAliveIds s Alive).map ObjectAction.deliver)) aliveOrder
    (fun p hp => by rw [hd.2.1]; exact hdisj p ((hmem p).mp hp))
  refine ⟨(ObjectProtocol.listEnabled_append (π := π)).mpr ⟨hd.1, ht.1⟩, ?_, ?_, ?_, ?_⟩
  · dsimp only [canonicalObjSyncEvents]; rw [ObjectProtocol.stepList_append, ht.2.1, hd.2.1]
  · intro id pkt hget hsrc hdest
    dsimp only [canonicalObjSyncEvents]; rw [ObjectProtocol.stepList_append, ht.2.2.1]
    by_cases hdel : id ∈ s.delivered
    · exact π.stepList_delivered_subset t s _ hdel
    · exact hd.2.2 id (mem_objPendingAliveIds_iff.mpr ⟨pkt, hget, hdel, hsrc, hdest⟩)
  · intro p
    dsimp only [canonicalObjSyncEvents]
    rw [List.countP_append]
    have h0 : ((objPendingAliveIds s Alive).map
        (ObjectAction.deliver (P := P) (V := V))).countP (ObjectAction.isTick p) = 0 := by
      rw [List.countP_eq_zero]; intro a ha; obtain ⟨_, _, rfl⟩ := List.mem_map.mp ha
      simp [ObjectAction.isTick_deliver]
    rw [h0, Nat.zero_add]
    exact countP_isTick_map_tick_le_one hnd p
  · intro p hp
    exact List.mem_append_right _ (List.mem_map.mpr ⟨p, (hmem p).mpr hp, rfl⟩)

/-- Actions outside `A` preserve `proc`, `proposed`, `returned`, and `objPendingAlivePkts`. -/
theorem obj_stepList_outside_preserves {P V S M : Type*} [DecidableEq P]
    (π : ObjectProtocol P V S M) (A : Finset P) (t : ℕ)
    (s : ObjectState P S M V) (acts : List (ObjectAction P V))
    (hen : π.ListEnabled t s acts)
    (hlt : ∀ id ∈ s.delivered, id < s.sent.length)
    (hout : ∀ a ∈ acts, match a with
      | .propose p _ => p ∉ A
      | .tick p => p ∉ A
      | .deliver id => ∃ pkt, s.sent[id]? = some pkt ∧ pkt.pkt.dest ∉ A
      | .crash _ => True) :
    (∀ p ∈ A, (π.stepList t s acts).proc p = s.proc p) ∧
    (∀ p ∈ A, (π.stepList t s acts).proposed p = s.proposed p) ∧
    (∀ p ∈ A, (π.stepList t s acts).returned p = s.returned p) ∧
    objPendingAlivePkts (π.stepList t s acts) A = objPendingAlivePkts s A := by
  induction acts generalizing s with
  | nil => exact ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, rfl⟩
  | cons a rest ih =>
    have ha := hout a List.mem_cons_self
    set s1 := π.stepAction t s a
    have hpre := π.stepAction_sent_prefix t s a
    have hrest_out : ∀ b ∈ rest, match b with
        | .propose p _ => p ∉ A
        | .tick p => p ∉ A
        | .deliver id => ∃ pkt, s1.sent[id]? = some pkt ∧ pkt.pkt.dest ∉ A
        | .crash _ => True := by
      intro b hb
      have hnb := hout b (List.mem_cons_of_mem a hb)
      cases b with
      | propose _ _ | tick _ | crash _ => exact hnb
      | deliver id =>
        obtain ⟨pkt, hg, hnd⟩ := hnb
        exact ⟨pkt, list_prefix_getElem?_eq_some hpre hg, hnd⟩
    obtain ⟨hp', hpr', hrt', hpend'⟩ :=
      ih s1 hen.2 (obj_stepAction_delivered_lt π t hen.1 hlt) hrest_out
    cases a with
    | crash _ => exact ⟨hp', hpr', hrt', hpend'⟩
    | propose p v =>
      have hp_notA : p ∉ A := ha
      refine ⟨fun q hq => ?_, fun q hq => ?_, fun q hq => ?_, ?_⟩
      · rw [ObjectProtocol.stepList_cons, hp' q hq]
        have hne : q ≠ p := fun h => hp_notA (h ▸ hq)
        simp [s1, ObjectProtocol.stepAction_propose, hne]
      · rw [ObjectProtocol.stepList_cons, hpr' q hq]
        have hne : q ≠ p := fun h => hp_notA (h ▸ hq)
        simp [s1, ObjectProtocol.stepAction_propose, hne]
      · rw [ObjectProtocol.stepList_cons, hrt' q hq]
        have hne : q ≠ p := fun h => hp_notA (h ▸ hq)
        simp [s1, ObjectProtocol.stepAction_propose, hne]
      · rw [ObjectProtocol.stepList_cons, hpend']
        let sInv : ObjectState P S M V :=
          { s with proposed := fun q => if q = p then some v else s.proposed q,
                   history := s.history ++ [.inv p () v] }
        change objPendingAlivePkts (sInv.applyOut p t _) A = objPendingAlivePkts s A
        rw [obj_pendingAlivePkts_append_step sInv A p t _ hlt]
        simp [hp_notA]; rfl
    | tick p =>
      have hp_notA : p ∉ A := ha
      refine ⟨fun q hq => ?_, fun q hq => ?_, fun q hq => ?_, ?_⟩
      · rw [ObjectProtocol.stepList_cons, hp' q hq]
        have hne : q ≠ p := fun h => hp_notA (h ▸ hq)
        simp [s1, ObjectProtocol.stepAction_tick, hne]
      · rw [ObjectProtocol.stepList_cons, hpr' q hq]; rfl
      · rw [ObjectProtocol.stepList_cons, hrt' q hq]
        have hne : q ≠ p := fun h => hp_notA (h ▸ hq)
        simp [s1, ObjectProtocol.stepAction_tick, hne]
      · rw [ObjectProtocol.stepList_cons, hpend']
        dsimp only [s1]
        rw [ObjectProtocol.stepAction_tick, obj_pendingAlivePkts_append_step s A p t _ hlt]
        simp [hp_notA]
    | deliver id =>
      obtain ⟨pkt, hget, hdest_notA⟩ := ha
      have hstep_eq : s1 =
          ({ s with delivered := insert id s.delivered } : ObjectState _ _ _ _).applyOut
            pkt.pkt.dest t
            (π.onRecv pkt.pkt.dest t pkt.pkt.src pkt.pkt.body (s.proc pkt.pkt.dest)) :=
        ObjectProtocol.stepAction_deliver_some π hget
      have hlt_id : id < s.sent.length := by
        by_contra hge; rw [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at hget; cases hget
      have hlt_ins : ∀ x ∈ insert id s.delivered, x < s.sent.length := by
        intro x hx; rcases Finset.mem_insert.mp hx with rfl | hm
        · exact hlt_id
        · exact hlt x hm
      have hpend1 : objPendingAlivePkts s1 A = objPendingAlivePkts s A := by
        rw [hstep_eq, obj_pendingAlivePkts_append_step _ A pkt.pkt.dest t _ hlt_ins]
        simp only [hdest_notA, ↓reduceIte, List.append_nil]
        suffices hids :
            objPendingAliveIds
              ({ s with delivered := insert id s.delivered } : ObjectState _ _ _ _) A =
            objPendingAliveIds s A by simp only [objPendingAlivePkts, hids]
        apply List.filter_congr; intro x _
        by_cases hxe : x = id
        · subst hxe; simp [hget, hdest_notA]
        · cases s.sent[x]? <;> simp [Finset.mem_insert, hxe]
      refine ⟨fun q hq => ?_, fun q hq => ?_, fun q hq => ?_,
        by rw [ObjectProtocol.stepList_cons, hpend', hpend1]⟩
      · rw [ObjectProtocol.stepList_cons, hp' q hq, hstep_eq]
        have hne : q ≠ pkt.pkt.dest := fun h => hdest_notA (h ▸ hq)
        simp [hne]
      · rw [ObjectProtocol.stepList_cons, hpr' q hq, hstep_eq]; rfl
      · rw [ObjectProtocol.stepList_cons, hrt' q hq, hstep_eq]
        have hne : q ≠ pkt.pkt.dest := fun h => hdest_notA (h ▸ hq)
        simp [hne]

end Papers.arxiv_2505_03627
