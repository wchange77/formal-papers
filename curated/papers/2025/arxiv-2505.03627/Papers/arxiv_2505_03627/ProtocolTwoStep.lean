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


public import Papers.arxiv_2505_03627.ProtocolTwoStepTask

/-!
# Two-Step Fast Path for Consensus Objects (Theorem 2, "if" Direction)

Constructs explicit `E`-faulty synchronous executions (`syncObjRun`) for
`fastObjectProtocol`, proving that it satisfies the `e`-two-step consensus object
specification (`def:ets-obj`) and `f`-resilience whenever `max (2*e + f - 1) (2*f + 1) ≤ |Π|`.
-/

public section

namespace Papers.arxiv_2505_03627

/-! ### Part 3: Synchronous `E`-Faulty Object Run & Object Upper Bound (Theorem 2 "if") -/

/-- Events scheduled at timestamp `t` from object state `s` in our synchronous `E`-faulty run
where precisely the processes in `S` invoke `propose(v)` at `t = 0`. -/
@[expose] def syncObjEventsAt {P V : Type*} [Fintype P] [DecidableEq P]
    (ord : P ≃ Fin (Fintype.card P)) (Δ : ℕ) (E S : Finset P) (v : V) (pStar : P) (t : ℕ)
    (s : ObjectState P (FastLocalState P V) (FastMsg P V) V) : List (ObjectAction P V) :=
  if t = 0 then
    (faultyList ord E).map .crash ++ (procSubList ord S).map (fun q => .propose q v) ++
      (correctList ord E).map .tick
  else if t % Δ = 0 then
    (readyIdsOrdered Δ E pStar (t / Δ - 1) s.sent s.delivered).map .deliver ++
      (correctList ord E).map .tick
  else
    (correctList ord E).map .tick

/-- Recursive state sequence of the synchronous `E`-faulty object run. -/
@[expose] def syncObjState {P V : Type*} [Fintype P] [DecidableEq P] [LinearOrder V]
    (ord : P ≃ Fin (Fintype.card P)) (Δ f e : ℕ) (E S : Finset P) (v : V) (pStar : P) :
    ℕ → ObjectState P (FastLocalState P V) (FastMsg P V) V
  | 0 => (fastObjectProtocol ord Δ f e).initState
  | t + 1 =>
    let s := syncObjState ord Δ f e E S v pStar t
    (fastObjectProtocol ord Δ f e).stepList t s (syncObjEventsAt ord Δ E S v pStar t s)

/-- Explicit `E`-faulty synchronous `ObjectRun` of `fastObjectProtocol` where processes in `S`
invoke `propose(v)` at `t = 0` and packets from `pStar` are delivered first at `t = Δ`. -/
@[expose] def syncObjRun {P V : Type*} [Fintype P] [DecidableEq P] [LinearOrder V]
    (ord : P ≃ Fin (Fintype.card P)) (Δ f e : ℕ) (E S : Finset P) (v : V) (pStar : P) :
    ObjectRun P V where
  events t := syncObjEventsAt ord Δ E S v pStar t (syncObjState ord Δ f e E S v pStar t)

theorem syncObjRun_stateBefore {P V : Type*} [Fintype P] [DecidableEq P] [LinearOrder V]
    (ord : P ≃ Fin (Fintype.card P)) (Δ f e : ℕ) (E S : Finset P) (v : V) (pStar : P)
    (t : ℕ) :
    (syncObjRun ord Δ f e E S v pStar).stateBefore (fastObjectProtocol ord Δ f e) t =
      syncObjState ord Δ f e E S v pStar t := by
  induction t with
  | zero => rfl
  | succ k ih =>
    change (fastObjectProtocol ord Δ f e).stepList k
        ((syncObjRun ord Δ f e E S v pStar).stateBefore (fastObjectProtocol ord Δ f e) k)
        (syncObjEventsAt ord Δ E S v pStar k (syncObjState ord Δ f e E S v pStar k)) =
      (fastObjectProtocol ord Δ f e).stepList k
        (syncObjState ord Δ f e E S v pStar k)
        (syncObjEventsAt ord Δ E S v pStar k (syncObjState ord Δ f e E S v pStar k))
    rw [ih]

theorem obj_stepList_crash_list {P V S M : Type*} [DecidableEq P]
    (π : ObjectProtocol P V S M) (t : ℕ) (s : ObjectState P S M V) (ps : List P)
    (hnd : ps.Nodup) (hdisj : ∀ q ∈ ps, q ∉ s.crashed) :
    π.ListEnabled t s (ps.map .crash) ∧
      (π.stepList t s (ps.map .crash)).crashed = s.crashed ∪ ps.toFinset ∧
      (π.stepList t s (ps.map .crash)).proc = s.proc ∧
      (π.stepList t s (ps.map .crash)).sent = s.sent ∧
      (π.stepList t s (ps.map .crash)).delivered = s.delivered ∧
      (π.stepList t s (ps.map .crash)).proposed = s.proposed := by
  induction ps generalizing s with
  | nil => exact ⟨trivial, by simp [ObjectProtocol.stepList_nil], rfl, rfl, rfl, rfl⟩
  | cons p rest ih =>
    obtain ⟨hnot_in, hnd_rest⟩ := List.nodup_cons.mp hnd
    have hdisj_rest : ∀ q ∈ rest, q ∉ insert p s.crashed := by
      intro q hq hm
      rcases Finset.mem_insert.mp hm with rfl | hcr
      · exact hnot_in hq
      · exact hdisj q (List.mem_cons_of_mem p hq) hcr
    obtain ⟨hen, hcr, hp, hs, hd, hpr⟩ := ih { s with crashed := insert p s.crashed } hnd_rest
      hdisj_rest
    refine ⟨⟨hdisj p List.mem_cons_self, hen⟩, ?_, hp, hs, hd, hpr⟩
    rw [List.map_cons, ObjectProtocol.stepList_cons]
    change (π.stepList t { s with crashed := insert p s.crashed } (rest.map .crash)).crashed = _
    rw [hcr]; ext q; simp

theorem obj_stepList_propose_list {P V S M : Type*} [DecidableEq P]
    (π : ObjectProtocol P V S M) (t : ℕ) (s : ObjectState P S M V) (ps : List P) (v : V)
    (hnd : ps.Nodup) (hnc : ∀ q ∈ ps, q ∉ s.crashed)
    (hnone : ∀ q ∈ ps, s.proposed q = none) :
    π.ListEnabled t s (ps.map fun q => .propose q v) ∧
      (π.stepList t s (ps.map fun q => .propose q v)).crashed = s.crashed ∧
      ∀ q ∈ ps, (π.stepList t s (ps.map fun q => .propose q v)).proposed q = some v := by
  induction ps generalizing s with
  | nil => exact ⟨trivial, rfl, fun _ h => by cases h⟩
  | cons p rest ih =>
    obtain ⟨hnot_in, hnd_rest⟩ := List.nodup_cons.mp hnd
    let s1 := π.stepAction t s (.propose p v)
    have hcr1 : s1.crashed = s.crashed := rfl
    have hpr1 : ∀ q, s1.proposed q = if q = p then some v else s.proposed q := fun _ => rfl
    obtain ⟨hen, hcr, hpr⟩ := ih s1 hnd_rest
      (fun q hq => hcr1.symm ▸ hnc q (List.mem_cons_of_mem p hq))
      (fun q hq => by
        rw [hpr1]
        have hne : q ≠ p := fun h => hnot_in (h ▸ hq)
        simp [hne, hnone q (List.mem_cons_of_mem p hq)])
    refine ⟨⟨⟨hnc p List.mem_cons_self, hnone p List.mem_cons_self⟩, hen⟩, hcr.trans hcr1,
      fun q hq => ?_⟩
    rcases List.mem_cons.mp hq with hqp | hmr
    · subst hqp
      -- `proposed q = some v` is never cleared by subsequent proposes for `r ≠ q`.
      have hkeep : ∀ (s0 : ObjectState P S M V) (qs : List P),
          q ∉ qs → s0.proposed q = some v →
          (π.stepList t s0 (qs.map fun r => .propose r v)).proposed q = some v := by
        intro s0 qs; induction qs generalizing s0 with
        | nil => intro _ h; exact h
        | cons r rs ihr =>
          intro hnot h0
          have hne : q ≠ r := fun h => hnot (h ▸ List.mem_cons_self)
          exact ihr _ (fun h => hnot (List.mem_cons_of_mem r h))
            (by simp [ObjectProtocol.stepAction_propose, ObjectState.applyOut_proposed, hne, h0])
      exact hkeep s1 rest hnot_in (by simp [hpr1])
    · exact hpr q hmr

theorem obj_stepList_tick_list {P V S M : Type*} [DecidableEq P]
    (π : ObjectProtocol P V S M) (t : ℕ) (s : ObjectState P S M V) (ps : List P)
    (hnc : ∀ q ∈ ps, q ∉ s.crashed) :
    π.ListEnabled t s (ps.map .tick) ∧
      (π.stepList t s (ps.map .tick)).crashed = s.crashed := by
  induction ps generalizing s with
  | nil => exact ⟨trivial, rfl⟩
  | cons p rest ih =>
    have hcr1 : (π.stepAction t s (.tick p)).crashed = s.crashed := rfl
    obtain ⟨hen, hcr⟩ := ih (π.stepAction t s (.tick p))
      (fun q hq => hcr1.symm ▸ hnc q (List.mem_cons_of_mem p hq))
    exact ⟨⟨hnc p List.mem_cons_self, hen⟩, hcr.trans hcr1⟩

theorem obj_stepList_deliver_list {P V S M : Type*} [DecidableEq P]
    (π : ObjectProtocol P V S M) (t : ℕ) (s : ObjectState P S M V) (ids : List ℕ)
    (hnd : ids.Nodup)
    (hready : ∀ id ∈ ids, ∃ pkt, s.sent[id]? = some pkt ∧
      id ∉ s.delivered ∧ pkt.pkt.dest ∉ s.crashed) :
    π.ListEnabled t s (ids.map .deliver) ∧
      (π.stepList t s (ids.map .deliver)).crashed = s.crashed ∧
      ∀ id ∈ ids, id ∈ (π.stepList t s (ids.map .deliver)).delivered := by
  induction ids generalizing s with
  | nil => exact ⟨trivial, rfl, fun _ h => by cases h⟩
  | cons id rest ih =>
    obtain ⟨hnot_in, hnd_rest⟩ := List.nodup_cons.mp hnd
    obtain ⟨pkt0, hget0, hndel0, hnc0⟩ := hready id List.mem_cons_self
    let s1 := π.stepAction t s (.deliver id)
    have hpref : s.sent <+: s1.sent := π.stepAction_sent_prefix t s (.deliver id)
    have hcr1 : s1.crashed = s.crashed := by
      dsimp only [s1]; rw [ObjectProtocol.stepAction_deliver_some π hget0]; rfl
    have hdel1 : s1.delivered = insert id s.delivered := by
      dsimp only [s1]; rw [ObjectProtocol.stepAction_deliver_some π hget0]; rfl
    have hready_rest : ∀ id' ∈ rest, ∃ pkt, s1.sent[id']? = some pkt ∧
        id' ∉ s1.delivered ∧ pkt.pkt.dest ∉ s1.crashed := by
      intro id' hm'
      obtain ⟨pkt', hget', hnd', hnc'⟩ := hready id' (List.mem_cons_of_mem id hm')
      refine ⟨pkt', getElem?_of_prefix hpref hget', ?_, hcr1.symm ▸ hnc'⟩
      rw [hdel1, Finset.mem_insert]; rintro (rfl | h)
      · exact hnot_in hm'
      · exact hnd' h
    obtain ⟨hen, hcr, hdel⟩ := ih s1 hnd_rest hready_rest
    refine ⟨⟨⟨pkt0, hget0, hndel0, hnc0⟩, hen⟩, hcr.trans hcr1, fun id' hm' => ?_⟩
    rcases List.mem_cons.mp hm' with rfl | hmr
    · exact π.stepList_delivered_subset t s1 (rest.map .deliver)
        (by rw [hdel1]; exact Finset.mem_insert_self id' s.delivered)
    · exact hdel id' hmr

theorem syncObjRun_isEFaultySync {P V : Type*} [Fintype P] [DecidableEq P] [LinearOrder V]
    {ord : P ≃ Fin (Fintype.card P)} {Δ f e : ℕ} (hΔ : 0 < Δ)
    {E S : Finset P} (hdisj : Disjoint S E) (v : V) (pStar : P) :
    (syncObjRun ord Δ f e E S v pStar).IsEFaultySync (fastObjectProtocol ord Δ f e) Δ E := by
  let π := fastObjectProtocol (V := V) ord Δ f e
  let r := syncObjRun ord Δ f e E S v pStar
  have hcr_en : ∀ t,
      π.ListEnabled t (syncObjState ord Δ f e E S v pStar t)
        (syncObjEventsAt ord Δ E S v pStar t (syncObjState ord Δ f e E S v pStar t)) ∧
      (syncObjState ord Δ f e E S v pStar (t + 1)).crashed = E := by
    intro t
    induction t with
    | zero =>
      dsimp only [syncObjState, syncObjEventsAt]
      simp only [ite_true]
      obtain ⟨hen_c, hcr_c, _, _, _, hpr_c⟩ := obj_stepList_crash_list π 0 π.initState
        (faultyList ord E) (faultyList_nodup ord E) (fun _ _ => Finset.notMem_empty _)
      have hcr_eq : (π.stepList 0 π.initState ((faultyList ord E).map .crash)).crashed = E := by
        rw [hcr_c]; ext q; simp [mem_faultyList_iff]
      let sC := π.stepList 0 π.initState ((faultyList ord E).map .crash)
      obtain ⟨hen_p, hcr_p, _⟩ := obj_stepList_propose_list π 0 sC (procSubList ord S) v
        (procSubList_nodup ord S)
        (fun q hq => by
          rw [hcr_eq]; exact Finset.disjoint_left.mp hdisj ((mem_procSubList_iff ord S q).mp hq))
        (fun q _ => by rw [hpr_c]; rfl)
      obtain ⟨hen_t, hcr_t⟩ := obj_stepList_tick_list π 0
        (π.stepList 0 sC ((procSubList ord S).map fun q => .propose q v)) (correctList ord E)
        (fun q hq => by rw [hcr_p, hcr_eq]; exact (mem_correctList_iff ord E q).mp hq)
      refine ⟨(π.listEnabled_append).mpr
        ⟨(π.listEnabled_append).mpr ⟨hen_c, hen_p⟩, ?_⟩, ?_⟩
      · rw [ObjectProtocol.stepList_append]; exact hen_t
      · rw [ObjectProtocol.stepList_append, ObjectProtocol.stepList_append]
        exact hcr_t.trans (hcr_p.trans hcr_eq)
    | succ k ih =>
      have hcr_k : (syncObjState ord Δ f e E S v pStar (k + 1)).crashed = E := ih.2
      dsimp only [syncObjState, syncObjEventsAt]
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
      by_cases hmod : (k + 1) % Δ = 0
      · simp only [hmod, ↓reduceIte]
        obtain ⟨hen_d, hcr_d, _⟩ := obj_stepList_deliver_list π (k + 1)
          (syncObjState ord Δ f e E S v pStar (k + 1))
          (readyIdsOrdered Δ E pStar ((k + 1) / Δ - 1) _ _)
          (readyIdsOrdered_nodup Δ E pStar ((k + 1) / Δ - 1) _ _)
          (fun id hid => by
            obtain ⟨pkt, hget, hne, hnd, _⟩ := mem_readyIdsOrdered_iff.mp hid
            exact ⟨pkt, hget, hnd, by rw [hcr_k]; exact hne⟩)
        obtain ⟨hen_t, hcr_t⟩ := obj_stepList_tick_list π (k + 1) _ (correctList ord E)
          (fun q hq => by rw [hcr_d, hcr_k]; exact (mem_correctList_iff ord E q).mp hq)
        exact ⟨(π.listEnabled_append).mpr ⟨hen_d, hen_t⟩,
          by rw [ObjectProtocol.stepList_append]; exact hcr_t.trans (hcr_d.trans hcr_k)⟩
      · simp only [hmod, ↓reduceIte]
        obtain ⟨hen_t, hcr_t⟩ := obj_stepList_tick_list π (k + 1) _ (correctList ord E)
          (fun q hq => by rw [hcr_k]; exact (mem_correctList_iff ord E q).mp hq)
        exact ⟨hen_t, hcr_t.trans hcr_k⟩
  have hcrashed_eq : ∀ t, (r.stateAfter π t).crashed = E := by
    intro t; rw [ObjectRun.stateAfter_eq, ← ObjectRun.stateBefore_succ, syncObjRun_stateBefore]
    exact (hcr_en t).2
  have hcorr_eq : ∀ p, p ∈ r.Correct π ↔ p ∉ E := by
    intro p; rw [ObjectRun.mem_correct_iff]; simp [hcrashed_eq]
  have hget_lt : ∀ t (id : ℕ) (pkt : TimedPacket P (FastMsg P V)),
      (syncObjState ord Δ f e E S v pStar (t + 1)).sent[id]? = some pkt →
      pkt.sendTime < t → (syncObjState ord Δ f e E S v pStar t).sent[id]? = some pkt := by
    intro t id pkt hget hlt
    dsimp only [syncObjState] at hget
    obtain ⟨rest, hrest⟩ := π.stepList_sent_prefix t (syncObjState ord Δ f e E S v pStar t)
      (syncObjEventsAt ord Δ E S v pStar t (syncObjState ord Δ f e E S v pStar t))
    by_cases hid : id < (syncObjState ord Δ f e E S v pStar t).sent.length
    · rw [← hrest, List.getElem?_append_left hid] at hget; exact hget
    · have hlen := Nat.le_of_not_lt hid
      rw [← hrest, List.getElem?_append_right hlen] at hget
      have hmem_rest : pkt ∈ rest := List.mem_of_getElem? hget
      have hst_rest : ∀ (s : ObjectState P (FastLocalState P V) (FastMsg P V) V)
          (acts : List (ObjectAction P V)) (suffix : List (TimedPacket P (FastMsg P V))),
          (π.stepList t s acts).sent = s.sent ++ suffix →
          ∀ p0 ∈ suffix, p0.sendTime = t := by
        intro s acts; induction acts generalizing s with
        | nil =>
          intro suf hsuf p0 hp0
          rw [ObjectProtocol.stepList_nil] at hsuf
          have hnil : suf = [] := by simpa using hsuf.symm
          subst hnil; cases hp0
        | cons a as iha =>
          intro suf hsuf p0 hp0
          obtain ⟨suf1, hsuf1⟩ := π.stepAction_sent_prefix t s a
          obtain ⟨suf2, hsuf2⟩ := π.stepList_sent_prefix t (π.stepAction t s a) as
          have heq : suf = suf1 ++ suf2 := List.append_cancel_left (by
            rw [← List.append_assoc, hsuf1, hsuf2, ← hsuf]; rfl)
          rw [heq, List.mem_append] at hp0
          rcases hp0 with h1 | h2
          · cases a with
            | crash _ =>
              rw [ObjectProtocol.stepAction_crash] at hsuf1
              have : suf1 = [] := by simpa using hsuf1
              subst this; cases h1
            | tick _ =>
              rw [ObjectProtocol.stepAction_tick, ObjectState.applyOut_sent] at hsuf1
              have : suf1 = mkTimedPackets _ t _ := List.append_cancel_left hsuf1
              rw [this] at h1; exact (mem_mkTimedPackets_iff.mp h1).2.1
            | propose _ _ =>
              rw [ObjectProtocol.stepAction_propose, ObjectState.applyOut_sent] at hsuf1
              have : suf1 = mkTimedPackets _ t _ := List.append_cancel_left hsuf1
              rw [this] at h1; exact (mem_mkTimedPackets_iff.mp h1).2.1
            | deliver id0 =>
              cases hget0 : s.sent[id0]? with
              | none =>
                rw [ObjectProtocol.stepAction_deliver_none π hget0] at hsuf1
                have : suf1 = [] := by simpa using hsuf1
                subst this; cases h1
              | some _ =>
                rw [ObjectProtocol.stepAction_deliver_some π hget0,
                  ObjectState.applyOut_sent] at hsuf1
                have : suf1 = mkTimedPackets _ t _ := List.append_cancel_left hsuf1
                rw [this] at h1; exact (mem_mkTimedPackets_iff.mp h1).2.1
          · exact iha (π.stepAction t s a) suf2 hsuf2.symm p0 h2
      have := hst_rest _ _ rest hrest.symm pkt hmem_rest; omega
  have hdel_all : ∀ k id pkt,
      (syncObjState ord Δ f e E S v pStar ((k + 1) * Δ + 1)).sent[id]? = some pkt →
      pkt.pkt.dest ∉ E → roundOf Δ pkt.sendTime ≤ k →
      id ∈ (syncObjState ord Δ f e E S v pStar ((k + 1) * Δ + 1)).delivered := by
    intro k; induction k with
    | zero =>
      intro id pkt hget hne hle
      have hr0 : roundOf Δ pkt.sendTime = 0 := Nat.le_zero.mp hle
      have hlt_d : pkt.sendTime < 1 * Δ := by
        rw [roundOf_eq_div] at hr0
        have hdm := Nat.div_add_mod pkt.sendTime Δ
        rw [hr0, Nat.mul_zero, Nat.zero_add] at hdm
        have := Nat.mod_lt pkt.sendTime hΔ; omega
      have hget_pre := hget_lt (1 * Δ) id pkt hget hlt_d
      by_cases halr : id ∈ (syncObjState ord Δ f e E S v pStar (1 * Δ)).delivered
      · exact π.stepList_delivered_subset (1 * Δ) _ _ halr
      · have hne0 : (1 * Δ) ≠ 0 := by omega
        have hmod : (1 * Δ) % Δ = 0 := Nat.mul_mod_left 1 Δ
        have hdiv : (1 * Δ) / Δ - 1 = 0 := by rw [Nat.mul_div_cancel 1 hΔ]
        have hmem_ids : id ∈ readyIdsOrdered Δ E pStar ((1 * Δ) / Δ - 1)
            (syncObjState ord Δ f e E S v pStar (1 * Δ)).sent
            (syncObjState ord Δ f e E S v pStar (1 * Δ)).delivered :=
          mem_readyIdsOrdered_iff.mpr ⟨pkt, hget_pre, hne, halr, hdiv.symm ▸ hr0⟩
        dsimp only [syncObjState, syncObjEventsAt]
        simp only [hne0, ↓reduceIte, hmod]
        rw [ObjectProtocol.stepList_append]
        apply π.stepList_delivered_subset (1 * Δ) _ _
        have hcr_d : (syncObjState ord Δ f e E S v pStar (1 * Δ)).crashed = E := by
          have : 1 * Δ = (1 * Δ - 1) + 1 := by omega
          rw [this]; exact (hcr_en (1 * Δ - 1)).2
        exact (obj_stepList_deliver_list π (1 * Δ) _ _
          (readyIdsOrdered_nodup Δ E pStar _ _ _)
          (fun id' hid' => by
            obtain ⟨pkt', hg', hne', hnd', _⟩ := mem_readyIdsOrdered_iff.mp hid'
            exact ⟨pkt', hg', hnd', by rw [hcr_d]; exact hne'⟩)).2.2 id hmem_ids
    | succ k ih =>
      intro id pkt hget hne hle
      have hlt_d : pkt.sendTime < (k + 2) * Δ := by
        rw [roundOf_eq_div] at hle
        have := Nat.div_add_mod pkt.sendTime Δ
        have := Nat.mod_lt pkt.sendTime hΔ
        have : Δ * (pkt.sendTime / Δ) ≤ Δ * (k + 1) := Nat.mul_le_mul_left Δ hle
        have : Δ * (k + 1) + Δ = (k + 2) * Δ := by
          rw [Nat.mul_comm Δ (k + 1), ← Nat.succ_mul]
        omega
      have hget_pre := hget_lt ((k + 2) * Δ) id pkt hget hlt_d
      by_cases hlt_k : roundOf Δ pkt.sendTime ≤ k
      · have hlt_prev : pkt.sendTime < (k + 1) * Δ + 1 := by
          rw [roundOf_eq_div] at hlt_k
          have := Nat.div_add_mod pkt.sendTime Δ
          have := Nat.mod_lt pkt.sendTime hΔ
          have : Δ * (pkt.sendTime / Δ) ≤ Δ * k := Nat.mul_le_mul_left Δ hlt_k
          have : Δ * k + Δ = (k + 1) * Δ := by rw [Nat.mul_comm Δ k, Nat.add_mul, Nat.one_mul]
          omega
        have hpull : ∀ m, (k + 1) * Δ + 1 ≤ m →
            (syncObjState ord Δ f e E S v pStar m).sent[id]? = some pkt →
            (syncObjState ord Δ f e E S v pStar ((k + 1) * Δ + 1)).sent[id]? = some pkt := by
          intro m hge_m; induction m with
          | zero => omega
          | succ m' ihm =>
            intro hgm
            by_cases heq : m' + 1 = (k + 1) * Δ + 1
            · exact heq ▸ hgm
            · exact ihm (by omega) (hget_lt m' id pkt hgm (by omega))
        have hget_prev := hpull ((k + 2) * Δ) (by
          have : (k + 2) * Δ = (k + 1) * Δ + Δ := Nat.succ_mul (k + 1) Δ
          omega) hget_pre
        have hdel_prev := ih id pkt hget_prev hne hlt_k
        have hmono : ∀ a b, a ≤ b →
            (syncObjState ord Δ f e E S v pStar a).delivered ⊆
            (syncObjState ord Δ f e E S v pStar b).delivered := by
          intro a b hab; induction hab with
          | refl => exact Finset.Subset.refl _
          | step _ ihs => exact ihs.trans (π.stepList_delivered_subset _ _ _)
        exact hmono _ _ (by
          have : (k + 1 + 1) * Δ = (k + 1) * Δ + Δ := Nat.succ_mul (k + 1) Δ
          omega) hdel_prev
      · have hr_eq : roundOf Δ pkt.sendTime = k + 1 := by omega
        by_cases halr : id ∈ (syncObjState ord Δ f e E S v pStar ((k + 2) * Δ)).delivered
        · exact π.stepList_delivered_subset ((k + 2) * Δ) _ _ halr
        · have hne0 : (k + 2) * Δ ≠ 0 := by
            have : 0 < (k + 2) * Δ := Nat.mul_pos (by omega) hΔ; omega
          have hmod : ((k + 2) * Δ) % Δ = 0 := Nat.mul_mod_left (k + 2) Δ
          have hdiv : ((k + 2) * Δ) / Δ - 1 = k + 1 := by
            rw [Nat.mul_div_cancel (k + 2) hΔ]; omega
          have hmem_ids : id ∈ readyIdsOrdered Δ E pStar (((k + 2) * Δ) / Δ - 1)
              (syncObjState ord Δ f e E S v pStar ((k + 2) * Δ)).sent
              (syncObjState ord Δ f e E S v pStar ((k + 2) * Δ)).delivered :=
            mem_readyIdsOrdered_iff.mpr ⟨pkt, hget_pre, hne, halr, hdiv.symm ▸ hr_eq⟩
          dsimp only [syncObjState, syncObjEventsAt]
          simp only [hne0, ↓reduceIte, hmod]
          rw [ObjectProtocol.stepList_append]
          apply π.stepList_delivered_subset ((k + 2) * Δ) _ _
          have hcr_d : (syncObjState ord Δ f e E S v pStar ((k + 2) * Δ)).crashed = E := by
            have : (k + 2) * Δ = ((k + 2) * Δ - 1) + 1 := by omega
            rw [this]; exact (hcr_en ((k + 2) * Δ - 1)).2
          exact (obj_stepList_deliver_list π ((k + 2) * Δ) _ _
            (readyIdsOrdered_nodup Δ E pStar _ _ _)
            (fun id' hid' => by
              obtain ⟨pkt', hg', hne', hnd', _⟩ := mem_readyIdsOrdered_iff.mp hid'
              exact ⟨pkt', hg', hnd', by rw [hcr_d]; exact hne'⟩)).2.2 id hmem_ids
  refine {
    valid := {
      enabled := fun t => by rw [syncObjRun_stateBefore]; exact (hcr_en t).1
      tick_nodup := fun t p => by
        dsimp only [r, syncObjRun, syncObjEventsAt]
        have htick_cnt :
            ((correctList ord E).map (ObjectAction.tick (V := V))).countP
              (ObjectAction.isTick p) ≤ 1 := by
          have hnd : ((correctList ord E).map (ObjectAction.tick (V := V))).Nodup :=
            (correctList_nodup ord E).map (fun _ _ h => by injection h)
          have heq : ((correctList ord E).map (ObjectAction.tick (V := V))).countP
              (ObjectAction.isTick p) =
              ((correctList ord E).map (ObjectAction.tick (V := V))).count (.tick p) := by
            rw [List.countP_eq_length_filter, List.count_eq_length_filter]
            congr 1; apply List.filter_congr; intro a _
            cases a with
            | crash _ | propose _ _ | deliver _ => rfl
            | tick q =>
              simp only [ObjectAction.isTick_tick]
              by_cases h : q = p <;> simp [h, Ne.symm]
          rw [heq]; exact List.nodup_iff_count_le_one.mp hnd (.tick p)
        split_ifs
        · rw [List.countP_append, List.countP_append]
          have h0 : ((faultyList ord E).map (ObjectAction.crash (V := V))).countP
              (ObjectAction.isTick p) = 0 :=
            List.countP_eq_zero.mpr (fun a ha => by
              obtain ⟨_, _, rfl⟩ := List.mem_map.mp ha; simp)
          have h1 : ((procSubList ord S).map fun q => ObjectAction.propose q v).countP
              (ObjectAction.isTick p) = 0 :=
            List.countP_eq_zero.mpr (fun a ha => by
              obtain ⟨_, _, rfl⟩ := List.mem_map.mp ha; simp)
          omega
        · rw [List.countP_append]
          have h0 : ∀ l : List ℕ,
              (l.map (ObjectAction.deliver (V := V))).countP (ObjectAction.isTick p) = 0 :=
            fun l => List.countP_eq_zero.mpr (fun a ha => by
              obtain ⟨_, _, rfl⟩ := List.mem_map.mp ha; simp)
          rw [h0]; omega
        · exact htick_cnt
      tick_live := fun t p hp => by
        have hne : p ∉ E := (hcorr_eq p).mp hp
        have hmem : ObjectAction.tick p ∈ (correctList ord E).map (ObjectAction.tick (V := V)) :=
          List.mem_map.mpr ⟨p, (mem_correctList_iff ord E p).mpr hne, rfl⟩
        dsimp only [r, syncObjRun, syncObjEventsAt]
        split_ifs
        · exact List.mem_append_right _ hmem
        · exact List.mem_append_right _ hmem
        · exact hmem
      fault_bound := ⟨E, le_rfl, fun p hp => by
        obtain ⟨t, ht⟩ := (ObjectRun.mem_faulty_iff π r p).mp hp
        exact hcrashed_eq t ▸ ht⟩
      partial_sync := ⟨0, fun t id pkt hget _ hdst htime => by
        have hne : pkt.pkt.dest ∉ E := (hcorr_eq pkt.pkt.dest).mp hdst
        let k := roundOf Δ pkt.sendTime
        have hkd_le : (k + 1) * Δ ≤ t := by
          dsimp only [k]; rw [roundOf_eq_div]
          have h1 : (pkt.sendTime / Δ) * Δ ≤ pkt.sendTime := Nat.div_mul_le_self pkt.sendTime Δ
          have h2 : (pkt.sendTime / Δ + 1) * Δ = (pkt.sendTime / Δ) * Δ + Δ := by
            rw [Nat.add_mul, Nat.one_mul]
          omega
        rw [ObjectRun.stateAfter_eq, ← ObjectRun.stateBefore_succ,
          syncObjRun_stateBefore] at hget ⊢
        have hlt_k : pkt.sendTime < (k + 1) * Δ + 1 := by
          dsimp only [k]; rw [roundOf_eq_div]
          have := Nat.div_add_mod pkt.sendTime Δ
          have := Nat.mod_lt pkt.sendTime hΔ
          have : (pkt.sendTime / Δ + 1) * Δ = Δ * (pkt.sendTime / Δ) + Δ := by
            rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm]
          omega
        have hpull : ∀ m, (k + 1) * Δ + 1 ≤ m →
            (syncObjState ord Δ f e E S v pStar m).sent[id]? = some pkt →
            (syncObjState ord Δ f e E S v pStar ((k + 1) * Δ + 1)).sent[id]? = some pkt := by
          intro m hge_m; induction m with
          | zero => omega
          | succ m' ihm =>
            intro hgm
            by_cases heq : m' + 1 = (k + 1) * Δ + 1
            · exact heq ▸ hgm
            · exact ihm (by omega) (hget_lt m' id pkt hgm (by omega))
        have hdel_k := hdel_all k id pkt (hpull (t + 1) (by omega) hget) hne le_rfl
        have hmono : ∀ a b, a ≤ b →
            (syncObjState ord Δ f e E S v pStar a).delivered ⊆
            (syncObjState ord Δ f e E S v pStar b).delivered := by
          intro a b hab; induction hab with
          | refl => exact Finset.Subset.refl _
          | step _ ihs => exact ihs.trans (π.stepList_delivered_subset _ _ _)
        exact hmono _ _ (by omega) hdel_k⟩ }
    crashed_eq := hcrashed_eq
    no_step_faulty := fun p hp t => by
      constructor
      · intro hm; dsimp only [r, syncObjRun, syncObjEventsAt] at hm
        split_ifs at hm
        · rcases List.mem_append.mp hm with h12 | h3
          · rcases List.mem_append.mp h12 with h1 | h2
            · obtain ⟨_, _, hc⟩ := List.mem_map.mp h1; cases hc
            · obtain ⟨_, _, hc⟩ := List.mem_map.mp h2; cases hc
          · obtain ⟨q, hq, heq⟩ := List.mem_map.mp h3
            injection heq with hqp; subst hqp; exact ((mem_correctList_iff ord E q).mp hq) hp
        · rcases List.mem_append.mp hm with h1 | h2
          · obtain ⟨_, _, hc⟩ := List.mem_map.mp h1; cases hc
          · obtain ⟨q, hq, heq⟩ := List.mem_map.mp h2
            injection heq with hqp; subst hqp; exact ((mem_correctList_iff ord E q).mp hq) hp
        · obtain ⟨q, hq, heq⟩ := List.mem_map.mp hm
          injection heq with hqp; subst hqp; exact ((mem_correctList_iff ord E q).mp hq) hp
      · intro w hm; dsimp only [r, syncObjRun, syncObjEventsAt] at hm
        split_ifs at hm
        · rcases List.mem_append.mp hm with h12 | h3
          · rcases List.mem_append.mp h12 with h1 | h2
            · obtain ⟨_, _, hc⟩ := List.mem_map.mp h1; cases hc
            · obtain ⟨q, hq, heq⟩ := List.mem_map.mp h2
              injection heq with hqp _; subst hqp
              exact Finset.disjoint_left.mp hdisj ((mem_procSubList_iff ord S q).mp hq) hp
          · obtain ⟨_, _, hc⟩ := List.mem_map.mp h3; cases hc
        · rcases List.mem_append.mp hm with h1 | h2
          · obtain ⟨_, _, hc⟩ := List.mem_map.mp h1; cases hc
          · obtain ⟨_, _, hc⟩ := List.mem_map.mp h2; cases hc
        · obtain ⟨_, _, hc⟩ := List.mem_map.mp hm; cases hc
    deliver_exact_round := fun t id hm => by
      dsimp only [r, syncObjRun, syncObjEventsAt] at hm
      split_ifs at hm with h0 hmod
      · rcases List.mem_append.mp hm with h12 | h3
        · rcases List.mem_append.mp h12 with h1 | h2
          · obtain ⟨_, _, hc⟩ := List.mem_map.mp h1; cases hc
          · obtain ⟨_, _, hc⟩ := List.mem_map.mp h2; cases hc
        · obtain ⟨_, _, hc⟩ := List.mem_map.mp h3; cases hc
      · rcases List.mem_append.mp hm with h1 | h2
        · obtain ⟨id', hid', heq⟩ := List.mem_map.mp h1
          injection heq with hid_eq; subst hid_eq
          obtain ⟨pkt, hget, _, _, hr⟩ := mem_readyIdsOrdered_iff.mp hid'
          rw [syncObjRun_stateBefore]
          refine ⟨pkt, hget, ?_⟩
          have hdiv_pos : 0 < t / Δ := Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero h0)
            (Nat.dvd_of_mod_eq_zero hmod)) hΔ
          have hmul : (t / Δ) * Δ = t := Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero hmod)
          rw [hr]; have : t / Δ - 1 + 1 = t / Δ := by omega
          rw [this, hmul]
        · obtain ⟨_, _, hc⟩ := List.mem_map.mp h2; cases hc
      · obtain ⟨_, _, hc⟩ := List.mem_map.mp hm; cases hc
    deliver_all_prev_round := fun k id pkt hget hne hle => by
      rw [ObjectRun.stateAfter_eq, ← ObjectRun.stateBefore_succ, syncObjRun_stateBefore] at hget ⊢
      exact hdel_all k id pkt hget hne hle
    deliver_before_local := fun t => by
      dsimp only [r, syncObjRun, syncObjEventsAt]
      split_ifs
      · refine ⟨(faultyList ord E).map .crash,
          (procSubList ord S).map (fun q => .propose q v) ++ (correctList ord E).map .tick,
          fun a ha => by obtain ⟨p, _, rfl⟩ := List.mem_map.mp ha; exact Or.inr ⟨p, rfl⟩,
          fun a ha => by
            rcases List.mem_append.mp ha with h1 | h2
            · obtain ⟨p, _, rfl⟩ := List.mem_map.mp h1; exact Or.inr ⟨p, v, rfl⟩
            · obtain ⟨p, _, rfl⟩ := List.mem_map.mp h2; exact Or.inl ⟨p, rfl⟩,
          by simp [List.append_assoc]⟩
      · exact ⟨_, _,
          (fun a ha => by
            obtain ⟨id, _, rfl⟩ := List.mem_map.mp ha; exact Or.inl ⟨id, rfl⟩),
          (fun a ha => by
            obtain ⟨p, _, rfl⟩ := List.mem_map.mp ha; exact Or.inl ⟨p, rfl⟩), rfl⟩
      · exact ⟨[], _, (fun _ h => by cases h),
          (fun a ha => by
            obtain ⟨p, _, rfl⟩ := List.mem_map.mp ha; exact Or.inl ⟨p, rfl⟩), rfl⟩ }

/-- In `syncObjRun` with `pStar ∈ S`, `Disjoint S E`, `E.card = e`, process `pStar` returns a
decision by `2Δ`. -/
theorem syncObjRun_isTwoStepFor {P V : Type*} [Fintype P] [DecidableEq P] [LinearOrder V]
    {ord : P ≃ Fin (Fintype.card P)} {Δ f e : ℕ} (hΔ : 0 < Δ)
    {E S : Finset P} (hEc : E.card = e) (hdisj : Disjoint S E) {v : V} {pStar : P}
    (hpStar_S : pStar ∈ S) :
    (syncObjRun ord Δ f e E S v pStar).IsTwoStepFor (fastObjectProtocol ord Δ f e) Δ pStar := by
  let π := fastObjectProtocol (V := V) ord Δ f e
  let r := syncObjRun ord Δ f e E S v pStar
  let L := liveRunOfObj ord Δ f e r
  have hpStar : pStar ∉ E := Finset.disjoint_left.mp hdisj hpStar_S
  have hsync := syncObjRun_isEFaultySync (ord := ord) (f := f) (e := e) hΔ hdisj v pStar
  -- First note `(r.stateAfter π (2 * Δ)).proposed pStar = some v`.
  have hprop_2d : (r.stateAfter π (2 * Δ)).proposed pStar = some v := by
    have hprop_0 : (r.stateAfter π 0).proposed pStar = some v := by
      rw [ObjectRun.stateAfter_eq, ← ObjectRun.stateBefore_succ, syncObjRun_stateBefore]
      dsimp only [syncObjState, syncObjEventsAt]; simp only [ite_true]
      rw [ObjectProtocol.stepList_append, ObjectProtocol.stepList_append]
      have htick_keep : ∀ (s0 : ObjectState P (FastLocalState P V) (FastMsg P V) V) (ps : List P),
          (π.stepList 0 s0 (ps.map .tick)).proposed = s0.proposed := by
        intro s0 ps; induction ps generalizing s0 with
        | nil => rfl
        | cons _ _ ih => exact ih _
      rw [htick_keep]
      obtain ⟨_, hcr_c, _, _, _, hpr_c⟩ := obj_stepList_crash_list π 0 π.initState
        (faultyList ord E) (faultyList_nodup ord E) (fun _ _ => Finset.notMem_empty _)
      have hcr_eq : (π.stepList 0 π.initState ((faultyList ord E).map .crash)).crashed = E := by
        rw [hcr_c]; ext q; simp [mem_faultyList_iff]
      exact (obj_stepList_propose_list π 0 _ (procSubList ord S) v (procSubList_nodup ord S)
        (fun q hq => by
          rw [hcr_eq]; exact Finset.disjoint_left.mp hdisj ((mem_procSubList_iff ord S q).mp hq))
        (fun q _ => by rw [hpr_c]; rfl)).2.2 pStar ((mem_procSubList_iff ord S pStar).mpr hpStar_S)
    have hinv1 := hsync.valid.historySyncInv 1
    have hinv2 := hsync.valid.historySyncInv (2 * Δ + 1)
    have hmem1 := (hinv1.mem_inv_iff pStar v).mpr hprop_0
    have hpref := r.stateBefore_history_prefix_mono π (t₁ := 1) (t₂ := 2 * Δ + 1) (by omega)
    exact (hinv2.mem_inv_iff pStar v).mp (hpref.subset hmem1)
  -- Suffices to show `((L.stateBefore (2 * Δ + 1)).proc pStar).decided.isSome = true`.
  suffices hdec :
      ((L.stateBefore true ord Δ f e (2 * Δ + 1)).proc pStar).decided.isSome = true by
    have hdec_o : ((r.stateAfter π (2 * Δ)).proc pStar).decided.isSome = true := by
      rw [ObjectRun.stateAfter_eq, ← ObjectRun.stateBefore_succ,
        ← (liveRunOfObj_stateBefore ord Δ f e r (2 * Δ + 1)).1]
      exact hdec
    have hret_some := (fastObject_state_liveness_inv ord Δ f e r (2 * Δ + 1)).2.1 pStar
      (by
        rw [ObjectRun.stateAfter_eq, ← ObjectRun.stateBefore_succ] at hprop_2d
        rw [hprop_2d]; rfl)
      (by rw [ObjectRun.stateAfter_eq, ← ObjectRun.stateBefore_succ] at hdec_o; exact hdec_o)
    cases hr : (r.stateAfter π (2 * Δ)).returned pStar with
    | none =>
      rw [ObjectRun.stateAfter_eq, ← ObjectRun.stateBefore_succ] at hr
      rw [hr] at hret_some; cases hret_some
    | some w => exact ⟨w, hr⟩
  -- For `isObj = true`, any tick at `t < 2 * Δ` is a complete no-op on `LiveState`!
  have htick_noop : ∀ t, t < 2 * Δ → ∀ (s : LiveState P V),
      liveStepList true ord Δ f e t s ((correctList ord E).map .tick) = s := by
    intro t hlt s
    have hfold : ∀ (ps : List P), liveStepList true ord Δ f e t s (ps.map .tick) = s := by
      intro ps; induction ps with
      | nil => rfl
      | cons p rest ih =>
        have h1 : liveStep true ord Δ f e t s (.tick p) = s := by
          have hout : fastOnTick true ord Δ e p t (s.proc p) =
              { nextState := s.proc p, outgoing := [], decideVal := none } :=
            fastOnTick_lt_two_mul true ord Δ e p t (s.proc p) (by simp) hlt
          rw [liveStep_tick, hout, liveApplyOut_noop]
        rw [List.map_cons, liveStepList_cons, h1]; exact ih
    exact hfold (correctList ord E)
  -- Handle `n - e ≤ 1` vs `2 ≤ n - e`.
  by_cases hsmall : Fintype.card P - e ≤ 1
  · -- At `t = 0`, `.propose pStar v` immediately decides `v`!
    have hmem_p :
        ObjectAction.propose pStar v ∈ (procSubList ord S).map (fun q => .propose q v) :=
      List.mem_map.mpr ⟨pStar, (mem_procSubList_iff ord S pStar).mpr hpStar_S, rfl⟩
    obtain ⟨xs, ys, hsp⟩ := List.append_of_mem hmem_p
    have hnd_p : ((procSubList ord S).map (fun q => ObjectAction.propose q v)).Nodup :=
      (procSubList_nodup ord S).map (fun _ _ h => by injection h)
    have hnot_xs : ObjectAction.propose pStar v ∉ xs := by
      rw [hsp, List.nodup_append] at hnd_p
      exact fun hm => hnd_p.2.2 _ hm _ List.mem_cons_self rfl
    have hcr_noop : ∀ (s : LiveState P V) (ps : List P),
        (liveStepList true ord Δ f e 0 s (ps.map .crash)).proc = s.proc := by
      intro s ps; induction ps generalizing s with | nil => rfl | cons _ _ ih => exact ih _
    have hxs_noop : ∀ (s : LiveState P V) (acts : List (ObjectAction P V)),
        (∀ a ∈ acts, ∃ q, q ≠ pStar ∧ a = .propose q v) →
        (liveStepList true ord Δ f e 0 s acts).proc pStar = s.proc pStar := by
      intro s acts; induction acts generalizing s with
      | nil => intro _; rfl
      | cons a rest ih =>
        intro hall
        obtain ⟨q, hne, rfl⟩ := hall a List.mem_cons_self
        have h1 : (liveStep true ord Δ f e 0 s (.propose q v)).proc pStar = s.proc pStar := by
          simp only [liveStep_propose, liveApplyOut_proc, hne.symm, ↓reduceIte]
        exact (ih _ (fun a' hm' => hall a' (List.mem_cons_of_mem _ hm'))).trans h1
    have hev0 : L.events 0 = (faultyList ord E).map .crash ++
        (procSubList ord S).map (fun q => .propose q v) ++ (correctList ord E).map .tick := by
      dsimp only [L]; rw [liveRunOfObj_events]; dsimp only [r, syncObjRun, syncObjEventsAt]; simp
    have hdec1 : ((L.stateBefore true ord Δ f e 1).proc pStar).decided = some v := by
      change ((liveStepList true ord Δ f e 0 (L.stateBefore true ord Δ f e 0)
        (L.events 0)).proc pStar).decided = some v
      rw [hev0, liveStepList_append, liveStepList_append, hsp, liveStepList_append,
        liveStepList_cons]
      apply (liveStepList_local_mono true ord Δ f e 0 _
        ((correctList ord E).map .tick) pStar).2.2.1
      apply (liveStepList_local_mono true ord Δ f e 0 _ ys pStar).2.2.1
      have hpre : (liveStepList true ord Δ f e 0
          (liveStepList true ord Δ f e 0 (L.stateBefore true ord Δ f e 0)
            ((faultyList ord E).map .crash)) xs).proc pStar = {} := by
        rw [hxs_noop _ xs (fun a ha => by
          have hm : a ∈ (procSubList ord S).map (fun q => ObjectAction.propose q v) :=
            hsp ▸ List.mem_append_left _ ha
          obtain ⟨q, _, rfl⟩ := List.mem_map.mp hm
          exact ⟨q, fun hq => hnot_xs (hq ▸ ha), rfl⟩), hcr_noop]
        rfl
      simp only [liveStep_propose, liveApplyOut_proc, ite_true, hpre]
      rw [fastOnPropose_of_val_none _ _ _ _ _ _ rfl]; simp [hsmall]
    have hdec_end := (liveRun_local_mono true ord Δ f e L (t₁ := 1) (t₂ := 2 * Δ + 1)
      (by omega) pStar).2.2.1 v hdec1
    rw [hdec_end]; rfl
  · -- Main case: `2 ≤ Fintype.card P - e`.
    have ht0 :
        let s1 := L.stateBefore true ord Δ f e 1
        (∀ q, (s1.proc q).bal = 0 ∧ (s1.proc q).val = none ∧
          ((s1.proc q).initial = none ∨ (s1.proc q).initial = some v) ∧
          (q ∈ S → (s1.proc q).initial = some v) ∧
          ∀ r0, (s1.proc q).twoBs 0 v r0 = false) ∧
        (∀ pkt ∈ s1.sent, pkt.sendTime = 0 ∧
          (pkt.pkt.body = .propose v ∨ pkt.pkt.body = .wakeup v)) ∧
        (∀ q, q ≠ pStar → ∃ pkt ∈ s1.sent,
          pkt.pkt.src = pStar ∧ pkt.pkt.dest = q ∧ pkt.pkt.body = .propose v ∧
          pkt.sendTime = 0) := by
      have hprop_fold : ∀ (s : LiveState P V) (ps : List P),
          ps.Nodup →
          (∀ q, (s.proc q).bal = 0 ∧ (s.proc q).val = none ∧
            ((s.proc q).initial = none ∨ (s.proc q).initial = some v) ∧
            ∀ r0, (s.proc q).twoBs 0 v r0 = false) →
          (∀ pkt ∈ s.sent, pkt.sendTime = 0 ∧
            (pkt.pkt.body = .propose v ∨ pkt.pkt.body = .wakeup v)) →
          let s' := liveStepList true ord Δ f e 0 s (ps.map fun q => .propose q v)
          (∀ q, (s'.proc q).bal = 0 ∧ (s'.proc q).val = none ∧
            ((s'.proc q).initial = none ∨ (s'.proc q).initial = some v) ∧
            (q ∈ ps → (s'.proc q).initial = some v) ∧
            ∀ r0, (s'.proc q).twoBs 0 v r0 = false) ∧
          (∀ pkt ∈ s'.sent, pkt.sendTime = 0 ∧
            (pkt.pkt.body = .propose v ∨ pkt.pkt.body = .wakeup v)) ∧
          (∀ p0 ∈ ps, ∀ q, q ≠ p0 → ∃ pkt ∈ s'.sent,
            pkt.pkt.src = p0 ∧ pkt.pkt.dest = q ∧ pkt.pkt.body = .propose v ∧
            pkt.sendTime = 0) := by
        intro s ps; induction ps generalizing s with
        | nil =>
          intro _ h1 h2
          exact ⟨fun q =>
              ⟨(h1 q).1, (h1 q).2.1, (h1 q).2.2.1, fun h => (by cases h), (h1 q).2.2.2⟩,
            h2, fun _ h => (by cases h)⟩
        | cons p rest ih =>
          intro hnd h1 h2
          obtain ⟨hnot_in, hnd_rest⟩ := List.nodup_cons.mp hnd
          let s1 := liveStep true ord Δ f e 0 s (.propose p v)
          let st0 := s.proc p
          have hstep_p : fastOnPropose ord e p 0 v st0 =
              { nextState :=
                  { st0 with
                    knownVal := st0.knownVal.or (some v)
                    initial := some v }
                outgoing := broadcastOthers ord p (.propose v) ++
                  broadcastOthers ord p (.wakeup v)
                decideVal := none } := by
            have hvn : st0.val = none := (h1 p).2.1
            rw [fastOnPropose_of_val_none ord e p 0 v st0 hvn]
            simp only [hsmall, and_false, ↓reduceIte]
          have h1_next : ∀ q, (s1.proc q).bal = 0 ∧ (s1.proc q).val = none ∧
              ((s1.proc q).initial = none ∨ (s1.proc q).initial = some v) ∧
              ∀ r0, (s1.proc q).twoBs 0 v r0 = false := by
            intro q
            by_cases hqp : q = p
            · subst hqp
              refine ⟨?_, ?_, Or.inr ?_, ?_⟩
              · simpa [s1, liveStep_propose, liveApplyOut_proc, st0, hstep_p] using (h1 q).1
              · simpa [s1, liveStep_propose, liveApplyOut_proc, st0, hstep_p] using (h1 q).2.1
              · simp [s1, liveStep_propose, liveApplyOut_proc, st0, hstep_p]
              · simpa [s1, liveStep_propose, liveApplyOut_proc, st0, hstep_p] using (h1 q).2.2.2
            · simpa [s1, liveStep_propose, liveApplyOut_proc, hqp] using h1 q
          have h2_next : ∀ pkt ∈ s1.sent, pkt.sendTime = 0 ∧
              (pkt.pkt.body = .propose v ∨ pkt.pkt.body = .wakeup v) := by
            intro pkt hm
            dsimp only [s1] at hm
            rw [liveStep_propose, liveApplyOut_sent, show s.proc p = st0 from rfl, hstep_p] at hm
            rcases List.mem_append.mp hm with ho | hn
            · exact h2 pkt ho
            · obtain ⟨_, hst, hpair⟩ := mem_mkTimedPackets_iff.mp hn
              rcases List.mem_append.mp hpair with ha | hb
              · exact ⟨hst, Or.inl ((mem_broadcastOthers_iff ord p _ _).mp ha).2⟩
              · exact ⟨hst, Or.inr ((mem_broadcastOthers_iff ord p _ _).mp hb).2⟩
          obtain ⟨ha, hb, hc⟩ := ih s1 hnd_rest h1_next h2_next
          have hinit_p : ((liveStepList true ord Δ f e 0 s1
              (rest.map fun q => .propose q v)).proc p).initial = some v := by
            have hkeep : ∀ (s0 : LiveState P V) (qs : List P), p ∉ qs →
                (s0.proc p).initial = some v →
                ((liveStepList true ord Δ f e 0 s0
                  (qs.map fun q => .propose q v)).proc p).initial = some v := by
              intro s0 qs; induction qs generalizing s0 with
              | nil => intro _ h; exact h
              | cons r rs ihr =>
                intro hnot h0
                have hne : p ≠ r := fun h => hnot (h ▸ List.mem_cons_self)
                exact ihr _ (fun h => hnot (List.mem_cons_of_mem r h))
                  (by simp [liveStep_propose, liveApplyOut_proc, hne, h0])
            exact hkeep s1 rest hnot_in
              (by simp [s1, liveStep_propose, liveApplyOut_proc, st0, hstep_p])
          refine ⟨fun q => ⟨(ha q).1, (ha q).2.1, (ha q).2.2.1, fun hq => ?_, (ha q).2.2.2.2⟩,
            hb, fun p0 hp0 q hqp => ?_⟩
          · rcases List.mem_cons.mp hq with rfl | hmr
            · exact hinit_p
            · exact (ha q).2.2.2.1 hmr
          · rcases List.mem_cons.mp hp0 with rfl | hmr
            · refine ⟨⟨⟨p0, q, .propose v⟩, 0⟩,
                (liveStepList_sent_prefix true ord Δ f e 0 s1
                  (rest.map fun r => .propose r v)).subset ?_,
                rfl, rfl, rfl, rfl⟩
              dsimp only [s1]
              rw [liveStep_propose, liveApplyOut_sent, show s.proc p0 = st0 from rfl, hstep_p]
              exact List.mem_append_right _ (mem_mkTimedPackets_iff.mpr
                ⟨rfl, rfl, List.mem_append_left _
                  ((mem_broadcastOthers_iff ord p0 _ _).mpr ⟨hqp, rfl⟩)⟩)
            · exact hc p0 hmr q hqp
      have hcr_noop : ∀ (s : LiveState P V) (ps : List P),
          (liveStepList true ord Δ f e 0 s (ps.map .crash)).proc = s.proc ∧
          (liveStepList true ord Δ f e 0 s (ps.map .crash)).sent = s.sent := by
        intro s ps; induction ps generalizing s with
        | nil => exact ⟨rfl, rfl⟩
        | cons _ _ ih => exact ih _
      have hev0 : L.events 0 = (faultyList ord E).map .crash ++
          (procSubList ord S).map (fun q => .propose q v) ++ (correctList ord E).map .tick := by
        dsimp only [L]; rw [liveRunOfObj_events]; dsimp only [r, syncObjRun, syncObjEventsAt]; simp
      have hst1_eq : L.stateBefore true ord Δ f e 1 =
          liveStepList true ord Δ f e 0
            (liveStepList true ord Δ f e 0 (L.stateBefore true ord Δ f e 0)
              ((faultyList ord E).map .crash))
            ((procSubList ord S).map fun q => .propose q v) := by
        change liveStepList true ord Δ f e 0 (L.stateBefore true ord Δ f e 0) (L.events 0) = _
        rw [hev0, liveStepList_append, liveStepList_append, htick_noop 0 (by omega)]
      rw [hst1_eq]
      obtain ⟨hcp, hcs⟩ := hcr_noop (L.stateBefore true ord Δ f e 0) (faultyList ord E)
      obtain ⟨ha, hb, hc⟩ := hprop_fold _ (procSubList ord S) (procSubList_nodup ord S)
        (fun q => by rw [hcp]; exact ⟨rfl, rfl, Or.inl rfl, fun _ => rfl⟩)
        (fun _ hm => by rw [hcs] at hm; cases hm)
      exact ⟨fun q => ⟨(ha q).1, (ha q).2.1, (ha q).2.2.1,
          fun hq => (ha q).2.2.2.1 ((mem_procSubList_iff ord S q).mpr hq), (ha q).2.2.2.2⟩,
        hb, fun q hne => hc pStar ((mem_procSubList_iff ord S pStar).mpr hpStar_S) q hne⟩
    -- Between `t = 1` and `t = Δ`, `stateBefore t = stateBefore 1`!
    have hst_delta : L.stateBefore true ord Δ f e Δ = L.stateBefore true ord Δ f e 1 := by
      have hconst : ∀ t, 1 ≤ t → t ≤ Δ →
          L.stateBefore true ord Δ f e t = L.stateBefore true ord Δ f e 1 := by
        intro t h1 hle; induction t with
        | zero => omega
        | succ m ih =>
          by_cases hm : m = 0
          · subst hm; rfl
          · have ihm := ih (by omega) (by omega)
            have hev_m : L.events m = (correctList ord E).map .tick := by
              dsimp only [L]; rw [liveRunOfObj_events]
              dsimp only [r, syncObjRun, syncObjEventsAt]
              have hm0 : m ≠ 0 := hm
              have hmod : m % Δ ≠ 0 := by rw [Nat.mod_eq_of_lt (by omega)]; omega
              simp [hm0, hmod]
            change liveStepList true ord Δ f e m (L.stateBefore true ord Δ f e m) (L.events m) = _
            rw [ihm, hev_m]; exact htick_noop m (by omega) _
      exact hconst Δ hΔ le_rfl
    have hdel_empty_delta : (L.stateBefore true ord Δ f e Δ).delivered = ∅ := by
      rw [hst_delta]
      have hev0 : L.events 0 = (faultyList ord E).map .crash ++
          (procSubList ord S).map (fun q => .propose q v) ++ (correctList ord E).map .tick := by
        dsimp only [L]; rw [liveRunOfObj_events]; dsimp only [r, syncObjRun, syncObjEventsAt]; simp
      have hno_del : ∀ (s : LiveState P V) (acts : List (ObjectAction P V)),
          (∀ a ∈ acts, ∀ id, a ≠ .deliver id) →
          (liveStepList true ord Δ f e 0 s acts).delivered = s.delivered := by
        intro s acts; induction acts generalizing s with
        | nil => intro _; rfl
        | cons a rest ih =>
          intro hall
          have h1 : (liveStep true ord Δ f e 0 s a).delivered = s.delivered := by
            cases a with
            | crash _ | tick _ | propose _ _ => rfl
            | deliver id => exact False.elim (hall _ List.mem_cons_self id rfl)
          exact (ih _ (fun a' hm' => hall a' (List.mem_cons_of_mem _ hm'))).trans h1
      change (liveStepList true ord Δ f e 0 (L.stateBefore true ord Δ f e 0)
        (L.events 0)).delivered = ∅
      rw [hev0]
      exact hno_del _ _ (fun a ha id => by
        rcases List.mem_append.mp ha with h12 | h3
        · rcases List.mem_append.mp h12 with h1 | h2
          · obtain ⟨_, _, rfl⟩ := List.mem_map.mp h1; intro h; cases h
          · obtain ⟨_, _, rfl⟩ := List.mem_map.mp h2; intro h; cases h
        · obtain ⟨_, _, rfl⟩ := List.mem_map.mp h3; intro h; cases h)
    let sDelta := L.stateBefore true ord Δ f e Δ
    have hsDelta_eq : sDelta = L.stateBefore true ord Δ f e 1 := hst_delta
    let ds1 := readyIdsSrc Δ E pStar 0 sDelta.sent sDelta.delivered
    let ds2 := readyIdsOther Δ E pStar 0 sDelta.sent sDelta.delivered
    let sMid := liveStepList true ord Δ f e Δ sDelta (ds1.map .deliver)
    let sAfterDs := liveStepList true ord Δ f e Δ sMid (ds2.map .deliver)
    have hev_delta : L.events Δ = ds1.map .deliver ++ ds2.map .deliver ++
        (correctList ord E).map .tick := by
      have hsync_d := liveRunOfObj_stateBefore ord Δ f e r Δ
      have h0 : Δ ≠ 0 := by omega
      have hmod : Δ % Δ = 0 := Nat.mod_self Δ
      have hdiv : Δ / Δ - 1 = 0 := by rw [Nat.div_self hΔ]
      change syncObjEventsAt ord Δ E S v pStar Δ
        (syncObjState ord Δ f e E S v pStar Δ) = _
      dsimp only [syncObjEventsAt]
      simp only [h0, ↓reduceIte, hmod, hdiv, readyIdsOrdered_eq, List.map_append, List.append_assoc]
      rw [← syncObjRun_stateBefore ord Δ f e E S v pStar Δ, ← hsync_d.2.1, ← hsync_d.2.2.1]
    have hst_d1 : L.stateBefore true ord Δ f e (Δ + 1) = sAfterDs := by
      change liveStepList true ord Δ f e Δ sDelta (L.events Δ) = sAfterDs
      rw [hev_delta, liveStepList_append, liveStepList_append, htick_noop Δ (by omega)]
    have h2b_from_q : ∀ q, q ∉ E → q ≠ pStar →
        ∃ pkt ∈ (L.stateBefore true ord Δ f e (Δ + 1)).sent,
          pkt.pkt.src = q ∧ pkt.pkt.dest = pStar ∧ pkt.pkt.body = .twoB 0 v ∧
          pkt.sendTime = Δ := by
      intro q hq hne
      have hq_st := ht0.1 q
      obtain ⟨pkt0, hm0, hsrc0, hdst0, hbd0, hst0⟩ := ht0.2.2 q hne
      have hm0' : pkt0 ∈ sDelta.sent := by rw [hsDelta_eq]; exact hm0
      obtain ⟨id0, hid0, hget0⟩ := List.getElem_of_mem hm0'
      have hget0' : sDelta.sent[id0]? = some pkt0 := by rw [List.getElem?_eq_getElem hid0, hget0]
      have hid0_mem : id0 ∈ ds1 := by
        rw [mem_readyIdsSrc_iff]
        refine ⟨pkt0, hget0', hdst0 ▸ hq,
          hdel_empty_delta ▸ Finset.notMem_empty id0, ?_, hsrc0⟩
        simp [roundOf_eq_div, hst0]
      obtain ⟨pkt2B, hm2B, a1, a2, a3, a4⟩ := liveStepList_round1_emit_twoB true ord Δ f e Δ
        (pStar := pStar) (q := q) (vStar := v) (s := sDelta) (ids := ds1)
        (by rw [hsDelta_eq]; exact hq_st.1) (by rw [hsDelta_eq]; exact hq_st.2.1)
        (fun v0 hi => by
          rw [hsDelta_eq] at hi
          rcases hq_st.2.2.1 with hnone | hsome
          · rw [hnone] at hi; cases hi
          · rw [hsome] at hi; exact Option.some.inj hi)
        (fun id' hid' => by
          obtain ⟨pkt', hget', _, _, _, hsrc'⟩ := mem_readyIdsSrc_iff.mp hid'
          have hinfo := ht0.2.1 pkt' (hsDelta_eq ▸ List.mem_of_getElem? hget')
          exact ⟨pkt', hget', hsrc', hinfo.2.elim Or.inl (fun hw => Or.inr ⟨v, hw⟩)⟩)
        ⟨id0, hid0_mem, pkt0, hget0', hdst0, hbd0⟩
      rw [hst_d1]
      exact ⟨pkt2B,
        (liveStepList_sent_prefix true ord Δ f e Δ sMid (ds2.map .deliver)).subset hm2B,
        a1, a2, a3, a4⟩
    have hpstar_d1 :
        let st := (L.stateBefore true ord Δ f e (Δ + 1)).proc pStar
        st.bal = 0 ∧ st.initial = some v ∧ (st.val = none ∨ st.val = some v) ∧
          ∀ q, st.twoBs 0 v q = false := by
      rw [hst_d1]
      have hds_eq :
          sAfterDs = liveStepList true ord Δ f e Δ sDelta ((ds1 ++ ds2).map .deliver) := by
        simp [sAfterDs, sMid, List.map_append, liveStepList_append]
      rw [hds_eq]
      have hp0 := ht0.1 pStar
      exact liveStepList_round1_pstar_inv true ord Δ f e Δ
        ⟨by rw [hsDelta_eq]; exact hp0.1, by rw [hsDelta_eq]; exact hp0.2.2.2.1 hpStar_S,
          Or.inl (by rw [hsDelta_eq]; exact hp0.2.1),
          by rw [hsDelta_eq]; exact hp0.2.2.2.2⟩
        (fun id' hid' => by
          obtain ⟨pkt', hget', _, _, _⟩ := mem_readyIdsOrdered_iff.mp hid'
          have hinfo := ht0.2.1 pkt' (hsDelta_eq ▸ List.mem_of_getElem? hget')
          exact ⟨pkt', hget', hinfo.2.elim (fun hp => Or.inl ⟨v, hp, rfl⟩)
            (fun hw => Or.inr ⟨v, hw⟩)⟩)
    have hround1_twoB : ∀ pkt ∈ (L.stateBefore true ord Δ f e (Δ + 1)).sent,
        pkt.sendTime = Δ → ∃ w, pkt.pkt.body = .twoB 0 w := by
      intro pkt hm hst_eq
      rw [hst_d1] at hm
      have hds_eq :
          sAfterDs = liveStepList true ord Δ f e Δ sDelta ((ds1 ++ ds2).map .deliver) := by
        simp [sAfterDs, sMid, List.map_append, liveStepList_append]
      rw [hds_eq] at hm
      have hnot_pre : pkt ∉ sDelta.sent := by
        intro hpre; have := (ht0.2.1 pkt (hsDelta_eq ▸ hpre)).1; omega
      have hfold : ∀ (s : LiveState P V) (ids : List ℕ),
          (∀ id ∈ ids, ∃ pkt0, s.sent[id]? = some pkt0 ∧
            (pkt0.pkt.body = .propose v ∨ pkt0.pkt.body = .wakeup v)) →
          ∀ pkt' ∈ (liveStepList true ord Δ f e Δ s (ids.map .deliver)).sent,
            pkt' ∉ s.sent → ∃ w, pkt'.pkt.body = .twoB 0 w := by
        intro s ids; induction ids generalizing s with
        | nil => intro _ _ hm' hnot'; exact False.elim (hnot' hm')
        | cons id rest ih =>
          intro hall pkt' hm' hnot'
          obtain ⟨pkt0, hget0, hbd0⟩ := hall id List.mem_cons_self
          have hpref := liveStep_sent_prefix true ord Δ f e Δ s (.deliver id)
          let s1 := liveStep true ord Δ f e Δ s (.deliver id)
          by_cases hm1 : pkt' ∈ s1.sent
          · dsimp only [s1] at hm1
            rw [liveStep_deliver_some _ _ _ _ _ _ hget0, liveApplyOut_sent] at hm1
            rcases List.mem_append.mp hm1 with ho | hn
            · exact False.elim (hnot' ho)
            · obtain ⟨_, _, hpair⟩ := mem_mkTimedPackets_iff.mp hn
              rcases hbd0 with hp | hw
              · rw [hp, fastOnRecv_propose] at hpair; dsimp only [] at hpair
                simp only [ite_true] at hpair
                split_ifs at hpair
                · simp only [List.mem_singleton, Prod.mk.injEq] at hpair; exact ⟨v, hpair.2⟩
                · cases hpair
              · rw [hw] at hpair; cases hpair
          · exact ih s1 (fun id' hid' => by
              obtain ⟨p', hg', hb'⟩ := hall id' (List.mem_cons_of_mem id hid')
              exact ⟨p', getElem?_of_prefix hpref hg', hb'⟩) pkt' hm' hm1
      exact hfold sDelta (ds1 ++ ds2) (fun id' hid' => by
        obtain ⟨pkt0, hget0, _, _, _⟩ := mem_readyIdsOrdered_iff.mp hid'
        exact ⟨pkt0, hget0, (ht0.2.1 pkt0 (hsDelta_eq ▸ List.mem_of_getElem? hget0)).2⟩)
        pkt hm hnot_pre
    have hst_2delta : L.stateBefore true ord Δ f e (2 * Δ) =
        L.stateBefore true ord Δ f e (Δ + 1) := by
      have hconst : ∀ t, Δ + 1 ≤ t → t ≤ 2 * Δ →
          L.stateBefore true ord Δ f e t = L.stateBefore true ord Δ f e (Δ + 1) := by
        intro t h1 hle; induction t with
        | zero => omega
        | succ m ih =>
          by_cases hm : m = Δ
          · subst hm; rfl
          · have ihm := ih (by omega) (by omega)
            have hev_m : L.events m = (correctList ord E).map .tick := by
              dsimp only [L]; rw [liveRunOfObj_events]
              dsimp only [r, syncObjRun, syncObjEventsAt]
              have hm0 : m ≠ 0 := by omega
              have hmod : m % Δ ≠ 0 := by
                have heq : m = Δ + (m - Δ) := by omega
                rw [heq, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]; omega
              simp [hm0, hmod]
            change liveStepList true ord Δ f e m (L.stateBefore true ord Δ f e m) (L.events m) = _
            rw [ihm, hev_m]; exact htick_noop m (by omega) _
      exact hconst (2 * Δ) (by omega) le_rfl
    let s2D := L.stateBefore true ord Δ f e (2 * Δ)
    have hs2D_eq : s2D = L.stateBefore true ord Δ f e (Δ + 1) := hst_2delta
    let ds2D := readyIdsOrdered Δ E pStar 1 s2D.sent s2D.delivered
    have hev_2d : L.events (2 * Δ) = ds2D.map .deliver ++ (correctList ord E).map .tick := by
      have hsync_2d := liveRunOfObj_stateBefore ord Δ f e r (2 * Δ)
      have h0 : 2 * Δ ≠ 0 := by omega
      have hmod : (2 * Δ) % Δ = 0 := Nat.mul_mod_left 2 Δ
      have hdiv : (2 * Δ) / Δ - 1 = 1 := by rw [Nat.mul_div_cancel 2 hΔ]
      change syncObjEventsAt ord Δ E S v pStar (2 * Δ)
        (syncObjState ord Δ f e E S v pStar (2 * Δ)) = _
      dsimp only [syncObjEventsAt]
      simp only [h0, ↓reduceIte, hmod, hdiv]
      rw [← syncObjRun_stateBefore ord Δ f e E S v pStar (2 * Δ),
        ← hsync_2d.2.1, ← hsync_2d.2.2.1]
    let sAfter2D := liveStepList true ord Δ f e (2 * Δ) s2D (ds2D.map .deliver)
    have hvoters_ge : Fintype.card P - e ≤
        (insert pStar (twoBVoters (sAfter2D.proc pStar) 0 v)).card := by
      have hsub : Finset.univ \ E ⊆ insert pStar (twoBVoters (sAfter2D.proc pStar) 0 v) := by
        intro q hq
        have hqE : q ∉ E := (Finset.mem_sdiff.mp hq).2
        by_cases hqp : q = pStar
        · exact Finset.mem_insert.mpr (Or.inl hqp)
        · apply Finset.mem_insert_of_mem
          rw [mem_twoBVoters_iff]
          obtain ⟨pkt, hm, hsrc, hdst, hbd, hst⟩ := h2b_from_q q hqE hqp
          have hm_2d : pkt ∈ s2D.sent := by rw [hs2D_eq]; exact hm
          obtain ⟨id, hid, hget0⟩ := List.getElem_of_mem hm_2d
          have hget : s2D.sent[id]? = some pkt := by rw [List.getElem?_eq_getElem hid, hget0]
          have hr1 : roundOf Δ pkt.sendTime = 1 := by simp [roundOf_eq_div, hst, Nat.div_self hΔ]
          have hnot_del : id ∉ s2D.delivered := by
            intro hdel_id
            obtain ⟨td, htd_lt, dxs, dys, hd_sp, _⟩ := liveRun_delivered_witness hdel_id
            have hmem_ev : ObjectAction.deliver id ∈ r.events td := by
              change ObjectAction.deliver id ∈ L.events td; rw [hd_sp]; simp
            obtain ⟨pkt', hget', hteq⟩ := hsync.deliver_exact_round td id hmem_ev
            have hpref_td : (r.stateBefore π td).sent <+: s2D.sent := by
              rw [← (liveRunOfObj_stateBefore ord Δ f e r td).2.1]
              exact liveRun_stateBefore_sent_prefix true ord Δ f e L (Nat.le_of_lt htd_lt)
            have hpkt_eq : pkt' = pkt :=
              Option.some.inj ((getElem?_of_prefix hpref_td hget').symm.trans hget)
            subst hpkt_eq; rw [hr1] at hteq; omega
          have hid_mem : id ∈ ds2D :=
            mem_readyIdsOrdered_iff.mpr ⟨pkt, hget, hdst ▸ hpStar, hnot_del, hr1⟩
          obtain ⟨xs, ys, hsp⟩ := List.append_of_mem hid_mem
          have hstep_eq : sAfter2D =
              liveStepList true ord Δ f e (2 * Δ)
                (liveStep true ord Δ f e (2 * Δ)
                  (liveStepList true ord Δ f e (2 * Δ) s2D (xs.map .deliver)) (.deliver id))
                (ys.map .deliver) := by
            dsimp only [sAfter2D]
            rw [hsp, List.map_append, List.map_cons, liveStepList_append, liveStepList_cons]
          rw [hstep_eq]
          apply (liveStepList_local_mono true ord Δ f e (2 * Δ) _ (ys.map .deliver)
            pStar).2.2.2.2.2.2.1
          have hget_xs : (liveStepList true ord Δ f e (2 * Δ) s2D (xs.map .deliver)).sent[id]? =
              some pkt :=
            getElem?_of_prefix (liveStepList_sent_prefix true ord Δ f e (2 * Δ) s2D _) hget
          simp only [liveStep_deliver_some _ _ _ _ _ _ hget_xs, liveApplyOut_proc,
            hdst, ite_true, hbd, hsrc, fastOnRecv_twoB]
          split_ifs <;> simp
      have hcard_sdiff : (Finset.univ \ E).card = Fintype.card P - e := by
        rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, hEc]
      exact hcard_sdiff ▸ Finset.card_le_card hsub
    have hinit_lt : (insert pStar (twoBVoters (s2D.proc pStar) 0 v)).card < Fintype.card P - e := by
      have hempty : twoBVoters (s2D.proc pStar) 0 v = ∅ := by
        ext q; simp only [mem_twoBVoters_iff, Finset.notMem_empty, iff_false]
        rw [hs2D_eq, hpstar_d1.2.2.2 q]; simp
      rw [hempty]; simp; omega
    have hdec_after2d : (sAfter2D.proc pStar).decided.isSome = true :=
      liveStepList_round2_fast_decide true ord Δ f e (2 * Δ)
        ⟨by rw [hs2D_eq]; exact hpstar_d1.1, by rw [hs2D_eq]; exact hpstar_d1.2.1,
          by rw [hs2D_eq]; exact hpstar_d1.2.2.1⟩
        (fun id' hid' => by
          obtain ⟨pkt', hget', _, _, hr1⟩ := mem_readyIdsOrdered_iff.mp hid'
          have hm' : pkt' ∈ (L.stateBefore true ord Δ f e (Δ + 1)).sent :=
            hs2D_eq ▸ List.mem_of_getElem? hget'
          have hst_eq : pkt'.sendTime = Δ := by
            have hlt_d1 : pkt'.sendTime ≤ Δ := by
              rw [hst_d1] at hm'
              have hds_eq : sAfterDs = liveStepList true ord Δ f e Δ sDelta
                  ((ds1 ++ ds2).map .deliver) := by
                simp [sAfterDs, sMid, List.map_append, liveStepList_append]
              rw [hds_eq] at hm'
              by_cases hpre : pkt' ∈ sDelta.sent
              · have := (ht0.2.1 pkt' (hsDelta_eq ▸ hpre)).1; omega
              · have hnew : ∀ (s : LiveState P V) (acts : List (ObjectAction P V)),
                    pkt' ∈ (liveStepList true ord Δ f e Δ s acts).sent → pkt' ∉ s.sent →
                    pkt'.sendTime = Δ := by
                  intro s acts; induction acts generalizing s with
                  | nil => intro hm0 hnot0; exact False.elim (hnot0 hm0)
                  | cons a as iha =>
                    intro hm0 hnot0
                    by_cases hm1 : pkt' ∈ (liveStep true ord Δ f e Δ s a).sent
                    · cases a with
                      | crash _ => exact False.elim (hnot0 hm1)
                      | tick _ | propose _ _ =>
                        rcases List.mem_append.mp hm1 with ho | hn
                        · exact False.elim (hnot0 ho)
                        · exact (mem_mkTimedPackets_iff.mp hn).2.1
                      | deliver idx =>
                        cases hg : s.sent[idx]? with
                        | none =>
                          rw [liveStep_deliver_none _ _ _ _ _ _ hg] at hm1
                          exact False.elim (hnot0 hm1)
                        | some _ =>
                          rw [liveStep_deliver_some _ _ _ _ _ _ hg, liveApplyOut_sent] at hm1
                          rcases List.mem_append.mp hm1 with ho | hn
                          · exact False.elim (hnot0 ho)
                          · exact (mem_mkTimedPackets_iff.mp hn).2.1
                    · exact iha _ hm0 hm1
                exact le_of_eq (hnew _ _ hm' hpre)
            have hge_d : Δ ≤ pkt'.sendTime := by
              rw [roundOf_eq_div] at hr1
              have := Nat.div_mul_le_self pkt'.sendTime Δ
              rw [hr1, Nat.one_mul] at this; exact this
            omega
          exact ⟨pkt', hget', hround1_twoB pkt' hm' hst_eq⟩)
        hinit_lt hvoters_ge
    cases hd : (sAfter2D.proc pStar).decided with
    | none => simp [hd] at hdec_after2d
    | some wd =>
      have hw_end :
          ((L.stateBefore true ord Δ f e (2 * Δ + 1)).proc pStar).decided = some wd := by
        change ((liveStepList true ord Δ f e (2 * Δ) s2D (L.events (2 * Δ))).proc
          pStar).decided = some wd
        rw [hev_2d, liveStepList_append]
        exact (liveStepList_local_mono true ord Δ f e (2 * Δ) sAfter2D _ pStar).2.2.1 wd hd
      rw [hw_end]; rfl

/-- **Figure 1 Object Protocol is `e`-two-step** (`def:ets-obj`, `main.tex:538-547`). -/
theorem fastObject_isETwoStep {P V : Type*} [Fintype P] [DecidableEq P] [LinearOrder V]
    (ord : P ≃ Fin (Fintype.card P)) {Δ f e : ℕ} (hΔ : 0 < Δ) :
    (fastObjectProtocol (V := V) ord Δ f e).IsETwoStep Δ e where
  solo_twoStep E hEc v p hp := by
    have hdisj : Disjoint ({p} : Finset P) E := Finset.disjoint_singleton_left.mpr hp
    refine ⟨syncObjRun ord Δ f e E {p} v p, syncObjRun_isEFaultySync hΔ hdisj v p, ?_,
      syncObjRun_isTwoStepFor hΔ hEc hdisj (Finset.mem_singleton_self p)⟩
    refine ⟨?_, fun t q w hm => ?_⟩
    · dsimp only [syncObjRun, syncObjEventsAt]; simp only [ite_true]
      exact List.mem_append_left _ (List.mem_append_right _ (List.mem_map.mpr
        ⟨p, (mem_procSubList_iff ord {p} p).mpr (Finset.mem_singleton_self p), rfl⟩))
    · dsimp only [syncObjRun, syncObjEventsAt] at hm
      split_ifs at hm with h0
      · rcases List.mem_append.mp hm with h12 | h3
        · rcases List.mem_append.mp h12 with h1 | h2
          · obtain ⟨_, _, hc⟩ := List.mem_map.mp h1; cases hc
          · obtain ⟨q', hq', heq⟩ := List.mem_map.mp h2
            injection heq with hqq hvw
            have hq_eq : q' = p := Finset.mem_singleton.mp ((mem_procSubList_iff ord {p} q').mp hq')
            exact ⟨h0, hqq.symm.trans hq_eq, hvw.symm⟩
        · obtain ⟨_, _, hc⟩ := List.mem_map.mp h3; cases hc
      · rcases List.mem_append.mp hm with h1 | h2
        · obtain ⟨_, _, hc⟩ := List.mem_map.mp h1; cases hc
        · obtain ⟨_, _, hc⟩ := List.mem_map.mp h2; cases hc
      · obtain ⟨_, _, hc⟩ := List.mem_map.mp hm; cases hc
  unanimous_twoStep E hEc v p hp := by
    have hdisj : Disjoint (Finset.univ \ E) E :=
      Finset.disjoint_left.mpr fun _ h => (Finset.mem_sdiff.mp h).2
    have hp_mem : p ∈ Finset.univ \ E := Finset.mem_sdiff.mpr ⟨Finset.mem_univ p, hp⟩
    refine ⟨syncObjRun ord Δ f e E (Finset.univ \ E) v p,
      syncObjRun_isEFaultySync hΔ hdisj v p, ?_,
      syncObjRun_isTwoStepFor hΔ hEc hdisj hp_mem⟩
    refine ⟨fun q hq => ?_, fun t q w hm => ?_⟩
    · dsimp only [syncObjRun, syncObjEventsAt]; simp only [ite_true]
      exact List.mem_append_left _ (List.mem_append_right _ (List.mem_map.mpr
        ⟨q, (mem_procSubList_iff ord (Finset.univ \ E) q).mpr
          (Finset.mem_sdiff.mpr ⟨Finset.mem_univ q, hq⟩), rfl⟩))
    · dsimp only [syncObjRun, syncObjEventsAt] at hm
      split_ifs at hm with h0
      · rcases List.mem_append.mp hm with h12 | h3
        · rcases List.mem_append.mp h12 with h1 | h2
          · obtain ⟨_, _, hc⟩ := List.mem_map.mp h1; cases hc
          · obtain ⟨q', hq', heq⟩ := List.mem_map.mp h2
            injection heq with hqq hvw
            have hq_ne : q' ∉ E :=
              (Finset.mem_sdiff.mp ((mem_procSubList_iff ord (Finset.univ \ E) q').mp hq')).2
            exact ⟨h0, hqq ▸ hq_ne, hvw.symm⟩
        · obtain ⟨_, _, hc⟩ := List.mem_map.mp h3; cases hc
      · rcases List.mem_append.mp hm with h1 | h2
        · obtain ⟨_, _, hc⟩ := List.mem_map.mp h1; cases hc
        · obtain ⟨_, _, hc⟩ := List.mem_map.mp h2; cases hc
      · obtain ⟨_, _, hc⟩ := List.mem_map.mp hm; cases hc

/-- **Figure 1 Object Protocol is `f`-resilient** (`def:ets-obj`, `main.tex:240-242`, `205-208`). -/
theorem fastObject_isFResilient {P V : Type*} [Fintype P] [DecidableEq P] [LinearOrder V]
    (ord : P ≃ Fin (Fintype.card P)) {Δ f e : ℕ} (hΔ : 0 < Δ)
    (hef_n : 2 * e + f - 1 ≤ Fintype.card P) (hf : 2 * f + 1 ≤ Fintype.card P) (hef : e ≤ f) :
    (fastObjectProtocol (V := V) ord Δ f e).IsFResilient Δ f where
  linearizable _ hr t := fastObject_linearizable hef_n hf hef hr t
  termination _ hr _ _ _ hp hprop := fastObject_termination hΔ hf hr hp hprop

/-- **Theorem 2, "if" (`lower:object`, `main.tex:285-288`)**: whenever
`max (2 * e + f - 1) (2 * f + 1) ≤ |Π|` (with `0 < Δ` and `e ≤ f`), `fastObjectProtocol`
implements an `f`-resilient `e`-two-step consensus object. -/
theorem object_upper_bound.{u, v} {P : Type u} {V : Type v}
    [Fintype P] [DecidableEq P] [LinearOrder V] {Δ f e : ℕ} (hΔ : 0 < Δ) (hef : e ≤ f)
    (hbound : max (2 * e + f - 1) (2 * f + 1) ≤ Fintype.card P) :
    ∃ (S M : Type (max u v)) (π : ObjectProtocol P V S M),
      π.IsFResilient Δ f ∧ π.IsETwoStep Δ e := by
  let ord : P ≃ Fin (Fintype.card P) := Fintype.equivFin P
  have hef_n : 2 * e + f - 1 ≤ Fintype.card P := (le_max_left _ _).trans hbound
  have hf_n : 2 * f + 1 ≤ Fintype.card P := (le_max_right _ _).trans hbound
  exact ⟨FastLocalState P V, FastMsg P V, fastObjectProtocol ord Δ f e,
    fastObject_isFResilient ord hΔ hef_n hf_n hef,
    fastObject_isETwoStep ord hΔ⟩

end Papers.arxiv_2505_03627
