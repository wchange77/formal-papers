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

public import Papers.arxiv_2505_03627.Model
import Mathlib.Data.Finset.Card

/-!
# Replay and Indistinguishability Infrastructure for Consensus Tasks

Shared projection, canonical synchronous continuation, and `AliveAgree` indistinguishability
machinery supporting both the DLS (`n ≥ 2f + 1`) and two-step (`n ≥ 2e + f`) lower bounds for
consensus tasks.

## Main definitions

* `sentBy`, `decsBy`: per-process projections of the append-only packet and decision logs.
* `pendingAliveIds`, `pendingAlivePkts`, `canonicalSyncEvents`: canonical synchronous continuation
  delivering pending packets among surviving processes `Alive` and ticking `Alive`.
* `AliveAgree`: indistinguishability invariant between two task states on a surviving set `Alive`.
* `crashList`: list of `TaskAction.crash` events for a list of processes.

## Main results

* `canonicalSyncEvents_agree`, `canonicalSyncEvents_valid`: canonical synchronous steps preserve
  `AliveAgree` and satisfy enabledness and post-GST delivery.
* `stepDisjoint_preserves_A`, `stepAction_sendTime_le`: disjoint-group independence and send-time
  bounds for task executions.
-/

public section

namespace Papers.arxiv_2505_03627

/-! ### Per-Process Packet and Decision Projections -/

/-- Extract the chronological list of `(globalId, TimedPacket)` pairs sent by process `p`. -/
@[expose] def sentBy {P M : Type*} [DecidableEq P] (sent : List (TimedPacket P M)) (p : P) :
    List (ℕ × TimedPacket P M) :=
  (sent.zipIdx.map Prod.swap).filter (fun ip => decide (ip.2.pkt.src = p))

/-- Extract the chronological list of decisions emitted by process `p`. -/
@[expose] def decsBy {P V : Type*} [DecidableEq P] (decs : List (P × V)) (p : P) : List V :=
  (decs.filter (fun pv => decide (pv.1 = p))).map Prod.snd

/-- Membership in `decsBy decs p` is equivalent to `(p, v) ∈ decs`. -/
theorem mem_decsBy_iff {P V : Type*} [DecidableEq P]
    {decs : List (P × V)} {p : P} {v : V} :
    v ∈ decsBy decs p ↔ (p, v) ∈ decs := by
  simp [decsBy]

/-- Prefix extension preserves `getElem?` values. -/
theorem list_prefix_getElem?_eq_some {α : Type*} {l₁ l₂ : List α} (hpre : l₁ <+: l₂)
    {i : ℕ} {a : α} (h : l₁[i]? = some a) : l₂[i]? = some a := by
  obtain ⟨t, rfl⟩ := hpre
  have hlt : i < l₁.length := by
    by_contra hge; rw [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at h; cases h
  rw [List.getElem?_append_left hlt]
  exact h

/-- Projecting packets from `sentBy sent p` equals filtering `sent` by `src = p`. -/
theorem sentBy_map_snd_eq_filter {P M : Type*} [DecidableEq P]
    (sent : List (TimedPacket P M)) (p : P) :
    (sentBy sent p).map Prod.snd = sent.filter (fun pkt => decide (pkt.pkt.src = p)) := by
  have hgo : ∀ (l : List (TimedPacket P M)) (k : ℕ),
      ((l.zipIdx k).map Prod.swap |>.filter (fun ip => decide (ip.2.pkt.src = p))).map Prod.snd =
        l.filter (fun pkt => decide (pkt.pkt.src = p)) := by
    intro l
    induction l with
    | nil => intro _; rfl
    | cons x xs ih =>
      intro k
      simp only [List.zipIdx_cons, List.map_cons, Prod.swap, List.filter_cons]
      by_cases hx : x.pkt.src = p
      · simp only [hx, decide_true, ↓reduceIte, List.map_cons, ih]
      · simp only [hx, decide_false, Bool.false_eq_true, ↓reduceIte, ih]
  exact hgo sent 0

/-- Every entry `(id, pkt)` of `sentBy sent p` satisfies `sent[id]? = some pkt` and `src = p`. -/
theorem sentBy_getElem?_spec {P M : Type*} [DecidableEq P]
    {sent : List (TimedPacket P M)} {p : P} {j id : ℕ} {pkt : TimedPacket P M}
    (h : (sentBy sent p)[j]? = some (id, pkt)) :
    sent[id]? = some pkt ∧ pkt.pkt.src = p := by
  have hmem : (id, pkt) ∈ sentBy sent p := List.mem_of_getElem? h
  rw [sentBy, List.mem_filter] at hmem
  obtain ⟨hmem_zip, hsrc⟩ := hmem
  rw [List.mem_map] at hmem_zip
  obtain ⟨⟨pkt', id'⟩, hzip, hswap⟩ := hmem_zip
  simp only [Prod.swap, Prod.mk.injEq] at hswap
  obtain ⟨rfl, rfl⟩ := hswap
  rw [List.mem_zipIdx_iff_getElem?] at hzip
  simpa using ⟨hzip, of_decide_eq_true hsrc⟩

/-- Prefix extension of `sent` preserves all existing entries of `sentBy sent p`. -/
theorem sentBy_prefix_getElem? {P M : Type*} [DecidableEq P]
    {l₁ l₂ : List (TimedPacket P M)} (hpre : l₁ <+: l₂) (p : P) {j : ℕ}
    {x : ℕ × TimedPacket P M} (h : (sentBy l₁ p)[j]? = some x) :
    (sentBy l₂ p)[j]? = some x := by
  obtain ⟨t, rfl⟩ := hpre
  have hpre_by : sentBy l₁ p <+: sentBy (l₁ ++ t) p := by
    simp only [sentBy, List.zipIdx_append, List.map_append, List.filter_append]
    exact List.prefix_append _ _
  exact list_prefix_getElem?_eq_some hpre_by h

/-- Every packet at `sent[id]? = some pkt` appears at some local index `j` in `sentBy`. -/
theorem sentBy_find_of_getElem? {P M : Type*} [DecidableEq P]
    {sent : List (TimedPacket P M)} {id : ℕ} {pkt : TimedPacket P M}
    (h : sent[id]? = some pkt) :
    ∃ j : ℕ, (sentBy sent pkt.pkt.src)[j]? = some (id, pkt) := by
  have hmem : (id, pkt) ∈ sentBy sent pkt.pkt.src := by
    rw [sentBy, List.mem_filter]
    refine ⟨List.mem_map.mpr ⟨(pkt, id), ?_, rfl⟩, decide_eq_true rfl⟩
    rw [List.mem_zipIdx_iff_getElem?]
    simpa using h
  obtain ⟨j, hj, heq⟩ := List.getElem_of_mem hmem
  exact ⟨j, by rw [List.getElem?_eq_getElem hj, heq]⟩

/-- Global packet IDs in `sentBy sent p` are pairwise distinct. -/
theorem sentBy_fst_nodup {P M : Type*} [DecidableEq P]
    (sent : List (TimedPacket P M)) (p : P) :
    ((sentBy sent p).map Prod.fst).Nodup := by
  have hzip : ((sent.zipIdx.map Prod.swap).map Prod.fst).Nodup := by
    have hgo : ∀ (l : List (TimedPacket P M)) (k : ℕ),
        ((l.zipIdx k).map Prod.swap).map Prod.fst = List.range' k l.length := by
      intro l
      induction l with
      | nil => intro _; rfl
      | cons _ xs ih =>
        intro k
        simp [List.zipIdx_cons, List.range'_succ, ih]
    rw [hgo sent 0]
    exact List.nodup_range'
  exact List.Nodup.sublist (List.Sublist.map Prod.fst List.filter_sublist) hzip

/-- Equal global packet IDs in `sentBy sent p` imply equal local send indices. -/
theorem sentBy_id_inj {P M : Type*} [DecidableEq P]
    {sent : List (TimedPacket P M)} {p : P} {j₁ j₂ id : ℕ} {pkt₁ pkt₂ : TimedPacket P M}
    (h₁ : (sentBy sent p)[j₁]? = some (id, pkt₁))
    (h₂ : (sentBy sent p)[j₂]? = some (id, pkt₂)) : j₁ = j₂ := by
  have hnd := sentBy_fst_nodup sent p
  have hg₁ : ((sentBy sent p).map Prod.fst)[j₁]? = some id := by simp [List.getElem?_map, h₁]
  have hg₂ : ((sentBy sent p).map Prod.fst)[j₂]? = some id := by simp [List.getElem?_map, h₂]
  have hj₁ : j₁ < ((sentBy sent p).map Prod.fst).length := by
    by_contra hlt; rw [List.getElem?_eq_none (Nat.le_of_not_lt hlt)] at hg₁; cases hg₁
  have hj₂ : j₂ < ((sentBy sent p).map Prod.fst).length := by
    by_contra hlt; rw [List.getElem?_eq_none (Nat.le_of_not_lt hlt)] at hg₂; cases hg₂
  have hv₁ : ((sentBy sent p).map Prod.fst)[j₁] = id :=
    Option.some.inj (by rwa [List.getElem?_eq_getElem hj₁] at hg₁)
  have hv₂ : ((sentBy sent p).map Prod.fst)[j₂] = id :=
    Option.some.inj (by rwa [List.getElem?_eq_getElem hj₂] at hg₂)
  have hfin : (⟨j₁, hj₁⟩ : Fin _) = ⟨j₂, hj₂⟩ :=
    List.nodup_iff_injective_getElem.mp hnd (hv₁.trans hv₂.symm)
  exact congrArg Fin.val hfin

/-- `applyOut` at process `p` appends `mkTimedPackets p t out.outgoing` to `sentBy _ p`. -/
theorem sentBy_applyOut_self {P S M V : Type*} [DecidableEq P]
    (s : TaskState P S M V) (p : P) (t : ℕ) (out : StepOut P S M V) :
    (sentBy (s.applyOut p t out).sent p).map Prod.snd =
      (sentBy s.sent p).map Prod.snd ++ mkTimedPackets p t out.outgoing := by
  rw [sentBy_map_snd_eq_filter, sentBy_map_snd_eq_filter, TaskState.applyOut_sent,
    List.filter_append]
  congr 1
  rw [List.filter_eq_self]
  intro pkt hmem
  rw [mkTimedPackets_eq_map, List.mem_map] at hmem
  obtain ⟨_, _, rfl⟩ := hmem
  exact decide_eq_true rfl

/-- `applyOut` at process `p` leaves `sentBy _ q` unchanged for `q ≠ p`. -/
theorem sentBy_applyOut_ne {P S M V : Type*} [DecidableEq P]
    (s : TaskState P S M V) {p q : P} (hne : q ≠ p) (t : ℕ) (out : StepOut P S M V) :
    sentBy (s.applyOut p t out).sent q = sentBy s.sent q := by
  rw [TaskState.applyOut_sent]
  simp only [sentBy, List.zipIdx_append, Nat.zero_add, List.map_append, List.filter_append]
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
  rw [mkTimedPackets_eq_map, List.mem_map] at hpkt
  obtain ⟨_, _, rfl⟩ := hpkt
  simp [Ne.symm hne]

/-- `applyOut` at process `p` appends `out.decideVal` (if any) to `decsBy _ p`. -/
theorem decsBy_applyOut_self {P S M V : Type*} [DecidableEq P]
    (s : TaskState P S M V) (p : P) (t : ℕ) (out : StepOut P S M V) :
    decsBy (s.applyOut p t out).decisions p =
      decsBy s.decisions p ++ match out.decideVal with | none => [] | some v => [v] := by
  rw [TaskState.applyOut_decisions]; dsimp only [decsBy]
  cases out.decideVal with
  | none => simp
  | some v => simp

/-- `applyOut` at process `p` leaves `decsBy _ q` unchanged for `q ≠ p`. -/
theorem decsBy_applyOut_ne {P S M V : Type*} [DecidableEq P]
    (s : TaskState P S M V) {p q : P} (hne : q ≠ p) (t : ℕ) (out : StepOut P S M V) :
    decsBy (s.applyOut p t out).decisions q = decsBy s.decisions q := by
  rw [TaskState.applyOut_decisions]; dsimp only [decsBy]
  cases out.decideVal with
  | none => rfl
  | some v => simp [Ne.symm hne]

/-! ### Canonical Synchronous Continuation and `AliveAgree` -/

/-- Canonical list of undelivered packet IDs sent by `Alive` to `Alive` in state `s`. -/
@[expose] def pendingAliveIds {P S M V : Type*} [DecidableEq P]
    (s : TaskState P S M V) (Alive : Finset P) : List ℕ :=
  (List.range s.sent.length).filter fun id =>
    match s.sent[id]? with
    | some pkt => decide (id ∉ s.delivered ∧ pkt.pkt.src ∈ Alive ∧ pkt.pkt.dest ∈ Alive)
    | none => false

/-- Corresponding list of undelivered `TimedPacket`s sent by `Alive` to `Alive` in state `s`. -/
@[expose] def pendingAlivePkts {P S M V : Type*} [DecidableEq P]
    (s : TaskState P S M V) (Alive : Finset P) : List (TimedPacket P M) :=
  (pendingAliveIds s Alive).filterMap fun id => s.sent[id]?

/-- Canonical synchronous step for surviving processes `aliveOrder`: deliver all pending
`Alive → Alive` packets in index order, then tick each process in `aliveOrder`. -/
@[expose] def canonicalSyncEvents {P S M V : Type*} [DecidableEq P]
    (Alive : Finset P) (aliveOrder : List P) (s : TaskState P S M V) : List (TaskAction P) :=
  (pendingAliveIds s Alive).map TaskAction.deliver ++ aliveOrder.map TaskAction.tick

/-- List of `crash` actions for a list of processes `C`. -/
@[expose] def crashList {P : Type*} (C : List P) : List (TaskAction P) :=
  C.map TaskAction.crash

/-- Characterization of `sentBy` via `List.zipIdx` and `List.filter`. -/
theorem sentBy_eq {P M : Type*} [DecidableEq P] (sent : List (TimedPacket P M)) (p : P) :
    sentBy sent p =
      ((sent.zipIdx 0).map Prod.swap).filter fun ip => decide (ip.2.pkt.src = p) := rfl

theorem pendingAliveIds_eq {P S M V : Type*} [DecidableEq P]
    (s : TaskState P S M V) (Alive : Finset P) :
    pendingAliveIds s Alive =
      (List.range s.sent.length).filter fun id =>
        match s.sent[id]? with
        | some pkt => decide (id ∉ s.delivered ∧ pkt.pkt.src ∈ Alive ∧ pkt.pkt.dest ∈ Alive)
        | none => false := rfl

theorem pendingAlivePkts_eq {P S M V : Type*} [DecidableEq P]
    (s : TaskState P S M V) (Alive : Finset P) :
    pendingAlivePkts s Alive = (pendingAliveIds s Alive).filterMap fun id => s.sent[id]? := rfl

theorem canonicalSyncEvents_eq {P S M V : Type*} [DecidableEq P]
    (Alive : Finset P) (aliveOrder : List P) (s : TaskState P S M V) :
    canonicalSyncEvents Alive aliveOrder s =
      (pendingAliveIds s Alive).map TaskAction.deliver ++ aliveOrder.map TaskAction.tick := rfl

/-- Characterization of membership in `pendingAliveIds s Alive`. -/
theorem mem_pendingAliveIds_iff {P S M V : Type*} [DecidableEq P]
    {s : TaskState P S M V} {Alive : Finset P} {id : ℕ} :
    id ∈ pendingAliveIds s Alive ↔
      ∃ pkt, s.sent[id]? = some pkt ∧ id ∉ s.delivered ∧
        pkt.pkt.src ∈ Alive ∧ pkt.pkt.dest ∈ Alive := by
  simp only [pendingAliveIds, List.mem_filter, List.mem_range]
  constructor
  · rintro ⟨_, hm⟩
    cases hget : s.sent[id]? with
    | none => simp [hget] at hm
    | some pkt =>
      simp only [hget, decide_eq_true_eq] at hm
      exact ⟨pkt, rfl, hm⟩
  · rintro ⟨pkt, hget, hnd, hs, hd⟩
    have hlt : id < s.sent.length := by
      by_contra hge
      rw [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at hget
      cases hget
    exact ⟨hlt, by simp [hget, hnd, hs, hd]⟩

/-- `pendingAliveIds s Alive` has no duplicates. -/
theorem pendingAliveIds_nodup {P S M V : Type*} [DecidableEq P]
    (s : TaskState P S M V) (Alive : Finset P) :
    (pendingAliveIds s Alive).Nodup :=
  List.Nodup.filter _ List.nodup_range

/-- Delivering a duplicate-free list of enabled packet IDs preserves enabledness and `crashed`,
and inserts exactly those IDs into `delivered`. -/
theorem deliverIds_enabled {P V S M : Type*} [DecidableEq P]
    (π : TaskProtocol P V S M) (t : ℕ) (s : TaskState P S M V) (ids : List ℕ)
    (hnd : ids.Nodup)
    (hok : ∀ id ∈ ids, ∃ pkt, s.sent[id]? = some pkt ∧ id ∉ s.delivered ∧
      pkt.pkt.dest ∉ s.crashed) :
    π.ListEnabled t s (ids.map TaskAction.deliver) ∧
    (π.stepList t s (ids.map TaskAction.deliver)).crashed = s.crashed ∧
    (∀ id ∈ ids, id ∈ (π.stepList t s (ids.map TaskAction.deliver)).delivered) ∧
    (∀ id, id ∈ (π.stepList t s (ids.map TaskAction.deliver)).delivered ↔
      id ∈ s.delivered ∨ id ∈ ids) := by
  induction ids generalizing s with
  | nil => simp [TaskProtocol.listEnabled_nil, TaskProtocol.stepList_nil]
  | cons id rest ih =>
    rw [List.nodup_cons] at hnd
    obtain ⟨hnotmem, hnd_rest⟩ := hnd
    obtain ⟨pkt, hget, hnotd, hnotc⟩ := hok id List.mem_cons_self
    have ha_en : s.ActionEnabled (.deliver id) := ⟨pkt, hget, hnotd, hnotc⟩
    set s1 := π.stepAction t s (.deliver id) with hs1_def
    have hs1_crashed : s1.crashed = s.crashed := by
      rw [hs1_def, TaskProtocol.stepAction_deliver_some π hget, TaskState.applyOut_crashed]
    have hs1_deliv : s1.delivered = insert id s.delivered := by
      rw [hs1_def, TaskProtocol.stepAction_deliver_some π hget, TaskState.applyOut_delivered]
    have hs1_sent_pre : s.sent <+: s1.sent := π.stepAction_sent_prefix t s (.deliver id)
    have hok_rest : ∀ id' ∈ rest, ∃ pkt', s1.sent[id']? = some pkt' ∧
        id' ∉ s1.delivered ∧ pkt'.pkt.dest ∉ s1.crashed := by
      intro id' hid'
      obtain ⟨pkt', hget', hnotd', hnotc'⟩ := hok id' (List.mem_cons_of_mem id hid')
      refine ⟨pkt', list_prefix_getElem?_eq_some hs1_sent_pre hget', ?_, hs1_crashed ▸ hnotc'⟩
      rw [hs1_deliv, Finset.mem_insert]
      rintro (rfl | h)
      · exact hnotmem hid'
      · exact hnotd' h
    obtain ⟨hle_rest, hc_rest, hmem_rest, hiff_rest⟩ := ih s1 hnd_rest hok_rest
    refine ⟨⟨ha_en, hle_rest⟩, hc_rest.trans hs1_crashed, ?_, ?_⟩
    · intro x hx
      rw [List.map_cons, TaskProtocol.stepList_cons]
      rcases List.mem_cons.mp hx with rfl | hxr
      · exact (hiff_rest x).mpr (Or.inl (by rw [hs1_deliv]; exact Finset.mem_insert_self _ _))
      · exact hmem_rest x hxr
    · intro x
      rw [List.map_cons, TaskProtocol.stepList_cons, hiff_rest x, hs1_deliv, Finset.mem_insert,
        List.mem_cons]
      tauto

/-- Ticking a list of uncrashed processes is enabled and preserves `crashed` and `delivered`. -/
theorem tickList_enabled {P V S M : Type*} [DecidableEq P]
    (π : TaskProtocol P V S M) (t : ℕ) (s : TaskState P S M V) (ps : List P)
    (hok : ∀ p ∈ ps, p ∉ s.crashed) :
    π.ListEnabled t s (ps.map TaskAction.tick) ∧
    (π.stepList t s (ps.map TaskAction.tick)).crashed = s.crashed ∧
    (π.stepList t s (ps.map TaskAction.tick)).delivered = s.delivered := by
  induction ps generalizing s with
  | nil => exact ⟨trivial, rfl, rfl⟩
  | cons p rest ih =>
    have ha_en : s.ActionEnabled (.tick p) := hok p List.mem_cons_self
    set s1 := π.stepAction t s (.tick p)
    have hs1_c : s1.crashed = s.crashed := rfl
    have hs1_d : s1.delivered = s.delivered := rfl
    obtain ⟨hle, hc, hd⟩ := ih s1 (fun q hq => hs1_c ▸ hok q (List.mem_cons_of_mem p hq))
    exact ⟨⟨ha_en, hle⟩, hc.trans hs1_c, hd.trans hs1_d⟩

/-- Crashing a duplicate-free list of uncrashed processes adds them to `crashed` and leaves all
other state components unchanged. -/
theorem crashList_enabled {P V S M : Type*} [DecidableEq P]
    (π : TaskProtocol P V S M) (t : ℕ) (s : TaskState P S M V) (cs : List P)
    (hnd : cs.Nodup) (hdisj : ∀ p ∈ cs, p ∉ s.crashed) :
    π.ListEnabled t s (crashList cs) ∧
    (π.stepList t s (crashList cs)).crashed = s.crashed ∪ cs.toFinset ∧
    (π.stepList t s (crashList cs)).proc = s.proc ∧
    (π.stepList t s (crashList cs)).sent = s.sent ∧
    (π.stepList t s (crashList cs)).delivered = s.delivered ∧
    (π.stepList t s (crashList cs)).decisions = s.decisions := by
  induction cs generalizing s with
  | nil => simp [crashList, TaskProtocol.listEnabled_nil, TaskProtocol.stepList_nil]
  | cons p rest ih =>
    rw [List.nodup_cons] at hnd
    have ha : s.ActionEnabled (.crash p) := hdisj p List.mem_cons_self
    set s1 := π.stepAction t s (.crash p)
    have hdisj1 : ∀ q ∈ rest, q ∉ s1.crashed := by
      intro q hq hmem
      simp only [s1, TaskProtocol.stepAction_crash, Finset.mem_insert] at hmem
      rcases hmem with rfl | hmem'
      · exact hnd.1 hq
      · exact hdisj q (List.mem_cons_of_mem p hq) hmem'
    obtain ⟨hle, hc, hp, hs, hd, hdec⟩ := ih s1 hnd.2 hdisj1
    refine ⟨⟨ha, hle⟩, ?_, hp, hs, hd, hdec⟩
    rw [crashList, List.map_cons, TaskProtocol.stepList_cons, ← crashList, hc]
    ext x
    simp [s1, TaskProtocol.stepAction_crash]

/-- Every packet present after `stepList t s acts` with `sendTime < t` was already present in
`s.sent`. -/
theorem sent_before_of_sendTime_lt {P V S M : Type*} [DecidableEq P]
    (π : TaskProtocol P V S M) (t : ℕ) (s : TaskState P S M V) (acts : List (TaskAction P))
    {id : ℕ} {pkt : TimedPacket P M}
    (hget : (π.stepList t s acts).sent[id]? = some pkt) (hlt : pkt.sendTime < t) :
    s.sent[id]? = some pkt := by
  induction acts generalizing s with
  | nil => exact hget
  | cons a rest ih =>
    have h1 := ih (π.stepAction t s a) hget
    cases a with
    | tick _ =>
      rw [TaskProtocol.stepAction_tick, TaskState.applyOut_sent] at h1
      by_cases hlen : id < s.sent.length
      · rwa [List.getElem?_append_left hlen] at h1
      · rw [List.getElem?_append_right (Nat.le_of_not_lt hlen)] at h1
        have hmem := List.mem_of_getElem? h1
        rw [mkTimedPackets_eq_map, List.mem_map] at hmem
        obtain ⟨_, _, hpk⟩ := hmem
        rw [← hpk] at hlt; simp at hlt
    | deliver id₀ =>
      cases h0 : s.sent[id₀]? with
      | none => rwa [TaskProtocol.stepAction_deliver_none π h0] at h1
      | some _ =>
        rw [TaskProtocol.stepAction_deliver_some π h0, TaskState.applyOut_sent] at h1
        by_cases hlen : id < s.sent.length
        · rwa [List.getElem?_append_left hlen] at h1
        · rw [List.getElem?_append_right (Nat.le_of_not_lt hlen)] at h1
          have hmem := List.mem_of_getElem? h1
          rw [mkTimedPackets_eq_map, List.mem_map] at hmem
          obtain ⟨_, _, hpk⟩ := hmem
          rw [← hpk] at hlt; simp at hlt
    | crash _ => exact h1

/-- Indistinguishability invariant between two task configurations on a surviving set `Alive`. -/
structure AliveAgree {P S M V : Type*} [DecidableEq P]
    (Alive : Finset P) (s₁ s₂ : TaskState P S M V) : Prop where
  /-- Surviving processes hold identical local states. -/
  proc_eq : ∀ p ∈ Alive, s₁.proc p = s₂.proc p
  /-- Surviving processes have emitted identical decision sequences. -/
  decs_eq : ∀ p ∈ Alive, decsBy s₁.decisions p = decsBy s₂.decisions p
  /-- Undelivered `Alive → Alive` packet lists coincide. -/
  pending_eq : pendingAlivePkts s₁ Alive = pendingAlivePkts s₂ Alive
  /-- No process in `Alive` is crashed in `s₁`. -/
  crashed_disj₁ : ∀ p ∈ Alive, p ∉ s₁.crashed
  /-- No process in `Alive` is crashed in `s₂`. -/
  crashed_disj₂ : ∀ p ∈ Alive, p ∉ s₂.crashed

/-- Effect of `applyOut` on `pendingAlivePkts`. -/
theorem pendingAlivePkts_append_step {P S M V : Type*} [DecidableEq P]
    (s : TaskState P S M V) (Alive : Finset P) (p : P) (t : ℕ) (out : StepOut P S M V)
    (hdeliv_lt : ∀ id ∈ s.delivered, id < s.sent.length) :
    pendingAlivePkts (s.applyOut p t out) Alive =
      pendingAlivePkts s Alive ++
        if p ∈ Alive then
          (mkTimedPackets p t out.outgoing).filter (fun pkt => decide (pkt.pkt.dest ∈ Alive))
        else [] := by
  let newPkts := mkTimedPackets p t out.outgoing
  have hlen : (s.applyOut p t out).sent.length = s.sent.length + newPkts.length := by
    simp [newPkts]
  have hrange : List.range (s.sent.length + newPkts.length) =
      List.range s.sent.length ++ List.range' s.sent.length newPkts.length := by
    rw [List.range_add, List.range'_eq_map_range]
  simp only [pendingAlivePkts, pendingAliveIds, hlen, hrange, List.filter_append,
    List.filterMap_append]
  congr 1
  · have hflt : (List.range s.sent.length).filter (fun id =>
        match (s.applyOut p t out).sent[id]? with
        | some pkt => decide (id ∉ (s.applyOut p t out).delivered ∧
            pkt.pkt.src ∈ Alive ∧ pkt.pkt.dest ∈ Alive)
        | none => false) =
      (List.range s.sent.length).filter (fun id =>
        match s.sent[id]? with
        | some pkt => decide (id ∉ s.delivered ∧ pkt.pkt.src ∈ Alive ∧ pkt.pkt.dest ∈ Alive)
        | none => false) := by
      apply List.filter_congr
      intro id hid
      rw [TaskState.applyOut_sent, TaskState.applyOut_delivered,
        List.getElem?_append_left (List.mem_range.mp hid)]
    rw [hflt]
    apply List.filterMap_congr
    intro id hid
    rw [TaskState.applyOut_sent,
      List.getElem?_append_left (List.mem_range.mp (List.mem_filter.mp hid).1)]
  · have hgo : ∀ (l : List (TimedPacket P M)) (k : ℕ),
        (∀ pkt ∈ l, pkt.pkt.src = p) →
        (∀ id, k ≤ id → id ∉ s.delivered) →
        ((List.range' k l.length).filter fun id =>
          match l[id - k]? with
          | some pkt => decide (id ∉ s.delivered ∧ pkt.pkt.src ∈ Alive ∧ pkt.pkt.dest ∈ Alive)
          | none => false).filterMap (fun id => l[id - k]?) =
        if p ∈ Alive then l.filter (fun pkt => decide (pkt.pkt.dest ∈ Alive)) else [] := by
      intro l
      induction l with
      | nil => intro k _ _; split <;> rfl
      | cons x xs ih =>
        intro k hsrc hnd
        have hx_src : x.pkt.src = p := hsrc x List.mem_cons_self
        have hk_nd : k ∉ s.delivered := hnd k (Nat.le_refl k)
        simp only [List.length_cons, List.range'_succ, List.filter_cons, Nat.sub_self,
          List.getElem?_cons_zero, hk_nd, hx_src]
        have hshift : ∀ id ∈ List.range' (k + 1) xs.length,
            (x :: xs)[id - k]? = xs[id - (k + 1)]? := by
          intro id hid
          obtain ⟨i, _, rfl⟩ := List.mem_range'.mp hid
          have hpos : k + 1 + 1 * i - k = (k + 1 + 1 * i - (k + 1)) + 1 := by omega
          rw [hpos, List.getElem?_cons_succ]
        have hflt_eq : (List.range' (k + 1) xs.length).filter (fun id =>
            match (x :: xs)[id - k]? with
            | some pkt => decide (id ∉ s.delivered ∧ pkt.pkt.src ∈ Alive ∧ pkt.pkt.dest ∈ Alive)
            | none => false) =
          (List.range' (k + 1) xs.length).filter (fun id =>
            match xs[id - (k + 1)]? with
            | some pkt => decide (id ∉ s.delivered ∧ pkt.pkt.src ∈ Alive ∧ pkt.pkt.dest ∈ Alive)
            | none => false) :=
          List.filter_congr fun id hid => by rw [hshift id hid]
        have hfm_tail : ((List.range' (k + 1) xs.length).filter (fun id =>
            match xs[id - (k + 1)]? with
            | some pkt => decide (id ∉ s.delivered ∧ pkt.pkt.src ∈ Alive ∧ pkt.pkt.dest ∈ Alive)
            | none => false)).filterMap (fun id => (x :: xs)[id - k]?) =
          ((List.range' (k + 1) xs.length).filter (fun id =>
            match xs[id - (k + 1)]? with
            | some pkt => decide (id ∉ s.delivered ∧ pkt.pkt.src ∈ Alive ∧ pkt.pkt.dest ∈ Alive)
            | none => false)).filterMap (fun id => xs[id - (k + 1)]?) :=
          List.filterMap_congr fun id hid => hshift id (List.mem_filter.mp hid).1
        have hih := ih (k + 1) (fun y hy => hsrc y (List.mem_cons_of_mem x hy))
          (fun id hid => hnd id (by omega))
        by_cases hpA : p ∈ Alive
        · simp only [hpA, true_and, ↓reduceIte]
          by_cases hdA : x.pkt.dest ∈ Alive
          · simp only [hdA, not_false_eq_true, and_self, decide_true, ↓reduceIte,
              List.filterMap_cons, Nat.sub_self, List.getElem?_cons_zero, hflt_eq, hfm_tail,
              hih, hpA]
          · simp only [hdA, and_false, decide_false, Bool.false_eq_true, ↓reduceIte, hflt_eq,
              hfm_tail, hih, hpA]
        · simp only [hpA, false_and, and_false, decide_false, Bool.false_eq_true, ↓reduceIte,
            hflt_eq, hfm_tail, hih]
    have hidx : ∀ id ∈ List.range' s.sent.length newPkts.length,
        (s.applyOut p t out).sent[id]? = newPkts[id - s.sent.length]? := by
      intro id hid
      obtain ⟨i, _, rfl⟩ := List.mem_range'.mp hid
      rw [TaskState.applyOut_sent, List.getElem?_append_right (by omega)]
    have hflt2 : (List.range' s.sent.length newPkts.length).filter (fun id =>
        match (s.applyOut p t out).sent[id]? with
        | some pkt => decide (id ∉ (s.applyOut p t out).delivered ∧
            pkt.pkt.src ∈ Alive ∧ pkt.pkt.dest ∈ Alive)
        | none => false) =
      (List.range' s.sent.length newPkts.length).filter (fun id =>
        match newPkts[id - s.sent.length]? with
        | some pkt => decide (id ∉ s.delivered ∧ pkt.pkt.src ∈ Alive ∧ pkt.pkt.dest ∈ Alive)
        | none => false) :=
      List.filter_congr fun id hid => by rw [hidx id hid]; rfl
    rw [hflt2]
    have hfm2 : ((List.range' s.sent.length newPkts.length).filter (fun id =>
        match newPkts[id - s.sent.length]? with
        | some pkt => decide (id ∉ s.delivered ∧ pkt.pkt.src ∈ Alive ∧ pkt.pkt.dest ∈ Alive)
        | none => false)).filterMap (fun id => (s.applyOut p t out).sent[id]?) =
      ((List.range' s.sent.length newPkts.length).filter (fun id =>
        match newPkts[id - s.sent.length]? with
        | some pkt => decide (id ∉ s.delivered ∧ pkt.pkt.src ∈ Alive ∧ pkt.pkt.dest ∈ Alive)
        | none => false)).filterMap (fun id => newPkts[id - s.sent.length]?) :=
      List.filterMap_congr fun id hid => hidx id (List.mem_filter.mp hid).1
    rw [hfm2]
    exact hgo newPkts s.sent.length
      (fun pkt hm => by obtain ⟨_, _, rfl⟩ := List.mem_map.mp hm; rfl)
      (fun id hid hmem => Nat.not_lt.mpr hid (hdeliv_lt id hmem))

/-- Enabled steps maintain the invariant that every delivered ID is `< sent.length`. -/
theorem stepAction_delivered_lt {P V S M : Type*} [DecidableEq P]
    (π : TaskProtocol P V S M) (t : ℕ) {s : TaskState P S M V} {a : TaskAction P}
    (hen : s.ActionEnabled a) (hlt : ∀ id ∈ s.delivered, id < s.sent.length) :
    ∀ id ∈ (π.stepAction t s a).delivered, id < (π.stepAction t s a).sent.length := by
  intro id hid
  have hlen_le : s.sent.length ≤ (π.stepAction t s a).sent.length :=
    List.IsPrefix.length_le (π.stepAction_sent_prefix t s a)
  cases a with
  | tick _ | crash _ => exact Nat.lt_of_lt_of_le (hlt id hid) hlen_le
  | deliver id₀ =>
    obtain ⟨pkt, hget, _, _⟩ := hen
    have hlt₀ : id₀ < s.sent.length := by
      by_contra hge; rw [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at hget; cases hget
    simp only [TaskProtocol.stepAction_deliver_some π hget, TaskState.applyOut_delivered,
      Finset.mem_insert] at hid
    rcases hid with rfl | hmem
    · exact Nat.lt_of_lt_of_le hlt₀ hlen_le
    · exact Nat.lt_of_lt_of_le (hlt id hmem) hlen_le

/-- Enabled action lists maintain the invariant that every delivered ID is `< sent.length`. -/
theorem stepList_delivered_lt {P V S M : Type*} [DecidableEq P]
    (π : TaskProtocol P V S M) (t : ℕ) {s : TaskState P S M V} {acts : List (TaskAction P)}
    (hen : π.ListEnabled t s acts) (hlt : ∀ id ∈ s.delivered, id < s.sent.length) :
    ∀ id ∈ (π.stepList t s acts).delivered, id < (π.stepList t s acts).sent.length := by
  induction acts generalizing s with
  | nil => exact hlt
  | cons a rest ih => exact ih hen.2 (stepAction_delivered_lt π t hen.1 hlt)

/-- Delivering all pending `Alive → Alive` packets preserves `AliveAgree`. -/
theorem deliverPendingAlive_agree {P V S M : Type*} [DecidableEq P]
    (π : TaskProtocol P V S M) (Alive : Finset P) (t : ℕ)
    {s₁ s₂ : TaskState P S M V} (hag : AliveAgree Alive s₁ s₂)
    (hlt₁ : ∀ id ∈ s₁.delivered, id < s₁.sent.length)
    (hlt₂ : ∀ id ∈ s₂.delivered, id < s₂.sent.length) :
    AliveAgree Alive
      (π.stepList t s₁ ((pendingAliveIds s₁ Alive).map TaskAction.deliver))
      (π.stepList t s₂ ((pendingAliveIds s₂ Alive).map TaskAction.deliver)) := by
  have hgo : ∀ (ids₁ ids₂ : List ℕ) (u₁ u₂ : TaskState P S M V),
      ids₁.Nodup → ids₂.Nodup →
      (∀ id ∈ ids₁, ∃ pkt, u₁.sent[id]? = some pkt ∧ id ∉ u₁.delivered ∧
        pkt.pkt.src ∈ Alive ∧ pkt.pkt.dest ∈ Alive) →
      (∀ id ∈ ids₂, ∃ pkt, u₂.sent[id]? = some pkt ∧ id ∉ u₂.delivered ∧
        pkt.pkt.src ∈ Alive ∧ pkt.pkt.dest ∈ Alive) →
      ids₁.filterMap (fun id => u₁.sent[id]?) = ids₂.filterMap (fun id => u₂.sent[id]?) →
      (∀ p ∈ Alive, u₁.proc p = u₂.proc p) →
      (∀ p ∈ Alive, decsBy u₁.decisions p = decsBy u₂.decisions p) →
      (∀ p ∈ Alive, p ∉ u₁.crashed) → (∀ p ∈ Alive, p ∉ u₂.crashed) →
      (∀ id ∈ u₁.delivered, id < u₁.sent.length) →
      (∀ id ∈ u₂.delivered, id < u₂.sent.length) →
      ((pendingAliveIds u₁ Alive).filter (fun id => decide (id ∉ ids₁))).filterMap
          (fun id => u₁.sent[id]?) =
        ((pendingAliveIds u₂ Alive).filter (fun id => decide (id ∉ ids₂))).filterMap
          (fun id => u₂.sent[id]?) →
      AliveAgree Alive
        (π.stepList t u₁ (ids₁.map TaskAction.deliver))
        (π.stepList t u₂ (ids₂.map TaskAction.deliver)) := by
    intro ids₁
    induction ids₁ with
    | nil =>
      intro ids₂ u₁ u₂ _ _ _ hok₂ hfm hp hdec hc₁ hc₂ _ _ htail
      cases ids₂ with
      | nil =>
        exact ⟨hp, hdec, by
          simpa [pendingAlivePkts, TaskProtocol.stepList_nil] using htail, hc₁, hc₂⟩
      | cons id₂ _ =>
        obtain ⟨pkt₂, hget₂, _⟩ := hok₂ id₂ List.mem_cons_self
        simp [hget₂] at hfm
    | cons id₁ rest₁ ih =>
      intro ids₂ u₁ u₂ hnd₁ hnd₂ hok₁ hok₂ hfm hp hdec hc₁ hc₂ hlu₁ hlu₂ htail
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
            ({ u₁ with delivered := insert id₁ u₁.delivered } : TaskState _ _ _ _).applyOut
              pkt₁.pkt.dest t
              (π.onRecv pkt₁.pkt.dest t pkt₁.pkt.src pkt₁.pkt.body (u₁.proc pkt₁.pkt.dest)) :=
          TaskProtocol.stepAction_deliver_some π hget₁
        have hstep₂_eq : u₂' =
            ({ u₂ with delivered := insert id₂ u₂.delivered } : TaskState _ _ _ _).applyOut
              pkt₁.pkt.dest t
              (π.onRecv pkt₁.pkt.dest t pkt₁.pkt.src pkt₁.pkt.body (u₁.proc pkt₁.pkt.dest)) := by
          rw [hout_eq]; exact TaskProtocol.stepAction_deliver_some π hget₂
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
          rw [hstep₁_eq, TaskState.applyOut_delivered, Finset.mem_insert]
          rintro (rfl | hm)
          · exact hnd₁.1 hid
          · exact hnd hm
        have hok₂' : ∀ id ∈ rest₂, ∃ pkt, u₂'.sent[id]? = some pkt ∧ id ∉ u₂'.delivered ∧
            pkt.pkt.src ∈ Alive ∧ pkt.pkt.dest ∈ Alive := by
          intro id hid
          obtain ⟨pkt, hg, hnd, hs, hd⟩ := hok₂ id (List.mem_cons_of_mem id₂ hid)
          refine ⟨pkt, list_prefix_getElem?_eq_some hpre₂ hg, ?_, hs, hd⟩
          rw [hstep₂_eq, TaskState.applyOut_delivered, Finset.mem_insert]
          rintro (rfl | hm)
          · exact hnd₂.1 hid
          · exact hnd hm
        have hfm_rest' :
            rest₁.filterMap (fun id => u₁'.sent[id]?) =
              rest₂.filterMap (fun id => u₂'.sent[id]?) := by
          have hc1 : rest₁.filterMap (fun id => u₁'.sent[id]?) =
              rest₁.filterMap (fun id => u₁.sent[id]?) :=
            List.filterMap_congr fun id hid => by
              obtain ⟨pkt, hg, _⟩ := hok₁ id (List.mem_cons_of_mem id₁ hid)
              rw [hg, list_prefix_getElem?_eq_some hpre₁ hg]
          have hc2 : rest₂.filterMap (fun id => u₂'.sent[id]?) =
              rest₂.filterMap (fun id => u₂.sent[id]?) :=
            List.filterMap_congr fun id hid => by
              obtain ⟨pkt, hg, _⟩ := hok₂ id (List.mem_cons_of_mem id₂ hid)
              rw [hg, list_prefix_getElem?_eq_some hpre₂ hg]
          rw [hc1, hc2, hfm_rest]
        have htail_step : ∀ (u : TaskState P S M V) (id₀ : ℕ) (rest : List ℕ)
            (out : StepOut P S M V)
            (hlu : ∀ id ∈ insert id₀ u.delivered, id < u.sent.length)
            (hrest_lt : ∀ id ∈ rest, id < u.sent.length),
            let u' := ({ u with delivered := insert id₀ u.delivered } : TaskState _ _ _ _).applyOut
              pkt₁.pkt.dest t out
            ((pendingAliveIds u' Alive).filter (fun id => decide (id ∉ rest))).filterMap
                (fun id => u'.sent[id]?) =
              ((pendingAliveIds u Alive).filter (fun id => decide (id ∉ id₀ :: rest))).filterMap
                (fun id => u.sent[id]?) ++
              if pkt₁.pkt.dest ∈ Alive then
                (mkTimedPackets pkt₁.pkt.dest t out.outgoing).filter
                  (fun pkt => decide (pkt.pkt.dest ∈ Alive))
              else [] := by
          intro u id₀ rest out hlu hrest_lt
          set uIns : TaskState P S M V := { u with delivered := insert id₀ u.delivered }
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
              ((pendingAliveIds u Alive).filter (fun id => decide (id ∉ id₀ :: rest))).filterMap
                (fun id => u.sent[id]?) := by
            have hf : ((List.range u.sent.length).filter (fun id =>
                match u'.sent[id]? with
                | some pkt =>
                  decide (id ∉ u'.delivered ∧ pkt.pkt.src ∈ Alive ∧ pkt.pkt.dest ∈ Alive)
                | none => false)).filter (fun id => decide (id ∉ rest)) =
              (pendingAliveIds u Alive).filter (fun id => decide (id ∉ id₀ :: rest)) := by
              simp only [pendingAliveIds, List.filter_filter]
              apply List.filter_congr
              intro id hid
              have hlt := List.mem_range.mp hid
              have hget : u'.sent[id]? = u.sent[id]? := by
                simp only [u', uIns, TaskState.applyOut_sent]; exact List.getElem?_append_left hlt
              rw [hget]
              cases u.sent[id]? with
              | none => simp
              | some pkt =>
                simp only [u', uIns, TaskState.applyOut_delivered, Finset.mem_insert,
                  List.mem_cons, not_or]
                by_cases h1 : id = id₀ <;> by_cases h2 : id ∈ u.delivered <;>
                  by_cases h3 : id ∈ rest <;> by_cases h4 : pkt.pkt.src ∈ Alive <;>
                  by_cases h5 : pkt.pkt.dest ∈ Alive <;> simp [h1, h2, h3, h4, h5]
            rw [hf]
            apply List.filterMap_congr
            intro id hid
            have hlt : id < u.sent.length :=
              List.mem_range.mp (List.mem_filter.mp (List.mem_filter.mp hid).1).1
            simp only [u', uIns, TaskState.applyOut_sent]; exact List.getElem?_append_left hlt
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
              rw [List.filter_eq_self]
              intro id hid
              obtain ⟨i, _, rfl⟩ := List.mem_range'.mp (List.mem_filter.mp hid).1
              exact decide_eq_true fun hm => Nat.not_lt.mpr (by omega) (hrest_lt _ hm)
            rw [hdrop]
            have hfull := pendingAlivePkts_append_step uIns Alive pkt₁.pkt.dest t out hlu
            have hfull' : pendingAlivePkts u' Alive = pendingAlivePkts uIns Alive ++
                if pkt₁.pkt.dest ∈ Alive then
                  newPkts.filter (fun pkt => decide (pkt.pkt.dest ∈ Alive))
                else [] := hfull
            rw [pendingAlivePkts, pendingAliveIds, hlen', hrange', List.filter_append,
              List.filterMap_append] at hfull'
            have hpref_eq : ((List.range uIns.sent.length).filter (fun id =>
                match u'.sent[id]? with
                | some pkt =>
                  decide (id ∉ u'.delivered ∧ pkt.pkt.src ∈ Alive ∧ pkt.pkt.dest ∈ Alive)
                | none => false)).filterMap (fun id => u'.sent[id]?) =
              pendingAlivePkts uIns Alive := by
              have hf : (List.range uIns.sent.length).filter (fun id =>
                  match u'.sent[id]? with
                  | some pkt =>
                    decide (id ∉ u'.delivered ∧ pkt.pkt.src ∈ Alive ∧ pkt.pkt.dest ∈ Alive)
                  | none => false) = pendingAliveIds uIns Alive := by
                apply List.filter_congr
                intro id hid
                simp only [u', TaskState.applyOut_sent, TaskState.applyOut_delivered]
                rw [List.getElem?_append_left (List.mem_range.mp hid)]
              rw [hf]
              apply List.filterMap_congr
              intro id hid
              simp only [u', TaskState.applyOut_sent]
              exact List.getElem?_append_left (List.mem_range.mp (List.mem_filter.mp hid).1)
            rw [hpref_eq] at hfull'
            exact List.append_cancel_left hfull'
          simp only [pendingAliveIds, hlen', hrange', List.filter_append, List.filterMap_append]
          rw [hleft, hright]
          rfl
        have hrest₁_lt : ∀ id ∈ rest₁, id < u₁.sent.length := by
          intro id hid
          obtain ⟨_, hg, _⟩ := hok₁ id (List.mem_cons_of_mem id₁ hid)
          by_contra hge; rw [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at hg; cases hg
        have hrest₂_lt : ∀ id ∈ rest₂, id < u₂.sent.length := by
          intro id hid
          obtain ⟨_, hg, _⟩ := hok₂ id (List.mem_cons_of_mem id₂ hid)
          by_contra hge; rw [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at hg; cases hg
        have htail' :
            ((pendingAliveIds u₁' Alive).filter (fun id => decide (id ∉ rest₁))).filterMap
                (fun id => u₁'.sent[id]?) =
            ((pendingAliveIds u₂' Alive).filter (fun id => decide (id ∉ rest₂))).filterMap
                (fun id => u₂'.sent[id]?) := by
          rw [hstep₁_eq, hstep₂_eq,
            htail_step u₁ id₁ rest₁ _ hlu₁_ins hrest₁_lt,
            htail_step u₂ id₂ rest₂ _ hlu₂_ins hrest₂_lt, htail]
        refine ih rest₂ u₁' u₂' hnd₁.2 hnd₂.2 hok₁' hok₂' hfm_rest' ?_ ?_ ?_ ?_ ?_ ?_ htail'
        · intro q hq
          rw [hstep₁_eq, hstep₂_eq, TaskState.applyOut_proc, TaskState.applyOut_proc]
          by_cases hqp : q = pkt₁.pkt.dest <;> simp [hqp, hp q hq]
        · intro q hq
          rw [hstep₁_eq, hstep₂_eq]
          by_cases hqp : q = pkt₁.pkt.dest
          · subst hqp; rw [decsBy_applyOut_self, decsBy_applyOut_self, hdec _ hq]
          · rw [decsBy_applyOut_ne _ hqp, decsBy_applyOut_ne _ hqp]; exact hdec q hq
        · intro q hq; rw [hstep₁_eq]; exact hc₁ q hq
        · intro q hq; rw [hstep₂_eq]; exact hc₂ q hq
        · exact stepAction_delivered_lt π t ⟨pkt₁, hget₁, hnotd₁, hc₁ _ hdest₁⟩ hlu₁
        · exact stepAction_delivered_lt π t ⟨pkt₁, hget₂, hnotd₂, hc₂ _ hdest₁⟩ hlu₂
  have htail_nil : ∀ (u : TaskState P S M V),
      ((pendingAliveIds u Alive).filter (fun id => decide (id ∉ pendingAliveIds u Alive))).filterMap
        (fun id => u.sent[id]?) = [] := by
    intro u
    have hflt : (pendingAliveIds u Alive).filter
        (fun id => decide (id ∉ pendingAliveIds u Alive)) = [] := by
      rw [List.filter_eq_nil_iff]; intro id hid; simp [hid]
    rw [hflt]; rfl
  exact hgo (pendingAliveIds s₁ Alive) (pendingAliveIds s₂ Alive) s₁ s₂
    (pendingAliveIds_nodup s₁ Alive) (pendingAliveIds_nodup s₂ Alive)
    (fun _ hid => mem_pendingAliveIds_iff.mp hid)
    (fun _ hid => mem_pendingAliveIds_iff.mp hid)
    hag.pending_eq hag.proc_eq hag.decs_eq hag.crashed_disj₁ hag.crashed_disj₂ hlt₁ hlt₂
    (by rw [htail_nil, htail_nil])

/-- Ticking processes in `Alive` preserves `AliveAgree`. -/
theorem tickAlive_agree {P V S M : Type*} [DecidableEq P]
    (π : TaskProtocol P V S M) (Alive : Finset P) (t : ℕ) (ps : List P)
    (hps : ∀ p ∈ ps, p ∈ Alive)
    {s₁ s₂ : TaskState P S M V} (hag : AliveAgree Alive s₁ s₂)
    (hlt₁ : ∀ id ∈ s₁.delivered, id < s₁.sent.length)
    (hlt₂ : ∀ id ∈ s₂.delivered, id < s₂.sent.length) :
    AliveAgree Alive
      (π.stepList t s₁ (ps.map TaskAction.tick))
      (π.stepList t s₂ (ps.map TaskAction.tick)) := by
  induction ps generalizing s₁ s₂ with
  | nil => exact hag
  | cons p rest ih =>
    have hpA : p ∈ Alive := hps p List.mem_cons_self
    have hout_eq : π.onTick p t (s₁.proc p) = π.onTick p t (s₂.proc p) := by
      rw [hag.proc_eq p hpA]
    set s₁' := π.stepAction t s₁ (.tick p)
    set s₂' := π.stepAction t s₂ (.tick p)
    have hag' : AliveAgree Alive s₁' s₂' := {
      proc_eq := fun q hq => by
        simp only [s₁', s₂', TaskProtocol.stepAction_tick, TaskState.applyOut_proc, hout_eq]
        by_cases hqp : q = p <;> simp [hqp, hag.proc_eq q hq]
      decs_eq := fun q hq => by
        simp only [s₁', s₂', TaskProtocol.stepAction_tick, hout_eq]
        by_cases hqp : q = p
        · subst hqp; rw [decsBy_applyOut_self, decsBy_applyOut_self, hag.decs_eq q hq]
        · rw [decsBy_applyOut_ne _ hqp, decsBy_applyOut_ne _ hqp, hag.decs_eq q hq]
      pending_eq := by
        simp only [s₁', s₂', TaskProtocol.stepAction_tick]
        rw [pendingAlivePkts_append_step s₁ Alive p t _ hlt₁,
          pendingAlivePkts_append_step s₂ Alive p t _ hlt₂, hag.pending_eq, hout_eq]
      crashed_disj₁ := hag.crashed_disj₁
      crashed_disj₂ := hag.crashed_disj₂ }
    exact ih (fun q hq => hps q (List.mem_cons_of_mem p hq)) hag'
      (stepAction_delivered_lt π t (hag.crashed_disj₁ p hpA) hlt₁)
      (stepAction_delivered_lt π t (hag.crashed_disj₂ p hpA) hlt₂)

/-- One full canonical synchronous step (`canonicalSyncEvents`) preserves `AliveAgree`. -/
theorem canonicalSyncEvents_agree {P V S M : Type*} [DecidableEq P]
    (π : TaskProtocol P V S M) (Alive : Finset P) (aliveOrder : List P)
    (halive : ∀ p ∈ aliveOrder, p ∈ Alive) (t : ℕ)
    {s₁ s₂ : TaskState P S M V} (hag : AliveAgree Alive s₁ s₂)
    (hlt₁ : ∀ id ∈ s₁.delivered, id < s₁.sent.length)
    (hlt₂ : ∀ id ∈ s₂.delivered, id < s₂.sent.length) :
    AliveAgree Alive
      (π.stepList t s₁ (canonicalSyncEvents Alive aliveOrder s₁))
      (π.stepList t s₂ (canonicalSyncEvents Alive aliveOrder s₂)) := by
  simp only [canonicalSyncEvents, TaskProtocol.stepList_append]
  have hen₁ : π.ListEnabled t s₁ ((pendingAliveIds s₁ Alive).map TaskAction.deliver) :=
    (deliverIds_enabled π t s₁ _ (pendingAliveIds_nodup s₁ Alive) fun _ hid => by
      obtain ⟨pkt, hg, hnd, _, hd⟩ := mem_pendingAliveIds_iff.mp hid
      exact ⟨pkt, hg, hnd, hag.crashed_disj₁ _ hd⟩).1
  have hen₂ : π.ListEnabled t s₂ ((pendingAliveIds s₂ Alive).map TaskAction.deliver) :=
    (deliverIds_enabled π t s₂ _ (pendingAliveIds_nodup s₂ Alive) fun _ hid => by
      obtain ⟨pkt, hg, hnd, _, hd⟩ := mem_pendingAliveIds_iff.mp hid
      exact ⟨pkt, hg, hnd, hag.crashed_disj₂ _ hd⟩).1
  exact tickAlive_agree π Alive t aliveOrder halive
    (deliverPendingAlive_agree π Alive t hag hlt₁ hlt₂)
    (stepList_delivered_lt π t hen₁ hlt₁)
    (stepList_delivered_lt π t hen₂ hlt₂)

/-- Enabledness, crash preservation, delivery guarantee, and tick uniqueness for
`canonicalSyncEvents`. -/
theorem canonicalSyncEvents_valid {P V S M : Type*} [DecidableEq P]
    (π : TaskProtocol P V S M) (Alive : Finset P) (aliveOrder : List P)
    (hnd : aliveOrder.Nodup) (hmem : ∀ p, p ∈ aliveOrder ↔ p ∈ Alive)
    (t : ℕ) (s : TaskState P S M V) (hdisj : ∀ p ∈ Alive, p ∉ s.crashed) :
    let acts := canonicalSyncEvents Alive aliveOrder s
    π.ListEnabled t s acts ∧
    (π.stepList t s acts).crashed = s.crashed ∧
    (∀ id pkt, s.sent[id]? = some pkt → pkt.pkt.src ∈ Alive → pkt.pkt.dest ∈ Alive →
      id ∈ (π.stepList t s acts).delivered) ∧
    (∀ p, acts.count (.tick p) ≤ 1) ∧
    (∀ p ∈ Alive, .tick p ∈ acts) := by
  have hdeliv := deliverIds_enabled π t s (pendingAliveIds s Alive) (pendingAliveIds_nodup s Alive)
    (fun _ hid => by
      obtain ⟨pkt, hg, hnd', _, hd⟩ := mem_pendingAliveIds_iff.mp hid
      exact ⟨pkt, hg, hnd', hdisj _ hd⟩)
  set s1 := π.stepList t s ((pendingAliveIds s Alive).map TaskAction.deliver)
  have htick := tickList_enabled π t s1 aliveOrder
    (fun p hp => hdeliv.2.1 ▸ hdisj p ((hmem p).mp hp))
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [canonicalSyncEvents, TaskProtocol.listEnabled_append]
    exact ⟨hdeliv.1, htick.1⟩
  · rw [canonicalSyncEvents, TaskProtocol.stepList_append]
    exact htick.2.1.trans hdeliv.2.1
  · intro id pkt hget hsrc hdest
    rw [canonicalSyncEvents, TaskProtocol.stepList_append, htick.2.2]
    by_cases hid : id ∈ s.delivered
    · exact (hdeliv.2.2.2 id).mpr (Or.inl hid)
    · exact hdeliv.2.2.1 id (mem_pendingAliveIds_iff.mpr ⟨pkt, hget, hid, hsrc, hdest⟩)
  · intro p
    rw [canonicalSyncEvents, List.count_append]
    have hc1 : ((pendingAliveIds s Alive).map TaskAction.deliver).count (.tick p) = 0 := by
      rw [List.count_eq_zero]; intro hm; obtain ⟨_, _, h⟩ := List.mem_map.mp hm; cases h
    have hc2 : (aliveOrder.map TaskAction.tick).count (.tick p) ≤ 1 :=
      List.nodup_iff_count_le_one.mp
        (hnd.map (f := TaskAction.tick) fun _ _ h => by injection h) (.tick p)
    omega
  · intro p hp
    exact List.mem_append_right _ (List.mem_map.mpr ⟨p, (hmem p).mpr hp, rfl⟩)

/-- Any list of ticks `∉ A`, deliveries with `dest ∉ A`, and crashes preserves `proc`, `decsBy`,
and `pendingAlivePkts` on `A`. -/
theorem stepList_outside_preserves {P V S M : Type*} [DecidableEq P]
    (π : TaskProtocol P V S M) (A : Finset P) (t : ℕ)
    (s : TaskState P S M V) (acts : List (TaskAction P))
    (hen : π.ListEnabled t s acts)
    (hlt : ∀ id ∈ s.delivered, id < s.sent.length)
    (hout : ∀ a ∈ acts, match a with
      | .tick p => p ∉ A
      | .deliver id => ∃ pkt, s.sent[id]? = some pkt ∧ pkt.pkt.dest ∉ A
      | .crash _ => True) :
    (∀ p ∈ A, (π.stepList t s acts).proc p = s.proc p) ∧
    (∀ p ∈ A, decsBy (π.stepList t s acts).decisions p = decsBy s.decisions p) ∧
    pendingAlivePkts (π.stepList t s acts) A = pendingAlivePkts s A := by
  induction acts generalizing s with
  | nil => exact ⟨fun _ _ => rfl, fun _ _ => rfl, rfl⟩
  | cons a rest ih =>
    have ha := hout a List.mem_cons_self
    set s1 := π.stepAction t s a
    have hpre := π.stepAction_sent_prefix t s a
    have hrest_out : ∀ b ∈ rest, match b with
        | .tick p => p ∉ A
        | .deliver id => ∃ pkt, s1.sent[id]? = some pkt ∧ pkt.pkt.dest ∉ A
        | .crash _ => True := by
      intro b hb
      have hnb := hout b (List.mem_cons_of_mem a hb)
      cases b with
      | tick _ | crash _ => exact hnb
      | deliver id =>
        obtain ⟨pkt, hg, hnd⟩ := hnb
        exact ⟨pkt, list_prefix_getElem?_eq_some hpre hg, hnd⟩
    obtain ⟨hp', hd', hpend'⟩ := ih s1 hen.2 (stepAction_delivered_lt π t hen.1 hlt) hrest_out
    cases a with
    | crash _ => exact ⟨hp', hd', hpend'⟩
    | tick p =>
      have hp_notA : p ∉ A := ha
      refine ⟨fun q hq => ?_, fun q hq => ?_, ?_⟩
      · rw [TaskProtocol.stepList_cons, hp' q hq]
        have hne : q ≠ p := fun h => hp_notA (by rw [← h]; exact hq)
        simp [s1, TaskProtocol.stepAction_tick, hne]
      · rw [TaskProtocol.stepList_cons, hd' q hq]
        exact decsBy_applyOut_ne _ (fun h => hp_notA (by rw [← h]; exact hq)) _ _
      · rw [TaskProtocol.stepList_cons, hpend']
        simp only [s1, TaskProtocol.stepAction_tick]
        rw [pendingAlivePkts_append_step s A p t _ hlt]
        simp [hp_notA]
    | deliver id =>
      obtain ⟨pkt, hget, hdest_notA⟩ := ha
      have hstep_eq : s1 =
          ({ s with delivered := insert id s.delivered } : TaskState _ _ _ _).applyOut
            pkt.pkt.dest t
            (π.onRecv pkt.pkt.dest t pkt.pkt.src pkt.pkt.body (s.proc pkt.pkt.dest)) :=
        TaskProtocol.stepAction_deliver_some π hget
      have hlt_id : id < s.sent.length := by
        by_contra hge; rw [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at hget; cases hget
      have hlt_ins : ∀ x ∈ insert id s.delivered, x < s.sent.length := by
        intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hm
        · exact hlt_id
        · exact hlt x hm
      have hpend1 : pendingAlivePkts s1 A = pendingAlivePkts s A := by
        rw [hstep_eq, pendingAlivePkts_append_step _ A pkt.pkt.dest t _ hlt_ins]
        simp only [hdest_notA, ↓reduceIte, List.append_nil]
        suffices hids :
            pendingAliveIds
              ({ s with delivered := insert id s.delivered } : TaskState _ _ _ _) A =
            pendingAliveIds s A by simp only [pendingAlivePkts, hids]
        apply List.filter_congr
        intro x _
        by_cases hxe : x = id
        · subst hxe; simp [hget, hdest_notA]
        · cases s.sent[x]? <;> simp [Finset.mem_insert, hxe]
      refine ⟨fun q hq => ?_, fun q hq => ?_, by rw [TaskProtocol.stepList_cons, hpend', hpend1]⟩
      · rw [TaskProtocol.stepList_cons, hp' q hq, hstep_eq]
        have hne : q ≠ pkt.pkt.dest := fun h => hdest_notA (by rw [← h]; exact hq)
        simp [hne]
      · rw [TaskProtocol.stepList_cons, hd' q hq, hstep_eq]
        exact decsBy_applyOut_ne _ (fun h => hdest_notA (by rw [← h]; exact hq)) _ _

end Papers.arxiv_2505_03627
