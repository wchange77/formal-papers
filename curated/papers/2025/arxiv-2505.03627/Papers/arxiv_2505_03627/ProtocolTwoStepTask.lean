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

public import Papers.arxiv_2505_03627.ProtocolTermination

/-!
# Two-Step Fast Path for Consensus Tasks (Theorem 1, "if" Direction)

Provides deterministic synchronous scheduler helpers and constructs explicit `E`-faulty
synchronous executions (`syncTaskRun`) for `fastTaskProtocol`, proving that it satisfies
the `e`-two-step consensus task specification (`def:fast-task`) and `f`-resilience whenever
`max (2 * e + f) (2 * f + 1) ≤ |Π|` (`main.tex:276-278`, `304-438`).
-/

public section

namespace Papers.arxiv_2505_03627

/-! ### Part 1: Deterministic Synchronous Scheduler Lists & Unified Fast-Path Lemmas -/

theorem allProcs_nodup {P : Type*} [Fintype P] (ord : P ≃ Fin (Fintype.card P)) :
    (allProcs ord).Nodup :=
  (List.nodup_finRange (Fintype.card P)).map ord.symm.injective

/-- Deterministic duplicate-free list of processes in `E`. -/
@[expose] def faultyList {P : Type*} [Fintype P] [DecidableEq P]
    (ord : P ≃ Fin (Fintype.card P)) (E : Finset P) : List P :=
  (allProcs ord).filter fun q => decide (q ∈ E)

/-- Deterministic duplicate-free list of processes in `Π \ E`. -/
@[expose] def correctList {P : Type*} [Fintype P] [DecidableEq P]
    (ord : P ≃ Fin (Fintype.card P)) (E : Finset P) : List P :=
  (allProcs ord).filter fun q => decide (q ∉ E)

/-- Deterministic duplicate-free list of processes in `S`. -/
@[expose] def procSubList {P : Type*} [Fintype P] [DecidableEq P]
    (ord : P ≃ Fin (Fintype.card P)) (S : Finset P) : List P :=
  (allProcs ord).filter fun q => decide (q ∈ S)

theorem faultyList_nodup {P : Type*} [Fintype P] [DecidableEq P]
    (ord : P ≃ Fin (Fintype.card P)) (E : Finset P) : (faultyList ord E).Nodup :=
  (allProcs_nodup ord).filter _

theorem correctList_nodup {P : Type*} [Fintype P] [DecidableEq P]
    (ord : P ≃ Fin (Fintype.card P)) (E : Finset P) : (correctList ord E).Nodup :=
  (allProcs_nodup ord).filter _

theorem procSubList_nodup {P : Type*} [Fintype P] [DecidableEq P]
    (ord : P ≃ Fin (Fintype.card P)) (S : Finset P) : (procSubList ord S).Nodup :=
  (allProcs_nodup ord).filter _

theorem mem_faultyList_iff {P : Type*} [Fintype P] [DecidableEq P]
    (ord : P ≃ Fin (Fintype.card P)) (E : Finset P) (q : P) :
    q ∈ faultyList ord E ↔ q ∈ E := by
  simp [faultyList, mem_allProcs]

theorem mem_correctList_iff {P : Type*} [Fintype P] [DecidableEq P]
    (ord : P ≃ Fin (Fintype.card P)) (E : Finset P) (q : P) :
    q ∈ correctList ord E ↔ q ∉ E := by
  simp [correctList, mem_allProcs]

theorem mem_procSubList_iff {P : Type*} [Fintype P] [DecidableEq P]
    (ord : P ≃ Fin (Fintype.card P)) (S : Finset P) (q : P) :
    q ∈ procSubList ord S ↔ q ∈ S := by
  simp [procSubList, mem_allProcs]

/-- Undelivered packet IDs sent during round `k` to correct processes (`∉ E`). -/
@[expose] def readyIds {P V : Type*} [DecidableEq P] (Δ : ℕ) (E : Finset P) (k : ℕ)
    (sent : List (TimedPacket P (FastMsg P V))) (delivered : Finset ℕ) : List ℕ :=
  (List.range sent.length).filter fun id =>
    match sent[id]? with
    | some pkt => decide (pkt.pkt.dest ∉ E ∧ id ∉ delivered ∧ roundOf Δ pkt.sendTime = k)
    | none => false

/-- Undelivered round-`k` packet IDs from `pStar` to correct processes (`∉ E`). -/
@[expose] def readyIdsSrc {P V : Type*} [DecidableEq P] (Δ : ℕ) (E : Finset P) (pStar : P)
    (k : ℕ) (sent : List (TimedPacket P (FastMsg P V))) (delivered : Finset ℕ) : List ℕ :=
  (readyIds Δ E k sent delivered).filter fun id =>
    match sent[id]? with | some pkt => decide (pkt.pkt.src = pStar) | none => false

/-- Undelivered round-`k` packet IDs from `src ≠ pStar` to correct processes (`∉ E`). -/
@[expose] def readyIdsOther {P V : Type*} [DecidableEq P] (Δ : ℕ) (E : Finset P) (pStar : P)
    (k : ℕ) (sent : List (TimedPacket P (FastMsg P V))) (delivered : Finset ℕ) : List ℕ :=
  (readyIds Δ E k sent delivered).filter fun id =>
    match sent[id]? with | some pkt => decide (pkt.pkt.src ≠ pStar) | none => false

/-- Round-`k` delivery schedule prioritizing packets sent by `pStar` first. -/
@[expose] def readyIdsOrdered {P V : Type*} [DecidableEq P] (Δ : ℕ) (E : Finset P) (pStar : P)
    (k : ℕ) (sent : List (TimedPacket P (FastMsg P V))) (delivered : Finset ℕ) : List ℕ :=
  readyIdsSrc Δ E pStar k sent delivered ++ readyIdsOther Δ E pStar k sent delivered

theorem mem_readyIds_iff {P V : Type*} [DecidableEq P] {Δ : ℕ} {E : Finset P} {k : ℕ}
    {sent : List (TimedPacket P (FastMsg P V))} {delivered : Finset ℕ} {id : ℕ} :
    id ∈ readyIds Δ E k sent delivered ↔
      ∃ pkt, sent[id]? = some pkt ∧ pkt.pkt.dest ∉ E ∧ id ∉ delivered ∧
        roundOf Δ pkt.sendTime = k := by
  simp only [readyIds, List.mem_filter, List.mem_range]
  constructor
  · rintro ⟨hlt, hcond⟩
    cases hget : sent[id]? with
    | none => rw [hget] at hcond; cases hcond
    | some pkt =>
      rw [hget] at hcond
      obtain ⟨h1, h2, h3⟩ := of_decide_eq_true hcond
      exact ⟨pkt, rfl, h1, h2, h3⟩
  · rintro ⟨pkt, hget, h1, h2, h3⟩
    have hlt : id < sent.length := by
      by_contra hge
      rw [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at hget; cases hget
    exact ⟨hlt, by rw [hget]; exact decide_eq_true ⟨h1, h2, h3⟩⟩

theorem readyIdsOrdered_eq {P V : Type*} [DecidableEq P] (Δ : ℕ) (E : Finset P) (pStar : P)
    (k : ℕ) (sent : List (TimedPacket P (FastMsg P V))) (delivered : Finset ℕ) :
    readyIdsOrdered Δ E pStar k sent delivered =
      readyIdsSrc Δ E pStar k sent delivered ++ readyIdsOther Δ E pStar k sent delivered := rfl

theorem mem_readyIdsSrc_iff {P V : Type*} [DecidableEq P] {Δ : ℕ} {E : Finset P} {pStar : P}
    {k : ℕ} {sent : List (TimedPacket P (FastMsg P V))} {delivered : Finset ℕ} {id : ℕ} :
    id ∈ readyIdsSrc Δ E pStar k sent delivered ↔
      ∃ pkt, sent[id]? = some pkt ∧ pkt.pkt.dest ∉ E ∧ id ∉ delivered ∧
        roundOf Δ pkt.sendTime = k ∧ pkt.pkt.src = pStar := by
  simp only [readyIdsSrc, List.mem_filter, mem_readyIds_iff]
  constructor
  · rintro ⟨⟨pkt, hget, h1, h2, h3⟩, hsrc⟩
    rw [hget] at hsrc; exact ⟨pkt, hget, h1, h2, h3, of_decide_eq_true hsrc⟩
  · rintro ⟨pkt, hget, h1, h2, h3, hsrc⟩
    exact ⟨⟨pkt, hget, h1, h2, h3⟩, by rw [hget]; exact decide_eq_true hsrc⟩

theorem mem_readyIdsOrdered_iff {P V : Type*} [DecidableEq P] {Δ : ℕ} {E : Finset P} {pStar : P}
    {k : ℕ} {sent : List (TimedPacket P (FastMsg P V))} {delivered : Finset ℕ} {id : ℕ} :
    id ∈ readyIdsOrdered Δ E pStar k sent delivered ↔
      ∃ pkt, sent[id]? = some pkt ∧ pkt.pkt.dest ∉ E ∧ id ∉ delivered ∧
        roundOf Δ pkt.sendTime = k := by
  simp only [readyIdsOrdered, readyIdsSrc, readyIdsOther, List.mem_append, List.mem_filter,
    mem_readyIds_iff]
  constructor
  · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
  · rintro ⟨pkt, hget, h1, h2, h3⟩
    by_cases hs : pkt.pkt.src = pStar
    · exact Or.inl ⟨⟨pkt, hget, h1, h2, h3⟩, by rw [hget]; exact decide_eq_true hs⟩
    · exact Or.inr ⟨⟨pkt, hget, h1, h2, h3⟩, by rw [hget]; exact decide_eq_true hs⟩

theorem readyIdsOrdered_nodup {P V : Type*} [DecidableEq P] (Δ : ℕ) (E : Finset P) (pStar : P)
    (k : ℕ) (sent : List (TimedPacket P (FastMsg P V))) (delivered : Finset ℕ) :
    (readyIdsOrdered Δ E pStar k sent delivered).Nodup := by
  have hbase : (readyIds Δ E k sent delivered).Nodup := (List.nodup_range).filter _
  refine List.nodup_append.mpr ⟨hbase.filter _, hbase.filter _, fun id h1 id' h2 heq => ?_⟩
  subst heq
  simp only [readyIdsSrc, readyIdsOther, List.mem_filter] at h1 h2
  cases hget : sent[id]? with
  | none => rw [hget] at h1; cases h1.2
  | some pkt =>
    rw [hget] at h1 h2
    exact (of_decide_eq_true h2.2) (of_decide_eq_true h1.2)

/-- Helper: if `id` is delivered from `ids` starting at `s` with `s.sent[id]? = some pkt` and
`pkt.pkt.src = pStar`, and every packet in `ids` has `src = pStar` and body `.propose vStar` or
`.wakeup _`, and `q` starts with `bal = 0`, `val = none`, and a compatible `initial`, then after
`liveStepList` on `ids.map .deliver`, `(q, pStar, .twoB 0 vStar)` is sent at timestamp `t`! -/
theorem liveStepList_round1_emit_twoB {P V : Type*} [Fintype P] [DecidableEq P] [LinearOrder V]
    (isObj : Bool) (ord : P ≃ Fin (Fintype.card P)) (Δ f e t : ℕ)
    {pStar q : P} {vStar : V} {s : LiveState P V} {ids : List ℕ}
    (hbal : (s.proc q).bal = 0) (hval : (s.proc q).val = none)
    (hinit : ∀ v0, (s.proc q).initial = some v0 → if isObj then vStar = v0 else v0 ≤ vStar)
    (hall : ∀ id ∈ ids, ∃ pkt, s.sent[id]? = some pkt ∧ pkt.pkt.src = pStar ∧
      (pkt.pkt.body = .propose vStar ∨ ∃ w, pkt.pkt.body = .wakeup w))
    (hex : ∃ id ∈ ids, ∃ pkt, s.sent[id]? = some pkt ∧
      pkt.pkt.dest = q ∧ pkt.pkt.body = .propose vStar) :
    ∃ pkt ∈ (liveStepList isObj ord Δ f e t s (ids.map .deliver)).sent,
      pkt.pkt.src = q ∧ pkt.pkt.dest = pStar ∧ pkt.pkt.body = .twoB 0 vStar ∧
      pkt.sendTime = t := by
  induction ids generalizing s with
  | nil => obtain ⟨_, hm, _⟩ := hex; cases hm
  | cons id rest ih =>
    obtain ⟨pkt0, hget0, hsrc0, hbd0⟩ := hall id List.mem_cons_self
    have hpref := liveStep_sent_prefix isObj ord Δ f e t s (.deliver id)
    let s1 := liveStep isObj ord Δ f e t s (.deliver id)
    by_cases hhit : pkt0.pkt.dest = q ∧ pkt0.pkt.body = .propose vStar
    · -- Deliver of `.propose vStar` to `q` right now emits `(pStar, .twoB 0 vStar)`!
      have hvalOk : (match (s.proc q).initial with
          | none => true
          | some v0 => if isObj then decide (vStar = v0) else decide (v0 ≤ vStar)) = true := by
        cases hi : (s.proc q).initial with
        | none => rfl
        | some v0 =>
          have hv := hinit v0 hi
          cases isObj <;> simpa using hv
      have hpkt_s1 :
          (⟨⟨q, pStar, .twoB 0 vStar⟩, t⟩ : TimedPacket P (FastMsg P V)) ∈ s1.sent := by
        dsimp only [s1]; rw [liveStep_deliver_some _ _ _ _ _ _ hget0, liveApplyOut_sent]
        refine List.mem_append_right _ (mem_mkTimedPackets_iff.mpr ⟨hhit.1.symm, rfl, ?_⟩)
        rw [hhit.1, hsrc0, hhit.2, fastOnRecv_propose]; dsimp only []
        cases isObj with
        | true =>
          simp only [ite_true] at hvalOk ⊢
          have hcond : (s.proc q).bal = 0 ∧ (s.proc q).val.isNone = true ∧
              (match (s.proc q).initial with
                | none => true
                | some v0 => decide (vStar = v0)) = true :=
            ⟨hbal, by simp [hval], hvalOk⟩
          split_ifs with hc
          · exact List.mem_singleton.mpr rfl
          · exact False.elim (hc hcond)
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte] at hvalOk ⊢
          have hcond : (s.proc q).bal = 0 ∧ (s.proc q).val.isNone = true ∧
              (match (s.proc q).initial with
                | none => true
                | some v0 => decide (v0 ≤ vStar)) = true :=
            ⟨hbal, by simp [hval], hvalOk⟩
          split_ifs with hc
          · exact List.mem_singleton.mpr rfl
          · exact False.elim (hc hcond)
      exact ⟨⟨⟨q, pStar, .twoB 0 vStar⟩, t⟩,
        (liveStepList_sent_prefix isObj ord Δ f e t s1 (rest.map .deliver)).subset hpkt_s1,
        rfl, rfl, rfl, rfl⟩
    · -- Either `dest ≠ q` or `body = .wakeup w`; `q`'s `bal`, `val`, `initial` are unchanged!
      have hq_unch : (s1.proc q).bal = 0 ∧ (s1.proc q).val = none ∧
          (s1.proc q).initial = (s.proc q).initial := by
        dsimp only [s1]; rw [liveStep_deliver_some _ _ _ _ _ _ hget0, liveApplyOut_proc]
        by_cases hqd : q = pkt0.pkt.dest
        · subst hqd; simp only [ite_true]
          rcases hbd0 with hp | ⟨w, hw⟩
          · exact False.elim (hhit ⟨rfl, hp⟩)
          · rw [hw]; exact ⟨hbal, hval, rfl⟩
        · simp [hqd, hbal, hval]
      have hex_rest : ∃ id' ∈ rest, ∃ pkt, s1.sent[id']? = some pkt ∧
          pkt.pkt.dest = q ∧ pkt.pkt.body = .propose vStar := by
        obtain ⟨id', hm', pkt', hget', hdst', hbd'⟩ := hex
        rcases List.mem_cons.mp hm' with rfl | hmr
        · have heq : pkt' = pkt0 := Option.some.inj (hget'.symm.trans hget0)
          subst heq; exact False.elim (hhit ⟨hdst', hbd'⟩)
        · exact ⟨id', hmr, pkt', getElem?_of_prefix hpref hget', hdst', hbd'⟩
      have hall_rest : ∀ id' ∈ rest, ∃ pkt, s1.sent[id']? = some pkt ∧
          pkt.pkt.src = pStar ∧
          (pkt.pkt.body = .propose vStar ∨ ∃ w, pkt.pkt.body = .wakeup w) := by
        intro id' hm'
        obtain ⟨pkt', hget', a1, a2⟩ := hall id' (List.mem_cons_of_mem id hm')
        exact ⟨pkt', getElem?_of_prefix hpref hget', a1, a2⟩
      exact ih hq_unch.1 hq_unch.2.1 (fun v0 hi => hinit v0 (hq_unch.2.2 ▸ hi)) hall_rest hex_rest

/-- Delivering round-0 `.propose w` (with `w ≤ vStar` for task, `w = vStar` for object) and
`.wakeup _` packets preserves `bal = 0`, `initial = some vStar`, `val ∈ {none, some vStar}`,
and `twoBs 0 vStar _ = false` at `pStar`. -/
theorem liveStepList_round1_pstar_inv {P V : Type*} [Fintype P] [DecidableEq P] [LinearOrder V]
    (isObj : Bool) (ord : P ≃ Fin (Fintype.card P)) (Δ f e t : ℕ)
    {pStar : P} {vStar : V} {s : LiveState P V} {ids : List ℕ}
    (hinv : (s.proc pStar).bal = 0 ∧ (s.proc pStar).initial = some vStar ∧
      ((s.proc pStar).val = none ∨ (s.proc pStar).val = some vStar) ∧
      ∀ q, (s.proc pStar).twoBs 0 vStar q = false)
    (hall : ∀ id ∈ ids, ∃ pkt, s.sent[id]? = some pkt ∧
      ((∃ w, pkt.pkt.body = .propose w ∧ (if isObj then w = vStar else w ≤ vStar)) ∨
        ∃ w, pkt.pkt.body = .wakeup w)) :
    let st' := (liveStepList isObj ord Δ f e t s (ids.map .deliver)).proc pStar
    st'.bal = 0 ∧ st'.initial = some vStar ∧ (st'.val = none ∨ st'.val = some vStar) ∧
      ∀ q, st'.twoBs 0 vStar q = false := by
  induction ids generalizing s with
  | nil => exact hinv
  | cons id rest ih =>
    obtain ⟨pkt0, hget0, hbd0⟩ := hall id List.mem_cons_self
    have hpref := liveStep_sent_prefix isObj ord Δ f e t s (.deliver id)
    let s1 := liveStep isObj ord Δ f e t s (.deliver id)
    have hinv1 : (s1.proc pStar).bal = 0 ∧ (s1.proc pStar).initial = some vStar ∧
        ((s1.proc pStar).val = none ∨ (s1.proc pStar).val = some vStar) ∧
        ∀ q, (s1.proc pStar).twoBs 0 vStar q = false := by
      dsimp only [s1]; rw [liveStep_deliver_some _ _ _ _ _ _ hget0, liveApplyOut_proc]
      by_cases hpd : pStar = pkt0.pkt.dest
      · subst hpd; simp only [ite_true]
        rcases hbd0 with ⟨w, hwp, hwle⟩ | ⟨w, hww⟩
        · rw [hwp, fastOnRecv_propose]; dsimp only []
          cases isObj with
          | true =>
            simp only [ite_true] at hwle ⊢
            split_ifs
            · exact ⟨hinv.1, hinv.2.1, Or.inr (congrArg some hwle), hinv.2.2.2⟩
            · exact hinv
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte] at hwle ⊢
            split_ifs with hacc
            · refine ⟨hinv.1, hinv.2.1, Or.inr ?_, hinv.2.2.2⟩
              have hok := hacc.2.2
              rw [hinv.2.1] at hok
              exact congrArg some (le_antisymm hwle (of_decide_eq_true hok))
            · exact hinv
        · rw [hww]; exact hinv
      · simp only [hpd, ite_false]; exact hinv
    have hall1 : ∀ id' ∈ rest, ∃ pkt, s1.sent[id']? = some pkt ∧
        ((∃ w, pkt.pkt.body = .propose w ∧ (if isObj then w = vStar else w ≤ vStar)) ∨
          ∃ w, pkt.pkt.body = .wakeup w) := by
      intro id' hm'
      obtain ⟨pkt', hget', hbd'⟩ := hall id' (List.mem_cons_of_mem id hm')
      exact ⟨pkt', getElem?_of_prefix hpref hget', hbd'⟩
    exact ih hinv1 hall1

/-- Delivering round-1 `.twoB 0 _` packets at `t = 2 * Δ`: if `pStar` starts with `bal = 0`,
`initial = some vStar`, `val ∈ {none, some vStar}`, and `(insert pStar (twoBVoters _ 0 vStar))`
crosses from `< n - e` to `≥ n - e`, then `pStar` decides during the deliveries! -/
theorem liveStepList_round2_fast_decide {P V : Type*} [Fintype P] [DecidableEq P] [LinearOrder V]
    (isObj : Bool) (ord : P ≃ Fin (Fintype.card P)) (Δ f e t : ℕ)
    {pStar : P} {vStar : V} {s : LiveState P V} {ids : List ℕ}
    (hinv : (s.proc pStar).bal = 0 ∧ (s.proc pStar).initial = some vStar ∧
      ((s.proc pStar).val = none ∨ (s.proc pStar).val = some vStar))
    (hall : ∀ id ∈ ids, ∃ pkt, s.sent[id]? = some pkt ∧ ∃ w, pkt.pkt.body = .twoB 0 w)
    (hlt : (insert pStar (twoBVoters (s.proc pStar) 0 vStar)).card < Fintype.card P - e)
    (hge : Fintype.card P - e ≤
      (insert pStar
        (twoBVoters ((liveStepList isObj ord Δ f e t s (ids.map .deliver)).proc pStar)
          0 vStar)).card) :
    ((liveStepList isObj ord Δ f e t s (ids.map .deliver)).proc pStar).decided.isSome = true := by
  induction ids generalizing s with
  | nil => exact False.elim (Nat.not_lt.mpr hge hlt)
  | cons id rest ih =>
    obtain ⟨pkt0, hget0, w0, hbd0⟩ := hall id List.mem_cons_self
    have hpref := liveStep_sent_prefix isObj ord Δ f e t s (.deliver id)
    let s1 := liveStep isObj ord Δ f e t s (.deliver id)
    cases hd0 : (s.proc pStar).decided with
    | some wd =>
      have hw1 := (liveStepList_local_mono isObj ord Δ f e t s (id :: rest |>.map .deliver)
        pStar).2.2.1 wd hd0
      rw [hw1]; rfl
    | none =>
      by_cases hlt1 : (insert pStar (twoBVoters (s1.proc pStar) 0 vStar)).card < Fintype.card P - e
      · -- Crossing happens in `rest` (or `pStar` already decided at `s1`).
        cases hd1 : (s1.proc pStar).decided with
        | some wd =>
          have hw2 := (liveStepList_local_mono isObj ord Δ f e t s1 (rest.map .deliver)
            pStar).2.2.1 wd hd1
          change ((liveStepList isObj ord Δ f e t s1 (rest.map .deliver)).proc
            pStar).decided.isSome = true
          rw [hw2]; rfl
        | none =>
          have hinv1 : (s1.proc pStar).bal = 0 ∧ (s1.proc pStar).initial = some vStar ∧
              ((s1.proc pStar).val = none ∨ (s1.proc pStar).val = some vStar) := by
            dsimp only [s1] at hd1 ⊢
            rw [liveStep_deliver_some _ _ _ _ _ _ hget0, liveApplyOut_proc] at hd1 ⊢
            by_cases hpd : pStar = pkt0.pkt.dest
            · subst hpd; simp only [ite_true, hbd0] at hd1 ⊢
              rw [fastOnRecv_twoB] at hd1 ⊢; dsimp only [] at hd1 ⊢
              split_ifs at hd1 ⊢; exact hinv
            · simp only [hpd, ite_false]; exact hinv
          have hall1 : ∀ id' ∈ rest, ∃ pkt, s1.sent[id']? = some pkt ∧
              ∃ w, pkt.pkt.body = .twoB 0 w := by
            intro id' hm'
            obtain ⟨pkt', hget', hbd'⟩ := hall id' (List.mem_cons_of_mem id hm')
            exact ⟨pkt', getElem?_of_prefix hpref hget', hbd'⟩
          exact ih hinv1 hall1 hlt1 hge
      · -- Crossing occurs right at `id`!
        have hge1 :
            Fintype.card P - e ≤ (insert pStar (twoBVoters (s1.proc pStar) 0 vStar)).card :=
          Nat.le_of_not_lt hlt1
        have hdec1 : ∃ wd, (s1.proc pStar).decided = some wd := by
          dsimp only [s1] at hge1 ⊢
          rw [liveStep_deliver_some _ _ _ _ _ _ hget0, liveApplyOut_proc] at hge1 ⊢
          by_cases hpd : pStar = pkt0.pkt.dest
          · subst hpd; simp only [ite_true, hbd0] at hge1 ⊢
            by_cases hwv : w0 = vStar
            · subst hwv
              let twoBs' : ℕ → V → P → Bool := fun b' v' r =>
                if b' = 0 ∧ v' = w0 ∧ r = pkt0.pkt.src then true
                else (s.proc pkt0.pkt.dest).twoBs b' v' r
              let st1 : FastLocalState P V := { (s.proc pkt0.pkt.dest) with twoBs := twoBs' }
              have hsame : (fastOnRecv isObj ord f e pkt0.pkt.dest t pkt0.pkt.src (.twoB 0 w0)
                  (s.proc pkt0.pkt.dest)).nextState.twoBs = twoBs' := by
                rw [fastOnRecv_twoB]; dsimp only [twoBs']; split_ifs <;> rfl
              have hv_ge : Fintype.card P - e ≤
                  (insert pkt0.pkt.dest (twoBVoters st1 0 w0)).card := by
                have hveq : twoBVoters (fastOnRecv isObj ord f e pkt0.pkt.dest t pkt0.pkt.src
                    (.twoB 0 w0) (s.proc pkt0.pkt.dest)).nextState 0 w0 = twoBVoters st1 0 w0 := by
                  ext r; simp [hsame, st1]
                rw [hveq] at hge1; exact hge1
              refine ⟨w0, ?_⟩
              rw [fastOnRecv_twoB]; dsimp only []
              have hcond : (s.proc pkt0.pkt.dest).decided.isNone = true ∧
                  ((0 = 0 ∧ (s.proc pkt0.pkt.dest).bal = 0 ∧
                    (s.proc pkt0.pkt.dest).initial = some w0 ∧
                    Fintype.card P - e ≤ (insert pkt0.pkt.dest (twoBVoters st1 0 w0)).card ∧
                    ((s.proc pkt0.pkt.dest).val = none ∨
                      (s.proc pkt0.pkt.dest).val = some w0)) ∨
                   (0 < 0 ∧ Fintype.card P - f ≤ (twoBVoters st1 0 w0).card)) :=
                ⟨by simp [hd0], Or.inl ⟨rfl, hinv.1, hinv.2.1, hv_ge, hinv.2.2⟩⟩
              dsimp only [st1, twoBs'] at hcond
              split_ifs; rfl
            · have hveq : twoBVoters (fastOnRecv isObj ord f e pkt0.pkt.dest t pkt0.pkt.src
                  (.twoB 0 w0) (s.proc pkt0.pkt.dest)).nextState 0 vStar =
                  twoBVoters (s.proc pkt0.pkt.dest) 0 vStar := by
                ext r; simp only [mem_twoBVoters_iff]
                have hsame : (fastOnRecv isObj ord f e pkt0.pkt.dest t pkt0.pkt.src (.twoB 0 w0)
                    (s.proc pkt0.pkt.dest)).nextState.twoBs 0 vStar r =
                    (s.proc pkt0.pkt.dest).twoBs 0 vStar r := by
                  rw [fastOnRecv_twoB]; dsimp only []
                  split_ifs <;> dsimp only [] <;> simp [Ne.symm hwv]
                rw [hsame]
              rw [hveq] at hge1; exact False.elim (Nat.not_lt.mpr hge1 hlt)
          · simp only [hpd, ite_false] at hge1; exact False.elim (Nat.not_lt.mpr hge1 hlt)
        obtain ⟨wd, hwd⟩ := hdec1
        have hw2 := (liveStepList_local_mono isObj ord Δ f e t s1 (rest.map .deliver)
          pStar).2.2.1 wd hwd
        change ((liveStepList isObj ord Δ f e t s1 (rest.map .deliver)).proc
          pStar).decided.isSome = true
        rw [hw2]; rfl

/-! ### Part 2: Synchronous `E`-Faulty Task Run & Task Upper Bound (Theorem 1 "if") -/

/-- Events scheduled at timestamp `t` from task state `s` in our synchronous `E`-faulty run. -/
@[expose] def syncTaskEventsAt {P V : Type*} [Fintype P] [DecidableEq P]
    (ord : P ≃ Fin (Fintype.card P)) (Δ : ℕ) (E : Finset P) (pStar : P) (t : ℕ)
    (s : TaskState P (FastLocalState P V) (FastMsg P V) V) : List (TaskAction P) :=
  if t = 0 then
    (faultyList ord E).map .crash ++ (correctList ord E).map .tick
  else if t % Δ = 0 then
    (readyIdsOrdered Δ E pStar (t / Δ - 1) s.sent s.delivered).map .deliver ++
      (correctList ord E).map .tick
  else
    (correctList ord E).map .tick

/-- Recursive state sequence of the synchronous `E`-faulty task run. -/
@[expose] def syncTaskState {P V : Type*} [Fintype P] [DecidableEq P] [LinearOrder V]
    (ord : P ≃ Fin (Fintype.card P)) (Δ f e : ℕ) (E : Finset P) (I : P → V) (pStar : P) :
    ℕ → TaskState P (FastLocalState P V) (FastMsg P V) V
  | 0 => (fastTaskProtocol ord Δ f e).initState I
  | t + 1 =>
    let s := syncTaskState ord Δ f e E I pStar t
    (fastTaskProtocol ord Δ f e).stepList t s (syncTaskEventsAt ord Δ E pStar t s)

/-- Explicit `E`-faulty synchronous `TaskRun` of `fastTaskProtocol` prioritizing `pStar`. -/
@[expose] def syncTaskRun {P V : Type*} [Fintype P] [DecidableEq P] [LinearOrder V]
    (ord : P ≃ Fin (Fintype.card P)) (Δ f e : ℕ) (E : Finset P) (I : P → V) (pStar : P) :
    TaskRun P V where
  inp := I
  events t := syncTaskEventsAt ord Δ E pStar t (syncTaskState ord Δ f e E I pStar t)

theorem syncTaskRun_stateBefore {P V : Type*} [Fintype P] [DecidableEq P] [LinearOrder V]
    (ord : P ≃ Fin (Fintype.card P)) (Δ f e : ℕ) (E : Finset P) (I : P → V) (pStar : P)
    (t : ℕ) :
    (syncTaskRun ord Δ f e E I pStar).stateBefore (fastTaskProtocol ord Δ f e) t =
      syncTaskState ord Δ f e E I pStar t := by
  induction t with
  | zero => rfl
  | succ k ih =>
    change (fastTaskProtocol ord Δ f e).stepList k
        ((syncTaskRun ord Δ f e E I pStar).stateBefore (fastTaskProtocol ord Δ f e) k)
        (syncTaskEventsAt ord Δ E pStar k (syncTaskState ord Δ f e E I pStar k)) =
      (fastTaskProtocol ord Δ f e).stepList k
        (syncTaskState ord Δ f e E I pStar k)
        (syncTaskEventsAt ord Δ E pStar k (syncTaskState ord Δ f e E I pStar k))
    rw [ih]

theorem task_stepList_crash_list {P V S M : Type*} [DecidableEq P]
    (π : TaskProtocol P V S M) (t : ℕ) (s : TaskState P S M V) (ps : List P)
    (hnd : ps.Nodup) (hdisj : ∀ q ∈ ps, q ∉ s.crashed) :
    π.ListEnabled t s (ps.map .crash) ∧
      (π.stepList t s (ps.map .crash)).crashed = s.crashed ∪ ps.toFinset ∧
      (π.stepList t s (ps.map .crash)).proc = s.proc ∧
      (π.stepList t s (ps.map .crash)).sent = s.sent ∧
      (π.stepList t s (ps.map .crash)).delivered = s.delivered ∧
      (π.stepList t s (ps.map .crash)).decisions = s.decisions := by
  induction ps generalizing s with
  | nil => exact ⟨trivial, by simp [TaskProtocol.stepList_nil], rfl, rfl, rfl, rfl⟩
  | cons p rest ih =>
    obtain ⟨hnot_in, hnd_rest⟩ := List.nodup_cons.mp hnd
    have hdisj_rest : ∀ q ∈ rest, q ∉ insert p s.crashed := by
      intro q hq hm
      rcases Finset.mem_insert.mp hm with rfl | hcr
      · exact hnot_in hq
      · exact hdisj q (List.mem_cons_of_mem p hq) hcr
    obtain ⟨hen, hcr, hp, hs, hd, hdec⟩ := ih { s with crashed := insert p s.crashed } hnd_rest
      hdisj_rest
    refine ⟨⟨hdisj p List.mem_cons_self, hen⟩, ?_, hp, hs, hd, hdec⟩
    rw [List.map_cons, TaskProtocol.stepList_cons]
    change (π.stepList t { s with crashed := insert p s.crashed } (rest.map .crash)).crashed = _
    rw [hcr]; ext q; simp

theorem task_stepList_tick_list {P V S M : Type*} [DecidableEq P]
    (π : TaskProtocol P V S M) (t : ℕ) (s : TaskState P S M V) (ps : List P)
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

theorem task_stepList_deliver_list {P V S M : Type*} [DecidableEq P]
    (π : TaskProtocol P V S M) (t : ℕ) (s : TaskState P S M V) (ids : List ℕ)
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
      dsimp only [s1]; rw [TaskProtocol.stepAction_deliver_some π hget0]; rfl
    have hdel1 : s1.delivered = insert id s.delivered := by
      dsimp only [s1]; rw [TaskProtocol.stepAction_deliver_some π hget0]; rfl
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

theorem task_stepList_new_sendTime {P V S M : Type*} [DecidableEq P]
    (π : TaskProtocol P V S M) (t : ℕ) (s : TaskState P S M V) (acts : List (TaskAction P))
    (pkt : TimedPacket P M) (hm : pkt ∈ (π.stepList t s acts).sent) (hnot : pkt ∉ s.sent) :
    pkt.sendTime = t := by
  induction acts generalizing s with
  | nil => exact False.elim (hnot hm)
  | cons a rest ih =>
    let s1 := π.stepAction t s a
    by_cases hm1 : pkt ∈ s1.sent
    · cases a with
      | crash _ => exact False.elim (hnot hm1)
      | tick _ =>
        rcases List.mem_append.mp hm1 with ho | hn
        · exact False.elim (hnot ho)
        · exact (mem_mkTimedPackets_iff.mp hn).2.1
      | deliver id =>
        dsimp only [s1] at hm1
        cases hget : s.sent[id]? with
        | none =>
          rw [TaskProtocol.stepAction_deliver_none π hget] at hm1
          exact False.elim (hnot hm1)
        | some _ =>
          rw [TaskProtocol.stepAction_deliver_some π hget, TaskState.applyOut_sent] at hm1
          rcases List.mem_append.mp hm1 with ho | hn
          · exact False.elim (hnot ho)
          · exact (mem_mkTimedPackets_iff.mp hn).2.1
    · exact ih s1 hm hm1

theorem syncTaskRun_isEFaultySync {P V : Type*} [Fintype P] [DecidableEq P] [LinearOrder V]
    {ord : P ≃ Fin (Fintype.card P)} {Δ f e : ℕ} (hΔ : 0 < Δ)
    (E : Finset P) (I : P → V) (pStar : P) :
    (syncTaskRun ord Δ f e E I pStar).IsEFaultySync (fastTaskProtocol ord Δ f e) Δ E := by
  let π := fastTaskProtocol (V := V) ord Δ f e
  let r := syncTaskRun ord Δ f e E I pStar
  -- First prove `crashed = E` after every timestamp `t`, and `enabled` at every timestamp `t`.
  have hcr_en : ∀ t,
      π.ListEnabled t (syncTaskState ord Δ f e E I pStar t)
        (syncTaskEventsAt ord Δ E pStar t (syncTaskState ord Δ f e E I pStar t)) ∧
      (syncTaskState ord Δ f e E I pStar (t + 1)).crashed = E := by
    intro t
    induction t with
    | zero =>
      dsimp only [syncTaskState, syncTaskEventsAt]
      simp only [ite_true]
      obtain ⟨hen_c, hcr_c, _, _, _, _⟩ := task_stepList_crash_list π 0 (π.initState I)
        (faultyList ord E) (faultyList_nodup ord E) (fun _ _ => Finset.notMem_empty _)
      have hcr_eq :
          (π.stepList 0 (π.initState I) ((faultyList ord E).map .crash)).crashed = E := by
        rw [hcr_c]; ext q; simp [mem_faultyList_iff]
      obtain ⟨hen_t, hcr_t⟩ := task_stepList_tick_list π 0
        (π.stepList 0 (π.initState I) ((faultyList ord E).map .crash)) (correctList ord E)
        (fun q hq => by rw [hcr_eq]; exact (mem_correctList_iff ord E q).mp hq)
      exact ⟨(π.listEnabled_append).mpr ⟨hen_c, hen_t⟩,
        by rw [TaskProtocol.stepList_append]; exact hcr_t.trans hcr_eq⟩
    | succ k ih =>
      have hcr_k : (syncTaskState ord Δ f e E I pStar (k + 1)).crashed = E := ih.2
      dsimp only [syncTaskState, syncTaskEventsAt]
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
      by_cases hmod : (k + 1) % Δ = 0
      · simp only [hmod, ↓reduceIte]
        obtain ⟨hen_d, hcr_d, _⟩ := task_stepList_deliver_list π (k + 1)
          (syncTaskState ord Δ f e E I pStar (k + 1))
          (readyIdsOrdered Δ E pStar ((k + 1) / Δ - 1) _ _)
          (readyIdsOrdered_nodup Δ E pStar ((k + 1) / Δ - 1) _ _)
          (fun id hid => by
            obtain ⟨pkt, hget, hne, hnd, _⟩ := mem_readyIdsOrdered_iff.mp hid
            exact ⟨pkt, hget, hnd, by rw [hcr_k]; exact hne⟩)
        obtain ⟨hen_t, hcr_t⟩ := task_stepList_tick_list π (k + 1) _ (correctList ord E)
          (fun q hq => by rw [hcr_d, hcr_k]; exact (mem_correctList_iff ord E q).mp hq)
        exact ⟨(π.listEnabled_append).mpr ⟨hen_d, hen_t⟩,
          by rw [TaskProtocol.stepList_append]; exact hcr_t.trans (hcr_d.trans hcr_k)⟩
      · simp only [hmod, ↓reduceIte]
        obtain ⟨hen_t, hcr_t⟩ := task_stepList_tick_list π (k + 1) _ (correctList ord E)
          (fun q hq => by rw [hcr_k]; exact (mem_correctList_iff ord E q).mp hq)
        exact ⟨hen_t, hcr_t.trans hcr_k⟩
  have hcrashed_eq : ∀ t, (r.stateAfter π t).crashed = E := by
    intro t; rw [TaskRun.stateAfter_eq, ← TaskRun.stateBefore_succ, syncTaskRun_stateBefore]
    exact (hcr_en t).2
  have hcorr_eq : ∀ p, p ∈ r.Correct π ↔ p ∉ E := by
    intro p; rw [TaskRun.mem_correct_iff]; simp [hcrashed_eq]
  have hget_lt : ∀ t (id : ℕ) (pkt : TimedPacket P (FastMsg P V)),
      (syncTaskState ord Δ f e E I pStar (t + 1)).sent[id]? = some pkt →
      pkt.sendTime < t → (syncTaskState ord Δ f e E I pStar t).sent[id]? = some pkt := by
    intro t id pkt hget hlt
    dsimp only [syncTaskState] at hget
    have hpref := π.stepList_sent_prefix t (syncTaskState ord Δ f e E I pStar t)
      (syncTaskEventsAt ord Δ E pStar t (syncTaskState ord Δ f e E I pStar t))
    obtain ⟨rest, hrest⟩ := hpref
    by_cases hid : id < (syncTaskState ord Δ f e E I pStar t).sent.length
    · rw [← hrest, List.getElem?_append_left hid] at hget; exact hget
    · have hne_lt : ¬ (pkt.sendTime < t) := by
        have hlen := Nat.le_of_not_lt hid
        rw [← hrest, List.getElem?_append_right hlen] at hget
        have hmem_rest : pkt ∈ rest := List.mem_of_getElem? hget
        have hst_rest : ∀ (s : TaskState P (FastLocalState P V) (FastMsg P V) V)
            (acts : List (TaskAction P)) (suffix : List (TimedPacket P (FastMsg P V))),
            (π.stepList t s acts).sent = s.sent ++ suffix →
            ∀ p0 ∈ suffix, p0.sendTime = t := by
          intro s acts
          induction acts generalizing s with
          | nil =>
            intro suf hsuf p0 hp0
            rw [TaskProtocol.stepList_nil] at hsuf
            have hnil : suf = [] := by simpa using hsuf.symm
            subst hnil; cases hp0
          | cons a as iha =>
            intro suf hsuf p0 hp0
            obtain ⟨suf1, hsuf1⟩ := π.stepAction_sent_prefix t s a
            obtain ⟨suf2, hsuf2⟩ := π.stepList_sent_prefix t (π.stepAction t s a) as
            have heq : suf = suf1 ++ suf2 := by
              have h1 : s.sent ++ suf = s.sent ++ (suf1 ++ suf2) := by
                rw [← List.append_assoc, hsuf1, hsuf2, ← hsuf]; rfl
              exact List.append_cancel_left h1
            rw [heq, List.mem_append] at hp0
            rcases hp0 with h1 | h2
            · cases a with
              | crash _ =>
                rw [TaskProtocol.stepAction_crash] at hsuf1
                have : suf1 = [] := by simpa using hsuf1
                subst this; cases h1
              | tick _ =>
                rw [TaskProtocol.stepAction_tick, TaskState.applyOut_sent] at hsuf1
                have : suf1 = mkTimedPackets _ t _ := List.append_cancel_left hsuf1
                rw [this] at h1; exact (mem_mkTimedPackets_iff.mp h1).2.1
              | deliver id0 =>
                cases hget0 : s.sent[id0]? with
                | none =>
                  rw [TaskProtocol.stepAction_deliver_none π hget0] at hsuf1
                  have : suf1 = [] := by simpa using hsuf1
                  subst this; cases h1
                | some _ =>
                  rw [TaskProtocol.stepAction_deliver_some π hget0,
                    TaskState.applyOut_sent] at hsuf1
                  have : suf1 = mkTimedPackets _ t _ := List.append_cancel_left hsuf1
                  rw [this] at h1; exact (mem_mkTimedPackets_iff.mp h1).2.1
            · exact iha (π.stepAction t s a) suf2 hsuf2.symm p0 h2
        exact Nat.not_lt.mpr (le_of_eq (hst_rest _ _ rest hrest.symm pkt hmem_rest).symm)
      exact False.elim (hne_lt hlt)
  have hpull_sent : ∀ m₁ m₂ (id : ℕ) (pkt : TimedPacket P (FastMsg P V)),
      pkt.sendTime < m₁ → m₁ ≤ m₂ →
      (syncTaskState ord Δ f e E I pStar m₂).sent[id]? = some pkt →
      (syncTaskState ord Δ f e E I pStar m₁).sent[id]? = some pkt := by
    intro m₁ m₂ id pkt hlt hle
    induction m₂ with
    | zero => omega
    | succ m' ihm =>
      intro hgm
      by_cases heq : m' + 1 = m₁
      · exact heq ▸ hgm
      · exact ihm (by omega) (hget_lt m' id pkt hgm (by omega))
  have hdel_mono : ∀ a b, a ≤ b →
      (syncTaskState ord Δ f e E I pStar a).delivered ⊆
      (syncTaskState ord Δ f e E I pStar b).delivered := by
    intro a b hab; induction hab with
    | refl => exact Finset.Subset.refl _
    | step _ ihs => exact ihs.trans (π.stepList_delivered_subset _ _ _)
  have hdel_all : ∀ k id pkt,
      (syncTaskState ord Δ f e E I pStar ((k + 1) * Δ + 1)).sent[id]? = some pkt →
      pkt.pkt.dest ∉ E → roundOf Δ pkt.sendTime ≤ k →
      id ∈ (syncTaskState ord Δ f e E I pStar ((k + 1) * Δ + 1)).delivered := by
    intro k
    induction k with
    | zero =>
      intro id pkt hget hne hle
      have hr0 : roundOf Δ pkt.sendTime = 0 := Nat.le_zero.mp hle
      have hlt_d : pkt.sendTime < 1 * Δ := by
        rw [roundOf_eq_div] at hr0
        have hdm := Nat.div_add_mod pkt.sendTime Δ
        rw [hr0, Nat.mul_zero, Nat.zero_add] at hdm
        have := Nat.mod_lt pkt.sendTime hΔ
        omega
      have hget_pre := hget_lt (1 * Δ) id pkt hget hlt_d
      by_cases halr : id ∈ (syncTaskState ord Δ f e E I pStar (1 * Δ)).delivered
      · exact π.stepList_delivered_subset (1 * Δ) _ _ halr
      · have hne0 : (1 * Δ) ≠ 0 := by omega
        have hmod : (1 * Δ) % Δ = 0 := Nat.mul_mod_left 1 Δ
        have hdiv : (1 * Δ) / Δ - 1 = 0 := by rw [Nat.mul_div_cancel 1 hΔ]
        have hmem_ids : id ∈ readyIdsOrdered Δ E pStar ((1 * Δ) / Δ - 1)
            (syncTaskState ord Δ f e E I pStar (1 * Δ)).sent
            (syncTaskState ord Δ f e E I pStar (1 * Δ)).delivered :=
          mem_readyIdsOrdered_iff.mpr ⟨pkt, hget_pre, hne, halr, hdiv.symm ▸ hr0⟩
        dsimp only [syncTaskState, syncTaskEventsAt]
        simp only [hne0, ↓reduceIte, hmod]
        rw [TaskProtocol.stepList_append]
        apply π.stepList_delivered_subset (1 * Δ) _ _
        have hcr_d : (syncTaskState ord Δ f e E I pStar (1 * Δ)).crashed = E := by
          have : 1 * Δ = (1 * Δ - 1) + 1 := by omega
          rw [this]; exact (hcr_en (1 * Δ - 1)).2
        exact (task_stepList_deliver_list π (1 * Δ) _ _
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
      · -- Already delivered by `(k + 1) * Δ + 1`!
        have hlt_prev : pkt.sendTime < (k + 1) * Δ + 1 := by
          rw [roundOf_eq_div] at hlt_k
          have := Nat.div_add_mod pkt.sendTime Δ
          have := Nat.mod_lt pkt.sendTime hΔ
          have : Δ * (pkt.sendTime / Δ) ≤ Δ * k := Nat.mul_le_mul_left Δ hlt_k
          have : Δ * k + Δ = (k + 1) * Δ := by
            rw [Nat.mul_comm Δ k, Nat.add_mul, Nat.one_mul]
          omega
        have hget_prev := hpull_sent ((k + 1) * Δ + 1) ((k + 2) * Δ) id pkt hlt_prev
          (by have : (k + 2) * Δ = (k + 1) * Δ + Δ := Nat.succ_mul (k + 1) Δ; omega) hget_pre
        exact hdel_mono _ _ (by
          have : (k + 1 + 1) * Δ = (k + 1) * Δ + Δ := Nat.succ_mul (k + 1) Δ; omega)
          (ih id pkt hget_prev hne hlt_k)
      · have hr_eq : roundOf Δ pkt.sendTime = k + 1 := by omega
        by_cases halr : id ∈ (syncTaskState ord Δ f e E I pStar ((k + 2) * Δ)).delivered
        · exact π.stepList_delivered_subset ((k + 2) * Δ) _ _ halr
        · have hne0 : (k + 2) * Δ ≠ 0 := by
            have : 0 < (k + 2) * Δ := Nat.mul_pos (by omega) hΔ; omega
          have hmod : ((k + 2) * Δ) % Δ = 0 := Nat.mul_mod_left (k + 2) Δ
          have hdiv : ((k + 2) * Δ) / Δ - 1 = k + 1 := by
            rw [Nat.mul_div_cancel (k + 2) hΔ]; omega
          have hmem_ids : id ∈ readyIdsOrdered Δ E pStar (((k + 2) * Δ) / Δ - 1)
              (syncTaskState ord Δ f e E I pStar ((k + 2) * Δ)).sent
              (syncTaskState ord Δ f e E I pStar ((k + 2) * Δ)).delivered :=
            mem_readyIdsOrdered_iff.mpr ⟨pkt, hget_pre, hne, halr, hdiv.symm ▸ hr_eq⟩
          dsimp only [syncTaskState, syncTaskEventsAt]
          simp only [hne0, ↓reduceIte, hmod]
          rw [TaskProtocol.stepList_append]
          apply π.stepList_delivered_subset ((k + 2) * Δ) _ _
          have hcr_d : (syncTaskState ord Δ f e E I pStar ((k + 2) * Δ)).crashed = E := by
            have : (k + 2) * Δ = ((k + 2) * Δ - 1) + 1 := by omega
            rw [this]; exact (hcr_en ((k + 2) * Δ - 1)).2
          exact (task_stepList_deliver_list π ((k + 2) * Δ) _ _
            (readyIdsOrdered_nodup Δ E pStar _ _ _)
            (fun id' hid' => by
              obtain ⟨pkt', hg', hne', hnd', _⟩ := mem_readyIdsOrdered_iff.mp hid'
              exact ⟨pkt', hg', hnd', by rw [hcr_d]; exact hne'⟩)).2.2 id hmem_ids
  refine {
    valid := {
      enabled := fun t => by
        rw [syncTaskRun_stateBefore]; exact (hcr_en t).1
      tick_nodup := fun t p => by
        dsimp only [r, syncTaskRun, syncTaskEventsAt]
        have htick_cnt : ((correctList ord E).map TaskAction.tick).count (.tick p) ≤ 1 := by
          have hnd : ((correctList ord E).map TaskAction.tick).Nodup :=
            (correctList_nodup ord E).map (fun _ _ h => by injection h)
          exact List.nodup_iff_count_le_one.mp hnd (.tick p)
        split_ifs
        · rw [List.count_append]
          have h0 : ((faultyList ord E).map TaskAction.crash).count (.tick p) = 0 :=
            List.count_eq_zero.mpr (by
              intro hm; obtain ⟨_, _, hc⟩ := List.mem_map.mp hm; cases hc)
          omega
        · rw [List.count_append]
          have h0 : ∀ l : List ℕ, (l.map TaskAction.deliver).count (.tick p) = 0 := fun l =>
            List.count_eq_zero.mpr (by
              intro hm; obtain ⟨_, _, hc⟩ := List.mem_map.mp hm; cases hc)
          rw [h0]; omega
        · exact htick_cnt
      tick_live := fun t p hp => by
        have hne : p ∉ E := (hcorr_eq p).mp hp
        have hmem : TaskAction.tick p ∈ (correctList ord E).map TaskAction.tick :=
          List.mem_map.mpr ⟨p, (mem_correctList_iff ord E p).mpr hne, rfl⟩
        dsimp only [r, syncTaskRun, syncTaskEventsAt]
        split_ifs
        · exact List.mem_append_right _ hmem
        · exact List.mem_append_right _ hmem
        · exact hmem
      fault_bound := ⟨E, le_rfl, fun p hp => by
        obtain ⟨t, ht⟩ := (TaskRun.mem_faulty_iff π r p).mp hp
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
        rw [TaskRun.stateAfter_eq, ← TaskRun.stateBefore_succ, syncTaskRun_stateBefore] at hget ⊢
        have hlt_k : pkt.sendTime < (k + 1) * Δ + 1 := by
          dsimp only [k]; rw [roundOf_eq_div]
          have := Nat.div_add_mod pkt.sendTime Δ
          have := Nat.mod_lt pkt.sendTime hΔ
          have : (pkt.sendTime / Δ + 1) * Δ = Δ * (pkt.sendTime / Δ) + Δ := by
            rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm]
          omega
        have hdel_k := hdel_all k id pkt
          (hpull_sent ((k + 1) * Δ + 1) (t + 1) id pkt hlt_k (by omega) hget) hne le_rfl
        exact hdel_mono _ _ (by omega) hdel_k⟩ }
    crashed_eq := hcrashed_eq
    no_step_faulty := fun p hp t hm => by
      dsimp only [r, syncTaskRun, syncTaskEventsAt] at hm
      split_ifs at hm
      · rcases List.mem_append.mp hm with h1 | h2
        · obtain ⟨_, _, hc⟩ := List.mem_map.mp h1; cases hc
        · obtain ⟨q, hq, heq⟩ := List.mem_map.mp h2
          injection heq with hqp; subst hqp
          exact ((mem_correctList_iff ord E q).mp hq) hp
      · rcases List.mem_append.mp hm with h1 | h2
        · obtain ⟨_, _, hc⟩ := List.mem_map.mp h1; cases hc
        · obtain ⟨q, hq, heq⟩ := List.mem_map.mp h2
          injection heq with hqp; subst hqp
          exact ((mem_correctList_iff ord E q).mp hq) hp
      · obtain ⟨q, hq, heq⟩ := List.mem_map.mp hm
        injection heq with hqp; subst hqp
        exact ((mem_correctList_iff ord E q).mp hq) hp
    deliver_exact_round := fun t id hm => by
      dsimp only [r, syncTaskRun, syncTaskEventsAt] at hm
      split_ifs at hm with h0 hmod
      · rcases List.mem_append.mp hm with h1 | h2
        · obtain ⟨_, _, hc⟩ := List.mem_map.mp h1; cases hc
        · obtain ⟨_, _, hc⟩ := List.mem_map.mp h2; cases hc
      · rcases List.mem_append.mp hm with h1 | h2
        · obtain ⟨id', hid', heq⟩ := List.mem_map.mp h1
          injection heq with hid_eq; subst hid_eq
          obtain ⟨pkt, hget, _, _, hr⟩ := mem_readyIdsOrdered_iff.mp hid'
          rw [syncTaskRun_stateBefore]
          refine ⟨pkt, hget, ?_⟩
          have hdiv_pos : 0 < t / Δ := Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero h0)
            (Nat.dvd_of_mod_eq_zero hmod)) hΔ
          have hmul : (t / Δ) * Δ = t := Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero hmod)
          rw [hr]; have : t / Δ - 1 + 1 = t / Δ := by omega
          rw [this, hmul]
        · obtain ⟨_, _, hc⟩ := List.mem_map.mp h2; cases hc
      · obtain ⟨_, _, hc⟩ := List.mem_map.mp hm; cases hc
    deliver_all_prev_round := fun k id pkt hget hne hle => by
      rw [TaskRun.stateAfter_eq, ← TaskRun.stateBefore_succ, syncTaskRun_stateBefore] at hget ⊢
      exact hdel_all k id pkt hget hne hle
    deliver_before_tick := fun t => by
      dsimp only [r, syncTaskRun, syncTaskEventsAt]
      split_ifs
      · exact ⟨_, _,
          (fun a ha => by obtain ⟨p, _, rfl⟩ := List.mem_map.mp ha; exact Or.inr ⟨p, rfl⟩),
          (fun a ha => by obtain ⟨p, _, rfl⟩ := List.mem_map.mp ha; exact ⟨p, rfl⟩), rfl⟩
      · exact ⟨_, _,
          (fun a ha => by
            obtain ⟨id, _, rfl⟩ := List.mem_map.mp ha; exact Or.inl ⟨id, rfl⟩),
          (fun a ha => by
            obtain ⟨p, _, rfl⟩ := List.mem_map.mp ha; exact ⟨p, rfl⟩), rfl⟩
      · exact ⟨[], _, (fun _ h => by cases h),
          (fun a ha => by
            obtain ⟨p, _, rfl⟩ := List.mem_map.mp ha; exact ⟨p, rfl⟩), rfl⟩ }

/-- Applying a no-op `StepOut` to `s` leaves `LiveState` unchanged. -/
theorem liveApplyOut_noop {P V : Type*} [DecidableEq P] (s : LiveState P V) (p : P) (t : ℕ) :
    liveApplyOut s p t { nextState := s.proc p, outgoing := [], decideVal := none } = s := by
  let out : StepOut P (FastLocalState P V) (FastMsg P V) V :=
    { nextState := s.proc p, outgoing := [], decideVal := none }
  have hp : (liveApplyOut s p t out).proc = s.proc := by
    funext q; rw [liveApplyOut_proc]; by_cases hqp : q = p <;> simp [hqp, out]
  have hs : (liveApplyOut s p t out).sent = s.sent := by
    rw [liveApplyOut_sent, mkTimedPackets_nil, List.append_nil]
  have hd := liveApplyOut_delivered s p t out; have hc := liveApplyOut_crashed s p t out
  cases hl : liveApplyOut s p t out
  rw [hl] at hp hs hd hc; cases s; simp only [LiveState.mk.injEq]; exact ⟨hp, hs, hd, hc⟩

/-- In `syncTaskRun` with `pStar ∉ E` maximizing `I` on `Π \ E`, process `pStar` decides
by `2Δ`. -/
theorem syncTaskRun_isTwoStepFor {P V : Type*} [Fintype P] [DecidableEq P] [LinearOrder V]
    {ord : P ≃ Fin (Fintype.card P)} {Δ f e : ℕ} (hΔ : 0 < Δ)
    {E : Finset P} (hEc : E.card = e) {I : P → V} {pStar : P} (hpStar : pStar ∉ E)
    (hmax : ∀ q, q ∉ E → I q ≤ I pStar) :
    (syncTaskRun ord Δ f e E I pStar).IsTwoStepFor (fastTaskProtocol ord Δ f e) Δ pStar := by
  let π := fastTaskProtocol (V := V) ord Δ f e
  let r := syncTaskRun ord Δ f e E I pStar
  let L := liveRunOfTask ord Δ f e r
  have hsync := syncTaskRun_isEFaultySync (ord := ord) (f := f) (e := e) hΔ E I pStar
  -- Suffices to show `((L.stateBefore (2 * Δ + 1)).proc pStar).decided.isSome = true`.
  suffices hdec :
      ((L.stateBefore false ord Δ f e (2 * Δ + 1)).proc pStar).decided.isSome = true by
    have hdec_t : ((r.stateAfter π (2 * Δ)).proc pStar).decided.isSome = true := by
      rw [TaskRun.stateAfter_eq, ← TaskRun.stateBefore_succ,
        ← (liveRunOfTask_stateBefore ord Δ f e r (2 * Δ + 1)).1]
      exact hdec
    cases hd : ((r.stateAfter π (2 * Δ)).proc pStar).decided with
    | none => simp [hd] at hdec_t
    | some w => exact ⟨w, fastTask_decided_mem_decisions ord Δ f e r (2 * Δ + 1) pStar w hd⟩
  -- Handle `Fintype.card P - e ≤ 1` vs `2 ≤ Fintype.card P - e`.
  by_cases hsmall : Fintype.card P - e ≤ 1
  · -- At `t = 0`, `pStar` immediately decides `I pStar`!
    have hmem_p : TaskAction.tick pStar ∈ r.events 0 :=
      hsync.valid.tick_live 0 pStar ((TaskRun.mem_correct_iff π r pStar).mpr
        (fun t => hsync.crashed_eq t ▸ hpStar))
    have hmem_L : ObjectAction.tick pStar ∈ L.events 0 :=
      List.mem_map.mpr ⟨.tick pStar, hmem_p, rfl⟩
    obtain ⟨xs, ys, hsp⟩ := List.append_of_mem hmem_L
    have hnot_in : ObjectAction.tick pStar ∉ xs := by
      have hnd : (L.events 0).countP (ObjectAction.isTick pStar) ≤ 1 := by
        have hcnt : (r.events 0).count (.tick pStar) ≤ 1 := hsync.valid.tick_nodup 0 pStar
        have heq : (L.events 0).countP (ObjectAction.isTick pStar) =
            (r.events 0).count (.tick pStar) := by
          simp only [L, liveRunOfTask_events]
          rw [List.countP_map, List.count_eq_countP]
          apply List.countP_congr; intro a _
          cases a with
          | crash _ | deliver _ => rfl
          | tick q =>
            simp only [Function.comp_apply, taskActToObjAct_tick, ObjectAction.isTick_tick,
              beq_iff_eq]
            by_cases h : q = pStar <;> simp [h, Ne.symm]
        omega
      rw [hsp] at hnd
      exact (not_mem_tick_of_split_countP hnd).1
    have hpre_eq : (liveStepList false ord Δ f e 0 (L.stateBefore false ord Δ f e 0) xs).proc
        pStar = (L.stateBefore false ord Δ f e 0).proc pStar := by
      have hno_touch : ∀ (s : LiveState P V) (acts : List (ObjectAction P V)),
          (∀ a ∈ acts, (∃ q, a = .crash q) ∨ (∃ q, q ≠ pStar ∧ a = .tick q)) →
          (liveStepList false ord Δ f e 0 s acts).proc pStar = s.proc pStar := by
        intro s acts; induction acts generalizing s with
        | nil => intro _; rfl
        | cons a rest ih =>
          intro hall
          have h1 : (liveStep false ord Δ f e 0 s a).proc pStar = s.proc pStar := by
            rcases hall a List.mem_cons_self with ⟨q, rfl⟩ | ⟨q, hne, rfl⟩
            · rfl
            · simp only [liveStep_tick, liveApplyOut_proc, hne.symm, ↓reduceIte]
          exact (ih _ (fun a' hm' => hall a' (List.mem_cons_of_mem a hm'))).trans h1
      apply hno_touch
      intro a ha
      have ha0 : a ∈ L.events 0 := hsp ▸ List.mem_append_left _ ha
      dsimp only [L] at ha0; rw [liveRunOfTask_events] at ha0
      dsimp only [r, syncTaskRun, syncTaskEventsAt] at ha0
      simp only [ite_true, List.map_append, List.map_map, List.mem_append, List.mem_map] at ha0
      rcases ha0 with ⟨q, _, rfl⟩ | ⟨q, _, rfl⟩
      · exact Or.inl ⟨q, rfl⟩
      · exact Or.inr ⟨q, fun hq => hnot_in (hq ▸ ha), rfl⟩
    have hdec1 : ((L.stateBefore false ord Δ f e 1).proc pStar).decided = some (I pStar) := by
      change ((liveStepList false ord Δ f e 0 (L.stateBefore false ord Δ f e 0)
        (L.events 0)).proc pStar).decided = some (I pStar)
      rw [hsp, liveStepList_append, liveStepList_cons]
      apply (liveStepList_local_mono false ord Δ f e 0 _ ys pStar).2.2.1
      simp only [liveStep_tick, liveApplyOut_proc, ite_true, hpre_eq]
      have hinit : (L.stateBefore false ord Δ f e 0).proc pStar =
          { initial := some (I pStar), knownVal := some (I pStar) } := rfl
      rw [hinit, fastOnTick_task_not_started _ _ _ _ _ _ rfl]; dsimp only []; simp [hsmall]
    have hdec_end := (liveRun_local_mono false ord Δ f e L (t₁ := 1) (t₂ := 2 * Δ + 1)
      (by omega) pStar).2.2.1 (I pStar) hdec1
    rw [hdec_end]; rfl
  · -- Main case: `2 ≤ Fintype.card P - e`. Trace rounds `0`, `1`, and `2`.
    -- After `t = 0`, every `q ∉ E` has `started = true`, `bal = 0`, `val = none`,
    -- `initial = some (I q)`, `twoBs 0 (I pStar) _ = false`, and every packet in `sent` is
    -- `.propose (I src)` with `src ∉ E`, `sendTime = 0`.
    have ht0 :
        let s1 := L.stateBefore false ord Δ f e 1
        (∀ q, q ∉ E → (s1.proc q).started = true ∧ (s1.proc q).bal = 0 ∧
          (s1.proc q).val = none ∧ (s1.proc q).initial = some (I q) ∧
          ∀ r0, (s1.proc q).twoBs 0 (I pStar) r0 = false) ∧
        (∀ pkt ∈ s1.sent, pkt.sendTime = 0 ∧ pkt.pkt.src ∉ E ∧
          pkt.pkt.body = .propose (I pkt.pkt.src)) ∧
        (∀ q, q ∉ E → q ≠ pStar → ∃ pkt ∈ s1.sent,
          pkt.pkt.src = pStar ∧ pkt.pkt.dest = q ∧ pkt.pkt.body = .propose (I pStar) ∧
          pkt.sendTime = 0) := by
      have htick_fold : ∀ (s : LiveState P V) (ps : List P),
          ps.Nodup → (∀ q ∈ ps, q ∉ E) →
          (∀ q, (q ∈ ps → (s.proc q).started = false) ∧ (s.proc q).bal = 0 ∧
            (s.proc q).val = none ∧ (s.proc q).initial = some (I q) ∧
            ∀ r0, (s.proc q).twoBs 0 (I pStar) r0 = false) →
          (∀ pkt ∈ s.sent, pkt.sendTime = 0 ∧ pkt.pkt.src ∉ E ∧
            pkt.pkt.body = .propose (I pkt.pkt.src)) →
          let s' := liveStepList false ord Δ f e 0 s (ps.map ObjectAction.tick)
          (∀ q, (q ∈ ps → (s'.proc q).started = true) ∧ (s'.proc q).bal = 0 ∧
            (s'.proc q).val = none ∧ (s'.proc q).initial = some (I q) ∧
            ∀ r0, (s'.proc q).twoBs 0 (I pStar) r0 = false) ∧
          (∀ pkt ∈ s'.sent, pkt.sendTime = 0 ∧ pkt.pkt.src ∉ E ∧
            pkt.pkt.body = .propose (I pkt.pkt.src)) ∧
          (∀ p0 ∈ ps, ∀ q, q ≠ p0 → ∃ pkt ∈ s'.sent,
            pkt.pkt.src = p0 ∧ pkt.pkt.dest = q ∧ pkt.pkt.body = .propose (I p0) ∧
            pkt.sendTime = 0) := by
        intro s ps; induction ps generalizing s with
        | nil =>
          intro _ _ h1 h2
          exact ⟨fun q => ⟨(fun h => by cases h), (h1 q).2⟩, h2, fun _ h => (by cases h)⟩
        | cons p rest ih =>
          intro hnd hne h1 h2
          obtain ⟨hnot_in, hnd_rest⟩ := List.nodup_cons.mp hnd
          let s1 := liveStep false ord Δ f e 0 s (.tick p)
          have hstep_p : fastOnTick false ord Δ e p 0 (s.proc p) =
              { nextState := { (s.proc p) with started := true }
                outgoing := broadcastOthers ord p (.propose (I p))
                decideVal := none } := by
            have hstf : (s.proc p).started = false := (h1 p).1 List.mem_cons_self
            have hi : (s.proc p).initial = some (I p) := (h1 p).2.2.2.1
            rw [fastOnTick_task_not_started ord Δ e p 0 (s.proc p) hstf]
            dsimp only []; simp only [hi, hsmall, and_false, ↓reduceIte]
          have h1_next : ∀ q, (q ∈ rest → (s1.proc q).started = false) ∧
              (s1.proc q).bal = 0 ∧ (s1.proc q).val = none ∧
              (s1.proc q).initial = some (I q) ∧
              ∀ r0, (s1.proc q).twoBs 0 (I pStar) r0 = false := by
            intro q
            by_cases hqp : q = p
            · subst hqp
              refine ⟨fun h => False.elim (hnot_in h), ?_⟩
              simpa [s1, liveStep_tick, liveApplyOut_proc, hstep_p] using (h1 q).2
            · simpa [s1, liveStep_tick, liveApplyOut_proc, hqp] using
                ⟨fun h => (h1 q).1 (List.mem_cons_of_mem p h), (h1 q).2⟩
          have h2_next : ∀ pkt ∈ s1.sent, pkt.sendTime = 0 ∧ pkt.pkt.src ∉ E ∧
              pkt.pkt.body = .propose (I pkt.pkt.src) := by
            intro pkt hm
            dsimp only [s1] at hm; rw [liveStep_tick, liveApplyOut_sent, hstep_p] at hm
            rcases List.mem_append.mp hm with ho | hn
            · exact h2 pkt ho
            · obtain ⟨hsrc, hst, hpair⟩ := mem_mkTimedPackets_iff.mp hn
              have hbd := ((mem_broadcastOthers_iff ord p _ _).mp hpair).2
              exact ⟨hst, hsrc ▸ hne p List.mem_cons_self, hsrc ▸ hbd⟩
          obtain ⟨ha, hb, hc⟩ := ih s1 hnd_rest (fun q hq => hne q (List.mem_cons_of_mem p hq))
            h1_next h2_next
          refine ⟨fun q => ⟨fun hq => ?_, (ha q).2⟩, hb, fun p0 hp0 q hqp => ?_⟩
          · rcases List.mem_cons.mp hq with rfl | hmr
            · exact (liveStepList_local_mono false ord Δ f e 0 s1 (rest.map .tick) q).1
                (by simp [s1, liveStep_tick, liveApplyOut_proc, hstep_p])
            · exact (ha q).1 hmr
          · rcases List.mem_cons.mp hp0 with rfl | hmr
            · refine ⟨⟨⟨p0, q, .propose (I p0)⟩, 0⟩,
                (liveStepList_sent_prefix false ord Δ f e 0 s1 (rest.map .tick)).subset ?_,
                rfl, rfl, rfl, rfl⟩
              dsimp only [s1]; rw [liveStep_tick, liveApplyOut_sent, hstep_p]
              exact List.mem_append_right _ (mem_mkTimedPackets_iff.mpr
                ⟨rfl, rfl, (mem_broadcastOthers_iff ord p0 _ _).mpr ⟨hqp, rfl⟩⟩)
            · exact hc p0 hmr q hqp
      -- Connect `L.stateBefore 1` to `crash` (no-op on `proc`/`sent`) then `tick` on `correctList`.
      have hcr_noop : ∀ (s : LiveState P V) (ps : List P),
          (liveStepList false ord Δ f e 0 s (ps.map ObjectAction.crash)).proc = s.proc ∧
          (liveStepList false ord Δ f e 0 s (ps.map ObjectAction.crash)).sent = s.sent := by
        intro s ps; induction ps generalizing s with
        | nil => exact ⟨rfl, rfl⟩
        | cons _ _ ih => exact ih _
      have hev0 : L.events 0 =
          (faultyList ord E).map .crash ++ (correctList ord E).map .tick := by
        dsimp only [L]; rw [liveRunOfTask_events]
        dsimp only [r, syncTaskRun, syncTaskEventsAt]
        simp [List.map_append, List.map_map, Function.comp_def]
      have hst1_eq : L.stateBefore false ord Δ f e 1 =
          liveStepList false ord Δ f e 0
            (liveStepList false ord Δ f e 0 (L.stateBefore false ord Δ f e 0)
              ((faultyList ord E).map .crash))
            ((correctList ord E).map .tick) := by
        change liveStepList false ord Δ f e 0 (L.stateBefore false ord Δ f e 0) (L.events 0) = _
        rw [hev0, liveStepList_append]
      rw [hst1_eq]
      obtain ⟨hcp, hcs⟩ := hcr_noop (L.stateBefore false ord Δ f e 0) (faultyList ord E)
      obtain ⟨ha, hb, hc⟩ := htick_fold _ (correctList ord E) (correctList_nodup ord E)
        (fun q hq => (mem_correctList_iff ord E q).mp hq)
        (fun q => by
          rw [hcp]
          exact ⟨fun _ => rfl, rfl, rfl, rfl, fun _ => rfl⟩)
        (fun _ hm => by rw [hcs] at hm; cases hm)
      exact ⟨fun q hq => ⟨(ha q).1 ((mem_correctList_iff ord E q).mpr hq), (ha q).2⟩,
        hb, fun q hq hne => hc pStar ((mem_correctList_iff ord E pStar).mpr hpStar) q hne⟩
    -- Helper: `tick` of any started process at `t < 2 * Δ` is a complete no-op on `LiveState`!
    have htick_noop : ∀ t, t < 2 * Δ → ∀ (s : LiveState P V),
        (∀ q, q ∉ E → (s.proc q).started = true) →
        liveStepList false ord Δ f e t s ((correctList ord E).map .tick) = s := by
      intro t hlt s hst
      have hfold : ∀ (ps : List P), (∀ q ∈ ps, (s.proc q).started = true) →
          liveStepList false ord Δ f e t s (ps.map .tick) = s := by
        intro ps; induction ps with
        | nil => intro _; rfl
        | cons p rest ih =>
          intro hall
          have h1 : liveStep false ord Δ f e t s (.tick p) = s := by
            have hst_p := hall p List.mem_cons_self
            have hout : fastOnTick false ord Δ e p t (s.proc p) =
                { nextState := s.proc p, outgoing := [], decideVal := none } :=
              fastOnTick_lt_two_mul false ord Δ e p t (s.proc p) (by simp [hst_p]) hlt
            rw [liveStep_tick, hout, liveApplyOut_noop]
          rw [List.map_cons, liveStepList_cons, h1]
          exact ih (fun q hq => hall q (List.mem_cons_of_mem p hq))
      exact hfold (correctList ord E) (fun q hq => hst q ((mem_correctList_iff ord E q).mp hq))
    -- Between `t = 1` and `t = Δ`, `stateBefore t = stateBefore 1`!
    have hst_delta : L.stateBefore false ord Δ f e Δ = L.stateBefore false ord Δ f e 1 := by
      have hconst : ∀ t, 1 ≤ t → t ≤ Δ →
          L.stateBefore false ord Δ f e t = L.stateBefore false ord Δ f e 1 := by
        intro t h1 hle
        induction t with
        | zero => omega
        | succ m ih =>
          by_cases hm : m = 0
          · subst hm; rfl
          · have ihm := ih (by omega) (by omega)
            have hev_m : L.events m = (correctList ord E).map .tick := by
              dsimp only [L]; rw [liveRunOfTask_events]
              dsimp only [r, syncTaskRun, syncTaskEventsAt]
              have hm0 : m ≠ 0 := hm
              have hmod : m % Δ ≠ 0 := by rw [Nat.mod_eq_of_lt (by omega)]; omega
              simp [hm0, hmod, List.map_map, Function.comp_def]
            change liveStepList false ord Δ f e m (L.stateBefore false ord Δ f e m)
              (L.events m) = _
            rw [ihm, hev_m]
            exact htick_noop m (by omega) _ (fun q hq => (ht0.1 q hq).1)
      exact hconst Δ hΔ le_rfl
    -- Analyze timestamp `t = Δ`: `ds1 ++ ds2` then `ticks` (no-op).
    have hev_delta : L.events Δ =
        (readyIdsSrc Δ E pStar 0 (L.stateBefore false ord Δ f e Δ).sent
          (L.stateBefore false ord Δ f e Δ).delivered).map .deliver ++
        (readyIdsOther Δ E pStar 0 (L.stateBefore false ord Δ f e Δ).sent
          (L.stateBefore false ord Δ f e Δ).delivered).map .deliver ++
        (correctList ord E).map .tick := by
      have hsync_d := liveRunOfTask_stateBefore ord Δ f e r Δ
      have h0 : Δ ≠ 0 := by omega
      have hmod : Δ % Δ = 0 := Nat.mod_self Δ
      have hdiv : Δ / Δ - 1 = 0 := by rw [Nat.div_self hΔ]
      change ((syncTaskEventsAt ord Δ E pStar Δ
        (syncTaskState ord Δ f e E I pStar Δ)).map taskActToObjAct) = _
      dsimp only [syncTaskEventsAt]
      simp only [h0, ↓reduceIte, hmod, hdiv, readyIdsOrdered, List.map_append, List.map_map,
        Function.comp_def, taskActToObjAct_deliver, taskActToObjAct_tick, List.append_assoc]
      rw [← syncTaskRun_stateBefore ord Δ f e E I pStar Δ, ← hsync_d.2.1, ← hsync_d.2.2.1]
    have hdel_empty_delta : (L.stateBefore false ord Δ f e Δ).delivered = ∅ := by
      rw [hst_delta]
      have hev0 : L.events 0 =
          (faultyList ord E).map .crash ++ (correctList ord E).map .tick := by
        dsimp only [L]; rw [liveRunOfTask_events]
        dsimp only [r, syncTaskRun, syncTaskEventsAt]
        simp [List.map_append, List.map_map, Function.comp_def]
      have hno_del : ∀ (s : LiveState P V) (acts : List (ObjectAction P V)),
          (∀ a ∈ acts, ∀ id, a ≠ .deliver id) →
          (liveStepList false ord Δ f e 0 s acts).delivered = s.delivered := by
        intro s acts; induction acts generalizing s with
        | nil => intro _; rfl
        | cons a rest ih =>
          intro hall
          have h1 : (liveStep false ord Δ f e 0 s a).delivered = s.delivered := by
            cases a with
            | crash _ | tick _ | propose _ _ => rfl
            | deliver id => exact False.elim (hall _ List.mem_cons_self id rfl)
          exact (ih _ (fun a' hm' => hall a' (List.mem_cons_of_mem a hm'))).trans h1
      change (liveStepList false ord Δ f e 0 (L.stateBefore false ord Δ f e 0)
        (L.events 0)).delivered = ∅
      rw [hev0]
      exact hno_del _ _ (fun a ha id => by
        rcases List.mem_append.mp ha with h1 | h2
        · obtain ⟨_, _, rfl⟩ := List.mem_map.mp h1; intro h; cases h
        · obtain ⟨_, _, rfl⟩ := List.mem_map.mp h2; intro h; cases h)
    let sDelta := L.stateBefore false ord Δ f e Δ
    have hsDelta_eq : sDelta = L.stateBefore false ord Δ f e 1 := hst_delta
    let ds1 := readyIdsSrc Δ E pStar 0 sDelta.sent sDelta.delivered
    let ds2 := readyIdsOther Δ E pStar 0 sDelta.sent sDelta.delivered
    let sMid := liveStepList false ord Δ f e Δ sDelta (ds1.map .deliver)
    let sAfterDs := liveStepList false ord Δ f e Δ sMid (ds2.map .deliver)
    -- `stateBefore (Δ + 1) = sAfterDs` because ticks at `t = Δ < 2 * Δ` are a no-op!
    have hst_d1 : L.stateBefore false ord Δ f e (Δ + 1) = sAfterDs := by
      change liveStepList false ord Δ f e Δ sDelta (L.events Δ) = sAfterDs
      rw [hev_delta, liveStepList_append, liveStepList_append]
      apply htick_noop Δ (by omega)
      intro q hq
      have h1 : (sDelta.proc q).started = true := by rw [hsDelta_eq]; exact (ht0.1 q hq).1
      exact (liveStepList_local_mono false ord Δ f e Δ sMid (ds2.map .deliver) q).1
        ((liveStepList_local_mono false ord Δ f e Δ sDelta (ds1.map .deliver) q).1 h1)
    -- Every `q ∉ E, q ≠ pStar` emits `.twoB 0 (I pStar)` to `pStar` at `t = Δ` in `ds1`.
    have h2b_from_q : ∀ q, q ∉ E → q ≠ pStar →
        ∃ pkt ∈ (L.stateBefore false ord Δ f e (Δ + 1)).sent,
          pkt.pkt.src = q ∧ pkt.pkt.dest = pStar ∧ pkt.pkt.body = .twoB 0 (I pStar) ∧
          pkt.sendTime = Δ := by
      intro q hq hne
      have hq_st := ht0.1 q hq
      obtain ⟨pkt0, hm0, hsrc0, hdst0, hbd0, hst0⟩ := ht0.2.2 q hq hne
      have hm0' : pkt0 ∈ sDelta.sent := by rw [hsDelta_eq]; exact hm0
      obtain ⟨id0, hid0, hget0⟩ := List.getElem_of_mem hm0'
      have hget0' : sDelta.sent[id0]? = some pkt0 := by rw [List.getElem?_eq_getElem hid0, hget0]
      have hid0_mem : id0 ∈ ds1 := by
        simp only [ds1, readyIdsSrc, List.mem_filter, mem_readyIds_iff]
        refine ⟨⟨pkt0, hget0', hdst0 ▸ hq,
          hdel_empty_delta ▸ Finset.notMem_empty id0, ?_⟩,
          by rw [hget0']; exact decide_eq_true hsrc0⟩
        simp [roundOf_eq_div, hst0]
      obtain ⟨pkt2B, hm2B, a1, a2, a3, a4⟩ := liveStepList_round1_emit_twoB false ord Δ f e Δ
        (pStar := pStar) (q := q) (vStar := I pStar) (s := sDelta) (ids := ds1)
        (by rw [hsDelta_eq]; exact hq_st.2.1) (by rw [hsDelta_eq]; exact hq_st.2.2.1)
        (fun v0 hi => by
          rw [hsDelta_eq, hq_st.2.2.2.1] at hi; injection hi with hv; subst hv
          exact hmax q hq)
        (fun id' hid' => by
          simp only [ds1, readyIdsSrc, List.mem_filter, mem_readyIds_iff] at hid'
          obtain ⟨⟨pkt', hget', _, _, _⟩, hsrc_dec⟩ := hid'
          rw [hget'] at hsrc_dec
          have hsrc' := of_decide_eq_true hsrc_dec
          have hinfo := ht0.2.1 pkt' (hsDelta_eq ▸ List.mem_of_getElem? hget')
          exact ⟨pkt', hget', hsrc', Or.inl (hsrc' ▸ hinfo.2.2)⟩)
        ⟨id0, hid0_mem, pkt0, hget0', hdst0, hbd0⟩
      rw [hst_d1]
      exact ⟨pkt2B,
        (liveStepList_sent_prefix false ord Δ f e Δ sMid (ds2.map .deliver)).subset hm2B,
        a1, a2, a3, a4⟩
    -- At `stateBefore (Δ + 1)`, `pStar` satisfies `bal = 0`, `initial = some (I pStar)`,
    -- `val ∈ {none, some (I pStar)}`, `twoBs 0 (I pStar) _ = false`!
    have hpstar_d1 :
        let st := (L.stateBefore false ord Δ f e (Δ + 1)).proc pStar
        st.bal = 0 ∧ st.initial = some (I pStar) ∧
          (st.val = none ∨ st.val = some (I pStar)) ∧
          ∀ q, st.twoBs 0 (I pStar) q = false := by
      rw [hst_d1]
      have hds_eq :
          sAfterDs = liveStepList false ord Δ f e Δ sDelta ((ds1 ++ ds2).map .deliver) := by
        simp [sAfterDs, sMid, List.map_append, liveStepList_append]
      rw [hds_eq]
      have hp0 := ht0.1 pStar hpStar
      exact liveStepList_round1_pstar_inv false ord Δ f e Δ
        ⟨by rw [hsDelta_eq]; exact hp0.2.1, by rw [hsDelta_eq]; exact hp0.2.2.2.1,
          Or.inl (by rw [hsDelta_eq]; exact hp0.2.2.1),
          by rw [hsDelta_eq]; exact hp0.2.2.2.2⟩
        (fun id' hid' => by
          obtain ⟨pkt', hget', _, _, _⟩ := mem_readyIdsOrdered_iff.mp hid'
          have hinfo := ht0.2.1 pkt' (hsDelta_eq ▸ List.mem_of_getElem? hget')
          exact ⟨pkt', hget',
            Or.inl ⟨I pkt'.pkt.src, hinfo.2.2, hmax pkt'.pkt.src hinfo.2.1⟩⟩)
    -- Every packet sent during `t = Δ` (i.e. with `sendTime = Δ`) has body `.twoB 0 _`!
    have hround1_twoB : ∀ pkt ∈ (L.stateBefore false ord Δ f e (Δ + 1)).sent,
        pkt.sendTime = Δ → ∃ w, pkt.pkt.body = .twoB 0 w := by
      intro pkt hm hst_eq
      rw [hst_d1] at hm
      have hds_eq :
          sAfterDs = liveStepList false ord Δ f e Δ sDelta ((ds1 ++ ds2).map .deliver) := by
        simp [sAfterDs, sMid, List.map_append, liveStepList_append]
      rw [hds_eq] at hm
      have hnot_pre : pkt ∉ sDelta.sent := by
        intro hpre
        have := (ht0.2.1 pkt (hsDelta_eq ▸ hpre)).1; omega
      have hfold : ∀ (s : LiveState P V) (ids : List ℕ),
          (∀ id ∈ ids,
            ∃ pkt0, s.sent[id]? = some pkt0 ∧ ∃ w, pkt0.pkt.body = .propose w) →
          ∀ pkt' ∈ (liveStepList false ord Δ f e Δ s (ids.map .deliver)).sent,
            pkt' ∉ s.sent → ∃ w, pkt'.pkt.body = .twoB 0 w := by
        intro s ids; induction ids generalizing s with
        | nil => intro _ _ hm' hnot'; exact False.elim (hnot' hm')
        | cons id rest ih =>
          intro hall pkt' hm' hnot'
          obtain ⟨pkt0, hget0, w0, hbd0⟩ := hall id List.mem_cons_self
          have hpref := liveStep_sent_prefix false ord Δ f e Δ s (.deliver id)
          let s1 := liveStep false ord Δ f e Δ s (.deliver id)
          by_cases hm1 : pkt' ∈ s1.sent
          · dsimp only [s1] at hm1
            rw [liveStep_deliver_some _ _ _ _ _ _ hget0, liveApplyOut_sent] at hm1
            rcases List.mem_append.mp hm1 with ho | hn
            · exact False.elim (hnot' ho)
            · obtain ⟨_, _, hpair⟩ := mem_mkTimedPackets_iff.mp hn
              rw [hbd0, fastOnRecv_propose] at hpair; dsimp only [] at hpair
              simp only [Bool.false_eq_true, ↓reduceIte] at hpair
              split_ifs at hpair
              · simp only [List.mem_singleton, Prod.mk.injEq] at hpair
                exact ⟨w0, hpair.2⟩
              · cases hpair
          · exact ih s1 (fun id' hid' => by
              obtain ⟨p', hg', hb'⟩ := hall id' (List.mem_cons_of_mem id hid')
              exact ⟨p', getElem?_of_prefix hpref hg', hb'⟩) pkt' hm' hm1
      exact hfold sDelta (ds1 ++ ds2) (fun id' hid' => by
        obtain ⟨pkt0, hget0, _, _, _⟩ := mem_readyIdsOrdered_iff.mp hid'
        exact ⟨pkt0, hget0, I pkt0.pkt.src,
          (ht0.2.1 pkt0 (hsDelta_eq ▸ List.mem_of_getElem? hget0)).2.2⟩)
        pkt hm hnot_pre
    -- Between `t = Δ + 1` and `t = 2 * Δ`, `stateBefore t = stateBefore (Δ + 1)`!
    have hst_2delta : L.stateBefore false ord Δ f e (2 * Δ) =
        L.stateBefore false ord Δ f e (Δ + 1) := by
      have hconst : ∀ t, Δ + 1 ≤ t → t ≤ 2 * Δ →
          L.stateBefore false ord Δ f e t = L.stateBefore false ord Δ f e (Δ + 1) := by
        intro t h1 hle
        induction t with
        | zero => omega
        | succ m ih =>
          by_cases hm : m = Δ
          · subst hm; rfl
          · have ihm := ih (by omega) (by omega)
            have hev_m : L.events m = (correctList ord E).map .tick := by
              dsimp only [L]; rw [liveRunOfTask_events]
              dsimp only [r, syncTaskRun, syncTaskEventsAt]
              have hm0 : m ≠ 0 := by omega
              have hmod : m % Δ ≠ 0 := by
                have heq : m = Δ + (m - Δ) := by omega
                rw [heq, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]; omega
              simp [hm0, hmod, List.map_map, Function.comp_def]
            change liveStepList false ord Δ f e m (L.stateBefore false ord Δ f e m)
              (L.events m) = _
            rw [ihm, hev_m]
            apply htick_noop m (by omega)
            intro q hq
            exact (liveRun_local_mono false ord Δ f e L
              (t₁ := 1) (t₂ := Δ + 1) (by omega) q).1 (ht0.1 q hq).1
      exact hconst (2 * Δ) (by omega) le_rfl
    -- At `t = 2 * Δ`, deliver round-1 `.twoB 0 _` packets, triggering `fastCond`.
    let s2D := L.stateBefore false ord Δ f e (2 * Δ)
    have hs2D_eq : s2D = L.stateBefore false ord Δ f e (Δ + 1) := hst_2delta
    let ds2D := readyIdsOrdered Δ E pStar 1 s2D.sent s2D.delivered
    have hev_2d : L.events (2 * Δ) = ds2D.map .deliver ++ (correctList ord E).map .tick := by
      have hsync_2d := liveRunOfTask_stateBefore ord Δ f e r (2 * Δ)
      have h0 : 2 * Δ ≠ 0 := by omega
      have hmod : (2 * Δ) % Δ = 0 := Nat.mul_mod_left 2 Δ
      have hdiv : (2 * Δ) / Δ - 1 = 1 := by rw [Nat.mul_div_cancel 2 hΔ]
      change ((syncTaskEventsAt ord Δ E pStar (2 * Δ)
        (syncTaskState ord Δ f e E I pStar (2 * Δ))).map taskActToObjAct) = _
      dsimp only [syncTaskEventsAt]
      simp only [h0, ↓reduceIte, hmod, hdiv, List.map_append, List.map_map,
        Function.comp_def, taskActToObjAct_deliver, taskActToObjAct_tick]
      rw [← syncTaskRun_stateBefore ord Δ f e E I pStar (2 * Δ),
        ← hsync_2d.2.1, ← hsync_2d.2.2.1]
    let sAfter2D := liveStepList false ord Δ f e (2 * Δ) s2D (ds2D.map .deliver)
    -- Every `q ∉ E, q ≠ pStar` is in `twoBVoters (sAfter2D.proc pStar) 0 (I pStar)`!
    have hvoters_ge : Fintype.card P - e ≤
        (insert pStar (twoBVoters (sAfter2D.proc pStar) 0 (I pStar))).card := by
      have hsub :
          Finset.univ \ E ⊆ insert pStar (twoBVoters (sAfter2D.proc pStar) 0 (I pStar)) := by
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
            have hmem_ev : TaskAction.deliver id ∈ r.events td := by
              have : ObjectAction.deliver id ∈ L.events td := hd_sp ▸ by simp
              obtain ⟨a, ha, heq⟩ := List.mem_map.mp this
              cases a with
              | deliver id' => injection heq with h; exact h ▸ ha
              | crash _ | tick _ => cases heq
            obtain ⟨pkt', hget', hteq⟩ := hsync.deliver_exact_round td id hmem_ev
            have hpref_td : (r.stateBefore π td).sent <+: s2D.sent := by
              rw [← (liveRunOfTask_stateBefore ord Δ f e r td).2.1]
              exact liveRun_stateBefore_sent_prefix false ord Δ f e L (Nat.le_of_lt htd_lt)
            have hpkt_eq : pkt' = pkt :=
              Option.some.inj ((getElem?_of_prefix hpref_td hget').symm.trans hget)
            subst hpkt_eq; rw [hr1] at hteq; omega
          have hid_mem : id ∈ ds2D :=
            mem_readyIdsOrdered_iff.mpr ⟨pkt, hget, hdst ▸ hpStar, hnot_del, hr1⟩
          obtain ⟨xs, ys, hsp⟩ := List.append_of_mem hid_mem
          have hstep_eq : sAfter2D =
              liveStepList false ord Δ f e (2 * Δ)
                (liveStep false ord Δ f e (2 * Δ)
                  (liveStepList false ord Δ f e (2 * Δ) s2D (xs.map .deliver))
                  (.deliver id))
                (ys.map .deliver) := by
            dsimp only [sAfter2D]
            rw [hsp, List.map_append, List.map_cons, liveStepList_append, liveStepList_cons]
          rw [hstep_eq]
          apply (liveStepList_local_mono false ord Δ f e (2 * Δ) _ (ys.map .deliver)
            pStar).2.2.2.2.2.2.1
          have hget_xs : (liveStepList false ord Δ f e (2 * Δ) s2D (xs.map .deliver)).sent[id]? =
              some pkt :=
            getElem?_of_prefix (liveStepList_sent_prefix false ord Δ f e (2 * Δ) s2D _) hget
          simp only [liveStep_deliver_some _ _ _ _ _ _ hget_xs, liveApplyOut_proc,
            hdst, ite_true, hbd, hsrc, fastOnRecv_twoB]
          split_ifs <;> simp
      have hcard_sdiff : (Finset.univ \ E).card = Fintype.card P - e := by
        rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, hEc]
      exact hcard_sdiff ▸ Finset.card_le_card hsub
    have hinit_lt : (insert pStar (twoBVoters (s2D.proc pStar) 0 (I pStar))).card <
        Fintype.card P - e := by
      have hempty : twoBVoters (s2D.proc pStar) 0 (I pStar) = ∅ := by
        ext q; simp only [mem_twoBVoters_iff, Finset.notMem_empty, iff_false]
        rw [hs2D_eq, hpstar_d1.2.2.2 q]; simp
      rw [hempty]; simp; omega
    have hdec_after2d : (sAfter2D.proc pStar).decided.isSome = true :=
      liveStepList_round2_fast_decide false ord Δ f e (2 * Δ)
        ⟨by rw [hs2D_eq]; exact hpstar_d1.1, by rw [hs2D_eq]; exact hpstar_d1.2.1,
          by rw [hs2D_eq]; exact hpstar_d1.2.2.1⟩
        (fun id' hid' => by
          obtain ⟨pkt', hget', _, _, hr1⟩ := mem_readyIdsOrdered_iff.mp hid'
          have hm' : pkt' ∈ (L.stateBefore false ord Δ f e (Δ + 1)).sent :=
            hs2D_eq ▸ List.mem_of_getElem? hget'
          have hst_eq : pkt'.sendTime = Δ := by
            have hlt_d1 : pkt'.sendTime ≤ Δ := by
              rw [hst_d1] at hm'
              have hds_eq : sAfterDs = liveStepList false ord Δ f e Δ sDelta
                  ((ds1 ++ ds2).map .deliver) := by
                simp [sAfterDs, sMid, List.map_append, liveStepList_append]
              rw [hds_eq] at hm'
              by_cases hpre : pkt' ∈ sDelta.sent
              · have := (ht0.2.1 pkt' (hsDelta_eq ▸ hpre)).1; omega
              · have hnew : ∀ (s : LiveState P V) (acts : List (ObjectAction P V)),
                    pkt' ∈ (liveStepList false ord Δ f e Δ s acts).sent → pkt' ∉ s.sent →
                    pkt'.sendTime = Δ := by
                  intro s acts; induction acts generalizing s with
                  | nil => intro hm0 hnot0; exact False.elim (hnot0 hm0)
                  | cons a as iha =>
                    intro hm0 hnot0
                    by_cases hm1 : pkt' ∈ (liveStep false ord Δ f e Δ s a).sent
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
          ((L.stateBefore false ord Δ f e (2 * Δ + 1)).proc pStar).decided = some wd := by
        change ((liveStepList false ord Δ f e (2 * Δ) s2D (L.events (2 * Δ))).proc
          pStar).decided = some wd
        rw [hev_2d, liveStepList_append]
        exact (liveStepList_local_mono false ord Δ f e (2 * Δ) sAfter2D _ pStar).2.2.1 wd hd
      rw [hw_end]; rfl

/-- **Figure 1 Task Protocol is `e`-two-step** (`def:fast-task`, `main.tex:264-274`). -/
theorem fastTask_isETwoStep {P V : Type*} [Fintype P] [DecidableEq P] [LinearOrder V]
    (ord : P ≃ Fin (Fintype.card P)) {Δ f e : ℕ} (hΔ : 0 < Δ) (he : e < Fintype.card P) :
    (fastTaskProtocol (V := V) ord Δ f e).IsETwoStep Δ e where
  exists_twoStep E hEc I := by
    have hne : (Finset.univ \ E).Nonempty := by
      refine Finset.card_pos.mp ?_
      rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, hEc]; omega
    obtain ⟨pStar, hpStar_mem, hmax⟩ := Finset.exists_max_image (Finset.univ \ E) I hne
    have hpStar : pStar ∉ E := (Finset.mem_sdiff.mp hpStar_mem).2
    refine ⟨syncTaskRun ord Δ f e E I pStar, rfl,
      syncTaskRun_isEFaultySync hΔ E I pStar, pStar,
      syncTaskRun_isTwoStepFor hΔ hEc hpStar (fun q hq =>
        hmax q (Finset.mem_sdiff.mpr ⟨Finset.mem_univ q, hq⟩))⟩
  unanimous_twoStep E hEc I v huniv p hp :=
    ⟨syncTaskRun ord Δ f e E I p, rfl, syncTaskRun_isEFaultySync hΔ E I p,
      syncTaskRun_isTwoStepFor hΔ hEc hp (fun q hq => by rw [huniv q hq, huniv p hp])⟩

/-- **Figure 1 Task Protocol is `f`-resilient** (`def:fast-task`, `main.tex:240-242`). -/
theorem fastTask_isFResilient {P V : Type*} [Fintype P] [DecidableEq P] [LinearOrder V]
    (ord : P ≃ Fin (Fintype.card P)) {Δ f e : ℕ} (hΔ : 0 < Δ)
    (hef_n : 2 * e + f ≤ Fintype.card P) (hf : 2 * f + 1 ≤ Fintype.card P) (hef : e ≤ f) :
    (fastTaskProtocol (V := V) ord Δ f e).IsFResilient Δ f where
  validity _ hr t p v hdec := fastTask_validity ord Δ f e hr t p v hdec
  agreement _ hr t p₁ p₂ v₁ v₂ h1 h2 :=
    fastTask_agreement hef_n hf hef hr t p₁ p₂ v₁ v₂ h1 h2
  termination _ hr _ hp := fastTask_termination hΔ hf hr hp

/-- **Theorem 1, "if" (`lower:task`, `main.tex:276-278`)**: whenever
`max (2 * e + f) (2 * f + 1) ≤ |Π|` (with `0 < Δ` and `e ≤ f`), `fastTaskProtocol` implements
an `f`-resilient `e`-two-step consensus task. -/
theorem task_upper_bound.{u, v} {P : Type u} {V : Type v}
    [Fintype P] [DecidableEq P] [LinearOrder V] {Δ f e : ℕ} (hΔ : 0 < Δ) (hef : e ≤ f)
    (hbound : max (2 * e + f) (2 * f + 1) ≤ Fintype.card P) :
    ∃ (S M : Type (max u v)) (π : TaskProtocol P V S M),
      π.IsFResilient Δ f ∧ π.IsETwoStep Δ e := by
  let ord : P ≃ Fin (Fintype.card P) := Fintype.equivFin P
  have hef_n : 2 * e + f ≤ Fintype.card P := (le_max_left _ _).trans hbound
  have hf_n : 2 * f + 1 ≤ Fintype.card P := (le_max_right _ _).trans hbound
  exact ⟨FastLocalState P V, FastMsg P V, fastTaskProtocol ord Δ f e,
    fastTask_isFResilient ord hΔ hef_n hf_n hef,
    fastTask_isETwoStep ord hΔ (by omega)⟩


end Papers.arxiv_2505_03627
