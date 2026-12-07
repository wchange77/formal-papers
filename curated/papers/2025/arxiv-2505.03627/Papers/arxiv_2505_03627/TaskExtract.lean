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

public import Papers.arxiv_2505_03627.TaskDLS

/-!
# Two-Round Local Extraction for Consensus Task Lower Bounds

Extracts deterministic Round-1 and Round-2 per-process traces and `(src, localIdx)` packet delivery
keys from arbitrary `E`-faulty synchronous consensus task runs, together with replay lemmas used
by `TaskSplicing.lean`.

## Main definitions

* `round1Local`, `recvListLocal`, `tickRangeLocal`: single-process deterministic simulation
  primitives over Rounds 1 and 2.
* `resolveKeyPkts`, `resolveKeyIds`: resolution of `(src, localIdx)` packet keys against `sent`.

## Main results

* `eFaultySync_decision_not_mem`: no crashed process in `E` ever decides.
* `eFaultySync_validity_compl`: every decision in an `E`-faulty synchronous run is proposed outside
  `E`.
* `replayKeys_at_proc`, `replayKeys_over_list`: replaying packet delivery keys preserves disjoint
  processes and matches `recvListLocal`.
* `eFaultySync_twoRound_summary`: complete two-round local summary of an `E`-faulty synchronous
  run.
-/

public section

namespace Papers.arxiv_2505_03627
/-! ### Faulty-Process Non-Decision & Validity Outside `E` -/

/-- No process in `E` ever emits a decision in an `E`-faulty synchronous run. -/
theorem eFaultySync_decision_not_mem {P V S M : Type*} [DecidableEq P]
    {π : TaskProtocol P V S M} {Δ : ℕ} (hΔ : 0 < Δ) {E : Finset P} {r : TaskRun P V}
    (hsync : r.IsEFaultySync π Δ E) {t : ℕ} {p : P} {v : V}
    (hdec : (p, v) ∈ (r.stateAfter π t).decisions) : p ∉ E := by
  intro hpE
  have hdeliv := eFaultySync_deliver_dest_not_mem hΔ hsync
  have hnil : ∀ n, decsBy (r.stateBefore π n).decisions p = [] := by
    intro n
    induction n with
    | zero => rfl
    | succ k ih =>
      rw [TaskRun.stateBefore_succ]
      have hgo : ∀ (acts : List (TaskAction P)) (u : TaskState P S M V),
          (∀ q ∈ E, .tick q ∉ acts) →
          (∀ id, .deliver id ∈ acts → ∃ pkt, u.sent[id]? = some pkt ∧ pkt.pkt.dest ∉ E) →
          decsBy u.decisions p = [] → decsBy (π.stepList k u acts).decisions p = [] := by
        intro acts
        induction acts with
        | nil => intro u _ _ hu; exact hu
        | cons a rest iha =>
          intro u hnt hnd hu
          apply iha _ (fun q hq hm => hnt q hq (List.mem_cons_of_mem _ hm))
            (fun id hm => by
              obtain ⟨pkt, hg, hde⟩ := hnd id (List.mem_cons_of_mem _ hm)
              exact ⟨pkt, list_prefix_getElem?_eq_some (π.stepAction_sent_prefix k u a) hg, hde⟩)
          cases a with
          | crash _ => exact hu
          | tick q =>
            have hne : p ≠ q := fun h => hnt p hpE (h ▸ List.mem_cons_self)
            rw [TaskProtocol.stepAction_tick, decsBy_applyOut_ne _ hne]; exact hu
          | deliver id =>
            obtain ⟨pkt, hg, hde⟩ := hnd id List.mem_cons_self
            have hne : p ≠ pkt.pkt.dest := fun h => hde (h ▸ hpE)
            rw [TaskProtocol.stepAction_deliver_some π hg, decsBy_applyOut_ne _ hne]; exact hu
      exact hgo (r.events k) (r.stateBefore π k)
        (fun q hq => hsync.no_step_faulty q hq k) (hdeliv k) ih
  have hmem := mem_decsBy_iff.mpr hdec
  rw [show r.stateAfter π t = r.stateBefore π (t + 1) from rfl, hnil (t + 1)] at hmem
  cases hmem

/-- By Lemma 2 (`eFaultySync_start_of_agree_compl`) and Validity, any value decided in an
`E`-faulty synchronous run (with `|E| ≤ f` and `Π \ E` nonempty) is proposed by some process
outside `E`. -/
theorem eFaultySync_validity_compl {P V S M : Type*} [Fintype P] [DecidableEq P]
    {π : TaskProtocol P V S M} {Δ f : ℕ} (hΔ : 0 < Δ) (hres : π.IsFResilient Δ f)
    {E : Finset P} {r : TaskRun P V} (hsync : r.IsEFaultySync π Δ E)
    (hEf : E.card ≤ f) (hcompl : (Finset.univ \ E).Nonempty)
    {t : ℕ} {p : P} {v : V} (hdec : (p, v) ∈ (r.stateAfter π t).decisions) :
    ∃ q, q ∉ E ∧ r.inp q = v := by
  obtain ⟨q₀, hq₀⟩ := hcompl
  have hq₀E : q₀ ∉ E := (Finset.mem_sdiff.mp hq₀).2
  let I' : P → V := fun q => if q ∈ E then r.inp q₀ else r.inp q
  have hstart := eFaultySync_start_of_agree_compl hΔ hsync (I' := I')
    (fun q hq => by simp [I', hq])
  have hvalid_f : ({ r with inp := I' } : TaskRun P V).Valid π Δ f := {
    hstart.1.valid with
    fault_bound := by
      obtain ⟨F, hFc, hF⟩ := hstart.1.valid.fault_bound
      exact ⟨F, hFc.trans hEf, hF⟩ }
  have hdec' : (p, v) ∈ (({ r with inp := I' } : TaskRun P V).stateAfter π t).decisions := by
    rw [hstart.2 t]; exact hdec
  obtain ⟨q, hq⟩ := hres.validity _ hvalid_f t p v hdec'
  change I' q = v at hq
  by_cases hqE : q ∈ E
  · simp only [I', hqE, ↓reduceIte] at hq
    exact ⟨q₀, hq₀E, hq⟩
  · simp only [I', hqE, ↓reduceIte] at hq
    exact ⟨q, hqE, hq⟩

/-! ### List Congruence Helpers & Local Packet Key Indexing -/

/-- Congruence for `List.filterMap` over pointwise equal functions on list members. -/
theorem list_filterMap_congr {α β : Type*} {l : List α} {f g : α → Option β}
    (h : ∀ a ∈ l, f a = g a) : l.filterMap f = l.filterMap g := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.filterMap_cons, h x List.mem_cons_self]
    cases g x <;> simp [ih fun a ha => h a (List.mem_cons_of_mem x ha)]

/-- Congruence for `List.flatMap` over pointwise equal functions on list members. -/
theorem list_flatMap_congr {α β : Type*} {l : List α} {f g : α → List β}
    (h : ∀ a ∈ l, f a = g a) : l.flatMap f = l.flatMap g := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.flatMap_cons, h x List.mem_cons_self,
      ih fun a ha => h a (List.mem_cons_of_mem x ha)]

private def findIdIdx {P M : Type*} (id : ℕ) : List (ℕ × TimedPacket P M) → Option ℕ
  | [] => none
  | (id', _) :: rest => if id' = id then some 0 else (findIdIdx id rest).map (· + 1)

private theorem findIdIdx_of_getElem? {P M : Type*} {id : ℕ} {pkt : TimedPacket P M} :
    ∀ (l : List (ℕ × TimedPacket P M)), (∃ j : ℕ, l[j]? = some (id, pkt)) →
      ∃ j pkt', findIdIdx id l = some j ∧ l[j]? = some (id, pkt')
  | [], ⟨j, h⟩ => by simp at h
  | (id', pkt') :: rest, ⟨j, hj⟩ => by
    by_cases heq : id' = id
    · subst heq
      exact ⟨0, pkt', by simp [findIdIdx], rfl⟩
    · have hex : ∃ j' : ℕ, rest[j']? = some (id, pkt) := by
        cases j with
        | zero =>
          simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hj
          exact False.elim (heq hj.1)
        | succ k => exact ⟨k, hj⟩
      obtain ⟨k, pkt'', hk, hget⟩ := findIdIdx_of_getElem? rest hex
      exact ⟨k + 1, pkt'', by simp [findIdIdx, heq, hk], hget⟩

private theorem findIdIdx_sentBy_eq {P M : Type*} [DecidableEq P]
    {sent : List (TimedPacket P M)} {id : ℕ} {pkt : TimedPacket P M}
    (hget : sent[id]? = some pkt) :
    ∃ j, findIdIdx id (sentBy sent pkt.pkt.src) = some j ∧
      (sentBy sent pkt.pkt.src)[j]? = some (id, pkt) := by
  obtain ⟨j, pkt', hidx, hj⟩ :=
    findIdIdx_of_getElem? (sentBy sent pkt.pkt.src) (sentBy_find_of_getElem? hget)
  have hspec := (sentBy_getElem?_spec hj).1
  rw [hget] at hspec
  injection hspec with hpkt
  exact ⟨j, hidx, hpkt ▸ hj⟩

/-! ### Two-Round Local Extraction -/

/-- Run a single process `p` deterministically from initial proposal `v` through `t` ticks without
receiving any messages. -/
@[expose] def round1Local {P V S M : Type*} (π : TaskProtocol P V S M) (p : P) (v : V) :
    ℕ → S × List (TimedPacket P M) × List V
  | 0 => (π.init p v, [], [])
  | t + 1 =>
    let (st, pkts, decs) := round1Local π p v t
    let out := π.onTick p t st
    (out.nextState, pkts ++ mkTimedPackets p t out.outgoing,
      decs ++ match out.decideVal with | none => [] | some w => [w])

/-- One-step recursion equation for `round1Local`. -/
theorem round1Local_succ {P V S M : Type*} (π : TaskProtocol P V S M) (p : P) (v : V) (t : ℕ) :
    round1Local π p v (t + 1) =
      let (st, pkts, decs) := round1Local π p v t
      let out := π.onTick p t st
      (out.nextState, pkts ++ mkTimedPackets p t out.outgoing,
        decs ++ match out.decideVal with | none => [] | some w => [w]) := rfl

/-- Run a single process `p` deterministically through a sequence of packet deliveries at `t`. -/
@[expose] def recvListLocal {P V S M : Type*} (π : TaskProtocol P V S M) (p : P) (t : ℕ) :
    S × List (TimedPacket P M) × List V → List (TimedPacket P M) →
      S × List (TimedPacket P M) × List V
  | acc, [] => acc
  | (st, pkts, decs), pkt :: rest =>
    let out := π.onRecv p t pkt.pkt.src pkt.pkt.body st
    recvListLocal π p t
      (out.nextState, pkts ++ mkTimedPackets p t out.outgoing,
        decs ++ match out.decideVal with | none => [] | some w => [w]) rest

/-- Run a single process `p` deterministically through ticks at `start, ..., start + k - 1`. -/
@[expose] def tickRangeLocal {P V S M : Type*} (π : TaskProtocol P V S M) (p : P) (start : ℕ) :
    ℕ → S × List (TimedPacket P M) × List V → S × List (TimedPacket P M) × List V
  | 0, acc => acc
  | k + 1, acc =>
    let (st, pkts, decs) := tickRangeLocal π p start k acc
    let out := π.onTick p (start + k) st
    (out.nextState, pkts ++ mkTimedPackets p (start + k) out.outgoing,
      decs ++ match out.decideVal with | none => [] | some w => [w])

/-- Base equation for `tickRangeLocal`. -/
theorem tickRangeLocal_zero {P V S M : Type*} (π : TaskProtocol P V S M) (p : P)
    (start : ℕ) (acc : S × List (TimedPacket P M) × List V) :
    tickRangeLocal π p start 0 acc = acc := rfl

/-- Step equation for `tickRangeLocal`. -/
theorem tickRangeLocal_succ {P V S M : Type*} (π : TaskProtocol P V S M) (p : P)
    (start k : ℕ) (acc : S × List (TimedPacket P M) × List V) :
    tickRangeLocal π p start (k + 1) acc =
      let (st, pkts, decs) := tickRangeLocal π p start k acc
      let out := π.onTick p (start + k) st
      (out.nextState, pkts ++ mkTimedPackets p (start + k) out.outgoing,
        decs ++ match out.decideVal with | none => [] | some w => [w]) := rfl

private theorem eFaultySync_no_deliver_of_not_mul {P V S M : Type*} [DecidableEq P]
    {π : TaskProtocol P V S M} {Δ : ℕ} {E : Finset P} {r : TaskRun P V}
    (hsync : r.IsEFaultySync π Δ E) {t : ℕ} (hnot : ¬ ∃ k, t = (k + 1) * Δ) :
    ∀ id, .deliver id ∉ r.events t := by
  intro id hm
  obtain ⟨_, _, ht⟩ := hsync.deliver_exact_round t id hm
  exact hnot ⟨_, ht⟩

/-- Stepping a delivery-free action list containing exactly one `tick p` updates `p`'s local triple
`(proc p, sentBy p, decsBy p)` by applying `onTick p t` once. -/
theorem stepList_tick_only_proc {P V S M : Type*} [DecidableEq P]
    (π : TaskProtocol P V S M) (t : ℕ) (p : P)
    {s : TaskState P S M V} {acts : List (TaskAction P)}
    (hnod : ∀ id, .deliver id ∉ acts)
    (hcnt : acts.count (.tick p) = 1) :
    let s' := π.stepList t s acts
    let out := π.onTick p t (s.proc p)
    s'.proc p = out.nextState ∧
    (sentBy s'.sent p).map Prod.snd =
      (sentBy s.sent p).map Prod.snd ++ mkTimedPackets p t out.outgoing ∧
    decsBy s'.decisions p = decsBy s.decisions p ++
      match out.decideVal with | none => [] | some w => [w] := by
  induction acts generalizing s with
  | nil => simp at hcnt
  | cons a rest ih =>
    cases a with
    | deliver id => exact False.elim (hnod id List.mem_cons_self)
    | crash _ =>
      have hcnt' : rest.count (.tick p) = 1 := by simpa [List.count_cons] using hcnt
      exact ih (fun id hm => hnod id (List.mem_cons_of_mem _ hm)) hcnt'
    | tick q =>
      by_cases hqp : q = p
      · subst hqp
        have hzero : rest.count (.tick q) = 0 := by
          simp only [List.count_cons, beq_self_eq_true, ↓reduceIte] at hcnt; omega
        have hnotmem : .tick q ∉ rest := List.count_eq_zero.mp hzero
        have hkeep : ∀ (l : List (TaskAction P)) (u : TaskState P S M V),
            (∀ id, .deliver id ∉ l) → .tick q ∉ l →
            (π.stepList t u l).proc q = u.proc q ∧
            (sentBy (π.stepList t u l).sent q).map Prod.snd = (sentBy u.sent q).map Prod.snd ∧
            decsBy (π.stepList t u l).decisions q = decsBy u.decisions q := by
          intro l
          induction l with
          | nil => intro u _ _; exact ⟨rfl, rfl, rfl⟩
          | cons b bs ihb =>
            intro u hnd_b hnt_b
            cases b with
            | deliver id => exact False.elim (hnd_b id List.mem_cons_self)
            | crash _ =>
              exact ihb _ (fun id hm => hnd_b id (List.mem_cons_of_mem _ hm))
                (fun hm => hnt_b (List.mem_cons_of_mem _ hm))
            | tick r =>
              have hne : q ≠ r := fun h => hnt_b (h ▸ List.mem_cons_self)
              have h1 := ihb (π.stepAction t u (.tick r))
                (fun id hm => hnd_b id (List.mem_cons_of_mem _ hm))
                (fun hm => hnt_b (List.mem_cons_of_mem _ hm))
              refine ⟨?_, ?_, ?_⟩
              · rw [TaskProtocol.stepList_cons, h1.1, TaskProtocol.stepAction_tick,
                  TaskState.applyOut_proc]
                simp [hne]
              · rw [TaskProtocol.stepList_cons, h1.2.1, TaskProtocol.stepAction_tick,
                  sentBy_applyOut_ne _ hne]
              · rw [TaskProtocol.stepList_cons, h1.2.2, TaskProtocol.stepAction_tick,
                  decsBy_applyOut_ne _ hne]
        have hk := hkeep rest (π.stepAction t s (.tick q))
          (fun id hm => hnod id (List.mem_cons_of_mem _ hm)) hnotmem
        dsimp only []
        rw [TaskProtocol.stepList_cons, hk.1, hk.2.1, hk.2.2]
        exact ⟨by simp [TaskProtocol.stepAction_tick],
          sentBy_applyOut_self s q t _, decsBy_applyOut_self s q t _⟩
      · have hcnt' : rest.count (.tick p) = 1 := by
          have hne_tk : (TaskAction.tick q == TaskAction.tick p) = false := by simp [hqp]
          simp only [List.count_cons, hne_tk, Bool.false_eq_true, ↓reduceIte,
            Nat.add_zero] at hcnt
          exact hcnt
        have hih := ih (s := π.stepAction t s (.tick q))
          (fun id hm => hnod id (List.mem_cons_of_mem _ hm)) hcnt'
        have hne : p ≠ q := Ne.symm hqp
        have hp_eq : (π.stepAction t s (.tick q)).proc p = s.proc p := by
          simp [TaskProtocol.stepAction_tick, hne]
        have hs_eq : sentBy (π.stepAction t s (.tick q)).sent p = sentBy s.sent p :=
          sentBy_applyOut_ne s hne t _
        have hd_eq : decsBy (π.stepAction t s (.tick q)).decisions p = decsBy s.decisions p :=
          decsBy_applyOut_ne s hne t _
        dsimp only [] at hih ⊢
        rw [TaskProtocol.stepList_cons]
        rw [hp_eq, hs_eq, hd_eq] at hih
        exact hih

private theorem eFaultySync_round1 {P V S M : Type*} [DecidableEq P]
    {π : TaskProtocol P V S M} {Δ : ℕ} {E : Finset P} {r : TaskRun P V}
    (hsync : r.IsEFaultySync π Δ E) :
    (∀ p, p ∉ E →
      (r.stateBefore π Δ).proc p = (round1Local π p (r.inp p) Δ).1 ∧
      (sentBy (r.stateBefore π Δ).sent p).map Prod.snd = (round1Local π p (r.inp p) Δ).2.1 ∧
      decsBy (r.stateBefore π Δ).decisions p = (round1Local π p (r.inp p) Δ).2.2) ∧
    (∀ pkt ∈ (r.stateBefore π Δ).sent, pkt.pkt.src ∉ E ∧ pkt.sendTime < Δ) ∧
    (r.stateBefore π Δ).delivered = ∅ := by
  have hcorr : ∀ p, p ∈ r.Correct π ↔ p ∉ E := by
    intro p; rw [TaskRun.mem_correct_iff]; simp only [hsync.crashed_eq]
    exact ⟨fun h => h 0, fun hp _ => hp⟩
  have hgo : ∀ t, t ≤ Δ →
      (∀ p, p ∉ E →
        (r.stateBefore π t).proc p = (round1Local π p (r.inp p) t).1 ∧
        (sentBy (r.stateBefore π t).sent p).map Prod.snd = (round1Local π p (r.inp p) t).2.1 ∧
        decsBy (r.stateBefore π t).decisions p = (round1Local π p (r.inp p) t).2.2) ∧
      (∀ pkt ∈ (r.stateBefore π t).sent, pkt.pkt.src ∉ E ∧ pkt.sendTime < t) ∧
      (r.stateBefore π t).delivered = ∅ := by
    intro t
    induction t with
    | zero =>
      intro _
      exact ⟨fun _ _ => ⟨rfl, rfl, rfl⟩,
        by simp [TaskRun.stateBefore_zero], rfl⟩
    | succ k ih =>
      intro hkΔ
      obtain ⟨hloc, hpkts, hdel⟩ := ih (by omega)
      have hnod : ∀ id, .deliver id ∉ r.events k :=
        eFaultySync_no_deliver_of_not_mul hsync (by
          rintro ⟨m, hm⟩
          have : Δ ≤ (m + 1) * Δ := Nat.le_mul_of_pos_left Δ (Nat.succ_pos m)
          omega)
      refine ⟨fun p hpE => ?_, ?_, ?_⟩
      · have hcnt_le := hsync.valid.tick_nodup k p
        have hcnt_pos : 0 < (r.events k).count (.tick p) :=
          List.count_pos_iff.mpr (hsync.valid.tick_live k p ((hcorr p).mpr hpE))
        have hstep := stepList_tick_only_proc π k p (s := r.stateBefore π k) hnod (by omega)
        obtain ⟨hp1, hp2, hp3⟩ := hloc p hpE
        rw [TaskRun.stateBefore_succ]
        refine ⟨hstep.1.trans (by simp [round1Local, hp1]),
          hstep.2.1.trans (by simp [round1Local, hp1, hp2]),
          hstep.2.2.trans (by simp [round1Local, hp1, hp3])⟩
      · have hgo_acts : ∀ (acts : List (TaskAction P)) (u : TaskState P S M V),
            (∀ id, .deliver id ∉ acts) → (∀ p ∈ E, .tick p ∉ acts) →
            (∀ pkt ∈ u.sent, pkt.pkt.src ∉ E ∧ pkt.sendTime < k + 1) →
            ∀ pkt ∈ (π.stepList k u acts).sent, pkt.pkt.src ∉ E ∧ pkt.sendTime < k + 1 := by
          intro acts
          induction acts with
          | nil => intro u _ _ hu; exact hu
          | cons a rest iha =>
            intro u hnd hne hu
            apply iha _ (fun id hm => hnd id (List.mem_cons_of_mem _ hm))
              (fun p hp hm => hne p hp (List.mem_cons_of_mem _ hm))
            intro pkt hm
            cases a with
            | deliver id => exact False.elim (hnd id List.mem_cons_self)
            | crash _ => exact hu pkt hm
            | tick p =>
              rw [TaskProtocol.stepAction_tick, TaskState.applyOut_sent] at hm
              rcases List.mem_append.mp hm with h1 | h2
              · exact hu pkt h1
              · obtain ⟨_, _, rfl⟩ := List.mem_map.mp h2
                exact ⟨fun hpE => hne p hpE List.mem_cons_self, Nat.lt_succ_self k⟩
        exact hgo_acts (r.events k) (r.stateBefore π k) hnod
          (fun p hpE => hsync.no_step_faulty p hpE k)
          (fun pkt hm => ⟨(hpkts pkt hm).1, Nat.lt_succ_of_lt (hpkts pkt hm).2⟩)
      · have hgo_del : ∀ (acts : List (TaskAction P)) (u : TaskState P S M V),
            (∀ id, .deliver id ∉ acts) → (π.stepList k u acts).delivered = u.delivered := by
          intro acts
          induction acts with
          | nil => intro u _; rfl
          | cons a rest iha =>
            intro u hnd
            cases a with
            | deliver id => exact False.elim (hnd id List.mem_cons_self)
            | tick _ | crash _ =>
              exact iha _ (fun id hm => hnd id (List.mem_cons_of_mem _ hm))
        rw [TaskRun.stateBefore_succ, hgo_del (r.events k) _ hnod, hdel]
  exact hgo Δ (Nat.le_refl Δ)

private def extractDelivKeys {P S M V : Type*} [DecidableEq P]
    (s : TaskState P S M V) (p : P) (ds : List (TaskAction P)) : List (P × ℕ) :=
  ds.filterMap fun a =>
    match a with
    | .deliver id =>
      match s.sent[id]? with
      | some pkt =>
        if pkt.pkt.dest = p then
          (findIdIdx id (sentBy s.sent pkt.pkt.src)).map (fun j => (pkt.pkt.src, j))
        else none
      | none => none
    | _ => none

/-- Resolve a list of `(src, localIdx)` keys to their `TimedPacket`s in `sent`. -/
@[expose] def resolveKeyPkts {P M : Type*} [DecidableEq P]
    (sent : List (TimedPacket P M)) (keys : List (P × ℕ)) : List (TimedPacket P M) :=
  keys.filterMap fun sj => ((sentBy sent sj.1)[sj.2]?).map Prod.snd

/-- Characterization of `resolveKeyPkts` via `List.filterMap`. -/
theorem resolveKeyPkts_eq {P M : Type*} [DecidableEq P]
    (sent : List (TimedPacket P M)) (keys : List (P × ℕ)) :
    resolveKeyPkts sent keys =
      keys.filterMap fun sj => ((sentBy sent sj.1)[sj.2]?).map Prod.snd := rfl

/-- Resolve a list of `(src, localIdx)` keys to their global packet IDs in `sent`. -/
@[expose] def resolveKeyIds {P M : Type*} [DecidableEq P]
    (sent : List (TimedPacket P M)) (keys : List (P × ℕ)) : List ℕ :=
  keys.filterMap fun sj => ((sentBy sent sj.1)[sj.2]?).map Prod.fst

/-- Characterization of `resolveKeyIds` via `List.filterMap`. -/
theorem resolveKeyIds_eq {P M : Type*} [DecidableEq P]
    (sent : List (TimedPacket P M)) (keys : List (P × ℕ)) :
    resolveKeyIds sent keys =
      keys.filterMap fun sj => ((sentBy sent sj.1)[sj.2]?).map Prod.fst := rfl

private theorem stepList_delivCrash_local {P V S M : Type*} [DecidableEq P]
    (π : TaskProtocol P V S M) (t : ℕ) (p : P)
    {s : TaskState P S M V} {ds : List (TaskAction P)}
    (hen : π.ListEnabled t s ds)
    (hds : ∀ a ∈ ds, (∃ id, a = .deliver id) ∨ (∃ q, a = .crash q))
    (hpre_sent : ∀ id, .deliver id ∈ ds → ∃ pkt, s.sent[id]? = some pkt) :
    let s' := π.stepList t s ds
    let keys := extractDelivKeys s p ds
    let loc := recvListLocal π p t
      (s.proc p, (sentBy s.sent p).map Prod.snd, decsBy s.decisions p)
      (resolveKeyPkts s.sent keys)
    s'.proc p = loc.1 ∧
    (sentBy s'.sent p).map Prod.snd = loc.2.1 ∧
    decsBy s'.decisions p = loc.2.2 ∧
    keys.Nodup ∧
    (∀ sj ∈ keys, ∃ id pkt, (sentBy s.sent sj.1)[sj.2]? = some (id, pkt) ∧
      pkt.pkt.dest = p ∧ id ∉ s.delivered) := by
  have hgo : ∀ (l : List (TaskAction P)) (u : TaskState P S M V),
      s.sent <+: u.sent →
      s.delivered ⊆ u.delivered →
      π.ListEnabled t u l →
      (∀ a ∈ l, (∃ id, a = .deliver id) ∨ (∃ q, a = .crash q)) →
      (∀ id, .deliver id ∈ l → ∃ pkt, s.sent[id]? = some pkt) →
      let u' := π.stepList t u l
      let keys := extractDelivKeys s p l
      let loc := recvListLocal π p t
        (u.proc p, (sentBy u.sent p).map Prod.snd, decsBy u.decisions p)
        (resolveKeyPkts s.sent keys)
      u'.proc p = loc.1 ∧
      (sentBy u'.sent p).map Prod.snd = loc.2.1 ∧
      decsBy u'.decisions p = loc.2.2 ∧
      keys.Nodup ∧
      (∀ sj ∈ keys, ∃ id pkt, (sentBy s.sent sj.1)[sj.2]? = some (id, pkt) ∧
        pkt.pkt.dest = p ∧ id ∉ u.delivered) := by
    intro l
    induction l with
    | nil =>
      intro u _ _ _ _ _
      exact ⟨rfl, rfl, rfl, List.nodup_nil, fun _ h => by cases h⟩
    | cons a rest ih =>
      intro u hpre hsub hle hl hps
      rcases hl a List.mem_cons_self with ⟨id, rfl⟩ | ⟨q, rfl⟩
      · obtain ⟨pkt, hget_s⟩ := hps id List.mem_cons_self
        have hget_u : u.sent[id]? = some pkt := list_prefix_getElem?_eq_some hpre hget_s
        obtain ⟨pkt', hget_u', hnotd_u, _⟩ := hle.1
        rw [hget_u] at hget_u'; injection hget_u' with heq; subst heq
        set u1 := π.stepAction t u (.deliver id)
        have hu1_pre : s.sent <+: u1.sent := hpre.trans (π.stepAction_sent_prefix t u (.deliver id))
        have hu1_sub : s.delivered ⊆ u1.delivered :=
          hsub.trans (π.stepAction_delivered_subset t u (.deliver id))
        have hih := ih u1 hu1_pre hu1_sub hle.2
          (fun b hb => hl b (List.mem_cons_of_mem _ hb))
          (fun id' hm => hps id' (List.mem_cons_of_mem _ hm))
        have hstep_eq : u1 =
            ({ u with delivered := insert id u.delivered } : TaskState _ _ _ _).applyOut
              pkt.pkt.dest t
              (π.onRecv pkt.pkt.dest t pkt.pkt.src pkt.pkt.body (u.proc pkt.pkt.dest)) :=
          TaskProtocol.stepAction_deliver_some π hget_u
        by_cases hdest : pkt.pkt.dest = p
        · subst hdest
          obtain ⟨j, hj_idx, hj_get⟩ := findIdIdx_sentBy_eq hget_s
          have hkeys_cons : extractDelivKeys s pkt.pkt.dest (.deliver id :: rest) =
              (pkt.pkt.src, j) :: extractDelivKeys s pkt.pkt.dest rest := by
            simp [extractDelivKeys, hget_s, hj_idx]
          have hres_cons :
              resolveKeyPkts s.sent ((pkt.pkt.src, j) :: extractDelivKeys s pkt.pkt.dest rest) =
              pkt :: resolveKeyPkts s.sent (extractDelivKeys s pkt.pkt.dest rest) := by
            simp [resolveKeyPkts, hj_get]
          have hu1_proc : u1.proc pkt.pkt.dest =
              (π.onRecv pkt.pkt.dest t pkt.pkt.src pkt.pkt.body
                (u.proc pkt.pkt.dest)).nextState := by
            rw [hstep_eq]; simp
          have hu1_sent : (sentBy u1.sent pkt.pkt.dest).map Prod.snd =
              (sentBy u.sent pkt.pkt.dest).map Prod.snd ++
                mkTimedPackets pkt.pkt.dest t
                  (π.onRecv pkt.pkt.dest t pkt.pkt.src pkt.pkt.body
                    (u.proc pkt.pkt.dest)).outgoing := by
            rw [hstep_eq]; exact sentBy_applyOut_self _ _ _ _
          have hu1_dec : decsBy u1.decisions pkt.pkt.dest =
              decsBy u.decisions pkt.pkt.dest ++
                match (π.onRecv pkt.pkt.dest t pkt.pkt.src pkt.pkt.body
                    (u.proc pkt.pkt.dest)).decideVal with
                | none => [] | some w => [w] := by
            rw [hstep_eq]; exact decsBy_applyOut_self _ _ _ _
          dsimp only []
          rw [TaskProtocol.stepList_cons, hkeys_cons, hres_cons]
          refine ⟨by rw [hih.1, hu1_proc, hu1_sent, hu1_dec]; rfl,
            by rw [hih.2.1, hu1_proc, hu1_sent, hu1_dec]; rfl,
            by rw [hih.2.2.1, hu1_proc, hu1_sent, hu1_dec]; rfl, ?_, ?_⟩
          · rw [List.nodup_cons]
            refine ⟨fun hmem => ?_, hih.2.2.2.1⟩
            obtain ⟨id', pkt', hget', _, hnotd_u1⟩ := hih.2.2.2.2 _ hmem
            rw [hj_get] at hget'
            injection hget' with heq'
            injection heq' with hid_eq _
            subst hid_eq
            apply hnotd_u1
            rw [hstep_eq]; exact Finset.mem_insert_self _ _
          · intro sj hsj
            rcases List.mem_cons.mp hsj with rfl | hrest
            · exact ⟨id, pkt, hj_get, rfl, hnotd_u⟩
            · obtain ⟨id', pkt', hg', hd', hnd'⟩ := hih.2.2.2.2 sj hrest
              exact ⟨id', pkt', hg', hd', fun hm =>
                hnd' (by rw [hstep_eq]; exact Finset.mem_insert_of_mem hm)⟩
        · have hkeys_cons :
              extractDelivKeys s p (.deliver id :: rest) = extractDelivKeys s p rest := by
            simp [extractDelivKeys, hget_s, hdest]
          have hne : p ≠ pkt.pkt.dest := Ne.symm hdest
          have hu1_proc : u1.proc p = u.proc p := by rw [hstep_eq]; simp [hne]
          have hu1_sent : sentBy u1.sent p = sentBy u.sent p := by
            rw [hstep_eq]; exact sentBy_applyOut_ne _ hne _ _
          have hu1_dec : decsBy u1.decisions p = decsBy u.decisions p := by
            rw [hstep_eq]; exact decsBy_applyOut_ne _ hne _ _
          dsimp only []
          rw [TaskProtocol.stepList_cons, hkeys_cons]
          refine ⟨by rw [hih.1, hu1_proc, hu1_sent, hu1_dec],
            by rw [hih.2.1, hu1_proc, hu1_sent, hu1_dec],
            by rw [hih.2.2.1, hu1_proc, hu1_sent, hu1_dec],
            hih.2.2.2.1, fun sj hsj => ?_⟩
          obtain ⟨id', pkt', hg', hd', hnd'⟩ := hih.2.2.2.2 sj hsj
          exact ⟨id', pkt', hg', hd', fun hm =>
            hnd' (by rw [hstep_eq]; exact Finset.mem_insert_of_mem hm)⟩
      · have hkeys_cons : extractDelivKeys s p (.crash q :: rest) = extractDelivKeys s p rest := by
          simp [extractDelivKeys]
        have hih := ih (π.stepAction t u (.crash q)) hpre hsub hle.2
          (fun b hb => hl b (List.mem_cons_of_mem _ hb))
          (fun id' hm => hps id' (List.mem_cons_of_mem _ hm))
        dsimp only []
        rw [TaskProtocol.stepList_cons, hkeys_cons]
        exact hih
  exact hgo ds s (List.prefix_refl _) (Finset.Subset.refl _) hen hds hpre_sent

/-- Replaying `resolveKeyIds s.sent keys` at process `p` matches `recvListLocal`, leaves all other
processes untouched, and updates `delivered` by inserting the resolved IDs. -/
theorem replayKeys_at_proc {P V S M : Type*} [DecidableEq P]
    (π : TaskProtocol P V S M) (t : ℕ) (p : P) (s : TaskState P S M V)
    (keys : List (P × ℕ)) (hnd : keys.Nodup) (hnotc : p ∉ s.crashed)
    (hok : ∀ sj ∈ keys, ∃ id pkt, (sentBy s.sent sj.1)[sj.2]? = some (id, pkt) ∧
      pkt.pkt.dest = p ∧ id ∉ s.delivered) :
    let ids := resolveKeyIds s.sent keys
    let s' := π.stepList t s (ids.map TaskAction.deliver)
    let loc := recvListLocal π p t
      (s.proc p, (sentBy s.sent p).map Prod.snd, decsBy s.decisions p)
      (resolveKeyPkts s.sent keys)
    π.ListEnabled t s (ids.map TaskAction.deliver) ∧
    s'.proc p = loc.1 ∧
    (sentBy s'.sent p).map Prod.snd = loc.2.1 ∧
    decsBy s'.decisions p = loc.2.2 ∧
    (∀ q, q ≠ p → s'.proc q = s.proc q ∧ sentBy s'.sent q = sentBy s.sent q ∧
      decsBy s'.decisions q = decsBy s.decisions q) ∧
    s'.crashed = s.crashed ∧
    (∀ id, id ∈ s'.delivered ↔ id ∈ s.delivered ∨ id ∈ ids) := by
  have hgo : ∀ (ks : List (P × ℕ)) (u : TaskState P S M V),
      ks.Nodup → s.sent <+: u.sent → p ∉ u.crashed →
      (∀ sj ∈ ks, ∃ id pkt, (sentBy s.sent sj.1)[sj.2]? = some (id, pkt) ∧
        pkt.pkt.dest = p ∧ id ∉ u.delivered) →
      let ids := resolveKeyIds s.sent ks
      let u' := π.stepList t u (ids.map TaskAction.deliver)
      let loc := recvListLocal π p t
        (u.proc p, (sentBy u.sent p).map Prod.snd, decsBy u.decisions p)
        (resolveKeyPkts s.sent ks)
      π.ListEnabled t u (ids.map TaskAction.deliver) ∧
      u'.proc p = loc.1 ∧
      (sentBy u'.sent p).map Prod.snd = loc.2.1 ∧
      decsBy u'.decisions p = loc.2.2 ∧
      (∀ q, q ≠ p → u'.proc q = u.proc q ∧ sentBy u'.sent q = sentBy u.sent q ∧
        decsBy u'.decisions q = decsBy u.decisions q) ∧
      u'.crashed = u.crashed ∧
      (∀ id, id ∈ u'.delivered ↔ id ∈ u.delivered ∨ id ∈ ids) := by
    intro ks
    induction ks with
    | nil =>
      intro u _ _ _ _
      exact ⟨trivial, rfl, rfl, rfl, fun _ _ => ⟨rfl, rfl, rfl⟩, rfl,
        by simp [resolveKeyIds, TaskProtocol.stepList_nil]⟩
    | cons sj rest ih =>
      intro u hnd_k hpre hnc hok_k
      rw [List.nodup_cons] at hnd_k
      obtain ⟨id, pkt, hby, hdest, hnotd⟩ := hok_k sj List.mem_cons_self
      obtain ⟨hget_s, hsrc_eq⟩ := sentBy_getElem?_spec hby
      have hget_u : u.sent[id]? = some pkt := list_prefix_getElem?_eq_some hpre hget_s
      have hids_cons : resolveKeyIds s.sent (sj :: rest) = id :: resolveKeyIds s.sent rest := by
        simp [resolveKeyIds, hby]
      have hpkts_cons : resolveKeyPkts s.sent (sj :: rest) = pkt :: resolveKeyPkts s.sent rest := by
        simp [resolveKeyPkts, hby]
      have ha_en : u.ActionEnabled (.deliver id) := ⟨pkt, hget_u, hnotd, hdest.symm ▸ hnc⟩
      set u1 := π.stepAction t u (.deliver id)
      have hstep_eq : u1 =
          ({ u with delivered := insert id u.delivered } : TaskState _ _ _ _).applyOut
            p t (π.onRecv p t pkt.pkt.src pkt.pkt.body (u.proc p)) := by
        simp only [u1, TaskProtocol.stepAction_deliver_some π hget_u, hdest]
      have hok_rest : ∀ sj' ∈ rest, ∃ id' pkt', (sentBy s.sent sj'.1)[sj'.2]? = some (id', pkt') ∧
          pkt'.pkt.dest = p ∧ id' ∉ u1.delivered := by
        intro sj' hsj'
        obtain ⟨id', pkt', hby', hdest', hnotd'⟩ := hok_k sj' (List.mem_cons_of_mem sj hsj')
        refine ⟨id', pkt', hby', hdest', ?_⟩
        rw [hstep_eq, TaskState.applyOut_delivered, Finset.mem_insert]
        rintro (rfl | hm)
        · have hsp' := sentBy_getElem?_spec hby'
          rw [hget_s] at hsp'
          have hpkt_eq : pkt' = pkt := Option.some.inj hsp'.1.symm
          have hsrc' : sj'.1 = sj.1 := by rw [← hsp'.2, hpkt_eq, hsrc_eq]
          cases sj; cases sj'; dsimp only at hsrc'
          subst hsrc'
          have hj_eq := sentBy_id_inj hby' hby
          subst hj_eq
          exact hnd_k.1 hsj'
        · exact hnotd' hm
      have hih := ih u1 hnd_k.2 (hpre.trans (π.stepAction_sent_prefix t u (.deliver id)))
        (by rw [hstep_eq]; exact hnc) hok_rest
      have hu1_proc : u1.proc p = (π.onRecv p t pkt.pkt.src pkt.pkt.body (u.proc p)).nextState := by
        rw [hstep_eq]; simp
      have hu1_sent : (sentBy u1.sent p).map Prod.snd =
          (sentBy u.sent p).map Prod.snd ++
            mkTimedPackets p t (π.onRecv p t pkt.pkt.src pkt.pkt.body (u.proc p)).outgoing := by
        rw [hstep_eq]; exact sentBy_applyOut_self _ _ _ _
      have hu1_dec : decsBy u1.decisions p =
          decsBy u.decisions p ++
            match (π.onRecv p t pkt.pkt.src pkt.pkt.body (u.proc p)).decideVal with
            | none => [] | some w => [w] := by
        rw [hstep_eq]; exact decsBy_applyOut_self _ _ _ _
      dsimp only []
      rw [hids_cons, hpkts_cons, List.map_cons, TaskProtocol.stepList_cons]
      refine ⟨⟨ha_en, hih.1⟩,
        by rw [hih.2.1, hu1_proc, hu1_sent, hu1_dec]; rfl,
        by rw [hih.2.2.1, hu1_proc, hu1_sent, hu1_dec]; rfl,
        by rw [hih.2.2.2.1, hu1_proc, hu1_sent, hu1_dec]; rfl,
        fun q hne => ?_,
        hih.2.2.2.2.2.1.trans (by rw [hstep_eq]; rfl),
        fun x => ?_⟩
      · have hq := hih.2.2.2.2.1 q hne
        refine ⟨hq.1.trans (by rw [hstep_eq]; simp [hne]),
          hq.2.1.trans (by rw [hstep_eq]; exact sentBy_applyOut_ne _ hne _ _),
          hq.2.2.trans (by rw [hstep_eq]; exact decsBy_applyOut_ne _ hne _ _)⟩
      · rw [hih.2.2.2.2.2.2 x, hstep_eq, TaskState.applyOut_delivered,
          Finset.mem_insert, List.mem_cons]
        constructor
        · rintro ((rfl | hm) | hm)
          · exact Or.inr (Or.inl rfl)
          · exact Or.inl hm
          · exact Or.inr (Or.inr hm)
        · rintro (hm | (rfl | hm))
          · exact Or.inl (Or.inr hm)
          · exact Or.inl (Or.inl rfl)
          · exact Or.inr hm
  exact hgo keys s hnd (List.prefix_refl _) hnotc hok

/-- Replaying disjoint-destination key lists across a `Nodup` list `qs` matches `recvListLocal` on
every `q ∈ qs` and leaves every process outside `qs` untouched. -/
theorem replayKeys_over_list {P V S M : Type*} [DecidableEq P]
    (π : TaskProtocol P V S M) (t : ℕ) (s : TaskState P S M V)
    (qs : List P) (keys : P → List (P × ℕ))
    (hnd_qs : qs.Nodup)
    (hnotc : ∀ q ∈ qs, q ∉ s.crashed)
    (hnd_k : ∀ q ∈ qs, (keys q).Nodup)
    (hok : ∀ q ∈ qs, ∀ sj ∈ keys q, ∃ id pkt, (sentBy s.sent sj.1)[sj.2]? = some (id, pkt) ∧
      pkt.pkt.dest = q ∧ id ∉ s.delivered) :
    let acts := qs.flatMap fun q => (resolveKeyIds s.sent (keys q)).map TaskAction.deliver
    let s' := π.stepList t s acts
    π.ListEnabled t s acts ∧
    (∀ q ∈ qs,
      let loc := recvListLocal π q t
        (s.proc q, (sentBy s.sent q).map Prod.snd, decsBy s.decisions q)
        (resolveKeyPkts s.sent (keys q))
      s'.proc q = loc.1 ∧ (sentBy s'.sent q).map Prod.snd = loc.2.1 ∧
      decsBy s'.decisions q = loc.2.2) ∧
    (∀ r, r ∉ qs → s'.proc r = s.proc r ∧ sentBy s'.sent r = sentBy s.sent r ∧
      decsBy s'.decisions r = decsBy s.decisions r) ∧
    s'.crashed = s.crashed ∧
    (∀ id, id ∈ s'.delivered ↔
      id ∈ s.delivered ∨ ∃ q ∈ qs, id ∈ resolveKeyIds s.sent (keys q)) := by
  have hgo : ∀ (l : List P) (u : TaskState P S M V),
      l.Nodup → s.sent <+: u.sent →
      (∀ q ∈ l, q ∉ u.crashed) →
      (∀ q ∈ l, (keys q).Nodup) →
      (∀ q ∈ l, ∀ sj ∈ keys q, ∃ id pkt, (sentBy s.sent sj.1)[sj.2]? = some (id, pkt) ∧
        pkt.pkt.dest = q ∧ id ∉ u.delivered) →
      let acts := l.flatMap fun q => (resolveKeyIds s.sent (keys q)).map TaskAction.deliver
      let u' := π.stepList t u acts
      π.ListEnabled t u acts ∧
      (∀ q ∈ l,
        let loc := recvListLocal π q t
          (u.proc q, (sentBy u.sent q).map Prod.snd, decsBy u.decisions q)
          (resolveKeyPkts s.sent (keys q))
        u'.proc q = loc.1 ∧ (sentBy u'.sent q).map Prod.snd = loc.2.1 ∧
        decsBy u'.decisions q = loc.2.2) ∧
      (∀ r, r ∉ l → u'.proc r = u.proc r ∧ sentBy u'.sent r = sentBy u.sent r ∧
        decsBy u'.decisions r = decsBy u.decisions r) ∧
      u'.crashed = u.crashed ∧
      (∀ id, id ∈ u'.delivered ↔
        id ∈ u.delivered ∨ ∃ q ∈ l, id ∈ resolveKeyIds s.sent (keys q)) := by
    intro l
    induction l with
    | nil =>
      intro u _ _ _ _ _
      exact ⟨trivial, fun _ h => (by cases h), fun _ _ => ⟨rfl, rfl, rfl⟩, rfl,
        by simp [TaskProtocol.stepList_nil]⟩
    | cons q rest ih =>
      intro u hnd_l hpre hnc hndk hokl
      rw [List.nodup_cons] at hnd_l
      have hids_eq : resolveKeyIds s.sent (keys q) = resolveKeyIds u.sent (keys q) := by
        apply list_filterMap_congr; intro sj hsj
        obtain ⟨_, _, hby, _, _⟩ := hokl q List.mem_cons_self sj hsj
        rw [hby, sentBy_prefix_getElem? hpre sj.1 hby]
      have hpkts_eq : resolveKeyPkts s.sent (keys q) = resolveKeyPkts u.sent (keys q) := by
        apply list_filterMap_congr; intro sj hsj
        obtain ⟨_, _, hby, _, _⟩ := hokl q List.mem_cons_self sj hsj
        rw [hby, sentBy_prefix_getElem? hpre sj.1 hby]
      have hq_rep := replayKeys_at_proc π t q u (keys q) (hndk q List.mem_cons_self)
        (hnc q List.mem_cons_self) (fun sj hsj => by
          obtain ⟨id, pkt, hby, hdest, hnotd⟩ := hokl q List.mem_cons_self sj hsj
          exact ⟨id, pkt, sentBy_prefix_getElem? hpre sj.1 hby, hdest, hnotd⟩)
      rw [← hids_eq, ← hpkts_eq] at hq_rep
      set u1 := π.stepList t u ((resolveKeyIds s.sent (keys q)).map TaskAction.deliver)
      have hok_rest : ∀ q' ∈ rest, ∀ sj ∈ keys q', ∃ id pkt,
          (sentBy s.sent sj.1)[sj.2]? = some (id, pkt) ∧ pkt.pkt.dest = q' ∧ id ∉ u1.delivered := by
        intro q' hq' sj hsj
        obtain ⟨id, pkt, hby, hdest, hnotd⟩ := hokl q' (List.mem_cons_of_mem q hq') sj hsj
        refine ⟨id, pkt, hby, hdest, ?_⟩
        rw [hq_rep.2.2.2.2.2.2 id]
        rintro (hm | hm)
        · exact hnotd hm
        · rw [resolveKeyIds, List.mem_filterMap] at hm
          obtain ⟨sj0, hsj0, hmap0⟩ := hm
          obtain ⟨id0, pkt0, hby0, hdest0, _⟩ := hokl q List.mem_cons_self sj0 hsj0
          rw [hby0] at hmap0
          simp only [Option.map_some, Option.some.injEq] at hmap0
          subst hmap0
          have hs1 := (sentBy_getElem?_spec hby).1
          have hs0 := (sentBy_getElem?_spec hby0).1
          rw [hs0] at hs1
          have hpkt_eq : pkt0 = pkt := Option.some.inj hs1
          have hq_eq : q = q' := by rw [← hdest0, hpkt_eq, hdest]
          exact hnd_l.1 (hq_eq ▸ hq')
      have hih := ih u1 hnd_l.2 (hpre.trans (π.stepList_sent_prefix t u _))
        (fun q' hq' => hq_rep.2.2.2.2.2.1 ▸ hnc q' (List.mem_cons_of_mem q hq'))
        (fun q' hq' => hndk q' (List.mem_cons_of_mem q hq')) hok_rest
      dsimp only []
      rw [List.flatMap_cons, TaskProtocol.listEnabled_append, TaskProtocol.stepList_append]
      refine ⟨⟨hq_rep.1, hih.1⟩, ?_, ?_, hih.2.2.2.1.trans hq_rep.2.2.2.2.2.1, ?_⟩
      · intro r hr
        rcases List.mem_cons.mp hr with rfl | hr'
        · obtain ⟨hp', hs', hd'⟩ := hih.2.2.1 r hnd_l.1
          exact ⟨hp'.trans hq_rep.2.1, by rw [hs']; exact hq_rep.2.2.1, hd'.trans hq_rep.2.2.2.1⟩
        · have hne : r ≠ q := fun h => hnd_l.1 (h ▸ hr')
          obtain ⟨hpq, hsq, hdq⟩ := hq_rep.2.2.2.2.1 r hne
          have hr_ih := hih.2.1 r hr'
          rw [hpq, hsq, hdq] at hr_ih
          exact hr_ih
      · intro r hr
        have hne : r ≠ q := fun h => hr (h ▸ List.mem_cons_self)
        have hr_not : r ∉ rest := fun h => hr (List.mem_cons_of_mem q h)
        obtain ⟨h1, h2, h3⟩ := hih.2.2.1 r hr_not
        obtain ⟨h1', h2', h3'⟩ := hq_rep.2.2.2.2.1 r hne
        exact ⟨h1.trans h1', h2.trans h2', h3.trans h3'⟩
      · intro id
        rw [hih.2.2.2.2 id, hq_rep.2.2.2.2.2.2 id]
        constructor
        · rintro ((hm | hm) | ⟨q', hq', hm⟩)
          · exact Or.inl hm
          · exact Or.inr ⟨q, List.mem_cons_self, hm⟩
          · exact Or.inr ⟨q', List.mem_cons_of_mem q hq', hm⟩
        · rintro (hm | ⟨q', hq', hm⟩)
          · exact Or.inl (Or.inl hm)
          · rcases List.mem_cons.mp hq' with rfl | hq''
            · exact Or.inl (Or.inr hm)
            · exact Or.inr ⟨q', hq'', hm⟩
  exact hgo qs s hnd_qs (List.prefix_refl _) hnotc hnd_k hok

/-- Complete two-round local extraction summary of an `E`-faulty synchronous run `r`. -/
theorem eFaultySync_twoRound_summary {P V S M : Type*} [DecidableEq P]
    {π : TaskProtocol P V S M} {Δ : ℕ} (hΔ : 0 < Δ) {E : Finset P} {r : TaskRun P V}
    (hsync : r.IsEFaultySync π Δ E) :
    ∃ (keys1 keys2 : P → List (P × ℕ)),
      (∀ p, p ∉ E →
        (keys1 p).Nodup ∧
        (∀ sj ∈ keys1 p, sj.1 ∉ E ∧
          ∃ pkt, (round1Local π sj.1 (r.inp sj.1) Δ).2.1[sj.2]? = some pkt ∧
            pkt.pkt.dest = p ∧ pkt.sendTime < Δ)) ∧
      (∀ p, p ∉ E →
        let loc1 := round1Local π p (r.inp p) Δ
        let locR := recvListLocal π p Δ loc1 ((keys1 p).filterMap fun sj =>
          (round1Local π sj.1 (r.inp sj.1) Δ).2.1[sj.2]?)
        let loc2 := tickRangeLocal π p Δ Δ locR
        (r.stateBefore π (2 * Δ)).proc p = loc2.1 ∧
        (sentBy (r.stateBefore π (2 * Δ)).sent p).map Prod.snd = loc2.2.1 ∧
        decsBy (r.stateBefore π (2 * Δ)).decisions p = loc2.2.2) ∧
      (∀ p, p ∉ E →
        (keys2 p).Nodup ∧
        (∀ sj ∈ keys2 p, sj.1 ∉ E ∧
          ∃ id pkt, (sentBy (r.stateBefore π (2 * Δ)).sent sj.1)[sj.2]? = some (id, pkt) ∧
            pkt.pkt.dest = p ∧ Δ ≤ pkt.sendTime ∧ pkt.sendTime < 2 * Δ) ∧
        (let loc2 := ((r.stateBefore π (2 * Δ)).proc p,
            (sentBy (r.stateBefore π (2 * Δ)).sent p).map Prod.snd,
            decsBy (r.stateBefore π (2 * Δ)).decisions p)
         let loc2R := recvListLocal π p (2 * Δ) loc2
            (resolveKeyPkts (r.stateBefore π (2 * Δ)).sent (keys2 p))
         let out2 := π.onTick p (2 * Δ) loc2R.1
         decsBy (r.stateAfter π (2 * Δ)).decisions p =
            loc2R.2.2 ++ match out2.decideVal with | none => [] | some w => [w])) := by
  have hcorr : ∀ p, p ∈ r.Correct π ↔ p ∉ E := by
    intro p; rw [TaskRun.mem_correct_iff]; simp only [hsync.crashed_eq]
    exact ⟨fun h => h 0, fun hp _ => hp⟩
  obtain ⟨hr1_loc, hr1_pkts, _⟩ := eFaultySync_round1 hsync
  obtain ⟨ds1, ts1, hds1, hts1, hev1⟩ := hsync.deliver_before_tick Δ
  obtain ⟨ds2, ts2, hds2, hts2, hev2⟩ := hsync.deliver_before_tick (2 * Δ)
  let keys1 : P → List (P × ℕ) := fun p => extractDelivKeys (r.stateBefore π Δ) p ds1
  let keys2 : P → List (P × ℕ) := fun p => extractDelivKeys (r.stateBefore π (2 * Δ)) p ds2
  have hpre1 : ∀ id, .deliver id ∈ ds1 → ∃ pkt, (r.stateBefore π Δ).sent[id]? = some pkt := by
    intro id hm
    obtain ⟨pkt, hg, _⟩ := hsync.deliver_exact_round Δ id (hev1 ▸ List.mem_append_left ts1 hm)
    exact ⟨pkt, hg⟩
  have hpre2 : ∀ id, .deliver id ∈ ds2 →
      ∃ pkt, (r.stateBefore π (2 * Δ)).sent[id]? = some pkt := by
    intro id hm
    obtain ⟨pkt, hg, _⟩ := hsync.deliver_exact_round (2 * Δ) id (hev2 ▸ List.mem_append_left ts2 hm)
    exact ⟨pkt, hg⟩
  have hen1 := (TaskProtocol.listEnabled_append (π := π)).mp (hev1 ▸ hsync.valid.enabled Δ)
  have hen2 := (TaskProtocol.listEnabled_append (π := π)).mp (hev2 ▸ hsync.valid.enabled (2 * Δ))
  have hts_nodeliv : ∀ (ts : List (TaskAction P)), (∀ a ∈ ts, ∃ q, a = .tick q) →
      ∀ id, .deliver id ∉ ts := by
    intro ts hts id hm; obtain ⟨_, h⟩ := hts _ hm; cases h
  have hts1_cnt : ∀ p, p ∉ E → ts1.count (.tick p) = 1 := by
    intro p hpE
    have hle := hsync.valid.tick_nodup Δ p
    have hpos : 0 < (r.events Δ).count (.tick p) :=
      List.count_pos_iff.mpr (hsync.valid.tick_live Δ p ((hcorr p).mpr hpE))
    rw [hev1, List.count_append] at hle hpos
    have hd0 : ds1.count (.tick p) = 0 := by
      rw [List.count_eq_zero]; intro hm
      rcases hds1 _ hm with ⟨_, h⟩ | ⟨_, h⟩ <;> cases h
    omega
  have hts2_cnt : ∀ p, p ∉ E → ts2.count (.tick p) = 1 := by
    intro p hpE
    have hle := hsync.valid.tick_nodup (2 * Δ) p
    have hpos : 0 < (r.events (2 * Δ)).count (.tick p) :=
      List.count_pos_iff.mpr (hsync.valid.tick_live (2 * Δ) p ((hcorr p).mpr hpE))
    rw [hev2, List.count_append] at hle hpos
    have hd0 : ds2.count (.tick p) = 0 := by
      rw [List.count_eq_zero]; intro hm
      rcases hds2 _ hm with ⟨_, h⟩ | ⟨_, h⟩ <;> cases h
    omega
  have hkeys1_ok : ∀ p, p ∉ E →
      (keys1 p).Nodup ∧
      (∀ sj ∈ keys1 p, sj.1 ∉ E ∧
        ∃ pkt, (round1Local π sj.1 (r.inp sj.1) Δ).2.1[sj.2]? = some pkt ∧
          pkt.pkt.dest = p ∧ pkt.sendTime < Δ) ∧
      resolveKeyPkts (r.stateBefore π Δ).sent (keys1 p) =
        ((keys1 p).filterMap fun sj => (round1Local π sj.1 (r.inp sj.1) Δ).2.1[sj.2]?) := by
    intro p _
    have hloc1 := stepList_delivCrash_local π Δ p hen1.1 hds1 hpre1
    refine ⟨hloc1.2.2.2.1, ?_, ?_⟩
    · intro sj hsj
      obtain ⟨_, pkt, hby, hdest, _⟩ := hloc1.2.2.2.2 sj hsj
      obtain ⟨hget, hsrc⟩ := sentBy_getElem?_spec hby
      have hsrcE : sj.1 ∉ E := hsrc ▸ (hr1_pkts pkt (List.mem_of_getElem? hget)).1
      have hst : pkt.sendTime < Δ := (hr1_pkts pkt (List.mem_of_getElem? hget)).2
      have hmap : ((sentBy (r.stateBefore π Δ).sent sj.1).map Prod.snd)[sj.2]? = some pkt := by
        simp [List.getElem?_map, hby]
      rw [(hr1_loc sj.1 hsrcE).2.1] at hmap
      exact ⟨hsrcE, pkt, hmap, hdest, hst⟩
    · apply list_filterMap_congr; intro sj hsj
      obtain ⟨_, _, hby, _, _⟩ := hloc1.2.2.2.2 sj hsj
      obtain ⟨hget, hsrc⟩ := sentBy_getElem?_spec hby
      have hsrcE : sj.1 ∉ E := hsrc ▸ (hr1_pkts _ (List.mem_of_getElem? hget)).1
      rw [← (hr1_loc sj.1 hsrcE).2.1, List.getElem?_map, hby]
  have hr2_go : ∀ m, m + 1 ≤ Δ → ∀ p, p ∉ E →
      let loc1 := round1Local π p (r.inp p) Δ
      let locR := recvListLocal π p Δ loc1 ((keys1 p).filterMap fun sj =>
        (round1Local π sj.1 (r.inp sj.1) Δ).2.1[sj.2]?)
      let locM := tickRangeLocal π p Δ (m + 1) locR
      (r.stateBefore π (Δ + (m + 1))).proc p = locM.1 ∧
      (sentBy (r.stateBefore π (Δ + (m + 1))).sent p).map Prod.snd = locM.2.1 ∧
      decsBy (r.stateBefore π (Δ + (m + 1))).decisions p = locM.2.2 := by
    intro m
    induction m with
    | zero =>
      intro _ p hpE
      have hloc1 := stepList_delivCrash_local π Δ p hen1.1 hds1 hpre1
      have htk1 := stepList_tick_only_proc π Δ p (s := π.stepList Δ (r.stateBefore π Δ) ds1)
        (hts_nodeliv ts1 hts1) (hts1_cnt p hpE)
      obtain ⟨hp1, hs1, hd1⟩ := hr1_loc p hpE
      have hres1 := (hkeys1_ok p hpE).2.2
      rw [TaskRun.stateBefore_succ, hev1, TaskProtocol.stepList_append]
      refine ⟨?_, ?_, ?_⟩
      · rw [htk1.1, hloc1.1, hp1, hs1, hd1, hres1]; rfl
      · rw [htk1.2.1, hloc1.2.1, hloc1.1, hp1, hs1, hd1, hres1]; rfl
      · rw [htk1.2.2, hloc1.2.2.1, hloc1.1, hp1, hs1, hd1, hres1]; rfl
    | succ k ih =>
      intro hkΔ p hpE
      obtain ⟨hp_k, hs_k, hd_k⟩ := ih (by omega) p hpE
      have hnod : ∀ id, .deliver id ∉ r.events (Δ + (k + 1)) :=
        eFaultySync_no_deliver_of_not_mul hsync (by
          rintro ⟨q, hq⟩
          rcases q with _ | _ | q'
          · omega
          · omega
          · have hge : 2 * Δ ≤ (q' + 1 + 1 + 1) * Δ := Nat.mul_le_mul_right Δ (by omega)
            omega)
      have hcnt_le := hsync.valid.tick_nodup (Δ + (k + 1)) p
      have hcnt_pos : 0 < (r.events (Δ + (k + 1))).count (.tick p) :=
        List.count_pos_iff.mpr (hsync.valid.tick_live (Δ + (k + 1)) p ((hcorr p).mpr hpE))
      have hstep := stepList_tick_only_proc π (Δ + (k + 1)) p
        (s := r.stateBefore π (Δ + (k + 1))) hnod (by omega)
      rw [show Δ + (k + 1 + 1) = (Δ + (k + 1)) + 1 by omega, TaskRun.stateBefore_succ]
      refine ⟨hstep.1.trans (by simp [tickRangeLocal, hp_k]),
        hstep.2.1.trans (by simp [tickRangeLocal, hp_k, hs_k]),
        hstep.2.2.trans (by simp [tickRangeLocal, hp_k, hd_k])⟩
  have hpkts2 : ∀ t, t ≤ 2 * Δ →
      ∀ pkt ∈ (r.stateBefore π t).sent, pkt.pkt.src ∉ E ∧ pkt.sendTime < t := by
    intro t
    induction t with
    | zero => intro _ pkt hm; simp [TaskRun.stateBefore_zero] at hm
    | succ k ih =>
      intro hk
      have hgo : ∀ (acts : List (TaskAction P)) (u : TaskState P S M V),
          (∀ p ∈ E, .tick p ∉ acts) →
          (∀ id, .deliver id ∈ acts → ∃ pkt, u.sent[id]? = some pkt ∧ pkt.pkt.dest ∉ E) →
          (∀ pkt ∈ u.sent, pkt.pkt.src ∉ E ∧ pkt.sendTime < k + 1) →
          ∀ pkt ∈ (π.stepList k u acts).sent, pkt.pkt.src ∉ E ∧ pkt.sendTime < k + 1 := by
        intro acts
        induction acts with
        | nil => intro u _ _ hu; exact hu
        | cons a rest iha =>
          intro u hnt hnd hu
          apply iha _ (fun p hp hm => hnt p hp (List.mem_cons_of_mem _ hm))
            (fun id hm => by
              obtain ⟨pkt, hg, hde⟩ := hnd id (List.mem_cons_of_mem _ hm)
              exact ⟨pkt, list_prefix_getElem?_eq_some (π.stepAction_sent_prefix k u a) hg, hde⟩)
          intro pkt hm
          cases a with
          | crash _ => exact hu pkt hm
          | tick p =>
            rw [TaskProtocol.stepAction_tick, TaskState.applyOut_sent] at hm
            rcases List.mem_append.mp hm with h1 | h2
            · exact hu pkt h1
            · obtain ⟨_, _, rfl⟩ := List.mem_map.mp h2
              exact ⟨fun hpE => hnt p hpE List.mem_cons_self, Nat.lt_succ_self k⟩
          | deliver id =>
            obtain ⟨pkt₀, hg₀, hde₀⟩ := hnd id List.mem_cons_self
            rw [TaskProtocol.stepAction_deliver_some π hg₀, TaskState.applyOut_sent] at hm
            rcases List.mem_append.mp hm with h1 | h2
            · exact hu pkt h1
            · obtain ⟨_, _, rfl⟩ := List.mem_map.mp h2
              exact ⟨hde₀, Nat.lt_succ_self k⟩
      exact hgo (r.events k) (r.stateBefore π k)
        (fun p hpE => hsync.no_step_faulty p hpE k)
        (fun id hm => eFaultySync_deliver_dest_not_mem hΔ hsync k id hm)
        (fun pkt hm => ⟨(ih (by omega) pkt hm).1, Nat.lt_succ_of_lt (ih (by omega) pkt hm).2⟩)
  refine ⟨keys1, keys2, fun p hp => ⟨(hkeys1_ok p hp).1, (hkeys1_ok p hp).2.1⟩, ?_, ?_⟩
  · intro p hp
    have hm := hr2_go (Δ - 1) (by omega) p hp
    have hΔ1 : Δ - 1 + 1 = Δ := by omega
    rw [hΔ1, show Δ + Δ = 2 * Δ by omega] at hm
    exact hm
  · intro p hp
    have hloc2 := stepList_delivCrash_local π (2 * Δ) p hen2.1 hds2 hpre2
    have htk2 := stepList_tick_only_proc π (2 * Δ) p
      (s := π.stepList (2 * Δ) (r.stateBefore π (2 * Δ)) ds2)
      (hts_nodeliv ts2 hts2) (hts2_cnt p hp)
    refine ⟨hloc2.2.2.2.1, ?_, ?_⟩
    · intro sj hsj
      obtain ⟨id, pkt, hby, hdest, _⟩ := hloc2.2.2.2.2 sj hsj
      obtain ⟨hget, hsrc⟩ := sentBy_getElem?_spec hby
      have hsrcE : sj.1 ∉ E :=
        hsrc ▸ (hpkts2 (2 * Δ) (Nat.le_refl _) pkt (List.mem_of_getElem? hget)).1
      have hlt2 : pkt.sendTime < 2 * Δ :=
        (hpkts2 (2 * Δ) (Nat.le_refl _) pkt (List.mem_of_getElem? hget)).2
      have hid_mem : .deliver id ∈ r.events (2 * Δ) := by
        have hmem_fm : sj ∈ extractDelivKeys (r.stateBefore π (2 * Δ)) p ds2 := hsj
        rw [extractDelivKeys, List.mem_filterMap] at hmem_fm
        obtain ⟨a, ha_ds, hmap⟩ := hmem_fm
        cases a with
        | tick _ | crash _ => simp at hmap
        | deliver id' =>
          cases hg' : (r.stateBefore π (2 * Δ)).sent[id']? with
          | none => simp [hg'] at hmap
          | some pkt' =>
            simp only [hg'] at hmap
            split at hmap
            · obtain ⟨j', hj'_idx, hj'_get⟩ := findIdIdx_sentBy_eq hg'
              rw [hj'_idx] at hmap
              simp only [Option.map_some, Option.some.injEq] at hmap
              have hby' : (sentBy (r.stateBefore π (2 * Δ)).sent sj.1)[sj.2]? =
                  some (id', pkt') := by rw [← hmap]; exact hj'_get
              rw [hby] at hby'
              injection hby' with heq'
              injection heq' with hid_eq _
              rw [hid_eq]
              exact hev2 ▸ List.mem_append_left ts2 ha_ds
            · cases hmap
      obtain ⟨pkt'', hg'', hmul⟩ := hsync.deliver_exact_round (2 * Δ) id hid_mem
      rw [hget] at hg''; injection hg'' with heq''; subst heq''
      have hround1 : roundOf Δ pkt.sendTime = 1 := by
        have h1 := Nat.eq_of_mul_eq_mul_right hΔ hmul.symm
        omega
      have hgeΔ : Δ ≤ pkt.sendTime := by
        have hq : pkt.sendTime / Δ = 1 := hround1
        have hdm := Nat.div_add_mod pkt.sendTime Δ
        rw [hq, Nat.mul_one] at hdm
        omega
      exact ⟨hsrcE, id, pkt, hby, hdest, hgeΔ, hlt2⟩
    · rw [TaskRun.stateAfter_eq, hev2, TaskProtocol.stepList_append,
        htk2.2.2, hloc2.2.2.1, hloc2.1]


end Papers.arxiv_2505_03627
