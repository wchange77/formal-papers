module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paweł Gawrychowski, Karol Pokorski,
   "Sublinear Dynamic Interval Scheduling (on one or multiple machines)", arXiv:2203.14310,
   https://arxiv.org/abs/2203.14310. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2203_14310.MultiMachineGeneralEnum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# General `m`-Machine Part DP & Entry Evaluation (§3.2)

This module formalizes the per-part dynamic programming table (`GeneralPart`), the general
compressed-state query (`evalGeneralStateWithCost`), the reverse-rank DP table builder
(`GeneralPart.buildWithCost`), and the entry-state evaluator (`GeneralPart.evalEntryWithCost`)
for Section 3.2 of `arXiv:2203.14310` (`main.tex:1190-1245`):

1. **`checkAllActiveOverlapWithCost`**: tests in `O(m log |P|)` visits whether a monotone
   `m`-slot state consists of strictly increasing active intervals that pairwise overlap
   (using the single-comparison criterion `(I (m - 1)).start < (I 0).finish`).
2. **`evalGeneralStateWithCost`**: pushes any `ValidGeneralState` forward in
   `O_m(log³(|P| + 4))` visits across cases `(*)`, `(**)(1)–(4)`, and repaired `(***)`
   to either the part exit or a strictly higher-rank compressible state in `compTbl`.
3. **`GeneralPart.buildWithCost`**: enumerates compressible states via `enumCompressibleWithCost`
   in non-increasing `stateRankSum` order and populates `compTbl` in
   `O_m((|P| + 1)^(m - 1) * log³(|P| + 4))` visits.
4. **`GeneralPart.evalEntryWithCost`**: evaluates any rounded entry state `u : Fin m → WithTop α`
   (handling `Slot.orig ⊤` directly via `≤ m` calls to `nextGreedyStateWithCost` using
   `no_compat_of_validOrig_top`, and finite `u` via `evalGeneralStateWithCost`) in
   `O_m(log³(|P| + 4))` visits.

## Main definitions

- `GenTblRep`, `checkAllActiveOverlapWithCost`, `evalGeneralStateWithCost`.
- `GeneralPart`, `GeneralPart.Rep`, `GeneralPart.buildWithCost`.
- `stepTopWithCost`, `GeneralPart.evalEntryWithCost`.

## Main results

- `checkAllActiveOverlapWithCost_spec`, `evalGeneralStateWithCost_spec`.
- `GeneralPart.buildWithCost_spec`, `GeneralPart.evalEntryWithCost_spec`.
-/

public section

namespace Papers.arxiv_2203_14310

open Cslib.DataStructure

section GeneralPartDP

variable {α : Type} [LinearOrder α]

/-- Table representation invariant: `tbl` is a valid `AVLMap` of size `≤ 3 * (2|P|+1)^(m-1)`
storing the exact part exit multiset and accepted count for every compressible `ValidGeneralState`
with `bound < stateRankSum P G`. -/
@[expose] def GenTblRep (P : Finset (Interval α)) {m : ℕ} (hm : 3 ≤ m)
    (tbl : AVLMap (List (Slot α)) (List (Slot α) × ℕ)) (bound : ℕ) : Prop :=
  tbl.Valid ∧
  (AVLMap.keys tbl).card ≤ 3 * (2 * P.card + 1) ^ (m - 1) ∧
  ∀ G : Fin m → Slot α, ValidGeneralState P (by omega) G →
    IsCompressibleSlot P (by omega) G → bound < stateRankSum P G →
    ∃ exitL cnt,
      (tbl.findWithCost (sortVecToList G)).1 = some (exitL, cnt) ∧
      (exitL : Multiset (Slot α)) = slotsMultiset (slotSimList m G (partTail P (by omega) G)).1 ∧
      cnt = (slotSimList m G (partTail P (by omega) G)).2

/-- Check in `O(m log |P|)` visits whether `G` consists of strictly increasing active real
intervals `I 0 < I 1 < ... < I (m - 1)` with `(I (m - 1)).start < (I 0).finish` (equivalent to
pairwise overlap for active intervals). -/
@[expose] def checkAllActiveOverlapWithCost (b : GeneralPartBase α) {m : ℕ} (hm : 3 ≤ m)
    (G : Fin m → Slot α) : Option (Fin m → Interval α) × ℕ :=
  let checkIdx : List (Fin m) → Bool × ℕ := fun js =>
    js.foldl (fun (acc : Bool × ℕ) j =>
      match G j with
      | .orig _ => (false, acc.2 + 1)
      | .real I =>
        let q := b.actMap.findWithCost I
        (acc.1 && q.1.isSome, acc.2 + q.2 + 1)) (true, 1)
  let rAct := checkIdx (List.finRange m)
  if !rAct.1 then (none, rAct.2 + 1)
  else
    match h0 : G ⟨0, by omega⟩, hl : G ⟨m - 1, by omega⟩ with
    | .real I0, .real Im =>
      let getI : Fin m → Interval α := fun j =>
        match G j with
        | .real I => I
        | .orig _ => I0
      let strictOk := (List.finRange (m - 1)).all fun i =>
        decide (getI ⟨i.1, by omega⟩ < getI ⟨i.1 + 1, by omega⟩)
      if strictOk && decide (Im.start < I0.finish) then
        (some getI, rAct.2 + m + 2)
      else
        (none, rAct.2 + m + 2)
    | _, _ => (none, rAct.2 + 1)

private theorem active_start_le_of_le {P : Finset (Interval α)} {I J : Interval α}
    (hIA : I ∈ activeSet P) (hJA : J ∈ activeSet P) (hle : I ≤ J) : I.start ≤ J.start := by
  rcases eq_or_lt_of_le hle with rfl | hlt
  · exact le_rfl
  · by_contra hgt
    have hc : ContainedIn I J := ⟨le_of_not_ge hgt, Interval.finish_le_of_lt hlt⟩
    exact (mem_activeSet_iff.mp hJA).2 I (activeSet_subset P hIA) (ne_of_lt hlt) hc

theorem checkAllActiveOverlapWithCost_spec {P : Finset (Interval α)} {b : GeneralPartBase α}
    (hb : b.Rep P) {m : ℕ} (hm : 3 ≤ m) (G : Fin m → Slot α) :
    let res := checkAllActiveOverlapWithCost b hm G
    (∀ I, res.1 = some I →
      (∀ j, G j = Slot.real (I j)) ∧
      (∀ j, I j ∈ activeSet P) ∧
      StrictMono I ∧
      Function.Injective I ∧
      ∀ i j, Overlaps (I i) (I j)) ∧
    (res.1 = none → ValidGeneralState P (by omega) G →
      ¬ ∃ I : Fin m → Interval α,
        (∀ j, G j = Slot.real (I j)) ∧ (∀ j, I j ∈ activeSet P) ∧
        ∀ i j, Overlaps (I i) (I j)) ∧
    res.2 ≤ m * (2 * Nat.log 2 (2 * P.card + 4) + 5) + 4 := by
  have hact_v : b.actMap.Valid := hb.2.2.2.2.1
  have hact_k : AVLMap.keys b.actMap = activeSet P := hb.2.2.2.2.2.1
  have hact_h : b.actMap.cachedHeight ≤ 2 * Nat.log 2 (2 * P.card + 4) := by
    have h1 := hact_v.cachedHeight_le_two_mul_log
    have h2 : (AVLMap.keys b.actMap).card + 1 ≤ 2 * P.card + 4 := by
      rw [hact_k]
      have := Finset.card_le_card (activeSet_subset P); omega
    have h3 := Nat.log_mono_right (b := 2) h2; omega
  let step := fun (acc : Bool × ℕ) (j : Fin m) =>
    match G j with
    | .orig _ => (false, acc.2 + 1)
    | .real I =>
      let q := b.actMap.findWithCost I
      (acc.1 && q.1.isSome, acc.2 + q.2 + 1)
  have hfold : ∀ (js : List (Fin m)) (b0 : Bool) (c0 : ℕ),
      let r := js.foldl step (b0, c0)
      (r.1 = true ↔ b0 = true ∧ ∀ j ∈ js, ∃ I ∈ activeSet P, G j = Slot.real I) ∧
      r.2 ≤ c0 + js.length * (2 * Nat.log 2 (2 * P.card + 4) + 2) := by
    intro js
    induction js with
    | nil => intro b0 c0; simp
    | cons j tl ih =>
      intro b0 c0
      cases hGj : G j with
      | orig u =>
        have hstep : step (b0, c0) j = (false, c0 + 1) := by dsimp only [step]; rw [hGj]
        simp only [List.foldl_cons, hstep, List.length_cons]
        obtain ⟨r1, r2⟩ := ih false (c0 + 1)
        refine ⟨?_, by rw [Nat.succ_mul]; omega⟩
        rw [r1]; simp only [Bool.false_eq_true, false_and, false_iff, not_and, not_forall]
        intro _; exact ⟨j, List.mem_cons_self .., fun ⟨I, _, hI⟩ => by rw [hGj] at hI; cases hI⟩
      | real I =>
        have hstep : step (b0, c0) j =
            (b0 && (b.actMap.findWithCost I).1.isSome, c0 + (b.actMap.findWithCost I).2 + 1) := by
          dsimp only [step]; rw [hGj]
        have hq_c : (b.actMap.findWithCost I).2 ≤ b.actMap.cachedHeight + 1 :=
          (b.actMap.findWithCost_spec I hact_v).2.2
        have hq_mem : (b.actMap.findWithCost I).1.isSome = true ↔ I ∈ activeSet P := by
          cases hf : (b.actMap.findWithCost I).1 with
          | none =>
            have hnot := (b.actMap.findWithCost_spec I hact_v).1.mp hf
            rw [hact_k] at hnot; simp [hnot]
          | some _ =>
            have hin : I ∈ AVLMap.keys b.actMap := by
              by_contra hno; have := (b.actMap.findWithCost_spec I hact_v).1.mpr hno
              rw [hf] at this; cases this
            rw [hact_k] at hin; simp [hin]
        simp only [List.foldl_cons, hstep, List.length_cons]
        obtain ⟨r1, r2⟩ := ih (b0 && (b.actMap.findWithCost I).1.isSome)
          (c0 + (b.actMap.findWithCost I).2 + 1)
        refine ⟨?_, by rw [Nat.succ_mul]; omega⟩
        rw [r1, Bool.and_eq_true, hq_mem]
        constructor
        · rintro ⟨⟨hb0, hIA⟩, htl⟩
          refine ⟨hb0, fun k hk => ?_⟩
          rcases List.mem_cons.mp hk with rfl | hktl
          · exact ⟨I, hIA, hGj⟩
          · exact htl k hktl
        · rintro ⟨hb0, hall⟩
          obtain ⟨I', hI'A, hI'eq⟩ := hall j (List.mem_cons_self ..)
          rw [hGj, Slot.real.injEq] at hI'eq; subst hI'eq
          exact ⟨⟨hb0, hI'A⟩, fun k hk => hall k (List.mem_cons_of_mem j hk)⟩
  obtain ⟨hr1, hr2⟩ := hfold (List.finRange m) true 1
  rw [List.length_finRange] at hr2
  set rAct := (List.finRange m).foldl step (true, 1)
  have hact_iff : rAct.1 = true ↔ ∀ j : Fin m, ∃ I ∈ activeSet P, G j = Slot.real I := by
    rw [hr1]; simp [List.mem_finRange]
  unfold checkAllActiveOverlapWithCost
  change let rAct' := rAct; _
  dsimp only
  cases hrAct : rAct.1 with
  | false =>
    simp only [Bool.not_false, ↓reduceIte]
    refine ⟨(fun _ h => by cases h), (fun _ _ hex => ?_), ?_⟩
    · obtain ⟨I, hGI, hIA, _⟩ := hex
      have ht : rAct.1 = true := hact_iff.mpr fun j => ⟨I j, hIA j, hGI j⟩
      rw [hrAct] at ht; cases ht
    · change rAct.2 + 1 ≤ _
      have : m * (2 * Nat.log 2 (2 * P.card + 4) + 2) ≤
          m * (2 * Nat.log 2 (2 * P.card + 4) + 5) := Nat.mul_le_mul_left m (by omega)
      omega
  | true =>
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    have hall_act : ∀ j : Fin m, ∃ I ∈ activeSet P, G j = Slot.real I := hact_iff.mp hrAct
    obtain ⟨I0, hI0A, hG0⟩ := hall_act ⟨0, by omega⟩
    obtain ⟨Im, hImA, hGm⟩ := hall_act ⟨m - 1, by omega⟩
    rw [hG0, hGm]
    dsimp only
    let getI : Fin m → Interval α := fun j => match G j with | .real I => I | .orig _ => I0
    have hG_getI : ∀ j : Fin m, G j = Slot.real (getI j) := fun j => by
      obtain ⟨X, _, hX⟩ := hall_act j; dsimp only [getI]; rw [hX]
    have hgetI_A : ∀ j : Fin m, getI j ∈ activeSet P := fun j => by
      obtain ⟨X, hXA, hX⟩ := hall_act j; dsimp only [getI]; rw [hX]; exact hXA
    have hgetI_0 : getI ⟨0, by omega⟩ = I0 := by dsimp only [getI]; rw [hG0]
    have hgetI_m : getI ⟨m - 1, by omega⟩ = Im := by dsimp only [getI]; rw [hGm]
    have hcost_le : rAct.2 + m + 2 ≤ m * (2 * Nat.log 2 (2 * P.card + 4) + 5) + 4 := by
      have h1 : m * (2 * Nat.log 2 (2 * P.card + 4) + 2) + m ≤
          m * (2 * Nat.log 2 (2 * P.card + 4) + 5) := by
        have : m * (2 * Nat.log 2 (2 * P.card + 4) + 5) =
            m * (2 * Nat.log 2 (2 * P.card + 4) + 2) + 3 * m := by ring
        omega
      omega
    split_ifs with hcond
    · rw [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hcond
      obtain ⟨hst, hov0m⟩ := hcond
      have hsm : StrictMono getI := by
        intro a b hab
        have hstep : ∀ d (k : ℕ) (hk : k + d < m), d > 0 →
            getI ⟨k, by omega⟩ < getI ⟨k + d, hk⟩ := by
          intro d
          induction d with
          | zero => intro _ _ h0; omega
          | succ d ihd =>
            intro k hk _
            have h1 := of_decide_eq_true (hst ⟨k + d, by omega⟩ (List.mem_finRange _))
            by_cases hd0 : d = 0
            · subst hd0; simpa using h1
            · exact lt_trans (ihd k (by omega) (by omega)) h1
        have hdiff : b.1 = a.1 + (b.1 - a.1) := by have : a.1 < b.1 := hab; omega
        have hres := hstep (b.1 - a.1) a.1 (by omega) (by have : a.1 < b.1 := hab; omega)
        have ha_eq : (⟨a.1, by omega⟩ : Fin m) = a := Fin.ext rfl
        have hb_eq : (⟨a.1 + (b.1 - a.1), by omega⟩ : Fin m) = b := Fin.ext (by dsimp only; omega)
        rwa [ha_eq, hb_eq] at hres
      have hov_all : ∀ i j : Fin m, Overlaps (getI i) (getI j) := fun i j => by
        have hle_im : getI i ≤ Im := by
          rw [← hgetI_m]; exact hsm.monotone (Fin.mk_le_mk.mpr (by have := i.2; omega))
        have hle_jm : getI j ≤ Im := by
          rw [← hgetI_m]; exact hsm.monotone (Fin.mk_le_mk.mpr (by have := j.2; omega))
        have h0_le_i : I0 ≤ getI i := by
          rw [← hgetI_0]; exact hsm.monotone (Fin.mk_le_mk.mpr (Nat.zero_le _))
        have h0_le_j : I0 ≤ getI j := by
          rw [← hgetI_0]; exact hsm.monotone (Fin.mk_le_mk.mpr (Nat.zero_le _))
        have h1 : (getI j).start < (getI i).finish :=
          lt_of_le_of_lt (active_start_le_of_le (hgetI_A j) hImA hle_jm)
            (lt_of_lt_of_le hov0m (Interval.finish_le_of_le h0_le_i))
        have h2 : (getI i).start < (getI j).finish :=
          lt_of_le_of_lt (active_start_le_of_le (hgetI_A i) hImA hle_im)
            (lt_of_lt_of_le hov0m (Interval.finish_le_of_le h0_le_j))
        intro hc
        rcases hc with h | h
        · exact not_lt_of_ge h h1
        · exact not_lt_of_ge h h2
      refine ⟨(fun I hI => ?_), (fun h => by cases h), hcost_le⟩
      rw [Option.some.injEq] at hI; subst hI
      exact ⟨hG_getI, hgetI_A, hsm, hsm.injective, hov_all⟩
    · refine ⟨(fun _ h => by cases h), (fun _ hvG hex => ?_), hcost_le⟩
      obtain ⟨I, hGI, hIA, hov⟩ := hex
      have hIeq : I = getI := funext fun j => Slot.real.inj ((hGI j).symm.trans (hG_getI j))
      subst hIeq
      apply hcond
      rw [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq]
      refine ⟨fun i _ => decide_eq_true ?_, ?_⟩
      · have hle : G ⟨i.1, by omega⟩ ≤ G ⟨i.1 + 1, by omega⟩ :=
          hvG.1 (Fin.mk_le_mk.mpr (Nat.le_succ _))
        rw [hGI, hGI] at hle
        rcases eq_or_lt_of_le hle with heq | hlt
        · have := hvG.2.2.1 ⟨i.1, by omega⟩ ⟨i.1 + 1, by omega⟩ (getI ⟨i.1 + 1, by omega⟩)
            (by rw [hGI, heq]) (hGI _)
          have hval := congrArg Fin.val this; dsimp only at hval; omega
        · exact hlt
      · have hov0 := hov ⟨0, by omega⟩ ⟨m - 1, by omega⟩
        rw [hgetI_0, hgetI_m] at hov0
        by_contra hge
        exact hov0 (Or.inl (le_of_not_gt hge))

/-- **General Compressed-State Evaluator (§3.2, `main.tex:1201-1245`)**:
Pushes a monotone state `G : Fin m → Slot α` (`3 ≤ m`) forward across cases `(*)`, `(**)(1)–(4)`,
and repaired `(***)` to either the end of part `P` or a strictly higher-rank compressible state in
`tbl`, returning `((exitList, acceptedCount), visits)`. -/
@[expose] noncomputable def evalGeneralStateWithCost (b : GeneralPartBase α) {m : ℕ} (hm : 3 ≤ m)
    (tbl : AVLMap (List (Slot α)) (List (Slot α) × ℕ)) :
    ℕ → (Fin m → Slot α) → (List (Slot α) × ℕ) × ℕ
  | fuel, G =>
    let ov := checkAllActiveOverlapWithCost b hm G
    match ov.1 with
    | some I =>
      let sk := greedyTreeSkipWithCost I b.ett
      let G2L := sortVecToList sk.1.1
      match sk.1.2.2 with
      | none => ((G2L, sk.1.2.1), ov.2 + sk.2 + m * m + 1)
      | some _ =>
        let lk := tbl.findWithCost G2L
        let ans := match lk.1 with
          | some (exL, c) => (exL, sk.1.2.1 + c)
          | none => (G2L, sk.1.2.1)
        (ans, ov.2 + sk.2 + m * m + lk.2 + 1)
    | none =>
      match fuel with
      | 0 => ((sortVecToList G, 0), ov.2 + m * m + 1)
      | fuel' + 1 =>
        let q := nextGreedyStateWithCost b.t2 b.t1 (by omega) G
        match q.1 with
        | none => ((sortVecToList G, 0), ov.2 + q.2 + m * m + 1)
        | some (Iplus, Graw) =>
          let qAct := b.actMap.findWithCost Iplus
          if qAct.1.isNone then
            let G1L := sortVecToList Graw
            let lk := tbl.findWithCost G1L
            let ans := match lk.1 with
              | some (exL, c) => (exL, c + 1)
              | none => (G1L, 1)
            (ans, ov.2 + q.2 + qAct.2 + m * m + lk.2 + 1)
          else
            match G ⟨m - 1, by omega⟩ with
            | .orig _ =>
              let G1 := sortVec Graw
              let r := evalGeneralStateWithCost b hm tbl fuel' G1
              ((r.1.1, r.1.2 + 1), ov.2 + q.2 + qAct.2 + m * m + r.2 + 1)
            | .real Im =>
              if Im.finish ≤ Iplus.start then
                let qRow := b.fmr.findWithCost (G ⟨0, by omega⟩)
                match qRow.1 with
                | none => ((sortVecToList Graw, 1), ov.2 + q.2 + qAct.2 + qRow.2 + m * m + 1)
                | some row =>
                  let qF := row.findWithCost Iplus
                  match qF.1 with
                  | some (none, cnt, Ilast) =>
                    let Gpre := Function.update Graw ⟨m - 1, by omega⟩ (Slot.real Ilast)
                    ((sortVecToList Gpre, cnt + 1),
                      ov.2 + q.2 + qAct.2 + qRow.2 + qF.2 + m * m + 1)
                  | some (some Ipp, cnt, Ilast) =>
                    let Gpre := Function.update Graw ⟨m - 1, by omega⟩ (Slot.real Ilast)
                    let G2L := sortVecToList (slotStep m Gpre Ipp).1
                    let lk := tbl.findWithCost G2L
                    let ans := match lk.1 with
                      | some (exL, c) => (exL, 1 + cnt + c)
                      | none => (G2L, 1 + cnt)
                    (ans, ov.2 + q.2 + qAct.2 + qRow.2 + qF.2 + m * m + m + lk.2 + 1)
                  | none =>
                    ((sortVecToList Graw, 1),
                      ov.2 + q.2 + qAct.2 + qRow.2 + qF.2 + m * m + 1)
              else
                match latestAvailSlot m G Iplus with
                | some jstar =>
                  if 0 < jstar.1 then
                    let G1L := sortVecToList Graw
                    let lk := tbl.findWithCost G1L
                    let ans := match lk.1 with
                      | some (exL, c) => (exL, c + 1)
                      | none => (G1L, 1)
                    (ans, ov.2 + q.2 + qAct.2 + m * m + m + lk.2 + 1)
                  else
                    let G1 := sortVec Graw
                    let r := evalGeneralStateWithCost b hm tbl fuel' G1
                    ((r.1.1, r.1.2 + 1), ov.2 + q.2 + qAct.2 + m * m + m + r.2 + 1)
                | none =>
                  ((sortVecToList Graw, 1), ov.2 + q.2 + qAct.2 + m * m + m + 1)

/-- Termination potential `lastNonActPlusOne`: smallest `k ∈ {0, ..., m}` such that every slot
at index `≥ k` is an active real interval of `P`. -/
@[expose] noncomputable def lastNonActPlusOne (P : Finset (Interval α)) {m : ℕ}
    (G : Fin m → Slot α) : ℕ := by
  classical
  exact ((List.finRange m).filter (fun j => decide (¬ ∃ I ∈ activeSet P, G j = Slot.real I))).foldl
    (fun acc j => max acc (j.1 + 1)) 0

private theorem lastNonActPlusOne_le_iff (P : Finset (Interval α)) {m : ℕ}
    (G : Fin m → Slot α) (k : ℕ) :
    lastNonActPlusOne P G ≤ k ↔ ∀ j : Fin m, k ≤ j.1 → ∃ I ∈ activeSet P, G j = Slot.real I := by
  classical
  have hfold : ∀ (js : List (Fin m)) (a0 : ℕ),
      js.foldl (fun acc j => max acc (j.1 + 1)) a0 ≤ k ↔ a0 ≤ k ∧ ∀ j ∈ js, j.1 + 1 ≤ k := by
    intro js
    induction js with
    | nil => intro a0; simp
    | cons j tl ih =>
      intro a0
      simp only [List.foldl_cons, ih, max_le_iff, List.mem_cons]
      constructor
      · rintro ⟨⟨ha, hj⟩, htl⟩
        refine ⟨ha, fun x hx => ?_⟩
        rcases hx with rfl | hxtl
        · exact hj
        · exact htl x hxtl
      · rintro ⟨ha, hall⟩
        exact ⟨⟨ha, hall j (Or.inl rfl)⟩, fun x hx => hall x (Or.inr hx)⟩
  unfold lastNonActPlusOne
  rw [hfold]
  simp only [Nat.zero_le, true_and, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq]
  constructor
  · intro h j hj
    by_contra hna
    have := h j hna; omega
  · intro h j hna
    by_contra hgt
    exact hna (h j (by omega))

theorem lastNonActPlusOne_le_m (P : Finset (Interval α)) {m : ℕ}
    (G : Fin m → Slot α) : lastNonActPlusOne P G ≤ m :=
  (lastNonActPlusOne_le_iff P G m).mpr fun j hj => False.elim (by have := j.2; omega)

private theorem sortVec_leftShift {m : ℕ} (hm : 1 ≤ m) {G : Fin m → Slot α} (hmono : Monotone G)
    {sNew : Slot α} (hgt : G ⟨m - 1, by omega⟩ < sNew) :
    sortVec (Function.update G ⟨0, by omega⟩ sNew) =
      fun j : Fin m => if h : j.1 + 1 < m then G ⟨j.1 + 1, h⟩ else sNew := by
  let ls : Fin m → Slot α := fun j => if h : j.1 + 1 < m then G ⟨j.1 + 1, h⟩ else sNew
  have hls_mono : Monotone ls := by
    intro i j hij
    dsimp only [ls]
    split_ifs with hi hj hj
    · exact hmono (Fin.mk_le_mk.mpr (Nat.add_le_add_right hij 1))
    · exact le_of_lt (lt_of_le_of_lt (hmono (Fin.mk_le_mk.mpr (by omega))) hgt)
    · have : i.1 ≤ j.1 := hij; omega
    · exact le_rfl
  have hms : slotsMultiset (Function.update G ⟨0, by omega⟩ sNew) = slotsMultiset ls := by
    rw [slotsMultiset_eq_map, slotsMultiset_eq_map]
    apply Multiset.coe_eq_coe.mpr
    have hfin : List.finRange m =
        ⟨0, by omega⟩ :: (List.finRange (m - 1)).map (fun i => ⟨i.1 + 1, by omega⟩) := by
      apply List.ext_getElem (by simp; omega)
      intro i hi1 hi2
      cases i with
      | zero => simp
      | succ k => simp
    have hfin2 : List.finRange m =
        (List.finRange (m - 1)).map (fun i => ⟨i.1, by omega⟩) ++ [⟨m - 1, by omega⟩] := by
      apply List.ext_getElem (by simp; omega)
      intro i hi1 hi2
      by_cases hlt : i < m - 1
      · rw [List.getElem_append_left (by simp; omega)]
        simp
      · have heq : i = m - 1 := by simp at hi1; omega
        subst heq
        rw [List.getElem_append_right (by simp)]
        simp
    have h1 : (List.finRange m).map (Function.update G ⟨0, by omega⟩ sNew) =
        sNew :: (List.finRange (m - 1)).map (fun i => G ⟨i.1 + 1, by omega⟩) := by
      conv_lhs => rw [hfin]
      simp only [List.map_cons, Function.update_self, List.map_map]
      congr 1
    have h2 : (List.finRange m).map ls =
        (List.finRange (m - 1)).map (fun i => G ⟨i.1 + 1, by omega⟩) ++ [sNew] := by
      conv_lhs => rw [hfin2]
      simp only [List.map_append, List.map_cons, List.map_nil, List.map_map]
      congr 1
      · apply List.map_congr_left
        intro i _
        have hi : i.1 + 1 < m := by have := i.2; omega
        simp [ls, hi]
      · have hnot : ¬ (m - 1) + 1 < m := by omega
        simp [ls, hnot]
    rw [h1, h2]
    exact (List.perm_append_singleton _ _).symm
  have h1 := sortVec_map_finRange (Function.update G ⟨0, by omega⟩ sNew)
  have hperm : (sortVecToList (Function.update G ⟨0, by omega⟩ sNew)).Perm
      ((List.finRange m).map ls) := by
    rw [← Multiset.coe_eq_coe]
    exact (sortVecToList_perm _).trans hms
  have hpw_ls : ((List.finRange m).map ls).Pairwise (· ≤ ·) :=
    List.Pairwise.map ls (fun _ _ h => hls_mono (le_of_lt h)) (List.pairwise_lt_finRange m)
  have heq_list : sortVecToList (Function.update G ⟨0, by omega⟩ sNew) =
      (List.finRange m).map ls :=
    hperm.eq_of_pairwise (fun _ _ _ _ a b => le_antisymm a b) (sortVecToList_pairwise _) hpw_ls
  rw [heq_list] at h1
  funext j
  have hget := congrArg (fun l : List (Slot α) => l[j.1]?) h1
  rw [List.getElem?_eq_getElem (by simp), List.getElem?_eq_getElem (by simp)] at hget
  simp only [List.getElem_map, List.getElem_finRange, Option.some.injEq] at hget
  exact hget

private theorem stateRankSum_lt_of_pointwise_lt {P : Finset (Interval α)} {m : ℕ}
    {G₁ G₂ : Fin m → Slot α}
    (h1 : ∀ j, G₁ j ∈ partSlots P) (h2 : ∀ j, G₂ j ∈ partSlots P)
    (hle : ∀ j, G₁ j ≤ G₂ j) {j₀ : Fin m} (hlt : G₁ j₀ < G₂ j₀) :
    stateRankSum P G₁ < stateRankSum P G₂ := by
  rw [stateRankSum_eq_sum, stateRankSum_eq_sum]
  have hgen : ∀ (js : List (Fin m)), j₀ ∈ js →
      (js.map (fun j => slotRank P (G₁ j))).sum < (js.map (fun j => slotRank P (G₂ j))).sum := by
    intro js
    induction js with
    | nil => intro h; cases h
    | cons a tl ih =>
      intro hmem
      simp only [List.map_cons, List.sum_cons]
      have hle_a : slotRank P (G₁ a) ≤ slotRank P (G₂ a) := slotRank_le_of_le (h1 a) (h2 a) (hle a)
      have hle_tl : (tl.map (fun j => slotRank P (G₁ j))).sum ≤
          (tl.map (fun j => slotRank P (G₂ j))).sum := by
        clear ih hmem hle_a
        induction tl with
        | nil => exact le_rfl
        | cons b bs ihb =>
          simp only [List.map_cons, List.sum_cons]
          have := slotRank_le_of_le (h1 b) (h2 b) (hle b); omega
      rcases List.mem_cons.mp hmem with rfl | htl
      · have hlt_a := slotRank_lt_of_lt (h1 j₀) (h2 j₀) hlt; omega
      · have := ih htl; omega
  exact hgen (List.finRange m) (List.mem_finRange j₀)

private theorem slotSimList_pointwise_le {m : ℕ} (L : List (Interval α)) (H : Fin m → Slot α)
    (j : Fin m) : H j ≤ (slotSimList m H L).1 j := by
  induction L generalizing H with
  | nil => exact le_rfl
  | cons X xs ih =>
    simp only [slotSimList_cons]
    refine le_trans ?_ (ih (slotStep m H X).1)
    cases h : latestAvailSlot m H X with
    | none => rw [slotStep_of_none h]
    | some js =>
      rw [slotStep_of_some h]
      dsimp only
      by_cases hj : j = js
      · subst hj; rw [Function.update_self]
        have hav := (latestAvailSlot_spec h).1
        cases hHj : H j with
        | orig _ => trivial
        | real Y => rw [hHj] at hav; exact le_of_lt (Or.inl (lt_of_le_of_lt hav X.lt))
      · rw [Function.update_of_ne hj]

/-- Unconditional visit bound for `evalGeneralStateWithCost` on ANY state `G` whose `real` slots
lie in `P` (no `ValidGeneralState` needed — used during `buildWithCost`). -/
theorem evalGeneralStateWithCost_cost_le {P : Finset (Interval α)} (hd : DistinctEndpoints P)
    {b : GeneralPartBase α} (hb : b.Rep P) {m : ℕ} (hm : 3 ≤ m)
    {tbl : AVLMap (List (Slot α)) (List (Slot α) × ℕ)}
    (htv : tbl.Valid) (htc : (AVLMap.keys tbl).card ≤ 3 * (2 * P.card + 1) ^ (m - 1)) :
    ∀ (fuel : ℕ) (G : Fin m → Slot α),
      (∀ j I, G j = Slot.real I → I ∈ P) →
      (evalGeneralStateWithCost b hm tbl fuel G).2 ≤
        (fuel + 1) * (150 * m ^ 2 + 150 * m + 100) * (Nat.log 2 (2 * P.card + 4) + 5) ^ 3 := by
  have ⟨ht2, ht1, hett, hnid, hact_v, hact_k, hfmr_v, hfmr_k, hfmr_rows, _, _⟩ := hb
  set L := Nat.log 2 (2 * P.card + 4) + 5
  have hL : 5 ≤ L := by omega
  have hLsq : 25 ≤ L ^ 2 := by nlinarith only [hL]
  have hLcb : 125 ≤ L ^ 3 := by nlinarith only [hL, hLsq]
  have hL_le_sq : L ≤ L ^ 2 := by nlinarith only [hL]
  have hLsq_le_cb : L ^ 2 ≤ L ^ 3 := by nlinarith only [hL, hLsq]
  have hlogP : Nat.log 2 (P.card + 1) ≤ Nat.log 2 (2 * P.card + 4) := Nat.log_mono_right (by omega)
  have hlogE : Nat.log 2 (b.ett.tour.nextId + 2) + 1 ≤ L := by
    have hcardA : (activeSet P).card ≤ P.card := Finset.card_le_card (activeSet_subset P)
    have h1 : Nat.log 2 (b.ett.tour.nextId + 2) ≤ Nat.log 2 (2 * P.card + 4) :=
      Nat.log_mono_right (by omega)
    omega
  have hact_h : b.actMap.cachedHeight ≤ 2 * L := by
    have h1 := hact_v.cachedHeight_le_two_mul_log
    have h2 : (AVLMap.keys b.actMap).card + 1 ≤ 2 * P.card + 4 := by
      rw [hact_k]; have := Finset.card_le_card (activeSet_subset P); omega
    have h3 := Nat.log_mono_right (b := 2) h2; omega
  have hfmr_h : b.fmr.cachedHeight ≤ 2 * L := by
    have h1 := hfmr_v.cachedHeight_le_two_mul_log
    have h2 : (AVLMap.keys b.fmr).card + 1 ≤ 2 * P.card + 4 := by
      rw [hfmr_k]; have := card_partSlots_le P; omega
    have h3 := Nat.log_mono_right (b := 2) h2; omega
  have htbl_h : tbl.cachedHeight ≤ 2 * m * L := by
    have h1 := htv.cachedHeight_le_two_mul_log
    have h2 : (AVLMap.keys tbl).card + 1 ≤ 2 ^ (m * L) := by
      have h2L : 2 * P.card + 1 < 2 ^ (Nat.log 2 (2 * P.card + 4) + 1) := by
        have := Nat.lt_pow_succ_log_self Nat.one_lt_two (2 * P.card + 4); omega
      have h2L' : 2 * P.card + 1 ≤ 2 ^ (L - 2) :=
        le_trans (le_of_lt h2L) (Nat.pow_le_pow_right (by omega) (by omega))
      have hp := Nat.pow_le_pow_left h2L' (m - 1)
      have h4 : 4 ≤ 2 ^ 3 := by decide
      have hpos : 1 ≤ (2 * P.card + 1) ^ (m - 1) := Nat.one_le_pow _ _ (by omega)
      calc (AVLMap.keys tbl).card + 1
          ≤ 3 * (2 * P.card + 1) ^ (m - 1) + 1 := by omega
        _ ≤ 4 * (2 * P.card + 1) ^ (m - 1) := by omega
        _ ≤ 2 ^ 3 * (2 ^ (L - 2)) ^ (m - 1) := Nat.mul_le_mul h4 hp
        _ = 2 ^ (3 + (L - 2) * (m - 1)) := by rw [← pow_mul, ← pow_add]
        _ ≤ 2 ^ (m * L) := by
            apply Nat.pow_le_pow_right (by omega)
            have hLm : (L - 2) * (m - 1) ≤ (L - 2) * m := Nat.mul_le_mul_left _ (by omega)
            have hL2 : (L - 2) * m + 2 * m = L * m := by
              rw [← Nat.add_mul, Nat.sub_add_cancel (by omega)]
            have h3m : 3 ≤ 2 * m := by omega
            rw [Nat.mul_comm m L]; omega
    have hlog : Nat.log 2 ((AVLMap.keys tbl).card + 1) ≤ m * L := by
      by_contra hlt
      have hge : m * L + 1 ≤ Nat.log 2 ((AVLMap.keys tbl).card + 1) := by omega
      have h1' := Nat.pow_le_pow_right (by omega : 1 ≤ 2) hge
      have h2' := Nat.pow_log_le_self 2 (by omega : (AVLMap.keys tbl).card + 1 ≠ 0)
      have h3' : 2 ^ (m * L) < 2 ^ (m * L + 1) := Nat.pow_lt_pow_right Nat.one_lt_two (by omega)
      omega
    nlinarith only [h1, hlog]
  set C := (150 * m ^ 2 + 150 * m + 100) * L ^ 3
  intro fuel
  induction fuel with
  | zero =>
    intro G hG_in
    unfold evalGeneralStateWithCost
    dsimp only
    obtain ⟨hov_s, _, hov_c⟩ := checkAllActiveOverlapWithCost_spec hb hm G
    have hov_cL : (checkAllActiveOverlapWithCost b hm G).2 ≤ 5 * m * L + 4 := by
      have h1 : 2 * Nat.log 2 (2 * P.card + 4) + 5 ≤ 5 * L := by omega
      have h2 := Nat.mul_le_mul_left m h1; nlinarith only [hov_c, h2]
    cases hov1 : (checkAllActiveOverlapWithCost b hm G).1 with
    | none =>
      have hm2 : m * m = m ^ 2 := by ring
      have h1 : 5 * m * L + m ^ 2 + 5 ≤ C := by
        dsimp only [C]
        have ha : 5 * m * L ≤ 5 * m * L ^ 3 :=
          Nat.mul_le_mul_left _ (le_trans hL_le_sq hLsq_le_cb)
        have hb' : m ^ 2 ≤ m ^ 2 * L ^ 3 := Nat.le_mul_of_pos_right _ (by omega)
        nlinarith only [ha, hb', hm, hLcb]
      dsimp only; rw [Nat.zero_add, Nat.one_mul, hm2]; omega
    | some I =>
      obtain ⟨_, hIA, _, hinj, hovI⟩ := hov_s I hov1
      have hsk := (prop_greedy_tree_skip hett (by omega) I hIA hinj hovI).2.2.2
      have hsk_L : (greedyTreeSkipWithCost I b.ett).2 ≤
          100 * m ^ 2 * L ^ 2 + 90 * m * L ^ 3 + 2 := by
        have hsq := Nat.pow_le_pow_left hlogE 2
        have hcb := Nat.pow_le_pow_left hlogE 3
        have h1 := Nat.mul_le_mul_left (100 * m ^ 2) hsq
        have h2 := Nat.mul_le_mul_left (90 * m) hcb
        omega
      have hlk_c : ∀ k, (tbl.findWithCost k).2 ≤ 2 * m * L + 1 := fun k => by
        have := (tbl.findWithCost_spec k htv).2.2; omega
      have hm2 : m * m = m ^ 2 := by ring
      have htot : (checkAllActiveOverlapWithCost b hm G).2 +
          (greedyTreeSkipWithCost I b.ett).2 + m * m + (2 * m * L + 1) + 1 ≤ C := by
        dsimp only [C]
        have h1 : 100 * m ^ 2 * L ^ 2 ≤ 100 * m ^ 2 * L ^ 3 :=
          Nat.mul_le_mul_left _ hLsq_le_cb
        have h2 : 7 * m * L ≤ 7 * m * L ^ 3 :=
          Nat.mul_le_mul_left _ (le_trans hL_le_sq hLsq_le_cb)
        have h3 : m ^ 2 ≤ m ^ 2 * L ^ 3 := Nat.le_mul_of_pos_right _ (by omega)
        nlinarith only [hov_cL, hsk_L, h1, h2, h3, hm, hm2, hLcb]
      rw [Nat.zero_add, Nat.one_mul]
      cases hopt : (greedyTreeSkipWithCost I b.ett).1.2.2 with
      | none => simp only [hopt]; omega
      | some _ =>
        simp only [hopt]
        have := hlk_c (sortVecToList (greedyTreeSkipWithCost I b.ett).1.1); omega
  | succ fuel' ih =>
    intro G hG_in
    unfold evalGeneralStateWithCost
    dsimp only
    obtain ⟨hov_s, _, hov_c⟩ := checkAllActiveOverlapWithCost_spec hb hm G
    have hov_cL : (checkAllActiveOverlapWithCost b hm G).2 ≤ 5 * m * L + 4 := by
      have h1 : 2 * Nat.log 2 (2 * P.card + 4) + 5 ≤ 5 * L := by omega
      have h2 := Nat.mul_le_mul_left m h1; nlinarith only [hov_c, h2]
    have hlk_c : ∀ k, (tbl.findWithCost k).2 ≤ 2 * m * L + 1 := fun k => by
      have := (tbl.findWithCost_spec k htv).2.2; omega
    have hm2 : m * m = m ^ 2 := by ring
    cases hov1 : (checkAllActiveOverlapWithCost b hm G).1 with
    | some I =>
      obtain ⟨_, hIA, _, hinj, hovI⟩ := hov_s I hov1
      have hsk := (prop_greedy_tree_skip hett (by omega) I hIA hinj hovI).2.2.2
      have hsk_L : (greedyTreeSkipWithCost I b.ett).2 ≤
          100 * m ^ 2 * L ^ 2 + 90 * m * L ^ 3 + 2 := by
        have h1 := Nat.mul_le_mul_left (100 * m ^ 2) (Nat.pow_le_pow_left hlogE 2)
        have h2 := Nat.mul_le_mul_left (90 * m) (Nat.pow_le_pow_left hlogE 3)
        omega
      have htot : (checkAllActiveOverlapWithCost b hm G).2 +
          (greedyTreeSkipWithCost I b.ett).2 + m * m + (2 * m * L + 1) + 1 ≤ C := by
        dsimp only [C]
        have h1 := Nat.mul_le_mul_left (100 * m ^ 2) hLsq_le_cb
        have h2 := Nat.mul_le_mul_left (7 * m) (le_trans hL_le_sq hLsq_le_cb)
        have h3 : m ^ 2 ≤ m ^ 2 * L ^ 3 := Nat.le_mul_of_pos_right _ (by omega)
        nlinarith only [hov_cL, hsk_L, h1, h2, h3, hm, hm2, hLcb]
      have hC_le : C ≤ (fuel' + 1 + 1) * (150 * m ^ 2 + 150 * m + 100) * L ^ 3 := by
        have : C = 1 * ((150 * m ^ 2 + 150 * m + 100) * L ^ 3) := by dsimp only [C]; ring
        have hmul := Nat.mul_le_mul_right ((150 * m ^ 2 + 150 * m + 100) * L ^ 3)
          (show 1 ≤ fuel' + 1 + 1 by omega)
        have hassoc : (fuel' + 1 + 1) * ((150 * m ^ 2 + 150 * m + 100) * L ^ 3) =
            (fuel' + 1 + 1) * (150 * m ^ 2 + 150 * m + 100) * L ^ 3 := by ring
        omega
      cases hopt : (greedyTreeSkipWithCost I b.ett).1.2.2 with
      | none => simp only [hopt]; omega
      | some _ =>
        simp only [hopt]
        have := hlk_c (sortVecToList (greedyTreeSkipWithCost I b.ett).1.1); omega
    | none =>
      dsimp only
      obtain ⟨hq_eq, hq_c⟩ := prop_next_greedy_state hd (by omega : 1 ≤ m) G hG_in
      rw [← ht2, ← ht1] at hq_eq hq_c
      have hq_cL : (nextGreedyStateWithCost b.t2 b.t1 (by omega) G).2 ≤ 30 * m * L ^ 2 + 2 := by
        have hsq : (Nat.log 2 (P.card + 1) + 5) ^ 2 ≤ L ^ 2 := Nat.pow_le_pow_left (by omega) 2
        have := Nat.mul_le_mul_left (30 * m) hsq; omega
      have hstep_C : (checkAllActiveOverlapWithCost b hm G).2 +
          (nextGreedyStateWithCost b.t2 b.t1 (by omega) G).2 +
          (2 * L + 1) + (2 * L + 1) + (2 * L + 1) + m * m + m + (2 * m * L + 1) + 1 ≤ C := by
        dsimp only [C]
        have h1 := Nat.mul_le_mul_left (30 * m) hLsq_le_cb
        have h2 := Nat.mul_le_mul_left (7 * m) (le_trans hL_le_sq hLsq_le_cb)
        have h3 : m ^ 2 ≤ m ^ 2 * L ^ 3 := Nat.le_mul_of_pos_right _ (by omega)
        have h4 : 6 * L ≤ 6 * L ^ 3 := Nat.mul_le_mul_left 6 (le_trans hL_le_sq hLsq_le_cb)
        nlinarith only [hov_cL, hq_cL, h1, h2, h3, h4, hm, hm2, hLcb]
      have h1_le : C ≤ (fuel' + 1 + 1) * (150 * m ^ 2 + 150 * m + 100) * L ^ 3 := by
        have hmul := Nat.mul_le_mul_right ((150 * m ^ 2 + 150 * m + 100) * L ^ 3)
          (show 1 ≤ fuel' + 1 + 1 by omega)
        have hassoc : (fuel' + 1 + 1) * ((150 * m ^ 2 + 150 * m + 100) * L ^ 3) =
            (fuel' + 1 + 1) * (150 * m ^ 2 + 150 * m + 100) * L ^ 3 := by ring
        dsimp only [C] at *; omega
      have hsucc_C : C + (fuel' + 1) * (150 * m ^ 2 + 150 * m + 100) * L ^ 3 =
          (fuel' + 1 + 1) * (150 * m ^ 2 + 150 * m + 100) * L ^ 3 := by
        dsimp only [C]; ring
      cases hq1 : (nextGreedyStateWithCost b.t2 b.t1 (by omega) G).1 with
      | none => dsimp only; omega
      | some p =>
        rcases p with ⟨Iplus, Graw⟩
        dsimp only
        have hnext_s : nextGreedyState P (by omega) G = some (Iplus, Graw) := hq_eq.symm.trans hq1
        obtain ⟨hn_eq, hGraw_eq⟩ := nextGreedyState_eq_some_iff.mp hnext_s
        have hIp_in : Iplus ∈ P := (slotSimList_partTail_some (by omega) hn_eq).1
        have hG1_in : ∀ j I, sortVec Graw j = Slot.real I → I ∈ P := by
          intro j I hI
          obtain ⟨i, hi⟩ := (mem_range_sortVec_iff Graw (Slot.real I)).mp ⟨j, hI⟩
          rw [hGraw_eq] at hi
          cases hlat : latestAvailSlot m G Iplus with
          | none => rw [slotStep_of_none hlat] at hi; exact hG_in i I hi
          | some js =>
            rw [slotStep_of_some hlat] at hi; dsimp only at hi
            by_cases hij : i = js
            · subst hij; rw [Function.update_self, Slot.real.injEq] at hi; exact hi ▸ hIp_in
            · rw [Function.update_of_ne hij] at hi; exact hG_in i I hi
        have hqA_c : (b.actMap.findWithCost Iplus).2 ≤ 2 * L + 1 := by
          have := (b.actMap.findWithCost_spec Iplus hact_v).2.2; omega
        split_ifs with hna
        · dsimp only; have := hlk_c (sortVecToList Graw); omega
        · cases hGm : G ⟨m - 1, by omega⟩ with
          | orig _ =>
            dsimp only
            have hrec := ih (sortVec Graw) hG1_in
            omega
          | real Im =>
            dsimp only
            split_ifs with hcomp
            · have hqR_c : (b.fmr.findWithCost (G ⟨0, by omega⟩)).2 ≤ 2 * L + 1 := by
                have := (b.fmr.findWithCost_spec (G ⟨0, by omega⟩) hfmr_v).2.2; omega
              cases hqR : (b.fmr.findWithCost (G ⟨0, by omega⟩)).1 with
              | none => dsimp only; omega
              | some row =>
                dsimp only
                have hG0_in : G ⟨0, by omega⟩ ∈ partSlots P := by
                  have hne : (b.fmr.findWithCost (G ⟨0, by omega⟩)).1 ≠ none := by
                    rw [hqR]; simp
                  have hmem := (b.fmr.findWithCost_spec (G ⟨0, by omega⟩) hfmr_v).1.not.mp hne
                  rw [not_not, hfmr_k] at hmem; exact hmem
                obtain ⟨row', hrow', hrv_row, hrk_row, _, _⟩ := hfmr_rows (G ⟨0, by omega⟩) hG0_in
                have hreq : row = row' := Option.some.inj (hqR.symm.trans hrow')
                subst hreq
                have hrow_h : row.cachedHeight ≤ 2 * L := by
                  have h1 := hrv_row.cachedHeight_le_two_mul_log
                  have h2 : (AVLMap.keys row).card + 1 ≤ 2 * P.card + 4 := by rw [hrk_row]; omega
                  have h3 := Nat.log_mono_right (b := 2) h2; omega
                have hqF_c : (row.findWithCost Iplus).2 ≤ 2 * L + 1 := by
                  have := (row.findWithCost_spec Iplus hrv_row).2.2; omega
                cases hqF : (row.findWithCost Iplus).1 with
                | none => dsimp only; omega
                | some triple =>
                  rcases triple with ⟨optIpp, cntF, IlF⟩
                  cases optIpp with
                  | none => dsimp only; omega
                  | some Ipp =>
                    dsimp only
                    have := hlk_c (sortVecToList
                      (slotStep m (Function.update Graw ⟨m - 1, by omega⟩ (Slot.real IlF)) Ipp).1)
                    omega
            · cases hlat : latestAvailSlot m G Iplus with
              | none => dsimp only; omega
              | some jstar =>
                dsimp only
                split_ifs with hjpos
                · dsimp only; have := hlk_c (sortVecToList Graw); omega
                · dsimp only
                  have hrec := ih (sortVec Graw) hG1_in
                  omega

/-- Case `(***)-overlap` specification of `evalGeneralStateWithCost`, valid for ANY `fuel : ℕ`
(including `fuel = 0`) because `checkAllActiveOverlapWithCost` runs before matching `fuel`. -/
private theorem evalGeneralStateWithCost_overlap_spec {P : Finset (Interval α)}
    {b : GeneralPartBase α} (hb : b.Rep P) {m : ℕ} (hm : 3 ≤ m)
    {tbl : AVLMap (List (Slot α)) (List (Slot α) × ℕ)}
    (fuel : ℕ) {G : Fin m → Slot α} {I : Fin m → Interval α}
    (hvG : ValidGeneralState P (by omega) G)
    (htbl : GenTblRep P hm tbl (stateRankSum P G))
    (hov1 : (checkAllActiveOverlapWithCost b hm G).1 = some I) :
    let res := evalGeneralStateWithCost b hm tbl fuel G
    (res.1.1 : Multiset (Slot α)) =
      slotsMultiset (slotSimList m G (partTail P (by omega) G)).1 ∧
    res.1.2 = (slotSimList m G (partTail P (by omega) G)).2 := by
  have hett := hb.2.2.1
  obtain ⟨hov_s, _, _⟩ := checkAllActiveOverlapWithCost_spec hb hm G
  obtain ⟨hGI, hIA, hsm, hinj, hovI⟩ := hov_s I hov1
  unfold evalGeneralStateWithCost
  dsimp only
  rw [hov1]
  dsimp only
  clear hov1 hov_s
  have hG_eq : G = fun j => Slot.real (I j) := funext hGI
  subst hG_eq
  obtain ⟨hsk_anc, hsk_some, hsk_none, _⟩ :=
    prop_greedy_tree_skip hett (by omega : 1 ≤ m) I hIA hinj hovI
  have hneU : (Finset.univ.image I).Nonempty :=
    Finset.image_nonempty.mpr ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  set Imax := (Finset.univ.image I).max' hneU
  have hImax_eq : Imax = I ⟨m - 1, by omega⟩ := by
    apply le_antisymm
    · rw [Finset.max'_le_iff]; intro K hK; rw [Finset.mem_image] at hK
      obtain ⟨j, _, rfl⟩ := hK
      exact hsm.monotone (Fin.mk_le_mk.mpr (by have := j.2; omega))
    · exact Finset.le_max' (Finset.univ.image I) (I ⟨m - 1, by omega⟩)
        (Finset.mem_image.mpr ⟨⟨m - 1, by omega⟩, Finset.mem_univ _, rfl⟩)
  have hpt : partTail P (by omega) (fun j => Slot.real (I j)) =
      (P.filter (fun K => Imax < K)).sort (· ≤ ·) :=
    partTail_of_some P (by rw [stateMaxReal_of_mono (by omega) hvG.1, hImax_eq])
  cases hanc : (greedyTreeSkipWithCost I b.ett).1.2.2 with
  | none =>
    dsimp only
    have hIstar_none : earliestCommonAnc P I = none := hsk_anc.symm.trans hanc
    obtain ⟨hs1, hs2⟩ := hsk_none hIstar_none
    rw [hpt]
    refine ⟨?_, hs2⟩
    exact (sortVecToList_perm _).trans (congrArg slotsMultiset hs1)
  | some Kstar =>
    dsimp only
    have hIstar_some : earliestCommonAnc P I = some Kstar := hsk_anc.symm.trans hanc
    obtain ⟨hs1, hs2, hjK, _⟩ := hsk_some Kstar hIstar_some
    obtain ⟨hvG2, hcomp2⟩ :=
      skip_at_star_isCompressibleSlot (by omega) hvG hIA hinj hovI hIstar_some
    have hImax_lt_K : Imax < Kstar := by
      obtain ⟨hKA, ⟨j₁, j₂, hjne, hch₁, hch₂⟩, _⟩ := earliestCommonAnc_eq_some_iff.mp hIstar_some
      have hle₁ := greedyChain_mem_le_self_two hch₁
      have hle₂ := greedyChain_mem_le_self_two hch₂
      have hex : ∃ j' : Fin m, I j' < Kstar ∧ Kstar ∈ greedyChain (activeSet P) (I j') := by
        rcases eq_or_lt_of_le hle₁ with heq₁ | hlt₁
        · rcases eq_or_lt_of_le hle₂ with heq₂ | hlt₂
          · exact False.elim (hjne (hinj (heq₁.trans heq₂.symm)))
          · exact ⟨j₂, hlt₂, hch₂⟩
        · exact ⟨j₁, hlt₁, hch₁⟩
      obtain ⟨j', hj'_lt, hch'⟩ := hex
      have hcomp_j' : (I j').finish ≤ Kstar.start := by
        cases hc : greedyChain (activeSet P) (I j') with
        | nil => rw [hc] at hch'; cases hch'
        | cons hd0 tl0 =>
          have hhd : hd0 = I j' :=
            Option.some.inj (by rw [← greedyChain_head? (activeSet P) (I j'), hc]; rfl)
          subst hhd; rw [hc] at hch'
          rcases List.mem_cons.mp hch' with rfl | htl0
          · exact False.elim (lt_irrefl _ hj'_lt)
          · have hpwc := greedyChain_pairwise_compatible (activeSet P) (I j')
            rw [hc] at hpwc
            exact (List.pairwise_cons.mp hpwc).1 Kstar htl0
      have hov_max : ¬ Compatible (I j') Imax := by
        rw [hImax_eq]; exact hovI j' ⟨m - 1, by omega⟩
      have hst_lt : Imax.start < (I j').finish := by
        by_contra hge; exact hov_max (Or.inl (le_of_not_gt hge))
      have hImax_s_lt : Imax.start < Kstar.start := lt_of_lt_of_le hst_lt hcomp_j'
      by_contra hnotlt
      have hKle : Kstar ≤ Imax := le_of_not_gt hnotlt
      have hKne : Kstar ≠ Imax := fun h => by rw [h] at hImax_s_lt; exact lt_irrefl _ hImax_s_lt
      have hImax_A : Imax ∈ activeSet P := hImax_eq ▸ hIA ⟨m - 1, by omega⟩
      exact (mem_activeSet_iff.mp hImax_A).2 Kstar (activeSet_subset P hKA) hKne
        ⟨le_of_lt hImax_s_lt, Interval.finish_le_of_le hKle⟩
    have hsplit_K : (P.filter (fun K => Imax < K)).sort (· ≤ ·) =
        (P.filter (fun K => Imax < K ∧ K ≤ Kstar)).sort (· ≤ ·) ++
        (P.filter (fun K => Kstar < K)).sort (· ≤ ·) := by
      have hnd2 : ((P.filter (fun K => Imax < K ∧ K ≤ Kstar)).sort (· ≤ ·) ++
          (P.filter (fun K => Kstar < K)).sort (· ≤ ·)).Nodup := by
        rw [List.nodup_append]
        refine ⟨Finset.sort_nodup _ _, Finset.sort_nodup _ _, fun a ha b hb heq => ?_⟩
        subst heq; rw [Finset.mem_sort, Finset.mem_filter] at ha hb
        exact not_lt_of_ge ha.2.2 hb.2
      have hperm : ((P.filter (fun K => Imax < K)).sort (· ≤ ·)).Perm
          ((P.filter (fun K => Imax < K ∧ K ≤ Kstar)).sort (· ≤ ·) ++
           (P.filter (fun K => Kstar < K)).sort (· ≤ ·)) :=
        (List.perm_ext_iff_of_nodup (Finset.sort_nodup _ _) hnd2).mpr fun x => by
          simp only [Finset.mem_sort, Finset.mem_filter, List.mem_append]
          constructor
          · rintro ⟨hxP, hxgt⟩
            by_cases hle : x ≤ Kstar
            · exact Or.inl ⟨hxP, hxgt, hle⟩
            · exact Or.inr ⟨hxP, lt_of_not_ge hle⟩
          · rintro (⟨hxP, hxgt, _⟩ | ⟨hxP, hxgt⟩)
            · exact ⟨hxP, hxgt⟩
            · exact ⟨hxP, lt_trans hImax_lt_K hxgt⟩
      have hpw2 : ((P.filter (fun K => Imax < K ∧ K ≤ Kstar)).sort (· ≤ ·) ++
          (P.filter (fun K => Kstar < K)).sort (· ≤ ·)).Pairwise (· ≤ ·) := by
        rw [List.pairwise_append]
        refine ⟨Finset.pairwise_sort _ _, Finset.pairwise_sort _ _, fun a ha b hb => ?_⟩
        rw [Finset.mem_sort, Finset.mem_filter] at ha hb
        exact le_of_lt (lt_of_le_of_lt ha.2.2 hb.2)
      exact hperm.eq_of_pairwise (fun _ _ _ _ a b => le_antisymm a b)
        (Finset.pairwise_sort _ _) hpw2
    set S_end := fun j : Fin m => Slot.real (skipChainLast P (some Kstar) (I j))
    have hsk_eq_step : (greedyTreeSkipWithCost I b.ett).1.1 = (slotStep m S_end Kstar).1 := by
      have hL_sp : (P.filter (fun K => Imax < K ∧ K ≤ Kstar)).sort (· ≤ ·) =
          (P.filter (fun K => Imax < K ∧ beforeAnc (some Kstar) K)).sort (· ≤ ·) ++ [Kstar] := by
        have hKstar_P : Kstar ∈ P :=
          activeSet_subset P (earliestCommonAnc_eq_some_iff.mp hIstar_some).1
        have hnd2 : ((P.filter (fun K => Imax < K ∧ beforeAnc (some Kstar) K)).sort (· ≤ ·) ++
            [Kstar]).Nodup := by
          rw [List.nodup_append]
          refine ⟨Finset.sort_nodup _ _, List.nodup_singleton _, fun a ha b hb heq => ?_⟩
          rw [List.mem_singleton] at hb; rw [hb] at heq; rw [heq] at ha
          rw [Finset.mem_sort, Finset.mem_filter] at ha
          exact lt_irrefl _ (ha.2.2 Kstar rfl)
        have hperm : ((P.filter (fun K => Imax < K ∧ K ≤ Kstar)).sort (· ≤ ·)).Perm
            ((P.filter (fun K => Imax < K ∧ beforeAnc (some Kstar) K)).sort (· ≤ ·) ++
              [Kstar]) :=
          (List.perm_ext_iff_of_nodup (Finset.sort_nodup _ _) hnd2).mpr fun x => by
            simp only [Finset.mem_sort, Finset.mem_filter, List.mem_append, List.mem_singleton]
            constructor
            · rintro ⟨hxP, hxgt, hxle⟩
              rcases eq_or_lt_of_le hxle with rfl | hxlt
              · exact Or.inr rfl
              · exact Or.inl ⟨hxP, hxgt, fun _ h => by cases h; exact hxlt⟩
            · rintro (⟨hxP, hxgt, hxb⟩ | rfl)
              · exact ⟨hxP, hxgt, le_of_lt (hxb Kstar rfl)⟩
              · exact ⟨hKstar_P, hImax_lt_K, le_rfl⟩
        have hpw2 : ((P.filter (fun K => Imax < K ∧ beforeAnc (some Kstar) K)).sort (· ≤ ·) ++
            [Kstar]).Pairwise (· ≤ ·) := by
          rw [List.pairwise_append]
          refine ⟨Finset.pairwise_sort _ _, List.pairwise_singleton _ _, fun a ha b hb => ?_⟩
          rw [List.mem_singleton] at hb; rw [hb]
          rw [Finset.mem_sort, Finset.mem_filter] at ha
          exact le_of_lt (ha.2.2 Kstar rfl)
        exact hperm.eq_of_pairwise (fun _ _ _ _ a b => le_antisymm a b)
          (Finset.pairwise_sort _ _) hpw2
      have hskip_bef := (lemma_greedy_tree_skip (by omega : 1 ≤ m) I hIA hinj hovI).1
      rw [hs1, hL_sp, slotSimList_append]
      dsimp only
      have h1 : (slotSimList m (fun j => Slot.real (I j))
          ((P.filter (fun K => Imax < K ∧ beforeAnc (some Kstar) K)).sort (· ≤ ·))).1 =
          S_end := funext fun j => by have := hskip_bef j; rw [hIstar_some] at this; exact this
      rw [h1]; rfl
    set G2 := sortVec (slotStep m S_end Kstar).1
    have hG2_eq : sortVecToList (greedyTreeSkipWithCost I b.ett).1.1 = sortVecToList G2 := by
      rw [hsk_eq_step]
      dsimp only [G2]
      rw [sortVecToList_eq_of_mono (sortVec_mono _), sortVec_map_finRange]
    have hrank_lt : stateRankSum P (fun j => Slot.real (I j)) < stateRankSum P G2 := by
      have hms2 := slotsMultiset_sortVec (slotStep m S_end Kstar).1
      rw [← stateRankSum_eq_of_multiset P hms2.symm, ← hsk_eq_step, hs1]
      obtain ⟨jK, hjK_eq⟩ := hjK
      rw [hs1] at hjK_eq
      have hmem2 : ∀ j, (slotSimList m (fun j => Slot.real (I j))
          ((P.filter (fun K => Imax < K ∧ K ≤ Kstar)).sort (· ≤ ·))).1 j ∈ partSlots P := by
        intro j
        have h0 : (slotSimList m (fun j => Slot.real (I j))
            ((P.filter (fun K => Imax < K ∧ K ≤ Kstar)).sort (· ≤ ·))).1 j ∈
            slotsMultiset G2 := by
          rw [hms2, ← hsk_eq_step, hs1]
          exact Multiset.mem_coe.mpr (List.mem_map.mpr ⟨j, List.mem_finRange j, rfl⟩)
        rw [slotsMultiset_eq_map, Multiset.mem_coe, List.mem_map] at h0
        obtain ⟨q, _, hq⟩ := h0; exact hq ▸ (hvG2.2.1 q).1
      apply stateRankSum_lt_of_pointwise_lt (fun j => (hvG.2.1 j).1) hmem2
        (fun j => slotSimList_pointwise_le
          ((P.filter (fun K => Imax < K ∧ K ≤ Kstar)).sort (· ≤ ·))
          (fun k => Slot.real (I k)) j) (j₀ := jK)
      rw [hjK_eq]
      have hleI : I jK ≤ Imax :=
        Finset.le_max' (Finset.univ.image I) (I jK)
          (Finset.mem_image.mpr ⟨jK, Finset.mem_univ _, rfl⟩)
      exact show I jK < Kstar from lt_of_le_of_lt hleI hImax_lt_K
    obtain ⟨exL, cTail, hlk, hexL, hcTail⟩ := htbl.2.2 G2 hvG2 hcomp2 hrank_lt
    rw [← hG2_eq] at hlk
    rw [hlk]
    dsimp only
    have hpt2 : partTail P (by omega) G2 = (P.filter (fun K => Kstar < K)).sort (· ≤ ·) := by
      have hsr : stateMaxReal (by omega) G2 = some Kstar := by
        rw [stateMaxReal_of_mono (by omega) hvG2.1]
        have hK_r : ∃ q, G2 q = Slot.real Kstar := by
          obtain ⟨jK, hjK_eq⟩ := hjK; rw [hsk_eq_step] at hjK_eq
          exact (mem_range_sortVec_iff (slotStep m S_end Kstar).1 (Slot.real Kstar)).mpr
            ⟨jK, hjK_eq⟩
        obtain ⟨qK, hqK⟩ := hK_r
        have hle1 : Slot.real Kstar ≤ G2 ⟨m - 1, by omega⟩ :=
          hqK ▸ hvG2.1 (Fin.mk_le_mk.mpr (by have := qK.2; omega))
        have hle2 : G2 ⟨m - 1, by omega⟩ ≤ Slot.real Kstar := by
          obtain ⟨k, hk⟩ := (mem_range_sortVec_iff (slotStep m S_end Kstar).1
            (G2 ⟨m - 1, by omega⟩)).mp ⟨⟨m - 1, by omega⟩, rfl⟩
          rw [← hk]
          have hskip_lt : skipChainLast P (some Kstar) (I k) < Kstar := by
            rw [skipChainLast_eq_getLastD]
            cases hgl : (skipChainPrefix P (some Kstar) (I k)).getLast? with
            | none =>
              dsimp only [Option.getD]
              exact lt_of_le_of_lt (Finset.le_max' (Finset.univ.image I) (I k)
                (Finset.mem_image.mpr ⟨k, Finset.mem_univ _, rfl⟩)) hImax_lt_K
            | some x =>
              dsimp only [Option.getD]
              have hm := List.mem_of_getLast? hgl
              rw [skipChainPrefix_eq_filter] at hm
              exact (of_decide_eq_true (List.mem_filter.mp hm).2) Kstar rfl
          cases hl : latestAvailSlot m S_end Kstar with
          | none => rw [slotStep_of_none hl]; exact le_of_lt hskip_lt
          | some js =>
            rw [slotStep_of_some hl]
            dsimp only
            by_cases hkj : k = js
            · subst hkj; rw [Function.update_self]
            · rw [Function.update_of_ne hkj]; exact le_of_lt hskip_lt
        rw [le_antisymm hle2 hle1]
      exact partTail_of_some P hsr
    rw [hpt, hsplit_K, slotSimList_append]
    dsimp only
    have hms_G2 : slotsMultiset G2 =
        slotsMultiset (slotSimList m (fun j => Slot.real (I j))
          ((P.filter (fun K => Imax < K ∧ K ≤ Kstar)).sort (· ≤ ·))).1 := by
      rw [← hs1, hsk_eq_step]; exact slotsMultiset_sortVec _
    have hms_tail := slotSimList_multiset hms_G2 ((P.filter (fun K => Kstar < K)).sort (· ≤ ·))
    rw [hpt2] at hexL hcTail
    refine ⟨hexL.trans hms_tail.2, ?_⟩
    rw [hs2, hcTail, hms_tail.1]

/-- Exact correctness of `evalGeneralStateWithCost` for any `ValidGeneralState` `G` when `tbl`
satisfies `GenTblRep P hm tbl (stateRankSum P G)` and `fuel ≥ lastNonActPlusOne P G + 1`. -/
theorem evalGeneralStateWithCost_spec {P : Finset (Interval α)} (hd : DistinctEndpoints P)
    {b : GeneralPartBase α} (hb : b.Rep P) {m : ℕ} (hm : 3 ≤ m)
    {tbl : AVLMap (List (Slot α)) (List (Slot α) × ℕ)} :
    ∀ (fuel : ℕ) (G : Fin m → Slot α),
      ValidGeneralState P (by omega) G →
      GenTblRep P hm tbl (stateRankSum P G) →
      lastNonActPlusOne P G < fuel →
      let res := evalGeneralStateWithCost b hm tbl fuel G
      (res.1.1 : Multiset (Slot α)) =
        slotsMultiset (slotSimList m G (partTail P (by omega) G)).1 ∧
      res.1.2 = (slotSimList m G (partTail P (by omega) G)).2 := by
  have ⟨ht2, ht1, _, _, hact_v, hact_k, _, _, hfmr_rows, _, _⟩ := hb
  intro fuel
  induction fuel with
  | zero => intro G _ _ hlt; omega
  | succ fuel' ih =>
    intro G hvG htbl hfuel
    cases hov1 : (checkAllActiveOverlapWithCost b hm G).1 with
    | some I =>
      exact evalGeneralStateWithCost_overlap_spec hb hm (fuel' + 1) hvG htbl hov1
    | none =>
      unfold evalGeneralStateWithCost
      dsimp only
      rw [hov1]
      have hG_in : ∀ j I, G j = Slot.real I → I ∈ P := fun _ _ h => hvG.real_mem h
      -- Not `(***)-overlap`: call `nextGreedyStateWithCost`!
      dsimp only
      obtain ⟨hq_eq, _⟩ := prop_next_greedy_state hd (by omega : 1 ≤ m) G hG_in
      rw [← ht2, ← ht1] at hq_eq
      cases hq1 : (nextGreedyStateWithCost b.t2 b.t1 (by omega) G).1 with
      | none =>
        dsimp only
        have hnone : nextAcceptedInPart P (by omega) G = none :=
          nextGreedyState_eq_none_iff.mp (hq_eq.symm.trans hq1)
        rw [slotSimList_partTail_none (by omega) hnone]
        exact ⟨sortVecToList_perm G, rfl⟩
      | some p =>
        rcases p with ⟨Iplus, Graw⟩
        dsimp only
        have hng : nextGreedyState P (by omega) G = some (Iplus, Graw) := hq_eq.symm.trans hq1
        obtain ⟨hnext, hGraw⟩ := nextGreedyState_eq_some_iff.mp hng
        obtain ⟨hIP, hIav, hIgt, _, _, hsplit_next⟩ :=
          slotSimList_partTail_some (by omega) hnext
        obtain ⟨hvG1, hlast1, hlt_all⟩ := validGeneralState_nextGreedyState hvG hnext
        set G1 := sortVec Graw
        have hG1_raw : G1 = sortVec (slotStep m G Iplus).1 := by dsimp only [G1]; rw [hGraw]
        have hvG1' : ValidGeneralState P (by omega) G1 := hG1_raw.symm ▸ hvG1
        have hrank_G1 : stateRankSum P G < stateRankSum P G1 := by
          have hms1 := slotsMultiset_sortVec Graw
          rw [← stateRankSum_eq_of_multiset P hms1.symm, hGraw]
          cases hlat : latestAvailSlot m G Iplus with
          | none => obtain ⟨j, hj⟩ := hIav; exact absurd hj (latestAvailSlot_eq_none_iff.mp hlat j)
          | some js =>
            have hs : (slotStep m G Iplus).1 = Function.update G js (Slot.real Iplus) := by
              rw [slotStep_of_some hlat]
            rw [hs]
            exact stateRankSum_lt_of_update (fun j => (hvG.2.1 j).1) (mem_partSlots_real hIP)
              (hlt_all js)
        have hpt1 : partTail P (by omega) G1 = (P.filter (fun K => Iplus < K)).sort (· ≤ ·) :=
          partTail_of_some P (by rw [stateMaxReal_of_mono (by omega) hvG1'.1, hG1_raw, hlast1])
        have hms_G1 : slotsMultiset G1 = slotsMultiset (slotStep m G Iplus).1 := by
          rw [← hGraw]; exact slotsMultiset_sortVec Graw
        have hsim_G1 := slotSimList_multiset hms_G1 ((P.filter (fun K => Iplus < K)).sort (· ≤ ·))
        have hact_iff : (b.actMap.findWithCost Iplus).1.isNone = true ↔ Iplus ∉ activeSet P := by
          cases hf : (b.actMap.findWithCost Iplus).1 with
          | none =>
            have hno := (b.actMap.findWithCost_spec Iplus hact_v).1.mp hf
            rw [hact_k] at hno; simp [hno]
          | some _ =>
            have hin : Iplus ∈ AVLMap.keys b.actMap := by
              by_contra hno; have := (b.actMap.findWithCost_spec Iplus hact_v).1.mpr hno
              rw [hf] at this; cases this
            rw [hact_k] at hin; simp [hin]
        split_ifs with hna
        · -- Case `(*)` / `(**)(1)`: `Iplus ∉ activeSet P`!
          have hinact : Iplus ∉ activeSet P := hact_iff.mp hna
          have hcomp1 : IsCompressibleSlot P (by omega) G1 :=
            hG1_raw.symm ▸ inactive_next_isCompressibleSlot hd (by omega) hvG hnext hinact
          obtain ⟨exL, cTail, hlk, hexL, hcTail⟩ := htbl.2.2 G1 hvG1' hcomp1 hrank_G1
          have hL1 : sortVecToList Graw = sortVecToList G1 := by
            rw [sortVecToList_eq_of_mono hvG1'.1]; exact (sortVec_map_finRange Graw).symm
          rw [hL1, hlk]; dsimp only
          rw [hsplit_next]; dsimp only
          rw [hpt1] at hexL hcTail
          refine ⟨hexL.trans hsim_G1.2, by rw [hcTail, hsim_G1.1]; omega⟩
        · -- `Iplus ∈ activeSet P`!
          have hIpA : Iplus ∈ activeSet P := by
            by_contra hno; exact hna (hact_iff.mpr hno)
          have htbl1 : GenTblRep P hm tbl (stateRankSum P G1) :=
            ⟨htbl.1, htbl.2.1, fun H hvH hcH hltH => htbl.2.2 H hvH hcH (lt_trans hrank_G1 hltH)⟩
          cases hGm : G ⟨m - 1, by omega⟩ with
          | orig u =>
            -- Case `2a`: all slots are `orig`, `lastNonActPlusOne P G = m`, `lastNonActPlusOne P G1
            -- ≤ m - 1`
            dsimp only
            have hna_G : lastNonActPlusOne P G = m := by
              apply le_antisymm (lastNonActPlusOne_le_m P G)
              by_contra hlt
              have hle : lastNonActPlusOne P G ≤ m - 1 := by omega
              obtain ⟨X, _, hX⟩ := (lastNonActPlusOne_le_iff P G (m - 1)).mp hle ⟨m - 1, by omega⟩
                (by dsimp only; omega)
              rw [hGm] at hX; cases hX
            have hna_G1 : lastNonActPlusOne P G1 ≤ m - 1 :=
              (lastNonActPlusOne_le_iff P G1 (m - 1)).mpr fun j hj => by
                have hjeq : j = ⟨m - 1, by omega⟩ := Fin.ext (by have := j.2; dsimp only; omega)
                rw [hjeq, hG1_raw]; exact ⟨Iplus, hIpA, hlast1⟩
            obtain ⟨hrec1, hrec2⟩ := ih G1 hvG1' htbl1 (by omega)
            rw [hsplit_next]; dsimp only
            rw [hpt1] at hrec1 hrec2
            exact ⟨hrec1.trans hsim_G1.2, by rw [hrec2, hsim_G1.1]; omega⟩
          | real Im =>
            dsimp only
            split_ifs with hcomp
            · -- Case `(**)(4)`: `Im.finish ≤ Iplus.start` -> FMR lookup!
              have hImlt : Im < Iplus :=
                hIgt Im (by rw [stateMaxReal_of_mono (by omega) hvG.1, hGm])
              obtain ⟨row, hrow_f, _, _, _, hrow_ok⟩ := hfmr_rows (G ⟨0, by omega⟩)
                (hvG.2.1 ⟨0, by omega⟩).1
              rw [hrow_f]; dsimp only
              have hdom_Ip : ∀ X ∈ P, Iplus ≤ X → ∀ K ∈ P, X < K → X.finish ≤ K.start →
                  Slot.avail (G ⟨0, by omega⟩) K := by
                intro X hXP hIpX K hKP _ hcompXK
                have hle0 : G ⟨0, by omega⟩ ≤ Slot.real X := by
                  have h1 : G ⟨0, by omega⟩ ≤ G ⟨m - 1, by omega⟩ :=
                    hvG.1 (Fin.mk_le_mk.mpr (Nat.zero_le _))
                  rw [hGm] at h1
                  have hImX : Im < X := lt_of_lt_of_le hImlt hIpX
                  exact le_trans h1 (show Slot.real Im ≤ Slot.real X from le_of_lt hImX)
                exact slot_avail_of_le hle0 (hvG.2.1 ⟨0, by omega⟩).2.2
                  (fun Y hY => (Slot.real.inj hY) ▸ hXP) hKP hcompXK
              have hfmr_lk := hrow_ok Iplus hIP hdom_Ip
              rw [hfmr_lk]
              -- Show `Graw = Function.update G (m - 1) (Slot.real Iplus)`
              have hlat1 : latestAvailSlot m G Iplus = some ⟨m - 1, by omega⟩ := by
                have hav : Slot.avail (G ⟨m - 1, by omega⟩) Iplus := by rw [hGm]; exact hcomp
                cases h : latestAvailSlot m G Iplus with
                | none => exact absurd hav (latestAvailSlot_eq_none_iff.mp h ⟨m - 1, by omega⟩)
                | some js =>
                  by_cases heq : js = ⟨m - 1, by omega⟩
                  · rw [heq]
                  · have hle := (latestAvailSlot_spec h).2 ⟨m - 1, by omega⟩ hav
                    have h1 : G js ≤ G ⟨m - 1, by omega⟩ :=
                      hvG.1 (Fin.mk_le_mk.mpr (by have := js.2; omega))
                    rcases eq_or_lt_of_le h1 with heqG | hltG
                    · exact False.elim (heq (hvG.2.2.1 _ _ Im (heqG.trans hGm) hGm))
                    · exact absurd hltG (not_lt_of_ge hle)
              have hGraw_eq : Graw = Function.update G ⟨m - 1, by omega⟩ (Slot.real Iplus) := by
                rw [hGraw, slotStep_of_some hlat1]
              set tail1 := (P.filter (fun K => Iplus < K)).sort (· ≤ ·)
              have hpw_tail1 : tail1.Pairwise (· < ·) :=
                ((Finset.pairwise_sort _ _).and (Finset.sort_nodup _ _)).imp
                  fun ⟨h1, h2⟩ => lt_of_le_of_ne h1 h2
              have hG1_max : ∀ j : Fin m, j ≠ ⟨m - 1, by omega⟩ → ∀ X, Iplus ≤ X →
                  Graw j < Slot.real X := by
                intro j hj X hIX
                rw [hGraw_eq, Function.update_of_ne hj]
                have hle : G j ≤ G ⟨m - 1, by omega⟩ :=
                  hvG.1 (Fin.mk_le_mk.mpr (by have := j.2; omega))
                rw [hGm] at hle
                have hlt : Im < X := lt_of_lt_of_le hImlt hIX
                exact lt_of_le_of_lt hle hlt
              have hG1_min_av : ∀ K ∈ tail1,
                  (∃ j : Fin m, j ≠ ⟨m - 1, by omega⟩ ∧ Slot.avail (Graw j) K) ↔
                    Slot.avail (G ⟨0, by omega⟩) K := by
                intro K hK
                have hKP : K ∈ P := (Finset.mem_filter.mp ((Finset.mem_sort _).mp hK)).1
                constructor
                · rintro ⟨j, hj, hav⟩
                  rw [hGraw_eq, Function.update_of_ne hj] at hav
                  exact slot_avail_of_le (hvG.1 (Fin.mk_le_mk.mpr (Nat.zero_le _)))
                    (hvG.2.1 ⟨0, by omega⟩).2.2 (fun X hX => hvG.real_mem hX) hKP hav
                · intro hav
                  have h0ne : (⟨0, by omega⟩ : Fin m) ≠ ⟨m - 1, by omega⟩ := fun h => by
                    have := congrArg Fin.val h; dsimp only at this; omega
                  exact ⟨⟨0, by omega⟩, h0ne, by rw [hGraw_eq,
                    Function.update_of_ne h0ne]; exact hav⟩
              have hfmr_m := fmrScan_eq_m_slotSimList hpw_tail1 (jLast := ⟨m - 1, by omega⟩)
                (G := Graw) (s₁ := G ⟨0, by omega⟩) (I₂ := Iplus)
                (by rw [hGraw_eq, Function.update_self]) hG1_max hG1_min_av
                (fun K hK => (Finset.mem_filter.mp ((Finset.mem_sort _).mp hK)).2)
              cases hfmr_v : fmrFull P (G ⟨0, by omega⟩) Iplus with
              | mk optIpp rest =>
                rcases rest with ⟨cntF, Ilast⟩
                cases optIpp with
                | none =>
                  dsimp only
                  rw [fmrFull_eq_fmrScan] at hfmr_v
                  change fmrScan (G ⟨0, by omega⟩) Iplus tail1 = (none, cntF, Ilast) at hfmr_v
                  dsimp only at hfmr_m
                  rw [hfmr_v] at hfmr_m
                  have hsim_none := hfmr_m.2.1 rfl
                  rw [hsplit_next]; dsimp only
                  rw [← hGraw, hsim_none]
                  exact ⟨sortVecToList_perm _, by dsimp only; omega⟩
                | some Ipp =>
                  dsimp only
                  have hsub4 := subcase4_fmr_isCompressibleSlot hd hm hvG hGm hnext hcomp hfmr_v
                  dsimp only at hsub4
                  obtain ⟨hIp_le_Il, hIl_lt_Ipp, _, hvG2, hcomp2, hsim1, hsim2⟩ := hsub4
                  rw [← hGraw_eq] at hvG2 hcomp2 hsim1 hsim2
                  rw [fmrFull_eq_fmrScan] at hfmr_v
                  change fmrScan (G ⟨0, by omega⟩) Iplus tail1 = (some Ipp, cntF, Ilast) at hfmr_v
                  dsimp only at hfmr_m
                  rw [hfmr_v] at hfmr_m
                  obtain ⟨_, _, _, _, hG0_av_Ipp, _, _, _⟩ := hfmr_m.2.2 Ipp rfl
                  set Gpre := Function.update Graw ⟨m - 1, by omega⟩ (Slot.real Ilast)
                  set G2 := sortVec (slotStep m Gpre Ipp).1
                  have h0ne : (⟨0, by omega⟩ : Fin m) ≠ ⟨m - 1, by omega⟩ := fun h => by
                    have := congrArg Fin.val h; dsimp only at this; omega
                  have hGpre0 : Gpre ⟨0, by omega⟩ = G ⟨0, by omega⟩ := by
                    dsimp only [Gpre]
                    rw [Function.update_of_ne h0ne, hGraw_eq, Function.update_of_ne h0ne]
                  cases hlat2 : latestAvailSlot m Gpre Ipp with
                  | none =>
                    exact absurd (hGpre0.symm ▸ hG0_av_Ipp)
                      (latestAvailSlot_eq_none_iff.mp hlat2 ⟨0, by omega⟩)
                  | some js =>
                    have hstep2 : (slotStep m Gpre Ipp).1 =
                        Function.update Gpre js (Slot.real Ipp) := by
                      rw [slotStep_of_some hlat2]
                    have hstep2_in : ∀ k, (slotStep m Gpre Ipp).1 k ∈ partSlots P := fun k => by
                      obtain ⟨q, hq⟩ := (mem_range_sortVec_iff (slotStep m Gpre Ipp).1
                        ((slotStep m Gpre Ipp).1 k)).mpr ⟨k, rfl⟩
                      exact hq ▸ (hvG2.2.1 q).1
                    have hIm_lt_Il : Slot.real Im < Slot.real Ilast :=
                      show Im < Ilast from lt_of_lt_of_le hImlt hIp_le_Il
                    have hIm_lt_Ipp : Slot.real Im < Slot.real Ipp :=
                      show Im < Ipp from lt_trans hImlt (lt_of_le_of_lt hIp_le_Il hIl_lt_Ipp)
                    have hrank_G2 : stateRankSum P G < stateRankSum P G2 := by
                      rw [← stateRankSum_eq_of_multiset P (slotsMultiset_sortVec _).symm]
                      refine stateRankSum_lt_of_pointwise_lt (fun k => (hvG.2.1 k).1) hstep2_in
                        ?_ (j₀ := js) ?_
                      · intro k
                        by_cases hk1 : k = js
                        · subst hk1; rw [hstep2, Function.update_self]
                          have hle : G k ≤ G ⟨m - 1, by omega⟩ :=
                            hvG.1 (Fin.mk_le_mk.mpr (by have := k.2; omega))
                          rw [hGm] at hle
                          exact le_of_lt (lt_of_le_of_lt hle hIm_lt_Ipp)
                        · by_cases hk2 : k = ⟨m - 1, by omega⟩
                          · subst hk2; rw [hstep2, Function.update_of_ne hk1]
                            simp only [Gpre, Function.update_self]; rw [hGm]
                            exact le_of_lt hIm_lt_Il
                          · rw [hstep2, Function.update_of_ne hk1]
                            dsimp only [Gpre]
                            rw [Function.update_of_ne hk2, hGraw_eq, Function.update_of_ne hk2]
                      · rw [hstep2, Function.update_self]
                        have hle : G js ≤ G ⟨m - 1, by omega⟩ :=
                          hvG.1 (Fin.mk_le_mk.mpr (by have := js.2; omega))
                        rw [hGm] at hle
                        exact lt_of_le_of_lt hle hIm_lt_Ipp
                    obtain ⟨exL, cTail, hlk, hexL, hcTail⟩ := htbl.2.2 G2 hvG2 hcomp2 hrank_G2
                    have hL2 : sortVecToList (slotStep m Gpre Ipp).1 = sortVecToList G2 := by
                      rw [sortVecToList_eq_of_mono hvG2.1]; exact (sortVec_map_finRange _).symm
                    rw [hL2, hlk]; dsimp only
                    have hpt2 : partTail P (by omega) G2 =
                        (P.filter (fun K => Ipp < K)).sort (· ≤ ·) := by
                      have hsr : stateMaxReal (by omega) G2 = some Ipp := by
                        rw [stateMaxReal_of_mono (by omega) hvG2.1]
                        obtain ⟨qI, hqI⟩ := (mem_range_sortVec_iff (slotStep m Gpre Ipp).1
                          (Slot.real Ipp)).mpr ⟨js, by rw [hstep2, Function.update_self]⟩
                        have hle1 : Slot.real Ipp ≤ G2 ⟨m - 1, by omega⟩ :=
                          hqI ▸ hvG2.1 (Fin.mk_le_mk.mpr (by have := qI.2; omega))
                        have hle2 : G2 ⟨m - 1, by omega⟩ ≤ Slot.real Ipp := by
                          obtain ⟨k, hk⟩ := (mem_range_sortVec_iff (slotStep m Gpre Ipp).1
                            (G2 ⟨m - 1, by omega⟩)).mp ⟨⟨m - 1, by omega⟩, rfl⟩
                          rw [← hk, hstep2]
                          by_cases hk1 : k = js
                          · subst hk1; rw [Function.update_self]
                          · by_cases hk2 : k = ⟨m - 1, by omega⟩
                            · subst hk2; rw [Function.update_of_ne hk1]
                              simp only [Gpre, Function.update_self]
                              exact show Slot.real Ilast ≤ Slot.real Ipp from le_of_lt hIl_lt_Ipp
                            · rw [Function.update_of_ne hk1]
                              dsimp only [Gpre]
                              rw [Function.update_of_ne hk2, hGraw_eq, Function.update_of_ne hk2]
                              have hle : G k ≤ G ⟨m - 1, by omega⟩ :=
                                hvG.1 (Fin.mk_le_mk.mpr (by have := k.2; omega))
                              rw [hGm] at hle
                              exact le_of_lt (lt_of_le_of_lt hle hIm_lt_Ipp)
                        rw [le_antisymm hle2 hle1]
                      exact partTail_of_some P hsr
                    rw [hpt2] at hexL hcTail
                    have hms2 := slotSimList_multiset
                      (slotsMultiset_sortVec (slotStep m Gpre Ipp).1)
                      ((P.filter (fun K => Ipp < K)).sort (· ≤ ·))
                    rw [hsplit_next]; dsimp only
                    rw [← hGraw, hsim1, hsim2]
                    exact ⟨hexL.trans hms2.2, by rw [hcTail, hms2.1]; omega⟩
            · -- `Iplus.start < Im.finish` (overlaps `Im`): Subcase `(**)(2)` or `(**)(3)`!
              have hov : Iplus.start < Im.finish := lt_of_not_ge hcomp
              cases hlat : latestAvailSlot m G Iplus with
              | none =>
                obtain ⟨j, hj⟩ := hIav
                exact absurd hj (latestAvailSlot_eq_none_iff.mp hlat j)
              | some jstar =>
                dsimp only
                split_ifs with hjpos
                · -- Case `(**)(2)`: `0 < jstar.1` -> compressible of type `(c)`!
                  have hcomp1 : IsCompressibleSlot P (by omega) G1 :=
                    hG1_raw.symm ▸ subcase2_isCompressibleSlot hm hvG hGm hnext hov hlat hjpos
                  obtain ⟨exL, cTail, hlk, hexL, hcTail⟩ := htbl.2.2 G1 hvG1' hcomp1 hrank_G1
                  have hL1 : sortVecToList Graw = sortVecToList G1 := by
                    rw [sortVecToList_eq_of_mono hvG1'.1]; exact (sortVec_map_finRange Graw).symm
                  rw [hL1, hlk]; dsimp only
                  rw [hsplit_next]; dsimp only
                  rw [hpt1] at hexL hcTail
                  exact ⟨hexL.trans hsim_G1.2, by rw [hcTail, hsim_G1.1]; omega⟩
                · -- Case `(**)(3)`: `jstar = 0`!
                  have hj0 : jstar = ⟨0, by omega⟩ := Fin.ext (by dsimp only; omega)
                  rw [hj0] at hlat
                  have hGraw0 : Graw = Function.update G ⟨0, by omega⟩ (Slot.real Iplus) := by
                    rw [hGraw, slotStep_of_some hlat]
                  have hG1_ls : G1 = fun j : Fin m =>
                      if h : j.1 + 1 < m then G ⟨j.1 + 1, h⟩ else Slot.real Iplus := by
                    dsimp only [G1]; rw [hGraw0]
                    exact sortVec_leftShift (by omega) hvG.1 (hlt_all ⟨m - 1, by omega⟩)
                  by_cases hna0 : lastNonActPlusOne P G = 0
                  · -- All `m` slots of `G` are active! By `subcase3_allActive_pairwiseOverlaps`,
                    -- `G1` is ALL-ACTIVE AND PAIRWISE OVERLAPPING -> hits `(***)` in 0 fuel!
                    have hact_tail : ∀ j : Fin m, 0 < j.1 → ∃ I ∈ activeSet P, G j = Slot.real I :=
                      fun j _ =>
                        (lastNonActPlusOne_le_iff P G 0).mp (le_of_eq hna0) j (Nat.zero_le _)
                    obtain ⟨I1, hGI1, hI1A, _, hov1'⟩ :=
                      subcase3_allActive_pairwiseOverlaps (by omega) hvG hact_tail hnext hIpA hlat
                    rw [← hGraw] at hGI1
                    obtain ⟨_, hov_n1, _⟩ := checkAllActiveOverlapWithCost_spec hb hm G1
                    cases hovG1 : (checkAllActiveOverlapWithCost b hm G1).1 with
                    | none =>
                      exact False.elim (hov_n1 hovG1 hvG1' ⟨I1, hGI1, hI1A, hov1'⟩)
                    | some I1' =>
                      obtain ⟨hrec1, hrec2⟩ :=
                        evalGeneralStateWithCost_overlap_spec hb hm fuel' hvG1' htbl1 hovG1
                      rw [hsplit_next]; dsimp only
                      rw [hpt1] at hrec1 hrec2
                      exact ⟨hrec1.trans hsim_G1.2, by rw [hrec2, hsim_G1.1]; omega⟩
                  · -- `lastNonActPlusOne P G ≥ 1`: potential strictly drops!
                    have hna_dec : lastNonActPlusOne P G1 ≤ lastNonActPlusOne P G - 1 := by
                      rw [lastNonActPlusOne_le_iff]
                      intro j hj
                      rw [hG1_ls]
                      dsimp only
                      split_ifs with hlt
                      · exact (lastNonActPlusOne_le_iff P G (lastNonActPlusOne P G)).mp le_rfl
                          ⟨j.1 + 1, hlt⟩ (by dsimp only; omega)
                      · exact ⟨Iplus, hIpA, rfl⟩
                    obtain ⟨hrec1, hrec2⟩ := ih G1 hvG1' htbl1 (by omega)
                    rw [hsplit_next]; dsimp only
                    rw [hpt1] at hrec1 hrec2
                    exact ⟨hrec1.trans hsim_G1.2, by rw [hrec2, hsim_G1.1]; omega⟩

end GeneralPartDP

end Papers.arxiv_2203_14310
