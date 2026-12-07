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

public import Papers.arxiv_2203_14310.MultiMachineGeneralAux
public import Mathlib.Data.List.Lex
public import Mathlib.Order.Prod.Lex.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# General `m`-Machine Compressible-State Enumeration (§3.2)

This module formalizes the exact compressible-state enumerator (`enumCompressibleWithCost`) for
Section 3.2 of `arXiv:2203.14310` (`main.tex:1164-1199`):

1. **Slot-rank map (`buildRankMapWithCost`, `listRankSumWithCost`)**: maps each slot
   `s ∈ partSlots P` to its `slotRank P s` in `O(log |P|)` visits.
2. **Compressible-state enumeration & reverse-rank sorting (`enumCompressibleWithCost`)**:
   enumerates every compressible `m`-tuple (`IsCompressibleSlot`, types `(a)`, `(b)`, `(c)`) for
   `m ≥ 3`, canonicalizes each tuple with `insertSortList`, and deduplicates/sorts them in
   non-increasing `stateRankSum` order using `AVLMap (ℕ ×ₗ List (Slot α)) Unit` in
   `O_m((|P| + 1)^(m - 1) * log²(|P| + 4))` visits.

## Main definitions

- `latestInsideScan`, `buildRankMapWithCost`, `listRankSumWithCost`, `slotTuples`.
- `insertCandidatesWithCost`, `enumCompressibleWithCost`.

## Main results

- `latestInsideScan_spec`, `buildRankMapWithCost_spec`, `listRankSumWithCost_spec`.
- `enumCompressibleWithCost_spec`.
-/

public section

namespace Papers.arxiv_2203_14310

open Cslib.DataStructure

/-! ### `latestInsideScan`, Rank Map & Tuple Enumeration -/

section CompressibleEnumeration

variable {α : Type} [LinearOrder α]

private theorem AVLMap.mem_keys_insert_iff {κ ν : Type} [LinearOrder κ]
    (k : κ) (v : ν) {t : AVLMap κ ν} (hv : t.Valid) (s : κ) :
    s ∈ AVLMap.keys (t.insertWithCost k v).1 ↔ s = k ∨ s ∈ AVLMap.keys t := by
  have h := (t.insertWithCost_spec k v hv).2.1
  rw [h, Finset.mem_insert]

private theorem AVLMap.card_keys_insert_le {κ ν : Type} [LinearOrder κ]
    (k : κ) (v : ν) {t : AVLMap κ ν} (hv : t.Valid) :
    (AVLMap.keys (t.insertWithCost k v).1).card ≤ (AVLMap.keys t).card + 1 := by
  have h := (t.insertWithCost_spec k v hv).2.1
  rw [h]; exact Finset.card_insert_le k (AVLMap.keys t)

/-- Linear scan over `sortedP = P.sort (· ≤ ·)` computing `latestInside P Im` in `O(|P|)` steps. -/
@[expose] def latestInsideScan (sortedP : List (Interval α)) (Im : Interval α) :
    Option (Interval α) × ℕ :=
  sortedP.foldl
    (fun (acc : Option (Interval α) × ℕ) (K : Interval α) =>
      if K ≠ Im ∧ Im.start ≤ K.start ∧ K.finish ≤ Im.finish then (some K, acc.2 + 1)
      else (acc.1, acc.2 + 1))
    (none, 1)

theorem latestInsideScan_spec (P : Finset (Interval α)) (Im : Interval α) :
    let res := latestInsideScan (P.sort (· ≤ ·)) Im
    res.1 = latestInside P Im ∧ res.2 = P.card + 1 := by
  classical
  set sortedP := P.sort (· ≤ ·)
  let step := fun (acc : Option (Interval α) × ℕ) (K : Interval α) =>
    if K ≠ Im ∧ Im.start ≤ K.start ∧ K.finish ≤ Im.finish then (some K, acc.2 + 1)
    else (acc.1, acc.2 + 1)
  have hfold : ∀ (xs : List (Interval α)) (init : Option (Interval α)) (c0 : ℕ),
      xs.Pairwise (· ≤ ·) →
      (∀ x, init = some x → ∀ K ∈ xs, x ≤ K) →
      let r := xs.foldl step (init, c0)
      (r.1 = (init.toList ++ xs.filter (fun K =>
        decide (K ≠ Im ∧ Im.start ≤ K.start ∧ K.finish ≤ Im.finish))).getLast?) ∧
      r.2 = c0 + xs.length := by
    intro xs
    induction xs with
    | nil =>
      intro init c0 _ _
      cases init <;> simp
    | cons a tl ih =>
      intro init c0 hpw hinit
      obtain ⟨ha_le, htl_pw⟩ := List.pairwise_cons.mp hpw
      simp only [List.foldl_cons, List.filter_cons, List.length_cons]
      by_cases hcond : a ≠ Im ∧ Im.start ≤ a.start ∧ a.finish ≤ Im.finish
      · have hstep : step (init, c0) a = (some a, c0 + 1) := by
          dsimp only [step]; split_ifs; rfl
        have hdec : decide (a ≠ Im ∧ Im.start ≤ a.start ∧ a.finish ≤ Im.finish) = true :=
          decide_eq_true hcond
        rw [hstep, hdec]
        simp only [↓reduceIte]
        obtain ⟨r1, r2⟩ := ih (some a) (c0 + 1) htl_pw (fun x hx K hK => by
          rw [Option.some.injEq] at hx; subst hx; exact ha_le K hK)
        refine ⟨?_, by omega⟩
        rw [r1]
        simp only [Option.toList_some, List.singleton_append]
        rw [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)]
      · have hstep : step (init, c0) a = (init, c0 + 1) := by
          dsimp only [step]; split_ifs; rfl
        have hdec : decide (a ≠ Im ∧ Im.start ≤ a.start ∧ a.finish ≤ Im.finish) = false :=
          decide_eq_false hcond
        rw [hstep, hdec]
        simp only [Bool.false_eq_true, ↓reduceIte]
        obtain ⟨r1, r2⟩ := ih init (c0 + 1) htl_pw (fun x hx K hK =>
          hinit x hx K (List.mem_cons_of_mem a hK))
        exact ⟨r1, by omega⟩
  obtain ⟨r1, r2⟩ := hfold sortedP none 1 (Finset.pairwise_sort P (· ≤ ·)) (fun _ h => by cases h)
  simp only [Option.toList_none, List.nil_append] at r1
  refine ⟨?_, by
    change (sortedP.foldl step (none, 1)).2 = P.card + 1
    rw [r2, Finset.length_sort]; omega⟩
  change (sortedP.foldl step (none, 1)).1 = latestInside P Im
  rw [r1]
  set inside := P.filter (fun K => K ≠ Im ∧ ContainedIn K Im)
  set flist := sortedP.filter (fun K => decide (K ≠ Im ∧ Im.start ≤ K.start ∧ K.finish ≤ Im.finish))
  have hmem_f : ∀ K, K ∈ flist ↔ K ∈ inside := fun K => by
    dsimp only [flist, inside, sortedP]
    rw [List.mem_filter, Finset.mem_sort, Finset.mem_filter, decide_eq_true_eq]
    rfl
  have hpw_f : flist.Pairwise (· ≤ ·) := (Finset.pairwise_sort P (· ≤ ·)).filter _
  cases hgl : flist.getLast? with
  | none =>
    symm
    rw [latestInside_eq_none_iff]
    intro K hKP hne hc
    have hnil := List.getLast?_eq_none_iff.mp hgl
    have hK := (hmem_f K).mpr (Finset.mem_filter.mpr ⟨hKP, hne, hc⟩)
    rw [hnil] at hK; cases hK
  | some K =>
    symm
    rw [latestInside_eq_some_iff]
    have hKm : K ∈ flist := List.mem_of_getLast? hgl
    have hKins := Finset.mem_filter.mp ((hmem_f K).mp hKm)
    refine ⟨hKins.1, hKins.2.1, hKins.2.2, fun J hJP hne hc => ?_⟩
    have hJm := (hmem_f J).mpr (Finset.mem_filter.mpr ⟨hJP, hne, hc⟩)
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hJm
    have hne_fl : flist ≠ [] := fun h0 => by rw [h0] at hgl; cases hgl
    have hK_eq : flist[flist.length - 1]'(Nat.sub_lt (List.length_pos_of_ne_nil hne_fl)
        Nat.one_pos) = K := by
      rw [List.getLast?_eq_some_getLast hne_fl, Option.some.injEq] at hgl
      rw [← hgl, List.getLast_eq_getElem]
    rcases eq_or_lt_of_le (Nat.le_sub_one_of_lt hi) with heq | hlt
    · exact le_of_eq (by rw [← hK_eq]; congr 1)
    · rw [← hK_eq]
      exact List.pairwise_iff_getElem.mp hpw_f i (flist.length - 1) hi
        (Nat.sub_lt (List.length_pos_of_ne_nil hne_fl) Nat.one_pos) hlt

/-- Build an `AVLMap (Slot α) ℕ` mapping each `s ∈ partSlots P` to `slotRank P s` in
`O(|P| log |P|)` visits. -/
@[expose] def buildRankMapWithCost (slotsSorted : List (Slot α)) : AVLMap (Slot α) ℕ × ℕ :=
  (slotsSorted.zipIdx.foldl
    (fun (acc : AVLMap (Slot α) ℕ × ℕ) (p : Slot α × ℕ) =>
      let ins := acc.1.insertWithCost p.1 p.2
      (ins.1, acc.2 + ins.2 + 1))
    (.nil, 1))

theorem buildRankMapWithCost_spec (P : Finset (Interval α)) :
    let slotsSorted := (partSlots P).sort (· ≤ ·)
    let res := buildRankMapWithCost slotsSorted
    res.1.Valid ∧
    AVLMap.keys res.1 = partSlots P ∧
    (∀ s ∈ partSlots P, (res.1.findWithCost s).1 = some (slotRank P s)) ∧
    res.2 ≤ (2 * P.card + 1) * (2 * Nat.log 2 (2 * P.card + 4) + 3) + 1 := by
  set slotsSorted := (partSlots P).sort (· ≤ ·)
  have hnd : slotsSorted.Nodup := Finset.sort_nodup _ _
  have hcs : slotsSorted.length ≤ 2 * P.card + 1 := by
    rw [Finset.length_sort]; exact card_partSlots_le P
  set L := 2 * Nat.log 2 (2 * P.card + 4) + 3
  let step := fun (acc : AVLMap (Slot α) ℕ × ℕ) (p : Slot α × ℕ) =>
    let ins := acc.1.insertWithCost p.1 p.2
    (ins.1, acc.2 + ins.2 + 1)
  have hfold : ∀ (ps : List (Slot α × ℕ)) (t : AVLMap (Slot α) ℕ) (c0 : ℕ),
      (ps.map Prod.fst).Nodup →
      (∀ p ∈ ps, p.1 ∉ AVLMap.keys t) →
      (∀ p ∈ ps, p.1 ∈ partSlots P ∧ p.2 = slotRank P p.1) →
      t.Valid →
      AVLMap.keys t ⊆ partSlots P →
      (∀ s ∈ AVLMap.keys t, (t.findWithCost s).1 = some (slotRank P s)) →
      let r := ps.foldl step (t, c0)
      r.1.Valid ∧
      AVLMap.keys r.1 = AVLMap.keys t ∪ (ps.map Prod.fst).toFinset ∧
      (∀ s ∈ AVLMap.keys r.1, (r.1.findWithCost s).1 = some (slotRank P s)) ∧
      r.2 ≤ c0 + ps.length * L := by
    intro ps
    induction ps with
    | nil =>
      intro t c0 _ _ _ hv _ hok
      simp only [List.foldl_nil, List.map_nil, List.toFinset_nil, Finset.union_empty,
        List.length_nil, zero_mul, add_zero]
      exact ⟨hv, trivial, hok, le_rfl⟩
    | cons p rest ih =>
      intro t c0 hpnd hdisj hps hv hsub hok
      obtain ⟨hp_not, hrest_nd⟩ := List.nodup_cons.mp hpnd
      obtain ⟨hpP, hprk⟩ := hps p (List.mem_cons_self ..)
      obtain ⟨hv', hkeys', hfs, hfo, hc⟩ := t.insertWithCost_spec p.1 p.2 hv
      have hh : t.cachedHeight ≤ 2 * Nat.log 2 (2 * P.card + 4) := by
        have h1 := hv.cachedHeight_le_two_mul_log
        have h2 : (AVLMap.keys t).card + 1 ≤ 2 * P.card + 4 := by
          have := Finset.card_le_card hsub; have := card_partSlots_le P; omega
        have h3 := Nat.log_mono_right (b := 2) h2
        omega
      have hsub' : AVLMap.keys (t.insertWithCost p.1 p.2).1 ⊆ partSlots P := by
        intro s hs; rw [AVLMap.mem_keys_insert_iff p.1 p.2 hv] at hs
        rcases hs with rfl | hold
        · exact hpP
        · exact hsub hold
      have hok' : ∀ s ∈ AVLMap.keys (t.insertWithCost p.1 p.2).1,
          ((t.insertWithCost p.1 p.2).1.findWithCost s).1 = some (slotRank P s) := by
        intro s hs
        by_cases heq : s = p.1
        · subst heq; rw [hfs, hprk]
        · rw [hfo s heq]; rw [AVLMap.mem_keys_insert_iff p.1 p.2 hv] at hs
          exact hok s (hs.resolve_left heq)
      have hdisj' : ∀ q ∈ rest, q.1 ∉ AVLMap.keys (t.insertWithCost p.1 p.2).1 := by
        intro q hq; rw [AVLMap.mem_keys_insert_iff p.1 p.2 hv, not_or]
        exact ⟨fun heq => hp_not (heq ▸ List.mem_map.mpr ⟨q, hq, rfl⟩),
          hdisj q (List.mem_cons_of_mem p hq)⟩
      obtain ⟨r1, r2, r3, r4⟩ := ih (t.insertWithCost p.1 p.2).1
        (c0 + (t.insertWithCost p.1 p.2).2 + 1) hrest_nd hdisj'
        (fun q hq => hps q (List.mem_cons_of_mem p hq)) hv' hsub' hok'
      have hstep : step (t, c0) p =
          ((t.insertWithCost p.1 p.2).1, c0 + (t.insertWithCost p.1 p.2).2 + 1) := rfl
      simp only [List.foldl_cons, hstep, List.map_cons, List.toFinset_cons, List.length_cons]
      refine ⟨r1, ?_, r3, by rw [Nat.succ_mul]; omega⟩
      rw [r2]
      ext z
      simp only [Finset.mem_union, List.mem_toFinset, Finset.mem_insert,
        AVLMap.mem_keys_insert_iff p.1 p.2 hv]
      tauto
  have hfst : slotsSorted.zipIdx.map Prod.fst = slotsSorted := by
    apply List.ext_getElem (by simp)
    intro i hi1 hi2
    simp
  have hps_ok : ∀ p ∈ slotsSorted.zipIdx, p.1 ∈ partSlots P ∧ p.2 = slotRank P p.1 := by
    intro p hp
    obtain ⟨i, hi, hpi⟩ := List.getElem_of_mem hp
    rw [List.length_zipIdx] at hi
    rw [List.getElem_zipIdx] at hpi
    have hp1 : p.1 = slotsSorted[i]'hi := (Prod.mk.inj hpi.symm).1
    have hp2 : p.2 = i := by
      have := (Prod.mk.inj hpi.symm).2; omega
    refine ⟨(Finset.mem_sort _).mp (hp1 ▸ List.getElem_mem hi), ?_⟩
    rw [hp2, hp1, slotRank_eq_idxOf]
    have hm : slotsSorted[i]'hi ∈ slotsSorted := List.getElem_mem hi
    have hlt := List.idxOf_lt_length_of_mem hm
    exact ((List.Nodup.getElem_inj_iff hnd).mp (List.getElem_idxOf hlt)).symm
  obtain ⟨r1, r2, r3, r4⟩ := hfold slotsSorted.zipIdx .nil 1 (by rw [hfst]; exact hnd)
    (fun _ _ => by simp [AVLMap.keys_nil]) hps_ok AVLMap.valid_nil (by simp [AVLMap.keys_nil])
    (fun _ h => by simp [AVLMap.keys_nil] at h)
  have hks : AVLMap.keys (buildRankMapWithCost slotsSorted).1 = partSlots P := by
    change AVLMap.keys (slotsSorted.zipIdx.foldl step (.nil, 1)).1 = partSlots P
    rw [r2, hfst]
    ext z; simp [AVLMap.keys_nil, slotsSorted]
  refine ⟨r1, hks, fun s hs => r3 s (hks.symm ▸ hs), ?_⟩
  change (slotsSorted.zipIdx.foldl step (.nil, 1)).2 ≤ (2 * P.card + 1) * L + 1
  rw [List.length_zipIdx] at r4
  have := Nat.mul_le_mul_right L hcs
  omega

/-- Compute `stateRankSum` for a list of slots using `rankMap` in `O(L.length * log |P|)` visits. -/
@[expose] def listRankSumWithCost (rankMap : AVLMap (Slot α) ℕ) (L : List (Slot α)) : ℕ × ℕ :=
  L.foldl (fun (acc : ℕ × ℕ) s =>
    let q := rankMap.findWithCost s
    (acc.1 + q.1.getD 0, acc.2 + q.2 + 1)) (0, 1)

theorem listRankSumWithCost_spec {P : Finset (Interval α)} {rankMap : AVLMap (Slot α) ℕ}
    (hv : rankMap.Valid) (hkeys : AVLMap.keys rankMap = partSlots P)
    (hok : ∀ s ∈ partSlots P, (rankMap.findWithCost s).1 = some (slotRank P s))
    (L : List (Slot α)) (hmem : ∀ s ∈ L, s ∈ partSlots P) :
    let res := listRankSumWithCost rankMap L
    res.1 = (L.map (slotRank P)).sum ∧
    res.2 ≤ L.length * (2 * Nat.log 2 (2 * P.card + 4) + 3) + 1 := by
  set B := 2 * Nat.log 2 (2 * P.card + 4) + 3
  have hh : rankMap.cachedHeight ≤ 2 * Nat.log 2 (2 * P.card + 4) := by
    have h1 := hv.cachedHeight_le_two_mul_log
    have h2 : (AVLMap.keys rankMap).card + 1 ≤ 2 * P.card + 4 := by
      rw [hkeys]; have := card_partSlots_le P; omega
    have h3 := Nat.log_mono_right (b := 2) h2
    omega
  let step := fun (acc : ℕ × ℕ) (s : Slot α) =>
    let q := rankMap.findWithCost s
    (acc.1 + q.1.getD 0, acc.2 + q.2 + 1)
  have hfold : ∀ (xs : List (Slot α)) (s0 c0 : ℕ),
      (∀ s ∈ xs, s ∈ partSlots P) →
      let r := xs.foldl step (s0, c0)
      r.1 = s0 + (xs.map (slotRank P)).sum ∧ r.2 ≤ c0 + xs.length * B := by
    intro xs
    induction xs with
    | nil => intro s0 c0 _; simp
    | cons a tl ih =>
      intro s0 c0 hm
      have ha := hok a (hm a (List.mem_cons_self ..))
      have hc := (rankMap.findWithCost_spec a hv).2.2
      have hstep : step (s0, c0) a = (s0 + slotRank P a, c0 + (rankMap.findWithCost a).2 + 1) := by
        dsimp only [step]; rw [ha]; rfl
      simp only [List.foldl_cons, hstep, List.map_cons, List.sum_cons, List.length_cons]
      obtain ⟨r1, r2⟩ := ih (s0 + slotRank P a) (c0 + (rankMap.findWithCost a).2 + 1)
        (fun s hs => hm s (List.mem_cons_of_mem a hs))
      exact ⟨by omega, by rw [Nat.succ_mul]; omega⟩
  obtain ⟨r1, r2⟩ := hfold L 0 1 hmem
  refine ⟨?_, ?_⟩
  · change (L.foldl step (0, 1)).1 = (L.map (slotRank P)).sum; omega
  · change (L.foldl step (0, 1)).2 ≤ L.length * B + 1; omega

/-- Generate all `k`-tuples (as lists of length `k`) from a list `slots`. -/
@[expose] def slotTuples (slots : List (Slot α)) : ℕ → List (List (Slot α))
  | 0 => [[]]
  | k + 1 =>
    let sub := slotTuples slots k
    slots.flatMap fun s => sub.map fun rest => s :: rest

theorem slotTuples_length (slots : List (Slot α)) (k : ℕ) :
    (slotTuples slots k).length = slots.length ^ k := by
  induction k with
  | zero => simp [slotTuples]
  | succ k ih =>
    simp only [slotTuples, List.length_flatMap, List.length_map, ih, List.map_const',
      List.sum_replicate, smul_eq_mul, pow_succ']

theorem mem_slotTuples_iff {slots : List (Slot α)} {k : ℕ} {L : List (Slot α)} :
    L ∈ slotTuples slots k ↔ L.length = k ∧ ∀ s ∈ L, s ∈ slots := by
  induction k generalizing L with
  | zero =>
    simp only [slotTuples, List.mem_singleton, List.length_eq_zero_iff]
    exact ⟨fun h => ⟨h, fun _ hm => by rw [h] at hm; cases hm⟩, fun h => h.1⟩
  | succ k ih =>
    simp only [slotTuples, List.mem_flatMap, List.mem_map]
    constructor
    · rintro ⟨s, hs, rest, hrest, rfl⟩
      obtain ⟨hlen, hmem⟩ := ih.mp hrest
      refine ⟨by simp [hlen], fun x hx => ?_⟩
      rcases List.mem_cons.mp hx with rfl | hr
      · exact hs
      · exact hmem x hr
    · rintro ⟨hlen, hmem⟩
      cases L with
      | nil => simp at hlen
      | cons s rest =>
        simp only [List.length_cons, Nat.succ.injEq] at hlen
        exact ⟨s, hmem s (List.mem_cons_self ..), rest,
          ih.mpr ⟨hlen, fun x hx => hmem x (List.mem_cons_of_mem s hx)⟩, rfl⟩

/-- Insert a batch of candidate `m`-slot lists into a reverse-rank-sorted `AVLMap`
(keyed by `toLex (maxRank - rankSum, insertSortList L)`), counting every visit. -/
@[expose] noncomputable def insertCandidatesWithCost (m maxRank : ℕ)
    (rankMap : AVLMap (Slot α) ℕ) (cands : List (List (Slot α)))
    (st : AVLMap (ℕ ×ₗ List (Slot α)) Unit × ℕ) :
    AVLMap (ℕ ×ₗ List (Slot α)) Unit × ℕ :=
  cands.foldl
    (fun (acc : AVLMap (ℕ ×ₗ List (Slot α)) Unit × ℕ) (raw : List (Slot α)) =>
      let canon := insertSortList raw
      let rk := listRankSumWithCost rankMap canon
      let key : ℕ ×ₗ List (Slot α) := toLex (maxRank - rk.1, canon)
      let ins := acc.1.insertWithCost key ()
      (ins.1, acc.2 + m * m + rk.2 + ins.2 + 1))
    st

/-- **Compressible-State Enumerator (§3.2, `main.tex:1164-1199`)**:
Given `GeneralPartBase` for part `P` and `m ≥ 3`, enumerates all compressible `m`-slot states
(types `(a)`, `(b)`, `(c)`), deduplicates them, and returns their canonical sorted `m`-element
lists in **non-increasing `stateRankSum`** order in `O_m((|P| + 1)^(m - 1) * log²(|P| + 4))`
visits. -/
@[expose] noncomputable def enumCompressibleWithCost (P : Finset (Interval α))
    (b : GeneralPartBase α) (m : ℕ) : List (List (Slot α)) × ℕ :=
  let sortedP := P.sort (· ≤ ·)
  let slotsSorted := (partSlots P).sort (· ≤ ·)
  let rRk := buildRankMapWithCost slotsSorted
  let maxRank := m * (partSlots P).card
  let tuples2 := slotTuples slotsSorted (m - 2)
  let tuples3 := slotTuples slotsSorted (m - 3)
  -- Type (a): `Im ∈ P \ A`, `latestInside P Im = some K`, plus `m - 2` slots
  let stA := b.inactRev.foldl
    (fun (acc : AVLMap (ℕ ×ₗ List (Slot α)) Unit × ℕ) (Im : Interval α) =>
      let li := latestInsideScan sortedP Im
      match li.1 with
      | none => (acc.1, acc.2 + li.2 + 1)
      | some K =>
        let cands := tuples2.map fun rest => Slot.real K :: Slot.real Im :: rest
        insertCandidatesWithCost m maxRank rRk.1 cands (acc.1, acc.2 + li.2 + 1))
    (.nil, rRk.2 + 1)
  -- Type (b): `Ip ∈ A`, `leftmostCompatible P Ip = some Im`, plus `m - 2` slots
  let stB := b.activeRev.foldl
    (fun (acc : AVLMap (ℕ ×ₗ List (Slot α)) Unit × ℕ) (Ip : Interval α) =>
      let q := b.t1.suffixMinGe Ip.finish
      match q.1 with
      | none => (acc.1, acc.2 + q.2 + 1)
      | some Im =>
        let cands := tuples2.map fun rest => Slot.real Ip :: Slot.real Im :: rest
        insertCandidatesWithCost m maxRank rRk.1 cands (acc.1, acc.2 + q.2 + 1))
    stA
  -- Type (c): `s₀ ∈ partSlots P`, `Im2 ∈ P`, `(fmrFull P s₀ Im2).1 = some Im`, plus `m - 3` slots
  let stC := slotsSorted.foldl
    (fun (acc : AVLMap (ℕ ×ₗ List (Slot α)) Unit × ℕ) (s₀ : Slot α) =>
      let qRow := b.fmr.findWithCost s₀
      match qRow.1 with
      | none => (acc.1, acc.2 + qRow.2 + 1)
      | some row =>
        sortedP.foldl
          (fun (acc2 : AVLMap (ℕ ×ₗ List (Slot α)) Unit × ℕ) (Im2 : Interval α) =>
            let qF := row.findWithCost Im2
            match qF.1 with
            | some (some Im, _, _) =>
              let cands := tuples3.map fun rest => s₀ :: Slot.real Im2 :: Slot.real Im :: rest
              insertCandidatesWithCost m maxRank rRk.1 cands (acc2.1, acc2.2 + qF.2 + 1)
            | _ => (acc2.1, acc2.2 + qF.2 + 1))
          (acc.1, acc.2 + qRow.2 + 1))
    stB
  let out := stC.1.toList.map fun kv => (ofLex kv.1).2
  (out, stC.2 + out.length + 1)

private theorem list_drop_two_perm {β : Type} {m : ℕ} {G : Fin m → β}
    {i₁ i₂ : Fin m} (hne : i₁ ≠ i₂) :
    ∃ rest : List β, rest.length = m - 2 ∧ (∀ x ∈ rest, ∃ j, G j = x) ∧
      ((G i₁ :: G i₂ :: rest : List β) : Multiset β) = ((List.finRange m).map G : Multiset β) := by
  let restIdx := (List.finRange m).filter (fun j => decide (j ≠ i₁ ∧ j ≠ i₂))
  refine ⟨restIdx.map G, ?_, fun x hx => by
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp hx; exact ⟨j, rfl⟩, ?_⟩
  · rw [List.length_map]
    have hnd : restIdx.Nodup := (List.nodup_finRange m).filter _
    have hcard : restIdx.toFinset = (Finset.univ.erase i₁).erase i₂ := by
      ext j; simp [restIdx, and_comm]
    have hlen : restIdx.length = restIdx.toFinset.card := (List.toFinset_card_of_nodup hnd).symm
    rw [hlen, hcard, Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ _⟩),
      Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_fin]
    omega
  · have hnd1 : (i₁ :: i₂ :: restIdx).Nodup := by
      rw [List.nodup_cons, List.nodup_cons]
      refine ⟨?_, ?_, (List.nodup_finRange m).filter _⟩
      · simp [restIdx, hne]
      · simp [restIdx]
    have hperm : (i₁ :: i₂ :: restIdx).Perm (List.finRange m) :=
      (List.perm_ext_iff_of_nodup hnd1 (List.nodup_finRange m)).mpr fun j => by
        simp only [List.mem_cons, restIdx, List.mem_filter, List.mem_finRange, true_and,
          decide_eq_true_eq, iff_true]
        by_cases h1 : j = i₁
        · exact Or.inl h1
        · by_cases h2 : j = i₂
          · exact Or.inr (Or.inl h2)
          · exact Or.inr (Or.inr ⟨h1, h2⟩)
    exact Multiset.coe_eq_coe.mpr (hperm.map G)

private theorem list_drop_three_perm {β : Type} {m : ℕ} {G : Fin m → β}
    {i₁ i₂ i₃ : Fin m} (h12 : i₁ ≠ i₂) (h13 : i₁ ≠ i₃) (h23 : i₂ ≠ i₃) :
    ∃ rest : List β, rest.length = m - 3 ∧ (∀ x ∈ rest, ∃ j, G j = x) ∧
      ((G i₁ :: G i₂ :: G i₃ :: rest : List β) : Multiset β) =
        ((List.finRange m).map G : Multiset β) := by
  let restIdx := (List.finRange m).filter (fun j => decide (j ≠ i₁ ∧ j ≠ i₂ ∧ j ≠ i₃))
  refine ⟨restIdx.map G, ?_, fun x hx => by
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp hx; exact ⟨j, rfl⟩, ?_⟩
  · rw [List.length_map]
    have hnd : restIdx.Nodup := (List.nodup_finRange m).filter _
    have hcard : restIdx.toFinset = ((Finset.univ.erase i₁).erase i₂).erase i₃ := by
      ext j; simp [restIdx]; tauto
    have hlen : restIdx.length = restIdx.toFinset.card := (List.toFinset_card_of_nodup hnd).symm
    rw [hlen, hcard,
      Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨h23.symm,
        Finset.mem_erase.mpr ⟨h13.symm, Finset.mem_univ _⟩⟩),
      Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨h12.symm, Finset.mem_univ _⟩),
      Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_fin]
    omega
  · have hnd1 : (i₁ :: i₂ :: i₃ :: restIdx).Nodup := by
      rw [List.nodup_cons, List.nodup_cons, List.nodup_cons]
      refine ⟨?_, ?_, ?_, (List.nodup_finRange m).filter _⟩
      · simp [restIdx, h12, h13]
      · simp [restIdx, h23]
      · simp [restIdx]
    have hperm : (i₁ :: i₂ :: i₃ :: restIdx).Perm (List.finRange m) :=
      (List.perm_ext_iff_of_nodup hnd1 (List.nodup_finRange m)).mpr fun j => by
        simp only [List.mem_cons, restIdx, List.mem_filter, List.mem_finRange, true_and,
          decide_eq_true_eq, iff_true]
        by_cases h1 : j = i₁
        · exact Or.inl h1
        · by_cases h2 : j = i₂
          · exact Or.inr (Or.inl h2)
          · by_cases h3 : j = i₃
            · exact Or.inr (Or.inr (Or.inl h3))
            · exact Or.inr (Or.inr (Or.inr ⟨h1, h2, h3⟩))
    exact Multiset.coe_eq_coe.mpr (hperm.map G)

private theorem insertSortList_eq_of_perm {β : Type} [LinearOrder β] {L₁ L₂ : List β}
    (hp : (L₁ : Multiset β) = (L₂ : Multiset β)) : insertSortList L₁ = insertSortList L₂ := by
  have hp' : (insertSortList L₁).Perm (insertSortList L₂) :=
    Multiset.coe_eq_coe.mp ((insertSortList_perm L₁).trans (hp.trans (insertSortList_perm L₂).symm))
  exact hp'.eq_of_pairwise (fun _ _ _ _ a b => le_antisymm a b)
    (insertSortList_pairwise L₁) (insertSortList_pairwise L₂)

private theorem insertCandidatesWithCost_spec {P : Finset (Interval α)} {m : ℕ}
    {rankMap : AVLMap (Slot α) ℕ} (hrv : rankMap.Valid) (hrk : AVLMap.keys rankMap = partSlots P)
    (hrok : ∀ s ∈ partSlots P, (rankMap.findWithCost s).1 = some (slotRank P s))
    {cands : List (List (Slot α))}
    (hcands_len : ∀ raw ∈ cands, raw.length = m)
    (hcands_mem : ∀ raw ∈ cands, ∀ s ∈ raw, s ∈ partSlots P)
    {t : AVLMap (ℕ ×ₗ List (Slot α)) Unit} {c0 boundN : ℕ}
    (htv : t.Valid)
    (hcard : (AVLMap.keys t).card + cands.length ≤ boundN)
    (hkeys_inv : ∀ k ∈ AVLMap.keys t,
      let L := (ofLex k).2
      L.length = m ∧ L.Pairwise (· ≤ ·) ∧ (∀ s ∈ L, s ∈ partSlots P) ∧
        (ofLex k).1 = m * (partSlots P).card - (L.map (slotRank P)).sum) :
    let res := insertCandidatesWithCost m (m * (partSlots P).card) rankMap cands (t, c0)
    res.1.Valid ∧
    (AVLMap.keys res.1).card ≤ (AVLMap.keys t).card + cands.length ∧
    (∀ k ∈ AVLMap.keys t, k ∈ AVLMap.keys res.1) ∧
    (∀ raw ∈ cands,
      let canon := insertSortList raw
      toLex (m * (partSlots P).card - (canon.map (slotRank P)).sum, canon) ∈ AVLMap.keys res.1) ∧
    (∀ k ∈ AVLMap.keys res.1,
      let L := (ofLex k).2
      L.length = m ∧ L.Pairwise (· ≤ ·) ∧ (∀ s ∈ L, s ∈ partSlots P) ∧
        (ofLex k).1 = m * (partSlots P).card - (L.map (slotRank P)).sum) ∧
    res.2 ≤ c0 + cands.length * (m * m + m * (2 * Nat.log 2 (2 * P.card + 4) + 3) +
      2 * Nat.log 2 (boundN + 2) + 4) := by
  set maxRank := m * (partSlots P).card
  set stepCost := m * m + m * (2 * Nat.log 2 (2 * P.card + 4) + 3) +
    2 * Nat.log 2 (boundN + 2) + 4
  induction cands generalizing t c0 with
  | nil =>
    refine ⟨htv, le_rfl, fun _ h => h, (fun _ h => by cases h), hkeys_inv,
      by simp [insertCandidatesWithCost]⟩
  | cons raw rest ih =>
    have hraw_len : raw.length = m := hcands_len raw (List.mem_cons_self ..)
    have hraw_mem : ∀ s ∈ raw, s ∈ partSlots P := hcands_mem raw (List.mem_cons_self ..)
    set canon := insertSortList raw
    have hcanon_len : canon.length = m := (insertSortList_length raw).trans hraw_len
    have hcanon_mem : ∀ s ∈ canon, s ∈ partSlots P := fun s hs => by
      have hm : s ∈ (canon : Multiset (Slot α)) := Multiset.mem_coe.mpr hs
      rw [insertSortList_perm] at hm
      exact hraw_mem s (Multiset.mem_coe.mp hm)
    obtain ⟨hrk_eq, hrk_c⟩ := listRankSumWithCost_spec hrv hrk hrok canon hcanon_mem
    set key : ℕ ×ₗ List (Slot α) := toLex (maxRank - (listRankSumWithCost rankMap canon).1, canon)
    obtain ⟨htv', _, _, _, hins_c⟩ := t.insertWithCost_spec key () htv
    have hth : t.cachedHeight ≤ 2 * Nat.log 2 (boundN + 2) := by
      have h1 := htv.cachedHeight_le_two_mul_log
      have h2 : (AVLMap.keys t).card + 1 ≤ boundN + 2 := by
        simp only [List.length_cons] at hcard; omega
      have h3 := Nat.log_mono_right (b := 2) h2
      omega
    have hcard_ins : (AVLMap.keys (t.insertWithCost key ()).1).card ≤ (AVLMap.keys t).card + 1 :=
      AVLMap.card_keys_insert_le key () htv
    have hcard' : (AVLMap.keys (t.insertWithCost key ()).1).card + rest.length ≤ boundN := by
      simp only [List.length_cons] at hcard; omega
    have hinv' : ∀ k ∈ AVLMap.keys (t.insertWithCost key ()).1,
        let L := (ofLex k).2
        L.length = m ∧ L.Pairwise (· ≤ ·) ∧ (∀ s ∈ L, s ∈ partSlots P) ∧
          (ofLex k).1 = maxRank - (L.map (slotRank P)).sum := by
      intro k hk
      rw [AVLMap.mem_keys_insert_iff key () htv] at hk
      rcases hk with rfl | hold
      · exact ⟨hcanon_len, insertSortList_pairwise raw, hcanon_mem, by simp [key, hrk_eq]⟩
      · exact hkeys_inv k hold
    obtain ⟨r1, r2, r3, r4, r5, r6⟩ := ih
      (fun x hx => hcands_len x (List.mem_cons_of_mem raw hx))
      (fun x hx => hcands_mem x (List.mem_cons_of_mem raw hx))
      htv' hcard' hinv'
      (c0 := c0 + m * m + (listRankSumWithCost rankMap canon).2 + (t.insertWithCost key ()).2 + 1)
    have hfc : insertCandidatesWithCost m maxRank rankMap (raw :: rest) (t, c0) =
        insertCandidatesWithCost m maxRank rankMap rest ((t.insertWithCost key ()).1,
          c0 + m * m + (listRankSumWithCost rankMap canon).2 + (t.insertWithCost key ()).2 + 1) :=
      rfl
    rw [hfc]
    refine ⟨r1, by rw [List.length_cons]; omega, fun k hk =>
      r3 k ((AVLMap.mem_keys_insert_iff key () htv k).mpr (Or.inr hk)), fun x hx => ?_, r5, ?_⟩
    · rcases List.mem_cons.mp hx with rfl | hrest
      · have hkey_in : key ∈ AVLMap.keys (t.insertWithCost key ()).1 :=
          (AVLMap.mem_keys_insert_iff key () htv key).mpr (Or.inl rfl)
        have hkeq : key = toLex (maxRank - (canon.map (slotRank P)).sum, canon) := by
          simp [key, hrk_eq]
        exact hkeq ▸ r3 key hkey_in
      · exact r4 x hrest
    · rw [List.length_cons, Nat.succ_mul]
      rw [hcanon_len] at hrk_c
      omega

/-- **Full specification of `enumCompressibleWithCost`**:
For `m ≥ 3` and `b.Rep P`, returns a deduplicated list `out` of canonical sorted `m`-slot lists in
**non-increasing `stateRankSum` order**, containing `sortVecToList G` for EVERY compressible
`ValidGeneralState` `G`, with `out.length ≤ 3 * (2 * P.card + 1) ^ (m - 1)` and total visits
`O_m((P.card + 1) ^ (m - 1) * log² (2 * P.card + 4))`. -/
theorem enumCompressibleWithCost_spec {P : Finset (Interval α)}
    {b : GeneralPartBase α} (hb : b.Rep P) {m : ℕ} (hm : 3 ≤ m) :
    let res := enumCompressibleWithCost P b m
    (∀ L ∈ res.1, L.length = m ∧ L.Pairwise (· ≤ ·) ∧ ∀ s ∈ L, s ∈ partSlots P) ∧
    (res.1.Pairwise fun L₁ L₂ => (L₂.map (slotRank P)).sum ≤ (L₁.map (slotRank P)).sum) ∧
    (∀ G : Fin m → Slot α, ValidGeneralState P (by omega) G → IsCompressibleSlot P (by omega) G →
      sortVecToList G ∈ res.1) ∧
    res.1.length ≤ 3 * (2 * P.card + 1) ^ (m - 1) ∧
    res.2 ≤ 20 * (m ^ 2 + m + 1) * (2 * P.card + 1) ^ (m - 1) *
      (Nat.log 2 (2 * P.card + 4) + 5) ^ 2 := by
  obtain ⟨ht2, ht1, _, _, _, _, hfmr_v, hfmr_k, hfmr_rows, hactRev, hinactRev⟩ := hb
  set sortedP := P.sort (· ≤ ·)
  set slotsSorted := (partSlots P).sort (· ≤ ·)
  have hslots_len : slotsSorted.length = (partSlots P).card := Finset.length_sort _
  have hcs : (partSlots P).card ≤ 2 * P.card + 1 := card_partSlots_le P
  have hSpos : 1 ≤ 2 * P.card + 1 := by omega
  obtain ⟨hrv, hrk, hrok, hrc⟩ := buildRankMapWithCost_spec P
  set rankMap := (buildRankMapWithCost slotsSorted).1
  set maxRank := m * (partSlots P).card
  set tuples2 := slotTuples slotsSorted (m - 2)
  set tuples3 := slotTuples slotsSorted (m - 3)
  have hlen2 : tuples2.length = (partSlots P).card ^ (m - 2) := by
    rw [slotTuples_length, hslots_len]
  have hlen3 : tuples3.length = (partSlots P).card ^ (m - 3) := by
    rw [slotTuples_length, hslots_len]
  set boundN := 3 * (2 * P.card + 1) ^ (m - 1)
  set L := Nat.log 2 (2 * P.card + 4) + 5
  have hL : 5 ≤ L := by omega
  have hLsq : 25 ≤ L ^ 2 := by nlinarith only [hL]
  have hpow_m2 : (partSlots P).card ^ (m - 2) ≤ (2 * P.card + 1) ^ (m - 2) :=
    Nat.pow_le_pow_left hcs (m - 2)
  have hpow_m3 : (partSlots P).card ^ (m - 3) ≤ (2 * P.card + 1) ^ (m - 3) :=
    Nat.pow_le_pow_left hcs (m - 3)
  have hpow_split1 : (2 * P.card + 1) * (2 * P.card + 1) ^ (m - 2) =
      (2 * P.card + 1) ^ (m - 1) := by
    rw [← pow_succ']; congr 1; omega
  have hpow_split2 : (2 * P.card + 1) * ((2 * P.card + 1) * (2 * P.card + 1) ^ (m - 3)) =
      (2 * P.card + 1) ^ (m - 1) := by
    rw [← pow_succ', ← pow_succ']; congr 1; omega
  have hlogB : Nat.log 2 (boundN + 2) ≤ m * L := by
    have h1 : boundN + 2 ≤ 2 ^ (m * L) := by
      have h2L : 2 * P.card + 1 < 2 ^ (Nat.log 2 (2 * P.card + 4) + 1) := by
        have := Nat.lt_pow_succ_log_self Nat.one_lt_two (2 * P.card + 4); omega
      have h2L' : 2 * P.card + 1 ≤ 2 ^ (L - 2) := by
        have : Nat.log 2 (2 * P.card + 4) + 1 ≤ L - 2 := by omega
        exact le_trans (le_of_lt h2L) (Nat.pow_le_pow_right (by omega) this)
      have hp : (2 * P.card + 1) ^ (m - 1) ≤ (2 ^ (L - 2)) ^ (m - 1) :=
        Nat.pow_le_pow_left h2L' (m - 1)
      have h5 : 5 ≤ 2 ^ 3 := by decide
      have h32 : boundN + 2 ≤ 5 * (2 * P.card + 1) ^ (m - 1) := by
        have hpos : 1 ≤ (2 * P.card + 1) ^ (m - 1) := Nat.one_le_pow _ _ (by omega)
        dsimp only [boundN]; omega
      calc boundN + 2
          ≤ 5 * (2 * P.card + 1) ^ (m - 1) := h32
        _ ≤ 2 ^ 3 * (2 ^ (L - 2)) ^ (m - 1) := Nat.mul_le_mul h5 hp
        _ = 2 ^ (3 + (L - 2) * (m - 1)) := by rw [← pow_mul, ← pow_add]
        _ ≤ 2 ^ (m * L) := by
            apply Nat.pow_le_pow_right (by omega)
            have hle : (L - 2) * (m - 1) + 3 ≤ L * m := by
              have hLm : (L - 2) * (m - 1) ≤ (L - 2) * m := Nat.mul_le_mul_left _ (by omega)
              have h2m : 3 ≤ 2 * m := by omega
              have hL2 : (L - 2) * m + 2 * m = L * m := by
                rw [← Nat.add_mul, Nat.sub_add_cancel (by omega)]
              omega
            rw [Nat.mul_comm L m] at hle; omega
    by_contra hlt
    have hge : m * L + 1 ≤ Nat.log 2 (boundN + 2) := by omega
    have h1' : 2 ^ (m * L + 1) ≤ 2 ^ Nat.log 2 (boundN + 2) :=
      Nat.pow_le_pow_right (by omega) hge
    have h2' : 2 ^ Nat.log 2 (boundN + 2) ≤ boundN + 2 := Nat.pow_log_le_self 2 (by omega)
    have h3' : 2 ^ (m * L) < 2 ^ (m * L + 1) := Nat.pow_lt_pow_right Nat.one_lt_two (by omega)
    omega
  set stepPerCand := m * m + m * (2 * Nat.log 2 (2 * P.card + 4) + 3) +
    2 * Nat.log 2 (boundN + 2) + 4
  have hstep_le : stepPerCand ≤ 5 * (m ^ 2 + m + 1) * L := by
    have h1 : m * (2 * Nat.log 2 (2 * P.card + 4) + 3) ≤ 2 * m * L := by
      have : 2 * Nat.log 2 (2 * P.card + 4) + 3 ≤ 2 * L := by omega
      have := Nat.mul_le_mul_left m this; nlinarith only [this]
    have h2 : 2 * Nat.log 2 (boundN + 2) ≤ 2 * m * L := by nlinarith only [hlogB]
    have h3 : m * m ≤ m ^ 2 * L := by
      have : m * m = m ^ 2 := by ring
      rw [this]; exact Nat.le_mul_of_pos_right _ (by omega)
    dsimp only [stepPerCand]
    have h4 : 4 ≤ L := by omega
    nlinarith only [h1, h2, h3, h4, hL]
  let Inv : AVLMap (ℕ ×ₗ List (Slot α)) Unit → Prop := fun t =>
    t.Valid ∧
    ∀ k ∈ AVLMap.keys t,
      let Ls := (ofLex k).2
      Ls.length = m ∧ Ls.Pairwise (· ≤ ·) ∧ (∀ s ∈ Ls, s ∈ partSlots P) ∧
        (ofLex k).1 = maxRank - (Ls.map (slotRank P)).sum
  -- Loop A: Type (a)
  let stepA := fun (acc : AVLMap (ℕ ×ₗ List (Slot α)) Unit × ℕ) (Im : Interval α) =>
    let li := latestInsideScan sortedP Im
    match li.1 with
    | none => (acc.1, acc.2 + li.2 + 1)
    | some K =>
      let cands := tuples2.map fun rest => Slot.real K :: Slot.real Im :: rest
      insertCandidatesWithCost m maxRank rankMap cands (acc.1, acc.2 + li.2 + 1)
  have hloopA : ∀ (xs : List (Interval α)) (t : AVLMap (ℕ ×ₗ List (Slot α)) Unit) (c0 : ℕ),
      (∀ x ∈ xs, x ∈ P) →
      Inv t →
      (AVLMap.keys t).card + xs.length * tuples2.length ≤ boundN →
      let r := xs.foldl stepA (t, c0)
      Inv r.1 ∧
      (AVLMap.keys r.1).card ≤ (AVLMap.keys t).card + xs.length * tuples2.length ∧
      (∀ k ∈ AVLMap.keys t, k ∈ AVLMap.keys r.1) ∧
      (∀ Im ∈ xs, ∀ K, latestInside P Im = some K →
        ∀ rest ∈ tuples2,
          let canon := insertSortList (Slot.real K :: Slot.real Im :: rest)
          toLex (maxRank - (canon.map (slotRank P)).sum, canon) ∈ AVLMap.keys r.1) ∧
      r.2 ≤ c0 + xs.length * (P.card + 2 + tuples2.length * stepPerCand) := by
    intro xs
    induction xs with
    | nil =>
      intro t c0 _ hinv _
      simp only [List.foldl_nil, List.length_nil, zero_mul, add_zero, List.not_mem_nil,
        IsEmpty.forall_iff, implies_true, true_and]
      exact ⟨hinv, le_rfl, fun _ h => h, le_rfl⟩
    | cons Im tl ih =>
      intro t c0 hxsP hinv hcard
      have hImP : Im ∈ P := hxsP Im (List.mem_cons_self ..)
      have htlP : ∀ x ∈ tl, x ∈ P := fun x hx => hxsP x (List.mem_cons_of_mem Im hx)
      obtain ⟨hli_eq, hli_c⟩ := latestInsideScan_spec P Im
      change (latestInsideScan sortedP Im).2 = P.card + 1 at hli_c
      rw [List.length_cons, Nat.succ_mul] at hcard
      simp only [List.foldl_cons, List.length_cons]
      cases hli : (latestInsideScan sortedP Im).1 with
      | none =>
        have hstep : stepA (t, c0) Im = (t, c0 + (latestInsideScan sortedP Im).2 + 1) := by
          dsimp only [stepA]; rw [hli]
        rw [hstep]
        obtain ⟨r1, r2, r3, r4, r5⟩ := ih t (c0 + (latestInsideScan sortedP Im).2 + 1) htlP hinv
          (by omega)
        refine ⟨r1, by rw [Nat.succ_mul]; omega, r3, fun J hJ K hlat rest hrest => ?_,
          by rw [Nat.succ_mul]; omega⟩
        rcases List.mem_cons.mp hJ with rfl | htl_m
        · rw [hli] at hli_eq; rw [← hli_eq] at hlat; cases hlat
        · exact r4 J htl_m K hlat rest hrest
      | some K =>
        have hKP : K ∈ P := by
          rw [hli] at hli_eq
          exact (latestInside_eq_some_iff.mp hli_eq.symm).1
        set cands := tuples2.map fun rest => Slot.real K :: Slot.real Im :: rest
        have hstep : stepA (t, c0) Im =
            insertCandidatesWithCost m maxRank rankMap cands
              (t, c0 + (latestInsideScan sortedP Im).2 + 1) := by
          dsimp only [stepA]; rw [hli]
        rw [hstep]
        have hc_len : ∀ raw ∈ cands, raw.length = m := by
          intro raw hraw
          obtain ⟨rest, hrm, rfl⟩ := List.mem_map.mp hraw
          have := (mem_slotTuples_iff.mp hrm).1; simp only [List.length_cons]; omega
        have hc_mem : ∀ raw ∈ cands, ∀ s ∈ raw, s ∈ partSlots P := by
          intro raw hraw s hs
          obtain ⟨rest, hrm, rfl⟩ := List.mem_map.mp hraw
          rcases List.mem_cons.mp hs with rfl | hs1
          · exact mem_partSlots_real hKP
          · rcases List.mem_cons.mp hs1 with rfl | hs2
            · exact mem_partSlots_real hImP
            · exact (Finset.mem_sort _).mp ((mem_slotTuples_iff.mp hrm).2 s hs2)
        have hclen : cands.length = tuples2.length := List.length_map _
        set resI := insertCandidatesWithCost m maxRank rankMap cands
          (t, c0 + (latestInsideScan sortedP Im).2 + 1)
        obtain ⟨hi1, hi2, hi3, hi4, hi5, hi6⟩ := insertCandidatesWithCost_spec hrv hrk hrok
          hc_len hc_mem hinv.1 (boundN := boundN) (by rw [hclen]; omega) hinv.2
          (c0 := c0 + (latestInsideScan sortedP Im).2 + 1)
        change (AVLMap.keys resI.1).card ≤ (AVLMap.keys t).card + cands.length at hi2
        change resI.2 ≤ c0 + (latestInsideScan sortedP Im).2 + 1 + cands.length * stepPerCand at hi6
        obtain ⟨r1, r2, r3, r4, r5⟩ :=
          ih resI.1 resI.2 htlP ⟨hi1, hi5⟩ (by rw [hclen] at hi2; omega)
        have heta : (resI.1, resI.2) = resI := rfl
        rw [heta] at r1 r2 r3 r4 r5
        refine ⟨r1, by rw [Nat.succ_mul]; rw [hclen] at hi2; omega, fun k hk => r3 k (hi3 k hk),
          fun J hJ K' hlat rest hrest => ?_, by rw [Nat.succ_mul]; rw [hclen] at hi6; omega⟩
        rcases List.mem_cons.mp hJ with rfl | htl_m
        · rw [hli] at hli_eq
          have hKK' : K = K' := Option.some.inj (hli_eq.trans hlat)
          subst hKK'
          exact r3 _ (hi4 _ (List.mem_map.mpr ⟨rest, hrest, rfl⟩))
        · exact r4 J htl_m K' hlat rest hrest
  -- Loop B: Type (b)
  let stepB := fun (acc : AVLMap (ℕ ×ₗ List (Slot α)) Unit × ℕ) (Ip : Interval α) =>
    let q := b.t1.suffixMinGe Ip.finish
    match q.1 with
    | none => (acc.1, acc.2 + q.2 + 1)
    | some Im =>
      let cands := tuples2.map fun rest => Slot.real Ip :: Slot.real Im :: rest
      insertCandidatesWithCost m maxRank rankMap cands (acc.1, acc.2 + q.2 + 1)
  have hst1 := partStartTree_spec P
  have hloopB : ∀ (xs : List (Interval α)) (t : AVLMap (ℕ ×ₗ List (Slot α)) Unit) (c0 : ℕ),
      (∀ x ∈ xs, x ∈ P) →
      Inv t →
      (AVLMap.keys t).card + xs.length * tuples2.length ≤ boundN →
      let r := xs.foldl stepB (t, c0)
      Inv r.1 ∧
      (AVLMap.keys r.1).card ≤ (AVLMap.keys t).card + xs.length * tuples2.length ∧
      (∀ k ∈ AVLMap.keys t, k ∈ AVLMap.keys r.1) ∧
      (∀ Ip ∈ xs, ∀ Im, leftmostCompatible P Ip = some Im →
        ∀ rest ∈ tuples2,
          let canon := insertSortList (Slot.real Ip :: Slot.real Im :: rest)
          toLex (maxRank - (canon.map (slotRank P)).sum, canon) ∈ AVLMap.keys r.1) ∧
      r.2 ≤ c0 + xs.length * (L + 1 + tuples2.length * stepPerCand) := by
    intro xs
    induction xs with
    | nil =>
      intro t c0 _ hinv _
      simp only [List.foldl_nil, List.length_nil, zero_mul, add_zero, List.not_mem_nil,
        IsEmpty.forall_iff, implies_true, true_and]
      exact ⟨hinv, le_rfl, fun _ h => h, le_rfl⟩
    | cons Ip tl ih =>
      intro t c0 hxsP hinv hcard
      have hIpP : Ip ∈ P := hxsP Ip (List.mem_cons_self ..)
      have htlP : ∀ x ∈ tl, x ∈ P := fun x hx => hxsP x (List.mem_cons_of_mem Ip hx)
      have hq_eq := hst1.2.2.1 Ip.finish
      have hq_c := (RangeMinTree.suffixMinGe_spec Ip.finish hst1.1).2
      have h1h := hst1.2.1
      rw [← ht1] at hq_eq hq_c h1h
      have hq_cL : (b.t1.suffixMinGe Ip.finish).2 ≤ L := by
        have : Nat.log 2 (P.card + 1) ≤ Nat.log 2 (2 * P.card + 4) := Nat.log_mono_right (by omega)
        omega
      have hlc_eq : (b.t1.suffixMinGe Ip.finish).1 = leftmostCompatible P Ip := by
        rw [hq_eq]
        have hfilt : (P.sort (· ≤ ·)).filter (fun K => decide (Ip.finish ≤ K.start)) =
            (P.filter (fun K => Ip.finish ≤ K.start)).sort (· ≤ ·) := by
          have hnd1 := (Finset.sort_nodup P (· ≤ ·)).filter (fun K => decide (Ip.finish ≤ K.start))
          have hperm : ((P.sort (· ≤ ·)).filter (fun K => decide (Ip.finish ≤ K.start))).Perm
              ((P.filter (fun K => Ip.finish ≤ K.start)).sort (· ≤ ·)) :=
            (List.perm_ext_iff_of_nodup hnd1 (Finset.sort_nodup _ _)).mpr fun x => by
              simp only [List.mem_filter, Finset.mem_sort, Finset.mem_filter, decide_eq_true_eq]
          exact hperm.eq_of_pairwise (fun _ _ _ _ a b => le_antisymm a b)
            ((Finset.pairwise_sort P (· ≤ ·)).filter _) (Finset.pairwise_sort _ _)
        rw [hfilt]
        cases hs : (P.filter (fun K => Ip.finish ≤ K.start)).sort (· ≤ ·) with
        | nil =>
          symm
          rw [List.head?_nil, leftmostCompatible_eq_none_iff]
          intro K hKP
          by_contra hge
          have hm : K ∈ (P.filter (fun K => Ip.finish ≤ K.start)).sort (· ≤ ·) :=
            (Finset.mem_sort (· ≤ ·)).mpr (Finset.mem_filter.mpr ⟨hKP, le_of_not_gt hge⟩)
          rw [hs] at hm; cases hm
        | cons a rest =>
          symm
          rw [List.head?_cons, leftmostCompatible_eq_some_iff]
          have ha_m := Finset.mem_filter.mp
            ((Finset.mem_sort (· ≤ ·)).mp (by rw [hs]; exact List.mem_cons_self ..))
          refine ⟨ha_m.1, ha_m.2, fun K hKP hst => ?_⟩
          have hm : K ∈ (P.filter (fun K => Ip.finish ≤ K.start)).sort (· ≤ ·) :=
            (Finset.mem_sort (· ≤ ·)).mpr (Finset.mem_filter.mpr ⟨hKP, hst⟩)
          rw [hs, List.mem_cons] at hm
          rcases hm with rfl | hr
          · exact le_rfl
          · have hpw := Finset.pairwise_sort (P.filter (fun K => Ip.finish ≤ K.start)) (· ≤ ·)
            rw [hs] at hpw
            exact (List.pairwise_cons.mp hpw).1 _ hr
      rw [List.length_cons, Nat.succ_mul] at hcard
      simp only [List.foldl_cons, List.length_cons]
      cases hq : (b.t1.suffixMinGe Ip.finish).1 with
      | none =>
        have hstep : stepB (t, c0) Ip = (t, c0 + (b.t1.suffixMinGe Ip.finish).2 + 1) := by
          dsimp only [stepB]; rw [hq]
        rw [hstep]
        obtain ⟨r1, r2, r3, r4, r5⟩ := ih t (c0 + (b.t1.suffixMinGe Ip.finish).2 + 1) htlP hinv
          (by omega)
        refine ⟨r1, by rw [Nat.succ_mul]; omega, r3, fun J hJ Im hlc rest hrest => ?_,
          by rw [Nat.succ_mul]; omega⟩
        rcases List.mem_cons.mp hJ with rfl | htl_m
        · rw [hq] at hlc_eq; rw [← hlc_eq] at hlc; cases hlc
        · exact r4 J htl_m Im hlc rest hrest
      | some Im =>
        have hImP : Im ∈ P := by
          rw [hq] at hlc_eq; exact (leftmostCompatible_eq_some_iff.mp hlc_eq.symm).1
        set cands := tuples2.map fun rest => Slot.real Ip :: Slot.real Im :: rest
        have hstep : stepB (t, c0) Ip =
            insertCandidatesWithCost m maxRank rankMap cands
              (t, c0 + (b.t1.suffixMinGe Ip.finish).2 + 1) := by
          dsimp only [stepB]; rw [hq]
        rw [hstep]
        have hc_len : ∀ raw ∈ cands, raw.length = m := by
          intro raw hraw
          obtain ⟨rest, hrm, rfl⟩ := List.mem_map.mp hraw
          have := (mem_slotTuples_iff.mp hrm).1; simp only [List.length_cons]; omega
        have hc_mem : ∀ raw ∈ cands, ∀ s ∈ raw, s ∈ partSlots P := by
          intro raw hraw s hs
          obtain ⟨rest, hrm, rfl⟩ := List.mem_map.mp hraw
          rcases List.mem_cons.mp hs with rfl | hs1
          · exact mem_partSlots_real hIpP
          · rcases List.mem_cons.mp hs1 with rfl | hs2
            · exact mem_partSlots_real hImP
            · exact (Finset.mem_sort _).mp ((mem_slotTuples_iff.mp hrm).2 s hs2)
        have hclen : cands.length = tuples2.length := List.length_map _
        set resI := insertCandidatesWithCost m maxRank rankMap cands
          (t, c0 + (b.t1.suffixMinGe Ip.finish).2 + 1)
        obtain ⟨hi1, hi2, hi3, hi4, hi5, hi6⟩ := insertCandidatesWithCost_spec hrv hrk hrok
          hc_len hc_mem hinv.1 (boundN := boundN) (by rw [hclen]; omega) hinv.2
          (c0 := c0 + (b.t1.suffixMinGe Ip.finish).2 + 1)
        change (AVLMap.keys resI.1).card ≤ (AVLMap.keys t).card + cands.length at hi2
        change resI.2 ≤ c0 + (b.t1.suffixMinGe Ip.finish).2 + 1 + cands.length * stepPerCand at hi6
        obtain ⟨r1, r2, r3, r4, r5⟩ :=
          ih resI.1 resI.2 htlP ⟨hi1, hi5⟩ (by rw [hclen] at hi2; omega)
        have heta : (resI.1, resI.2) = resI := rfl
        rw [heta] at r1 r2 r3 r4 r5
        refine ⟨r1, by rw [Nat.succ_mul]; rw [hclen] at hi2; omega, fun k hk => r3 k (hi3 k hk),
          fun J hJ Im' hlc rest hrest => ?_, by rw [Nat.succ_mul]; rw [hclen] at hi6; omega⟩
        rcases List.mem_cons.mp hJ with rfl | htl_m
        · rw [hq] at hlc_eq
          have hEq : Im = Im' := Option.some.inj (hlc_eq.trans hlc)
          subst hEq
          exact r3 _ (hi4 _ (List.mem_map.mpr ⟨rest, hrest, rfl⟩))
        · exact r4 J htl_m Im' hlc rest hrest
  -- Loop C: Type (c)
  let stepCInner := fun (s₀ : Slot α)
      (row : AVLMap (Interval α) (Option (Interval α) × ℕ × Interval α))
      (acc2 : AVLMap (ℕ ×ₗ List (Slot α)) Unit × ℕ) (Im2 : Interval α) =>
    let qF := row.findWithCost Im2
    match qF.1 with
    | some (some Im, _, _) =>
      let cands := tuples3.map fun rest => s₀ :: Slot.real Im2 :: Slot.real Im :: rest
      insertCandidatesWithCost m maxRank rankMap cands (acc2.1, acc2.2 + qF.2 + 1)
    | _ => (acc2.1, acc2.2 + qF.2 + 1)
  have hloopCInner : ∀ (s₀ : Slot α) (hs₀ : s₀ ∈ partSlots P)
      (row : AVLMap (Interval α) (Option (Interval α) × ℕ × Interval α)),
      row.Valid →
      AVLMap.keys row = P →
      (∀ I₂ Im cnt Il, (row.findWithCost I₂).1 = some (some Im, cnt, Il) → Im ∈ P) →
      (∀ I₂ ∈ P,
        (∀ X ∈ P, I₂ ≤ X → ∀ K ∈ P, X < K → X.finish ≤ K.start → Slot.avail s₀ K) →
        (row.findWithCost I₂).1 = some (fmrFull P s₀ I₂)) →
      ∀ (ys : List (Interval α)) (t : AVLMap (ℕ ×ₗ List (Slot α)) Unit) (c0 : ℕ),
        (∀ y ∈ ys, y ∈ P) →
        Inv t →
        (AVLMap.keys t).card + ys.length * tuples3.length ≤ boundN →
        let r := ys.foldl (stepCInner s₀ row) (t, c0)
        Inv r.1 ∧
        (AVLMap.keys r.1).card ≤ (AVLMap.keys t).card + ys.length * tuples3.length ∧
        (∀ k ∈ AVLMap.keys t, k ∈ AVLMap.keys r.1) ∧
        (∀ Im2 ∈ ys,
          (∀ X ∈ P, Im2 ≤ X → ∀ K ∈ P, X < K → X.finish ≤ K.start → Slot.avail s₀ K) →
          ∀ Im, (fmrFull P s₀ Im2).1 = some Im →
          ∀ rest ∈ tuples3,
            let canon := insertSortList (s₀ :: Slot.real Im2 :: Slot.real Im :: rest)
            toLex (maxRank - (canon.map (slotRank P)).sum, canon) ∈ AVLMap.keys r.1) ∧
        r.2 ≤ c0 + ys.length * (2 * L + tuples3.length * stepPerCand) := by
    intro s₀ hs₀ row hrv_row hrk_row hvm_row hok_row ys
    have hrow_h : row.cachedHeight ≤ 2 * Nat.log 2 (2 * P.card + 4) := by
      have h1 := hrv_row.cachedHeight_le_two_mul_log
      have h2 : (AVLMap.keys row).card + 1 ≤ 2 * P.card + 4 := by rw [hrk_row]; omega
      have h3 := Nat.log_mono_right (b := 2) h2; omega
    induction ys with
    | nil =>
      intro t c0 _ hinv _
      simp only [List.foldl_nil, List.length_nil, zero_mul, add_zero, List.not_mem_nil,
        IsEmpty.forall_iff, implies_true, true_and]
      exact ⟨hinv, le_rfl, fun _ h => h, le_rfl⟩
    | cons Im2 tl ih =>
      intro t c0 hysP hinv hcard
      have hIm2P : Im2 ∈ P := hysP Im2 (List.mem_cons_self ..)
      have htlP : ∀ y ∈ tl, y ∈ P := fun y hy => hysP y (List.mem_cons_of_mem Im2 hy)
      have hqF_c : (row.findWithCost Im2).2 + 1 ≤ 2 * L := by
        have := (row.findWithCost_spec Im2 hrv_row).2.2; omega
      rw [List.length_cons, Nat.succ_mul] at hcard
      simp only [List.foldl_cons, List.length_cons]
      cases hqF : (row.findWithCost Im2).1 with
      | none =>
        have hstep : stepCInner s₀ row (t, c0) Im2 = (t, c0 + (row.findWithCost Im2).2 + 1) := by
          dsimp only [stepCInner]; rw [hqF]
        rw [hstep]
        obtain ⟨r1, r2, r3, r4, r5⟩ := ih t (c0 + (row.findWithCost Im2).2 + 1) htlP hinv (by omega)
        refine ⟨r1, by rw [Nat.succ_mul]; omega, r3, fun J hJ hdom Im hf rest hrest => ?_,
          by rw [Nat.succ_mul]; omega⟩
        rcases List.mem_cons.mp hJ with rfl | htl_m
        · have := hok_row J hIm2P hdom; rw [hqF] at this; cases this
        · exact r4 J htl_m hdom Im hf rest hrest
      | some triple =>
        rcases triple with ⟨optIm, cntF, IlF⟩
        cases optIm with
        | none =>
          have hstep : stepCInner s₀ row (t, c0) Im2 = (t, c0 + (row.findWithCost Im2).2 + 1) := by
            dsimp only [stepCInner]; rw [hqF]
          rw [hstep]
          obtain ⟨r1, r2, r3, r4, r5⟩ := ih t (c0 + (row.findWithCost Im2).2 + 1) htlP hinv
            (by omega)
          refine ⟨r1, by rw [Nat.succ_mul]; omega, r3, fun J hJ hdom Im hf rest hrest => ?_,
            by rw [Nat.succ_mul]; omega⟩
          rcases List.mem_cons.mp hJ with rfl | htl_m
          · have hokJ := hok_row J hIm2P hdom
            rw [hqF, Option.some.injEq] at hokJ
            rw [← hokJ] at hf; cases hf
          · exact r4 J htl_m hdom Im hf rest hrest
        | some Im =>
          have hImP : Im ∈ P := hvm_row Im2 Im cntF IlF hqF
          set cands := tuples3.map fun rest => s₀ :: Slot.real Im2 :: Slot.real Im :: rest
          have hstep : stepCInner s₀ row (t, c0) Im2 =
              insertCandidatesWithCost m maxRank rankMap cands
                (t, c0 + (row.findWithCost Im2).2 + 1) := by
            dsimp only [stepCInner]; rw [hqF]
          rw [hstep]
          have hc_len : ∀ raw ∈ cands, raw.length = m := by
            intro raw hraw
            obtain ⟨rest, hrm, rfl⟩ := List.mem_map.mp hraw
            have := (mem_slotTuples_iff.mp hrm).1; simp only [List.length_cons]; omega
          have hc_mem : ∀ raw ∈ cands, ∀ s ∈ raw, s ∈ partSlots P := by
            intro raw hraw s hs
            obtain ⟨rest, hrm, rfl⟩ := List.mem_map.mp hraw
            rcases List.mem_cons.mp hs with rfl | hs1
            · exact hs₀
            · rcases List.mem_cons.mp hs1 with rfl | hs2
              · exact mem_partSlots_real hIm2P
              · rcases List.mem_cons.mp hs2 with rfl | hs3
                · exact mem_partSlots_real hImP
                · exact (Finset.mem_sort _).mp ((mem_slotTuples_iff.mp hrm).2 s hs3)
          have hclen : cands.length = tuples3.length := List.length_map _
          set resI := insertCandidatesWithCost m maxRank rankMap cands
            (t, c0 + (row.findWithCost Im2).2 + 1)
          obtain ⟨hi1, hi2, hi3, hi4, hi5, hi6⟩ := insertCandidatesWithCost_spec hrv hrk hrok
            hc_len hc_mem hinv.1 (boundN := boundN) (by rw [hclen]; omega) hinv.2
            (c0 := c0 + (row.findWithCost Im2).2 + 1)
          change (AVLMap.keys resI.1).card ≤ (AVLMap.keys t).card + cands.length at hi2
          change resI.2 ≤ c0 + (row.findWithCost Im2).2 + 1 + cands.length * stepPerCand at hi6
          obtain ⟨r1, r2, r3, r4, r5⟩ := ih resI.1 resI.2 htlP ⟨hi1, hi5⟩
            (by rw [hclen] at hi2; omega)
          have heta : (resI.1, resI.2) = resI := rfl
          rw [heta] at r1 r2 r3 r4 r5
          refine ⟨r1, by rw [Nat.succ_mul]; rw [hclen] at hi2; omega, fun k hk => r3 k (hi3 k hk),
            fun J hJ hdom Im' hf rest hrest => ?_, by rw [Nat.succ_mul]; rw [hclen] at hi6; omega⟩
          rcases List.mem_cons.mp hJ with rfl | htl_m
          · have hokJ := hok_row J hIm2P hdom
            rw [hqF, Option.some.injEq] at hokJ
            have hEq : Im = Im' := Option.some.inj (by rw [← hokJ] at hf; exact hf)
            subst hEq
            exact r3 _ (hi4 _ (List.mem_map.mpr ⟨rest, hrest, rfl⟩))
          · exact r4 J htl_m hdom Im' hf rest hrest
  let stepC := fun (acc : AVLMap (ℕ ×ₗ List (Slot α)) Unit × ℕ) (s₀ : Slot α) =>
    let qRow := b.fmr.findWithCost s₀
    match qRow.1 with
    | none => (acc.1, acc.2 + qRow.2 + 1)
    | some row => sortedP.foldl (stepCInner s₀ row) (acc.1, acc.2 + qRow.2 + 1)
  have hfmr_h : b.fmr.cachedHeight ≤ 2 * Nat.log 2 (2 * P.card + 4) := by
    have h1 := hfmr_v.cachedHeight_le_two_mul_log
    have h2 : (AVLMap.keys b.fmr).card + 1 ≤ 2 * P.card + 4 := by rw [hfmr_k]; omega
    have h3 := Nat.log_mono_right (b := 2) h2; omega
  have hloopC : ∀ (ss : List (Slot α)) (t : AVLMap (ℕ ×ₗ List (Slot α)) Unit) (c0 : ℕ),
      (∀ s ∈ ss, s ∈ partSlots P) →
      Inv t →
      (AVLMap.keys t).card + ss.length * (P.card * tuples3.length) ≤ boundN →
      let r := ss.foldl stepC (t, c0)
      Inv r.1 ∧
      (AVLMap.keys r.1).card ≤ (AVLMap.keys t).card + ss.length * (P.card * tuples3.length) ∧
      (∀ k ∈ AVLMap.keys t, k ∈ AVLMap.keys r.1) ∧
      (∀ s₀ ∈ ss, ∀ Im2 ∈ P,
        (∀ X ∈ P, Im2 ≤ X → ∀ K ∈ P, X < K → X.finish ≤ K.start → Slot.avail s₀ K) →
        ∀ Im, (fmrFull P s₀ Im2).1 = some Im →
        ∀ rest ∈ tuples3,
          let canon := insertSortList (s₀ :: Slot.real Im2 :: Slot.real Im :: rest)
          toLex (maxRank - (canon.map (slotRank P)).sum, canon) ∈ AVLMap.keys r.1) ∧
      r.2 ≤ c0 + ss.length * (2 * L + P.card * (2 * L + tuples3.length * stepPerCand)) := by
    intro ss
    induction ss with
    | nil =>
      intro t c0 _ hinv _
      simp only [List.foldl_nil, List.length_nil, zero_mul, add_zero, List.not_mem_nil,
        IsEmpty.forall_iff, implies_true, true_and]
      exact ⟨hinv, le_rfl, fun _ h => h, le_rfl⟩
    | cons s₀ tl ih =>
      intro t c0 hssP hinv hcard
      have hs₀P : s₀ ∈ partSlots P := hssP s₀ (List.mem_cons_self ..)
      have htlP : ∀ s ∈ tl, s ∈ partSlots P := fun s hs => hssP s (List.mem_cons_of_mem s₀ hs)
      obtain ⟨row, hrow_f, hrv_row, hrk_row, hvm_row, hok_row⟩ := hfmr_rows s₀ hs₀P
      have hqR_c : (b.fmr.findWithCost s₀).2 + 1 ≤ 2 * L := by
        have := (b.fmr.findWithCost_spec s₀ hfmr_v).2.2; omega
      rw [List.length_cons, Nat.succ_mul] at hcard
      simp only [List.foldl_cons, List.length_cons]
      have hstep : stepC (t, c0) s₀ =
          sortedP.foldl (stepCInner s₀ row) (t, c0 + (b.fmr.findWithCost s₀).2 + 1) := by
        dsimp only [stepC]; rw [hrow_f]
      rw [hstep]
      have hlenP : sortedP.length = P.card := Finset.length_sort _
      set resIn := sortedP.foldl (stepCInner s₀ row) (t, c0 + (b.fmr.findWithCost s₀).2 + 1)
      obtain ⟨ci1, ci2, ci3, ci4, ci5⟩ := hloopCInner s₀ hs₀P row hrv_row hrk_row hvm_row hok_row
        sortedP t (c0 + (b.fmr.findWithCost s₀).2 + 1) (fun y hy => (Finset.mem_sort _).mp hy)
        hinv (by rw [hlenP]; omega)
      change (AVLMap.keys resIn.1).card ≤
        (AVLMap.keys t).card + sortedP.length * tuples3.length at ci2
      change resIn.2 ≤ c0 + (b.fmr.findWithCost s₀).2 + 1 +
        sortedP.length * (2 * L + tuples3.length * stepPerCand) at ci5
      rw [hlenP] at ci2 ci5
      obtain ⟨r1, r2, r3, r4, r5⟩ := ih resIn.1 resIn.2 htlP ci1 (by omega)
      have heta : (resIn.1, resIn.2) = resIn := rfl
      rw [heta] at r1 r2 r3 r4 r5
      refine ⟨r1, by rw [Nat.succ_mul]; omega, fun k hk => r3 k (ci3 k hk),
        fun s hs Im2 hIm2 hdom Im hf rest hrest => ?_, by rw [Nat.succ_mul]; omega⟩
      rcases List.mem_cons.mp hs with rfl | htl_m
      · exact r3 _ (ci4 Im2 ((Finset.mem_sort _).mpr hIm2) hdom Im hf rest hrest)
      · exact r4 s htl_m Im2 hIm2 hdom Im hf rest hrest
  -- Chain Loop A -> Loop B -> Loop C!
  have hlen_in : b.inactRev.length ≤ P.card := by
    rw [hinactRev, List.length_reverse, Finset.length_sort]
    exact Finset.card_le_card Finset.sdiff_subset
  have hlen_ac : b.activeRev.length ≤ P.card := by
    rw [hactRev, List.length_reverse, Finset.length_sort]
    exact Finset.card_le_card (activeSet_subset P)
  have hcapA : b.inactRev.length * tuples2.length ≤ (2 * P.card + 1) ^ (m - 1) := by
    have h1 : b.inactRev.length ≤ 2 * P.card + 1 := by omega
    rw [hlen2, ← hpow_split1]; exact Nat.mul_le_mul h1 hpow_m2
  have hcapB : b.activeRev.length * tuples2.length ≤ (2 * P.card + 1) ^ (m - 1) := by
    have h1 : b.activeRev.length ≤ 2 * P.card + 1 := by omega
    rw [hlen2, ← hpow_split1]; exact Nat.mul_le_mul h1 hpow_m2
  have hcapC : slotsSorted.length * (P.card * tuples3.length) ≤ (2 * P.card + 1) ^ (m - 1) := by
    have h1 : P.card ≤ 2 * P.card + 1 := by omega
    rw [hslots_len, hlen3, ← hpow_split2]
    exact Nat.mul_le_mul hcs (Nat.mul_le_mul h1 hpow_m3)
  have hInv0 : Inv .nil := ⟨AVLMap.valid_nil, fun _ h => by simp [AVLMap.keys_nil] at h⟩
  set stA := b.inactRev.foldl stepA (.nil, (buildRankMapWithCost slotsSorted).2 + 1)
  obtain ⟨hA1, hA2, _, hA4, hA5⟩ :=
    hloopA b.inactRev .nil ((buildRankMapWithCost slotsSorted).2 + 1)
    (fun x hx => by
      rw [hinactRev, List.mem_reverse, Finset.mem_sort, Finset.mem_sdiff] at hx; exact hx.1)
    hInv0 (by simp only [AVLMap.keys_nil, Finset.card_empty, zero_add, boundN]; omega)
  have hA2' : (AVLMap.keys stA.1).card ≤ b.inactRev.length * tuples2.length := by
    simpa [AVLMap.keys_nil] using hA2
  change stA.2 ≤ (buildRankMapWithCost slotsSorted).2 + 1 +
    b.inactRev.length * (P.card + 2 + tuples2.length * stepPerCand) at hA5
  set stB := b.activeRev.foldl stepB stA
  obtain ⟨hB1, hB2, hB3, hB4, hB5⟩ := hloopB b.activeRev stA.1 stA.2
    (fun x hx => by
      rw [hactRev, List.mem_reverse, Finset.mem_sort] at hx; exact activeSet_subset P hx)
    hA1 (by dsimp only [boundN]; omega)
  have hetaA : (stA.1, stA.2) = stA := rfl
  rw [hetaA] at hB1 hB2 hB3 hB4 hB5
  change (AVLMap.keys stB.1).card ≤ (AVLMap.keys stA.1).card + b.activeRev.length * tuples2.length
    at hB2
  change stB.2 ≤ stA.2 + b.activeRev.length * (L + 1 + tuples2.length * stepPerCand) at hB5
  set stC := slotsSorted.foldl stepC stB
  obtain ⟨hC1, hC2, hC3, hC4, hC5⟩ := hloopC slotsSorted stB.1 stB.2
    (fun s hs => (Finset.mem_sort _).mp hs) hB1 (by dsimp only [boundN]; omega)
  have hetaB : (stB.1, stB.2) = stB := rfl
  rw [hetaB] at hC1 hC2 hC3 hC4 hC5
  change (AVLMap.keys stC.1).card ≤
    (AVLMap.keys stB.1).card + slotsSorted.length * (P.card * tuples3.length) at hC2
  change stC.2 ≤ stB.2 +
    slotsSorted.length * (2 * L + P.card * (2 * L + tuples3.length * stepPerCand)) at hC5
  have hstC_eq : (enumCompressibleWithCost P b m).1 =
    stC.1.toList.map fun kv => (ofLex kv.1).2 := rfl
  have hstC_card : (AVLMap.keys stC.1).card ≤ boundN := by dsimp only [boundN]; omega
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · -- (1) Every output list has length `m`, sorted, elements in `partSlots P`
    intro Ls hLs
    rw [hstC_eq, List.mem_map] at hLs
    obtain ⟨kv, hkv, rfl⟩ := hLs
    have hkm : kv.1 ∈ AVLMap.keys stC.1 := AVLMap.mem_keys_iff_exists_toList.mpr ⟨kv.2, hkv⟩
    have hinv := hC1.2 kv.1 hkm
    exact ⟨hinv.1, hinv.2.1, hinv.2.2.1⟩
  · -- (2) Non-increasing rank sum order
    rw [hstC_eq]
    have hpw := avlMap_toList_pairwise_lt hC1.1
    rw [List.pairwise_map] at hpw ⊢
    have hmem_all : ∀ kv ∈ stC.1.toList,
        let Ls := (ofLex kv.1).2
        (ofLex kv.1).1 = maxRank - (Ls.map (slotRank P)).sum ∧
          (Ls.map (slotRank P)).sum ≤ maxRank := by
      intro kv hkv
      have hkm : kv.1 ∈ AVLMap.keys stC.1 := AVLMap.mem_keys_iff_exists_toList.mpr ⟨kv.2, hkv⟩
      have hinv := hC1.2 kv.1 hkm
      refine ⟨hinv.2.2.2, ?_⟩
      have hsum_le : ∀ (xs : List (Slot α)), (xs.map (slotRank P)).sum ≤
          xs.length * (partSlots P).card := by
        intro xs
        induction xs with
        | nil => simp
        | cons a tl ih =>
          simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
          have : slotRank P a ≤ (partSlots P).card :=
            (List.idxOf_le_length).trans (by rw [Finset.length_sort])
          omega
      have := hsum_le (ofLex kv.1).2
      rw [hinv.1] at this; exact this
    -- Extract pairwise comparison using `List.pairwise_iff_getElem`
    rw [List.pairwise_iff_getElem] at hpw ⊢
    intro i j hi hj hij
    have hlt := hpw i j hi hj hij
    have hi_inv := hmem_all _ (List.getElem_mem hi)
    have hj_inv := hmem_all _ (List.getElem_mem hj)
    have hfst_le : (ofLex stC.1.toList[i].1).1 ≤ (ofLex stC.1.toList[j].1).1 := by
      rw [Prod.Lex.lt_iff] at hlt
      rcases hlt with h1 | ⟨h1, _⟩
      · exact le_of_lt h1
      · exact le_of_eq h1
    rw [hi_inv.1, hj_inv.1] at hfst_le
    omega
  · -- (3) Completeness for all `ValidGeneralState` + `IsCompressibleSlot`
    intro G hvG hcomp
    rw [hstC_eq, List.mem_map]
    have hmem_slots : ∀ j, G j ∈ partSlots P := hcomp.1
    have hG_mono : Monotone G := hcomp.2.1
    obtain ⟨Im, hImP, hGlast, htypes⟩ := hcomp.2.2
    have hsum_G : ((sortVecToList G).map (slotRank P)).sum = stateRankSum P G := by
      rw [sortVecToList_eq_of_mono hG_mono, List.map_map]; rfl
    have hmem_key : toLex (maxRank - ((sortVecToList G).map (slotRank P)).sum, sortVecToList G) ∈
        AVLMap.keys stC.1 := by
      rcases htypes with ⟨hIm_na, q, hq_lt, K, hlatK, hGq⟩ |
        ⟨hIm_a, p, hp_lt, Ip, hIpA, hGp, hlcIp⟩ |
        ⟨Im2, hIm2P, hGm2, hfmr_eq⟩
      · -- Type (a)
        have hqne : q ≠ ⟨m - 1, by omega⟩ := fun h => by rw [h] at hq_lt; dsimp only at hq_lt; omega
        obtain ⟨rest, hrlen, hrmem, hrperm⟩ := list_drop_two_perm (G := G) hqne
        have hrest_in : rest ∈ tuples2 := mem_slotTuples_iff.mpr ⟨hrlen, fun s hs => by
          obtain ⟨j, rfl⟩ := hrmem s hs; exact (Finset.mem_sort _).mpr (hmem_slots j)⟩
        have hcanon_eq : insertSortList (Slot.real K :: Slot.real Im :: rest) =
          sortVecToList G := by
          rw [← hGq, ← hGlast]
          exact insertSortList_eq_of_perm hrperm
        have hIm_inact : Im ∈ b.inactRev := by
          rw [hinactRev, List.mem_reverse, Finset.mem_sort, Finset.mem_sdiff]
          exact ⟨hImP, hIm_na⟩
        have hA_in := hA4 Im hIm_inact K hlatK rest hrest_in
        rw [hcanon_eq] at hA_in
        exact hC3 _ (hB3 _ hA_in)
      · -- Type (b)
        have hpne : p ≠ ⟨m - 1, by omega⟩ := fun h => by rw [h] at hp_lt; dsimp only at hp_lt; omega
        obtain ⟨rest, hrlen, hrmem, hrperm⟩ := list_drop_two_perm (G := G) hpne
        have hrest_in : rest ∈ tuples2 := mem_slotTuples_iff.mpr ⟨hrlen, fun s hs => by
          obtain ⟨j, rfl⟩ := hrmem s hs; exact (Finset.mem_sort _).mpr (hmem_slots j)⟩
        have hcanon_eq : insertSortList (Slot.real Ip :: Slot.real Im :: rest) =
          sortVecToList G := by
          rw [← hGp, ← hGlast]
          exact insertSortList_eq_of_perm hrperm
        have hIp_act : Ip ∈ b.activeRev := by
          rw [hactRev, List.mem_reverse, Finset.mem_sort]; exact hIpA
        have hB_in := hB4 Ip hIp_act Im hlcIp rest hrest_in
        rw [hcanon_eq] at hB_in
        exact hC3 _ hB_in
      · -- Type (c)
        have h0_m2 : (⟨0, by omega⟩ : Fin m) ≠ ⟨m - 2, by omega⟩ := fun h => by
          have := congrArg Fin.val h; dsimp only at this; omega
        have h0_m1 : (⟨0, by omega⟩ : Fin m) ≠ ⟨m - 1, by omega⟩ := fun h => by
          have := congrArg Fin.val h; dsimp only at this; omega
        have hm2_m1 : (⟨m - 2, by omega⟩ : Fin m) ≠ ⟨m - 1, by omega⟩ := fun h => by
          have := congrArg Fin.val h; dsimp only at this; omega
        obtain ⟨rest, hrlen, hrmem, hrperm⟩ := list_drop_three_perm (G := G) h0_m2 h0_m1 hm2_m1
        have hrest_in : rest ∈ tuples3 := mem_slotTuples_iff.mpr ⟨hrlen, fun s hs => by
          obtain ⟨j, rfl⟩ := hrmem s hs; exact (Finset.mem_sort _).mpr (hmem_slots j)⟩
        have hcanon_eq : insertSortList (G ⟨0, by omega⟩ :: Slot.real Im2 :: Slot.real Im :: rest) =
            sortVecToList G := by
          rw [← hGm2, ← hGlast]
          exact insertSortList_eq_of_perm hrperm
        have hdom : ∀ X ∈ P, Im2 ≤ X → ∀ K ∈ P, X < K → X.finish ≤ K.start →
            Slot.avail (G ⟨0, by omega⟩) K := by
          intro X hXP hIm2X K hKP _ hcompXK
          have hle0 : G ⟨0, by omega⟩ ≤ Slot.real X :=
            le_trans (hGm2 ▸ hG_mono (Fin.mk_le_mk.mpr (Nat.zero_le _))) hIm2X
          exact slot_avail_of_le hle0 (hvG.2.1 ⟨0, by omega⟩).2.2
            (fun Y hY => (Slot.real.inj hY) ▸ hXP) hKP hcompXK
        have hC_in := hC4 (G ⟨0, by omega⟩) ((Finset.mem_sort _).mpr (hmem_slots ⟨0, by omega⟩))
          Im2 hIm2P hdom Im hfmr_eq rest hrest_in
        rw [hcanon_eq] at hC_in
        exact hC_in
    obtain ⟨v, hv_list⟩ := AVLMap.mem_keys_iff_exists_toList.mp hmem_key
    exact ⟨(_, v), hv_list, rfl⟩
  · -- (4) Length bound `≤ 3 * (2 * P.card + 1) ^ (m - 1)`
    rw [hstC_eq, List.length_map, AVLMap.toList_length_eq_card hC1.1]
    exact hstC_card
  · -- (5) Cost bound `≤ 20 * (m ^ 2 + m + 1) * (2 * P.card + 1) ^ (m - 1) * L ^ 2`
    change stC.2 + (stC.1.toList.map fun kv => (ofLex kv.1).2).length + 1 ≤
      20 * (m ^ 2 + m + 1) * (2 * P.card + 1) ^ (m - 1) * L ^ 2
    have hpow_pos : 1 ≤ (2 * P.card + 1) ^ (m - 1) := Nat.one_le_pow _ _ (by omega)
    have hP2_le : (2 * P.card + 1) ^ 2 ≤ (2 * P.card + 1) ^ (m - 1) :=
      Nat.pow_le_pow_right hSpos (by omega)
    have hP_le : 2 * P.card + 1 ≤ (2 * P.card + 1) ^ (m - 1) := by
      have := Nat.pow_le_pow_right hSpos (show 1 ≤ m - 1 by omega); simpa using this
    have hM_pos : 1 ≤ m ^ 2 + m + 1 := by omega
    have hML : 5 ≤ (m ^ 2 + m + 1) * L := by nlinarith only [hM_pos, hL]
    have hbase : 1 ≤ (m ^ 2 + m + 1) * (2 * P.card + 1) ^ (m - 1) * L ^ 2 := by
      have h1 := Nat.mul_le_mul hM_pos hpow_pos
      have h2 := Nat.mul_le_mul h1 hLsq; omega
    set U := (m ^ 2 + m + 1) * (2 * P.card + 1) ^ (m - 1) * L ^ 2
    have hout_len : (stC.1.toList.map fun kv => (ofLex kv.1).2).length ≤
      3 * (2 * P.card + 1) ^ (m - 1) := by
      rw [List.length_map, AVLMap.toList_length_eq_card hC1.1]; exact hstC_card
    have hrc_U : (buildRankMapWithCost slotsSorted).2 + 1 ≤ U := by
      have h1 : 2 * Nat.log 2 (2 * P.card + 4) + 3 ≤ 2 * L := by omega
      have h2 : (2 * P.card + 1) * (2 * Nat.log 2 (2 * P.card + 4) + 3) ≤
          (2 * P.card + 1) ^ (m - 1) * (2 * L) := Nat.mul_le_mul hP_le h1
      have h3 : 2 * L + 2 ≤ L ^ 2 := by nlinarith only [hL]
      have h4 : (2 * P.card + 1) ^ (m - 1) * (2 * L + 2) ≤ (2 * P.card + 1) ^ (m - 1) * L ^ 2 :=
        Nat.mul_le_mul_left _ h3
      have h5 : (2 * P.card + 1) ^ (m - 1) * L ^ 2 ≤ U := by
        dsimp only [U]
        have := Nat.mul_le_mul_right ((2 * P.card + 1) ^ (m - 1) * L ^ 2) hM_pos
        nlinarith only [this]
      nlinarith only [hrc, h2, h4, h5, hpow_pos]
    have hA_term : b.inactRev.length * (P.card + 2 + tuples2.length * stepPerCand) ≤ 6 * U := by
      rw [Nat.mul_add]
      have t1 : b.inactRev.length * (P.card + 2) ≤ U := by
        have ha : b.inactRev.length ≤ 2 * P.card + 1 := by omega
        have hb : P.card + 2 ≤ 2 * (2 * P.card + 1) := by omega
        have hm1 : b.inactRev.length * (P.card + 2) ≤ 2 * (2 * P.card + 1) ^ 2 := by
          have := Nat.mul_le_mul ha hb; nlinarith only [this]
        have hm2 : 2 * (2 * P.card + 1) ^ 2 ≤ 2 * (2 * P.card + 1) ^ (m - 1) := by omega
        have hm3 : 2 ≤ (m ^ 2 + m + 1) * L ^ 2 := by nlinarith only [hM_pos, hLsq]
        have hm4 := Nat.mul_le_mul_right ((2 * P.card + 1) ^ (m - 1)) hm3
        dsimp only [U]; nlinarith only [hm1, hm2, hm4]
      have t2 : b.inactRev.length * (tuples2.length * stepPerCand) ≤ 5 * U := by
        rw [← Nat.mul_assoc]
        have h1 := Nat.mul_le_mul hcapA hstep_le
        have h2 : (2 * P.card + 1) ^ (m - 1) * (5 * (m ^ 2 + m + 1) * L) ≤
            (2 * P.card + 1) ^ (m - 1) * (5 * (m ^ 2 + m + 1) * L ^ 2) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by nlinarith only [hL]))
        dsimp only [U]; nlinarith only [h1, h2]
      omega
    have hB_term : b.activeRev.length * (L + 1 + tuples2.length * stepPerCand) ≤ 6 * U := by
      rw [Nat.mul_add]
      have t1 : b.activeRev.length * (L + 1) ≤ U := by
        have ha : b.activeRev.length ≤ (2 * P.card + 1) ^ (m - 1) := le_trans (by omega) hP_le
        have hb : L + 1 ≤ (m ^ 2 + m + 1) * L ^ 2 := by nlinarith only [hM_pos, hL, hLsq]
        have hm := Nat.mul_le_mul ha hb
        dsimp only [U]; nlinarith only [hm]
      have t2 : b.activeRev.length * (tuples2.length * stepPerCand) ≤ 5 * U := by
        rw [← Nat.mul_assoc]
        have h1 := Nat.mul_le_mul hcapB hstep_le
        have h2 : (2 * P.card + 1) ^ (m - 1) * (5 * (m ^ 2 + m + 1) * L) ≤
            (2 * P.card + 1) ^ (m - 1) * (5 * (m ^ 2 + m + 1) * L ^ 2) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by nlinarith only [hL]))
        dsimp only [U]; nlinarith only [h1, h2]
      omega
    have hC_term : slotsSorted.length * (2 * L + P.card * (2 * L + tuples3.length * stepPerCand)) ≤
        6 * U := by
      have hdist : slotsSorted.length * (2 * L + P.card * (2 * L + tuples3.length * stepPerCand)) =
          slotsSorted.length * (2 * L) + slotsSorted.length * P.card * (2 * L) +
          slotsSorted.length * (P.card * tuples3.length) * stepPerCand := by ring
      rw [hdist]
      have t1 : slotsSorted.length * (2 * L) + slotsSorted.length * P.card * (2 * L) ≤ U := by
        have h1 : slotsSorted.length * (2 * L) + slotsSorted.length * P.card * (2 * L) =
            slotsSorted.length * (P.card + 1) * (2 * L) := by ring
        rw [h1]
        have ha : slotsSorted.length ≤ 2 * P.card + 1 := by omega
        have hb : P.card + 1 ≤ 2 * P.card + 1 := by omega
        have hm1 : slotsSorted.length * (P.card + 1) ≤ (2 * P.card + 1) ^ 2 := by
          have := Nat.mul_le_mul ha hb; nlinarith only [this]
        have hm2 : slotsSorted.length * (P.card + 1) ≤ (2 * P.card + 1) ^ (m - 1) :=
          le_trans hm1 hP2_le
        have h2L : 2 * L ≤ (m ^ 2 + m + 1) * L ^ 2 := by nlinarith only [hM_pos, hL, hLsq]
        have hm3 := Nat.mul_le_mul hm2 h2L
        dsimp only [U]; nlinarith only [hm3]
      have t2 : slotsSorted.length * (P.card * tuples3.length) * stepPerCand ≤ 5 * U := by
        have h1 := Nat.mul_le_mul hcapC hstep_le
        have h2 : (2 * P.card + 1) ^ (m - 1) * (5 * (m ^ 2 + m + 1) * L) ≤
            (2 * P.card + 1) ^ (m - 1) * (5 * (m ^ 2 + m + 1) * L ^ 2) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by nlinarith only [hL]))
        dsimp only [U]; nlinarith only [h1, h2]
      omega
    have hout_U : (stC.1.toList.map fun kv => (ofLex kv.1).2).length + 1 ≤ U := by
      have h3 : 4 ≤ (m ^ 2 + m + 1) * L ^ 2 := by nlinarith only [hM_pos, hLsq]
      have hm := Nat.mul_le_mul_right ((2 * P.card + 1) ^ (m - 1)) h3
      dsimp only [U]; nlinarith only [hout_len, hpow_pos, hm]
    have h20 : 20 * (m ^ 2 + m + 1) * (2 * P.card + 1) ^ (m - 1) * L ^ 2 = 20 * U := by
      dsimp only [U]; ring
    rw [h20]
    omega

end CompressibleEnumeration

end Papers.arxiv_2203_14310
