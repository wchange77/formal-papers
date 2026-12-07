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

public import Papers.arxiv_2203_14310.MultiMachineGeneralPart
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# General `m`-Machine Part Structure, DP Builder & Entry Evaluator (§3.2)

This module packages the per-part data structure (`GeneralPart`) for Section 3.2 of
`arXiv:2203.14310` (`main.tex:1190-1245`), its reverse-rank DP builder
(`GeneralPart.buildWithCost`), the fast `Slot.orig ⊤` exit loop (`stepTopWithCost`), and the
general rounded entry-state evaluator (`GeneralPart.evalEntryWithCost`):

1. **`GeneralPart.buildWithCost`**: constructs `GeneralPartBase`, enumerates compressible states
   via `enumCompressibleWithCost` in non-increasing `stateRankSum` order, and populates `compTbl`
   in `O_m((|P| + 1)^(m - 1) * log³(|P| + 4))` visits.
2. **`stepTopWithCost`**: handles entry states containing `Slot.orig ⊤` (where `ValidOrig P ⊤`
   implies no two intervals in `P` are compatible) in `≤ m` calls to `nextGreedyStateWithCost`.
3. **`GeneralPart.evalEntryWithCost`**: evaluates any valid monotone rounded entry state
   `u : Fin m → WithTop α` in `O_m(log³(|P| + 4))` visits, returning the exact exit slot list
   (of length `m`, matching the multiset of `slotSimList m (fun j => Slot.orig (u j)) (P.sort)`)
   and accepted count.

## Main definitions

- `GeneralPart`, `GeneralPart.Rep`, `GeneralPart.buildWithCost`.
- `stepTopWithCost`, `GeneralPart.evalEntryWithCost`.

## Main results

- `GeneralPart.buildWithCost_spec`.
- `stepTopWithCost_spec`, `GeneralPart.evalEntryWithCost_spec`.
-/

public section

namespace Papers.arxiv_2203_14310

open Cslib.DataStructure

section GeneralPartEntry

/-- Complete per-part data structure for `m ≥ 3` machines (§3.2): auxiliary trees/FMR/ETT
together with the precomputed DP table `compTbl` over all compressible states. -/
structure GeneralPart (α : Type) [LinearOrder α] (m : ℕ) where
  /-- Static range-tree, ETT, active-map, and FMR base structures for the part. -/
  base : GeneralPartBase α
  /-- Precomputed transition table mapping sorted compressible states to `(exitSlots, count)`. -/
  compTbl : AVLMap (List (Slot α)) (List (Slot α) × ℕ)

variable {α : Type} [LinearOrder α]

/-- Representation invariant for a built `GeneralPart` on part `P` (`3 ≤ m`). -/
@[expose] def GeneralPart.Rep (P : Finset (Interval α)) {m : ℕ} (hm : 3 ≤ m)
    (gp : GeneralPart α m) : Prop :=
  gp.base.Rep P ∧ GenTblRep P hm gp.compTbl 0

private theorem stateRankSum_eq_sortVecToList (P : Finset (Interval α)) {m : ℕ}
    (G : Fin m → Slot α) :
    stateRankSum P G = ((sortVecToList G).map (slotRank P)).sum := by
  have hperm : (sortVecToList G).Perm ((List.finRange m).map G) :=
    Multiset.coe_eq_coe.mp (sortVecToList_perm G)
  have hmap : ((sortVecToList G).map (slotRank P)).Perm
      (((List.finRange m).map G).map (slotRank P)) := hperm.map (slotRank P)
  rw [hmap.sum_eq, List.map_map]
  rfl

private theorem real_mem_of_mem_partSlots {P : Finset (Interval α)} {I : Interval α}
    (h : Slot.real I ∈ partSlots P) : I ∈ P := by
  rw [mem_partSlots_iff] at h
  rcases h with ⟨J, hJP, hJ⟩ | ⟨_, _, hJ⟩ | hJ
  · exact Slot.real.inj hJ ▸ hJP
  · cases hJ
  · cases hJ

private theorem avl_insert_card_le {K V : Type*} [LinearOrder K]
    (t : AVLMap K V) (k : K) (v : V) (hv : t.Valid) :
    (AVLMap.keys (t.insertWithCost k v).1).card ≤ (AVLMap.keys t).card + 1 := by
  classical
  obtain ⟨hv', _, hfs, hfo, _⟩ := t.insertWithCost_spec k v hv
  have hsub : AVLMap.keys (t.insertWithCost k v).1 ⊆ insert k (AVLMap.keys t) := by
    intro x hx
    rw [Finset.mem_insert]
    by_cases hxk : x = k
    · exact Or.inl hxk
    · right
      by_contra hno
      have h1 := (t.findWithCost_spec x hv).1.mpr hno
      have h2 := ((t.insertWithCost k v).1.findWithCost_spec x hv').1
      rw [hfo x hxk] at h2
      exact h2.mp h1 hx
  exact le_trans (Finset.card_le_card hsub) (Finset.card_insert_le k (AVLMap.keys t))

/-- **Reverse-Rank DP Builder (§3.2)**: builds `GeneralPartBase`, enumerates compressible states
in non-increasing `stateRankSum` order, and fills `compTbl` by evaluating each state against the
already-filled strictly higher-rank entries. -/
@[expose] noncomputable def GeneralPart.buildWithCost (P : Finset (Interval α)) {m : ℕ}
    (hm : 3 ≤ m) : GeneralPart α m × ℕ :=
  let rBase := GeneralPartBase.buildWithCost P
  let rEnum := enumCompressibleWithCost P rBase.1 m
  let rFold := rEnum.1.foldl
    (fun (acc : AVLMap (List (Slot α)) (List (Slot α) × ℕ) × ℕ) (L : List (Slot α)) =>
      let G : Fin m → Slot α := fun j => L.getD j.1 (Slot.orig ⊤)
      let rEval := evalGeneralStateWithCost rBase.1 hm acc.1 (m + 1) G
      let rIns := acc.1.insertWithCost L rEval.1
      (rIns.1, acc.2 + rEval.2 + rIns.2 + m + 1))
    (AVLMap.nil, 0)
  ({ base := rBase.1, compTbl := rFold.1 }, rBase.2 + rEnum.2 + rFold.2 + 1)

/-- Exact correctness and `O_m((2|P|+1)^(m-1) * log³(2|P|+4))` visit bound for
`GeneralPart.buildWithCost`. -/
theorem GeneralPart.buildWithCost_spec {P : Finset (Interval α)} (hd : DistinctEndpoints P)
    {m : ℕ} (hm : 3 ≤ m) :
    let res := GeneralPart.buildWithCost P hm
    res.1.Rep P hm ∧
    res.2 ≤ 4500 * (m + 2) * (m ^ 2 + m + 1) * (2 * P.card + 1) ^ (m - 1) *
      (Nat.log 2 (2 * P.card + 4) + 5) ^ 3 := by
  obtain ⟨hb_rep, hb_cost⟩ := GeneralPartBase.buildWithCost_spec hd
  set b := (GeneralPartBase.buildWithCost P).1
  obtain ⟨henum_m, henum_pw, henum_cov, henum_len, henum_cost⟩ :=
    enumCompressibleWithCost_spec hb_rep hm
  set enumL := (enumCompressibleWithCost P b m).1
  set L := Nat.log 2 (2 * P.card + 4) + 5
  have hL : 5 ≤ L := by omega
  have hLsq : 25 ≤ L ^ 2 := by nlinarith only [hL]
  have hLcb : 125 ≤ L ^ 3 := by nlinarith only [hL, hLsq]
  have hL_le_sq : L ≤ L ^ 2 := by nlinarith only [hL]
  have hLsq_le_cb : L ^ 2 ≤ L ^ 3 := by nlinarith only [hL, hLsq]
  set M := 2 * P.card + 1
  have hMpos : 1 ≤ M := by omega
  have hMpow : 1 ≤ M ^ (m - 1) := Nat.one_le_pow _ _ hMpos
  have htbl_height_le : ∀ tbl : AVLMap (List (Slot α)) (List (Slot α) × ℕ),
      tbl.Valid → (AVLMap.keys tbl).card ≤ 3 * M ^ (m - 1) → tbl.cachedHeight ≤ 2 * m * L := by
    intro tbl htv htc
    have h1 := htv.cachedHeight_le_two_mul_log
    have h2 : (AVLMap.keys tbl).card + 1 ≤ 2 ^ (m * L) := by
      have h2L : M < 2 ^ (Nat.log 2 (2 * P.card + 4) + 1) := by
        have := Nat.lt_pow_succ_log_self Nat.one_lt_two (2 * P.card + 4); omega
      have h2L' : M ≤ 2 ^ (L - 2) :=
        le_trans (le_of_lt h2L) (Nat.pow_le_pow_right (by omega) (by omega))
      have hp := Nat.pow_le_pow_left h2L' (m - 1)
      have h4 : 4 ≤ 2 ^ 3 := by decide
      calc (AVLMap.keys tbl).card + 1
          ≤ 3 * M ^ (m - 1) + 1 := by omega
        _ ≤ 4 * M ^ (m - 1) := by omega
        _ ≤ 2 ^ 3 * (2 ^ (L - 2)) ^ (m - 1) := Nat.mul_le_mul h4 hp
        _ = 2 ^ (3 + (L - 2) * (m - 1)) := by rw [← pow_mul, ← pow_add]
        _ ≤ 2 ^ (m * L) := by
            apply Nat.pow_le_pow_right (by omega)
            have hLm : (L - 2) * (m - 1) ≤ (L - 2) * m := Nat.mul_le_mul_left _ (by omega)
            have hL2 : (L - 2) * m + 2 * m = L * m := by
              rw [← Nat.add_mul, Nat.sub_add_cancel (by omega)]
            rw [Nat.mul_comm m L]; omega
    have hlog : Nat.log 2 ((AVLMap.keys tbl).card + 1) ≤ m * L := by
      by_contra hlt
      have hge : m * L + 1 ≤ Nat.log 2 ((AVLMap.keys tbl).card + 1) := by omega
      have h1' := Nat.pow_le_pow_right (by omega : 1 ≤ 2) hge
      have h2' := Nat.pow_log_le_self 2 (by omega : (AVLMap.keys tbl).card + 1 ≠ 0)
      have h3' : 2 ^ (m * L) < 2 ^ (m * L + 1) := Nat.pow_lt_pow_right Nat.one_lt_two (by omega)
      omega
    nlinarith only [h1, hlog]
  set stepCost := (m + 2) * (160 * m ^ 2 + 160 * m + 110) * L ^ 3
  let step := fun (acc : AVLMap (List (Slot α)) (List (Slot α) × ℕ) × ℕ) (S : List (Slot α)) =>
    let G : Fin m → Slot α := fun j => S.getD j.1 (Slot.orig ⊤)
    let rEval := evalGeneralStateWithCost b hm acc.1 (m + 1) G
    let rIns := acc.1.insertWithCost S rEval.1
    (rIns.1, acc.2 + rEval.2 + rIns.2 + m + 1)
  have hfold : ∀ (xs : List (List (Slot α)))
      (tbl : AVLMap (List (Slot α)) (List (Slot α) × ℕ)) (c0 : ℕ),
      (∀ S ∈ xs, S.length = m ∧ S.Pairwise (· ≤ ·) ∧ ∀ s ∈ S, s ∈ partSlots P) →
      (xs.Pairwise fun L₁ L₂ => (L₂.map (slotRank P)).sum ≤ (L₁.map (slotRank P)).sum) →
      tbl.Valid →
      (AVLMap.keys tbl).card + xs.length ≤ 3 * M ^ (m - 1) →
      (∀ G : Fin m → Slot α, ValidGeneralState P (by omega) G →
        IsCompressibleSlot P (by omega) G → sortVecToList G ∉ xs →
        ∃ exitL cnt,
          (tbl.findWithCost (sortVecToList G)).1 = some (exitL, cnt) ∧
          (exitL : Multiset (Slot α)) =
            slotsMultiset (slotSimList m G (partTail P (by omega) G)).1 ∧
          cnt = (slotSimList m G (partTail P (by omega) G)).2) →
      let r := xs.foldl step (tbl, c0)
      r.1.Valid ∧
      (AVLMap.keys r.1).card ≤ 3 * M ^ (m - 1) ∧
      (∀ G : Fin m → Slot α, ValidGeneralState P (by omega) G →
        IsCompressibleSlot P (by omega) G →
        ∃ exitL cnt,
          (r.1.findWithCost (sortVecToList G)).1 = some (exitL, cnt) ∧
          (exitL : Multiset (Slot α)) =
            slotsMultiset (slotSimList m G (partTail P (by omega) G)).1 ∧
          cnt = (slotSimList m G (partTail P (by omega) G)).2) ∧
      r.2 ≤ c0 + xs.length * stepCost := by
    intro xs
    induction xs with
    | nil =>
      intro tbl c0 _ _ htv htc hcov
      simp only [List.foldl_nil, List.length_nil, Nat.zero_mul, Nat.add_zero]
      exact ⟨htv, by omega, fun G hvG hcG => hcov G hvG hcG (by simp), le_rfl⟩
    | cons S rest ih =>
      intro tbl c0 hmem hpw htv htc hcov
      have hS := hmem S (List.mem_cons_self ..)
      have hrest_m : ∀ X ∈ rest, X.length = m ∧ X.Pairwise (· ≤ ·) ∧ ∀ s ∈ X, s ∈ partSlots P :=
        fun X hX => hmem X (List.mem_cons_of_mem S hX)
      obtain ⟨hS_ge_rest, hrest_pw⟩ := List.pairwise_cons.mp hpw
      set G : Fin m → Slot α := fun j => S.getD j.1 (Slot.orig ⊤)
      have hG_in : ∀ j I, G j = Slot.real I → I ∈ P := by
        intro j I hI
        have hj : j.1 < S.length := by rw [hS.1]; exact j.2
        have hget : G j = S[j.1]'hj := by
          dsimp only [G]
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]; rfl
        rw [hget] at hI
        exact real_mem_of_mem_partSlots (hI ▸ hS.2.2 (S[j.1]'hj) (List.getElem_mem hj))
      have htc_now : (AVLMap.keys tbl).card ≤ 3 * M ^ (m - 1) := by
        simp only [List.length_cons] at htc; omega
      have heval_c := evalGeneralStateWithCost_cost_le hd hb_rep hm htv htc_now (m + 1) G hG_in
      set rEval := evalGeneralStateWithCost b hm tbl (m + 1) G
      change rEval.2 ≤ (m + 1 + 1) * (150 * m ^ 2 + 150 * m + 100) * L ^ 3 at heval_c
      obtain ⟨htv', _, hfs, hfo, hins_c⟩ := tbl.insertWithCost_spec S rEval.1 htv
      have htbl_h := htbl_height_le tbl htv htc_now
      have hcard' : (AVLMap.keys (tbl.insertWithCost S rEval.1).1).card + rest.length ≤
          3 * M ^ (m - 1) := by
        have h1 := avl_insert_card_le tbl S rEval.1 htv
        simp only [List.length_cons] at htc; omega
      have hstep_le : rEval.2 + (tbl.insertWithCost S rEval.1).2 + m + 1 ≤ stepCost := by
        have h1 : 2 * m * L + m + 3 ≤ (m + 2) * (10 * m ^ 2 + 10 * m + 10) * L ^ 3 := by
          have ha : 2 * m * L ≤ 2 * m * L ^ 3 :=
            Nat.mul_le_mul_left _ (le_trans hL_le_sq hLsq_le_cb)
          have hb1 : m ≤ m * L ^ 3 := Nat.le_mul_of_pos_right _ (by omega)
          have hc1 : 3 ≤ 10 * L ^ 3 := by omega
          have hd1 : (2 * m + m + 10) * L ^ 3 ≤
              (m + 2) * (10 * m ^ 2 + 10 * m + 10) * L ^ 3 := by
            apply Nat.mul_le_mul_right
            nlinarith only [hm]
          nlinarith only [ha, hb1, hc1, hd1]
        have h2 : (m + 1 + 1) * (150 * m ^ 2 + 150 * m + 100) * L ^ 3 +
            (m + 2) * (10 * m ^ 2 + 10 * m + 10) * L ^ 3 = stepCost := by
          dsimp only [stepCost]; ring
        have hins' : (tbl.insertWithCost S rEval.1).2 ≤ 2 * m * L + 2 := by omega
        omega
      have hcov' : ∀ H : Fin m → Slot α, ValidGeneralState P (by omega) H →
          IsCompressibleSlot P (by omega) H → sortVecToList H ∉ rest →
          ∃ exitL cnt,
            ((tbl.insertWithCost S rEval.1).1.findWithCost (sortVecToList H)).1 =
              some (exitL, cnt) ∧
            (exitL : Multiset (Slot α)) =
              slotsMultiset (slotSimList m H (partTail P (by omega) H)).1 ∧
            cnt = (slotSimList m H (partTail P (by omega) H)).2 := by
        intro H hvH hcH hHnot
        by_cases hHS : sortVecToList H = S
        · -- `H` matches `S`: show `G = H` and `GenTblRep P hm tbl (stateRankSum P H)`.
          have hGH : G = H := by
            funext j
            have hS_eq : S = (List.finRange m).map H :=
              hHS.symm.trans (sortVecToList_eq_of_mono hvH.1)
            dsimp only [G]
            rw [hS_eq, List.getD_eq_getElem?_getD,
              List.getElem?_eq_getElem (by simp), List.getElem_map, List.getElem_finRange]
            rfl
          have htblH : GenTblRep P hm tbl (stateRankSum P H) := by
            refine ⟨htv, htc_now, fun K hvK hcK hltK => ?_⟩
            apply hcov K hvK hcK
            intro hKmem
            rcases List.mem_cons.mp hKmem with hKS | hKrest
            · have h1 := stateRankSum_eq_sortVecToList P K
              have h2 := stateRankSum_eq_sortVecToList P H
              rw [hKS, ← hHS] at h1
              omega
            · have hle := hS_ge_rest (sortVecToList K) hKrest
              rw [← stateRankSum_eq_sortVecToList P K, ← hHS,
                ← stateRankSum_eq_sortVecToList P H] at hle
              omega
          have hfuel : lastNonActPlusOne P H < m + 1 := by
            have := lastNonActPlusOne_le_m P H; omega
          have heval := evalGeneralStateWithCost_spec hd hb_rep hm (m + 1) H hvH htblH hfuel
          rw [hHS, hfs]
          refine ⟨rEval.1.1, rEval.1.2, rfl, ?_, ?_⟩
          · dsimp only [rEval]; rw [hGH]; exact heval.1
          · dsimp only [rEval]; rw [hGH]; exact heval.2
        · rw [hfo (sortVecToList H) hHS]
          exact hcov H hvH hcH (fun hm' => by
            rcases List.mem_cons.mp hm' with h1 | h2
            · exact hHS h1
            · exact hHnot h2)
      obtain ⟨r1, r2, r3, r4⟩ := ih (tbl.insertWithCost S rEval.1).1
        (c0 + rEval.2 + (tbl.insertWithCost S rEval.1).2 + m + 1)
        hrest_m hrest_pw htv' hcard' hcov'
      simp only [List.foldl_cons]
      refine ⟨r1, r2, r3, ?_⟩
      change (rest.foldl step ((tbl.insertWithCost S rEval.1).1,
        c0 + rEval.2 + (tbl.insertWithCost S rEval.1).2 + m + 1)).2 ≤ _
      rw [List.length_cons, Nat.succ_mul]
      omega
  obtain ⟨hfv, hfc, hfcov, hfcost⟩ := hfold enumL AVLMap.nil 0 henum_m henum_pw AVLMap.valid_nil
    (by
      have hnil : (AVLMap.keys (AVLMap.nil : AVLMap (List (Slot α)) (List (Slot α) × ℕ))).card =
          0 := by
        simp [AVLMap.keys_nil]
      omega)
    (fun G hvG hcG hnot => False.elim (hnot (henum_cov G hvG hcG)))
  unfold GeneralPart.buildWithCost
  dsimp only
  refine ⟨⟨hb_rep, hfv, hfc, fun G hvG hcG _ => hfcov G hvG hcG⟩, ?_⟩
  change (GeneralPartBase.buildWithCost P).2 + (enumCompressibleWithCost P b m).2 +
    (enumL.foldl step (AVLMap.nil, 0)).2 + 1 ≤ _
  have hM2_le : (P.card + 1) ^ 2 ≤ M ^ (m - 1) := by
    have h1 : P.card + 1 ≤ M := by omega
    have h2 : (P.card + 1) ^ 2 ≤ M ^ 2 := Nat.pow_le_pow_left h1 2
    have h3 : M ^ 2 ≤ M ^ (m - 1) := Nat.pow_le_pow_right hMpos (by omega)
    exact le_trans h2 h3
  have hb_L : (GeneralPartBase.buildWithCost P).2 ≤ 3600 * M ^ (m - 1) * L ^ 3 := by
    have h1 := Nat.mul_le_mul_left 3600 (Nat.mul_le_mul hM2_le hLsq_le_cb)
    nlinarith only [hb_cost, h1]
  have he_L : (enumCompressibleWithCost P b m).2 ≤
      20 * (m ^ 2 + m + 1) * M ^ (m - 1) * L ^ 3 := by
    have h1 := Nat.mul_le_mul_left (20 * (m ^ 2 + m + 1) * M ^ (m - 1)) hLsq_le_cb
    nlinarith only [henum_cost, h1]
  have hf_L : (enumL.foldl step (AVLMap.nil, 0)).2 ≤ 3 * M ^ (m - 1) * stepCost := by
    have := Nat.mul_le_mul_right stepCost henum_len
    omega
  have htot : 3600 * M ^ (m - 1) * L ^ 3 +
      20 * (m ^ 2 + m + 1) * M ^ (m - 1) * L ^ 3 +
      3 * M ^ (m - 1) * stepCost + 1 ≤
      4500 * (m + 2) * (m ^ 2 + m + 1) * M ^ (m - 1) * L ^ 3 := by
    have h1 : 1 ≤ M ^ (m - 1) * L ^ 3 := Nat.mul_pos hMpow (by omega)
    have hcoef : 3601 + 20 * (m ^ 2 + m + 1) + 3 * (m + 2) * (160 * m ^ 2 + 160 * m + 110) ≤
        4500 * (m + 2) * (m ^ 2 + m + 1) := by
      nlinarith only [hm]
    have hmul := Nat.mul_le_mul_right (M ^ (m - 1) * L ^ 3) hcoef
    have heq1 : 3600 * M ^ (m - 1) * L ^ 3 + 20 * (m ^ 2 + m + 1) * M ^ (m - 1) * L ^ 3 +
        3 * M ^ (m - 1) * stepCost + 1 * (M ^ (m - 1) * L ^ 3) =
        (3601 + 20 * (m ^ 2 + m + 1) + 3 * (m + 2) * (160 * m ^ 2 + 160 * m + 110)) *
          (M ^ (m - 1) * L ^ 3) := by
      dsimp only [stepCost]; ring
    have heq2 : 4500 * (m + 2) * (m ^ 2 + m + 1) * (M ^ (m - 1) * L ^ 3) =
        4500 * (m + 2) * (m ^ 2 + m + 1) * M ^ (m - 1) * L ^ 3 := by ring
    omega
  omega

/-! ### Fast `Slot.orig ⊤` Exit Loop and Entry Evaluator -/

/-- Number of `Slot.orig` coordinates in state `G`. -/
@[expose] def origCount {m : ℕ} (G : Fin m → Slot α) : ℕ :=
  ((List.finRange m).filter (fun j =>
    match G j with | .orig _ => true | .real _ => false)).length

private theorem origCount_le {m : ℕ} (G : Fin m → Slot α) : origCount G ≤ m := by
  unfold origCount
  exact le_trans (List.length_filter_le _ _) (by simp)

private theorem origCount_update_real {m : ℕ} (G : Fin m → Slot α) {jstar : Fin m} {u : WithTop α}
    (horig : G jstar = Slot.orig u) (I : Interval α) :
    origCount (Function.update G jstar (Slot.real I)) + 1 = origCount G := by
  let p1 := fun j : Fin m => match Function.update G jstar (Slot.real I) j with
    | .orig _ => true | .real _ => false
  let p2 := fun j : Fin m => match G j with | .orig _ => true | .real _ => false
  have hp_eq : ∀ j : Fin m, j ≠ jstar → p1 j = p2 j := fun j hj => by
    dsimp only [p1, p2]; rw [Function.update_of_ne hj]
  have hp1_js : p1 jstar = false := by dsimp only [p1]; rw [Function.update_self]
  have hp2_js : p2 jstar = true := by dsimp only [p2]; rw [horig]
  have hgen : ∀ (js : List (Fin m)), js.Nodup →
      (jstar ∈ js → (js.filter p1).length + 1 = (js.filter p2).length) ∧
      (jstar ∉ js → (js.filter p1).length = (js.filter p2).length) := by
    intro js
    induction js with
    | nil => intro _; exact ⟨(fun h => by cases h), (fun _ => rfl)⟩
    | cons a tl ih =>
      intro hnd
      obtain ⟨ha_not, htl_nd⟩ := List.nodup_cons.mp hnd
      obtain ⟨ih_in, ih_out⟩ := ih htl_nd
      by_cases haj : a = jstar
      · subst haj
        simp only [List.filter_cons, hp1_js, hp2_js, Bool.false_eq_true, ↓reduceIte,
          List.length_cons]
        exact ⟨fun _ => by rw [ih_out ha_not], fun h => False.elim (h (List.mem_cons_self ..))⟩
      · have hpeq := hp_eq a haj
        simp only [List.filter_cons, hpeq]
        constructor
        · intro hmem
          have htl : jstar ∈ tl := by
            rcases List.mem_cons.mp hmem with rfl | h
            · exact False.elim (haj rfl)
            · exact h
          split_ifs
          · simp only [List.length_cons]; have := ih_in htl; omega
          · exact ih_in htl
        · intro hnot
          have htl : jstar ∉ tl := fun h => hnot (List.mem_cons_of_mem a h)
          split_ifs
          · simp only [List.length_cons]; rw [ih_out htl]
          · exact ih_out htl
  exact (hgen (List.finRange m) (List.nodup_finRange m)).1 (List.mem_finRange jstar)

private theorem origCount_eq_zero_iff {m : ℕ} (G : Fin m → Slot α) :
    origCount G = 0 ↔ ∀ j : Fin m, ∃ I, G j = Slot.real I := by
  unfold origCount
  rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
  constructor
  · intro h j
    have hj := h j (List.mem_finRange j)
    cases hGj : G j with
    | orig u => rw [hGj] at hj; simp at hj
    | real I => exact ⟨I, rfl⟩
  · intro h j _
    obtain ⟨I, hI⟩ := h j
    rw [hI]; simp

/-- Fast exit loop when `ValidOrig P ⊤` holds (no two intervals in `P` are compatible, so at most
`m` intervals can be accepted across the entire part `P`). -/
@[expose] def stepTopWithCost (t2 : RangeTree2D α α (Interval α))
    (t1 : RangeMinTree α (Interval α)) {m : ℕ} (hm : 1 ≤ m) :
    ℕ → (Fin m → Slot α) → (List (Slot α) × ℕ) × ℕ
  | 0, G => ((sortVecToList G, 0), m * m + 1)
  | fuel + 1, G =>
    let q := nextGreedyStateWithCost t2 t1 hm G
    match q.1 with
    | none => ((sortVecToList G, 0), q.2 + m * m + 1)
    | some (_, Graw) =>
      let r := stepTopWithCost t2 t1 hm fuel Graw
      ((r.1.1, r.1.2 + 1), q.2 + r.2 + 1)

theorem stepTopWithCost_spec {P : Finset (Interval α)} (hd : DistinctEndpoints P)
    (hnc : ∀ X ∈ P, ∀ K ∈ P, ¬ X.finish ≤ K.start) {m : ℕ} (hm : 1 ≤ m) :
    ∀ (fuel : ℕ) (G : Fin m → Slot α),
      (∀ j I, G j = Slot.real I → I ∈ P) →
      origCount G ≤ fuel →
      let t2 := (buildPartNextTreeWithCost P).1
      let t1 := (buildPartStartTreeWithCost P).1
      let res := stepTopWithCost t2 t1 hm fuel G
      (res.1.1 : Multiset (Slot α)) =
        slotsMultiset (slotSimList m G (partTail P hm G)).1 ∧
      res.1.2 = (slotSimList m G (partTail P hm G)).2 ∧
      res.2 ≤ fuel * (30 * m * (Nat.log 2 (P.card + 1) + 5) ^ 2 + 3) + m * m + 1 := by
  intro fuel
  induction fuel with
  | zero =>
    intro G hG_in h0
    have hzero : origCount G = 0 := by omega
    have hall : ∀ j : Fin m, ∃ I, G j = Slot.real I := (origCount_eq_zero_iff G).mp hzero
    have hnone : nextAcceptedInPart P hm G = none := by
      cases hn : nextAcceptedInPart P hm G with
      | none => rfl
      | some K =>
        obtain ⟨hKP, ⟨j, hj⟩, _, _, _, _⟩ := slotSimList_partTail_some hm hn
        obtain ⟨X, hX⟩ := hall j
        rw [hX] at hj
        exact False.elim (hnc X (hG_in j X hX) K hKP hj)
    simp only [stepTopWithCost, Nat.zero_mul, Nat.zero_add]
    rw [slotSimList_partTail_none hm hnone]
    exact ⟨sortVecToList_perm G, rfl, le_rfl⟩
  | succ fuel' ih =>
    intro G hG_in hle
    obtain ⟨hq_eq, hq_c⟩ := prop_next_greedy_state hd hm G hG_in
    unfold stepTopWithCost
    dsimp only
    cases hq1 : (nextGreedyStateWithCost (buildPartNextTreeWithCost P).1
        (buildPartStartTreeWithCost P).1 hm G).1 with
    | none =>
      dsimp only
      have hnone : nextAcceptedInPart P hm G = none :=
        nextGreedyState_eq_none_iff.mp (hq_eq.symm.trans hq1)
      rw [slotSimList_partTail_none hm hnone]
      refine ⟨sortVecToList_perm G, rfl, ?_⟩
      rw [Nat.succ_mul]
      omega
    | some p =>
      rcases p with ⟨Iplus, Graw⟩
      dsimp only
      have hng : nextGreedyState P hm G = some (Iplus, Graw) := hq_eq.symm.trans hq1
      obtain ⟨hnext, hGraw⟩ := nextGreedyState_eq_some_iff.mp hng
      obtain ⟨hIP, hIav, _, _, hmax', hsplit⟩ := slotSimList_partTail_some hm hnext
      cases hlat : latestAvailSlot m G Iplus with
      | none =>
        obtain ⟨j, hj⟩ := hIav
        exact absurd hj (latestAvailSlot_eq_none_iff.mp hlat j)
      | some jstar =>
        have hstep_eq : Graw = Function.update G jstar (Slot.real Iplus) := by
          rw [hGraw, slotStep_of_some hlat]
        have hjs_orig : ∃ u, G jstar = Slot.orig u := by
          have hav := (latestAvailSlot_spec hlat).1
          cases hGj : G jstar with
          | orig u => exact ⟨u, rfl⟩
          | real X =>
            rw [hGj] at hav
            exact False.elim (hnc X (hG_in jstar X hGj) Iplus hIP hav)
        obtain ⟨u, hu⟩ := hjs_orig
        have horig_dec : origCount Graw + 1 = origCount G := by
          rw [hstep_eq]; exact origCount_update_real G hu Iplus
        have hGraw_in : ∀ j I, Graw j = Slot.real I → I ∈ P := by
          intro j I hI
          rw [hstep_eq] at hI
          by_cases hj : j = jstar
          · subst hj; rw [Function.update_self, Slot.real.injEq] at hI; exact hI ▸ hIP
          · rw [Function.update_of_ne hj] at hI; exact hG_in j I hI
        obtain ⟨hr1, hr2, hr3⟩ := ih Graw hGraw_in (by omega)
        have hpt_raw : partTail P hm Graw = (P.filter (fun K => Iplus < K)).sort (· ≤ ·) :=
          partTail_of_some P (hGraw ▸ hmax')
        rw [hpt_raw] at hr1 hr2
        rw [hsplit]; dsimp only
        rw [← hGraw]
        refine ⟨hr1, by rw [hr2]; omega, ?_⟩
        rw [Nat.succ_mul]
        omega

/-- **General `m`-Machine Entry Evaluator (§3.2)**: evaluates any monotone rounded entry state
`u : Fin m → WithTop α` on a built `GeneralPart` in `O_m(log³(|P| + 4))` visits. -/
@[expose] noncomputable def GeneralPart.evalEntryWithCost {m : ℕ} (hm : 3 ≤ m)
    (gp : GeneralPart α m) (u : Fin m → WithTop α) : (List (Slot α) × ℕ) × ℕ :=
  let G0 : Fin m → Slot α := fun j => Slot.orig (u j)
  if (List.finRange m).any (fun j => decide (u j = ⊤)) then
    let r := stepTopWithCost gp.base.t2 gp.base.t1 (by omega) m G0
    (r.1, r.2 + m + 1)
  else
    let r := evalGeneralStateWithCost gp.base hm gp.compTbl (m + 1) G0
    (r.1, r.2 + m + 1)

theorem GeneralPart.evalEntryWithCost_spec {P : Finset (Interval α)} (hd : DistinctEndpoints P)
    {m : ℕ} (hm : 3 ≤ m) {gp : GeneralPart α m} (hgp : gp.Rep P hm)
    {u : Fin m → WithTop α} (hmono : Monotone u)
    (hv : ∀ j, ValidOrig P (u j)) (hmem : ∀ j, Slot.orig (u j) ∈ partSlots P) :
    let G0 : Fin m → Slot α := fun j => Slot.orig (u j)
    let res := gp.evalEntryWithCost hm u
    (res.1.1 : Multiset (Slot α)) = slotsMultiset (slotSimList m G0 (P.sort (· ≤ ·))).1 ∧
    res.1.1.length = m ∧
    res.1.2 = (slotSimList m G0 (P.sort (· ≤ ·))).2 ∧
    res.2 ≤ (m + 2) * (160 * m ^ 2 + 160 * m + 120) *
      (Nat.log 2 (2 * P.card + 4) + 5) ^ 3 := by
  set G0 : Fin m → Slot α := fun j => Slot.orig (u j)
  have hG0_in : ∀ j I, G0 j = Slot.real I → I ∈ P := fun _ _ h => by cases h
  have hpt0 : partTail P (by omega : 1 ≤ m) G0 = P.sort (· ≤ ·) := by
    have hmonoG : Monotone G0 := fun i j hij => hmono hij
    exact partTail_of_none P (stateMaxReal_of_mono (by omega) hmonoG)
  have hlen_of_ms : ∀ (L : List (Slot α)) (H : Fin m → Slot α),
      (L : Multiset (Slot α)) = slotsMultiset H → L.length = m := by
    intro L H hms
    have hcard := congrArg Multiset.card hms
    simp only [Multiset.coe_card, slotsMultiset_eq_map, List.length_map,
      List.length_finRange] at hcard
    exact hcard
  set L := Nat.log 2 (2 * P.card + 4) + 5
  have hL : 5 ≤ L := by omega
  have hLsq : 25 ≤ L ^ 2 := by nlinarith only [hL]
  have hLcb : 125 ≤ L ^ 3 := by nlinarith only [hL, hLsq]
  have hLsq_le_cb : L ^ 2 ≤ L ^ 3 := by nlinarith only [hL, hLsq]
  unfold GeneralPart.evalEntryWithCost
  dsimp only
  split_ifs with htop
  · rw [List.any_eq_true] at htop
    obtain ⟨jtop, _, hjt⟩ := htop
    have hjtop : u jtop = ⊤ := of_decide_eq_true hjt
    have hnc := no_compat_of_validOrig_top (hjtop ▸ hv jtop)
    have ht2 := hgp.1.1
    have ht1 := hgp.1.2.1
    rw [ht2, ht1]
    obtain ⟨hr1, hr2, hr3⟩ :=
      stepTopWithCost_spec hd hnc (by omega : 1 ≤ m) m G0 hG0_in (origCount_le G0)
    rw [hpt0] at hr1 hr2
    refine ⟨hr1, hlen_of_ms _ _ hr1, hr2, ?_⟩
    have hlogP : Nat.log 2 (P.card + 1) + 5 ≤ L := by
      have := Nat.log_mono_right (b := 2) (show P.card + 1 ≤ 2 * P.card + 4 by omega); omega
    have hsqP : (Nat.log 2 (P.card + 1) + 5) ^ 2 ≤ L ^ 2 := Nat.pow_le_pow_left hlogP 2
    have h1 : m * (30 * m * (Nat.log 2 (P.card + 1) + 5) ^ 2 + 3) + m * m + 1 + m + 1 ≤
        (m + 2) * (160 * m ^ 2 + 160 * m + 120) * L ^ 3 := by
      have ha : 30 * m * (Nat.log 2 (P.card + 1) + 5) ^ 2 ≤ 30 * m * L ^ 3 :=
        Nat.mul_le_mul_left _ (le_trans hsqP hLsq_le_cb)
      have hb1 : m * (30 * m * (Nat.log 2 (P.card + 1) + 5) ^ 2 + 3) ≤
          30 * m ^ 2 * L ^ 3 + 3 * m := by
        have := Nat.mul_le_mul_left m (show 30 * m * (Nat.log 2 (P.card + 1) + 5) ^ 2 + 3 ≤
          30 * m * L ^ 3 + 3 by omega)
        have heq : m * (30 * m * L ^ 3 + 3) = 30 * m ^ 2 * L ^ 3 + 3 * m := by ring
        omega
      have hc1 : m * m ≤ m ^ 2 * L ^ 3 := by
        have : m * m = m ^ 2 := by ring
        rw [this]; exact Nat.le_mul_of_pos_right _ (by omega)
      have hd1 : 4 * m + 2 ≤ 120 * L ^ 3 + 160 * m * L ^ 3 := by
        nlinarith only [hm, hLcb]
      have he1 : 31 * m ^ 2 * L ^ 3 + 160 * m * L ^ 3 + 120 * L ^ 3 ≤
          (m + 2) * (160 * m ^ 2 + 160 * m + 120) * L ^ 3 := by
        have : 31 * m ^ 2 + 160 * m + 120 ≤ (m + 2) * (160 * m ^ 2 + 160 * m + 120) := by
          nlinarith only [hm]
        have := Nat.mul_le_mul_right (L ^ 3) this
        nlinarith only [this]
      nlinarith only [hb1, hc1, hd1, he1]
    change (stepTopWithCost (buildPartNextTreeWithCost P).1 (buildPartStartTreeWithCost P).1
      (by omega) m G0).2 + m + 1 ≤ _
    omega
  · have hnt : ∀ j : Fin m, u j ≠ ⊤ := fun j hj => by
      apply htop
      rw [List.any_eq_true]
      exact ⟨j, List.mem_finRange j, decide_eq_true hj⟩
    have hvG0 : ValidGeneralState P (by omega : 1 ≤ m) G0 :=
      validGeneralState_orig (by omega) hmono hnt hv hmem
    have htbl0 : GenTblRep P hm gp.compTbl (stateRankSum P G0) :=
      ⟨hgp.2.1, hgp.2.2.1, fun H hvH hcH hltH => hgp.2.2.2 H hvH hcH (by omega)⟩
    have hfuel : lastNonActPlusOne P G0 < m + 1 := by
      have := lastNonActPlusOne_le_m P G0; omega
    obtain ⟨hr1, hr2⟩ := evalGeneralStateWithCost_spec hd hgp.1 hm (m + 1) G0 hvG0 htbl0 hfuel
    have hcost := evalGeneralStateWithCost_cost_le hd hgp.1 hm hgp.2.1 hgp.2.2.1 (m + 1) G0 hG0_in
    change (evalGeneralStateWithCost gp.base hm gp.compTbl (m + 1) G0).2 ≤
      (m + 1 + 1) * (150 * m ^ 2 + 150 * m + 100) * L ^ 3 at hcost
    rw [hpt0] at hr1 hr2
    refine ⟨hr1, hlen_of_ms _ _ hr1, hr2, ?_⟩
    have h1 : (m + 1 + 1) * (150 * m ^ 2 + 150 * m + 100) * L ^ 3 + m + 1 ≤
        (m + 2) * (160 * m ^ 2 + 160 * m + 120) * L ^ 3 := by
      have hm_le : m + 1 ≤ (m + 2) * 20 * L ^ 3 := by
        have : m + 1 ≤ (m + 2) * 20 := by omega
        exact le_trans this (Nat.le_mul_of_pos_right _ (by omega))
      have hdiff : (m + 2) * (160 * m ^ 2 + 160 * m + 120) * L ^ 3 =
          (m + 1 + 1) * (150 * m ^ 2 + 150 * m + 100) * L ^ 3 +
          (m + 2) * (10 * m ^ 2 + 10 * m + 20) * L ^ 3 := by ring
      have hge : (m + 2) * 20 * L ^ 3 ≤ (m + 2) * (10 * m ^ 2 + 10 * m + 20) * L ^ 3 := by
        apply Nat.mul_le_mul_right
        nlinarith only [hm]
      omega
    change (evalGeneralStateWithCost gp.base hm gp.compTbl (m + 1) G0).2 + m + 1 ≤ _
    omega

end GeneralPartEntry

end Papers.arxiv_2203_14310
