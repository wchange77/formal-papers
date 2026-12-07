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

public import Papers.arxiv_2203_14310.OneMachineSqrtQuery
import Mathlib.Data.Nat.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# One-Machine `O(√n log n)` Dynamic Interval Scheduling: Query, Updates & Amortization

This module completes Appendix A (`thm:sqrtlog`, `main.tex:1251-1346`) on top of `OneMachineSqrt`:
* `sqrtDisQueryWithCost`: part-jumping DIS query computing exact `optIS S` in `O(√n log n)` visits.
* `rebuildEpochWithCost`: balanced `[B, 2B]` epoch reconstruction in `O(n log n)` visits.
* `sqrtDisInsertWithCost`, `sqrtDisDeleteWithCost`: local part updates with exact median splits,
  at-most-two adjacent underflow merges, and `[N/2, 2N]` epoch rebuilds.
* `sqrtDisImpl` and `theorem_sqrtlog`: `Cslib.DataStructure.StateTransitionImpl` and
  `Cslib.DataStructure.Amortized` certificate with per-operation amortized charge
  `O((√|S| + 1) * (log₂(|S| + 2) + 1))`.
-/

public section

namespace Papers.arxiv_2203_14310

open Cslib.DataStructure

section DynamicUpdates

variable {α : Type} [LinearOrder α]

/-! ### Local Split / Merge Maintenance & Dynamic Updates -/

/-- Part-structure invariant without the epoch size bounds `[epochN / 2, 2 * epochN]`. -/
@[expose] def SqrtDisState.CoreRep (S : Finset (Interval α)) (c : SqrtDisState α) : Prop :=
  1 ≤ c.epochN ∧
  c.globalTree.Valid ∧
  c.globalTree.intervalSet = S ∧
  c.seps.Pairwise (· < ·) ∧
  SepMapValid c.seps c.sepMap ∧
  c.parts.size = c.seps.length + 1 ∧
  (∀ (j : Fin (c.seps.length + 1)) (hj : j.1 < c.parts.size),
    (c.parts[j.1]'hj).items = S.filter (fun I => partIndex c.seps I = j) ∧
    (c.parts[j.1]'hj).Valid (c.seps[j.1]?)) ∧
  (∀ i (hi : i < c.parts.size), (c.parts[i]'hi).items.card ≤ 2 * sqrtBlockSize c.epochN) ∧
  (∀ i (hi : i + 1 < c.parts.size),
    sqrtBlockSize c.epochN / 2 ≤ (c.parts[i]'(by omega)).items.card ∨
    sqrtBlockSize c.epochN / 2 ≤ (c.parts[i + 1]'hi).items.card)

private theorem rep_iff_coreRep {S : Finset (Interval α)} {c : SqrtDisState α} :
    SqrtDisState.Rep S c ↔
      ((2 ≤ c.epochN → c.epochN / 2 ≤ S.card) ∧ S.card ≤ 2 * c.epochN) ∧
      SqrtDisState.CoreRep S c := by
  rw [SqrtDisState.rep_iff]
  unfold SqrtDisState.CoreRep
  tauto

/-- Replace element at index `j` of a list with `x`. -/
@[expose] def listSetPart (ps : List (SqrtPart α)) (j : ℕ) (x : SqrtPart α) :
    List (SqrtPart α) :=
  ps.take j ++ x :: ps.drop (j + 1)

/-- Replace element at index `j` of a list with two elements `x₁, x₂`. -/
@[expose] def listSplitPart (ps : List (SqrtPart α)) (j : ℕ) (x₁ x₂ : SqrtPart α) :
    List (SqrtPart α) :=
  ps.take j ++ x₁ :: x₂ :: ps.drop (j + 1)

/-- Replace adjacent elements at indices `j, j + 1` of a list with a single element `x`. -/
@[expose] def listMergeParts (ps : List (SqrtPart α)) (j : ℕ) (x : SqrtPart α) :
    List (SqrtPart α) :=
  ps.take j ++ x :: ps.drop (j + 2)

private theorem listSetPart_length {ps : List (SqrtPart α)} {j : ℕ} (hj : j < ps.length)
    (x : SqrtPart α) : (listSetPart ps j x).length = ps.length := by
  simp only [listSetPart, List.length_append, List.length_cons, List.length_take, List.length_drop]
  omega

private theorem listSplitPart_length {ps : List (SqrtPart α)} {j : ℕ} (hj : j < ps.length)
    (x₁ x₂ : SqrtPart α) : (listSplitPart ps j x₁ x₂).length = ps.length + 1 := by
  simp only [listSplitPart, List.length_append, List.length_cons, List.length_take,
    List.length_drop]
  omega

private theorem listMergeParts_length {ps : List (SqrtPart α)} {j : ℕ} (hj : j + 1 < ps.length)
    (x : SqrtPart α) : (listMergeParts ps j x).length = ps.length - 1 := by
  simp only [listMergeParts, List.length_append, List.length_cons, List.length_take,
    List.length_drop]
  omega

private theorem listSetPart_getElem {ps : List (SqrtPart α)} {j : ℕ} (hj : j < ps.length)
    (x : SqrtPart α) {i : ℕ} (hi : i < (listSetPart ps j x).length) :
    (listSetPart ps j x)[i]'hi =
      if h : i = j then x else ps[i]'(by rw [listSetPart_length hj] at hi; exact hi) := by
  have htlen : (ps.take j).length = j := by rw [List.length_take]; omega
  apply Option.some.inj
  rw [← List.getElem?_eq_getElem hi]
  unfold listSetPart
  by_cases hlt : i < j
  · have hne : i ≠ j := by omega
    rw [List.getElem?_append_left (by omega), List.getElem?_take_of_lt hlt]
    simp [hne, List.getElem?_eq_getElem (by omega : i < ps.length)]
  · rw [List.getElem?_append_right (by omega)]
    by_cases heq : i = j
    · subst heq; simp [htlen]
    · have hsub : i - (ps.take j).length = (i - j - 1) + 1 := by omega
      have hips : i < ps.length := by rw [listSetPart_length hj] at hi; exact hi
      simp only [heq, ↓reduceDIte, hsub, List.getElem?_cons_succ, List.getElem?_drop]
      rw [show j + 1 + (i - j - 1) = i by omega, List.getElem?_eq_getElem hips]

private theorem listSplitPart_getElem {ps : List (SqrtPart α)} {j : ℕ} (hj : j < ps.length)
    (x₁ x₂ : SqrtPart α) {i : ℕ} (hi : i < (listSplitPart ps j x₁ x₂).length) :
    (listSplitPart ps j x₁ x₂)[i]'hi =
      if hlt : i < j then ps[i]'(by omega)
      else if i = j then x₁
      else if i = j + 1 then x₂
      else ps[i - 1]'(by rw [listSplitPart_length hj] at hi; omega) := by
  have htlen : (ps.take j).length = j := by rw [List.length_take]; omega
  apply Option.some.inj
  rw [← List.getElem?_eq_getElem hi]
  unfold listSplitPart
  by_cases hlt : i < j
  · rw [List.getElem?_append_left (by omega), List.getElem?_take_of_lt hlt]
    simp [hlt, List.getElem?_eq_getElem (by omega : i < ps.length)]
  · rw [List.getElem?_append_right (by omega)]
    by_cases heq : i = j
    · subst heq; simp [htlen]
    · by_cases heq1 : i = j + 1
      · subst heq1
        have hsub : j + 1 - (ps.take j).length = 1 := by omega
        rw [hsub]; simp [hlt]
      · have hsub : i - (ps.take j).length = (i - j - 2) + 2 := by omega
        have hips : i - 1 < ps.length := by rw [listSplitPart_length hj] at hi; omega
        simp only [hlt, heq, heq1, ↓reduceDIte, ↓reduceIte, hsub, List.getElem?_cons_succ,
          List.getElem?_drop]
        rw [show j + 1 + (i - j - 2) = i - 1 by omega, List.getElem?_eq_getElem hips]

private theorem listMergeParts_getElem {ps : List (SqrtPart α)} {j : ℕ} (hj : j + 1 < ps.length)
    (x : SqrtPart α) {i : ℕ} (hi : i < (listMergeParts ps j x).length) :
    (listMergeParts ps j x)[i]'hi =
      if hlt : i < j then ps[i]'(by omega)
      else if i = j then x
      else ps[i + 1]'(by rw [listMergeParts_length hj] at hi; omega) := by
  have htlen : (ps.take j).length = j := by rw [List.length_take]; omega
  apply Option.some.inj
  rw [← List.getElem?_eq_getElem hi]
  unfold listMergeParts
  by_cases hlt : i < j
  · rw [List.getElem?_append_left (by omega), List.getElem?_take_of_lt hlt]
    simp [hlt, List.getElem?_eq_getElem (by omega : i < ps.length)]
  · rw [List.getElem?_append_right (by omega)]
    by_cases heq : i = j
    · subst heq; simp [htlen]
    · have hsub : i - (ps.take j).length = (i - j - 1) + 1 := by omega
      have hips : i + 1 < ps.length := by rw [listMergeParts_length hj] at hi; omega
      simp only [hlt, heq, ↓reduceDIte, ↓reduceIte, hsub, List.getElem?_cons_succ,
        List.getElem?_drop]
      rw [show j + 2 + (i - j - 1) = i + 1 by omega, List.getElem?_eq_getElem hips]

private theorem insertSep_getElem? {seps : List (StartOrd α)} {j : ℕ} (hj : j ≤ seps.length)
    (sNew : StartOrd α) (i : ℕ) :
    (insertSep seps j sNew)[i]? =
      if i < j then seps[i]?
      else if i = j then some sNew
      else seps[i - 1]? := by
  have htlen : (seps.take j).length = j := by rw [List.length_take]; omega
  rw [insertSep_eq]
  by_cases hlt : i < j
  · simp only [hlt, ↓reduceIte]
    rw [List.getElem?_append_left (by omega), List.getElem?_take_of_lt hlt]
  · rw [List.getElem?_append_right (by omega)]
    by_cases heq : i = j
    · subst heq; simp [htlen]
    · have hsub : i - (seps.take j).length = (i - j - 1) + 1 := by omega
      simp only [hlt, heq, ↓reduceIte, hsub, List.getElem?_cons_succ, List.getElem?_drop]
      congr 1; omega

private theorem eraseSep_getElem? {seps : List (StartOrd α)} {j : ℕ} (hj : j < seps.length)
    (i : ℕ) :
    (eraseSep seps j)[i]? =
      if i < j then seps[i]? else seps[i + 1]? := by
  have htlen : (seps.take j).length = j := by rw [List.length_take]; omega
  rw [eraseSep_eq]
  by_cases hlt : i < j
  · simp only [hlt, ↓reduceIte]
    rw [List.getElem?_append_left (by omega), List.getElem?_take_of_lt hlt]
  · simp only [hlt, ↓reduceIte]
    rw [List.getElem?_append_right (by omega), List.getElem?_drop]
    congr 1; omega

/-- Helper: upper bound on `sqrtBlockSize c.epochN` in terms of `Nat.sqrt S.card + 1`. -/
private theorem sqrtBlockSize_le_of_rep {S : Finset (Interval α)} {c : SqrtDisState α}
    (hr : SqrtDisState.Rep S c) :
    sqrtBlockSize c.epochN ≤ 2 * (Nat.sqrt S.card + 1) := by
  obtain ⟨hE1, hElo, _, _, _, _, _, _, _, _, _⟩ := hr
  rw [sqrtBlockSize_eq]
  apply max_le (by omega)
  by_cases hE2 : 2 ≤ c.epochN
  · have hlo := hElo hE2
    have h1 : c.epochN ≤ 2 * S.card + 1 := by omega
    have h2 : S.card < (Nat.sqrt S.card + 1) * (Nat.sqrt S.card + 1) := Nat.lt_succ_sqrt S.card
    have h3 : c.epochN < (2 * (Nat.sqrt S.card + 1)) * (2 * (Nat.sqrt S.card + 1)) := by
      nlinarith only [h1, h2]
    exact Nat.le_of_lt_succ (Nat.sqrt_lt'.mpr (by nlinarith only [h3]))
  · have : c.epochN = 1 := by omega
    rw [this]
    have h1 : Nat.sqrt 1 = 1 := rfl
    rw [h1]; omega

/-- Local insertion of `I` into `c` (updating `globalTree` and part `j`, splitting at median if
part `j` reaches `2B + 1`). Does not yet trigger an epoch rebuild. -/
@[expose] def sqrtDisInsertLocalWithCost (c : SqrtDisState α) (I : Interval α) :
    SqrtDisState α × ℕ :=
  let rk := StaticMap.rankWithCost ⟨I⟩ c.sepMap
  let j := rk.1
  if hj : j < c.parts.size then
    let oldP := c.parts[j]'hj
    if I ∈ oldP.items then
      (c, rk.2 + 1)
    else
      let gt' := c.globalTree.insert I
      let gtCost := MinAVL.insertVisits ⟨I⟩ c.globalTree
      let P' := insert I oldP.items
      let B := sqrtBlockSize c.epochN
      if P'.card ≤ 2 * B then
        let pRes := SqrtPart.buildWithCost (c.seps[j]?) P'
        let parts' := (listSetPart c.parts.toList j pRes.1).toArray
        (⟨c.epochN, gt', c.seps, c.sepMap, parts'⟩, rk.2 + gtCost + pRes.2)
      else
        let sorted := (P'.image StartOrd.mk).sort (· ≤ ·)
        if hB : B < sorted.length then
          let sNew := sorted[B]'hB
          let PL := P'.filter (fun K => StartOrd.mk K < sNew)
          let PR := P'.filter (fun K => sNew ≤ StartOrd.mk K)
          let seps' := insertSep c.seps j sNew
          let sepRes := buildSepMapWithCost seps'
          let pLRes := SqrtPart.buildWithCost (some sNew) PL
          let pRRes := SqrtPart.buildWithCost (c.seps[j]?) PR
          let parts' := (listSplitPart c.parts.toList j pLRes.1 pRRes.1).toArray
          (⟨c.epochN, gt', seps', sepRes.1, parts'⟩,
            rk.2 + gtCost + sepRes.2 + pLRes.2 + pRRes.2)
        else
          (c, rk.2 + gtCost)
  else
    (c, rk.2)

/-- Specification of `sqrtDisInsertLocalWithCost`: preserves `CoreRep` on `insert I S` with the
same `epochN`, in `O((√|S| + 1) * (log₂(|S| + 2) + 1))` tree visits. -/
theorem sqrtDisInsertLocalWithCost_spec {S : Finset (Interval α)} {c : SqrtDisState α}
    (hr : SqrtDisState.Rep S c) (I : Interval α) :
    let res := sqrtDisInsertLocalWithCost c I
    SqrtDisState.CoreRep (insert I S) res.1 ∧
    res.1.epochN = c.epochN ∧
    res.2 ≤ 220 * (Nat.sqrt S.card + 1) * (Nat.log 2 (S.card + 2) + 1) := by
  have hB_le := sqrtBlockSize_le_of_rep hr
  have hseps_log := rep_log_seps_le hr
  have hparts_le := hr.parts_size_le
  obtain ⟨hE1, hElo, hEhi, hgtv, hgtset, hsort, hsepm, hsz, hparts, hmax, hadj⟩ := hr
  let B := sqrtBlockSize c.epochN
  have hB2 : 2 ≤ B := le_max_left 2 _
  obtain ⟨hrk_eq, hrk_cost⟩ := sepMap_rankWithCost_spec hsort hsepm ⟨I⟩
  let jFin : Fin (c.seps.length + 1) := partIndex c.seps I
  have hj_eq : (StaticMap.rankWithCost ⟨I⟩ c.sepMap).1 = jFin.1 := hrk_eq
  have hj_lt : (StaticMap.rankWithCost ⟨I⟩ c.sepMap).1 < c.parts.size := by
    rw [hj_eq, hsz]; exact jFin.2
  have hpart_j := hparts jFin (by rw [← hj_eq]; exact hj_lt)
  have hI_mem_iff : I ∈ (c.parts[(StaticMap.rankWithCost ⟨I⟩ c.sepMap).1]'hj_lt).items ↔ I ∈ S := by
    have hitems : (c.parts[(StaticMap.rankWithCost ⟨I⟩ c.sepMap).1]'hj_lt).items =
        S.filter (fun K => partIndex c.seps K = jFin) := by
      simpa [hj_eq] using hpart_j.1
    rw [hitems, Finset.mem_filter]
    exact ⟨fun h => h.1, fun h => ⟨h, rfl⟩⟩
  dsimp only
  unfold sqrtDisInsertLocalWithCost
  dsimp only
  simp only [hj_lt, ↓reduceDIte]
  split_ifs with hImem hsmall hBlen
  · have hIS : I ∈ S := hI_mem_iff.mp hImem
    rw [Finset.insert_eq_of_mem hIS]
    have h1 : 1 ≤ Nat.sqrt S.card + 1 := by omega
    have h2 : 1 ≤ Nat.log 2 (S.card + 2) + 1 := by omega
    exact ⟨⟨hE1, hgtv, hgtset, hsort, hsepm, hsz, hparts, hmax, hadj⟩, rfl,
      by nlinarith only [hrk_cost, hseps_log, h1, h2]⟩
  · -- Non-split local rebuild of part `j`
    have hgtv' := IntervalMinTree.valid_insert hgtv I
    have hgtset' : (c.globalTree.insert I).intervalSet = insert I S := by
      rw [IntervalMinTree.intervalSet_insert, hgtset]
    have hgtcost : MinAVL.insertVisits ⟨I⟩ c.globalTree ≤ 2 * Nat.log 2 (S.card + 2) + 1 := by
      have h := MinAVL.insertVisits_le hgtv ⟨I⟩
      rw [IntervalMinTree.card_elements_eq, hgtset] at h
      have hlog : Nat.log 2 (S.card + 1) ≤ Nat.log 2 (S.card + 2) := Nat.log_mono_right (by omega)
      omega
    let P' := insert I (c.parts[(StaticMap.rankWithCost ⟨I⟩ c.sepMap).1]'hj_lt).items
    obtain ⟨hp_it, hp_v, hp_c⟩ := SqrtPart.buildWithCost_spec
      (c.seps[(StaticMap.rankWithCost ⟨I⟩ c.sepMap).1]?) P'
    have hP'_eq : P' = (insert I S).filter (fun K => partIndex c.seps K = jFin) := by
      ext K
      have hitems : (c.parts[(StaticMap.rankWithCost ⟨I⟩ c.sepMap).1]'hj_lt).items =
          S.filter (fun K => partIndex c.seps K = jFin) := by
        simpa [hj_eq] using hpart_j.1
      simp only [P', hitems, Finset.mem_insert, Finset.mem_filter]
      constructor
      · rintro (rfl | ⟨hKS, hKp⟩)
        · exact ⟨Or.inl rfl, rfl⟩
        · exact ⟨Or.inr hKS, hKp⟩
      · rintro ⟨rfl | hKS, hKp⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨hKS, hKp⟩
    have hlen' : (listSetPart c.parts.toList (StaticMap.rankWithCost ⟨I⟩ c.sepMap).1
        (SqrtPart.buildWithCost (c.seps[(StaticMap.rankWithCost ⟨I⟩ c.sepMap).1]?) P').1).length =
        c.parts.size := by
      rw [listSetPart_length (by simpa using hj_lt), Array.length_toList]
    have hsz' : (listSetPart c.parts.toList (StaticMap.rankWithCost ⟨I⟩ c.sepMap).1
        (SqrtPart.buildWithCost
          (c.seps[(StaticMap.rankWithCost ⟨I⟩ c.sepMap).1]?) P').1).toArray.size =
        c.parts.size := List.size_toArray.trans hlen'
    have hget' : ∀ i (hi : i < c.parts.size),
        ((listSetPart c.parts.toList (StaticMap.rankWithCost ⟨I⟩ c.sepMap).1
          (SqrtPart.buildWithCost
            (c.seps[(StaticMap.rankWithCost ⟨I⟩ c.sepMap).1]?) P').1).toArray[i]'(hsz' ▸ hi)) =
          if i = jFin.1 then
            (SqrtPart.buildWithCost (c.seps[(StaticMap.rankWithCost ⟨I⟩ c.sepMap).1]?) P').1
          else c.parts[i]'hi := by
      intro i hi
      simp only [List.getElem_toArray]
      rw [listSetPart_getElem (by simpa using hj_lt)]
      simp [hj_eq]
    refine ⟨⟨hE1, hgtv', hgtset', hsort, hsepm, hsz'.trans hsz, ?_, ?_, ?_⟩, rfl, ?_⟩
    · intro k hk
      have hk' : k.1 < c.parts.size := lt_of_lt_of_eq hk hsz'
      rw [hget' k.1 hk']
      split_ifs with heq
      · have hk_eq : k = jFin := Fin.ext heq
        subst hk_eq
        refine ⟨hp_it.trans hP'_eq, ?_⟩
        simpa [hj_eq] using hp_v
      · have hne : k ≠ jFin := fun h => heq (congrArg Fin.val h)
        have hpk := hparts k hk'
        refine ⟨?_, hpk.2⟩
        rw [hpk.1]
        ext K; simp only [Finset.mem_filter, Finset.mem_insert]
        constructor
        · rintro ⟨hKS, hKp⟩; exact ⟨Or.inr hKS, hKp⟩
        · rintro ⟨rfl | hKS, hKp⟩
          · exact absurd hKp.symm hne
          · exact ⟨hKS, hKp⟩
    · intro i hi
      have hi' : i < c.parts.size := hsz' ▸ hi
      rw [hget' i hi']
      split_ifs with heq
      · rw [hp_it]; exact hsmall
      · exact hmax i hi'
    · intro i hi
      have hi' : i + 1 < c.parts.size := hsz' ▸ hi
      rw [hget' i (by omega), hget' (i + 1) hi']
      have hcard_ge : (c.parts[jFin.1]'(by omega)).items.card ≤ P'.card := by
        apply Finset.card_le_card
        simpa only [P', hj_eq] using Finset.subset_insert I _
      rcases hadj i hi' with hl | hr_adj
      · left; split_ifs with heq
        · rw [hp_it]; subst heq; exact le_trans hl hcard_ge
        · exact hl
      · right; split_ifs with heq
        · rw [hp_it]
          have hcard_ge' : (c.parts[i + 1]'hi').items.card ≤ P'.card := by
            simpa only [heq] using hcard_ge
          exact le_trans hr_adj hcard_ge'
        · exact hr_adj
    · have hP'_card : P'.card ≤ S.card + 1 := by
        have hle := Finset.card_filter_le (insert I S) (fun K => partIndex c.seps K = jFin)
        rw [← hP'_eq] at hle
        exact hle.trans (Finset.card_insert_le I S)
      have hlog_P : Nat.log 2 (2 * P'.card + 1) ≤ Nat.log 2 (S.card + 2) + 1 :=
        le_trans (Nat.log_mono_right (by omega)) (log2_two_mul_le S.card)
      have hP'_B : P'.card ≤ 4 * (Nat.sqrt S.card + 1) := by
        have hsm : P'.card ≤ 2 * sqrtBlockSize c.epochN := hsmall
        omega
      have hmul : P'.card * (8 * Nat.log 2 (2 * P'.card + 1) + 5) ≤
          4 * (Nat.sqrt S.card + 1) * (8 * (Nat.log 2 (S.card + 2) + 1) + 5) :=
        Nat.mul_le_mul hP'_B (by omega)
      nlinarith only [hrk_cost, hseps_log, hgtcost, hp_c, hmul]
  · -- Median split of part `j` (size `= 2B + 1` → `B` and `B + 1`)
    have hgtv' := IntervalMinTree.valid_insert hgtv I
    have hgtset' : (c.globalTree.insert I).intervalSet = insert I S := by
      rw [IntervalMinTree.intervalSet_insert, hgtset]
    have hgtcost : MinAVL.insertVisits ⟨I⟩ c.globalTree ≤ 2 * Nat.log 2 (S.card + 2) + 1 := by
      have h := MinAVL.insertVisits_le hgtv ⟨I⟩
      rw [IntervalMinTree.card_elements_eq, hgtset] at h
      have hlog : Nat.log 2 (S.card + 1) ≤ Nat.log 2 (S.card + 2) := Nat.log_mono_right (by omega)
      omega
    let P' := insert I (c.parts[(StaticMap.rankWithCost ⟨I⟩ c.sepMap).1]'hj_lt).items
    have hP'_eq : P' = (insert I S).filter (fun K => partIndex c.seps K = jFin) := by
      ext K
      have hitems : (c.parts[(StaticMap.rankWithCost ⟨I⟩ c.sepMap).1]'hj_lt).items =
          S.filter (fun K => partIndex c.seps K = jFin) := by
        simpa [hj_eq] using hpart_j.1
      simp only [P', hitems, Finset.mem_insert, Finset.mem_filter]
      constructor
      · rintro (rfl | ⟨hKS, hKp⟩)
        · exact ⟨Or.inl rfl, rfl⟩
        · exact ⟨Or.inr hKS, hKp⟩
      · rintro ⟨rfl | hKS, hKp⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨hKS, hKp⟩
    have hP'_card_eq : P'.card = 2 * B + 1 := by
      have h1 : P'.card ≤
          (c.parts[(StaticMap.rankWithCost ⟨I⟩ c.sepMap).1]'hj_lt).items.card + 1 :=
        Finset.card_insert_le _ _
      have h2 := hmax (StaticMap.rankWithCost ⟨I⟩ c.sepMap).1 hj_lt
      have hnot : ¬ P'.card ≤ 2 * B := hsmall
      omega
    let sorted := (P'.image StartOrd.mk).sort (· ≤ ·)
    obtain ⟨hsort_len, hsort_pw, hsort_mem⟩ := sortedStartOrd_spec P'
    have hsort_len' : sorted.length = P'.card := hsort_len
    let sNew := sorted[B]'hBlen
    let PL := P'.filter (fun K => StartOrd.mk K < sNew)
    let PR := P'.filter (fun K => sNew ≤ StartOrd.mk K)
    -- `sNew` strictly separates `seps[j-1]` and `seps[j]`
    have hlo_sep : ∀ (h : 0 < jFin.1), c.seps[jFin.1 - 1]'(by omega) < sNew := by
      intro hj0
      have h0_lt : 0 < sorted.length := by omega
      have h0_mem : (sorted[0]'h0_lt).val ∈ P' := (hsort_mem _).mp (List.getElem_mem h0_lt)
      have h0_rank : sepRank c.seps (sorted[0]'h0_lt) = jFin.1 := by
        have := (Finset.mem_filter.mp (hP'_eq ▸ h0_mem)).2
        exact congrArg Fin.val this
      have hge0 : c.seps[jFin.1 - 1]'(by omega) ≤ sorted[0]'h0_lt :=
        sep_le_of_lt_sepRank hsort (by omega) (by omega)
      have h0_lt_B : sorted[0]'h0_lt < sNew :=
        List.pairwise_iff_getElem.mp hsort_pw 0 B h0_lt hBlen (by omega)
      exact lt_of_le_of_lt hge0 h0_lt_B
    have hhi_sep : ∀ (h : jFin.1 < c.seps.length), sNew < c.seps[jFin.1]'h := by
      intro hjlt
      have hB_mem : sNew.val ∈ P' := (hsort_mem _).mp (List.getElem_mem hBlen)
      have hB_rank : sepRank c.seps sNew = jFin.1 := by
        have := (Finset.mem_filter.mp (hP'_eq ▸ hB_mem)).2
        exact congrArg Fin.val this
      have := lt_sep_of_sepRank_lt hsort (x := sNew) (by omega)
      simpa [hB_rank] using this
    let seps' := insertSep c.seps (StaticMap.rankWithCost ⟨I⟩ c.sepMap).1 sNew
    have hseps'_eq : seps' = insertSep c.seps jFin.1 sNew := by simp [seps', hj_eq]
    have hseps'_pw : seps'.Pairwise (· < ·) := by
      rw [hseps'_eq]; exact insertSep_pairwise hsort (by omega) hlo_sep hhi_sep
    have hseps'_len : seps'.length = c.seps.length + 1 := by
      rw [hseps'_eq]; exact insertSep_length (by omega) sNew
    obtain ⟨hsepm', hsep_cost⟩ := buildSepMapWithCost_spec hseps'_pw
    obtain ⟨hpL_it, hpL_v, hpL_c⟩ := SqrtPart.buildWithCost_spec (some sNew) PL
    obtain ⟨hpR_it, hpR_v, hpR_c⟩ := SqrtPart.buildWithCost_spec
      (c.seps[(StaticMap.rankWithCost ⟨I⟩ c.sepMap).1]?) PR
    -- Cardinalities of `PL` (= `B`) and `PR` (= `B + 1`)
    have hPL_eq : PL = (sorted.take B).toFinset.image StartOrd.val := by
      ext K
      simp only [PL, Finset.mem_filter, Finset.mem_image, List.mem_toFinset]
      constructor
      · rintro ⟨hKP, hKlt⟩
        obtain ⟨idx, hidx, hidx_eq⟩ := List.mem_iff_getElem.mp ((hsort_mem ⟨K⟩).mpr hKP)
        have hidx_lt : idx < B := by
          by_contra hge
          have hge' : B ≤ idx := Nat.le_of_not_lt hge
          rcases eq_or_lt_of_le hge' with rfl | hgt
          · rw [← hidx_eq] at hKlt; exact lt_irrefl _ hKlt
          · rw [← hidx_eq] at hKlt
            exact lt_asymm hKlt (List.pairwise_iff_getElem.mp hsort_pw B idx hBlen hidx hgt)
        refine ⟨⟨K⟩, ?_, rfl⟩
        rw [List.mem_iff_getElem]
        exact ⟨idx, by rw [List.length_take]; omega, by rw [List.getElem_take]; exact hidx_eq⟩
      · rintro ⟨x, hx, rfl⟩
        obtain ⟨idx, hidx, hidx_eq⟩ := List.mem_iff_getElem.mp hx
        rw [List.length_take] at hidx
        have hidx_lt : idx < B := by omega
        have hx_eq : x = sorted[idx]'(by omega) := by rw [← hidx_eq, List.getElem_take]
        refine ⟨(hsort_mem x).mp (hx_eq ▸ List.getElem_mem (by omega)), ?_⟩
        rw [hx_eq]
        exact List.pairwise_iff_getElem.mp hsort_pw idx B (by omega) hBlen hidx_lt
    have hPL_card : PL.card = B := by
      rw [hPL_eq, Finset.card_image_of_injective _ (fun a b h => StartOrd.ext h)]
      have hnd : (sorted.take B).Nodup := (Finset.sort_nodup _ (· ≤ ·)).take
      rw [List.toFinset_card_of_nodup hnd, List.length_take]; omega
    have hPR_card : PR.card = B + 1 := by
      have hdisj : Disjoint PL PR := by
        rw [Finset.disjoint_left]
        intro K h1 h2
        rw [Finset.mem_filter] at h1 h2
        exact not_lt_of_ge h2.2 h1.2
      have hunion : PL ∪ PR = P' := by
        ext K; simp only [PL, PR, Finset.mem_union, Finset.mem_filter]
        exact ⟨fun h => h.elim And.left And.left,
          fun h => (lt_or_ge (StartOrd.mk K) sNew).elim (fun h1 => Or.inl ⟨h, h1⟩)
            (fun h2 => Or.inr ⟨h, h2⟩)⟩
      have hsum := Finset.card_union_of_disjoint hdisj
      rw [hunion, hPL_card, hP'_card_eq] at hsum; omega
    have hlen' : (listSplitPart c.parts.toList (StaticMap.rankWithCost ⟨I⟩ c.sepMap).1
        (SqrtPart.buildWithCost (some sNew) PL).1
        (SqrtPart.buildWithCost (c.seps[(StaticMap.rankWithCost ⟨I⟩ c.sepMap).1]?) PR).1).length =
        c.parts.size + 1 := by
      rw [listSplitPart_length (by simpa using hj_lt), Array.length_toList]
    have hsz' : (listSplitPart c.parts.toList (StaticMap.rankWithCost ⟨I⟩ c.sepMap).1
        (SqrtPart.buildWithCost (some sNew) PL).1
        (SqrtPart.buildWithCost
          (c.seps[(StaticMap.rankWithCost ⟨I⟩ c.sepMap).1]?) PR).1).toArray.size =
        c.parts.size + 1 := List.size_toArray.trans hlen'
    have hget' : ∀ i (hi : i < c.parts.size + 1),
        ((listSplitPart c.parts.toList (StaticMap.rankWithCost ⟨I⟩ c.sepMap).1
          (SqrtPart.buildWithCost (some sNew) PL).1
          (SqrtPart.buildWithCost
            (c.seps[(StaticMap.rankWithCost ⟨I⟩ c.sepMap).1]?) PR).1).toArray[i]'(hsz' ▸ hi)) =
          if h1 : i < jFin.1 then c.parts[i]'(by omega)
          else if i = jFin.1 then (SqrtPart.buildWithCost (some sNew) PL).1
          else if i = jFin.1 + 1 then
            (SqrtPart.buildWithCost (c.seps[(StaticMap.rankWithCost ⟨I⟩ c.sepMap).1]?) PR).1
          else c.parts[i - 1]'(by omega) := by
      intro i hi
      simp only [List.getElem_toArray]
      rw [listSplitPart_getElem (by simpa using hj_lt)]
      simp [hj_eq]
    have hparts_sz_eq : c.parts.size + 1 = seps'.length + 1 := by omega
    refine ⟨⟨hE1, hgtv', hgtset', hseps'_pw, hsepm', hsz'.trans hparts_sz_eq,
      ?_, ?_, ?_⟩, rfl, ?_⟩
    · intro k hk
      have hk' : k.1 < c.parts.size + 1 := hsz' ▸ hk
      rw [hget' k.1 hk']
      have hsep_k : seps'[k.1]? =
          if k.1 < jFin.1 then c.seps[k.1]?
          else if k.1 = jFin.1 then some sNew
          else c.seps[k.1 - 1]? := by
        rw [hseps'_eq]; exact insertSep_getElem? (by omega) sNew k.1
      rw [hsep_k]
      split_ifs with hlt heq heq1
      · have hpk := hparts ⟨k.1, by omega⟩ (by omega)
        refine ⟨?_, hpk.2⟩
        rw [hpk.1]
        ext K
        simp only [Finset.mem_filter, Finset.mem_insert]
        constructor
        · rintro ⟨hKS, hKp⟩
          refine ⟨Or.inr hKS, Fin.ext ?_⟩
          change sepRank seps' ⟨K⟩ = k.1
          rw [hseps'_eq, sepRank_insertSep hsort (by omega) hlo_sep hhi_sep]
          have hsr : sepRank c.seps ⟨K⟩ = k.1 := congrArg Fin.val hKp
          simp [hsr, hlt]
        · rintro ⟨hKmem, hKp⟩
          have hsr' : sepRank seps' ⟨K⟩ = k.1 := congrArg Fin.val hKp
          rw [hseps'_eq, sepRank_insertSep hsort (by omega) hlo_sep hhi_sep] at hsr'
          have hsr : sepRank c.seps ⟨K⟩ = k.1 := by
            split_ifs at hsr' <;> omega
          have hKS : K ∈ S := by
            rcases hKmem with rfl | hKS
            · have : sepRank c.seps ⟨K⟩ = jFin.1 := rfl
              omega
            · exact hKS
          exact ⟨hKS, Fin.ext hsr⟩
      · refine ⟨?_, hpL_v⟩
        rw [hpL_it]
        ext K
        simp only [PL, hP'_eq, Finset.mem_filter]
        constructor
        · rintro ⟨⟨hKm, hKp⟩, hKlt⟩
          refine ⟨hKm, Fin.ext ?_⟩
          change sepRank seps' ⟨K⟩ = k.1
          rw [hseps'_eq, sepRank_insertSep hsort (by omega) hlo_sep hhi_sep]
          have hsr : sepRank c.seps ⟨K⟩ = jFin.1 := congrArg Fin.val hKp
          have hnotle : ¬ sNew ≤ ⟨K⟩ := not_le_of_gt hKlt
          simp [hsr, hnotle, heq]
        · rintro ⟨hKm, hKp⟩
          have hsr' : sepRank seps' ⟨K⟩ = jFin.1 := heq ▸ congrArg Fin.val hKp
          rw [hseps'_eq, sepRank_insertSep hsort (by omega) hlo_sep hhi_sep] at hsr'
          have hsr : sepRank c.seps ⟨K⟩ = jFin.1 ∧ ¬ sNew ≤ ⟨K⟩ := by
            split_ifs at hsr' with h1 h2 h3
            · omega
            · omega
            · exact ⟨h2, h3⟩
            · omega
          exact ⟨⟨hKm, Fin.ext hsr.1⟩, lt_of_not_ge hsr.2⟩
      · refine ⟨?_, ?_⟩
        · rw [hpR_it]
          ext K
          simp only [PR, hP'_eq, Finset.mem_filter]
          constructor
          · rintro ⟨⟨hKm, hKp⟩, hKle⟩
            refine ⟨hKm, Fin.ext ?_⟩
            change sepRank seps' ⟨K⟩ = k.1
            rw [hseps'_eq, sepRank_insertSep hsort (by omega) hlo_sep hhi_sep]
            have hsr : sepRank c.seps ⟨K⟩ = jFin.1 := congrArg Fin.val hKp
            simp [hsr, hKle, heq1]
          · rintro ⟨hKm, hKp⟩
            have hsr' : sepRank seps' ⟨K⟩ = jFin.1 + 1 := heq1 ▸ congrArg Fin.val hKp
            rw [hseps'_eq, sepRank_insertSep hsort (by omega) hlo_sep hhi_sep] at hsr'
            have hsr : sepRank c.seps ⟨K⟩ = jFin.1 ∧ sNew ≤ ⟨K⟩ := by
              split_ifs at hsr' with h1 h2 h3
              · omega
              · exact ⟨h2, h3⟩
              · omega
              · omega
            exact ⟨⟨hKm, Fin.ext hsr.1⟩, hsr.2⟩
        · have hsub : k.1 - 1 = jFin.1 := by omega
          simpa [hj_eq, hsub] using hpR_v
      · have hpk := hparts ⟨k.1 - 1, by omega⟩ (by omega)
        refine ⟨?_, hpk.2⟩
        rw [hpk.1]
        ext K
        simp only [Finset.mem_filter, Finset.mem_insert]
        constructor
        · rintro ⟨hKS, hKp⟩
          refine ⟨Or.inr hKS, Fin.ext ?_⟩
          change sepRank seps' ⟨K⟩ = k.1
          rw [hseps'_eq, sepRank_insertSep hsort (by omega) hlo_sep hhi_sep]
          have hsr : sepRank c.seps ⟨K⟩ = k.1 - 1 := congrArg Fin.val hKp
          have hgt : jFin.1 < sepRank c.seps ⟨K⟩ := by omega
          have h1 : ¬ sepRank c.seps ⟨K⟩ < jFin.1 := by omega
          have h2 : ¬ sepRank c.seps ⟨K⟩ = jFin.1 := by omega
          simp only [h1, h2, ↓reduceIte]; omega
        · rintro ⟨hKmem, hKp⟩
          have hsr' : sepRank seps' ⟨K⟩ = k.1 := congrArg Fin.val hKp
          rw [hseps'_eq, sepRank_insertSep hsort (by omega) hlo_sep hhi_sep] at hsr'
          have hsr : sepRank c.seps ⟨K⟩ = k.1 - 1 := by
            split_ifs at hsr' <;> omega
          have hKS : K ∈ S := by
            rcases hKmem with rfl | hKS
            · have : sepRank c.seps ⟨K⟩ = jFin.1 := rfl
              omega
            · exact hKS
          exact ⟨hKS, Fin.ext hsr⟩
    · intro i hi
      have hi' : i < c.parts.size + 1 := hsz' ▸ hi
      rw [hget' i hi']
      split_ifs
      · exact hmax i (by omega)
      · rw [hpL_it, hPL_card]; dsimp only [B]; omega
      · rw [hpR_it, hPR_card]; dsimp only [B]; omega
      · exact hmax (i - 1) (by omega)
    · intro i hi
      have hi' : i + 1 < c.parts.size + 1 := hsz' ▸ hi
      rw [hget' i (by omega), hget' (i + 1) hi']
      by_cases h1 : i + 1 < jFin.1
      · have h2 : i < jFin.1 := by omega
        simp only [h1, h2, ↓reduceDIte]; exact hadj i (by omega)
      · by_cases h2 : i + 1 = jFin.1
        · right; simp only [h2, lt_irrefl, ↓reduceDIte, ↓reduceIte, hpL_it, hPL_card]
          dsimp only [B]; omega
        · by_cases h3 : i = jFin.1
          · left; simp only [h3, lt_irrefl, ↓reduceDIte, ↓reduceIte, hpL_it, hPL_card]
            dsimp only [B]; omega
          · by_cases h4 : i = jFin.1 + 1
            · left
              subst h4
              have hlt0 : ¬ (jFin.1 + 1 < jFin.1) := by omega
              have hne0 : ¬ (jFin.1 + 1 = jFin.1) := by omega
              simp only [hlt0, hne0, ↓reduceDIte, ↓reduceIte, hpR_it, hPR_card]
              dsimp only [B]; omega
            · have hlt1 : ¬ i < jFin.1 := by omega
              have hne1 : ¬ i = jFin.1 := by omega
              have hne2 : ¬ i = jFin.1 + 1 := by omega
              have hlt2 : ¬ i + 1 < jFin.1 := by omega
              have hne3 : ¬ i + 1 = jFin.1 := by omega
              have hne4 : ¬ i + 1 = jFin.1 + 1 := by omega
              simp only [hlt1, hne1, hne2, hlt2, hne3, hne4, ↓reduceDIte, ↓reduceIte]
              have hsub : i + 1 - 1 = (i - 1) + 1 := by omega
              simpa [hsub] using hadj (i - 1) (by omega)
    · have hseps'_le : seps'.length ≤ 50 * (Nat.sqrt S.card + 1) := by omega
      have hPL_le : PL.card ≤ 2 * (Nat.sqrt S.card + 1) := by omega
      have hPR_le : PR.card ≤ 2 * (Nat.sqrt S.card + 1) + 1 := by omega
      have hP'_card : P'.card ≤ S.card + 1 := by
        have hle := Finset.card_filter_le (insert I S) (fun K => partIndex c.seps K = jFin)
        rw [← hP'_eq] at hle; exact hle.trans (Finset.card_insert_le I S)
      have hlogL : Nat.log 2 (2 * PL.card + 1) ≤ Nat.log 2 (S.card + 2) + 1 :=
        le_trans (Nat.log_mono_right (by omega)) (log2_two_mul_le S.card)
      have hlogR : Nat.log 2 (2 * PR.card + 1) ≤ Nat.log 2 (S.card + 2) + 1 :=
        le_trans (Nat.log_mono_right (by omega)) (log2_two_mul_le S.card)
      have hmulL : PL.card * (8 * Nat.log 2 (2 * PL.card + 1) + 5) ≤
          2 * (Nat.sqrt S.card + 1) * (8 * (Nat.log 2 (S.card + 2) + 1) + 5) :=
        Nat.mul_le_mul hPL_le (by omega)
      have hmulR : PR.card * (8 * Nat.log 2 (2 * PR.card + 1) + 5) ≤
          3 * (Nat.sqrt S.card + 1) * (8 * (Nat.log 2 (S.card + 2) + 1) + 5) :=
        Nat.mul_le_mul (by omega) (by omega)
      nlinarith only [hrk_cost, hseps_log, hgtcost, hsep_cost, hseps'_le,
        hpL_c, hpR_c, hmulL, hmulR]
  · -- Impossible branch: `¬ P'.card ≤ 2B` implies `B < P'.card = sorted.length`
    exfalso
    have hlen := (sortedStartOrd_spec
      (insert I (c.parts[(StaticMap.rankWithCost ⟨I⟩ c.sepMap).1]'hj_lt).items)).1
    omega

/-- Merge adjacent parts `j` and `j + 1` in `c` by erasing separator `j` and rebuilding the merged
part in `O(B log n)` visits. -/
@[expose] def mergePartsAtWithCost (c : SqrtDisState α) (j : ℕ) : SqrtDisState α × ℕ :=
  if hj : j + 1 < c.parts.size then
    let seps' := eraseSep c.seps j
    let sepRes := buildSepMapWithCost seps'
    let merged := (c.parts[j]'(by omega)).items ∪ (c.parts[j + 1]'hj).items
    let pRes := SqrtPart.buildWithCost (c.seps[j + 1]?) merged
    let parts' := (listMergeParts c.parts.toList j pRes.1).toArray
    (⟨c.epochN, c.globalTree, seps', sepRes.1, parts'⟩, sepRes.2 + pRes.2)
  else
    (c, 0)

/-- Structural specification of `mergePartsAtWithCost` when part `j` and `j + 1` both have size
`< B / 2` (so their union has size `< B ≤ 2 * B`). -/
private theorem mergePartsAtWithCost_spec {S : Finset (Interval α)} {c : SqrtDisState α}
    (_hE1 : 1 ≤ c.epochN) (_hgtv : c.globalTree.Valid) (_hgtset : c.globalTree.intervalSet = S)
    (hsort : c.seps.Pairwise (· < ·)) (hsz : c.parts.size = c.seps.length + 1)
    (hparts : ∀ (k : Fin (c.seps.length + 1)) (hk : k.1 < c.parts.size),
      (c.parts[k.1]'hk).items = S.filter (fun I => partIndex c.seps I = k) ∧
      (c.parts[k.1]'hk).Valid (c.seps[k.1]?))
    (hmax : ∀ i (hi : i < c.parts.size), (c.parts[i]'hi).items.card ≤ 2 * sqrtBlockSize c.epochN)
    {j : ℕ} (hj : j + 1 < c.parts.size)
    (hsmall_merge : (c.parts[j]'(by omega)).items.card + (c.parts[j + 1]'hj).items.card ≤
      2 * sqrtBlockSize c.epochN) :
    let res := mergePartsAtWithCost c j
    res.1.epochN = c.epochN ∧
    res.1.globalTree = c.globalTree ∧
    res.1.seps.Pairwise (· < ·) ∧
    SepMapValid res.1.seps res.1.sepMap ∧
    res.1.parts.size = res.1.seps.length + 1 ∧
    res.1.parts.size + 1 = c.parts.size ∧
    (∀ (k : Fin (res.1.seps.length + 1)) (hk : k.1 < res.1.parts.size),
      (res.1.parts[k.1]'hk).items = S.filter (fun I => partIndex res.1.seps I = k) ∧
      (res.1.parts[k.1]'hk).Valid (res.1.seps[k.1]?)) ∧
    (∀ i (hi : i < res.1.parts.size),
      (res.1.parts[i]'hi).items.card ≤ 2 * sqrtBlockSize c.epochN) ∧
    (∀ i (hi : i < res.1.parts.size) (hi1 : i + 1 < c.parts.size),
      (res.1.parts[i]'hi).items.card =
        if _hlt : i < j then (c.parts[i]'(by omega)).items.card
        else if i = j then ((c.parts[j]'(by omega)).items ∪ (c.parts[j + 1]'hj).items).card
        else (c.parts[i + 1]'hi1).items.card) ∧
    res.2 ≤ 2 * c.seps.length + 3 +
      (2 * sqrtBlockSize c.epochN) * (8 * Nat.log 2 (2 * S.card + 1) + 5) := by
  have hj_sep : j < c.seps.length := by omega
  let seps' := eraseSep c.seps j
  have hseps'_pw : seps'.Pairwise (· < ·) := eraseSep_pairwise hsort j
  have hseps'_len : seps'.length = c.seps.length - 1 := eraseSep_length hj_sep
  obtain ⟨hsepm', hsep_cost⟩ := buildSepMapWithCost_spec hseps'_pw
  let merged := (c.parts[j]'(by omega)).items ∪ (c.parts[j + 1]'hj).items
  obtain ⟨hp_it, hp_v, hp_c⟩ := SqrtPart.buildWithCost_spec (c.seps[j + 1]?) merged
  have hlen' : (listMergeParts c.parts.toList j
      (SqrtPart.buildWithCost (c.seps[j + 1]?) merged).1).length = c.parts.size - 1 := by
    rw [listMergeParts_length (by simpa using hj), Array.length_toList]
  have hsz' : (listMergeParts c.parts.toList j
      (SqrtPart.buildWithCost (c.seps[j + 1]?) merged).1).toArray.size = c.parts.size - 1 :=
    List.size_toArray.trans hlen'
  have hget' : ∀ i (hi : i < c.parts.size - 1),
      ((listMergeParts c.parts.toList j
        (SqrtPart.buildWithCost (c.seps[j + 1]?) merged).1).toArray[i]'(hsz' ▸ hi)) =
        if hlt : i < j then c.parts[i]'(by omega)
        else if i = j then (SqrtPart.buildWithCost (c.seps[j + 1]?) merged).1
        else c.parts[i + 1]'(by omega) := by
    intro i hi
    simp only [List.getElem_toArray]
    rw [listMergeParts_getElem (by simpa using hj)]
    simp
  have hres_eq : mergePartsAtWithCost c j =
      (⟨c.epochN, c.globalTree, seps', (buildSepMapWithCost seps').1,
        (listMergeParts c.parts.toList j
          (SqrtPart.buildWithCost (c.seps[j + 1]?) merged).1).toArray⟩,
       (buildSepMapWithCost seps').2 +
         (SqrtPart.buildWithCost (c.seps[j + 1]?) merged).2) := by
    unfold mergePartsAtWithCost; simp only [hj, ↓reduceDIte]; rfl
  dsimp only
  rw [hres_eq]
  refine ⟨rfl, rfl, hseps'_pw, hsepm', by rw [hsz', hsz, hseps'_len]; omega,
    by rw [hsz']; omega, ?_, ?_, ?_, ?_⟩
  · intro k hk
    have hk' : k.1 < c.parts.size - 1 := lt_of_lt_of_eq hk hsz'
    rw [hget' k.1 hk']
    have hsep_k : seps'[k.1]? = if k.1 < j then c.seps[k.1]? else c.seps[k.1 + 1]? :=
      eraseSep_getElem? hj_sep k.1
    rw [hsep_k]
    by_cases hlt : k.1 < j
    · simp only [hlt, ↓reduceDIte, ↓reduceIte]
      have hpk := hparts ⟨k.1, by omega⟩ (by omega)
      refine ⟨?_, hpk.2⟩
      rw [hpk.1]
      ext K; simp only [Finset.mem_filter]
      constructor
      · rintro ⟨hKS, hKp⟩
        refine ⟨hKS, Fin.ext ?_⟩
        change sepRank seps' ⟨K⟩ = k.1
        rw [sepRank_eraseSep hsort hj_sep]
        have hsr : sepRank c.seps ⟨K⟩ = k.1 := congrArg Fin.val hKp
        have hle : k.1 ≤ j := by omega
        simp [hsr, hle]
      · rintro ⟨hKS, hKp⟩
        have hsr' : sepRank seps' ⟨K⟩ = k.1 := congrArg Fin.val hKp
        rw [sepRank_eraseSep hsort hj_sep] at hsr'
        have hsr : sepRank c.seps ⟨K⟩ = k.1 := by split_ifs at hsr' <;> omega
        exact ⟨hKS, Fin.ext hsr⟩
    · by_cases heq : k.1 = j
      · simp only [heq, ↓reduceIte]
        have hlt_jj : ¬ j < j := lt_irrefl j
        simp only [hlt_jj, ↓reduceDIte, ↓reduceIte]
        refine ⟨?_, hp_v⟩
        rw [hp_it]
        have hpj := (hparts ⟨j, by omega⟩ (by omega)).1
        have hpj1 := (hparts ⟨j + 1, by omega⟩ hj).1
        ext K
        simp only [merged, hpj, hpj1, Finset.mem_union, Finset.mem_filter]
        constructor
        · rintro (⟨hKS, hKp⟩ | ⟨hKS, hKp⟩)
          · refine ⟨hKS, Fin.ext ?_⟩
            change sepRank seps' ⟨K⟩ = k.1
            rw [sepRank_eraseSep hsort hj_sep]
            have hsr : sepRank c.seps ⟨K⟩ = j := congrArg Fin.val hKp
            simp [hsr, heq]
          · refine ⟨hKS, Fin.ext ?_⟩
            change sepRank seps' ⟨K⟩ = k.1
            rw [sepRank_eraseSep hsort hj_sep]
            have hsr : sepRank c.seps ⟨K⟩ = j + 1 := congrArg Fin.val hKp
            have hnot : ¬ j + 1 ≤ j := by omega
            simp [hsr, hnot, heq]
        · rintro ⟨hKS, hKp⟩
          have hsr' : sepRank seps' ⟨K⟩ = j := heq ▸ congrArg Fin.val hKp
          rw [sepRank_eraseSep hsort hj_sep] at hsr'
          by_cases hle : sepRank c.seps ⟨K⟩ ≤ j
          · simp only [hle, ↓reduceIte] at hsr'
            exact Or.inl ⟨hKS, Fin.ext hsr'⟩
          · simp only [hle, ↓reduceIte] at hsr'
            exact Or.inr ⟨hKS, Fin.ext (by change sepRank c.seps ⟨K⟩ = j + 1; omega)⟩
      · simp only [hlt, heq, ↓reduceDIte, ↓reduceIte]
        have hpk := hparts ⟨k.1 + 1, by omega⟩ (by omega)
        refine ⟨?_, hpk.2⟩
        rw [hpk.1]
        ext K; simp only [Finset.mem_filter]
        constructor
        · rintro ⟨hKS, hKp⟩
          refine ⟨hKS, Fin.ext ?_⟩
          change sepRank seps' ⟨K⟩ = k.1
          rw [sepRank_eraseSep hsort hj_sep]
          have hsr : sepRank c.seps ⟨K⟩ = k.1 + 1 := congrArg Fin.val hKp
          have hnot : ¬ k.1 + 1 ≤ j := by omega
          simp [hsr, hnot]
        · rintro ⟨hKS, hKp⟩
          have hsr' : sepRank seps' ⟨K⟩ = k.1 := congrArg Fin.val hKp
          rw [sepRank_eraseSep hsort hj_sep] at hsr'
          have hsr : sepRank c.seps ⟨K⟩ = k.1 + 1 := by split_ifs at hsr' <;> omega
          exact ⟨hKS, Fin.ext hsr⟩
  · intro i hi
    have hi' : i < c.parts.size - 1 := by rw [← hsz']; exact hi
    rw [hget' i hi']
    split_ifs
    · exact hmax i (by omega)
    · rw [hp_it]; exact (Finset.card_union_le _ _).trans hsmall_merge
    · exact hmax (i + 1) (by omega)
  · intro i hi hi1
    have hi' : i < c.parts.size - 1 := by rw [← hsz']; exact hi
    rw [hget' i hi']
    split_ifs <;> simp [hp_it, merged]
  · have hm_le_B : merged.card ≤ 2 * sqrtBlockSize c.epochN :=
      (Finset.card_union_le _ _).trans hsmall_merge
    have hm_le_S : merged.card ≤ S.card := by
      have hsub : merged ⊆ S := by
        intro K hK
        rw [Finset.mem_union] at hK
        rcases hK with h1 | h2
        · rw [(hparts ⟨j, by omega⟩ (by omega)).1, Finset.mem_filter] at h1; exact h1.1
        · rw [(hparts ⟨j + 1, by omega⟩ hj).1, Finset.mem_filter] at h2; exact h2.1
      exact Finset.card_le_card hsub
    have hlog : Nat.log 2 (2 * merged.card + 1) ≤ Nat.log 2 (2 * S.card + 1) :=
      Nat.log_mono_right (by omega)
    have hmul : merged.card * (8 * Nat.log 2 (2 * merged.card + 1) + 5) ≤
        (2 * sqrtBlockSize c.epochN) * (8 * Nat.log 2 (2 * S.card + 1) + 5) :=
      Nat.mul_le_mul hm_le_B (by omega)
    have hseps_le : seps'.length ≤ c.seps.length := by omega
    nlinarith only [hsep_cost, hseps_le, hp_c, hmul]

/-- Local deletion of `I` from `c`: erases `I` from `globalTree` and part `j`, rebuilds part `j`,
and performs at most two adjacent underflow merges (`j` with `j + 1`, then `j - 1` with `j`). -/
@[expose] def sqrtDisDeleteLocalWithCost (c : SqrtDisState α) (I : Interval α) :
    SqrtDisState α × ℕ :=
  let rk := StaticMap.rankWithCost ⟨I⟩ c.sepMap
  let j := rk.1
  if hj : j < c.parts.size then
    let oldP := c.parts[j]'hj
    if I ∉ oldP.items then
      (c, rk.2 + 1)
    else
      let gt' := c.globalTree.erase I
      let gtCost := MinAVL.eraseVisits ⟨I⟩ c.globalTree
      let P' := oldP.items.erase I
      let pRes := SqrtPart.buildWithCost (c.seps[j]?) P'
      let parts1 := (listSetPart c.parts.toList j pRes.1).toArray
      let c1 : SqrtDisState α := ⟨c.epochN, gt', c.seps, c.sepMap, parts1⟩
      let B := sqrtBlockSize c.epochN
      let (c2, cost2) :=
        if hj1 : j + 1 < c1.parts.size then
          if (c1.parts[j]'(by omega)).items.card < B / 2 ∧
              (c1.parts[j + 1]'hj1).items.card < B / 2 then
            mergePartsAtWithCost c1 j
          else (c1, 0)
        else (c1, 0)
      let (c3, cost3) :=
        if hj0 : 0 < j ∧ j < c2.parts.size then
          if (c2.parts[j - 1]'(by omega)).items.card < B / 2 ∧
              (c2.parts[j]'hj0.2).items.card < B / 2 then
            mergePartsAtWithCost c2 (j - 1)
          else (c2, 0)
        else (c2, 0)
      (c3, rk.2 + gtCost + pRes.2 + cost2 + cost3)
  else
    (c, rk.2)

/-- Specification of `sqrtDisDeleteLocalWithCost`: preserves `CoreRep` on `S.erase I` with the
same `epochN`, in `O((√|S| + 1) * (log₂(|S| + 2) + 1))` tree visits. -/
theorem sqrtDisDeleteLocalWithCost_spec {S : Finset (Interval α)} {c : SqrtDisState α}
    (hr : SqrtDisState.Rep S c) (I : Interval α) :
    let res := sqrtDisDeleteLocalWithCost c I
    SqrtDisState.CoreRep (S.erase I) res.1 ∧
    res.1.epochN = c.epochN ∧
    res.2 ≤ 500 * (Nat.sqrt S.card + 1) * (Nat.log 2 (S.card + 2) + 1) := by
  have hB_le := sqrtBlockSize_le_of_rep hr
  have hseps_log := rep_log_seps_le hr
  have hparts_le := hr.parts_size_le
  obtain ⟨hE1, hElo, hEhi, hgtv, hgtset, hsort, hsepm, hsz, hparts, hmax, hadj⟩ := hr
  let B := sqrtBlockSize c.epochN
  have hB2 : 2 ≤ B := le_max_left 2 _
  obtain ⟨hrk_eq, hrk_cost⟩ := sepMap_rankWithCost_spec hsort hsepm ⟨I⟩
  let jFin : Fin (c.seps.length + 1) := partIndex c.seps I
  have hj_eq : (StaticMap.rankWithCost ⟨I⟩ c.sepMap).1 = jFin.1 := hrk_eq
  have hj_lt : (StaticMap.rankWithCost ⟨I⟩ c.sepMap).1 < c.parts.size := by
    rw [hj_eq, hsz]; exact jFin.2
  have hpart_j := hparts jFin (by rw [← hj_eq]; exact hj_lt)
  have hI_mem_iff : I ∈ (c.parts[(StaticMap.rankWithCost ⟨I⟩ c.sepMap).1]'hj_lt).items ↔ I ∈ S := by
    have hitems : (c.parts[(StaticMap.rankWithCost ⟨I⟩ c.sepMap).1]'hj_lt).items =
        S.filter (fun K => partIndex c.seps K = jFin) := by simpa [hj_eq] using hpart_j.1
    rw [hitems, Finset.mem_filter]
    exact ⟨fun h => h.1, fun h => ⟨h, rfl⟩⟩
  by_cases hInot : I ∉ (c.parts[(StaticMap.rankWithCost ⟨I⟩ c.sepMap).1]'hj_lt).items
  · have hres_eq : sqrtDisDeleteLocalWithCost c I =
        (c, (StaticMap.rankWithCost ⟨I⟩ c.sepMap).2 + 1) := by
      unfold sqrtDisDeleteLocalWithCost
      simp [hj_lt, hInot]
    dsimp only
    rw [hres_eq]
    have hInotS : I ∉ S := fun h => hInot (hI_mem_iff.mpr h)
    rw [Finset.erase_eq_of_notMem hInotS]
    have h1 : 1 ≤ Nat.sqrt S.card + 1 := by omega
    have h2 : 1 ≤ Nat.log 2 (S.card + 2) + 1 := by omega
    exact ⟨⟨hE1, hgtv, hgtset, hsort, hsepm, hsz, hparts, hmax, hadj⟩, rfl,
      by nlinarith only [hrk_cost, hseps_log, h1, h2]⟩
  · let S' := S.erase I
    have hS'_le : S'.card ≤ S.card := Finset.card_erase_le
    have hgtv' := IntervalMinTree.valid_erase hgtv I
    have hgtset' : (c.globalTree.erase I).intervalSet = S' := by
      rw [IntervalMinTree.intervalSet_erase hgtv, hgtset]
    have hgtcost : MinAVL.eraseVisits ⟨I⟩ c.globalTree ≤ 2 * Nat.log 2 (S.card + 2) + 1 := by
      have h := MinAVL.eraseVisits_le hgtv ⟨I⟩
      rw [IntervalMinTree.card_elements_eq, hgtset] at h
      have hlog : Nat.log 2 (S.card + 1) ≤ Nat.log 2 (S.card + 2) := Nat.log_mono_right (by omega)
      omega
    let j := (StaticMap.rankWithCost ⟨I⟩ c.sepMap).1
    let P' := (c.parts[j]'hj_lt).items.erase I
    obtain ⟨hp_it, hp_v, hp_c⟩ := SqrtPart.buildWithCost_spec (c.seps[j]?) P'
    have hP'_eq : P' = S'.filter (fun K => partIndex c.seps K = jFin) := by
      ext K
      have hitems : (c.parts[j]'hj_lt).items =
          S.filter (fun K => partIndex c.seps K = jFin) := by simpa [j, hj_eq] using hpart_j.1
      simp only [P', S', hitems, Finset.mem_erase, Finset.mem_filter]
      tauto
    let parts1 := (listSetPart c.parts.toList j
      (SqrtPart.buildWithCost (c.seps[j]?) P').1).toArray
    let c1 : SqrtDisState α := ⟨c.epochN, c.globalTree.erase I, c.seps, c.sepMap, parts1⟩
    have hc1_E : c1.epochN = c.epochN := rfl
    have hc1_seps : c1.seps = c.seps := rfl
    have hc1_sz : c1.parts.size = c.parts.size := by
      change (listSetPart c.parts.toList j
        (SqrtPart.buildWithCost (c.seps[j]?) P').1).toArray.size = c.parts.size
      rw [List.size_toArray, listSetPart_length (by simpa [j] using hj_lt), Array.length_toList]
    have hc1_get : ∀ i (hi : i < c.parts.size),
        c1.parts[i]'(hc1_sz ▸ hi) =
          if i = j then (SqrtPart.buildWithCost (c.seps[j]?) P').1 else c.parts[i]'hi := by
      intro i hi
      simp only [c1, parts1, List.getElem_toArray]
      rw [listSetPart_getElem (by simpa [j] using hj_lt)]
      simp
    have hc1_parts : ∀ (k : Fin (c1.seps.length + 1)) (hk : k.1 < c1.parts.size),
        (c1.parts[k.1]'hk).items = S'.filter (fun K => partIndex c1.seps K = k) ∧
        (c1.parts[k.1]'hk).Valid (c1.seps[k.1]?) := by
      intro k hk
      have hk' : k.1 < c.parts.size := hc1_sz ▸ hk
      rw [hc1_get k.1 hk']
      split_ifs with heq
      · have hk_eq : k = jFin := Fin.ext (heq.trans hj_eq)
        subst hk_eq
        exact ⟨hp_it.trans hP'_eq, by simpa [c1, j, hj_eq] using hp_v⟩
      · have hne : k ≠ jFin := fun h => heq ((congrArg Fin.val h).trans hj_eq.symm)
        have hpk := hparts k hk'
        refine ⟨?_, hpk.2⟩
        rw [hpk.1]
        ext K; simp only [S', Finset.mem_filter, Finset.mem_erase]
        constructor
        · rintro ⟨hKS, hKp⟩
          exact ⟨⟨fun hKI => hne (hKp ▸ hKI ▸ rfl), hKS⟩, hKp⟩
        · rintro ⟨⟨_, hKS⟩, hKp⟩; exact ⟨hKS, hKp⟩
    have hc1_max : ∀ i (hi : i < c1.parts.size), (c1.parts[i]'hi).items.card ≤ 2 * B := by
      intro i hi
      have hi' : i < c.parts.size := hc1_sz ▸ hi
      rw [hc1_get i hi']
      split_ifs
      · rw [hp_it]; exact (Finset.card_erase_le).trans (hmax j hj_lt)
      · exact hmax i hi'
    -- All adjacent pairs in `c1` NOT touching `j` still satisfy `≥ B / 2`!
    have hc1_adj_other : ∀ i (hi : i + 1 < c1.parts.size), i ≠ j → i + 1 ≠ j →
        B / 2 ≤ (c1.parts[i]'(by omega)).items.card ∨
        B / 2 ≤ (c1.parts[i + 1]'hi).items.card := by
      intro i hi h1 h2
      have hi' : i + 1 < c.parts.size := hc1_sz ▸ hi
      rw [hc1_get i (by omega), hc1_get (i + 1) hi']
      simp only [h1, h2, ↓reduceIte]
      exact hadj i hi'
    -- Analyze step 2 (optional right merge at `j`)
    let step2 :=
      if hj1 : j + 1 < c1.parts.size then
        if (c1.parts[j]'(by omega)).items.card < B / 2 ∧
            (c1.parts[j + 1]'hj1).items.card < B / 2 then
          mergePartsAtWithCost c1 j
        else (c1, 0)
      else (c1, 0)
    have hstep2 :
        step2.1.epochN = c.epochN ∧
        step2.1.globalTree = c1.globalTree ∧
        step2.1.seps.Pairwise (· < ·) ∧
        SepMapValid step2.1.seps step2.1.sepMap ∧
        step2.1.parts.size = step2.1.seps.length + 1 ∧
        step2.1.parts.size ≤ c.parts.size ∧
        (∀ (k : Fin (step2.1.seps.length + 1)) (hk : k.1 < step2.1.parts.size),
          (step2.1.parts[k.1]'hk).items = S'.filter (fun K => partIndex step2.1.seps K = k) ∧
          (step2.1.parts[k.1]'hk).Valid (step2.1.seps[k.1]?)) ∧
        (∀ i (hi : i < step2.1.parts.size), (step2.1.parts[i]'hi).items.card ≤ 2 * B) ∧
        (∀ i (hi : i + 1 < step2.1.parts.size), i + 1 ≠ j →
          B / 2 ≤ (step2.1.parts[i]'(by omega)).items.card ∨
          B / 2 ≤ (step2.1.parts[i + 1]'hi).items.card) ∧
        (0 < j → ∀ (hj2 : j < step2.1.parts.size),
          (step2.1.parts[j - 1]'(by omega)).items.card = (c.parts[j - 1]'(by omega)).items.card) ∧
        step2.2 ≤ 2 * c.seps.length + 3 + (2 * B) * (8 * Nat.log 2 (2 * S.card + 1) + 5) := by
      suffices h : ∀ (st2 : SqrtDisState α × ℕ), st2 = step2 →
          st2.1.epochN = c.epochN ∧
          st2.1.globalTree = c1.globalTree ∧
          st2.1.seps.Pairwise (· < ·) ∧
          SepMapValid st2.1.seps st2.1.sepMap ∧
          st2.1.parts.size = st2.1.seps.length + 1 ∧
          st2.1.parts.size ≤ c.parts.size ∧
          (∀ (k : Fin (st2.1.seps.length + 1)) (hk : k.1 < st2.1.parts.size),
            (st2.1.parts[k.1]'hk).items = S'.filter (fun K => partIndex st2.1.seps K = k) ∧
            (st2.1.parts[k.1]'hk).Valid (st2.1.seps[k.1]?)) ∧
          (∀ i (hi : i < st2.1.parts.size), (st2.1.parts[i]'hi).items.card ≤ 2 * B) ∧
          (∀ i (hi : i + 1 < st2.1.parts.size), i + 1 ≠ j →
            B / 2 ≤ (st2.1.parts[i]'(by omega)).items.card ∨
            B / 2 ≤ (st2.1.parts[i + 1]'hi).items.card) ∧
          (0 < j → ∀ (hj2 : j < st2.1.parts.size),
            (st2.1.parts[j - 1]'(by omega)).items.card = (c.parts[j - 1]'(by omega)).items.card) ∧
          st2.2 ≤ 2 * c.seps.length + 3 + (2 * B) * (8 * Nat.log 2 (2 * S.card + 1) + 5) from
        h step2 rfl
      intro st2 hst2
      by_cases hj1 : j + 1 < c1.parts.size
      · by_cases hcond : (c1.parts[j]'(by omega)).items.card < B / 2 ∧
            (c1.parts[j + 1]'hj1).items.card < B / 2
        · have heq2 : st2 = mergePartsAtWithCost c1 j := by
            rw [hst2]; simp [step2, hj1, hcond]
          rw [heq2]
          obtain ⟨hmE, hmgt, hmpw, hmsep, hmsz, hmsz1, hmparts, hmmax, hmcard, hmcost⟩ :=
            mergePartsAtWithCost_spec (c := c1) hE1 hgtv' hgtset' hsort
              (by rw [hc1_sz, hc1_seps]; exact hsz) hc1_parts hc1_max hj1
              (by rw [hc1_E]; omega)
          refine ⟨hmE, hmgt, hmpw, hmsep, hmsz, by omega, hmparts, hmmax, ?_, ?_, ?_⟩
          · intro i hi hne
            rw [hmcard i (by omega) (by omega), hmcard (i + 1) hi (by omega)]
            by_cases hlt : i + 1 < j
            · have hlt' : i < j := by omega
              simp only [hlt, hlt', ↓reduceDIte]
              exact hc1_adj_other i (by omega) (by omega) (by omega)
            · by_cases heq : i = j
              · subst heq
                right
                have hnot1 : ¬ j + 1 < j := by omega
                have hnot2 : ¬ j + 1 = j := by omega
                simp only [hnot1, hnot2, ↓reduceDIte, ↓reduceIte]
                have hnbr := hc1_adj_other (j + 1) (by omega) (by omega) (by omega)
                exact hnbr.resolve_left (not_le_of_gt hcond.2)
              · have hnot1 : ¬ i < j := by omega
                have hnot2 : ¬ i + 1 < j := by omega
                have hnot3 : ¬ i + 1 = j := by omega
                simp only [hnot1, heq, hnot2, hnot3, ↓reduceDIte, ↓reduceIte]
                exact hc1_adj_other (i + 1) (by omega) (by omega) (by omega)
          · intro hj0 hj2
            rw [hmcard (j - 1) (by omega) (by omega)]
            have hlt : j - 1 < j := by omega
            simp only [hlt, ↓reduceDIte]
            rw [hc1_get (j - 1) (by omega)]
            have hne : j - 1 ≠ j := by omega
            simp only [hne, ↓reduceIte]
          · have hlog : Nat.log 2 (2 * S'.card + 1) ≤ Nat.log 2 (2 * S.card + 1) :=
              Nat.log_mono_right (by omega)
            have hmul : (2 * B) * (8 * Nat.log 2 (2 * S'.card + 1) + 5) ≤
                (2 * B) * (8 * Nat.log 2 (2 * S.card + 1) + 5) := Nat.mul_le_mul_left _ (by omega)
            nlinarith only [hmcost, hmul]
        · have heq2 : st2 = (c1, 0) := by
            rw [hst2]; simp [step2, hj1, hcond]
          rw [heq2]
          refine ⟨rfl, rfl, hsort, hsepm, by rw [hc1_sz, hc1_seps]; exact hsz,
            by rw [hc1_sz], hc1_parts, hc1_max, ?_, ?_, Nat.zero_le _⟩
          · intro i hi hne
            by_cases heq : i = j
            · subst heq
              by_cases h1 : (c1.parts[j]'(by omega)).items.card < B / 2
              · right; exact Nat.le_of_not_lt (fun h2 => hcond ⟨h1, h2⟩)
              · left; exact Nat.le_of_not_lt h1
            · exact hc1_adj_other i hi heq hne
          · intro hj0 hj2
            rw [hc1_get (j - 1) (by omega)]
            have hne : j - 1 ≠ j := by omega
            simp only [hne, ↓reduceIte]
      · have heq2 : st2 = (c1, 0) := by
          rw [hst2]; simp [step2, hj1]
        rw [heq2]
        refine ⟨rfl, rfl, hsort, hsepm, by rw [hc1_sz, hc1_seps]; exact hsz,
          by rw [hc1_sz], hc1_parts, hc1_max, ?_, ?_, Nat.zero_le _⟩
        · intro i hi hne
          have hi' : i + 1 < c1.parts.size := hi
          have hne_i : i ≠ j := by omega
          exact hc1_adj_other i hi' hne_i hne
        · intro hj0 hj2
          rw [hc1_get (j - 1) (by omega)]
          have hne : j - 1 ≠ j := by omega
          simp only [hne, ↓reduceIte]
    -- Analyze step 3 (optional left merge at `j - 1`)
    obtain ⟨h2E, h2gt, h2pw, h2sepm, h2sz, h2szle, h2parts, h2max, h2adj, h2prev, h2cost⟩ := hstep2
    let step3 :=
      if hj0 : 0 < j ∧ j < step2.1.parts.size then
        if (step2.1.parts[j - 1]'(by omega)).items.card < B / 2 ∧
            (step2.1.parts[j]'hj0.2).items.card < B / 2 then
          mergePartsAtWithCost step2.1 (j - 1)
        else (step2.1, 0)
      else (step2.1, 0)
    have hstep3 :
        SqrtDisState.CoreRep S' step3.1 ∧
        step3.1.epochN = c.epochN ∧
        step3.2 ≤ 2 * c.seps.length + 3 + (2 * B) * (8 * Nat.log 2 (2 * S.card + 1) + 5) := by
      suffices h : ∀ (st3 : SqrtDisState α × ℕ), st3 = step3 →
          SqrtDisState.CoreRep S' st3.1 ∧
          st3.1.epochN = c.epochN ∧
          st3.2 ≤ 2 * c.seps.length + 3 + (2 * B) * (8 * Nat.log 2 (2 * S.card + 1) + 5) from
        h step3 rfl
      intro st3 hst3
      by_cases hj0 : 0 < j ∧ j < step2.1.parts.size
      · by_cases hcond3 : (step2.1.parts[j - 1]'(by omega)).items.card < B / 2 ∧
            (step2.1.parts[j]'hj0.2).items.card < B / 2
        · have heq3 : st3 = mergePartsAtWithCost step2.1 (j - 1) := by
            rw [hst3]; simp [step3, hj0, hcond3]
          rw [heq3]
          have hsum3 : (step2.1.parts[j - 1]'(by omega)).items.card +
              (step2.1.parts[j - 1 + 1]'(by omega)).items.card ≤
              2 * sqrtBlockSize step2.1.epochN := by
            rw [h2E]
            have hj' : j - 1 + 1 = j := by omega
            have h1 := hcond3.1
            have h2 : (step2.1.parts[j - 1 + 1]'(by omega)).items.card < B / 2 := by
              simpa only [hj'] using hcond3.2
            dsimp only [B] at h1 h2
            omega
          obtain ⟨h3E, h3gt, h3pw, h3sepm, h3sz, h3sz1, h3parts, h3max, h3card, h3cost⟩ :=
            mergePartsAtWithCost_spec (c := step2.1) (h2E.symm ▸ hE1) (h2gt.symm ▸ hgtv')
              (h2gt.symm ▸ hgtset') h2pw h2sz h2parts (by simpa [h2E] using h2max) (j := j - 1)
              (by omega) hsum3
          refine ⟨⟨by omega, h3gt.symm ▸ h2gt.symm ▸ hgtv', h3gt.symm ▸ h2gt.symm ▸ hgtset',
            h3pw, h3sepm, h3sz, h3parts, by simpa [h3E, h2E] using h3max, ?_⟩,
            h3E.trans h2E, ?_⟩
          · intro i hi
            rw [h3E, h2E]
            rw [h3card i (by omega) (by omega), h3card (i + 1) hi (by omega)]
            by_cases hlt : i + 1 < j - 1
            · have hlt' : i < j - 1 := by omega
              simp only [hlt, hlt', ↓reduceDIte]
              exact h2adj i (by omega) (by omega)
            · by_cases heq1 : i + 1 = j - 1
              · left
                have hlt' : i < j - 1 := by omega
                simp only [hlt', ↓reduceDIte]
                have hnbr := h2adj i (by omega) (by omega)
                have hlt_i1 : (step2.1.parts[i + 1]'(by omega)).items.card < B / 2 := by
                  simpa only [heq1] using hcond3.1
                exact hnbr.resolve_right (not_le_of_gt hlt_i1)
              · by_cases heq2 : i = j - 1
                · right
                  have hnot1 : ¬ i + 1 < j - 1 := by omega
                  have hnot2 : ¬ i + 1 = j - 1 := by omega
                  simp only [hnot1, hnot2, ↓reduceDIte, ↓reduceIte]
                  have hi2 : i + 1 + 1 = j + 1 := by omega
                  have hnbr := h2adj j (by omega) (by omega)
                  have hge := hnbr.resolve_left (not_le_of_gt hcond3.2)
                  simpa [hi2] using hge
                · have hnot1 : ¬ i < j - 1 := by omega
                  have hnot2 : ¬ i + 1 < j - 1 := by omega
                  simp only [hnot1, heq2, hnot2, heq1, ↓reduceDIte, ↓reduceIte]
                  exact h2adj (i + 1) (by omega) (by omega)
          · have hlog : Nat.log 2 (2 * S'.card + 1) ≤ Nat.log 2 (2 * S.card + 1) :=
              Nat.log_mono_right (by omega)
            have hmul : (2 * B) * (8 * Nat.log 2 (2 * S'.card + 1) + 5) ≤
                (2 * B) * (8 * Nat.log 2 (2 * S.card + 1) + 5) := Nat.mul_le_mul_left _ (by omega)
            have hseps2_le : step2.1.seps.length ≤ c.seps.length := by omega
            rw [h2E] at h3cost
            nlinarith only [h3cost, hseps2_le, hmul]
        · have heq3 : st3 = (step2.1, 0) := by
            rw [hst3]; simp [step3, hj0, hcond3]
          rw [heq3]
          refine ⟨⟨h2E.symm ▸ hE1, h2gt.symm ▸ hgtv', h2gt.symm ▸ hgtset', h2pw, h2sepm, h2sz,
            h2parts, by simpa [h2E] using h2max, ?_⟩, h2E, Nat.zero_le _⟩
          intro i hi
          rw [h2E]
          by_cases heq : i + 1 = j
          · have hi_eq : i = j - 1 := by omega
            subst hi_eq
            by_cases h1 : (step2.1.parts[j - 1]'(by omega)).items.card < B / 2
            · right
              have h2 := Nat.le_of_not_lt (fun hlt => hcond3 ⟨h1, hlt⟩)
              simpa [heq] using h2
            · left; exact Nat.le_of_not_lt h1
          · exact h2adj i hi heq
      · have heq3 : st3 = (step2.1, 0) := by
          rw [hst3]; simp [step3, hj0]
        rw [heq3]
        refine ⟨⟨h2E.symm ▸ hE1, h2gt.symm ▸ hgtv', h2gt.symm ▸ hgtset', h2pw, h2sepm, h2sz,
          h2parts, by simpa [h2E] using h2max, ?_⟩, h2E, Nat.zero_le _⟩
        intro i hi
        rw [h2E]
        have hi_lt : i + 1 < step2.1.parts.size := hi
        have hne : i + 1 ≠ j := by omega
        exact h2adj i hi_lt hne
    obtain ⟨h3core, h3E, h3cost⟩ := hstep3
    have hres_eq : sqrtDisDeleteLocalWithCost c I =
        (step3.1, (StaticMap.rankWithCost ⟨I⟩ c.sepMap).2 + MinAVL.eraseVisits ⟨I⟩ c.globalTree +
          (SqrtPart.buildWithCost (c.seps[j]?) P').2 + step2.2 + step3.2) := by
      unfold sqrtDisDeleteLocalWithCost
      simp only [hj_lt, ↓reduceDIte]
      have hInot' : ¬ I ∉ (c.parts[(StaticMap.rankWithCost ⟨I⟩ c.sepMap).1]'hj_lt).items := hInot
      simp [hInot', step2, step3, c1, parts1, P', j, B]
    dsimp only
    rw [hres_eq]
    refine ⟨h3core, h3E, ?_⟩
    have hP'_le_B : P'.card ≤ 2 * B := (Finset.card_erase_le).trans (hmax j hj_lt)
    have hP'_le_S : P'.card ≤ S.card := by
      have := Finset.card_filter_le S' (fun K => partIndex c.seps K = jFin)
      rw [← hP'_eq] at this; exact this.trans hS'_le
    have hlog2 : Nat.log 2 (2 * S.card + 1) ≤ Nat.log 2 (S.card + 2) + 1 :=
      le_trans (Nat.log_mono_right (by omega)) (log2_two_mul_le S.card)
    have hlogP : Nat.log 2 (2 * P'.card + 1) ≤ Nat.log 2 (S.card + 2) + 1 :=
      le_trans (Nat.log_mono_right (by omega)) hlog2
    have hB4 : 2 * B ≤ 4 * (Nat.sqrt S.card + 1) := by omega
    have hmulP : P'.card * (8 * Nat.log 2 (2 * P'.card + 1) + 5) ≤
        4 * (Nat.sqrt S.card + 1) * (8 * (Nat.log 2 (S.card + 2) + 1) + 5) :=
      Nat.mul_le_mul (by omega) (by omega)
    have hmulB : (2 * B) * (8 * Nat.log 2 (2 * S.card + 1) + 5) ≤
        4 * (Nat.sqrt S.card + 1) * (8 * (Nat.log 2 (S.card + 2) + 1) + 5) :=
      Nat.mul_le_mul hB4 (by omega)
    have hseps_le : c.seps.length ≤ 50 * (Nat.sqrt S.card + 1) := by omega
    nlinarith only [hrk_cost, hseps_log, hgtcost, hp_c, h2cost, h3cost, hmulP, hmulB, hseps_le]

/-! ### Epoch-Trigger Wrapper, Step Function & Appendix A Theorem (`thm:sqrtlog`) -/

/-- Check whether `S' = c₁.globalTree.intervalSet` has left `[epochN / 2, 2 * epochN]`; if so,
trigger a full balanced epoch rebuild `rebuildEpochWithCost`. -/
@[expose] def maybeRebuildEpochWithCost (c₁ : SqrtDisState α) : SqrtDisState α × ℕ :=
  let S' := c₁.globalTree.intervalSet
  if (2 ≤ c₁.epochN ∧ S'.card < c₁.epochN / 2) ∨ 2 * c₁.epochN < S'.card then
    rebuildEpochWithCost S' c₁.globalTree
  else
    (c₁, 0)

/-- Full concrete step function for `disSpec α 1` implementing Appendix A (`thm:sqrtlog`). -/
@[expose] def sqrtDisStep (c : SqrtDisState α) :
    (o : DisOp α) → StepResult (SqrtDisState α) ℕ o.Result
  | .insert I =>
    let loc := sqrtDisInsertLocalWithCost c I
    let reb := maybeRebuildEpochWithCost loc.1
    ⟨reb.1, (), loc.2 + reb.2⟩
  | .delete I =>
    let loc := sqrtDisDeleteLocalWithCost c I
    let reb := maybeRebuildEpochWithCost loc.1
    ⟨reb.1, (), loc.2 + reb.2⟩
  | .query =>
    let q := sqrtDisQueryWithCost c
    ⟨c, q.1, q.2⟩

/-- Potential function paying for `[N/2, 2N]` epoch rebuilds in `O(log n)` amortized per update. -/
@[expose] def sqrtDisPotential (S : Finset (Interval α)) (c : SqrtDisState α) : ℕ :=
  140 * (Nat.log 2 (2 * c.epochN + 4) + 1) * epochDrift c.epochN S.card

/-- Per-operation amortized visit charge: `O((√|S| + 1) * (log₂(|S| + 2) + 1))`. -/
@[expose] def sqrtDisCharge (S : Finset (Interval α)) (_ : DisOp α) : ℕ :=
  4000 * (Nat.sqrt S.card + 1) * (Nat.log 2 (S.card + 2) + 1)

private theorem maybeRebuildEpochWithCost_spec {S S' : Finset (Interval α)}
    {c c₁ : SqrtDisState α}
    (hr : SqrtDisState.Rep S c) (hcore : SqrtDisState.CoreRep S' c₁)
    (hEeq : c₁.epochN = c.epochN)
    (hstep_card : S'.card ≤ S.card + 1 ∧ S.card ≤ S'.card + 1) :
    let reb := maybeRebuildEpochWithCost c₁
    SqrtDisState.Rep S' reb.1 ∧
    reb.2 + sqrtDisPotential S' reb.1 ≤
      sqrtDisPotential S c + 3000 * (Nat.log 2 (S.card + 2) + 1) := by
  have hE1 := hr.1
  have hElo := hr.2.1
  have hEhi := hr.2.2.1
  have hgtv' := hcore.2.1
  have hgtset' := hcore.2.2.1
  have hlog_E : Nat.log 2 (2 * c.epochN + 4) ≤ Nat.log 2 (S.card + 2) + 2 := by
    have hE_le : c.epochN ≤ 2 * S.card + 1 := by
      by_cases h2 : 2 ≤ c.epochN
      · have := hElo h2; omega
      · omega
    exact le_trans (Nat.log_mono_right (by omega)) (log2_four_mul_le S.card)
  have hdrift_step : epochDrift c.epochN S'.card ≤ epochDrift c.epochN S.card + 1 := by
    rw [epochDrift_eq, epochDrift_eq]; split_ifs <;> omega
  unfold maybeRebuildEpochWithCost
  dsimp only
  rw [hgtset', hEeq]
  split_ifs with htrig
  · obtain ⟨hrep', hE', hrcost⟩ := rebuildEpochWithCost_spec hgtv' hgtset'
    refine ⟨hrep', ?_⟩
    have hpot_after : sqrtDisPotential S' (rebuildEpochWithCost S' c₁.globalTree).1 ≤ 560 := by
      unfold sqrtDisPotential
      rw [hE']
      by_cases hpos : 1 ≤ S'.card
      · have : max 1 S'.card = S'.card := max_eq_right hpos
        rw [this, epochDrift_self]; simp
      · have h0 : S'.card = 0 := by omega
        rw [h0]
        have : max 1 0 = 1 := rfl
        rw [this]
        have hd1 : epochDrift 1 0 = 1 := rfl
        rw [hd1]
        have hl : Nat.log 2 6 = 2 := by decide
        rw [hl]
        omega
    by_cases hE2 : 2 ≤ c.epochN
    · have hout : S'.card < c.epochN / 2 ∨ 2 * c.epochN < S'.card := by
        rcases htrig with ⟨_, h1⟩ | h2
        · exact Or.inl h1
        · exact Or.inr h2
      have hcur : S'.card ≤ 2 * c.epochN + 1 := by omega
      have hlog_S' : Nat.log 2 (S'.card + 2) ≤ Nat.log 2 (2 * c.epochN + 4) :=
        Nat.log_mono_right (by omega)
      have hcost_lin : (rebuildEpochWithCost S' c₁.globalTree).2 ≤
          18 * (Nat.log 2 (2 * c.epochN + 4) + 1) * S'.card + 8 := by
        have h1 : S'.card * (8 * Nat.log 2 (S'.card + 2) + 18) ≤
            S'.card * (18 * (Nat.log 2 (2 * c.epochN + 4) + 1)) :=
          Nat.mul_le_mul_left S'.card (by omega)
        nlinarith only [hrcost, h1]
      have hdrift_ge : c.epochN / 2 ≤ epochDrift c.epochN S'.card :=
        epochDrift_ge_of_out_of_range hout
      have hS'_le_7 : S'.card ≤ 7 * (epochDrift c.epochN S.card + 1) := by
        have hpos : 1 ≤ c.epochN / 2 := by omega
        omega
      have hmul : 18 * (Nat.log 2 (2 * c.epochN + 4) + 1) * S'.card ≤
          126 * (Nat.log 2 (2 * c.epochN + 4) + 1) * epochDrift c.epochN S.card +
          126 * (Nat.log 2 (2 * c.epochN + 4) + 1) := by
        have h := Nat.mul_le_mul_left (18 * (Nat.log 2 (2 * c.epochN + 4) + 1)) hS'_le_7
        linarith only [h]
      unfold sqrtDisPotential at hpot_after ⊢
      nlinarith only [hcost_lin, hmul, hpot_after, hlog_E]
    · have hEeq1 : c.epochN = 1 := by omega
      have hS'3 : S'.card ≤ 3 := by omega
      have hlogS' : Nat.log 2 (S'.card + 2) ≤ 2 := by
        have : S'.card + 2 < 2 ^ 3 := by omega
        exact Nat.lt_succ_iff.mp (Nat.log_lt_of_lt_pow (by omega) this)
      have hrc : (rebuildEpochWithCost S' c₁.globalTree).2 ≤ 120 := by
        have : S'.card * (8 * Nat.log 2 (S'.card + 2) + 18) ≤ 3 * (8 * 2 + 18) :=
          Nat.mul_le_mul hS'3 (by omega)
        omega
      nlinarith only [hrc, hpot_after]
  · push Not at htrig
    refine ⟨rep_iff_coreRep.mpr ⟨⟨by rw [hEeq]; exact htrig.1, by rw [hEeq]; exact htrig.2⟩,
      hcore⟩, ?_⟩
    unfold sqrtDisPotential
    rw [hEeq]
    have hmul : 140 * (Nat.log 2 (2 * c.epochN + 4) + 1) * epochDrift c.epochN S'.card ≤
        140 * (Nat.log 2 (2 * c.epochN + 4) + 1) * (epochDrift c.epochN S.card + 1) :=
      Nat.mul_le_mul_left _ hdrift_step
    nlinarith only [hmul, hlog_E]

/-- Executable `Cslib.DataStructure.StateTransitionImpl` of `disSpec α 1` for Appendix A. -/
@[expose] noncomputable def sqrtDisImpl :
    StateTransitionImpl (disSpec α 1) (Execution.ofStep (sqrtDisStep (α := α))) :=
  StateTransitionImpl.ofStep (D := disSpec α 1) SqrtDisState.Rep sqrtDisStep fun {S c} o hr _ => by
    cases o with
    | insert I =>
      obtain ⟨hcore, hEeq, _⟩ := sqrtDisInsertLocalWithCost_spec hr I
      have hcard : (insert I S).card ≤ S.card + 1 ∧ S.card ≤ (insert I S).card + 1 :=
        ⟨Finset.card_insert_le _ _, (Finset.card_le_card (Finset.subset_insert _ _)).trans
          (Nat.le_succ _)⟩
      exact ⟨rfl, (maybeRebuildEpochWithCost_spec hr hcore hEeq hcard).1⟩
    | delete I =>
      obtain ⟨hcore, hEeq, _⟩ := sqrtDisDeleteLocalWithCost_spec hr I
      have hcard : (S.erase I).card ≤ S.card + 1 ∧ S.card ≤ (S.erase I).card + 1 :=
        ⟨Finset.card_erase_le.trans (Nat.le_succ _), by
          by_cases h : I ∈ S
          · have := Finset.card_erase_add_one h; omega
          · rw [Finset.erase_eq_of_notMem h]; omega⟩
      exact ⟨rfl, (maybeRebuildEpochWithCost_spec hr hcore hEeq hcard).1⟩
    | query =>
      obtain ⟨hq, _⟩ := sqrtDisQueryWithCost_spec hr
      exact ⟨by simpa [sqrtDisStep, disSpec_stepFn_query, optISPlus_one_eq_optIS] using hq, hr⟩

/-- **Appendix A (`thm:sqrtlog`, `main.tex:1257-1262`)**: The concrete structure `sqrtDisImpl`
implements `disSpec α 1` with an `Amortized` certificate whose per-operation charge is
`O((√|S| + 1) * (log₂(|S| + 2) + 1))`. -/
theorem theorem_sqrtlog :
    Amortized (sqrtDisImpl (α := α)) id sqrtDisPotential sqrtDisCharge := by
  refine Amortized.ofFn fun {S c o a c' trace} hr _ he => ?_
  have hr' : SqrtDisState.Rep S c := hr
  have he' : sqrtDisStep c o = ⟨c', a, trace⟩ := he
  cases o with
  | insert I =>
    obtain ⟨hcore, hEeq, hloc_cost⟩ := sqrtDisInsertLocalWithCost_spec hr' I
    have hcard : (insert I S).card ≤ S.card + 1 ∧ S.card ≤ (insert I S).card + 1 :=
      ⟨Finset.card_insert_le I S, (Finset.card_le_card (Finset.subset_insert I S)).trans
        (Nat.le_succ _)⟩
    have hreb := (maybeRebuildEpochWithCost_spec hr' hcore hEeq hcard).2
    simp only [sqrtDisStep, StepResult.mk.injEq] at he'
    obtain ⟨rfl, _, rfl⟩ := he'
    have hstep : ((disSpec α 1).stepFn S (.insert I)).1 = insert I S := rfl
    rw [hstep]
    change (sqrtDisInsertLocalWithCost c I).2 +
        (maybeRebuildEpochWithCost (sqrtDisInsertLocalWithCost c I).1).2 +
        sqrtDisPotential (insert I S)
          (maybeRebuildEpochWithCost (sqrtDisInsertLocalWithCost c I).1).1 ≤
      sqrtDisCharge S (.insert I) + sqrtDisPotential S c
    unfold sqrtDisCharge
    nlinarith only [hloc_cost, hreb]
  | delete I =>
    obtain ⟨hcore, hEeq, hloc_cost⟩ := sqrtDisDeleteLocalWithCost_spec hr' I
    have hcard : (S.erase I).card ≤ S.card + 1 ∧ S.card ≤ (S.erase I).card + 1 :=
      ⟨Finset.card_erase_le.trans (Nat.le_succ _), by
        by_cases h : I ∈ S
        · have := Finset.card_erase_add_one h; omega
        · rw [Finset.erase_eq_of_notMem h]; omega⟩
    have hreb := (maybeRebuildEpochWithCost_spec hr' hcore hEeq hcard).2
    simp only [sqrtDisStep, StepResult.mk.injEq] at he'
    obtain ⟨rfl, _, rfl⟩ := he'
    have hstep : ((disSpec α 1).stepFn S (.delete I)).1 = S.erase I := rfl
    rw [hstep]
    change (sqrtDisDeleteLocalWithCost c I).2 +
        (maybeRebuildEpochWithCost (sqrtDisDeleteLocalWithCost c I).1).2 +
        sqrtDisPotential (S.erase I)
          (maybeRebuildEpochWithCost (sqrtDisDeleteLocalWithCost c I).1).1 ≤
      sqrtDisCharge S (.delete I) + sqrtDisPotential S c
    unfold sqrtDisCharge
    nlinarith only [hloc_cost, hreb]
  | query =>
    obtain ⟨_, hq_cost⟩ := sqrtDisQueryWithCost_spec hr'
    simp only [sqrtDisStep, StepResult.mk.injEq] at he'
    obtain ⟨rfl, _, rfl⟩ := he'
    have hstep : ((disSpec α 1).stepFn S .query).1 = S := rfl
    rw [hstep]
    change (sqrtDisQueryWithCost c).2 + sqrtDisPotential S c ≤
      sqrtDisCharge S .query + sqrtDisPotential S c
    unfold sqrtDisCharge
    nlinarith only [hq_cost]

/-- Adaptive-client corollary of `theorem_sqrtlog`: starting from `∅`, any valid adaptive client
`p` executes with exact answers and total tree-visit cost bounded by
`totalCost sqrtDisCharge ∅ (clientHistory ∅ p) + 420`. -/
theorem theorem_sqrtlog_client {β : Type} (p : (disSpec α 1).Client β)
    (hv : (disSpec α 1).ValidHistory ∅ ((disSpec α 1).clientHistory ∅ p)) :
    ∃ c' traces,
      Executes (Execution.ofStep (sqrtDisStep (α := α))) p SqrtDisState.empty
        ((disSpec α 1).clientResult ∅ p) c' traces ∧
      SqrtDisState.Rep ((disSpec α 1).clientState ∅ p) c' ∧
      total id traces ≤
        (disSpec α 1).totalCost sqrtDisCharge ∅ ((disSpec α 1).clientHistory ∅ p) + 420 := by
  obtain ⟨c', traces, hexec, hrep, hbound⟩ :=
    (theorem_sqrtlog (α := α)).exists_executes p SqrtDisState.rep_empty hv
  have hpot0 : sqrtDisPotential (∅ : Finset (Interval α)) SqrtDisState.empty = 420 := by
    unfold sqrtDisPotential
    rw [SqrtDisState.empty_epochN]
    have hd : epochDrift 1 (∅ : Finset (Interval α)).card = 1 := rfl
    have hl : Nat.log 2 6 = 2 := by decide
    rw [hd, hl]
  refine ⟨c', traces, hexec, hrep, ?_⟩
  omega

end DynamicUpdates

end Papers.arxiv_2203_14310

