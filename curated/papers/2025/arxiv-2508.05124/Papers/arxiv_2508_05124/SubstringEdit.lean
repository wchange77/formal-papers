module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Solon P. Pissis, "Text Indexing and Pattern
   Matching with Ephemeral Edits", arXiv:2508.05124, https://arxiv.org/abs/2508.05124. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_05124.BlockDeletion
public import Papers.arxiv_2508_05124.StringMatchingAutomaton

/-!
# Theorem 3: Pattern Matching with Ephemeral Substring Edits (`the:pm-edit`)

Las Vegas `O((c + 1) * (|T| + |P|))`-expected-time, `O(|T| + |P|)`-space data structure for
pattern matching with ephemeral substring edits (Section 4.3 of `arXiv:2508.05124`), supporting:

1. `applyEdit e` (insertion, block deletion, or substitution with `|e.midStr| ≤ ε`) in `O(1)`
   worst-case time;
2. `report` all `Occ` occurrences of `P` in `T' = e.apply T` in `O(ε^2 + Occ)` (`O(1 + Occ)` for
   constant `ε`) worst-case time via pairwise-disjoint Types 1–6 reporting;
3. `revert` to restore `T` in `O(1)` worst-case time.

Also exports the reusable pairwise-disjoint Types 1–6 reporting engine `reportTypes1to6` and
unescaped original-text reporter `reportOriginalCore` shared with Theorem 1 (`TextIndexing`).

## Main definitions

* `ValidPatInterval`, `reportOriginalCore`: reusable `O(1 + Occ)` unedited-text reporter.
* `reportTypes1to6`: reusable `O(ε^2 + Occ)` pairwise-disjoint Types 1–6 reporter.
* `SubstringEditIndex`, `SubstringEditState`, `substringEditExec`, `substringEditImpl`: concrete
  `StateTransitionImpl` over `ephemeralEditSpec`.

## Main results

* `reportOriginalCore_spec`, `reportTypes1to6_spec`: exact `ReportsOccurrences` and worst-case
  step bounds.
* `buildSubstringEditIndex_lasVegas_spec`: `O((c + 1) * (|T| + |P|))` Las Vegas expected
  preprocessing and `O(|T| + |P|)` space.
* `the_pm_edit`: full Theorem 3 of `arXiv:2508.05124` (`StateTransitionImpl` + `Bound`).
-/

public section

namespace Papers.arxiv_2508_05124

open Cslib
open Cslib.DataStructure
open Cslib.DataStructure.Dictionary
open Cslib.Algorithms.Lean.SuffixArray
open scoped ENNReal

/-! ## Shared Unedited-Text Reporter (`reportOriginalCore`) -/

/-- Exactness predicate for the contiguous suffix-array occurrence interval of a nonempty
pattern `P` in `SA(T)`. -/
@[expose] def ValidPatInterval (T P sa : Array ℕ) (patInterval : Option (ℕ × ℕ)) : Prop :=
  0 < P.size →
    match patInterval with
    | none => ∀ t < T.size, ¬IsOccurrence P.toList T.toList (sa.getD t 0)
    | some (lo, hi) =>
      lo ≤ hi ∧ hi < T.size ∧
      ∀ t < T.size, IsOccurrence P.toList T.toList (sa.getD t 0) ↔ lo ≤ t ∧ t ≤ hi

private def emitRangeNatCore : ℕ → ℕ → CostM (List ℕ)
  | 0, _ => CostM.charge 1 []
  | k + 1, cur => (emitRangeNatCore k (cur + 1)).bind fun out => CostM.charge 3 (cur :: out)

private def emitRangeSACore (sa : Array ℕ) : ℕ → ℕ → CostM (List ℕ)
  | 0, _ => CostM.charge 1 []
  | k + 1, r => (emitRangeSACore sa k (r + 1)).bind fun out => CostM.charge 3 (sa.getD r 0 :: out)

/-- Report all occurrences of `P` in the original text `T` from `SA(T)` and `patInterval` in
`O(1 + Occ)` worst-case steps. -/
def reportOriginalCore (n m : ℕ) (sa : Array ℕ) (patInterval : Option (ℕ × ℕ)) :
    CostM (List ℕ) :=
  if m = 0 then
    emitRangeNatCore (n + 1) 0
  else
    match patInterval with
    | none => CostM.charge 2 []
    | some (lo, hi) => emitRangeSACore sa (hi + 1 - lo) lo

private theorem emitRangeNatCore_spec :
    ∀ rem cur,
      (emitRangeNatCore rem cur).val = List.range' cur rem ∧
      (emitRangeNatCore rem cur).cost ≤ 3 * rem + 1 := by
  intro rem
  induction rem with
  | zero => intro cur; simp [emitRangeNatCore]
  | succ k ih =>
    intro cur
    simp only [emitRangeNatCore, CostM.val_bind, CostM.val_charge, CostM.cost_bind,
      CostM.cost_charge, List.range'_succ]
    obtain ⟨hv, hc⟩ := ih (cur + 1)
    exact ⟨by rw [hv], by omega⟩

private theorem emitRangeSACore_spec (sa : Array ℕ) :
    ∀ rem r,
      (emitRangeSACore sa rem r).val = (List.range' r rem).map (fun t => sa.getD t 0) ∧
      (emitRangeSACore sa rem r).cost ≤ 3 * rem + 1 := by
  intro rem
  induction rem with
  | zero => intro r; simp [emitRangeSACore]
  | succ k ih =>
    intro r
    simp only [emitRangeSACore, CostM.val_bind, CostM.val_charge, CostM.cost_bind,
      CostM.cost_charge, List.range'_succ, List.map_cons]
    obtain ⟨hv, hc⟩ := ih (r + 1)
    exact ⟨by rw [hv], by omega⟩

/-- Exactness and `O(1 + Occ)` worst-case step bound for `reportOriginalCore`. -/
theorem reportOriginalCore_spec {T P sa : Array ℕ} {patInterval : Option (ℕ × ℕ)}
    (hsa : IsSuffixArray T.toList sa.toList)
    (hpat : ValidPatInterval T P sa patInterval) :
    let res := reportOriginalCore T.size P.size sa patInterval
    ReportsOccurrences P.toList T.toList res.val ∧
    res.cost ≤ 3 * occCount P.toList T.toList + 4 := by
  have hsa_sz : sa.size = T.size := by simpa using hsa.length_eq
  unfold reportOriginalCore
  by_cases hm0 : P.size = 0
  · simp only [hm0, ↓reduceIte]
    have hPnil : P.toList = [] := List.eq_nil_of_length_eq_zero (by simpa using hm0)
    obtain ⟨hv, hc⟩ := emitRangeNatCore_spec (T.size + 1) 0
    have hrep : ReportsOccurrences P.toList T.toList (emitRangeNatCore (T.size + 1) 0).val := by
      rw [hv, hPnil]
      refine ⟨List.nodup_range', fun k => ?_⟩
      simp only [List.mem_range'_1, Nat.zero_add, isOccurrence_iff, List.length_nil,
        List.nil_prefix, and_true, Array.length_toList]
      omega
    have hlen1 := hrep.length_eq_occCount
    have hlen2 : (emitRangeNatCore (T.size + 1) 0).val.length = T.size + 1 := by
      rw [hv, List.length_range']
    exact ⟨hrep, by omega⟩
  · simp only [hm0, ↓reduceIte]
    have hPpos : 0 < P.size := Nat.pos_of_ne_zero hm0
    have hinv := hpat hPpos
    have hsa_get : ∀ r (hr : r < T.size),
        sa.getD r 0 = sa.toList[r]'(by simp; omega) := by
      intro r hr
      rw [Array.getElem_toList, Array.getD_eq_getD_getElem?,
        Array.getElem?_eq_getElem (by omega), Option.getD_some]
    cases patInterval with
    | none =>
      dsimp only at hinv ⊢
      simp only [CostM.val_charge, CostM.cost_charge]
      refine ⟨⟨List.nodup_nil, fun k => ⟨fun h => (by cases h), fun ho => ?_⟩⟩, by omega⟩
      have hk_lt : k < T.size := by
        have := ho.1; simp only [Array.length_toList] at this; omega
      obtain ⟨r, hr, hr_eq⟩ := hsa.exists_getElem_eq (by simpa using hk_lt)
      have hr' : r < T.size := by simpa [hsa_sz] using hr
      exact False.elim (hinv r hr' (by rw [hsa_get r hr', hr_eq]; exact ho))
    | some p =>
      rcases p with ⟨lo, hi⟩
      dsimp only at hinv ⊢
      obtain ⟨hlo_hi, hhi_lt, hiff⟩ := hinv
      obtain ⟨hv, hc⟩ := emitRangeSACore_spec sa (hi + 1 - lo) lo
      have hrep : ReportsOccurrences P.toList T.toList
          (emitRangeSACore sa (hi + 1 - lo) lo).val := by
        rw [hv]
        refine ⟨List.Nodup.map_on (fun r₁ hr₁ r₂ hr₂ heq => ?_) List.nodup_range', fun k => ?_⟩
        · simp only [List.mem_range'_1] at hr₁ hr₂
          rw [hsa_get r₁ (by omega), hsa_get r₂ (by omega)] at heq
          exact (hsa.getElem_eq_getElem_iff (by simp; omega) (by simp; omega)).mp heq
        · simp only [List.mem_map, List.mem_range'_1]
          constructor
          · rintro ⟨r, ⟨h1, h2⟩, rfl⟩
            exact (hiff r (by omega)).mpr ⟨h1, by omega⟩
          · intro ho
            have hk_lt : k < T.size := by
              have := ho.1; simp only [Array.length_toList] at this; omega
            obtain ⟨r, hr, hr_eq⟩ := hsa.exists_getElem_eq (by simpa using hk_lt)
            have hr' : r < T.size := by simpa [hsa_sz] using hr
            have hget : sa.getD r 0 = k := by rw [hsa_get r hr']; exact hr_eq
            obtain ⟨h1, h2⟩ := (hiff r hr').mp (by rwa [hget])
            exact ⟨r, ⟨h1, by omega⟩, hget⟩
      have hlen1 := hrep.length_eq_occCount
      have hlen2 : (emitRangeSACore sa (hi + 1 - lo) lo).val.length = hi + 1 - lo := by
        rw [hv, List.length_map, List.length_range']
      exact ⟨hrep, by omega⟩

/-! ## Type 6 Naive Scan Within `S` (`O(|S|^2)` Steps, Independent of `|T|` and `|P|`) -/

private def checkArrPrefixList (P : Array ℕ) (i : ℕ) : List ℕ → CostM Bool
  | [] => CostM.charge 1 (decide (P.size ≤ i))
  | c :: rest =>
    if h : i < P.size then
      if P[i]'h = c then
        (checkArrPrefixList P (i + 1) rest).bind fun ok => CostM.charge 2 ok
      else CostM.charge 2 false
    else CostM.charge 1 true

private theorem checkArrPrefixList_spec (P : Array ℕ) :
    ∀ (W : List ℕ) (i : ℕ),
      ((checkArrPrefixList P i W).val = true ↔ P.toList.drop i <+: W) ∧
      (checkArrPrefixList P i W).cost ≤ 2 * W.length + 1 := by
  intro W
  induction W with
  | nil =>
    intro i
    simp only [checkArrPrefixList, CostM.val_charge, CostM.cost_charge, List.length_nil,
      decide_eq_true_eq, List.prefix_nil, List.drop_eq_nil_iff, Array.length_toList]
    exact ⟨trivial, by omega⟩
  | cons c rest ih =>
    intro i
    unfold checkArrPrefixList
    by_cases hi : i < P.size
    · simp only [hi, ↓reduceDIte]
      have hdrop : P.toList.drop i = P[i]'hi :: P.toList.drop (i + 1) := by
        rw [List.drop_eq_getElem_cons (by simpa using hi), Array.getElem_toList]
      by_cases hch : P[i]'hi = c
      · simp only [hch, ↓reduceIte, CostM.val_bind, CostM.val_charge, CostM.cost_bind,
          CostM.cost_charge, List.length_cons]
        obtain ⟨hiff, hcost⟩ := ih (i + 1)
        rw [hdrop, hch, List.cons_prefix_cons]
        exact ⟨by simpa using hiff, by omega⟩
      · simp only [hch, ↓reduceIte, CostM.val_charge, CostM.cost_charge, List.length_cons]
        rw [hdrop, List.cons_prefix_cons]
        exact ⟨by simp [hch], by omega⟩
    · simp only [hi, ↓reduceDIte, CostM.val_charge, CostM.cost_charge, List.length_cons]
      have hnil : P.toList.drop i = [] := List.drop_eq_nil_of_le (by simp; omega)
      rw [hnil]
      exact ⟨by simp, by omega⟩

private def scanType6Loop (P : Array ℕ) (L k : ℕ) : List ℕ → CostM (List ℕ)
  | [] => CostM.charge 1 []
  | c :: rest =>
    (checkArrPrefixList P 0 (c :: rest)).bind fun ok =>
      (scanType6Loop P L (k + 1) rest).bind fun tl =>
        CostM.charge 3 (if ok then (L + k) :: tl else tl)

private theorem scanType6Loop_spec (P : Array ℕ) (L : ℕ) (hPpos : 0 < P.size) :
    ∀ (W : List ℕ) (k : ℕ),
      let res := scanType6Loop P L k W
      res.val.Pairwise (· < ·) ∧
      (∀ x, x ∈ res.val ↔ ∃ j, x = L + k + j ∧ IsOccurrence P.toList W j) ∧
      res.cost ≤ W.length * W.length + 5 * W.length + 2 := by
  intro W
  induction W with
  | nil =>
    intro k
    simp only [scanType6Loop, CostM.val_charge, CostM.cost_charge, List.length_nil]
    refine ⟨List.Pairwise.nil, fun x => ?_, by omega⟩
    simp only [List.not_mem_nil, false_iff, not_exists, not_and]
    intro j _ ho
    have := ho.1
    simp only [List.length_nil, Array.length_toList] at this
    omega
  | cons c rest ih =>
    intro k
    unfold scanType6Loop
    simp only [CostM.val_bind, CostM.val_charge, CostM.cost_bind, CostM.cost_charge,
      List.length_cons]
    obtain ⟨hck_iff, hck_cost⟩ := checkArrPrefixList_spec P (c :: rest) 0
    rw [List.drop_zero] at hck_iff
    obtain ⟨htl_pw, htl_mem, htl_cost⟩ := ih (k + 1)
    have hocc0 : IsOccurrence P.toList (c :: rest) 0 ↔ P.toList <+: c :: rest := by
      rw [isOccurrence_iff, List.drop_zero]
      exact ⟨fun h => h.2, fun hp => ⟨by simpa using hp.length_le, hp⟩⟩
    have hocc_succ : ∀ j, IsOccurrence P.toList (c :: rest) (j + 1) ↔
        IsOccurrence P.toList rest j := by
      intro j
      simp only [isOccurrence_iff, List.length_cons, List.drop_succ_cons]
      exact ⟨fun ⟨h1, h2⟩ => ⟨by omega, h2⟩, fun ⟨h1, h2⟩ => ⟨by omega, h2⟩⟩
    have hsq : (rest.length + 1) * (rest.length + 1) + 5 * (rest.length + 1) + 2 =
        (rest.length * rest.length + 5 * rest.length + 2) + (2 * rest.length + 6) := by ring
    have hcost : (checkArrPrefixList P 0 (c :: rest)).cost +
        ((scanType6Loop P L (k + 1) rest).cost + 3) ≤
        (rest.length + 1) * (rest.length + 1) + 5 * (rest.length + 1) + 2 := by
      simp only [List.length_cons] at hck_cost
      omega
    cases hok : (checkArrPrefixList P 0 (c :: rest)).val with
    | true =>
      simp only [↓reduceIte]
      have h0 : IsOccurrence P.toList (c :: rest) 0 := hocc0.mpr (hck_iff.mp hok)
      refine ⟨List.pairwise_cons.mpr ⟨fun y hy => ?_, htl_pw⟩, fun x => ?_, hcost⟩
      · obtain ⟨j, rfl, _⟩ := (htl_mem y).mp hy; omega
      · simp only [List.mem_cons, htl_mem]
        constructor
        · rintro (rfl | ⟨j, rfl, ho⟩)
          · exact ⟨0, by omega, h0⟩
          · exact ⟨j + 1, by omega, (hocc_succ j).mpr ho⟩
        · rintro ⟨j, rfl, ho⟩
          cases j with
          | zero => exact Or.inl (by omega)
          | succ j' => exact Or.inr ⟨j', by omega, (hocc_succ j').mp ho⟩
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      have hno0 : ¬IsOccurrence P.toList (c :: rest) 0 := fun ho => by
        have := hck_iff.mpr (hocc0.mp ho); rw [hok] at this; cases this
      refine ⟨htl_pw, fun x => ?_, hcost⟩
      rw [htl_mem]
      constructor
      · rintro ⟨j, rfl, ho⟩
        exact ⟨j + 1, by omega, (hocc_succ j).mpr ho⟩
      · rintro ⟨j, rfl, ho⟩
        cases j with
        | zero => exact absurd ho hno0
        | succ j' => exact ⟨j', by omega, (hocc_succ j').mp ho⟩

/-! ## Shared Pairwise-Disjoint Types 1–6 Reporter (`reportTypes1to6`) -/

private def reportType1M (m : ℕ) (sa : Array ℕ) (rmq : RMQIndex)
    (patInterval : Option (ℕ × ℕ)) (L : ℕ) : CostM (List ℕ) :=
  if m ≤ L then
    match patInterval with
    | none => CostM.charge 1 []
    | some (lo, hi) =>
      (reportLe rmq lo hi (L - m)).bind fun ranks => mapCost (fun r => sa.getD r 0) ranks
  else CostM.charge 1 []

private def reportType2M (sa : Array ℕ) (rmaxq : RMaxQIndex)
    (patInterval : Option (ℕ × ℕ)) (L R sLen : ℕ) : CostM (List ℕ) :=
  match patInterval with
  | none => CostM.charge 1 []
  | some (lo, hi) =>
    (reportGe rmaxq lo hi R).bind fun ranks =>
      mapCost (fun r => sa.getD r 0 - R + L + sLen) ranks

private def reportType3M (P : Array ℕ) (psq : PrefixSuffixIndex ℕ)
    (L a : ℕ) (S : List ℕ) : CostM (List ℕ) :=
  if 1 ≤ a ∧ 1 ≤ S.length ∧ P.size ≤ a + S.length then
    (naiveLongestSuffix P S).bind fun b3 =>
      (queryPrefixSuffix psq a b3).bind fun ap =>
        let ap3 := ap.restrictRange (a + 1 - P.size) (min (a - 1) (a + S.length - P.size))
        emitShiftedAP (L - a) ap3
  else CostM.charge 1 []

private def reportType4M (P : Array ℕ) (psq : PrefixSuffixIndex ℕ)
    (L b : ℕ) (S : List ℕ) : CostM (List ℕ) :=
  if 1 ≤ S.length then
    (naiveLongestPrefix P S).bind fun a4 =>
      if 1 ≤ a4 then
        (queryPrefixSuffix psq a4 b).bind fun ap =>
          let ap4 := ap.restrictRange (a4 + 1 - P.size) (a4 - 1)
          emitShiftedAP (L + (S.length - a4)) ap4
      else CostM.charge 1 []
  else CostM.charge 1 []

private def reportType5M (m : ℕ) (psq : PrefixSuffixIndex ℕ)
    (L sLen a b5 : ℕ) : CostM (List ℕ) :=
  if 1 ≤ a then
    (queryPrefixSuffix psq a b5).bind fun ap =>
      let ap5 := ap.restrictRange (a + sLen + 1 - m) (a - 1)
      emitShiftedAP (L - a) ap5
  else CostM.charge 1 []

private def reportType6M (P : Array ℕ) (L : ℕ) (S : List ℕ) : CostM (List ℕ) :=
  if P.size ≤ S.length then scanType6Loop P L 0 S else CostM.charge 1 []

/-- Pairwise-disjoint Types 1–6 occurrence reporter for an edited text
`T' = T.take L ++ S ++ T.drop R` (`0 ≤ L ≤ R ≤ n`), given `SA(T)`, `RmQ(SA)`, `RMQ(SA)`,
`patInterval`, `PrefSuf(P)`, and the three boundary matching lengths `a`, `b`, `b5`.
Shared by both Theorem 3 (`SubstringEdit`) and Theorem 1 (`TextIndexing`). -/
def reportTypes1to6 (n : ℕ) (P sa : Array ℕ) (rmq : RMQIndex) (rmaxq : RMaxQIndex)
    (patInterval : Option (ℕ × ℕ)) (psq : PrefixSuffixIndex ℕ)
    (L R : ℕ) (S : List ℕ) (a b b5 : ℕ) : CostM (List ℕ) :=
  if P.size = 0 then
    emitRangeNatCore (L + S.length + (n - R) + 1) 0
  else
    (reportType1M P.size sa rmq patInterval L).bind fun t1 =>
      (reportType2M sa rmaxq patInterval L R S.length).bind fun t2 =>
        (reportType3M P psq L a S).bind fun t3 =>
          (reportType4M P psq L b S).bind fun t4 =>
            (reportType5M P.size psq L S.length a b5).bind fun t5 =>
              (reportType6M P L S).bind fun t6 =>
                (appendCost t5 t6).bind fun l56 =>
                  (appendCost t4 l56).bind fun l46 =>
                    (appendCost t3 l46).bind fun l36 =>
                      (appendCost t2 l36).bind fun l26 =>
                        (appendCost t1 l26).bind fun out =>
                          CostM.charge 8 out

private theorem reportType1_helper {T P sa : Array ℕ} {rmq : RMQIndex}
    {patInterval : Option (ℕ × ℕ)} {L R : ℕ} {S : List ℕ}
    (hsa : IsSuffixArray T.toList sa.toList)
    (hrmq : rmq.Valid sa)
    (hpat : ValidPatInterval T P sa patInterval)
    (hPpos : 0 < P.size) (hLR : L ≤ R) (hRn : R ≤ T.size) :
    let T' := T.toList.take L ++ S ++ T.toList.drop R
    let t1M := reportType1M P.size sa rmq patInterval L
    t1M.val.Nodup ∧
    (∀ k, k ∈ t1M.val ↔ IsOccurrence P.toList T' k ∧ k + P.size ≤ L) ∧
    t1M.cost ≤ 62 * t1M.val.length + 31 := by
  have hsa_sz : sa.size = T.size := by simpa using hsa.length_eq
  have hLlen : (T.toList.take L).length = L := by rw [List.length_take, T.length_toList]; omega
  have hocc_T : ∀ k, k + P.size ≤ L →
      (IsOccurrence P.toList (T.toList.take L ++ S ++ T.toList.drop R) k ↔
        IsOccurrence P.toList T.toList k) := by
    intro k hk
    rw [isOccurrence_type1_iff (by rw [hLlen, P.length_toList]; exact hk)]
    simp only [isOccurrence_iff_extract, hLlen, P.length_toList, T.length_toList]
    have hsub : ((T.toList.take L).drop k).take P.size = (T.toList.drop k).take P.size := by
      rw [List.drop_take, List.take_take, Nat.min_eq_left (by omega)]
    rw [hsub]
    exact ⟨fun ⟨_, h⟩ => ⟨by omega, h⟩, fun ⟨_, h⟩ => ⟨hk, h⟩⟩
  have hsa_get : ∀ r (hr : r < T.size), sa.getD r 0 = sa.toList[r]'(by simp; omega) := by
    intro r hr
    rw [Array.getElem_toList, Array.getD_eq_getD_getElem?,
      Array.getElem?_eq_getElem (by omega), Option.getD_some]
  dsimp only; unfold reportType1M
  by_cases hLm : P.size ≤ L
  · have hinv := hpat hPpos
    cases patInterval with
    | none =>
      dsimp only at hinv ⊢
      simp only [hLm, ↓reduceIte, CostM.val_charge, CostM.cost_charge, List.length_nil]
      refine ⟨List.nodup_nil, fun k => ⟨fun h => (by cases h), fun ⟨ho, hk⟩ => ?_⟩, by omega⟩
      have hoT := (hocc_T k hk).mp ho
      obtain ⟨r, hr, hr_eq⟩ := hsa.exists_getElem_eq (i := k) (by simp; omega)
      have hr' : r < T.size := by simpa [hsa_sz] using hr
      exact False.elim (hinv r hr' (by rw [hsa_get r hr', hr_eq]; exact hoT))
    | some p =>
      rcases p with ⟨lo, hi⟩
      dsimp only at hinv ⊢
      obtain ⟨hlo_hi, hhi_lt, hiff⟩ := hinv
      simp only [hLm, ↓reduceIte, CostM.val_bind, CostM.cost_bind]
      obtain ⟨hr_pw, hr_mem, hr_cost⟩ := reportLe_spec hrmq lo hi (L - P.size)
      set ranks := (reportLe rmq lo hi (L - P.size)).val
      obtain ⟨hm_val, hm_cost⟩ := mapCost_spec (fun r => sa.getD r 0) ranks
      rw [hm_val]
      refine ⟨?_, fun k => ?_, by simp only [List.length_map]; omega⟩
      · refine List.Nodup.map_on (fun r₁ hr₁ r₂ hr₂ heq => ?_)
          (hr_pw.imp fun h => Nat.ne_of_lt h)
        obtain ⟨h1, _, _, _⟩ := (hr_mem r₁).mp hr₁
        obtain ⟨h2, _, _, _⟩ := (hr_mem r₂).mp hr₂
        rw [hsa_get r₁ (by omega), hsa_get r₂ (by omega)] at heq
        exact (hsa.getElem_eq_getElem_iff (by simp; omega) (by simp; omega)).mp heq
      · simp only [List.mem_map, hr_mem]
        constructor
        · rintro ⟨r, ⟨hr_sz, h1, h2, hle_sa⟩, rfl⟩
          have he1 : sa.getD r 0 = sa[r]'hr_sz := by
            rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hr_sz, Option.getD_some]
          have hoT := (hiff r (by omega)).mpr ⟨h1, h2⟩
          exact ⟨(hocc_T _ (by omega)).mpr hoT, by omega⟩
        · rintro ⟨ho, hk⟩
          have hoT := (hocc_T k hk).mp ho
          obtain ⟨r, hr, hr_eq⟩ := hsa.exists_getElem_eq (i := k) (by simp; omega)
          have hr' : r < sa.size := by simpa using hr
          have hget : sa.getD r 0 = k := by rw [hsa_get r (by omega)]; exact hr_eq
          obtain ⟨h1, h2⟩ := (hiff r (by omega)).mp (by rwa [hget])
          have he1 : sa[r]'hr' = k := by simpa [Array.getElem_toList] using hr_eq
          exact ⟨r, ⟨hr', h1, h2, by omega⟩, hget⟩
  · simp only [hLm, ↓reduceIte, CostM.val_charge, CostM.cost_charge, List.length_nil]
    exact ⟨List.nodup_nil, fun k => ⟨fun h => (by cases h), fun ⟨_, hk⟩ => by omega⟩, by omega⟩

private theorem reportType2_helper {T P sa : Array ℕ} {rmaxq : RMaxQIndex}
    {patInterval : Option (ℕ × ℕ)} {L R : ℕ} {S : List ℕ}
    (hsa : IsSuffixArray T.toList sa.toList)
    (hrmax : rmaxq.Valid sa)
    (hpat : ValidPatInterval T P sa patInterval)
    (hPpos : 0 < P.size) (hLR : L ≤ R) (hRn : R ≤ T.size) :
    let T' := T.toList.take L ++ S ++ T.toList.drop R
    let t2M := reportType2M sa rmaxq patInterval L R S.length
    t2M.val.Nodup ∧
    (∀ k, k ∈ t2M.val ↔ IsOccurrence P.toList T' k ∧ L + S.length ≤ k) ∧
    t2M.cost ≤ 62 * t2M.val.length + 33 := by
  have hsa_sz : sa.size = T.size := by simpa using hsa.length_eq
  have hLlen : (T.toList.take L).length = L := by rw [List.length_take, T.length_toList]; omega
  have hocc_T : ∀ k, L + S.length ≤ k →
      (IsOccurrence P.toList (T.toList.take L ++ S ++ T.toList.drop R) k ↔
        IsOccurrence P.toList T.toList (k - (L + S.length) + R)) := by
    intro k hk
    rw [isOccurrence_type2_iff (by rw [hLlen]; exact hk), hLlen]
    simp only [isOccurrence_iff, List.length_drop, List.drop_drop, T.length_toList, P.length_toList,
      Nat.add_comm R]
    exact ⟨fun ⟨h1, h2⟩ => ⟨by omega, h2⟩, fun ⟨h1, h2⟩ => ⟨by omega, h2⟩⟩
  have hsa_get : ∀ r (hr : r < T.size), sa.getD r 0 = sa.toList[r]'(by simp; omega) := by
    intro r hr
    rw [Array.getElem_toList, Array.getD_eq_getD_getElem?,
      Array.getElem?_eq_getElem (by omega), Option.getD_some]
  dsimp only; unfold reportType2M
  have hinv := hpat hPpos
  cases patInterval with
  | none =>
    dsimp only at hinv ⊢
    simp only [CostM.val_charge, CostM.cost_charge, List.length_nil]
    refine ⟨List.nodup_nil, fun k => ⟨fun h => (by cases h), fun ⟨ho, hk⟩ => ?_⟩, by omega⟩
    have hoT := (hocc_T k hk).mp ho
    have hlt : k - (L + S.length) + R < T.size := by
      have := hoT.1; simp only [Array.length_toList] at this; omega
    obtain ⟨r, hr, hr_eq⟩ :=
      hsa.exists_getElem_eq (i := k - (L + S.length) + R) (by simpa using hlt)
    have hr' : r < T.size := by simpa [hsa_sz] using hr
    exact False.elim (hinv r hr' (by rw [hsa_get r hr', hr_eq]; exact hoT))
  | some p =>
    rcases p with ⟨lo, hi⟩
    dsimp only at hinv ⊢
    obtain ⟨hlo_hi, hhi_lt, hiff⟩ := hinv
    simp only [CostM.val_bind, CostM.cost_bind]
    obtain ⟨hr_pw, hr_mem, hr_cost⟩ := reportGe_spec hrmax lo hi R
    set ranks := (reportGe rmaxq lo hi R).val
    obtain ⟨hm_val, hm_cost⟩ := mapCost_spec (fun r => sa.getD r 0 - R + L + S.length) ranks
    rw [hm_val]
    refine ⟨?_, fun k => ?_, by simp only [List.length_map]; omega⟩
    · refine List.Nodup.map_on (fun r₁ hr₁ r₂ hr₂ heq => ?_)
        (hr_pw.imp fun h => Nat.ne_of_lt h)
      obtain ⟨h1, _, _, hge1⟩ := (hr_mem r₁).mp hr₁
      obtain ⟨h2, _, _, hge2⟩ := (hr_mem r₂).mp hr₂
      have e1 : sa.getD r₁ 0 = sa[r₁]'h1 := by
        rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem h1, Option.getD_some]
      have e2 : sa.getD r₂ 0 = sa[r₂]'h2 := by
        rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem h2, Option.getD_some]
      have hraw : sa.getD r₁ 0 = sa.getD r₂ 0 := by omega
      rw [hsa_get r₁ (by omega), hsa_get r₂ (by omega)] at hraw
      exact (hsa.getElem_eq_getElem_iff (by simp; omega) (by simp; omega)).mp hraw
    · simp only [List.mem_map, hr_mem]
      constructor
      · rintro ⟨r, ⟨hr_sz, h1, h2, hge_sa⟩, rfl⟩
        have he1 : sa.getD r 0 = sa[r]'hr_sz := by
          rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hr_sz, Option.getD_some]
        have hoT := (hiff r (by omega)).mpr ⟨h1, h2⟩
        have hpos_ge : L + S.length ≤ sa.getD r 0 - R + L + S.length := by omega
        refine ⟨(hocc_T _ hpos_ge).mpr ?_, hpos_ge⟩
        have hidx : sa.getD r 0 - R + L + S.length - (L + S.length) + R = sa.getD r 0 := by omega
        rwa [hidx]
      · rintro ⟨ho, hk⟩
        have hoT := (hocc_T k hk).mp ho
        have hlt : k - (L + S.length) + R < T.size := by
          have := hoT.1; simp only [Array.length_toList] at this; omega
        obtain ⟨r, hr, hr_eq⟩ :=
          hsa.exists_getElem_eq (i := k - (L + S.length) + R) (by simpa using hlt)
        have hr' : r < sa.size := by simpa using hr
        have hget : sa.getD r 0 = k - (L + S.length) + R := by
          rw [hsa_get r (by omega)]; exact hr_eq
        obtain ⟨h1, h2⟩ := (hiff r (by omega)).mp (by rwa [hget])
        have he1 : sa[r]'hr' = k - (L + S.length) + R := by
          simpa [Array.getElem_toList] using hr_eq
        exact ⟨r, ⟨hr', h1, h2, by omega⟩, by omega⟩

private theorem reportType3_helper {T P : Array ℕ} {psq : PrefixSuffixIndex ℕ}
    {L R a : ℕ} {S : List ℕ}
    (hpsq : psq = (buildPrefixSuffix P.toList).val)
    (hLR : L ≤ R) (hRn : R ≤ T.size)
    (ha : a = longestPrefixEndingAt P.toList (T.toList.take L)) :
    let T' := T.toList.take L ++ S ++ T.toList.drop R
    let t3M := reportType3M P psq L a S
    t3M.val.Nodup ∧
    (∀ k, k ∈ t3M.val ↔
      IsOccurrence P.toList T' k ∧ k < L ∧ L < k + P.size ∧ k + P.size ≤ L + S.length) ∧
    t3M.cost ≤ 3 * t3M.val.length + 4 * S.length * S.length + 6 * S.length + 42 := by
  have hLlen : (T.toList.take L).length = L := by rw [List.length_take, T.length_toList]; omega
  have ha_le_m : a ≤ P.size := by
    rw [ha]; simpa using longestPrefixEndingAt_le_length P.toList (T.toList.take L)
  have ha_le_L : a ≤ L := by
    rw [ha]; simpa [hLlen] using longestPrefixEndingAt_le_right P.toList (T.toList.take L)
  have hbridge : ∀ k, k < L → L < k + P.size → k + P.size ≤ L + S.length →
      (IsOccurrence P.toList (T.toList.take L ++ S ++ T.toList.drop R) k ↔
        L - a ≤ k ∧
        IsOccurrence P.toList
          (P.toList.take a ++ P.toList.drop (P.size - longestSuffixStartingAt P.toList S))
          (k - (L - a))) := by
    intro k hkL hLk hkLS
    rw [isOccurrence_type3_iff (by rw [hLlen, P.length_toList]; exact hkLS)]
    have hb := isOccurrence_boundary_iff_prefixSuffix P.toList (T.toList.take L) S (pos := k)
      (by rw [hLlen]; exact Nat.le_of_lt hkL)
      (by rw [hLlen, P.length_toList]; exact Nat.le_of_lt hLk)
    simpa only [hLlen, ← ha, Array.length_toList] using hb
  dsimp only; unfold reportType3M
  by_cases hcond : 1 ≤ a ∧ 1 ≤ S.length ∧ P.size ≤ a + S.length
  · simp only [hcond, and_self, ↓reduceIte, CostM.val_bind, CostM.cost_bind]
    obtain ⟨hb3_val, hb3_cost⟩ := naiveLongestSuffix_spec P S
    set b3 := (naiveLongestSuffix P S).val
    have hb3_le_m : b3 ≤ P.toList.length := by
      rw [hb3_val]; exact longestSuffixStartingAt_le_length P.toList S
    obtain ⟨hap_cost, hap_step, hap_rep⟩ :=
      (the_PSQ P.toList).2.2 a b3 (by simpa using ha_le_m) hb3_le_m
    rw [← hpsq] at hap_cost hap_step hap_rep
    set ap := (queryPrefixSuffix psq a b3).val
    set loOff := a + 1 - P.size
    set hiOff := min (a - 1) (a + S.length - P.size)
    set ap3 := ap.restrictRange loOff hiOff
    obtain ⟨hemit_val, hemit_cost⟩ := emitShiftedAP_spec (L - a) ap3
    rw [hemit_val]
    have hap3_step := ArithProg.restrictRange_step_valid hap_step loOff hiOff
    refine ⟨List.Nodup.map_on (fun x _ y _ h => by omega) (ArithProg.nodup_toList hap3_step),
      fun k => ?_, ?_⟩
    · simp only [List.mem_map, ap3, ArithProg.mem_restrictRange_iff hap_step, hap_rep.2]
      constructor
      · rintro ⟨off, ⟨ho_ps, hlo, hhi⟩, rfl⟩
        have hkL : L - a + off < L := by dsimp only [hiOff] at hhi; omega
        have hLk : L < L - a + off + P.size := by dsimp only [loOff] at hlo; omega
        have hkLS : L - a + off + P.size ≤ L + S.length := by dsimp only [hiOff] at hhi; omega
        refine ⟨(hbridge _ hkL hLk hkLS).mpr ⟨by omega, ?_⟩, hkL, hLk, hkLS⟩
        have hsub : L - a + off - (L - a) = off := by omega
        rw [hsub, ← hb3_val]; simpa only [Array.length_toList] using ho_ps
      · rintro ⟨ho, hkL, hLk, hkLS⟩
        obtain ⟨hLa_k, ho_ps⟩ := (hbridge k hkL hLk hkLS).mp ho
        refine ⟨k - (L - a), ⟨?_, by dsimp only [loOff]; omega, by dsimp only [hiOff]; omega⟩,
          by omega⟩
        rw [hb3_val]; simpa only [Array.length_toList] using ho_ps
    · have hlen : (ap3.toList.map (fun x => L - a + x)).length = ap3.count := by
        rw [List.length_map, ArithProg.length_toList]
      dsimp only [b3, ap, loOff, hiOff, ap3] at hap_cost hemit_cost hlen ⊢
      omega
  · simp only [hcond, ↓reduceIte, CostM.val_charge, CostM.cost_charge, List.length_nil]
    refine ⟨List.nodup_nil, fun k => ⟨fun h => (by cases h), fun ⟨ho, hkL, hLk, hkLS⟩ => ?_⟩,
      by omega⟩
    have h1 := ((hbridge k hkL hLk hkLS).mp ho).1
    omega

private theorem reportType4_helper {T P : Array ℕ} {psq : PrefixSuffixIndex ℕ}
    {L R b : ℕ} {S : List ℕ}
    (hpsq : psq = (buildPrefixSuffix P.toList).val)
    (hLR : L ≤ R) (hRn : R ≤ T.size)
    (hb : b = longestSuffixStartingAt P.toList (T.toList.drop R)) :
    let T' := T.toList.take L ++ S ++ T.toList.drop R
    let t4M := reportType4M P psq L b S
    t4M.val.Nodup ∧
    (∀ k, k ∈ t4M.val ↔
      IsOccurrence P.toList T' k ∧ L ≤ k ∧ k < L + S.length ∧ L + S.length < k + P.size) ∧
    t4M.cost ≤ 3 * t4M.val.length + 4 * S.length * S.length + 6 * S.length + 42 := by
  have hLlen : (T.toList.take L).length = L := by rw [List.length_take, T.length_toList]; omega
  have hb_le_m : b ≤ P.toList.length := by
    rw [hb]; exact longestSuffixStartingAt_le_length P.toList (T.toList.drop R)
  have hbridge : ∀ k, L ≤ k → k < L + S.length → L + S.length < k + P.size →
      (IsOccurrence P.toList (T.toList.take L ++ S ++ T.toList.drop R) k ↔
        S.length - longestPrefixEndingAt P.toList S ≤ k - L ∧
        IsOccurrence P.toList
          (P.toList.take (longestPrefixEndingAt P.toList S) ++ P.toList.drop (P.size - b))
          (k - L - (S.length - longestPrefixEndingAt P.toList S))) := by
    intro k hLk hkLS hLSk
    rw [isOccurrence_type4_iff (by rw [hLlen]; exact hLk), hLlen]
    have h4 := isOccurrence_boundary_iff_prefixSuffix P.toList S (T.toList.drop R) (pos := k - L)
      (by omega) (by rw [P.length_toList]; omega)
    simpa only [← hb, Array.length_toList] using h4
  dsimp only; unfold reportType4M
  by_cases hS : 1 ≤ S.length
  · simp only [hS, ↓reduceIte, CostM.val_bind, CostM.cost_bind]
    obtain ⟨ha4_val, ha4_cost⟩ := naiveLongestPrefix_spec P S
    set a4 := (naiveLongestPrefix P S).val
    have ha4_le_m : a4 ≤ P.toList.length := by
      rw [ha4_val]; exact longestPrefixEndingAt_le_length P.toList S
    have ha4_le_S : a4 ≤ S.length := by
      rw [ha4_val]; exact longestPrefixEndingAt_le_right P.toList S
    by_cases ha4_pos : 1 ≤ a4
    · simp only [ha4_pos, ↓reduceIte, CostM.val_bind, CostM.cost_bind]
      obtain ⟨hap_cost, hap_step, hap_rep⟩ := (the_PSQ P.toList).2.2 a4 b ha4_le_m hb_le_m
      rw [← hpsq] at hap_cost hap_step hap_rep
      set ap := (queryPrefixSuffix psq a4 b).val
      set loOff := a4 + 1 - P.size
      set hiOff := a4 - 1
      set ap4 := ap.restrictRange loOff hiOff
      obtain ⟨hemit_val, hemit_cost⟩ := emitShiftedAP_spec (L + (S.length - a4)) ap4
      rw [hemit_val]
      have hap4_step := ArithProg.restrictRange_step_valid hap_step loOff hiOff
      refine ⟨List.Nodup.map_on (fun x _ y _ h => by omega) (ArithProg.nodup_toList hap4_step),
        fun k => ?_, ?_⟩
      · simp only [List.mem_map, ap4, ArithProg.mem_restrictRange_iff hap_step, hap_rep.2]
        constructor
        · rintro ⟨off, ⟨ho_ps, hlo, hhi⟩, rfl⟩
          have hLk : L ≤ L + (S.length - a4) + off := by omega
          have hkLS : L + (S.length - a4) + off < L + S.length := by
            dsimp only [hiOff] at hhi; omega
          have hLSk : L + S.length < L + (S.length - a4) + off + P.size := by
            dsimp only [loOff] at hlo; omega
          refine ⟨(hbridge _ hLk hkLS hLSk).mpr ⟨by omega, ?_⟩, hLk, hkLS, hLSk⟩
          have hsub : L + (S.length - a4) + off - L - (S.length - a4) = off := by omega
          rw [← ha4_val, hsub]; simpa only [Array.length_toList] using ho_ps
        · rintro ⟨ho, hLk, hkLS, hLSk⟩
          obtain ⟨hsa_k, ho_ps⟩ := (hbridge k hLk hkLS hLSk).mp ho
          rw [← ha4_val] at hsa_k ho_ps
          refine ⟨k - L - (S.length - a4),
            ⟨by simpa only [Array.length_toList] using ho_ps, by dsimp only [loOff]; omega,
              by dsimp only [hiOff]; omega⟩, by omega⟩
      · have hlen : (ap4.toList.map (fun x => L + (S.length - a4) + x)).length = ap4.count := by
          rw [List.length_map, ArithProg.length_toList]
        dsimp only [a4, ap, loOff, hiOff, ap4] at hap_cost hemit_cost hlen ⊢
        omega
    · simp only [ha4_pos, ↓reduceIte, CostM.val_charge, CostM.cost_charge, List.length_nil]
      refine ⟨List.nodup_nil,
        fun k => ⟨fun h => (by cases h), fun ⟨ho, hLk, hkLS, hLSk⟩ => ?_⟩, by omega⟩
      have h1 := ((hbridge k hLk hkLS hLSk).mp ho).1
      rw [← ha4_val] at h1
      omega
  · simp only [hS, ↓reduceIte, CostM.val_charge, CostM.cost_charge, List.length_nil]
    exact ⟨List.nodup_nil,
      fun k => ⟨fun h => (by cases h), fun ⟨_, hLk, hkLS, _⟩ => by omega⟩, by omega⟩

private theorem reportType5_helper {T P : Array ℕ} {psq : PrefixSuffixIndex ℕ}
    {L R a b5 : ℕ} {S : List ℕ}
    (hpsq : psq = (buildPrefixSuffix P.toList).val)
    (hLR : L ≤ R) (hRn : R ≤ T.size)
    (ha : a = longestPrefixEndingAt P.toList (T.toList.take L))
    (hb5 : b5 = longestSuffixStartingAt P.toList (S ++ T.toList.drop R)) :
    let T' := T.toList.take L ++ S ++ T.toList.drop R
    let t5M := reportType5M P.size psq L S.length a b5
    t5M.val.Nodup ∧
    (∀ k, k ∈ t5M.val ↔ IsOccurrence P.toList T' k ∧ k < L ∧ L + S.length < k + P.size) ∧
    t5M.cost ≤ 3 * t5M.val.length + 41 := by
  have hLlen : (T.toList.take L).length = L := by rw [List.length_take, T.length_toList]; omega
  have ha_le_m : a ≤ P.toList.length := by
    rw [ha]; exact longestPrefixEndingAt_le_length P.toList (T.toList.take L)
  have ha_le_L : a ≤ L := by
    rw [ha]; simpa [hLlen] using longestPrefixEndingAt_le_right P.toList (T.toList.take L)
  have hb5_le_m : b5 ≤ P.toList.length := by
    rw [hb5]; exact longestSuffixStartingAt_le_length P.toList (S ++ T.toList.drop R)
  have hbridge : ∀ k, k < L → L + S.length < k + P.size →
      (IsOccurrence P.toList (T.toList.take L ++ S ++ T.toList.drop R) k ↔
        L - a ≤ k ∧
        IsOccurrence P.toList (P.toList.take a ++ P.toList.drop (P.size - b5)) (k - (L - a))) := by
    intro k hkL hLSk
    rw [List.append_assoc]
    have h5 := isOccurrence_boundary_iff_prefixSuffix P.toList (T.toList.take L)
      (S ++ T.toList.drop R) (pos := k) (by rw [hLlen]; exact Nat.le_of_lt hkL)
      (by rw [hLlen, P.length_toList]; omega)
    simpa only [hLlen, ← ha, ← hb5, Array.length_toList] using h5
  dsimp only; unfold reportType5M
  by_cases ha1 : 1 ≤ a
  · simp only [ha1, ↓reduceIte, CostM.val_bind, CostM.cost_bind]
    obtain ⟨hap_cost, hap_step, hap_rep⟩ := (the_PSQ P.toList).2.2 a b5 ha_le_m hb5_le_m
    rw [← hpsq] at hap_cost hap_step hap_rep
    set ap := (queryPrefixSuffix psq a b5).val
    set loOff := a + S.length + 1 - P.size
    set hiOff := a - 1
    set ap5 := ap.restrictRange loOff hiOff
    obtain ⟨hemit_val, hemit_cost⟩ := emitShiftedAP_spec (L - a) ap5
    rw [hemit_val]
    have hap5_step := ArithProg.restrictRange_step_valid hap_step loOff hiOff
    refine ⟨List.Nodup.map_on (fun x _ y _ h => by omega) (ArithProg.nodup_toList hap5_step),
      fun k => ?_, ?_⟩
    · simp only [List.mem_map, ap5, ArithProg.mem_restrictRange_iff hap_step, hap_rep.2]
      constructor
      · rintro ⟨off, ⟨ho_ps, hlo, hhi⟩, rfl⟩
        have hkL : L - a + off < L := by dsimp only [hiOff] at hhi; omega
        have hLSk : L + S.length < L - a + off + P.size := by dsimp only [loOff] at hlo; omega
        refine ⟨(hbridge _ hkL hLSk).mpr ⟨by omega, ?_⟩, hkL, hLSk⟩
        have hsub : L - a + off - (L - a) = off := by omega
        rw [hsub]; simpa only [Array.length_toList] using ho_ps
      · rintro ⟨ho, hkL, hLSk⟩
        obtain ⟨hLa_k, ho_ps⟩ := (hbridge k hkL hLSk).mp ho
        refine ⟨k - (L - a),
          ⟨by simpa only [Array.length_toList] using ho_ps, by dsimp only [loOff]; omega,
            by dsimp only [hiOff]; omega⟩, by omega⟩
    · have hlen : (ap5.toList.map (fun x => L - a + x)).length = ap5.count := by
        rw [List.length_map, ArithProg.length_toList]
      dsimp only [ap, loOff, hiOff, ap5] at hap_cost hemit_cost hlen ⊢
      omega
  · simp only [ha1, ↓reduceIte, CostM.val_charge, CostM.cost_charge, List.length_nil]
    refine ⟨List.nodup_nil,
      fun k => ⟨fun h => (by cases h), fun ⟨ho, hkL, hLSk⟩ => ?_⟩, by omega⟩
    have h1 := ((hbridge k hkL hLSk).mp ho).1
    omega

private theorem reportType6_helper {T P : Array ℕ} {L R : ℕ} {S : List ℕ}
    (hPpos : 0 < P.size) (hLR : L ≤ R) (hRn : R ≤ T.size) :
    let T' := T.toList.take L ++ S ++ T.toList.drop R
    let t6M := reportType6M P L S
    t6M.val.Nodup ∧
    (∀ k, k ∈ t6M.val ↔ IsOccurrence P.toList T' k ∧ L ≤ k ∧ k + P.size ≤ L + S.length) ∧
    t6M.cost ≤ S.length * S.length + 5 * S.length + 2 := by
  have hLlen : (T.toList.take L).length = L := by rw [List.length_take, T.length_toList]; omega
  dsimp only; unfold reportType6M
  by_cases hms : P.size ≤ S.length
  · simp only [hms, ↓reduceIte]
    obtain ⟨hpw, hmem, hcost⟩ := scanType6Loop_spec P L hPpos S 0
    refine ⟨hpw.imp fun h => Nat.ne_of_lt h, fun k => ?_, hcost⟩
    rw [hmem]
    constructor
    · rintro ⟨j, rfl, hoS⟩
      have hlen_j : j + P.size ≤ S.length := by simpa using hoS.1
      have hlo : L ≤ L + 0 + j := by omega
      have hhi : L + 0 + j + P.size ≤ L + S.length := by omega
      refine ⟨(isOccurrence_type6_iff (by rw [hLlen]; exact hlo)
        (by rw [hLlen, P.length_toList]; exact hhi)).mpr ?_, hlo, hhi⟩
      have hsub : L + 0 + j - (T.toList.take L).length = j := by rw [hLlen]; omega
      rwa [hsub]
    · rintro ⟨ho, hlo, hhi⟩
      have hoS := (isOccurrence_type6_iff (by rw [hLlen]; exact hlo)
        (by rw [hLlen, P.length_toList]; exact hhi)).mp ho
      rw [hLlen] at hoS
      exact ⟨k - L, by omega, hoS⟩
  · simp only [hms, ↓reduceIte, CostM.val_charge, CostM.cost_charge]
    exact ⟨List.nodup_nil,
      fun k => ⟨fun h => (by cases h), fun ⟨_, hlo, hhi⟩ => by omega⟩, by omega⟩

/-- Exactness and `O(|S|^2 + Occ)` worst-case step bound for `reportTypes1to6`. -/
theorem reportTypes1to6_spec {T P sa : Array ℕ} {rmq : RMQIndex} {rmaxq : RMaxQIndex}
    {patInterval : Option (ℕ × ℕ)} {psq : PrefixSuffixIndex ℕ}
    {L R a b b5 : ℕ} {S : List ℕ}
    (hsa : IsSuffixArray T.toList sa.toList)
    (hrmq : rmq.Valid sa) (hrmax : rmaxq.Valid sa)
    (hpat : ValidPatInterval T P sa patInterval)
    (hpsq : psq = (buildPrefixSuffix P.toList).val)
    (hLR : L ≤ R) (hRn : R ≤ T.size)
    (ha : a = longestPrefixEndingAt P.toList (T.toList.take L))
    (hb : b = longestSuffixStartingAt P.toList (T.toList.drop R))
    (hb5 : b5 = longestSuffixStartingAt P.toList (S ++ T.toList.drop R)) :
    let T' := T.toList.take L ++ S ++ T.toList.drop R
    let res := reportTypes1to6 T.size P sa rmq rmaxq patInterval psq L R S a b b5
    ReportsOccurrences P.toList T' res.val ∧
    res.cost ≤ 64 * occCount P.toList T' + 9 * S.length * S.length + 17 * S.length + 204 := by
  set T' := T.toList.take L ++ S ++ T.toList.drop R
  have hT'_len : T'.length = L + S.length + (T.size - R) := by
    simp only [T', List.length_append, List.length_take, List.length_drop, T.length_toList]
    omega
  unfold reportTypes1to6
  by_cases hm0 : P.size = 0
  · simp only [hm0, ↓reduceIte]
    have hPnil : P.toList = [] := List.eq_nil_of_length_eq_zero (by simpa using hm0)
    obtain ⟨hv, hc⟩ := emitRangeNatCore_spec (L + S.length + (T.size - R) + 1) 0
    have hrep : ReportsOccurrences P.toList T'
        (emitRangeNatCore (L + S.length + (T.size - R) + 1) 0).val := by
      rw [hv, hPnil]
      refine ⟨List.nodup_range', fun k => ?_⟩
      simp only [List.mem_range'_1, Nat.zero_add, isOccurrence_iff, List.length_nil,
        List.nil_prefix, and_true, hT'_len]
      omega
    have hlen1 := hrep.length_eq_occCount
    have hlen2 : (emitRangeNatCore (L + S.length + (T.size - R) + 1) 0).val.length =
        L + S.length + (T.size - R) + 1 := by
      rw [hv, List.length_range']
    exact ⟨hrep, by omega⟩
  · simp only [hm0, ↓reduceIte, CostM.val_bind, CostM.val_charge,
      CostM.cost_bind, CostM.cost_charge]
    have hPpos : 0 < P.size := Nat.pos_of_ne_zero hm0
    obtain ⟨h1_nd, h1_mem, h1_cost⟩ := reportType1_helper (S := S) hsa hrmq hpat hPpos hLR hRn
    obtain ⟨h2_nd, h2_mem, h2_cost⟩ := reportType2_helper (S := S) hsa hrmax hpat hPpos hLR hRn
    obtain ⟨h3_nd, h3_mem, h3_cost⟩ := reportType3_helper (S := S) hpsq hLR hRn ha
    obtain ⟨h4_nd, h4_mem, h4_cost⟩ := reportType4_helper (S := S) hpsq hLR hRn hb
    obtain ⟨h5_nd, h5_mem, h5_cost⟩ := reportType5_helper (S := S) hpsq hLR hRn ha hb5
    obtain ⟨h6_nd, h6_mem, h6_cost⟩ := reportType6_helper (T := T) (P := P) (S := S) hPpos hLR hRn
    set t1M := reportType1M P.size sa rmq patInterval L
    set t2M := reportType2M sa rmaxq patInterval L R S.length
    set t3M := reportType3M P psq L a S
    set t4M := reportType4M P psq L b S
    set t5M := reportType5M P.size psq L S.length a b5
    set t6M := reportType6M P L S
    obtain ⟨ha56_v, ha56_c⟩ := appendCost_spec t5M.val t6M.val
    obtain ⟨ha46_v, ha46_c⟩ := appendCost_spec t4M.val (t5M.val ++ t6M.val)
    obtain ⟨ha36_v, ha36_c⟩ := appendCost_spec t3M.val (t4M.val ++ (t5M.val ++ t6M.val))
    obtain ⟨ha26_v, ha26_c⟩ := appendCost_spec t2M.val
      (t3M.val ++ (t4M.val ++ (t5M.val ++ t6M.val)))
    obtain ⟨ha16_v, ha16_c⟩ := appendCost_spec t1M.val
      (t2M.val ++ (t3M.val ++ (t4M.val ++ (t5M.val ++ t6M.val))))
    rw [ha56_v, ha46_v, ha36_v, ha26_v, ha16_v]
    have hdisj56 : ∀ x ∈ t5M.val, ∀ y ∈ t6M.val, x ≠ y := fun x hx y hy heq => by
      subst heq; have := (h5_mem x).mp hx; have := (h6_mem x).mp hy; omega
    have hdisj4_56 : ∀ x ∈ t4M.val, ∀ y ∈ t5M.val ++ t6M.val, x ≠ y := fun x hx y hy heq => by
      subst heq; have := (h4_mem x).mp hx
      rcases List.mem_append.mp hy with hy5 | hy6
      · have := (h5_mem x).mp hy5; omega
      · have := (h6_mem x).mp hy6; omega
    have hdisj3_46 : ∀ x ∈ t3M.val, ∀ y ∈ t4M.val ++ (t5M.val ++ t6M.val), x ≠ y :=
        fun x hx y hy heq => by
      subst heq; have := (h3_mem x).mp hx
      rcases List.mem_append.mp hy with hy4 | hy56
      · have := (h4_mem x).mp hy4; omega
      · rcases List.mem_append.mp hy56 with hy5 | hy6
        · have := (h5_mem x).mp hy5; omega
        · have := (h6_mem x).mp hy6; omega
    have hdisj2_36 : ∀ x ∈ t2M.val, ∀ y ∈ t3M.val ++ (t4M.val ++ (t5M.val ++ t6M.val)), x ≠ y :=
        fun x hx y hy heq => by
      subst heq; have := (h2_mem x).mp hx
      rcases List.mem_append.mp hy with hy3 | hy46
      · have := (h3_mem x).mp hy3; omega
      · rcases List.mem_append.mp hy46 with hy4 | hy56
        · have := (h4_mem x).mp hy4; omega
        · rcases List.mem_append.mp hy56 with hy5 | hy6
          · have := (h5_mem x).mp hy5; omega
          · have := (h6_mem x).mp hy6; omega
    have hdisj1_26 : ∀ x ∈ t1M.val,
        ∀ y ∈ t2M.val ++ (t3M.val ++ (t4M.val ++ (t5M.val ++ t6M.val))), x ≠ y :=
        fun x hx y hy heq => by
      subst heq; have := (h1_mem x).mp hx
      rcases List.mem_append.mp hy with hy2 | hy36
      · have := (h2_mem x).mp hy2; omega
      · rcases List.mem_append.mp hy36 with hy3 | hy46
        · have := (h3_mem x).mp hy3; omega
        · rcases List.mem_append.mp hy46 with hy4 | hy56
          · have := (h4_mem x).mp hy4; omega
          · rcases List.mem_append.mp hy56 with hy5 | hy6
            · have := (h5_mem x).mp hy5; omega
            · have := (h6_mem x).mp hy6; omega
    have hnd : (t1M.val ++ (t2M.val ++ (t3M.val ++ (t4M.val ++ (t5M.val ++ t6M.val))))).Nodup :=
      List.nodup_append.mpr ⟨h1_nd,
        List.nodup_append.mpr ⟨h2_nd,
          List.nodup_append.mpr ⟨h3_nd,
            List.nodup_append.mpr ⟨h4_nd,
              List.nodup_append.mpr ⟨h5_nd, h6_nd, hdisj56⟩,
              hdisj4_56⟩,
            hdisj3_46⟩,
          hdisj2_36⟩,
        hdisj1_26⟩
    have hrep : ReportsOccurrences P.toList T'
        (t1M.val ++ (t2M.val ++ (t3M.val ++ (t4M.val ++ (t5M.val ++ t6M.val))))) := by
      refine ⟨hnd, fun k => ?_⟩
      simp only [List.mem_append, h1_mem, h2_mem, h3_mem, h4_mem, h5_mem, h6_mem]
      constructor
      · rintro (⟨ho, _⟩ | ⟨ho, _⟩ | ⟨ho, _⟩ | ⟨ho, _⟩ | ⟨ho, _⟩ | ⟨ho, _⟩) <;> exact ho
      · intro ho
        have hcl := classifyOcc_spec L S.length P.size k
        cases hty : classifyOcc L S.length P.size k with
        | type1 => rw [hty] at hcl; exact Or.inl ⟨ho, hcl⟩
        | type2 => rw [hty] at hcl; exact Or.inr (Or.inl ⟨ho, hcl⟩)
        | type3 => rw [hty] at hcl; exact Or.inr (Or.inr (Or.inl ⟨ho, hcl⟩))
        | type4 => rw [hty] at hcl; exact Or.inr (Or.inr (Or.inr (Or.inl ⟨ho, hcl⟩)))
        | type5 => rw [hty] at hcl; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨ho, hcl⟩))))
        | type6 => rw [hty] at hcl; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨ho, hcl⟩))))
    have hlen_tot : t1M.val.length + t2M.val.length + t3M.val.length +
        t4M.val.length + t5M.val.length + t6M.val.length = occCount P.toList T' := by
      have := hrep.length_eq_occCount
      simp only [List.length_append] at this
      omega
    refine ⟨hrep, ?_⟩
    have h9 : 9 * S.length * S.length =
        4 * S.length * S.length + 4 * S.length * S.length + S.length * S.length := by ring
    omega

/-! ## `SubstringEditIndex`: Data Structure, Las Vegas Preprocessing & Reporting -/

/-- `O(|T| + |P|)`-space data structure for Pattern Matching with Ephemeral Substring Edits
(Theorem 3 of `arXiv:2508.05124`), combining `BlockDeletionIndex` with `SMAIndex σ` for `P^R`. -/
structure SubstringEditIndex (σ : ℕ) where
  /-- Deterministic linear-space block-deletion index (`LPref`, `LSuf`, `SA`, `RmQ`, `RMQ`,
  `PSQ`). -/
  bdel : BlockDeletionIndex
  /-- Linear-space String Matching Automaton `SMA(P^R)` backed by one FKS dictionary. -/
  sma : SMAIndex σ

/-- Word space of `SubstringEditIndex` (`O(|T| + |P|)` words). -/
@[expose] def SubstringEditIndex.wordSpace {σ : ℕ} (idx : SubstringEditIndex σ) : ℕ :=
  idx.bdel.wordSpace + idx.sma.wordSpace + 2

/-- Validity invariant of `SubstringEditIndex σ` for text `T` and pattern `P`. -/
@[expose] def SubstringEditIndex.Valid {σ : ℕ} (idx : SubstringEditIndex σ)
    (T P : Array ℕ) : Prop :=
  idx.bdel.Valid T P ∧ idx.sma.Valid P

private theorem poly_alphabet_shift {n m c x : ℕ}
    (hpos : 0 < n + m) (hx : x < (max n 2) ^ c) :
    x + 2 < (max (n + m + 2) 2) ^ (c + 1) := by
  set M := max (n + m + 2) 2
  have hM3 : 3 ≤ M := by dsimp only [M]; omega
  have hle : max n 2 ≤ M := by dsimp only [M]; omega
  have hpow : (max n 2) ^ c ≤ M ^ c := Nat.pow_le_pow_left hle c
  have h1 : 1 ≤ M ^ c := Nat.one_le_pow c M (by omega)
  have hmul : 3 * M ^ c ≤ M ^ (c + 1) := by
    rw [Nat.pow_succ, Nat.mul_comm 3]
    exact Nat.mul_le_mul_left (M ^ c) hM3
  omega

/-- **Las Vegas `SubstringEditIndex` Construction** (`O((c + 1) * (|T| + |P|))` expected time,
`O(|T| + |P|)` space): runs deterministic `buildBlockDeletionIndex` and `buildSMADet`, builds
one FKS perfect hash dictionary over the `≤ 2 * |P|` non-zero SMA transitions in `O(|P|)` expected
draws and evaluations, and materializes any returned description in `≤ 36 * |P| + 14` deterministic
steps into a valid `≤ 57 * |T| + 29 * |P| + 175`-word `SubstringEditIndex`. -/
theorem buildSubstringEditIndex_lasVegas_spec (T P : Array ℕ) (σ c fuel : ℕ)
    (hTσ : ∀ i (hi : i < T.size), T[i]'hi < σ)
    (hPσ : ∀ i (hi : i < P.size), P[i]'hi < σ)
    (hσ : σ ≤ (max T.size 2) ^ c) :
    let bdelRes := buildBlockDeletionIndex T P c
    let smaDet := buildSMADet P σ
    let F := carterWegmanFamily ((P.size + 1) * (σ + 1))
    bdelRes.cost + smaDet.cost ≤
      (42 * c + 1595) * (T.size + P.size + 2) + 36 * c + 31329 ∧
    OracleComp.expectedCost (PerfectHashing.answer F) PerfectHashing.drawCost
      (PerfectHashing.build F fuel (smaDet.val.map Prod.fst)) ≤
      ((4 * P.size + 4 : ℕ) : ℝ≥0∞) ∧
    OracleComp.expectedCost (PerfectHashing.answer F) PerfectHashing.evalCost
      (PerfectHashing.build F fuel (smaDet.val.map Prod.fst)) ≤
      ((8 * P.size : ℕ) : ℝ≥0∞) ∧
    OracleComp.evalWith (PerfectHashing.answer F)
      (PerfectHashing.build F fuel (smaDet.val.map Prod.fst)) none ≤
      ((2 * P.size + 2 : ℕ) : ℝ≥0∞) * 2⁻¹ ^ fuel ∧
    ∀ D, some D ∈ (OracleComp.evalWith (PerfectHashing.answer F)
      (PerfectHashing.build F fuel (smaDet.val.map Prod.fst))).support →
      let mat := materializeFKSDict D smaDet.val
      let idx : SubstringEditIndex σ := ⟨bdelRes.val, ⟨P.size, mat.val⟩⟩
      idx.Valid T P ∧
      idx.wordSpace ≤ 57 * T.size + 29 * P.size + 175 ∧
      mat.cost ≤ 36 * P.size + 14 := by
  have hT0 : ∀ i (hi : i < T.size), T[i]'hi < (max T.size 2) ^ c := fun i hi =>
    lt_of_lt_of_le (hTσ i hi) hσ
  have hT : ∀ i (hi : i < T.size), T[i]'hi + 2 < (max (T.size + P.size + 2) 2) ^ (c + 1) :=
    fun i hi => poly_alphabet_shift (by omega) (hT0 i hi)
  have hP : ∀ i (hi : i < P.size), P[i]'hi + 2 < (max (T.size + P.size + 2) 2) ^ (c + 1) :=
    fun i hi => poly_alphabet_shift (by omega) (lt_of_lt_of_le (hPσ i hi) hσ)
  obtain ⟨hb_val, hb_sp, hb_cost⟩ := buildBlockDeletionIndex_spec T P c hT hP hT0
  obtain ⟨hs_cost, hdraw, heval, hfail, hmat⟩ := buildSMA_lasVegas_spec P σ fuel hPσ
  refine ⟨?_, hdraw, heval, hfail, fun D hD => ?_⟩
  · have hmul : (42 * c + 1595) * (T.size + P.size + 2) =
        (42 * c + 1571) * (T.size + P.size + 2) + 24 * (T.size + P.size + 2) := by ring
    omega
  · obtain ⟨hsma_val, hmat_cost⟩ := hmat D hD
    refine ⟨⟨hb_val, hsma_val⟩, ?_, hmat_cost⟩
    unfold SubstringEditIndex.wordSpace; dsimp only
    have hws := hsma_val.2.2.1
    omega

/-- Existence of a valid `O(|T| + |P|)`-word `SubstringEditIndex` for any `(T, P)` over `[0, σ)`
with `σ ≤ (max |T| 2)^c`. -/
theorem exists_valid_substringEditIndex (T P : Array ℕ) (σ c : ℕ)
    (hTσ : ∀ i (hi : i < T.size), T[i]'hi < σ)
    (hPσ : ∀ i (hi : i < P.size), P[i]'hi < σ)
    (hσ : σ ≤ (max T.size 2) ^ c) :
    ∃ idx : SubstringEditIndex σ,
      idx.Valid T P ∧ idx.wordSpace ≤ 57 * T.size + 29 * P.size + 175 := by
  have hT0 : ∀ i (hi : i < T.size), T[i]'hi < (max T.size 2) ^ c := fun i hi =>
    lt_of_lt_of_le (hTσ i hi) hσ
  have hT : ∀ i (hi : i < T.size), T[i]'hi + 2 < (max (T.size + P.size + 2) 2) ^ (c + 1) :=
    fun i hi => poly_alphabet_shift (by omega) (hT0 i hi)
  have hP : ∀ i (hi : i < P.size), P[i]'hi + 2 < (max (T.size + P.size + 2) 2) ^ (c + 1) :=
    fun i hi => poly_alphabet_shift (by omega) (lt_of_lt_of_le (hPσ i hi) hσ)
  obtain ⟨hb_val, hb_sp, _⟩ := buildBlockDeletionIndex_spec T P c hT hP hT0
  obtain ⟨sma, hsma_val⟩ := exists_valid_smaIndex P σ hPσ
  refine ⟨⟨(buildBlockDeletionIndex T P c).val, sma⟩, ⟨hb_val, hsma_val⟩, ?_⟩
  unfold SubstringEditIndex.wordSpace; dsimp only
  have hws := hsma_val.2.2.1
  omega

/-- Report all occurrences of `P` in the original text `T` (`active = none`) or in `e.apply T`
(`active = some e`) in `O(|e.midStr|^2 + Occ)` worst-case steps. -/
def reportSubstringEdit {σ : ℕ} (idx : SubstringEditIndex σ)
    (active : Option (EditOp ℕ)) : CostM (List ℕ) :=
  match active with
  | none =>
    reportOriginalCore idx.bdel.text.size idx.bdel.pat.size idx.bdel.sa idx.bdel.patInterval
  | some e =>
    let L := e.leftEnd
    let R := e.rightStart
    let S := e.midStr
    let a := if 0 < L then idx.bdel.lpref.getD (L - 1) 0 else 0
    let b := if R < idx.bdel.text.size then idx.bdel.lsuf.getD R 0 else 0
    (idx.sma.queryLongestSuffix S b).bind fun b5 =>
      (reportTypes1to6 idx.bdel.text.size idx.bdel.pat idx.bdel.sa idx.bdel.rmq
        idx.bdel.rmaxq idx.bdel.patInterval idx.bdel.psq L R S a b b5).bind fun out =>
        CostM.charge 4 out

/-- Exactness and `O(ε^2 + Occ)` worst-case step bound for `reportSubstringEdit`. -/
theorem reportSubstringEdit_spec {σ ε : ℕ} {idx : SubstringEditIndex σ} {T P : Array ℕ}
    (hval : idx.Valid T P) (active : Option (EditOp ℕ))
    (hact : ∀ e, active = some e → e.Valid T.size ε) :
    let T' := match active with | none => T.toList | some e => e.apply T.toList
    let res := reportSubstringEdit idx active
    ReportsOccurrences P.toList T' res.val ∧
    res.cost ≤ 64 * occCount P.toList T' + 9 * ε * ε + 29 * ε + 213 := by
  obtain ⟨hb, hsma⟩ := hval
  obtain ⟨hT, hP, hpsq, _, hlp, _, hls, hsa, _, hrmq, hrmax, hpat⟩ := hb.unpack
  cases active with
  | none =>
    unfold reportSubstringEdit; dsimp only
    rw [hT, hP]
    obtain ⟨hrep, hcost⟩ := reportOriginalCore_spec hsa hpat
    exact ⟨hrep, by omega⟩
  | some e =>
    have hev : e.Valid T.size ε := hact e rfl
    have hLR : e.leftEnd ≤ e.rightStart := EditOp.leftEnd_le_rightStart hev
    have hRn : e.rightStart ≤ T.size := EditOp.rightStart_le_len hev
    have hSlen : e.midStr.length ≤ ε := EditOp.midStr_length_le hev
    unfold reportSubstringEdit; dsimp only
    rw [hT, hP]
    simp only [CostM.val_bind, CostM.val_charge, CostM.cost_bind, CostM.cost_charge]
    set a := if 0 < e.leftEnd then idx.bdel.lpref.getD (e.leftEnd - 1) 0 else 0
    set b := if e.rightStart < T.size then idx.bdel.lsuf.getD e.rightStart 0 else 0
    have ha_eq : a = longestPrefixEndingAt P.toList (T.toList.take e.leftEnd) := by
      dsimp only [a]
      split_ifs with hL0
      · have h := hlp (e.leftEnd - 1) (by omega)
        rwa [show e.leftEnd - 1 + 1 = e.leftEnd by omega] at h
      · have hL : e.leftEnd = 0 := by omega
        rw [hL, List.take_zero]
        exact (Nat.eq_zero_of_le_zero
          (by simpa using longestPrefixEndingAt_le_right P.toList [])).symm
    have hb_eq : b = longestSuffixStartingAt P.toList (T.toList.drop e.rightStart) := by
      dsimp only [b]
      split_ifs with hRlt
      · exact hls e.rightStart hRlt
      · have hdrop : T.toList.drop e.rightStart = [] :=
          List.drop_eq_nil_of_le (by simp; omega)
        rw [hdrop]
        exact (Nat.eq_zero_of_le_zero
          (by simpa using longestSuffixStartingAt_le_right P.toList [])).symm
    have hsma_q := SMAIndex.queryLongestSuffix_spec hsma e.midStr (T.toList.drop e.rightStart)
    rw [← hb_eq] at hsma_q
    obtain ⟨hb5_val, hb5_cost⟩ := hsma_q
    obtain ⟨hrep, hrep_cost⟩ := reportTypes1to6_spec hsa hrmq hrmax hpat hpsq hLR hRn
      ha_eq hb_eq hb5_val
    refine ⟨hrep, ?_⟩
    have hsq : e.midStr.length * e.midStr.length ≤ ε * ε := Nat.mul_le_mul hSlen hSlen
    have h9 : 9 * e.midStr.length * e.midStr.length ≤ 9 * ε * ε := by
      have e1 : 9 * e.midStr.length * e.midStr.length =
          9 * (e.midStr.length * e.midStr.length) := by ring
      have e2 : 9 * ε * ε = 9 * (ε * ε) := by ring
      rw [e1, e2]; exact Nat.mul_le_mul_left 9 hsq
    rw [EditOp.apply_eq_append]
    omega

/-! ## Theorem 3 (`the:pm-edit`): `StateTransitionImpl` & Resource Bound -/

/-- Concrete state of the ephemeral substring-edit pattern matcher: the static `O(|T| + |P|)`-word
`SubstringEditIndex` plus the optional currently active edit `e`. -/
structure SubstringEditState (σ : ℕ) where
  /-- Static preprocessed index (`BlockDeletionIndex` + `SMA(P^R)`). -/
  index : SubstringEditIndex σ
  /-- Currently active ephemeral edit `e`, or `none` when at `T`. -/
  active : Option (EditOp ℕ)

/-- Step-counted concrete execution relation for `ephemeralEditSpec T P σ ε`. -/
@[expose] def substringEditExec (T P : List ℕ) (σ ε : ℕ) :
    Execution (ephemeralEditSpec T P σ ε) (SubstringEditState σ) ℕ :=
  fun c o a c' steps =>
    match o with
    | .applyEdit e => c' = ⟨c.index, some e⟩ ∧ a = () ∧ steps = 1
    | .report =>
      c' = c ∧
      a = (reportSubstringEdit c.index c.active).val ∧
      steps = (reportSubstringEdit c.index c.active).cost
    | .revert => c' = ⟨c.index, none⟩ ∧ a = () ∧ steps = 1

/-- Representation invariant linking abstract `Option (EditOp ℕ)` to `SubstringEditState σ`. -/
def substringEditRep (T P : Array ℕ) (σ ε : ℕ) :
    Option (EditOp ℕ) → SubstringEditState σ → Prop
  | none, c => c.index.Valid T P ∧ c.active = none
  | some e, c => c.index.Valid T P ∧ c.active = some e ∧ e.Valid T.size ε

/-- Per-operation worst-case step budget for Theorem 3: `1` step for `applyEdit` and `revert`,
and `64 * Occ + 9 * ε^2 + 29 * ε + 213` steps for `report` (`O(1 + Occ)` for constant `ε`). -/
@[expose] def substringEditCharge (T P : List ℕ) (ε : ℕ) :
    Option (EditOp ℕ) → EphemeralEditOp → ℕ
  | _, .applyEdit _ => 1
  | none, .report => 64 * occCount P T + 9 * ε * ε + 29 * ε + 213
  | some e, .report => 64 * occCount P (e.apply T) + 9 * ε * ε + 29 * ε + 213
  | _, .revert => 1

/-- Concrete `StateTransitionImpl` certifying functional soundness of `substringEditExec`. -/
def substringEditImpl (T P : Array ℕ) (σ ε : ℕ) :
    StateTransitionImpl (ephemeralEditSpec T.toList P.toList σ ε)
      (substringEditExec T.toList P.toList σ ε) where
  rep := substringEditRep T P σ ε
  total := by
    intro s c o _ _
    cases o with
    | applyEdit e => exact ⟨(), ⟨c.index, some e⟩, 1, rfl, rfl, rfl⟩
    | report =>
      exact ⟨(reportSubstringEdit c.index c.active).val, c,
        (reportSubstringEdit c.index c.active).cost, rfl, rfl, rfl⟩
    | revert => exact ⟨(), ⟨c.index, none⟩, 1, rfl, rfl, rfl⟩
  correct := by
    intro s c o a c' steps hrep hval hexec
    cases o with
    | applyEdit e =>
      rcases hval with ⟨hs, hev, _⟩
      subst hs
      rcases hrep with ⟨hidx, _⟩
      rcases hexec with ⟨rfl, rfl, _⟩
      exact ⟨some e, ⟨rfl, rfl⟩, hidx, rfl, by simpa using hev⟩
    | report =>
      rcases hexec with ⟨rfl, rfl, _⟩
      cases s with
      | none =>
        rcases hrep with ⟨hidx, hact⟩
        rw [hact]
        exact ⟨none, ⟨rfl, (reportSubstringEdit_spec (ε := ε) hidx none (fun _ h => by cases h)).1⟩,
          hidx, hact⟩
      | some e =>
        rcases hrep with ⟨hidx, hact, hev⟩
        rw [hact]
        exact ⟨some e, ⟨rfl,
          (reportSubstringEdit_spec hidx (some e) (fun e' h => Option.some.inj h ▸ hev)).1⟩,
          hidx, hact, hev⟩
    | revert =>
      rcases hexec with ⟨rfl, rfl, _⟩
      cases s with
      | none => exact absurd hval (not_valid_ephemeralEditSpec_none_revert _ _ _ _)
      | some e => exact ⟨none, ⟨rfl, rfl⟩, hrep.1, rfl⟩

/-- **Theorem 3 (`the:pm-edit`, `arXiv:2508.05124`)**: Given text `T` and pattern `P` over an
integer alphabet `[0, σ)` with `σ ≤ (max |T| 2)^c` and edit length bound `ε`, Las Vegas
preprocessing runs in `O((c + 1) * (|T| + |P|))` expected time and `O(|T| + |P|)` space, producing
a valid `StateTransitionImpl` of `ephemeralEditSpec T P σ ε` with worst-case `O(1)` (`≤ 1`)
edit/revert time and worst-case `O(ε^2 + Occ)` (`O(1 + Occ)` for constant `ε`) reporting time. -/
theorem the_pm_edit (T P : Array ℕ) (σ c ε fuel : ℕ)
    (hTσ : ∀ i (hi : i < T.size), T[i]'hi < σ)
    (hPσ : ∀ i (hi : i < P.size), P[i]'hi < σ)
    (hσ : σ ≤ (max T.size 2) ^ c) :
    let bdelRes := buildBlockDeletionIndex T P c
    let smaDet := buildSMADet P σ
    let F := carterWegmanFamily ((P.size + 1) * (σ + 1))
    bdelRes.cost + smaDet.cost ≤
      (42 * c + 1595) * (T.size + P.size + 2) + 36 * c + 31329 ∧
    OracleComp.expectedCost (PerfectHashing.answer F) PerfectHashing.drawCost
      (PerfectHashing.build F fuel (smaDet.val.map Prod.fst)) ≤
      ((4 * P.size + 4 : ℕ) : ℝ≥0∞) ∧
    OracleComp.expectedCost (PerfectHashing.answer F) PerfectHashing.evalCost
      (PerfectHashing.build F fuel (smaDet.val.map Prod.fst)) ≤
      ((8 * P.size : ℕ) : ℝ≥0∞) ∧
    OracleComp.evalWith (PerfectHashing.answer F)
      (PerfectHashing.build F fuel (smaDet.val.map Prod.fst)) none ≤
      ((2 * P.size + 2 : ℕ) : ℝ≥0∞) * 2⁻¹ ^ fuel ∧
    (∀ D, some D ∈ (OracleComp.evalWith (PerfectHashing.answer F)
      (PerfectHashing.build F fuel (smaDet.val.map Prod.fst))).support →
      let mat := materializeFKSDict D smaDet.val
      let init : SubstringEditState σ := ⟨⟨bdelRes.val, ⟨P.size, mat.val⟩⟩, none⟩
      (substringEditImpl T P σ ε).rep none init ∧
      init.index.wordSpace ≤ 57 * T.size + 29 * P.size + 175 ∧
      mat.cost ≤ 36 * P.size + 14) ∧
    (∃ init : SubstringEditState σ,
      (substringEditImpl T P σ ε).rep none init ∧
      init.index.wordSpace ≤ 57 * T.size + 29 * P.size + 175) ∧
    Bound (substringEditImpl T P σ ε) id (substringEditCharge T.toList P.toList ε) := by
  obtain ⟨hdet, hdraw, heval, hfail, hmat⟩ :=
    buildSubstringEditIndex_lasVegas_spec T P σ c fuel hTσ hPσ hσ
  obtain ⟨idx0, hidx0_val, hidx0_sp⟩ := exists_valid_substringEditIndex T P σ c hTσ hPσ hσ
  refine ⟨hdet, hdraw, heval, hfail, fun D hD => ?_, ⟨⟨idx0, none⟩, ⟨hidx0_val, rfl⟩, hidx0_sp⟩,
    ?_⟩
  · obtain ⟨hval, hsp, hmc⟩ := hmat D hD
    exact ⟨⟨hval, rfl⟩, hsp, hmc⟩
  · intro s c_st o a c' steps hrep _ hexec
    cases o with
    | applyEdit e => rcases hexec with ⟨_, _, rfl⟩; simp [substringEditCharge]
    | report =>
      rcases hexec with ⟨_, _, rfl⟩
      cases s with
      | none =>
        rcases hrep with ⟨hidx, hact⟩
        rw [hact]
        exact (reportSubstringEdit_spec (ε := ε) hidx none (fun _ h => by cases h)).2
      | some e =>
        rcases hrep with ⟨hidx, hact, hev⟩
        rw [hact]
        exact (reportSubstringEdit_spec hidx (some e) (fun e' h => Option.some.inj h ▸ hev)).2
    | revert => rcases hexec with ⟨_, _, rfl⟩; simp [substringEditCharge]

end Papers.arxiv_2508_05124
