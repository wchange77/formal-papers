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

public import Papers.arxiv_2508_05124.CountingSort
public import Papers.arxiv_2508_05124.RMQMicro
public import CslibFrontier.Algorithms.Lean.SuffixArray.Basic

/-!
# DC3 Suffix Array Base Primitives & Loop Specifications

Foundational primitives for the Kärkkäinen–Sanders DC3 / Skew linear-time suffix array:
small-array base case (`smallSA`), alphabet order-isomorphism (`isSuffixArray_of_order_iso`),
triple-reduction order-isomorphism (`drop_R_lt_iff_drop_s_lt`), 3-pass triple radix sorting,
`mod 3 = 0` vs. `mod 3 ≠ 0` constant-time suffix comparison (`cmp012`), and linear-time merging
(`mergeSA012`).

## Main definitions

* `smallSA`: insertion-sort suffix array for `n < 16`.
* `tripleOf`, `tripleLt`, `tripleLe`, `rToIdx`, `idxToR`: DC3 triple reduction primitives.
* `buildS12Loop`, `fillRLoop`, `extractSA12Loop`, `collectS0Loop`, `cmp012`, `mergeSA012`:
  step-counted DC3 loop components.

## Main results

* `smallSA_spec`, `isSuffixArray_of_order_iso`, `drop_R_lt_iff_drop_s_lt`.
* `buildS12Loop_spec`, `triple_radix_spec`, `fillRLoop_spec`, `extractSA12Loop_spec`,
  `collectS0Loop_spec`, `cmp012_spec`, `mergeSA012_spec`.
-/

public section

namespace Papers.arxiv_2508_05124

open Cslib.Algorithms.Lean.SuffixArray

private theorem not_list_lt_nil {α : Type*} [LT α] (l : List α) : ¬(l < []) := fun h => by
  cases (List.lt_iff_lex_lt l []).mp h

private theorem list_cons_lt_cons_iff {α : Type*} [LinearOrder α]
    {a b : α} {u v : List α} :
    a :: u < b :: v ↔ a < b ∨ (a = b ∧ u < v) := by
  constructor
  · intro h
    cases (List.lt_iff_lex_lt (a :: u) (b :: v)).mp h with
    | rel hlt => exact Or.inl hlt
    | cons htail => exact Or.inr ⟨rfl, (List.lt_iff_lex_lt u v).mpr htail⟩
  · rintro (hlt | ⟨rfl, htail⟩)
    · exact (List.lt_iff_lex_lt _ _).mpr (List.Lex.rel hlt)
    · exact (List.lt_iff_lex_lt _ _).mpr (List.Lex.cons ((List.lt_iff_lex_lt _ _).mp htail))

/-- Exact comparison of two suffixes of a list `w : List ℕ` in `≤ 2 * w.length + 2` steps. -/
private def cmpSuffixCost (w : Array ℕ) (i j off : ℕ) : CostM Bool :=
  if h1 : i + off < w.size then
    if h2 : j + off < w.size then
      if w[i + off]'h1 < w[j + off]'h2 then CostM.charge 2 true
      else if w[j + off]'h2 < w[i + off]'h1 then CostM.charge 2 false
      else (cmpSuffixCost w i j (off + 1)).bind fun out => CostM.charge 2 out
    else CostM.charge 2 false
  else
    CostM.charge 2 (j + off < w.size)
termination_by w.size - off

private theorem cmpSuffixCost_spec (w : Array ℕ) (i j : ℕ) :
    ∀ off, off ≤ w.size →
      (cmpSuffixCost w i j off).val = decide (w.toList.drop (i + off) < w.toList.drop (j + off)) ∧
      (cmpSuffixCost w i j off).cost ≤ 2 * (w.size - off) + 2 := by
  intro off
  induction hrem : w.size - off generalizing off with
  | zero =>
    intro hoff
    have heq : off = w.size := by omega
    subst heq
    rw [cmpSuffixCost]
    have h1 : ¬(i + w.size < w.size) := by omega
    have h2 : ¬(j + w.size < w.size) := by omega
    simp only [h1, ↓reduceDIte, CostM.val_charge, CostM.cost_charge,
      List.drop_eq_nil_of_le (show w.toList.length ≤ i + w.size by simp),
      List.drop_eq_nil_of_le (show w.toList.length ≤ j + w.size by simp),
      lt_irrefl, decide_false, h2]
    exact ⟨trivial, by omega⟩
  | succ rem ih =>
    intro hoff
    rw [cmpSuffixCost]
    by_cases h1 : i + off < w.size
    · simp only [h1, ↓reduceDIte]
      have hd1 : w.toList.drop (i + off) = w[i + off]'h1 :: w.toList.drop (i + (off + 1)) := by
        rw [show i + (off + 1) = (i + off) + 1 by omega,
          ← List.cons_getElem_drop_succ (h := by simpa using h1)]
        rfl
      by_cases h2 : j + off < w.size
      · simp only [h2, ↓reduceDIte]
        have hd2 : w.toList.drop (j + off) = w[j + off]'h2 :: w.toList.drop (j + (off + 1)) := by
          rw [show j + (off + 1) = (j + off) + 1 by omega,
            ← List.cons_getElem_drop_succ (h := by simpa using h2)]
          rfl
        rw [hd1, hd2]
        by_cases hlt : w[i + off]'h1 < w[j + off]'h2
        · simp only [hlt, ↓reduceIte, CostM.val_charge, CostM.cost_charge]
          have hlex : w[i + off]'h1 :: w.toList.drop (i + (off + 1)) <
              w[j + off]'h2 :: w.toList.drop (j + (off + 1)) :=
            (List.lt_iff_lex_lt _ _).mpr (List.Lex.rel hlt)
          exact ⟨by simp [hlex], by omega⟩
        · simp only [hlt, ↓reduceIte]
          by_cases hgt : w[j + off]'h2 < w[i + off]'h1
          · simp only [hgt, ↓reduceIte, CostM.val_charge, CostM.cost_charge]
            have hnot : ¬(w[i + off]'h1 :: w.toList.drop (i + (off + 1)) <
                w[j + off]'h2 :: w.toList.drop (j + (off + 1))) := by
              rw [list_cons_lt_cons_iff]; rintro (h' | ⟨h', _⟩) <;> omega
            exact ⟨by simp [hnot], by omega⟩
          · simp only [hgt, ↓reduceIte, CostM.val_bind, CostM.val_charge,
              CostM.cost_bind, CostM.cost_charge]
            have heq : w[i + off]'h1 = w[j + off]'h2 := by omega
            obtain ⟨hv, hc⟩ := ih (off + 1) (by omega) (by omega)
            rw [hv, heq]
            refine ⟨decide_eq_decide.mpr ?_, by omega⟩
            constructor
            · intro h
              exact (List.lt_iff_lex_lt _ _).mpr (List.Lex.cons ((List.lt_iff_lex_lt _ _).mp h))
            · intro h
              cases (List.lt_iff_lex_lt _ _).mp h with
              | rel h' => omega
              | cons h' => exact (List.lt_iff_lex_lt _ _).mpr h'
      · simp only [h2, ↓reduceDIte, CostM.val_charge, CostM.cost_charge]
        rw [hd1, List.drop_eq_nil_of_le (show w.toList.length ≤ j + off by simp; omega)]
        have hnot : ¬(w[i + off]'h1 :: w.toList.drop (i + (off + 1)) < []) := by
          intro h; cases (List.lt_iff_lex_lt _ _).mp h
        exact ⟨by simp [hnot], by omega⟩
    · simp only [h1, ↓reduceDIte, CostM.val_charge, CostM.cost_charge]
      rw [List.drop_eq_nil_of_le (show w.toList.length ≤ i + off by simp; omega)]
      by_cases h2 : j + off < w.size
      · have hd2 : w.toList.drop (j + off) = w[j + off]'h2 :: w.toList.drop (j + (off + 1)) := by
          rw [show j + (off + 1) = (j + off) + 1 by omega,
            ← List.cons_getElem_drop_succ (h := by simpa using h2)]
          rfl
        rw [hd2]
        have hlex : [] < w[j + off]'h2 :: w.toList.drop (j + (off + 1)) :=
          (List.lt_iff_lex_lt _ _).mpr List.Lex.nil
        exact ⟨by simp [h2, hlex], by omega⟩
      · rw [List.drop_eq_nil_of_le (show w.toList.length ≤ j + off by simp; omega)]
        exact ⟨by simp [h2], by omega⟩

/-- Insertion sort for small arrays (`n < 16`) producing the exact suffix array in `O(1)` steps. -/
private def insertSuffix (w : Array ℕ) (x : ℕ) : List ℕ → CostM (List ℕ)
  | [] => CostM.charge 1 [x]
  | y :: ys =>
    (cmpSuffixCost w x y 0).bind fun b =>
      if b then CostM.charge 2 (x :: y :: ys)
      else (insertSuffix w x ys).bind fun rest => CostM.charge 2 (y :: rest)

private def smallSALoop (w : Array ℕ) : ℕ → List ℕ → CostM (List ℕ)
  | 0, acc => CostM.charge 1 acc
  | i + 1, acc =>
    (insertSuffix w i acc).bind fun acc' =>
      (smallSALoop w i acc').bind fun out => CostM.charge 1 out

/-- Insertion-sort suffix array for small arrays (`n < 16`) in `O(1)` steps. -/
def smallSA (w : Array ℕ) : CostM (Array ℕ) :=
  (smallSALoop w w.size []).bind fun l => CostM.charge (w.size + 1) l.toArray

private theorem drop_ne_of_ne_lt {α : Type*} {w : List α} {i j : ℕ}
    (hi : i < w.length) (hj : j < w.length) (hne : i ≠ j) : w.drop i ≠ w.drop j := by
  intro heq
  have hlen := congrArg List.length heq
  simp only [List.length_drop] at hlen
  omega

private theorem insertSuffix_spec' (w : Array ℕ) (x : ℕ) (hx : x < w.size) :
    ∀ (l : List ℕ), (∀ z ∈ l, z < w.size) →
      (l.Pairwise fun a b => w.toList.drop a < w.toList.drop b) →
      (∀ y ∈ l, x ≠ y) →
      let res := insertSuffix w x l
      res.val.Perm (x :: l) ∧
      (res.val.Pairwise fun a b => w.toList.drop a < w.toList.drop b) ∧
      res.cost ≤ (2 * w.size + 4) * l.length + 2 := by
  intro l
  induction l with
  | nil => intro _ _ _; simp [insertSuffix]
  | cons y ys ih =>
    intro hl hpw hne
    simp only [insertSuffix, CostM.val_bind, CostM.cost_bind]
    obtain ⟨hcmp_v, hcmp_c⟩ := cmpSuffixCost_spec w x y 0 (Nat.zero_le _)
    simp only [Nat.add_zero, Nat.sub_zero] at hcmp_v hcmp_c
    rw [hcmp_v]
    by_cases hlt : w.toList.drop x < w.toList.drop y
    · simp only [hlt, decide_true, ↓reduceIte, CostM.val_charge, CostM.cost_charge,
        List.length_cons]
      refine ⟨List.Perm.refl _, List.pairwise_cons.mpr ⟨fun z hz => ?_, hpw⟩, ?_⟩
      · rcases List.mem_cons.mp hz with rfl | hzs
        · exact hlt
        · exact lt_trans hlt ((List.pairwise_cons.mp hpw).1 z hzs)
      · have : 2 * w.size + 4 ≤ (2 * w.size + 4) * (ys.length + 1) :=
          Nat.le_mul_of_pos_right _ (by omega)
        omega
    · simp only [hlt, decide_false, Bool.false_eq_true, ↓reduceIte, CostM.val_bind,
        CostM.val_charge, CostM.cost_bind, CostM.cost_charge, List.length_cons]
      have hy_lt : y < w.size := hl y List.mem_cons_self
      have hgt : w.toList.drop y < w.toList.drop x := by
        rcases lt_trichotomy (w.toList.drop x) (w.toList.drop y) with h1 | h1 | h1
        · exact False.elim (hlt h1)
        · exact False.elim (drop_ne_of_ne_lt (by simpa using hx) (by simpa using hy_lt)
            (hne y List.mem_cons_self) h1)
        · exact h1
      obtain ⟨hp, hpw', hc⟩ := ih (fun z hz => hl z (List.mem_cons_of_mem _ hz))
        hpw.tail (fun z hz => hne z (List.mem_cons_of_mem _ hz))
      refine ⟨(hp.cons y).trans (List.Perm.swap x y ys),
        List.pairwise_cons.mpr ⟨fun z hz => ?_, hpw'⟩, ?_⟩
      · rcases List.mem_cons.mp (hp.mem_iff.mp hz) with rfl | hzs
        · exact hgt
        · exact (List.pairwise_cons.mp hpw).1 z hzs
      · rw [Nat.mul_add, Nat.mul_one]
        omega

/-- Exactness and constant-time bound for `smallSA` on arrays of size `< 16`. -/
theorem smallSA_spec (w : Array ℕ) :
    let res := smallSA w
    res.val.size = w.size ∧
    IsSuffixArray w.toList res.val.toList ∧
    res.cost ≤ (2 * w.size + 4) * (w.size * w.size) + 4 * w.size + 2 := by
  have hloop : ∀ (k : ℕ) (acc : List ℕ), k ≤ w.size →
      acc.Perm (List.range' k (w.size - k)) →
      (acc.Pairwise fun a b => w.toList.drop a < w.toList.drop b) →
      let r := smallSALoop w k acc
      r.val.Perm (List.range w.size) ∧
      (r.val.Pairwise fun a b => w.toList.drop a < w.toList.drop b) ∧
      r.cost ≤ k * ((2 * w.size + 4) * w.size + 3) + 1 := by
    intro k
    induction k with
    | zero =>
      intro acc _ hperm hpw
      simp only [smallSALoop, CostM.val_charge, CostM.cost_charge, Nat.zero_mul, Nat.zero_add,
        Nat.sub_zero] at hperm ⊢
      rw [← List.range_eq_range'] at hperm
      exact ⟨hperm, hpw, le_rfl⟩
    | succ k ih =>
      intro acc hk hperm hpw
      simp only [smallSALoop, CostM.val_bind, CostM.val_charge, CostM.cost_bind, CostM.cost_charge]
      have hmem : ∀ z ∈ acc, k + 1 ≤ z ∧ z < w.size := by
        intro z hz
        have := hperm.mem_iff.mp hz
        rw [List.mem_range'] at this
        omega
      have hlen_acc : acc.length ≤ w.size := by
        rw [hperm.length_eq, List.length_range']; omega
      obtain ⟨hp1, hpw1, hc1⟩ :=
        insertSuffix_spec' w k (by omega) acc (fun z hz => (hmem z hz).2) hpw
          (fun z hz => by have := (hmem z hz).1; omega)
      have hperm' : (insertSuffix w k acc).val.Perm (List.range' k (w.size - k)) := by
        have hr : List.range' k (w.size - k) = k :: List.range' (k + 1) (w.size - (k + 1)) := by
          have : w.size - k = (w.size - (k + 1)) + 1 := by omega
          rw [this, List.range'_succ]
        rw [hr]
        exact hp1.trans (hperm.cons k)
      obtain ⟨hp2, hpw2, hc2⟩ := ih _ (by omega) hperm' hpw1
      refine ⟨hp2, hpw2, ?_⟩
      have hle1 : (2 * w.size + 4) * acc.length ≤ (2 * w.size + 4) * w.size :=
        Nat.mul_le_mul_left _ hlen_acc
      rw [Nat.add_mul, Nat.one_mul]
      omega
  unfold smallSA
  have hperm0 : ([] : List ℕ).Perm (List.range' w.size (w.size - w.size)) := by simp
  obtain ⟨hp, hpw, hc⟩ := hloop w.size [] le_rfl hperm0 List.Pairwise.nil
  simp only [CostM.val_bind, CostM.val_charge, CostM.cost_bind, CostM.cost_charge,
    List.toList_toArray, List.size_toArray]
  have hlen : (smallSALoop w w.size []).val.length = w.size := by
    rw [hp.length_eq, List.length_range]
  refine ⟨hlen, ⟨by simpa using hp, hpw⟩, ?_⟩
  have hmul : w.size * ((2 * w.size + 4) * w.size + 3) =
      (2 * w.size + 4) * (w.size * w.size) + 3 * w.size := by
    rw [Nat.mul_add, Nat.mul_comm w.size ((2 * w.size + 4) * w.size), Nat.mul_assoc,
      Nat.mul_comm w.size 3]
  omega

/-- Suffix array is invariant under any strict order-isomorphism of the alphabet. -/
theorem isSuffixArray_of_order_iso {w w' : List ℕ} {sa : List ℕ}
    (hlen : w'.length = w.length)
    (hiso : ∀ i j (hi : i < w.length) (hj : j < w.length),
      (w'[i]'(by omega) < w'[j]'(by omega) ↔ w[i]'hi < w[j]'hj) ∧
      (w'[i]'(by omega) = w'[j]'(by omega) ↔ w[i]'hi = w[j]'hj)) :
    IsSuffixArray w' sa ↔ IsSuffixArray w sa := by
  have hdrop : ∀ (i j : ℕ), w'.drop i < w'.drop j ↔ w.drop i < w.drop j := by
    intro i j
    suffices h : ∀ k i j, w.length - i ≤ k →
        (w'.drop i < w'.drop j ↔ w.drop i < w.drop j) by
      exact h (w.length - i) i j le_rfl
    intro k
    induction k with
    | zero =>
      intro i j hik
      have hi : w.length ≤ i := by omega
      rw [List.drop_eq_nil_of_le (by omega : w'.length ≤ i), List.drop_eq_nil_of_le hi]
      by_cases hj : j < w.length
      · have h1 : w'.drop j = w'[j]'(by omega) :: w'.drop (j + 1) := by
          rw [← List.cons_getElem_drop_succ (h := by omega)]
        have h2 : w.drop j = w[j]'hj :: w.drop (j + 1) := by
          rw [← List.cons_getElem_drop_succ (h := hj)]
        rw [h1, h2]
        exact ⟨fun _ => (List.lt_iff_lex_lt _ _).mpr List.Lex.nil,
          fun _ => (List.lt_iff_lex_lt _ _).mpr List.Lex.nil⟩
      · rw [List.drop_eq_nil_of_le (by omega : w'.length ≤ j),
          List.drop_eq_nil_of_le (by omega : w.length ≤ j)]
    | succ k ih =>
      intro i j hik
      by_cases hi : i < w.length
      · have h1i : w'.drop i = w'[i]'(by omega) :: w'.drop (i + 1) := by
          rw [← List.cons_getElem_drop_succ (h := by omega)]
        have h2i : w.drop i = w[i]'hi :: w.drop (i + 1) := by
          rw [← List.cons_getElem_drop_succ (h := hi)]
        by_cases hj : j < w.length
        · have h1j : w'.drop j = w'[j]'(by omega) :: w'.drop (j + 1) := by
            rw [← List.cons_getElem_drop_succ (h := by omega)]
          have h2j : w.drop j = w[j]'hj :: w.drop (j + 1) := by
            rw [← List.cons_getElem_drop_succ (h := hj)]
          rw [h1i, h1j, h2i, h2j]
          obtain ⟨hlt_iff, heq_iff⟩ := hiso i j hi hj
          have hstep := ih (i + 1) (j + 1) (by omega)
          rw [list_cons_lt_cons_iff, list_cons_lt_cons_iff, hlt_iff, heq_iff, hstep]
        · rw [h1i, h2i, List.drop_eq_nil_of_le (by omega : w'.length ≤ j),
            List.drop_eq_nil_of_le (by omega : w.length ≤ j)]
          constructor <;> intro h <;> cases (List.lt_iff_lex_lt _ _).mp h
      · exact ih i j (by omega)
  simp only [isSuffixArray_iff, hlen, hdrop]

/-! ## Triple Lexicographic Decomposition for Positive-Alphabet Strings -/

/-- Zero-padded length-3 suffix triple `(s[k], s[k+1], s[k+2])`. -/
@[expose] def tripleOf (s : Array ℕ) (k : ℕ) : ℕ × ℕ × ℕ :=
  (s.getD k 0, s.getD (k + 1) 0, s.getD (k + 2) 0)

/-- Lexicographic strict order on length-3 natural-number triples. -/
@[expose] def tripleLt (a b : ℕ × ℕ × ℕ) : Prop :=
  a.1 < b.1 ∨ (a.1 = b.1 ∧ a.2.1 < b.2.1) ∨ (a.1 = b.1 ∧ a.2.1 = b.2.1 ∧ a.2.2 < b.2.2)

/-- One-character unfolding of lexicographic suffix comparison on positive alphabets. -/
theorem drop_lt_one_step {s : Array ℕ} (hpos : ∀ t (ht : t < s.size), 1 ≤ s[t]'ht)
    {i j : ℕ} :
    s.toList.drop i < s.toList.drop j ↔
      s.getD i 0 < s.getD j 0 ∨
      (s.getD i 0 = s.getD j 0 ∧ s.toList.drop (i + 1) < s.toList.drop (j + 1)) := by
  have getD_lt : ∀ t (ht : t < s.size), s.getD t 0 = s[t]'ht := fun t ht => by
    rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem ht, Option.getD_some]
  have getD_ge : ∀ t, s.size ≤ t → s.getD t 0 = 0 := fun t ht => by
    rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_none (by omega), Option.getD_none]
  by_cases hi : i < s.size <;> by_cases hj : j < s.size
  · have hdi : s.toList.drop i = s[i]'hi :: s.toList.drop (i + 1) := by
      rw [← List.cons_getElem_drop_succ (h := by simpa using hi)]; rfl
    have hdj : s.toList.drop j = s[j]'hj :: s.toList.drop (j + 1) := by
      rw [← List.cons_getElem_drop_succ (h := by simpa using hj)]; rfl
    rw [hdi, hdj, getD_lt i hi, getD_lt j hj, list_cons_lt_cons_iff]
  · have hdi : s.toList.drop i = s[i]'hi :: s.toList.drop (i + 1) := by
      rw [← List.cons_getElem_drop_succ (h := by simpa using hi)]; rfl
    rw [hdi, List.drop_eq_nil_of_le (show s.toList.length ≤ j by simp; omega),
      getD_lt i hi, getD_ge j (by omega)]
    have := hpos i hi
    constructor
    · intro h; cases (List.lt_iff_lex_lt _ _).mp h
    · rintro (h | ⟨h, _⟩) <;> omega
  · have hdj : s.toList.drop j = s[j]'hj :: s.toList.drop (j + 1) := by
      rw [← List.cons_getElem_drop_succ (h := by simpa using hj)]; rfl
    rw [hdj, List.drop_eq_nil_of_le (show s.toList.length ≤ i by simp; omega),
      getD_ge i (by omega), getD_lt j hj]
    have := hpos j hj
    exact ⟨fun _ => Or.inl (by omega), fun _ => (List.lt_iff_lex_lt _ _).mpr List.Lex.nil⟩
  · rw [List.drop_eq_nil_of_le (show s.toList.length ≤ i by simp; omega),
      List.drop_eq_nil_of_le (show s.toList.length ≤ j by simp; omega),
      List.drop_eq_nil_of_le (show s.toList.length ≤ i + 1 by simp; omega),
      List.drop_eq_nil_of_le (show s.toList.length ≤ j + 1 by simp; omega),
      getD_ge i (by omega), getD_ge j (by omega)]
    simp

/-- Three-character unfolding of lexicographic suffix comparison on positive alphabets. -/
theorem drop_lt_iff_triple {s : Array ℕ} (hpos : ∀ t (ht : t < s.size), 1 ≤ s[t]'ht)
    {i j : ℕ} :
    s.toList.drop i < s.toList.drop j ↔
      tripleLt (tripleOf s i) (tripleOf s j) ∨
      (tripleOf s i = tripleOf s j ∧ s.toList.drop (i + 3) < s.toList.drop (j + 3)) := by
  rw [drop_lt_one_step hpos, drop_lt_one_step hpos (i := i + 1) (j := j + 1),
    drop_lt_one_step hpos (i := i + 2) (j := j + 2)]
  simp only [tripleLt, tripleOf, Prod.mk.injEq]
  tauto

/-- Two-character unfolding of lexicographic suffix comparison on positive alphabets. -/
theorem drop_lt_iff_two_step {s : Array ℕ} (hpos : ∀ t (ht : t < s.size), 1 ≤ s[t]'ht)
    {i j : ℕ} :
    s.toList.drop i < s.toList.drop j ↔
      s.getD i 0 < s.getD j 0 ∨
      (s.getD i 0 = s.getD j 0 ∧ s.getD (i + 1) 0 < s.getD (j + 1) 0) ∨
      (s.getD i 0 = s.getD j 0 ∧ s.getD (i + 1) 0 = s.getD (j + 1) 0 ∧
        s.toList.drop (i + 2) < s.toList.drop (j + 2)) := by
  rw [drop_lt_one_step hpos, drop_lt_one_step hpos (i := i + 1) (j := j + 1)]
  tauto

/-! ## DC3 / Skew Linear-Time Suffix Array (`O(n)` Steps) -/

/-- Map a reduced-array index `p ≠ n1` back to its original `mod 3 ≠ 0` index in `s`. -/
@[expose] def rToIdx (n1 p : ℕ) : ℕ :=
  if p < n1 then 3 * p + 1 else 3 * (p - n1 - 1) + 2

theorem rToIdx_eq_ite (n1 p : ℕ) :
    rToIdx n1 p = if p < n1 then 3 * p + 1 else 3 * (p - n1 - 1) + 2 := rfl

/-- Map a `mod 3 ≠ 0` index in `s` to its position in the reduced array `R`. -/
@[expose] def idxToR (n1 i : ℕ) : ℕ :=
  if i % 3 = 1 then i / 3 else n1 + 1 + i / 3

theorem idxToR_eq_ite (n1 i : ℕ) :
    idxToR n1 i = if i % 3 = 1 then i / 3 else n1 + 1 + i / 3 := rfl

/-- Order-isomorphism between suffixes of the DC3 reduced string `R` and `mod 3 ≠ 0` suffixes of
`s`. -/
theorem drop_R_lt_iff_drop_s_lt {s R : Array ℕ}
    (hpos : ∀ t (ht : t < s.size), 1 ≤ s[t]'ht)
    (hRsz : R.size = (s.size + 1) / 3 + s.size / 3 + 1)
    (hsep : R.getD ((s.size + 1) / 3) 0 = 1)
    (hge2 : ∀ p < R.size, p ≠ (s.size + 1) / 3 → 2 ≤ R.getD p 0)
    (hord : ∀ p q, p < R.size → q < R.size →
      p ≠ (s.size + 1) / 3 → q ≠ (s.size + 1) / 3 →
      (R.getD p 0 < R.getD q 0 ↔
        tripleLt (tripleOf s (rToIdx ((s.size + 1) / 3) p))
          (tripleOf s (rToIdx ((s.size + 1) / 3) q))) ∧
      (R.getD p 0 = R.getD q 0 ↔
        tripleOf s (rToIdx ((s.size + 1) / 3) p) =
          tripleOf s (rToIdx ((s.size + 1) / 3) q))) :
    ∀ p q, p < R.size → q < R.size → p ≠ (s.size + 1) / 3 → q ≠ (s.size + 1) / 3 →
      (R.toList.drop p < R.toList.drop q ↔
        s.toList.drop (rToIdx ((s.size + 1) / 3) p) <
          s.toList.drop (rToIdx ((s.size + 1) / 3) q)) := by
  set n := s.size
  set n1 := (n + 1) / 3
  set n2 := n / 3
  have hRpos : ∀ t (ht : t < R.size), 1 ≤ R[t]'ht := by
    intro t ht
    have hg : R.getD t 0 = R[t]'ht := by
      rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem ht, Option.getD_some]
    by_cases htn : t = n1
    · subst htn; rw [← hg, hsep]
    · have := hge2 t ht htn; omega
  have hr_lt : ∀ p, p < R.size → p ≠ n1 → rToIdx n1 p < n := by
    intro p hp hpn
    unfold rToIdx
    split_ifs <;> omega
  suffices h : ∀ k p q, R.size - p ≤ k →
      p < R.size → q < R.size → p ≠ n1 → q ≠ n1 →
      (R.toList.drop p < R.toList.drop q ↔
        s.toList.drop (rToIdx n1 p) < s.toList.drop (rToIdx n1 q)) by
    intro p q hp hq hpn hqn
    exact h (R.size - p) p q le_rfl hp hq hpn hqn
  intro k
  induction k with
  | zero => intro p _ hk hp; omega
  | succ k ih =>
    intro p q hpk hp hq hpn hqn
    set i := rToIdx n1 p
    set j := rToIdx n1 q
    have hi : i < n := hr_lt p hp hpn
    have hj : j < n := hr_lt q hq hqn
    rw [drop_lt_one_step hRpos, drop_lt_iff_triple hpos]
    obtain ⟨hlt_iff, heq_iff⟩ := hord p q hp hq hpn hqn
    rw [hlt_iff, heq_iff]
    refine or_congr Iff.rfl (and_congr_right fun hteq => ?_)
    have hnext_p : i + 3 < n → p + 1 < R.size ∧ p + 1 ≠ n1 ∧ rToIdx n1 (p + 1) = i + 3 := by
      intro hi3
      dsimp only [i, rToIdx] at hi3 ⊢
      split_ifs at hi3 ⊢ <;> omega
    have hnext_q : j + 3 < n → q + 1 < R.size ∧ q + 1 ≠ n1 ∧ rToIdx n1 (q + 1) = j + 3 := by
      intro hj3
      dsimp only [j, rToIdx] at hj3 ⊢
      split_ifs at hj3 ⊢ <;> omega
    by_cases hi3 : i + 3 < n <;> by_cases hj3 : j + 3 < n
    · obtain ⟨hp1, hpn1, hrp1⟩ := hnext_p hi3
      obtain ⟨hq1, hqn1, hrq1⟩ := hnext_q hj3
      rw [ih (p + 1) (q + 1) (by omega) hp1 hq1 hpn1 hqn1, hrp1, hrq1]
    · have hnil_j : s.toList.drop (j + 3) = [] :=
        List.drop_eq_nil_of_le (show s.toList.length ≤ j + 3 by simp; omega)
      obtain ⟨hp1, hpn1, _⟩ := hnext_p hi3
      have hRp1 : 2 ≤ R.getD (p + 1) 0 := hge2 (p + 1) hp1 hpn1
      have hRq1 : R.getD (q + 1) 0 ≤ 1 := by
        by_cases hqn1 : q + 1 = n1
        · rw [hqn1, hsep]
        · have hqend : R.size ≤ q + 1 := by
            dsimp only [j, rToIdx] at hj3; split_ifs at hj3 <;> omega
          rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_none hqend, Option.getD_none]
          omega
      rw [hnil_j, drop_lt_one_step hRpos]
      constructor
      · rintro (h | ⟨h, _⟩) <;> omega
      · intro h; exact False.elim (not_list_lt_nil _ h)
    · have hnil_i : s.toList.drop (i + 3) = [] :=
        List.drop_eq_nil_of_le (show s.toList.length ≤ i + 3 by simp; omega)
      have hcons_j : s.toList.drop (j + 3) = s[j + 3]'hj3 :: s.toList.drop (j + 4) := by
        rw [← List.cons_getElem_drop_succ (h := by simpa using hj3)]; rfl
      obtain ⟨hq1, hqn1, _⟩ := hnext_q hj3
      have hRq1 : 2 ≤ R.getD (q + 1) 0 := hge2 (q + 1) hq1 hqn1
      have hRp1 : R.getD (p + 1) 0 ≤ 1 := by
        by_cases hpn1 : p + 1 = n1
        · rw [hpn1, hsep]
        · have hpend : R.size ≤ p + 1 := by
            dsimp only [i, rToIdx] at hi3; split_ifs at hi3 <;> omega
          rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_none hpend, Option.getD_none]
          omega
      rw [hnil_i, hcons_j, drop_lt_one_step hRpos]
      exact ⟨fun _ => (List.lt_iff_lex_lt _ _).mpr List.Lex.nil, fun _ => Or.inl (by omega)⟩
    · have h1 : (i + 1 < n ↔ j + 1 < n) := by
        have hget : s.getD (i + 1) 0 = s.getD (j + 1) 0 := congrArg (fun t => t.2.1) hteq
        constructor <;> intro h
        · by_contra hno
          have hi1 : 1 ≤ s.getD (i + 1) 0 := by
            rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem h, Option.getD_some]
            exact hpos _ h
          have hj1 : s.getD (j + 1) 0 = 0 := by
            rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_none (by omega), Option.getD_none]
          omega
        · by_contra hno
          have hj1 : 1 ≤ s.getD (j + 1) 0 := by
            rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem h, Option.getD_some]
            exact hpos _ h
          have hi1 : s.getD (i + 1) 0 = 0 := by
            rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_none (by omega), Option.getD_none]
          omega
      have h2 : (i + 2 < n ↔ j + 2 < n) := by
        have hget : s.getD (i + 2) 0 = s.getD (j + 2) 0 := congrArg (fun t => t.2.2) hteq
        constructor <;> intro h
        · by_contra hno
          have hi2 : 1 ≤ s.getD (i + 2) 0 := by
            rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem h, Option.getD_some]
            exact hpos _ h
          have hj2 : s.getD (j + 2) 0 = 0 := by
            rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_none (by omega), Option.getD_none]
          omega
        · by_contra hno
          have hj2 : 1 ≤ s.getD (j + 2) 0 := by
            rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem h, Option.getD_some]
            exact hpos _ h
          have hi2 : s.getD (i + 2) 0 = 0 := by
            rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_none (by omega), Option.getD_none]
          omega
      have hij : i = j := by omega
      have hpq : p = q := by dsimp only [i, j, rToIdx] at hij; split_ifs at hij <;> omega
      simp only [hpq, hij, lt_irrefl]

/-- Build the list of all `mod 3 ≠ 0` indices in `s`. -/
def buildS12Loop (n1 n2 k : ℕ) (acc : Array ℕ) : CostM (Array ℕ) :=
  if k < n1 then
    (buildS12Loop n1 n2 (k + 1) (acc.push (3 * k + 1))).bind fun out => CostM.charge 2 out
  else if k < n1 + n2 then
    (buildS12Loop n1 n2 (k + 1) (acc.push (3 * (k - n1) + 2))).bind fun out => CostM.charge 2 out
  else
    CostM.charge 1 acc
termination_by n1 + n2 - k

/-- Assign lexicographic triple ranks into the DC3 reduced array `R`. -/
def fillRLoop (s : Array ℕ) (sorted12 : Array ℕ) (n1 i : ℕ)
    (prev : ℕ × ℕ × ℕ) (curName : ℕ) (R : Array ℕ) : CostM (Array ℕ) :=
  if h : i < sorted12.size then
    let idx := sorted12[i]'h
    let tr := tripleOf s idx
    let nextName := if i = 0 ∨ tr = prev then curName else curName + 1
    let p := idxToR n1 idx
    (fillRLoop s sorted12 n1 (i + 1) tr nextName (R.setIfInBounds p nextName)).bind fun out =>
      CostM.charge 6 out
  else
    CostM.charge 1 R
termination_by sorted12.size - i

/-- Extract `sa12` and its 1-based inverse rank table `rank12` from `saR`. -/
def extractSA12Loop (saR : Array ℕ) (n1 j : ℕ)
    (sa12 rank12 : Array ℕ) : CostM (Array ℕ × Array ℕ) :=
  if h : j + 1 < saR.size then
    let idx := rToIdx n1 (saR[j + 1]'h)
    (extractSA12Loop saR n1 (j + 1) (sa12.push idx) (rank12.setIfInBounds idx (j + 1))).bind
      fun out => CostM.charge 4 out
  else
    CostM.charge 1 (sa12, rank12)
termination_by saR.size - (j + 1)

/-- Collect `mod 3 = 0` indices sorted by their next suffix `s[i+1..]`. -/
def collectS0Loop (sa12 : Array ℕ) (j : ℕ) (acc : Array ℕ) : CostM (Array ℕ) :=
  if h : j < sa12.size then
    let idx := sa12[j]'h
    let acc' := if idx % 3 = 1 then acc.push (idx - 1) else acc
    (collectS0Loop sa12 (j + 1) acc').bind fun out => CostM.charge 3 out
  else
    CostM.charge 1 acc
termination_by sa12.size - j

/-- Constant-time lexicographic comparison between a `mod 3 = 0` and `mod 3 ≠ 0` suffix. -/
def cmp012 (s rank12 : Array ℕ) (i0 i12 : ℕ) : Bool :=
  if i12 % 3 = 1 then
    s.getD i0 0 < s.getD i12 0 ∨
    (s.getD i0 0 = s.getD i12 0 ∧ rank12.getD (i0 + 1) 0 < rank12.getD (i12 + 1) 0)
  else
    s.getD i0 0 < s.getD i12 0 ∨
    (s.getD i0 0 = s.getD i12 0 ∧ s.getD (i0 + 1) 0 < s.getD (i12 + 1) 0) ∨
    (s.getD i0 0 = s.getD i12 0 ∧ s.getD (i0 + 1) 0 = s.getD (i12 + 1) 0 ∧
      rank12.getD (i0 + 2) 0 < rank12.getD (i12 + 2) 0)

/-- Linear-time merge of sorted `mod 3 = 0` and `mod 3 ≠ 0` suffix arrays. -/
def mergeSA012 (s rank12 sa0 sa12 : Array ℕ) (p0 p12 : ℕ) (acc : Array ℕ) :
    CostM (Array ℕ) :=
  if h0 : p0 < sa0.size then
    if h12 : p12 < sa12.size then
      let i0 := sa0[p0]'h0
      let i12 := sa12[p12]'h12
      if cmp012 s rank12 i0 i12 then
        (mergeSA012 s rank12 sa0 sa12 (p0 + 1) p12 (acc.push i0)).bind fun out => CostM.charge 6 out
      else
        (mergeSA012 s rank12 sa0 sa12 p0 (p12 + 1) (acc.push i12)).bind fun out =>
          CostM.charge 6 out
    else
      (mergeSA012 s rank12 sa0 sa12 (p0 + 1) p12 (acc.push (sa0[p0]'h0))).bind fun out =>
        CostM.charge 3 out
  else if h12 : p12 < sa12.size then
    (mergeSA012 s rank12 sa0 sa12 p0 (p12 + 1) (acc.push (sa12[p12]'h12))).bind fun out =>
      CostM.charge 3 out
  else
    CostM.charge 1 acc
termination_by (sa0.size - p0) + (sa12.size - p12)


/-! ## DC3 Loop Specifications & Exactness Proof -/

/-- Lexicographic weak order on length-3 natural-number triples. -/
@[expose] def tripleLe (a b : ℕ × ℕ × ℕ) : Prop :=
  tripleLt a b ∨ a = b

/-- Irreflexivity of `tripleLt`. -/
theorem tripleLt_irrefl (a : ℕ × ℕ × ℕ) : ¬tripleLt a a := by
  unfold tripleLt; omega

private theorem tripleLt_asymm {a b : ℕ × ℕ × ℕ} (h : tripleLt a b) : ¬tripleLt b a := by
  unfold tripleLt at *; omega

private theorem tripleLt_trans {a b c : ℕ × ℕ × ℕ}
    (h1 : tripleLt a b) (h2 : tripleLt b c) : tripleLt a c := by
  unfold tripleLt at *; omega

/-- Trichotomy of `tripleLt`. -/
theorem tripleLt_trichotomy (a b : ℕ × ℕ × ℕ) :
    tripleLt a b ∨ a = b ∨ tripleLt b a := by
  rcases a with ⟨a1, a2, a3⟩; rcases b with ⟨b1, b2, b3⟩
  unfold tripleLt; dsimp only
  by_cases h1 : a1 < b1
  · exact Or.inl (Or.inl h1)
  · by_cases h1' : b1 < a1
    · exact Or.inr (Or.inr (Or.inl h1'))
    · have e1 : a1 = b1 := by omega
      by_cases h2 : a2 < b2
      · exact Or.inl (Or.inr (Or.inl ⟨e1, h2⟩))
      · by_cases h2' : b2 < a2
        · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨e1.symm, h2'⟩)))
        · have e2 : a2 = b2 := by omega
          by_cases h3 : a3 < b3
          · exact Or.inl (Or.inr (Or.inr ⟨e1, e2, h3⟩))
          · by_cases h3' : b3 < a3
            · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨e1.symm, e2.symm, h3'⟩)))
            · have e3 : a3 = b3 := by omega
              exact Or.inr (Or.inl (by rw [e1, e2, e3]))

/-- Specification of `buildS12Loop`. -/
theorem buildS12Loop_spec (n1 n2 : ℕ) :
    ∀ k acc, k ≤ n1 + n2 → acc.size = k →
      (∀ p < k, acc.getD p 0 = if p < n1 then 3 * p + 1 else 3 * (p - n1) + 2) →
      let res := buildS12Loop n1 n2 k acc
      res.val.size = n1 + n2 ∧
      res.cost ≤ 2 * (n1 + n2 - k) + 1 ∧
      ∀ p < n1 + n2, res.val.getD p 0 = if p < n1 then 3 * p + 1 else 3 * (p - n1) + 2 := by
  intro k
  induction hrem : n1 + n2 - k generalizing k with
  | zero =>
    intro acc hk hsz hprev
    have heq : k = n1 + n2 := by omega
    subst heq
    rw [buildS12Loop]
    simp only [show ¬(n1 + n2 < n1) by omega, lt_irrefl, ↓reduceIte,
      CostM.val_charge, CostM.cost_charge]
    exact ⟨hsz, by omega, hprev⟩
  | succ rem ih =>
    intro acc hk hsz hprev
    rw [buildS12Loop]
    by_cases hk1 : k < n1
    · simp only [hk1, ↓reduceIte, CostM.val_bind, CostM.val_charge,
        CostM.cost_bind, CostM.cost_charge]
      have hprev' : ∀ p < k + 1, (acc.push (3 * k + 1)).getD p 0 =
          if p < n1 then 3 * p + 1 else 3 * (p - n1) + 2 := by
        intro p hp
        by_cases hpk : p < k
        · rw [array_getD_push_lt acc _ 0 (by omega)]; exact hprev p hpk
        · have : p = k := by omega
          subst this
          rw [array_getD_push_eq acc _ 0 hsz.symm]; simp only [hk1, ↓reduceIte]
      obtain ⟨h1, h2, h3⟩ := ih (k + 1) (by omega) (acc.push (3 * k + 1)) (by omega)
        (by rw [Array.size_push, hsz]) hprev'
      exact ⟨h1, by omega, h3⟩
    · have hk2 : k < n1 + n2 := by omega
      simp only [hk1, hk2, ↓reduceIte, CostM.val_bind, CostM.val_charge,
        CostM.cost_bind, CostM.cost_charge]
      have hprev' : ∀ p < k + 1, (acc.push (3 * (k - n1) + 2)).getD p 0 =
          if p < n1 then 3 * p + 1 else 3 * (p - n1) + 2 := by
        intro p hp
        by_cases hpk : p < k
        · rw [array_getD_push_lt acc _ 0 (by omega)]; exact hprev p hpk
        · have : p = k := by omega
          subst this
          rw [array_getD_push_eq acc _ 0 hsz.symm]; simp only [hk1, ↓reduceIte]
      obtain ⟨h1, h2, h3⟩ := ih (k + 1) (by omega) (acc.push (3 * (k - n1) + 2)) (by omega)
        (by rw [Array.size_push, hsz]) hprev'
      exact ⟨h1, by omega, h3⟩

/-- Specification of `fillRLoop`. -/
theorem fillRLoop_spec (s sorted12 : Array ℕ) (n1 : ℕ)
    (hpw : sorted12.toList.Pairwise fun x y => tripleLe (tripleOf s x) (tripleOf s y))
    (hmem : ∀ j (hj : j < sorted12.size),
      idxToR n1 (sorted12[j]'hj) ≠ n1)
    (hinj : ∀ j₁ j₂ (h₁ : j₁ < sorted12.size) (h₂ : j₂ < sorted12.size),
      idxToR n1 (sorted12[j₁]'h₁) = idxToR n1 (sorted12[j₂]'h₂) → j₁ = j₂) :
    ∀ i prev curName (R : Array ℕ), i ≤ sorted12.size →
      (∀ j (hj : j < sorted12.size), idxToR n1 (sorted12[j]'hj) < R.size) →
      R.getD n1 0 = 1 →
      2 ≤ curName → curName ≤ max 2 (i + 1) →
      (0 < i → prev = tripleOf s (sorted12.getD (i - 1) 0)) →
      (∀ j < i,
        2 ≤ R.getD (idxToR n1 (sorted12.getD j 0)) 0 ∧
        R.getD (idxToR n1 (sorted12.getD j 0)) 0 ≤ curName ∧
        (R.getD (idxToR n1 (sorted12.getD j 0)) 0 = curName ↔
          tripleOf s (sorted12.getD j 0) = prev)) →
      (∀ j₁ j₂, j₁ < i → j₂ < i →
        (R.getD (idxToR n1 (sorted12.getD j₁ 0)) 0 <
            R.getD (idxToR n1 (sorted12.getD j₂ 0)) 0 ↔
          tripleLt (tripleOf s (sorted12.getD j₁ 0)) (tripleOf s (sorted12.getD j₂ 0)))) →
      let res := fillRLoop s sorted12 n1 i prev curName R
      res.val.size = R.size ∧
      res.cost ≤ 6 * (sorted12.size - i) + 1 ∧
      res.val.getD n1 0 = 1 ∧
      (∀ j < sorted12.size,
        2 ≤ res.val.getD (idxToR n1 (sorted12.getD j 0)) 0 ∧
        res.val.getD (idxToR n1 (sorted12.getD j 0)) 0 ≤ max 2 (sorted12.size + 1)) ∧
      (∀ j₁ j₂, j₁ < sorted12.size → j₂ < sorted12.size →
        (res.val.getD (idxToR n1 (sorted12.getD j₁ 0)) 0 <
            res.val.getD (idxToR n1 (sorted12.getD j₂ 0)) 0 ↔
          tripleLt (tripleOf s (sorted12.getD j₁ 0)) (tripleOf s (sorted12.getD j₂ 0)))) := by
  have hgetD_s : ∀ j (hj : j < sorted12.size), sorted12.getD j 0 = sorted12[j]'hj := by
    intro j hj
    rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hj, Option.getD_some]
  have hmono : ∀ j₁ j₂ (h₁ : j₁ < sorted12.size) (h₂ : j₂ < sorted12.size),
      j₁ ≤ j₂ →
      tripleLe (tripleOf s (sorted12.getD j₁ 0)) (tripleOf s (sorted12.getD j₂ 0)) := by
    intro j₁ j₂ h₁ h₂ hle
    by_cases heq : j₁ = j₂
    · subst heq; exact Or.inr rfl
    · have hlt : j₁ < j₂ := by omega
      have hpw' :=
        List.pairwise_iff_getElem.mp hpw j₁ j₂ (by simpa using h₁) (by simpa using h₂) hlt
      simpa [Array.getElem_toList, hgetD_s j₁ h₁, hgetD_s j₂ h₂] using hpw'
  intro i
  induction hrem : sorted12.size - i generalizing i with
  | zero =>
    intro prev curName R hi hltR hsep hc2 hcle _ hprev hord
    have heq : i = sorted12.size := by omega
    subst heq
    rw [fillRLoop]
    simp only [lt_irrefl, ↓reduceDIte, CostM.val_charge, CostM.cost_charge]
    refine ⟨trivial, by omega, hsep, fun j hj => ?_, hord⟩
    obtain ⟨h1, h2, _⟩ := hprev j hj
    exact ⟨h1, by omega⟩
  | succ rem ih =>
    intro prev curName R hi hltR hsep hc2 hcle hprevVal hprev hord
    have hilt : i < sorted12.size := by omega
    rw [fillRLoop]
    simp only [hilt, ↓reduceDIte, CostM.val_bind, CostM.val_charge,
      CostM.cost_bind, CostM.cost_charge]
    set idx := sorted12[i]'hilt
    set tr := tripleOf s idx
    set nextName := if i = 0 ∨ tr = prev then curName else curName + 1
    set p := idxToR n1 idx
    set R' := R.setIfInBounds p nextName
    have hRsz' : R'.size = R.size := Array.size_setIfInBounds
    have hp_lt : p < R.size := hltR i hilt
    have hp_ne : p ≠ n1 := hmem i hilt
    have hsep' : R'.getD n1 0 = 1 := by
      rw [array_getD_setIfInBounds R p nextName 0 hp_lt n1]
      simp only [hp_ne, ↓reduceIte, hsep]
    have hget_R' : ∀ j, j < i + 1 →
        R'.getD (idxToR n1 (sorted12.getD j 0)) 0 =
          if j = i then nextName else R.getD (idxToR n1 (sorted12.getD j 0)) 0 := by
      intro j hj
      have hjlt : j < sorted12.size := by omega
      rw [array_getD_setIfInBounds R p nextName 0 hp_lt _]
      by_cases hji : j = i
      · subst hji; simp [p, idx, hgetD_s j hilt]
      · have hne : p ≠ idxToR n1 (sorted12.getD j 0) := by
          intro heq
          rw [hgetD_s j hjlt] at heq
          exact hji (hinj j i hjlt hilt heq.symm)
        simp only [hji, hne, ↓reduceIte]
    have hprev' : ∀ j < i + 1,
        2 ≤ R'.getD (idxToR n1 (sorted12.getD j 0)) 0 ∧
        R'.getD (idxToR n1 (sorted12.getD j 0)) 0 ≤ nextName ∧
        (R'.getD (idxToR n1 (sorted12.getD j 0)) 0 = nextName ↔
          tripleOf s (sorted12.getD j 0) = tr) := by
      intro j hj
      rw [hget_R' j hj]
      by_cases hji : j = i
      · subst hji
        simp only [↓reduceIte, hgetD_s j hilt]
        have h2 : 2 ≤ nextName := by dsimp only [nextName]; split_ifs <;> omega
        exact ⟨h2, le_rfl, ⟨fun _ => rfl, fun _ => trivial⟩⟩
      · simp only [hji, ↓reduceIte]
        have hjlt : j < i := by omega
        obtain ⟨h1, h2, h3⟩ := hprev j hjlt
        have hipos : 0 < i := by omega
        have hpv : prev = tripleOf s (sorted12.getD (i - 1) 0) := hprevVal hipos
        have hle_pv : tripleLe (tripleOf s (sorted12.getD j 0)) prev := by
          rw [hpv]; exact hmono j (i - 1) (by omega) (by omega) (by omega)
        have htr_eq : tripleOf s (sorted12.getD i 0) = tr := by rw [hgetD_s i hilt]
        have hpv_le_tr : tripleLe prev tr := by
          rw [hpv, ← htr_eq]; exact hmono (i - 1) i (by omega) hilt (by omega)
        by_cases hteq : tr = prev
        · have hnn : nextName = curName := by simp [nextName, hteq]
          rw [hnn, hteq]; exact ⟨h1, h2, h3⟩
        · have hnn : nextName = curName + 1 := by simp [nextName, show i ≠ 0 by omega, hteq]
          rw [hnn]
          have hne_tr : tripleOf s (sorted12.getD j 0) ≠ tr := by
            intro heq
            rcases hpv_le_tr with hlt | heq'
            · rcases hle_pv with hlt' | heq''
              · rw [heq] at hlt'; exact tripleLt_asymm hlt hlt'
              · rw [heq] at heq''; exact hteq heq''
            · exact hteq heq'.symm
          exact ⟨h1, by omega, ⟨fun h => by omega, fun h => absurd h hne_tr⟩⟩
    have hord' : ∀ j₁ j₂, j₁ < i + 1 → j₂ < i + 1 →
        (R'.getD (idxToR n1 (sorted12.getD j₁ 0)) 0 <
            R'.getD (idxToR n1 (sorted12.getD j₂ 0)) 0 ↔
          tripleLt (tripleOf s (sorted12.getD j₁ 0)) (tripleOf s (sorted12.getD j₂ 0))) := by
      intro j₁ j₂ h₁ h₂
      rw [hget_R' j₁ h₁, hget_R' j₂ h₂]
      by_cases h1i : j₁ = i <;> by_cases h2i : j₂ = i
      · subst h1i; subst h2i; simp [tripleLt_irrefl]
      · subst h1i
        simp only [↓reduceIte, h2i]
        have hj2 : j₂ < j₁ := by omega
        obtain ⟨_, h2le, _⟩ := hprev j₂ hj2
        have hle_j2 := hmono j₂ j₁ (by omega) hilt (by omega)
        have hnn_ge : curName ≤ nextName := by dsimp only [nextName]; split_ifs <;> omega
        refine ⟨fun h => by omega, fun hlt => ?_⟩
        rcases hle_j2 with hlt2 | heq2
        · exact absurd hlt2 (tripleLt_asymm hlt)
        · rw [heq2] at hlt; exact absurd hlt (tripleLt_irrefl _)
      · subst h2i
        simp only [h1i, ↓reduceIte]
        have hj1 : j₁ < j₂ := by omega
        obtain ⟨_, h1le, h1eq⟩ := hprev j₁ hj1
        have hipos : 0 < j₂ := by omega
        have hpv : prev = tripleOf s (sorted12.getD (j₂ - 1) 0) := hprevVal hipos
        have hle_pv : tripleLe (tripleOf s (sorted12.getD j₁ 0)) prev := by
          rw [hpv]; exact hmono j₁ (j₂ - 1) (by omega) (by omega) (by omega)
        have htr_eq : tripleOf s (sorted12.getD j₂ 0) = tr := by rw [hgetD_s j₂ hilt]
        have hpv_le_tr : tripleLe prev tr := by
          rw [hpv, ← htr_eq]; exact hmono (j₂ - 1) j₂ (by omega) hilt (by omega)
        rw [htr_eq]
        by_cases hteq : tr = prev
        · have hnn : nextName = curName := by simp [nextName, hteq]
          rw [hnn, hteq]
          constructor
          · intro hlt
            rcases hle_pv with h | heq
            · exact h
            · have := h1eq.mpr heq; omega
          · intro hlt
            have hne : R.getD (idxToR n1 (sorted12.getD j₁ 0)) 0 ≠ curName := fun h => by
              have := h1eq.mp h; rw [this] at hlt; exact tripleLt_irrefl _ hlt
            omega
        · have hnn : nextName = curName + 1 := by simp [nextName, show j₂ ≠ 0 by omega, hteq]
          rw [hnn]
          refine ⟨fun _ => ?_, fun _ => by omega⟩
          rcases hpv_le_tr with hlt | heq
          · rcases hle_pv with hlt' | heq'
            · exact tripleLt_trans hlt' hlt
            · rwa [heq']
          · exact absurd heq.symm hteq
      · simp only [h1i, h2i, ↓reduceIte]
        exact hord j₁ j₂ (by omega) (by omega)
    have hnn2 : 2 ≤ nextName := by dsimp only [nextName]; split_ifs <;> omega
    have hnn_le : nextName ≤ max 2 (i + 1 + 1) := by dsimp only [nextName]; split_ifs <;> omega
    obtain ⟨h1, h2, h3, h4, h5⟩ :=
      ih (i + 1) (by omega) tr nextName R' (by omega)
        (fun j hj => by rw [hRsz']; exact hltR j hj) hsep' hnn2 hnn_le
        (fun _ => by simp only [Nat.add_sub_cancel]; rw [hgetD_s i hilt]) hprev' hord'
    exact ⟨by rw [h1, hRsz'], by omega, h3, h4, h5⟩

/-- Specification of `extractSA12Loop`. -/
theorem extractSA12Loop_spec (saR : Array ℕ) (n1 n : ℕ)
    (hsaR_sz : saR.size = n1 + n / 3 + 1)
    (hn1 : n1 = (n + 1) / 3)
    (hsaR_valid : ∀ j (hj : j + 1 < saR.size),
      saR[j + 1]'hj < saR.size ∧ saR[j + 1]'hj ≠ n1)
    (hsaR_inj : ∀ j₁ j₂ (h₁ : j₁ + 1 < saR.size) (h₂ : j₂ + 1 < saR.size),
      saR[j₁ + 1]'h₁ = saR[j₂ + 1]'h₂ → j₁ = j₂) :
    ∀ j (sa12 rank12 : Array ℕ), j ≤ saR.size - 1 →
      sa12.size = j → rank12.size = n + 3 →
      (∀ t < j, sa12.getD t 0 = rToIdx n1 (saR.getD (t + 1) 0)) →
      (∀ t < j, rank12.getD (rToIdx n1 (saR.getD (t + 1) 0)) 0 = t + 1) →
      (∀ idx, (∀ t < j, idx ≠ rToIdx n1 (saR.getD (t + 1) 0)) → rank12.getD idx 0 = 0) →
      let res := extractSA12Loop saR n1 j sa12 rank12
      res.val.1.size = saR.size - 1 ∧
      res.val.2.size = n + 3 ∧
      res.cost ≤ 4 * (saR.size - 1 - j) + 1 ∧
      (∀ t < saR.size - 1, res.val.1.getD t 0 = rToIdx n1 (saR.getD (t + 1) 0)) ∧
      (∀ t < saR.size - 1, res.val.2.getD (rToIdx n1 (saR.getD (t + 1) 0)) 0 = t + 1) ∧
      (∀ idx, (∀ t < saR.size - 1, idx ≠ rToIdx n1 (saR.getD (t + 1) 0)) →
        res.val.2.getD idx 0 = 0) := by
  have hr_lt : ∀ t (ht : t + 1 < saR.size), rToIdx n1 (saR[t + 1]'ht) < n := by
    intro t ht
    obtain ⟨h1, h2⟩ := hsaR_valid t ht
    unfold rToIdx; split_ifs <;> omega
  have hr_inj : ∀ t₁ t₂ (h₁ : t₁ + 1 < saR.size) (h₂ : t₂ + 1 < saR.size),
      rToIdx n1 (saR[t₁ + 1]'h₁) = rToIdx n1 (saR[t₂ + 1]'h₂) → t₁ = t₂ := by
    intro t₁ t₂ h₁ h₂ heq
    obtain ⟨a1, a2⟩ := hsaR_valid t₁ h₁
    obtain ⟨b1, b2⟩ := hsaR_valid t₂ h₂
    have hp : saR[t₁ + 1]'h₁ = saR[t₂ + 1]'h₂ := by
      unfold rToIdx at heq; split_ifs at heq <;> omega
    exact hsaR_inj t₁ t₂ h₁ h₂ hp
  have hgetD_saR : ∀ t (ht : t + 1 < saR.size), saR.getD (t + 1) 0 = saR[t + 1]'ht := by
    intro t ht
    rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem ht, Option.getD_some]
  intro j
  induction hrem : saR.size - 1 - j generalizing j with
  | zero =>
    intro sa12 rank12 hj hsz1 hsz2 hsa hpos hzero
    have heq : j = saR.size - 1 := by omega
    subst heq
    rw [extractSA12Loop]
    simp only [show ¬(saR.size - 1 + 1 < saR.size) by omega, ↓reduceDIte,
      CostM.val_charge, CostM.cost_charge]
    exact ⟨hsz1, hsz2, by omega, hsa, hpos, hzero⟩
  | succ rem ih =>
    intro sa12 rank12 hj hsz1 hsz2 hsa hpos hzero
    have hjlt : j + 1 < saR.size := by omega
    rw [extractSA12Loop]
    simp only [hjlt, ↓reduceDIte, CostM.val_bind, CostM.val_charge,
      CostM.cost_bind, CostM.cost_charge]
    set idx := rToIdx n1 (saR[j + 1]'hjlt)
    have hidx_lt : idx < rank12.size := by have := hr_lt j hjlt; omega
    have hsa' : ∀ t < j + 1, (sa12.push idx).getD t 0 = rToIdx n1 (saR.getD (t + 1) 0) := by
      intro t ht
      by_cases htj : t < j
      · rw [array_getD_push_lt sa12 _ 0 (by omega)]; exact hsa t htj
      · have : t = j := by omega
        subst this
        rw [array_getD_push_eq sa12 _ 0 hsz1.symm, hgetD_saR t hjlt]
    have hpos' : ∀ t < j + 1,
        (rank12.setIfInBounds idx (j + 1)).getD (rToIdx n1 (saR.getD (t + 1) 0)) 0 = t + 1 := by
      intro t ht
      rw [array_getD_setIfInBounds rank12 idx (j + 1) 0 hidx_lt _]
      by_cases htj : t = j
      · subst htj; simp [idx, hgetD_saR t hjlt]
      · have htlt : t + 1 < saR.size := by omega
        have hne : idx ≠ rToIdx n1 (saR.getD (t + 1) 0) := by
          rw [hgetD_saR t htlt]
          intro heq; exact htj (hr_inj t j htlt hjlt heq.symm)
        simp only [hne, ↓reduceIte]
        exact hpos t (by omega)
    have hzero' : ∀ x, (∀ t < j + 1, x ≠ rToIdx n1 (saR.getD (t + 1) 0)) →
        (rank12.setIfInBounds idx (j + 1)).getD x 0 = 0 := by
      intro x hx
      rw [array_getD_setIfInBounds rank12 idx (j + 1) 0 hidx_lt x]
      have hne : idx ≠ x := by
        have hxj := hx j (by omega)
        rw [hgetD_saR j hjlt] at hxj
        exact Ne.symm hxj
      simp only [hne, ↓reduceIte]
      exact hzero x (fun t ht => hx t (by omega))
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ :=
      ih (j + 1) (by omega) (sa12.push idx) (rank12.setIfInBounds idx (j + 1)) (by omega)
        (by rw [Array.size_push, hsz1]) (by rw [Array.size_setIfInBounds, hsz2])
        hsa' hpos' hzero'
    exact ⟨h1, h2, by omega, h4, h5, h6⟩

/-- Specification of `collectS0Loop`. -/
theorem collectS0Loop_spec (sa12 : Array ℕ) :
    ∀ j (acc : Array ℕ), j ≤ sa12.size →
      let res := collectS0Loop sa12 j acc
      res.val.toList = acc.toList ++
        (sa12.toList.drop j).filterMap (fun idx => if idx % 3 = 1 then some (idx - 1) else none) ∧
      res.cost ≤ 3 * (sa12.size - j) + 1 := by
  intro j
  induction hrem : sa12.size - j generalizing j with
  | zero =>
    intro acc hj
    have heq : j = sa12.size := by omega
    subst heq
    rw [collectS0Loop]
    simp only [lt_irrefl, ↓reduceDIte, CostM.val_charge, CostM.cost_charge,
      List.drop_eq_nil_of_le (show sa12.toList.length ≤ sa12.size by simp),
      List.filterMap_nil, List.append_nil]
    exact ⟨trivial, by omega⟩
  | succ rem ih =>
    intro acc hj
    have hjlt : j < sa12.size := by omega
    rw [collectS0Loop]
    simp only [hjlt, ↓reduceDIte, CostM.val_bind, CostM.val_charge,
      CostM.cost_bind, CostM.cost_charge]
    have hdrop : sa12.toList.drop j = sa12[j]'hjlt :: sa12.toList.drop (j + 1) := by
      rw [← List.cons_getElem_drop_succ (h := by simpa using hjlt)]; rfl
    set acc' := if sa12[j]'hjlt % 3 = 1 then acc.push (sa12[j]'hjlt - 1) else acc
    obtain ⟨hval, hcost⟩ := ih (j + 1) (by omega) acc' (by omega)
    refine ⟨?_, by omega⟩
    rw [hval, hdrop, List.filterMap_cons]
    by_cases hm : sa12[j]'hjlt % 3 = 1
    · simp only [acc', hm, ↓reduceIte, Array.toList_push, List.append_assoc,
        List.singleton_append]
    · simp only [acc', hm, ↓reduceIte]

/-- Correctness of constant-time comparison `cmp012`. -/
theorem cmp012_spec {s rank12 : Array ℕ}
    (hpos : ∀ t (ht : t < s.size), 1 ≤ s[t]'ht)
    (hrank_pos : ∀ x, x < s.size → x % 3 ≠ 0 → 1 ≤ rank12.getD x 0)
    (hrank_zero : ∀ x, s.size ≤ x → rank12.getD x 0 = 0)
    (hrank_ord : ∀ a b, a < s.size → b < s.size → a % 3 ≠ 0 → b % 3 ≠ 0 →
      (rank12.getD a 0 < rank12.getD b 0 ↔ s.toList.drop a < s.toList.drop b))
    {i0 i12 : ℕ} (hi0 : i0 < s.size) (h0 : i0 % 3 = 0)
    (hi12 : i12 < s.size) (h12 : i12 % 3 ≠ 0) :
    cmp012 s rank12 i0 i12 = true ↔ s.toList.drop i0 < s.toList.drop i12 := by
  have hrank_ext : ∀ a b, a ≤ s.size → b ≤ s.size → a ≠ b →
      (a < s.size → a % 3 ≠ 0) → (b < s.size → b % 3 ≠ 0) →
      (rank12.getD a 0 < rank12.getD b 0 ↔ s.toList.drop a < s.toList.drop b) := by
    intro a b ha hb hne ha3 hb3
    by_cases halt : a < s.size <;> by_cases hblt : b < s.size
    · exact hrank_ord a b halt hblt (ha3 halt) (hb3 hblt)
    · have hbe : b = s.size := by omega
      subst hbe
      have h1 := hrank_pos a halt (ha3 halt)
      have h2 := hrank_zero s.size le_rfl
      rw [List.drop_eq_nil_of_le (show s.toList.length ≤ s.size by simp)]
      constructor
      · intro h; omega
      · intro h; exact False.elim (not_list_lt_nil _ h)
    · have hae : a = s.size := by omega
      subst hae
      have h1 := hrank_zero s.size le_rfl
      have h2 := hrank_pos b hblt (hb3 hblt)
      rw [List.drop_eq_nil_of_le (show s.toList.length ≤ s.size by simp),
        ← List.cons_getElem_drop_succ (h := by simpa using hblt)]
      exact ⟨fun _ => (List.lt_iff_lex_lt _ _).mpr List.Lex.nil, fun _ => by omega⟩
    · omega
  unfold cmp012
  by_cases hm1 : i12 % 3 = 1
  · simp only [hm1, ↓reduceIte, decide_eq_true_eq]
    rw [drop_lt_one_step hpos]
    refine or_congr Iff.rfl (and_congr Iff.rfl ?_)
    exact hrank_ext (i0 + 1) (i12 + 1) (by omega) (by omega) (by omega)
      (fun _ => by omega) (fun _ => by omega)
  · simp only [hm1, ↓reduceIte, decide_eq_true_eq]
    rw [drop_lt_iff_two_step hpos]
    refine or_congr Iff.rfl (or_congr Iff.rfl (and_congr Iff.rfl (and_congr_right fun h1eq => ?_)))
    have h1lt : i0 + 1 < s.size ∧ i12 + 1 < s.size := by
      have hiff : i0 + 1 < s.size ↔ i12 + 1 < s.size := by
        constructor <;> intro h
        · by_contra hno
          have hA : 1 ≤ s.getD (i0 + 1) 0 := by
            rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem h, Option.getD_some]
            exact hpos _ h
          have hB : s.getD (i12 + 1) 0 = 0 := by
            rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_none (by omega), Option.getD_none]
          omega
        · by_contra hno
          have hB : 1 ≤ s.getD (i12 + 1) 0 := by
            rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem h, Option.getD_some]
            exact hpos _ h
          have hA : s.getD (i0 + 1) 0 = 0 := by
            rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_none (by omega), Option.getD_none]
          omega
      by_cases hA : i0 + 1 < s.size
      · exact ⟨hA, hiff.mp hA⟩
      · have hB : ¬(i12 + 1 < s.size) := fun h => hA (hiff.mpr h)
        omega
    exact hrank_ext (i0 + 2) (i12 + 2) (by omega) (by omega) (by omega)
      (fun _ => by omega) (fun _ => by omega)

/-- Specification of `mergeSA012`. -/
theorem mergeSA012_spec (s rank12 sa0 sa12 : Array ℕ)
    (hcmp : ∀ i0 ∈ sa0.toList, ∀ i12 ∈ sa12.toList,
      (cmp012 s rank12 i0 i12 = true ↔ s.toList.drop i0 < s.toList.drop i12) ∧
      s.toList.drop i0 ≠ s.toList.drop i12)
    (hpw0 : sa0.toList.Pairwise fun a b => s.toList.drop a < s.toList.drop b)
    (hpw12 : sa12.toList.Pairwise fun a b => s.toList.drop a < s.toList.drop b) :
    ∀ p0 p12 (acc : Array ℕ), p0 ≤ sa0.size → p12 ≤ sa12.size →
      acc.toList.Pairwise (fun a b => s.toList.drop a < s.toList.drop b) →
      (∀ x ∈ acc.toList, ∀ y ∈ sa0.toList.drop p0, s.toList.drop x < s.toList.drop y) →
      (∀ x ∈ acc.toList, ∀ y ∈ sa12.toList.drop p12, s.toList.drop x < s.toList.drop y) →
      let res := mergeSA012 s rank12 sa0 sa12 p0 p12 acc
      res.val.toList.Perm (acc.toList ++ sa0.toList.drop p0 ++ sa12.toList.drop p12) ∧
      res.val.toList.Pairwise (fun a b => s.toList.drop a < s.toList.drop b) ∧
      res.cost ≤ 6 * ((sa0.size - p0) + (sa12.size - p12)) + 1 := by
  have hcmp_gt : ∀ i0 ∈ sa0.toList, ∀ i12 ∈ sa12.toList,
      cmp012 s rank12 i0 i12 = false → s.toList.drop i12 < s.toList.drop i0 := by
    intro i0 hi0 i12 hi12 hfalse
    obtain ⟨hiff, hne⟩ := hcmp i0 hi0 i12 hi12
    have hnot : ¬(s.toList.drop i0 < s.toList.drop i12) := by
      intro hlt; have := hiff.mpr hlt; rw [hfalse] at this; exact Bool.noConfusion this
    rcases lt_trichotomy (s.toList.drop i0) (s.toList.drop i12) with h | heq | h
    · exact absurd h hnot
    · exact absurd heq hne
    · exact h
  intro p0 p12 acc
  induction hrem : (sa0.size - p0) + (sa12.size - p12) generalizing p0 p12 acc with
  | zero =>
    intro hp0 hp12 hacc _ _
    have e0 : p0 = sa0.size := by omega
    have e12 : p12 = sa12.size := by omega
    subst e0; subst e12
    rw [mergeSA012]
    simp only [lt_irrefl, ↓reduceDIte, CostM.val_charge, CostM.cost_charge,
      List.drop_eq_nil_of_le (show sa0.toList.length ≤ sa0.size by simp),
      List.drop_eq_nil_of_le (show sa12.toList.length ≤ sa12.size by simp),
      List.append_nil]
    exact ⟨List.Perm.refl _, hacc, by omega⟩
  | succ rem ih =>
    intro hp0 hp12 hacc hacc0 hacc12
    rw [mergeSA012]
    by_cases h0 : p0 < sa0.size
    · simp only [h0, ↓reduceDIte]
      have hd0 : sa0.toList.drop p0 = sa0[p0]'h0 :: sa0.toList.drop (p0 + 1) := by
        rw [← List.cons_getElem_drop_succ (h := by simpa using h0)]; rfl
      have hpw0_drop : (sa0.toList.drop p0).Pairwise fun a b => s.toList.drop a < s.toList.drop b :=
        hpw0.sublist (List.drop_sublist p0 sa0.toList)
      rw [hd0, List.pairwise_cons] at hpw0_drop
      have hi0_mem : sa0[p0]'h0 ∈ sa0.toList := by
        rw [← Array.getElem_toList]; exact List.getElem_mem _
      by_cases h12 : p12 < sa12.size
      · simp only [h12, ↓reduceDIte]
        have hd12 : sa12.toList.drop p12 = sa12[p12]'h12 :: sa12.toList.drop (p12 + 1) := by
          rw [← List.cons_getElem_drop_succ (h := by simpa using h12)]; rfl
        have hpw12_drop : (sa12.toList.drop p12).Pairwise fun a b =>
            s.toList.drop a < s.toList.drop b :=
          hpw12.sublist (List.drop_sublist p12 sa12.toList)
        rw [hd12, List.pairwise_cons] at hpw12_drop
        have hi12_mem : sa12[p12]'h12 ∈ sa12.toList := by
          rw [← Array.getElem_toList]; exact List.getElem_mem _
        by_cases hc : cmp012 s rank12 (sa0[p0]'h0) (sa12[p12]'h12) = true
        · simp only [hc, ↓reduceIte, CostM.val_bind, CostM.val_charge,
            CostM.cost_bind, CostM.cost_charge]
          have hlt012 : s.toList.drop (sa0[p0]'h0) < s.toList.drop (sa12[p12]'h12) :=
            (hcmp _ hi0_mem _ hi12_mem).1.mp hc
          have hacc' : (acc.push (sa0[p0]'h0)).toList.Pairwise fun a b =>
              s.toList.drop a < s.toList.drop b := by
            rw [Array.toList_push, List.pairwise_append]
            refine ⟨hacc, List.pairwise_singleton _ _, fun x hx y hy => ?_⟩
            rw [List.mem_singleton.mp hy]
            exact hacc0 x hx _ (by rw [hd0]; exact List.mem_cons_self)
          have hacc0' : ∀ x ∈ (acc.push (sa0[p0]'h0)).toList,
              ∀ y ∈ sa0.toList.drop (p0 + 1), s.toList.drop x < s.toList.drop y := by
            intro x hx y hy
            rw [Array.toList_push, List.mem_append, List.mem_singleton] at hx
            rcases hx with hx | rfl
            · exact hacc0 x hx y (by rw [hd0]; exact List.mem_cons_of_mem _ hy)
            · exact hpw0_drop.1 y hy
          have hacc12' : ∀ x ∈ (acc.push (sa0[p0]'h0)).toList,
              ∀ y ∈ sa12.toList.drop p12, s.toList.drop x < s.toList.drop y := by
            intro x hx y hy
            rw [Array.toList_push, List.mem_append, List.mem_singleton] at hx
            rcases hx with hx | rfl
            · exact hacc12 x hx y hy
            · rw [hd12] at hy
              rcases List.mem_cons.mp hy with rfl | hy'
              · exact hlt012
              · exact lt_trans hlt012 (hpw12_drop.1 y hy')
          obtain ⟨h1, h2, h3⟩ :=
            ih (p0 + 1) p12 (acc.push (sa0[p0]'h0)) (by omega) (by omega) hp12 hacc' hacc0' hacc12'
          refine ⟨h1.trans ?_, h2, by omega⟩
          simp only [Array.toList_push, hd0, List.append_assoc, List.cons_append]
          exact List.Perm.refl _
        · have hcf : cmp012 s rank12 (sa0[p0]'h0) (sa12[p12]'h12) = false :=
            Bool.eq_false_iff.mpr hc
          simp only [hcf, Bool.false_eq_true, ↓reduceIte, CostM.val_bind, CostM.val_charge,
            CostM.cost_bind, CostM.cost_charge]
          have hlt120 : s.toList.drop (sa12[p12]'h12) < s.toList.drop (sa0[p0]'h0) :=
            hcmp_gt _ hi0_mem _ hi12_mem hcf
          have hacc' : (acc.push (sa12[p12]'h12)).toList.Pairwise fun a b =>
              s.toList.drop a < s.toList.drop b := by
            rw [Array.toList_push, List.pairwise_append]
            refine ⟨hacc, List.pairwise_singleton _ _, fun x hx y hy => ?_⟩
            rw [List.mem_singleton.mp hy]
            exact hacc12 x hx _ (by rw [hd12]; exact List.mem_cons_self)
          have hacc0' : ∀ x ∈ (acc.push (sa12[p12]'h12)).toList,
              ∀ y ∈ sa0.toList.drop p0, s.toList.drop x < s.toList.drop y := by
            intro x hx y hy
            rw [Array.toList_push, List.mem_append, List.mem_singleton] at hx
            rcases hx with hx | rfl
            · exact hacc0 x hx y hy
            · rw [hd0] at hy
              rcases List.mem_cons.mp hy with rfl | hy'
              · exact hlt120
              · exact lt_trans hlt120 (hpw0_drop.1 y hy')
          have hacc12' : ∀ x ∈ (acc.push (sa12[p12]'h12)).toList,
              ∀ y ∈ sa12.toList.drop (p12 + 1), s.toList.drop x < s.toList.drop y := by
            intro x hx y hy
            rw [Array.toList_push, List.mem_append, List.mem_singleton] at hx
            rcases hx with hx | rfl
            · exact hacc12 x hx y (by rw [hd12]; exact List.mem_cons_of_mem _ hy)
            · exact hpw12_drop.1 y hy
          obtain ⟨h1, h2, h3⟩ :=
            ih p0 (p12 + 1) (acc.push (sa12[p12]'h12)) (by omega) hp0 (by omega)
              hacc' hacc0' hacc12'
          refine ⟨h1.trans ?_, h2, by omega⟩
          simp only [Array.toList_push, hd12, List.append_assoc, List.singleton_append]
          exact List.Perm.append_left acc.toList List.perm_middle.symm
      · simp only [h12, ↓reduceDIte, CostM.val_bind, CostM.val_charge,
          CostM.cost_bind, CostM.cost_charge]
        have hnil12 : sa12.toList.drop p12 = [] :=
          List.drop_eq_nil_of_le (show sa12.toList.length ≤ p12 by simp; omega)
        have hacc' : (acc.push (sa0[p0]'h0)).toList.Pairwise fun a b =>
            s.toList.drop a < s.toList.drop b := by
          rw [Array.toList_push, List.pairwise_append]
          refine ⟨hacc, List.pairwise_singleton _ _, fun x hx y hy => ?_⟩
          rw [List.mem_singleton.mp hy]
          exact hacc0 x hx _ (by rw [hd0]; exact List.mem_cons_self)
        have hacc0' : ∀ x ∈ (acc.push (sa0[p0]'h0)).toList,
            ∀ y ∈ sa0.toList.drop (p0 + 1), s.toList.drop x < s.toList.drop y := by
          intro x hx y hy
          rw [Array.toList_push, List.mem_append, List.mem_singleton] at hx
          rcases hx with hx | rfl
          · exact hacc0 x hx y (by rw [hd0]; exact List.mem_cons_of_mem _ hy)
          · exact hpw0_drop.1 y hy
        obtain ⟨h1, h2, h3⟩ :=
          ih (p0 + 1) p12 (acc.push (sa0[p0]'h0)) (by omega) (by omega) hp12 hacc' hacc0'
            (fun _ _ y hy => by rw [hnil12] at hy; cases hy)
        refine ⟨h1.trans ?_, h2, by omega⟩
        simp only [Array.toList_push, hd0, List.append_assoc, List.cons_append]
        exact List.Perm.refl _
    · have h12 : p12 < sa12.size := by omega
      simp only [h0, h12, ↓reduceDIte, CostM.val_bind, CostM.val_charge,
        CostM.cost_bind, CostM.cost_charge]
      have hnil0 : sa0.toList.drop p0 = [] :=
        List.drop_eq_nil_of_le (show sa0.toList.length ≤ p0 by simp; omega)
      have hd12 : sa12.toList.drop p12 = sa12[p12]'h12 :: sa12.toList.drop (p12 + 1) := by
        rw [← List.cons_getElem_drop_succ (h := by simpa using h12)]; rfl
      have hpw12_drop : (sa12.toList.drop p12).Pairwise fun a b =>
          s.toList.drop a < s.toList.drop b :=
        hpw12.sublist (List.drop_sublist p12 sa12.toList)
      rw [hd12, List.pairwise_cons] at hpw12_drop
      have hacc' : (acc.push (sa12[p12]'h12)).toList.Pairwise fun a b =>
          s.toList.drop a < s.toList.drop b := by
        rw [Array.toList_push, List.pairwise_append]
        refine ⟨hacc, List.pairwise_singleton _ _, fun x hx y hy => ?_⟩
        rw [List.mem_singleton.mp hy]
        exact hacc12 x hx _ (by rw [hd12]; exact List.mem_cons_self)
      have hacc12' : ∀ x ∈ (acc.push (sa12[p12]'h12)).toList,
          ∀ y ∈ sa12.toList.drop (p12 + 1), s.toList.drop x < s.toList.drop y := by
        intro x hx y hy
        rw [Array.toList_push, List.mem_append, List.mem_singleton] at hx
        rcases hx with hx | rfl
        · exact hacc12 x hx y (by rw [hd12]; exact List.mem_cons_of_mem _ hy)
        · exact hpw12_drop.1 y hy
      obtain ⟨h1, h2, h3⟩ :=
        ih p0 (p12 + 1) (acc.push (sa12[p12]'h12)) (by omega) hp0 (by omega) hacc'
          (fun _ _ y hy => by rw [hnil0] at hy; cases hy) hacc12'
      refine ⟨h1.trans ?_, h2, by omega⟩
      simp only [Array.toList_push, hnil0, hd12, List.append_nil, List.append_assoc,
        List.singleton_append]
      exact List.Perm.refl _

/-- Helper: a 3-pass stable counting sort orders `s12` by `(s[i], s[i+1], s[i+2])`. -/
theorem triple_radix_spec (s s12 : Array ℕ) (K : ℕ)
    (hK : 0 < K) (hlt : ∀ t (ht : t < s.size), s[t]'ht < K) :
    let t2 := countingSortCost s12 (fun i => s.getD (i + 2) 0) K
    let t1 := countingSortCost t2.val (fun i => s.getD (i + 1) 0) K
    let sorted12 := countingSortCost t1.val (fun i => s.getD i 0) K
    sorted12.val.size = s12.size ∧
    sorted12.val.toList.Perm s12.toList ∧
    sorted12.val.toList.Pairwise (fun i j => tripleLe (tripleOf s i) (tripleOf s j)) ∧
    t2.cost + t1.cost + sorted12.cost ≤ 30 * s12.size + 12 * K + 18 := by
  have hgetK : ∀ idx, s.getD idx 0 < K := by
    intro idx
    rw [Array.getD_eq_getD_getElem?]
    by_cases h : idx < s.size
    · rw [Array.getElem?_eq_getElem h, Option.getD_some]; exact hlt idx h
    · rw [Array.getElem?_eq_none (by omega), Option.getD_none]; exact hK
  obtain ⟨h2_sz, h2_cost, h2_perm, h2_pw, _⟩ :=
    countingSortCost_spec s12 (fun i => s.getD (i + 2) 0) K (fun _ _ => hgetK _)
  set t2 := (countingSortCost s12 (fun i => s.getD (i + 2) 0) K).val
  obtain ⟨h1_sz, h1_cost, h1_perm, _, h1_stab⟩ :=
    countingSortCost_spec t2 (fun i => s.getD (i + 1) 0) K (fun _ _ => hgetK _)
  set t1 := (countingSortCost t2 (fun i => s.getD (i + 1) 0) K).val
  have h1_pw : t1.toList.Pairwise fun x y =>
      s.getD (x + 1) 0 < s.getD (y + 1) 0 ∨
      (s.getD (x + 1) 0 = s.getD (y + 1) 0 ∧ s.getD (x + 2) 0 ≤ s.getD (y + 2) 0) :=
    h1_stab (fun x y => s.getD (x + 2) 0 ≤ s.getD (y + 2) 0)
      (h2_pw.imp fun {x y} h (_ : s.getD (x + 1) 0 = s.getD (y + 1) 0) => h)
  obtain ⟨h0_sz, h0_cost, h0_perm, _, h0_stab⟩ :=
    countingSortCost_spec t1 (fun i => s.getD i 0) K (fun _ _ => hgetK _)
  have h0_pw : (countingSortCost t1 (fun i => s.getD i 0) K).val.toList.Pairwise fun x y =>
      tripleLe (tripleOf s x) (tripleOf s y) := by
    refine (h0_stab _ (h1_pw.imp fun {x y} h (_ : s.getD x 0 = s.getD y 0) => h)).imp ?_
    intro x y h
    unfold tripleLe tripleLt tripleOf
    dsimp only
    rcases h with h1 | ⟨e1, h2 | ⟨e2, h3⟩⟩
    · exact Or.inl (Or.inl h1)
    · exact Or.inl (Or.inr (Or.inl ⟨e1, h2⟩))
    · by_cases hlt3 : s.getD (x + 2) 0 < s.getD (y + 2) 0
      · exact Or.inl (Or.inr (Or.inr ⟨e1, e2, hlt3⟩))
      · have e3 : s.getD (x + 2) 0 = s.getD (y + 2) 0 := by omega
        exact Or.inr (by rw [e1, e2, e3])
  refine ⟨by change (countingSortCost t1 (fun i => s.getD i 0) K).val.size = s12.size; omega,
    h0_perm.trans (h1_perm.trans h2_perm), h0_pw, ?_⟩
  change (countingSortCost s12 (fun i => s.getD (i + 2) 0) K).cost +
    (countingSortCost t2 (fun i => s.getD (i + 1) 0) K).cost +
    (countingSortCost t1 (fun i => s.getD i 0) K).cost ≤ _
  omega

end Papers.arxiv_2508_05124
