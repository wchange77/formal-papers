module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thierry Lecroq, "Optimal-Hash Exact String
   Matching Algorithms", arXiv:2303.05799, https://arxiv.org/abs/2303.05799. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Algorithms.Lean.KMP.Search
import Mathlib.Data.List.GetD

/-!
# Core Definitions and Shift-Table Semantics for Optimal-Hash String Matching

This module defines `q`-grams, hash-distinctness predicates on a pattern, the HASH-`q` shift
function and array-backed shift table, and the post-match shift `sh` from Section 2 of
Thierry Lecroq, *Optimal-Hash Exact String Matching Algorithms* (`arXiv:2303.05799`,
`main.tex:123-165`), reusing `Cslib.Algorithms.Lean.KMP.IsMatchAt` as the canonical exact
occurrence predicate.

## Main definitions

- `Papers.arxiv_2303_05799.qGram`: the `q`-gram starting at position `i` of an array.
- `Papers.arxiv_2303_05799.HasDistinctQGrams`: pairwise distinctness of all `q`-grams of a word.
- `Papers.arxiv_2303_05799.HasDistinctQGramHashes`: pairwise distinctness of the hash values of
  all `q`-grams of a word, together with a computable checker `hasDistinctQGramHashesBool`.
- `Papers.arxiv_2303_05799.shiftValue`: the repaired HASH-`q` shift function (default `m - q + 1`,
  `m - q - i` at the rightmost matching `q`-gram start `i`).
- `Papers.arxiv_2303_05799.conservativeShiftValue`: the variant with default `m - q` as written
  in `main.tex:132` (safe whenever `1 ≤ q < m`).
- `Papers.arxiv_2303_05799.buildShiftTable`: executable `O(S + m)` `Array ℕ` shift table.
- `Papers.arxiv_2303_05799.postMatchShift`: the repaired post-match shift `sh`.

## Main results

- `Papers.arxiv_2303_05799.getElem_buildShiftTable`: the executable shift table agrees pointwise
  with `shiftValue`.
- `Papers.arxiv_2303_05799.shiftValue_eq_zero_iff`: `shiftValue x q h c = 0` iff `c` equals the
  hash of the rightmost `q`-gram of `x`.
- `Papers.arxiv_2303_05799.shiftValue_safe`: non-zero shifts never skip a match of `x` in `y`.
- `Papers.arxiv_2303_05799.postMatchShift_safe`: post-match shifts never skip a match after a
  candidate window check.
- `Papers.arxiv_2303_05799.postMatchShift_eq_max_of_hasDistinctQGramHashes`: under unique
  `q`-gram hashes (the OHASH property), `postMatchShift x q h = x.size - q + 1`.
-/

public section

namespace Papers.arxiv_2303_05799

open Cslib.Algorithms.Lean.KMP

universe u v

/-! ## `q`-grams and exact matching -/

/-- The length-`q` substring (`q`-gram) of `w` starting at `0`-based index `i`, represented as a
`List α`. When `i + q ≤ w.size`, this equals `w[i .. i + q - 1]`. -/
@[expose] def qGram {α : Type u} (w : Array α) (i q : ℕ) : List α :=
  (w.toList.drop i).take q

/-- `qGram` agrees with `Array.extract` converted to a list. -/
theorem qGram_eq_extract_toList {α : Type u} (w : Array α) (i q : ℕ) :
    qGram w i q = (w.extract i (i + q)).toList := by
  simp only [qGram, Array.toList_extract, List.extract_eq_take_drop,
    Nat.add_sub_cancel_left]

/-- The length of `qGram w i q` when `i + q ≤ w.size`. -/
theorem length_qGram {α : Type u} {w : Array α} {i q : ℕ} (h : i + q ≤ w.size) :
    (qGram w i q).length = q := by
  simp only [qGram, List.length_take, List.length_drop, Array.length_toList]
  omega

/-- If `x` occurs in `y` at shift `s`, then every `q`-gram of `x` at offset `j` equals the
corresponding `q`-gram of `y` at position `s + j`. -/
theorem qGram_eq_of_isMatchAt {α : Type u} {x y : Array α} {s j q : ℕ}
    (hm : IsMatchAt x y s) (hj : j + q ≤ x.size) :
    qGram y (s + j) q = qGram x j q := by
  obtain ⟨_, hpref⟩ := isMatchAt_iff_toList.mp hm
  rw [List.prefix_iff_eq_take, Array.length_toList] at hpref
  simp only [qGram]
  calc
    (y.toList.drop (s + j)).take q
        = ((y.toList.drop s).drop j).take q := by rw [List.drop_drop]
    _ = (((y.toList.drop s).take x.size).drop j).take q := by
      rw [List.drop_take, List.take_take, Nat.min_eq_left (by omega)]
    _ = (x.toList.drop j).take q := by rw [← hpref]

/-- Splitting an occurrence check into its length-`(x.size - q)` prefix and its rightmost
length-`q` suffix. -/
theorem isMatchAt_iff_prefix_and_suffix_qGram {α : Type u} {x y : Array α} {s q : ℕ}
    (hq : q ≤ x.size) (hbound : s + x.size ≤ y.size) :
    IsMatchAt x y s ↔
      y.extract s (s + (x.size - q)) = x.extract 0 (x.size - q) ∧
        qGram y (s + (x.size - q)) q = qGram x (x.size - q) q := by
  rw [isMatchAt_iff_toList]
  simp only [hbound, true_and, List.prefix_iff_eq_take, Array.length_toList]
  rw [← Array.toList_inj, Array.toList_extract, Array.toList_extract]
  simp only [List.extract_eq_take_drop, Nat.add_sub_cancel_left, Nat.sub_zero, List.drop_zero,
    qGram]
  have hsplit : x.size = (x.size - q) + q := by omega
  constructor
  · intro hx
    constructor
    · have h1 : (x.toList).take (x.size - q) =
          ((y.toList.drop s).take x.size).take (x.size - q) :=
        congrArg (fun l => l.take (x.size - q)) hx
      rw [List.take_take, Nat.min_eq_left (by omega)] at h1
      exact h1.symm
    · have h2 : (x.toList.drop (x.size - q)).take q =
          (((y.toList.drop s).take x.size).drop (x.size - q)).take q :=
        congrArg (fun l => (l.drop (x.size - q)).take q) hx
      rw [List.drop_take, List.take_take, Nat.min_eq_left (by omega),
        List.drop_drop] at h2
      exact h2.symm
  · rintro ⟨hpre, hsuf⟩
    have hrec_x : x.toList = x.toList.take (x.size - q) ++ (x.toList.drop (x.size - q)).take q := by
      have hlen : (x.toList.drop (x.size - q)).length = q := by
        simp only [List.length_drop, Array.length_toList]; omega
      rw [List.take_of_length_le hlen.le, List.take_append_drop]
    have hrec_y : (y.toList.drop s).take x.size =
        (y.toList.drop s).take (x.size - q) ++ (y.toList.drop (s + (x.size - q))).take q := by
      conv_lhs => rw [hsplit, List.take_add, List.drop_drop]
    rw [hrec_x, hrec_y, hpre, hsuf]

/-! ## Distinct `q`-grams and distinct `q`-gram hashes -/

/-- A word `x` has pairwise distinct `q`-grams if no two distinct starting positions
`i, j` (`i + q ≤ x.length`, `j + q ≤ x.length`) yield the same length-`q` substring. -/
def HasDistinctQGrams {α : Type u} (x : List α) (q : ℕ) : Prop :=
  ∀ ⦃i j : ℕ⦄, i + q ≤ x.length → j + q ≤ x.length →
    (x.drop i).take q = (x.drop j).take q → i = j

/-- Characterization of `HasDistinctQGrams` in terms of `List.drop` and `List.take`. -/
theorem hasDistinctQGrams_iff {α : Type u} {x : List α} {q : ℕ} :
    HasDistinctQGrams x q ↔
      ∀ ⦃i j : ℕ⦄, i + q ≤ x.length → j + q ≤ x.length →
        (x.drop i).take q = (x.drop j).take q → i = j :=
  Iff.rfl

/-- A word `x` has pairwise distinct `q`-gram hash values under `h` if no two distinct starting
positions `i, j` (`i + q ≤ x.length`, `j + q ≤ x.length`) produce the same hash value. -/
def HasDistinctQGramHashes {α : Type u} {β : Type v} (x : List α) (q : ℕ)
    (h : List α → β) : Prop :=
  ∀ ⦃i j : ℕ⦄, i + q ≤ x.length → j + q ≤ x.length →
    h ((x.drop i).take q) = h ((x.drop j).take q) → i = j

/-- Characterization of `HasDistinctQGramHashes` in terms of `List.drop` and `List.take`. -/
theorem hasDistinctQGramHashes_iff {α : Type u} {β : Type v} {x : List α} {q : ℕ}
    {h : List α → β} :
    HasDistinctQGramHashes x q h ↔
      ∀ ⦃i j : ℕ⦄, i + q ≤ x.length → j + q ≤ x.length →
        h ((x.drop i).take q) = h ((x.drop j).take q) → i = j :=
  Iff.rfl

/-- Distinct `q`-gram hashes imply distinct `q`-grams. -/
theorem HasDistinctQGramHashes.hasDistinctQGrams {α : Type u} {β : Type v}
    {x : List α} {q : ℕ} {h : List α → β} (hd : HasDistinctQGramHashes x q h) :
    HasDistinctQGrams x q :=
  fun _ _ hi hj heq => hd hi hj (congrArg h heq)

/-- If `h` is injective on length-`q` lists, then distinct `q`-grams suffice for distinct
`q`-gram hashes. -/
theorem HasDistinctQGrams.hasDistinctQGramHashes_of_injOn {α : Type u} {β : Type v}
    {x : List α} {q : ℕ} {h : List α → β}
    (hd : HasDistinctQGrams x q)
    (hinj : Set.InjOn h {u : List α | u.length = q}) :
    HasDistinctQGramHashes x q h := by
  intro i j hi hj heq
  have hli : ((x.drop i).take q).length = q := by
    simp only [List.length_take, List.length_drop]; omega
  have hlj : ((x.drop j).take q).length = q := by
    simp only [List.length_take, List.length_drop]; omega
  exact hd hi hj (hinj hli hlj heq)

/-- Every nonempty word has a unique `x.length`-gram, so `HasDistinctQGramHashes x x.length h`
holds unconditionally for every hash function `h`. -/
theorem hasDistinctQGramHashes_length {α : Type u} {β : Type v}
    (x : List α) (h : List α → β) :
    HasDistinctQGramHashes x x.length h := by
  intro i j hi hj _
  omega

/-- The list of hash values of all `q`-grams of `x`, in order `j = 0, …, x.length - q`. -/
def qGramHashes {α : Type u} {β : Type v} (x : List α) (q : ℕ) (h : List α → β) : List β :=
  if q ≤ x.length then
    (List.range (x.length - q + 1)).map fun j => h ((x.drop j).take q)
  else
    []

/-- Computable Boolean test for whether all `q`-grams of `x` have pairwise distinct hash values. -/
def hasDistinctQGramHashesBool {α : Type u} {β : Type v} [DecidableEq β]
    (x : List α) (q : ℕ) (h : List α → β) : Bool :=
  (qGramHashes x q h).Nodup

/-- `hasDistinctQGramHashesBool x q h = true` iff `HasDistinctQGramHashes x q h`. -/
theorem hasDistinctQGramHashesBool_eq_true_iff {α : Type u} {β : Type v} [DecidableEq β]
    (x : List α) (q : ℕ) (h : List α → β) :
    hasDistinctQGramHashesBool x q h = true ↔ HasDistinctQGramHashes x q h := by
  unfold hasDistinctQGramHashesBool qGramHashes
  by_cases hq : q ≤ x.length
  · simp only [hq, ↓reduceIte, decide_eq_true_eq]
    rw [List.nodup_map_iff_inj_on List.nodup_range]
    constructor
    · intro hinj i j hi hj heq
      exact hinj i (List.mem_range.mpr (by omega)) j (List.mem_range.mpr (by omega)) heq
    · intro hd i hi j hj heq
      exact hd (by rw [List.mem_range] at hi; omega) (by rw [List.mem_range] at hj; omega) heq
  · simp only [hq, ↓reduceIte, List.nodup_nil, decide_true, true_iff]
    intro i _ hi _ _
    omega

instance instDecidableHasDistinctQGramHashes {α : Type u} {β : Type v} [DecidableEq β]
    (x : List α) (q : ℕ) (h : List α → β) : Decidable (HasDistinctQGramHashes x q h) :=
  decidable_of_iff (hasDistinctQGramHashesBool x q h = true)
    (hasDistinctQGramHashesBool_eq_true_iff x q h)

/-! ## Rightmost matching `q`-gram index, shift function, and executable shift table -/

/-- Auxiliary recursion finding the largest `j < k` with `h (qGram x j q) = c`, returning `none`
when no such index exists. -/
private def rightmostHashIdxAux {α : Type u} {β : Type v} [DecidableEq β]
    (x : Array α) (q : ℕ) (h : List α → β) (c : β) : ℕ → Option ℕ
  | 0 => none
  | k + 1 =>
    if h (qGram x k q) = c then some k else rightmostHashIdxAux x q h c k

private theorem rightmostHashIdxAux_eq_some_iff {α : Type u} {β : Type v} [DecidableEq β]
    (x : Array α) (q : ℕ) (h : List α → β) (c : β) :
    ∀ k i, rightmostHashIdxAux x q h c k = some i ↔
      i < k ∧ h (qGram x i q) = c ∧ ∀ j, i < j → j < k → h (qGram x j q) ≠ c := by
  intro k
  induction k with
  | zero =>
    intro i
    simp [rightmostHashIdxAux]
  | succ k ih =>
    intro i
    simp only [rightmostHashIdxAux]
    split_ifs with hk
    · constructor
      · intro heq
        cases heq
        exact ⟨Nat.lt_succ_self k, hk, fun j hj1 hj2 => by omega⟩
      · rintro ⟨hlt, _, hmax⟩
        have hik : i = k := by
          by_contra hne
          exact hmax k (by omega) (Nat.lt_succ_self k) hk
        rw [hik]
    · rw [ih]
      constructor
      · rintro ⟨hlt, hhit, hmax⟩
        refine ⟨Nat.lt_succ_of_lt hlt, hhit, fun j hj1 hj2 => ?_⟩
        rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj2) with hjk | rfl
        · exact hmax j hj1 hjk
        · exact hk
      · rintro ⟨hlt, hhit, hmax⟩
        have hik : i < k := by
          rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hlt) with h | rfl
          · exact h
          · exact absurd hhit hk
        exact ⟨hik, hhit, fun j hj1 hj2 => hmax j hj1 (Nat.lt_succ_of_lt hj2)⟩

private theorem rightmostHashIdxAux_eq_none_iff {α : Type u} {β : Type v} [DecidableEq β]
    (x : Array α) (q : ℕ) (h : List α → β) (c : β) :
    ∀ k, rightmostHashIdxAux x q h c k = none ↔ ∀ j < k, h (qGram x j q) ≠ c := by
  intro k
  induction k with
  | zero => simp [rightmostHashIdxAux]
  | succ k ih =>
    simp only [rightmostHashIdxAux]
    split_ifs with hk
    · simp only [false_iff, not_forall, not_not]
      exact ⟨k, Nat.lt_succ_self k, hk⟩
    · rw [ih]
      constructor
      · intro hnone j hj
        rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with hjk | rfl
        · exact hnone j hjk
        · exact hk
      · intro hall j hj
        exact hall j (Nat.lt_succ_of_lt hj)

/-- Largest valid `q`-gram start index `0 ≤ j ≤ x.size - q` such that `h (qGram x j q) = c`, or
`none` if no `q`-gram of `x` hashes to `c`. -/
def rightmostHashIdx {α : Type u} {β : Type v} [DecidableEq β]
    (x : Array α) (q : ℕ) (h : List α → β) (c : β) : Option ℕ :=
  if q ≤ x.size then
    rightmostHashIdxAux x q h c (x.size - q + 1)
  else
    none

/-- Characterization of `rightmostHashIdx x q h c = some i`. -/
theorem rightmostHashIdx_eq_some_iff {α : Type u} {β : Type v} [DecidableEq β]
    {x : Array α} {q : ℕ} (hq : q ≤ x.size) (h : List α → β) (c : β) (i : ℕ) :
    rightmostHashIdx x q h c = some i ↔
      i ≤ x.size - q ∧ h (qGram x i q) = c ∧
        ∀ j, i < j → j ≤ x.size - q → h (qGram x j q) ≠ c := by
  simp only [rightmostHashIdx, hq, ↓reduceIte, rightmostHashIdxAux_eq_some_iff]
  constructor
  · rintro ⟨h1, h2, h3⟩
    exact ⟨by omega, h2, fun j hj1 hj2 => h3 j hj1 (by omega)⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨by omega, h2, fun j hj1 hj2 => h3 j hj1 (by omega)⟩

/-- Characterization of `rightmostHashIdx x q h c = none`. -/
theorem rightmostHashIdx_eq_none_iff {α : Type u} {β : Type v} [DecidableEq β]
    {x : Array α} {q : ℕ} (hq : q ≤ x.size) (h : List α → β) (c : β) :
    rightmostHashIdx x q h c = none ↔ ∀ j ≤ x.size - q, h (qGram x j q) ≠ c := by
  simp only [rightmostHashIdx, hq, ↓reduceIte, rightmostHashIdxAux_eq_none_iff]
  constructor
  · intro hall j hj; exact hall j (by omega)
  · intro hall j hj; exact hall j (by omega)

/-- The repaired HASH-`q` shift function for pattern `x`, `q`-gram length `q`, and hash function
`h`: returns `x.size - q - i` at the rightmost index `i ≤ x.size - q` with `h (qGram x i q) = c`,
or the maximal safe default `x.size - q + 1` when no such index exists. -/
def shiftValue {α : Type u} {β : Type v} [DecidableEq β]
    (x : Array α) (q : ℕ) (h : List α → β) (c : β) : ℕ :=
  match rightmostHashIdx x q h c with
  | some i => x.size - q - i
  | none => x.size - q + 1

/-- Variant of the HASH-`q` shift function using the conservative default `x.size - q` written in
`main.tex:132` (safe whenever `q < x.size`, degenerate to `0` when `q = x.size`). -/
def conservativeShiftValue {α : Type u} {β : Type v} [DecidableEq β]
    (x : Array α) (q : ℕ) (h : List α → β) (c : β) : ℕ :=
  match rightmostHashIdx x q h c with
  | some i => x.size - q - i
  | none => x.size - q

/-- When no `q`-gram of `x` hashes to `c`, `shiftValue` returns the maximal safe default
`x.size - q + 1`. -/
theorem shiftValue_of_rightmostHashIdx_none {α : Type u} {β : Type v} [DecidableEq β]
    {x : Array α} {q : ℕ} {h : List α → β} {c : β}
    (hnone : rightmostHashIdx x q h c = none) :
    shiftValue x q h c = x.size - q + 1 := by
  unfold shiftValue
  rw [hnone]

/-- When no `q`-gram of `x` hashes to `c`, `conservativeShiftValue` returns `x.size - q`. -/
theorem conservativeShiftValue_of_rightmostHashIdx_none {α : Type u} {β : Type v} [DecidableEq β]
    {x : Array α} {q : ℕ} {h : List α → β} {c : β}
    (hnone : rightmostHashIdx x q h c = none) :
    conservativeShiftValue x q h c = x.size - q := by
  unfold conservativeShiftValue
  rw [hnone]

/-- `shiftValue x q h c = 0` iff `c` equals the hash of the rightmost `q`-gram of `x`. -/
theorem shiftValue_eq_zero_iff {α : Type u} {β : Type v} [DecidableEq β]
    {x : Array α} {q : ℕ} (hq : q ≤ x.size) (h : List α → β) (c : β) :
    shiftValue x q h c = 0 ↔ c = h (qGram x (x.size - q) q) := by
  unfold shiftValue
  cases hidx : rightmostHashIdx x q h c with
  | none =>
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, false_iff]
    intro heq
    have hnone := (rightmostHashIdx_eq_none_iff hq h c).mp hidx (x.size - q) (le_refl _)
    exact hnone heq.symm
  | some i =>
    dsimp only
    obtain ⟨hi, hhit, hmax⟩ := (rightmostHashIdx_eq_some_iff hq h c i).mp hidx
    constructor
    · intro hzero
      have him : i = x.size - q := by omega
      rw [← him, hhit]
    · intro heq
      have him : i = x.size - q := by
        by_contra hne
        exact hmax (x.size - q) (by omega) (le_refl _) heq.symm
      omega

/-- Upper bound `shiftValue x q h c ≤ x.size - q + 1`. -/
theorem shiftValue_le {α : Type u} {β : Type v} [DecidableEq β]
    (x : Array α) (q : ℕ) (h : List α → β) (c : β) :
    shiftValue x q h c ≤ x.size - q + 1 := by
  unfold shiftValue
  cases rightmostHashIdx x q h c <;> dsimp only <;> omega

/-- **Shift safety of `shiftValue`**: if the window aligned at `s` has rightmost `q`-gram
`u = qGram y (s + x.size - q) q` with `d = shiftValue x q h (h u) > 0`, then no occurrence of `x`
in `y` starts at any position `s'` in `[s, s + d)`. -/
theorem shiftValue_safe {α : Type u} {β : Type v} [DecidableEq β]
    {x y : Array α} {q s s' : ℕ} (hq : q ≤ x.size) (h : List α → β)
    (hs'1 : s ≤ s')
    (hs'2 : s' < s + shiftValue x q h (h (qGram y (s + (x.size - q)) q))) :
    ¬ IsMatchAt x y s' := by
  intro hm
  set c := h (qGram y (s + (x.size - q)) q)
  have hle : shiftValue x q h c ≤ x.size - q + 1 := shiftValue_le x q h c
  set j := s + (x.size - q) - s'
  have hj_le : j ≤ x.size - q := by omega
  have hpos : s' + j = s + (x.size - q) := by omega
  have hqeq : qGram x j q = qGram y (s + (x.size - q)) q := by
    rw [← hpos, qGram_eq_of_isMatchAt hm (by omega)]
  have hhit : h (qGram x j q) = c := congrArg h hqeq
  unfold shiftValue at hs'2
  cases hidx : rightmostHashIdx x q h c with
  | none =>
    exact (rightmostHashIdx_eq_none_iff hq h c).mp hidx j hj_le hhit
  | some i =>
    rw [hidx] at hs'2
    dsimp only at hs'2
    obtain ⟨_, _, hmax⟩ := (rightmostHashIdx_eq_some_iff hq h c i).mp hidx
    exact hmax j (by omega) hj_le hhit

/-- Whenever `q < x.size`, the conservative default shift `x.size - q` (`main.tex:132`) satisfies
`conservativeShiftValue x q h c ≤ shiftValue x q h c` and is therefore also safe, and vanishes
iff `c = h (qGram x (x.size - q) q)`. -/
theorem conservativeShiftValue_le_shiftValue {α : Type u} {β : Type v} [DecidableEq β]
    (x : Array α) (q : ℕ) (h : List α → β) (c : β) :
    conservativeShiftValue x q h c ≤ shiftValue x q h c := by
  unfold conservativeShiftValue shiftValue
  cases rightmostHashIdx x q h c <;> dsimp only <;> omega

theorem conservativeShiftValue_eq_zero_iff {α : Type u} {β : Type v} [DecidableEq β]
    {x : Array α} {q : ℕ} (hq : q < x.size) (h : List α → β) (c : β) :
    conservativeShiftValue x q h c = 0 ↔ c = h (qGram x (x.size - q) q) := by
  unfold conservativeShiftValue
  cases hidx : rightmostHashIdx x q h c with
  | none =>
    dsimp only
    have hpos : 0 < x.size - q := by omega
    constructor
    · intro h0; omega
    · intro heq
      exact absurd heq.symm
        ((rightmostHashIdx_eq_none_iff hq.le h c).mp hidx (x.size - q) (le_refl _))
  | some i =>
    dsimp only
    obtain ⟨hi, hhit, hmax⟩ := (rightmostHashIdx_eq_some_iff hq.le h c i).mp hidx
    constructor
    · intro h0
      have him : i = x.size - q := by omega
      rw [← him, hhit]
    · intro heq
      have him : i = x.size - q := by
        by_contra hne
        exact hmax (x.size - q) (by omega) (le_refl _) heq.symm
      omega

theorem conservativeShiftValue_safe {α : Type u} {β : Type v} [DecidableEq β]
    {x y : Array α} {q s s' : ℕ} (hq : q < x.size) (h : List α → β)
    (hs'1 : s ≤ s')
    (hs'2 : s' < s + conservativeShiftValue x q h (h (qGram y (s + (x.size - q)) q))) :
    ¬ IsMatchAt x y s' :=
  shiftValue_safe hq.le h hs'1
    (lt_of_lt_of_le hs'2 (Nat.add_le_add_left (conservativeShiftValue_le_shiftValue x q h _) s))

/-- Auxiliary loop filling the executable shift table from `j = 0` up to `k - 1`. -/
private def buildShiftTableAux {α : Type u} {S : ℕ}
    (x : Array α) (q : ℕ) (h : List α → Fin S) : ℕ → Array ℕ → Array ℕ
  | 0, tbl => tbl
  | k + 1, tbl =>
    let tbl' := buildShiftTableAux x q h k tbl
    let idx := (h (qGram x k q)).val
    tbl'.set! idx (x.size - q - k)

private theorem size_buildShiftTableAux {α : Type u} {S : ℕ}
    (x : Array α) (q : ℕ) (h : List α → Fin S) :
    ∀ k tbl, (buildShiftTableAux x q h k tbl).size = tbl.size := by
  intro k
  induction k with
  | zero => intro tbl; rfl
  | succ k ih =>
    intro tbl
    simp only [buildShiftTableAux, Array.size_set!, ih]

private theorem getElem_buildShiftTableAux {α : Type u} {S : ℕ}
    (x : Array α) (q : ℕ) (h : List α → Fin S) :
    ∀ k (c : Fin S),
      (buildShiftTableAux x q h k (Array.replicate S (x.size - q + 1)))[c.val]'(by
        rw [size_buildShiftTableAux, Array.size_replicate]; exact c.isLt) =
        match rightmostHashIdxAux x q h c k with
        | some i => x.size - q - i
        | none => x.size - q + 1 := by
  intro k
  induction k with
  | zero =>
    intro c
    simp only [buildShiftTableAux, rightmostHashIdxAux, Array.getElem_replicate]
  | succ k ih =>
    intro c
    simp only [buildShiftTableAux, rightmostHashIdxAux]
    have hsz : (buildShiftTableAux x q h k (Array.replicate S (x.size - q + 1))).size = S := by
      rw [size_buildShiftTableAux, Array.size_replicate]
    have hlt : (h (qGram x k q)).val <
        (buildShiftTableAux x q h k (Array.replicate S (x.size - q + 1))).size := by
      rw [hsz]
      exact (h (qGram x k q)).isLt
    simp only [Array.set!_eq_setIfInBounds, Array.setIfInBounds, hlt, ↓reduceDIte,
      Array.getElem_set]
    by_cases hhit : h (qGram x k q) = c
    · simp only [hhit, ↓reduceIte]
    · have hval : (h (qGram x k q)).val ≠ c.val := fun heq => hhit (Fin.ext heq)
      simp only [hval, hhit, ↓reduceIte]
      exact ih c

/-- Executable `Array ℕ` shift table of size `S`, initialized to `x.size - q + 1` and updated
for `j = 0, …, x.size - q` with `x.size - q - j`. -/
def buildShiftTable {α : Type u} {S : ℕ}
    (x : Array α) (q : ℕ) (h : List α → Fin S) : Array ℕ :=
  if q ≤ x.size then
    buildShiftTableAux x q h (x.size - q + 1) (Array.replicate S (x.size - q + 1))
  else
    Array.replicate S (x.size - q + 1)

/-- The executable shift table has length `S`. -/
@[simp] theorem size_buildShiftTable {α : Type u} {S : ℕ}
    (x : Array α) (q : ℕ) (h : List α → Fin S) :
    (buildShiftTable x q h).size = S := by
  unfold buildShiftTable
  split_ifs
  · rw [size_buildShiftTableAux, Array.size_replicate]
  · rw [Array.size_replicate]

/-- The executable shift table agrees pointwise with `shiftValue`. -/
theorem getElem_buildShiftTable {α : Type u} {S : ℕ}
    (x : Array α) (q : ℕ) (h : List α → Fin S) (c : Fin S) :
    (buildShiftTable x q h)[c.val]'(by rw [size_buildShiftTable]; exact c.isLt) =
      shiftValue x q h c := by
  unfold buildShiftTable shiftValue rightmostHashIdx
  split_ifs with hq
  · exact getElem_buildShiftTableAux x q h (x.size - q + 1) c
  · simp only [Array.getElem_replicate]

/-! ## Post-match shift `sh` and OHASH unique-hash simplification -/

/-- The repaired post-match shift `sh` (`main.tex:139-140`): when `shift[h(u)] = 0`, we check the
current window and advance by `x.size - q - i`, where `i` is the largest index strictly below
`x.size - q` with `h (qGram x i q) = h (qGram x (x.size - q) q)`, or by `x.size - q + 1` when no
earlier `q`-gram of `x` collides with the rightmost `q`-gram. -/
def postMatchShift {α : Type u} {β : Type v} [DecidableEq β]
    (x : Array α) (q : ℕ) (h : List α → β) : ℕ :=
  match rightmostHashIdxAux x q h (h (qGram x (x.size - q) q)) (x.size - q) with
  | some i => x.size - q - i
  | none => x.size - q + 1

/-- `postMatchShift` is always at least `1`, ensuring strict progress and termination of the
searching phase even when `q = x.size`. -/
theorem postMatchShift_pos {α : Type u} {β : Type v} [DecidableEq β]
    (x : Array α) (q : ℕ) (h : List α → β) :
    0 < postMatchShift x q h := by
  unfold postMatchShift
  cases hidx : rightmostHashIdxAux x q h (h (qGram x (x.size - q) q)) (x.size - q) with
  | none => dsimp only; omega
  | some i =>
    dsimp only
    have hlt := ((rightmostHashIdxAux_eq_some_iff x q h _ (x.size - q) i).mp hidx).1
    omega

/-- Upper bound `postMatchShift x q h ≤ x.size - q + 1`. -/
theorem postMatchShift_le {α : Type u} {β : Type v} [DecidableEq β]
    (x : Array α) (q : ℕ) (h : List α → β) :
    postMatchShift x q h ≤ x.size - q + 1 := by
  unfold postMatchShift
  cases rightmostHashIdxAux x q h (h (qGram x (x.size - q) q)) (x.size - q) <;>
    dsimp only <;> omega

/-- **Post-match shift safety**: when `shiftValue x q h (h u) = 0` at window `s` (so
`h u = h (qGram x (x.size - q) q)`), no occurrence of `x` in `y` starts at any strictly later
position `s'` in `(s, s + postMatchShift x q h)`. -/
theorem postMatchShift_safe {α : Type u} {β : Type v} [DecidableEq β]
    {x y : Array α} {q s s' : ℕ} (hq : q ≤ x.size) (h : List α → β)
    (hzero : shiftValue x q h (h (qGram y (s + (x.size - q)) q)) = 0)
    (hs'1 : s < s') (hs'2 : s' < s + postMatchShift x q h) :
    ¬ IsMatchAt x y s' := by
  intro hm
  have hc : h (qGram y (s + (x.size - q)) q) = h (qGram x (x.size - q) q) :=
    (shiftValue_eq_zero_iff hq h _).mp hzero
  have hle : postMatchShift x q h ≤ x.size - q + 1 := postMatchShift_le x q h
  set j := s + (x.size - q) - s'
  have hj_lt : j < x.size - q := by omega
  have hpos : s' + j = s + (x.size - q) := by omega
  have hqeq : qGram x j q = qGram y (s + (x.size - q)) q := by
    rw [← hpos, qGram_eq_of_isMatchAt hm (by omega)]
  have hhit : h (qGram x j q) = h (qGram x (x.size - q) q) := by
    rw [congrArg h hqeq, hc]
  unfold postMatchShift at hs'2
  cases hidx : rightmostHashIdxAux x q h (h (qGram x (x.size - q) q)) (x.size - q) with
  | none =>
    exact (rightmostHashIdxAux_eq_none_iff x q h _ (x.size - q)).mp hidx j hj_lt hhit
  | some i =>
    rw [hidx] at hs'2
    dsimp only at hs'2
    obtain ⟨_, _, hmax⟩ :=
      (rightmostHashIdxAux_eq_some_iff x q h _ (x.size - q) i).mp hidx
    exact hmax j (by omega) hj_lt hhit

/-- **OHASH unique-hash post-match shift simplification**: whenever all `q`-grams of `x` have
pairwise distinct hash values (`HasDistinctQGramHashes`), no earlier `q`-gram collides with the
rightmost `q`-gram, so `postMatchShift x q h` achieves the maximum safe shift `x.size - q + 1`. -/
theorem postMatchShift_eq_max_of_hasDistinctQGramHashes {α : Type u} {β : Type v} [DecidableEq β]
    {x : Array α} {q : ℕ} {h : List α → β} (hq : q ≤ x.size)
    (hd : HasDistinctQGramHashes x.toList q h) :
    postMatchShift x q h = x.size - q + 1 := by
  unfold postMatchShift
  have hnone : rightmostHashIdxAux x q h (h (qGram x (x.size - q) q)) (x.size - q) = none := by
    rw [rightmostHashIdxAux_eq_none_iff]
    intro j hj heq
    have hjeq := hd (i := j) (j := x.size - q) (by rw [Array.length_toList]; omega)
      (by rw [Array.length_toList]; omega) heq
    omega
  rw [hnone]

end Papers.arxiv_2303_05799
