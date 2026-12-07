module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Dmitry Kosolobov, "Efficiency of ANS Entropy Encoders", arXiv:2201.02514 (v4),
https://arxiv.org/abs/2201.02514. Original paper copyright (c) 2022 Dmitry Kosolobov, licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original author is implied. See README.md. -/

public import Papers.arxiv_2201_02514.BasicRans

/-!
# Shuffling and Tabled ANS (tANS)

This module formalizes Section 3.2 ("Shuffling and Tabled ANS") of Dmitry Kosolobov's paper
*"Efficiency of ANS Entropy Encoders"* (`arXiv:2201.02514v4`).

Given an alphabet `[0..σ)` represented by `Fin σ`, a precision parameter `r : ℕ` with block size
`n = 2^r`, and symbol frequencies `f : Fin σ → ℕ` summing to `2^r`, we formalize:
* prefix occurrence counts `rangeCountBefore` (`k_b` in `range[0..k-1]`), valid symbol-distribution
  tables `IsValidRangeTable`, intra-symbol monotone maps `IsValidShuffle` (Equation `(6)`,
  `\label{eq:decode-shuffle}`), and bijective shuffle permutations `IsValidShufflePerm` together
  with the lower bound `le_shuffle_cumFreq_add` (`i ≤ shuffle[c_a + i]`);
* the canonical construction of `unshuffleFromRange`, the `(δ + 1)`-th occurrence lookup
  `nthOccurrence`, and `shuffleFromRange` from any valid `range` array, proving `Set.BijOn`
  bijectivity on `[0..2^r)`, constructing the induced permutation `shufflePermFromRange` in
  `Equiv.Perm (Fin (2^r))`, and proving `IsValidShufflePerm`;
* the tabled ANS (tANS) top-bit encoding transformation `tansEncodeTop` (Equation `(5)`,
  `\label{eq:encode-shuffle}`), decoding lookup table `tansDecodeTable` and top-bit decoder
  `tansDecodeTop`, streaming operations `tansPush` and `tansPop` with round-trip invertibility
  (both for valid range tables and for arbitrary `IsValidShufflePerm` permutations), sequence
  encoder/decoder `tansEncodeSeq` and `tansDecodeSeq` with round-trip theorem
  `tansDecodeSeq_tansEncodeSeq`, and the concrete 16-entry shuffled range table `fig4Range` from
  Figure 4 (`\label{fig:random-dist}`).

## Main declarations

* `Papers.arxiv_2201_02514.rangeCountBefore`,
  `Papers.arxiv_2201_02514.sum_rangeCountBefore_eq`,
  `Papers.arxiv_2201_02514.IsValidRangeTable`,
  `Papers.arxiv_2201_02514.sum_freq_eq_two_pow_of_isValidRangeTable`
* `Papers.arxiv_2201_02514.IsValidShuffle`,
  `Papers.arxiv_2201_02514.IsValidShufflePerm`,
  `Papers.arxiv_2201_02514.le_shuffle_cumFreq_add`
* `Papers.arxiv_2201_02514.unshuffleFromRange`,
  `Papers.arxiv_2201_02514.nthOccurrence`,
  `Papers.arxiv_2201_02514.shuffleFromRange`,
  `Papers.arxiv_2201_02514.unshuffleFromRange_shuffleFromRange`,
  `Papers.arxiv_2201_02514.shuffleFromRange_unshuffleFromRange`,
  `Papers.arxiv_2201_02514.bijOn_shuffleFromRange`,
  `Papers.arxiv_2201_02514.bijOn_unshuffleFromRange`,
  `Papers.arxiv_2201_02514.shufflePermFromRange`,
  `Papers.arxiv_2201_02514.isValidShuffle_shuffleFromRange`,
  `Papers.arxiv_2201_02514.isValidShufflePerm_shuffleFromRange`
* `Papers.arxiv_2201_02514.tansEncodeTop`,
  `Papers.arxiv_2201_02514.tansDecodeTable`,
  `Papers.arxiv_2201_02514.tansDecodeTop`,
  `Papers.arxiv_2201_02514.tansDecodeTop_tansEncodeTop`,
  `Papers.arxiv_2201_02514.tansPush`, `Papers.arxiv_2201_02514.tansPop`,
  `Papers.arxiv_2201_02514.tansPop_tansPush`,
  `Papers.arxiv_2201_02514.tansEncodeSeq`, `Papers.arxiv_2201_02514.tansDecodeSeq`,
  `Papers.arxiv_2201_02514.tansDecodeSeq_tansEncodeSeq`
* `Papers.arxiv_2201_02514.fig4Range`,
  `Papers.arxiv_2201_02514.isValidRangeTable_fig4Range`

## Source correspondence

* Section 3.2, Equation `(5)` (`\label{eq:encode-shuffle}`):
  `Papers.arxiv_2201_02514.tansEncodeTop`, `Papers.arxiv_2201_02514.tansPush`
* Section 3.2, Equation `(6)` (`\label{eq:decode-shuffle}`) and shuffle permutation on `[0..2^r)`:
  `Papers.arxiv_2201_02514.IsValidShuffle`,
  `Papers.arxiv_2201_02514.IsValidShufflePerm`,
  `Papers.arxiv_2201_02514.le_shuffle_cumFreq_add`,
  `Papers.arxiv_2201_02514.bijOn_shuffleFromRange`,
  `Papers.arxiv_2201_02514.shufflePermFromRange`,
  `Papers.arxiv_2201_02514.isValidShufflePerm_shuffleFromRange`
* Section 3.2, Figure 4 (`\label{fig:random-dist}`):
  `Papers.arxiv_2201_02514.fig4Range`,
  `Papers.arxiv_2201_02514.isValidRangeTable_fig4Range`,
  `Papers.arxiv_2201_02514.nthOccurrence_fig4Range_one_zero`,
  `Papers.arxiv_2201_02514.nthOccurrence_fig4Range_one_one`,
  `Papers.arxiv_2201_02514.nthOccurrence_fig4Range_one_two`,
  `Papers.arxiv_2201_02514.nthOccurrence_fig4Range_one_three`,
  `Papers.arxiv_2201_02514.nthOccurrence_fig4Range_one_four`
* Section 3.2, tANS decoding (`\mathsf{unshuffle}`, `\mathsf{range}`, `\mathsf{decode}`):
  `Papers.arxiv_2201_02514.unshuffleFromRange`,
  `Papers.arxiv_2201_02514.tansDecodeTable`,
  `Papers.arxiv_2201_02514.tansDecodeTop`,
  `Papers.arxiv_2201_02514.tansDecodeTop_tansEncodeTop`,
  `Papers.arxiv_2201_02514.tansPop`,
  `Papers.arxiv_2201_02514.tansPop_tansPush`,
  `Papers.arxiv_2201_02514.tansPop_tansPush_of_isValidShufflePerm`
-/

public section

open scoped BigOperators

namespace Papers.arxiv_2201_02514

/-! ### Section 3.2: Range Tables, Occurrence Counts, and Valid Shuffles -/

/-- The number of occurrences `k_a` of a symbol `a : Fin σ` in the prefix `rangeArr[0..k-1]`
(Section 3.2 and Section 4.1). -/
@[expose] def rangeCountBefore {σ : ℕ} (rangeArr : ℕ → Fin σ) (a : Fin σ) (k : ℕ) : ℕ :=
  ((Finset.range k).filter (fun i ↦ rangeArr i = a)).card

theorem rangeCountBefore_def {σ : ℕ} (rangeArr : ℕ → Fin σ) (a : Fin σ) (k : ℕ) :
    rangeCountBefore rangeArr a k = ((Finset.range k).filter (fun i ↦ rangeArr i = a)).card :=
  rfl

@[simp, grind =]
theorem rangeCountBefore_zero {σ : ℕ} (rangeArr : ℕ → Fin σ) (a : Fin σ) :
    rangeCountBefore rangeArr a 0 = 0 :=
  rfl

@[simp, grind =]
theorem rangeCountBefore_succ {σ : ℕ} (rangeArr : ℕ → Fin σ) (a : Fin σ) (k : ℕ) :
    rangeCountBefore rangeArr a (k + 1) =
      rangeCountBefore rangeArr a k + if rangeArr k = a then 1 else 0 := by
  unfold rangeCountBefore
  rw [Finset.range_add_one, Finset.filter_insert]
  split_ifs with h
  · rw [Finset.card_insert_of_notMem]
    simp
  · simp

theorem rangeCountBefore_succ_of_eq {σ : ℕ} {rangeArr : ℕ → Fin σ} {a : Fin σ} {k : ℕ}
    (h : rangeArr k = a) :
    rangeCountBefore rangeArr a (k + 1) = rangeCountBefore rangeArr a k + 1 := by
  simp [h]

theorem rangeCountBefore_succ_of_ne {σ : ℕ} {rangeArr : ℕ → Fin σ} {a : Fin σ} {k : ℕ}
    (h : rangeArr k ≠ a) :
    rangeCountBefore rangeArr a (k + 1) = rangeCountBefore rangeArr a k := by
  simp [h]

/-- Prefix occurrence counts `rangeCountBefore rangeArr a k` are monotone in `k`. -/
theorem rangeCountBefore_mono {σ : ℕ} {rangeArr : ℕ → Fin σ} {a : Fin σ} {j k : ℕ}
    (hjk : j ≤ k) :
    rangeCountBefore rangeArr a j ≤ rangeCountBefore rangeArr a k := by
  apply Finset.card_le_card
  exact Finset.filter_subset_filter _ (Finset.range_mono hjk)

/-- If `rangeArr j = a` and `j < k`, then `rangeCountBefore rangeArr a j` is strictly less than
`rangeCountBefore rangeArr a k`. -/
theorem rangeCountBefore_lt_of_eq {σ : ℕ} {rangeArr : ℕ → Fin σ} {a : Fin σ} {j k : ℕ}
    (hjk : j < k) (hj : rangeArr j = a) :
    rangeCountBefore rangeArr a j < rangeCountBefore rangeArr a k := by
  have h1 : rangeCountBefore rangeArr a (j + 1) = rangeCountBefore rangeArr a j + 1 :=
    rangeCountBefore_succ_of_eq hj
  have h2 : rangeCountBefore rangeArr a (j + 1) ≤ rangeCountBefore rangeArr a k :=
    rangeCountBefore_mono hjk
  omega

/-- Two positions `j` and `k` carrying the same symbol `a` and having equal prefix counts
`rangeCountBefore rangeArr a j = rangeCountBefore rangeArr a k` must be equal. -/
theorem eq_of_rangeArr_eq_of_rangeCountBefore_eq {σ : ℕ} {rangeArr : ℕ → Fin σ} {a : Fin σ}
    {j k : ℕ} (hj : rangeArr j = a) (hk : rangeArr k = a)
    (hcnt : rangeCountBefore rangeArr a j = rangeCountBefore rangeArr a k) :
    j = k := by
  rcases lt_trichotomy j k with hlt | rfl | hgt
  · exact absurd hcnt (rangeCountBefore_lt_of_eq hlt hj).ne
  · rfl
  · exact absurd hcnt.symm (rangeCountBefore_lt_of_eq hgt hk).ne

/-- Every intermediate count `δ < rangeCountBefore rangeArr a N` is attained at some index `k < N`
with `rangeArr k = a` and `rangeCountBefore rangeArr a k = δ`. -/
theorem exists_lt_rangeArr_eq_and_rangeCountBefore_eq {σ : ℕ} (rangeArr : ℕ → Fin σ)
    (a : Fin σ) (N : ℕ) {δ : ℕ} (hδ : δ < rangeCountBefore rangeArr a N) :
    ∃ k < N, rangeArr k = a ∧ rangeCountBefore rangeArr a k = δ := by
  induction N with
  | zero =>
    simp at hδ
  | succ N ih =>
    rw [rangeCountBefore_succ] at hδ
    by_cases hlt : δ < rangeCountBefore rangeArr a N
    · rcases ih hlt with ⟨k, hkN, hka, hkδ⟩
      exact ⟨k, Nat.lt_succ_of_lt hkN, hka, hkδ⟩
    · split_ifs at hδ with hNa
      · have heq : δ = rangeCountBefore rangeArr a N := by omega
        exact ⟨N, Nat.lt_succ_self N, hNa, heq.symm⟩
      · omega

/-- The sum of prefix occurrence counts `k_b = rangeCountBefore rangeArr b k` over all symbols
`b : Fin σ` equals `k` (`k = ∑_b k_b`, Section 4.1). -/
theorem sum_rangeCountBefore_eq {σ : ℕ} (rangeArr : ℕ → Fin σ) (k : ℕ) :
    ∑ b : Fin σ, rangeCountBefore rangeArr b k = k := by
  induction k with
  | zero => simp
  | succ k ih =>
    simp [Finset.sum_add_distrib, ih]

/-- Symmetric form `k = ∑_b rangeCountBefore rangeArr b k` (Section 4.1). -/
theorem eq_sum_rangeCountBefore {σ : ℕ} (rangeArr : ℕ → Fin σ) (k : ℕ) :
    k = ∑ b : Fin σ, rangeCountBefore rangeArr b k :=
  (sum_rangeCountBefore_eq rangeArr k).symm

/-- An array `rangeArr : ℕ → Fin σ` is a valid range table for precision `r` and frequency
distribution `f : Fin σ → ℕ` if every symbol `a` occurs exactly `f a` times in
`rangeArr[0..2^r-1]` (Section 3.2). -/
def IsValidRangeTable {σ : ℕ} (r : ℕ) (f : Fin σ → ℕ) (rangeArr : ℕ → Fin σ) : Prop :=
  ∀ a : Fin σ, rangeCountBefore rangeArr a (2 ^ r) = f a

theorem isValidRangeTable_def {σ : ℕ} (r : ℕ) (f : Fin σ → ℕ) (rangeArr : ℕ → Fin σ) :
    IsValidRangeTable r f rangeArr ↔ ∀ a : Fin σ, rangeCountBefore rangeArr a (2 ^ r) = f a :=
  Iff.rfl

/-- If `rangeArr` is a valid range table for `r` and `f`, then the frequencies `f a` sum to `2^r`.
-/
theorem sum_freq_eq_two_pow_of_isValidRangeTable {σ : ℕ} {r : ℕ} {f : Fin σ → ℕ}
    {rangeArr : ℕ → Fin σ} (h : IsValidRangeTable r f rangeArr) :
    ∑ a : Fin σ, f a = 2 ^ r := by
  calc
    ∑ a : Fin σ, f a = ∑ a : Fin σ, rangeCountBefore rangeArr a (2 ^ r) := by
      refine Finset.sum_congr rfl fun a _ ↦ (h a).symm
    _ = 2 ^ r := sum_rangeCountBefore_eq rangeArr (2 ^ r)

/-- In a valid range table, for every `k ≤ 2^r` and `a : Fin σ`, `rangeCountBefore rangeArr a k`
is at most `f a`. -/
theorem IsValidRangeTable.rangeCountBefore_le_freq {σ : ℕ} {r : ℕ} {f : Fin σ → ℕ}
    {rangeArr : ℕ → Fin σ} (h : IsValidRangeTable r f rangeArr) (a : Fin σ) {k : ℕ}
    (hk : k ≤ 2 ^ r) :
    rangeCountBefore rangeArr a k ≤ f a := by
  rw [← h a]
  exact rangeCountBefore_mono hk

/-- In a valid range table, at any position `k < 2^r`, the prefix count of `rangeArr k` before `k`
is strictly less than `f (rangeArr k)`. -/
theorem IsValidRangeTable.rangeCountBefore_lt_freq {σ : ℕ} {r : ℕ} {f : Fin σ → ℕ}
    {rangeArr : ℕ → Fin σ} (h : IsValidRangeTable r f rangeArr) {k : ℕ} (hk : k < 2 ^ r) :
    rangeCountBefore rangeArr (rangeArr k) k < f (rangeArr k) := by
  rw [← h (rangeArr k)]
  exact rangeCountBefore_lt_of_eq hk rfl

/-- In a valid range table, every symbol `rangeArr k` occurring at `k < 2^r` has strictly positive
frequency `0 < f (rangeArr k)`. -/
theorem IsValidRangeTable.freq_rangeArr_pos {σ : ℕ} {r : ℕ} {f : Fin σ → ℕ}
    {rangeArr : ℕ → Fin σ} (h : IsValidRangeTable r f rangeArr) {k : ℕ} (hk : k < 2 ^ r) :
    0 < f (rangeArr k) :=
  Nat.zero_lt_of_lt (h.rangeCountBefore_lt_freq hk)

/-- A mapping `shuffle : ℕ → ℕ` is a valid tANS shuffle for precision `r` and frequencies `f` if it
maps `[0, 2^r)` into `[0, 2^r)` and is strictly increasing on each symbol's cumulative-frequency
interval `[c_a, c_a + f_a)` (Equation `(6)`, `\label{eq:decode-shuffle}`). -/
def IsValidShuffle {σ : ℕ} (r : ℕ) (f : Fin σ → ℕ) (shuffle : ℕ → ℕ) : Prop :=
  (∀ z < 2 ^ r, shuffle z < 2 ^ r) ∧
    ∀ a : Fin σ, ∀ i j : ℕ, i < j → j < f a →
      shuffle (cumFreq f a + i) < shuffle (cumFreq f a + j)

theorem isValidShuffle_def {σ : ℕ} (r : ℕ) (f : Fin σ → ℕ) (shuffle : ℕ → ℕ) :
    IsValidShuffle r f shuffle ↔
      (∀ z < 2 ^ r, shuffle z < 2 ^ r) ∧
        ∀ a : Fin σ, ∀ i j : ℕ, i < j → j < f a →
          shuffle (cumFreq f a + i) < shuffle (cumFreq f a + j) :=
  Iff.rfl

/-- Equation `(6)` (`\label{eq:decode-shuffle}`) implies `i ≤ shuffle[c_a + i]` for all
`0 ≤ i < f_a` (used in Section 3.2 to deduce `x' ≥ 2^r + (x mod f_a) > x`). -/
theorem le_shuffle_cumFreq_add {σ : ℕ} {r : ℕ} {f : Fin σ → ℕ} {shuffle : ℕ → ℕ}
    (h : IsValidShuffle r f shuffle) (a : Fin σ) {i : ℕ} (hi : i < f a) :
    i ≤ shuffle (cumFreq f a + i) := by
  induction i with
  | zero => exact Nat.zero_le _
  | succ i ih =>
    have hi' : i < f a := Nat.lt_of_succ_lt hi
    have h1 : i ≤ shuffle (cumFreq f a + i) := ih hi'
    have h2 : shuffle (cumFreq f a + i) < shuffle (cumFreq f a + (i + 1)) :=
      h.2 a i (i + 1) (Nat.lt_succ_self i) hi
    omega

/-- A mapping `shuffle : ℕ → ℕ` is a valid tANS shuffle permutation for precision `r` and
frequencies `f` if it is a bijection from `[0, 2^r)` onto `[0, 2^r)` satisfying Equation `(6)`
(`\label{eq:decode-shuffle}`). -/
def IsValidShufflePerm {σ : ℕ} (r : ℕ) (f : Fin σ → ℕ) (shuffle : ℕ → ℕ) : Prop :=
  Set.BijOn shuffle (Set.Iio (2 ^ r)) (Set.Iio (2 ^ r)) ∧
    ∀ a : Fin σ, ∀ i j : ℕ, i < j → j < f a →
      shuffle (cumFreq f a + i) < shuffle (cumFreq f a + j)

theorem isValidShufflePerm_def {σ : ℕ} (r : ℕ) (f : Fin σ → ℕ) (shuffle : ℕ → ℕ) :
    IsValidShufflePerm r f shuffle ↔
      Set.BijOn shuffle (Set.Iio (2 ^ r)) (Set.Iio (2 ^ r)) ∧
        ∀ a : Fin σ, ∀ i j : ℕ, i < j → j < f a →
          shuffle (cumFreq f a + i) < shuffle (cumFreq f a + j) :=
  Iff.rfl

/-- Every `IsValidShufflePerm` is in particular an `IsValidShuffle`. -/
theorem IsValidShufflePerm.isValidShuffle {σ : ℕ} {r : ℕ} {f : Fin σ → ℕ} {shuffle : ℕ → ℕ}
    (h : IsValidShufflePerm r f shuffle) :
    IsValidShuffle r f shuffle :=
  ⟨fun _ hz ↦ h.1.mapsTo hz, h.2⟩

/-! ### Section 3.2: Constructing `shuffle` and `unshuffle` from a Range Table -/

/-- The inverse shuffle `unshuffle[k] = c_a + k_a` derived from a range array `rangeArr`, where
`a = rangeArr k` and `k_a = rangeCountBefore rangeArr a k` is the number of occurrences of `a` in
`rangeArr[0..k-1]` (Section 3.2). -/
@[expose] def unshuffleFromRange {σ : ℕ} (f : Fin σ → ℕ) (rangeArr : ℕ → Fin σ) (k : ℕ) : ℕ :=
  cumFreq f (rangeArr k) + rangeCountBefore rangeArr (rangeArr k) k

theorem unshuffleFromRange_def {σ : ℕ} (f : Fin σ → ℕ) (rangeArr : ℕ → Fin σ) (k : ℕ) :
    unshuffleFromRange f rangeArr k =
      cumFreq f (rangeArr k) + rangeCountBefore rangeArr (rangeArr k) k :=
  rfl

/-- In a valid range table, `unshuffleFromRange f rangeArr k < 2^r` for every `k < 2^r`. -/
theorem IsValidRangeTable.unshuffleFromRange_lt_two_pow {σ : ℕ} {r : ℕ} {f : Fin σ → ℕ}
    {rangeArr : ℕ → Fin σ} (h : IsValidRangeTable r f rangeArr) {k : ℕ} (hk : k < 2 ^ r) :
    unshuffleFromRange f rangeArr k < 2 ^ r := by
  unfold unshuffleFromRange
  have hlt : rangeCountBefore rangeArr (rangeArr k) k < f (rangeArr k) :=
    h.rangeCountBefore_lt_freq hk
  have hsum : cumFreq f (rangeArr k) + f (rangeArr k) ≤ 2 ^ r := by
    rw [← sum_freq_eq_two_pow_of_isValidRangeTable h]
    exact cumFreq_add_freq_le_sum f (rangeArr k)
  omega

/-- In a valid range table, for every symbol `a : Fin σ` and offset `δ < f a`, there exists a
unique index `k < 2^r` such that `rangeArr k = a` and `rangeCountBefore rangeArr a k = δ`. -/
theorem IsValidRangeTable.existsUnique_lt_two_pow {σ : ℕ} {r : ℕ} {f : Fin σ → ℕ}
    {rangeArr : ℕ → Fin σ} (h : IsValidRangeTable r f rangeArr) (a : Fin σ) {δ : ℕ}
    (hδ : δ < f a) :
    ∃! k, k < 2 ^ r ∧ rangeArr k = a ∧ rangeCountBefore rangeArr a k = δ := by
  have hδ' : δ < rangeCountBefore rangeArr a (2 ^ r) := by rw [h a]; exact hδ
  rcases exists_lt_rangeArr_eq_and_rangeCountBefore_eq rangeArr a (2 ^ r) hδ' with
    ⟨k, hk1, hk2, hk3⟩
  refine ⟨k, ⟨hk1, hk2, hk3⟩, ?_⟩
  rintro j ⟨_, hj2, hj3⟩
  exact eq_of_rangeArr_eq_of_rangeCountBefore_eq hj2 hk2 (hj3.trans hk3.symm)

/-- The index `k` of the `(δ + 1)`-th occurrence (0-indexed `δ`-th occurrence) of symbol `a` in
`rangeArr`, characterized by `rangeArr k = a` and `rangeCountBefore rangeArr a k = δ`
(Section 3.2 and Section 4.1). -/
noncomputable def nthOccurrence {σ : ℕ} (rangeArr : ℕ → Fin σ) (a : Fin σ) (δ : ℕ) : ℕ :=
  sInf {k : ℕ | rangeArr k = a ∧ rangeCountBefore rangeArr a k = δ}

theorem nthOccurrence_def {σ : ℕ} (rangeArr : ℕ → Fin σ) (a : Fin σ) (δ : ℕ) :
    nthOccurrence rangeArr a δ =
      sInf {k : ℕ | rangeArr k = a ∧ rangeCountBefore rangeArr a k = δ} := by
  unfold nthOccurrence; rfl

/-- If `rangeArr k = a` and `rangeCountBefore rangeArr a k = δ`, then
`nthOccurrence rangeArr a δ = k`. -/
theorem nthOccurrence_eq_of_rangeArr_eq_of_rangeCountBefore_eq {σ : ℕ} {rangeArr : ℕ → Fin σ}
    {a : Fin σ} {δ k : ℕ} (hk1 : rangeArr k = a) (hk2 : rangeCountBefore rangeArr a k = δ) :
    nthOccurrence rangeArr a δ = k := by
  unfold nthOccurrence
  have hset : {j : ℕ | rangeArr j = a ∧ rangeCountBefore rangeArr a j = δ} = {k} := by
    ext j
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    constructor
    · rintro ⟨hj1, hj2⟩
      exact eq_of_rangeArr_eq_of_rangeCountBefore_eq hj1 hk1 (hj2.trans hk2.symm)
    · rintro rfl
      exact ⟨hk1, hk2⟩
  rw [hset, csInf_singleton]

@[simp, grind =]
theorem nthOccurrence_rangeArr_rangeCountBefore {σ : ℕ} (rangeArr : ℕ → Fin σ) (k : ℕ) :
    nthOccurrence rangeArr (rangeArr k) (rangeCountBefore rangeArr (rangeArr k) k) = k :=
  nthOccurrence_eq_of_rangeArr_eq_of_rangeCountBefore_eq rfl rfl

/-- When `δ < rangeCountBefore rangeArr a N`, the `δ`-th occurrence of `a` occurs at an index
`nthOccurrence rangeArr a δ < N`, carries symbol `a`, and has prefix count `δ`. -/
theorem nthOccurrence_spec_of_lt_rangeCountBefore {σ : ℕ} (rangeArr : ℕ → Fin σ) (a : Fin σ)
    (N : ℕ) {δ : ℕ} (hδ : δ < rangeCountBefore rangeArr a N) :
    nthOccurrence rangeArr a δ < N ∧
      rangeArr (nthOccurrence rangeArr a δ) = a ∧
      rangeCountBefore rangeArr a (nthOccurrence rangeArr a δ) = δ := by
  rcases exists_lt_rangeArr_eq_and_rangeCountBefore_eq rangeArr a N hδ with ⟨k, hkN, hka, hkδ⟩
  have heq : nthOccurrence rangeArr a δ = k :=
    nthOccurrence_eq_of_rangeArr_eq_of_rangeCountBefore_eq hka hkδ
  rw [heq]
  exact ⟨hkN, hka, hkδ⟩

/-- In a valid range table, for `δ < f a`, `nthOccurrence rangeArr a δ < 2^r`. -/
theorem IsValidRangeTable.nthOccurrence_lt_two_pow {σ : ℕ} {r : ℕ} {f : Fin σ → ℕ}
    {rangeArr : ℕ → Fin σ} (h : IsValidRangeTable r f rangeArr) {a : Fin σ} {δ : ℕ}
    (hδ : δ < f a) :
    nthOccurrence rangeArr a δ < 2 ^ r :=
  (nthOccurrence_spec_of_lt_rangeCountBefore rangeArr a (2 ^ r) ((h a).symm ▸ hδ)).1

/-- In a valid range table, for `δ < f a`, `rangeArr (nthOccurrence rangeArr a δ) = a`. -/
theorem IsValidRangeTable.rangeArr_nthOccurrence {σ : ℕ} {r : ℕ} {f : Fin σ → ℕ}
    {rangeArr : ℕ → Fin σ} (h : IsValidRangeTable r f rangeArr) {a : Fin σ} {δ : ℕ}
    (hδ : δ < f a) :
    rangeArr (nthOccurrence rangeArr a δ) = a :=
  (nthOccurrence_spec_of_lt_rangeCountBefore rangeArr a (2 ^ r) ((h a).symm ▸ hδ)).2.1

/-- In a valid range table, for `δ < f a`,
`rangeCountBefore rangeArr a (nthOccurrence rangeArr a δ) = δ`. -/
theorem IsValidRangeTable.rangeCountBefore_nthOccurrence {σ : ℕ} {r : ℕ} {f : Fin σ → ℕ}
    {rangeArr : ℕ → Fin σ} (h : IsValidRangeTable r f rangeArr) {a : Fin σ} {δ : ℕ}
    (hδ : δ < f a) :
    rangeCountBefore rangeArr a (nthOccurrence rangeArr a δ) = δ :=
  (nthOccurrence_spec_of_lt_rangeCountBefore rangeArr a (2 ^ r) ((h a).symm ▸ hδ)).2.2

/-- In a valid range table, `nthOccurrence rangeArr a` is strictly increasing on `[0, f a)`. -/
theorem IsValidRangeTable.nthOccurrence_lt_nthOccurrence {σ : ℕ} {r : ℕ} {f : Fin σ → ℕ}
    {rangeArr : ℕ → Fin σ} (h : IsValidRangeTable r f rangeArr) {a : Fin σ} {i j : ℕ}
    (hij : i < j) (hj : j < f a) :
    nthOccurrence rangeArr a i < nthOccurrence rangeArr a j := by
  have hi : i < f a := hij.trans hj
  by_contra hnot
  have hle : nthOccurrence rangeArr a j ≤ nthOccurrence rangeArr a i := Nat.le_of_not_lt hnot
  have hmono := rangeCountBefore_mono (rangeArr := rangeArr) (a := a) hle
  rw [h.rangeCountBefore_nthOccurrence hi, h.rangeCountBefore_nthOccurrence hj] at hmono
  omega

/-- The shuffle table `shuffle[0..2^r-1]` constructed from a range array `rangeArr`: for
`z = c_a + δ ∈ [c_a, c_a + f_a)`, `shuffle[z]` is the index `nthOccurrence rangeArr a δ` of the
`(δ + 1)`-th occurrence of `a` in `rangeArr` (Section 3.2, Figure 4). -/
noncomputable def shuffleFromRange {σ : ℕ} (r : ℕ) (f : Fin σ → ℕ)
    (hf : ∑ b : Fin σ, f b = 2 ^ r) (rangeArr : ℕ → Fin σ) (z : ℕ) : ℕ :=
  if hz : z < 2 ^ r then
    let a := findSymbol f z (hf.symm ▸ hz)
    nthOccurrence rangeArr a (z - cumFreq f a)
  else 0

theorem shuffleFromRange_def {σ : ℕ} (r : ℕ) (f : Fin σ → ℕ)
    (hf : ∑ b : Fin σ, f b = 2 ^ r) (rangeArr : ℕ → Fin σ) (z : ℕ) :
    shuffleFromRange r f hf rangeArr z =
      if hz : z < 2 ^ r then
        let a := findSymbol f z (hf.symm ▸ hz)
        nthOccurrence rangeArr a (z - cumFreq f a)
      else 0 := by
  unfold shuffleFromRange; rfl

/-- For `δ < f a`, `shuffleFromRange` at `c_a + δ` equals `nthOccurrence rangeArr a δ`
(Section 3.2). -/
@[simp, grind =]
theorem shuffleFromRange_cumFreq_add {σ : ℕ} {r : ℕ} {f : Fin σ → ℕ}
    (hf : ∑ b : Fin σ, f b = 2 ^ r) (rangeArr : ℕ → Fin σ) {a : Fin σ} {δ : ℕ}
    (hδ : δ < f a) :
    shuffleFromRange r f hf rangeArr (cumFreq f a + δ) = nthOccurrence rangeArr a δ := by
  have hz : cumFreq f a + δ < 2 ^ r := by
    have hsum : cumFreq f a + f a ≤ 2 ^ r := hf ▸ cumFreq_add_freq_le_sum f a
    omega
  unfold shuffleFromRange
  split_ifs
  dsimp only
  rw [findSymbol_cumFreq_add f hδ (hf.symm ▸ hz), Nat.add_sub_cancel_left]

/-- In a valid range table, `unshuffleFromRange` is a left inverse to `shuffleFromRange` on
`[0, 2^r)`: `unshuffle[shuffle[z]] = z` for all `z < 2^r` (Section 3.2). -/
@[simp]
theorem unshuffleFromRange_shuffleFromRange {σ : ℕ} {r : ℕ} {f : Fin σ → ℕ}
    (hf : ∑ b : Fin σ, f b = 2 ^ r) {rangeArr : ℕ → Fin σ}
    (hvalid : IsValidRangeTable r f rangeArr) {z : ℕ} (hz : z < 2 ^ r) :
    unshuffleFromRange f rangeArr (shuffleFromRange r f hf rangeArr z) = z := by
  have hz' : z < ∑ b : Fin σ, f b := hf.symm ▸ hz
  set a := findSymbol f z hz'
  have hle : cumFreq f a ≤ z := cumFreq_findSymbol_le f z hz'
  have hlt : z < cumFreq f a + f a := lt_cumFreq_add_freq_findSymbol f z hz'
  have hδ : z - cumFreq f a < f a := by omega
  have hshuf : shuffleFromRange r f hf rangeArr z = nthOccurrence rangeArr a (z - cumFreq f a) := by
    unfold shuffleFromRange
    split_ifs
    rfl
  rw [hshuf]
  unfold unshuffleFromRange
  rw [hvalid.rangeArr_nthOccurrence hδ, hvalid.rangeCountBefore_nthOccurrence hδ,
    Nat.add_sub_of_le hle]

/-- In a valid range table, `shuffleFromRange` is a left inverse to `unshuffleFromRange` on
`[0, 2^r)`: `shuffle[unshuffle[k]] = k` for all `k < 2^r` (Section 3.2). -/
@[simp]
theorem shuffleFromRange_unshuffleFromRange {σ : ℕ} {r : ℕ} {f : Fin σ → ℕ}
    (hf : ∑ b : Fin σ, f b = 2 ^ r) {rangeArr : ℕ → Fin σ}
    (hvalid : IsValidRangeTable r f rangeArr) {k : ℕ} (hk : k < 2 ^ r) :
    shuffleFromRange r f hf rangeArr (unshuffleFromRange f rangeArr k) = k := by
  unfold unshuffleFromRange
  rw [shuffleFromRange_cumFreq_add hf rangeArr (hvalid.rangeCountBefore_lt_freq hk),
    nthOccurrence_rangeArr_rangeCountBefore]

/-- In a valid range table, `shuffleFromRange r f hf rangeArr` satisfies `IsValidShuffle`
(Section 3.2, Equation `(6)`). -/
theorem isValidShuffle_shuffleFromRange {σ : ℕ} {r : ℕ} {f : Fin σ → ℕ}
    (hf : ∑ b : Fin σ, f b = 2 ^ r) {rangeArr : ℕ → Fin σ}
    (hvalid : IsValidRangeTable r f rangeArr) :
    IsValidShuffle r f (shuffleFromRange r f hf rangeArr) := by
  constructor
  · intro z hz
    have hz' : z < ∑ b : Fin σ, f b := hf.symm ▸ hz
    set a := findSymbol f z hz'
    have hle : cumFreq f a ≤ z := cumFreq_findSymbol_le f z hz'
    have hlt : z < cumFreq f a + f a := lt_cumFreq_add_freq_findSymbol f z hz'
    have hδ : z - cumFreq f a < f a := by omega
    unfold shuffleFromRange
    split_ifs
    exact hvalid.nthOccurrence_lt_two_pow hδ
  · intro a i j hij hj
    have hi : i < f a := hij.trans hj
    rw [shuffleFromRange_cumFreq_add hf rangeArr hi,
      shuffleFromRange_cumFreq_add hf rangeArr hj]
    exact hvalid.nthOccurrence_lt_nthOccurrence hij hj

/-- In a valid range table, `shuffleFromRange r f hf rangeArr` is a bijection from `[0, 2^r)`
onto `[0, 2^r)` (Section 3.2). -/
theorem bijOn_shuffleFromRange {σ : ℕ} {r : ℕ} {f : Fin σ → ℕ}
    (hf : ∑ b : Fin σ, f b = 2 ^ r) {rangeArr : ℕ → Fin σ}
    (hvalid : IsValidRangeTable r f rangeArr) :
    Set.BijOn (shuffleFromRange r f hf rangeArr) (Set.Iio (2 ^ r)) (Set.Iio (2 ^ r)) := by
  refine ⟨fun z hz ↦ (isValidShuffle_shuffleFromRange hf hvalid).1 z hz, ?_, ?_⟩
  · intro z₁ hz₁ z₂ hz₂ hEq
    have h1 := unshuffleFromRange_shuffleFromRange hf hvalid hz₁
    have h2 := unshuffleFromRange_shuffleFromRange hf hvalid hz₂
    rw [hEq] at h1
    exact h1.symm.trans h2
  · intro k hk
    exact ⟨unshuffleFromRange f rangeArr k, hvalid.unshuffleFromRange_lt_two_pow hk,
      shuffleFromRange_unshuffleFromRange hf hvalid hk⟩

/-- In a valid range table, `unshuffleFromRange f rangeArr` is a bijection from `[0, 2^r)`
onto `[0, 2^r)` (Section 3.2). -/
theorem bijOn_unshuffleFromRange {σ : ℕ} {r : ℕ} {f : Fin σ → ℕ}
    (hf : ∑ b : Fin σ, f b = 2 ^ r) {rangeArr : ℕ → Fin σ}
    (hvalid : IsValidRangeTable r f rangeArr) :
    Set.BijOn (unshuffleFromRange f rangeArr) (Set.Iio (2 ^ r)) (Set.Iio (2 ^ r)) := by
  refine ⟨fun k hk ↦ hvalid.unshuffleFromRange_lt_two_pow hk, ?_, ?_⟩
  · intro k₁ hk₁ k₂ hk₂ hEq
    have h1 := shuffleFromRange_unshuffleFromRange hf hvalid hk₁
    have h2 := shuffleFromRange_unshuffleFromRange hf hvalid hk₂
    rw [hEq] at h1
    exact h1.symm.trans h2
  · intro z hz
    exact ⟨shuffleFromRange r f hf rangeArr z, (isValidShuffle_shuffleFromRange hf hvalid).1 z hz,
      unshuffleFromRange_shuffleFromRange hf hvalid hz⟩

/-- The permutation of `Fin (2^r)` induced by `shuffleFromRange` and `unshuffleFromRange` for a
valid range table (Section 3.2). -/
noncomputable def shufflePermFromRange {σ : ℕ} (r : ℕ) (f : Fin σ → ℕ)
    (hf : ∑ b : Fin σ, f b = 2 ^ r) (rangeArr : ℕ → Fin σ)
    (hvalid : IsValidRangeTable r f rangeArr) : Equiv.Perm (Fin (2 ^ r)) where
  toFun z := ⟨shuffleFromRange r f hf rangeArr z.val,
    (isValidShuffle_shuffleFromRange hf hvalid).1 z.val z.isLt⟩
  invFun k := ⟨unshuffleFromRange f rangeArr k.val,
    hvalid.unshuffleFromRange_lt_two_pow k.isLt⟩
  left_inv z := Fin.ext (unshuffleFromRange_shuffleFromRange hf hvalid z.isLt)
  right_inv k := Fin.ext (shuffleFromRange_unshuffleFromRange hf hvalid k.isLt)

@[simp, grind =]
theorem val_shufflePermFromRange {σ : ℕ} {r : ℕ} {f : Fin σ → ℕ}
    (hf : ∑ b : Fin σ, f b = 2 ^ r) {rangeArr : ℕ → Fin σ}
    (hvalid : IsValidRangeTable r f rangeArr) (z : Fin (2 ^ r)) :
    (shufflePermFromRange r f hf rangeArr hvalid z).val =
      shuffleFromRange r f hf rangeArr z.val := by
  unfold shufflePermFromRange; rfl

@[simp, grind =]
theorem val_shufflePermFromRange_symm {σ : ℕ} {r : ℕ} {f : Fin σ → ℕ}
    (hf : ∑ b : Fin σ, f b = 2 ^ r) {rangeArr : ℕ → Fin σ}
    (hvalid : IsValidRangeTable r f rangeArr) (k : Fin (2 ^ r)) :
    ((shufflePermFromRange r f hf rangeArr hvalid).symm k).val =
      unshuffleFromRange f rangeArr k.val := by
  unfold shufflePermFromRange; rfl

/-- In a valid range table, `shuffleFromRange r f hf rangeArr` satisfies `IsValidShufflePerm`
(Section 3.2, Equation `(6)`). -/
theorem isValidShufflePerm_shuffleFromRange {σ : ℕ} {r : ℕ} {f : Fin σ → ℕ}
    (hf : ∑ b : Fin σ, f b = 2 ^ r) {rangeArr : ℕ → Fin σ}
    (hvalid : IsValidRangeTable r f rangeArr) :
    IsValidShufflePerm r f (shuffleFromRange r f hf rangeArr) :=
  ⟨bijOn_shuffleFromRange hf hvalid, (isValidShuffle_shuffleFromRange hf hvalid).2⟩

/-! ### Section 3.2: Tabled ANS (tANS) Encoding and Decoding -/

/-- Tabled ANS top-bit encoding transformation `x' = 2^r + shuffle[c_a + (x mod f_a)]`
(Equation `(5)`, `\label{eq:encode-shuffle}`). -/
@[expose] def tansEncodeTop {σ : ℕ} (r : ℕ) (f : Fin σ → ℕ) (shuffle : ℕ → ℕ) (a : Fin σ)
    (x : ℕ) : ℕ :=
  2 ^ r + shuffle (cumFreq f a + x % f a)

theorem tansEncodeTop_def {σ : ℕ} (r : ℕ) (f : Fin σ → ℕ) (shuffle : ℕ → ℕ)
    (a : Fin σ) (x : ℕ) :
    tansEncodeTop r f shuffle a x = 2 ^ r + shuffle (cumFreq f a + x % f a) :=
  rfl

/-- The tANS encoded top bits `x' = tansEncodeTop r f shuffle a x` always satisfy `2^r ≤ x'`. -/
theorem two_pow_le_tansEncodeTop {σ : ℕ} (r : ℕ) (f : Fin σ → ℕ) (shuffle : ℕ → ℕ)
    (a : Fin σ) (x : ℕ) :
    2 ^ r ≤ tansEncodeTop r f shuffle a x := by
  unfold tansEncodeTop
  omega

/-- When `shuffle` is a valid shuffle, `0 < f a`, and `∑ b, f b = 2^r`, the encoded top bits
satisfy `tansEncodeTop r f shuffle a x < 2^{r+1}` (Section 3.2). -/
theorem tansEncodeTop_lt_two_pow_succ {σ : ℕ} {r : ℕ} {f : Fin σ → ℕ} {shuffle : ℕ → ℕ}
    (hshuf : IsValidShuffle r f shuffle) {a : Fin σ} (hfa : 0 < f a)
    (hf : ∑ b : Fin σ, f b = 2 ^ r) (x : ℕ) :
    tansEncodeTop r f shuffle a x < 2 ^ (r + 1) := by
  unfold tansEncodeTop
  have hlt : shuffle (cumFreq f a + x % f a) < 2 ^ r :=
    hshuf.1 _ (cumFreq_add_mod_lt_two_pow hfa hf x)
  rw [pow_succ']
  omega

/-- Under Equation `(6)` (`IsValidShuffle`), when `f a ≤ 2^r` and `f a ≤ x < 2 · f a`, the tANS
encoded top bits satisfy `x ≤ tansEncodeTop r f shuffle a x` (Section 3.2). -/
theorem le_tansEncodeTop {σ : ℕ} {r : ℕ} {f : Fin σ → ℕ} {shuffle : ℕ → ℕ}
    (hshuf : IsValidShuffle r f shuffle) {a : Fin σ} {x : ℕ}
    (hfar : f a ≤ 2 ^ r) (hx1 : f a ≤ x) (hx2 : x < 2 * f a) :
    x ≤ tansEncodeTop r f shuffle a x := by
  have hfa : 0 < f a := by omega
  have hmod : x % f a = x - f a := by
    rw [Nat.mod_eq_sub_mod hx1, Nat.mod_eq_of_lt (by omega)]
  have hle : x % f a ≤ shuffle (cumFreq f a + x % f a) :=
    le_shuffle_cumFreq_add hshuf a (Nat.mod_lt x hfa)
  unfold tansEncodeTop
  omega

/-- Under Equation `(6)` (`IsValidShuffle`), when `f a < 2^r` and `f a ≤ x < 2 · f a`, the tANS
encoded top bits strictly increase `x` (`x < tansEncodeTop r f shuffle a x`, Section 3.2). -/
theorem lt_tansEncodeTop_of_lt {σ : ℕ} {r : ℕ} {f : Fin σ → ℕ} {shuffle : ℕ → ℕ}
    (hshuf : IsValidShuffle r f shuffle) {a : Fin σ} {x : ℕ}
    (hfar : f a < 2 ^ r) (hx1 : f a ≤ x) (hx2 : x < 2 * f a) :
    x < tansEncodeTop r f shuffle a x := by
  have hfa : 0 < f a := by omega
  have hmod : x % f a = x - f a := by
    rw [Nat.mod_eq_sub_mod hx1, Nat.mod_eq_of_lt (by omega)]
  have hle : x % f a ≤ shuffle (cumFreq f a + x % f a) :=
    le_shuffle_cumFreq_add hshuf a (Nat.mod_lt x hfa)
  unfold tansEncodeTop
  omega

/-- The tANS decoding lookup entry `decode[z] = (f_a + unshuffle[z] - c_a, a)` where
`a = range[z]` (Section 3.2). -/
@[expose] def tansDecodeTable {σ : ℕ} (f : Fin σ → ℕ) (rangeArr : ℕ → Fin σ)
    (unshuffle : ℕ → ℕ) (z : ℕ) : ℕ × Fin σ :=
  (f (rangeArr z) + unshuffle z - cumFreq f (rangeArr z), rangeArr z)

theorem tansDecodeTable_def {σ : ℕ} (f : Fin σ → ℕ) (rangeArr : ℕ → Fin σ) (unshuffle : ℕ → ℕ)
    (z : ℕ) :
    tansDecodeTable f rangeArr unshuffle z =
      (f (rangeArr z) + unshuffle z - cumFreq f (rangeArr z), rangeArr z) :=
  rfl

/-- When `unshuffle = unshuffleFromRange f rangeArr`, the decoded top-bit value at index `z`
simplifies directly to `f (rangeArr z) + rangeCountBefore rangeArr (rangeArr z) z`. -/
@[simp, grind =]
theorem tansDecodeTable_unshuffleFromRange {σ : ℕ} (f : Fin σ → ℕ) (rangeArr : ℕ → Fin σ)
    (z : ℕ) :
    tansDecodeTable f rangeArr (unshuffleFromRange f rangeArr) z =
      (f (rangeArr z) + rangeCountBefore rangeArr (rangeArr z) z, rangeArr z) := by
  unfold tansDecodeTable unshuffleFromRange
  ext
  · dsimp only
    omega
  · rfl

/-- Tabled ANS top-bit decoding `(x, a) = decode[x' mod 2^r]` (Section 3.2). -/
@[expose] def tansDecodeTop {σ : ℕ} (r : ℕ) (f : Fin σ → ℕ) (rangeArr : ℕ → Fin σ)
    (unshuffle : ℕ → ℕ) (x' : ℕ) : ℕ × Fin σ :=
  tansDecodeTable f rangeArr unshuffle (x' % 2 ^ r)

theorem tansDecodeTop_def {σ : ℕ} (r : ℕ) (f : Fin σ → ℕ) (rangeArr : ℕ → Fin σ)
    (unshuffle : ℕ → ℕ) (x' : ℕ) :
    tansDecodeTop r f rangeArr unshuffle x' =
      tansDecodeTable f rangeArr unshuffle (x' % 2 ^ r) :=
  rfl

/-- Exact top-bit round-trip identity for tabled ANS: for any valid range table `rangeArr` and
`f a ≤ x < 2 · f a`, decoding `tansEncodeTop` recovers `(x, a)` (Section 3.2). -/
@[simp]
theorem tansDecodeTop_tansEncodeTop {σ : ℕ} {r : ℕ} {f : Fin σ → ℕ}
    (hf : ∑ b : Fin σ, f b = 2 ^ r) {rangeArr : ℕ → Fin σ}
    (hvalid : IsValidRangeTable r f rangeArr) {a : Fin σ} {x : ℕ}
    (hx1 : f a ≤ x) (hx2 : x < 2 * f a) :
    tansDecodeTop r f rangeArr (unshuffleFromRange f rangeArr)
      (tansEncodeTop r f (shuffleFromRange r f hf rangeArr) a x) = (x, a) := by
  have hfa : 0 < f a := by omega
  have hmod_x : x % f a = x - f a := by
    rw [Nat.mod_eq_sub_mod hx1, Nat.mod_eq_of_lt (by omega)]
  have hmod_lt : x % f a < f a := Nat.mod_lt x hfa
  have hshuf :
      shuffleFromRange r f hf rangeArr (cumFreq f a + x % f a) =
        nthOccurrence rangeArr a (x % f a) :=
    shuffleFromRange_cumFreq_add hf rangeArr hmod_lt
  have hlt : nthOccurrence rangeArr a (x % f a) < 2 ^ r :=
    hvalid.nthOccurrence_lt_two_pow hmod_lt
  unfold tansDecodeTop tansEncodeTop
  rw [hshuf, Nat.add_mod_left, Nat.mod_eq_of_lt hlt, tansDecodeTable_unshuffleFromRange,
    hvalid.rangeArr_nthOccurrence hmod_lt, hvalid.rangeCountBefore_nthOccurrence hmod_lt, hmod_x]
  ext
  · dsimp only
    omega
  · rfl

/-- Exact top-bit round-trip identity for any valid shuffle mapping `shuffle` paired with its
inverse `unshuffle` and symbol lookup `rangeArr` on `[0, 2^r)` (Section 3.2). -/
theorem tansDecodeTop_tansEncodeTop_of_inv {σ : ℕ} {r : ℕ} {f : Fin σ → ℕ}
    (hf : ∑ b : Fin σ, f b = 2 ^ r) {shuffle unshuffle : ℕ → ℕ}
    {rangeArr : ℕ → Fin σ} (hshuf : IsValidShuffle r f shuffle)
    (hunshuf : ∀ z < 2 ^ r, unshuffle (shuffle z) = z)
    (hrange : ∀ (z : ℕ) (hz : z < 2 ^ r), rangeArr (shuffle z) = findSymbol f z (hf.symm ▸ hz))
    {a : Fin σ} {x : ℕ} (hx1 : f a ≤ x) (hx2 : x < 2 * f a) :
    tansDecodeTop r f rangeArr unshuffle (tansEncodeTop r f shuffle a x) = (x, a) := by
  have hfa : 0 < f a := by omega
  have hz : cumFreq f a + x % f a < 2 ^ r := cumFreq_add_mod_lt_two_pow hfa hf x
  have hk : shuffle (cumFreq f a + x % f a) < 2 ^ r := hshuf.1 _ hz
  have hmod_lt : x % f a < f a := Nat.mod_lt x hfa
  have hmod_x : x % f a = x - f a := by
    rw [Nat.mod_eq_sub_mod hx1, Nat.mod_eq_of_lt (by omega)]
  have hfind : findSymbol f (cumFreq f a + x % f a) (hf.symm ▸ hz) = a :=
    findSymbol_cumFreq_add f hmod_lt (hf.symm ▸ hz)
  unfold tansDecodeTop tansEncodeTop tansDecodeTable
  rw [Nat.add_mod_left, Nat.mod_eq_of_lt hk, hrange _ hz, hunshuf _ hz, hfind, hmod_x]
  ext
  · dsimp only
    omega
  · rfl

/-- Streaming tabled ANS `push(w, a)` operation (Section 3.2, Equation `(5)`): replaces the
extracted top bits `x = extractTopBits w (f a)` of `w` with `x' = tansEncodeTop r f shuffle a x`
while preserving the lowest `ℓ = bitShift w (f a)` bits of `w`. -/
@[expose] def tansPush {σ : ℕ} (r : ℕ) (f : Fin σ → ℕ) (shuffle : ℕ → ℕ) (w : ℕ) (a : Fin σ) :
    ℕ :=
  tansEncodeTop r f shuffle a (extractTopBits w (f a)) * 2 ^ bitShift w (f a) +
    w % 2 ^ bitShift w (f a)

theorem tansPush_def {σ : ℕ} (r : ℕ) (f : Fin σ → ℕ) (shuffle : ℕ → ℕ) (w : ℕ) (a : Fin σ) :
    tansPush r f shuffle w a =
      tansEncodeTop r f shuffle a (extractTopBits w (f a)) * 2 ^ bitShift w (f a) +
        w % 2 ^ bitShift w (f a) :=
  rfl

/-- The output of `tansPush r f shuffle w a` is always at least `2^r`. -/
theorem two_pow_le_tansPush {σ : ℕ} (r : ℕ) (f : Fin σ → ℕ) (shuffle : ℕ → ℕ)
    (w : ℕ) (a : Fin σ) :
    2 ^ r ≤ tansPush r f shuffle w a := by
  unfold tansPush
  have h1 : 2 ^ r ≤ tansEncodeTop r f shuffle a (extractTopBits w (f a)) :=
    two_pow_le_tansEncodeTop r f shuffle a _
  have h2 : 1 ≤ 2 ^ bitShift w (f a) := Nat.two_pow_pos _
  have h3 : 2 ^ r * 1 ≤
      tansEncodeTop r f shuffle a (extractTopBits w (f a)) * 2 ^ bitShift w (f a) :=
    Nat.mul_le_mul h1 h2
  omega

/-- Under `IsValidShuffle`, when `0 < f a ≤ 2^r ≤ w`, `w ≤ tansPush r f shuffle w a`. -/
theorem le_tansPush {σ : ℕ} {r : ℕ} {f : Fin σ → ℕ} {shuffle : ℕ → ℕ}
    (hshuf : IsValidShuffle r f shuffle) {w : ℕ} {a : Fin σ}
    (hfa : 0 < f a) (hfar : f a ≤ 2 ^ r) (hw : 2 ^ r ≤ w) :
    w ≤ tansPush r f shuffle w a := by
  have hfw : f a ≤ w := hfar.trans hw
  have hdecomp := extractTopBits_mul_two_pow_bitShift_add_mod hfa hfw
  have htop : extractTopBits w (f a) ≤ tansEncodeTop r f shuffle a (extractTopBits w (f a)) :=
    le_tansEncodeTop hshuf hfar (le_extractTopBits hfa hfw) (extractTopBits_lt_two_mul hfa hfw)
  unfold tansPush
  have hmul :
      extractTopBits w (f a) * 2 ^ bitShift w (f a) ≤
        tansEncodeTop r f shuffle a (extractTopBits w (f a)) * 2 ^ bitShift w (f a) :=
    Nat.mul_le_mul_right _ htop
  omega

/-- Under `IsValidShuffle`, when `0 < f a < 2^r` and `2^r ≤ w`, `tansPush` strictly increases
the state (`w < tansPush r f shuffle w a`, Section 3.2). -/
theorem lt_tansPush_of_lt {σ : ℕ} {r : ℕ} {f : Fin σ → ℕ} {shuffle : ℕ → ℕ}
    (hshuf : IsValidShuffle r f shuffle) {w : ℕ} {a : Fin σ}
    (hfa : 0 < f a) (hfar : f a < 2 ^ r) (hw : 2 ^ r ≤ w) :
    w < tansPush r f shuffle w a := by
  have hfw : f a ≤ w := hfar.le.trans hw
  have hdecomp := extractTopBits_mul_two_pow_bitShift_add_mod hfa hfw
  have htop : extractTopBits w (f a) < tansEncodeTop r f shuffle a (extractTopBits w (f a)) :=
    lt_tansEncodeTop_of_lt hshuf hfar (le_extractTopBits hfa hfw)
      (extractTopBits_lt_two_mul hfa hfw)
  unfold tansPush
  have hmul :
      extractTopBits w (f a) * 2 ^ bitShift w (f a) <
        tansEncodeTop r f shuffle a (extractTopBits w (f a)) * 2 ^ bitShift w (f a) :=
    Nat.mul_lt_mul_of_pos_right htop (Nat.two_pow_pos _)
  omega

/-- Under `IsValidShuffle`, when `0 < f a` and `∑ b, f b = 2^r`, the base-2 logarithm of
`tansPush r f shuffle w a` is `r + bitShift w (f a)` (Section 3.2 and Section 4.1). -/
theorem log_tansPush_eq {σ : ℕ} {r : ℕ} {f : Fin σ → ℕ} {shuffle : ℕ → ℕ}
    (hshuf : IsValidShuffle r f shuffle) (w : ℕ) {a : Fin σ}
    (hfa : 0 < f a) (hf : ∑ b : Fin σ, f b = 2 ^ r) :
    Nat.log 2 (tansPush r f shuffle w a) = r + bitShift w (f a) := by
  unfold tansPush
  exact log_mul_two_pow_add_eq
    (two_pow_le_tansEncodeTop r f shuffle a _)
    (tansEncodeTop_lt_two_pow_succ hshuf hfa hf _)
    (Nat.mod_lt w (Nat.two_pow_pos _))

/-- Single-step base-2 logarithmic bit increase of `tansPush` (Section 4.1, Equation `(8)`): when
`0 < f a ≤ 2^r ≤ w` and `IsValidShuffle r f shuffle`,
`log₂(tansPush r f shuffle w a) - log₂ w ≤ log₂ x' - log₂ x`. -/
theorem logb_two_tansPush_sub_le {σ : ℕ} {r : ℕ} {f : Fin σ → ℕ} {shuffle : ℕ → ℕ}
    (hshuf : IsValidShuffle r f shuffle) {w : ℕ} {a : Fin σ}
    (hfa : 0 < f a) (hfar : f a ≤ 2 ^ r) (hw : 2 ^ r ≤ w) :
    Real.logb 2 ((tansPush r f shuffle w a : ℕ) : ℝ) - Real.logb 2 (w : ℝ) ≤
      Real.logb 2 ((tansEncodeTop r f shuffle a (extractTopBits w (f a)) : ℕ) : ℝ) -
        Real.logb 2 ((extractTopBits w (f a) : ℕ) : ℝ) := by
  have hfw : f a ≤ w := hfar.trans hw
  have hx_le : f a ≤ extractTopBits w (f a) := le_extractTopBits hfa hfw
  have hx_lt : extractTopBits w (f a) < 2 * f a := extractTopBits_lt_two_mul hfa hfw
  have hx_pos : 0 < extractTopBits w (f a) := lt_of_lt_of_le hfa hx_le
  have hxx' : extractTopBits w (f a) ≤ tansEncodeTop r f shuffle a (extractTopBits w (f a)) :=
    le_tansEncodeTop hshuf hfar hx_le hx_lt
  have hstep := logb_two_mul_pow_add_sub_le
    (ℓ := bitShift w (f a)) (Δ := w % 2 ^ bitShift w (f a)) hx_pos hxx'
  rw [extractTopBits_mul_two_pow_bitShift_add_mod hfa hfw] at hstep
  exact hstep

/-- Streaming tabled ANS `pop(w')` operation (Section 3.2): extracts the highest `r + 1` bits
`x' = ⌊w' / 2^{⌊log₂ w'⌋ - r}⌋` of `w'`, decodes `(x, a)` via `tansDecodeTop`, and restores
`w = x · 2^{⌊log₂ w'⌋ - r} + (w' mod 2^{⌊log₂ w'⌋ - r})`. -/
@[expose] def tansPop {σ : ℕ} (r : ℕ) (f : Fin σ → ℕ) (rangeArr : ℕ → Fin σ) (unshuffle : ℕ → ℕ)
    (w' : ℕ) : ℕ × Fin σ :=
  let ℓ := Nat.log 2 w' - r
  let p := tansDecodeTop r f rangeArr unshuffle (w' / 2 ^ ℓ)
  (p.1 * 2 ^ ℓ + w' % 2 ^ ℓ, p.2)

theorem tansPop_def {σ : ℕ} (r : ℕ) (f : Fin σ → ℕ) (rangeArr : ℕ → Fin σ)
    (unshuffle : ℕ → ℕ) (w' : ℕ) :
    tansPop r f rangeArr unshuffle w' =
      let ℓ := Nat.log 2 w' - r
      let p := tansDecodeTop r f rangeArr unshuffle (w' / 2 ^ ℓ)
      (p.1 * 2 ^ ℓ + w' % 2 ^ ℓ, p.2) :=
  rfl

/-- Exact invertibility of streaming tabled ANS: `pop(push(w, a)) = (w, a)` for any valid range
table `rangeArr` whenever `0 < f a` and `2^r ≤ w` (Section 3.2). -/
@[simp]
theorem tansPop_tansPush {σ : ℕ} {r : ℕ} {f : Fin σ → ℕ}
    (hf : ∑ b : Fin σ, f b = 2 ^ r) {rangeArr : ℕ → Fin σ}
    (hvalid : IsValidRangeTable r f rangeArr) {w : ℕ} {a : Fin σ}
    (hfa : 0 < f a) (hw : 2 ^ r ≤ w) :
    tansPop r f rangeArr (unshuffleFromRange f rangeArr)
      (tansPush r f (shuffleFromRange r f hf rangeArr) w a) = (w, a) := by
  have hshuf : IsValidShuffle r f (shuffleFromRange r f hf rangeArr) :=
    isValidShuffle_shuffleFromRange hf hvalid
  have hfar : f a ≤ 2 ^ r := by
    rw [← hf]
    exact Finset.single_le_sum (fun b _ ↦ Nat.zero_le (f b)) (Finset.mem_univ a)
  have hfw : f a ≤ w := hfar.trans hw
  have hlog :
      Nat.log 2 (tansPush r f (shuffleFromRange r f hf rangeArr) w a) - r =
        bitShift w (f a) := by
    rw [log_tansPush_eq hshuf w hfa hf, Nat.add_sub_cancel_left]
  unfold tansPop
  dsimp only
  rw [hlog]
  set ℓ := bitShift w (f a)
  set x := extractTopBits w (f a)
  set x' := tansEncodeTop r f (shuffleFromRange r f hf rangeArr) a x
  have hdiv : tansPush r f (shuffleFromRange r f hf rangeArr) w a / 2 ^ ℓ = x' := by
    unfold tansPush
    change (x' * 2 ^ ℓ + w % 2 ^ ℓ) / 2 ^ ℓ = x'
    rw [mul_comm x', Nat.mul_add_div (Nat.two_pow_pos ℓ),
      Nat.div_eq_of_lt (Nat.mod_lt w (Nat.two_pow_pos ℓ)), add_zero]
  have hmod : tansPush r f (shuffleFromRange r f hf rangeArr) w a % 2 ^ ℓ = w % 2 ^ ℓ := by
    unfold tansPush
    change (x' * 2 ^ ℓ + w % 2 ^ ℓ) % 2 ^ ℓ = w % 2 ^ ℓ
    rw [Nat.mul_add_mod_self_right, Nat.mod_mod]
  rw [hdiv, hmod,
    tansDecodeTop_tansEncodeTop hf hvalid (le_extractTopBits hfa hfw)
      (extractTopBits_lt_two_mul hfa hfw)]
  dsimp only
  rw [extractTopBits_mul_two_pow_bitShift_add_mod hfa hfw]

/-- Exact streaming invertibility `pop(push(w, a)) = (w, a)` for any valid shuffle paired with
an inverse `unshuffle` and compatible symbol lookup `rangeArr` on `[0, 2^r)` (Section 3.2). -/
theorem tansPop_tansPush_of_inv {σ : ℕ} {r : ℕ} {f : Fin σ → ℕ}
    (hf : ∑ b : Fin σ, f b = 2 ^ r) {shuffle unshuffle : ℕ → ℕ}
    {rangeArr : ℕ → Fin σ} (hshuf : IsValidShuffle r f shuffle)
    (hunshuf : ∀ z < 2 ^ r, unshuffle (shuffle z) = z)
    (hrange : ∀ (z : ℕ) (hz : z < 2 ^ r), rangeArr (shuffle z) = findSymbol f z (hf.symm ▸ hz))
    {w : ℕ} {a : Fin σ} (hfa : 0 < f a) (hw : 2 ^ r ≤ w) :
    tansPop r f rangeArr unshuffle (tansPush r f shuffle w a) = (w, a) := by
  have hfar : f a ≤ 2 ^ r := by
    rw [← hf]
    exact Finset.single_le_sum (fun b _ ↦ Nat.zero_le (f b)) (Finset.mem_univ a)
  have hfw : f a ≤ w := hfar.trans hw
  have hlog : Nat.log 2 (tansPush r f shuffle w a) - r = bitShift w (f a) := by
    rw [log_tansPush_eq hshuf w hfa hf, Nat.add_sub_cancel_left]
  unfold tansPop
  dsimp only
  rw [hlog]
  set ℓ := bitShift w (f a)
  set x := extractTopBits w (f a)
  set x' := tansEncodeTop r f shuffle a x
  have hdiv : tansPush r f shuffle w a / 2 ^ ℓ = x' := by
    unfold tansPush
    change (x' * 2 ^ ℓ + w % 2 ^ ℓ) / 2 ^ ℓ = x'
    rw [mul_comm x', Nat.mul_add_div (Nat.two_pow_pos ℓ),
      Nat.div_eq_of_lt (Nat.mod_lt w (Nat.two_pow_pos ℓ)), add_zero]
  have hmod : tansPush r f shuffle w a % 2 ^ ℓ = w % 2 ^ ℓ := by
    unfold tansPush
    change (x' * 2 ^ ℓ + w % 2 ^ ℓ) % 2 ^ ℓ = w % 2 ^ ℓ
    rw [Nat.mul_add_mod_self_right, Nat.mod_mod]
  rw [hdiv, hmod,
    tansDecodeTop_tansEncodeTop_of_inv hf hshuf hunshuf hrange (le_extractTopBits hfa hfw)
      (extractTopBits_lt_two_mul hfa hfw)]
  dsimp only
  rw [extractTopBits_mul_two_pow_bitShift_add_mod hfa hfw]

/-- Encodes a sequence `s : List (Fin σ)` from left to right using `tansPush` starting from initial
state `w₀` (Section 3.2). -/
@[expose] def tansEncodeSeq {σ : ℕ} (r : ℕ) (f : Fin σ → ℕ) (shuffle : ℕ → ℕ)
    (w₀ : ℕ) (s : List (Fin σ)) : ℕ :=
  s.foldl (tansPush r f shuffle) w₀

theorem tansEncodeSeq_def {σ : ℕ} (r : ℕ) (f : Fin σ → ℕ) (shuffle : ℕ → ℕ)
    (w₀ : ℕ) (s : List (Fin σ)) :
    tansEncodeSeq r f shuffle w₀ s = s.foldl (tansPush r f shuffle) w₀ :=
  rfl

@[simp, grind =]
theorem tansEncodeSeq_nil {σ : ℕ} (r : ℕ) (f : Fin σ → ℕ) (shuffle : ℕ → ℕ) (w₀ : ℕ) :
    tansEncodeSeq r f shuffle w₀ [] = w₀ :=
  rfl

@[simp, grind =]
theorem tansEncodeSeq_cons {σ : ℕ} (r : ℕ) (f : Fin σ → ℕ) (shuffle : ℕ → ℕ) (w₀ : ℕ)
    (a : Fin σ) (s : List (Fin σ)) :
    tansEncodeSeq r f shuffle w₀ (a :: s) =
      tansEncodeSeq r f shuffle (tansPush r f shuffle w₀ a) s :=
  rfl

@[simp, grind =]
theorem tansEncodeSeq_append {σ : ℕ} (r : ℕ) (f : Fin σ → ℕ) (shuffle : ℕ → ℕ) (w₀ : ℕ)
    (s₁ s₂ : List (Fin σ)) :
    tansEncodeSeq r f shuffle w₀ (s₁ ++ s₂) =
      tansEncodeSeq r f shuffle (tansEncodeSeq r f shuffle w₀ s₁) s₂ :=
  List.foldl_append

/-- If `2^r ≤ w₀`, then `2^r ≤ tansEncodeSeq r f shuffle w₀ s` for any sequence `s`. -/
theorem two_pow_le_tansEncodeSeq {σ : ℕ} (r : ℕ) (f : Fin σ → ℕ) (shuffle : ℕ → ℕ)
    {w₀ : ℕ} (hw₀ : 2 ^ r ≤ w₀) (s : List (Fin σ)) :
    2 ^ r ≤ tansEncodeSeq r f shuffle w₀ s :=
  le_foldl_of_le (tansPush r f shuffle) w₀ (2 ^ r) s hw₀
    (fun w a _ _ ↦ two_pow_le_tansPush r f shuffle w a)

/-- Decodes `n` symbols from an encoded tANS state `w'` by repeatedly applying `tansPop` and
accumulating the popped symbols in original left-to-right order (Section 3.2). -/
@[expose] def tansDecodeSeq {σ : ℕ} (r : ℕ) (f : Fin σ → ℕ) (rangeArr : ℕ → Fin σ)
    (unshuffle : ℕ → ℕ) : ℕ → ℕ → ℕ × List (Fin σ)
  | 0, w' => (w', [])
  | n + 1, w' =>
    let p := tansPop r f rangeArr unshuffle w'
    let q := tansDecodeSeq r f rangeArr unshuffle n p.1
    (q.1, q.2 ++ [p.2])

@[simp, grind =]
theorem tansDecodeSeq_zero {σ : ℕ} (r : ℕ) (f : Fin σ → ℕ) (rangeArr : ℕ → Fin σ)
    (unshuffle : ℕ → ℕ) (w' : ℕ) :
    tansDecodeSeq r f rangeArr unshuffle 0 w' = (w', []) :=
  rfl

@[simp, grind =]
theorem tansDecodeSeq_succ {σ : ℕ} (r : ℕ) (f : Fin σ → ℕ) (rangeArr : ℕ → Fin σ)
    (unshuffle : ℕ → ℕ) (n : ℕ) (w' : ℕ) :
    tansDecodeSeq r f rangeArr unshuffle (n + 1) w' =
      let p := tansPop r f rangeArr unshuffle w'
      let q := tansDecodeSeq r f rangeArr unshuffle n p.1
      (q.1, q.2 ++ [p.2]) :=
  rfl

/-- Round-trip correctness of streaming tabled ANS sequence encoding and decoding: for any valid
range table `rangeArr`, when `2^r ≤ w₀` and every symbol occurring in `s` has positive frequency
`0 < f a`, decoding `s.length` symbols from `tansEncodeSeq` recovers `(w₀, s)` (Section 3.2). -/
@[simp]
theorem tansDecodeSeq_tansEncodeSeq {σ : ℕ} (r : ℕ) (f : Fin σ → ℕ)
    (hf : ∑ b : Fin σ, f b = 2 ^ r) {rangeArr : ℕ → Fin σ}
    (hvalid : IsValidRangeTable r f rangeArr) {w₀ : ℕ} (hw₀ : 2 ^ r ≤ w₀)
    {s : List (Fin σ)} (hs : ∀ a ∈ s, 0 < f a) :
    tansDecodeSeq r f rangeArr (unshuffleFromRange f rangeArr) s.length
      (tansEncodeSeq r f (shuffleFromRange r f hf rangeArr) w₀ s) = (w₀, s) := by
  induction s using List.reverseRecOn with
  | nil => rfl
  | append_singleton t a ih =>
    simp only [List.length_append, List.length_singleton, tansEncodeSeq_append,
      tansEncodeSeq_cons, tansEncodeSeq_nil, tansDecodeSeq_succ]
    have hfa : 0 < f a := hs a (by simp)
    have hwt : 2 ^ r ≤ tansEncodeSeq r f (shuffleFromRange r f hf rangeArr) w₀ t :=
      two_pow_le_tansEncodeSeq r f _ hw₀ t
    rw [tansPop_tansPush hf hvalid hfa hwt,
      ih (fun b hb ↦ hs b (List.mem_append_left [a] hb))]

/-- Sequence round-trip correctness for any valid shuffle permutation `IsValidShufflePerm` (Section
3.2): given an arbitrary bijective shuffle satisfying Equation `(6)`, there exist an inverse
permutation `unshuffle` and valid range table `rangeArr` inverting `tansEncodeSeq`. -/
theorem tansPop_tansPush_of_isValidShufflePerm {σ : ℕ} {r : ℕ} {f : Fin σ → ℕ}
    (hf : ∑ b : Fin σ, f b = 2 ^ r) {shuffle : ℕ → ℕ}
    (hperm : IsValidShufflePerm r f shuffle) :
    ∃ (unshuffle : ℕ → ℕ) (rangeArr : ℕ → Fin σ),
      Set.BijOn unshuffle (Set.Iio (2 ^ r)) (Set.Iio (2 ^ r)) ∧
      (∀ z < 2 ^ r, unshuffle (shuffle z) = z) ∧
      (∀ k < 2 ^ r, shuffle (unshuffle k) = k) ∧
      IsValidRangeTable r f rangeArr ∧
      (∀ {w : ℕ} {a : Fin σ}, 0 < f a → 2 ^ r ≤ w →
        tansPop r f rangeArr unshuffle (tansPush r f shuffle w a) = (w, a)) ∧
      (∀ {w₀ : ℕ} {s : List (Fin σ)}, 2 ^ r ≤ w₀ → (∀ a ∈ s, 0 < f a) →
        tansDecodeSeq r f rangeArr unshuffle s.length (tansEncodeSeq r f shuffle w₀ s) =
          (w₀, s)) := by
  classical
  have hσ : 0 < σ := by
    by_contra h0
    have hσ0 : σ = 0 := by omega
    subst hσ0
    simp only [Finset.univ_eq_empty, Finset.sum_empty] at hf
    have hpos : 0 < 2 ^ r := Nat.two_pow_pos r
    omega
  let unshuffle : ℕ → ℕ := fun k ↦
    if hk : k < 2 ^ r then Classical.choose (hperm.1.surjOn hk) else 0
  have hunshuf_lt : ∀ k < 2 ^ r, unshuffle k < 2 ^ r := by
    intro k hk
    dsimp only [unshuffle]
    rw [dite_eq_left hk]
    exact (Classical.choose_spec (hperm.1.surjOn hk)).1
  have hshuf_unshuf : ∀ k < 2 ^ r, shuffle (unshuffle k) = k := by
    intro k hk
    dsimp only [unshuffle]
    rw [dite_eq_left hk]
    exact (Classical.choose_spec (hperm.1.surjOn hk)).2
  have hunshuf_shuf : ∀ z < 2 ^ r, unshuffle (shuffle z) = z := by
    intro z hz
    have hkz : shuffle z < 2 ^ r := hperm.1.mapsTo hz
    exact hperm.1.injOn (hunshuf_lt _ hkz) hz (hshuf_unshuf _ hkz)
  have hbij_u : Set.BijOn unshuffle (Set.Iio (2 ^ r)) (Set.Iio (2 ^ r)) := by
    refine ⟨fun k hk ↦ hunshuf_lt k hk, ?_, ?_⟩
    · intro k₁ hk₁ k₂ hk₂ hEq
      have h1 := hshuf_unshuf k₁ hk₁
      have h2 := hshuf_unshuf k₂ hk₂
      rw [hEq] at h1
      exact h1.symm.trans h2
    · intro z hz
      exact ⟨shuffle z, hperm.1.mapsTo hz, hunshuf_shuf z hz⟩
  let rangeArr : ℕ → Fin σ := fun k ↦
    if hk : unshuffle k < 2 ^ r then findSymbol f (unshuffle k) (hf.symm ▸ hk) else ⟨0, hσ⟩
  have hrange : ∀ (z : ℕ) (hz : z < 2 ^ r),
      rangeArr (shuffle z) = findSymbol f z (hf.symm ▸ hz) := by
    intro z hz
    dsimp only [rangeArr]
    rw [hunshuf_shuf z hz, dite_eq_left hz]
  have hvalid : IsValidRangeTable r f rangeArr := by
    rw [isValidRangeTable_def]
    intro a
    unfold rangeCountBefore
    have hcard :
        ((Finset.range (2 ^ r)).filter (fun k ↦ rangeArr k = a)).card =
          (Finset.Ico (cumFreq f a) (cumFreq f a + f a)).card := by
      refine Finset.card_bij (fun k _ ↦ unshuffle k) ?_ ?_ ?_
      · intro k hk
        simp only [Finset.mem_filter, Finset.mem_range] at hk
        rcases hk with ⟨hk_lt, hrk⟩
        have huk : unshuffle k < 2 ^ r := hunshuf_lt k hk_lt
        have hfind : findSymbol f (unshuffle k) (hf.symm ▸ huk) = a := by
          dsimp only [rangeArr] at hrk
          rwa [dite_eq_left huk] at hrk
        rw [Finset.mem_Ico, ← findSymbol_eq_iff (f := f) (z := unshuffle k) (hf.symm ▸ huk)]
        exact hfind
      · intro k₁ hk₁ k₂ hk₂ hEq
        simp only [Finset.mem_filter, Finset.mem_range] at hk₁ hk₂
        exact hbij_u.injOn hk₁.1 hk₂.1 hEq
      · intro z hz
        rw [Finset.mem_Ico] at hz
        have hz_lt : z < 2 ^ r :=
          lt_of_lt_of_le hz.2 (hf ▸ cumFreq_add_freq_le_sum f a)
        refine ⟨shuffle z, ?_, hunshuf_shuf z hz_lt⟩
        simp only [Finset.mem_filter, Finset.mem_range]
        refine ⟨hperm.1.mapsTo hz_lt, ?_⟩
        rw [hrange z hz_lt, findSymbol_eq_iff]
        exact hz
    simpa using hcard
  have hstep : ∀ {w : ℕ} {a : Fin σ}, 0 < f a → 2 ^ r ≤ w →
      tansPop r f rangeArr unshuffle (tansPush r f shuffle w a) = (w, a) :=
    fun hfa hw ↦ tansPop_tansPush_of_inv hf hperm.isValidShuffle hunshuf_shuf hrange hfa hw
  refine ⟨unshuffle, rangeArr, hbij_u, hunshuf_shuf, hshuf_unshuf, hvalid, hstep, ?_⟩
  intro w₀ s hw₀ hs
  induction s using List.reverseRecOn with
  | nil => rfl
  | append_singleton t a ih =>
    simp only [List.length_append, List.length_singleton, tansEncodeSeq_append,
      tansEncodeSeq_cons, tansEncodeSeq_nil, tansDecodeSeq_succ]
    have hfa : 0 < f a := hs a (by simp)
    have hwt : 2 ^ r ≤ tansEncodeSeq r f shuffle w₀ t :=
      two_pow_le_tansEncodeSeq r f shuffle hw₀ t
    rw [hstep hfa hwt, ih (fun b hb ↦ hs b (List.mem_append_left [a] hb))]

/-! ### Section 3.2, Figure 4: Concrete Shuffled Range Table -/

/-- The 16-entry shuffled range table `[b, d, a, c, c, b, a, b, c, d, b, c, c, b, c, a]` (encoded
with `(a, b, c, d) = (0, 1, 2, 3)`) from Figure 4 (`\label{fig:random-dist}`). -/
@[expose] def fig4RangeVec : Fin 16 → Fin 4 :=
  ![1, 3, 0, 2, 2, 1, 0, 1, 2, 3, 1, 2, 2, 1, 2, 0]

/-- The range array `ℕ → Fin 4` from Figure 4 (`\label{fig:random-dist}`), taking the 16 values
`fig4RangeVec` on `[0..15]` and `0` beyond `15`. -/
@[expose] def fig4Range (k : ℕ) : Fin 4 :=
  if h : k < 16 then fig4RangeVec ⟨k, h⟩ else 0

theorem fig4Range_def (k : ℕ) :
    fig4Range k = if h : k < 16 then fig4RangeVec ⟨k, h⟩ else 0 :=
  rfl

/-- The Figure 4 array `fig4Range` is a valid range table for `r = 4` and `fig2Freq = ![3, 5, 6, 2]`
(Figure 4, `\label{fig:random-dist}`). -/
theorem isValidRangeTable_fig4Range :
    IsValidRangeTable 4 fig2Freq fig4Range := by
  rw [isValidRangeTable_def]
  intro a
  fin_cases a <;> decide

/-- Figure 4 caption identity `shuffle[c_b] = 0`: the 1st occurrence of `b = 1` in `fig4Range` is
at index `0` (`\label{fig:random-dist}`). -/
theorem nthOccurrence_fig4Range_one_zero :
    nthOccurrence fig4Range 1 0 = 0 :=
  nthOccurrence_eq_of_rangeArr_eq_of_rangeCountBefore_eq (by decide) (by decide)

/-- Figure 4 caption identity `shuffle[c_b + 1] = 5`: the 2nd occurrence of `b = 1` in `fig4Range`
is at index `5` (`\label{fig:random-dist}`). -/
theorem nthOccurrence_fig4Range_one_one :
    nthOccurrence fig4Range 1 1 = 5 :=
  nthOccurrence_eq_of_rangeArr_eq_of_rangeCountBefore_eq (by decide) (by decide)

/-- Figure 4 caption identity `shuffle[c_b + 2] = 7`: the 3rd occurrence of `b = 1` in `fig4Range`
is at index `7` (`\label{fig:random-dist}`). -/
theorem nthOccurrence_fig4Range_one_two :
    nthOccurrence fig4Range 1 2 = 7 :=
  nthOccurrence_eq_of_rangeArr_eq_of_rangeCountBefore_eq (by decide) (by decide)

/-- Figure 4 arrow identity `shuffle[c_b + 3] = 10`: the 4th occurrence of `b = 1` in `fig4Range`
is at index `10` (`\label{fig:random-dist}`). -/
theorem nthOccurrence_fig4Range_one_three :
    nthOccurrence fig4Range 1 3 = 10 :=
  nthOccurrence_eq_of_rangeArr_eq_of_rangeCountBefore_eq (by decide) (by decide)

/-- Figure 4 arrow identity `shuffle[c_b + 4] = 13`: the 5th occurrence of `b = 1` in `fig4Range`
is at index `13` (`\label{fig:random-dist}`). -/
theorem nthOccurrence_fig4Range_one_four :
    nthOccurrence fig4Range 1 4 = 13 :=
  nthOccurrence_eq_of_rangeArr_eq_of_rangeCountBefore_eq (by decide) (by decide)

/-- Figure 4 caption identity `shuffle[c_b] = 0` in terms of `shuffleFromRange`. -/
theorem shuffleFromRange_fig4Range_one_zero :
    shuffleFromRange 4 fig2Freq sum_fig2Freq fig4Range (cumFreq fig2Freq 1) = 0 := by
  simpa using (shuffleFromRange_cumFreq_add sum_fig2Freq fig4Range
    (a := 1) (δ := 0) (by decide)).trans nthOccurrence_fig4Range_one_zero

/-- Figure 4 caption identity `shuffle[c_b + 1] = 5` in terms of `shuffleFromRange`. -/
theorem shuffleFromRange_fig4Range_one_one :
    shuffleFromRange 4 fig2Freq sum_fig2Freq fig4Range (cumFreq fig2Freq 1 + 1) = 5 :=
  (shuffleFromRange_cumFreq_add sum_fig2Freq fig4Range
    (a := 1) (δ := 1) (by decide)).trans nthOccurrence_fig4Range_one_one

/-- Figure 4 caption identity `shuffle[c_b + 2] = 7` in terms of `shuffleFromRange`. -/
theorem shuffleFromRange_fig4Range_one_two :
    shuffleFromRange 4 fig2Freq sum_fig2Freq fig4Range (cumFreq fig2Freq 1 + 2) = 7 :=
  (shuffleFromRange_cumFreq_add sum_fig2Freq fig4Range
    (a := 1) (δ := 2) (by decide)).trans nthOccurrence_fig4Range_one_two

/-- Figure 4 arrow identity `shuffle[c_b + 3] = 10` in terms of `shuffleFromRange`. -/
theorem shuffleFromRange_fig4Range_one_three :
    shuffleFromRange 4 fig2Freq sum_fig2Freq fig4Range (cumFreq fig2Freq 1 + 3) = 10 :=
  (shuffleFromRange_cumFreq_add sum_fig2Freq fig4Range
    (a := 1) (δ := 3) (by decide)).trans nthOccurrence_fig4Range_one_three

/-- Figure 4 arrow identity `shuffle[c_b + 4] = 13` in terms of `shuffleFromRange`. -/
theorem shuffleFromRange_fig4Range_one_four :
    shuffleFromRange 4 fig2Freq sum_fig2Freq fig4Range (cumFreq fig2Freq 1 + 4) = 13 :=
  (shuffleFromRange_cumFreq_add sum_fig2Freq fig4Range
    (a := 1) (δ := 4) (by decide)).trans nthOccurrence_fig4Range_one_four

end Papers.arxiv_2201_02514
