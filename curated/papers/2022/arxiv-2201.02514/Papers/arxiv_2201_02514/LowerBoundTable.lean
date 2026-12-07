module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Dmitry Kosolobov, "Efficiency of ANS Entropy Encoders", arXiv:2201.02514 (v4),
https://arxiv.org/abs/2201.02514. Original paper copyright (c) 2022 Dmitry Kosolobov, licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original author is implied. See README.md. -/

public import Papers.arxiv_2201_02514.DudaInit

/-!
# Section 4.2 Lower-Bound Frequency Distribution, Range Table, and Duda Equivalence

This module formalizes the Section 4.2 ("Lower Bound Example") alphabet size, frequency
distribution, Equation `(10)` (`\label{eq:example-opt}`), three-segment range table, and
equivalence with Duda's initialization methods from Dmitry Kosolobov's paper *"Efficiency of
ANS Entropy Encoders"* (`arXiv:2201.02514v4`).

For any even integer `r` with block length `n = 2^r` (and specializing to `r ≥ 2` for segment
halving), we formalize:
* the alphabet size `lowerBoundSigma r = (2^r - 1) / 3 + 1`, its divisibility and parity
  properties (`3 * (σ - 1) + 1 = 2^r`, `Even σ`, `σ + σ / 2 - 1 = 2^{r-1}`, `σ / 2 ≤ 2^{r-2}`),
  the symbol frequency distribution `lowerBoundFreq r` (`f_a = 3` for `a < σ - 1` and
  `f_{σ-1} = 1`), and the closed-form entropy evaluation `entropyFormula_lowerBoundFreq`
  (Equation `(10)`): `∑_a f_a log₂(n / f_a) = (n - 1)(r - log₂ 3) + r`;
* the three-segment range table `lowerBoundRange r` partitioning `[0..2^r)` into Segment i
  (`[0..σ)` containing `0, 1, ..., σ - 1`), Segment ii (`[σ..2σ - 1)` containing
  `0, 1, ..., σ - 2`), and Segment iii (`[2σ - 1..2^r)` containing `0, 1, ..., σ - 2`), together
  with prefix occurrence counts `rangeCountBefore_lowerBoundRange_*` and occurrence indices
  `nthOccurrence_lowerBoundRange_*`;
* direct priority-queue key minimality `pqKey_lowerBoundRange_le` for all offsets
  `0 ≤ offset ≤ 1 / 2`, yielding `IsDudaPQRange` (`isDudaPQRange_lowerBoundRange`,
  `isDudaPQRange_simple_lowerBoundRange`, `isDudaPQRange_precise_lowerBoundRange`),
  `IsSimpleDudaRange` (`isSimpleDudaRange_lowerBoundRange`), and `IsPreciseDudaRange`
  (`isPreciseDudaRange_lowerBoundRange`);
* exact deterministic equivalence on `[0..2^r)` with Algorithm 1 (`simpleDudaRange` and
  `alg1Range 0`), proving `simpleDudaRange_lowerBoundFreq_eq`, `alg1Range_zero_lowerBoundFreq_eq`,
  `shuffleFromRange_simpleDudaRange_lowerBoundFreq`, and `alg1Shuffle_zero_lowerBoundFreq_eq`.

## Main declarations

* `Papers.arxiv_2201_02514.lowerBoundSigma`,
  `Papers.arxiv_2201_02514.three_mul_lowerBoundSigma_sub_one_add_one`,
  `Papers.arxiv_2201_02514.two_pow_div_three_lt_lowerBoundSigma`,
  `Papers.arxiv_2201_02514.lowerBoundSigma_add_half_sub_one`
* `Papers.arxiv_2201_02514.lowerBoundFreq`,
  `Papers.arxiv_2201_02514.cumFreq_lowerBoundFreq`,
  `Papers.arxiv_2201_02514.sum_lowerBoundFreq`,
  `Papers.arxiv_2201_02514.entropyFormula_lowerBoundFreq`
* `Papers.arxiv_2201_02514.lowerBoundRange`,
  `Papers.arxiv_2201_02514.isValidRangeTable_lowerBoundRange`,
  `Papers.arxiv_2201_02514.pqKey_lowerBoundRange_le`,
  `Papers.arxiv_2201_02514.isDudaPQRange_lowerBoundRange`,
  `Papers.arxiv_2201_02514.isDudaPQRange_simple_lowerBoundRange`,
  `Papers.arxiv_2201_02514.isDudaPQRange_precise_lowerBoundRange`,
  `Papers.arxiv_2201_02514.isSimpleDudaRange_lowerBoundRange`,
  `Papers.arxiv_2201_02514.isPreciseDudaRange_lowerBoundRange`,
  `Papers.arxiv_2201_02514.simpleDudaRange_lowerBoundFreq_eq`,
  `Papers.arxiv_2201_02514.alg1Range_zero_lowerBoundFreq_eq`,
  `Papers.arxiv_2201_02514.shuffleFromRange_simpleDudaRange_lowerBoundFreq`,
  `Papers.arxiv_2201_02514.alg1Shuffle_zero_lowerBoundFreq_eq`

## Source correspondence

* Section 4.2, Equation `(10)` (`\label{eq:example-opt}`):
  `Papers.arxiv_2201_02514.lowerBoundSigma`,
  `Papers.arxiv_2201_02514.lowerBoundFreq`,
  `Papers.arxiv_2201_02514.entropyFormula_lowerBoundFreq`
* Section 4.2, segments i, ii, iii and equivalence of Duda's initialization methods:
  `Papers.arxiv_2201_02514.lowerBoundRange`,
  `Papers.arxiv_2201_02514.isValidRangeTable_lowerBoundRange`,
  `Papers.arxiv_2201_02514.pqKey_lowerBoundRange_le`,
  `Papers.arxiv_2201_02514.isDudaPQRange_lowerBoundRange`,
  `Papers.arxiv_2201_02514.isSimpleDudaRange_lowerBoundRange`,
  `Papers.arxiv_2201_02514.isPreciseDudaRange_lowerBoundRange`,
  `Papers.arxiv_2201_02514.simpleDudaRange_lowerBoundFreq_eq`,
  `Papers.arxiv_2201_02514.alg1Range_zero_lowerBoundFreq_eq`,
  `Papers.arxiv_2201_02514.alg1Shuffle_zero_lowerBoundFreq_eq`
-/

public section

open scoped BigOperators

namespace Papers.arxiv_2201_02514

/-! ### Section 4.2: Alphabet Size `σ = (2^r - 1) / 3 + 1`, Frequencies, and Equation (10) -/

/-- For every even integer `r`, `2^r ≡ 1 (mod 3)`. -/
theorem two_pow_mod_three_eq_one_of_even {r : ℕ} (hr : Even r) :
    2 ^ r % 3 = 1 := by
  rcases hr with ⟨m, rfl⟩
  induction m with
  | zero => rfl
  | succ m ih =>
    have hpow : 2 ^ (m + 1 + (m + 1)) = 4 * 2 ^ (m + m) := by ring
    omega

/-- The alphabet size `σ = (2^r - 1) / 3 + 1` of the lower-bound construction. -/
@[expose] def lowerBoundSigma (r : ℕ) : ℕ :=
  (2 ^ r - 1) / 3 + 1

theorem lowerBoundSigma_def (r : ℕ) :
    lowerBoundSigma r = (2 ^ r - 1) / 3 + 1 :=
  rfl

/-- The alphabet size `lowerBoundSigma r` is always strictly positive. -/
theorem lowerBoundSigma_pos (r : ℕ) :
    0 < lowerBoundSigma r := by
  unfold lowerBoundSigma
  omega

instance (r : ℕ) : NeZero (lowerBoundSigma r) :=
  ⟨(lowerBoundSigma_pos r).ne'⟩

/-- For even `r`, `3 * (lowerBoundSigma r - 1) = 2^r - 1`. -/
theorem three_mul_lowerBoundSigma_sub_one {r : ℕ} (hr : Even r) :
    3 * (lowerBoundSigma r - 1) = 2 ^ r - 1 := by
  unfold lowerBoundSigma
  have hmod := two_pow_mod_three_eq_one_of_even hr
  have hpos := Nat.two_pow_pos r
  omega

/-- For even `r`, `3 * (lowerBoundSigma r - 1) + 1 = 2^r`. -/
theorem three_mul_lowerBoundSigma_sub_one_add_one {r : ℕ} (hr : Even r) :
    3 * (lowerBoundSigma r - 1) + 1 = 2 ^ r := by
  have h := three_mul_lowerBoundSigma_sub_one hr
  have hpos := Nat.two_pow_pos r
  omega

/-- For even `r`, the alphabet size `σ = lowerBoundSigma r` satisfies `2^r / 3 < σ`. -/
theorem two_pow_div_three_lt_lowerBoundSigma {r : ℕ} (hr : Even r) :
    (2 ^ r : ℝ) / 3 < (lowerBoundSigma r : ℝ) := by
  have hnat : 2 ^ r + 2 = 3 * lowerBoundSigma r := by
    have h1 := three_mul_lowerBoundSigma_sub_one_add_one hr
    have h2 := lowerBoundSigma_pos r
    omega
  have hreal : (2 ^ r : ℝ) + 2 = 3 * (lowerBoundSigma r : ℝ) := by
    exact_mod_cast hnat
  linarith

/-- For `2 ≤ r`, `2^r = 2 * 2^{r-1}` and `2^{r-1} = 2 * 2^{r-2}`. -/
theorem two_pow_decomp_of_two_le {r : ℕ} (hr2 : 2 ≤ r) :
    2 ^ r = 2 * 2 ^ (r - 1) ∧ 2 ^ (r - 1) = 2 * 2 ^ (r - 2) ∧ 1 ≤ 2 ^ (r - 2) := by
  refine ⟨?_, ?_, Nat.two_pow_pos (r - 2)⟩
  · conv_lhs => rw [show r = (r - 1) + 1 by omega, pow_succ']
  · conv_lhs => rw [show r - 1 = (r - 2) + 1 by omega, pow_succ']

/-- For even `r ≥ 2`, `2 ≤ lowerBoundSigma r`. -/
theorem two_le_lowerBoundSigma {r : ℕ} (hr : Even r) (hr2 : 2 ≤ r) :
    2 ≤ lowerBoundSigma r := by
  have h1 := three_mul_lowerBoundSigma_sub_one_add_one hr
  have h2 := two_pow_decomp_of_two_le hr2
  omega

/-- For even `r ≥ 2`, `lowerBoundSigma r` is even (`2 * (σ / 2) = σ`). -/
theorem two_mul_lowerBoundSigma_div_two {r : ℕ} (hr : Even r) (hr2 : 2 ≤ r) :
    2 * (lowerBoundSigma r / 2) = lowerBoundSigma r := by
  have h1 := three_mul_lowerBoundSigma_sub_one_add_one hr
  have h2 := two_pow_decomp_of_two_le hr2
  omega

/-- For even `r ≥ 2`, `Even (lowerBoundSigma r)`. -/
theorem even_lowerBoundSigma {r : ℕ} (hr : Even r) (hr2 : 2 ≤ r) :
    Even (lowerBoundSigma r) := by
  refine ⟨lowerBoundSigma r / 2, ?_⟩
  have h := two_mul_lowerBoundSigma_div_two hr hr2
  omega

/-- Key segment-boundary identity `σ + σ / 2 - 1 = 2^{r-1}` (`n / 2`). -/
theorem lowerBoundSigma_add_half_sub_one {r : ℕ} (hr : Even r) (hr2 : 2 ≤ r) :
    lowerBoundSigma r + lowerBoundSigma r / 2 - 1 = 2 ^ (r - 1) := by
  have h1 := three_mul_lowerBoundSigma_sub_one_add_one hr
  have h2 := two_pow_decomp_of_two_le hr2
  omega

/-- For even `r ≥ 2`, `3 * (σ / 2 - 1) + 1 = 2^{r-1} - 1`. -/
theorem three_mul_half_sub_one_add_one {r : ℕ} (hr : Even r) (hr2 : 2 ≤ r) :
    3 * (lowerBoundSigma r / 2 - 1) + 1 = 2 ^ (r - 1) - 1 := by
  have h1 := three_mul_lowerBoundSigma_sub_one_add_one hr
  have h2 := two_pow_decomp_of_two_le hr2
  omega

/-- For even `r ≥ 2`, `σ / 2 ≤ 2^{r-2}` (`n / 4`), so every symbol `a < σ / 2` satisfies
`a < 2^{r-2}`. -/
theorem lowerBoundSigma_div_two_le_two_pow_sub_two {r : ℕ} (hr : Even r) (hr2 : 2 ≤ r) :
    lowerBoundSigma r / 2 ≤ 2 ^ (r - 2) := by
  have h1 := three_mul_lowerBoundSigma_sub_one_add_one hr
  have h2 := two_pow_decomp_of_two_le hr2
  omega

/-- The frequency distribution `lowerBoundFreq r`: each symbol `a < σ - 1` occurs `3` times and
the last symbol `σ - 1` occurs `1` time. -/
@[expose] def lowerBoundFreq (r : ℕ) (a : Fin (lowerBoundSigma r)) : ℕ :=
  if a.val < lowerBoundSigma r - 1 then 3 else 1

theorem lowerBoundFreq_def (r : ℕ) (a : Fin (lowerBoundSigma r)) :
    lowerBoundFreq r a = if a.val < lowerBoundSigma r - 1 then 3 else 1 :=
  rfl

theorem lowerBoundFreq_of_lt {r : ℕ} {a : Fin (lowerBoundSigma r)}
    (ha : a.val < lowerBoundSigma r - 1) :
    lowerBoundFreq r a = 3 := by
  unfold lowerBoundFreq
  split_ifs
  rfl

theorem lowerBoundFreq_of_eq {r : ℕ} {a : Fin (lowerBoundSigma r)}
    (ha : a.val = lowerBoundSigma r - 1) :
    lowerBoundFreq r a = 1 := by
  unfold lowerBoundFreq
  split_ifs <;> omega

/-- Every symbol has strictly positive frequency in `lowerBoundFreq r`. -/
theorem lowerBoundFreq_pos (r : ℕ) (a : Fin (lowerBoundSigma r)) :
    0 < lowerBoundFreq r a := by
  unfold lowerBoundFreq
  split_ifs <;> decide

/-- The cumulative frequency of any symbol `a : Fin (lowerBoundSigma r)` under `lowerBoundFreq r`
is `3 * a.val`. -/
@[simp, grind =]
theorem cumFreq_lowerBoundFreq (r : ℕ) (a : Fin (lowerBoundSigma r)) :
    cumFreq (lowerBoundFreq r) a = 3 * a.val := by
  rw [cumFreq_def]
  have hcongr :
      ∑ a' ∈ Finset.Iio a, lowerBoundFreq r a' = ∑ _a' ∈ Finset.Iio a, 3 := by
    refine Finset.sum_congr rfl fun a' ha' ↦ ?_
    have hlt : a'.val < a.val := Fin.lt_def.mp (Finset.mem_Iio.mp ha')
    exact lowerBoundFreq_of_lt (by omega)
  rw [hcongr, Finset.sum_const, Fin.card_Iio, smul_eq_mul, mul_comm]

/-- The last symbol `σ - 1` in `Fin (lowerBoundSigma r)`. -/
@[expose] def lowerBoundLastSymbol (r : ℕ) : Fin (lowerBoundSigma r) :=
  ⟨lowerBoundSigma r - 1, by have := lowerBoundSigma_pos r; omega⟩

@[simp, grind =]
theorem val_lowerBoundLastSymbol (r : ℕ) :
    (lowerBoundLastSymbol r).val = lowerBoundSigma r - 1 :=
  rfl

/-- For even `r`, the frequencies `lowerBoundFreq r` sum to `2^r`. -/
theorem sum_lowerBoundFreq {r : ℕ} (hr : Even r) :
    ∑ a : Fin (lowerBoundSigma r), lowerBoundFreq r a = 2 ^ r := by
  have huniv : (Finset.univ : Finset (Fin (lowerBoundSigma r))) =
      Finset.Iic (lowerBoundLastSymbol r) := by
    ext a
    simp only [Finset.mem_univ, Finset.mem_Iic, true_iff, Fin.le_def,
      val_lowerBoundLastSymbol]
    omega
  rw [huniv, ← cumFreq_add_freq_eq_sum_Iic, cumFreq_lowerBoundFreq,
    val_lowerBoundLastSymbol, lowerBoundFreq_of_eq (val_lowerBoundLastSymbol r)]
  exact three_mul_lowerBoundSigma_sub_one_add_one hr

/-- Closed-form evaluation of the entropy formula for `lowerBoundFreq r`:
`∑_a f_a log₂(2^r / f_a) = (2^r - 1)(r - log₂ 3) + r`. -/
theorem entropyFormula_lowerBoundFreq {r : ℕ} (hr : Even r) :
    entropyFormula (2 ^ r) (lowerBoundFreq r) =
      ((2 ^ r : ℝ) - 1) * ((r : ℝ) - Real.logb 2 3) + (r : ℝ) := by
  rw [entropyFormula_def]
  let last := lowerBoundLastSymbol r
  have huniv : (Finset.univ : Finset (Fin (lowerBoundSigma r))) =
      insert last (Finset.Iio last) := by
    ext a
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_Iio, true_iff,
      Fin.ext_iff, Fin.lt_def]
    have ha_lt := a.isLt
    change a.val = lowerBoundSigma r - 1 ∨ a.val < lowerBoundSigma r - 1
    omega
  rw [huniv, Finset.sum_insert (by simp)]
  have hcongr :
      ∑ a ∈ Finset.Iio last,
          (lowerBoundFreq r a : ℝ) *
            Real.logb 2 (((2 ^ r : ℕ) : ℝ) / (lowerBoundFreq r a : ℝ)) =
        ∑ _a ∈ Finset.Iio last, (3 : ℝ) * Real.logb 2 (((2 ^ r : ℕ) : ℝ) / 3) := by
    refine Finset.sum_congr rfl fun a ha ↦ ?_
    have hlt : a.val < lowerBoundSigma r - 1 := Fin.lt_def.mp (Finset.mem_Iio.mp ha)
    rw [lowerBoundFreq_of_lt hlt]
    norm_num
  rw [hcongr, Finset.sum_const, Fin.card_Iio, val_lowerBoundLastSymbol, nsmul_eq_mul,
    lowerBoundFreq_of_eq (val_lowerBoundLastSymbol r)]
  have hlog2 : Real.logb 2 2 = 1 := by
    unfold Real.logb
    exact div_self (Real.log_pos (by norm_num)).ne'
  have hlog2r : Real.logb 2 (((2 ^ r : ℕ) : ℝ)) = (r : ℝ) := by
    push_cast
    rw [Real.logb_pow, hlog2, mul_one]
  have h2r_pos : (0 : ℝ) < ((2 ^ r : ℕ) : ℝ) := by positivity
  have hlog_div :
      Real.logb 2 (((2 ^ r : ℕ) : ℝ) / 3) = (r : ℝ) - Real.logb 2 3 := by
    rw [Real.logb_div h2r_pos.ne' (by norm_num), hlog2r]
  have h3mul : ((lowerBoundSigma r - 1 : ℕ) : ℝ) * 3 = (2 ^ r : ℝ) - 1 := by
    have h1 := three_mul_lowerBoundSigma_sub_one hr
    have h2 := Nat.two_pow_pos r
    have hcast : ((3 * (lowerBoundSigma r - 1) : ℕ) : ℝ) = ((2 ^ r - 1 : ℕ) : ℝ) := by
      exact_mod_cast h1
    push_cast [Nat.cast_sub h2] at hcast
    linarith
  rw [Nat.cast_one, div_one, hlog2r, hlog_div, ← mul_assoc, h3mul]
  ring

/-! ### Section 4.2: Three-Segment Range Table (Segments i, ii, iii) and Duda Equivalence -/

/-- The three-segment range table `range[0..2^r-1]` for `lowerBoundFreq r`:
* Segment i (`[0..σ)`): symbols `0, 1, ..., σ - 1`
* Segment ii (`[σ..2σ - 1)`): symbols `0, 1, ..., σ - 2`
* Segment iii (`[2σ - 1..3σ - 2)`): symbols `0, 1, ..., σ - 2`. -/
@[expose] def lowerBoundRange (r : ℕ) (k : ℕ) : Fin (lowerBoundSigma r) :=
  let σ := lowerBoundSigma r
  if h1 : k < σ then
    ⟨k, h1⟩
  else if h2 : k < 2 * σ - 1 then
    ⟨k - σ, by omega⟩
  else if h3 : k < 3 * σ - 2 then
    ⟨k - (2 * σ - 1), by omega⟩
  else
    ⟨0, lowerBoundSigma_pos r⟩

theorem lowerBoundRange_def (r : ℕ) (k : ℕ) :
    lowerBoundRange r k =
      let σ := lowerBoundSigma r
      if h1 : k < σ then
        ⟨k, h1⟩
      else if h2 : k < 2 * σ - 1 then
        ⟨k - σ, by omega⟩
      else if h3 : k < 3 * σ - 2 then
        ⟨k - (2 * σ - 1), by omega⟩
      else
        ⟨0, lowerBoundSigma_pos r⟩ :=
  rfl

/-- Characterization of the occurrences of any symbol `a` with `a.val < σ - 1` at positions
`j < 3σ - 2` in `lowerBoundRange r`. -/
theorem lowerBoundRange_eq_iff_of_lt {r : ℕ} {a : Fin (lowerBoundSigma r)}
    (ha : a.val < lowerBoundSigma r - 1) {j : ℕ} (hj : j < 3 * lowerBoundSigma r - 2) :
    lowerBoundRange r j = a ↔
      j = a.val ∨ j = lowerBoundSigma r + a.val ∨ j = 2 * lowerBoundSigma r - 1 + a.val := by
  unfold lowerBoundRange
  dsimp only
  split_ifs with h1 h2
  · simp only [Fin.ext_iff]
    omega
  · simp only [Fin.ext_iff]
    omega
  · simp only [Fin.ext_iff]
    omega

/-- Characterization of the unique occurrence of `a` with `a.val = σ - 1` at positions
`j < 3σ - 2` in `lowerBoundRange r`. -/
theorem lowerBoundRange_eq_iff_of_eq {r : ℕ} {a : Fin (lowerBoundSigma r)}
    (ha : a.val = lowerBoundSigma r - 1) {j : ℕ} (hj : j < 3 * lowerBoundSigma r - 2) :
    lowerBoundRange r j = a ↔ j = lowerBoundSigma r - 1 := by
  unfold lowerBoundRange
  dsimp only
  split_ifs with h1 h2 <;> simp only [Fin.ext_iff] <;> omega

/-- Exact prefix occurrence count `rangeCountBefore (lowerBoundRange r) a k` for `a.val < σ - 1`
and `k ≤ 3σ - 2`. -/
theorem rangeCountBefore_lowerBoundRange_of_lt {r : ℕ} {a : Fin (lowerBoundSigma r)}
    (ha : a.val < lowerBoundSigma r - 1) {k : ℕ} (hk : k ≤ 3 * lowerBoundSigma r - 2) :
    rangeCountBefore (lowerBoundRange r) a k =
      (if a.val < k then 1 else 0) +
        (if lowerBoundSigma r + a.val < k then 1 else 0) +
        (if 2 * lowerBoundSigma r - 1 + a.val < k then 1 else 0) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hk_lt : k < 3 * lowerBoundSigma r - 2 := Nat.lt_of_succ_le hk
    rw [rangeCountBefore_succ, ih hk_lt.le]
    simp only [lowerBoundRange_eq_iff_of_lt ha hk_lt]
    split_ifs <;> omega

/-- Exact prefix occurrence count `rangeCountBefore (lowerBoundRange r) a k` for `a.val = σ - 1`
and `k ≤ 3σ - 2`. -/
theorem rangeCountBefore_lowerBoundRange_of_eq {r : ℕ} {a : Fin (lowerBoundSigma r)}
    (ha : a.val = lowerBoundSigma r - 1) {k : ℕ} (hk : k ≤ 3 * lowerBoundSigma r - 2) :
    rangeCountBefore (lowerBoundRange r) a k =
      if lowerBoundSigma r - 1 < k then 1 else 0 := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hk_lt : k < 3 * lowerBoundSigma r - 2 := Nat.lt_of_succ_le hk
    rw [rangeCountBefore_succ, ih hk_lt.le]
    simp only [lowerBoundRange_eq_iff_of_eq ha hk_lt]
    split_ifs <;> omega

/-- For even `r`, `lowerBoundRange r` is a valid range table for `lowerBoundFreq r`. -/
theorem isValidRangeTable_lowerBoundRange {r : ℕ} (hr : Even r) :
    IsValidRangeTable r (lowerBoundFreq r) (lowerBoundRange r) := by
  rw [isValidRangeTable_def]
  intro a
  have h3 : 2 ^ r = 3 * lowerBoundSigma r - 2 := by
    have h1 := three_mul_lowerBoundSigma_sub_one_add_one hr
    have h2 := lowerBoundSigma_pos r
    omega
  have hk : 2 ^ r ≤ 3 * lowerBoundSigma r - 2 := h3.le
  by_cases ha : a.val < lowerBoundSigma r - 1
  · rw [rangeCountBefore_lowerBoundRange_of_lt ha hk, lowerBoundFreq_of_lt ha]
    split_ifs <;> omega
  · have ha_eq : a.val = lowerBoundSigma r - 1 := by omega
    rw [rangeCountBefore_lowerBoundRange_of_eq ha_eq hk, lowerBoundFreq_of_eq ha_eq]
    have hpos := lowerBoundSigma_pos r
    split_ifs <;> omega

/-- The 1st occurrence (`δ = 0`) of any `a` with `a.val < σ - 1` in `lowerBoundRange r` is at
`a.val` in Segment i. -/
theorem nthOccurrence_lowerBoundRange_zero_of_lt {r : ℕ} {a : Fin (lowerBoundSigma r)}
    (ha : a.val < lowerBoundSigma r - 1) :
    nthOccurrence (lowerBoundRange r) a 0 = a.val := by
  apply nthOccurrence_eq_of_rangeArr_eq_of_rangeCountBefore_eq
  · rw [lowerBoundRange_eq_iff_of_lt ha (by omega)]
    exact Or.inl rfl
  · rw [rangeCountBefore_lowerBoundRange_of_lt ha (by omega)]
    split_ifs <;> omega

/-- The 2nd occurrence (`δ = 1`) of any `a` with `a.val < σ - 1` in `lowerBoundRange r` is at
`σ + a.val` in Segment ii. -/
theorem nthOccurrence_lowerBoundRange_one_of_lt {r : ℕ} {a : Fin (lowerBoundSigma r)}
    (ha : a.val < lowerBoundSigma r - 1) :
    nthOccurrence (lowerBoundRange r) a 1 = lowerBoundSigma r + a.val := by
  apply nthOccurrence_eq_of_rangeArr_eq_of_rangeCountBefore_eq
  · rw [lowerBoundRange_eq_iff_of_lt ha (by omega)]
    exact Or.inr (Or.inl rfl)
  · rw [rangeCountBefore_lowerBoundRange_of_lt ha (by omega)]
    split_ifs <;> omega

/-- The 3rd occurrence (`δ = 2`) of any `a` with `a.val < σ - 1` in `lowerBoundRange r` is at
`2σ - 1 + a.val` in Segment iii. -/
theorem nthOccurrence_lowerBoundRange_two_of_lt {r : ℕ} {a : Fin (lowerBoundSigma r)}
    (ha : a.val < lowerBoundSigma r - 1) :
    nthOccurrence (lowerBoundRange r) a 2 = 2 * lowerBoundSigma r - 1 + a.val := by
  apply nthOccurrence_eq_of_rangeArr_eq_of_rangeCountBefore_eq
  · rw [lowerBoundRange_eq_iff_of_lt ha (by omega)]
    exact Or.inr (Or.inr rfl)
  · rw [rangeCountBefore_lowerBoundRange_of_lt ha (by omega)]
    split_ifs <;> omega

/-- The unique occurrence (`δ = 0`) of `a` with `a.val = σ - 1` in `lowerBoundRange r` is at
`σ - 1` in Segment i. -/
theorem nthOccurrence_lowerBoundRange_zero_of_eq {r : ℕ} {a : Fin (lowerBoundSigma r)}
    (ha : a.val = lowerBoundSigma r - 1) :
    nthOccurrence (lowerBoundRange r) a 0 = lowerBoundSigma r - 1 := by
  have hpos := lowerBoundSigma_pos r
  apply nthOccurrence_eq_of_rangeArr_eq_of_rangeCountBefore_eq
  · rw [lowerBoundRange_eq_iff_of_eq ha (by omega)]
  · rw [rangeCountBefore_lowerBoundRange_of_eq ha (by omega)]
    split_ifs <;> omega

/-- Value of `(lowerBoundRange r k).val` for `k < 3σ - 2`. -/
theorem val_lowerBoundRange {r k : ℕ} (hk : k < 3 * lowerBoundSigma r - 2) :
    (lowerBoundRange r k).val =
      if k < lowerBoundSigma r then k
      else if k < 2 * lowerBoundSigma r - 1 then k - lowerBoundSigma r
      else k - (2 * lowerBoundSigma r - 1) := by
  unfold lowerBoundRange
  dsimp only
  split_ifs <;> rfl

private theorem two_pow_eq_three_mul_lowerBoundSigma_sub_two {r : ℕ} (hr : Even r) :
    2 ^ r = 3 * lowerBoundSigma r - 2 := by
  have h1 := three_mul_lowerBoundSigma_sub_one_add_one hr
  have hpos := lowerBoundSigma_pos r
  omega

private theorem lowerBoundRange_seg1_spec {r k : ℕ} (hk : k < lowerBoundSigma r - 1) :
    (lowerBoundRange r k).val = k ∧
      lowerBoundFreq r (lowerBoundRange r k) = 3 ∧
      rangeCountBefore (lowerBoundRange r) (lowerBoundRange r k) k = 0 := by
  have hk3 : k < 3 * lowerBoundSigma r - 2 := by omega
  have ha : (lowerBoundRange r k).val = k := by
    rw [val_lowerBoundRange hk3]
    split_ifs <;> omega
  have ha_lt : (lowerBoundRange r k).val < lowerBoundSigma r - 1 := by omega
  have hδ : rangeCountBefore (lowerBoundRange r) (lowerBoundRange r k) k = 0 := by
    rw [rangeCountBefore_lowerBoundRange_of_lt ha_lt hk3.le]
    split_ifs <;> omega
  exact ⟨ha, lowerBoundFreq_of_lt ha_lt, hδ⟩

private theorem lowerBoundRange_last_spec (r : ℕ) :
    (lowerBoundRange r (lowerBoundSigma r - 1)).val = lowerBoundSigma r - 1 ∧
      lowerBoundFreq r (lowerBoundRange r (lowerBoundSigma r - 1)) = 1 ∧
      rangeCountBefore (lowerBoundRange r) (lowerBoundRange r (lowerBoundSigma r - 1))
        (lowerBoundSigma r - 1) = 0 := by
  have hpos := lowerBoundSigma_pos r
  have hk3 : lowerBoundSigma r - 1 < 3 * lowerBoundSigma r - 2 := by omega
  have ha : (lowerBoundRange r (lowerBoundSigma r - 1)).val = lowerBoundSigma r - 1 := by
    rw [val_lowerBoundRange hk3]
    split_ifs <;> omega
  have hδ : rangeCountBefore (lowerBoundRange r) (lowerBoundRange r (lowerBoundSigma r - 1))
      (lowerBoundSigma r - 1) = 0 := by
    rw [rangeCountBefore_lowerBoundRange_of_eq ha hk3.le]
    split_ifs <;> omega
  exact ⟨ha, lowerBoundFreq_of_eq ha, hδ⟩

private theorem lowerBoundRange_seg2_spec {r k : ℕ}
    (hk1 : lowerBoundSigma r ≤ k) (hk2 : k < 2 * lowerBoundSigma r - 1) :
    (lowerBoundRange r k).val = k - lowerBoundSigma r ∧
      lowerBoundFreq r (lowerBoundRange r k) = 3 ∧
      rangeCountBefore (lowerBoundRange r) (lowerBoundRange r k) k = 1 := by
  have hk3 : k < 3 * lowerBoundSigma r - 2 := by omega
  have ha : (lowerBoundRange r k).val = k - lowerBoundSigma r := by
    rw [val_lowerBoundRange hk3]
    split_ifs <;> omega
  have ha_lt : (lowerBoundRange r k).val < lowerBoundSigma r - 1 := by omega
  have hδ : rangeCountBefore (lowerBoundRange r) (lowerBoundRange r k) k = 1 := by
    rw [rangeCountBefore_lowerBoundRange_of_lt ha_lt hk3.le]
    split_ifs <;> omega
  exact ⟨ha, lowerBoundFreq_of_lt ha_lt, hδ⟩

private theorem lowerBoundRange_seg3_spec {r k : ℕ}
    (hk1 : 2 * lowerBoundSigma r - 1 ≤ k) (hk2 : k < 3 * lowerBoundSigma r - 2) :
    (lowerBoundRange r k).val = k - (2 * lowerBoundSigma r - 1) ∧
      lowerBoundFreq r (lowerBoundRange r k) = 3 ∧
      rangeCountBefore (lowerBoundRange r) (lowerBoundRange r k) k = 2 := by
  have ha : (lowerBoundRange r k).val = k - (2 * lowerBoundSigma r - 1) := by
    rw [val_lowerBoundRange hk2]
    split_ifs <;> omega
  have ha_lt : (lowerBoundRange r k).val < lowerBoundSigma r - 1 := by omega
  have hδ : rangeCountBefore (lowerBoundRange r) (lowerBoundRange r k) k = 2 := by
    rw [rangeCountBefore_lowerBoundRange_of_lt ha_lt hk2.le]
    split_ifs <;> omega
  exact ⟨ha, lowerBoundFreq_of_lt ha_lt, hδ⟩

/-- Unified priority-queue inequality for `lowerBoundRange r`: for any offset `0 ≤ c ≤ 1 / 2`,
every step `k < 2^r` and symbol `b` satisfies
`(k_b - 1 + c) / f_b ≤ (δ + c) / f_a`. -/
theorem lowerBoundRange_priority_inequality {r : ℕ} (hr : Even r) {c : ℝ}
    (hc0 : 0 ≤ c) (hc1 : c ≤ 1 / 2) {k : ℕ} (hk : k < 2 ^ r)
    (b : Fin (lowerBoundSigma r)) :
    ((rangeCountBefore (lowerBoundRange r) b k : ℝ) - 1 + c) / (lowerBoundFreq r b : ℝ) ≤
      ((rangeCountBefore (lowerBoundRange r) (lowerBoundRange r k) k : ℝ) + c) /
        (lowerBoundFreq r (lowerBoundRange r k) : ℝ) := by
  have hk3 : k < 3 * lowerBoundSigma r - 2 :=
    two_pow_eq_three_mul_lowerBoundSigma_sub_two hr ▸ hk
  rcases lt_or_ge k (lowerBoundSigma r - 1) with hk_seg1 | hk_ge1
  · rcases lowerBoundRange_seg1_spec hk_seg1 with ⟨_, hfa, hδ⟩
    rw [hfa, hδ]
    by_cases hb : b.val < lowerBoundSigma r - 1
    · have hfb := lowerBoundFreq_of_lt hb
      have hkb : rangeCountBefore (lowerBoundRange r) b k ≤ 1 := by
        rw [rangeCountBefore_lowerBoundRange_of_lt hb hk3.le]
        split_ifs <;> omega
      have hkb_r : (rangeCountBefore (lowerBoundRange r) b k : ℝ) ≤ 1 := by exact_mod_cast hkb
      rw [hfb]
      push_cast
      linarith
    · have hb_eq : b.val = lowerBoundSigma r - 1 := by omega
      have hfb := lowerBoundFreq_of_eq hb_eq
      have hkb : rangeCountBefore (lowerBoundRange r) b k = 0 := by
        rw [rangeCountBefore_lowerBoundRange_of_eq hb_eq hk3.le]
        split_ifs <;> omega
      rw [hfb, hkb]
      push_cast
      linarith
  · rcases eq_or_lt_of_le hk_ge1 with rfl | hk_gt1
    · rcases lowerBoundRange_last_spec r with ⟨_, hfa, hδ⟩
      rw [hfa, hδ]
      by_cases hb : b.val < lowerBoundSigma r - 1
      · have hfb := lowerBoundFreq_of_lt hb
        have hkb : rangeCountBefore (lowerBoundRange r) b (lowerBoundSigma r - 1) ≤ 1 := by
          rw [rangeCountBefore_lowerBoundRange_of_lt hb hk3.le]
          split_ifs <;> omega
        have hkb_r :
            (rangeCountBefore (lowerBoundRange r) b (lowerBoundSigma r - 1) : ℝ) ≤ 1 := by
          exact_mod_cast hkb
        rw [hfb]
        push_cast
        linarith
      · have hb_eq : b.val = lowerBoundSigma r - 1 := by omega
        have hfb := lowerBoundFreq_of_eq hb_eq
        have hkb : rangeCountBefore (lowerBoundRange r) b (lowerBoundSigma r - 1) = 0 := by
          rw [rangeCountBefore_lowerBoundRange_of_eq hb_eq hk3.le]
          split_ifs <;> omega
        rw [hfb, hkb]
        push_cast
        linarith
    · rcases lt_or_ge k (2 * lowerBoundSigma r - 1) with hk_seg2 | hk_seg3
      · rcases lowerBoundRange_seg2_spec (by omega) hk_seg2 with ⟨_, hfa, hδ⟩
        rw [hfa, hδ]
        by_cases hb : b.val < lowerBoundSigma r - 1
        · have hfb := lowerBoundFreq_of_lt hb
          have hkb : rangeCountBefore (lowerBoundRange r) b k ≤ 2 := by
            rw [rangeCountBefore_lowerBoundRange_of_lt hb hk3.le]
            split_ifs <;> omega
          have hkb_r : (rangeCountBefore (lowerBoundRange r) b k : ℝ) ≤ 2 := by
            exact_mod_cast hkb
          rw [hfb]
          push_cast
          linarith
        · have hb_eq : b.val = lowerBoundSigma r - 1 := by omega
          have hfb := lowerBoundFreq_of_eq hb_eq
          have hkb : rangeCountBefore (lowerBoundRange r) b k = 1 := by
            rw [rangeCountBefore_lowerBoundRange_of_eq hb_eq hk3.le]
            split_ifs <;> omega
          rw [hfb, hkb]
          push_cast
          linarith
      · rcases lowerBoundRange_seg3_spec hk_seg3 hk3 with ⟨_, hfa, hδ⟩
        rw [hfa, hδ]
        by_cases hb : b.val < lowerBoundSigma r - 1
        · have hfb := lowerBoundFreq_of_lt hb
          have hkb : rangeCountBefore (lowerBoundRange r) b k ≤ 3 := by
            rw [rangeCountBefore_lowerBoundRange_of_lt hb hk3.le]
            split_ifs <;> omega
          have hkb_r : (rangeCountBefore (lowerBoundRange r) b k : ℝ) ≤ 3 := by
            exact_mod_cast hkb
          rw [hfb]
          push_cast
          linarith
        · have hb_eq : b.val = lowerBoundSigma r - 1 := by omega
          have hfb := lowerBoundFreq_of_eq hb_eq
          have hkb : rangeCountBefore (lowerBoundRange r) b k = 1 := by
            rw [rangeCountBefore_lowerBoundRange_of_eq hb_eq hk3.le]
            split_ifs <;> omega
          rw [hfb, hkb]
          push_cast
          linarith

/-- Direct PQ key minimality for `lowerBoundRange r`: for any offset `0 ≤ offset ≤ 1 / 2`,
every step `k < 2^r` and symbol `b` satisfies
`pqKey offset r f_a δ ≤ pqKey offset r f_b k_b`, where `a = lowerBoundRange r k`. -/
theorem pqKey_lowerBoundRange_le {r : ℕ} (hr : Even r) {offset : ℝ}
    (hoff0 : 0 ≤ offset) (hoff1 : offset ≤ 1 / 2) {k : ℕ} (hk : k < 2 ^ r)
    (b : Fin (lowerBoundSigma r)) :
    pqKey offset r (lowerBoundFreq r (lowerBoundRange r k))
        (rangeCountBefore (lowerBoundRange r) (lowerBoundRange r k) k) ≤
      pqKey offset r (lowerBoundFreq r b) (rangeCountBefore (lowerBoundRange r) b k) := by
  have hk3 : k < 3 * lowerBoundSigma r - 2 :=
    two_pow_eq_three_mul_lowerBoundSigma_sub_two hr ▸ hk
  have hdiv :
      ((rangeCountBefore (lowerBoundRange r) (lowerBoundRange r k) k : ℝ) + offset) /
          (lowerBoundFreq r (lowerBoundRange r k) : ℝ) ≤
        ((rangeCountBefore (lowerBoundRange r) b k : ℝ) + offset) /
          (lowerBoundFreq r b : ℝ) := by
    rcases lt_or_ge k (lowerBoundSigma r - 1) with hk_seg1 | hk_ge1
    · rcases lowerBoundRange_seg1_spec hk_seg1 with ⟨_, hfa, hδ⟩
      rw [hfa, hδ]
      by_cases hb : b.val < lowerBoundSigma r - 1
      · have hfb := lowerBoundFreq_of_lt hb
        have hkb_r : (0 : ℝ) ≤ (rangeCountBefore (lowerBoundRange r) b k : ℝ) := by positivity
        rw [hfb]
        push_cast
        linarith
      · have hb_eq : b.val = lowerBoundSigma r - 1 := by omega
        have hfb := lowerBoundFreq_of_eq hb_eq
        have hkb : rangeCountBefore (lowerBoundRange r) b k = 0 := by
          rw [rangeCountBefore_lowerBoundRange_of_eq hb_eq hk3.le]
          split_ifs <;> omega
        rw [hfb, hkb]
        push_cast
        linarith
    · rcases eq_or_lt_of_le hk_ge1 with rfl | hk_gt1
      · rcases lowerBoundRange_last_spec r with ⟨_, hfa, hδ⟩
        rw [hfa, hδ]
        by_cases hb : b.val < lowerBoundSigma r - 1
        · have hfb := lowerBoundFreq_of_lt hb
          have hkb : rangeCountBefore (lowerBoundRange r) b (lowerBoundSigma r - 1) = 1 := by
            rw [rangeCountBefore_lowerBoundRange_of_lt hb hk3.le]
            split_ifs <;> omega
          rw [hfb, hkb]
          push_cast
          linarith
        · have hb_eq : b.val = lowerBoundSigma r - 1 := by omega
          have hfb := lowerBoundFreq_of_eq hb_eq
          have hkb : rangeCountBefore (lowerBoundRange r) b (lowerBoundSigma r - 1) = 0 := by
            rw [rangeCountBefore_lowerBoundRange_of_eq hb_eq hk3.le]
            split_ifs <;> omega
          rw [hfb, hkb]
      · rcases lt_or_ge k (2 * lowerBoundSigma r - 1) with hk_seg2 | hk_seg3
        · rcases lowerBoundRange_seg2_spec (by omega) hk_seg2 with ⟨_, hfa, hδ⟩
          rw [hfa, hδ]
          by_cases hb : b.val < lowerBoundSigma r - 1
          · have hfb := lowerBoundFreq_of_lt hb
            have hkb : 1 ≤ rangeCountBefore (lowerBoundRange r) b k := by
              rw [rangeCountBefore_lowerBoundRange_of_lt hb hk3.le]
              split_ifs <;> omega
            have hkb_r : (1 : ℝ) ≤ (rangeCountBefore (lowerBoundRange r) b k : ℝ) := by
              exact_mod_cast hkb
            rw [hfb]
            push_cast
            linarith
          · have hb_eq : b.val = lowerBoundSigma r - 1 := by omega
            have hfb := lowerBoundFreq_of_eq hb_eq
            have hkb : rangeCountBefore (lowerBoundRange r) b k = 1 := by
              rw [rangeCountBefore_lowerBoundRange_of_eq hb_eq hk3.le]
              split_ifs <;> omega
            rw [hfb, hkb]
            push_cast
            linarith
        · rcases lowerBoundRange_seg3_spec hk_seg3 hk3 with ⟨_, hfa, hδ⟩
          rw [hfa, hδ]
          by_cases hb : b.val < lowerBoundSigma r - 1
          · have hfb := lowerBoundFreq_of_lt hb
            have hkb : 2 ≤ rangeCountBefore (lowerBoundRange r) b k := by
              rw [rangeCountBefore_lowerBoundRange_of_lt hb hk3.le]
              split_ifs <;> omega
            have hkb_r : (2 : ℝ) ≤ (rangeCountBefore (lowerBoundRange r) b k : ℝ) := by
              exact_mod_cast hkb
            rw [hfb]
            push_cast
            linarith
          · have hb_eq : b.val = lowerBoundSigma r - 1 := by omega
            have hfb := lowerBoundFreq_of_eq hb_eq
            have hkb : rangeCountBefore (lowerBoundRange r) b k = 1 := by
              rw [rangeCountBefore_lowerBoundRange_of_eq hb_eq hk3.le]
              split_ifs <;> omega
            rw [hfb, hkb]
            push_cast
            linarith
  have hmul := mul_le_mul_of_nonneg_right hdiv (by positivity : (0 : ℝ) ≤ (2 ^ r : ℝ))
  rw [pqKey_def, pqKey_def]
  calc
    ((rangeCountBefore (lowerBoundRange r) (lowerBoundRange r k) k : ℝ) + offset) *
          ((2 ^ r : ℝ) / (lowerBoundFreq r (lowerBoundRange r k) : ℝ)) =
        (((rangeCountBefore (lowerBoundRange r) (lowerBoundRange r k) k : ℝ) + offset) /
          (lowerBoundFreq r (lowerBoundRange r k) : ℝ)) * (2 ^ r : ℝ) := by ring
    _ ≤ (((rangeCountBefore (lowerBoundRange r) b k : ℝ) + offset) /
          (lowerBoundFreq r b : ℝ)) * (2 ^ r : ℝ) := hmul
    _ = ((rangeCountBefore (lowerBoundRange r) b k : ℝ) + offset) *
          ((2 ^ r : ℝ) / (lowerBoundFreq r b : ℝ)) := by ring

/-- For even `r` and any offset `0 ≤ offset ≤ 1 / 2`, `lowerBoundRange r` is a valid
arbitrary-tie-breaking priority-queue execution (`IsDudaPQRange`). -/
theorem isDudaPQRange_lowerBoundRange {r : ℕ} (hr : Even r) {offset : ℝ}
    (hoff0 : 0 ≤ offset) (hoff1 : offset ≤ 1 / 2) :
    IsDudaPQRange offset r (lowerBoundFreq r) (lowerBoundRange r) := by
  rw [isDudaPQRange_def]
  refine ⟨hoff0, by linarith, sum_lowerBoundFreq hr, ?_, ?_⟩
  · intro k _
    exact lowerBoundFreq_pos r _
  · intro k hk b _
    exact pqKey_lowerBoundRange_le hr hoff0 hoff1 hk b

/-- For even `r`, `lowerBoundRange r` satisfies `IsDudaPQRange 0`. -/
theorem isDudaPQRange_simple_lowerBoundRange {r : ℕ} (hr : Even r) :
    IsDudaPQRange 0 r (lowerBoundFreq r) (lowerBoundRange r) :=
  isDudaPQRange_lowerBoundRange hr (by norm_num) (by norm_num)

/-- For even `r`, `lowerBoundRange r` satisfies `IsDudaPQRange (1 / 2)`. -/
theorem isDudaPQRange_precise_lowerBoundRange {r : ℕ} (hr : Even r) :
    IsDudaPQRange (1 / 2) r (lowerBoundFreq r) (lowerBoundRange r) :=
  isDudaPQRange_lowerBoundRange hr (by norm_num) (by norm_num)

/-- For even `r`, `lowerBoundRange r` satisfies simplified Duda's initialization condition
(`IsSimpleDudaRange`, Algorithm 1). -/
theorem isSimpleDudaRange_lowerBoundRange {r : ℕ} (hr : Even r) :
    IsSimpleDudaRange r (lowerBoundFreq r) (lowerBoundRange r) :=
  (isDudaPQRange_simple_lowerBoundRange hr).isSimpleDudaRange

/-- For even `r`, `lowerBoundRange r` also satisfies Duda's original precise initialization
condition (`IsPreciseDudaRange`). -/
theorem isPreciseDudaRange_lowerBoundRange {r : ℕ} (hr : Even r) :
    IsPreciseDudaRange r (lowerBoundFreq r) (lowerBoundRange r) :=
  (isDudaPQRange_precise_lowerBoundRange hr).isPreciseDudaRange

/-! ### Section 4.2: Deterministic Equivalence with Algorithm 1 -/

private theorem rangeCountBefore_congr {σ : ℕ} {r1 r2 : ℕ → Fin σ} {k : ℕ}
    (h : ∀ j < k, r1 j = r2 j) (b : Fin σ) :
    rangeCountBefore r1 b k = rangeCountBefore r2 b k := by
  rw [rangeCountBefore_def, rangeCountBefore_def]
  congr 1
  exact Finset.filter_congr fun j hj ↦ by rw [h j (Finset.mem_range.mp hj)]

private theorem pickMinKey_cons {α : Type*} (key : α → ℚ) (best x : α) (xs : List α) :
    pickMinKey key best (x :: xs) =
      if key x < key best then pickMinKey key x xs else pickMinKey key best xs :=
  rfl

private theorem dudaNextSymbol_eq_match {σ : ℕ} [NeZero σ] (offset : ℚ) (f : Fin σ → ℕ)
    (cnt : Fin σ → ℕ) :
    dudaNextSymbol offset f cnt =
      match (List.finRange σ).filter (fun a ↦ 0 < f a) with
      | [] => 0
      | a₀ :: as => pickMinKey (dudaKey offset f cnt) a₀ as :=
  rfl

private theorem pickMinKey_eq_self_of_le {α : Type*} (key : α → ℚ) (best : α) (l : List α)
    (hle : ∀ y ∈ l, key best ≤ key y) :
    pickMinKey key best l = best := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    rw [pickMinKey_cons]
    split_ifs with h
    · exact absurd h (not_lt_of_ge (hle x List.mem_cons_self))
    · exact ih (fun y hy ↦ hle y (List.mem_cons_of_mem x hy))

private theorem pickMinKey_eq_of_pairwise {σ : ℕ} (key : Fin σ → ℚ) (a best : Fin σ)
    (l : List (Fin σ)) (hpair : (best :: l).Pairwise (· < ·))
    (hbest : best = a ∨ (best < a ∧ key a < key best))
    (hmem : best = a ∨ a ∈ l)
    (hle : ∀ x ∈ l, key a ≤ key x)
    (hlt : ∀ x ∈ l, x < a → key a < key x) :
    pickMinKey key best l = a := by
  induction l generalizing best with
  | nil =>
    rcases hmem with rfl | h_in
    · rfl
    · cases h_in
  | cons x xs ih =>
    rcases hbest with rfl | ⟨hba, hkba⟩
    · exact pickMinKey_eq_self_of_le key best (x :: xs) hle
    · have hmem_xxs : a ∈ x :: xs := by
        rcases hmem with h_eq | h_in
        · exact absurd h_eq hba.ne
        · exact h_in
      rw [List.pairwise_cons] at hpair
      rcases hpair with ⟨hbest_lt, hpair_xxs⟩
      have hpair_xxs' := hpair_xxs
      rw [List.pairwise_cons] at hpair_xxs'
      rcases hpair_xxs' with ⟨hx_lt, hpair_xs⟩
      rcases List.mem_cons.mp hmem_xxs with rfl | ha_xs
      · rw [pickMinKey_cons, ite_eq_left_iff.mpr (fun h ↦ absurd hkba h)]
        exact pickMinKey_eq_self_of_le key a xs
          (fun y hy ↦ hle y (List.mem_cons_of_mem a hy))
      · have hxa : x < a := hx_lt a ha_xs
        have hkxa : key a < key x := hlt x List.mem_cons_self hxa
        rw [pickMinKey_cons]
        split_ifs with hlt_x
        · exact ih x hpair_xxs (Or.inr ⟨hxa, hkxa⟩) (Or.inr ha_xs)
            (fun y hy ↦ hle y (List.mem_cons_of_mem x hy))
            (fun y hy ↦ hlt y (List.mem_cons_of_mem x hy))
        · have hpair_bxs : (best :: xs).Pairwise (· < ·) :=
            List.pairwise_cons.mpr ⟨fun y hy ↦ hbest_lt y (List.mem_cons_of_mem x hy), hpair_xs⟩
          exact ih best hpair_bxs (Or.inr ⟨hba, hkba⟩) (Or.inr ha_xs)
            (fun y hy ↦ hle y (List.mem_cons_of_mem x hy))
            (fun y hy ↦ hlt y (List.mem_cons_of_mem x hy))

private theorem dudaNextSymbol_eq_of_lt_of_le {σ : ℕ} [NeZero σ] (offset : ℚ)
    (f : Fin σ → ℕ) (cnt : Fin σ → ℕ) (hf_pos : ∀ b : Fin σ, 0 < f b) (a : Fin σ)
    (hle : ∀ b : Fin σ, dudaKey offset f cnt a ≤ dudaKey offset f cnt b)
    (hlt : ∀ b : Fin σ, b < a → dudaKey offset f cnt a < dudaKey offset f cnt b) :
    dudaNextSymbol offset f cnt = a := by
  have hfilt : (List.finRange σ).filter (fun b ↦ 0 < f b) = List.finRange σ :=
    List.filter_eq_self.mpr (fun b _ ↦ decide_eq_true (hf_pos b))
  have hpair : (List.finRange σ).Pairwise (· < ·) :=
    (List.sortedLT_finRange σ).pairwise
  have ha_mem : a ∈ List.finRange σ := List.mem_finRange a
  rw [dudaNextSymbol_eq_match, hfilt]
  generalize hl : List.finRange σ = l at hpair ha_mem ⊢
  cases l with
  | nil => cases ha_mem
  | cons a₀ as =>
    have hbest : a₀ = a ∨ (a₀ < a ∧ dudaKey offset f cnt a < dudaKey offset f cnt a₀) := by
      rcases List.mem_cons.mp ha_mem with rfl | ha_as
      · exact Or.inl rfl
      · have ha₀_lt : a₀ < a := (List.pairwise_cons.mp hpair).1 a ha_as
        exact Or.inr ⟨ha₀_lt, hlt a₀ ha₀_lt⟩
    exact pickMinKey_eq_of_pairwise (dudaKey offset f cnt) a a₀ as hpair hbest
      ((List.mem_cons.mp ha_mem).imp Eq.symm id) (fun x _ ↦ hle x) (fun x _ hx ↦ hlt x hx)

private theorem dudaKey_zero_lowerBoundRange_le {r : ℕ} (hr : Even r) {k : ℕ}
    (hk : k < 2 ^ r) (b : Fin (lowerBoundSigma r)) :
    dudaKey 0 (lowerBoundFreq r)
        (fun c ↦ rangeCountBefore (lowerBoundRange r) c k) (lowerBoundRange r k) ≤
      dudaKey 0 (lowerBoundFreq r)
        (fun c ↦ rangeCountBefore (lowerBoundRange r) c k) b := by
  have hpq := pqKey_lowerBoundRange_le hr (offset := (0 : ℝ)) (by norm_num) (by norm_num) hk b
  rw [pqKey_def, pqKey_def] at hpq
  have hpow : (0 : ℝ) < (2 ^ r : ℝ) := by positivity
  have hdiv :
      (rangeCountBefore (lowerBoundRange r) (lowerBoundRange r k) k : ℝ) /
          (lowerBoundFreq r (lowerBoundRange r k) : ℝ) ≤
        (rangeCountBefore (lowerBoundRange r) b k : ℝ) / (lowerBoundFreq r b : ℝ) := by
    have hmul :
        ((rangeCountBefore (lowerBoundRange r) (lowerBoundRange r k) k : ℝ) /
            (lowerBoundFreq r (lowerBoundRange r k) : ℝ)) * (2 ^ r : ℝ) ≤
          ((rangeCountBefore (lowerBoundRange r) b k : ℝ) / (lowerBoundFreq r b : ℝ)) *
            (2 ^ r : ℝ) := by
      calc
        ((rangeCountBefore (lowerBoundRange r) (lowerBoundRange r k) k : ℝ) /
              (lowerBoundFreq r (lowerBoundRange r k) : ℝ)) * (2 ^ r : ℝ) =
            ((rangeCountBefore (lowerBoundRange r) (lowerBoundRange r k) k : ℝ) + 0) *
              ((2 ^ r : ℝ) / (lowerBoundFreq r (lowerBoundRange r k) : ℝ)) := by ring
        _ ≤ ((rangeCountBefore (lowerBoundRange r) b k : ℝ) + 0) *
              ((2 ^ r : ℝ) / (lowerBoundFreq r b : ℝ)) := hpq
        _ = ((rangeCountBefore (lowerBoundRange r) b k : ℝ) / (lowerBoundFreq r b : ℝ)) *
              (2 ^ r : ℝ) := by ring
    exact le_of_mul_le_mul_right hmul hpow
  rw [dudaKey_def, dudaKey_def, add_zero, add_zero]
  have hcast :
      (((rangeCountBefore (lowerBoundRange r) (lowerBoundRange r k) k : ℚ) /
          (lowerBoundFreq r (lowerBoundRange r k) : ℚ) : ℚ) : ℝ) ≤
        (((rangeCountBefore (lowerBoundRange r) b k : ℚ) /
          (lowerBoundFreq r b : ℚ) : ℚ) : ℝ) := by
    push_cast
    exact hdiv
  exact_mod_cast hcast

private theorem dudaKey_zero_lowerBoundRange_lt_of_lt {r : ℕ} (hr : Even r) {k : ℕ}
    (hk : k < 2 ^ r) {b : Fin (lowerBoundSigma r)} (hb : b < lowerBoundRange r k) :
    dudaKey 0 (lowerBoundFreq r)
        (fun c ↦ rangeCountBefore (lowerBoundRange r) c k) (lowerBoundRange r k) <
      dudaKey 0 (lowerBoundFreq r)
        (fun c ↦ rangeCountBefore (lowerBoundRange r) c k) b := by
  have hk3 : k < 3 * lowerBoundSigma r - 2 :=
    two_pow_eq_three_mul_lowerBoundSigma_sub_two hr ▸ hk
  have hb_lt_a : b.val < (lowerBoundRange r k).val := Fin.lt_def.mp hb
  have hb_lt : b.val < lowerBoundSigma r - 1 := by
    have ha_lt := (lowerBoundRange r k).isLt
    omega
  have hfb := lowerBoundFreq_of_lt hb_lt
  rw [dudaKey_def, dudaKey_def, add_zero, add_zero, hfb]
  rcases lt_or_ge k (lowerBoundSigma r - 1) with hk_seg1 | hk_ge1
  · rcases lowerBoundRange_seg1_spec hk_seg1 with ⟨ha, hfa, hδ⟩
    have hkb : 1 ≤ rangeCountBefore (lowerBoundRange r) b k := by
      rw [rangeCountBefore_lowerBoundRange_of_lt hb_lt hk3.le]
      split_ifs <;> omega
    have hkb_q : (1 : ℚ) ≤ (rangeCountBefore (lowerBoundRange r) b k : ℚ) := by
      exact_mod_cast hkb
    rw [hfa, hδ]
    push_cast
    linarith
  · rcases eq_or_lt_of_le hk_ge1 with rfl | hk_gt1
    · rcases lowerBoundRange_last_spec r with ⟨ha, hfa, hδ⟩
      have hkb : rangeCountBefore (lowerBoundRange r) b (lowerBoundSigma r - 1) = 1 := by
        rw [rangeCountBefore_lowerBoundRange_of_lt hb_lt hk3.le]
        split_ifs <;> omega
      rw [hfa, hδ, hkb]
      norm_num
    · rcases lt_or_ge k (2 * lowerBoundSigma r - 1) with hk_seg2 | hk_seg3
      · rcases lowerBoundRange_seg2_spec (by omega) hk_seg2 with ⟨ha, hfa, hδ⟩
        have hkb : 2 ≤ rangeCountBefore (lowerBoundRange r) b k := by
          rw [rangeCountBefore_lowerBoundRange_of_lt hb_lt hk3.le]
          split_ifs <;> omega
        have hkb_q : (2 : ℚ) ≤ (rangeCountBefore (lowerBoundRange r) b k : ℚ) := by
          exact_mod_cast hkb
        rw [hfa, hδ]
        push_cast
        linarith
      · rcases lowerBoundRange_seg3_spec hk_seg3 hk3 with ⟨ha, hfa, hδ⟩
        have hkb : 3 ≤ rangeCountBefore (lowerBoundRange r) b k := by
          rw [rangeCountBefore_lowerBoundRange_of_lt hb_lt hk3.le]
          split_ifs <;> omega
        have hkb_q : (3 : ℚ) ≤ (rangeCountBefore (lowerBoundRange r) b k : ℚ) := by
          exact_mod_cast hkb
        rw [hfa, hδ]
        push_cast
        linarith

/-- For every even `r`, the greedy simplified Duda construction `simpleDudaRange` applied to
`lowerBoundFreq r` equals `lowerBoundRange r` identically on `[0..2^r)`. -/
theorem simpleDudaRange_lowerBoundFreq_eq {r : ℕ} (hr : Even r) {k : ℕ} (hk : k < 2 ^ r) :
    simpleDudaRange (lowerBoundFreq r) k = lowerBoundRange r k := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    rw [simpleDudaRange_def, dudaGreedyRange_eq_dudaNextSymbol]
    have hcnt :
        (fun b ↦ rangeCountBefore (dudaGreedyRange 0 (lowerBoundFreq r)) b k) =
          (fun b ↦ rangeCountBefore (lowerBoundRange r) b k) := by
      ext b
      refine rangeCountBefore_congr (fun j hj ↦ ?_) b
      exact ih j hj (hj.trans hk)
    rw [hcnt]
    exact dudaNextSymbol_eq_of_lt_of_le 0 (lowerBoundFreq r) _ (lowerBoundFreq_pos r)
      (lowerBoundRange r k) (dudaKey_zero_lowerBoundRange_le hr hk)
      (fun _ hb ↦ dudaKey_zero_lowerBoundRange_lt_of_lt hr hk hb)

/-- For every even `r`, Algorithm 1 (`alg1Range 0`) applied to `lowerBoundFreq r` equals
`lowerBoundRange r` identically on `[0..2^r)`. -/
theorem alg1Range_zero_lowerBoundFreq_eq {r : ℕ} (hr : Even r) {k : ℕ} (hk : k < 2 ^ r) :
    alg1Range 0 r (lowerBoundFreq r) k = lowerBoundRange r k := by
  rw [alg1Range_zero_eq_simpleDudaRange (sum_lowerBoundFreq hr) hk]
  exact simpleDudaRange_lowerBoundFreq_eq hr hk

private theorem shuffleFromRange_congr {σ : ℕ} {r : ℕ} {f : Fin σ → ℕ}
    (hf : ∑ b : Fin σ, f b = 2 ^ r) {r1 r2 : ℕ → Fin σ}
    (hvalid : IsValidRangeTable r f r2) (heq : ∀ k < 2 ^ r, r1 k = r2 k) :
    shuffleFromRange r f hf r1 = shuffleFromRange r f hf r2 := by
  ext z
  rw [shuffleFromRange_def, shuffleFromRange_def]
  split_ifs with hz
  · dsimp only
    set a := findSymbol f z (hf.symm ▸ hz)
    have hle : cumFreq f a ≤ z := cumFreq_findSymbol_le f z (hf.symm ▸ hz)
    have hlt : z < cumFreq f a + f a := lt_cumFreq_add_freq_findSymbol f z (hf.symm ▸ hz)
    have hδ : z - cumFreq f a < f a := by omega
    set k := nthOccurrence r2 a (z - cumFreq f a)
    have hk_lt : k < 2 ^ r := hvalid.nthOccurrence_lt_two_pow hδ
    have hk_arr : r1 k = a := (heq k hk_lt).trans (hvalid.rangeArr_nthOccurrence hδ)
    have hk_cnt : rangeCountBefore r1 a k = z - cumFreq f a := by
      rw [rangeCountBefore_congr (fun j hj ↦ heq j (hj.trans hk_lt)) a]
      exact hvalid.rangeCountBefore_nthOccurrence hδ
    exact nthOccurrence_eq_of_rangeArr_eq_of_rangeCountBefore_eq hk_arr hk_cnt
  · rfl

/-- The canonical shuffle constructed from `simpleDudaRange (lowerBoundFreq r)` equals the
canonical shuffle constructed from `lowerBoundRange r`. -/
theorem shuffleFromRange_simpleDudaRange_lowerBoundFreq {r : ℕ} (hr : Even r) :
    shuffleFromRange r (lowerBoundFreq r) (sum_lowerBoundFreq hr)
        (simpleDudaRange (lowerBoundFreq r)) =
      shuffleFromRange r (lowerBoundFreq r) (sum_lowerBoundFreq hr) (lowerBoundRange r) :=
  shuffleFromRange_congr (sum_lowerBoundFreq hr) (isValidRangeTable_lowerBoundRange hr)
    (fun _ hk ↦ simpleDudaRange_lowerBoundFreq_eq hr hk)

/-- The canonical shuffle constructed from `alg1Range 0 r (lowerBoundFreq r)` equals the
canonical shuffle constructed from `lowerBoundRange r`. -/
theorem shuffleFromRange_alg1Range_zero_lowerBoundFreq {r : ℕ} (hr : Even r) :
    shuffleFromRange r (lowerBoundFreq r) (sum_lowerBoundFreq hr)
        (alg1Range 0 r (lowerBoundFreq r)) =
      shuffleFromRange r (lowerBoundFreq r) (sum_lowerBoundFreq hr) (lowerBoundRange r) :=
  shuffleFromRange_congr (sum_lowerBoundFreq hr) (isValidRangeTable_lowerBoundRange hr)
    (fun _ hk ↦ alg1Range_zero_lowerBoundFreq_eq hr hk)

/-- On `[0..2^r)`, the `shuffle` array produced directly by Algorithm 1 (`alg1Shuffle 0`) on
`lowerBoundFreq r` coincides with `shuffleFromRange` applied to `lowerBoundRange r`. -/
theorem alg1Shuffle_zero_lowerBoundFreq_eq {r : ℕ} (hr : Even r) {z : ℕ} (hz : z < 2 ^ r) :
    alg1Shuffle 0 r (lowerBoundFreq r) z =
      shuffleFromRange r (lowerBoundFreq r) (sum_lowerBoundFreq hr) (lowerBoundRange r) z := by
  rw [alg1Shuffle_zero_eq_shuffleFromRange (sum_lowerBoundFreq hr) hz,
    shuffleFromRange_simpleDudaRange_lowerBoundFreq hr]

end Papers.arxiv_2201_02514
