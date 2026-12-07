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
# Range ANS with Fixed Accuracy

This module formalizes Section 5 ("Range ANS with Fixed Accuracy", `\label{sec:enhanced-rans}`) of
Dmitry Kosolobov's paper *"Efficiency of ANS Entropy Encoders"* (`arXiv:2201.02514v4`),
including the accuracy-parameterized top-bit extraction, the encoding and decoding transformations
(Equations `(11)` and `(12)`), the degeneration to basic range ANS at `k = 0`, and the redundancy
upper bound (Theorem 4, `\label{thm:upper-bound-rans}`).

Given an alphabet `Fin σ`, symbol frequencies `f : Fin σ → ℕ` summing to `n = 2^r`, and an
accuracy parameter `k : ℕ`, we define:
* the candidate top-bit values `fixedRansTopBits1` and `fixedRansTopBits2` occupying the highest
  `⌊log₂ f_a⌋ + k + 1` and `⌊log₂ f_a⌋ + k + 2` bits of the state `w`, the selected top bits
  `fixedRansExtractTopBits` satisfying `f_a 2^k ≤ x < f_a 2^{k+1}` (so the division quotient
  `⌊x / f_a⌋` always lies in `[2^k, 2^{k+1})`), and the preserved low-bit count
  `fixedRansBitShift`;
* the top-bit encoding transformation `fixedRansEncodeTop` (Equation `(11)`), the inverse top-bit
  decoding transformation `fixedRansDecodeTop` (Equation `(12)`), streaming stack operations
  `fixedRansPush` and `fixedRansPop` with round-trip theorem `fixedRansPop_fixedRansPush`, and
  sequence encoding/decoding `fixedRansEncodeSeq` and `fixedRansDecodeSeq` with round-trip theorem
  `fixedRansDecodeSeq_fixedRansEncodeSeq`;
* the specialization theorems showing that at `k = 0` all operations of rANS with fixed accuracy
  degenerate to the basic range ANS of Section 3.1;
* the single-step logarithmic growth bound
  `log₂ x' - log₂ x ≤ log₂(2^r / f_a) + log₂ e / (2^k - 1)` for `k ≥ 1`, the resulting upper
  bounds on `log₂ w_n`, `⌈log₂ w_n⌉`, and encoding redundancy for both `w₀ = 2^{r+k}` and general
  `w₀ ≥ 2^{r+k}` (Theorem 4), and a concrete intended-domain example illustrating why the `+ k`
  term from `log₂ w₀ = r + k` (included in Theorem 4 and the abstract of `v4`, though omitted in
  one summary sentence in Section 1) is necessary.

## Main declarations

* `Papers.arxiv_2201_02514.fixedRansTopBits1`,
  `Papers.arxiv_2201_02514.fixedRansTopBits2`,
  `Papers.arxiv_2201_02514.fixedRansExtractTopBits`,
  `Papers.arxiv_2201_02514.fixedRansBitShift`
* `Papers.arxiv_2201_02514.mul_two_pow_le_fixedRansExtractTopBits`,
  `Papers.arxiv_2201_02514.fixedRansExtractTopBits_lt_mul_two_pow_succ`,
  `Papers.arxiv_2201_02514.two_pow_le_fixedRansExtractTopBits_div`,
  `Papers.arxiv_2201_02514.fixedRansExtractTopBits_div_lt_two_pow_succ`
* `Papers.arxiv_2201_02514.fixedRansEncodeTop`,
  `Papers.arxiv_2201_02514.fixedRansDecodeTop`,
  `Papers.arxiv_2201_02514.fixedRansDecodeTop_fixedRansEncodeTop`
* `Papers.arxiv_2201_02514.fixedRansPush`,
  `Papers.arxiv_2201_02514.fixedRansPop`,
  `Papers.arxiv_2201_02514.fixedRansPop_fixedRansPush`
* `Papers.arxiv_2201_02514.fixedRansEncodeSeq`,
  `Papers.arxiv_2201_02514.fixedRansDecodeSeq`,
  `Papers.arxiv_2201_02514.fixedRansDecodeSeq_fixedRansEncodeSeq`
* `Papers.arxiv_2201_02514.fixedRansPush_zero`,
  `Papers.arxiv_2201_02514.fixedRansPop_zero`,
  `Papers.arxiv_2201_02514.fixedRansEncodeSeq_zero`
* `Papers.arxiv_2201_02514.logb_two_fixedRansEncodeTop_sub_le`,
  `Papers.arxiv_2201_02514.logb_two_fixedRansPush_sub_le`,
  `Papers.arxiv_2201_02514.fixedRansEncodeSeq_approx_logb_le_of_le`,
  `Papers.arxiv_2201_02514.fixedRansEncodeSeq_logb_le_of_le`,
  `Papers.arxiv_2201_02514.fixedRansEncodeSeq_redundancy_le_of_le`,
  `Papers.arxiv_2201_02514.ceil_logb_two_fixedRansEncodeSeq_lt_of_le`,
  `Papers.arxiv_2201_02514.fixedRansEncodeSeq_logb_le`,
  `Papers.arxiv_2201_02514.fixedRansEncodeSeq_logb_sub_le`,
  `Papers.arxiv_2201_02514.fixedRansEncodeSeq_redundancy_le`,
  `Papers.arxiv_2201_02514.ceil_logb_two_fixedRansEncodeSeq_lt`,
  `Papers.arxiv_2201_02514.fixedRans_uncorrected_bound_counterexample`

## Source correspondence

* Section 5 (`\label{sec:enhanced-rans}`), top-bit extraction with accuracy `k`:
  `Papers.arxiv_2201_02514.fixedRansTopBits1`,
  `Papers.arxiv_2201_02514.fixedRansTopBits2`,
  `Papers.arxiv_2201_02514.fixedRansExtractTopBits`,
  `Papers.arxiv_2201_02514.fixedRansBitShift`
* Section 5, Equation `(11)` (`\label{eq:x-prime-rans}`):
  `Papers.arxiv_2201_02514.fixedRansEncodeTop`,
  `Papers.arxiv_2201_02514.fixedRansPush`
* Section 5, Equation `(12)` (`\label{eq:x-rans}`):
  `Papers.arxiv_2201_02514.fixedRansDecodeTop`,
  `Papers.arxiv_2201_02514.fixedRansPop`,
  `Papers.arxiv_2201_02514.fixedRansPop_fixedRansPush`
* Section 5, degeneration at `k = 0`:
  `Papers.arxiv_2201_02514.fixedRansExtractTopBits_zero`,
  `Papers.arxiv_2201_02514.fixedRansEncodeTop_eq_basicRansEncodeTop`,
  `Papers.arxiv_2201_02514.fixedRansPush_zero`,
  `Papers.arxiv_2201_02514.fixedRansPop_zero`,
  `Papers.arxiv_2201_02514.fixedRansEncodeSeq_zero`
* Section 5, Theorem 4 (`\label{thm:upper-bound-rans}`):
  `Papers.arxiv_2201_02514.logb_two_fixedRansEncodeTop_sub_le`,
  `Papers.arxiv_2201_02514.logb_two_fixedRansPush_sub_le`,
  `Papers.arxiv_2201_02514.fixedRansEncodeSeq_approx_logb_le_of_le`,
  `Papers.arxiv_2201_02514.fixedRansEncodeSeq_logb_le_of_le`,
  `Papers.arxiv_2201_02514.fixedRansEncodeSeq_redundancy_le_of_le`,
  `Papers.arxiv_2201_02514.ceil_logb_two_fixedRansEncodeSeq_lt_of_le`,
  `Papers.arxiv_2201_02514.fixedRansEncodeSeq_logb_le`,
  `Papers.arxiv_2201_02514.fixedRansEncodeSeq_logb_sub_le`,
  `Papers.arxiv_2201_02514.fixedRansEncodeSeq_redundancy_le`,
  `Papers.arxiv_2201_02514.ceil_logb_two_fixedRansEncodeSeq_lt`
-/

public section

open scoped BigOperators

namespace Papers.arxiv_2201_02514

/-! ### Section 5: Top-Bit Extraction with Accuracy Parameter `k` -/

/-- The candidate value `x₁ = ⌊w / 2^{⌊log₂ w⌋ - (⌊log₂ f_a⌋ + k)}⌋` stored in the highest
`⌊log₂ f_a⌋ + k + 1` bits of `w`. -/
@[expose] def fixedRansTopBits1 (k w fa : ℕ) : ℕ :=
  w / 2 ^ (Nat.log 2 w - (Nat.log 2 fa + k))

theorem fixedRansTopBits1_def (k w fa : ℕ) :
    fixedRansTopBits1 k w fa = w / 2 ^ (Nat.log 2 w - (Nat.log 2 fa + k)) :=
  rfl

/-- The candidate value `x₂ = ⌊w / 2^{⌊log₂ w⌋ - (⌊log₂ f_a⌋ + k) - 1}⌋` stored in the highest
`⌊log₂ f_a⌋ + k + 2` bits of `w`. -/
@[expose] def fixedRansTopBits2 (k w fa : ℕ) : ℕ :=
  w / 2 ^ (Nat.log 2 w - (Nat.log 2 fa + k) - 1)

theorem fixedRansTopBits2_def (k w fa : ℕ) :
    fixedRansTopBits2 k w fa = w / 2 ^ (Nat.log 2 w - (Nat.log 2 fa + k) - 1) :=
  rfl

/-- The extracted top bits `x` of `w` for frequency `fa` and accuracy parameter `k`:
`x = x₁` if `x₁ ≥ fa · 2^k`, and `x = x₂` otherwise. -/
@[expose] def fixedRansExtractTopBits (k w fa : ℕ) : ℕ :=
  if fa * 2 ^ k ≤ fixedRansTopBits1 k w fa then fixedRansTopBits1 k w fa
  else fixedRansTopBits2 k w fa

theorem fixedRansExtractTopBits_def (k w fa : ℕ) :
    fixedRansExtractTopBits k w fa =
      if fa * 2 ^ k ≤ fixedRansTopBits1 k w fa then fixedRansTopBits1 k w fa
      else fixedRansTopBits2 k w fa :=
  rfl

/-- The number of preserved low bits `ℓ = ⌊log₂ w⌋ - ⌊log₂ x⌋` of `w` when replacing its extracted
top bits `x = fixedRansExtractTopBits k w fa`. -/
@[expose] def fixedRansBitShift (k w fa : ℕ) : ℕ :=
  Nat.log 2 w - Nat.log 2 (fixedRansExtractTopBits k w fa)

theorem fixedRansBitShift_def (k w fa : ℕ) :
    fixedRansBitShift k w fa = Nat.log 2 w - Nat.log 2 (fixedRansExtractTopBits k w fa) :=
  rfl

/-- For `0 < fa`, multiplying `fa` by `2^k` shifts its integer base-2 logarithm by `k`:
`⌊log₂(fa · 2^k)⌋ = ⌊log₂ fa⌋ + k`. -/
theorem log_two_mul_two_pow {fa : ℕ} (hfa : 0 < fa) (k : ℕ) :
    Nat.log 2 (fa * 2 ^ k) = Nat.log 2 fa + k := by
  have hpos : fa * 2 ^ k ≠ 0 := (Nat.mul_pos hfa (Nat.two_pow_pos k)).ne'
  have hlow : 2 ^ (Nat.log 2 fa + k) ≤ fa * 2 ^ k := by
    rw [pow_add]
    exact Nat.mul_le_mul_right (2 ^ k) (Nat.pow_log_le_self 2 hfa.ne')
  have hhigh : fa * 2 ^ k < 2 ^ (Nat.log 2 fa + k + 1) := by
    rw [show Nat.log 2 fa + k + 1 = (Nat.log 2 fa + 1) + k by omega, pow_add]
    exact Nat.mul_lt_mul_of_pos_right (Nat.lt_pow_succ_log_self (by decide) fa) (Nat.two_pow_pos k)
  apply le_antisymm
  · exact Nat.le_of_lt_succ ((Nat.log_lt_iff_lt_pow (by decide) hpos).mpr hhigh)
  · exact (Nat.le_log_iff_pow_le (by decide) hpos).mpr hlow

/-- For `0 < fa`, `fixedRansTopBits1 k w fa` coincides with `topBits1 w (fa * 2^k)`. -/
theorem fixedRansTopBits1_eq_topBits1 {fa : ℕ} (hfa : 0 < fa) (k w : ℕ) :
    fixedRansTopBits1 k w fa = topBits1 w (fa * 2 ^ k) := by
  rw [fixedRansTopBits1_def, topBits1_def, log_two_mul_two_pow hfa k]

/-- For `0 < fa`, `fixedRansTopBits2 k w fa` coincides with `topBits2 w (fa * 2^k)`. -/
theorem fixedRansTopBits2_eq_topBits2 {fa : ℕ} (hfa : 0 < fa) (k w : ℕ) :
    fixedRansTopBits2 k w fa = topBits2 w (fa * 2 ^ k) := by
  rw [fixedRansTopBits2_def, topBits2_def, log_two_mul_two_pow hfa k]

/-- For `0 < fa`, `fixedRansExtractTopBits k w fa` coincides with `extractTopBits w (fa * 2^k)`. -/
theorem fixedRansExtractTopBits_eq_extractTopBits {fa : ℕ} (hfa : 0 < fa) (k w : ℕ) :
    fixedRansExtractTopBits k w fa = extractTopBits w (fa * 2 ^ k) := by
  rw [fixedRansExtractTopBits_def, extractTopBits_def,
    fixedRansTopBits1_eq_topBits1 hfa, fixedRansTopBits2_eq_topBits2 hfa]

/-- For `0 < fa`, `fixedRansBitShift k w fa` coincides with `bitShift w (fa * 2^k)`. -/
theorem fixedRansBitShift_eq_bitShift {fa : ℕ} (hfa : 0 < fa) (k w : ℕ) :
    fixedRansBitShift k w fa = bitShift w (fa * 2 ^ k) := by
  rw [fixedRansBitShift_def, bitShift_def, fixedRansExtractTopBits_eq_extractTopBits hfa]

/-- For `0 < fa` and `fa · 2^k ≤ w`, the first candidate `x₁ = fixedRansTopBits1 k w fa` satisfies
`2^{⌊log₂ f_a⌋ + k} ≤ x₁`. -/
theorem two_pow_log_add_le_fixedRansTopBits1 {k w fa : ℕ} (hfa : 0 < fa)
    (hfw : fa * 2 ^ k ≤ w) :
    2 ^ (Nat.log 2 fa + k) ≤ fixedRansTopBits1 k w fa := by
  rw [fixedRansTopBits1_eq_topBits1 hfa, ← log_two_mul_two_pow hfa k]
  exact two_pow_log_le_topBits1 (Nat.mul_pos hfa (Nat.two_pow_pos k)) hfw

/-- For `0 < fa` and `fa · 2^k ≤ w`, the first candidate `x₁ = fixedRansTopBits1 k w fa` satisfies
`x₁ < 2^{⌊log₂ f_a⌋ + k + 1}`. -/
theorem fixedRansTopBits1_lt_two_pow_log_add_succ {k w fa : ℕ} (hfa : 0 < fa)
    (hfw : fa * 2 ^ k ≤ w) :
    fixedRansTopBits1 k w fa < 2 ^ (Nat.log 2 fa + k + 1) := by
  rw [fixedRansTopBits1_eq_topBits1 hfa, ← log_two_mul_two_pow hfa k]
  exact topBits1_lt_two_pow_log_succ hfw

/-- For `0 < fa` and `fa · 2^k ≤ w`, the first candidate `x₁ = fixedRansTopBits1 k w fa` satisfies
`x₁ < fa · 2^{k+1}`. -/
theorem fixedRansTopBits1_lt_mul_two_pow_succ {k w fa : ℕ} (hfa : 0 < fa)
    (hfw : fa * 2 ^ k ≤ w) :
    fixedRansTopBits1 k w fa < fa * 2 ^ (k + 1) := by
  rw [fixedRansTopBits1_eq_topBits1 hfa, pow_succ, ← mul_assoc, mul_comm _ 2]
  exact topBits1_lt_two_mul (Nat.mul_pos hfa (Nat.two_pow_pos k)) hfw

/-- For `0 < fa` and `fa · 2^k ≤ w`, the base-2 logarithm of `fixedRansTopBits1 k w fa` is
`⌊log₂ f_a⌋ + k`. -/
theorem log_fixedRansTopBits1_eq {k w fa : ℕ} (hfa : 0 < fa) (hfw : fa * 2 ^ k ≤ w) :
    Nat.log 2 (fixedRansTopBits1 k w fa) = Nat.log 2 fa + k := by
  rw [fixedRansTopBits1_eq_topBits1 hfa,
    log_topBits1_eq (Nat.mul_pos hfa (Nat.two_pow_pos k)) hfw,
    log_two_mul_two_pow hfa k]

/-- The second candidate `x₂ = fixedRansTopBits2 k w fa` satisfies `x₂ ≤ 2 · x₁ + 1`. -/
theorem fixedRansTopBits2_le_two_mul_fixedRansTopBits1_add_one (k w fa : ℕ) :
    fixedRansTopBits2 k w fa ≤ 2 * fixedRansTopBits1 k w fa + 1 := by
  unfold fixedRansTopBits1 fixedRansTopBits2
  rcases Nat.eq_zero_or_pos (Nat.log 2 w - (Nat.log 2 fa + k)) with h0 | hpos
  · simp [h0]
    omega
  · have hpow : 2 ^ (Nat.log 2 w - (Nat.log 2 fa + k)) =
        2 ^ (Nat.log 2 w - (Nat.log 2 fa + k) - 1) * 2 := by
      rw [← pow_succ, Nat.sub_add_cancel hpos]
    rw [hpow, ← Nat.div_div_eq_div_mul]
    omega

/-- For `0 < fa` and `fa · 2^k ≤ w`, the extracted top bits `x = fixedRansExtractTopBits k w fa`
satisfy `fa · 2^k ≤ x`. -/
theorem mul_two_pow_le_fixedRansExtractTopBits {k w fa : ℕ} (hfa : 0 < fa)
    (hfw : fa * 2 ^ k ≤ w) :
    fa * 2 ^ k ≤ fixedRansExtractTopBits k w fa := by
  rw [fixedRansExtractTopBits_eq_extractTopBits hfa]
  exact le_extractTopBits (Nat.mul_pos hfa (Nat.two_pow_pos k)) hfw

/-- For `0 < fa` and `fa · 2^k ≤ w`, the extracted top bits `x = fixedRansExtractTopBits k w fa`
satisfy `x < fa · 2^{k+1}`. -/
theorem fixedRansExtractTopBits_lt_mul_two_pow_succ {k w fa : ℕ} (hfa : 0 < fa)
    (hfw : fa * 2 ^ k ≤ w) :
    fixedRansExtractTopBits k w fa < fa * 2 ^ (k + 1) := by
  rw [fixedRansExtractTopBits_eq_extractTopBits hfa, pow_succ, ← mul_assoc, mul_comm _ 2]
  exact extractTopBits_lt_two_mul (Nat.mul_pos hfa (Nat.two_pow_pos k)) hfw

/-- Any `x` satisfying `fa · 2^k ≤ x` with `0 < fa` has integer quotient `2^k ≤ x / fa`. -/
theorem two_pow_le_div_of_mul_two_pow_le {k fa x : ℕ} (hfa : 0 < fa) (hx : fa * 2 ^ k ≤ x) :
    2 ^ k ≤ x / fa :=
  (Nat.le_div_iff_mul_le hfa).mpr (by rw [mul_comm]; exact hx)

/-- Any `x` satisfying `x < fa · 2^{k+1}` with `0 < fa` has integer quotient `x / fa < 2^{k+1}`. -/
theorem div_lt_two_pow_succ_of_lt_mul_two_pow_succ {k fa x : ℕ} (hfa : 0 < fa)
    (hx : x < fa * 2 ^ (k + 1)) :
    x / fa < 2 ^ (k + 1) :=
  (Nat.div_lt_iff_lt_mul hfa).mpr (by rw [mul_comm]; exact hx)

/-- Controlled-division lower bound: for `0 < fa` and `fa · 2^k ≤ w`, the division quotient
`⌊x / fa⌋` for `x = fixedRansExtractTopBits k w fa` is at least `2^k`. -/
theorem two_pow_le_fixedRansExtractTopBits_div {k w fa : ℕ} (hfa : 0 < fa)
    (hfw : fa * 2 ^ k ≤ w) :
    2 ^ k ≤ fixedRansExtractTopBits k w fa / fa :=
  two_pow_le_div_of_mul_two_pow_le hfa (mul_two_pow_le_fixedRansExtractTopBits hfa hfw)

/-- Controlled-division upper bound: for `0 < fa` and `fa · 2^k ≤ w`, the division quotient
`⌊x / fa⌋` for `x = fixedRansExtractTopBits k w fa` is strictly less than `2^{k+1}`. -/
theorem fixedRansExtractTopBits_div_lt_two_pow_succ {k w fa : ℕ} (hfa : 0 < fa)
    (hfw : fa * 2 ^ k ≤ w) :
    fixedRansExtractTopBits k w fa / fa < 2 ^ (k + 1) :=
  div_lt_two_pow_succ_of_lt_mul_two_pow_succ hfa
    (fixedRansExtractTopBits_lt_mul_two_pow_succ hfa hfw)

/-- Explicit branch formula for `fixedRansBitShift k w fa` when `0 < fa` and `fa · 2^k ≤ w`. -/
theorem fixedRansBitShift_eq_ite {k w fa : ℕ} (hfa : 0 < fa) (hfw : fa * 2 ^ k ≤ w) :
    fixedRansBitShift k w fa =
      if fa * 2 ^ k ≤ fixedRansTopBits1 k w fa then Nat.log 2 w - (Nat.log 2 fa + k)
      else Nat.log 2 w - (Nat.log 2 fa + k) - 1 := by
  rw [fixedRansBitShift_eq_bitShift hfa,
    bitShift_eq_ite (Nat.mul_pos hfa (Nat.two_pow_pos k)) hfw,
    ← fixedRansTopBits1_eq_topBits1 hfa, log_two_mul_two_pow hfa k]

/-- For `0 < fa` and `fa · 2^k ≤ w`, `fixedRansExtractTopBits k w fa` equals the bit-shift quotient
`w / 2^{fixedRansBitShift k w fa}`. -/
theorem fixedRansExtractTopBits_eq_div_two_pow_fixedRansBitShift {k w fa : ℕ} (hfa : 0 < fa)
    (hfw : fa * 2 ^ k ≤ w) :
    fixedRansExtractTopBits k w fa = w / 2 ^ fixedRansBitShift k w fa := by
  rw [fixedRansExtractTopBits_eq_extractTopBits hfa, fixedRansBitShift_eq_bitShift hfa]
  exact extractTopBits_eq_div_two_pow_bitShift (Nat.mul_pos hfa (Nat.two_pow_pos k)) hfw

/-- Fundamental bit-decomposition identity `w = x · 2^ℓ + (w mod 2^ℓ)` for
`x = fixedRansExtractTopBits k w fa` and `ℓ = fixedRansBitShift k w fa`. -/
theorem fixedRansExtractTopBits_mul_two_pow_fixedRansBitShift_add_mod {k w fa : ℕ} (hfa : 0 < fa)
    (hfw : fa * 2 ^ k ≤ w) :
    fixedRansExtractTopBits k w fa * 2 ^ fixedRansBitShift k w fa +
      w % 2 ^ fixedRansBitShift k w fa = w := by
  rw [fixedRansExtractTopBits_eq_div_two_pow_fixedRansBitShift hfa hfw, mul_comm, Nat.div_add_mod]

/-- When `∑ b, f b = 2^r`, every symbol `a : Fin σ` satisfies `f a · 2^k ≤ 2^{r+k}`. -/
theorem freq_mul_two_pow_le_two_pow_add {σ : ℕ} {k r : ℕ} {f : Fin σ → ℕ}
    (hf : ∑ b : Fin σ, f b = 2 ^ r) (a : Fin σ) :
    f a * 2 ^ k ≤ 2 ^ (r + k) := by
  have hfa : f a ≤ 2 ^ r := by
    rw [← hf]
    exact Finset.single_le_sum (fun b _ ↦ Nat.zero_le (f b)) (Finset.mem_univ a)
  rw [pow_add]
  exact Nat.mul_le_mul_right (2 ^ k) hfa

/-! ### Section 5, Equations (11) and (12): Encoding and Decoding Transformations -/

/-- Fixed-accuracy range ANS top-bit encoding transformation
`x' = ⌊x / f_a⌋ · 2^r + c_a + (x mod f_a)`. -/
@[expose] def fixedRansEncodeTop {σ : ℕ} (r : ℕ) (f : Fin σ → ℕ) (a : Fin σ) (x : ℕ) : ℕ :=
  (x / f a) * 2 ^ r + cumFreq f a + x % f a

theorem fixedRansEncodeTop_def {σ : ℕ} (r : ℕ) (f : Fin σ → ℕ) (a : Fin σ) (x : ℕ) :
    fixedRansEncodeTop r f a x = (x / f a) * 2 ^ r + cumFreq f a + x % f a :=
  rfl

/-- When `0 < f a` and `∑ b, f b = 2^r`, dividing `fixedRansEncodeTop r f a x` by `2^r` recovers
`x / f a`. -/
theorem fixedRansEncodeTop_div_two_pow {σ : ℕ} {r : ℕ} {f : Fin σ → ℕ} {a : Fin σ}
    (hfa : 0 < f a) (hf : ∑ b : Fin σ, f b = 2 ^ r) (x : ℕ) :
    fixedRansEncodeTop r f a x / 2 ^ r = x / f a := by
  unfold fixedRansEncodeTop
  have hlt : cumFreq f a + x % f a < 2 ^ r := cumFreq_add_mod_lt_two_pow hfa hf x
  rw [add_assoc, mul_comm (x / f a), Nat.mul_add_div (Nat.two_pow_pos r),
    Nat.div_eq_of_lt hlt, add_zero]

/-- When `0 < f a` and `∑ b, f b = 2^r`, reducing `fixedRansEncodeTop r f a x` modulo `2^r`
recovers `c_a + (x mod f_a)`. -/
theorem fixedRansEncodeTop_mod_two_pow {σ : ℕ} {r : ℕ} {f : Fin σ → ℕ} {a : Fin σ}
    (hfa : 0 < f a) (hf : ∑ b : Fin σ, f b = 2 ^ r) (x : ℕ) :
    fixedRansEncodeTop r f a x % 2 ^ r = cumFreq f a + x % f a := by
  unfold fixedRansEncodeTop
  have hlt : cumFreq f a + x % f a < 2 ^ r := cumFreq_add_mod_lt_two_pow hfa hf x
  rw [add_assoc, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hlt]

/-- When `0 < f a` and `∑ b, f b = 2^r`, `fixedRansEncodeTop r f a x` is strictly less than
`(⌊x / f_a⌋ + 1) · 2^r`. -/
theorem fixedRansEncodeTop_lt_div_add_one_mul_two_pow {σ : ℕ} {r : ℕ} {f : Fin σ → ℕ}
    {a : Fin σ} (hfa : 0 < f a) (hf : ∑ b : Fin σ, f b = 2 ^ r) (x : ℕ) :
    fixedRansEncodeTop r f a x < (x / f a + 1) * 2 ^ r := by
  unfold fixedRansEncodeTop
  have hlt : cumFreq f a + x % f a < 2 ^ r := cumFreq_add_mod_lt_two_pow hfa hf x
  rw [add_mul, one_mul]
  omega

/-- When `0 < f a` and `f a · 2^k ≤ x`, the encoded top bits `x' = fixedRansEncodeTop r f a x`
satisfy `2^{r+k} ≤ x'`. -/
theorem two_pow_add_le_fixedRansEncodeTop {σ : ℕ} {k r : ℕ} {f : Fin σ → ℕ} {a : Fin σ}
    {x : ℕ} (hfa : 0 < f a) (hx1 : f a * 2 ^ k ≤ x) :
    2 ^ (r + k) ≤ fixedRansEncodeTop r f a x := by
  unfold fixedRansEncodeTop
  have hq : 2 ^ k ≤ x / f a := two_pow_le_div_of_mul_two_pow_le hfa hx1
  have hmul : 2 ^ (r + k) ≤ (x / f a) * 2 ^ r := by
    rw [add_comm r k, pow_add]
    exact Nat.mul_le_mul_right (2 ^ r) hq
  omega

/-- When `0 < f a`, `∑ b, f b = 2^r`, and `x < f a · 2^{k+1}`, the encoded top bits
`x' = fixedRansEncodeTop r f a x` satisfy `x' < 2^{r+k+1}`. -/
theorem fixedRansEncodeTop_lt_two_pow_add_succ {σ : ℕ} {k r : ℕ} {f : Fin σ → ℕ} {a : Fin σ}
    {x : ℕ} (hfa : 0 < f a) (hf : ∑ b : Fin σ, f b = 2 ^ r)
    (hx2 : x < f a * 2 ^ (k + 1)) :
    fixedRansEncodeTop r f a x < 2 ^ (r + k + 1) := by
  have hq : x / f a + 1 ≤ 2 ^ (k + 1) :=
    div_lt_two_pow_succ_of_lt_mul_two_pow_succ hfa hx2
  have h1 := fixedRansEncodeTop_lt_div_add_one_mul_two_pow hfa hf x
  have h2 : (x / f a + 1) * 2 ^ r ≤ 2 ^ (r + k + 1) := by
    rw [show r + k + 1 = (k + 1) + r by omega, pow_add]
    exact Nat.mul_le_mul_right (2 ^ r) hq
  exact lt_of_lt_of_le h1 h2

/-- When `f a ≤ 2^r`, the top-bit encoding transformation satisfies `x ≤ fixedRansEncodeTop r f a x`
for every `x : ℕ`. -/
theorem le_fixedRansEncodeTop {σ : ℕ} {r : ℕ} {f : Fin σ → ℕ} {a : Fin σ}
    (hfar : f a ≤ 2 ^ r) (x : ℕ) :
    x ≤ fixedRansEncodeTop r f a x := by
  unfold fixedRansEncodeTop
  have hdiv : (x / f a) * f a + x % f a = x := by
    rw [mul_comm, Nat.div_add_mod]
  have hmul : (x / f a) * f a ≤ (x / f a) * 2 ^ r :=
    Nat.mul_le_mul_left (x / f a) hfar
  omega

/-- When `0 < f a < 2^r` and `f a ≤ x`, the top-bit encoding transformation strictly increases `x`:
`x < fixedRansEncodeTop r f a x`. -/
theorem lt_fixedRansEncodeTop_of_lt {σ : ℕ} {r : ℕ} {f : Fin σ → ℕ} {a : Fin σ} {x : ℕ}
    (hfa : 0 < f a) (hfar : f a < 2 ^ r) (hx : f a ≤ x) :
    x < fixedRansEncodeTop r f a x := by
  unfold fixedRansEncodeTop
  have hq : 0 < x / f a := Nat.div_pos hx hfa
  have hdiv : (x / f a) * f a + x % f a = x := by
    rw [mul_comm, Nat.div_add_mod]
  have hmul : (x / f a) * f a < (x / f a) * 2 ^ r :=
    Nat.mul_lt_mul_of_pos_left hfar hq
  omega

/-- Fixed-accuracy range ANS top-bit decoding transformation: given the highest `r + k + 1` bits
`x'`, locates the unique symbol `a` with `c_a ≤ x' mod 2^r < c_a + f_a` and recovers
`x = ⌊x' / 2^r⌋ · f_a + (x' mod 2^r) - c_a`. -/
noncomputable def fixedRansDecodeTop {σ : ℕ} (r : ℕ) (f : Fin σ → ℕ)
    (hf : ∑ b : Fin σ, f b = 2 ^ r) (x' : ℕ) : ℕ × Fin σ :=
  let z := x' % 2 ^ r
  have hz : z < ∑ b : Fin σ, f b := hf.symm ▸ Nat.mod_lt x' (Nat.two_pow_pos r)
  let a := findSymbol f z hz
  ((x' / 2 ^ r) * f a + z - cumFreq f a, a)

theorem fixedRansDecodeTop_def {σ : ℕ} (r : ℕ) (f : Fin σ → ℕ)
    (hf : ∑ b : Fin σ, f b = 2 ^ r) (x' : ℕ) :
    fixedRansDecodeTop r f hf x' =
      let z := x' % 2 ^ r
      have hz : z < ∑ b : Fin σ, f b := hf.symm ▸ Nat.mod_lt x' (Nat.two_pow_pos r)
      let a := findSymbol f z hz
      ((x' / 2 ^ r) * f a + z - cumFreq f a, a) := by
  unfold fixedRansDecodeTop; rfl

/-- Decoding the encoded top bits `fixedRansEncodeTop r f a x` recovers `(x, a)` whenever
`0 < f a` and `∑ b, f b = 2^r`. -/
@[simp]
theorem fixedRansDecodeTop_fixedRansEncodeTop {σ : ℕ} {r : ℕ} {f : Fin σ → ℕ}
    (hf : ∑ b : Fin σ, f b = 2 ^ r) {a : Fin σ} (hfa : 0 < f a) (x : ℕ) :
    fixedRansDecodeTop r f hf (fixedRansEncodeTop r f a x) = (x, a) := by
  have hdiv_r := fixedRansEncodeTop_div_two_pow hfa hf x
  have hmod_r := fixedRansEncodeTop_mod_two_pow hfa hf x
  unfold fixedRansDecodeTop
  dsimp only
  have hfind :
      findSymbol f (fixedRansEncodeTop r f a x % 2 ^ r)
        (hf.symm ▸ Nat.mod_lt _ (Nat.two_pow_pos r)) = a := by
    rw [findSymbol_eq_iff, hmod_r]
    have hmod_lt : x % f a < f a := Nat.mod_lt x hfa
    omega
  refine Prod.ext ?_ hfind
  dsimp only
  rw [hfind, hdiv_r, hmod_r]
  have hdiv_x : (x / f a) * f a + x % f a = x := by
    rw [mul_comm, Nat.div_add_mod]
  omega

/-- Streaming fixed-accuracy range ANS `push(w, a)` operation, replacing the extracted top bits
`x = fixedRansExtractTopBits k w (f a)` of `w` with `x' = fixedRansEncodeTop r f a x` while
preserving the lowest `ℓ = fixedRansBitShift k w (f a)` bits of `w`. -/
@[expose] def fixedRansPush {σ : ℕ} (k r : ℕ) (f : Fin σ → ℕ) (w : ℕ) (a : Fin σ) : ℕ :=
  fixedRansEncodeTop r f a (fixedRansExtractTopBits k w (f a)) *
    2 ^ fixedRansBitShift k w (f a) + w % 2 ^ fixedRansBitShift k w (f a)

theorem fixedRansPush_def {σ : ℕ} (k r : ℕ) (f : Fin σ → ℕ) (w : ℕ) (a : Fin σ) :
    fixedRansPush k r f w a =
      fixedRansEncodeTop r f a (fixedRansExtractTopBits k w (f a)) *
        2 ^ fixedRansBitShift k w (f a) + w % 2 ^ fixedRansBitShift k w (f a) :=
  rfl

/-- When `0 < f a`, `∑ b, f b = 2^r`, and `2^{r+k} ≤ w`, `fixedRansPush k r f w a` is at least
`2^{r+k}`. -/
theorem two_pow_add_le_fixedRansPush {σ : ℕ} {k r : ℕ} {f : Fin σ → ℕ} {w : ℕ} {a : Fin σ}
    (hfa : 0 < f a) (hf : ∑ b : Fin σ, f b = 2 ^ r) (hw : 2 ^ (r + k) ≤ w) :
    2 ^ (r + k) ≤ fixedRansPush k r f w a := by
  unfold fixedRansPush
  have hfw : f a * 2 ^ k ≤ w := (freq_mul_two_pow_le_two_pow_add hf a).trans hw
  have h1 : 2 ^ (r + k) ≤ fixedRansEncodeTop r f a (fixedRansExtractTopBits k w (f a)) :=
    two_pow_add_le_fixedRansEncodeTop hfa (mul_two_pow_le_fixedRansExtractTopBits hfa hfw)
  have h2 : 1 ≤ 2 ^ fixedRansBitShift k w (f a) := Nat.two_pow_pos _
  have h3 : 2 ^ (r + k) * 1 ≤
      fixedRansEncodeTop r f a (fixedRansExtractTopBits k w (f a)) *
        2 ^ fixedRansBitShift k w (f a) :=
    Nat.mul_le_mul h1 h2
  omega

/-- When `0 < f a`, `∑ b, f b = 2^r`, and `2^{r+k} ≤ w`, `fixedRansPush k r f w a` satisfies
`w ≤ fixedRansPush k r f w a`. -/
theorem le_fixedRansPush {σ : ℕ} {k r : ℕ} {f : Fin σ → ℕ} {w : ℕ} {a : Fin σ}
    (hfa : 0 < f a) (hf : ∑ b : Fin σ, f b = 2 ^ r) (hw : 2 ^ (r + k) ≤ w) :
    w ≤ fixedRansPush k r f w a := by
  have hfar : f a ≤ 2 ^ r := by
    rw [← hf]
    exact Finset.single_le_sum (fun b _ ↦ Nat.zero_le (f b)) (Finset.mem_univ a)
  have hfw : f a * 2 ^ k ≤ w := (freq_mul_two_pow_le_two_pow_add hf a).trans hw
  have hdecomp := fixedRansExtractTopBits_mul_two_pow_fixedRansBitShift_add_mod hfa hfw
  have htop :
      fixedRansExtractTopBits k w (f a) ≤
        fixedRansEncodeTop r f a (fixedRansExtractTopBits k w (f a)) :=
    le_fixedRansEncodeTop hfar _
  unfold fixedRansPush
  have hmul :
      fixedRansExtractTopBits k w (f a) * 2 ^ fixedRansBitShift k w (f a) ≤
        fixedRansEncodeTop r f a (fixedRansExtractTopBits k w (f a)) *
          2 ^ fixedRansBitShift k w (f a) :=
    Nat.mul_le_mul_right _ htop
  omega

/-- When `0 < f a < 2^r`, `∑ b, f b = 2^r`, and `2^{r+k} ≤ w`, `fixedRansPush k r f w a` strictly
increases `w`: `w < fixedRansPush k r f w a`. -/
theorem lt_fixedRansPush_of_lt {σ : ℕ} {k r : ℕ} {f : Fin σ → ℕ} {w : ℕ} {a : Fin σ}
    (hfa : 0 < f a) (hfar : f a < 2 ^ r) (hf : ∑ b : Fin σ, f b = 2 ^ r)
    (hw : 2 ^ (r + k) ≤ w) :
    w < fixedRansPush k r f w a := by
  have hfw : f a * 2 ^ k ≤ w := (freq_mul_two_pow_le_two_pow_add hf a).trans hw
  have hdecomp := fixedRansExtractTopBits_mul_two_pow_fixedRansBitShift_add_mod hfa hfw
  have hfa_le_x : f a ≤ fixedRansExtractTopBits k w (f a) := by
    have h1 : f a * 1 ≤ f a * 2 ^ k := Nat.mul_le_mul_left (f a) (Nat.two_pow_pos k)
    have h2 := mul_two_pow_le_fixedRansExtractTopBits hfa hfw
    omega
  have htop :
      fixedRansExtractTopBits k w (f a) <
        fixedRansEncodeTop r f a (fixedRansExtractTopBits k w (f a)) :=
    lt_fixedRansEncodeTop_of_lt hfa hfar hfa_le_x
  unfold fixedRansPush
  have hmul :
      fixedRansExtractTopBits k w (f a) * 2 ^ fixedRansBitShift k w (f a) <
        fixedRansEncodeTop r f a (fixedRansExtractTopBits k w (f a)) *
          2 ^ fixedRansBitShift k w (f a) :=
    Nat.mul_lt_mul_of_pos_right htop (Nat.two_pow_pos _)
  omega

/-- When `0 < f a` and `f a · 2^k ≤ w` with `∑ b, f b = 2^r`, the integer base-2 logarithm of
`fixedRansPush k r f w a` is `r + k + fixedRansBitShift k w (f a)`. -/
theorem log_fixedRansPush_eq {σ : ℕ} {k r : ℕ} {f : Fin σ → ℕ} {w : ℕ} {a : Fin σ}
    (hfa : 0 < f a) (hf : ∑ b : Fin σ, f b = 2 ^ r) (hfw : f a * 2 ^ k ≤ w) :
    Nat.log 2 (fixedRansPush k r f w a) = r + k + fixedRansBitShift k w (f a) := by
  unfold fixedRansPush
  exact log_mul_two_pow_add_eq
    (two_pow_add_le_fixedRansEncodeTop hfa (mul_two_pow_le_fixedRansExtractTopBits hfa hfw))
    (fixedRansEncodeTop_lt_two_pow_add_succ hfa hf
      (fixedRansExtractTopBits_lt_mul_two_pow_succ hfa hfw))
    (Nat.mod_lt w (Nat.two_pow_pos _))

/-- Streaming fixed-accuracy range ANS `pop(w')` operation: extracts the highest `r + k + 1` bits
`x' = ⌊w' / 2^{⌊log₂ w'⌋ - r - k}⌋` of `w'`, decodes `(x, a)` via `fixedRansDecodeTop`, and
restores `w = x · 2^ℓ + (w' mod 2^ℓ)`. -/
noncomputable def fixedRansPop {σ : ℕ} (k r : ℕ) (f : Fin σ → ℕ)
    (hf : ∑ b : Fin σ, f b = 2 ^ r) (w' : ℕ) : ℕ × Fin σ :=
  let ℓ := Nat.log 2 w' - (r + k)
  let p := fixedRansDecodeTop r f hf (w' / 2 ^ ℓ)
  (p.1 * 2 ^ ℓ + w' % 2 ^ ℓ, p.2)

theorem fixedRansPop_def {σ : ℕ} (k r : ℕ) (f : Fin σ → ℕ)
    (hf : ∑ b : Fin σ, f b = 2 ^ r) (w' : ℕ) :
    fixedRansPop k r f hf w' =
      let ℓ := Nat.log 2 w' - (r + k)
      let p := fixedRansDecodeTop r f hf (w' / 2 ^ ℓ)
      (p.1 * 2 ^ ℓ + w' % 2 ^ ℓ, p.2) := by
  unfold fixedRansPop; rfl

/-- Exact invertibility of streaming fixed-accuracy range ANS: `pop(push(w, a)) = (w, a)` whenever
`0 < f a`, `∑ b, f b = 2^r`, and `2^{r+k} ≤ w`. -/
@[simp]
theorem fixedRansPop_fixedRansPush {σ : ℕ} {k r : ℕ} {f : Fin σ → ℕ}
    (hf : ∑ b : Fin σ, f b = 2 ^ r) {w : ℕ} {a : Fin σ}
    (hfa : 0 < f a) (hw : 2 ^ (r + k) ≤ w) :
    fixedRansPop k r f hf (fixedRansPush k r f w a) = (w, a) := by
  have hfw : f a * 2 ^ k ≤ w := (freq_mul_two_pow_le_two_pow_add hf a).trans hw
  have hlog : Nat.log 2 (fixedRansPush k r f w a) - (r + k) = fixedRansBitShift k w (f a) := by
    rw [log_fixedRansPush_eq hfa hf hfw, Nat.add_sub_cancel_left]
  unfold fixedRansPop
  dsimp only
  rw [hlog]
  set ℓ := fixedRansBitShift k w (f a)
  set x := fixedRansExtractTopBits k w (f a)
  set x' := fixedRansEncodeTop r f a x
  have hdiv : fixedRansPush k r f w a / 2 ^ ℓ = x' := by
    unfold fixedRansPush
    change (x' * 2 ^ ℓ + w % 2 ^ ℓ) / 2 ^ ℓ = x'
    rw [mul_comm x', Nat.mul_add_div (Nat.two_pow_pos ℓ),
      Nat.div_eq_of_lt (Nat.mod_lt w (Nat.two_pow_pos ℓ)), add_zero]
  have hmod : fixedRansPush k r f w a % 2 ^ ℓ = w % 2 ^ ℓ := by
    unfold fixedRansPush
    change (x' * 2 ^ ℓ + w % 2 ^ ℓ) % 2 ^ ℓ = w % 2 ^ ℓ
    rw [Nat.mul_add_mod_self_right, Nat.mod_mod]
  rw [hdiv, hmod, fixedRansDecodeTop_fixedRansEncodeTop hf hfa x]
  dsimp only
  rw [fixedRansExtractTopBits_mul_two_pow_fixedRansBitShift_add_mod hfa hfw]

/-- Encodes a sequence `s : List (Fin σ)` from left to right using `fixedRansPush k r f` starting
from initial state `w₀`. -/
@[expose] def fixedRansEncodeSeq {σ : ℕ} (k r : ℕ) (f : Fin σ → ℕ) (w₀ : ℕ)
    (s : List (Fin σ)) : ℕ :=
  s.foldl (fixedRansPush k r f) w₀

theorem fixedRansEncodeSeq_def {σ : ℕ} (k r : ℕ) (f : Fin σ → ℕ) (w₀ : ℕ) (s : List (Fin σ)) :
    fixedRansEncodeSeq k r f w₀ s = s.foldl (fixedRansPush k r f) w₀ :=
  rfl

@[simp, grind =]
theorem fixedRansEncodeSeq_nil {σ : ℕ} (k r : ℕ) (f : Fin σ → ℕ) (w₀ : ℕ) :
    fixedRansEncodeSeq k r f w₀ [] = w₀ :=
  rfl

@[simp, grind =]
theorem fixedRansEncodeSeq_cons {σ : ℕ} (k r : ℕ) (f : Fin σ → ℕ) (w₀ : ℕ)
    (a : Fin σ) (s : List (Fin σ)) :
    fixedRansEncodeSeq k r f w₀ (a :: s) =
      fixedRansEncodeSeq k r f (fixedRansPush k r f w₀ a) s :=
  rfl

@[simp, grind =]
theorem fixedRansEncodeSeq_append {σ : ℕ} (k r : ℕ) (f : Fin σ → ℕ) (w₀ : ℕ)
    (s₁ s₂ : List (Fin σ)) :
    fixedRansEncodeSeq k r f w₀ (s₁ ++ s₂) =
      fixedRansEncodeSeq k r f (fixedRansEncodeSeq k r f w₀ s₁) s₂ :=
  List.foldl_append

/-- If `2^{r+k} ≤ w₀`, `∑ b, f b = 2^r`, and every symbol in `s` has positive frequency, then
`2^{r+k} ≤ fixedRansEncodeSeq k r f w₀ s`. -/
theorem two_pow_add_le_fixedRansEncodeSeq {σ : ℕ} {k r : ℕ} {f : Fin σ → ℕ}
    (hf : ∑ b : Fin σ, f b = 2 ^ r) {w₀ : ℕ} (hw₀ : 2 ^ (r + k) ≤ w₀)
    {s : List (Fin σ)} (hs : ∀ a ∈ s, 0 < f a) :
    2 ^ (r + k) ≤ fixedRansEncodeSeq k r f w₀ s :=
  le_foldl_of_le (fixedRansPush k r f) w₀ (2 ^ (r + k)) s hw₀
    (fun _ a hw ha ↦ two_pow_add_le_fixedRansPush (hs a ha) hf hw)

/-- Decodes `n` symbols from an encoded state `w'` by repeatedly applying `fixedRansPop` and
accumulating the popped symbols in original left-to-right order. -/
noncomputable def fixedRansDecodeSeq {σ : ℕ} (k r : ℕ) (f : Fin σ → ℕ)
    (hf : ∑ b : Fin σ, f b = 2 ^ r) : ℕ → ℕ → ℕ × List (Fin σ)
  | 0, w' => (w', [])
  | n + 1, w' =>
    let p := fixedRansPop k r f hf w'
    let q := fixedRansDecodeSeq k r f hf n p.1
    (q.1, q.2 ++ [p.2])

@[simp, grind =]
theorem fixedRansDecodeSeq_zero {σ : ℕ} (k r : ℕ) (f : Fin σ → ℕ)
    (hf : ∑ b : Fin σ, f b = 2 ^ r) (w' : ℕ) :
    fixedRansDecodeSeq k r f hf 0 w' = (w', []) := by
  unfold fixedRansDecodeSeq; rfl

@[simp, grind =]
theorem fixedRansDecodeSeq_succ {σ : ℕ} (k r : ℕ) (f : Fin σ → ℕ)
    (hf : ∑ b : Fin σ, f b = 2 ^ r) (n : ℕ) (w' : ℕ) :
    fixedRansDecodeSeq k r f hf (n + 1) w' =
      let p := fixedRansPop k r f hf w'
      let q := fixedRansDecodeSeq k r f hf n p.1
      (q.1, q.2 ++ [p.2]) := by
  conv_lhs => unfold fixedRansDecodeSeq

/-- Round-trip correctness of streaming fixed-accuracy range ANS sequence encoding and decoding:
when `2^{r+k} ≤ w₀` and every symbol occurring in `s` has positive frequency `0 < f a`, decoding
`s.length` symbols from `fixedRansEncodeSeq k r f w₀ s` recovers `(w₀, s)`. -/
@[simp]
theorem fixedRansDecodeSeq_fixedRansEncodeSeq {σ : ℕ} (k r : ℕ) (f : Fin σ → ℕ)
    (hf : ∑ b : Fin σ, f b = 2 ^ r) {w₀ : ℕ} (hw₀ : 2 ^ (r + k) ≤ w₀)
    {s : List (Fin σ)} (hs : ∀ a ∈ s, 0 < f a) :
    fixedRansDecodeSeq k r f hf s.length (fixedRansEncodeSeq k r f w₀ s) = (w₀, s) := by
  induction s using List.reverseRecOn with
  | nil => rfl
  | append_singleton t a ih =>
    simp only [List.length_append, List.length_singleton, fixedRansEncodeSeq_append,
      fixedRansEncodeSeq_cons, fixedRansEncodeSeq_nil, fixedRansDecodeSeq_succ]
    have hfa : 0 < f a := hs a (by simp)
    have hst : ∀ b ∈ t, 0 < f b := fun b hb ↦ hs b (List.mem_append_left [a] hb)
    have hwt : 2 ^ (r + k) ≤ fixedRansEncodeSeq k r f w₀ t :=
      two_pow_add_le_fixedRansEncodeSeq hf hw₀ hst
    rw [fixedRansPop_fixedRansPush hf hfa hwt, ih hst]

/-! ### Section 5: Degeneration to Basic Range ANS at `k = 0` -/

@[simp, grind =]
theorem fixedRansTopBits1_zero (w fa : ℕ) :
    fixedRansTopBits1 0 w fa = topBits1 w fa :=
  rfl

@[simp, grind =]
theorem fixedRansTopBits2_zero (w fa : ℕ) :
    fixedRansTopBits2 0 w fa = topBits2 w fa :=
  rfl

/-- At `k = 0`, `fixedRansExtractTopBits 0 w fa` degenerates to `extractTopBits w fa`. -/
@[simp, grind =]
theorem fixedRansExtractTopBits_zero (w fa : ℕ) :
    fixedRansExtractTopBits 0 w fa = extractTopBits w fa := by
  rw [fixedRansExtractTopBits_def, extractTopBits_def,
    fixedRansTopBits1_zero, fixedRansTopBits2_zero, pow_zero, mul_one]

/-- At `k = 0`, `fixedRansBitShift 0 w fa` degenerates to `bitShift w fa`. -/
@[simp, grind =]
theorem fixedRansBitShift_zero (w fa : ℕ) :
    fixedRansBitShift 0 w fa = bitShift w fa := by
  rw [fixedRansBitShift_def, bitShift_def, fixedRansExtractTopBits_zero]

/-- When `f a ≤ x < 2 · f a` (the `k = 0` top-bit range), `fixedRansEncodeTop r f a x` coincides
with `basicRansEncodeTop r f a x`. -/
theorem fixedRansEncodeTop_eq_basicRansEncodeTop {σ : ℕ} (r : ℕ) (f : Fin σ → ℕ)
    (a : Fin σ) {x : ℕ} (hx1 : f a ≤ x) (hx2 : x < 2 * f a) :
    fixedRansEncodeTop r f a x = basicRansEncodeTop r f a x := by
  have hfa : 0 < f a := by omega
  have hq : x / f a = 1 := by
    apply le_antisymm
    · exact Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul hfa).mpr (by omega))
    · exact Nat.div_pos hx1 hfa
  rw [fixedRansEncodeTop_def, basicRansEncodeTop_def, hq, one_mul]

/-- When `2^r ≤ x' < 2^{r+1}` (the `k = 0` encoded top-bit range), `fixedRansDecodeTop r f hf x'`
coincides with `basicRansDecodeTop r f hf x'`. -/
theorem fixedRansDecodeTop_eq_basicRansDecodeTop {σ : ℕ} (r : ℕ) (f : Fin σ → ℕ)
    (hf : ∑ b : Fin σ, f b = 2 ^ r) {x' : ℕ} (hx1 : 2 ^ r ≤ x') (hx2 : x' < 2 ^ (r + 1)) :
    fixedRansDecodeTop r f hf x' = basicRansDecodeTop r f hf x' := by
  have hq : x' / 2 ^ r = 1 := by
    apply le_antisymm
    · exact Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul (Nat.two_pow_pos r)).mpr
        (by rw [← pow_succ']; exact hx2))
    · exact Nat.div_pos hx1 (Nat.two_pow_pos r)
  set z := x' % 2 ^ r
  have hz : z < ∑ b : Fin σ, f b := hf.symm ▸ Nat.mod_lt x' (Nat.two_pow_pos r)
  set a := findSymbol f z hz
  have hca : cumFreq f a ≤ z := cumFreq_findSymbol_le f z hz
  have hca_lt : z < cumFreq f a + f a := lt_cumFreq_add_freq_findSymbol f z hz
  set x := f a + (z - cumFreq f a)
  have hx_ge : f a ≤ x := Nat.le_add_right _ _
  have hx_lt : x < 2 * f a := by omega
  have hmod_x : x % f a = z - cumFreq f a := by
    dsimp only [x]
    rw [Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
  have hdiv_mod : x' = 2 ^ r + z := by
    have h := Nat.div_add_mod x' (2 ^ r)
    rw [hq, mul_one] at h
    exact h.symm
  have henc : basicRansEncodeTop r f a x = x' := by
    rw [basicRansEncodeTop_def, hmod_x]
    omega
  conv_rhs => rw [← henc, basicRansDecodeTop_basicRansEncodeTop hf hx_ge hx_lt]
  unfold fixedRansDecodeTop
  dsimp only
  rw [hq, one_mul]
  change (f a + z - cumFreq f a, a) = (x, a)
  exact Prod.ext (by dsimp only [x]; omega) rfl

/-- At `k = 0`, `fixedRansPush 0 r f w a` degenerates to `basicRansPush r f w a` whenever
`0 < f a ≤ w`. -/
theorem fixedRansPush_zero {σ : ℕ} {r : ℕ} {f : Fin σ → ℕ} {w : ℕ} {a : Fin σ}
    (hfa : 0 < f a) (hfw : f a ≤ w) :
    fixedRansPush 0 r f w a = basicRansPush r f w a := by
  rw [fixedRansPush_def, basicRansPush_def, fixedRansExtractTopBits_zero,
    fixedRansBitShift_zero,
    fixedRansEncodeTop_eq_basicRansEncodeTop r f a
      (le_extractTopBits hfa hfw) (extractTopBits_lt_two_mul hfa hfw)]

/-- At `k = 0`, `fixedRansPop 0 r f hf w'` degenerates to `basicRansPop r f hf w'` whenever
`2^r ≤ w'`. -/
theorem fixedRansPop_zero {σ : ℕ} {r : ℕ} {f : Fin σ → ℕ}
    (hf : ∑ b : Fin σ, f b = 2 ^ r) {w' : ℕ} (hw' : 2 ^ r ≤ w') :
    fixedRansPop 0 r f hf w' = basicRansPop r f hf w' := by
  rw [fixedRansPop_def, basicRansPop_def]
  simp only [Nat.add_zero]
  set ℓ := Nat.log 2 w' - r
  have hw_pos : 0 < w' := lt_of_lt_of_le (Nat.two_pow_pos r) hw'
  have hlog : r ≤ Nat.log 2 w' :=
    (Nat.le_log_iff_pow_le (by decide) hw_pos.ne').mpr hw'
  have hx1 : 2 ^ r ≤ w' / 2 ^ ℓ := by
    rw [Nat.le_div_iff_mul_le (Nat.two_pow_pos ℓ), ← pow_add, Nat.add_sub_of_le hlog]
    exact Nat.pow_log_le_self 2 hw_pos.ne'
  have hx2 : w' / 2 ^ ℓ < 2 ^ (r + 1) := by
    rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos ℓ), ← pow_add,
      show r + 1 + ℓ = Nat.log 2 w' + 1 by omega]
    exact Nat.lt_pow_succ_log_self (by decide) w'
  rw [fixedRansDecodeTop_eq_basicRansDecodeTop r f hf hx1 hx2]

/-- At `k = 0`, sequence encoding `fixedRansEncodeSeq 0 r f w₀ s` coincides with
`basicRansEncodeSeq r f w₀ s` whenever `∑ b, f b = 2^r`, `2^r ≤ w₀`, and every symbol in `s` has
positive frequency. -/
theorem fixedRansEncodeSeq_zero {σ : ℕ} {r : ℕ} {f : Fin σ → ℕ}
    (hf : ∑ b : Fin σ, f b = 2 ^ r) {w₀ : ℕ} (hw₀ : 2 ^ r ≤ w₀)
    {s : List (Fin σ)} (hs : ∀ a ∈ s, 0 < f a) :
    fixedRansEncodeSeq 0 r f w₀ s = basicRansEncodeSeq r f w₀ s := by
  induction s generalizing w₀ with
  | nil => rfl
  | cons a t ih =>
    have hfa : 0 < f a := hs a List.mem_cons_self
    have hfar : f a ≤ 2 ^ r := by
      rw [← hf]
      exact Finset.single_le_sum (fun b _ ↦ Nat.zero_le (f b)) (Finset.mem_univ a)
    simp only [fixedRansEncodeSeq_cons, basicRansEncodeSeq_cons,
      fixedRansPush_zero hfa (hfar.trans hw₀)]
    exact ih (two_pow_le_basicRansPush r f w₀ a)
      (fun b hb ↦ hs b (List.mem_cons_of_mem a hb))

/-! ### Section 5, Theorem 4: Redundancy Analysis of Range ANS with Fixed Accuracy -/

/-- For `1 ≤ k`, the base-2 logarithm of `1 - 1 / 2^k` is bounded below by
`-log₂ e / (2^k - 1)`. -/
theorem neg_logb_exp_div_two_pow_sub_one_le {k : ℕ} (hk : 1 ≤ k) :
    -Real.logb 2 (Real.exp 1) / ((2 : ℝ) ^ k - 1) ≤ Real.logb 2 (1 - 1 / (2 : ℝ) ^ k) := by
  have h2k_gt : (1 : ℝ) < (2 : ℝ) ^ k :=
    one_lt_pow₀ (by norm_num : (1 : ℝ) < 2) (by omega)
  have hpos : (0 : ℝ) < 1 / (2 : ℝ) ^ k := by positivity
  have hlt1 : 1 / (2 : ℝ) ^ k < 1 := by
    rw [div_lt_iff₀ (by linarith)]
    linarith
  have hstep := neg_logb_exp_div_inv_sub_one_le_logb_one_sub hpos hlt1
  rw [one_div_one_div] at hstep
  exact hstep

/-- For `1 ≤ k` and `2^{r+k} ≤ x'`, `-log₂ e / (2^k - 1) ≤ log₂(1 - 2^r / x')`. -/
theorem neg_logb_exp_div_two_pow_sub_one_le_of_two_pow_add_le {r k x' : ℕ} (hk : 1 ≤ k)
    (hx' : 2 ^ (r + k) ≤ x') :
    -Real.logb 2 (Real.exp 1) / ((2 : ℝ) ^ k - 1) ≤
      Real.logb 2 (1 - (2 ^ r : ℝ) / (x' : ℝ)) := by
  have h2k_gt : (1 : ℝ) < (2 : ℝ) ^ k :=
    one_lt_pow₀ (by norm_num : (1 : ℝ) < 2) (by omega)
  have h2r_pos : (0 : ℝ) < (2 ^ r : ℝ) := by positivity
  have hx'_ge : (2 ^ r : ℝ) * (2 : ℝ) ^ k ≤ (x' : ℝ) := by
    have hcast : ((2 ^ (r + k) : ℕ) : ℝ) ≤ (x' : ℝ) := Nat.cast_le.mpr hx'
    push_cast [pow_add] at hcast
    exact hcast
  have hx'_pos : (0 : ℝ) < (x' : ℝ) := by nlinarith
  have hdiv_le : (2 ^ r : ℝ) / (x' : ℝ) ≤ 1 / (2 : ℝ) ^ k := by
    rw [div_le_div_iff₀ hx'_pos (by linarith)]
    linarith
  have hsub_pos : (0 : ℝ) < 1 - 1 / (2 : ℝ) ^ k := by
    rw [sub_pos, div_lt_iff₀ (by linarith)]
    linarith
  refine (neg_logb_exp_div_two_pow_sub_one_le hk).trans ?_
  apply Real.logb_le_logb_of_le (by norm_num) hsub_pos
  linarith

/-- Single-step top-bit logarithmic growth bound for fixed-accuracy range ANS: when `1 ≤ k`,
`0 < f a`, `∑ b, f b = 2^r`, and `f a · 2^k ≤ x`, the encoded top bits
`x' = fixedRansEncodeTop r f a x` satisfy
`log₂ x' - log₂ x ≤ log₂(2^r / f_a) + log₂ e / (2^k - 1)`. -/
theorem logb_two_fixedRansEncodeTop_sub_le {σ : ℕ} {k r : ℕ} {f : Fin σ → ℕ} {a : Fin σ}
    {x : ℕ} (hk : 1 ≤ k) (hfa : 0 < f a) (hf : ∑ b : Fin σ, f b = 2 ^ r)
    (hx1 : f a * 2 ^ k ≤ x) :
    Real.logb 2 (fixedRansEncodeTop r f a x : ℝ) - Real.logb 2 (x : ℝ) ≤
      Real.logb 2 ((2 ^ r : ℝ) / (f a : ℝ)) +
        Real.logb 2 (Real.exp 1) / ((2 : ℝ) ^ k - 1) := by
  set x' := fixedRansEncodeTop r f a x
  have hx'_ge : 2 ^ (r + k) ≤ x' := two_pow_add_le_fixedRansEncodeTop hfa hx1
  have hx'_lt : x' < (x / f a + 1) * 2 ^ r :=
    fixedRansEncodeTop_lt_div_add_one_mul_two_pow hfa hf x
  have h2k_gt : (1 : ℝ) < (2 : ℝ) ^ k :=
    one_lt_pow₀ (by norm_num : (1 : ℝ) < 2) (by omega)
  have h2r_pos : (0 : ℝ) < (2 ^ r : ℝ) := by positivity
  have hfa_pos : (0 : ℝ) < (f a : ℝ) := Nat.cast_pos.mpr hfa
  have hx_pos : (0 : ℝ) < (x : ℝ) :=
    Nat.cast_pos.mpr (lt_of_lt_of_le (Nat.mul_pos hfa (Nat.two_pow_pos k)) hx1)
  have hx'_r_ge : (2 ^ r : ℝ) * (2 : ℝ) ^ k ≤ (x' : ℝ) := by
    have hcast : ((2 ^ (r + k) : ℕ) : ℝ) ≤ (x' : ℝ) := Nat.cast_le.mpr hx'_ge
    push_cast [pow_add] at hcast
    exact hcast
  have hx'_pos : (0 : ℝ) < (x' : ℝ) := by nlinarith
  have h1_sub_pos : (0 : ℝ) < 1 - (2 ^ r : ℝ) / (x' : ℝ) := by
    rw [sub_pos, div_lt_iff₀ hx'_pos]
    nlinarith
  have hq_le : ((x / f a : ℕ) : ℝ) * (f a : ℝ) ≤ (x : ℝ) := by
    exact_mod_cast Nat.div_mul_le_self x (f a)
  have hx'_lt_r : (x' : ℝ) < (((x / f a : ℕ) : ℝ) + 1) * (2 ^ r : ℝ) := by
    exact_mod_cast hx'_lt
  have hprod_le_x :
      (x' : ℝ) * ((f a : ℝ) / (2 ^ r : ℝ)) * (1 - (2 ^ r : ℝ) / (x' : ℝ)) ≤ (x : ℝ) := by
    have hid :
        (x' : ℝ) * ((f a : ℝ) / (2 ^ r : ℝ)) * (1 - (2 ^ r : ℝ) / (x' : ℝ)) =
          ((x' : ℝ) - (2 ^ r : ℝ)) * ((f a : ℝ) / (2 ^ r : ℝ)) := by
      have hx'_ne : (x' : ℝ) ≠ 0 := hx'_pos.ne'
      field_simp
    rw [hid]
    have hstep1 : (x' : ℝ) - (2 ^ r : ℝ) < ((x / f a : ℕ) : ℝ) * (2 ^ r : ℝ) := by linarith
    have hstep2 :
        ((x' : ℝ) - (2 ^ r : ℝ)) * ((f a : ℝ) / (2 ^ r : ℝ)) <
          (((x / f a : ℕ) : ℝ) * (2 ^ r : ℝ)) * ((f a : ℝ) / (2 ^ r : ℝ)) :=
      mul_lt_mul_of_pos_right hstep1 (div_pos hfa_pos h2r_pos)
    have hstep3 :
        (((x / f a : ℕ) : ℝ) * (2 ^ r : ℝ)) * ((f a : ℝ) / (2 ^ r : ℝ)) =
          ((x / f a : ℕ) : ℝ) * (f a : ℝ) := by
      field_simp
    linarith
  have hlog_x :
      Real.logb 2 (x' : ℝ) + Real.logb 2 ((f a : ℝ) / (2 ^ r : ℝ)) +
          Real.logb 2 (1 - (2 ^ r : ℝ) / (x' : ℝ)) ≤
        Real.logb 2 (x : ℝ) := by
    have hmul_pos1 : (0 : ℝ) < (x' : ℝ) * ((f a : ℝ) / (2 ^ r : ℝ)) :=
      mul_pos hx'_pos (div_pos hfa_pos h2r_pos)
    rw [← Real.logb_mul hx'_pos.ne' (div_pos hfa_pos h2r_pos).ne',
      ← Real.logb_mul hmul_pos1.ne' h1_sub_pos.ne']
    exact Real.logb_le_logb_of_le (by norm_num) (mul_pos hmul_pos1 h1_sub_pos) hprod_le_x
  have hlog_ratio :
      Real.logb 2 ((f a : ℝ) / (2 ^ r : ℝ)) = -Real.logb 2 ((2 ^ r : ℝ) / (f a : ℝ)) := by
    rw [← Real.logb_inv, inv_div]
  have hlog_one_sub := neg_logb_exp_div_two_pow_sub_one_le_of_two_pow_add_le hk hx'_ge
  rw [neg_div] at hlog_one_sub
  linarith

/-- Single-step state logarithmic growth bound for `fixedRansPush`: when `1 ≤ k`, `0 < f a`,
`∑ b, f b = 2^r`, and `2^{r+k} ≤ w`, pushing symbol `a` increases `log₂ w` by at most
`log₂(2^r / f_a) + log₂ e / (2^k - 1)`. -/
theorem logb_two_fixedRansPush_sub_le {σ : ℕ} {k r : ℕ} {f : Fin σ → ℕ} {w : ℕ} {a : Fin σ}
    (hk : 1 ≤ k) (hfa : 0 < f a) (hf : ∑ b : Fin σ, f b = 2 ^ r) (hw : 2 ^ (r + k) ≤ w) :
    Real.logb 2 (fixedRansPush k r f w a : ℝ) - Real.logb 2 (w : ℝ) ≤
      Real.logb 2 ((2 ^ r : ℝ) / (f a : ℝ)) +
        Real.logb 2 (Real.exp 1) / ((2 : ℝ) ^ k - 1) := by
  have hfar : f a ≤ 2 ^ r := by
    rw [← hf]
    exact Finset.single_le_sum (fun b _ ↦ Nat.zero_le (f b)) (Finset.mem_univ a)
  have hfw : f a * 2 ^ k ≤ w := (freq_mul_two_pow_le_two_pow_add hf a).trans hw
  set x := fixedRansExtractTopBits k w (f a)
  set ℓ := fixedRansBitShift k w (f a)
  set x' := fixedRansEncodeTop r f a x
  have hx1 : f a * 2 ^ k ≤ x := mul_two_pow_le_fixedRansExtractTopBits hfa hfw
  have hx_pos : 0 < x := lt_of_lt_of_le (Nat.mul_pos hfa (Nat.two_pow_pos k)) hx1
  have hxx' : x ≤ x' := le_fixedRansEncodeTop hfar x
  have hdecomp : x * 2 ^ ℓ + w % 2 ^ ℓ = w :=
    fixedRansExtractTopBits_mul_two_pow_fixedRansBitShift_add_mod hfa hfw
  have hpush_eq : fixedRansPush k r f w a = x' * 2 ^ ℓ + w % 2 ^ ℓ := rfl
  have hstep1 := logb_two_mul_pow_add_sub_le (ℓ := ℓ) (Δ := w % 2 ^ ℓ) hx_pos hxx'
  rw [← hpush_eq, hdecomp] at hstep1
  have hstep2 := logb_two_fixedRansEncodeTop_sub_le hk hfa hf hx1
  exact hstep1.trans hstep2

/-- Upper bound on the final state bit-size of rANS with fixed accuracy `k ≥ 1` for a sequence
`s : List (Fin σ)` of length `2^r` starting from initial state `w₀ = 2^{r+k}`:
`log₂ w_n ≤ ∑_a f_a log₂(2^r / f_a) + 2^r log₂ e / (2^k - 1) + r + k`. -/
theorem fixedRansEncodeSeq_logb_le {σ : ℕ} {k r : ℕ} (hk : 1 ≤ k) (s : List (Fin σ))
    (hs : s.length = 2 ^ r) :
    Real.logb 2 (fixedRansEncodeSeq k r (seqFreq s) (2 ^ (r + k)) s : ℝ) ≤
      entropyFormula (2 ^ r) (seqFreq s) +
        (2 ^ r : ℝ) * Real.logb 2 (Real.exp 1) / ((2 : ℝ) ^ k - 1) +
        (r : ℝ) + (k : ℝ) := by
  set f := seqFreq s
  have hf : ∑ b : Fin σ, f b = 2 ^ r := (sum_seqFreq_eq_length s).trans hs
  let B : Fin σ → ℝ := fun a ↦
    Real.logb 2 ((2 ^ r : ℝ) / (f a : ℝ)) +
      Real.logb 2 (Real.exp 1) / ((2 : ℝ) ^ k - 1)
  have htele :=
    logb_two_foldl_le_sum_seqFreq_mul_add (fixedRansPush k r f) (2 ^ (r + k)) (2 ^ (r + k))
      B s le_rfl (Nat.two_pow_pos (r + k))
      (fun w a hw ha ↦
        two_pow_add_le_fixedRansPush (List.count_pos_iff.mpr ha) hf hw)
      (fun w a hw ha ↦
        logb_two_fixedRansPush_sub_le hk (List.count_pos_iff.mpr ha) hf hw)
  have hsum :
      ∑ a : Fin σ, (f a : ℝ) * B a =
        entropyFormula (2 ^ r) f +
          (2 ^ r : ℝ) * Real.logb 2 (Real.exp 1) / ((2 : ℝ) ^ k - 1) := by
    simp only [B, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul]
    have hsum_f : ∑ a : Fin σ, (f a : ℝ) = (2 ^ r : ℝ) := by
      exact_mod_cast hf
    rw [hsum_f, mul_div_assoc, entropyFormula_def]
    push_cast
    rfl
  have hlog2 : Real.logb 2 2 = 1 := by
    unfold Real.logb
    exact div_self (Real.log_pos (by norm_num)).ne'
  have hlog_w0 : Real.logb 2 ((2 ^ (r + k) : ℕ) : ℝ) = (r : ℝ) + (k : ℝ) := by
    push_cast
    rw [Real.logb_pow, hlog2]
    push_cast
    ring
  unfold fixedRansEncodeSeq
  linarith

/-- Subtracted form of the fixed-accuracy rANS bit-size upper bound: subtracting the `k` initial
accuracy bits gives `log₂ w_n - k ≤ ∑_a f_a log₂(2^r / f_a) + 2^r log₂ e / (2^k - 1) + r`. -/
theorem fixedRansEncodeSeq_logb_sub_le {σ : ℕ} {k r : ℕ} (hk : 1 ≤ k) (s : List (Fin σ))
    (hs : s.length = 2 ^ r) :
    Real.logb 2 (fixedRansEncodeSeq k r (seqFreq s) (2 ^ (r + k)) s : ℝ) - (k : ℝ) ≤
      entropyFormula (2 ^ r) (seqFreq s) +
        (2 ^ r : ℝ) * Real.logb 2 (Real.exp 1) / ((2 : ℝ) ^ k - 1) + (r : ℝ) := by
  have h := fixedRansEncodeSeq_logb_le hk s hs
  linarith

/-- Encoding redundancy bound for fixed-accuracy range ANS (`k ≥ 1`) starting from
`w₀ = 2^{r+k}`: the redundancy relative to `entropyFormula (2^r) (seqFreq s)` is at most
`2^r log₂ e / (2^k - 1) + r + k`. -/
theorem fixedRansEncodeSeq_redundancy_le {σ : ℕ} {k r : ℕ} (hk : 1 ≤ k) (s : List (Fin σ))
    (hs : s.length = 2 ^ r) :
    redundancy (Real.logb 2 (fixedRansEncodeSeq k r (seqFreq s) (2 ^ (r + k)) s : ℝ))
        (2 ^ r) (seqFreq s) ≤
      (2 ^ r : ℝ) * Real.logb 2 (Real.exp 1) / ((2 : ℝ) ^ k - 1) +
        (r : ℝ) + (k : ℝ) := by
  rw [redundancy_def]
  have h := fixedRansEncodeSeq_logb_le hk s hs
  linarith

/-- Elementary upper bound `log₂ e ≤ 2` (equivalently `1 / 2 ≤ ln 2`), used to evaluate the
concrete example showing why the `+ k` term from `log₂ w₀ = r + k` is necessary. -/
theorem logb_two_exp_one_le_two :
    Real.logb 2 (Real.exp 1) ≤ 2 := by
  have h1 : Real.log ((2 : ℝ)⁻¹) ≤ (2 : ℝ)⁻¹ - 1 :=
    Real.log_le_sub_one_of_pos (by norm_num)
  rw [Real.log_inv] at h1
  have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith
  rw [Real.logb, Real.log_exp, div_le_iff₀ (by linarith)]
  linarith

/-- Intended-domain example showing why the `+ k` term (included in Theorem 4 and the abstract of
`arXiv:2201.02514v4`, though omitted in one summary sentence in Section 1) is necessary: for
`r = 1` (`n = 2`), `k = 3`, `σ = 2`, and `s = [0, 1]`, the sequence has length `2^1` with all
symbol frequencies positive, `fixedRansEncodeSeq 3 1 (seqFreq s) (2^(1+3)) s = 68`, and
`entropyFormula (2^1) (seqFreq s) + 2^1 log₂ e / (2^3 - 1) + 1 < log₂ 68`. -/
theorem fixedRans_uncorrected_bound_counterexample :
    let s : List (Fin 2) := [0, 1]
    let f := seqFreq s
    s.length = 2 ^ 1 ∧
      (∀ a : Fin 2, 0 < f a) ∧
      fixedRansEncodeSeq 3 1 f (2 ^ (1 + 3)) s = 68 ∧
      entropyFormula (2 ^ 1) f +
          (2 ^ 1 : ℝ) * Real.logb 2 (Real.exp 1) / ((2 : ℝ) ^ 3 - 1) + (1 : ℝ) <
        Real.logb 2 (fixedRansEncodeSeq 3 1 f (2 ^ (1 + 3)) s : ℝ) := by
  dsimp only
  refine ⟨by decide, by decide, by decide, ?_⟩
  have hseq :
      fixedRansEncodeSeq 3 1 (seqFreq ([0, 1] : List (Fin 2))) (2 ^ (1 + 3)) [0, 1] = 68 := by
    decide
  rw [hseq]
  have hlog2 : Real.logb 2 2 = 1 := by
    unfold Real.logb
    exact div_self (Real.log_pos (by norm_num)).ne'
  have hf0 : seqFreq ([0, 1] : List (Fin 2)) 0 = 1 := by decide
  have hf1 : seqFreq ([0, 1] : List (Fin 2)) 1 = 1 := by decide
  have hent : entropyFormula (2 ^ 1) (seqFreq ([0, 1] : List (Fin 2))) = 2 := by
    rw [entropyFormula_def, Fin.sum_univ_two, hf0, hf1]
    push_cast
    rw [div_one, hlog2]
    norm_num
  have hlog68 : (6 : ℝ) ≤ Real.logb 2 (68 : ℝ) := by
    have h64 : (6 : ℝ) = Real.logb 2 ((2 : ℝ) ^ (6 : ℕ)) := by
      rw [Real.logb_pow, hlog2]
      norm_num
    rw [h64]
    apply Real.logb_le_logb_of_le (by norm_num) (by norm_num)
    norm_num
  have hexp := logb_two_exp_one_le_two
  rw [hent]
  linarith

/-! ### Section 5, Theorem 4: General Initial-State and Ceiling Bit-Length Bounds -/

/-- General initial-state and approximate-frequency upper bound for fixed-accuracy range ANS
(`k ≥ 1`): for any `w₀ ≥ 2^{r+k}` and frequencies `fHat` summing to `2^r` with `0 < fHat a`
for every `a ∈ s`, `log₂(fixedRansEncodeSeq k r fHat w₀ s)` is at most
`∑_a f_a log₂(2^r / f̂_a) + m log₂ e / (2^k - 1) + log₂ w₀`. -/
theorem fixedRansEncodeSeq_approx_logb_le_of_le {σ : ℕ} {k r : ℕ} (hk : 1 ≤ k)
    {fHat : Fin σ → ℕ} (hfHat : ∑ b : Fin σ, fHat b = 2 ^ r) {w₀ : ℕ}
    (hw₀ : 2 ^ (r + k) ≤ w₀) {s : List (Fin σ)} (hs : ∀ a ∈ s, 0 < fHat a) :
    Real.logb 2 (fixedRansEncodeSeq k r fHat w₀ s : ℝ) ≤
      (∑ a : Fin σ, (seqFreq s a : ℝ) * Real.logb 2 ((2 ^ r : ℝ) / (fHat a : ℝ))) +
        (s.length : ℝ) * Real.logb 2 (Real.exp 1) / ((2 : ℝ) ^ k - 1) +
        Real.logb 2 (w₀ : ℝ) := by
  let B : Fin σ → ℝ := fun a ↦
    Real.logb 2 ((2 ^ r : ℝ) / (fHat a : ℝ)) +
      Real.logb 2 (Real.exp 1) / ((2 : ℝ) ^ k - 1)
  have htele :=
    logb_two_foldl_le_sum_seqFreq_mul_add (fixedRansPush k r fHat) w₀ (2 ^ (r + k))
      B s hw₀ (Nat.two_pow_pos (r + k))
      (fun w a hw ha ↦ two_pow_add_le_fixedRansPush (hs a ha) hfHat hw)
      (fun w a hw ha ↦ logb_two_fixedRansPush_sub_le hk (hs a ha) hfHat hw)
  have hsum_freq : (∑ a : Fin σ, (seqFreq s a : ℝ)) = (s.length : ℝ) := by
    exact_mod_cast sum_seqFreq_eq_length s
  have hsum_B :
      ∑ a : Fin σ, (seqFreq s a : ℝ) * B a =
        (∑ a : Fin σ, (seqFreq s a : ℝ) * Real.logb 2 ((2 ^ r : ℝ) / (fHat a : ℝ))) +
          (s.length : ℝ) * Real.logb 2 (Real.exp 1) / ((2 : ℝ) ^ k - 1) := by
    simp only [B, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hsum_freq, mul_div_assoc]
  rw [← fixedRansEncodeSeq_def] at htele
  linarith

/-- General initial-state bit-size upper bound for fixed-accuracy range ANS (`k ≥ 1`): for a
sequence `s` of length `2^r` and any initial state `w₀ ≥ 2^{r+k}`,
`log₂ w_n ≤ ∑_a f_a log₂(2^r / f_a) + 2^r log₂ e / (2^k - 1) + log₂ w₀`. -/
theorem fixedRansEncodeSeq_logb_le_of_le {σ : ℕ} {k r : ℕ} (hk : 1 ≤ k) (s : List (Fin σ))
    (hs : s.length = 2 ^ r) {w₀ : ℕ} (hw₀ : 2 ^ (r + k) ≤ w₀) :
    Real.logb 2 (fixedRansEncodeSeq k r (seqFreq s) w₀ s : ℝ) ≤
      entropyFormula (2 ^ r) (seqFreq s) +
        (2 ^ r : ℝ) * Real.logb 2 (Real.exp 1) / ((2 : ℝ) ^ k - 1) +
        Real.logb 2 (w₀ : ℝ) := by
  have hf : ∑ b : Fin σ, seqFreq s b = 2 ^ r := (sum_seqFreq_eq_length s).trans hs
  have hstep :=
    fixedRansEncodeSeq_approx_logb_le_of_le hk hf hw₀ (fun a ha ↦ seqFreq_pos_of_mem ha)
  have hent :
      entropyFormula (2 ^ r) (seqFreq s) =
        ∑ a : Fin σ, (seqFreq s a : ℝ) * Real.logb 2 ((2 ^ r : ℝ) / (seqFreq s a : ℝ)) := by
    rw [entropyFormula_def]
    push_cast
    rfl
  rw [← hent, hs] at hstep
  push_cast at hstep ⊢
  exact hstep

/-- General initial-state encoding redundancy bound for fixed-accuracy range ANS (`k ≥ 1`)
starting from `w₀ ≥ 2^{r+k}`: the redundancy relative to `entropyFormula (2^r) (seqFreq s)` is at
most `2^r log₂ e / (2^k - 1) + log₂ w₀`. -/
theorem fixedRansEncodeSeq_redundancy_le_of_le {σ : ℕ} {k r : ℕ} (hk : 1 ≤ k)
    (s : List (Fin σ)) (hs : s.length = 2 ^ r) {w₀ : ℕ} (hw₀ : 2 ^ (r + k) ≤ w₀) :
    redundancy (Real.logb 2 (fixedRansEncodeSeq k r (seqFreq s) w₀ s : ℝ))
        (2 ^ r) (seqFreq s) ≤
      (2 ^ r : ℝ) * Real.logb 2 (Real.exp 1) / ((2 : ℝ) ^ k - 1) +
        Real.logb 2 (w₀ : ℝ) := by
  rw [redundancy_def]
  have h := fixedRansEncodeSeq_logb_le_of_le hk s hs hw₀
  linarith

/-- Ceiling bit-length upper bound for fixed-accuracy range ANS (`k ≥ 1`) starting from any
initial state `w₀ ≥ 2^{r+k}`:
`⌈log₂ w_n⌉ < ∑_a f_a log₂(2^r / f_a) + 2^r log₂ e / (2^k - 1) + log₂ w₀ + 1`. -/
theorem ceil_logb_two_fixedRansEncodeSeq_lt_of_le {σ : ℕ} {k r : ℕ} (hk : 1 ≤ k)
    (s : List (Fin σ)) (hs : s.length = 2 ^ r) {w₀ : ℕ} (hw₀ : 2 ^ (r + k) ≤ w₀) :
    (Nat.ceil (Real.logb 2 (fixedRansEncodeSeq k r (seqFreq s) w₀ s : ℝ)) : ℝ) <
      entropyFormula (2 ^ r) (seqFreq s) +
        (2 ^ r : ℝ) * Real.logb 2 (Real.exp 1) / ((2 : ℝ) ^ k - 1) +
        Real.logb 2 (w₀ : ℝ) + 1 := by
  have hf : ∑ b : Fin σ, seqFreq s b = 2 ^ r := (sum_seqFreq_eq_length s).trans hs
  have hw_ge : 2 ^ (r + k) ≤ fixedRansEncodeSeq k r (seqFreq s) w₀ s :=
    two_pow_add_le_fixedRansEncodeSeq hf hw₀ (fun a ha ↦ seqFreq_pos_of_mem ha)
  have hw_pos : 1 ≤ fixedRansEncodeSeq k r (seqFreq s) w₀ s :=
    le_trans (Nat.two_pow_pos (r + k)) hw_ge
  have hceil := ceil_logb_two_lt_logb_two_add_one hw_pos
  have hlog := fixedRansEncodeSeq_logb_le_of_le hk s hs hw₀
  linarith

/-- Ceiling bit-length upper bound for fixed-accuracy range ANS (`k ≥ 1`) starting from the
canonical initial state `w₀ = 2^{r+k}`:
`⌈log₂ w_n⌉ < ∑_a f_a log₂(2^r / f_a) + 2^r log₂ e / (2^k - 1) + r + k + 1`. -/
theorem ceil_logb_two_fixedRansEncodeSeq_lt {σ : ℕ} {k r : ℕ} (hk : 1 ≤ k)
    (s : List (Fin σ)) (hs : s.length = 2 ^ r) :
    (Nat.ceil (Real.logb 2 (fixedRansEncodeSeq k r (seqFreq s) (2 ^ (r + k)) s : ℝ)) : ℝ) <
      entropyFormula (2 ^ r) (seqFreq s) +
        (2 ^ r : ℝ) * Real.logb 2 (Real.exp 1) / ((2 : ℝ) ^ k - 1) +
        (r : ℝ) + (k : ℝ) + 1 := by
  have hceil := ceil_logb_two_fixedRansEncodeSeq_lt_of_le hk s hs (le_refl (2 ^ (r + k)))
  rw [logb_two_two_pow] at hceil
  push_cast at hceil
  linarith

end Papers.arxiv_2201_02514
