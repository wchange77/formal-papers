module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Dmitry Kosolobov, "Efficiency of ANS Entropy Encoders", arXiv:2201.02514 (v4),
https://arxiv.org/abs/2201.02514. Original paper copyright (c) 2022 Dmitry Kosolobov, licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original author is implied. See README.md. -/

public import Papers.arxiv_2201_02514.Defs

/-!
# Basic Range ANS (rANS)

This module formalizes Section 3.1 ("Preliminary ANS", `\label{sec:rans}`) of Dmitry Kosolobov's
paper *"Efficiency of ANS Entropy Encoders"* (`arXiv:2201.02514v4`).

Given an alphabet `[0..σ)` represented by `Fin σ`, precision `r : ℕ` with block size `n = 2^r`, and
frequencies `f : Fin σ → ℕ` summing to `2^r`, we formalize:
* the top-bit extraction functions `topBits1` (`x₁`), `topBits2` (`x₂`), `extractTopBits` (`x`),
  and preserved low-bit count `bitShift` (`ℓ`), together with the bounds `f_a ≤ x < 2 f_a` and
  concrete Figure 3 (`\label{fig:cases}`) examples (`fig3LeftW`, `fig3RightW`);
* top-bit encoding `basicRansEncodeTop` (Equation `(3)`, `\label{eq:encode}`) and decoding
  `basicRansDecodeTop` (Equation `(4)`, `\label{eq:decode}`);
* streaming operations `basicRansPush` and `basicRansPop` with round-trip invertibility
  `basicRansPop_basicRansPush`;
* sequence encoding `basicRansEncodeSeq` and decoding `basicRansDecodeSeq` with round-trip
  correctness `basicRansDecodeSeq_basicRansEncodeSeq`;
* the Section 3.1 `O(n)` bit-size upper bound `basicRansEncodeSeq_logb_le` (bounded by
  `entropyFormula (2^r) (seqFreq s) + 2^r + r`) and its general-frequency variant
  `basicRansEncodeSeq_approx_logb_le_of_le`;
* the concrete 4-letter distribution `fig2Freq` from Figure 2 (`\label{fig:distribution}`).

## Main declarations

* `Papers.arxiv_2201_02514.topBits1`, `Papers.arxiv_2201_02514.topBits2`,
  `Papers.arxiv_2201_02514.extractTopBits`, `Papers.arxiv_2201_02514.bitShift`
* `Papers.arxiv_2201_02514.basicRansEncodeTop`,
  `Papers.arxiv_2201_02514.basicRansDecodeTop`,
  `Papers.arxiv_2201_02514.basicRansPush`, `Papers.arxiv_2201_02514.basicRansPop`,
  `Papers.arxiv_2201_02514.basicRansPop_basicRansPush`
* `Papers.arxiv_2201_02514.basicRansEncodeSeq`,
  `Papers.arxiv_2201_02514.basicRansDecodeSeq`,
  `Papers.arxiv_2201_02514.basicRansDecodeSeq_basicRansEncodeSeq`
* `Papers.arxiv_2201_02514.logb_two_basicRansEncodeTop_sub_le`,
  `Papers.arxiv_2201_02514.logb_two_basicRansPush_sub_le`,
  `Papers.arxiv_2201_02514.basicRansEncodeSeq_approx_logb_le_of_le`,
  `Papers.arxiv_2201_02514.basicRansEncodeSeq_logb_le`
* `Papers.arxiv_2201_02514.fig2Freq`, `Papers.arxiv_2201_02514.sum_fig2Freq`,
  `Papers.arxiv_2201_02514.fig3LeftW`, `Papers.arxiv_2201_02514.fig3RightW`

## Source correspondence

* Section 3.1 (`\label{sec:rans}`), Figure 2 (`\label{fig:distribution}`):
  `Papers.arxiv_2201_02514.fig2Freq`, `Papers.arxiv_2201_02514.sum_fig2Freq`
* Section 3.1 (`\label{sec:rans}`), top-bit selection `x_1, x_2, x` and Figure 3
  (`\label{fig:cases}`):
  `Papers.arxiv_2201_02514.topBits1`, `Papers.arxiv_2201_02514.topBits2`,
  `Papers.arxiv_2201_02514.extractTopBits`, `Papers.arxiv_2201_02514.bitShift`,
  `Papers.arxiv_2201_02514.le_extractTopBits`,
  `Papers.arxiv_2201_02514.extractTopBits_lt_two_mul`,
  `Papers.arxiv_2201_02514.fig3LeftW`, `Papers.arxiv_2201_02514.fig3RightW`
* Section 3.1, Equation `(3)` (`\label{eq:encode}`):
  `Papers.arxiv_2201_02514.basicRansEncodeTop`,
  `Papers.arxiv_2201_02514.basicRansPush`
* Section 3.1, Equation `(4)` (`\label{eq:decode}`):
  `Papers.arxiv_2201_02514.basicRansDecodeTop`,
  `Papers.arxiv_2201_02514.basicRansPop`,
  `Papers.arxiv_2201_02514.basicRansPop_basicRansPush`
* Section 3.1, basic rANS `O(n)` bit-size bound:
  `Papers.arxiv_2201_02514.basicRansEncodeSeq_logb_le`,
  `Papers.arxiv_2201_02514.basicRansEncodeSeq_redundancy_le`
-/

public section

open scoped BigOperators

namespace Papers.arxiv_2201_02514

/-! ### Section 3.1: Basic Range ANS Top-Bit Extraction and Bit Shifts -/

/-- The candidate value `x₁ = ⌊w / 2^{⌊log₂ w⌋ - ⌊log₂ f_a⌋}⌋` stored in the highest
`⌊log₂ f_a⌋ + 1` bits of `w` (Section 3.1). -/
@[expose] def topBits1 (w fa : ℕ) : ℕ :=
  w / 2 ^ (Nat.log 2 w - Nat.log 2 fa)

theorem topBits1_def (w fa : ℕ) :
    topBits1 w fa = w / 2 ^ (Nat.log 2 w - Nat.log 2 fa) :=
  rfl

/-- The candidate value `x₂ = ⌊w / 2^{⌊log₂ w⌋ - ⌊log₂ f_a⌋ - 1}⌋` stored in the highest
`⌊log₂ f_a⌋ + 2` bits of `w` (Section 3.1). -/
@[expose] def topBits2 (w fa : ℕ) : ℕ :=
  w / 2 ^ (Nat.log 2 w - Nat.log 2 fa - 1)

theorem topBits2_def (w fa : ℕ) :
    topBits2 w fa = w / 2 ^ (Nat.log 2 w - Nat.log 2 fa - 1) :=
  rfl

/-- The extracted top bits `x` of `w` for frequency `fa`: `x = x₁` if `x₁ ≥ fa`, and `x = x₂`
otherwise (Section 3.1). -/
@[expose] def extractTopBits (w fa : ℕ) : ℕ :=
  if fa ≤ topBits1 w fa then topBits1 w fa else topBits2 w fa

theorem extractTopBits_def (w fa : ℕ) :
    extractTopBits w fa = if fa ≤ topBits1 w fa then topBits1 w fa else topBits2 w fa :=
  rfl

/-- The number of preserved low bits `ℓ = ⌊log₂ w⌋ - ⌊log₂ x⌋` of `w` when replacing its top bits
`x = extractTopBits w fa` (Section 3.1 and Section 5). -/
@[expose] def bitShift (w fa : ℕ) : ℕ :=
  Nat.log 2 w - Nat.log 2 (extractTopBits w fa)

theorem bitShift_def (w fa : ℕ) :
    bitShift w fa = Nat.log 2 w - Nat.log 2 (extractTopBits w fa) :=
  rfl

/-- For `0 < fa ≤ w`, the candidate `x₁ = topBits1 w fa` satisfies `2^{⌊log₂ f_a⌋} ≤ x₁`
(Section 3.1). -/
theorem two_pow_log_le_topBits1 {w fa : ℕ} (hfa : 0 < fa) (hfw : fa ≤ w) :
    2 ^ Nat.log 2 fa ≤ topBits1 w fa := by
  unfold topBits1
  have hw : 0 < w := lt_of_lt_of_le hfa hfw
  have hlog : Nat.log 2 fa ≤ Nat.log 2 w := Nat.log_mono_right hfw
  rw [Nat.le_div_iff_mul_le (Nat.two_pow_pos _), ← pow_add, Nat.add_sub_of_le hlog]
  exact Nat.pow_log_le_self 2 hw.ne'

/-- For `fa ≤ w`, the candidate `x₁ = topBits1 w fa` satisfies `x₁ < 2^{⌊log₂ f_a⌋ + 1}`. -/
theorem topBits1_lt_two_pow_log_succ {w fa : ℕ} (hfw : fa ≤ w) :
    topBits1 w fa < 2 ^ (Nat.log 2 fa + 1) := by
  unfold topBits1
  have hlog : Nat.log 2 fa ≤ Nat.log 2 w := Nat.log_mono_right hfw
  rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), ← pow_add,
    show Nat.log 2 fa + 1 + (Nat.log 2 w - Nat.log 2 fa) = Nat.log 2 w + 1 by omega]
  exact Nat.lt_pow_succ_log_self (by decide) w

/-- For `0 < fa ≤ w`, the candidate `x₁ = topBits1 w fa` satisfies `x₁ < 2 · f_a` (Section 3.1). -/
theorem topBits1_lt_two_mul {w fa : ℕ} (hfa : 0 < fa) (hfw : fa ≤ w) :
    topBits1 w fa < 2 * fa := by
  have h1 := topBits1_lt_two_pow_log_succ hfw
  have h2 : 2 ^ Nat.log 2 fa ≤ fa := Nat.pow_log_le_self 2 hfa.ne'
  rw [pow_succ'] at h1
  omega

/-- For `0 < fa ≤ w`, the base-2 logarithm of `topBits1 w fa` is `⌊log₂ f_a⌋`. -/
theorem log_topBits1_eq {w fa : ℕ} (hfa : 0 < fa) (hfw : fa ≤ w) :
    Nat.log 2 (topBits1 w fa) = Nat.log 2 fa := by
  apply le_antisymm
  · exact Nat.le_of_lt_succ ((Nat.log_lt_iff_lt_pow (by decide)
      (lt_of_lt_of_le (Nat.two_pow_pos _) (two_pow_log_le_topBits1 hfa hfw)).ne').mpr
      (topBits1_lt_two_pow_log_succ hfw))
  · exact (Nat.le_log_iff_pow_le (by decide)
      (lt_of_lt_of_le (Nat.two_pow_pos _) (two_pow_log_le_topBits1 hfa hfw)).ne').mpr
      (two_pow_log_le_topBits1 hfa hfw)

/-- The candidate `x₂ = topBits2 w fa` satisfies `x₂ ≤ 2 · x₁ + 1` (Section 3.1). -/
theorem topBits2_le_two_mul_topBits1_add_one (w fa : ℕ) :
    topBits2 w fa ≤ 2 * topBits1 w fa + 1 := by
  unfold topBits1 topBits2
  rcases Nat.eq_zero_or_pos (Nat.log 2 w - Nat.log 2 fa) with h0 | hpos
  · simp [h0]
    omega
  · have hpow : 2 ^ (Nat.log 2 w - Nat.log 2 fa) =
        2 ^ (Nat.log 2 w - Nat.log 2 fa - 1) * 2 := by
      rw [← pow_succ, Nat.sub_add_cancel hpos]
    rw [hpow, ← Nat.div_div_eq_div_mul]
    omega

/-- When `topBits1 w fa < fa` and `fa ≤ w`, we have `⌊log₂ f_a⌋ < ⌊log₂ w⌋`. -/
theorem log_lt_log_of_topBits1_lt {w fa : ℕ} (hfw : fa ≤ w) (hlt : topBits1 w fa < fa) :
    Nat.log 2 fa < Nat.log 2 w := by
  have hle : Nat.log 2 fa ≤ Nat.log 2 w := Nat.log_mono_right hfw
  by_contra hnot
  have heq : Nat.log 2 w = Nat.log 2 fa := by omega
  unfold topBits1 at hlt
  simp [heq] at hlt
  omega

/-- When `topBits1 w fa < fa` and `0 < fa ≤ w`, `2^{⌊log₂ f_a⌋ + 1} ≤ topBits2 w fa`. -/
theorem two_pow_log_succ_le_topBits2 {w fa : ℕ} (hfa : 0 < fa) (hfw : fa ≤ w)
    (hlt : topBits1 w fa < fa) :
    2 ^ (Nat.log 2 fa + 1) ≤ topBits2 w fa := by
  unfold topBits2
  have hw : 0 < w := lt_of_lt_of_le hfa hfw
  have hlog : Nat.log 2 fa < Nat.log 2 w := log_lt_log_of_topBits1_lt hfw hlt
  rw [Nat.le_div_iff_mul_le (Nat.two_pow_pos _), ← pow_add,
    show Nat.log 2 fa + 1 + (Nat.log 2 w - Nat.log 2 fa - 1) = Nat.log 2 w by omega]
  exact Nat.pow_log_le_self 2 hw.ne'

/-- When `topBits1 w fa < fa` and `fa ≤ w`, `topBits2 w fa < 2^{⌊log₂ f_a⌋ + 2}`. -/
theorem topBits2_lt_two_pow_log_add_two {w fa : ℕ} (hfw : fa ≤ w)
    (hlt : topBits1 w fa < fa) :
    topBits2 w fa < 2 ^ (Nat.log 2 fa + 2) := by
  unfold topBits2
  have hlog : Nat.log 2 fa < Nat.log 2 w := log_lt_log_of_topBits1_lt hfw hlt
  rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), ← pow_add,
    show Nat.log 2 fa + 2 + (Nat.log 2 w - Nat.log 2 fa - 1) = Nat.log 2 w + 1 by omega]
  exact Nat.lt_pow_succ_log_self (by decide) w

/-- When `topBits1 w fa < fa` and `0 < fa ≤ w`, the base-2 logarithm of `topBits2 w fa` is
`⌊log₂ f_a⌋ + 1`. -/
theorem log_topBits2_eq {w fa : ℕ} (hfa : 0 < fa) (hfw : fa ≤ w)
    (hlt : topBits1 w fa < fa) :
    Nat.log 2 (topBits2 w fa) = Nat.log 2 fa + 1 := by
  have hpos : topBits2 w fa ≠ 0 :=
    (lt_of_lt_of_le (Nat.two_pow_pos _) (two_pow_log_succ_le_topBits2 hfa hfw hlt)).ne'
  apply le_antisymm
  · exact Nat.le_of_lt_succ ((Nat.log_lt_iff_lt_pow (by decide) hpos).mpr
      (topBits2_lt_two_pow_log_add_two hfw hlt))
  · exact (Nat.le_log_iff_pow_le (by decide) hpos).mpr
      (two_pow_log_succ_le_topBits2 hfa hfw hlt)

/-- For `0 < fa ≤ w`, the extracted top bits `x = extractTopBits w fa` satisfy `fa ≤ x`
(Section 3.1). -/
theorem le_extractTopBits {w fa : ℕ} (hfa : 0 < fa) (hfw : fa ≤ w) :
    fa ≤ extractTopBits w fa := by
  unfold extractTopBits
  split_ifs with h
  · exact h
  · push Not at h
    have h1 : fa < 2 ^ (Nat.log 2 fa + 1) := Nat.lt_pow_succ_log_self (by decide) fa
    have h2 := two_pow_log_succ_le_topBits2 hfa hfw h
    omega

/-- For `0 < fa ≤ w`, the extracted top bits `x = extractTopBits w fa` satisfy `x < 2 · fa`
(Section 3.1). -/
theorem extractTopBits_lt_two_mul {w fa : ℕ} (hfa : 0 < fa) (hfw : fa ≤ w) :
    extractTopBits w fa < 2 * fa := by
  unfold extractTopBits
  split_ifs with h
  · exact topBits1_lt_two_mul hfa hfw
  · push Not at h
    have h2 := topBits2_le_two_mul_topBits1_add_one w fa
    omega

/-- Since `fa ≤ extractTopBits w fa < 2 · fa`, we have `x mod fa = x - fa` (Section 3.1). -/
theorem extractTopBits_mod_eq_sub {w fa : ℕ} (hfa : 0 < fa) (hfw : fa ≤ w) :
    extractTopBits w fa % fa = extractTopBits w fa - fa := by
  have hle := le_extractTopBits hfa hfw
  have hlt := extractTopBits_lt_two_mul hfa hfw
  rw [Nat.mod_eq_sub_mod hle, Nat.mod_eq_of_lt (by omega)]

/-- Explicit branch formula for `bitShift w fa` when `0 < fa ≤ w`. -/
theorem bitShift_eq_ite {w fa : ℕ} (hfa : 0 < fa) (hfw : fa ≤ w) :
    bitShift w fa =
      if fa ≤ topBits1 w fa then Nat.log 2 w - Nat.log 2 fa
      else Nat.log 2 w - Nat.log 2 fa - 1 := by
  unfold bitShift extractTopBits
  split_ifs with h
  · rw [log_topBits1_eq hfa hfw]
  · push Not at h
    rw [log_topBits2_eq hfa hfw h]
    omega

/-- For `0 < fa ≤ w`, `extractTopBits w fa` is the quotient `w / 2^{bitShift w fa}`. -/
theorem extractTopBits_eq_div_two_pow_bitShift {w fa : ℕ} (hfa : 0 < fa) (hfw : fa ≤ w) :
    extractTopBits w fa = w / 2 ^ bitShift w fa := by
  rw [bitShift_eq_ite hfa hfw, extractTopBits_def]
  split_ifs <;> rfl

/-- Fundamental bit-decomposition identity `w = x · 2^ℓ + (w mod 2^ℓ)` for
`x = extractTopBits w fa` and `ℓ = bitShift w fa` (Section 3.1 and Section 5). -/
theorem extractTopBits_mul_two_pow_bitShift_add_mod {w fa : ℕ} (hfa : 0 < fa) (hfw : fa ≤ w) :
    extractTopBits w fa * 2 ^ bitShift w fa + w % 2 ^ bitShift w fa = w := by
  rw [extractTopBits_eq_div_two_pow_bitShift hfa hfw, mul_comm, Nat.div_add_mod]

/-! ### Section 3.1: Basic Range ANS Encoding and Decoding -/

/-- Basic range ANS top-bit encoding transformation `x' = 2^r + c_a + (x mod f_a)`
(Equation `(3)`, `\label{eq:encode}`). -/
@[expose] def basicRansEncodeTop {σ : ℕ} (r : ℕ) (f : Fin σ → ℕ) (a : Fin σ) (x : ℕ) : ℕ :=
  2 ^ r + cumFreq f a + x % f a

theorem basicRansEncodeTop_def {σ : ℕ} (r : ℕ) (f : Fin σ → ℕ) (a : Fin σ) (x : ℕ) :
    basicRansEncodeTop r f a x = 2 ^ r + cumFreq f a + x % f a :=
  rfl

/-- The encoded top bits `x' = basicRansEncodeTop r f a x` always satisfy `2^r ≤ x'`. -/
theorem two_pow_le_basicRansEncodeTop {σ : ℕ} (r : ℕ) (f : Fin σ → ℕ) (a : Fin σ) (x : ℕ) :
    2 ^ r ≤ basicRansEncodeTop r f a x := by
  unfold basicRansEncodeTop
  omega

/-- When `0 < f a` and `∑ b, f b = 2^r`, the low-bit offset `c_a + (x mod f_a)` is strictly less
than `2^r`. -/
theorem cumFreq_add_mod_lt_two_pow {σ : ℕ} {r : ℕ} {f : Fin σ → ℕ} {a : Fin σ}
    (hfa : 0 < f a) (hf : ∑ b : Fin σ, f b = 2 ^ r) (x : ℕ) :
    cumFreq f a + x % f a < 2 ^ r := by
  have hmod : x % f a < f a := Nat.mod_lt x hfa
  have hcum : cumFreq f a + f a ≤ 2 ^ r := hf ▸ cumFreq_add_freq_le_sum f a
  omega

/-- When `0 < f a` and `∑ b, f b = 2^r`, the encoded top bits `x'` satisfy `x' < 2^{r+1}`
(Section 3.1). -/
theorem basicRansEncodeTop_lt_two_pow_succ {σ : ℕ} {r : ℕ} {f : Fin σ → ℕ} {a : Fin σ}
    (hfa : 0 < f a) (hf : ∑ b : Fin σ, f b = 2 ^ r) (x : ℕ) :
    basicRansEncodeTop r f a x < 2 ^ (r + 1) := by
  unfold basicRansEncodeTop
  have hlt := cumFreq_add_mod_lt_two_pow hfa hf x
  rw [pow_succ']
  omega

/-- When `f a ≤ 2^r` and `x < 2 · f a`, the encoded top bits satisfy `x ≤ x'`, and `x < x'`
whenever `f a ≤ x < 2 · f a` (Section 3.1). -/
theorem le_basicRansEncodeTop {σ : ℕ} {r : ℕ} {f : Fin σ → ℕ} {a : Fin σ} {x : ℕ}
    (hfar : f a ≤ 2 ^ r) (hx1 : f a ≤ x) (hx2 : x < 2 * f a) :
    x ≤ basicRansEncodeTop r f a x := by
  unfold basicRansEncodeTop
  have hmod : x % f a = x - f a := by
    rw [Nat.mod_eq_sub_mod hx1, Nat.mod_eq_of_lt (by omega)]
  omega

/-- Strictly increasing top-bit property `x < x'` when `f a < 2^r` and `f a ≤ x < 2 · f a`
(Section 3.1). -/
theorem lt_basicRansEncodeTop_of_lt {σ : ℕ} {r : ℕ} {f : Fin σ → ℕ} {a : Fin σ} {x : ℕ}
    (hfar : f a < 2 ^ r) (hx1 : f a ≤ x) (hx2 : x < 2 * f a) :
    x < basicRansEncodeTop r f a x := by
  unfold basicRansEncodeTop
  have hmod : x % f a = x - f a := by
    rw [Nat.mod_eq_sub_mod hx1, Nat.mod_eq_of_lt (by omega)]
  omega

/-- Streaming basic range ANS `push(w, a)` operation (Section 3.1), replacing the extracted top
bits `x = extractTopBits w (f a)` of `w` with `x' = basicRansEncodeTop r f a x` while preserving
the lowest `ℓ = bitShift w (f a)` bits of `w`. -/
@[expose] def basicRansPush {σ : ℕ} (r : ℕ) (f : Fin σ → ℕ) (w : ℕ) (a : Fin σ) : ℕ :=
  basicRansEncodeTop r f a (extractTopBits w (f a)) * 2 ^ bitShift w (f a) +
    w % 2 ^ bitShift w (f a)

theorem basicRansPush_def {σ : ℕ} (r : ℕ) (f : Fin σ → ℕ) (w : ℕ) (a : Fin σ) :
    basicRansPush r f w a =
      basicRansEncodeTop r f a (extractTopBits w (f a)) * 2 ^ bitShift w (f a) +
        w % 2 ^ bitShift w (f a) :=
  rfl

/-- The output of `basicRansPush r f w a` is always at least `2^r`. -/
theorem two_pow_le_basicRansPush {σ : ℕ} (r : ℕ) (f : Fin σ → ℕ) (w : ℕ) (a : Fin σ) :
    2 ^ r ≤ basicRansPush r f w a := by
  unfold basicRansPush
  have h1 : 2 ^ r ≤ basicRansEncodeTop r f a (extractTopBits w (f a)) :=
    two_pow_le_basicRansEncodeTop r f a _
  have h2 : 1 ≤ 2 ^ bitShift w (f a) := Nat.two_pow_pos _
  have h3 : 2 ^ r * 1 ≤
      basicRansEncodeTop r f a (extractTopBits w (f a)) * 2 ^ bitShift w (f a) :=
    Nat.mul_le_mul h1 h2
  omega

/-- When `0 < f a ≤ 2^r ≤ w`, `basicRansPush r f w a` satisfies `w ≤ basicRansPush r f w a`. -/
theorem le_basicRansPush {σ : ℕ} {r : ℕ} {f : Fin σ → ℕ} {w : ℕ} {a : Fin σ}
    (hfa : 0 < f a) (hfar : f a ≤ 2 ^ r) (hw : 2 ^ r ≤ w) :
    w ≤ basicRansPush r f w a := by
  have hfw : f a ≤ w := hfar.trans hw
  have hdecomp := extractTopBits_mul_two_pow_bitShift_add_mod hfa hfw
  have htop : extractTopBits w (f a) ≤ basicRansEncodeTop r f a (extractTopBits w (f a)) :=
    le_basicRansEncodeTop hfar (le_extractTopBits hfa hfw) (extractTopBits_lt_two_mul hfa hfw)
  unfold basicRansPush
  have hmul :
      extractTopBits w (f a) * 2 ^ bitShift w (f a) ≤
        basicRansEncodeTop r f a (extractTopBits w (f a)) * 2 ^ bitShift w (f a) :=
    Nat.mul_le_mul_right _ htop
  omega

/-- When `0 < f a < 2^r` and `2^r ≤ w`, `basicRansPush r f w a` strictly increases `w`
(`w < basicRansPush r f w a`, Section 3.1). -/
theorem lt_basicRansPush_of_lt {σ : ℕ} {r : ℕ} {f : Fin σ → ℕ} {w : ℕ} {a : Fin σ}
    (hfa : 0 < f a) (hfar : f a < 2 ^ r) (hw : 2 ^ r ≤ w) :
    w < basicRansPush r f w a := by
  have hfw : f a ≤ w := hfar.le.trans hw
  have hdecomp := extractTopBits_mul_two_pow_bitShift_add_mod hfa hfw
  have htop : extractTopBits w (f a) < basicRansEncodeTop r f a (extractTopBits w (f a)) :=
    lt_basicRansEncodeTop_of_lt hfar (le_extractTopBits hfa hfw)
      (extractTopBits_lt_two_mul hfa hfw)
  unfold basicRansPush
  have hmul :
      extractTopBits w (f a) * 2 ^ bitShift w (f a) <
        basicRansEncodeTop r f a (extractTopBits w (f a)) * 2 ^ bitShift w (f a) :=
    Nat.mul_lt_mul_of_pos_right htop (Nat.two_pow_pos _)
  omega

/-- For any `x' ∈ [2^r, 2^{r+1})` and `Δ < 2^ℓ`, the base-2 logarithm of `x' · 2^ℓ + Δ` is
`r + ℓ`. -/
theorem log_mul_two_pow_add_eq {r ℓ x' Δ : ℕ} (hx1 : 2 ^ r ≤ x') (hx2 : x' < 2 ^ (r + 1))
    (hΔ : Δ < 2 ^ ℓ) :
    Nat.log 2 (x' * 2 ^ ℓ + Δ) = r + ℓ := by
  have hlow : 2 ^ (r + ℓ) ≤ x' * 2 ^ ℓ + Δ := by
    rw [pow_add]
    have hmul : 2 ^ r * 2 ^ ℓ ≤ x' * 2 ^ ℓ := Nat.mul_le_mul_right _ hx1
    omega
  have hhigh : x' * 2 ^ ℓ + Δ < 2 ^ (r + ℓ + 1) := by
    have h1 : x' * 2 ^ ℓ + Δ < (x' + 1) * 2 ^ ℓ := by
      rw [add_mul, one_mul]
      omega
    have h2 : (x' + 1) * 2 ^ ℓ ≤ 2 ^ (r + 1) * 2 ^ ℓ :=
      Nat.mul_le_mul_right _ hx2
    rw [← pow_add, show r + 1 + ℓ = r + ℓ + 1 by omega] at h2
    omega
  have hpos : x' * 2 ^ ℓ + Δ ≠ 0 :=
    (lt_of_lt_of_le (Nat.two_pow_pos _) hlow).ne'
  apply le_antisymm
  · exact Nat.le_of_lt_succ ((Nat.log_lt_iff_lt_pow (by decide) hpos).mpr hhigh)
  · exact (Nat.le_log_iff_pow_le (by decide) hpos).mpr hlow

/-- When `0 < f a` and `∑ b, f b = 2^r`, the base-2 logarithm of `w' = basicRansPush r f w a` is
`r + bitShift w (f a)` (Section 3.1). -/
theorem log_basicRansPush_eq {σ : ℕ} {r : ℕ} {f : Fin σ → ℕ} (w : ℕ) {a : Fin σ}
    (hfa : 0 < f a) (hf : ∑ b : Fin σ, f b = 2 ^ r) :
    Nat.log 2 (basicRansPush r f w a) = r + bitShift w (f a) := by
  unfold basicRansPush
  exact log_mul_two_pow_add_eq
    (two_pow_le_basicRansEncodeTop r f a _)
    (basicRansEncodeTop_lt_two_pow_succ hfa hf _)
    (Nat.mod_lt w (Nat.two_pow_pos _))

/-- Basic range ANS top-bit decoding transformation (Equation `(4)`, `\label{eq:decode}`): given
the highest `r + 1` bits `x'`, locates the unique symbol `a` with `c_a ≤ x' mod 2^r < c_a + f_a`
and recovers `x = f_a + (x' mod 2^r) - c_a`. -/
noncomputable def basicRansDecodeTop {σ : ℕ} (r : ℕ) (f : Fin σ → ℕ)
    (hf : ∑ b : Fin σ, f b = 2 ^ r) (x' : ℕ) : ℕ × Fin σ :=
  let z := x' % 2 ^ r
  have hz : z < ∑ b : Fin σ, f b := hf.symm ▸ Nat.mod_lt x' (Nat.two_pow_pos r)
  let a := findSymbol f z hz
  (f a + z - cumFreq f a, a)

/-- Decoding the encoded top bits `basicRansEncodeTop r f a x` recovers `(x, a)` whenever
`f a ≤ x < 2 · f a` (Equations `(3)`–`(4)`). -/
@[simp]
theorem basicRansDecodeTop_basicRansEncodeTop {σ : ℕ} {r : ℕ} {f : Fin σ → ℕ}
    (hf : ∑ b : Fin σ, f b = 2 ^ r) {a : Fin σ} {x : ℕ}
    (hx1 : f a ≤ x) (hx2 : x < 2 * f a) :
    basicRansDecodeTop r f hf (basicRansEncodeTop r f a x) = (x, a) := by
  have hfa : 0 < f a := by omega
  have hmod_x : x % f a = x - f a := by
    rw [Nat.mod_eq_sub_mod hx1, Nat.mod_eq_of_lt (by omega)]
  have hlt : cumFreq f a + x % f a < 2 ^ r := cumFreq_add_mod_lt_two_pow hfa hf x
  have hmod_r : basicRansEncodeTop r f a x % 2 ^ r = cumFreq f a + x % f a := by
    unfold basicRansEncodeTop
    rw [add_assoc, Nat.add_mod_left, Nat.mod_eq_of_lt hlt]
  unfold basicRansDecodeTop
  dsimp only
  have hfind :
      findSymbol f (basicRansEncodeTop r f a x % 2 ^ r)
        (hf.symm ▸ Nat.mod_lt _ (Nat.two_pow_pos r)) = a := by
    rw [findSymbol_eq_iff, hmod_r]
    have hmod_lt : x % f a < f a := Nat.mod_lt x hfa
    omega
  refine Prod.ext ?_ hfind
  dsimp only
  rw [hfind, hmod_r, hmod_x]
  omega

/-- Streaming basic range ANS `pop(w')` operation (Section 3.1, Equation `(4)`): extracts the
highest `r + 1` bits `x' = ⌊w' / 2^{⌊log₂ w'⌋ - r}⌋` of `w'`, decodes `(x, a)` via
`basicRansDecodeTop`, and restores `w = x · 2^{⌊log₂ w'⌋ - r} + (w' mod 2^{⌊log₂ w'⌋ - r})`. -/
noncomputable def basicRansPop {σ : ℕ} (r : ℕ) (f : Fin σ → ℕ)
    (hf : ∑ b : Fin σ, f b = 2 ^ r) (w' : ℕ) : ℕ × Fin σ :=
  let ℓ := Nat.log 2 w' - r
  let p := basicRansDecodeTop r f hf (w' / 2 ^ ℓ)
  (p.1 * 2 ^ ℓ + w' % 2 ^ ℓ, p.2)

theorem basicRansPop_def {σ : ℕ} (r : ℕ) (f : Fin σ → ℕ)
    (hf : ∑ b : Fin σ, f b = 2 ^ r) (w' : ℕ) :
    basicRansPop r f hf w' =
      let ℓ := Nat.log 2 w' - r
      let p := basicRansDecodeTop r f hf (w' / 2 ^ ℓ)
      (p.1 * 2 ^ ℓ + w' % 2 ^ ℓ, p.2) := by
  unfold basicRansPop; rfl

/-- Exact invertibility of streaming basic range ANS: `pop(push(w, a)) = (w, a)` whenever
`0 < f a`, `∑ b, f b = 2^r`, and `2^r ≤ w` (Section 3.1, Equations `(3)`–`(4)`). -/
@[simp]
theorem basicRansPop_basicRansPush {σ : ℕ} {r : ℕ} {f : Fin σ → ℕ}
    (hf : ∑ b : Fin σ, f b = 2 ^ r) {w : ℕ} {a : Fin σ}
    (hfa : 0 < f a) (hw : 2 ^ r ≤ w) :
    basicRansPop r f hf (basicRansPush r f w a) = (w, a) := by
  have hfar : f a ≤ 2 ^ r := by
    rw [← hf]
    exact Finset.single_le_sum (fun b _ ↦ Nat.zero_le (f b)) (Finset.mem_univ a)
  have hfw : f a ≤ w := hfar.trans hw
  have hlog : Nat.log 2 (basicRansPush r f w a) - r = bitShift w (f a) := by
    rw [log_basicRansPush_eq w hfa hf, Nat.add_sub_cancel_left]
  unfold basicRansPop
  dsimp only
  rw [hlog]
  set ℓ := bitShift w (f a)
  set x := extractTopBits w (f a)
  set x' := basicRansEncodeTop r f a x
  have hdiv : basicRansPush r f w a / 2 ^ ℓ = x' := by
    unfold basicRansPush
    change (x' * 2 ^ ℓ + w % 2 ^ ℓ) / 2 ^ ℓ = x'
    rw [mul_comm x', Nat.mul_add_div (Nat.two_pow_pos ℓ),
      Nat.div_eq_of_lt (Nat.mod_lt w (Nat.two_pow_pos ℓ)), add_zero]
  have hmod : basicRansPush r f w a % 2 ^ ℓ = w % 2 ^ ℓ := by
    unfold basicRansPush
    change (x' * 2 ^ ℓ + w % 2 ^ ℓ) % 2 ^ ℓ = w % 2 ^ ℓ
    rw [Nat.mul_add_mod_self_right, Nat.mod_mod]
  rw [hdiv, hmod,
    basicRansDecodeTop_basicRansEncodeTop hf (le_extractTopBits hfa hfw)
      (extractTopBits_lt_two_mul hfa hfw)]
  dsimp only
  rw [extractTopBits_mul_two_pow_bitShift_add_mod hfa hfw]

/-- Encodes a sequence `s : List (Fin σ)` from left to right using `basicRansPush` starting from
initial state `w₀` (Section 3.1). -/
@[expose] def basicRansEncodeSeq {σ : ℕ} (r : ℕ) (f : Fin σ → ℕ) (w₀ : ℕ)
    (s : List (Fin σ)) : ℕ :=
  s.foldl (basicRansPush r f) w₀

theorem basicRansEncodeSeq_def {σ : ℕ} (r : ℕ) (f : Fin σ → ℕ) (w₀ : ℕ) (s : List (Fin σ)) :
    basicRansEncodeSeq r f w₀ s = s.foldl (basicRansPush r f) w₀ := rfl

@[simp, grind =]
theorem basicRansEncodeSeq_nil {σ : ℕ} (r : ℕ) (f : Fin σ → ℕ) (w₀ : ℕ) :
    basicRansEncodeSeq r f w₀ [] = w₀ := rfl

@[simp, grind =]
theorem basicRansEncodeSeq_cons {σ : ℕ} (r : ℕ) (f : Fin σ → ℕ) (w₀ : ℕ)
    (a : Fin σ) (s : List (Fin σ)) :
    basicRansEncodeSeq r f w₀ (a :: s) =
      basicRansEncodeSeq r f (basicRansPush r f w₀ a) s := rfl

@[simp, grind =]
theorem basicRansEncodeSeq_append {σ : ℕ} (r : ℕ) (f : Fin σ → ℕ) (w₀ : ℕ)
    (s₁ s₂ : List (Fin σ)) :
    basicRansEncodeSeq r f w₀ (s₁ ++ s₂) =
      basicRansEncodeSeq r f (basicRansEncodeSeq r f w₀ s₁) s₂ := List.foldl_append

/-- If `2^r ≤ w₀`, then `2^r ≤ basicRansEncodeSeq r f w₀ s` for any sequence `s`. -/
theorem two_pow_le_basicRansEncodeSeq {σ : ℕ} (r : ℕ) (f : Fin σ → ℕ) {w₀ : ℕ}
    (hw₀ : 2 ^ r ≤ w₀) (s : List (Fin σ)) :
    2 ^ r ≤ basicRansEncodeSeq r f w₀ s :=
  le_foldl_of_le (basicRansPush r f) w₀ (2 ^ r) s hw₀
    (fun w a _ _ ↦ two_pow_le_basicRansPush r f w a)

/-- Decodes `n` symbols from an encoded state `w'` by repeatedly applying `basicRansPop` and
accumulating the popped symbols in original left-to-right order (Section 3.1). -/
noncomputable def basicRansDecodeSeq {σ : ℕ} (r : ℕ) (f : Fin σ → ℕ)
    (hf : ∑ b : Fin σ, f b = 2 ^ r) : ℕ → ℕ → ℕ × List (Fin σ)
  | 0, w' => (w', [])
  | n + 1, w' =>
    let p := basicRansPop r f hf w'
    let q := basicRansDecodeSeq r f hf n p.1
    (q.1, q.2 ++ [p.2])

@[simp, grind =]
theorem basicRansDecodeSeq_zero {σ : ℕ} (r : ℕ) (f : Fin σ → ℕ)
    (hf : ∑ b : Fin σ, f b = 2 ^ r) (w' : ℕ) :
    basicRansDecodeSeq r f hf 0 w' = (w', []) := by
  unfold basicRansDecodeSeq; rfl

@[simp, grind =]
theorem basicRansDecodeSeq_succ {σ : ℕ} (r : ℕ) (f : Fin σ → ℕ)
    (hf : ∑ b : Fin σ, f b = 2 ^ r) (n : ℕ) (w' : ℕ) :
    basicRansDecodeSeq r f hf (n + 1) w' =
      let p := basicRansPop r f hf w'
      let q := basicRansDecodeSeq r f hf n p.1
      (q.1, q.2 ++ [p.2]) := by
  conv_lhs => unfold basicRansDecodeSeq

/-- Round-trip correctness of streaming basic range ANS sequence encoding and decoding: when
`2^r ≤ w₀` and every symbol occurring in `s` has positive frequency `0 < f a`, decoding `s.length`
symbols from `basicRansEncodeSeq r f w₀ s` recovers `(w₀, s)`. -/
@[simp]
theorem basicRansDecodeSeq_basicRansEncodeSeq {σ : ℕ} (r : ℕ) (f : Fin σ → ℕ)
    (hf : ∑ b : Fin σ, f b = 2 ^ r) {w₀ : ℕ} (hw₀ : 2 ^ r ≤ w₀)
    {s : List (Fin σ)} (hs : ∀ a ∈ s, 0 < f a) :
    basicRansDecodeSeq r f hf s.length (basicRansEncodeSeq r f w₀ s) = (w₀, s) := by
  induction s using List.reverseRecOn with
  | nil => rfl
  | append_singleton t a ih =>
    simp only [List.length_append, List.length_singleton, basicRansEncodeSeq_append,
      basicRansEncodeSeq_cons, basicRansEncodeSeq_nil, basicRansDecodeSeq_succ]
    have hfa : 0 < f a := hs a (by simp)
    have hwt : 2 ^ r ≤ basicRansEncodeSeq r f w₀ t :=
      two_pow_le_basicRansEncodeSeq r f hw₀ t
    rw [basicRansPop_basicRansPush hf hfa hwt,
      ih (fun b hb ↦ hs b (List.mem_append_left [a] hb))]

/-! ### Section 3.1: Bit-Size Upper Bound for Basic Range ANS -/

/-- Single-step top-bit logarithmic upper bound for basic range ANS (Section 3.1): when
`∑ b, f b = 2^r`, `0 < f a`, and `f a ≤ x`, the encoded top bits `x' = basicRansEncodeTop r f a x`
satisfy `log₂ x' - log₂ x ≤ log₂(2^r / f_a) + 1`. -/
theorem logb_two_basicRansEncodeTop_sub_le {σ : ℕ} {r : ℕ} {f : Fin σ → ℕ}
    (hf : ∑ b : Fin σ, f b = 2 ^ r) {a : Fin σ} {x : ℕ}
    (hfa : 0 < f a) (hx1 : f a ≤ x) :
    Real.logb 2 ((basicRansEncodeTop r f a x : ℕ) : ℝ) - Real.logb 2 (x : ℝ) ≤
      Real.logb 2 ((2 ^ r : ℝ) / (f a : ℝ)) + 1 := by
  set x' := basicRansEncodeTop r f a x
  have hx_pos : 0 < x := lt_of_lt_of_le hfa hx1
  have hx'_pos : 0 < x' :=
    lt_of_lt_of_le (Nat.two_pow_pos r) (two_pow_le_basicRansEncodeTop r f a x)
  have hfa_r : (0 : ℝ) < (f a : ℝ) := Nat.cast_pos.mpr hfa
  have hx_r : (0 : ℝ) < (x : ℝ) := Nat.cast_pos.mpr hx_pos
  have hx'_r : (0 : ℝ) < (x' : ℝ) := Nat.cast_pos.mpr hx'_pos
  have hpow_r : (0 : ℝ) < (2 ^ r : ℝ) := by positivity
  have hratio_pos : 0 < (2 ^ r : ℝ) / (f a : ℝ) := div_pos hpow_r hfa_r
  have hx'_lt : (x' : ℝ) ≤ 2 * (2 ^ r : ℝ) := by
    have hlt := basicRansEncodeTop_lt_two_pow_succ hfa hf x
    have hle : x' ≤ 2 ^ (r + 1) := hlt.le
    rw [pow_succ'] at hle
    exact_mod_cast hle
  have hdiv_le : (x' : ℝ) / (x : ℝ) ≤ ((2 ^ r : ℝ) / (f a : ℝ)) * 2 := by
    rw [div_le_iff₀ hx_r]
    calc
      (x' : ℝ) ≤ 2 * (2 ^ r : ℝ) := hx'_lt
      _ = ((2 ^ r : ℝ) / (f a : ℝ)) * 2 * (f a : ℝ) := by
        have hne : (f a : ℝ) ≠ 0 := hfa_r.ne'
        field_simp [hne]
      _ ≤ ((2 ^ r : ℝ) / (f a : ℝ)) * 2 * (x : ℝ) := by
        exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hx1) (by positivity)
  rw [← Real.logb_div hx'_r.ne' hx_r.ne']
  calc
    Real.logb 2 ((x' : ℝ) / (x : ℝ)) ≤
        Real.logb 2 (((2 ^ r : ℝ) / (f a : ℝ)) * 2) :=
      Real.logb_le_logb_of_le (by norm_num) (div_pos hx'_r hx_r) hdiv_le
    _ = Real.logb 2 ((2 ^ r : ℝ) / (f a : ℝ)) + Real.logb 2 2 :=
      Real.logb_mul hratio_pos.ne' (by norm_num)
    _ = Real.logb 2 ((2 ^ r : ℝ) / (f a : ℝ)) + 1 := by
      rw [Real.logb_self_eq_one (by norm_num)]

/-- Single-step state logarithmic upper bound for `basicRansPush` (Section 3.1): when
`∑ b, f b = 2^r`, `0 < f a`, and `2^r ≤ w`,
`log₂(basicRansPush r f w a) - log₂ w ≤ log₂(2^r / f_a) + 1`. -/
theorem logb_two_basicRansPush_sub_le {σ : ℕ} {r : ℕ} {f : Fin σ → ℕ}
    (hf : ∑ b : Fin σ, f b = 2 ^ r) {w : ℕ} {a : Fin σ}
    (hfa : 0 < f a) (hw : 2 ^ r ≤ w) :
    Real.logb 2 ((basicRansPush r f w a : ℕ) : ℝ) - Real.logb 2 (w : ℝ) ≤
      Real.logb 2 ((2 ^ r : ℝ) / (f a : ℝ)) + 1 := by
  have hfar : f a ≤ 2 ^ r := by
    rw [← hf]
    exact Finset.single_le_sum (fun b _ ↦ Nat.zero_le (f b)) (Finset.mem_univ a)
  have hfw : f a ≤ w := hfar.trans hw
  have hx_le : f a ≤ extractTopBits w (f a) := le_extractTopBits hfa hfw
  have hx_lt : extractTopBits w (f a) < 2 * f a := extractTopBits_lt_two_mul hfa hfw
  have hx_pos : 0 < extractTopBits w (f a) := lt_of_lt_of_le hfa hx_le
  have hxx' : extractTopBits w (f a) ≤ basicRansEncodeTop r f a (extractTopBits w (f a)) :=
    le_basicRansEncodeTop hfar hx_le hx_lt
  have hstep := logb_two_mul_pow_add_sub_le
    (ℓ := bitShift w (f a)) (Δ := w % 2 ^ bitShift w (f a)) hx_pos hxx'
  rw [extractTopBits_mul_two_pow_bitShift_add_mod hfa hfw] at hstep
  rw [← basicRansPush_def] at hstep
  exact hstep.trans (logb_two_basicRansEncodeTop_sub_le hf hfa hx_le)

/-- General-frequency `O(m)` bit-size upper bound for streaming basic range ANS (Section 3.1):
for any initial state `w₀ ≥ 2^r` and approximate frequencies `fHat` summing to `2^r` with
`0 < fHat a` for all `a ∈ s`,
`log₂(basicRansEncodeSeq r fHat w₀ s) ≤ ∑_a f_a log₂(2^r / f̂_a) + m + log₂ w₀`. -/
theorem basicRansEncodeSeq_approx_logb_le_of_le {σ : ℕ} {r : ℕ} {fHat : Fin σ → ℕ}
    (hfHat : ∑ b : Fin σ, fHat b = 2 ^ r) {w₀ : ℕ} (hw₀ : 2 ^ r ≤ w₀) {s : List (Fin σ)}
    (hs : ∀ a ∈ s, 0 < fHat a) :
    Real.logb 2 ((basicRansEncodeSeq r fHat w₀ s : ℕ) : ℝ) ≤
      (∑ a : Fin σ, (seqFreq s a : ℝ) * Real.logb 2 ((2 ^ r : ℝ) / (fHat a : ℝ))) +
        (s.length : ℝ) + Real.logb 2 (w₀ : ℝ) := by
  set B : Fin σ → ℝ := fun a ↦ Real.logb 2 ((2 ^ r : ℝ) / (fHat a : ℝ)) + 1
  have htele := logb_two_foldl_le_sum_seqFreq_mul_add
    (basicRansPush r fHat) w₀ (2 ^ r) B s hw₀ (Nat.two_pow_pos r)
    (fun w a _ _ ↦ two_pow_le_basicRansPush r fHat w a)
    (fun w a hw ha ↦ logb_two_basicRansPush_sub_le hfHat (hs a ha) hw)
  rw [← basicRansEncodeSeq_def] at htele
  have hsum_freq : (∑ a : Fin σ, (seqFreq s a : ℝ)) = (s.length : ℝ) := by
    exact_mod_cast sum_seqFreq_eq_length s
  have hsum_B :
      ∑ a : Fin σ, (seqFreq s a : ℝ) * B a =
        (∑ a : Fin σ, (seqFreq s a : ℝ) * Real.logb 2 ((2 ^ r : ℝ) / (fHat a : ℝ))) +
          (s.length : ℝ) := by
    dsimp only [B]
    simp_rw [mul_add, mul_one, Finset.sum_add_distrib, hsum_freq]
  linarith

/-- Bit-size upper bound `∑_a f_a log₂(n / f_a) + O(n)` for streaming basic range ANS on a
sequence `s` of length `n = 2^r` (Section 3.1): starting from `w₀ = 2^r`,
`log₂ w_n ≤ ∑_a f_a log₂(2^r / f_a) + 2^r + r`. -/
theorem basicRansEncodeSeq_logb_le {σ : ℕ} {r : ℕ} {s : List (Fin σ)}
    (hf : ∑ b : Fin σ, seqFreq s b = 2 ^ r) :
    Real.logb 2 ((basicRansEncodeSeq r (seqFreq s) (2 ^ r) s : ℕ) : ℝ) ≤
      entropyFormula (2 ^ r) (seqFreq s) + (2 ^ r : ℝ) + (r : ℝ) := by
  have hlen : s.length = 2 ^ r := (sum_seqFreq_eq_length s).symm.trans hf
  have hstep := basicRansEncodeSeq_approx_logb_le_of_le hf le_rfl (fun a ha ↦ seqFreq_pos_of_mem ha)
  have hent :
      entropyFormula (2 ^ r) (seqFreq s) =
        ∑ a : Fin σ, (seqFreq s a : ℝ) * Real.logb 2 ((2 ^ r : ℝ) / (seqFreq s a : ℝ)) := by
    rw [entropyFormula_def]
    push_cast
    rfl
  rw [← hent, hlen, logb_two_two_pow] at hstep
  push_cast at hstep ⊢
  exact hstep

/-- Redundancy form of the basic range ANS bit-size upper bound (Section 3.1): when
`s.length = 2^r`, `redundancy (log₂ w_n) (2^r) (seqFreq s) ≤ 2^r + r`. -/
theorem basicRansEncodeSeq_redundancy_le {σ : ℕ} {r : ℕ} {s : List (Fin σ)}
    (hf : ∑ b : Fin σ, seqFreq s b = 2 ^ r) :
    redundancy (Real.logb 2 ((basicRansEncodeSeq r (seqFreq s) (2 ^ r) s : ℕ) : ℝ))
      (2 ^ r) (seqFreq s) ≤ (2 ^ r : ℝ) + (r : ℝ) := by
  rw [redundancy_def]
  have hlog := basicRansEncodeSeq_logb_le hf
  linarith

/-! ### Section 3.1, Figures 2 and 3: Concrete Examples -/

/-- The concrete 4-letter frequency distribution `(f_a, f_b, f_c, f_d) = (3, 5, 6, 2)` of total
length `2^4 = 16` from Figure 2 (`\label{fig:distribution}`). -/
@[expose] def fig2Freq : Fin 4 → ℕ := ![3, 5, 6, 2]

theorem fig2Freq_def : fig2Freq = ![3, 5, 6, 2] := rfl

@[simp, grind =] theorem fig2Freq_zero : fig2Freq 0 = 3 := rfl
@[simp, grind =] theorem fig2Freq_one : fig2Freq 1 = 5 := rfl
@[simp, grind =] theorem fig2Freq_two : fig2Freq 2 = 6 := rfl
@[simp, grind =] theorem fig2Freq_three : fig2Freq 3 = 2 := rfl

/-- The frequencies in Figure 2 sum to `2^4 = 16` (`\label{fig:distribution}`). -/
theorem sum_fig2Freq : ∑ a : Fin 4, fig2Freq a = 2 ^ 4 := by decide

@[simp, grind =] theorem cumFreq_fig2Freq_zero : cumFreq fig2Freq 0 = 0 := by decide
@[simp, grind =] theorem cumFreq_fig2Freq_one : cumFreq fig2Freq 1 = 3 := by decide
@[simp, grind =] theorem cumFreq_fig2Freq_two : cumFreq fig2Freq 2 = 8 := by decide
@[simp, grind =] theorem cumFreq_fig2Freq_three : cumFreq fig2Freq 3 = 14 := by decide

/-- The left example state `w_i = 10110011001000010110₂` from Figure 3 (`\label{fig:cases}`). -/
@[expose] def fig3LeftW : ℕ := 0b10110011001000010110

/-- The right example state `w_i = 10010011001000010110₂` from Figure 3 (`\label{fig:cases}`). -/
@[expose] def fig3RightW : ℕ := 0b10010011001000010110

theorem fig3Left_topBits1 : topBits1 fig3LeftW 19 = 22 := by decide
theorem fig3Left_extractTopBits : extractTopBits fig3LeftW 19 = 22 := by decide
theorem fig3Left_mod : extractTopBits fig3LeftW 19 % 19 = 3 := by decide

theorem fig3Right_topBits1 : topBits1 fig3RightW 19 = 18 := by decide
theorem fig3Right_topBits2 : topBits2 fig3RightW 19 = 36 := by decide
theorem fig3Right_extractTopBits : extractTopBits fig3RightW 19 = 36 := by decide
theorem fig3Right_mod : extractTopBits fig3RightW 19 % 19 = 17 := by decide

end Papers.arxiv_2201_02514
