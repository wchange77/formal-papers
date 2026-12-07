module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Dmitry Kosolobov, "Efficiency of ANS Entropy Encoders", arXiv:2201.02514 (v4),
https://arxiv.org/abs/2201.02514. Original paper copyright (c) 2022 Dmitry Kosolobov, licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original author is implied. See README.md. -/

public import Papers.arxiv_2201_02514.FixedAccuracyRans

/-!
# Implementation Notes for Fixed-Accuracy rANS: Collet's Trick and Algorithm 2

This module formalizes the implementation notes at the end of Section 5 of Dmitry Kosolobov's
paper *"Efficiency of ANS Entropy Encoders"* (`arXiv:2201.02514v4`), covering Collet's
branchless bit-shift trick and the unrolled division algorithm for `k = 3` (Algorithm 2,
`\label{alg:rans}`).

Specifically, we formalize:
* the natural-number Collet bit-shift formula `colletShift` together with its correctness theorem
  `colletShift_eq_fixedRansBitShift` and extraction theorem
  `div_two_pow_colletShift_eq_fixedRansExtractTopBits`;
* the signed integer offset `colletOffset : ℤ` matching line 2 of Algorithm 2
  (`d = (t <<< (R + 1)) - (f_a <<< (t + k))`, which is negative `-2^{r+k}` when `f_a = 2^r`),
  and the arithmetic-shift formula `colletShiftInt : ℤ` proving
  `colletShiftInt_eq_colletShift` and `colletShiftInt_eq_fixedRansBitShift`;
* the natural-number model of the unrolled branchless division for `k = 3` (`alg2DivRem`,
  `alg2XorQuotient`, `alg2Encode`) and its exact equivalence to `fixedRansEncodeTop` and
  `fixedRansPush`;
* the literal two's-complement bitmask implementation of Algorithm 2 on `BitVec (r + 8)`
  (`alg2BitStep`, `alg2BitDivRem`, `alg2BitEncode`), proving bitmask sign-extraction correctness
  (`alg2BitDivRem_correct`), exact value equivalence (`alg2BitEncode_toNat_eq_alg2Encode`,
  `alg2BitEncode_toNat_eq_fixedRansEncodeTop`), and state-range preservation
  `2^{r+3} ≤ x' < 2^{r+4}` (`alg2BitEncode_bounds`).

## Main declarations

* `Papers.arxiv_2201_02514.colletShift`,
  `Papers.arxiv_2201_02514.colletOffset`,
  `Papers.arxiv_2201_02514.colletOffset_two_pow`,
  `Papers.arxiv_2201_02514.colletOffset_two_pow_neg`,
  `Papers.arxiv_2201_02514.colletShiftInt`,
  `Papers.arxiv_2201_02514.colletShiftInt_eq_colletShift`,
  `Papers.arxiv_2201_02514.colletShiftInt_eq_fixedRansBitShift`,
  `Papers.arxiv_2201_02514.colletShift_eq_fixedRansBitShift`,
  `Papers.arxiv_2201_02514.div_two_pow_colletShift_eq_fixedRansExtractTopBits`
* `Papers.arxiv_2201_02514.alg2DivRem`,
  `Papers.arxiv_2201_02514.alg2XorQuotient`,
  `Papers.arxiv_2201_02514.alg2Encode`,
  `Papers.arxiv_2201_02514.alg2DivRem_correct`,
  `Papers.arxiv_2201_02514.alg2Encode_eq_fixedRansEncodeTop`,
  `Papers.arxiv_2201_02514.alg2Encode_mul_two_pow_colletShift_add_mod`
* `Papers.arxiv_2201_02514.alg2BitStep`,
  `Papers.arxiv_2201_02514.alg2BitDivRem`,
  `Papers.arxiv_2201_02514.alg2BitEncode`,
  `Papers.arxiv_2201_02514.alg2BitDivRem_correct`,
  `Papers.arxiv_2201_02514.alg2BitEncode_toNat_eq_alg2Encode`,
  `Papers.arxiv_2201_02514.alg2BitEncode_toNat_eq_fixedRansEncodeTop`,
  `Papers.arxiv_2201_02514.alg2BitEncode_bounds`

## Source correspondence

* Section 5, Implementation notes, Collet's trick and signed offset `d`:
  `Papers.arxiv_2201_02514.colletShift`,
  `Papers.arxiv_2201_02514.colletOffset`,
  `Papers.arxiv_2201_02514.colletShiftInt`,
  `Papers.arxiv_2201_02514.colletShift_eq_fixedRansBitShift`,
  `Papers.arxiv_2201_02514.colletShiftInt_eq_fixedRansBitShift`,
  `Papers.arxiv_2201_02514.div_two_pow_colletShift_eq_fixedRansExtractTopBits`
* Section 5, Algorithm 2 (`\label{alg:rans}`), natural-number unrolled division model:
  `Papers.arxiv_2201_02514.alg2DivRem`,
  `Papers.arxiv_2201_02514.alg2XorQuotient`,
  `Papers.arxiv_2201_02514.alg2Encode`,
  `Papers.arxiv_2201_02514.alg2DivRem_correct`,
  `Papers.arxiv_2201_02514.alg2Encode_eq_fixedRansEncodeTop`,
  `Papers.arxiv_2201_02514.alg2Encode_mul_two_pow_colletShift_add_mod`
* Section 5, Algorithm 2 (`\label{alg:rans}`), literal two's-complement bitmask implementation:
  `Papers.arxiv_2201_02514.alg2BitStep`,
  `Papers.arxiv_2201_02514.alg2BitDivRem`,
  `Papers.arxiv_2201_02514.alg2BitEncode`,
  `Papers.arxiv_2201_02514.alg2BitDivRem_correct`,
  `Papers.arxiv_2201_02514.alg2BitEncode_toNat_eq_fixedRansEncodeTop`,
  `Papers.arxiv_2201_02514.alg2BitEncode_bounds`
-/

public section

open scoped BigOperators

namespace Papers.arxiv_2201_02514

/-! ### Section 5, Implementation Notes: Collet's Trick and Signed Offset -/

/-- Collet's branchless bit-shift formula `s = (w + d) >> (R + 1)` where `R = r + k`,
`t = r - ⌊log₂ fa⌋`, and `d = t · 2^{R+1} - fa · 2^{t+k}`. -/
@[expose] def colletShift (r k fa w : ℕ) : ℕ :=
  let R := r + k
  let t := r - Nat.log 2 fa
  (w + t * 2 ^ (R + 1) - fa * 2 ^ (t + k)) / 2 ^ (R + 1)

theorem colletShift_def (r k fa w : ℕ) :
    colletShift r k fa w =
      (w + (r - Nat.log 2 fa) * 2 ^ (r + k + 1) - fa * 2 ^ (r - Nat.log 2 fa + k)) /
        2 ^ (r + k + 1) :=
  rfl

/-- Signed integer Collet offset `d = t · 2^{R+1} - f_a · 2^{t+k}` (Algorithm 2, line 2),
where `R = r + k` and `t = r - ⌊log₂ f_a⌋`. When `f_a = 2^r`, `t = 0` and `d = -2^{r+k} < 0`. -/
@[expose] def colletOffset (r k fa : ℕ) : ℤ :=
  ((r - Nat.log 2 fa : ℕ) : ℤ) * (2 : ℤ) ^ (r + k + 1) -
    (fa : ℤ) * (2 : ℤ) ^ ((r - Nat.log 2 fa) + k)

theorem colletOffset_def (r k fa : ℕ) :
    colletOffset r k fa =
      ((r - Nat.log 2 fa : ℕ) : ℤ) * (2 : ℤ) ^ (r + k + 1) -
        (fa : ℤ) * (2 : ℤ) ^ ((r - Nat.log 2 fa) + k) :=
  rfl

/-- Shift-left representation of `colletOffset`, matching Algorithm 2 line 2:
`d = (t <<< (R + 1)) - (f_a <<< (t + k))`. -/
theorem colletOffset_eq_shiftLeft (r k fa : ℕ) :
    colletOffset r k fa =
      (((r - Nat.log 2 fa : ℕ) : ℤ) <<< (r + k + 1)) -
        ((fa : ℤ) <<< ((r - Nat.log 2 fa) + k)) := by
  rw [colletOffset_def, Int.shiftLeft_eq, Int.shiftLeft_eq]

/-- When `fa = 2^r`, `t = r - ⌊log₂(2^r)⌋ = 0` and the Collet offset equals `-2^{r+k}`. -/
theorem colletOffset_two_pow (r k : ℕ) :
    colletOffset r k (2 ^ r) = -((2 : ℤ) ^ (r + k)) := by
  rw [colletOffset_def, Nat.log_pow (by decide) r, Nat.sub_self, zero_add]
  push_cast
  rw [zero_mul, zero_sub, ← pow_add]

/-- When `fa = 2^r`, the signed Collet offset is strictly negative
(`colletOffset r k (2^r) < 0`). -/
theorem colletOffset_two_pow_neg (r k : ℕ) :
    colletOffset r k (2 ^ r) < 0 := by
  rw [colletOffset_two_pow]
  exact neg_lt_zero.mpr (by positivity)

/-- Signed integer Collet bit-shift `s = (w + d) >>> (R + 1)` matching Algorithm 2, line 3. -/
@[expose] def colletShiftInt (r k fa w : ℕ) : ℤ :=
  ((w : ℤ) + colletOffset r k fa) >>> (r + k + 1)

theorem colletShiftInt_def (r k fa w : ℕ) :
    colletShiftInt r k fa w = ((w : ℤ) + colletOffset r k fa) >>> (r + k + 1) :=
  rfl

/-- Correctness of Collet's trick: for any symbol frequency `0 < fa ≤ 2^r` and any
`(r + k + 1)`-bit normalized state `2^{r+k} ≤ w < 2^{r+k+1}`, `colletShift r k fa w` equals
`fixedRansBitShift k w fa`. -/
theorem colletShift_eq_fixedRansBitShift {r k fa w : ℕ} (hfa : 0 < fa) (hfar : fa ≤ 2 ^ r)
    (hw1 : 2 ^ (r + k) ≤ w) (hw2 : w < 2 ^ (r + k + 1)) :
    colletShift r k fa w = fixedRansBitShift k w fa := by
  have hw_pos : 0 < w := lt_of_lt_of_le (Nat.two_pow_pos (r + k)) hw1
  have hlog_w : Nat.log 2 w = r + k := by
    apply le_antisymm
    · exact Nat.le_of_lt_succ ((Nat.log_lt_iff_lt_pow (by decide) hw_pos.ne').mpr hw2)
    · exact (Nat.le_log_iff_pow_le (by decide) hw_pos.ne').mpr hw1
  have hlog_fa : Nat.log 2 fa ≤ r := by
    calc Nat.log 2 fa ≤ Nat.log 2 (2 ^ r) := Nat.log_mono_right hfar
      _ = r := Nat.log_pow (by decide) r
  have hfw : fa * 2 ^ k ≤ w := by
    calc fa * 2 ^ k ≤ 2 ^ r * 2 ^ k := Nat.mul_le_mul_right (2 ^ k) hfar
      _ = 2 ^ (r + k) := (pow_add 2 r k).symm
      _ ≤ w := hw1
  set t := r - Nat.log 2 fa
  set R := r + k
  have hsub : Nat.log 2 w - (Nat.log 2 fa + k) = t := by omega
  have hfa_shift_lt : fa * 2 ^ (t + k) < 2 ^ (R + 1) := by
    have hlt : fa < 2 ^ (Nat.log 2 fa + 1) := Nat.lt_pow_succ_log_self (by decide) fa
    have hpow_eq : (Nat.log 2 fa + 1) + (t + k) = R + 1 := by omega
    calc fa * 2 ^ (t + k)
      _ < 2 ^ (Nat.log 2 fa + 1) * 2 ^ (t + k) :=
        Nat.mul_lt_mul_of_pos_right hlt (Nat.two_pow_pos (t + k))
      _ = 2 ^ (R + 1) := by rw [← pow_add, hpow_eq]
  have hcond :
      (fa * 2 ^ k ≤ fixedRansTopBits1 k w fa) ↔ fa * 2 ^ (t + k) ≤ w := by
    rw [fixedRansTopBits1_def, hsub, Nat.le_div_iff_mul_le (Nat.two_pow_pos t), mul_assoc,
      ← pow_add, add_comm k t]
  rw [fixedRansBitShift_eq_ite hfa hfw, hsub]
  rw [colletShift_def]
  split_ifs with h
  · have hle : fa * 2 ^ (t + k) ≤ w := hcond.mp h
    have hrewrite :
        w + t * 2 ^ (R + 1) - fa * 2 ^ (t + k) =
          t * 2 ^ (R + 1) + (w - fa * 2 ^ (t + k)) := by
      omega
    have hrem_lt : w - fa * 2 ^ (t + k) < 2 ^ (R + 1) := by omega
    rw [hrewrite, mul_comm t, Nat.mul_add_div (Nat.two_pow_pos (R + 1)),
      Nat.div_eq_of_lt hrem_lt, add_zero]
  · push Not at h
    have hlt : w < fa * 2 ^ (t + k) := by
      by_contra hge
      exact (not_le.mpr h) (hcond.mpr (not_lt.mp hge))
    have ht_pos : 0 < t := by
      by_contra ht0
      have ht_eq : t = 0 := by omega
      rw [ht_eq, zero_add] at hlt
      omega
    have hrewrite :
        w + t * 2 ^ (R + 1) - fa * 2 ^ (t + k) =
          (t - 1) * 2 ^ (R + 1) + (w + 2 ^ (R + 1) - fa * 2 ^ (t + k)) := by
      have ht_mul : t * 2 ^ (R + 1) = (t - 1) * 2 ^ (R + 1) + 2 ^ (R + 1) := by
        calc t * 2 ^ (R + 1) = ((t - 1) + 1) * 2 ^ (R + 1) := by
              rw [Nat.sub_add_cancel ht_pos]
          _ = (t - 1) * 2 ^ (R + 1) + 2 ^ (R + 1) := by rw [add_mul, one_mul]
      omega
    have hrem_lt : w + 2 ^ (R + 1) - fa * 2 ^ (t + k) < 2 ^ (R + 1) := by omega
    rw [hrewrite, mul_comm (t - 1), Nat.mul_add_div (Nat.two_pow_pos (R + 1)),
      Nat.div_eq_of_lt hrem_lt, add_zero]

/-- Shifting `w` right by `colletShift r k fa w` bits produces `fixedRansExtractTopBits k w fa`
whenever `0 < fa ≤ 2^r` and `2^{r+k} ≤ w < 2^{r+k+1}`. -/
theorem div_two_pow_colletShift_eq_fixedRansExtractTopBits {r k fa w : ℕ} (hfa : 0 < fa)
    (hfar : fa ≤ 2 ^ r) (hw1 : 2 ^ (r + k) ≤ w) (hw2 : w < 2 ^ (r + k + 1)) :
    w / 2 ^ colletShift r k fa w = fixedRansExtractTopBits k w fa := by
  have hfw : fa * 2 ^ k ≤ w := by
    calc fa * 2 ^ k ≤ 2 ^ r * 2 ^ k := Nat.mul_le_mul_right (2 ^ k) hfar
      _ = 2 ^ (r + k) := (pow_add 2 r k).symm
      _ ≤ w := hw1
  rw [colletShift_eq_fixedRansBitShift hfa hfar hw1 hw2,
    fixedRansExtractTopBits_eq_div_two_pow_fixedRansBitShift hfa hfw]

/-- Equivalence between the signed arithmetic-shift formula `colletShiftInt r k fa w` (covering
`d < 0` when `fa = 2^r`) and the natural-number formula `colletShift r k fa w`. -/
theorem colletShiftInt_eq_colletShift {r k fa w : ℕ} (hfa : 0 < fa) (hfar : fa ≤ 2 ^ r)
    (hw1 : 2 ^ (r + k) ≤ w) :
    colletShiftInt r k fa w = (colletShift r k fa w : ℤ) := by
  set t := r - Nat.log 2 fa
  set R := r + k
  have hlog_fa : Nat.log 2 fa ≤ r := by
    calc Nat.log 2 fa ≤ Nat.log 2 (2 ^ r) := Nat.log_mono_right hfar
      _ = r := Nat.log_pow (by decide) r
  have hfa_shift_le : fa * 2 ^ (t + k) ≤ w + t * 2 ^ (R + 1) := by
    by_cases ht0 : t = 0
    · have hlog_eq : Nat.log 2 fa = r := by omega
      have h2r_le : 2 ^ r ≤ fa := by
        rw [← hlog_eq]
        exact Nat.pow_log_le_self 2 hfa.ne'
      have hfa_eq : fa = 2 ^ r := le_antisymm hfar h2r_le
      rw [ht0, zero_add, hfa_eq, ← pow_add, zero_mul, add_zero]
      exact hw1
    · have ht_pos : 1 ≤ t := Nat.pos_of_ne_zero ht0
      have hlt : fa < 2 ^ (Nat.log 2 fa + 1) := Nat.lt_pow_succ_log_self (by decide) fa
      have hpow_eq : (Nat.log 2 fa + 1) + (t + k) = R + 1 := by omega
      have hfa_lt : fa * 2 ^ (t + k) < 2 ^ (R + 1) := by
        calc fa * 2 ^ (t + k)
          _ < 2 ^ (Nat.log 2 fa + 1) * 2 ^ (t + k) :=
            Nat.mul_lt_mul_of_pos_right hlt (Nat.two_pow_pos (t + k))
          _ = 2 ^ (R + 1) := by rw [← pow_add, hpow_eq]
      have hmul : 2 ^ (R + 1) ≤ t * 2 ^ (R + 1) := by
        calc 2 ^ (R + 1) = 1 * 2 ^ (R + 1) := (one_mul _).symm
          _ ≤ t * 2 ^ (R + 1) := Nat.mul_le_mul_right _ ht_pos
      omega
  have hnum_eq :
      (w : ℤ) + colletOffset r k fa =
        ((w + t * 2 ^ (R + 1) - fa * 2 ^ (t + k) : ℕ) : ℤ) := by
    rw [colletOffset_def]
    have hcast :
        ((fa * 2 ^ (t + k) : ℕ) : ℤ) ≤ ((w + t * 2 ^ (R + 1) : ℕ) : ℤ) := by
      exact_mod_cast hfa_shift_le
    rw [Int.ofNat_sub hfa_shift_le]
    push_cast
    ring
  rw [colletShiftInt_def, Int.shiftRight_eq_div_pow, hnum_eq, colletShift_def]
  change
    ((w + t * 2 ^ (R + 1) - fa * 2 ^ (t + k) : ℕ) : ℤ) / ((2 ^ (R + 1) : ℕ) : ℤ) =
      (((w + t * 2 ^ (R + 1) - fa * 2 ^ (t + k)) / 2 ^ (R + 1) : ℕ) : ℤ)
  rw [← Int.natCast_ediv]

/-- Correctness of the signed integer Collet bit-shift: for `0 < fa ≤ 2^r` and
`2^{r+k} ≤ w < 2^{r+k+1}`, `colletShiftInt r k fa w = (fixedRansBitShift k w fa : ℤ)`. -/
theorem colletShiftInt_eq_fixedRansBitShift {r k fa w : ℕ} (hfa : 0 < fa) (hfar : fa ≤ 2 ^ r)
    (hw1 : 2 ^ (r + k) ≤ w) (hw2 : w < 2 ^ (r + k + 1)) :
    colletShiftInt r k fa w = (fixedRansBitShift k w fa : ℤ) := by
  rw [colletShiftInt_eq_colletShift hfa hfar hw1,
    colletShift_eq_fixedRansBitShift hfa hfar hw1 hw2]

/-! ### Section 5, Algorithm 2: Natural-Number Unrolled Division Model (`k = 3`) -/

/-- The unrolled branchless division remainder and inverted-bit quotient accumulator of
Algorithm 2 for `k = 3`: given `x ∈ [8 fa, 16 fa)`, subtracts `8 fa` and then conditionally
subtracts `4 fa, 2 fa, fa` while accumulating the inverted quotient bits `q_inv ∈ [0, 8)`. -/
@[expose] def alg2DivRem (fa x : ℕ) : ℕ × ℕ :=
  let x3 := x - 8 * fa
  let b2 := if x3 < 4 * fa then 4 else 0
  let x2 := if 4 * fa ≤ x3 then x3 - 4 * fa else x3
  let b1 := if x2 < 2 * fa then 2 else 0
  let x1 := if 2 * fa ≤ x2 then x2 - 2 * fa else x2
  let b0 := if x1 < fa then 1 else 0
  let x0 := if fa ≤ x1 then x1 - fa else x1
  (x0, b2 + b1 + b0)

theorem alg2DivRem_def (fa x : ℕ) :
    alg2DivRem fa x =
      let x3 := x - 8 * fa
      let b2 := if x3 < 4 * fa then 4 else 0
      let x2 := if 4 * fa ≤ x3 then x3 - 4 * fa else x3
      let b1 := if x2 < 2 * fa then 2 else 0
      let x1 := if 2 * fa ≤ x2 then x2 - 2 * fa else x2
      let b0 := if x1 < fa then 1 else 0
      let x0 := if fa ≤ x1 then x1 - fa else x1
      (x0, b2 + b1 + b0) :=
  rfl

/-- The quotient `15 ^^^ q_inv` reconstructed by XORing the inverted quotient bits `q_inv` of
`alg2DivRem fa x` with `15` (`1111₂`). -/
@[expose] def alg2XorQuotient (fa x : ℕ) : ℕ :=
  15 ^^^ (alg2DivRem fa x).2

theorem alg2XorQuotient_def (fa x : ℕ) :
    alg2XorQuotient fa x = 15 ^^^ (alg2DivRem fa x).2 :=
  rfl

/-- The encoding function of Algorithm 2 for fixed accuracy `k = 3`, using Collet's shift `s` and
the unrolled division `alg2DivRem`. -/
@[expose] def alg2Encode {σ : ℕ} (r : ℕ) (f : Fin σ → ℕ) (w : ℕ) (a : Fin σ) : ℕ :=
  let s := colletShift r 3 (f a) w
  let x := w / 2 ^ s
  alg2XorQuotient (f a) x * 2 ^ r + cumFreq f a + (alg2DivRem (f a) x).1

theorem alg2Encode_def {σ : ℕ} (r : ℕ) (f : Fin σ → ℕ) (w : ℕ) (a : Fin σ) :
    alg2Encode r f w a =
      let s := colletShift r 3 (f a) w
      let x := w / 2 ^ s
      alg2XorQuotient (f a) x * 2 ^ r + cumFreq f a + (alg2DivRem (f a) x).1 :=
  rfl

/-- For any `q_inv < 8`, XOR with `15` (`1111₂`) equals `15 - q_inv`. -/
theorem fifteen_xor_eq_sub {q : ℕ} (hq : q < 8) :
    15 ^^^ q = 15 - q := by
  revert q
  decide

/-- Correctness of the unrolled division in Algorithm 2: for `0 < fa` and `8 · fa ≤ x < 16 · fa`,
`alg2XorQuotient fa x = x / fa` and `(alg2DivRem fa x).1 = x % fa`. -/
theorem alg2DivRem_correct {fa x : ℕ} (hfa : 0 < fa) (hx1 : fa * 2 ^ 3 ≤ x)
    (hx2 : x < fa * 2 ^ 4) :
    alg2XorQuotient fa x = x / fa ∧ (alg2DivRem fa x).1 = x % fa := by
  rw [alg2XorQuotient_def, alg2DivRem_def]
  dsimp only
  set x3 := x - 8 * fa
  set b2 := if x3 < 4 * fa then 4 else 0
  set x2 := if 4 * fa ≤ x3 then x3 - 4 * fa else x3
  set b1 := if x2 < 2 * fa then 2 else 0
  set x1 := if 2 * fa ≤ x2 then x2 - 2 * fa else x2
  set b0 := if x1 < fa then 1 else 0
  set x0 := if fa ≤ x1 then x1 - fa else x1
  have hb2 : b2 ≤ 4 := by dsimp only [b2]; split_ifs <;> omega
  have hb1 : b1 ≤ 2 := by dsimp only [b1]; split_ifs <;> omega
  have hb0 : b0 ≤ 1 := by dsimp only [b0]; split_ifs <;> omega
  have hq_lt : b2 + b1 + b0 < 8 := by omega
  rw [fifteen_xor_eq_sub hq_lt]
  have hx3 : 8 * fa + x3 = x ∧ x3 < 8 * fa := by omega
  have hx2 : (4 - b2) * fa + x2 = x3 ∧ x2 < 4 * fa := by
    dsimp only [b2, x2]
    split_ifs <;> omega
  have hx1_step : (2 - b1) * fa + x1 = x2 ∧ x1 < 2 * fa := by
    dsimp only [b1, x1]
    split_ifs <;> omega
  have hx0 : (1 - b0) * fa + x0 = x1 ∧ x0 < fa := by
    dsimp only [b0, x0]
    split_ifs <;> omega
  have hdecomp : (15 - (b2 + b1 + b0)) * fa + x0 = x := by
    have hcoeff : 15 - (b2 + b1 + b0) = 8 + (4 - b2) + (2 - b1) + (1 - b0) := by omega
    rw [hcoeff]
    linarith [hx3.1, hx2.1, hx1_step.1, hx0.1]
  have hrem : x0 < fa := hx0.2
  constructor
  · rw [← hdecomp, mul_comm _ fa, Nat.mul_add_div hfa, Nat.div_eq_of_lt hrem, add_zero]
  · rw [← hdecomp, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hrem]

/-- For `0 < f a ≤ 2^r` and any `(r + 4)`-bit state `2^{r+3} ≤ w < 2^{r+4}`, Algorithm 2 computes
`fixedRansEncodeTop r f a (fixedRansExtractTopBits 3 w (f a))`. -/
theorem alg2Encode_eq_fixedRansEncodeTop {σ : ℕ} {r : ℕ} {f : Fin σ → ℕ} {w : ℕ} {a : Fin σ}
    (hfa : 0 < f a) (hfar : f a ≤ 2 ^ r) (hw1 : 2 ^ (r + 3) ≤ w)
    (hw2 : w < 2 ^ (r + 3 + 1)) :
    alg2Encode r f w a =
      fixedRansEncodeTop r f a (fixedRansExtractTopBits 3 w (f a)) := by
  rw [alg2Encode_def, fixedRansEncodeTop_def]
  dsimp only
  rw [div_two_pow_colletShift_eq_fixedRansExtractTopBits hfa hfar hw1 hw2]
  have hfw : f a * 2 ^ 3 ≤ w := by
    calc f a * 2 ^ 3 ≤ 2 ^ r * 2 ^ 3 := Nat.mul_le_mul_right (2 ^ 3) hfar
      _ = 2 ^ (r + 3) := (pow_add 2 r 3).symm
      _ ≤ w := hw1
  have hx1 := mul_two_pow_le_fixedRansExtractTopBits hfa hfw
  have hx2 := fixedRansExtractTopBits_lt_mul_two_pow_succ hfa hfw
  rcases alg2DivRem_correct hfa hx1 hx2 with ⟨hq, hr⟩
  rw [hq, hr]

/-- Combining Algorithm 2's top-bit output `alg2Encode r f w a` with the
`s = colletShift r 3 (f a) w` output bits stored in the external stream recovers
`fixedRansPush 3 r f w a`. -/
theorem alg2Encode_mul_two_pow_colletShift_add_mod {σ : ℕ} {r : ℕ} {f : Fin σ → ℕ} {w : ℕ}
    {a : Fin σ} (hfa : 0 < f a) (hfar : f a ≤ 2 ^ r) (hw1 : 2 ^ (r + 3) ≤ w)
    (hw2 : w < 2 ^ (r + 3 + 1)) :
    alg2Encode r f w a * 2 ^ colletShift r 3 (f a) w + w % 2 ^ colletShift r 3 (f a) w =
      fixedRansPush 3 r f w a := by
  rw [fixedRansPush_def, alg2Encode_eq_fixedRansEncodeTop hfa hfar hw1 hw2,
    colletShift_eq_fixedRansBitShift hfa hfar hw1 hw2]

/-! ### Section 5, Algorithm 2: Literal Two's-Complement Bitmask Implementation on `BitVec` -/

private theorem nat_and_two_pow_eq (x k : ℕ) :
    x &&& 2 ^ k = if x.testBit k then 2 ^ k else 0 := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_and, Nat.testBit_two_pow]
  cases hk : x.testBit k <;> by_cases hkj : k = j
  · subst hkj; simp [hk]
  · simp [hkj]
  · subst hkj; simp [hk]
  · simp [hkj]

private theorem testBit_two_pow_sub_of_le {n y j : ℕ} (hy1 : 1 ≤ y) (hy2 : y ≤ 2 ^ j)
    (hj : j < n) :
    (2 ^ n - y).testBit j = true := by
  set m := n - j
  have hm : 1 ≤ m := Nat.sub_pos_of_lt hj
  have hpow : 2 ^ n = (2 ^ m - 1) * 2 ^ j + 2 ^ j := by
    have hm1 : 1 ≤ 2 ^ m := Nat.two_pow_pos m
    have hsplit : 2 ^ n = 2 ^ m * 2 ^ j := by
      rw [← pow_add, Nat.sub_add_cancel hj.le]
    rw [hsplit]
    calc 2 ^ m * 2 ^ j = ((2 ^ m - 1) + 1) * 2 ^ j := by rw [Nat.sub_add_cancel hm1]
      _ = (2 ^ m - 1) * 2 ^ j + 2 ^ j := by rw [add_mul, one_mul]
  have hdecomp : 2 ^ n - y = (2 ^ m - 1) * 2 ^ j + (2 ^ j - y) := by omega
  have hrem_lt : 2 ^ j - y < 2 ^ j := by omega
  have hdiv : (2 ^ n - y) / 2 ^ j = 2 ^ m - 1 := by
    rw [hdecomp, mul_comm (2 ^ m - 1), Nat.mul_add_div (Nat.two_pow_pos j),
      Nat.div_eq_of_lt hrem_lt, add_zero]
  have hpow_m : 2 ^ m = 2 * 2 ^ (m - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hm, pow_succ']
  have hpow_m_pos : 1 ≤ 2 ^ (m - 1) := Nat.two_pow_pos (m - 1)
  have hmod : (2 ^ n - y) / 2 ^ j % 2 = 1 := by
    rw [hdiv, hpow_m]
    omega
  rw [Nat.testBit_eq_decide_div_mod_eq, hmod]
  rfl

private theorem nat_mul_two_pow_succ_or_two_pow (m k : ℕ) :
    (m * 2 ^ (k + 1)) ||| 2 ^ k = m * 2 ^ (k + 1) + 2 ^ k := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_or, Nat.testBit_two_pow]
  have hL : m * 2 ^ (k + 1) = (2 * m) <<< k := by
    rw [Nat.shiftLeft_eq, pow_succ']
    ring
  have hR : m * 2 ^ (k + 1) + 2 ^ k = (2 * m + 1) <<< k := by
    rw [Nat.shiftLeft_eq, pow_succ']
    ring
  conv_lhs => rw [hL]
  conv_rhs => rw [hR]
  rw [Nat.testBit_shiftLeft, Nat.testBit_shiftLeft]
  rcases lt_trichotomy j k with hlt | rfl | hgt
  · have hge : ¬ (j ≥ k) := by omega
    have hne : k ≠ j := by omega
    simp [hge, hne]
  · have hbit : (2 * m + 1).testBit 0 = true := by
      rw [Nat.testBit_eq_decide_div_mod_eq, pow_zero, Nat.div_one]
      simp [Nat.add_mod]
    simp [hbit]
  · have hge : j ≥ k := hgt.le
    have hne : k ≠ j := by omega
    have hd_pos : 1 ≤ j - k := by omega
    have hpow_d : 2 ^ (j - k) = 2 * 2 ^ (j - k - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel hd_pos, pow_succ']
    have hdiv_eq : (2 * m) / 2 ^ (j - k) = (2 * m + 1) / 2 ^ (j - k) := by
      rw [hpow_d, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul]
      have h2m : (2 * m) / 2 = m := by omega
      have h2mp1 : (2 * m + 1) / 2 = m := by omega
      rw [h2m, h2mp1]
    have hbit_eq : (2 * m).testBit (j - k) = (2 * m + 1).testBit (j - k) := by
      simp only [Nat.testBit_eq_decide_div_mod_eq, hdiv_eq]
    simp [hge, hne, hbit_eq]

private theorem nat_mul_two_pow_xor (a b k : ℕ) :
    (a * 2 ^ k) ^^^ (b * 2 ^ k) = (a ^^^ b) * 2 ^ k := by
  simp only [← Nat.shiftLeft_eq]
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_xor, Nat.testBit_shiftLeft, Nat.testBit_shiftLeft, Nat.testBit_shiftLeft]
  by_cases hj : k ≤ j <;> simp [hj, Nat.testBit_xor]

/-- One iteration of lines 9–11 of Algorithm 2 (`\label{alg:rans}`) on `BitVec (r + 8)`:
computes `x₀ = x - (f_a <<< i)`, extracts bit `R + i` of `x₀` into `q` (where `R = r + 3`),
and conditionally updates `x := x₀` when `x₀ ≥ 0` in two's complement (`BitVec.sle 0 x₀`). -/
@[expose] def alg2BitStep (r fa : ℕ) (st : BitVec (r + 8) × BitVec (r + 8)) (i : ℕ) :
    BitVec (r + 8) × BitVec (r + 8) :=
  let R := r + 3
  let x0 := st.1 - BitVec.ofNat (r + 8) (fa <<< i)
  let q' := st.2 ||| (x0 &&& (BitVec.ofNat (r + 8) 1 <<< (R + i)))
  let x' := if BitVec.sle 0 x0 then x0 else st.1
  (x', q')

theorem alg2BitStep_def (r fa : ℕ) (st : BitVec (r + 8) × BitVec (r + 8)) (i : ℕ) :
    alg2BitStep r fa st i =
      let R := r + 3
      let x0 := st.1 - BitVec.ofNat (r + 8) (fa <<< i)
      let q' := st.2 ||| (x0 &&& (BitVec.ofNat (r + 8) 1 <<< (R + i)))
      let x' := if BitVec.sle 0 x0 then x0 else st.1
      (x', q') :=
  rfl

/-- Unrolled division loop (lines 6–12 of Algorithm 2, `\label{alg:rans}`) on `BitVec (r + 8)`:
initializes `x := x - (f_a <<< 3)` and `q := 0`, and runs `alg2BitStep` for `i = 2, 1, 0`,
returning `(rem, q)`. -/
@[expose] def alg2BitDivRem (r fa x : ℕ) : BitVec (r + 8) × BitVec (r + 8) :=
  let x3 := BitVec.ofNat (r + 8) x - BitVec.ofNat (r + 8) (fa <<< 3)
  let st2 := alg2BitStep r fa (x3, 0) 2
  let st1 := alg2BitStep r fa st2 1
  alg2BitStep r fa st1 0

theorem alg2BitDivRem_def (r fa x : ℕ) :
    alg2BitDivRem r fa x =
      let x3 := BitVec.ofNat (r + 8) x - BitVec.ofNat (r + 8) (fa <<< 3)
      let st2 := alg2BitStep r fa (x3, 0) 2
      let st1 := alg2BitStep r fa st2 1
      alg2BitStep r fa st1 0 :=
  rfl

/-- Literal two's-complement bitmask implementation of Algorithm 2 (`\label{alg:rans}`, `k = 3`)
on `BitVec (r + 8)`: shifts `w` right by the signed Collet shift `colletShiftInt r 3 (f a) w`,
runs `alg2BitDivRem`, and returns `((q ^^^ (15 <<< (r + 3))) >>> 3) + c_a + rem`. -/
@[expose] def alg2BitEncode {σ : ℕ} (r : ℕ) (f : Fin σ → ℕ) (w : ℕ) (a : Fin σ) :
    BitVec (r + 8) :=
  let s := colletShiftInt r 3 (f a) w
  let x := w >>> s.toNat
  let res := alg2BitDivRem r (f a) x
  ((res.2 ^^^ (BitVec.ofNat (r + 8) 15 <<< (r + 3))) >>> 3) +
    BitVec.ofNat (r + 8) (cumFreq f a) + res.1

theorem alg2BitEncode_def {σ : ℕ} (r : ℕ) (f : Fin σ → ℕ) (w : ℕ) (a : Fin σ) :
    alg2BitEncode r f w a =
      let s := colletShiftInt r 3 (f a) w
      let x := w >>> s.toNat
      let res := alg2BitDivRem r (f a) x
      ((res.2 ^^^ (BitVec.ofNat (r + 8) 15 <<< (r + 3))) >>> 3) +
        BitVec.ofNat (r + 8) (cumFreq f a) + res.1 :=
  rfl

private theorem alg2BitStep_spec {r fa i m : ℕ} (st : BitVec (r + 8) × BitVec (r + 8))
    (hfar : fa ≤ 2 ^ r) (hi : i ≤ 2) (hx : st.1.toNat < 2 ^ (r + 3))
    (hq : st.2.toNat = m * 2 ^ (r + 3 + i + 1)) :
    (alg2BitStep r fa st i).1.toNat =
        (if fa * 2 ^ i ≤ st.1.toNat then st.1.toNat - fa * 2 ^ i else st.1.toNat) ∧
      (alg2BitStep r fa st i).2.toNat =
        st.2.toNat + (if st.1.toNat < fa * 2 ^ i then 2 ^ (r + 3 + i) else 0) := by
  have hpow_i : 2 ^ i ≤ 2 ^ 2 := Nat.pow_le_pow_right (by decide) hi
  have hd_le : fa * 2 ^ i ≤ 2 ^ (r + 2) := by
    calc fa * 2 ^ i ≤ 2 ^ r * 2 ^ 2 := Nat.mul_le_mul hfar hpow_i
      _ = 2 ^ (r + 2) := (pow_add 2 r 2).symm
  have h2r2 : 2 ^ (r + 2) < 2 ^ (r + 7) :=
    Nat.pow_lt_pow_right (by decide) (by omega)
  have h2r3 : 2 ^ (r + 3) < 2 ^ (r + 7) :=
    Nat.pow_lt_pow_right (by decide) (by omega)
  have h2r7 : 2 * 2 ^ (r + 7) = 2 ^ (r + 8) := by
    rw [← pow_succ']
  have hd_lt_w : fa * 2 ^ i < 2 ^ (r + 8) := by omega
  have hx_lt_w : st.1.toNat < 2 ^ (r + 8) := by omega
  have hsub_nat : (BitVec.ofNat (r + 8) (fa <<< i)).toNat = fa * 2 ^ i := by
    rw [BitVec.toNat_ofNat, Nat.shiftLeft_eq, Nat.mod_eq_of_lt hd_lt_w]
  have hj_lt_w : r + 3 + i < r + 8 := by omega
  have hpow_j_lt : 2 ^ (r + 3 + i) < 2 ^ (r + 8) :=
    Nat.pow_lt_pow_right (by decide) hj_lt_w
  have h1_lt_w : 1 < 2 ^ (r + 8) := by
    rw [← pow_zero 2]
    exact Nat.pow_lt_pow_right (by decide) (by omega)
  have hmask_nat :
      (BitVec.ofNat (r + 8) 1 <<< (r + 3 + i)).toNat = 2 ^ (r + 3 + i) := by
    rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h1_lt_w,
      Nat.shiftLeft_eq, one_mul, Nat.mod_eq_of_lt hpow_j_lt]
  set x0 := st.1 - BitVec.ofNat (r + 8) (fa <<< i)
  have hx0_toNat : x0.toNat = (2 ^ (r + 8) - fa * 2 ^ i + st.1.toNat) % 2 ^ (r + 8) := by
    rw [BitVec.toNat_sub, hsub_nat]
  have h0_toInt : (0 : BitVec (r + 8)).toInt = 0 := by simp
  rw [alg2BitStep_def]
  dsimp only
  change
    (if BitVec.sle 0 x0 then x0 else st.1).toNat =
        (if fa * 2 ^ i ≤ st.1.toNat then st.1.toNat - fa * 2 ^ i else st.1.toNat) ∧
      (st.2 ||| (x0 &&& (BitVec.ofNat (r + 8) 1 <<< (r + 3 + i)))).toNat =
        st.2.toNat + (if st.1.toNat < fa * 2 ^ i then 2 ^ (r + 3 + i) else 0)
  by_cases hle : fa * 2 ^ i ≤ st.1.toNat
  · have hx0_val : x0.toNat = st.1.toNat - fa * 2 ^ i := by
      have hrew : 2 ^ (r + 8) - fa * 2 ^ i + st.1.toNat =
          2 ^ (r + 8) + (st.1.toNat - fa * 2 ^ i) := by omega
      rw [hx0_toNat, hrew, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
    have hx0_nonneg_cond : 2 * x0.toNat < 2 ^ (r + 8) := by omega
    have hx0_toInt : x0.toInt = (x0.toNat : ℤ) := by
      rw [BitVec.toInt_eq_toNat_cond]
      simp [hx0_nonneg_cond]
    have hsle : BitVec.sle 0 x0 = true := by
      rw [BitVec.sle_eq_decide, h0_toInt, hx0_toInt]
      simp
    have hx0_lt_j : x0.toNat < 2 ^ (r + 3 + i) := by
      have h1 : 2 ^ (r + 3) ≤ 2 ^ (r + 3 + i) :=
        Nat.pow_le_pow_right (by decide) (by omega)
      omega
    have hbit_false : x0.toNat.testBit (r + 3 + i) = false :=
      Nat.testBit_lt_two_pow hx0_lt_j
    have hand_zero : (x0 &&& (BitVec.ofNat (r + 8) 1 <<< (r + 3 + i))).toNat = 0 := by
      rw [BitVec.toNat_and, hmask_nat, nat_and_two_pow_eq, hbit_false]
      rfl
    have hor_eq :
        (st.2 ||| (x0 &&& (BitVec.ofNat (r + 8) 1 <<< (r + 3 + i)))).toNat = st.2.toNat := by
      rw [BitVec.toNat_or, hand_zero, Nat.or_zero]
    have hnot_lt : ¬ (st.1.toNat < fa * 2 ^ i) := by omega
    rw [hsle]
    simp [hle, hnot_lt, hx0_val, hor_eq]
  · have hlt : st.1.toNat < fa * 2 ^ i := by omega
    have hx0_val : x0.toNat = 2 ^ (r + 8) - (fa * 2 ^ i - st.1.toNat) := by
      have hrew : 2 ^ (r + 8) - fa * 2 ^ i + st.1.toNat =
          2 ^ (r + 8) - (fa * 2 ^ i - st.1.toNat) := by omega
      rw [hx0_toNat, hrew, Nat.mod_eq_of_lt (by omega)]
    have hx0_ge_low : 2 ^ (r + 8) - 2 ^ (r + 2) ≤ x0.toNat := by omega
    have hx0_neg_cond : ¬ (2 * x0.toNat < 2 ^ (r + 8)) := by omega
    have hx0_toInt : x0.toInt = (x0.toNat : ℤ) - ((2 ^ (r + 8) : ℕ) : ℤ) := by
      rw [BitVec.toInt_eq_toNat_cond]
      simp [hx0_neg_cond]
    have hx0_lt_2r8 : x0.toNat < 2 ^ (r + 8) := by omega
    have hsle : BitVec.sle 0 x0 = false := by
      rw [BitVec.sle_eq_decide, h0_toInt, hx0_toInt, decide_eq_false_iff_not, sub_nonneg]
      exact not_le_of_gt (by exact_mod_cast hx0_lt_2r8)
    have hy1 : 1 ≤ fa * 2 ^ i - st.1.toNat := by omega
    have hy2 : fa * 2 ^ i - st.1.toNat ≤ 2 ^ (r + 3 + i) := by
      have h1 : 2 ^ (r + 2) ≤ 2 ^ (r + 3 + i) :=
        Nat.pow_le_pow_right (by decide) (by omega)
      omega
    have hbit_true : x0.toNat.testBit (r + 3 + i) = true := by
      rw [hx0_val]
      exact testBit_two_pow_sub_of_le hy1 hy2 hj_lt_w
    have hand_pow : (x0 &&& (BitVec.ofNat (r + 8) 1 <<< (r + 3 + i))).toNat =
        2 ^ (r + 3 + i) := by
      rw [BitVec.toNat_and, hmask_nat, nat_and_two_pow_eq, hbit_true]
      rfl
    have hor_eq :
        (st.2 ||| (x0 &&& (BitVec.ofNat (r + 8) 1 <<< (r + 3 + i)))).toNat =
          st.2.toNat + 2 ^ (r + 3 + i) := by
      rw [BitVec.toNat_or, hand_pow, hq, nat_mul_two_pow_succ_or_two_pow]
    rw [hsle]
    simp [hle, hlt, hor_eq]

/-- Correctness of the literal two's-complement bitmask unrolled division `alg2BitDivRem`:
when `0 < fa ≤ 2^r` and `fa * 2^3 ≤ x < fa * 2^4`, the remainder `.1.toNat` equals `x % fa`
and the inverted quotient mask `.2.toNat` equals `(alg2DivRem fa x).2 * 2^{r+3}`. -/
theorem alg2BitDivRem_correct {r fa x : ℕ} (hfa : 0 < fa) (hfar : fa ≤ 2 ^ r)
    (hx1 : fa * 2 ^ 3 ≤ x) (hx2 : x < fa * 2 ^ 4) :
    (alg2BitDivRem r fa x).1.toNat = x % fa ∧
      (alg2BitDivRem r fa x).2.toNat = (alg2DivRem fa x).2 * 2 ^ (r + 3) := by
  have hx_lt_w : x < 2 ^ (r + 8) := by
    have hpow4 : 2 ^ 4 < 2 ^ 8 := Nat.pow_lt_pow_right (by decide) (by omega)
    calc x < fa * 2 ^ 4 := hx2
      _ ≤ 2 ^ r * 2 ^ 4 := Nat.mul_le_mul_right _ hfar
      _ = 2 ^ (r + 4) := (pow_add 2 r 4).symm
      _ < 2 ^ (r + 8) := Nat.pow_lt_pow_right (by decide) (by omega)
  have h8fa_lt_w : 8 * fa < 2 ^ (r + 8) := by omega
  set x3 := x - 8 * fa
  have hx3_lt : x3 < 8 * fa := by omega
  have hx3_lt_2r3 : x3 < 2 ^ (r + 3) := by
    calc x3 < 8 * fa := hx3_lt
      _ ≤ 8 * 2 ^ r := Nat.mul_le_mul_left 8 hfar
      _ = 2 ^ (r + 3) := by rw [show (8 : ℕ) = 2 ^ 3 by decide, mul_comm, ← pow_add]
  have hx3_bv_nat :
      (BitVec.ofNat (r + 8) x - BitVec.ofNat (r + 8) (fa <<< 3)).toNat = x3 := by
    rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.shiftLeft_eq,
      show fa * 2 ^ 3 = 8 * fa by ring, Nat.mod_eq_of_lt hx_lt_w,
      Nat.mod_eq_of_lt h8fa_lt_w]
    have hrew : 2 ^ (r + 8) - 8 * fa + x = 2 ^ (r + 8) + x3 := by omega
    rw [hrew, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
  set x3bv := BitVec.ofNat (r + 8) x - BitVec.ofNat (r + 8) (fa <<< 3)
  set st2 := alg2BitStep r fa (x3bv, 0) 2
  set st1 := alg2BitStep r fa st2 1
  set st0 := alg2BitStep r fa st1 0
  have hst2 := alg2BitStep_spec (r := r) (fa := fa) (i := 2) (m := 0) (x3bv, 0) hfar
    (by decide) (by simpa [hx3_bv_nat] using hx3_lt_2r3) (by simp)
  rw [hx3_bv_nat, show fa * 2 ^ 2 = 4 * fa by ring] at hst2
  set x2 := if 4 * fa ≤ x3 then x3 - 4 * fa else x3
  set b2 := if x3 < 4 * fa then 4 else 0
  have hst2_x : st2.1.toNat = x2 := hst2.1
  have hst2_q : st2.2.toNat = (b2 / 4) * 2 ^ (r + 3 + 1 + 1) := by
    have h0 : (0 : BitVec (r + 8)).toNat = 0 := BitVec.toNat_zero
    have hq_raw : st2.2.toNat = if x3 < 4 * fa then 2 ^ (r + 5) else 0 := by
      simpa [st2, h0] using hst2.2
    rw [hq_raw]
    dsimp only [b2]
    split_ifs <;> simp [show r + 3 + 1 + 1 = r + 5 by omega]
  have hx2_lt : x2 < 4 * fa := by dsimp only [x2]; split_ifs <;> omega
  have hx2_lt_2r3 : st2.1.toNat < 2 ^ (r + 3) := by
    rw [hst2_x]
    calc x2 < 4 * fa := hx2_lt
      _ ≤ 4 * 2 ^ r := Nat.mul_le_mul_left 4 hfar
      _ = 2 ^ (r + 2) := by rw [show (4 : ℕ) = 2 ^ 2 by decide, mul_comm, ← pow_add]
      _ < 2 ^ (r + 3) := Nat.pow_lt_pow_right (by decide) (by omega)
  have hst1 := alg2BitStep_spec (r := r) (fa := fa) (i := 1) (m := b2 / 4) st2 hfar
    (by decide) hx2_lt_2r3 hst2_q
  rw [hst2_x, show fa * 2 ^ 1 = 2 * fa by ring] at hst1
  set x1 := if 2 * fa ≤ x2 then x2 - 2 * fa else x2
  set b1 := if x2 < 2 * fa then 2 else 0
  have hst1_x : st1.1.toNat = x1 := hst1.1
  have hst1_q : st1.2.toNat = ((b2 + b1) / 2) * 2 ^ (r + 3 + 0 + 1) := by
    have hst2_q' : st2.2.toNat = b2 * 2 ^ (r + 3) := by
      rw [hst2_q]
      dsimp only [b2]
      split_ifs
      · rw [show 4 / 4 = 1 by decide, one_mul, show r + 3 + 1 + 1 = (r + 3) + 2 by omega,
          pow_add]
        ring
      · simp
    have hq_raw :
        st1.2.toNat = b2 * 2 ^ (r + 3) + (if x2 < 2 * fa then 2 ^ (r + 4) else 0) := by
      simpa [st1, hst2_q'] using hst1.2
    rw [hq_raw]
    dsimp only [b2, b1]
    split_ifs <;> simp [show r + 3 + 0 + 1 = (r + 3) + 1 by omega, pow_add] <;> ring
  have hx1_lt : x1 < 2 * fa := by dsimp only [x1]; split_ifs <;> omega
  have hx1_lt_2r3 : st1.1.toNat < 2 ^ (r + 3) := by
    rw [hst1_x]
    calc x1 < 2 * fa := hx1_lt
      _ ≤ 2 * 2 ^ r := Nat.mul_le_mul_left 2 hfar
      _ = 2 ^ (r + 1) := by rw [mul_comm, ← pow_succ]
      _ < 2 ^ (r + 3) := Nat.pow_lt_pow_right (by decide) (by omega)
  have hst0 := alg2BitStep_spec (r := r) (fa := fa) (i := 0) (m := (b2 + b1) / 2) st1 hfar
    (by decide) hx1_lt_2r3 hst1_q
  rw [hst1_x, pow_zero, mul_one] at hst0
  set x0 := if fa ≤ x1 then x1 - fa else x1
  set b0 := if x1 < fa then 1 else 0
  have hst0_x : st0.1.toNat = x0 := hst0.1
  have hst0_q : st0.2.toNat = (b2 + b1 + b0) * 2 ^ (r + 3) := by
    have hst1_q' : st1.2.toNat = (b2 + b1) * 2 ^ (r + 3) := by
      rw [hst1_q]
      dsimp only [b2, b1]
      split_ifs <;> simp [pow_add] <;> ring
    have hq_raw :
        st0.2.toNat = (b2 + b1) * 2 ^ (r + 3) + (if x1 < fa then 2 ^ (r + 3) else 0) := by
      simpa [st0, hst1_q'] using hst0.2
    rw [hq_raw]
    dsimp only [b0]
    split_ifs <;> ring
  have hnat := alg2DivRem_correct hfa hx1 hx2
  change st0.1.toNat = x % fa ∧ st0.2.toNat = (alg2DivRem fa x).2 * 2 ^ (r + 3)
  have hrem_eq : x0 = (alg2DivRem fa x).1 := by rw [alg2DivRem_def]
  have hq_eq : b2 + b1 + b0 = (alg2DivRem fa x).2 := by rw [alg2DivRem_def]
  rw [hst0_x, hst0_q, hrem_eq, ← hq_eq, hnat.2]
  exact ⟨rfl, rfl⟩

/-- Exact equivalence between the literal two's-complement bitmask Algorithm 2 `alg2BitEncode` on
`BitVec (r + 8)` and the natural-number formula `alg2Encode`. -/
theorem alg2BitEncode_toNat_eq_alg2Encode {σ : ℕ} {r : ℕ} {f : Fin σ → ℕ} {w : ℕ} {a : Fin σ}
    (hf : ∑ b : Fin σ, f b = 2 ^ r) (hfa : 0 < f a) (hw1 : 2 ^ (r + 3) ≤ w)
    (hw2 : w < 2 ^ (r + 4)) :
    (alg2BitEncode r f w a).toNat = alg2Encode r f w a := by
  have hfar : f a ≤ 2 ^ r := by
    rw [← hf]
    exact Finset.single_le_sum (fun b _ ↦ Nat.zero_le (f b)) (Finset.mem_univ a)
  have hs_int : colletShiftInt r 3 (f a) w = (colletShift r 3 (f a) w : ℤ) :=
    colletShiftInt_eq_colletShift hfa hfar hw1
  have hs_nat : (colletShiftInt r 3 (f a) w).toNat = colletShift r 3 (f a) w := by
    rw [hs_int, Int.toNat_natCast]
  set x := w >>> (colletShiftInt r 3 (f a) w).toNat
  have hx_eq : x = w / 2 ^ colletShift r 3 (f a) w := by
    dsimp only [x]
    rw [hs_nat, Nat.shiftRight_eq_div_pow]
  have hx_ext : x = fixedRansExtractTopBits 3 w (f a) := by
    rw [hx_eq]
    exact div_two_pow_colletShift_eq_fixedRansExtractTopBits hfa hfar hw1 hw2
  have hfw : f a * 2 ^ 3 ≤ w := by
    calc f a * 2 ^ 3 ≤ 2 ^ r * 2 ^ 3 := Nat.mul_le_mul_right (2 ^ 3) hfar
      _ = 2 ^ (r + 3) := (pow_add 2 r 3).symm
      _ ≤ w := hw1
  have hx1 : f a * 2 ^ 3 ≤ x := by
    rw [hx_ext]
    exact mul_two_pow_le_fixedRansExtractTopBits hfa hfw
  have hx2 : x < f a * 2 ^ 4 := by
    rw [hx_ext]
    exact fixedRansExtractTopBits_lt_mul_two_pow_succ hfa hfw
  have hdivrem := alg2BitDivRem_correct hfa hfar hx1 hx2
  have hnat := alg2DivRem_correct hfa hx1 hx2
  have h15_lt : 15 < 2 ^ (r + 8) := by
    have : 15 < 2 ^ 8 := by decide
    exact lt_of_lt_of_le this (Nat.pow_le_pow_right (by decide) (by omega))
  have h15_shift_lt : 15 * 2 ^ (r + 3) < 2 ^ (r + 8) := by
    calc 15 * 2 ^ (r + 3) < 2 ^ 4 * 2 ^ (r + 3) := by
          exact Nat.mul_lt_mul_of_pos_right (by decide) (Nat.two_pow_pos (r + 3))
      _ = 2 ^ (r + 7) := by rw [← pow_add, show 4 + (r + 3) = r + 7 by omega]
      _ < 2 ^ (r + 8) := Nat.pow_lt_pow_right (by decide) (by omega)
  have hmask15 :
      (BitVec.ofNat (r + 8) 15 <<< (r + 3)).toNat = 15 * 2 ^ (r + 3) := by
    rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h15_lt,
      Nat.shiftLeft_eq, Nat.mod_eq_of_lt h15_shift_lt]
  have hq_nat :
      (((alg2BitDivRem r (f a) x).2 ^^^
          (BitVec.ofNat (r + 8) 15 <<< (r + 3))) >>> 3).toNat =
        alg2XorQuotient (f a) x * 2 ^ r := by
    rw [BitVec.toNat_ushiftRight, BitVec.toNat_xor, hdivrem.2, hmask15, nat_mul_two_pow_xor,
      Nat.xor_comm _ 15, ← alg2XorQuotient_def, Nat.shiftRight_eq_div_pow,
      show r + 3 = r + 3 from rfl, pow_add, ← mul_assoc,
      Nat.mul_div_cancel _ (Nat.two_pow_pos 3)]
  have hcum_lt : cumFreq f a < 2 ^ (r + 8) := by
    have h1 := cumFreq_add_mod_lt_two_pow hfa hf x
    have h2 : 2 ^ r < 2 ^ (r + 8) := Nat.pow_lt_pow_right (by decide) (by omega)
    omega
  have htot_lt : alg2XorQuotient (f a) x * 2 ^ r + cumFreq f a + (alg2DivRem (f a) x).1 <
      2 ^ (r + 8) := by
    have hq_lt : alg2XorQuotient (f a) x < 2 ^ 4 := by
      rw [hnat.1]
      exact div_lt_two_pow_succ_of_lt_mul_two_pow_succ hfa hx2
    have hrem_eq : (alg2DivRem (f a) x).1 = x % f a := hnat.2
    have hlow_lt : cumFreq f a + (alg2DivRem (f a) x).1 < 2 ^ r := by
      rw [hrem_eq]
      exact cumFreq_add_mod_lt_two_pow hfa hf x
    have h2r4 : 2 ^ (r + 4) < 2 ^ (r + 8) := Nat.pow_lt_pow_right (by decide) (by omega)
    have hmul_le : alg2XorQuotient (f a) x * 2 ^ r + 2 ^ r ≤ 2 ^ (r + 4) := by
      calc alg2XorQuotient (f a) x * 2 ^ r + 2 ^ r
        _ = (alg2XorQuotient (f a) x + 1) * 2 ^ r := by ring
        _ ≤ 2 ^ 4 * 2 ^ r := Nat.mul_le_mul_right (2 ^ r) hq_lt
        _ = 2 ^ (r + 4) := by rw [← pow_add, Nat.add_comm 4 r]
    omega
  have hq_lt_w : alg2XorQuotient (f a) x * 2 ^ r < 2 ^ (r + 8) := by omega
  have hqcum_lt_w : alg2XorQuotient (f a) x * 2 ^ r + cumFreq f a < 2 ^ (r + 8) := by omega
  have htot_lt' : alg2XorQuotient (f a) x * 2 ^ r + cumFreq f a + x % f a < 2 ^ (r + 8) := by
    rw [← hnat.2]
    exact htot_lt
  rw [alg2BitEncode_def, alg2Encode_def]
  dsimp only
  rw [← hx_eq, BitVec.toNat_add, BitVec.toNat_add, hq_nat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt hcum_lt, Nat.mod_eq_of_lt hqcum_lt_w, hdivrem.1, hnat.2,
    Nat.mod_eq_of_lt htot_lt']

/-- For `∑ b, f b = 2^r`, `0 < f a`, and `2^{r+3} ≤ w < 2^{r+4}`, the literal two's-complement
bitmask implementation `alg2BitEncode` computes
`fixedRansEncodeTop r f a (fixedRansExtractTopBits 3 w (f a))`. -/
theorem alg2BitEncode_toNat_eq_fixedRansEncodeTop {σ : ℕ} {r : ℕ} {f : Fin σ → ℕ} {w : ℕ}
    {a : Fin σ} (hf : ∑ b : Fin σ, f b = 2 ^ r) (hfa : 0 < f a)
    (hw1 : 2 ^ (r + 3) ≤ w) (hw2 : w < 2 ^ (r + 4)) :
    (alg2BitEncode r f w a).toNat =
      fixedRansEncodeTop r f a (fixedRansExtractTopBits 3 w (f a)) := by
  have hfar : f a ≤ 2 ^ r := by
    rw [← hf]
    exact Finset.single_le_sum (fun b _ ↦ Nat.zero_le (f b)) (Finset.mem_univ a)
  rw [alg2BitEncode_toNat_eq_alg2Encode hf hfa hw1 hw2,
    alg2Encode_eq_fixedRansEncodeTop hfa hfar hw1 hw2]

/-- State-range preservation for Algorithm 2 (Section 5): when `∑ b, f b = 2^r`,
`0 < f a`, and `w ∈ [2^{r+3}, 2^{r+4})`, the output `x' = (alg2BitEncode r f w a).toNat`
again lies in `[2^{r+3}, 2^{r+4})`. -/
theorem alg2BitEncode_bounds {σ : ℕ} {r : ℕ} {f : Fin σ → ℕ} {w : ℕ} {a : Fin σ}
    (hf : ∑ b : Fin σ, f b = 2 ^ r) (hfa : 0 < f a) (hw1 : 2 ^ (r + 3) ≤ w)
    (hw2 : w < 2 ^ (r + 4)) :
    2 ^ (r + 3) ≤ (alg2BitEncode r f w a).toNat ∧
      (alg2BitEncode r f w a).toNat < 2 ^ (r + 4) := by
  have hfar : f a ≤ 2 ^ r := by
    rw [← hf]
    exact Finset.single_le_sum (fun b _ ↦ Nat.zero_le (f b)) (Finset.mem_univ a)
  have hfw : f a * 2 ^ 3 ≤ w := by
    calc f a * 2 ^ 3 ≤ 2 ^ r * 2 ^ 3 := Nat.mul_le_mul_right (2 ^ 3) hfar
      _ = 2 ^ (r + 3) := (pow_add 2 r 3).symm
      _ ≤ w := hw1
  rw [alg2BitEncode_toNat_eq_fixedRansEncodeTop hf hfa hw1 hw2]
  exact ⟨two_pow_add_le_fixedRansEncodeTop hfa (mul_two_pow_le_fixedRansExtractTopBits hfa hfw),
    fixedRansEncodeTop_lt_two_pow_add_succ hfa hf
      (fixedRansExtractTopBits_lt_mul_two_pow_succ hfa hfw)⟩

end Papers.arxiv_2201_02514
