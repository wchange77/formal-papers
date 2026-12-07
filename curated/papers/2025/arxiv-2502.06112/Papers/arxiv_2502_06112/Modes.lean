module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Martin Loncaric, Niels Jeppesen, Ben
   Zinberg, "Pcodec: Better Compression for Numerical Sequences", arXiv:2502.06112 (v1),
   https://arxiv.org/abs/2502.06112v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Data.Int.ModEq
public import Mathlib.Logic.Equiv.Defs

import Mathlib.Algebra.Order.Floor.Ring

/-!
# Pcodec Modes and Order-Preserving Latent Bijections

Formalization of Pcodec's four lossless compression modes and their latent-variable bijections
and order-preservation properties:

1. `PcoMode`: the four supported modes (`classic`, `intMult`, `floatMult`, `floatQuant`).
2. `Classic` mode on `(n + 1)`-bit IEEE-754 floating-point patterns (`classicFloatEncode`,
   `classicFloatDecode`, `classicFloatEquiv`, `ieeeBitLe`, `ieeeBitLt`), order-preservation
   theorems (`classicFloatEncode_le_iff`, `classicFloatEncode_lt_iff`), and the six concrete
   IEEE-754 float32 examples and order chain.
3. `Classic` mode on `(n + 1)`-bit two's-complement signed integers (`classicIntEncode`,
   `classicIntEncode_involutive`, `classicIntEquiv`, `classicIntEncode_lt_iff_slt`).
4. `IntMult` mode on `ℕ` and `ℤ` (`intMultNatEquiv`, `intMultIntEquiv`,
   `intMultIntEquiv_modEq`).
5. `FloatQuant` mode splitting `(1 + e + k + r)`-bit float patterns into a quantized
   `(1 + e + k)`-bit prefix and an `r`-bit discarded significand suffix (`floatQuantEquiv`).
6. `FloatMult` mode decomposing `ℝ` into `ℤ × Set.Ico (0 : ℝ) s` for `0 < s`
   (`floatMultEquiv`).

## Main declarations
- `Papers.arxiv_2502_06112.PcoMode`
- `Papers.arxiv_2502_06112.classicFloatEncode`
- `Papers.arxiv_2502_06112.classicFloatDecode`
- `Papers.arxiv_2502_06112.classicFloatEquiv`
- `Papers.arxiv_2502_06112.ieeeBitLe`
- `Papers.arxiv_2502_06112.ieeeBitLt`
- `Papers.arxiv_2502_06112.classicFloatEncode_le_iff`
- `Papers.arxiv_2502_06112.classicFloatEncode_lt_iff`
- `Papers.arxiv_2502_06112.classicIntEncode`
- `Papers.arxiv_2502_06112.classicIntEncode_involutive`
- `Papers.arxiv_2502_06112.classicIntEquiv`
- `Papers.arxiv_2502_06112.classicIntEncode_lt_iff_slt`
- `Papers.arxiv_2502_06112.intMultNatEquiv`
- `Papers.arxiv_2502_06112.intMultIntEquiv`
- `Papers.arxiv_2502_06112.intMultIntEquiv_modEq`
- `Papers.arxiv_2502_06112.floatQuantEquiv`
- `Papers.arxiv_2502_06112.floatMultEquiv`

## Source correspondence
- Section 2.1 (`\subsection{Modes}`), Table `\label{tab:modes}`, and Table
  `\label{tab:classic_float_examples}` of `arXiv:2502.06112v1` (Loncaric, Jeppesen, and
  Zinberg, 2025).

## Formalization Notes
None.
-/

@[expose] public section

namespace Papers.arxiv_2502_06112

/-! ### Supported Pcodec Modes -/

/-- The four lossless compression modes supported by Pcodec. -/
inductive PcoMode where
  | classic
  | intMult
  | floatMult
  | floatQuant
  deriving DecidableEq, Repr

/-! ### Bitvector Sign-Bit Helpers -/

private theorem nat_xor_two_pow_of_lt {a n : ℕ} (ha : a < 2 ^ n) :
    a ^^^ 2 ^ n = a + 2 ^ n := by
  have h1 : 2 ^ n + a = 2 ^ n ||| a := by
    simpa using Nat.two_pow_add_eq_or_of_lt ha 1
  rw [Nat.add_comm, h1]
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [Nat.testBit_xor, Nat.testBit_or, Nat.testBit_two_pow]
  by_cases hin : i < n
  · have hne : n ≠ i := Nat.ne_of_gt hin
    simp [hne]
  · by_cases heq : i = n
    · subst heq
      have hbit : a.testBit i = false := Nat.testBit_lt_two_pow ha
      simp [hbit]
    · have hni : n < i := lt_of_le_of_ne (Nat.le_of_not_lt hin) (Ne.symm heq)
      have hne : n ≠ i := Nat.ne_of_lt hni
      have ha_lt : a < 2 ^ i :=
        lt_of_lt_of_le ha (Nat.pow_le_pow_right Nat.zero_lt_two (le_of_lt hni))
      have hbit : a.testBit i = false := Nat.testBit_lt_two_pow ha_lt
      simp [hne, hbit]

private theorem signMask_toNat (n : ℕ) : (1#(n + 1) <<< n).toNat = 2 ^ n := by
  have h1 : 1 < 2 ^ (n + 1) := Nat.one_lt_two_pow (Nat.succ_ne_zero n)
  have h2 : 2 ^ n < 2 ^ (n + 1) := Nat.pow_lt_pow_right Nat.one_lt_two (Nat.lt_succ_self n)
  simp [BitVec.toNat_shiftLeft, Nat.mod_eq_of_lt h1, Nat.shiftLeft_eq, Nat.mod_eq_of_lt h2]

private theorem signMask_msb (n : ℕ) : (1#(n + 1) <<< n).msb = true := by
  rw [BitVec.msb_eq_true_iff_two_mul_ge, signMask_toNat, ← Nat.pow_succ']

private theorem toNat_xor_signMask_of_msb_false {n : ℕ} {x : BitVec (n + 1)}
    (hx : x.msb = false) :
    (x ^^^ (1#(n + 1) <<< n)).toNat = x.toNat + 2 ^ n := by
  have hlt2 : 2 * x.toNat < 2 ^ (n + 1) := BitVec.msb_eq_false_iff_two_mul_lt.mp hx
  rw [Nat.pow_succ'] at hlt2
  have hlt : x.toNat < 2 ^ n := by omega
  rw [BitVec.toNat_xor, signMask_toNat, nat_xor_two_pow_of_lt hlt]

private theorem toNat_xor_signMask_of_msb_true {n : ℕ} {x : BitVec (n + 1)}
    (hx : x.msb = true) :
    (x ^^^ (1#(n + 1) <<< n)).toNat = x.toNat - 2 ^ n := by
  have hge2 : 2 ^ (n + 1) ≤ 2 * x.toNat := BitVec.msb_eq_true_iff_two_mul_ge.mp hx
  have hlt2 : x.toNat < 2 ^ (n + 1) := x.isLt
  rw [Nat.pow_succ'] at hge2 hlt2
  have ha : x.toNat - 2 ^ n < 2 ^ n := by omega
  have hsub : (x.toNat - 2 ^ n) ^^^ 2 ^ n = x.toNat := by
    rw [nat_xor_two_pow_of_lt ha]
    omega
  rw [BitVec.toNat_xor, signMask_toNat]
  calc
    x.toNat ^^^ 2 ^ n = ((x.toNat - 2 ^ n) ^^^ 2 ^ n) ^^^ 2 ^ n := by rw [hsub]
    _ = (x.toNat - 2 ^ n) ^^^ (2 ^ n ^^^ 2 ^ n) := Nat.xor_assoc _ _ _
    _ = x.toNat - 2 ^ n := by simp

/-! ### `Classic` Mode for IEEE-754 Floating-Point Bit Representations -/

/-- Encodes an `(n + 1)`-bit IEEE-754 floating-point bit pattern into an order-preserving
unsigned latent by toggling the sign bit when `x.msb` is `false` and toggling all bits when
`x.msb` is `true`. -/
def classicFloatEncode {n : ℕ} (x : BitVec (n + 1)) : BitVec (n + 1) :=
  if x.msb then ~~~ x else x ^^^ (1#(n + 1) <<< n)

/-- Decodes an `(n + 1)`-bit unsigned latent back into an IEEE-754 floating-point bit pattern
by toggling the sign bit when `y.msb` is `true` and toggling all bits when `y.msb` is
`false`. -/
def classicFloatDecode {n : ℕ} (y : BitVec (n + 1)) : BitVec (n + 1) :=
  if y.msb then y ^^^ (1#(n + 1) <<< n) else ~~~ y

@[simp]
theorem classicFloatDecode_encode {n : ℕ} (x : BitVec (n + 1)) :
    classicFloatDecode (classicFloatEncode x) = x := by
  unfold classicFloatEncode classicFloatDecode
  cases hx : x.msb
  · simp [hx, BitVec.xor_assoc]
  · simp [hx]

@[simp]
theorem classicFloatEncode_decode {n : ℕ} (y : BitVec (n + 1)) :
    classicFloatEncode (classicFloatDecode y) = y := by
  unfold classicFloatEncode classicFloatDecode
  cases hy : y.msb
  · simp [hy]
  · simp [hy, BitVec.xor_assoc]

/-- Bijection between `(n + 1)`-bit IEEE-754 floating-point bit patterns and `(n + 1)`-bit
unsigned integer latents in `Classic` mode. -/
def classicFloatEquiv (n : ℕ) : BitVec (n + 1) ≃ BitVec (n + 1) where
  toFun := classicFloatEncode
  invFun := classicFloatDecode
  left_inv := classicFloatDecode_encode
  right_inv := classicFloatEncode_decode

@[simp]
theorem classicFloatEquiv_apply {n : ℕ} (x : BitVec (n + 1)) :
    classicFloatEquiv n x = classicFloatEncode x := rfl

@[simp]
theorem classicFloatEquiv_symm_apply {n : ℕ} (y : BitVec (n + 1)) :
    (classicFloatEquiv n).symm y = classicFloatDecode y := rfl

/-- Sign-magnitude total ordering on `(n + 1)`-bit IEEE-754 floating-point bit patterns:
negative sign bit (`true`) precedes nonnegative sign bit (`false`), nonnegative patterns are
ordered as unsigned integers (`x ≤ y`), and negative patterns are ordered reversely
(`y ≤ x`). -/
def ieeeBitLe {n : ℕ} (x y : BitVec (n + 1)) : Prop :=
  match x.msb, y.msb with
  | true, false => True
  | false, true => False
  | false, false => x ≤ y
  | true, true => y ≤ x

/-- Strict sign-magnitude ordering on `(n + 1)`-bit IEEE-754 floating-point bit patterns. -/
def ieeeBitLt {n : ℕ} (x y : BitVec (n + 1)) : Prop :=
  match x.msb, y.msb with
  | true, false => True
  | false, true => False
  | false, false => x < y
  | true, true => y < x

private theorem toNat_not_lt_of_msb_true {n : ℕ} {x : BitVec (n + 1)}
    (hx : x.msb = true) : (~~~ x).toNat < 2 ^ n := by
  have hge : 2 ^ (n + 1) ≤ 2 * x.toNat := BitVec.msb_eq_true_iff_two_mul_ge.mp hx
  have hpow : 2 ^ (n + 1) = 2 * 2 ^ n := Nat.pow_succ'
  rw [BitVec.toNat_not, hpow]
  generalize 2 ^ n = N at *
  omega

/-- `classicFloatEncode` preserves and reflects the IEEE-754 sign-magnitude ordering
`ieeeBitLe` as the standard unsigned bitvector ordering `≤`. -/
theorem classicFloatEncode_le_iff {n : ℕ} (x y : BitVec (n + 1)) :
    classicFloatEncode x ≤ classicFloatEncode y ↔ ieeeBitLe x y := by
  rw [BitVec.le_def]
  unfold classicFloatEncode ieeeBitLe
  cases hx : x.msb <;> cases hy : y.msb <;> simp only [Bool.false_eq_true, ↓reduceIte]
  · rw [toNat_xor_signMask_of_msb_false hx, toNat_xor_signMask_of_msb_false hy, BitVec.le_def]
    omega
  · have hylt : (~~~ y).toNat < 2 ^ n := toNat_not_lt_of_msb_true hy
    rw [toNat_xor_signMask_of_msb_false hx, iff_false]
    omega
  · have hxlt : (~~~ x).toNat < 2 ^ n := toNat_not_lt_of_msb_true hx
    rw [toNat_xor_signMask_of_msb_false hy, iff_true]
    omega
  · have hxlt : x.toNat < 2 ^ (n + 1) := x.isLt
    have hylt : y.toNat < 2 ^ (n + 1) := y.isLt
    rw [BitVec.toNat_not, BitVec.toNat_not, BitVec.le_def]
    omega

/-- `classicFloatEncode` preserves and reflects the strict IEEE-754 sign-magnitude ordering
`ieeeBitLt` as the standard strict unsigned bitvector ordering `<`. -/
theorem classicFloatEncode_lt_iff {n : ℕ} (x y : BitVec (n + 1)) :
    classicFloatEncode x < classicFloatEncode y ↔ ieeeBitLt x y := by
  rw [BitVec.lt_def]
  unfold classicFloatEncode ieeeBitLt
  cases hx : x.msb <;> cases hy : y.msb <;> simp only [Bool.false_eq_true, ↓reduceIte]
  · rw [toNat_xor_signMask_of_msb_false hx, toNat_xor_signMask_of_msb_false hy, BitVec.lt_def]
    omega
  · have hylt : (~~~ y).toNat < 2 ^ n := toNat_not_lt_of_msb_true hy
    rw [toNat_xor_signMask_of_msb_false hx, iff_false]
    omega
  · have hxlt : (~~~ x).toNat < 2 ^ n := toNat_not_lt_of_msb_true hx
    rw [toNat_xor_signMask_of_msb_false hy, iff_true]
    omega
  · have hxlt : x.toNat < 2 ^ (n + 1) := x.isLt
    have hylt : y.toNat < 2 ^ (n + 1) := y.isLt
    rw [BitVec.toNat_not, BitVec.toNat_not, BitVec.lt_def]
    omega

/-- Reflexivity of `ieeeBitLe`. -/
theorem ieeeBitLe_refl {n : ℕ} (x : BitVec (n + 1)) : ieeeBitLe x x := by
  rw [← classicFloatEncode_le_iff]
  exact BitVec.le_refl _

/-- Transitivity of `ieeeBitLe`. -/
theorem ieeeBitLe_trans {n : ℕ} {x y z : BitVec (n + 1)}
    (hxy : ieeeBitLe x y) (hyz : ieeeBitLe y z) : ieeeBitLe x z := by
  rw [← classicFloatEncode_le_iff] at hxy hyz ⊢
  exact BitVec.le_trans hxy hyz

/-- Antisymmetry of `ieeeBitLe`. -/
theorem ieeeBitLe_antisymm {n : ℕ} {x y : BitVec (n + 1)}
    (hxy : ieeeBitLe x y) (hyx : ieeeBitLe y x) : x = y := by
  rw [← classicFloatEncode_le_iff] at hxy hyx
  exact (classicFloatEquiv n).injective (BitVec.le_antisymm hxy hyx)

/-- Totality of `ieeeBitLe`. -/
theorem ieeeBitLe_total {n : ℕ} (x y : BitVec (n + 1)) : ieeeBitLe x y ∨ ieeeBitLe y x := by
  simp only [← classicFloatEncode_le_iff, BitVec.le_def]
  omega

/-- Strict order `ieeeBitLt` characterized in terms of `ieeeBitLe`. -/
theorem ieeeBitLt_iff_le_and_not_le {n : ℕ} (x y : BitVec (n + 1)) :
    ieeeBitLt x y ↔ ieeeBitLe x y ∧ ¬ ieeeBitLe y x := by
  simp only [← classicFloatEncode_lt_iff, ← classicFloatEncode_le_iff, BitVec.lt_def, BitVec.le_def]
  omega

/-- Concrete IEEE-754 float32 example: `-NaN` (`0xffffffff#32`) encodes to `0#32`. -/
theorem classicFloatEncode_negNaN : classicFloatEncode (0xffffffff#32) = 0#32 := by
  decide

/-- Concrete IEEE-754 float32 example: `-2.0` (`0xc0000000#32`) encodes to `0x3fffffff#32`. -/
theorem classicFloatEncode_negTwo : classicFloatEncode (0xc0000000#32) = 0x3fffffff#32 := by
  decide

/-- Concrete IEEE-754 float32 example: `-0.0` (`0x80000000#32`) encodes to `0x7fffffff#32`. -/
theorem classicFloatEncode_negZero : classicFloatEncode (0x80000000#32) = 0x7fffffff#32 := by
  decide

/-- Concrete IEEE-754 float32 example: `+0.0` (`0#32`) encodes to `0x80000000#32`. -/
theorem classicFloatEncode_posZero : classicFloatEncode (0#32) = 0x80000000#32 := by
  decide

/-- Concrete IEEE-754 float32 example: `+2.0` (`0x40000000#32`) encodes to `0xc0000000#32`. -/
theorem classicFloatEncode_posTwo : classicFloatEncode (0x40000000#32) = 0xc0000000#32 := by
  decide

/-- Concrete IEEE-754 float32 example: `+NaN` (`0x7fffffff#32`) encodes to `0xffffffff#32`. -/
theorem classicFloatEncode_posNaN : classicFloatEncode (0x7fffffff#32) = 0xffffffff#32 := by
  decide

/-- Strict IEEE-754 ordering chain across the six float32 benchmark values
`-NaN < -2.0 < -0.0 < +0.0 < +2.0 < +NaN` and their encoded unsigned latents. -/
theorem classicFloat32_order_chain :
    ieeeBitLt (0xffffffff#32) (0xc0000000#32) ∧
      ieeeBitLt (0xc0000000#32) (0x80000000#32) ∧
      ieeeBitLt (0x80000000#32) (0#32) ∧
      ieeeBitLt (0#32) (0x40000000#32) ∧
      ieeeBitLt (0x40000000#32) (0x7fffffff#32) ∧
      classicFloatEncode (0xffffffff#32) < classicFloatEncode (0xc0000000#32) ∧
      classicFloatEncode (0xc0000000#32) < classicFloatEncode (0x80000000#32) ∧
      classicFloatEncode (0x80000000#32) < classicFloatEncode (0#32) ∧
      classicFloatEncode (0#32) < classicFloatEncode (0x40000000#32) ∧
      classicFloatEncode (0x40000000#32) < classicFloatEncode (0x7fffffff#32) := by
  simp only [← classicFloatEncode_lt_iff]
  decide

/-! ### `Classic` Mode for Two's-Complement Signed Integers -/

/-- Encodes (and decodes) an `(n + 1)`-bit two's-complement signed integer into an
order-preserving `(n + 1)`-bit unsigned latent by toggling the sign bit. -/
def classicIntEncode {n : ℕ} (x : BitVec (n + 1)) : BitVec (n + 1) :=
  x ^^^ (1#(n + 1) <<< n)

/-- `classicIntEncode` is an involution on `(n + 1)`-bit vectors. -/
theorem classicIntEncode_involutive (n : ℕ) :
    Function.Involutive (@classicIntEncode n) := by
  intro x
  simp [classicIntEncode, BitVec.xor_assoc]

@[simp]
theorem classicIntEncode_classicIntEncode {n : ℕ} (x : BitVec (n + 1)) :
    classicIntEncode (classicIntEncode x) = x :=
  classicIntEncode_involutive n x

/-- Self-inverse bijection between `(n + 1)`-bit two's-complement signed integers and
`(n + 1)`-bit unsigned integer latents in `Classic` mode. -/
def classicIntEquiv (n : ℕ) : BitVec (n + 1) ≃ BitVec (n + 1) where
  toFun := classicIntEncode
  invFun := classicIntEncode
  left_inv := classicIntEncode_involutive n
  right_inv := classicIntEncode_involutive n

@[simp]
theorem classicIntEquiv_apply {n : ℕ} (x : BitVec (n + 1)) :
    classicIntEquiv n x = classicIntEncode x := rfl

@[simp]
theorem classicIntEquiv_symm_apply {n : ℕ} (y : BitVec (n + 1)) :
    (classicIntEquiv n).symm y = classicIntEncode y := rfl

private theorem toNat_classicIntEncode_eq {n : ℕ} (x : BitVec (n + 1)) :
    ((classicIntEncode x).toNat : ℤ) = x.toInt + (2 ^ n : ℤ) := by
  unfold classicIntEncode
  rw [BitVec.toInt_eq_msb_cond]
  cases hx : x.msb
  · simp [toNat_xor_signMask_of_msb_false hx]
  · have hge2 : 2 ^ (n + 1) ≤ 2 * x.toNat := BitVec.msb_eq_true_iff_two_mul_ge.mp hx
    rw [Nat.pow_succ'] at hge2
    have hge : 2 ^ n ≤ x.toNat := by omega
    rw [toNat_xor_signMask_of_msb_true hx, Int.ofNat_sub hge]
    simp only [↓reduceIte, Int.natCast_pow, Nat.cast_ofNat]
    ring

/-- `classicIntEncode` preserves and reflects the two's-complement signed strict order
`BitVec.slt` as the standard unsigned bitvector strict order `<`. -/
theorem classicIntEncode_lt_iff_slt {n : ℕ} (x y : BitVec (n + 1)) :
    classicIntEncode x < classicIntEncode y ↔ x.slt y := by
  rw [BitVec.slt_iff_toInt_lt, BitVec.lt_def, ← Int.ofNat_lt,
    toNat_classicIntEncode_eq, toNat_classicIntEncode_eq]
  omega

/-! ### `IntMult` Mode -/

@[simp]
theorem intMultNat_div_add_mod (m q : ℕ) (r : Fin m) :
    (q * m + r.1) / m = q := by
  have hm : 0 < m := lt_of_le_of_lt (Nat.zero_le r.1) r.isLt
  rw [Nat.mul_comm q m, Nat.mul_add_div hm, Nat.div_eq_of_lt r.isLt, Nat.add_zero]

@[simp]
theorem intMultNat_val_mod (m : ℕ) (r : Fin m) : r.1 % m = r.1 :=
  Nat.mod_eq_of_lt r.isLt

/-- Bijection in `IntMult` mode on `ℕ` decomposing `x` into quotient `x / m` and remainder
`x % m` for a positive multiplier `0 < m`. -/
def intMultNatEquiv (m : ℕ) (hm : 0 < m) : ℕ ≃ ℕ × Fin m where
  toFun x := (x / m, ⟨x % m, Nat.mod_lt x hm⟩)
  invFun qr := qr.1 * m + qr.2.1
  left_inv x := Nat.div_add_mod' x m
  right_inv qr := by
    rcases qr with ⟨q, r⟩
    ext
    · exact intMultNat_div_add_mod m q r
    · simp

@[simp]
theorem intMultNatEquiv_apply (m : ℕ) (hm : 0 < m) (x : ℕ) :
    intMultNatEquiv m hm x = (x / m, ⟨x % m, Nat.mod_lt x hm⟩) := rfl

@[simp]
theorem intMultNatEquiv_symm_apply (m : ℕ) (hm : 0 < m) (qr : ℕ × Fin m) :
    (intMultNatEquiv m hm).symm qr = qr.1 * m + qr.2.1 := rfl

/-- Left roundtrip identity for `intMultNatEquiv`. -/
theorem intMultNatEquiv_symm_apply_apply (m : ℕ) (hm : 0 < m) (x : ℕ) :
    (intMultNatEquiv m hm).symm (intMultNatEquiv m hm x) = x :=
  (intMultNatEquiv m hm).left_inv x

/-- Right roundtrip identity for `intMultNatEquiv`. -/
theorem intMultNatEquiv_apply_symm_apply (m : ℕ) (hm : 0 < m) (qr : ℕ × Fin m) :
    intMultNatEquiv m hm ((intMultNatEquiv m hm).symm qr) = qr :=
  (intMultNatEquiv m hm).right_inv qr

/-- Bound showing `(x % m).natAbs < m.natAbs` for `0 < m`. -/
theorem intMultInt_rem_lt {m : ℤ} (hm : 0 < m) (x : ℤ) :
    (x % m).natAbs < m.natAbs := by
  have hm0 : m ≠ 0 := ne_of_gt hm
  have hnonneg : 0 ≤ x % m := Int.emod_nonneg x hm0
  have hlt : x % m < m := Int.emod_lt_of_pos x hm
  rw [← Int.ofNat_lt, Int.natAbs_of_nonneg hnonneg, Int.natAbs_of_nonneg (le_of_lt hm)]
  exact hlt

private theorem fin_natAbs_coe_lt {m : ℤ} (hm : 0 < m) (r : Fin m.natAbs) :
    (r.1 : ℤ) < m := by
  have h1 : (r.1 : ℤ) < (m.natAbs : ℤ) := Int.ofNat_lt.mpr r.isLt
  rwa [Int.natAbs_of_nonneg (le_of_lt hm)] at h1

private theorem intMultInt_natAbs_emod {m : ℤ} (hm : 0 < m) (x : ℤ) :
    ((x % m).natAbs : ℤ) = x % m :=
  Int.natAbs_of_nonneg (Int.emod_nonneg x (ne_of_gt hm))

@[simp]
theorem intMultInt_ediv_add_emod {m : ℤ} (hm : 0 < m) (q : ℤ) (r : Fin m.natAbs) :
    (q * m + (r.1 : ℤ)) / m = q := by
  rw [Int.mul_add_ediv_right _ _ (ne_of_gt hm),
    Int.ediv_eq_zero_of_lt (Int.natCast_nonneg r.1) (fin_natAbs_coe_lt hm r), Int.add_zero]

@[simp]
theorem intMultInt_val_emod {m : ℤ} (hm : 0 < m) (r : Fin m.natAbs) :
    (r.1 : ℤ) % m = (r.1 : ℤ) :=
  Int.emod_eq_of_lt (Int.natCast_nonneg r.1) (fin_natAbs_coe_lt hm r)

/-- Bijection in `IntMult` mode on `ℤ` decomposing `x` into quotient `x / m` and nonnegative
remainder `(x % m).natAbs` for a positive multiplier `0 < m`. -/
def intMultIntEquiv (m : ℤ) (hm : 0 < m) : ℤ ≃ ℤ × Fin m.natAbs where
  toFun x := (x / m, ⟨(x % m).natAbs, intMultInt_rem_lt hm x⟩)
  invFun qr := qr.1 * m + (qr.2.1 : ℤ)
  left_inv x := by
    dsimp only
    rw [intMultInt_natAbs_emod hm x, Int.mul_comm]
    exact Int.mul_ediv_add_emod x m
  right_inv qr := by
    rcases qr with ⟨q, r⟩
    ext
    · exact intMultInt_ediv_add_emod hm q r
    · simp [hm]

@[simp]
theorem intMultIntEquiv_apply (m : ℤ) (hm : 0 < m) (x : ℤ) :
    intMultIntEquiv m hm x = (x / m, ⟨(x % m).natAbs, intMultInt_rem_lt hm x⟩) := rfl

@[simp]
theorem intMultIntEquiv_symm_apply (m : ℤ) (hm : 0 < m) (qr : ℤ × Fin m.natAbs) :
    (intMultIntEquiv m hm).symm qr = qr.1 * m + (qr.2.1 : ℤ) := rfl

/-- Left roundtrip identity for `intMultIntEquiv`. -/
theorem intMultIntEquiv_symm_apply_apply (m : ℤ) (hm : 0 < m) (x : ℤ) :
    (intMultIntEquiv m hm).symm (intMultIntEquiv m hm x) = x :=
  (intMultIntEquiv m hm).left_inv x

/-- Right roundtrip identity for `intMultIntEquiv`. -/
theorem intMultIntEquiv_apply_symm_apply (m : ℤ) (hm : 0 < m) (qr : ℤ × Fin m.natAbs) :
    intMultIntEquiv m hm ((intMultIntEquiv m hm).symm qr) = qr :=
  (intMultIntEquiv m hm).right_inv qr

/-- Any integer `x` is congruent modulo `m` to its `IntMult` remainder component. -/
theorem intMultIntEquiv_modEq (m : ℤ) (hm : 0 < m) (x : ℤ) :
    x ≡ (intMultIntEquiv m hm x).2.1 [ZMOD m] := by
  change x % m = (((x % m).natAbs : ℤ) % m)
  rw [intMultInt_natAbs_emod hm x, Int.emod_emod]

/-! ### `FloatQuant` Mode -/

@[simp]
theorem floatQuant_extractLsb'_append_left (e k r : ℕ)
    (q : BitVec (1 + e + k)) (s : BitVec r) :
    (q ++ s).extractLsb' r (1 + e + k) = q := by
  apply BitVec.eq_of_getLsbD_eq
  intro i
  rw [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  by_cases hi : i < 1 + e + k
  · simp [hi, show ¬ r + i < r by omega]
  · have hge : 1 + e + k ≤ i := by omega
    simp [hi, BitVec.getLsbD_of_ge q i hge]

@[simp]
theorem floatQuant_extractLsb'_append_right (e k r : ℕ)
    (q : BitVec (1 + e + k)) (s : BitVec r) :
    (q ++ s).extractLsb' 0 r = s := by
  apply BitVec.eq_of_getLsbD_eq
  intro i
  rw [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  by_cases hi : i < r
  · simp [hi]
  · have hge : r ≤ i := by omega
    simp [hi, BitVec.getLsbD_of_ge s i hge]

/-- Bijection in `FloatQuant` mode splitting an `(1 + e + k + r)`-bit IEEE-754 floating-point
bit pattern into its quantized `(1 + e + k)`-bit prefix and `r`-bit discarded significand
suffix. -/
def floatQuantEquiv (e k r : ℕ) :
    BitVec (1 + e + k + r) ≃ BitVec (1 + e + k) × BitVec r where
  toFun x := (x.extractLsb' r (1 + e + k), x.extractLsb' 0 r)
  invFun qs := qs.1 ++ qs.2
  left_inv x := BitVec.extractLsb'_append_extractLsb'
  right_inv qs := by
    rcases qs with ⟨q, s⟩
    ext : 1
    · exact floatQuant_extractLsb'_append_left e k r q s
    · exact floatQuant_extractLsb'_append_right e k r q s

@[simp]
theorem floatQuantEquiv_apply (e k r : ℕ) (x : BitVec (1 + e + k + r)) :
    floatQuantEquiv e k r x = (x.extractLsb' r (1 + e + k), x.extractLsb' 0 r) := rfl

@[simp]
theorem floatQuantEquiv_symm_apply (e k r : ℕ) (qs : BitVec (1 + e + k) × BitVec r) :
    (floatQuantEquiv e k r).symm qs = qs.1 ++ qs.2 := rfl

/-- Left roundtrip identity for `floatQuantEquiv`. -/
theorem floatQuantEquiv_symm_apply_apply (e k r : ℕ) (x : BitVec (1 + e + k + r)) :
    (floatQuantEquiv e k r).symm (floatQuantEquiv e k r x) = x :=
  (floatQuantEquiv e k r).left_inv x

/-- Right roundtrip identity for `floatQuantEquiv`. -/
theorem floatQuantEquiv_apply_symm_apply (e k r : ℕ) (qs : BitVec (1 + e + k) × BitVec r) :
    floatQuantEquiv e k r ((floatQuantEquiv e k r).symm qs) = qs :=
  (floatQuantEquiv e k r).right_inv qs

/-! ### `FloatMult` Mode -/

/-- Membership of the `FloatMult` residual `x - ⌊x / s⌋ * s` in `[0, s)` for `0 < s`. -/
theorem floatMult_rem_mem {s : ℝ} (hs : 0 < s) (x : ℝ) :
    x - (⌊x / s⌋ : ℝ) * s ∈ Set.Ico (0 : ℝ) s := by
  refine ⟨?_, ?_⟩
  · have hle : (⌊x / s⌋ : ℝ) * s ≤ x := (le_div_iff₀ hs).mp (Int.floor_le (x / s))
    linarith
  · have hlt : x < ((⌊x / s⌋ : ℝ) + 1) * s := (div_lt_iff₀ hs).mp (Int.lt_floor_add_one (x / s))
    linarith

@[simp]
theorem floatMult_floor_mul_add {s : ℝ} (hs : 0 < s) (q : ℤ) (r : Set.Ico (0 : ℝ) s) :
    ⌊((q : ℝ) * s + r.1) / s⌋ = q := by
  rcases r with ⟨r, hr0, hrs⟩
  have hdiv : ((q : ℝ) * s + r) / s = (q : ℝ) + r / s := by
    rw [add_div, mul_div_cancel_right₀ _ (ne_of_gt hs)]
  have hflr : ⌊r / s⌋ = 0 :=
    Int.floor_eq_zero_iff.mpr ⟨div_nonneg hr0 (le_of_lt hs), (div_lt_one hs).mpr hrs⟩
  rw [hdiv, Int.floor_intCast_add, hflr, add_zero]

/-- Bijection in `FloatMult` mode decomposing a real number `x` into an integer quotient
`⌊x / s⌋` and a remainder `x - ⌊x / s⌋ * s ∈ [0, s)` for a positive scale `0 < s`. -/
noncomputable def floatMultEquiv (s : ℝ) (hs : 0 < s) : ℝ ≃ ℤ × Set.Ico (0 : ℝ) s where
  toFun x := (⌊x / s⌋, ⟨x - (⌊x / s⌋ : ℝ) * s, floatMult_rem_mem hs x⟩)
  invFun qr := (qr.1 : ℝ) * s + qr.2.1
  left_inv x := by ring
  right_inv qr := by
    rcases qr with ⟨q, r⟩
    ext
    · exact floatMult_floor_mul_add hs q r
    · simp [floatMult_floor_mul_add hs q r]

@[simp]
theorem floatMultEquiv_apply (s : ℝ) (hs : 0 < s) (x : ℝ) :
    floatMultEquiv s hs x =
      (⌊x / s⌋, ⟨x - (⌊x / s⌋ : ℝ) * s, floatMult_rem_mem hs x⟩) := rfl

@[simp]
theorem floatMultEquiv_symm_apply (s : ℝ) (hs : 0 < s) (qr : ℤ × Set.Ico (0 : ℝ) s) :
    (floatMultEquiv s hs).symm qr = (qr.1 : ℝ) * s + qr.2.1 := rfl

/-- Left roundtrip identity for `floatMultEquiv`. -/
theorem floatMultEquiv_symm_apply_apply (s : ℝ) (hs : 0 < s) (x : ℝ) :
    (floatMultEquiv s hs).symm (floatMultEquiv s hs x) = x :=
  (floatMultEquiv s hs).left_inv x

/-- Right roundtrip identity for `floatMultEquiv`. -/
theorem floatMultEquiv_apply_symm_apply (s : ℝ) (hs : 0 < s) (qr : ℤ × Set.Ico (0 : ℝ) s) :
    floatMultEquiv s hs ((floatMultEquiv s hs).symm qr) = qr :=
  (floatMultEquiv s hs).right_inv qr

end Papers.arxiv_2502_06112
