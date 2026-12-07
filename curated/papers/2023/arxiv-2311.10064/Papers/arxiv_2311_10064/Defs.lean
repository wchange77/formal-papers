/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gleb Smirnov, Simon Karpenko, "Analyzing
   Deviations of Dyadic Lines in Fast Hough Transform", arXiv:2311.10064 (v1),
   https://arxiv.org/abs/2311.10064. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Order.Floor.Defs
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.LinearAlgebra.Matrix.Circulant
public import Mathlib.Probability.ProbabilityMassFunction.Constructions

import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Core Definitions for Dyadic Lines in the Fast Hough Transform

Definitions of basic dyadic lines, dyadic lines, ideal-line deviations, binary cyclic shift
operators, linear functionals, the associated circulant matrix, repeating binary fractions,
centered sawtooth and doubling maps, and the Nagaev twisted transfer operators for
`arXiv:2311.10064v1` (*Analyzing Deviations of Dyadic Lines in Fast Hough Transform*).

## Main declarations

1. **Dyadic lines and deviations**: `basicDyadicLine`, `dyadicLine`, `dyadicDeviation`,
   `basicDyadicError`, `dyadicDeviation_eq_sum_basicDyadicError`, and reflection symmetry
   `dyadicDeviation_reflect_left`.
2. **Binary vector representations and circulant matrix**: `bitVecOfNat`, `cyclicShiftVec`,
   `dyadicLinearFormMax`, `dyadicLinearFormVar`, `dyadicCirculantMat`, and the bit-shift formula
   `basicDyadicError_eq_dyadicLinearFormVar`.
3. **Dynamical and transfer operators**: `repeatingBinaryPoint`, `sawtoothCentered`,
   `doublingMap`, `charFunProduct`, `transferOpZero`, and `twistedTransferOp`.
4. **Uniform image probability space**: `uniformImagePMF`, `uniformImageMeasure`,
   `dyadicDeviationRV`, and `normalizedDeviationRV`.

## Source correspondence

- `main.tex` (`arXiv:2311.10064v1`):
  - Eq. (1.1) (`main.tex:111-113`): `basicDyadicLine`.
  - Eq. (1.2) (`main.tex:166-168`): `dyadicLine`.
  - Deviation `E(x, t)` (`main.tex:211`, `284`, `288`): `dyadicDeviation`, `basicDyadicError`,
    `dyadicDeviation_eq_sum_basicDyadicError`.
  - Eq. (2.1) (`main.tex:224-226`): `dyadicDeviation_reflect_left`.
  - Eqs. (2.3), (2.4), (3.2) (`main.tex:298-312`, `359`, `371-386`, `529`):
    `bitVecOfNat`, `cyclicShiftVec`, `dyadicLinearFormMax`, `dyadicLinearFormVar`,
    `basicDyadicError_eq_dyadicLinearFormVar`.
  - Eq. (3.3) (`main.tex:425-431`, `448`): `dyadicCirculantMat`.
  - Section 5 definitions (`main.tex:661-854`): `repeatingBinaryPoint`, `sawtoothCentered`,
    `doublingMap`, `charFunProduct`, `transferOpZero`, `twistedTransferOp`.
-/

@[expose] public section

namespace Papers.arxiv_2311_10064

noncomputable section

/-! ### Dyadic lines and deviations -/

/-- Basic dyadic line `D(x, 2^i) = round(2^i * x / (2^p - 1))` connecting `(0, 0)` to
`(2^p - 1, 2^i)`. -/
def basicDyadicLine (p i x : ℕ) : ℤ :=
  round (((2 : ℝ) ^ i * (x : ℝ)) / ((2 : ℝ) ^ p - 1))

theorem basicDyadicLine_def (p i x : ℕ) :
    basicDyadicLine p i x = round (((2 : ℝ) ^ i * (x : ℝ)) / ((2 : ℝ) ^ p - 1)) := rfl

/-- Dyadic line `D(x, t) = ∑_{i=0}^{p-1} t_i D(x, 2^i)` formed from the binary digits `t_i` of
`t`. -/
def dyadicLine (p x t : ℕ) : ℤ :=
  ∑ i ∈ Finset.range p, ((t.testBit i).toNat : ℤ) * basicDyadicLine p i x

theorem dyadicLine_def (p x t : ℕ) :
    dyadicLine p x t =
      ∑ i ∈ Finset.range p, ((t.testBit i).toNat : ℤ) * basicDyadicLine p i x := rfl

/-- Deviation `E(x, t) = D(x, t) - t * x / (2^p - 1)` of the dyadic line from the ideal line
`y = t * x / (2^p - 1)`. -/
def dyadicDeviation (p x t : ℕ) : ℝ :=
  (dyadicLine p x t : ℝ) - ((t : ℝ) * (x : ℝ)) / ((2 : ℝ) ^ p - 1)

theorem dyadicDeviation_def (p x t : ℕ) :
    dyadicDeviation p x t =
      (dyadicLine p x t : ℝ) - ((t : ℝ) * (x : ℝ)) / ((2 : ℝ) ^ p - 1) := rfl

/-- Elementary rounding error `E_i(x) = round(2^i * x / (2^p - 1)) - 2^i * x / (2^p - 1)` for the
`i`-th basic dyadic line. -/
def basicDyadicError (p i x : ℕ) : ℝ :=
  (basicDyadicLine p i x : ℝ) - ((2 : ℝ) ^ i * (x : ℝ)) / ((2 : ℝ) ^ p - 1)

theorem basicDyadicError_def (p i x : ℕ) :
    basicDyadicError p i x =
      (basicDyadicLine p i x : ℝ) - ((2 : ℝ) ^ i * (x : ℝ)) / ((2 : ℝ) ^ p - 1) := rfl

private lemma sum_testBit_toNat_mul_two_pow (p t : ℕ) (ht : t < 2 ^ p) :
    ∑ i ∈ Finset.range p, (t.testBit i).toNat * 2 ^ i = t := by
  induction p generalizing t with
  | zero =>
    have ht0 : t = 0 := Nat.lt_one_iff.mp (by simpa using ht)
    simp [ht0]
  | succ p ih =>
    rw [Finset.sum_range_succ']
    have hdiv : t / 2 < 2 ^ p := by
      rw [pow_succ'] at ht
      omega
    have hrec := ih (t / 2) hdiv
    have h0 : (t.testBit 0).toNat = t % 2 := by
      rw [Nat.testBit_zero]
      rcases Nat.mod_two_eq_zero_or_one t with hm | hm <;> simp [hm]
    have hshift : ∀ i, (t.testBit (i + 1)).toNat * 2 ^ (i + 1) =
        2 * (((t / 2).testBit i).toNat * 2 ^ i) := by
      intro i
      have hb : t.testBit (i + 1) = (t / 2).testBit i := by
        simp [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.div_div_eq_div_mul, pow_succ']
      rw [hb, pow_succ']
      ring
    simp_rw [hshift, ← Finset.mul_sum, hrec, h0]
    omega

/-- Analytic decomposition `E(x, t) = ∑_{i=0}^{p-1} t_i E_i(x)` for `t < 2^p`. -/
theorem dyadicDeviation_eq_sum_basicDyadicError {p x t : ℕ} (ht : t < 2 ^ p) :
    dyadicDeviation p x t =
      ∑ i ∈ Finset.range p, ((t.testBit i).toNat : ℝ) * basicDyadicError p i x := by
  rw [dyadicDeviation_def, dyadicLine_def]
  simp_rw [basicDyadicError_def, Int.cast_sum, Int.cast_mul, Int.cast_natCast, mul_sub,
    Finset.sum_sub_distrib]
  congr 1
  have hbits : (∑ i ∈ Finset.range p, ((t.testBit i).toNat : ℝ) * (2 : ℝ) ^ i) = (t : ℝ) := by
    exact_mod_cast sum_testBit_toNat_mul_two_pow p t ht
  have hfactor :
      (∑ i ∈ Finset.range p,
        ((t.testBit i).toNat : ℝ) * (((2 : ℝ) ^ i * (x : ℝ)) / ((2 : ℝ) ^ p - 1))) =
      (∑ i ∈ Finset.range p, ((t.testBit i).toNat : ℝ) * (2 : ℝ) ^ i) *
        ((x : ℝ) / ((2 : ℝ) ^ p - 1)) := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  rw [hfactor, hbits]
  ring

private lemma two_pow_sub_one_pos {p : ℕ} (hp : 1 ≤ p) : (0 : ℝ) < (2 : ℝ) ^ p - 1 := by
  have h1 : (2 : ℝ) ^ 1 ≤ (2 : ℝ) ^ p := by
    gcongr
    norm_num
  linarith

private lemma round_intCast_add_real (z : ℤ) (r : ℝ) : round ((z : ℝ) + r) = z + round r := by
  rw [round_eq, round_eq, add_assoc, Int.floor_intCast_add]

private lemma round_sub_self_reflect {r : ℝ} (hnot : ∀ k : ℤ, r ≠ (k : ℝ) + 1 / 2) :
    (round (1 - r) : ℝ) - (1 - r) = -((round r : ℝ) - r) := by
  have h1 : round (1 - r) = 1 + round (-r) := by
    have : (1 : ℝ) - r = ((1 : ℤ) : ℝ) + (-r) := by push_cast; ring
    rw [this, round_intCast_add_real]
  have hneg : round (-r) = -round r := by
    have hle0 : -(1 / 2 : ℝ) ≤ r - round r := by
      have hfl := Int.floor_le (r + 1 / 2)
      rw [← round_eq] at hfl
      linarith
    have hne : -(1 / 2 : ℝ) ≠ r - round r := by
      intro heq
      apply hnot (round r - 1)
      push_cast
      linarith
    have hlt : -(1 / 2 : ℝ) < r - round r := lt_of_le_of_ne hle0 hne
    have hle : r - round r ≤ 1 / 2 := by
      have hfl := Int.lt_floor_add_one (r + 1 / 2)
      rw [← round_eq] at hfl
      linarith
    apply round_eq_iff.mpr
    push_cast
    constructor <;> linarith
  rw [h1, hneg]
  push_cast
  ring

private lemma two_pow_mul_div_two_pow_sub_one_ne_half (p i x : ℕ) (k : ℤ) :
    ((2 : ℝ) ^ i * (x : ℝ)) / ((2 : ℝ) ^ p - 1) ≠ (k : ℝ) + 1 / 2 := by
  intro heq
  rcases eq_or_ne p 0 with rfl | hp
  · have hzero : ((2 : ℝ) ^ i * (x : ℝ)) / ((2 : ℝ) ^ 0 - 1) = 0 := by simp
    have hk : (k : ℝ) + 1 / 2 = 0 := hzero ▸ heq.symm
    have h2 : ((2 * k : ℤ) : ℝ) = -1 := by push_cast; linarith
    have h2z : 2 * k = -1 := by exact_mod_cast h2
    omega
  · have hden : (0 : ℝ) < (2 : ℝ) ^ p - 1 := two_pow_sub_one_pos (Nat.one_le_iff_ne_zero.mpr hp)
    have hmul : ((2 : ℝ) ^ i * (x : ℝ)) * 2 = (2 * (k : ℝ) + 1) * ((2 : ℝ) ^ p - 1) := by
      rw [div_eq_iff (ne_of_gt hden)] at heq
      linarith
    have hint : ((2 ^ i * x * 2 : ℕ) : ℝ) = (((2 * k + 1) * ((2 ^ p : ℤ) - 1) : ℤ) : ℝ) := by
      push_cast
      linarith
    have hintz : ((2 ^ i * x * 2 : ℕ) : ℤ) = (2 * k + 1) * ((2 ^ p : ℤ) - 1) := by
      exact_mod_cast hint
    have hodd : Odd ((2 ^ p : ℤ) - 1) := by
      have heven : Even ((2 : ℤ) ^ p) := Even.pow_of_ne_zero (by decide) hp
      exact heven.sub_odd odd_one
    have hodd_prod : Odd ((2 * k + 1) * ((2 ^ p : ℤ) - 1)) :=
      Odd.mul ⟨k, rfl⟩ hodd
    rw [← hintz] at hodd_prod
    have heven_lhs : Even (((2 ^ i * x * 2 : ℕ) : ℤ)) := ⟨(2 ^ i * x : ℕ), by push_cast; ring⟩
    exact (Int.not_even_iff_odd.mpr hodd_prod) heven_lhs

/-- Reflection symmetry `E(2^p - 1 - x, t) = -E(x, t)` for `1 ≤ p` and `x, t < 2^p`. -/
theorem dyadicDeviation_reflect_left {p x t : ℕ} (hp : 1 ≤ p) (hx : x < 2 ^ p) (ht : t < 2 ^ p) :
    dyadicDeviation p (2 ^ p - 1 - x) t = -dyadicDeviation p x t := by
  rw [dyadicDeviation_eq_sum_basicDyadicError ht, dyadicDeviation_eq_sum_basicDyadicError ht,
    ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← mul_neg]
  congr 1
  rw [basicDyadicError_def, basicDyadicError_def, basicDyadicLine_def, basicDyadicLine_def]
  have hden : (0 : ℝ) < (2 : ℝ) ^ p - 1 := two_pow_sub_one_pos hp
  have hxle : x ≤ 2 ^ p - 1 := Nat.le_sub_one_of_lt hx
  have hcast : ((2 ^ p - 1 - x : ℕ) : ℝ) = ((2 : ℝ) ^ p - 1) - (x : ℝ) := by
    rw [Nat.cast_sub hxle, Nat.cast_sub Nat.one_le_two_pow]
    push_cast
    ring
  have harg' : ((2 : ℝ) ^ i * ((2 ^ p - 1 - x : ℕ) : ℝ)) / ((2 : ℝ) ^ p - 1) =
      (((2 : ℤ) ^ i - 1 : ℤ) : ℝ) + (1 - ((2 : ℝ) ^ i * (x : ℝ)) / ((2 : ℝ) ^ p - 1)) := by
    rw [hcast]
    push_cast
    field_simp [ne_of_gt hden]
    ring
  rw [harg', round_intCast_add_real]
  have href := round_sub_self_reflect (two_pow_mul_div_two_pow_sub_one_ne_half p i x)
  push_cast
  linarith

/-! ### Binary vectors, cyclic shifts, and circulant matrix -/

/-- The `p`-bit binary vector `(x_0, ..., x_{p-1}) ∈ ℝ^p` of a natural number `x`, where
`x_i = (x.testBit i).toNat`. -/
def bitVecOfNat (p x : ℕ) : Fin p → ℝ :=
  fun i ↦ ((x.testBit i.val).toNat : ℝ)

@[simp]
theorem bitVecOfNat_apply (p x : ℕ) (i : Fin p) :
    bitVecOfNat p x i = ((x.testBit i.val).toNat : ℝ) := rfl

/-- Cyclic predecessor index `j ↦ (j - 1) mod p` on `Fin p`. -/
def finPredIdx (p : ℕ) (j : Fin p) : Fin p :=
  ⟨if j.val = 0 then p - 1 else j.val - 1, by
    rcases eq_or_ne j.val 0 with hj0 | hj0
    · simp only [hj0, ↓reduceIte]
      exact Nat.sub_lt (Nat.lt_of_le_of_lt (Nat.zero_le _) j.isLt) zero_lt_one
    · simp only [hj0, ↓reduceIte]
      exact Nat.lt_of_le_of_lt (Nat.sub_le _ _) j.isLt⟩

/-- Cyclic shift linear operator `P(x_0, x_1, ..., x_{p-1}) = (x_{p-1}, x_0, ..., x_{p-2})` on
`Fin p → ℝ`. -/
def cyclicShiftVec (p : ℕ) : (Fin p → ℝ) →ₗ[ℝ] (Fin p → ℝ) where
  toFun x j := x (finPredIdx p j)
  map_add' x y := by ext j; simp
  map_smul' c x := by ext j; simp

@[simp]
theorem cyclicShiftVec_apply (p : ℕ) (x : Fin p → ℝ) (j : Fin p) :
    cyclicShiftVec p x j = x (finPredIdx p j) := rfl

/-- Binary evaluation linear functional `ℓ_max(x) = ∑_{i=0}^{p-1} 2^i x_i` used in the
maximum-deviation analysis. -/
def dyadicLinearFormMax (p : ℕ) : (Fin p → ℝ) →ₗ[ℝ] ℝ where
  toFun x := ∑ i : Fin p, (2 : ℝ) ^ i.val * x i
  map_add' x y := by simp [mul_add, Finset.sum_add_distrib]
  map_smul' c x := by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ by ring

@[simp]
theorem dyadicLinearFormMax_apply (p : ℕ) (x : Fin p → ℝ) :
    dyadicLinearFormMax p x = ∑ i : Fin p, (2 : ℝ) ^ i.val * x i := rfl

/-- Centered binary fractional linear functional
`ℓ_var(x) = x_{p-1} - (2^p - 1)⁻¹ ∑_{i=0}^{p-1} 2^i x_i` used in the variance analysis. -/
def dyadicLinearFormVar (p : ℕ) : (Fin p → ℝ) →ₗ[ℝ] ℝ where
  toFun x :=
    (if h : 0 < p then x ⟨p - 1, Nat.sub_lt h zero_lt_one⟩ else 0) -
      ((2 : ℝ) ^ p - 1)⁻¹ * ∑ i : Fin p, (2 : ℝ) ^ i.val * x i
  map_add' x y := by
    split_ifs with h <;> simp [mul_add, Finset.sum_add_distrib] <;> ring
  map_smul' c x := by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    split_ifs with h
    · have hsum : (∑ i : Fin p, (2 : ℝ) ^ i.val * (c * x i)) =
          c * ∑ i : Fin p, (2 : ℝ) ^ i.val * x i := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ by ring
      rw [hsum]
      ring
    · have hsum : (∑ i : Fin p, (2 : ℝ) ^ i.val * (c * x i)) =
          c * ∑ i : Fin p, (2 : ℝ) ^ i.val * x i := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ by ring
      rw [hsum]
      ring

@[simp]
theorem dyadicLinearFormVar_apply {p : ℕ} (hp : 1 ≤ p) (x : Fin p → ℝ) :
    dyadicLinearFormVar p x =
      x ⟨p - 1, Nat.sub_lt hp zero_lt_one⟩ -
        ((2 : ℝ) ^ p - 1)⁻¹ * ∑ i : Fin p, (2 : ℝ) ^ i.val * x i := by
  simp [dyadicLinearFormVar, Nat.lt_of_lt_of_le zero_lt_one hp]

/-- Circulant matrix `A = ∑_{k=0}^{p-1} 2^{p-1-k} P^k` representing the quadratic form `a(y)` in
the maximum-deviation analysis. -/
def dyadicCirculantMat (p : ℕ) : Matrix (Fin p) (Fin p) ℝ :=
  Matrix.circulant (fun k : Fin p ↦ (2 : ℝ) ^ (p - 1 - k.val))

theorem dyadicCirculantMat_def (p : ℕ) :
    dyadicCirculantMat p = Matrix.circulant (fun k : Fin p ↦ (2 : ℝ) ^ (p - 1 - k.val)) := rfl

@[simp]
theorem dyadicCirculantMat_apply (p : ℕ) (i j : Fin p) :
    dyadicCirculantMat p i j = (2 : ℝ) ^ (p - 1 - (i - j).val) := rfl

private lemma dyadicLinearFormMax_bitVecOfNat {p x : ℕ} (hx : x < 2 ^ p) :
    dyadicLinearFormMax p (bitVecOfNat p x) = (x : ℝ) := by
  rw [dyadicLinearFormMax_apply]
  have hsum : (∑ i : Fin p, (2 : ℝ) ^ i.val * bitVecOfNat p x i) =
      ∑ k ∈ Finset.range p, (2 : ℝ) ^ k * ((x.testBit k).toNat : ℝ) := by
    simpa [bitVecOfNat_apply] using
      (Fin.sum_univ_eq_sum_range (fun k ↦ (2 : ℝ) ^ k * ((x.testBit k).toNat : ℝ)) p)
  rw [hsum]
  have hnat : ∑ k ∈ Finset.range p, 2 ^ k * (x.testBit k).toNat = x := by
    simpa [Nat.mul_comm] using sum_testBit_toNat_mul_two_pow p x hx
  exact_mod_cast hnat

private lemma dyadicLinearFormMax_cyclicShift_bitVec {p x : ℕ} (hp : 1 ≤ p) (hx : x < 2 ^ p) :
    dyadicLinearFormMax p (cyclicShiftVec p (bitVecOfNat p x)) =
      2 * (x : ℝ) - ((x.testBit (p - 1)).toNat : ℝ) * ((2 : ℝ) ^ p - 1) := by
  rcases eq_or_lt_of_le hp with rfl | hp1
  · simp only [dyadicLinearFormMax_apply, cyclicShiftVec_apply, bitVecOfNat_apply,
      Fin.sum_univ_one, Fin.val_zero, pow_zero, one_mul, Nat.sub_self]
    have hx2 : x < 2 := by simpa using hx
    interval_cases x <;> norm_num
  · rw [dyadicLinearFormMax_apply]
    have hrange :
        (∑ i : Fin p, (2 : ℝ) ^ i.val * cyclicShiftVec p (bitVecOfNat p x) i) =
        ∑ k ∈ Finset.range p,
          if hk : k < p then (2 : ℝ) ^ k * cyclicShiftVec p (bitVecOfNat p x) ⟨k, hk⟩ else 0 := by
      have h1 := Fin.sum_univ_eq_sum_range (fun k ↦
        if hk : k < p then (2 : ℝ) ^ k * cyclicShiftVec p (bitVecOfNat p x) ⟨k, hk⟩ else 0) p
      refine (Finset.sum_congr rfl fun i _ ↦ ?_).trans h1
      simp [i.isLt]
    rw [hrange]
    have hsum :
        (∑ k ∈ Finset.range p,
          if hk : k < p then (2 : ℝ) ^ k * cyclicShiftVec p (bitVecOfNat p x) ⟨k, hk⟩ else 0) =
        ∑ k ∈ Finset.range p,
          if k = 0 then ((x.testBit (p - 1)).toNat : ℝ)
          else 2 * ((2 : ℝ) ^ (k - 1) * ((x.testBit (k - 1)).toNat : ℝ)) := by
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hklt : k < p := Finset.mem_range.mp hk
      simp only [hklt, ↓reduceDIte, cyclicShiftVec_apply, bitVecOfNat_apply]
      rcases eq_or_ne k 0 with rfl | hk0
      · simp [finPredIdx]
      · simp only [finPredIdx, hk0, ↓reduceIte]
        have hpow : (2 : ℝ) ^ k = 2 * (2 : ℝ) ^ (k - 1) := by
          conv_lhs => rw [← Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hk0), pow_succ']
        rw [hpow]
        ring
    rw [hsum]
    conv_lhs => rw [← Nat.sub_add_cancel hp, Finset.sum_range_succ']
    simp only [Nat.add_sub_cancel, ite_true, Nat.add_eq_zero_iff, one_ne_zero, and_false, ite_false]
    rw [← Finset.mul_sum]
    have hbits : (∑ k ∈ Finset.range (p - 1), (2 : ℝ) ^ k * ((x.testBit k).toNat : ℝ)) =
        (x : ℝ) - ((x.testBit (p - 1)).toNat : ℝ) * (2 : ℝ) ^ (p - 1) := by
      have hfull : (∑ k ∈ Finset.range p, (2 : ℝ) ^ k * ((x.testBit k).toNat : ℝ)) = (x : ℝ) := by
        have h1 := dyadicLinearFormMax_bitVecOfNat hx
        rw [dyadicLinearFormMax_apply] at h1
        have h2 : (∑ i : Fin p, (2 : ℝ) ^ i.val * bitVecOfNat p x i) =
            ∑ k ∈ Finset.range p, (2 : ℝ) ^ k * ((x.testBit k).toNat : ℝ) := by
          simpa [bitVecOfNat_apply] using
            (Fin.sum_univ_eq_sum_range (fun k ↦ (2 : ℝ) ^ k * ((x.testBit k).toNat : ℝ)) p)
        linarith
      conv_lhs at hfull =>
        rw [← Nat.sub_add_cancel hp, Finset.sum_range_succ]
      linarith
    rw [hbits]
    have hp2 : (2 : ℝ) ^ p = 2 * (2 : ℝ) ^ (p - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel hp, pow_succ']
    rw [hp2]
    ring

private lemma cyclicShiftVec_iter_bitVecOfNat {p x : ℕ} (hp : 1 ≤ p) (hx : x < 2 ^ p) (i : ℕ) :
    ∃ y < 2 ^ p, (cyclicShiftVec p)^[i] (bitVecOfNat p x) = bitVecOfNat p y := by
  induction i with
  | zero => exact ⟨x, hx, rfl⟩
  | succ i ih =>
    rcases ih with ⟨y, hy, hEq⟩
    rw [Function.iterate_succ_apply', hEq]
    rcases eq_or_lt_of_le hp with rfl | hp1
    · refine ⟨y, hy, ?_⟩
      ext j
      fin_cases j
      simp [cyclicShiftVec_apply]
    · set b := (y.testBit (p - 1)).toNat
      set y' := 2 * (y % 2 ^ (p - 1)) + b
      have hmod : y % 2 ^ (p - 1) < 2 ^ (p - 1) := Nat.mod_lt _ (Nat.two_pow_pos _)
      have hb_le : b ≤ 1 := Bool.toNat_le _
      have hy' : y' < 2 ^ p := by
        have hp2 : 2 ^ p = 2 * 2 ^ (p - 1) := by
          conv_lhs => rw [← Nat.sub_add_cancel hp, pow_succ']
        omega
      refine ⟨y', hy', ?_⟩
      ext j
      rw [cyclicShiftVec_apply, bitVecOfNat_apply, bitVecOfNat_apply]
      rcases eq_or_ne j.val 0 with hj0 | hj0
      · have hpred0 : finPredIdx p j = ⟨p - 1, Nat.sub_lt hp zero_lt_one⟩ := by
          ext; simp [finPredIdx, hj0]
        rw [hpred0, hj0]
        have hy'0 : y'.testBit 0 = y.testBit (p - 1) := by
          simp only [y', b, Nat.testBit_zero]
          cases y.testBit (p - 1) <;> simp
        rw [hy'0]
      · have hpredk :
            finPredIdx p j = ⟨j.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) j.isLt⟩ := by
          ext; simp [finPredIdx, hj0]
        rw [hpredk]
        have hlt : j.val - 1 < p - 1 := by omega
        have hy'j : y'.testBit j.val = y.testBit (j.val - 1) := by
          have hj_eq : j.val = (j.val - 1) + 1 :=
            (Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hj0)).symm
          have hdiv2 : y' / 2 = y % 2 ^ (p - 1) := by
            simp only [y']
            omega
          have hbit1 : y'.testBit j.val = (y % 2 ^ (p - 1)).testBit (j.val - 1) := by
            rw [hj_eq]
            simp [Nat.testBit, Nat.shiftRight_eq_div_pow, pow_succ', ← Nat.div_div_eq_div_mul,
              hdiv2]
          rw [hbit1, Nat.testBit_mod_two_pow]
          simp [hlt]
        rw [hy'j]

private lemma round_nat_div_two_pow_sub_one {p y : ℕ} (hp : 1 ≤ p) (hy : y < 2 ^ p) :
    round ((y : ℝ) / ((2 : ℝ) ^ p - 1)) = ((y.testBit (p - 1)).toNat : ℤ) := by
  have hden : (0 : ℝ) < (2 : ℝ) ^ p - 1 := two_pow_sub_one_pos hp
  have hbit : y.testBit (p - 1) = decide (2 ^ (p - 1) ≤ y) := by
    simp only [Nat.testBit, Nat.shiftRight_eq_div_pow]
    rcases lt_or_ge y (2 ^ (p - 1)) with hlt | hge
    · have hdiv0 : y / 2 ^ (p - 1) = 0 := Nat.div_eq_of_lt hlt
      simp [hdiv0, not_le.mpr hlt]
    · have hdiv1 : y / 2 ^ (p - 1) = 1 := by
        have hlt2 : y / 2 ^ (p - 1) < 2 := by
          rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)]
          have hp2 : 2 ^ p = 2 * 2 ^ (p - 1) := by
            conv_lhs => rw [← Nat.sub_add_cancel hp, pow_succ']
          omega
        have h1 : 1 ≤ y / 2 ^ (p - 1) :=
          (Nat.le_div_iff_mul_le (Nat.two_pow_pos _)).mpr (by simpa using hge)
        omega
      simp [hdiv1, hge]
  cases h : y.testBit (p - 1)
  · rw [h] at hbit
    have hlt : y < 2 ^ (p - 1) := by
      by_contra hge
      simp [not_lt.mp hge] at hbit
    have h2y : (2 : ℝ) * (y : ℝ) < (2 : ℝ) ^ p - 1 := by
      have hp2 : (2 : ℝ) ^ p = 2 * (2 : ℝ) ^ (p - 1) := by
        conv_lhs => rw [← Nat.sub_add_cancel hp, pow_succ']
      have hyle : y + 1 ≤ 2 ^ (p - 1) := hlt
      have hyr : (y : ℝ) + 1 ≤ (2 : ℝ) ^ (p - 1) := by exact_mod_cast hyle
      linarith
    apply round_eq_iff.mpr
    simp only [Bool.toNat_false, CharP.cast_eq_zero, Set.mem_Ico]
    rw [le_div_iff₀ hden, div_lt_iff₀ hden]
    constructor <;> linarith
  · rw [h] at hbit
    have hge : 2 ^ (p - 1) ≤ y := by
      by_contra hlt
      simp [hlt] at hbit
    have h2y : (2 : ℝ) ^ p - 1 < (2 : ℝ) * (y : ℝ) := by
      have hp2 : (2 : ℝ) ^ p = 2 * (2 : ℝ) ^ (p - 1) := by
        conv_lhs => rw [← Nat.sub_add_cancel hp, pow_succ']
      have hyr : (2 : ℝ) ^ (p - 1) ≤ (y : ℝ) := by exact_mod_cast hge
      linarith
    have hyle : (y : ℝ) ≤ (2 : ℝ) ^ p - 1 := by
      have hy1 : y ≤ 2 ^ p - 1 := Nat.le_sub_one_of_lt hy
      have hyr : (y : ℝ) ≤ ((2 ^ p - 1 : ℕ) : ℝ) := by exact_mod_cast hy1
      rwa [Nat.cast_sub Nat.one_le_two_pow, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one] at hyr
    apply round_eq_iff.mpr
    simp only [Bool.toNat_true, Nat.cast_one, Set.mem_Ico]
    rw [le_div_iff₀ hden, div_lt_iff₀ hden]
    constructor <;> linarith

private lemma basicDyadicError_step {p i x y : ℕ} (hp : 1 ≤ p) (hy : y < 2 ^ p)
    (hstep : basicDyadicError p i x = dyadicLinearFormVar p (bitVecOfNat p y)) :
    basicDyadicError p (i + 1) x =
      dyadicLinearFormVar p (cyclicShiftVec p (bitVecOfNat p y)) := by
  have hden : (0 : ℝ) < (2 : ℝ) ^ p - 1 := two_pow_sub_one_pos hp
  rcases cyclicShiftVec_iter_bitVecOfNat hp hy 1 with ⟨y', hy', hshift⟩
  simp only [Function.iterate_one] at hshift
  rw [hshift]
  have hform_y : dyadicLinearFormVar p (bitVecOfNat p y) =
      ((y.testBit (p - 1)).toNat : ℝ) - (y : ℝ) / ((2 : ℝ) ^ p - 1) := by
    rw [dyadicLinearFormVar_apply hp, bitVecOfNat_apply, div_eq_inv_mul]
    congr 2
    have hmax := dyadicLinearFormMax_bitVecOfNat hy
    rwa [dyadicLinearFormMax_apply] at hmax
  have hform_y' : dyadicLinearFormVar p (bitVecOfNat p y') =
      ((y'.testBit (p - 1)).toNat : ℝ) - (y' : ℝ) / ((2 : ℝ) ^ p - 1) := by
    rw [dyadicLinearFormVar_apply hp, bitVecOfNat_apply, div_eq_inv_mul]
    congr 2
    have hmax := dyadicLinearFormMax_bitVecOfNat hy'
    rwa [dyadicLinearFormMax_apply] at hmax
  have hy'_eq : (y' : ℝ) =
      2 * (y : ℝ) - ((y.testBit (p - 1)).toNat : ℝ) * ((2 : ℝ) ^ p - 1) := by
    have h1 := dyadicLinearFormMax_bitVecOfNat hy'
    have h2 := dyadicLinearFormMax_cyclicShift_bitVec hp hy
    rw [hshift] at h2
    linarith
  let r : ℝ := ((2 : ℝ) ^ i * (x : ℝ)) / ((2 : ℝ) ^ p - 1)
  let b : ℤ := ((y.testBit (p - 1)).toNat : ℤ)
  have hb : (b : ℝ) = ((y.testBit (p - 1)).toNat : ℝ) := by simp [b]
  have hr_eq : r = ((round r - b : ℤ) : ℝ) + (y : ℝ) / ((2 : ℝ) ^ p - 1) := by
    have hstep' :
        (round r : ℝ) - r = ((y.testBit (p - 1)).toNat : ℝ) - (y : ℝ) / ((2 : ℝ) ^ p - 1) := by
      rw [← hform_y, ← hstep, basicDyadicError_def, basicDyadicLine_def]
    push_cast
    linarith
  have h2r_eq : ((2 : ℝ) ^ (i + 1) * (x : ℝ)) / ((2 : ℝ) ^ p - 1) =
      ((2 * (round r - b) + b : ℤ) : ℝ) + (y' : ℝ) / ((2 : ℝ) ^ p - 1) := by
    have hden_ne : (2 : ℝ) ^ p - 1 ≠ 0 := ne_of_gt hden
    calc
      ((2 : ℝ) ^ (i + 1) * (x : ℝ)) / ((2 : ℝ) ^ p - 1)
        = 2 * r := by simp only [r, pow_succ']; ring
      _ = 2 * (((round r - b : ℤ) : ℝ) + (y : ℝ) / ((2 : ℝ) ^ p - 1)) := by
          conv_lhs => rw [hr_eq]
      _ = ((2 * (round r - b) + b : ℤ) : ℝ) +
            (2 * (y : ℝ) - (b : ℝ) * ((2 : ℝ) ^ p - 1)) / ((2 : ℝ) ^ p - 1) := by
          push_cast
          field_simp [hden_ne]
          ring
      _ = ((2 * (round r - b) + b : ℤ) : ℝ) + (y' : ℝ) / ((2 : ℝ) ^ p - 1) := by
          rw [hb, hy'_eq]
  rw [basicDyadicError_def, basicDyadicLine_def, h2r_eq, round_intCast_add_real,
    round_nat_div_two_pow_sub_one hp hy', hform_y']
  push_cast
  ring

/-- Representation `E_i(x) = ℓ_var(P^i(bits_p(x)))` connecting the `i`-th basic rounding error to
the `i`-th cyclic shift of the binary vector of `x`. -/
theorem basicDyadicError_eq_dyadicLinearFormVar {p x i : ℕ} (hp : 1 ≤ p) (hx : x < 2 ^ p) :
    basicDyadicError p i x = dyadicLinearFormVar p ((cyclicShiftVec p)^[i] (bitVecOfNat p x)) := by
  induction i with
  | zero =>
    simp only [Function.iterate_zero, id_eq]
    rw [basicDyadicError_def, basicDyadicLine_def, dyadicLinearFormVar_apply hp, bitVecOfNat_apply]
    simp only [pow_zero, one_mul]
    rw [round_nat_div_two_pow_sub_one hp hx]
    push_cast
    congr 1
    rw [div_eq_inv_mul]
    congr 1
    have hmax := dyadicLinearFormMax_bitVecOfNat hx
    rw [dyadicLinearFormMax_apply] at hmax
    exact hmax.symm
  | succ i ih =>
    rcases cyclicShiftVec_iter_bitVecOfNat hp hx i with ⟨y, hy, hEq⟩
    rw [Function.iterate_succ_apply', hEq]
    apply basicDyadicError_step hp hy
    rwa [hEq] at ih

/-! ### Dynamical maps and Nagaev transfer operators -/

/-- Repeating binary fraction `j / (2^p - 1)` in `Δ_p ⊂ [0, 1]`. -/
def repeatingBinaryPoint (p j : ℕ) : ℝ :=
  (j : ℝ) / ((2 : ℝ) ^ p - 1)

theorem repeatingBinaryPoint_def (p j : ℕ) :
    repeatingBinaryPoint p j = (j : ℝ) / ((2 : ℝ) ^ p - 1) := rfl

/-- Centered sawtooth function `f(x) = -x` for `x < 1/2` and `f(x) = 1 - x` for `x ≥ 1/2`. -/
def sawtoothCentered (x : ℝ) : ℝ :=
  if x < (1 / 2 : ℝ) then -x else 1 - x

theorem sawtoothCentered_def (x : ℝ) :
    sawtoothCentered x = if x < (1 / 2 : ℝ) then -x else 1 - x := rfl

theorem sawtoothCentered_of_lt {x : ℝ} (hx : x < (1 / 2 : ℝ)) :
    sawtoothCentered x = -x := by
  rw [sawtoothCentered_def]
  split_ifs
  rfl

theorem sawtoothCentered_of_ge {x : ℝ} (hx : (1 / 2 : ℝ) ≤ x) :
    sawtoothCentered x = 1 - x := by
  rw [sawtoothCentered_def]
  split_ifs
  · linarith
  · rfl

/-- Doubling map `T(x) = fract(2 * x)` on `[0, 1]`. -/
def doublingMap (x : ℝ) : ℝ :=
  Int.fract (2 * x)

theorem doublingMap_def (x : ℝ) :
    doublingMap x = Int.fract (2 * x) := rfl

/-- Product integrand
`u_p(ξ, x) = 2^{-p} ∏_{k=0}^{p-1} (1 + exp(i ξ f(T^k x) / √p))` appearing in the characteristic
function of `E(x, t) / √p`. -/
def charFunProduct (p : ℕ) (ξ x : ℝ) : ℂ :=
  (2 : ℂ)⁻¹ ^ p * ∏ k ∈ Finset.range p,
    (1 + Complex.exp (Complex.I * (ξ : ℂ) * (sawtoothCentered (doublingMap^[k] x) : ℂ) /
      (Real.sqrt p : ℂ)))

theorem charFunProduct_def (p : ℕ) (ξ x : ℝ) :
    charFunProduct p ξ x = (2 : ℂ)⁻¹ ^ p * ∏ k ∈ Finset.range p,
      (1 + Complex.exp (Complex.I * (ξ : ℂ) * (sawtoothCentered (doublingMap^[k] x) : ℂ) /
        (Real.sqrt p : ℂ))) := rfl

/-- Ruelle transfer operator `(L_0 h)(x) = (1/2) (h(x/2) + h(1/2 + x/2))` associated with the
doubling map. -/
def transferOpZero (h : ℝ → ℂ) (x : ℝ) : ℂ :=
  ((1 / 2 : ℝ) : ℂ) * (h (x / 2) + h (1 / 2 + x / 2))

theorem transferOpZero_def (h : ℝ → ℂ) (x : ℝ) :
    transferOpZero h x = ((1 / 2 : ℝ) : ℂ) * (h (x / 2) + h (1 / 2 + x / 2)) := rfl

/-- Twisted transfer operator
`(L_ξ h)(x) = (1/4) (h(x/2)(1 + e^{-iξ x/2}) + h(1/2 + x/2)(1 + e^{iξ(1 - x/2)}))` in Nagaev's
spectral method. -/
def twistedTransferOp (ξ : ℝ) (h : ℝ → ℂ) (x : ℝ) : ℂ :=
  ((1 / 4 : ℝ) : ℂ) *
    (h (x / 2) * (1 + Complex.exp (Complex.I * (ξ : ℂ) * ((-x / 2 : ℝ) : ℂ))) +
      h (1 / 2 + x / 2) * (1 + Complex.exp (Complex.I * (ξ : ℂ) * ((1 - x / 2 : ℝ) : ℂ))))

theorem twistedTransferOp_def (ξ : ℝ) (h : ℝ → ℂ) (x : ℝ) :
    twistedTransferOp ξ h x =
      ((1 / 4 : ℝ) : ℂ) *
        (h (x / 2) * (1 + Complex.exp (Complex.I * (ξ : ℂ) * ((-x / 2 : ℝ) : ℂ))) +
          h (1 / 2 + x / 2) *
            (1 + Complex.exp (Complex.I * (ξ : ℂ) * ((1 - x / 2 : ℝ) : ℂ)))) := rfl

/-! ### Uniform image distribution and normalized deviation -/

/-- Uniform probability mass function on the `2^p × 2^p` pixel-slope grid
`Fin (2^p) × Fin (2^p)`. -/
def uniformImagePMF (p : ℕ) : PMF (Fin (2 ^ p) × Fin (2 ^ p)) :=
  PMF.ofFintype (fun _ : Fin (2 ^ p) × Fin (2 ^ p) ↦ ((2 : ENNReal) ^ (2 * p))⁻¹) (by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
      nsmul_eq_mul]
    have hcard : (((2 ^ p * 2 ^ p : ℕ)) : ENNReal) = (2 : ENNReal) ^ (2 * p) := by
      rw [← pow_add, ← two_mul]
      push_cast
      rfl
    rw [hcard]
    refine ENNReal.mul_inv_cancel ?_ ?_
    · positivity
    · exact ENNReal.pow_ne_top (by norm_num))

/-- Uniform probability measure on `Fin (2^p) × Fin (2^p)`. -/
def uniformImageMeasure (p : ℕ) :
    MeasureTheory.Measure (Fin (2 ^ p) × Fin (2 ^ p)) :=
  (uniformImagePMF p).toMeasure

/-- Dyadic deviation `E(x, t)` viewed as a real-valued random variable on
`Fin (2^p) × Fin (2^p)`. -/
def dyadicDeviationRV (p : ℕ) (ω : Fin (2 ^ p) × Fin (2 ^ p)) : ℝ :=
  dyadicDeviation p ω.1.val ω.2.val

theorem dyadicDeviationRV_def (p : ℕ) (ω : Fin (2 ^ p) × Fin (2 ^ p)) :
    dyadicDeviationRV p ω = dyadicDeviation p ω.1.val ω.2.val := rfl

/-- Standardized deviation `√48 * E(x, t) / √p` appearing in the asymptotic normality theorem. -/
def normalizedDeviationRV (p : ℕ) (ω : Fin (2 ^ p) × Fin (2 ^ p)) : ℝ :=
  Real.sqrt 48 * dyadicDeviationRV p ω / Real.sqrt p

theorem normalizedDeviationRV_def (p : ℕ) (ω : Fin (2 ^ p) × Fin (2 ^ p)) :
    normalizedDeviationRV p ω = Real.sqrt 48 * dyadicDeviationRV p ω / Real.sqrt p := rfl

end

end Papers.arxiv_2311_10064
