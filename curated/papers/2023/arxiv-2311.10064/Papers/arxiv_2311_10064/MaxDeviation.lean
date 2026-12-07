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

public import PaperLib.LinearAlgebra.Matrix.CirculantDFT
public import Mathlib.Data.Matrix.Basic
public import Papers.arxiv_2311_10064.Defs

import PaperLib.LinearAlgebra.Matrix.CirculantSpectral
import Mathlib.Analysis.Complex.Norm
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Worst-Case Deviation Bound for Dyadic Lines

Formalization of the worst-case deviation estimate `|E(x, t)| ≤ p / 6` and its sharpness for
even `p` in `arXiv:2311.10064v1` (*Analyzing Deviations of Dyadic Lines in Fast Hough Transform*).
All proofs are verified under standard Lean axioms.

## Main declarations

1. **Slope maximization**: `maxOverSlope`, `optimalSlope`, `optimalSlope_lt`,
   `dyadicDeviation_le_maxOverSlope`, and `dyadicDeviation_optimalSlope`.
2. **Hypercube centering and circulant quadratic form**: `finRevIdx`, `centeredBitVec`,
   `maxOverSlope_eq_centered_quadratic`, and
   `centered_quadratic_eq_dotProduct_dyadicCirculantMat`.
3. **Circulant spectral lower bound**: `inv_two_sub_re_ge_one_third`,
   `dftCirculantEigenvalue_dyadicCirculantMat`, `dotProduct_dyadicCirculantMat_ge`, and
   `dotProduct_dyadicCirculantMat_hypercube_ge`.
4. **Worst-case bound and even-`p` sharpness**: `dyadicDeviation_le_div_six`,
   `abs_dyadicDeviation_le`, and `exists_dyadicDeviation_eq_div_six_of_even`.
-/

public section

open scoped Matrix

namespace Papers.arxiv_2311_10064

noncomputable section

/-! ### Slope maximization for fixed `x` -/

/-- Maximum over slopes `t < 2^p` of `E(x, t)` for a fixed `x`, attained at `t_i = x_{p-1-i}`:
`q(x) = ∑_{i=0}^{p-1} x_{p-1-i} E_i(x)`. -/
@[expose] def maxOverSlope (p x : ℕ) : ℝ :=
  ∑ i ∈ Finset.range p, ((x.testBit (p - 1 - i)).toNat : ℝ) * basicDyadicError p i x

theorem maxOverSlope_def (p x : ℕ) :
    maxOverSlope p x =
      ∑ i ∈ Finset.range p, ((x.testBit (p - 1 - i)).toNat : ℝ) * basicDyadicError p i x := rfl

/-- The slope `t = ∑_{i=0}^{p-1} x_{p-1-i} 2^i` achieving `maxOverSlope p x`. -/
@[expose] def optimalSlope (p x : ℕ) : ℕ :=
  ∑ i ∈ Finset.range p, (x.testBit (p - 1 - i)).toNat * 2 ^ i

theorem optimalSlope_def (p x : ℕ) :
    optimalSlope p x = ∑ i ∈ Finset.range p, (x.testBit (p - 1 - i)).toNat * 2 ^ i := rfl

private lemma sum_two_pow_range_lt (p : ℕ) : ∑ i ∈ Finset.range p, 2 ^ i < 2 ^ p := by
  induction p with
  | zero => simp
  | succ p ih =>
    rw [Finset.sum_range_succ, pow_succ']
    omega

/-- The optimal slope `optimalSlope p x` satisfies `optimalSlope p x < 2 ^ p`. -/
theorem optimalSlope_lt {p x : ℕ} : optimalSlope p x < 2 ^ p := by
  rw [optimalSlope_def]
  have hle : ∑ i ∈ Finset.range p, (x.testBit (p - 1 - i)).toNat * 2 ^ i ≤
      ∑ i ∈ Finset.range p, 2 ^ i := by
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hb : (x.testBit (p - 1 - i)).toNat ≤ 1 := Bool.toNat_le _
    simpa using Nat.mul_le_mul_right (2 ^ i) hb
  exact lt_of_le_of_lt hle (sum_two_pow_range_lt p)

private lemma testBit_sum_two_pow (p : ℕ) (b : ℕ → Bool) {i : ℕ} (hi : i < p) :
    (∑ k ∈ Finset.range p, (b k).toNat * 2 ^ k).testBit i = b i := by
  induction p generalizing b i with
  | zero => omega
  | succ p ih =>
    rw [Finset.sum_range_succ']
    have hmul :
        (∑ k ∈ Finset.range p, (b (k + 1)).toNat * 2 ^ (k + 1)) =
          2 * ∑ k ∈ Finset.range p, (b (k + 1)).toNat * 2 ^ k := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [pow_succ']
      ring
    rw [hmul, pow_zero, Nat.mul_one]
    cases i with
    | zero =>
      simp only [Nat.testBit_zero]
      cases b 0 <;> simp
    | succ i =>
      set s : ℕ := ∑ k ∈ Finset.range p, (b (k + 1)).toNat * 2 ^ k
      have hb0 : (b 0).toNat ≤ 1 := Bool.toNat_le _
      have hdiv : (2 * s + (b 0).toNat) / 2 = s := by omega
      have hbit :
          (2 * s + (b 0).toNat).testBit (i + 1) = ((2 * s + (b 0).toNat) / 2).testBit i := by
        simp [Nat.testBit, Nat.shiftRight_eq_div_pow, pow_succ', ← Nat.div_div_eq_div_mul]
      rw [hbit, hdiv]
      exact ih (fun k ↦ b (k + 1)) (Nat.lt_of_succ_lt_succ hi)

private lemma two_pow_sub_one_pos {p : ℕ} (hp : 1 ≤ p) : (0 : ℝ) < (2 : ℝ) ^ p - 1 := by
  have h1 : (2 : ℝ) ^ 1 ≤ (2 : ℝ) ^ p := by
    gcongr
    norm_num
  linarith

private lemma finPredIdx_val_eq (p : ℕ) (j : Fin p) :
    (finPredIdx p j).val = if j.val = 0 then p - 1 else j.val - 1 := rfl

private lemma cyclicShiftVec_iter_last_apply {p : ℕ} (v : Fin p → ℝ) {i : ℕ} (hi : i < p) :
    ((cyclicShiftVec p)^[i] v) ⟨p - 1, Nat.sub_lt (Nat.lt_of_le_of_lt (Nat.zero_le _) hi)
      zero_lt_one⟩ = v ⟨p - 1 - i, by omega⟩ := by
  induction i generalizing v with
  | zero => simp
  | succ i ih =>
    rw [Function.iterate_succ_apply, ih (cyclicShiftVec p v) (Nat.lt_of_succ_lt hi),
      cyclicShiftVec_apply]
    congr 1
    ext
    rw [finPredIdx_val_eq]
    have hne : p - 1 - i ≠ 0 := by omega
    simp only [hne, ↓reduceIte]
    omega

private lemma cyclicShiftVec_iter_nonneg {p : ℕ} {v : Fin p → ℝ} (hv : ∀ j : Fin p, 0 ≤ v j)
    (i : ℕ) (j : Fin p) : 0 ≤ ((cyclicShiftVec p)^[i] v) j := by
  induction i generalizing v j with
  | zero => exact hv j
  | succ i ih =>
    rw [Function.iterate_succ_apply]
    exact ih (fun k ↦ hv (finPredIdx p k)) j

private lemma cyclicShiftVec_iter_le_one {p : ℕ} {v : Fin p → ℝ} (hv : ∀ j : Fin p, v j ≤ 1)
    (i : ℕ) (j : Fin p) : ((cyclicShiftVec p)^[i] v) j ≤ 1 := by
  induction i generalizing v j with
  | zero => exact hv j
  | succ i ih =>
    rw [Function.iterate_succ_apply]
    exact ih (fun k ↦ hv (finPredIdx p k)) j

private lemma sum_two_pow_fin (p : ℕ) : ∑ j : Fin p, (2 : ℝ) ^ j.val = (2 : ℝ) ^ p - 1 := by
  rw [Fin.sum_univ_eq_sum_range]
  induction p with
  | zero => simp
  | succ p ih =>
    rw [Finset.sum_range_succ, ih, pow_succ']
    ring

private lemma basicDyadicError_eq_bit_sub_scaled {p x i : ℕ} (hp : 1 ≤ p) (hx : x < 2 ^ p)
    (hi : i < p) :
    basicDyadicError p i x =
      ((x.testBit (p - 1 - i)).toNat : ℝ) -
        ((2 : ℝ) ^ p - 1)⁻¹ *
          dyadicLinearFormMax p ((cyclicShiftVec p)^[i] (bitVecOfNat p x)) := by
  rw [basicDyadicError_eq_dyadicLinearFormVar hp hx, dyadicLinearFormVar_apply hp,
    cyclicShiftVec_iter_last_apply (bitVecOfNat p x) hi, bitVecOfNat_apply,
    dyadicLinearFormMax_apply]

private lemma basicDyadicError_nonneg_of_testBit_true {p x i : ℕ} (hp : 1 ≤ p) (hx : x < 2 ^ p)
    (hi : i < p) (hb : x.testBit (p - 1 - i) = true) :
    0 ≤ basicDyadicError p i x := by
  rw [basicDyadicError_eq_bit_sub_scaled hp hx hi, hb, Bool.toNat_true, Nat.cast_one,
    dyadicLinearFormMax_apply]
  have hden : (0 : ℝ) < (2 : ℝ) ^ p - 1 := two_pow_sub_one_pos hp
  have hsum_le :
      (∑ j : Fin p, (2 : ℝ) ^ j.val * ((cyclicShiftVec p)^[i] (bitVecOfNat p x)) j) ≤
        (2 : ℝ) ^ p - 1 := by
    calc (∑ j : Fin p, (2 : ℝ) ^ j.val * ((cyclicShiftVec p)^[i] (bitVecOfNat p x)) j)
        ≤ ∑ j : Fin p, (2 : ℝ) ^ j.val := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          have hle1 : ((cyclicShiftVec p)^[i] (bitVecOfNat p x)) j ≤ 1 := by
            refine cyclicShiftVec_iter_le_one (fun k ↦ ?_) i j
            rw [bitVecOfNat_apply]
            exact_mod_cast Bool.toNat_le (x.testBit k.val)
          nlinarith [pow_pos (by norm_num : (0 : ℝ) < 2) j.val]
      _ = (2 : ℝ) ^ p - 1 := sum_two_pow_fin p
  have hprod_le :
      ((2 : ℝ) ^ p - 1)⁻¹ *
        (∑ j : Fin p, (2 : ℝ) ^ j.val * ((cyclicShiftVec p)^[i] (bitVecOfNat p x)) j) ≤ 1 := by
    rw [inv_mul_le_iff₀ hden]
    linarith
  linarith

private lemma basicDyadicError_nonpos_of_testBit_false {p x i : ℕ} (hp : 1 ≤ p) (hx : x < 2 ^ p)
    (hi : i < p) (hb : x.testBit (p - 1 - i) = false) :
    basicDyadicError p i x ≤ 0 := by
  rw [basicDyadicError_eq_bit_sub_scaled hp hx hi, hb, Bool.toNat_false, CharP.cast_eq_zero,
    dyadicLinearFormMax_apply]
  have hden : (0 : ℝ) < (2 : ℝ) ^ p - 1 := two_pow_sub_one_pos hp
  have hsum_nonneg :
      0 ≤ ∑ j : Fin p, (2 : ℝ) ^ j.val * ((cyclicShiftVec p)^[i] (bitVecOfNat p x)) j := by
    refine Finset.sum_nonneg fun j _ ↦ ?_
    have hnonneg : 0 ≤ ((cyclicShiftVec p)^[i] (bitVecOfNat p x)) j := by
      refine cyclicShiftVec_iter_nonneg (fun k ↦ ?_) i j
      rw [bitVecOfNat_apply]
      positivity
    positivity
  have hinv_nonneg : 0 ≤ ((2 : ℝ) ^ p - 1)⁻¹ := inv_nonneg.mpr (le_of_lt hden)
  nlinarith

/-- For every `x < 2^p` and every slope `t < 2^p`, `E(x, t) ≤ maxOverSlope p x`. -/
theorem dyadicDeviation_le_maxOverSlope {p x t : ℕ} (hp : 1 ≤ p) (hx : x < 2 ^ p)
    (ht : t < 2 ^ p) :
    dyadicDeviation p x t ≤ maxOverSlope p x := by
  rw [dyadicDeviation_eq_sum_basicDyadicError ht, maxOverSlope_def]
  refine Finset.sum_le_sum fun i hi ↦ ?_
  have hip : i < p := Finset.mem_range.mp hi
  have ht_nonneg : (0 : ℝ) ≤ ((t.testBit i).toNat : ℝ) := by positivity
  have ht_le_one : ((t.testBit i).toNat : ℝ) ≤ 1 := by
    exact_mod_cast Bool.toNat_le (t.testBit i)
  cases hb : x.testBit (p - 1 - i)
  · simp only [Bool.toNat_false, CharP.cast_eq_zero, zero_mul]
    have herr := basicDyadicError_nonpos_of_testBit_false hp hx hip hb
    nlinarith
  · simp only [Bool.toNat_true, Nat.cast_one, one_mul]
    have herr := basicDyadicError_nonneg_of_testBit_true hp hx hip hb
    nlinarith

/-- The slope `optimalSlope p x` attains `E(x, optimalSlope p x) = maxOverSlope p x`. -/
theorem dyadicDeviation_optimalSlope {p x : ℕ} :
    dyadicDeviation p x (optimalSlope p x) = maxOverSlope p x := by
  rw [dyadicDeviation_eq_sum_basicDyadicError optimalSlope_lt, maxOverSlope_def]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hip : i < p := Finset.mem_range.mp hi
  rw [optimalSlope_def, testBit_sum_two_pow p (fun k ↦ x.testBit (p - 1 - k)) hip]

/-! ### Hypercube centering and the circulant quadratic form -/

/-- Bit-reversal index `i ↦ p - 1 - i` on `Fin p`. -/
@[expose] def finRevIdx (p : ℕ) (i : Fin p) : Fin p :=
  ⟨p - 1 - i.val, by omega⟩

@[simp]
theorem finRevIdx_val (p : ℕ) (i : Fin p) : (finRevIdx p i).val = p - 1 - i.val := rfl

@[simp]
theorem finRevIdx_finRevIdx (p : ℕ) (i : Fin p) : finRevIdx p (finRevIdx p i) = i := by
  ext
  simp only [finRevIdx_val]
  omega

/-- Centered binary coordinates `y_j = x_j - 1/2 ∈ {-1/2, +1/2}` on `Fin p`. -/
@[expose] def centeredBitVec (p x : ℕ) : Fin p → ℝ :=
  fun j ↦ bitVecOfNat p x j - 1 / 2

@[simp]
theorem centeredBitVec_apply (p x : ℕ) (j : Fin p) :
    centeredBitVec p x j = bitVecOfNat p x j - 1 / 2 := rfl

private lemma centeredBitVec_mem_hypercube (p x : ℕ) (j : Fin p) :
    centeredBitVec p x j = 1 / 2 ∨ centeredBitVec p x j = -(1 / 2) := by
  rw [centeredBitVec_apply, bitVecOfNat_apply]
  cases x.testBit j.val
  · simp
  · simp
    norm_num

private lemma fin_sub_right_inj {p : ℕ} (j : Fin p) :
    Function.Injective (fun i : Fin p ↦ j - i) := by
  intro a b h
  have hval := congrArg Fin.val h
  simp only [Fin.sub_def] at hval
  have ha := a.isLt
  have hb := b.isLt
  have hj := j.isLt
  have hmod1 : (p - a.val + j.val) % p =
      if a.val ≤ j.val then j.val - a.val else p - a.val + j.val := by
    split_ifs with hle
    · have heq : p - a.val + j.val = (j.val - a.val) + p := by omega
      rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    · rw [Nat.mod_eq_of_lt (by omega)]
  have hmod2 : (p - b.val + j.val) % p =
      if b.val ≤ j.val then j.val - b.val else p - b.val + j.val := by
    split_ifs with hle
    · have heq : p - b.val + j.val = (j.val - b.val) + p := by omega
      rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    · rw [Nat.mod_eq_of_lt (by omega)]
  rw [hmod1, hmod2] at hval
  ext
  split_ifs at hval <;> omega

private lemma fin_sub_sub_cancel_left {p : ℕ} (j k : Fin p) : j - (j - k) = k := by
  ext
  simp only [Fin.sub_def]
  have hj := j.isLt
  have hk := k.isLt
  by_cases hle : k.val ≤ j.val
  · have h1 : (p - k.val + j.val) % p = j.val - k.val := by
      have heq : p - k.val + j.val = (j.val - k.val) + p := by omega
      rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    rw [h1]
    have h2 : p - (j.val - k.val) + j.val = k.val + p := by omega
    rw [h2, Nat.add_mod_right, Nat.mod_eq_of_lt hk]
  · have h1 : (p - k.val + j.val) % p = p - k.val + j.val :=
      Nat.mod_eq_of_lt (by omega)
    rw [h1]
    have h2 : p - (p - k.val + j.val) + j.val = k.val := by omega
    rw [h2, Nat.mod_eq_of_lt hk]

private lemma fin_sub_add_cancel {p : ℕ} (a b : Fin p) : (a - b) + b = a := by
  ext
  simp only [Fin.add_def, Fin.sub_def]
  have ha := a.isLt
  have hb := b.isLt
  by_cases hle : b.val ≤ a.val
  · have h1 : (p - b.val + a.val) % p = a.val - b.val := by
      have heq : p - b.val + a.val = (a.val - b.val) + p := by omega
      rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    rw [h1, show a.val - b.val + b.val = a.val by omega, Nat.mod_eq_of_lt ha]
  · have h1 : (p - b.val + a.val) % p = p - b.val + a.val :=
      Nat.mod_eq_of_lt (by omega)
    rw [h1, show p - b.val + a.val + b.val = a.val + p by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt ha]

private lemma fin_add_sub_cancel {p : ℕ} (a b : Fin p) : (a + b) - b = a := by
  ext
  simp only [Fin.add_def, Fin.sub_def]
  have ha := a.isLt
  have hb := b.isLt
  by_cases hlt : a.val + b.val < p
  · rw [Nat.mod_eq_of_lt hlt]
    have h2 : p - b.val + (a.val + b.val) = a.val + p := by omega
    rw [h2, Nat.add_mod_right, Nat.mod_eq_of_lt ha]
  · have h1 : (a.val + b.val) % p = a.val + b.val - p := by
      rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    rw [h1]
    have h2 : p - b.val + (a.val + b.val - p) = a.val := by omega
    rw [h2, Nat.mod_eq_of_lt ha]

private lemma finPredIdx_val_eq_mod {p : ℕ} (v : Fin p) :
    (finPredIdx p v).val = (v.val + (p - 1)) % p := by
  have hv := v.isLt
  rw [finPredIdx_val_eq]
  rcases eq_or_ne v.val 0 with hv0 | hv0
  · simp only [hv0, ↓reduceIte, zero_add]
    exact (Nat.mod_eq_of_lt (by omega)).symm
  · simp only [hv0, ↓reduceIte]
    have heq : v.val + (p - 1) = (v.val - 1) + p := by omega
    rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]

private lemma cyclicShiftVec_iter_apply_mod {p : ℕ} (y : Fin p → ℝ) (m : ℕ) (j : Fin p) :
    ((cyclicShiftVec p)^[m] y) j =
      y ⟨(p - m % p + j.val) % p,
        Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) j.isLt)⟩ := by
  have hj := j.isLt
  have hp : 1 ≤ p := Nat.one_le_of_lt hj
  induction m generalizing y j with
  | zero =>
    refine congrArg y (Fin.ext ?_)
    simp only [Nat.zero_mod, Nat.sub_zero, Nat.add_mod_left, Nat.mod_eq_of_lt hj]
  | succ m ih =>
    rw [Function.iterate_succ_apply, ih (cyclicShiftVec p y) j hj, cyclicShiftVec_apply]
    refine congrArg y (Fin.ext ?_)
    rw [finPredIdx_val_eq_mod]
    have hmod_left :
        ((p - m % p + j.val) % p + (p - 1)) % p = ((p - m % p + j.val) + (p - 1)) % p := by
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    rw [hmod_left]
    have hm_lt : m % p < p := Nat.mod_lt m (by omega)
    have hsucc_mod : (m + 1) % p = (m % p + 1) % p := by
      rcases eq_or_ne p 1 with rfl | hp2
      · simp
      · rw [Nat.add_mod, Nat.mod_eq_of_lt (by omega : 1 < p)]
    rw [hsucc_mod]
    by_cases hwrap : m % p + 1 < p
    · rw [Nat.mod_eq_of_lt hwrap]
      have heq : (p - m % p + j.val) + (p - 1) = (p - (m % p + 1) + j.val) + p := by omega
      rw [heq, Nat.add_mod_right]
    · have htop : m % p + 1 = p := by omega
      rw [htop, Nat.mod_self, Nat.sub_zero]
      have heq : (p - m % p + j.val) + (p - 1) = p + j.val := by omega
      rw [heq]

private lemma cyclicShiftVec_iter_apply {p : ℕ} (y : Fin p → ℝ) (i : Fin p) (j : Fin p) :
    ((cyclicShiftVec p)^[i.val] y) j = y (j - i) := by
  rw [cyclicShiftVec_iter_apply_mod]
  congr 1
  ext
  simp only [Fin.sub_def, Nat.mod_eq_of_lt i.isLt]

private lemma finRevIdx_sub_val {p : ℕ} (a b : Fin p) :
    (finRevIdx p (a - b)).val = (b + finRevIdx p a).val := by
  simp only [finRevIdx_val, Fin.sub_def, Fin.add_def]
  have ha := a.isLt
  have hb := b.isLt
  by_cases hle : b.val ≤ a.val
  · have h1 : (p - b.val + a.val) % p = a.val - b.val := by
      have heq : p - b.val + a.val = (a.val - b.val) + p := by omega
      rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    have h2 : (b.val + (p - 1 - a.val)) % p = b.val + (p - 1 - a.val) :=
      Nat.mod_eq_of_lt (by omega)
    rw [h1, h2]
    omega
  · have h1 : (p - b.val + a.val) % p = p - b.val + a.val :=
      Nat.mod_eq_of_lt (by omega)
    have h2 : (b.val + (p - 1 - a.val)) % p = b.val - 1 - a.val := by
      have heq : b.val + (p - 1 - a.val) = (b.val - 1 - a.val) + p := by omega
      rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    rw [h1, h2]
    omega

private lemma cyclicShiftVec_const (p : ℕ) (c : ℝ) :
    cyclicShiftVec p (fun _ ↦ c) = fun _ ↦ c := by
  ext j
  rfl

private lemma cyclicShiftVec_iter_const (p : ℕ) (c : ℝ) (m : ℕ) :
    (cyclicShiftVec p)^[m] (fun _ ↦ c) = fun _ ↦ c := by
  induction m with
  | zero => rfl
  | succ m ih => rw [Function.iterate_succ_apply', ih, cyclicShiftVec_const]

private lemma cyclicShiftVec_iter_add (p : ℕ) (m : ℕ) (u v : Fin p → ℝ) :
    (cyclicShiftVec p)^[m] (u + v) = (cyclicShiftVec p)^[m] u + (cyclicShiftVec p)^[m] v := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [Function.iterate_succ_apply', ih, map_add]

private lemma dyadicLinearFormMax_const (p : ℕ) (c : ℝ) :
    dyadicLinearFormMax p (fun _ ↦ c) = c * ((2 : ℝ) ^ p - 1) := by
  rw [dyadicLinearFormMax_apply, ← sum_two_pow_fin p, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ by ring

/-- Centered hypercube identity expressing `maxOverSlope p x` in terms of `y = centeredBitVec p x`:
`q(x) = p / 4 - (2^p - 1)⁻¹ ∑_{i=0}^{p-1} y_{p-1-i} ℓ_max(P^i y)`. -/
theorem maxOverSlope_eq_centered_quadratic {p x : ℕ} (hp : 1 ≤ p) (hx : x < 2 ^ p) :
    maxOverSlope p x =
      (p : ℝ) / 4 -
        ((2 : ℝ) ^ p - 1)⁻¹ *
          ∑ i : Fin p,
            centeredBitVec p x (finRevIdx p i) *
              dyadicLinearFormMax p ((cyclicShiftVec p)^[i.val] (centeredBitVec p x)) := by
  have hden_ne : (2 : ℝ) ^ p - 1 ≠ 0 := ne_of_gt (two_pow_sub_one_pos hp)
  set v : Fin p → ℝ := bitVecOfNat p x
  set y : Fin p → ℝ := centeredBitVec p x
  set c : Fin p → ℝ := fun _ ↦ (1 / 2 : ℝ)
  have hvc : v = y + c := by
    ext j
    simp [v, y, c, centeredBitVec_apply]
  have hv_idem : ∀ j : Fin p, v j * v j = v j := by
    intro j
    simp only [v, bitVecOfNat_apply]
    cases x.testBit j.val <;> norm_num
  have hmax_fin :
      maxOverSlope p x =
        ∑ i : Fin p, v (finRevIdx p i) -
          ((2 : ℝ) ^ p - 1)⁻¹ *
            ∑ i : Fin p,
              v (finRevIdx p i) * dyadicLinearFormMax p ((cyclicShiftVec p)^[i.val] v) := by
    rw [maxOverSlope_def, ← Fin.sum_univ_eq_sum_range]
    have hterm : ∀ i : Fin p,
        ((x.testBit (p - 1 - i.val)).toNat : ℝ) * basicDyadicError p i.val x =
          v (finRevIdx p i) -
            ((2 : ℝ) ^ p - 1)⁻¹ *
              (v (finRevIdx p i) * dyadicLinearFormMax p ((cyclicShiftVec p)^[i.val] v)) := by
      intro i
      rw [basicDyadicError_eq_bit_sub_scaled hp hx i.isLt]
      have hvi : ((x.testBit (p - 1 - i.val)).toNat : ℝ) = v (finRevIdx p i) := rfl
      rw [hvi]
      calc v (finRevIdx p i) *
            (v (finRevIdx p i) -
              ((2 : ℝ) ^ p - 1)⁻¹ * dyadicLinearFormMax p ((cyclicShiftVec p)^[i.val] v))
          = v (finRevIdx p i) * v (finRevIdx p i) -
              ((2 : ℝ) ^ p - 1)⁻¹ *
                (v (finRevIdx p i) * dyadicLinearFormMax p ((cyclicShiftVec p)^[i.val] v)) := by
            ring
        _ = v (finRevIdx p i) -
              ((2 : ℝ) ^ p - 1)⁻¹ *
                (v (finRevIdx p i) * dyadicLinearFormMax p ((cyclicShiftVec p)^[i.val] v)) := by
            rw [hv_idem]
    simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.mul_sum]
  have hsum_v_rev : ∑ i : Fin p, v (finRevIdx p i) = (∑ j : Fin p, y j) + (p : ℝ) / 2 := by
    have hbij : ∑ i : Fin p, v (finRevIdx p i) = ∑ j : Fin p, v j :=
      Fintype.sum_bijective (finRevIdx p)
        ⟨fun a b h ↦ by simpa using congrArg (finRevIdx p) h,
         fun j ↦ ⟨finRevIdx p j, finRevIdx_finRevIdx p j⟩⟩ _ _ (fun _ ↦ rfl)
    rw [hbij]
    simp only [hvc, Pi.add_apply, c, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    ring
  have hsum_y_rev : ∑ i : Fin p, y (finRevIdx p i) = ∑ j : Fin p, y j :=
    Fintype.sum_bijective (finRevIdx p)
      ⟨fun a b h ↦ by simpa using congrArg (finRevIdx p) h,
       fun j ↦ ⟨finRevIdx p j, finRevIdx_finRevIdx p j⟩⟩ _ _ (fun _ ↦ rfl)
  have hsum_shift :
      ∑ i : Fin p, dyadicLinearFormMax p ((cyclicShiftVec p)^[i.val] y) =
        ((2 : ℝ) ^ p - 1) * ∑ j : Fin p, y j := by
    simp_rw [dyadicLinearFormMax_apply, cyclicShiftVec_iter_apply]
    rw [Finset.sum_comm]
    have hinner : ∀ j : Fin p, (∑ i : Fin p, (2 : ℝ) ^ j.val * y (j - i)) =
        (2 : ℝ) ^ j.val * ∑ k : Fin p, y k := by
      intro j
      rw [← Finset.mul_sum]
      congr 1
      exact Fintype.sum_bijective (fun i : Fin p ↦ j - i)
        ⟨fin_sub_right_inj j, fun k ↦ ⟨j - k, fin_sub_sub_cancel_left j k⟩⟩ _ _ (fun _ ↦ rfl)
    simp_rw [hinner, ← Finset.sum_mul, sum_two_pow_fin p]
  have hquad_expand :
      ∑ i : Fin p, v (finRevIdx p i) * dyadicLinearFormMax p ((cyclicShiftVec p)^[i.val] v) =
        (∑ i : Fin p, y (finRevIdx p i) * dyadicLinearFormMax p ((cyclicShiftVec p)^[i.val] y)) +
          ((2 : ℝ) ^ p - 1) * (∑ j : Fin p, y j) + (p : ℝ) / 4 * ((2 : ℝ) ^ p - 1) := by
    have hterm2 : ∀ i : Fin p,
        v (finRevIdx p i) * dyadicLinearFormMax p ((cyclicShiftVec p)^[i.val] v) =
          y (finRevIdx p i) * dyadicLinearFormMax p ((cyclicShiftVec p)^[i.val] y) +
            (1 / 2 : ℝ) * ((2 : ℝ) ^ p - 1) * y (finRevIdx p i) +
            (1 / 2 : ℝ) * dyadicLinearFormMax p ((cyclicShiftVec p)^[i.val] y) +
            (1 / 4 : ℝ) * ((2 : ℝ) ^ p - 1) := by
      intro i
      rw [hvc, cyclicShiftVec_iter_add, map_add]
      have hc_shift :
          dyadicLinearFormMax p ((cyclicShiftVec p)^[i.val] c) =
            (1 / 2 : ℝ) * ((2 : ℝ) ^ p - 1) := by
        simp only [c, cyclicShiftVec_iter_const, dyadicLinearFormMax_const]
      rw [hc_shift]
      simp only [Pi.add_apply, c]
      ring
    simp_rw [hterm2, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, hsum_y_rev, hsum_shift]
    ring
  rw [hmax_fin, hsum_v_rev, hquad_expand]
  field_simp [hden_ne]
  ring

/-- Identification of the centered quadratic form with the circulant bilinear form `yᵀ A y`:
`∑_{i=0}^{p-1} y_{p-1-i} ℓ_max(P^i y) = dotProduct y (dyadicCirculantMat p *ᵥ y)`. -/
theorem centered_quadratic_eq_dotProduct_dyadicCirculantMat {p : ℕ} (y : Fin p → ℝ) :
    (∑ i : Fin p,
        y (finRevIdx p i) * dyadicLinearFormMax p ((cyclicShiftVec p)^[i.val] y)) =
      dotProduct y (dyadicCirculantMat p *ᵥ y) := by
  simp_rw [dyadicLinearFormMax_apply, cyclicShiftVec_iter_apply, Finset.mul_sum]
  rw [dotProduct]
  simp_rw [Matrix.mulVec, dotProduct, Finset.mul_sum]
  let e : Fin p × Fin p ≃ Fin p × Fin p :=
    { toFun := fun q ↦ (finRevIdx p q.1, q.2 - q.1)
      invFun := fun r ↦ (finRevIdx p r.1, r.2 + finRevIdx p r.1)
      left_inv := fun q ↦ Prod.ext (finRevIdx_finRevIdx p q.1) (by
        dsimp only
        rw [finRevIdx_finRevIdx]
        exact fin_sub_add_cancel q.2 q.1)
      right_inv := fun r ↦ Prod.ext (finRevIdx_finRevIdx p r.1)
        (fin_add_sub_cancel r.2 (finRevIdx p r.1)) }
  rw [← Fintype.sum_prod_type', ← Fintype.sum_prod_type']
  refine Fintype.sum_equiv e _ _ fun q ↦ ?_
  simp only [e, Equiv.coe_fn_mk, dyadicCirculantMat_apply]
  have hj_val : q.2.val = p - 1 - (finRevIdx p q.1 - (q.2 - q.1)).val := by
    have h1 := finRevIdx_sub_val (finRevIdx p q.1) (q.2 - q.1)
    rw [finRevIdx_finRevIdx, fin_sub_add_cancel] at h1
    simpa [finRevIdx_val] using h1.symm
  rw [← hj_val]

/-! ### Circulant spectral lower bound -/

/-- Möbius unit-circle minimum: for every `ω ∈ ℂ` with `‖ω‖ = 1`, `Re((2 - ω)⁻¹) ≥ 1 / 3`. -/
theorem inv_two_sub_re_ge_one_third {ω : ℂ} (hω : ‖ω‖ = 1) :
    (1 / 3 : ℝ) ≤ ((2 - ω)⁻¹).re := by
  have hnormSq : Complex.normSq ω = 1 := by
    rw [Complex.normSq_eq_norm_sq, hω, one_pow]
  have hre_sq : ω.re ^ 2 + ω.im ^ 2 = 1 := by
    simpa [Complex.normSq_apply, sq] using hnormSq
  have hre_le : ω.re ≤ 1 := by
    calc ω.re ≤ |ω.re| := le_abs_self _
      _ ≤ ‖ω‖ := Complex.abs_re_le_norm ω
      _ = 1 := hω
  have hre_ge : -1 ≤ ω.re := by
    have habs : |ω.re| ≤ 1 := hω ▸ Complex.abs_re_le_norm ω
    exact (abs_le.mp habs).1
  have hden_eq : Complex.normSq (2 - ω) = 5 - 4 * ω.re := by
    simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im]
    have h2 : (2 : ℂ).re = 2 := rfl
    have h2im : (2 : ℂ).im = 0 := rfl
    rw [h2, h2im]
    linarith
  rw [Complex.inv_re, hden_eq]
  have h2re : (2 - ω).re = 2 - ω.re := by
    simp only [Complex.sub_re]
    rfl
  rw [h2re, le_div_iff₀ (by linarith)]
  linarith

/-- At `ω = -1`, `Re((2 - ω)⁻¹) = 1 / 3`. -/
theorem inv_two_sub_neg_one_re : ((2 - (-1 : ℂ))⁻¹).re = 1 / 3 := by
  norm_num

private lemma geom_two_sub_sum (z : ℂ) (p : ℕ) :
    (2 - z) * ∑ j ∈ Finset.range p, (2 : ℂ) ^ (p - 1 - j) * z ^ j = (2 : ℂ) ^ p - z ^ p := by
  induction p with
  | zero => simp
  | succ p ih =>
    rw [Finset.sum_range_succ]
    simp only [Nat.add_sub_cancel, Nat.sub_self, pow_zero, one_mul]
    have hshift :
        (∑ j ∈ Finset.range p, (2 : ℂ) ^ (p - j) * z ^ j) =
          2 * ∑ j ∈ Finset.range p, (2 : ℂ) ^ (p - 1 - j) * z ^ j := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hjp : j < p := Finset.mem_range.mp hj
      have hpow : (2 : ℂ) ^ (p - j) = 2 * (2 : ℂ) ^ (p - 1 - j) := by
        conv_lhs => rw [show p - j = (p - 1 - j) + 1 by omega, pow_succ']
      rw [hpow]
      ring
    rw [hshift]
    calc (2 - z) * (2 * (∑ j ∈ Finset.range p, (2 : ℂ) ^ (p - 1 - j) * z ^ j) + z ^ p)
        = 2 * ((2 - z) * ∑ j ∈ Finset.range p, (2 : ℂ) ^ (p - 1 - j) * z ^ j) +
            (2 - z) * z ^ p := by ring
      _ = 2 * ((2 : ℂ) ^ p - z ^ p) + (2 - z) * z ^ p := by rw [ih]
      _ = (2 : ℂ) ^ (p + 1) - z ^ (p + 1) := by
          rw [pow_succ', pow_succ']
          ring

/-- Every DFT eigenvalue of `dyadicCirculantMat p` has the form `(2^p - 1) / (2 - ω)` with
`ω^p = 1`. -/
theorem dftCirculantEigenvalue_dyadicCirculantMat {p : ℕ} (hp : 1 ≤ p) (r : Fin p) :
    Matrix.dftCirculantEigenvalue
        (Complex.ofReal ∘ fun k : Fin p ↦ (2 : ℝ) ^ (p - 1 - (-k).val)) r =
      ((2 : ℂ) ^ p - 1) /
        (2 - Complex.exp (-2 * Real.pi * Complex.I * ((-r : Fin p) : ℂ) / (p : ℂ))) := by
  have hpne : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  let b : Fin p → ℂ := fun k ↦ ((2 : ℝ) ^ (p - 1 - k.val) : ℂ)
  have hcomp :
      (Complex.ofReal ∘ fun k : Fin p ↦ (2 : ℝ) ^ (p - 1 - (-k).val)) = fun k ↦ b (-k) := by
    ext k
    simp [b]
  rw [hcomp, Matrix.dftCirculantEigenvalue_comp_neg,
    Matrix.dftCirculantEigenvalue_eq_eval_circulantPoly, Matrix.eval_circulantPoly]
  set ω : ℂ := Complex.exp (-2 * Real.pi * Complex.I * ((-r : Fin p) : ℂ) / (p : ℂ))
  have hω_norm : ‖ω‖ = 1 := by
    have harg : -2 * Real.pi * Complex.I * ((-r : Fin p) : ℂ) / (p : ℂ) =
        ((-2 * Real.pi * ((-r : Fin p).val : ℝ) / (p : ℝ) : ℝ) : ℂ) * Complex.I := by
      push_cast
      ring
    rw [show ω = Complex.exp _ from rfl, harg, Complex.norm_exp_ofReal_mul_I]
  have h2sub_ne : (2 : ℂ) - ω ≠ 0 := by
    intro h0
    have hω2 : ω = 2 := (sub_eq_zero.mp h0).symm
    have hnorm2 : ‖ω‖ = 2 := by rw [hω2]; norm_num
    linarith
  have hω_pow : ω ^ p = 1 := by
    rw [show ω = Complex.exp _ from rfl, ← Complex.exp_nat_mul,
      show (p : ℂ) * (-2 * Real.pi * Complex.I * ((-r : Fin p) : ℂ) / (p : ℂ)) =
        ((-((-r : Fin p).val : ℤ) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) by
        push_cast; field_simp [hpne],
      Complex.exp_int_mul_two_pi_mul_I]
  have hsum : ∑ j : Fin p, b j * ω ^ j.val =
      ∑ j ∈ Finset.range p, (2 : ℂ) ^ (p - 1 - j) * ω ^ j := by
    have h1 := Fin.sum_univ_eq_sum_range (fun j ↦ (2 : ℂ) ^ (p - 1 - j) * ω ^ j) p
    simpa [b] using h1
  rw [hsum, eq_div_iff h2sub_ne, mul_comm, geom_two_sub_sum ω p, hω_pow]

/-- Spectral lower bound on the circulant quadratic form: for all `y : Fin p → ℝ`,
`yᵀ A y ≥ ((2^p - 1) / 3) ∑_{j=0}^{p-1} y_j^2`. -/
theorem dotProduct_dyadicCirculantMat_ge {p : ℕ} (hp : 1 ≤ p) (y : Fin p → ℝ) :
    (((2 : ℝ) ^ p - 1) / 3) * ∑ j : Fin p, y j ^ 2 ≤
      dotProduct y (dyadicCirculantMat p *ᵥ y) := by
  have : NeZero p := ⟨by omega⟩
  have hden_pos : (0 : ℝ) < (2 : ℝ) ^ p - 1 := two_pow_sub_one_pos hp
  let c : Fin p → ℝ := fun k ↦ (2 : ℝ) ^ (p - 1 - (-k).val)
  have hA_rc : dyadicCirculantMat p = Matrix.rowCirculant c := by
    rw [dyadicCirculantMat_def, Matrix.rowCirculant_eq_circulant_neg]
    congr 1
    ext k
    simp [c]
  let d : Fin p → ℂ := Matrix.dftCirculantEigenvalue (Complex.ofReal ∘ c)
  let yC : Fin p → ℂ := Complex.ofReal ∘ y
  let w : Fin p → ℂ := (Matrix.dftMatrix p)ᴴ *ᵥ yC
  have hdiag : (dyadicCirculantMat p).map Complex.ofReal =
      Matrix.dftMatrix p * Matrix.diagonal d * (Matrix.dftMatrix p)ᴴ := by
    rw [hA_rc]
    exact Matrix.rowCirculant_ofReal_map_eq_dftMatrix_mul_diagonal c
  have hadj : ∀ u : Fin p → ℂ,
      dotProduct (star yC) (Matrix.dftMatrix p *ᵥ u) = dotProduct (star w) u := by
    intro u
    simp only [dotProduct, Matrix.mulVec, w, Matrix.conjTranspose_apply, Pi.star_apply,
      Complex.star_def, map_sum, map_mul, starRingEnd_self_apply, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  have hquadC : ((dotProduct y (dyadicCirculantMat p *ᵥ y) : ℝ) : ℂ) =
      ∑ r : Fin p, d r * (star (w r) * w r) := by
    have hleft : ((dotProduct y (dyadicCirculantMat p *ᵥ y) : ℝ) : ℂ) =
        dotProduct (star yC) ((dyadicCirculantMat p).map Complex.ofReal *ᵥ yC) := by
      simp only [dotProduct, Matrix.mulVec, Matrix.map_apply, Pi.star_apply, yC,
        Function.comp_apply, Complex.star_def, Complex.conj_ofReal, Complex.ofReal_sum,
        Complex.ofReal_mul]
    rw [hleft, hdiag, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    change dotProduct (star yC) (Matrix.dftMatrix p *ᵥ (Matrix.diagonal d *ᵥ w)) = _
    rw [hadj, dotProduct]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    simp only [Pi.star_apply, Matrix.mulVec_diagonal]
    ring
  have hnormSq_w :
      ∀ r : Fin p, star (w r) * w r = (((w r).re ^ 2 + (w r).im ^ 2 : ℝ) : ℂ) := by
    intro r
    rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_apply]
    push_cast
    ring
  have hparseval : ∑ r : Fin p, ((w r).re ^ 2 + (w r).im ^ 2) = ∑ j : Fin p, y j ^ 2 := by
    have hparsevalC : ∑ r : Fin p, star (w r) * w r = ∑ j : Fin p, ((y j ^ 2 : ℝ) : ℂ) := by
      have h1 : ∑ r : Fin p, star (w r) * w r =
          dotProduct (star yC) (Matrix.dftMatrix p *ᵥ ((Matrix.dftMatrix p)ᴴ *ᵥ yC)) := by
        simpa [dotProduct] using (hadj ((Matrix.dftMatrix p)ᴴ *ᵥ yC)).symm
      rw [h1, Matrix.mulVec_mulVec, Matrix.dftMatrix_mul_conjTranspose_self, Matrix.one_mulVec,
        dotProduct]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [Pi.star_apply, yC, Function.comp_apply, Complex.star_def, Complex.conj_ofReal]
      push_cast
      ring
    simp_rw [hnormSq_w] at hparsevalC
    exact_mod_cast hparsevalC
  have heig_re : ∀ r : Fin p, ((2 : ℝ) ^ p - 1) / 3 ≤ (d r).re := by
    intro r
    have heig := dftCirculantEigenvalue_dyadicCirculantMat hp r
    change d r = _ at heig
    set ω : ℂ := Complex.exp (-2 * Real.pi * Complex.I * ((-r : Fin p) : ℂ) / (p : ℂ))
    have hω_norm : ‖ω‖ = 1 := by
      have harg : -2 * Real.pi * Complex.I * ((-r : Fin p) : ℂ) / (p : ℂ) =
          ((-2 * Real.pi * ((-r : Fin p).val : ℝ) / (p : ℝ) : ℝ) : ℂ) * Complex.I := by
        push_cast
        ring
      rw [show ω = Complex.exp _ from rfl, harg, Complex.norm_exp_ofReal_mul_I]
    have hnum : ((2 : ℂ) ^ p - 1) = Complex.ofReal ((2 : ℝ) ^ p - 1) := by simp
    have hre_scaled : (d r).re = ((2 : ℝ) ^ p - 1) * ((2 - ω)⁻¹).re := by
      rw [heig, hnum, div_eq_mul_inv, Complex.re_ofReal_mul]
    rw [hre_scaled]
    have hinv := inv_two_sub_re_ge_one_third hω_norm
    nlinarith
  have hre_quad : dotProduct y (dyadicCirculantMat p *ᵥ y) =
      ∑ r : Fin p, (d r).re * ((w r).re ^ 2 + (w r).im ^ 2) := by
    simp_rw [hnormSq_w] at hquadC
    have hre := congrArg Complex.re hquadC
    simpa only [Complex.ofReal_re, Complex.re_sum, Complex.mul_re, Complex.ofReal_im, mul_zero,
      sub_zero] using hre
  rw [hre_quad, ← hparseval, Finset.mul_sum]
  refine Finset.sum_le_sum fun r _ ↦ ?_
  have hw_nonneg : 0 ≤ (w r).re ^ 2 + (w r).im ^ 2 := by positivity
  exact mul_le_mul_of_nonneg_right (heig_re r) hw_nonneg

/-- On the centered hypercube `{-1/2, +1/2}^p`, `yᵀ A y ≥ (p / 12) (2^p - 1)`. -/
theorem dotProduct_dyadicCirculantMat_hypercube_ge {p : ℕ} (hp : 1 ≤ p) {y : Fin p → ℝ}
    (hy : ∀ j : Fin p, y j = 1 / 2 ∨ y j = -(1 / 2)) :
    (p : ℝ) / 12 * ((2 : ℝ) ^ p - 1) ≤ dotProduct y (dyadicCirculantMat p *ᵥ y) := by
  have hsum : ∑ j : Fin p, y j ^ 2 = (p : ℝ) / 4 := by
    have hsq : ∀ j : Fin p, y j ^ 2 = 1 / 4 := by
      intro j
      rcases hy j with h | h <;> rw [h] <;> norm_num
    simp_rw [hsq, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  have hbound := dotProduct_dyadicCirculantMat_ge hp y
  rw [hsum] at hbound
  linarith

/-! ### Main results: Proposition 1 (`|E(x, t)| ≤ p / 6` and sharpness for even `p`) -/

/-- Upper bound `E(x, t) ≤ p / 6` for `1 ≤ p` and `x, t < 2^p`. -/
theorem dyadicDeviation_le_div_six {p x t : ℕ} (hp : 1 ≤ p) (hx : x < 2 ^ p) (ht : t < 2 ^ p) :
    dyadicDeviation p x t ≤ (p : ℝ) / 6 := by
  have hden : (0 : ℝ) < (2 : ℝ) ^ p - 1 := two_pow_sub_one_pos hp
  have hinv_nonneg : 0 ≤ ((2 : ℝ) ^ p - 1)⁻¹ := inv_nonneg.mpr (le_of_lt hden)
  have hle_max := dyadicDeviation_le_maxOverSlope hp hx ht
  rw [maxOverSlope_eq_centered_quadratic hp hx,
    centered_quadratic_eq_dotProduct_dyadicCirculantMat] at hle_max
  have hquad_ge :=
    dotProduct_dyadicCirculantMat_hypercube_ge hp (centeredBitVec_mem_hypercube p x)
  have hscaled : (p : ℝ) / 12 ≤
      ((2 : ℝ) ^ p - 1)⁻¹ *
        dotProduct (centeredBitVec p x) (dyadicCirculantMat p *ᵥ centeredBitVec p x) := by
    calc (p : ℝ) / 12
        = ((2 : ℝ) ^ p - 1)⁻¹ * ((p : ℝ) / 12 * ((2 : ℝ) ^ p - 1)) := by
          field_simp [ne_of_gt hden]
      _ ≤ ((2 : ℝ) ^ p - 1)⁻¹ *
            dotProduct (centeredBitVec p x) (dyadicCirculantMat p *ᵥ centeredBitVec p x) :=
          mul_le_mul_of_nonneg_left hquad_ge hinv_nonneg
  linarith

/-- **Proposition 1 (upper bound)**: for all `1 ≤ p` and all pixels `(x, t)` with `x, t < 2^p`,
`|E(x, t)| ≤ p / 6`. -/
theorem abs_dyadicDeviation_le {p x t : ℕ} (hp : 1 ≤ p) (hx : x < 2 ^ p) (ht : t < 2 ^ p) :
    |dyadicDeviation p x t| ≤ (p : ℝ) / 6 := by
  refine abs_le.mpr ⟨?_, dyadicDeviation_le_div_six hp hx ht⟩
  have href := dyadicDeviation_reflect_left hp hx ht
  have hx' : 2 ^ p - 1 - x < 2 ^ p := by
    have h1 : 1 ≤ 2 ^ p := Nat.one_le_two_pow
    omega
  have hup := dyadicDeviation_le_div_six hp hx' ht
  linarith

private lemma alternating_even_sum (m : ℕ) :
    ∑ j ∈ Finset.range (2 * m), (2 : ℝ) ^ j * ((-1 : ℝ) ^ j / 2) =
      -(((2 : ℝ) ^ (2 * m) - 1) / 6) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show 2 * (m + 1) = (2 * m) + 2 by ring, Finset.sum_range_succ, Finset.sum_range_succ, ih]
    have heven : (-1 : ℝ) ^ (2 * m) = 1 := Even.neg_one_pow (even_two_mul m)
    have hodd : (-1 : ℝ) ^ (2 * m + 1) = -1 := by
      rw [pow_succ, heven]
      ring
    rw [heven, hodd, pow_succ', pow_succ']
    ring

/-- **Proposition 1 (sharpness for even `p`)**: when `p ≥ 1` is even, there exist `x, t < 2^p`
attaining `E(x, t) = p / 6` (witnessed by alternating binary digits `x_j = (j + 1) % 2`). -/
theorem exists_dyadicDeviation_eq_div_six_of_even {p : ℕ} (hp : 1 ≤ p) (heven : Even p) :
    ∃ x < 2 ^ p, ∃ t < 2 ^ p, dyadicDeviation p x t = (p : ℝ) / 6 := by
  have hden : (0 : ℝ) < (2 : ℝ) ^ p - 1 := two_pow_sub_one_pos hp
  let b : ℕ → Bool := fun j ↦ decide (Even j)
  let x : ℕ := ∑ j ∈ Finset.range p, (b j).toNat * 2 ^ j
  have hx : x < 2 ^ p := by
    have hle : x ≤ ∑ j ∈ Finset.range p, 2 ^ j := by
      refine Finset.sum_le_sum fun j _ ↦ ?_
      simpa using Nat.mul_le_mul_right (2 ^ j) (Bool.toNat_le (b j))
    exact lt_of_le_of_lt hle (sum_two_pow_range_lt p)
  have hy_alt : ∀ j : Fin p, centeredBitVec p x j = (-1 : ℝ) ^ j.val / 2 := by
    intro j
    rw [centeredBitVec_apply, bitVecOfNat_apply, testBit_sum_two_pow p b j.isLt]
    simp only [b]
    by_cases hj : Even j.val
    · simp only [hj, decide_true, Bool.toNat_true, Nat.cast_one, hj.neg_one_pow]
      norm_num
    · simp only [hj, decide_false, Bool.toNat_false, CharP.cast_eq_zero]
      have hodd : Odd j.val := Nat.not_even_iff_odd.mp hj
      rw [hodd.neg_one_pow]
      norm_num
  have hshift_y : cyclicShiftVec p (centeredBitVec p x) = -centeredBitVec p x := by
    ext j
    rw [cyclicShiftVec_apply, Pi.neg_apply, hy_alt, hy_alt, finPredIdx_val_eq]
    rcases eq_or_ne j.val 0 with hj0 | hj0
    · simp only [hj0, ↓reduceIte, pow_zero]
      have hp_odd : Odd (p - 1) := by
        rcases heven with ⟨m, rfl⟩
        refine ⟨m - 1, ?_⟩
        omega
      rw [hp_odd.neg_one_pow]
      ring
    · simp only [hj0, ↓reduceIte]
      have hj_eq : (-1 : ℝ) ^ j.val = -((-1 : ℝ) ^ (j.val - 1)) := by
        conv_lhs => rw [show j.val = (j.val - 1) + 1 by omega, pow_succ]
        ring
      rw [hj_eq]
      ring
  have hiter_y : ∀ k : ℕ, (cyclicShiftVec p)^[k] (centeredBitVec p x) =
      (-1 : ℝ) ^ k • centeredBitVec p x := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Function.iterate_succ_apply', ih, map_smul, hshift_y, pow_succ]
      ext j
      simp
      ring
  have hlin_y : dyadicLinearFormMax p (centeredBitVec p x) = -(((2 : ℝ) ^ p - 1) / 6) := by
    rw [dyadicLinearFormMax_apply]
    simp_rw [hy_alt]
    rw [Fin.sum_univ_eq_sum_range (fun j ↦ (2 : ℝ) ^ j * ((-1 : ℝ) ^ j / 2)) p]
    rcases heven with ⟨m, rfl⟩
    rw [← two_mul]
    exact alternating_even_sum m
  have hquad_val :
      (∑ i : Fin p,
        centeredBitVec p x (finRevIdx p i) *
          dyadicLinearFormMax p ((cyclicShiftVec p)^[i.val] (centeredBitVec p x))) =
        (p : ℝ) / 12 * ((2 : ℝ) ^ p - 1) := by
    have hterm : ∀ i : Fin p,
        centeredBitVec p x (finRevIdx p i) *
          dyadicLinearFormMax p ((cyclicShiftVec p)^[i.val] (centeredBitVec p x)) =
          ((2 : ℝ) ^ p - 1) / 12 := by
      intro i
      rw [hy_alt (finRevIdx p i), finRevIdx_val, hiter_y i.val, map_smul, smul_eq_mul, hlin_y]
      have hrev_pow : (-1 : ℝ) ^ (p - 1 - i.val) = -((-1 : ℝ) ^ i.val) := by
        rcases heven with ⟨m, hm⟩
        have hpar : (p - 1 - i.val) + i.val = 2 * m - 1 := by omega
        have hprod : (-1 : ℝ) ^ (p - 1 - i.val) * (-1 : ℝ) ^ i.val = -1 := by
          rw [← pow_add, hpar]
          have hodd : Odd (2 * m - 1) := ⟨m - 1, by omega⟩
          exact hodd.neg_one_pow
        have hsq : (-1 : ℝ) ^ i.val * (-1 : ℝ) ^ i.val = 1 := by
          rw [← pow_add, ← two_mul]
          exact Even.neg_one_pow (even_two_mul i.val)
        calc (-1 : ℝ) ^ (p - 1 - i.val)
            = (-1 : ℝ) ^ (p - 1 - i.val) * ((-1 : ℝ) ^ i.val * (-1 : ℝ) ^ i.val) := by
              rw [hsq, mul_one]
          _ = ((-1 : ℝ) ^ (p - 1 - i.val) * (-1 : ℝ) ^ i.val) * (-1 : ℝ) ^ i.val := by ring
          _ = -((-1 : ℝ) ^ i.val) := by rw [hprod]; ring
      have hsq : (-1 : ℝ) ^ i.val * (-1 : ℝ) ^ i.val = 1 := by
        rw [← pow_add, ← two_mul]
        exact Even.neg_one_pow (even_two_mul i.val)
      rw [hrev_pow]
      calc (-((-1 : ℝ) ^ i.val) / 2) * ((-1 : ℝ) ^ i.val * -(((2 : ℝ) ^ p - 1) / 6))
          = ((-1 : ℝ) ^ i.val * (-1 : ℝ) ^ i.val) * (((2 : ℝ) ^ p - 1) / 12) := by ring
        _ = ((2 : ℝ) ^ p - 1) / 12 := by rw [hsq, one_mul]
    simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  refine ⟨x, hx, optimalSlope p x, optimalSlope_lt, ?_⟩
  rw [dyadicDeviation_optimalSlope, maxOverSlope_eq_centered_quadratic hp hx, hquad_val]
  field_simp [ne_of_gt hden]
  ring

end

end Papers.arxiv_2311_10064
