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

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
public import Papers.arxiv_2311_10064.Defs

import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Data.Nat.Bitwise
import Mathlib.Probability.ProbabilityMassFunction.Integrals
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Dynamical Representation and Riemann-Sum Approximation of Characteristic Functions

Formalization of the first half of Section 4 of `arXiv:2311.10064v1` (*Analyzing Deviations of
Dyadic Lines in Fast Hough Transform*), under standard Lean axioms:

1. **Dynamical representation of elementary rounding errors**: agreement of
   `sawtoothCentered (doublingMap^[k] (repeatingBinaryPoint p j))` with `basicDyadicError p k j`.
2. **Characteristic function factorization**: averaging out the slope coordinates `t` expresses the
   characteristic function of `E(x, t) / √p` as the average of `charFunProduct p ξ` over the
   repeating binary lattice `Δ_p`.
3. **Piecewise affine extension and mean-value bound**: on each dyadic subinterval
   `[j / 2^p, (j + 1) / 2^p)`, `charFunProduct p ξ` agrees on `[j / 2^p, (j + 1) / 2^p)` (and at
   `repeatingBinaryPoint p j`) with a smooth extension whose derivative is bounded by
   `|ξ| / √p * ((2^p - 1) / 2)`.
4. **Riemann-sum vs integral approximation**: bound on the discrepancy between
   `∫ x in 0..1, charFunProduct p ξ x` and the Riemann sum over `Δ_p`.
-/

public section

namespace Papers.arxiv_2311_10064

noncomputable section

/-! ### Dynamical representation on repeating binary fractions -/

private lemma two_pow_sub_one_pos {p : ℕ} (hp : 1 ≤ p) : (0 : ℝ) < (2 : ℝ) ^ p - 1 := by
  have h1 : (2 : ℝ) ^ 1 ≤ (2 : ℝ) ^ p := by
    gcongr
    norm_num
  linarith

private lemma sum_range_two_pow_real (p : ℕ) :
    (∑ k ∈ Finset.range p, (2 : ℝ) ^ k) = (2 : ℝ) ^ p - 1 := by
  induction p with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, pow_succ']
    ring

private lemma doublingMap_iter_one (k : ℕ) (hk : 1 ≤ k) : doublingMap^[k] 1 = 0 := by
  have h1 : doublingMap 1 = 0 := by
    rw [doublingMap_def]
    norm_num [Int.fract]
  have h0 : doublingMap 0 = 0 := by
    rw [doublingMap_def]
    norm_num [Int.fract]
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.mp hk)
  induction m with
  | zero => simpa using h1
  | succ m ih =>
    rw [Function.iterate_succ_apply', ih (Nat.le_add_left 1 m), h0]

private lemma doublingMap_nat_div_two_pow_sub_one {p r : ℕ} (hp : 1 ≤ p) :
    doublingMap ((r : ℝ) / ((2 : ℝ) ^ p - 1)) =
      (((2 * r) % (2 ^ p - 1) : ℕ) : ℝ) / ((2 : ℝ) ^ p - 1) := by
  rw [doublingMap_def]
  have hden : (0 : ℝ) < (2 : ℝ) ^ p - 1 := two_pow_sub_one_pos hp
  let M : ℕ := 2 ^ p - 1
  have hM_cast : (M : ℝ) = (2 : ℝ) ^ p - 1 := by
    simp only [M, Nat.cast_sub Nat.one_le_two_pow, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]
  have hM_ne : (M : ℝ) ≠ 0 := by
    rw [hM_cast]
    exact ne_of_gt hden
  have hdiv : 2 * r = (2 * r / M) * M + (2 * r) % M := by
    linarith [Nat.div_add_mod (2 * r) M]
  have hsplit : 2 * ((r : ℝ) / ((2 : ℝ) ^ p - 1)) =
      ((2 * r / M : ℕ) : ℝ) + (((2 * r) % M : ℕ) : ℝ) / ((2 : ℝ) ^ p - 1) := by
    have hcast : ((2 * r : ℕ) : ℝ) = ((2 * r / M : ℕ) : ℝ) * (M : ℝ) + (((2 * r) % M : ℕ) : ℝ) := by
      exact_mod_cast hdiv
    rw [← hM_cast]
    field_simp [hM_ne]
    push_cast at hcast ⊢
    linarith
  rw [hsplit, Int.fract_natCast_add, Int.fract_eq_self.mpr]
  refine ⟨by positivity, ?_⟩
  rw [div_lt_one hden, ← hM_cast]
  exact_mod_cast Nat.mod_lt (2 * r) (Nat.sub_pos_of_lt (Nat.one_lt_two_pow (by omega)))

private lemma doublingMap_iter_repeatingBinaryPoint_lt {p j : ℕ} (hp : 1 ≤ p)
    (hj : j < 2 ^ p - 1) (k : ℕ) :
    doublingMap^[k] (repeatingBinaryPoint p j) =
      (((2 ^ k * j) % (2 ^ p - 1) : ℕ) : ℝ) / ((2 : ℝ) ^ p - 1) := by
  induction k with
  | zero =>
    rw [Function.iterate_zero, id_eq, repeatingBinaryPoint_def, pow_zero, one_mul,
      Nat.mod_eq_of_lt hj]
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, doublingMap_nat_div_two_pow_sub_one hp]
    congr 2
    rw [Nat.mul_mod_mod, pow_succ', mul_assoc]

private lemma sawtoothCentered_nat_div_two_pow_sub_one {p r : ℕ} (hp : 1 ≤ p)
    (hr : r < 2 ^ p - 1) :
    sawtoothCentered ((r : ℝ) / ((2 : ℝ) ^ p - 1)) =
      (round ((r : ℝ) / ((2 : ℝ) ^ p - 1)) : ℝ) - (r : ℝ) / ((2 : ℝ) ^ p - 1) := by
  have hden : (0 : ℝ) < (2 : ℝ) ^ p - 1 := two_pow_sub_one_pos hp
  have hM_cast : ((2 ^ p - 1 : ℕ) : ℝ) = (2 : ℝ) ^ p - 1 := by
    rw [Nat.cast_sub Nat.one_le_two_pow, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]
  by_cases hlt : (r : ℝ) / ((2 : ℝ) ^ p - 1) < (1 / 2 : ℝ)
  · rw [sawtoothCentered_of_lt hlt]
    have hround : round ((r : ℝ) / ((2 : ℝ) ^ p - 1)) = 0 := by
      apply round_eq_iff.mpr
      simp only [Set.mem_Ico]
      refine ⟨?_, by linarith⟩
      have hnonneg : (0 : ℝ) ≤ (r : ℝ) / ((2 : ℝ) ^ p - 1) := by positivity
      linarith
    rw [hround]
    simp
  · have hge : (1 / 2 : ℝ) ≤ (r : ℝ) / ((2 : ℝ) ^ p - 1) := not_lt.mp hlt
    rw [sawtoothCentered_of_ge hge]
    have hround : round ((r : ℝ) / ((2 : ℝ) ^ p - 1)) = 1 := by
      apply round_eq_iff.mpr
      simp only [Int.cast_one, Set.mem_Ico]
      refine ⟨by linarith, ?_⟩
      have hr_le : (r : ℝ) ≤ (2 : ℝ) ^ p - 1 := by
        rw [← hM_cast]
        exact_mod_cast le_of_lt hr
      rw [div_lt_iff₀ hden]
      linarith
    rw [hround]
    simp

/-- On the repeating binary lattice `Δ_p`, `f(T^k(j / (2^p - 1)))` agrees with the elementary
rounding error `E_k(j)` (`main.tex:673-684`). -/
theorem sawtoothCentered_doublingMap_iter_repeatingBinaryPoint {p j k : ℕ}
    (hp : 1 ≤ p) (hj : j < 2 ^ p) :
    sawtoothCentered (doublingMap^[k] (repeatingBinaryPoint p j)) = basicDyadicError p k j := by
  have hden : (0 : ℝ) < (2 : ℝ) ^ p - 1 := two_pow_sub_one_pos hp
  have hden_ne : (2 : ℝ) ^ p - 1 ≠ 0 := ne_of_gt hden
  have hM_cast : ((2 ^ p - 1 : ℕ) : ℝ) = (2 : ℝ) ^ p - 1 := by
    rw [Nat.cast_sub Nat.one_le_two_pow, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]
  rcases eq_or_lt_of_le (Nat.le_sub_one_of_lt hj) with rfl | hj_lt
  · have hpt : repeatingBinaryPoint p (2 ^ p - 1) = 1 := by
      rw [repeatingBinaryPoint_def, hM_cast, div_self hden_ne]
    have herr : basicDyadicError p k (2 ^ p - 1) = 0 := by
      rw [basicDyadicError_def, basicDyadicLine_def, hM_cast, mul_div_cancel_right₀ _ hden_ne]
      have hround : round ((2 : ℝ) ^ k) = ((2 ^ k : ℕ) : ℤ) := by
        have hcast : ((2 : ℝ) ^ k) = (((2 ^ k : ℕ) : ℤ) : ℝ) := by push_cast; rfl
        rw [hcast, round_intCast]
      rw [hround]
      push_cast
      ring
    rw [hpt, herr]
    rcases eq_or_ne k 0 with rfl | hk0
    · simp only [Function.iterate_zero, id_eq]
      rw [sawtoothCentered_of_ge (by norm_num)]
      ring
    · rw [doublingMap_iter_one k (Nat.one_le_iff_ne_zero.mpr hk0),
        sawtoothCentered_of_lt (by norm_num), neg_zero]
  · rw [doublingMap_iter_repeatingBinaryPoint_lt hp hj_lt k]
    let M : ℕ := 2 ^ p - 1
    let q : ℕ := (2 ^ k * j) / M
    let r : ℕ := (2 ^ k * j) % M
    have hr_lt : r < 2 ^ p - 1 :=
      Nat.mod_lt _ (Nat.sub_pos_of_lt (Nat.one_lt_two_pow (by omega)))
    rw [sawtoothCentered_nat_div_two_pow_sub_one hp hr_lt, basicDyadicError_def,
      basicDyadicLine_def]
    have hsplit : ((2 : ℝ) ^ k * (j : ℝ)) / ((2 : ℝ) ^ p - 1) =
        ((q : ℤ) : ℝ) + (r : ℝ) / ((2 : ℝ) ^ p - 1) := by
      have hdiv : 2 ^ k * j = q * M + r := by
        have h := Nat.div_add_mod (2 ^ k * j) M
        dsimp only [q, r]
        linarith
      have hcast : ((2 ^ k * j : ℕ) : ℝ) = (q : ℝ) * (M : ℝ) + (r : ℝ) := by exact_mod_cast hdiv
      have hM' : (M : ℝ) = (2 : ℝ) ^ p - 1 := hM_cast
      have hM_ne : (M : ℝ) ≠ 0 := by rwa [hM']
      rw [← hM']
      field_simp [hM_ne]
      push_cast at hcast ⊢
      linarith
    rw [hsplit, round_eq, round_eq, add_assoc, Int.floor_intCast_add]
    push_cast
    ring

/-! ### Characteristic function factorization over slopes -/

private lemma sum_range_two_pow_prod_ite (p : ℕ) (a : ℕ → ℂ) :
    ∑ t ∈ Finset.range (2 ^ p), ∏ k ∈ Finset.range p, (if t.testBit k then a k else 1) =
      ∏ k ∈ Finset.range p, (1 + a k) := by
  induction p generalizing a with
  | zero => simp
  | succ p ih =>
    rw [pow_succ', Finset.prod_range_succ']
    have hsplit :
        (∑ t ∈ Finset.range (2 * 2 ^ p),
          ∏ k ∈ Finset.range (p + 1), (if t.testBit k then a k else 1)) =
        (∑ q ∈ Finset.range (2 ^ p),
          ∏ k ∈ Finset.range (p + 1), (if (2 * q).testBit k then a k else 1)) +
        (∑ q ∈ Finset.range (2 ^ p),
          ∏ k ∈ Finset.range (p + 1), (if (2 * q + 1).testBit k then a k else 1)) := by
      clear ih
      induction 2 ^ p with
      | zero => simp
      | succ n ihn =>
        have h2 : 2 * (n + 1) = (2 * n + 1) + 1 := by omega
        rw [h2, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
          Finset.sum_range_succ, ihn]
        ring
    rw [hsplit]
    have heven : ∀ q : ℕ,
        (∏ k ∈ Finset.range (p + 1), (if (2 * q).testBit k then a k else 1)) =
          ∏ k ∈ Finset.range p, (if q.testBit k then a (k + 1) else 1) := by
      intro q
      rw [Finset.prod_range_succ']
      have h0 : (2 * q).testBit 0 = false := by simp [Nat.testBit_zero]
      have hsucc : ∀ k : ℕ, (2 * q).testBit (k + 1) = q.testBit k := by
        intro k
        simp [Nat.testBit, Nat.shiftRight_eq_div_pow, pow_succ', ← Nat.div_div_eq_div_mul]
      simp [h0, hsucc]
    have hodd : ∀ q : ℕ,
        (∏ k ∈ Finset.range (p + 1), (if (2 * q + 1).testBit k then a k else 1)) =
          a 0 * ∏ k ∈ Finset.range p, (if q.testBit k then a (k + 1) else 1) := by
      intro q
      rw [Finset.prod_range_succ']
      have h0 : (2 * q + 1).testBit 0 = true := by simp [Nat.testBit_zero]
      have hsucc : ∀ k : ℕ, (2 * q + 1).testBit (k + 1) = q.testBit k := by
        intro k
        have hdiv : (2 * q + 1) / 2 = q := by omega
        simp [Nat.testBit, Nat.shiftRight_eq_div_pow, pow_succ', ← Nat.div_div_eq_div_mul, hdiv]
      simp only [h0, ite_true, hsucc]
      exact mul_comm _ _
    simp_rw [heven, hodd, ← Finset.mul_sum, ih (fun k ↦ a (k + 1))]
    ring

/-- Characteristic function factorization (`main.tex:706-723`): averaging out the uniform slope
coordinate `t` writes `𝔼[exp(i ξ E(x, t) / √p)]` as the average of `charFunProduct p ξ` over the
repeating binary points `repeatingBinaryPoint p j`. -/
theorem charFun_dyadicDeviation_div_sqrt_eq_sum {p : ℕ} (hp : 1 ≤ p) (ξ : ℝ) :
    MeasureTheory.charFun
        ((uniformImageMeasure p).map (fun ω ↦ dyadicDeviationRV p ω / Real.sqrt p)) ξ =
      (2 : ℂ)⁻¹ ^ p *
        ∑ j ∈ Finset.range (2 ^ p), charFunProduct p ξ (repeatingBinaryPoint p j) := by
  rw [MeasureTheory.charFun_apply_real,
    MeasureTheory.integral_map (Measurable.aemeasurable (by fun_prop))
      (Measurable.aestronglyMeasurable (by fun_prop))]
  have hmeas : uniformImageMeasure p = (uniformImagePMF p).toMeasure := rfl
  rw [hmeas, PMF.integral_eq_sum]
  have hpmf : ∀ ω : Fin (2 ^ p) × Fin (2 ^ p),
      (uniformImagePMF p ω).toReal = (2 : ℝ)⁻¹ ^ p * (2 : ℝ)⁻¹ ^ p := by
    intro ω
    have hval : uniformImagePMF p ω = ((2 : ENNReal) ^ (2 * p))⁻¹ := rfl
    rw [hval, ENNReal.toReal_inv, ENNReal.toReal_pow]
    simp only [ENNReal.toReal_ofNat, two_mul, pow_add, mul_inv, inv_pow]
  simp_rw [hpmf, Complex.real_smul, Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_inv,
    Complex.ofReal_ofNat]
  rw [Fintype.sum_prod_type]
  have houter :
      (∑ x : Fin (2 ^ p), ∑ y : Fin (2 ^ p),
        ((2 : ℂ)⁻¹ ^ p * (2 : ℂ)⁻¹ ^ p) *
          Complex.exp ((ξ : ℂ) * ((dyadicDeviationRV p (x, y) / Real.sqrt p : ℝ) : ℂ) *
            Complex.I)) =
      (2 : ℂ)⁻¹ ^ p * ∑ j ∈ Finset.range (2 ^ p),
        ((2 : ℂ)⁻¹ ^ p * ∑ t ∈ Finset.range (2 ^ p),
          Complex.exp ((ξ : ℂ) * ((dyadicDeviation p j t / Real.sqrt p : ℝ) : ℂ) * Complex.I)) := by
    have h1 := Fin.sum_univ_eq_sum_range (fun j ↦
      if hj : j < 2 ^ p then
        ∑ t ∈ Finset.range (2 ^ p),
          ((2 : ℂ)⁻¹ ^ p * (2 : ℂ)⁻¹ ^ p) *
            Complex.exp ((ξ : ℂ) * ((dyadicDeviation p j t / Real.sqrt p : ℝ) : ℂ) * Complex.I)
      else 0) (2 ^ p)
    have h2 :
        (∑ x : Fin (2 ^ p), ∑ y : Fin (2 ^ p),
          ((2 : ℂ)⁻¹ ^ p * (2 : ℂ)⁻¹ ^ p) *
            Complex.exp ((ξ : ℂ) * ((dyadicDeviationRV p (x, y) / Real.sqrt p : ℝ) : ℂ) *
              Complex.I)) =
        ∑ x : Fin (2 ^ p),
          if hx : x.val < 2 ^ p then
            ∑ t ∈ Finset.range (2 ^ p),
              ((2 : ℂ)⁻¹ ^ p * (2 : ℂ)⁻¹ ^ p) *
                Complex.exp ((ξ : ℂ) * ((dyadicDeviation p x.val t / Real.sqrt p : ℝ) : ℂ) *
                  Complex.I)
          else 0 := by
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      simp only [x.isLt, ↓reduceDIte, dyadicDeviationRV_def]
      exact Fin.sum_univ_eq_sum_range (fun t ↦
        ((2 : ℂ)⁻¹ ^ p * (2 : ℂ)⁻¹ ^ p) *
          Complex.exp ((ξ : ℂ) * ((dyadicDeviation p x.val t / Real.sqrt p : ℝ) : ℂ) * Complex.I))
        (2 ^ p)
    rw [h2, h1, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    simp only [Finset.mem_range.mp hj, ↓reduceDIte, Finset.mul_sum]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    ring
  rw [houter]
  congr 1
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hj_lt : j < 2 ^ p := Finset.mem_range.mp hj
  rw [charFunProduct_def]
  congr 1
  let a : ℕ → ℂ := fun k ↦
    Complex.exp (Complex.I * (ξ : ℂ) *
      (sawtoothCentered (doublingMap^[k] (repeatingBinaryPoint p j)) : ℂ) / (Real.sqrt p : ℂ))
  have hterm : ∀ t ∈ Finset.range (2 ^ p),
      Complex.exp ((ξ : ℂ) * ((dyadicDeviation p j t / Real.sqrt p : ℝ) : ℂ) * Complex.I) =
        ∏ k ∈ Finset.range p, (if t.testBit k then a k else 1) := by
    intro t ht
    have ht_lt : t < 2 ^ p := Finset.mem_range.mp ht
    rw [dyadicDeviation_eq_sum_basicDyadicError ht_lt]
    simp_rw [← sawtoothCentered_doublingMap_iter_repeatingBinaryPoint hp hj_lt]
    have hexp_arg :
        (ξ : ℂ) *
          (((∑ k ∈ Finset.range p, ((t.testBit k).toNat : ℝ) *
              sawtoothCentered (doublingMap^[k] (repeatingBinaryPoint p j))) /
              Real.sqrt p : ℝ) : ℂ) * Complex.I =
        ∑ k ∈ Finset.range p,
          ((t.testBit k).toNat : ℂ) *
            (Complex.I * (ξ : ℂ) *
              (sawtoothCentered (doublingMap^[k] (repeatingBinaryPoint p j)) : ℂ) /
              (Real.sqrt p : ℂ)) := by
      push_cast
      rw [Finset.sum_div, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      ring
    rw [hexp_arg, Complex.exp_sum]
    refine Finset.prod_congr rfl fun k _ ↦ ?_
    cases t.testBit k <;> simp [a]
  rw [Finset.sum_congr rfl hterm, sum_range_two_pow_prod_ite]

/-! ### Dyadic subintervals, piecewise affine extension, and MVT bound -/

/-- Dyadic grid point `j / 2^p`. -/
@[expose] def dyadicGridPoint (p j : ℕ) : ℝ :=
  (j : ℝ) / (2 : ℝ) ^ p

theorem dyadicGridPoint_def (p j : ℕ) :
    dyadicGridPoint p j = (j : ℝ) / (2 : ℝ) ^ p := rfl

@[simp]
theorem dyadicGridPoint_zero (p : ℕ) : dyadicGridPoint p 0 = 0 := by
  simp [dyadicGridPoint_def]

@[simp]
theorem dyadicGridPoint_two_pow (p : ℕ) : dyadicGridPoint p (2 ^ p) = 1 := by
  rw [dyadicGridPoint_def]
  push_cast
  exact div_self (by positivity)

theorem dyadicGridPoint_succ_sub (p j : ℕ) :
    dyadicGridPoint p (j + 1) - dyadicGridPoint p j = (2 : ℝ)⁻¹ ^ p := by
  rw [dyadicGridPoint_def, dyadicGridPoint_def, inv_pow]
  push_cast
  ring

/-- Each repeating binary point `x_j = j / (2^p - 1)` lies in `[j / 2^p, (j + 1) / 2^p]`
(`main.tex:751`). -/
theorem repeatingBinaryPoint_mem_Icc {p j : ℕ} (hp : 1 ≤ p) (hj : j < 2 ^ p) :
    repeatingBinaryPoint p j ∈ Set.Icc (dyadicGridPoint p j) (dyadicGridPoint p (j + 1)) := by
  rw [Set.mem_Icc, repeatingBinaryPoint_def, dyadicGridPoint_def, dyadicGridPoint_def]
  have hden1 : (0 : ℝ) < (2 : ℝ) ^ p - 1 := two_pow_sub_one_pos hp
  have hden2 : (0 : ℝ) < (2 : ℝ) ^ p := by positivity
  refine ⟨?_, ?_⟩
  · rw [div_le_div_iff₀ hden2 hden1]
    have hj_nonneg : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
    nlinarith
  · rw [div_le_div_iff₀ hden1 hden2]
    have hj_le : (j : ℝ) ≤ (2 : ℝ) ^ p - 1 := by
      have hj1 : j ≤ 2 ^ p - 1 := Nat.le_sub_one_of_lt hj
      have hjr : (j : ℝ) ≤ ((2 ^ p - 1 : ℕ) : ℝ) := by exact_mod_cast hj1
      rwa [Nat.cast_sub Nat.one_le_two_pow, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one] at hjr
    push_cast
    nlinarith

/-- On `[j / 2^p, (j + 1) / 2^p)`, `T^k(x) = 2^k x - ⌊2^k j / 2^p⌋` for `k ≤ p`. -/
theorem doublingMap_iter_eq_on_Ico {p j k : ℕ} (hj : j < 2 ^ p) (hk : k ≤ p) {x : ℝ}
    (hx : x ∈ Set.Ico (dyadicGridPoint p j) (dyadicGridPoint p (j + 1))) :
    doublingMap^[k] x = (2 : ℝ) ^ k * x - ((2 ^ k * j / 2 ^ p : ℕ) : ℝ) := by
  rw [Set.mem_Ico, dyadicGridPoint_def, dyadicGridPoint_def] at hx
  have hden : (0 : ℝ) < (2 : ℝ) ^ p := by positivity
  induction k with
  | zero =>
    have hq0 : 2 ^ 0 * j / 2 ^ p = 0 := Nat.div_eq_of_lt (by simpa using hj)
    rw [hq0]
    simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih (Nat.le_of_succ_le hk), doublingMap_def]
    let qk : ℕ := 2 ^ k * j / 2 ^ p
    let q : ℕ := 2 ^ (k + 1) * j / 2 ^ p
    let r : ℕ := (2 ^ (k + 1) * j) % 2 ^ p
    have hdvd : 2 ^ (k + 1) ∣ 2 ^ p := Nat.pow_dvd_pow 2 hk
    have hr_eq : r = 2 ^ (k + 1) * j - 2 ^ p * q :=
      (Nat.sub_eq_of_eq_add' (Nat.div_add_mod (2 ^ (k + 1) * j) (2 ^ p)).symm).symm
    have hr_dvd : 2 ^ (k + 1) ∣ r := by
      rw [hr_eq]
      exact Nat.dvd_sub (dvd_mul_right _ _) (dvd_mul_of_dvd_left hdvd _)
    have hr_lt : r < 2 ^ p := Nat.mod_lt _ (Nat.two_pow_pos p)
    have hr_add_le : r + 2 ^ (k + 1) ≤ 2 ^ p := by
      obtain ⟨c, hc⟩ := hdvd
      obtain ⟨d, hd⟩ := hr_dvd
      have hdc : d < c := by
        rw [hc, hd] at hr_lt
        exact Nat.lt_of_mul_lt_mul_left hr_lt
      rw [hc, hd]
      have hd1 : d + 1 ≤ c := hdc
      calc 2 ^ (k + 1) * d + 2 ^ (k + 1) = 2 ^ (k + 1) * (d + 1) := by ring
        _ ≤ 2 ^ (k + 1) * c := Nat.mul_le_mul_left _ hd1
    have hq_ge : 2 * qk ≤ q := by
      have h1 : 2 * (qk * 2 ^ p) ≤ 2 * (2 ^ k * j) :=
        Nat.mul_le_mul_left 2 (Nat.div_mul_le_self (2 ^ k * j) (2 ^ p))
      have h2 : (2 * qk) * 2 ^ p ≤ 2 ^ (k + 1) * j := by
        calc (2 * qk) * 2 ^ p = 2 * (qk * 2 ^ p) := by ring
          _ ≤ 2 * (2 ^ k * j) := h1
          _ = 2 ^ (k + 1) * j := by rw [pow_succ']; ring
      exact (Nat.le_div_iff_mul_le (Nat.two_pow_pos p)).mpr h2
    have hsplit : 2 * ((2 : ℝ) ^ k * x - (qk : ℝ)) =
        ((q - 2 * qk : ℕ) : ℝ) + ((2 : ℝ) ^ (k + 1) * x - (q : ℝ)) := by
      rw [Nat.cast_sub hq_ge]
      push_cast
      ring
    rw [hsplit, Int.fract_natCast_add, Int.fract_eq_self.mpr]
    have hdiv_nat : 2 ^ (k + 1) * j = q * 2 ^ p + r := by
      have h := Nat.div_add_mod (2 ^ (k + 1) * j) (2 ^ p)
      dsimp only [q, r]
      linarith
    have hdiv : ((2 ^ (k + 1) * j : ℕ) : ℝ) = (q : ℝ) * (2 : ℝ) ^ p + (r : ℝ) := by
      exact_mod_cast hdiv_nat
    refine ⟨?_, ?_⟩
    · have hlow : ((2 ^ (k + 1) * j : ℕ) : ℝ) / (2 : ℝ) ^ p ≤ (2 : ℝ) ^ (k + 1) * x := by
        rw [div_le_iff₀ hden]
        have hx1 : (j : ℝ) ≤ x * (2 : ℝ) ^ p := (div_le_iff₀ hden).mp hx.1
        push_cast
        nlinarith [pow_nonneg (zero_le_two : (0 : ℝ) ≤ 2) (k + 1)]
      have hqr : (q : ℝ) ≤ ((2 ^ (k + 1) * j : ℕ) : ℝ) / (2 : ℝ) ^ p := by
        rw [le_div_iff₀ hden, hdiv]
        linarith [Nat.cast_nonneg (α := ℝ) r]
      linarith
    · have hhigh : (2 : ℝ) ^ (k + 1) * x <
          ((2 ^ (k + 1) * j + 2 ^ (k + 1) : ℕ) : ℝ) / (2 : ℝ) ^ p := by
        rw [lt_div_iff₀ hden]
        have hx2 : x * (2 : ℝ) ^ p < ((j + 1 : ℕ) : ℝ) := (lt_div_iff₀ hden).mp hx.2
        calc (2 : ℝ) ^ (k + 1) * x * (2 : ℝ) ^ p
            = (2 : ℝ) ^ (k + 1) * (x * (2 : ℝ) ^ p) := by ring
          _ < (2 : ℝ) ^ (k + 1) * ((j + 1 : ℕ) : ℝ) := by gcongr
          _ = ((2 ^ (k + 1) * j + 2 ^ (k + 1) : ℕ) : ℝ) := by push_cast; ring
      have hqr : ((2 ^ (k + 1) * j + 2 ^ (k + 1) : ℕ) : ℝ) / (2 : ℝ) ^ p ≤ (q : ℝ) + 1 := by
        rw [div_le_iff₀ hden]
        have hr_cast : (r : ℝ) + (2 : ℝ) ^ (k + 1) ≤ (2 : ℝ) ^ p := by exact_mod_cast hr_add_le
        push_cast at hdiv ⊢
        linarith
      linarith

/-- Smooth affine extension of `f ∘ T^k` from `[j / 2^p, (j + 1) / 2^p)` to `ℝ`. -/
@[expose] def dyadicSawtoothExt (p j k : ℕ) (x : ℝ) : ℝ :=
  (if (2 ^ k * j) % 2 ^ p < 2 ^ (p - 1) then ((2 ^ k * j / 2 ^ p : ℕ) : ℝ)
    else ((2 ^ k * j / 2 ^ p + 1 : ℕ) : ℝ)) - (2 : ℝ) ^ k * x

theorem dyadicSawtoothExt_def (p j k : ℕ) (x : ℝ) :
    dyadicSawtoothExt p j k x =
      (if (2 ^ k * j) % 2 ^ p < 2 ^ (p - 1) then ((2 ^ k * j / 2 ^ p : ℕ) : ℝ)
        else ((2 ^ k * j / 2 ^ p + 1 : ℕ) : ℝ)) - (2 : ℝ) ^ k * x := rfl

/-- On `[j / 2^p, (j + 1) / 2^p)`, `f(T^k(x))` coincides with `dyadicSawtoothExt p j k x`
(`main.tex:754-759`). -/
theorem sawtoothCentered_doublingMap_iter_eq_ext_on_Ico {p j k : ℕ} (hj : j < 2 ^ p) (hk : k < p)
    {x : ℝ} (hx : x ∈ Set.Ico (dyadicGridPoint p j) (dyadicGridPoint p (j + 1))) :
    sawtoothCentered (doublingMap^[k] x) = dyadicSawtoothExt p j k x := by
  have hp : 1 ≤ p := Nat.one_le_of_lt hk
  rw [doublingMap_iter_eq_on_Ico hj (Nat.le_of_lt hk) hx, dyadicSawtoothExt_def]
  rw [Set.mem_Ico, dyadicGridPoint_def, dyadicGridPoint_def] at hx
  have hden : (0 : ℝ) < (2 : ℝ) ^ p := by positivity
  let q : ℕ := 2 ^ k * j / 2 ^ p
  let r : ℕ := (2 ^ k * j) % 2 ^ p
  have hdiv_nat : 2 ^ k * j = q * 2 ^ p + r := by
    have h := Nat.div_add_mod (2 ^ k * j) (2 ^ p)
    dsimp only [q, r]
    linarith
  have hdiv : ((2 ^ k * j : ℕ) : ℝ) = (q : ℝ) * (2 : ℝ) ^ p + (r : ℝ) := by
    exact_mod_cast hdiv_nat
  have hp2 : (2 : ℝ) ^ p = 2 * (2 : ℝ) ^ (p - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hp, pow_succ']
  split_ifs with hlt
  · have hdvd : 2 ^ k ∣ 2 ^ (p - 1) := Nat.pow_dvd_pow 2 (Nat.le_sub_one_of_lt hk)
    have hr_eq : r = 2 ^ k * j - 2 ^ p * q :=
      (Nat.sub_eq_of_eq_add' (Nat.div_add_mod (2 ^ k * j) (2 ^ p)).symm).symm
    have hr_dvd : 2 ^ k ∣ r := by
      rw [hr_eq]
      exact Nat.dvd_sub (dvd_mul_right _ _)
        (dvd_mul_of_dvd_left (Nat.pow_dvd_pow 2 (Nat.le_of_lt hk)) _)
    have hr_add_le : r + 2 ^ k ≤ 2 ^ (p - 1) := by
      obtain ⟨c, hc⟩ := hdvd
      obtain ⟨d, hd⟩ := hr_dvd
      have hlt' : r < 2 ^ (p - 1) := hlt
      have hdc : d < c := by
        rw [hc, hd] at hlt'
        exact Nat.lt_of_mul_lt_mul_left hlt'
      rw [hc, hd]
      have hd1 : d + 1 ≤ c := hdc
      calc 2 ^ k * d + 2 ^ k = 2 ^ k * (d + 1) := by ring
        _ ≤ 2 ^ k * c := Nat.mul_le_mul_left _ hd1
    have hlt_half : (2 : ℝ) ^ k * x - (q : ℝ) < (1 / 2 : ℝ) := by
      have hx2 : x * (2 : ℝ) ^ p < ((j + 1 : ℕ) : ℝ) := (lt_div_iff₀ hden).mp hx.2
      have hr_cast : (r : ℝ) + (2 : ℝ) ^ k ≤ (2 : ℝ) ^ (p - 1) := by exact_mod_cast hr_add_le
      have hmul_lt : ((2 : ℝ) ^ k * x - (q : ℝ)) * (2 : ℝ) ^ p < (2 : ℝ) ^ (p - 1) := by
        calc ((2 : ℝ) ^ k * x - (q : ℝ)) * (2 : ℝ) ^ p
            = (2 : ℝ) ^ k * (x * (2 : ℝ) ^ p) - (q : ℝ) * (2 : ℝ) ^ p := by ring
          _ < (2 : ℝ) ^ k * ((j + 1 : ℕ) : ℝ) - (q : ℝ) * (2 : ℝ) ^ p := by gcongr
          _ = (r : ℝ) + (2 : ℝ) ^ k := by push_cast at hdiv ⊢; linarith
          _ ≤ (2 : ℝ) ^ (p - 1) := hr_cast
      rw [hp2] at hmul_lt
      have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ (p - 1) := by positivity
      nlinarith
    rw [sawtoothCentered_of_lt hlt_half]
    ring
  · have hge_r : 2 ^ (p - 1) ≤ r := not_lt.mp hlt
    have hge_half : (1 / 2 : ℝ) ≤ (2 : ℝ) ^ k * x - (q : ℝ) := by
      have hx1 : (j : ℝ) ≤ x * (2 : ℝ) ^ p := (div_le_iff₀ hden).mp hx.1
      have hr_cast : (2 : ℝ) ^ (p - 1) ≤ (r : ℝ) := by exact_mod_cast hge_r
      push_cast at hdiv ⊢
      nlinarith [pow_nonneg (zero_le_two : (0 : ℝ) ≤ 2) k]
    rw [sawtoothCentered_of_ge hge_half]
    push_cast
    ring

/-- At `repeatingBinaryPoint p j`, `f(T^k(x_j))` also coincides with `dyadicSawtoothExt p j k x_j`
for every `j < 2^p` (including the right boundary `j = 2^p - 1`). -/
theorem sawtoothCentered_doublingMap_iter_repeatingBinaryPoint_eq_ext {p j k : ℕ}
    (hp : 1 ≤ p) (hj : j < 2 ^ p) (hk : k < p) :
    sawtoothCentered (doublingMap^[k] (repeatingBinaryPoint p j)) =
      dyadicSawtoothExt p j k (repeatingBinaryPoint p j) := by
  rcases eq_or_lt_of_le (Nat.le_sub_one_of_lt hj) with rfl | hj_lt
  · have hden : (0 : ℝ) < (2 : ℝ) ^ p - 1 := two_pow_sub_one_pos hp
    have hden_ne : (2 : ℝ) ^ p - 1 ≠ 0 := ne_of_gt hden
    have hM_cast : ((2 ^ p - 1 : ℕ) : ℝ) = (2 : ℝ) ^ p - 1 := by
      rw [Nat.cast_sub Nat.one_le_two_pow, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]
    have hpt : repeatingBinaryPoint p (2 ^ p - 1) = 1 := by
      rw [repeatingBinaryPoint_def, hM_cast, div_self hden_ne]
    rw [sawtoothCentered_doublingMap_iter_repeatingBinaryPoint hp hj, hpt,
      basicDyadicError_def, basicDyadicLine_def, hM_cast, mul_div_cancel_right₀ _ hden_ne,
      dyadicSawtoothExt_def]
    have hround : round ((2 : ℝ) ^ k) = ((2 ^ k : ℕ) : ℤ) := by
      have hcast : ((2 : ℝ) ^ k) = (((2 ^ k : ℕ) : ℤ) : ℝ) := by push_cast; rfl
      rw [hcast, round_intCast]
    rw [hround]
    have hid : 2 ^ k * (2 ^ p - 1) = 2 ^ p * (2 ^ k - 1) + (2 ^ p - 2 ^ k) := by
      have h1 : 2 ^ k ≤ 2 ^ p := Nat.pow_le_pow_right (by omega) (Nat.le_of_lt hk)
      zify [Nat.one_le_two_pow, h1]
      ring
    have hr_lt : 2 ^ p - 2 ^ k < 2 ^ p := Nat.sub_lt (Nat.two_pow_pos p) (Nat.two_pow_pos k)
    have hq : 2 ^ k * (2 ^ p - 1) / 2 ^ p = 2 ^ k - 1 := by
      rw [hid, Nat.mul_add_div (Nat.two_pow_pos p), Nat.div_eq_of_lt hr_lt, add_zero]
    have hr : (2 ^ k * (2 ^ p - 1)) % 2 ^ p = 2 ^ p - 2 ^ k := by
      rw [hid, Nat.mul_add_mod, Nat.mod_eq_of_lt hr_lt]
    have hnot : ¬ ((2 ^ k * (2 ^ p - 1)) % 2 ^ p < 2 ^ (p - 1)) := by
      rw [hr]
      have h1 : 2 ^ k ≤ 2 ^ (p - 1) := Nat.pow_le_pow_right (by omega) (Nat.le_sub_one_of_lt hk)
      have hp2 : 2 ^ p = 2 * 2 ^ (p - 1) := by
        conv_lhs => rw [← Nat.sub_add_cancel hp, pow_succ']
      omega
    rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (hnot h)), hq,
      Nat.sub_add_cancel Nat.one_le_two_pow]
    push_cast
    ring
  · apply sawtoothCentered_doublingMap_iter_eq_ext_on_Ico hj hk
    have hmem := repeatingBinaryPoint_mem_Icc hp hj
    refine ⟨hmem.1, ?_⟩
    rw [repeatingBinaryPoint_def, dyadicGridPoint_def]
    have hden1 : (0 : ℝ) < (2 : ℝ) ^ p - 1 := two_pow_sub_one_pos hp
    have hden2 : (0 : ℝ) < (2 : ℝ) ^ p := by positivity
    rw [div_lt_div_iff₀ hden1 hden2]
    have hj_lt_r : (j : ℝ) < (2 : ℝ) ^ p - 1 := by
      have hjr : (j : ℝ) < ((2 ^ p - 1 : ℕ) : ℝ) := by exact_mod_cast hj_lt
      rwa [Nat.cast_sub Nat.one_le_two_pow, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one] at hjr
    push_cast
    nlinarith

/-- Smooth extension of `charFunProduct p ξ` from `[j / 2^p, (j + 1) / 2^p)` to `ℝ`. -/
@[expose] def charFunProductExt (p : ℕ) (ξ : ℝ) (j : ℕ) (x : ℝ) : ℂ :=
  (2 : ℂ)⁻¹ ^ p * ∏ k ∈ Finset.range p,
    (1 + Complex.exp (Complex.I * (ξ : ℂ) * (dyadicSawtoothExt p j k x : ℂ) / (Real.sqrt p : ℂ)))

theorem charFunProductExt_def (p : ℕ) (ξ : ℝ) (j : ℕ) (x : ℝ) :
    charFunProductExt p ξ j x = (2 : ℂ)⁻¹ ^ p * ∏ k ∈ Finset.range p,
      (1 + Complex.exp (Complex.I * (ξ : ℂ) *
        (dyadicSawtoothExt p j k x : ℂ) / (Real.sqrt p : ℂ))) := rfl

/-- Derivative of `charFunProductExt p ξ j` (`main.tex:781-785`). -/
def charFunProductExtDeriv (p : ℕ) (ξ : ℝ) (j : ℕ) (x : ℝ) : ℂ :=
  (2 : ℂ)⁻¹ ^ p * ∑ k ∈ Finset.range p,
    ((Complex.I * (ξ : ℂ) * ((-(2 : ℝ) ^ k : ℝ) : ℂ) / (Real.sqrt p : ℂ)) *
      Complex.exp (Complex.I * (ξ : ℂ) * (dyadicSawtoothExt p j k x : ℂ) / (Real.sqrt p : ℂ))) *
      ∏ m ∈ (Finset.range p).erase k,
        (1 + Complex.exp (Complex.I * (ξ : ℂ) *
          (dyadicSawtoothExt p j m x : ℂ) / (Real.sqrt p : ℂ)))

private lemma hasDerivAt_dyadicSawtoothExt (p j k : ℕ) (x : ℝ) :
    HasDerivAt (dyadicSawtoothExt p j k) (-(2 : ℝ) ^ k) x := by
  let c : ℝ := if (2 ^ k * j) % 2 ^ p < 2 ^ (p - 1) then ((2 ^ k * j / 2 ^ p : ℕ) : ℝ)
    else ((2 ^ k * j / 2 ^ p + 1 : ℕ) : ℝ)
  have heq : dyadicSawtoothExt p j k = fun y ↦ c - (2 : ℝ) ^ k * y := rfl
  rw [heq]
  simpa using (hasDerivAt_const x c).fun_sub ((hasDerivAt_id x).const_mul ((2 : ℝ) ^ k))

/-- Everywhere differentiability of `charFunProductExt p ξ j` with derivative
`charFunProductExtDeriv p ξ j`. -/
theorem hasDerivAt_charFunProductExt (p : ℕ) (ξ : ℝ) (j : ℕ) (x : ℝ) :
    HasDerivAt (charFunProductExt p ξ j) (charFunProductExtDeriv p ξ j x) x := by
  let g : ℕ → ℝ → ℂ := fun k y ↦
    1 + Complex.exp (Complex.I * (ξ : ℂ) * (dyadicSawtoothExt p j k y : ℂ) / (Real.sqrt p : ℂ))
  let g' : ℕ → ℂ := fun k ↦
    (Complex.I * (ξ : ℂ) * ((-(2 : ℝ) ^ k : ℝ) : ℂ) / (Real.sqrt p : ℂ)) *
      Complex.exp (Complex.I * (ξ : ℂ) * (dyadicSawtoothExt p j k x : ℂ) / (Real.sqrt p : ℂ))
  have hg : ∀ k ∈ Finset.range p, HasDerivAt (g k) (g' k) x := by
    intro k _
    have h1 : HasDerivAt (fun y : ℝ ↦ (dyadicSawtoothExt p j k y : ℂ))
        ((-(2 : ℝ) ^ k : ℝ) : ℂ) x :=
      (hasDerivAt_dyadicSawtoothExt p j k x).ofReal_comp
    have h2 : HasDerivAt
        (fun y : ℝ ↦ Complex.I * (ξ : ℂ) * (dyadicSawtoothExt p j k y : ℂ) / (Real.sqrt p : ℂ))
        (Complex.I * (ξ : ℂ) * ((-(2 : ℝ) ^ k : ℝ) : ℂ) / (Real.sqrt p : ℂ)) x := by
      simpa [mul_div_assoc] using (h1.const_mul (Complex.I * (ξ : ℂ))).div_const (Real.sqrt p : ℂ)
    simpa [g, g', mul_comm] using (h2.cexp).const_add (1 : ℂ)
  have hprod : HasDerivAt (fun y ↦ ∏ k ∈ Finset.range p, g k y)
      (∑ k ∈ Finset.range p, g' k * ∏ m ∈ (Finset.range p).erase k, g m x) x := by
    simpa [smul_eq_mul, mul_comm] using HasDerivAt.fun_finsetProd hg
  have hfun : charFunProductExt p ξ j = fun y ↦ (2 : ℂ)⁻¹ ^ p * ∏ k ∈ Finset.range p, g k y := rfl
  rw [hfun, charFunProductExtDeriv]
  exact hprod.const_mul ((2 : ℂ)⁻¹ ^ p)

/-- Uniform derivative bound `‖∂_x charFunProductExt‖ ≤ (|ξ| / √p) * ((2^p - 1) / 2)`
(`main.tex:788-794`). -/
theorem norm_charFunProductExtDeriv_le {p : ℕ} (hp : 1 ≤ p) (ξ : ℝ) (j : ℕ) (x : ℝ) :
    ‖charFunProductExtDeriv p ξ j x‖ ≤ |ξ| / Real.sqrt p * (((2 : ℝ) ^ p - 1) / 2) := by
  rw [charFunProductExtDeriv, norm_mul, norm_pow, norm_inv, Complex.norm_ofNat]
  have hexp_norm : ∀ k : ℕ,
      ‖Complex.exp (Complex.I * (ξ : ℂ) *
        (dyadicSawtoothExt p j k x : ℂ) / (Real.sqrt p : ℂ))‖ = 1 := by
    intro k
    have harg : Complex.I * (ξ : ℂ) * (dyadicSawtoothExt p j k x : ℂ) / (Real.sqrt p : ℂ) =
        ((ξ * dyadicSawtoothExt p j k x / Real.sqrt p : ℝ) : ℂ) * Complex.I := by
      push_cast
      ring
    rw [harg, Complex.norm_exp_ofReal_mul_I]
  have hfactor_norm : ∀ m : ℕ,
      ‖1 + Complex.exp (Complex.I * (ξ : ℂ) *
        (dyadicSawtoothExt p j m x : ℂ) / (Real.sqrt p : ℂ))‖ ≤ 2 := by
    intro m
    calc ‖1 + Complex.exp (Complex.I * (ξ : ℂ) *
            (dyadicSawtoothExt p j m x : ℂ) / (Real.sqrt p : ℂ))‖
        ≤ ‖(1 : ℂ)‖ + ‖Complex.exp (Complex.I * (ξ : ℂ) *
            (dyadicSawtoothExt p j m x : ℂ) / (Real.sqrt p : ℂ))‖ := norm_add_le _ _
      _ = 2 := by rw [norm_one, hexp_norm m]; norm_num
  have hprod_norm : ∀ k ∈ Finset.range p,
      ‖∏ m ∈ (Finset.range p).erase k,
        (1 + Complex.exp (Complex.I * (ξ : ℂ) *
          (dyadicSawtoothExt p j m x : ℂ) / (Real.sqrt p : ℂ)))‖ ≤ (2 : ℝ) ^ (p - 1) := by
    intro k hk
    rw [norm_prod]
    calc ∏ m ∈ (Finset.range p).erase k,
            ‖1 + Complex.exp (Complex.I * (ξ : ℂ) *
              (dyadicSawtoothExt p j m x : ℂ) / (Real.sqrt p : ℂ))‖
        ≤ ∏ _m ∈ (Finset.range p).erase k, (2 : ℝ) := by
          gcongr with m _
          exact hfactor_norm m
      _ = (2 : ℝ) ^ (p - 1) := by
          rw [Finset.prod_const, Finset.card_erase_of_mem hk, Finset.card_range]
  have hsum_norm :
      ‖∑ k ∈ Finset.range p,
        ((Complex.I * (ξ : ℂ) * ((-(2 : ℝ) ^ k : ℝ) : ℂ) / (Real.sqrt p : ℂ)) *
          Complex.exp (Complex.I * (ξ : ℂ) *
            (dyadicSawtoothExt p j k x : ℂ) / (Real.sqrt p : ℂ))) *
          ∏ m ∈ (Finset.range p).erase k,
            (1 + Complex.exp (Complex.I * (ξ : ℂ) *
              (dyadicSawtoothExt p j m x : ℂ) / (Real.sqrt p : ℂ)))‖ ≤
      ∑ k ∈ Finset.range p, (|ξ| / Real.sqrt p * (2 : ℝ) ^ k) * (2 : ℝ) ^ (p - 1) := by
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k hk ↦ ?_)
    rw [norm_mul, norm_mul, hexp_norm k, mul_one]
    have hcoeff :
        ‖Complex.I * (ξ : ℂ) * ((-(2 : ℝ) ^ k : ℝ) : ℂ) / (Real.sqrt p : ℂ)‖ =
          |ξ| / Real.sqrt p * (2 : ℝ) ^ k := by
      rw [norm_div, norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
        Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
        Real.norm_eq_abs, abs_neg, abs_of_nonneg (pow_nonneg (zero_le_two : (0 : ℝ) ≤ 2) k),
        abs_of_nonneg (Real.sqrt_nonneg p)]
      ring
    rw [hcoeff]
    exact mul_le_mul_of_nonneg_left (hprod_norm k hk) (by positivity)
  have hsum_simp :
      (∑ k ∈ Finset.range p, (|ξ| / Real.sqrt p * (2 : ℝ) ^ k) * (2 : ℝ) ^ (p - 1)) =
        (|ξ| / Real.sqrt p * ((2 : ℝ) ^ p - 1)) * (2 : ℝ) ^ (p - 1) := by
    rw [← Finset.sum_mul, ← Finset.mul_sum, sum_range_two_pow_real p]
  calc (2 : ℝ)⁻¹ ^ p *
        ‖∑ k ∈ Finset.range p,
          ((Complex.I * (ξ : ℂ) * ((-(2 : ℝ) ^ k : ℝ) : ℂ) / (Real.sqrt p : ℂ)) *
            Complex.exp (Complex.I * (ξ : ℂ) *
              (dyadicSawtoothExt p j k x : ℂ) / (Real.sqrt p : ℂ))) *
            ∏ m ∈ (Finset.range p).erase k,
              (1 + Complex.exp (Complex.I * (ξ : ℂ) *
                (dyadicSawtoothExt p j m x : ℂ) / (Real.sqrt p : ℂ)))‖
      ≤ (2 : ℝ)⁻¹ ^ p * ((|ξ| / Real.sqrt p * ((2 : ℝ) ^ p - 1)) * (2 : ℝ) ^ (p - 1)) := by
          rw [← hsum_simp]
          exact mul_le_mul_of_nonneg_left hsum_norm (by positivity)
    _ = |ξ| / Real.sqrt p * (((2 : ℝ) ^ p - 1) / 2) := by
          have hp2 : (2 : ℝ) ^ p = 2 * (2 : ℝ) ^ (p - 1) := by
            conv_lhs => rw [← Nat.sub_add_cancel hp, pow_succ']
          have hpow_ne : (2 : ℝ) ^ (p - 1) ≠ 0 := by positivity
          rw [inv_pow, hp2]
          field_simp [hpow_ne]

/-- On `[j / 2^p, (j + 1) / 2^p)`, `charFunProduct p ξ` agrees with `charFunProductExt p ξ j`. -/
theorem charFunProduct_eq_ext_on_Ico {p j : ℕ} (ξ : ℝ) (hj : j < 2 ^ p) {x : ℝ}
    (hx : x ∈ Set.Ico (dyadicGridPoint p j) (dyadicGridPoint p (j + 1))) :
    charFunProduct p ξ x = charFunProductExt p ξ j x := by
  rw [charFunProduct_def, charFunProductExt_def]
  congr 1
  refine Finset.prod_congr rfl fun k hk ↦ ?_
  rw [sawtoothCentered_doublingMap_iter_eq_ext_on_Ico hj (Finset.mem_range.mp hk) hx]

/-- At `repeatingBinaryPoint p j`, `charFunProduct p ξ` agrees with `charFunProductExt p ξ j`. -/
theorem charFunProduct_repeatingBinaryPoint_eq_ext {p j : ℕ} (hp : 1 ≤ p) (ξ : ℝ)
    (hj : j < 2 ^ p) :
    charFunProduct p ξ (repeatingBinaryPoint p j) =
      charFunProductExt p ξ j (repeatingBinaryPoint p j) := by
  rw [charFunProduct_def, charFunProductExt_def]
  congr 1
  refine Finset.prod_congr rfl fun k hk ↦ ?_
  rw [sawtoothCentered_doublingMap_iter_repeatingBinaryPoint_eq_ext hp hj (Finset.mem_range.mp hk)]

private lemma norm_charFunProductExt_sub_repeatingBinaryPoint_le {p j : ℕ} (hp : 1 ≤ p) (ξ : ℝ)
    (hj : j < 2 ^ p) {x : ℝ}
    (hx : x ∈ Set.Icc (dyadicGridPoint p j) (dyadicGridPoint p (j + 1))) :
    ‖charFunProductExt p ξ j x - charFunProduct p ξ (repeatingBinaryPoint p j)‖ ≤
      (|ξ| / Real.sqrt p * (((2 : ℝ) ^ p - 1) / 2)) * (2 : ℝ)⁻¹ ^ p := by
  rw [charFunProduct_repeatingBinaryPoint_eq_ext hp ξ hj]
  have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun y _ ↦ (hasDerivAt_charFunProductExt p ξ j y).hasDerivWithinAt)
    (fun y _ ↦ norm_charFunProductExtDeriv_le hp ξ j y)
    (convex_Icc (dyadicGridPoint p j) (dyadicGridPoint p (j + 1)))
    (repeatingBinaryPoint_mem_Icc hp hj) hx
  have hdist : ‖x - repeatingBinaryPoint p j‖ ≤ (2 : ℝ)⁻¹ ^ p := by
    have hpt := repeatingBinaryPoint_mem_Icc hp hj
    rw [Real.norm_eq_abs, abs_le]
    have hsub := dyadicGridPoint_succ_sub p j
    refine ⟨by linarith [hx.1, hpt.2], by linarith [hx.2, hpt.1]⟩
  have hnonneg : 0 ≤ |ξ| / Real.sqrt p * (((2 : ℝ) ^ p - 1) / 2) := by
    have hpos := two_pow_sub_one_pos hp
    positivity
  exact hmvt.trans (mul_le_mul_of_nonneg_left hdist hnonneg)

/-- Mean-value bound on `(j / 2^p, (j + 1) / 2^p)` (`main.tex:773-795`):
`‖u_p(ξ, x) - u_p(ξ, x_j)‖ ≤ (|ξ| / √p * ((2^p - 1) / 2)) * 2^{-p}`. -/
theorem norm_charFunProduct_sub_repeatingBinaryPoint_le {p j : ℕ} (hp : 1 ≤ p) (ξ : ℝ)
    (hj : j < 2 ^ p) {x : ℝ}
    (hx : x ∈ Set.Ioo (dyadicGridPoint p j) (dyadicGridPoint p (j + 1))) :
    ‖charFunProduct p ξ x - charFunProduct p ξ (repeatingBinaryPoint p j)‖ ≤
      (|ξ| / Real.sqrt p * (((2 : ℝ) ^ p - 1) / 2)) * (2 : ℝ)⁻¹ ^ p := by
  rw [charFunProduct_eq_ext_on_Ico ξ hj (Set.Ioo_subset_Ico_self hx)]
  exact norm_charFunProductExt_sub_repeatingBinaryPoint_le hp ξ hj (Set.Ioo_subset_Icc_self hx)

/-! ### Riemann-sum vs integral Lemma -/

private lemma charFunProduct_eqOn_ext_on_uIoo {p j : ℕ} (ξ : ℝ) (hj : j < 2 ^ p) :
    Set.EqOn (charFunProduct p ξ) (charFunProductExt p ξ j)
      (Set.uIoo (dyadicGridPoint p j) (dyadicGridPoint p (j + 1))) := by
  have hle : dyadicGridPoint p j ≤ dyadicGridPoint p (j + 1) := by
    linarith [dyadicGridPoint_succ_sub p j,
      pow_nonneg (inv_nonneg.mpr (zero_le_two : (0 : ℝ) ≤ 2)) p]
  rw [Set.uIoo_of_le hle]
  intro x hx
  exact charFunProduct_eq_ext_on_Ico ξ hj (Set.Ioo_subset_Ico_self hx)

private lemma intervalIntegrable_charFunProduct_subinterval {p j : ℕ} (ξ : ℝ) (hj : j < 2 ^ p) :
    IntervalIntegrable (charFunProduct p ξ) MeasureTheory.volume
      (dyadicGridPoint p j) (dyadicGridPoint p (j + 1)) := by
  have hcont : Continuous (charFunProductExt p ξ j) :=
    continuous_iff_continuousAt.mpr fun x ↦ (hasDerivAt_charFunProductExt p ξ j x).continuousAt
  exact (hcont.intervalIntegrable _ _).congr_uIoo (charFunProduct_eqOn_ext_on_uIoo ξ hj).symm

/-- `charFunProduct p ξ` is interval-integrable on `[0, 1]`. -/
theorem intervalIntegrable_charFunProduct (p : ℕ) (ξ : ℝ) :
    IntervalIntegrable (charFunProduct p ξ) MeasureTheory.volume 0 1 := by
  rw [← dyadicGridPoint_zero p, ← dyadicGridPoint_two_pow p]
  have h0n : ∀ m ≤ 2 ^ p,
      IntervalIntegrable (charFunProduct p ξ) MeasureTheory.volume
        (dyadicGridPoint p 0) (dyadicGridPoint p m) := by
    intro m hm
    induction m with
    | zero => exact IntervalIntegrable.refl
    | succ m ihm =>
      exact (ihm (Nat.le_of_succ_le hm)).trans
        (intervalIntegrable_charFunProduct_subinterval ξ (Nat.lt_of_succ_le hm))
  exact h0n (2 ^ p) le_rfl

/-- Riemann-sum vs integral Lemma (`main.tex:729-801`):
`‖∫_0^1 u_p(ξ, x) dx - 2^{-p} ∑_{j < 2^p} u_p(ξ, x_j)‖ ≤ (|ξ| / (2 √p)) (1 - 2^{-p})`. -/
theorem norm_integral_charFunProduct_sub_sum_le {p : ℕ} (hp : 1 ≤ p) (ξ : ℝ) :
    ‖(∫ x in (0 : ℝ)..1, charFunProduct p ξ x) -
        (2 : ℂ)⁻¹ ^ p * ∑ j ∈ Finset.range (2 ^ p), charFunProduct p ξ (repeatingBinaryPoint p j)‖ ≤
      |ξ| / (2 * Real.sqrt p) * (1 - (2 : ℝ)⁻¹ ^ p) := by
  have hint_decomp :
      (∫ x in (0 : ℝ)..1, charFunProduct p ξ x) =
        ∑ j ∈ Finset.range (2 ^ p),
          ∫ x in (dyadicGridPoint p j)..(dyadicGridPoint p (j + 1)), charFunProductExt p ξ j x := by
    have hadj := intervalIntegral.sum_integral_adjacent_intervals
      (a := dyadicGridPoint p) (n := 2 ^ p) (f := charFunProduct p ξ)
      (μ := MeasureTheory.volume)
      (fun j hj ↦ intervalIntegrable_charFunProduct_subinterval ξ hj)
    rw [← dyadicGridPoint_zero p, ← dyadicGridPoint_two_pow p, ← hadj]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hle : dyadicGridPoint p j ≤ dyadicGridPoint p (j + 1) := by
      linarith [dyadicGridPoint_succ_sub p j,
        pow_nonneg (inv_nonneg.mpr (zero_le_two : (0 : ℝ) ≤ 2)) p]
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [MeasureTheory.compl_mem_ae_iff.mpr
      (MeasureTheory.measure_singleton (dyadicGridPoint p (j + 1)))] with x hx_ne hx_uioc
    rw [Set.uIoc_of_le hle] at hx_uioc
    exact charFunProduct_eq_ext_on_Ico ξ (Finset.mem_range.mp hj)
      ⟨le_of_lt hx_uioc.1, lt_of_le_of_ne hx_uioc.2 hx_ne⟩
  have hriem_decomp :
      (2 : ℂ)⁻¹ ^ p * ∑ j ∈ Finset.range (2 ^ p), charFunProduct p ξ (repeatingBinaryPoint p j) =
        ∑ j ∈ Finset.range (2 ^ p),
          ∫ _x in (dyadicGridPoint p j)..(dyadicGridPoint p (j + 1)),
            charFunProduct p ξ (repeatingBinaryPoint p j) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [intervalIntegral.integral_const, dyadicGridPoint_succ_sub p j, Complex.real_smul,
      Complex.ofReal_pow, Complex.ofReal_inv, Complex.ofReal_ofNat]
  rw [hint_decomp, hriem_decomp, ← Finset.sum_sub_distrib]
  have hsub_int : ∀ j ∈ Finset.range (2 ^ p),
      (∫ x in (dyadicGridPoint p j)..(dyadicGridPoint p (j + 1)), charFunProductExt p ξ j x) -
        (∫ _x in (dyadicGridPoint p j)..(dyadicGridPoint p (j + 1)),
          charFunProduct p ξ (repeatingBinaryPoint p j)) =
      ∫ x in (dyadicGridPoint p j)..(dyadicGridPoint p (j + 1)),
        (charFunProductExt p ξ j x - charFunProduct p ξ (repeatingBinaryPoint p j)) := by
    intro j _
    have hcont : Continuous (charFunProductExt p ξ j) :=
      continuous_iff_continuousAt.mpr fun x ↦ (hasDerivAt_charFunProductExt p ξ j x).continuousAt
    exact (intervalIntegral.integral_sub (hcont.intervalIntegrable _ _)
      intervalIntegrable_const).symm
  have hsum_rewrite :
      (∑ j ∈ Finset.range (2 ^ p),
        ((∫ x in (dyadicGridPoint p j)..(dyadicGridPoint p (j + 1)), charFunProductExt p ξ j x) -
          ∫ _x in (dyadicGridPoint p j)..(dyadicGridPoint p (j + 1)),
            charFunProduct p ξ (repeatingBinaryPoint p j))) =
      ∑ j ∈ Finset.range (2 ^ p),
        ∫ x in (dyadicGridPoint p j)..(dyadicGridPoint p (j + 1)),
          (charFunProductExt p ξ j x - charFunProduct p ξ (repeatingBinaryPoint p j)) :=
    Finset.sum_congr rfl hsub_int
  rw [hsum_rewrite]
  let M : ℝ := |ξ| / Real.sqrt p * (((2 : ℝ) ^ p - 1) / 2)
  have hterm_le : ∀ j ∈ Finset.range (2 ^ p),
      ‖∫ x in (dyadicGridPoint p j)..(dyadicGridPoint p (j + 1)),
        (charFunProductExt p ξ j x - charFunProduct p ξ (repeatingBinaryPoint p j))‖ ≤
        (M * (2 : ℝ)⁻¹ ^ p) * (2 : ℝ)⁻¹ ^ p := by
    intro j hj
    have hj_lt : j < 2 ^ p := Finset.mem_range.mp hj
    have hle : dyadicGridPoint p j ≤ dyadicGridPoint p (j + 1) := by
      linarith [dyadicGridPoint_succ_sub p j,
        pow_nonneg (inv_nonneg.mpr (zero_le_two : (0 : ℝ) ≤ 2)) p]
    have hbound : ∀ x ∈ Set.uIoc (dyadicGridPoint p j) (dyadicGridPoint p (j + 1)),
        ‖charFunProductExt p ξ j x - charFunProduct p ξ (repeatingBinaryPoint p j)‖ ≤
          M * (2 : ℝ)⁻¹ ^ p := by
      intro x hx
      rw [Set.uIoc_of_le hle] at hx
      exact norm_charFunProductExt_sub_repeatingBinaryPoint_le hp ξ hj_lt
        (Set.Ioc_subset_Icc_self hx)
    calc ‖∫ x in (dyadicGridPoint p j)..(dyadicGridPoint p (j + 1)),
            (charFunProductExt p ξ j x - charFunProduct p ξ (repeatingBinaryPoint p j))‖
        ≤ (M * (2 : ℝ)⁻¹ ^ p) * |dyadicGridPoint p (j + 1) - dyadicGridPoint p j| :=
          intervalIntegral.norm_integral_le_of_norm_le_const hbound
      _ = (M * (2 : ℝ)⁻¹ ^ p) * (2 : ℝ)⁻¹ ^ p := by
          rw [dyadicGridPoint_succ_sub p j,
            abs_of_nonneg (pow_nonneg (inv_nonneg.mpr (zero_le_two : (0 : ℝ) ≤ 2)) p)]
  calc ‖∑ j ∈ Finset.range (2 ^ p),
          ∫ x in (dyadicGridPoint p j)..(dyadicGridPoint p (j + 1)),
            (charFunProductExt p ξ j x - charFunProduct p ξ (repeatingBinaryPoint p j))‖
      ≤ ∑ j ∈ Finset.range (2 ^ p),
          ‖∫ x in (dyadicGridPoint p j)..(dyadicGridPoint p (j + 1)),
            (charFunProductExt p ξ j x - charFunProduct p ξ (repeatingBinaryPoint p j))‖ :=
        norm_sum_le _ _
    _ ≤ ∑ _j ∈ Finset.range (2 ^ p), (M * (2 : ℝ)⁻¹ ^ p) * (2 : ℝ)⁻¹ ^ p :=
        Finset.sum_le_sum hterm_le
    _ = (2 : ℝ) ^ p * ((M * (2 : ℝ)⁻¹ ^ p) * (2 : ℝ)⁻¹ ^ p) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        push_cast
        rfl
    _ = |ξ| / (2 * Real.sqrt p) * (1 - (2 : ℝ)⁻¹ ^ p) := by
        simp only [M]
        have hpow_ne : (2 : ℝ) ^ p ≠ 0 := by positivity
        rw [inv_pow]
        field_simp [hpow_ne]

/-- Simplified `|ξ| / √p` bound (`main.tex:798`). -/
theorem norm_integral_charFunProduct_sub_sum_le_div_sqrt {p : ℕ} (hp : 1 ≤ p) (ξ : ℝ) :
    ‖(∫ x in (0 : ℝ)..1, charFunProduct p ξ x) -
        (2 : ℂ)⁻¹ ^ p * ∑ j ∈ Finset.range (2 ^ p), charFunProduct p ξ (repeatingBinaryPoint p j)‖ ≤
      |ξ| / Real.sqrt p := by
  refine (norm_integral_charFunProduct_sub_sum_le hp ξ).trans ?_
  have h1 : (1 - (2 : ℝ)⁻¹ ^ p) / 2 ≤ 1 := by
    have hnonneg : (0 : ℝ) ≤ (2 : ℝ)⁻¹ ^ p := by positivity
    linarith
  have hcoeff : 0 ≤ |ξ| / Real.sqrt p := by positivity
  calc |ξ| / (2 * Real.sqrt p) * (1 - (2 : ℝ)⁻¹ ^ p)
      = (|ξ| / Real.sqrt p) * ((1 - (2 : ℝ)⁻¹ ^ p) / 2) := by ring
    _ ≤ (|ξ| / Real.sqrt p) * 1 := mul_le_mul_of_nonneg_left h1 hcoeff
    _ = |ξ| / Real.sqrt p := mul_one _

end

end Papers.arxiv_2311_10064
