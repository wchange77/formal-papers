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

public import Papers.arxiv_2311_10064.Defs
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.Probability.Moments.Variance
public import Mathlib.Probability.ProbabilityMassFunction.Integrals

import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Moments, Variance, and Concentration of Dyadic Line Deviations

Formalization of the mean, second moment, variance, and Markov deviation bound for dyadic lines
in the Fast Hough Transform under the uniform image distribution (`arXiv:2311.10064v1`, Section 3
and Proposition 2), proved under standard Lean axioms.

## Main results

1. **Hypercube quadratic form expectation**: `uniformHypercube_expectation_quadForm` establishes
   that the uniform average of `y ↦ y ⬝ᵥ (A *ᵥ y)` over the centered hypercube `{-1/2, 1/2}^p`
   equals `(1 / 4) * Matrix.trace A`.
2. **Cyclic vanishing and basis squared norm**: `sum_cyclicShift_dyadicLinearFormVar_eq_zero`
   shows `∑_{i=0}^{p-1} ℓ_var(P^i v) = 0`, and `sum_sq_dyadicLinearFormVar_basis` evaluates
   `∑_{i=0}^{p-1} ℓ_var(e_i)^2 = (1 / 3) * (1 - (2^p - 1)⁻¹)`.
3. **Moments, variance, and Markov concentration**: `dyadicDeviation_expectation_eq_zero`,
   `dyadicDeviation_second_moment_eq`, `dyadicDeviation_variance_eq`, and
   `dyadicDeviation_markov_bound`.
-/

public section

namespace Papers.arxiv_2311_10064

open scoped Matrix

noncomputable section

/-! ### Centered hypercube quadratic forms -/

private def hypercubeCoord {p : ℕ} (s : Fin p → Bool) (i : Fin p) : ℝ :=
  if s i then (1 / 2 : ℝ) else -(1 / 2 : ℝ)

private def coordFlipEquiv {p : ℕ} (i : Fin p) : (Fin p → Bool) ≃ (Fin p → Bool) where
  toFun s := Function.update s i (!s i)
  invFun s := Function.update s i (!s i)
  left_inv s := by
    ext j
    rcases eq_or_ne j i with rfl | hji
    · simp
    · simp [hji]
  right_inv s := by
    ext j
    rcases eq_or_ne j i with rfl | hji
    · simp
    · simp [hji]

private lemma hypercubeCoord_flip_self {p : ℕ} (i : Fin p) (s : Fin p → Bool) :
    hypercubeCoord (coordFlipEquiv i s) i = -hypercubeCoord s i := by
  simp only [hypercubeCoord, coordFlipEquiv, Equiv.coe_fn_mk, Function.update_self]
  cases s i <;> norm_num

private lemma hypercubeCoord_flip_of_ne {p : ℕ} {i j : Fin p} (hji : j ≠ i) (s : Fin p → Bool) :
    hypercubeCoord (coordFlipEquiv i s) j = hypercubeCoord s j := by
  simp only [hypercubeCoord, coordFlipEquiv, Equiv.coe_fn_mk, Function.update_of_ne hji]

private lemma sum_hypercubeCoord_mul {p : ℕ} (i j : Fin p) :
    (∑ s : Fin p → Bool, hypercubeCoord s i * hypercubeCoord s j) =
      if i = j then (2 : ℝ) ^ p * (1 / 4 : ℝ) else 0 := by
  split_ifs with hij
  · subst hij
    have hterm : ∀ s : Fin p → Bool, hypercubeCoord s i * hypercubeCoord s i = (1 / 4 : ℝ) := by
      intro s
      simp only [hypercubeCoord]
      cases s i <;> norm_num
    simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
      Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
  · have hneg :
        (∑ s : Fin p → Bool, hypercubeCoord s i * hypercubeCoord s j) =
          -(∑ s : Fin p → Bool, hypercubeCoord s i * hypercubeCoord s j) := by
      calc
        (∑ s : Fin p → Bool, hypercubeCoord s i * hypercubeCoord s j)
          = ∑ s : Fin p → Bool,
              hypercubeCoord (coordFlipEquiv i s) i * hypercubeCoord (coordFlipEquiv i s) j := by
            symm
            exact Fintype.sum_equiv (coordFlipEquiv i) _ _ (fun _ ↦ rfl)
        _ = ∑ s : Fin p → Bool, -(hypercubeCoord s i * hypercubeCoord s j) := by
            refine Finset.sum_congr rfl fun s _ ↦ ?_
            rw [hypercubeCoord_flip_self, hypercubeCoord_flip_of_ne (Ne.symm hij)]
            ring
        _ = -(∑ s : Fin p → Bool, hypercubeCoord s i * hypercubeCoord s j) :=
            Finset.sum_neg_distrib (f := fun s : Fin p → Bool ↦
              hypercubeCoord s i * hypercubeCoord s j)
    linarith

/-- Uniform expectation of a quadratic form `y ↦ y ⬝ᵥ (A *ᵥ y)` over the centered hypercube
`{-1/2, 1/2}^p` equals `(1 / 4) * Matrix.trace A`. -/
theorem uniformHypercube_expectation_quadForm (p : ℕ) (A : Matrix (Fin p) (Fin p) ℝ) :
    ((2 : ℝ) ^ p)⁻¹ *
      ∑ s : Fin p → Bool,
        dotProduct (fun i ↦ if s i then (1 / 2 : ℝ) else -(1 / 2 : ℝ))
          (A *ᵥ fun i ↦ if s i then (1 / 2 : ℝ) else -(1 / 2 : ℝ)) =
      (1 / 4 : ℝ) * Matrix.trace A := by
  have hsum :
      (∑ s : Fin p → Bool,
        dotProduct (hypercubeCoord s) (A *ᵥ hypercubeCoord s)) =
      (2 : ℝ) ^ p * ((1 / 4 : ℝ) * Matrix.trace A) := by
    have hquad : ∀ s : Fin p → Bool,
        dotProduct (hypercubeCoord s) (A *ᵥ hypercubeCoord s) =
          ∑ i : Fin p, ∑ j : Fin p, A i j * (hypercubeCoord s i * hypercubeCoord s j) := by
      intro s
      calc
        dotProduct (hypercubeCoord s) (A *ᵥ hypercubeCoord s)
          = ∑ i : Fin p, hypercubeCoord s i * ∑ j : Fin p, A i j * hypercubeCoord s j := rfl
        _ = ∑ i : Fin p, ∑ j : Fin p, A i j * (hypercubeCoord s i * hypercubeCoord s j) := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ ↦ by ring
    have hexp :
        (∑ s : Fin p → Bool, dotProduct (hypercubeCoord s) (A *ᵥ hypercubeCoord s)) =
          ∑ i : Fin p, ∑ j : Fin p,
            A i j * ∑ s : Fin p → Bool, hypercubeCoord s i * hypercubeCoord s j := by
      simp_rw [hquad]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Finset.mul_sum]
    have hrow : ∀ i : Fin p,
        (∑ j : Fin p, A i j * ∑ s : Fin p → Bool, hypercubeCoord s i * hypercubeCoord s j) =
          A i i * ((2 : ℝ) ^ p * (1 / 4 : ℝ)) := by
      intro i
      simp_rw [sum_hypercubeCoord_mul, mul_ite, mul_zero]
      simp
    rw [hexp]
    simp_rw [hrow]
    change (∑ i : Fin p, A i i * ((2 : ℝ) ^ p * (1 / 4 : ℝ))) =
      (2 : ℝ) ^ p * ((1 / 4 : ℝ) * ∑ i : Fin p, A i i)
    simp_rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ by ring
  have hpow : (2 : ℝ) ^ p ≠ 0 := by positivity
  change ((2 : ℝ) ^ p)⁻¹ *
    ∑ s : Fin p → Bool, dotProduct (hypercubeCoord s) (A *ᵥ hypercubeCoord s) =
    (1 / 4 : ℝ) * Matrix.trace A
  rw [hsum, ← mul_assoc, inv_mul_cancel₀ hpow, one_mul]

/-! ### Cyclic shifts and squared basis norms of `dyadicLinearFormVar` -/

private lemma two_pow_sub_one_pos' {p : ℕ} (hp : 1 ≤ p) : (0 : ℝ) < (2 : ℝ) ^ p - 1 := by
  have h1 : (2 : ℝ) ^ 1 ≤ (2 : ℝ) ^ p := by
    gcongr
    norm_num
  linarith

private lemma sum_fin_two_pow (p : ℕ) :
    (∑ i : Fin p, (2 : ℝ) ^ i.val) = (2 : ℝ) ^ p - 1 := by
  rw [Fin.sum_univ_eq_sum_range]
  induction p with
  | zero => simp
  | succ p ih =>
    rw [Finset.sum_range_succ, ih, pow_succ']
    ring

private lemma cyclicShiftVec_iter_apply {p : ℕ} (v : Fin p → ℝ) (i : ℕ) (j : Fin p) :
    ((cyclicShiftVec p)^[i] v) j = v ((finPredIdx p)^[i] j) := by
  induction i generalizing j with
  | zero => simp
  | succ i ih =>
    rw [Function.iterate_succ_apply', cyclicShiftVec_apply, ih, ← Function.iterate_succ_apply]

private lemma finPredIdx_val_eq {p : ℕ} (j : Fin p) :
    (finPredIdx p j).val = if j.val = 0 then p - 1 else j.val - 1 := rfl

private lemma finPredIdx_iter_val {p : ℕ} (hp : 1 ≤ p) (j : Fin p) :
    ∀ i ≤ p, ((finPredIdx p)^[i] j).val = (j.val + (p - i)) % p := by
  have hp_pos : 0 < p := Nat.lt_of_lt_of_le zero_lt_one hp
  intro i hi
  induction i with
  | zero =>
    simp only [Function.iterate_zero, id_eq, Nat.sub_zero]
    have hmod : (j.val + p) % p = j.val % p := Nat.add_mod_right _ _
    rw [hmod, Nat.mod_eq_of_lt j.isLt]
  | succ i ih =>
    have hip : i ≤ p := Nat.le_of_succ_le hi
    have hstep := ih hip
    rw [Function.iterate_succ_apply']
    set a := (j.val + (p - (i + 1))) % p
    have halt : a < p := Nat.mod_lt _ hp_pos
    have hrel : (j.val + (p - i)) % p = (a + 1) % p := by
      have heq : j.val + (p - i) = (j.val + (p - (i + 1))) + 1 := by omega
      rw [heq, Nat.add_mod, Nat.add_mod a 1 p, Nat.mod_eq_of_lt halt]
    rcases eq_or_ne (((finPredIdx p)^[i] j).val) 0 with h0 | hne
    · have hpred : (finPredIdx p ((finPredIdx p)^[i] j)).val = p - 1 := by
        rw [finPredIdx_val_eq, ite_eq_left_iff.mpr (fun h ↦ False.elim (h h0))]
      rw [hpred]
      rw [h0, hrel] at hstep
      rcases eq_or_lt_of_le (Nat.le_sub_one_of_lt halt) with ha_eq | ha_lt
      · exact ha_eq.symm
      · have ha1 : a + 1 < p := by omega
        rw [Nat.mod_eq_of_lt ha1] at hstep
        omega
    · have hpred : (finPredIdx p ((finPredIdx p)^[i] j)).val =
          ((finPredIdx p)^[i] j).val - 1 := by
        rw [finPredIdx_val_eq, ite_eq_right_iff.mpr (fun h ↦ False.elim (hne h))]
      rw [hpred, hstep]
      have ha_ne : a ≠ p - 1 := by
        intro ha_eq
        apply hne
        rw [hstep, hrel, ha_eq, Nat.sub_add_cancel hp, Nat.mod_self]
      have ha1 : a + 1 < p := by omega
      rw [hrel, Nat.mod_eq_of_lt ha1]
      omega

private def shiftOrbitEquiv {p : ℕ} (hp : 1 ≤ p) (j : Fin p) : Fin p ≃ Fin p where
  toFun i := ⟨(j.val + (p - i.val)) % p,
    Nat.mod_lt _ (Nat.lt_of_lt_of_le zero_lt_one hp)⟩
  invFun i := ⟨(j.val + (p - i.val)) % p,
    Nat.mod_lt _ (Nat.lt_of_lt_of_le zero_lt_one hp)⟩
  left_inv i := by
    ext
    dsimp only
    have hi : i.val < p := i.isLt
    have hj : j.val < p := j.isLt
    rcases le_or_gt i.val j.val with hij | hij
    · have h1 : (j.val + (p - i.val)) % p = j.val - i.val := by
        have heq : j.val + (p - i.val) = (j.val - i.val) + p := by omega
        have hlt : j.val - i.val < p := by omega
        rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt hlt]
      rw [h1]
      have h2 : j.val + (p - (j.val - i.val)) = i.val + p := by omega
      rw [h2, Nat.add_mod_right, Nat.mod_eq_of_lt hi]
    · have hlt : j.val + (p - i.val) < p := by omega
      have h1 : (j.val + (p - i.val)) % p = j.val + p - i.val := by
        rw [Nat.mod_eq_of_lt hlt]
        omega
      rw [h1]
      have h2 : j.val + (p - (j.val + p - i.val)) = i.val := by omega
      rw [h2, Nat.mod_eq_of_lt hi]
  right_inv i := by
    ext
    dsimp only
    have hi : i.val < p := i.isLt
    have hj : j.val < p := j.isLt
    rcases le_or_gt i.val j.val with hij | hij
    · have h1 : (j.val + (p - i.val)) % p = j.val - i.val := by
        have heq : j.val + (p - i.val) = (j.val - i.val) + p := by omega
        have hlt : j.val - i.val < p := by omega
        rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt hlt]
      rw [h1]
      have h2 : j.val + (p - (j.val - i.val)) = i.val + p := by omega
      rw [h2, Nat.add_mod_right, Nat.mod_eq_of_lt hi]
    · have hlt : j.val + (p - i.val) < p := by omega
      have h1 : (j.val + (p - i.val)) % p = j.val + p - i.val := by
        rw [Nat.mod_eq_of_lt hlt]
        omega
      rw [h1]
      have h2 : j.val + (p - (j.val + p - i.val)) = i.val := by omega
      rw [h2, Nat.mod_eq_of_lt hi]

private lemma sum_range_finPredIdx_iter {p : ℕ} (hp : 1 ≤ p) (j : Fin p) (v : Fin p → ℝ) :
    (∑ i ∈ Finset.range p, v ((finPredIdx p)^[i] j)) = ∑ k : Fin p, v k := by
  rw [← Fin.sum_univ_eq_sum_range (fun k ↦ v ((finPredIdx p)^[k] j))]
  have hcongr :
      (∑ i : Fin p, v ((finPredIdx p)^[i.val] j)) = ∑ i : Fin p, v (shiftOrbitEquiv hp j i) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    congr 1
    ext
    exact finPredIdx_iter_val hp j i.val (Nat.le_of_lt i.isLt)
  rw [hcongr]
  exact Fintype.sum_equiv (shiftOrbitEquiv hp j) _ _ (fun _ ↦ rfl)

/-- Vanishing of the cyclic orbit sum `∑_{i=0}^{p-1} ℓ_var(P^i v) = 0` for any `v ∈ ℝ^p` when
`1 ≤ p`. -/
theorem sum_cyclicShift_dyadicLinearFormVar_eq_zero {p : ℕ} (hp : 1 ≤ p) (v : Fin p → ℝ) :
    ∑ i ∈ Finset.range p, dyadicLinearFormVar p ((cyclicShiftVec p)^[i] v) = 0 := by
  simp_rw [dyadicLinearFormVar_apply hp, Finset.sum_sub_distrib, ← Finset.mul_sum,
    cyclicShiftVec_iter_apply]
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum, sum_range_finPredIdx_iter hp]
  rw [← Finset.sum_mul, sum_fin_two_pow]
  have hden : (2 : ℝ) ^ p - 1 ≠ 0 := ne_of_gt (two_pow_sub_one_pos' hp)
  rw [← mul_assoc, inv_mul_cancel₀ hden, one_mul, sub_self]

private lemma dyadicLinearFormVar_oneVec {p : ℕ} (hp : 1 ≤ p) :
    dyadicLinearFormVar p (fun _ : Fin p ↦ (1 : ℝ)) = 0 := by
  rw [dyadicLinearFormVar_apply hp]
  simp_rw [mul_one]
  rw [sum_fin_two_pow]
  have hden : (2 : ℝ) ^ p - 1 ≠ 0 := ne_of_gt (two_pow_sub_one_pos' hp)
  rw [inv_mul_cancel₀ hden]
  ring

private lemma sum_range_four_pow (p : ℕ) :
    (3 : ℝ) * ∑ k ∈ Finset.range p, (4 : ℝ) ^ k = (4 : ℝ) ^ p - 1 := by
  induction p with
  | zero => simp
  | succ p ih =>
    rw [Finset.sum_range_succ, mul_add, ih, pow_succ']
    ring

/-- Sum of squared standard-basis values `∑_{i=0}^{p-1} ℓ_var(e_i)^2` equals
`(1 / 3) * (1 - (2^p - 1)⁻¹)` for `1 ≤ p`. -/
theorem sum_sq_dyadicLinearFormVar_basis {p : ℕ} (hp : 1 ≤ p) :
    ∑ i : Fin p, (dyadicLinearFormVar p (Pi.single i 1)) ^ 2 =
      (1 / 3 : ℝ) * (1 - ((2 : ℝ) ^ p - 1)⁻¹) := by
  set lastIdx : Fin p := ⟨p - 1, Nat.sub_lt hp zero_lt_one⟩
  set c : ℝ := ((2 : ℝ) ^ p - 1)⁻¹
  have heval : ∀ i : Fin p,
      dyadicLinearFormVar p (Pi.single i (1 : ℝ)) =
        (if lastIdx = i then (1 : ℝ) else 0) - c * (2 : ℝ) ^ i.val := by
    intro i
    rw [dyadicLinearFormVar_apply hp]
    have hsum :
        (∑ j : Fin p, (2 : ℝ) ^ j.val * (Pi.single (M := fun _ : Fin p ↦ ℝ) i 1) j) =
          (2 : ℝ) ^ i.val := by
      simp [Pi.single_apply]
    rw [hsum]
    simp [Pi.single_apply, c, lastIdx]
  have hsq : ∀ i : Fin p,
      (dyadicLinearFormVar p (Pi.single i (1 : ℝ))) ^ 2 =
        (if lastIdx = i then 1 - 2 * c * (2 : ℝ) ^ (p - 1) else 0) +
          c ^ 2 * (4 : ℝ) ^ i.val := by
    intro i
    rw [heval i]
    have hpow4 : ((2 : ℝ) ^ i.val) ^ 2 = (4 : ℝ) ^ i.val := by
      rw [← pow_mul, mul_comm, pow_mul]
      norm_num
    split_ifs with hlast
    · subst hlast
      dsimp [lastIdx]
      linear_combination c ^ 2 * hpow4
    · linear_combination c ^ 2 * hpow4
  simp_rw [hsq, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true,
    ← Finset.mul_sum, Fin.sum_univ_eq_sum_range (fun k ↦ (4 : ℝ) ^ k)]
  have h4sum : (∑ k ∈ Finset.range p, (4 : ℝ) ^ k) =
      (((2 : ℝ) ^ p - 1) * ((2 : ℝ) ^ p + 1)) / 3 := by
    have h3 := sum_range_four_pow p
    have h4eq : (4 : ℝ) ^ p - 1 = ((2 : ℝ) ^ p - 1) * ((2 : ℝ) ^ p + 1) := by
      have h42 : (4 : ℝ) ^ p = ((2 : ℝ) ^ p) ^ 2 := by
        rw [← pow_mul, mul_comm, pow_mul]
        norm_num
      rw [h42]
      ring
    linarith
  have hp2' : (2 : ℝ) ^ p = 2 * (2 : ℝ) ^ (p - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hp, pow_succ']
  have hp2 : 2 * c * (2 : ℝ) ^ (p - 1) = c * (2 : ℝ) ^ p := by
    linear_combination -c * hp2'
  have hden : (2 : ℝ) ^ p - 1 ≠ 0 := ne_of_gt (two_pow_sub_one_pos' hp)
  have hc_mul : c * ((2 : ℝ) ^ p - 1) = 1 := inv_mul_cancel₀ hden
  rw [h4sum, hp2]
  calc
    1 - c * (2 : ℝ) ^ p + c ^ 2 * (((2 : ℝ) ^ p - 1) * ((2 : ℝ) ^ p + 1) / 3)
      = 1 - c * (2 : ℝ) ^ p + (c * ((2 : ℝ) ^ p - 1)) * (c * ((2 : ℝ) ^ p + 1) / 3) := by ring
    _ = 1 - c * (2 : ℝ) ^ p + c * ((2 : ℝ) ^ p + 1) / 3 := by rw [hc_mul, one_mul]
    _ = 1 - (2 / 3 : ℝ) * (c * ((2 : ℝ) ^ p - 1)) - (1 / 3 : ℝ) * c := by ring
    _ = 1 - (2 / 3 : ℝ) * 1 - (1 / 3 : ℝ) * c := by rw [hc_mul]
    _ = (1 / 3 : ℝ) * (1 - c) := by ring

/-! ### Independent bit representation and moments on `uniformImageMeasure` -/

private def boolVec01 {p : ℕ} (b : Fin p → Bool) : Fin p → ℝ :=
  fun i ↦ ((b i).toNat : ℝ)

private lemma sum_fin_toNat_mul_two_pow (p : ℕ) (b : Fin p → Bool) :
    ∑ i : Fin p, (b i).toNat * 2 ^ i.val =
      ∑ k ∈ Finset.range p, (if hk : k < p then b ⟨k, hk⟩ else false).toNat * 2 ^ k := by
  have h1 := Fin.sum_univ_eq_sum_range
    (fun k ↦ (if hk : k < p then b ⟨k, hk⟩ else false).toNat * 2 ^ k) p
  refine (Finset.sum_congr rfl fun i _ ↦ ?_).trans h1
  simp [i.isLt]

private lemma sum_range_bool_toNat_mul_two_pow_lt (p : ℕ) (f : ℕ → Bool) :
    ∑ k ∈ Finset.range p, (f k).toNat * 2 ^ k < 2 ^ p := by
  induction p with
  | zero => simp
  | succ p ih =>
    rw [Finset.sum_range_succ, pow_succ']
    have hb : (f p).toNat ≤ 1 := Bool.toNat_le _
    have hmul : (f p).toNat * 2 ^ p ≤ 1 * 2 ^ p := Nat.mul_le_mul_right (2 ^ p) hb
    omega

private lemma testBit_sum_range_bool_toNat (p : ℕ) (f : ℕ → Bool) {j : ℕ} (hj : j < p) :
    (∑ k ∈ Finset.range p, (f k).toNat * 2 ^ k).testBit j = f j := by
  induction p generalizing f j with
  | zero => omega
  | succ p ih =>
    rw [Finset.sum_range_succ']
    have hshift : ∀ k, (f (k + 1)).toNat * 2 ^ (k + 1) = 2 * ((f (k + 1)).toNat * 2 ^ k) := by
      intro k
      rw [pow_succ']
      ring
    simp_rw [hshift, ← Finset.mul_sum, pow_zero, mul_one]
    set S := ∑ k ∈ Finset.range p, (f (k + 1)).toNat * 2 ^ k
    rcases eq_or_ne j 0 with rfl | hj0
    · simp only [Nat.testBit_zero]
      cases f 0 <;> simp
    · have hj1 : j = (j - 1) + 1 := (Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hj0)).symm
      have hjlt : j - 1 < p := by omega
      have hdiv : (2 * S + (f 0).toNat) / 2 = S := by
        have hb : (f 0).toNat ≤ 1 := Bool.toNat_le _
        omega
      rw [hj1]
      have htb : (2 * S + (f 0).toNat).testBit ((j - 1) + 1) = S.testBit (j - 1) := by
        simp [Nat.testBit, Nat.shiftRight_eq_div_pow, pow_succ', ← Nat.div_div_eq_div_mul, hdiv]
      rw [htb]
      exact ih (fun k ↦ f (k + 1)) hjlt

private lemma sum_testBit_fin_two_pow (p x : ℕ) (hx : x < 2 ^ p) :
    ∑ k ∈ Finset.range p, (x.testBit k).toNat * 2 ^ k = x := by
  induction p generalizing x with
  | zero =>
    have hx0 : x = 0 := by simpa using hx
    simp [hx0]
  | succ p ih =>
    rw [Finset.sum_range_succ']
    have hdiv : x / 2 < 2 ^ p := by
      rw [pow_succ'] at hx
      omega
    have hrec := ih (x / 2) hdiv
    have h0 : (x.testBit 0).toNat = x % 2 := by
      rw [Nat.testBit_zero]
      rcases Nat.mod_two_eq_zero_or_one x with hm | hm <;> simp [hm]
    have hshift : ∀ k, (x.testBit (k + 1)).toNat * 2 ^ (k + 1) =
        2 * (((x / 2).testBit k).toNat * 2 ^ k) := by
      intro k
      have hb : x.testBit (k + 1) = (x / 2).testBit k := by
        simp [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.div_div_eq_div_mul, pow_succ']
      rw [hb, pow_succ']
      ring
    simp_rw [hshift, ← Finset.mul_sum, hrec, h0, pow_zero, mul_one]
    omega

private def bitsEquiv (p : ℕ) : Fin (2 ^ p) ≃ (Fin p → Bool) where
  toFun x i := x.val.testBit i.val
  invFun b :=
    ⟨∑ i : Fin p, (b i).toNat * 2 ^ i.val, by
      rw [sum_fin_toNat_mul_two_pow]
      exact sum_range_bool_toNat_mul_two_pow_lt p _⟩
  left_inv x := by
    ext
    dsimp only
    rw [sum_fin_toNat_mul_two_pow]
    have hcongr :
        (∑ k ∈ Finset.range p,
          (if hk : k < p then x.val.testBit (⟨k, hk⟩ : Fin p).val else false).toNat * 2 ^ k) =
        ∑ k ∈ Finset.range p, (x.val.testBit k).toNat * 2 ^ k := by
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      simp [Finset.mem_range.mp hk]
    rw [hcongr]
    exact sum_testBit_fin_two_pow p x.val x.isLt
  right_inv b := by
    ext j
    dsimp only
    rw [sum_fin_toNat_mul_two_pow]
    have htb := testBit_sum_range_bool_toNat p
      (fun k ↦ if hk : k < p then b ⟨k, hk⟩ else false) j.isLt
    simpa [j.isLt] using htb

private lemma bitVecOfNat_eq_boolVec01 (p : ℕ) (x : Fin (2 ^ p)) :
    bitVecOfNat p x.val = boolVec01 (bitsEquiv p x) := by
  ext i
  rfl

private lemma uniformImageMeasure_eq (p : ℕ) :
    uniformImageMeasure p = (uniformImagePMF p).toMeasure := rfl

private lemma uniformImagePMF_apply (p : ℕ) (ω : Fin (2 ^ p) × Fin (2 ^ p)) :
    uniformImagePMF p ω = ((2 : ENNReal) ^ (2 * p))⁻¹ := rfl

private lemma integral_uniformImageMeasure (p : ℕ) (f : Fin (2 ^ p) × Fin (2 ^ p) → ℝ) :
    ∫ ω, f ω ∂(uniformImageMeasure p) =
      (((2 : ℝ) ^ p)⁻¹ * ((2 : ℝ) ^ p)⁻¹) *
        ∑ x : Fin (2 ^ p), ∑ t : Fin (2 ^ p), f (x, t) := by
  rw [uniformImageMeasure_eq, PMF.integral_eq_sum]
  simp_rw [uniformImagePMF_apply, smul_eq_mul, ENNReal.toReal_inv, ENNReal.toReal_pow,
    ENNReal.toReal_ofNat]
  rw [← Finset.mul_sum, Fintype.sum_prod_type]
  congr 1
  rw [two_mul, pow_add, mul_inv]

private lemma sum_bool_coord_toNat {p : ℕ} (i : Fin p) :
    ((2 : ℝ) ^ p)⁻¹ * ∑ s : Fin p → Bool, ((s i).toNat : ℝ) = 1 / 2 := by
  have hpair :
      (∑ s : Fin p → Bool, ((s i).toNat : ℝ)) +
        (∑ s : Fin p → Bool, ((s i).toNat : ℝ)) = (2 : ℝ) ^ p := by
    have hcard : (∑ _s : Fin p → Bool, (1 : ℝ)) = (2 : ℝ) ^ p := by
      simp [Fintype.card_bool, Fintype.card_fin]
    rw [← hcard]
    have hflip :
        (∑ s : Fin p → Bool, ((s i).toNat : ℝ)) =
          ∑ s : Fin p → Bool, ((coordFlipEquiv i s i).toNat : ℝ) := by
      symm
      exact Fintype.sum_equiv (coordFlipEquiv i) _ _ (fun _ ↦ rfl)
    conv_lhs => arg 2; rw [hflip]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    simp only [coordFlipEquiv, Equiv.coe_fn_mk, Function.update_self]
    cases s i <;> norm_num
  have hpow : (2 : ℝ) ^ p ≠ 0 := by positivity
  have hsum : ∑ s : Fin p → Bool, ((s i).toNat : ℝ) = (2 : ℝ) ^ p / 2 := by linarith
  rw [hsum]
  field_simp [hpow]

private lemma sum_bool_coord_mul_toNat {p : ℕ} (i j : Fin p) :
    ((2 : ℝ) ^ p)⁻¹ * ∑ s : Fin p → Bool, ((s i).toNat : ℝ) * ((s j).toNat : ℝ) =
      if i = j then 1 / 2 else 1 / 4 := by
  split_ifs with hij
  · subst hij
    have hsq : ∀ s : Fin p → Bool,
        ((s i).toNat : ℝ) * ((s i).toNat : ℝ) = ((s i).toNat : ℝ) := by
      intro s
      cases s i <;> norm_num
    simp_rw [hsq]
    exact sum_bool_coord_toNat i
  · have hpair :
        (∑ s : Fin p → Bool, ((s i).toNat : ℝ) * ((s j).toNat : ℝ)) +
          (∑ s : Fin p → Bool, ((s i).toNat : ℝ) * ((s j).toNat : ℝ)) =
        ∑ s : Fin p → Bool, ((s j).toNat : ℝ) := by
      have hflip :
          (∑ s : Fin p → Bool, ((s i).toNat : ℝ) * ((s j).toNat : ℝ)) =
            ∑ s : Fin p → Bool,
              ((coordFlipEquiv i s i).toNat : ℝ) * ((coordFlipEquiv i s j).toNat : ℝ) := by
        symm
        exact Fintype.sum_equiv (coordFlipEquiv i) _ _ (fun _ ↦ rfl)
      conv_lhs => arg 2; rw [hflip]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      simp only [coordFlipEquiv, Equiv.coe_fn_mk, Function.update_self,
        Function.update_of_ne (Ne.symm hij)]
      cases s i <;> cases s j <;> norm_num
    have hsumj := sum_bool_coord_toNat j
    have hpow : (2 : ℝ) ^ p ≠ 0 := by positivity
    have hsumj' : ∑ s : Fin p → Bool, ((s j).toNat : ℝ) = (2 : ℝ) ^ p / 2 := by
      rw [inv_mul_eq_iff_eq_mul₀ hpow] at hsumj
      linarith
    have hsumij : ∑ s : Fin p → Bool, ((s i).toNat : ℝ) * ((s j).toNat : ℝ) =
        (2 : ℝ) ^ p / 4 := by linarith
    rw [hsumij]
    field_simp [hpow]

private lemma sum_bool_linear_sq {p : ℕ} (c : Fin p → ℝ) :
    ((2 : ℝ) ^ p)⁻¹ *
      ∑ bt : Fin p → Bool, (∑ i : Fin p, ((bt i).toNat : ℝ) * c i) ^ 2 =
      (1 / 4 : ℝ) * (∑ i : Fin p, c i ^ 2 + (∑ i : Fin p, c i) ^ 2) := by
  have hexp :
      (∑ bt : Fin p → Bool, (∑ i : Fin p, ((bt i).toNat : ℝ) * c i) ^ 2) =
        ∑ i : Fin p, ∑ j : Fin p,
          (∑ bt : Fin p → Bool, ((bt i).toNat : ℝ) * ((bt j).toNat : ℝ)) * (c i * c j) := by
    simp_rw [sq, Fintype.sum_mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun bt _ ↦ by ring
  rw [hexp, Finset.mul_sum]
  simp_rw [Finset.mul_sum, ← mul_assoc, sum_bool_coord_mul_toNat]
  have hsplit : ∀ i : Fin p,
      (∑ j : Fin p, (if i = j then (1 / 2 : ℝ) else 1 / 4) * (c i * c j)) =
        (1 / 2 : ℝ) * (c i * c i) +
          ∑ j ∈ Finset.univ.erase i, (1 / 4 : ℝ) * (c i * c j) := by
    intro i
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
      ite_eq_left_iff.mpr (fun h ↦ False.elim (h rfl))]
    congr 1
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (Finset.ne_of_mem_erase hj h.symm))]
  have houter :
      (∑ i : Fin p, ∑ j : Fin p, (if i = j then (1 / 2 : ℝ) else 1 / 4) * (c i * c j)) =
        (∑ i : Fin p, (1 / 2 : ℝ) * (c i * c i)) +
          ∑ i : Fin p, ∑ j ∈ Finset.univ.erase i, (1 / 4 : ℝ) * (c i * c j) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ hsplit i
  simp_rw [mul_assoc]
  rw [houter]
  have hdiag : (∑ i : Fin p, (1 / 2 : ℝ) * (c i * c i)) =
      (1 / 4 : ℝ) * ∑ i : Fin p, c i ^ 2 + (1 / 4 : ℝ) * ∑ i : Fin p, c i * c i := by
    rw [← Finset.mul_sum]
    simp_rw [sq]
    ring
  have hoff : (∑ i : Fin p, ∑ j ∈ Finset.univ.erase i, (1 / 4 : ℝ) * (c i * c j)) =
      (1 / 4 : ℝ) * ∑ i : Fin p, ∑ j ∈ Finset.univ.erase i, c i * c j := by
    simp_rw [← Finset.mul_sum]
  have hfull :
      (∑ i : Fin p, c i * c i) +
        (∑ i : Fin p, ∑ j ∈ Finset.univ.erase i, c i * c j) =
      (∑ i : Fin p, c i) ^ 2 := by
    rw [← Finset.sum_add_distrib, sq, Fintype.sum_mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [add_comm, Finset.sum_erase_add _ _ (Finset.mem_univ i)]
  linarith

private lemma dyadicDeviationRV_eq_bool_sum {p : ℕ} (hp : 1 ≤ p) (x t : Fin (2 ^ p)) :
    dyadicDeviationRV p (x, t) =
      ∑ i : Fin p, ((bitsEquiv p t i).toNat : ℝ) *
        dyadicLinearFormVar p ((cyclicShiftVec p)^[i.val] (boolVec01 (bitsEquiv p x))) := by
  rw [dyadicDeviationRV_def, dyadicDeviation_eq_sum_basicDyadicError t.isLt,
    ← Fin.sum_univ_eq_sum_range (fun k ↦
      ((t.val.testBit k).toNat : ℝ) * basicDyadicError p k x.val)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [basicDyadicError_eq_dyadicLinearFormVar hp x.isLt, bitVecOfNat_eq_boolVec01]
  rfl

/-- **Proposition 2 (Mean)**: Under the uniform distribution on the `2^p × 2^p` pixel-slope grid
for `1 ≤ p`, the expected dyadic line deviation `𝔼[E(x, t)]` is zero. -/
theorem dyadicDeviation_expectation_eq_zero {p : ℕ} (hp : 1 ≤ p) :
    ∫ ω, dyadicDeviationRV p ω ∂(uniformImageMeasure p) = 0 := by
  rw [integral_uniformImageMeasure]
  simp_rw [dyadicDeviationRV_eq_bool_sum hp]
  have hsum_t : ∀ bx : Fin p → Bool,
      ((2 : ℝ) ^ p)⁻¹ *
        ∑ bt : Fin p → Bool,
          ∑ i : Fin p, ((bt i).toNat : ℝ) *
            dyadicLinearFormVar p ((cyclicShiftVec p)^[i.val] (boolVec01 bx)) = 0 := by
    intro bx
    rw [Finset.sum_comm, Finset.mul_sum]
    simp_rw [← Finset.sum_mul, ← mul_assoc, sum_bool_coord_toNat, ← Finset.mul_sum,
      Fin.sum_univ_eq_sum_range (fun k ↦
        dyadicLinearFormVar p ((cyclicShiftVec p)^[k] (boolVec01 bx))),
      sum_cyclicShift_dyadicLinearFormVar_eq_zero hp, mul_zero]
  have hreidx :
      (∑ x : Fin (2 ^ p), ∑ t : Fin (2 ^ p),
        ∑ i : Fin p, ((bitsEquiv p t i).toNat : ℝ) *
          dyadicLinearFormVar p ((cyclicShiftVec p)^[i.val] (boolVec01 (bitsEquiv p x)))) =
      ∑ bx : Fin p → Bool, ∑ bt : Fin p → Bool,
        ∑ i : Fin p, ((bt i).toNat : ℝ) *
          dyadicLinearFormVar p ((cyclicShiftVec p)^[i.val] (boolVec01 bx)) := by
    rw [Fintype.sum_equiv (bitsEquiv p) _
      (fun bx ↦ ∑ t : Fin (2 ^ p), ∑ i : Fin p, ((bitsEquiv p t i).toNat : ℝ) *
        dyadicLinearFormVar p ((cyclicShiftVec p)^[i.val] (boolVec01 bx))) (fun _ ↦ rfl)]
    refine Finset.sum_congr rfl fun bx _ ↦ ?_
    exact Fintype.sum_equiv (bitsEquiv p) _ _ (fun _ ↦ rfl)
  rw [hreidx]
  calc
    (((2 : ℝ) ^ p)⁻¹ * ((2 : ℝ) ^ p)⁻¹) *
        ∑ bx : Fin p → Bool, ∑ bt : Fin p → Bool,
          ∑ i : Fin p, ((bt i).toNat : ℝ) *
            dyadicLinearFormVar p ((cyclicShiftVec p)^[i.val] (boolVec01 bx))
      = ((2 : ℝ) ^ p)⁻¹ *
          ∑ bx : Fin p → Bool, ((2 : ℝ) ^ p)⁻¹ *
            ∑ bt : Fin p → Bool,
              ∑ i : Fin p, ((bt i).toNat : ℝ) *
                dyadicLinearFormVar p ((cyclicShiftVec p)^[i.val] (boolVec01 bx)) := by
          rw [mul_assoc, Finset.mul_sum]
    _ = ((2 : ℝ) ^ p)⁻¹ * ∑ _bx : Fin p → Bool, (0 : ℝ) := by
          simp_rw [hsum_t]
    _ = 0 := by simp

private lemma finPredIdx_iter_mod {p : ℕ} (hp : 1 ≤ p) (k : ℕ) (x : Fin p) :
    (finPredIdx p)^[k] x = (finPredIdx p)^[k % p] x := by
  have hk_eq : k = p * (k / p) + k % p := (Nat.div_add_mod k p).symm
  have hperiod : ∀ m : ℕ, ∀ y : Fin p, (finPredIdx p)^[p * m] y = y := by
    intro m y
    induction m with
    | zero => simp
    | succ m ihm =>
      rw [Nat.mul_succ, add_comm, Function.iterate_add_apply, ihm]
      ext
      rw [finPredIdx_iter_val hp y p le_rfl]
      simp [Nat.mod_eq_of_lt y.isLt]
  conv_lhs => rw [hk_eq, Function.iterate_add_apply, hperiod]

private def boolCyclicShiftEquiv {p : ℕ} (hp : 1 ≤ p) (i : ℕ) :
    (Fin p → Bool) ≃ (Fin p → Bool) where
  toFun b j := b ((finPredIdx p)^[i] j)
  invFun b j := b ⟨(j.val + i % p) % p,
    Nat.mod_lt _ (Nat.lt_of_lt_of_le zero_lt_one hp)⟩
  left_inv b := by
    ext j
    dsimp only
    congr 1
    have hp_pos : 0 < p := Nat.lt_of_lt_of_le zero_lt_one hp
    rw [finPredIdx_iter_mod hp]
    ext
    have hmodlt : i % p < p := Nat.mod_lt _ hp_pos
    rw [finPredIdx_iter_val hp _ (i % p) (Nat.le_of_lt hmodlt)]
    have heq : ((j.val + i % p) % p + (p - i % p)) % p =
        ((j.val + i % p) + (p - i % p)) % p := by
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    have hsum : (j.val + i % p) + (p - i % p) = j.val + p := by omega
    rw [heq, hsum, Nat.add_mod_right, Nat.mod_eq_of_lt j.isLt]
  right_inv b := by
    ext j
    dsimp only
    congr 1
    have hp_pos : 0 < p := Nat.lt_of_lt_of_le zero_lt_one hp
    rw [finPredIdx_iter_mod hp]
    ext
    dsimp only
    have hmodlt : i % p < p := Nat.mod_lt _ hp_pos
    rw [finPredIdx_iter_val hp j (i % p) (Nat.le_of_lt hmodlt)]
    have heq : ((j.val + (p - i % p)) % p + i % p) % p =
        ((j.val + (p - i % p)) + i % p) % p := by
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    have hsum : (j.val + (p - i % p)) + i % p = j.val + p := by omega
    rw [heq, hsum, Nat.add_mod_right, Nat.mod_eq_of_lt j.isLt]

private lemma dyadicLinearFormVar_boolVec01_eq_hypercube {p : ℕ} (hp : 1 ≤ p) (bx : Fin p → Bool) :
    dyadicLinearFormVar p (boolVec01 bx) = dyadicLinearFormVar p (hypercubeCoord bx) := by
  have hdiff : boolVec01 bx = hypercubeCoord bx + (1 / 2 : ℝ) • (fun _ : Fin p ↦ (1 : ℝ)) := by
    ext j
    simp only [boolVec01, hypercubeCoord, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_one]
    cases bx j <;> norm_num
  rw [hdiff, map_add, map_smul, dyadicLinearFormVar_oneVec hp, smul_zero, add_zero]

private lemma dyadicLinearFormVar_sq_eq_quadForm {p : ℕ} (v : Fin p → ℝ) :
    (dyadicLinearFormVar p v) ^ 2 =
      dotProduct v
        (Matrix.vecMulVec (fun k : Fin p ↦ dyadicLinearFormVar p (Pi.single k 1))
          (fun k : Fin p ↦ dyadicLinearFormVar p (Pi.single k 1)) *ᵥ v) := by
  set L : Fin p → ℝ := fun k ↦ dyadicLinearFormVar p (Pi.single k 1)
  have hlin : dyadicLinearFormVar p v = dotProduct v L := by
    have hv : v = ∑ k : Fin p, v k • Pi.single k (1 : ℝ) := by
      ext j
      simp [Finset.sum_apply, Pi.single_apply]
    conv_lhs => rw [hv, map_sum]
    simp_rw [map_smul, smul_eq_mul, dotProduct, L]
  rw [hlin]
  simp only [dotProduct, Matrix.mulVec, Matrix.vecMulVec_apply, sq, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

/-- **Proposition 2 (Second moment)**: Under the uniform distribution on the `2^p × 2^p`
pixel-slope grid for `1 ≤ p`, the second moment `𝔼[E(x, t)^2]` equals
`(p / 48) * (1 - (2^p - 1)⁻¹)`. -/
theorem dyadicDeviation_second_moment_eq {p : ℕ} (hp : 1 ≤ p) :
    ∫ ω, (dyadicDeviationRV p ω) ^ 2 ∂(uniformImageMeasure p) =
      (p : ℝ) / 48 * (1 - ((2 : ℝ) ^ p - 1)⁻¹) := by
  rw [integral_uniformImageMeasure]
  simp_rw [dyadicDeviationRV_eq_bool_sum hp]
  have hreidx :
      (∑ x : Fin (2 ^ p), ∑ t : Fin (2 ^ p),
        (∑ i : Fin p, ((bitsEquiv p t i).toNat : ℝ) *
          dyadicLinearFormVar p ((cyclicShiftVec p)^[i.val] (boolVec01 (bitsEquiv p x)))) ^ 2) =
      ∑ bx : Fin p → Bool, ∑ bt : Fin p → Bool,
        (∑ i : Fin p, ((bt i).toNat : ℝ) *
          dyadicLinearFormVar p ((cyclicShiftVec p)^[i.val] (boolVec01 bx))) ^ 2 := by
    rw [Fintype.sum_equiv (bitsEquiv p) _
      (fun bx ↦ ∑ t : Fin (2 ^ p), (∑ i : Fin p, ((bitsEquiv p t i).toNat : ℝ) *
        dyadicLinearFormVar p ((cyclicShiftVec p)^[i.val] (boolVec01 bx))) ^ 2) (fun _ ↦ rfl)]
    refine Finset.sum_congr rfl fun bx _ ↦ ?_
    exact Fintype.sum_equiv (bitsEquiv p) _ _ (fun _ ↦ rfl)
  rw [hreidx]
  have havg_t : ∀ bx : Fin p → Bool,
      ((2 : ℝ) ^ p)⁻¹ *
        ∑ bt : Fin p → Bool,
          (∑ i : Fin p, ((bt i).toNat : ℝ) *
            dyadicLinearFormVar p ((cyclicShiftVec p)^[i.val] (boolVec01 bx))) ^ 2 =
      (1 / 4 : ℝ) *
        ∑ i : Fin p, (dyadicLinearFormVar p ((cyclicShiftVec p)^[i.val] (boolVec01 bx))) ^ 2 := by
    intro bx
    rw [sum_bool_linear_sq]
    have hvan :
        (∑ i : Fin p, dyadicLinearFormVar p ((cyclicShiftVec p)^[i.val] (boolVec01 bx))) = 0 := by
      rw [Fin.sum_univ_eq_sum_range (fun k ↦
        dyadicLinearFormVar p ((cyclicShiftVec p)^[k] (boolVec01 bx)))]
      exact sum_cyclicShift_dyadicLinearFormVar_eq_zero hp _
    rw [hvan]
    ring
  have hstep1 :
      (((2 : ℝ) ^ p)⁻¹ * ((2 : ℝ) ^ p)⁻¹) *
        ∑ bx : Fin p → Bool, ∑ bt : Fin p → Bool,
          (∑ i : Fin p, ((bt i).toNat : ℝ) *
            dyadicLinearFormVar p ((cyclicShiftVec p)^[i.val] (boolVec01 bx))) ^ 2 =
      (1 / 4 : ℝ) * ∑ i : Fin p, ((2 : ℝ) ^ p)⁻¹ *
        ∑ bx : Fin p → Bool,
          (dyadicLinearFormVar p ((cyclicShiftVec p)^[i.val] (boolVec01 bx))) ^ 2 := by
    rw [mul_assoc, Finset.mul_sum]
    simp_rw [havg_t, ← Finset.mul_sum]
    rw [Finset.sum_comm, ← mul_assoc, mul_comm ((2 : ℝ) ^ p)⁻¹, mul_assoc, Finset.mul_sum]
  have hshift_inv : ∀ i : Fin p,
      ((2 : ℝ) ^ p)⁻¹ *
        ∑ bx : Fin p → Bool,
          (dyadicLinearFormVar p ((cyclicShiftVec p)^[i.val] (boolVec01 bx))) ^ 2 =
      ((2 : ℝ) ^ p)⁻¹ *
        ∑ bx : Fin p → Bool, (dyadicLinearFormVar p (boolVec01 bx)) ^ 2 := by
    intro i
    congr 1
    refine Fintype.sum_equiv (boolCyclicShiftEquiv hp i.val) _ _ fun bx ↦ ?_
    congr 2
    ext j
    rw [cyclicShiftVec_iter_apply]
    rfl
  rw [hstep1]
  simp_rw [hshift_inv, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hquad :
      ((2 : ℝ) ^ p)⁻¹ * ∑ bx : Fin p → Bool, (dyadicLinearFormVar p (boolVec01 bx)) ^ 2 =
        (1 / 12 : ℝ) * (1 - ((2 : ℝ) ^ p - 1)⁻¹) := by
    simp_rw [dyadicLinearFormVar_boolVec01_eq_hypercube hp, dyadicLinearFormVar_sq_eq_quadForm]
    change ((2 : ℝ) ^ p)⁻¹ *
      ∑ s : Fin p → Bool,
        dotProduct (fun i ↦ if s i then (1 / 2 : ℝ) else -(1 / 2 : ℝ))
          (Matrix.vecMulVec (fun k : Fin p ↦ dyadicLinearFormVar p (Pi.single k 1))
            (fun k : Fin p ↦ dyadicLinearFormVar p (Pi.single k 1)) *ᵥ
            fun i ↦ if s i then (1 / 2 : ℝ) else -(1 / 2 : ℝ)) =
      (1 / 12 : ℝ) * (1 - ((2 : ℝ) ^ p - 1)⁻¹)
    rw [uniformHypercube_expectation_quadForm, Matrix.trace_vecMulVec, dotProduct]
    simp_rw [← sq]
    rw [sum_sq_dyadicLinearFormVar_basis hp]
    ring
  rw [hquad]
  ring

/-- **Proposition 2 (Variance)**: Under the uniform distribution on the `2^p × 2^p` pixel-slope
grid for `1 ≤ p`, the variance `Var(E(x, t))` equals `(p / 48) * (1 - (2^p - 1)⁻¹)`. -/
theorem dyadicDeviation_variance_eq {p : ℕ} (hp : 1 ≤ p) :
    ProbabilityTheory.variance (dyadicDeviationRV p) (uniformImageMeasure p) =
      (p : ℝ) / 48 * (1 - ((2 : ℝ) ^ p - 1)⁻¹) := by
  have hmeas : AEMeasurable (dyadicDeviationRV p) (uniformImageMeasure p) :=
    (measurable_of_countable (dyadicDeviationRV p)).aemeasurable
  rw [ProbabilityTheory.variance_of_integral_eq_zero hmeas (dyadicDeviation_expectation_eq_zero hp),
    dyadicDeviation_second_moment_eq hp]

/-- **Markov concentration bound**: Under the uniform distribution on the `2^p × 2^p` pixel-slope
grid for `1 ≤ p`, Chebyshev/Markov's inequality bounds the probability of a unit-or-larger
deviation by `ℙ[E(x, t)^2 ≥ 1] ≤ (p / 48) * (1 - (2^p - 1)⁻¹) < p / 48`. -/
theorem dyadicDeviation_markov_bound {p : ℕ} (hp : 1 ≤ p) :
    (uniformImageMeasure p).real {ω | 1 ≤ (dyadicDeviationRV p ω) ^ 2} ≤
      (p : ℝ) / 48 * (1 - ((2 : ℝ) ^ p - 1)⁻¹) ∧
    (p : ℝ) / 48 * (1 - ((2 : ℝ) ^ p - 1)⁻¹) < (p : ℝ) / 48 := by
  have hprob : MeasureTheory.IsProbabilityMeasure (uniformImageMeasure p) := by
    rw [uniformImageMeasure_eq]
    infer_instance
  have hmem : MeasureTheory.MemLp (dyadicDeviationRV p) 2 (uniformImageMeasure p) := by
    obtain ⟨C, hC⟩ := Finite.exists_le (fun ω ↦ ‖dyadicDeviationRV p ω‖)
    exact MeasureTheory.MemLp.of_bound
      (measurable_of_countable (dyadicDeviationRV p)).aestronglyMeasurable C
      (Filter.Eventually.of_forall hC)
  have hset :
      {ω | 1 ≤ (dyadicDeviationRV p ω) ^ 2} =
        {ω | (1 : ℝ) ≤ |dyadicDeviationRV p ω -
          ∫ x, dyadicDeviationRV p x ∂(uniformImageMeasure p)|} := by
    ext ω
    simp only [Set.mem_ofPred_eq, dyadicDeviation_expectation_eq_zero hp, sub_zero]
    constructor
    · intro h1
      by_contra hlt
      push Not at hlt
      have hsq : |dyadicDeviationRV p ω| ^ 2 < (1 : ℝ) ^ 2 := by
        nlinarith [abs_nonneg (dyadicDeviationRV p ω)]
      rw [sq_abs, one_pow] at hsq
      linarith
    · intro h1
      have hsq : (1 : ℝ) ^ 2 ≤ |dyadicDeviationRV p ω| ^ 2 := by nlinarith
      rwa [sq_abs, one_pow] at hsq
  have hcheb := ProbabilityTheory.meas_ge_le_variance_div_sq hmem zero_lt_one
  rw [one_pow, div_one] at hcheb
  have hvar_nonneg :
      0 ≤ ProbabilityTheory.variance (dyadicDeviationRV p) (uniformImageMeasure p) :=
    ProbabilityTheory.variance_nonneg _ _
  have hreal_le :
      (uniformImageMeasure p).real {ω | 1 ≤ (dyadicDeviationRV p ω) ^ 2} ≤
        ProbabilityTheory.variance (dyadicDeviationRV p) (uniformImageMeasure p) := by
    rw [MeasureTheory.Measure.real, hset]
    have htoReal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hcheb
    rwa [ENNReal.toReal_ofReal hvar_nonneg] at htoReal
  rw [dyadicDeviation_variance_eq hp] at hreal_le
  refine ⟨hreal_le, ?_⟩
  have hden_pos : (0 : ℝ) < (2 : ℝ) ^ p - 1 := two_pow_sub_one_pos' hp
  have hinv_pos : (0 : ℝ) < ((2 : ℝ) ^ p - 1)⁻¹ := inv_pos.mpr hden_pos
  have hp_pos : (0 : ℝ) < (p : ℝ) / 48 := by
    have : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
    linarith
  nlinarith

end

end Papers.arxiv_2311_10064
