module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aadyot Bhatnagar, Huan Wang, Caiming Xiong,
   Yu Bai, "Improved Online Conformal Prediction via Strongly Adaptive Online Learning",
   arXiv:2302.07869 (v1), https://arxiv.org/abs/2302.07869. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2302_07869.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Continuous-Coin Krichevsky–Trofimov Potential and Greedy Dyadic Cover (`arXiv:2302.07869v1`)

Self-contained coin-betting potential and dyadic interval-cover combinatorics underlying
Section 3 and Appendix A.1 (`prop:saregret`, `proofs.tex:7-16`) under standard Lean axioms:

1. **Continuous-coin linear KT recursion**: `ktSumG`, `ktWealth`, and `ktBet`, with
   `ktWealth c t = 1 + ∑ j ∈ Finset.range t, ktBet c j * c j` and exact equivalence to
   `cbceWeightUpdate 1` (`alg:cbce` corrected Line 10).
2. **Exact `Beta(1/2, 1/2)` potential invariant (`betaPot`)**: trigonometric-coordinate
   potential `betaPot m S`, integration-by-parts recurrences at `S ± 1`, convexity for
   `c ∈ [-1, 1]`, and the inductive invariant `0 < betaPot t (ktSumG c t) ≤ ktWealth c t`.
3. **Bernoulli lower bound & KT concentration**: change-of-variables, Bernoulli's inequality,
   and binary Pinsker bound `betaPot m S ≥ (1 / (4 * π * max m 1)) * exp (S^2 / (2 * max m 1))`,
   yielding `|ktSumG c t| ≤ √(2 * t * log (4 * π * t * B))` when `ktWealth c t ≤ B`.
4. **Greedy forward dyadic cover (`proofs.tex:7,14`)**: `dyadicCoverAux`, `dyadicCover`,
   `2 * dyadicScale a ≤ dyadicScale (a + dyadicScale a)`, disjoint partition into active-expert
   prefixes, and `∑ √|J_r| ≤ √(4 + 2 √2) * √k = √(1 + (√2 + 1)^2) * √k`.

All declarations live strictly in `namespace Papers.arxiv_2302_07869`.
-/

namespace Papers.arxiv_2302_07869

public section

open scoped BigOperators

/-! ### 1. Continuous-Coin Linear Krichevsky–Trofimov Recursion -/

section LinearKT

private lemma cbceWeightUpdate_eq (ktShift i t : ℕ) (sumG sumWG : ℝ) :
    cbceWeightUpdate ktShift i t sumG sumWG =
      (1 / ((t - i + 1 + ktShift : ℕ) : ℝ)) * sumG * (1 + sumWG) := rfl

private lemma lifetime_eq (g t : ℕ) : lifetime g t = g * dyadicScale t := rfl

/-- Cumulative coin sum `∑_{j < t} c_j` for a continuous coin sequence `c : ℕ → ℝ`. -/
def ktSumG (c : ℕ → ℝ) (t : ℕ) : ℝ := ∑ j ∈ Finset.range t, c j

theorem ktSumG_def (c : ℕ → ℝ) (t : ℕ) : ktSumG c t = ∑ j ∈ Finset.range t, c j := by rfl

@[simp] theorem ktSumG_zero (c : ℕ → ℝ) : ktSumG c 0 = 0 := by simp [ktSumG]

@[simp] theorem ktSumG_succ (c : ℕ → ℝ) (t : ℕ) :
    ktSumG c (t + 1) = ktSumG c t + c t := by simp [ktSumG, Finset.sum_range_succ]

theorem ktSumG_congr {c₁ c₂ : ℕ → ℝ} {t : ℕ} (h : ∀ j < t, c₁ j = c₂ j) :
    ktSumG c₁ t = ktSumG c₂ t :=
  Finset.sum_congr rfl fun j hj ↦ h j (Finset.mem_range.mp hj)

/-- Triangle bound `|ktSumG c t| ≤ t` when `c j ∈ [-1, 1]` for all `j < t`. -/
theorem abs_ktSumG_le {c : ℕ → ℝ} {t : ℕ} (hc : ∀ j < t, c j ∈ Set.Icc (-1 : ℝ) 1) :
    |ktSumG c t| ≤ (t : ℝ) := by
  rw [ktSumG_def]
  calc |∑ j ∈ Finset.range t, c j| ≤ ∑ j ∈ Finset.range t, |c j| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _j ∈ Finset.range t, (1 : ℝ) := Finset.sum_le_sum fun j hj ↦
        abs_le.mpr (hc j (Finset.mem_range.mp hj))
    _ = (t : ℝ) := by simp

/-- Wealth sequence `W_t` of the continuous-coin linear KT algorithm starting from `W_0 = 1`. -/
noncomputable def ktWealth (c : ℕ → ℝ) : ℕ → ℝ
  | 0 => 1
  | t + 1 => ktWealth c t * (1 + (ktSumG c t / ((t : ℝ) + 1)) * c t)

@[simp] theorem ktWealth_zero (c : ℕ → ℝ) : ktWealth c 0 = 1 := by rfl

theorem ktWealth_succ (c : ℕ → ℝ) (t : ℕ) :
    ktWealth c (t + 1) = ktWealth c t * (1 + (ktSumG c t / ((t : ℝ) + 1)) * c t) := by rfl

/-- Signed bet `w_t = (∑_{j < t} c_j / (t + 1)) * W_t` placed by the linear KT algorithm. -/
noncomputable def ktBet (c : ℕ → ℝ) (t : ℕ) : ℝ :=
  (ktSumG c t / ((t : ℝ) + 1)) * ktWealth c t

theorem ktBet_def (c : ℕ → ℝ) (t : ℕ) :
    ktBet c t = (ktSumG c t / ((t : ℝ) + 1)) * ktWealth c t := by rfl

@[simp] theorem ktBet_zero (c : ℕ → ℝ) : ktBet c 0 = 0 := by simp [ktBet_def]

/-- Additive wealth recurrence `W_{t+1} = W_t + w_t * c_t`. -/
theorem ktWealth_succ_eq_add (c : ℕ → ℝ) (t : ℕ) :
    ktWealth c (t + 1) = ktWealth c t + ktBet c t * c t := by
  rw [ktWealth_succ, ktBet_def]; ring

/-- Exact cumulative-bet form `W_t = 1 + ∑_{j < t} w_j * c_j`. -/
theorem ktWealth_eq_one_add_sum (c : ℕ → ℝ) (t : ℕ) :
    ktWealth c t = 1 + ∑ j ∈ Finset.range t, ktBet c j * c j := by
  induction t with
  | zero => simp
  | succ k ih => rw [ktWealth_succ_eq_add, ih, Finset.sum_range_succ]; ring

/-- Closed form `w_t = (∑_{j < t} c_j / (t + 1)) * (1 + ∑_{j < t} w_j * c_j)`. -/
theorem ktBet_eq_mul_one_add_sum (c : ℕ → ℝ) (t : ℕ) :
    ktBet c t = (ktSumG c t / ((t : ℝ) + 1)) * (1 + ∑ j ∈ Finset.range t, ktBet c j * c j) := by
  rw [ktBet_def, ktWealth_eq_one_add_sum]

/-- Exact algebraic equivalence between `ktBet c (t + 1)` and `cbceWeightUpdate 1`. -/
theorem ktBet_succ_eq_cbceWeightUpdate (c : ℕ → ℝ) (i t : ℕ) :
    ktBet c (t + 1) = cbceWeightUpdate 1 i (i + t) (ktSumG c (t + 1))
      (∑ j ∈ Finset.range (t + 1), ktBet c j * c j) := by
  rw [ktBet_eq_mul_one_add_sum, cbceWeightUpdate_eq, show i + t - i + 1 + 1 = (t + 1) + 1 by omega]
  push_cast; ring

/-- Exact match between `ktBet c t` (`t ≥ 1`) and `cbceWeightUpdate 1 i (i + t - 1)`. -/
theorem ktBet_eq_cbceWeightUpdate {c : ℕ → ℝ} {i t : ℕ} (ht : 1 ≤ t) :
    ktBet c t = cbceWeightUpdate 1 i (i + t - 1) (ktSumG c t)
      (∑ j ∈ Finset.range t, ktBet c j * c j) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : t ≠ 0)
  simpa [Nat.add_sub_assoc ht] using ktBet_succ_eq_cbceWeightUpdate c i k

theorem ktWealth_congr {c₁ c₂ : ℕ → ℝ} {t : ℕ} (h : ∀ j < t, c₁ j = c₂ j) :
    ktWealth c₁ t = ktWealth c₂ t := by
  induction t with
  | zero => simp
  | succ k ih =>
    have hk : ∀ j < k, c₁ j = c₂ j := fun j hj ↦ h j (Nat.lt_succ_of_lt hj)
    rw [ktWealth_succ, ktWealth_succ, ih hk, ktSumG_congr hk, h k (Nat.lt_succ_self k)]

theorem ktBet_congr {c₁ c₂ : ℕ → ℝ} {t : ℕ} (h : ∀ j < t, c₁ j = c₂ j) :
    ktBet c₁ t = ktBet c₂ t := by
  rw [ktBet_def, ktBet_def, ktSumG_congr h, ktWealth_congr h]

/-- Wealth remains strictly positive for all coin sequences in `[-1, 1]`. -/
theorem ktWealth_pos {c : ℕ → ℝ} {t : ℕ} (hc : ∀ j < t, c j ∈ Set.Icc (-1 : ℝ) 1) :
    0 < ktWealth c t := by
  induction t with
  | zero => simp
  | succ k ih =>
    have hk : ∀ j < k, c j ∈ Set.Icc (-1 : ℝ) 1 := fun j hj ↦ hc j (Nat.lt_succ_of_lt hj)
    have hden : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have hprod : |(ktSumG c k / ((k : ℝ) + 1)) * c k| < 1 := by
      rw [abs_mul, abs_div, abs_of_pos hden]
      calc (|ktSumG c k| / ((k : ℝ) + 1)) * |c k|
          ≤ ((k : ℝ) / ((k : ℝ) + 1)) * 1 := mul_le_mul
            (div_le_div_of_nonneg_right (abs_ktSumG_le hk) hden.le)
            (abs_le.mpr (hc k (Nat.lt_succ_self k))) (abs_nonneg _) (by positivity)
        _ < 1 := by rw [mul_one, div_lt_one hden]; linarith
    exact mul_pos (ih hk) (by linarith [(abs_lt.mp hprod).1])

end LinearKT

/-! ### 2. Exact `Beta(1/2, 1/2)` Potential Invariant (`betaPot`) -/

section BetaPotential

/-- `Beta(1/2, 1/2)` mixture wealth potential in trigonometric coordinates:
`betaPot m S = (2^(m + 1) / π) * ∫ θ in 0..(π / 2), (sin θ)^(m + S) * (cos θ)^(m - S)`. -/
noncomputable def betaPot (m : ℕ) (S : ℝ) : ℝ :=
  ((2 : ℝ) ^ (m + 1) / Real.pi) *
    ∫ θ in (0 : ℝ)..(Real.pi / 2), Real.sin θ ^ ((m : ℝ) + S) * Real.cos θ ^ ((m : ℝ) - S)

theorem betaPot_def (m : ℕ) (S : ℝ) :
    betaPot m S = ((2 : ℝ) ^ (m + 1) / Real.pi) *
      ∫ θ in (0 : ℝ)..(Real.pi / 2), Real.sin θ ^ ((m : ℝ) + S) * Real.cos θ ^ ((m : ℝ) - S) := by
  rfl

private lemma continuous_trigRpow {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Continuous fun θ : ℝ ↦ Real.sin θ ^ a * Real.cos θ ^ b :=
  (Real.continuous_sin.rpow_const fun _ ↦ Or.inr ha).mul
    (Real.continuous_cos.rpow_const fun _ ↦ Or.inr hb)

@[simp] theorem betaPot_zero_zero : betaPot 0 0 = 1 := by
  rw [betaPot_def]
  simp only [Nat.cast_zero, zero_add, sub_zero, Real.rpow_zero, mul_one,
    intervalIntegral.integral_const, smul_eq_mul, pow_one]
  field_simp [Real.pi_ne_zero]

/-- Symmetry of the `Beta(1/2, 1/2)` potential under sign flip `S ↦ -S`. -/
theorem betaPot_neg (m : ℕ) (S : ℝ) : betaPot m (-S) = betaPot m S := by
  rw [betaPot_def, betaPot_def]; congr 1
  have h := intervalIntegral.integral_comp_sub_left
    (fun θ : ℝ ↦ Real.sin θ ^ ((m : ℝ) + S) * Real.cos θ ^ ((m : ℝ) - S))
    (Real.pi / 2) (a := (0 : ℝ)) (b := Real.pi / 2)
  rw [sub_zero, sub_self] at h
  refine (intervalIntegral.integral_congr fun θ _ ↦ ?_).trans h
  rw [Real.sin_pi_div_two_sub, Real.cos_pi_div_two_sub, mul_comm, sub_neg_eq_add, sub_eq_add_neg]

/-- Strict positivity of `betaPot m S` whenever `|S| ≤ m`. -/
theorem betaPot_pos {m : ℕ} {S : ℝ} (hS : |S| ≤ (m : ℝ)) : 0 < betaPot m S := by
  rw [betaPot_def]
  refine mul_pos (by positivity) <| intervalIntegral.integral_pos (by positivity)
    (continuous_trigRpow (by linarith [(abs_le.mp hS).1])
      (by linarith [(abs_le.mp hS).2])).continuousOn
    (fun θ hθ ↦ mul_nonneg (Real.rpow_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi hθ.1.le
      (by linarith [Real.pi_pos, hθ.2])) _) (Real.rpow_nonneg
      (Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos, hθ.1], hθ.2⟩) _))
    ⟨Real.pi / 4, ⟨⟨by positivity, by linarith [Real.pi_pos]⟩, mul_pos
      (Real.rpow_pos_of_pos (by rw [Real.sin_pi_div_four]; positivity) _)
      (Real.rpow_pos_of_pos (by rw [Real.cos_pi_div_four]; positivity) _)⟩⟩

private lemma trigRpow_ibp {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (a + 1) * (∫ θ in (0 : ℝ)..(Real.pi / 2), Real.sin θ ^ a * Real.cos θ ^ (b + 2)) =
      (b + 1) * (∫ θ in (0 : ℝ)..(Real.pi / 2), Real.sin θ ^ (a + 2) * Real.cos θ ^ b) := by
  let u : ℝ → ℝ := fun θ ↦ Real.sin θ ^ (a + 1) * Real.cos θ ^ (b + 1)
  let u' : ℝ → ℝ := fun θ ↦ (a + 1) * (Real.sin θ ^ a * Real.cos θ ^ (b + 2)) -
    (b + 1) * (Real.sin θ ^ (a + 2) * Real.cos θ ^ b)
  have hderiv : ∀ θ ∈ Set.Ioo (0 : ℝ) (Real.pi / 2), HasDerivAt u (u' θ) θ := fun θ hθ ↦ by
    have hsin : 0 < Real.sin θ :=
      Real.sin_pos_of_pos_of_lt_pi hθ.1 (by linarith [Real.pi_pos, hθ.2])
    have hcos : 0 < Real.cos θ :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos, hθ.1], hθ.2⟩
    have hs : HasDerivAt (fun t ↦ Real.sin t ^ (a + 1))
        ((a + 1) * Real.sin θ ^ a * Real.cos θ) θ := by
      convert (Real.hasDerivAt_sin θ).rpow_const (Or.inl hsin.ne') using 1
      simp [add_sub_cancel_right]; ring
    have hc : HasDerivAt (fun t ↦ Real.cos t ^ (b + 1))
        ((b + 1) * Real.cos θ ^ b * (-Real.sin θ)) θ := by
      convert (Real.hasDerivAt_cos θ).rpow_const (Or.inl hcos.ne') using 1
      simp [add_sub_cancel_right]; ring
    have hcos2 : Real.cos θ * Real.cos θ ^ (b + 1) = Real.cos θ ^ (b + 2) := by
      calc Real.cos θ * Real.cos θ ^ (b + 1)
          = Real.cos θ ^ (1 : ℝ) * Real.cos θ ^ (b + 1) := by rw [Real.rpow_one]
        _ = Real.cos θ ^ (1 + (b + 1)) := (Real.rpow_add hcos _ _).symm
        _ = Real.cos θ ^ (b + 2) := by ring_nf
    have hsin2 : Real.sin θ ^ (a + 1) * Real.sin θ = Real.sin θ ^ (a + 2) := by
      calc Real.sin θ ^ (a + 1) * Real.sin θ
          = Real.sin θ ^ (a + 1) * Real.sin θ ^ (1 : ℝ) := by rw [Real.rpow_one]
        _ = Real.sin θ ^ ((a + 1) + 1) := (Real.rpow_add hsin _ _).symm
        _ = Real.sin θ ^ (a + 2) := by ring_nf
    have hd : ((a + 1) * Real.sin θ ^ a * Real.cos θ) * Real.cos θ ^ (b + 1) +
        Real.sin θ ^ (a + 1) * ((b + 1) * Real.cos θ ^ b * -Real.sin θ) = u' θ := by
      dsimp [u']
      calc ((a + 1) * Real.sin θ ^ a * Real.cos θ) * Real.cos θ ^ (b + 1) +
            Real.sin θ ^ (a + 1) * ((b + 1) * Real.cos θ ^ b * -Real.sin θ)
          = (a + 1) * (Real.sin θ ^ a * (Real.cos θ * Real.cos θ ^ (b + 1))) -
              (b + 1) * ((Real.sin θ ^ (a + 1) * Real.sin θ) * Real.cos θ ^ b) := by ring
        _ = (a + 1) * (Real.sin θ ^ a * Real.cos θ ^ (b + 2)) -
              (b + 1) * (Real.sin θ ^ (a + 2) * Real.cos θ ^ b) := by rw [hcos2, hsin2]
    exact (hs.mul hc).congr_deriv hd
  have hi1 : IntervalIntegrable (fun θ ↦ Real.sin θ ^ a * Real.cos θ ^ (b + 2))
      MeasureTheory.volume 0 (Real.pi / 2) :=
    (continuous_trigRpow ha (by linarith)).intervalIntegrable _ _
  have hi2 : IntervalIntegrable (fun θ ↦ Real.sin θ ^ (a + 2) * Real.cos θ ^ b)
      MeasureTheory.volume 0 (Real.pi / 2) :=
    (continuous_trigRpow (by linarith) hb).intervalIntegrable _ _
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le
    (by positivity : (0 : ℝ) ≤ Real.pi / 2)
    (continuous_trigRpow (by linarith) (by linarith)).continuousOn hderiv
    ((hi1.const_mul (a + 1)).sub (hi2.const_mul (b + 1)))
  have hu0 : u 0 = 0 := by
    simp [u, Real.sin_zero, Real.zero_rpow (by linarith : a + 1 ≠ 0)]
  have hupi : u (Real.pi / 2) = 0 := by
    simp [u, Real.cos_pi_div_two, Real.zero_rpow (by linarith : b + 1 ≠ 0)]
  change ∫ θ in (0 : ℝ)..(Real.pi / 2), u' θ = u (Real.pi / 2) - u 0 at hftc
  rw [hu0, hupi, sub_zero] at hftc
  have hsub : ∫ θ in (0 : ℝ)..(Real.pi / 2), u' θ =
      (a + 1) * (∫ θ in (0 : ℝ)..(Real.pi / 2), Real.sin θ ^ a * Real.cos θ ^ (b + 2)) -
        (b + 1) * (∫ θ in (0 : ℝ)..(Real.pi / 2), Real.sin θ ^ (a + 2) * Real.cos θ ^ b) := by
    simp only [u']
    rw [intervalIntegral.integral_sub (hi1.const_mul _) (hi2.const_mul _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  linarith

private lemma trigRpow_add_rec {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (∫ θ in (0 : ℝ)..(Real.pi / 2), Real.sin θ ^ (a + 2) * Real.cos θ ^ b) +
      (∫ θ in (0 : ℝ)..(Real.pi / 2), Real.sin θ ^ a * Real.cos θ ^ (b + 2)) =
        ∫ θ in (0 : ℝ)..(Real.pi / 2), Real.sin θ ^ a * Real.cos θ ^ b := by
  have hi1 : IntervalIntegrable (fun θ ↦ Real.sin θ ^ (a + 2) * Real.cos θ ^ b)
      MeasureTheory.volume 0 (Real.pi / 2) :=
    (continuous_trigRpow (by linarith) hb).intervalIntegrable _ _
  have hi2 : IntervalIntegrable (fun θ ↦ Real.sin θ ^ a * Real.cos θ ^ (b + 2))
      MeasureTheory.volume 0 (Real.pi / 2) :=
    (continuous_trigRpow ha (by linarith)).intervalIntegrable _ _
  rw [← intervalIntegral.integral_add hi1 hi2,
    intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ Real.pi / 2),
    intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ Real.pi / 2),
    MeasureTheory.integral_Ioc_eq_integral_Ioo, MeasureTheory.integral_Ioc_eq_integral_Ioo]
  refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioo fun θ hθ ↦ ?_
  have hsin : 0 < Real.sin θ :=
    Real.sin_pos_of_pos_of_lt_pi hθ.1 (by linarith [Real.pi_pos, hθ.2])
  have hcos : 0 < Real.cos θ :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos, hθ.1], hθ.2⟩
  rw [Real.rpow_add hsin, Real.rpow_add hcos, Real.rpow_two, Real.rpow_two]
  linear_combination (Real.sin θ ^ a * Real.cos θ ^ b) * Real.sin_sq_add_cos_sq θ

/-- Exact `+1` step recurrence for `betaPot` when `|S| ≤ m`. -/
theorem betaPot_succ_add_one {m : ℕ} {S : ℝ} (hS : |S| ≤ (m : ℝ)) :
    betaPot (m + 1) (S + 1) = (1 + S / ((m : ℝ) + 1)) * betaPot m S := by
  have ha : 0 ≤ (m : ℝ) + S := by linarith [(abs_le.mp hS).1]
  have hb : 0 ≤ (m : ℝ) - S := by linarith [(abs_le.mp hS).2]
  have hrel : 2 * ((m : ℝ) + 1) * (∫ θ in (0 : ℝ)..(Real.pi / 2),
      Real.sin θ ^ ((m : ℝ) + S + 2) * Real.cos θ ^ ((m : ℝ) - S)) = ((m : ℝ) + S + 1) *
      (∫ θ in (0 : ℝ)..(Real.pi / 2), Real.sin θ ^ ((m : ℝ) + S) * Real.cos θ ^ ((m : ℝ) - S)) := by
    linear_combination ((m : ℝ) + S + 1) * trigRpow_add_rec ha hb - trigRpow_ibp ha hb
  have hm1 : (m : ℝ) + 1 ≠ 0 := by positivity
  rw [betaPot_def, betaPot_def, show ((m + 1 : ℕ) : ℝ) + (S + 1) = (m : ℝ) + S + 2 by
    push_cast; ring, show ((m + 1 : ℕ) : ℝ) - (S + 1) = (m : ℝ) - S by push_cast; ring, pow_succ]
  have hI : ∫ θ in (0 : ℝ)..(Real.pi / 2),
      Real.sin θ ^ ((m : ℝ) + S + 2) * Real.cos θ ^ ((m : ℝ) - S) =
      (((m : ℝ) + S + 1) / (2 * ((m : ℝ) + 1))) * ∫ θ in (0 : ℝ)..(Real.pi / 2),
        Real.sin θ ^ ((m : ℝ) + S) * Real.cos θ ^ ((m : ℝ) - S) := by
    rw [div_mul_eq_mul_div, eq_div_iff (by positivity : 2 * ((m : ℝ) + 1) ≠ 0)]
    linarith [hrel]
  rw [hI]; field_simp [hm1, Real.pi_ne_zero]; ring

/-- Exact `-1` step recurrence for `betaPot` when `|S| ≤ m`. -/
theorem betaPot_succ_sub_one {m : ℕ} {S : ℝ} (hS : |S| ≤ (m : ℝ)) :
    betaPot (m + 1) (S - 1) = (1 - S / ((m : ℝ) + 1)) * betaPot m S := by
  have h := betaPot_succ_add_one (by simpa [abs_neg] using hS : |-S| ≤ (m : ℝ))
  rw [show -S + 1 = -(S - 1) by ring, betaPot_neg, betaPot_neg] at h
  rw [h]; ring

/-- Convexity step: for `|S| ≤ m` and `c ∈ [-1, 1]`,
`betaPot (m + 1) (S + c) ≤ (1 + (S / (m + 1)) * c) * betaPot m S`. -/
theorem betaPot_succ_add_le {m : ℕ} {S c : ℝ} (hS : |S| ≤ (m : ℝ))
    (hc : c ∈ Set.Icc (-1 : ℝ) 1) :
    betaPot (m + 1) (S + c) ≤ (1 + (S / ((m : ℝ) + 1)) * c) * betaPot m S := by
  have ha : 0 ≤ (m : ℝ) + S := by linarith [(abs_le.mp hS).1]
  have hb : 0 ≤ (m : ℝ) - S := by linarith [(abs_le.mp hS).2]
  let t : ℝ := (1 + c) / 2; let s : ℝ := (1 - c) / 2
  have ht : 0 ≤ t := by dsimp [t]; linarith [hc.1]
  have hs : 0 ≤ s := by dsimp [s]; linarith [hc.2]
  have hts : t + s = 1 := by dsimp [t, s]; ring
  let f : ℝ → ℝ := fun θ ↦ Real.sin θ ^ (((m + 1 : ℕ) : ℝ) + (S + c)) *
    Real.cos θ ^ (((m + 1 : ℕ) : ℝ) - (S + c))
  let g1 : ℝ → ℝ := fun θ ↦ Real.sin θ ^ ((m : ℝ) + S + 2) * Real.cos θ ^ ((m : ℝ) - S)
  let g2 : ℝ → ℝ := fun θ ↦ Real.sin θ ^ ((m : ℝ) + S) * Real.cos θ ^ ((m : ℝ) - S + 2)
  have hf_int : MeasureTheory.IntegrableOn f (Set.Ioo 0 (Real.pi / 2)) :=
    (continuous_trigRpow (by push_cast; linarith [hc.1])
      (by push_cast; linarith [hc.2])).continuousOn.integrableOn_Icc.mono_set
      Set.Ioo_subset_Icc_self
  have hg1_int : MeasureTheory.IntegrableOn g1 (Set.Ioo 0 (Real.pi / 2)) :=
    (continuous_trigRpow (by linarith) hb).continuousOn.integrableOn_Icc.mono_set
      Set.Ioo_subset_Icc_self
  have hg2_int : MeasureTheory.IntegrableOn g2 (Set.Ioo 0 (Real.pi / 2)) :=
    (continuous_trigRpow ha (by linarith)).continuousOn.integrableOn_Icc.mono_set
      Set.Ioo_subset_Icc_self
  have hsum_int : MeasureTheory.IntegrableOn (fun θ ↦ t * g1 θ + s * g2 θ)
      (Set.Ioo 0 (Real.pi / 2)) := (hg1_int.const_mul t).add (hg2_int.const_mul s)
  have hpt : ∀ θ ∈ Set.Ioo (0 : ℝ) (Real.pi / 2), f θ ≤ t * g1 θ + s * g2 θ := fun θ hθ ↦ by
    have hsin : 0 < Real.sin θ :=
      Real.sin_pos_of_pos_of_lt_pi hθ.1 (by linarith [Real.pi_pos, hθ.2])
    have hcos : 0 < Real.cos θ :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos, hθ.1], hθ.2⟩
    have hgm := Real.geom_mean_le_arith_mean2_weighted (p₁ := g1 θ) (p₂ := g2 θ) ht hs
      (mul_nonneg (Real.rpow_nonneg hsin.le _) (Real.rpow_nonneg hcos.le _))
      (mul_nonneg (Real.rpow_nonneg hsin.le _) (Real.rpow_nonneg hcos.le _)) hts
    have heq : f θ = g1 θ ^ t * g2 θ ^ s := by
      simp only [f, g1, g2]
      rw [Real.mul_rpow (Real.rpow_nonneg hsin.le _) (Real.rpow_nonneg hcos.le _),
        Real.mul_rpow (Real.rpow_nonneg hsin.le _) (Real.rpow_nonneg hcos.le _),
        ← Real.rpow_mul hsin.le, ← Real.rpow_mul hcos.le,
        ← Real.rpow_mul hsin.le, ← Real.rpow_mul hcos.le,
        show (Real.sin θ ^ (((m : ℝ) + S + 2) * t) * Real.cos θ ^ (((m : ℝ) - S) * t)) *
          (Real.sin θ ^ (((m : ℝ) + S) * s) * Real.cos θ ^ (((m : ℝ) - S + 2) * s)) =
          (Real.sin θ ^ (((m : ℝ) + S + 2) * t) * Real.sin θ ^ (((m : ℝ) + S) * s)) *
            (Real.cos θ ^ (((m : ℝ) - S) * t) * Real.cos θ ^ (((m : ℝ) - S + 2) * s)) by ring,
        ← Real.rpow_add hsin, ← Real.rpow_add hcos]
      congr 2 <;> [dsimp [t, s]; dsimp [t, s]] <;> push_cast <;> ring
    exact heq ▸ hgm
  have hint_le : ∫ θ in (0 : ℝ)..(Real.pi / 2), f θ ≤
      t * (∫ θ in (0 : ℝ)..(Real.pi / 2), g1 θ) +
        s * (∫ θ in (0 : ℝ)..(Real.pi / 2), g2 θ) := by
    have hIoo := MeasureTheory.setIntegral_mono_on hf_int hsum_int measurableSet_Ioo hpt
    rw [MeasureTheory.integral_add (hg1_int.const_mul t) (hg2_int.const_mul s),
      MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul] at hIoo
    simpa only [intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ Real.pi / 2),
      MeasureTheory.integral_Ioc_eq_integral_Ioo] using hIoo
  have h1 : ((2 : ℝ) ^ (m + 1 + 1) / Real.pi) * (∫ θ in (0 : ℝ)..(Real.pi / 2), g1 θ) =
      betaPot (m + 1) (S + 1) := by
    rw [betaPot_def]; congr 2; ext θ; simp only [g1]; push_cast; ring_nf
  have h2 : ((2 : ℝ) ^ (m + 1 + 1) / Real.pi) * (∫ θ in (0 : ℝ)..(Real.pi / 2), g2 θ) =
      betaPot (m + 1) (S - 1) := by
    rw [betaPot_def]; congr 2; ext θ; simp only [g2]; push_cast; ring_nf
  have hmul := mul_le_mul_of_nonneg_left hint_le
    (by positivity : 0 ≤ (2 : ℝ) ^ (m + 1 + 1) / Real.pi)
  calc betaPot (m + 1) (S + c)
      = ((2 : ℝ) ^ (m + 1 + 1) / Real.pi) * (∫ θ in (0 : ℝ)..(Real.pi / 2), f θ) := by
        rw [betaPot_def]
    _ ≤ t * (((2 : ℝ) ^ (m + 1 + 1) / Real.pi) * (∫ θ in (0 : ℝ)..(Real.pi / 2), g1 θ)) +
          s * (((2 : ℝ) ^ (m + 1 + 1) / Real.pi) * (∫ θ in (0 : ℝ)..(Real.pi / 2), g2 θ)) := by
        linarith
    _ = t * betaPot (m + 1) (S + 1) + s * betaPot (m + 1) (S - 1) := by rw [h1, h2]
    _ = (1 + (S / ((m : ℝ) + 1)) * c) * betaPot m S := by
        rw [betaPot_succ_add_one hS, betaPot_succ_sub_one hS]; dsimp [t, s]; ring

/-- **Beta potential invariant**: `betaPot t (ktSumG c t) ≤ ktWealth c t` for `c j ∈ [-1, 1]`. -/
theorem betaPot_le_ktWealth {c : ℕ → ℝ} {t : ℕ} (hc : ∀ j < t, c j ∈ Set.Icc (-1 : ℝ) 1) :
    betaPot t (ktSumG c t) ≤ ktWealth c t := by
  induction t with
  | zero => simp
  | succ k ih =>
    have hk : ∀ j < k, c j ∈ Set.Icc (-1 : ℝ) 1 := fun j hj ↦ hc j (Nat.lt_succ_of_lt hj)
    have hS : |ktSumG c k| ≤ (k : ℝ) := abs_ktSumG_le hk
    have hck := hc k (Nat.lt_succ_self k)
    have hden : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have hstep_nn : 0 ≤ 1 + (ktSumG c k / ((k : ℝ) + 1)) * c k := by
      have hprod : |(ktSumG c k / ((k : ℝ) + 1)) * c k| ≤ 1 := by
        rw [abs_mul, abs_div, abs_of_pos hden]
        calc (|ktSumG c k| / ((k : ℝ) + 1)) * |c k|
            ≤ ((k : ℝ) / ((k : ℝ) + 1)) * 1 := mul_le_mul (div_le_div_of_nonneg_right hS
              hden.le) (abs_le.mpr hck) (abs_nonneg _) (by positivity)
          _ ≤ 1 := by rw [mul_one, div_le_one hden]; linarith
      linarith [(abs_le.mp hprod).1]
    calc betaPot (k + 1) (ktSumG c (k + 1))
        = betaPot (k + 1) (ktSumG c k + c k) := by rw [ktSumG_succ]
      _ ≤ (1 + (ktSumG c k / ((k : ℝ) + 1)) * c k) * betaPot k (ktSumG c k) :=
          betaPot_succ_add_le hS hck
      _ ≤ (1 + (ktSumG c k / ((k : ℝ) + 1)) * c k) * ktWealth c k :=
          mul_le_mul_of_nonneg_left (ih hk) hstep_nn
      _ = ktWealth c (k + 1) := by rw [ktWealth_succ]; ring

end BetaPotential

/-! ### 3. Bernoulli Lower Bound on `betaPot` and KT Concentration -/

section BetaLowerBound

private lemma binary_pinsker {r : ℝ} (hr0 : -1 < r) (hr1 : r ≤ 0) :
    r ^ 2 ≤ (1 + r) * Real.log (1 + r) + (1 - r) * Real.log (1 - r) := by
  let φ : ℝ → ℝ := fun x ↦ (1 + x) * Real.log (1 + x) + (1 - x) * Real.log (1 - x) - x ^ 2
  let φ' : ℝ → ℝ := fun x ↦ Real.log (1 + x) - Real.log (1 - x) - 2 * x
  let φ'' : ℝ → ℝ := fun x ↦ 2 * x ^ 2 / (1 - x ^ 2)
  have hD : Convex ℝ (Set.Ioc (-1 : ℝ) 0) := convex_Ioc (-1) 0
  have hφ_deriv : ∀ x ∈ Set.Ioc (-1 : ℝ) 0, HasDerivAt φ (φ' x) x := fun x hx ↦ by
    have hx1 : 1 + x ≠ 0 := by linarith [hx.1]
    have hx2 : 1 - x ≠ 0 := by linarith [hx.2]
    have h1 : HasDerivAt (fun t : ℝ ↦ 1 + t) 1 x := (hasDerivAt_id x).const_add 1
    have h2 : HasDerivAt (fun t : ℝ ↦ 1 - t) (-1) x := (hasDerivAt_id x).const_sub 1
    convert ((h1.mul (h1.log hx1)).add (h2.mul (h2.log hx2))).sub (hasDerivAt_pow 2 x) using 1
    simp only [φ', Nat.cast_ofNat]; field_simp [hx1, hx2]; ring
  have hφ'_deriv : ∀ x ∈ Set.Ioo (-1 : ℝ) 0, HasDerivAt φ' (φ'' x) x := fun x hx ↦ by
    have hx1 : 1 + x ≠ 0 := by linarith [hx.1]
    have hx2 : 1 - x ≠ 0 := by linarith [hx.2]
    have hx12 : 1 - x ^ 2 ≠ 0 := by nlinarith [hx.1, hx.2]
    have h1 : HasDerivAt (fun t : ℝ ↦ Real.log (1 + t)) (1 / (1 + x)) x :=
      ((hasDerivAt_id x).const_add 1).log hx1
    have h2 : HasDerivAt (fun t : ℝ ↦ Real.log (1 - t)) (-1 / (1 - x)) x :=
      ((hasDerivAt_id x).const_sub 1).log hx2
    have h3 : HasDerivAt (fun t : ℝ ↦ 2 * t) 2 x := by simpa using (hasDerivAt_id x).const_mul 2
    exact ((h1.sub h2).sub h3).congr_deriv (by dsimp [φ'']; field_simp [hx1, hx2, hx12]; ring)
  have hφ'_cont : ContinuousOn φ' (Set.Ioc (-1 : ℝ) 0) := fun x hx ↦ by
    have hx1 : 1 + x ≠ 0 := by linarith [hx.1]
    have hx2 : 1 - x ≠ 0 := by linarith [hx.2]
    have hc1 : ContinuousAt (fun t : ℝ ↦ Real.log (1 + t)) x :=
      Real.continuousAt_log hx1 |>.comp (continuous_const.add continuous_id).continuousAt
    have hc2 : ContinuousAt (fun t : ℝ ↦ Real.log (1 - t)) x :=
      Real.continuousAt_log hx2 |>.comp (continuous_const.sub continuous_id).continuousAt
    exact ((hc1.sub hc2).sub (continuous_const.mul continuous_id).continuousAt).continuousWithinAt
  have hφ'_mono : MonotoneOn φ' (Set.Ioc (-1 : ℝ) 0) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg hD hφ'_cont
      (fun x hx ↦ (hφ'_deriv x (by rw [interior_Ioc] at hx; exact hx)).hasDerivWithinAt) ?_
    intro x hx
    rw [interior_Ioc] at hx
    exact div_nonneg (mul_nonneg zero_le_two (sq_nonneg x)) (by nlinarith [hx.1, hx.2])
  have hφ_anti : AntitoneOn φ (Set.Ioc (-1 : ℝ) 0) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos hD
      (fun x hx ↦ (hφ_deriv x hx).continuousAt.continuousWithinAt)
      (fun x hx ↦ (hφ_deriv x (by rw [interior_Ioc] at hx; exact ⟨hx.1, hx.2.le⟩)).hasDerivWithinAt)
      ?_
    intro x hx
    rw [interior_Ioc] at hx
    have hle := hφ'_mono ⟨hx.1, hx.2.le⟩ ⟨by norm_num, le_rfl⟩ hx.2.le
    have h0 : φ' 0 = 0 := by simp [φ']
    linarith
  have hle := hφ_anti ⟨hr0, hr1⟩ ⟨by norm_num, le_rfl⟩ hr1
  have hφ0 : φ 0 = 0 := by simp [φ]
  dsimp [φ] at hle; linarith

private lemma exp_half_lt_two : Real.exp (1 / 2 : ℝ) < 2 := by
  have hsq : (Real.exp (1 / 2 : ℝ)) ^ 2 = Real.exp 1 := by rw [← Real.exp_nat_mul]; norm_num
  have hlt : (Real.exp (1 / 2 : ℝ)) ^ 2 < 2 ^ 2 := by linarith [Real.exp_one_lt_d9]
  nlinarith [Real.exp_pos (1 / 2 : ℝ)]

private lemma betaPot_lower_bound_nonpos {m : ℕ} {S : ℝ} (hm : 1 ≤ m)
    (hS_lo : -(m : ℝ) ≤ S) (hS_hi : S ≤ 0) :
    (1 / (4 * Real.pi * (m : ℝ))) * Real.exp (S ^ 2 / (2 * (m : ℝ))) ≤ betaPot m S := by
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast hm
  have hm1_r : (1 : ℝ) ≤ m := by exact_mod_cast hm
  let u : ℝ := ((m : ℝ) + S) / 2; let v : ℝ := ((m : ℝ) - S) / 2
  let q : ℝ := u / (m : ℝ); let δ : ℝ := 1 / (4 * (m : ℝ))
  have hu : 0 ≤ u := by dsimp [u]; linarith
  have hv : 0 ≤ v := by dsimp [v]; linarith
  have hvm : v ≤ (m : ℝ) := by dsimp [v]; linarith
  have hq0 : 0 ≤ q := div_nonneg hu hm_pos.le
  have hqhalf : q ≤ 1 / 2 := by dsimp [q, u]; rw [div_le_iff₀ hm_pos]; linarith
  have hδ0 : 0 < δ := by positivity
  have hδle : δ ≤ 1 / 4 := by
    dsimp [δ]; rw [div_le_iff₀ (by positivity : (0 : ℝ) < 4 * (m : ℝ))]; linarith
  let a : ℝ := Real.arcsin (Real.sqrt q); let b : ℝ := Real.arcsin (Real.sqrt (q + δ))
  have ha0 : 0 ≤ a := Real.arcsin_nonneg.mpr (Real.sqrt_nonneg _)
  have hab : a ≤ b := Real.arcsin_le_arcsin (Real.sqrt_le_sqrt (by linarith))
  have hbpi : b ≤ Real.pi / 2 := Real.arcsin_le_pi_div_two _
  have hsina : Real.sin a ^ 2 = q := by
    rw [Real.sin_arcsin (by linarith [Real.sqrt_nonneg q]) (Real.sqrt_le_one.mpr (by linarith)),
      Real.sq_sqrt hq0]
  have hsinb : Real.sin b ^ 2 = q + δ := by
    rw [Real.sin_arcsin (by linarith [Real.sqrt_nonneg (q + δ)])
      (Real.sqrt_le_one.mpr (by linarith)), Real.sq_sqrt (by linarith)]
  let f : ℝ → ℝ := fun θ ↦ 2 * (Real.sin θ ^ ((m : ℝ) + S) * Real.cos θ ^ ((m : ℝ) - S))
  have hf_cont : Continuous f :=
    continuous_const.mul (continuous_trigRpow (by linarith) (by linarith))
  have hsub_int : ∫ θ in a..b, f θ ≤ ∫ θ in (0 : ℝ)..(Real.pi / 2), f θ := by
    refine intervalIntegral.integral_mono_interval ha0 hab hbpi ?_ (hf_cont.intervalIntegrable _ _)
    refine (MeasureTheory.ae_restrict_mem measurableSet_Ioc).mono fun θ hθ ↦ ?_
    exact mul_nonneg zero_le_two (mul_nonneg (Real.rpow_nonneg
      (Real.sin_nonneg_of_nonneg_of_le_pi hθ.1.le (by linarith [Real.pi_pos, hθ.2])) _)
      (Real.rpow_nonneg (Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos, hθ.1], hθ.2⟩) _))
  let g : ℝ → ℝ := fun p ↦ p ^ u * (1 - p) ^ v
  have hg_cont : Continuous g :=
    (Real.continuous_rpow_const hu).mul
      ((continuous_const.sub continuous_id).rpow_const fun _ ↦ Or.inr hv)
  have hcomp : ∫ θ in a..b, 2 * (g (Real.sin θ ^ 2) * (2 * Real.sin θ * Real.cos θ)) =
      2 * ∫ p in q..(q + δ), g p := by
    have hderiv : ∀ θ ∈ Set.uIcc a b,
        HasDerivAt (fun t : ℝ ↦ Real.sin t ^ 2) (2 * Real.sin θ * Real.cos θ) θ :=
      fun θ _ ↦ by convert (Real.hasDerivAt_sin θ).pow 2 using 1; ring
    have hcomp_eq := intervalIntegral.integral_comp_mul_deriv hderiv (by fun_prop) hg_cont
    simp only [Function.comp_def, hsina, hsinb] at hcomp_eq
    rw [intervalIntegral.integral_const_mul, hcomp_eq]
  have hle_ab : ∫ θ in a..b, 2 * (g (Real.sin θ ^ 2) * (2 * Real.sin θ * Real.cos θ)) ≤
      ∫ θ in a..b, f θ := by
    refine intervalIntegral.integral_mono_on hab (continuous_const.mul ((hg_cont.comp
      (Real.continuous_sin.pow 2)).mul (by fun_prop)) |>.intervalIntegrable _ _)
      (hf_cont.intervalIntegrable _ _) fun θ hθ ↦ ?_
    have hsin_nn : 0 ≤ Real.sin θ :=
      Real.sin_nonneg_of_nonneg_of_le_pi (ha0.trans hθ.1) (by linarith [Real.pi_pos, hθ.2, hbpi])
    have hcos_nn : 0 ≤ Real.cos θ :=
      Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos, ha0, hθ.1], hθ.2.trans hbpi⟩
    have h2sc_le : 2 * Real.sin θ * Real.cos θ ≤ 1 := by
      nlinarith [sq_nonneg (Real.sin θ - Real.cos θ), Real.sin_sq_add_cos_sq θ]
    have hgeq : g (Real.sin θ ^ 2) =
        Real.sin θ ^ ((m : ℝ) + S) * Real.cos θ ^ ((m : ℝ) - S) := by
      dsimp only [g]
      rw [show 1 - Real.sin θ ^ 2 = Real.cos θ ^ 2 by linarith [Real.sin_sq_add_cos_sq θ],
        ← Real.rpow_two (Real.sin θ), ← Real.rpow_two (Real.cos θ),
        ← Real.rpow_mul hsin_nn, ← Real.rpow_mul hcos_nn]
      congr 2 <;> [dsimp [u]; dsimp [v]] <;> ring
    rw [hgeq]
    exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (mul_nonneg
      (Real.rpow_nonneg hsin_nn _) (Real.rpow_nonneg hcos_nn _)) h2sc_le) zero_le_two
  let c0 : ℝ := q ^ u * (1 - q) ^ v * (1 / 2)
  have hc0_le : δ * c0 ≤ ∫ p in q..(q + δ), g p := by
    rw [← show ∫ _p in q..(q + δ), c0 = δ * c0 by simp [intervalIntegral.integral_const]]
    refine intervalIntegral.integral_mono_on (by linarith) intervalIntegrable_const
      (hg_cont.intervalIntegrable _ _) fun p hp ↦ ?_
    have h1m_le : 1 / (2 * (m : ℝ)) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    have h1m_pos_inv : 0 < 1 / (2 * (m : ℝ)) := by positivity
    have h1m_nn : 0 ≤ 1 - 1 / (2 * (m : ℝ)) := by linarith
    have h1m_pos : 0 < 1 - 1 / (2 * (m : ℝ)) := by linarith
    have h1m_le1 : 1 - 1 / (2 * (m : ℝ)) ≤ 1 := by linarith
    have h1p_ge : (1 - q) * (1 - 1 / (2 * (m : ℝ))) ≤ 1 - p := by
      have hδq : δ ≤ (1 - q) * (1 / (2 * (m : ℝ))) := by
        dsimp [δ]; rw [show 1 / (4 * (m : ℝ)) = (1 / 2) * (1 / (2 * (m : ℝ))) by ring]
        exact mul_le_mul_of_nonneg_right (by linarith) h1m_pos_inv.le
      linarith [hp.2]
    have h1p_pow : (1 - q) ^ v * (1 - 1 / (2 * (m : ℝ))) ^ v ≤ (1 - p) ^ v := by
      rw [← Real.mul_rpow (by linarith) h1m_nn]
      exact Real.rpow_le_rpow (mul_nonneg (by linarith) h1m_nn) h1p_ge hv
    have hbern : (1 / 2 : ℝ) ≤ (1 - 1 / (2 * (m : ℝ))) ^ (m : ℝ) := by
      rw [Real.rpow_natCast]
      have hb' := one_add_mul_le_pow (a := -(1 / (2 * (m : ℝ)))) (by linarith) m
      rw [show 1 + (m : ℝ) * -(1 / (2 * (m : ℝ))) = 1 / 2 by field_simp [hm_pos.ne']; ring] at hb'
      simpa [sub_eq_add_neg] using hb'
    have hpow_m := Real.rpow_le_rpow_of_exponent_ge h1m_pos h1m_le1 hvm
    have hv_lo : (1 - q) ^ v * (1 / 2) ≤ (1 - p) ^ v :=
      (mul_le_mul_of_nonneg_left (hbern.trans hpow_m) (Real.rpow_nonneg (by linarith) _)).trans
        h1p_pow
    dsimp [c0, g]; rw [mul_assoc]
    exact mul_le_mul (Real.rpow_le_rpow hq0 hp.1 hu) hv_lo
      (mul_nonneg (Real.rpow_nonneg (by linarith) _) (by norm_num))
      (Real.rpow_nonneg (hq0.trans hp.1) _)
  have hbeta_lower : (1 / (4 * Real.pi * (m : ℝ))) * ((2 : ℝ) ^ m * q ^ u * (1 - q) ^ v) ≤
      betaPot m S := by
    have hint_lo : δ * q ^ u * (1 - q) ^ v ≤ ∫ θ in (0 : ℝ)..(Real.pi / 2), f θ := by
      have h1 : δ * q ^ u * (1 - q) ^ v = 2 * (δ * c0) := by dsimp [c0]; ring
      linarith [hsub_int, hle_ab, hcomp, hc0_le]
    rw [show betaPot m S = ((2 : ℝ) ^ m / Real.pi) * ∫ θ in (0 : ℝ)..(Real.pi / 2), f θ by
      rw [betaPot_def, pow_succ]; simp only [f]; rw [intervalIntegral.integral_const_mul]; ring]
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left hint_lo (by positivity))
    dsimp [δ]; field_simp [Real.pi_ne_zero, hm_pos.ne']
  have hexp_le : Real.exp (S ^ 2 / (2 * (m : ℝ))) ≤ (2 : ℝ) ^ m * q ^ u * (1 - q) ^ v := by
    let r : ℝ := S / (m : ℝ)
    have hr_lo : -1 ≤ r := by dsimp [r]; rw [le_div_iff₀ hm_pos]; linarith
    have hr_hi : r ≤ 0 := div_nonpos_of_nonpos_of_nonneg hS_hi hm_pos.le
    have h2m : (2 : ℝ) ^ m = (2 : ℝ) ^ u * (2 : ℝ) ^ v := by
      rw [← Real.rpow_natCast, ← show u + v = (m : ℝ) by dsimp [u, v]; ring, Real.rpow_add two_pos]
    have hprod_eq : (2 : ℝ) ^ m * q ^ u * (1 - q) ^ v = (1 + r) ^ u * (1 - r) ^ v := by
      rw [h2m, show ((2 : ℝ) ^ u * (2 : ℝ) ^ v) * q ^ u * (1 - q) ^ v =
          ((2 : ℝ) ^ u * q ^ u) * ((2 : ℝ) ^ v * (1 - q) ^ v) by ring,
        ← Real.mul_rpow zero_le_two hq0, ← Real.mul_rpow zero_le_two (by linarith),
        show 2 * q = 1 + r by dsimp [q, u, r]; field_simp [hm_pos.ne'],
        show 2 * (1 - q) = 1 - r by dsimp [q, u, r]; field_simp [hm_pos.ne']; ring]
    rw [hprod_eq]
    rcases eq_or_lt_of_le hr_lo with hr_eq | hr_lt
    · have hS_eq : S = -(m : ℝ) := by
        dsimp [r] at hr_eq; rw [eq_div_iff hm_pos.ne'] at hr_eq; linarith
      rw [← hr_eq, show u = 0 by dsimp [u]; linarith, show v = (m : ℝ) by dsimp [v]; linarith]
      simp only [add_neg_cancel, Real.rpow_zero, one_mul, sub_neg_eq_add, one_add_one_eq_two,
        Real.rpow_natCast]
      rw [show Real.exp (S ^ 2 / (2 * (m : ℝ))) = Real.exp (1 / 2 : ℝ) ^ m by
        rw [← Real.exp_nat_mul, hS_eq]; congr 1; field_simp [hm_pos.ne']]
      exact pow_le_pow_left₀ (Real.exp_pos _).le exp_half_lt_two.le m
    · rw [Real.rpow_def_of_pos (by linarith : 0 < 1 + r),
        Real.rpow_def_of_pos (by linarith : 0 < 1 - r), ← Real.exp_add,
        show u = ((m : ℝ) / 2) * (1 + r) by dsimp [u, r]; field_simp [hm_pos.ne'],
        show v = ((m : ℝ) / 2) * (1 - r) by dsimp [v, r]; field_simp [hm_pos.ne']]
      have hpin := mul_le_mul_of_nonneg_left (binary_pinsker hr_lt hr_hi)
        (by positivity : 0 ≤ (m : ℝ) / 2)
      rw [Real.exp_le_exp]
      refine le_trans (le_of_eq ?_) (hpin.trans_eq (by ring))
      dsimp [r]; field_simp [hm_pos.ne']
  exact (mul_le_mul_of_nonneg_left hexp_le (by positivity)).trans hbeta_lower

/-- **Bernoulli lower bound on `betaPot`**: for all `m : ℕ` and `|S| ≤ m`,
`(1 / (4 * π * max m 1)) * exp (S^2 / (2 * max m 1)) ≤ betaPot m S`. -/
theorem betaPot_lower_bound {m : ℕ} {S : ℝ} (hS : |S| ≤ (m : ℝ)) :
    (1 / (4 * Real.pi * max (m : ℝ) 1)) * Real.exp (S ^ 2 / (2 * max (m : ℝ) 1)) ≤
      betaPot m S := by
  by_cases hm0 : m = 0
  · subst hm0
    have hS0 : S = 0 := abs_nonpos_iff.mp (by simpa using hS)
    subst hS0
    rw [Nat.cast_zero, max_eq_right zero_le_one]
    simp only [mul_one, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div,
      Real.exp_zero, betaPot_zero_zero]
    rw [div_le_one (by positivity)]
    linarith [Real.pi_gt_three]
  · have hm1 : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr hm0
    rw [max_eq_left (by exact_mod_cast hm1 : (1 : ℝ) ≤ (m : ℝ))]
    rcases le_total S 0 with hle | hge
    · exact betaPot_lower_bound_nonpos hm1 (abs_le.mp hS).1 hle
    · have hSneg : |-S| ≤ (m : ℝ) := by simpa [abs_neg] using hS
      have hneg := betaPot_lower_bound_nonpos hm1 (abs_le.mp hSneg).1 (by linarith)
      rw [betaPot_neg] at hneg
      simpa [neg_sq] using hneg

/-- **KT coin-sum concentration bound**: whenever `c j ∈ [-1, 1]` for `j < t` and
`ktWealth c t ≤ B`, `|ktSumG c t| ≤ √(2 * t * log (4 * π * t * B))`. -/
theorem abs_ktSumG_le_sqrt_log {c : ℕ → ℝ} {t : ℕ} {B : ℝ}
    (hc : ∀ j < t, c j ∈ Set.Icc (-1 : ℝ) 1) (hW : ktWealth c t ≤ B) :
    |ktSumG c t| ≤ Real.sqrt (2 * (t : ℝ) * Real.log (4 * Real.pi * (t : ℝ) * B)) := by
  by_cases ht0 : t = 0
  · subst ht0; simp
  · have ht1 : 1 ≤ t := Nat.one_le_iff_ne_zero.mpr ht0
    have ht_pos : (0 : ℝ) < (t : ℝ) := by exact_mod_cast ht1
    have hlow := betaPot_lower_bound (abs_ktSumG_le hc)
    rw [max_eq_left (by exact_mod_cast ht1 : (1 : ℝ) ≤ (t : ℝ))] at hlow
    have hcomb : (1 / (4 * Real.pi * (t : ℝ))) * Real.exp (ktSumG c t ^ 2 / (2 * (t : ℝ))) ≤ B :=
      hlow.trans ((betaPot_le_ktWealth hc).trans hW)
    have hexp_le : Real.exp (ktSumG c t ^ 2 / (2 * (t : ℝ))) ≤ 4 * Real.pi * (t : ℝ) * B := by
      rw [one_div, inv_mul_le_iff₀ (by positivity)] at hcomb; linarith
    have hlog := Real.log_le_log (Real.exp_pos _) hexp_le
    rw [Real.log_exp, div_le_iff₀ (by positivity)] at hlog
    exact Real.abs_le_sqrt (by linarith)

/-- Positive-part coin-sum bound `ktSumG c t ≤ √(2 * t * log (4 * π * t * B))`. -/
theorem ktSumG_le_sqrt_log {c : ℕ → ℝ} {t : ℕ} {B : ℝ}
    (hc : ∀ j < t, c j ∈ Set.Icc (-1 : ℝ) 1) (hW : ktWealth c t ≤ B) :
    ktSumG c t ≤ Real.sqrt (2 * (t : ℝ) * Real.log (4 * Real.pi * (t : ℝ) * B)) :=
  (le_abs_self _).trans (abs_ktSumG_le_sqrt_log hc hW)

end BetaLowerBound

/-! ### 4. Greedy Forward Dyadic Cover Combinatorics (`proofs.tex:7,14`) -/

section DyadicCover

private lemma exists_odd_mul_pow_two {a : ℕ} (ha : 1 ≤ a) :
    ∃ k n : ℕ, Odd k ∧ a = k * 2 ^ n := by
  induction a using Nat.strong_induction_on with
  | ind a ih =>
    by_cases heven : 2 ∣ a
    · obtain ⟨m, rfl⟩ := heven
      obtain ⟨k, n, hodd, rfl⟩ := ih m (by omega) (by omega)
      exact ⟨k, n + 1, hodd, by rw [pow_succ]; ring⟩
    · refine ⟨a, 0, Nat.not_even_iff_odd.mp fun h ↦ heven ?_, by simp⟩
      obtain ⟨m, rfl⟩ := h
      exact ⟨m, by omega⟩

/-- At every greedy forward step `a ↦ a + dyadicScale a`, the dyadic scale at least doubles. -/
theorem two_mul_dyadicScale_le {a : ℕ} (ha : 1 ≤ a) :
    2 * dyadicScale a ≤ dyadicScale (a + dyadicScale a) := by
  obtain ⟨k, n, hodd, rfl⟩ := exists_odd_mul_pow_two ha
  rw [dyadicScale_odd_mul hodd]
  have hdvd : 2 ^ (n + 1) ∣ k * 2 ^ n + 2 ^ n := by
    obtain ⟨m, rfl⟩ := hodd
    exact ⟨m + 1, by rw [pow_succ]; ring⟩
  simpa [pow_succ, mul_comm] using dyadicScale_eq_pow_iff (by positivity) hdvd

/-- Greedy forward partition of `[a, stop]` into `[x, min (x + dyadicScale x - 1) stop]`. -/
def dyadicCoverAux (a stop : ℕ) : List (ℕ × ℕ) :=
  if h : a = 0 ∨ stop < a then []
  else
    let next := a + dyadicScale a
    (a, min (next - 1) stop) :: dyadicCoverAux next stop
termination_by stop + 1 - a
decreasing_by
  have ha0 : a ≠ 0 := fun h0 ↦ h (Or.inl h0)
  have _hle : a ≤ stop := Nat.le_of_not_lt fun hlt ↦ h (Or.inr hlt)
  have hpos : 0 < dyadicScale a := dyadicScale_pos ha0
  omega

theorem dyadicCoverAux_zero (stop : ℕ) : dyadicCoverAux 0 stop = [] := by
  rw [dyadicCoverAux, dite_eq_left (Or.inl rfl)]

theorem dyadicCoverAux_of_gt {a stop : ℕ} (h : stop < a) : dyadicCoverAux a stop = [] := by
  rw [dyadicCoverAux, dite_eq_left (Or.inr h)]

theorem dyadicCoverAux_step {a stop : ℕ} (ha : 1 ≤ a) (hle : a ≤ stop) :
    dyadicCoverAux a stop =
      (a, min (a + dyadicScale a - 1) stop) :: dyadicCoverAux (a + dyadicScale a) stop := by
  have hnot : ¬ (a = 0 ∨ stop < a) := by omega
  rw [dyadicCoverAux, dite_eq_right hnot]

/-- Greedy forward dyadic cover of `Finset.Icc τ (τ + k - 1)` for `τ ≥ 1, k ≥ 1`
(`proofs.tex:7`). -/
def dyadicCover (τ k : ℕ) : List (ℕ × ℕ) :=
  if τ = 0 ∨ k = 0 then [] else dyadicCoverAux τ (τ + k - 1)

theorem dyadicCover_zero_left (k : ℕ) : dyadicCover 0 k = [] := by
  rw [dyadicCover, ite_eq_left (Or.inl rfl)]

theorem dyadicCover_zero_right (τ : ℕ) : dyadicCover τ 0 = [] := by
  rw [dyadicCover, ite_eq_left (Or.inr rfl)]

theorem dyadicCover_eq {τ k : ℕ} (hτ : 1 ≤ τ) (hk : 1 ≤ k) :
    dyadicCover τ k = dyadicCoverAux τ (τ + k - 1) := by
  have hnot : ¬ (τ = 0 ∨ k = 0) := by omega
  rw [dyadicCover, ite_eq_right hnot]

private lemma dyadicCoverAux_bounds {a stop : ℕ} (ha : 1 ≤ a) {p : ℕ × ℕ}
    (hp : p ∈ dyadicCoverAux a stop) :
    a ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 ≤ stop ∧ p.2 ≤ p.1 + dyadicScale p.1 - 1 := by
  by_cases hgt : stop < a
  · rw [dyadicCoverAux_of_gt hgt] at hp; simp at hp
  · have hle : a ≤ stop := Nat.le_of_not_lt hgt
    have hpos : 0 < dyadicScale a := dyadicScale_pos (by omega)
    rw [dyadicCoverAux_step ha hle] at hp
    rcases List.mem_cons.mp hp with rfl | htail
    · exact ⟨le_rfl, by omega, min_le_right _ _, min_le_left _ _⟩
    · have ih := dyadicCoverAux_bounds (a := a + dyadicScale a) (by omega) htail
      exact ⟨by omega, ih.2.1, ih.2.2.1, ih.2.2.2⟩
termination_by stop + 1 - a
decreasing_by omega

private lemma dyadicCoverAux_pairwise_lt (a stop : ℕ) :
    (dyadicCoverAux a stop).Pairwise (fun p q ↦ p.2 < q.1) := by
  by_cases ha0 : a = 0
  · subst ha0; rw [dyadicCoverAux_zero]; exact .nil
  · have ha : 1 ≤ a := Nat.one_le_iff_ne_zero.mpr ha0
    by_cases hgt : stop < a
    · rw [dyadicCoverAux_of_gt hgt]; exact .nil
    · have hle : a ≤ stop := Nat.le_of_not_lt hgt
      have hpos : 0 < dyadicScale a := dyadicScale_pos ha0
      rw [dyadicCoverAux_step ha hle, List.pairwise_cons]
      refine ⟨fun q hq ↦ ?_, dyadicCoverAux_pairwise_lt (a + dyadicScale a) stop⟩
      have hb := dyadicCoverAux_bounds (a := a + dyadicScale a) (by omega) hq
      exact lt_of_le_of_lt (min_le_left _ _) (by omega)
termination_by stop + 1 - a
decreasing_by omega

private lemma sum_Icc_eq_dyadicCoverAux {β : Type*} [AddCommMonoid β] (f : ℕ → β)
    {a stop : ℕ} (ha : 1 ≤ a) :
    ∑ t ∈ Finset.Icc a stop, f t =
      ((dyadicCoverAux a stop).map fun p ↦ ∑ t ∈ Finset.Icc p.1 p.2, f t).sum := by
  by_cases hgt : stop < a
  · rw [dyadicCoverAux_of_gt hgt, Finset.Icc_eq_empty (by omega), Finset.sum_empty]; simp
  · have hle : a ≤ stop := Nat.le_of_not_lt hgt
    have hpos : 0 < dyadicScale a := dyadicScale_pos (by omega)
    rw [dyadicCoverAux_step ha hle, List.map_cons, List.sum_cons]
    set next := a + dyadicScale a
    by_cases hstop : next ≤ stop
    · rw [min_eq_left (by omega)]
      have hsplit : Finset.Icc a stop = Finset.Icc a (next - 1) ∪ Finset.Icc next stop := by
        ext t; simp only [Finset.mem_Icc, Finset.mem_union]; omega
      have hdisj : Disjoint (Finset.Icc a (next - 1)) (Finset.Icc next stop) := by
        rw [Finset.disjoint_iff_ne]
        intro x hx y hy; simp only [Finset.mem_Icc] at hx hy; omega
      rw [hsplit, Finset.sum_union hdisj, sum_Icc_eq_dyadicCoverAux f (a := next) (by omega)]
    · rw [min_eq_right (by omega), dyadicCoverAux_of_gt (Nat.lt_of_not_le hstop)]
      simp
termination_by stop + 1 - a
decreasing_by omega

/-- Each block of `dyadicCover τ k` (`τ ≥ 1, k ≥ 1`) satisfies `τ ≤ p.1 ≤ p.2 ≤ τ + k - 1`
and `p.2 ≤ p.1 + dyadicScale p.1 - 1`. -/
theorem mem_dyadicCover_bounds {τ k : ℕ} (hτ : 1 ≤ τ) (hk : 1 ≤ k) {p : ℕ × ℕ}
    (hp : p ∈ dyadicCover τ k) :
    τ ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 ≤ τ + k - 1 ∧ p.2 ≤ p.1 + dyadicScale p.1 - 1 := by
  rw [dyadicCover_eq hτ hk] at hp
  exact dyadicCoverAux_bounds hτ hp

/-- Blocks of `dyadicCover τ k` are strictly ordered (`p.2 < q.1`), hence pairwise disjoint. -/
theorem dyadicCover_pairwise_lt (τ k : ℕ) :
    (dyadicCover τ k).Pairwise (fun p q ↦ p.2 < q.1) := by
  by_cases h0 : τ = 0 ∨ k = 0
  · rcases h0 with rfl | rfl
    · rw [dyadicCover_zero_left]; exact .nil
    · rw [dyadicCover_zero_right]; exact .nil
  · push Not at h0
    rw [dyadicCover_eq (Nat.one_le_iff_ne_zero.mpr h0.1) (Nat.one_le_iff_ne_zero.mpr h0.2)]
    exact dyadicCoverAux_pairwise_lt τ (τ + k - 1)

/-- For every block `p ∈ dyadicCover τ k`, expert `p.1` is active throughout `Finset.Icc p.1 p.2`
whenever `g ≥ 1`. -/
theorem activeExperts_of_mem_dyadicCover {g τ k : ℕ} (hg : 1 ≤ g) (hτ : 1 ≤ τ) (hk : 1 ≤ k)
    {p : ℕ × ℕ} (hp : p ∈ dyadicCover τ k) {t : ℕ} (ht : t ∈ Finset.Icc p.1 p.2) :
    p.1 ∈ activeExperts g t := by
  have hb := mem_dyadicCover_bounds hτ hk hp
  have htmem := Finset.mem_Icc.mp ht
  rw [mem_activeExperts_iff, lifetime_eq]
  have h1 : 1 ≤ p.1 := hτ.trans hb.1
  have hpos : 0 < dyadicScale p.1 := dyadicScale_pos (by omega)
  have hle_g : dyadicScale p.1 ≤ g * dyadicScale p.1 := Nat.le_mul_of_pos_left _ hg
  exact ⟨h1, htmem.1, by omega⟩

/-- Exact block-partition sum identity over `Finset.Icc τ (τ + k - 1)`. -/
theorem sum_Icc_eq_dyadicCover {β : Type*} [AddCommMonoid β] (f : ℕ → β) {τ k : ℕ}
    (hτ : 1 ≤ τ) (hk : 1 ≤ k) :
    ∑ t ∈ Finset.Icc τ (τ + k - 1), f t =
      ((dyadicCover τ k).map fun p ↦ ∑ t ∈ Finset.Icc p.1 p.2, f t).sum := by
  rw [dyadicCover_eq hτ hk]
  exact sum_Icc_eq_dyadicCoverAux f hτ

/-- The lengths of blocks in `dyadicCover τ k` (`τ ≥ 1, k ≥ 1`) sum to `k`. -/
theorem dyadicCover_sum_card {τ k : ℕ} (hτ : 1 ≤ τ) (hk : 1 ≤ k) :
    ((dyadicCover τ k).map fun p ↦ (Finset.Icc p.1 p.2).card).sum = k := by
  have hsum := sum_Icc_eq_dyadicCover (fun _ ↦ (1 : ℕ)) hτ hk
  simp only [Finset.sum_const, smul_eq_mul, mul_one, Nat.card_Icc] at hsum
  simp only [Nat.card_Icc]
  omega

private lemma dyadicCoverAux_ne_nil {a stop : ℕ} (ha : 1 ≤ a) (hle : a ≤ stop) :
    dyadicCoverAux a stop ≠ [] := by
  rw [dyadicCoverAux_step ha hle]
  exact List.cons_ne_nil _ _

private lemma dyadicCoverAux_dropLast_chain {a stop : ℕ} (ha : 1 ≤ a) :
    ((dyadicCoverAux a stop).dropLast.map fun p ↦ (Finset.Icc p.1 p.2).card).IsChain
      (fun u v ↦ 2 * u ≤ v) := by
  by_cases hgt : stop < a
  · rw [dyadicCoverAux_of_gt hgt]; simp
  · have hle : a ≤ stop := Nat.le_of_not_lt hgt
    have hpos : 0 < dyadicScale a := dyadicScale_pos (by omega)
    rw [dyadicCoverAux_step ha hle]
    set next := a + dyadicScale a
    by_cases hstop : next ≤ stop
    · have hne_next := dyadicCoverAux_ne_nil (a := next) (by omega) hstop
      rw [min_eq_left (by omega), List.dropLast_cons_of_ne_nil hne_next]
      by_cases h2 : next + dyadicScale next ≤ stop
      · have hne2 : dyadicCoverAux (next + dyadicScale next) stop ≠ [] :=
          dyadicCoverAux_ne_nil (by omega) h2
        have hpos2 : 0 < dyadicScale next := dyadicScale_pos (by omega)
        have hdrop : (dyadicCoverAux next stop).dropLast =
            (next, next + dyadicScale next - 1) ::
              (dyadicCoverAux (next + dyadicScale next) stop).dropLast := by
          rw [dyadicCoverAux_step (by omega) hstop, min_eq_left (by omega),
            List.dropLast_cons_of_ne_nil hne2]
        rw [List.map_cons, List.isChain_cons]
        refine ⟨fun v hv ↦ ?_, dyadicCoverAux_dropLast_chain (a := next) (by omega)⟩
        rw [hdrop, List.map_cons, List.head?_cons, Option.mem_some_iff] at hv
        rw [← hv, Nat.card_Icc, Nat.card_Icc,
          show next - 1 + 1 - a = dyadicScale a by omega,
          show next + dyadicScale next - 1 + 1 - next = dyadicScale next by omega]
        exact two_mul_dyadicScale_le ha
      · have hdrop_nil : (dyadicCoverAux next stop).dropLast = [] := by
          rw [dyadicCoverAux_step (by omega) hstop,
            dyadicCoverAux_of_gt (Nat.lt_of_not_le h2)]
          simp
        rw [hdrop_nil]; simp
    · rw [dyadicCoverAux_of_gt (Nat.lt_of_not_le hstop)]; simp
termination_by stop + 1 - a
decreasing_by omega

private lemma sqrt_two_add_one_step {s u : ℝ} (hs : 0 ≤ s) (hsu : s ≤ u) :
    (Real.sqrt 2 + 1) * Real.sqrt s + Real.sqrt u ≤ (Real.sqrt 2 + 1) * Real.sqrt (s + u) := by
  refine le_of_sq_le_sq ?_ (by positivity)
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt zero_le_two
  have hsqs : Real.sqrt s ^ 2 = s := Real.sq_sqrt hs
  have hsqu : Real.sqrt u ^ 2 = u := Real.sq_sqrt (hs.trans hsu)
  have hsqsu : Real.sqrt (s + u) ^ 2 = s + u := Real.sq_sqrt (by linarith)
  have hcross : Real.sqrt s * Real.sqrt u ≤ u :=
    (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hsu) (Real.sqrt_nonneg _)).trans_eq
      (by rw [← sq, hsqu])
  nlinarith [Real.sqrt_nonneg 2]

private lemma doubling_list_sum_sqrt_le (xs : List ℕ)
    (hchain : xs.IsChain (fun u v ↦ 2 * u ≤ v)) :
    (xs.map fun l : ℕ ↦ Real.sqrt (l : ℝ)).sum ≤ (Real.sqrt 2 + 1) * Real.sqrt (xs.sum : ℝ) ∧
      ∀ hne : xs ≠ [], xs.sum ≤ 2 * xs.getLast hne := by
  induction xs using List.reverseRecOn with
  | nil => simp
  | append_singleton ys u ih =>
    obtain ⟨ih_sqrt, ih_sum⟩ := ih hchain.left_of_append
    have hys_le_u : ys.sum ≤ u := by
      by_cases hys : ys = []
      · subst hys; simp
      · have hlast := ih_sum hys
        have hrel := hchain.rel_getLast_head_of_append (by simp [hys]) (by simp)
        simp at hrel; omega
    refine ⟨?_, fun _ ↦ ?_⟩
    · simp only [List.map_append, List.map_cons, List.map_nil, List.sum_append, List.sum_cons,
        List.sum_nil, add_zero, Nat.cast_add]
      exact (add_le_add_left ih_sqrt _).trans
        (sqrt_two_add_one_step (Nat.cast_nonneg _) (Nat.cast_le.mpr hys_le_u))
    · simp only [List.sum_append, List.sum_cons, List.sum_nil, add_zero,
        List.getLast_append_singleton]
      omega

/-- **Cauchy–Schwarz dyadic cover bound (`proofs.tex:14`)**:
for any `τ ≥ 1` and `k ≥ 1`, `∑_{J ∈ dyadicCover τ k} √|J| ≤ √(4 + 2 √2) * √k`. -/
theorem dyadicCover_sum_sqrt_card_le {τ k : ℕ} (hτ : 1 ≤ τ) (hk : 1 ≤ k) :
    ((dyadicCover τ k).map fun p ↦ Real.sqrt ((Finset.Icc p.1 p.2).card : ℝ)).sum ≤
      Real.sqrt (4 + 2 * Real.sqrt 2) * Real.sqrt (k : ℝ) := by
  rw [dyadicCover_eq hτ hk]
  have hne : dyadicCoverAux τ (τ + k - 1) ≠ [] := dyadicCoverAux_ne_nil hτ (by omega)
  set L := dyadicCoverAux τ (τ + k - 1)
  have hsplit : L = L.dropLast ++ [L.getLast hne] := (List.dropLast_append_getLast hne).symm
  let len : ℕ × ℕ → ℕ := fun p ↦ (Finset.Icc p.1 p.2).card
  let x : ℕ := (L.dropLast.map len).sum
  let y : ℕ := len (L.getLast hne)
  have hxy : x + y = k := by
    have hcard := dyadicCover_sum_card hτ hk
    rw [dyadicCover_eq hτ hk] at hcard
    change (L.map len).sum = k at hcard
    rw [hsplit, List.map_append, List.sum_append, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, add_zero] at hcard
    exact hcard
  have hdoub : ((L.dropLast.map len).map fun l : ℕ ↦ Real.sqrt (l : ℝ)).sum ≤
      (Real.sqrt 2 + 1) * Real.sqrt (x : ℝ) :=
    (doubling_list_sum_sqrt_le (L.dropLast.map len) (dyadicCoverAux_dropLast_chain hτ)).1
  have hsum_eq : (L.map fun p ↦ Real.sqrt ((len p : ℕ) : ℝ)).sum =
      ((L.dropLast.map len).map fun l : ℕ ↦ Real.sqrt (l : ℝ)).sum + Real.sqrt (y : ℝ) := by
    conv_lhs => rw [hsplit]
    simp [List.map_map, Function.comp_def, y]
  rw [show ((dyadicCoverAux τ (τ + k - 1)).map fun p ↦
      Real.sqrt ((Finset.Icc p.1 p.2).card : ℝ)).sum =
      (L.map fun p ↦ Real.sqrt ((len p : ℕ) : ℝ)).sum from rfl, hsum_eq]
  have hA : (Real.sqrt 2 + 1) * Real.sqrt (x : ℝ) + Real.sqrt (y : ℝ) ≤
      Real.sqrt (4 + 2 * Real.sqrt 2) * Real.sqrt (k : ℝ) := by
    refine le_of_sq_le_sq ?_ (by positivity)
    have h1 : Real.sqrt (4 + 2 * Real.sqrt 2) ^ 2 = 4 + 2 * Real.sqrt 2 :=
      Real.sq_sqrt (by positivity)
    have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt zero_le_two
    have h3 : Real.sqrt (x : ℝ) ^ 2 = x := Real.sq_sqrt (Nat.cast_nonneg _)
    have h4 : Real.sqrt (y : ℝ) ^ 2 = y := Real.sq_sqrt (Nat.cast_nonneg _)
    have h5 : Real.sqrt (k : ℝ) ^ 2 = k := Real.sq_sqrt (Nat.cast_nonneg _)
    have hxy_r : (x : ℝ) + (y : ℝ) = (k : ℝ) := by exact_mod_cast hxy
    have hdiff : ((Real.sqrt 2 + 1) * Real.sqrt (y : ℝ) - Real.sqrt (x : ℝ)) ^ 2 ≥ 0 := sq_nonneg _
    rw [mul_pow, h1, h5]
    nlinarith
  exact (add_le_add_left hdoub (Real.sqrt (y : ℝ))).trans hA

/-- Equivalence of `√(1 + (√2 + 1)^2)` and `√(4 + 2 √2)`. -/
theorem sqrt_one_add_sq_sqrt_two_add_one :
    Real.sqrt (1 + (Real.sqrt 2 + 1) ^ 2) = Real.sqrt (4 + 2 * Real.sqrt 2) := by
  congr 1; nlinarith [Real.sq_sqrt zero_le_two]

end DyadicCover

end

end Papers.arxiv_2302_07869
