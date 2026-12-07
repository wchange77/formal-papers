module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Boris Faleichik, Andrew Moisa, "Explicit
   Runge-Kutta-Chebyshev methods of second order with monotonic stability polynomial",
   arXiv:2504.00323, https://arxiv.org/abs/2504.00323. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2504_00323.Parameters

import PaperLib.Analysis.OrthogonalPolynomials.ChebyshevDeriv
import PaperLib.Analysis.SpecialFunctions.ChebyshevIntegral
import Mathlib.Analysis.SpecialFunctions.Arcosh
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic

/-!
# Stage Abscissas and Closed-Form Parameters for Monotonic RKC Methods

This module formalizes the stage abscissas `c_j` of the `s`-stage second-order monotonic
Runge–Kutta–Chebyshev methods, their closed-form representation `c_j = w_1 b_j T_j'(w₀)` and
strict monotonicity `0 = c_0 < c_1 < ... < c_{s-1} = 1`, together with the exact symbolic
closed-form parameters for `s = 3` (`arXiv:2504.00323v1`, Sections 2–3).

## Main declarations

* Stage abscissas and strict ordering:
  `Papers.«arxiv-2504.00323».monotonicNode`,
  `Papers.«arxiv-2504.00323».monotonicNode_eq_closed`,
  `Papers.«arxiv-2504.00323».monotonicNode_pred_eq_one`,
  `Papers.«arxiv-2504.00323».monotonicNode_strictMono`,
  `Papers.«arxiv-2504.00323».monotonicNode_nonneg`,
  `Papers.«arxiv-2504.00323».monotonicNode_lt_one_of_le`,
  `Papers.«arxiv-2504.00323».monotonicNode_le_one_of_lt`.
* Exact `s = 3` closed-form parameters and decimal interval bounds:
  `Papers.«arxiv-2504.00323».monotonicW0_three`,
  `Papers.«arxiv-2504.00323».monotonicBCoeff_three_two`,
  `Papers.«arxiv-2504.00323».monotonicW1_three`,
  `Papers.«arxiv-2504.00323».monotonicRho_three`,
  `Papers.«arxiv-2504.00323».monotonicRho_three_bounds`,
  `Papers.«arxiv-2504.00323».monotonicGamma_three`,
  `Papers.«arxiv-2504.00323».monotonicDelta_three`.

## Source correspondence

* `Monotonic-RK.tex` (`arXiv:2504.00323v1`, Sections 2–3):
  - `\label{cj_1}` and displays on lines 267, 277, 280 (`c_j`): `monotonicNode`,
    `monotonicNode_eq_closed`, `monotonicNode_pred_eq_one`, `monotonicNode_strictMono`,
    `monotonicNode_nonneg`, `monotonicNode_lt_one_of_le`, `monotonicNode_le_one_of_lt`.
  - `\label{table1}`, row `s = 3`, line 307: `monotonicW0_three`, `monotonicBCoeff_three_two`,
    `monotonicW1_three`, `monotonicRho_three`, `monotonicRho_three_bounds`,
    `monotonicGamma_three`, `monotonicDelta_three`.
-/

@[expose] public section

open scoped Polynomial

namespace Papers.arxiv_2504_00323

/-! ### Section 1: Stage Abscissas `c_j` & Strict Monotonicity -/

section StageAbscissas

private lemma sinh_mul_eval_derivative_T_cosh (n : ℕ) (θ : ℝ) :
    Real.sinh θ * (Polynomial.Chebyshev.T ℝ n).derivative.eval (Real.cosh θ) =
      (n : ℝ) * Real.sinh ((n : ℝ) * θ) := by
  have hU := Polynomial.Chebyshev.U_real_cosh θ ((n : ℤ) - 1)
  rw [Polynomial.Chebyshev.T_derivative_eq_U]
  simp only [Polynomial.eval_mul, Int.cast_natCast, Polynomial.eval_natCast]
  calc
    Real.sinh θ * ((n : ℝ) * (Polynomial.Chebyshev.U ℝ ((n : ℤ) - 1)).eval (Real.cosh θ))
      = (n : ℝ) * ((Polynomial.Chebyshev.U ℝ ((n : ℤ) - 1)).eval (Real.cosh θ) * Real.sinh θ) := by
          ring
    _ = (n : ℝ) * Real.sinh ((((n : ℤ) - 1 + 1 : ℤ) : ℝ) * θ) := by
          rw [hU]
          push_cast
          rfl
    _ = (n : ℝ) * Real.sinh ((n : ℝ) * θ) := by
          congr 2
          push_cast
          ring

/-- Stage abscissas `c_j` of the `s`-stage second-order monotonic Runge–Kutta–Chebyshev scheme,
defined by the three-term recurrence `c_0 = 0`, `c_1 = w_1 b_1`, and
`c_{j+2} = μ_{j+2} c_{j+1} + ν_{j+2} c_j + \tilde μ_{j+2} (1 - b_{j+1})`. -/
noncomputable def monotonicNode (s : ℕ) : ℕ → ℝ
  | 0 => 0
  | 1 => monotonicW1 s * monotonicBCoeff s 1
  | j + 2 =>
      monotonicMu s (j + 2) * monotonicNode s (j + 1) +
        monotonicNu s (j + 2) * monotonicNode s j +
        monotonicTildeMu s (j + 2) * (1 - monotonicBCoeff s (j + 1))

/-- Initial stage abscissa `c_0 = 0`. -/
@[simp, grind =]
theorem monotonicNode_zero (s : ℕ) : monotonicNode s 0 = 0 :=
  rfl

/-- First internal stage abscissa `c_1 = w_1 b_1`. -/
@[simp, grind =]
theorem monotonicNode_one (s : ℕ) :
    monotonicNode s 1 = monotonicW1 s * monotonicBCoeff s 1 :=
  rfl

/-- Three-term recurrence relation for the stage abscissa `monotonicNode s (j + 2)`. -/
theorem monotonicNode_add_two (s j : ℕ) :
    monotonicNode s (j + 2) =
      monotonicMu s (j + 2) * monotonicNode s (j + 1) +
        monotonicNu s (j + 2) * monotonicNode s j +
        monotonicTildeMu s (j + 2) * (1 - monotonicBCoeff s (j + 1)) :=
  rfl

/-- Closed-form Chebyshev derivative representation `c_j = w_1 b_j T_j'(w₀)` for all `j : ℕ` when
`s ≥ 3`. -/
theorem monotonicNode_eq_closed {s : ℕ} (hs : 3 ≤ s) (j : ℕ) :
    monotonicNode s j =
      monotonicW1 s * monotonicBCoeff s j *
        (Polynomial.Chebyshev.T ℝ j).derivative.eval (monotonicW0 s) := by
  induction j using Nat.twoStepInduction with
  | zero => simp
  | one => simp
  | more j ih0 ih1 =>
    rw [monotonicNode_add_two, ih0, ih1, monotonicMu_def, monotonicNu_def,
      monotonicTildeMu_def, one_sub_monotonicBCoeff hs (j + 1)]
    simp only [Nat.add_sub_cancel]
    rw [show j + 2 - 1 = j + 1 by omega]
    have hbj : monotonicBCoeff s j ≠ 0 := monotonicBCoeff_ne_zero hs j
    have hbj1 : monotonicBCoeff s (j + 1) ≠ 0 := monotonicBCoeff_ne_zero hs (j + 1)
    have hderiv_rec :=
      congrArg (Polynomial.eval (monotonicW0 s))
        (Polynomial.Chebyshev.iterate_derivative_T_add_two (R := ℝ) (j : ℤ) 0)
    simp only [zero_add, Function.iterate_one, Nat.cast_zero, Function.iterate_zero, id_eq,
      Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_ofNat,
      Polynomial.eval_X, mul_one] at hderiv_rec
    rw [show ((j + 2 : ℕ) : ℤ) = (j : ℤ) + 2 by push_cast; ring,
      show ((j + 1 : ℕ) : ℤ) = (j : ℤ) + 1 by push_cast; ring, hderiv_rec]
    field_simp [hbj, hbj1]
    ring

/-- Penultimate stage abscissa identity `c_{s-1} = 1` for `s ≥ 3`. -/
theorem monotonicNode_pred_eq_one {s : ℕ} (hs : 3 ≤ s) :
    monotonicNode s (s - 1) = 1 := by
  rw [monotonicNode_eq_closed hs (s - 1), mul_comm (monotonicW1 s) (monotonicBCoeff s (s - 1))]
  exact monotonicBCoeff_mul_monotonicW1_mul_deriv hs

/-- For `s ≥ 3`, the stage abscissa sequence `j ↦ monotonicNode s j` is strictly increasing. -/
theorem monotonicNode_strictMono {s : ℕ} (hs : 3 ≤ s) :
    StrictMono (monotonicNode s) := by
  refine strictMono_nat_of_lt_succ fun k ↦ ?_
  let w₀ : ℝ := monotonicW0 s
  have hw₀ : 1 < w₀ := monotonicW0_gt_one hs
  let θ : ℝ := Real.arcosh w₀
  have hθ : 0 < θ := Real.arcosh_pos hw₀
  have hsh : 0 < Real.sinh θ := Real.sinh_pos_iff.mpr hθ
  have hw₀_eq : Real.cosh θ = w₀ := Real.cosh_arcosh hw₀.le
  have hw1_pos : 0 < monotonicW1 s := monotonicW1_pos hs
  have hexpr : ∀ m : ℕ,
      Real.sinh θ * monotonicNode s m =
        monotonicW1 s * (((m : ℝ) * Real.sinh ((m : ℝ) * θ)) / (1 + Real.cosh ((m : ℝ) * θ))) := by
    intro m
    rw [monotonicNode_eq_closed hs m, monotonicBCoeff_def]
    change Real.sinh θ *
        (monotonicW1 s * (1 / (1 + (Polynomial.Chebyshev.T ℝ m).eval w₀)) *
          (Polynomial.Chebyshev.T ℝ m).derivative.eval w₀) = _
    rw [← hw₀_eq]
    have hd := sinh_mul_eval_derivative_T_cosh m θ
    have hT : (Polynomial.Chebyshev.T ℝ m).eval (Real.cosh θ) = Real.cosh ((m : ℝ) * θ) := by
      simp
    rw [hT]
    calc
      Real.sinh θ *
          (monotonicW1 s * (1 / (1 + Real.cosh ((m : ℝ) * θ))) *
            (Polynomial.Chebyshev.T ℝ m).derivative.eval (Real.cosh θ))
        = monotonicW1 s *
            ((Real.sinh θ * (Polynomial.Chebyshev.T ℝ m).derivative.eval (Real.cosh θ)) /
              (1 + Real.cosh ((m : ℝ) * θ))) := by ring
      _ = monotonicW1 s *
            (((m : ℝ) * Real.sinh ((m : ℝ) * θ)) / (1 + Real.cosh ((m : ℝ) * θ))) := by rw [hd]
  suffices hlt : Real.sinh θ * monotonicNode s k < Real.sinh θ * monotonicNode s (k + 1) by
    exact lt_of_mul_lt_mul_left hlt hsh.le
  rw [hexpr k, hexpr (k + 1)]
  refine mul_lt_mul_of_pos_left ?_ hw1_pos
  have hd_k : 0 < 1 + Real.cosh ((k : ℝ) * θ) := by
    linarith [Real.one_le_cosh ((k : ℝ) * θ)]
  have hd_k1 : 0 < 1 + Real.cosh (((k + 1 : ℕ) : ℝ) * θ) := by
    linarith [Real.one_le_cosh (((k + 1 : ℕ) : ℝ) * θ)]
  have hq_nonneg : 0 ≤ Real.sinh ((k : ℝ) * θ) / (1 + Real.cosh ((k : ℝ) * θ)) := by
    refine div_nonneg ?_ hd_k.le
    exact Real.sinh_nonneg_iff.mpr (by positivity)
  have hq_lt :
      Real.sinh ((k : ℝ) * θ) / (1 + Real.cosh ((k : ℝ) * θ)) <
        Real.sinh (((k + 1 : ℕ) : ℝ) * θ) / (1 + Real.cosh (((k + 1 : ℕ) : ℝ) * θ)) := by
    rw [div_lt_div_iff₀ hd_k hd_k1]
    have hsub_arg : (((k + 1 : ℕ) : ℝ) * θ) - (k : ℝ) * θ = θ := by
      push_cast
      ring
    have hsinh_sub := Real.sinh_sub (((k + 1 : ℕ) : ℝ) * θ) ((k : ℝ) * θ)
    rw [hsub_arg] at hsinh_sub
    have hsinh_mono : Real.sinh ((k : ℝ) * θ) < Real.sinh (((k + 1 : ℕ) : ℝ) * θ) :=
      Real.sinh_lt_sinh.mpr (by push_cast; linarith)
    linarith
  have hq1_pos :
      0 < Real.sinh (((k + 1 : ℕ) : ℝ) * θ) / (1 + Real.cosh (((k + 1 : ℕ) : ℝ) * θ)) :=
    lt_of_le_of_lt hq_nonneg hq_lt
  have hk_nonneg : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  calc
    (k : ℝ) * Real.sinh ((k : ℝ) * θ) / (1 + Real.cosh ((k : ℝ) * θ))
      = (k : ℝ) * (Real.sinh ((k : ℝ) * θ) / (1 + Real.cosh ((k : ℝ) * θ))) :=
          mul_div_assoc _ _ _
    _ ≤ (k : ℝ) *
          (Real.sinh (((k + 1 : ℕ) : ℝ) * θ) / (1 + Real.cosh (((k + 1 : ℕ) : ℝ) * θ))) :=
          mul_le_mul_of_nonneg_left hq_lt.le hk_nonneg
    _ < ((k + 1 : ℕ) : ℝ) *
          (Real.sinh (((k + 1 : ℕ) : ℝ) * θ) / (1 + Real.cosh (((k + 1 : ℕ) : ℝ) * θ))) := by
          refine mul_lt_mul_of_pos_right ?_ hq1_pos
          push_cast
          linarith
    _ = ((k + 1 : ℕ) : ℝ) * Real.sinh (((k + 1 : ℕ) : ℝ) * θ) /
          (1 + Real.cosh (((k + 1 : ℕ) : ℝ) * θ)) := (mul_div_assoc _ _ _).symm

/-- For `s ≥ 3`, every stage abscissa `c_j` is nonnegative. -/
theorem monotonicNode_nonneg {s : ℕ} (hs : 3 ≤ s) (j : ℕ) :
    0 ≤ monotonicNode s j := by
  simpa using (monotonicNode_strictMono hs).monotone (Nat.zero_le j)

/-- Interior stage abscissa ordering `c_{j-1} < c_j < c_{s-1} = 1` for `3 ≤ s` and
`1 ≤ j ≤ s - 2`. -/
theorem monotonicNode_lt_one_of_le {s j : ℕ} (hs : 3 ≤ s) (hj1 : 1 ≤ j) (hjs : j ≤ s - 2) :
    monotonicNode s (j - 1) < monotonicNode s j ∧
      monotonicNode s j < monotonicNode s (s - 1) ∧
      monotonicNode s (s - 1) = 1 :=
  ⟨monotonicNode_strictMono hs (by omega),
    monotonicNode_strictMono hs (by omega),
    monotonicNode_pred_eq_one hs⟩

/-- For `s ≥ 3` and `j < s`, the stage abscissa satisfies `c_j ≤ 1`. -/
theorem monotonicNode_le_one_of_lt {s j : ℕ} (hs : 3 ≤ s) (hjs : j < s) :
    monotonicNode s j ≤ 1 := by
  rw [← monotonicNode_pred_eq_one hs]
  exact (monotonicNode_strictMono hs).monotone (by omega)

end StageAbscissas

/-! ### Section 2: Exact `s = 3` Closed-Form Parameters -/

section ThreeStageClosedForm

private lemma two_rpow_one_third_cubed : (((2 : ℝ) ^ ((1 : ℝ) / 3)) ^ 3) = 2 := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
  norm_num

/-- Exact closed-form root `w₀ = 2^(1/3)` for the three-stage (`s = 3`) monotonic
Runge–Kutta–Chebyshev method. -/
theorem monotonicW0_three : monotonicW0 3 = (2 : ℝ) ^ ((1 : ℝ) / 3) := by
  symm
  set r : ℝ := (2 : ℝ) ^ ((1 : ℝ) / 3)
  have hr_gt : 1 < r := Real.one_lt_rpow (by norm_num) (by norm_num)
  have hr_pos : 0 < r := lt_trans zero_lt_one hr_gt
  have hr3 : r ^ 3 = 2 := two_rpow_one_third_cubed
  refine eq_monotonicW0_of_root (by decide) hr_gt ?_
  have hT3 : (Polynomial.Chebyshev.T ℝ 3).eval r = 4 * r ^ 3 - 3 * r := by
    have h := Polynomial.Chebyshev.T_add_two ℝ 1
    rw [show (1 : ℤ) + 2 = 3 by rfl, show (1 : ℤ) + 1 = 2 by rfl,
      Polynomial.Chebyshev.T_two, Polynomial.Chebyshev.T_one] at h
    have hev := congrArg (Polynomial.eval r) h
    simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow,
      Polynomial.eval_X, Polynomial.eval_ofNat, Polynomial.eval_one] at hev
    linarith
  have hT2 : (Polynomial.Chebyshev.T ℝ 2).eval r = 2 * r ^ 2 - 1 := by
    rw [Polynomial.Chebyshev.T_two]
    simp [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow,
      Polynomial.eval_X, Polynomial.eval_ofNat]
  have hdT2 : (Polynomial.Chebyshev.T ℝ 2).derivative.eval r = 4 * r := by
    rw [Polynomial.Chebyshev.derivative_T_two]
    simp
  rw [monotonicW0LHS_def, monotonicW0RHS_def]
  simp only [Nat.reduceSub, Nat.cast_ofNat, Nat.cast_one, Polynomial.Chebyshev.T_one,
    Polynomial.eval_X]
  rw [hT3, hT2, hdT2]
  field_simp [hr_pos.ne']
  linear_combination -8 * r * hr3

/-- Exact weight `b_2 = 2^(-5/3)` for the three-stage (`s = 3`) monotonic Runge–Kutta–Chebyshev
method. -/
theorem monotonicBCoeff_three_two : monotonicBCoeff 3 2 = (2 : ℝ) ^ (-(5 : ℝ) / 3) := by
  set r : ℝ := (2 : ℝ) ^ ((1 : ℝ) / 3)
  have hT2 : (Polynomial.Chebyshev.T ℝ 2).eval r = 2 * r ^ 2 - 1 := by
    rw [Polynomial.Chebyshev.T_two]
    simp [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow,
      Polynomial.eval_X, Polynomial.eval_ofNat]
  rw [monotonicBCoeff_def, monotonicW0_three]
  simp only [Nat.cast_ofNat]
  change 1 / (1 + (Polynomial.Chebyshev.T ℝ 2).eval r) = _
  rw [hT2, show 1 + (2 * r ^ 2 - 1) = 2 * r ^ 2 by ring]
  have h2r2 : 2 * r ^ 2 = (2 : ℝ) ^ ((5 : ℝ) / 3) := by
    calc
      2 * r ^ 2 = (2 : ℝ) ^ (1 : ℝ) * ((2 : ℝ) ^ ((1 : ℝ) / 3)) ^ (2 : ℕ) := by
        rw [Real.rpow_one]
      _ = (2 : ℝ) ^ (1 : ℝ) * (2 : ℝ) ^ ((1 : ℝ) / 3 * (2 : ℕ)) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
      _ = (2 : ℝ) ^ ((1 : ℝ) + (1 : ℝ) / 3 * (2 : ℕ)) := by
        rw [← Real.rpow_add (by norm_num)]
      _ = (2 : ℝ) ^ ((5 : ℝ) / 3) := by
        congr 1
        norm_num
  rw [h2r2, one_div, ← Real.rpow_neg (by norm_num)]
  congr 1
  ring

/-- Exact scaling parameter `w_1 = 2^(-2/3)` for the three-stage (`s = 3`) monotonic
Runge–Kutta–Chebyshev method. -/
theorem monotonicW1_three : monotonicW1 3 = (2 : ℝ) ^ (-(2 : ℝ) / 3) := by
  let r : ℝ := (2 : ℝ) ^ ((1 : ℝ) / 3)
  have hr_pos : 0 < r := Real.rpow_pos_of_pos (by norm_num) _
  have hT2 : (Polynomial.Chebyshev.T ℝ (2 : ℕ)).eval r = 2 * r ^ 2 - 1 := by
    rw [show ((2 : ℕ) : ℤ) = 2 by rfl, Polynomial.Chebyshev.T_two]
    simp [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow,
      Polynomial.eval_X, Polynomial.eval_ofNat]
  have hdT2 : (Polynomial.Chebyshev.T ℝ (2 : ℕ)).derivative.eval r = 4 * r := by
    rw [show ((2 : ℕ) : ℤ) = 2 by rfl, Polynomial.Chebyshev.derivative_T_two]
    simp
  rw [monotonicW1_def, monotonicW0_three]
  simp only [Nat.reduceSub]
  change (1 + (Polynomial.Chebyshev.T ℝ (2 : ℕ)).eval r) /
      (Polynomial.Chebyshev.T ℝ (2 : ℕ)).derivative.eval r = _
  rw [hT2, hdT2]
  have hsimp : (1 + (2 * r ^ 2 - 1)) / (4 * r) = r / 2 := by
    field_simp [hr_pos.ne']
    ring
  rw [hsimp]
  dsimp [r]
  nth_rw 2 [← Real.rpow_one 2]
  rw [← Real.rpow_sub (by norm_num)]
  congr 1
  ring

/-- Exact monotonicity interval length `ρ_3 = 2 + 4^(1/3)` for the three-stage (`s = 3`)
monotonic Runge–Kutta–Chebyshev method. -/
theorem monotonicRho_three : monotonicRho 3 = 2 + (4 : ℝ) ^ ((1 : ℝ) / 3) := by
  rw [monotonicRho_def, monotonicW0_three, monotonicW1_three]
  have hdiv :
      (1 + (2 : ℝ) ^ ((1 : ℝ) / 3)) / (2 : ℝ) ^ (-(2 : ℝ) / 3) =
        (1 + (2 : ℝ) ^ ((1 : ℝ) / 3)) * (2 : ℝ) ^ ((2 : ℝ) / 3) := by
    rw [div_eq_mul_inv, ← Real.rpow_neg (by norm_num)]
    congr 2
    ring
  rw [hdiv, add_mul, one_mul, ← Real.rpow_add (by norm_num)]
  have h1 : (1 : ℝ) / 3 + (2 : ℝ) / 3 = 1 := by ring
  have h4 : (4 : ℝ) ^ ((1 : ℝ) / 3) = (2 : ℝ) ^ ((2 : ℝ) / 3) := by
    rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
    congr 1
    ring
  rw [h1, Real.rpow_one, h4]
  ring

/-- Certified decimal enclosure `3.587401 < ρ_3 < 3.587402` for the three-stage monotonicity
interval length. -/
theorem monotonicRho_three_bounds :
    (3.587401 : ℝ) < monotonicRho 3 ∧ monotonicRho 3 < 3.587402 := by
  rw [monotonicRho_three]
  let q : ℝ := (4 : ℝ) ^ ((1 : ℝ) / 3)
  have hq_nonneg : 0 ≤ q := Real.rpow_nonneg (by norm_num) _
  have hq3 : q ^ 3 = 4 := by
    dsimp [q]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    norm_num
  have hlo : (1.587401 : ℝ) < q := by
    by_contra! hle
    have hp : q ^ 3 ≤ (1.587401 : ℝ) ^ 3 := pow_le_pow_left₀ hq_nonneg hle 3
    rw [hq3] at hp
    norm_num at hp
  have hhi : q < 1.587402 := by
    by_contra! hge
    have hp : (1.587402 : ℝ) ^ 3 ≤ q ^ 3 := pow_le_pow_left₀ (by norm_num) hge 3
    rw [hq3] at hp
    norm_num at hp
  change (3.587401 : ℝ) < 2 + q ∧ 2 + q < 3.587402
  exact ⟨by linarith, by linarith⟩

/-- Exact leading Chebyshev coefficient `γ_3 = 1 / 12` for the three-stage (`s = 3`) monotonic
Runge–Kutta–Chebyshev method. -/
theorem monotonicGamma_three : monotonicGamma 3 = 1 / 12 := by
  rw [monotonicGamma_def]
  simp only [Nat.reduceSub, Nat.cast_ofNat]
  rw [monotonicBCoeff_three_two, monotonicW1_three]
  have hw_pos : 0 < (2 : ℝ) ^ (-(2 : ℝ) / 3) := Real.rpow_pos_of_pos (by norm_num) _
  have hb_eq :
      (2 : ℝ) ^ (-(5 : ℝ) / 3) = (1 / 2 : ℝ) * (2 : ℝ) ^ (-(2 : ℝ) / 3) := by
    rw [show (1 / 2 : ℝ) = (2 : ℝ) ^ (-1 : ℝ) by norm_num, ← Real.rpow_add (by norm_num)]
    congr 1
    ring
  rw [hb_eq]
  field_simp [hw_pos.ne']
  ring

/-- Exact subleading Chebyshev coefficient `δ_3 = -1 / 4` for the three-stage (`s = 3`) monotonic
Runge–Kutta–Chebyshev method. -/
theorem monotonicDelta_three : monotonicDelta 3 = -1 / 4 := by
  rw [monotonicDelta_def]
  simp only [Nat.reduceSub, Nat.cast_ofNat]
  rw [monotonicBCoeff_three_two, monotonicW1_three]
  have hw_pos : 0 < (2 : ℝ) ^ (-(2 : ℝ) / 3) := Real.rpow_pos_of_pos (by norm_num) _
  have hb_eq :
      (2 : ℝ) ^ (-(5 : ℝ) / 3) = (1 / 2 : ℝ) * (2 : ℝ) ^ (-(2 : ℝ) / 3) := by
    rw [show (1 / 2 : ℝ) = (2 : ℝ) ^ (-1 : ℝ) by norm_num, ← Real.rpow_add (by norm_num)]
    congr 1
    ring
  rw [hb_eq]
  field_simp [hw_pos.ne']
  ring

end ThreeStageClosedForm

end Papers.arxiv_2504_00323
