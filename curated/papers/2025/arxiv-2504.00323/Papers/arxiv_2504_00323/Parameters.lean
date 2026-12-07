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

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.RingTheory.Polynomial.Chebyshev

import PaperLib.Analysis.OrthogonalPolynomials.ChebyshevDeriv
import PaperLib.Analysis.SpecialFunctions.ChebyshevIntegral
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Polynomial.Basic
import Mathlib.Analysis.SpecialFunctions.Arcosh
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic

/-!
# Parameters of Second-Order Monotonic Runge–Kutta–Chebyshev Methods

This module formalizes the exterior Chebyshev positivity and curvature bounds, the parameter root
equation and unique exterior root `w₀ > 1`, and the damped Chebyshev weights, interval lengths,
and three-term recurrence coefficients for the second-order explicit Runge–Kutta–Chebyshev
methods with monotonic stability polynomial of Faleichik and Moisa (`arXiv:2504.00323v1`,
Section 2).

## Main declarations

* Chebyshev exterior positivity, monotonicity, and curvature bounds:
  `Papers.«arxiv-2504.00323».one_lt_eval_chebyshev_T`,
  `Papers.«arxiv-2504.00323».chebyshev_T_lt_of_mem_Ico`,
  `Papers.«arxiv-2504.00323».nonneg_one_add_eval_chebyshev_T`,
  `Papers.«arxiv-2504.00323».pos_one_add_eval_chebyshev_T`,
  `Papers.«arxiv-2504.00323».pos_eval_derivative_chebyshev_T`,
  `Papers.«arxiv-2504.00323».pos_eval_iterate_derivative_two_chebyshev_T`,
  `Papers.«arxiv-2504.00323».mul_eval_iterate_derivative_two_chebyshev_T_lt_sq`.
* Parameter root equation and unique root `w₀ > 1` (`3 ≤ s`):
  `Papers.«arxiv-2504.00323».monotonicW0LHS`, `Papers.«arxiv-2504.00323».monotonicW0RHS`,
  `Papers.«arxiv-2504.00323».existsUnique_monotonicW0`, `Papers.«arxiv-2504.00323».monotonicW0`,
  `Papers.«arxiv-2504.00323».monotonicW0_gt_one`, `Papers.«arxiv-2504.00323».monotonicW0_pos`,
  `Papers.«arxiv-2504.00323».monotonicW0_spec`, `Papers.«arxiv-2504.00323».eq_monotonicW0_of_root`.
* Damped Chebyshev weights, monotonicity interval length, and recurrence coefficients:
  `Papers.«arxiv-2504.00323».monotonicBCoeff`, `Papers.«arxiv-2504.00323».monotonicW1`,
  `Papers.«arxiv-2504.00323».monotonicRho`, `Papers.«arxiv-2504.00323».monotonicAlpha`,
  `Papers.«arxiv-2504.00323».monotonicGamma`, `Papers.«arxiv-2504.00323».monotonicDelta`,
  `Papers.«arxiv-2504.00323».monotonicAlpha_eq_one_sub`,
  `Papers.«arxiv-2504.00323».monotonicMu`, `Papers.«arxiv-2504.00323».monotonicNu`,
  `Papers.«arxiv-2504.00323».monotonicTildeMu`.

## Source correspondence

* `Monotonic-RK.tex` (`arXiv:2504.00323v1`, Section 2):
  - Display (4), line 190 (`b_s`): `monotonicBCoeff`, `monotonicBCoeff_pos`,
    `monotonicBCoeff_mul_one_add`, `one_sub_monotonicBCoeff`.
  - Display (5), line 194 (`\rho_s`): `monotonicRho`, `monotonicRho_pos`,
    `monotonicW0_sub_monotonicW1_mul_monotonicRho`.
  - `\label{o2cond}`, line 198 (`w_1`): `monotonicW1`, `monotonicW1_eq_inv_mul`,
    `monotonicW1_pos`, `monotonicBCoeff_mul_monotonicW1_mul_deriv`.
  - `\label{agd}`, lines 214–216 (`\alpha_s, \gamma_s, \delta_s`): `monotonicAlpha`,
    `monotonicGamma`, `monotonicDelta`, `monotonicGamma_pos`, `monotonicDelta_neg`.
  - `\label{o0cond}`, line 220: `monotonicAlpha_eq_one_sub`.
  - `\label{w0}`, line 229: `monotonicW0LHS`, `monotonicW0RHS`, `existsUnique_monotonicW0`,
    `monotonicW0`, `monotonicW0_gt_one`, `monotonicW0_spec`, `eq_monotonicW0_of_root`.
  - `\label{munu}`, line 254 (`\mu_j, \nu_j, \tilde\mu_j`): `monotonicMu`, `monotonicNu`,
    `monotonicTildeMu`.
-/

@[expose] public section

open scoped Polynomial

namespace Papers.arxiv_2504_00323

/-! ### Section 1: Chebyshev Exterior Positivity & Curvature Inequality (`1 < w`) -/

section ChebyshevExterior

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

private lemma sinh_cubed_mul_eval_iterate_derivative_two_T_cosh (n : ℕ) (θ : ℝ) :
    Real.sinh θ ^ 3 * (Polynomial.derivative^[2] (Polynomial.Chebyshev.T ℝ n)).eval (Real.cosh θ) =
      (n : ℝ) ^ 2 * Real.sinh θ * Real.cosh ((n : ℝ) * θ) -
        (n : ℝ) * Real.cosh θ * Real.sinh ((n : ℝ) * θ) := by
  have hode :=
    Polynomial.Chebyshev.one_sub_X_sq_mul_iterate_derivative_T_eval (R := ℝ) (n : ℤ) 0
      (Real.cosh θ)
  simp only [Nat.cast_zero, mul_zero, zero_add, one_mul, Function.iterate_one, zero_pow
    (by decide : 2 ≠ 0), sub_zero, Function.iterate_zero, id_eq, Int.cast_natCast,
    Polynomial.Chebyshev.T_real_cosh] at hode
  have hcs : 1 - Real.cosh θ ^ 2 = -Real.sinh θ ^ 2 := by
    linarith [Real.cosh_sq_sub_sinh_sq θ]
  rw [hcs] at hode
  have hmul := congrArg (fun x : ℝ ↦ -Real.sinh θ * x) hode
  have hd1 := sinh_mul_eval_derivative_T_cosh n θ
  linear_combination hmul - Real.cosh θ * hd1

private lemma nat_mul_sinh_lt_sinh_nat_mul {n : ℕ} (hn : 2 ≤ n) {θ : ℝ} (hθ : 0 < θ) :
    (n : ℝ) * Real.sinh θ < Real.sinh ((n : ℝ) * θ) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  clear hn
  have hsh : 0 < Real.sinh θ := Real.sinh_pos_iff.mpr hθ
  have hch : 1 < Real.cosh θ := Real.one_lt_cosh.mpr hθ.ne'
  induction m with
  | zero =>
    simp only [zero_add, Nat.cast_ofNat]
    rw [Real.sinh_two_mul]
    nlinarith
  | succ m ih =>
    have hk_pos : 0 < ((m + 2 : ℕ) : ℝ) * θ := by positivity
    have hchk : 1 < Real.cosh (((m + 2 : ℕ) : ℝ) * θ) := Real.one_lt_cosh.mpr hk_pos.ne'
    have hshk : 0 < Real.sinh (((m + 2 : ℕ) : ℝ) * θ) := Real.sinh_pos_iff.mpr hk_pos
    have hstep : (((m + 1 + 2 : ℕ) : ℝ) * θ) = ((m + 2 : ℕ) : ℝ) * θ + θ := by
      push_cast
      ring
    rw [hstep, Real.sinh_add]
    have hcast : ((m + 1 + 2 : ℕ) : ℝ) = ((m + 2 : ℕ) : ℝ) + 1 := by push_cast; ring
    rw [hcast]
    nlinarith

private lemma sinh_cosh_aux_pos {n : ℕ} (hn : 2 ≤ n) {θ : ℝ} (hθ : 0 < θ) :
    0 < (n : ℝ) * Real.sinh θ * Real.cosh ((n : ℝ) * θ) -
      Real.cosh θ * Real.sinh ((n : ℝ) * θ) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  clear hn
  have hsh : 0 < Real.sinh θ := Real.sinh_pos_iff.mpr hθ
  have hch : 0 < Real.cosh θ := Real.cosh_pos θ
  induction m with
  | zero =>
    simp only [zero_add, Nat.cast_ofNat]
    rw [Real.cosh_two_mul, Real.sinh_two_mul]
    have hident :
        2 * Real.sinh θ * (Real.cosh θ ^ 2 + Real.sinh θ ^ 2) -
          Real.cosh θ * (2 * Real.sinh θ * Real.cosh θ) = 2 * Real.sinh θ ^ 3 := by
      ring
    rw [hident]
    positivity
  | succ m ih =>
    have hk_pos : 0 < ((m + 2 : ℕ) : ℝ) * θ := by positivity
    have hshk : 0 < Real.sinh (((m + 2 : ℕ) : ℝ) * θ) := Real.sinh_pos_iff.mpr hk_pos
    have hstep : (((m + 1 + 2 : ℕ) : ℝ) * θ) = ((m + 2 : ℕ) : ℝ) * θ + θ := by
      push_cast
      ring
    have hcast : ((m + 1 + 2 : ℕ) : ℝ) = ((m + 2 : ℕ) : ℝ) + 1 := by push_cast; ring
    rw [hstep, Real.cosh_add, Real.sinh_add, hcast]
    have hrec :
        (((m + 2 : ℕ) : ℝ) + 1) * Real.sinh θ *
            (Real.cosh (((m + 2 : ℕ) : ℝ) * θ) * Real.cosh θ +
              Real.sinh (((m + 2 : ℕ) : ℝ) * θ) * Real.sinh θ) -
          Real.cosh θ *
            (Real.sinh (((m + 2 : ℕ) : ℝ) * θ) * Real.cosh θ +
              Real.cosh (((m + 2 : ℕ) : ℝ) * θ) * Real.sinh θ) =
        Real.cosh θ *
            (((m + 2 : ℕ) : ℝ) * Real.sinh θ * Real.cosh (((m + 2 : ℕ) : ℝ) * θ) -
              Real.cosh θ * Real.sinh (((m + 2 : ℕ) : ℝ) * θ)) +
          (((m + 2 : ℕ) : ℝ) + 1) * Real.sinh θ ^ 2 * Real.sinh (((m + 2 : ℕ) : ℝ) * θ) := by
      ring
    rw [hrec]
    positivity

/-- For `n ≥ 1` and `w > 1`, the Chebyshev polynomial `T_n(w)` strictly exceeds `1`. -/
theorem one_lt_eval_chebyshev_T {n : ℕ} (hn : 1 ≤ n) {w : ℝ} (hw : 1 < w) :
    1 < (Polynomial.Chebyshev.T ℝ n).eval w := by
  have hθ : 0 < Real.arcosh w := Real.arcosh_pos hw
  rw [← Real.cosh_arcosh hw.le, Polynomial.Chebyshev.T_real_cosh]
  refine Real.one_lt_cosh.mpr ?_
  have hn' : (0 : ℝ) < (n : ℤ) := by exact_mod_cast hn
  positivity

/-- For `n ≥ 1`, `w > 1`, and `x ∈ [-1, w)`, `T_n(x) < T_n(w)`. -/
theorem chebyshev_T_lt_of_mem_Ico {n : ℕ} (hn : 1 ≤ n) {x w : ℝ} (hw : 1 < w) (hx1 : -1 ≤ x)
    (hxw : x < w) :
    (Polynomial.Chebyshev.T ℝ n).eval x < (Polynomial.Chebyshev.T ℝ n).eval w := by
  rcases le_or_gt x 1 with hx_le | hx_gt
  · rw [← Real.cos_arccos hx1 hx_le, Polynomial.Chebyshev.T_real_cos]
    exact lt_of_le_of_lt (Real.cos_le_one _) (one_lt_eval_chebyshev_T hn hw)
  · rw [← Real.cosh_arcosh hx_gt.le, ← Real.cosh_arcosh hw.le,
      Polynomial.Chebyshev.T_real_cosh, Polynomial.Chebyshev.T_real_cosh]
    refine Real.cosh_lt_cosh.mpr ?_
    have harc : Real.arcosh x < Real.arcosh w :=
      (Real.arcosh_lt_arcosh (lt_trans zero_lt_one hx_gt) (lt_trans zero_lt_one hw)).mpr hxw
    have harc_pos : 0 < Real.arcosh x := Real.arcosh_pos hx_gt
    have hn' : (0 : ℝ) < (n : ℤ) := by exact_mod_cast hn
    rw [abs_of_pos (mul_pos hn' harc_pos), abs_of_pos (mul_pos hn' (lt_trans harc_pos harc))]
    exact mul_lt_mul_of_pos_left harc hn'

/-- For every `n : ℕ` and `w ≥ -1`, `1 + T_n(w)` is nonnegative. -/
theorem nonneg_one_add_eval_chebyshev_T (n : ℕ) {w : ℝ} (hw : -1 ≤ w) :
    0 ≤ 1 + (Polynomial.Chebyshev.T ℝ n).eval w := by
  rcases le_or_gt w 1 with hw1 | hw1
  · rw [← Real.cos_arccos hw hw1, Polynomial.Chebyshev.T_real_cos]
    linarith [Real.neg_one_le_cos ((n : ℤ) * Real.arccos w)]
  · rw [← Real.cosh_arcosh hw1.le, Polynomial.Chebyshev.T_real_cosh]
    linarith [Real.one_le_cosh ((n : ℤ) * Real.arcosh w)]

/-- For every `n : ℕ` and `w ≥ 1`, `1 + T_n(w)` is strictly positive. -/
theorem pos_one_add_eval_chebyshev_T (n : ℕ) {w : ℝ} (hw : 1 ≤ w) :
    0 < 1 + (Polynomial.Chebyshev.T ℝ n).eval w := by
  rw [← Real.cosh_arcosh hw, Polynomial.Chebyshev.T_real_cosh]
  linarith [Real.one_le_cosh ((n : ℤ) * Real.arcosh w)]

/-- For `n ≥ 1` and `w > 1`, the first derivative `T_n'(w)` is strictly positive. -/
theorem pos_eval_derivative_chebyshev_T {n : ℕ} (hn : 1 ≤ n) {w : ℝ} (hw : 1 < w) :
    0 < (Polynomial.Chebyshev.T ℝ n).derivative.eval w := by
  let θ : ℝ := Real.arcosh w
  have hθ : 0 < θ := Real.arcosh_pos hw
  have hsh : 0 < Real.sinh θ := Real.sinh_pos_iff.mpr hθ
  have hw_eq : Real.cosh θ = w := Real.cosh_arcosh hw.le
  have hprod : 0 < Real.sinh θ * (Polynomial.Chebyshev.T ℝ n).derivative.eval w := by
    rw [← hw_eq, sinh_mul_eval_derivative_T_cosh]
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
    have hshn : 0 < Real.sinh ((n : ℝ) * θ) := Real.sinh_pos_iff.mpr (by positivity)
    positivity
  exact pos_of_mul_pos_right hprod hsh.le

/-- For `n ≥ 2` and `w > 1`, the second derivative `T_n''(w)` is strictly positive. -/
theorem pos_eval_iterate_derivative_two_chebyshev_T {n : ℕ} (hn : 2 ≤ n) {w : ℝ} (hw : 1 < w) :
    0 < (Polynomial.derivative^[2] (Polynomial.Chebyshev.T ℝ n)).eval w := by
  let θ : ℝ := Real.arcosh w
  have hθ : 0 < θ := Real.arcosh_pos hw
  have hsh3 : 0 < Real.sinh θ ^ 3 := pow_pos (Real.sinh_pos_iff.mpr hθ) 3
  have hw_eq : Real.cosh θ = w := Real.cosh_arcosh hw.le
  have hprod :
      0 < Real.sinh θ ^ 3 *
        (Polynomial.derivative^[2] (Polynomial.Chebyshev.T ℝ n)).eval w := by
    rw [← hw_eq, sinh_cubed_mul_eval_iterate_derivative_two_T_cosh]
    have haux := sinh_cosh_aux_pos hn hθ
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    have hfactor :
        (n : ℝ) ^ 2 * Real.sinh θ * Real.cosh ((n : ℝ) * θ) -
            (n : ℝ) * Real.cosh θ * Real.sinh ((n : ℝ) * θ) =
          (n : ℝ) * ((n : ℝ) * Real.sinh θ * Real.cosh ((n : ℝ) * θ) -
            Real.cosh θ * Real.sinh ((n : ℝ) * θ)) := by
      ring
    rw [hfactor]
    positivity
  exact pos_of_mul_pos_right hprod hsh3.le

/-- Exterior log-concavity / curvature inequality `(1 + T_n(w)) T_n''(w) < (T_n'(w))^2` for
`n ≥ 2` and `w > 1`. -/
theorem mul_eval_iterate_derivative_two_chebyshev_T_lt_sq {n : ℕ} (hn : 2 ≤ n) {w : ℝ}
    (hw : 1 < w) :
    (1 + (Polynomial.Chebyshev.T ℝ n).eval w) *
        (Polynomial.derivative^[2] (Polynomial.Chebyshev.T ℝ n)).eval w <
      ((Polynomial.Chebyshev.T ℝ n).derivative.eval w) ^ 2 := by
  let θ : ℝ := Real.arcosh w
  have hθ : 0 < θ := Real.arcosh_pos hw
  have hsh : 0 < Real.sinh θ := Real.sinh_pos_iff.mpr hθ
  have hsh3 : 0 < Real.sinh θ ^ 3 := pow_pos hsh 3
  have hw_eq : Real.cosh θ = w := Real.cosh_arcosh hw.le
  have hd1 := sinh_mul_eval_derivative_T_cosh n θ
  have hd2 := sinh_cubed_mul_eval_iterate_derivative_two_T_cosh n θ
  have hT : (Polynomial.Chebyshev.T ℝ n).eval (Real.cosh θ) = Real.cosh ((n : ℝ) * θ) := by
    simp
  have hcsn := Real.cosh_sq_sub_sinh_sq ((n : ℝ) * θ)
  have hident :
      Real.sinh θ ^ 3 *
          (((Polynomial.Chebyshev.T ℝ n).derivative.eval (Real.cosh θ)) ^ 2 -
            (1 + (Polynomial.Chebyshev.T ℝ n).eval (Real.cosh θ)) *
              (Polynomial.derivative^[2] (Polynomial.Chebyshev.T ℝ n)).eval (Real.cosh θ)) =
        (n : ℝ) * (1 + Real.cosh ((n : ℝ) * θ)) *
          (Real.cosh θ * Real.sinh ((n : ℝ) * θ) - (n : ℝ) * Real.sinh θ) := by
    rw [hT]
    linear_combination
      Real.sinh θ * (Real.sinh θ * (Polynomial.Chebyshev.T ℝ n).derivative.eval (Real.cosh θ) +
          (n : ℝ) * Real.sinh ((n : ℝ) * θ)) * hd1 -
        (1 + Real.cosh ((n : ℝ) * θ)) * hd2 -
        (n : ℝ) ^ 2 * Real.sinh θ * hcsn
  have hlt := nat_mul_sinh_lt_sinh_nat_mul hn hθ
  have hch_gt : 1 < Real.cosh θ := Real.one_lt_cosh.mpr hθ.ne'
  have hshn_pos : 0 < Real.sinh ((n : ℝ) * θ) := by
    have : 0 < (n : ℝ) * Real.sinh θ := by
      have : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
      positivity
    linarith
  have hdiff_pos : 0 < Real.cosh θ * Real.sinh ((n : ℝ) * θ) - (n : ℝ) * Real.sinh θ := by
    nlinarith
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hchn_pos : 0 < 1 + Real.cosh ((n : ℝ) * θ) := by
    linarith [Real.one_le_cosh ((n : ℝ) * θ)]
  have hprod_pos :
      0 < Real.sinh θ ^ 3 *
        (((Polynomial.Chebyshev.T ℝ n).derivative.eval w) ^ 2 -
          (1 + (Polynomial.Chebyshev.T ℝ n).eval w) *
            (Polynomial.derivative^[2] (Polynomial.Chebyshev.T ℝ n)).eval w) := by
    rw [← hw_eq, hident]
    positivity
  have hsub_pos := pos_of_mul_pos_right hprod_pos hsh3.le
  linarith

end ChebyshevExterior

/-! ### Section 2: Parameter Root Equation & Unconditional Unique Root `w₀ > 1` (`3 ≤ s`) -/

section MonotonicW0

/-- Left-hand side of the parameter equation determining `w₀` for `s`-stage monotonic
Runge–Kutta–Chebyshev methods. -/
noncomputable def monotonicW0LHS (s : ℕ) (w : ℝ) : ℝ :=
  1 + (-1 : ℝ) ^ s / ((s : ℝ) * ((s : ℝ) - 2)) + w +
    (1 / (2 * (s : ℝ))) * (Polynomial.Chebyshev.T ℝ s).eval w -
    (1 / (2 * ((s : ℝ) - 2))) * (Polynomial.Chebyshev.T ℝ (s - 2 : ℕ)).eval w

/-- Definitional unfolding of `monotonicW0LHS`. -/
theorem monotonicW0LHS_def (s : ℕ) (w : ℝ) :
    monotonicW0LHS s w =
      1 + (-1 : ℝ) ^ s / ((s : ℝ) * ((s : ℝ) - 2)) + w +
        (1 / (2 * (s : ℝ))) * (Polynomial.Chebyshev.T ℝ s).eval w -
        (1 / (2 * ((s : ℝ) - 2))) * (Polynomial.Chebyshev.T ℝ (s - 2 : ℕ)).eval w :=
  rfl

/-- Right-hand side `(1 + T_{s-1}(w))^2 / T_{s-1}'(w)` of the parameter equation determining `w₀`
for `s`-stage monotonic Runge–Kutta–Chebyshev methods. -/
noncomputable def monotonicW0RHS (s : ℕ) (w : ℝ) : ℝ :=
  (1 + (Polynomial.Chebyshev.T ℝ (s - 1 : ℕ)).eval w) ^ 2 /
    (Polynomial.Chebyshev.T ℝ (s - 1 : ℕ)).derivative.eval w

/-- Definitional unfolding of `monotonicW0RHS`. -/
theorem monotonicW0RHS_def (s : ℕ) (w : ℝ) :
    monotonicW0RHS s w =
      (1 + (Polynomial.Chebyshev.T ℝ (s - 1 : ℕ)).eval w) ^ 2 /
        (Polynomial.Chebyshev.T ℝ (s - 1 : ℕ)).derivative.eval w :=
  rfl

/-- Degenerate evaluation of `monotonicW0RHS` at `s = 0`. -/
@[simp, grind =]
theorem monotonicW0RHS_zero (w : ℝ) : monotonicW0RHS 0 w = 0 := by
  simp [monotonicW0RHS_def]

/-- Degenerate evaluation of `monotonicW0RHS` at `s = 1`. -/
@[simp, grind =]
theorem monotonicW0RHS_one (w : ℝ) : monotonicW0RHS 1 w = 0 := by
  simp [monotonicW0RHS_def]

private lemma pos_eval_derivative_T_of_one_le {n : ℕ} (hn : 1 ≤ n) {w : ℝ} (hw : 1 ≤ w) :
    0 < (Polynomial.Chebyshev.T ℝ n).derivative.eval w := by
  rcases eq_or_lt_of_le hw with rfl | hw'
  · rw [Polynomial.Chebyshev.derivative_T_eval_one]
    have hn' : (0 : ℝ) < (n : ℤ) := by exact_mod_cast hn
    positivity
  · exact pos_eval_derivative_chebyshev_T hn hw'

private lemma monotonicW0RHS_one_lt_LHS_one {s : ℕ} (hs : 3 ≤ s) :
    monotonicW0RHS s 1 < monotonicW0LHS s 1 := by
  rw [monotonicW0LHS_def, monotonicW0RHS_def, Polynomial.Chebyshev.T_eval_one,
    Polynomial.Chebyshev.T_eval_one, Polynomial.Chebyshev.T_eval_one,
    Polynomial.Chebyshev.derivative_T_eval_one]
  have hs_real : (3 : ℝ) ≤ s := by exact_mod_cast hs
  have hs_pos : (0 : ℝ) < s := by linarith
  have hs1_pos : (0 : ℝ) < (s : ℝ) - 1 := by linarith
  have hs2_pos : (0 : ℝ) < (s : ℝ) - 2 := by linarith
  have hs1_cast : (((s - 1 : ℕ) : ℤ) : ℝ) = (s : ℝ) - 1 := by
    have : (1 : ℕ) ≤ s := by omega
    push_cast [this]
    ring
  rw [hs1_cast]
  have hrhs_le : (1 + (1 : ℝ)) ^ 2 / ((s : ℝ) - 1) ^ 2 ≤ 1 := by
    rw [div_le_one (sq_pos_of_pos hs1_pos)]
    nlinarith
  have hlhs_eq :
      1 + (-1 : ℝ) ^ s / ((s : ℝ) * ((s : ℝ) - 2)) + 1 +
          1 / (2 * (s : ℝ)) * 1 - 1 / (2 * ((s : ℝ) - 2)) * 1 =
        2 + ((-1 : ℝ) ^ s - 1) / ((s : ℝ) * ((s : ℝ) - 2)) := by
    field_simp
    ring
  rw [hlhs_eq]
  have hpow : -1 ≤ (-1 : ℝ) ^ s :=
    neg_le_of_abs_le (by rw [abs_pow, abs_neg, abs_one, one_pow])
  have hprod : 3 ≤ (s : ℝ) * ((s : ℝ) - 2) := by nlinarith
  have hfrac : -2 / 3 ≤ ((-1 : ℝ) ^ s - 1) / ((s : ℝ) * ((s : ℝ) - 2)) := by
    rw [div_le_div_iff₀ (by norm_num) (by positivity)]
    nlinarith
  linarith

private noncomputable def monotonicW0LHSPoly (s : ℕ) : ℝ[X] :=
  Polynomial.C (1 + (-1 : ℝ) ^ s / ((s : ℝ) * ((s : ℝ) - 2))) + Polynomial.X +
    Polynomial.C (1 / (2 * (s : ℝ))) * Polynomial.Chebyshev.T ℝ s -
    Polynomial.C (1 / (2 * ((s : ℝ) - 2))) * Polynomial.Chebyshev.T ℝ (s - 2 : ℕ)

private lemma eval_monotonicW0LHSPoly (s : ℕ) (w : ℝ) :
    (monotonicW0LHSPoly s).eval w = monotonicW0LHS s w := by
  simp [monotonicW0LHSPoly, monotonicW0LHS_def]

private lemma continuousOn_monotonicW0Diff {s : ℕ} (hs : 3 ≤ s) :
    ContinuousOn (fun w ↦ monotonicW0LHS s w - monotonicW0RHS s w) (Set.Ici 1) := by
  have hlhs : ContinuousOn (monotonicW0LHS s) (Set.Ici 1) := by
    have hfun : monotonicW0LHS s = fun w ↦ (monotonicW0LHSPoly s).eval w :=
      funext fun w ↦ (eval_monotonicW0LHSPoly s w).symm
    rw [hfun]
    exact fun w _ ↦ ((monotonicW0LHSPoly s).hasDerivAt w).continuousAt.continuousWithinAt
  have hrhs : ContinuousOn (monotonicW0RHS s) (Set.Ici 1) := by
    let numP : ℝ[X] := (1 + Polynomial.Chebyshev.T ℝ (s - 1 : ℕ)) ^ 2
    let denP : ℝ[X] := (Polynomial.Chebyshev.T ℝ (s - 1 : ℕ)).derivative
    have hfun : monotonicW0RHS s = fun w ↦ numP.eval w / denP.eval w := by
      ext w
      simp [numP, denP, monotonicW0RHS_def]
    rw [hfun]
    refine ContinuousOn.div
      (fun w _ ↦ (numP.hasDerivAt w).continuousAt.continuousWithinAt)
      (fun w _ ↦ (denP.hasDerivAt w).continuousAt.continuousWithinAt)
      fun w hw ↦ ?_
    exact (pos_eval_derivative_T_of_one_le (by omega) hw).ne'
  exact hlhs.sub hrhs

private lemma hasDerivAt_monotonicW0LHS {s : ℕ} (hs : 3 ≤ s) (w : ℝ) :
    HasDerivAt (monotonicW0LHS s) (1 + (Polynomial.Chebyshev.T ℝ (s - 1 : ℕ)).eval w) w := by
  have hs_real : (3 : ℝ) ≤ s := by exact_mod_cast hs
  have hs_ne : (s : ℝ) ≠ 0 := by linarith
  have hs2_ne : (s : ℝ) - 2 ≠ 0 := by linarith
  have hrec := Polynomial.Chebyshev.natCast_mul_derivative_T_add_two_sub ℝ (s - 2)
  have heval := congrArg (Polynomial.eval w) hrec
  simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_natCast,
    Polynomial.eval_add, Polynomial.eval_ofNat] at heval
  have hm_cast : ((s - 2 : ℕ) : ℝ) = (s : ℝ) - 2 := Nat.cast_sub (by omega)
  rw [show ((s - 2 : ℕ) : ℤ) + 2 = (s : ℤ) by omega,
    show ((s - 2 : ℕ) : ℤ) + 1 = ((s - 1 : ℕ) : ℤ) by omega, hm_cast] at heval
  have hderiv_lin :
      1 / (2 * (s : ℝ)) * (Polynomial.Chebyshev.T ℝ s).derivative.eval w -
        1 / (2 * ((s : ℝ) - 2)) * (Polynomial.Chebyshev.T ℝ (s - 2 : ℕ)).derivative.eval w =
      (Polynomial.Chebyshev.T ℝ (s - 1 : ℕ)).eval w := by
    apply mul_left_cancel₀ (mul_ne_zero (mul_ne_zero two_ne_zero hs_ne) hs2_ne)
    calc
      2 * (s : ℝ) * ((s : ℝ) - 2) *
          (1 / (2 * (s : ℝ)) * (Polynomial.Chebyshev.T ℝ s).derivative.eval w -
            1 / (2 * ((s : ℝ) - 2)) *
              (Polynomial.Chebyshev.T ℝ (s - 2 : ℕ)).derivative.eval w)
        = ((s : ℝ) - 2) * (Polynomial.Chebyshev.T ℝ s).derivative.eval w -
            ((s : ℝ) - 2 + 2) *
              (Polynomial.Chebyshev.T ℝ (s - 2 : ℕ)).derivative.eval w := by
            field_simp
            ring
      _ = 2 * ((s : ℝ) - 2) * ((s : ℝ) - 2 + 2) *
            (Polynomial.Chebyshev.T ℝ (s - 1 : ℕ)).eval w := heval
      _ = 2 * (s : ℝ) * ((s : ℝ) - 2) *
            (Polynomial.Chebyshev.T ℝ (s - 1 : ℕ)).eval w := by ring
  have hfun : monotonicW0LHS s = fun x ↦ (monotonicW0LHSPoly s).eval x :=
    funext fun x ↦ (eval_monotonicW0LHSPoly s x).symm
  rw [hfun]
  refine ((monotonicW0LHSPoly s).hasDerivAt w).congr_deriv ?_
  simp only [monotonicW0LHSPoly, Polynomial.derivative_sub, Polynomial.derivative_add,
    Polynomial.derivative_C, Polynomial.derivative_X, Polynomial.derivative_C_mul,
    Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_one,
    Polynomial.eval_mul, Polynomial.eval_C, zero_add]
  linarith

private lemma strictAntiOn_monotonicW0Diff {s : ℕ} (hs : 3 ≤ s) :
    StrictAntiOn (fun w ↦ monotonicW0LHS s w - monotonicW0RHS s w) (Set.Ici 1) := by
  refine strictAntiOn_of_deriv_neg (convex_Ici 1) (continuousOn_monotonicW0Diff hs) ?_
  intro w hw
  rw [interior_Ici] at hw
  have hw' : 1 < w := hw
  have hd_lhs := hasDerivAt_monotonicW0LHS hs w
  let ep : ℝ[X] := 1 + Polynomial.Chebyshev.T ℝ (s - 1 : ℕ)
  let numP : ℝ[X] := ep ^ 2
  let denP : ℝ[X] := (Polynomial.Chebyshev.T ℝ (s - 1 : ℕ)).derivative
  have hv_pos : 0 < denP.eval w := pos_eval_derivative_chebyshev_T (by omega) hw'
  have hu_pos : 0 < ep.eval w := by
    dsimp [ep]
    rw [Polynomial.eval_add, Polynomial.eval_one]
    exact pos_one_add_eval_chebyshev_T (s - 1) hw'.le
  have hd_num : HasDerivAt (fun x ↦ numP.eval x) (2 * ep.eval w * denP.eval w) w := by
    refine (numP.hasDerivAt w).congr_deriv ?_
    have hder : numP.derivative = 2 * ep * denP := by
      dsimp [numP, ep, denP]
      rw [sq, Polynomial.derivative_mul, Polynomial.derivative_add, Polynomial.derivative_one,
        zero_add]
      ring
    rw [hder]
    simp [mul_assoc]
  have hd_den :
      HasDerivAt (fun x ↦ denP.eval x)
        ((Polynomial.derivative^[2] (Polynomial.Chebyshev.T ℝ (s - 1 : ℕ))).eval w) w := by
    refine (denP.hasDerivAt w).congr_deriv ?_
    simp [denP, Function.iterate_succ]
  have hrhs_fun : monotonicW0RHS s = fun x ↦ numP.eval x / denP.eval x := by
    ext x
    simp [numP, ep, denP, monotonicW0RHS_def]
  have hd_rhs :
      HasDerivAt (monotonicW0RHS s)
        ((2 * ep.eval w * denP.eval w * denP.eval w -
            numP.eval w *
              (Polynomial.derivative^[2] (Polynomial.Chebyshev.T ℝ (s - 1 : ℕ))).eval w) /
          denP.eval w ^ 2) w := by
    rw [hrhs_fun]
    exact hd_num.div hd_den hv_pos.ne'
  change deriv (monotonicW0LHS s - monotonicW0RHS s) w < 0
  rw [(hd_lhs.sub hd_rhs).deriv]
  have hcurv := mul_eval_iterate_derivative_two_chebyshev_T_lt_sq (n := s - 1) (by omega) hw'
  have hep_eval : ep.eval w = 1 + (Polynomial.Chebyshev.T ℝ (s - 1 : ℕ)).eval w := by
    simp [ep]
  have hnum_eval : numP.eval w = ep.eval w ^ 2 := by
    simp [numP]
  rw [← hep_eval, hnum_eval]
  have halg :
      ep.eval w -
          (2 * ep.eval w * denP.eval w * denP.eval w -
              ep.eval w ^ 2 *
                (Polynomial.derivative^[2] (Polynomial.Chebyshev.T ℝ (s - 1 : ℕ))).eval w) /
            denP.eval w ^ 2 =
        ep.eval w *
          (ep.eval w * (Polynomial.derivative^[2] (Polynomial.Chebyshev.T ℝ (s - 1 : ℕ))).eval w -
            denP.eval w ^ 2) /
          denP.eval w ^ 2 := by
    field_simp [hv_pos.ne']
    ring
  rw [halg]
  refine div_neg_of_neg_of_pos ?_ (sq_pos_of_pos hv_pos)
  refine mul_neg_of_pos_of_neg hu_pos ?_
  have hden_eval : denP.eval w = (Polynomial.Chebyshev.T ℝ (s - 1 : ℕ)).derivative.eval w := rfl
  rw [hep_eval, hden_eval]
  linarith

private lemma coeff_mul_top {p q : ℝ[X]} {a b : ℕ} (hp : p.natDegree ≤ a)
    (hq : q.natDegree ≤ b) :
    (p * q).coeff (a + b) = p.coeff a * q.coeff b := by
  rw [Polynomial.coeff_mul, Finset.sum_eq_single (a, b)]
  · intro x hx hne
    rw [Finset.mem_antidiagonal] at hx
    by_cases h1 : a < x.1
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (hp.trans_lt h1), zero_mul]
    · have h2 : b < x.2 := by
        rcases x with ⟨x1, x2⟩
        simp only [ne_eq, Prod.mk.injEq, not_and] at hne
        omega
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt (hq.trans_lt h2), mul_zero]
  · intro habs
    simp at habs

private lemma exists_gt_one_monotonicW0Diff_neg {s : ℕ} (hs : 3 ≤ s) :
    ∃ W : ℝ, 1 < W ∧ monotonicW0LHS s W - monotonicW0RHS s W < 0 := by
  let m : ℕ := s - 2
  have hm : 1 ≤ m := by omega
  let A : ℝ[X] := monotonicW0LHSPoly s
  let B : ℝ[X] := (Polynomial.Chebyshev.T ℝ (s - 1 : ℕ)).derivative
  let E : ℝ[X] := 1 + Polynomial.Chebyshev.T ℝ (s - 1 : ℕ)
  let P : ℝ[X] := A * B - E ^ 2
  have hTs_deg : (Polynomial.Chebyshev.T ℝ s).natDegree = s := by
    rw [Polynomial.Chebyshev.natDegree_T, Int.natAbs_natCast]
  have hTs1_deg : (Polynomial.Chebyshev.T ℝ (s - 1 : ℕ)).natDegree = s - 1 := by
    rw [Polynomial.Chebyshev.natDegree_T, Int.natAbs_natCast]
  have hTs2_deg : (Polynomial.Chebyshev.T ℝ (s - 2 : ℕ)).natDegree = m := by
    rw [Polynomial.Chebyshev.natDegree_T, Int.natAbs_natCast]
  have hA_deg : A.natDegree ≤ s := by
    dsimp [A, monotonicW0LHSPoly]
    refine (Polynomial.natDegree_sub_le _ _).trans (max_le ?_ ?_)
    · refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
      · refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
        · simp
        · rw [Polynomial.natDegree_X]; omega
      · exact (Polynomial.natDegree_C_mul_le _ _).trans (by rw [hTs_deg])
    · exact (Polynomial.natDegree_C_mul_le _ _).trans (by rw [hTs2_deg]; omega)
  have hB_eq : B = Polynomial.C ((s - 1 : ℕ) : ℝ) * Polynomial.Chebyshev.U ℝ (m : ℕ) := by
    dsimp [B]
    rw [Polynomial.Chebyshev.T_derivative_eq_U]
    rw [show ((s - 1 : ℕ) : ℤ) - 1 = (m : ℤ) by omega]
    simp only [Int.cast_natCast, Polynomial.C_eq_natCast]
  have hU_deg : (Polynomial.Chebyshev.U ℝ (m : ℕ)).natDegree = m :=
    Polynomial.Chebyshev.natDegree_U_natCast ℝ m
  have hB_deg : B.natDegree ≤ m := by
    rw [hB_eq]
    exact (Polynomial.natDegree_C_mul_le _ _).trans (by rw [hU_deg])
  have hE_deg : E.natDegree ≤ s - 1 := by
    dsimp [E]
    refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
    · simp
    · rw [hTs1_deg]
  have hE2_eq : E ^ 2 = E * E := sq E
  have hP_deg : P.natDegree ≤ 2 * m + 2 := by
    dsimp [P]
    rw [hE2_eq]
    refine (Polynomial.natDegree_sub_le _ _).trans (max_le ?_ ?_)
    · exact Polynomial.natDegree_mul_le.trans (by omega)
    · exact Polynomial.natDegree_mul_le.trans (by omega)
  have hA_coeff : A.coeff s = (2 : ℝ) ^ m / (s : ℝ) := by
    dsimp [A, monotonicW0LHSPoly]
    rw [Polynomial.coeff_C_mul, Polynomial.coeff_C_mul,
      Polynomial.coeff_C_of_ne_zero (by omega),
      Polynomial.coeff_X_of_ne_one (by omega),
      Polynomial.coeff_eq_zero_of_natDegree_lt (p := Polynomial.Chebyshev.T ℝ (s - 2 : ℕ))
        (by rw [hTs2_deg]; omega),
      mul_zero, sub_zero, zero_add, zero_add]
    have hlc :
        (Polynomial.Chebyshev.T ℝ s).coeff s = (Polynomial.Chebyshev.T ℝ s).leadingCoeff := by
      rw [← Polynomial.coeff_natDegree, hTs_deg]
    rw [hlc, Polynomial.Chebyshev.leadingCoeff_T]
    simp only [Int.natAbs_natCast]
    rw [show s - 1 = m + 1 by omega, pow_succ]
    ring
  have hB_coeff : B.coeff m = ((s - 1 : ℕ) : ℝ) * (2 : ℝ) ^ m := by
    have hlc :
        (Polynomial.Chebyshev.U ℝ (m : ℕ)).coeff m =
          (Polynomial.Chebyshev.U ℝ (m : ℕ)).leadingCoeff := by
      rw [← Polynomial.coeff_natDegree, hU_deg]
    rw [hB_eq, Polynomial.coeff_C_mul, hlc, Polynomial.Chebyshev.leadingCoeff_U_natCast]
  have hE_coeff : E.coeff (s - 1) = (2 : ℝ) ^ m := by
    have hlc :
        (Polynomial.Chebyshev.T ℝ (s - 1 : ℕ)).coeff (s - 1) =
          (Polynomial.Chebyshev.T ℝ (s - 1 : ℕ)).leadingCoeff := by
      rw [← Polynomial.coeff_natDegree, hTs1_deg]
    have h1 : (1 : ℝ[X]).coeff (s - 1) = 0 := by
      simp [Polynomial.coeff_one, show s - 1 ≠ 0 by omega]
    rw [show E = 1 + Polynomial.Chebyshev.T ℝ (s - 1 : ℕ) from rfl,
      Polynomial.coeff_add, h1, zero_add, hlc, Polynomial.Chebyshev.leadingCoeff_T]
    simp only [Int.natAbs_natCast]
    rw [show s - 1 - 1 = m by omega]
  have hP_coeff : P.coeff (2 * m + 2) = -((2 : ℝ) ^ m) ^ 2 / (s : ℝ) := by
    rw [show P = A * B - E ^ 2 from rfl, hE2_eq, Polynomial.coeff_sub,
      show 2 * m + 2 = s + m by omega, coeff_mul_top hA_deg hB_deg,
      show s + m = (s - 1) + (s - 1) by omega, coeff_mul_top hE_deg hE_deg,
      hA_coeff, hB_coeff, hE_coeff]
    have hs_ne : (s : ℝ) ≠ 0 := by
      have : (3 : ℝ) ≤ s := by exact_mod_cast hs
      linarith
    have hs1_cast : ((s - 1 : ℕ) : ℝ) = (s : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ s), Nat.cast_one]
    rw [hs1_cast]
    field_simp [hs_ne]
    ring
  have hs_pos : (0 : ℝ) < s := by
    have : (3 : ℝ) ≤ s := by exact_mod_cast hs
    linarith
  have hP_coeff_neg : P.coeff (2 * m + 2) < 0 := by
    rw [hP_coeff]
    exact div_neg_of_neg_of_pos (neg_neg_of_pos (by positivity)) hs_pos
  have hP_natDeg : P.natDegree = 2 * m + 2 :=
    le_antisymm hP_deg (Polynomial.le_natDegree_of_ne_zero hP_coeff_neg.ne)
  have hP_deg_pos : 0 < P.degree :=
    Polynomial.natDegree_pos_iff_degree_pos.mp (by omega)
  have hP_lc_neg : P.leadingCoeff < 0 := by
    rw [Polynomial.leadingCoeff, hP_natDeg]
    exact hP_coeff_neg
  have htend : Filter.Tendsto (fun x : ℝ ↦ P.eval x) Filter.atTop Filter.atBot :=
    P.tendsto_atBot_of_leadingCoeff_nonpos hP_deg_pos hP_lc_neg.le
  have hev : ∀ᶠ x : ℝ in Filter.atTop, x ∈ Set.Ioi (1 : ℝ) ∧ P.eval x < 0 :=
    (Filter.eventually_gt_atTop 1).and (htend.eventually (Filter.eventually_lt_atBot 0))
  obtain ⟨W, hW1, hWP⟩ := hev.exists
  refine ⟨W, hW1, ?_⟩
  have hBv_pos : 0 < B.eval W := pos_eval_derivative_chebyshev_T (by omega) hW1
  have hdiff_eq : monotonicW0LHS s W - monotonicW0RHS s W = P.eval W / B.eval W := by
    dsimp [P, A, E]
    simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow,
      Polynomial.eval_add, Polynomial.eval_one, eval_monotonicW0LHSPoly]
    rw [monotonicW0RHS_def]
    change _ - _ / B.eval W = _
    exact sub_div' hBv_pos.ne'
  rw [hdiff_eq]
  exact div_neg_of_neg_of_pos hWP hBv_pos

/-- For every stage count `s ≥ 3`, there exists a unique exterior parameter `w₀ > 1` solving
`monotonicW0LHS s w₀ = monotonicW0RHS s w₀`. -/
theorem existsUnique_monotonicW0 {s : ℕ} (hs : 3 ≤ s) :
    ∃! w₀ : ℝ, 1 < w₀ ∧ monotonicW0LHS s w₀ = monotonicW0RHS s w₀ := by
  let g : ℝ → ℝ := fun w ↦ monotonicW0LHS s w - monotonicW0RHS s w
  have hg1 : 0 < g 1 := sub_pos.mpr (monotonicW0RHS_one_lt_LHS_one hs)
  have hanti : StrictAntiOn g (Set.Ici 1) := strictAntiOn_monotonicW0Diff hs
  obtain ⟨W, hW1, hgW⟩ := exists_gt_one_monotonicW0Diff_neg hs
  have hcont_Icc : ContinuousOn g (Set.Icc 1 W) :=
    (continuousOn_monotonicW0Diff hs).mono Set.Icc_subset_Ici_self
  have h0_mem : (0 : ℝ) ∈ Set.Icc (g W) (g 1) := ⟨hgW.le, hg1.le⟩
  obtain ⟨w₀, hw₀_mem, hw₀_eq⟩ := intermediate_value_Icc' hW1.le hcont_Icc h0_mem
  have hw₀_gt : 1 < w₀ := by
    rcases eq_or_lt_of_le hw₀_mem.1 with rfl | hlt
    · linarith
    · exact hlt
  refine ⟨w₀, ⟨hw₀_gt, sub_eq_zero.mp hw₀_eq⟩, ?_⟩
  rintro w' ⟨hw'_gt, hw'_eq⟩
  have hg_w' : g w' = 0 := by
    dsimp [g]
    exact sub_eq_zero.mpr hw'_eq
  exact hanti.injOn hw'_gt.le hw₀_gt.le (hg_w'.trans hw₀_eq.symm)

/-- The canonical exterior Chebyshev shift parameter `w₀ > 1` for an `s`-stage second-order
monotonic Runge–Kutta–Chebyshev method (`0` for `s < 3`). -/
noncomputable def monotonicW0 (s : ℕ) : ℝ :=
  if hs : 3 ≤ s then (existsUnique_monotonicW0 hs).choose else 0

/-- Definitional unfolding of `monotonicW0`. -/
theorem monotonicW0_def (s : ℕ) :
    monotonicW0 s = if hs : 3 ≤ s then (existsUnique_monotonicW0 hs).choose else 0 :=
  rfl

/-- Degenerate evaluation `monotonicW0 s = 0` for `s < 3`. -/
@[simp, grind =]
theorem monotonicW0_of_lt_three {s : ℕ} (hs : s < 3) : monotonicW0 s = 0 := by
  have hnot : ¬(3 ≤ s) := by omega
  simp [monotonicW0_def, hnot]

/-- For `s ≥ 3`, the parameter `monotonicW0 s` strictly exceeds `1`. -/
theorem monotonicW0_gt_one {s : ℕ} (hs : 3 ≤ s) : 1 < monotonicW0 s := by
  simp only [monotonicW0_def, hs, ↓reduceDIte]
  exact (existsUnique_monotonicW0 hs).choose_spec.1.1

/-- For `s ≥ 3`, the parameter `monotonicW0 s` is strictly positive. -/
theorem monotonicW0_pos {s : ℕ} (hs : 3 ≤ s) : 0 < monotonicW0 s :=
  lt_trans zero_lt_one (monotonicW0_gt_one hs)

/-- For `s ≥ 3`, `monotonicW0 s` satisfies the defining parameter equation
`monotonicW0LHS s (monotonicW0 s) = monotonicW0RHS s (monotonicW0 s)`. -/
theorem monotonicW0_spec {s : ℕ} (hs : 3 ≤ s) :
    monotonicW0LHS s (monotonicW0 s) = monotonicW0RHS s (monotonicW0 s) := by
  simp only [monotonicW0_def, hs, ↓reduceDIte]
  exact (existsUnique_monotonicW0 hs).choose_spec.1.2

/-- Uniqueness characterization of `monotonicW0 s`: any `w > 1` solving
`monotonicW0LHS s w = monotonicW0RHS s w` for `s ≥ 3` equals `monotonicW0 s`. -/
theorem eq_monotonicW0_of_root {s : ℕ} {w : ℝ} (hs : 3 ≤ s) (hw : 1 < w)
    (heq : monotonicW0LHS s w = monotonicW0RHS s w) :
    w = monotonicW0 s := by
  simp only [monotonicW0_def, hs, ↓reduceDIte]
  exact (existsUnique_monotonicW0 hs).choose_spec.2 w ⟨hw, heq⟩

end MonotonicW0

/-! ### Section 3: Method Parameters and Recurrence Coefficients -/

section MethodParameters

/-- Damped Chebyshev weight `b_j = 1 / (1 + T_j(w₀))` for `s`-stage monotonic
Runge–Kutta–Chebyshev methods. -/
noncomputable def monotonicBCoeff (s j : ℕ) : ℝ :=
  1 / (1 + (Polynomial.Chebyshev.T ℝ j).eval (monotonicW0 s))

/-- Definitional unfolding of `monotonicBCoeff`. -/
theorem monotonicBCoeff_def (s j : ℕ) :
    monotonicBCoeff s j = 1 / (1 + (Polynomial.Chebyshev.T ℝ j).eval (monotonicW0 s)) :=
  rfl

/-- Initial damped weight `b_0 = 1 / 2` for every stage count `s`. -/
@[simp, grind =]
theorem monotonicBCoeff_zero (s : ℕ) : monotonicBCoeff s 0 = 1 / 2 := by
  rw [monotonicBCoeff_def]
  simp
  norm_num

/-- For `s ≥ 3` and every `j : ℕ`, `monotonicBCoeff s j` is strictly positive. -/
theorem monotonicBCoeff_pos {s : ℕ} (hs : 3 ≤ s) (j : ℕ) : 0 < monotonicBCoeff s j := by
  rw [monotonicBCoeff_def]
  exact one_div_pos.mpr (pos_one_add_eval_chebyshev_T j (monotonicW0_gt_one hs).le)

/-- For `s ≥ 3` and every `j : ℕ`, `monotonicBCoeff s j` is nonzero. -/
theorem monotonicBCoeff_ne_zero {s : ℕ} (hs : 3 ≤ s) (j : ℕ) : monotonicBCoeff s j ≠ 0 :=
  (monotonicBCoeff_pos hs j).ne'

/-- Normalization identity `b_j * (1 + T_j(w₀)) = 1` for `s ≥ 3`. -/
theorem monotonicBCoeff_mul_one_add {s : ℕ} (hs : 3 ≤ s) (j : ℕ) :
    monotonicBCoeff s j * (1 + (Polynomial.Chebyshev.T ℝ j).eval (monotonicW0 s)) = 1 := by
  rw [monotonicBCoeff_def]
  exact one_div_mul_cancel (pos_one_add_eval_chebyshev_T j (monotonicW0_gt_one hs).le).ne'

/-- Complementary identity `1 - b_j = b_j * T_j(w₀)` for `s ≥ 3`. -/
theorem one_sub_monotonicBCoeff {s : ℕ} (hs : 3 ≤ s) (j : ℕ) :
    1 - monotonicBCoeff s j =
      monotonicBCoeff s j * (Polynomial.Chebyshev.T ℝ j).eval (monotonicW0 s) := by
  linear_combination -monotonicBCoeff_mul_one_add hs j

/-- Scaling parameter `w_1 = (1 + T_{s-1}(w₀)) / T_{s-1}'(w₀)` determined by the second-order
condition `R_s''(0) = 1`. -/
noncomputable def monotonicW1 (s : ℕ) : ℝ :=
  (1 + (Polynomial.Chebyshev.T ℝ (s - 1 : ℕ)).eval (monotonicW0 s)) /
    (Polynomial.Chebyshev.T ℝ (s - 1 : ℕ)).derivative.eval (monotonicW0 s)

/-- Definitional unfolding of `monotonicW1`. -/
theorem monotonicW1_def (s : ℕ) :
    monotonicW1 s =
      (1 + (Polynomial.Chebyshev.T ℝ (s - 1 : ℕ)).eval (monotonicW0 s)) /
        (Polynomial.Chebyshev.T ℝ (s - 1 : ℕ)).derivative.eval (monotonicW0 s) :=
  rfl

/-- Degenerate evaluation of `monotonicW1` at `s = 0`. -/
@[simp, grind =]
theorem monotonicW1_zero : monotonicW1 0 = 0 := by
  simp [monotonicW1_def]

/-- Degenerate evaluation of `monotonicW1` at `s = 1`. -/
@[simp, grind =]
theorem monotonicW1_one : monotonicW1 1 = 0 := by
  simp [monotonicW1_def]

/-- For `s ≥ 3`, the scaling parameter `monotonicW1 s` is strictly positive. -/
theorem monotonicW1_pos {s : ℕ} (hs : 3 ≤ s) : 0 < monotonicW1 s := by
  rw [monotonicW1_def]
  exact div_pos
    (pos_one_add_eval_chebyshev_T (s - 1) (monotonicW0_gt_one hs).le)
    (pos_eval_derivative_chebyshev_T (by omega) (monotonicW0_gt_one hs))

/-- For `s ≥ 3`, the scaling parameter `monotonicW1 s` is nonzero. -/
theorem monotonicW1_ne_zero {s : ℕ} (hs : 3 ≤ s) : monotonicW1 s ≠ 0 :=
  (monotonicW1_pos hs).ne'

/-- Second-order normalization `b_{s-1} * w_1 * T_{s-1}'(w₀) = 1` for `s ≥ 3`. -/
theorem monotonicBCoeff_mul_monotonicW1_mul_deriv {s : ℕ} (hs : 3 ≤ s) :
    monotonicBCoeff s (s - 1) * monotonicW1 s *
      (Polynomial.Chebyshev.T ℝ (s - 1 : ℕ)).derivative.eval (monotonicW0 s) = 1 := by
  have h1 : 0 < 1 + (Polynomial.Chebyshev.T ℝ (s - 1 : ℕ)).eval (monotonicW0 s) :=
    pos_one_add_eval_chebyshev_T (s - 1) (monotonicW0_gt_one hs).le
  have hd : 0 < (Polynomial.Chebyshev.T ℝ (s - 1 : ℕ)).derivative.eval (monotonicW0 s) :=
    pos_eval_derivative_chebyshev_T (by omega) (monotonicW0_gt_one hs)
  rw [monotonicBCoeff_def, monotonicW1_def]
  field_simp [h1.ne', hd.ne']

/-- Equivalent reciprocal formula `w_1 = 1 / (b_{s-1} * T_{s-1}'(w₀))` for `s ≥ 3`. -/
theorem monotonicW1_eq_inv_mul {s : ℕ} (hs : 3 ≤ s) :
    monotonicW1 s =
      1 / (monotonicBCoeff s (s - 1) *
        (Polynomial.Chebyshev.T ℝ (s - 1 : ℕ)).derivative.eval (monotonicW0 s)) := by
  have hprod := monotonicBCoeff_mul_monotonicW1_mul_deriv hs
  have hb : monotonicBCoeff s (s - 1) ≠ 0 := monotonicBCoeff_ne_zero hs (s - 1)
  have hd : (Polynomial.Chebyshev.T ℝ (s - 1 : ℕ)).derivative.eval (monotonicW0 s) ≠ 0 :=
    (pos_eval_derivative_chebyshev_T (by omega) (monotonicW0_gt_one hs)).ne'
  rw [eq_div_iff (mul_ne_zero hb hd)]
  linarith

/-- Length `ρ_s = (1 + w₀) / w_1` of the monotonicity interval `[-ρ_s, 0]` for the `s`-stage
monotonic Runge–Kutta–Chebyshev stability polynomial. -/
noncomputable def monotonicRho (s : ℕ) : ℝ :=
  (1 + monotonicW0 s) / monotonicW1 s

/-- Definitional unfolding of `monotonicRho`. -/
theorem monotonicRho_def (s : ℕ) :
    monotonicRho s = (1 + monotonicW0 s) / monotonicW1 s :=
  rfl

/-- For `s ≥ 3`, the monotonicity interval length `monotonicRho s` is strictly positive. -/
theorem monotonicRho_pos {s : ℕ} (hs : 3 ≤ s) : 0 < monotonicRho s := by
  rw [monotonicRho_def]
  exact div_pos (by linarith [monotonicW0_pos hs]) (monotonicW1_pos hs)

/-- Left-endpoint scaling identity `w₀ - w_1 * ρ_s = -1` mapping `x = -ρ_s` to `-1` for `s ≥ 3`. -/
theorem monotonicW0_sub_monotonicW1_mul_monotonicRho {s : ℕ} (hs : 3 ≤ s) :
    monotonicW0 s - monotonicW1 s * monotonicRho s = -1 := by
  rw [monotonicRho_def, mul_div_cancel₀ _ (monotonicW1_ne_zero hs)]
  ring

/-- Constant-term parameter `α_s` in the Chebyshev antiderivative expansion of the stability
polynomial `R_s`. -/
noncomputable def monotonicAlpha (s : ℕ) : ℝ :=
  (monotonicBCoeff s (s - 1) / monotonicW1 s) *
    (1 + (-1 : ℝ) ^ s / ((s : ℝ) * ((s : ℝ) - 2)) + monotonicW0 s)

/-- Definitional unfolding of `monotonicAlpha`. -/
theorem monotonicAlpha_def (s : ℕ) :
    monotonicAlpha s =
      (monotonicBCoeff s (s - 1) / monotonicW1 s) *
        (1 + (-1 : ℝ) ^ s / ((s : ℝ) * ((s : ℝ) - 2)) + monotonicW0 s) :=
  rfl

/-- Leading Chebyshev coefficient `γ_s = b_{s-1} / (2 s w_1)` of `T_s(w₀ + w_1 x)` in the
stability polynomial `R_s`. -/
noncomputable def monotonicGamma (s : ℕ) : ℝ :=
  monotonicBCoeff s (s - 1) / (2 * (s : ℝ) * monotonicW1 s)

/-- Definitional unfolding of `monotonicGamma`. -/
theorem monotonicGamma_def (s : ℕ) :
    monotonicGamma s = monotonicBCoeff s (s - 1) / (2 * (s : ℝ) * monotonicW1 s) :=
  rfl

/-- Subleading Chebyshev coefficient `δ_s = -b_{s-1} / (2 (s - 2) w_1)` of `T_{s-2}(w₀ + w_1 x)`
in the stability polynomial `R_s`. -/
noncomputable def monotonicDelta (s : ℕ) : ℝ :=
  -(monotonicBCoeff s (s - 1) / (2 * ((s : ℝ) - 2) * monotonicW1 s))

/-- Definitional unfolding of `monotonicDelta`. -/
theorem monotonicDelta_def (s : ℕ) :
    monotonicDelta s = -(monotonicBCoeff s (s - 1) / (2 * ((s : ℝ) - 2) * monotonicW1 s)) :=
  rfl

/-- For `s ≥ 3`, the coefficient `monotonicGamma s` is strictly positive. -/
theorem monotonicGamma_pos {s : ℕ} (hs : 3 ≤ s) : 0 < monotonicGamma s := by
  rw [monotonicGamma_def]
  have hs_pos : (0 : ℝ) < s := by
    have : (3 : ℝ) ≤ s := by exact_mod_cast hs
    linarith
  exact div_pos (monotonicBCoeff_pos hs (s - 1)) (mul_pos (by positivity) (monotonicW1_pos hs))

/-- For `s ≥ 3`, the coefficient `monotonicDelta s` is strictly negative. -/
theorem monotonicDelta_neg {s : ℕ} (hs : 3 ≤ s) : monotonicDelta s < 0 := by
  rw [monotonicDelta_def]
  have hs2_pos : (0 : ℝ) < (s : ℝ) - 2 := by
    have : (3 : ℝ) ≤ s := by exact_mod_cast hs
    linarith
  exact neg_neg_of_pos
    (div_pos (monotonicBCoeff_pos hs (s - 1)) (mul_pos (by positivity) (monotonicW1_pos hs)))

/-- Consistency relation `α_s = 1 - γ_s T_s(w₀) - δ_s T_{s-2}(w₀)` encoding `R_s(0) = 1` for
`s ≥ 3`. -/
theorem monotonicAlpha_eq_one_sub {s : ℕ} (hs : 3 ≤ s) :
    monotonicAlpha s =
      1 - monotonicGamma s * (Polynomial.Chebyshev.T ℝ s).eval (monotonicW0 s) -
        monotonicDelta s * (Polynomial.Chebyshev.T ℝ (s - 2 : ℕ)).eval (monotonicW0 s) := by
  have hspec := monotonicW0_spec hs
  have h1 : 0 < 1 + (Polynomial.Chebyshev.T ℝ (s - 1 : ℕ)).eval (monotonicW0 s) :=
    pos_one_add_eval_chebyshev_T (s - 1) (monotonicW0_gt_one hs).le
  have hd : 0 < (Polynomial.Chebyshev.T ℝ (s - 1 : ℕ)).derivative.eval (monotonicW0 s) :=
    pos_eval_derivative_chebyshev_T (by omega) (monotonicW0_gt_one hs)
  have hmul_rhs :
      (monotonicBCoeff s (s - 1) / monotonicW1 s) * monotonicW0RHS s (monotonicW0 s) = 1 := by
    rw [monotonicBCoeff_def, monotonicW1_def, monotonicW0RHS_def]
    field_simp [h1.ne', hd.ne']
  have hsum :
      monotonicAlpha s +
          monotonicGamma s * (Polynomial.Chebyshev.T ℝ s).eval (monotonicW0 s) +
          monotonicDelta s * (Polynomial.Chebyshev.T ℝ (s - 2 : ℕ)).eval (monotonicW0 s) =
        (monotonicBCoeff s (s - 1) / monotonicW1 s) * monotonicW0LHS s (monotonicW0 s) := by
    rw [monotonicAlpha_def, monotonicGamma_def, monotonicDelta_def, monotonicW0LHS_def]
    have hw1 : monotonicW1 s ≠ 0 := monotonicW1_ne_zero hs
    have hs_ne : (s : ℝ) ≠ 0 := by
      have : (3 : ℝ) ≤ s := by exact_mod_cast hs
      linarith
    have hs2_ne : (s : ℝ) - 2 ≠ 0 := by
      have : (3 : ℝ) ≤ s := by exact_mod_cast hs
      linarith
    field_simp [hw1, hs_ne, hs2_ne]
    ring
  rw [hspec, hmul_rhs] at hsum
  linarith

/-- Three-term internal stage recurrence coefficient `μ_j = 2 w₀ (b_j / b_{j-1})`. -/
noncomputable def monotonicMu (s j : ℕ) : ℝ :=
  2 * monotonicW0 s * (monotonicBCoeff s j / monotonicBCoeff s (j - 1))

/-- Definitional unfolding of `monotonicMu`. -/
theorem monotonicMu_def (s j : ℕ) :
    monotonicMu s j = 2 * monotonicW0 s * (monotonicBCoeff s j / monotonicBCoeff s (j - 1)) :=
  rfl

/-- Evaluation of `monotonicMu` at `j = 0`. -/
@[simp, grind =]
theorem monotonicMu_zero (s : ℕ) : monotonicMu s 0 = 2 * monotonicW0 s := by
  rw [monotonicMu_def]
  simp

/-- Three-term internal stage recurrence coefficient `ν_j = -(b_j / b_{j-2})`. -/
noncomputable def monotonicNu (s j : ℕ) : ℝ :=
  -(monotonicBCoeff s j / monotonicBCoeff s (j - 2))

/-- Definitional unfolding of `monotonicNu`. -/
theorem monotonicNu_def (s j : ℕ) :
    monotonicNu s j = -(monotonicBCoeff s j / monotonicBCoeff s (j - 2)) :=
  rfl

/-- Evaluation of `monotonicNu` at `j = 0`. -/
@[simp, grind =]
theorem monotonicNu_zero (s : ℕ) : monotonicNu s 0 = -1 := by
  rw [monotonicNu_def]
  simp

/-- Three-term internal stage derivative coefficient `\tilde μ_j = 2 w_1 (b_j / b_{j-1})`. -/
noncomputable def monotonicTildeMu (s j : ℕ) : ℝ :=
  2 * monotonicW1 s * (monotonicBCoeff s j / monotonicBCoeff s (j - 1))

/-- Definitional unfolding of `monotonicTildeMu`. -/
theorem monotonicTildeMu_def (s j : ℕ) :
    monotonicTildeMu s j =
      2 * monotonicW1 s * (monotonicBCoeff s j / monotonicBCoeff s (j - 1)) :=
  rfl

/-- Evaluation of `monotonicTildeMu` at `j = 0`. -/
@[simp, grind =]
theorem monotonicTildeMu_zero (s : ℕ) : monotonicTildeMu s 0 = 2 * monotonicW1 s := by
  rw [monotonicTildeMu_def]
  simp

end MethodParameters

end Papers.arxiv_2504_00323
