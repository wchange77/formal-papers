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

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2504_00323.StageNodes

import PaperLib.Analysis.SpecialFunctions.ChebyshevIntegral
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Polynomial.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Algebra.Polynomial

/-!
# Stability Polynomials, Internal Stage Polynomials, and Error Constants

This module formalizes the stability polynomial `R_s` and internal stage polynomials `\tilde R_j`
of the `s`-stage second-order monotonic Runge–Kutta–Chebyshev methods (`arXiv:2504.00323v1`,
Sections 2–3), proving:

* The derivative identity `R_s' = \tilde R_{s-1} = b_{s-1}(1 + T_{s-1}(w₀ + w_1 x))`, left-endpoint
  vanishing `R_s(-ρ_s) = 0`, and integral representation
  `R_s(x) = b_{s-1} ∫_{-ρ_s}^x (1 + T_{s-1}(w₀ + w_1 t)) dt`.
* The second-order conditions `R_s(0) = R_s'(0) = R_s''(0) = 1`.
* Strict monotonicity of `R_s` on `[-ρ_s, ∞)` and strict positivity `R_s(x) > 0` with `R_s'(x) ≥ 0`
  on `(-ρ_s, 0]`.
* The decomposition of `R_s` in terms of `\tilde R_s` and `\tilde R_{s-2}`, the three-term
  recurrence for `\tilde R_j`, and the internal stability bound `0 ≤ \tilde R_j(x) < 1` for all
  `j ≥ 1` and `x ∈ [-ρ_s, 0)`.
* The stability error constant `C_s = (1 - R_s'''(0)) / 6`, its general bounds `0 < C_s < 1 / 6`
  for `s ≥ 3`, and its exact three-stage value `C_3 = 1 / 12`.

## Main declarations

* Affine scaling & polynomials:
  `Papers.«arxiv-2504.00323».monotonicShiftArg`,
  `Papers.«arxiv-2504.00323».monotonicShiftPoly`,
  `Papers.«arxiv-2504.00323».monotonicStabilityPoly`,
  `Papers.«arxiv-2504.00323».monotonicStabilityEval`,
  `Papers.«arxiv-2504.00323».monotonicInternalPoly`,
  `Papers.«arxiv-2504.00323».monotonicInternalEval`.
* Derivatives, order conditions, monotonicity & positivity:
  `Papers.«arxiv-2504.00323».derivative_monotonicStabilityPoly`,
  `Papers.«arxiv-2504.00323».deriv_monotonicStabilityEval`,
  `Papers.«arxiv-2504.00323».monotonicStabilityEval_neg_rho`,
  `Papers.«arxiv-2504.00323».integral_monotonicInternalEval_pred`,
  `Papers.«arxiv-2504.00323».monotonicStabilityEval_zero`,
  `Papers.«arxiv-2504.00323».deriv_monotonicStabilityEval_zero`,
  `Papers.«arxiv-2504.00323».iteratedDeriv_two_monotonicStabilityEval_zero`,
  `Papers.«arxiv-2504.00323».deriv_monotonicStabilityEval_nonneg`,
  `Papers.«arxiv-2504.00323».monotonicStabilityEval_strictMonoOn`,
  `Papers.«arxiv-2504.00323».monotonicStabilityEval_pos_of_mem_Ioc`,
  `Papers.«arxiv-2504.00323».monotonicStabilityEval_le_one_of_mem_Icc`.
* Recurrence, internal stability & error constant:
  `Papers.«arxiv-2504.00323».monotonicStabilityPoly_eq_internal`,
  `Papers.«arxiv-2504.00323».monotonicInternalPoly_add_two`,
  `Papers.«arxiv-2504.00323».monotonicInternalEval_mem_Ico`,
  `Papers.«arxiv-2504.00323».monotonicErrorConst`,
  `Papers.«arxiv-2504.00323».monotonicErrorConst_mem_Ioo`,
  `Papers.«arxiv-2504.00323».monotonicErrorConst_three`.

## Source correspondence

* `Monotonic-RK.tex` (`arXiv:2504.00323v1`, Sections 2–3):
  - `\label{cond:mono}`, line 170: `deriv_monotonicStabilityEval_nonneg`,
    `monotonicStabilityEval_pos_of_mem_Ioc`.
  - `\label{cond:order}`, line 178: `monotonicStabilityEval_zero`,
    `deriv_monotonicStabilityEval_zero`, `iteratedDeriv_two_monotonicStabilityEval_zero`.
  - `\label{dRs}`, line 186 and display (18), line 271: `derivative_monotonicStabilityPoly`,
    `deriv_monotonicStabilityEval`, `monotonicInternalEval_pred_eq`.
  - Display (7), line 202 and display on line 210: `monotonicStabilityEval_neg_rho`,
    `integral_monotonicInternalEval_pred`, `monotonicStabilityPoly_eq_alpha`.
  - `\label{Rs1}`, line 224: `monotonicStabilityPoly`, `monotonicStabilityEval_eq`.
  - Display (13), line 239: `monotonicInternalPoly`, `monotonicInternalEval_eq`.
  - `\label{Rs2}`, line 243: `monotonicStabilityPoly_eq_internal`.
  - Display (15), line 248: `monotonicInternalPoly_add_two`.
  - Line 275 (internal stability): `monotonicInternalEval_mem_Ico`.
  - `\label{table1}`, row `s = 3`, line 307 (`C_3`) and line 325 (`C_s`):
    `monotonicErrorConst`, `monotonicErrorConst_mem_Ioo`, `monotonicErrorConst_three`.
-/

@[expose] public section

open scoped Polynomial

namespace Papers.arxiv_2504_00323

/-! ### Section 1: Shifted Chebyshev Argument & Polynomial Definitions -/

section PolynomialDefs

/-- Affine argument map `x ↦ w₀ + w_1 x` mapping `[-ρ_s, 0]` onto `[-1, w₀]`. -/
noncomputable def monotonicShiftArg (s : ℕ) (x : ℝ) : ℝ :=
  monotonicW0 s + monotonicW1 s * x

/-- Definitional unfolding of `monotonicShiftArg`. -/
theorem monotonicShiftArg_def (s : ℕ) (x : ℝ) :
    monotonicShiftArg s x = monotonicW0 s + monotonicW1 s * x :=
  rfl

/-- At `x = 0`, the shifted Chebyshev argument equals `w₀`. -/
@[simp, grind =]
theorem monotonicShiftArg_zero (s : ℕ) : monotonicShiftArg s 0 = monotonicW0 s := by
  simp [monotonicShiftArg_def]

/-- At `x = -ρ_s`, the shifted Chebyshev argument equals `-1` for `s ≥ 3`. -/
theorem monotonicShiftArg_neg_rho {s : ℕ} (hs : 3 ≤ s) :
    monotonicShiftArg s (-monotonicRho s) = -1 := by
  rw [monotonicShiftArg_def]
  linear_combination monotonicW0_sub_monotonicW1_mul_monotonicRho hs

/-- For `s ≥ 3` and `x ∈ [-ρ_s, 0)`, the shifted argument lies in `[-1, w₀)`. -/
theorem monotonicShiftArg_mem_Ico {s : ℕ} (hs : 3 ≤ s) {x : ℝ}
    (hx : x ∈ Set.Ico (-monotonicRho s) 0) :
    monotonicShiftArg s x ∈ Set.Ico (-1) (monotonicW0 s) := by
  have hw1 : 0 < monotonicW1 s := monotonicW1_pos hs
  refine ⟨?_, ?_⟩
  · have hmul : monotonicW1 s * (-monotonicRho s) ≤ monotonicW1 s * x :=
      mul_le_mul_of_nonneg_left hx.1 hw1.le
    rw [monotonicShiftArg_def]
    linarith [monotonicW0_sub_monotonicW1_mul_monotonicRho hs]
  · have hmul : monotonicW1 s * x < 0 := mul_neg_of_pos_of_neg hw1 hx.2
    rw [monotonicShiftArg_def]
    linarith

/-- For `s ≥ 3` and `-ρ_s ≤ x`, the shifted argument satisfies `-1 ≤ w₀ + w_1 x`. -/
theorem neg_one_le_monotonicShiftArg {s : ℕ} (hs : 3 ≤ s) {x : ℝ} (hx : -monotonicRho s ≤ x) :
    -1 ≤ monotonicShiftArg s x := by
  have hw1 : 0 < monotonicW1 s := monotonicW1_pos hs
  have hmul : monotonicW1 s * (-monotonicRho s) ≤ monotonicW1 s * x :=
    mul_le_mul_of_nonneg_left hx hw1.le
  rw [monotonicShiftArg_def]
  linarith [monotonicW0_sub_monotonicW1_mul_monotonicRho hs]

/-- Affine polynomial `w₀ + w_1 X : ℝ[X]`. -/
noncomputable def monotonicShiftPoly (s : ℕ) : ℝ[X] :=
  Polynomial.C (monotonicW0 s) + Polynomial.C (monotonicW1 s) * Polynomial.X

/-- Definitional unfolding of `monotonicShiftPoly`. -/
theorem monotonicShiftPoly_def (s : ℕ) :
    monotonicShiftPoly s =
      Polynomial.C (monotonicW0 s) + Polynomial.C (monotonicW1 s) * Polynomial.X :=
  rfl

/-- Evaluation of `monotonicShiftPoly` at `x : ℝ`. -/
@[simp, grind =]
theorem eval_monotonicShiftPoly (s : ℕ) (x : ℝ) :
    (monotonicShiftPoly s).eval x = monotonicShiftArg s x := by
  simp [monotonicShiftPoly_def, monotonicShiftArg_def]

/-- Derivative of `monotonicShiftPoly`. -/
@[simp, grind =]
theorem derivative_monotonicShiftPoly (s : ℕ) :
    (monotonicShiftPoly s).derivative = Polynomial.C (monotonicW1 s) := by
  simp [monotonicShiftPoly_def]

/-- The stability polynomial `R_s(X) : ℝ[X]` of the `s`-stage second-order monotonic
Runge–Kutta–Chebyshev method. -/
noncomputable def monotonicStabilityPoly (s : ℕ) : ℝ[X] :=
  1 + Polynomial.C (monotonicBCoeff s (s - 1)) * Polynomial.X +
    Polynomial.C (monotonicGamma s) *
      ((Polynomial.Chebyshev.T ℝ s).comp (monotonicShiftPoly s) -
        Polynomial.C ((Polynomial.Chebyshev.T ℝ s).eval (monotonicW0 s))) +
    Polynomial.C (monotonicDelta s) *
      ((Polynomial.Chebyshev.T ℝ (s - 2 : ℕ)).comp (monotonicShiftPoly s) -
        Polynomial.C ((Polynomial.Chebyshev.T ℝ (s - 2 : ℕ)).eval (monotonicW0 s)))

/-- Definitional unfolding of `monotonicStabilityPoly`. -/
theorem monotonicStabilityPoly_def (s : ℕ) :
    monotonicStabilityPoly s =
      1 + Polynomial.C (monotonicBCoeff s (s - 1)) * Polynomial.X +
        Polynomial.C (monotonicGamma s) *
          ((Polynomial.Chebyshev.T ℝ s).comp (monotonicShiftPoly s) -
            Polynomial.C ((Polynomial.Chebyshev.T ℝ s).eval (monotonicW0 s))) +
        Polynomial.C (monotonicDelta s) *
          ((Polynomial.Chebyshev.T ℝ (s - 2 : ℕ)).comp (monotonicShiftPoly s) -
            Polynomial.C ((Polynomial.Chebyshev.T ℝ (s - 2 : ℕ)).eval (monotonicW0 s))) :=
  rfl

/-- Equivalent antiderivative form
`R_s(X) = α_s + b_{s-1} X + γ_s T_s(w₀ + w_1 X) + δ_s T_{s-2}(w₀ + w_1 X)` for `s ≥ 3`. -/
theorem monotonicStabilityPoly_eq_alpha {s : ℕ} (hs : 3 ≤ s) :
    monotonicStabilityPoly s =
      Polynomial.C (monotonicAlpha s) + Polynomial.C (monotonicBCoeff s (s - 1)) * Polynomial.X +
        Polynomial.C (monotonicGamma s) *
          (Polynomial.Chebyshev.T ℝ s).comp (monotonicShiftPoly s) +
        Polynomial.C (monotonicDelta s) *
          (Polynomial.Chebyshev.T ℝ (s - 2 : ℕ)).comp (monotonicShiftPoly s) := by
  rw [monotonicStabilityPoly_def, monotonicAlpha_eq_one_sub hs]
  simp only [Polynomial.C_sub, Polynomial.C_mul, Polynomial.C_1]
  ring

/-- Real evaluation `R_s(x)` of the `s`-stage monotonic stability polynomial. -/
noncomputable def monotonicStabilityEval (s : ℕ) (x : ℝ) : ℝ :=
  (monotonicStabilityPoly s).eval x

/-- Definitional unfolding of `monotonicStabilityEval`. -/
theorem monotonicStabilityEval_def (s : ℕ) (x : ℝ) :
    monotonicStabilityEval s x = (monotonicStabilityPoly s).eval x :=
  rfl

/-- Explicit evaluation formula for `monotonicStabilityEval s x`. -/
theorem monotonicStabilityEval_eq (s : ℕ) (x : ℝ) :
    monotonicStabilityEval s x =
      1 + monotonicBCoeff s (s - 1) * x +
        monotonicGamma s *
          ((Polynomial.Chebyshev.T ℝ s).eval (monotonicShiftArg s x) -
            (Polynomial.Chebyshev.T ℝ s).eval (monotonicW0 s)) +
        monotonicDelta s *
          ((Polynomial.Chebyshev.T ℝ (s - 2 : ℕ)).eval (monotonicShiftArg s x) -
            (Polynomial.Chebyshev.T ℝ (s - 2 : ℕ)).eval (monotonicW0 s)) := by
  simp [monotonicStabilityEval_def, monotonicStabilityPoly_def]

/-- The `j`-th internal stage stability polynomial
`\tilde R_j(X) = 1 + b_j(T_j(w₀ + w_1 X) - T_j(w₀))`. -/
noncomputable def monotonicInternalPoly (s j : ℕ) : ℝ[X] :=
  1 + Polynomial.C (monotonicBCoeff s j) *
    ((Polynomial.Chebyshev.T ℝ j).comp (monotonicShiftPoly s) -
      Polynomial.C ((Polynomial.Chebyshev.T ℝ j).eval (monotonicW0 s)))

/-- Definitional unfolding of `monotonicInternalPoly`. -/
theorem monotonicInternalPoly_def (s j : ℕ) :
    monotonicInternalPoly s j =
      1 + Polynomial.C (monotonicBCoeff s j) *
        ((Polynomial.Chebyshev.T ℝ j).comp (monotonicShiftPoly s) -
          Polynomial.C ((Polynomial.Chebyshev.T ℝ j).eval (monotonicW0 s))) :=
  rfl

/-- Zeroth internal stage polynomial `\tilde R_0(X) = 1`. -/
@[simp, grind =]
theorem monotonicInternalPoly_zero (s : ℕ) : monotonicInternalPoly s 0 = 1 := by
  simp [monotonicInternalPoly_def]

/-- Real evaluation `\tilde R_j(x)` of the `j`-th internal stage polynomial. -/
noncomputable def monotonicInternalEval (s j : ℕ) (x : ℝ) : ℝ :=
  (monotonicInternalPoly s j).eval x

/-- Definitional unfolding of `monotonicInternalEval`. -/
theorem monotonicInternalEval_def (s j : ℕ) (x : ℝ) :
    monotonicInternalEval s j x = (monotonicInternalPoly s j).eval x :=
  rfl

/-- Zeroth internal stage evaluation `\tilde R_0(x) = 1`. -/
@[simp, grind =]
theorem monotonicInternalEval_zero (s : ℕ) (x : ℝ) : monotonicInternalEval s 0 x = 1 := by
  simp [monotonicInternalEval_def]

/-- Explicit evaluation formula for `monotonicInternalEval s j x`. -/
theorem monotonicInternalEval_eq (s j : ℕ) (x : ℝ) :
    monotonicInternalEval s j x =
      1 + monotonicBCoeff s j *
        ((Polynomial.Chebyshev.T ℝ j).eval (monotonicShiftArg s x) -
          (Polynomial.Chebyshev.T ℝ j).eval (monotonicW0 s)) := by
  simp [monotonicInternalEval_def, monotonicInternalPoly_def]

/-- First internal stage evaluation `\tilde R_1(x) = 1 + c_1 x`. -/
theorem monotonicInternalEval_one (s : ℕ) (x : ℝ) :
    monotonicInternalEval s 1 x = 1 + monotonicNode s 1 * x := by
  rw [monotonicInternalEval_eq, monotonicNode_one]
  simp only [Nat.cast_one, Polynomial.Chebyshev.T_one, Polynomial.eval_X, monotonicShiftArg_def]
  ring

/-- Identity `\tilde R_{s-1}(x) = b_{s-1}(1 + T_{s-1}(w₀ + w_1 x))` for `s ≥ 3`. -/
theorem monotonicInternalEval_pred_eq {s : ℕ} (hs : 3 ≤ s) (x : ℝ) :
    monotonicInternalEval s (s - 1) x =
      monotonicBCoeff s (s - 1) *
        (1 + (Polynomial.Chebyshev.T ℝ (s - 1 : ℕ)).eval (monotonicShiftArg s x)) := by
  have hb := monotonicBCoeff_mul_one_add hs (s - 1)
  rw [monotonicInternalEval_eq]
  linear_combination -hb

end PolynomialDefs

/-! ### Section 2: Derivative Identities, Order Conditions & Monotonicity -/

section MonotonicityAndOrder

/-- Polynomial derivative identity `R_s' = \tilde R_{s-1}` for `s ≥ 3`. -/
theorem derivative_monotonicStabilityPoly {s : ℕ} (hs : 3 ≤ s) :
    (monotonicStabilityPoly s).derivative = monotonicInternalPoly s (s - 1) := by
  have hs_real : (3 : ℝ) ≤ s := by exact_mod_cast hs
  have hs_ne : (s : ℝ) ≠ 0 := by linarith
  have hs2_ne : (s : ℝ) - 2 ≠ 0 := by linarith
  have hrec := Polynomial.Chebyshev.natCast_mul_derivative_T_add_two_sub ℝ (s - 2)
  have hm_cast : ((s - 2 : ℕ) : ℝ[X]) = (s : ℝ[X]) - 2 := by
    rw [Nat.cast_sub (by omega : 2 ≤ s), Nat.cast_ofNat]
  rw [show ((s - 2 : ℕ) : ℤ) + 2 = (s : ℤ) by omega,
    show ((s - 2 : ℕ) : ℤ) + 1 = ((s - 1 : ℕ) : ℤ) by omega, hm_cast] at hrec
  have hlin :
      Polynomial.C (1 / (2 * (s : ℝ))) * (Polynomial.Chebyshev.T ℝ s).derivative -
        Polynomial.C (1 / (2 * ((s : ℝ) - 2))) *
          (Polynomial.Chebyshev.T ℝ (s - 2 : ℕ)).derivative =
      Polynomial.Chebyshev.T ℝ (s - 1 : ℕ) := by
    apply mul_left_cancel₀ (Polynomial.C_ne_zero.mpr
      (mul_ne_zero (mul_ne_zero two_ne_zero hs_ne) hs2_ne))
    have hs_C : (s : ℝ[X]) = Polynomial.C (s : ℝ) := (Polynomial.C_eq_natCast s).symm
    have h2_C : (2 : ℝ[X]) = Polynomial.C 2 := rfl
    have hs2_C : (s : ℝ[X]) - 2 = Polynomial.C ((s : ℝ) - 2) := by
      rw [hs_C, h2_C, ← Polynomial.C_sub]
    have hcoeff1 :
        Polynomial.C (2 * (s : ℝ) * ((s : ℝ) - 2)) * Polynomial.C (1 / (2 * (s : ℝ))) =
          (s : ℝ[X]) - 2 := by
      rw [hs2_C, ← Polynomial.C_mul]
      congr 1
      field_simp [hs_ne]
    have hcoeff2 :
        Polynomial.C (2 * (s : ℝ) * ((s : ℝ) - 2)) *
            Polynomial.C (1 / (2 * ((s : ℝ) - 2))) =
          (s : ℝ[X]) - 2 + 2 := by
      rw [show (s : ℝ[X]) - 2 + 2 = (s : ℝ[X]) by ring, hs_C, ← Polynomial.C_mul]
      congr 1
      field_simp [hs2_ne]
    have hcoeff3 :
        Polynomial.C (2 * (s : ℝ) * ((s : ℝ) - 2)) =
          2 * ((s : ℝ[X]) - 2) * ((s : ℝ[X]) - 2 + 2) := by
      rw [show (s : ℝ[X]) - 2 + 2 = (s : ℝ[X]) by ring, hs2_C, h2_C, hs_C,
        ← Polynomial.C_mul, ← Polynomial.C_mul]
      congr 1
      ring
    calc
      Polynomial.C (2 * (s : ℝ) * ((s : ℝ) - 2)) *
          (Polynomial.C (1 / (2 * (s : ℝ))) * (Polynomial.Chebyshev.T ℝ s).derivative -
            Polynomial.C (1 / (2 * ((s : ℝ) - 2))) *
              (Polynomial.Chebyshev.T ℝ (s - 2 : ℕ)).derivative)
        = (Polynomial.C (2 * (s : ℝ) * ((s : ℝ) - 2)) * Polynomial.C (1 / (2 * (s : ℝ)))) *
            (Polynomial.Chebyshev.T ℝ s).derivative -
          (Polynomial.C (2 * (s : ℝ) * ((s : ℝ) - 2)) *
            Polynomial.C (1 / (2 * ((s : ℝ) - 2)))) *
            (Polynomial.Chebyshev.T ℝ (s - 2 : ℕ)).derivative := by ring
      _ = ((s : ℝ[X]) - 2) * (Polynomial.Chebyshev.T ℝ s).derivative -
            ((s : ℝ[X]) - 2 + 2) *
              (Polynomial.Chebyshev.T ℝ (s - 2 : ℕ)).derivative := by
            rw [hcoeff1, hcoeff2]
      _ = 2 * ((s : ℝ[X]) - 2) * ((s : ℝ[X]) - 2 + 2) *
            Polynomial.Chebyshev.T ℝ (s - 1 : ℕ) := hrec
      _ = Polynomial.C (2 * (s : ℝ) * ((s : ℝ) - 2)) *
            Polynomial.Chebyshev.T ℝ (s - 1 : ℕ) := by rw [hcoeff3]
  have hcomp := congrArg (fun p : ℝ[X] ↦ p.comp (monotonicShiftPoly s)) hlin
  simp only [Polynomial.sub_comp, Polynomial.mul_comp, Polynomial.C_comp] at hcomp
  have hw1_ne : monotonicW1 s ≠ 0 := monotonicW1_ne_zero hs
  have hgam :
      Polynomial.C (monotonicGamma s) * Polynomial.C (monotonicW1 s) =
        Polynomial.C (monotonicBCoeff s (s - 1)) * Polynomial.C (1 / (2 * (s : ℝ))) := by
    rw [← Polynomial.C_mul, ← Polynomial.C_mul]
    congr 1
    rw [monotonicGamma_def]
    field_simp [hw1_ne, hs_ne]
  have hdel :
      Polynomial.C (monotonicDelta s) * Polynomial.C (monotonicW1 s) =
        -(Polynomial.C (monotonicBCoeff s (s - 1)) *
          Polynomial.C (1 / (2 * ((s : ℝ) - 2)))) := by
    rw [← Polynomial.C_mul, ← Polynomial.C_mul, ← Polynomial.C_neg]
    congr 1
    rw [monotonicDelta_def]
    field_simp [hw1_ne, hs2_ne]
  rw [monotonicStabilityPoly_def, monotonicInternalPoly_def]
  simp only [Polynomial.derivative_add, Polynomial.derivative_sub, Polynomial.derivative_one,
    Polynomial.derivative_C_mul, Polynomial.derivative_X, Polynomial.derivative_C,
    Polynomial.derivative_comp, derivative_monotonicShiftPoly, mul_one, zero_add, sub_zero]
  rw [← mul_assoc (Polynomial.C (monotonicGamma s)), hgam,
    ← mul_assoc (Polynomial.C (monotonicDelta s)), hdel]
  have hfactor :
      Polynomial.C (monotonicBCoeff s (s - 1)) +
          Polynomial.C (monotonicBCoeff s (s - 1)) * Polynomial.C (1 / (2 * (s : ℝ))) *
            (Polynomial.Chebyshev.T ℝ s).derivative.comp (monotonicShiftPoly s) +
          -(Polynomial.C (monotonicBCoeff s (s - 1)) *
            Polynomial.C (1 / (2 * ((s : ℝ) - 2)))) *
            (Polynomial.Chebyshev.T ℝ (s - 2 : ℕ)).derivative.comp (monotonicShiftPoly s) =
        Polynomial.C (monotonicBCoeff s (s - 1)) *
          (1 +
            (Polynomial.C (1 / (2 * (s : ℝ))) *
                (Polynomial.Chebyshev.T ℝ s).derivative.comp (monotonicShiftPoly s) -
              Polynomial.C (1 / (2 * ((s : ℝ) - 2))) *
                (Polynomial.Chebyshev.T ℝ (s - 2 : ℕ)).derivative.comp
                  (monotonicShiftPoly s))) := by
    ring
  rw [hfactor, hcomp]
  have h1 :
      Polynomial.C (monotonicBCoeff s (s - 1)) *
        (1 + Polynomial.C ((Polynomial.Chebyshev.T ℝ (s - 1 : ℕ)).eval (monotonicW0 s))) = 1 := by
    rw [← Polynomial.C_1, ← Polynomial.C_add, ← Polynomial.C_mul]
    congr 1
    exact monotonicBCoeff_mul_one_add hs (s - 1)
  linear_combination h1

/-- Pointwise derivative `R_s'(x) = \tilde R_{s-1}(x)` for `s ≥ 3`. -/
theorem deriv_monotonicStabilityEval {s : ℕ} (hs : 3 ≤ s) (x : ℝ) :
    deriv (monotonicStabilityEval s) x = monotonicInternalEval s (s - 1) x := by
  have hd : HasDerivAt (monotonicStabilityEval s)
      ((monotonicStabilityPoly s).derivative.eval x) x :=
    (monotonicStabilityPoly s).hasDerivAt x
  rw [hd.deriv, derivative_monotonicStabilityPoly hs, monotonicInternalEval_def]

private lemma eval_chebyshev_T_neg_one (n : ℕ) :
    (Polynomial.Chebyshev.T ℝ n).eval (-1) = (-1 : ℝ) ^ n := by
  have hcos := Polynomial.Chebyshev.T_real_cos Real.pi (n : ℤ)
  rw [Real.cos_pi, Real.cos_int_mul_pi, zpow_natCast] at hcos
  exact hcos

/-- Left-endpoint vanishing `R_s(-ρ_s) = 0` for `s ≥ 3`. -/
theorem monotonicStabilityEval_neg_rho {s : ℕ} (hs : 3 ≤ s) :
    monotonicStabilityEval s (-monotonicRho s) = 0 := by
  have hs_real : (3 : ℝ) ≤ s := by exact_mod_cast hs
  have hs_ne : (s : ℝ) ≠ 0 := by linarith
  have hs2_ne : (s : ℝ) - 2 ≠ 0 := by linarith
  have hw1_ne : monotonicW1 s ≠ 0 := monotonicW1_ne_zero hs
  rw [monotonicStabilityEval_def, monotonicStabilityPoly_eq_alpha hs]
  simp only [Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_mul, Polynomial.eval_X,
    Polynomial.eval_comp, eval_monotonicShiftPoly]
  rw [monotonicShiftArg_neg_rho hs, eval_chebyshev_T_neg_one, eval_chebyshev_T_neg_one,
    monotonicAlpha_def, monotonicGamma_def, monotonicDelta_def, monotonicRho_def]
  have hpow : (-1 : ℝ) ^ (s - 2) = (-1 : ℝ) ^ s := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hs
    rw [show k + 3 - 2 = k + 1 by omega]
    conv_rhs => rw [show k + 3 = k + 1 + 2 by omega, pow_add]
    norm_num
  rw [hpow]
  field_simp [hw1_ne, hs_ne, hs2_ne]
  ring

/-- Antiderivative representation
`R_s(x) = b_{s-1} ∫_{-ρ_s}^x (1 + T_{s-1}(w₀ + w_1 t)) dt` for `s ≥ 3`. -/
theorem integral_monotonicInternalEval_pred {s : ℕ} (hs : 3 ≤ s) (x : ℝ) :
    monotonicStabilityEval s x =
      monotonicBCoeff s (s - 1) *
        ∫ t in (-monotonicRho s)..x,
          (1 + (Polynomial.Chebyshev.T ℝ (s - 1 : ℕ)).eval (monotonicShiftArg s t)) := by
  have hderiv :
      ∀ t ∈ Set.uIcc (-monotonicRho s) x,
        HasDerivAt (monotonicStabilityEval s)
          (monotonicBCoeff s (s - 1) *
            (1 + (Polynomial.Chebyshev.T ℝ (s - 1 : ℕ)).eval (monotonicShiftArg s t))) t := by
    intro t _
    have hd := (monotonicStabilityPoly s).hasDerivAt t
    rw [derivative_monotonicStabilityPoly hs] at hd
    rw [← monotonicInternalEval_def, monotonicInternalEval_pred_eq hs t] at hd
    exact hd
  have hint :
      IntervalIntegrable
        (fun t ↦ monotonicBCoeff s (s - 1) *
          (1 + (Polynomial.Chebyshev.T ℝ (s - 1 : ℕ)).eval (monotonicShiftArg s t)))
        MeasureTheory.volume (-monotonicRho s) x := by
    have hcont : Continuous (fun t ↦ monotonicInternalEval s (s - 1) t) := by
      have hfun :
          monotonicInternalEval s (s - 1) = fun t ↦ (monotonicInternalPoly s (s - 1)).eval t :=
        funext fun t ↦ monotonicInternalEval_def s (s - 1) t
      rw [hfun]
      exact (monotonicInternalPoly s (s - 1)).continuous
    have hcont' :
        Continuous (fun t ↦ monotonicBCoeff s (s - 1) *
          (1 + (Polynomial.Chebyshev.T ℝ (s - 1 : ℕ)).eval (monotonicShiftArg s t))) := by
      simpa [monotonicInternalEval_pred_eq hs] using hcont
    exact hcont'.intervalIntegrable _ _
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
  rw [intervalIntegral.integral_const_mul, monotonicStabilityEval_neg_rho hs, sub_zero] at hftc
  exact hftc.symm

/-- Zeroth-order condition `R_s(0) = 1` for every stage count `s`. -/
@[simp, grind =]
theorem monotonicStabilityEval_zero (s : ℕ) : monotonicStabilityEval s 0 = 1 := by
  simp [monotonicStabilityEval_eq]

/-- First-order condition `R_s'(0) = 1` for `s ≥ 3`. -/
theorem deriv_monotonicStabilityEval_zero {s : ℕ} (hs : 3 ≤ s) :
    deriv (monotonicStabilityEval s) 0 = 1 := by
  rw [deriv_monotonicStabilityEval hs 0, monotonicInternalEval_pred_eq hs 0,
    monotonicShiftArg_zero]
  exact monotonicBCoeff_mul_one_add hs (s - 1)

/-- Second-order condition `R_s''(0) = 1` for `s ≥ 3`. -/
theorem iteratedDeriv_two_monotonicStabilityEval_zero {s : ℕ} (hs : 3 ≤ s) :
    iteratedDeriv 2 (monotonicStabilityEval s) 0 = 1 := by
  have hd1 : deriv (monotonicStabilityEval s) = monotonicInternalEval s (s - 1) :=
    funext (deriv_monotonicStabilityEval hs)
  have hd2 :
      HasDerivAt (monotonicInternalEval s (s - 1))
        ((monotonicInternalPoly s (s - 1)).derivative.eval 0) 0 :=
    (monotonicInternalPoly s (s - 1)).hasDerivAt 0
  rw [iteratedDeriv_succ, iteratedDeriv_one, hd1, hd2.deriv, monotonicInternalPoly_def]
  simp only [Polynomial.derivative_add, Polynomial.derivative_one, Polynomial.derivative_C_mul,
    Polynomial.derivative_sub, Polynomial.derivative_comp, derivative_monotonicShiftPoly,
    Polynomial.derivative_C, sub_zero, zero_add, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_comp, eval_monotonicShiftPoly, monotonicShiftArg_zero]
  have hprod := monotonicBCoeff_mul_monotonicW1_mul_deriv hs
  linarith

/-- Nonnegativity of `R_s'(x)` on `[-ρ_s, ∞)` for `s ≥ 3`. -/
theorem deriv_monotonicStabilityEval_nonneg {s : ℕ} (hs : 3 ≤ s) {x : ℝ}
    (hx : -monotonicRho s ≤ x) :
    0 ≤ deriv (monotonicStabilityEval s) x := by
  rw [deriv_monotonicStabilityEval hs x, monotonicInternalEval_pred_eq hs x]
  exact mul_nonneg (monotonicBCoeff_pos hs (s - 1)).le
    (nonneg_one_add_eval_chebyshev_T (s - 1) (neg_one_le_monotonicShiftArg hs hx))

/-- Strict monotonicity of the stability polynomial `R_s` on `[-ρ_s, ∞)` for `s ≥ 3`. -/
theorem monotonicStabilityEval_strictMonoOn {s : ℕ} (hs : 3 ≤ s) :
    StrictMonoOn (monotonicStabilityEval s) (Set.Ici (-monotonicRho s)) := by
  have hcont : ContinuousOn (monotonicStabilityEval s) (Set.Ici (-monotonicRho s)) := by
    have hfun : monotonicStabilityEval s = fun x ↦ (monotonicStabilityPoly s).eval x :=
      funext (monotonicStabilityEval_def s)
    rw [hfun]
    exact (monotonicStabilityPoly s).continuous.continuousOn
  have hmono : MonotoneOn (monotonicStabilityEval s) (Set.Ici (-monotonicRho s)) :=
    monotoneOn_of_deriv_nonneg (convex_Ici (-monotonicRho s)) hcont
      (fun x _ ↦ ((monotonicStabilityPoly s).differentiableAt).differentiableWithinAt)
      (fun x hx ↦ deriv_monotonicStabilityEval_nonneg hs (le_of_lt (by simpa using hx)))
  intro x hx y hy hxy
  rcases lt_or_eq_of_le (hmono hx hy hxy.le) with hlt | heq
  · exact hlt
  · exfalso
    have hconst : ∀ z ∈ Set.Icc x y, monotonicStabilityEval s z = monotonicStabilityEval s x := by
      intro z hz
      have hxz : x ≤ z := hz.1
      have hzy : z ≤ y := hz.2
      have h1 := hmono hx (le_trans hx hxz) hxz
      have h2 := hmono (le_trans hx hxz) hy hzy
      linarith
    have hderiv_zero : ∀ z ∈ Set.Ioo x y, deriv (monotonicStabilityEval s) z = 0 := by
      intro z hz
      have hnhds : Set.Ioo x y ∈ nhds z := Ioo_mem_nhds hz.1 hz.2
      have hev : monotonicStabilityEval s =ᶠ[nhds z] fun _ ↦ monotonicStabilityEval s x := by
        filter_upwards [hnhds] with w hw
        exact hconst w ⟨hw.1.le, hw.2.le⟩
      rw [hev.deriv_eq, deriv_const]
    have hroots : ∀ z ∈ Set.Ioo x y,
        Polynomial.IsRoot (monotonicStabilityPoly s).derivative z := by
      intro z hz
      rw [Polynomial.IsRoot.def, ← ((monotonicStabilityPoly s).hasDerivAt z).deriv]
      exact hderiv_zero z hz
    have hpoly_zero : (monotonicStabilityPoly s).derivative = 0 :=
      Polynomial.eq_zero_of_infinite_isRoot (monotonicStabilityPoly s).derivative
        ((Set.Ioo_infinite hxy).mono fun z hz ↦ hroots z hz)
    have hd0 :
        HasDerivAt (monotonicStabilityEval s) ((monotonicStabilityPoly s).derivative.eval 0) 0 :=
      (monotonicStabilityPoly s).hasDerivAt 0
    have h0 : deriv (monotonicStabilityEval s) 0 = 0 := by
      rw [hd0.deriv, hpoly_zero, Polynomial.eval_zero]
    linarith [deriv_monotonicStabilityEval_zero hs]

/-- Key positivity condition `R_s(x) > 0` for all `x ∈ (-ρ_s, 0]` when `s ≥ 3`. -/
theorem monotonicStabilityEval_pos_of_mem_Ioc {s : ℕ} (hs : 3 ≤ s) {x : ℝ}
    (hx : x ∈ Set.Ioc (-monotonicRho s) 0) :
    0 < monotonicStabilityEval s x := by
  have hlt := monotonicStabilityEval_strictMonoOn hs le_rfl hx.1.le hx.1
  rwa [monotonicStabilityEval_neg_rho hs] at hlt

/-- Upper bound `R_s(x) ≤ 1` for all `x ∈ [-ρ_s, 0]` when `s ≥ 3`. -/
theorem monotonicStabilityEval_le_one_of_mem_Icc {s : ℕ} (hs : 3 ≤ s) {x : ℝ}
    (hx : x ∈ Set.Icc (-monotonicRho s) 0) :
    monotonicStabilityEval s x ≤ 1 := by
  have hle := (monotonicStabilityEval_strictMonoOn hs).monotoneOn hx.1
    (by linarith [monotonicRho_pos hs] : (-monotonicRho s : ℝ) ≤ 0) hx.2
  rwa [monotonicStabilityEval_zero] at hle

end MonotonicityAndOrder

/-! ### Section 3: Recurrence Decomposition, Internal Stability & Error Constant -/

section RecurrenceAndErrorConstant

/-- Decomposition of `R_s` in terms of `\tilde R_s` and `\tilde R_{s-2}` for `s ≥ 3`. -/
theorem monotonicStabilityPoly_eq_internal {s : ℕ} (hs : 3 ≤ s) :
    monotonicStabilityPoly s =
      1 + Polynomial.C (monotonicBCoeff s (s - 1)) * Polynomial.X +
        Polynomial.C (monotonicGamma s / monotonicBCoeff s s) *
          (monotonicInternalPoly s s - 1) +
        Polynomial.C (monotonicDelta s / monotonicBCoeff s (s - 2)) *
          (monotonicInternalPoly s (s - 2) - 1) := by
  have hbs : monotonicBCoeff s s ≠ 0 := monotonicBCoeff_ne_zero hs s
  have hbs2 : monotonicBCoeff s (s - 2) ≠ 0 := monotonicBCoeff_ne_zero hs (s - 2)
  have h1 :
      Polynomial.C (monotonicGamma s / monotonicBCoeff s s) *
          Polynomial.C (monotonicBCoeff s s) =
        Polynomial.C (monotonicGamma s) := by
    rw [← Polynomial.C_mul, div_mul_cancel₀ _ hbs]
  have h2 :
      Polynomial.C (monotonicDelta s / monotonicBCoeff s (s - 2)) *
          Polynomial.C (monotonicBCoeff s (s - 2)) =
        Polynomial.C (monotonicDelta s) := by
    rw [← Polynomial.C_mul, div_mul_cancel₀ _ hbs2]
  rw [monotonicStabilityPoly_def, monotonicInternalPoly_def, monotonicInternalPoly_def]
  simp only [add_sub_cancel_left]
  calc
    1 + Polynomial.C (monotonicBCoeff s (s - 1)) * Polynomial.X +
        Polynomial.C (monotonicGamma s) *
          ((Polynomial.Chebyshev.T ℝ s).comp (monotonicShiftPoly s) -
            Polynomial.C ((Polynomial.Chebyshev.T ℝ s).eval (monotonicW0 s))) +
        Polynomial.C (monotonicDelta s) *
          ((Polynomial.Chebyshev.T ℝ (s - 2 : ℕ)).comp (monotonicShiftPoly s) -
            Polynomial.C ((Polynomial.Chebyshev.T ℝ (s - 2 : ℕ)).eval (monotonicW0 s)))
      = 1 + Polynomial.C (monotonicBCoeff s (s - 1)) * Polynomial.X +
          (Polynomial.C (monotonicGamma s / monotonicBCoeff s s) *
            Polynomial.C (monotonicBCoeff s s)) *
            ((Polynomial.Chebyshev.T ℝ s).comp (monotonicShiftPoly s) -
              Polynomial.C ((Polynomial.Chebyshev.T ℝ s).eval (monotonicW0 s))) +
          (Polynomial.C (monotonicDelta s / monotonicBCoeff s (s - 2)) *
            Polynomial.C (monotonicBCoeff s (s - 2))) *
            ((Polynomial.Chebyshev.T ℝ (s - 2 : ℕ)).comp (monotonicShiftPoly s) -
              Polynomial.C ((Polynomial.Chebyshev.T ℝ (s - 2 : ℕ)).eval (monotonicW0 s))) := by
          rw [h1, h2]
    _ = 1 + Polynomial.C (monotonicBCoeff s (s - 1)) * Polynomial.X +
          Polynomial.C (monotonicGamma s / monotonicBCoeff s s) *
            (Polynomial.C (monotonicBCoeff s s) *
              ((Polynomial.Chebyshev.T ℝ s).comp (monotonicShiftPoly s) -
                Polynomial.C ((Polynomial.Chebyshev.T ℝ s).eval (monotonicW0 s)))) +
          Polynomial.C (monotonicDelta s / monotonicBCoeff s (s - 2)) *
            (Polynomial.C (monotonicBCoeff s (s - 2)) *
              ((Polynomial.Chebyshev.T ℝ (s - 2 : ℕ)).comp (monotonicShiftPoly s) -
                Polynomial.C ((Polynomial.Chebyshev.T ℝ (s - 2 : ℕ)).eval (monotonicW0 s)))) := by
          ring

/-- Three-term recurrence relation for the internal stage polynomials `\tilde R_{j+2}` when
`s ≥ 3`. -/
theorem monotonicInternalPoly_add_two {s : ℕ} (hs : 3 ≤ s) (j : ℕ) :
    monotonicInternalPoly s (j + 2) =
      1 + Polynomial.C (monotonicMu s (j + 2)) * (monotonicInternalPoly s (j + 1) - 1) +
        Polynomial.C (monotonicNu s (j + 2)) * (monotonicInternalPoly s j - 1) +
        Polynomial.C (monotonicTildeMu s (j + 2)) * Polynomial.X *
          (monotonicInternalPoly s (j + 1) - Polynomial.C (monotonicBCoeff s (j + 1))) := by
  have hbj : monotonicBCoeff s j ≠ 0 := monotonicBCoeff_ne_zero hs j
  have hbj1 : monotonicBCoeff s (j + 1) ≠ 0 := monotonicBCoeff_ne_zero hs (j + 1)
  have hTrec := Polynomial.Chebyshev.T_add_two ℝ (j : ℤ)
  have hTrec_comp := congrArg (fun p : ℝ[X] ↦ p.comp (monotonicShiftPoly s)) hTrec
  simp only [Polynomial.sub_comp, Polynomial.mul_comp, Polynomial.ofNat_comp,
    Polynomial.X_comp] at hTrec_comp
  have hTrec_w0 := congrArg (Polynomial.eval (monotonicW0 s)) hTrec
  simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_ofNat,
    Polynomial.eval_X] at hTrec_w0
  rw [show (j : ℤ) + 2 = ((j + 2 : ℕ) : ℤ) by push_cast; ring,
    show (j : ℤ) + 1 = ((j + 1 : ℕ) : ℤ) by push_cast; ring] at hTrec_comp hTrec_w0
  have hsub1 :
      monotonicInternalPoly s (j + 1) - Polynomial.C (monotonicBCoeff s (j + 1)) =
        Polynomial.C (monotonicBCoeff s (j + 1)) *
          (Polynomial.Chebyshev.T ℝ (j + 1 : ℕ)).comp (monotonicShiftPoly s) := by
    rw [monotonicInternalPoly_def]
    have h1 :
        1 - Polynomial.C (monotonicBCoeff s (j + 1)) *
            Polynomial.C ((Polynomial.Chebyshev.T ℝ (j + 1 : ℕ)).eval (monotonicW0 s)) =
          Polynomial.C (monotonicBCoeff s (j + 1)) := by
      rw [← Polynomial.C_mul, ← Polynomial.C_1, ← Polynomial.C_sub]
      congr 1
      linear_combination one_sub_monotonicBCoeff hs (j + 1)
    linear_combination h1
  rw [hsub1, monotonicInternalPoly_def, monotonicInternalPoly_def, monotonicInternalPoly_def]
  simp only [add_sub_cancel_left, monotonicMu_def, monotonicNu_def, monotonicTildeMu_def,
    Nat.add_sub_cancel, show j + 2 - 1 = j + 1 by omega]
  have hmu :
      Polynomial.C (2 * monotonicW0 s * (monotonicBCoeff s (j + 2) / monotonicBCoeff s (j + 1))) *
          Polynomial.C (monotonicBCoeff s (j + 1)) =
        Polynomial.C (monotonicBCoeff s (j + 2)) * Polynomial.C (2 * monotonicW0 s) := by
    rw [← Polynomial.C_mul, ← Polynomial.C_mul]
    congr 1
    field_simp [hbj1]
  have hnu :
      Polynomial.C (-(monotonicBCoeff s (j + 2) / monotonicBCoeff s j)) *
          Polynomial.C (monotonicBCoeff s j) =
        -Polynomial.C (monotonicBCoeff s (j + 2)) := by
    rw [← Polynomial.C_mul, ← Polynomial.C_neg]
    congr 1
    field_simp [hbj]
  have htmu :
      Polynomial.C (2 * monotonicW1 s * (monotonicBCoeff s (j + 2) / monotonicBCoeff s (j + 1))) *
          Polynomial.X * Polynomial.C (monotonicBCoeff s (j + 1)) =
        Polynomial.C (monotonicBCoeff s (j + 2)) *
          (Polynomial.C (2 * monotonicW1 s) * Polynomial.X) := by
    have hcoeff :
        Polynomial.C (2 * monotonicW1 s * (monotonicBCoeff s (j + 2) / monotonicBCoeff s (j + 1))) *
            Polynomial.C (monotonicBCoeff s (j + 1)) =
          Polynomial.C (monotonicBCoeff s (j + 2)) * Polynomial.C (2 * monotonicW1 s) := by
      rw [← Polynomial.C_mul, ← Polynomial.C_mul]
      congr 1
      field_simp [hbj1]
    calc
      Polynomial.C (2 * monotonicW1 s * (monotonicBCoeff s (j + 2) / monotonicBCoeff s (j + 1))) *
          Polynomial.X * Polynomial.C (monotonicBCoeff s (j + 1))
        = (Polynomial.C (2 * monotonicW1 s *
              (monotonicBCoeff s (j + 2) / monotonicBCoeff s (j + 1))) *
            Polynomial.C (monotonicBCoeff s (j + 1))) * Polynomial.X := by ring
      _ = Polynomial.C (monotonicBCoeff s (j + 2)) *
            (Polynomial.C (2 * monotonicW1 s) * Polynomial.X) := by rw [hcoeff]; ring
  calc
    1 + Polynomial.C (monotonicBCoeff s (j + 2)) *
        ((Polynomial.Chebyshev.T ℝ (j + 2 : ℕ)).comp (monotonicShiftPoly s) -
          Polynomial.C ((Polynomial.Chebyshev.T ℝ (j + 2 : ℕ)).eval (monotonicW0 s)))
      = 1 + Polynomial.C (monotonicBCoeff s (j + 2)) *
          ((2 * monotonicShiftPoly s *
              (Polynomial.Chebyshev.T ℝ (j + 1 : ℕ)).comp (monotonicShiftPoly s) -
            (Polynomial.Chebyshev.T ℝ (j : ℕ)).comp (monotonicShiftPoly s)) -
            Polynomial.C (2 * monotonicW0 s *
                (Polynomial.Chebyshev.T ℝ (j + 1 : ℕ)).eval (monotonicW0 s) -
              (Polynomial.Chebyshev.T ℝ (j : ℕ)).eval (monotonicW0 s))) := by
          rw [hTrec_comp, hTrec_w0, Nat.cast_ofNat]
    _ = 1 + (Polynomial.C (monotonicBCoeff s (j + 2)) * Polynomial.C (2 * monotonicW0 s)) *
            ((Polynomial.Chebyshev.T ℝ (j + 1 : ℕ)).comp (monotonicShiftPoly s) -
              Polynomial.C ((Polynomial.Chebyshev.T ℝ (j + 1 : ℕ)).eval (monotonicW0 s))) +
          (-Polynomial.C (monotonicBCoeff s (j + 2))) *
            ((Polynomial.Chebyshev.T ℝ (j : ℕ)).comp (monotonicShiftPoly s) -
              Polynomial.C ((Polynomial.Chebyshev.T ℝ (j : ℕ)).eval (monotonicW0 s))) +
          (Polynomial.C (monotonicBCoeff s (j + 2)) *
            (Polynomial.C (2 * monotonicW1 s) * Polynomial.X)) *
            (Polynomial.Chebyshev.T ℝ (j + 1 : ℕ)).comp (monotonicShiftPoly s) := by
          rw [monotonicShiftPoly_def]
          simp only [Polynomial.C_mul, Polynomial.C_sub, Polynomial.C_ofNat]
          ring
    _ = 1 +
          Polynomial.C (2 * monotonicW0 s *
              (monotonicBCoeff s (j + 2) / monotonicBCoeff s (j + 1))) *
            (Polynomial.C (monotonicBCoeff s (j + 1)) *
              ((Polynomial.Chebyshev.T ℝ (j + 1 : ℕ)).comp (monotonicShiftPoly s) -
                Polynomial.C ((Polynomial.Chebyshev.T ℝ (j + 1 : ℕ)).eval (monotonicW0 s)))) +
          Polynomial.C (-(monotonicBCoeff s (j + 2) / monotonicBCoeff s j)) *
            (Polynomial.C (monotonicBCoeff s j) *
              ((Polynomial.Chebyshev.T ℝ (j : ℕ)).comp (monotonicShiftPoly s) -
                Polynomial.C ((Polynomial.Chebyshev.T ℝ (j : ℕ)).eval (monotonicW0 s)))) +
          Polynomial.C (2 * monotonicW1 s *
              (monotonicBCoeff s (j + 2) / monotonicBCoeff s (j + 1))) *
            Polynomial.X *
            (Polynomial.C (monotonicBCoeff s (j + 1)) *
              (Polynomial.Chebyshev.T ℝ (j + 1 : ℕ)).comp (monotonicShiftPoly s)) := by
          rw [← mul_assoc (Polynomial.C (2 * monotonicW0 s * _)),
            ← mul_assoc (Polynomial.C (-_)), hmu, hnu, ← htmu]
          ring

/-- Internal stage stability bound `0 ≤ \tilde R_j(x) < 1` for all `j ≥ 1` and `x ∈ [-ρ_s, 0)`
when `s ≥ 3`. -/
theorem monotonicInternalEval_mem_Ico {s j : ℕ} (hs : 3 ≤ s) (hj : 1 ≤ j) {x : ℝ}
    (hx : x ∈ Set.Ico (-monotonicRho s) 0) :
    0 ≤ monotonicInternalEval s j x ∧ monotonicInternalEval s j x < 1 := by
  have harg := monotonicShiftArg_mem_Ico hs hx
  have hbj : 0 < monotonicBCoeff s j := monotonicBCoeff_pos hs j
  have hnorm :
      monotonicInternalEval s j x =
        monotonicBCoeff s j * (1 + (Polynomial.Chebyshev.T ℝ j).eval (monotonicShiftArg s x)) := by
    have hb := monotonicBCoeff_mul_one_add hs j
    rw [monotonicInternalEval_eq]
    linear_combination -hb
  rw [hnorm]
  refine ⟨?_, ?_⟩
  · exact mul_nonneg hbj.le (nonneg_one_add_eval_chebyshev_T j harg.1)
  · have hlt : (Polynomial.Chebyshev.T ℝ j).eval (monotonicShiftArg s x) <
        (Polynomial.Chebyshev.T ℝ j).eval (monotonicW0 s) :=
      chebyshev_T_lt_of_mem_Ico hj (monotonicW0_gt_one hs) harg.1 harg.2
    have hprod :
        monotonicBCoeff s j * (1 + (Polynomial.Chebyshev.T ℝ j).eval (monotonicShiftArg s x)) <
          monotonicBCoeff s j * (1 + (Polynomial.Chebyshev.T ℝ j).eval (monotonicW0 s)) :=
      mul_lt_mul_of_pos_left (by linarith) hbj
    rwa [monotonicBCoeff_mul_one_add hs j] at hprod

/-- Error constant `C_s = (1 - R_s'''(0)) / 6` of the `s`-stage monotonic stability function. -/
noncomputable def monotonicErrorConst (s : ℕ) : ℝ :=
  (1 - iteratedDeriv 3 (monotonicStabilityEval s) 0) / 6

/-- Definitional unfolding of `monotonicErrorConst`. -/
theorem monotonicErrorConst_def (s : ℕ) :
    monotonicErrorConst s = (1 - iteratedDeriv 3 (monotonicStabilityEval s) 0) / 6 :=
  rfl

/-- Closed-form expression `R_s'''(0) = b_{s-1} w_1^2 T_{s-1}''(w₀)` for `s ≥ 3`. -/
theorem iteratedDeriv_three_monotonicStabilityEval_zero {s : ℕ} (hs : 3 ≤ s) :
    iteratedDeriv 3 (monotonicStabilityEval s) 0 =
      monotonicBCoeff s (s - 1) * monotonicW1 s ^ 2 *
        (Polynomial.derivative^[2] (Polynomial.Chebyshev.T ℝ (s - 1 : ℕ))).eval
          (monotonicW0 s) := by
  let g : ℝ → ℝ := fun x ↦
    monotonicBCoeff s (s - 1) * monotonicW1 s *
      (Polynomial.Chebyshev.T ℝ (s - 1 : ℕ)).derivative.eval (monotonicShiftArg s x)
  have hd1 : deriv (monotonicStabilityEval s) = monotonicInternalEval s (s - 1) :=
    funext (deriv_monotonicStabilityEval hs)
  have hd2 : deriv (monotonicInternalEval s (s - 1)) = g := by
    ext x
    have h :
        HasDerivAt (monotonicInternalEval s (s - 1))
          ((monotonicInternalPoly s (s - 1)).derivative.eval x) x :=
      (monotonicInternalPoly s (s - 1)).hasDerivAt x
    rw [h.deriv, monotonicInternalPoly_def]
    simp only [Polynomial.derivative_add, Polynomial.derivative_one, Polynomial.derivative_C_mul,
      Polynomial.derivative_sub, Polynomial.derivative_comp, derivative_monotonicShiftPoly,
      Polynomial.derivative_C, sub_zero, zero_add, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_comp, eval_monotonicShiftPoly]
    dsimp [g]
    ring
  let gP : ℝ[X] :=
    Polynomial.C (monotonicBCoeff s (s - 1) * monotonicW1 s) *
      (Polynomial.Chebyshev.T ℝ (s - 1 : ℕ)).derivative.comp (monotonicShiftPoly s)
  have hg_eq : g = fun x ↦ gP.eval x := by
    ext x
    simp [g, gP]
  have hd3 : HasDerivAt g (gP.derivative.eval 0) 0 := by
    rw [hg_eq]
    exact gP.hasDerivAt 0
  rw [iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_one, hd1, hd2, hd3.deriv]
  simp only [gP, Polynomial.derivative_C_mul, Polynomial.derivative_comp,
    derivative_monotonicShiftPoly, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_comp,
    eval_monotonicShiftPoly, monotonicShiftArg_zero, Function.iterate_succ, Function.iterate_zero,
    id_eq, Function.comp_apply]
  ring

/-- Strict bounds `0 < R_s'''(0) < 1` for every `s ≥ 3`. -/
theorem iteratedDeriv_three_monotonicStabilityEval_zero_mem_Ioo {s : ℕ} (hs : 3 ≤ s) :
    0 < iteratedDeriv 3 (monotonicStabilityEval s) 0 ∧
      iteratedDeriv 3 (monotonicStabilityEval s) 0 < 1 := by
  rw [iteratedDeriv_three_monotonicStabilityEval_zero hs]
  have hw0 : 1 < monotonicW0 s := monotonicW0_gt_one hs
  have hb : 0 < monotonicBCoeff s (s - 1) := monotonicBCoeff_pos hs (s - 1)
  have hw1 : 0 < monotonicW1 s := monotonicW1_pos hs
  have hd2 :
      0 < (Polynomial.derivative^[2] (Polynomial.Chebyshev.T ℝ (s - 1 : ℕ))).eval
        (monotonicW0 s) :=
    pos_eval_iterate_derivative_two_chebyshev_T (by omega) hw0
  refine ⟨by positivity, ?_⟩
  have hcurv := mul_eval_iterate_derivative_two_chebyshev_T_lt_sq (n := s - 1) (by omega) hw0
  have hd1 :
      0 < (Polynomial.Chebyshev.T ℝ (s - 1 : ℕ)).derivative.eval (monotonicW0 s) :=
    pos_eval_derivative_chebyshev_T (by omega) hw0
  have h1 : 0 < 1 + (Polynomial.Chebyshev.T ℝ (s - 1 : ℕ)).eval (monotonicW0 s) :=
    pos_one_add_eval_chebyshev_T (s - 1) hw0.le
  rw [monotonicBCoeff_def, monotonicW1_def]
  have hrew :
      1 / (1 + (Polynomial.Chebyshev.T ℝ (s - 1 : ℕ)).eval (monotonicW0 s)) *
          ((1 + (Polynomial.Chebyshev.T ℝ (s - 1 : ℕ)).eval (monotonicW0 s)) /
            (Polynomial.Chebyshev.T ℝ (s - 1 : ℕ)).derivative.eval (monotonicW0 s)) ^ 2 *
          (Polynomial.derivative^[2] (Polynomial.Chebyshev.T ℝ (s - 1 : ℕ))).eval
            (monotonicW0 s) =
        ((1 + (Polynomial.Chebyshev.T ℝ (s - 1 : ℕ)).eval (monotonicW0 s)) *
          (Polynomial.derivative^[2] (Polynomial.Chebyshev.T ℝ (s - 1 : ℕ))).eval
            (monotonicW0 s)) /
          ((Polynomial.Chebyshev.T ℝ (s - 1 : ℕ)).derivative.eval (monotonicW0 s)) ^ 2 := by
    field_simp [h1.ne', hd1.ne']
  rw [hrew, div_lt_one (sq_pos_of_pos hd1)]
  exact hcurv

/-- Strict bounds `0 < C_s < 1 / 6` on the stability error constant for every `s ≥ 3`. -/
theorem monotonicErrorConst_mem_Ioo {s : ℕ} (hs : 3 ≤ s) :
    0 < monotonicErrorConst s ∧ monotonicErrorConst s < 1 / 6 := by
  obtain ⟨hlo, hhi⟩ := iteratedDeriv_three_monotonicStabilityEval_zero_mem_Ioo hs
  rw [monotonicErrorConst_def]
  exact ⟨by linarith, by linarith⟩

/-- Exact third derivative `R_3'''(0) = 1 / 2` for `s = 3`. -/
theorem iteratedDeriv_three_monotonicStabilityEval_three_zero :
    iteratedDeriv 3 (monotonicStabilityEval 3) 0 = 1 / 2 := by
  rw [iteratedDeriv_three_monotonicStabilityEval_zero (by decide)]
  simp only [Nat.reduceSub]
  have hd2T2 : (Polynomial.derivative^[2] (Polynomial.Chebyshev.T ℝ (2 : ℕ))).eval
      (monotonicW0 3) = 4 := by
    simp only [Function.iterate_succ, Function.iterate_zero, id_eq, Function.comp_apply]
    rw [show ((2 : ℕ) : ℤ) = 2 by rfl, Polynomial.Chebyshev.derivative_T_two]
    simp
  rw [hd2T2, monotonicBCoeff_three_two, monotonicW1_three]
  calc
    (2 : ℝ) ^ (-(5 : ℝ) / 3) * ((2 : ℝ) ^ (-(2 : ℝ) / 3)) ^ 2 * 4
      = (2 : ℝ) ^ (-(5 : ℝ) / 3) * (2 : ℝ) ^ (-(2 : ℝ) / 3 * (2 : ℕ)) * (2 : ℝ) ^ (2 : ℝ) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
          norm_num
    _ = (2 : ℝ) ^ (-(5 : ℝ) / 3 + -(2 : ℝ) / 3 * (2 : ℕ) + 2) := by
          rw [← Real.rpow_add (by norm_num), ← Real.rpow_add (by norm_num)]
    _ = (2 : ℝ) ^ (-1 : ℝ) := by
          congr 1
          norm_num
    _ = 1 / 2 := by norm_num

/-- Exact stability error constant `C_3 = 1 / 12` for `s = 3` (Table 1, row `s = 3`). -/
theorem monotonicErrorConst_three : monotonicErrorConst 3 = 1 / 12 := by
  rw [monotonicErrorConst_def, iteratedDeriv_three_monotonicStabilityEval_three_zero]
  norm_num

end RecurrenceAndErrorConstant

end Papers.arxiv_2504_00323
