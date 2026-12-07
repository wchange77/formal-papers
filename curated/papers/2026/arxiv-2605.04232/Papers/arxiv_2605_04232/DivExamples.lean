module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yichen Tao, Hongfei Fu, Jiawei Chen,
   Jean-Baptiste Jeannin, "Probabilistic Floating-Point Round-Off Analysis via Concentration
   Inequalities", arXiv:2605.04232 (v1), https://arxiv.org/abs/2605.04232. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_04232.ExamplesSetup
public import Papers.arxiv_2605_04232.TaylorExpansion

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Probability.Distributions.Uniform.Basic

/-!
# Worked Example 2: Fractional Expression Moments and Order-2 vs Order-4 Analysis

This module formalizes the Section 3.2 analysis of Example 2 (`g(x) = (x₀ * x₁) / (x₂ + 5)`)
from Yichen Tao, Hongfei Fu, Jiawei Chen, and Jean-Baptiste Jeannin,
"Probabilistic Floating-Point Round-Off Analysis via Concentration Inequalities"
(`arXiv:2605.04232v1`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2605_04232.exDivNum`, `exDivDen`, `exDivExpr`, `exDivDen_eval_bounds`,
  `exDivExpr_nonzeroDenomOn`, `exDivExpr_flModel`, `exDivExpr_partialE`,
  `exDivExpr_firstOrderTerm`, `exDivExpr_firstOrderTerm_le_sec32`, and
  `exDivExpr_taylorRem₂_le`:
  floating-point model, non-vanishing denominator verification, first-order sensitivities, and
  deterministic second-order Taylor remainder bound `|R₂| ≤ 1.47e-14`.
* `Papers.arxiv_2605_04232.exDivSec32K`, `sec32_moments_prod`, `exDiv_sec32_mean`,
  `exDiv_sec32_centralMoment_two`, `exDiv_sec32_order_two_gt_point01`, and
  `exDiv_sec32_order_two_at_u_star`:
  exact first and second moments of `K_u(x) = 3 |x₀| |x₁| ε - (x₂ + 5) u` and proof that
  Section 3.2's order-2 variance is `u² / 3 + (7 / 16) ε²` (exceeding `0.01` for every `u`
  with `μ < 0`, including `u^* = 7.68e-8`).
* `Papers.arxiv_2605_04232.integral_uniform_negOne_one_even_poly`,
  `integral_x01_factor_fourth_moment`, and `exDiv_sec32_order_four_le_point01`:
  exact fourth-moment integration certifying `≤ 0.01` exceedance at `u = 7.68e-8` with `n = 4`.

## Source correspondence (`arXiv:2605.04232v1`)

* Section 2.3 and Section 3.2 (`\label{sec:exdiv}`,
  `tex/overview.tex:78-126`).

## Formalization Notes

In Section 3.2 (`tex/overview.tex:121-122`), the displayed order-2 central moment is written as
`u² / 3 - (11 / 48) ε²` and used to claim `flag_u < 0.01` at `u^* ≈ 7.68e-8`. The true second
central moment is `u² / 3 + (7 / 16) ε²` (`exDiv_sec32_centralMoment_two`), making
`cmbFlagVal ... 2 > 1 / 100` for every `u` with `μ < 0` (`exDiv_sec32_order_two_gt_point01`,
`exDiv_sec32_order_two_at_u_star`). A certified `99%` bound holds at `u = 7.68e-8` with `n = 4`
(`exDiv_sec32_order_four_le_point01`).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory TauCeti.Probability Set
open scoped BigOperators Function

namespace Papers.arxiv_2605_04232

/-! ### 1. Fractional Expression `g(x) = (x₀ * x₁) / (x₂ + 5)` and Taylor Remainder -/

/-- Numerator `x₀ * x₁` of Example 2 (`ex:div`). -/
@[expose, reducible] def exDivNum : ArithExpr 3 := .mul (.var 0) (.var 1)

/-- Denominator `x₂ + 5` of Example 2 (`ex:div`). -/
@[expose, reducible] def exDivDen : ArithExpr 3 := .add (.var 2) (.const 5)

/-- Fractional expression `(x₀ * x₁) / (x₂ + 5)` (`ex:div`). -/
@[expose, reducible] def exDivExpr : ArithExpr 3 := .div exDivNum exDivDen

theorem exDivNum_def : exDivNum = .mul (.var 0) (.var 1) := by rfl
theorem exDivDen_def : exDivDen = .add (.var 2) (.const 5) := by rfl
theorem exDivExpr_def : exDivExpr = .div exDivNum exDivDen := by rfl

theorem exDivNum_isDivFree : exDivNum.IsDivFree := by simp [exDivNum_def]
theorem exDivDen_isDivFree : exDivDen.IsDivFree := by simp [exDivDen_def]
theorem exDivExpr_opCount : exDivExpr.opCount = 3 := by rfl

theorem exDivDen_eval_bounds {x : Fin 3 → ℝ} (hx : ∀ j, x j ∈ Set.Icc (-1 : ℝ) 1) :
    4 ≤ exDivDen.eval x ∧ exDivDen.eval x ≤ 6 := by
  simp only [exDivDen, ArithExpr.eval_add, ArithExpr.eval_var, ArithExpr.eval_const]
  exact ⟨by linarith [(hx 2).1], by linarith [(hx 2).2]⟩

theorem exDivExpr_nonzeroDenomOn {x : Fin 3 → ℝ} (hx : ∀ j, x j ∈ Set.Icc (-1 : ℝ) 1)
    {e d : Fin exDivExpr.opCount → ℝ}
    (he : ∀ i, |e i| ≤ singlePrecEps) (hd : ∀ i, |d i| ≤ singlePrecDelta) :
    exDivExpr.NonzeroDenomOn x e d := by
  rw [ArithExpr.nonzeroDenomOn_div]
  refine ⟨exDivNum_isDivFree.nonzeroDenomOn _ _ _, exDivDen_isDivFree.nonzeroDenomOn _ _ _, ?_⟩
  have hden : exDivDen.flModel x (rightSlice e) (rightSlice d) = (x 2 + 5) * (1 + e 1) + d 1 := by
    simp [exDivDen, rightSlice_apply, lastErr_def]; rfl
  have hx2 : -1 ≤ x 2 := (hx 2).1
  have he1 := (abs_le.mp (he 1)).1; rw [singlePrecEps_eq_inv] at he1
  have hd1 := (abs_le.mp ((hd 1).trans singlePrecDelta_le_two_pow_neg_60)).1
  have hd1' : -(1 / 2 : ℝ) ≤ d 1 :=
    (show -(1 / 2 : ℝ) ≤ -((2 : ℝ) ^ (-60 : ℤ)) by norm_num).trans hd1
  have h1pe : (1 / 2 : ℝ) ≤ 1 + e 1 := by linarith
  have hpos : (3 : ℝ) / 2 ≤ (x 2 + 5) * (1 + e 1) + d 1 := by nlinarith
  rw [hden]; linarith

theorem exDivExpr_flModel (x : Fin 3 → ℝ) (e d : Fin exDivExpr.opCount → ℝ) :
    exDivExpr.flModel x e d =
      ((x 0 * x 1 * (1 + e 0) + d 0) / ((x 2 + 5) * (1 + e 1) + d 1)) * (1 + e 2) + d 2 := by
  simp only [exDivExpr, exDivNum, exDivDen, ArithExpr.flModel_div, ArithExpr.flModel_mul,
    ArithExpr.flModel_add, ArithExpr.flModel_var, ArithExpr.flModel_const, leftSlice_apply,
    rightSlice_apply, lastErr_def]; rfl

theorem exDivExpr_partialE (x : Fin 3 → ℝ) :
    exDivExpr.partialE x 0 = (x 0 * x 1) / (x 2 + 5) ∧
    exDivExpr.partialE x 1 = -(x 0 * x 1) / (x 2 + 5) ∧
    exDivExpr.partialE x 2 = (x 0 * x 1) / (x 2 + 5) := by
  refine ⟨?_, ?_, ?_⟩
  · have h0 := ArithExpr.partialE_div_left exDivNum exDivDen x 0
    have hl := ArithExpr.partialE_mul_last (.var (0 : Fin 3)) (.var 1) x
    change exDivExpr.partialE x ((0 : Fin 1).castAdd 1).castSucc = _ at h0
    simpa [exDivExpr, exDivNum, exDivDen] using h0.trans (congrArg (· / _) hl)
  · have h1 := ArithExpr.partialE_div_right exDivNum exDivDen x 0
    have hr : exDivDen.partialE x 0 = x 2 + 5 := by
      simpa [exDivDen] using ArithExpr.partialE_add_last (.var (2 : Fin 3)) (.const 5) x
    conv_lhs => rw [show (1 : Fin exDivExpr.opCount) =
      (0 : Fin exDivDen.opCount).castSucc.natAdd exDivNum.opCount from rfl]
    rw [h1, hr]
    simp only [exDivNum, exDivDen, ArithExpr.eval_mul, ArithExpr.eval_var, ArithExpr.eval_add,
      ArithExpr.eval_const]
    by_cases h : x 2 + 5 = 0 <;> [simp [h]; field_simp]
  · have h2 := ArithExpr.partialE_div_last exDivNum exDivDen x
    conv_lhs => rw [show (2 : Fin exDivExpr.opCount) =
      Fin.last (exDivNum.opCount + exDivDen.opCount) from rfl]
    rw [h2]; simp [exDivNum, exDivDen]

theorem exDivExpr_firstOrderTerm {x : Fin 3 → ℝ} (hx : ∀ j, x j ∈ Set.Icc (-1 : ℝ) 1)
    (e : Fin exDivExpr.opCount → ℝ) :
    exDivExpr.firstOrderTerm x e =
      (|x 0 * x 1 * e 0| + |x 0 * x 1 * e 1| + |x 0 * x 1 * e 2|) / (x 2 + 5) := by
  have hden_pos : 0 < x 2 + 5 := by linarith [(hx 2).1]
  rw [ArithExpr.firstOrderTerm_def]
  change (∑ i : Fin 3, |exDivExpr.partialE x i * e i|) = _
  rw [Fin.sum_univ_three]
  rcases exDivExpr_partialE x with ⟨h0, h1, h2⟩
  rw [h0, h1, h2,
    show (x 0 * x 1 / (x 2 + 5)) * e 0 = (x 0 * x 1 * e 0) / (x 2 + 5) by ring,
    show (-(x 0 * x 1) / (x 2 + 5)) * e 1 = (-(x 0 * x 1 * e 1)) / (x 2 + 5) by ring,
    show (x 0 * x 1 / (x 2 + 5)) * e 2 = (x 0 * x 1 * e 2) / (x 2 + 5) by ring,
    abs_div, abs_div, abs_div, abs_neg, abs_of_pos hden_pos]
  ring

theorem exDivExpr_firstOrderTerm_le_sec32 {x : Fin 3 → ℝ} (hx : ∀ j, x j ∈ Set.Icc (-1 : ℝ) 1)
    {e : Fin exDivExpr.opCount → ℝ} (he : ∀ i, |e i| ≤ singlePrecEps) :
    exDivExpr.firstOrderTerm x e ≤ (3 * |x 0| * |x 1| * singlePrecEps) / (x 2 + 5) := by
  have hden_pos : 0 < x 2 + 5 := by linarith [(hx 2).1]
  rw [exDivExpr_firstOrderTerm hx]
  have hterm : ∀ i : Fin 3, |x 0 * x 1 * e i| ≤ |x 0| * |x 1| * singlePrecEps := fun i ↦ by
    rw [abs_mul, abs_mul]
    exact mul_le_mul_of_nonneg_left (he i) (mul_nonneg (abs_nonneg _) (abs_nonneg _))
  exact div_le_div_of_nonneg_right
    (by linarith [hterm 0, hterm 1, hterm 2,
      show |x 0| * |x 1| * singlePrecEps + |x 0| * |x 1| * singlePrecEps +
        |x 0| * |x 1| * singlePrecEps = 3 * |x 0| * |x 1| * singlePrecEps by ring])
    hden_pos.le

theorem exDivExpr_taylorRem₂_le {x : Fin 3 → ℝ} (hx : ∀ j, x j ∈ Set.Icc (-1 : ℝ) 1)
    {e d : Fin exDivExpr.opCount → ℝ}
    (he : ∀ i, |e i| ≤ singlePrecEps) (hd : ∀ i, |d i| ≤ singlePrecDelta) :
    |exDivExpr.taylorRem₂ x e d| ≤ (1.47e-14 : ℝ) := by
  set A : ℝ := x 0 * x 1; set B : ℝ := x 2 + 5; set D : ℝ := B * (1 + e 1) + d 1
  have hA : |A| ≤ 1 := by
    have := abs_le.mpr (hx 0); have := abs_le.mpr (hx 1)
    rw [show A = x 0 * x 1 from rfl, abs_mul]; nlinarith [abs_nonneg (x 0), abs_nonneg (x 1)]
  have hB_ge4 : 4 ≤ B := by simp only [B]; linarith [(hx 2).1]
  have hB_abs : |B| ≤ 6 := abs_le.mpr ⟨by linarith, by simp only [B]; linarith [(hx 2).2]⟩
  have hdp : ∀ i, |d i| ≤ (2 : ℝ) ^ (-60 : ℤ) := fun i ↦
    (hd i).trans singlePrecDelta_le_two_pow_neg_60
  have hep : ∀ i, |e i| ≤ (2 : ℝ) ^ (-24 : ℤ) := fun i ↦ (he i).trans_eq singlePrecEps_def
  have he1 := (abs_le.mp (hep 1)).1
  have hd1 := (abs_le.mp (hdp 1)).1
  have hD_ge3 : 3 ≤ D := by
    have hmul : 4 * (1 - (2 : ℝ) ^ (-24 : ℤ)) ≤ B * (1 + e 1) := by
      nlinarith [show (0 : ℝ) ≤ 1 - (2 : ℝ) ^ (-24 : ℤ) by norm_num]
    have hnum : (3 : ℝ) + (2 : ℝ) ^ (-60 : ℤ) ≤ 4 * (1 - (2 : ℝ) ^ (-24 : ℤ)) := by norm_num
    simp only [D]; linarith
  have hBD_ge : 12 ≤ B * D := by nlinarith
  have hrem_id : exDivExpr.taylorRem₂ x e d =
      ((-A * B * e 0 * e 1 + A * B * e 0 * e 2 + A * B * e 1 ^ 2 - A * B * e 1 * e 2) +
        d 0 * (B * e 2 + B) + d 1 * (-A * e 0 + A * e 1 - A * e 2 - A + B * d 2) +
        d 2 * (B ^ 2 * e 1 + B ^ 2)) / (B * D) := by
    rw [ArithExpr.taylorRem₂_def, exDivExpr_flModel]
    have heval : exDivExpr.eval x = A / B := by simp [exDivExpr, exDivNum, exDivDen, A, B]
    have hsum : (∑ i : Fin exDivExpr.opCount, exDivExpr.partialE x i * e i) =
        exDivExpr.partialE x 0 * e 0 + exDivExpr.partialE x 1 * e 1 +
          exDivExpr.partialE x 2 * e 2 := by
      change (∑ i : Fin 3, exDivExpr.partialE x i * e i) = _; exact Fin.sum_univ_three _
    rw [heval, hsum, (exDivExpr_partialE x).1, (exDivExpr_partialE x).2.1,
      (exDivExpr_partialE x).2.2]
    change ((A * (1 + e 0) + d 0) / D * (1 + e 2) + d 2 - A / B -
        (A / B * e 0 + -(A) / B * e 1 + A / B * e 2)) = _
    have hB_ne : B ≠ 0 := by linarith
    have hD_ne : D ≠ 0 := by linarith
    field_simp [hB_ne, hD_ne]; simp only [D]; ring
  have hAB : |A * B| ≤ 6 := by rw [abs_mul]; nlinarith [abs_nonneg A, abs_nonneg B]
  have hb_ee : ∀ i j : Fin 3, |A * B * e i * e j| ≤ 6 * ((2 : ℝ) ^ (-24 : ℤ)) ^ 2 := fun i j ↦ by
    calc |A * B * e i * e j| = |A * B| * |e i| * |e j| := by simp only [abs_mul, mul_assoc]
      _ ≤ 6 * (2 : ℝ) ^ (-24 : ℤ) * (2 : ℝ) ^ (-24 : ℤ) := by
          gcongr
          · exact hep i
          · exact hep j
      _ = _ := by ring
  have hb_sq : |A * B * e 1 ^ 2| ≤ 6 * ((2 : ℝ) ^ (-24 : ℤ)) ^ 2 := by
    rw [abs_mul, abs_pow]
    exact mul_le_mul hAB (pow_le_pow_left₀ (abs_nonneg _) (hep 1) 2) (sq_nonneg _) (by positivity)
  have hb_d0 : |d 0 * (B * e 2 + B)| ≤
      6 * (2 : ℝ) ^ (-24 : ℤ) * (2 : ℝ) ^ (-60 : ℤ) + 6 * (2 : ℝ) ^ (-60 : ℤ) := by
    have hBe2 : |B * e 2 + B| ≤ 6 * (2 : ℝ) ^ (-24 : ℤ) + 6 :=
      (abs_add_le _ _).trans (by rw [abs_mul]; gcongr; exact hep 2)
    rw [abs_mul]
    exact (mul_le_mul (hdp 0) hBe2 (abs_nonneg _) (by positivity)).trans_eq (by ring)
  have hb_d1 : |d 1 * (-A * e 0 + A * e 1 - A * e 2 - A + B * d 2)| ≤
      3 * (2 : ℝ) ^ (-24 : ℤ) * (2 : ℝ) ^ (-60 : ℤ) + (2 : ℝ) ^ (-60 : ℤ) +
        6 * ((2 : ℝ) ^ (-60 : ℤ)) ^ 2 := by
    have hAe : ∀ i, |A * e i| ≤ (2 : ℝ) ^ (-24 : ℤ) := fun i ↦ by
      rw [abs_mul]; calc |A| * |e i| ≤ 1 * (2 : ℝ) ^ (-24 : ℤ) := by gcongr; exact hep i
        _ = _ := one_mul _
    have hBd : |B * d 2| ≤ 6 * (2 : ℝ) ^ (-60 : ℤ) := by rw [abs_mul]; gcongr; exact hdp 2
    have hmid : |-A * e 0 + A * e 1 - A * e 2 - A + B * d 2| ≤
        3 * (2 : ℝ) ^ (-24 : ℤ) + 1 + 6 * (2 : ℝ) ^ (-60 : ℤ) := by
      have := abs_add_le (-A * e 0 + A * e 1 - A * e 2 - A) (B * d 2)
      have := abs_sub (-A * e 0 + A * e 1 - A * e 2) A
      have := abs_sub (-A * e 0 + A * e 1) (A * e 2)
      have := abs_add_le (-A * e 0) (A * e 1)
      rw [neg_mul, abs_neg] at *; linarith [hAe 0, hAe 1, hAe 2]
    rw [abs_mul]
    exact (mul_le_mul (hdp 1) hmid (abs_nonneg _) (by positivity)).trans_eq (by ring)
  have hb_d2 : |d 2 * (B ^ 2 * e 1 + B ^ 2)| ≤
      36 * (2 : ℝ) ^ (-24 : ℤ) * (2 : ℝ) ^ (-60 : ℤ) + 36 * (2 : ℝ) ^ (-60 : ℤ) := by
    have hB2 : |B ^ 2| ≤ 36 := by rw [abs_pow]; nlinarith [abs_nonneg B, hB_abs]
    have hB2e : |B ^ 2 * e 1 + B ^ 2| ≤ 36 * (2 : ℝ) ^ (-24 : ℤ) + 36 :=
      (abs_add_le _ _).trans (by rw [abs_mul]; gcongr; exact hep 1)
    rw [abs_mul]
    exact (mul_le_mul (hdp 2) hB2e (abs_nonneg _) (by positivity)).trans_eq (by ring)
  have hpoly : |-A * B * e 0 * e 1 + A * B * e 0 * e 2 + A * B * e 1 ^ 2 - A * B * e 1 * e 2| ≤
      24 * ((2 : ℝ) ^ (-24 : ℤ)) ^ 2 := by
    have := abs_sub (-A * B * e 0 * e 1 + A * B * e 0 * e 2 + A * B * e 1 ^ 2) (A * B * e 1 * e 2)
    have := abs_add_le (-A * B * e 0 * e 1 + A * B * e 0 * e 2) (A * B * e 1 ^ 2)
    have := abs_add_le (-A * B * e 0 * e 1) (A * B * e 0 * e 2)
    rw [show -A * B * e 0 * e 1 = -(A * B * e 0 * e 1) by ring, abs_neg] at *
    linarith [hb_ee 0 1, hb_ee 0 2, hb_ee 1 2, hb_sq]
  have hall :
      |(-A * B * e 0 * e 1 + A * B * e 0 * e 2 + A * B * e 1 ^ 2 - A * B * e 1 * e 2) +
        d 0 * (B * e 2 + B) + d 1 * (-A * e 0 + A * e 1 - A * e 2 - A + B * d 2) +
        d 2 * (B ^ 2 * e 1 + B ^ 2)| ≤
        24 * ((2 : ℝ) ^ (-24 : ℤ)) ^ 2 + 43 * (2 : ℝ) ^ (-60 : ℤ) +
          45 * (2 : ℝ) ^ (-24 : ℤ) * (2 : ℝ) ^ (-60 : ℤ) + 6 * ((2 : ℝ) ^ (-60 : ℤ)) ^ 2 := by
    linarith [abs_add_le
        ((-A * B * e 0 * e 1 + A * B * e 0 * e 2 + A * B * e 1 ^ 2 - A * B * e 1 * e 2) +
          d 0 * (B * e 2 + B) + d 1 * (-A * e 0 + A * e 1 - A * e 2 - A + B * d 2))
        (d 2 * (B ^ 2 * e 1 + B ^ 2)),
      abs_add_le
        ((-A * B * e 0 * e 1 + A * B * e 0 * e 2 + A * B * e 1 ^ 2 - A * B * e 1 * e 2) +
          d 0 * (B * e 2 + B))
        (d 1 * (-A * e 0 + A * e 1 - A * e 2 - A + B * d 2)),
      abs_add_le
        (-A * B * e 0 * e 1 + A * B * e 0 * e 2 + A * B * e 1 ^ 2 - A * B * e 1 * e 2)
        (d 0 * (B * e 2 + B))]
  rw [hrem_id, abs_div, abs_of_pos (by linarith : 0 < B * D)]
  calc _ ≤ (24 * ((2 : ℝ) ^ (-24 : ℤ)) ^ 2 + 43 * (2 : ℝ) ^ (-60 : ℤ) +
          45 * (2 : ℝ) ^ (-24 : ℤ) * (2 : ℝ) ^ (-60 : ℤ) + 6 * ((2 : ℝ) ^ (-60 : ℤ)) ^ 2) / 12 :=
        div_le_div₀ (by positivity) hall (by norm_num) hBD_ge
    _ ≤ (1.47e-14 : ℝ) := by norm_num

/-! ### 2. Section 3.2 Moments, Order-2 Discrepancy, and Order-4 Certification -/

/-- Linear-denominator Section 3.2 function `K_u(x) = 3 |x₀| |x₁| * ε - (x₂ + 5) * u`. -/
def exDivSec32K (u : ℝ) (x : Fin 3 → ℝ) : ℝ :=
  3 * |x 0| * |x 1| * singlePrecEps - (x 2 + 5) * u

theorem exDivSec32K_def (u : ℝ) (x : Fin 3 → ℝ) :
    exDivSec32K u x = 3 * |x 0| * |x 1| * singlePrecEps - (x 2 + 5) * u := by rfl

/-- Exact mean and second central moment of `exDivSec32K u` when `x₀, x₁ ~ Uniform[-1, 1]` and
`x₂` has an arbitrary `HasAllMoments` probability distribution `D 2`. -/
theorem sec32_moments_prod {D : Fin 3 → Measure ℝ} (hD : ∀ j, HasAllMoments (D j))
    (_hProb : ∀ j, IsProbabilityMeasure (D j)) (u : ℝ)
    (h01 : ∀ j : Fin 2, D j.castSucc = uniformMeasure (-1) 1) :
    (∫ x, exDivSec32K u x ∂Measure.pi D =
      (3 / 4 : ℝ) * singlePrecEps - (∫ t, t ∂D 2 + 5) * u) ∧
    (∫ x, (exDivSec32K u x - ((3 / 4 : ℝ) * singlePrecEps - (∫ t, t ∂D 2 + 5) * u)) ^ 2
        ∂Measure.pi D =
      (∫ t, (t - ∫ s, s ∂D 2) ^ 2 ∂D 2) * u ^ 2 + (7 / 16 : ℝ) * singlePrecEps ^ 2) := by
  have _ := isProbabilityMeasure_uniformMeasure (by norm_num : (-1 : ℝ) < 1)
  have hm0 : D 0 = uniformMeasure (-1) 1 := h01 0
  have hm1 : D 1 = uniformMeasure (-1) 1 := h01 1
  set m2 : ℝ := ∫ t, t ∂D 2
  set s2 : ℝ := ∫ t, t ^ 2 ∂D 2
  have hm_mean : ∫ x, exDivSec32K u x ∂Measure.pi D =
      (3 / 4 : ℝ) * singlePrecEps - (m2 + 5) * u := by
    let C : Fin 3 → ℝ := ![3 * singlePrecEps, -u, -5 * u]
    have heq : (fun x ↦ exDivSec32K u x) = fun x ↦
        ∑ i : Fin 3, C i * |x 0| ^ ![1, 0, 0] i * |x 1| ^ ![1, 0, 0] i * (x 2) ^ ![0, 1, 0] i := by
      ext x; simp only [exDivSec32K_def, Fin.sum_univ_three, C, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val, pow_zero, pow_one]; ring
    rw [heq, integral_pi_fin_sum_abs_x2 hD, Fin.sum_univ_three]
    simp only [C, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, pow_zero, pow_one,
      hm0, hm1, integral_uniform_negOne_one_abs, integral_const, probReal_univ, smul_eq_mul,
      one_mul]
    ring
  have ht1 : Integrable (fun t : ℝ ↦ t) (D 2) := by
    simpa only [pow_one] using (hD 2).integrable_pow 1
  have hvar2 : ∫ t, (t - m2) ^ 2 ∂D 2 = s2 - m2 ^ 2 := by
    rw [integral_sub_const_sq ht1 ((hD 2).integrable_pow 2) m2]
    change s2 - 2 * m2 * m2 + m2 ^ 2 = s2 - m2 ^ 2; ring
  refine ⟨hm_mean, ?_⟩
  let C : Fin 6 → ℝ := ![9 * singlePrecEps ^ 2, -6 * singlePrecEps * u,
    6 * singlePrecEps * u * m2 - 9 / 2 * singlePrecEps ^ 2, u ^ 2,
    -2 * u ^ 2 * m2 + 3 / 2 * singlePrecEps * u,
    u ^ 2 * m2 ^ 2 - 3 / 2 * singlePrecEps * u * m2 + 9 / 16 * singlePrecEps ^ 2]
  have heq : (fun x : Fin 3 → ℝ ↦
      (exDivSec32K u x - ((3 / 4 : ℝ) * singlePrecEps - (m2 + 5) * u)) ^ 2) =
      fun x ↦ ∑ i : Fin 6, C i * |x 0| ^ ![2, 1, 1, 0, 0, 0] i * |x 1| ^ ![2, 1, 1, 0, 0, 0] i *
        (x 2) ^ ![0, 1, 0, 2, 1, 0] i := by
    ext x; simp only [exDivSec32K_def, Fin.sum_univ_six, C, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, pow_zero, pow_one]; ring
  rw [heq, integral_pi_fin_sum_abs_x2 hD, Fin.sum_univ_six, hvar2]
  simp only [C, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, pow_zero, pow_one,
    hm0, hm1, integral_uniform_negOne_one_abs,
    integral_uniform_negOne_one_abs_pow 2 (by omega),
    integral_const, probReal_univ, smul_eq_mul, one_mul]
  norm_num; ring

theorem exDiv_sec32_mean (u : ℝ) :
    ∫ x, exDivSec32K u x ∂Measure.pi exUniformDist = (3 / 4 : ℝ) * singlePrecEps - 5 * u := by
  have hm := (sec32_moments_prod exUniformDist_hasAllMoments inferInstance u
    (fun _ ↦ exUniformDist_def _)).1
  simpa [exUniformDist_def, integral_uniform_negOne_one_id] using hm

theorem exDiv_sec32_centralMoment_two (u : ℝ) :
    ∫ x, (exDivSec32K u x - ((3 / 4 : ℝ) * singlePrecEps - 5 * u)) ^ 2 ∂Measure.pi exUniformDist =
      u ^ 2 / 3 + (7 / 16 : ℝ) * singlePrecEps ^ 2 := by
  have hm := (sec32_moments_prod exUniformDist_hasAllMoments inferInstance u
    (fun _ ↦ exUniformDist_def _)).2
  simp only [exUniformDist_def, integral_uniform_negOne_one_id, sub_zero,
    integral_uniform_negOne_one_sq] at hm
  linarith [hm]

theorem exDiv_sec32_order_two_gt_point01 {u : ℝ}
    (hμ : (3 / 4 : ℝ) * singlePrecEps - 5 * u < 0) :
    (1 / 100 : ℝ) < cmbFlagVal (Measure.pi exUniformDist) (exDivSec32K u) 2 ∧
      cmbFlagVal (Measure.pi exUniformDist) (exDivSec32K u) 2 =
        (u ^ 2 / 3 + (7 / 16 : ℝ) * singlePrecEps ^ 2) /
          ((3 / 4 : ℝ) * singlePrecEps - 5 * u) ^ 2 := by
  have hflag : cmbFlagVal (Measure.pi exUniformDist) (exDivSec32K u) 2 =
      (u ^ 2 / 3 + (7 / 16 : ℝ) * singlePrecEps ^ 2) /
        ((3 / 4 : ℝ) * singlePrecEps - 5 * u) ^ 2 := by
    rw [cmbFlagVal_def, exDiv_sec32_mean, exDiv_sec32_centralMoment_two]
  refine ⟨?_, hflag⟩
  rw [hflag, lt_div_iff₀ (sq_pos_of_ne_zero hμ.ne)]
  have hpos : 0 < u := by linarith [singlePrecEps_pos]
  nlinarith [singlePrecEps_pos]

theorem exDiv_sec32_order_two_at_u_star :
    (1 / 100 : ℝ) < cmbFlagVal (Measure.pi exUniformDist) (exDivSec32K (7.68e-8 : ℝ)) 2 ∧
      cmbFlagVal (Measure.pi exUniformDist) (exDivSec32K (7.68e-8 : ℝ)) 2 ≠
        ((7.68e-8 : ℝ) ^ 2 / 3 - 11 * singlePrecEps ^ 2 / 48) /
          (9 * singlePrecEps ^ 2 / 16 - 15 * (7.68e-8 : ℝ) * singlePrecEps / 2 +
            25 * (7.68e-8 : ℝ) ^ 2) := by
  have hμ : (3 / 4 : ℝ) * singlePrecEps - 5 * (7.68e-8 : ℝ) < 0 := by
    rw [singlePrecEps_eq_inv]; norm_num
  obtain ⟨hgt, heq⟩ := exDiv_sec32_order_two_gt_point01 hμ
  exact ⟨hgt, by rw [heq, singlePrecEps_eq_inv]; norm_num⟩

private lemma integrable_pi_factor_x01_x2 (k : ℕ) (g : ℝ → ℝ) (hg : Continuous g) :
    Integrable (fun x : Fin 3 → ℝ ↦ |x 0| ^ k * |x 1| ^ k * g (x 2))
      (Measure.pi exUniformDist) :=
  integrable_pi_three exUniformDist_hasAllMoments (fun t ↦ |t| ^ k) (fun t ↦ |t| ^ k) g
    (integrable_abs_pow_hasAllMoments (exUniformDist_hasAllMoments 0) k)
    (integrable_abs_pow_hasAllMoments (exUniformDist_hasAllMoments 1) k)
    (exUniformDist_def 2 ▸ integrable_uniformMeasure
      ((hg.integrableOn_Icc (a := -1) (b := 1)).mono_set Ioc_subset_Icc_self))

private lemma integral_pi_factor_x01_x2 (k : ℕ) (g : ℝ → ℝ) :
    ∫ x : Fin 3 → ℝ, |x 0| ^ k * |x 1| ^ k * g (x 2) ∂Measure.pi exUniformDist =
      (1 / ((k + 1 : ℝ) ^ 2)) * ∫ t : ℝ, g t ∂uniformMeasure (-1) 1 := by
  rw [integral_pi_three exUniformDist_hasAllMoments (fun t ↦ |t| ^ k) (fun t ↦ |t| ^ k) g]
  simp only [exUniformDist_def]
  rcases eq_or_ne k 0 with rfl | hk
  · simp only [pow_zero, integral_uniform_negOne_one_one]; norm_num
  · rw [integral_uniform_negOne_one_abs_pow k (Nat.one_le_iff_ne_zero.mpr hk)]; field_simp

theorem integral_uniform_negOne_one_even_poly (P : ℝ → ℝ) (hP_cont : Continuous P)
    (hP_even : ∀ t, P (-t) = P t) (c : Fin 9 → ℝ)
    (hQ : ∀ t ∈ Set.Icc (0 : ℝ) 1, P t = ∑ i : Fin 9, c i * t ^ i.1) :
    ∫ t : ℝ, P t ∂uniformMeasure (-1) 1 = ∑ i : Fin 9, c i / (i.1 + 1 : ℝ) := by
  have hsplit : ∫ t in (-1 : ℝ)..1, P t =
      (∫ t in (-1 : ℝ)..0, P t) + ∫ t in (0 : ℝ)..1, P t :=
    (intervalIntegral.integral_add_adjacent_intervals
      (hP_cont.intervalIntegrable (-1) 0) (hP_cont.intervalIntegrable 0 1)).symm
  have hL : ∫ t in (-1 : ℝ)..0, P t = ∫ t in (0 : ℝ)..1, P t := by
    have heq : ∫ t in (-1 : ℝ)..0, P t = ∫ t in (-1 : ℝ)..0, P (-t) :=
      intervalIntegral.integral_congr fun t _ ↦ (hP_even t).symm
    rw [heq, intervalIntegral.integral_comp_neg P, neg_zero, neg_neg]
  have hR : ∫ t in (0 : ℝ)..1, P t = ∑ i : Fin 9, c i / (i.1 + 1 : ℝ) := by
    have hcongr : ∫ t in (0 : ℝ)..1, P t = ∫ t in (0 : ℝ)..1, ∑ i : Fin 9, c i * t ^ i.1 :=
      intervalIntegral.integral_congr fun t ht ↦ hQ t (by rwa [uIcc_of_le zero_le_one] at ht)
    rw [hcongr, intervalIntegral.integral_finsetSum fun i _ ↦
      ((continuous_pow i.1).const_mul (c i)).intervalIntegrable 0 1]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [intervalIntegral.integral_const_mul, integral_pow, one_pow,
      zero_pow (Nat.succ_ne_zero i.1), sub_zero]; ring
  rw [integral_uniformMeasure (by norm_num), smul_eq_mul, hsplit, hL, hR]; ring

theorem integral_x01_factor_fourth_moment (A B : ℝ → ℝ) (hA : Continuous A)
    (hB : Continuous B) (hA_even : ∀ t, A (-t) = A t) (K : (Fin 3 → ℝ) → ℝ)
    (hK : ∀ x, K x = |x 0| * |x 1| * A (x 2) - B (x 2)) :
    ∫ x, K x ^ 4 ∂Measure.pi exUniformDist =
      ∫ t : ℝ, ((A t ^ 4 / 25 - (A t ^ 3 * B t) / 4 + 2 * (A t ^ 2 * B t ^ 2) / 3 -
        (A t * B t ^ 3) + B t ^ 4) +
        (A t ^ 4 / 25 - (A t ^ 3 * B (-t)) / 4 + 2 * (A t ^ 2 * B (-t) ^ 2) / 3 -
        (A t * B (-t) ^ 3) + B (-t) ^ 4)) / 2 ∂uniformMeasure (-1) 1 := by
  let g : Fin 5 → ℝ → ℝ := fun i t ↦ match i with
    | 0 => A t ^ 4 / 25 | 1 => (-4 * (A t ^ 3 * B t)) / 16
    | 2 => (6 * (A t ^ 2 * B t ^ 2)) / 9 | 3 => (-4 * (A t * B t ^ 3)) / 4 | 4 => B t ^ 4
  have hg_cont : ∀ i : Fin 5, Continuous (g i) := fun i ↦ by fin_cases i <;> dsimp [g] <;> fun_prop
  have hi_u : ∀ i, Integrable (g i) (uniformMeasure (-1) 1) := fun i ↦
    integrable_uniformMeasure
      (((hg_cont i).integrableOn_Icc (a := -1) (b := 1)).mono_set Ioc_subset_Icc_self)
  let G : ℝ → ℝ := fun t ↦ ∑ i : Fin 5, g i t
  have hG : Continuous G := by dsimp [G]; simp only [Fin.sum_univ_five]; exact
    ((((hg_cont 0).add (hg_cont 1)).add (hg_cont 2)).add (hg_cont 3)).add (hg_cont 4)
  let w : Fin 5 → ℝ := ![25, 16, 9, 4, 1]
  let p : Fin 5 → ℕ := ![4, 3, 2, 1, 0]
  have h4 : (fun x : Fin 3 → ℝ ↦ K x ^ 4) = fun x ↦
      ∑ i : Fin 5, |x 0| ^ p i * |x 1| ^ p i * (g i (x 2) * w i) := by
    ext x; rw [hK, Fin.sum_univ_five]; dsimp [g, w, p]; ring
  rw [h4, integral_finsetSum (f := fun i (x : Fin 3 → ℝ) ↦
      |x 0| ^ p i * |x 1| ^ p i * (g i (x 2) * w i)) _
    fun i _ ↦ integrable_pi_factor_x01_x2 _ _ ((hg_cont i).mul continuous_const)]
  have hterm : ∀ i : Fin 5,
      ∫ x : Fin 3 → ℝ, |x 0| ^ p i * |x 1| ^ p i * (g i (x 2) * w i) ∂Measure.pi exUniformDist =
      ∫ t : ℝ, g i t ∂uniformMeasure (-1) 1 := fun i ↦ by
    rw [integral_pi_factor_x01_x2 (p i) (fun t ↦ g i t * w i), integral_mul_const]
    fin_cases i <;> simp only [w, p] <;> norm_num <;> ring
  simp_rw [hterm, ← integral_finsetSum _ fun i _ ↦ hi_u i]
  have hsymm : ∫ t : ℝ, G (-t) ∂uniformMeasure (-1) 1 = ∫ t : ℝ, G t ∂uniformMeasure (-1) 1 := by
    rw [integral_uniformMeasure (by norm_num), integral_uniformMeasure (by norm_num),
      intervalIntegral.integral_comp_neg G]; norm_num
  have hP_int : ∫ t : ℝ, (G t + G (-t)) / 2 ∂uniformMeasure (-1) 1 =
      ∫ t : ℝ, G t ∂uniformMeasure (-1) 1 := by
    have hiG : Integrable G (uniformMeasure (-1) 1) :=
      integrable_uniformMeasure
        ((hG.integrableOn_Icc (a := -1) (b := 1)).mono_set Ioc_subset_Icc_self)
    have hiGn : Integrable (fun t ↦ G (-t)) (uniformMeasure (-1) 1) :=
      integrable_uniformMeasure
        (((hG.comp continuous_neg).integrableOn_Icc (a := -1) (b := 1)).mono_set
          Ioc_subset_Icc_self)
    rw [integral_div, integral_add hiG hiGn, hsymm]; ring
  rw [show (fun t : ℝ ↦ ((A t ^ 4 / 25 - (A t ^ 3 * B t) / 4 + 2 * (A t ^ 2 * B t ^ 2) / 3 -
      (A t * B t ^ 3) + B t ^ 4) +
      (A t ^ 4 / 25 - (A t ^ 3 * B (-t)) / 4 + 2 * (A t ^ 2 * B (-t) ^ 2) / 3 -
      (A t * B (-t) ^ 3) + B (-t) ^ 4)) / 2) = fun t ↦ (G t + G (-t)) / 2
    from funext fun t ↦ by simp only [G, g, Fin.sum_univ_five, hA_even]; ring, hP_int]

theorem sum_fin_nine_eval (c : Fin 9 → ℝ) (t : ℝ) :
    (∑ i : Fin 9, c i * t ^ i.1) =
      c 0 + c 1 * t + c 2 * t ^ 2 + c 3 * t ^ 3 + c 4 * t ^ 4 +
      c 5 * t ^ 5 + c 6 * t ^ 6 + c 7 * t ^ 7 + c 8 * t ^ 8 := by
  rw [Fin.sum_univ_add (a := 8) (b := 1), Fin.sum_univ_eight, Fin.sum_univ_one]
  simp only [Fin.val_castAdd, Fin.val_natAdd, Fin.val_zero, Fin.isValue]
  change c 0 * t ^ 0 + c 1 * t ^ 1 + c 2 * t ^ 2 + c 3 * t ^ 3 + c 4 * t ^ 4 +
    c 5 * t ^ 5 + c 6 * t ^ 6 + c 7 * t ^ 7 + c 8 * t ^ 8 = _
  ring

theorem sum_fin_nine_div (c : Fin 9 → ℝ) :
    (∑ i : Fin 9, c i / (i.1 + 1 : ℝ)) =
      c 0 + c 1 / 2 + c 2 / 3 + c 3 / 4 + c 4 / 5 +
      c 5 / 6 + c 6 / 7 + c 7 / 8 + c 8 / 9 := by
  rw [Fin.sum_univ_add (a := 8) (b := 1), Fin.sum_univ_eight, Fin.sum_univ_one]
  simp only [Fin.val_castAdd, Fin.val_natAdd, Fin.val_zero, Fin.isValue]; norm_num

theorem exDiv_sec32_order_four_le_point01
    (relErr : (Fin 3 → ℝ) → Fin exDivExpr.opCount → ℝ)
    (hrel : ∀ᵐ x ∂Measure.pi exUniformDist, ∀ i, |relErr x i| ≤ singlePrecEps) :
    cmbFlagVal (Measure.pi exUniformDist) (exDivSec32K (7.68e-8 : ℝ)) 4 ≤ 1 / 100 ∧
      (Measure.pi exUniformDist).real
        {x | (7.68e-8 : ℝ) ≤ exDivExpr.firstOrderTerm x (relErr x)} ≤ 1 / 100 := by
  set u : ℝ := 7.68e-8; set e : ℝ := singlePrecEps; set μ : ℝ := (3 / 4 : ℝ) * e - 5 * u
  let A : ℝ → ℝ := fun _ ↦ 3 * e
  let B : ℝ → ℝ := fun t ↦ (t + 5) * u + μ
  let P : ℝ → ℝ := fun t ↦ ((A t ^ 4 / 25 - (A t ^ 3 * B t) / 4 + 2 * (A t ^ 2 * B t ^ 2) / 3 -
    (A t * B t ^ 3) + B t ^ 4) +
    (A t ^ 4 / 25 - (A t ^ 3 * B (-t)) / 4 + 2 * (A t ^ 2 * B (-t) ^ 2) / 3 -
    (A t * B (-t) ^ 3) + B (-t) ^ 4)) / 2
  have hP_cont : Continuous P := by dsimp only [P, A, B]; fun_prop
  have hP_even : ∀ t, P (-t) = P t := fun t ↦ by simp only [P, neg_neg]; ring
  let c : Fin 9 → ℝ := ![3861 / 6400 * e ^ 4, 0, 21 / 8 * e ^ 2 * u ^ 2, 0, u ^ 4, 0, 0, 0, 0]
  have hmom4 : ∫ x, (exDivSec32K u x - μ) ^ 4 ∂Measure.pi exUniformDist =
      (3861 / 6400 : ℝ) * e ^ 4 + (7 / 8 : ℝ) * e ^ 2 * u ^ 2 + u ^ 4 / 5 := by
    rw [integral_x01_factor_fourth_moment A B continuous_const
      (((continuous_id.add continuous_const).mul continuous_const).add continuous_const)
      (fun _ ↦ rfl) (fun x ↦ exDivSec32K u x - μ) (fun x ↦ by simp [exDivSec32K_def, A, B]; ring)]
    rw [integral_uniform_negOne_one_even_poly P hP_cont hP_even c fun t _ ↦ by
      rw [sum_fin_nine_eval c t]; simp only [P, A, B, c, μ]; norm_num; ring]
    rw [sum_fin_nine_div c]; simp only [c]; norm_num; ring
  have hmean := exDiv_sec32_mean u
  have hflag_le : cmbFlagVal (Measure.pi exUniformDist) (exDivSec32K u) 4 ≤ 1 / 100 := by
    rw [cmbFlagVal_def, hmean, hmom4]; dsimp only [e, u, μ]; rw [singlePrecEps_eq_inv]; norm_num
  refine ⟨hflag_le, ?_⟩
  set K : (Fin 3 → ℝ) → ℝ := exDivSec32K u
  set F' : (Fin 3 → ℝ) → ℝ := fun x ↦ (exDivExpr.firstOrderTerm x (relErr x) - u) * (x 2 + 5)
  have hprob_le : (Measure.pi exUniformDist).real
      {x | u ≤ exDivExpr.firstOrderTerm x (relErr x)} ≤
      (Measure.pi exUniformDist).real {x | 0 ≤ F' x} :=
    ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae (by
      filter_upwards [ae_mem_Icc_exUniformDist] with x hx hge
      exact mul_nonneg (sub_nonneg.mpr hge) (by linarith [(hx 2).1])))
  have hFY : ∀ᵐ x ∂Measure.pi exUniformDist, F' x ≤ K x := by
    filter_upwards [ae_mem_Icc_exUniformDist, hrel] with x hx he
    have hden_pos : 0 < x 2 + 5 := by linarith [(hx 2).1]
    have hle2 := (le_div_iff₀ hden_pos).mp (exDivExpr_firstOrderTerm_le_sec32 hx he)
    change (exDivExpr.firstOrderTerm x (relErr x) - u) * (x 2 + 5) ≤
      3 * |x 0| * |x 1| * singlePrecEps - (x 2 + 5) * u; linarith
  let Kpoly : MvPolynomial (PNVar 3) ℝ := MvPolynomial.C (3 * singlePrecEps) *
    (MvPolynomial.X (PNVar.pos 0) + MvPolynomial.X (PNVar.neg 0)) *
    (MvPolynomial.X (PNVar.pos 1) + MvPolynomial.X (PNVar.neg 1)) -
    (MvPolynomial.X (PNVar.orig 2) + MvPolynomial.C 5) * MvPolynomial.C u
  have hKp : K = fun x ↦ pnEval x Kpoly := by
    ext x; simp only [K, Kpoly, exDivSec32K_def, pnEval_sub, pnEval_mul, pnEval_C, pnEval_add,
      pnEval_X_pos, pnEval_X_neg, pnEval_X_orig, posPart_add_negPart]; ring
  have hK_int : Integrable K (Measure.pi exUniformDist) := by
    rw [hKp]; exact integrable_pnEval exUniformDist_hasAllMoments Kpoly
  have hK4_int : Integrable (fun x ↦ (K x - 0 - ∫ y, (K y - 0) ∂Measure.pi exUniformDist) ^ 4)
      (Measure.pi exUniformDist) := by
    rw [show (fun x ↦ (K x - 0 - ∫ y, (K y - 0) ∂Measure.pi exUniformDist) ^ 4) =
      fun x ↦ pnEval x ((Kpoly - MvPolynomial.C (∫ y, (K y - 0) ∂Measure.pi exUniformDist)) ^ 4)
      from funext fun x ↦ by simp [hKp]]
    exact integrable_pnEval exUniformDist_hasAllMoments _
  have hμ : ∫ x, (K x - 0) ∂Measure.pi exUniformDist < 0 := by
    simp only [sub_zero]; rw [hmean]; dsimp only [u]; rw [singlePrecEps_eq_inv]; norm_num
  have hcmb := cmbFlag_prob_le (by decide : Even 4) hFY hK_int hK4_int hμ
  rw [show cmbFlagVal (Measure.pi exUniformDist) (fun ω ↦ K ω - 0) 4 =
      cmbFlagVal (Measure.pi exUniformDist) K 4 from by simp only [sub_zero]] at hcmb
  exact hprob_le.trans (hcmb.trans hflag_le)

end Papers.arxiv_2605_04232

end

end
