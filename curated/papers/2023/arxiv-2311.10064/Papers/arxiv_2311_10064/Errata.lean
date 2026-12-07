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
public import Papers.arxiv_2311_10064.RiemannApprox
public import Papers.arxiv_2311_10064.TransferOperator

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Concrete Figure Verification and Source Discrepancy Counterexamples

Formal verification of the `n = 8` (`p = 3`) TikZ figure values (`main.tex:115-198`) and
compiling counterexamples on genuine carriers for the two source discrepancies documented in
`README.md#formalization-notes`:

1. **Twisted transfer operator formula (`main.tex:842, 852`, Eq. `\label{explicit}`)**:
   For `x ∈ (0, 1)`, `f(1/2 + x/2) = (1 - x)/2` rather than `1 - x/2`; the literal expression in
   `\label{explicit}` disagrees with Eq. `\label{twisted}` at `x = 1/2, ξ = 2π` and breaks
   Nagaev's integral identity at `p = 1, ξ = 2π`.
2. **Strict inequality at `ξ = 0` in Section 4 Lemma (`main.tex:738-739`)**:
   At `ξ = 0`, the right-hand side `C |ξ| / √p` vanishes, so strict `<` fails for every `C : ℝ`.
-/

public section

namespace Papers.arxiv_2311_10064

/-! ### Verification of `n = 8` (`p = 3`) TikZ diagrams (`main.tex:115-198`) -/

/-- Basic dyadic lines `D(x, 1)`, `D(x, 2)`, `D(x, 4)` and dyadic lines `D(x, 7)`, `D(x, 6)`
for `n = 8` (`p = 3`), matching the TikZ figures in `main.tex:115-198`. -/
theorem figure_n8_dyadicLines :
    ([0, 1, 2, 3, 4, 5, 6, 7].map (basicDyadicLine 3 0) = [0, 0, 0, 0, 1, 1, 1, 1]) ∧
    ([0, 1, 2, 3, 4, 5, 6, 7].map (basicDyadicLine 3 1) = [0, 0, 1, 1, 1, 1, 2, 2]) ∧
    ([0, 1, 2, 3, 4, 5, 6, 7].map (basicDyadicLine 3 2) = [0, 1, 1, 2, 2, 3, 3, 4]) ∧
    ([0, 1, 2, 3, 4, 5, 6, 7].map (fun x ↦ dyadicLine 3 x 7) = [0, 1, 2, 3, 4, 5, 6, 7]) ∧
    ([0, 1, 2, 3, 4, 5, 6, 7].map (fun x ↦ dyadicLine 3 x 6) = [0, 1, 2, 3, 3, 4, 5, 6]) := by
  have hb0 : ∀ x ∈ [0, 1, 2, 3, 4, 5, 6, 7],
      basicDyadicLine 3 0 x = if x ≤ 3 then 0 else 1 := by
    intro x hx
    simp only [basicDyadicLine_def, pow_zero, one_mul]
    fin_cases hx <;> apply round_eq_iff.mpr <;> constructor <;> norm_num
  have hb1 : ∀ x ∈ [0, 1, 2, 3, 4, 5, 6, 7],
      basicDyadicLine 3 1 x = if x ≤ 1 then 0 else if x ≤ 5 then 1 else 2 := by
    intro x hx
    simp only [basicDyadicLine_def, pow_one]
    fin_cases hx <;> apply round_eq_iff.mpr <;> constructor <;> norm_num
  have hb2 : ∀ x ∈ [0, 1, 2, 3, 4, 5, 6, 7],
      basicDyadicLine 3 2 x =
        if x = 0 then 0 else if x ≤ 2 then 1 else if x ≤ 4 then 2 else if x ≤ 6 then 3 else 4 := by
    intro x hx
    simp only [basicDyadicLine_def]
    fin_cases hx <;> apply round_eq_iff.mpr <;> constructor <;> norm_num
  have h0 : [0, 1, 2, 3, 4, 5, 6, 7].map (basicDyadicLine 3 0) = [0, 0, 0, 0, 1, 1, 1, 1] := by
    simp only [List.map_cons, List.map_nil]
    rw [hb0 0 (by simp), hb0 1 (by simp), hb0 2 (by simp), hb0 3 (by simp),
      hb0 4 (by simp), hb0 5 (by simp), hb0 6 (by simp), hb0 7 (by simp)]
    decide
  have h1 : [0, 1, 2, 3, 4, 5, 6, 7].map (basicDyadicLine 3 1) = [0, 0, 1, 1, 1, 1, 2, 2] := by
    simp only [List.map_cons, List.map_nil]
    rw [hb1 0 (by simp), hb1 1 (by simp), hb1 2 (by simp), hb1 3 (by simp),
      hb1 4 (by simp), hb1 5 (by simp), hb1 6 (by simp), hb1 7 (by simp)]
    decide
  have h2 : [0, 1, 2, 3, 4, 5, 6, 7].map (basicDyadicLine 3 2) = [0, 1, 1, 2, 2, 3, 3, 4] := by
    simp only [List.map_cons, List.map_nil]
    rw [hb2 0 (by simp), hb2 1 (by simp), hb2 2 (by simp), hb2 3 (by simp),
      hb2 4 (by simp), hb2 5 (by simp), hb2 6 (by simp), hb2 7 (by simp)]
    decide
  have hd7 :
      [0, 1, 2, 3, 4, 5, 6, 7].map (fun x ↦ dyadicLine 3 x 7) = [0, 1, 2, 3, 4, 5, 6, 7] := by
    simp only [List.map_cons, List.map_nil, dyadicLine_def, Finset.sum_range_succ,
      Finset.range_zero, Finset.sum_empty, zero_add]
    rw [hb0 0 (by simp), hb0 1 (by simp), hb0 2 (by simp), hb0 3 (by simp),
      hb0 4 (by simp), hb0 5 (by simp), hb0 6 (by simp), hb0 7 (by simp),
      hb1 0 (by simp), hb1 1 (by simp), hb1 2 (by simp), hb1 3 (by simp),
      hb1 4 (by simp), hb1 5 (by simp), hb1 6 (by simp), hb1 7 (by simp),
      hb2 0 (by simp), hb2 1 (by simp), hb2 2 (by simp), hb2 3 (by simp),
      hb2 4 (by simp), hb2 5 (by simp), hb2 6 (by simp), hb2 7 (by simp)]
    decide
  have hd6 :
      [0, 1, 2, 3, 4, 5, 6, 7].map (fun x ↦ dyadicLine 3 x 6) = [0, 1, 2, 3, 3, 4, 5, 6] := by
    simp only [List.map_cons, List.map_nil, dyadicLine_def, Finset.sum_range_succ,
      Finset.range_zero, Finset.sum_empty, zero_add]
    rw [hb0 0 (by simp), hb0 1 (by simp), hb0 2 (by simp), hb0 3 (by simp),
      hb0 4 (by simp), hb0 5 (by simp), hb0 6 (by simp), hb0 7 (by simp),
      hb1 0 (by simp), hb1 1 (by simp), hb1 2 (by simp), hb1 3 (by simp),
      hb1 4 (by simp), hb1 5 (by simp), hb1 6 (by simp), hb1 7 (by simp),
      hb2 0 (by simp), hb2 1 (by simp), hb2 2 (by simp), hb2 3 (by simp),
      hb2 4 (by simp), hb2 5 (by simp), hb2 6 (by simp), hb2 7 (by simp)]
    decide
  exact ⟨h0, h1, h2, hd7, hd6⟩

/-! ### Source discrepancy counterexamples (`arXiv:2311.10064v1`) -/

private lemma exp_pi_div_two_mul_I :
    Complex.exp (Complex.I * ((2 * Real.pi : ℝ) : ℂ) * ((1 / 4 : ℝ) : ℂ)) = Complex.I := by
  have harg : Complex.I * ((2 * Real.pi : ℝ) : ℂ) * ((1 / 4 : ℝ) : ℂ) =
      ((Real.pi / 2 : ℝ) : ℂ) * Complex.I := by push_cast; ring
  rw [harg]
  apply Complex.ext <;> simp

private lemma exp_neg_pi_div_two_mul_I :
    Complex.exp (Complex.I * ((2 * Real.pi : ℝ) : ℂ) * ((-1 / 4 : ℝ) : ℂ)) = -Complex.I := by
  have harg : Complex.I * ((2 * Real.pi : ℝ) : ℂ) * ((-1 / 4 : ℝ) : ℂ) =
      -(((Real.pi / 2 : ℝ) : ℂ) * Complex.I) := by push_cast; ring
  have hpi2 : Complex.exp (((Real.pi / 2 : ℝ) : ℂ) * Complex.I) = Complex.I := by
    apply Complex.ext <;> simp
  rw [harg, Complex.exp_neg, hpi2, Complex.inv_I]

private lemma exp_three_pi_div_two_mul_I :
    Complex.exp (Complex.I * ((2 * Real.pi : ℝ) : ℂ) * ((3 / 4 : ℝ) : ℂ)) = -Complex.I := by
  have harg : Complex.I * ((2 * Real.pi : ℝ) : ℂ) * ((3 / 4 : ℝ) : ℂ) =
      (Real.pi : ℂ) * Complex.I + ((Real.pi / 2 : ℝ) : ℂ) * Complex.I := by push_cast; ring
  have hpi2 : Complex.exp (((Real.pi / 2 : ℝ) : ℂ) * Complex.I) = Complex.I := by
    apply Complex.ext <;> simp
  rw [harg, Complex.exp_add, Complex.exp_pi_mul_I, hpi2]
  ring

/-- Counterexample to `main.tex:842, 852` (Eq. `\label{explicit}`):
For `x = 1/2 ∈ (0, 1)`, `f(1/2 + x/2) = f(3/4) = 1/4 ≠ 3/4 = 1 - x/2`, and at `ξ = 2π` the
literal formula `twistedTransferOp` disagrees with Eq. `\label{twisted}`
`transferOpZero ((1/2)(1 + exp(i ξ f)) · 1)`. -/
theorem erratum_explicit_twistedTransferOp_counterexample :
    sawtoothCentered (1 / 2 + (1 / 2 : ℝ) / 2) ≠ 1 - (1 / 2 : ℝ) / 2 ∧
    twistedTransferOp (2 * Real.pi) (fun _ ↦ 1) (1 / 2) ≠
      transferOpZero
        (fun y ↦ ((1 / 2 : ℝ) : ℂ) *
          (1 + Complex.exp (Complex.I * ((2 * Real.pi : ℝ) : ℂ) * (sawtoothCentered y : ℂ))) * 1)
        (1 / 2) := by
  refine ⟨?_, ?_⟩
  · rw [sawtoothCentered_of_ge (by norm_num)]
    norm_num
  · rw [← exactTwistedTransferOp_eq_transferOpZero_on_Ioo (2 * Real.pi) (fun _ ↦ 1)
      ⟨by norm_num, by norm_num⟩, twistedTransferOp_def, exactTwistedTransferOp_def]
    have h1 : (-(1 / 2 : ℝ) / 2 : ℝ) = -1 / 4 := by ring
    have h2 : (1 - (1 / 2 : ℝ) / 2 : ℝ) = 3 / 4 := by ring
    have h3 : ((1 - (1 / 2 : ℝ)) / 2 : ℝ) = 1 / 4 := by ring
    rw [h1, h2, h3, exp_neg_pi_div_two_mul_I, exp_three_pi_div_two_mul_I, exp_pi_div_two_mul_I]
    intro h
    have him := congr_arg Complex.im h
    norm_num at him

/-- Counterexample to the strict inequality `< C |ξ| / √p` in the Section 4 Lemma
(`main.tex:738-739`) at `ξ = 0`: for every `C : ℝ`, the strict inequality is false. -/
theorem erratum_riemann_approx_strict_ineq_counterexample (p : ℕ) (C : ℝ) :
    ¬ (‖(∫ x in (0 : ℝ)..1, charFunProduct p 0 x) -
        (2 : ℂ)⁻¹ ^ p * ∑ j ∈ Finset.range (2 ^ p), charFunProduct p 0 (repeatingBinaryPoint p j)‖ <
      C * |(0 : ℝ)| / Real.sqrt p) := by
  simp only [abs_zero, mul_zero, zero_div, not_lt]
  exact norm_nonneg _

end Papers.arxiv_2311_10064

end
