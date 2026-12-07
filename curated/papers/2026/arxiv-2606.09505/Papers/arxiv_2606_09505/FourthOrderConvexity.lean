module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hao Li, "Guaranteed Fast Implementation of
   the Split Covariance Intersection Filter: Nested Newton Method Thanks to the Fourth-Order
   Convexity of w-Optimization", arXiv:2606.09505 (v1), https://arxiv.org/abs/2606.09505v1.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Matrix.Order
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Papers.arxiv_2606_09505.FourthOrderDecomposition
public import Papers.arxiv_2606_09505.FourthOrderFactorizations
public import Papers.arxiv_2606_09505.ProblemSetup
public import Papers.arxiv_2606_09505.VariableTransformations

import PaperLib.Optimization.Conic.SymmFrobenius
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.LinearAlgebra.Matrix.Trace
import Papers.arxiv_2606_09505.MatrixCalculus
import TauCeti.Analysis.Matrix.Sqrt

/-!
# Fourth-Order Convexity of the Split CIF $w$-Optimization Problem

Formalization of Appendix A (`Positive semi-definiteness of the six terms`, Subsections A.1–A.4:
`\label{app:dif4_F1}`) and the main convexity theorems of Hao Li, *"Guaranteed Fast
Implementation of the Split Covariance
Intersection Filter: Nested Newton Method Thanks to the Fourth-Order Convexity of
$w$-Optimization"*, `arXiv:2606.09505v1`.

## Main declarations

* Nonnegativity of the six fourth-order trace components (`eq:dif4_F1`–`eq:dif4_F43`):
  `splitCovFourthF₁_nonneg`, `splitCovFourthF₂_nonneg`, `splitCovFourthF₃_nonneg`,
  `splitCovFourthF₄₁_nonneg`, `splitCovFourthF₄₂_nonneg`, `splitCovFourthF₄₃_nonneg`.
* Unconditional second- and fourth-order convexity of the Split CIF log-determinant objective
  on $(0, 1)$ (`eq:convexC2`, `eq:convexC4`):
  `iteratedDeriv_two_splitCovLogDet_nonneg`, `isSecondOrderConvexOn_splitCovLogDet`,
  `iteratedDeriv_four_splitCovLogDet_nonneg`, `isFourthOrderConvexOn_splitCovLogDet`,
  `SplitCovariance.isSecondOrderConvexOn_logDet`, and
  `SplitCovariance.isFourthOrderConvexOn_logDet`.

## Source correspondence

* `LI_Hao_EFISCIF.tex`:
  * Appendix A.1:
    `splitCovFourthF₁_eq_trace_pow_four`, `splitCovFourthF₁_nonneg`.
  * Appendix A.2:
    `splitCovFourthF₂_nonneg`, `splitCovFourthF₃_nonneg`.
  * Appendix A.3:
    `splitCovFourthF₄₁_nonneg`, `splitCovFourthF₄₂_nonneg`.
  * Appendix A.4:
    `splitCovFourthF₄₃_nonneg`.
  * Section 2 & Section 3:
    `isSecondOrderConvexOn_splitCovLogDet`, `isFourthOrderConvexOn_splitCovLogDet`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open scoped MatrixOrder

namespace Papers.arxiv_2606_09505

open Matrix

/-! ### Appendix A.1: Positive Semidefiniteness of `F₁` -/

section AppendixA1F1Nonneg

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma R₁_D₁_mul_Q₁_sqrt {P₁d P₁i P₂d P₂i : Matrix ι ι ℝ} {w : ℝ}
    (h₁ : (splitCovPrimary P₁d P₁i w).PosDef)
    (h₂ : (splitCovSecondary P₂d P₂i w).PosDef) :
    splitCovR₁ P₁d P₁i P₂d P₂i w * splitCovD₁ P₁d w *
        (splitCovQ₁ P₁d P₁i w * CFC.sqrt (splitCovQ₃ P₁d P₁i P₂d P₂i w)⁻¹) =
      (splitCovQ₁ P₁d P₁i w * CFC.sqrt (splitCovQ₃ P₁d P₁i P₂d P₂i w)⁻¹) *
        splitCovG₁ P₁d P₁i P₂d P₂i w := by
  rw [splitCovR₁_eq_Q₁_sqrt_mul h₁ h₂, splitCovG₁_def]
  simp only [Matrix.mul_assoc]

private lemma R₂_D₂_mul_Q₂_sqrt {P₁d P₁i P₂d P₂i : Matrix ι ι ℝ} {w : ℝ}
    (h₁ : (splitCovPrimary P₁d P₁i w).PosDef)
    (h₂ : (splitCovSecondary P₂d P₂i w).PosDef) :
    splitCovR₂ P₁d P₁i P₂d P₂i w * splitCovD₂ P₂d w *
        (splitCovQ₂ P₂d P₂i w * CFC.sqrt (splitCovQ₃ P₁d P₁i P₂d P₂i w)⁻¹) =
      (splitCovQ₂ P₂d P₂i w * CFC.sqrt (splitCovQ₃ P₁d P₁i P₂d P₂i w)⁻¹) *
        splitCovG₂ P₁d P₁i P₂d P₂i w := by
  rw [splitCovR₂_eq_Q₂_sqrt_mul h₁ h₂, splitCovG₂_def]
  simp only [Matrix.mul_assoc]

private lemma P₃inv_D₂_mul_Q₂_sqrt {P₁d P₁i P₂d P₂i : Matrix ι ι ℝ} {w : ℝ}
    (h₁ : (splitCovPrimary P₁d P₁i w).PosDef)
    (h₂ : (splitCovSecondary P₂d P₂i w).PosDef) :
    (splitCovSum P₁d P₁i P₂d P₂i w)⁻¹ * splitCovD₂ P₂d w *
        (splitCovQ₂ P₂d P₂i w * CFC.sqrt (splitCovQ₃ P₁d P₁i P₂d P₂i w)⁻¹) =
      (splitCovQ₁ P₁d P₁i w * CFC.sqrt (splitCovQ₃ P₁d P₁i P₂d P₂i w)⁻¹) *
        splitCovG₂ P₁d P₁i P₂d P₂i w := by
  rw [inv_splitCovSum_eq_Q₁_sqrt_mul_Q₂ h₁ h₂, splitCovG₂_def]
  simp only [Matrix.mul_assoc]

private lemma P₃inv_D₁_mul_Q₁_sqrt {P₁d P₁i P₂d P₂i : Matrix ι ι ℝ} {w : ℝ}
    (h₁ : (splitCovPrimary P₁d P₁i w).PosDef)
    (h₂ : (splitCovSecondary P₂d P₂i w).PosDef) :
    (splitCovSum P₁d P₁i P₂d P₂i w)⁻¹ * splitCovD₁ P₁d w *
        (splitCovQ₁ P₁d P₁i w * CFC.sqrt (splitCovQ₃ P₁d P₁i P₂d P₂i w)⁻¹) =
      (splitCovQ₂ P₂d P₂i w * CFC.sqrt (splitCovQ₃ P₁d P₁i P₂d P₂i w)⁻¹) *
        splitCovG₁ P₁d P₁i P₂d P₂i w := by
  rw [inv_splitCovSum_eq_Q₂_sqrt_mul_Q₁ h₁ h₂, splitCovG₁_def]
  simp only [Matrix.mul_assoc]

private lemma trace_F₁_terms_part1
    {P₁d P₁i P₂d P₂i : Matrix ι ι ℝ} {w : ℝ}
    (h₁ : (splitCovPrimary P₁d P₁i w).PosDef)
    (h₂ : (splitCovSecondary P₂d P₂i w).PosDef) :
    ((splitCovR₁ P₁d P₁i P₂d P₂i w * splitCovD₁ P₁d w) ^ 4).trace =
        ((splitCovG₁ P₁d P₁i P₂d P₂i w) ^ 4).trace ∧
      ((splitCovR₂ P₁d P₁i P₂d P₂i w * splitCovD₂ P₂d w) ^ 4).trace =
        ((splitCovG₂ P₁d P₁i P₂d P₂i w) ^ 4).trace ∧
      ((splitCovSum P₁d P₁i P₂d P₂i w)⁻¹ * splitCovD₂ P₂d w *
          (splitCovSum P₁d P₁i P₂d P₂i w)⁻¹ * splitCovD₁ P₁d w *
          (splitCovR₁ P₁d P₁i P₂d P₂i w * splitCovD₁ P₁d w) ^ 2).trace =
        ((splitCovG₁ P₁d P₁i P₂d P₂i w) ^ 3 * splitCovG₂ P₁d P₁i P₂d P₂i w).trace ∧
      ((splitCovSum P₁d P₁i P₂d P₂i w)⁻¹ * splitCovD₁ P₁d w *
          (splitCovSum P₁d P₁i P₂d P₂i w)⁻¹ * splitCovD₂ P₂d w *
          (splitCovR₂ P₁d P₁i P₂d P₂i w * splitCovD₂ P₂d w) ^ 2).trace =
        (splitCovG₁ P₁d P₁i P₂d P₂i w * (splitCovG₂ P₁d P₁i P₂d P₂i w) ^ 3).trace := by
  have hR₁_eq := splitCovR₁_eq_Q₁_sqrt_mul h₁ h₂
  have hR₂_eq := splitCovR₂_eq_Q₂_sqrt_mul h₁ h₂
  have hP₃_12 := inv_splitCovSum_eq_Q₁_sqrt_mul_Q₂ h₁ h₂
  have hP₃_21 := inv_splitCovSum_eq_Q₂_sqrt_mul_Q₁ h₁ h₂
  have hR₁ := R₁_D₁_mul_Q₁_sqrt h₁ h₂
  have hR₂ := R₂_D₂_mul_Q₂_sqrt h₁ h₂
  have hP₃D₂ := P₃inv_D₂_mul_Q₂_sqrt h₁ h₂
  have hP₃D₁ := P₃inv_D₁_mul_Q₁_sqrt h₁ h₂
  set S := CFC.sqrt (splitCovQ₃ P₁d P₁i P₂d P₂i w)⁻¹
  set Q₁ := splitCovQ₁ P₁d P₁i w; set Q₂ := splitCovQ₂ P₂d P₂i w
  set D₁ := splitCovD₁ P₁d w; set D₂ := splitCovD₂ P₂d w
  set R₁ := splitCovR₁ P₁d P₁i P₂d P₂i w; set R₂ := splitCovR₂ P₁d P₁i P₂d P₂i w
  set P₃inv := (splitCovSum P₁d P₁i P₂d P₂i w)⁻¹
  set G₁ := splitCovG₁ P₁d P₁i P₂d P₂i w; set G₂ := splitCovG₂ P₁d P₁i P₂d P₂i w
  have hR₁_sq : (R₁ * D₁) ^ 2 * (Q₁ * S) = Q₁ * S * G₁ ^ 2 := by
    rw [sq, Matrix.mul_assoc (R₁ * D₁), hR₁, ← Matrix.mul_assoc (R₁ * D₁), hR₁,
      Matrix.mul_assoc (Q₁ * S), ← sq]
  have hR₁_cube : (R₁ * D₁) ^ 3 * (Q₁ * S) = Q₁ * S * G₁ ^ 3 := by
    calc (R₁ * D₁) ^ 3 * (Q₁ * S)
        = R₁ * D₁ * ((R₁ * D₁) ^ 2 * (Q₁ * S)) := by rw [pow_succ', Matrix.mul_assoc]
      _ = (R₁ * D₁ * (Q₁ * S)) * G₁ ^ 2 := by rw [hR₁_sq]; simp only [Matrix.mul_assoc]
      _ = Q₁ * S * G₁ ^ 3 := by rw [hR₁]; simp only [pow_succ', Matrix.mul_assoc]
  have hR₂_sq : (R₂ * D₂) ^ 2 * (Q₂ * S) = Q₂ * S * G₂ ^ 2 := by
    rw [sq, Matrix.mul_assoc (R₂ * D₂), hR₂, ← Matrix.mul_assoc (R₂ * D₂), hR₂,
      Matrix.mul_assoc (Q₂ * S), ← sq]
  have hR₂_cube : (R₂ * D₂) ^ 3 * (Q₂ * S) = Q₂ * S * G₂ ^ 3 := by
    calc (R₂ * D₂) ^ 3 * (Q₂ * S)
        = R₂ * D₂ * ((R₂ * D₂) ^ 2 * (Q₂ * S)) := by rw [pow_succ', Matrix.mul_assoc]
      _ = (R₂ * D₂ * (Q₂ * S)) * G₂ ^ 2 := by rw [hR₂_sq]; simp only [Matrix.mul_assoc]
      _ = Q₂ * S * G₂ ^ 3 := by rw [hR₂]; simp only [pow_succ', Matrix.mul_assoc]
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hsplit : (R₁ * D₁) ^ 4 = (Q₁ * S) * (S * Q₁ * D₁ * (R₁ * D₁) ^ 3) := by
      rw [pow_succ' _ 3, hR₁_eq]; simp only [Matrix.mul_assoc]
    rw [hsplit, trace_mul_cyclic₂]
    have hstep : S * Q₁ * D₁ * (R₁ * D₁) ^ 3 * (Q₁ * S) = G₁ ^ 4 := by
      calc S * Q₁ * D₁ * (R₁ * D₁) ^ 3 * (Q₁ * S)
          = S * Q₁ * D₁ * ((R₁ * D₁) ^ 3 * (Q₁ * S)) := by simp only [Matrix.mul_assoc]
        _ = (S * Q₁ * D₁ * Q₁ * S) * G₁ ^ 3 := by rw [hR₁_cube]; simp only [Matrix.mul_assoc]
        _ = G₁ ^ 4 := by
            change G₁ * G₁ ^ 3 = G₁ ^ 4
            rw [← pow_succ']
    rw [hstep]
  · have hsplit : (R₂ * D₂) ^ 4 = (Q₂ * S) * (S * Q₂ * D₂ * (R₂ * D₂) ^ 3) := by
      rw [pow_succ' _ 3, hR₂_eq]; simp only [Matrix.mul_assoc]
    rw [hsplit, trace_mul_cyclic₂]
    have hstep : S * Q₂ * D₂ * (R₂ * D₂) ^ 3 * (Q₂ * S) = G₂ ^ 4 := by
      calc S * Q₂ * D₂ * (R₂ * D₂) ^ 3 * (Q₂ * S)
          = S * Q₂ * D₂ * ((R₂ * D₂) ^ 3 * (Q₂ * S)) := by simp only [Matrix.mul_assoc]
        _ = (S * Q₂ * D₂ * Q₂ * S) * G₂ ^ 3 := by rw [hR₂_cube]; simp only [Matrix.mul_assoc]
        _ = G₂ ^ 4 := by
            change G₂ * G₂ ^ 3 = G₂ ^ 4
            rw [← pow_succ']
    rw [hstep]
  · have hsplit : P₃inv * D₂ * P₃inv * D₁ * (R₁ * D₁) ^ 2 =
        (Q₁ * S) * (S * Q₂ * D₂ * P₃inv * D₁ * (R₁ * D₁) ^ 2) := by
      conv_lhs => lhs; lhs; lhs; lhs; rw [hP₃_12]
      simp only [Matrix.mul_assoc]
    rw [hsplit, trace_mul_cyclic₂]
    have hstep : S * Q₂ * D₂ * P₃inv * D₁ * (R₁ * D₁) ^ 2 * (Q₁ * S) = G₂ * G₁ ^ 3 := by
      calc S * Q₂ * D₂ * P₃inv * D₁ * (R₁ * D₁) ^ 2 * (Q₁ * S)
          = S * Q₂ * D₂ * (P₃inv * D₁ * ((R₁ * D₁) ^ 2 * (Q₁ * S))) := by
            simp only [Matrix.mul_assoc]
        _ = S * Q₂ * D₂ * ((P₃inv * D₁ * (Q₁ * S)) * G₁ ^ 2) := by
            rw [hR₁_sq]; simp only [Matrix.mul_assoc]
        _ = (S * Q₂ * D₂ * Q₂ * S) * G₁ * G₁ ^ 2 := by
            rw [hP₃D₁]; simp only [Matrix.mul_assoc]
        _ = G₂ * G₁ ^ 3 := by
            change G₂ * G₁ * G₁ ^ 2 = G₂ * G₁ ^ 3
            rw [Matrix.mul_assoc, ← pow_succ']
    rw [hstep, trace_mul_cyclic₂ G₂ (G₁ ^ 3)]
  · have hsplit : P₃inv * D₁ * P₃inv * D₂ * (R₂ * D₂) ^ 2 =
        (Q₂ * S) * (S * Q₁ * D₁ * P₃inv * D₂ * (R₂ * D₂) ^ 2) := by
      conv_lhs => lhs; lhs; lhs; lhs; rw [hP₃_21]
      simp only [Matrix.mul_assoc]
    rw [hsplit, trace_mul_cyclic₂]
    have hstep : S * Q₁ * D₁ * P₃inv * D₂ * (R₂ * D₂) ^ 2 * (Q₂ * S) = G₁ * G₂ ^ 3 := by
      calc S * Q₁ * D₁ * P₃inv * D₂ * (R₂ * D₂) ^ 2 * (Q₂ * S)
          = S * Q₁ * D₁ * (P₃inv * D₂ * ((R₂ * D₂) ^ 2 * (Q₂ * S))) := by
            simp only [Matrix.mul_assoc]
        _ = S * Q₁ * D₁ * ((P₃inv * D₂ * (Q₂ * S)) * G₂ ^ 2) := by
            rw [hR₂_sq]; simp only [Matrix.mul_assoc]
        _ = (S * Q₁ * D₁ * Q₁ * S) * G₂ * G₂ ^ 2 := by
            rw [hP₃D₂]; simp only [Matrix.mul_assoc]
        _ = G₁ * G₂ ^ 3 := by
            change G₁ * G₂ * G₂ ^ 2 = G₁ * G₂ ^ 3
            rw [Matrix.mul_assoc, ← pow_succ']
    rw [hstep]

private lemma trace_F₁_terms_part2
    {P₁d P₁i P₂d P₂i : Matrix ι ι ℝ} {w : ℝ}
    (h₁ : (splitCovPrimary P₁d P₁i w).PosDef)
    (h₂ : (splitCovSecondary P₂d P₂i w).PosDef) :
    ((splitCovSum P₁d P₁i P₂d P₂i w)⁻¹ * splitCovD₁ P₁d w *
        splitCovR₁ P₁d P₁i P₂d P₂i w * splitCovD₁ P₁d w *
        (splitCovSum P₁d P₁i P₂d P₂i w)⁻¹ * splitCovD₂ P₂d w *
        splitCovR₂ P₁d P₁i P₂d P₂i w * splitCovD₂ P₂d w).trace =
      ((splitCovG₁ P₁d P₁i P₂d P₂i w) ^ 2 * (splitCovG₂ P₁d P₁i P₂d P₂i w) ^ 2).trace ∧
    (((splitCovSum P₁d P₁i P₂d P₂i w)⁻¹ * splitCovD₁ P₁d w *
        (splitCovSum P₁d P₁i P₂d P₂i w)⁻¹ * splitCovD₂ P₂d w) ^ 2).trace =
      ((splitCovG₁ P₁d P₁i P₂d P₂i w * splitCovG₂ P₁d P₁i P₂d P₂i w) ^ 2).trace := by
  have hP₃_21 := inv_splitCovSum_eq_Q₂_sqrt_mul_Q₁ h₁ h₂
  have hR₁ := R₁_D₁_mul_Q₁_sqrt h₁ h₂
  have hR₂ := R₂_D₂_mul_Q₂_sqrt h₁ h₂
  have hP₃D₂ := P₃inv_D₂_mul_Q₂_sqrt h₁ h₂
  have hP₃D₁ := P₃inv_D₁_mul_Q₁_sqrt h₁ h₂
  set S := CFC.sqrt (splitCovQ₃ P₁d P₁i P₂d P₂i w)⁻¹
  set Q₁ := splitCovQ₁ P₁d P₁i w; set Q₂ := splitCovQ₂ P₂d P₂i w
  set D₁ := splitCovD₁ P₁d w; set D₂ := splitCovD₂ P₂d w
  set R₁ := splitCovR₁ P₁d P₁i P₂d P₂i w; set R₂ := splitCovR₂ P₁d P₁i P₂d P₂i w
  set P₃inv := (splitCovSum P₁d P₁i P₂d P₂i w)⁻¹
  set G₁ := splitCovG₁ P₁d P₁i P₂d P₂i w; set G₂ := splitCovG₂ P₁d P₁i P₂d P₂i w
  refine ⟨?_, ?_⟩
  · have hsplit : P₃inv * D₁ * R₁ * D₁ * P₃inv * D₂ * R₂ * D₂ =
        (Q₂ * S) * (S * Q₁ * D₁ * R₁ * D₁ * P₃inv * D₂ * R₂ * D₂) := by
      conv_lhs => lhs; lhs; lhs; lhs; lhs; lhs; lhs; rw [hP₃_21]
      simp only [Matrix.mul_assoc]
    rw [hsplit, trace_mul_cyclic₂]
    have hstep : S * Q₁ * D₁ * R₁ * D₁ * P₃inv * D₂ * R₂ * D₂ * (Q₂ * S) = G₁ ^ 2 * G₂ ^ 2 := by
      calc S * Q₁ * D₁ * R₁ * D₁ * P₃inv * D₂ * R₂ * D₂ * (Q₂ * S)
          = S * Q₁ * D₁ * (R₁ * D₁ * (P₃inv * D₂ * (R₂ * D₂ * (Q₂ * S)))) := by
            simp only [Matrix.mul_assoc]
        _ = S * Q₁ * D₁ * (R₁ * D₁ * ((P₃inv * D₂ * (Q₂ * S)) * G₂)) := by
            rw [hR₂]; simp only [Matrix.mul_assoc]
        _ = S * Q₁ * D₁ * ((R₁ * D₁ * (Q₁ * S)) * G₂ * G₂) := by
            rw [hP₃D₂]; simp only [Matrix.mul_assoc]
        _ = (S * Q₁ * D₁ * Q₁ * S) * G₁ * G₂ * G₂ := by
            rw [hR₁]; simp only [Matrix.mul_assoc]
        _ = G₁ ^ 2 * G₂ ^ 2 := by
            change G₁ * G₁ * G₂ * G₂ = G₁ ^ 2 * G₂ ^ 2
            simp only [sq, Matrix.mul_assoc]
    rw [hstep]
  · have hsplit : (P₃inv * D₁ * P₃inv * D₂) ^ 2 =
        (Q₂ * S) * (S * Q₁ * D₁ * P₃inv * D₂ * P₃inv * D₁ * P₃inv * D₂) := by
      rw [sq]
      conv_lhs => lhs; lhs; lhs; lhs; rw [hP₃_21]
      simp only [Matrix.mul_assoc]
    rw [hsplit, trace_mul_cyclic₂]
    have hstep : S * Q₁ * D₁ * P₃inv * D₂ * P₃inv * D₁ * P₃inv * D₂ * (Q₂ * S) = (G₁ * G₂) ^ 2 := by
      calc S * Q₁ * D₁ * P₃inv * D₂ * P₃inv * D₁ * P₃inv * D₂ * (Q₂ * S)
          = S * Q₁ * D₁ * (P₃inv * D₂ * (P₃inv * D₁ * (P₃inv * D₂ * (Q₂ * S)))) := by
            simp only [Matrix.mul_assoc]
        _ = S * Q₁ * D₁ * (P₃inv * D₂ * ((P₃inv * D₁ * (Q₁ * S)) * G₂)) := by
            rw [hP₃D₂]; simp only [Matrix.mul_assoc]
        _ = S * Q₁ * D₁ * ((P₃inv * D₂ * (Q₂ * S)) * G₁ * G₂) := by
            rw [hP₃D₁]; simp only [Matrix.mul_assoc]
        _ = (S * Q₁ * D₁ * Q₁ * S) * G₂ * G₁ * G₂ := by
            rw [hP₃D₂]; simp only [Matrix.mul_assoc]
        _ = (G₁ * G₂) ^ 2 := by
            change G₁ * G₂ * G₁ * G₂ = (G₁ * G₂) ^ 2
            simp only [sq, Matrix.mul_assoc]
    rw [hstep]

/-- Trace compression identity `F₁(w) = tr((G₁/w₁ + G₂/w₂)⁴)` (`app:dif4_F1`). -/
theorem splitCovFourthF₁_eq_trace_pow_four
    {P₁d P₁i P₂d P₂i : Matrix ι ι ℝ} {w : ℝ}
    (h₁ : (splitCovPrimary P₁d P₁i w).PosDef)
    (h₂ : (splitCovSecondary P₂d P₂i w).PosDef) :
    splitCovFourthF₁ P₁d P₁i P₂d P₂i w =
      (((-w)⁻¹ • splitCovG₁ P₁d P₁i P₂d P₂i w +
        (1 - w)⁻¹ • splitCovG₂ P₁d P₁i P₂d P₂i w) ^ 4).trace := by
  obtain ⟨ha, hb, hc, hd⟩ := trace_F₁_terms_part1 h₁ h₂
  obtain ⟨he, hf⟩ := trace_F₁_terms_part2 h₁ h₂
  set w₁ := -w; set w₂ := 1 - w
  set G₁ := splitCovG₁ P₁d P₁i P₂d P₂i w; set G₂ := splitCovG₂ P₁d P₁i P₂d P₂i w
  set X := w₁⁻¹ • G₁; set Y := w₂⁻¹ • G₂
  have hexp : (X + Y) ^ 4 = X ^ 4 + Y ^ 4 +
      (X ^ 3 * Y + X ^ 2 * Y * X + X * Y * X ^ 2 + Y * X ^ 3) +
      (Y ^ 3 * X + Y ^ 2 * X * Y + Y * X * Y ^ 2 + X * Y ^ 3) +
      (X ^ 2 * Y ^ 2 + Y ^ 2 * X ^ 2 + X * Y ^ 2 * X + Y * X ^ 2 * Y +
        (X * Y) ^ 2 + (Y * X) ^ 2) := by
    simp only [pow_succ, pow_zero, Matrix.one_mul]
    noncomm_ring
  have hc31 : (X ^ 3 * Y + X ^ 2 * Y * X + X * Y * X ^ 2 + Y * X ^ 3).trace =
      (4 / (w₁ ^ 3 * w₂)) * (G₁ ^ 3 * G₂).trace := by
    have h1 : (X ^ 3 * Y).trace = (G₁ ^ 3 * G₂).trace * (w₁ ^ 3 * w₂)⁻¹ := by
      simp only [X, Y, smul_pow, inv_pow, mul_inv, smul_mul_smul_comm, Matrix.trace_smul,
        smul_eq_mul]
      ring
    have h2 : (X ^ 2 * Y * X).trace = (X ^ 3 * Y).trace := by
      rw [trace_mul_cyclic₃ (X ^ 2) Y X, trace_mul_cyclic₃ Y X (X ^ 2)]; congr 1
      simp only [pow_succ, pow_zero, Matrix.one_mul, Matrix.mul_assoc]
    have h3 : (X * Y * X ^ 2).trace = (X ^ 3 * Y).trace := by
      rw [trace_mul_cyclic₃ X Y (X ^ 2), trace_mul_cyclic₃ Y (X ^ 2) X]; congr 1
    have h4 : (Y * X ^ 3).trace = (X ^ 3 * Y).trace := trace_mul_cyclic₂ Y (X ^ 3)
    simp only [Matrix.trace_add, h2, h3, h4, h1]
    ring
  have hc13 : (Y ^ 3 * X + Y ^ 2 * X * Y + Y * X * Y ^ 2 + X * Y ^ 3).trace =
      (4 / (w₁ * w₂ ^ 3)) * (G₁ * G₂ ^ 3).trace := by
    have h1 : (X * Y ^ 3).trace = (G₁ * G₂ ^ 3).trace * (w₁ * w₂ ^ 3)⁻¹ := by
      simp only [X, Y, smul_pow, inv_pow, mul_inv, smul_mul_smul_comm, Matrix.trace_smul,
        smul_eq_mul]
      ring
    have h2 : (Y ^ 2 * X * Y).trace = (X * Y ^ 3).trace := by
      rw [trace_mul_cyclic₃ (Y ^ 2) X Y]; congr 1
      simp only [pow_succ, pow_zero, Matrix.one_mul, Matrix.mul_assoc]
    have h3 : (Y * X * Y ^ 2).trace = (X * Y ^ 3).trace := by
      rw [trace_mul_cyclic₃ Y X (Y ^ 2), Matrix.mul_assoc, ← pow_succ]
    have h4 : (Y ^ 3 * X).trace = (X * Y ^ 3).trace := trace_mul_cyclic₂ (Y ^ 3) X
    simp only [Matrix.trace_add, h2, h3, h4, h1]
    ring
  have hc22 : (X ^ 2 * Y ^ 2 + Y ^ 2 * X ^ 2 + X * Y ^ 2 * X + Y * X ^ 2 * Y +
        (X * Y) ^ 2 + (Y * X) ^ 2).trace =
      (4 / (w₁ ^ 2 * w₂ ^ 2)) * (G₁ ^ 2 * G₂ ^ 2).trace +
        (2 / (w₁ ^ 2 * w₂ ^ 2)) * ((G₁ * G₂) ^ 2).trace := by
    have h1 : (X ^ 2 * Y ^ 2).trace = (G₁ ^ 2 * G₂ ^ 2).trace * (w₁ ^ 2 * w₂ ^ 2)⁻¹ := by
      simp only [X, Y, smul_pow, inv_pow, mul_inv, smul_mul_smul_comm, Matrix.trace_smul,
        smul_eq_mul]
      ring
    have h2 : (Y ^ 2 * X ^ 2).trace = (X ^ 2 * Y ^ 2).trace := trace_mul_cyclic₂ (Y ^ 2) (X ^ 2)
    have h3 : (X * Y ^ 2 * X).trace = (X ^ 2 * Y ^ 2).trace := by
      rw [trace_mul_cyclic₃ X (Y ^ 2) X, trace_mul_cyclic₃ (Y ^ 2) X X]; congr 1
      simp only [pow_succ, pow_zero, Matrix.one_mul, Matrix.mul_assoc]
    have h4 : (Y * X ^ 2 * Y).trace = (X ^ 2 * Y ^ 2).trace := by
      rw [trace_mul_cyclic₃ Y (X ^ 2) Y]; congr 1
      simp only [pow_succ, pow_zero, Matrix.one_mul, Matrix.mul_assoc]
    have h5 : ((X * Y) ^ 2).trace = ((G₁ * G₂) ^ 2).trace * (w₁ ^ 2 * w₂ ^ 2)⁻¹ := by
      simp only [X, Y, smul_mul_smul_comm, smul_pow, mul_inv, Matrix.trace_smul, smul_eq_mul]
      ring
    have h6 : ((Y * X) ^ 2).trace = ((X * Y) ^ 2).trace := by
      rw [sq, sq, Matrix.mul_assoc, trace_mul_cyclic₂ Y (X * (Y * X)), ← Matrix.mul_assoc,
        ← Matrix.mul_assoc]
    simp only [Matrix.trace_add, h2, h3, h4, h6, h1, h5]
    ring
  rw [splitCovFourthF₁_def]
  rw [ha, hb, hc, hd, he, hf, hexp, Matrix.trace_add, Matrix.trace_add, Matrix.trace_add,
    Matrix.trace_add, hc31, hc13, hc22]
  simp only [X, Y, smul_pow, inv_pow, Matrix.trace_smul, smul_eq_mul]
  dsimp only [w₁, w₂]
  ring

/-- Nonnegativity of `splitCovFourthF₁` (`eq:dif4_F1`). -/
theorem splitCovFourthF₁_nonneg
    {P₁d P₁i P₂d P₂i : Matrix ι ι ℝ} {w : ℝ}
    (h₁d : P₁d.IsSymm) (h₁i : P₁i.IsSymm) (h₂d : P₂d.IsSymm) (h₂i : P₂i.IsSymm)
    (h₁ : (splitCovPrimary P₁d P₁i w).PosDef)
    (h₂ : (splitCovSecondary P₂d P₂i w).PosDef) :
    0 ≤ splitCovFourthF₁ P₁d P₁i P₂d P₂i w := by
  rw [splitCovFourthF₁_eq_trace_pow_four h₁ h₂]
  have hsym : ((-w)⁻¹ • splitCovG₁ P₁d P₁i P₂d P₂i w +
      (1 - w)⁻¹ • splitCovG₂ P₁d P₁i P₂d P₂i w).IsSymm :=
    ((isSymm_splitCovG₁ h₁d h₁i).smul _).add ((isSymm_splitCovG₂ h₂d h₂i).smul _)
  exact (posSemidef_pow_four_of_isSymm hsym).trace_nonneg

end AppendixA1F1Nonneg

/-! ### Appendix A.2: Positive Semidefiniteness of `F₂` and `F₃` -/

section AppendixA2F2F3Nonneg

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma cfc_sqrt_mul_one_sub_Q₁_D₁_pow {P₁d P₁i : Matrix ι ι ℝ} {w : ℝ}
    (hD₁ : (splitCovD₁ P₁d w).PosSemidef) (k : ℕ) :
    CFC.sqrt (splitCovD₁ P₁d w) * (1 - splitCovQ₁ P₁d P₁i w * splitCovD₁ P₁d w) ^ k =
      (splitCovE₁ P₁d P₁i w) ^ k * CFC.sqrt (splitCovD₁ P₁d w) := by
  have hR_sq : CFC.sqrt (splitCovD₁ P₁d w) * CFC.sqrt (splitCovD₁ P₁d w) = splitCovD₁ P₁d w :=
    CFC.sqrt_mul_sqrt_self _ hD₁.nonneg
  set R := CFC.sqrt (splitCovD₁ P₁d w)
  have h1 : R * (1 - splitCovQ₁ P₁d P₁i w * splitCovD₁ P₁d w) =
      splitCovE₁ P₁d P₁i w * R := by
    rw [splitCovE₁_def]
    conv_lhs => rhs; rhs; rhs; rw [← hR_sq]
    noncomm_ring
  set A := 1 - splitCovQ₁ P₁d P₁i w * splitCovD₁ P₁d w
  set E := splitCovE₁ P₁d P₁i w
  induction k with
  | zero => simp
  | succ k ih =>
    calc R * A ^ (k + 1)
        = (R * A ^ k) * A := by rw [pow_succ, ← Matrix.mul_assoc]
      _ = E ^ k * (R * A) := by rw [ih, Matrix.mul_assoc]
      _ = E ^ (k + 1) * R := by rw [h1, ← Matrix.mul_assoc, ← pow_succ]

private lemma splitCovS₁_transpose {P₁d P₁i P₂d P₂i : Matrix ι ι ℝ} {w : ℝ}
    (h₁d : P₁d.PosSemidef) (h₁i : P₁i.PosSemidef) :
    (splitCovS₁ P₁d P₁i P₂d P₂i w)ᵀ =
      CFC.sqrt (splitCovQ₃ P₁d P₁i P₂d P₂i w)⁻¹ * splitCovQ₁ P₁d P₁i w *
        CFC.sqrt (splitCovD₁ P₁d w) := by
  have hQ₁ : (splitCovQ₁ P₁d P₁i w)ᵀ = splitCovQ₁ P₁d P₁i w :=
    ((isSymm_splitCovPrimary h₁d.isHermitian.isSymm h₁i.isHermitian.isSymm w).inv).eq
  have hSt : (CFC.sqrt (splitCovQ₃ P₁d P₁i P₂d P₂i w)⁻¹)ᵀ =
      CFC.sqrt (splitCovQ₃ P₁d P₁i P₂d P₂i w)⁻¹ :=
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)).isHermitian.isSymm.eq
  have hRt : (CFC.sqrt (splitCovD₁ P₁d w))ᵀ = CFC.sqrt (splitCovD₁ P₁d w) :=
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)).isHermitian.isSymm.eq
  rw [splitCovS₁_def]
  simp only [Matrix.transpose_mul, hSt, hRt, hQ₁, Matrix.mul_assoc]

private lemma splitCovS₂_transpose {P₁d P₁i P₂d P₂i : Matrix ι ι ℝ} {w : ℝ}
    (h₂d : P₂d.PosSemidef) (h₂i : P₂i.PosSemidef) :
    (splitCovS₂ P₁d P₁i P₂d P₂i w)ᵀ =
      CFC.sqrt (splitCovQ₃ P₁d P₁i P₂d P₂i w)⁻¹ * splitCovQ₂ P₂d P₂i w *
        CFC.sqrt (splitCovD₂ P₂d w) := by
  have hQ₂ : (splitCovQ₂ P₂d P₂i w)ᵀ = splitCovQ₂ P₂d P₂i w :=
    ((isSymm_splitCovSecondary h₂d.isHermitian.isSymm h₂i.isHermitian.isSymm w).inv).eq
  have hSt : (CFC.sqrt (splitCovQ₃ P₁d P₁i P₂d P₂i w)⁻¹)ᵀ =
      CFC.sqrt (splitCovQ₃ P₁d P₁i P₂d P₂i w)⁻¹ :=
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)).isHermitian.isSymm.eq
  have hRt : (CFC.sqrt (splitCovD₂ P₂d w))ᵀ = CFC.sqrt (splitCovD₂ P₂d w) :=
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)).isHermitian.isSymm.eq
  rw [splitCovS₂_def]
  simp only [Matrix.transpose_mul, hSt, hRt, hQ₂, Matrix.mul_assoc]

private lemma trace_R₁_D₁_pow_mul_one_sub_pow {P₁d P₁i P₂d P₂i : Matrix ι ι ℝ} {w : ℝ}
    (h₁d : P₁d.PosSemidef) (h₁i : P₁i.PosSemidef) (hw : 0 < w)
    (h₁ : (splitCovPrimary P₁d P₁i w).PosDef)
    (h₂ : (splitCovSecondary P₂d P₂i w).PosDef) (m k : ℕ) :
    ((splitCovR₁ P₁d P₁i P₂d P₂i w * splitCovD₁ P₁d w) ^ (m + 1) *
      (1 - splitCovQ₁ P₁d P₁i w * splitCovD₁ P₁d w) ^ k).trace =
      ((splitCovG₁ P₁d P₁i P₂d P₂i w) ^ m *
        (splitCovS₁ P₁d P₁i P₂d P₂i w)ᵀ *
        (splitCovE₁ P₁d P₁i w) ^ k *
        splitCovS₁ P₁d P₁i P₂d P₂i w).trace := by
  have hD₁_psd : (splitCovD₁ P₁d w).PosSemidef := posSemidef_splitCovD₁ h₁d hw
  have hR_sq : CFC.sqrt (splitCovD₁ P₁d w) * CFC.sqrt (splitCovD₁ P₁d w) = splitCovD₁ P₁d w :=
    CFC.sqrt_mul_sqrt_self _ hD₁_psd.nonneg
  have hR₁_eq := splitCovR₁_eq_Q₁_sqrt_mul h₁ h₂
  have hR₁_mul := R₁_D₁_mul_Q₁_sqrt h₁ h₂
  have hS₁t := splitCovS₁_transpose (P₂d := P₂d) (P₂i := P₂i) (w := w) h₁d h₁i
  have hEk := cfc_sqrt_mul_one_sub_Q₁_D₁_pow (P₁i := P₁i) hD₁_psd k
  set S := CFC.sqrt (splitCovQ₃ P₁d P₁i P₂d P₂i w)⁻¹; set R := CFC.sqrt (splitCovD₁ P₁d w)
  set Q₁ := splitCovQ₁ P₁d P₁i w; set D₁ := splitCovD₁ P₁d w
  set R₁ := splitCovR₁ P₁d P₁i P₂d P₂i w; set G₁ := splitCovG₁ P₁d P₁i P₂d P₂i w
  set S₁ := splitCovS₁ P₁d P₁i P₂d P₂i w; set E₁ := splitCovE₁ P₁d P₁i w
  have hpowG : ∀ n : ℕ, (R₁ * D₁) ^ n * (Q₁ * S) = (Q₁ * S) * G₁ ^ n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      calc (R₁ * D₁) ^ (n + 1) * (Q₁ * S)
          = (R₁ * D₁) ^ n * (R₁ * D₁ * (Q₁ * S)) := by rw [pow_succ, Matrix.mul_assoc]
        _ = ((R₁ * D₁) ^ n * (Q₁ * S)) * G₁ := by rw [hR₁_mul, ← Matrix.mul_assoc]
        _ = (Q₁ * S) * G₁ ^ (n + 1) := by rw [ih, Matrix.mul_assoc, ← pow_succ]
  have hsplit : (R₁ * D₁) ^ (m + 1) * (1 - Q₁ * D₁) ^ k =
      (R₁ * D₁) ^ m * ((Q₁ * S) * (S * Q₁ * R * (R * (1 - Q₁ * D₁) ^ k))) := by
    rw [pow_succ]
    conv_lhs => lhs; rhs; rw [hR₁_eq, ← hR_sq]
    simp only [Matrix.mul_assoc]
  have hrot : (Q₁ * S * S * Q₁ * R * R * (1 - Q₁ * D₁) ^ k * (R₁ * D₁) ^ m).trace =
      (S * Q₁ * R * (R * (1 - Q₁ * D₁) ^ k) * (R₁ * D₁) ^ m * (Q₁ * S)).trace := by
    rw [← trace_mul_cyclic₂ (Q₁ * S)]; congr 1; simp only [Matrix.mul_assoc]
  rw [hsplit, trace_mul_cyclic₂ ((R₁ * D₁) ^ m)]
  simp only [← Matrix.mul_assoc]
  rw [hrot]
  have hstep : S * Q₁ * R * (R * (1 - Q₁ * D₁) ^ k) * (R₁ * D₁) ^ m * (Q₁ * S) =
      S₁ᵀ * E₁ ^ k * S₁ * G₁ ^ m := by
    calc S * Q₁ * R * (R * (1 - Q₁ * D₁) ^ k) * (R₁ * D₁) ^ m * (Q₁ * S)
        = (S * Q₁ * R) * (R * (1 - Q₁ * D₁) ^ k) * ((R₁ * D₁) ^ m * (Q₁ * S)) := by
          simp only [Matrix.mul_assoc]
      _ = S₁ᵀ * (E₁ ^ k * R) * ((Q₁ * S) * G₁ ^ m) := by
          rw [hS₁t, hEk, hpowG m]
      _ = S₁ᵀ * E₁ ^ k * (R * Q₁ * S) * G₁ ^ m := by
          simp only [Matrix.mul_assoc]
      _ = S₁ᵀ * E₁ ^ k * S₁ * G₁ ^ m := rfl
  simp only [Matrix.mul_assoc] at hstep ⊢
  rw [hstep, ← Matrix.mul_assoc, ← Matrix.mul_assoc, trace_mul_cyclic₂ (S₁ᵀ * E₁ ^ k * S₁) (G₁ ^ m)]
  simp only [Matrix.mul_assoc]

private lemma trace_cross_F₂_terms {P₁d P₁i P₂d P₂i : Matrix ι ι ℝ} {w : ℝ}
    (h₁d : P₁d.PosSemidef) (h₁i : P₁i.PosSemidef) (hw : 0 < w)
    (h₁ : (splitCovPrimary P₁d P₁i w).PosDef)
    (h₂ : (splitCovSecondary P₂d P₂i w).PosDef) :
    let P₃inv := (splitCovSum P₁d P₁i P₂d P₂i w)⁻¹
    let D₁ := splitCovD₁ P₁d w
    let D₂ := splitCovD₂ P₂d w
    let Q₁ := splitCovQ₁ P₁d P₁i w
    let R₁ := splitCovR₁ P₁d P₁i P₂d P₂i w
    let R₂ := splitCovR₂ P₁d P₁i P₂d P₂i w
    let G₁ := splitCovG₁ P₁d P₁i P₂d P₂i w
    let G₂ := splitCovG₂ P₁d P₁i P₂d P₂i w
    let S₁ := splitCovS₁ P₁d P₁i P₂d P₂i w
    let E₁ := splitCovE₁ P₁d P₁i w
    (P₃inv * D₂ * P₃inv * D₁ * (1 - Q₁ * D₁) ^ 2).trace = (G₂ * S₁ᵀ * E₁ ^ 2 * S₁).trace ∧
    (R₁ * D₁ * P₃inv * D₂ * P₃inv * D₁ * (1 - Q₁ * D₁)).trace = (G₁ * G₂ * S₁ᵀ * E₁ * S₁).trace ∧
    (P₃inv * D₂ * P₃inv * D₁ * R₁ * D₁ * (1 - Q₁ * D₁)).trace = (G₂ * G₁ * S₁ᵀ * E₁ * S₁).trace ∧
    (P₃inv * D₂ * R₂ * D₂ * P₃inv * D₁ * (1 - Q₁ * D₁)).trace = (G₂ ^ 2 * S₁ᵀ * E₁ * S₁).trace := by
  have hD₁_psd : (splitCovD₁ P₁d w).PosSemidef := posSemidef_splitCovD₁ h₁d hw
  have hR_sq : CFC.sqrt (splitCovD₁ P₁d w) * CFC.sqrt (splitCovD₁ P₁d w) = splitCovD₁ P₁d w :=
    CFC.sqrt_mul_sqrt_self _ hD₁_psd.nonneg
  have hS₁t := splitCovS₁_transpose (P₂d := P₂d) (P₂i := P₂i) (w := w) h₁d h₁i
  have hE1 : CFC.sqrt (splitCovD₁ P₁d w) * (1 - splitCovQ₁ P₁d P₁i w * splitCovD₁ P₁d w) =
      splitCovE₁ P₁d P₁i w * CFC.sqrt (splitCovD₁ P₁d w) := by
    simpa only [pow_one] using cfc_sqrt_mul_one_sub_Q₁_D₁_pow hD₁_psd 1
  have hE2 : CFC.sqrt (splitCovD₁ P₁d w) * (1 - splitCovQ₁ P₁d P₁i w * splitCovD₁ P₁d w) ^ 2 =
      splitCovE₁ P₁d P₁i w ^ 2 * CFC.sqrt (splitCovD₁ P₁d w) :=
    cfc_sqrt_mul_one_sub_Q₁_D₁_pow hD₁_psd 2
  have hP₃D₂ := P₃inv_D₂_mul_Q₂_sqrt h₁ h₂
  have hP₃D₁ := P₃inv_D₁_mul_Q₁_sqrt h₁ h₂
  have hR₁D₁ := R₁_D₁_mul_Q₁_sqrt h₁ h₂
  have hR₂D₂ := R₂_D₂_mul_Q₂_sqrt h₁ h₂
  set R := CFC.sqrt (splitCovD₁ P₁d w)
  have hP₃D₁_decomp : (splitCovSum P₁d P₁i P₂d P₂i w)⁻¹ * splitCovD₁ P₁d w =
      splitCovQ₂ P₂d P₂i w * CFC.sqrt (splitCovQ₃ P₁d P₁i P₂d P₂i w)⁻¹ *
        CFC.sqrt (splitCovQ₃ P₁d P₁i P₂d P₂i w)⁻¹ * splitCovQ₁ P₁d P₁i w * R * R := by
    rw [inv_splitCovSum_eq_Q₂_sqrt_mul_Q₁ h₁ h₂, ← hR_sq]
    simp only [R, Matrix.mul_assoc]
  have hR₁D₁_decomp : splitCovR₁ P₁d P₁i P₂d P₂i w * splitCovD₁ P₁d w =
      splitCovQ₁ P₁d P₁i w * CFC.sqrt (splitCovQ₃ P₁d P₁i P₂d P₂i w)⁻¹ *
        CFC.sqrt (splitCovQ₃ P₁d P₁i P₂d P₂i w)⁻¹ * splitCovQ₁ P₁d P₁i w * R * R := by
    rw [splitCovR₁_eq_Q₁_sqrt_mul h₁ h₂, ← hR_sq]
    simp only [R, Matrix.mul_assoc]
  set P₃inv := (splitCovSum P₁d P₁i P₂d P₂i w)⁻¹
  set D₁ := splitCovD₁ P₁d w
  set D₂ := splitCovD₂ P₂d w
  set Q₁ := splitCovQ₁ P₁d P₁i w
  set R₁ := splitCovR₁ P₁d P₁i P₂d P₂i w
  set R₂ := splitCovR₂ P₁d P₁i P₂d P₂i w
  set G₁ := splitCovG₁ P₁d P₁i P₂d P₂i w
  set G₂ := splitCovG₂ P₁d P₁i P₂d P₂i w
  set S₁ := splitCovS₁ P₁d P₁i P₂d P₂i w
  set E₁ := splitCovE₁ P₁d P₁i w
  set S := CFC.sqrt (splitCovQ₃ P₁d P₁i P₂d P₂i w)⁻¹
  set Q₂ := splitCovQ₂ P₂d P₂i w
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hsplit : P₃inv * D₂ * P₃inv * D₁ * (1 - Q₁ * D₁) ^ 2 =
        (P₃inv * D₂) * ((Q₂ * S) * (S * Q₁ * R * (R * (1 - Q₁ * D₁) ^ 2))) := by
      conv_lhs => rw [Matrix.mul_assoc (P₃inv * D₂) P₃inv D₁, hP₃D₁_decomp]
      simp only [Matrix.mul_assoc]
    have hrot : (Q₂ * S * (S * Q₁ * R * (R * (1 - Q₁ * D₁) ^ 2)) * P₃inv * D₂).trace =
        (S * Q₁ * R * (R * (1 - Q₁ * D₁) ^ 2) * (P₃inv * D₂) * (Q₂ * S)).trace := by
      rw [← trace_mul_cyclic₂ (Q₂ * S)]; congr 1; simp only [Matrix.mul_assoc]
    rw [hsplit, trace_mul_cyclic₂ (P₃inv * D₂), ← Matrix.mul_assoc, hrot]
    have hstep : S * Q₁ * R * (R * (1 - Q₁ * D₁) ^ 2) * (P₃inv * D₂) * (Q₂ * S) =
        S₁ᵀ * E₁ ^ 2 * S₁ * G₂ := by
      calc S * Q₁ * R * (R * (1 - Q₁ * D₁) ^ 2) * (P₃inv * D₂) * (Q₂ * S)
          = (S * Q₁ * R) * (R * (1 - Q₁ * D₁) ^ 2) * (P₃inv * D₂ * (Q₂ * S)) := by
            simp only [Matrix.mul_assoc]
        _ = S₁ᵀ * E₁ ^ 2 * (R * Q₁ * S) * G₂ := by
            rw [hS₁t, hE2, hP₃D₂]; simp only [Matrix.mul_assoc]
        _ = S₁ᵀ * E₁ ^ 2 * S₁ * G₂ := rfl
    rw [hstep, trace_mul_cyclic₂ (S₁ᵀ * E₁ ^ 2 * S₁) G₂]
    simp only [Matrix.mul_assoc]
  · have hsplit : R₁ * D₁ * P₃inv * D₂ * P₃inv * D₁ * (1 - Q₁ * D₁) =
        (R₁ * D₁ * P₃inv * D₂) * ((Q₂ * S) * (S * Q₁ * R * (R * (1 - Q₁ * D₁)))) := by
      conv_lhs => rw [Matrix.mul_assoc (R₁ * D₁ * P₃inv * D₂) P₃inv D₁, hP₃D₁_decomp]
      simp only [Matrix.mul_assoc]
    have hrot : (Q₂ * S * (S * Q₁ * R * (R * (1 - Q₁ * D₁))) * (R₁ * D₁ * P₃inv) * D₂).trace =
        (S * Q₁ * R * (R * (1 - Q₁ * D₁)) * (R₁ * D₁ * P₃inv * D₂) * (Q₂ * S)).trace := by
      rw [← trace_mul_cyclic₂ (Q₂ * S)]; congr 1; simp only [Matrix.mul_assoc]
    rw [hsplit, trace_mul_cyclic₂ (R₁ * D₁ * P₃inv * D₂), ← Matrix.mul_assoc, hrot]
    have hstep : S * Q₁ * R * (R * (1 - Q₁ * D₁)) * (R₁ * D₁ * P₃inv * D₂) * (Q₂ * S) =
        S₁ᵀ * E₁ * S₁ * G₁ * G₂ := by
      calc S * Q₁ * R * (R * (1 - Q₁ * D₁)) * (R₁ * D₁ * P₃inv * D₂) * (Q₂ * S)
          = (S * Q₁ * R) * (R * (1 - Q₁ * D₁)) * (R₁ * D₁ * (P₃inv * D₂ * (Q₂ * S))) := by
            simp only [Matrix.mul_assoc]
        _ = S₁ᵀ * E₁ * (R * (R₁ * D₁ * (Q₁ * S)) * G₂) := by
            rw [hS₁t, hE1, hP₃D₂]; simp only [Matrix.mul_assoc]
        _ = S₁ᵀ * E₁ * (R * Q₁ * S) * G₁ * G₂ := by
            rw [hR₁D₁]; simp only [Matrix.mul_assoc]
        _ = S₁ᵀ * E₁ * S₁ * G₁ * G₂ := rfl
    rw [hstep, trace_mul_cyclic₂ (S₁ᵀ * E₁ * S₁ * G₁) G₂,
      ← Matrix.mul_assoc G₂ (S₁ᵀ * E₁ * S₁) G₁, trace_mul_cyclic₂ (G₂ * (S₁ᵀ * E₁ * S₁)) G₁]
    simp only [Matrix.mul_assoc]
  · have hsplit : P₃inv * D₂ * P₃inv * D₁ * R₁ * D₁ * (1 - Q₁ * D₁) =
        (P₃inv * D₂ * P₃inv * D₁) * ((Q₁ * S) * (S * Q₁ * R * (R * (1 - Q₁ * D₁)))) := by
      conv_lhs => rw [Matrix.mul_assoc (P₃inv * D₂ * P₃inv * D₁) R₁ D₁, hR₁D₁_decomp]
      simp only [Matrix.mul_assoc]
    have hrot : (Q₁ * S * (S * Q₁ * R * (R * (1 - Q₁ * D₁))) * (P₃inv * D₂ * P₃inv) * D₁).trace =
        (S * Q₁ * R * (R * (1 - Q₁ * D₁)) * (P₃inv * D₂ * P₃inv * D₁) * (Q₁ * S)).trace := by
      rw [← trace_mul_cyclic₂ (Q₁ * S)]; congr 1; simp only [Matrix.mul_assoc]
    rw [hsplit, trace_mul_cyclic₂ (P₃inv * D₂ * P₃inv * D₁), ← Matrix.mul_assoc, hrot]
    have hstep : S * Q₁ * R * (R * (1 - Q₁ * D₁)) * (P₃inv * D₂ * P₃inv * D₁) * (Q₁ * S) =
        S₁ᵀ * E₁ * S₁ * G₂ * G₁ := by
      calc S * Q₁ * R * (R * (1 - Q₁ * D₁)) * (P₃inv * D₂ * P₃inv * D₁) * (Q₁ * S)
          = (S * Q₁ * R) * (R * (1 - Q₁ * D₁)) * (P₃inv * D₂ * (P₃inv * D₁ * (Q₁ * S))) := by
            simp only [Matrix.mul_assoc]
        _ = S₁ᵀ * E₁ * (R * (P₃inv * D₂ * (Q₂ * S)) * G₁) := by
            rw [hS₁t, hE1, hP₃D₁]; simp only [Matrix.mul_assoc]
        _ = S₁ᵀ * E₁ * (R * Q₁ * S) * G₂ * G₁ := by
            rw [hP₃D₂]; simp only [Matrix.mul_assoc]
        _ = S₁ᵀ * E₁ * S₁ * G₂ * G₁ := rfl
    rw [hstep, trace_mul_cyclic₂ (S₁ᵀ * E₁ * S₁ * G₂) G₁,
      ← Matrix.mul_assoc G₁ (S₁ᵀ * E₁ * S₁) G₂, trace_mul_cyclic₂ (G₁ * (S₁ᵀ * E₁ * S₁)) G₂]
    simp only [Matrix.mul_assoc]
  · have hsplit : P₃inv * D₂ * R₂ * D₂ * P₃inv * D₁ * (1 - Q₁ * D₁) =
        (P₃inv * D₂ * R₂ * D₂) * ((Q₂ * S) * (S * Q₁ * R * (R * (1 - Q₁ * D₁)))) := by
      conv_lhs => rw [Matrix.mul_assoc (P₃inv * D₂ * R₂ * D₂) P₃inv D₁, hP₃D₁_decomp]
      simp only [Matrix.mul_assoc]
    have hrot : (Q₂ * S * (S * Q₁ * R * (R * (1 - Q₁ * D₁))) * (P₃inv * D₂ * R₂) * D₂).trace =
        (S * Q₁ * R * (R * (1 - Q₁ * D₁)) * (P₃inv * D₂ * R₂ * D₂) * (Q₂ * S)).trace := by
      rw [← trace_mul_cyclic₂ (Q₂ * S)]; congr 1; simp only [Matrix.mul_assoc]
    rw [hsplit, trace_mul_cyclic₂ (P₃inv * D₂ * R₂ * D₂), ← Matrix.mul_assoc, hrot]
    have hstep : S * Q₁ * R * (R * (1 - Q₁ * D₁)) * (P₃inv * D₂ * R₂ * D₂) * (Q₂ * S) =
        S₁ᵀ * E₁ * S₁ * G₂ ^ 2 := by
      calc S * Q₁ * R * (R * (1 - Q₁ * D₁)) * (P₃inv * D₂ * R₂ * D₂) * (Q₂ * S)
          = (S * Q₁ * R) * (R * (1 - Q₁ * D₁)) * (P₃inv * D₂ * (R₂ * D₂ * (Q₂ * S))) := by
            simp only [Matrix.mul_assoc]
        _ = S₁ᵀ * E₁ * (R * (P₃inv * D₂ * (Q₂ * S)) * G₂) := by
            rw [hS₁t, hE1, hR₂D₂]; simp only [Matrix.mul_assoc]
        _ = S₁ᵀ * E₁ * (R * Q₁ * S) * G₂ * G₂ := by
            rw [hP₃D₂]; simp only [Matrix.mul_assoc]
        _ = S₁ᵀ * E₁ * S₁ * G₂ * G₂ := rfl
        _ = S₁ᵀ * E₁ * S₁ * G₂ ^ 2 := by
            rw [Matrix.mul_assoc, ← sq]
    rw [hstep, trace_mul_cyclic₂ (S₁ᵀ * E₁ * S₁) (G₂ ^ 2)]
    simp only [Matrix.mul_assoc]

/-- Spectral cubic trace nonnegativity for real symmetric `X` and positive semidefinite `Y`
(`eq:dif4_F2_new2`). -/
private lemma trace_spectral_cubic_nonneg {X Y S₁ : Matrix ι ι ℝ}
    (hX : X.IsSymm) (hY : Y.PosSemidef) :
    0 ≤ (X ^ 2 * S₁ᵀ * Y * S₁ + X * S₁ᵀ * Y ^ 2 * S₁ + S₁ᵀ * Y ^ 3 * S₁).trace := by
  have hXh : X.IsHermitian := isHermitian_iff_isSymm.mpr hX
  have hYh : Y.IsHermitian := hY.isHermitian
  set U : Matrix ι ι ℝ := (hXh.eigenvectorUnitary : Matrix ι ι ℝ)
  set V : Matrix ι ι ℝ := (hYh.eigenvectorUnitary : Matrix ι ι ℝ)
  set x : ι → ℝ := hXh.eigenvalues
  set y : ι → ℝ := hYh.eigenvalues
  have hU_star : star U = Uᵀ := by
    rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial]
  have hV_star : star V = Vᵀ := by
    rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial]
  have hUU : Uᵀ * U = 1 := by
    rw [← hU_star]; exact Unitary.coe_star_mul_self hXh.eigenvectorUnitary
  have hUUt : U * Uᵀ = 1 := by
    rw [← hU_star]; exact Unitary.coe_mul_star_self hXh.eigenvectorUnitary
  have hVV : Vᵀ * V = 1 := by
    rw [← hV_star]; exact Unitary.coe_star_mul_self hYh.eigenvectorUnitary
  have hVVt : V * Vᵀ = 1 := by
    rw [← hV_star]; exact Unitary.coe_mul_star_self hYh.eigenvectorUnitary
  have hUXU : Uᵀ * X * U = diagonal x := by
    rw [← hU_star]
    simpa [U, Unitary.conjStarAlgAut_apply] using hXh.conjStarAlgAut_star_eigenvectorUnitary
  have hVYV : Vᵀ * Y * V = diagonal y := by
    rw [← hV_star]
    simpa [V, Unitary.conjStarAlgAut_apply] using hYh.conjStarAlgAut_star_eigenvectorUnitary
  have hy_nonneg : ∀ j, 0 ≤ y j := Matrix.posSemidef_diagonal_iff.mp <| by
    rw [← hVYV]
    simpa [conjTranspose_eq_transpose_of_trivial] using hY.conjTranspose_mul_mul_same V
  have hX_eq : X = U * diagonal x * Uᵀ := by
    calc X = (U * Uᵀ) * X * (U * Uᵀ) := by rw [hUUt, Matrix.one_mul, Matrix.mul_one]
      _ = U * (Uᵀ * X * U) * Uᵀ := by simp only [Matrix.mul_assoc]
      _ = U * diagonal x * Uᵀ := by rw [hUXU]
  have hY_eq : Y = V * diagonal y * Vᵀ := by
    calc Y = (V * Vᵀ) * Y * (V * Vᵀ) := by rw [hVVt, Matrix.one_mul, Matrix.mul_one]
      _ = V * (Vᵀ * Y * V) * Vᵀ := by simp only [Matrix.mul_assoc]
      _ = V * diagonal y * Vᵀ := by rw [hVYV]
  have hX2 : X ^ 2 = U * diagonal (fun i ↦ x i ^ 2) * Uᵀ := by
    rw [sq, hX_eq]
    calc U * diagonal x * Uᵀ * (U * diagonal x * Uᵀ)
        = U * diagonal x * (Uᵀ * U) * diagonal x * Uᵀ := by simp only [Matrix.mul_assoc]
      _ = U * (diagonal x * diagonal x) * Uᵀ := by
          rw [hUU, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = U * diagonal (fun i ↦ x i ^ 2) * Uᵀ := by
          rw [diagonal_mul_diagonal]; simp [sq]
  have hY2 : Y ^ 2 = V * diagonal (fun j ↦ y j ^ 2) * Vᵀ := by
    rw [sq, hY_eq]
    calc V * diagonal y * Vᵀ * (V * diagonal y * Vᵀ)
        = V * diagonal y * (Vᵀ * V) * diagonal y * Vᵀ := by simp only [Matrix.mul_assoc]
      _ = V * (diagonal y * diagonal y) * Vᵀ := by
          rw [hVV, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = V * diagonal (fun j ↦ y j ^ 2) * Vᵀ := by
          rw [diagonal_mul_diagonal]; simp [sq]
  have hY3 : Y ^ 3 = V * diagonal (fun j ↦ y j ^ 3) * Vᵀ := by
    rw [pow_succ, hY2, hY_eq]
    calc V * diagonal (fun j ↦ y j ^ 2) * Vᵀ * (V * diagonal y * Vᵀ)
        = V * diagonal (fun j ↦ y j ^ 2) * (Vᵀ * V) * diagonal y * Vᵀ := by
          simp only [Matrix.mul_assoc]
      _ = V * (diagonal (fun j ↦ y j ^ 2) * diagonal y) * Vᵀ := by
          rw [hVV, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = V * diagonal (fun j ↦ y j ^ 3) * Vᵀ := by
          rw [diagonal_mul_diagonal]; simp [pow_succ]
  set Z : Matrix ι ι ℝ := Vᵀ * S₁ * U
  have hZt : Zᵀ = Uᵀ * S₁ᵀ * V := by
    simp only [Z, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
  have hquad : ∀ (a b : ι → ℝ),
      (diagonal a * Zᵀ * diagonal b * Z).trace =
        ∑ i, ∑ j, a i * b j * (Z j i) ^ 2 := by
    intro a b
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.diagonal_apply,
      ite_mul, zero_mul, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte, Matrix.transpose_apply, sq]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  have ht1 : (X ^ 2 * S₁ᵀ * Y * S₁).trace =
      (diagonal (fun i ↦ x i ^ 2) * Zᵀ * diagonal y * Z).trace := by
    rw [hX2, hY_eq]
    simp only [Matrix.mul_assoc]
    rw [trace_mul_cyclic₂ U]
    congr 1
    rw [hZt]
    simp only [Z, Matrix.mul_assoc]
  have ht2 : (X * S₁ᵀ * Y ^ 2 * S₁).trace =
      (diagonal x * Zᵀ * diagonal (fun j ↦ y j ^ 2) * Z).trace := by
    rw [hX_eq, hY2]
    simp only [Matrix.mul_assoc]
    rw [trace_mul_cyclic₂ U]
    congr 1
    rw [hZt]
    simp only [Z, Matrix.mul_assoc]
  have ht3 : (S₁ᵀ * Y ^ 3 * S₁).trace =
      (diagonal (fun _ ↦ (1 : ℝ)) * Zᵀ * diagonal (fun j ↦ y j ^ 3) * Z).trace := by
    have h1 : (S₁ᵀ * Y ^ 3 * S₁).trace =
        (U * (Uᵀ * S₁ᵀ * Y ^ 3 * S₁)).trace := by
      rw [← Matrix.mul_assoc U, ← Matrix.mul_assoc U, ← Matrix.mul_assoc U, hUUt, Matrix.one_mul]
    rw [h1, hY3, trace_mul_cyclic₂ U]
    congr 1
    rw [hZt, diagonal_one, Matrix.one_mul]
    simp only [Z, Matrix.mul_assoc]
  rw [Matrix.trace_add, Matrix.trace_add, ht1, ht2, ht3,
    hquad (fun i ↦ x i ^ 2) y, hquad x (fun j ↦ y j ^ 2),
    hquad (fun _ ↦ (1 : ℝ)) (fun j ↦ y j ^ 3)]
  have hsum : (∑ i, ∑ j, x i ^ 2 * y j * (Z j i) ^ 2) +
      (∑ i, ∑ j, x i * y j ^ 2 * (Z j i) ^ 2) +
      (∑ i, ∑ j, 1 * y j ^ 3 * (Z j i) ^ 2) =
      ∑ i, ∑ j, (x i ^ 2 + x i * y j + y j ^ 2) * y j * (Z j i) ^ 2 := by
    simp only [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  rw [hsum]
  refine Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ ?_
  have hq : 0 ≤ x i ^ 2 + x i * y j + y j ^ 2 := by
    nlinarith [sq_nonneg (x i + y j / 2), sq_nonneg (y j)]
  exact mul_nonneg (mul_nonneg hq (hy_nonneg j)) (sq_nonneg (Z j i))

/-- Nonnegativity of `splitCovFourthF₂` (`eq:dif4_F2+F3`). -/
theorem splitCovFourthF₂_nonneg
    {P₁d P₁i P₂d P₂i : Matrix ι ι ℝ} {w : ℝ}
    (hw : w ∈ Set.Ioo (0 : ℝ) 1)
    (h₁d : P₁d.PosSemidef) (h₁i : P₁i.PosSemidef)
    (h₂d : P₂d.PosSemidef) (h₂i : P₂i.PosSemidef)
    (h₁ : (splitCovPrimary P₁d P₁i w).PosDef)
    (h₂ : (splitCovSecondary P₂d P₂i w).PosDef) :
    0 ≤ splitCovFourthF₂ P₁d P₁i P₂d P₂i w := by
  obtain ⟨hc1, hc2, hc3, hc4⟩ := trace_cross_F₂_terms h₁d h₁i hw.1 h₁ h₂
  simp only [Matrix.mul_assoc] at hc3
  have ha1 := trace_R₁_D₁_pow_mul_one_sub_pow h₁d h₁i hw.1 h₁ h₂ 2 1
  have ha2 := trace_R₁_D₁_pow_mul_one_sub_pow h₁d h₁i hw.1 h₁ h₂ 1 2
  have ha3 := trace_R₁_D₁_pow_mul_one_sub_pow h₁d h₁i hw.1 h₁ h₂ 0 3
  simp only [zero_add, pow_zero, Matrix.one_mul, pow_one] at ha1 ha2 ha3
  set w₁ := -w
  set w₂ := 1 - w
  set G₁ := splitCovG₁ P₁d P₁i P₂d P₂i w
  set G₂ := splitCovG₂ P₁d P₁i P₂d P₂i w
  set S₁ := splitCovS₁ P₁d P₁i P₂d P₂i w
  set E₁ := splitCovE₁ P₁d P₁i w
  set X := w⁻¹ • G₁ - w₂⁻¹ • G₂
  set Y := w⁻¹ • E₁
  have hF₂ : splitCovFourthF₂ P₁d P₁i P₂d P₂i w =
      w⁻¹ * (X ^ 2 * S₁ᵀ * Y * S₁ + X * S₁ᵀ * Y ^ 2 * S₁ + S₁ᵀ * Y ^ 3 * S₁).trace := by
    have hc3' : ((splitCovSum P₁d P₁i P₂d P₂i w)⁻¹ * splitCovD₂ P₂d w *
        (splitCovSum P₁d P₁i P₂d P₂i w)⁻¹ * splitCovD₁ P₁d w *
        (splitCovR₁ P₁d P₁i P₂d P₂i w * splitCovD₁ P₁d w) *
        (1 - splitCovQ₁ P₁d P₁i w * splitCovD₁ P₁d w)).trace =
        (G₂ * G₁ * S₁ᵀ * E₁ * S₁).trace := by
      simpa only [Matrix.mul_assoc] using hc3
    rw [splitCovFourthF₂_def]
    simp only [Matrix.trace_add]
    rw [ha1, ha2, ha3, hc1, hc2, hc3', hc4]
    have hexp : X ^ 2 * S₁ᵀ * Y * S₁ + X * S₁ᵀ * Y ^ 2 * S₁ + S₁ᵀ * Y ^ 3 * S₁ =
        (w⁻¹ ^ 3) • (G₁ ^ 2 * S₁ᵀ * E₁ * S₁) +
        (w⁻¹ ^ 3) • (G₁ * S₁ᵀ * E₁ ^ 2 * S₁) +
        (w⁻¹ ^ 3) • (S₁ᵀ * E₁ ^ 3 * S₁) -
        (w⁻¹ ^ 2 * w₂⁻¹) • (G₂ * S₁ᵀ * E₁ ^ 2 * S₁) -
        (w⁻¹ ^ 2 * w₂⁻¹) • (G₁ * G₂ * S₁ᵀ * E₁ * S₁) -
        (w⁻¹ ^ 2 * w₂⁻¹) • (G₂ * G₁ * S₁ᵀ * E₁ * S₁) +
        (w⁻¹ * w₂⁻¹ ^ 2) • (G₂ ^ 2 * S₁ᵀ * E₁ * S₁) := by
      simp only [X, Y, sq, pow_three, Matrix.add_mul, Matrix.mul_add, smul_mul_assoc,
        mul_smul_comm, smul_smul, sub_eq_add_neg, neg_mul, mul_neg]
      module
    conv_rhs => rw [← Matrix.trace_add, ← Matrix.trace_add, hexp]
    have h4 : (-w) ^ 4 = w ^ 4 := by ring
    have h3 : (-w) ^ 3 = -w ^ 3 := by ring
    have h2 : (-w) ^ 2 = w ^ 2 := by ring
    simp only [sub_eq_add_neg, Matrix.trace_add, Matrix.trace_neg, Matrix.trace_smul,
      smul_eq_mul, h4, h3, h2, inv_pow]
    dsimp only [w₂]
    have h1w : 1 + -w = 1 - w := by ring
    rw [h1w]
    field_simp [hw.1.ne', (sub_pos.mpr hw.2).ne']
    ring
  rw [hF₂]
  have hXsym : X.IsSymm :=
    ((isSymm_splitCovG₁ h₁d.isHermitian.isSymm h₁i.isHermitian.isSymm).smul _).sub
      ((isSymm_splitCovG₂ h₂d.isHermitian.isSymm h₂i.isHermitian.isSymm).smul _)
  have hYpsd : Y.PosSemidef :=
    (posSemidef_splitCovE₁ h₁d h₁i hw.1 h₁).smul (inv_nonneg.mpr hw.1.le)
  exact mul_nonneg (inv_nonneg.mpr hw.1.le) (trace_spectral_cubic_nonneg hXsym hYpsd)

/-- Nonnegativity of `splitCovFourthF₃` (`eq:dif4_F2+F3`) by `1 - w` reflection symmetry. -/
theorem splitCovFourthF₃_nonneg
    {P₁d P₁i P₂d P₂i : Matrix ι ι ℝ} {w : ℝ}
    (hw : w ∈ Set.Ioo (0 : ℝ) 1)
    (h₁d : P₁d.PosSemidef) (h₁i : P₁i.PosSemidef)
    (h₂d : P₂d.PosSemidef) (h₂i : P₂i.PosSemidef)
    (h₁ : (splitCovPrimary P₁d P₁i w).PosDef)
    (h₂ : (splitCovSecondary P₂d P₂i w).PosDef) :
    0 ≤ splitCovFourthF₃ P₁d P₁i P₂d P₂i w := by
  rw [splitCovFourthF₃_eq_F₂_one_sub]
  refine splitCovFourthF₂_nonneg ⟨sub_pos.mpr hw.2, sub_lt_self 1 hw.1⟩ h₂d h₂i h₁d h₁i ?_ ?_
  · rwa [splitCovPrimary_one_sub]
  · rwa [splitCovSecondary_one_sub]

end AppendixA2F2F3Nonneg

/-! ### Appendix A.3 & A.4: Positive Semidefiniteness of `F₄₁`, `F₄₂`, and `F₄₃` -/

section AppendixA3A4F4Nonneg

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma trace_R₁_D₁_one_sub_eq_S₁_E₁_S₁ {P₁d P₁i P₂d P₂i : Matrix ι ι ℝ} {w : ℝ}
    (h₁d : P₁d.PosSemidef) (h₁i : P₁i.PosSemidef) (hw : 0 < w)
    (h₁ : (splitCovPrimary P₁d P₁i w).PosDef)
    (h₂ : (splitCovSecondary P₂d P₂i w).PosDef) :
    (splitCovR₁ P₁d P₁i P₂d P₂i w * splitCovD₁ P₁d w *
      (1 - splitCovQ₁ P₁d P₁i w * splitCovD₁ P₁d w)).trace =
      ((splitCovS₁ P₁d P₁i P₂d P₂i w)ᵀ *
        splitCovE₁ P₁d P₁i w *
        splitCovS₁ P₁d P₁i P₂d P₂i w).trace := by
  have h := trace_R₁_D₁_pow_mul_one_sub_pow h₁d h₁i hw h₁ h₂ 0 1
  simpa only [zero_add, pow_zero, Matrix.one_mul, pow_one] using h

/-- Nonnegativity of `splitCovFourthF₄₁` (`eq:dif4_F41+F42`). -/
theorem splitCovFourthF₄₁_nonneg
    {P₁d P₁i P₂d P₂i : Matrix ι ι ℝ} {w : ℝ}
    (hw : w ∈ Set.Ioo (0 : ℝ) 1)
    (h₁d : P₁d.PosSemidef) (h₁i : P₁i.PosSemidef)
    (h₁ : (splitCovPrimary P₁d P₁i w).PosDef)
    (h₂ : (splitCovSecondary P₂d P₂i w).PosDef) :
    0 ≤ splitCovFourthF₄₁ P₁d P₁i P₂d P₂i w := by
  have hD₁_psd : (splitCovD₁ P₁d w).PosSemidef := posSemidef_splitCovD₁ h₁d hw.1
  have hR_sq : CFC.sqrt (splitCovD₁ P₁d w) * CFC.sqrt (splitCovD₁ P₁d w) = splitCovD₁ P₁d w :=
    CFC.sqrt_mul_sqrt_self _ hD₁_psd.nonneg
  have hR₁_eq := splitCovR₁_eq_Q₁_sqrt_mul h₁ h₂
  have hE1 : CFC.sqrt (splitCovD₁ P₁d w) * (1 - splitCovQ₁ P₁d P₁i w * splitCovD₁ P₁d w) =
      splitCovE₁ P₁d P₁i w * CFC.sqrt (splitCovD₁ P₁d w) := by
    simpa only [pow_one] using cfc_sqrt_mul_one_sub_Q₁_D₁_pow hD₁_psd 1
  have hS₁t := splitCovS₁_transpose (P₂d := P₂d) (P₂i := P₂i) (w := w) h₁d h₁i
  set S := CFC.sqrt (splitCovQ₃ P₁d P₁i P₂d P₂i w)⁻¹
  set R := CFC.sqrt (splitCovD₁ P₁d w)
  set Q₁ := splitCovQ₁ P₁d P₁i w
  set D₁ := splitCovD₁ P₁d w
  set R₁ := splitCovR₁ P₁d P₁i P₂d P₂i w
  set S₁ := splitCovS₁ P₁d P₁i P₂d P₂i w
  set E₁ := splitCovE₁ P₁d P₁i w
  have hsplit : (R₁ * D₁ * (1 - Q₁ * D₁)) ^ 2 =
      (Q₁ * S) *
        (S * Q₁ * R * (R * (1 - Q₁ * D₁)) * Q₁ * S * S * Q₁ * R * (R * (1 - Q₁ * D₁))) := by
    rw [sq]
    conv_lhs =>
      lhs; lhs; rw [hR₁_eq, ← hR_sq]
    conv_lhs =>
      rhs; lhs; rw [hR₁_eq, ← hR_sq]
    simp only [Matrix.mul_assoc]
  have hstep : S * Q₁ * R * (R * (1 - Q₁ * D₁)) * Q₁ * S * S * Q₁ * R * (R * (1 - Q₁ * D₁)) *
      (Q₁ * S) = (S₁ᵀ * E₁ * S₁) ^ 2 := by
    calc S * Q₁ * R * (R * (1 - Q₁ * D₁)) * Q₁ * S * S * Q₁ * R * (R * (1 - Q₁ * D₁)) * (Q₁ * S)
        = (S * Q₁ * R) * (R * (1 - Q₁ * D₁)) * Q₁ * S *
            ((S * Q₁ * R) * (R * (1 - Q₁ * D₁)) * Q₁ * S) := by
          simp only [Matrix.mul_assoc]
      _ = S₁ᵀ * E₁ * (R * Q₁ * S) * (S₁ᵀ * E₁ * (R * Q₁ * S)) := by
          rw [hS₁t, hE1]; simp only [Matrix.mul_assoc]
      _ = (S₁ᵀ * E₁ * S₁) ^ 2 := by
          change S₁ᵀ * E₁ * S₁ * (S₁ᵀ * E₁ * S₁) = (S₁ᵀ * E₁ * S₁) ^ 2
          rw [← sq]
  rw [splitCovFourthF₄₁_def]
  change ((-w) ^ 4)⁻¹ * ((R₁ * D₁ * (1 - Q₁ * D₁)) ^ 2).trace ≥ 0
  rw [hsplit, trace_mul_cyclic₂, hstep]
  have hsym : (S₁ᵀ * E₁ * S₁).IsSymm := by
    have hE1t : E₁ᵀ = E₁ :=
      (isSymm_splitCovE₁ (w := w) h₁d.isHermitian.isSymm h₁i.isHermitian.isSymm).eq
    have ht : (S₁ᵀ * E₁ * S₁)ᵀ = S₁ᵀ * E₁ * S₁ := by
      simp only [Matrix.transpose_mul, Matrix.transpose_transpose, hE1t, Matrix.mul_assoc]
    ext i j
    exact congrFun (congrFun ht i) j
  exact mul_nonneg (inv_nonneg.mpr (by positivity)) (posSemidef_pow_two_of_isSymm hsym).trace_nonneg

/-- Nonnegativity of `splitCovFourthF₄₂` (`eq:dif4_F41+F42`) by `1 - w` reflection symmetry. -/
theorem splitCovFourthF₄₂_nonneg
    {P₁d P₁i P₂d P₂i : Matrix ι ι ℝ} {w : ℝ}
    (hw : w ∈ Set.Ioo (0 : ℝ) 1)
    (h₂d : P₂d.PosSemidef) (h₂i : P₂i.PosSemidef)
    (h₁ : (splitCovPrimary P₁d P₁i w).PosDef)
    (h₂ : (splitCovSecondary P₂d P₂i w).PosDef) :
    0 ≤ splitCovFourthF₄₂ P₁d P₁i P₂d P₂i w := by
  rw [splitCovFourthF₄₂_eq_F₄₁_one_sub]
  refine splitCovFourthF₄₁_nonneg ⟨sub_pos.mpr hw.2, sub_lt_self 1 hw.1⟩ h₂d h₂i ?_ ?_
  · rwa [splitCovPrimary_one_sub]
  · rwa [splitCovSecondary_one_sub]

/-- Nonnegativity of `splitCovFourthF₄₃` (`eq:dif4_F43`), proved via the Frobenius inner product
`tr((S₁ᵀ E₁ S₁) (S₂ᵀ E₂ S₂)) ≥ 0` of two positive semidefinite matrices (`eq:vars_E1_pos`,
`eq:vars_E2_pos`). -/
theorem splitCovFourthF₄₃_nonneg
    {P₁d P₁i P₂d P₂i : Matrix ι ι ℝ} {w : ℝ}
    (hw : w ∈ Set.Ioo (0 : ℝ) 1)
    (h₁d : P₁d.PosSemidef) (h₁i : P₁i.PosSemidef)
    (h₂d : P₂d.PosSemidef) (h₂i : P₂i.PosSemidef)
    (h₁ : (splitCovPrimary P₁d P₁i w).PosDef)
    (h₂ : (splitCovSecondary P₂d P₂i w).PosDef) :
    0 ≤ splitCovFourthF₄₃ P₁d P₁i P₂d P₂i w := by
  have hD₁_psd : (splitCovD₁ P₁d w).PosSemidef := posSemidef_splitCovD₁ h₁d hw.1
  have hD₂_psd : (splitCovD₂ P₂d w).PosSemidef := posSemidef_splitCovD₂ h₂d hw.2
  have hR₁_sq : CFC.sqrt (splitCovD₁ P₁d w) * CFC.sqrt (splitCovD₁ P₁d w) = splitCovD₁ P₁d w :=
    CFC.sqrt_mul_sqrt_self _ hD₁_psd.nonneg
  have hR₂_sq : CFC.sqrt (splitCovD₂ P₂d w) * CFC.sqrt (splitCovD₂ P₂d w) = splitCovD₂ P₂d w :=
    CFC.sqrt_mul_sqrt_self _ hD₂_psd.nonneg
  have hP₃_21 := inv_splitCovSum_eq_Q₂_sqrt_mul_Q₁ h₁ h₂
  have hP₃_12 := inv_splitCovSum_eq_Q₁_sqrt_mul_Q₂ h₁ h₂
  have hE1 : CFC.sqrt (splitCovD₁ P₁d w) * (1 - splitCovQ₁ P₁d P₁i w * splitCovD₁ P₁d w) =
      splitCovE₁ P₁d P₁i w * CFC.sqrt (splitCovD₁ P₁d w) := by
    simpa only [pow_one] using cfc_sqrt_mul_one_sub_Q₁_D₁_pow hD₁_psd 1
  have hE2 : CFC.sqrt (splitCovD₂ P₂d w) * (1 - splitCovQ₂ P₂d P₂i w * splitCovD₂ P₂d w) =
      splitCovE₂ P₂d P₂i w * CFC.sqrt (splitCovD₂ P₂d w) := by
    have h := cfc_sqrt_mul_one_sub_Q₁_D₁_pow (P₁i := P₂i) hD₂_psd 1
    simpa only [pow_one, splitCovD₁_one_sub, splitCovQ₁_one_sub, splitCovE₁_one_sub] using h
  have hS₁t := splitCovS₁_transpose (P₂d := P₂d) (P₂i := P₂i) (w := w) h₁d h₁i
  have hS₂t := splitCovS₂_transpose (P₁d := P₁d) (P₁i := P₁i) (w := w) h₂d h₂i
  set S := CFC.sqrt (splitCovQ₃ P₁d P₁i P₂d P₂i w)⁻¹
  set R₁ := CFC.sqrt (splitCovD₁ P₁d w); set R₂ := CFC.sqrt (splitCovD₂ P₂d w)
  set Q₁ := splitCovQ₁ P₁d P₁i w; set Q₂ := splitCovQ₂ P₂d P₂i w
  set D₁ := splitCovD₁ P₁d w; set D₂ := splitCovD₂ P₂d w
  set P₃inv := (splitCovSum P₁d P₁i P₂d P₂i w)⁻¹
  set S₁ := splitCovS₁ P₁d P₁i P₂d P₂i w; set S₂ := splitCovS₂ P₁d P₁i P₂d P₂i w
  set E₁ := splitCovE₁ P₁d P₁i w; set E₂ := splitCovE₂ P₂d P₂i w
  have hsplit : P₃inv * D₁ * (1 - Q₁ * D₁) * P₃inv * D₂ * (1 - Q₂ * D₂) =
      (Q₂ * S) *
        (S * Q₁ * R₁ * (R₁ * (1 - Q₁ * D₁)) * Q₁ * S * S * Q₂ * R₂ * (R₂ * (1 - Q₂ * D₂))) := by
    conv_lhs =>
      lhs; lhs; lhs; lhs; lhs; rw [hP₃_21]
    rw [hP₃_12, ← hR₁_sq, ← hR₂_sq]
    simp only [Matrix.mul_assoc]
  have hstep : S * Q₁ * R₁ * (R₁ * (1 - Q₁ * D₁)) * Q₁ * S * S * Q₂ * R₂ * (R₂ * (1 - Q₂ * D₂)) *
      (Q₂ * S) = (S₁ᵀ * E₁ * S₁) * (S₂ᵀ * E₂ * S₂) := by
    calc S * Q₁ * R₁ * (R₁ * (1 - Q₁ * D₁)) * Q₁ * S * S * Q₂ * R₂ * (R₂ * (1 - Q₂ * D₂)) * (Q₂ * S)
        = (S * Q₁ * R₁) * (R₁ * (1 - Q₁ * D₁)) * Q₁ * S *
            ((S * Q₂ * R₂) * (R₂ * (1 - Q₂ * D₂)) * Q₂ * S) := by
          simp only [Matrix.mul_assoc]
      _ = S₁ᵀ * E₁ * (R₁ * Q₁ * S) * (S₂ᵀ * E₂ * (R₂ * Q₂ * S)) := by
          rw [hS₁t, hS₂t, hE1, hE2]; simp only [Matrix.mul_assoc]
      _ = (S₁ᵀ * E₁ * S₁) * (S₂ᵀ * E₂ * S₂) := rfl
  rw [splitCovFourthF₄₃_def]
  change ((-w) ^ 2 * (1 - w) ^ 2)⁻¹ *
    (P₃inv * D₁ * (1 - Q₁ * D₁) * P₃inv * D₂ * (1 - Q₂ * D₂)).trace ≥ 0
  rw [hsplit, trace_mul_cyclic₂, hstep]
  have hpsd1 : (S₁ᵀ * E₁ * S₁).PosSemidef := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      (posSemidef_splitCovE₁ h₁d h₁i hw.1 h₁).conjTranspose_mul_mul_same S₁
  have hpsd2 : (S₂ᵀ * E₂ * S₂).PosSemidef := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      (posSemidef_splitCovE₂ h₂d h₂i hw.2 h₂).conjTranspose_mul_mul_same S₂
  exact mul_nonneg (inv_nonneg.mpr (by positivity)) (hpsd1.trace_mul_nonneg hpsd2)

end AppendixA3A4F4Nonneg

/-! ### Main Second-Order and Fourth-Order Convexity Theorems -/

section MainConvexityTheorems

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma trace_second_order_G_terms {P₁d P₁i P₂d P₂i : Matrix ι ι ℝ} {w : ℝ}
    (h₁ : (splitCovPrimary P₁d P₁i w).PosDef)
    (h₂ : (splitCovSecondary P₂d P₂i w).PosDef) :
    ((splitCovR₁ P₁d P₁i P₂d P₂i w * splitCovD₁ P₁d w) ^ 2).trace =
      ((splitCovG₁ P₁d P₁i P₂d P₂i w) ^ 2).trace ∧
    ((splitCovR₂ P₁d P₁i P₂d P₂i w * splitCovD₂ P₂d w) ^ 2).trace =
      ((splitCovG₂ P₁d P₁i P₂d P₂i w) ^ 2).trace ∧
    ((splitCovSum P₁d P₁i P₂d P₂i w)⁻¹ * splitCovD₁ P₁d w *
        (splitCovSum P₁d P₁i P₂d P₂i w)⁻¹ * splitCovD₂ P₂d w).trace =
      (splitCovG₁ P₁d P₁i P₂d P₂i w * splitCovG₂ P₁d P₁i P₂d P₂i w).trace := by
  have hR₁_eq := splitCovR₁_eq_Q₁_sqrt_mul h₁ h₂
  have hR₂_eq := splitCovR₂_eq_Q₂_sqrt_mul h₁ h₂
  have hP₃_21 := inv_splitCovSum_eq_Q₂_sqrt_mul_Q₁ h₁ h₂
  have hR₁D₁ := R₁_D₁_mul_Q₁_sqrt h₁ h₂
  have hR₂D₂ := R₂_D₂_mul_Q₂_sqrt h₁ h₂
  have hP₃D₂ := P₃inv_D₂_mul_Q₂_sqrt h₁ h₂
  let S := CFC.sqrt (splitCovQ₃ P₁d P₁i P₂d P₂i w)⁻¹
  let Q₁ := splitCovQ₁ P₁d P₁i w
  let Q₂ := splitCovQ₂ P₂d P₂i w
  let D₁ := splitCovD₁ P₁d w
  let D₂ := splitCovD₂ P₂d w
  let R₁ := splitCovR₁ P₁d P₁i P₂d P₂i w
  let R₂ := splitCovR₂ P₁d P₁i P₂d P₂i w
  let P₃inv := (splitCovSum P₁d P₁i P₂d P₂i w)⁻¹
  let G₁ := splitCovG₁ P₁d P₁i P₂d P₂i w
  let G₂ := splitCovG₂ P₁d P₁i P₂d P₂i w
  refine ⟨?_, ?_, ?_⟩
  · have hsplit : (R₁ * D₁) ^ 2 = (Q₁ * S) * ((S * Q₁ * D₁) * (R₁ * D₁)) := by
      rw [sq]
      conv_lhs => lhs; dsimp only [R₁]; rw [hR₁_eq]
      simp only [Matrix.mul_assoc]; rfl
    rw [hsplit, trace_mul_cyclic₂, Matrix.mul_assoc (S * Q₁ * D₁), hR₁D₁]
    simp only [← Matrix.mul_assoc]
    change (G₁ * G₁).trace = (G₁ ^ 2).trace
    rw [← sq]
  · have hsplit : (R₂ * D₂) ^ 2 = (Q₂ * S) * ((S * Q₂ * D₂) * (R₂ * D₂)) := by
      rw [sq]
      conv_lhs => lhs; dsimp only [R₂]; rw [hR₂_eq]
      simp only [Matrix.mul_assoc]; rfl
    rw [hsplit, trace_mul_cyclic₂, Matrix.mul_assoc (S * Q₂ * D₂), hR₂D₂]
    simp only [← Matrix.mul_assoc]
    change (G₂ * G₂).trace = (G₂ ^ 2).trace
    rw [← sq]
  · have hsplit : P₃inv * D₁ * P₃inv * D₂ = (Q₂ * S) * ((S * Q₁ * D₁) * (P₃inv * D₂)) := by
      conv_lhs => lhs; lhs; dsimp only [P₃inv]; rw [hP₃_21]
      simp only [Matrix.mul_assoc]; rfl
    rw [hsplit, trace_mul_cyclic₂, Matrix.mul_assoc (S * Q₁ * D₁), hP₃D₂]
    simp only [← Matrix.mul_assoc]
    rfl

/-- Pointwise nonnegativity of the second-order derivative `d²/dw² ln det P(w) ≥ 0` on `(0, 1)`
(`eq:convexC2`). -/
theorem iteratedDeriv_two_splitCovLogDet_nonneg
    {P₁d P₁i P₂d P₂i : Matrix ι ι ℝ} {w : ℝ}
    (hw : w ∈ Set.Ioo (0 : ℝ) 1)
    (h₁d : P₁d.PosSemidef) (h₁i : P₁i.PosSemidef)
    (h₂d : P₂d.PosSemidef) (h₂i : P₂i.PosSemidef)
    (h₁ : ∀ t ∈ Set.Ioo (0 : ℝ) 1, (splitCovPrimary P₁d P₁i t).PosDef)
    (h₂ : ∀ t ∈ Set.Ioo (0 : ℝ) 1, (splitCovSecondary P₂d P₂i t).PosDef) :
    0 ≤ iteratedDeriv 2 (splitCovLogDet P₁d P₁i P₂d P₂i) w := by
  obtain ⟨hG₁sq, hG₂sq, hG₁G₂⟩ := trace_second_order_G_terms (h₁ w hw) (h₂ w hw)
  have hSES₁ := trace_R₁_D₁_one_sub_eq_S₁_E₁_S₁ h₁d h₁i hw.1 (h₁ w hw) (h₂ w hw)
  have hSES₂ : (splitCovR₂ P₁d P₁i P₂d P₂i w * splitCovD₂ P₂d w *
      (1 - splitCovQ₂ P₂d P₂i w * splitCovD₂ P₂d w)).trace =
      ((splitCovS₂ P₁d P₁i P₂d P₂i w)ᵀ * splitCovE₂ P₂d P₂i w *
        splitCovS₂ P₁d P₁i P₂d P₂i w).trace := by
    have h := trace_R₁_D₁_one_sub_eq_S₁_E₁_S₁ (P₁d := P₂d) (P₁i := P₂i) (P₂d := P₁d) (P₂i := P₁i)
      h₂d h₂i (sub_pos.mpr hw.2)
      (by rw [splitCovPrimary_one_sub]; exact h₂ w hw)
      (by rw [splitCovSecondary_one_sub]; exact h₁ w hw)
    simpa only [splitCovR₁_one_sub, splitCovD₁_one_sub, splitCovQ₁_one_sub,
      splitCovS₁_one_sub, splitCovE₁_one_sub] using h
  rw [iteratedDeriv_two_splitCovLogDet_decompose hw h₁ h₂, hG₁sq, hG₂sq, hG₁G₂, hSES₁, hSES₂]
  set w₁ := -w; set w₂ := 1 - w
  set G₁ := splitCovG₁ P₁d P₁i P₂d P₂i w; set G₂ := splitCovG₂ P₁d P₁i P₂d P₂i w
  set S₁ := splitCovS₁ P₁d P₁i P₂d P₂i w; set S₂ := splitCovS₂ P₁d P₁i P₂d P₂i w
  set E₁ := splitCovE₁ P₁d P₁i w; set E₂ := splitCovE₂ P₂d P₂i w
  have hsqG : ((w₁⁻¹ • G₁ + w₂⁻¹ • G₂) ^ 2).trace =
      (w₁ ^ 2)⁻¹ * (G₁ ^ 2).trace + (w₂ ^ 2)⁻¹ * (G₂ ^ 2).trace +
        (2 / (w₁ * w₂)) * (G₁ * G₂).trace := by
    have hexp : (w₁⁻¹ • G₁ + w₂⁻¹ • G₂) ^ 2 =
        (w₁ ^ 2)⁻¹ • G₁ ^ 2 + (w₂ ^ 2)⁻¹ • G₂ ^ 2 +
          (w₁ * w₂)⁻¹ • (G₁ * G₂ + G₂ * G₁) := by
      have h11 : w₁⁻¹ * w₁⁻¹ = (w₁ ^ 2)⁻¹ := by rw [← sq, inv_pow]
      have h22 : w₂⁻¹ * w₂⁻¹ = (w₂ ^ 2)⁻¹ := by rw [← sq, inv_pow]
      have h12 : w₁⁻¹ * w₂⁻¹ = (w₁ * w₂)⁻¹ := by rw [mul_comm, ← _root_.mul_inv_rev]
      have h21 : w₂⁻¹ * w₁⁻¹ = (w₁ * w₂)⁻¹ := (_root_.mul_inv_rev w₁ w₂).symm
      rw [pow_two (w₁⁻¹ • G₁ + w₂⁻¹ • G₂), Matrix.add_mul, Matrix.mul_add, Matrix.mul_add,
        smul_mul_assoc, mul_smul_comm, smul_smul,
        smul_mul_assoc, mul_smul_comm, smul_smul,
        smul_mul_assoc, mul_smul_comm, smul_smul,
        smul_mul_assoc, mul_smul_comm, smul_smul,
        h11, h22, h12, h21, ← sq G₁, ← sq G₂, smul_add]
      abel
    rw [hexp, Matrix.trace_add, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul,
      Matrix.trace_smul, Matrix.trace_add, trace_mul_cyclic₂ G₂ G₁]
    simp only [smul_eq_mul]
    ring
  have hGsym : (w₁⁻¹ • G₁ + w₂⁻¹ • G₂).IsSymm :=
    ((isSymm_splitCovG₁ h₁d.isHermitian.isSymm h₁i.isHermitian.isSymm).smul _).add
      ((isSymm_splitCovG₂ h₂d.isHermitian.isSymm h₂i.isHermitian.isSymm).smul _)
  have hpsd1 : (S₁ᵀ * E₁ * S₁).PosSemidef := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      (posSemidef_splitCovE₁ h₁d h₁i hw.1 (h₁ w hw)).conjTranspose_mul_mul_same S₁
  have hpsd2 : (S₂ᵀ * E₂ * S₂).PosSemidef := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      (posSemidef_splitCovE₂ h₂d h₂i hw.2 (h₂ w hw)).conjTranspose_mul_mul_same S₂
  have ht1 : 0 ≤ ((w₁⁻¹ • G₁ + w₂⁻¹ • G₂) ^ 2).trace :=
    (posSemidef_pow_two_of_isSymm hGsym).trace_nonneg
  have ht2 : 0 ≤ (2 / w₁ ^ 2) * (S₁ᵀ * E₁ * S₁).trace :=
    mul_nonneg (by positivity) hpsd1.trace_nonneg
  have ht3 : 0 ≤ (2 / w₂ ^ 2) * (S₂ᵀ * E₂ * S₂).trace :=
    mul_nonneg (by positivity) hpsd2.trace_nonneg
  linarith

/-- Second-order convexity of `splitCovLogDet P₁d P₁i P₂d P₂i` on `(0, 1)` (`eq:convexC2`). -/
theorem isSecondOrderConvexOn_splitCovLogDet
    {P₁d P₁i P₂d P₂i : Matrix ι ι ℝ}
    (h₁d : P₁d.PosSemidef) (h₁i : P₁i.PosSemidef)
    (h₂d : P₂d.PosSemidef) (h₂i : P₂i.PosSemidef)
    (h₁ : ∀ t ∈ Set.Ioo (0 : ℝ) 1, (splitCovPrimary P₁d P₁i t).PosDef)
    (h₂ : ∀ t ∈ Set.Ioo (0 : ℝ) 1, (splitCovSecondary P₂d P₂i t).PosDef) :
    IsSecondOrderConvexOn (splitCovLogDet P₁d P₁i P₂d P₂i) (Set.Ioo (0 : ℝ) 1) :=
  fun _ hw ↦ iteratedDeriv_two_splitCovLogDet_nonneg hw h₁d h₁i h₂d h₂i h₁ h₂

/-- Pointwise nonnegativity of the fourth-order derivative `d⁴/dw⁴ ln det P(w) ≥ 0` on `(0, 1)`
(`eq:convexC4`). -/
theorem iteratedDeriv_four_splitCovLogDet_nonneg
    {P₁d P₁i P₂d P₂i : Matrix ι ι ℝ} {w : ℝ}
    (hw : w ∈ Set.Ioo (0 : ℝ) 1)
    (h₁d : P₁d.PosSemidef) (h₁i : P₁i.PosSemidef)
    (h₂d : P₂d.PosSemidef) (h₂i : P₂i.PosSemidef)
    (h₁ : ∀ t ∈ Set.Ioo (0 : ℝ) 1, (splitCovPrimary P₁d P₁i t).PosDef)
    (h₂ : ∀ t ∈ Set.Ioo (0 : ℝ) 1, (splitCovSecondary P₂d P₂i t).PosDef) :
    0 ≤ iteratedDeriv 4 (splitCovLogDet P₁d P₁i P₂d P₂i) w := by
  rw [iteratedDeriv_four_splitCovLogDet_decompose hw h₁ h₂]
  have hF₁ := splitCovFourthF₁_nonneg h₁d.isHermitian.isSymm h₁i.isHermitian.isSymm
    h₂d.isHermitian.isSymm h₂i.isHermitian.isSymm (h₁ w hw) (h₂ w hw)
  have hF₂ := splitCovFourthF₂_nonneg hw h₁d h₁i h₂d h₂i (h₁ w hw) (h₂ w hw)
  have hF₃ := splitCovFourthF₃_nonneg hw h₁d h₁i h₂d h₂i (h₁ w hw) (h₂ w hw)
  have hF₄₁ := splitCovFourthF₄₁_nonneg hw h₁d h₁i (h₁ w hw) (h₂ w hw)
  have hF₄₂ := splitCovFourthF₄₂_nonneg hw h₂d h₂i (h₁ w hw) (h₂ w hw)
  have hF₄₃ := splitCovFourthF₄₃_nonneg hw h₁d h₁i h₂d h₂i (h₁ w hw) (h₂ w hw)
  linarith

/-- Main theorem (`eq:convexC4`): unconditional fourth-order convexity of `splitCovLogDet` on
`(0, 1)` whenever `P₁(w) > 0` and `P₂(w) > 0` on `(0, 1)`. -/
theorem isFourthOrderConvexOn_splitCovLogDet
    {P₁d P₁i P₂d P₂i : Matrix ι ι ℝ}
    (h₁d : P₁d.PosSemidef) (h₁i : P₁i.PosSemidef)
    (h₂d : P₂d.PosSemidef) (h₂i : P₂i.PosSemidef)
    (h₁ : ∀ t ∈ Set.Ioo (0 : ℝ) 1, (splitCovPrimary P₁d P₁i t).PosDef)
    (h₂ : ∀ t ∈ Set.Ioo (0 : ℝ) 1, (splitCovSecondary P₂d P₂i t).PosDef) :
    IsFourthOrderConvexOn (splitCovLogDet P₁d P₁i P₂d P₂i) (Set.Ioo (0 : ℝ) 1) :=
  fun _ hw ↦ iteratedDeriv_four_splitCovLogDet_nonneg hw h₁d h₁i h₂d h₂i h₁ h₂

/-- Dot-notation second-order convexity corollary on `SplitCovariance`. -/
theorem SplitCovariance.isSecondOrderConvexOn_logDet (C : SplitCovariance ι)
    (h₁ : ∀ t ∈ Set.Ioo (0 : ℝ) 1, (C.primary t).PosDef)
    (h₂ : ∀ t ∈ Set.Ioo (0 : ℝ) 1, (C.secondary t).PosDef) :
    IsSecondOrderConvexOn C.logDet (Set.Ioo (0 : ℝ) 1) :=
  isSecondOrderConvexOn_splitCovLogDet C.posSemidef₁d C.posSemidef₁i C.posSemidef₂d C.posSemidef₂i
    h₁ h₂

/-- Dot-notation fourth-order convexity corollary on `SplitCovariance`. -/
theorem SplitCovariance.isFourthOrderConvexOn_logDet (C : SplitCovariance ι)
    (h₁ : ∀ t ∈ Set.Ioo (0 : ℝ) 1, (C.primary t).PosDef)
    (h₂ : ∀ t ∈ Set.Ioo (0 : ℝ) 1, (C.secondary t).PosDef) :
    IsFourthOrderConvexOn C.logDet (Set.Ioo (0 : ℝ) 1) :=
  isFourthOrderConvexOn_splitCovLogDet C.posSemidef₁d C.posSemidef₁i C.posSemidef₂d C.posSemidef₂i
    h₁ h₂

end MainConvexityTheorems
end Papers.arxiv_2606_09505
