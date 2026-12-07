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

public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Papers.arxiv_2606_09505.ProblemSetup
public import Papers.arxiv_2606_09505.VariableTransformations

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Matrix.Normed
import Mathlib.LinearAlgebra.Matrix.Trace
import Papers.arxiv_2606_09505.MatrixCalculus
import TauCeti.Analysis.Matrix.Normed

/-!
# Decomposition of Second- and Fourth-Order Objective Derivatives

Formalization of Subsection 3.3 (`Decomposition of the fourth-order derivative expression`) and the
reduced fourth-order identity (`eq:lndetP_4thDif_2`) of Hao Li, *"Guaranteed Fast Implementation of
the Split Covariance Intersection Filter: Nested Newton Method Thanks to the Fourth-Order Convexity
of $w$-Optimization"*, `arXiv:2606.09505v1`, together with the analogous decomposition of the
second-order derivative.

## Main declarations

* Trace-decomposition components (`eq:lndetP_4thDif_decompose`):
  `splitCovFourthF₁`, `splitCovFourthF₂`, `splitCovFourthF₃`, `splitCovFourthF₄₁`,
  `splitCovFourthF₄₂`, `splitCovFourthF₄₃`, with unfolding lemmas (`splitCovFourthF₄₁_def`,
  `splitCovFourthF₄₂_def`, etc.) and `1 - w` reflection lemmas.
* Second-order derivative decomposition (`eq:convexC2` expansion):
  `iteratedDeriv_two_splitCovLogDet_decompose`.
* Fourth-order derivative reduction (`eq:lndetP_4thDif_2`) and six-term decomposition
  (`eq:lndetP_4thDif_decompose`):
  `iteratedDeriv_four_splitCovLogDet_eq` and `iteratedDeriv_four_splitCovLogDet_decompose`.

## Source correspondence

* `LI_Hao_EFISCIF.tex` (Subsections 3.2 and 3.3):
  * `\label{eq:lndetP_4thDif_2}`: `iteratedDeriv_four_splitCovLogDet_eq`.
  * `\label{eq:lndetP_4thDif_decompose}`: `splitCovFourthF₁`, `splitCovFourthF₂`,
    `splitCovFourthF₃`, `splitCovFourthF₄₁`, `splitCovFourthF₄₂`, `splitCovFourthF₄₃`,
    `iteratedDeriv_four_splitCovLogDet_decompose`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open scoped ContDiff Matrix.Norms.Operator

namespace Papers.arxiv_2606_09505

open Matrix

section TraceDecomposition

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Term `F₁` in the fourth-order derivative decomposition (`eq:lndetP_4thDif_decompose`). -/
def splitCovFourthF₁ (P₁d P₁i P₂d P₂i : Matrix ι ι ℝ) (w : ℝ) : ℝ :=
  let w₁ := -w
  let w₂ := 1 - w
  let D₁ := splitCovD₁ P₁d w
  let D₂ := splitCovD₂ P₂d w
  let P₃inv := (splitCovSum P₁d P₁i P₂d P₂i w)⁻¹
  let R₁ := splitCovR₁ P₁d P₁i P₂d P₂i w
  let R₂ := splitCovR₂ P₁d P₁i P₂d P₂i w
  ((w₁ ^ 4)⁻¹ • (R₁ * D₁) ^ 4 + (w₂ ^ 4)⁻¹ • (R₂ * D₂) ^ 4 +
    (4 / (w₁ ^ 3 * w₂)) • (P₃inv * D₂ * P₃inv * D₁ * (R₁ * D₁) ^ 2) +
    (4 / (w₁ * w₂ ^ 3)) • (P₃inv * D₁ * P₃inv * D₂ * (R₂ * D₂) ^ 2) +
    (4 / (w₁ ^ 2 * w₂ ^ 2)) • (P₃inv * D₁ * R₁ * D₁ * P₃inv * D₂ * R₂ * D₂) +
    (2 / (w₁ ^ 2 * w₂ ^ 2)) • (P₃inv * D₁ * P₃inv * D₂) ^ 2).trace

/-- Term `F₂` in the fourth-order derivative decomposition (`eq:lndetP_4thDif_decompose`). -/
def splitCovFourthF₂ (P₁d P₁i P₂d P₂i : Matrix ι ι ℝ) (w : ℝ) : ℝ :=
  let w₁ := -w
  let w₂ := 1 - w
  let D₁ := splitCovD₁ P₁d w
  let D₂ := splitCovD₂ P₂d w
  let P₃inv := (splitCovSum P₁d P₁i P₂d P₂i w)⁻¹
  let Q₁ := splitCovQ₁ P₁d P₁i w
  let R₁ := splitCovR₁ P₁d P₁i P₂d P₂i w
  let R₂ := splitCovR₂ P₁d P₁i P₂d P₂i w
  let A₁ := 1 - Q₁ * D₁
  let B₁ := R₁ * D₁
  ((w₁ ^ 4)⁻¹ • (B₁ ^ 3 * A₁ + B₁ ^ 2 * A₁ ^ 2 + B₁ * A₁ ^ 3) +
    (w₁ ^ 3 * w₂)⁻¹ • (P₃inv * D₂ * P₃inv * D₁ * A₁ ^ 2 +
      B₁ * P₃inv * D₂ * P₃inv * D₁ * A₁ + P₃inv * D₂ * P₃inv * D₁ * B₁ * A₁) +
    (w₁ ^ 2 * w₂ ^ 2)⁻¹ • (P₃inv * D₂ * R₂ * D₂ * P₃inv * D₁ * A₁)).trace

/-- Term `F₃` in the fourth-order derivative decomposition (`eq:lndetP_4thDif_decompose`). -/
def splitCovFourthF₃ (P₁d P₁i P₂d P₂i : Matrix ι ι ℝ) (w : ℝ) : ℝ :=
  let w₁ := -w
  let w₂ := 1 - w
  let D₁ := splitCovD₁ P₁d w
  let D₂ := splitCovD₂ P₂d w
  let P₃inv := (splitCovSum P₁d P₁i P₂d P₂i w)⁻¹
  let Q₂ := splitCovQ₂ P₂d P₂i w
  let R₁ := splitCovR₁ P₁d P₁i P₂d P₂i w
  let R₂ := splitCovR₂ P₁d P₁i P₂d P₂i w
  let A₂ := 1 - Q₂ * D₂
  let B₂ := R₂ * D₂
  ((w₂ ^ 4)⁻¹ • (B₂ ^ 3 * A₂ + B₂ ^ 2 * A₂ ^ 2 + B₂ * A₂ ^ 3) +
    (w₁ * w₂ ^ 3)⁻¹ • (P₃inv * D₁ * P₃inv * D₂ * A₂ ^ 2 +
      B₂ * P₃inv * D₁ * P₃inv * D₂ * A₂ + P₃inv * D₁ * P₃inv * D₂ * B₂ * A₂) +
    (w₁ ^ 2 * w₂ ^ 2)⁻¹ • (P₃inv * D₁ * R₁ * D₁ * P₃inv * D₂ * A₂)).trace

/-- Term `F₄₁` in the fourth-order derivative decomposition (`eq:lndetP_4thDif_decompose`). -/
def splitCovFourthF₄₁ (P₁d P₁i P₂d P₂i : Matrix ι ι ℝ) (w : ℝ) : ℝ :=
  let w₁ := -w
  let D₁ := splitCovD₁ P₁d w
  let Q₁ := splitCovQ₁ P₁d P₁i w
  let R₁ := splitCovR₁ P₁d P₁i P₂d P₂i w
  ((w₁ ^ 4)⁻¹ • (R₁ * D₁ * (1 - Q₁ * D₁)) ^ 2).trace

/-- Term `F₄₂` in the fourth-order derivative decomposition (`eq:lndetP_4thDif_decompose`). -/
def splitCovFourthF₄₂ (P₁d P₁i P₂d P₂i : Matrix ι ι ℝ) (w : ℝ) : ℝ :=
  let w₂ := 1 - w
  let D₂ := splitCovD₂ P₂d w
  let Q₂ := splitCovQ₂ P₂d P₂i w
  let R₂ := splitCovR₂ P₁d P₁i P₂d P₂i w
  ((w₂ ^ 4)⁻¹ • (R₂ * D₂ * (1 - Q₂ * D₂)) ^ 2).trace

/-- Term `F₄₃` in the fourth-order derivative decomposition (`eq:lndetP_4thDif_decompose`). -/
def splitCovFourthF₄₃ (P₁d P₁i P₂d P₂i : Matrix ι ι ℝ) (w : ℝ) : ℝ :=
  let w₁ := -w
  let w₂ := 1 - w
  let D₁ := splitCovD₁ P₁d w
  let D₂ := splitCovD₂ P₂d w
  let P₃inv := (splitCovSum P₁d P₁i P₂d P₂i w)⁻¹
  let Q₁ := splitCovQ₁ P₁d P₁i w
  let Q₂ := splitCovQ₂ P₂d P₂i w
  ((w₁ ^ 2 * w₂ ^ 2)⁻¹ • (P₃inv * D₁ * (1 - Q₁ * D₁) * P₃inv * D₂ * (1 - Q₂ * D₂))).trace

/-- Unfolding lemma for `splitCovFourthF₁`. -/
theorem splitCovFourthF₁_def (P₁d P₁i P₂d P₂i : Matrix ι ι ℝ) (w : ℝ) :
    splitCovFourthF₁ P₁d P₁i P₂d P₂i w =
      ((-w) ^ 4)⁻¹ * ((splitCovR₁ P₁d P₁i P₂d P₂i w * splitCovD₁ P₁d w) ^ 4).trace +
        ((1 - w) ^ 4)⁻¹ * ((splitCovR₂ P₁d P₁i P₂d P₂i w * splitCovD₂ P₂d w) ^ 4).trace +
        (4 / ((-w) ^ 3 * (1 - w))) *
          ((splitCovSum P₁d P₁i P₂d P₂i w)⁻¹ * splitCovD₂ P₂d w *
            (splitCovSum P₁d P₁i P₂d P₂i w)⁻¹ * splitCovD₁ P₁d w *
            (splitCovR₁ P₁d P₁i P₂d P₂i w * splitCovD₁ P₁d w) ^ 2).trace +
        (4 / (-w * (1 - w) ^ 3)) *
          ((splitCovSum P₁d P₁i P₂d P₂i w)⁻¹ * splitCovD₁ P₁d w *
            (splitCovSum P₁d P₁i P₂d P₂i w)⁻¹ * splitCovD₂ P₂d w *
            (splitCovR₂ P₁d P₁i P₂d P₂i w * splitCovD₂ P₂d w) ^ 2).trace +
        (4 / ((-w) ^ 2 * (1 - w) ^ 2)) *
          ((splitCovSum P₁d P₁i P₂d P₂i w)⁻¹ * splitCovD₁ P₁d w *
            splitCovR₁ P₁d P₁i P₂d P₂i w * splitCovD₁ P₁d w *
            (splitCovSum P₁d P₁i P₂d P₂i w)⁻¹ * splitCovD₂ P₂d w *
            splitCovR₂ P₁d P₁i P₂d P₂i w * splitCovD₂ P₂d w).trace +
        (2 / ((-w) ^ 2 * (1 - w) ^ 2)) *
          (((splitCovSum P₁d P₁i P₂d P₂i w)⁻¹ * splitCovD₁ P₁d w *
            (splitCovSum P₁d P₁i P₂d P₂i w)⁻¹ * splitCovD₂ P₂d w) ^ 2).trace := by
  simp [splitCovFourthF₁, Matrix.trace_add, Matrix.trace_smul]

/-- Unfolding lemma for `splitCovFourthF₂`. -/
theorem splitCovFourthF₂_def (P₁d P₁i P₂d P₂i : Matrix ι ι ℝ) (w : ℝ) :
    splitCovFourthF₂ P₁d P₁i P₂d P₂i w =
      ((-w) ^ 4)⁻¹ *
          ((splitCovR₁ P₁d P₁i P₂d P₂i w * splitCovD₁ P₁d w) ^ 3 *
              (1 - splitCovQ₁ P₁d P₁i w * splitCovD₁ P₁d w) +
            (splitCovR₁ P₁d P₁i P₂d P₂i w * splitCovD₁ P₁d w) ^ 2 *
              (1 - splitCovQ₁ P₁d P₁i w * splitCovD₁ P₁d w) ^ 2 +
            (splitCovR₁ P₁d P₁i P₂d P₂i w * splitCovD₁ P₁d w) *
              (1 - splitCovQ₁ P₁d P₁i w * splitCovD₁ P₁d w) ^ 3).trace +
        ((-w) ^ 3 * (1 - w))⁻¹ *
          ((splitCovSum P₁d P₁i P₂d P₂i w)⁻¹ * splitCovD₂ P₂d w *
              (splitCovSum P₁d P₁i P₂d P₂i w)⁻¹ * splitCovD₁ P₁d w *
              (1 - splitCovQ₁ P₁d P₁i w * splitCovD₁ P₁d w) ^ 2 +
            (splitCovR₁ P₁d P₁i P₂d P₂i w * splitCovD₁ P₁d w) *
              (splitCovSum P₁d P₁i P₂d P₂i w)⁻¹ * splitCovD₂ P₂d w *
              (splitCovSum P₁d P₁i P₂d P₂i w)⁻¹ * splitCovD₁ P₁d w *
              (1 - splitCovQ₁ P₁d P₁i w * splitCovD₁ P₁d w) +
            (splitCovSum P₁d P₁i P₂d P₂i w)⁻¹ * splitCovD₂ P₂d w *
              (splitCovSum P₁d P₁i P₂d P₂i w)⁻¹ * splitCovD₁ P₁d w *
              (splitCovR₁ P₁d P₁i P₂d P₂i w * splitCovD₁ P₁d w) *
              (1 - splitCovQ₁ P₁d P₁i w * splitCovD₁ P₁d w)).trace +
        ((-w) ^ 2 * (1 - w) ^ 2)⁻¹ *
          ((splitCovSum P₁d P₁i P₂d P₂i w)⁻¹ * splitCovD₂ P₂d w *
            splitCovR₂ P₁d P₁i P₂d P₂i w * splitCovD₂ P₂d w *
            (splitCovSum P₁d P₁i P₂d P₂i w)⁻¹ * splitCovD₁ P₁d w *
            (1 - splitCovQ₁ P₁d P₁i w * splitCovD₁ P₁d w)).trace := by
  simp [splitCovFourthF₂, Matrix.trace_add, Matrix.trace_smul]
  ring

/-- Unfolding lemma for `splitCovFourthF₃`. -/
theorem splitCovFourthF₃_def (P₁d P₁i P₂d P₂i : Matrix ι ι ℝ) (w : ℝ) :
    splitCovFourthF₃ P₁d P₁i P₂d P₂i w =
      ((1 - w) ^ 4)⁻¹ *
          ((splitCovR₂ P₁d P₁i P₂d P₂i w * splitCovD₂ P₂d w) ^ 3 *
              (1 - splitCovQ₂ P₂d P₂i w * splitCovD₂ P₂d w) +
            (splitCovR₂ P₁d P₁i P₂d P₂i w * splitCovD₂ P₂d w) ^ 2 *
              (1 - splitCovQ₂ P₂d P₂i w * splitCovD₂ P₂d w) ^ 2 +
            (splitCovR₂ P₁d P₁i P₂d P₂i w * splitCovD₂ P₂d w) *
              (1 - splitCovQ₂ P₂d P₂i w * splitCovD₂ P₂d w) ^ 3).trace +
        (-w * (1 - w) ^ 3)⁻¹ *
          ((splitCovSum P₁d P₁i P₂d P₂i w)⁻¹ * splitCovD₁ P₁d w *
              (splitCovSum P₁d P₁i P₂d P₂i w)⁻¹ * splitCovD₂ P₂d w *
              (1 - splitCovQ₂ P₂d P₂i w * splitCovD₂ P₂d w) ^ 2 +
            (splitCovR₂ P₁d P₁i P₂d P₂i w * splitCovD₂ P₂d w) *
              (splitCovSum P₁d P₁i P₂d P₂i w)⁻¹ * splitCovD₁ P₁d w *
              (splitCovSum P₁d P₁i P₂d P₂i w)⁻¹ * splitCovD₂ P₂d w *
              (1 - splitCovQ₂ P₂d P₂i w * splitCovD₂ P₂d w) +
            (splitCovSum P₁d P₁i P₂d P₂i w)⁻¹ * splitCovD₁ P₁d w *
              (splitCovSum P₁d P₁i P₂d P₂i w)⁻¹ * splitCovD₂ P₂d w *
              (splitCovR₂ P₁d P₁i P₂d P₂i w * splitCovD₂ P₂d w) *
              (1 - splitCovQ₂ P₂d P₂i w * splitCovD₂ P₂d w)).trace +
        ((-w) ^ 2 * (1 - w) ^ 2)⁻¹ *
          ((splitCovSum P₁d P₁i P₂d P₂i w)⁻¹ * splitCovD₁ P₁d w *
            splitCovR₁ P₁d P₁i P₂d P₂i w * splitCovD₁ P₁d w *
            (splitCovSum P₁d P₁i P₂d P₂i w)⁻¹ * splitCovD₂ P₂d w *
            (1 - splitCovQ₂ P₂d P₂i w * splitCovD₂ P₂d w)).trace := by
  simp [splitCovFourthF₃, Matrix.trace_add, Matrix.trace_smul]
  ring

/-- Unfolding lemma for `splitCovFourthF₄₁`. -/
theorem splitCovFourthF₄₁_def (P₁d P₁i P₂d P₂i : Matrix ι ι ℝ) (w : ℝ) :
    splitCovFourthF₄₁ P₁d P₁i P₂d P₂i w =
      ((-w) ^ 4)⁻¹ *
        ((splitCovR₁ P₁d P₁i P₂d P₂i w * splitCovD₁ P₁d w *
          (1 - splitCovQ₁ P₁d P₁i w * splitCovD₁ P₁d w)) ^ 2).trace := by
  simp [splitCovFourthF₄₁, Matrix.trace_smul]

/-- Unfolding lemma for `splitCovFourthF₄₂`. -/
theorem splitCovFourthF₄₂_def (P₁d P₁i P₂d P₂i : Matrix ι ι ℝ) (w : ℝ) :
    splitCovFourthF₄₂ P₁d P₁i P₂d P₂i w =
      ((1 - w) ^ 4)⁻¹ *
        ((splitCovR₂ P₁d P₁i P₂d P₂i w * splitCovD₂ P₂d w *
          (1 - splitCovQ₂ P₂d P₂i w * splitCovD₂ P₂d w)) ^ 2).trace := by
  simp [splitCovFourthF₄₂, Matrix.trace_smul]

/-- Unfolding lemma for `splitCovFourthF₄₃`. -/
theorem splitCovFourthF₄₃_def (P₁d P₁i P₂d P₂i : Matrix ι ι ℝ) (w : ℝ) :
    splitCovFourthF₄₃ P₁d P₁i P₂d P₂i w =
      ((-w) ^ 2 * (1 - w) ^ 2)⁻¹ *
        ((splitCovSum P₁d P₁i P₂d P₂i w)⁻¹ * splitCovD₁ P₁d w *
          (1 - splitCovQ₁ P₁d P₁i w * splitCovD₁ P₁d w) *
          (splitCovSum P₁d P₁i P₂d P₂i w)⁻¹ * splitCovD₂ P₂d w *
          (1 - splitCovQ₂ P₂d P₂i w * splitCovD₂ P₂d w)).trace := by
  simp [splitCovFourthF₄₃, Matrix.trace_smul]

/-- Reflection symmetry between `splitCovFourthF₃` and `splitCovFourthF₂`. -/
theorem splitCovFourthF₃_eq_F₂_one_sub (P₁d P₁i P₂d P₂i : Matrix ι ι ℝ) (w : ℝ) :
    splitCovFourthF₃ P₁d P₁i P₂d P₂i w = splitCovFourthF₂ P₂d P₂i P₁d P₁i (1 - w) := by
  rw [splitCovFourthF₃_def, splitCovFourthF₂_def]
  have hsum : splitCovSum P₂d P₂i P₁d P₁i (1 - w) = splitCovSum P₁d P₁i P₂d P₂i w := by
    rw [splitCovSum_def, splitCovPrimary_one_sub, splitCovSecondary_one_sub,
      add_comm, ← splitCovSum_def]
  rw [hsum, splitCovD₁_one_sub, splitCovD₂_one_sub, splitCovQ₁_one_sub,
    splitCovR₁_one_sub, splitCovR₂_one_sub]
  have h4 : (-(1 - w)) ^ 4 = (1 - w) ^ 4 := by ring
  have h31 : (-(1 - w)) ^ 3 * (1 - (1 - w)) = -w * (1 - w) ^ 3 := by ring
  have h22 : (-(1 - w)) ^ 2 * (1 - (1 - w)) ^ 2 = (-w) ^ 2 * (1 - w) ^ 2 := by ring
  rw [h4, h31, h22]

/-- Reflection symmetry between `splitCovFourthF₄₂` and `splitCovFourthF₄₁`. -/
theorem splitCovFourthF₄₂_eq_F₄₁_one_sub (P₁d P₁i P₂d P₂i : Matrix ι ι ℝ) (w : ℝ) :
    splitCovFourthF₄₂ P₁d P₁i P₂d P₂i w = splitCovFourthF₄₁ P₂d P₂i P₁d P₁i (1 - w) := by
  rw [splitCovFourthF₄₂_def, splitCovFourthF₄₁_def,
    splitCovR₁_one_sub, splitCovD₁_one_sub, splitCovQ₁_one_sub]
  have h4 : (-(1 - w)) ^ 4 = (1 - w) ^ 4 := by ring
  rw [h4]

omit [DecidableEq ι] in
private lemma nsmul_trace (n : ℕ) (M : Matrix ι ι ℝ) : (n • M).trace = (n : ℝ) * M.trace := by
  rw [← nsmul_eq_mul]; exact (Matrix.traceAddMonoidHom ι ℝ).map_nsmul n M

omit [DecidableEq ι] in
private lemma zsmul_trace (z : ℤ) (M : Matrix ι ι ℝ) : (z • M).trace = (z : ℝ) * M.trace := by
  rw [← zsmul_eq_mul]; exact (Matrix.traceAddMonoidHom ι ℝ).map_zsmul z M

private lemma single_block_second_trace_identity (U : Matrix ι ι ℝ) {w : ℝ} (hw : w ≠ 0) :
    (-(w⁻¹ • U) ^ 2 + (2 / w ^ 2) • U).trace =
      (w ^ 2)⁻¹ * (1 - (1 - U) ^ 2).trace := by
  have hexp : (1 - (1 - U) ^ 2 : Matrix ι ι ℝ) = 2 • U - U ^ 2 := by
    rw [sq, sq, two_nsmul]
    noncomm_ring
  rw [hexp, smul_pow, inv_pow, Matrix.trace_add, Matrix.trace_neg,
    Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_smul, nsmul_trace]
  simp only [smul_eq_mul]
  field_simp [hw]
  ring

/-- Second-order derivative decomposition for `splitCovLogDet` (`eq:convexC2` expansion). -/
theorem iteratedDeriv_two_splitCovLogDet_decompose
    {P₁d P₁i P₂d P₂i : Matrix ι ι ℝ} {w : ℝ}
    (hw : w ∈ Set.Ioo (0 : ℝ) 1)
    (h₁ : ∀ t ∈ Set.Ioo (0 : ℝ) 1, (splitCovPrimary P₁d P₁i t).PosDef)
    (h₂ : ∀ t ∈ Set.Ioo (0 : ℝ) 1, (splitCovSecondary P₂d P₂i t).PosDef) :
    let w₁ := -w
    let w₂ := 1 - w
    let D₁ := splitCovD₁ P₁d w
    let D₂ := splitCovD₂ P₂d w
    let P₃inv := (splitCovSum P₁d P₁i P₂d P₂i w)⁻¹
    let Q₁ := splitCovQ₁ P₁d P₁i w
    let Q₂ := splitCovQ₂ P₂d P₂i w
    let R₁ := splitCovR₁ P₁d P₁i P₂d P₂i w
    let R₂ := splitCovR₂ P₁d P₁i P₂d P₂i w
    iteratedDeriv 2 (splitCovLogDet P₁d P₁i P₂d P₂i) w =
      (w₁ ^ 2)⁻¹ * ((R₁ * D₁) ^ 2).trace +
        (w₂ ^ 2)⁻¹ * ((R₂ * D₂) ^ 2).trace +
        (2 / (w₁ * w₂)) * (P₃inv * D₁ * P₃inv * D₂).trace +
        (2 / w₁ ^ 2) * (R₁ * D₁ * (1 - Q₁ * D₁)).trace +
        (2 / w₂ ^ 2) * (R₂ * D₂ * (1 - Q₂ * D₂)).trace := by
  intro w₁ w₂ D₁ D₂ P₃inv Q₁ Q₂ R₁ R₂
  have hw₁ : w₁ ≠ 0 := neg_ne_zero.mpr hw.1.ne'
  have hw₂ : w₂ ≠ 0 := sub_ne_zero.mpr hw.2.ne'
  have hfn : splitCovLogDet P₁d P₁i P₂d P₂i =
      fun t ↦ Real.log (((splitCovPrimary P₁d P₁i t)⁻¹ +
        (splitCovSecondary P₂d P₂i t)⁻¹)⁻¹).det := rfl
  rw [hfn, iteratedDeriv_two_log_det_fused isOpen_Ioo
    (fun t ht ↦ contDiffAt_splitCovPrimary P₁d P₁i ht.1.ne')
    (fun t ht ↦ contDiffAt_splitCovSecondary P₂d P₂i ht.2.ne) h₁ h₂ hw]
  have hd₁ : deriv (fun t ↦ splitCovPrimary P₁d P₁i t + splitCovSecondary P₂d P₂i t) w =
      w₁⁻¹ • D₁ + w₂⁻¹ • D₂ := by
    rw [← deriv_splitCovPrimary P₁d P₁i (w := w) hw.1.ne',
      ← deriv_splitCovSecondary P₂d P₂i (w := w) hw.2.ne]
    exact (((contDiffAt_splitCovPrimary (n := 1) P₁d P₁i hw.1.ne').differentiableAt
        one_ne_zero).hasDerivAt.add
      ((contDiffAt_splitCovSecondary (n := 1) P₂d P₂i hw.2.ne).differentiableAt
        one_ne_zero).hasDerivAt).deriv
  have hd₂ : iteratedDeriv 2 (fun t ↦ splitCovPrimary P₁d P₁i t + splitCovSecondary P₂d P₂i t) w =
      (2 / w₁ ^ 2) • D₁ + (2 / w₂ ^ 2) • D₂ := by
    change iteratedDeriv 2 (splitCovPrimary P₁d P₁i + splitCovSecondary P₂d P₂i) w = _
    rw [iteratedDeriv_add
        ((contDiffAt_splitCovPrimary (n := 2) P₁d P₁i hw.1.ne').of_le le_rfl)
        ((contDiffAt_splitCovSecondary (n := 2) P₂d P₂i hw.2.ne).of_le le_rfl),
      iteratedDeriv_two_splitCovPrimary P₁d P₁i hw.1.ne',
      iteratedDeriv_two_splitCovSecondary P₂d P₂i hw.2.ne]
  rw [deriv_splitCovPrimary P₁d P₁i hw.1.ne', iteratedDeriv_two_splitCovPrimary P₁d P₁i hw.1.ne',
    deriv_splitCovSecondary P₂d P₂i hw.2.ne, iteratedDeriv_two_splitCovSecondary P₂d P₂i hw.2.ne,
    hd₁, hd₂]
  change (-((Q₁ * (w₁⁻¹ • D₁)) ^ 2) + Q₁ * ((2 / w₁ ^ 2) • D₁) -
      (Q₂ * (w₂⁻¹ • D₂)) ^ 2 + Q₂ * ((2 / w₂ ^ 2) • D₂) +
      (P₃inv * (w₁⁻¹ • D₁ + w₂⁻¹ • D₂)) ^ 2 -
      P₃inv * ((2 / w₁ ^ 2) • D₁ + (2 / w₂ ^ 2) • D₂)).trace = _
  let U₁ := Q₁ * D₁
  let U₂ := Q₂ * D₂
  let V₁ := P₃inv * D₁
  let V₂ := P₃inv * D₂
  have hsplit : (-((Q₁ * (w₁⁻¹ • D₁)) ^ 2) + Q₁ * ((2 / w₁ ^ 2) • D₁) -
      (Q₂ * (w₂⁻¹ • D₂)) ^ 2 + Q₂ * ((2 / w₂ ^ 2) • D₂) +
      (P₃inv * (w₁⁻¹ • D₁ + w₂⁻¹ • D₂)) ^ 2 -
      P₃inv * ((2 / w₁ ^ 2) • D₁ + (2 / w₂ ^ 2) • D₂)).trace =
      (-(w₁⁻¹ • U₁) ^ 2 + (2 / w₁ ^ 2) • U₁).trace +
        (-(w₂⁻¹ • U₂) ^ 2 + (2 / w₂ ^ 2) • U₂).trace +
        ((w₁⁻¹ • V₁) ^ 2 - (2 / w₁ ^ 2) • V₁).trace +
        ((w₂⁻¹ • V₂) ^ 2 - (2 / w₂ ^ 2) • V₂).trace +
        ((w₁⁻¹ • V₁) * (w₂⁻¹ • V₂) + (w₂⁻¹ • V₂) * (w₁⁻¹ • V₁)).trace := by
    simp only [U₁, U₂, V₁, V₂, Matrix.mul_add, Matrix.mul_smul, sq, sub_eq_add_neg]
    simp only [Matrix.add_mul, smul_add, Matrix.trace_add, Matrix.trace_neg]
    abel
  rw [hsplit, single_block_second_trace_identity U₁ hw₁, single_block_second_trace_identity U₂ hw₂]
  have hV₁ : ((w₁⁻¹ • V₁) ^ 2 - (2 / w₁ ^ 2) • V₁).trace =
      (w₁ ^ 2)⁻¹ * ((1 - V₁) ^ 2 - 1).trace := by
    have h := single_block_second_trace_identity V₁ hw₁
    rw [Matrix.trace_add, Matrix.trace_neg, Matrix.trace_sub] at h
    rw [Matrix.trace_sub, Matrix.trace_sub]
    linear_combination -h
  have hV₂ : ((w₂⁻¹ • V₂) ^ 2 - (2 / w₂ ^ 2) • V₂).trace =
      (w₂ ^ 2)⁻¹ * ((1 - V₂) ^ 2 - 1).trace := by
    have h := single_block_second_trace_identity V₂ hw₂
    rw [Matrix.trace_add, Matrix.trace_neg, Matrix.trace_sub] at h
    rw [Matrix.trace_sub, Matrix.trace_sub]
    linear_combination -h
  have hcross : ((w₁⁻¹ • V₁) * (w₂⁻¹ • V₂) + (w₂⁻¹ • V₂) * (w₁⁻¹ • V₁)).trace =
      (2 / (w₁ * w₂)) * (P₃inv * D₁ * P₃inv * D₂).trace := by
    rw [Matrix.trace_add, smul_mul_smul_comm, smul_mul_smul_comm, Matrix.trace_smul,
      Matrix.trace_smul, trace_mul_cyclic₂ V₂ V₁]
    simp only [V₁, V₂, Matrix.mul_assoc, smul_eq_mul]
    field_simp [hw₁, hw₂]
    ring
  have h1V₁ : 1 - V₁ = (1 - U₁) + R₁ * D₁ := one_sub_inv_splitCovSum_mul_D₁ (h₁ w hw) (h₂ w hw)
  have h1V₂ : 1 - V₂ = (1 - U₂) + R₂ * D₂ := one_sub_inv_splitCovSum_mul_D₂ (h₁ w hw) (h₂ w hw)
  have hdiff₁ : ((1 - V₁) ^ 2 - 1).trace + (1 - (1 - U₁) ^ 2).trace =
      ((1 - U₁ + R₁ * D₁) ^ 2 - (1 - U₁) ^ 2).trace := by
    rw [h1V₁, Matrix.trace_sub, Matrix.trace_sub, Matrix.trace_sub]; ring
  have hdiff₂ : ((1 - V₂) ^ 2 - 1).trace + (1 - (1 - U₂) ^ 2).trace =
      ((1 - U₂ + R₂ * D₂) ^ 2 - (1 - U₂) ^ 2).trace := by
    rw [h1V₂, Matrix.trace_sub, Matrix.trace_sub, Matrix.trace_sub]; ring
  have hsq₁ : ((1 - U₁ + R₁ * D₁) ^ 2 - (1 - U₁) ^ 2).trace =
      ((R₁ * D₁) ^ 2).trace + 2 * (R₁ * D₁ * (1 - U₁)).trace := by
    have hexp : (1 - U₁ + R₁ * D₁) ^ 2 - (1 - U₁) ^ 2 =
        (R₁ * D₁) ^ 2 + (1 - U₁) * (R₁ * D₁) + (R₁ * D₁) * (1 - U₁) := by
      rw [sq, sq, sq]; noncomm_ring
    rw [hexp, Matrix.trace_add, Matrix.trace_add, trace_mul_cyclic₂ (1 - U₁) (R₁ * D₁)]
    ring
  have hsq₂ : ((1 - U₂ + R₂ * D₂) ^ 2 - (1 - U₂) ^ 2).trace =
      ((R₂ * D₂) ^ 2).trace + 2 * (R₂ * D₂ * (1 - U₂)).trace := by
    have hexp : (1 - U₂ + R₂ * D₂) ^ 2 - (1 - U₂) ^ 2 =
        (R₂ * D₂) ^ 2 + (1 - U₂) * (R₂ * D₂) + (R₂ * D₂) * (1 - U₂) := by
      rw [sq, sq, sq]; noncomm_ring
    rw [hexp, Matrix.trace_add, Matrix.trace_add, trace_mul_cyclic₂ (1 - U₂) (R₂ * D₂)]
    ring
  rw [hV₁, hV₂, hcross]
  have hsum₁ : (1 - (1 - U₁) ^ 2).trace + ((1 - V₁) ^ 2 - 1).trace =
      ((1 - U₁ + R₁ * D₁) ^ 2 - (1 - U₁) ^ 2).trace := by
    linarith [hdiff₁]
  have hsum₂ : (1 - (1 - U₂) ^ 2).trace + ((1 - V₂) ^ 2 - 1).trace =
      ((1 - U₂ + R₂ * D₂) ^ 2 - (1 - U₂) ^ 2).trace := by
    linarith [hdiff₂]
  have hcomb₁ : (w₁ ^ 2)⁻¹ * (1 - (1 - U₁) ^ 2).trace + (w₁ ^ 2)⁻¹ * ((1 - V₁) ^ 2 - 1).trace =
      (w₁ ^ 2)⁻¹ * ((R₁ * D₁) ^ 2).trace + (2 / w₁ ^ 2) * (R₁ * D₁ * (1 - U₁)).trace := by
    rw [← mul_add, hsum₁, hsq₁, mul_add]
    ring
  have hcomb₂ : (w₂ ^ 2)⁻¹ * (1 - (1 - U₂) ^ 2).trace + (w₂ ^ 2)⁻¹ * ((1 - V₂) ^ 2 - 1).trace =
      (w₂ ^ 2)⁻¹ * ((R₂ * D₂) ^ 2).trace + (2 / w₂ ^ 2) * (R₂ * D₂ * (1 - U₂)).trace := by
    rw [← mul_add, hsum₂, hsq₂, mul_add]
    ring
  change (w₁ ^ 2)⁻¹ * (1 - (1 - U₁) ^ 2).trace + (w₂ ^ 2)⁻¹ * (1 - (1 - U₂) ^ 2).trace +
      (w₁ ^ 2)⁻¹ * ((1 - V₁) ^ 2 - 1).trace + (w₂ ^ 2)⁻¹ * ((1 - V₂) ^ 2 - 1).trace +
      (2 / (w₁ * w₂)) * (P₃inv * D₁ * P₃inv * D₂).trace =
    (w₁ ^ 2)⁻¹ * ((R₁ * D₁) ^ 2).trace + (w₂ ^ 2)⁻¹ * ((R₂ * D₂) ^ 2).trace +
      (2 / (w₁ * w₂)) * (P₃inv * D₁ * P₃inv * D₂).trace +
      (2 / w₁ ^ 2) * (R₁ * D₁ * (1 - U₁)).trace +
      (2 / w₂ ^ 2) * (R₂ * D₂ * (1 - U₂)).trace
  linarith

private lemma single_block_fourth_trace_identity (U : Matrix ι ι ℝ) {w : ℝ} (hw : w ≠ 0) :
    (-6 • (w⁻¹ • U) ^ 4 + 12 • (w⁻¹ • U) ^ 2 * ((2 / w ^ 2) • U) -
        3 • ((2 / w ^ 2) • U) ^ 2 - 4 • (w⁻¹ • U) * ((6 / w ^ 3) • U) +
        (24 / w ^ 4) • U).trace =
      (6 / w ^ 4) * (1 - (1 - U) ^ 4).trace := by
  have hexp : (1 - (1 - U) ^ 4 : Matrix ι ι ℝ) =
      (4 : ℝ) • U - (6 : ℝ) • U ^ 2 + (4 : ℝ) • U ^ 3 - U ^ 4 := by
    have h2 : (1 - U) ^ 2 = 1 - (2 : ℝ) • U + U ^ 2 := by
      rw [sq, two_smul]; noncomm_ring
    have h4 : (1 - U) ^ 4 = (1 - U) ^ 2 * (1 - U) ^ 2 := by
      rw [show (4 : ℕ) = 2 + 2 from rfl, pow_add]
    rw [h4, h2]
    simp only [Matrix.add_mul, Matrix.sub_mul, Matrix.mul_add, Matrix.mul_sub,
      Matrix.one_mul, Matrix.mul_one, smul_mul_assoc, mul_smul_comm]
    rw [show U * U = U ^ 2 from (sq U).symm,
      show U ^ 2 * U = U ^ 3 from (pow_succ U 2).symm,
      show U * U ^ 2 = U ^ 3 from (pow_succ' U 2).symm,
      show U ^ 2 * U ^ 2 = U ^ 4 from by rw [← pow_add]]
    module
  rw [hexp]
  have hp4 : (w⁻¹ • U) ^ 4 = (w ^ 4)⁻¹ • U ^ 4 := by
    rw [smul_pow, inv_pow]
  have hp2 : (w⁻¹ • U) ^ 2 = (w ^ 2)⁻¹ • U ^ 2 := by
    rw [smul_pow, inv_pow]
  have hsq2 : ((2 / w ^ 2) • U) ^ 2 = (4 / w ^ 4) • U ^ 2 := by
    rw [smul_pow]; congr 1; ring
  have hm3 : (w⁻¹ • U) ^ 2 * ((2 / w ^ 2) • U) = (2 / w ^ 4) • U ^ 3 := by
    rw [hp2, smul_mul_smul_comm, show U ^ 2 * U = U ^ 3 from (pow_succ U 2).symm]
    congr 1; field_simp [hw]
  have hm2 : (w⁻¹ • U) * ((6 / w ^ 3) • U) = (6 / w ^ 4) • U ^ 2 := by
    rw [smul_mul_smul_comm, ← sq U]
    congr 1; field_simp [hw]
  rw [smul_mul_assoc, smul_mul_assoc, hp4, hsq2, hm3, hm2]
  simp only [sub_eq_add_neg, Matrix.trace_add, Matrix.trace_neg, Matrix.trace_smul, smul_eq_mul]
  field_simp [hw]
  have hw4 : w ^ 4 * w⁻¹ ^ 4 = 1 := by
    rw [← mul_pow, mul_inv_cancel₀ hw, one_pow]
  linear_combination (-6 * (U ^ 4).trace + 24 * (U ^ 3).trace - 36 * (U ^ 2).trace) * hw4

private lemma trace_pow_four_cross_31 (X Y : Matrix ι ι ℝ) :
    (X ^ 3 * Y + X ^ 2 * Y * X + X * Y * X ^ 2 + Y * X ^ 3).trace =
      4 * (Y * X ^ 3).trace := by
  have h1 : (X ^ 3 * Y).trace = (Y * X ^ 3).trace := trace_mul_cyclic₂ (X ^ 3) Y
  have h2 : (X ^ 2 * Y * X).trace = (Y * X ^ 3).trace := by
    rw [trace_mul_cyclic₃ (X ^ 2) Y X]; congr 1; noncomm_ring
  have h3 : (X * Y * X ^ 2).trace = (Y * X ^ 3).trace := by
    rw [trace_mul_cyclic₃ X Y (X ^ 2)]; congr 1; noncomm_ring
  simp only [Matrix.trace_add, h1, h2, h3]
  ring

private lemma trace_pow_four_cross_22 (X Y : Matrix ι ι ℝ) :
    (X ^ 2 * Y ^ 2 + Y ^ 2 * X ^ 2 + X * Y ^ 2 * X + Y * X ^ 2 * Y +
        (X * Y) ^ 2 + (Y * X) ^ 2).trace =
      4 * (X ^ 2 * Y ^ 2).trace + 2 * ((X * Y) ^ 2).trace := by
  have h1 : (Y ^ 2 * X ^ 2).trace = (X ^ 2 * Y ^ 2).trace := trace_mul_cyclic₂ (Y ^ 2) (X ^ 2)
  have h2 : (X * Y ^ 2 * X).trace = (X ^ 2 * Y ^ 2).trace := by
    rw [trace_mul_cyclic₃ X (Y ^ 2) X, Matrix.mul_assoc, ← sq X, trace_mul_cyclic₂]
  have h3 : (Y * X ^ 2 * Y).trace = (X ^ 2 * Y ^ 2).trace := by
    rw [trace_mul_cyclic₃ Y (X ^ 2) Y]; congr 1; noncomm_ring
  have h4 : ((Y * X) ^ 2).trace = ((X * Y) ^ 2).trace := by
    rw [sq, sq, Matrix.mul_assoc, trace_mul_cyclic₂ Y (X * (Y * X)), ← Matrix.mul_assoc,
      ← Matrix.mul_assoc]
  simp only [Matrix.trace_add, h1, h2, h3, h4]
  ring

private lemma two_block_fourth_trace_identity (V₁ V₂ : Matrix ι ι ℝ)
    {w₁ w₂ : ℝ} (hw₁ : w₁ ≠ 0) (hw₂ : w₂ ≠ 0) :
    (6 • (w₁⁻¹ • V₁ + w₂⁻¹ • V₂) ^ 4 -
        12 • (w₁⁻¹ • V₁ + w₂⁻¹ • V₂) ^ 2 * ((2 / w₁ ^ 2) • V₁ + (2 / w₂ ^ 2) • V₂) +
        3 • ((2 / w₁ ^ 2) • V₁ + (2 / w₂ ^ 2) • V₂) ^ 2 +
        4 • (w₁⁻¹ • V₁ + w₂⁻¹ • V₂) * ((6 / w₁ ^ 3) • V₁ + (6 / w₂ ^ 3) • V₂) -
        ((24 / w₁ ^ 4) • V₁ + (24 / w₂ ^ 4) • V₂)).trace =
      (6 / w₁ ^ 4) * ((1 - V₁) ^ 4 - 1).trace +
        (6 / w₂ ^ 4) * ((1 - V₂) ^ 4 - 1).trace +
        (24 / (w₁ ^ 3 * w₂)) * (V₂ * V₁ * (1 - V₁) ^ 2).trace +
        (24 / (w₁ * w₂ ^ 3)) * (V₁ * V₂ * (1 - V₂) ^ 2).trace +
        (24 / (w₁ ^ 2 * w₂ ^ 2)) * (V₁ * (1 - V₁) * V₂ * (1 - V₂)).trace +
        (12 / (w₁ ^ 2 * w₂ ^ 2)) * ((V₁ * V₂) ^ 2).trace := by
  let X := w₁⁻¹ • V₁
  let Y := w₂⁻¹ • V₂
  let X' := (2 / w₁ ^ 2) • V₁
  let Y' := (2 / w₂ ^ 2) • V₂
  let X'' := (6 / w₁ ^ 3) • V₁
  let Y'' := (6 / w₂ ^ 3) • V₂
  let X''' := (24 / w₁ ^ 4) • V₁
  let Y''' := (24 / w₂ ^ 4) • V₂
  have h4 : (X + Y) ^ 4 = X ^ 4 + Y ^ 4 +
      (X ^ 3 * Y + X ^ 2 * Y * X + X * Y * X ^ 2 + Y * X ^ 3) +
      (Y ^ 3 * X + Y ^ 2 * X * Y + Y * X * Y ^ 2 + X * Y ^ 3) +
      (X ^ 2 * Y ^ 2 + Y ^ 2 * X ^ 2 + X * Y ^ 2 * X + Y * X ^ 2 * Y +
        (X * Y) ^ 2 + (Y * X) ^ 2) := by
    simp only [pow_succ, pow_zero, Matrix.one_mul]
    noncomm_ring
  have h21 : (X + Y) ^ 2 * (X' + Y') = X ^ 2 * X' + Y ^ 2 * Y' +
      (X * Y * X' + Y * X * X' + Y ^ 2 * X') +
      (X * Y * Y' + Y * X * Y' + X ^ 2 * Y') := by
    rw [sq]; noncomm_ring
  have hsq : (X' + Y') ^ 2 = X' ^ 2 + Y' ^ 2 + (X' * Y' + Y' * X') := by
    rw [sq]; noncomm_ring
  have h13 : (X + Y) * (X'' + Y'') = X * X'' + Y * Y'' + (Y * X'' + X * Y'') := by
    noncomm_ring
  have hsplit : (6 • (X + Y) ^ 4 - 12 • (X + Y) ^ 2 * (X' + Y') + 3 • (X' + Y') ^ 2 +
        4 • (X + Y) * (X'' + Y'') - (X''' + Y''')).trace =
      -(-6 • X ^ 4 + 12 • X ^ 2 * X' - 3 • X' ^ 2 - 4 • X * X'' + X''').trace +
        -(-6 • Y ^ 4 + 12 • Y ^ 2 * Y' - 3 • Y' ^ 2 - 4 • Y * Y'' + Y''').trace +
        (6 * (X ^ 3 * Y + X ^ 2 * Y * X + X * Y * X ^ 2 + Y * X ^ 3).trace +
          6 * (Y ^ 3 * X + Y ^ 2 * X * Y + Y * X * Y ^ 2 + X * Y ^ 3).trace +
          6 * (X ^ 2 * Y ^ 2 + Y ^ 2 * X ^ 2 + X * Y ^ 2 * X + Y * X ^ 2 * Y +
            (X * Y) ^ 2 + (Y * X) ^ 2).trace -
          12 * (X * Y * X' + Y * X * X' + Y ^ 2 * X').trace -
          12 * (X * Y * Y' + Y * X * Y' + X ^ 2 * Y').trace +
          3 * (X' * Y' + Y' * X').trace +
          4 * (Y * X'' + X * Y'').trace) := by
    simp only [smul_mul_assoc]
    rw [h4, h21, hsq, h13]
    simp only [smul_add, sub_eq_add_neg, Matrix.trace_add, Matrix.trace_neg, nsmul_trace,
      zsmul_trace, Int.cast_neg, Int.cast_ofNat]
    push_cast
    ring
  change (6 • (X + Y) ^ 4 - 12 • (X + Y) ^ 2 * (X' + Y') + 3 • (X' + Y') ^ 2 +
      4 • (X + Y) * (X'' + Y'') - (X''' + Y''')).trace = _
  rw [hsplit, single_block_fourth_trace_identity V₁ hw₁,
    single_block_fourth_trace_identity V₂ hw₂,
    trace_pow_four_cross_31 X Y, trace_pow_four_cross_31 Y X, trace_pow_four_cross_22 X Y]
  have hpV₁ : (6 / w₁ ^ 4) * ((1 - V₁) ^ 4 - 1).trace =
      -((6 / w₁ ^ 4) * (1 - (1 - V₁) ^ 4).trace) := by
    rw [Matrix.trace_sub, Matrix.trace_sub]; ring
  have hpV₂ : (6 / w₂ ^ 4) * ((1 - V₂) ^ 4 - 1).trace =
      -((6 / w₂ ^ 4) * (1 - (1 - V₂) ^ 4).trace) := by
    rw [Matrix.trace_sub, Matrix.trace_sub]; ring
  have hYX3 : (Y * X ^ 3).trace = (w₁ ^ 3 * w₂)⁻¹ * (V₂ * V₁ ^ 3).trace := by
    simp only [X, Y, smul_pow, inv_pow, smul_mul_smul_comm, Matrix.trace_smul, smul_eq_mul]
    congr 1; field_simp [hw₁, hw₂]
  have hXY3 : (X * Y ^ 3).trace = (w₁ * w₂ ^ 3)⁻¹ * (V₁ * V₂ ^ 3).trace := by
    simp only [X, Y, smul_pow, inv_pow, smul_mul_smul_comm, Matrix.trace_smul, smul_eq_mul]
    congr 1; field_simp [hw₁, hw₂]
  have hX2Y2 : (X ^ 2 * Y ^ 2).trace = (w₁ ^ 2 * w₂ ^ 2)⁻¹ * (V₁ ^ 2 * V₂ ^ 2).trace := by
    simp only [X, Y, smul_pow, inv_pow, smul_mul_smul_comm, Matrix.trace_smul, smul_eq_mul]
    congr 1; field_simp [hw₁, hw₂]
  have hXYsq : ((X * Y) ^ 2).trace = (w₁ ^ 2 * w₂ ^ 2)⁻¹ * ((V₁ * V₂) ^ 2).trace := by
    simp only [X, Y, smul_mul_smul_comm, smul_pow, Matrix.trace_smul, smul_eq_mul]
    congr 1; field_simp [hw₁, hw₂]
  have hXYX' : (X * Y * X').trace = (2 / (w₁ ^ 3 * w₂)) * (V₂ * V₁ ^ 2).trace := by
    simp only [X, Y, X', smul_mul_smul_comm, Matrix.trace_smul, smul_eq_mul]
    rw [trace_mul_cyclic₃ V₁ V₂ V₁, Matrix.mul_assoc V₂ V₁ V₁, ← sq V₁]
    congr 1; field_simp [hw₁, hw₂]
  have hYXX' : (Y * X * X').trace = (2 / (w₁ ^ 3 * w₂)) * (V₂ * V₁ ^ 2).trace := by
    simp only [X, Y, X', smul_mul_smul_comm, Matrix.trace_smul, smul_eq_mul]
    rw [Matrix.mul_assoc, ← sq V₁]
    congr 1; field_simp [hw₁, hw₂]
  have hY2X' : (Y ^ 2 * X').trace = (2 / (w₁ ^ 2 * w₂ ^ 2)) * (V₁ * V₂ ^ 2).trace := by
    simp only [Y, X', smul_pow, smul_mul_smul_comm, Matrix.trace_smul, smul_eq_mul]
    rw [trace_mul_cyclic₂ (V₂ ^ 2) V₁]
    congr 1; field_simp [hw₁, hw₂]
  have hXYY' : (X * Y * Y').trace = (2 / (w₁ * w₂ ^ 3)) * (V₁ * V₂ ^ 2).trace := by
    simp only [X, Y, Y', smul_mul_smul_comm, Matrix.trace_smul, smul_eq_mul]
    rw [Matrix.mul_assoc, ← sq V₂]
    congr 1; field_simp [hw₁, hw₂]
  have hYXY' : (Y * X * Y').trace = (2 / (w₁ * w₂ ^ 3)) * (V₁ * V₂ ^ 2).trace := by
    simp only [X, Y, Y', smul_mul_smul_comm, Matrix.trace_smul, smul_eq_mul]
    rw [trace_mul_cyclic₃ V₂ V₁ V₂, Matrix.mul_assoc V₁ V₂ V₂, ← sq V₂]
    congr 1; field_simp [hw₁, hw₂]
  have hX2Y' : (X ^ 2 * Y').trace = (2 / (w₁ ^ 2 * w₂ ^ 2)) * (V₁ ^ 2 * V₂).trace := by
    simp only [X, Y', smul_pow, smul_mul_smul_comm, Matrix.trace_smul, smul_eq_mul]
    congr 1; field_simp [hw₁, hw₂]
  have hX'Y' : (X' * Y' + Y' * X').trace = (8 / (w₁ ^ 2 * w₂ ^ 2)) * (V₁ * V₂).trace := by
    simp only [X', Y', Matrix.trace_add, smul_mul_smul_comm, Matrix.trace_smul, smul_eq_mul]
    rw [trace_mul_cyclic₂ V₂ V₁]
    field_simp [hw₁, hw₂]; ring
  have hYX'' : (Y * X'').trace = (6 / (w₁ ^ 3 * w₂)) * (V₂ * V₁).trace := by
    simp only [Y, X'', smul_mul_smul_comm, Matrix.trace_smul, smul_eq_mul]
    congr 1; field_simp [hw₁, hw₂]
  have hXY'' : (X * Y'').trace = (6 / (w₁ * w₂ ^ 3)) * (V₁ * V₂).trace := by
    simp only [X, Y'', smul_mul_smul_comm, Matrix.trace_smul, smul_eq_mul]
    congr 1; field_simp [hw₁, hw₂]
  have hR1 : (V₂ * V₁ * (1 - V₁) ^ 2).trace =
      (V₂ * V₁).trace - 2 * (V₂ * V₁ ^ 2).trace + (V₂ * V₁ ^ 3).trace := by
    have he : V₂ * V₁ * (1 - V₁) ^ 2 = V₂ * V₁ - 2 • (V₂ * V₁ ^ 2) + V₂ * V₁ ^ 3 := by
      simp only [pow_succ, pow_zero, Matrix.one_mul, two_nsmul]
      noncomm_ring
    rw [he, Matrix.trace_add, Matrix.trace_sub, nsmul_trace]
    norm_num
  have hR2 : (V₁ * V₂ * (1 - V₂) ^ 2).trace =
      (V₁ * V₂).trace - 2 * (V₁ * V₂ ^ 2).trace + (V₁ * V₂ ^ 3).trace := by
    have he : V₁ * V₂ * (1 - V₂) ^ 2 = V₁ * V₂ - 2 • (V₁ * V₂ ^ 2) + V₁ * V₂ ^ 3 := by
      simp only [pow_succ, pow_zero, Matrix.one_mul, two_nsmul]
      noncomm_ring
    rw [he, Matrix.trace_add, Matrix.trace_sub, nsmul_trace]
    norm_num
  have hR12 : (V₁ * (1 - V₁) * V₂ * (1 - V₂)).trace =
      (V₁ * V₂).trace - (V₁ * V₂ ^ 2).trace - (V₁ ^ 2 * V₂).trace + (V₁ ^ 2 * V₂ ^ 2).trace := by
    have he : V₁ * (1 - V₁) * V₂ * (1 - V₂) =
        V₁ * V₂ - V₁ * V₂ ^ 2 - V₁ ^ 2 * V₂ + V₁ ^ 2 * V₂ ^ 2 := by
      rw [sq, sq]; noncomm_ring
    rw [he, Matrix.trace_add, Matrix.trace_sub, Matrix.trace_sub]
  simp only [Matrix.trace_add, hYX3, hXY3, hX2Y2, hXYsq, hXYX', hYXX', hY2X', hXYY', hYXY',
    hX2Y', hX'Y', hYX'', hXY'', hpV₁, hpV₂, hR1, hR2, hR12]
  field_simp [hw₁, hw₂]
  ring

/-- Fourth-order derivative identity before introducing `(Q₁, Q₂, Q₃, R₁, R₂)`
(`eq:lndetP_4thDif_2`). -/
theorem iteratedDeriv_four_splitCovLogDet_eq
    {P₁d P₁i P₂d P₂i : Matrix ι ι ℝ} {w : ℝ}
    (hw : w ∈ Set.Ioo (0 : ℝ) 1)
    (h₁ : ∀ t ∈ Set.Ioo (0 : ℝ) 1, (splitCovPrimary P₁d P₁i t).PosDef)
    (h₂ : ∀ t ∈ Set.Ioo (0 : ℝ) 1, (splitCovSecondary P₂d P₂i t).PosDef) :
    let w₁ := -w
    let w₂ := 1 - w
    let D₁ := splitCovD₁ P₁d w
    let D₂ := splitCovD₂ P₂d w
    let P₃inv := (splitCovSum P₁d P₁i P₂d P₂i w)⁻¹
    let Q₁ := splitCovQ₁ P₁d P₁i w
    let Q₂ := splitCovQ₂ P₂d P₂i w
    iteratedDeriv 4 (splitCovLogDet P₁d P₁i P₂d P₂i) w =
      6 * ((w₁ ^ 4)⁻¹ * ((1 - P₃inv * D₁) ^ 4 - (1 - Q₁ * D₁) ^ 4).trace +
        (w₂ ^ 4)⁻¹ * ((1 - P₃inv * D₂) ^ 4 - (1 - Q₂ * D₂) ^ 4).trace +
        (4 / (w₁ ^ 3 * w₂)) * (P₃inv * D₂ * P₃inv * D₁ * (1 - P₃inv * D₁) ^ 2).trace +
        (4 / (w₁ * w₂ ^ 3)) * (P₃inv * D₁ * P₃inv * D₂ * (1 - P₃inv * D₂) ^ 2).trace +
        (4 / (w₁ ^ 2 * w₂ ^ 2)) *
          (P₃inv * D₁ * (1 - P₃inv * D₁) * P₃inv * D₂ * (1 - P₃inv * D₂)).trace +
        (2 / (w₁ ^ 2 * w₂ ^ 2)) * ((P₃inv * D₁ * P₃inv * D₂) ^ 2).trace) := by
  intro w₁ w₂ D₁ D₂ P₃inv Q₁ Q₂
  have hw₁ : w₁ ≠ 0 := neg_ne_zero.mpr hw.1.ne'
  have hw₂ : w₂ ≠ 0 := sub_ne_zero.mpr hw.2.ne'
  have hfn : splitCovLogDet P₁d P₁i P₂d P₂i =
      fun t ↦ Real.log (((splitCovPrimary P₁d P₁i t)⁻¹ +
        (splitCovSecondary P₂d P₂i t)⁻¹)⁻¹).det := rfl
  rw [hfn, iteratedDeriv_four_log_det_fused isOpen_Ioo
    (fun t ht ↦ contDiffAt_splitCovPrimary P₁d P₁i ht.1.ne')
    (fun t ht ↦ contDiffAt_splitCovSecondary P₂d P₂i ht.2.ne) h₁ h₂ hw]
  have hd₁ : deriv (fun t ↦ splitCovPrimary P₁d P₁i t + splitCovSecondary P₂d P₂i t) w =
      w₁⁻¹ • D₁ + w₂⁻¹ • D₂ := by
    rw [← deriv_splitCovPrimary P₁d P₁i (w := w) hw.1.ne',
      ← deriv_splitCovSecondary P₂d P₂i (w := w) hw.2.ne]
    exact (((contDiffAt_splitCovPrimary (n := 1) P₁d P₁i hw.1.ne').differentiableAt
        one_ne_zero).hasDerivAt.add
      ((contDiffAt_splitCovSecondary (n := 1) P₂d P₂i hw.2.ne).differentiableAt
        one_ne_zero).hasDerivAt).deriv
  have hd₂ : iteratedDeriv 2 (fun t ↦ splitCovPrimary P₁d P₁i t + splitCovSecondary P₂d P₂i t) w =
      (2 / w₁ ^ 2) • D₁ + (2 / w₂ ^ 2) • D₂ := by
    change iteratedDeriv 2 (splitCovPrimary P₁d P₁i + splitCovSecondary P₂d P₂i) w = _
    rw [iteratedDeriv_add
        ((contDiffAt_splitCovPrimary (n := 2) P₁d P₁i hw.1.ne').of_le le_rfl)
        ((contDiffAt_splitCovSecondary (n := 2) P₂d P₂i hw.2.ne).of_le le_rfl),
      iteratedDeriv_two_splitCovPrimary P₁d P₁i hw.1.ne',
      iteratedDeriv_two_splitCovSecondary P₂d P₂i hw.2.ne]
  have hd₃ : iteratedDeriv 3 (fun t ↦ splitCovPrimary P₁d P₁i t + splitCovSecondary P₂d P₂i t) w =
      (6 / w₁ ^ 3) • D₁ + (6 / w₂ ^ 3) • D₂ := by
    change iteratedDeriv 3 (splitCovPrimary P₁d P₁i + splitCovSecondary P₂d P₂i) w = _
    rw [iteratedDeriv_add
        ((contDiffAt_splitCovPrimary (n := 3) P₁d P₁i hw.1.ne').of_le le_rfl)
        ((contDiffAt_splitCovSecondary (n := 3) P₂d P₂i hw.2.ne).of_le le_rfl),
      iteratedDeriv_three_splitCovPrimary P₁d P₁i hw.1.ne',
      iteratedDeriv_three_splitCovSecondary P₂d P₂i hw.2.ne]
  have hd₄ : iteratedDeriv 4 (fun t ↦ splitCovPrimary P₁d P₁i t + splitCovSecondary P₂d P₂i t) w =
      (24 / w₁ ^ 4) • D₁ + (24 / w₂ ^ 4) • D₂ := by
    change iteratedDeriv 4 (splitCovPrimary P₁d P₁i + splitCovSecondary P₂d P₂i) w = _
    rw [iteratedDeriv_add
        ((contDiffAt_splitCovPrimary (n := 4) P₁d P₁i hw.1.ne').of_le le_rfl)
        ((contDiffAt_splitCovSecondary (n := 4) P₂d P₂i hw.2.ne).of_le le_rfl),
      iteratedDeriv_four_splitCovPrimary P₁d P₁i hw.1.ne',
      iteratedDeriv_four_splitCovSecondary P₂d P₂i hw.2.ne]
  rw [deriv_splitCovPrimary P₁d P₁i hw.1.ne', iteratedDeriv_two_splitCovPrimary P₁d P₁i hw.1.ne',
    iteratedDeriv_three_splitCovPrimary P₁d P₁i hw.1.ne',
    iteratedDeriv_four_splitCovPrimary P₁d P₁i hw.1.ne',
    deriv_splitCovSecondary P₂d P₂i hw.2.ne, iteratedDeriv_two_splitCovSecondary P₂d P₂i hw.2.ne,
    iteratedDeriv_three_splitCovSecondary P₂d P₂i hw.2.ne,
    iteratedDeriv_four_splitCovSecondary P₂d P₂i hw.2.ne,
    hd₁, hd₂, hd₃, hd₄]
  let U₁ := Q₁ * D₁
  let U₂ := Q₂ * D₂
  let V₁ := P₃inv * D₁
  let V₂ := P₃inv * D₂
  have hmU₁ : Q₁ * (w₁⁻¹ • D₁) = w₁⁻¹ • U₁ := Matrix.mul_smul _ _ _
  have hmU₁2 : Q₁ * ((2 / w₁ ^ 2) • D₁) = (2 / w₁ ^ 2) • U₁ := Matrix.mul_smul _ _ _
  have hmU₁3 : Q₁ * ((6 / w₁ ^ 3) • D₁) = (6 / w₁ ^ 3) • U₁ := Matrix.mul_smul _ _ _
  have hmU₁4 : Q₁ * ((24 / w₁ ^ 4) • D₁) = (24 / w₁ ^ 4) • U₁ := Matrix.mul_smul _ _ _
  have hmU₂ : Q₂ * (w₂⁻¹ • D₂) = w₂⁻¹ • U₂ := Matrix.mul_smul _ _ _
  have hmU₂2 : Q₂ * ((2 / w₂ ^ 2) • D₂) = (2 / w₂ ^ 2) • U₂ := Matrix.mul_smul _ _ _
  have hmU₂3 : Q₂ * ((6 / w₂ ^ 3) • D₂) = (6 / w₂ ^ 3) • U₂ := Matrix.mul_smul _ _ _
  have hmU₂4 : Q₂ * ((24 / w₂ ^ 4) • D₂) = (24 / w₂ ^ 4) • U₂ := Matrix.mul_smul _ _ _
  have hmV₁ : P₃inv * (w₁⁻¹ • D₁ + w₂⁻¹ • D₂) = w₁⁻¹ • V₁ + w₂⁻¹ • V₂ := by
    rw [Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul]
  have hmV₂ : P₃inv * ((2 / w₁ ^ 2) • D₁ + (2 / w₂ ^ 2) • D₂) =
      (2 / w₁ ^ 2) • V₁ + (2 / w₂ ^ 2) • V₂ := by
    rw [Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul]
  have hmV₃ : P₃inv * ((6 / w₁ ^ 3) • D₁ + (6 / w₂ ^ 3) • D₂) =
      (6 / w₁ ^ 3) • V₁ + (6 / w₂ ^ 3) • V₂ := by
    rw [Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul]
  have hmV₄ : P₃inv * ((24 / w₁ ^ 4) • D₁ + (24 / w₂ ^ 4) • D₂) =
      (24 / w₁ ^ 4) • V₁ + (24 / w₂ ^ 4) • V₂ := by
    rw [Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul]
  change (-6 • (Q₁ * (w₁⁻¹ • D₁)) ^ 4 +
      12 • (Q₁ * (w₁⁻¹ • D₁)) ^ 2 * (Q₁ * ((2 / w₁ ^ 2) • D₁)) -
      3 • (Q₁ * ((2 / w₁ ^ 2) • D₁)) ^ 2 -
      4 • (Q₁ * (w₁⁻¹ • D₁)) * (Q₁ * ((6 / w₁ ^ 3) • D₁)) +
      Q₁ * ((24 / w₁ ^ 4) • D₁) -
      6 • (Q₂ * (w₂⁻¹ • D₂)) ^ 4 +
      12 • (Q₂ * (w₂⁻¹ • D₂)) ^ 2 * (Q₂ * ((2 / w₂ ^ 2) • D₂)) -
      3 • (Q₂ * ((2 / w₂ ^ 2) • D₂)) ^ 2 -
      4 • (Q₂ * (w₂⁻¹ • D₂)) * (Q₂ * ((6 / w₂ ^ 3) • D₂)) +
      Q₂ * ((24 / w₂ ^ 4) • D₂) +
      6 • (P₃inv * (w₁⁻¹ • D₁ + w₂⁻¹ • D₂)) ^ 4 -
      12 • (P₃inv * (w₁⁻¹ • D₁ + w₂⁻¹ • D₂)) ^ 2 *
        (P₃inv * ((2 / w₁ ^ 2) • D₁ + (2 / w₂ ^ 2) • D₂)) +
      3 • (P₃inv * ((2 / w₁ ^ 2) • D₁ + (2 / w₂ ^ 2) • D₂)) ^ 2 +
      4 • (P₃inv * (w₁⁻¹ • D₁ + w₂⁻¹ • D₂)) *
        (P₃inv * ((6 / w₁ ^ 3) • D₁ + (6 / w₂ ^ 3) • D₂)) -
      P₃inv * ((24 / w₁ ^ 4) • D₁ + (24 / w₂ ^ 4) • D₂)).trace = _
  rw [hmU₁, hmU₁2, hmU₁3, hmU₁4, hmU₂, hmU₂2, hmU₂3, hmU₂4, hmV₁, hmV₂, hmV₃, hmV₄]
  have hgroup : (-6 • (w₁⁻¹ • U₁) ^ 4 + 12 • (w₁⁻¹ • U₁) ^ 2 * ((2 / w₁ ^ 2) • U₁) -
        3 • ((2 / w₁ ^ 2) • U₁) ^ 2 - 4 • (w₁⁻¹ • U₁) * ((6 / w₁ ^ 3) • U₁) +
        (24 / w₁ ^ 4) • U₁ -
        6 • (w₂⁻¹ • U₂) ^ 4 + 12 • (w₂⁻¹ • U₂) ^ 2 * ((2 / w₂ ^ 2) • U₂) -
        3 • ((2 / w₂ ^ 2) • U₂) ^ 2 - 4 • (w₂⁻¹ • U₂) * ((6 / w₂ ^ 3) • U₂) +
        (24 / w₂ ^ 4) • U₂ +
        6 • (w₁⁻¹ • V₁ + w₂⁻¹ • V₂) ^ 4 -
        12 • (w₁⁻¹ • V₁ + w₂⁻¹ • V₂) ^ 2 * ((2 / w₁ ^ 2) • V₁ + (2 / w₂ ^ 2) • V₂) +
        3 • ((2 / w₁ ^ 2) • V₁ + (2 / w₂ ^ 2) • V₂) ^ 2 +
        4 • (w₁⁻¹ • V₁ + w₂⁻¹ • V₂) * ((6 / w₁ ^ 3) • V₁ + (6 / w₂ ^ 3) • V₂) -
        ((24 / w₁ ^ 4) • V₁ + (24 / w₂ ^ 4) • V₂)).trace =
      (-6 • (w₁⁻¹ • U₁) ^ 4 + 12 • (w₁⁻¹ • U₁) ^ 2 * ((2 / w₁ ^ 2) • U₁) -
          3 • ((2 / w₁ ^ 2) • U₁) ^ 2 - 4 • (w₁⁻¹ • U₁) * ((6 / w₁ ^ 3) • U₁) +
          (24 / w₁ ^ 4) • U₁).trace +
        (-6 • (w₂⁻¹ • U₂) ^ 4 + 12 • (w₂⁻¹ • U₂) ^ 2 * ((2 / w₂ ^ 2) • U₂) -
          3 • ((2 / w₂ ^ 2) • U₂) ^ 2 - 4 • (w₂⁻¹ • U₂) * ((6 / w₂ ^ 3) • U₂) +
          (24 / w₂ ^ 4) • U₂).trace +
        (6 • (w₁⁻¹ • V₁ + w₂⁻¹ • V₂) ^ 4 -
          12 • (w₁⁻¹ • V₁ + w₂⁻¹ • V₂) ^ 2 * ((2 / w₁ ^ 2) • V₁ + (2 / w₂ ^ 2) • V₂) +
          3 • ((2 / w₁ ^ 2) • V₁ + (2 / w₂ ^ 2) • V₂) ^ 2 +
          4 • (w₁⁻¹ • V₁ + w₂⁻¹ • V₂) * ((6 / w₁ ^ 3) • V₁ + (6 / w₂ ^ 3) • V₂) -
          ((24 / w₁ ^ 4) • V₁ + (24 / w₂ ^ 4) • V₂)).trace := by
    simp only [sub_eq_add_neg, neg_zsmul, Matrix.trace_add, Matrix.trace_neg]
    abel_nf
  rw [hgroup, single_block_fourth_trace_identity U₁ hw₁,
    single_block_fourth_trace_identity U₂ hw₂,
    two_block_fourth_trace_identity V₁ V₂ hw₁ hw₂]
  have hd1 : ((1 - V₁) ^ 4 - (1 - U₁) ^ 4).trace =
      ((1 - V₁) ^ 4 - 1).trace + (1 - (1 - U₁) ^ 4).trace := by
    rw [Matrix.trace_sub, Matrix.trace_sub, Matrix.trace_sub]; ring
  have hd2 : ((1 - V₂) ^ 4 - (1 - U₂) ^ 4).trace =
      ((1 - V₂) ^ 4 - 1).trace + (1 - (1 - U₂) ^ 4).trace := by
    rw [Matrix.trace_sub, Matrix.trace_sub, Matrix.trace_sub]; ring
  have hassoc1 : (P₃inv * D₂ * P₃inv * D₁ * (1 - P₃inv * D₁) ^ 2).trace =
      (V₂ * V₁ * (1 - V₁) ^ 2).trace := by
    simp only [V₁, V₂, Matrix.mul_assoc]
  have hassoc2 : (P₃inv * D₁ * P₃inv * D₂ * (1 - P₃inv * D₂) ^ 2).trace =
      (V₁ * V₂ * (1 - V₂) ^ 2).trace := by
    simp only [V₁, V₂, Matrix.mul_assoc]
  have hassoc3 : (P₃inv * D₁ * (1 - P₃inv * D₁) * P₃inv * D₂ * (1 - P₃inv * D₂)).trace =
      (V₁ * (1 - V₁) * V₂ * (1 - V₂)).trace := by
    simp only [V₁, V₂, Matrix.mul_assoc]
  have hassoc4 : ((P₃inv * D₁ * P₃inv * D₂) ^ 2).trace = ((V₁ * V₂) ^ 2).trace := by
    simp only [V₁, V₂, Matrix.mul_assoc]
  rw [hd1, hd2, hassoc1, hassoc2, hassoc3, hassoc4]
  ring

private lemma trace_add_pow_four_sub_pow_four (A B : Matrix ι ι ℝ) :
    ((A + B) ^ 4 - A ^ 4).trace =
      (B ^ 4).trace + 4 * (B ^ 3 * A).trace + 4 * (B ^ 2 * A ^ 2).trace +
        4 * (B * A ^ 3).trace + 2 * ((B * A) ^ 2).trace := by
  have hexp : (A + B) ^ 4 - A ^ 4 = B ^ 4 +
      (B ^ 3 * A + B ^ 2 * A * B + B * A * B ^ 2 + A * B ^ 3) +
      (A ^ 3 * B + A ^ 2 * B * A + A * B * A ^ 2 + B * A ^ 3) +
      (B ^ 2 * A ^ 2 + A ^ 2 * B ^ 2 + B * A ^ 2 * B + A * B ^ 2 * A +
        (B * A) ^ 2 + (A * B) ^ 2) := by
    simp only [pow_succ, pow_zero, Matrix.one_mul]
    noncomm_ring
  rw [hexp, Matrix.trace_add, Matrix.trace_add, Matrix.trace_add,
    trace_pow_four_cross_31 B A, trace_pow_four_cross_31 A B, trace_pow_four_cross_22 B A,
    trace_mul_cyclic₂ (B ^ 3) A]
  ring

private lemma trace_mul_add_sq (M A B : Matrix ι ι ℝ) :
    (M * (A + B) ^ 2).trace =
      (M * B ^ 2).trace + (M * A ^ 2).trace + (B * M * A).trace + (M * B * A).trace := by
  have hexp : M * (A + B) ^ 2 = M * B ^ 2 + M * A ^ 2 + M * A * B + M * B * A := by
    rw [sq]; noncomm_ring
  rw [hexp, Matrix.trace_add, Matrix.trace_add, Matrix.trace_add,
    trace_mul_cyclic₃ M A B, trace_mul_cyclic₃ A B M]

omit [DecidableEq ι] in
private lemma trace_mul_add_mul_add (M₁ M₂ A₁ B₁ A₂ B₂ : Matrix ι ι ℝ) :
    (M₁ * (A₁ + B₁) * M₂ * (A₂ + B₂)).trace =
      (M₁ * B₁ * M₂ * B₂).trace + (M₂ * B₂ * M₁ * A₁).trace +
        (M₁ * B₁ * M₂ * A₂).trace + (M₁ * A₁ * M₂ * A₂).trace := by
  have hexp : M₁ * (A₁ + B₁) * M₂ * (A₂ + B₂) =
      M₁ * B₁ * M₂ * B₂ + M₁ * A₁ * M₂ * B₂ + M₁ * B₁ * M₂ * A₂ + M₁ * A₁ * M₂ * A₂ := by
    noncomm_ring
  have hcyc : (M₁ * A₁ * M₂ * B₂).trace = (M₂ * B₂ * M₁ * A₁).trace := by
    rw [trace_mul_cyclic₄ M₁ A₁ M₂ B₂, trace_mul_cyclic₄ A₁ M₂ B₂ M₁]
  rw [hexp, Matrix.trace_add, Matrix.trace_add, Matrix.trace_add, hcyc]

/-- Main decomposition of the fourth-order derivative of `splitCovLogDet` into six nonnegative
trace components (`eq:lndetP_4thDif_decompose`). -/
theorem iteratedDeriv_four_splitCovLogDet_decompose
    {P₁d P₁i P₂d P₂i : Matrix ι ι ℝ} {w : ℝ}
    (hw : w ∈ Set.Ioo (0 : ℝ) 1)
    (h₁ : ∀ t ∈ Set.Ioo (0 : ℝ) 1, (splitCovPrimary P₁d P₁i t).PosDef)
    (h₂ : ∀ t ∈ Set.Ioo (0 : ℝ) 1, (splitCovSecondary P₂d P₂i t).PosDef) :
    iteratedDeriv 4 (splitCovLogDet P₁d P₁i P₂d P₂i) w =
      6 * splitCovFourthF₁ P₁d P₁i P₂d P₂i w +
        24 * splitCovFourthF₂ P₁d P₁i P₂d P₂i w +
        24 * splitCovFourthF₃ P₁d P₁i P₂d P₂i w +
        12 * splitCovFourthF₄₁ P₁d P₁i P₂d P₂i w +
        12 * splitCovFourthF₄₂ P₁d P₁i P₂d P₂i w +
        24 * splitCovFourthF₄₃ P₁d P₁i P₂d P₂i w := by
  have hw₁ : -w ≠ 0 := neg_ne_zero.mpr hw.1.ne'
  have hw₂ : 1 - w ≠ 0 := sub_ne_zero.mpr hw.2.ne'
  rw [iteratedDeriv_four_splitCovLogDet_eq hw h₁ h₂,
    one_sub_inv_splitCovSum_mul_D₁ (h₁ w hw) (h₂ w hw),
    one_sub_inv_splitCovSum_mul_D₂ (h₁ w hw) (h₂ w hw),
    trace_add_pow_four_sub_pow_four (1 - splitCovQ₁ P₁d P₁i w * splitCovD₁ P₁d w)
      (splitCovR₁ P₁d P₁i P₂d P₂i w * splitCovD₁ P₁d w),
    trace_add_pow_four_sub_pow_four (1 - splitCovQ₂ P₂d P₂i w * splitCovD₂ P₂d w)
      (splitCovR₂ P₁d P₁i P₂d P₂i w * splitCovD₂ P₂d w),
    trace_mul_add_sq
      ((splitCovSum P₁d P₁i P₂d P₂i w)⁻¹ * splitCovD₂ P₂d w *
        (splitCovSum P₁d P₁i P₂d P₂i w)⁻¹ * splitCovD₁ P₁d w)
      (1 - splitCovQ₁ P₁d P₁i w * splitCovD₁ P₁d w)
      (splitCovR₁ P₁d P₁i P₂d P₂i w * splitCovD₁ P₁d w),
    trace_mul_add_sq
      ((splitCovSum P₁d P₁i P₂d P₂i w)⁻¹ * splitCovD₁ P₁d w *
        (splitCovSum P₁d P₁i P₂d P₂i w)⁻¹ * splitCovD₂ P₂d w)
      (1 - splitCovQ₂ P₂d P₂i w * splitCovD₂ P₂d w)
      (splitCovR₂ P₁d P₁i P₂d P₂i w * splitCovD₂ P₂d w),
    Matrix.mul_assoc
      ((splitCovSum P₁d P₁i P₂d P₂i w)⁻¹ * splitCovD₁ P₁d w *
        (1 - splitCovQ₁ P₁d P₁i w * splitCovD₁ P₁d w +
          splitCovR₁ P₁d P₁i P₂d P₂i w * splitCovD₁ P₁d w))
      (splitCovSum P₁d P₁i P₂d P₂i w)⁻¹ (splitCovD₂ P₂d w),
    trace_mul_add_mul_add
      ((splitCovSum P₁d P₁i P₂d P₂i w)⁻¹ * splitCovD₁ P₁d w)
      ((splitCovSum P₁d P₁i P₂d P₂i w)⁻¹ * splitCovD₂ P₂d w)
      (1 - splitCovQ₁ P₁d P₁i w * splitCovD₁ P₁d w)
      (splitCovR₁ P₁d P₁i P₂d P₂i w * splitCovD₁ P₁d w)
      (1 - splitCovQ₂ P₂d P₂i w * splitCovD₂ P₂d w)
      (splitCovR₂ P₁d P₁i P₂d P₂i w * splitCovD₂ P₂d w),
    splitCovFourthF₁_def, splitCovFourthF₂_def, splitCovFourthF₃_def,
    splitCovFourthF₄₁_def, splitCovFourthF₄₂_def, splitCovFourthF₄₃_def]
  simp only [Matrix.trace_add, Matrix.mul_assoc, ← inv_pow]
  field_simp [hw.1.ne', hw₂]
  ring

end TraceDecomposition

end Papers.arxiv_2606_09505
