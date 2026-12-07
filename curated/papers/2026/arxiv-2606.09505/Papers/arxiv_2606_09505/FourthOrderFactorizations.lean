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
public import Papers.arxiv_2606_09505.ProblemSetup
public import Papers.arxiv_2606_09505.VariableTransformations

import TauCeti.Analysis.Matrix.Sqrt

/-!
# Square-Root Sandwich Factorizations for Fourth-Order Split CIF Convexity

Formalization of the symmetric and rectangular square-root sandwich matrices and positive
semidefiniteness of the residual factors from
Appendix A of Hao Li, *"Guaranteed Fast Implementation of the Split Covariance Intersection
Filter: Nested Newton Method Thanks to the Fourth-Order Convexity of $w$-Optimization"*,
`arXiv:2606.09505v1`.

## Main declarations

* Auxiliary square-root sandwich matrices (`eq:vars_G1+G2`, `eq:vars_S1+E1`, `eq:vars_S2+E2`):
  `splitCovG₁`, `splitCovG₂`, `splitCovS₁`, `splitCovE₁`, `splitCovS₂`, `splitCovE₂` with
  unfolding lemmas (`splitCovG₁_def`, `splitCovG₂_def`, `splitCovS₁_def`, `splitCovE₁_def`,
  `splitCovS₂_def`, `splitCovE₂_def`), `1 - w` reflection symmetry (`splitCovE₁_one_sub`),
  symmetry, and positive semidefiniteness lemmas (`posSemidef_splitCovE₁`, `posSemidef_splitCovE₂`).
* Positive semidefiniteness helpers for even symmetric powers: `posSemidef_transpose_mul_self`,
  `posSemidef_pow_two_of_isSymm`, `posSemidef_pow_four_of_isSymm`.
* Square-root sandwich expansions: `splitCovR₁_eq_Q₁_sqrt_mul`, `splitCovR₂_eq_Q₂_sqrt_mul`,
  `inv_splitCovSum_eq_Q₁_sqrt_mul_Q₂`, `inv_splitCovSum_eq_Q₂_sqrt_mul_Q₁`.

## Source correspondence

* `LI_Hao_EFISCIF.tex`:
  * Appendix A.1: `splitCovG₁`, `splitCovG₂`.
  * Appendix A.2: `splitCovS₁`,
    `splitCovE₁`, `posSemidef_splitCovE₁`.
  * Appendix A.4: `splitCovS₂`,
    `splitCovE₂`, `posSemidef_splitCovE₂`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open scoped MatrixOrder

namespace Papers.arxiv_2606_09505

open Matrix

/-! ### Square-Root Sandwich Matrices (`eq:vars_G1+G2`, `eq:vars_S1+E1`, `eq:vars_S2+E2`) -/

section SandwichDefinitions

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Symmetric square-root sandwich matrix `G₁(w) = √(Q₃⁻¹) Q₁ D₁ Q₁ √(Q₃⁻¹)` (`eq:vars_G1+G2`).
-/
def splitCovG₁ (P₁d P₁i P₂d P₂i : Matrix ι ι ℝ) (w : ℝ) : Matrix ι ι ℝ :=
  CFC.sqrt (splitCovQ₃ P₁d P₁i P₂d P₂i w)⁻¹ * splitCovQ₁ P₁d P₁i w *
    splitCovD₁ P₁d w * splitCovQ₁ P₁d P₁i w *
    CFC.sqrt (splitCovQ₃ P₁d P₁i P₂d P₂i w)⁻¹

/-- Symmetric square-root sandwich matrix `G₂(w) = √(Q₃⁻¹) Q₂ D₂ Q₂ √(Q₃⁻¹)` (`eq:vars_G1+G2`).
-/
def splitCovG₂ (P₁d P₁i P₂d P₂i : Matrix ι ι ℝ) (w : ℝ) : Matrix ι ι ℝ :=
  CFC.sqrt (splitCovQ₃ P₁d P₁i P₂d P₂i w)⁻¹ * splitCovQ₂ P₂d P₂i w *
    splitCovD₂ P₂d w * splitCovQ₂ P₂d P₂i w *
    CFC.sqrt (splitCovQ₃ P₁d P₁i P₂d P₂i w)⁻¹

/-- Rectangular square-root factor `S₁(w) = √(D₁) Q₁ √(Q₃⁻¹)` (`eq:vars_S1+E1`). -/
def splitCovS₁ (P₁d P₁i P₂d P₂i : Matrix ι ι ℝ) (w : ℝ) : Matrix ι ι ℝ :=
  CFC.sqrt (splitCovD₁ P₁d w) * splitCovQ₁ P₁d P₁i w *
    CFC.sqrt (splitCovQ₃ P₁d P₁i P₂d P₂i w)⁻¹

/-- Residual matrix `E₁(w) = I - √(D₁) Q₁ √(D₁)` (`eq:vars_S1+E1`). -/
def splitCovE₁ (P₁d P₁i : Matrix ι ι ℝ) (w : ℝ) : Matrix ι ι ℝ :=
  1 - CFC.sqrt (splitCovD₁ P₁d w) * splitCovQ₁ P₁d P₁i w * CFC.sqrt (splitCovD₁ P₁d w)

/-- Rectangular square-root factor `S₂(w) = √(D₂) Q₂ √(Q₃⁻¹)` (`eq:vars_S2+E2`). -/
def splitCovS₂ (P₁d P₁i P₂d P₂i : Matrix ι ι ℝ) (w : ℝ) : Matrix ι ι ℝ :=
  CFC.sqrt (splitCovD₂ P₂d w) * splitCovQ₂ P₂d P₂i w *
    CFC.sqrt (splitCovQ₃ P₁d P₁i P₂d P₂i w)⁻¹

/-- Residual matrix `E₂(w) = I - √(D₂) Q₂ √(D₂)` (`eq:vars_S2+E2`). -/
def splitCovE₂ (P₂d P₂i : Matrix ι ι ℝ) (w : ℝ) : Matrix ι ι ℝ :=
  1 - CFC.sqrt (splitCovD₂ P₂d w) * splitCovQ₂ P₂d P₂i w * CFC.sqrt (splitCovD₂ P₂d w)

/-- Unfolding lemma for `splitCovG₁`. -/
theorem splitCovG₁_def (P₁d P₁i P₂d P₂i : Matrix ι ι ℝ) (w : ℝ) :
    splitCovG₁ P₁d P₁i P₂d P₂i w =
      CFC.sqrt (splitCovQ₃ P₁d P₁i P₂d P₂i w)⁻¹ * splitCovQ₁ P₁d P₁i w *
        splitCovD₁ P₁d w * splitCovQ₁ P₁d P₁i w *
        CFC.sqrt (splitCovQ₃ P₁d P₁i P₂d P₂i w)⁻¹ :=
  rfl

/-- Unfolding lemma for `splitCovG₂`. -/
theorem splitCovG₂_def (P₁d P₁i P₂d P₂i : Matrix ι ι ℝ) (w : ℝ) :
    splitCovG₂ P₁d P₁i P₂d P₂i w =
      CFC.sqrt (splitCovQ₃ P₁d P₁i P₂d P₂i w)⁻¹ * splitCovQ₂ P₂d P₂i w *
        splitCovD₂ P₂d w * splitCovQ₂ P₂d P₂i w *
        CFC.sqrt (splitCovQ₃ P₁d P₁i P₂d P₂i w)⁻¹ :=
  rfl

/-- Unfolding lemma for `splitCovS₁`. -/
theorem splitCovS₁_def (P₁d P₁i P₂d P₂i : Matrix ι ι ℝ) (w : ℝ) :
    splitCovS₁ P₁d P₁i P₂d P₂i w =
      CFC.sqrt (splitCovD₁ P₁d w) * splitCovQ₁ P₁d P₁i w *
        CFC.sqrt (splitCovQ₃ P₁d P₁i P₂d P₂i w)⁻¹ :=
  rfl

/-- Unfolding lemma for `splitCovE₁`. -/
theorem splitCovE₁_def (P₁d P₁i : Matrix ι ι ℝ) (w : ℝ) :
    splitCovE₁ P₁d P₁i w =
      1 - CFC.sqrt (splitCovD₁ P₁d w) * splitCovQ₁ P₁d P₁i w * CFC.sqrt (splitCovD₁ P₁d w) :=
  rfl

/-- Unfolding lemma for `splitCovS₂`. -/
theorem splitCovS₂_def (P₁d P₁i P₂d P₂i : Matrix ι ι ℝ) (w : ℝ) :
    splitCovS₂ P₁d P₁i P₂d P₂i w =
      CFC.sqrt (splitCovD₂ P₂d w) * splitCovQ₂ P₂d P₂i w *
        CFC.sqrt (splitCovQ₃ P₁d P₁i P₂d P₂i w)⁻¹ :=
  rfl

/-- Unfolding lemma for `splitCovE₂`. -/
theorem splitCovE₂_def (P₂d P₂i : Matrix ι ι ℝ) (w : ℝ) :
    splitCovE₂ P₂d P₂i w =
      1 - CFC.sqrt (splitCovD₂ P₂d w) * splitCovQ₂ P₂d P₂i w * CFC.sqrt (splitCovD₂ P₂d w) :=
  rfl

theorem splitCovG₁_one_sub (P₁d P₁i P₂d P₂i : Matrix ι ι ℝ) (w : ℝ) :
    splitCovG₁ P₂d P₂i P₁d P₁i (1 - w) = splitCovG₂ P₁d P₁i P₂d P₂i w := by
  simp only [splitCovG₁_def, splitCovG₂_def, splitCovQ₁_one_sub, splitCovQ₃_one_sub,
    splitCovD₁_one_sub]

theorem splitCovG₂_one_sub (P₁d P₁i P₂d P₂i : Matrix ι ι ℝ) (w : ℝ) :
    splitCovG₂ P₂d P₂i P₁d P₁i (1 - w) = splitCovG₁ P₁d P₁i P₂d P₂i w := by
  simp only [splitCovG₁_def, splitCovG₂_def, splitCovQ₂_one_sub, splitCovQ₃_one_sub,
    splitCovD₂_one_sub]

theorem splitCovS₁_one_sub (P₁d P₁i P₂d P₂i : Matrix ι ι ℝ) (w : ℝ) :
    splitCovS₁ P₂d P₂i P₁d P₁i (1 - w) = splitCovS₂ P₁d P₁i P₂d P₂i w := by
  simp only [splitCovS₁_def, splitCovS₂_def, splitCovD₁_one_sub, splitCovQ₁_one_sub,
    splitCovQ₃_one_sub]

theorem splitCovE₁_one_sub (P₂d P₂i : Matrix ι ι ℝ) (w : ℝ) :
    splitCovE₁ P₂d P₂i (1 - w) = splitCovE₂ P₂d P₂i w := by
  simp only [splitCovE₁_def, splitCovE₂_def, splitCovD₁_one_sub, splitCovQ₁_one_sub]

end SandwichDefinitions

section PsdHelpers

lemma posSemidef_transpose_mul_self {ι : Type*} [Fintype ι] (A : Matrix ι ι ℝ) :
    (Aᵀ * A).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun x ↦ ?_
  · ext i j
    simp [Matrix.mul_apply, mul_comm]
  · rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
    exact Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (A.mulVec x i)

lemma posSemidef_pow_two_of_isSymm {ι : Type*} [Fintype ι] [DecidableEq ι] {A : Matrix ι ι ℝ}
    (hA : A.IsSymm) :
    (A ^ 2).PosSemidef := by
  have heq : A ^ 2 = Aᵀ * A := by
    rw [sq, hA.eq]
  rw [heq]
  exact posSemidef_transpose_mul_self A

lemma posSemidef_pow_four_of_isSymm {ι : Type*} [Fintype ι] [DecidableEq ι] {A : Matrix ι ι ℝ}
    (hA : A.IsSymm) :
    (A ^ 4).PosSemidef := by
  have h2 : (A ^ 2).IsSymm := by
    have ht : (A ^ 2)ᵀ = A ^ 2 := by
      rw [sq, Matrix.transpose_mul, hA.eq]
    ext i j
    exact congrFun (congrFun ht i) j
  have h4 : A ^ 4 = (A ^ 2) ^ 2 := by
    rw [← pow_mul]
  rw [h4]
  exact posSemidef_pow_two_of_isSymm h2

end PsdHelpers

section SandwichProperties

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem splitCovR₁_eq_Q₁_sqrt_mul {P₁d P₁i P₂d P₂i : Matrix ι ι ℝ} {w : ℝ}
    (h₁ : (splitCovPrimary P₁d P₁i w).PosDef)
    (h₂ : (splitCovSecondary P₂d P₂i w).PosDef) :
    splitCovR₁ P₁d P₁i P₂d P₂i w =
      splitCovQ₁ P₁d P₁i w * CFC.sqrt (splitCovQ₃ P₁d P₁i P₂d P₂i w)⁻¹ *
        CFC.sqrt (splitCovQ₃ P₁d P₁i P₂d P₂i w)⁻¹ * splitCovQ₁ P₁d P₁i w := by
  have hS_sq := CFC.sqrt_mul_sqrt_self (splitCovQ₃ P₁d P₁i P₂d P₂i w)⁻¹
    (posDef_splitCovQ₃ h₁ h₂).inv.posSemidef.nonneg
  set S := CFC.sqrt (splitCovQ₃ P₁d P₁i P₂d P₂i w)⁻¹
  rw [splitCovR₁_def]
  change splitCovQ₁ P₁d P₁i w * (splitCovQ₃ P₁d P₁i P₂d P₂i w)⁻¹ * splitCovQ₁ P₁d P₁i w =
    splitCovQ₁ P₁d P₁i w * S * S * splitCovQ₁ P₁d P₁i w
  rw [← hS_sq]
  simp only [Matrix.mul_assoc]

theorem splitCovR₂_eq_Q₂_sqrt_mul {P₁d P₁i P₂d P₂i : Matrix ι ι ℝ} {w : ℝ}
    (h₁ : (splitCovPrimary P₁d P₁i w).PosDef)
    (h₂ : (splitCovSecondary P₂d P₂i w).PosDef) :
    splitCovR₂ P₁d P₁i P₂d P₂i w =
      splitCovQ₂ P₂d P₂i w * CFC.sqrt (splitCovQ₃ P₁d P₁i P₂d P₂i w)⁻¹ *
        CFC.sqrt (splitCovQ₃ P₁d P₁i P₂d P₂i w)⁻¹ * splitCovQ₂ P₂d P₂i w := by
  have hS_sq := CFC.sqrt_mul_sqrt_self (splitCovQ₃ P₁d P₁i P₂d P₂i w)⁻¹
    (posDef_splitCovQ₃ h₁ h₂).inv.posSemidef.nonneg
  set S := CFC.sqrt (splitCovQ₃ P₁d P₁i P₂d P₂i w)⁻¹
  rw [splitCovR₂_def]
  change splitCovQ₂ P₂d P₂i w * (splitCovQ₃ P₁d P₁i P₂d P₂i w)⁻¹ * splitCovQ₂ P₂d P₂i w =
    splitCovQ₂ P₂d P₂i w * S * S * splitCovQ₂ P₂d P₂i w
  rw [← hS_sq]
  simp only [Matrix.mul_assoc]

theorem inv_splitCovSum_eq_Q₁_sqrt_mul_Q₂ {P₁d P₁i P₂d P₂i : Matrix ι ι ℝ} {w : ℝ}
    (h₁ : (splitCovPrimary P₁d P₁i w).PosDef)
    (h₂ : (splitCovSecondary P₂d P₂i w).PosDef) :
    (splitCovSum P₁d P₁i P₂d P₂i w)⁻¹ =
      splitCovQ₁ P₁d P₁i w * CFC.sqrt (splitCovQ₃ P₁d P₁i P₂d P₂i w)⁻¹ *
        CFC.sqrt (splitCovQ₃ P₁d P₁i P₂d P₂i w)⁻¹ * splitCovQ₂ P₂d P₂i w := by
  have hS_sq := CFC.sqrt_mul_sqrt_self (splitCovQ₃ P₁d P₁i P₂d P₂i w)⁻¹
    (posDef_splitCovQ₃ h₁ h₂).inv.posSemidef.nonneg
  set S := CFC.sqrt (splitCovQ₃ P₁d P₁i P₂d P₂i w)⁻¹
  rw [inv_splitCovSum_eq_Q₁_inv_Q₃_Q₂ h₁ h₂]
  change splitCovQ₁ P₁d P₁i w * (splitCovQ₃ P₁d P₁i P₂d P₂i w)⁻¹ * splitCovQ₂ P₂d P₂i w =
    splitCovQ₁ P₁d P₁i w * S * S * splitCovQ₂ P₂d P₂i w
  rw [← hS_sq]
  simp only [Matrix.mul_assoc]

theorem inv_splitCovSum_eq_Q₂_sqrt_mul_Q₁ {P₁d P₁i P₂d P₂i : Matrix ι ι ℝ} {w : ℝ}
    (h₁ : (splitCovPrimary P₁d P₁i w).PosDef)
    (h₂ : (splitCovSecondary P₂d P₂i w).PosDef) :
    (splitCovSum P₁d P₁i P₂d P₂i w)⁻¹ =
      splitCovQ₂ P₂d P₂i w * CFC.sqrt (splitCovQ₃ P₁d P₁i P₂d P₂i w)⁻¹ *
        CFC.sqrt (splitCovQ₃ P₁d P₁i P₂d P₂i w)⁻¹ * splitCovQ₁ P₁d P₁i w := by
  have hS_sq := CFC.sqrt_mul_sqrt_self (splitCovQ₃ P₁d P₁i P₂d P₂i w)⁻¹
    (posDef_splitCovQ₃ h₁ h₂).inv.posSemidef.nonneg
  set S := CFC.sqrt (splitCovQ₃ P₁d P₁i P₂d P₂i w)⁻¹
  rw [inv_splitCovSum_eq_Q₂_inv_Q₃_Q₁ h₁ h₂]
  change splitCovQ₂ P₂d P₂i w * (splitCovQ₃ P₁d P₁i P₂d P₂i w)⁻¹ * splitCovQ₁ P₁d P₁i w =
    splitCovQ₂ P₂d P₂i w * S * S * splitCovQ₁ P₁d P₁i w
  rw [← hS_sq]
  simp only [Matrix.mul_assoc]

/-- Symmetry of `splitCovG₁`. -/
theorem isSymm_splitCovG₁ {P₁d P₁i P₂d P₂i : Matrix ι ι ℝ} {w : ℝ}
    (h₁d : P₁d.IsSymm) (h₁i : P₁i.IsSymm) :
    (splitCovG₁ P₁d P₁i P₂d P₂i w).IsSymm := by
  have hS : (CFC.sqrt (splitCovQ₃ P₁d P₁i P₂d P₂i w)⁻¹)ᵀ =
      CFC.sqrt (splitCovQ₃ P₁d P₁i P₂d P₂i w)⁻¹ :=
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)).isHermitian.isSymm.eq
  have hQ₁ : (splitCovQ₁ P₁d P₁i w)ᵀ = splitCovQ₁ P₁d P₁i w :=
    ((isSymm_splitCovPrimary h₁d h₁i w).inv).eq
  have hD₁ : (splitCovD₁ P₁d w)ᵀ = splitCovD₁ P₁d w := (isSymm_splitCovD₁ h₁d w).eq
  have ht : (splitCovG₁ P₁d P₁i P₂d P₂i w)ᵀ = splitCovG₁ P₁d P₁i P₂d P₂i w := by
    rw [splitCovG₁_def]
    simp only [Matrix.transpose_mul, hS, hQ₁, hD₁, Matrix.mul_assoc]
  ext i j
  exact congrFun (congrFun ht i) j

/-- Symmetry of `splitCovG₂`. -/
theorem isSymm_splitCovG₂ {P₁d P₁i P₂d P₂i : Matrix ι ι ℝ} {w : ℝ}
    (h₂d : P₂d.IsSymm) (h₂i : P₂i.IsSymm) :
    (splitCovG₂ P₁d P₁i P₂d P₂i w).IsSymm := by
  rw [← splitCovG₁_one_sub]
  exact isSymm_splitCovG₁ h₂d h₂i

/-- Positive semidefiniteness of `splitCovG₁`. -/
theorem posSemidef_splitCovG₁ {P₁d P₁i P₂d P₂i : Matrix ι ι ℝ} {w : ℝ}
    (h₁d : P₁d.PosSemidef) (h₁i : P₁i.PosSemidef) (hw : 0 < w) :
    (splitCovG₁ P₁d P₁i P₂d P₂i w).PosSemidef := by
  have hS : (CFC.sqrt (splitCovQ₃ P₁d P₁i P₂d P₂i w)⁻¹)ᵀ =
      CFC.sqrt (splitCovQ₃ P₁d P₁i P₂d P₂i w)⁻¹ :=
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)).isHermitian.isSymm.eq
  have hQ₁ : (splitCovQ₁ P₁d P₁i w)ᵀ = splitCovQ₁ P₁d P₁i w :=
    ((isSymm_splitCovPrimary h₁d.isHermitian.isSymm h₁i.isHermitian.isSymm w).inv).eq
  have hD₁ : (splitCovD₁ P₁d w).PosSemidef := posSemidef_splitCovD₁ h₁d hw
  have heq : splitCovG₁ P₁d P₁i P₂d P₂i w =
      (splitCovQ₁ P₁d P₁i w * CFC.sqrt (splitCovQ₃ P₁d P₁i P₂d P₂i w)⁻¹)ᴴ *
        splitCovD₁ P₁d w *
        (splitCovQ₁ P₁d P₁i w * CFC.sqrt (splitCovQ₃ P₁d P₁i P₂d P₂i w)⁻¹) := by
    rw [splitCovG₁_def, Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_mul,
      hS, hQ₁]
    simp only [Matrix.mul_assoc]
  rw [heq]
  exact hD₁.conjTranspose_mul_mul_same _

/-- Positive semidefiniteness of `splitCovG₂`. -/
theorem posSemidef_splitCovG₂ {P₁d P₁i P₂d P₂i : Matrix ι ι ℝ} {w : ℝ}
    (h₂d : P₂d.PosSemidef) (h₂i : P₂i.PosSemidef) (hw : w < 1) :
    (splitCovG₂ P₁d P₁i P₂d P₂i w).PosSemidef := by
  rw [← splitCovG₁_one_sub]
  exact posSemidef_splitCovG₁ h₂d h₂i (sub_pos.mpr hw)

/-- Symmetry of `splitCovE₁`. -/
theorem isSymm_splitCovE₁ {P₁d P₁i : Matrix ι ι ℝ} {w : ℝ}
    (h₁d : P₁d.IsSymm) (h₁i : P₁i.IsSymm) :
    (splitCovE₁ P₁d P₁i w).IsSymm := by
  have hR : (CFC.sqrt (splitCovD₁ P₁d w))ᵀ = CFC.sqrt (splitCovD₁ P₁d w) :=
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)).isHermitian.isSymm.eq
  have hQ₁ : (splitCovQ₁ P₁d P₁i w)ᵀ = splitCovQ₁ P₁d P₁i w :=
    ((isSymm_splitCovPrimary h₁d h₁i w).inv).eq
  have ht : (splitCovE₁ P₁d P₁i w)ᵀ = splitCovE₁ P₁d P₁i w := by
    rw [splitCovE₁_def]
    simp only [Matrix.transpose_sub, Matrix.transpose_one, Matrix.transpose_mul,
      hR, hQ₁, Matrix.mul_assoc]
  ext i j
  exact congrFun (congrFun ht i) j

/-- Symmetry of `splitCovE₂`. -/
theorem isSymm_splitCovE₂ {P₂d P₂i : Matrix ι ι ℝ} {w : ℝ}
    (h₂d : P₂d.IsSymm) (h₂i : P₂i.IsSymm) :
    (splitCovE₂ P₂d P₂i w).IsSymm := by
  rw [← splitCovE₁_one_sub]
  exact isSymm_splitCovE₁ h₂d h₂i

/-- Positive semidefiniteness of `splitCovE₁` (`eq:vars_E1_pos`), proved via the algebraic
contraction identity `1 - Mᵀ M = (1 - Mᵀ M)ᵀ (1 - Mᵀ M) + Mᵀ (1 - M Mᵀ) M` for
`M = (√P₁)⁻¹ √D₁` without requiring `D₁` to be invertible. -/
theorem posSemidef_splitCovE₁ {P₁d P₁i : Matrix ι ι ℝ} {w : ℝ}
    (h₁d : P₁d.PosSemidef) (h₁i : P₁i.PosSemidef) (hw : 0 < w)
    (h₁ : (splitCovPrimary P₁d P₁i w).PosDef) :
    (splitCovE₁ P₁d P₁i w).PosSemidef := by
  have hS_sq : CFC.sqrt (splitCovPrimary P₁d P₁i w) * CFC.sqrt (splitCovPrimary P₁d P₁i w) =
      splitCovPrimary P₁d P₁i w := CFC.sqrt_mul_sqrt_self _ h₁.posSemidef.nonneg
  have hR_sq : CFC.sqrt (splitCovD₁ P₁d w) * CFC.sqrt (splitCovD₁ P₁d w) =
      splitCovD₁ P₁d w := CFC.sqrt_mul_sqrt_self _ (posSemidef_splitCovD₁ h₁d hw).nonneg
  set P₁ := splitCovPrimary P₁d P₁i w
  set S := CFC.sqrt P₁
  set R := CFC.sqrt (splitCovD₁ P₁d w)
  have hS_det : S.det ≠ 0 := fun h0 ↦ by
    have hpos : 0 < P₁.det := h₁.det_pos
    rw [← hS_sq, Matrix.det_mul, h0, mul_zero] at hpos
    exact lt_irrefl 0 hpos
  have huS : IsUnit S.det := hS_det.isUnit
  have hSt : Sᵀ = S :=
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg P₁)).isHermitian.isSymm.eq
  have hRt : Rᵀ = R :=
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg (splitCovD₁ P₁d w))).isHermitian.isSymm.eq
  have hS_inv_symm : (S⁻¹)ᵀ = S⁻¹ := by
    rw [Matrix.transpose_nonsing_inv, hSt]
  have hS_inv_sq : S⁻¹ * S⁻¹ = splitCovQ₁ P₁d P₁i w := by
    rw [splitCovQ₁_def]
    change S⁻¹ * S⁻¹ = P₁⁻¹
    rw [← hS_sq, Matrix.mul_inv_rev]
  set M : Matrix ι ι ℝ := S⁻¹ * R
  have hMtM : Mᵀ * M = R * splitCovQ₁ P₁d P₁i w * R := by
    calc Mᵀ * M
        = Rᵀ * ((S⁻¹)ᵀ * S⁻¹) * R := by
          simp only [M, Matrix.transpose_mul, Matrix.mul_assoc]
      _ = R * splitCovQ₁ P₁d P₁i w * R := by
          rw [hRt, hS_inv_symm, hS_inv_sq]
  have h1MMt : 1 - M * Mᵀ = S⁻¹ * P₁i * S⁻¹ := by
    have hMMt : M * Mᵀ = S⁻¹ * splitCovD₁ P₁d w * S⁻¹ := by
      calc M * Mᵀ
          = S⁻¹ * (R * Rᵀ) * S⁻¹ := by
            simp only [M, Matrix.transpose_mul, hS_inv_symm, Matrix.mul_assoc]
        _ = S⁻¹ * splitCovD₁ P₁d w * S⁻¹ := by
            rw [hRt, hR_sq]
    have hSinvP₁ : S⁻¹ * P₁ * S⁻¹ = 1 := by
      calc S⁻¹ * P₁ * S⁻¹
          = (S⁻¹ * S) * (S * S⁻¹) := by
            rw [← hS_sq]; simp only [Matrix.mul_assoc]
        _ = 1 := by
            rw [Matrix.nonsing_inv_mul S huS, Matrix.mul_nonsing_inv S huS, Matrix.mul_one]
    have hP₁_sub : P₁ - splitCovD₁ P₁d w = P₁i := by
      change splitCovPrimary P₁d P₁i w - splitCovD₁ P₁d w = P₁i
      rw [splitCovPrimary_eq_splitCovD₁_add, add_sub_cancel_left]
    calc 1 - M * Mᵀ
        = S⁻¹ * P₁ * S⁻¹ - S⁻¹ * splitCovD₁ P₁d w * S⁻¹ := by rw [hSinvP₁, hMMt]
      _ = S⁻¹ * (P₁ - splitCovD₁ P₁d w) * S⁻¹ := by noncomm_ring
      _ = S⁻¹ * P₁i * S⁻¹ := by rw [hP₁_sub]
  have h1MMt_psd : (1 - M * Mᵀ).PosSemidef := by
    rw [h1MMt]
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial, hS_inv_symm] using
      h₁i.conjTranspose_mul_mul_same S⁻¹
  have hid : 1 - Mᵀ * M = (1 - Mᵀ * M)ᵀ * (1 - Mᵀ * M) + Mᵀ * (1 - M * Mᵀ) * M := by
    have hsym : (1 - Mᵀ * M)ᵀ = 1 - Mᵀ * M := by
      simp only [Matrix.transpose_sub, Matrix.transpose_one, Matrix.transpose_mul,
        Matrix.transpose_transpose]
    rw [hsym]
    noncomm_ring
  rw [splitCovE₁_def]
  change (1 - R * splitCovQ₁ P₁d P₁i w * R).PosSemidef
  rw [← hMtM, hid]
  exact (posSemidef_transpose_mul_self _).add
    (by simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      h1MMt_psd.conjTranspose_mul_mul_same M)

/-- Positive semidefiniteness of `splitCovE₂` (`eq:vars_E2_pos`). -/
theorem posSemidef_splitCovE₂ {P₂d P₂i : Matrix ι ι ℝ} {w : ℝ}
    (h₂d : P₂d.PosSemidef) (h₂i : P₂i.PosSemidef) (hw : w < 1)
    (h₂ : (splitCovSecondary P₂d P₂i w).PosDef) :
    (splitCovE₂ P₂d P₂i w).PosSemidef := by
  rw [← splitCovE₁_one_sub]
  refine posSemidef_splitCovE₁ h₂d h₂i (sub_pos.mpr hw) ?_
  rwa [splitCovPrimary_one_sub]

end SandwichProperties

end Papers.arxiv_2606_09505
