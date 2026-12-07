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

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Papers.arxiv_2606_09505.ProblemSetup

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import TauCeti.Analysis.Matrix.Normed

/-!
# Variable Transformations and Curve Derivatives for $w$-Optimization

Formalization of Subsection 3.2 (`Variable transformation`, equations `\label{eq:var_simple}`,
and `\label{eq:vars_P3related}`) of Hao Li,
*"Guaranteed Fast Implementation of the Split Covariance Intersection Filter: Nested Newton Method
Thanks to the Fourth-Order Convexity of $w$-Optimization"*, `arXiv:2606.09505v1`.

## Main declarations

* Variable transformations: `splitCovD₁`, `splitCovD₂`, `splitCovQ₁`, `splitCovQ₂`, `splitCovQ₃`,
  `splitCovR₁`, `splitCovR₂` with unfolding lemmas (`splitCovD₁_def`, `splitCovD₂_def`,
  `splitCovQ₃_def`, `splitCovR₁_def`, `splitCovR₂_def`), `1 - w` reflection symmetry
  (`splitCovD₁_one_sub`, `splitCovD₂_one_sub`, `splitCovQ₁_one_sub`, `splitCovQ₂_one_sub`,
  `splitCovQ₃_one_sub`, `splitCovR₁_one_sub`, `splitCovR₂_one_sub`), symmetry, and positive
  (semi)definiteness lemmas.
* Inverse-sum identities (`eq:vars_P3related`): `inv_splitCovSum_eq_Q₁_inv_Q₃_Q₂`,
  `inv_splitCovSum_eq_Q₂_inv_Q₃_Q₁`, `inv_splitCovSum_eq_Q₁_sub_R₁`,
  `inv_splitCovSum_eq_Q₂_sub_R₂`, `one_sub_inv_splitCovSum_mul_D₁`,
  `one_sub_inv_splitCovSum_mul_D₂`.
* Higher-order smoothness and derivatives of `splitCovPrimary`, `splitCovSecondary`, and
  `splitCovSum` (`eq:P1+P2_difs`): `contDiffAt_splitCovPrimary`, `contDiffAt_splitCovSecondary`,
  `contDiffAt_splitCovSum`, `iteratedDeriv_splitCovPrimary`, `iteratedDeriv_splitCovSecondary`, and
  order `1..4` specializations.

## Source correspondence

* `LI_Hao_EFISCIF.tex` (Subsection 3.2):
  * `\label{eq:var_simple}`: `splitCovD₁`, `splitCovD₂`, symmetry, and positivity lemmas.
  * `\label{eq:P1+P2_difs}`: `iteratedDeriv_splitCovPrimary`, `iteratedDeriv_splitCovSecondary`,
    and order `1..4` specializations.
  * `\label{eq:vars_Q=Pinv}`: `splitCovQ₁`, `splitCovQ₂`, `splitCovQ₃`, `splitCovR₁`, `splitCovR₂`.
  * `\label{eq:vars_P3related}`: `inv_splitCovSum_eq_Q₁_inv_Q₃_Q₂`,
    `inv_splitCovSum_eq_Q₂_inv_Q₃_Q₁`, `inv_splitCovSum_eq_Q₁_sub_R₁`,
    `inv_splitCovSum_eq_Q₂_sub_R₂`, `one_sub_inv_splitCovSum_mul_D₁`,
    `one_sub_inv_splitCovSum_mul_D₂`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open scoped ContDiff Matrix.Norms.Operator

namespace Papers.arxiv_2606_09505

open Matrix

/-! ### Variable Transformations and Inverse-Sum Identities -/

section VariableTransformations

variable {ι : Type*}

/-- Scaled dependent covariance matrix `D₁(w) = w⁻¹ • P₁d`. -/
def splitCovD₁ (P₁d : Matrix ι ι ℝ) (w : ℝ) : Matrix ι ι ℝ :=
  w⁻¹ • P₁d

/-- Scaled dependent covariance matrix `D₂(w) = (1 - w)⁻¹ • P₂d`. -/
def splitCovD₂ (P₂d : Matrix ι ι ℝ) (w : ℝ) : Matrix ι ι ℝ :=
  (1 - w)⁻¹ • P₂d

/-- Unfolding lemma for `splitCovD₁`. -/
theorem splitCovD₁_def (P₁d : Matrix ι ι ℝ) (w : ℝ) :
    splitCovD₁ P₁d w = w⁻¹ • P₁d :=
  rfl

/-- Unfolding lemma for `splitCovD₂`. -/
theorem splitCovD₂_def (P₂d : Matrix ι ι ℝ) (w : ℝ) :
    splitCovD₂ P₂d w = (1 - w)⁻¹ • P₂d :=
  rfl

theorem splitCovD₁_one_sub (P₁d : Matrix ι ι ℝ) (w : ℝ) :
    splitCovD₁ P₁d (1 - w) = splitCovD₂ P₁d w :=
  rfl

theorem splitCovD₂_one_sub (P₂d : Matrix ι ι ℝ) (w : ℝ) :
    splitCovD₂ P₂d (1 - w) = splitCovD₁ P₂d w := by
  simp [splitCovD₂_def, splitCovD₁_def]

theorem splitCovPrimary_eq_splitCovD₁_add (P₁d P₁i : Matrix ι ι ℝ) (w : ℝ) :
    splitCovPrimary P₁d P₁i w = splitCovD₁ P₁d w + P₁i :=
  rfl

theorem splitCovSecondary_eq_splitCovD₂_add (P₂d P₂i : Matrix ι ι ℝ) (w : ℝ) :
    splitCovSecondary P₂d P₂i w = splitCovD₂ P₂d w + P₂i :=
  rfl

/-- Symmetry of `splitCovD₁ P₁d w`. -/
theorem isSymm_splitCovD₁ {P₁d : Matrix ι ι ℝ} (h₁d : P₁d.IsSymm) (w : ℝ) :
    (splitCovD₁ P₁d w).IsSymm :=
  h₁d.smul w⁻¹

/-- Symmetry of `splitCovD₂ P₂d w`. -/
theorem isSymm_splitCovD₂ {P₂d : Matrix ι ι ℝ} (h₂d : P₂d.IsSymm) (w : ℝ) :
    (splitCovD₂ P₂d w).IsSymm :=
  h₂d.smul (1 - w)⁻¹

/-- Positive semidefiniteness of `splitCovD₁ P₁d w` for `0 < w`. -/
theorem posSemidef_splitCovD₁ {P₁d : Matrix ι ι ℝ} (h₁d : P₁d.PosSemidef)
    {w : ℝ} (hw : 0 < w) :
    (splitCovD₁ P₁d w).PosSemidef :=
  h₁d.smul (inv_pos.mpr hw).le

/-- Positive semidefiniteness of `splitCovD₂ P₂d w` for `w < 1`. -/
theorem posSemidef_splitCovD₂ {P₂d : Matrix ι ι ℝ} (h₂d : P₂d.PosSemidef)
    {w : ℝ} (hw : w < 1) :
    (splitCovD₂ P₂d w).PosSemidef :=
  h₂d.smul (inv_pos.mpr (sub_pos.mpr hw)).le

/-- Difference `splitCovPrimary P₁d P₁i w - splitCovD₁ P₁d w = P₁i`. -/
theorem sub_splitCovD₁_eq {P₁d P₁i : Matrix ι ι ℝ} (w : ℝ) :
    splitCovPrimary P₁d P₁i w - splitCovD₁ P₁d w = P₁i := by
  rw [splitCovPrimary_eq_splitCovD₁_add]
  abel

/-- Difference `splitCovSecondary P₂d P₂i w - splitCovD₂ P₂d w = P₂i`. -/
theorem sub_splitCovD₂_eq {P₂d P₂i : Matrix ι ι ℝ} (w : ℝ) :
    splitCovSecondary P₂d P₂i w - splitCovD₂ P₂d w = P₂i := by
  rw [splitCovSecondary_eq_splitCovD₂_add]
  abel

variable [Fintype ι] [DecidableEq ι]

/-- Inverse primary covariance `Q₁(w) = P₁(w)⁻¹`. -/
def splitCovQ₁ (P₁d P₁i : Matrix ι ι ℝ) (w : ℝ) : Matrix ι ι ℝ :=
  (splitCovPrimary P₁d P₁i w)⁻¹

/-- Inverse secondary covariance `Q₂(w) = P₂(w)⁻¹`. -/
def splitCovQ₂ (P₂d P₂i : Matrix ι ι ℝ) (w : ℝ) : Matrix ι ι ℝ :=
  (splitCovSecondary P₂d P₂i w)⁻¹

/-- Sum of information matrices `Q₃(w) = Q₁(w) + Q₂(w)`. -/
def splitCovQ₃ (P₁d P₁i P₂d P₂i : Matrix ι ι ℝ) (w : ℝ) : Matrix ι ι ℝ :=
  splitCovQ₁ P₁d P₁i w + splitCovQ₂ P₂d P₂i w

/-- Auxiliary sandwich matrix `R₁(w) = Q₁(w) Q₃(w)⁻¹ Q₁(w)`. -/
def splitCovR₁ (P₁d P₁i P₂d P₂i : Matrix ι ι ℝ) (w : ℝ) : Matrix ι ι ℝ :=
  splitCovQ₁ P₁d P₁i w * (splitCovQ₃ P₁d P₁i P₂d P₂i w)⁻¹ * splitCovQ₁ P₁d P₁i w

/-- Auxiliary sandwich matrix `R₂(w) = Q₂(w) Q₃(w)⁻¹ Q₂(w)`. -/
def splitCovR₂ (P₁d P₁i P₂d P₂i : Matrix ι ι ℝ) (w : ℝ) : Matrix ι ι ℝ :=
  splitCovQ₂ P₂d P₂i w * (splitCovQ₃ P₁d P₁i P₂d P₂i w)⁻¹ * splitCovQ₂ P₂d P₂i w

/-- Unfolding lemma for `splitCovQ₁`. -/
theorem splitCovQ₁_def (P₁d P₁i : Matrix ι ι ℝ) (w : ℝ) :
    splitCovQ₁ P₁d P₁i w = (splitCovPrimary P₁d P₁i w)⁻¹ :=
  rfl

/-- Unfolding lemma for `splitCovQ₂`. -/
theorem splitCovQ₂_def (P₂d P₂i : Matrix ι ι ℝ) (w : ℝ) :
    splitCovQ₂ P₂d P₂i w = (splitCovSecondary P₂d P₂i w)⁻¹ :=
  rfl

/-- Unfolding lemma for `splitCovQ₃`. -/
theorem splitCovQ₃_def (P₁d P₁i P₂d P₂i : Matrix ι ι ℝ) (w : ℝ) :
    splitCovQ₃ P₁d P₁i P₂d P₂i w = splitCovQ₁ P₁d P₁i w + splitCovQ₂ P₂d P₂i w :=
  rfl

/-- Unfolding lemma for `splitCovR₁`. -/
theorem splitCovR₁_def (P₁d P₁i P₂d P₂i : Matrix ι ι ℝ) (w : ℝ) :
    splitCovR₁ P₁d P₁i P₂d P₂i w =
      splitCovQ₁ P₁d P₁i w * (splitCovQ₃ P₁d P₁i P₂d P₂i w)⁻¹ * splitCovQ₁ P₁d P₁i w :=
  rfl

/-- Unfolding lemma for `splitCovR₂`. -/
theorem splitCovR₂_def (P₁d P₁i P₂d P₂i : Matrix ι ι ℝ) (w : ℝ) :
    splitCovR₂ P₁d P₁i P₂d P₂i w =
      splitCovQ₂ P₂d P₂i w * (splitCovQ₃ P₁d P₁i P₂d P₂i w)⁻¹ * splitCovQ₂ P₂d P₂i w :=
  rfl

theorem splitCovQ₁_one_sub (P₁d P₁i : Matrix ι ι ℝ) (w : ℝ) :
    splitCovQ₁ P₁d P₁i (1 - w) = splitCovQ₂ P₁d P₁i w := by
  rw [splitCovQ₁_def, splitCovQ₂_def, splitCovPrimary_one_sub]

theorem splitCovQ₂_one_sub (P₂d P₂i : Matrix ι ι ℝ) (w : ℝ) :
    splitCovQ₂ P₂d P₂i (1 - w) = splitCovQ₁ P₂d P₂i w := by
  rw [splitCovQ₂_def, splitCovQ₁_def, splitCovSecondary_one_sub]

theorem splitCovQ₃_one_sub (P₁d P₁i P₂d P₂i : Matrix ι ι ℝ) (w : ℝ) :
    splitCovQ₃ P₁d P₁i P₂d P₂i (1 - w) = splitCovQ₃ P₂d P₂i P₁d P₁i w := by
  rw [splitCovQ₃_def, splitCovQ₃_def, splitCovQ₁_one_sub, splitCovQ₂_one_sub, add_comm]

theorem splitCovR₁_one_sub (P₁d P₁i P₂d P₂i : Matrix ι ι ℝ) (w : ℝ) :
    splitCovR₁ P₁d P₁i P₂d P₂i (1 - w) = splitCovR₂ P₂d P₂i P₁d P₁i w := by
  rw [splitCovR₁_def, splitCovR₂_def, splitCovQ₁_one_sub, splitCovQ₃_one_sub]

theorem splitCovR₂_one_sub (P₁d P₁i P₂d P₂i : Matrix ι ι ℝ) (w : ℝ) :
    splitCovR₂ P₁d P₁i P₂d P₂i (1 - w) = splitCovR₁ P₂d P₂i P₁d P₁i w := by
  rw [splitCovR₂_def, splitCovR₁_def, splitCovQ₂_one_sub, splitCovQ₃_one_sub]

theorem posDef_splitCovQ₁ {P₁d P₁i : Matrix ι ι ℝ} {w : ℝ}
    (h₁ : (splitCovPrimary P₁d P₁i w).PosDef) :
    (splitCovQ₁ P₁d P₁i w).PosDef :=
  h₁.inv

theorem posDef_splitCovQ₂ {P₂d P₂i : Matrix ι ι ℝ} {w : ℝ}
    (h₂ : (splitCovSecondary P₂d P₂i w).PosDef) :
    (splitCovQ₂ P₂d P₂i w).PosDef :=
  h₂.inv

theorem posDef_splitCovQ₃ {P₁d P₁i P₂d P₂i : Matrix ι ι ℝ} {w : ℝ}
    (h₁ : (splitCovPrimary P₁d P₁i w).PosDef)
    (h₂ : (splitCovSecondary P₂d P₂i w).PosDef) :
    (splitCovQ₃ P₁d P₁i P₂d P₂i w).PosDef :=
  h₁.inv.add h₂.inv

theorem posSemidef_splitCovR₁ {P₁d P₁i P₂d P₂i : Matrix ι ι ℝ} {w : ℝ}
    (h₁ : (splitCovPrimary P₁d P₁i w).PosDef)
    (h₂ : (splitCovSecondary P₂d P₂i w).PosDef) :
    (splitCovR₁ P₁d P₁i P₂d P₂i w).PosSemidef := by
  have hQ₁ := (posDef_splitCovQ₁ h₁).isHermitian
  have hinv := (posDef_splitCovQ₃ h₁ h₂).inv.posSemidef
  have h := hinv.conjTranspose_mul_mul_same (splitCovQ₁ P₁d P₁i w)
  rw [Matrix.conjTranspose_eq_transpose_of_trivial] at *
  rwa [show (splitCovQ₁ P₁d P₁i w)ᵀ = splitCovQ₁ P₁d P₁i w from hQ₁.isSymm.eq] at h

theorem posSemidef_splitCovR₂ {P₁d P₁i P₂d P₂i : Matrix ι ι ℝ} {w : ℝ}
    (h₁ : (splitCovPrimary P₁d P₁i w).PosDef)
    (h₂ : (splitCovSecondary P₂d P₂i w).PosDef) :
    (splitCovR₂ P₁d P₁i P₂d P₂i w).PosSemidef := by
  have hQ₂ := (posDef_splitCovQ₂ h₂).isHermitian
  have hinv := (posDef_splitCovQ₃ h₁ h₂).inv.posSemidef
  have h := hinv.conjTranspose_mul_mul_same (splitCovQ₂ P₂d P₂i w)
  rw [Matrix.conjTranspose_eq_transpose_of_trivial] at *
  rwa [show (splitCovQ₂ P₂d P₂i w)ᵀ = splitCovQ₂ P₂d P₂i w from hQ₂.isSymm.eq] at h

/-- Inverse-sum formula `P₃⁻¹ = Q₁ Q₃⁻¹ Q₂`. -/
theorem inv_splitCovSum_eq_Q₁_inv_Q₃_Q₂ {P₁d P₁i P₂d P₂i : Matrix ι ι ℝ} {w : ℝ}
    (h₁ : (splitCovPrimary P₁d P₁i w).PosDef)
    (h₂ : (splitCovSecondary P₂d P₂i w).PosDef) :
    (splitCovSum P₁d P₁i P₂d P₂i w)⁻¹ =
      splitCovQ₁ P₁d P₁i w * (splitCovQ₃ P₁d P₁i P₂d P₂i w)⁻¹ * splitCovQ₂ P₂d P₂i w := by
  let P₁ := splitCovPrimary P₁d P₁i w
  let P₂ := splitCovSecondary P₂d P₂i w
  let Q₁ := splitCovQ₁ P₁d P₁i w
  let Q₂ := splitCovQ₂ P₂d P₂i w
  let Q₃ := splitCovQ₃ P₁d P₁i P₂d P₂i w
  have hu₁ : IsUnit P₁.det := h₁.det_pos.ne'.isUnit
  have hu₂ : IsUnit P₂.det := h₂.det_pos.ne'.isUnit
  have hu₃ : IsUnit Q₃.det := (posDef_splitCovQ₃ h₁ h₂).det_pos.ne'.isUnit
  have hPQ₁ : P₁ * Q₁ = 1 := Matrix.mul_nonsing_inv P₁ hu₁
  have hPQ₂ : P₂ * Q₂ = 1 := Matrix.mul_nonsing_inv P₂ hu₂
  refine Matrix.inv_eq_right_inv ?_
  calc (P₁ + P₂) * (Q₁ * Q₃⁻¹ * Q₂)
      = (P₁ * Q₁ + P₂ * Q₁) * Q₃⁻¹ * Q₂ := by simp only [Matrix.add_mul, Matrix.mul_assoc]
    _ = (P₂ * Q₂ + P₂ * Q₁) * Q₃⁻¹ * Q₂ := by rw [hPQ₁, ← hPQ₂]
    _ = P₂ * (Q₁ + Q₂) * Q₃⁻¹ * Q₂ := by rw [← Matrix.mul_add, add_comm Q₂ Q₁]
    _ = P₂ * (Q₃ * Q₃⁻¹) * Q₂ := by
          change P₂ * Q₃ * Q₃⁻¹ * Q₂ = P₂ * (Q₃ * Q₃⁻¹) * Q₂
          rw [Matrix.mul_assoc P₂ Q₃ Q₃⁻¹]
    _ = P₂ * Q₂ := by rw [Matrix.mul_nonsing_inv Q₃ hu₃, Matrix.mul_one]
    _ = 1 := hPQ₂

/-- Inverse-sum formula `P₃⁻¹ = Q₂ Q₃⁻¹ Q₁`. -/
theorem inv_splitCovSum_eq_Q₂_inv_Q₃_Q₁ {P₁d P₁i P₂d P₂i : Matrix ι ι ℝ} {w : ℝ}
    (h₁ : (splitCovPrimary P₁d P₁i w).PosDef)
    (h₂ : (splitCovSecondary P₂d P₂i w).PosDef) :
    (splitCovSum P₁d P₁i P₂d P₂i w)⁻¹ =
      splitCovQ₂ P₂d P₂i w * (splitCovQ₃ P₁d P₁i P₂d P₂i w)⁻¹ * splitCovQ₁ P₁d P₁i w := by
  let P₁ := splitCovPrimary P₁d P₁i w
  let P₂ := splitCovSecondary P₂d P₂i w
  let Q₁ := splitCovQ₁ P₁d P₁i w
  let Q₂ := splitCovQ₂ P₂d P₂i w
  let Q₃ := splitCovQ₃ P₁d P₁i P₂d P₂i w
  have hu₁ : IsUnit P₁.det := h₁.det_pos.ne'.isUnit
  have hu₂ : IsUnit P₂.det := h₂.det_pos.ne'.isUnit
  have hu₃ : IsUnit Q₃.det := (posDef_splitCovQ₃ h₁ h₂).det_pos.ne'.isUnit
  have hPQ₁ : P₁ * Q₁ = 1 := Matrix.mul_nonsing_inv P₁ hu₁
  have hPQ₂ : P₂ * Q₂ = 1 := Matrix.mul_nonsing_inv P₂ hu₂
  refine Matrix.inv_eq_right_inv ?_
  calc (P₁ + P₂) * (Q₂ * Q₃⁻¹ * Q₁)
      = (P₁ * Q₂ + P₂ * Q₂) * Q₃⁻¹ * Q₁ := by simp only [Matrix.add_mul, Matrix.mul_assoc]
    _ = (P₁ * Q₂ + P₁ * Q₁) * Q₃⁻¹ * Q₁ := by rw [hPQ₂, ← hPQ₁]
    _ = P₁ * (Q₁ + Q₂) * Q₃⁻¹ * Q₁ := by rw [← Matrix.mul_add, add_comm Q₂ Q₁]
    _ = P₁ * (Q₃ * Q₃⁻¹) * Q₁ := by
          change P₁ * Q₃ * Q₃⁻¹ * Q₁ = P₁ * (Q₃ * Q₃⁻¹) * Q₁
          rw [Matrix.mul_assoc P₁ Q₃ Q₃⁻¹]
    _ = P₁ * Q₁ := by rw [Matrix.mul_nonsing_inv Q₃ hu₃, Matrix.mul_one]
    _ = 1 := hPQ₁

/-- Difference formula `P₃⁻¹ = Q₁ - R₁`. -/
theorem inv_splitCovSum_eq_Q₁_sub_R₁ {P₁d P₁i P₂d P₂i : Matrix ι ι ℝ} {w : ℝ}
    (h₁ : (splitCovPrimary P₁d P₁i w).PosDef)
    (h₂ : (splitCovSecondary P₂d P₂i w).PosDef) :
    (splitCovSum P₁d P₁i P₂d P₂i w)⁻¹ =
      splitCovQ₁ P₁d P₁i w - splitCovR₁ P₁d P₁i P₂d P₂i w := by
  let Q₁ := splitCovQ₁ P₁d P₁i w
  let Q₂ := splitCovQ₂ P₂d P₂i w
  let Q₃ := splitCovQ₃ P₁d P₁i P₂d P₂i w
  have hu₃ : IsUnit Q₃.det := (posDef_splitCovQ₃ h₁ h₂).det_pos.ne'.isUnit
  have hQ₂ : Q₂ = Q₃ - Q₁ := by simp only [Q₃, splitCovQ₃_def]; abel
  rw [inv_splitCovSum_eq_Q₁_inv_Q₃_Q₂ h₁ h₂, splitCovR₁_def]
  change Q₁ * Q₃⁻¹ * Q₂ = Q₁ - Q₁ * Q₃⁻¹ * Q₁
  calc Q₁ * Q₃⁻¹ * Q₂
      = Q₁ * Q₃⁻¹ * (Q₃ - Q₁) := by rw [hQ₂]
    _ = Q₁ * (Q₃⁻¹ * Q₃) - Q₁ * Q₃⁻¹ * Q₁ := by
          rw [Matrix.mul_sub, Matrix.mul_assoc Q₁ Q₃⁻¹ Q₃]
    _ = Q₁ - Q₁ * Q₃⁻¹ * Q₁ := by rw [Matrix.nonsing_inv_mul Q₃ hu₃, Matrix.mul_one]

/-- Difference formula `P₃⁻¹ = Q₂ - R₂`. -/
theorem inv_splitCovSum_eq_Q₂_sub_R₂ {P₁d P₁i P₂d P₂i : Matrix ι ι ℝ} {w : ℝ}
    (h₁ : (splitCovPrimary P₁d P₁i w).PosDef)
    (h₂ : (splitCovSecondary P₂d P₂i w).PosDef) :
    (splitCovSum P₁d P₁i P₂d P₂i w)⁻¹ =
      splitCovQ₂ P₂d P₂i w - splitCovR₂ P₁d P₁i P₂d P₂i w := by
  let Q₁ := splitCovQ₁ P₁d P₁i w
  let Q₂ := splitCovQ₂ P₂d P₂i w
  let Q₃ := splitCovQ₃ P₁d P₁i P₂d P₂i w
  have hu₃ : IsUnit Q₃.det := (posDef_splitCovQ₃ h₁ h₂).det_pos.ne'.isUnit
  have hQ₁ : Q₁ = Q₃ - Q₂ := by simp only [Q₃, splitCovQ₃_def]; abel
  rw [inv_splitCovSum_eq_Q₂_inv_Q₃_Q₁ h₁ h₂, splitCovR₂_def]
  change Q₂ * Q₃⁻¹ * Q₁ = Q₂ - Q₂ * Q₃⁻¹ * Q₂
  calc Q₂ * Q₃⁻¹ * Q₁
      = Q₂ * Q₃⁻¹ * (Q₃ - Q₂) := by rw [hQ₁]
    _ = Q₂ * (Q₃⁻¹ * Q₃) - Q₂ * Q₃⁻¹ * Q₂ := by
          rw [Matrix.mul_sub, Matrix.mul_assoc Q₂ Q₃⁻¹ Q₃]
    _ = Q₂ - Q₂ * Q₃⁻¹ * Q₂ := by rw [Matrix.nonsing_inv_mul Q₃ hu₃, Matrix.mul_one]

/-- Identity `I - P₃⁻¹ D₁ = I - Q₁ D₁ + R₁ D₁`. -/
theorem one_sub_inv_splitCovSum_mul_D₁ {P₁d P₁i P₂d P₂i : Matrix ι ι ℝ} {w : ℝ}
    (h₁ : (splitCovPrimary P₁d P₁i w).PosDef)
    (h₂ : (splitCovSecondary P₂d P₂i w).PosDef) :
    1 - (splitCovSum P₁d P₁i P₂d P₂i w)⁻¹ * splitCovD₁ P₁d w =
      (1 - splitCovQ₁ P₁d P₁i w * splitCovD₁ P₁d w) +
        splitCovR₁ P₁d P₁i P₂d P₂i w * splitCovD₁ P₁d w := by
  rw [inv_splitCovSum_eq_Q₁_sub_R₁ h₁ h₂, Matrix.sub_mul]
  abel

/-- Identity `I - P₃⁻¹ D₂ = I - Q₂ D₂ + R₂ D₂`. -/
theorem one_sub_inv_splitCovSum_mul_D₂ {P₁d P₁i P₂d P₂i : Matrix ι ι ℝ} {w : ℝ}
    (h₁ : (splitCovPrimary P₁d P₁i w).PosDef)
    (h₂ : (splitCovSecondary P₂d P₂i w).PosDef) :
    1 - (splitCovSum P₁d P₁i P₂d P₂i w)⁻¹ * splitCovD₂ P₂d w =
      (1 - splitCovQ₂ P₂d P₂i w * splitCovD₂ P₂d w) +
        splitCovR₂ P₁d P₁i P₂d P₂i w * splitCovD₂ P₂d w := by
  rw [inv_splitCovSum_eq_Q₂_sub_R₂ h₁ h₂, Matrix.sub_mul]
  abel

end VariableTransformations

/-! ### Higher-Order Derivatives of `splitCovPrimary` and `splitCovSecondary` -/

section MatrixCurveDerivatives

private lemma iteratedDeriv_inv_eq {k : ℕ} {w : ℝ} (hw : w ≠ 0) :
    iteratedDeriv k (fun t : ℝ ↦ t⁻¹) w =
      (-1 : ℝ) ^ k * (k.factorial : ℝ) / w ^ (k + 1) := by
  induction k generalizing w with
  | zero => simp
  | succ k ih =>
    have hev : iteratedDeriv k (fun t : ℝ ↦ t⁻¹) =ᶠ[nhds w]
        fun t : ℝ ↦ (-1 : ℝ) ^ k * (k.factorial : ℝ) / t ^ (k + 1) :=
      Filter.eventuallyEq_of_mem (isOpen_ne.mem_nhds hw) fun t ht ↦ ih ht
    have hpow : HasDerivAt (fun t : ℝ ↦ t ^ (k + 1)) (((k + 1 : ℕ) : ℝ) * w ^ k) w := by
      simpa using hasDerivAt_pow (k + 1) w
    have hinv : HasDerivAt (fun t : ℝ ↦ (t ^ (k + 1))⁻¹)
        (-(((k + 1 : ℕ) : ℝ) * w ^ k) / (w ^ (k + 1)) ^ 2) w :=
      hpow.inv (pow_ne_zero (k + 1) hw)
    have hmul : HasDerivAt (fun t : ℝ ↦ (-1 : ℝ) ^ k * (k.factorial : ℝ) / t ^ (k + 1))
        (((-1 : ℝ) ^ k * (k.factorial : ℝ)) *
          (-(((k + 1 : ℕ) : ℝ) * w ^ k) / (w ^ (k + 1)) ^ 2)) w := by
      simpa only [div_eq_mul_inv] using hinv.const_mul ((-1 : ℝ) ^ k * (k.factorial : ℝ))
    rw [iteratedDeriv_succ, hev.deriv_eq, hmul.deriv, pow_succ (-1 : ℝ) k,
      Nat.factorial_succ, Nat.cast_mul]
    have hwk : w ^ k ≠ 0 := pow_ne_zero k hw
    have hsq : (w ^ (k + 1)) ^ 2 = w ^ (k + 2) * w ^ k := by
      rw [sq, pow_succ w (k + 1), pow_succ w k]
      ring
    rw [show k + 1 + 1 = k + 2 from rfl, hsq]
    field_simp [hw, hwk, pow_ne_zero (k + 2) hw]

variable {ι : Type*} [Fintype ι]

/-- Smoothness (`ContDiffAt ℝ n`) of `splitCovPrimary P₁d P₁i` away from `w = 0`. -/
theorem contDiffAt_splitCovPrimary {n : ℕ∞ω} (P₁d P₁i : Matrix ι ι ℝ)
    {w : ℝ} (hw : w ≠ 0) :
    ContDiffAt ℝ n (splitCovPrimary P₁d P₁i) w := by
  have hfn : splitCovPrimary P₁d P₁i = fun t : ℝ ↦ t⁻¹ • P₁d + P₁i := rfl
  rw [hfn]
  exact ((contDiffAt_inv ℝ hw).smul contDiffAt_const).add contDiffAt_const

/-- Smoothness (`ContDiffAt ℝ n`) of `splitCovSecondary P₂d P₂i` away from `w = 1`. -/
theorem contDiffAt_splitCovSecondary {n : ℕ∞ω} (P₂d P₂i : Matrix ι ι ℝ)
    {w : ℝ} (hw : w ≠ 1) :
    ContDiffAt ℝ n (splitCovSecondary P₂d P₂i) w := by
  have hsub : 1 - w ≠ 0 := sub_ne_zero.mpr hw.symm
  have hcomp : splitCovSecondary P₂d P₂i = fun t ↦ splitCovPrimary P₂d P₂i (1 - t) := by
    ext t i j; rfl
  rw [hcomp]
  exact (contDiffAt_splitCovPrimary P₂d P₂i hsub).comp w (contDiffAt_const.sub contDiffAt_id)

/-- Smoothness (`ContDiffAt ℝ n`) of `splitCovSum P₁d P₁i P₂d P₂i` on `(0, 1)`. -/
theorem contDiffAt_splitCovSum {n : ℕ∞ω} (P₁d P₁i P₂d P₂i : Matrix ι ι ℝ)
    {w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) 1) :
    ContDiffAt ℝ n (splitCovSum P₁d P₁i P₂d P₂i) w :=
  (contDiffAt_splitCovPrimary P₁d P₁i hw.1.ne').add
    (contDiffAt_splitCovSecondary P₂d P₂i hw.2.ne)

/-- General iterated derivative formula `d^k P₁ / dw^k = (k! / (-w)^k) • D₁(w)` for `k ≥ 1`. -/
theorem iteratedDeriv_splitCovPrimary (P₁d P₁i : Matrix ι ι ℝ) {k : ℕ} (hk : 1 ≤ k)
    {w : ℝ} (hw : w ≠ 0) :
    iteratedDeriv k (splitCovPrimary P₁d P₁i) w =
      ((k.factorial : ℝ) / (-w) ^ k) • splitCovD₁ P₁d w := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  have hfn : splitCovPrimary P₁d P₁i = (fun t : ℝ ↦ t⁻¹ • P₁d) + (fun _ : ℝ ↦ P₁i) := rfl
  have hc₁ : ContDiffAt ℝ (m + 1) (fun t : ℝ ↦ t⁻¹ • P₁d) w :=
    (contDiffAt_inv ℝ hw).smul contDiffAt_const
  have hc₂ : ContDiffAt ℝ (m + 1) (fun _ : ℝ ↦ P₁i) w := contDiffAt_const
  have h0 : iteratedDeriv m (fun _ : ℝ ↦ (0 : Matrix ι ι ℝ)) w = 0 := by
    change iteratedDeriv m (0 : ℝ → Matrix ι ι ℝ) w = 0
    rw [iteratedDeriv_const_zero]
  rw [show m.succ = m + 1 from rfl, hfn, iteratedDeriv_add hc₁ hc₂,
    iteratedDeriv_succ' (f := fun _ : ℝ ↦ P₁i), deriv_const', h0, add_zero,
    iteratedDeriv_smul_const (contDiffAt_inv ℝ hw) P₁d,
    iteratedDeriv_inv_eq hw, splitCovD₁_def, smul_smul]
  congr 1
  rw [neg_pow w (m + 1), pow_succ w (m + 1)]
  field_simp [hw, pow_ne_zero (m + 1) hw]
  rw [← pow_mul, mul_comm, pow_mul]; norm_num

/-- General iterated derivative formula `d^k P₂ / dw^k = (k! / (1 - w)^k) • D₂(w)` for
`k ≥ 1`. -/
theorem iteratedDeriv_splitCovSecondary (P₂d P₂i : Matrix ι ι ℝ) {k : ℕ} (hk : 1 ≤ k)
    {w : ℝ} (hw : w ≠ 1) :
    iteratedDeriv k (splitCovSecondary P₂d P₂i) w =
      ((k.factorial : ℝ) / (1 - w) ^ k) • splitCovD₂ P₂d w := by
  have hsub : 1 - w ≠ 0 := sub_ne_zero.mpr hw.symm
  have hcomp : splitCovSecondary P₂d P₂i = fun t ↦ splitCovPrimary P₂d P₂i (1 - t) := by
    ext t i j; rfl
  rw [hcomp, iteratedDeriv_comp_const_sub]
  dsimp only
  rw [iteratedDeriv_splitCovPrimary P₂d P₂i hk hsub, splitCovD₁_one_sub, smul_smul]
  congr 1
  rw [neg_pow (1 - w) k]
  field_simp [hsub, pow_ne_zero k hsub]

omit [Fintype ι] in
/-- First derivative of `splitCovPrimary P₁d P₁i` at `w ≠ 0`. -/
theorem deriv_splitCovPrimary {ι : Type*} [Finite ι] (P₁d P₁i : Matrix ι ι ℝ)
    {w : ℝ} (hw : w ≠ 0) :
    deriv (splitCovPrimary P₁d P₁i) w = (-w)⁻¹ • splitCovD₁ P₁d w := by
  cases nonempty_fintype ι
  have h1 : deriv (splitCovPrimary P₁d P₁i) w = iteratedDeriv 1 (splitCovPrimary P₁d P₁i) w := by
    rw [iteratedDeriv_one]; congr
  rw [h1, iteratedDeriv_splitCovPrimary P₁d P₁i (k := 1) le_rfl hw]
  norm_num

/-- Second derivative of `splitCovPrimary P₁d P₁i` at `w ≠ 0`. -/
theorem iteratedDeriv_two_splitCovPrimary (P₁d P₁i : Matrix ι ι ℝ) {w : ℝ} (hw : w ≠ 0) :
    iteratedDeriv 2 (splitCovPrimary P₁d P₁i) w = (2 / (-w) ^ 2) • splitCovD₁ P₁d w := by
  rw [iteratedDeriv_splitCovPrimary P₁d P₁i (k := 2) (by decide) hw]
  norm_num

/-- Third derivative of `splitCovPrimary P₁d P₁i` at `w ≠ 0`. -/
theorem iteratedDeriv_three_splitCovPrimary (P₁d P₁i : Matrix ι ι ℝ) {w : ℝ} (hw : w ≠ 0) :
    iteratedDeriv 3 (splitCovPrimary P₁d P₁i) w = (6 / (-w) ^ 3) • splitCovD₁ P₁d w := by
  rw [iteratedDeriv_splitCovPrimary P₁d P₁i (k := 3) (by decide) hw]
  norm_num

/-- Fourth derivative of `splitCovPrimary P₁d P₁i` at `w ≠ 0`. -/
theorem iteratedDeriv_four_splitCovPrimary (P₁d P₁i : Matrix ι ι ℝ) {w : ℝ} (hw : w ≠ 0) :
    iteratedDeriv 4 (splitCovPrimary P₁d P₁i) w = (24 / (-w) ^ 4) • splitCovD₁ P₁d w := by
  rw [iteratedDeriv_splitCovPrimary P₁d P₁i (k := 4) (by decide) hw]
  norm_num

omit [Fintype ι] in
/-- First derivative of `splitCovSecondary P₂d P₂i` at `w ≠ 1`. -/
theorem deriv_splitCovSecondary {ι : Type*} [Finite ι] (P₂d P₂i : Matrix ι ι ℝ)
    {w : ℝ} (hw : w ≠ 1) :
    deriv (splitCovSecondary P₂d P₂i) w = (1 - w)⁻¹ • splitCovD₂ P₂d w := by
  cases nonempty_fintype ι
  have h1 : deriv (splitCovSecondary P₂d P₂i) w =
      iteratedDeriv 1 (splitCovSecondary P₂d P₂i) w := by
    rw [iteratedDeriv_one]; congr
  rw [h1, iteratedDeriv_splitCovSecondary P₂d P₂i (k := 1) le_rfl hw]
  norm_num

/-- Second derivative of `splitCovSecondary P₂d P₂i` at `w ≠ 1`. -/
theorem iteratedDeriv_two_splitCovSecondary (P₂d P₂i : Matrix ι ι ℝ) {w : ℝ} (hw : w ≠ 1) :
    iteratedDeriv 2 (splitCovSecondary P₂d P₂i) w = (2 / (1 - w) ^ 2) • splitCovD₂ P₂d w := by
  rw [iteratedDeriv_splitCovSecondary P₂d P₂i (k := 2) (by decide) hw]
  norm_num

/-- Third derivative of `splitCovSecondary P₂d P₂i` at `w ≠ 1`. -/
theorem iteratedDeriv_three_splitCovSecondary (P₂d P₂i : Matrix ι ι ℝ) {w : ℝ} (hw : w ≠ 1) :
    iteratedDeriv 3 (splitCovSecondary P₂d P₂i) w = (6 / (1 - w) ^ 3) • splitCovD₂ P₂d w := by
  rw [iteratedDeriv_splitCovSecondary P₂d P₂i (k := 3) (by decide) hw]
  norm_num

/-- Fourth derivative of `splitCovSecondary P₂d P₂i` at `w ≠ 1`. -/
theorem iteratedDeriv_four_splitCovSecondary (P₂d P₂i : Matrix ι ι ℝ) {w : ℝ} (hw : w ≠ 1) :
    iteratedDeriv 4 (splitCovSecondary P₂d P₂i) w = (24 / (1 - w) ^ 4) • splitCovD₂ P₂d w := by
  rw [iteratedDeriv_splitCovSecondary P₂d P₂i (k := 4) (by decide) hw]
  norm_num

end MatrixCurveDerivatives

end Papers.arxiv_2606_09505
