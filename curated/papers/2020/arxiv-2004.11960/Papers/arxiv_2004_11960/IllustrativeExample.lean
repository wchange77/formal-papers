module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arnab Das, Ian Briggs, Ganesh
   Gopalakrishnan, Pavel Panchekha, Sriram Krishnamoorthy, "An Abstraction-guided Approach to
   Scalable and Rigorous Floating-Point Error Analysis", arXiv:2004.11960 (v1),
   https://arxiv.org/abs/2004.11960. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.FloatingPoint.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Basic.Real.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Illustrative AST Example and Node Abstraction Trade-offs

This module formalizes Section 3 and Figure 2
(`figs/ast-abstraction.pdf`) of `arXiv:2004.11960v1`, analyzing the straight-line program

`v₁ = x + y`, `v₂ = v₁ * x`, `v₃ = v₂ + z`, `S = v₃ * 3.5`:

1. **Exact and floating-point AST evaluation**: definitions of exact intermediate nodes
   `exampleV1`, `exampleV2`, `exampleV3`, `exampleS` and their rounded counterparts under
   input errors `(e_x, e_y, e_z)` and local rounding perturbations `(δ₁, δ₂, δ₃, δ₄)`.
2. **Local, propagated, and total error decompositions (Equations `(2)`–`(5)`)**:
   exact algebraic identities expressing `ℰ^{tr}(v₁)`, `ℰ^{tr}(v₂)`, and `ℰ^{tr}(S | v₂)` in
   terms of local errors `ℰ^{lr}` and partial derivatives, with explicit `O(u²)` remainder bounds.
3. **Abstraction of `v₂` vs. `v₁`**:
   - Abstracting the single-fanout node `v₂` into a fresh variable `FV₂` preserves exactness of
     the sensitivity `∂S/∂v₂ = 3.5` and yields a sound upper bound.
   - Abstracting `v₁` loses correlation across the reconvergent paths for `x` merging at `v₂`,
     strictly inflating the error bound when `y = -2 * x` and `x ≠ 0, e_x ≠ 0`.

## Main declarations

- `Papers.arxiv_2004_11960.exampleV1`, `Papers.arxiv_2004_11960.exampleV2`,
  `Papers.arxiv_2004_11960.exampleV3`, `Papers.arxiv_2004_11960.exampleS`.
- `Papers.arxiv_2004_11960.exampleV1_unroll_eq`: Equation `(3)`.
- `Papers.arxiv_2004_11960.exampleV2_internal_error_eq`: Equation `(2)`.
- `Papers.arxiv_2004_11960.exampleV2_error_full_eq`: Equation `(4)`.
- `Papers.arxiv_2004_11960.exampleV2_total_error_expr_eq`: Equation `(5)`.
- `Papers.arxiv_2004_11960.example_abstract_v2_sound`: soundness of abstracting `v₂` to `FV₂`.
- `Papers.arxiv_2004_11960.example_abstract_v1_correlation_loss`: strict correlation loss when
  abstracting `v₁` at `y = -2 * x`.

## Source correspondence

- `illustrative-example.tex`:
  - Lines 42–48, Figure 2: `exampleV1`, `exampleV2`,
    `exampleV3`, `exampleS`, `exampleV1Rounded`, `exampleV2Rounded`, `exampleV3Rounded`,
    `exampleSRounded`.
  - Lines 61–75, Equation `(2)`: `exampleV2_internal_error_eq`.
  - Lines 86–97, Equation `(3)`: `exampleV1_unroll_eq`.
  - Lines 108–113, Equation `(4)`: `exampleV2_error_full_eq`,
    `exampleV2_error_full_rem_bound`.
  - Lines 115–139, Equation `(5)`:
    `exampleV2_total_error_expr_eq`.
  - Lines 175–207: `example_abstract_v2_sound`, `example_abstract_v1_correlation_loss`.
-/

public section

namespace Papers.arxiv_2004_11960

open FloatingPoint

/-! ### Exact and Rounded AST Nodes for `S = (x * (x + y) + z) * 3.5` -/

section AstNodes

/-- First node `v₁ = x + y` (`illustrative-example.tex:45`). -/
def exampleV1 (x y : ℝ) : ℝ := x + y

/-- Second node `v₂ = v₁ * x = (x + y) * x` (`illustrative-example.tex:46`). -/
def exampleV2 (x y : ℝ) : ℝ := exampleV1 x y * x

/-- Third node `v₃ = v₂ + z` (`illustrative-example.tex:46`). -/
def exampleV3 (x y z : ℝ) : ℝ := exampleV2 x y + z

/-- Output node `S = v₃ * 3.5` (`illustrative-example.tex:46`). -/
def exampleS (x y z : ℝ) : ℝ := exampleV3 x y z * (3.5 : ℝ)

@[simp, grind =] theorem exampleV1_def (x y : ℝ) : exampleV1 x y = x + y := by
  unfold exampleV1; rfl
@[simp, grind =] theorem exampleV2_def (x y : ℝ) : exampleV2 x y = exampleV1 x y * x := by
  unfold exampleV2; rfl
@[simp, grind =] theorem exampleV3_def (x y z : ℝ) : exampleV3 x y z = exampleV2 x y + z := by
  unfold exampleV3; rfl
@[simp, grind =] theorem exampleS_def (x y z : ℝ) :
    exampleS x y z = exampleV3 x y z * (3.5 : ℝ) := by
  unfold exampleS; rfl

/-- Rounded node `ṽ₁ = flAdd (x + e_x) (y + e_y) δ₁`. -/
def exampleV1Rounded (x y e_x e_y δ₁ : ℝ) : ℝ :=
  flAdd (x + e_x) (y + e_y) δ₁

/-- Rounded node `ṽ₂ = flMul ṽ₁ (x + e_x) δ₂`. -/
def exampleV2Rounded (x y e_x e_y δ₁ δ₂ : ℝ) : ℝ :=
  flMul (exampleV1Rounded x y e_x e_y δ₁) (x + e_x) δ₂

/-- Rounded node `ṽ₃ = flAdd ṽ₂ (z + e_z) δ₃`. -/
def exampleV3Rounded (x y z e_x e_y e_z δ₁ δ₂ δ₃ : ℝ) : ℝ :=
  flAdd (exampleV2Rounded x y e_x e_y δ₁ δ₂) (z + e_z) δ₃

/-- Rounded output `S̃ = flMul ṽ₃ 3.5 δ₄`. -/
def exampleSRounded (x y z e_x e_y e_z δ₁ δ₂ δ₃ δ₄ : ℝ) : ℝ :=
  flMul (exampleV3Rounded x y z e_x e_y e_z δ₁ δ₂ δ₃) (3.5 : ℝ) δ₄

/-- Each rounded AST node satisfies `IsFloatRound u` relative to its exact operation on
perturbed operands whenever `|δᵢ| ≤ u`. -/
theorem example_nodes_isFloatRound {u x y z e_x e_y e_z δ₁ δ₂ δ₃ δ₄ : ℝ}
    (hδ₁ : |δ₁| ≤ u) (hδ₂ : |δ₂| ≤ u) (hδ₃ : |δ₃| ≤ u) (hδ₄ : |δ₄| ≤ u) :
    IsFloatRound u ((x + e_x) + (y + e_y)) (exampleV1Rounded x y e_x e_y δ₁) ∧
      IsFloatRound u (exampleV1Rounded x y e_x e_y δ₁ * (x + e_x))
        (exampleV2Rounded x y e_x e_y δ₁ δ₂) ∧
      IsFloatRound u (exampleV2Rounded x y e_x e_y δ₁ δ₂ + (z + e_z))
        (exampleV3Rounded x y z e_x e_y e_z δ₁ δ₂ δ₃) ∧
      IsFloatRound u (exampleV3Rounded x y z e_x e_y e_z δ₁ δ₂ δ₃ * (3.5 : ℝ))
        (exampleSRounded x y z e_x e_y e_z δ₁ δ₂ δ₃ δ₄) :=
  ⟨isFloatRound_flAdd hδ₁, isFloatRound_flMul hδ₂,
    isFloatRound_flAdd hδ₃, isFloatRound_flMul hδ₄⟩

end AstNodes

/-! ### Local, Propagated, and Total Error Equations `(2)`–`(5)` -/

section ErrorEquations

/-- Local round-off error `ℰ^{lr}(v₁) = v₁ * δ₁`. -/
def exampleLrV1 (x y δ₁ : ℝ) : ℝ := exampleV1 x y * δ₁

/-- Local round-off error `ℰ^{lr}(v₂) = v₂ * δ₂`. -/
def exampleLrV2 (x y δ₂ : ℝ) : ℝ := exampleV2 x y * δ₂

/-- Local round-off error `ℰ^{lr}(v₃) = v₃ * δ₃`. -/
def exampleLrV3 (x y z δ₃ : ℝ) : ℝ := exampleV3 x y z * δ₃

/-- Local round-off error `ℰ^{lr}(S) = S * δ₄`. -/
def exampleLrS (x y z δ₄ : ℝ) : ℝ := exampleS x y z * δ₄

/-- Total error `ℰ^{tr}(v₁) = ṽ₁ - v₁`. -/
def exampleTrV1 (x y e_x e_y δ₁ : ℝ) : ℝ :=
  exampleV1Rounded x y e_x e_y δ₁ - exampleV1 x y

/-- Total error `ℰ^{tr}(v₂) = ṽ₂ - v₂`. -/
def exampleTrV2 (x y e_x e_y δ₁ δ₂ : ℝ) : ℝ :=
  exampleV2Rounded x y e_x e_y δ₁ δ₂ - exampleV2 x y

/-- Total error `ℰ^{tr}(v₃) = ṽ₃ - v₃`. -/
def exampleTrV3 (x y z e_x e_y e_z δ₁ δ₂ δ₃ : ℝ) : ℝ :=
  exampleV3Rounded x y z e_x e_y e_z δ₁ δ₂ δ₃ - exampleV3 x y z

/-- Total error `ℰ^{tr}(S) = S̃ - S`. -/
def exampleTrS (x y z e_x e_y e_z δ₁ δ₂ δ₃ δ₄ : ℝ) : ℝ :=
  exampleSRounded x y z e_x e_y e_z δ₁ δ₂ δ₃ δ₄ - exampleS x y z

/-- Equation `(3)` (`\label{eq:v1-unroll}`, `illustrative-example.tex:86-97`):
`ℰ^{tr}(v₁) = ℰ^{lr}(v₁) + (e_x * 1 + e_y * 1) + (e_x + e_y) * δ₁`. -/
theorem exampleV1_unroll_eq (x y e_x e_y δ₁ : ℝ) :
    exampleTrV1 x y e_x e_y δ₁ =
      exampleLrV1 x y δ₁ + (e_x * 1 + e_y * 1) + (e_x + e_y) * δ₁ := by
  simp only [exampleTrV1, exampleV1Rounded, flAdd_def, exampleLrV1, exampleV1_def]
  ring

/-- Higher-order remainder in Equation `(2)`. -/
def exampleRemV2Internal (x y e_x e_y δ₁ δ₂ : ℝ) : ℝ :=
  exampleTrV1 x y e_x e_y δ₁ * e_x +
    (exampleV1 x y * e_x + exampleTrV1 x y e_x e_y δ₁ * x +
      exampleTrV1 x y e_x e_y δ₁ * e_x) * δ₂

/-- Equation `(2)` (`\label{eq:internal-node-error}`, `illustrative-example.tex:61-75`):
`ℰ^{tr}(v₂) = ℰ^{lr}(v₂) + (e_x * v₁ + ℰ^{tr}(v₁) * x) + rem`,
using `∂v₂/∂x = v₁` and `∂v₂/∂v₁ = x`. -/
theorem exampleV2_internal_error_eq (x y e_x e_y δ₁ δ₂ : ℝ) :
    exampleTrV2 x y e_x e_y δ₁ δ₂ =
      exampleLrV2 x y δ₂ + (e_x * exampleV1 x y + exampleTrV1 x y e_x e_y δ₁ * x) +
        exampleRemV2Internal x y e_x e_y δ₁ δ₂ := by
  simp only [exampleTrV2, exampleV2Rounded, flMul_def, exampleLrV2, exampleV2_def,
    exampleTrV1, exampleV1Rounded, flAdd_def, exampleV1_def, exampleRemV2Internal]
  ring

/-- Higher-order (`O(u²)`) remainder in Equation `(4)`. -/
def exampleRemV2Full (x y e_x e_y δ₁ δ₂ : ℝ) : ℝ :=
  x * ((e_x + e_y) * δ₁) + exampleRemV2Internal x y e_x e_y δ₁ δ₂

/-- Equation `(4)` (`\label{eq:v2-error-full}`, `illustrative-example.tex:108-113`):
unrolling `v₁ = x + y` into `ℰ^{tr}(v₂)` yields
`ℰ^{tr}(v₂) = ℰ^{lr}(v₂) + (2x + y) * e_x + x * ℰ^{lr}(v₁) + x * e_y + O(u²)`. -/
theorem exampleV2_error_full_eq (x y e_x e_y δ₁ δ₂ : ℝ) :
    exampleTrV2 x y e_x e_y δ₁ δ₂ =
      exampleLrV2 x y δ₂ + (2 * x + y) * e_x + x * exampleLrV1 x y δ₁ + x * e_y +
        exampleRemV2Full x y e_x e_y δ₁ δ₂ := by
  rw [exampleV2_internal_error_eq, exampleV1_unroll_eq]
  simp only [exampleV1_def, exampleRemV2Full]
  ring

/-- Explicit quadratic `O(u²)` bound on `exampleRemV2Full` whenever `|e_x| ≤ c * u`,
`|e_y| ≤ c * u`, `|δ₁| ≤ u`, `|δ₂| ≤ u`, and `0 ≤ u ≤ 1`. -/
theorem exampleV2_error_full_rem_bound {x y e_x e_y δ₁ δ₂ c u : ℝ}
    (hu0 : 0 ≤ u) (hu1 : u ≤ 1) (hc : 0 ≤ c)
    (hex : |e_x| ≤ c * u) (hey : |e_y| ≤ c * u)
    (hδ₁ : |δ₁| ≤ u) (hδ₂ : |δ₂| ≤ u) :
    |exampleRemV2Full x y e_x e_y δ₁ δ₂| ≤
      ((|x| + |y| + 4 * c + 1) * (3 * |x| + 4 * c + 1)) * u ^ 2 := by
  have htr1 : |exampleTrV1 x y e_x e_y δ₁| ≤ (|x| + |y| + 2 * c + 2 * c * u) * u := by
    rw [exampleV1_unroll_eq]
    have hlr1 : |exampleLrV1 x y δ₁| ≤ (|x| + |y|) * u := by
      rw [exampleLrV1, exampleV1_def, abs_mul]
      exact mul_le_mul (abs_add_le x y) hδ₁ (abs_nonneg δ₁) (by positivity)
    have hlin : |e_x * 1 + e_y * 1| ≤ 2 * c * u := by
      calc |e_x * 1 + e_y * 1|
          ≤ |e_x| + |e_y| := by simpa using abs_add_le e_x e_y
        _ ≤ c * u + c * u := add_le_add hex hey
        _ = 2 * c * u := by ring
    have hq1 : |(e_x + e_y) * δ₁| ≤ 2 * c * u * u := by
      rw [abs_mul]
      have hsum : |e_x + e_y| ≤ 2 * c * u := by linarith [abs_add_le e_x e_y]
      exact mul_le_mul hsum hδ₁ (abs_nonneg δ₁) (by positivity)
    calc |exampleLrV1 x y δ₁ + (e_x * 1 + e_y * 1) + (e_x + e_y) * δ₁|
        ≤ |exampleLrV1 x y δ₁ + (e_x * 1 + e_y * 1)| + |(e_x + e_y) * δ₁| := abs_add_le _ _
      _ ≤ |exampleLrV1 x y δ₁| + |e_x * 1 + e_y * 1| + |(e_x + e_y) * δ₁| := by
          linarith [abs_add_le (exampleLrV1 x y δ₁) (e_x * 1 + e_y * 1)]
      _ ≤ (|x| + |y|) * u + 2 * c * u + 2 * c * u * u := by linarith
      _ = (|x| + |y| + 2 * c + 2 * c * u) * u := by ring
  have htr1_le : |exampleTrV1 x y e_x e_y δ₁| ≤ (|x| + |y| + 4 * c) * u := by
    have hcu : 2 * c * u ≤ 2 * c * 1 := mul_le_mul_of_nonneg_left hu1 (by positivity)
    nlinarith
  have hv1_le : |exampleV1 x y| ≤ |x| + |y| := by
    rw [exampleV1_def]; exact abs_add_le x y
  have hrem_split : exampleRemV2Full x y e_x e_y δ₁ δ₂ =
      x * ((e_x + e_y) * δ₁) + exampleTrV1 x y e_x e_y δ₁ * e_x +
        (exampleV1 x y * e_x + exampleTrV1 x y e_x e_y δ₁ * x +
          exampleTrV1 x y e_x e_y δ₁ * e_x) * δ₂ := by
    rw [exampleRemV2Full, exampleRemV2Internal]; ring
  rw [hrem_split]
  have h1 : |x * ((e_x + e_y) * δ₁)| ≤ |x| * (2 * c) * u ^ 2 := by
    rw [abs_mul, abs_mul]
    have hsum : |e_x + e_y| ≤ 2 * c * u := by linarith [abs_add_le e_x e_y]
    have hprod : |e_x + e_y| * |δ₁| ≤ 2 * c * u * u :=
      mul_le_mul hsum hδ₁ (abs_nonneg δ₁) (by positivity)
    calc |x| * (|e_x + e_y| * |δ₁|)
        ≤ |x| * (2 * c * u * u) := mul_le_mul_of_nonneg_left hprod (abs_nonneg x)
      _ = |x| * (2 * c) * u ^ 2 := by ring
  have h2 : |exampleTrV1 x y e_x e_y δ₁ * e_x| ≤ (|x| + |y| + 4 * c) * c * u ^ 2 := by
    rw [abs_mul]
    calc |exampleTrV1 x y e_x e_y δ₁| * |e_x|
        ≤ ((|x| + |y| + 4 * c) * u) * (c * u) :=
          mul_le_mul htr1_le hex (abs_nonneg e_x) (by positivity)
      _ = (|x| + |y| + 4 * c) * c * u ^ 2 := by ring
  have hbr : |exampleV1 x y * e_x + exampleTrV1 x y e_x e_y δ₁ * x +
      exampleTrV1 x y e_x e_y δ₁ * e_x| ≤
      ((|x| + |y|) * c + (|x| + |y| + 4 * c) * |x| + (|x| + |y| + 4 * c) * c) * u := by
    have hb1 : |exampleV1 x y * e_x| ≤ (|x| + |y|) * c * u := by
      rw [abs_mul]
      calc |exampleV1 x y| * |e_x| ≤ (|x| + |y|) * (c * u) :=
            mul_le_mul hv1_le hex (abs_nonneg e_x) (by positivity)
        _ = (|x| + |y|) * c * u := by ring
    have hb2 : |exampleTrV1 x y e_x e_y δ₁ * x| ≤ (|x| + |y| + 4 * c) * |x| * u := by
      rw [abs_mul]
      calc |exampleTrV1 x y e_x e_y δ₁| * |x|
          ≤ ((|x| + |y| + 4 * c) * u) * |x| :=
            mul_le_mul_of_nonneg_right htr1_le (abs_nonneg x)
        _ = (|x| + |y| + 4 * c) * |x| * u := by ring
    have hb3 : |exampleTrV1 x y e_x e_y δ₁ * e_x| ≤ (|x| + |y| + 4 * c) * c * u := by
      have hu2 : u ^ 2 ≤ u := by nlinarith
      calc |exampleTrV1 x y e_x e_y δ₁ * e_x|
          ≤ (|x| + |y| + 4 * c) * c * u ^ 2 := h2
        _ ≤ (|x| + |y| + 4 * c) * c * u :=
            mul_le_mul_of_nonneg_left hu2 (by positivity)
    calc |exampleV1 x y * e_x + exampleTrV1 x y e_x e_y δ₁ * x +
            exampleTrV1 x y e_x e_y δ₁ * e_x|
        ≤ |exampleV1 x y * e_x + exampleTrV1 x y e_x e_y δ₁ * x| +
            |exampleTrV1 x y e_x e_y δ₁ * e_x| := abs_add_le _ _
      _ ≤ |exampleV1 x y * e_x| + |exampleTrV1 x y e_x e_y δ₁ * x| +
            |exampleTrV1 x y e_x e_y δ₁ * e_x| := by
          linarith [abs_add_le (exampleV1 x y * e_x) (exampleTrV1 x y e_x e_y δ₁ * x)]
      _ ≤ (|x| + |y|) * c * u + (|x| + |y| + 4 * c) * |x| * u +
            (|x| + |y| + 4 * c) * c * u := by linarith
      _ = ((|x| + |y|) * c + (|x| + |y| + 4 * c) * |x| + (|x| + |y| + 4 * c) * c) * u := by
          ring
  have h3 : |(exampleV1 x y * e_x + exampleTrV1 x y e_x e_y δ₁ * x +
      exampleTrV1 x y e_x e_y δ₁ * e_x) * δ₂| ≤
      ((|x| + |y|) * c + (|x| + |y| + 4 * c) * |x| + (|x| + |y| + 4 * c) * c) * u ^ 2 := by
    rw [abs_mul]
    calc |exampleV1 x y * e_x + exampleTrV1 x y e_x e_y δ₁ * x +
            exampleTrV1 x y e_x e_y δ₁ * e_x| * |δ₂|
        ≤ (((|x| + |y|) * c + (|x| + |y| + 4 * c) * |x| +
            (|x| + |y| + 4 * c) * c) * u) * u :=
          mul_le_mul hbr hδ₂ (abs_nonneg δ₂) (by positivity)
      _ = ((|x| + |y|) * c + (|x| + |y| + 4 * c) * |x| +
            (|x| + |y| + 4 * c) * c) * u ^ 2 := by ring
  have hsum_all : |x * ((e_x + e_y) * δ₁) + exampleTrV1 x y e_x e_y δ₁ * e_x +
      (exampleV1 x y * e_x + exampleTrV1 x y e_x e_y δ₁ * x +
        exampleTrV1 x y e_x e_y δ₁ * e_x) * δ₂| ≤
      (|x| * (2 * c) + (|x| + |y| + 4 * c) * c +
        ((|x| + |y|) * c + (|x| + |y| + 4 * c) * |x| + (|x| + |y| + 4 * c) * c)) * u ^ 2 := by
    calc _ ≤ |x * ((e_x + e_y) * δ₁) + exampleTrV1 x y e_x e_y δ₁ * e_x| +
              |(exampleV1 x y * e_x + exampleTrV1 x y e_x e_y δ₁ * x +
                exampleTrV1 x y e_x e_y δ₁ * e_x) * δ₂| := abs_add_le _ _
      _ ≤ |x * ((e_x + e_y) * δ₁)| + |exampleTrV1 x y e_x e_y δ₁ * e_x| +
              |(exampleV1 x y * e_x + exampleTrV1 x y e_x e_y δ₁ * x +
                exampleTrV1 x y e_x e_y δ₁ * e_x) * δ₂| := by
          linarith [abs_add_le (x * ((e_x + e_y) * δ₁)) (exampleTrV1 x y e_x e_y δ₁ * e_x)]
      _ ≤ |x| * (2 * c) * u ^ 2 + (|x| + |y| + 4 * c) * c * u ^ 2 +
            ((|x| + |y|) * c + (|x| + |y| + 4 * c) * |x| + (|x| + |y| + 4 * c) * c) * u ^ 2 := by
          linarith
      _ = _ := by ring
  refine le_trans hsum_all ?_
  refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg u)
  have hnonneg :
      0 ≤ 1 + |x| * 4 + |x| * |y| * 2 + |x| * c * 7 + |x| ^ 2 * 2 +
        |y| + |y| * c + c * 8 + c ^ 2 * 8 := by
    positivity
  have hdiff :
      (|x| + |y| + 4 * c + 1) * (3 * |x| + 4 * c + 1) -
        (|x| * (2 * c) + (|x| + |y| + 4 * c) * c +
          ((|x| + |y|) * c + (|x| + |y| + 4 * c) * |x| + (|x| + |y| + 4 * c) * c)) =
      1 + |x| * 4 + |x| * |y| * 2 + |x| * c * 7 + |x| ^ 2 * 2 +
        |y| + |y| * c + c * 8 + c ^ 2 * 8 := by
    ring
  linarith

/-- Equation `(5)` (`\label{eq:v2-total-error-expr}`, `illustrative-example.tex:124-139`):
total error contribution `ℰ^{tr}(S | v₂) = ℰ^{tr}(v₂) * (∂S/∂v₂)` equals the sum of
local error contributions scaled by their sensitivities `∂S/∂v₂ = 3.5`, `∂S/∂x = 3.5(2x + y)`,
`∂S/∂v₁ = 3.5x`, and `∂S/∂y = 3.5x` (up to `3.5 * rem`). -/
theorem exampleV2_total_error_expr_eq (x y e_x e_y δ₁ δ₂ : ℝ) :
    exampleTrV2 x y e_x e_y δ₁ δ₂ * (3.5 : ℝ) =
      exampleLrV2 x y δ₂ * (3.5 : ℝ) +
        e_x * ((3.5 : ℝ) * (2 * x + y)) +
        exampleLrV1 x y δ₁ * ((3.5 : ℝ) * x) +
        e_y * ((3.5 : ℝ) * x) +
        exampleRemV2Full x y e_x e_y δ₁ δ₂ * (3.5 : ℝ) := by
  rw [exampleV2_error_full_eq]
  ring

end ErrorEquations

/-! ### Abstraction of `v₂` vs. Correlation Loss When Abstracting `v₁` -/

section NodeAbstractionTradeoff

/-- Exact calculus partial derivatives of the illustrative AST (`illustrative-example.tex:67-75,
117, 133-136`): `∂v₁/∂x = ∂v₁/∂y = 1`, `∂v₂/∂v₁ = x`, `∂v₂/∂x = v₁` (at fixed `v₁`),
`∂v₂/∂x = 2x + y`, `∂v₂/∂y = x`, `∂S/∂v₃ = 3.5`, `∂v₃/∂v₂ = 1`, `∂S/∂v₂ = 3.5`,
`∂S/∂x = 3.5(2x + y)`, and `∂S/∂y = 3.5x`. -/
theorem example_partial_derivatives (x y z : ℝ) :
    deriv (fun x' ↦ exampleV1 x' y) x = 1 ∧
      deriv (fun y' ↦ exampleV1 x y') y = 1 ∧
      deriv (fun v₁' ↦ v₁' * x) (exampleV1 x y) = x ∧
      deriv (fun x' ↦ exampleV1 x y * x') x = exampleV1 x y ∧
      deriv (fun x' ↦ exampleV2 x' y) x = 2 * x + y ∧
      deriv (fun y' ↦ exampleV2 x y') y = x ∧
      deriv (fun v₃' ↦ v₃' * (3.5 : ℝ)) (exampleV3 x y z) = 3.5 ∧
      deriv (fun v₂' ↦ (v₂' + z) * (3.5 : ℝ)) (exampleV2 x y) = 3.5 ∧
      deriv (fun x' ↦ exampleS x' y z) x = (3.5 : ℝ) * (2 * x + y) ∧
      deriv (fun y' ↦ exampleS x y' z) y = (3.5 : ℝ) * x := by
  have hv1x : HasDerivAt (fun x' ↦ exampleV1 x' y) 1 x := by
    simpa [exampleV1_def] using (hasDerivAt_id x).add_const y
  have hv1y : HasDerivAt (fun y' ↦ exampleV1 x y') 1 y := by
    convert (hasDerivAt_id y).add_const x using 1
    ext y'; simp [exampleV1_def, add_comm]
  have hv2v1 : HasDerivAt (fun v₁' ↦ v₁' * x) x (exampleV1 x y) := by
    simpa using (hasDerivAt_id (exampleV1 x y)).mul_const x
  have hv2x_loc : HasDerivAt (fun x' ↦ exampleV1 x y * x') (exampleV1 x y) x := by
    simpa using (hasDerivAt_id x).const_mul (exampleV1 x y)
  have hv2x : HasDerivAt (fun x' ↦ exampleV2 x' y) (2 * x + y) x := by
    have hmul := ((hasDerivAt_id x).add_const y).mul (hasDerivAt_id x)
    convert hmul using 1
    · ext x'; simp [exampleV2_def, exampleV1_def]
    · simp [id]; ring
  have hv2y : HasDerivAt (fun y' ↦ exampleV2 x y') x y := by
    have hmul := hv1y.mul_const x
    convert hmul using 1
    · ext y'; simp [exampleV2_def]
    · ring
  have hSv3 : HasDerivAt (fun v₃' ↦ v₃' * (3.5 : ℝ)) 3.5 (exampleV3 x y z) := by
    simpa using (hasDerivAt_id (exampleV3 x y z)).mul_const (3.5 : ℝ)
  have hSv2 : HasDerivAt (fun v₂' ↦ (v₂' + z) * (3.5 : ℝ)) 3.5 (exampleV2 x y) := by
    simpa using ((hasDerivAt_id (exampleV2 x y)).add_const z).mul_const (3.5 : ℝ)
  have hSx : HasDerivAt (fun x' ↦ exampleS x' y z) ((3.5 : ℝ) * (2 * x + y)) x := by
    have hs := ((hv2x.add_const z).mul_const (3.5 : ℝ))
    convert hs using 1
    · ext x'; simp [exampleS_def, exampleV3_def]
    · ring
  have hSy : HasDerivAt (fun y' ↦ exampleS x y' z) ((3.5 : ℝ) * x) y := by
    have hs := ((hv2y.add_const z).mul_const (3.5 : ℝ))
    convert hs using 1
    · ext y'; simp [exampleS_def, exampleV3_def]
    · ring
  exact ⟨hv1x.deriv, hv1y.deriv, hv2v1.deriv, hv2x_loc.deriv, hv2x.deriv, hv2y.deriv,
    hSv3.deriv, hSv2.deriv, hSx.deriv, hSy.deriv⟩

/-- Soundness of abstracting `v₂` (`illustrative-example.tex:175-186`):
when `v₂` is replaced by a free variable `FV₂` with total error bound `|ℰ^{tr}(v₂)| ≤ E_tr_v2`,
the error contribution `ℰ^{tr}(S | v₂) = ℰ^{tr}(v₂) * 3.5` satisfies
`|ℰ^{tr}(v₂) * 3.5| ≤ E_tr_v2 * 3.5`, and the full output error `ℰ^{tr}(S)` decomposes as
`ℰ^{lr}(S) + (ℰ^{tr}(v₂) + e_z) * 3.5 + ℰ^{lr}(v₃) * 3.5 + ((ℰ^{tr}(v₂) + e_z) * δ₃) * 3.5 +
((ℰ^{tr}(v₂) + e_z + ℰ^{lr}(v₃) + (ℰ^{tr}(v₂) + e_z) * δ₃) * 3.5) * δ₄`. -/
theorem example_abstract_v2_sound {x y z e_x e_y e_z δ₁ δ₂ δ₃ δ₄ E_tr_v2 : ℝ}
    (hv2 : |exampleTrV2 x y e_x e_y δ₁ δ₂| ≤ E_tr_v2) :
    |exampleTrV2 x y e_x e_y δ₁ δ₂ * (3.5 : ℝ)| ≤ E_tr_v2 * (3.5 : ℝ) ∧
      exampleTrS x y z e_x e_y e_z δ₁ δ₂ δ₃ δ₄ =
        exampleLrS x y z δ₄ +
          (exampleTrV2 x y e_x e_y δ₁ δ₂ + e_z) * (3.5 : ℝ) +
          exampleLrV3 x y z δ₃ * (3.5 : ℝ) +
          ((exampleTrV2 x y e_x e_y δ₁ δ₂ + e_z) * δ₃) * (3.5 : ℝ) +
          (((exampleTrV2 x y e_x e_y δ₁ δ₂ + e_z) * (1 + δ₃) + exampleLrV3 x y z δ₃) *
            (3.5 : ℝ)) * δ₄ := by
  refine ⟨?_, ?_⟩
  · rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3.5)]
    exact mul_le_mul_of_nonneg_right hv2 (by norm_num)
  · simp only [exampleTrS, exampleSRounded, flMul_def, exampleV3Rounded, flAdd_def,
      exampleTrV2, exampleLrS, exampleLrV3, exampleS_def, exampleV3_def]
    ring

/-- Conservative output error bound under `v₂`-abstraction (`illustrative-example.tex:175-186`):
given `|ℰ^{tr}(v₂)| ≤ E_tr_v2`, `|e_z| ≤ E_z`, `|δ₃| ≤ u`, and `|δ₄| ≤ u`, `|ℰ^{tr}(S)|` is
soundly bounded using only the abstracted bound `E_tr_v2` and downstream nodes `v₃, S`. -/
theorem example_abstract_v2_total_bound {x y z e_x e_y e_z δ₁ δ₂ δ₃ δ₄ E_tr_v2 E_z u : ℝ}
    (hv2 : |exampleTrV2 x y e_x e_y δ₁ δ₂| ≤ E_tr_v2)
    (hez : |e_z| ≤ E_z) (hδ₃ : |δ₃| ≤ u) (hδ₄ : |δ₄| ≤ u) :
    |exampleTrS x y z e_x e_y e_z δ₁ δ₂ δ₃ δ₄| ≤
      |exampleLrS x y z δ₄| + (E_tr_v2 + E_z) * (3.5 : ℝ) +
        |exampleLrV3 x y z δ₃| * (3.5 : ℝ) + ((E_tr_v2 + E_z) * u) * (3.5 : ℝ) +
        (((E_tr_v2 + E_z) * (1 + u) + |exampleLrV3 x y z δ₃|) * (3.5 : ℝ)) * u := by
  have hsound := (example_abstract_v2_sound (z := z) (e_z := e_z) (δ₃ := δ₃) (δ₄ := δ₄) hv2).2
  rw [hsound]
  set t2 := exampleTrV2 x y e_x e_y δ₁ δ₂
  set l3 := exampleLrV3 x y z δ₃
  set ls := exampleLrS x y z δ₄
  have hu : 0 ≤ u := le_trans (abs_nonneg δ₃) hδ₃
  have hsum2 : |t2 + e_z| ≤ E_tr_v2 + E_z := le_trans (abs_add_le t2 e_z) (add_le_add hv2 hez)
  have h2_nn : 0 ≤ E_tr_v2 + E_z := le_trans (abs_nonneg _) hsum2
  have hb1 : |(t2 + e_z) * (3.5 : ℝ)| ≤ (E_tr_v2 + E_z) * (3.5 : ℝ) := by
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3.5)]
    exact mul_le_mul_of_nonneg_right hsum2 (by norm_num)
  have hb2 : |l3 * (3.5 : ℝ)| = |l3| * (3.5 : ℝ) := by
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3.5)]
  have hb3 : |((t2 + e_z) * δ₃) * (3.5 : ℝ)| ≤ ((E_tr_v2 + E_z) * u) * (3.5 : ℝ) := by
    rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3.5)]
    exact mul_le_mul_of_nonneg_right (mul_le_mul hsum2 hδ₃ (abs_nonneg δ₃) h2_nn) (by norm_num)
  have h1δ₃ : |1 + δ₃| ≤ 1 + u := le_trans (abs_add_le 1 δ₃) (by rw [abs_one]; linarith)
  have hb4 : |(((t2 + e_z) * (1 + δ₃) + l3) * (3.5 : ℝ)) * δ₄| ≤
      (((E_tr_v2 + E_z) * (1 + u) + |l3|) * (3.5 : ℝ)) * u := by
    rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3.5)]
    have hinner : |(t2 + e_z) * (1 + δ₃) + l3| ≤ (E_tr_v2 + E_z) * (1 + u) + |l3| := by
      refine le_trans (abs_add_le _ _) (add_le_add ?_ le_rfl)
      rw [abs_mul]; exact mul_le_mul hsum2 h1δ₃ (abs_nonneg _) h2_nn
    have hmul35 : |(t2 + e_z) * (1 + δ₃) + l3| * (3.5 : ℝ) ≤
        ((E_tr_v2 + E_z) * (1 + u) + |l3|) * (3.5 : ℝ) :=
      mul_le_mul_of_nonneg_right hinner (by norm_num)
    exact mul_le_mul hmul35 hδ₄ (abs_nonneg δ₄) (by positivity)
  have htri1 := abs_add_le (ls + (t2 + e_z) * 3.5 + l3 * 3.5 + ((t2 + e_z) * δ₃) * 3.5)
    ((((t2 + e_z) * (1 + δ₃) + l3) * 3.5) * δ₄)
  have htri2 := abs_add_le (ls + (t2 + e_z) * 3.5 + l3 * 3.5) (((t2 + e_z) * δ₃) * 3.5)
  have htri3 := abs_add_le (ls + (t2 + e_z) * 3.5) (l3 * 3.5)
  have htri4 := abs_add_le ls ((t2 + e_z) * 3.5)
  linarith

/-- Correlation loss when abstracting `v₁` (`illustrative-example.tex:195-207`):
when `y = -2 * x`, the first-order sensitivity of `v₂ = (x + y) * x` with respect to `x` is
`2 * x + y = 0`, so the correlated first-order propagated error is `|(2x + y) * e_x + x * e_y| =
|x| * |e_y|`. In contrast, abstracting `v₁` into an independent free variable with error bound
`E_tr_v1 ≥ |e_x| + |e_y|` yields the decoupled bound `|e_x| * |v₁| + E_tr_v1 * |x| ≥
2 * |x| * |e_x| + |x| * |e_y|`, which is strictly looser whenever `x ≠ 0` and `e_x ≠ 0`. -/
theorem example_abstract_v1_correlation_loss {x y e_x e_y E_tr_v1 : ℝ}
    (hy : y = -2 * x) (hx : x ≠ 0) (hex : e_x ≠ 0)
    (hE : |e_x| + |e_y| ≤ E_tr_v1) :
    |(2 * x + y) * e_x + x * e_y| <
      |e_x| * |exampleV1 x y| + E_tr_v1 * |x| := by
  have hcorr : |(2 * x + y) * e_x + x * e_y| = |x| * |e_y| := by
    subst hy
    have h0 : 2 * x + -2 * x = 0 := by ring
    rw [h0, zero_mul, zero_add, abs_mul]
  have hv1 : |exampleV1 x y| = |x| := by
    subst hy
    rw [exampleV1_def, show x + -2 * x = -x by ring, abs_neg]
  rw [hcorr, hv1]
  have hx_pos : 0 < |x| := abs_pos.mpr hx
  have hex_pos : 0 < |e_x| := abs_pos.mpr hex
  have hmul : (|e_x| + |e_y|) * |x| ≤ E_tr_v1 * |x| :=
    mul_le_mul_of_nonneg_right hE hx_pos.le
  nlinarith

end NodeAbstractionTradeoff

end Papers.arxiv_2004_11960
