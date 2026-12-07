module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Albert Alcalde, Giovanni Fantuzzi,
   "Data-driven discovery of polynomial ODEs with provably bounded solutions", arXiv:2604.26933v1,
   https://arxiv.org/abs/2604.26933v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Affine Hypercube Scaling for Data-Driven Polynomial Basis Conditioning

Formalization of the affine state-space scaling transformation from Section 3.2
(`\label{ss:dysts-hyperparams}`) of Albert Alcalde and Giovanni Fantuzzi, *Data-driven discovery
of polynomial ODEs with provably bounded solutions* (`arXiv:2604.26933`), proved in Lean with
standard axioms:

Given coordinatewise training-data bounds $x^{\min}, x^{\max} \in \mathbb{R}^n$, define
$$D_i = 4(x^{\max}_i - x^{\min}_i) + |x^{\max}_i| + |x^{\min}_i|,$$
$$\Lambda_0 = \mathrm{Diag}\!\left(\frac{8}{D_i}\right)_{i=1}^n, \qquad
  (\mu_0)_i = -\frac{4(x^{\max}_i + x^{\min}_i) + |x^{\max}_i| - |x^{\min}_i|}{D_i}.$$
Whenever $x^{\min}_i \le x^{\max}_i$ and $(x^{\min}_i, x^{\max}_i) \ne (0, 0)$ for every $i$,
$D_i > 0$, $\Lambda_0$ and $\Lambda = c \Lambda_0$ ($c \ne 0$, e.g. $c = 1/10$) are invertible,
and the inverse affine map $z \mapsto \Lambda_0^{-1}(z - \mu_0)$ maps the hypercube $[-1, 1]^n$
bijectively onto the 25%-buffered bounding box
$\prod_{i=1}^n [x^{\min}_i - \tfrac{1}{4}|x^{\min}_i|,\, x^{\max}_i + \tfrac{1}{4}|x^{\max}_i|]$.

## Main declarations

* `dataBoxDenom`, `dataBoxDenom_def`, `dataBoxDenom_pos`
* `dataScaleLambda0`, `dataScaleLambda0_def`, `dataScaleMu0`, `dataScaleMu0_def`
* `isUnit_dataScaleLambda0`, `isUnit_smul_dataScaleLambda0`
* `dataScaleInvMap`, `dataScaleInvMap_def`, `dataScale_leftInverse`, `dataScale_rightInverse`
* `dataScaleInvMap_one`, `dataScaleInvMap_neg_one`, `mem_Icc_dataScaleInvMap_iff`,
  `data_box_subset_buffered_box`

## Source correspondence

* `sections/03-numerics.tex` (`\label{ss:dysts-hyperparams}`,
  lines 81–100): `dataBoxDenom`, `dataScaleLambda0`, `dataScaleMu0`, `isUnit_dataScaleLambda0`,
  `isUnit_smul_dataScaleLambda0`, `mem_Icc_dataScaleInvMap_iff`.

-/

@[expose] public section

open scoped Matrix

namespace Papers.arxiv_2604_26933

/-- Coordinatewise denominator `4 (xMax i - xMin i) + |xMax i| + |xMin i|` in the affine
hypercube normalization. -/
def dataBoxDenom {n : ℕ} (xMin xMax : Fin n → ℝ) (i : Fin n) : ℝ :=
  4 * (xMax i - xMin i) + |xMax i| + |xMin i|

/-- Definitional formula for `dataBoxDenom`. -/
theorem dataBoxDenom_def {n : ℕ} (xMin xMax : Fin n → ℝ) (i : Fin n) :
    dataBoxDenom xMin xMax i = 4 * (xMax i - xMin i) + |xMax i| + |xMin i| := rfl

/-- Positivity of `dataBoxDenom` when `xMin i ≤ xMax i` and `xMin i` and `xMax i` are not both
zero. -/
theorem dataBoxDenom_pos {n : ℕ} {xMin xMax : Fin n → ℝ} {i : Fin n}
    (hle : xMin i ≤ xMax i) (hne : xMin i ≠ 0 ∨ xMax i ≠ 0) :
    0 < dataBoxDenom xMin xMax i := by
  rw [dataBoxDenom_def]
  have hdiff : 0 ≤ 4 * (xMax i - xMin i) := by linarith
  rcases hne with h0 | h1
  · have ha : 0 < |xMin i| := abs_pos.mpr h0
    have hb : 0 ≤ |xMax i| := abs_nonneg _
    linarith
  · have ha : 0 ≤ |xMin i| := abs_nonneg _
    have hb : 0 < |xMax i| := abs_pos.mpr h1
    linarith

/-- Diagonal scaling matrix `Λ₀ = Diag(8 / dataBoxDenom xMin xMax i)`. -/
noncomputable def dataScaleLambda0 {n : ℕ} (xMin xMax : Fin n → ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  Matrix.diagonal fun i ↦ 8 / dataBoxDenom xMin xMax i

/-- Definitional formula for `dataScaleLambda0`. -/
theorem dataScaleLambda0_def {n : ℕ} (xMin xMax : Fin n → ℝ) :
    dataScaleLambda0 xMin xMax =
      Matrix.diagonal fun i ↦ 8 / dataBoxDenom xMin xMax i := rfl

/-- Translation vector `μ₀` in the affine hypercube normalization. -/
noncomputable def dataScaleMu0 {n : ℕ} (xMin xMax : Fin n → ℝ) (i : Fin n) : ℝ :=
  -(4 * (xMax i + xMin i) + |xMax i| - |xMin i|) / dataBoxDenom xMin xMax i

/-- Definitional formula for `dataScaleMu0`. -/
theorem dataScaleMu0_def {n : ℕ} (xMin xMax : Fin n → ℝ) (i : Fin n) :
    dataScaleMu0 xMin xMax i =
      -(4 * (xMax i + xMin i) + |xMax i| - |xMin i|) / dataBoxDenom xMin xMax i := rfl

/-- Invertibility of `dataScaleLambda0` on non-degenerate coordinate intervals. -/
theorem isUnit_dataScaleLambda0 {n : ℕ} {xMin xMax : Fin n → ℝ}
    (h : ∀ i : Fin n, xMin i ≤ xMax i ∧ (xMin i ≠ 0 ∨ xMax i ≠ 0)) :
    IsUnit (dataScaleLambda0 xMin xMax) := by
  rw [dataScaleLambda0_def, Matrix.isUnit_diagonal, isUnit_iff_exists_inv]
  refine ⟨fun i ↦ dataBoxDenom xMin xMax i / 8, ?_⟩
  ext i
  have hD : dataBoxDenom xMin xMax i ≠ 0 := (dataBoxDenom_pos (h i).1 (h i).2).ne'
  simp only [Pi.mul_apply, Pi.one_apply]
  field_simp [hD]

/-- Invertibility of any nonzero scalar multiple `c • dataScaleLambda0` (such as `c = 0.1`). -/
theorem isUnit_smul_dataScaleLambda0 {n : ℕ} {xMin xMax : Fin n → ℝ} {c : ℝ} (hc : c ≠ 0)
    (h : ∀ i : Fin n, xMin i ≤ xMax i ∧ (xMin i ≠ 0 ∨ xMax i ≠ 0)) :
    IsUnit (c • dataScaleLambda0 xMin xMax) := by
  rw [dataScaleLambda0_def, ← Matrix.diagonal_smul, Matrix.isUnit_diagonal, isUnit_iff_exists_inv]
  refine ⟨fun i ↦ dataBoxDenom xMin xMax i / (8 * c), ?_⟩
  ext i
  have hD : dataBoxDenom xMin xMax i ≠ 0 := (dataBoxDenom_pos (h i).1 (h i).2).ne'
  simp only [Pi.mul_apply, Pi.smul_apply, smul_eq_mul, Pi.one_apply]
  field_simp [hD, hc]

/-- Inverse affine map `z ↦ Λ₀⁻¹ (z - μ₀)` sending `[-1, 1]^n` to the 25%-buffered bounding
box. -/
noncomputable def dataScaleInvMap {n : ℕ} (xMin xMax : Fin n → ℝ) (z : Fin n → ℝ) :
    Fin n → ℝ :=
  fun i ↦ (dataBoxDenom xMin xMax i / 8) * (z i - dataScaleMu0 xMin xMax i)

/-- Definitional formula for `dataScaleInvMap`. -/
theorem dataScaleInvMap_def {n : ℕ} (xMin xMax : Fin n → ℝ) (z : Fin n → ℝ) :
    dataScaleInvMap xMin xMax z =
      fun i ↦ (dataBoxDenom xMin xMax i / 8) * (z i - dataScaleMu0 xMin xMax i) := rfl

/-- Forward affine normalization `x ↦ Λ₀ x + μ₀` is left-inverse to `dataScaleInvMap`. -/
theorem dataScale_leftInverse {n : ℕ} {xMin xMax : Fin n → ℝ}
    (h : ∀ i : Fin n, xMin i ≤ xMax i ∧ (xMin i ≠ 0 ∨ xMax i ≠ 0)) (z : Fin n → ℝ) :
    dataScaleLambda0 xMin xMax *ᵥ dataScaleInvMap xMin xMax z + dataScaleMu0 xMin xMax = z := by
  ext i
  have hD : dataBoxDenom xMin xMax i ≠ 0 := (dataBoxDenom_pos (h i).1 (h i).2).ne'
  rw [Pi.add_apply, dataScaleLambda0_def, Matrix.mulVec_diagonal, dataScaleInvMap_def]
  dsimp only
  field_simp [hD]
  ring

/-- `dataScaleInvMap` is left-inverse to the forward affine normalization `x ↦ Λ₀ x + μ₀`. -/
theorem dataScale_rightInverse {n : ℕ} {xMin xMax : Fin n → ℝ}
    (h : ∀ i : Fin n, xMin i ≤ xMax i ∧ (xMin i ≠ 0 ∨ xMax i ≠ 0)) (x : Fin n → ℝ) :
    dataScaleInvMap xMin xMax (dataScaleLambda0 xMin xMax *ᵥ x + dataScaleMu0 xMin xMax) = x := by
  ext i
  have hD : dataBoxDenom xMin xMax i ≠ 0 := (dataBoxDenom_pos (h i).1 (h i).2).ne'
  rw [dataScaleInvMap_def]
  dsimp only
  rw [Pi.add_apply, dataScaleLambda0_def, Matrix.mulVec_diagonal]
  field_simp [hD]
  ring

/-- Upper corner `z = (1, ..., 1)` maps to `xMax + (1 / 4) |xMax|`. -/
theorem dataScaleInvMap_one {n : ℕ} {xMin xMax : Fin n → ℝ}
    (h : ∀ i : Fin n, xMin i ≤ xMax i ∧ (xMin i ≠ 0 ∨ xMax i ≠ 0)) (i : Fin n) :
    dataScaleInvMap xMin xMax (fun _ ↦ 1) i = xMax i + |xMax i| / 4 := by
  have hD : dataBoxDenom xMin xMax i ≠ 0 := (dataBoxDenom_pos (h i).1 (h i).2).ne'
  rw [dataScaleInvMap_def]
  dsimp only
  rw [dataScaleMu0_def]
  have hnum : dataBoxDenom xMin xMax i *
      (1 - -(4 * (xMax i + xMin i) + |xMax i| - |xMin i|) / dataBoxDenom xMin xMax i) =
      8 * xMax i + 2 * |xMax i| := by
    rw [mul_sub, mul_div_cancel₀ _ hD, dataBoxDenom_def]
    ring
  calc (dataBoxDenom xMin xMax i / 8) *
        (1 - -(4 * (xMax i + xMin i) + |xMax i| - |xMin i|) / dataBoxDenom xMin xMax i)
      = (dataBoxDenom xMin xMax i *
        (1 - -(4 * (xMax i + xMin i) + |xMax i| - |xMin i|) / dataBoxDenom xMin xMax i)) / 8 := by
        ring
    _ = (8 * xMax i + 2 * |xMax i|) / 8 := by rw [hnum]
    _ = xMax i + |xMax i| / 4 := by ring

/-- Lower corner `z = (-1, ..., -1)` maps to `xMin - (1 / 4) |xMin|`. -/
theorem dataScaleInvMap_neg_one {n : ℕ} {xMin xMax : Fin n → ℝ}
    (h : ∀ i : Fin n, xMin i ≤ xMax i ∧ (xMin i ≠ 0 ∨ xMax i ≠ 0)) (i : Fin n) :
    dataScaleInvMap xMin xMax (fun _ ↦ -1) i = xMin i - |xMin i| / 4 := by
  have hD : dataBoxDenom xMin xMax i ≠ 0 := (dataBoxDenom_pos (h i).1 (h i).2).ne'
  rw [dataScaleInvMap_def]
  dsimp only
  rw [dataScaleMu0_def]
  have hnum : dataBoxDenom xMin xMax i *
      (-1 - -(4 * (xMax i + xMin i) + |xMax i| - |xMin i|) / dataBoxDenom xMin xMax i) =
      8 * xMin i - 2 * |xMin i| := by
    rw [mul_sub, mul_div_cancel₀ _ hD, dataBoxDenom_def]
    ring
  calc (dataBoxDenom xMin xMax i / 8) *
        (-1 - -(4 * (xMax i + xMin i) + |xMax i| - |xMin i|) / dataBoxDenom xMin xMax i)
      = (dataBoxDenom xMin xMax i *
        (-1 - -(4 * (xMax i + xMin i) + |xMax i| - |xMin i|) / dataBoxDenom xMin xMax i)) / 8 := by
        ring
    _ = (8 * xMin i - 2 * |xMin i|) / 8 := by rw [hnum]
    _ = xMin i - |xMin i| / 4 := by ring

/-- The inverse affine map `z ↦ Λ₀⁻¹ (z - μ₀)` maps the hypercube `[-1, 1]^n` bijectively onto the
25%-buffered bounding box `∏ i, [xMin i - |xMin i| / 4, xMax i + |xMax i| / 4]`. -/
theorem mem_Icc_dataScaleInvMap_iff {n : ℕ} {xMin xMax : Fin n → ℝ}
    (h : ∀ i : Fin n, xMin i ≤ xMax i ∧ (xMin i ≠ 0 ∨ xMax i ≠ 0)) (z : Fin n → ℝ) :
    z ∈ Set.Icc (-1 : Fin n → ℝ) 1 ↔
      ∀ i : Fin n,
        dataScaleInvMap xMin xMax z i ∈
          Set.Icc (xMin i - |xMin i| / 4) (xMax i + |xMax i| / 4) := by
  simp only [Set.mem_Icc, Pi.le_def]
  refine ⟨fun ⟨hlo, hhi⟩ i ↦ ?_, fun hbox ↦ ⟨fun i ↦ ?_, fun i ↦ ?_⟩⟩
  · have hpos : 0 ≤ dataBoxDenom xMin xMax i / 8 :=
      div_nonneg (dataBoxDenom_pos (h i).1 (h i).2).le (by norm_num)
    constructor
    · rw [← dataScaleInvMap_neg_one h i, dataScaleInvMap_def, dataScaleInvMap_def]
      exact mul_le_mul_of_nonneg_left (sub_le_sub_right (hlo i) _) hpos
    · rw [← dataScaleInvMap_one h i, dataScaleInvMap_def, dataScaleInvMap_def]
      exact mul_le_mul_of_nonneg_left (sub_le_sub_right (hhi i) _) hpos
  · have hpos : 0 < dataBoxDenom xMin xMax i / 8 :=
      div_pos (dataBoxDenom_pos (h i).1 (h i).2) (by norm_num)
    have hlo := (hbox i).1
    rw [← dataScaleInvMap_neg_one h i, dataScaleInvMap_def, dataScaleInvMap_def] at hlo
    exact sub_le_sub_iff_right _ |>.mp (le_of_mul_le_mul_left hlo hpos)
  · have hpos : 0 < dataBoxDenom xMin xMax i / 8 :=
      div_pos (dataBoxDenom_pos (h i).1 (h i).2) (by norm_num)
    have hhi := (hbox i).2
    rw [← dataScaleInvMap_one h i, dataScaleInvMap_def, dataScaleInvMap_def] at hhi
    exact sub_le_sub_iff_right _ |>.mp (le_of_mul_le_mul_left hhi hpos)

/-- Every point in the coordinatewise data box `[xMin, xMax]` belongs to the 25%-buffered
bounding box. -/
theorem data_box_subset_buffered_box {n : ℕ} (xMin xMax : Fin n → ℝ) (i : Fin n) :
    Set.Icc (xMin i) (xMax i) ⊆
      Set.Icc (xMin i - |xMin i| / 4) (xMax i + |xMax i| / 4) := by
  intro x ⟨hx0, hx1⟩
  have ha : 0 ≤ |xMin i| / 4 := div_nonneg (abs_nonneg _) (by norm_num)
  have hb : 0 ≤ |xMax i| / 4 := div_nonneg (abs_nonneg _) (by norm_num)
  exact ⟨by linarith, by linarith⟩

end Papers.arxiv_2604_26933
