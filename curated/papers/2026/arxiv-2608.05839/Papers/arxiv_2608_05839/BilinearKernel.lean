module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Alexander Auras, Martin Burger, Samira Kabri,
Michael Moeller, Michael Schopf-Kuester, "A neural operator view on U-Nets for inverse imaging
problems", arXiv:2608.05839 (v1, 2026-08-06), https://arxiv.org/abs/2608.05839v1. Original paper
copyright (c) 2026 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (Section 5 of
CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by
the original authors is implied. See README.md. -/

public import Papers.arxiv_2608_05839.DiscreteConvolution

import Mathlib.Topology.ContinuousOn

/-!
# Bilinear Interpolation of Local Kernels

Formalization of Subsection 3.2 ("Interpolating local kernels")
of Alexander Auras, Martin Burger, Samira Kabri, Michael Moeller, and Michael Schopf-Kuester,
*A neural operator view on U-Nets for inverse imaging problems* (`arXiv:2608.05839v1`):

1. **Piecewise linear and bilinear kernel interpolation (`\eqref{aa_eq:bilinInterp}`)**:
   - Elementary cell formulas `linCell` and `bilinCell` on `[x₀, x₁]` and `[x₀, x₁] × [y₀, y₁]`.
   - Global 1D piecewise-linear interpolation `piecewiseLinear1D` and 2D piecewise-bilinear
     interpolation `bilinKernelInterp`, vanishing outside `(xGrid 0, xGrid (m - 1))` and
     `(xGrid 0, xGrid (m - 1))²`, together with discrete sampling `sampleBilinKernel`.
   - Cell agreement, compact support and discrete convolution sparsity, interior continuity on
     `(xGrid 0, xGrid (m - 1))²`, global continuity on `ℝ × ℝ` under zero boundary values, and
     convex combination bounds.
2. **Exact reproduction of bilinear polynomials (`\eqref{aa_eq:bilinPoly}`)**:
   - `bilinPoly a b c d x y = a * x + b * y + c * x * y + d`.
   - Exact cell identity `bilinCell_bilinPoly`, interior reproduction
     `bilinKernelInterp_eq_bilinPoly_of_strictMono`, and unique determination of `(a, b, c, d)`
     from the four corner values on any non-degenerate rectangle.
3. **Dirac / identity-kernel failure under bilinear interpolation**:
   - `diracKernelGrid m xGrid` taking value `m ^ 2` at `(0, 0)` and `0` elsewhere.
   - Peak height deficit (`bilinKernelInterp ... ≤ m ^ 2 < n ^ 2` for `m < n`) and positive mass
     spreading onto neighboring quadrants (`bilinKernelInterp_diracKernelGrid_pos_of_pos`),
     illustrated on the canonical 3-point grid `stdThreePointGrid = ![-1/2, 0, 1/2]`.

## Main declarations

* `Papers.arxiv_2608_05839.linCell`, `Papers.arxiv_2608_05839.bilinCell`
* `Papers.arxiv_2608_05839.piecewiseLinear1D`, `Papers.arxiv_2608_05839.bilinKernelInterp`,
  `Papers.arxiv_2608_05839.sampleBilinKernel`
* `Papers.arxiv_2608_05839.bilinKernelInterp_eq_bilinCell`,
  `Papers.arxiv_2608_05839.support_bilinKernelInterp_subset`,
  `Papers.arxiv_2608_05839.continuousOn_bilinKernelInterp_Ioo`,
  `Papers.arxiv_2608_05839.continuous_bilinKernelInterp_of_boundary_zero`,
  `Papers.arxiv_2608_05839.bilinKernelInterp_le_sup`
* `Papers.arxiv_2608_05839.bilinPoly`, `Papers.arxiv_2608_05839.bilinCell_bilinPoly`,
  `Papers.arxiv_2608_05839.bilinKernelInterp_eq_bilinPoly_of_strictMono`,
  `Papers.arxiv_2608_05839.bilinPoly_params_unique`,
  `Papers.arxiv_2608_05839.existsUnique_bilinPoly_params`
* `Papers.arxiv_2608_05839.diracKernelGrid`,
  `Papers.arxiv_2608_05839.bilinKernelInterp_diracKernelGrid_le_sq`,
  `Papers.arxiv_2608_05839.bilinKernelInterp_diracKernelGrid_lt_sq`,
  `Papers.arxiv_2608_05839.bilinKernelInterp_diracKernelGrid_pos_of_pos`,
  `Papers.arxiv_2608_05839.stdThreePointGrid`

## Source correspondence

* `main.tex` (Subsection 3.2):
  - `\eqref{aa_eq:bilinInterp}` and compact support: `linCell`, `bilinCell`,
    `piecewiseLinear1D`, `bilinKernelInterp`, `sampleBilinKernel`,
    `bilinKernelInterp_eq_bilinCell`, `support_bilinKernelInterp_subset`,
    `continuousOn_bilinKernelInterp_Ioo`, `continuous_bilinKernelInterp_of_boundary_zero`,
    `bilinKernelInterp_le_sup`.
  - `\eqref{aa_eq:bilinPoly}` and unique determination: `bilinPoly`, `bilinCell_bilinPoly`,
    `bilinKernelInterp_eq_bilinPoly_of_strictMono`, `bilinPoly_params_unique`,
    `existsUnique_bilinPoly_params`.
  - Discretized identity kernel $k^n$ and peak deficit / spreading: `diracKernelGrid`,
    `bilinKernelInterp_diracKernelGrid_le_sq`, `bilinKernelInterp_diracKernelGrid_lt_sq`,
    `bilinKernelInterp_diracKernelGrid_pos_of_pos`, `stdThreePointGrid`.

## Formalization Notes

None.
-/

public section

open scoped BigOperators

namespace Papers.arxiv_2608_05839

/-! ### 1. Elementary Linear and Bilinear Cell Interpolation (`\eqref{aa_eq:bilinInterp}`) -/

section CellInterpolation

/-- Elementary two-point linear interpolation on `[x₀, x₁]` with endpoint values `v₀, v₁`. -/
noncomputable def linCell (x₀ x₁ v₀ v₁ x : ℝ) : ℝ :=
  (1 - (x - x₀) / (x₁ - x₀)) * v₀ + ((x - x₀) / (x₁ - x₀)) * v₁
theorem linCell_def (x₀ x₁ v₀ v₁ : ℝ) :
    linCell x₀ x₁ v₀ v₁ =
      fun x ↦ (1 - (x - x₀) / (x₁ - x₀)) * v₀ + ((x - x₀) / (x₁ - x₀)) * v₁ := by rfl
@[simp, grind =] theorem linCell_apply (x₀ x₁ v₀ v₁ x : ℝ) :
    linCell x₀ x₁ v₀ v₁ x =
      (1 - (x - x₀) / (x₁ - x₀)) * v₀ + ((x - x₀) / (x₁ - x₀)) * v₁ := by rfl

/-- Elementary four-corner bilinear interpolation formula (`\eqref{aa_eq:bilinInterp}`) on
`[x₀, x₁] × [y₀, y₁]` with corner values `k₀₀, k₁₀, k₀₁, k₁₁`. -/
noncomputable def bilinCell (x₀ x₁ y₀ y₁ k₀₀ k₁₀ k₀₁ k₁₁ x y : ℝ) : ℝ :=
  (1 - (x - x₀) / (x₁ - x₀)) * (1 - (y - y₀) / (y₁ - y₀)) * k₀₀ +
    ((x - x₀) / (x₁ - x₀)) * (1 - (y - y₀) / (y₁ - y₀)) * k₁₀ +
    (1 - (x - x₀) / (x₁ - x₀)) * ((y - y₀) / (y₁ - y₀)) * k₀₁ +
    ((x - x₀) / (x₁ - x₀)) * ((y - y₀) / (y₁ - y₀)) * k₁₁
theorem bilinCell_def (x₀ x₁ y₀ y₁ k₀₀ k₁₀ k₀₁ k₁₁ : ℝ) :
    bilinCell x₀ x₁ y₀ y₁ k₀₀ k₁₀ k₀₁ k₁₁ = fun x y ↦
      (1 - (x - x₀) / (x₁ - x₀)) * (1 - (y - y₀) / (y₁ - y₀)) * k₀₀ +
        ((x - x₀) / (x₁ - x₀)) * (1 - (y - y₀) / (y₁ - y₀)) * k₁₀ +
        (1 - (x - x₀) / (x₁ - x₀)) * ((y - y₀) / (y₁ - y₀)) * k₀₁ +
        ((x - x₀) / (x₁ - x₀)) * ((y - y₀) / (y₁ - y₀)) * k₁₁ := by rfl
@[simp, grind =] theorem bilinCell_apply (x₀ x₁ y₀ y₁ k₀₀ k₁₀ k₀₁ k₁₁ x y : ℝ) :
    bilinCell x₀ x₁ y₀ y₁ k₀₀ k₁₀ k₀₁ k₁₁ x y =
      (1 - (x - x₀) / (x₁ - x₀)) * (1 - (y - y₀) / (y₁ - y₀)) * k₀₀ +
        ((x - x₀) / (x₁ - x₀)) * (1 - (y - y₀) / (y₁ - y₀)) * k₁₀ +
        (1 - (x - x₀) / (x₁ - x₀)) * ((y - y₀) / (y₁ - y₀)) * k₀₁ +
        ((x - x₀) / (x₁ - x₀)) * ((y - y₀) / (y₁ - y₀)) * k₁₁ := by rfl

theorem bilinCell_eq_linCell (x₀ x₁ y₀ y₁ k₀₀ k₁₀ k₀₁ k₁₁ x y : ℝ) :
    bilinCell x₀ x₁ y₀ y₁ k₀₀ k₁₀ k₀₁ k₁₁ x y =
      linCell x₀ x₁ (linCell y₀ y₁ k₀₀ k₀₁ y) (linCell y₀ y₁ k₁₀ k₁₁ y) x := by
  simp only [bilinCell_apply, linCell_apply]; ring

theorem linCell_left (x₀ x₁ v₀ v₁ : ℝ) : linCell x₀ x₁ v₀ v₁ x₀ = v₀ := by
  simp [linCell_apply]

theorem linCell_right {x₀ x₁ : ℝ} (hx : x₀ ≠ x₁) (v₀ v₁ : ℝ) :
    linCell x₀ x₁ v₀ v₁ x₁ = v₁ := by
  have hx' : x₁ - x₀ ≠ 0 := sub_ne_zero.mpr hx.symm
  simp [linCell_apply, div_self hx']

theorem linCell_zero (x₀ x₁ x : ℝ) : linCell x₀ x₁ 0 0 x = 0 := by
  simp [linCell_apply]

theorem linCell_const (x₀ x₁ c x : ℝ) : linCell x₀ x₁ c c x = c := by
  simp only [linCell_apply]; ring

theorem linCell_bounds {x₀ x₁ v₀ v₁ x : ℝ} (hx : x₀ < x₁) (hx0 : x₀ ≤ x) (hx1 : x ≤ x₁) :
    min v₀ v₁ ≤ linCell x₀ x₁ v₀ v₁ x ∧ linCell x₀ x₁ v₀ v₁ x ≤ max v₀ v₁ := by
  have hdx : 0 < x₁ - x₀ := sub_pos.mpr hx
  have ht0 : 0 ≤ (x - x₀) / (x₁ - x₀) := div_nonneg (sub_nonneg.mpr hx0) hdx.le
  have ht1 : (x - x₀) / (x₁ - x₀) ≤ 1 := (div_le_one hdx).mpr (sub_le_sub_right hx1 x₀)
  have hs0 : 0 ≤ 1 - (x - x₀) / (x₁ - x₀) := sub_nonneg.mpr ht1
  have hmin : min v₀ v₁ ≤ v₀ ∧ min v₀ v₁ ≤ v₁ := ⟨min_le_left _ _, min_le_right _ _⟩
  have hmax : v₀ ≤ max v₀ v₁ ∧ v₁ ≤ max v₀ v₁ := ⟨le_max_left _ _, le_max_right _ _⟩
  refine ⟨?_, ?_⟩
  · have h1 := mul_le_mul_of_nonneg_left hmin.1 hs0
    have h2 := mul_le_mul_of_nonneg_left hmin.2 ht0
    linarith [linCell_apply x₀ x₁ v₀ v₁ x]
  · have h1 := mul_le_mul_of_nonneg_left hmax.1 hs0
    have h2 := mul_le_mul_of_nonneg_left hmax.2 ht0
    linarith [linCell_apply x₀ x₁ v₀ v₁ x]

theorem continuous_linCell (x₀ x₁ v₀ v₁ : ℝ) : Continuous (linCell x₀ x₁ v₀ v₁) := by
  unfold linCell; fun_prop

theorem continuous_bilinCell (x₀ x₁ y₀ y₁ k₀₀ k₁₀ k₀₁ k₁₁ : ℝ) :
    Continuous (fun p : ℝ × ℝ ↦ bilinCell x₀ x₁ y₀ y₁ k₀₀ k₁₀ k₀₁ k₁₁ p.1 p.2) := by
  unfold bilinCell; fun_prop

theorem bilinCell_left_bottom (x₀ x₁ y₀ y₁ k₀₀ k₁₀ k₀₁ k₁₁ : ℝ) :
    bilinCell x₀ x₁ y₀ y₁ k₀₀ k₁₀ k₀₁ k₁₁ x₀ y₀ = k₀₀ := by
  simp [bilinCell_apply]

theorem bilinCell_right_bottom {x₀ x₁ : ℝ} (hx : x₀ ≠ x₁) (y₀ y₁ k₀₀ k₁₀ k₀₁ k₁₁ : ℝ) :
    bilinCell x₀ x₁ y₀ y₁ k₀₀ k₁₀ k₀₁ k₁₁ x₁ y₀ = k₁₀ := by
  have hx' : x₁ - x₀ ≠ 0 := sub_ne_zero.mpr hx.symm
  simp [bilinCell_apply, div_self hx']

theorem bilinCell_left_top (x₀ x₁ : ℝ) {y₀ y₁ : ℝ} (hy : y₀ ≠ y₁) (k₀₀ k₁₀ k₀₁ k₁₁ : ℝ) :
    bilinCell x₀ x₁ y₀ y₁ k₀₀ k₁₀ k₀₁ k₁₁ x₀ y₁ = k₀₁ := by
  have hy' : y₁ - y₀ ≠ 0 := sub_ne_zero.mpr hy.symm
  simp [bilinCell_apply, div_self hy']

theorem bilinCell_right_top {x₀ x₁ y₀ y₁ : ℝ} (hx : x₀ ≠ x₁) (hy : y₀ ≠ y₁)
    (k₀₀ k₁₀ k₀₁ k₁₁ : ℝ) :
    bilinCell x₀ x₁ y₀ y₁ k₀₀ k₁₀ k₀₁ k₁₁ x₁ y₁ = k₁₁ := by
  have hx' : x₁ - x₀ ≠ 0 := sub_ne_zero.mpr hx.symm
  have hy' : y₁ - y₀ ≠ 0 := sub_ne_zero.mpr hy.symm
  simp [bilinCell_apply, div_self hx', div_self hy']

theorem bilinCell_zero (x₀ x₁ y₀ y₁ x y : ℝ) :
    bilinCell x₀ x₁ y₀ y₁ 0 0 0 0 x y = 0 := by
  simp [bilinCell_apply]

theorem bilinCell_const (x₀ x₁ y₀ y₁ c x y : ℝ) :
    bilinCell x₀ x₁ y₀ y₁ c c c c x y = c := by
  simp only [bilinCell_apply]; ring

end CellInterpolation

/-! ### 2. Piecewise Linear and Bilinear Kernel Interpolation (`\eqref{aa_eq:bilinInterp}`) -/

section PiecewiseBilinear

/-- Left cell index `i < m - 1` locating `x` on grid `xGrid : Fin m → ℝ`. -/
noncomputable def gridCellIdx {m : ℕ} (xGrid : Fin m → ℝ) (x : ℝ) : ℕ :=
  let S := (Finset.range (m - 1)).filter
    (fun i ↦ if hi : i < m then xGrid ⟨i, hi⟩ ≤ x else False)
  if hS : S.Nonempty then S.max' hS else 0

private lemma gridCellIdx_spec {m : ℕ} {xGrid : Fin m → ℝ}
    {x : ℝ} (hm : 0 < m) (hx0 : xGrid ⟨0, hm⟩ < x)
    (hx1 : x < xGrid ⟨m - 1, Nat.sub_lt hm zero_lt_one⟩) :
    ∃ (hi : gridCellIdx xGrid x + 1 < m),
      xGrid ⟨gridCellIdx xGrid x, by omega⟩ ≤ x ∧
        x ≤ xGrid ⟨gridCellIdx xGrid x + 1, hi⟩ := by
  have hm1 : 0 < m - 1 := by
    by_contra h0
    have heq : (⟨0, hm⟩ : Fin m) = ⟨m - 1, Nat.sub_lt hm zero_lt_one⟩ := by
      ext; dsimp only; omega
    rw [heq] at hx0
    linarith
  let S := (Finset.range (m - 1)).filter
    (fun i ↦ if hi : i < m then xGrid ⟨i, hi⟩ ≤ x else False)
  have hS : S.Nonempty := ⟨0, Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr hm1, by simp [hm, hx0.le]⟩⟩
  have hidx : gridCellIdx xGrid x = S.max' hS := by
    dsimp only [gridCellIdx]
    split_ifs with hne
    · rfl
    · exact (hne hS).elim
  have hmem : S.max' hS ∈ S := Finset.max'_mem S hS
  have hrange : S.max' hS < m - 1 := Finset.mem_range.mp (Finset.mem_filter.mp hmem).1
  have hi : gridCellIdx xGrid x + 1 < m := by omega
  refine ⟨hi, ?_, ?_⟩
  · have hcond := (Finset.mem_filter.mp hmem).2
    simp only [show S.max' hS < m by omega, ↓reduceDIte] at hcond
    simpa only [hidx] using hcond
  · by_cases htop : gridCellIdx xGrid x + 1 = m - 1
    · have heq : (⟨gridCellIdx xGrid x + 1, hi⟩ : Fin m) =
          ⟨m - 1, Nat.sub_lt hm zero_lt_one⟩ := by
        ext; exact htop
      rw [heq]; exact hx1.le
    · by_contra hgt
      push Not at hgt
      have hmem' : gridCellIdx xGrid x + 1 ∈ S := Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr (by omega), by simp [hi, hgt.le]⟩
      have hle : gridCellIdx xGrid x + 1 ≤ S.max' hS := Finset.le_max' S _ hmem'
      omega

/-- One-dimensional piecewise-linear interpolation of `vals : Fin m → ℝ` on grid nodes
`xGrid : Fin m → ℝ`, vanishing outside `(xGrid 0, xGrid (m - 1))`. -/
noncomputable def piecewiseLinear1D (m : ℕ) (xGrid : Fin m → ℝ) (vals : Fin m → ℝ) (x : ℝ) : ℝ :=
  if hm : 0 < m then
    if xGrid ⟨0, hm⟩ < x ∧ x < xGrid ⟨m - 1, Nat.sub_lt hm zero_lt_one⟩ then
      let i := gridCellIdx xGrid x
      if hi : i + 1 < m then
        linCell (xGrid ⟨i, by omega⟩) (xGrid ⟨i + 1, hi⟩)
          (vals ⟨i, by omega⟩) (vals ⟨i + 1, hi⟩) x
      else 0
    else 0
  else 0
theorem piecewiseLinear1D_def (m : ℕ) (xGrid : Fin m → ℝ) (vals : Fin m → ℝ) :
    piecewiseLinear1D m xGrid vals = fun x ↦
      if hm : 0 < m then
        if xGrid ⟨0, hm⟩ < x ∧ x < xGrid ⟨m - 1, Nat.sub_lt hm zero_lt_one⟩ then
          let i := gridCellIdx xGrid x
          if hi : i + 1 < m then
            linCell (xGrid ⟨i, by omega⟩) (xGrid ⟨i + 1, hi⟩)
              (vals ⟨i, by omega⟩) (vals ⟨i + 1, hi⟩) x
          else 0
        else 0
      else 0 := by rfl
@[simp, grind =] theorem piecewiseLinear1D_apply (m : ℕ) (xGrid : Fin m → ℝ)
    (vals : Fin m → ℝ) (x : ℝ) :
    piecewiseLinear1D m xGrid vals x =
      if hm : 0 < m then
        if xGrid ⟨0, hm⟩ < x ∧ x < xGrid ⟨m - 1, Nat.sub_lt hm zero_lt_one⟩ then
          let i := gridCellIdx xGrid x
          if hi : i + 1 < m then
            linCell (xGrid ⟨i, by omega⟩) (xGrid ⟨i + 1, hi⟩)
              (vals ⟨i, by omega⟩) (vals ⟨i + 1, hi⟩) x
          else 0
        else 0
      else 0 := by rfl

/-- Piecewise bilinear interpolation (`\eqref{aa_eq:bilinInterp}`) of a discrete kernel
`kTilde : Fin m → Fin m → ℝ` on grid nodes `xGrid : Fin m → ℝ`, vanishing outside
`(xGrid 0, xGrid (m - 1))²`. -/
noncomputable def bilinKernelInterp (m : ℕ) (xGrid : Fin m → ℝ)
    (kTilde : Fin m → Fin m → ℝ) (x y : ℝ) : ℝ :=
  if hm : 0 < m then
    if xGrid ⟨0, hm⟩ < x ∧ x < xGrid ⟨m - 1, Nat.sub_lt hm zero_lt_one⟩ ∧
        xGrid ⟨0, hm⟩ < y ∧ y < xGrid ⟨m - 1, Nat.sub_lt hm zero_lt_one⟩ then
      let i := gridCellIdx xGrid x
      let j := gridCellIdx xGrid y
      if hij : i + 1 < m ∧ j + 1 < m then
        bilinCell (xGrid ⟨i, by omega⟩) (xGrid ⟨i + 1, hij.1⟩)
          (xGrid ⟨j, by omega⟩) (xGrid ⟨j + 1, hij.2⟩)
          (kTilde ⟨i, by omega⟩ ⟨j, by omega⟩)
          (kTilde ⟨i + 1, hij.1⟩ ⟨j, by omega⟩)
          (kTilde ⟨i, by omega⟩ ⟨j + 1, hij.2⟩)
          (kTilde ⟨i + 1, hij.1⟩ ⟨j + 1, hij.2⟩) x y
      else 0
    else 0
  else 0
theorem bilinKernelInterp_def (m : ℕ) (xGrid : Fin m → ℝ) (kTilde : Fin m → Fin m → ℝ) :
    bilinKernelInterp m xGrid kTilde = fun x y ↦
      if hm : 0 < m then
        if xGrid ⟨0, hm⟩ < x ∧ x < xGrid ⟨m - 1, Nat.sub_lt hm zero_lt_one⟩ ∧
            xGrid ⟨0, hm⟩ < y ∧ y < xGrid ⟨m - 1, Nat.sub_lt hm zero_lt_one⟩ then
          let i := gridCellIdx xGrid x
          let j := gridCellIdx xGrid y
          if hij : i + 1 < m ∧ j + 1 < m then
            bilinCell (xGrid ⟨i, by omega⟩) (xGrid ⟨i + 1, hij.1⟩)
              (xGrid ⟨j, by omega⟩) (xGrid ⟨j + 1, hij.2⟩)
              (kTilde ⟨i, by omega⟩ ⟨j, by omega⟩)
              (kTilde ⟨i + 1, hij.1⟩ ⟨j, by omega⟩)
              (kTilde ⟨i, by omega⟩ ⟨j + 1, hij.2⟩)
              (kTilde ⟨i + 1, hij.1⟩ ⟨j + 1, hij.2⟩) x y
          else 0
        else 0
      else 0 := by rfl
@[simp, grind =] theorem bilinKernelInterp_apply (m : ℕ) (xGrid : Fin m → ℝ)
    (kTilde : Fin m → Fin m → ℝ) (x y : ℝ) :
    bilinKernelInterp m xGrid kTilde x y =
      if hm : 0 < m then
        if xGrid ⟨0, hm⟩ < x ∧ x < xGrid ⟨m - 1, Nat.sub_lt hm zero_lt_one⟩ ∧
            xGrid ⟨0, hm⟩ < y ∧ y < xGrid ⟨m - 1, Nat.sub_lt hm zero_lt_one⟩ then
          let i := gridCellIdx xGrid x
          let j := gridCellIdx xGrid y
          if hij : i + 1 < m ∧ j + 1 < m then
            bilinCell (xGrid ⟨i, by omega⟩) (xGrid ⟨i + 1, hij.1⟩)
              (xGrid ⟨j, by omega⟩) (xGrid ⟨j + 1, hij.2⟩)
              (kTilde ⟨i, by omega⟩ ⟨j, by omega⟩)
              (kTilde ⟨i + 1, hij.1⟩ ⟨j, by omega⟩)
              (kTilde ⟨i, by omega⟩ ⟨j + 1, hij.2⟩)
              (kTilde ⟨i + 1, hij.1⟩ ⟨j + 1, hij.2⟩) x y
          else 0
        else 0
      else 0 := by rfl

/-- Tensor-product decomposition of 2D piecewise bilinear interpolation into two nested 1D
piecewise linear interpolations. -/
theorem bilinKernelInterp_eq_piecewiseLinear1D (m : ℕ) (xGrid : Fin m → ℝ)
    (kTilde : Fin m → Fin m → ℝ) (x y : ℝ) :
    bilinKernelInterp m xGrid kTilde x y =
      piecewiseLinear1D m xGrid
        (fun i ↦ piecewiseLinear1D m xGrid (fun j ↦ kTilde i j) y) x := by
  by_cases hm : 0 < m
  · by_cases hx : xGrid ⟨0, hm⟩ < x ∧ x < xGrid ⟨m - 1, Nat.sub_lt hm zero_lt_one⟩
    · by_cases hy : xGrid ⟨0, hm⟩ < y ∧ y < xGrid ⟨m - 1, Nat.sub_lt hm zero_lt_one⟩
      · by_cases hi : gridCellIdx xGrid x + 1 < m
        · by_cases hj : gridCellIdx xGrid y + 1 < m
          · simp only [bilinKernelInterp_apply, piecewiseLinear1D_apply, hm, hx.1, hx.2, hy.1,
              hy.2, hi, hj, and_self, ↓reduceDIte, ↓reduceIte]
            exact bilinCell_eq_linCell _ _ _ _ _ _ _ _ x y
          · simp [bilinKernelInterp_apply, piecewiseLinear1D_apply, hm, hx.1, hx.2, hy.1, hy.2,
              hi, hj]
        · simp [bilinKernelInterp_apply, piecewiseLinear1D_apply, hm, hx.1, hx.2, hy.1, hy.2, hi]
      · simp [bilinKernelInterp_apply, piecewiseLinear1D_apply, hm, hx.1, hx.2, hy]
    · simp only [bilinKernelInterp_apply, piecewiseLinear1D_apply, hm, ↓reduceDIte]
      rw [ite_eq_right_iff.mpr fun h ↦ absurd ⟨h.1, h.2.1⟩ hx,
        ite_eq_right_iff.mpr fun h ↦ absurd h hx]
  · simp only [bilinKernelInterp_apply, piecewiseLinear1D_apply, hm, ↓reduceDIte]

/-- Agreement of `piecewiseLinear1D` with `linCell` on every cell `[xGrid i, xGrid (i + 1)]`
inside `(xGrid 0, xGrid (m - 1))`. -/
theorem piecewiseLinear1D_eq_linCell {m : ℕ} {xGrid : Fin m → ℝ} (hmono : StrictMono xGrid)
    (vals : Fin m → ℝ) {i : ℕ} (hi : i + 1 < m) {x : ℝ}
    (hx0 : xGrid ⟨0, by omega⟩ < x) (hx1 : x < xGrid ⟨m - 1, by omega⟩)
    (hxi : xGrid ⟨i, by omega⟩ ≤ x) (hxip1 : x ≤ xGrid ⟨i + 1, hi⟩) :
    piecewiseLinear1D m xGrid vals x =
      linCell (xGrid ⟨i, by omega⟩) (xGrid ⟨i + 1, hi⟩)
        (vals ⟨i, by omega⟩) (vals ⟨i + 1, hi⟩) x := by
  have hm : 0 < m := by omega
  obtain ⟨hi', hxi', hxip1'⟩ := gridCellIdx_spec hm hx0 hx1
  have hbox : xGrid ⟨0, hm⟩ < x ∧ x < xGrid ⟨m - 1, Nat.sub_lt hm zero_lt_one⟩ := ⟨hx0, hx1⟩
  simp only [piecewiseLinear1D_apply, hm, hbox, hi', and_self, ↓reduceDIte, ↓reduceIte]
  let S := (Finset.range (m - 1)).filter
    (fun r ↦ if hr : r < m then xGrid ⟨r, hr⟩ ≤ x else False)
  have hS : S.Nonempty := ⟨i, Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr (by omega), by simp [show i < m by omega, hxi]⟩⟩
  have hidx : gridCellIdx xGrid x = S.max' hS := by
    change (if hS : S.Nonempty then S.max' hS else 0) = S.max' hS
    exact dite_eq_left hS
  have hle : i ≤ gridCellIdx xGrid x := by
    rw [hidx]
    exact Finset.le_max' S i (Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (by omega), by simp [show i < m by omega, hxi]⟩)
  rcases eq_or_lt_of_le hle with rfl | hlt
  · rfl
  · have hstep : xGrid ⟨i + 1, hi⟩ ≤ xGrid ⟨gridCellIdx xGrid x, by omega⟩ :=
      hmono.monotone (Fin.mk_le_mk.mpr (by omega))
    have hxeq1 : x = xGrid ⟨gridCellIdx xGrid x, by omega⟩ := le_antisymm (hstep.trans' hxip1) hxi'
    have hxeq2 : x = xGrid ⟨i + 1, hi⟩ := le_antisymm hxip1 (hxi'.trans' hstep)
    have hfin : (⟨i + 1, hi⟩ : Fin m) = ⟨gridCellIdx xGrid x, by omega⟩ :=
      hmono.injective (hxeq2.symm.trans hxeq1)
    have hval : vals ⟨i + 1, hi⟩ = vals ⟨gridCellIdx xGrid x, by omega⟩ := congrArg vals hfin
    have hxne : xGrid ⟨i + 1, hi⟩ - xGrid ⟨i, by omega⟩ ≠ 0 :=
      sub_ne_zero.mpr (hmono.injective.ne (by simp))
    have hnum1 : x - xGrid ⟨gridCellIdx xGrid x, by omega⟩ = 0 := sub_eq_zero.mpr hxeq1
    have hnum2 : x - xGrid ⟨i, by omega⟩ = xGrid ⟨i + 1, hi⟩ - xGrid ⟨i, by omega⟩ :=
      congrArg (· - xGrid ⟨i, by omega⟩) hxeq2
    have hfrac2 : (x - xGrid ⟨i, by omega⟩) /
        (xGrid ⟨i + 1, hi⟩ - xGrid ⟨i, by omega⟩) = 1 :=
      (congrArg (· / (xGrid ⟨i + 1, hi⟩ - xGrid ⟨i, by omega⟩)) hnum2).trans (div_self hxne)
    rw [linCell_apply, linCell_apply, hnum1, hfrac2, hval]
    ring

/-- Cell formula agreement: on `[xGrid i, xGrid (i + 1)] × [xGrid j, xGrid (j + 1)]` inside
`(xGrid 0, xGrid (m - 1))²`, `bilinKernelInterp` equals `bilinCell`. -/
theorem bilinKernelInterp_eq_bilinCell {m : ℕ} {xGrid : Fin m → ℝ} (hmono : StrictMono xGrid)
    (kTilde : Fin m → Fin m → ℝ) {i j : ℕ} (hi : i + 1 < m) (hj : j + 1 < m) {x y : ℝ}
    (hx0 : xGrid ⟨0, by omega⟩ < x) (hx1 : x < xGrid ⟨m - 1, by omega⟩)
    (hy0 : xGrid ⟨0, by omega⟩ < y) (hy1 : y < xGrid ⟨m - 1, by omega⟩)
    (hxi : xGrid ⟨i, by omega⟩ ≤ x) (hxip1 : x ≤ xGrid ⟨i + 1, hi⟩)
    (hyj : xGrid ⟨j, by omega⟩ ≤ y) (hyjp1 : y ≤ xGrid ⟨j + 1, hj⟩) :
    bilinKernelInterp m xGrid kTilde x y =
      bilinCell (xGrid ⟨i, by omega⟩) (xGrid ⟨i + 1, hi⟩)
        (xGrid ⟨j, by omega⟩) (xGrid ⟨j + 1, hj⟩)
        (kTilde ⟨i, by omega⟩ ⟨j, by omega⟩)
        (kTilde ⟨i + 1, hi⟩ ⟨j, by omega⟩)
        (kTilde ⟨i, by omega⟩ ⟨j + 1, hj⟩)
        (kTilde ⟨i + 1, hi⟩ ⟨j + 1, hj⟩) x y := by
  rw [bilinKernelInterp_eq_piecewiseLinear1D,
    piecewiseLinear1D_eq_linCell hmono _ hi hx0 hx1 hxi hxip1,
    piecewiseLinear1D_eq_linCell hmono _ hj hy0 hy1 hyj hyjp1,
    piecewiseLinear1D_eq_linCell hmono _ hj hy0 hy1 hyj hyjp1,
    bilinCell_eq_linCell]

/-- `bilinKernelInterp` vanishes outside `(xGrid 0, xGrid (m - 1))²`. -/
theorem bilinKernelInterp_eq_zero_of_not_mem {m : ℕ} (xGrid : Fin m → ℝ)
    (kTilde : Fin m → Fin m → ℝ) {x y : ℝ} (hm : 0 < m)
    (hnot : ¬ (xGrid ⟨0, hm⟩ < x ∧ x < xGrid ⟨m - 1, Nat.sub_lt hm zero_lt_one⟩ ∧
      xGrid ⟨0, hm⟩ < y ∧ y < xGrid ⟨m - 1, Nat.sub_lt hm zero_lt_one⟩)) :
    bilinKernelInterp m xGrid kTilde x y = 0 := by
  simp [bilinKernelInterp_apply, hm, hnot]

/-- Compact support of `bilinKernelInterp` inside `(xGrid 0, xGrid (m - 1))²`. -/
theorem support_bilinKernelInterp_subset {m : ℕ} (xGrid : Fin m → ℝ)
    (kTilde : Fin m → Fin m → ℝ) (hm : 0 < m) :
    Function.support (fun p : ℝ × ℝ ↦ bilinKernelInterp m xGrid kTilde p.1 p.2) ⊆
      Set.Ioo (xGrid ⟨0, hm⟩) (xGrid ⟨m - 1, Nat.sub_lt hm zero_lt_one⟩) ×ˢ
        Set.Ioo (xGrid ⟨0, hm⟩) (xGrid ⟨m - 1, Nat.sub_lt hm zero_lt_one⟩) := by
  intro p hp
  by_contra hnot
  apply hp
  apply bilinKernelInterp_eq_zero_of_not_mem xGrid kTilde hm
  intro hmem
  exact hnot ⟨⟨hmem.1, hmem.2.1⟩, ⟨hmem.2.2.1, hmem.2.2.2⟩⟩

/-- When `xGrid` lies in `[0, 1]`, `bilinKernelInterp` is supported inside `(0, 1)²`. -/
theorem support_bilinKernelInterp_subset_unit {m : ℕ} (xGrid : Fin m → ℝ)
    (kTilde : Fin m → Fin m → ℝ) (hm : 0 < m)
    (h0 : 0 ≤ xGrid ⟨0, hm⟩) (h1 : xGrid ⟨m - 1, Nat.sub_lt hm zero_lt_one⟩ ≤ 1) :
    Function.support (fun p : ℝ × ℝ ↦ bilinKernelInterp m xGrid kTilde p.1 p.2) ⊆
      Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1 := by
  refine (support_bilinKernelInterp_subset xGrid kTilde hm).trans ?_
  exact Set.prod_mono (Set.Ioo_subset_Ioo h0 h1) (Set.Ioo_subset_Ioo h0 h1)

/-- When `xGrid` lies in `[-1/2, 1/2]`, `bilinKernelInterp` is supported inside `omegaSet`. -/
theorem support_bilinKernelInterp_subset_omegaSet {m : ℕ} (xGrid : Fin m → ℝ)
    (kTilde : Fin m → Fin m → ℝ) (hm : 0 < m)
    (h0 : -1 / 2 ≤ xGrid ⟨0, hm⟩) (h1 : xGrid ⟨m - 1, Nat.sub_lt hm zero_lt_one⟩ ≤ 1 / 2)
    {x : EuclideanSpace ℝ (Fin 2)}
    (hx : bilinKernelInterp m xGrid kTilde (x 0) (x 1) ≠ 0) :
    x ∈ omegaSet := by
  have hx' : (x 0, x 1) ∈
      Function.support (fun p : ℝ × ℝ ↦ bilinKernelInterp m xGrid kTilde p.1 p.2) := hx
  have hmem := support_bilinKernelInterp_subset xGrid kTilde hm hx'
  rw [mem_omegaSet]
  exact ⟨Set.Ioo_subset_Ioo h0 h1 hmem.1, Set.Ioo_subset_Ioo h0 h1 hmem.2⟩

/-- Discrete resolution-`n` grid sampling $k^n$ of the bilinearly interpolated kernel
`bilinKernelInterp m xGrid kTilde` (`\eqref{aa_eq:discreteIntegralApproximation}`). -/
noncomputable def sampleBilinKernel (m : ℕ) (xGrid : Fin m → ℝ)
    (kTilde : Fin m → Fin m → ℝ) (n : ℕ) (j : ℤ × ℤ) : ℝ :=
  bilinKernelInterp m xGrid kTilde ((j.1 : ℝ) / n) ((j.2 : ℝ) / n)
theorem sampleBilinKernel_def (m : ℕ) (xGrid : Fin m → ℝ)
    (kTilde : Fin m → Fin m → ℝ) (n : ℕ) :
    sampleBilinKernel m xGrid kTilde n =
      fun j ↦ bilinKernelInterp m xGrid kTilde ((j.1 : ℝ) / n) ((j.2 : ℝ) / n) := by rfl
@[simp, grind =] theorem sampleBilinKernel_apply (m : ℕ) (xGrid : Fin m → ℝ)
    (kTilde : Fin m → Fin m → ℝ) (n : ℕ) (j : ℤ × ℤ) :
    sampleBilinKernel m xGrid kTilde n j =
      bilinKernelInterp m xGrid kTilde ((j.1 : ℝ) / n) ((j.2 : ℝ) / n) := by rfl

theorem sampleBilinKernel_eq_sampleGrid (m : ℕ) (xGrid : Fin m → ℝ)
    (kTilde : Fin m → Fin m → ℝ) (n : ℕ) (j : ℤ × ℤ) :
    sampleBilinKernel m xGrid kTilde n j =
      sampleGrid (fun x : EuclideanSpace ℝ (Fin 2) ↦
        bilinKernelInterp m xGrid kTilde (x 0) (x 1)) n j := by
  simp [sampleBilinKernel_apply, sampleGrid_apply, gridPoint_apply_zero, gridPoint_apply_one]

/-- Discrete grid sparsity: `sampleBilinKernel` vanishes outside the local open support box
`(xGrid 0, xGrid (m - 1))²`. -/
theorem sampleBilinKernel_eq_zero_of_not_mem (m : ℕ) (xGrid : Fin m → ℝ)
    (kTilde : Fin m → Fin m → ℝ) (n : ℕ) {j : ℤ × ℤ} (hm : 0 < m)
    (hnot : ¬ (xGrid ⟨0, hm⟩ < (j.1 : ℝ) / n ∧
      (j.1 : ℝ) / n < xGrid ⟨m - 1, Nat.sub_lt hm zero_lt_one⟩ ∧
      xGrid ⟨0, hm⟩ < (j.2 : ℝ) / n ∧
      (j.2 : ℝ) / n < xGrid ⟨m - 1, Nat.sub_lt hm zero_lt_one⟩)) :
    sampleBilinKernel m xGrid kTilde n j = 0 :=
  bilinKernelInterp_eq_zero_of_not_mem xGrid kTilde hm hnot

/-- Discrete convolution with `sampleBilinKernel` restricts to the local support finset inside
`centeredBoxFinset n`. -/
theorem discConvZero_sampleBilinKernel_eq_sum_localBox (m n : ℕ) (xGrid : Fin m → ℝ)
    (kTilde : Fin m → Fin m → ℝ) (u : (ℤ × ℤ) → ℝ) (hm : 0 < m) (i : ℤ × ℤ) :
    discConvZero m n (sampleBilinKernel m xGrid kTilde n) u i =
      if i ∈ centeredBoxFinset n then
        ∑ j ∈ (centeredBoxFinset m).filter (fun j ↦
            xGrid ⟨0, hm⟩ < (j.1 : ℝ) / n ∧
              (j.1 : ℝ) / n < xGrid ⟨m - 1, Nat.sub_lt hm zero_lt_one⟩ ∧
              xGrid ⟨0, hm⟩ < (j.2 : ℝ) / n ∧
              (j.2 : ℝ) / n < xGrid ⟨m - 1, Nat.sub_lt hm zero_lt_one⟩),
          sampleBilinKernel m xGrid kTilde n j * zeroPadGrid n u (i - j)
      else 0 := by
  by_cases hi : i ∈ centeredBoxFinset n
  · simp only [discConvZero_apply, hi, ↓reduceIte]
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) fun j _ hj_not ↦ ?_
    simp only [Finset.mem_filter, not_and] at hj_not
    rw [sampleBilinKernel_eq_zero_of_not_mem m xGrid kTilde n hm (by grind), zero_mul]
  · simp [discConvZero_apply, hi]

end PiecewiseBilinear

/-! ### 3. Continuity and Convex Combination Bounds -/

section ContinuityAndBounds

private lemma isClosed_iUnion_finset {X : Type*} [TopologicalSpace X]
    {ι : Type*} (s : Finset ι) (A : ι → Set X) (hclosed : ∀ i ∈ s, IsClosed (A i)) :
    IsClosed (⋃ i ∈ s, A i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s' _ ih =>
    have hunion : (⋃ i ∈ insert a s', A i) = A a ∪ ⋃ i ∈ s', A i := by ext x; simp
    rw [hunion]
    exact (hclosed a (Finset.mem_insert_self a s')).union
      (ih fun i hi ↦ hclosed i (Finset.mem_insert_of_mem hi))

private lemma continuousOn_iUnion_of_isClosed {X : Type*} [TopologicalSpace X]
    {ι : Type*} (s : Finset ι) (A : ι → Set X) (f : X → ℝ)
    (hclosed : ∀ i ∈ s, IsClosed (A i)) (hcont : ∀ i ∈ s, ContinuousOn f (A i)) :
    ContinuousOn f (⋃ i ∈ s, A i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s' _ ih =>
    have hunion : (⋃ i ∈ insert a s', A i) = A a ∪ ⋃ i ∈ s', A i := by ext x; simp
    rw [hunion]
    refine ContinuousOn.union_of_isClosed
      (hcont a (Finset.mem_insert_self a s'))
      (ih (fun i hi ↦ hclosed i (Finset.mem_insert_of_mem hi))
        (fun i hi ↦ hcont i (Finset.mem_insert_of_mem hi)))
      (hclosed a (Finset.mem_insert_self a s')) ?_
    exact isClosed_iUnion_finset s' A fun i hi ↦ hclosed i (Finset.mem_insert_of_mem hi)

private lemma exists_cell_of_mem_Icc {m : ℕ} {xGrid : Fin m → ℝ} (hmono : StrictMono xGrid)
    (hm2 : 2 ≤ m) {x : ℝ} (hx0 : xGrid ⟨0, by omega⟩ ≤ x)
    (hxm : x ≤ xGrid ⟨m - 1, by omega⟩) :
    ∃ (i : ℕ) (hi : i + 1 < m), xGrid ⟨i, by omega⟩ ≤ x ∧ x ≤ xGrid ⟨i + 1, hi⟩ := by
  by_cases hxp0 : x = xGrid ⟨0, by omega⟩
  · exact ⟨0, by omega, le_of_eq hxp0.symm,
      (le_of_eq hxp0).trans (hmono.monotone (Fin.mk_le_mk.mpr (by omega)))⟩
  · by_cases hxpm : x = xGrid ⟨m - 1, by omega⟩
    · refine ⟨m - 2, by omega, ?_, ?_⟩
      · exact (hmono.monotone (Fin.mk_le_mk.mpr (by omega))).trans (le_of_eq hxpm.symm)
      · have heq : (⟨m - 2 + 1, by omega⟩ : Fin m) = ⟨m - 1, by omega⟩ := by
          ext; dsimp only; omega
        rw [heq]; exact le_of_eq hxpm
    · obtain ⟨hi, hxi, hxip1⟩ := gridCellIdx_spec (by omega)
        (lt_of_le_of_ne hx0 (Ne.symm hxp0)) (lt_of_le_of_ne hxm hxpm)
      exact ⟨gridCellIdx xGrid x, hi, hxi, hxip1⟩

/-- Interior continuity of `bilinKernelInterp` on `(xGrid 0, xGrid (m - 1))²`. -/
theorem continuousOn_bilinKernelInterp_Ioo {m : ℕ} {xGrid : Fin m → ℝ}
    (hmono : StrictMono xGrid) (kTilde : Fin m → Fin m → ℝ) (hm : 0 < m) :
    ContinuousOn (fun p : ℝ × ℝ ↦ bilinKernelInterp m xGrid kTilde p.1 p.2)
      (Set.Ioo (xGrid ⟨0, hm⟩) (xGrid ⟨m - 1, Nat.sub_lt hm zero_lt_one⟩) ×ˢ
        Set.Ioo (xGrid ⟨0, hm⟩) (xGrid ⟨m - 1, Nat.sub_lt hm zero_lt_one⟩)) := by
  rw [continuousOn_iff_continuous_domRestrict]
  refine continuous_iff_continuousAt.mpr fun ⟨p₀, hp₀⟩ ↦ ?_
  have hx₀ : xGrid ⟨0, hm⟩ < p₀.1 ∧ p₀.1 < xGrid ⟨m - 1, Nat.sub_lt hm zero_lt_one⟩ := hp₀.1
  have hy₀ : xGrid ⟨0, hm⟩ < p₀.2 ∧ p₀.2 < xGrid ⟨m - 1, Nat.sub_lt hm zero_lt_one⟩ := hp₀.2
  let B : Set (ℝ × ℝ) :=
    Set.Icc ((xGrid ⟨0, hm⟩ + p₀.1) / 2) ((p₀.1 + xGrid ⟨m - 1, Nat.sub_lt hm zero_lt_one⟩) / 2) ×ˢ
      Set.Icc ((xGrid ⟨0, hm⟩ + p₀.2) / 2) ((p₀.2 + xGrid ⟨m - 1, Nat.sub_lt hm zero_lt_one⟩) / 2)
  let cells := Finset.range (m - 1) ×ˢ Finset.range (m - 1)
  let R : ℕ × ℕ → Set (ℝ × ℝ) := fun ij ↦
    if hij : ij.1 + 1 < m ∧ ij.2 + 1 < m then
      (Set.Icc (xGrid ⟨ij.1, by omega⟩) (xGrid ⟨ij.1 + 1, hij.1⟩) ×ˢ
        Set.Icc (xGrid ⟨ij.2, by omega⟩) (xGrid ⟨ij.2 + 1, hij.2⟩)) ∩ B
    else ∅
  have hcell_lt : ∀ ij ∈ cells, ij.1 + 1 < m ∧ ij.2 + 1 < m := by
    intro ij hij_mem
    have hmem := Finset.mem_product.mp hij_mem
    have h1 := Finset.mem_range.mp hmem.1
    have h2 := Finset.mem_range.mp hmem.2
    omega
  have hcover : B ⊆ ⋃ ij ∈ cells, R ij := by
    intro p hp
    have hpx : xGrid ⟨0, hm⟩ < p.1 ∧ p.1 < xGrid ⟨m - 1, Nat.sub_lt hm zero_lt_one⟩ :=
      ⟨by linarith [hp.1.1, hx₀.1], by linarith [hp.1.2, hx₀.2]⟩
    have hpy : xGrid ⟨0, hm⟩ < p.2 ∧ p.2 < xGrid ⟨m - 1, Nat.sub_lt hm zero_lt_one⟩ :=
      ⟨by linarith [hp.2.1, hy₀.1], by linarith [hp.2.2, hy₀.2]⟩
    obtain ⟨hi, hxi, hxip1⟩ := gridCellIdx_spec hm hpx.1 hpx.2
    obtain ⟨hj, hyj, hyjp1⟩ := gridCellIdx_spec hm hpy.1 hpy.2
    have hmem : (gridCellIdx xGrid p.1, gridCellIdx xGrid p.2) ∈ cells :=
      Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega), Finset.mem_range.mpr (by omega)⟩
    refine Set.mem_iUnion.mpr ⟨(gridCellIdx xGrid p.1, gridCellIdx xGrid p.2),
      Set.mem_iUnion.mpr ⟨hmem, ?_⟩⟩
    have hij : gridCellIdx xGrid p.1 + 1 < m ∧ gridCellIdx xGrid p.2 + 1 < m := ⟨hi, hj⟩
    simp only [R, hij]
    exact ⟨⟨⟨hxi, hxip1⟩, ⟨hyj, hyjp1⟩⟩, hp⟩
  have hcontB : ContinuousOn (fun p : ℝ × ℝ ↦ bilinKernelInterp m xGrid kTilde p.1 p.2) B := by
    refine (continuousOn_iUnion_of_isClosed cells R _ ?_ ?_).mono hcover
    · intro ij hij_mem
      simp only [R, hcell_lt ij hij_mem]
      exact (isClosed_Icc.prod isClosed_Icc).inter (isClosed_Icc.prod isClosed_Icc)
    · intro ij hij_mem
      have hij := hcell_lt ij hij_mem
      simp only [R, hij]
      refine (continuous_bilinCell (xGrid ⟨ij.1, by omega⟩) (xGrid ⟨ij.1 + 1, hij.1⟩)
        (xGrid ⟨ij.2, by omega⟩) (xGrid ⟨ij.2 + 1, hij.2⟩)
        (kTilde ⟨ij.1, by omega⟩ ⟨ij.2, by omega⟩)
        (kTilde ⟨ij.1 + 1, hij.1⟩ ⟨ij.2, by omega⟩)
        (kTilde ⟨ij.1, by omega⟩ ⟨ij.2 + 1, hij.2⟩)
        (kTilde ⟨ij.1 + 1, hij.1⟩ ⟨ij.2 + 1, hij.2⟩)).continuousOn.congr fun p hp ↦ ?_
      exact bilinKernelInterp_eq_bilinCell hmono kTilde hij.1 hij.2
        (by linarith [hp.2.1.1, hx₀.1]) (by linarith [hp.2.1.2, hx₀.2])
        (by linarith [hp.2.2.1, hy₀.1]) (by linarith [hp.2.2.2, hy₀.2])
        hp.1.1.1 hp.1.1.2 hp.1.2.1 hp.1.2.2
  have hnhds : B ∈ nhds p₀ := by
    rw [nhds_prod_eq]
    exact Filter.prod_mem_prod
      (Icc_mem_nhds (by linarith [hx₀.1]) (by linarith [hx₀.2]))
      (Icc_mem_nhds (by linarith [hy₀.1]) (by linarith [hy₀.2]))
  exact (hcontB.continuousAt hnhds).comp (continuous_subtype_val.continuousAt (x := ⟨p₀, hp₀⟩))

/-- Global continuity of `bilinKernelInterp` on `ℝ × ℝ` when `kTilde` vanishes on the boundary
indices `0` and `m - 1`. -/
theorem continuous_bilinKernelInterp_of_boundary_zero {m : ℕ} {xGrid : Fin m → ℝ}
    (hmono : StrictMono xGrid) (kTilde : Fin m → Fin m → ℝ) (hm : 0 < m)
    (hbnd_x0 : ∀ j : Fin m, kTilde ⟨0, hm⟩ j = 0)
    (hbnd_xm : ∀ j : Fin m, kTilde ⟨m - 1, Nat.sub_lt hm zero_lt_one⟩ j = 0)
    (hbnd_y0 : ∀ i : Fin m, kTilde i ⟨0, hm⟩ = 0)
    (hbnd_ym : ∀ i : Fin m, kTilde i ⟨m - 1, Nat.sub_lt hm zero_lt_one⟩ = 0) :
    Continuous (fun p : ℝ × ℝ ↦ bilinKernelInterp m xGrid kTilde p.1 p.2) := by
  by_cases hm1 : m = 1
  · subst hm1
    have hzero : (fun p : ℝ × ℝ ↦ bilinKernelInterp 1 xGrid kTilde p.1 p.2) = fun _ ↦ 0 := by
      ext p
      exact bilinKernelInterp_eq_zero_of_not_mem xGrid kTilde hm (fun h ↦ lt_asymm h.1 h.2.1)
    rw [hzero]; exact continuous_const
  · let x₀ := xGrid ⟨0, hm⟩
    let xm := xGrid ⟨m - 1, Nat.sub_lt hm zero_lt_one⟩
    let B : Set (ℝ × ℝ) := Set.Icc x₀ xm ×ˢ Set.Icc x₀ xm
    let cells := Finset.range (m - 1) ×ˢ Finset.range (m - 1)
    let R : ℕ × ℕ → Set (ℝ × ℝ) := fun ij ↦
      if hij : ij.1 + 1 < m ∧ ij.2 + 1 < m then
        Set.Icc (xGrid ⟨ij.1, by omega⟩) (xGrid ⟨ij.1 + 1, hij.1⟩) ×ˢ
          Set.Icc (xGrid ⟨ij.2, by omega⟩) (xGrid ⟨ij.2 + 1, hij.2⟩)
      else ∅
    have hcell_lt : ∀ ij ∈ cells, ij.1 + 1 < m ∧ ij.2 + 1 < m := by
      intro ij hij_mem
      have hmem := Finset.mem_product.mp hij_mem
      have h1 := Finset.mem_range.mp hmem.1
      have h2 := Finset.mem_range.mp hmem.2
      omega
    have hcover : B ⊆ ⋃ ij ∈ cells, R ij := by
      intro p hp
      obtain ⟨i, hi, hxi, hxip1⟩ := exists_cell_of_mem_Icc hmono (by omega) hp.1.1 hp.1.2
      obtain ⟨j, hj, hyj, hyjp1⟩ := exists_cell_of_mem_Icc hmono (by omega) hp.2.1 hp.2.2
      have hmem : (i, j) ∈ cells :=
        Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega), Finset.mem_range.mpr (by omega)⟩
      refine Set.mem_iUnion.mpr ⟨(i, j), Set.mem_iUnion.mpr ⟨hmem, ?_⟩⟩
      have hij : i + 1 < m ∧ j + 1 < m := ⟨hi, hj⟩
      simp only [R, hij]
      exact ⟨⟨hxi, hxip1⟩, ⟨hyj, hyjp1⟩⟩
    have hcontB : ContinuousOn (fun p : ℝ × ℝ ↦ bilinKernelInterp m xGrid kTilde p.1 p.2) B := by
      refine (continuousOn_iUnion_of_isClosed cells R _ ?_ ?_).mono hcover
      · intro ij hij_mem
        simp only [R, hcell_lt ij hij_mem]; exact isClosed_Icc.prod isClosed_Icc
      · intro ij hij_mem
        have hij := hcell_lt ij hij_mem
        simp only [R, hij]
        refine (continuous_bilinCell (xGrid ⟨ij.1, by omega⟩) (xGrid ⟨ij.1 + 1, hij.1⟩)
          (xGrid ⟨ij.2, by omega⟩) (xGrid ⟨ij.2 + 1, hij.2⟩)
          (kTilde ⟨ij.1, by omega⟩ ⟨ij.2, by omega⟩)
          (kTilde ⟨ij.1 + 1, hij.1⟩ ⟨ij.2, by omega⟩)
          (kTilde ⟨ij.1, by omega⟩ ⟨ij.2 + 1, hij.2⟩)
          (kTilde ⟨ij.1 + 1, hij.1⟩ ⟨ij.2 + 1, hij.2⟩)).continuousOn.congr fun p hp ↦ ?_
        dsimp only
        have hx0_le : x₀ ≤ p.1 :=
          (hmono.monotone (Fin.mk_le_mk.mpr (Nat.zero_le _))).trans hp.1.1
        have hxm_ge : p.1 ≤ xm :=
          hp.1.2.trans (hmono.monotone (Fin.mk_le_mk.mpr (by omega)))
        have hy0_le : x₀ ≤ p.2 :=
          (hmono.monotone (Fin.mk_le_mk.mpr (Nat.zero_le _))).trans hp.2.1
        have hym_ge : p.2 ≤ xm :=
          hp.2.2.trans (hmono.monotone (Fin.mk_le_mk.mpr (by omega)))
        by_cases hinner : x₀ < p.1 ∧ p.1 < xm ∧ x₀ < p.2 ∧ p.2 < xm
        · exact bilinKernelInterp_eq_bilinCell hmono kTilde hij.1 hij.2
            hinner.1 hinner.2.1 hinner.2.2.1 hinner.2.2.2 hp.1.1 hp.1.2 hp.2.1 hp.2.2
        · rw [bilinKernelInterp_eq_zero_of_not_mem xGrid kTilde hm hinner]
          have hcases : p.1 = x₀ ∨ p.1 = xm ∨ p.2 = x₀ ∨ p.2 = xm := by
            by_contra hnone; push Not at hnone
            exact hinner ⟨lt_of_le_of_ne hx0_le (Ne.symm hnone.1),
              lt_of_le_of_ne hxm_ge hnone.2.1, lt_of_le_of_ne hy0_le (Ne.symm hnone.2.2.1),
              lt_of_le_of_ne hym_ge hnone.2.2.2⟩
          rcases hcases with hp1 | hp1 | hp2 | hp2
          · have hi0 : ij.1 = 0 :=
              Nat.eq_zero_of_le_zero (hmono.le_iff_le.mp (hp1 ▸ hp.1.1))
            have heq0 : (⟨ij.1, by omega⟩ : Fin m) = ⟨0, hm⟩ := by ext; exact hi0
            have hlb : kTilde ⟨ij.1, by omega⟩ ⟨ij.2, by omega⟩ = 0 := by
              rw [heq0]; exact hbnd_x0 _
            have hlt : kTilde ⟨ij.1, by omega⟩ ⟨ij.2 + 1, hij.2⟩ = 0 := by
              rw [heq0]; exact hbnd_x0 _
            rw [hp1.trans (congrArg xGrid heq0.symm)]
            simp only [bilinCell_apply, sub_self, zero_div, sub_zero, hlb, hlt]; ring
          · have him : ij.1 + 1 = m - 1 := by
              have hle := Fin.le_def.mp
                (hmono.le_iff_le.mp (show xGrid ⟨m - 1, _⟩ ≤ _ from hp1 ▸ hp.1.2))
              dsimp only at hle
              omega
            have heq : (⟨ij.1 + 1, hij.1⟩ : Fin m) = ⟨m - 1, Nat.sub_lt hm zero_lt_one⟩ := by
              ext; exact him
            have hrb : kTilde ⟨ij.1 + 1, hij.1⟩ ⟨ij.2, by omega⟩ = 0 := by
              rw [heq]; exact hbnd_xm _
            have hrt : kTilde ⟨ij.1 + 1, hij.1⟩ ⟨ij.2 + 1, hij.2⟩ = 0 := by
              rw [heq]; exact hbnd_xm _
            have hxne : xGrid ⟨ij.1 + 1, hij.1⟩ - xGrid ⟨ij.1, by omega⟩ ≠ 0 :=
              sub_ne_zero.mpr (hmono.injective.ne (by simp))
            rw [hp1.trans (congrArg xGrid heq.symm)]
            simp only [bilinCell_apply, sub_self, div_self hxne, hrb, hrt]
            ring
          · have hj0 : ij.2 = 0 :=
              Nat.eq_zero_of_le_zero (hmono.le_iff_le.mp (hp2 ▸ hp.2.1))
            have heq0 : (⟨ij.2, by omega⟩ : Fin m) = ⟨0, hm⟩ := by ext; exact hj0
            have hlb : kTilde ⟨ij.1, by omega⟩ ⟨ij.2, by omega⟩ = 0 := by
              rw [heq0]; exact hbnd_y0 _
            have hrb : kTilde ⟨ij.1 + 1, hij.1⟩ ⟨ij.2, by omega⟩ = 0 := by
              rw [heq0]; exact hbnd_y0 _
            rw [hp2.trans (congrArg xGrid heq0.symm)]
            simp only [bilinCell_apply, sub_self, zero_div, sub_zero, hlb, hrb]; ring
          · have hjm : ij.2 + 1 = m - 1 := by
              have hle := Fin.le_def.mp
                (hmono.le_iff_le.mp (show xGrid ⟨m - 1, _⟩ ≤ _ from hp2 ▸ hp.2.2))
              dsimp only at hle
              omega
            have heq : (⟨ij.2 + 1, hij.2⟩ : Fin m) = ⟨m - 1, Nat.sub_lt hm zero_lt_one⟩ := by
              ext; exact hjm
            have hlt : kTilde ⟨ij.1, by omega⟩ ⟨ij.2 + 1, hij.2⟩ = 0 := by
              rw [heq]; exact hbnd_ym _
            have hrt : kTilde ⟨ij.1 + 1, hij.1⟩ ⟨ij.2 + 1, hij.2⟩ = 0 := by
              rw [heq]; exact hbnd_ym _
            have hyne : xGrid ⟨ij.2 + 1, hij.2⟩ - xGrid ⟨ij.2, by omega⟩ ≠ 0 :=
              sub_ne_zero.mpr (hmono.injective.ne (by simp))
            rw [hp2.trans (congrArg xGrid heq.symm)]
            simp only [bilinCell_apply, sub_self, div_self hyne, hlt, hrt]
            ring
    let E : Set (ℝ × ℝ) := {p | p.1 ≤ x₀} ∪ ({p | xm ≤ p.1} ∪ ({p | p.2 ≤ x₀} ∪ {p | xm ≤ p.2}))
    have hE_closed : IsClosed E :=
      (isClosed_le continuous_fst continuous_const).union
        ((isClosed_le continuous_const continuous_fst).union
          ((isClosed_le continuous_snd continuous_const).union
            (isClosed_le continuous_const continuous_snd)))
    have hE_cont : ContinuousOn (fun p : ℝ × ℝ ↦ bilinKernelInterp m xGrid kTilde p.1 p.2) E := by
      refine (continuousOn_const (c := (0 : ℝ))).congr fun p hp ↦ ?_
      apply bilinKernelInterp_eq_zero_of_not_mem xGrid kTilde hm
      intro hinner
      rcases hp with h1 | h2 | h3 | h4
      · exact not_lt_of_ge h1 hinner.1
      · exact not_lt_of_ge h2 hinner.2.1
      · exact not_lt_of_ge h3 hinner.2.2.1
      · exact not_lt_of_ge h4 hinner.2.2.2
    have huniv : (Set.univ : Set (ℝ × ℝ)) = B ∪ E := by
      ext p; simp only [Set.mem_univ, Set.mem_union, B, E, Set.mem_prod, Set.mem_Icc,
        Set.mem_ofPred_eq, true_iff]
      by_cases h1 : p.1 ≤ x₀
      · exact Or.inr (Or.inl h1)
      · by_cases h2 : xm ≤ p.1
        · exact Or.inr (Or.inr (Or.inl h2))
        · by_cases h3 : p.2 ≤ x₀
          · exact Or.inr (Or.inr (Or.inr (Or.inl h3)))
          · by_cases h4 : xm ≤ p.2
            · exact Or.inr (Or.inr (Or.inr (Or.inr h4)))
            · exact Or.inl ⟨⟨le_of_not_ge h1, le_of_not_ge h2⟩, ⟨le_of_not_ge h3, le_of_not_ge h4⟩⟩
    rw [← continuousOn_univ, huniv]
    exact ContinuousOn.union_of_isClosed hcontB hE_cont (isClosed_Icc.prod isClosed_Icc) hE_closed

private lemma bilinCell_bounds {x₀ x₁ y₀ y₁ k₀₀ k₁₀ k₀₁ k₁₁ x y L U : ℝ}
    (hx : x₀ < x₁) (hy : y₀ < y₁) (hx0 : x₀ ≤ x) (hx1 : x ≤ x₁) (hy0 : y₀ ≤ y) (hy1 : y ≤ y₁)
    (hL : L ≤ k₀₀ ∧ L ≤ k₁₀ ∧ L ≤ k₀₁ ∧ L ≤ k₁₁)
    (hU : k₀₀ ≤ U ∧ k₁₀ ≤ U ∧ k₀₁ ≤ U ∧ k₁₁ ≤ U) :
    L ≤ bilinCell x₀ x₁ y₀ y₁ k₀₀ k₁₀ k₀₁ k₁₁ x y ∧
      bilinCell x₀ x₁ y₀ y₁ k₀₀ k₁₀ k₀₁ k₁₁ x y ≤ U := by
  rw [bilinCell_eq_linCell]
  have hy_left := linCell_bounds hy hy0 hy1 (v₀ := k₀₀) (v₁ := k₀₁)
  have hy_right := linCell_bounds hy hy0 hy1 (v₀ := k₁₀) (v₁ := k₁₁)
  have hx_outer := linCell_bounds hx hx0 hx1
    (v₀ := linCell y₀ y₁ k₀₀ k₀₁ y) (v₁ := linCell y₀ y₁ k₁₀ k₁₁ y)
  refine ⟨?_, ?_⟩
  · exact (le_min ((le_min hL.1 hL.2.2.1).trans hy_left.1)
      ((le_min hL.2.1 hL.2.2.2).trans hy_right.1)).trans hx_outer.1
  · exact hx_outer.2.trans (max_le (hy_left.2.trans (max_le hU.1 hU.2.2.1))
      (hy_right.2.trans (max_le hU.2.1 hU.2.2.2)))

/-- Nonnegativity of `bilinKernelInterp` when all grid kernel values are nonnegative. -/
theorem bilinKernelInterp_nonneg {m : ℕ} {xGrid : Fin m → ℝ} (hmono : StrictMono xGrid)
    (kTilde : Fin m → Fin m → ℝ) (hk : ∀ i j, 0 ≤ kTilde i j) (x y : ℝ) :
    0 ≤ bilinKernelInterp m xGrid kTilde x y := by
  by_cases hm : 0 < m
  · by_cases hbox : xGrid ⟨0, hm⟩ < x ∧ x < xGrid ⟨m - 1, Nat.sub_lt hm zero_lt_one⟩ ∧
        xGrid ⟨0, hm⟩ < y ∧ y < xGrid ⟨m - 1, Nat.sub_lt hm zero_lt_one⟩
    · obtain ⟨hi, hxi, hxip1⟩ := gridCellIdx_spec hm hbox.1 hbox.2.1
      obtain ⟨hj, hyj, hyjp1⟩ := gridCellIdx_spec hm hbox.2.2.1 hbox.2.2.2
      let ix : Fin m := ⟨gridCellIdx xGrid x, by omega⟩
      let ix1 : Fin m := ⟨gridCellIdx xGrid x + 1, hi⟩
      let iy : Fin m := ⟨gridCellIdx xGrid y, by omega⟩
      let iy1 : Fin m := ⟨gridCellIdx xGrid y + 1, hj⟩
      let U := max (max (kTilde ix iy) (kTilde ix1 iy)) (max (kTilde ix iy1) (kTilde ix1 iy1))
      rw [bilinKernelInterp_eq_bilinCell hmono kTilde hi hj
        hbox.1 hbox.2.1 hbox.2.2.1 hbox.2.2.2 hxi hxip1 hyj hyjp1]
      exact (bilinCell_bounds (U := U) (hmono (Fin.mk_lt_mk.mpr (by omega)))
        (hmono (Fin.mk_lt_mk.mpr (by omega))) hxi hxip1 hyj hyjp1
        ⟨hk ix iy, hk ix1 iy, hk ix iy1, hk ix1 iy1⟩
        ⟨(le_max_left _ _).trans (le_max_left _ _),
          (le_max_right _ _).trans (le_max_left _ _),
          (le_max_left _ _).trans (le_max_right _ _),
          (le_max_right _ _).trans (le_max_right _ _)⟩).1
    · rw [bilinKernelInterp_eq_zero_of_not_mem xGrid kTilde hm hbox]
  · simp [bilinKernelInterp_apply, hm]

/-- Convex combination upper bound: for `0 ≤ kTilde`, `bilinKernelInterp` never exceeds the
maximum grid entry `sup' kTilde`. -/
theorem bilinKernelInterp_le_sup {m : ℕ} {xGrid : Fin m → ℝ} (hmono : StrictMono xGrid)
    (kTilde : Fin m → Fin m → ℝ) (hk : ∀ i j, 0 ≤ kTilde i j) (hm : 0 < m) (x y : ℝ) :
    bilinKernelInterp m xGrid kTilde x y ≤
      Finset.univ.sup' ⟨(⟨0, hm⟩, ⟨0, hm⟩), Finset.mem_univ _⟩
        (fun p : Fin m × Fin m ↦ kTilde p.1 p.2) := by
  let hne : (Finset.univ : Finset (Fin m × Fin m)).Nonempty :=
    ⟨(⟨0, hm⟩, ⟨0, hm⟩), Finset.mem_univ _⟩
  let M := Finset.univ.sup' hne (fun p : Fin m × Fin m ↦ kTilde p.1 p.2)
  have hleM : ∀ a b : Fin m, kTilde a b ≤ M := fun a b ↦
    Finset.le_sup' (fun p : Fin m × Fin m ↦ kTilde p.1 p.2) (Finset.mem_univ (a, b))
  by_cases hbox : xGrid ⟨0, hm⟩ < x ∧ x < xGrid ⟨m - 1, Nat.sub_lt hm zero_lt_one⟩ ∧
      xGrid ⟨0, hm⟩ < y ∧ y < xGrid ⟨m - 1, Nat.sub_lt hm zero_lt_one⟩
  · obtain ⟨hi, hxi, hxip1⟩ := gridCellIdx_spec hm hbox.1 hbox.2.1
    obtain ⟨hj, hyj, hyjp1⟩ := gridCellIdx_spec hm hbox.2.2.1 hbox.2.2.2
    let ix : Fin m := ⟨gridCellIdx xGrid x, by omega⟩
    let ix1 : Fin m := ⟨gridCellIdx xGrid x + 1, hi⟩
    let iy : Fin m := ⟨gridCellIdx xGrid y, by omega⟩
    let iy1 : Fin m := ⟨gridCellIdx xGrid y + 1, hj⟩
    rw [bilinKernelInterp_eq_bilinCell hmono kTilde hi hj
      hbox.1 hbox.2.1 hbox.2.2.1 hbox.2.2.2 hxi hxip1 hyj hyjp1]
    exact (bilinCell_bounds (hmono (Fin.mk_lt_mk.mpr (by omega)))
      (hmono (Fin.mk_lt_mk.mpr (by omega))) hxi hxip1 hyj hyjp1
      ⟨hk ix iy, hk ix1 iy, hk ix iy1, hk ix1 iy1⟩
      ⟨hleM ix iy, hleM ix1 iy, hleM ix iy1, hleM ix1 iy1⟩).2
  · rw [bilinKernelInterp_eq_zero_of_not_mem xGrid kTilde hm hbox]
    exact (hk ⟨0, hm⟩ ⟨0, hm⟩).trans (hleM ⟨0, hm⟩ ⟨0, hm⟩)

/-- Convex combination lower bound on the interior `(xGrid 0, xGrid (m - 1))²`. -/
theorem inf_le_bilinKernelInterp_of_mem_Ioo {m : ℕ} {xGrid : Fin m → ℝ}
    (hmono : StrictMono xGrid) (kTilde : Fin m → Fin m → ℝ) (hm : 0 < m) {x y : ℝ}
    (hx0 : xGrid ⟨0, hm⟩ < x) (hx1 : x < xGrid ⟨m - 1, Nat.sub_lt hm zero_lt_one⟩)
    (hy0 : xGrid ⟨0, hm⟩ < y) (hy1 : y < xGrid ⟨m - 1, Nat.sub_lt hm zero_lt_one⟩) :
    Finset.univ.inf' ⟨(⟨0, hm⟩, ⟨0, hm⟩), Finset.mem_univ _⟩
        (fun p : Fin m × Fin m ↦ kTilde p.1 p.2) ≤
      bilinKernelInterp m xGrid kTilde x y := by
  let hne : (Finset.univ : Finset (Fin m × Fin m)).Nonempty :=
    ⟨(⟨0, hm⟩, ⟨0, hm⟩), Finset.mem_univ _⟩
  let L := Finset.univ.inf' hne (fun p : Fin m × Fin m ↦ kTilde p.1 p.2)
  have hgeL : ∀ a b : Fin m, L ≤ kTilde a b := fun a b ↦
    Finset.inf'_le (fun p : Fin m × Fin m ↦ kTilde p.1 p.2) (Finset.mem_univ (a, b))
  obtain ⟨hi, hxi, hxip1⟩ := gridCellIdx_spec hm hx0 hx1
  obtain ⟨hj, hyj, hyjp1⟩ := gridCellIdx_spec hm hy0 hy1
  let ix : Fin m := ⟨gridCellIdx xGrid x, by omega⟩
  let ix1 : Fin m := ⟨gridCellIdx xGrid x + 1, hi⟩
  let iy : Fin m := ⟨gridCellIdx xGrid y, by omega⟩
  let iy1 : Fin m := ⟨gridCellIdx xGrid y + 1, hj⟩
  let U := max (max (kTilde ix iy) (kTilde ix1 iy)) (max (kTilde ix iy1) (kTilde ix1 iy1))
  rw [bilinKernelInterp_eq_bilinCell hmono kTilde hi hj hx0 hx1 hy0 hy1 hxi hxip1 hyj hyjp1]
  exact (bilinCell_bounds (U := U) (hmono (Fin.mk_lt_mk.mpr (by omega)))
    (hmono (Fin.mk_lt_mk.mpr (by omega))) hxi hxip1 hyj hyjp1
    ⟨hgeL ix iy, hgeL ix1 iy, hgeL ix iy1, hgeL ix1 iy1⟩
    ⟨(le_max_left _ _).trans (le_max_left _ _),
      (le_max_right _ _).trans (le_max_left _ _),
      (le_max_left _ _).trans (le_max_right _ _),
      (le_max_right _ _).trans (le_max_right _ _)⟩).1

end ContinuityAndBounds

/-! ### 4. Exact Reproduction of Bilinear Polynomials (`\eqref{aa_eq:bilinPoly}`) -/

section BilinearPolynomials

/-- Bilinear polynomial $k(x, y) = a x + b y + c x y + d$ (`\eqref{aa_eq:bilinPoly}`). -/
def bilinPoly (a b c d x y : ℝ) : ℝ :=
  a * x + b * y + c * x * y + d
theorem bilinPoly_def (a b c d : ℝ) :
    bilinPoly a b c d = fun x y ↦ a * x + b * y + c * x * y + d := by rfl
@[simp, grind =] theorem bilinPoly_apply (a b c d x y : ℝ) :
    bilinPoly a b c d x y = a * x + b * y + c * x * y + d := by rfl

/-- Exact reproduction of any bilinear polynomial `bilinPoly a b c d` by `bilinCell` on any
non-degenerate rectangle `[x₀, x₁] × [y₀, y₁]` (`x₀ ≠ x₁`, `y₀ ≠ y₁`). -/
theorem bilinCell_bilinPoly (a b c d x₀ x₁ y₀ y₁ : ℝ) (hx : x₀ ≠ x₁) (hy : y₀ ≠ y₁) (x y : ℝ) :
    bilinCell x₀ x₁ y₀ y₁
      (bilinPoly a b c d x₀ y₀) (bilinPoly a b c d x₁ y₀)
      (bilinPoly a b c d x₀ y₁) (bilinPoly a b c d x₁ y₁) x y =
      bilinPoly a b c d x y := by
  have hx' : x₁ - x₀ ≠ 0 := sub_ne_zero.mpr hx.symm
  have hy' : y₁ - y₀ ≠ 0 := sub_ne_zero.mpr hy.symm
  simp only [bilinCell_apply, bilinPoly_apply]
  field_simp
  ring

/-- Global interior reproduction: on `(xGrid 0, xGrid (m - 1))²` of any strictly increasing grid
`xGrid`, piecewise bilinear interpolation reproduces `bilinPoly a b c d` identically. -/
theorem bilinKernelInterp_eq_bilinPoly_of_strictMono {m : ℕ} {xGrid : Fin m → ℝ}
    (hmono : StrictMono xGrid) (a b c d : ℝ) (hm : 0 < m) {x y : ℝ}
    (hx0 : xGrid ⟨0, hm⟩ < x) (hx1 : x < xGrid ⟨m - 1, Nat.sub_lt hm zero_lt_one⟩)
    (hy0 : xGrid ⟨0, hm⟩ < y) (hy1 : y < xGrid ⟨m - 1, Nat.sub_lt hm zero_lt_one⟩) :
    bilinKernelInterp m xGrid (fun i j ↦ bilinPoly a b c d (xGrid i) (xGrid j)) x y =
      bilinPoly a b c d x y := by
  obtain ⟨hi, hxi, hxip1⟩ := gridCellIdx_spec hm hx0 hx1
  obtain ⟨hj, hyj, hyjp1⟩ := gridCellIdx_spec hm hy0 hy1
  rw [bilinKernelInterp_eq_bilinCell hmono _ hi hj hx0 hx1 hy0 hy1 hxi hxip1 hyj hyjp1]
  exact bilinCell_bilinPoly a b c d _ _ _ _
    (hmono.injective.ne (by simp)) (hmono.injective.ne (by simp)) x y

/-- Unique determination of `(a, b, c, d)` from the four corner values of `bilinPoly` on any
non-degenerate rectangle `[x₀, x₁] × [y₀, y₁]` (`x₀ ≠ x₁`, `y₀ ≠ y₁`). -/
theorem bilinPoly_params_unique {x₀ x₁ y₀ y₁ : ℝ} (hx : x₀ ≠ x₁) (hy : y₀ ≠ y₁)
    {a₁ b₁ c₁ d₁ a₂ b₂ c₂ d₂ : ℝ}
    (h00 : bilinPoly a₁ b₁ c₁ d₁ x₀ y₀ = bilinPoly a₂ b₂ c₂ d₂ x₀ y₀)
    (h10 : bilinPoly a₁ b₁ c₁ d₁ x₁ y₀ = bilinPoly a₂ b₂ c₂ d₂ x₁ y₀)
    (h01 : bilinPoly a₁ b₁ c₁ d₁ x₀ y₁ = bilinPoly a₂ b₂ c₂ d₂ x₀ y₁)
    (h11 : bilinPoly a₁ b₁ c₁ d₁ x₁ y₁ = bilinPoly a₂ b₂ c₂ d₂ x₁ y₁) :
    a₁ = a₂ ∧ b₁ = b₂ ∧ c₁ = c₂ ∧ d₁ = d₂ := by
  have hx' : x₁ - x₀ ≠ 0 := sub_ne_zero.mpr hx.symm
  have hy' : y₁ - y₀ ≠ 0 := sub_ne_zero.mpr hy.symm
  simp only [bilinPoly_apply] at h00 h10 h01 h11
  have h10_00 : (a₁ - a₂ + (c₁ - c₂) * y₀) * (x₁ - x₀) = 0 := by linear_combination h10 - h00
  have h11_01 : (a₁ - a₂ + (c₁ - c₂) * y₁) * (x₁ - x₀) = 0 := by linear_combination h11 - h01
  have h01_00 : (b₁ - b₂ + (c₁ - c₂) * x₀) * (y₁ - y₀) = 0 := by linear_combination h01 - h00
  have hrow1 : a₁ - a₂ + (c₁ - c₂) * y₀ = 0 := (mul_eq_zero.mp h10_00).resolve_right hx'
  have hrow2 : a₁ - a₂ + (c₁ - c₂) * y₁ = 0 := (mul_eq_zero.mp h11_01).resolve_right hx'
  have hcol1 : b₁ - b₂ + (c₁ - c₂) * x₀ = 0 := (mul_eq_zero.mp h01_00).resolve_right hy'
  have hc_mul : (c₁ - c₂) * (y₁ - y₀) = 0 := by linear_combination hrow2 - hrow1
  have hc : c₁ = c₂ := sub_eq_zero.mp ((mul_eq_zero.mp hc_mul).resolve_right hy')
  have ha : a₁ = a₂ := by linear_combination hrow1 - y₀ * hc
  have hb : b₁ = b₂ := by linear_combination hcol1 - x₀ * hc
  have hd : d₁ = d₂ := by linear_combination h00 - x₀ * ha - y₀ * hb - (x₀ * y₀) * hc
  exact ⟨ha, hb, hc, hd⟩

/-- Existence and uniqueness of `(a, b, c, d)` realizing any prescribed four corner values
`(k₀₀, k₁₀, k₀₁, k₁₁)` on a non-degenerate rectangle `[x₀, x₁] × [y₀, y₁]`. -/
theorem existsUnique_bilinPoly_params {x₀ x₁ y₀ y₁ : ℝ} (hx : x₀ ≠ x₁) (hy : y₀ ≠ y₁)
    (k₀₀ k₁₀ k₀₁ k₁₁ : ℝ) :
    ∃! p : ℝ × ℝ × ℝ × ℝ,
      bilinPoly p.1 p.2.1 p.2.2.1 p.2.2.2 x₀ y₀ = k₀₀ ∧
      bilinPoly p.1 p.2.1 p.2.2.1 p.2.2.2 x₁ y₀ = k₁₀ ∧
      bilinPoly p.1 p.2.1 p.2.2.1 p.2.2.2 x₀ y₁ = k₀₁ ∧
      bilinPoly p.1 p.2.1 p.2.2.1 p.2.2.2 x₁ y₁ = k₁₁ := by
  have hx' : x₁ - x₀ ≠ 0 := sub_ne_zero.mpr hx.symm
  have hy' : y₁ - y₀ ≠ 0 := sub_ne_zero.mpr hy.symm
  set c := (k₁₁ - k₁₀ - k₀₁ + k₀₀) / ((x₁ - x₀) * (y₁ - y₀)) with hc_def
  set a := (k₁₀ - k₀₀) / (x₁ - x₀) - c * y₀ with ha_def
  set b := (k₀₁ - k₀₀) / (y₁ - y₀) - c * x₀ with hb_def
  set d := k₀₀ - a * x₀ - b * y₀ - c * x₀ * y₀ with hd_def
  have hval00 : bilinPoly a b c d x₀ y₀ = k₀₀ := by
    simp only [bilinPoly_apply]; rw [hd_def]; ring
  have hval10 : bilinPoly a b c d x₁ y₀ = k₁₀ := by
    simp only [bilinPoly_apply]; rw [hd_def, ha_def]; field_simp; ring
  have hval01 : bilinPoly a b c d x₀ y₁ = k₀₁ := by
    simp only [bilinPoly_apply]; rw [hd_def, hb_def]; field_simp; ring
  have hval11 : bilinPoly a b c d x₁ y₁ = k₁₁ := by
    simp only [bilinPoly_apply]; rw [hd_def, ha_def, hb_def, hc_def]; field_simp; ring
  refine ⟨(a, b, c, d), ⟨hval00, hval10, hval01, hval11⟩, ?_⟩
  rintro ⟨a', b', c', d'⟩ ⟨h00, h10, h01, h11⟩
  have huniq := bilinPoly_params_unique hx hy
    (h00.trans hval00.symm) (h10.trans hval10.symm)
    (h01.trans hval01.symm) (h11.trans hval11.symm)
  rcases huniq with ⟨ha, hb, hc, hd⟩
  exact Prod.ext ha (Prod.ext hb (Prod.ext hc hd))

end BilinearPolynomials

/-! ### 5. Dirac / Identity-Kernel Failure Under Bilinear Interpolation -/

section DiracKernelFailure

/-- Discretized Dirac / identity kernel of resolution `m` on grid `xGrid`, taking value `m ^ 2`
at `(0, 0)` and `0` elsewhere. -/
noncomputable def diracKernelGrid (m : ℕ) (xGrid : Fin m → ℝ) (i j : Fin m) : ℝ :=
  if xGrid i = 0 ∧ xGrid j = 0 then (m : ℝ) ^ 2 else 0
theorem diracKernelGrid_def (m : ℕ) (xGrid : Fin m → ℝ) :
    diracKernelGrid m xGrid =
      fun i j ↦ if xGrid i = 0 ∧ xGrid j = 0 then (m : ℝ) ^ 2 else 0 := by rfl
@[simp, grind =] theorem diracKernelGrid_apply (m : ℕ) (xGrid : Fin m → ℝ) (i j : Fin m) :
    diracKernelGrid m xGrid i j =
      if xGrid i = 0 ∧ xGrid j = 0 then (m : ℝ) ^ 2 else 0 := by rfl

/-- Peak height upper bound: bilinear interpolation of `diracKernelGrid m xGrid` never exceeds
`m ^ 2` anywhere on `ℝ × ℝ`. -/
theorem bilinKernelInterp_diracKernelGrid_le_sq {m : ℕ} {xGrid : Fin m → ℝ}
    (hmono : StrictMono xGrid) (x y : ℝ) :
    bilinKernelInterp m xGrid (diracKernelGrid m xGrid) x y ≤ (m : ℝ) ^ 2 := by
  by_cases hm : 0 < m
  · refine (bilinKernelInterp_le_sup hmono (diracKernelGrid m xGrid) (fun i j ↦ ?_) hm x y).trans ?_
    · simp only [diracKernelGrid_apply]; split_ifs <;> positivity
    · refine Finset.sup'_le _ _ fun p _ ↦ ?_
      simp only [diracKernelGrid_apply]
      split_ifs
      · exact le_refl _
      · positivity
  · simp [bilinKernelInterp_apply, hm]

/-- Failure mode 1 (peak height deficit): when `m < n`, bilinear interpolation of the
resolution-`m` Dirac kernel never reaches the resolution-`n` peak height `n ^ 2` at any point. -/
theorem bilinKernelInterp_diracKernelGrid_lt_sq {m n : ℕ} {xGrid : Fin m → ℝ}
    (hmono : StrictMono xGrid) (hmn : m < n) (x y : ℝ) :
    bilinKernelInterp m xGrid (diracKernelGrid m xGrid) x y < (n : ℝ) ^ 2 := by
  have hle := bilinKernelInterp_diracKernelGrid_le_sq hmono x y
  have hmnR : (m : ℝ) < (n : ℝ) := Nat.cast_lt.mpr hmn
  have hm_nonneg : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
  nlinarith

/-- Failure mode 2 (peak spreading): on a grid containing `0` at interior indices `(i₀, j₀)`
(`0 < i₀`, `0 < j₀`, `i₀ + 1 ≤ m - 1`, `j₀ + 1 ≤ m - 1`), `bilinKernelInterp` of
`diracKernelGrid` is strictly positive throughout `(0, xGrid (i₀ + 1)) × (0, xGrid (j₀ + 1))`,
spreading mass onto neighboring points. -/
theorem bilinKernelInterp_diracKernelGrid_pos_of_pos {m : ℕ} {xGrid : Fin m → ℝ}
    (hmono : StrictMono xGrid) {i₀ j₀ : ℕ} (hi₀_pos : 0 < i₀) (hj₀_pos : 0 < j₀)
    (hi₀ : i₀ + 1 ≤ m - 1) (hj₀ : j₀ + 1 ≤ m - 1)
    (hx₀ : xGrid ⟨i₀, by omega⟩ = 0) (hy₀ : xGrid ⟨j₀, by omega⟩ = 0)
    {x y : ℝ} (hx_pos : 0 < x) (hx_lt : x < xGrid ⟨i₀ + 1, by omega⟩)
    (hy_pos : 0 < y) (hy_lt : y < xGrid ⟨j₀ + 1, by omega⟩) :
    0 < bilinKernelInterp m xGrid (diracKernelGrid m xGrid) x y := by
  have hm : 0 < m := by omega
  have hx0_lt : xGrid ⟨0, hm⟩ < x :=
    (hx₀ ▸ hmono (Fin.mk_lt_mk.mpr hi₀_pos)).trans hx_pos
  have hx1_lt : x < xGrid ⟨m - 1, Nat.sub_lt hm zero_lt_one⟩ :=
    hx_lt.trans_le (hmono.monotone (Fin.mk_le_mk.mpr hi₀))
  have hy0_lt : xGrid ⟨0, hm⟩ < y :=
    (hy₀ ▸ hmono (Fin.mk_lt_mk.mpr hj₀_pos)).trans hy_pos
  have hy1_lt : y < xGrid ⟨m - 1, Nat.sub_lt hm zero_lt_one⟩ :=
    hy_lt.trans_le (hmono.monotone (Fin.mk_le_mk.mpr hj₀))
  rw [bilinKernelInterp_eq_bilinCell hmono _ (by omega) (by omega)
    hx0_lt hx1_lt hy0_lt hy1_lt (hx₀ ▸ hx_pos.le) hx_lt.le (hy₀ ▸ hy_pos.le) hy_lt.le]
  have hx₁_ne : xGrid ⟨i₀ + 1, by omega⟩ ≠ 0 :=
    (hx₀ ▸ hmono (Fin.mk_lt_mk.mpr (Nat.lt_succ_self i₀))).ne'
  have hy₁_ne : xGrid ⟨j₀ + 1, by omega⟩ ≠ 0 :=
    (hy₀ ▸ hmono (Fin.mk_lt_mk.mpr (Nat.lt_succ_self j₀))).ne'
  simp only [bilinCell_apply, diracKernelGrid_apply, hx₀, hy₀, hx₁_ne, hy₁_ne,
    and_self, false_and, and_false, ↓reduceIte, sub_zero, mul_zero, add_zero]
  have hx₁_pos : 0 < xGrid ⟨i₀ + 1, by omega⟩ := hx_pos.trans hx_lt
  have hy₁_pos : 0 < xGrid ⟨j₀ + 1, by omega⟩ := hy_pos.trans hy_lt
  have hwx : 0 < 1 - x / xGrid ⟨i₀ + 1, by omega⟩ :=
    sub_pos.mpr ((div_lt_one hx₁_pos).mpr hx_lt)
  have hwy : 0 < 1 - y / xGrid ⟨j₀ + 1, by omega⟩ :=
    sub_pos.mpr ((div_lt_one hy₁_pos).mpr hy_lt)
  have hmR : 0 < (m : ℝ) ^ 2 := sq_pos_of_pos (Nat.cast_pos.mpr hm)
  exact mul_pos (mul_pos hwx hwy) hmR

/-- Canonical 3-point zero-centered grid `![-1/2, 0, 1/2]` on `[-1/2, 1/2]`. -/
noncomputable def stdThreePointGrid : Fin 3 → ℝ := ![-1 / 2, 0, 1 / 2]
theorem stdThreePointGrid_def : stdThreePointGrid = ![-1 / 2, 0, 1 / 2] := by rfl
@[simp, grind =] theorem stdThreePointGrid_apply (i : Fin 3) :
    stdThreePointGrid i = (![-1 / 2, 0, 1 / 2] : Fin 3 → ℝ) i := by rfl

theorem strictMono_stdThreePointGrid : StrictMono stdThreePointGrid := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp at hij ⊢ <;> norm_num

/-- Concrete `m = 3` witness: bilinear interpolation on `![-1/2, 0, 1/2]` reproduces every
bilinear polynomial `bilinPoly a b c d` identically on `(-1/2, 1/2)²`. -/
theorem bilinKernelInterp_stdThreePointGrid_bilinPoly (a b c d : ℝ) {x y : ℝ}
    (hx0 : -1 / 2 < x) (hx1 : x < 1 / 2) (hy0 : -1 / 2 < y) (hy1 : y < 1 / 2) :
    bilinKernelInterp 3 stdThreePointGrid
      (fun i j ↦ bilinPoly a b c d (stdThreePointGrid i) (stdThreePointGrid j)) x y =
      bilinPoly a b c d x y :=
  bilinKernelInterp_eq_bilinPoly_of_strictMono strictMono_stdThreePointGrid a b c d
    (by omega) (by simpa using hx0) (by simpa using hx1)
    (by simpa using hy0) (by simpa using hy1)

/-- Concrete `m = 3` Dirac peak height deficit: at `(0, 0)`, interpolation gives `9 < n ^ 2`
for every target resolution `n > 3`. -/
theorem bilinKernelInterp_stdThreePointGrid_dirac_zero {n : ℕ} (hn : 3 < n) :
    bilinKernelInterp 3 stdThreePointGrid
      (diracKernelGrid 3 stdThreePointGrid) 0 0 = 9 ∧
    bilinKernelInterp 3 stdThreePointGrid
      (diracKernelGrid 3 stdThreePointGrid) 0 0 < (n : ℝ) ^ 2 := by
  refine ⟨?_, bilinKernelInterp_diracKernelGrid_lt_sq strictMono_stdThreePointGrid hn 0 0⟩
  rw [bilinKernelInterp_eq_bilinCell strictMono_stdThreePointGrid
    (diracKernelGrid 3 stdThreePointGrid) (i := 1) (j := 1) (x := 0) (y := 0)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  simp only [bilinCell_apply, diracKernelGrid_apply, stdThreePointGrid_apply]
  norm_num

/-- Concrete `m = 3` Dirac peak spreading: interpolation is strictly positive throughout
`(0, 1/2) × (0, 1/2)`, spreading positive mass to off-origin grid points such as `(1, 1)` at
resolution `n = 4`. -/
theorem bilinKernelInterp_stdThreePointGrid_dirac_spread :
    (∀ x y : ℝ, 0 < x → x < 1 / 2 → 0 < y → y < 1 / 2 →
      0 < bilinKernelInterp 3 stdThreePointGrid (diracKernelGrid 3 stdThreePointGrid) x y) ∧
    sampleBilinKernel 3 stdThreePointGrid (diracKernelGrid 3 stdThreePointGrid) 4 (1, 1) =
      9 / 4 := by
  refine ⟨fun x y hx0 hx1 hy0 hy1 ↦ ?_, ?_⟩
  · exact bilinKernelInterp_diracKernelGrid_pos_of_pos strictMono_stdThreePointGrid
      (i₀ := 1) (j₀ := 1) (by omega) (by omega) (by omega) (by omega)
      (by norm_num [stdThreePointGrid]) (by norm_num [stdThreePointGrid])
      hx0 (by norm_num [stdThreePointGrid]; exact hx1)
      hy0 (by norm_num [stdThreePointGrid]; exact hy1)
  · simp only [sampleBilinKernel_apply]
    rw [bilinKernelInterp_eq_bilinCell strictMono_stdThreePointGrid
      (diracKernelGrid 3 stdThreePointGrid) (i := 1) (j := 1)
      (x := ((1 : ℤ) : ℝ) / (4 : ℕ)) (y := ((1 : ℤ) : ℝ) / (4 : ℕ))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
    simp only [bilinCell_apply, diracKernelGrid_apply, stdThreePointGrid_apply]
    norm_num

end DiracKernelFailure

end Papers.arxiv_2608_05839
