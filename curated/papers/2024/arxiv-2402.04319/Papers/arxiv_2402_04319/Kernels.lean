module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Saied Zarrinmehr, Ergun Akleman, Jianer
   Chen, "A Modified de Casteljau Subdivision that Supports Smooth Stitching with Hierarchically
   Organized Bicubic Bezier Patches", arXiv:2402.04319 (v1), https://arxiv.org/abs/2402.04319.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.Approximation.BicubicBezier

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Standard and Modified de Casteljau Subdivision Kernels

This module formalizes the $4 \times 4$ integer subdivision weight matrices from Figures 5 and 11
(`DC/00`–`DC/33` and `MDC/00`–`MDC/33`) of Zarrinmehr, Akleman, and Chen (`arXiv:2402.04319v1`),
Sections 2 and 4. All results hold under standard Lean axioms.

## Main declarations

* `transposeGrid`, `reflectGridU`, `reflectGridV`, `reflectGridUV`: $D_4$ index symmetries on
  $4 \times 4$ control grids.
* `dcWeight1D`, `dcWeightTable`, `dcWeightDenom`, `dcSubpatch_eq_deCasteljauSubpatch`: exact
  integer kernels for standard $2\mathrm{D}$ cubic de Casteljau subdivision (`DC/00`–`DC/33`).
* `mdcWeightTable`, `mdcSubpatch`, `mdcSubpatch_eq_mdcCornerModDeCasteljau`: modified de
  Casteljau kernels (`MDC/00`–`MDC/33`), affine-combination properties, and exact equivalence to
  replacing only the four corner level-1 bilinear centers in iterative de Casteljau.
* `cornerTwist`, `mdcSubpatch_sub_dcSubpatch`, `mdcSubpatch_eq_dc_iff_zero_twists`: exact corner
  twist residual decomposition between `MDC` and `DC`.
* `singleCornerMDCLevel1`, `singleCornerMDCSubpatch`, `singleCornerMDCSubpatch_sub_dcSubpatch`:
  the naive single-corner modification altering only `(0, 0)` and its $(3, j)$ mismatch.
-/

public section

namespace Papers.arxiv_2402_04319

/-! ### 1. Grid Symmetries -/

section GridSymmetries

variable {α : Type*}

/-- Transposition of a $4 \times 4$ control grid, swapping parameter axes `(u, v) ↦ (v, u)`. -/
def transposeGrid (P : Fin 4 → Fin 4 → α) : Fin 4 → Fin 4 → α :=
  fun i j ↦ P j i

theorem transposeGrid_def (P : Fin 4 → Fin 4 → α) :
    transposeGrid P = fun i j ↦ P j i := by rfl

@[simp]
theorem transposeGrid_apply (P : Fin 4 → Fin 4 → α) (i j : Fin 4) :
    transposeGrid P i j = P j i := by rfl

@[simp]
theorem transposeGrid_transposeGrid (P : Fin 4 → Fin 4 → α) :
    transposeGrid (transposeGrid P) = P := by rfl

/-- Reflection of a $4 \times 4$ control grid along the `u` axis (`i ↦ 3 - i`). -/
def reflectGridU (P : Fin 4 → Fin 4 → α) : Fin 4 → Fin 4 → α :=
  fun i j ↦ P ⟨3 - i.val, by omega⟩ j

theorem reflectGridU_def (P : Fin 4 → Fin 4 → α) :
    reflectGridU P = fun i j ↦ P ⟨3 - i.val, by omega⟩ j := by rfl

@[simp]
theorem reflectGridU_apply (P : Fin 4 → Fin 4 → α) (i j : Fin 4) :
    reflectGridU P i j = P ⟨3 - i.val, by omega⟩ j := by rfl

@[simp]
theorem reflectGridU_reflectGridU (P : Fin 4 → Fin 4 → α) :
    reflectGridU (reflectGridU P) = P := by
  funext i j; simp only [reflectGridU_apply]; congr 1; ext; simp only; omega

/-- Reflection of a $4 \times 4$ control grid along the `v` axis (`j ↦ 3 - j`). -/
def reflectGridV (P : Fin 4 → Fin 4 → α) : Fin 4 → Fin 4 → α :=
  fun i j ↦ P i ⟨3 - j.val, by omega⟩

theorem reflectGridV_def (P : Fin 4 → Fin 4 → α) :
    reflectGridV P = fun i j ↦ P i ⟨3 - j.val, by omega⟩ := by rfl

@[simp]
theorem reflectGridV_apply (P : Fin 4 → Fin 4 → α) (i j : Fin 4) :
    reflectGridV P i j = P i ⟨3 - j.val, by omega⟩ := by rfl

@[simp]
theorem reflectGridV_reflectGridV (P : Fin 4 → Fin 4 → α) :
    reflectGridV (reflectGridV P) = P := by
  funext i j; simp only [reflectGridV_apply]; congr 1; ext; simp only; omega

/-- Reflection of a $4 \times 4$ control grid along both axes (`(i, j) ↦ (3 - i, 3 - j)`). -/
def reflectGridUV (P : Fin 4 → Fin 4 → α) : Fin 4 → Fin 4 → α :=
  fun i j ↦ P ⟨3 - i.val, by omega⟩ ⟨3 - j.val, by omega⟩

theorem reflectGridUV_def (P : Fin 4 → Fin 4 → α) :
    reflectGridUV P = fun i j ↦ P ⟨3 - i.val, by omega⟩ ⟨3 - j.val, by omega⟩ := by rfl

@[simp]
theorem reflectGridUV_apply (P : Fin 4 → Fin 4 → α) (i j : Fin 4) :
    reflectGridUV P i j = P ⟨3 - i.val, by omega⟩ ⟨3 - j.val, by omega⟩ := by rfl

@[simp]
theorem reflectGridUV_reflectGridUV (P : Fin 4 → Fin 4 → α) :
    reflectGridUV (reflectGridUV P) = P := by
  funext i j; simp only [reflectGridUV_apply]; congr 1 <;> ext <;> simp only <;> omega

theorem reflectGridUV_eq_reflectGridU_reflectGridV (P : Fin 4 → Fin 4 → α) :
    reflectGridUV P = reflectGridU (reflectGridV P) := by rfl

theorem reflectGridUV_eq_reflectGridV_reflectGridU (P : Fin 4 → Fin 4 → α) :
    reflectGridUV P = reflectGridV (reflectGridU P) := by rfl

theorem transposeGrid_reflectGridU (P : Fin 4 → Fin 4 → α) :
    transposeGrid (reflectGridU P) = reflectGridV (transposeGrid P) := by rfl

theorem transposeGrid_reflectGridV (P : Fin 4 → Fin 4 → α) :
    transposeGrid (reflectGridV P) = reflectGridU (transposeGrid P) := by rfl

theorem transposeGrid_reflectGridUV (P : Fin 4 → Fin 4 → α) :
    transposeGrid (reflectGridUV P) = reflectGridUV (transposeGrid P) := by rfl

end GridSymmetries

/-! ### 2. Standard de Casteljau Integer Weight Kernels -/

/-- Univariate $1\mathrm{D}$ integer de Casteljau weights for the left half `[0, 1/2]`:
rows `[1, 0, 0, 0]`, `[1, 1, 0, 0]`, `[1, 2, 1, 0]`, `[1, 3, 3, 1]`. -/
def dcWeight1D (m i : Fin 4) : ℤ :=
  match m.val, i.val with
  | 0, 0 => 1 | 1, 0 => 1 | 1, 1 => 1
  | 2, 0 => 1 | 2, 1 => 2 | 2, 2 => 1
  | 3, 0 => 1 | 3, 1 => 3 | 3, 2 => 3 | 3, 3 => 1
  | _, _ => 0

theorem dcWeight1D_apply (m i : Fin 4) :
    dcWeight1D m i =
      match m.val, i.val with
      | 0, 0 => 1 | 1, 0 => 1 | 1, 1 => 1
      | 2, 0 => 1 | 2, 1 => 2 | 2, 2 => 1
      | 3, 0 => 1 | 3, 1 => 3 | 3, 2 => 3 | 3, 3 => 1
      | _, _ => 0 := by rfl

/-- Integer weight matrix `w^{(DC)}_{mnij} = w^{(1)}_m(i) w^{(1)}_n(j)` (`DC/00`–`DC/33`). -/
def dcWeightTable (m n i j : Fin 4) : ℤ :=
  dcWeight1D m i * dcWeight1D n j

theorem dcWeightTable_apply (m n i j : Fin 4) :
    dcWeightTable m n i j = dcWeight1D m i * dcWeight1D n j := by rfl

/-- Normalization denominator `2^(m + n)` for both `DC` and `MDC` kernels. -/
def dcWeightDenom (m n : Fin 4) : ℤ :=
  2 ^ (m.val + n.val)

theorem dcWeightDenom_apply (m n : Fin 4) :
    dcWeightDenom m n = 2 ^ (m.val + n.val) := by rfl

theorem dcWeightTable_nonneg (m n i j : Fin 4) : 0 ≤ dcWeightTable m n i j := by
  fin_cases m <;> fin_cases n <;> fin_cases i <;> fin_cases j <;> decide

theorem dcWeightTable_sum (m n : Fin 4) :
    ∑ i : Fin 4, ∑ j : Fin 4, dcWeightTable m n i j = 2 ^ (m.val + n.val) := by
  fin_cases m <;> fin_cases n <;> decide

theorem dcWeight1D_div_eq_deCasteljauLeftWeights (m i : Fin 4) :
    (dcWeight1D m i : ℝ) / (2 : ℝ) ^ m.val = BicubicBezier.deCasteljauLeftWeights m i := by
  have hlin : ∀ m : Fin 4,
      (dcWeight1D m i : ℝ) / (2 : ℝ) ^ m.val - BicubicBezier.deCasteljauLeftWeights m i = 0 := by
    refine BicubicBezier.cubicBernstein_linearIndependent (E := ℝ) fun u ↦ ?_
    simp only [smul_eq_mul, mul_sub, Finset.sum_sub_distrib]
    have hR := BicubicBezier.sum_deCasteljauLeftWeights_mul_cubicBernstein i u
    have hR' : ∑ m : Fin 4,
        BicubicBezier.cubicBernstein m u * BicubicBezier.deCasteljauLeftWeights m i =
          BicubicBezier.cubicBernstein i (u / 2) := by
      simpa only [mul_comm (BicubicBezier.cubicBernstein _ u)] using hR
    have hL : ∑ m : Fin 4,
        BicubicBezier.cubicBernstein m u * ((dcWeight1D m i : ℝ) / (2 : ℝ) ^ m.val) =
          BicubicBezier.cubicBernstein i (u / 2) := by
      fin_cases i <;>
      · simp only [Fin.sum_univ_four, BicubicBezier.cubicBernstein_zero_idx,
          BicubicBezier.cubicBernstein_one_idx, BicubicBezier.cubicBernstein_two_idx,
          BicubicBezier.cubicBernstein_three_idx]
        norm_num [dcWeight1D]
        ring
    rw [hL, hR', sub_self]
  exact sub_eq_zero.mp (hlin m)

theorem dcSubpatch_eq_deCasteljauSubpatch {E : Type*} [AddCommGroup E] [Module ℝ E]
    (P : Fin 4 → Fin 4 → E) (m n : Fin 4) :
    ∑ i : Fin 4, ∑ j : Fin 4,
        ((dcWeightTable m n i j : ℝ) / (dcWeightDenom m n : ℝ)) • P i j =
      BicubicBezier.deCasteljauSubpatch P 0 0 m n := by
  rw [BicubicBezier.deCasteljauSubpatch_def]
  simp only [↓reduceIte]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← dcWeight1D_div_eq_deCasteljauLeftWeights m i,
    ← dcWeight1D_div_eq_deCasteljauLeftWeights n j]
  congr 1
  simp only [dcWeightTable_apply, dcWeightDenom_apply, Int.cast_mul, Int.cast_pow,
    Int.cast_ofNat, pow_add]
  ring

/-! ### 3. Modified de Casteljau Integer Weight Kernels (`MDC`) -/

/-- Integer weight matrix `w^{(MDC)}_{mnij}` from `MDC/00`–`MDC/33` (`article.tex`, Figure 11). -/
def mdcWeightTable (m n i j : Fin 4) : ℤ :=
  match m.val, n.val, j.val, i.val with
  | 0, _, _, _ => dcWeightTable 0 n i j
  | _, 0, _, _ => dcWeightTable m 0 i j
  | 1, 1, 0, 0 => 2 | 1, 1, 1, 1 => 2
  | 2, 1, 0, 0 => 2 | 2, 1, 0, 1 => 1 | 2, 1, 0, 2 => 1 | 2, 1, 1, 1 => 3 | 2, 1, 1, 2 => 1
  | 3, 1, 0, 0 => 2 | 3, 1, 0, 1 => 2 | 3, 1, 0, 2 => 2 | 3, 1, 0, 3 => 2 | 3, 1, 1, 1 => 4
  | 3, 1, 1, 2 => 4
  | 1, 2, 0, 0 => 2 | 1, 2, 1, 0 => 1 | 1, 2, 1, 1 => 3 | 1, 2, 2, 0 => 1 | 1, 2, 2, 1 => 1
  | 2, 2, 0, 0 => 2 | 2, 2, 0, 1 => 1 | 2, 2, 0, 2 => 1 | 2, 2, 1, 0 => 1 | 2, 2, 1, 1 => 5
  | 2, 2, 1, 2 => 2 | 2, 2, 2, 0 => 1 | 2, 2, 2, 1 => 2 | 2, 2, 2, 2 => 1
  | 3, 2, 0, 0 => 2 | 3, 2, 0, 1 => 2 | 3, 2, 0, 2 => 2 | 3, 2, 0, 3 => 2 | 3, 2, 1, 0 => 1
  | 3, 2, 1, 1 => 7 | 3, 2, 1, 2 => 7 | 3, 2, 1, 3 => 1 | 3, 2, 2, 0 => 1 | 3, 2, 2, 1 => 3
  | 3, 2, 2, 2 => 3 | 3, 2, 2, 3 => 1
  | 1, 3, 0, 0 => 2 | 1, 3, 1, 0 => 2 | 1, 3, 1, 1 => 4 | 1, 3, 2, 0 => 2 | 1, 3, 2, 1 => 4
  | 1, 3, 3, 0 => 2
  | 2, 3, 0, 0 => 2 | 2, 3, 0, 1 => 1 | 2, 3, 0, 2 => 1 | 2, 3, 1, 0 => 2 | 2, 3, 1, 1 => 7
  | 2, 3, 1, 2 => 3 | 2, 3, 2, 0 => 2 | 2, 3, 2, 1 => 7 | 2, 3, 2, 2 => 3 | 2, 3, 3, 0 => 2
  | 2, 3, 3, 1 => 1 | 2, 3, 3, 2 => 1
  | 3, 3, 0, 0 => 2 | 3, 3, 0, 1 => 2 | 3, 3, 0, 2 => 2 | 3, 3, 0, 3 => 2 | 3, 3, 1, 0 => 2
  | 3, 3, 1, 1 => 10 | 3, 3, 1, 2 => 10 | 3, 3, 1, 3 => 2 | 3, 3, 2, 0 => 2
  | 3, 3, 2, 1 => 10 | 3, 3, 2, 2 => 10 | 3, 3, 2, 3 => 2 | 3, 3, 3, 0 => 2 | 3, 3, 3, 1 => 2
  | 3, 3, 3, 2 => 2 | 3, 3, 3, 3 => 2
  | _, _, _, _ => 0

theorem mdcWeightTable_apply (m n i j : Fin 4) :
    mdcWeightTable m n i j =
      match m.val, n.val, j.val, i.val with
      | 0, _, _, _ => dcWeightTable 0 n i j
      | _, 0, _, _ => dcWeightTable m 0 i j
      | 1, 1, 0, 0 => 2 | 1, 1, 1, 1 => 2
      | 2, 1, 0, 0 => 2 | 2, 1, 0, 1 => 1 | 2, 1, 0, 2 => 1 | 2, 1, 1, 1 => 3 | 2, 1, 1, 2 => 1
      | 3, 1, 0, 0 => 2 | 3, 1, 0, 1 => 2 | 3, 1, 0, 2 => 2 | 3, 1, 0, 3 => 2 | 3, 1, 1, 1 => 4
      | 3, 1, 1, 2 => 4
      | 1, 2, 0, 0 => 2 | 1, 2, 1, 0 => 1 | 1, 2, 1, 1 => 3 | 1, 2, 2, 0 => 1 | 1, 2, 2, 1 => 1
      | 2, 2, 0, 0 => 2 | 2, 2, 0, 1 => 1 | 2, 2, 0, 2 => 1 | 2, 2, 1, 0 => 1 | 2, 2, 1, 1 => 5
      | 2, 2, 1, 2 => 2 | 2, 2, 2, 0 => 1 | 2, 2, 2, 1 => 2 | 2, 2, 2, 2 => 1
      | 3, 2, 0, 0 => 2 | 3, 2, 0, 1 => 2 | 3, 2, 0, 2 => 2 | 3, 2, 0, 3 => 2 | 3, 2, 1, 0 => 1
      | 3, 2, 1, 1 => 7 | 3, 2, 1, 2 => 7 | 3, 2, 1, 3 => 1 | 3, 2, 2, 0 => 1 | 3, 2, 2, 1 => 3
      | 3, 2, 2, 2 => 3 | 3, 2, 2, 3 => 1
      | 1, 3, 0, 0 => 2 | 1, 3, 1, 0 => 2 | 1, 3, 1, 1 => 4 | 1, 3, 2, 0 => 2 | 1, 3, 2, 1 => 4
      | 1, 3, 3, 0 => 2
      | 2, 3, 0, 0 => 2 | 2, 3, 0, 1 => 1 | 2, 3, 0, 2 => 1 | 2, 3, 1, 0 => 2 | 2, 3, 1, 1 => 7
      | 2, 3, 1, 2 => 3 | 2, 3, 2, 0 => 2 | 2, 3, 2, 1 => 7 | 2, 3, 2, 2 => 3 | 2, 3, 3, 0 => 2
      | 2, 3, 3, 1 => 1 | 2, 3, 3, 2 => 1
      | 3, 3, 0, 0 => 2 | 3, 3, 0, 1 => 2 | 3, 3, 0, 2 => 2 | 3, 3, 0, 3 => 2 | 3, 3, 1, 0 => 2
      | 3, 3, 1, 1 => 10 | 3, 3, 1, 2 => 10 | 3, 3, 1, 3 => 2 | 3, 3, 2, 0 => 2
      | 3, 3, 2, 1 => 10 | 3, 3, 2, 2 => 10 | 3, 3, 2, 3 => 2 | 3, 3, 3, 0 => 2 | 3, 3, 3, 1 => 2
      | 3, 3, 3, 2 => 2 | 3, 3, 3, 3 => 2
      | _, _, _, _ => 0 := by rfl

theorem mdcWeightTable_nonneg (m n i j : Fin 4) : 0 ≤ mdcWeightTable m n i j := by
  fin_cases m <;> fin_cases n <;> fin_cases i <;> fin_cases j <;> decide

theorem mdcWeightTable_sum (m n : Fin 4) :
    ∑ i : Fin 4, ∑ j : Fin 4, mdcWeightTable m n i j = 2 ^ (m.val + n.val) := by
  fin_cases m <;> fin_cases n <;> decide

theorem mdcWeightTable_boundary_eq_dc {m n : Fin 4} (h : m = 0 ∨ n = 0) (i j : Fin 4) :
    mdcWeightTable m n i j = dcWeightTable m n i j := by
  rcases h with rfl | rfl
  · rfl
  · fin_cases m <;> rfl

theorem mdcWeightTable_symm (m n i j : Fin 4) :
    mdcWeightTable m n i j = mdcWeightTable n m j i := by
  fin_cases m <;> fin_cases n <;> fin_cases i <;> fin_cases j <;> decide

section MDCSubpatch

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- Modified de Casteljau bottom-left subpatch `P'^{(MDC)}_{BL}` defined by `mdcWeightTable`. -/
noncomputable def mdcSubpatch (P : Fin 4 → Fin 4 → E) : Fin 4 → Fin 4 → E :=
  fun m n ↦ ∑ i : Fin 4, ∑ j : Fin 4,
    ((mdcWeightTable m n i j : ℝ) / (dcWeightDenom m n : ℝ)) • P i j

theorem mdcSubpatch_def (P : Fin 4 → Fin 4 → E) :
    mdcSubpatch P = fun m n ↦ ∑ i : Fin 4, ∑ j : Fin 4,
      ((mdcWeightTable m n i j : ℝ) / (dcWeightDenom m n : ℝ)) • P i j := by rfl

@[simp]
theorem mdcSubpatch_apply (P : Fin 4 → Fin 4 → E) (m n : Fin 4) :
    mdcSubpatch P m n = ∑ i : Fin 4, ∑ j : Fin 4,
      ((mdcWeightTable m n i j : ℝ) / (dcWeightDenom m n : ℝ)) • P i j := by rfl

theorem mdcSubpatch_transpose (P : Fin 4 → Fin 4 → E) :
    transposeGrid (mdcSubpatch P) = mdcSubpatch (transposeGrid P) := by
  funext m n
  simp only [transposeGrid_apply, mdcSubpatch_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [mdcWeightTable_symm n m j i]
  simp only [dcWeightDenom_apply, add_comm n.val m.val]

theorem mdcSubpatch_zero_row (P : Fin 4 → Fin 4 → E) (m : Fin 4) :
    mdcSubpatch P m 0 = BicubicBezier.deCasteljauSubpatch P 0 0 m 0 := by
  rw [← dcSubpatch_eq_deCasteljauSubpatch]
  simp only [mdcSubpatch_apply]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [mdcWeightTable_boundary_eq_dc (Or.inr rfl)]

theorem mdcSubpatch_zero_col (P : Fin 4 → Fin 4 → E) (n : Fin 4) :
    mdcSubpatch P 0 n = BicubicBezier.deCasteljauSubpatch P 0 0 0 n := by
  rw [← dcSubpatch_eq_deCasteljauSubpatch]
  simp only [mdcSubpatch_apply]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [mdcWeightTable_boundary_eq_dc (Or.inl rfl)]

theorem mdcSubpatch_zero_zero (P : Fin 4 → Fin 4 → E) :
    mdcSubpatch P 0 0 = P 0 0 := by
  have hw : ∀ i j : Fin 4, mdcWeightTable 0 0 i j = if i = 0 ∧ j = 0 then 1 else 0 := by
    intro i j; fin_cases i <;> fin_cases j <;> decide
  simp only [mdcSubpatch_apply, hw, dcWeightDenom_apply, Fin.sum_univ_four]
  norm_num

theorem mdcSubpatch_one_zero (P : Fin 4 → Fin 4 → E) :
    mdcSubpatch P 1 0 = (1 / 2 : ℝ) • (P 0 0 + P 1 0) := by
  have hw : ∀ i j : Fin 4,
      mdcWeightTable 1 0 i j = if (i = 0 ∨ i = 1) ∧ j = 0 then 1 else 0 := by
    intro i j; fin_cases i <;> fin_cases j <;> decide
  simp only [mdcSubpatch_apply, hw, dcWeightDenom_apply, Fin.sum_univ_four]
  norm_num

theorem mdcSubpatch_zero_one (P : Fin 4 → Fin 4 → E) :
    mdcSubpatch P 0 1 = (1 / 2 : ℝ) • (P 0 0 + P 0 1) := by
  have hw : ∀ i j : Fin 4,
      mdcWeightTable 0 1 i j = if i = 0 ∧ (j = 0 ∨ j = 1) then 1 else 0 := by
    intro i j; fin_cases i <;> fin_cases j <;> decide
  simp only [mdcSubpatch_apply, hw, dcWeightDenom_apply, Fin.sum_univ_four]
  norm_num

theorem mdcSubpatch_one_one (P : Fin 4 → Fin 4 → E) :
    mdcSubpatch P 1 1 = (1 / 2 : ℝ) • (P 0 0 + P 1 1) := by
  have hw : ∀ i j : Fin 4,
      mdcWeightTable 1 1 i j = if (i = 0 ∧ j = 0) ∨ (i = 1 ∧ j = 1) then 2 else 0 := by
    intro i j; fin_cases i <;> fin_cases j <;> decide
  simp only [mdcSubpatch_apply, hw, dcWeightDenom_apply, Fin.sum_univ_four]
  norm_num

theorem mdcSubpatch_add (P Q : Fin 4 → Fin 4 → E) :
    mdcSubpatch (fun i j ↦ P i j + Q i j) = fun m n ↦ mdcSubpatch P m n + mdcSubpatch Q m n := by
  funext m n; simp only [mdcSubpatch_apply, smul_add, Finset.sum_add_distrib]

theorem mdcSubpatch_smul (c : ℝ) (P : Fin 4 → Fin 4 → E) :
    mdcSubpatch (fun i j ↦ c • P i j) = fun m n ↦ c • mdcSubpatch P m n := by
  funext m n; simp only [mdcSubpatch_apply, Finset.smul_sum, smul_comm c]

theorem mdcSubpatch_const (x : E) :
    mdcSubpatch (fun _ _ ↦ x) = fun _ _ ↦ x := by
  funext m n
  simp only [mdcSubpatch_apply, ← Finset.sum_smul]
  have hsum' : ∑ i : Fin 4, ∑ j : Fin 4, (mdcWeightTable m n i j : ℝ) =
      (dcWeightDenom m n : ℝ) := by exact_mod_cast mdcWeightTable_sum m n
  have hd : (dcWeightDenom m n : ℝ) ≠ 0 := by
    simp only [dcWeightDenom_apply, Int.cast_pow, Int.cast_ofNat]; positivity
  simp only [div_eq_mul_inv, ← Finset.sum_mul, hsum', mul_inv_cancel₀ hd, one_smul]

theorem mdcSubpatch_map_linear {F : Type*} [AddCommGroup F] [Module ℝ F]
    (f : E →ₗ[ℝ] F) (P : Fin 4 → Fin 4 → E) :
    mdcSubpatch (fun i j ↦ f (P i j)) = fun m n ↦ f (mdcSubpatch P m n) := by
  funext m n; simp only [mdcSubpatch_apply, map_sum, map_smul]

theorem mdcSubpatch_map_affine {F : Type*} [AddCommGroup F] [Module ℝ F]
    (f : E →ₗ[ℝ] F) (t : F) (P : Fin 4 → Fin 4 → E) :
    mdcSubpatch (fun i j ↦ f (P i j) + t) = fun m n ↦ f (mdcSubpatch P m n) + t := by
  rw [mdcSubpatch_add, mdcSubpatch_map_linear, mdcSubpatch_const]

end MDCSubpatch

/-! ### 4. Iterative Level-1 Corner-Modified de Casteljau Characterization -/

section IterativeCharacterization

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- Standard level-1 bilinear centers `Q^{(1)}_{ab}` (`a, b : Fin 3`). -/
noncomputable def dcLevel1 (P : Fin 4 → Fin 4 → E) (a b : Fin 3) : E :=
  (1 / 4 : ℝ) •
    (P a.castSucc b.castSucc + P a.succ b.castSucc + P a.castSucc b.succ + P a.succ b.succ)

@[simp]
theorem dcLevel1_apply (P : Fin 4 → Fin 4 → E) (a b : Fin 3) :
    dcLevel1 P a b = (1 / 4 : ℝ) •
      (P a.castSucc b.castSucc + P a.succ b.castSucc + P a.castSucc b.succ + P a.succ b.succ) := by
  rfl

/-- Corner-modified level-1 centers replacing only the four corner bilinear averages `(0, 0)`,
`(2, 0)`, `(0, 2)`, `(2, 2)` by midpoint averages along each corner diagonal. -/
noncomputable def mdcLevel1 (P : Fin 4 → Fin 4 → E) (a b : Fin 3) : E :=
  match a.val, b.val with
  | 0, 0 => (1 / 2 : ℝ) • (P 0 0 + P 1 1)
  | 2, 0 => (1 / 2 : ℝ) • (P 3 0 + P 2 1)
  | 0, 2 => (1 / 2 : ℝ) • (P 0 3 + P 1 2)
  | 2, 2 => (1 / 2 : ℝ) • (P 3 3 + P 2 2)
  | _, _ => dcLevel1 P a b

theorem mdcLevel1_apply (P : Fin 4 → Fin 4 → E) (a b : Fin 3) :
    mdcLevel1 P a b = match a.val, b.val with
      | 0, 0 => (1 / 2 : ℝ) • (P 0 0 + P 1 1)
      | 2, 0 => (1 / 2 : ℝ) • (P 3 0 + P 2 1)
      | 0, 2 => (1 / 2 : ℝ) • (P 0 3 + P 1 2)
      | 2, 2 => (1 / 2 : ℝ) • (P 3 3 + P 2 2)
      | _, _ => dcLevel1 P a b := by rfl

/-- Level-2 bilinear averages `Q^{(2)}_{ab}` (`a, b : Fin 2`) from level-1 centers `Q1`. -/
noncomputable def dcLevel2 (Q1 : Fin 3 → Fin 3 → E) (a b : Fin 2) : E :=
  (1 / 4 : ℝ) •
    (Q1 a.castSucc b.castSucc + Q1 a.succ b.castSucc + Q1 a.castSucc b.succ + Q1 a.succ b.succ)

@[simp]
theorem dcLevel2_apply (Q1 : Fin 3 → Fin 3 → E) (a b : Fin 2) :
    dcLevel2 Q1 a b = (1 / 4 : ℝ) • (Q1 a.castSucc b.castSucc + Q1 a.succ b.castSucc +
      Q1 a.castSucc b.succ + Q1 a.succ b.succ) := by rfl

/-- Level-3 bilinear center `Q^{(3)}` from level-2 centers `Q2`. -/
noncomputable def dcLevel3 (Q2 : Fin 2 → Fin 2 → E) : E :=
  (1 / 4 : ℝ) • (Q2 0 0 + Q2 1 0 + Q2 0 1 + Q2 1 1)

@[simp]
theorem dcLevel3_apply (Q2 : Fin 2 → Fin 2 → E) :
    dcLevel3 Q2 = (1 / 4 : ℝ) • (Q2 0 0 + Q2 1 0 + Q2 0 1 + Q2 1 1) := by rfl

/-- Assemble the bottom-left subpatch from boundary grid `P` and level-1 centers `Q1` using
standard 1D boundary subdivision and standard level-2/level-3 bilinear averaging. -/
noncomputable def blSubpatchFromLevel1 (P : Fin 4 → Fin 4 → E) (Q1 : Fin 3 → Fin 3 → E) :
    Fin 4 → Fin 4 → E :=
  fun m n ↦ match m.val, n.val with
  | 0, 0 => P 0 0 | 1, 1 => Q1 0 0 | 2, 2 => dcLevel2 Q1 0 0 | 3, 3 => dcLevel3 (dcLevel2 Q1)
  | 0, 1 => (1 / 2 : ℝ) • (P 0 0 + P 0 1) | 1, 0 => (1 / 2 : ℝ) • (P 0 0 + P 1 0)
  | 2, 1 => (1 / 2 : ℝ) • (Q1 0 0 + Q1 1 0) | 1, 2 => (1 / 2 : ℝ) • (Q1 0 0 + Q1 0 1)
  | 3, 2 => (1 / 2 : ℝ) • (dcLevel2 Q1 0 0 + dcLevel2 Q1 1 0)
  | 2, 3 => (1 / 2 : ℝ) • (dcLevel2 Q1 0 0 + dcLevel2 Q1 0 1)
  | 0, 2 => (1 / 4 : ℝ) • (P 0 0 + (2 : ℝ) • P 0 1 + P 0 2)
  | 2, 0 => (1 / 4 : ℝ) • (P 0 0 + (2 : ℝ) • P 1 0 + P 2 0)
  | 3, 1 => (1 / 4 : ℝ) • (Q1 0 0 + (2 : ℝ) • Q1 1 0 + Q1 2 0)
  | 1, 3 => (1 / 4 : ℝ) • (Q1 0 0 + (2 : ℝ) • Q1 0 1 + Q1 0 2)
  | 0, 3 => (1 / 8 : ℝ) • (P 0 0 + (3 : ℝ) • P 0 1 + (3 : ℝ) • P 0 2 + P 0 3)
  | 3, 0 => (1 / 8 : ℝ) • (P 0 0 + (3 : ℝ) • P 1 0 + (3 : ℝ) • P 2 0 + P 3 0)
  | _, _ => 0

theorem blSubpatchFromLevel1_apply (P : Fin 4 → Fin 4 → E) (Q1 : Fin 3 → Fin 3 → E)
    (m n : Fin 4) :
    blSubpatchFromLevel1 P Q1 m n = match m.val, n.val with
      | 0, 0 => P 0 0 | 1, 1 => Q1 0 0 | 2, 2 => dcLevel2 Q1 0 0 | 3, 3 => dcLevel3 (dcLevel2 Q1)
      | 0, 1 => (1 / 2 : ℝ) • (P 0 0 + P 0 1) | 1, 0 => (1 / 2 : ℝ) • (P 0 0 + P 1 0)
      | 2, 1 => (1 / 2 : ℝ) • (Q1 0 0 + Q1 1 0) | 1, 2 => (1 / 2 : ℝ) • (Q1 0 0 + Q1 0 1)
      | 3, 2 => (1 / 2 : ℝ) • (dcLevel2 Q1 0 0 + dcLevel2 Q1 1 0)
      | 2, 3 => (1 / 2 : ℝ) • (dcLevel2 Q1 0 0 + dcLevel2 Q1 0 1)
      | 0, 2 => (1 / 4 : ℝ) • (P 0 0 + (2 : ℝ) • P 0 1 + P 0 2)
      | 2, 0 => (1 / 4 : ℝ) • (P 0 0 + (2 : ℝ) • P 1 0 + P 2 0)
      | 3, 1 => (1 / 4 : ℝ) • (Q1 0 0 + (2 : ℝ) • Q1 1 0 + Q1 2 0)
      | 1, 3 => (1 / 4 : ℝ) • (Q1 0 0 + (2 : ℝ) • Q1 0 1 + Q1 0 2)
      | 0, 3 => (1 / 8 : ℝ) • (P 0 0 + (3 : ℝ) • P 0 1 + (3 : ℝ) • P 0 2 + P 0 3)
      | 3, 0 => (1 / 8 : ℝ) • (P 0 0 + (3 : ℝ) • P 1 0 + (3 : ℝ) • P 2 0 + P 3 0)
      | _, _ => 0 := by rfl

/-- Iterative level-1 corner-modified de Casteljau bottom-left subpatch (`article.tex:498`). -/
noncomputable def mdcCornerModDeCasteljau (P : Fin 4 → Fin 4 → E) : Fin 4 → Fin 4 → E :=
  blSubpatchFromLevel1 P (mdcLevel1 P)

theorem mdcCornerModDeCasteljau_def (P : Fin 4 → Fin 4 → E) :
    mdcCornerModDeCasteljau P = blSubpatchFromLevel1 P (mdcLevel1 P) := by rfl

@[simp]
theorem mdcCornerModDeCasteljau_apply (P : Fin 4 → Fin 4 → E) (m n : Fin 4) :
    mdcCornerModDeCasteljau P m n = blSubpatchFromLevel1 P (mdcLevel1 P) m n := by rfl

theorem dcLevel1_transposeGrid (P : Fin 4 → Fin 4 → E) (a b : Fin 3) :
    dcLevel1 (transposeGrid P) a b = dcLevel1 P b a := by
  simp only [dcLevel1_apply, transposeGrid_apply]; module

theorem dcLevel1_reflectGridU (P : Fin 4 → Fin 4 → E) (a b : Fin 3) :
    dcLevel1 (reflectGridU P) a b = dcLevel1 P ⟨2 - a.val, by omega⟩ b := by
  fin_cases a <;> fin_cases b <;>
  · simp only [dcLevel1_apply, reflectGridU_apply]; dsimp; module

theorem dcLevel1_reflectGridV (P : Fin 4 → Fin 4 → E) (a b : Fin 3) :
    dcLevel1 (reflectGridV P) a b = dcLevel1 P a ⟨2 - b.val, by omega⟩ := by
  fin_cases a <;> fin_cases b <;>
  · simp only [dcLevel1_apply, reflectGridV_apply]; dsimp; module

theorem mdcLevel1_transposeGrid (P : Fin 4 → Fin 4 → E) (a b : Fin 3) :
    mdcLevel1 (transposeGrid P) a b = mdcLevel1 P b a := by
  fin_cases a <;> fin_cases b <;>
    simp only [mdcLevel1_apply, dcLevel1_transposeGrid, transposeGrid_apply]

theorem mdcLevel1_reflectGridU (P : Fin 4 → Fin 4 → E) (a b : Fin 3) :
    mdcLevel1 (reflectGridU P) a b = mdcLevel1 P ⟨2 - a.val, by omega⟩ b := by
  fin_cases a <;> fin_cases b <;>
    simp only [mdcLevel1_apply, dcLevel1_reflectGridU, reflectGridU_apply] <;> rfl

theorem mdcLevel1_reflectGridV (P : Fin 4 → Fin 4 → E) (a b : Fin 3) :
    mdcLevel1 (reflectGridV P) a b = mdcLevel1 P a ⟨2 - b.val, by omega⟩ := by
  fin_cases a <;> fin_cases b <;>
    simp only [mdcLevel1_apply, dcLevel1_reflectGridV, reflectGridV_apply] <;> rfl

theorem mdcLevel1_reflectGridUV (P : Fin 4 → Fin 4 → E) (a b : Fin 3) :
    mdcLevel1 (reflectGridUV P) a b =
      mdcLevel1 P ⟨2 - a.val, by omega⟩ ⟨2 - b.val, by omega⟩ := by
  rw [reflectGridUV_eq_reflectGridU_reflectGridV, mdcLevel1_reflectGridU, mdcLevel1_reflectGridV]

theorem dcSubpatch_eq_blSubpatchFromLevel1 (P : Fin 4 → Fin 4 → E) :
    BicubicBezier.deCasteljauSubpatch P 0 0 = blSubpatchFromLevel1 P (dcLevel1 P) := by
  funext m n
  rw [← dcSubpatch_eq_deCasteljauSubpatch]
  fin_cases m <;> fin_cases n <;>
    (simp only [Fin.sum_univ_four, dcWeightTable_apply, dcWeightDenom_apply,
      blSubpatchFromLevel1_apply, dcLevel2_apply, dcLevel3_apply, dcLevel1_apply,
      smul_add, smul_smul]
     norm_num [dcWeight1D])
  all_goals module

/-! ### 5. Corner Twists and Exact Residual Decomposition -/

/-- Corner twist `D_{ab}` (`00 ↦ (0,0)`, `10 ↦ (2,0)`, `01 ↦ (0,2)`, `11 ↦ (2,2)`) measuring the
deviation between the midpoint diagonal average and the standard bilinear center. -/
noncomputable def cornerTwist (P : Fin 4 → Fin 4 → E) (a b : Fin 2) : E :=
  (1 / 4 : ℝ) •
    (P (if a = 0 then 0 else 3) (if b = 0 then 0 else 3) -
     P (if a = 0 then 1 else 2) (if b = 0 then 0 else 3) -
     P (if a = 0 then 0 else 3) (if b = 0 then 1 else 2) +
     P (if a = 0 then 1 else 2) (if b = 0 then 1 else 2))

theorem cornerTwist_def (P : Fin 4 → Fin 4 → E) :
    cornerTwist P = fun a b ↦ (1 / 4 : ℝ) •
      (P (if a = 0 then 0 else 3) (if b = 0 then 0 else 3) -
       P (if a = 0 then 1 else 2) (if b = 0 then 0 else 3) -
       P (if a = 0 then 0 else 3) (if b = 0 then 1 else 2) +
       P (if a = 0 then 1 else 2) (if b = 0 then 1 else 2)) := by rfl

@[simp]
theorem cornerTwist_apply (P : Fin 4 → Fin 4 → E) (a b : Fin 2) :
    cornerTwist P a b = (1 / 4 : ℝ) •
      (P (if a = 0 then 0 else 3) (if b = 0 then 0 else 3) -
       P (if a = 0 then 1 else 2) (if b = 0 then 0 else 3) -
       P (if a = 0 then 0 else 3) (if b = 0 then 1 else 2) +
       P (if a = 0 then 1 else 2) (if b = 0 then 1 else 2)) := by rfl

theorem cornerTwist_add (P Q : Fin 4 → Fin 4 → E) (a b : Fin 2) :
    cornerTwist (fun i j ↦ P i j + Q i j) a b = cornerTwist P a b + cornerTwist Q a b := by
  simp only [cornerTwist_apply]; module

theorem cornerTwist_smul (c : ℝ) (P : Fin 4 → Fin 4 → E) (a b : Fin 2) :
    cornerTwist (fun i j ↦ c • P i j) a b = c • cornerTwist P a b := by
  simp only [cornerTwist_apply]; module

theorem cornerTwist_const (x : E) (a b : Fin 2) :
    cornerTwist (fun _ _ ↦ x) a b = 0 := by
  simp only [cornerTwist_apply]; module

theorem cornerTwist_transpose (P : Fin 4 → Fin 4 → E) (a b : Fin 2) :
    cornerTwist (transposeGrid P) a b = cornerTwist P b a := by
  simp only [cornerTwist_apply, transposeGrid_apply]; module

theorem cornerTwist_reflectGridU (P : Fin 4 → Fin 4 → E) (a b : Fin 2) :
    cornerTwist (reflectGridU P) a b = cornerTwist P (a + 1) b := by
  fin_cases a <;> fin_cases b <;> rfl

theorem cornerTwist_reflectGridV (P : Fin 4 → Fin 4 → E) (a b : Fin 2) :
    cornerTwist (reflectGridV P) a b = cornerTwist P a (b + 1) := by
  fin_cases a <;> fin_cases b <;> rfl

theorem cornerTwist_reflectGridUV (P : Fin 4 → Fin 4 → E) (a b : Fin 2) :
    cornerTwist (reflectGridUV P) a b = cornerTwist P (a + 1) (b + 1) := by
  rw [reflectGridUV_eq_reflectGridU_reflectGridV, cornerTwist_reflectGridU,
    cornerTwist_reflectGridV]

theorem mdcLevel1_sub_dcLevel1 (P : Fin 4 → Fin 4 → E) (a b : Fin 3) :
    mdcLevel1 P a b - dcLevel1 P a b =
      match a.val, b.val with
      | 0, 0 => cornerTwist P 0 0 | 2, 0 => cornerTwist P 1 0
      | 0, 2 => cornerTwist P 0 1 | 2, 2 => cornerTwist P 1 1 | _, _ => 0 := by
  fin_cases a <;> fin_cases b <;>
    (simp only [mdcLevel1_apply, dcLevel1_apply, cornerTwist_apply]; norm_num)
  all_goals module

private theorem blSubpatchFromLevel1_sub (P : Fin 4 → Fin 4 → E)
    (Q1 Q1' : Fin 3 → Fin 3 → E) (m n : Fin 4) :
    blSubpatchFromLevel1 P Q1 m n - blSubpatchFromLevel1 P Q1' m n =
      let d (a b : Fin 3) : E := Q1 a b - Q1' a b
      match m.val, n.val with
      | 1, 1 => d 0 0
      | 2, 1 => (1 / 2 : ℝ) • (d 0 0 + d 1 0) | 1, 2 => (1 / 2 : ℝ) • (d 0 0 + d 0 1)
      | 3, 1 => (1 / 4 : ℝ) • (d 0 0 + (2 : ℝ) • d 1 0 + d 2 0)
      | 1, 3 => (1 / 4 : ℝ) • (d 0 0 + (2 : ℝ) • d 0 1 + d 0 2)
      | 2, 2 => (1 / 4 : ℝ) • (d 0 0 + d 1 0 + d 0 1 + d 1 1)
      | 3, 2 => (1 / 8 : ℝ) •
          (d 0 0 + (2 : ℝ) • d 1 0 + d 2 0 + d 0 1 + (2 : ℝ) • d 1 1 + d 2 1)
      | 2, 3 => (1 / 8 : ℝ) •
          (d 0 0 + d 1 0 + (2 : ℝ) • d 0 1 + (2 : ℝ) • d 1 1 + d 0 2 + d 1 2)
      | 3, 3 => (1 / 16 : ℝ) • (d 0 0 + (2 : ℝ) • d 1 0 + d 2 0 + (2 : ℝ) • d 0 1 +
          (4 : ℝ) • d 1 1 + (2 : ℝ) • d 2 1 + d 0 2 + (2 : ℝ) • d 1 2 + d 2 2)
      | _, _ => 0 := by
  have hc0 : (0 : Fin 2).castSucc = 0 := rfl
  have hc1 : (1 : Fin 2).castSucc = 1 := rfl
  have hs0 : (0 : Fin 2).succ = 1 := rfl
  have hs1 : (1 : Fin 2).succ = 2 := rfl
  fin_cases m <;> fin_cases n <;>
    simp only [blSubpatchFromLevel1_apply, dcLevel2_apply, dcLevel3_apply, hc0, hc1, hs0, hs1]
  all_goals module

private theorem mdcCornerModDeCasteljau_sub_dcSubpatch (P : Fin 4 → Fin 4 → E) (m n : Fin 4) :
    mdcCornerModDeCasteljau P m n - BicubicBezier.deCasteljauSubpatch P 0 0 m n =
      match m.val, n.val with
      | 1, 1 => cornerTwist P 0 0
      | 2, 1 => (1 / 2 : ℝ) • cornerTwist P 0 0 | 1, 2 => (1 / 2 : ℝ) • cornerTwist P 0 0
      | 2, 2 => (1 / 4 : ℝ) • cornerTwist P 0 0
      | 3, 1 => (1 / 4 : ℝ) • (cornerTwist P 0 0 + cornerTwist P 1 0)
      | 3, 2 => (1 / 8 : ℝ) • (cornerTwist P 0 0 + cornerTwist P 1 0)
      | 1, 3 => (1 / 4 : ℝ) • (cornerTwist P 0 0 + cornerTwist P 0 1)
      | 2, 3 => (1 / 8 : ℝ) • (cornerTwist P 0 0 + cornerTwist P 0 1)
      | 3, 3 => (1 / 16 : ℝ) •
          (cornerTwist P 0 0 + cornerTwist P 1 0 + cornerTwist P 0 1 + cornerTwist P 1 1)
      | _, _ => 0 := by
  rw [mdcCornerModDeCasteljau_apply, dcSubpatch_eq_blSubpatchFromLevel1, blSubpatchFromLevel1_sub]
  simp only [mdcLevel1_sub_dcLevel1]
  fin_cases m <;> fin_cases n <;> simp only [Fin.val_zero, Fin.val_two] <;> module

private def twistMask (a b : Fin 2) (i j : Fin 4) : ℤ :=
  let i0 : ℤ := if a.val = 0 then 0 else 3
  let i1 : ℤ := if a.val = 0 then 1 else 2
  let j0 : ℤ := if b.val = 0 then 0 else 3
  let j1 : ℤ := if b.val = 0 then 1 else 2
  (if (i.val : ℤ) = i0 ∧ (j.val : ℤ) = j0 then 1 else 0) -
  (if (i.val : ℤ) = i1 ∧ (j.val : ℤ) = j0 then 1 else 0) -
  (if (i.val : ℤ) = i0 ∧ (j.val : ℤ) = j1 then 1 else 0) +
  (if (i.val : ℤ) = i1 ∧ (j.val : ℤ) = j1 then 1 else 0)

private theorem sum_twistMask_smul (P : Fin 4 → Fin 4 → E) (a b : Fin 2) :
    ∑ i : Fin 4, ∑ j : Fin 4, ((twistMask a b i j : ℝ) / 4) • P i j = cornerTwist P a b := by
  fin_cases a <;> fin_cases b <;>
  · simp only [Fin.sum_univ_four, cornerTwist_apply, Fin.isValue]
    norm_num [twistMask]; module

private theorem mdcWeightTable_sub_dcWeightTable (m n i j : Fin 4) :
    mdcWeightTable m n i j - dcWeightTable m n i j =
      match m.val, n.val with
      | 1, 1 => twistMask 0 0 i j | 2, 1 => twistMask 0 0 i j
      | 1, 2 => twistMask 0 0 i j | 2, 2 => twistMask 0 0 i j
      | 3, 1 => twistMask 0 0 i j + twistMask 1 0 i j
      | 3, 2 => twistMask 0 0 i j + twistMask 1 0 i j
      | 1, 3 => twistMask 0 0 i j + twistMask 0 1 i j
      | 2, 3 => twistMask 0 0 i j + twistMask 0 1 i j
      | 3, 3 => twistMask 0 0 i j + twistMask 1 0 i j + twistMask 0 1 i j + twistMask 1 1 i j
      | _, _ => 0 := by
  fin_cases m <;> fin_cases n <;> fin_cases i <;> fin_cases j <;> decide

theorem mdcSubpatch_sub_dcSubpatch (P : Fin 4 → Fin 4 → E) (m n : Fin 4) :
    mdcSubpatch P m n - BicubicBezier.deCasteljauSubpatch P 0 0 m n =
      match m.val, n.val with
      | 1, 1 => cornerTwist P 0 0
      | 2, 1 => (1 / 2 : ℝ) • cornerTwist P 0 0 | 1, 2 => (1 / 2 : ℝ) • cornerTwist P 0 0
      | 2, 2 => (1 / 4 : ℝ) • cornerTwist P 0 0
      | 3, 1 => (1 / 4 : ℝ) • (cornerTwist P 0 0 + cornerTwist P 1 0)
      | 3, 2 => (1 / 8 : ℝ) • (cornerTwist P 0 0 + cornerTwist P 1 0)
      | 1, 3 => (1 / 4 : ℝ) • (cornerTwist P 0 0 + cornerTwist P 0 1)
      | 2, 3 => (1 / 8 : ℝ) • (cornerTwist P 0 0 + cornerTwist P 0 1)
      | 3, 3 => (1 / 16 : ℝ) •
          (cornerTwist P 0 0 + cornerTwist P 1 0 + cornerTwist P 0 1 + cornerTwist P 1 1)
      | _, _ => 0 := by
  rw [← dcSubpatch_eq_deCasteljauSubpatch]
  simp only [mdcSubpatch_apply, ← Finset.sum_sub_distrib, ← sub_smul]
  have hdiff : ∀ i j : Fin 4,
      ((mdcWeightTable m n i j : ℝ) / (dcWeightDenom m n : ℝ) -
        (dcWeightTable m n i j : ℝ) / (dcWeightDenom m n : ℝ)) • P i j =
      ((4 : ℝ) / (dcWeightDenom m n : ℝ)) •
        ((((mdcWeightTable m n i j - dcWeightTable m n i j : ℤ) : ℝ) / 4) • P i j) := by
    intro i j; rw [smul_smul, Int.cast_sub]; congr 1; ring
  simp_rw [hdiff, ← Finset.smul_sum, mdcWeightTable_sub_dcWeightTable]
  fin_cases m <;> fin_cases n <;>
  · dsimp only [Fin.val_zero, Fin.val_one, Fin.val_two, Fin.val_ofNat]
    simp only [Int.cast_add, add_div, add_smul, Finset.sum_add_distrib, sum_twistMask_smul,
      dcWeightDenom_apply, Int.cast_zero, zero_div, zero_smul, Finset.sum_const_zero]
    norm_num

theorem mdcSubpatch_eq_mdcCornerModDeCasteljau (P : Fin 4 → Fin 4 → E) :
    mdcSubpatch P = mdcCornerModDeCasteljau P := by
  funext m n
  exact sub_left_injective
    ((mdcSubpatch_sub_dcSubpatch P m n).trans (mdcCornerModDeCasteljau_sub_dcSubpatch P m n).symm)

theorem mdcSubpatch_eq_dc_of_zero_twists (P : Fin 4 → Fin 4 → E)
    (h : ∀ a b : Fin 2, cornerTwist P a b = 0) :
    mdcSubpatch P = BicubicBezier.deCasteljauSubpatch P 0 0 := by
  funext m n
  rw [← sub_eq_zero, mdcSubpatch_sub_dcSubpatch]
  fin_cases m <;> fin_cases n <;> simp only [h, add_zero, smul_zero]

theorem mdcSubpatch_eq_dc_iff_zero_twists (P : Fin 4 → Fin 4 → E) :
    mdcSubpatch P = BicubicBezier.deCasteljauSubpatch P 0 0 ↔
      ∀ a b : Fin 2, cornerTwist P a b = 0 := by
  refine ⟨fun h ↦ ?_, mdcSubpatch_eq_dc_of_zero_twists P⟩
  have hsub : ∀ m n : Fin 4, mdcSubpatch P m n - BicubicBezier.deCasteljauSubpatch P 0 0 m n = 0 :=
    fun m n ↦ sub_eq_zero.mpr (congrFun (congrFun h m) n)
  have h00 : cornerTwist P 0 0 = 0 := by
    have h11 := hsub 1 1; rw [mdcSubpatch_sub_dcSubpatch] at h11; exact h11
  have h10 : cornerTwist P 1 0 = 0 := by
    have h31 := hsub 3 1; rw [mdcSubpatch_sub_dcSubpatch] at h31
    simp only [Fin.val_one, h00, zero_add] at h31
    simpa [smul_smul] using congrArg ((4 : ℝ) • ·) h31
  have h01 : cornerTwist P 0 1 = 0 := by
    have h13 := hsub 1 3; rw [mdcSubpatch_sub_dcSubpatch] at h13
    simp only [Fin.val_one, h00, zero_add] at h13
    simpa [smul_smul] using congrArg ((4 : ℝ) • ·) h13
  have h11 : cornerTwist P 1 1 = 0 := by
    have h33 := hsub 3 3; rw [mdcSubpatch_sub_dcSubpatch] at h33
    simp only [h00, h10, h01, zero_add] at h33
    simpa [smul_smul] using congrArg ((16 : ℝ) • ·) h33
  intro a b; fin_cases a <;> fin_cases b <;> assumption

/-! ### 6. Naive Single-Corner-Only Modification -/

/-- Level-1 grid replacing only the single `(0, 0)` corner center (`article.tex:496–498`). -/
noncomputable def singleCornerMDCLevel1 (P : Fin 4 → Fin 4 → E) (a b : Fin 3) : E :=
  if a.val = 0 ∧ b.val = 0 then (1 / 2 : ℝ) • (P 0 0 + P 1 1) else dcLevel1 P a b

theorem singleCornerMDCLevel1_apply (P : Fin 4 → Fin 4 → E) (a b : Fin 3) :
    singleCornerMDCLevel1 P a b =
      if a.val = 0 ∧ b.val = 0 then (1 / 2 : ℝ) • (P 0 0 + P 1 1) else dcLevel1 P a b := by rfl

/-- Naive single-corner modified de Casteljau bottom-left subpatch. -/
noncomputable def singleCornerMDCSubpatch (P : Fin 4 → Fin 4 → E) : Fin 4 → Fin 4 → E :=
  blSubpatchFromLevel1 P (singleCornerMDCLevel1 P)

theorem singleCornerMDCSubpatch_def (P : Fin 4 → Fin 4 → E) :
    singleCornerMDCSubpatch P = blSubpatchFromLevel1 P (singleCornerMDCLevel1 P) := by rfl

@[simp]
theorem singleCornerMDCSubpatch_apply (P : Fin 4 → Fin 4 → E) (m n : Fin 4) :
    singleCornerMDCSubpatch P m n =
      blSubpatchFromLevel1 P (singleCornerMDCLevel1 P) m n := by rfl

theorem singleCornerMDCSubpatch_sub_dcSubpatch (P : Fin 4 → Fin 4 → E) (m n : Fin 4) :
    singleCornerMDCSubpatch P m n - BicubicBezier.deCasteljauSubpatch P 0 0 m n =
      match m.val, n.val with
      | 1, 1 => cornerTwist P 0 0
      | 2, 1 => (1 / 2 : ℝ) • cornerTwist P 0 0 | 1, 2 => (1 / 2 : ℝ) • cornerTwist P 0 0
      | 2, 2 => (1 / 4 : ℝ) • cornerTwist P 0 0
      | 3, 1 => (1 / 4 : ℝ) • cornerTwist P 0 0 | 1, 3 => (1 / 4 : ℝ) • cornerTwist P 0 0
      | 3, 2 => (1 / 8 : ℝ) • cornerTwist P 0 0 | 2, 3 => (1 / 8 : ℝ) • cornerTwist P 0 0
      | 3, 3 => (1 / 16 : ℝ) • cornerTwist P 0 0
      | _, _ => 0 := by
  rw [singleCornerMDCSubpatch_apply, dcSubpatch_eq_blSubpatchFromLevel1, blSubpatchFromLevel1_sub]
  have hd : ∀ a b : Fin 3, singleCornerMDCLevel1 P a b - dcLevel1 P a b =
      match a.val, b.val with | 0, 0 => cornerTwist P 0 0 | _, _ => 0 := by
    intro a b
    fin_cases a <;> fin_cases b <;>
      (simp only [singleCornerMDCLevel1_apply, dcLevel1_apply, cornerTwist_apply]; norm_num)
    module
  simp only [hd]
  fin_cases m <;> fin_cases n <;> simp only [Fin.val_zero] <;> module

theorem singleCornerMDCSubpatch_three_sub_dcSubpatch (P : Fin 4 → Fin 4 → E) (j : Fin 4) :
    singleCornerMDCSubpatch P 3 j - BicubicBezier.deCasteljauSubpatch P 0 0 3 j =
      match j.val with
      | 0 => 0
      | 1 => (1 / 4 : ℝ) • cornerTwist P 0 0
      | 2 => (1 / 8 : ℝ) • cornerTwist P 0 0
      | 3 => (1 / 16 : ℝ) • cornerTwist P 0 0
      | _ => 0 := by
  rw [singleCornerMDCSubpatch_sub_dcSubpatch]
  fin_cases j <;> rfl

end IterativeCharacterization

end Papers.arxiv_2402_04319
