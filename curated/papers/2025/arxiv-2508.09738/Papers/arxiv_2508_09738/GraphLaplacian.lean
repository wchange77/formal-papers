/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chiara Faccio, Margherita Porcelli,
   Francesco Rinaldi, Martin Stoll, "Fast and Simple Multiclass Data Segmentation: An
   Eigendecomposition and Projection-Free Approach", arXiv:2508.09738,
   https://arxiv.org/abs/2508.09738, DOI: https://doi.org/10.1137/25m1787719. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.HermitianInverse
public import PaperLib.LinearAlgebra.Matrix.MatrixSpectral
public import PaperLib.Optimization.FirstOrder.SemismoothSimplex
public import Mathlib.Analysis.Convex.Extreme
public import TauCeti.Analysis.Matrix.Eigenvalues.Basic

import Mathlib.Analysis.Convex.KreinMilman
import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm

/-!
# Weighted Graph Laplacians, Spectral Bounds, and Multiclass Simplex Geometry

Linear-algebraic and convex-geometric foundations for penalty-based multiclass data segmentation on
weighted undirected graphs under standard Lean axioms: Gaussian similarity weights, combinatorial /
symmetric normalized / random-walk graph Laplacians with `[0, 2]` spectral bounds, mixed
Frobenius-operator norm bounds on `Matrix.IsHermitian.maxEigenvalue`, and simplex / binary
partition geometry built on `Optimization.stdSimplex` with extreme points, convex hull, and
Frobenius diameter.

## Main declarations

* **Weighted graph Laplacians**: `gaussianWeightMatrix`, `vertexDegree`, `degreeMatrix`,
  `invSqrtDegreeMatrix`, `invDegreeMatrix`, `combLaplacian`, `posSemidef_combLaplacian`,
  `symNormLaplacian`, `posSemidef_symNormLaplacian`, `eigenvalues₀_symNormLaplacian_nonneg`,
  `eigenvalues₀_symNormLaplacian_le_two`, `rwLaplacian`,
  `rwLaplacian_eq_similarity_symNormLaplacian` (all in `Papers.arxiv_2508_09738`).
* **Largest eigenvalue and Frobenius bounds**: `maxSingularValue_eq_maxEigenvalue`,
  `maxEigenvalue_pos_iff`, `frobenius_norm_mul_le_maxSingularValue`,
  `frobenius_norm_diagonal_mul_le`, `frobenius_inner_posSemidef_le_maxEigenvalue`,
  `frobenius_inner_posSemidef_nonneg`.
* **Simplex and partition geometry**: `toLp_single_mem_stdSimplex`, `binarySimplex`,
  `stdSimplex_eq_convexHull_single`, `extremePoints_stdSimplex`, `feasibleSet`, `binaryFeasibleSet`,
  `extremePoints_feasibleSet`, `feasibleSet_eq_convexHull_binaryFeasibleSet`, `diam_feasibleSet`,
  `isGreatest_frobenius_norm_sub_feasibleSet`, `diam_feasibleSet_fin`.

## Source correspondence

* `main.tex` (`arXiv:2508.09738`), Section 1 (lines 122–136):
  Gaussian weights, degrees, `L = D - W`, `L_s = I - D^{-1/2} W D^{-1/2}`, and `L_w = I - D^{-1} W`.
* `main.tex`, Section 2 (`\label{fs}`, lines 191–196, 270–272) and
  Section 4 (line 406): `Δ_{K-1}` (`Optimization.stdSimplex`), `Σ`, `Σ̄`, extreme points, and
  `Σ = \mathrm{conv}(Σ̄)`.
* `main.tex`, `\label{pr:diam}` (lines 243, 893–899):
  `diam_feasibleSet`, `isGreatest_frobenius_norm_sub_feasibleSet`, and `diam_feasibleSet_fin`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2508_09738

open Finset Matrix PaperLib
open scoped InnerProductSpace

/-! ### 1. Weighted Graph Matrices and Laplacians -/

section GaussianWeight
variable {V ι : Type*} [Fintype ι]

/-- Gaussian similarity weight matrix with `(i, j)`-entry `\exp(-‖x_i - x_j‖² / (2 σ²))`. -/
noncomputable def gaussianWeightMatrix (x : V → EuclideanSpace ℝ ι) (σ : ℝ) : Matrix V V ℝ :=
  Matrix.of fun i j ↦ Real.exp (-‖x i - x j‖ ^ 2 / (2 * σ ^ 2))
/-- Definitional expansion of `gaussianWeightMatrix`. -/
theorem gaussianWeightMatrix_def (x : V → EuclideanSpace ℝ ι) (σ : ℝ) :
    gaussianWeightMatrix x σ = Matrix.of fun i j ↦ Real.exp (-‖x i - x j‖ ^ 2 / (2 * σ ^ 2)) := by
  rfl
@[simp, grind =] theorem gaussianWeightMatrix_apply (x : V → EuclideanSpace ℝ ι) (σ : ℝ) (i j : V) :
    gaussianWeightMatrix x σ i j = Real.exp (-‖x i - x j‖ ^ 2 / (2 * σ ^ 2)) := by
  rfl

/-- The Gaussian similarity weight matrix is symmetric. -/
theorem isSymm_gaussianWeightMatrix (x : V → EuclideanSpace ℝ ι) (σ : ℝ) :
    (gaussianWeightMatrix x σ).IsSymm := by ext i j; simp [norm_sub_rev]
/-- Every entry of `gaussianWeightMatrix x σ` is strictly positive. -/
theorem gaussianWeightMatrix_pos (x : V → EuclideanSpace ℝ ι) (σ : ℝ) (i j : V) :
    0 < gaussianWeightMatrix x σ i j := Real.exp_pos _
/-- Every entry of `gaussianWeightMatrix x σ` is nonnegative. -/
theorem gaussianWeightMatrix_nonneg (x : V → EuclideanSpace ℝ ι) (σ : ℝ) (i j : V) :
    0 ≤ gaussianWeightMatrix x σ i j := (gaussianWeightMatrix_pos x σ i j).le
/-- Every diagonal entry of `gaussianWeightMatrix x σ` equals `1`. -/
theorem gaussianWeightMatrix_apply_self (x : V → EuclideanSpace ℝ ι) (σ : ℝ) (i : V) :
    gaussianWeightMatrix x σ i i = 1 := by simp
/-- Each row sum of `gaussianWeightMatrix x σ` over a finite vertex type is strictly positive. -/
theorem sum_gaussianWeightMatrix_pos [Fintype V] (x : V → EuclideanSpace ℝ ι) (σ : ℝ) (i : V) :
    0 < ∑ j : V, gaussianWeightMatrix x σ i j :=
  Finset.sum_pos (fun j _ ↦ gaussianWeightMatrix_pos x σ i j) ⟨i, Finset.mem_univ i⟩
end GaussianWeight

section DegreeAndLaplacians
variable {V : Type*} [Fintype V]

/-- Row-sum degree `d_i = ∑_j W_{ij}` of vertex `i` with respect to weight matrix `W`. -/
def vertexDegree (W : Matrix V V ℝ) (i : V) : ℝ := ∑ j, W i j
/-- Definitional expansion of `vertexDegree`. -/
theorem vertexDegree_def (W : Matrix V V ℝ) : vertexDegree W = fun i ↦ ∑ j, W i j := by rfl
@[simp, grind =] theorem vertexDegree_apply (W : Matrix V V ℝ) (i : V) :
    vertexDegree W i = ∑ j, W i j := by rfl

section DecidableV
variable [DecidableEq V]

/-- Diagonal degree matrix `D = \mathrm{diag}(d)` associated with weight matrix `W`. -/
def degreeMatrix (W : Matrix V V ℝ) : Matrix V V ℝ := Matrix.diagonal (vertexDegree W)
/-- Definitional expansion of `degreeMatrix`. -/
theorem degreeMatrix_def (W : Matrix V V ℝ) :
    degreeMatrix W = Matrix.diagonal (vertexDegree W) := by rfl
@[simp, grind =] theorem degreeMatrix_apply_self (W : Matrix V V ℝ) (i : V) :
    degreeMatrix W i i = vertexDegree W i := by simp [degreeMatrix_def]
@[simp, grind =] theorem degreeMatrix_apply_of_ne (W : Matrix V V ℝ) {i j : V} (h : i ≠ j) :
    degreeMatrix W i j = 0 := by simp [degreeMatrix_def, h]
/-- The diagonal degree matrix `degreeMatrix W` is symmetric. -/
theorem isSymm_degreeMatrix (W : Matrix V V ℝ) : (degreeMatrix W).IsSymm := Matrix.isSymm_diagonal _

/-- Diagonal inverse square-root degree matrix `D^{-1/2}` with diagonal entries `(√d_i)⁻¹`. -/
noncomputable def invSqrtDegreeMatrix (W : Matrix V V ℝ) : Matrix V V ℝ :=
  Matrix.diagonal fun i ↦ (√(vertexDegree W i))⁻¹
/-- Definitional expansion of `invSqrtDegreeMatrix`. -/
theorem invSqrtDegreeMatrix_def (W : Matrix V V ℝ) :
    invSqrtDegreeMatrix W = Matrix.diagonal fun i ↦ (√(vertexDegree W i))⁻¹ := by rfl
@[simp, grind =] theorem invSqrtDegreeMatrix_apply_self (W : Matrix V V ℝ) (i : V) :
    invSqrtDegreeMatrix W i i = (√(vertexDegree W i))⁻¹ := by simp [invSqrtDegreeMatrix_def]
@[simp, grind =] theorem invSqrtDegreeMatrix_apply_of_ne (W : Matrix V V ℝ) {i j : V} (h : i ≠ j) :
    invSqrtDegreeMatrix W i j = 0 := by simp [invSqrtDegreeMatrix_def, h]
/-- The inverse square-root degree matrix `invSqrtDegreeMatrix W` is symmetric. -/
theorem isSymm_invSqrtDegreeMatrix (W : Matrix V V ℝ) : (invSqrtDegreeMatrix W).IsSymm :=
  Matrix.isSymm_diagonal _

/-- Diagonal inverse degree matrix `D⁻¹` with diagonal entries `d_i⁻¹`. -/
noncomputable def invDegreeMatrix (W : Matrix V V ℝ) : Matrix V V ℝ :=
  Matrix.diagonal fun i ↦ (vertexDegree W i)⁻¹
/-- Definitional expansion of `invDegreeMatrix`. -/
theorem invDegreeMatrix_def (W : Matrix V V ℝ) :
    invDegreeMatrix W = Matrix.diagonal fun i ↦ (vertexDegree W i)⁻¹ := by rfl
@[simp, grind =] theorem invDegreeMatrix_apply_self (W : Matrix V V ℝ) (i : V) :
    invDegreeMatrix W i i = (vertexDegree W i)⁻¹ := by simp [invDegreeMatrix_def]
@[simp, grind =] theorem invDegreeMatrix_apply_of_ne (W : Matrix V V ℝ) {i j : V} (h : i ≠ j) :
    invDegreeMatrix W i j = 0 := by simp [invDegreeMatrix_def, h]
/-- The inverse degree matrix `invDegreeMatrix W` is symmetric. -/
theorem isSymm_invDegreeMatrix (W : Matrix V V ℝ) : (invDegreeMatrix W).IsSymm :=
  Matrix.isSymm_diagonal _

/-- Combinatorial graph Laplacian `L = D - W` of a weight matrix `W`. -/
def combLaplacian (W : Matrix V V ℝ) : Matrix V V ℝ := degreeMatrix W - W
/-- Definitional expansion of `combLaplacian`. -/
theorem combLaplacian_def (W : Matrix V V ℝ) : combLaplacian W = degreeMatrix W - W := by rfl
/-- For a symmetric weight matrix `W`, `combLaplacian W` is symmetric. -/
theorem isSymm_combLaplacian {W : Matrix V V ℝ} (hW : W.IsSymm) : (combLaplacian W).IsSymm :=
  (isSymm_degreeMatrix W).sub hW

private lemma isHermitian_combLaplacian {W : Matrix V V ℝ} (hW : W.IsSymm) :
    (combLaplacian W).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial, isSymm_combLaplacian hW]

/-- The all-ones vector lies in the kernel of `combLaplacian W`. -/
theorem combLaplacian_mulVec_ones (W : Matrix V V ℝ) : combLaplacian W *ᵥ 1 = 0 := by
  rw [combLaplacian_def, degreeMatrix_def, Matrix.sub_mulVec]
  ext i; rw [Pi.sub_apply, Matrix.mulVec_diagonal]; simp [Matrix.mulVec, dotProduct]

/-- Half-sum edge-difference quadratic-form identity for `combLaplacian W` when `W` is symmetric. -/
theorem dotProduct_combLaplacian_mulVec_eq_half_sum {W : Matrix V V ℝ} (hW : W.IsSymm)
    (y : V → ℝ) :
    dotProduct y (combLaplacian W *ᵥ y) = (1 / 2) * ∑ i, ∑ j, W i j * (y i - y j) ^ 2 := by
  have hsymm : ∑ i, ∑ j, W i j * y j ^ 2 = ∑ i, ∑ j, W i j * y i ^ 2 := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by rw [← hW.apply j i]
  have hexp : ∑ i, ∑ j, W i j * (y i - y j) ^ 2 =
      (∑ i, ∑ j, W i j * y i ^ 2) - 2 * (∑ i, ∑ j, W i j * (y i * y j)) +
        ∑ i, ∑ j, W i j * y j ^ 2 := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  have hdeg : ∑ i, ∑ j, W i j * y i ^ 2 = dotProduct y (degreeMatrix W *ᵥ y) := by
    simp only [degreeMatrix_def, Matrix.mulVec_diagonal, dotProduct, vertexDegree_apply,
      ← Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  have hadj : ∑ i, ∑ j, W i j * (y i * y j) = dotProduct y (W *ᵥ y) := by
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hexp, hsymm, hdeg, hadj, combLaplacian_def, Matrix.sub_mulVec, dotProduct_sub]; ring

/-- For symmetric nonnegative weights `W`, `combLaplacian W` is positive semidefinite. -/
theorem posSemidef_combLaplacian {W : Matrix V V ℝ} (hW : W.IsSymm)
    (hW_nonneg : ∀ i j, 0 ≤ W i j) : (combLaplacian W).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (isHermitian_combLaplacian hW) fun y ↦ ?_
  rw [star_trivial, dotProduct_combLaplacian_mulVec_eq_half_sum hW]
  exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun i _ ↦
    Finset.sum_nonneg fun j _ ↦ mul_nonneg (hW_nonneg i j) (sq_nonneg _))

/-- Symmetric normalized graph Laplacian `L_s = I - D^{-1/2} W D^{-1/2}`. -/
noncomputable def symNormLaplacian (W : Matrix V V ℝ) : Matrix V V ℝ :=
  1 - invSqrtDegreeMatrix W * W * invSqrtDegreeMatrix W
/-- Definitional expansion of `symNormLaplacian`. -/
theorem symNormLaplacian_def (W : Matrix V V ℝ) :
    symNormLaplacian W = 1 - invSqrtDegreeMatrix W * W * invSqrtDegreeMatrix W := by rfl

/-- Diagonal entry of `symNormLaplacian W` at a vertex `i` with strictly positive degree. -/
theorem symNormLaplacian_apply_self {W : Matrix V V ℝ} {i : V} (hi : 0 < vertexDegree W i) :
    symNormLaplacian W i i = 1 - W i i / vertexDegree W i := by
  rw [symNormLaplacian_def, invSqrtDegreeMatrix_def, Matrix.sub_apply, Matrix.one_apply_eq,
    Matrix.mul_diagonal, Matrix.diagonal_mul]
  have hne : Real.sqrt (vertexDegree W i) ≠ 0 := (Real.sqrt_pos.mpr hi).ne'
  field_simp [hne]; rw [sq, Real.mul_self_sqrt hi.le]; ring

@[simp, grind =] theorem symNormLaplacian_apply_of_ne (W : Matrix V V ℝ) {i j : V} (h : i ≠ j) :
    symNormLaplacian W i j =
      -W i j / (Real.sqrt (vertexDegree W i) * Real.sqrt (vertexDegree W j)) := by
  rw [symNormLaplacian_def, invSqrtDegreeMatrix_def, Matrix.sub_apply, Matrix.one_apply_ne h,
    Matrix.mul_diagonal, Matrix.diagonal_mul, zero_sub, neg_div, div_eq_mul_inv, mul_inv]; ring

/-- Under positive vertex degrees, `symNormLaplacian W = D^{-1/2} (D - W) D^{-1/2}`. -/
theorem symNormLaplacian_eq_invSqrt_mul_combLaplacian_mul {W : Matrix V V ℝ}
    (hd : ∀ i, 0 < vertexDegree W i) :
    symNormLaplacian W = invSqrtDegreeMatrix W * combLaplacian W * invSqrtDegreeMatrix W := by
  have hdiag : invSqrtDegreeMatrix W * degreeMatrix W * invSqrtDegreeMatrix W = 1 := by
    rw [invSqrtDegreeMatrix_def, degreeMatrix_def, Matrix.diagonal_mul_diagonal,
      Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1; funext i
    have hne : Real.sqrt (vertexDegree W i) ≠ 0 := (Real.sqrt_pos.mpr (hd i)).ne'
    field_simp [hne]; rw [sq, Real.mul_self_sqrt (hd i).le]
  rw [combLaplacian_def, Matrix.mul_sub, Matrix.sub_mul, hdiag, symNormLaplacian_def]

/-- For a symmetric weight matrix `W`, `symNormLaplacian W` is symmetric. -/
theorem isSymm_symNormLaplacian {W : Matrix V V ℝ} (hW : W.IsSymm) :
    (symNormLaplacian W).IsSymm := by
  rw [Matrix.IsSymm, symNormLaplacian_def, Matrix.transpose_sub, Matrix.transpose_one,
    Matrix.transpose_mul, Matrix.transpose_mul, (isSymm_invSqrtDegreeMatrix W).eq, hW.eq,
    Matrix.mul_assoc]
/-- For a symmetric weight matrix `W`, `symNormLaplacian W` is Hermitian. -/
theorem isHermitian_symNormLaplacian {W : Matrix V V ℝ} (hW : W.IsSymm) :
    (symNormLaplacian W).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial, isSymm_symNormLaplacian hW]
/-- Under positive vertex degrees, `i ↦ √d_i` lies in the kernel of `symNormLaplacian W`. -/
theorem symNormLaplacian_mulVec_sqrtDegree {W : Matrix V V ℝ} (hd : ∀ i, 0 < vertexDegree W i) :
    symNormLaplacian W *ᵥ (fun i ↦ Real.sqrt (vertexDegree W i)) = 0 := by
  have hinv : invSqrtDegreeMatrix W *ᵥ (fun i ↦ Real.sqrt (vertexDegree W i)) = 1 := by
    ext i; rw [invSqrtDegreeMatrix_def, Matrix.mulVec_diagonal, Pi.one_apply,
      inv_mul_cancel₀ (Real.sqrt_pos.mpr (hd i)).ne']
  rw [symNormLaplacian_eq_invSqrt_mul_combLaplacian_mul hd, Matrix.mul_assoc,
    ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hinv, combLaplacian_mulVec_ones,
    Matrix.mulVec_zero]

/-- Normalized quadratic-form identity for `symNormLaplacian W` under positive degrees. -/
theorem dotProduct_symNormLaplacian_mulVec_eq_half_sum {W : Matrix V V ℝ} (hW : W.IsSymm)
    (hd : ∀ i, 0 < vertexDegree W i) (y : V → ℝ) :
    dotProduct y (symNormLaplacian W *ᵥ y) = (1 / 2) * ∑ i, ∑ j,
      W i j * (y i / √(vertexDegree W i) - y j / √(vertexDegree W j)) ^ 2 := by
  have hquad : dotProduct y (symNormLaplacian W *ᵥ y) =
      dotProduct (invSqrtDegreeMatrix W *ᵥ y)
        (combLaplacian W *ᵥ (invSqrtDegreeMatrix W *ᵥ y)) := by
    rw [symNormLaplacian_eq_invSqrt_mul_combLaplacian_mul hd, Matrix.mul_assoc,
      ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
      show y ᵥ* invSqrtDegreeMatrix W = invSqrtDegreeMatrix W *ᵥ y by
        rw [← Matrix.vecMul_transpose, (isSymm_invSqrtDegreeMatrix W).eq]]
  rw [hquad, dotProduct_combLaplacian_mulVec_eq_half_sum hW]; congr 1
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [invSqrtDegreeMatrix_def, Matrix.mulVec_diagonal, div_eq_inv_mul]
/-- Under symmetric nonnegative weights and positive degrees, `symNormLaplacian W` is PSD. -/
theorem posSemidef_symNormLaplacian {W : Matrix V V ℝ} (hW : W.IsSymm)
    (hW_nonneg : ∀ i j, 0 ≤ W i j) (hd : ∀ i, 0 < vertexDegree W i) :
    (symNormLaplacian W).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (isHermitian_symNormLaplacian hW) fun y ↦ ?_
  rw [star_trivial, dotProduct_symNormLaplacian_mulVec_eq_half_sum hW hd]
  exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun i _ ↦
    Finset.sum_nonneg fun j _ ↦ mul_nonneg (hW_nonneg i j) (sq_nonneg _))
/-- Universal Rayleigh upper bound `yᵀ L_s y ≤ 2 yᵀ y` for `symNormLaplacian W`. -/
theorem dotProduct_symNormLaplacian_mulVec_le_two_mul {W : Matrix V V ℝ} (hW : W.IsSymm)
    (hW_nonneg : ∀ i j, 0 ≤ W i j) (hd : ∀ i, 0 < vertexDegree W i) (y : V → ℝ) :
    dotProduct y (symNormLaplacian W *ᵥ y) ≤ 2 * dotProduct y y := by
  rw [dotProduct_symNormLaplacian_mulVec_eq_half_sum hW hd]
  let f : V → ℝ := fun i ↦ y i / √(vertexDegree W i)
  have hterm : ∑ i, ∑ j, W i j * (f i - f j) ^ 2 ≤
      ∑ i, ∑ j, (2 * (W i j * f i ^ 2) + 2 * (W i j * f j ^ 2)) :=
    Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ by
      have hsq : (f i - f j) ^ 2 ≤ 2 * f i ^ 2 + 2 * f j ^ 2 := by nlinarith [sq_nonneg (f i + f j)]
      linarith [mul_le_mul_of_nonneg_left hsq (hW_nonneg i j)]
  have hsymm : ∑ i, ∑ j, W i j * f j ^ 2 = ∑ i, ∑ j, W i j * f i ^ 2 := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by rw [← hW.apply j i]
  have hsingle : ∑ i, ∑ j, W i j * f i ^ 2 = dotProduct y y := by
    simp only [← Finset.sum_mul, ← vertexDegree_apply, dotProduct, f, div_pow]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [Real.sq_sqrt (hd i).le, mul_div_cancel₀ _ (hd i).ne', sq]
  have hsplit : ∑ i, ∑ j, (2 * (W i j * f i ^ 2) + 2 * (W i j * f j ^ 2)) = 4 * dotProduct y y := by
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum]; rw [hsymm, hsingle]; ring
  linarith
/-- Every sorted eigenvalue of `symNormLaplacian W` is nonnegative. -/
theorem eigenvalues₀_symNormLaplacian_nonneg {W : Matrix V V ℝ} (hW : W.IsSymm)
    (hW_nonneg : ∀ i j, 0 ≤ W i j) (hd : ∀ i, 0 < vertexDegree W i) (k : Fin (Fintype.card V)) :
    0 ≤ (isHermitian_symNormLaplacian hW).eigenvalues₀ k :=
  (posSemidef_symNormLaplacian hW hW_nonneg hd).eigenvalues₀_nonneg k
/-- Every sorted eigenvalue of `symNormLaplacian W` is at most `2`. -/
theorem eigenvalues₀_symNormLaplacian_le_two {W : Matrix V V ℝ} (hW : W.IsSymm)
    (hW_nonneg : ∀ i j, 0 ≤ W i j) (hd : ∀ i, 0 < vertexDegree W i) (k : Fin (Fintype.card V)) :
    (isHermitian_symNormLaplacian hW).eigenvalues₀ k ≤ 2 := by
  let hH := isHermitian_symNormLaplacian hW
  let j : V := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card V)) k
  let b := hH.eigenvectorBasis
  have hre : hH.eigenvalues₀ k = dotProduct (⇑(b j)) (symNormLaplacian W *ᵥ ⇑(b j)) := by
    have heq := hH.eigenvalues_eq j; simp only [RCLike.re_to_real, star_trivial] at heq
    rwa [← hH.eigenvalues_apply_equivOfCardEq k]
  have hnorm : dotProduct (⇑(b j)) (⇑(b j)) = 1 := by
    have hinner : ⟪b j, b j⟫_ℝ = dotProduct (⇑(b j)) (⇑(b j)) := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]
    rw [← hinner, real_inner_self_eq_norm_sq, b.orthonormal.1 j, one_pow]
  linarith [dotProduct_symNormLaplacian_mulVec_le_two_mul hW hW_nonneg hd (⇑(b j))]

/-- Random-walk graph Laplacian `L_w = I - D⁻¹ W`. -/
noncomputable def rwLaplacian (W : Matrix V V ℝ) : Matrix V V ℝ := 1 - invDegreeMatrix W * W
/-- Definitional expansion of `rwLaplacian`. -/
theorem rwLaplacian_def (W : Matrix V V ℝ) : rwLaplacian W = 1 - invDegreeMatrix W * W := by rfl
/-- Under positive vertex degrees, `rwLaplacian W = D⁻¹ (D - W)`. -/
theorem rwLaplacian_eq_invDegree_mul_combLaplacian {W : Matrix V V ℝ}
    (hd : ∀ i, 0 < vertexDegree W i) : rwLaplacian W = invDegreeMatrix W * combLaplacian W := by
  have hmul : invDegreeMatrix W * degreeMatrix W = 1 := by
    rw [invDegreeMatrix_def, degreeMatrix_def, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1; funext i; exact inv_mul_cancel₀ (hd i).ne'
  rw [combLaplacian_def, Matrix.mul_sub, hmul, rwLaplacian_def]
/-- Similarity relation `D^{-1/2} L_s D^{1/2} = L_w` under positive vertex degrees. -/
theorem rwLaplacian_eq_similarity_symNormLaplacian {W : Matrix V V ℝ}
    (hd : ∀ i, 0 < vertexDegree W i) :
    invSqrtDegreeMatrix W * symNormLaplacian W * Matrix.diagonal (fun i ↦ √(vertexDegree W i)) =
      rwLaplacian W := by
  have hcancel : invSqrtDegreeMatrix W * Matrix.diagonal (fun i ↦ √(vertexDegree W i)) = 1 := by
    rw [invSqrtDegreeMatrix_def, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1; funext i; exact inv_mul_cancel₀ (Real.sqrt_pos.mpr (hd i)).ne'
  have hsq : invSqrtDegreeMatrix W * invSqrtDegreeMatrix W = invDegreeMatrix W := by
    rw [invSqrtDegreeMatrix_def, invDegreeMatrix_def, Matrix.diagonal_mul_diagonal]
    congr 1; funext i; rw [← mul_inv, Real.mul_self_sqrt (hd i).le]
  rw [symNormLaplacian_def, Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul, hcancel,
    rwLaplacian_def]
  congr 1
  calc invSqrtDegreeMatrix W * (invSqrtDegreeMatrix W * W * invSqrtDegreeMatrix W) *
          Matrix.diagonal (fun i ↦ √(vertexDegree W i))
      = (invSqrtDegreeMatrix W * invSqrtDegreeMatrix W) * W *
          (invSqrtDegreeMatrix W * Matrix.diagonal (fun i ↦ √(vertexDegree W i))) := by
        simp only [Matrix.mul_assoc]
    _ = invDegreeMatrix W * W := by rw [hsq, hcancel, Matrix.mul_one]
/-- Under positive vertex degrees, the all-ones vector lies in the kernel of `rwLaplacian W`. -/
theorem rwLaplacian_mulVec_ones {W : Matrix V V ℝ} (hd : ∀ i, 0 < vertexDegree W i) :
    rwLaplacian W *ᵥ 1 = 0 := by
  rw [rwLaplacian_eq_invDegree_mul_combLaplacian hd, ← Matrix.mulVec_mulVec,
    combLaplacian_mulVec_ones, Matrix.mulVec_zero]
end DecidableV
end DegreeAndLaplacians

/-! ### 2. Largest Eigenvalue and Mixed Frobenius-Operator Bounds -/

section MaxEigenvalue
variable {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]

/-- The largest eigenvalue of a positive semidefinite matrix is nonnegative. -/
theorem maxEigenvalue_nonneg {A : Matrix V V ℝ} (hPSD : A.PosSemidef) :
    0 ≤ hPSD.isHermitian.maxEigenvalue := by
  rw [Matrix.IsHermitian.maxEigenvalue_def]
  exact hPSD.eigenvalues₀_nonneg ⟨0, Fintype.card_pos⟩

open scoped Matrix.Norms.L2Operator in
/-- For a positive semidefinite matrix `A`, `Matrix.maxSingularValue A` equals
`hPSD.isHermitian.maxEigenvalue`. -/
theorem maxSingularValue_eq_maxEigenvalue {A : Matrix V V ℝ} (hPSD : A.PosSemidef) :
    Matrix.maxSingularValue A = hPSD.isHermitian.maxEigenvalue := by
  rw [Matrix.maxSingularValue_eq_l2OpNorm, hPSD.l2_opNorm_eq_maxEigenvalue]

/-- For a positive semidefinite matrix `A`, `0 < hPSD.isHermitian.maxEigenvalue ↔ A ≠ 0`. -/
theorem maxEigenvalue_pos_iff {A : Matrix V V ℝ} (hPSD : A.PosSemidef) :
    0 < hPSD.isHermitian.maxEigenvalue ↔ A ≠ 0 := by
  rw [← maxSingularValue_eq_maxEigenvalue hPSD, Matrix.maxSingularValue_pos_iff]
end MaxEigenvalue

section FrobeniusOperatorBounds
open scoped Matrix.Norms.Frobenius

/-- Mixed operator-Frobenius submultiplicativity `‖A * U‖_F ≤ σ₀(A) ‖U‖_F`. -/
theorem frobenius_norm_mul_le_maxSingularValue {V κ : Type*} [Fintype V] [DecidableEq V]
    [Fintype κ] (A : Matrix V V ℝ) (U : Matrix V κ ℝ) :
    ‖A * U‖ ≤ Matrix.maxSingularValue A * ‖U‖ := by
  have hcol (j : κ) : Matrix.rowVec (A * U)ᵀ j = A.toEuclideanLin (Matrix.rowVec Uᵀ j) := by
    ext i; simp only [Matrix.rowVec_apply, Matrix.transpose_apply, Matrix.mul_apply,
      Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
  have hnorm_sq (B : Matrix V κ ℝ) : ‖B‖ ^ 2 = ∑ j : κ, ‖Matrix.rowVec Bᵀ j‖ ^ 2 := by
    rw [← Matrix.frobNorm_eq_frobenius_norm, Matrix.frobNorm_sq_eq_sum_sq, Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Matrix.norm_rowVec_sq]; simp [Matrix.transpose_apply]
  have hsq : ‖A * U‖ ^ 2 ≤ (Matrix.maxSingularValue A * ‖U‖) ^ 2 := by
    rw [hnorm_sq (A * U), mul_pow, hnorm_sq U, Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    rw [hcol j, ← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _)
      (Matrix.norm_toEuclideanLin_le_maxSingularValue A (Matrix.rowVec Uᵀ j)) 2
  exact (sq_le_sq₀ (norm_nonneg _)
    (mul_nonneg (Matrix.maxSingularValue_nonneg A) (norm_nonneg _))).mp hsq
/-- Frobenius norm bound `‖\mathrm{diag}(d) * U‖_F ≤ M ‖U‖_F` when `|d_i| ≤ M` for all `i`. -/
theorem frobenius_norm_diagonal_mul_le {V κ : Type*} [Fintype V] [DecidableEq V] [Fintype κ]
    (d : V → ℝ) {M : ℝ} (hM : 0 ≤ M) (hd : ∀ i, |d i| ≤ M) (U : Matrix V κ ℝ) :
    ‖Matrix.diagonal d * U‖ ≤ M * ‖U‖ := by
  have hnorm_sq (B : Matrix V κ ℝ) : ‖B‖ ^ 2 = ∑ i : V, ∑ j : κ, (B i j) ^ 2 := by
    rw [← Matrix.frobNorm_eq_frobenius_norm, Matrix.frobNorm_sq_eq_sum_sq]
  have hsq : ‖Matrix.diagonal d * U‖ ^ 2 ≤ (M * ‖U‖) ^ 2 := by
    rw [hnorm_sq (Matrix.diagonal d * U), mul_pow, hnorm_sq U, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [Finset.mul_sum]; refine Finset.sum_le_sum fun j _ ↦ ?_
    rw [Matrix.diagonal_mul, mul_pow, ← sq_abs (d i)]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) (hd i) 2) (sq_nonneg _)
  exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hM (norm_nonneg _))).mp hsq
/-- Frobenius inner-product upper bound `⟪U, A U⟫_F ≤ λ_{\max}(A) ‖U‖_F²` for PSD `A`. -/
theorem frobenius_inner_posSemidef_le_maxEigenvalue {V κ : Type*} [Fintype V] [DecidableEq V]
    [Nonempty V] [Fintype κ] {A : Matrix V V ℝ} (hA : A.PosSemidef) (U : Matrix V κ ℝ) :
    ⟪U, A * U⟫_ℝ ≤ hA.isHermitian.maxEigenvalue * ‖U‖ ^ 2 := by
  calc ⟪U, A * U⟫_ℝ ≤ ‖U‖ * ‖A * U‖ := real_inner_le_norm U (A * U)
    _ ≤ ‖U‖ * (Matrix.maxSingularValue A * ‖U‖) :=
        mul_le_mul_of_nonneg_left (frobenius_norm_mul_le_maxSingularValue A U) (norm_nonneg _)
    _ = hA.isHermitian.maxEigenvalue * ‖U‖ ^ 2 := by rw [maxSingularValue_eq_maxEigenvalue hA]; ring
/-- Nonnegativity `0 ≤ ⟪U, A U⟫_F` of the Frobenius quadratic form of a PSD matrix `A`. -/
theorem frobenius_inner_posSemidef_nonneg {V κ : Type*} [Fintype V] [Fintype κ]
    {A : Matrix V V ℝ} (hA : A.PosSemidef) (U : Matrix V κ ℝ) : 0 ≤ ⟪U, A * U⟫_ℝ := by
  rw [Matrix.frobenius_real_inner_eq_sum_mul, Finset.sum_comm]
  refine Finset.sum_nonneg fun j _ ↦ ?_
  have hcol : ∑ i : V, U i j * (A * U) i j =
      dotProduct (star fun i ↦ U i j) (A *ᵥ fun i ↦ U i j) := by
    simp [star_trivial, dotProduct, Matrix.mulVec, Matrix.mul_apply]
  rw [hcol]; exact hA.dotProduct_mulVec_nonneg _
end FrobeniusOperatorBounds

/-! ### 3. Standard Simplex Rows, Feasible Partitions, Extreme Points, and Diameter -/

/-- Set of `{0, 1}`-valued one-hot pure-phase vectors whose `EuclideanSpace ℝ κ` image lies in
`Optimization.stdSimplex κ`. -/
def binarySimplex (κ : Type*) [Fintype κ] : Set (κ → ℝ) :=
  {u | WithLp.toLp 2 u ∈ Optimization.stdSimplex κ ∧ ∀ j, u j = 0 ∨ u j = 1}
/-- Definitional expansion of `binarySimplex`. -/
theorem binarySimplex_def (κ : Type*) [Fintype κ] :
    binarySimplex κ =
      {u | WithLp.toLp 2 u ∈ Optimization.stdSimplex κ ∧ ∀ j, u j = 0 ∨ u j = 1} := by rfl

section SimplexRows
variable {κ : Type*} [Fintype κ]

/-- Every coordinate of `x ∈ Optimization.stdSimplex κ` is at most `1`. -/
theorem apply_le_one_of_mem_stdSimplex {x : EuclideanSpace ℝ κ}
    (hx : x ∈ Optimization.stdSimplex κ) (j : κ) : x j ≤ 1 := by
  have ⟨hnn, hsum⟩ := Optimization.mem_stdSimplex_iff.mp hx
  exact hsum ▸ Finset.single_le_sum (fun k _ ↦ hnn k) (Finset.mem_univ j)
/-- Each canonical basis vector `WithLp.toLp 2 (Pi.single k 1)` belongs to
`Optimization.stdSimplex κ`. -/
theorem toLp_single_mem_stdSimplex [DecidableEq κ] (k : κ) :
    WithLp.toLp 2 (Pi.single k (1 : ℝ)) ∈ Optimization.stdSimplex κ :=
  Optimization.mem_stdSimplex_iff.mpr ⟨fun j ↦ by by_cases h : j = k <;> simp [h], by simp⟩
/-- For any `x ∈ Optimization.stdSimplex κ`, `∑_j x_j² ≤ 1`. -/
theorem sum_sq_le_one_of_mem_stdSimplex {x : EuclideanSpace ℝ κ}
    (hx : x ∈ Optimization.stdSimplex κ) : ∑ j, (x j) ^ 2 ≤ 1 := by
  have ⟨hnn, hsum⟩ := Optimization.mem_stdSimplex_iff.mp hx
  exact (Finset.sum_le_sum fun j _ ↦ by
    nlinarith [hnn j, apply_le_one_of_mem_stdSimplex hx j]).trans_eq hsum
private lemma sum_sub_sq_le_two_of_mem_stdSimplex {x y : EuclideanSpace ℝ κ}
    (hx : x ∈ Optimization.stdSimplex κ) (hy : y ∈ Optimization.stdSimplex κ) :
    ∑ j, (x j - y j) ^ 2 ≤ 2 := by
  have ⟨hx_nn, _⟩ := Optimization.mem_stdSimplex_iff.mp hx
  have ⟨hy_nn, _⟩ := Optimization.mem_stdSimplex_iff.mp hy
  calc ∑ j, (x j - y j) ^ 2
      ≤ ∑ j, ((x j) ^ 2 + (y j) ^ 2) :=
        Finset.sum_le_sum fun j _ ↦ by nlinarith [mul_nonneg (hx_nn j) (hy_nn j)]
    _ = (∑ j, (x j) ^ 2) + ∑ j, (y j) ^ 2 := Finset.sum_add_distrib
    _ ≤ 2 := by
      linarith [sum_sq_le_one_of_mem_stdSimplex hx, sum_sq_le_one_of_mem_stdSimplex hy]

@[simp] theorem mem_binarySimplex {u : κ → ℝ} :
    u ∈ binarySimplex κ ↔
      WithLp.toLp 2 u ∈ Optimization.stdSimplex κ ∧ ∀ j, u j = 0 ∨ u j = 1 := by rfl
/-- Every pure-phase row in `binarySimplex κ` maps into `Optimization.stdSimplex κ`. -/
theorem toLp_mem_stdSimplex_of_mem_binarySimplex {u : κ → ℝ} (hu : u ∈ binarySimplex κ) :
    WithLp.toLp 2 u ∈ Optimization.stdSimplex κ := (mem_binarySimplex.mp hu).1

/-- Membership in `binarySimplex κ` holds if and only if `u = Pi.single k 1` for some `k`. -/
theorem mem_binarySimplex_iff_exists_single [DecidableEq κ] {u : κ → ℝ} :
    u ∈ binarySimplex κ ↔ ∃ k : κ, u = Pi.single k 1 := by
  rw [mem_binarySimplex, Optimization.mem_stdSimplex_iff]
  refine ⟨fun ⟨⟨hnn, hsum⟩, h01⟩ ↦ ?_, ?_⟩
  · have hex : ∃ k : κ, u k ≠ 0 := by
      by_contra! hall; linarith [hsum, Finset.sum_eq_zero (s := Finset.univ) fun j _ ↦ hall j]
    obtain ⟨k, hk⟩ := hex
    have huk : u k = 1 := (h01 k).resolve_left hk
    refine ⟨k, funext fun j ↦ ?_⟩
    by_cases hjk : j = k
    · subst hjk; simp [huk]
    · have hpair := Finset.add_le_sum (fun l _ ↦ hnn l) (Finset.mem_univ k) (Finset.mem_univ j)
        (Ne.symm hjk)
      have huj : u j = 0 := by linarith [hnn j, hsum, huk]
      simp [hjk, huj]
  · rintro ⟨k, rfl⟩
    exact ⟨Optimization.mem_stdSimplex_iff.mp (toLp_single_mem_stdSimplex k),
      fun j ↦ by by_cases h : j = k <;> simp [h]⟩

/-- The binary simplex `binarySimplex κ` equals the range of `k ↦ Pi.single k 1`. -/
theorem binarySimplex_eq_range_single [DecidableEq κ] :
    binarySimplex κ = Set.range fun k : κ ↦ Pi.single k (1 : ℝ) := by
  ext u; rw [mem_binarySimplex_iff_exists_single]; simp [eq_comm]
/-- For `u` with `WithLp.toLp 2 u ∈ Optimization.stdSimplex κ`, `∑_j u_j² = 1` iff
`u = Pi.single k 1` for some `k`. -/
theorem sum_sq_eq_one_iff_exists_single [DecidableEq κ] {u : κ → ℝ}
    (hu : WithLp.toLp 2 u ∈ Optimization.stdSimplex κ) :
    ∑ j, (u j) ^ 2 = 1 ↔ ∃ k : κ, u = Pi.single k 1 := by
  have ⟨hnn, hsum⟩ := Optimization.mem_stdSimplex_iff.mp hu
  rw [← mem_binarySimplex_iff_exists_single, mem_binarySimplex]
  refine ⟨fun hsq ↦ ⟨hu, fun j ↦ ?_⟩, fun ⟨_, h01⟩ ↦ ?_⟩
  · have hdiff : ∑ l, u l * (1 - u l) = 0 := by
      have hexp : ∑ l, u l * (1 - u l) = (∑ l, u l) - ∑ l, (u l) ^ 2 := by
        rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun l _ ↦ by ring
      rw [hexp, hsum, hsq, sub_self]
    have hj := (Finset.sum_eq_zero_iff_of_nonneg fun l _ ↦
      mul_nonneg (hnn l) (sub_nonneg.mpr (apply_le_one_of_mem_stdSimplex hu l))).mp
      hdiff j (Finset.mem_univ j)
    exact (mul_eq_zero.mp hj).imp id fun h ↦ by linarith
  · exact (Finset.sum_congr rfl fun j _ ↦ by rcases h01 j with h | h <;> simp [h]).trans hsum
/-- `Optimization.stdSimplex κ` is the convex hull of `{WithLp.toLp 2 (Pi.single j 1) : j ∈ κ}`. -/
theorem stdSimplex_eq_convexHull_single [DecidableEq κ] :
    Optimization.stdSimplex κ =
      convexHull ℝ (Set.range fun j : κ ↦ WithLp.toLp 2 (Pi.single j (1 : ℝ))) := by
  refine Set.Subset.antisymm (fun x hx ↦ ?_)
    (convexHull_min (by rintro _ ⟨j, rfl⟩; exact toLp_single_mem_stdSimplex j)
      Optimization.convex_stdSimplex)
  have ⟨hnn, hsum⟩ := Optimization.mem_stdSimplex_iff.mp hx
  have hlin : x = ∑ j : κ, x j • WithLp.toLp 2 (Pi.single j (1 : ℝ)) := by
    ext k; simp [Pi.single_apply]
  rw [hlin, ← Finset.univ.centerMass_eq_of_sum_1 _ hsum]
  exact Finset.univ.centerMass_mem_convexHull (fun j _ ↦ hnn j) (hsum.symm ▸ zero_lt_one)
    fun j _ ↦ Set.mem_range_self j
/-- The extreme points of `Optimization.stdSimplex κ` are the `WithLp.toLp 2` images of
`binarySimplex κ`. -/
theorem extremePoints_stdSimplex :
    (Optimization.stdSimplex κ).extremePoints ℝ = (WithLp.toLp 2) '' binarySimplex κ := by
  classical
  ext x; rw [mem_extremePoints_iff_left]
  have hmem_img : x ∈ (WithLp.toLp 2) '' binarySimplex κ ↔
      x ∈ Optimization.stdSimplex κ ∧ ∀ j, x j = 0 ∨ x j = 1 :=
    ⟨by rintro ⟨u, hu, rfl⟩; exact mem_binarySimplex.mp hu,
     fun ⟨hx, h01⟩ ↦ ⟨x.ofLp, mem_binarySimplex.mpr ⟨hx, h01⟩, rfl⟩⟩
  rw [hmem_img]
  refine and_congr_right fun hx ↦ ⟨fun hext k ↦ ?_, fun h01 x₁ hx₁ x₂ hx₂ hseg ↦ ?_⟩
  · have ⟨hnn, hsum⟩ := Optimization.mem_stdSimplex_iff.mp hx
    by_contra! hk
    have hk_pos : 0 < x k := lt_of_le_of_ne (hnn k) (Ne.symm hk.1)
    have h1mk : 0 < 1 - x k := sub_pos.mpr (lt_of_le_of_ne
      (apply_le_one_of_mem_stdSimplex hx k) hk.2)
    let x₂ : EuclideanSpace ℝ κ := WithLp.toLp 2 fun j ↦ if j = k then 0 else x j / (1 - x k)
    have hx₂ : x₂ ∈ Optimization.stdSimplex κ := Optimization.mem_stdSimplex_iff.mpr ⟨fun j ↦ by
      dsimp only [x₂]; split_ifs; exacts [le_rfl, div_nonneg (hnn j) h1mk.le], by
      have herase : ∑ j : κ, x₂ j = (∑ j ∈ Finset.univ.erase k, x j) / (1 - x k) := by
        rw [Finset.sum_div, ← Finset.add_sum_erase _ _ (Finset.mem_univ k)]
        simp only [x₂, ↓reduceIte, zero_add]
        exact Finset.sum_congr rfl fun j hj ↦ by simp [Finset.ne_of_mem_erase hj]
      rw [herase, show ∑ j ∈ Finset.univ.erase k, x j = 1 - x k by
        linarith [Finset.add_sum_erase Finset.univ (fun j ↦ x j) (Finset.mem_univ k), hsum],
        div_self h1mk.ne']⟩
    have hopen : x ∈ openSegment ℝ (WithLp.toLp 2 (Pi.single k 1)) x₂ := by
      refine ⟨x k, 1 - x k, hk_pos, h1mk, by ring, ?_⟩
      ext j
      by_cases hjk : j = k; · subst hjk; simp [x₂]
      · simp [x₂, hjk, mul_div_cancel₀ _ h1mk.ne']
    have hval := congrArg (fun v : EuclideanSpace ℝ κ ↦ v k)
      (hext _ (toLp_single_mem_stdSimplex k) x₂ hx₂ hopen)
    simp only [Pi.single_eq_same] at hval; exact hk.2 hval.symm
  · rcases hseg with ⟨a, b, ha, hb, hab, hab_eq⟩
    have ⟨hx₁_nn, _⟩ := Optimization.mem_stdSimplex_iff.mp hx₁
    have ⟨hx₂_nn, _⟩ := Optimization.mem_stdSimplex_iff.mp hx₂
    ext j
    have hj := congrArg (fun v : EuclideanSpace ℝ κ ↦ v j) hab_eq
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hj
    rcases h01 j with hxj0 | hxj1
    · nlinarith [hx₁_nn j, hx₂_nn j]
    · nlinarith [apply_le_one_of_mem_stdSimplex hx₁ j, apply_le_one_of_mem_stdSimplex hx₂ j]
end SimplexRows

/-- Row-stochastic feasible partition set
`Σ = \{U ∈ ℝ^{V × κ} : ∀ i, WithLp.toLp 2 (U i) ∈ Optimization.stdSimplex κ\}`. -/
def feasibleSet (V κ : Type*) [Fintype κ] : Set (Matrix V κ ℝ) :=
  {U | ∀ i, WithLp.toLp 2 (U i) ∈ Optimization.stdSimplex κ}
/-- Definitional expansion of `feasibleSet`. -/
theorem feasibleSet_def (V κ : Type*) [Fintype κ] :
    feasibleSet V κ = {U | ∀ i, WithLp.toLp 2 (U i) ∈ Optimization.stdSimplex κ} := by rfl

/-- Binary hard-assignment partition set `Σ̄ = \{U ∈ Σ : ∀ i j, U_{ij} ∈ \{0, 1\}\}`. -/
def binaryFeasibleSet (V κ : Type*) [Fintype κ] : Set (Matrix V κ ℝ) :=
  {U ∈ feasibleSet V κ | ∀ i j, U i j = 0 ∨ U i j = 1}
/-- Definitional expansion of `binaryFeasibleSet`. -/
theorem binaryFeasibleSet_def (V κ : Type*) [Fintype κ] :
    binaryFeasibleSet V κ = {U ∈ feasibleSet V κ | ∀ i j, U i j = 0 ∨ U i j = 1} := by rfl

section FeasibleSets
variable {V κ : Type*} [Fintype κ]

@[simp] theorem mem_feasibleSet {U : Matrix V κ ℝ} :
    U ∈ feasibleSet V κ ↔ ∀ i, WithLp.toLp 2 (U i) ∈ Optimization.stdSimplex κ := by rfl
/-- Entrywise simplex characterization of `feasibleSet V κ`. -/
theorem mem_feasibleSet_iff {U : Matrix V κ ℝ} :
    U ∈ feasibleSet V κ ↔ ∀ i, (∀ j, 0 ≤ U i j) ∧ ∑ j, U i j = 1 := by
  simp [mem_feasibleSet, Optimization.mem_stdSimplex_iff]
/-- Row-sum identity `∑_j U_{ij} = 1` for `U ∈ feasibleSet V κ`. -/
theorem row_sum_eq_one_of_mem_feasibleSet {U : Matrix V κ ℝ} (hU : U ∈ feasibleSet V κ) (i : V) :
    ∑ j, U i j = 1 := (mem_feasibleSet_iff.mp hU i).2
/-- The feasible set `feasibleSet V κ` is convex over `ℝ`. -/
theorem convex_feasibleSet : Convex ℝ (feasibleSet V κ) := by
  intro U hU Z hZ a b ha hb hab
  rw [mem_feasibleSet] at hU hZ ⊢
  intro i
  exact Optimization.convex_stdSimplex (hU i) (hZ i) ha hb hab
/-- Every entry of `U ∈ feasibleSet V κ` is nonnegative. -/
theorem entry_nonneg_of_mem_feasibleSet {U : Matrix V κ ℝ} (hU : U ∈ feasibleSet V κ)
    (i : V) (j : κ) : 0 ≤ U i j := (mem_feasibleSet_iff.mp hU i).1 j
/-- Every entry of `U ∈ feasibleSet V κ` is at most `1`. -/
theorem entry_le_one_of_mem_feasibleSet {U : Matrix V κ ℝ} (hU : U ∈ feasibleSet V κ)
    (i : V) (j : κ) : U i j ≤ 1 := apply_le_one_of_mem_stdSimplex (mem_feasibleSet.mp hU i) j

private noncomputable def piEuclToMatrix (V κ : Type*) :
    (V → EuclideanSpace ℝ κ) ≃ₗ[ℝ] Matrix V κ ℝ :=
  (LinearEquiv.piCongrRight fun _ : V ↦
    (WithLp.linearEquiv 2 ℝ (κ → ℝ) : EuclideanSpace ℝ κ ≃ₗ[ℝ] (κ → ℝ))).trans
    (Matrix.ofLinearEquiv ℝ)

private lemma feasibleSet_eq_image_pi :
    feasibleSet V κ =
      piEuclToMatrix V κ '' (Set.univ.pi fun _ : V ↦ Optimization.stdSimplex κ) := by
  ext U; rw [mem_feasibleSet]
  refine ⟨fun hU ↦ ⟨fun i ↦ WithLp.toLp 2 (U i), fun i _ ↦ hU i, ?_⟩, ?_⟩
  · ext i j; rfl
  · rintro ⟨F, hF, rfl⟩ i; exact hF i trivial
/-- The feasible set `feasibleSet V κ` is compact in `Matrix V κ ℝ`. -/
theorem isCompact_feasibleSet : IsCompact (feasibleSet V κ) := by
  rw [feasibleSet_eq_image_pi]
  refine (isCompact_univ_pi fun _ ↦ Optimization.isCompact_stdSimplex).image ?_
  refine continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
  change Continuous fun F : V → EuclideanSpace ℝ κ ↦ (F i).ofLp j
  exact (PiLp.continuous_apply 2 (fun _ : κ ↦ ℝ) j).comp (continuous_apply i)
/-- The feasible set `feasibleSet V κ` is closed in `Matrix V κ ℝ`. -/
theorem isClosed_feasibleSet : IsClosed (feasibleSet V κ) := isCompact_feasibleSet.isClosed
/-- When `κ` is nonempty, `feasibleSet V κ` is nonempty. -/
theorem feasibleSet_nonempty [Nonempty κ] : (feasibleSet V κ).Nonempty := by
  obtain ⟨x, hx⟩ := Optimization.stdSimplex_nonempty (d := κ)
  exact ⟨Matrix.of fun _ ↦ x.ofLp, mem_feasibleSet.mpr fun _ ↦ hx⟩

@[simp] theorem mem_binaryFeasibleSet {U : Matrix V κ ℝ} :
    U ∈ binaryFeasibleSet V κ ↔ U ∈ feasibleSet V κ ∧ ∀ i j, U i j = 0 ∨ U i j = 1 := by rfl
/-- Every binary partition matrix belongs to `feasibleSet V κ`. -/
theorem binaryFeasibleSet_subset_feasibleSet : binaryFeasibleSet V κ ⊆ feasibleSet V κ :=
  fun _ hU ↦ (mem_binaryFeasibleSet.mp hU).1
/-- Membership in `binaryFeasibleSet V κ` holds iff every row belongs to `binarySimplex κ`. -/
theorem mem_binaryFeasibleSet_iff_forall_row {U : Matrix V κ ℝ} :
    U ∈ binaryFeasibleSet V κ ↔ ∀ i, U i ∈ binarySimplex κ := by
  simp [mem_binaryFeasibleSet, mem_feasibleSet, mem_binarySimplex, forall_and]
private lemma binaryFeasibleSet_eq_image_pi :
    binaryFeasibleSet V κ = piEuclToMatrix V κ ''
      (Set.univ.pi fun _ : V ↦ (WithLp.toLp 2) '' binarySimplex κ) := by
  ext U; rw [mem_binaryFeasibleSet_iff_forall_row]
  refine ⟨fun hU ↦ ⟨fun i ↦ WithLp.toLp 2 (U i), fun i _ ↦ ⟨U i, hU i, rfl⟩, ?_⟩, ?_⟩
  · ext i j; rfl
  · rintro ⟨F, hF, rfl⟩ i
    obtain ⟨u, hu, hFu⟩ := hF i trivial
    have heq : (piEuclToMatrix V κ F) i = u := by
      ext j; exact congrArg (fun v : EuclideanSpace ℝ κ ↦ v j) hFu.symm
    rwa [heq]
/-- Membership in `binaryFeasibleSet V κ` holds iff rows come from a class map `c : V → κ`. -/
theorem mem_binaryFeasibleSet_iff_exists_class [DecidableEq κ] {U : Matrix V κ ℝ} :
    U ∈ binaryFeasibleSet V κ ↔ ∃ c : V → κ, ∀ i, U i = Pi.single (c i) 1 := by
  rw [mem_binaryFeasibleSet_iff_forall_row]; simp_rw [mem_binarySimplex_iff_exists_single]
  exact ⟨fun h ↦ ⟨fun i ↦ (h i).choose, fun i ↦ (h i).choose_spec⟩, fun ⟨c, hc⟩ i ↦ ⟨c i, hc i⟩⟩
/-- When `κ` is nonempty, `binaryFeasibleSet V κ` is nonempty. -/
theorem binaryFeasibleSet_nonempty [Nonempty κ] : (binaryFeasibleSet V κ).Nonempty := by
  classical
  obtain ⟨k⟩ := ‹Nonempty κ›
  exact ⟨Matrix.of fun _ ↦ Pi.single k 1,
    mem_binaryFeasibleSet_iff_exists_class.mpr ⟨fun _ ↦ k, fun _ ↦ rfl⟩⟩
/-- Over a finite vertex type `V`, `binaryFeasibleSet V κ` is a finite set. -/
theorem finite_binaryFeasibleSet [Finite V] : (binaryFeasibleSet V κ).Finite := by
  classical
  refine (Set.finite_range fun c : V → κ ↦ Matrix.of fun i ↦ Pi.single (c i) (1 : ℝ)).subset ?_
  intro U hU; obtain ⟨c, hc⟩ := mem_binaryFeasibleSet_iff_exists_class.mp hU
  exact ⟨c, by ext i j; simp [hc i]⟩
/-- Over a finite vertex type `V`, `binaryFeasibleSet V κ` is compact. -/
theorem isCompact_binaryFeasibleSet [Finite V] : IsCompact (binaryFeasibleSet V κ) :=
  finite_binaryFeasibleSet.isCompact
/-- The extreme points of `feasibleSet V κ` are precisely `binaryFeasibleSet V κ`. -/
theorem extremePoints_feasibleSet :
    (feasibleSet V κ).extremePoints ℝ = binaryFeasibleSet V κ := by
  let e := piEuclToMatrix V κ
  rw [feasibleSet_eq_image_pi, binaryFeasibleSet_eq_image_pi, ← image_extremePoints e,
    extremePoints_pi]
  simp_rw [extremePoints_stdSimplex]; rfl
/-- Over a finite vertex type `V`, `feasibleSet V κ` is the convex hull of `binaryFeasibleSet`. -/
theorem feasibleSet_eq_convexHull_binaryFeasibleSet [Finite V] :
    feasibleSet V κ = convexHull ℝ (binaryFeasibleSet V κ) := by
  classical
  let e := piEuclToMatrix V κ
  let S : Set (V → EuclideanSpace ℝ κ) := Set.univ.pi fun _ : V ↦ Optimization.stdSimplex κ
  let B : Set (V → EuclideanSpace ℝ κ) :=
    Set.univ.pi fun _ : V ↦ (WithLp.toLp 2) '' binarySimplex κ
  have hS_ext : S.extremePoints ℝ = B := by
    rw [extremePoints_pi]; simp_rw [extremePoints_stdSimplex]; rfl
  have hB_fin : B.Finite := ((finite_binaryFeasibleSet (V := V) (κ := κ)).image e.symm).subset
    fun F hF ↦ ⟨e F, (binaryFeasibleSet_eq_image_pi (V := V) (κ := κ)).symm ▸ ⟨F, hF, rfl⟩,
      e.symm_apply_apply F⟩
  have hSB : S = convexHull ℝ B := by
    rw [← (hB_fin.isClosed_convexHull ℝ).closure_eq, ← hS_ext]
    exact (closure_convexHull_extremePoints
      (isCompact_univ_pi fun _ ↦ Optimization.isCompact_stdSimplex)
      (convex_pi fun _ _ ↦ Optimization.convex_stdSimplex)).symm
  rw [feasibleSet_eq_image_pi, binaryFeasibleSet_eq_image_pi]
  change e '' S = convexHull ℝ (e '' B)
  rw [hSB]; exact e.toLinearMap.image_convexHull B
end FeasibleSets

section Diameter
open scoped Matrix.Norms.Frobenius
variable {V κ : Type*} [Fintype V] [Fintype κ]

/-- Squared Frobenius norm bound `‖U - Z‖_F² ≤ 2 |V|` for any `U, Z ∈ feasibleSet V κ`. -/
theorem frobenius_norm_sub_sq_le_two_card {U Z : Matrix V κ ℝ} (hU : U ∈ feasibleSet V κ)
    (hZ : Z ∈ feasibleSet V κ) : ‖U - Z‖ ^ 2 ≤ 2 * (Fintype.card V : ℝ) := by
  rw [← Matrix.frobNorm_eq_frobenius_norm, Matrix.frobNorm_sq_eq_sum_sq]
  exact (Finset.sum_le_sum fun i _ ↦
    sum_sub_sq_le_two_of_mem_stdSimplex (mem_feasibleSet.mp hU i)
      (mem_feasibleSet.mp hZ i)).trans_eq (by simp [mul_comm])
/-- Frobenius distance bound `dist U Z ≤ √(2 |V|)` on `feasibleSet V κ`. -/
theorem frobenius_dist_le_sqrt_two_card {U Z : Matrix V κ ℝ} (hU : U ∈ feasibleSet V κ)
    (hZ : Z ∈ feasibleSet V κ) : dist U Z ≤ √(2 * (Fintype.card V : ℝ)) :=
  dist_eq_norm U Z ▸ Real.le_sqrt_of_sq_le (frobenius_norm_sub_sq_le_two_card hU hZ)
/-- The feasible set `feasibleSet V κ` is bounded with respect to the Frobenius metric. -/
theorem isBounded_feasibleSet : Bornology.IsBounded (feasibleSet V κ) :=
  isCompact_feasibleSet.isBounded
/-- Upper bound `Metric.diam (feasibleSet V κ) ≤ √(2 |V|)` for any class index type `κ`. -/
theorem diam_feasibleSet_le : Metric.diam (feasibleSet V κ) ≤ √(2 * (Fintype.card V : ℝ)) :=
  Metric.diam_le_of_forall_dist_le (Real.sqrt_nonneg _)
    fun _ hU _ hZ ↦ frobenius_dist_le_sqrt_two_card hU hZ

private lemma exists_pair_frobenius_norm_eq_sqrt_two_card (hK : 2 ≤ Fintype.card κ) :
    ∃ U₁ ∈ feasibleSet V κ, ∃ U₂ ∈ feasibleSet V κ,
      ‖U₁ - U₂‖ = √(2 * (Fintype.card V : ℝ)) := by
  classical
  obtain ⟨k₁, k₂, hk⟩ := Fintype.exists_pair_of_one_lt_card (by omega : 1 < Fintype.card κ)
  let e₁ : κ → ℝ := Pi.single k₁ 1
  let e₂ : κ → ℝ := Pi.single k₂ 1
  let U₁ : Matrix V κ ℝ := Matrix.of fun _ ↦ e₁
  let U₂ : Matrix V κ ℝ := Matrix.of fun _ ↦ e₂
  have hrow : ∑ j : κ, (e₁ j - e₂ j) ^ 2 = 2 := by
    have hexp : ∑ j : κ, (e₁ j - e₂ j) ^ 2 =
        (∑ j : κ, (e₁ j) ^ 2) - 2 * (∑ j : κ, e₁ j * e₂ j) + ∑ j : κ, (e₂ j) ^ 2 := by
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    have hsq₁ := (sum_sq_eq_one_iff_exists_single (toLp_single_mem_stdSimplex k₁)).mpr ⟨k₁, rfl⟩
    have hsq₂ := (sum_sq_eq_one_iff_exists_single (toLp_single_mem_stdSimplex k₂)).mpr ⟨k₂, rfl⟩
    have horth : ∑ j : κ, e₁ j * e₂ j = 0 := Finset.sum_eq_zero fun j _ ↦ by
      by_cases hj : j = k₁; · subst hj; simp [e₂, Pi.single_eq_of_ne hk]
      · simp [e₁, Pi.single_eq_of_ne hj]
    rw [hexp, hsq₁, hsq₂, horth]; norm_num
  have hnorm_sq : ‖U₁ - U₂‖ ^ 2 = 2 * (Fintype.card V : ℝ) := by
    rw [← Matrix.frobNorm_eq_frobenius_norm, Matrix.frobNorm_sq_eq_sum_sq]
    simp only [U₁, U₂, Matrix.sub_apply, Matrix.of_apply, hrow, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, mul_comm]
  refine ⟨U₁, mem_feasibleSet.mpr fun _ ↦ toLp_single_mem_stdSimplex k₁,
    U₂, mem_feasibleSet.mpr fun _ ↦ toLp_single_mem_stdSimplex k₂, ?_⟩
  rw [← hnorm_sq, Real.sqrt_sq (norm_nonneg _)]
/-- Attained maximum Frobenius distance `\max_{U₁, U₂ ∈ Σ} ‖U₁ - U₂‖_F = √(2 |V|)` (`2 ≤ |κ|`). -/
theorem isGreatest_frobenius_norm_sub_feasibleSet (hK : 2 ≤ Fintype.card κ) :
    IsGreatest {r : ℝ | ∃ U₁ ∈ feasibleSet V κ, ∃ U₂ ∈ feasibleSet V κ, ‖U₁ - U₂‖ = r}
      √(2 * (Fintype.card V : ℝ)) := by
  refine ⟨exists_pair_frobenius_norm_eq_sqrt_two_card hK, ?_⟩
  rintro _ ⟨U₁, hU₁, U₂, hU₂, rfl⟩
  simpa only [dist_eq_norm] using frobenius_dist_le_sqrt_two_card hU₁ hU₂
/-- Exact Frobenius diameter `Metric.diam (feasibleSet V κ) = √(2 |V|)` whenever `2 ≤ |κ|`. -/
theorem diam_feasibleSet (hK : 2 ≤ Fintype.card κ) :
    Metric.diam (feasibleSet V κ) = √(2 * (Fintype.card V : ℝ)) := by
  refine le_antisymm diam_feasibleSet_le ?_
  obtain ⟨U₁, hU₁, U₂, hU₂, hnorm⟩ := exists_pair_frobenius_norm_eq_sqrt_two_card (V := V) hK
  exact (dist_eq_norm U₁ U₂ ▸ hnorm) ▸ Metric.dist_le_diam_of_mem isBounded_feasibleSet hU₁ hU₂
/-- Specialization of `diam_feasibleSet` to `Matrix (Fin n) (Fin K) ℝ`. -/
theorem diam_feasibleSet_fin {n K : ℕ} (hK : 2 ≤ K) :
    Metric.diam (feasibleSet (Fin n) (Fin K)) = √(2 * (n : ℝ)) := by
  simpa using diam_feasibleSet (V := Fin n) (κ := Fin K) (by simpa using hK)
end Diameter
end Papers.arxiv_2508_09738
