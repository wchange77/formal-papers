module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Liza Babaoglu, Shuangyi Chen, Ashish
   Khisti, "Multi-Bitwidth Quantization for LLMs Using Additive Codebooks", arXiv:2606.12876
   (v2), https://arxiv.org/abs/2606.12876v2. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Matrix.Spectrum
public import Papers.arxiv_2606_12876.MatrixPreliminaries

/-!
# Moore–Penrose Pseudoinverse and Orthogonal Projectors for Arbitrary Data Matrices

Constructs the Moore–Penrose pseudoinverse `pseudoInv X = (Xᵀ * X)⁺ * Xᵀ` and orthogonal row- and
column-space projectors `rowSpaceProj X = X⁺ * X` and `colSpaceProj X = X * X⁺` for an arbitrary
real matrix `X : Matrix κ ν ℝ` (covering square, tall, wide, and rank-deficient matrices uniformly)
for Theorem 4 of *Multi-Bitwidth Quantization for LLMs Using Additive
Codebooks* (`arXiv:2606.12876v2`) under standard Lean axioms.

## Main definitions

- `gramPseudoInv`, `pseudoInv`, `rowSpaceProj`, `colSpaceProj`

## Main results

- `rowSpaceProj_isSymm`, `rowSpaceProj_mul_self`, `mul_rowSpaceProj`,
  `rowSpaceProj_mul_pseudoInv`, `colSpaceProj_isSymm`, `colSpaceProj_mul_self`,
  `colSpaceProj_mul`, `one_sub_colSpaceProj_mul`, `frobeniusSq_eq_add_rowSpaceProj`,
  `frobeniusSq_mul_rowSpaceProj_le`, `rawWMSE_pullback_le`, `rawWMSE_pullback_eq_of_rowSpaceProj`,
  `pseudoInv_eq_inv_of_isUnit_det`
-/

public section

noncomputable section

open Matrix
open scoped BigOperators Matrix

namespace Papers.arxiv_2606_12876

section PseudoInverse

variable {ι κ ν : Type*} [Fintype κ] [Fintype ν] [DecidableEq ν]

/-- The real Gram matrix `Xᵀ * X` is Hermitian (symmetric). -/
theorem isHermitian_transpose_mul_self_real {κ' ν' : Type*} [Fintype κ'] (X : Matrix κ' ν' ℝ) :
    (Xᵀ * X).IsHermitian := by
  rw [Matrix.isHermitian_iff_isSymm, Matrix.IsSymm, Matrix.transpose_mul,
    Matrix.transpose_transpose]

/-- Moore–Penrose pseudoinverse `(Xᵀ * X)⁺` of the Gram matrix `Xᵀ * X`. -/
def gramPseudoInv (X : Matrix κ ν ℝ) : Matrix ν ν ℝ :=
  let hH := isHermitian_transpose_mul_self_real X
  (hH.eigenvectorUnitary : Matrix ν ν ℝ) *
    Matrix.diagonal (fun j ↦ if hH.eigenvalues j = 0 then 0 else (hH.eigenvalues j)⁻¹) *
    (hH.eigenvectorUnitary : Matrix ν ν ℝ)ᵀ

/-- Moore–Penrose pseudoinverse `X⁺ = (Xᵀ * X)⁺ * Xᵀ` of an arbitrary matrix `X`. -/
def pseudoInv (X : Matrix κ ν ℝ) : Matrix ν κ ℝ := gramPseudoInv X * Xᵀ

/-- Orthogonal projector `X⁺ * X` onto the row space of `X`. -/
def rowSpaceProj (X : Matrix κ ν ℝ) : Matrix ν ν ℝ := pseudoInv X * X

/-- Orthogonal projector `X * X⁺` onto the column space of `X`. -/
def colSpaceProj (X : Matrix κ ν ℝ) : Matrix κ κ ℝ := X * pseudoInv X

/-- Definitional unfolding of `pseudoInv`. -/
theorem pseudoInv_def (X : Matrix κ ν ℝ) : pseudoInv X = gramPseudoInv X * Xᵀ := by rfl

/-- Definitional unfolding of `rowSpaceProj`. -/
theorem rowSpaceProj_def (X : Matrix κ ν ℝ) : rowSpaceProj X = pseudoInv X * X := by rfl

/-- Definitional unfolding of `colSpaceProj`. -/
theorem colSpaceProj_def (X : Matrix κ ν ℝ) : colSpaceProj X = X * pseudoInv X := by rfl

private def gramSpectral (X : Matrix κ ν ℝ) (f : ℝ → ℝ) : Matrix ν ν ℝ :=
  let hH := isHermitian_transpose_mul_self_real X
  (hH.eigenvectorUnitary : Matrix ν ν ℝ) * Matrix.diagonal (fun j ↦ f (hH.eigenvalues j)) *
    (hH.eigenvectorUnitary : Matrix ν ν ℝ)ᵀ

private lemma gramSpectral_isSymm (X : Matrix κ ν ℝ) (f : ℝ → ℝ) : (gramSpectral X f).IsSymm := by
  rw [Matrix.IsSymm, gramSpectral]
  simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.diagonal_transpose,
    Matrix.mul_assoc]

private lemma gramSpectral_mul (X : Matrix κ ν ℝ) (f g : ℝ → ℝ) :
    gramSpectral X f * gramSpectral X g = gramSpectral X (fun x ↦ f x * g x) := by
  set hH := isHermitian_transpose_mul_self_real X
  set V : Matrix ν ν ℝ := (hH.eigenvectorUnitary : Matrix ν ν ℝ)
  have hVtV : Vᵀ * V = 1 := by
    simpa [V, Matrix.star_eq_conjTranspose] using Unitary.coe_star_mul_self hH.eigenvectorUnitary
  change (V * Matrix.diagonal (fun j ↦ f (hH.eigenvalues j)) * Vᵀ) *
      (V * Matrix.diagonal (fun j ↦ g (hH.eigenvalues j)) * Vᵀ) =
    V * Matrix.diagonal (fun j ↦ f (hH.eigenvalues j) * g (hH.eigenvalues j)) * Vᵀ
  simp only [Matrix.mul_assoc, ← Matrix.mul_assoc Vᵀ V, hVtV, Matrix.one_mul,
    ← Matrix.mul_assoc (Matrix.diagonal _), Matrix.diagonal_mul_diagonal]

private lemma gram_eq_gramSpectral (X : Matrix κ ν ℝ) : Xᵀ * X = gramSpectral X id := by
  simpa only [gramSpectral, Unitary.conjStarAlgAut_apply, Function.comp_def,
    RCLike.ofReal_real_eq_id, id_eq, Matrix.star_eq_conjTranspose,
    Matrix.conjTranspose_eq_transpose_of_trivial] using
    (isHermitian_transpose_mul_self_real X).spectral_theorem

private lemma rowSpaceProj_eq_gramSpectral (X : Matrix κ ν ℝ) :
    rowSpaceProj X = gramSpectral X (fun x ↦ if x = 0 then 0 else (1 : ℝ)) := by
  rw [rowSpaceProj_def, pseudoInv_def, Matrix.mul_assoc,
    show gramPseudoInv X = gramSpectral X (fun x ↦ if x = 0 then 0 else x⁻¹) from rfl,
    gram_eq_gramSpectral, gramSpectral_mul]
  congr 1; funext x; by_cases hx : x = 0 <;> simp [hx]

/-- The row-space projector `rowSpaceProj X = X⁺ * X` is symmetric. -/
theorem rowSpaceProj_isSymm (X : Matrix κ ν ℝ) : (rowSpaceProj X).IsSymm :=
  rowSpaceProj_eq_gramSpectral X ▸ gramSpectral_isSymm X _

/-- The row-space projector `rowSpaceProj X` is idempotent. -/
@[simp, grind =] theorem rowSpaceProj_mul_self (X : Matrix κ ν ℝ) :
    rowSpaceProj X * rowSpaceProj X = rowSpaceProj X := by
  rw [rowSpaceProj_eq_gramSpectral, gramSpectral_mul]
  congr 1; funext x; by_cases hx : x = 0 <;> simp [hx]

private lemma transpose_mul_self_mul_rowSpaceProj (X : Matrix κ ν ℝ) :
    (Xᵀ * X) * rowSpaceProj X = Xᵀ * X := by
  rw [gram_eq_gramSpectral X, rowSpaceProj_eq_gramSpectral, gramSpectral_mul]
  congr 1; funext x; by_cases hx : x = 0 <;> simp [hx]

/-- First Moore–Penrose identity: `X * rowSpaceProj X = X`. -/
@[simp, grind =] theorem mul_rowSpaceProj (X : Matrix κ ν ℝ) : X * rowSpaceProj X = X := by
  set P := rowSpaceProj X
  have hPT : Pᵀ = P := rowSpaceProj_isSymm X
  have hGram : (Xᵀ * X) * P = Xᵀ * X := transpose_mul_self_mul_rowSpaceProj X
  have hPGram : P * (Xᵀ * X) = Xᵀ * X := by
    simpa only [Matrix.transpose_mul, Matrix.transpose_transpose, hPT, Matrix.mul_assoc] using
      congrArg Matrix.transpose hGram
  have hzero : frobeniusSq (X - X * P) = 0 := by
    rw [frobeniusSq_eq_trace_transpose_mul, show (X - X * P)ᵀ * (X - X * P) = 0 by
      rw [Matrix.transpose_sub, Matrix.transpose_mul, hPT, Matrix.sub_mul, Matrix.mul_sub,
        Matrix.mul_sub, show Xᵀ * (X * P) = Xᵀ * X by rw [← Matrix.mul_assoc, hGram],
        show P * Xᵀ * X = Xᵀ * X by rw [Matrix.mul_assoc, hPGram],
        show P * Xᵀ * (X * P) = Xᵀ * X by
          rw [Matrix.mul_assoc, ← Matrix.mul_assoc Xᵀ X P, hGram, hPGram]]; simp,
      Matrix.trace_zero]
  exact (sub_eq_zero.mp ((frobeniusSq_eq_zero_iff (X - X * P)).mp hzero)).symm

/-- Second Moore–Penrose identity: `X⁺ * X * X⁺ = X⁺`. -/
@[simp, grind =] theorem rowSpaceProj_mul_pseudoInv (X : Matrix κ ν ℝ) :
    rowSpaceProj X * pseudoInv X = pseudoInv X := by
  rw [pseudoInv_def, ← Matrix.mul_assoc]; congr 1
  rw [rowSpaceProj_eq_gramSpectral,
    show gramPseudoInv X = gramSpectral X (fun x ↦ if x = 0 then 0 else x⁻¹) from rfl,
    gramSpectral_mul]
  congr 1; funext x; by_cases hx : x = 0 <;> simp [hx]

/-- The column-space projector `colSpaceProj X = X * X⁺` is symmetric. -/
theorem colSpaceProj_isSymm (X : Matrix κ ν ℝ) : (colSpaceProj X).IsSymm := by
  rw [Matrix.IsSymm, colSpaceProj_def, pseudoInv_def, ← Matrix.mul_assoc, Matrix.transpose_mul,
    Matrix.transpose_mul, Matrix.transpose_transpose,
    show gramPseudoInv X = gramSpectral X (fun x ↦ if x = 0 then 0 else x⁻¹) from rfl,
    gramSpectral_isSymm X, Matrix.mul_assoc]

/-- The column-space projector `colSpaceProj X` is idempotent. -/
@[simp, grind =] theorem colSpaceProj_mul_self (X : Matrix κ ν ℝ) :
    colSpaceProj X * colSpaceProj X = colSpaceProj X := by
  rw [colSpaceProj_def, Matrix.mul_assoc, ← Matrix.mul_assoc (pseudoInv X) X (pseudoInv X),
    ← rowSpaceProj_def, rowSpaceProj_mul_pseudoInv]

/-- The column-space projector fixes `X`: `colSpaceProj X * X = X`. -/
@[simp, grind =] theorem colSpaceProj_mul (X : Matrix κ ν ℝ) : colSpaceProj X * X = X := by
  rw [colSpaceProj_def, Matrix.mul_assoc, ← rowSpaceProj_def, mul_rowSpaceProj]

/-- The orthogonal complement of the column-space projector annihilates `X`. -/
@[simp, grind =] theorem one_sub_colSpaceProj_mul [DecidableEq κ] (X : Matrix κ ν ℝ) :
    (1 - colSpaceProj X) * X = 0 := by
  rw [Matrix.sub_mul, Matrix.one_mul, colSpaceProj_mul, sub_self]

/-- Pythagorean decomposition: `‖A‖_F^2 = ‖A * P‖_F^2 + ‖A * (1 - P)‖_F^2`. -/
theorem frobeniusSq_eq_add_rowSpaceProj [Fintype ι] (A : Matrix ι ν ℝ) (X : Matrix κ ν ℝ) :
    frobeniusSq A =
      frobeniusSq (A * rowSpaceProj X) + frobeniusSq (A * (1 - rowSpaceProj X)) := by
  set P := rowSpaceProj X
  have hPT : Pᵀ = P := rowSpaceProj_isSymm X
  have hPP : P * P = P := rowSpaceProj_mul_self X
  conv_lhs =>
    rw [show A = A * P + A * (1 - P) by rw [← Matrix.mul_add, add_sub_cancel, Matrix.mul_one]]
  rw [frobeniusSq_eq_trace_mul_transpose, frobeniusSq_eq_trace_mul_transpose,
    frobeniusSq_eq_trace_mul_transpose, Matrix.transpose_add, Matrix.add_mul, Matrix.mul_add,
    Matrix.mul_add, Matrix.trace_add, Matrix.trace_add, Matrix.trace_add,
    show (A * P) * (A * (1 - P))ᵀ = 0 by
      rw [Matrix.transpose_mul, Matrix.transpose_sub, Matrix.transpose_one, hPT, ← Matrix.mul_assoc,
        Matrix.mul_assoc A P, Matrix.mul_sub, Matrix.mul_one, hPP, sub_self, Matrix.mul_zero,
        Matrix.zero_mul],
    show (A * (1 - P)) * (A * P)ᵀ = 0 by
      rw [Matrix.transpose_mul, hPT, ← Matrix.mul_assoc, Matrix.mul_assoc A (1 - P) P,
        Matrix.sub_mul, Matrix.one_mul, hPP, sub_self, Matrix.mul_zero, Matrix.zero_mul],
    Matrix.trace_zero, add_zero, zero_add]

/-- Orthogonal row-space projection contracts the squared Frobenius norm. -/
theorem frobeniusSq_mul_rowSpaceProj_le [Fintype ι] (A : Matrix ι ν ℝ) (X : Matrix κ ν ℝ) :
    frobeniusSq (A * rowSpaceProj X) ≤ frobeniusSq A := by
  rw [frobeniusSq_eq_add_rowSpaceProj A X]
  linarith [frobeniusSq_nonneg (A * (1 - rowSpaceProj X))]

/-- **Universal Moore–Penrose WMSE Pullback Bound**: for every `X : Matrix κ ν ℝ`. -/
theorem rawWMSE_pullback_le [Fintype ι] (W : Matrix ι κ ℝ) (Y_hat : Matrix ι ν ℝ)
    (X : Matrix κ ν ℝ) : rawWMSE W (Y_hat * pseudoInv X) X ≤ frobeniusSq (W * X - Y_hat) := by
  rw [rawWMSE_def, show (W - Y_hat * pseudoInv X) * X = (W * X - Y_hat) * rowSpaceProj X by
    rw [Matrix.sub_mul, Matrix.sub_mul, Matrix.mul_assoc W X (rowSpaceProj X), mul_rowSpaceProj,
      Matrix.mul_assoc Y_hat (pseudoInv X) X, ← rowSpaceProj_def]]
  exact frobeniusSq_mul_rowSpaceProj_le (W * X - Y_hat) X

/-- Exact WMSE pullback equality whenever `Y_hat * rowSpaceProj X = Y_hat`. -/
theorem rawWMSE_pullback_eq_of_rowSpaceProj [Fintype ι] (W : Matrix ι κ ℝ) {Y_hat : Matrix ι ν ℝ}
    {X : Matrix κ ν ℝ} (hY : Y_hat * rowSpaceProj X = Y_hat) :
    rawWMSE W (Y_hat * pseudoInv X) X = frobeniusSq (W * X - Y_hat) := by
  rw [rawWMSE_def, Matrix.sub_mul, Matrix.mul_assoc Y_hat (pseudoInv X) X, ← rowSpaceProj_def, hY]

/-- When `IsUnit (Xᵀ * X).det`, `pseudoInv X = (Xᵀ * X)⁻¹ * Xᵀ`. -/
theorem pseudoInv_eq_gram_inv_mul_transpose {X : Matrix κ ν ℝ} (hX : IsUnit (Xᵀ * X).det) :
    pseudoInv X = (Xᵀ * X)⁻¹ * Xᵀ := by
  have hrow : rowSpaceProj X = 1 := by
    rw [← Matrix.one_mul (rowSpaceProj X), ← Matrix.nonsing_inv_mul (Xᵀ * X) hX, Matrix.mul_assoc,
      transpose_mul_self_mul_rowSpaceProj X, Matrix.nonsing_inv_mul (Xᵀ * X) hX]
  rw [pseudoInv_def, show gramPseudoInv X = (Xᵀ * X)⁻¹ by
    calc gramPseudoInv X = (gramPseudoInv X * Xᵀ * X) * (Xᵀ * X)⁻¹ := by
          simp only [Matrix.mul_assoc, Matrix.mul_nonsing_inv (Xᵀ * X) hX, Matrix.mul_one]
      _ = (Xᵀ * X)⁻¹ := by rw [← pseudoInv_def, ← rowSpaceProj_def, hrow, Matrix.one_mul]]

/-- Compatibility with Case 1: when `IsUnit X.det`, `pseudoInv X = X⁻¹`. -/
theorem pseudoInv_eq_inv_of_isUnit_det {X : Matrix ν ν ℝ} (hX : IsUnit X.det) :
    pseudoInv X = X⁻¹ := by
  have hGram : IsUnit (Xᵀ * X).det := by
    rw [Matrix.det_mul, Matrix.det_transpose]; exact hX.mul hX
  rw [pseudoInv_eq_gram_inv_mul_transpose hGram]
  calc (Xᵀ * X)⁻¹ * Xᵀ = ((Xᵀ * X)⁻¹ * (Xᵀ * X)) * X⁻¹ := by
        simp only [Matrix.mul_assoc, Matrix.mul_nonsing_inv X hX, Matrix.mul_one]
    _ = X⁻¹ := by rw [Matrix.nonsing_inv_mul (Xᵀ * X) hGram, Matrix.one_mul]

end PseudoInverse

end Papers.arxiv_2606_12876
