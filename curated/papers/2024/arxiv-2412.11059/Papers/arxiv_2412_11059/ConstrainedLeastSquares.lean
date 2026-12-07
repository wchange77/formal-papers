module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sk. Safique Ahmad, Neha Bhadala, "On the
   specific solutions of reduced biquaternion equality constrained least squares problem and
   their relative forward error bound", arXiv:2412.11059, https://arxiv.org/abs/2412.11059.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.GeneralizedInverse
public import PaperLib.NumericalAnalysis.LinearAlgebra.Conditioning
public import PaperLib.NumericalAnalysis.LinearAlgebra.Householder
public import PaperLib.NumericalAnalysis.LinearAlgebra.SubspacePreconditioning
public import TauCeti.Analysis.Matrix.Frobenius

import PaperLib.NumericalAnalysis.LinearAlgebra.WeightedMinNorm
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Equality-Constrained Matrix Least Squares and Closed-Form Representations

This module develops the closed-form solution theory for equality-constrained matrix
least-squares (LSE) problems over `RCLike` scalar fields (`ℝ` and `ℂ`), proved in Lean with
standard axioms:

$$\min_{X \in \mathbb{K}^{n \times d}} \|A X - B\|_F \quad \text{subject to} \quad C X = D.$$

Both the QR-factorization closed form and the null-space Moore–Penrose representation are proved
equivalent under full row rank of `C`, and unique LSE solvability is established when stacked
`(C; A)` has full column rank `n`.

## Main declarations

- `Papers.«arxiv-2412.11059».spectralNorm`: Euclidean spectral `2`-norm of a rectangular matrix,
  mixed Frobenius–spectral submultiplicativity (`frobenius_mul_le_spectralNorm_left`,
  `frobenius_mul_le_spectralNorm_right`), unitary Frobenius invariance (`frobenius_unitary_mul`,
  `frobenius_mul_unitary`), and projector bound (`spectralNorm_le_one_of_isHermitian_idempotent`).
- `Papers.«arxiv-2412.11059».vStackNat`, `Papers.«arxiv-2412.11059».hStackNat`,
  `Papers.«arxiv-2412.11059».splitColLeft`, `Papers.«arxiv-2412.11059».splitColRight`:
  index-free block stacking and splitting directly on `Fin n`.
- `Papers.«arxiv-2412.11059».IsLSESol`, `Papers.«arxiv-2412.11059».IsMinNormLSESol`,
  `Papers.«arxiv-2412.11059».qrLSESol`,
  `Papers.«arxiv-2412.11059».exists_qr_conjTranspose_of_fullRowRank`,
  `Papers.«arxiv-2412.11059».isMinNormLSESol_qrLSESol`,
  `Papers.«arxiv-2412.11059».eq_qrLSESol_iff_isMinNormLSESol`,
  `Papers.«arxiv-2412.11059».complex_lse_unique_minNorm_qr`: variational LSE predicates, existence
  of the full-row-rank `Cᴴ` QR factorization, and uniqueness of the minimum-norm QR closed form.
- `Papers.«arxiv-2412.11059».lseNullProj`, `Papers.«arxiv-2412.11059».lseAuxL`,
  `Papers.«arxiv-2412.11059».lseCondA`, `Papers.«arxiv-2412.11059».lseCondB`,
  `Papers.«arxiv-2412.11059».lseSol`, `Papers.«arxiv-2412.11059».lseResidual`,
  `Papers.«arxiv-2412.11059».lseRelBoundCoeff`,
  `Papers.«arxiv-2412.11059».isMinNormLSESol_iff_eq_lseSol`,
  `Papers.«arxiv-2412.11059».qrLSESol_eq_lseSol`,
  `Papers.«arxiv-2412.11059».isLSESol_iff_eq_lseSol`: null-space closed-form LSE operator,
  equivalence with the QR representation, and unique LSE characterization under full stacked rank.

## Source correspondence

- `arXiv:2412.11059` (`RBLSE_Revision_cleaned.tex`), `\label{thm2.4}` and equations
  `\label{eq2.4.1}`–`\label{eq2.4.4}`: `IsLSESol`, `IsMinNormLSESol`, `qrLSESol`,
  `exists_qr_conjTranspose_of_fullRowRank`, `isMinNormLSESol_qrLSESol`,
  `eq_qrLSESol_iff_isMinNormLSESol`, `complex_lse_unique_minNorm_qr`.
- Anthony J. Cox and Nicholas J. Higham, *Accuracy and stability of the null space method for
  solving the equality constrained least squares problem*, BIT Numerical Mathematics 39(1):34–50
  (1999), Section 2 and Equation 4.11: `lseNullProj`, `lseAuxL`, `lseCondA`, `lseCondB`, `lseSol`,
  `lseResidual`, `lseRelBoundCoeff`, `isMinNormLSESol_iff_eq_lseSol`, `qrLSESol_eq_lseSol`,
  `isLSESol_iff_eq_lseSol`.
-/

@[expose] public section

namespace Papers.arxiv_2412_11059

/-! ### 1. Spectral `2`-Norm and Mixed Frobenius–Spectral Calculus -/

section SpectralNormL2Bridge

/-- The Euclidean spectral `2`-norm `‖A‖₂` of `A : Matrix m n 𝕜`, defined as the operator norm of
`LinearMap.toContinuousLinearMap A.toEuclideanLin`. -/
noncomputable def spectralNorm {m n 𝕜 : Type*} [RCLike 𝕜] [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m n 𝕜) : ℝ :=
  ‖LinearMap.toContinuousLinearMap A.toEuclideanLin‖

/-- Definitional expansion of `spectralNorm`. -/
theorem spectralNorm_def {m n 𝕜 : Type*} [RCLike 𝕜] [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m n 𝕜) :
    spectralNorm A = ‖LinearMap.toContinuousLinearMap A.toEuclideanLin‖ := rfl

section ScopedL2

open scoped Matrix Matrix.Norms.L2Operator

/-- Under `Matrix.Norms.L2Operator`, `spectralNorm A` agrees definitionally with `‖A‖`. -/
theorem spectralNorm_eq_l2OpNorm {m n 𝕜 : Type*} [RCLike 𝕜] [Fintype m] [Fintype n]
    [DecidableEq n] (A : Matrix m n 𝕜) : spectralNorm A = ‖A‖ := rfl

/-- The spectral `2`-norm of any matrix is nonnegative. -/
theorem spectralNorm_nonneg {m n 𝕜 : Type*} [RCLike 𝕜] [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m n 𝕜) : 0 ≤ spectralNorm A := norm_nonneg (A : Matrix m n 𝕜)

/-- The spectral `2`-norm of the zero matrix is `0`. -/
@[simp, grind =] theorem spectralNorm_zero {m n 𝕜 : Type*} [RCLike 𝕜] [Fintype m] [Fintype n]
    [DecidableEq n] : spectralNorm (0 : Matrix m n 𝕜) = 0 := by
  rw [spectralNorm_eq_l2OpNorm]; exact norm_zero

/-- The spectral `2`-norm of `A` vanishes if and only if `A = 0`. -/
@[simp, grind =] theorem spectralNorm_eq_zero_iff {m n 𝕜 : Type*} [RCLike 𝕜] [Fintype m]
    [Fintype n] [DecidableEq n] {A : Matrix m n 𝕜} : spectralNorm A = 0 ↔ A = 0 := by
  rw [spectralNorm_eq_l2OpNorm]; exact norm_eq_zero

/-- On a nonempty index type, the identity matrix has spectral `2`-norm `1`. -/
@[simp, grind =] theorem spectralNorm_one {n 𝕜 : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]
    [Nonempty n] : spectralNorm (1 : Matrix n n 𝕜) = 1 := by
  rw [spectralNorm_eq_l2OpNorm, ← Matrix.diagonal_one, Matrix.l2_opNorm_diagonal]; simp

/-- Conjugate transposition preserves the spectral `2`-norm. -/
@[simp, grind =] theorem spectralNorm_conjTranspose {m n 𝕜 : Type*} [RCLike 𝕜] [Fintype m]
    [DecidableEq m] [Fintype n] [DecidableEq n] (A : Matrix m n 𝕜) :
    spectralNorm Aᴴ = spectralNorm A := Matrix.l2_opNorm_conjTranspose A

/-- Negation preserves the spectral `2`-norm. -/
@[simp, grind =] theorem spectralNorm_neg {m n 𝕜 : Type*} [RCLike 𝕜] [Fintype m] [Fintype n]
    [DecidableEq n] (A : Matrix m n 𝕜) : spectralNorm (-A) = spectralNorm A := by
  rw [spectralNorm_eq_l2OpNorm, spectralNorm_eq_l2OpNorm]; exact norm_neg A

/-- Triangle inequality for the spectral `2`-norm of a sum. -/
theorem spectralNorm_add_le {m n 𝕜 : Type*} [RCLike 𝕜] [Fintype m] [Fintype n] [DecidableEq n]
    (A B : Matrix m n 𝕜) : spectralNorm (A + B) ≤ spectralNorm A + spectralNorm B :=
  norm_add_le A B

/-- Triangle inequality for the spectral `2`-norm of a difference. -/
theorem spectralNorm_sub_le {m n 𝕜 : Type*} [RCLike 𝕜] [Fintype m] [Fintype n] [DecidableEq n]
    (A B : Matrix m n 𝕜) : spectralNorm (A - B) ≤ spectralNorm A + spectralNorm B :=
  norm_sub_le A B

/-- Scalar homogeneity of the spectral `2`-norm. -/
theorem spectralNorm_smul {m n 𝕜 : Type*} [RCLike 𝕜] [Fintype m] [Fintype n] [DecidableEq n]
    (c : 𝕜) (A : Matrix m n 𝕜) : spectralNorm (c • A) = ‖c‖ * spectralNorm A :=
  norm_smul c A

/-- Submultiplicativity of the spectral `2`-norm under matrix multiplication. -/
theorem spectralNorm_mul_le {m n p 𝕜 : Type*} [RCLike 𝕜] [Fintype m] [Fintype n] [DecidableEq n]
    [Fintype p] [DecidableEq p] (A : Matrix m n 𝕜) (B : Matrix n p 𝕜) :
    spectralNorm (A * B) ≤ spectralNorm A * spectralNorm B := Matrix.l2_opNorm_mul A B

/-- Three-factor submultiplicativity of the spectral `2`-norm. -/
theorem spectralNorm_mul₃_le {m n p q 𝕜 : Type*} [RCLike 𝕜] [Fintype m] [Fintype n] [DecidableEq n]
    [Fintype p] [DecidableEq p] [Fintype q] [DecidableEq q]
    (A : Matrix m n 𝕜) (B : Matrix n p 𝕜) (C : Matrix p q 𝕜) :
    spectralNorm (A * B * C) ≤ spectralNorm A * spectralNorm B * spectralNorm C :=
  (spectralNorm_mul_le (A * B) C).trans
    (mul_le_mul_of_nonneg_right (spectralNorm_mul_le A B) (spectralNorm_nonneg C))

/-- Four-factor submultiplicativity of the spectral `2`-norm. -/
theorem spectralNorm_mul₄_le {m n p q r 𝕜 : Type*} [RCLike 𝕜] [Fintype m] [Fintype n]
    [DecidableEq n] [Fintype p] [DecidableEq p] [Fintype q] [DecidableEq q] [Fintype r]
    [DecidableEq r] (A : Matrix m n 𝕜) (B : Matrix n p 𝕜) (C : Matrix p q 𝕜) (D : Matrix q r 𝕜) :
    spectralNorm (A * B * C * D) ≤
      spectralNorm A * spectralNorm B * spectralNorm C * spectralNorm D :=
  (spectralNorm_mul_le (A * B * C) D).trans
    (mul_le_mul_of_nonneg_right (spectralNorm_mul₃_le A B C) (spectralNorm_nonneg D))

/-- Every Hermitian idempotent matrix (orthogonal projector) has spectral `2`-norm at most `1`. -/
theorem spectralNorm_le_one_of_isHermitian_idempotent {n 𝕜 : Type*} [RCLike 𝕜] [Fintype n]
    [DecidableEq n] {P : Matrix n n 𝕜} (hH : P.IsHermitian) (hI : P * P = P) :
    spectralNorm P ≤ 1 := by
  have hsq : spectralNorm P * spectralNorm P = spectralNorm P := by
    calc spectralNorm P * spectralNorm P
        = spectralNorm (Pᴴ * P) := (Matrix.l2_opNorm_conjTranspose_mul_self P).symm
      _ = spectralNorm P := by rw [hH.eq, hI]
  nlinarith [spectralNorm_nonneg P]

/-- Banach perturbation bound in `spectralNorm`: if `spectralNorm E ≤ 1 / 2`, then `1 + E` is a
unit in `Matrix n n 𝕜` and `spectralNorm (1 + E)⁻¹ ≤ 2`. -/
theorem isUnit_one_add_and_spectralNorm_inv_le_two {n 𝕜 : Type*} [RCLike 𝕜] [Fintype n]
    [DecidableEq n] {E : Matrix n n 𝕜} (hE : spectralNorm E ≤ 1 / 2) :
    IsUnit (1 + E) ∧ spectralNorm (1 + E)⁻¹ ≤ 2 := by
  by_cases hn : Nonempty n
  · have h1 : ‖(1 : Matrix n n 𝕜)⁻¹‖ = 1 := by rw [inv_one]; exact spectralNorm_one
    have hlt : ‖(1 : Matrix n n 𝕜)⁻¹‖ * ‖E‖ < 1 := by
      rw [h1, one_mul]; exact lt_of_le_of_lt hE (by norm_num)
    obtain ⟨hu, hle⟩ := Matrix.isUnit_add_and_l2_opNorm_inv_le isUnit_one hlt
    refine ⟨hu, hle.trans ?_⟩
    rw [h1, one_mul]
    have hE' : ‖E‖ ≤ 1 / 2 := hE
    rw [div_le_iff₀ (by linarith)]; linarith
  · have : IsEmpty n := not_nonempty_iff.mp hn
    refine ⟨?_, ?_⟩
    · have h1E : (1 : Matrix n n 𝕜) + E = 1 := Subsingleton.elim _ _
      rw [h1E]; exact isUnit_one
    · rw [Subsingleton.elim (1 + E)⁻¹ 0, spectralNorm_zero]; norm_num

end ScopedL2

end SpectralNormL2Bridge

open scoped Matrix ComplexOrder InnerProductSpace Matrix.Norms.Frobenius

section FrobeniusSpectralCalculus

private lemma frobenius_norm_sq_eq_sum {m n 𝕜 : Type*} [RCLike 𝕜] [Fintype m] [Fintype n]
    (A : Matrix m n 𝕜) : ‖A‖ ^ 2 = ∑ i : m, ∑ j : n, ‖A i j‖ ^ 2 := by
  have hnn : 0 ≤ ∑ i : m, ∑ j : n, ‖A i j‖ ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow]
  simp_rw [Real.rpow_two]; exact Real.sq_sqrt hnn

private lemma frobenius_norm_sq_eq_re_trace {m n 𝕜 : Type*} [RCLike 𝕜] [Fintype m] [Fintype n]
    (A : Matrix m n 𝕜) : ‖A‖ ^ 2 = RCLike.re (Aᴴ * A).trace := by
  rw [← Matrix.frobenius_inner_eq_trace_conjTranspose_mul, inner_self_eq_norm_sq_to_K]; simp

/-- Euclidean operator bound `‖A x‖₂ ≤ spectralNorm A * ‖x‖₂`. -/
theorem norm_toEuclideanLin_le_spectralNorm {m n 𝕜 : Type*} [RCLike 𝕜] [Fintype m] [Fintype n]
    [DecidableEq n] (A : Matrix m n 𝕜) (x : EuclideanSpace 𝕜 n) :
    ‖A.toEuclideanLin x‖ ≤ spectralNorm A * ‖x‖ :=
  (LinearMap.toContinuousLinearMap A.toEuclideanLin).le_opNorm x

/-- The spectral `2`-norm of a rectangular matrix is bounded above by its Frobenius norm. -/
theorem spectralNorm_le_frobenius {m n 𝕜 : Type*} [RCLike 𝕜] [Fintype m] [Fintype n]
    [DecidableEq n] (A : Matrix m n 𝕜) : spectralNorm A ≤ ‖A‖ :=
  Matrix.opNorm_toEuclideanLin_le_frobenius_norm A

/-- Left mixed Frobenius–spectral submultiplicativity: `‖A * B‖_F ≤ spectralNorm A * ‖B‖_F`. -/
theorem frobenius_mul_le_spectralNorm_left {m n d 𝕜 : Type*} [RCLike 𝕜] [Fintype m] [Fintype n]
    [DecidableEq n] [Fintype d] (A : Matrix m n 𝕜) (B : Matrix n d 𝕜) :
    ‖A * B‖ ≤ spectralNorm A * ‖B‖ := by
  refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (spectralNorm_nonneg A) (norm_nonneg B))).mp ?_
  rw [frobenius_norm_sq_eq_sum, Finset.sum_comm]
  have hcol : ∀ j : d, (∑ i : m, ‖(A * B) i j‖ ^ 2) =
      ‖A.toEuclideanLin (WithLp.toLp 2 (fun k ↦ B k j))‖ ^ 2 := fun j ↦ by
    rw [EuclideanSpace.norm_sq_eq]
    exact Finset.sum_congr rfl fun i _ ↦ by
      simp [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Matrix.mul_apply]
  simp_rw [hcol]
  calc ∑ j : d, ‖A.toEuclideanLin (WithLp.toLp 2 (fun k ↦ B k j))‖ ^ 2
      ≤ ∑ j : d, (spectralNorm A * ‖(WithLp.toLp 2 (fun k ↦ B k j) : EuclideanSpace 𝕜 n)‖) ^ 2 :=
        Finset.sum_le_sum fun j _ ↦ pow_le_pow_left₀ (norm_nonneg _)
          (norm_toEuclideanLin_le_spectralNorm A _) 2
    _ = spectralNorm A ^ 2 * ∑ j : d, ∑ k : n, ‖B k j‖ ^ 2 := by
        simp_rw [mul_pow, ← Finset.mul_sum, EuclideanSpace.norm_sq_eq]
    _ = (spectralNorm A * ‖B‖) ^ 2 := by
        rw [Finset.sum_comm, ← frobenius_norm_sq_eq_sum, mul_pow]

/-- Right mixed Frobenius–spectral submultiplicativity: `‖A * B‖_F ≤ ‖A‖_F * spectralNorm B`. -/
theorem frobenius_mul_le_spectralNorm_right {m n d 𝕜 : Type*} [RCLike 𝕜] [Fintype m] [Fintype n]
    [Fintype d] [DecidableEq d] (A : Matrix m n 𝕜) (B : Matrix n d 𝕜) :
    ‖A * B‖ ≤ ‖A‖ * spectralNorm B := by
  classical
  calc ‖A * B‖ = ‖Bᴴ * Aᴴ‖ := by
        rw [← Matrix.conjTranspose_mul, Matrix.frobenius_norm_conjTranspose]
    _ ≤ spectralNorm Bᴴ * ‖Aᴴ‖ := frobenius_mul_le_spectralNorm_left Bᴴ Aᴴ
    _ = ‖A‖ * spectralNorm B := by
        rw [spectralNorm_conjTranspose, Matrix.frobenius_norm_conjTranspose, mul_comm]

/-- Left multiplication by a matrix with unitary columns preserves the Frobenius norm. -/
theorem frobenius_mul_of_isUnitaryCols {m n d 𝕜 : Type*} [RCLike 𝕜] [Fintype m] [Fintype n]
    [DecidableEq n] [Fintype d] {Q : Matrix m n 𝕜} (hQ : Q.IsUnitaryCols) (A : Matrix n d 𝕜) :
    ‖Q * A‖ = ‖A‖ := by
  refine sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _) |>.mp ?_
  rw [frobenius_norm_sq_eq_re_trace, frobenius_norm_sq_eq_re_trace,
    hQ.conjTranspose_mul_self_mul A]

/-- Left multiplication by a unitary matrix preserves the Frobenius norm. -/
theorem frobenius_unitary_mul {m n 𝕜 : Type*} [RCLike 𝕜] [Fintype m] [DecidableEq m] [Fintype n]
    {Q : Matrix m m 𝕜} (hQ : Q ∈ Matrix.unitaryGroup m 𝕜) (A : Matrix m n 𝕜) :
    ‖Q * A‖ = ‖A‖ :=
  frobenius_mul_of_isUnitaryCols (Matrix.IsUnitaryCols.of_mem_unitaryGroup hQ) A

/-- Right multiplication by a unitary matrix preserves the Frobenius norm. -/
theorem frobenius_mul_unitary {m n 𝕜 : Type*} [RCLike 𝕜] [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m n 𝕜) {Q : Matrix n n 𝕜} (hQ : Q ∈ Matrix.unitaryGroup n 𝕜) :
    ‖A * Q‖ = ‖A‖ := by
  have hQstar : Qᴴ ∈ Matrix.unitaryGroup n 𝕜 := by
    rw [← Matrix.star_eq_conjTranspose]; exact Unitary.star_mem hQ
  calc ‖A * Q‖ = ‖Qᴴ * Aᴴ‖ := by
        rw [← Matrix.conjTranspose_mul, Matrix.frobenius_norm_conjTranspose]
    _ = ‖Aᴴ‖ := frobenius_unitary_mul hQstar Aᴴ
    _ = ‖A‖ := Matrix.frobenius_norm_conjTranspose A

end FrobeniusSpectralCalculus

/-! ### 2. Index-Free Block Stacking and Splitting on `Fin n` -/

section BlockStacking

/-- Vertical block stacking directly into `Matrix (Fin n) (Fin d) α` of a top `r × d` block `Y`
and a bottom `(n - r) × d` block `Z`. -/
def vStackNat {n r d : ℕ} {α : Type*} (Y : Matrix (Fin r) (Fin d) α)
    (Z : Matrix (Fin (n - r)) (Fin d) α) : Matrix (Fin n) (Fin d) α :=
  Matrix.of fun (i : Fin n) (j : Fin d) ↦
    if h : (i : ℕ) < r then Y ⟨i, h⟩ j else Z ⟨(i : ℕ) - r, by omega⟩ j

/-- Definitional expansion of `vStackNat`. -/
theorem vStackNat_def {n r d : ℕ} {α : Type*} (Y : Matrix (Fin r) (Fin d) α)
    (Z : Matrix (Fin (n - r)) (Fin d) α) :
    vStackNat (n := n) Y Z =
      Matrix.of fun (i : Fin n) (j : Fin d) ↦
        if h : (i : ℕ) < r then Y ⟨i, h⟩ j else Z ⟨(i : ℕ) - r, by omega⟩ j := rfl

/-- Entrywise evaluation of `vStackNat`. -/
@[simp, grind =] theorem vStackNat_apply {n r d : ℕ} {α : Type*} (Y : Matrix (Fin r) (Fin d) α)
    (Z : Matrix (Fin (n - r)) (Fin d) α) (i : Fin n) (j : Fin d) :
    vStackNat (n := n) Y Z i j =
      if h : (i : ℕ) < r then Y ⟨i, h⟩ j else Z ⟨(i : ℕ) - r, by omega⟩ j := rfl

/-- Horizontal block stacking directly into `Matrix (Fin m) (Fin n) α` of a left `m × r` block
`P₁` and a right `m × (n - r)` block `P₂`. -/
def hStackNat {m n r : ℕ} {α : Type*} (P₁ : Matrix (Fin m) (Fin r) α)
    (P₂ : Matrix (Fin m) (Fin (n - r)) α) : Matrix (Fin m) (Fin n) α :=
  Matrix.of fun (i : Fin m) (j : Fin n) ↦
    if h : (j : ℕ) < r then P₁ i ⟨j, h⟩ else P₂ i ⟨(j : ℕ) - r, by omega⟩

/-- Definitional expansion of `hStackNat`. -/
theorem hStackNat_def {m n r : ℕ} {α : Type*} (P₁ : Matrix (Fin m) (Fin r) α)
    (P₂ : Matrix (Fin m) (Fin (n - r)) α) :
    hStackNat (n := n) P₁ P₂ =
      Matrix.of fun (i : Fin m) (j : Fin n) ↦
        if h : (j : ℕ) < r then P₁ i ⟨j, h⟩ else P₂ i ⟨(j : ℕ) - r, by omega⟩ := rfl

/-- Entrywise evaluation of `hStackNat`. -/
@[simp, grind =] theorem hStackNat_apply {m n r : ℕ} {α : Type*} (P₁ : Matrix (Fin m) (Fin r) α)
    (P₂ : Matrix (Fin m) (Fin (n - r)) α) (i : Fin m) (j : Fin n) :
    hStackNat (n := n) P₁ P₂ i j =
      if h : (j : ℕ) < r then P₁ i ⟨j, h⟩ else P₂ i ⟨(j : ℕ) - r, by omega⟩ := rfl

/-- Left `m × r` column subblock of `M : Matrix (Fin m) (Fin n) α` when `r ≤ n`. -/
def splitColLeft {m n : ℕ} {α : Type*} (r : ℕ) (hr : r ≤ n) (M : Matrix (Fin m) (Fin n) α) :
    Matrix (Fin m) (Fin r) α := M.submatrix id (Fin.castLE hr)

/-- Definitional expansion of `splitColLeft`. -/
theorem splitColLeft_def {m n : ℕ} {α : Type*} (r : ℕ) (hr : r ≤ n)
    (M : Matrix (Fin m) (Fin n) α) : splitColLeft r hr M = M.submatrix id (Fin.castLE hr) := rfl

/-- Entrywise evaluation of `splitColLeft`. -/
@[simp, grind =] theorem splitColLeft_apply {m n : ℕ} {α : Type*} (r : ℕ) (hr : r ≤ n)
    (M : Matrix (Fin m) (Fin n) α) (i : Fin m) (j : Fin r) :
    splitColLeft r hr M i j = M i (Fin.castLE hr j) := rfl

/-- Right `m × (n - r)` column subblock of `M : Matrix (Fin m) (Fin n) α`. -/
def splitColRight {m n : ℕ} {α : Type*} (r : ℕ) (M : Matrix (Fin m) (Fin n) α) :
    Matrix (Fin m) (Fin (n - r)) α :=
  Matrix.of fun (i : Fin m) (j : Fin (n - r)) ↦ M i ⟨r + j, by omega⟩

/-- Definitional expansion of `splitColRight`. -/
theorem splitColRight_def {m n : ℕ} {α : Type*} (r : ℕ) (M : Matrix (Fin m) (Fin n) α) :
    splitColRight r M = Matrix.of fun (i : Fin m) (j : Fin (n - r)) ↦ M i ⟨r + j, by omega⟩ := rfl

/-- Entrywise evaluation of `splitColRight`. -/
@[simp, grind =] theorem splitColRight_apply {m n : ℕ} {α : Type*} (r : ℕ)
    (M : Matrix (Fin m) (Fin n) α) (i : Fin m) (j : Fin (n - r)) :
    splitColRight r M i j = M i ⟨r + j, by omega⟩ := rfl

/-- Top `r × d` row subblock of `M : Matrix (Fin n) (Fin d) α` when `r ≤ n`. -/
def splitRowTop {n d : ℕ} {α : Type*} (r : ℕ) (hr : r ≤ n) (M : Matrix (Fin n) (Fin d) α) :
    Matrix (Fin r) (Fin d) α := M.submatrix (Fin.castLE hr) id

/-- Definitional expansion of `splitRowTop`. -/
theorem splitRowTop_def {n d : ℕ} {α : Type*} (r : ℕ) (hr : r ≤ n)
    (M : Matrix (Fin n) (Fin d) α) : splitRowTop r hr M = M.submatrix (Fin.castLE hr) id := rfl

/-- Entrywise evaluation of `splitRowTop`. -/
@[simp, grind =] theorem splitRowTop_apply {n d : ℕ} {α : Type*} (r : ℕ) (hr : r ≤ n)
    (M : Matrix (Fin n) (Fin d) α) (i : Fin r) (j : Fin d) :
    splitRowTop r hr M i j = M (Fin.castLE hr i) j := rfl

/-- Bottom `(n - r) × d` row subblock of `M : Matrix (Fin n) (Fin d) α`. -/
def splitRowBot {n d : ℕ} {α : Type*} (r : ℕ) (M : Matrix (Fin n) (Fin d) α) :
    Matrix (Fin (n - r)) (Fin d) α :=
  Matrix.of fun (i : Fin (n - r)) (j : Fin d) ↦ M ⟨r + i, by omega⟩ j

/-- Definitional expansion of `splitRowBot`. -/
theorem splitRowBot_def {n d : ℕ} {α : Type*} (r : ℕ) (M : Matrix (Fin n) (Fin d) α) :
    splitRowBot r M = Matrix.of fun (i : Fin (n - r)) (j : Fin d) ↦ M ⟨r + i, by omega⟩ j := rfl

/-- Entrywise evaluation of `splitRowBot`. -/
@[simp, grind =] theorem splitRowBot_apply {n d : ℕ} {α : Type*} (r : ℕ)
    (M : Matrix (Fin n) (Fin d) α) (i : Fin (n - r)) (j : Fin d) :
    splitRowBot r M i j = M ⟨r + i, by omega⟩ j := rfl

/-- Reassembling the left and right column splits recovers the original matrix when `r ≤ n`. -/
@[simp, grind =] theorem hStackNat_splitCol {m n : ℕ} {α : Type*} (r : ℕ) (hr : r ≤ n)
    (M : Matrix (Fin m) (Fin n) α) :
    hStackNat (n := n) (splitColLeft r hr M) (splitColRight r M) = M := by
  ext i j; rw [hStackNat_apply]; split_ifs with h
  · rfl
  · simp only [splitColRight_apply]; congr 1; ext; dsimp; omega

/-- Reassembling the top and bottom row splits recovers the original matrix when `r ≤ n`. -/
@[simp, grind =] theorem vStackNat_splitRow {n d : ℕ} {α : Type*} (r : ℕ) (hr : r ≤ n)
    (M : Matrix (Fin n) (Fin d) α) :
    vStackNat (n := n) (splitRowTop r hr M) (splitRowBot r M) = M := by
  ext i j; rw [vStackNat_apply]; split_ifs with h
  · rfl
  · simp only [splitRowBot_apply]; congr 1; ext; dsimp; omega

/-- Extracting the top `r` rows of `vStackNat Y Z` recovers `Y` when `r ≤ n`. -/
@[simp, grind =] theorem splitRowTop_vStackNat {n r d : ℕ} {α : Type*} (hr : r ≤ n)
    (Y : Matrix (Fin r) (Fin d) α) (Z : Matrix (Fin (n - r)) (Fin d) α) :
    splitRowTop r hr (vStackNat (n := n) Y Z) = Y := by
  ext i j; rw [splitRowTop_apply, vStackNat_apply]; split_ifs with h
  · rfl
  · exact False.elim (h i.isLt)

/-- Extracting the bottom `n - r` rows of `vStackNat Y Z` recovers `Z` when `r ≤ n`. -/
@[simp, grind =] theorem splitRowBot_vStackNat {n r d : ℕ} {α : Type*} (hr : r ≤ n)
    (Y : Matrix (Fin r) (Fin d) α) (Z : Matrix (Fin (n - r)) (Fin d) α) :
    splitRowBot r (vStackNat (n := n) Y Z) = Z := by
  ext i j; rw [splitRowBot_apply, vStackNat_apply]; split_ifs with h
  · exfalso; dsimp at h; omega
  · congr 1; ext; dsimp; omega

/-- Conjugate-transposing a vertically stacked matrix yields a horizontally stacked matrix. -/
@[simp, grind =] theorem conjTranspose_vStackNat {n r d : ℕ} {α : Type*} [Star α]
    (Y : Matrix (Fin r) (Fin d) α) (Z : Matrix (Fin (n - r)) (Fin d) α) :
    (vStackNat (n := n) Y Z)ᴴ = hStackNat (n := n) Yᴴ Zᴴ := by
  ext i j; rw [Matrix.conjTranspose_apply, vStackNat_apply, hStackNat_apply]; split_ifs <;> rfl

/-- Conjugate-transposing a horizontally stacked matrix yields a vertically stacked matrix. -/
@[simp, grind =] theorem conjTranspose_hStackNat {m n r : ℕ} {α : Type*} [Star α]
    (P₁ : Matrix (Fin m) (Fin r) α) (P₂ : Matrix (Fin m) (Fin (n - r)) α) :
    (hStackNat (n := n) P₁ P₂)ᴴ = vStackNat (n := n) P₁ᴴ P₂ᴴ := by
  ext i j; rw [Matrix.conjTranspose_apply, hStackNat_apply, vStackNat_apply]; split_ifs <;> rfl

private lemma sum_fin_split {n r : ℕ} (hr : r ≤ n) {β : Type*} [AddCommMonoid β] (f : Fin n → β) :
    ∑ k : Fin n, f k =
      (∑ k : Fin r, f (Fin.castLE hr k)) + (∑ k : Fin (n - r), f ⟨r + k, by omega⟩) := by
  let e : Fin r ⊕ Fin (n - r) ≃ Fin n := finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hr))
  rw [← Equiv.sum_comp e f, Fintype.sum_sum_type]
  rfl

/-- Block matrix product identity `hStackNat P₁ P₂ * vStackNat Y Z = P₁ * Y + P₂ * Z` (`r ≤ n`). -/
theorem hStackNat_mul_vStackNat {m n r d : ℕ} {α : Type*} [Semiring α] (hr : r ≤ n)
    (P₁ : Matrix (Fin m) (Fin r) α) (P₂ : Matrix (Fin m) (Fin (n - r)) α)
    (Y : Matrix (Fin r) (Fin d) α) (Z : Matrix (Fin (n - r)) (Fin d) α) :
    hStackNat (n := n) P₁ P₂ * vStackNat (n := n) Y Z = P₁ * Y + P₂ * Z := by
  ext i j
  rw [Matrix.mul_apply, Matrix.add_apply, Matrix.mul_apply, Matrix.mul_apply, sum_fin_split hr]
  congr 1
  · refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [hStackNat_apply, vStackNat_apply]; split_ifs with hk
    · rfl
    · exact False.elim (hk k.isLt)
  · refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [hStackNat_apply, vStackNat_apply]; split_ifs with hk
    · exfalso; dsimp at hk; omega
    · have hidx : (⟨r + (k : ℕ) - r, by omega⟩ : Fin (n - r)) = k := by ext; dsimp; omega
      rw [hidx]

/-- Pythagorean squared Frobenius norm identity for vertical block stacking on `Fin n`. -/
theorem frobenius_vStackNat_sq {n r d : ℕ} {𝕜 : Type*} [RCLike 𝕜] (hr : r ≤ n)
    (Y : Matrix (Fin r) (Fin d) 𝕜) (Z : Matrix (Fin (n - r)) (Fin d) 𝕜) :
    ‖vStackNat (n := n) Y Z‖ ^ 2 = ‖Y‖ ^ 2 + ‖Z‖ ^ 2 := by
  rw [frobenius_norm_sq_eq_sum, frobenius_norm_sq_eq_sum, frobenius_norm_sq_eq_sum,
    sum_fin_split hr]
  congr 1
  · refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [vStackNat_apply]; split_ifs with hi
    · rfl
    · exact False.elim (hi i.isLt)
  · refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [vStackNat_apply]; split_ifs with hi
    · exfalso; dsimp at hi; omega
    · have hidx : (⟨r + (i : ℕ) - r, by omega⟩ : Fin (n - r)) = i := by ext; dsimp; omega
      rw [hidx]

/-- Pythagorean squared Frobenius norm identity for horizontal block stacking on `Fin n`. -/
theorem frobenius_hStackNat_sq {m n r : ℕ} {𝕜 : Type*} [RCLike 𝕜] (hr : r ≤ n)
    (P₁ : Matrix (Fin m) (Fin r) 𝕜) (P₂ : Matrix (Fin m) (Fin (n - r)) 𝕜) :
    ‖hStackNat (n := n) P₁ P₂‖ ^ 2 = ‖P₁‖ ^ 2 + ‖P₂‖ ^ 2 := by
  rw [← Matrix.frobenius_norm_conjTranspose (hStackNat (n := n) P₁ P₂), conjTranspose_hStackNat,
    frobenius_vStackNat_sq hr, Matrix.frobenius_norm_conjTranspose,
    Matrix.frobenius_norm_conjTranspose]

end BlockStacking

/-! ### 3. Equality-Constrained Least Squares and the QR Closed-Form Solution -/

section QRClosedForm

/-- A matrix `X : Matrix (Fin n) (Fin d) 𝕜` solves the equality-constrained least-squares (LSE)
problem for `(A, B, C, D)` if `C * X = D` and `‖A * X - B‖_F ≤ ‖A * Y - B‖_F` whenever
`C * Y = D`. -/
def IsLSESol {m n p d : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    (A : Matrix (Fin m) (Fin n) 𝕜) (B : Matrix (Fin m) (Fin d) 𝕜)
    (C : Matrix (Fin p) (Fin n) 𝕜) (D : Matrix (Fin p) (Fin d) 𝕜)
    (X : Matrix (Fin n) (Fin d) 𝕜) : Prop :=
  C * X = D ∧ ∀ Y : Matrix (Fin n) (Fin d) 𝕜, C * Y = D → ‖A * X - B‖ ≤ ‖A * Y - B‖

/-- Definitional expansion of `IsLSESol`. -/
theorem isLSESol_def {m n p d : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    (A : Matrix (Fin m) (Fin n) 𝕜) (B : Matrix (Fin m) (Fin d) 𝕜)
    (C : Matrix (Fin p) (Fin n) 𝕜) (D : Matrix (Fin p) (Fin d) 𝕜)
    (X : Matrix (Fin n) (Fin d) 𝕜) :
    IsLSESol A B C D X ↔
      C * X = D ∧ ∀ Y : Matrix (Fin n) (Fin d) 𝕜, C * Y = D → ‖A * X - B‖ ≤ ‖A * Y - B‖ := Iff.rfl

/-- Simplification characterization of `IsLSESol`. -/
@[simp, grind =] theorem isLSESol_iff {m n p d : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    {A : Matrix (Fin m) (Fin n) 𝕜} {B : Matrix (Fin m) (Fin d) 𝕜}
    {C : Matrix (Fin p) (Fin n) 𝕜} {D : Matrix (Fin p) (Fin d) 𝕜}
    {X : Matrix (Fin n) (Fin d) 𝕜} :
    IsLSESol A B C D X ↔
      C * X = D ∧ ∀ Y : Matrix (Fin n) (Fin d) 𝕜, C * Y = D → ‖A * X - B‖ ≤ ‖A * Y - B‖ := Iff.rfl

/-- A matrix `X` is a minimum-Frobenius-norm LSE solution for `(A, B, C, D)` if `X` solves the LSE
problem and has minimum Frobenius norm among all LSE solutions. -/
def IsMinNormLSESol {m n p d : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    (A : Matrix (Fin m) (Fin n) 𝕜) (B : Matrix (Fin m) (Fin d) 𝕜)
    (C : Matrix (Fin p) (Fin n) 𝕜) (D : Matrix (Fin p) (Fin d) 𝕜)
    (X : Matrix (Fin n) (Fin d) 𝕜) : Prop :=
  IsLSESol A B C D X ∧ ∀ Y : Matrix (Fin n) (Fin d) 𝕜, IsLSESol A B C D Y → ‖X‖ ≤ ‖Y‖

/-- Definitional expansion of `IsMinNormLSESol`. -/
theorem isMinNormLSESol_def {m n p d : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    (A : Matrix (Fin m) (Fin n) 𝕜) (B : Matrix (Fin m) (Fin d) 𝕜)
    (C : Matrix (Fin p) (Fin n) 𝕜) (D : Matrix (Fin p) (Fin d) 𝕜)
    (X : Matrix (Fin n) (Fin d) 𝕜) :
    IsMinNormLSESol A B C D X ↔
      IsLSESol A B C D X ∧ ∀ Y : Matrix (Fin n) (Fin d) 𝕜, IsLSESol A B C D Y → ‖X‖ ≤ ‖Y‖ := Iff.rfl

/-- Simplification characterization of `IsMinNormLSESol`. -/
@[simp, grind =] theorem isMinNormLSESol_iff {m n p d : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    {A : Matrix (Fin m) (Fin n) 𝕜} {B : Matrix (Fin m) (Fin d) 𝕜}
    {C : Matrix (Fin p) (Fin n) 𝕜} {D : Matrix (Fin p) (Fin d) 𝕜}
    {X : Matrix (Fin n) (Fin d) 𝕜} :
    IsMinNormLSESol A B C D X ↔
      IsLSESol A B C D X ∧ ∀ Y : Matrix (Fin n) (Fin d) 𝕜, IsLSESol A B C D Y → ‖X‖ ≤ ‖Y‖ := Iff.rfl

/-- The QR closed-form solution `Q * [(Rᴴ)⁻¹ * D; P₂⁺ * (B - P₁ * ((Rᴴ)⁻¹ * D))]` for the
equality-constrained matrix least-squares problem. -/
noncomputable def qrLSESol {m n p d : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    (Q : Matrix (Fin n) (Fin n) 𝕜) (R : Matrix (Fin p) (Fin p) 𝕜)
    (P₁ : Matrix (Fin m) (Fin p) 𝕜) (P₂ : Matrix (Fin m) (Fin (n - p)) 𝕜)
    (B : Matrix (Fin m) (Fin d) 𝕜) (D : Matrix (Fin p) (Fin d) 𝕜) :
    Matrix (Fin n) (Fin d) 𝕜 :=
  Q * vStackNat (n := n) ((Rᴴ)⁻¹ * D) (P₂.pinv * (B - P₁ * ((Rᴴ)⁻¹ * D)))

/-- Definitional expansion of `qrLSESol`. -/
theorem qrLSESol_def {m n p d : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    (Q : Matrix (Fin n) (Fin n) 𝕜) (R : Matrix (Fin p) (Fin p) 𝕜)
    (P₁ : Matrix (Fin m) (Fin p) 𝕜) (P₂ : Matrix (Fin m) (Fin (n - p)) 𝕜)
    (B : Matrix (Fin m) (Fin d) 𝕜) (D : Matrix (Fin p) (Fin d) 𝕜) :
    qrLSESol Q R P₁ P₂ B D =
      Q * vStackNat (n := n) ((Rᴴ)⁻¹ * D) (P₂.pinv * (B - P₁ * ((Rᴴ)⁻¹ * D))) := rfl

private lemma frobenius_pinv_residual_sq {m k d 𝕜 : Type*} [RCLike 𝕜] [Fintype m] [Fintype k]
    [Fintype d] (P : Matrix m k 𝕜) (M : Matrix m d 𝕜) (Z : Matrix k d 𝕜) :
    ‖P * Z - M‖ ^ 2 = ‖P * (Z - P.pinv * M)‖ ^ 2 + ‖M - P * (P.pinv * M)‖ ^ 2 := by
  have hsplit : P * Z - M = P * (Z - P.pinv * M) - (M - P * (P.pinv * M)) := by
    simp only [Matrix.mul_sub]; abel
  have hP0 : Pᴴ * (M - P * (P.pinv * M)) = 0 := by
    calc Pᴴ * (M - P * (P.pinv * M))
        = Pᴴ * M - Pᴴ * P * P.pinv * M := by simp only [Matrix.mul_sub, Matrix.mul_assoc]
      _ = 0 := by rw [Matrix.conjTranspose_mul_self_mul_pinv, sub_self]
  have horth : ⟪P * (Z - P.pinv * M), M - P * (P.pinv * M)⟫_𝕜 = 0 := by
    rw [Matrix.frobenius_inner_eq_trace_conjTranspose_mul]
    have hmul : (P * (Z - P.pinv * M))ᴴ * (M - P * (P.pinv * M)) = 0 := by
      calc (P * (Z - P.pinv * M))ᴴ * (M - P * (P.pinv * M))
          = (Z - P.pinv * M)ᴴ * (Pᴴ * (M - P * (P.pinv * M))) := by
              rw [Matrix.conjTranspose_mul, Matrix.mul_assoc]
        _ = 0 := by rw [hP0, Matrix.mul_zero]
    rw [hmul, Matrix.trace_zero]
  rw [hsplit, sub_eq_add_neg, sq,
    norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (𝕜 := 𝕜) _ _
      (by rw [inner_neg_right, horth, neg_zero]),
    norm_neg, ← sq, ← sq]

private lemma frobenius_pinv_min_norm_sq {m k d 𝕜 : Type*} [RCLike 𝕜] [Fintype m] [Fintype k]
    [Fintype d] (P : Matrix m k 𝕜) (M : Matrix m d 𝕜) {Z : Matrix k d 𝕜}
    (hZ : P * Z = P * P.pinv * M) :
    ‖Z‖ ^ 2 = ‖P.pinv * M‖ ^ 2 + ‖Z - P.pinv * M‖ ^ 2 := by
  have hsplit : Z = P.pinv * M + (Z - P.pinv * M) := (add_sub_cancel _ _).symm
  have hP : P.pinvᴴ = P.pinvᴴ * (P.pinv * P) := by
    have h := congrArg Matrix.conjTranspose (Matrix.pinv_mul_self_mul_pinv P)
    rw [Matrix.conjTranspose_mul, (Matrix.isHermitian_pinv_mul P).eq] at h
    exact h.symm
  have horth : ⟪P.pinv * M, Z - P.pinv * M⟫_𝕜 = 0 := by
    rw [Matrix.frobenius_inner_eq_trace_conjTranspose_mul]
    have hmul : (P.pinv * M)ᴴ * (Z - P.pinv * M) = 0 := by
      calc (P.pinv * M)ᴴ * (Z - P.pinv * M)
          = Mᴴ * P.pinvᴴ * (Z - P.pinv * M) := by rw [Matrix.conjTranspose_mul]
        _ = Mᴴ * (P.pinvᴴ * (P.pinv * P)) * (Z - P.pinv * M) := by
              conv_lhs => enter [1, 2]; rw [hP]
        _ = Mᴴ * P.pinvᴴ * P.pinv * (P * Z - P * P.pinv * M) := by
              simp only [Matrix.mul_sub, Matrix.mul_assoc]
        _ = 0 := by rw [hZ, sub_self, Matrix.mul_zero]
    rw [hmul, Matrix.trace_zero]
  conv_lhs => rw [hsplit]
  rw [sq, norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (𝕜 := 𝕜) _ _ horth, ← sq, ← sq]

private lemma frobenius_pinv_ls_opt {m k d 𝕜 : Type*} [RCLike 𝕜] [Fintype m] [Fintype k]
    [Fintype d] (P : Matrix m k 𝕜) (M : Matrix m d 𝕜) :
    (∀ Z : Matrix k d 𝕜, ‖P * (P.pinv * M) - M‖ ≤ ‖P * Z - M‖) ∧
      ∀ Z : Matrix k d 𝕜,
        ‖P * Z - M‖ ≤ ‖P * (P.pinv * M) - M‖ → P * Z = P * P.pinv * M := by
  refine ⟨fun Z ↦ ?_, fun Z hle ↦ ?_⟩
  · refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    rw [frobenius_pinv_residual_sq P M (P.pinv * M), frobenius_pinv_residual_sq P M Z, sub_self,
      Matrix.mul_zero, norm_zero, zero_pow two_ne_zero, zero_add]
    exact le_add_of_nonneg_left (sq_nonneg _)
  · have hsq := pow_le_pow_left₀ (norm_nonneg _) hle 2
    rw [frobenius_pinv_residual_sq P M Z, frobenius_pinv_residual_sq P M (P.pinv * M), sub_self,
      Matrix.mul_zero, norm_zero, zero_pow two_ne_zero, zero_add] at hsq
    have h0 : ‖P * (Z - P.pinv * M)‖ = 0 :=
      le_antisymm (by nlinarith [norm_nonneg (P * (Z - P.pinv * M))]) (norm_nonneg _)
    have hsub := norm_eq_zero.mp h0
    rw [Matrix.mul_sub, sub_eq_zero] at hsub
    exact hsub.trans (Matrix.mul_assoc P P.pinv M).symm

/-- If `C : Matrix (Fin p) (Fin n) 𝕜` has full row rank `C.rank = p`, then `p ≤ n` and `Cᴴ` admits
a QR factorization `Cᴴ = Q * vStackNat R 0` with `Q ∈ Matrix.unitaryGroup (Fin n) 𝕜` and `R`
upper triangular and invertible (`IsUnit R`). -/
theorem exists_qr_conjTranspose_of_fullRowRank {p n : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    {C : Matrix (Fin p) (Fin n) 𝕜} (hC : C.rank = p) :
    p ≤ n ∧ ∃ (Q : Matrix (Fin n) (Fin n) 𝕜) (R : Matrix (Fin p) (Fin p) 𝕜),
      Q ∈ Matrix.unitaryGroup (Fin n) 𝕜 ∧ R.IsUpperTriangular ∧ IsUnit R ∧
      Cᴴ = Q * vStackNat (n := n) R 0 := by
  have hp : p ≤ n := by
    calc p = C.rank := hC.symm
      _ ≤ Fintype.card (Fin n) := C.rank_le_card_width
      _ = n := Fintype.card_fin n
  refine ⟨hp, ?_⟩
  obtain ⟨Q, hQ, R_full, hR_trap, -, hQR_full⟩ := Matrix.exists_qr_factorization Cᴴ
  let R : Matrix (Fin p) (Fin p) 𝕜 := splitRowTop p hp R_full
  have hbot : splitRowBot p R_full = 0 := by
    ext i j; rw [splitRowBot_apply, Matrix.zero_apply]
    exact Matrix.isUpperTrapezoidal_iff.mp hR_trap _ _ (by dsimp; omega)
  have hR_stack : R_full = vStackNat (n := n) R 0 := by
    calc R_full = vStackNat (n := n) (splitRowTop p hp R_full) (splitRowBot p R_full) :=
          (vStackNat_splitRow p hp R_full).symm
      _ = vStackNat (n := n) R 0 := by rw [hbot]
  have hR_tri : R.IsUpperTriangular := fun i j hij ↦
    Matrix.isUpperTrapezoidal_iff.mp hR_trap _ _ (by simpa using hij)
  have hQR : Cᴴ = Q * vStackNat (n := n) R 0 := hQR_full.trans (congrArg (Q * ·) hR_stack)
  have hR_unit : IsUnit R := by
    let E : Matrix (Fin n) (Fin p) 𝕜 :=
      vStackNat (n := n) (1 : Matrix (Fin p) (Fin p) 𝕜) (0 : Matrix (Fin (n - p)) (Fin p) 𝕜)
    have hER : E * R = vStackNat (n := n) R 0 := by
      ext i j; rw [Matrix.mul_apply, vStackNat_apply]; split_ifs with hi
      · simp [E, vStackNat_apply, hi, Matrix.one_apply]
      · simp [E, vStackNat_apply, hi]
    have hrank_le : p ≤ R.rank := by
      calc p = Cᴴ.rank := hC.symm.trans C.rank_conjTranspose.symm
        _ = ((Q * E) * R).rank := by rw [hQR, ← hER, Matrix.mul_assoc]
        _ ≤ R.rank := Matrix.rank_mul_le_right (Q * E) R
    have hrank_eq : R.rank = Fintype.card (Fin p) := by
      have hle : R.rank ≤ p := by simpa using R.rank_le_card_width
      rw [Fintype.card_fin]; omega
    exact R.mulVec_surjective_iff_isUnit.mp (R.mulVec_surjective_iff_rank_eq_card.mpr hrank_eq)
  exact ⟨Q, R, hQ, hR_tri, hR_unit, hQR⟩

private lemma qr_lse_core {m n p d : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    (A : Matrix (Fin m) (Fin n) 𝕜) (B : Matrix (Fin m) (Fin d) 𝕜)
    (C : Matrix (Fin p) (Fin n) 𝕜) (D : Matrix (Fin p) (Fin d) 𝕜)
    {Q : Matrix (Fin n) (Fin n) 𝕜} {R : Matrix (Fin p) (Fin p) 𝕜}
    {P₁ : Matrix (Fin m) (Fin p) 𝕜} {P₂ : Matrix (Fin m) (Fin (n - p)) 𝕜}
    (hC : C.rank = p) (hQ : Q ∈ Matrix.unitaryGroup (Fin n) 𝕜)
    (hR_tri : R.IsUpperTriangular) (hR : IsUnit R)
    (hQR : Cᴴ = Q * vStackNat (n := n) R 0)
    (hAQ : A * Q = hStackNat (n := n) P₁ P₂) :
    IsMinNormLSESol A B C D (qrLSESol Q R P₁ P₂ B D) ∧
      ∀ X : Matrix (Fin n) (Fin d) 𝕜,
        IsMinNormLSESol A B C D X → X = qrLSESol Q R P₁ P₂ B D := by
  have hp : p ≤ n := (exists_qr_conjTranspose_of_fullRowRank hC).1
  have hQ_left : Qᴴ * Q = 1 := by
    simpa only [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp hQ
  have hQ_right : Q * Qᴴ = 1 := by
    simpa only [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp hQ
  have hR_det_ne : (∏ i : Fin p, R i i) ≠ 0 := by
    rw [← Matrix.det_of_isUpperTriangular hR_tri]
    exact ((Matrix.isUnit_iff_isUnit_det R).mp hR).ne_zero
  have hRH_det : IsUnit Rᴴ.det := by
    rw [Matrix.det_conjTranspose, Matrix.det_of_isUpperTriangular hR_tri]
    exact (star_ne_zero.mpr hR_det_ne).isUnit
  have hCQ : C * Q = hStackNat (n := n) Rᴴ 0 := by
    have hC_eq : C = hStackNat (n := n) Rᴴ 0 * Qᴴ := by
      simpa only [Matrix.conjTranspose_conjTranspose, Matrix.conjTranspose_mul,
        conjTranspose_vStackNat, Matrix.conjTranspose_zero] using congrArg Matrix.conjTranspose hQR
    rw [hC_eq, Matrix.mul_assoc, hQ_left, Matrix.mul_one]
  let Y₀ : Matrix (Fin p) (Fin d) 𝕜 := (Rᴴ)⁻¹ * D
  let M : Matrix (Fin m) (Fin d) 𝕜 := B - P₁ * Y₀
  let Z₀ : Matrix (Fin (n - p)) (Fin d) 𝕜 := P₂.pinv * M
  let X₀ : Matrix (Fin n) (Fin d) 𝕜 := qrLSESol Q R P₁ P₂ B D
  have hX₀_def : X₀ = Q * vStackNat (n := n) Y₀ Z₀ := rfl
  have hX_split : ∀ X : Matrix (Fin n) (Fin d) 𝕜,
      X = Q * vStackNat (n := n) (splitRowTop p hp (Qᴴ * X)) (splitRowBot p (Qᴴ * X)) := fun X ↦ by
    rw [vStackNat_splitRow p hp, ← Matrix.mul_assoc, hQ_right, Matrix.one_mul]
  have hfeas_iff : ∀ X : Matrix (Fin n) (Fin d) 𝕜,
      C * X = D ↔ splitRowTop p hp (Qᴴ * X) = Y₀ := fun X ↦ by
    have hCX : C * X = Rᴴ * splitRowTop p hp (Qᴴ * X) := by
      conv_lhs => rw [hX_split X, ← Matrix.mul_assoc, hCQ, hStackNat_mul_vStackNat hp,
        Matrix.zero_mul, add_zero]
    rw [hCX]
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · calc splitRowTop p hp (Qᴴ * X)
          = ((Rᴴ)⁻¹ * Rᴴ) * splitRowTop p hp (Qᴴ * X) := by
              rw [Matrix.nonsing_inv_mul Rᴴ hRH_det, Matrix.one_mul]
        _ = Y₀ := by rw [Matrix.mul_assoc, h]
    · rw [h]; dsimp only [Y₀]; rw [← Matrix.mul_assoc, Matrix.mul_nonsing_inv Rᴴ hRH_det,
        Matrix.one_mul]
  have hres_eq : ∀ {X : Matrix (Fin n) (Fin d) 𝕜}, C * X = D →
      A * X - B = P₂ * splitRowBot p (Qᴴ * X) - M := fun {X} hX ↦ by
    conv_lhs => rw [hX_split X, ← Matrix.mul_assoc, hAQ, hStackNat_mul_vStackNat hp,
      (hfeas_iff X).mp hX]
    dsimp only [M]; abel
  have hQHX₀ : Qᴴ * X₀ = vStackNat (n := n) Y₀ Z₀ := by
    rw [hX₀_def, ← Matrix.mul_assoc, hQ_left, Matrix.one_mul]
  have hX₀_feas : C * X₀ = D := by rw [hfeas_iff, hQHX₀, splitRowTop_vStackNat hp]
  have hX₀_bot : splitRowBot p (Qᴴ * X₀) = Z₀ := by rw [hQHX₀, splitRowBot_vStackNat hp]
  obtain ⟨hopt_le, hopt_eq⟩ := frobenius_pinv_ls_opt P₂ M
  have hX₀_lse : IsLSESol A B C D X₀ :=
    ⟨hX₀_feas, fun X hX ↦ by rw [hres_eq hX₀_feas, hX₀_bot, hres_eq hX]; exact hopt_le _⟩
  have hnorm_pyth : ∀ {X : Matrix (Fin n) (Fin d) 𝕜}, IsLSESol A B C D X →
      ‖X‖ ^ 2 = ‖X₀‖ ^ 2 + ‖splitRowBot p (Qᴴ * X) - Z₀‖ ^ 2 := fun {X} ⟨hXf, hXo⟩ ↦ by
    have hZ : P₂ * splitRowBot p (Qᴴ * X) = P₂ * P₂.pinv * M :=
      hopt_eq _ (by simpa only [hres_eq hXf, hres_eq hX₀_feas, hX₀_bot] using hXo X₀ hX₀_feas)
    have hXn : ‖X‖ ^ 2 = ‖Y₀‖ ^ 2 + ‖splitRowBot p (Qᴴ * X)‖ ^ 2 := by
      conv_lhs => rw [hX_split X, frobenius_unitary_mul hQ, frobenius_vStackNat_sq hp,
        (hfeas_iff X).mp hXf]
    have hX₀n : ‖X₀‖ ^ 2 = ‖Y₀‖ ^ 2 + ‖Z₀‖ ^ 2 := by
      rw [hX₀_def, frobenius_unitary_mul hQ, frobenius_vStackNat_sq hp]
    rw [hXn, frobenius_pinv_min_norm_sq P₂ M hZ, hX₀n]; dsimp only [Z₀]; ring
  refine ⟨⟨hX₀_lse, fun X hX ↦ (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    (hnorm_pyth hX ▸ le_add_of_nonneg_right (sq_nonneg _))⟩, fun X ⟨hXl, hXm⟩ ↦ ?_⟩
  have hle := pow_le_pow_left₀ (norm_nonneg _) (hXm X₀ hX₀_lse) 2
  rw [hnorm_pyth hXl] at hle
  have hZ_eq : splitRowBot p (Qᴴ * X) = Z₀ := sub_eq_zero.mp (norm_eq_zero.mp
    (le_antisymm (by nlinarith [norm_nonneg (splitRowBot p (Qᴴ * X) - Z₀)]) (norm_nonneg _)))
  calc X = Q * vStackNat (n := n) (splitRowTop p hp (Qᴴ * X)) (splitRowBot p (Qᴴ * X)) :=
        hX_split X
    _ = X₀ := by rw [(hfeas_iff X).mp hXl.1, hZ_eq, ← hX₀_def]

/-- Given a full-row-rank constraint matrix `C` (`C.rank = p`), any unitary QR factorization
`Cᴴ = Q * vStackNat R 0` with upper-triangular invertible `R`, and column partition
`A * Q = hStackNat P₁ P₂`, `qrLSESol Q R P₁ P₂ B D` is a minimum-Frobenius-norm LSE solution. -/
theorem isMinNormLSESol_qrLSESol {m n p d : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    (A : Matrix (Fin m) (Fin n) 𝕜) (B : Matrix (Fin m) (Fin d) 𝕜)
    (C : Matrix (Fin p) (Fin n) 𝕜) (D : Matrix (Fin p) (Fin d) 𝕜)
    {Q : Matrix (Fin n) (Fin n) 𝕜} {R : Matrix (Fin p) (Fin p) 𝕜}
    {P₁ : Matrix (Fin m) (Fin p) 𝕜} {P₂ : Matrix (Fin m) (Fin (n - p)) 𝕜}
    (hC : C.rank = p) (hQ : Q ∈ Matrix.unitaryGroup (Fin n) 𝕜)
    (hR_tri : R.IsUpperTriangular) (hR : IsUnit R)
    (hQR : Cᴴ = Q * vStackNat (n := n) R 0)
    (hAQ : A * Q = hStackNat (n := n) P₁ P₂) :
    IsMinNormLSESol A B C D (qrLSESol Q R P₁ P₂ B D) :=
  (qr_lse_core A B C D hC hQ hR_tri hR hQR hAQ).1

/-- Uniqueness characterization of `qrLSESol`: under `C.rank = p`, `X = qrLSESol Q R P₁ P₂ B D` if
and only if `X` is a minimum-Frobenius-norm LSE solution for `(A, B, C, D)`. -/
theorem eq_qrLSESol_iff_isMinNormLSESol {m n p d : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    (A : Matrix (Fin m) (Fin n) 𝕜) (B : Matrix (Fin m) (Fin d) 𝕜)
    (C : Matrix (Fin p) (Fin n) 𝕜) (D : Matrix (Fin p) (Fin d) 𝕜)
    {Q : Matrix (Fin n) (Fin n) 𝕜} {R : Matrix (Fin p) (Fin p) 𝕜}
    {P₁ : Matrix (Fin m) (Fin p) 𝕜} {P₂ : Matrix (Fin m) (Fin (n - p)) 𝕜}
    (hC : C.rank = p) (hQ : Q ∈ Matrix.unitaryGroup (Fin n) 𝕜)
    (hR_tri : R.IsUpperTriangular) (hR : IsUnit R)
    (hQR : Cᴴ = Q * vStackNat (n := n) R 0)
    (hAQ : A * Q = hStackNat (n := n) P₁ P₂)
    (X : Matrix (Fin n) (Fin d) 𝕜) :
    X = qrLSESol Q R P₁ P₂ B D ↔ IsMinNormLSESol A B C D X := by
  obtain ⟨hmin, huniq⟩ := qr_lse_core A B C D hC hQ hR_tri hR hQR hAQ
  exact ⟨fun h ↦ h ▸ hmin, huniq X⟩

/-- Symmetric uniqueness characterization `IsMinNormLSESol A B C D X ↔ X = qrLSESol Q R P₁ P₂ B D`
under full row rank of `C`. -/
theorem isMinNormLSESol_iff_eq_qrLSESol {m n p d : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    (A : Matrix (Fin m) (Fin n) 𝕜) (B : Matrix (Fin m) (Fin d) 𝕜)
    (C : Matrix (Fin p) (Fin n) 𝕜) (D : Matrix (Fin p) (Fin d) 𝕜)
    {Q : Matrix (Fin n) (Fin n) 𝕜} {R : Matrix (Fin p) (Fin p) 𝕜}
    {P₁ : Matrix (Fin m) (Fin p) 𝕜} {P₂ : Matrix (Fin m) (Fin (n - p)) 𝕜}
    (hC : C.rank = p) (hQ : Q ∈ Matrix.unitaryGroup (Fin n) 𝕜)
    (hR_tri : R.IsUpperTriangular) (hR : IsUnit R)
    (hQR : Cᴴ = Q * vStackNat (n := n) R 0)
    (hAQ : A * Q = hStackNat (n := n) P₁ P₂)
    (X : Matrix (Fin n) (Fin d) 𝕜) :
    IsMinNormLSESol A B C D X ↔ X = qrLSESol Q R P₁ P₂ B D :=
  (eq_qrLSESol_iff_isMinNormLSESol A B C D hC hQ hR_tri hR hQR hAQ X).symm

/-- **Unique minimum-Frobenius-norm QR solution of the complex LSE problem**: for
`A ∈ ℂ^{m × n}`, `B ∈ ℂ^{m × d}`, `C ∈ ℂ^{p × n}` of full row rank `p`, `D ∈ ℂ^{p × d}`, unitary
`Q ∈ ℂ^{n × n}`, nonsingular upper-triangular `R ∈ ℂ^{p × p}` with `Cᴴ = Q * [R; 0]`, and
partition `A * Q = [P₁, P₂]`, `X ∈ ℂ^{n × d}` is a minimum-norm LSE solution if and only if
`X = Q * [(Rᴴ)⁻¹ * D; P₂⁺ * (B - P₁ * ((Rᴴ)⁻¹ * D))]`. -/
theorem complex_lse_unique_minNorm_qr {m n p d : ℕ}
    (A : Matrix (Fin m) (Fin n) ℂ) (B : Matrix (Fin m) (Fin d) ℂ)
    (C : Matrix (Fin p) (Fin n) ℂ) (D : Matrix (Fin p) (Fin d) ℂ)
    (Q : Matrix (Fin n) (Fin n) ℂ) (R : Matrix (Fin p) (Fin p) ℂ)
    (P₁ : Matrix (Fin m) (Fin p) ℂ) (P₂ : Matrix (Fin m) (Fin (n - p)) ℂ)
    (hC : C.rank = p) (hQ : Q ∈ Matrix.unitaryGroup (Fin n) ℂ)
    (hR_tri : R.IsUpperTriangular) (hR : IsUnit R)
    (hQR : Cᴴ = Q * vStackNat (n := n) R 0)
    (hAQ : A * Q = hStackNat (n := n) P₁ P₂) :
    ∀ X : Matrix (Fin n) (Fin d) ℂ,
      IsMinNormLSESol A B C D X ↔ X = qrLSESol Q R P₁ P₂ B D :=
  isMinNormLSESol_iff_eq_qrLSESol A B C D hC hQ hR_tri hR hQR hAQ

end QRClosedForm

/-! ### 4. Null-Space Closed Form (`lseSol`) and Algebraic Identities -/

section NullSpaceClosedForm

/-- Orthogonal projector `1 - C.pinv * C` onto the null space of `C : Matrix (Fin p) (Fin n) 𝕜`. -/
noncomputable def lseNullProj {p n : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    (C : Matrix (Fin p) (Fin n) 𝕜) : Matrix (Fin n) (Fin n) 𝕜 := 1 - C.pinv * C

/-- Definitional expansion of `lseNullProj`. -/
theorem lseNullProj_def {p n : ℕ} {𝕜 : Type*} [RCLike 𝕜] (C : Matrix (Fin p) (Fin n) 𝕜) :
    lseNullProj C = 1 - C.pinv * C := rfl

/-- `lseNullProj C` agrees with `Matrix.nullSpaceProj C`. -/
theorem lseNullProj_eq_nullSpaceProj {p n : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    (C : Matrix (Fin p) (Fin n) 𝕜) : lseNullProj C = C.nullSpaceProj := rfl

/-- Auxiliary oblique constraint-solution operator `(1 - (A * lseNullProj C).pinv * A) * C.pinv`. -/
noncomputable def lseAuxL {m n p : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    (A : Matrix (Fin m) (Fin n) 𝕜) (C : Matrix (Fin p) (Fin n) 𝕜) : Matrix (Fin n) (Fin p) 𝕜 :=
  (1 - (A * lseNullProj C).pinv * A) * C.pinv

/-- Definitional expansion of `lseAuxL`. -/
theorem lseAuxL_def {m n p : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    (A : Matrix (Fin m) (Fin n) 𝕜) (C : Matrix (Fin p) (Fin n) 𝕜) :
    lseAuxL A C = (1 - (A * lseNullProj C).pinv * A) * C.pinv := rfl

/-- Mixed Frobenius–spectral conditioning factor `‖C‖_F * spectralNorm (lseAuxL A C)`. -/
noncomputable def lseCondA {m n p : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    (A : Matrix (Fin m) (Fin n) 𝕜) (C : Matrix (Fin p) (Fin n) 𝕜) : ℝ :=
  ‖C‖ * spectralNorm (lseAuxL A C)

/-- Definitional expansion of `lseCondA`. -/
theorem lseCondA_def {m n p : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    (A : Matrix (Fin m) (Fin n) 𝕜) (C : Matrix (Fin p) (Fin n) 𝕜) :
    lseCondA A C = ‖C‖ * spectralNorm (lseAuxL A C) := rfl

/-- Mixed Frobenius–spectral conditioning factor
`‖A‖_F * spectralNorm (A * lseNullProj C).pinv`. -/
noncomputable def lseCondB {m n p : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    (A : Matrix (Fin m) (Fin n) 𝕜) (C : Matrix (Fin p) (Fin n) 𝕜) : ℝ :=
  ‖A‖ * spectralNorm (A * lseNullProj C).pinv

/-- Definitional expansion of `lseCondB`. -/
theorem lseCondB_def {m n p : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    (A : Matrix (Fin m) (Fin n) 𝕜) (C : Matrix (Fin p) (Fin n) 𝕜) :
    lseCondB A C = ‖A‖ * spectralNorm (A * lseNullProj C).pinv := rfl

/-- Null-space closed-form LSE solution `lseAuxL A C * D + (A * lseNullProj C).pinv * B`. -/
noncomputable def lseSol {m n p d : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    (A : Matrix (Fin m) (Fin n) 𝕜) (B : Matrix (Fin m) (Fin d) 𝕜)
    (C : Matrix (Fin p) (Fin n) 𝕜) (D : Matrix (Fin p) (Fin d) 𝕜) : Matrix (Fin n) (Fin d) 𝕜 :=
  lseAuxL A C * D + (A * lseNullProj C).pinv * B

/-- Definitional expansion of `lseSol`. -/
theorem lseSol_def {m n p d : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    (A : Matrix (Fin m) (Fin n) 𝕜) (B : Matrix (Fin m) (Fin d) 𝕜)
    (C : Matrix (Fin p) (Fin n) 𝕜) (D : Matrix (Fin p) (Fin d) 𝕜) :
    lseSol A B C D = lseAuxL A C * D + (A * lseNullProj C).pinv * B := rfl

/-- Least-squares residual `B - A * lseSol A B C D` at the null-space closed-form LSE solution. -/
noncomputable def lseResidual {m n p d : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    (A : Matrix (Fin m) (Fin n) 𝕜) (B : Matrix (Fin m) (Fin d) 𝕜)
    (C : Matrix (Fin p) (Fin n) 𝕜) (D : Matrix (Fin p) (Fin d) 𝕜) : Matrix (Fin m) (Fin d) 𝕜 :=
  B - A * lseSol A B C D

/-- Definitional expansion of `lseResidual`. -/
theorem lseResidual_def {m n p d : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    (A : Matrix (Fin m) (Fin n) 𝕜) (B : Matrix (Fin m) (Fin d) 𝕜)
    (C : Matrix (Fin p) (Fin n) 𝕜) (D : Matrix (Fin p) (Fin d) 𝕜) :
    lseResidual A B C D = B - A * lseSol A B C D := rfl

/-- First-order relative forward-error sensitivity coefficient for the equality-constrained
least-squares problem `(A, B, C, D)`. -/
noncomputable def lseRelBoundCoeff {m n p d : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    (A : Matrix (Fin m) (Fin n) 𝕜) (B : Matrix (Fin m) (Fin d) 𝕜)
    (C : Matrix (Fin p) (Fin n) 𝕜) (D : Matrix (Fin p) (Fin d) 𝕜) : ℝ :=
  lseCondA A C * (‖D‖ / (‖C‖ * ‖lseSol A B C D‖) + 1) +
    lseCondB A C * (‖B‖ / (‖A‖ * ‖lseSol A B C D‖) + 1) +
    (lseCondB A C) ^ 2 * ((‖C‖ / ‖A‖) * spectralNorm (A * lseAuxL A C) + 1) *
      (‖lseResidual A B C D‖ / (‖A‖ * ‖lseSol A B C D‖))

/-- Definitional expansion of `lseRelBoundCoeff`. -/
theorem lseRelBoundCoeff_def {m n p d : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    (A : Matrix (Fin m) (Fin n) 𝕜) (B : Matrix (Fin m) (Fin d) 𝕜)
    (C : Matrix (Fin p) (Fin n) 𝕜) (D : Matrix (Fin p) (Fin d) 𝕜) :
    lseRelBoundCoeff A B C D =
      lseCondA A C * (‖D‖ / (‖C‖ * ‖lseSol A B C D‖) + 1) +
        lseCondB A C * (‖B‖ / (‖A‖ * ‖lseSol A B C D‖) + 1) +
        (lseCondB A C) ^ 2 * ((‖C‖ / ‖A‖) * spectralNorm (A * lseAuxL A C) + 1) *
          (‖lseResidual A B C D‖ / (‖A‖ * ‖lseSol A B C D‖)) := rfl

/-- `lseNullProj C` is Hermitian. -/
@[simp] theorem isHermitian_lseNullProj {p n : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    (C : Matrix (Fin p) (Fin n) 𝕜) : (lseNullProj C).IsHermitian :=
  Matrix.isHermitian_nullSpaceProj C

/-- Conjugate-transpose invariance of `lseNullProj C`. -/
@[simp, grind =] theorem conjTranspose_lseNullProj {p n : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    (C : Matrix (Fin p) (Fin n) 𝕜) : (lseNullProj C)ᴴ = lseNullProj C :=
  Matrix.conjTranspose_nullSpaceProj C

/-- Idempotence of `lseNullProj C`. -/
@[simp, grind =] theorem lseNullProj_mul_self {p n : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    (C : Matrix (Fin p) (Fin n) 𝕜) : lseNullProj C * lseNullProj C = lseNullProj C :=
  Matrix.nullSpaceProj_mul_self C

/-- `lseNullProj C` annihilates `C` on the right. -/
@[simp, grind =] theorem mul_lseNullProj_eq_zero {p n : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    (C : Matrix (Fin p) (Fin n) 𝕜) : C * lseNullProj C = 0 :=
  Matrix.mul_nullSpaceProj_eq_zero C

/-- `lseNullProj C` annihilates `Cᴴ` on the left. -/
@[simp, grind =] theorem lseNullProj_mul_conjTranspose {p n : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    (C : Matrix (Fin p) (Fin n) 𝕜) : lseNullProj C * Cᴴ = 0 :=
  Matrix.nullSpaceProj_mul_conjTranspose C

/-- `lseNullProj C` annihilates `C.pinv` on the left. -/
@[simp, grind =] theorem lseNullProj_mul_pinv {p n : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    (C : Matrix (Fin p) (Fin n) 𝕜) : lseNullProj C * C.pinv = 0 :=
  Matrix.nullSpaceProj_mul_pinv C

/-- Spectral `2`-norm bound `spectralNorm (lseNullProj C) ≤ 1`. -/
theorem spectralNorm_lseNullProj_le_one {p n : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    (C : Matrix (Fin p) (Fin n) 𝕜) : spectralNorm (lseNullProj C) ≤ 1 :=
  spectralNorm_le_one_of_isHermitian_idempotent (isHermitian_lseNullProj C)
    (lseNullProj_mul_self C)

/-- Unconditional orthogonality `C * (A * lseNullProj C).pinv = 0`. -/
@[simp, grind =] theorem mul_pinv_mul_lseNullProj_eq_zero {m n p : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    (A : Matrix (Fin m) (Fin n) 𝕜) (C : Matrix (Fin p) (Fin n) 𝕜) :
    C * (A * lseNullProj C).pinv = 0 := by
  refine Matrix.mul_pinv_eq_zero_of_mul_conjTranspose_eq_zero ?_
  rw [Matrix.conjTranspose_mul, conjTranspose_lseNullProj, ← Matrix.mul_assoc,
    mul_lseNullProj_eq_zero, Matrix.zero_mul]

/-- Unconditional invariance `lseNullProj C * (A * lseNullProj C).pinv = (A * lseNullProj C).pinv`.
-/
@[simp, grind =] theorem lseNullProj_mul_pinv_mul_lseNullProj {m n p : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    (A : Matrix (Fin m) (Fin n) 𝕜) (C : Matrix (Fin p) (Fin n) 𝕜) :
    lseNullProj C * (A * lseNullProj C).pinv = (A * lseNullProj C).pinv := by
  conv_lhs => enter [1]; rw [lseNullProj_def]
  rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc, mul_pinv_mul_lseNullProj_eq_zero,
    Matrix.mul_zero, sub_zero]

/-- Two-stage null-space projection form `C.pinv * D + (A * lseNullProj C).pinv * (B - A * C.pinv
* D)` of `lseSol`. -/
theorem lseSol_eq_pinv_add {m n p d : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    (A : Matrix (Fin m) (Fin n) 𝕜) (B : Matrix (Fin m) (Fin d) 𝕜)
    (C : Matrix (Fin p) (Fin n) 𝕜) (D : Matrix (Fin p) (Fin d) 𝕜) :
    lseSol A B C D = C.pinv * D + (A * lseNullProj C).pinv * (B - A * C.pinv * D) := by
  rw [lseSol_def, lseAuxL_def]
  simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_assoc]; abel

/-- Full row rank `C.rank = p` implies `C * C.pinv = 1`. -/
theorem mul_pinv_eq_one_of_fullRowRank {p n : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    {C : Matrix (Fin p) (Fin n) 𝕜} (hC : C.rank = p) : C * C.pinv = 1 := by
  have hcard : C.rank = Fintype.card (Fin p) := hC.trans (Fintype.card_fin p).symm
  have hunit : IsUnit (C * Cᴴ) :=
    (Matrix.isUnit_self_mul_conjTranspose_iff_rank_eq_card C).mpr hcard
  have hvec : Function.Injective C.vecMul :=
    (Matrix.isUnit_self_mul_conjTranspose_iff_vecMul_injective C).mp hunit
  rw [Matrix.pinv_eq_of_vecMul_injective hvec, ← Matrix.mul_assoc,
    Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hunit)]

/-- Under full row rank `C.rank = p`, `C * lseAuxL A C = 1`. -/
theorem mul_lseAuxL_eq_one {m n p : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    (A : Matrix (Fin m) (Fin n) 𝕜) {C : Matrix (Fin p) (Fin n) 𝕜} (hC : C.rank = p) :
    C * lseAuxL A C = 1 := by
  rw [lseAuxL_def, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, ← Matrix.mul_assoc C,
    ← Matrix.mul_assoc C, mul_pinv_mul_lseNullProj_eq_zero, Matrix.zero_mul, Matrix.zero_mul,
    sub_zero, mul_pinv_eq_one_of_fullRowRank hC]

/-- Under full row rank `C.rank = p`, `C * lseSol A B C D = D`. -/
theorem mul_lseSol_eq {m n p d : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    (A : Matrix (Fin m) (Fin n) 𝕜) (B : Matrix (Fin m) (Fin d) 𝕜)
    {C : Matrix (Fin p) (Fin n) 𝕜} (D : Matrix (Fin p) (Fin d) 𝕜) (hC : C.rank = p) :
    C * lseSol A B C D = D := by
  rw [lseSol_def, Matrix.mul_add, ← Matrix.mul_assoc, mul_lseAuxL_eq_one A hC, Matrix.one_mul,
    ← Matrix.mul_assoc, mul_pinv_mul_lseNullProj_eq_zero, Matrix.zero_mul, add_zero]

/-- Residual orthogonality `(A * lseNullProj C).pinv * lseResidual A B C D = 0`. -/
@[simp, grind =] theorem pinv_mul_lseResidual_eq_zero {m n p d : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    (A : Matrix (Fin m) (Fin n) 𝕜) (B : Matrix (Fin m) (Fin d) 𝕜)
    (C : Matrix (Fin p) (Fin n) 𝕜) (D : Matrix (Fin p) (Fin d) 𝕜) :
    (A * lseNullProj C).pinv * lseResidual A B C D = 0 := by
  set W := A * lseNullProj C
  set M := B - A * C.pinv * D
  have hAW : A * W.pinv = W * W.pinv := by
    calc A * W.pinv = A * (lseNullProj C * W.pinv) := by rw [lseNullProj_mul_pinv_mul_lseNullProj]
      _ = W * W.pinv := by rw [Matrix.mul_assoc]
  have hR : lseResidual A B C D = M - W * W.pinv * M := by
    rw [lseResidual_def, lseSol_eq_pinv_add, Matrix.mul_add, ← Matrix.mul_assoc A W.pinv, hAW]
    dsimp only [M]; simp only [Matrix.mul_assoc]; abel
  rw [hR, Matrix.mul_sub, ← Matrix.mul_assoc W.pinv (W * W.pinv) M,
    ← Matrix.mul_assoc W.pinv W W.pinv, Matrix.pinv_mul_self_mul_pinv, sub_self]

/-- Normal-equation residual orthogonality `lseNullProj C * Aᴴ * lseResidual A B C D = 0`. -/
@[simp, grind =] theorem lseNullProj_mul_conjTranspose_mul_lseResidual_eq_zero
    {m n p d : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    (A : Matrix (Fin m) (Fin n) 𝕜) (B : Matrix (Fin m) (Fin d) 𝕜)
    (C : Matrix (Fin p) (Fin n) 𝕜) (D : Matrix (Fin p) (Fin d) 𝕜) :
    lseNullProj C * Aᴴ * lseResidual A B C D = 0 := by
  set W := A * lseNullProj C
  have hWH : lseNullProj C * Aᴴ = Wᴴ := by
    rw [← conjTranspose_lseNullProj C, ← Matrix.conjTranspose_mul]
  rw [hWH, (Matrix.conjTranspose_mul_self_mul_pinv W).symm, Matrix.mul_assoc,
    pinv_mul_lseResidual_eq_zero, Matrix.mul_zero]

/-- Auxiliary residual identity
`(A * C.pinv)ᴴ * lseResidual A B C D = (A * lseAuxL A C)ᴴ * lseResidual A B C D`. -/
theorem conjTranspose_mul_pinv_mul_lseResidual {m n p d : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    (A : Matrix (Fin m) (Fin n) 𝕜) (B : Matrix (Fin m) (Fin d) 𝕜)
    (C : Matrix (Fin p) (Fin n) 𝕜) (D : Matrix (Fin p) (Fin d) 𝕜) :
    (A * C.pinv)ᴴ * lseResidual A B C D = (A * lseAuxL A C)ᴴ * lseResidual A B C D := by
  set W := A * lseNullProj C
  have hAW : A * W.pinv = W * W.pinv := by
    calc A * W.pinv = A * (lseNullProj C * W.pinv) := by rw [lseNullProj_mul_pinv_mul_lseNullProj]
      _ = W * W.pinv := by rw [Matrix.mul_assoc]
  have hdiff : A * C.pinv - A * lseAuxL A C = W * W.pinv * (A * C.pinv) := by
    rw [lseAuxL_def]
    calc A * C.pinv - A * ((1 - W.pinv * A) * C.pinv)
        = (A * W.pinv) * (A * C.pinv) := by
            simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_assoc,
              sub_sub_cancel]
      _ = W * W.pinv * (A * C.pinv) := by rw [hAW]
  apply sub_eq_zero.mp
  calc (A * C.pinv)ᴴ * lseResidual A B C D - (A * lseAuxL A C)ᴴ * lseResidual A B C D
      = (A * C.pinv - A * lseAuxL A C)ᴴ * lseResidual A B C D := by
          rw [Matrix.conjTranspose_sub, Matrix.sub_mul]
    _ = (A * C.pinv)ᴴ * W * (W.pinv * lseResidual A B C D) := by
          rw [hdiff, Matrix.conjTranspose_mul, (Matrix.isHermitian_mul_pinv W).eq]
          simp only [Matrix.mul_assoc]
    _ = 0 := by rw [pinv_mul_lseResidual_eq_zero, Matrix.mul_zero]

/-- Gram-pseudoinverse contraction `(W.pinv * W.pinvᴴ) * Aᴴ = W.pinv` for
`W = A * lseNullProj C`. -/
theorem pinv_mul_pinv_conjTranspose_mul_conjTranspose {m n p : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    (A : Matrix (Fin m) (Fin n) 𝕜) (C : Matrix (Fin p) (Fin n) 𝕜) :
    let W := A * lseNullProj C
    W.pinv * W.pinvᴴ * Aᴴ = W.pinv := by
  intro W
  have hPW : W.pinvᴴ * lseNullProj C = W.pinvᴴ := by
    simpa only [Matrix.conjTranspose_mul, conjTranspose_lseNullProj] using
      congrArg Matrix.conjTranspose (lseNullProj_mul_pinv_mul_lseNullProj A C)
  calc W.pinv * W.pinvᴴ * Aᴴ
      = W.pinv * ((W.pinvᴴ * lseNullProj C) * Aᴴ) := by rw [hPW, Matrix.mul_assoc]
    _ = W.pinv * (W.pinvᴴ * Wᴴ) := by
          rw [Matrix.mul_assoc W.pinvᴴ, ← conjTranspose_lseNullProj C, ← Matrix.conjTranspose_mul]
    _ = W.pinv * (W * W.pinv)ᴴ := by rw [← Matrix.conjTranspose_mul]
    _ = W.pinv := by
          rw [(Matrix.isHermitian_mul_pinv W).eq, ← Matrix.mul_assoc, Matrix.pinv_mul_self_mul_pinv]

private lemma nullspace_lse_core {m n p d : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    (A : Matrix (Fin m) (Fin n) 𝕜) (B : Matrix (Fin m) (Fin d) 𝕜)
    (C : Matrix (Fin p) (Fin n) 𝕜) (D : Matrix (Fin p) (Fin d) 𝕜) (hC : C.rank = p) :
    IsMinNormLSESol A B C D (lseSol A B C D) ∧
      (∀ Y : Matrix (Fin n) (Fin d) 𝕜,
        IsLSESol A B C D Y ↔
          C * Y = D ∧
            (A * lseNullProj C) * (lseNullProj C * Y) =
              (A * lseNullProj C) * (A * lseNullProj C).pinv * (B - A * C.pinv * D)) ∧
      (∀ X : Matrix (Fin n) (Fin d) 𝕜, IsMinNormLSESol A B C D X → X = lseSol A B C D) := by
  let P := lseNullProj C
  let W := A * P
  let M := B - A * C.pinv * D
  let X₀ := lseSol A B C D
  have hWP : ∀ Z : Matrix (Fin n) (Fin d) 𝕜, W * (P * Z) = A * (P * Z) := fun Z ↦ by
    dsimp only [W]
    rw [Matrix.mul_assoc A P (P * Z), ← Matrix.mul_assoc P P Z, lseNullProj_mul_self]
  have hfeas_split : ∀ {Y : Matrix (Fin n) (Fin d) 𝕜}, C * Y = D → Y = C.pinv * D + P * Y :=
    fun {Y} hY ↦ by
      dsimp only [P]; rw [lseNullProj_def, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc, hY,
        add_sub_cancel]
  have hres_feas : ∀ {Y : Matrix (Fin n) (Fin d) 𝕜}, C * Y = D → A * Y - B = W * (P * Y) - M :=
    fun {Y} hY ↦ by
      conv_lhs => rw [hfeas_split hY]
      rw [Matrix.mul_add, ← hWP Y]; dsimp only [M]; simp only [Matrix.mul_assoc]; abel
  have hPX₀ : P * X₀ = W.pinv * M := by
    rw [show X₀ = C.pinv * D + W.pinv * M from lseSol_eq_pinv_add A B C D, Matrix.mul_add,
      ← Matrix.mul_assoc, ← Matrix.mul_assoc]
    dsimp only [P, W]
    rw [lseNullProj_mul_pinv, Matrix.zero_mul, zero_add, lseNullProj_mul_pinv_mul_lseNullProj]
  have hX₀_feas : C * X₀ = D := mul_lseSol_eq A B D hC
  obtain ⟨hopt_le, hopt_eq⟩ := frobenius_pinv_ls_opt W M
  have hX₀_lse : IsLSESol A B C D X₀ :=
    ⟨hX₀_feas, fun Y hY ↦ by rw [hres_feas hX₀_feas, hPX₀, hres_feas hY]; exact hopt_le _⟩
  have hlse_char : ∀ Y : Matrix (Fin n) (Fin d) 𝕜,
      IsLSESol A B C D Y ↔ C * Y = D ∧ W * (P * Y) = W * W.pinv * M := fun Y ↦ by
    refine ⟨fun ⟨hYf, hYo⟩ ↦ ⟨hYf, hopt_eq _
      (by simpa only [hres_feas hYf, hres_feas hX₀_feas, hPX₀] using hYo X₀ hX₀_feas)⟩,
      fun ⟨hYf, hWY⟩ ↦ ⟨hYf, fun Z hZ ↦ ?_⟩⟩
    rw [hres_feas hYf, hWY, Matrix.mul_assoc W W.pinv M, hres_feas hZ]; exact hopt_le _
  have hnorm_feas : ∀ {Y : Matrix (Fin n) (Fin d) 𝕜}, C * Y = D →
      ‖Y‖ ^ 2 = ‖C.pinv * D‖ ^ 2 + ‖P * Y‖ ^ 2 := fun {Y} hY ↦ by
    have horth : ⟪C.pinv * D, P * Y⟫_𝕜 = 0 := by
      rw [Matrix.frobenius_inner_eq_trace_conjTranspose_mul]
      have hmul : (C.pinv * D)ᴴ * (P * Y) = 0 := by
        calc (C.pinv * D)ᴴ * (P * Y)
            = Dᴴ * (C.pinvᴴ * P) * Y := by simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
          _ = Dᴴ * (P * C.pinv)ᴴ * Y := by rw [Matrix.conjTranspose_mul, conjTranspose_lseNullProj]
          _ = 0 := by
                dsimp only [P]
                rw [lseNullProj_mul_pinv, Matrix.conjTranspose_zero, Matrix.mul_zero,
                  Matrix.zero_mul]
      rw [hmul, Matrix.trace_zero]
    conv_lhs => rw [hfeas_split hY]
    rw [sq, norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (𝕜 := 𝕜) _ _ horth, ← sq, ← sq]
  have hnorm_lse : ∀ {Y : Matrix (Fin n) (Fin d) 𝕜}, IsLSESol A B C D Y →
      ‖Y‖ ^ 2 = ‖X₀‖ ^ 2 + ‖P * Y - W.pinv * M‖ ^ 2 := fun {Y} hY ↦ by
    obtain ⟨hYf, hWY⟩ := (hlse_char Y).mp hY
    rw [hnorm_feas hYf, frobenius_pinv_min_norm_sq W M hWY, hnorm_feas hX₀_feas, hPX₀]; ring
  refine ⟨⟨hX₀_lse, fun Y hY ↦ (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    (hnorm_lse hY ▸ le_add_of_nonneg_right (sq_nonneg _))⟩, hlse_char, fun X ⟨hXl, hXm⟩ ↦ ?_⟩
  have hle := pow_le_pow_left₀ (norm_nonneg _) (hXm X₀ hX₀_lse) 2
  rw [hnorm_lse hXl] at hle
  have hPX : P * X = W.pinv * M := sub_eq_zero.mp (norm_eq_zero.mp
    (le_antisymm (by nlinarith [norm_nonneg (P * X - W.pinv * M)]) (norm_nonneg _)))
  calc X = C.pinv * D + P * X := hfeas_split hXl.1
    _ = X₀ := by rw [hPX]; exact (lseSol_eq_pinv_add A B C D).symm

/-- Under full row rank `C.rank = p`, `lseSol A B C D` is a minimum-Frobenius-norm LSE solution. -/
theorem isMinNormLSESol_lseSol {m n p d : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    (A : Matrix (Fin m) (Fin n) 𝕜) (B : Matrix (Fin m) (Fin d) 𝕜)
    {C : Matrix (Fin p) (Fin n) 𝕜} (D : Matrix (Fin p) (Fin d) 𝕜) (hC : C.rank = p) :
    IsMinNormLSESol A B C D (lseSol A B C D) :=
  (nullspace_lse_core A B C D hC).1

/-- Under full row rank `C.rank = p`, `IsMinNormLSESol A B C D X ↔ X = lseSol A B C D`. -/
theorem isMinNormLSESol_iff_eq_lseSol {m n p d : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    (A : Matrix (Fin m) (Fin n) 𝕜) (B : Matrix (Fin m) (Fin d) 𝕜)
    {C : Matrix (Fin p) (Fin n) 𝕜} (D : Matrix (Fin p) (Fin d) 𝕜)
    (hC : C.rank = p) (X : Matrix (Fin n) (Fin d) 𝕜) :
    IsMinNormLSESol A B C D X ↔ X = lseSol A B C D := by
  obtain ⟨hmin, -, huniq⟩ := nullspace_lse_core A B C D hC
  exact ⟨huniq X, fun h ↦ h ▸ hmin⟩

/-- Equivalence of the QR closed-form LSE solution and the null-space closed-form LSE solution
under full row rank `C.rank = p`. -/
theorem qrLSESol_eq_lseSol {m n p d : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    (A : Matrix (Fin m) (Fin n) 𝕜) (B : Matrix (Fin m) (Fin d) 𝕜)
    {C : Matrix (Fin p) (Fin n) 𝕜} (D : Matrix (Fin p) (Fin d) 𝕜)
    {Q : Matrix (Fin n) (Fin n) 𝕜} {R : Matrix (Fin p) (Fin p) 𝕜}
    {P₁ : Matrix (Fin m) (Fin p) 𝕜} {P₂ : Matrix (Fin m) (Fin (n - p)) 𝕜}
    (hC : C.rank = p) (hQ : Q ∈ Matrix.unitaryGroup (Fin n) 𝕜)
    (hR_tri : R.IsUpperTriangular) (hR : IsUnit R)
    (hQR : Cᴴ = Q * vStackNat (n := n) R 0)
    (hAQ : A * Q = hStackNat (n := n) P₁ P₂) :
    qrLSESol Q R P₁ P₂ B D = lseSol A B C D :=
  (isMinNormLSESol_iff_eq_lseSol A B D hC _).mp
    (isMinNormLSESol_qrLSESol A B C D hC hQ hR_tri hR hQR hAQ)

/-- Trivial joint kernel of `C` and `A` when `(Matrix.fromRows C A).rank = n`. -/
theorem eq_zero_of_mul_eq_zero_of_rank_fromRows {m n p k : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    {A : Matrix (Fin m) (Fin n) 𝕜} {C : Matrix (Fin p) (Fin n) 𝕜}
    (hCA : (Matrix.fromRows C A).rank = n) {M : Matrix (Fin n) (Fin k) 𝕜}
    (hCM : C * M = 0) (hAM : A * M = 0) : M = 0 := by
  have hinj : Function.Injective (Matrix.fromRows C A).mulVec :=
    (Matrix.fromRows C A).rank_eq_card_iff_mulVec_injective.mp
      (hCA.trans (Fintype.card_fin n).symm)
  ext i j
  have hcol0 : (Matrix.fromRows C A) *ᵥ (fun r ↦ M r j) = 0 := by
    ext (r | r)
    · simpa [Matrix.fromRows_apply_inl, Matrix.mulVec, dotProduct, Matrix.mul_apply] using
        congrArg (fun T : Matrix (Fin p) (Fin k) 𝕜 ↦ T r j) hCM
    · simpa [Matrix.fromRows_apply_inr, Matrix.mulVec, dotProduct, Matrix.mul_apply] using
        congrArg (fun T : Matrix (Fin m) (Fin k) 𝕜 ↦ T r j) hAM
  exact congrFun (hinj (hcol0.trans (Matrix.mulVec_zero _).symm)) i

/-- Under `(Matrix.fromRows C A).rank = n`, `(A * lseNullProj C).pinv * (A * lseNullProj C) =
lseNullProj C`. -/
theorem pinv_mul_self_lseNullProj {m n p : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    {A : Matrix (Fin m) (Fin n) 𝕜} {C : Matrix (Fin p) (Fin n) 𝕜}
    (hCA : (Matrix.fromRows C A).rank = n) :
    (A * lseNullProj C).pinv * (A * lseNullProj C) = lseNullProj C := by
  set P := lseNullProj C
  set W := A * P
  have hCP : C * (P - W.pinv * W) = 0 := by
    rw [Matrix.mul_sub, mul_lseNullProj_eq_zero, ← Matrix.mul_assoc,
      mul_pinv_mul_lseNullProj_eq_zero, Matrix.zero_mul, sub_self]
  have hAP : A * (P - W.pinv * W) = 0 := by
    have hAW : A * (W.pinv * W) = W := by
      calc A * (W.pinv * W)
          = A * ((P * W.pinv) * W) := by
              conv_lhs => enter [2, 1]; rw [← lseNullProj_mul_pinv_mul_lseNullProj A C]
        _ = (A * P) * W.pinv * W := by simp only [Matrix.mul_assoc]
        _ = W := Matrix.mul_pinv_mul_self W
    rw [Matrix.mul_sub, hAW, sub_self]
  exact (sub_eq_zero.mp (eq_zero_of_mul_eq_zero_of_rank_fromRows hCA hCP hAP)).symm

/-- **Left-inverse decomposition identity**: when `(Matrix.fromRows C A).rank = n`,
`lseAuxL A C * C + (A * lseNullProj C).pinv * A = 1`. -/
theorem lseAuxL_mul_add_pinv_mul {m n p : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    {A : Matrix (Fin m) (Fin n) 𝕜} {C : Matrix (Fin p) (Fin n) 𝕜}
    (hCA : (Matrix.fromRows C A).rank = n) :
    lseAuxL A C * C + (A * lseNullProj C).pinv * A = 1 := by
  set W := A * lseNullProj C
  have h1 : lseAuxL A C * C + W.pinv * A = C.pinv * C + W.pinv * (A * lseNullProj C) := by
    rw [lseAuxL_def]
    conv_rhs => enter [2, 2, 2]; rw [lseNullProj_def]
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, Matrix.mul_assoc]
    abel
  rw [h1, pinv_mul_self_lseNullProj hCA, lseNullProj_def, add_sub_cancel]

/-- Under `C.rank = p` and `(Matrix.fromRows C A).rank = n`, `IsLSESol A B C D X ↔ X = lseSol A B
C D`. -/
theorem isLSESol_iff_eq_lseSol {m n p d : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    (A : Matrix (Fin m) (Fin n) 𝕜) (B : Matrix (Fin m) (Fin d) 𝕜)
    {C : Matrix (Fin p) (Fin n) 𝕜} (D : Matrix (Fin p) (Fin d) 𝕜)
    (hC : C.rank = p) (hCA : (Matrix.fromRows C A).rank = n)
    (X : Matrix (Fin n) (Fin d) 𝕜) :
    IsLSESol A B C D X ↔ X = lseSol A B C D := by
  obtain ⟨hmin, hlse_char, -⟩ := nullspace_lse_core A B C D hC
  refine ⟨fun hX ↦ ?_, fun h ↦ h ▸ hmin.1⟩
  obtain ⟨hX_feas, hWX⟩ := (hlse_char X).mp hX
  set P := lseNullProj C
  set W := A * P
  set M := B - A * C.pinv * D
  have hPX : P * X = W.pinv * M := by
    calc P * X = (W.pinv * W) * (P * X) := by
            rw [pinv_mul_self_lseNullProj hCA, ← Matrix.mul_assoc, lseNullProj_mul_self]
      _ = (W.pinv * W * W.pinv) * M := by
            rw [Matrix.mul_assoc W.pinv W (P * X), hWX]; simp only [Matrix.mul_assoc]
      _ = W.pinv * M := by rw [Matrix.pinv_mul_self_mul_pinv]
  calc X = C.pinv * (C * X) + P * X := by
        dsimp only [P]
        rw [lseNullProj_def, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc, add_sub_cancel]
    _ = lseSol A B C D := by rw [hX_feas, hPX]; exact (lseSol_eq_pinv_add A B C D).symm

end NullSpaceClosedForm

end Papers.arxiv_2412_11059
