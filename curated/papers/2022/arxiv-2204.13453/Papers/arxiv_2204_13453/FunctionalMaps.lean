module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicolas Donati, Etienne Corman, Maks
   Ovsjanikov, "Deep Orientation-Aware Functional Maps: Tackling Symmetry Issues in Shape
   Matching", arXiv:2204.13453 (v1), https://arxiv.org/abs/2204.13453. Original paper copyright
   (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.GeneralizedInverse
public import TauCeti.Analysis.Matrix.Frobenius
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Algebra.Order.Star.Real

/-!
# Functional Maps, Complex Functional Maps, and Least-Squares Estimation

This module develops Moore–Penrose pseudoinverse identities on `Matrix.pinv` (from
`PaperLib.LinearAlgebra.Matrix.GeneralizedInverse`), Frobenius least-squares optimality and
minimum-norm uniqueness, binary correspondence matrices, spectral coefficient projections, and
least-squares functional map and complex functional map estimators from Donati, Corman, and
Ovsjanikov (*Deep Orientation-Aware Functional Maps: Tackling Symmetry Issues in Shape Matching*,
`arXiv:2204.13453v1`), proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2204_13453.pinv_eq_conjTranspose_of_conjTranspose_mul_eq_one`,
  `Papers.arxiv_2204_13453.pinv_eq_conjTranspose_of_mul_conjTranspose_eq_one`,
  `Papers.arxiv_2204_13453.pinv_mul_unitary`,
  `Papers.arxiv_2204_13453.pinv_unitary_mul`,
  `Papers.arxiv_2204_13453.pinv_transpose`,
  `Papers.arxiv_2204_13453.pinv_eq_transpose_of_transpose_mul_eq_one`,
  `Papers.arxiv_2204_13453.pinv_eq_transpose_of_mul_transpose_eq_one`: one-sided inverse,
  unitary equivariance, and transpose properties of `Matrix.pinv`.
* `Papers.arxiv_2204_13453.frobenius_inner_sub_mul_pinv_eq_zero`,
  `Papers.arxiv_2204_13453.frobenius_norm_sq_mul_sub_eq`,
  `Papers.arxiv_2204_13453.frobenius_norm_sq_mul_pinv_le`,
  `Papers.arxiv_2204_13453.frobenius_norm_sq_mul_sub_eq_min_iff`,
  `Papers.arxiv_2204_13453.frobenius_norm_sq_eq_add_of_leastSquares`,
  `Papers.arxiv_2204_13453.frobenius_norm_sq_pinv_le_of_leastSquares`,
  `Papers.arxiv_2204_13453.frobenius_norm_sq_eq_pinv_iff_of_leastSquares`,
  `Papers.arxiv_2204_13453.frobenius_norm_sq_pinv_mul_le`: Frobenius orthogonality of
  least-squares residuals, global optimality of `B * A.pinv`, and minimum-norm uniqueness.
* `Papers.arxiv_2204_13453.correspondenceMatrix`,
  `Papers.arxiv_2204_13453.correspondenceMatrix_apply`,
  `Papers.arxiv_2204_13453.correspondenceMatrix_comp`,
  `Papers.arxiv_2204_13453.correspondenceMatrix_id`,
  `Papers.arxiv_2204_13453.correspondenceMatrix_transpose_mul_eq_one`,
  `Papers.arxiv_2204_13453.correspondenceMatrix_mul_transpose_eq_one`,
  `Papers.arxiv_2204_13453.functionalMapOfPointMap`,
  `Papers.arxiv_2204_13453.spectralCoefficients`,
  `Papers.arxiv_2204_13453.estimatedFunctionalMap`,
  `Papers.arxiv_2204_13453.complexSpectralCoefficients`,
  `Papers.arxiv_2204_13453.estimatedComplexFunctionalMap`,
  `Papers.arxiv_2204_13453.estimatedFunctionalMap_minimizes_frob`,
  `Papers.arxiv_2204_13453.estimatedFunctionalMap_eq_iff_minimizes_frob`,
  `Papers.arxiv_2204_13453.estimatedComplexFunctionalMap_minimizes_frob`,
  `Papers.arxiv_2204_13453.estimatedComplexFunctionalMap_eq_iff_minimizes_frob`,
  `Papers.arxiv_2204_13453.estimatedFunctionalMap_mul_orth`,
  `Papers.arxiv_2204_13453.estimatedFunctionalMap_orth_mul`,
  `Papers.arxiv_2204_13453.estimatedComplexFunctionalMap_mul_unitary`,
  `Papers.arxiv_2204_13453.estimatedComplexFunctionalMap_unitary_mul`: binary
  correspondence matrices, spectral projections, least-squares functional map and complex functional
  map estimators, and orthogonal/unitary gauge equivariance.

## Source correspondence

* `2backg.tex` (Section 3.1): `correspondenceMatrix`,
  `functionalMapOfPointMap`.
* `3meth.tex`:
  * Section 4.2.1 (`sec:CFMap`): `spectralCoefficients`, `estimatedFunctionalMap`,
    `estimatedFunctionalMap_minimizes_frob`.
  * Section 4.2.2 (`sec:QFMap`): `complexSpectralCoefficients`, `estimatedComplexFunctionalMap`,
    `estimatedComplexFunctionalMap_minimizes_frob`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2204_13453

open scoped Matrix Matrix.Norms.Frobenius InnerProductSpace ComplexConjugate

/-! ### 1. Matrix Moore–Penrose Pseudoinverse Identities -/

section MatrixPinv

section General

variable {𝕜 m n : Type*} [Field 𝕜] [PartialOrder 𝕜] [StarRing 𝕜] [StarOrderedRing 𝕜]
  [Fintype m] [Fintype n]

/-- If `A` has orthonormal columns (`Aᴴ * A = 1`), its Moore–Penrose pseudoinverse is `Aᴴ`. -/
theorem pinv_eq_conjTranspose_of_conjTranspose_mul_eq_one [DecidableEq n]
    {A : Matrix m n 𝕜} (hA : Aᴴ * A = 1) : A.pinv = Aᴴ := by
  refine Matrix.pinv_eq_iff_isMoorePenroseInverse.mpr
    (Matrix.isMoorePenroseInverse_iff.mpr ⟨?_, ?_, ?_, ?_⟩)
  · rw [Matrix.mul_assoc, hA, Matrix.mul_one]
  · rw [hA, Matrix.one_mul]
  · exact Matrix.isHermitian_mul_conjTranspose_self A
  · rw [hA]
    exact Matrix.isHermitian_one

/-- If `A` has orthonormal rows (`A * Aᴴ = 1`), its Moore–Penrose pseudoinverse is `Aᴴ`. -/
theorem pinv_eq_conjTranspose_of_mul_conjTranspose_eq_one [DecidableEq m]
    {A : Matrix m n 𝕜} (hA : A * Aᴴ = 1) : A.pinv = Aᴴ := by
  refine Matrix.pinv_eq_iff_isMoorePenroseInverse.mpr
    (Matrix.isMoorePenroseInverse_iff.mpr ⟨?_, ?_, ?_, ?_⟩)
  · rw [hA, Matrix.one_mul]
  · rw [Matrix.mul_assoc, hA, Matrix.mul_one]
  · rw [hA]
    exact Matrix.isHermitian_one
  · exact Matrix.isHermitian_conjTranspose_mul_self A

omit [PartialOrder 𝕜] [StarOrderedRing 𝕜] in
private lemma unitary_mul_conjTranspose {k : Type*} [Fintype k] [DecidableEq k]
    {U : Matrix k k 𝕜} (hU : U ∈ Matrix.unitaryGroup k 𝕜) : U * Uᴴ = 1 := by
  simpa only [Matrix.star_eq_conjTranspose] using hU.2

omit [PartialOrder 𝕜] [StarOrderedRing 𝕜] in
private lemma unitary_conjTranspose_mul {k : Type*} [Fintype k] [DecidableEq k]
    {U : Matrix k k 𝕜} (hU : U ∈ Matrix.unitaryGroup k 𝕜) : Uᴴ * U = 1 := by
  simpa only [Matrix.star_eq_conjTranspose] using hU.1

/-- Right multiplication by a unitary matrix transforms `Matrix.pinv` by left multiplication
with its conjugate transpose: `(A * U).pinv = Uᴴ * A.pinv`. -/
theorem pinv_mul_unitary [DecidableEq n] (A : Matrix m n 𝕜) {U : Matrix n n 𝕜}
    (hU : U ∈ Matrix.unitaryGroup n 𝕜) :
    (A * U).pinv = Uᴴ * A.pinv := by
  have hUU : U * Uᴴ = 1 := unitary_mul_conjTranspose hU
  refine Matrix.pinv_eq_iff_isMoorePenroseInverse.mpr
    (Matrix.isMoorePenroseInverse_iff.mpr ⟨?_, ?_, ?_, ?_⟩)
  · calc (A * U) * (Uᴴ * A.pinv) * (A * U)
        = A * (U * Uᴴ) * A.pinv * A * U := by simp only [Matrix.mul_assoc]
      _ = A * A.pinv * A * U := by rw [hUU, Matrix.mul_one]
      _ = A * U := by rw [Matrix.mul_pinv_mul_self]
  · calc (Uᴴ * A.pinv) * (A * U) * (Uᴴ * A.pinv)
        = Uᴴ * A.pinv * A * (U * Uᴴ) * A.pinv := by simp only [Matrix.mul_assoc]
      _ = Uᴴ * (A.pinv * A * A.pinv) := by
            rw [hUU, Matrix.mul_one]
            simp only [Matrix.mul_assoc]
      _ = Uᴴ * A.pinv := by rw [Matrix.pinv_mul_self_mul_pinv]
  · have hmul : (A * U) * (Uᴴ * A.pinv) = A * A.pinv := by
      rw [Matrix.mul_assoc, ← Matrix.mul_assoc U, hUU, Matrix.one_mul]
    rw [hmul]
    exact Matrix.isHermitian_mul_pinv A
  · rw [Matrix.IsHermitian]
    calc ((Uᴴ * A.pinv) * (A * U))ᴴ
        = Uᴴ * (A.pinv * A)ᴴ * U := by
            simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
              Matrix.mul_assoc]
      _ = Uᴴ * (A.pinv * A) * U := by rw [(Matrix.isHermitian_pinv_mul A).eq]
      _ = (Uᴴ * A.pinv) * (A * U) := by simp only [Matrix.mul_assoc]

/-- Left multiplication by a unitary matrix transforms `Matrix.pinv` by right multiplication
with its conjugate transpose: `(U * A).pinv = A.pinv * Uᴴ`. -/
theorem pinv_unitary_mul [DecidableEq m] {U : Matrix m m 𝕜} (hU : U ∈ Matrix.unitaryGroup m 𝕜)
    (A : Matrix m n 𝕜) :
    (U * A).pinv = A.pinv * Uᴴ := by
  have hUU : Uᴴ * U = 1 := unitary_conjTranspose_mul hU
  refine Matrix.pinv_eq_iff_isMoorePenroseInverse.mpr
    (Matrix.isMoorePenroseInverse_iff.mpr ⟨?_, ?_, ?_, ?_⟩)
  · calc (U * A) * (A.pinv * Uᴴ) * (U * A)
        = U * A * A.pinv * (Uᴴ * U) * A := by simp only [Matrix.mul_assoc]
      _ = U * (A * A.pinv * A) := by
            rw [hUU, Matrix.mul_one]
            simp only [Matrix.mul_assoc]
      _ = U * A := by rw [Matrix.mul_pinv_mul_self]
  · calc (A.pinv * Uᴴ) * (U * A) * (A.pinv * Uᴴ)
        = A.pinv * (Uᴴ * U) * A * A.pinv * Uᴴ := by simp only [Matrix.mul_assoc]
      _ = A.pinv * A * A.pinv * Uᴴ := by rw [hUU, Matrix.mul_one]
      _ = A.pinv * Uᴴ := by rw [Matrix.pinv_mul_self_mul_pinv]
  · rw [Matrix.IsHermitian]
    calc ((U * A) * (A.pinv * Uᴴ))ᴴ
        = U * (A * A.pinv)ᴴ * Uᴴ := by
            simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
              Matrix.mul_assoc]
      _ = U * (A * A.pinv) * Uᴴ := by rw [(Matrix.isHermitian_mul_pinv A).eq]
      _ = (U * A) * (A.pinv * Uᴴ) := by simp only [Matrix.mul_assoc]
  · have hmul : (A.pinv * Uᴴ) * (U * A) = A.pinv * A := by
      rw [Matrix.mul_assoc, ← Matrix.mul_assoc Uᴴ, hUU, Matrix.one_mul]
    rw [hmul]
    exact Matrix.isHermitian_pinv_mul A

/-- The Moore–Penrose pseudoinverse commutes with transpose: `(Aᵀ).pinv = (A.pinv)ᵀ`. -/
theorem pinv_transpose (A : Matrix m n 𝕜) :
    (Aᵀ).pinv = (A.pinv)ᵀ := by
  refine Matrix.pinv_eq_iff_isMoorePenroseInverse.mpr
    (Matrix.isMoorePenroseInverse_iff.mpr ⟨?_, ?_, ?_, ?_⟩)
  · calc Aᵀ * (A.pinv)ᵀ * Aᵀ = (A * A.pinv * A)ᵀ := by
          simp only [Matrix.transpose_mul, Matrix.mul_assoc]
      _ = Aᵀ := by rw [Matrix.mul_pinv_mul_self]
  · calc (A.pinv)ᵀ * Aᵀ * (A.pinv)ᵀ = (A.pinv * A * A.pinv)ᵀ := by
          simp only [Matrix.transpose_mul, Matrix.mul_assoc]
      _ = (A.pinv)ᵀ := by rw [Matrix.pinv_mul_self_mul_pinv]
  · rw [Matrix.IsHermitian, ← Matrix.transpose_mul]
    ext i j
    simp only [Matrix.conjTranspose_apply, Matrix.transpose_apply]
    exact (Matrix.isHermitian_pinv_mul A).apply j i
  · rw [Matrix.IsHermitian, ← Matrix.transpose_mul]
    ext i j
    simp only [Matrix.conjTranspose_apply, Matrix.transpose_apply]
    exact (Matrix.isHermitian_mul_pinv A).apply j i

end General

/-- If a real matrix `A` has orthonormal columns (`Aᵀ * A = 1`), its Moore–Penrose pseudoinverse
is `Aᵀ`. -/
theorem pinv_eq_transpose_of_transpose_mul_eq_one
    {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    {A : Matrix m n ℝ} (hA : Aᵀ * A = 1) :
    A.pinv = Aᵀ := by
  rw [← Matrix.conjTranspose_eq_transpose_of_trivial] at hA ⊢
  exact pinv_eq_conjTranspose_of_conjTranspose_mul_eq_one hA

/-- If a real matrix `A` has orthonormal rows (`A * Aᵀ = 1`), its Moore–Penrose pseudoinverse
is `Aᵀ`. -/
theorem pinv_eq_transpose_of_mul_transpose_eq_one
    {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n]
    {A : Matrix m n ℝ} (hA : A * Aᵀ = 1) :
    A.pinv = Aᵀ := by
  rw [← Matrix.conjTranspose_eq_transpose_of_trivial] at hA ⊢
  exact pinv_eq_conjTranspose_of_mul_conjTranspose_eq_one hA

end MatrixPinv

/-! ### 2. Frobenius Least-Squares Optimality and Minimum-Norm Uniqueness -/

section FrobeniusLeastSquares

private lemma frobenius_norm_sq_eq_trace {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [Fintype n]
    (N : Matrix m n 𝕜) :
    ((‖N‖ ^ 2 : ℝ) : 𝕜) = (Nᴴ * N).trace := by
  classical
  rw [← Matrix.frobenius_inner_eq_trace_conjTranspose_mul, inner_self_eq_norm_sq_to_K (𝕜 := 𝕜)]
  push_cast
  rfl

private lemma frobenius_norm_sq_conjTranspose {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [Fintype n]
    (M : Matrix m n 𝕜) :
    ‖Mᴴ‖ ^ 2 = ‖M‖ ^ 2 := by
  apply RCLike.ofReal_injective (K := 𝕜)
  rw [frobenius_norm_sq_eq_trace Mᴴ, frobenius_norm_sq_eq_trace M,
    Matrix.conjTranspose_conjTranspose, Matrix.trace_mul_comm]

section LeastSquaresVariables

variable {𝕜 m n p : Type*} [RCLike 𝕜] [PartialOrder 𝕜] [StarOrderedRing 𝕜]
  [Fintype m] [Fintype n] [Fintype p]

/-- Orthogonality of the least-squares residual `B * A.pinv * A - B` to the column space of
`Aᴴ` under the Frobenius inner product:
`⟪(X - B * A.pinv) * A, B * A.pinv * A - B⟫_𝕜 = 0`. -/
theorem frobenius_inner_sub_mul_pinv_eq_zero
    (A : Matrix m n 𝕜) (B : Matrix p n 𝕜) (X : Matrix p m 𝕜) :
    ⟪(X - B * A.pinv) * A, B * A.pinv * A - B⟫_𝕜 = 0 := by
  classical
  rw [Matrix.frobenius_inner_eq_trace_conjTranspose_mul]
  have hAnn : (A.pinv * A - 1) * Aᴴ = 0 := by
    have hHerm : (A.pinv * A) * Aᴴ = Aᴴ := by
      calc (A.pinv * A) * Aᴴ
          = (A.pinv * A)ᴴ * Aᴴ := by rw [(Matrix.isHermitian_pinv_mul A).eq]
        _ = (A * A.pinv * A)ᴴ := by simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
        _ = Aᴴ := by rw [Matrix.mul_pinv_mul_self]
    rw [Matrix.sub_mul, Matrix.one_mul, hHerm, sub_self]
  have hProd : ((X - B * A.pinv) * A)ᴴ * (B * A.pinv * A - B) =
      Aᴴ * ((X - B * A.pinv)ᴴ * B) * (A.pinv * A - 1) := by
    simp only [Matrix.conjTranspose_mul, Matrix.mul_sub, Matrix.mul_one, Matrix.mul_assoc]
  rw [hProd, Matrix.trace_mul_cycle]
  have hZero : (A.pinv * A - 1) * Aᴴ * ((X - B * A.pinv)ᴴ * B) = 0 := by
    rw [hAnn, Matrix.zero_mul]
  rw [hZero, Matrix.trace_zero]

/-- Pythagorean decomposition of the Frobenius least-squares error around `B * A.pinv`:
`‖X * A - B‖ ^ 2 = ‖(X - B * A.pinv) * A‖ ^ 2 + ‖B * A.pinv * A - B‖ ^ 2`. -/
theorem frobenius_norm_sq_mul_sub_eq
    (A : Matrix m n 𝕜) (B : Matrix p n 𝕜) (X : Matrix p m 𝕜) :
    ‖X * A - B‖ ^ 2 =
      ‖(X - B * A.pinv) * A‖ ^ 2 + ‖B * A.pinv * A - B‖ ^ 2 := by
  have hSplit : X * A - B = (X - B * A.pinv) * A + (B * A.pinv * A - B) := by
    rw [Matrix.sub_mul]
    abel
  have hOrth := frobenius_inner_sub_mul_pinv_eq_zero A B X
  rw [hSplit, norm_add_sq (𝕜 := 𝕜), hOrth, map_zero]
  ring

/-- Global optimality of the pseudoinverse solution `B * A.pinv` for right-multiplication
Frobenius least squares: `‖B * A.pinv * A - B‖ ^ 2 ≤ ‖X * A - B‖ ^ 2`. -/
theorem frobenius_norm_sq_mul_pinv_le
    (A : Matrix m n 𝕜) (B : Matrix p n 𝕜) (X : Matrix p m 𝕜) :
    ‖B * A.pinv * A - B‖ ^ 2 ≤ ‖X * A - B‖ ^ 2 := by
  rw [frobenius_norm_sq_mul_sub_eq A B X]
  exact le_add_of_nonneg_left (sq_nonneg _)

/-- Characterization of all Frobenius least-squares minimizers: `X` achieves the minimum residual
norm `‖B * A.pinv * A - B‖ ^ 2` if and only if `X * A = B * A.pinv * A`. -/
theorem frobenius_norm_sq_mul_sub_eq_min_iff
    (A : Matrix m n 𝕜) (B : Matrix p n 𝕜) (X : Matrix p m 𝕜) :
    ‖X * A - B‖ ^ 2 = ‖B * A.pinv * A - B‖ ^ 2 ↔
      X * A = B * A.pinv * A := by
  rw [frobenius_norm_sq_mul_sub_eq A B X, add_eq_right, sq_eq_zero_iff, norm_eq_zero,
    Matrix.sub_mul, sub_eq_zero]

/-- Orthogonal decomposition of any least-squares minimizer `X` (`X * A = B * A.pinv * A`) into
the minimum-norm solution `B * A.pinv` and its null-space component `X * (1 - A * A.pinv)`. -/
theorem frobenius_norm_sq_eq_add_of_leastSquares [DecidableEq m]
    {A : Matrix m n 𝕜} {B : Matrix p n 𝕜} {X : Matrix p m 𝕜}
    (hXA : X * A = B * A.pinv * A) :
    ‖X‖ ^ 2 = ‖B * A.pinv‖ ^ 2 + ‖X * (1 - A * A.pinv)‖ ^ 2 := by
  have hProj : X * (A * A.pinv) = B * A.pinv := by
    calc X * (A * A.pinv) = (X * A) * A.pinv := by rw [Matrix.mul_assoc]
      _ = (B * A.pinv * A) * A.pinv := by rw [hXA]
      _ = B * (A.pinv * A * A.pinv) := by simp only [Matrix.mul_assoc]
      _ = B * A.pinv := by rw [Matrix.pinv_mul_self_mul_pinv]
  have hSplit : X = B * A.pinv + X * (1 - A * A.pinv) := by
    rw [Matrix.mul_sub, Matrix.mul_one, hProj]
    abel
  have hOrth : ⟪B * A.pinv, X * (1 - A * A.pinv)⟫_𝕜 = 0 := by
    rw [Matrix.frobenius_inner_eq_trace_conjTranspose_mul]
    have hAnn : (1 - A * A.pinv) * (A.pinv)ᴴ = 0 := by
      have hHerm : (A * A.pinv) * (A.pinv)ᴴ = (A.pinv)ᴴ := by
        calc (A * A.pinv) * (A.pinv)ᴴ
            = (A * A.pinv)ᴴ * (A.pinv)ᴴ := by rw [(Matrix.isHermitian_mul_pinv A).eq]
          _ = (A.pinv * A * A.pinv)ᴴ := by simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
          _ = (A.pinv)ᴴ := by rw [Matrix.pinv_mul_self_mul_pinv]
      rw [Matrix.sub_mul, Matrix.one_mul, hHerm, sub_self]
    have hProd : (B * A.pinv)ᴴ * (X * (1 - A * A.pinv)) =
        (A.pinv)ᴴ * (Bᴴ * X) * (1 - A * A.pinv) := by
      simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
    rw [hProd, Matrix.trace_mul_cycle]
    have hZero : (1 - A * A.pinv) * (A.pinv)ᴴ * (Bᴴ * X) = 0 := by
      rw [hAnn, Matrix.zero_mul]
    rw [hZero, Matrix.trace_zero]
  conv_lhs => rw [hSplit]
  rw [norm_add_sq (𝕜 := 𝕜), hOrth, map_zero]
  ring

/-- Minimum-norm property of the pseudoinverse solution: among all least-squares minimizers `X`
(`X * A = B * A.pinv * A`), `B * A.pinv` has minimal Frobenius norm. -/
theorem frobenius_norm_sq_pinv_le_of_leastSquares
    {A : Matrix m n 𝕜} {B : Matrix p n 𝕜} {X : Matrix p m 𝕜}
    (hXA : X * A = B * A.pinv * A) :
    ‖B * A.pinv‖ ^ 2 ≤ ‖X‖ ^ 2 := by
  classical
  rw [frobenius_norm_sq_eq_add_of_leastSquares hXA]
  exact le_add_of_nonneg_right (sq_nonneg _)

/-- Uniqueness of the minimum-norm least-squares solution: if `X * A = B * A.pinv * A`,
then `‖X‖ ^ 2 = ‖B * A.pinv‖ ^ 2` if and only if `X = B * A.pinv`. -/
theorem frobenius_norm_sq_eq_pinv_iff_of_leastSquares
    {A : Matrix m n 𝕜} {B : Matrix p n 𝕜} {X : Matrix p m 𝕜}
    (hXA : X * A = B * A.pinv * A) :
    ‖X‖ ^ 2 = ‖B * A.pinv‖ ^ 2 ↔ X = B * A.pinv := by
  classical
  have hProj : X * (A * A.pinv) = B * A.pinv := by
    calc X * (A * A.pinv) = (X * A) * A.pinv := by rw [Matrix.mul_assoc]
      _ = (B * A.pinv * A) * A.pinv := by rw [hXA]
      _ = B * (A.pinv * A * A.pinv) := by simp only [Matrix.mul_assoc]
      _ = B * A.pinv := by rw [Matrix.pinv_mul_self_mul_pinv]
  rw [frobenius_norm_sq_eq_add_of_leastSquares hXA, add_eq_left, sq_eq_zero_iff, norm_eq_zero,
    Matrix.mul_sub, Matrix.mul_one, hProj, sub_eq_zero]

/-- Left-multiplication Frobenius least-squares optimality: `A.pinv * B` minimizes
`‖A * Y - B‖ ^ 2` over all matrices `Y`. -/
theorem frobenius_norm_sq_pinv_mul_le
    (A : Matrix m n 𝕜) (B : Matrix m p 𝕜) (Y : Matrix n p 𝕜) :
    ‖A * (A.pinv * B) - B‖ ^ 2 ≤ ‖A * Y - B‖ ^ 2 := by
  rw [← frobenius_norm_sq_conjTranspose (A * (A.pinv * B) - B),
    ← frobenius_norm_sq_conjTranspose (A * Y - B)]
  have h1 : (A * (A.pinv * B) - B)ᴴ = Bᴴ * (Aᴴ).pinv * Aᴴ - Bᴴ := by
    simp only [Matrix.conjTranspose_sub, Matrix.conjTranspose_mul, Matrix.pinv_conjTranspose,
      Matrix.mul_assoc]
  have h2 : (A * Y - B)ᴴ = Yᴴ * Aᴴ - Bᴴ := by
    simp only [Matrix.conjTranspose_sub, Matrix.conjTranspose_mul]
  rw [h1, h2]
  exact frobenius_norm_sq_mul_pinv_le Aᴴ Bᴴ Yᴴ

end LeastSquaresVariables

end FrobeniusLeastSquares

/-! ### 3. Point Maps, Spectral Projections, and Functional Map Estimators -/

section FunctionalMapBlocks

/-- The binary vertex-to-vertex correspondence matrix `Π_{MN}` associated with a point map
`φ : V_M → V_N`, having entry `1` at `(i, j)` when `φ i = j` and `0` otherwise. -/
def correspondenceMatrix {V_M V_N : Type*} [DecidableEq V_N] (φ : V_M → V_N) :
    Matrix V_M V_N ℝ :=
  Matrix.of fun i j ↦ if φ i = j then 1 else 0

/-- Entrywise evaluation of `correspondenceMatrix`. -/
@[simp]
theorem correspondenceMatrix_apply {V_M V_N : Type*} [DecidableEq V_N]
    (φ : V_M → V_N) (i : V_M) (j : V_N) :
    correspondenceMatrix φ i j = if φ i = j then 1 else 0 := by
  rfl

/-- Composition of point maps corresponds to matrix multiplication of correspondence matrices:
`correspondenceMatrix φ * correspondenceMatrix ψ = correspondenceMatrix (ψ ∘ φ)`. -/
theorem correspondenceMatrix_comp {V_M V_N V_P : Type*}
    [Fintype V_N] [DecidableEq V_N] [DecidableEq V_P]
    (φ : V_M → V_N) (ψ : V_N → V_P) :
    correspondenceMatrix φ * correspondenceMatrix ψ = correspondenceMatrix (ψ ∘ φ) := by
  ext i k
  simp only [Matrix.mul_apply, correspondenceMatrix_apply, Function.comp_apply, mul_ite, mul_one,
    mul_zero]
  rw [Finset.sum_eq_single (φ i)]
  · simp
  · intro j _ hj
    simp [Ne.symm hj]
  · simp

/-- The correspondence matrix of the identity map is the identity matrix. -/
theorem correspondenceMatrix_id (V_M : Type*) [DecidableEq V_M] :
    correspondenceMatrix (id : V_M → V_M) = 1 := by
  ext i j
  simp [Matrix.one_apply]

/-- The correspondence matrix of a bijection is column-orthonormal: `Πᵀ * Π = 1`. -/
theorem correspondenceMatrix_transpose_mul_eq_one {V_M V_N : Type*}
    [Fintype V_M] [DecidableEq V_N] {φ : V_M → V_N} (hφ : Function.Bijective φ) :
    (correspondenceMatrix φ)ᵀ * correspondenceMatrix φ = 1 := by
  ext j₁ j₂
  obtain ⟨i₁, rfl⟩ := hφ.surjective j₁
  simp only [Matrix.mul_apply, Matrix.transpose_apply, correspondenceMatrix_apply,
    Matrix.one_apply, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_eq_single i₁]
  · simp
  · intro i _ hi
    simp [hφ.injective.ne hi]
  · simp

/-- The correspondence matrix of a bijection is row-orthonormal: `Π * Πᵀ = 1`. -/
theorem correspondenceMatrix_mul_transpose_eq_one {V_M V_N : Type*}
    [DecidableEq V_M] [Fintype V_N] [DecidableEq V_N] {φ : V_M → V_N}
    (hφ : Function.Bijective φ) :
    correspondenceMatrix φ * (correspondenceMatrix φ)ᵀ = 1 := by
  ext i₁ i₂
  simp only [Matrix.mul_apply, Matrix.transpose_apply, correspondenceMatrix_apply,
    Matrix.one_apply, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_eq_single (φ i₁)]
  · simp [hφ.injective.eq_iff, eq_comm]
  · intro j _ hj
    simp [Ne.symm hj]
  · simp

/-- The functional map `C = Φ_M.pinv * Π_{MN} * Φ_N` induced by a point map `φ : V_M → V_N` in the
reduced spectral bases `Φ_M` and `Φ_N`. -/
noncomputable def functionalMapOfPointMap {V_M V_N k_M k_N : Type*}
    [Fintype V_M] [Fintype V_N] [DecidableEq V_N] [Fintype k_M]
    (Φ_M : Matrix V_M k_M ℝ) (Φ_N : Matrix V_N k_N ℝ) (φ : V_M → V_N) :
    Matrix k_M k_N ℝ :=
  Φ_M.pinv * correspondenceMatrix φ * Φ_N

/-- Definitional unfolding of `functionalMapOfPointMap`. -/
theorem functionalMapOfPointMap_def {V_M V_N k_M k_N : Type*}
    [Fintype V_M] [Fintype V_N] [DecidableEq V_N] [Fintype k_M]
    (Φ_M : Matrix V_M k_M ℝ) (Φ_N : Matrix V_N k_N ℝ) (φ : V_M → V_N) :
    functionalMapOfPointMap Φ_M Φ_N φ = Φ_M.pinv * correspondenceMatrix φ * Φ_N := by
  rfl

/-- Spectral projection `A = Φ.pinv * D` of real-valued vertex descriptors `D` onto the
Laplace–Beltrami eigenbasis `Φ`. -/
noncomputable def spectralCoefficients {V k d : Type*} [Fintype V] [Fintype k]
    (Φ : Matrix V k ℝ) (D : Matrix V d ℝ) : Matrix k d ℝ :=
  Φ.pinv * D

/-- Definitional unfolding of `spectralCoefficients`. -/
theorem spectralCoefficients_def {V k d : Type*} [Fintype V] [Fintype k]
    (Φ : Matrix V k ℝ) (D : Matrix V d ℝ) :
    spectralCoefficients Φ D = Φ.pinv * D := by
  rfl

/-- Unregularized least-squares functional map block `C = A_M * A_N.pinv` estimated from source
and target spectral descriptor coefficients `A_M` and `A_N`. -/
noncomputable def estimatedFunctionalMap {k_M k_N d : Type*} [Fintype k_N] [Fintype d]
    (A_M : Matrix k_M d ℝ) (A_N : Matrix k_N d ℝ) : Matrix k_M k_N ℝ :=
  A_M * A_N.pinv

/-- Definitional unfolding of `estimatedFunctionalMap`. -/
theorem estimatedFunctionalMap_def {k_M k_N d : Type*} [Fintype k_N] [Fintype d]
    (A_M : Matrix k_M d ℝ) (A_N : Matrix k_N d ℝ) :
    estimatedFunctionalMap A_M A_N = A_M * A_N.pinv := by
  rfl

/-- Global Frobenius least-squares optimality of `estimatedFunctionalMap A_M A_N`: it minimizes
`‖C * A_N - A_M‖ ^ 2` over all matrices `C`. -/
theorem estimatedFunctionalMap_minimizes_frob {k_M k_N d : Type*}
    [Fintype k_M] [Fintype k_N] [Fintype d]
    (A_M : Matrix k_M d ℝ) (A_N : Matrix k_N d ℝ) (C : Matrix k_M k_N ℝ) :
    ‖estimatedFunctionalMap A_M A_N * A_N - A_M‖ ^ 2 ≤ ‖C * A_N - A_M‖ ^ 2 :=
  frobenius_norm_sq_mul_pinv_le A_N A_M C

/-- Characterization of all minimizers of the real functional map data term
`‖C * A_N - A_M‖ ^ 2`. -/
theorem estimatedFunctionalMap_eq_iff_minimizes_frob {k_M k_N d : Type*}
    [Fintype k_M] [Fintype k_N] [Fintype d]
    (A_M : Matrix k_M d ℝ) (A_N : Matrix k_N d ℝ) (C : Matrix k_M k_N ℝ) :
    ‖C * A_N - A_M‖ ^ 2 = ‖estimatedFunctionalMap A_M A_N * A_N - A_M‖ ^ 2 ↔
      C * A_N = estimatedFunctionalMap A_M A_N * A_N :=
  frobenius_norm_sq_mul_sub_eq_min_iff A_N A_M C

/-- Orthogonal feature-space invariance of `estimatedFunctionalMap`: transforming descriptor
channels on the right by `O ∈ O(d)` leaves `estimatedFunctionalMap` unchanged. -/
theorem estimatedFunctionalMap_mul_orth {k_M k_N d : Type*}
    [Fintype k_N] [Fintype d] [DecidableEq d]
    (A_M : Matrix k_M d ℝ) (A_N : Matrix k_N d ℝ)
    {O : Matrix d d ℝ} (hO : O ∈ Matrix.orthogonalGroup d ℝ) :
    estimatedFunctionalMap (A_M * O) (A_N * O) = estimatedFunctionalMap A_M A_N := by
  have hOO : O * Oᵀ = 1 := by
    simpa only [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
      hO.2
  rw [estimatedFunctionalMap_def, estimatedFunctionalMap_def, pinv_mul_unitary A_N hO,
    Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.mul_assoc, ← Matrix.mul_assoc O, hOO,
    Matrix.one_mul]

/-- Left spectral-basis equivariance of `estimatedFunctionalMap`: transforming spectral bases on
the left by `O_M` and orthogonal `O_N ∈ O(k_N)` yields
`O_M * estimatedFunctionalMap A_M A_N * O_Nᵀ`. -/
theorem estimatedFunctionalMap_orth_mul {k_M k_M' k_N d : Type*}
    [Fintype k_M] [Fintype k_N] [DecidableEq k_N] [Fintype d]
    (O_M : Matrix k_M' k_M ℝ) {O_N : Matrix k_N k_N ℝ} (hO_N : O_N ∈ Matrix.orthogonalGroup k_N ℝ)
    (A_M : Matrix k_M d ℝ) (A_N : Matrix k_N d ℝ) :
    estimatedFunctionalMap (O_M * A_M) (O_N * A_N) =
      O_M * estimatedFunctionalMap A_M A_N * O_Nᵀ := by
  rw [estimatedFunctionalMap_def, estimatedFunctionalMap_def,
    pinv_unitary_mul hO_N A_N, Matrix.conjTranspose_eq_transpose_of_trivial]
  simp only [Matrix.mul_assoc]

section ComplexBlocks

open scoped ComplexOrder

/-- Spectral projection `B = Ψ.pinv * (G * D)` of tangent vector field descriptors `G * D` onto
the connection Laplacian eigenbasis `Ψ`. -/
noncomputable def complexSpectralCoefficients {V k d : Type*} [Fintype V] [Fintype k]
    (Ψ : Matrix V k ℂ) (G : Matrix V V ℂ) (D : Matrix V d ℂ) : Matrix k d ℂ :=
  Ψ.pinv * (G * D)

/-- Definitional unfolding of `complexSpectralCoefficients`. -/
theorem complexSpectralCoefficients_def {V k d : Type*} [Fintype V] [Fintype k]
    (Ψ : Matrix V k ℂ) (G : Matrix V V ℂ) (D : Matrix V d ℂ) :
    complexSpectralCoefficients Ψ G D = Ψ.pinv * (G * D) := by
  rfl

/-- Unregularized least-squares complex functional map block `Q = B_N * B_M.pinv` estimated from
source and target complex spectral vector field coefficients `B_M` and `B_N`. -/
noncomputable def estimatedComplexFunctionalMap {k_M k_N d : Type*} [Fintype k_M] [Fintype d]
    (B_M : Matrix k_M d ℂ) (B_N : Matrix k_N d ℂ) : Matrix k_N k_M ℂ :=
  B_N * B_M.pinv

/-- Definitional unfolding of `estimatedComplexFunctionalMap`. -/
theorem estimatedComplexFunctionalMap_def {k_M k_N d : Type*} [Fintype k_M] [Fintype d]
    (B_M : Matrix k_M d ℂ) (B_N : Matrix k_N d ℂ) :
    estimatedComplexFunctionalMap B_M B_N = B_N * B_M.pinv := by
  rfl

/-- Global Frobenius least-squares optimality of `estimatedComplexFunctionalMap B_M B_N`: it
minimizes `‖Q * B_M - B_N‖ ^ 2` over all matrices `Q`. -/
theorem estimatedComplexFunctionalMap_minimizes_frob {k_M k_N d : Type*}
    [Fintype k_M] [Fintype k_N] [Fintype d]
    (B_M : Matrix k_M d ℂ) (B_N : Matrix k_N d ℂ) (Q : Matrix k_N k_M ℂ) :
    ‖estimatedComplexFunctionalMap B_M B_N * B_M - B_N‖ ^ 2 ≤ ‖Q * B_M - B_N‖ ^ 2 :=
  frobenius_norm_sq_mul_pinv_le B_M B_N Q

/-- Characterization of all minimizers of the complex functional map data term
`‖Q * B_M - B_N‖ ^ 2`. -/
theorem estimatedComplexFunctionalMap_eq_iff_minimizes_frob {k_M k_N d : Type*}
    [Fintype k_M] [Fintype k_N] [Fintype d]
    (B_M : Matrix k_M d ℂ) (B_N : Matrix k_N d ℂ) (Q : Matrix k_N k_M ℂ) :
    ‖Q * B_M - B_N‖ ^ 2 =
        ‖estimatedComplexFunctionalMap B_M B_N * B_M - B_N‖ ^ 2 ↔
      Q * B_M = estimatedComplexFunctionalMap B_M B_N * B_M :=
  frobenius_norm_sq_mul_sub_eq_min_iff B_M B_N Q

/-- Unitary feature-space invariance of `estimatedComplexFunctionalMap`: transforming complex
descriptor channels on the right by `U ∈ U(d)` leaves `estimatedComplexFunctionalMap` unchanged. -/
theorem estimatedComplexFunctionalMap_mul_unitary {k_M k_N d : Type*}
    [Fintype k_M] [Fintype d] [DecidableEq d]
    (B_M : Matrix k_M d ℂ) (B_N : Matrix k_N d ℂ)
    {U : Matrix d d ℂ} (hU : U ∈ Matrix.unitaryGroup d ℂ) :
    estimatedComplexFunctionalMap (B_M * U) (B_N * U) = estimatedComplexFunctionalMap B_M B_N := by
  have hUU : U * Uᴴ = 1 := by
    simpa only [Matrix.star_eq_conjTranspose] using hU.2
  rw [estimatedComplexFunctionalMap_def, estimatedComplexFunctionalMap_def,
    pinv_mul_unitary B_M hU, Matrix.mul_assoc, ← Matrix.mul_assoc U, hUU, Matrix.one_mul]

/-- Left spectral-basis equivariance of `estimatedComplexFunctionalMap`: transforming connection
Laplacian bases on the left by unitary `U_M ∈ U(k_M)` and `U_N` yields
`U_N * estimatedComplexFunctionalMap B_M B_N * U_Mᴴ`. -/
theorem estimatedComplexFunctionalMap_unitary_mul {k_M k_N k_N' d : Type*}
    [Fintype k_M] [DecidableEq k_M] [Fintype k_N] [Fintype d]
    {U_M : Matrix k_M k_M ℂ} (hU_M : U_M ∈ Matrix.unitaryGroup k_M ℂ)
    (U_N : Matrix k_N' k_N ℂ)
    (B_M : Matrix k_M d ℂ) (B_N : Matrix k_N d ℂ) :
    estimatedComplexFunctionalMap (U_M * B_M) (U_N * B_N) =
      U_N * estimatedComplexFunctionalMap B_M B_N * U_Mᴴ := by
  rw [estimatedComplexFunctionalMap_def, estimatedComplexFunctionalMap_def,
    pinv_unitary_mul hU_M B_M]
  simp only [Matrix.mul_assoc]

end ComplexBlocks

end FunctionalMapBlocks

end Papers.arxiv_2204_13453
