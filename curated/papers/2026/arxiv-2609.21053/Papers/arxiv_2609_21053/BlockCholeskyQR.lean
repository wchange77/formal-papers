module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maximilian Haas-Heger and Jur van den Berg,
   "Square Root Gauss-Newton iLQR", arXiv:2609.21053 (v1), https://arxiv.org/abs/2609.21053v1.
   Original paper copyright (c) 2026 Maximilian Haas-Heger and Jur van den Berg, licensed under
   CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors or copyright holders is implied. See README.md. -/

public import PaperLib.Analysis.Matrix.Perturbation
public import PaperLib.NumericalAnalysis.LinearAlgebra.Householder

import PaperLib.Analysis.Matrix.Cholesky
import Mathlib.Algebra.Order.Star.Real
import TauCeti.Analysis.Matrix.Triangular
import TauCeti.LinearAlgebra.Matrix.Triangular

/-!
# Block Cholesky–Schur Factorization, Conditioning Square-Roots, and QR Extraction

This module formalizes the linear-algebraic and numerical-conditioning foundations of square-root
Gauss–Newton iLQR (`arXiv:2609.21053v1`, Sections 4 and 6) inside `Matrix`:

1. **Upper-triangular Cholesky factors and sign-uniqueness**: nonnegative-diagonal and
   positive-diagonal upper-triangular predicates `IsNonnegDiagUpperTriangular Matrix` and
   `IsPosDiagUpperTriangular Matrix`, the canonical factor `PosDef.upperCholesky` with
   uniqueness under nonnegative diagonal, and diagonal `±1` sign-uniqueness across arbitrary
   upper-triangular Cholesky factors.
2. **Condition-number square-root and diagonal-ratio health check**: spectral condition-number
   identities `(Uᵀ * U).l2CondNumber = U.l2CondNumber ^ 2` and
   `U.l2CondNumber = √Q.l2CondNumber` for nonsingular Gram factors, together with the triangular
   diagonal-ratio lower bounds `|U i i| / |U j j| ≤ U.l2CondNumber` and
   `((sup' |U i i|) / (inf' |U j j|)) ^ 2 ≤ (Uᵀ * U).l2CondNumber` and singularity detection via
   vanishing diagonal entries.
3. **Order-preserving `Fin (m + p)` block matrices and row stacking**: `fromFinBlocks`,
   block extractors `finBlock₀₀`–`finBlock₁₁`, upper-triangular block
   characterizations, and vertical row stacking `stackFinRows` with Gram-sum identity
   `(stackFinRows M₁ M₂)ᵀ * stackFinRows M₁ M₂ = M₁ᵀ * M₁ + M₂ᵀ * M₂`.
4. **$2 \times 2$ block Cholesky–Schur theorem**: general positive-semidefinite block Cholesky
   extraction around a positive-definite `(0, 0)` pivot without requiring full positive
   definiteness, sign-independent gain recovery `(finBlock₀₀ U)⁻¹ * finBlock₀₁ U = Q₀₀⁻¹ * Q₀₁`,
   top-row uniqueness under nonnegative pivot diagonal, closed-form positive-definite block
   Cholesky decomposition, and an explicit `(m = 1, p = 2)` singular-Schur non-uniqueness witness.
5. **QR-to-Cholesky extraction**: Gram preservation `Uᵀ * U = Mᵀ * M` for semi-orthogonal QR
   factors, thin QR Cholesky existence and uniqueness when `b ≤ a`, universal Q-less
   upper-triangularization `qlessUpperFactor` for all `a, b : ℕ`, and direct one-step block
   Schur gain and factor extraction from `qlessUpperFactor`.

## Main declarations

- `IsNonnegDiagUpperTriangular Matrix`, `IsPosDiagUpperTriangular Matrix`,
  `PosDef.upperCholesky`, `PosDef.eq_upperCholesky_of_isNonnegDiagUpperTriangular`,
  `PosDef.exists_diagonal_sign_eq_of_isUpperTriangular`.
- `l2CondNumber_transpose_mul_self_of_isUnit`,
  `l2CondNumber_eq_sqrt_of_transpose_mul_self_eq`, `abs_diag_le_l2_opNorm`,
  `inv_abs_diag_le_l2_opNorm_inv`, `div_abs_diag_le_l2CondNumber`,
  `sq_div_abs_diag_le_l2CondNumber_transpose_mul_self`,
  `sq_sup_div_inf_abs_diag_le_l2CondNumber_transpose_mul_self`,
  `IsUpperTriangular.det_eq_zero_iff_exists_diag_eq_zero`,
  `IsUpperTriangular.inf_abs_diag_eq_zero_iff_det_eq_zero`.
- `fromFinBlocks`, `finBlock₀₀`, `finBlock₀₁`, `finBlock₁₀`,
  `finBlock₁₁`, `isUpperTriangular_fromFinBlocks_iff`,
  `isNonnegDiagUpperTriangular_fromFinBlocks_zero_iff`, `stackFinRows`,
  `transpose_stackFinRows_mul_self`.
- `block_cholesky_schur`, `block_cholesky_top_row_unique`,
  `PosDef.schurComplement_posDef`, `PosDef.upperCholesky_fromFinBlocks`,
  `exists_singular_schur_nonunique_fin_one_two`.
- `IsUnitaryCols.transpose_mul_self_eq_of_eq_mul`, `exists_thin_qr_cholesky`,
  `thin_qr_cholesky_unique`, `qlessUpperFactor`,
  `isNonnegDiagUpperTriangular_qlessUpperFactor`,
  `transpose_qlessUpperFactor_mul_self`, `qlessUpperFactor_block_schur`.

## Source correspondence

- `\label{sec:sqrt}` (line 307): `l2CondNumber_transpose`,
  `l2CondNumber_transpose_mul_self_of_isUnit`,
  `l2CondNumber_eq_sqrt_of_transpose_mul_self_eq`,
  `PosDef.l2CondNumber_upperCholesky`.
- `\label{sec:cholesky_schur}`, Eqs. `\eqref{eq:cholesky}`–`\eqref{eq:sqrtq}` (lines 315–338, 354):
  `IsNonnegDiagUpperTriangular Matrix`, `isNonnegDiagUpperTriangular_def`,
  `IsPosDiagUpperTriangular Matrix`, `isPosDiagUpperTriangular_def`,
  `PosDef.upperCholesky`, `PosDef.upperCholesky_def`,
  `PosDef.eq_upperCholesky_of_isPosDiagUpperTriangular`,
  `PosDef.eq_upperCholesky_of_isNonnegDiagUpperTriangular`,
  `diagonal_sign_mul_isUpperTriangular_and_gram`,
  `PosDef.exists_diagonal_sign_eq_of_isUpperTriangular`,
  `fromFinBlocks`, `fromFinBlocks_def`, `finBlock₀₀`, `finBlock₀₀_def`,
  `finBlock₀₁`, `finBlock₀₁_def`, `finBlock₁₀`, `finBlock₁₀_def`,
  `finBlock₁₁`, `finBlock₁₁_def`, `finBlocks_ext_iff`,
  `block_cholesky_schur`, `block_cholesky_top_row_unique`,
  `PosDef.finBlock₀₀`, `PosDef.schurComplement_posDef`,
  `PosDef.upperCholesky_fromFinBlocks`,
  `exists_singular_schur_nonunique_fin_one_two`.
- `\label{sec:computing_sqrt_q}`, Eq. `\eqref{eq:matrixm}` (lines 340–360):
  `stackFinRows`, `stackFinRows_def`, `transpose_stackFinRows_mul_self`,
  `transpose_stackFinRows_mul_mul_self`,
  `transpose_mul_self_eq_of_eq_mul_of_transpose_mul_self_eq_one`,
  `IsUnitaryCols.transpose_mul_self_eq_of_eq_mul`, `exists_thin_qr_cholesky`,
  `thin_qr_cholesky_unique`,
  `exists_isNonnegDiagUpperTriangular_transpose_mul_self_eq`, `qlessUpperFactor`,
  `qlessUpperFactor_def`, `isNonnegDiagUpperTriangular_qlessUpperFactor`,
  `transpose_qlessUpperFactor_mul_self`, `qlessUpperFactor_eq_upperCholesky`,
  `qlessUpperFactor_block_schur`.
- `\label{sec:experiments}` (line 480): `abs_apply_le_l2_opNorm`,
  `abs_diag_le_l2_opNorm`, `inv_abs_diag_le_l2_opNorm_inv`,
  `div_abs_diag_le_l2CondNumber`,
  `sq_div_abs_diag_le_l2CondNumber_transpose_mul_self`,
  `sup_div_inf_abs_diag_le_l2CondNumber`,
  `sq_sup_div_inf_abs_diag_le_l2CondNumber_transpose_mul_self`,
  `PosDef.sq_sup_div_inf_upperCholesky_diag_le_l2CondNumber`,
  `IsUpperTriangular.det_eq_zero_iff_exists_diag_eq_zero`,
  `IsUpperTriangular.isUnit_iff_forall_diag_ne_zero`,
  `IsUpperTriangular.inf_abs_diag_eq_zero_iff_det_eq_zero`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2609_21053

open Matrix
open scoped Matrix Matrix.Norms.L2Operator

/-! ### 1. Upper-Triangular Cholesky Factors and Sign-Uniqueness -/

section UpperTriangularPredicates

/-- A real square matrix on `Fin d` is upper triangular with nonnegative diagonal entries when
`U.IsUpperTriangular` and `∀ i : Fin d, 0 ≤ U i i`. -/
def IsNonnegDiagUpperTriangular {d : ℕ} (U : Matrix (Fin d) (Fin d) ℝ) : Prop :=
  U.IsUpperTriangular ∧ ∀ i : Fin d, 0 ≤ U i i

/-- Definitional characterization of `IsNonnegDiagUpperTriangular Matrix`. -/
theorem isNonnegDiagUpperTriangular_def {d : ℕ} (U : Matrix (Fin d) (Fin d) ℝ) :
    IsNonnegDiagUpperTriangular U = (U.IsUpperTriangular ∧ ∀ i : Fin d, 0 ≤ U i i) := rfl

@[simp, grind =]
theorem isNonnegDiagUpperTriangular_iff {d : ℕ} {U : Matrix (Fin d) (Fin d) ℝ} :
    IsNonnegDiagUpperTriangular U ↔ U.IsUpperTriangular ∧ ∀ i : Fin d, 0 ≤ U i i := Iff.rfl

/-- An `IsNonnegDiagUpperTriangular` matrix is upper triangular. -/
theorem IsNonnegDiagUpperTriangular.isUpperTriangular {d : ℕ} {U : Matrix (Fin d) (Fin d) ℝ}
    (hU : IsNonnegDiagUpperTriangular U) : U.IsUpperTriangular := hU.1

/-- Every diagonal entry of an `IsNonnegDiagUpperTriangular` matrix is nonnegative. -/
theorem IsNonnegDiagUpperTriangular.diag_nonneg {d : ℕ} {U : Matrix (Fin d) (Fin d) ℝ}
    (hU : IsNonnegDiagUpperTriangular U) (i : Fin d) : 0 ≤ U i i := hU.2 i

/-- The zero matrix is upper triangular with nonnegative diagonal entries. -/
theorem isNonnegDiagUpperTriangular_zero {d : ℕ} :
    IsNonnegDiagUpperTriangular (0 : Matrix (Fin d) (Fin d) ℝ) :=
  ⟨blockTriangular_zero, fun _ ↦ le_rfl⟩

/-- The identity matrix is upper triangular with nonnegative diagonal entries. -/
theorem isNonnegDiagUpperTriangular_one {d : ℕ} :
    IsNonnegDiagUpperTriangular (1 : Matrix (Fin d) (Fin d) ℝ) :=
  ⟨blockTriangular_one, fun _ ↦ by simp only [one_apply_eq]; exact zero_le_one⟩

/-- A diagonal matrix is `IsNonnegDiagUpperTriangular` if and only if every diagonal entry is
nonnegative. -/
@[grind =]
theorem isNonnegDiagUpperTriangular_diagonal_iff {d : ℕ} {v : Fin d → ℝ} :
    IsNonnegDiagUpperTriangular (diagonal v) ↔ ∀ i : Fin d, 0 ≤ v i :=
  ⟨fun h i ↦ by simpa using h.2 i,
    fun hv ↦ ⟨blockTriangular_diagonal v, fun i ↦ by simpa using hv i⟩⟩

/-- Nonnegative scalar multiples preserve `IsNonnegDiagUpperTriangular Matrix`. -/
theorem IsNonnegDiagUpperTriangular.smul {d : ℕ} {U : Matrix (Fin d) (Fin d) ℝ}
    (hU : IsNonnegDiagUpperTriangular U) {c : ℝ} (hc : 0 ≤ c) :
    IsNonnegDiagUpperTriangular (c • U) :=
  ⟨fun _ _ hji ↦ by simp [hU.1 hji], fun i ↦ mul_nonneg hc (hU.2 i)⟩

/-- Matrix multiplication preserves `IsNonnegDiagUpperTriangular Matrix`. -/
theorem IsNonnegDiagUpperTriangular.mul {d : ℕ} {U V : Matrix (Fin d) (Fin d) ℝ}
    (hU : IsNonnegDiagUpperTriangular U) (hV : IsNonnegDiagUpperTriangular V) :
    IsNonnegDiagUpperTriangular (U * V) :=
  ⟨hU.1.mul hV.1, fun i ↦ by
    rw [mul_apply_diag_of_isUpperTriangular hU.1 hV.1]; exact mul_nonneg (hU.2 i) (hV.2 i)⟩

/-- A real square matrix on `Fin d` is upper triangular with strictly positive diagonal entries
when `U.IsUpperTriangular` and `∀ i : Fin d, 0 < U i i`. -/
def IsPosDiagUpperTriangular {d : ℕ} (U : Matrix (Fin d) (Fin d) ℝ) : Prop :=
  U.IsUpperTriangular ∧ ∀ i : Fin d, 0 < U i i

/-- Definitional characterization of `IsPosDiagUpperTriangular Matrix`. -/
theorem isPosDiagUpperTriangular_def {d : ℕ} (U : Matrix (Fin d) (Fin d) ℝ) :
    IsPosDiagUpperTriangular U = (U.IsUpperTriangular ∧ ∀ i : Fin d, 0 < U i i) := rfl

@[simp, grind =]
theorem isPosDiagUpperTriangular_iff {d : ℕ} {U : Matrix (Fin d) (Fin d) ℝ} :
    IsPosDiagUpperTriangular U ↔ U.IsUpperTriangular ∧ ∀ i : Fin d, 0 < U i i := Iff.rfl

/-- An `IsPosDiagUpperTriangular` matrix is upper triangular. -/
theorem IsPosDiagUpperTriangular.isUpperTriangular {d : ℕ} {U : Matrix (Fin d) (Fin d) ℝ}
    (hU : IsPosDiagUpperTriangular U) : U.IsUpperTriangular := hU.1

/-- Every diagonal entry of an `IsPosDiagUpperTriangular` matrix is strictly positive. -/
theorem IsPosDiagUpperTriangular.diag_pos {d : ℕ} {U : Matrix (Fin d) (Fin d) ℝ}
    (hU : IsPosDiagUpperTriangular U) (i : Fin d) : 0 < U i i := hU.2 i

/-- Every diagonal entry of an `IsPosDiagUpperTriangular` matrix is nonzero. -/
theorem IsPosDiagUpperTriangular.diag_ne_zero {d : ℕ} {U : Matrix (Fin d) (Fin d) ℝ}
    (hU : IsPosDiagUpperTriangular U) (i : Fin d) : U i i ≠ 0 := (hU.2 i).ne'

/-- Every positive-diagonal upper-triangular matrix has nonnegative diagonal entries. -/
theorem IsPosDiagUpperTriangular.isNonnegDiagUpperTriangular {d : ℕ}
    {U : Matrix (Fin d) (Fin d) ℝ} (hU : IsPosDiagUpperTriangular U) :
    IsNonnegDiagUpperTriangular U :=
  ⟨hU.1, fun i ↦ (hU.2 i).le⟩

/-- The identity matrix is upper triangular with strictly positive diagonal entries. -/
theorem isPosDiagUpperTriangular_one {d : ℕ} :
    IsPosDiagUpperTriangular (1 : Matrix (Fin d) (Fin d) ℝ) :=
  ⟨blockTriangular_one, fun _ ↦ by simp only [one_apply_eq]; exact zero_lt_one⟩

/-- A diagonal matrix is `IsPosDiagUpperTriangular` if and only if every diagonal entry is strictly
positive. -/
@[grind =]
theorem isPosDiagUpperTriangular_diagonal_iff {d : ℕ} {v : Fin d → ℝ} :
    IsPosDiagUpperTriangular (diagonal v) ↔ ∀ i : Fin d, 0 < v i :=
  ⟨fun h i ↦ by simpa using h.2 i,
    fun hv ↦ ⟨blockTriangular_diagonal v, fun i ↦ by simpa using hv i⟩⟩

/-- Strictly positive scalar multiples preserve `IsPosDiagUpperTriangular Matrix`. -/
theorem IsPosDiagUpperTriangular.smul {d : ℕ} {U : Matrix (Fin d) (Fin d) ℝ}
    (hU : IsPosDiagUpperTriangular U) {c : ℝ} (hc : 0 < c) :
    IsPosDiagUpperTriangular (c • U) :=
  ⟨fun _ _ hji ↦ by simp [hU.1 hji], fun i ↦ mul_pos hc (hU.2 i)⟩

/-- An upper-triangular matrix has zero determinant if and only if at least one diagonal entry is
zero. -/
theorem IsUpperTriangular.det_eq_zero_iff_exists_diag_eq_zero {d : ℕ}
    {U : Matrix (Fin d) (Fin d) ℝ} (hU : U.IsUpperTriangular) :
    U.det = 0 ↔ ∃ i : Fin d, U i i = 0 := by
  rw [det_of_isUpperTriangular hU, Finset.prod_eq_zero_iff]
  simp

/-- An upper-triangular real matrix is a unit if and only if every diagonal entry is nonzero. -/
theorem IsUpperTriangular.isUnit_iff_forall_diag_ne_zero {d : ℕ}
    {U : Matrix (Fin d) (Fin d) ℝ} (hU : U.IsUpperTriangular) :
    IsUnit U ↔ ∀ i : Fin d, U i i ≠ 0 := by
  rw [U.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, not_iff_comm,
    IsUpperTriangular.det_eq_zero_iff_exists_diag_eq_zero hU]
  push Not; rfl

/-- On a nonempty index set, the minimum absolute diagonal entry of an upper-triangular matrix
vanishes if and only if the matrix is singular (`U.det = 0`). -/
theorem IsUpperTriangular.inf_abs_diag_eq_zero_iff_det_eq_zero {d : ℕ}
    {U : Matrix (Fin d) (Fin d) ℝ} (hU : U.IsUpperTriangular)
    (hne : (Finset.univ : Finset (Fin d)).Nonempty) :
    (Finset.univ.inf' hne fun j ↦ |U j j|) = 0 ↔ U.det = 0 := by
  rw [IsUpperTriangular.det_eq_zero_iff_exists_diag_eq_zero hU]
  refine ⟨fun h0 ↦ ?_, fun ⟨i, hi⟩ ↦ ?_⟩
  · obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_inf' hne (fun j : Fin d ↦ |U j j|)
    exact ⟨i, abs_eq_zero.mp (hi.symm.trans h0)⟩
  · refine le_antisymm ?_
      ((Finset.le_inf'_iff hne (fun j : Fin d ↦ |U j j|)).mpr fun j _ ↦ abs_nonneg _)
    exact (Finset.inf'_le (fun j : Fin d ↦ |U j j|) (Finset.mem_univ i)).trans_eq
      (by rw [hi, abs_zero])

/-- For any nonsingular upper-triangular matrix `U`, each diagonal entry of `U⁻¹` is the
reciprocal of the corresponding diagonal entry of `U`. -/
theorem IsUpperTriangular.inv_apply_diag_of_isUnit {d : ℕ} {U : Matrix (Fin d) (Fin d) ℝ}
    (hUtri : U.IsUpperTriangular) (hU : IsUnit U) (i : Fin d) :
    U⁻¹ i i = (U i i)⁻¹ := by
  have hdet : IsUnit U.det := U.isUnit_iff_isUnit_det.mp hU
  let _ : Invertible U := invertibleOfIsUnitDet U hdet
  exact eq_inv_of_mul_eq_one_left (inv_apply_diag_mul_of_isUpperTriangular hUtri i)

/-- Every positive-diagonal upper-triangular matrix has strictly positive determinant. -/
theorem IsPosDiagUpperTriangular.det_pos {d : ℕ} {U : Matrix (Fin d) (Fin d) ℝ}
    (hU : IsPosDiagUpperTriangular U) : 0 < U.det := by
  rw [det_of_isUpperTriangular hU.1]
  exact Finset.prod_pos fun i _ ↦ hU.2 i

/-- Every positive-diagonal upper-triangular matrix has nonzero determinant. -/
theorem IsPosDiagUpperTriangular.det_ne_zero {d : ℕ} {U : Matrix (Fin d) (Fin d) ℝ}
    (hU : IsPosDiagUpperTriangular U) : U.det ≠ 0 := hU.det_pos.ne'

/-- Every positive-diagonal upper-triangular matrix has unit determinant. -/
theorem IsPosDiagUpperTriangular.isUnit_det {d : ℕ} {U : Matrix (Fin d) (Fin d) ℝ}
    (hU : IsPosDiagUpperTriangular U) : IsUnit U.det :=
  isUnit_iff_ne_zero.mpr hU.det_ne_zero

/-- Every positive-diagonal upper-triangular matrix is invertible (`IsUnit`). -/
theorem IsPosDiagUpperTriangular.isUnit {d : ℕ} {U : Matrix (Fin d) (Fin d) ℝ}
    (hU : IsPosDiagUpperTriangular U) : IsUnit U :=
  (isUnit_iff_isUnit_det U).mpr hU.isUnit_det

/-- Matrix multiplication preserves `IsPosDiagUpperTriangular Matrix`. -/
theorem IsPosDiagUpperTriangular.mul {d : ℕ} {U V : Matrix (Fin d) (Fin d) ℝ}
    (hU : IsPosDiagUpperTriangular U) (hV : IsPosDiagUpperTriangular V) :
    IsPosDiagUpperTriangular (U * V) :=
  ⟨hU.1.mul hV.1, fun i ↦ by
    rw [mul_apply_diag_of_isUpperTriangular hU.1 hV.1]; exact mul_pos (hU.2 i) (hV.2 i)⟩

/-- For `hU : IsPosDiagUpperTriangular U`, `U⁻¹ i i = (U i i)⁻¹`. -/
theorem IsPosDiagUpperTriangular.inv_apply_diag {d : ℕ} {U : Matrix (Fin d) (Fin d) ℝ}
    (hU : IsPosDiagUpperTriangular U) (i : Fin d) : U⁻¹ i i = (U i i)⁻¹ :=
  IsUpperTriangular.inv_apply_diag_of_isUnit hU.1 hU.isUnit i

/-- Matrix inversion preserves `IsPosDiagUpperTriangular Matrix`. -/
theorem IsPosDiagUpperTriangular.inv {d : ℕ} {U : Matrix (Fin d) (Fin d) ℝ}
    (hU : IsPosDiagUpperTriangular U) : IsPosDiagUpperTriangular U⁻¹ := by
  let _ : Invertible U := invertibleOfIsUnitDet U hU.isUnit_det
  exact ⟨blockTriangular_inv_of_blockTriangular hU.1,
    fun i ↦ by rw [hU.inv_apply_diag i]; exact inv_pos.mpr (hU.2 i)⟩

end UpperTriangularPredicates

section UpperCholesky

/-- Positive-diagonal upper-triangular matrices are uniquely determined by their Gram product
`Uᵀ * U`. -/
theorem IsPosDiagUpperTriangular.eq_of_transpose_mul_self_eq {d : ℕ}
    {U₁ U₂ : Matrix (Fin d) (Fin d) ℝ} (hU₁ : IsPosDiagUpperTriangular U₁)
    (hU₂ : IsPosDiagUpperTriangular U₂) (hgram : U₁ᵀ * U₁ = U₂ᵀ * U₂) : U₁ = U₂ := by
  have hM : IsPosDiagUpperTriangular (U₂ * U₁⁻¹) := hU₂.mul hU₁.inv
  have hinv_tr : (U₁⁻¹)ᵀ * U₁ᵀ = 1 := by
    rw [← transpose_mul, mul_nonsing_inv U₁ hU₁.isUnit_det, transpose_one]
  have hunitary : U₂ * U₁⁻¹ ∈ unitaryGroup (Fin d) ℝ := by
    rw [mem_unitaryGroup_iff', star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial]
    calc (U₂ * U₁⁻¹)ᵀ * (U₂ * U₁⁻¹) = (U₁⁻¹)ᵀ * (U₂ᵀ * U₂) * U₁⁻¹ := by
          simp only [transpose_mul, Matrix.mul_assoc]
      _ = (U₁⁻¹)ᵀ * (U₁ᵀ * U₁) * U₁⁻¹ := by rw [← hgram]
      _ = ((U₁⁻¹)ᵀ * U₁ᵀ) * (U₁ * U₁⁻¹) := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hinv_tr, mul_nonsing_inv U₁ hU₁.isUnit_det, one_mul]
  have hone : U₂ * U₁⁻¹ = 1 := hM.1.eq_one_of_mem_unitaryGroup hunitary hM.2
  calc U₁ = 1 * U₁ := (Matrix.one_mul U₁).symm
    _ = (U₂ * U₁⁻¹) * U₁ := by rw [← hone]
    _ = U₂ := by rw [Matrix.mul_assoc, nonsing_inv_mul U₁ hU₁.isUnit_det, Matrix.mul_one]

/-- Any factor `U` satisfying `Uᵀ * U = Q` for a positive-definite matrix `Q` is invertible. -/
theorem PosDef.isUnit_of_transpose_mul_self_eq {d : ℕ} {Q U : Matrix (Fin d) (Fin d) ℝ}
    (hQ : Q.PosDef) (hU : Uᵀ * U = Q) : IsUnit U := by
  have hdet_ne : U.det ≠ 0 := fun h0 ↦ hQ.det_pos.ne' <| by
    rw [← hU, det_mul, det_transpose, h0, mul_zero]
  exact U.isUnit_iff_isUnit_det.mpr (isUnit_iff_ne_zero.mpr hdet_ne)

/-- If `Q` is positive definite and `U` is upper triangular with nonnegative diagonal satisfying
`Uᵀ * U = Q`, then `U` automatically has strictly positive diagonal entries. -/
theorem PosDef.isPosDiagUpperTriangular_of_isNonnegDiagUpperTriangular {d : ℕ}
    {Q U : Matrix (Fin d) (Fin d) ℝ} (hQ : Q.PosDef) (hU : IsNonnegDiagUpperTriangular U)
    (hgram : Uᵀ * U = Q) : IsPosDiagUpperTriangular U := by
  have hne : ∀ i : Fin d, U i i ≠ 0 :=
    (IsUpperTriangular.isUnit_iff_forall_diag_ne_zero hU.1).mp
      (PosDef.isUnit_of_transpose_mul_self_eq hQ hgram)
  exact ⟨hU.1, fun i ↦ lt_of_le_of_ne (hU.2 i) (hne i).symm⟩

/-- Every positive-definite real matrix admits an upper-triangular Cholesky factor with strictly
positive diagonal entries. -/
theorem PosDef.exists_isPosDiagUpperTriangular_transpose_mul_self {d : ℕ}
    {Q : Matrix (Fin d) (Fin d) ℝ} (hQ : Q.PosDef) :
    ∃ U : Matrix (Fin d) (Fin d) ℝ, IsPosDiagUpperTriangular U ∧ Uᵀ * U = Q := by
  obtain ⟨U, hUtri, hUnonneg, hgram⟩ := hQ.posSemidef.exists_isUpperTriangular_transpose_mul_self
  exact ⟨U, PosDef.isPosDiagUpperTriangular_of_isNonnegDiagUpperTriangular hQ
    ⟨hUtri, hUnonneg⟩ hgram.symm,
    hgram.symm⟩

/-- Canonical positive-diagonal upper-triangular Cholesky factor `√Q` of a positive-definite real
matrix `Q : Matrix (Fin d) (Fin d) ℝ`, satisfying
`IsPosDiagUpperTriangular (PosDef.upperCholesky hQ)` and
`(PosDef.upperCholesky hQ)ᵀ * PosDef.upperCholesky hQ = Q`. -/
noncomputable def PosDef.upperCholesky {d : ℕ} {Q : Matrix (Fin d) (Fin d) ℝ}
    (hQ : Q.PosDef) : Matrix (Fin d) (Fin d) ℝ :=
  (PosDef.exists_isPosDiagUpperTriangular_transpose_mul_self hQ).choose

/-- Definitional expansion of `PosDef.upperCholesky`. -/
theorem PosDef.upperCholesky_def {d : ℕ} {Q : Matrix (Fin d) (Fin d) ℝ} (hQ : Q.PosDef) :
    PosDef.upperCholesky hQ =
      (PosDef.exists_isPosDiagUpperTriangular_transpose_mul_self hQ).choose := rfl

/-- `PosDef.upperCholesky hQ` is upper triangular with strictly positive diagonal entries. -/
theorem PosDef.isPosDiagUpperTriangular_upperCholesky {d : ℕ} {Q : Matrix (Fin d) (Fin d) ℝ}
    (hQ : Q.PosDef) : IsPosDiagUpperTriangular (PosDef.upperCholesky hQ) :=
  (PosDef.exists_isPosDiagUpperTriangular_transpose_mul_self hQ).choose_spec.1

/-- `PosDef.upperCholesky hQ` is upper triangular with nonnegative diagonal entries. -/
theorem PosDef.isNonnegDiagUpperTriangular_upperCholesky {d : ℕ} {Q : Matrix (Fin d) (Fin d) ℝ}
    (hQ : Q.PosDef) : IsNonnegDiagUpperTriangular (PosDef.upperCholesky hQ) :=
  (PosDef.isPosDiagUpperTriangular_upperCholesky hQ).isNonnegDiagUpperTriangular

/-- `PosDef.upperCholesky hQ` is upper triangular. -/
theorem PosDef.isUpperTriangular_upperCholesky {d : ℕ} {Q : Matrix (Fin d) (Fin d) ℝ}
    (hQ : Q.PosDef) : (PosDef.upperCholesky hQ).IsUpperTriangular :=
  (PosDef.isPosDiagUpperTriangular_upperCholesky hQ).1

/-- Every diagonal entry of `PosDef.upperCholesky hQ` is strictly positive. -/
theorem PosDef.upperCholesky_diag_pos {d : ℕ} {Q : Matrix (Fin d) (Fin d) ℝ}
    (hQ : Q.PosDef) (i : Fin d) : 0 < (PosDef.upperCholesky hQ) i i :=
  (PosDef.isPosDiagUpperTriangular_upperCholesky hQ).2 i

/-- `PosDef.upperCholesky hQ` is invertible (`IsUnit`). -/
theorem PosDef.isUnit_upperCholesky {d : ℕ} {Q : Matrix (Fin d) (Fin d) ℝ}
    (hQ : Q.PosDef) : IsUnit (PosDef.upperCholesky hQ) :=
  (PosDef.isPosDiagUpperTriangular_upperCholesky hQ).isUnit

/-- Cholesky Gram reconstruction `(PosDef.upperCholesky hQ)ᵀ * PosDef.upperCholesky hQ = Q`. -/
@[simp, grind =]
theorem PosDef.transpose_upperCholesky_mul_self {d : ℕ} {Q : Matrix (Fin d) (Fin d) ℝ}
    (hQ : Q.PosDef) : (PosDef.upperCholesky hQ)ᵀ * PosDef.upperCholesky hQ = Q :=
  (PosDef.exists_isPosDiagUpperTriangular_transpose_mul_self hQ).choose_spec.2

/-- **Uniqueness of positive-diagonal upper-triangular Cholesky factors**: if
`IsPosDiagUpperTriangular U` and `Uᵀ * U = Q`, then `U = PosDef.upperCholesky hQ`. -/
theorem PosDef.eq_upperCholesky_of_isPosDiagUpperTriangular {d : ℕ}
    {Q U : Matrix (Fin d) (Fin d) ℝ} (hQ : Q.PosDef) (hU : IsPosDiagUpperTriangular U)
    (hgram : Uᵀ * U = Q) : U = PosDef.upperCholesky hQ :=
  hU.eq_of_transpose_mul_self_eq (PosDef.isPosDiagUpperTriangular_upperCholesky hQ)
    (hgram.trans (PosDef.transpose_upperCholesky_mul_self hQ).symm)

/-- **Uniqueness of nonnegative-diagonal upper-triangular Cholesky factors**: if
`IsNonnegDiagUpperTriangular U` and `Uᵀ * U = Q` for `hQ : Q.PosDef`, then
`U = PosDef.upperCholesky hQ`. -/
theorem PosDef.eq_upperCholesky_of_isNonnegDiagUpperTriangular {d : ℕ}
    {Q U : Matrix (Fin d) (Fin d) ℝ} (hQ : Q.PosDef) (hU : IsNonnegDiagUpperTriangular U)
    (hgram : Uᵀ * U = Q) : U = PosDef.upperCholesky hQ :=
  PosDef.eq_upperCholesky_of_isPosDiagUpperTriangular hQ
    (PosDef.isPosDiagUpperTriangular_of_isNonnegDiagUpperTriangular hQ hU hgram) hgram

/-- Existence and uniqueness of the positive-diagonal upper-triangular Cholesky factor of `Q`. -/
theorem PosDef.existsUnique_isPosDiagUpperTriangular_transpose_mul_self {d : ℕ}
    {Q : Matrix (Fin d) (Fin d) ℝ} (hQ : Q.PosDef) :
    ∃! U : Matrix (Fin d) (Fin d) ℝ, IsPosDiagUpperTriangular U ∧ Uᵀ * U = Q :=
  ⟨PosDef.upperCholesky hQ,
    ⟨PosDef.isPosDiagUpperTriangular_upperCholesky hQ, PosDef.transpose_upperCholesky_mul_self hQ⟩,
    fun _ ⟨hU, hgram⟩ ↦ PosDef.eq_upperCholesky_of_isPosDiagUpperTriangular hQ hU hgram⟩

/-- Left-multiplying an upper-triangular factor `U₁` of `Q` by a `±1` diagonal sign matrix
preserves upper-triangularity and the Gram product `Q`. -/
theorem diagonal_sign_mul_isUpperTriangular_and_gram {d : ℕ}
    {U₁ Q : Matrix (Fin d) (Fin d) ℝ} {s : Fin d → ℝ}
    (hU₁ : U₁.IsUpperTriangular) (hgram : U₁ᵀ * U₁ = Q)
    (hs : ∀ i : Fin d, s i = 1 ∨ s i = -1) :
    (diagonal s * U₁).IsUpperTriangular ∧ (diagonal s * U₁)ᵀ * (diagonal s * U₁) = Q := by
  have hs_sq : diagonal s * diagonal s = 1 := by
    rw [diagonal_mul_diagonal]
    convert diagonal_one (n := Fin d) (α := ℝ) with i
    rcases hs i with h | h <;> simp [h]
  refine ⟨(blockTriangular_diagonal s).mul hU₁, ?_⟩
  calc (diagonal s * U₁)ᵀ * (diagonal s * U₁)
      = U₁ᵀ * (diagonal s * diagonal s) * U₁ := by
        simp only [transpose_mul, diagonal_transpose, Matrix.mul_assoc]
    _ = U₁ᵀ * U₁ := by rw [hs_sq, Matrix.mul_one]
    _ = Q := hgram

/-- **Sign-uniqueness of upper-triangular Cholesky factors**: for `hQ : Q.PosDef`, any two
upper-triangular matrices `U₁, U₂` satisfying `U₁ᵀ * U₁ = Q` and `U₂ᵀ * U₂ = Q` differ on the
left by a diagonal `±1` sign matrix `diagonal s`. -/
theorem PosDef.exists_diagonal_sign_eq_of_isUpperTriangular {d : ℕ}
    {Q U₁ U₂ : Matrix (Fin d) (Fin d) ℝ} (hQ : Q.PosDef)
    (hU₁ : U₁.IsUpperTriangular) (hU₂ : U₂.IsUpperTriangular)
    (hgram₁ : U₁ᵀ * U₁ = Q) (hgram₂ : U₂ᵀ * U₂ = Q) :
    ∃ s : Fin d → ℝ, (∀ i : Fin d, s i = 1 ∨ s i = -1) ∧ U₂ = diagonal s * U₁ := by
  have hne₁ : ∀ i : Fin d, U₁ i i ≠ 0 :=
    (IsUpperTriangular.isUnit_iff_forall_diag_ne_zero hU₁).mp
      (PosDef.isUnit_of_transpose_mul_self_eq hQ hgram₁)
  have hne₂ : ∀ i : Fin d, U₂ i i ≠ 0 :=
    (IsUpperTriangular.isUnit_iff_forall_diag_ne_zero hU₂).mp
      (PosDef.isUnit_of_transpose_mul_self_eq hQ hgram₂)
  let σ₁ : Fin d → ℝ := fun i ↦ if 0 < U₁ i i then 1 else -1
  let σ₂ : Fin d → ℝ := fun i ↦ if 0 < U₂ i i then 1 else -1
  have hσ₁ : ∀ i : Fin d, σ₁ i = 1 ∨ σ₁ i = -1 := fun i ↦ by
    dsimp [σ₁]; split_ifs <;> simp
  have hσ₂ : ∀ i : Fin d, σ₂ i = 1 ∨ σ₂ i = -1 := fun i ↦ by
    dsimp [σ₂]; split_ifs <;> simp
  have hpos₁ : IsPosDiagUpperTriangular (diagonal σ₁ * U₁) := by
    refine ⟨(blockTriangular_diagonal σ₁).mul hU₁, fun i ↦ ?_⟩
    rw [mul_apply_diag_of_isUpperTriangular (blockTriangular_diagonal σ₁) hU₁, diagonal_apply_eq]
    dsimp [σ₁]; split_ifs with h
    · linarith
    · have hlt : U₁ i i < 0 := lt_of_le_of_ne (not_lt.mp h) (hne₁ i)
      linarith
  have hpos₂ : IsPosDiagUpperTriangular (diagonal σ₂ * U₂) := by
    refine ⟨(blockTriangular_diagonal σ₂).mul hU₂, fun i ↦ ?_⟩
    rw [mul_apply_diag_of_isUpperTriangular (blockTriangular_diagonal σ₂) hU₂, diagonal_apply_eq]
    dsimp [σ₂]; split_ifs with h
    · linarith
    · have hlt : U₂ i i < 0 := lt_of_le_of_ne (not_lt.mp h) (hne₂ i)
      linarith
  have heq₁ : diagonal σ₁ * U₁ = PosDef.upperCholesky hQ :=
    PosDef.eq_upperCholesky_of_isPosDiagUpperTriangular hQ hpos₁
      (diagonal_sign_mul_isUpperTriangular_and_gram hU₁ hgram₁ hσ₁).2
  have heq₂ : diagonal σ₂ * U₂ = PosDef.upperCholesky hQ :=
    PosDef.eq_upperCholesky_of_isPosDiagUpperTriangular hQ hpos₂
      (diagonal_sign_mul_isUpperTriangular_and_gram hU₂ hgram₂ hσ₂).2
  have hσ₂_sq : diagonal σ₂ * diagonal σ₂ = 1 := by
    rw [diagonal_mul_diagonal]
    convert diagonal_one (n := Fin d) (α := ℝ) with i
    rcases hσ₂ i with h | h <;> simp [h]
  refine ⟨fun i ↦ σ₂ i * σ₁ i, fun i ↦ ?_, ?_⟩
  · rcases hσ₂ i with h₂ | h₂ <;> rcases hσ₁ i with h₁ | h₁ <;> simp [h₂, h₁]
  · calc U₂ = 1 * U₂ := (Matrix.one_mul U₂).symm
      _ = (diagonal σ₂ * diagonal σ₂) * U₂ := by rw [hσ₂_sq]
      _ = diagonal σ₂ * (diagonal σ₂ * U₂) := by rw [Matrix.mul_assoc]
      _ = diagonal σ₂ * (diagonal σ₁ * U₁) := by rw [heq₂, heq₁]
      _ = diagonal (fun i ↦ σ₂ i * σ₁ i) * U₁ := by
        rw [← Matrix.mul_assoc, diagonal_mul_diagonal]

end UpperCholesky

/-! ### 2. Condition Number Square-Root and Diagonal-Ratio Health Check -/

section ConditioningAndHealthCheck

/-- Over `ℝ`, matrix transposition preserves `l2CondNumber`. -/
@[simp, grind =]
theorem l2CondNumber_transpose {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) :
    Aᵀ.l2CondNumber = A.l2CondNumber := by
  simpa only [conjTranspose_eq_transpose_of_trivial] using l2CondNumber_conjTranspose A

/-- **Gram condition-number squaring**: for any nonsingular matrix `U : Matrix (Fin d) (Fin d) ℝ`,
the Euclidean condition number of `Uᵀ * U` is the square of `U.l2CondNumber`. -/
theorem l2CondNumber_transpose_mul_self_of_isUnit {d : ℕ} {U : Matrix (Fin d) (Fin d) ℝ}
    (hU : IsUnit U) : (Uᵀ * U).l2CondNumber = U.l2CondNumber ^ 2 := by
  have hdet : IsUnit U.det := U.isUnit_iff_isUnit_det.mp hU
  have hinv : (Uᵀ * U)⁻¹ = U⁻¹ * (U⁻¹)ᵀ := Matrix.inv_eq_right_inv <| by
    calc (Uᵀ * U) * (U⁻¹ * (U⁻¹)ᵀ)
        = Uᵀ * (U * U⁻¹) * (U⁻¹)ᵀ := by simp only [Matrix.mul_assoc]
      _ = Uᵀ * (U⁻¹)ᵀ := by rw [mul_nonsing_inv U hdet, Matrix.mul_one]
      _ = (U⁻¹ * U)ᵀ := (transpose_mul U⁻¹ U).symm
      _ = 1 := by rw [nonsing_inv_mul U hdet, transpose_one]
  have hinv_norm : ‖(Uᵀ * U)⁻¹‖ = ‖U⁻¹‖ ^ 2 := by
    calc ‖(Uᵀ * U)⁻¹‖ = ‖((U⁻¹)ᵀ)ᵀ * (U⁻¹)ᵀ‖ := by rw [hinv, transpose_transpose]
      _ = ‖(U⁻¹)ᵀ‖ ^ 2 := l2_opNorm_transpose_mul_self (U⁻¹)ᵀ
      _ = ‖U⁻¹‖ ^ 2 := by rw [l2_opNorm_transpose]
  rw [l2CondNumber_def, l2CondNumber_def, l2_opNorm_transpose_mul_self, hinv_norm]
  ring

/-- **Square-root conditioning of Cholesky/Gram factors**: if `Q` is positive definite and
`Uᵀ * U = Q`, then `U.l2CondNumber = √Q.l2CondNumber`. -/
theorem l2CondNumber_eq_sqrt_of_transpose_mul_self_eq {d : ℕ}
    {U Q : Matrix (Fin d) (Fin d) ℝ} (hQ : Q.PosDef) (hU : Uᵀ * U = Q) :
    U.l2CondNumber = Real.sqrt Q.l2CondNumber := by
  have hunit : IsUnit U := PosDef.isUnit_of_transpose_mul_self_eq hQ hU
  rw [← hU, l2CondNumber_transpose_mul_self_of_isUnit hunit, Real.sqrt_sq U.l2CondNumber_nonneg]

/-- The canonical Cholesky factor `PosDef.upperCholesky hQ` has Euclidean condition number
`√Q.l2CondNumber`. -/
theorem PosDef.l2CondNumber_upperCholesky {d : ℕ} {Q : Matrix (Fin d) (Fin d) ℝ}
    (hQ : Q.PosDef) : (PosDef.upperCholesky hQ).l2CondNumber = Real.sqrt Q.l2CondNumber :=
  l2CondNumber_eq_sqrt_of_transpose_mul_self_eq hQ (PosDef.transpose_upperCholesky_mul_self hQ)

/-- Every entry magnitude `|A i j|` of a real rectangular matrix is bounded above by its Euclidean
`ℓ₂` operator norm `‖A‖`. -/
theorem abs_apply_le_l2_opNorm {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (i : Fin m) (j : Fin n) : |A i j| ≤ ‖A‖ := by
  let ej : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single j 1
  have hej_norm : ‖ej‖ = 1 := by simp [ej]
  have hcoord : (A.toEuclideanLin ej).ofLp i = A i j := by
    change (A *ᵥ ej.ofLp) i = A i j
    rw [mulVec, dotProduct, Finset.sum_eq_single j]
    · simp [ej]
    · intro k _ hkj; simp [ej, hkj]
    · exact fun h ↦ absurd (Finset.mem_univ j) h
  calc |A i j| = ‖(A.toEuclideanLin ej).ofLp i‖ := by rw [hcoord, Real.norm_eq_abs]
    _ ≤ ‖A.toEuclideanLin ej‖ := PiLp.norm_apply_le (A.toEuclideanLin ej) i
    _ ≤ ‖A‖ * ‖ej‖ := norm_toEuclideanLin_le A ej
    _ = ‖A‖ := by rw [hej_norm, mul_one]

/-- Every diagonal magnitude `|U i i|` is bounded above by the Euclidean `ℓ₂` operator norm
`‖U‖`. -/
theorem abs_diag_le_l2_opNorm {d : ℕ} (U : Matrix (Fin d) (Fin d) ℝ) (i : Fin d) :
    |U i i| ≤ ‖U‖ :=
  abs_apply_le_l2_opNorm U i i

/-- Every diagonal entry of a nonsingular upper-triangular matrix has strictly positive absolute
value. -/
theorem IsUpperTriangular.abs_diag_pos_of_isUnit {d : ℕ} {U : Matrix (Fin d) (Fin d) ℝ}
    (hUtri : U.IsUpperTriangular) (hU : IsUnit U) (j : Fin d) : 0 < |U j j| :=
  abs_pos.mpr ((IsUpperTriangular.isUnit_iff_forall_diag_ne_zero hUtri).mp hU j)

/-- For a nonsingular upper-triangular matrix `U`, every reciprocal diagonal magnitude `|U j j|⁻¹`
is bounded above by `‖U⁻¹‖`. -/
theorem inv_abs_diag_le_l2_opNorm_inv {d : ℕ} {U : Matrix (Fin d) (Fin d) ℝ}
    (hUtri : U.IsUpperTriangular) (hU : IsUnit U) (j : Fin d) :
    |U j j|⁻¹ ≤ ‖U⁻¹‖ := by
  calc |U j j|⁻¹ = |(U j j)⁻¹| := (abs_inv (U j j)).symm
    _ = |U⁻¹ j j| := by rw [IsUpperTriangular.inv_apply_diag_of_isUnit hUtri hU j]
    _ ≤ ‖U⁻¹‖ := abs_diag_le_l2_opNorm U⁻¹ j

/-- **Pairwise triangular diagonal-ratio condition bound**: for any nonsingular upper-triangular
matrix `U` and indices `i, j : Fin d`, `|U i i| / |U j j| ≤ U.l2CondNumber`. -/
theorem div_abs_diag_le_l2CondNumber {d : ℕ} {U : Matrix (Fin d) (Fin d) ℝ}
    (hUtri : U.IsUpperTriangular) (hU : IsUnit U) (i j : Fin d) :
    |U i i| / |U j j| ≤ U.l2CondNumber := by
  rw [div_eq_mul_inv, U.l2CondNumber_def]
  exact mul_le_mul (abs_diag_le_l2_opNorm U i) (inv_abs_diag_le_l2_opNorm_inv hUtri hU j)
    (inv_nonneg.mpr (abs_nonneg _)) (norm_nonneg U)

/-- **Pairwise squared diagonal-ratio Gram condition bound**: for any nonsingular upper-triangular
matrix `U` and indices `i, j : Fin d`, `(|U i i| / |U j j|) ^ 2 ≤ (Uᵀ * U).l2CondNumber`. -/
theorem sq_div_abs_diag_le_l2CondNumber_transpose_mul_self {d : ℕ}
    {U : Matrix (Fin d) (Fin d) ℝ} (hUtri : U.IsUpperTriangular) (hU : IsUnit U)
    (i j : Fin d) :
    (|U i i| / |U j j|) ^ 2 ≤ (Uᵀ * U).l2CondNumber := by
  rw [l2CondNumber_transpose_mul_self_of_isUnit hU]
  exact pow_le_pow_left₀ (div_nonneg (abs_nonneg _) (abs_nonneg _))
    (div_abs_diag_le_l2CondNumber hUtri hU i j) 2

/-- On a nonempty index set, the minimum diagonal magnitude `inf' |U j j|` of a nonsingular
upper-triangular matrix is strictly positive. -/
theorem IsUpperTriangular.inf_abs_diag_pos_of_isUnit {d : ℕ} {U : Matrix (Fin d) (Fin d) ℝ}
    (hUtri : U.IsUpperTriangular) (hU : IsUnit U)
    (hne : (Finset.univ : Finset (Fin d)).Nonempty) :
    0 < Finset.univ.inf' hne (fun j ↦ |U j j|) :=
  (Finset.lt_inf'_iff hne).mpr fun j _ ↦ IsUpperTriangular.abs_diag_pos_of_isUnit hUtri hU j

/-- **Maximum-to-minimum diagonal-ratio bound on `U.l2CondNumber`**: for a nonsingular
upper-triangular matrix `U` on a nonempty `Fin d`, the ratio of its largest to its smallest
diagonal magnitude bounds `U.l2CondNumber` from below. -/
theorem sup_div_inf_abs_diag_le_l2CondNumber {d : ℕ} {U : Matrix (Fin d) (Fin d) ℝ}
    (hUtri : U.IsUpperTriangular) (hU : IsUnit U)
    (hne : (Finset.univ : Finset (Fin d)).Nonempty) :
    (Finset.univ.sup' hne fun i ↦ |U i i|) / (Finset.univ.inf' hne fun j ↦ |U j j|) ≤
      U.l2CondNumber := by
  obtain ⟨i₀, -, hi₀⟩ := Finset.exists_mem_eq_sup' hne (fun i : Fin d ↦ |U i i|)
  obtain ⟨j₀, -, hj₀⟩ := Finset.exists_mem_eq_inf' hne (fun j : Fin d ↦ |U j j|)
  rw [hi₀, hj₀]
  exact div_abs_diag_le_l2CondNumber hUtri hU i₀ j₀

/-- **Triangular diagonal-ratio health-check lower bound**: for any nonsingular upper-triangular
matrix `U` on a nonempty `Fin d`, the squared ratio of its largest to its smallest diagonal
magnitude bounds `(Uᵀ * U).l2CondNumber` from below. -/
theorem sq_sup_div_inf_abs_diag_le_l2CondNumber_transpose_mul_self {d : ℕ}
    {U : Matrix (Fin d) (Fin d) ℝ} (hUtri : U.IsUpperTriangular) (hU : IsUnit U)
    (hne : (Finset.univ : Finset (Fin d)).Nonempty) :
    ((Finset.univ.sup' hne fun i ↦ |U i i|) / (Finset.univ.inf' hne fun j ↦ |U j j|)) ^ 2 ≤
      (Uᵀ * U).l2CondNumber := by
  rw [l2CondNumber_transpose_mul_self_of_isUnit hU]
  have hsup_nonneg : 0 ≤ Finset.univ.sup' hne (fun i : Fin d ↦ |U i i|) := by
    obtain ⟨i₀, hi₀⟩ := hne
    exact (abs_nonneg (U i₀ i₀)).trans (Finset.le_sup' (fun i : Fin d ↦ |U i i|) hi₀)
  have hinf_pos : 0 < Finset.univ.inf' hne (fun j : Fin d ↦ |U j j|) :=
    IsUpperTriangular.inf_abs_diag_pos_of_isUnit hUtri hU hne
  exact pow_le_pow_left₀ (div_nonneg hsup_nonneg hinf_pos.le)
    (sup_div_inf_abs_diag_le_l2CondNumber hUtri hU hne) 2

/-- Positive-definite specialization: for `hQ : Q.PosDef` and nonempty `Fin d`, the squared ratio
of the largest to the smallest diagonal entry of `PosDef.upperCholesky hQ` bounds `Q.l2CondNumber`
from
below. -/
theorem PosDef.sq_sup_div_inf_upperCholesky_diag_le_l2CondNumber {d : ℕ}
    {Q : Matrix (Fin d) (Fin d) ℝ} (hQ : Q.PosDef)
    (hne : (Finset.univ : Finset (Fin d)).Nonempty) :
    ((Finset.univ.sup' hne fun i ↦ (PosDef.upperCholesky hQ) i i) /
      (Finset.univ.inf' hne fun j ↦ PosDef.upperCholesky hQ j j)) ^ 2 ≤ Q.l2CondNumber := by
  have habs : (fun i : Fin d ↦ |(PosDef.upperCholesky hQ) i i|) =
      fun i ↦ (PosDef.upperCholesky hQ) i i :=
    funext fun i ↦ abs_of_pos (PosDef.upperCholesky_diag_pos hQ i)
  simpa only [habs, PosDef.transpose_upperCholesky_mul_self hQ] using
    sq_sup_div_inf_abs_diag_le_l2CondNumber_transpose_mul_self
      (PosDef.isUpperTriangular_upperCholesky hQ) (PosDef.isUnit_upperCholesky hQ) hne

end ConditioningAndHealthCheck

/-! ### 3. Order-Preserving `Fin (m + p)` Block Matrices and Vertical Row Stacking -/

section FinBlocksAndStacking

/-- Assemble a `2 × 2` block matrix on `Fin (m + p)` preserving the standard linear order via
`finSumFinEquiv`. -/
def fromFinBlocks {m p : ℕ} (A : Matrix (Fin m) (Fin m) ℝ) (B : Matrix (Fin m) (Fin p) ℝ)
    (C : Matrix (Fin p) (Fin m) ℝ) (D : Matrix (Fin p) (Fin p) ℝ) :
    Matrix (Fin (m + p)) (Fin (m + p)) ℝ :=
  (Matrix.fromBlocks A B C D).submatrix finSumFinEquiv.symm finSumFinEquiv.symm

/-- Definitional expansion of `fromFinBlocks`. -/
theorem fromFinBlocks_def {m p : ℕ} (A : Matrix (Fin m) (Fin m) ℝ)
    (B : Matrix (Fin m) (Fin p) ℝ) (C : Matrix (Fin p) (Fin m) ℝ)
    (D : Matrix (Fin p) (Fin p) ℝ) :
    fromFinBlocks A B C D =
      (Matrix.fromBlocks A B C D).submatrix finSumFinEquiv.symm finSumFinEquiv.symm := rfl

/-- Extract the top-left `m × m` block of `M : Matrix (Fin (m + p)) (Fin (m + p)) ℝ`. -/
def finBlock₀₀ {m p : ℕ} (M : Matrix (Fin (m + p)) (Fin (m + p)) ℝ) : Matrix (Fin m) (Fin m) ℝ :=
  M.submatrix (Fin.castAdd p) (Fin.castAdd p)

/-- Extract the top-right `m × p` block of `M : Matrix (Fin (m + p)) (Fin (m + p)) ℝ`. -/
def finBlock₀₁ {m p : ℕ} (M : Matrix (Fin (m + p)) (Fin (m + p)) ℝ) : Matrix (Fin m) (Fin p) ℝ :=
  M.submatrix (Fin.castAdd p) (Fin.natAdd m)

/-- Extract the bottom-left `p × m` block of `M : Matrix (Fin (m + p)) (Fin (m + p)) ℝ`. -/
def finBlock₁₀ {m p : ℕ} (M : Matrix (Fin (m + p)) (Fin (m + p)) ℝ) : Matrix (Fin p) (Fin m) ℝ :=
  M.submatrix (Fin.natAdd m) (Fin.castAdd p)

/-- Extract the bottom-right `p × p` block of `M : Matrix (Fin (m + p)) (Fin (m + p)) ℝ`. -/
def finBlock₁₁ {m p : ℕ} (M : Matrix (Fin (m + p)) (Fin (m + p)) ℝ) : Matrix (Fin p) (Fin p) ℝ :=
  M.submatrix (Fin.natAdd m) (Fin.natAdd m)

/-- Definitional expansion of `finBlock₀₀`. -/
theorem finBlock₀₀_def {m p : ℕ} (M : Matrix (Fin (m + p)) (Fin (m + p)) ℝ) :
    finBlock₀₀ M = M.submatrix (Fin.castAdd p) (Fin.castAdd p) := rfl

/-- Definitional expansion of `finBlock₀₁`. -/
theorem finBlock₀₁_def {m p : ℕ} (M : Matrix (Fin (m + p)) (Fin (m + p)) ℝ) :
    finBlock₀₁ M = M.submatrix (Fin.castAdd p) (Fin.natAdd m) := rfl

/-- Definitional expansion of `finBlock₁₀`. -/
theorem finBlock₁₀_def {m p : ℕ} (M : Matrix (Fin (m + p)) (Fin (m + p)) ℝ) :
    finBlock₁₀ M = M.submatrix (Fin.natAdd m) (Fin.castAdd p) := rfl

/-- Definitional expansion of `finBlock₁₁`. -/
theorem finBlock₁₁_def {m p : ℕ} (M : Matrix (Fin (m + p)) (Fin (m + p)) ℝ) :
    finBlock₁₁ M = M.submatrix (Fin.natAdd m) (Fin.natAdd m) := rfl

@[simp, grind =]
theorem finBlock₀₀_apply {m p : ℕ} (M : Matrix (Fin (m + p)) (Fin (m + p)) ℝ) (i j : Fin m) :
    finBlock₀₀ M i j = M (Fin.castAdd p i) (Fin.castAdd p j) := rfl

@[simp, grind =]
theorem finBlock₀₁_apply {m p : ℕ} (M : Matrix (Fin (m + p)) (Fin (m + p)) ℝ)
    (i : Fin m) (j : Fin p) :
    finBlock₀₁ M i j = M (Fin.castAdd p i) (Fin.natAdd m j) := rfl

@[simp, grind =]
theorem finBlock₁₀_apply {m p : ℕ} (M : Matrix (Fin (m + p)) (Fin (m + p)) ℝ)
    (i : Fin p) (j : Fin m) :
    finBlock₁₀ M i j = M (Fin.natAdd m i) (Fin.castAdd p j) := rfl

@[simp, grind =]
theorem finBlock₁₁_apply {m p : ℕ} (M : Matrix (Fin (m + p)) (Fin (m + p)) ℝ) (i j : Fin p) :
    finBlock₁₁ M i j = M (Fin.natAdd m i) (Fin.natAdd m j) := rfl

@[simp, grind =]
theorem fromFinBlocks_apply_castAdd_castAdd {m p : ℕ}
    (A : Matrix (Fin m) (Fin m) ℝ) (B : Matrix (Fin m) (Fin p) ℝ)
    (C : Matrix (Fin p) (Fin m) ℝ) (D : Matrix (Fin p) (Fin p) ℝ) (i j : Fin m) :
    fromFinBlocks A B C D (Fin.castAdd p i) (Fin.castAdd p j) = A i j := by
  simp [fromFinBlocks]

@[simp, grind =]
theorem fromFinBlocks_apply_castAdd_natAdd {m p : ℕ}
    (A : Matrix (Fin m) (Fin m) ℝ) (B : Matrix (Fin m) (Fin p) ℝ)
    (C : Matrix (Fin p) (Fin m) ℝ) (D : Matrix (Fin p) (Fin p) ℝ) (i : Fin m) (j : Fin p) :
    fromFinBlocks A B C D (Fin.castAdd p i) (Fin.natAdd m j) = B i j := by
  simp [fromFinBlocks]

@[simp, grind =]
theorem fromFinBlocks_apply_natAdd_castAdd {m p : ℕ}
    (A : Matrix (Fin m) (Fin m) ℝ) (B : Matrix (Fin m) (Fin p) ℝ)
    (C : Matrix (Fin p) (Fin m) ℝ) (D : Matrix (Fin p) (Fin p) ℝ) (i : Fin p) (j : Fin m) :
    fromFinBlocks A B C D (Fin.natAdd m i) (Fin.castAdd p j) = C i j := by
  simp [fromFinBlocks]

@[simp, grind =]
theorem fromFinBlocks_apply_natAdd_natAdd {m p : ℕ}
    (A : Matrix (Fin m) (Fin m) ℝ) (B : Matrix (Fin m) (Fin p) ℝ)
    (C : Matrix (Fin p) (Fin m) ℝ) (D : Matrix (Fin p) (Fin p) ℝ) (i : Fin p) (j : Fin p) :
    fromFinBlocks A B C D (Fin.natAdd m i) (Fin.natAdd m j) = D i j := by
  simp [fromFinBlocks]

@[simp, grind =]
theorem finBlock₀₀_fromFinBlocks {m p : ℕ}
    (A : Matrix (Fin m) (Fin m) ℝ) (B : Matrix (Fin m) (Fin p) ℝ)
    (C : Matrix (Fin p) (Fin m) ℝ) (D : Matrix (Fin p) (Fin p) ℝ) :
    finBlock₀₀ (fromFinBlocks A B C D) = A := by ext i j; simp

@[simp, grind =]
theorem finBlock₀₁_fromFinBlocks {m p : ℕ}
    (A : Matrix (Fin m) (Fin m) ℝ) (B : Matrix (Fin m) (Fin p) ℝ)
    (C : Matrix (Fin p) (Fin m) ℝ) (D : Matrix (Fin p) (Fin p) ℝ) :
    finBlock₀₁ (fromFinBlocks A B C D) = B := by ext i j; simp

@[simp, grind =]
theorem finBlock₁₀_fromFinBlocks {m p : ℕ}
    (A : Matrix (Fin m) (Fin m) ℝ) (B : Matrix (Fin m) (Fin p) ℝ)
    (C : Matrix (Fin p) (Fin m) ℝ) (D : Matrix (Fin p) (Fin p) ℝ) :
    finBlock₁₀ (fromFinBlocks A B C D) = C := by ext i j; simp

@[simp, grind =]
theorem finBlock₁₁_fromFinBlocks {m p : ℕ}
    (A : Matrix (Fin m) (Fin m) ℝ) (B : Matrix (Fin m) (Fin p) ℝ)
    (C : Matrix (Fin p) (Fin m) ℝ) (D : Matrix (Fin p) (Fin p) ℝ) :
    finBlock₁₁ (fromFinBlocks A B C D) = D := by ext i j; simp

/-- Reassembling the four `finBlock` slices of `M` recovers `M`. -/
@[simp, grind =]
theorem fromFinBlocks_finBlocks {m p : ℕ} (M : Matrix (Fin (m + p)) (Fin (m + p)) ℝ) :
    fromFinBlocks (finBlock₀₀ M) (finBlock₀₁ M) (finBlock₁₀ M) (finBlock₁₁ M) = M := by
  ext i j
  refine Fin.addCases (fun i₀ ↦ ?_) (fun i₁ ↦ ?_) i <;>
    refine Fin.addCases (fun j₀ ↦ ?_) (fun j₁ ↦ ?_) j <;> simp

/-- Blockwise extensionality for `Matrix (Fin (m + p)) (Fin (m + p)) ℝ`. -/
theorem finBlocks_ext_iff {m p : ℕ} {M N : Matrix (Fin (m + p)) (Fin (m + p)) ℝ} :
    M = N ↔ finBlock₀₀ M = finBlock₀₀ N ∧ finBlock₀₁ M = finBlock₀₁ N ∧
      finBlock₁₀ M = finBlock₁₀ N ∧ finBlock₁₁ M = finBlock₁₁ N :=
  ⟨fun h ↦ by subst h; exact ⟨rfl, rfl, rfl, rfl⟩,
    fun ⟨h00, h01, h10, h11⟩ ↦ by
      rw [← fromFinBlocks_finBlocks M, ← fromFinBlocks_finBlocks N, h00, h01, h10, h11]⟩

@[simp, grind =]
theorem fromFinBlocks_inj {m p : ℕ}
    {A₁ A₂ : Matrix (Fin m) (Fin m) ℝ} {B₁ B₂ : Matrix (Fin m) (Fin p) ℝ}
    {C₁ C₂ : Matrix (Fin p) (Fin m) ℝ} {D₁ D₂ : Matrix (Fin p) (Fin p) ℝ} :
    fromFinBlocks A₁ B₁ C₁ D₁ = fromFinBlocks A₂ B₂ C₂ D₂ ↔
      A₁ = A₂ ∧ B₁ = B₂ ∧ C₁ = C₂ ∧ D₁ = D₂ := by
  rw [finBlocks_ext_iff]; simp

@[simp, grind =]
theorem fromFinBlocks_zero {m p : ℕ} :
    fromFinBlocks (0 : Matrix (Fin m) (Fin m) ℝ) 0 0 (0 : Matrix (Fin p) (Fin p) ℝ) = 0 := by
  simp [fromFinBlocks]

@[simp, grind =]
theorem fromFinBlocks_one {m p : ℕ} :
    fromFinBlocks (1 : Matrix (Fin m) (Fin m) ℝ) 0 0 (1 : Matrix (Fin p) (Fin p) ℝ) = 1 := by
  simp [fromFinBlocks, fromBlocks_one]

@[simp, grind =]
theorem finBlock₀₀_zero {m p : ℕ} :
    finBlock₀₀ (0 : Matrix (Fin (m + p)) (Fin (m + p)) ℝ) = 0 := rfl

@[simp, grind =]
theorem finBlock₀₁_zero {m p : ℕ} :
    finBlock₀₁ (0 : Matrix (Fin (m + p)) (Fin (m + p)) ℝ) = 0 := rfl

@[simp, grind =]
theorem finBlock₁₀_zero {m p : ℕ} :
    finBlock₁₀ (0 : Matrix (Fin (m + p)) (Fin (m + p)) ℝ) = 0 := rfl

@[simp, grind =]
theorem finBlock₁₁_zero {m p : ℕ} :
    finBlock₁₁ (0 : Matrix (Fin (m + p)) (Fin (m + p)) ℝ) = 0 := rfl

/-- Transposing `fromFinBlocks A B C D` transposes each block and swaps `B` and `C`. -/
@[simp, grind =]
theorem fromFinBlocks_transpose {m p : ℕ}
    (A : Matrix (Fin m) (Fin m) ℝ) (B : Matrix (Fin m) (Fin p) ℝ)
    (C : Matrix (Fin p) (Fin m) ℝ) (D : Matrix (Fin p) (Fin p) ℝ) :
    (fromFinBlocks A B C D)ᵀ = fromFinBlocks Aᵀ Cᵀ Bᵀ Dᵀ := by
  simp [fromFinBlocks, fromBlocks_transpose]

/-- Blockwise addition of `fromFinBlocks`. -/
@[simp, grind =]
theorem fromFinBlocks_add {m p : ℕ}
    (A₁ : Matrix (Fin m) (Fin m) ℝ) (B₁ : Matrix (Fin m) (Fin p) ℝ)
    (C₁ : Matrix (Fin p) (Fin m) ℝ) (D₁ : Matrix (Fin p) (Fin p) ℝ)
    (A₂ : Matrix (Fin m) (Fin m) ℝ) (B₂ : Matrix (Fin m) (Fin p) ℝ)
    (C₂ : Matrix (Fin p) (Fin m) ℝ) (D₂ : Matrix (Fin p) (Fin p) ℝ) :
    fromFinBlocks A₁ B₁ C₁ D₁ + fromFinBlocks A₂ B₂ C₂ D₂ =
      fromFinBlocks (A₁ + A₂) (B₁ + B₂) (C₁ + C₂) (D₁ + D₂) := by
  ext i j
  refine Fin.addCases (fun i₀ ↦ ?_) (fun i₁ ↦ ?_) i <;>
    refine Fin.addCases (fun j₀ ↦ ?_) (fun j₁ ↦ ?_) j <;> simp

/-- Blockwise subtraction of `fromFinBlocks`. -/
@[simp, grind =]
theorem fromFinBlocks_sub {m p : ℕ}
    (A₁ : Matrix (Fin m) (Fin m) ℝ) (B₁ : Matrix (Fin m) (Fin p) ℝ)
    (C₁ : Matrix (Fin p) (Fin m) ℝ) (D₁ : Matrix (Fin p) (Fin p) ℝ)
    (A₂ : Matrix (Fin m) (Fin m) ℝ) (B₂ : Matrix (Fin m) (Fin p) ℝ)
    (C₂ : Matrix (Fin p) (Fin m) ℝ) (D₂ : Matrix (Fin p) (Fin p) ℝ) :
    fromFinBlocks A₁ B₁ C₁ D₁ - fromFinBlocks A₂ B₂ C₂ D₂ =
      fromFinBlocks (A₁ - A₂) (B₁ - B₂) (C₁ - C₂) (D₁ - D₂) := by
  ext i j
  refine Fin.addCases (fun i₀ ↦ ?_) (fun i₁ ↦ ?_) i <;>
    refine Fin.addCases (fun j₀ ↦ ?_) (fun j₁ ↦ ?_) j <;> simp

/-- Blockwise multiplication of `fromFinBlocks`. -/
@[simp, grind =]
theorem fromFinBlocks_mul {m p : ℕ}
    (A₁ : Matrix (Fin m) (Fin m) ℝ) (B₁ : Matrix (Fin m) (Fin p) ℝ)
    (C₁ : Matrix (Fin p) (Fin m) ℝ) (D₁ : Matrix (Fin p) (Fin p) ℝ)
    (A₂ : Matrix (Fin m) (Fin m) ℝ) (B₂ : Matrix (Fin m) (Fin p) ℝ)
    (C₂ : Matrix (Fin p) (Fin m) ℝ) (D₂ : Matrix (Fin p) (Fin p) ℝ) :
    fromFinBlocks A₁ B₁ C₁ D₁ * fromFinBlocks A₂ B₂ C₂ D₂ =
      fromFinBlocks (A₁ * A₂ + B₁ * C₂) (A₁ * B₂ + B₁ * D₂)
        (C₁ * A₂ + D₁ * C₂) (C₁ * B₂ + D₁ * D₂) := by
  rw [fromFinBlocks_def, fromFinBlocks_def, submatrix_mul_equiv, fromBlocks_multiply,
    fromFinBlocks_def]

/-- Action of `fromFinBlocks A B C D` on an appended vector `Fin.append u v`. -/
@[simp, grind =]
theorem fromFinBlocks_mulVec_append {m p : ℕ}
    (A : Matrix (Fin m) (Fin m) ℝ) (B : Matrix (Fin m) (Fin p) ℝ)
    (C : Matrix (Fin p) (Fin m) ℝ) (D : Matrix (Fin p) (Fin p) ℝ)
    (u : Fin m → ℝ) (v : Fin p → ℝ) :
    fromFinBlocks A B C D *ᵥ Fin.append u v =
      Fin.append (A *ᵥ u + B *ᵥ v) (C *ᵥ u + D *ᵥ v) := by
  have hsum : ∀ (f : Fin (m + p) → ℝ),
      (∑ j : Fin (m + p), f j) = (∑ j : Fin m, f (Fin.castAdd p j)) +
        ∑ j : Fin p, f (Fin.natAdd m j) := fun f ↦ by
    rw [← finSumFinEquiv.sum_comp, Fintype.sum_sum_type]; rfl
  ext i
  refine Fin.addCases (fun i₀ ↦ ?_) (fun i₁ ↦ ?_) i <;>
    simp [mulVec, dotProduct, hsum]

/-- `fromFinBlocks A B C D` is upper triangular if and only if `A` and `D` are upper triangular
and the lower-left block `C` vanishes. -/
@[simp, grind =]
theorem isUpperTriangular_fromFinBlocks_iff {m p : ℕ}
    {A : Matrix (Fin m) (Fin m) ℝ} {B : Matrix (Fin m) (Fin p) ℝ}
    {C : Matrix (Fin p) (Fin m) ℝ} {D : Matrix (Fin p) (Fin p) ℝ} :
    (fromFinBlocks A B C D).IsUpperTriangular ↔
      A.IsUpperTriangular ∧ C = 0 ∧ D.IsUpperTriangular := by
  refine ⟨fun h ↦ ⟨fun i j hji ↦ ?_, ?_, fun i j hji ↦ ?_⟩, fun ⟨hA, hC, hD⟩ i j hji ↦ ?_⟩
  · rw [← fromFinBlocks_apply_castAdd_castAdd A B C D i j]
    exact h (Fin.lt_def.mpr (Fin.lt_def.mp hji))
  · ext i j
    have hlt : Fin.castAdd p j < Fin.natAdd m i :=
      Fin.lt_def.mpr (Nat.lt_of_lt_of_le j.isLt (Nat.le_add_right m i))
    have h0 : fromFinBlocks A B C D (Fin.natAdd m i) (Fin.castAdd p j) = 0 := h hlt
    rwa [fromFinBlocks_apply_natAdd_castAdd] at h0
  · rw [← fromFinBlocks_apply_natAdd_natAdd A B C D i j]
    exact h (Fin.lt_def.mpr (Nat.add_lt_add_left (Fin.lt_def.mp hji) m))
  · revert hji
    refine Fin.addCases (fun i₀ ↦ ?_) (fun i₁ ↦ ?_) i <;>
      refine Fin.addCases (fun j₀ ↦ ?_) (fun j₁ ↦ ?_) j
    · intro hji
      rw [fromFinBlocks_apply_castAdd_castAdd]
      exact hA (Fin.lt_def.mpr (Fin.lt_def.mp hji))
    · intro hji
      exfalso
      exact Nat.not_lt.mpr (Nat.le_trans i₀.isLt.le (Nat.le_add_right m j₁)) (Fin.lt_def.mp hji)
    · intro _
      simp [hC]
    · intro hji
      rw [fromFinBlocks_apply_natAdd_natAdd]
      exact hD (Fin.lt_def.mpr (Nat.lt_of_add_lt_add_left (Fin.lt_def.mp hji)))

/-- `fromFinBlocks A B 0 D` is upper triangular with nonnegative diagonal if and only if both
diagonal blocks `A` and `D` are upper triangular with nonnegative diagonal. -/
@[grind =]
theorem isNonnegDiagUpperTriangular_fromFinBlocks_zero_iff {m p : ℕ}
    {A : Matrix (Fin m) (Fin m) ℝ} {B : Matrix (Fin m) (Fin p) ℝ}
    {D : Matrix (Fin p) (Fin p) ℝ} :
    IsNonnegDiagUpperTriangular (fromFinBlocks A B 0 D) ↔
      IsNonnegDiagUpperTriangular A ∧ IsNonnegDiagUpperTriangular D := by
  rw [isNonnegDiagUpperTriangular_iff, isUpperTriangular_fromFinBlocks_iff,
    isNonnegDiagUpperTriangular_iff, isNonnegDiagUpperTriangular_iff]
  refine ⟨fun ⟨⟨hA, _, hD⟩, hdiag⟩ ↦
    ⟨⟨hA, fun i ↦ by simpa using hdiag (Fin.castAdd p i)⟩,
     ⟨hD, fun j ↦ by simpa using hdiag (Fin.natAdd m j)⟩⟩,
    fun ⟨⟨hA, hAd⟩, ⟨hD, hDd⟩⟩ ↦ ⟨⟨hA, rfl, hD⟩, fun k ↦ ?_⟩⟩
  refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) k
  · simpa using hAd i
  · simpa using hDd j

/-- `fromFinBlocks A B 0 D` is upper triangular with positive diagonal if and only if both
diagonal blocks `A` and `D` are upper triangular with positive diagonal. -/
@[grind =]
theorem isPosDiagUpperTriangular_fromFinBlocks_zero_iff {m p : ℕ}
    {A : Matrix (Fin m) (Fin m) ℝ} {B : Matrix (Fin m) (Fin p) ℝ}
    {D : Matrix (Fin p) (Fin p) ℝ} :
    IsPosDiagUpperTriangular (fromFinBlocks A B 0 D) ↔
      IsPosDiagUpperTriangular A ∧ IsPosDiagUpperTriangular D := by
  rw [isPosDiagUpperTriangular_iff, isUpperTriangular_fromFinBlocks_iff,
    isPosDiagUpperTriangular_iff, isPosDiagUpperTriangular_iff]
  refine ⟨fun ⟨⟨hA, _, hD⟩, hdiag⟩ ↦
    ⟨⟨hA, fun i ↦ by simpa using hdiag (Fin.castAdd p i)⟩,
     ⟨hD, fun j ↦ by simpa using hdiag (Fin.natAdd m j)⟩⟩,
    fun ⟨⟨hA, hAd⟩, ⟨hD, hDd⟩⟩ ↦ ⟨⟨hA, rfl, hD⟩, fun k ↦ ?_⟩⟩
  refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) k
  · simpa using hAd i
  · simpa using hDd j

/-- Stack two matrices `M₁ : Matrix (Fin a₁) (Fin b) ℝ` and `M₂ : Matrix (Fin a₂) (Fin b) ℝ`
vertically into `Matrix (Fin (a₁ + a₂)) (Fin b) ℝ`. -/
def stackFinRows {a₁ a₂ b : ℕ} (M₁ : Matrix (Fin a₁) (Fin b) ℝ)
    (M₂ : Matrix (Fin a₂) (Fin b) ℝ) : Matrix (Fin (a₁ + a₂)) (Fin b) ℝ :=
  Matrix.of (Fin.addCases M₁ M₂)

/-- Definitional expansion of `stackFinRows`. -/
theorem stackFinRows_def {a₁ a₂ b : ℕ} (M₁ : Matrix (Fin a₁) (Fin b) ℝ)
    (M₂ : Matrix (Fin a₂) (Fin b) ℝ) :
    stackFinRows M₁ M₂ = Matrix.of (Fin.addCases M₁ M₂) := rfl

@[simp, grind =]
theorem stackFinRows_castAdd {a₁ a₂ b : ℕ} (M₁ : Matrix (Fin a₁) (Fin b) ℝ)
    (M₂ : Matrix (Fin a₂) (Fin b) ℝ) (i : Fin a₁) (j : Fin b) :
    stackFinRows M₁ M₂ (Fin.castAdd a₂ i) j = M₁ i j :=
  congrFun (Fin.addCases_left (motive := fun _ ↦ Fin b → ℝ) i) j

@[simp, grind =]
theorem stackFinRows_natAdd {a₁ a₂ b : ℕ} (M₁ : Matrix (Fin a₁) (Fin b) ℝ)
    (M₂ : Matrix (Fin a₂) (Fin b) ℝ) (i : Fin a₂) (j : Fin b) :
    stackFinRows M₁ M₂ (Fin.natAdd a₁ i) j = M₂ i j :=
  congrFun (Fin.addCases_right (motive := fun _ ↦ Fin b → ℝ) i) j

@[simp, grind =]
theorem submatrix_stackFinRows_castAdd {a₁ a₂ b : ℕ} (M₁ : Matrix (Fin a₁) (Fin b) ℝ)
    (M₂ : Matrix (Fin a₂) (Fin b) ℝ) :
    (stackFinRows M₁ M₂).submatrix (Fin.castAdd a₂) id = M₁ := by
  ext i j; simp

@[simp, grind =]
theorem submatrix_stackFinRows_natAdd {a₁ a₂ b : ℕ} (M₁ : Matrix (Fin a₁) (Fin b) ℝ)
    (M₂ : Matrix (Fin a₂) (Fin b) ℝ) :
    (stackFinRows M₁ M₂).submatrix (Fin.natAdd a₁) id = M₂ := by
  ext i j; simp

/-- Right-multiplying a row-stacked matrix multiplies both row blocks. -/
@[simp, grind =]
theorem stackFinRows_mul {a₁ a₂ b c : ℕ} (M₁ : Matrix (Fin a₁) (Fin b) ℝ)
    (M₂ : Matrix (Fin a₂) (Fin b) ℝ) (N : Matrix (Fin b) (Fin c) ℝ) :
    stackFinRows M₁ M₂ * N = stackFinRows (M₁ * N) (M₂ * N) := by
  ext i j
  refine Fin.addCases (fun i₀ ↦ ?_) (fun i₁ ↦ ?_) i <;> simp [Matrix.mul_apply]

/-- Action of `stackFinRows M₁ M₂` on a column vector `x`. -/
@[simp, grind =]
theorem stackFinRows_mulVec {a₁ a₂ b : ℕ} (M₁ : Matrix (Fin a₁) (Fin b) ℝ)
    (M₂ : Matrix (Fin a₂) (Fin b) ℝ) (x : Fin b → ℝ) :
    stackFinRows M₁ M₂ *ᵥ x = Fin.append (M₁ *ᵥ x) (M₂ *ᵥ x) := by
  ext i
  refine Fin.addCases (fun i₀ ↦ ?_) (fun i₁ ↦ ?_) i <;> simp [mulVec, dotProduct]

/-- **Row-stacking Gram-sum identity**: the Gram matrix of `stackFinRows M₁ M₂` is the sum of the
Gram matrices `M₁ᵀ * M₁ + M₂ᵀ * M₂`. -/
@[simp, grind =]
theorem transpose_stackFinRows_mul_self {a₁ a₂ b : ℕ} (M₁ : Matrix (Fin a₁) (Fin b) ℝ)
    (M₂ : Matrix (Fin a₂) (Fin b) ℝ) :
    (stackFinRows M₁ M₂)ᵀ * stackFinRows M₁ M₂ = M₁ᵀ * M₁ + M₂ᵀ * M₂ := by
  ext i j
  rw [Matrix.mul_apply, ← finSumFinEquiv.sum_comp, Fintype.sum_sum_type]
  simp [Matrix.mul_apply]

/-- **Square-root Gram-sum identity**: if `U₁ᵀ * U₁ = W` and `U₂ᵀ * U₂ = S`, stacking `U₁ * R` above
`U₂ * F` forms a square-root factor of `Rᵀ * W * R + Fᵀ * S * F`. -/
theorem transpose_stackFinRows_mul_mul_self {a₁ a₂ b : ℕ}
    {U₁ : Matrix (Fin a₁) (Fin a₁) ℝ} {W : Matrix (Fin a₁) (Fin a₁) ℝ}
    {U₂ : Matrix (Fin a₂) (Fin a₂) ℝ} {S : Matrix (Fin a₂) (Fin a₂) ℝ}
    (hW : U₁ᵀ * U₁ = W) (hS : U₂ᵀ * U₂ = S)
    (R : Matrix (Fin a₁) (Fin b) ℝ) (F : Matrix (Fin a₂) (Fin b) ℝ) :
    (stackFinRows (U₁ * R) (U₂ * F))ᵀ * stackFinRows (U₁ * R) (U₂ * F) =
      Rᵀ * W * R + Fᵀ * S * F := by
  rw [transpose_stackFinRows_mul_self]
  have h1 : (U₁ * R)ᵀ * (U₁ * R) = Rᵀ * W * R := by
    calc (U₁ * R)ᵀ * (U₁ * R) = Rᵀ * (U₁ᵀ * U₁) * R := by
          simp only [transpose_mul, Matrix.mul_assoc]
      _ = Rᵀ * W * R := by rw [hW]
  have h2 : (U₂ * F)ᵀ * (U₂ * F) = Fᵀ * S * F := by
    calc (U₂ * F)ᵀ * (U₂ * F) = Fᵀ * (U₂ᵀ * U₂) * F := by
          simp only [transpose_mul, Matrix.mul_assoc]
      _ = Fᵀ * S * F := by rw [hS]
  rw [h1, h2]

end FinBlocksAndStacking

/-! ### 4. $2 \times 2$ Block Cholesky–Schur Theorem and Singular-Schur Witness -/

section BlockCholeskySchur

/-- **$2 \times 2$ Block Cholesky–Schur Theorem (general positive-semidefinite form)**: let
`Q = fromFinBlocks Q₀₀ Q₀₁ Q₀₁ᵀ Q₁₁` with `hQ₀₀ : Q₀₀.PosDef` (`Q` itself may be singular
positive semidefinite). Then every upper-triangular factor `U` satisfying `Uᵀ * U = Q` has:
1. `finBlock₁₀ U = 0`, `(finBlock₀₀ U).IsUpperTriangular`, and `(finBlock₁₁ U).IsUpperTriangular`;
2. `(finBlock₀₀ U)ᵀ * finBlock₀₀ U = Q₀₀` and `IsUnit (finBlock₀₀ U)`;
3. `finBlock₀₁ U = ((finBlock₀₀ U)ᵀ)⁻¹ * Q₀₁` and `finBlock₀₁ U = finBlock₀₀ U * (Q₀₀⁻¹ * Q₀₁)`;
4. `(finBlock₀₀ U)⁻¹ * finBlock₀₁ U = Q₀₀⁻¹ * Q₀₁` (independent of diagonal signs of `U`);
5. `(finBlock₁₁ U)ᵀ * finBlock₁₁ U = Q₁₁ - Q₀₁ᵀ * Q₀₀⁻¹ * Q₀₁`, and the Schur complement
   `Q₁₁ - Q₀₁ᵀ * Q₀₀⁻¹ * Q₀₁` is positive semidefinite. -/
theorem block_cholesky_schur {m p : ℕ}
    {Q₀₀ : Matrix (Fin m) (Fin m) ℝ} {Q₀₁ : Matrix (Fin m) (Fin p) ℝ}
    {Q₁₁ : Matrix (Fin p) (Fin p) ℝ} {U : Matrix (Fin (m + p)) (Fin (m + p)) ℝ}
    (hQ₀₀ : Q₀₀.PosDef) (hUtri : U.IsUpperTriangular)
    (hUgram : Uᵀ * U = fromFinBlocks Q₀₀ Q₀₁ Q₀₁ᵀ Q₁₁) :
    finBlock₁₀ U = 0 ∧
      (finBlock₀₀ U).IsUpperTriangular ∧
      (finBlock₁₁ U).IsUpperTriangular ∧
      (finBlock₀₀ U)ᵀ * finBlock₀₀ U = Q₀₀ ∧
      IsUnit (finBlock₀₀ U) ∧
      finBlock₀₁ U = ((finBlock₀₀ U)ᵀ)⁻¹ * Q₀₁ ∧
      finBlock₀₁ U = finBlock₀₀ U * (Q₀₀⁻¹ * Q₀₁) ∧
      (finBlock₀₀ U)⁻¹ * finBlock₀₁ U = Q₀₀⁻¹ * Q₀₁ ∧
      (finBlock₁₁ U)ᵀ * finBlock₁₁ U = Q₁₁ - Q₀₁ᵀ * Q₀₀⁻¹ * Q₀₁ ∧
      (Q₁₁ - Q₀₁ᵀ * Q₀₀⁻¹ * Q₀₁).PosSemidef := by
  have hU_recon := (fromFinBlocks_finBlocks U).symm
  have htri_blocks : (finBlock₀₀ U).IsUpperTriangular ∧ finBlock₁₀ U = 0 ∧
      (finBlock₁₁ U).IsUpperTriangular := by
    rwa [hU_recon, isUpperTriangular_fromFinBlocks_iff] at hUtri
  rcases htri_blocks with ⟨hU₀₀_tri, hU₁₀_zero, hU₁₁_tri⟩
  have hU_eq : U = fromFinBlocks (finBlock₀₀ U) (finBlock₀₁ U) 0 (finBlock₁₁ U) := by
    simpa [hU₁₀_zero] using hU_recon
  have hgram_blocks :
      (finBlock₀₀ U)ᵀ * finBlock₀₀ U = Q₀₀ ∧
        (finBlock₀₀ U)ᵀ * finBlock₀₁ U = Q₀₁ ∧
        (finBlock₀₁ U)ᵀ * finBlock₀₀ U = Q₀₁ᵀ ∧
        (finBlock₀₁ U)ᵀ * finBlock₀₁ U + (finBlock₁₁ U)ᵀ * finBlock₁₁ U = Q₁₁ := by
    rw [hU_eq, fromFinBlocks_transpose, fromFinBlocks_mul] at hUgram
    simpa using fromFinBlocks_inj.mp hUgram
  rcases hgram_blocks with ⟨h00, h01, -, h11⟩
  have hU₀₀_unit : IsUnit (finBlock₀₀ U) := PosDef.isUnit_of_transpose_mul_self_eq hQ₀₀ h00
  have hU₀₀_det : IsUnit (finBlock₀₀ U).det := (finBlock₀₀ U).isUnit_iff_isUnit_det.mp hU₀₀_unit
  have hU₀₀T_det : IsUnit (finBlock₀₀ U)ᵀ.det := by rwa [det_transpose]
  have hQ₀₀_det : IsUnit Q₀₀.det := Q₀₀.isUnit_iff_isUnit_det.mp hQ₀₀.isUnit
  have hU₀₁_invT : finBlock₀₁ U = ((finBlock₀₀ U)ᵀ)⁻¹ * Q₀₁ := by
    rw [← h01, ← Matrix.mul_assoc, nonsing_inv_mul _ hU₀₀T_det, Matrix.one_mul]
  have hQ₀₀_mul_gain : Q₀₀ * ((finBlock₀₀ U)⁻¹ * finBlock₀₁ U) = Q₀₁ := by
    calc Q₀₀ * ((finBlock₀₀ U)⁻¹ * finBlock₀₁ U)
        = (finBlock₀₀ U)ᵀ * (finBlock₀₀ U * (finBlock₀₀ U)⁻¹) * finBlock₀₁ U := by
          rw [← h00]; simp only [Matrix.mul_assoc]
      _ = (finBlock₀₀ U)ᵀ * finBlock₀₁ U := by
          rw [mul_nonsing_inv _ hU₀₀_det, Matrix.mul_one]
      _ = Q₀₁ := h01
  have hgain : (finBlock₀₀ U)⁻¹ * finBlock₀₁ U = Q₀₀⁻¹ * Q₀₁ := by
    rw [← hQ₀₀_mul_gain, ← Matrix.mul_assoc, nonsing_inv_mul Q₀₀ hQ₀₀_det, Matrix.one_mul]
  have hU₀₁_mul : finBlock₀₁ U = finBlock₀₀ U * (Q₀₀⁻¹ * Q₀₁) := by
    rw [← hgain, ← Matrix.mul_assoc, mul_nonsing_inv _ hU₀₀_det, Matrix.one_mul]
  have hQ₀₀_symm : Q₀₀ᵀ = Q₀₀ := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using hQ₀₀.isHermitian.eq
  have hQ₀₀_inv_symm : (Q₀₀⁻¹)ᵀ = Q₀₀⁻¹ := by
    rw [transpose_nonsing_inv, hQ₀₀_symm]
  have hU₀₁_gram : (finBlock₀₁ U)ᵀ * finBlock₀₁ U = Q₀₁ᵀ * Q₀₀⁻¹ * Q₀₁ := by
    calc (finBlock₀₁ U)ᵀ * finBlock₀₁ U
        = (finBlock₀₀ U * (Q₀₀⁻¹ * Q₀₁))ᵀ * (finBlock₀₀ U * (Q₀₀⁻¹ * Q₀₁)) := by rw [← hU₀₁_mul]
      _ = Q₀₁ᵀ * (Q₀₀⁻¹)ᵀ * ((finBlock₀₀ U)ᵀ * finBlock₀₀ U) * (Q₀₀⁻¹ * Q₀₁) := by
          simp only [transpose_mul, Matrix.mul_assoc]
      _ = Q₀₁ᵀ * Q₀₀⁻¹ * (Q₀₀ * Q₀₀⁻¹) * Q₀₁ := by
          rw [hQ₀₀_inv_symm, h00]; simp only [Matrix.mul_assoc]
      _ = Q₀₁ᵀ * Q₀₀⁻¹ * Q₀₁ := by rw [mul_nonsing_inv Q₀₀ hQ₀₀_det, Matrix.mul_one]
  have hschur : (finBlock₁₁ U)ᵀ * finBlock₁₁ U = Q₁₁ - Q₀₁ᵀ * Q₀₀⁻¹ * Q₀₁ :=
    eq_sub_of_add_eq' (hU₀₁_gram ▸ h11)
  have hschur_psd : (Q₁₁ - Q₀₁ᵀ * Q₀₀⁻¹ * Q₀₁).PosSemidef := by
    rw [← hschur, ← conjTranspose_eq_transpose_of_trivial]
    exact posSemidef_conjTranspose_mul_self (finBlock₁₁ U)
  exact ⟨hU₁₀_zero, hU₀₀_tri, hU₁₁_tri, h00, hU₀₀_unit, hU₀₁_invT, hU₀₁_mul, hgain,
    hschur, hschur_psd⟩

/-- **Top-row uniqueness for positive-semidefinite block Cholesky factors**: when
`hQ₀₀ : Q₀₀.PosDef` and `U` is upper triangular with `Uᵀ * U = fromFinBlocks Q₀₀ Q₀₁ Q₀₁ᵀ Q₁₁` and
nonnegative diagonal on its `(0, 0)` block (in particular if `IsNonnegDiagUpperTriangular U`), the
top-row blocks `finBlock₀₀ U = PosDef.upperCholesky hQ₀₀` and
`finBlock₀₁ U = PosDef.upperCholesky hQ₀₀ * (Q₀₀⁻¹ * Q₀₁)` are uniquely determined even when the
Schur
complement `Q₁₁ - Q₀₁ᵀ * Q₀₀⁻¹ * Q₀₁` is singular. -/
theorem block_cholesky_top_row_unique {m p : ℕ}
    {Q₀₀ : Matrix (Fin m) (Fin m) ℝ} {Q₀₁ : Matrix (Fin m) (Fin p) ℝ}
    {Q₁₁ : Matrix (Fin p) (Fin p) ℝ} {U : Matrix (Fin (m + p)) (Fin (m + p)) ℝ}
    (hQ₀₀ : Q₀₀.PosDef) (hUtri : U.IsUpperTriangular)
    (hUgram : Uᵀ * U = fromFinBlocks Q₀₀ Q₀₁ Q₀₁ᵀ Q₁₁)
    (hdiag : ∀ i : Fin m, 0 ≤ finBlock₀₀ U i i) :
    finBlock₀₀ U = PosDef.upperCholesky hQ₀₀ ∧
      finBlock₀₁ U = ((PosDef.upperCholesky hQ₀₀)ᵀ)⁻¹ * Q₀₁ ∧
      finBlock₀₁ U = PosDef.upperCholesky hQ₀₀ * (Q₀₀⁻¹ * Q₀₁) := by
  obtain ⟨-, hU₀₀_tri, -, h00, -, hU₀₁_invT, hU₀₁_mul, -, -, -⟩ :=
    block_cholesky_schur hQ₀₀ hUtri hUgram
  have hU₀₀_eq : finBlock₀₀ U = PosDef.upperCholesky hQ₀₀ :=
    PosDef.eq_upperCholesky_of_isNonnegDiagUpperTriangular hQ₀₀ ⟨hU₀₀_tri, hdiag⟩ h00
  exact ⟨hU₀₀_eq, hU₀₀_eq ▸ hU₀₁_invT, hU₀₀_eq ▸ hU₀₁_mul⟩

/-- If `Q : Matrix (Fin (m + p)) (Fin (m + p)) ℝ` is positive definite, its top-left `m × m`
principal block `finBlock₀₀ Q` is positive definite. -/
theorem PosDef.finBlock₀₀ {m p : ℕ} {Q : Matrix (Fin (m + p)) (Fin (m + p)) ℝ}
    (hQ : Q.PosDef) : (finBlock₀₀ Q).PosDef :=
  hQ.submatrix (Fin.castAdd_injective m p)

/-- If `fromFinBlocks Q₀₀ Q₀₁ Q₀₁ᵀ Q₁₁` is positive definite, the Schur complement
`Q₁₁ - Q₀₁ᵀ * Q₀₀⁻¹ * Q₀₁` is positive definite. -/
theorem PosDef.schurComplement_posDef {m p : ℕ}
    {Q₀₀ : Matrix (Fin m) (Fin m) ℝ} {Q₀₁ : Matrix (Fin m) (Fin p) ℝ}
    {Q₁₁ : Matrix (Fin p) (Fin p) ℝ}
    (hQ : (fromFinBlocks Q₀₀ Q₀₁ Q₀₁ᵀ Q₁₁).PosDef) :
    (Q₁₁ - Q₀₁ᵀ * Q₀₀⁻¹ * Q₀₁).PosDef := by
  have hQ₀₀ : Q₀₀.PosDef := by simpa using (PosDef.finBlock₀₀ hQ)
  obtain ⟨h0, -, -, -, -, -, -, -, hschur, hschur_psd⟩ :=
    block_cholesky_schur hQ₀₀ (PosDef.isUpperTriangular_upperCholesky hQ)
      (PosDef.transpose_upperCholesky_mul_self hQ)
  have hdet_full : IsUnit (PosDef.upperCholesky hQ).det :=
    (PosDef.isPosDiagUpperTriangular_upperCholesky hQ).isUnit_det
  have hU_eq : PosDef.upperCholesky hQ =
      fromFinBlocks (Papers.arxiv_2609_21053.finBlock₀₀ (PosDef.upperCholesky hQ))
        (finBlock₀₁ (PosDef.upperCholesky hQ))
        0 (finBlock₁₁ (PosDef.upperCholesky hQ)) := by
    simpa [h0] using (fromFinBlocks_finBlocks (PosDef.upperCholesky hQ)).symm
  have hdet_prod : (PosDef.upperCholesky hQ).det =
      (Papers.arxiv_2609_21053.finBlock₀₀ (PosDef.upperCholesky hQ)).det *
        (finBlock₁₁ (PosDef.upperCholesky hQ)).det := by
    conv_lhs => rw [hU_eq, fromFinBlocks_def, det_submatrix_equiv_self, det_fromBlocks_zero₂₁]
  have hU₁₁_det : (finBlock₁₁ (PosDef.upperCholesky hQ)).det ≠ 0 :=
    fun hzero ↦ hdet_full.ne_zero <| by
    rw [hdet_prod, hzero, mul_zero]
  have hS_det : (Q₁₁ - Q₀₁ᵀ * Q₀₀⁻¹ * Q₀₁).det ≠ 0 := by
    rw [← hschur, det_mul, det_transpose]
    exact mul_ne_zero hU₁₁_det hU₁₁_det
  exact hschur_psd.posDef_iff_det_ne_zero.mpr hS_det

/-- **Closed-form $2 \times 2$ block Cholesky factorization for positive-definite matrices**: when
`Q = fromFinBlocks Q₀₀ Q₀₁ Q₀₁ᵀ Q₁₁` is positive definite, its canonical Cholesky factor is
`fromFinBlocks (PosDef.upperCholesky hQ₀₀) (((PosDef.upperCholesky hQ₀₀)ᵀ)⁻¹ * Q₀₁) 0
      (PosDef.upperCholesky hS)`. -/
theorem PosDef.upperCholesky_fromFinBlocks {m p : ℕ}
    {Q₀₀ : Matrix (Fin m) (Fin m) ℝ} {Q₀₁ : Matrix (Fin m) (Fin p) ℝ}
    {Q₁₁ : Matrix (Fin p) (Fin p) ℝ}
    (hQ : (fromFinBlocks Q₀₀ Q₀₁ Q₀₁ᵀ Q₁₁).PosDef)
    (hQ₀₀ : Q₀₀.PosDef) (hS : (Q₁₁ - Q₀₁ᵀ * Q₀₀⁻¹ * Q₀₁).PosDef) :
    PosDef.upperCholesky hQ =
      fromFinBlocks (PosDef.upperCholesky hQ₀₀) (((PosDef.upperCholesky hQ₀₀)ᵀ)⁻¹ * Q₀₁) 0
      (PosDef.upperCholesky hS) := by
  obtain ⟨hU₀₀_eq, hU₀₁_eq, -⟩ :=
    block_cholesky_top_row_unique hQ₀₀ (PosDef.isUpperTriangular_upperCholesky hQ)
      (PosDef.transpose_upperCholesky_mul_self hQ)
      (fun i ↦ (PosDef.upperCholesky_diag_pos hQ (Fin.castAdd p i)).le)
  obtain ⟨hU₁₀_eq, -, hU₁₁_tri, -, -, -, -, -, hschur, -⟩ :=
    block_cholesky_schur hQ₀₀ (PosDef.isUpperTriangular_upperCholesky hQ)
      (PosDef.transpose_upperCholesky_mul_self hQ)
  have hU₁₁_nonneg : IsNonnegDiagUpperTriangular (finBlock₁₁ (PosDef.upperCholesky hQ)) :=
    ⟨hU₁₁_tri, fun j ↦ (PosDef.upperCholesky_diag_pos hQ (Fin.natAdd m j)).le⟩
  have hU₁₁_eq : finBlock₁₁ (PosDef.upperCholesky hQ) = PosDef.upperCholesky hS :=
    PosDef.eq_upperCholesky_of_isNonnegDiagUpperTriangular hS hU₁₁_nonneg hschur
  conv_lhs => rw [← fromFinBlocks_finBlocks (PosDef.upperCholesky hQ)]
  rw [hU₀₀_eq, hU₀₁_eq, hU₁₀_eq, hU₁₁_eq]

/-- **Concrete `(m = 1, p = 2)` singular-Schur non-uniqueness witness**: there exist a positive
semidefinite block matrix `Q = fromFinBlocks Q₀₀ Q₀₁ Q₀₁ᵀ Q₁₁` on `Fin (1 + 2)` with `Q₀₀.PosDef`,
nonzero coupling `Q₀₁ ≠ 0`, and singular Schur complement `Q₁₁ - Q₀₁ᵀ * Q₀₀⁻¹ * Q₀₁`, together
with two distinct nonnegative-diagonal upper-triangular Cholesky factors `U ≠ U'` of `Q` having
`finBlock₁₁ U ≠ finBlock₁₁ U'` while agreeing on `finBlock₀₀` and `finBlock₀₁`. -/
theorem exists_singular_schur_nonunique_fin_one_two :
    ∃ (Q₀₀ : Matrix (Fin 1) (Fin 1) ℝ) (Q₀₁ : Matrix (Fin 1) (Fin 2) ℝ)
      (Q₁₁ : Matrix (Fin 2) (Fin 2) ℝ) (U U' : Matrix (Fin (1 + 2)) (Fin (1 + 2)) ℝ),
      let Q := fromFinBlocks Q₀₀ Q₀₁ Q₀₁ᵀ Q₁₁
      Q.PosSemidef ∧ Q₀₀.PosDef ∧ Q₀₁ ≠ 0 ∧
        (Q₁₁ - Q₀₁ᵀ * Q₀₀⁻¹ * Q₀₁).det = 0 ∧
        IsNonnegDiagUpperTriangular U ∧ IsNonnegDiagUpperTriangular U' ∧
        Uᵀ * U = Q ∧ U'ᵀ * U' = Q ∧ U ≠ U' ∧
        finBlock₁₁ U ≠ finBlock₁₁ U' ∧
        finBlock₀₀ U = finBlock₀₀ U' ∧ finBlock₀₁ U = finBlock₀₁ U' := by
  let Q₀₁ : Matrix (Fin 1) (Fin 2) ℝ := single 0 0 1
  let S : Matrix (Fin 2) (Fin 2) ℝ := single 1 1 1
  let V₁ : Matrix (Fin 2) (Fin 2) ℝ := single 1 1 1
  let V₂ : Matrix (Fin 2) (Fin 2) ℝ := single 0 1 1
  have hQ₀₀ : (1 : Matrix (Fin 1) (Fin 1) ℝ).PosDef := by
    rw [← diagonal_one]
    exact posDef_diagonal_iff.mpr fun _ : Fin 1 ↦ zero_lt_one
  have hQ₀₁_ne : Q₀₁ ≠ 0 := fun h ↦ by
    have h00 := congrFun (congrFun h 0) 0; simp [Q₀₁] at h00
  have hQ₀₁_gram : Q₀₁ᵀ * Q₀₁ = single (0 : Fin 2) (0 : Fin 2) (1 : ℝ) := by
    simp [Q₀₁, single_mul_single_same]
  have hS_eq : (1 : Matrix (Fin 2) (Fin 2) ℝ) -
      Q₀₁ᵀ * (1 : Matrix (Fin 1) (Fin 1) ℝ)⁻¹ * Q₀₁ = S := by
    simp only [inv_one, Matrix.mul_one, hQ₀₁_gram, S]
    ext i j; fin_cases i <;> fin_cases j <;> simp
  have hV₁_nn : IsNonnegDiagUpperTriangular V₁ := by
    refine ⟨fun i j hji ↦ ?_, fun i ↦ ?_⟩
    · fin_cases i <;> fin_cases j <;> simp [V₁] at hji ⊢
    · fin_cases i <;> simp [V₁]
  have hV₂_nn : IsNonnegDiagUpperTriangular V₂ := by
    refine ⟨fun i j hji ↦ ?_, fun i ↦ ?_⟩
    · fin_cases i <;> fin_cases j <;> simp [V₂] at hji ⊢
    · fin_cases i <;> simp [V₂]
  have hV₁_gram : V₁ᵀ * V₁ = S := by simp [V₁, S, single_mul_single_same]
  have hV₂_gram : V₂ᵀ * V₂ = S := by simp [V₂, S, single_mul_single_same]
  have hsum_one : single (0 : Fin 2) 0 (1 : ℝ) + S = (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [S]
  have hU_nn :
      IsNonnegDiagUpperTriangular (fromFinBlocks (1 : Matrix (Fin 1) (Fin 1) ℝ) Q₀₁ 0 V₁) :=
    isNonnegDiagUpperTriangular_fromFinBlocks_zero_iff.mpr
      ⟨isNonnegDiagUpperTriangular_one, hV₁_nn⟩
  have hU'_nn :
      IsNonnegDiagUpperTriangular (fromFinBlocks (1 : Matrix (Fin 1) (Fin 1) ℝ) Q₀₁ 0 V₂) :=
    isNonnegDiagUpperTriangular_fromFinBlocks_zero_iff.mpr
      ⟨isNonnegDiagUpperTriangular_one, hV₂_nn⟩
  have hU_gram :
      (fromFinBlocks (1 : Matrix (Fin 1) (Fin 1) ℝ) Q₀₁ 0 V₁)ᵀ *
        fromFinBlocks 1 Q₀₁ 0 V₁ = fromFinBlocks 1 Q₀₁ Q₀₁ᵀ 1 := by
    rw [fromFinBlocks_transpose, fromFinBlocks_mul]
    simp [hQ₀₁_gram, hV₁_gram, hsum_one]
  have hU'_gram :
      (fromFinBlocks (1 : Matrix (Fin 1) (Fin 1) ℝ) Q₀₁ 0 V₂)ᵀ *
        fromFinBlocks 1 Q₀₁ 0 V₂ = fromFinBlocks 1 Q₀₁ Q₀₁ᵀ 1 := by
    rw [fromFinBlocks_transpose, fromFinBlocks_mul]
    simp [hQ₀₁_gram, hV₂_gram, hsum_one]
  have hQ_psd : (fromFinBlocks (1 : Matrix (Fin 1) (Fin 1) ℝ) Q₀₁ Q₀₁ᵀ 1).PosSemidef := by
    rw [← hU_gram, ← conjTranspose_eq_transpose_of_trivial]
    exact posSemidef_conjTranspose_mul_self _
  have hS_det : ((1 : Matrix (Fin 2) (Fin 2) ℝ) -
      Q₀₁ᵀ * (1 : Matrix (Fin 1) (Fin 1) ℝ)⁻¹ * Q₀₁).det = 0 := by
    rw [hS_eq, det_fin_two]
    simp [S]
  have hV_ne : V₁ ≠ V₂ := fun h ↦ by
    have h01 := congrFun (congrFun h 0) 1; simp [V₁, V₂] at h01
  have h11_ne :
      finBlock₁₁ (fromFinBlocks (1 : Matrix (Fin 1) (Fin 1) ℝ) Q₀₁ 0 V₁) ≠
        finBlock₁₁ (fromFinBlocks (1 : Matrix (Fin 1) (Fin 1) ℝ) Q₀₁ 0 V₂) := by
    simpa using hV_ne
  exact ⟨1, Q₀₁, 1, fromFinBlocks 1 Q₀₁ 0 V₁, fromFinBlocks 1 Q₀₁ 0 V₂,
    hQ_psd, hQ₀₀, hQ₀₁_ne, hS_det, hU_nn, hU'_nn, hU_gram, hU'_gram,
    fun h ↦ h11_ne (congrArg finBlock₁₁ h), h11_ne, by simp, by simp⟩

end BlockCholeskySchur

/-! ### 5. QR-to-Cholesky Extraction and Universal Q-Less Upper-Triangularization -/

section QRExtraction

/-- **Semi-orthogonal QR Gram preservation (`Qᵀ * Q = 1` form)**: if `M = Q * U` and `Qᵀ * Q = 1`,
then `Uᵀ * U = Mᵀ * M`. -/
theorem transpose_mul_self_eq_of_eq_mul_of_transpose_mul_self_eq_one {a b : ℕ}
    {M Q : Matrix (Fin a) (Fin b) ℝ} {U : Matrix (Fin b) (Fin b) ℝ}
    (hQ : Qᵀ * Q = 1) (hM : M = Q * U) : Uᵀ * U = Mᵀ * M := by
  calc Uᵀ * U = Uᵀ * (Qᵀ * Q) * U := by rw [hQ, Matrix.mul_one]
    _ = (Q * U)ᵀ * (Q * U) := by simp only [transpose_mul, Matrix.mul_assoc]
    _ = Mᵀ * M := by rw [← hM]

/-- **Semi-orthogonal QR Gram preservation (`IsUnitaryCols` form)**: if `Q.IsUnitaryCols` and
`M = Q * U`, then `Uᵀ * U = Mᵀ * M`. -/
theorem IsUnitaryCols.transpose_mul_self_eq_of_eq_mul {a b : ℕ}
    {M Q : Matrix (Fin a) (Fin b) ℝ} {U : Matrix (Fin b) (Fin b) ℝ}
    (hQ : Q.IsUnitaryCols) (hM : M = Q * U) : Uᵀ * U = Mᵀ * M := by
  have hQ_tr : Qᵀ * Q = 1 := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using isUnitaryCols_iff.mp hQ
  exact transpose_mul_self_eq_of_eq_mul_of_transpose_mul_self_eq_one hQ_tr hM

/-- **Thin QR Cholesky existence**: when `b ≤ a`, every `M : Matrix (Fin a) (Fin b) ℝ` admits a
semi-orthogonal factor `Q` (`Qᵀ * Q = 1`) and a nonnegative-diagonal upper-triangular factor `U`
satisfying `M = Q * U` and `Uᵀ * U = Mᵀ * M`, with `IsPosDiagUpperTriangular U` whenever
`M.rank = b`. -/
theorem exists_thin_qr_cholesky {a b : ℕ} (hba : b ≤ a) (M : Matrix (Fin a) (Fin b) ℝ) :
    ∃ (Q : Matrix (Fin a) (Fin b) ℝ) (U : Matrix (Fin b) (Fin b) ℝ),
      Q.IsUnitaryCols ∧ Qᵀ * Q = 1 ∧ IsNonnegDiagUpperTriangular U ∧
        M = Q * U ∧ Uᵀ * U = Mᵀ * M ∧ (M.rank = b → IsPosDiagUpperTriangular U) := by
  obtain ⟨Q, U, hQ, hUtri, hUnonneg, hM, hpos⟩ := exists_thin_qr_factorization hba M
  have hQ_tr : Qᵀ * Q = 1 := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using isUnitaryCols_iff.mp hQ
  exact ⟨Q, U, hQ, hQ_tr, ⟨hUtri, hUnonneg⟩, hM,
    IsUnitaryCols.transpose_mul_self_eq_of_eq_mul hQ hM, fun hr ↦ ⟨hUtri, hpos hr⟩⟩

/-- **Uniqueness of positive-diagonal thin QR Cholesky factorization**: any two thin QR
decompositions `M = Q₁ * U₁ = Q₂ * U₂` with unitary columns and positive-diagonal upper-triangular
factors coincide (`Q₁ = Q₂` and `U₁ = U₂`). -/
theorem thin_qr_cholesky_unique {a b : ℕ} {M Q₁ Q₂ : Matrix (Fin a) (Fin b) ℝ}
    {U₁ U₂ : Matrix (Fin b) (Fin b) ℝ}
    (hQ₁ : Q₁.IsUnitaryCols) (hU₁ : IsPosDiagUpperTriangular U₁) (hM₁ : M = Q₁ * U₁)
    (hQ₂ : Q₂.IsUnitaryCols) (hU₂ : IsPosDiagUpperTriangular U₂) (hM₂ : M = Q₂ * U₂) :
    Q₁ = Q₂ ∧ U₁ = U₂ :=
  thin_qr_unique hQ₁ hU₁.1 hU₁.2 hM₁ hQ₂ hU₂.1 hU₂.2 hM₂

/-- **Existence of a Q-less upper-triangular Gram factor for arbitrary rectangular shape**: every
`M : Matrix (Fin a) (Fin b) ℝ` (for all `a, b : ℕ`) admits a square `U : Matrix (Fin b) (Fin b) ℝ`
with `IsNonnegDiagUpperTriangular U` and `Uᵀ * U = Mᵀ * M`. -/
theorem exists_isNonnegDiagUpperTriangular_transpose_mul_self_eq {a b : ℕ}
    (M : Matrix (Fin a) (Fin b) ℝ) :
    ∃ U : Matrix (Fin b) (Fin b) ℝ, IsNonnegDiagUpperTriangular U ∧ Uᵀ * U = Mᵀ * M := by
  obtain ⟨Q, hQ, R, hR_trap, hR_diag, hM⟩ := exists_qr_factorization M
  let U : Matrix (Fin b) (Fin b) ℝ :=
    Matrix.of fun i j ↦ if hi : (i : ℕ) < a then R ⟨i, hi⟩ j else 0
  have hUtri : U.IsUpperTriangular := fun i j hji ↦ by
    simp only [U, of_apply]
    split_ifs with hi
    · exact isUpperTrapezoidal_iff.mp hR_trap ⟨i, hi⟩ j hji
    · rfl
  have hUnonneg : ∀ i : Fin b, 0 ≤ U i i := fun i ↦ by
    simp only [U, of_apply]
    split_ifs with hi
    · exact hR_diag ⟨i, hi⟩ i rfl
    · exact le_rfl
  have hQ_orth : Qᵀ * Q = 1 := by
    simpa only [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using
      mem_unitaryGroup_iff'.mp hQ
  have hM_gram : Mᵀ * M = Rᵀ * R := by
    calc Mᵀ * M = Rᵀ * (Qᵀ * Q) * R := by rw [hM]; simp only [transpose_mul, Matrix.mul_assoc]
      _ = Rᵀ * R := by rw [hQ_orth, Matrix.mul_one]
  refine ⟨U, ⟨hUtri, hUnonneg⟩, ?_⟩
  rw [hM_gram]
  ext j₁ j₂
  simp only [Matrix.mul_apply, transpose_apply]
  let Sb : Finset (Fin b) := Finset.univ.filter fun k : Fin b ↦ (k : ℕ) < a
  let Sa : Finset (Fin a) := Finset.univ.filter fun r : Fin a ↦ (r : ℕ) < b
  have hsum_U : (∑ k : Fin b, U k j₁ * U k j₂) = ∑ k ∈ Sb, U k j₁ * U k j₂ := by
    refine (Finset.sum_subset (Finset.subset_univ Sb) fun k _ hk ↦ ?_).symm
    have hka : ¬ (k : ℕ) < a := by simpa [Sb] using hk
    simp [U, hka]
  have hsum_R : (∑ r : Fin a, R r j₁ * R r j₂) = ∑ r ∈ Sa, R r j₁ * R r j₂ := by
    refine (Finset.sum_subset (Finset.subset_univ Sa) fun r _ hr ↦ ?_).symm
    have hrb : b ≤ (r : ℕ) := not_lt.mp (by simpa [Sa] using hr)
    rw [isUpperTrapezoidal_iff.mp hR_trap r j₁ (lt_of_lt_of_le j₁.isLt hrb), zero_mul]
  rw [hsum_U, hsum_R]
  refine Finset.sum_bij'
    (fun k hk ↦ ⟨(k : ℕ), (Finset.mem_filter.mp hk).2⟩)
    (fun r hr ↦ ⟨(r : ℕ), (Finset.mem_filter.mp hr).2⟩)
    (fun k _ ↦ by simp [Sa, k.isLt])
    (fun r _ ↦ by simp [Sb, r.isLt])
    (fun k _ ↦ Fin.ext rfl)
    (fun r _ ↦ Fin.ext rfl)
    (fun k hk ↦ ?_)
  have hka : (k : ℕ) < a := (Finset.mem_filter.mp hk).2
  simp [U, hka]

/-- **Universal Q-less QR upper-triangularization**: maps any rectangular real matrix
`M : Matrix (Fin a) (Fin b) ℝ` (for arbitrary `a, b : ℕ`) to a square nonnegative-diagonal
upper-triangular factor `U : Matrix (Fin b) (Fin b) ℝ` satisfying `Uᵀ * U = Mᵀ * M`. -/
noncomputable def qlessUpperFactor {a b : ℕ} (M : Matrix (Fin a) (Fin b) ℝ) :
    Matrix (Fin b) (Fin b) ℝ :=
  (exists_isNonnegDiagUpperTriangular_transpose_mul_self_eq M).choose

/-- Definitional expansion of `qlessUpperFactor`. -/
theorem qlessUpperFactor_def {a b : ℕ} (M : Matrix (Fin a) (Fin b) ℝ) :
    qlessUpperFactor M = (exists_isNonnegDiagUpperTriangular_transpose_mul_self_eq M).choose := rfl

/-- `qlessUpperFactor M` is upper triangular with nonnegative diagonal entries for all
`a, b : ℕ`. -/
theorem isNonnegDiagUpperTriangular_qlessUpperFactor {a b : ℕ} (M : Matrix (Fin a) (Fin b) ℝ) :
    IsNonnegDiagUpperTriangular (qlessUpperFactor M) :=
  (exists_isNonnegDiagUpperTriangular_transpose_mul_self_eq M).choose_spec.1

/-- `qlessUpperFactor M` is upper triangular for all `a, b : ℕ`. -/
theorem isUpperTriangular_qlessUpperFactor {a b : ℕ} (M : Matrix (Fin a) (Fin b) ℝ) :
    (qlessUpperFactor M).IsUpperTriangular :=
  (isNonnegDiagUpperTriangular_qlessUpperFactor M).1

/-- Every diagonal entry of `qlessUpperFactor M` is nonnegative. -/
theorem qlessUpperFactor_diag_nonneg {a b : ℕ} (M : Matrix (Fin a) (Fin b) ℝ) (i : Fin b) :
    0 ≤ qlessUpperFactor M i i :=
  (isNonnegDiagUpperTriangular_qlessUpperFactor M).2 i

/-- **Q-less QR Gram identity**: `(qlessUpperFactor M)ᵀ * qlessUpperFactor M = Mᵀ * M` holds
unconditionally for all dimensions `a, b : ℕ`. -/
@[simp, grind =]
theorem transpose_qlessUpperFactor_mul_self {a b : ℕ} (M : Matrix (Fin a) (Fin b) ℝ) :
    (qlessUpperFactor M)ᵀ * qlessUpperFactor M = Mᵀ * M :=
  (exists_isNonnegDiagUpperTriangular_transpose_mul_self_eq M).choose_spec.2

/-- `qlessUpperFactor M` has the same rank as `M`. -/
@[simp, grind =]
theorem rank_qlessUpperFactor {a b : ℕ} (M : Matrix (Fin a) (Fin b) ℝ) :
    (qlessUpperFactor M).rank = M.rank := by
  calc (qlessUpperFactor M).rank = (Mᵀ * M).rank :=
        rank_eq_of_eq_transpose_mul_self (transpose_qlessUpperFactor_mul_self M).symm
    _ = M.rank := by
        simpa only [conjTranspose_eq_transpose_of_trivial] using rank_conjTranspose_mul_self M

/-- `qlessUpperFactor M` preserves the Euclidean `ℓ₂` operator norm `‖M‖`. -/
@[simp, grind =]
theorem l2_opNorm_qlessUpperFactor {a b : ℕ} (M : Matrix (Fin a) (Fin b) ℝ) :
    ‖qlessUpperFactor M‖ = ‖M‖ :=
  l2_opNorm_eq_of_transpose_mul_self_eq (transpose_qlessUpperFactor_mul_self M)

/-- When `Mᵀ * M = Q` for a positive-definite matrix `Q`, `qlessUpperFactor M` coincides with the
canonical Cholesky factor `PosDef.upperCholesky hQ`. -/
theorem qlessUpperFactor_eq_upperCholesky {a b : ℕ} {M : Matrix (Fin a) (Fin b) ℝ}
    {Q : Matrix (Fin b) (Fin b) ℝ} (hQ : Q.PosDef) (hM : Mᵀ * M = Q) :
    qlessUpperFactor M = PosDef.upperCholesky hQ :=
  PosDef.eq_upperCholesky_of_isNonnegDiagUpperTriangular hQ
    (isNonnegDiagUpperTriangular_qlessUpperFactor M)
    ((transpose_qlessUpperFactor_mul_self M).trans hM)

/-- **Combined Q-less QR Block Cholesky–Schur Extraction**: for any `M : Matrix (Fin a)
(Fin (m + p)) ℝ` whose Gram matrix is `fromFinBlocks Q₀₀ Q₀₁ Q₀₁ᵀ Q₁₁` with `hQ₀₀ : Q₀₀.PosDef`,
the Q-less upper factor `U = qlessUpperFactor M` directly encodes the unique pivot Cholesky factor
`finBlock₀₀ U = PosDef.upperCholesky hQ₀₀`, the optimal gain `(finBlock₀₀ U)⁻¹ * finBlock₀₁ U =
Q₀₀⁻¹ * Q₀₁`, and a nonnegative-diagonal upper-triangular Cholesky factor `finBlock₁₁ U` of the
Schur complement `Q₁₁ - Q₀₁ᵀ * Q₀₀⁻¹ * Q₀₁`. -/
theorem qlessUpperFactor_block_schur {a m p : ℕ}
    {M : Matrix (Fin a) (Fin (m + p)) ℝ}
    {Q₀₀ : Matrix (Fin m) (Fin m) ℝ} {Q₀₁ : Matrix (Fin m) (Fin p) ℝ}
    {Q₁₁ : Matrix (Fin p) (Fin p) ℝ}
    (hQ₀₀ : Q₀₀.PosDef) (hM : Mᵀ * M = fromFinBlocks Q₀₀ Q₀₁ Q₀₁ᵀ Q₁₁) :
    let U := qlessUpperFactor M
    finBlock₁₀ U = 0 ∧
      finBlock₀₀ U = PosDef.upperCholesky hQ₀₀ ∧
      IsPosDiagUpperTriangular (finBlock₀₀ U) ∧
      IsUnit (finBlock₀₀ U) ∧
      finBlock₀₁ U = PosDef.upperCholesky hQ₀₀ * (Q₀₀⁻¹ * Q₀₁) ∧
      (finBlock₀₀ U)⁻¹ * finBlock₀₁ U = Q₀₀⁻¹ * Q₀₁ ∧
      IsNonnegDiagUpperTriangular (finBlock₁₁ U) ∧
      (finBlock₁₁ U)ᵀ * finBlock₁₁ U = Q₁₁ - Q₀₁ᵀ * Q₀₀⁻¹ * Q₀₁ := by
  dsimp only
  set U := qlessUpperFactor M
  have hUnn : IsNonnegDiagUpperTriangular U := isNonnegDiagUpperTriangular_qlessUpperFactor M
  have hUgram : Uᵀ * U = fromFinBlocks Q₀₀ Q₀₁ Q₀₁ᵀ Q₁₁ :=
    (transpose_qlessUpperFactor_mul_self M).trans hM
  obtain ⟨h10, -, h11_tri, -, h00_unit, -, -, hgain, hschur, -⟩ :=
    block_cholesky_schur hQ₀₀ hUnn.1 hUgram
  obtain ⟨h00_eq, -, h01_eq⟩ :=
    block_cholesky_top_row_unique hQ₀₀ hUnn.1 hUgram (fun i ↦ hUnn.2 (Fin.castAdd p i))
  have h11_nn : IsNonnegDiagUpperTriangular (finBlock₁₁ U) :=
    ⟨h11_tri, fun j ↦ hUnn.2 (Fin.natAdd m j)⟩
  exact ⟨h10, h00_eq, h00_eq ▸ PosDef.isPosDiagUpperTriangular_upperCholesky hQ₀₀, h00_unit,
    h01_eq, hgain, h11_nn, hschur⟩

end QRExtraction

end Papers.arxiv_2609_21053
