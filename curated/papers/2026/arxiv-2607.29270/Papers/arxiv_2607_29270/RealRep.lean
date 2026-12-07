module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Salman Ahmadi-Asl, Valentin Leplat, and Mohammad S. Alkousa, "Iterative Methods for Computing
the Moore--Penrose Inverse of Split-Quaternion Matrices with Applications", arXiv:2607.29270,
https://arxiv.org/abs/2607.29270. Original paper copyright (c) 2026 the author(s), licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import PaperLib.Algebra.Quaternion.SplitQuaternion
public import PaperLib.Analysis.Matrix.LowRankTangent
public import PaperLib.Analysis.OperatorSpace.Defs
public import PaperLib.LinearAlgebra.Quaternion.SplitRepresentation
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.Rank

import Mathlib.Analysis.Real.Sqrt

/-!
# Real Block Representation, `i`-Conjugate Transpose, and Norms for Split-Quaternion Matrices

This module formalizes Section 2 and Appendix A.1–A.3 of Ahmadi-Asl, Leplat, and Alkousa,
*"Iterative Methods for Computing the Moore--Penrose Inverse of Split-Quaternion Matrices with
Applications"* (`arXiv:2607.29270`):

1. **Component projections and the `2m × 2n` real block representation**: component matrices
   `rePart`, `imIPart`, `imJPart`, `imKPart`, the block real representation `realRep` (`A ↦ A^σ`)
   and its explicit inverse `realRepInv` (`Y ↦ σ⁻¹(Y)`), `realRepLinearEquiv`, `realRepAlgEquiv`,
   compatibility with matrix multiplication, polynomial evaluation, and submatrices, and scalar
   basis correspondence under `SplitQuaternion.toRealMatrixEquiv`.
2. **`i`-conjugate transpose (`H`-adjoint) vs. full conjugate transpose**: reuse of
   `Matrix.conjITranspose` (`A^H`), proof that `realRep A.conjITranspose = (realRep A)ᵀ`, and
   contrast with Mathlib's full conjugate transpose `Aᴴ` (`A^*`) via a concrete witness showing
   `realRep Aᴴ ≠ (realRep A)ᵀ`.
3. **Euclidean Frobenius norm, spectral norm, and `σ`-rank**: reuse of `Matrix.splitQuatFrobNorm`
   and `Matrix.splitQuatFrobNormSq`, the exact scaling law
   `Matrix.matrixFrobNorm (realRep A) ^ 2 = 2 * Matrix.splitQuatFrobNormSq A`, `sigmaNorm2`, and
   `sigmaRank`.

## Main declarations

* `Papers.arxiv_2607_29270.rePart`, `Papers.arxiv_2607_29270.imIPart`,
  `Papers.arxiv_2607_29270.imJPart`, `Papers.arxiv_2607_29270.imKPart`.
* `Papers.arxiv_2607_29270.realRep`, `Papers.arxiv_2607_29270.realRepInv`,
  `Papers.arxiv_2607_29270.realRepLinearEquiv`, `Papers.arxiv_2607_29270.realRepAlgEquiv`,
  `Papers.arxiv_2607_29270.realRep_mul`, `Papers.arxiv_2607_29270.realRep_bijective`,
  `Papers.arxiv_2607_29270.realRep_submatrix`.
* `Papers.arxiv_2607_29270.toRealMatrixEquiv_conjI`,
  `Papers.arxiv_2607_29270.realRep_conjITranspose`,
  `Papers.arxiv_2607_29270.realRep_conjTranspose_ne_transpose_witness`.
* `Papers.arxiv_2607_29270.splitQuatFrobNormSq_eq_sum_components`,
  `Papers.arxiv_2607_29270.matrixFrobNorm_sq_realRep`,
  `Papers.arxiv_2607_29270.matrixFrobNorm_realRep`,
  `Papers.arxiv_2607_29270.splitQuatFrobNorm_realRepInv`,
  `Papers.arxiv_2607_29270.sigmaNorm2`, `Papers.arxiv_2607_29270.sigmaRank`.

## Source correspondence

* `main_split_Q_for_proofreading.tex`:
  - `\label{eq:sigma_scalar}`: `toRealMatrixEquiv_one`, `toRealMatrixEquiv_i`,
    `toRealMatrixEquiv_j`, `toRealMatrixEquiv_k`.
  - `\label{eq:sigma_matrix}`, `\label{lem:sigma_properties}`:
    `realRep`, `realRepInv`, `realRep_add`, `realRep_smul`, `realRep_mul`, `realRepInv_realRep`,
    `realRep_realRepInv`, `realRep_bijective`, `realRep_injective`, `realRepLinearEquiv`,
    `realRepAlgEquiv`, `realRep_submatrix`.
  - `\label{lem:tau_transpose}`, `\label{eq:adjoint_representation}`:
    `toRealMatrixEquiv_conjI`, `realRep_conjITranspose`, `realRepInv_transpose`,
    `realRep_conjTranspose_ne_transpose_witness`.
  - `\label{eq:sq_frobenius}`, `\label{eq:norm_relation}`:
    `splitQuatFrobNormSq_eq_sum_components`, `matrixFrobNorm_sq_realRep`,
    `matrixFrobNorm_realRep`, `splitQuatFrobNorm_realRepInv`, `sigmaNorm2`, `sigmaRank`.

## Formalization Notes

None.
-/

public section

open scoped Matrix

namespace Papers.arxiv_2607_29270

/-! ### 1. Scalar Real Representation Basis and `i`-Conjugation -/

section ScalarRep

/-- Under `SplitQuaternion.toRealMatrixEquiv`, `1` maps to the `2 × 2` real identity matrix. -/
theorem toRealMatrixEquiv_one :
    SplitQuaternion.toRealMatrixEquiv (1 : SplitQuaternion ℝ) =
      Matrix.of ![![(1 : ℝ), 0], ![0, 1]] := by
  rw [SplitQuaternion.toRealMatrixEquiv_apply]
  ext a b
  fin_cases a <;> fin_cases b <;> simp

/-- Under `SplitQuaternion.toRealMatrixEquiv`, `i` maps to `Matrix.of ![![0, -1], ![1, 0]]`. -/
theorem toRealMatrixEquiv_i :
    SplitQuaternion.toRealMatrixEquiv (SplitQuaternion.i : SplitQuaternion ℝ) =
      Matrix.of ![![(0 : ℝ), -1], ![1, 0]] := by
  rw [SplitQuaternion.toRealMatrixEquiv_apply]
  ext a b
  fin_cases a <;> fin_cases b <;> simp

/-- Under `SplitQuaternion.toRealMatrixEquiv`, `j` maps to `Matrix.of ![![1, 0], ![0, -1]]`. -/
theorem toRealMatrixEquiv_j :
    SplitQuaternion.toRealMatrixEquiv (SplitQuaternion.j : SplitQuaternion ℝ) =
      Matrix.of ![![(1 : ℝ), 0], ![0, -1]] := by
  rw [SplitQuaternion.toRealMatrixEquiv_apply]
  ext a b
  fin_cases a <;> fin_cases b <;> simp

/-- Under `SplitQuaternion.toRealMatrixEquiv`, `k` maps to `Matrix.of ![![0, 1], ![1, 0]]`. -/
theorem toRealMatrixEquiv_k :
    SplitQuaternion.toRealMatrixEquiv (SplitQuaternion.k : SplitQuaternion ℝ) =
      Matrix.of ![![(0 : ℝ), 1], ![1, 0]] := by
  rw [SplitQuaternion.toRealMatrixEquiv_apply]
  ext a b
  fin_cases a <;> fin_cases b <;> simp

/-- The `i`-conjugation `SplitQuaternion.conjI` intertwines `toRealMatrixEquiv` with real matrix
transposition. -/
theorem toRealMatrixEquiv_conjI (q : SplitQuaternion ℝ) :
    SplitQuaternion.toRealMatrixEquiv (SplitQuaternion.conjI q) =
      (SplitQuaternion.toRealMatrixEquiv q)ᵀ := by
  rw [SplitQuaternion.toRealMatrixEquiv_apply, SplitQuaternion.toRealMatrixEquiv_apply]
  ext a b
  fin_cases a <;> fin_cases b <;> simp

end ScalarRep

/-! ### 2. Component Matrices and Real Block Representation -/

section ComponentsAndRealRep

variable {m n l p q : Type*}

/-- The scalar (`1`) component matrix of a split-quaternion matrix `A`. -/
def rePart (A : Matrix m n (SplitQuaternion ℝ)) : Matrix m n ℝ :=
  Matrix.of fun i j ↦ (A i j).re

/-- The `i`-component matrix of a split-quaternion matrix `A`. -/
def imIPart (A : Matrix m n (SplitQuaternion ℝ)) : Matrix m n ℝ :=
  Matrix.of fun i j ↦ (A i j).imI

/-- The `j`-component matrix of a split-quaternion matrix `A`. -/
def imJPart (A : Matrix m n (SplitQuaternion ℝ)) : Matrix m n ℝ :=
  Matrix.of fun i j ↦ (A i j).imJ

/-- The `k`-component matrix of a split-quaternion matrix `A`. -/
def imKPart (A : Matrix m n (SplitQuaternion ℝ)) : Matrix m n ℝ :=
  Matrix.of fun i j ↦ (A i j).imK

@[simp] theorem rePart_apply (A : Matrix m n (SplitQuaternion ℝ)) (i : m) (j : n) :
    rePart A i j = (A i j).re := by rfl

@[simp] theorem imIPart_apply (A : Matrix m n (SplitQuaternion ℝ)) (i : m) (j : n) :
    imIPart A i j = (A i j).imI := by rfl

@[simp] theorem imJPart_apply (A : Matrix m n (SplitQuaternion ℝ)) (i : m) (j : n) :
    imJPart A i j = (A i j).imJ := by rfl

@[simp] theorem imKPart_apply (A : Matrix m n (SplitQuaternion ℝ)) (i : m) (j : n) :
    imKPart A i j = (A i j).imK := by rfl

@[simp] theorem rePart_zero : rePart (0 : Matrix m n (SplitQuaternion ℝ)) = 0 := by
  ext i j; simp

@[simp] theorem imIPart_zero : imIPart (0 : Matrix m n (SplitQuaternion ℝ)) = 0 := by
  ext i j; simp

@[simp] theorem imJPart_zero : imJPart (0 : Matrix m n (SplitQuaternion ℝ)) = 0 := by
  ext i j; simp

@[simp] theorem imKPart_zero : imKPart (0 : Matrix m n (SplitQuaternion ℝ)) = 0 := by
  ext i j; simp

/-- The `2m × 2n` real block representation `A^σ` of a split-quaternion matrix
`A = A₁ + A₂ i + A₃ j + A₄ k`, defined by
`fromBlocks (A₁ + A₃) (-A₂ + A₄) (A₂ + A₄) (A₁ - A₃)`. -/
def realRep (A : Matrix m n (SplitQuaternion ℝ)) : Matrix (m ⊕ m) (n ⊕ n) ℝ :=
  Matrix.fromBlocks (rePart A + imJPart A) (-imIPart A + imKPart A)
    (imIPart A + imKPart A) (rePart A - imJPart A)

/-- Definitional expansion of `realRep`. -/
theorem realRep_def (A : Matrix m n (SplitQuaternion ℝ)) :
    realRep A =
      Matrix.fromBlocks (rePart A + imJPart A) (-imIPart A + imKPart A)
        (imIPart A + imKPart A) (rePart A - imJPart A) := by rfl

/-- The explicit inverse `σ⁻¹(Y)` recovering a split-quaternion matrix from a `2m × 2n` real
block matrix `Y`. -/
noncomputable def realRepInv (Y : Matrix (m ⊕ m) (n ⊕ n) ℝ) : Matrix m n (SplitQuaternion ℝ) :=
  Matrix.of fun i j ↦
    ⟨(Y (Sum.inl i) (Sum.inl j) + Y (Sum.inr i) (Sum.inr j)) / 2,
     (Y (Sum.inr i) (Sum.inl j) - Y (Sum.inl i) (Sum.inr j)) / 2,
     (Y (Sum.inl i) (Sum.inl j) - Y (Sum.inr i) (Sum.inr j)) / 2,
     (Y (Sum.inr i) (Sum.inl j) + Y (Sum.inl i) (Sum.inr j)) / 2⟩

@[simp] theorem realRep_apply_inl_inl (A : Matrix m n (SplitQuaternion ℝ)) (i : m) (j : n) :
    realRep A (Sum.inl i) (Sum.inl j) = (A i j).re + (A i j).imJ := by rfl

@[simp] theorem realRep_apply_inl_inr (A : Matrix m n (SplitQuaternion ℝ)) (i : m) (j : n) :
    realRep A (Sum.inl i) (Sum.inr j) = -(A i j).imI + (A i j).imK := by rfl

@[simp] theorem realRep_apply_inr_inl (A : Matrix m n (SplitQuaternion ℝ)) (i : m) (j : n) :
    realRep A (Sum.inr i) (Sum.inl j) = (A i j).imI + (A i j).imK := by rfl

@[simp] theorem realRep_apply_inr_inr (A : Matrix m n (SplitQuaternion ℝ)) (i : m) (j : n) :
    realRep A (Sum.inr i) (Sum.inr j) = (A i j).re - (A i j).imJ := by rfl

@[simp] theorem realRepInv_apply_re (Y : Matrix (m ⊕ m) (n ⊕ n) ℝ) (i : m) (j : n) :
    (realRepInv Y i j).re = (Y (Sum.inl i) (Sum.inl j) + Y (Sum.inr i) (Sum.inr j)) / 2 := by rfl

@[simp] theorem realRepInv_apply_imI (Y : Matrix (m ⊕ m) (n ⊕ n) ℝ) (i : m) (j : n) :
    (realRepInv Y i j).imI = (Y (Sum.inr i) (Sum.inl j) - Y (Sum.inl i) (Sum.inr j)) / 2 := by rfl

@[simp] theorem realRepInv_apply_imJ (Y : Matrix (m ⊕ m) (n ⊕ n) ℝ) (i : m) (j : n) :
    (realRepInv Y i j).imJ = (Y (Sum.inl i) (Sum.inl j) - Y (Sum.inr i) (Sum.inr j)) / 2 := by rfl

@[simp] theorem realRepInv_apply_imK (Y : Matrix (m ⊕ m) (n ⊕ n) ℝ) (i : m) (j : n) :
    (realRepInv Y i j).imK = (Y (Sum.inr i) (Sum.inl j) + Y (Sum.inl i) (Sum.inr j)) / 2 := by rfl

/-- `realRepInv` is a left inverse of `realRep`. -/
@[simp] theorem realRepInv_realRep (A : Matrix m n (SplitQuaternion ℝ)) :
    realRepInv (realRep A) = A := by
  refine Matrix.ext fun i j ↦ ?_
  ext
  · simp only [realRepInv_apply_re, realRep_apply_inl_inl, realRep_apply_inr_inr]; ring
  · simp only [realRepInv_apply_imI, realRep_apply_inr_inl, realRep_apply_inl_inr]; ring
  · simp only [realRepInv_apply_imJ, realRep_apply_inl_inl, realRep_apply_inr_inr]; ring
  · simp only [realRepInv_apply_imK, realRep_apply_inr_inl, realRep_apply_inl_inr]; ring

/-- `realRepInv` is a right inverse of `realRep`. -/
@[simp] theorem realRep_realRepInv (Y : Matrix (m ⊕ m) (n ⊕ n) ℝ) :
    realRep (realRepInv Y) = Y := by
  ext (i | i) (j | j) <;> simp <;> ring

/-- The real block representation `realRep` is bijective. -/
theorem realRep_bijective :
    Function.Bijective (realRep : Matrix m n (SplitQuaternion ℝ) → Matrix (m ⊕ m) (n ⊕ n) ℝ) :=
  Function.bijective_iff_has_inverse.mpr ⟨realRepInv, realRepInv_realRep, realRep_realRepInv⟩

/-- The real block representation `realRep` is injective. -/
theorem realRep_injective :
    Function.Injective (realRep : Matrix m n (SplitQuaternion ℝ) → Matrix (m ⊕ m) (n ⊕ n) ℝ) :=
  realRep_bijective.injective

/-- The real block representation preserves matrix addition. -/
@[simp] theorem realRep_add (A B : Matrix m n (SplitQuaternion ℝ)) :
    realRep (A + B) = realRep A + realRep B := by
  ext (i | i) (j | j) <;> simp <;> ring

/-- The real block representation preserves real scalar multiplication. -/
@[simp] theorem realRep_smul (α : ℝ) (A : Matrix m n (SplitQuaternion ℝ)) :
    realRep (α • A) = α • realRep A := by
  ext (i | i) (j | j) <;> simp <;> ring

/-- The real block representation maps `0` to `0`. -/
@[simp] theorem realRep_zero : realRep (0 : Matrix m n (SplitQuaternion ℝ)) = 0 := by
  ext (i | i) (j | j) <;> simp

/-- `realRep A = 0` if and only if `A = 0`. -/
@[simp] theorem realRep_eq_zero_iff {A : Matrix m n (SplitQuaternion ℝ)} :
    realRep A = 0 ↔ A = 0 :=
  ⟨fun h ↦ realRep_injective (h.trans realRep_zero.symm), fun h ↦ h ▸ realRep_zero⟩

/-- `realRep A ≠ 0` if and only if `A ≠ 0`. -/
theorem realRep_ne_zero_iff {A : Matrix m n (SplitQuaternion ℝ)} :
    realRep A ≠ 0 ↔ A ≠ 0 :=
  not_congr realRep_eq_zero_iff

/-- The real block representation preserves negation. -/
@[simp] theorem realRep_neg (A : Matrix m n (SplitQuaternion ℝ)) :
    realRep (-A) = -realRep A := by
  ext (i | i) (j | j) <;> simp <;> ring

/-- The real block representation preserves subtraction. -/
@[simp] theorem realRep_sub (A B : Matrix m n (SplitQuaternion ℝ)) :
    realRep (A - B) = realRep A - realRep B := by
  ext (i | i) (j | j) <;> simp <;> ring

/-- The real block representation maps the identity matrix to the identity matrix. -/
@[simp] theorem realRep_one [DecidableEq m] :
    realRep (1 : Matrix m m (SplitQuaternion ℝ)) = 1 := by
  ext (i | i) (j | j) <;> by_cases h : i = j <;> simp [Matrix.one_apply, h]

private lemma re_sum_splitQ {ι : Type*} (s : Finset ι) (f : ι → SplitQuaternion ℝ) :
    (∑ j ∈ s, f j).re = ∑ j ∈ s, (f j).re := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

private lemma imI_sum_splitQ {ι : Type*} (s : Finset ι) (f : ι → SplitQuaternion ℝ) :
    (∑ j ∈ s, f j).imI = ∑ j ∈ s, (f j).imI := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

private lemma imJ_sum_splitQ {ι : Type*} (s : Finset ι) (f : ι → SplitQuaternion ℝ) :
    (∑ j ∈ s, f j).imJ = ∑ j ∈ s, (f j).imJ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

private lemma imK_sum_splitQ {ι : Type*} (s : Finset ι) (f : ι → SplitQuaternion ℝ) :
    (∑ j ∈ s, f j).imK = ∑ j ∈ s, (f j).imK := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

/-- The real block representation preserves matrix multiplication: `(A * B)^σ = A^σ * B^σ`. -/
@[simp] theorem realRep_mul [Fintype n] (A : Matrix m n (SplitQuaternion ℝ))
    (B : Matrix n l (SplitQuaternion ℝ)) :
    realRep (A * B) = realRep A * realRep B := by
  ext (i | i) (k | k)
  · simp only [realRep_apply_inl_inl, Matrix.mul_apply, Fintype.sum_sum_type,
      realRep_apply_inl_inr, realRep_apply_inr_inl, re_sum_splitQ, imJ_sum_splitQ,
      SplitQuaternion.re_mul, SplitQuaternion.imJ_mul]
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  · simp only [realRep_apply_inl_inr, Matrix.mul_apply, Fintype.sum_sum_type,
      realRep_apply_inl_inl, realRep_apply_inr_inr, imI_sum_splitQ, imK_sum_splitQ,
      SplitQuaternion.imI_mul, SplitQuaternion.imK_mul]
    rw [← Finset.sum_neg_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  · simp only [realRep_apply_inr_inl, Matrix.mul_apply, Fintype.sum_sum_type,
      realRep_apply_inl_inl, realRep_apply_inr_inr, imI_sum_splitQ, imK_sum_splitQ,
      SplitQuaternion.imI_mul, SplitQuaternion.imK_mul]
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  · simp only [realRep_apply_inr_inr, Matrix.mul_apply, Fintype.sum_sum_type,
      realRep_apply_inr_inl, realRep_apply_inl_inr, re_sum_splitQ, imJ_sum_splitQ,
      SplitQuaternion.re_mul, SplitQuaternion.imJ_mul]
    rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring

/-- The inverse real representation preserves addition. -/
@[simp] theorem realRepInv_add (X Y : Matrix (m ⊕ m) (n ⊕ n) ℝ) :
    realRepInv (X + Y) = realRepInv X + realRepInv Y := by
  apply realRep_injective
  simp

/-- The inverse real representation preserves subtraction. -/
@[simp] theorem realRepInv_sub (X Y : Matrix (m ⊕ m) (n ⊕ n) ℝ) :
    realRepInv (X - Y) = realRepInv X - realRepInv Y := by
  apply realRep_injective
  simp

/-- The inverse real representation preserves real scalar multiplication. -/
@[simp] theorem realRepInv_smul (α : ℝ) (Y : Matrix (m ⊕ m) (n ⊕ n) ℝ) :
    realRepInv (α • Y) = α • realRepInv Y := by
  apply realRep_injective
  simp

/-- The inverse real representation preserves matrix multiplication. -/
@[simp] theorem realRepInv_mul [Fintype n] (X : Matrix (m ⊕ m) (n ⊕ n) ℝ)
    (Y : Matrix (n ⊕ n) (l ⊕ l) ℝ) :
    realRepInv (X * Y) = realRepInv X * realRepInv Y := by
  apply realRep_injective
  simp

/-- The inverse real representation maps `0` to `0`. -/
@[simp] theorem realRepInv_zero :
    realRepInv (0 : Matrix (m ⊕ m) (n ⊕ n) ℝ) = 0 := by
  apply realRep_injective
  simp

/-- The inverse real representation maps `1` to `1`. -/
@[simp] theorem realRepInv_one [DecidableEq m] :
    realRepInv (1 : Matrix (m ⊕ m) (m ⊕ m) ℝ) = 1 := by
  apply realRep_injective
  simp

/-- The real block representation bundled as an `ℝ`-linear equivalence. -/
noncomputable def realRepLinearEquiv :
    Matrix m n (SplitQuaternion ℝ) ≃ₗ[ℝ] Matrix (m ⊕ m) (n ⊕ n) ℝ where
  toFun := realRep
  invFun := realRepInv
  left_inv := realRepInv_realRep
  right_inv := realRep_realRepInv
  map_add' := realRep_add
  map_smul' := realRep_smul

@[simp] theorem realRepLinearEquiv_apply (A : Matrix m n (SplitQuaternion ℝ)) :
    realRepLinearEquiv A = realRep A := by rfl

@[simp] theorem realRepLinearEquiv_symm_apply (Y : Matrix (m ⊕ m) (n ⊕ n) ℝ) :
    realRepLinearEquiv.symm Y = realRepInv Y := by rfl

/-- For square split-quaternion matrices, `realRep` is an `ℝ`-algebra isomorphism onto real
block matrices `Matrix (m ⊕ m) (m ⊕ m) ℝ`. -/
noncomputable def realRepAlgEquiv [Fintype m] [DecidableEq m] :
    Matrix m m (SplitQuaternion ℝ) ≃ₐ[ℝ] Matrix (m ⊕ m) (m ⊕ m) ℝ where
  toFun := realRep
  invFun := realRepInv
  left_inv := realRepInv_realRep
  right_inv := realRep_realRepInv
  map_mul' := realRep_mul
  map_add' := realRep_add
  commutes' r := by
    rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, realRep_smul, realRep_one]

@[simp] theorem realRepAlgEquiv_apply [Fintype m] [DecidableEq m]
    (B : Matrix m m (SplitQuaternion ℝ)) :
    realRepAlgEquiv B = realRep B := by rfl

@[simp] theorem realRepAlgEquiv_symm_apply [Fintype m] [DecidableEq m]
    (Y : Matrix (m ⊕ m) (m ⊕ m) ℝ) :
    realRepAlgEquiv.symm Y = realRepInv Y := by rfl

/-- The real block representation preserves powers of square split-quaternion matrices. -/
@[simp] theorem realRep_pow [Fintype m] [DecidableEq m] (B : Matrix m m (SplitQuaternion ℝ))
    (k : ℕ) :
    realRep (B ^ k) = realRep B ^ k :=
  map_pow (realRepAlgEquiv : Matrix m m (SplitQuaternion ℝ) ≃ₐ[ℝ] _) B k

/-- The real block representation commutes with polynomial evaluation `Polynomial.aeval`. -/
@[simp] theorem realRep_aeval [Fintype m] [DecidableEq m] (B : Matrix m m (SplitQuaternion ℝ))
    (poly : Polynomial ℝ) :
    realRep (Polynomial.aeval B poly) = Polynomial.aeval (realRep B) poly :=
  (Polynomial.aeval_algHom_apply
    (realRepAlgEquiv : Matrix m m (SplitQuaternion ℝ) ≃ₐ[ℝ] _).toAlgHom B poly).symm

/-- The real block representation commutes with extracting submatrices. -/
theorem realRep_submatrix (A : Matrix m n (SplitQuaternion ℝ)) (I : p → m) (J : q → n) :
    realRep (A.submatrix I J) = (realRep A).submatrix (Sum.map I I) (Sum.map J J) := by
  ext (i | i) (j | j) <;> simp

end ComponentsAndRealRep

/-! ### 3. The `i`-Conjugate Transpose (`H`-Adjoint) and Full Conjugate Transpose -/

section Adjoints

variable {m n : Type*}

/-- Component expansion of `Matrix.conjITranspose`:
`A.conjITranspose` has components `(A₁)ᵀ - (A₂)ᵀ i + (A₃)ᵀ j + (A₄)ᵀ k`. -/
theorem conjITranspose_parts (A : Matrix m n (SplitQuaternion ℝ)) :
    rePart A.conjITranspose = (rePart A)ᵀ ∧
      imIPart A.conjITranspose = -(imIPart A)ᵀ ∧
      imJPart A.conjITranspose = (imJPart A)ᵀ ∧
      imKPart A.conjITranspose = (imKPart A)ᵀ := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> ext i j <;> simp [Matrix.conjITranspose_apply]

/-- The real representation intertwines `Matrix.conjITranspose` with real matrix transposition:
`(A^H)^σ = (A^σ)ᵀ`. -/
@[simp] theorem realRep_conjITranspose (A : Matrix m n (SplitQuaternion ℝ)) :
    realRep A.conjITranspose = (realRep A)ᵀ := by
  ext (i | i) (j | j) <;> simp [Matrix.conjITranspose_apply]

/-- The inverse real representation intertwines real matrix transposition with
`Matrix.conjITranspose`. -/
@[simp] theorem realRepInv_transpose (Y : Matrix (m ⊕ m) (n ⊕ n) ℝ) :
    realRepInv Yᵀ = (realRepInv Y).conjITranspose := by
  apply realRep_injective
  simp

/-- Component expansion of Mathlib's full conjugate transpose `Aᴴ` (`A^*`):
`Aᴴ` has components `(A₁)ᵀ - (A₂)ᵀ i - (A₃)ᵀ j - (A₄)ᵀ k`. -/
theorem conjTranspose_parts (A : Matrix m n (SplitQuaternion ℝ)) :
    rePart Aᴴ = (rePart A)ᵀ ∧
      imIPart Aᴴ = -(imIPart A)ᵀ ∧
      imJPart Aᴴ = -(imJPart A)ᵀ ∧
      imKPart Aᴴ = -(imKPart A)ᵀ := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> ext i j <;> simp

/-- Witness showing that the full conjugate transpose `Aᴴ` (`A^*`) does not intertwine with real
matrix transposition under `realRep`: for the `1 × 1` matrix with entry `SplitQuaternion.j`,
`realRep Aᴴ ≠ (realRep A)ᵀ`. -/
theorem realRep_conjTranspose_ne_transpose_witness :
    let A : Matrix (Fin 1) (Fin 1) (SplitQuaternion ℝ) :=
      Matrix.of fun _ _ ↦ SplitQuaternion.j
    realRep Aᴴ ≠ (realRep A)ᵀ := by
  intro A h
  have h00 := congrArg (fun M : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ ↦
    M (Sum.inl 0) (Sum.inl 0)) h
  simp [A] at h00
  norm_num at h00

end Adjoints

/-! ### 4. Euclidean Frobenius Norm, Norm Relation, Spectral Norm, and `σ`-Rank -/

section NormsAndRank

variable {m n : Type*} [Fintype m] [Fintype n]

/-- Component-matrix expansion `‖A‖_F^2 = ‖A₁‖_F^2 + ‖A₂‖_F^2 + ‖A₃‖_F^2 + ‖A₄‖_F^2` using
`Matrix.splitQuatFrobNormSq` and `Matrix.matrixFrobNorm`. -/
theorem splitQuatFrobNormSq_eq_sum_components (A : Matrix m n (SplitQuaternion ℝ)) :
    Matrix.splitQuatFrobNormSq A =
      Matrix.matrixFrobNorm (rePart A) ^ 2 + Matrix.matrixFrobNorm (imIPart A) ^ 2 +
        Matrix.matrixFrobNorm (imJPart A) ^ 2 + Matrix.matrixFrobNorm (imKPart A) ^ 2 := by
  simp only [Matrix.matrixFrobNorm_sq, Real.norm_eq_abs, sq_abs, Matrix.splitQuatFrobNormSq_def,
    SplitQuaternion.euclidNormSq_def, rePart_apply, imIPart_apply, imJPart_apply, imKPart_apply,
    Finset.sum_add_distrib]

/-- Exact squared Frobenius norm scaling identity under the real representation:
`Matrix.matrixFrobNorm (realRep A) ^ 2 = 2 * Matrix.splitQuatFrobNormSq A`. -/
theorem matrixFrobNorm_sq_realRep (A : Matrix m n (SplitQuaternion ℝ)) :
    Matrix.matrixFrobNorm (realRep A) ^ 2 = 2 * Matrix.splitQuatFrobNormSq A := by
  rw [Matrix.matrixFrobNorm_sq, Matrix.splitQuatFrobNormSq_def, Finset.mul_sum]
  simp only [Real.norm_eq_abs, sq_abs, Fintype.sum_sum_type, realRep_apply_inl_inl,
    realRep_apply_inl_inr, realRep_apply_inr_inl, realRep_apply_inr_inr,
    SplitQuaternion.euclidNormSq_def, Finset.mul_sum]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- Exact Frobenius norm scaling identity under the real representation:
`Matrix.matrixFrobNorm (realRep A) = √2 * Matrix.splitQuatFrobNorm A`. -/
theorem matrixFrobNorm_realRep (A : Matrix m n (SplitQuaternion ℝ)) :
    Matrix.matrixFrobNorm (realRep A) = Real.sqrt 2 * Matrix.splitQuatFrobNorm A := by
  refine (sq_eq_sq₀ (Matrix.matrixFrobNorm_nonneg _)
    (mul_nonneg (Real.sqrt_nonneg _) (Matrix.splitQuatFrobNorm_nonneg _))).mp ?_
  rw [matrixFrobNorm_sq_realRep, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2),
    Matrix.splitQuatFrobNorm_sq]

/-- Exact Frobenius norm scaling identity for the inverse real representation:
`Matrix.splitQuatFrobNorm (realRepInv Y) = (√2)⁻¹ * Matrix.matrixFrobNorm Y`. -/
theorem splitQuatFrobNorm_realRepInv (Y : Matrix (m ⊕ m) (n ⊕ n) ℝ) :
    Matrix.splitQuatFrobNorm (realRepInv Y) = (Real.sqrt 2)⁻¹ * Matrix.matrixFrobNorm Y := by
  have h := matrixFrobNorm_realRep (realRepInv Y)
  rw [realRep_realRepInv] at h
  have hpos : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
  rw [h, ← mul_assoc, inv_mul_cancel₀ hpos, one_mul]

/-- Symmetry of the Euclidean Frobenius distance on split-quaternion matrices. -/
theorem splitQuatFrobNorm_sub_comm (A B : Matrix m n (SplitQuaternion ℝ)) :
    Matrix.splitQuatFrobNorm (A - B) = Matrix.splitQuatFrobNorm (B - A) := by
  rw [← Matrix.splitQuatFrobNorm_neg (A - B), neg_sub]

/-- The spectral norm `‖A‖_{σ,2} := ‖A^σ‖_2` of a split-quaternion matrix, defined via
`Matrix.l2OpNorm (realRep A)`. -/
noncomputable def sigmaNorm2 [DecidableEq n] (A : Matrix m n (SplitQuaternion ℝ)) : ℝ :=
  Matrix.l2OpNorm (realRep A)

/-- Definitional expansion of `sigmaNorm2`. -/
theorem sigmaNorm2_def [DecidableEq n] (A : Matrix m n (SplitQuaternion ℝ)) :
    sigmaNorm2 A = Matrix.l2OpNorm (realRep A) := by rfl

/-- Positivity characterization of `sigmaNorm2`. -/
theorem sigmaNorm2_pos_iff [DecidableEq n] {A : Matrix m n (SplitQuaternion ℝ)} :
    0 < sigmaNorm2 A ↔ A ≠ 0 := by
  rw [sigmaNorm2_def, lt_iff_le_and_ne, and_iff_right (Matrix.l2OpNorm_nonneg _), ne_comm,
    ne_eq, Matrix.l2OpNorm_eq_zero_iff, realRep_eq_zero_iff]

/-- The `σ`-rank `rank_σ(A) := rank(A^σ)` of a split-quaternion matrix, defined as the real matrix
rank of its real representation. -/
noncomputable def sigmaRank (A : Matrix m n (SplitQuaternion ℝ)) : ℕ :=
  (realRep A).rank

omit [Fintype m] in
/-- Definitional expansion of `sigmaRank`. -/
theorem sigmaRank_def (A : Matrix m n (SplitQuaternion ℝ)) :
    sigmaRank A = (realRep A).rank := by rfl

/-- `Matrix.conjITranspose` preserves `sigmaRank`. -/
@[simp] theorem sigmaRank_conjITranspose (A : Matrix m n (SplitQuaternion ℝ)) :
    sigmaRank A.conjITranspose = sigmaRank A := by
  rw [sigmaRank_def, sigmaRank_def, realRep_conjITranspose, Matrix.rank_transpose]

end NormsAndRank

end Papers.arxiv_2607_29270
