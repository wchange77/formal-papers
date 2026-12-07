module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiale Chen, Dingling Yao, Adeel Pervez, Dan
   Alistarh, Francesco Locatello, "Scalable Mechanistic Neural Networks for Differential
   Equations and Machine Learning", arXiv:2410.06074 (v1), https://arxiv.org/abs/2410.06074v1.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.BlockCholesky
public import PaperLib.NumericalAnalysis.LinearAlgebra.BlockTridiagonal.Sweeping
public import PaperLib.NumericalAnalysis.LinearAlgebra.BlockSplitting
public import Mathlib.LinearAlgebra.Matrix.PosDef

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Data.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import TauCeti.LinearAlgebra.Matrix.Block

/-!
# Block-Tridiagonal LDL-Cholesky Decomposition and Linear Solver (`arXiv:2410.06074v1`)

Formalization of the block-tridiagonal linear solver for Scalable Mechanistic Neural Networks
(S-MNN) on `Fin T × Fin d` (with `d = V * (R + 1)`), delegating core block-tridiagonal structures,
Schur-complement `PosDef` preservation, and block LDU factorizations to
`PaperLib.NumericalAnalysis.BlockTridiagonal.Sweeping`:

1. **Block-tridiagonal and factor matrices**: `blockTridiag`, `blockUnitLowerBidiag`, and
   `blockDiagMat`, with entrywise `@[simp]` APIs, `Matrix.IsBlockTridiagonal`, symmetry of
   `blockTridiag`, block matrix-vector products, and unit invertibility of `blockDiagMat` and
   `blockUnitLowerBidiag`.
2. **Inductive Schur complements and `PosDef` preservation**: `schurBlock` delegating to
   `Matrix.blockTridiagSchur` and `schurBlock_posDef` derived from
   `Matrix.posDef_blockTridiagSchur`.
3. **Blockwise LDL-Cholesky decomposition**: `decomposeCholeskyBlocks`, `decomposeRawLowerBlocks`,
   `decomposeLowerBlocks`, step agreement `decompose_alg3_step`, the factorization theorem
   `decompose_factorization` (`P * L * Lᵀ * Pᵀ = M` via
   `Matrix.blockTridiag_eq_mul_blockDiagonal'_mul`), and full specification `decompose_spec`.
4. **Forward/backward substitution and solver forward pass**: `forwardSubst`, `diagCholSolve`,
   `backwardSubst`, `substituteVec`, and `solverForwardPass`, proving `forwardSubst_spec`,
   `diagCholSolve_spec`, `backwardSubst_spec`, `substituteVec_spec`, `solverForwardPass_mulVec`,
   and `solverForwardPass_eq_inv_mulVec`.
5. **Non-vacuity sanity witness**: concrete `T = 2, d = 2` positive-definite block-tridiagonal
   system verifying `PosDef`, `P * L * Lᵀ * Pᵀ = M`, and `M *ᵥ solverForwardPass M_blk N_blk β = β`.

## Main declarations

* `blockTridiag`, `blockUnitLowerBidiag`, `blockDiagMat`, `blockTridiag_isBlockTridiagonal`,
  `isSymm_blockTridiag`, `blockTridiag_mulVec_apply`, `blockUnitLowerBidiag_mulVec_apply`,
  `transpose_blockUnitLowerBidiag_mulVec_apply`, `isUnit_blockDiagMat_of_forall`,
  `isUnit_blockUnitLowerBidiag`.
* `schurBlock`, `schurBlock_posDef`.
* `decomposeCholeskyBlocks`, `decomposeRawLowerBlocks`, `decomposeLowerBlocks`,
  `decompose_alg3_step`, `decompose_factorization`, `decompose_spec`.
* `forwardSubst`, `diagCholSolve`, `backwardSubst`, `substituteVec`, `solverForwardPass`,
  `forwardSubst_spec`, `diagCholSolve_spec`, `backwardSubst_spec`, `substituteVec_spec`,
  `solverForwardPass_mulVec`, `solverForwardPass_eq_inv_mulVec`.
* `blockTridiag_fin_two_witness`.

## Source correspondence

Corresponds to `arXiv:2410.06074v1` (`main.tex`), Section 3.2:
* `\label{eq:m_partition}`: `blockTridiag`, `blockTridiag_isBlockTridiagonal`.
* `\label{eq:l_partition}`: `blockUnitLowerBidiag`, `blockDiagMat`, `decompose_factorization`,
  `decompose_spec`.
* `\label{alg:decompose}` (Algorithm 3 `Decompose`): `schurBlock`, `schurBlock_posDef`,
  `decomposeCholeskyBlocks`, `decomposeRawLowerBlocks`, `decomposeLowerBlocks`,
  `decompose_alg3_step`.
* `\label{alg:substitute}` (Algorithm 4 `Substitute`): `forwardSubst`, `diagCholSolve`,
  `backwardSubst`, `substituteVec`, `forwardSubst_spec`, `diagCholSolve_spec`,
  `backwardSubst_spec`, `substituteVec_spec`.
* `\label{alg:solver_forward}` (Algorithm 1 `SolverForwardPass`): `solverForwardPass`,
  `solverForwardPass_mulVec`, `solverForwardPass_eq_inv_mulVec`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2410_06074

open Matrix
open scoped Matrix

/-! ### 1. Block-Tridiagonal, Unit Lower Bidiagonal, and Block-Diagonal Matrices -/

section BlockMatrices

/-- Symmetric block-tridiagonal matrix on `Fin T × Fin d` built from diagonal blocks `M_blk`
and subdiagonal blocks `N_blk` (with superdiagonal blocks `N_blkᵀ`), realized via
`Matrix.blockTridiag` from `PaperLib.NumericalAnalysis.BlockTridiagonal.Sweeping`. -/
def blockTridiag {T d : ℕ} {R : Type*} [Zero R]
    (M_blk : Fin T → Matrix (Fin d) (Fin d) R)
    (N_blk : Fin (T - 1) → Matrix (Fin d) (Fin d) R) :
    Matrix (Fin T × Fin d) (Fin T × Fin d) R :=
  match T with
  | 0 => 0
  | m + 1 =>
    (PaperLib.Matrix.blockTridiag M_blk N_blk (fun k ↦ (N_blk k)ᵀ)).submatrix
      (Equiv.sigmaEquivProd (Fin (m + 1)) (Fin d)).symm
      (Equiv.sigmaEquivProd (Fin (m + 1)) (Fin d)).symm

/-- Entrywise evaluation of `blockTridiag`. -/
theorem blockTridiag_apply {T d : ℕ} {R : Type*} [Zero R]
    (M_blk : Fin T → Matrix (Fin d) (Fin d) R)
    (N_blk : Fin (T - 1) → Matrix (Fin d) (Fin d) R)
    (i : Fin T) (a : Fin d) (j : Fin T) (b : Fin d) :
    blockTridiag M_blk N_blk (i, a) (j, b) =
      if i = j then M_blk i a b
      else if h₁ : i.1 = j.1 + 1 then N_blk ⟨j.1, by omega⟩ a b
      else if h₂ : j.1 = i.1 + 1 then N_blk ⟨i.1, by omega⟩ b a
      else 0 := by
  rcases T with _ | m
  · exact Fin.elim0 i
  · change PaperLib.Matrix.blockTridiag M_blk N_blk (fun k ↦ (N_blk k)ᵀ) ⟨i, a⟩ ⟨j, b⟩ = _
    by_cases hij : i = j
    · subst hij
      simp [PaperLib.Matrix.blockTridiag_apply_same]
    · by_cases h₁ : i.1 = j.1 + 1
      · let k : Fin m := ⟨j.1, by omega⟩
        have hi : i = k.succ := Fin.ext h₁
        have hj : j = k.castSucc := Fin.ext rfl
        conv_lhs => rw [hi, hj, PaperLib.Matrix.blockTridiag_apply_succ_castSucc]
        simp [hij, h₁]; rfl
      · by_cases h₂ : j.1 = i.1 + 1
        · let k : Fin m := ⟨i.1, by omega⟩
          have hj : j = k.succ := Fin.ext h₂
          have hi : i = k.castSucc := Fin.ext rfl
          conv_lhs => rw [hi, hj, PaperLib.Matrix.blockTridiag_apply_castSucc_succ]
          simp [hij, h₂]
          split_ifs
          · omega
          · rfl
        · rw [PaperLib.Matrix.blockTridiag_apply_eq_zero _ _ _ hij
            (fun h ↦ h₁ h.symm) (fun h ↦ h₂ h.symm)]
          simp [hij, h₁, h₂]

/-- Definitional formula for `blockTridiag`. -/
theorem blockTridiag_def {T d : ℕ} {R : Type*} [Zero R]
    (M_blk : Fin T → Matrix (Fin d) (Fin d) R)
    (N_blk : Fin (T - 1) → Matrix (Fin d) (Fin d) R) :
    blockTridiag M_blk N_blk =
      Matrix.of fun (i, a) (j, b) ↦
        if i = j then M_blk i a b
        else if h₁ : i.1 = j.1 + 1 then N_blk ⟨j.1, by omega⟩ a b
        else if h₂ : j.1 = i.1 + 1 then N_blk ⟨i.1, by omega⟩ b a
        else 0 := by
  ext ⟨i, a⟩ ⟨j, b⟩
  exact blockTridiag_apply M_blk N_blk i a j b

@[simp]
theorem blockTridiag_apply_diag {T d : ℕ} {R : Type*} [Zero R]
    (M_blk : Fin T → Matrix (Fin d) (Fin d) R)
    (N_blk : Fin (T - 1) → Matrix (Fin d) (Fin d) R)
    (i : Fin T) (a b : Fin d) :
    blockTridiag M_blk N_blk (i, a) (i, b) = M_blk i a b := by
  simp [blockTridiag_apply]

@[simp]
theorem blockTridiag_apply_sub {T d : ℕ} {R : Type*} [Zero R]
    (M_blk : Fin T → Matrix (Fin d) (Fin d) R)
    (N_blk : Fin (T - 1) → Matrix (Fin d) (Fin d) R)
    {i j : Fin T} (h : i.1 = j.1 + 1) (a b : Fin d) :
    blockTridiag M_blk N_blk (i, a) (j, b) = N_blk ⟨j.1, by omega⟩ a b := by
  have hne : i ≠ j := fun c ↦ by subst c; omega
  simp [blockTridiag_apply, hne, h]

@[simp]
theorem blockTridiag_apply_sup {T d : ℕ} {R : Type*} [Zero R]
    (M_blk : Fin T → Matrix (Fin d) (Fin d) R)
    (N_blk : Fin (T - 1) → Matrix (Fin d) (Fin d) R)
    {i j : Fin T} (h : j.1 = i.1 + 1) (a b : Fin d) :
    blockTridiag M_blk N_blk (i, a) (j, b) = N_blk ⟨i.1, by omega⟩ b a := by
  have hne : i ≠ j := fun c ↦ by subst c; omega
  simp only [blockTridiag_apply, hne, ↓reduceIte]
  split_ifs with h₁
  · omega
  · rfl

@[simp]
theorem blockTridiag_apply_zero {T d : ℕ} {R : Type*} [Zero R]
    (M_blk : Fin T → Matrix (Fin d) (Fin d) R)
    (N_blk : Fin (T - 1) → Matrix (Fin d) (Fin d) R)
    {i j : Fin T} (hne : i ≠ j) (h₁ : i.1 ≠ j.1 + 1) (h₂ : j.1 ≠ i.1 + 1) (a b : Fin d) :
    blockTridiag M_blk N_blk (i, a) (j, b) = 0 := by
  simp [blockTridiag_apply, hne, h₁, h₂]

/-- `blockTridiag M_blk N_blk` satisfies `Matrix.IsBlockTridiagonal` (from
`PaperLib.NumericalAnalysis.LinearAlgebra.BlockSplitting`) after sigma reindexing. -/
theorem blockTridiag_isBlockTridiagonal {T d : ℕ} {R : Type*} [Zero R]
    (M_blk : Fin T → Matrix (Fin d) (Fin d) R)
    (N_blk : Fin (T - 1) → Matrix (Fin d) (Fin d) R) :
    ((blockTridiag M_blk N_blk).submatrix
      (Equiv.sigmaEquivProd (Fin T) (Fin d))
      (Equiv.sigmaEquivProd (Fin T) (Fin d))).IsBlockTridiagonal Fin.val := by
  intro p q i j hd
  rw [submatrix_apply]
  have hne : p ≠ q := fun h ↦ by subst h; simp at hd
  have h1 : p.1 ≠ q.1 + 1 := fun h ↦ by
    rw [Nat.dist_eq_max_sub_min] at hd; omega
  have h2 : q.1 ≠ p.1 + 1 := fun h ↦ by
    rw [Nat.dist_eq_max_sub_min] at hd; omega
  exact blockTridiag_apply_zero M_blk N_blk hne h1 h2 i j

/-- `blockTridiag M_blk N_blk` is symmetric whenever every diagonal block `M_blk t` is symmetric.
-/
theorem isSymm_blockTridiag {T d : ℕ} {R : Type*} [Zero R]
    {M_blk : Fin T → Matrix (Fin d) (Fin d) R}
    (hM : ∀ t, (M_blk t).IsSymm)
    (N_blk : Fin (T - 1) → Matrix (Fin d) (Fin d) R) :
    (blockTridiag M_blk N_blk).IsSymm := by
  rcases T with _ | m
  · ext ⟨i, _⟩; exact Fin.elim0 i
  · have hsymm : (PaperLib.Matrix.blockTridiag M_blk N_blk (fun k ↦ (N_blk k)ᵀ)).IsSymm :=
      PaperLib.Matrix.isSymm_blockTridiag_iff.mpr ⟨hM, fun _ ↦ rfl⟩
    rw [blockTridiag, Matrix.IsSymm, Matrix.transpose_submatrix, hsymm.eq]

/-- Block unit lower bidiagonal matrix on `Fin T × Fin d` with identity diagonal blocks and
subdiagonal blocks `P_blk`, realized via `Matrix.blockTridiag`. -/
def blockUnitLowerBidiag {T d : ℕ} {R : Type*} [Zero R] [One R]
    (P_blk : Fin (T - 1) → Matrix (Fin d) (Fin d) R) :
    Matrix (Fin T × Fin d) (Fin T × Fin d) R :=
  match T with
  | 0 => 0
  | m + 1 =>
    (PaperLib.Matrix.blockTridiag (fun _ ↦ (1 : Matrix (Fin d) (Fin d) R)) P_blk
      (fun _ ↦ 0)).submatrix
      (Equiv.sigmaEquivProd (Fin (m + 1)) (Fin d)).symm
      (Equiv.sigmaEquivProd (Fin (m + 1)) (Fin d)).symm

/-- Entrywise evaluation of `blockUnitLowerBidiag`. -/
theorem blockUnitLowerBidiag_apply {T d : ℕ} {R : Type*} [Zero R] [One R]
    (P_blk : Fin (T - 1) → Matrix (Fin d) (Fin d) R)
    (i : Fin T) (a : Fin d) (j : Fin T) (b : Fin d) :
    blockUnitLowerBidiag P_blk (i, a) (j, b) =
      if i = j then (1 : Matrix (Fin d) (Fin d) R) a b
      else if h : i.1 = j.1 + 1 then P_blk ⟨j.1, by omega⟩ a b
      else 0 := by
  rcases T with _ | m
  · exact Fin.elim0 i
  · change PaperLib.Matrix.blockTridiag (fun _ ↦ (1 : Matrix (Fin d) (Fin d) R)) P_blk
      (fun _ ↦ 0) ⟨i, a⟩ ⟨j, b⟩ = _
    by_cases hij : i = j
    · subst hij
      simp [PaperLib.Matrix.blockTridiag_apply_same]
    · by_cases h₁ : i.1 = j.1 + 1
      · let k : Fin m := ⟨j.1, by omega⟩
        have hi : i = k.succ := Fin.ext h₁
        have hj : j = k.castSucc := Fin.ext rfl
        conv_lhs => rw [hi, hj, PaperLib.Matrix.blockTridiag_apply_succ_castSucc]
        simp [hij, h₁]; rfl
      · by_cases h₂ : j.1 = i.1 + 1
        · let k : Fin m := ⟨i.1, by omega⟩
          have hj : j = k.succ := Fin.ext h₂
          have hi : i = k.castSucc := Fin.ext rfl
          conv_lhs => rw [hi, hj, PaperLib.Matrix.blockTridiag_apply_castSucc_succ]
          simp [hij, h₁]
        · rw [PaperLib.Matrix.blockTridiag_apply_eq_zero _ _ _ hij
            (fun h ↦ h₁ h.symm) (fun h ↦ h₂ h.symm)]
          simp [hij, h₁]

/-- Definitional formula for `blockUnitLowerBidiag`. -/
theorem blockUnitLowerBidiag_def {T d : ℕ} {R : Type*} [Zero R] [One R]
    (P_blk : Fin (T - 1) → Matrix (Fin d) (Fin d) R) :
    blockUnitLowerBidiag P_blk =
      Matrix.of fun (i, a) (j, b) ↦
        if i = j then (1 : Matrix (Fin d) (Fin d) R) a b
        else if h : i.1 = j.1 + 1 then P_blk ⟨j.1, by omega⟩ a b
        else 0 := by
  ext ⟨i, a⟩ ⟨j, b⟩
  exact blockUnitLowerBidiag_apply P_blk i a j b

@[simp]
theorem blockUnitLowerBidiag_apply_diag {T d : ℕ} {R : Type*} [Zero R] [One R]
    (P_blk : Fin (T - 1) → Matrix (Fin d) (Fin d) R)
    (i : Fin T) (a b : Fin d) :
    blockUnitLowerBidiag P_blk (i, a) (i, b) = (1 : Matrix (Fin d) (Fin d) R) a b := by
  simp [blockUnitLowerBidiag_apply]

@[simp]
theorem blockUnitLowerBidiag_apply_sub {T d : ℕ} {R : Type*} [Zero R] [One R]
    (P_blk : Fin (T - 1) → Matrix (Fin d) (Fin d) R)
    {i j : Fin T} (h : i.1 = j.1 + 1) (a b : Fin d) :
    blockUnitLowerBidiag P_blk (i, a) (j, b) = P_blk ⟨j.1, by omega⟩ a b := by
  have hne : i ≠ j := fun c ↦ by subst c; omega
  simp [blockUnitLowerBidiag_apply, hne, h]

@[simp]
theorem blockUnitLowerBidiag_apply_zero {T d : ℕ} {R : Type*} [Zero R] [One R]
    (P_blk : Fin (T - 1) → Matrix (Fin d) (Fin d) R)
    {i j : Fin T} (hne : i ≠ j) (h : i.1 ≠ j.1 + 1) (a b : Fin d) :
    blockUnitLowerBidiag P_blk (i, a) (j, b) = 0 := by
  simp [blockUnitLowerBidiag_apply, hne, h]

/-- Block diagonal matrix on `Fin T × Fin d` with diagonal blocks `L_blk`, defined via
`Matrix.blockDiagonal'` from `TauCeti.LinearAlgebra.Matrix.Block`. -/
def blockDiagMat {T d : ℕ} {R : Type*} [Zero R]
    (L_blk : Fin T → Matrix (Fin d) (Fin d) R) :
    Matrix (Fin T × Fin d) (Fin T × Fin d) R :=
  (Matrix.blockDiagonal' L_blk).submatrix
    (Equiv.sigmaEquivProd (Fin T) (Fin d)).symm
    (Equiv.sigmaEquivProd (Fin T) (Fin d)).symm

/-- Entrywise evaluation of `blockDiagMat`. -/
theorem blockDiagMat_apply {T d : ℕ} {R : Type*} [Zero R]
    (L_blk : Fin T → Matrix (Fin d) (Fin d) R)
    (i : Fin T) (a : Fin d) (j : Fin T) (b : Fin d) :
    blockDiagMat L_blk (i, a) (j, b) = if i = j then L_blk i a b else 0 := by
  change Matrix.blockDiagonal' L_blk ⟨i, a⟩ ⟨j, b⟩ = _
  rw [Matrix.blockDiagonal'_apply]
  by_cases hij : i = j
  · subst hij; simp
  · simp [hij]

/-- Definitional formula for `blockDiagMat`. -/
theorem blockDiagMat_def {T d : ℕ} {R : Type*} [Zero R]
    (L_blk : Fin T → Matrix (Fin d) (Fin d) R) :
    blockDiagMat L_blk = Matrix.of fun (i, a) (j, b) ↦ if i = j then L_blk i a b else 0 := by
  ext ⟨i, a⟩ ⟨j, b⟩
  exact blockDiagMat_apply L_blk i a j b

@[simp]
theorem blockDiagMat_apply_diag {T d : ℕ} {R : Type*} [Zero R]
    (L_blk : Fin T → Matrix (Fin d) (Fin d) R) (i : Fin T) (a b : Fin d) :
    blockDiagMat L_blk (i, a) (i, b) = L_blk i a b := by
  simp [blockDiagMat_apply]

@[simp]
theorem blockDiagMat_apply_ne {T d : ℕ} {R : Type*} [Zero R]
    (L_blk : Fin T → Matrix (Fin d) (Fin d) R) {i j : Fin T} (hne : i ≠ j) (a b : Fin d) :
    blockDiagMat L_blk (i, a) (j, b) = 0 := by
  simp [blockDiagMat_apply, hne]

/-- Reindexing `Matrix.blockDiagonal L_blk` via `Equiv.prodComm` recovers `blockDiagMat L_blk`. -/
theorem blockDiagMat_eq_reindex_blockDiagonal {T d : ℕ} {R : Type*} [Zero R]
    (L_blk : Fin T → Matrix (Fin d) (Fin d) R) :
    blockDiagMat L_blk =
      (Matrix.blockDiagonal L_blk).reindex
        (Equiv.prodComm (Fin d) (Fin T)) (Equiv.prodComm (Fin d) (Fin T)) := by
  ext ⟨i, a⟩ ⟨j, b⟩
  rw [blockDiagMat_apply, reindex_apply, submatrix_apply]
  change (if i = j then L_blk i a b else 0) = Matrix.blockDiagonal L_blk (a, i) (b, j)
  rw [Matrix.blockDiagonal_apply]

/-- Transpose of `blockDiagMat` transposes each diagonal block. -/
theorem blockDiagMat_transpose {T d : ℕ} {R : Type*} [Zero R]
    (L_blk : Fin T → Matrix (Fin d) (Fin d) R) :
    (blockDiagMat L_blk)ᵀ = blockDiagMat fun t ↦ (L_blk t)ᵀ := by
  rw [blockDiagMat, blockDiagMat, Matrix.transpose_submatrix, Matrix.blockDiagonal'_transpose]

/-- Product of two `blockDiagMat` matrices multiplies blocks entrywise. -/
theorem blockDiagMat_mul {T d : ℕ} {R : Type*} [NonUnitalNonAssocSemiring R]
    (L_blk K_blk : Fin T → Matrix (Fin d) (Fin d) R) :
    blockDiagMat L_blk * blockDiagMat K_blk = blockDiagMat fun t ↦ L_blk t * K_blk t := by
  rw [blockDiagMat, blockDiagMat, blockDiagMat,
    Matrix.submatrix_mul_equiv _ _ _ (Equiv.sigmaEquivProd (Fin T) (Fin d)).symm,
    Matrix.blockDiagonal'_mul]

/-- `blockDiagMat` of identity blocks is the identity matrix. -/
theorem blockDiagMat_one {T d : ℕ} {R : Type*} [Zero R] [One R] :
    blockDiagMat (fun _ : Fin T ↦ (1 : Matrix (Fin d) (Fin d) R)) = 1 := by
  ext ⟨i, a⟩ ⟨j, b⟩
  rw [blockDiagMat_apply]
  by_cases hij : i = j <;> simp [Matrix.one_apply, hij]

/-- Every block of `L_blk` being a unit implies `blockDiagMat L_blk` is a unit. -/
theorem isUnit_blockDiagMat_of_forall {T d : ℕ} {R : Type*} [CommRing R]
    {L_blk : Fin T → Matrix (Fin d) (Fin d) R} (hL : ∀ t, IsUnit (L_blk t)) :
    IsUnit (blockDiagMat L_blk) := by
  have hmul : blockDiagMat L_blk * blockDiagMat (fun t ↦ (L_blk t)⁻¹) = 1 := by
    rw [blockDiagMat_mul]
    have hfun : (fun t ↦ L_blk t * (L_blk t)⁻¹) = fun _ ↦ (1 : Matrix (Fin d) (Fin d) R) := by
      funext t
      exact Matrix.mul_nonsing_inv (L_blk t) ((Matrix.isUnit_iff_isUnit_det _).mp (hL t))
    rw [hfun, blockDiagMat_one]
  exact (Matrix.isUnit_iff_isUnit_det _).mpr (Matrix.isUnit_det_of_right_inverse hmul)

/-- Entrywise action of `blockDiagMat L_blk` on a block vector. -/
theorem blockDiagMat_mulVec_apply {T d : ℕ} {R : Type*} [NonUnitalNonAssocSemiring R]
    (L_blk : Fin T → Matrix (Fin d) (Fin d) R) (x : Fin T × Fin d → R)
    (i : Fin T) (a : Fin d) :
    (blockDiagMat L_blk *ᵥ x) (i, a) = (L_blk i *ᵥ fun b ↦ x (i, b)) a := by
  rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Finset.sum_eq_single i]
  · simp [Matrix.mulVec, dotProduct]
  · intro j _ hj
    simp [blockDiagMat_apply_ne L_blk hj.symm]
  · intro hi
    exact False.elim (hi (Finset.mem_univ i))

private lemma sum_pred_ite {T : ℕ} {R : Type*} [AddCommMonoid R]
    (i : Fin T) (f : ∀ j : Fin T, i.1 = j.1 + 1 → R) :
    (∑ j : Fin T, if h : i.1 = j.1 + 1 then f j h else 0) =
      if h0 : 0 < i.1 then f ⟨i.1 - 1, by omega⟩ (by simp; omega) else 0 := by
  split_ifs with h0
  · rw [Finset.sum_eq_single ⟨i.1 - 1, by omega⟩]
    · split_ifs with h
      · rfl
      · exact absurd (by simp; omega) h
    · intro j _ hj
      split_ifs with h
      · exact absurd (Fin.ext (by simp; omega)) hj
      · rfl
    · intro hmem; exact False.elim (hmem (Finset.mem_univ _))
  · refine Finset.sum_eq_zero fun j _ ↦ ?_
    split_ifs with h
    · omega
    · rfl

private lemma sum_succ_ite {T : ℕ} {R : Type*} [AddCommMonoid R]
    (i : Fin T) (f : ∀ j : Fin T, j.1 = i.1 + 1 → R) :
    (∑ j : Fin T, if h : j.1 = i.1 + 1 then f j h else 0) =
      if hT : i.1 + 1 < T then f ⟨i.1 + 1, hT⟩ rfl else 0 := by
  split_ifs with hT
  · rw [Finset.sum_eq_single ⟨i.1 + 1, hT⟩]
    · split_ifs with h
      · rfl
      · exact absurd rfl h
    · intro j _ hj
      split_ifs with h
      · exact absurd (Fin.ext h) hj
      · rfl
    · intro hmem; exact False.elim (hmem (Finset.mem_univ _))
  · refine Finset.sum_eq_zero fun j _ ↦ ?_
    split_ifs with h
    · exact absurd (h ▸ j.2) hT
    · rfl

/-- Entrywise action of `blockTridiag M_blk N_blk` on a block vector. -/
theorem blockTridiag_mulVec_apply {T d : ℕ} {R : Type*} [Semiring R]
    (M_blk : Fin T → Matrix (Fin d) (Fin d) R)
    (N_blk : Fin (T - 1) → Matrix (Fin d) (Fin d) R)
    (x : Fin T × Fin d → R) (i : Fin T) (a : Fin d) :
    (blockTridiag M_blk N_blk *ᵥ x) (i, a) =
      (if h0 : 0 < i.1 then
        N_blk ⟨i.1 - 1, by omega⟩ *ᵥ fun b ↦ x (⟨i.1 - 1, by omega⟩, b)
      else 0) a +
      (M_blk i *ᵥ fun b ↦ x (i, b)) a +
      (if hT : i.1 + 1 < T then
        (N_blk ⟨i.1, by omega⟩)ᵀ *ᵥ fun b ↦ x (⟨i.1 + 1, by omega⟩, b)
      else 0) a := by
  rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
  have houter : ∀ j : Fin T,
      (∑ b : Fin d, blockTridiag M_blk N_blk (i, a) (j, b) * x (j, b)) =
        (if j = i then (M_blk i *ᵥ fun b ↦ x (i, b)) a else 0) +
        (if h₁ : i.1 = j.1 + 1 then (N_blk ⟨j.1, by omega⟩ *ᵥ fun b ↦ x (j, b)) a else 0) +
        (if h₂ : j.1 = i.1 + 1 then
          ((N_blk ⟨i.1, by omega⟩)ᵀ *ᵥ fun b ↦ x (j, b)) a else 0) := by
    intro j
    by_cases hij : j = i
    · subst hij
      simp [Matrix.mulVec, dotProduct]
    · by_cases h₁ : i.1 = j.1 + 1
      · simp [hij, h₁, blockTridiag_apply_sub M_blk N_blk h₁, Matrix.mulVec, dotProduct]
        split_ifs with h₂
        · omega
        · simp
      · by_cases h₂ : j.1 = i.1 + 1
        · simp [hij, h₂, blockTridiag_apply_sup M_blk N_blk h₂, Matrix.mulVec, dotProduct]
          split_ifs with h₁'
          · omega
          · simp
        · simp [hij, h₁, h₂, blockTridiag_apply_zero M_blk N_blk (Ne.symm hij) h₁ h₂]
  simp_rw [houter, Finset.sum_add_distrib]
  have s1 : (∑ j : Fin T, if j = i then (M_blk i *ᵥ fun b ↦ x (i, b)) a else 0) =
      (M_blk i *ᵥ fun b ↦ x (i, b)) a := by simp
  have s2 := sum_pred_ite i fun j _ ↦ (N_blk ⟨j.1, by omega⟩ *ᵥ fun b ↦ x (j, b)) a
  have s3 := sum_succ_ite i fun j _ ↦ ((N_blk ⟨i.1, by omega⟩)ᵀ *ᵥ fun b ↦ x (j, b)) a
  rw [s1, s2, s3]
  have s2' :
      (if h0 : 0 < i.1 then
        (N_blk ⟨i.1 - 1, by omega⟩ *ᵥ fun b ↦ x (⟨i.1 - 1, by omega⟩, b)) a else 0) =
      (if h0 : 0 < i.1 then
        N_blk ⟨i.1 - 1, by omega⟩ *ᵥ fun b ↦ x (⟨i.1 - 1, by omega⟩, b) else 0) a := by
    by_cases h0 : 0 < i.1 <;> simp [h0]
  have s3' :
      (if hT : i.1 + 1 < T then
        ((N_blk ⟨i.1, by omega⟩)ᵀ *ᵥ fun b ↦ x (⟨i.1 + 1, hT⟩, b)) a else 0) =
      (if hT : i.1 + 1 < T then
        (N_blk ⟨i.1, by omega⟩)ᵀ *ᵥ fun b ↦ x (⟨i.1 + 1, by omega⟩, b) else 0) a := by
    by_cases hT : i.1 + 1 < T <;> simp [hT]
  rw [s2', s3', add_comm ((M_blk i *ᵥ _) a)]

/-- Entrywise action of `blockUnitLowerBidiag P_blk` on a block vector. -/
theorem blockUnitLowerBidiag_mulVec_apply {T d : ℕ} {R : Type*} [Semiring R]
    (P_blk : Fin (T - 1) → Matrix (Fin d) (Fin d) R)
    (x : Fin T × Fin d → R) (i : Fin T) (a : Fin d) :
    (blockUnitLowerBidiag P_blk *ᵥ x) (i, a) =
      x (i, a) +
        (if h0 : 0 < i.1 then
          (P_blk ⟨i.1 - 1, by omega⟩ *ᵥ fun b ↦ x (⟨i.1 - 1, by omega⟩, b)) a
        else 0) := by
  rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
  have houter : ∀ j : Fin T,
      (∑ b : Fin d, blockUnitLowerBidiag P_blk (i, a) (j, b) * x (j, b)) =
        (if j = i then x (i, a) else 0) +
        (if h₁ : i.1 = j.1 + 1 then (P_blk ⟨j.1, by omega⟩ *ᵥ fun b ↦ x (j, b)) a else 0) := by
    intro j
    by_cases hij : j = i
    · subst hij
      simp [Matrix.one_apply, ite_mul]
    · by_cases h₁ : i.1 = j.1 + 1
      · simp [hij, h₁, blockUnitLowerBidiag_apply_sub P_blk h₁, Matrix.mulVec, dotProduct]
      · simp [hij, h₁, blockUnitLowerBidiag_apply_zero P_blk (Ne.symm hij) h₁]
  simp_rw [houter, Finset.sum_add_distrib]
  have s1 : (∑ j : Fin T, if j = i then x (i, a) else 0) = x (i, a) := by simp
  have s2 := sum_pred_ite i fun j _ ↦ (P_blk ⟨j.1, by omega⟩ *ᵥ fun b ↦ x (j, b)) a
  rw [s1, s2]

/-- Entrywise action of `(blockUnitLowerBidiag P_blk)ᵀ` on a block vector. -/
theorem transpose_blockUnitLowerBidiag_mulVec_apply {T d : ℕ} {R : Type*} [Semiring R]
    (P_blk : Fin (T - 1) → Matrix (Fin d) (Fin d) R)
    (x : Fin T × Fin d → R) (i : Fin T) (a : Fin d) :
    ((blockUnitLowerBidiag P_blk)ᵀ *ᵥ x) (i, a) =
      x (i, a) +
        (if hT : i.1 + 1 < T then
          ((P_blk ⟨i.1, by omega⟩)ᵀ *ᵥ fun b ↦ x (⟨i.1 + 1, hT⟩, b)) a
        else 0) := by
  rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
  have houter : ∀ j : Fin T,
      (∑ b : Fin d, (blockUnitLowerBidiag P_blk)ᵀ (i, a) (j, b) * x (j, b)) =
        (if j = i then x (i, a) else 0) +
        (if h₁ : j.1 = i.1 + 1 then ((P_blk ⟨i.1, by omega⟩)ᵀ *ᵥ fun b ↦ x (j, b)) a else 0) := by
    intro j
    by_cases hij : j = i
    · subst hij
      simp [transpose_apply, Matrix.one_apply, ite_mul]
    · by_cases h₁ : j.1 = i.1 + 1
      · simp [hij, h₁, transpose_apply, blockUnitLowerBidiag_apply_sub P_blk h₁,
          Matrix.mulVec, dotProduct]
      · simp [hij, h₁, transpose_apply, blockUnitLowerBidiag_apply_zero P_blk hij h₁]
  simp_rw [houter, Finset.sum_add_distrib]
  have s1 : (∑ j : Fin T, if j = i then x (i, a) else 0) = x (i, a) := by simp
  have s2 := sum_succ_ite i fun j _ ↦ ((P_blk ⟨i.1, by omega⟩)ᵀ *ᵥ fun b ↦ x (j, b)) a
  rw [s1, s2]

end BlockMatrices

/-! ### 2. Inductive Schur Complements and Block-Tridiagonal `PosDef` Preservation -/

section SchurComplements

/-- Inductive Schur-complement sequence `S_0 = M_blk 0`,
`S_{t+1} = M_blk (t+1) - N_blk t * S_t⁻¹ * (N_blk t)ᵀ` along the block-tridiagonal chain,
delegating directly to `Matrix.blockTridiagSchur`. -/
noncomputable def schurBlock {T d : ℕ}
    (M_blk : Fin T → Matrix (Fin d) (Fin d) ℝ)
    (N_blk : Fin (T - 1) → Matrix (Fin d) (Fin d) ℝ) :
    ∀ t : ℕ, t < T → Matrix (Fin d) (Fin d) ℝ :=
  match T with
  | 0 => fun _ ht ↦ absurd ht (Nat.not_lt_zero _)
  | _ + 1 => fun t ht ↦
      PaperLib.Matrix.blockTridiagSchur M_blk N_blk (fun k ↦ (N_blk k)ᵀ) ⟨t, ht⟩

@[simp]
theorem schurBlock_zero {T d : ℕ}
    (M_blk : Fin T → Matrix (Fin d) (Fin d) ℝ)
    (N_blk : Fin (T - 1) → Matrix (Fin d) (Fin d) ℝ) (h0 : 0 < T) :
    schurBlock M_blk N_blk 0 h0 = M_blk ⟨0, h0⟩ := by
  rcases T with _ | m
  · omega
  · exact PaperLib.Matrix.blockTridiagSchur_zero M_blk N_blk (fun k ↦ (N_blk k)ᵀ)

@[simp]
theorem schurBlock_succ {T d : ℕ}
    (M_blk : Fin T → Matrix (Fin d) (Fin d) ℝ)
    (N_blk : Fin (T - 1) → Matrix (Fin d) (Fin d) ℝ) (t : ℕ) (ht : t + 1 < T) :
    schurBlock M_blk N_blk (t + 1) ht =
      M_blk ⟨t + 1, ht⟩ -
        N_blk ⟨t, by omega⟩ * (schurBlock M_blk N_blk t (by omega))⁻¹ *
          (N_blk ⟨t, by omega⟩)ᵀ := by
  rcases T with _ | m
  · omega
  · let k : Fin m := ⟨t, Nat.succ_lt_succ_iff.mp ht⟩
    have hsucc :
        PaperLib.Matrix.blockTridiagSchur M_blk N_blk (fun j ↦ (N_blk j)ᵀ) k.succ =
          M_blk k.succ -
            N_blk k *
              (PaperLib.Matrix.blockTridiagSchur M_blk N_blk
                (fun j ↦ (N_blk j)ᵀ) k.castSucc)⁻¹ *
              (N_blk k)ᵀ :=
      PaperLib.Matrix.blockTridiagSchur_succ M_blk N_blk (fun j ↦ (N_blk j)ᵀ) k
    exact hsucc

/-- Proof irrelevance for the index bound argument of `schurBlock`. -/
theorem schurBlock_proof_irrel {T d : ℕ}
    (M_blk : Fin T → Matrix (Fin d) (Fin d) ℝ)
    (N_blk : Fin (T - 1) → Matrix (Fin d) (Fin d) ℝ)
    {t : ℕ} (ht₁ ht₂ : t < T) :
    schurBlock M_blk N_blk t ht₁ = schurBlock M_blk N_blk t ht₂ := by
  rfl

/-- Every inductive Schur complement `schurBlock M_blk N_blk t ht` of a positive-definite
block-tridiagonal matrix `blockTridiag M_blk N_blk` is positive definite (by
`Matrix.posDef_blockTridiagSchur`). -/
theorem schurBlock_posDef {T d : ℕ}
    (M_blk : Fin T → Matrix (Fin d) (Fin d) ℝ)
    (N_blk : Fin (T - 1) → Matrix (Fin d) (Fin d) ℝ)
    (hM : (blockTridiag M_blk N_blk).PosDef)
    (t : ℕ) (ht : t < T) :
    (schurBlock M_blk N_blk t ht).PosDef := by
  rcases T with _ | m
  · omega
  · have hM_sigma :
        (PaperLib.Matrix.blockTridiag M_blk N_blk (fun k ↦ (N_blk k)ᵀ)).PosDef := by
      have hre : ((blockTridiag M_blk N_blk).submatrix
          (Equiv.sigmaEquivProd (Fin (m + 1)) (Fin d))
          (Equiv.sigmaEquivProd (Fin (m + 1)) (Fin d))) =
          PaperLib.Matrix.blockTridiag M_blk N_blk (fun k ↦ (N_blk k)ᵀ) := by
        ext ⟨i, a⟩ ⟨j, b⟩; rfl
      rw [← hre]
      exact hM.submatrix (Equiv.sigmaEquivProd (Fin (m + 1)) (Fin d)).injective
    exact PaperLib.Matrix.posDef_blockTridiagSchur hM_sigma ⟨t, ht⟩

end SchurComplements

/-! ### 3. Blockwise LDL-Cholesky Decomposition -/

section Decompose

private noncomputable def cholOrZero {d : ℕ} (S : Matrix (Fin d) (Fin d) ℝ) :
    Matrix (Fin d) (Fin d) ℝ :=
  let _ := Classical.propDecidable S.PosDef
  if hS : S.PosDef then
    (TauCeti.cholesky ⟨⟨S, isHermitian_iff_isSelfAdjoint.mp hS.isHermitian⟩, hS⟩).1
  else 0

/-- Cholesky factors `L_t` of the inductive Schur complements `S_t`. -/
noncomputable def decomposeCholeskyBlocks {T d : ℕ}
    (M_blk : Fin T → Matrix (Fin d) (Fin d) ℝ)
    (N_blk : Fin (T - 1) → Matrix (Fin d) (Fin d) ℝ)
    (t : Fin T) : Matrix (Fin d) (Fin d) ℝ :=
  cholOrZero (schurBlock M_blk N_blk t.1 t.2)

/-- Definitional formula for `decomposeCholeskyBlocks` when `S_t` is positive definite. -/
theorem decomposeCholeskyBlocks_eq_cholesky {T d : ℕ}
    (M_blk : Fin T → Matrix (Fin d) (Fin d) ℝ)
    (N_blk : Fin (T - 1) → Matrix (Fin d) (Fin d) ℝ)
    (t : Fin T) (hS : (schurBlock M_blk N_blk t.1 t.2).PosDef) :
    decomposeCholeskyBlocks M_blk N_blk t =
      (TauCeti.cholesky
        ⟨⟨schurBlock M_blk N_blk t.1 t.2,
          isHermitian_iff_isSelfAdjoint.mp hS.isHermitian⟩, hS⟩).1 := by
  simp only [decomposeCholeskyBlocks, cholOrZero, hS, ↓reduceDIte]

/-- Intermediate off-diagonal blocks `P_raw_t = N_blk t * (L_t⁻¹)ᵀ` in the blockwise Cholesky
pass. -/
noncomputable def decomposeRawLowerBlocks {T d : ℕ}
    (M_blk : Fin T → Matrix (Fin d) (Fin d) ℝ)
    (N_blk : Fin (T - 1) → Matrix (Fin d) (Fin d) ℝ)
    (t : Fin (T - 1)) : Matrix (Fin d) (Fin d) ℝ :=
  N_blk t * ((decomposeCholeskyBlocks M_blk N_blk ⟨t.1, by omega⟩)⁻¹)ᵀ

/-- Definitional formula for `decomposeRawLowerBlocks`. -/
theorem decomposeRawLowerBlocks_def {T d : ℕ}
    (M_blk : Fin T → Matrix (Fin d) (Fin d) ℝ)
    (N_blk : Fin (T - 1) → Matrix (Fin d) (Fin d) ℝ) (t : Fin (T - 1)) :
    decomposeRawLowerBlocks M_blk N_blk t =
      N_blk t * ((decomposeCholeskyBlocks M_blk N_blk ⟨t.1, by omega⟩)⁻¹)ᵀ := by
  rfl

/-- Unit-lower-bidiagonal subdiagonal blocks `P_t = P_raw_t * L_t⁻¹ = N_blk t * (L_t⁻¹)ᵀ * L_t⁻¹`
produced by the blockwise LDL-Cholesky decomposition. -/
noncomputable def decomposeLowerBlocks {T d : ℕ}
    (M_blk : Fin T → Matrix (Fin d) (Fin d) ℝ)
    (N_blk : Fin (T - 1) → Matrix (Fin d) (Fin d) ℝ)
    (t : Fin (T - 1)) : Matrix (Fin d) (Fin d) ℝ :=
  decomposeRawLowerBlocks M_blk N_blk t *
    (decomposeCholeskyBlocks M_blk N_blk ⟨t.1, by omega⟩)⁻¹

/-- Definitional formula for `decomposeLowerBlocks`. -/
theorem decomposeLowerBlocks_def {T d : ℕ}
    (M_blk : Fin T → Matrix (Fin d) (Fin d) ℝ)
    (N_blk : Fin (T - 1) → Matrix (Fin d) (Fin d) ℝ) (t : Fin (T - 1)) :
    decomposeLowerBlocks M_blk N_blk t =
      decomposeRawLowerBlocks M_blk N_blk t *
        (decomposeCholeskyBlocks M_blk N_blk ⟨t.1, by omega⟩)⁻¹ := by
  rfl

/-- Under `PosDef`, every block `L_t` produced by `decomposeCholeskyBlocks` is lower triangular
with strictly positive diagonal. -/
theorem decomposeCholeskyBlocks_isPosDiagLowerTriangular {T d : ℕ}
    {M_blk : Fin T → Matrix (Fin d) (Fin d) ℝ}
    {N_blk : Fin (T - 1) → Matrix (Fin d) (Fin d) ℝ}
    (hM : (blockTridiag M_blk N_blk).PosDef) (t : Fin T) :
    (decomposeCholeskyBlocks M_blk N_blk t).IsPosDiagLowerTriangular := by
  have hS := schurBlock_posDef M_blk N_blk hM t.1 t.2
  rw [decomposeCholeskyBlocks_eq_cholesky M_blk N_blk t hS]
  exact hS.cholesky_isPosDiagLowerTriangular

/-- Under `PosDef`, `L_t * L_tᵀ = schurBlock M_blk N_blk t.1 t.2` for all `t`. -/
theorem decomposeCholeskyBlocks_mul_transpose {T d : ℕ}
    {M_blk : Fin T → Matrix (Fin d) (Fin d) ℝ}
    {N_blk : Fin (T - 1) → Matrix (Fin d) (Fin d) ℝ}
    (hM : (blockTridiag M_blk N_blk).PosDef) (t : Fin T) :
    decomposeCholeskyBlocks M_blk N_blk t * (decomposeCholeskyBlocks M_blk N_blk t)ᵀ =
      schurBlock M_blk N_blk t.1 t.2 := by
  have hS := schurBlock_posDef M_blk N_blk hM t.1 t.2
  rw [decomposeCholeskyBlocks_eq_cholesky M_blk N_blk t hS]
  exact hS.cholesky_mul_transpose

/-- Sequential step equivalence: subtracting `P_raw_t * P_raw_tᵀ` from `M_blk (t + 1)` recovers
`schurBlock M_blk N_blk (t + 1) ht`. -/
theorem decompose_alg3_step {T d : ℕ}
    {M_blk : Fin T → Matrix (Fin d) (Fin d) ℝ}
    {N_blk : Fin (T - 1) → Matrix (Fin d) (Fin d) ℝ}
    (hM : (blockTridiag M_blk N_blk).PosDef) (t : ℕ) (ht : t + 1 < T) :
    let L_prev := decomposeCholeskyBlocks M_blk N_blk ⟨t, by omega⟩
    let P_raw := N_blk ⟨t, by omega⟩ * (L_prev⁻¹)ᵀ
    P_raw = decomposeRawLowerBlocks M_blk N_blk ⟨t, by omega⟩ ∧
      M_blk ⟨t + 1, ht⟩ - P_raw * P_rawᵀ = schurBlock M_blk N_blk (t + 1) ht := by
  intro L_prev P_raw
  refine ⟨rfl, ?_⟩
  have hS := schurBlock_posDef M_blk N_blk hM t (by omega)
  have hinv_sq : (L_prev⁻¹)ᵀ * L_prev⁻¹ = (schurBlock M_blk N_blk t (by omega))⁻¹ := by
    simp only [L_prev, decomposeCholeskyBlocks_eq_cholesky M_blk N_blk ⟨t, by omega⟩ hS]
    exact hS.cholesky_inv_mul_transpose_inv.symm
  rw [schurBlock_succ]
  congr 1
  dsimp only [P_raw]
  rw [transpose_mul, transpose_transpose]
  calc
    N_blk ⟨t, by omega⟩ * (L_prev⁻¹)ᵀ * (L_prev⁻¹ * (N_blk ⟨t, by omega⟩)ᵀ)
        = N_blk ⟨t, by omega⟩ * ((L_prev⁻¹)ᵀ * L_prev⁻¹) * (N_blk ⟨t, by omega⟩)ᵀ := by
          simp only [Matrix.mul_assoc]
    _ = N_blk ⟨t, by omega⟩ * (schurBlock M_blk N_blk t (by omega))⁻¹ *
          (N_blk ⟨t, by omega⟩)ᵀ := by
          rw [hinv_sq]

/-- Under `PosDef`, `decomposeLowerBlocks` satisfies `P_t = N_blk t * S_t⁻¹`. -/
theorem decomposeLowerBlocks_eq {T d : ℕ}
    {M_blk : Fin T → Matrix (Fin d) (Fin d) ℝ}
    {N_blk : Fin (T - 1) → Matrix (Fin d) (Fin d) ℝ}
    (hM : (blockTridiag M_blk N_blk).PosDef) (t : Fin (T - 1)) :
    decomposeLowerBlocks M_blk N_blk t =
      N_blk t * (schurBlock M_blk N_blk t.1 (by omega))⁻¹ := by
  have hS := schurBlock_posDef M_blk N_blk hM t.1 (by omega)
  have hinv_sq :
      ((decomposeCholeskyBlocks M_blk N_blk ⟨t.1, by omega⟩)⁻¹)ᵀ *
          (decomposeCholeskyBlocks M_blk N_blk ⟨t.1, by omega⟩)⁻¹ =
        (schurBlock M_blk N_blk t.1 (by omega))⁻¹ := by
    rw [decomposeCholeskyBlocks_eq_cholesky M_blk N_blk ⟨t.1, by omega⟩ hS]
    exact hS.cholesky_inv_mul_transpose_inv.symm
  rw [decomposeLowerBlocks_def, decomposeRawLowerBlocks_def, Matrix.mul_assoc, hinv_sq]

/-- Under `PosDef`, `(blockDiagMat L_blk).IsUnit` holds for `L_blk = decomposeCholeskyBlocks`. -/
theorem isUnit_blockDiagMat_decompose {T d : ℕ}
    {M_blk : Fin T → Matrix (Fin d) (Fin d) ℝ}
    {N_blk : Fin (T - 1) → Matrix (Fin d) (Fin d) ℝ}
    (hM : (blockTridiag M_blk N_blk).PosDef) :
    IsUnit (blockDiagMat (decomposeCholeskyBlocks M_blk N_blk)) :=
  isUnit_blockDiagMat_of_forall fun t ↦
    (decomposeCholeskyBlocks_isPosDiagLowerTriangular hM t).isUnit

/-- **Block LDL-Cholesky factorization**: whenever `blockTridiag M_blk N_blk` is positive definite,
`P * L * Lᵀ * Pᵀ = blockTridiag M_blk N_blk` where `P = blockUnitLowerBidiag P_blk` and
`L = blockDiagMat L_blk`, proved via `Matrix.blockTridiag_eq_mul_blockDiagonal'_mul`. -/
theorem decompose_factorization {T d : ℕ}
    {M_blk : Fin T → Matrix (Fin d) (Fin d) ℝ}
    {N_blk : Fin (T - 1) → Matrix (Fin d) (Fin d) ℝ}
    (hM : (blockTridiag M_blk N_blk).PosDef) :
    let L_blk := decomposeCholeskyBlocks M_blk N_blk
    let P_blk := decomposeLowerBlocks M_blk N_blk
    blockUnitLowerBidiag P_blk * blockDiagMat L_blk * (blockDiagMat L_blk)ᵀ *
        (blockUnitLowerBidiag P_blk)ᵀ =
      blockTridiag M_blk N_blk := by
  intro L_blk P_blk
  rcases T with _ | m
  · ext ⟨i, _⟩; exact Fin.elim0 i
  · let D := M_blk
    let L := N_blk
    let U : Fin m → Matrix (Fin d) (Fin d) ℝ := fun k ↦ (N_blk k)ᵀ
    let e := Equiv.sigmaEquivProd (Fin (m + 1)) (Fin d)
    have hre : (blockTridiag M_blk N_blk).submatrix e e =
        PaperLib.Matrix.blockTridiag D L U := by
      ext ⟨i, a⟩ ⟨j, b⟩; rfl
    have hM_sigma : (PaperLib.Matrix.blockTridiag D L U).PosDef := by
      rw [← hre]; exact hM.submatrix e.injective
    have hS_pd : ∀ k : Fin (m + 1), (PaperLib.Matrix.blockTridiagSchur D L U k).PosDef :=
      PaperLib.Matrix.posDef_blockTridiagSchur hM_sigma
    have hS_unit : ∀ k : Fin (m + 1), IsUnit (PaperLib.Matrix.blockTridiagSchur D L U k) :=
      fun k ↦ (hS_pd k).isUnit
    have hLDU := PaperLib.Matrix.blockTridiag_eq_mul_blockDiagonal'_mul hS_unit
    have hL_eq : PaperLib.Matrix.blockTridiagUnitLower D L U =
        PaperLib.Matrix.blockTridiag (fun _ ↦ (1 : Matrix (Fin d) (Fin d) ℝ)) P_blk
          (fun _ ↦ 0) := by
      rw [PaperLib.Matrix.blockTridiagUnitLower_def]
      congr 1; funext k
      exact (decomposeLowerBlocks_eq hM k).symm
    have hU_eq : PaperLib.Matrix.blockTridiagUnitUpper D L U =
        (PaperLib.Matrix.blockTridiag (fun _ ↦ (1 : Matrix (Fin d) (Fin d) ℝ)) P_blk
          (fun _ ↦ 0))ᵀ := by
      rw [PaperLib.Matrix.blockTridiagUnitUpper_def, PaperLib.Matrix.transpose_blockTridiag]
      have h1 : (fun _ : Fin (m + 1) ↦ (1 : Matrix (Fin d) (Fin d) ℝ)) =
          fun _ ↦ (1 : Matrix (Fin d) (Fin d) ℝ)ᵀ := by
        funext _; simp
      have h0 : (fun _ : Fin m ↦ (0 : Matrix (Fin d) (Fin d) ℝ)) =
          fun _ ↦ (0 : Matrix (Fin d) (Fin d) ℝ)ᵀ := by
        funext _; simp
      have hU' : (fun k : Fin m ↦
            (PaperLib.Matrix.blockTridiagSchur D L U k.castSucc)⁻¹ * U k) =
          fun k ↦ (P_blk k)ᵀ := by
        funext k
        have hsymm : (PaperLib.Matrix.blockTridiagSchur D L U k.castSucc)⁻¹.IsSymm := by
          rw [Matrix.IsSymm, transpose_nonsing_inv,
            (isHermitian_iff_isSymm.mp (hS_pd k.castSucc).isHermitian).eq]
        have hP_eq : P_blk k =
            N_blk k * (PaperLib.Matrix.blockTridiagSchur D L U k.castSucc)⁻¹ :=
          decomposeLowerBlocks_eq hM k
        rw [hP_eq, transpose_mul, hsymm.eq]
      rw [h1, h0, hU']; rfl
    have hP_fac : (PaperLib.Matrix.blockTridiagUnitLower D L U).submatrix e.symm e.symm =
        blockUnitLowerBidiag P_blk := by
      rw [hL_eq]; rfl
    have hPt_fac : (PaperLib.Matrix.blockTridiagUnitUpper D L U).submatrix e.symm e.symm =
        (blockUnitLowerBidiag P_blk)ᵀ := by
      rw [hU_eq, ← Matrix.transpose_submatrix]; rfl
    have hD_fac : (Matrix.blockDiagonal' (PaperLib.Matrix.blockTridiagSchur D L U)).submatrix
        e.symm e.symm = blockDiagMat L_blk * (blockDiagMat L_blk)ᵀ := by
      rw [blockDiagMat_transpose, blockDiagMat_mul]
      have hsch : (fun t : Fin (m + 1) ↦ L_blk t * (L_blk t)ᵀ) =
          PaperLib.Matrix.blockTridiagSchur D L U := by
        funext t; exact decomposeCholeskyBlocks_mul_transpose hM t
      rw [hsch]; rfl
    have hM_eq : (PaperLib.Matrix.blockTridiag D L U).submatrix e.symm e.symm =
        blockTridiag M_blk N_blk := rfl
    rw [Matrix.mul_assoc (blockUnitLowerBidiag P_blk) (blockDiagMat L_blk) (blockDiagMat L_blk)ᵀ,
      ← hPt_fac, ← hP_fac, ← hD_fac,
      Matrix.submatrix_mul_equiv _ _ _ e.symm, Matrix.submatrix_mul_equiv _ _ _ e.symm,
      ← hLDU, hM_eq]

end Decompose

/-! ### 4. Forward/Backward Substitution and Solver Forward Pass -/

section SubstituteAndSolve

private def forwardSubstAux {T d : ℕ} {R : Type*} [Ring R]
    (P_blk : Fin (T - 1) → Matrix (Fin d) (Fin d) R)
    (b : Fin T × Fin d → R) : ∀ t : ℕ, t < T → (Fin d → R)
  | 0, ht => fun a ↦ b (⟨0, ht⟩, a)
  | t + 1, ht =>
      (fun a ↦ b (⟨t + 1, ht⟩, a)) -
        P_blk ⟨t, by omega⟩ *ᵥ forwardSubstAux P_blk b t (by omega)

/-- Forward block substitution solving `blockUnitLowerBidiag P_blk *ᵥ b' = b`. -/
def forwardSubst {T d : ℕ} {R : Type*} [Ring R]
    (P_blk : Fin (T - 1) → Matrix (Fin d) (Fin d) R)
    (b : Fin T × Fin d → R) (x : Fin T × Fin d) : R :=
  forwardSubstAux P_blk b x.1.1 x.1.2 x.2

/-- Base block of `forwardSubst` at index `0`. -/
theorem forwardSubst_apply_zero {T d : ℕ} {R : Type*} [Ring R]
    (P_blk : Fin (T - 1) → Matrix (Fin d) (Fin d) R)
    (b : Fin T × Fin d → R) {i : Fin T} (hi : i.1 = 0) (a : Fin d) :
    forwardSubst P_blk b (i, a) = b (i, a) := by
  have hi_eq : i = ⟨0, by omega⟩ := Fin.ext hi
  rw [hi_eq]
  rfl

/-- Recurrence step of `forwardSubst` at index `t + 1`. -/
theorem forwardSubst_apply_succ {T d : ℕ} {R : Type*} [Ring R]
    (P_blk : Fin (T - 1) → Matrix (Fin d) (Fin d) R)
    (b : Fin T × Fin d → R) {i j : Fin T} (hij : i.1 = j.1 + 1) (a : Fin d) :
    forwardSubst P_blk b (i, a) =
      b (i, a) - (P_blk ⟨j.1, by omega⟩ *ᵥ fun c ↦ forwardSubst P_blk b (j, c)) a := by
  cases i with
  | mk ivalt hilt =>
    cases j with
    | mk jvalt hjlt =>
      simp only at hij
      subst hij
      rfl

/-- Correctness of forward substitution: `blockUnitLowerBidiag P_blk *ᵥ forwardSubst P_blk b = b`.
-/
theorem forwardSubst_spec {T d : ℕ} {R : Type*} [Ring R]
    (P_blk : Fin (T - 1) → Matrix (Fin d) (Fin d) R) (b : Fin T × Fin d → R) :
    blockUnitLowerBidiag P_blk *ᵥ forwardSubst P_blk b = b := by
  ext ⟨i, a⟩
  rw [blockUnitLowerBidiag_mulVec_apply]
  by_cases h0 : 0 < i.1
  · let j : Fin T := ⟨i.1 - 1, by omega⟩
    have hij : i.1 = j.1 + 1 := by simp [j]; omega
    simp only [h0, ↓reduceDIte, forwardSubst_apply_succ P_blk b hij a]
    exact sub_add_cancel _ _
  · have hi0 : i.1 = 0 := by omega
    simp only [h0, ↓reduceDIte, add_zero, forwardSubst_apply_zero P_blk b hi0 a]

/-- `blockUnitLowerBidiag P_blk` is invertible over any commutative ring, via
`Matrix.det_blockTridiagUnitLower`. -/
theorem isUnit_blockUnitLowerBidiag {T d : ℕ} {R : Type*} [CommRing R]
    (P_blk : Fin (T - 1) → Matrix (Fin d) (Fin d) R) :
    IsUnit (blockUnitLowerBidiag P_blk) := by
  rcases T with _ | m
  · have h1 : (0 : Matrix (Fin 0 × Fin d) (Fin 0 × Fin d) R) = 1 := by
      ext ⟨i, _⟩; exact Fin.elim0 i
    rw [blockUnitLowerBidiag, h1]
    exact isUnit_one
  · have hS : ∀ k : Fin (m + 1),
        PaperLib.Matrix.blockTridiagSchur
          (fun _ : Fin (m + 1) ↦ (1 : Matrix (Fin d) (Fin d) R))
          P_blk (fun _ ↦ 0) k = 1 := by
      intro k
      refine Fin.induction ?_ (fun j ih ↦ ?_) k
      · simp [PaperLib.Matrix.blockTridiagSchur_zero]
      · simp [PaperLib.Matrix.blockTridiagSchur_succ, ih]
    have hL :
        PaperLib.Matrix.blockTridiag
            (fun _ : Fin (m + 1) ↦ (1 : Matrix (Fin d) (Fin d) R))
            P_blk (fun _ ↦ 0) =
          PaperLib.Matrix.blockTridiagUnitLower
            (fun _ : Fin (m + 1) ↦ (1 : Matrix (Fin d) (Fin d) R))
            P_blk (fun _ ↦ 0) := by
      rw [PaperLib.Matrix.blockTridiagUnitLower_def]
      congr 1; funext k; simp [hS k.castSucc]
    have hre : blockUnitLowerBidiag P_blk =
        (PaperLib.Matrix.blockTridiagUnitLower
            (fun _ : Fin (m + 1) ↦ (1 : Matrix (Fin d) (Fin d) R))
            P_blk (fun _ ↦ 0)).reindex
          (Equiv.sigmaEquivProd (Fin (m + 1)) (Fin d))
          (Equiv.sigmaEquivProd (Fin (m + 1)) (Fin d)) := by
      rw [← hL, reindex_apply]
      rfl
    rw [Matrix.isUnit_iff_isUnit_det, hre, Matrix.det_reindex_self,
      PaperLib.Matrix.det_blockTridiagUnitLower]
    exact isUnit_one

/-- Complete specification of the blockwise LDL-Cholesky decomposition:
positivity and triangularity of `L_t`, `L_t * L_tᵀ = S_t`, `P * L * Lᵀ * Pᵀ = M`, and
invertibility of `P` and `L`. -/
theorem decompose_spec {T d : ℕ}
    {M_blk : Fin T → Matrix (Fin d) (Fin d) ℝ}
    {N_blk : Fin (T - 1) → Matrix (Fin d) (Fin d) ℝ}
    (hM : (blockTridiag M_blk N_blk).PosDef) :
    let L_blk := decomposeCholeskyBlocks M_blk N_blk
    let P_blk := decomposeLowerBlocks M_blk N_blk
    (∀ t, (L_blk t).IsPosDiagLowerTriangular) ∧
      (∀ t, L_blk t * (L_blk t)ᵀ = schurBlock M_blk N_blk t.1 t.2) ∧
      blockUnitLowerBidiag P_blk * blockDiagMat L_blk * (blockDiagMat L_blk)ᵀ *
          (blockUnitLowerBidiag P_blk)ᵀ =
        blockTridiag M_blk N_blk ∧
      IsUnit (blockUnitLowerBidiag P_blk) ∧
      IsUnit (blockDiagMat L_blk) :=
  ⟨decomposeCholeskyBlocks_isPosDiagLowerTriangular hM,
   decomposeCholeskyBlocks_mul_transpose hM,
   decompose_factorization hM,
   isUnit_blockUnitLowerBidiag _,
   isUnit_blockDiagMat_decompose hM⟩

/-- Block-diagonal Cholesky solve `b'''_t = (L_t⁻¹)ᵀ *ᵥ (L_t⁻¹ *ᵥ b'_t)`. -/
noncomputable def diagCholSolve {T d : ℕ} {R : Type*} [CommRing R]
    (L_blk : Fin T → Matrix (Fin d) (Fin d) R)
    (b' : Fin T × Fin d → R) (x : Fin T × Fin d) : R :=
  ((L_blk x.1)⁻¹ᵀ *ᵥ ((L_blk x.1)⁻¹ *ᵥ fun c ↦ b' (x.1, c))) x.2

/-- Definitional formula for `diagCholSolve`. -/
theorem diagCholSolve_def {T d : ℕ} {R : Type*} [CommRing R]
    (L_blk : Fin T → Matrix (Fin d) (Fin d) R) (b' : Fin T × Fin d → R) :
    diagCholSolve L_blk b' =
      fun x ↦ ((L_blk x.1)⁻¹ᵀ *ᵥ ((L_blk x.1)⁻¹ *ᵥ fun c ↦ b' (x.1, c))) x.2 := by
  rfl

@[simp]
theorem diagCholSolve_apply {T d : ℕ} {R : Type*} [CommRing R]
    (L_blk : Fin T → Matrix (Fin d) (Fin d) R)
    (b' : Fin T × Fin d → R) (i : Fin T) (a : Fin d) :
    diagCholSolve L_blk b' (i, a) =
      ((L_blk i)⁻¹ᵀ *ᵥ ((L_blk i)⁻¹ *ᵥ fun c ↦ b' (i, c))) a := by
  rfl

/-- Correctness of `diagCholSolve` when every diagonal block `L_t` is a unit. -/
theorem diagCholSolve_spec_of_isUnit {T d : ℕ} {R : Type*} [CommRing R]
    {L_blk : Fin T → Matrix (Fin d) (Fin d) R} (hL : ∀ t, IsUnit (L_blk t))
    (b' : Fin T × Fin d → R) :
    (blockDiagMat L_blk * (blockDiagMat L_blk)ᵀ) *ᵥ diagCholSolve L_blk b' = b' := by
  rw [blockDiagMat_transpose, blockDiagMat_mul]
  ext ⟨i, a⟩
  rw [blockDiagMat_mulVec_apply]
  have hdet : IsUnit (L_blk i).det := (Matrix.isUnit_iff_isUnit_det _).mp (hL i)
  have hmul : L_blk i * (L_blk i)⁻¹ = 1 := Matrix.mul_nonsing_inv _ hdet
  have hinv : (L_blk i)⁻¹ * L_blk i = 1 := Matrix.nonsing_inv_mul _ hdet
  have hLT : (L_blk i)ᵀ * (L_blk i)⁻¹ᵀ = 1 := by
    rw [← transpose_mul, hinv, transpose_one]
  have hfun : (fun b ↦ diagCholSolve L_blk b' (i, b)) =
      (L_blk i)⁻¹ᵀ *ᵥ ((L_blk i)⁻¹ *ᵥ fun c ↦ b' (i, c)) := by
    funext b; rfl
  have hvec : (L_blk i * (L_blk i)ᵀ) *ᵥ ((L_blk i)⁻¹ᵀ *ᵥ ((L_blk i)⁻¹ *ᵥ fun c ↦ b' (i, c))) =
      fun c ↦ b' (i, c) := by
    calc
      (L_blk i * (L_blk i)ᵀ) *ᵥ ((L_blk i)⁻¹ᵀ *ᵥ ((L_blk i)⁻¹ *ᵥ fun c ↦ b' (i, c)))
          = L_blk i *ᵥ ((L_blk i)ᵀ *ᵥ ((L_blk i)⁻¹ᵀ *ᵥ ((L_blk i)⁻¹ *ᵥ fun c ↦ b' (i, c)))) :=
            (mulVec_mulVec _ _ _).symm
      _ = L_blk i *ᵥ (((L_blk i)ᵀ * (L_blk i)⁻¹ᵀ) *ᵥ ((L_blk i)⁻¹ *ᵥ fun c ↦ b' (i, c))) := by
            congr 1; exact mulVec_mulVec _ _ _
      _ = L_blk i *ᵥ ((L_blk i)⁻¹ *ᵥ fun c ↦ b' (i, c)) := by rw [hLT, one_mulVec]
      _ = (L_blk i * (L_blk i)⁻¹) *ᵥ fun c ↦ b' (i, c) := mulVec_mulVec _ _ _
      _ = fun c ↦ b' (i, c) := by rw [hmul, one_mulVec]
  rw [hfun]
  exact congrFun hvec a

/-- Correctness of `diagCholSolve` when every diagonal block `L_t` is positive-diagonal
lower triangular. -/
theorem diagCholSolve_spec {T d : ℕ}
    {L_blk : Fin T → Matrix (Fin d) (Fin d) ℝ}
    (hL : ∀ t, (L_blk t).IsPosDiagLowerTriangular)
    (b' : Fin T × Fin d → ℝ) :
    (blockDiagMat L_blk * (blockDiagMat L_blk)ᵀ) *ᵥ diagCholSolve L_blk b' = b' :=
  diagCholSolve_spec_of_isUnit (fun t ↦ (hL t).isUnit) b'

private def backwardSubstAux {T d : ℕ} {R : Type*} [Ring R]
    (P_blk : Fin (T - 1) → Matrix (Fin d) (Fin d) R)
    (b''' : Fin T × Fin d → R) : ∀ (k t : ℕ), t + k < T → (Fin d → R)
  | 0, t, ht => fun a ↦ b''' (⟨t, ht⟩, a)
  | k + 1, t, ht =>
      (fun a ↦ b''' (⟨t, by omega⟩, a)) -
        (P_blk ⟨t, by omega⟩)ᵀ *ᵥ backwardSubstAux P_blk b''' k (t + 1) (by omega)

/-- Backward block substitution solving `(blockUnitLowerBidiag P_blk)ᵀ *ᵥ y = b'''`. -/
def backwardSubst {T d : ℕ} {R : Type*} [Ring R]
    (P_blk : Fin (T - 1) → Matrix (Fin d) (Fin d) R)
    (b''' : Fin T × Fin d → R) (x : Fin T × Fin d) : R :=
  backwardSubstAux P_blk b''' (T - 1 - x.1.1) x.1.1 (by omega) x.2

/-- Last block of `backwardSubst` at index `T - 1`. -/
theorem backwardSubst_apply_last {T d : ℕ} {R : Type*} [Ring R]
    (P_blk : Fin (T - 1) → Matrix (Fin d) (Fin d) R)
    (b''' : Fin T × Fin d → R) {i : Fin T} (hi : i.1 + 1 = T) (a : Fin d) :
    backwardSubst P_blk b''' (i, a) = b''' (i, a) := by
  have hk : T - 1 - i.1 = 0 := by omega
  simp only [backwardSubst, hk, backwardSubstAux]

/-- Recurrence step of `backwardSubst` from index `i + 1` to `i`. -/
theorem backwardSubst_apply_pred {T d : ℕ} {R : Type*} [Ring R]
    (P_blk : Fin (T - 1) → Matrix (Fin d) (Fin d) R)
    (b''' : Fin T × Fin d → R) {i j : Fin T} (hij : j.1 = i.1 + 1) (a : Fin d) :
    backwardSubst P_blk b''' (i, a) =
      b''' (i, a) -
        ((P_blk ⟨i.1, by omega⟩)ᵀ *ᵥ fun c ↦ backwardSubst P_blk b''' (j, c)) a := by
  cases i with
  | mk ivalt hilt =>
    cases j with
    | mk jvalt hjlt =>
      simp only at hij
      subst hij
      have hk : T - 1 - ivalt = (T - 1 - (ivalt + 1)) + 1 := by omega
      simp only [backwardSubst, hk]
      rfl

/-- Correctness of backward substitution:
`(blockUnitLowerBidiag P_blk)ᵀ *ᵥ backwardSubst P_blk b''' = b'''`. -/
theorem backwardSubst_spec {T d : ℕ} {R : Type*} [Ring R]
    (P_blk : Fin (T - 1) → Matrix (Fin d) (Fin d) R) (b''' : Fin T × Fin d → R) :
    (blockUnitLowerBidiag P_blk)ᵀ *ᵥ backwardSubst P_blk b''' = b''' := by
  ext ⟨i, a⟩
  rw [transpose_blockUnitLowerBidiag_mulVec_apply]
  by_cases hT : i.1 + 1 < T
  · let j : Fin T := ⟨i.1 + 1, hT⟩
    have hij : j.1 = i.1 + 1 := rfl
    simp only [hT, ↓reduceDIte, backwardSubst_apply_pred P_blk b''' hij a]
    exact sub_add_cancel _ _
  · have hi_last : i.1 + 1 = T := by omega
    simp only [hT, ↓reduceDIte, add_zero, backwardSubst_apply_last P_blk b''' hi_last a]

/-- Full substitution pass solving `(P * L * Lᵀ * Pᵀ) *ᵥ y = β` from blocks `L_blk` and `P_blk`.
-/
noncomputable def substituteVec {T d : ℕ} {R : Type*} [CommRing R]
    (L_blk : Fin T → Matrix (Fin d) (Fin d) R)
    (P_blk : Fin (T - 1) → Matrix (Fin d) (Fin d) R)
    (β : Fin T × Fin d → R) : Fin T × Fin d → R :=
  backwardSubst P_blk (diagCholSolve L_blk (forwardSubst P_blk β))

/-- Definitional formula for `substituteVec`. -/
theorem substituteVec_def {T d : ℕ} {R : Type*} [CommRing R]
    (L_blk : Fin T → Matrix (Fin d) (Fin d) R)
    (P_blk : Fin (T - 1) → Matrix (Fin d) (Fin d) R)
    (β : Fin T × Fin d → R) :
    substituteVec L_blk P_blk β =
      backwardSubst P_blk (diagCholSolve L_blk (forwardSubst P_blk β)) := by
  rfl

/-- Correctness of `substituteVec` when every diagonal block `L_t` is a unit. -/
theorem substituteVec_spec_of_isUnit {T d : ℕ} {R : Type*} [CommRing R]
    {L_blk : Fin T → Matrix (Fin d) (Fin d) R} (hL : ∀ t, IsUnit (L_blk t))
    (P_blk : Fin (T - 1) → Matrix (Fin d) (Fin d) R)
    (β : Fin T × Fin d → R) :
    (blockUnitLowerBidiag P_blk * blockDiagMat L_blk * (blockDiagMat L_blk)ᵀ *
        (blockUnitLowerBidiag P_blk)ᵀ) *ᵥ substituteVec L_blk P_blk β = β := by
  rw [substituteVec_def, Matrix.mul_assoc (blockUnitLowerBidiag P_blk) (blockDiagMat L_blk),
    ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, backwardSubst_spec,
    diagCholSolve_spec_of_isUnit hL, forwardSubst_spec]

/-- Correctness of `substituteVec` when every diagonal block `L_t` is positive-diagonal
lower triangular. -/
theorem substituteVec_spec {T d : ℕ}
    {L_blk : Fin T → Matrix (Fin d) (Fin d) ℝ}
    (hL : ∀ t, (L_blk t).IsPosDiagLowerTriangular)
    (P_blk : Fin (T - 1) → Matrix (Fin d) (Fin d) ℝ)
    (β : Fin T × Fin d → ℝ) :
    (blockUnitLowerBidiag P_blk * blockDiagMat L_blk * (blockDiagMat L_blk)ᵀ *
        (blockUnitLowerBidiag P_blk)ᵀ) *ᵥ substituteVec L_blk P_blk β = β :=
  substituteVec_spec_of_isUnit (fun t ↦ (hL t).isUnit) P_blk β

/-- Complete block-tridiagonal linear solver forward pass combining blockwise LDL-Cholesky
decomposition and forward/backward substitution. -/
noncomputable def solverForwardPass {T d : ℕ}
    (M_blk : Fin T → Matrix (Fin d) (Fin d) ℝ)
    (N_blk : Fin (T - 1) → Matrix (Fin d) (Fin d) ℝ)
    (β : Fin T × Fin d → ℝ) : Fin T × Fin d → ℝ :=
  substituteVec (decomposeCholeskyBlocks M_blk N_blk) (decomposeLowerBlocks M_blk N_blk) β

/-- Definitional formula for `solverForwardPass`. -/
theorem solverForwardPass_def {T d : ℕ}
    (M_blk : Fin T → Matrix (Fin d) (Fin d) ℝ)
    (N_blk : Fin (T - 1) → Matrix (Fin d) (Fin d) ℝ)
    (β : Fin T × Fin d → ℝ) :
    solverForwardPass M_blk N_blk β =
      substituteVec (decomposeCholeskyBlocks M_blk N_blk) (decomposeLowerBlocks M_blk N_blk) β := by
  rfl

/-- **Main solver correctness theorem**: for any positive-definite block-tridiagonal matrix
`M = blockTridiag M_blk N_blk`, `M *ᵥ solverForwardPass M_blk N_blk β = β`. -/
theorem solverForwardPass_mulVec {T d : ℕ}
    {M_blk : Fin T → Matrix (Fin d) (Fin d) ℝ}
    {N_blk : Fin (T - 1) → Matrix (Fin d) (Fin d) ℝ}
    (hM : (blockTridiag M_blk N_blk).PosDef)
    (β : Fin T × Fin d → ℝ) :
    blockTridiag M_blk N_blk *ᵥ solverForwardPass M_blk N_blk β = β := by
  rcases decompose_spec hM with ⟨hL, _, hfac, _, _⟩
  rw [solverForwardPass_def, ← hfac]
  exact substituteVec_spec hL _ β

/-- **Inverse identification**: for any positive-definite block-tridiagonal matrix
`M = blockTridiag M_blk N_blk`, `solverForwardPass M_blk N_blk β = M⁻¹ *ᵥ β`. -/
theorem solverForwardPass_eq_inv_mulVec {T d : ℕ}
    {M_blk : Fin T → Matrix (Fin d) (Fin d) ℝ}
    {N_blk : Fin (T - 1) → Matrix (Fin d) (Fin d) ℝ}
    (hM : (blockTridiag M_blk N_blk).PosDef)
    (β : Fin T × Fin d → ℝ) :
    solverForwardPass M_blk N_blk β = (blockTridiag M_blk N_blk)⁻¹ *ᵥ β := by
  have hdet : IsUnit (blockTridiag M_blk N_blk).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp hM.isUnit
  have hmul : (blockTridiag M_blk N_blk)⁻¹ * blockTridiag M_blk N_blk = 1 :=
    Matrix.nonsing_inv_mul _ hdet
  calc
    solverForwardPass M_blk N_blk β
        = 1 *ᵥ solverForwardPass M_blk N_blk β := (one_mulVec _).symm
    _ = ((blockTridiag M_blk N_blk)⁻¹ * blockTridiag M_blk N_blk) *ᵥ
          solverForwardPass M_blk N_blk β := by rw [hmul]
    _ = (blockTridiag M_blk N_blk)⁻¹ *ᵥ
          (blockTridiag M_blk N_blk *ᵥ solverForwardPass M_blk N_blk β) :=
          (mulVec_mulVec _ _ _).symm
    _ = (blockTridiag M_blk N_blk)⁻¹ *ᵥ β := by rw [solverForwardPass_mulVec hM β]

end SubstituteAndSolve

/-! ### 5. Non-Vacuity Sanity Witness (`T = 2, d = 2`) -/

section Witness

/-- Concrete positive-definite `T = 2, d = 2` block-tridiagonal witness with non-zero
off-diagonal coupling `N_0`, verifying `PosDef`, the `P * L * Lᵀ * Pᵀ = M` factorization, and
exact solution of `M *ᵥ solverForwardPass M_blk N_blk β = β`. -/
theorem blockTridiag_fin_two_witness :
    let M_blk : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ := ![
      diagonal ![4, 9],
      diagonal ![10, 10]
    ]
    let N_blk : Fin 1 → Matrix (Fin 2) (Fin 2) ℝ := ![
      Matrix.of ![![2, 3], ![0, 0]]
    ]
    let β : Fin 2 × Fin 2 → ℝ := fun (i, a) ↦ if i = 0 then ![4, 9] a else ![12, 10] a
    (blockTridiag M_blk N_blk).PosDef ∧
      blockUnitLowerBidiag (decomposeLowerBlocks M_blk N_blk) *
          blockDiagMat (decomposeCholeskyBlocks M_blk N_blk) *
          (blockDiagMat (decomposeCholeskyBlocks M_blk N_blk))ᵀ *
          (blockUnitLowerBidiag (decomposeLowerBlocks M_blk N_blk))ᵀ =
        blockTridiag M_blk N_blk ∧
      blockTridiag M_blk N_blk *ᵥ solverForwardPass M_blk N_blk β = β ∧
      solverForwardPass M_blk N_blk β = (blockTridiag M_blk N_blk)⁻¹ *ᵥ β := by
  intro M_blk N_blk β
  let e : (Fin 2 × Fin 2) ≃ (Fin 2 ⊕ Fin 2) :=
    ((Equiv.refl (Fin 2)).prodCongr (Equiv.refl (Fin 2))).trans
      { toFun := fun (i, a) ↦ if i = 0 then Sum.inl a else Sum.inr a
        invFun := Sum.elim (fun a ↦ (0, a)) (fun a ↦ (1, a))
        left_inv := fun (i, a) ↦ by fin_cases i <;> rfl
        right_inv := fun x ↦ by rcases x with a | a <;> rfl }
  have hM0 : (M_blk 0).PosDef := by
    rw [show M_blk 0 = diagonal ![4, 9] from rfl, posDef_diagonal_iff]
    intro i; fin_cases i <;> norm_num
  have hM0_inv : (M_blk 0)⁻¹ = diagonal ![1 / 4, 1 / 9] := by
    refine inv_eq_right_inv ?_
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [M_blk, Matrix.mul_apply, Fin.sum_univ_two]
  have hC_eq : M_blk 1 - (N_blk 0) * (M_blk 0)⁻¹ * (N_blk 0)ᵀ = diagonal ![8, 10] := by
    rw [hM0_inv]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [M_blk, N_blk, Matrix.vecMul, dotProduct, Fin.sum_univ_two]; norm_num
  have hC : (M_blk 1 - (N_blk 0) * (M_blk 0)⁻¹ * (N_blk 0)ᵀ).PosDef := by
    rw [hC_eq, posDef_diagonal_iff]
    intro i; fin_cases i <;> norm_num
  have hblk_eq :
      (blockTridiag M_blk N_blk).submatrix e.symm e.symm =
        fromBlocks (M_blk 0) (N_blk 0)ᵀ ((N_blk 0)ᵀ)ᴴ (M_blk 1) := by
    ext (i | i) (j | j) <;> simp [e, fromBlocks, M_blk, N_blk]
  have hpd_blocks : (fromBlocks (M_blk 0) (N_blk 0)ᵀ ((N_blk 0)ᵀ)ᴴ (M_blk 1)).PosDef := by
    rw [posDef_fromBlocks_iff]
    refine ⟨hM0, ?_⟩
    simpa [conjTranspose_eq_transpose_of_trivial] using hC
  have hM : (blockTridiag M_blk N_blk).PosDef := by
    rw [← hblk_eq] at hpd_blocks
    have hre := hpd_blocks.submatrix e.injective
    have heq : ((blockTridiag M_blk N_blk).submatrix e.symm e.symm).submatrix e e =
        blockTridiag M_blk N_blk := by
      ext x y; simp
    rwa [heq] at hre
  exact ⟨hM, (decompose_spec hM).2.2.1, solverForwardPass_mulVec hM β,
    solverForwardPass_eq_inv_mulVec hM β⟩

end Witness

end Papers.arxiv_2410_06074

end
