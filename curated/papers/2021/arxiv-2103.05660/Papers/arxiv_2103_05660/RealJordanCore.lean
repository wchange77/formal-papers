module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xing Qiu, Tao Xu, Babak Soltanalizadeh,
   Hulin Wu, "Identifiability Analysis of Linear Ordinary Differential Equation Systems with a
   Single Trajectory", arXiv:2103.05660v1, https://arxiv.org/abs/2103.05660v1. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.DissipativeExponential

import Mathlib.Analysis.Complex.Polynomial.Basic
import TauCeti.Analysis.Matrix.Exponential.Block

/-!
# Real Jordan Decomposition and Block Invariant Subspaces (Core)

This module develops the real Jordan canonical form for semisimple real square matrices with
distinct complex eigenvalues, establishes characteristic polynomial factorization and existence, and
proves the block invariant subspace decomposition theorem
(`RealJordanDecomp.mem_invtSubmodule_iff`).

## Main declarations

- `RealJordanDecomp`, `RealJordanDecomp.mkJordanMatrix`,
  `RealJordanDecomp.jordanMatrix`, `RealJordanDecomp.numBlocks`,
  `RealJordanDecomp.realCol`, `RealJordanDecomp.complexColFst`,
  `RealJordanDecomp.complexColSnd`, `RealJordanDecomp.blockOfDim`:
  real block-diagonal canonical decomposition and index correspondences.
- `RealJordanDecomp.HasDistinctEigenvalues`, `RealJordanDecomp.charpoly_eq`,
  `RealJordanDecomp.hasDistinctEigenvalues_iff_separable`,
  `RealJordanDecomp.IsComplexUnitNormalized`,
  `exists_realJordanDecomp_of_separable`,
  `exists_orthogonal_realJordanDecomp_of_isSymm`: characteristic polynomial, separability,
  column normalization, and existence theorems.
- `RealJordanDecomp.blockSubspace`, `span_two_cols_mem_invtSubmodule_of_block_conj`,
  `RealJordanDecomp.mem_invtSubmodule_iff`: block invariant subspaces and complete lattice
  decomposition into block sums.

## Source correspondence

Formalizes `arXiv:2103.05660v1`:
- Section 2.1 (Eqs. (6)–(8)):
  `RealJordanDecomp`, `RealJordanDecomp.mkJordanMatrix`,
  `RealJordanDecomp.jordanMatrix`, `RealJordanDecomp.numBlocks`,
  `RealJordanDecomp.realCol`, `RealJordanDecomp.complexColFst`,
  `RealJordanDecomp.complexColSnd`, `RealJordanDecomp.blockOfDim`,
  `RealJordanDecomp.HasDistinctEigenvalues`, `RealJordanDecomp.charpoly_eq`,
  `RealJordanDecomp.hasDistinctEigenvalues_iff_separable`,
  `RealJordanDecomp.IsComplexUnitNormalized`,
  `exists_realJordanDecomp_of_separable`.
- Section 2.1 (Eq. (9), Theorem 2.2) and Supplementary Section S8 (Example S6):
  `RealJordanDecomp.blockSubspace`, `span_two_cols_mem_invtSubmodule_of_block_conj`,
  `RealJordanDecomp.blockSubspace_mem_invtSubmodule`,
  `RealJordanDecomp.finrank_blockSubspace_realBlock`,
  `RealJordanDecomp.finrank_blockSubspace_complexBlock`,
  `RealJordanDecomp.mem_invtSubmodule_iff`.
-/

public section

noncomputable section

open Polynomial
open scoped Matrix Function

namespace Papers.arxiv_2103_05660

open Matrix

private lemma eq_zero_or_one (s : Fin 2) : s = 0 ∨ s = 1 := by omega

/-! ### Real Jordan Canonical Form and Index Correspondences -/

namespace RealJordanDecomp

/-- Canonical equivalence `Fin kReal ⊕ (Fin kComplex × Fin 2) ≃ Fin d` induced by
`kReal + 2 * kComplex = d`. -/
def mkDimEquiv {d : ℕ} (kReal kComplex : ℕ) (dim_eq : kReal + 2 * kComplex = d) :
    Fin kReal ⊕ (Fin kComplex × Fin 2) ≃ Fin d :=
  ((Equiv.refl (Fin kReal)).sumCongr finProdFinEquiv).trans
    (finSumFinEquiv.trans (finCongr (by omega : kReal + kComplex * 2 = d)))

@[simp, grind =] theorem val_mkDimEquiv_inl {d : ℕ} (kReal kComplex : ℕ)
    (dim_eq : kReal + 2 * kComplex = d) (i : Fin kReal) :
    (mkDimEquiv kReal kComplex dim_eq (Sum.inl i)).1 = i.1 := by
  simp [mkDimEquiv, finSumFinEquiv_apply_left]

@[simp, grind =] theorem val_mkDimEquiv_inr_zero {d : ℕ} (kReal kComplex : ℕ)
    (dim_eq : kReal + 2 * kComplex = d) (j : Fin kComplex) :
    (mkDimEquiv kReal kComplex dim_eq (Sum.inr (j, 0))).1 = kReal + 2 * j.1 := by
  simp [mkDimEquiv, finSumFinEquiv_apply_right, finProdFinEquiv]

@[simp, grind =] theorem val_mkDimEquiv_inr_one {d : ℕ} (kReal kComplex : ℕ)
    (dim_eq : kReal + 2 * kComplex = d) (j : Fin kComplex) :
    (mkDimEquiv kReal kComplex dim_eq (Sum.inr (j, 1))).1 = kReal + 2 * j.1 + 1 := by
  simp [mkDimEquiv, finSumFinEquiv_apply_right, finProdFinEquiv]; omega

/-- Block-diagonal real Jordan canonical matrix on `Fin d`. -/
def mkJordanMatrix {d : ℕ} (kReal kComplex : ℕ) (dim_eq : kReal + 2 * kComplex = d)
    (realEig : Fin kReal → ℝ) (complexRe complexIm : Fin kComplex → ℝ) :
    Matrix (Fin d) (Fin d) ℝ :=
  reindex (mkDimEquiv kReal kComplex dim_eq) (mkDimEquiv kReal kComplex dim_eq)
    (fromBlocks (diagonal realEig) 0 0
      (modalDampedMatrix (fun j ↦ -complexRe j) (fun j ↦ -complexIm j)))

theorem mkJordanMatrix_def {d : ℕ} (kReal kComplex : ℕ) (dim_eq : kReal + 2 * kComplex = d)
    (realEig : Fin kReal → ℝ) (complexRe complexIm : Fin kComplex → ℝ) :
    mkJordanMatrix kReal kComplex dim_eq realEig complexRe complexIm =
      reindex (mkDimEquiv kReal kComplex dim_eq) (mkDimEquiv kReal kComplex dim_eq)
        (fromBlocks (diagonal realEig) 0 0
          (modalDampedMatrix (fun j ↦ -complexRe j) (fun j ↦ -complexIm j))) := by rfl

end RealJordanDecomp

/-- Real Jordan canonical decomposition `A = Q * Λ * Q⁻¹` of a real `d × d` matrix `A`. -/
structure RealJordanDecomp {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) where
  /-- Number of `1 × 1` real eigenvalue blocks. -/
  kReal : ℕ
  /-- Number of `2 × 2` complex-conjugate eigenvalue blocks. -/
  kComplex : ℕ
  /-- Dimension decomposition `kReal + 2 * kComplex = d`. -/
  dim_eq : kReal + 2 * kComplex = d
  /-- Real eigenvalues `c_k` of the `1 × 1` blocks. -/
  realEig : Fin kReal → ℝ
  /-- Real parts `a_k` of the `2 × 2` blocks `[[a_k, -b_k], [b_k, a_k]]`. -/
  complexRe : Fin kComplex → ℝ
  /-- Imaginary-frequency parts `b_k` of the `2 × 2` blocks `[[a_k, -b_k], [b_k, a_k]]`. -/
  complexIm : Fin kComplex → ℝ
  /-- Invertible change-of-basis matrix whose columns span the real Jordan block subspaces. -/
  Q : Matrix (Fin d) (Fin d) ℝ
  /-- Invertibility of the basis matrix `Q`. -/
  isUnit_Q : IsUnit Q
  /-- Similarity factorization `A = Q * Λ * Q⁻¹`. -/
  eq_conj : A =
    Q * RealJordanDecomp.mkJordanMatrix kReal kComplex dim_eq realEig complexRe complexIm * Q⁻¹

namespace RealJordanDecomp

variable {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ}

/-- The block-diagonal real Jordan matrix `Λ` of `D`. -/
def jordanMatrix (D : RealJordanDecomp A) : Matrix (Fin d) (Fin d) ℝ :=
  mkJordanMatrix D.kReal D.kComplex D.dim_eq D.realEig D.complexRe D.complexIm
theorem jordanMatrix_def (D : RealJordanDecomp A) : D.jordanMatrix =
    mkJordanMatrix D.kReal D.kComplex D.dim_eq D.realEig D.complexRe D.complexIm := by rfl
/-- Total number of real Jordan blocks `K = kReal + kComplex`. -/
def numBlocks (D : RealJordanDecomp A) : ℕ := D.kReal + D.kComplex
theorem numBlocks_def (D : RealJordanDecomp A) : D.numBlocks = D.kReal + D.kComplex := by rfl
theorem numBlocks_pos [NeZero d] (D : RealJordanDecomp A) : 0 < D.numBlocks := by
  have hd : d ≠ 0 := NeZero.ne d; have hdim := D.dim_eq; rw [numBlocks_def]; omega
/-- Column index in `Fin d` of the `i`-th `1 × 1` real block. -/
def realCol (D : RealJordanDecomp A) (i : Fin D.kReal) : Fin d :=
  ⟨i.1, by have := D.dim_eq; omega⟩
theorem realCol_def (D : RealJordanDecomp A) (i : Fin D.kReal) :
    D.realCol i = ⟨i.1, by have := D.dim_eq; omega⟩ := by rfl
@[simp, grind =] theorem val_realCol (D : RealJordanDecomp A) (i : Fin D.kReal) :
    (D.realCol i).1 = i.1 := by rfl
theorem realCol_injective (D : RealJordanDecomp A) : Function.Injective D.realCol :=
  fun _ _ h ↦ Fin.ext (by simpa using congrArg Fin.val h)
/-- First column index `kReal + 2 * j` in `Fin d` of the `j`-th `2 × 2` complex block. -/
def complexColFst (D : RealJordanDecomp A) (j : Fin D.kComplex) : Fin d :=
  ⟨D.kReal + 2 * j.1, by have := D.dim_eq; omega⟩
theorem complexColFst_def (D : RealJordanDecomp A) (j : Fin D.kComplex) :
    D.complexColFst j = ⟨D.kReal + 2 * j.1, by have := D.dim_eq; omega⟩ := by rfl
@[simp, grind =] theorem val_complexColFst (D : RealJordanDecomp A) (j : Fin D.kComplex) :
    (D.complexColFst j).1 = D.kReal + 2 * j.1 := by rfl
theorem complexColFst_injective (D : RealJordanDecomp A) : Function.Injective D.complexColFst :=
  fun _ _ h ↦ Fin.ext (by have hv := congrArg Fin.val h; simp only [val_complexColFst] at hv; omega)
/-- Second column index `kReal + 2 * j + 1` in `Fin d` of the `j`-th `2 × 2` complex block. -/
def complexColSnd (D : RealJordanDecomp A) (j : Fin D.kComplex) : Fin d :=
  ⟨D.kReal + 2 * j.1 + 1, by have := D.dim_eq; omega⟩
theorem complexColSnd_def (D : RealJordanDecomp A) (j : Fin D.kComplex) :
    D.complexColSnd j = ⟨D.kReal + 2 * j.1 + 1, by have := D.dim_eq; omega⟩ := by rfl
@[simp, grind =] theorem val_complexColSnd (D : RealJordanDecomp A) (j : Fin D.kComplex) :
    (D.complexColSnd j).1 = D.kReal + 2 * j.1 + 1 := by rfl
theorem complexColSnd_injective (D : RealJordanDecomp A) : Function.Injective D.complexColSnd :=
  fun _ _ h ↦ Fin.ext (by have hv := congrArg Fin.val h; simp only [val_complexColSnd] at hv; omega)

@[simp] theorem complexColFst_ne_complexColSnd (D : RealJordanDecomp A) (j₁ j₂ : Fin D.kComplex) :
    D.complexColFst j₁ ≠ D.complexColSnd j₂ := fun h ↦ by
  have hv := congrArg Fin.val h; simp only [val_complexColFst, val_complexColSnd] at hv; omega

@[simp] theorem realCol_ne_complexColFst (D : RealJordanDecomp A) (i : Fin D.kReal)
    (j : Fin D.kComplex) : D.realCol i ≠ D.complexColFst j := fun h ↦ by
  have hv := congrArg Fin.val h; simp only [val_realCol, val_complexColFst] at hv; omega

@[simp] theorem realCol_ne_complexColSnd (D : RealJordanDecomp A) (i : Fin D.kReal)
    (j : Fin D.kComplex) : D.realCol i ≠ D.complexColSnd j := fun h ↦ by
  have hv := congrArg Fin.val h; simp only [val_realCol, val_complexColSnd] at hv; omega

/-- Block index in `Fin D.numBlocks` of the `i`-th real block. -/
def realBlock (D : RealJordanDecomp A) (i : Fin D.kReal) : Fin D.numBlocks :=
  ⟨i.1, by rw [numBlocks_def]; omega⟩
theorem realBlock_def (D : RealJordanDecomp A) (i : Fin D.kReal) :
    D.realBlock i = ⟨i.1, by rw [numBlocks_def]; omega⟩ := by rfl
@[simp, grind =] theorem val_realBlock (D : RealJordanDecomp A) (i : Fin D.kReal) :
    (D.realBlock i).1 = i.1 := by rfl
theorem realBlock_injective (D : RealJordanDecomp A) : Function.Injective D.realBlock :=
  fun _ _ h ↦ Fin.ext (by simpa using congrArg Fin.val h)
/-- Block index in `Fin D.numBlocks` of the `j`-th complex block. -/
def complexBlock (D : RealJordanDecomp A) (j : Fin D.kComplex) : Fin D.numBlocks :=
  ⟨D.kReal + j.1, by rw [numBlocks_def]; omega⟩
theorem complexBlock_def (D : RealJordanDecomp A) (j : Fin D.kComplex) :
    D.complexBlock j = ⟨D.kReal + j.1, by rw [numBlocks_def]; omega⟩ := by rfl
@[simp, grind =] theorem val_complexBlock (D : RealJordanDecomp A) (j : Fin D.kComplex) :
    (D.complexBlock j).1 = D.kReal + j.1 := by rfl
theorem complexBlock_injective (D : RealJordanDecomp A) : Function.Injective D.complexBlock :=
  fun _ _ h ↦ Fin.ext (by have hv := congrArg Fin.val h; simp only [val_complexBlock] at hv; omega)
@[simp] theorem realBlock_ne_complexBlock (D : RealJordanDecomp A) (i : Fin D.kReal)
    (j : Fin D.kComplex) : D.realBlock i ≠ D.complexBlock j := fun h ↦ by
  have hv := congrArg Fin.val h; simp only [val_realBlock, val_complexBlock] at hv; omega
/-- Dimension-to-block index map (`eq:i-k-functions`). -/
def blockOfDim (D : RealJordanDecomp A) (r : Fin d) : Fin D.numBlocks :=
  if h : r.1 < D.kReal then ⟨r.1, by rw [numBlocks_def]; omega⟩
  else ⟨D.kReal + (r.1 - D.kReal) / 2, by have := D.dim_eq; rw [numBlocks_def]; omega⟩
theorem blockOfDim_def (D : RealJordanDecomp A) (r : Fin d) :
    D.blockOfDim r = if h : r.1 < D.kReal then ⟨r.1, by rw [numBlocks_def]; omega⟩
      else ⟨D.kReal + (r.1 - D.kReal) / 2, by have := D.dim_eq; rw [numBlocks_def]; omega⟩ := by rfl
@[simp, grind =] theorem blockOfDim_realCol (D : RealJordanDecomp A) (i : Fin D.kReal) :
    D.blockOfDim (D.realCol i) = D.realBlock i := by ext; simp [blockOfDim, i.2]
@[simp, grind =] theorem blockOfDim_complexColFst (D : RealJordanDecomp A) (j : Fin D.kComplex) :
    D.blockOfDim (D.complexColFst j) = D.complexBlock j := by
  ext; have h : ¬ D.kReal + 2 * j.1 < D.kReal := by omega
  simp [blockOfDim, h]
@[simp, grind =] theorem blockOfDim_complexColSnd (D : RealJordanDecomp A) (j : Fin D.kComplex) :
    D.blockOfDim (D.complexColSnd j) = D.complexBlock j := by
  ext; have h : ¬ D.kReal + 2 * j.1 + 1 < D.kReal := by omega
  simp [blockOfDim, h]; omega
/-- Canonical index equivalence `Fin D.kReal ⊕ (Fin D.kComplex × Fin 2) ≃ Fin d`. -/
def dimEquiv (D : RealJordanDecomp A) : Fin D.kReal ⊕ (Fin D.kComplex × Fin 2) ≃ Fin d :=
  mkDimEquiv D.kReal D.kComplex D.dim_eq
theorem dimEquiv_def (D : RealJordanDecomp A) :
    D.dimEquiv = mkDimEquiv D.kReal D.kComplex D.dim_eq := by rfl
@[simp, grind =] theorem dimEquiv_inl (D : RealJordanDecomp A) (i : Fin D.kReal) :
    D.dimEquiv (Sum.inl i) = D.realCol i := by ext; simp [dimEquiv]
@[simp, grind =] theorem dimEquiv_inr_zero (D : RealJordanDecomp A) (j : Fin D.kComplex) :
    D.dimEquiv (Sum.inr (j, 0)) = D.complexColFst j := by ext; simp [dimEquiv]
@[simp, grind =] theorem dimEquiv_inr_one (D : RealJordanDecomp A) (j : Fin D.kComplex) :
    D.dimEquiv (Sum.inr (j, 1)) = D.complexColSnd j := by ext; simp [dimEquiv]
/-- Canonical block equivalence `Fin D.kReal ⊕ Fin D.kComplex ≃ Fin D.numBlocks`. -/
def blockEquiv (D : RealJordanDecomp A) : Fin D.kReal ⊕ Fin D.kComplex ≃ Fin D.numBlocks :=
  finSumFinEquiv.trans (finCongr D.numBlocks_def.symm)
@[simp, grind =] theorem blockEquiv_inl (D : RealJordanDecomp A) (i : Fin D.kReal) :
    D.blockEquiv (Sum.inl i) = D.realBlock i := by ext; simp [blockEquiv, finSumFinEquiv_apply_left]
@[simp, grind =] theorem blockEquiv_inr (D : RealJordanDecomp A) (j : Fin D.kComplex) :
    D.blockEquiv (Sum.inr j) = D.complexBlock j := by
  ext; simp [blockEquiv, finSumFinEquiv_apply_right]

theorem blockOfDim_dimEquiv (D : RealJordanDecomp A)
    (x : Fin D.kReal ⊕ (Fin D.kComplex × Fin 2)) :
    D.blockOfDim (D.dimEquiv x) = D.blockEquiv (x.map id Prod.fst) := by
  rcases x with i | ⟨j, r⟩
  · simp
  · rcases eq_zero_or_one r with rfl | rfl <;> simp

theorem blockOfDim_eq_realBlock_iff (D : RealJordanDecomp A) (r : Fin d) (i : Fin D.kReal) :
    D.blockOfDim r = D.realBlock i ↔ r = D.realCol i := by
  obtain ⟨x, rfl⟩ := D.dimEquiv.surjective r
  rcases x with i' | ⟨j, s⟩
  · simp [D.realBlock_injective.eq_iff, D.realCol_injective.eq_iff]
  · rcases eq_zero_or_one s with rfl | rfl <;> simp [Ne.symm (D.realBlock_ne_complexBlock i j),
      Ne.symm (D.realCol_ne_complexColFst i j), Ne.symm (D.realCol_ne_complexColSnd i j)]

theorem blockOfDim_eq_complexBlock_iff (D : RealJordanDecomp A) (r : Fin d) (j : Fin D.kComplex) :
    D.blockOfDim r = D.complexBlock j ↔ r = D.complexColFst j ∨ r = D.complexColSnd j := by
  obtain ⟨x, rfl⟩ := D.dimEquiv.surjective r
  rcases x with i | ⟨j', s⟩
  · simp [D.realBlock_ne_complexBlock i j, D.realCol_ne_complexColFst i j,
      D.realCol_ne_complexColSnd i j]
  · rcases eq_zero_or_one s with rfl | rfl
    · simp [D.complexBlock_injective.eq_iff, D.complexColFst_injective.eq_iff]
    · simp [D.complexBlock_injective.eq_iff, D.complexColSnd_injective.eq_iff,
        Ne.symm (D.complexColFst_ne_complexColSnd j j')]

theorem blockOfDim_surjective (D : RealJordanDecomp A) : Function.Surjective D.blockOfDim := by
  intro k; obtain ⟨x, rfl⟩ := D.blockEquiv.surjective k
  rcases x with i | j
  · exact ⟨D.realCol i, by simp⟩
  · exact ⟨D.complexColFst j, by simp⟩

/-! ### Basic Matrix Identities and Entrywise Formulas for `jordanMatrix` -/

theorem isUnit_det_Q (D : RealJordanDecomp A) : IsUnit D.Q.det :=
  (isUnit_iff_isUnit_det D.Q).mp D.isUnit_Q
@[simp] theorem mul_Q_inv (D : RealJordanDecomp A) : D.Q * D.Q⁻¹ = 1 :=
  mul_nonsing_inv D.Q D.isUnit_det_Q
@[simp] theorem Q_inv_mul (D : RealJordanDecomp A) : D.Q⁻¹ * D.Q = 1 :=
  nonsing_inv_mul D.Q D.isUnit_det_Q
theorem eq_Q_mul_jordanMatrix_mul_Q_inv (D : RealJordanDecomp A) :
    A = D.Q * D.jordanMatrix * D.Q⁻¹ := D.eq_conj
theorem mul_Q_eq (D : RealJordanDecomp A) : A * D.Q = D.Q * D.jordanMatrix := by
  calc
    A * D.Q = D.Q * D.jordanMatrix * D.Q⁻¹ * D.Q :=
      congrArg (· * D.Q) D.eq_Q_mul_jordanMatrix_mul_Q_inv
    _ = D.Q * D.jordanMatrix * (D.Q⁻¹ * D.Q) := by simp [Matrix.mul_assoc]
    _ = D.Q * D.jordanMatrix := by simp
theorem Q_inv_mul_A_mul_Q (D : RealJordanDecomp A) : D.Q⁻¹ * A * D.Q = D.jordanMatrix := by
  rw [Matrix.mul_assoc, D.mul_Q_eq, ← Matrix.mul_assoc, D.Q_inv_mul, Matrix.one_mul]

@[simp, grind =] theorem jordanMatrix_realCol_realCol (D : RealJordanDecomp A)
    (i₁ i₂ : Fin D.kReal) :
    D.jordanMatrix (D.realCol i₁) (D.realCol i₂) = if i₁ = i₂ then D.realEig i₁ else 0 := by
  rw [← D.dimEquiv_inl i₁, ← D.dimEquiv_inl i₂]
  simp [jordanMatrix, mkJordanMatrix, dimEquiv, diagonal_apply]
@[simp, grind =] theorem jordanMatrix_complexColFst_complexColFst (D : RealJordanDecomp A)
    (j₁ j₂ : Fin D.kComplex) :
    D.jordanMatrix (D.complexColFst j₁) (D.complexColFst j₂) =
      if j₁ = j₂ then D.complexRe j₁ else 0 := by
  rw [← D.dimEquiv_inr_zero j₁, ← D.dimEquiv_inr_zero j₂]
  simp [jordanMatrix, mkJordanMatrix, dimEquiv]
@[simp, grind =] theorem jordanMatrix_complexColFst_complexColSnd (D : RealJordanDecomp A)
    (j₁ j₂ : Fin D.kComplex) :
    D.jordanMatrix (D.complexColFst j₁) (D.complexColSnd j₂) =
      if j₁ = j₂ then -D.complexIm j₁ else 0 := by
  rw [← D.dimEquiv_inr_zero j₁, ← D.dimEquiv_inr_one j₂]
  simp [jordanMatrix, mkJordanMatrix, dimEquiv]
@[simp, grind =] theorem jordanMatrix_complexColSnd_complexColFst (D : RealJordanDecomp A)
    (j₁ j₂ : Fin D.kComplex) :
    D.jordanMatrix (D.complexColSnd j₁) (D.complexColFst j₂) =
      if j₁ = j₂ then D.complexIm j₁ else 0 := by
  rw [← D.dimEquiv_inr_one j₁, ← D.dimEquiv_inr_zero j₂]
  simp [jordanMatrix, mkJordanMatrix, dimEquiv]
@[simp, grind =] theorem jordanMatrix_complexColSnd_complexColSnd (D : RealJordanDecomp A)
    (j₁ j₂ : Fin D.kComplex) :
    D.jordanMatrix (D.complexColSnd j₁) (D.complexColSnd j₂) =
      if j₁ = j₂ then D.complexRe j₁ else 0 := by
  rw [← D.dimEquiv_inr_one j₁, ← D.dimEquiv_inr_one j₂]
  simp [jordanMatrix, mkJordanMatrix, dimEquiv]

theorem jordanMatrix_apply_of_blockOfDim_ne (D : RealJordanDecomp A) {r₁ r₂ : Fin d}
    (hne : D.blockOfDim r₁ ≠ D.blockOfDim r₂) : D.jordanMatrix r₁ r₂ = 0 := by
  obtain ⟨x₁, rfl⟩ := D.dimEquiv.surjective r₁
  obtain ⟨x₂, rfl⟩ := D.dimEquiv.surjective r₂
  rw [blockOfDim_dimEquiv, blockOfDim_dimEquiv, D.blockEquiv.injective.ne_iff] at hne
  rcases x₁ with i₁ | ⟨j₁, s₁⟩ <;> rcases x₂ with i₂ | ⟨j₂, s₂⟩
  · have hi : i₁ ≠ i₂ := fun h ↦ hne (congrArg Sum.inl h); simp [hi]
  · simp [jordanMatrix, mkJordanMatrix, dimEquiv]
  · simp [jordanMatrix, mkJordanMatrix, dimEquiv]
  · have hj : j₁ ≠ j₂ := fun h ↦ hne (congrArg Sum.inr h)
    rcases eq_zero_or_one s₁ with rfl | rfl <;> rcases eq_zero_or_one s₂ with rfl | rfl <;>
      simp [hj]

theorem diagonal_comp_blockOfDim_mul_jordanMatrix (D : RealJordanDecomp A)
    (f : Fin D.numBlocks → ℝ) :
    diagonal (f ∘ D.blockOfDim) * D.jordanMatrix =
      D.jordanMatrix * diagonal (f ∘ D.blockOfDim) := by
  ext r₁ r₂; rw [diagonal_mul, mul_diagonal]
  by_cases h : D.blockOfDim r₁ = D.blockOfDim r₂
  · simp [Function.comp_apply, h, mul_comm]
  · simp [D.jordanMatrix_apply_of_blockOfDim_ne h]

/-! ### Characteristic Polynomial, Separability, Normalization, and Existence -/

/-- Distinctness of all `d` complex eigenvalues in `D`. -/
def HasDistinctEigenvalues (D : RealJordanDecomp A) : Prop :=
  Function.Injective D.realEig ∧ (∀ j, D.complexIm j ≠ 0) ∧
    (∀ j₁ j₂, j₁ ≠ j₂ →
      (D.complexRe j₁ : ℂ) + D.complexIm j₁ * Complex.I ≠
        D.complexRe j₂ + D.complexIm j₂ * Complex.I ∧
      (D.complexRe j₁ : ℂ) + D.complexIm j₁ * Complex.I ≠
        D.complexRe j₂ - D.complexIm j₂ * Complex.I)
theorem hasDistinctEigenvalues_def (D : RealJordanDecomp A) :
    D.HasDistinctEigenvalues = (Function.Injective D.realEig ∧ (∀ j, D.complexIm j ≠ 0) ∧
      (∀ j₁ j₂, j₁ ≠ j₂ →
        (D.complexRe j₁ : ℂ) + D.complexIm j₁ * Complex.I ≠
          D.complexRe j₂ + D.complexIm j₂ * Complex.I ∧
        (D.complexRe j₁ : ℂ) + D.complexIm j₁ * Complex.I ≠
          D.complexRe j₂ - D.complexIm j₂ * Complex.I)) := by rfl
@[simp, grind =] theorem hasDistinctEigenvalues_iff {D : RealJordanDecomp A} :
    D.HasDistinctEigenvalues ↔ Function.Injective D.realEig ∧ (∀ j, D.complexIm j ≠ 0) ∧
      (∀ j₁ j₂, j₁ ≠ j₂ →
        (D.complexRe j₁ : ℂ) + D.complexIm j₁ * Complex.I ≠
          D.complexRe j₂ + D.complexIm j₂ * Complex.I ∧
        (D.complexRe j₁ : ℂ) + D.complexIm j₁ * Complex.I ≠
          D.complexRe j₂ - D.complexIm j₂ * Complex.I) := by rfl
/-- Indexed family of the `d` complex eigenvalues associated with `D`. -/
def eigenvalue (D : RealJordanDecomp A) (r : Fin d) : ℂ :=
  match D.dimEquiv.symm r with
  | Sum.inl i => D.realEig i
  | Sum.inr (j, 0) => (D.complexRe j : ℂ) + D.complexIm j * Complex.I
  | Sum.inr (j, 1) => (D.complexRe j : ℂ) - D.complexIm j * Complex.I

theorem eigenvalue_def (D : RealJordanDecomp A) (r : Fin d) :
    D.eigenvalue r = match D.dimEquiv.symm r with
      | Sum.inl i => D.realEig i
      | Sum.inr (j, 0) => (D.complexRe j : ℂ) + D.complexIm j * Complex.I
      | Sum.inr (j, 1) => (D.complexRe j : ℂ) - D.complexIm j * Complex.I := by rfl

@[simp, grind =] theorem eigenvalue_realCol (D : RealJordanDecomp A) (i : Fin D.kReal) :
    D.eigenvalue (D.realCol i) = D.realEig i := by
  rw [← D.dimEquiv_inl i, eigenvalue_def, Equiv.symm_apply_apply]
@[simp, grind =] theorem eigenvalue_complexColFst (D : RealJordanDecomp A) (j : Fin D.kComplex) :
    D.eigenvalue (D.complexColFst j) = (D.complexRe j : ℂ) + D.complexIm j * Complex.I := by
  rw [← D.dimEquiv_inr_zero j, eigenvalue_def, Equiv.symm_apply_apply]
@[simp, grind =] theorem eigenvalue_complexColSnd (D : RealJordanDecomp A) (j : Fin D.kComplex) :
    D.eigenvalue (D.complexColSnd j) = (D.complexRe j : ℂ) - D.complexIm j * Complex.I := by
  rw [← D.dimEquiv_inr_one j, eigenvalue_def, Equiv.symm_apply_apply]

private lemma charpoly_dampedOscillatorBlock_neg (a b : ℝ) :
    (dampedOscillatorBlock (-a) (-b)).charpoly = (X - C a) ^ 2 + C (b ^ 2) := by
  rw [Matrix.charpoly, Matrix.det_fin_two]
  simp only [charmatrix, scalar_apply, diagonal_apply, Matrix.sub_apply, RingHom.mapMatrix_apply,
    map_apply, Fin.isValue, ↓reduceIte, one_ne_zero, zero_ne_one, dampedOscillatorBlock_zero_zero,
    dampedOscillatorBlock_zero_one, dampedOscillatorBlock_one_zero, dampedOscillatorBlock_one_one,
    neg_neg, zero_sub, map_pow, map_neg]
  ring

private lemma charpoly_modalDampedMatrix_neg {κ : Type*} [Fintype κ] [DecidableEq κ]
    (a b : κ → ℝ) :
    (modalDampedMatrix (fun j ↦ -a j) (fun j ↦ -b j)).charpoly =
      ∏ j : κ, ((X - C (a j)) ^ 2 + C (b j ^ 2)) := by
  let M : κ → Matrix (Fin 2) (Fin 2) ℝ := fun j ↦ dampedOscillatorBlock (-a j) (-b j)
  have hrel : modalDampedMatrix (fun j ↦ -a j) (fun j ↦ -b j) =
      reindex (Equiv.prodComm (Fin 2) κ) (Equiv.prodComm (Fin 2) κ) (blockDiagonal M) := by
    ext ⟨j₁, r₁⟩ ⟨j₂, r₂⟩; by_cases hj : j₁ = j₂ <;> simp [M, hj, blockDiagonal_apply]
  have hcm : (blockDiagonal M).charmatrix = blockDiagonal (fun j ↦ (M j).charmatrix) := by
    ext ⟨r₁, j₁⟩ ⟨r₂, j₂⟩; by_cases hj : j₁ = j₂ <;> by_cases hr : r₁ = r₂ <;>
      simp [charmatrix, scalar_apply, blockDiagonal_apply, hj, hr]
  rw [hrel, charpoly_reindex, Matrix.charpoly, hcm, det_blockDiagonal]
  exact Finset.prod_congr rfl fun j _ ↦ charpoly_dampedOscillatorBlock_neg (a j) (b j)

theorem jordanMatrix_charpoly (D : RealJordanDecomp A) :
    D.jordanMatrix.charpoly = (∏ i : Fin D.kReal, (X - C (D.realEig i))) *
      ∏ j : Fin D.kComplex, ((X - C (D.complexRe j)) ^ 2 + C (D.complexIm j ^ 2)) := by
  rw [jordanMatrix_def, mkJordanMatrix_def, charpoly_reindex, charpoly_fromBlocks_zero₂₁,
    charpoly_diagonal, charpoly_modalDampedMatrix_neg]

theorem charpoly_eq (D : RealJordanDecomp A) :
    A.charpoly = (∏ i : Fin D.kReal, (X - C (D.realEig i))) *
      ∏ j : Fin D.kComplex, ((X - C (D.complexRe j)) ^ 2 + C (D.complexIm j ^ 2)) := by
  have hconj : A.charpoly = D.jordanMatrix.charpoly := by
    conv_lhs => rw [D.eq_Q_mul_jordanMatrix_mul_Q_inv]
    rw [Matrix.charpoly_mul_comm, ← Matrix.mul_assoc, D.Q_inv_mul, Matrix.one_mul]
  rw [hconj, D.jordanMatrix_charpoly]

private lemma map_quad_factor_complex (a b : ℝ) :
    ((X - C a) ^ 2 + C (b ^ 2)).map (algebraMap ℝ ℂ) =
      (X - C ((a : ℂ) + b * Complex.I)) * (X - C ((a : ℂ) - b * Complex.I)) := by
  apply Polynomial.funext; intro z
  simp only [Polynomial.eval_map_algebraMap, Polynomial.aeval_def, Polynomial.eval₂_add,
    Polynomial.eval₂_pow, Polynomial.eval₂_sub, Polynomial.eval₂_X, Polynomial.eval₂_C,
    Complex.coe_algebraMap, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X,
    Polynomial.eval_C]
  have hI2 : (Complex.I : ℂ) ^ 2 = -1 := Complex.I_sq
  have hpow : ((b : ℂ) ^ 2) = ((b ^ 2 : ℝ) : ℂ) := by push_cast; rfl
  rw [← hpow]
  calc
    (z - (a : ℂ)) ^ 2 + (b : ℂ) ^ 2 = (z - (a : ℂ)) ^ 2 - (b : ℂ) ^ 2 * Complex.I ^ 2 := by
      rw [hI2]; ring
    _ = (z - ((a : ℂ) + b * Complex.I)) * (z - ((a : ℂ) - b * Complex.I)) := by ring

theorem map_charpoly_complex_eq_prod_eigenvalue (D : RealJordanDecomp A) :
    A.charpoly.map (algebraMap ℝ ℂ) = ∏ r : Fin d, (X - C (D.eigenvalue r)) := by
  rw [D.charpoly_eq, Polynomial.map_mul, Polynomial.map_prod, Polynomial.map_prod,
    ← D.dimEquiv.prod_comp, Fintype.prod_sum_type]
  congr 1
  · exact Finset.prod_congr rfl fun i _ ↦ by simp [Complex.coe_algebraMap]
  · rw [Fintype.prod_prod_type]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    rw [Fin.prod_univ_two, dimEquiv_inr_zero, dimEquiv_inr_one, eigenvalue_complexColFst,
      eigenvalue_complexColSnd, map_quad_factor_complex]

theorem injective_eigenvalue_iff (D : RealJordanDecomp A) :
    Function.Injective D.eigenvalue ↔ D.HasDistinctEigenvalues := by
  constructor
  · intro hinj
    refine ⟨fun i₁ i₂ h ↦ D.realCol_injective (hinj (by simp [h])),
      fun j hb ↦ D.complexColFst_ne_complexColSnd j j (hinj (by simp [hb])),
      fun j₁ j₂ hj ↦ ⟨fun h ↦ hj (D.complexColFst_injective (hinj (by simpa using h))),
        fun h ↦ D.complexColFst_ne_complexColSnd j₁ j₂ (hinj (by simpa using h))⟩⟩
  · rintro ⟨hinj_real, him_ne, hpair⟩ r₁ r₂ heq
    obtain ⟨x₁, rfl⟩ := D.dimEquiv.surjective r₁; obtain ⟨x₂, rfl⟩ := D.dimEquiv.surjective r₂
    rcases x₁ with i₁ | ⟨j₁, s₁⟩ <;> rcases x₂ with i₂ | ⟨j₂, s₂⟩
    · simp only [dimEquiv_inl, eigenvalue_realCol, Complex.ofReal_inj] at heq; rw [hinj_real heq]
    · exfalso; rcases eq_zero_or_one s₂ with rfl | rfl <;>
        (have him := congrArg Complex.im heq
         simp only [dimEquiv_inl, eigenvalue_realCol, Complex.ofReal_im, dimEquiv_inr_zero,
           eigenvalue_complexColFst, dimEquiv_inr_one, eigenvalue_complexColSnd, Complex.add_im,
           Complex.sub_im, Complex.mul_im, Complex.ofReal_re, Complex.I_im, mul_one, Complex.I_re,
           mul_zero, add_zero, zero_add, zero_sub, zero_eq_neg] at him
         first | exact him_ne j₂ him.symm | exact him_ne j₂ him)
    · exfalso; rcases eq_zero_or_one s₁ with rfl | rfl <;>
        (have him := congrArg Complex.im heq
         simp only [dimEquiv_inl, eigenvalue_realCol, Complex.ofReal_im, dimEquiv_inr_zero,
           eigenvalue_complexColFst, dimEquiv_inr_one, eigenvalue_complexColSnd, Complex.add_im,
           Complex.sub_im, Complex.mul_im, Complex.ofReal_re, Complex.I_im, mul_one, Complex.I_re,
           mul_zero, add_zero, zero_add, zero_sub, neg_eq_zero] at him
         exact him_ne j₁ him)
    · by_cases hj : j₁ = j₂
      · subst hj; rcases eq_zero_or_one s₁ with rfl | rfl <;>
          rcases eq_zero_or_one s₂ with rfl | rfl
        · rfl
        · have him := congrArg Complex.im heq; simp at him
          exact absurd (by linarith : D.complexIm j₁ = 0) (him_ne j₁)
        · have him := congrArg Complex.im heq; simp at him
          exact absurd (by linarith : D.complexIm j₁ = 0) (him_ne j₁)
        · rfl
      · exfalso; rcases eq_zero_or_one s₁ with rfl | rfl <;>
          rcases eq_zero_or_one s₂ with rfl | rfl
        · exact (hpair j₁ j₂ hj).1 (by simpa using heq)
        · exact (hpair j₁ j₂ hj).2 (by simpa using heq)
        · exact (hpair j₂ j₁ (Ne.symm hj)).2 (by simpa using heq.symm)
        · simp only [dimEquiv_inr_one, eigenvalue_complexColSnd] at heq
          have hre : D.complexRe j₁ = D.complexRe j₂ := by
            simpa [Complex.sub_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
              Complex.ofReal_im, Complex.I_im] using congrArg Complex.re heq
          have him : D.complexIm j₁ = D.complexIm j₂ := by
            simpa [Complex.sub_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
              Complex.I_im, Complex.I_re] using congrArg Complex.im heq
          exact (hpair j₁ j₂ hj).1 (by rw [hre, him])

/-- `D.HasDistinctEigenvalues` holds iff `A.charpoly` is separable. -/
theorem hasDistinctEigenvalues_iff_separable (D : RealJordanDecomp A) :
    D.HasDistinctEigenvalues ↔ A.charpoly.Separable := by
  rw [← D.injective_eigenvalue_iff, ← Polynomial.separable_prod_X_sub_C_iff,
    ← D.map_charpoly_complex_eq_prod_eigenvalue, Polynomial.separable_map]
/-- Complex-unit column normalization of `D` (`‖q_i‖² = 1`, `‖u_j‖² + ‖v_j‖² = 1`). -/
def IsComplexUnitNormalized (D : RealJordanDecomp A) : Prop :=
  (∀ i : Fin D.kReal, ∑ r : Fin d, (D.Q r (D.realCol i)) ^ 2 = 1) ∧
    (∀ j : Fin D.kComplex,
      ∑ r : Fin d, ((D.Q r (D.complexColFst j)) ^ 2 + (D.Q r (D.complexColSnd j)) ^ 2) = 1)
theorem isComplexUnitNormalized_def (D : RealJordanDecomp A) :
    D.IsComplexUnitNormalized = ((∀ i : Fin D.kReal, ∑ r : Fin d, (D.Q r (D.realCol i)) ^ 2 = 1) ∧
      (∀ j : Fin D.kComplex,
        ∑ r : Fin d, ((D.Q r (D.complexColFst j)) ^ 2 + (D.Q r (D.complexColSnd j)) ^ 2) = 1)) := by
  rfl
@[simp, grind =] theorem isComplexUnitNormalized_iff {D : RealJordanDecomp A} :
    D.IsComplexUnitNormalized ↔ (∀ i : Fin D.kReal, ∑ r : Fin d, (D.Q r (D.realCol i)) ^ 2 = 1) ∧
      (∀ j : Fin D.kComplex,
        ∑ r : Fin d, ((D.Q r (D.complexColFst j)) ^ 2 + (D.Q r (D.complexColSnd j)) ^ 2) = 1) := by
  rfl

theorem isComplexUnitNormalized_of_mem_orthogonalGroup {D : RealJordanDecomp A}
    (hk : D.kComplex = 0) (hQ : D.Q ∈ Matrix.orthogonalGroup (Fin d) ℝ) :
    D.IsComplexUnitNormalized := by
  have hQtQ : D.Qᵀ * D.Q = 1 := (mem_orthogonalGroup_iff' (Fin d) ℝ).mp hQ
  refine ⟨fun i ↦ ?_, fun j ↦ Fin.elim0 (hk ▸ j)⟩
  simpa [Matrix.mul_apply, sq] using congrFun (congrFun hQtQ (D.realCol i)) (D.realCol i)

end RealJordanDecomp

section Existence

private lemma exists_ker_of_eval_charpoly_field {K : Type*} [Field K] {d : ℕ}
    {M : Matrix (Fin d) (Fin d) K} {μ : K} (hμ : M.charpoly.eval μ = 0) :
    ∃ v : Fin d → K, v ≠ 0 ∧ M *ᵥ v = μ • v := by
  rw [eval_charpoly] at hμ
  have hneg : scalar (Fin d) μ - M = -(M - μ • 1) := by
    ext i j; by_cases hij : i = j <;> simp [hij]
  rw [hneg, det_neg, Fintype.card_fin, mul_eq_zero] at hμ
  obtain ⟨v, hv_ne, hv_ker⟩ :=
    exists_mulVec_eq_zero_iff.mpr (hμ.resolve_left (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)))
  exact ⟨v, hv_ne, sub_eq_zero.mp (by simpa [sub_mulVec, smul_mulVec, one_mulVec] using hv_ker)⟩

private lemma exists_unit_real_eigenvector {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ} {c : ℝ}
    (hc : A.charpoly.eval c = 0) :
    ∃ q : Fin d → ℝ, (∑ r : Fin d, (q r) ^ 2 = 1) ∧ A *ᵥ q = c • q := by
  obtain ⟨v, hv_ne, hv_eig⟩ := exists_ker_of_eval_charpoly_field hc
  have hpos : 0 < ∑ r : Fin d, (v r) ^ 2 := by
    obtain ⟨r₀, hr₀⟩ := Function.ne_iff.mp hv_ne
    exact Finset.sum_pos' (fun _ _ ↦ sq_nonneg _) ⟨r₀, Finset.mem_univ r₀, sq_pos_of_ne_zero hr₀⟩
  let s : ℝ := (Real.sqrt (∑ r : Fin d, (v r) ^ 2))⁻¹
  refine ⟨s • v, ?_, by rw [mulVec_smul, hv_eig, smul_comm]⟩
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum]
  rw [show s ^ 2 = (∑ r : Fin d, (v r) ^ 2)⁻¹ by rw [inv_pow, Real.sq_sqrt hpos.le],
    inv_mul_cancel₀ hpos.ne']

private lemma exists_unit_complex_pair_vectors {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ} {a b : ℝ}
    (hroot : (A.map (algebraMap ℝ ℂ)).charpoly.eval ((a : ℂ) - b * Complex.I) = 0) :
    ∃ u v : Fin d → ℝ, (∑ r : Fin d, ((u r) ^ 2 + (v r) ^ 2) = 1) ∧
      A *ᵥ u = a • u + b • v ∧ A *ᵥ v = (-b) • u + a • v := by
  obtain ⟨z, hz_ne, hz_eig⟩ := exists_ker_of_eval_charpoly_field hroot
  let u₀ : Fin d → ℝ := fun r ↦ (z r).re; let v₀ : Fin d → ℝ := fun r ↦ (z r).im
  have hpos : 0 < ∑ r : Fin d, ((u₀ r) ^ 2 + (v₀ r) ^ 2) := by
    obtain ⟨r₀, hr₀⟩ := Function.ne_iff.mp hz_ne
    refine Finset.sum_pos' (fun _ _ ↦ add_nonneg (sq_nonneg _) (sq_nonneg _))
      ⟨r₀, Finset.mem_univ r₀, ?_⟩
    rcases ne_or_eq (u₀ r₀) 0 with hu | hu
    · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hu) (sq_nonneg _)
    · exact add_pos_of_nonneg_of_pos (sq_nonneg _)
        (sq_pos_of_ne_zero fun hv ↦ hr₀ (Complex.ext hu hv))
  have hu₀_eig : A *ᵥ u₀ = a • u₀ + b • v₀ := by
    ext r; have hre := congrArg Complex.re (congrFun hz_eig r)
    simp only [mulVec, dotProduct, Complex.re_sum, map_apply, Complex.coe_algebraMap,
      Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, Pi.smul_apply,
      smul_eq_mul, Complex.sub_re, Complex.I_re, Complex.I_im, mul_one, Complex.sub_im,
      Complex.mul_im, add_zero, zero_sub, Pi.add_apply] at hre ⊢
    simpa [u₀, v₀] using hre
  have hv₀_eig : A *ᵥ v₀ = (-b) • u₀ + a • v₀ := by
    ext r; have him := congrArg Complex.im (congrFun hz_eig r)
    simp only [mulVec, dotProduct, Complex.im_sum, map_apply, Complex.coe_algebraMap,
      Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero, Pi.smul_apply,
      smul_eq_mul, Complex.sub_re, Complex.mul_re, Complex.I_re, Complex.I_im, mul_one,
      sub_zero, Complex.sub_im, zero_sub, Pi.add_apply, neg_mul] at him ⊢
    linarith [him]
  let s : ℝ := (Real.sqrt (∑ r : Fin d, ((u₀ r) ^ 2 + (v₀ r) ^ 2)))⁻¹
  refine ⟨s • u₀, s • v₀, ?_, by rw [mulVec_smul, hu₀_eig, smul_add, smul_comm s a, smul_comm s b],
    by rw [mulVec_smul, hv₀_eig, smul_add, smul_comm s (-b), smul_comm s a]⟩
  have hcalc : ∑ r : Fin d, ((s * u₀ r) ^ 2 + (s * v₀ r) ^ 2) =
      s ^ 2 * ∑ r : Fin d, ((u₀ r) ^ 2 + (v₀ r) ^ 2) := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun r _ ↦ by ring
  simp only [Pi.smul_apply, smul_eq_mul]
  rw [hcalc, show s ^ 2 = (∑ r : Fin d, ((u₀ r) ^ 2 + (v₀ r) ^ 2))⁻¹ by
    rw [inv_pow, Real.sq_sqrt hpos.le], inv_mul_cancel₀ hpos.ne']

private lemma aeval_star_real (p : ℝ[X]) (z : ℂ) :
    Polynomial.aeval (star z) p = star (Polynomial.aeval z p) := by
  induction p using Polynomial.induction_on' with
  | add f g hf hg => rw [map_add, map_add, star_add, hf, hg]
  | monomial n a => simp [aeval_monomial, Complex.coe_algebraMap]

private lemma star_mem_roots_map_real {p : ℝ[X]} (hp : p ≠ 0) {z : ℂ}
    (hz : z ∈ (p.map (algebraMap ℝ ℂ)).roots) :
    star z ∈ (p.map (algebraMap ℝ ℂ)).roots := by
  have hpC : p.map (algebraMap ℝ ℂ) ≠ 0 := Polynomial.map_ne_zero hp
  rw [mem_roots hpC, IsRoot.def, Polynomial.eval_map_algebraMap] at hz ⊢
  rw [aeval_star_real, hz, star_zero]

private lemma complex_pair_hasEigenvector {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ}
    {a b : ℝ} {u v : Fin d → ℝ}
    (huv : ∑ r : Fin d, ((u r) ^ 2 + (v r) ^ 2) = 1)
    (hu : A *ᵥ u = a • u + b • v) (hv : A *ᵥ v = (-b) • u + a • v) :
    Module.End.HasEigenvector (((algebraMap ℝ ℂ).mapMatrix A).mulVecLin)
      ((a : ℂ) - b * Complex.I) (fun r ↦ (u r : ℂ) + (v r : ℂ) * Complex.I) := by
  rw [Module.End.hasEigenvector_iff, Module.End.mem_eigenspace_iff]
  refine ⟨?_, fun h0 ↦ ?_⟩
  · ext r
    have huC : ∑ k, (A r k : ℂ) * (u k : ℂ) = (a : ℂ) * u r + (b : ℂ) * v r := by
      exact_mod_cast congrFun hu r
    have hvC : ∑ k, (A r k : ℂ) * (v k : ℂ) = -(b : ℂ) * u r + (a : ℂ) * v r := by
      exact_mod_cast congrFun hv r
    simp only [mulVecLin_apply, mulVec, dotProduct, Pi.smul_apply, smul_eq_mul,
      RingHom.mapMatrix_apply, map_apply, Complex.coe_algebraMap]
    calc
      ∑ k, (A r k : ℂ) * ((u k : ℂ) + (v k : ℂ) * Complex.I) =
          (∑ k, (A r k : ℂ) * u k) + (∑ k, (A r k : ℂ) * v k) * Complex.I := by
        rw [Finset.sum_mul, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun k _ ↦ by ring
      _ = ((a : ℂ) - b * Complex.I) * ((u r : ℂ) + (v r : ℂ) * Complex.I) := by
        rw [huC, hvC]
        have hI2 : (Complex.I : ℂ) ^ 2 = -1 := Complex.I_sq
        calc
          ((a : ℂ) * u r + (b : ℂ) * v r) + (-(b : ℂ) * u r + (a : ℂ) * v r) * Complex.I =
              ((a : ℂ) * u r - (b : ℂ) * v r * Complex.I ^ 2) +
                ((a : ℂ) * v r - (b : ℂ) * u r) * Complex.I := by rw [hI2]; ring
          _ = ((a : ℂ) - b * Complex.I) * ((u r : ℂ) + (v r : ℂ) * Complex.I) := by ring
  · have hsq : ∑ r : Fin d, ((u r) ^ 2 + (v r) ^ 2) = 0 := Finset.sum_eq_zero fun r _ ↦ by
      have hre := congrArg Complex.re (congrFun h0 r)
      have him := congrArg Complex.im (congrFun h0 r)
      simp at hre him; simp [hre, him]
    linarith [huv]

/-- Existence of a complex-unit normalized real Jordan decomposition when `A.charpoly.Separable`. -/
theorem exists_realJordanDecomp_of_separable {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ}
    (hsep : A.charpoly.Separable) :
    ∃ D : RealJordanDecomp A, D.HasDistinctEigenvalues ∧ D.IsComplexUnitNormalized := by
  classical
  let p : ℝ[X] := A.charpoly; have hp_ne : p ≠ 0 := (charpoly_monic A).ne_zero
  let pC : ℂ[X] := p.map (algebraMap ℝ ℂ)
  let R : Finset ℂ := pC.roots.toFinset
  have hR_card : R.card = d := by
    rw [Multiset.toFinset_card_of_nodup (Polynomial.nodup_roots hsep.map),
      ← (IsAlgClosed.splits pC).natDegree_eq_card_roots,
      (charpoly_monic A).natDegree_map (algebraMap ℝ ℂ), charpoly_natDegree_eq_dim,
      Fintype.card_fin]
  let R_real := R.filter fun z ↦ z.im = 0; let R_pos := R.filter fun z ↦ 0 < z.im
  let R_neg := R.filter fun z ↦ z.im < 0
  have hneg_card : R_neg.card = R_pos.card := by
    refine Finset.card_bij (fun z _ ↦ star z) ?_ (fun _ _ _ _ h ↦ star_injective h) ?_
    · intro z hz; simp only [R_neg, R_pos, Finset.mem_filter, R, Multiset.mem_toFinset] at hz ⊢
      exact ⟨star_mem_roots_map_real hp_ne hz.1, by simpa using hz.2⟩
    · intro w hw; refine ⟨star w, ?_, star_star w⟩
      simp only [R_neg, R_pos, Finset.mem_filter, R, Multiset.mem_toFinset] at hw ⊢
      exact ⟨star_mem_roots_map_real hp_ne hw.1, by simpa using hw.2⟩
  have hpart : R = R_real ∪ (R_pos ∪ R_neg) := by
    ext z; simp only [R_real, R_pos, R_neg, Finset.mem_union, Finset.mem_filter]
    refine ⟨fun hz ↦ ?_, fun h ↦ by rcases h with ⟨hz, _⟩ | ⟨hz, _⟩ | ⟨hz, _⟩ <;> exact hz⟩
    rcases lt_trichotomy z.im 0 with hlt | heq | hgt
    · exact Or.inr (Or.inr ⟨hz, hlt⟩)
    · exact Or.inl ⟨hz, heq⟩
    · exact Or.inr (Or.inl ⟨hz, hgt⟩)
  have hdisj1 : Disjoint R_real (R_pos ∪ R_neg) := Finset.disjoint_left.mpr fun z h1 h2 ↦ by
    simp only [R_real, R_pos, R_neg, Finset.mem_union, Finset.mem_filter] at h1 h2
    rcases h2 with ⟨_, h⟩ | ⟨_, h⟩ <;> linarith [h1.2]
  have hdisj2 : Disjoint R_pos R_neg := Finset.disjoint_left.mpr fun z h1 h2 ↦ by
    simp only [R_pos, R_neg, Finset.mem_filter] at h1 h2; linarith [h1.2, h2.2]
  let kReal := R_real.card; let kComplex := R_pos.card
  have hdim : kReal + 2 * kComplex = d := by
    have hc := congrArg Finset.card hpart
    rw [hR_card, Finset.card_union_of_disjoint hdisj1, Finset.card_union_of_disjoint hdisj2,
      hneg_card] at hc; omega
  let eReal : Fin kReal ≃ R_real := R_real.equivFin.symm
  let ePos : Fin kComplex ≃ R_pos := R_pos.equivFin.symm
  let realEig : Fin kReal → ℝ := fun i ↦ (eReal i).1.re
  let complexRe : Fin kComplex → ℝ := fun j ↦ (ePos j).1.re
  let complexIm : Fin kComplex → ℝ := fun j ↦ (ePos j).1.im
  have hreal_root : ∀ i : Fin kReal, A.charpoly.eval (realEig i) = 0 := fun i ↦ by
    have hi := (eReal i).2; simp only [R_real, Finset.mem_filter, R, Multiset.mem_toFinset] at hi
    have hcoe : ((realEig i : ℂ)) = (eReal i).1 := Complex.ext rfl hi.2.symm
    have hev : pC.eval (realEig i : ℂ) = 0 := hcoe ▸ isRoot_of_mem_roots hi.1
    rw [show pC = A.charpoly.map (algebraMap ℝ ℂ) from rfl, Polynomial.eval_map_algebraMap,
      show (realEig i : ℂ) = algebraMap ℝ ℂ (realEig i) from rfl,
      Polynomial.aeval_algebraMap_apply, Complex.coe_algebraMap, Complex.ofReal_eq_zero] at hev
    exact hev
  have hcomp_root : ∀ j : Fin kComplex,
      (A.map (algebraMap ℝ ℂ)).charpoly.eval ((complexRe j : ℂ) - complexIm j * Complex.I) = 0 :=
    fun j ↦ by
      have hj := (ePos j).2; simp only [R_pos, Finset.mem_filter, R, Multiset.mem_toFinset] at hj
      have hstar : star (ePos j).1 ∈ pC.roots := star_mem_roots_map_real hp_ne hj.1
      have hstar_eq : star (ePos j).1 = (complexRe j : ℂ) - complexIm j * Complex.I := by
        apply Complex.ext <;> simp [complexRe, complexIm]
      rw [Matrix.charpoly_map]; exact hstar_eq ▸ isRoot_of_mem_roots hstar
  choose qVec hq_norm hq_eig using fun i ↦ exists_unit_real_eigenvector (hreal_root i)
  choose uVec vVec huv_norm hu_eig hv_eig using
    fun j ↦ exists_unit_complex_pair_vectors (hcomp_root j)
  let eDim := RealJordanDecomp.mkDimEquiv kReal kComplex hdim
  let Q : Matrix (Fin d) (Fin d) ℝ := Matrix.of fun r s ↦
    match eDim.symm s with
    | Sum.inl i => qVec i r
    | Sum.inr (j, 0) => uVec j r
    | Sum.inr (j, 1) => vVec j r
  have hQ_inl (r : Fin d) (i : Fin kReal) : Q r (eDim (Sum.inl i)) = qVec i r := by simp [Q]
  have hQ_inr0 (r : Fin d) (j : Fin kComplex) : Q r (eDim (Sum.inr (j, 0))) = uVec j r := by
    simp [Q]
  have hQ_inr1 (r : Fin d) (j : Fin kComplex) : Q r (eDim (Sum.inr (j, 1))) = vVec j r := by
    simp [Q]
  let J := RealJordanDecomp.mkJordanMatrix kReal kComplex hdim realEig complexRe complexIm
  have hAQ : A * Q = Q * J := by
    ext r s; obtain ⟨x, rfl⟩ := eDim.surjective s
    rcases x with i | ⟨j, t⟩
    · rw [show (A * Q) r (eDim (Sum.inl i)) = (A *ᵥ qVec i) r by
        simp [Matrix.mul_apply, mulVec, dotProduct, hQ_inl]]
      rw [show (Q * J) r (eDim (Sum.inl i)) = realEig i * qVec i r by
        rw [Matrix.mul_apply, ← eDim.sum_comp, Fintype.sum_sum_type]
        simp [J, RealJordanDecomp.mkJordanMatrix, eDim, diagonal_apply, hQ_inl, mul_comm]]
      rw [hq_eig i, Pi.smul_apply, smul_eq_mul]
    · rcases eq_zero_or_one t with rfl | rfl
      · rw [show (A * Q) r (eDim (Sum.inr (j, 0))) = (A *ᵥ uVec j) r by
          simp [Matrix.mul_apply, mulVec, dotProduct, hQ_inr0]]
        rw [show (Q * J) r (eDim (Sum.inr (j, 0))) =
            complexRe j * uVec j r + complexIm j * vVec j r by
          rw [Matrix.mul_apply, ← eDim.sum_comp, Fintype.sum_sum_type]
          simp only [J, RealJordanDecomp.mkJordanMatrix, eDim, reindex_apply,
            Equiv.symm_apply_apply, submatrix_apply, fromBlocks_apply₁₂, Matrix.zero_apply,
            mul_zero, Finset.sum_const_zero, zero_add, fromBlocks_apply₂₂, Fintype.sum_prod_type,
            modalDampedMatrix_apply, mul_ite, Fin.sum_univ_two, Fin.isValue,
            dampedOscillatorBlock_zero_zero, neg_neg, dampedOscillatorBlock_one_zero]
          rw [Finset.sum_eq_single j]
          · simp only [↓reduceIte]; rw [show Q r ((RealJordanDecomp.mkDimEquiv kReal kComplex hdim)
              (Sum.inr (j, 0))) = uVec j r from hQ_inr0 r j, show Q r ((RealJordanDecomp.mkDimEquiv
              kReal kComplex hdim) (Sum.inr (j, 1))) = vVec j r from hQ_inr1 r j]; ring
          · intro b _ hb; simp [hb]
          · intro hj; exact absurd (Finset.mem_univ j) hj]
        rw [hu_eig j, Pi.add_apply, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
      · rw [show (A * Q) r (eDim (Sum.inr (j, 1))) = (A *ᵥ vVec j) r by
          simp [Matrix.mul_apply, mulVec, dotProduct, hQ_inr1]]
        rw [show (Q * J) r (eDim (Sum.inr (j, 1))) =
            -complexIm j * uVec j r + complexRe j * vVec j r by
          rw [Matrix.mul_apply, ← eDim.sum_comp, Fintype.sum_sum_type]
          simp only [J, RealJordanDecomp.mkJordanMatrix, eDim, reindex_apply,
            Equiv.symm_apply_apply, submatrix_apply, fromBlocks_apply₁₂, Matrix.zero_apply,
            mul_zero, Finset.sum_const_zero, zero_add, fromBlocks_apply₂₂, Fintype.sum_prod_type,
            modalDampedMatrix_apply, mul_ite, Fin.sum_univ_two, Fin.isValue,
            dampedOscillatorBlock_zero_one, dampedOscillatorBlock_one_one, neg_neg]
          rw [Finset.sum_eq_single j]
          · simp only [↓reduceIte]; rw [show Q r ((RealJordanDecomp.mkDimEquiv kReal kComplex hdim)
              (Sum.inr (j, 0))) = uVec j r from hQ_inr0 r j, show Q r ((RealJordanDecomp.mkDimEquiv
              kReal kComplex hdim) (Sum.inr (j, 1))) = vVec j r from hQ_inr1 r j]; ring
          · intro b _ hb; simp [hb]
          · intro hj; exact absurd (Finset.mem_univ j) hj]
        rw [hv_eig j, Pi.add_apply, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
  have hQ_unit : IsUnit Q := by
    rw [isUnit_iff_isUnit_det, isUnit_iff_ne_zero]; intro hdet0
    let AC : Matrix (Fin d) (Fin d) ℂ := (algebraMap ℝ ℂ).mapMatrix A
    let QC : Matrix (Fin d) (Fin d) ℂ := (algebraMap ℝ ℂ).mapMatrix Q
    have hQC_det : QC.det = 0 := by rw [← RingHom.map_det, hdet0, map_zero]
    let B2 : Matrix (Fin 2) (Fin 2) ℂ :=
      Matrix.of fun | 0, 0 => 1 | 0, 1 => 1 | 1, 0 => Complex.I | 1, 1 => -Complex.I
    let T : Matrix (Fin d) (Fin d) ℂ := reindex eDim eDim
      (fromBlocks (1 : Matrix (Fin kReal) (Fin kReal) ℂ) 0 0
        (Matrix.of fun (p q : Fin kComplex × Fin 2) ↦ if p.1 = q.1 then B2 p.2 q.2 else 0))
    let M : Matrix (Fin d) (Fin d) ℂ := QC * T
    have hM_det : M.det = 0 := by rw [det_mul, hQC_det, zero_mul]
    let μ : Fin d → ℂ := fun s ↦ match eDim.symm s with
      | Sum.inl i => realEig i
      | Sum.inr (j, 0) => (complexRe j : ℂ) - complexIm j * Complex.I
      | Sum.inr (j, 1) => (complexRe j : ℂ) + complexIm j * Complex.I
    have hμ_inj : Function.Injective μ := by
      intro s₁ s₂ hμeq; obtain ⟨x₁, rfl⟩ := eDim.surjective s₁
      obtain ⟨x₂, rfl⟩ := eDim.surjective s₂
      have him_pos : ∀ j : Fin kComplex, 0 < complexIm j := fun j ↦ by
        have hj := (ePos j).2; simp only [R_pos, Finset.mem_filter] at hj; exact hj.2
      rcases x₁ with i₁ | ⟨j₁, t₁⟩ <;> rcases x₂ with i₂ | ⟨j₂, t₂⟩
      · simp only [μ, Equiv.symm_apply_apply, Complex.ofReal_inj] at hμeq
        rw [eReal.injective (Subtype.ext (Complex.ext hμeq (by
          have h1 := (eReal i₁).2; have h2 := (eReal i₂).2
          simp only [R_real, Finset.mem_filter] at h1 h2; rw [h1.2, h2.2])))]
      · exfalso; rcases eq_zero_or_one t₂ with rfl | rfl <;>
          (have him := congrArg Complex.im hμeq; simp [μ] at him; linarith [him_pos j₂])
      · exfalso; rcases eq_zero_or_one t₁ with rfl | rfl <;>
          (have him := congrArg Complex.im hμeq; simp [μ] at him; linarith [him_pos j₁])
      · rcases eq_zero_or_one t₁ with rfl | rfl <;> rcases eq_zero_or_one t₂ with rfl | rfl
        · simp only [μ, Equiv.symm_apply_apply] at hμeq
          have hre : complexRe j₁ = complexRe j₂ := by
            simpa [Complex.sub_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
              Complex.ofReal_im, Complex.I_im] using congrArg Complex.re hμeq
          have him : complexIm j₁ = complexIm j₂ := by
            simpa [Complex.sub_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
              Complex.I_im, Complex.I_re] using congrArg Complex.im hμeq
          rw [ePos.injective (Subtype.ext (Complex.ext hre him))]
        · exfalso; have him := congrArg Complex.im hμeq; simp [μ] at him
          linarith [him_pos j₁, him_pos j₂]
        · exfalso; have him := congrArg Complex.im hμeq; simp [μ] at him
          linarith [him_pos j₁, him_pos j₂]
        · simp only [μ, Equiv.symm_apply_apply] at hμeq
          have hre : complexRe j₁ = complexRe j₂ := by
            simpa [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
              Complex.ofReal_im, Complex.I_im] using congrArg Complex.re hμeq
          have him : complexIm j₁ = complexIm j₂ := by
            simpa [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
              Complex.I_im, Complex.I_re] using congrArg Complex.im hμeq
          rw [ePos.injective (Subtype.ext (Complex.ext hre him))]
    let fC : Module.End ℂ (Fin d → ℂ) := AC.mulVecLin
    have hM_eig : ∀ s : Fin d, fC.HasEigenvector (μ s) (M.col s) := by
      intro s; obtain ⟨x, rfl⟩ := eDim.surjective s
      rcases x with i | ⟨j, t⟩
      · rw [Module.End.hasEigenvector_iff, Module.End.mem_eigenspace_iff]
        have hcol : M.col (eDim (Sum.inl i)) = fun r ↦ (qVec i r : ℂ) := by
          ext r; rw [col_apply, show M r (eDim (Sum.inl i)) = ∑ k, QC r k * T k (eDim (Sum.inl i))
            from Matrix.mul_apply, ← eDim.sum_comp, Fintype.sum_sum_type]
          simp [T, QC, Complex.coe_algebraMap, hQ_inl, Matrix.one_apply]
        rw [hcol]; refine ⟨?_, fun h0 ↦ ?_⟩
        · ext r; simpa [fC, AC, μ, mulVec, dotProduct, Complex.coe_algebraMap] using
            congrArg (algebraMap ℝ ℂ) (congrFun (hq_eig i) r)
        · have hsq : ∑ r : Fin d, (qVec i r) ^ 2 = 0 := Finset.sum_eq_zero fun r _ ↦ by
            rw [Complex.ofReal_eq_zero.mp (congrFun h0 r), sq, mul_zero]
          linarith [hq_norm i]
      · rcases eq_zero_or_one t with rfl | rfl
        · have hcol : M.col (eDim (Sum.inr (j, 0))) =
              fun r ↦ (uVec j r : ℂ) + (vVec j r : ℂ) * Complex.I := by
            ext r; rw [col_apply, show M r (eDim (Sum.inr (j, 0))) =
              ∑ k, QC r k * T k (eDim (Sum.inr (j, 0))) from Matrix.mul_apply,
              ← eDim.sum_comp, Fintype.sum_sum_type]
            simp [T, B2, Fintype.sum_prod_type, Fin.sum_univ_two, QC, Complex.coe_algebraMap,
              hQ_inr0, hQ_inr1]
          rw [hcol, show μ (eDim (Sum.inr (j, 0))) = (complexRe j : ℂ) - complexIm j * Complex.I
            by simp [μ]]
          exact complex_pair_hasEigenvector (huv_norm j) (hu_eig j) (hv_eig j)
        · have hcol : M.col (eDim (Sum.inr (j, 1))) =
              fun r ↦ (uVec j r : ℂ) + ((-vVec j) r : ℂ) * Complex.I := by
            ext r; rw [col_apply, show M r (eDim (Sum.inr (j, 1))) =
              ∑ k, QC r k * T k (eDim (Sum.inr (j, 1))) from Matrix.mul_apply,
              ← eDim.sum_comp, Fintype.sum_sum_type]
            simp [T, B2, Fintype.sum_prod_type, Fin.sum_univ_two, QC, Complex.coe_algebraMap,
              hQ_inr0, hQ_inr1]
          have hnorm' : ∑ r : Fin d, ((uVec j r) ^ 2 + ((-vVec j) r) ^ 2) = 1 := by
            simpa using huv_norm j
          have hu' : A *ᵥ uVec j = complexRe j • uVec j + (-complexIm j) • (-vVec j) := by
            simpa using hu_eig j
          have hv' : A *ᵥ (-vVec j) = (- -complexIm j) • uVec j + complexRe j • (-vVec j) := by
            rw [mulVec_neg, hv_eig j]; ext r; simp only [Pi.neg_apply, Pi.add_apply, Pi.smul_apply,
              smul_eq_mul, neg_neg]; ring
          rw [hcol, show μ (eDim (Sum.inr (j, 1))) = (complexRe j : ℂ) - (-complexIm j : ℝ) *
            Complex.I by simp [μ, sub_eq_add_neg]]
          exact complex_pair_hasEigenvector hnorm' hu' hv'
    have hlin : LinearIndependent ℂ M.col :=
      fC.eigenvectors_linearIndependent' μ hμ_inj M.col hM_eig
    obtain ⟨v, hv_ne, hv0⟩ := exists_mulVec_eq_zero_iff.mpr hM_det
    exact hv_ne (mulVec_injective_iff.mpr hlin (hv0.trans (mulVec_zero M).symm))
  let D : RealJordanDecomp A :=
    { kReal := kReal, kComplex := kComplex, dim_eq := hdim, realEig := realEig,
      complexRe := complexRe, complexIm := complexIm, Q := Q, isUnit_Q := hQ_unit,
      eq_conj := by rw [← hAQ, Matrix.mul_assoc, mul_nonsing_inv Q ((isUnit_iff_isUnit_det Q).mp
        hQ_unit), Matrix.mul_one] }
  refine ⟨D, D.hasDistinctEigenvalues_iff_separable.mpr hsep, ⟨fun i ↦ ?_, fun j ↦ ?_⟩⟩
  · have hcol : D.realCol i = eDim (Sum.inl i) := by ext; simp [D, eDim]
    simpa [D, hcol, hQ_inl] using hq_norm i
  · have hcol0 : D.complexColFst j = eDim (Sum.inr (j, 0)) := by ext; simp [D, eDim]
    have hcol1 : D.complexColSnd j = eDim (Sum.inr (j, 1)) := by ext; simp [D, eDim]
    simpa [D, hcol0, hcol1, hQ_inr0, hQ_inr1] using huv_norm j

/-- Every real symmetric matrix admits an orthogonal purely real Jordan decomposition. -/
theorem exists_orthogonal_realJordanDecomp_of_isSymm {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ}
    (hSymm : A.IsSymm) :
    ∃ D : RealJordanDecomp A,
      D.kComplex = 0 ∧ D.Q ∈ Matrix.orthogonalGroup (Fin d) ℝ ∧ D.IsComplexUnitNormalized := by
  have hH : A.IsHermitian := by rw [IsHermitian, conjTranspose_eq_transpose_of_trivial]; exact hSymm
  let U := hH.eigenvectorUnitary; let Q : Matrix (Fin d) (Fin d) ℝ := U.1
  have hQ_orth : Q ∈ Matrix.orthogonalGroup (Fin d) ℝ := by
    rw [mem_orthogonalGroup_iff]; have hU := (mem_unitaryGroup_iff).mp U.2
    rwa [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] at hU
  have hQ_unit : IsUnit Q := by
    have hQt : Q * Qᵀ = 1 := (mem_orthogonalGroup_iff _ _).mp hQ_orth
    rw [isUnit_iff_isUnit_det]; exact IsUnit.of_mul_eq_one Qᵀ.det (by rw [← det_mul, hQt, det_one])
  have hQ_inv : Q⁻¹ = Qᵀ := Matrix.inv_eq_right_inv ((mem_orthogonalGroup_iff _ _).mp hQ_orth)
  have hspec := hH.spectral_theorem; rw [Unitary.conjStarAlgAut_apply] at hspec
  have hstarU : (star U.1 : Matrix (Fin d) (Fin d) ℝ) = Q⁻¹ := by
    rw [hQ_inv, star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial]
  have hd0 : d + 2 * 0 = d := by omega
  let e0 := RealJordanDecomp.mkDimEquiv d 0 hd0
  have hJ_eq : RealJordanDecomp.mkJordanMatrix d 0 hd0 hH.eigenvalues Fin.elim0 Fin.elim0 =
      diagonal hH.eigenvalues := by
    ext r₁ r₂; obtain ⟨x₁, rfl⟩ := e0.surjective r₁; obtain ⟨x₂, rfl⟩ := e0.surjective r₂
    rcases x₁ with i₁ | ⟨j₁, _⟩
    · rcases x₂ with i₂ | ⟨j₂, _⟩
      · have h1 : e0 (Sum.inl i₁) = i₁ := by ext; simp [e0]
        have h2 : e0 (Sum.inl i₂) = i₂ := by ext; simp [e0]
        rw [RealJordanDecomp.mkJordanMatrix_def, reindex_apply, submatrix_apply,
          Equiv.symm_apply_apply, Equiv.symm_apply_apply, fromBlocks_apply₁₁, h1, h2]
      · exact Fin.elim0 j₂
    · exact Fin.elim0 j₁
  let D : RealJordanDecomp A :=
    { kReal := d, kComplex := 0, dim_eq := hd0, realEig := hH.eigenvalues,
      complexRe := Fin.elim0, complexIm := Fin.elim0, Q := Q, isUnit_Q := hQ_unit,
      eq_conj := by rw [hJ_eq, ← hstarU]; simpa [Q, Function.comp_def] using hspec }
  exact ⟨D, rfl, hQ_orth, D.isComplexUnitNormalized_of_mem_orthogonalGroup rfl hQ_orth⟩
end Existence

/-! ### Block Invariant Subspaces and Complete Lattice Decomposition -/

namespace RealJordanDecomp

variable {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ}

/-- Coordinate block subspace of `Fin d → ℝ` for block `k : Fin D.numBlocks`. -/
def coordBlockSubspace (D : RealJordanDecomp A) (k : Fin D.numBlocks) :
    Submodule ℝ (Fin d → ℝ) :=
  Submodule.span ℝ {v : Fin d → ℝ | ∃ r : Fin d, D.blockOfDim r = k ∧ v = Pi.single r 1}
theorem coordBlockSubspace_def (D : RealJordanDecomp A) (k : Fin D.numBlocks) :
    D.coordBlockSubspace k =
      Submodule.span ℝ {v : Fin d → ℝ | ∃ r : Fin d, D.blockOfDim r = k ∧ v = Pi.single r 1} := by
  rfl
theorem mem_coordBlockSubspace_iff {D : RealJordanDecomp A} {k : Fin D.numBlocks}
    {x : Fin d → ℝ} : x ∈ D.coordBlockSubspace k ↔ ∀ r : Fin d, D.blockOfDim r ≠ k → x r = 0 := by
  constructor
  · intro hx; refine Submodule.span_induction ?_ (fun _ _ ↦ rfl)
      (fun _ _ _ _ hx hy r hr ↦ by simp [hx r hr, hy r hr])
      (fun _ _ _ hx r hr ↦ by simp [hx r hr]) hx
    rintro v ⟨s, hsk, rfl⟩ r hr; simp [show r ≠ s from fun h ↦ hr (h ▸ hsk)]
  · intro hx
    have hx_eq : x = ∑ r ∈ Finset.univ.filter (fun r ↦ D.blockOfDim r = k),
        x r • Pi.single r (1 : ℝ) := by
      ext r; rw [Finset.sum_apply]
      by_cases hr : D.blockOfDim r = k
      · rw [Finset.sum_eq_single r]
        · simp
        · intro s _ hsr; simp [hsr.symm]
        · intro hmem; exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ r, hr⟩) hmem
      · rw [hx r hr, Finset.sum_eq_zero]
        intro s hs; simp [show r ≠ s from fun h ↦ hr (h ▸ (Finset.mem_filter.mp hs).2)]
    rw [hx_eq]; refine Submodule.sum_mem _ fun r hr ↦ Submodule.smul_mem _ _
      (Submodule.subset_span ⟨r, (Finset.mem_filter.mp hr).2, rfl⟩)
/-- The `k`-th `A`-invariant block subspace `L_k` spanned by columns of `D.Q` in block `k`. -/
def blockSubspace (D : RealJordanDecomp A) (k : Fin D.numBlocks) : Submodule ℝ (Fin d → ℝ) :=
  Submodule.map D.Q.mulVecLin (D.coordBlockSubspace k)
theorem blockSubspace_def (D : RealJordanDecomp A) (k : Fin D.numBlocks) :
    D.blockSubspace k = Submodule.map D.Q.mulVecLin (D.coordBlockSubspace k) := by rfl
theorem blockSubspace_realBlock (D : RealJordanDecomp A) (i : Fin D.kReal) :
    D.blockSubspace (D.realBlock i) = Submodule.span ℝ {D.Q.col (D.realCol i)} := by
  rw [blockSubspace_def, coordBlockSubspace_def, Submodule.map_span]
  congr 1; ext w; simp only [Set.mem_image, Set.mem_ofPred_eq, mulVecLin_apply]
  constructor
  · rintro ⟨v, ⟨r, hr, rfl⟩, rfl⟩; rw [D.blockOfDim_eq_realBlock_iff] at hr; subst hr; ext s; simp
  · rintro rfl; exact ⟨Pi.single (D.realCol i) 1, ⟨D.realCol i, by simp, rfl⟩, by ext s; simp⟩
theorem blockSubspace_complexBlock (D : RealJordanDecomp A) (j : Fin D.kComplex) :
    D.blockSubspace (D.complexBlock j) =
      Submodule.span ℝ {D.Q.col (D.complexColFst j), D.Q.col (D.complexColSnd j)} := by
  rw [blockSubspace_def, coordBlockSubspace_def, Submodule.map_span]
  congr 1; ext w; simp only [Set.mem_image, Set.mem_ofPred_eq, mulVecLin_apply, Set.mem_insert_iff,
    Set.mem_singleton_iff]
  constructor
  · rintro ⟨v, ⟨r, hr, rfl⟩, rfl⟩; rw [D.blockOfDim_eq_complexBlock_iff] at hr
    rcases hr with rfl | rfl
    · left; ext s; simp
    · right; ext s; simp
  · rintro (rfl | rfl)
    · exact ⟨Pi.single (D.complexColFst j) 1, ⟨D.complexColFst j, by simp, rfl⟩, by ext s; simp⟩
    · exact ⟨Pi.single (D.complexColSnd j) 1, ⟨D.complexColSnd j, by simp, rfl⟩, by ext s; simp⟩
/-- Linear equivalence given by left multiplication by `D.Q`. -/
def qLinearEquiv (D : RealJordanDecomp A) : (Fin d → ℝ) ≃ₗ[ℝ] (Fin d → ℝ) where
  toLinearMap := D.Q.mulVecLin
  invFun := fun x ↦ D.Q⁻¹ *ᵥ x
  left_inv x := by dsimp; rw [mulVec_mulVec, D.Q_inv_mul, one_mulVec]
  right_inv x := by dsimp; rw [mulVec_mulVec, D.mul_Q_inv, one_mulVec]
@[simp, grind =] theorem qLinearEquiv_apply (D : RealJordanDecomp A) (x : Fin d → ℝ) :
    D.qLinearEquiv x = D.Q *ᵥ x := by simp [qLinearEquiv]
@[simp, grind =] theorem qLinearEquiv_symm_apply (D : RealJordanDecomp A) (x : Fin d → ℝ) :
    D.qLinearEquiv.symm x = D.Q⁻¹ *ᵥ x := by simp [qLinearEquiv]
theorem coe_qLinearEquiv (D : RealJordanDecomp A) :
    (D.qLinearEquiv : (Fin d → ℝ) →ₗ[ℝ] (Fin d → ℝ)) = D.Q.mulVecLin := by ext x r; simp
theorem blockSubspace_eq_map_qLinearEquiv (D : RealJordanDecomp A) (k : Fin D.numBlocks) :
    D.blockSubspace k = (D.coordBlockSubspace k).map D.qLinearEquiv.toLinearMap := by
  rw [blockSubspace_def, coe_qLinearEquiv]
theorem qLinearEquiv_symm_conj (D : RealJordanDecomp A) :
    D.qLinearEquiv.symm.conj A.mulVecLin = D.jordanMatrix.mulVecLin := by
  ext x r; simp [LinearEquiv.conj_apply, mulVec_mulVec, ← D.Q_inv_mul_A_mul_Q]
end RealJordanDecomp

/-- Leading `2 × 2` conformal block conjugation yields a two-dimensional invariant subspace. -/
theorem span_two_cols_mem_invtSubmodule_of_block_conj {m : ℕ}
    {A Q : Matrix (Fin (2 + m)) (Fin (2 + m)) ℝ} (hQ : IsUnit Q)
    (a b : ℝ) (B : Matrix (Fin m) (Fin m) ℝ)
    (hconj : A = Q * reindex finSumFinEquiv finSumFinEquiv
      (fromBlocks (Matrix.of fun (i j : Fin 2) ↦
        match i, j with | 0, 0 => a | 0, 1 => b | 1, 0 => -b | 1, 1 => a) 0 0 B) * Q⁻¹) :
    Submodule.span ℝ {Q.col ⟨0, by omega⟩, Q.col ⟨1, by omega⟩} ∈
      Module.End.invtSubmodule A.mulVecLin := by
  rw [Module.End.mem_invtSubmodule_iff_map_le, Submodule.map_span, Submodule.span_le]
  let J2 : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun (i j : Fin 2) ↦
    match i, j with | 0, 0 => a | 0, 1 => b | 1, 0 => -b | 1, 1 => a
  have hQ_det : IsUnit Q.det := (isUnit_iff_isUnit_det Q).mp hQ
  have hAQ : A * Q = Q * reindex finSumFinEquiv finSumFinEquiv (fromBlocks J2 0 0 B) := by
    rw [hconj, Matrix.mul_assoc, Matrix.mul_assoc, nonsing_inv_mul Q hQ_det, Matrix.mul_one]
  rintro _ ⟨x, (rfl | rfl), rfl⟩
  · have hmul : A *ᵥ Q.col ⟨0, by omega⟩ =
        a • Q.col ⟨0, by omega⟩ + (-b) • Q.col ⟨1, by omega⟩ := by
      have h0 : Q.col ⟨0, by omega⟩ = Q *ᵥ Pi.single ⟨0, by omega⟩ 1 := by ext s; simp
      rw [h0, mulVec_mulVec, hAQ, ← mulVec_mulVec]; ext r
      have hs0 : finSumFinEquiv.symm (0 : Fin (2 + m)) = Sum.inl 0 :=
        finSumFinEquiv.symm_apply_eq.mpr (Fin.ext rfl)
      have hc0 : Fin.castAdd m (0 : Fin 2) = ⟨0, by omega⟩ := Fin.ext rfl
      have hc1 : Fin.castAdd m (1 : Fin 2) = ⟨1, by omega⟩ := Fin.ext rfl
      simp only [mulVec, dotProduct, Pi.single_apply, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      rw [← finSumFinEquiv.sum_comp, Fintype.sum_sum_type]
      simp [J2, finSumFinEquiv_apply_left, hs0, hc0, hc1]; ring
    rw [SetLike.mem_coe, mulVecLin_apply, hmul]
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert _ _)))
      (Submodule.smul_mem _ _ (Submodule.subset_span
        (Set.mem_insert_of_mem _ (Set.mem_singleton _))))
  · have hmul : A *ᵥ Q.col ⟨1, by omega⟩ =
        b • Q.col ⟨0, by omega⟩ + a • Q.col ⟨1, by omega⟩ := by
      have h1 : Q.col ⟨1, by omega⟩ = Q *ᵥ Pi.single ⟨1, by omega⟩ 1 := by ext s; simp
      rw [h1, mulVec_mulVec, hAQ, ← mulVec_mulVec]; ext r
      have hs1 : finSumFinEquiv.symm (⟨1, by omega⟩ : Fin (2 + m)) = Sum.inl 1 :=
        finSumFinEquiv.symm_apply_eq.mpr (Fin.ext rfl)
      have hc0 : Fin.castAdd m (0 : Fin 2) = ⟨0, by omega⟩ := Fin.ext rfl
      have hc1 : Fin.castAdd m (1 : Fin 2) = ⟨1, by omega⟩ := Fin.ext rfl
      simp only [mulVec, dotProduct, Pi.single_apply, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      rw [← finSumFinEquiv.sum_comp, Fintype.sum_sum_type]
      simp [J2, finSumFinEquiv_apply_left, hs1, hc0, hc1]; ring
    rw [SetLike.mem_coe, mulVecLin_apply, hmul]
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert _ _)))
      (Submodule.smul_mem _ _ (Submodule.subset_span
        (Set.mem_insert_of_mem _ (Set.mem_singleton _))))

namespace RealJordanDecomp

variable {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ}

theorem coordBlockSubspace_mem_invtSubmodule (D : RealJordanDecomp A) (k : Fin D.numBlocks) :
    D.coordBlockSubspace k ∈ Module.End.invtSubmodule D.jordanMatrix.mulVecLin := by
  intro x hx; rw [Submodule.mem_comap, mulVecLin_apply]; rw [mem_coordBlockSubspace_iff] at hx ⊢
  intro r hr; rw [mulVec, dotProduct]; refine Finset.sum_eq_zero fun s _ ↦ ?_
  by_cases hs : D.blockOfDim s = k
  · rw [D.jordanMatrix_apply_of_blockOfDim_ne (hs ▸ hr), zero_mul]
  · rw [hx s hs, mul_zero]

theorem blockSubspace_mem_invtSubmodule (D : RealJordanDecomp A) (k : Fin D.numBlocks) :
    D.blockSubspace k ∈ Module.End.invtSubmodule A.mulVecLin := by
  rw [blockSubspace_def, ← coe_qLinearEquiv, LinearEquiv.map_mem_invtSubmodule_iff,
    qLinearEquiv_symm_conj]
  exact D.coordBlockSubspace_mem_invtSubmodule k

theorem finrank_coordBlockSubspace_realBlock (D : RealJordanDecomp A) (i : Fin D.kReal) :
    Module.finrank ℝ (D.coordBlockSubspace (D.realBlock i)) = 1 := by
  have heq : D.coordBlockSubspace (D.realBlock i) =
      Submodule.span ℝ {Pi.single (D.realCol i) 1} := by
    rw [coordBlockSubspace_def]; congr 1; ext v
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    exact ⟨fun ⟨r, hr, hv⟩ ↦ hv ▸ (D.blockOfDim_eq_realBlock_iff r i).mp hr ▸ rfl,
      fun hv ↦ ⟨D.realCol i, by simp, hv⟩⟩
  rw [heq, finrank_span_singleton]; intro h0; have h1 := congrFun h0 (D.realCol i); simp at h1

theorem finrank_coordBlockSubspace_complexBlock (D : RealJordanDecomp A) (j : Fin D.kComplex) :
    Module.finrank ℝ (D.coordBlockSubspace (D.complexBlock j)) = 2 := by
  let b : Fin 2 → Fin d → ℝ := fun | 0 => Pi.single (D.complexColFst j) 1
                                   | 1 => Pi.single (D.complexColSnd j) 1
  have hlin : LinearIndependent ℝ b := by
    rw [Fintype.linearIndependent_iff]; intro c hc s
    rcases eq_zero_or_one s with rfl | rfl
    · simpa [b, Fin.sum_univ_two, (D.complexColFst_ne_complexColSnd j j).symm] using
        congrFun hc (D.complexColFst j)
    · simpa [b, Fin.sum_univ_two, D.complexColFst_ne_complexColSnd j j] using
        congrFun hc (D.complexColSnd j)
  have hspan : D.coordBlockSubspace (D.complexBlock j) = Submodule.span ℝ (Set.range b) := by
    rw [coordBlockSubspace_def]; congr 1; ext v; simp only [Set.mem_ofPred_eq, Set.mem_range]
    constructor
    · rintro ⟨r, hr, rfl⟩
      rcases (D.blockOfDim_eq_complexBlock_iff r j).mp hr with rfl | rfl
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
    · rintro ⟨s, rfl⟩; rcases eq_zero_or_one s with rfl | rfl
      · exact ⟨D.complexColFst j, by simp, rfl⟩
      · exact ⟨D.complexColSnd j, by simp, rfl⟩
  rw [hspan, finrank_span_eq_card hlin, Fintype.card_fin]

theorem finrank_blockSubspace_realBlock (D : RealJordanDecomp A) (i : Fin D.kReal) :
    Module.finrank ℝ (D.blockSubspace (D.realBlock i)) = 1 := by
  rw [blockSubspace_def, ← coe_qLinearEquiv,
    (D.qLinearEquiv.submoduleMap (D.coordBlockSubspace (D.realBlock i))).finrank_eq.symm]
  exact D.finrank_coordBlockSubspace_realBlock i

theorem finrank_blockSubspace_complexBlock (D : RealJordanDecomp A) (j : Fin D.kComplex) :
    Module.finrank ℝ (D.blockSubspace (D.complexBlock j)) = 2 := by
  rw [blockSubspace_def, ← coe_qLinearEquiv,
    (D.qLinearEquiv.submoduleMap (D.coordBlockSubspace (D.complexBlock j))).finrank_eq.symm]
  exact D.finrank_coordBlockSubspace_complexBlock j

private def blockFactor (D : RealJordanDecomp A) (k : Fin D.numBlocks) : ℝ[X] :=
  match D.blockEquiv.symm k with
  | Sum.inl i => X - C (D.realEig i)
  | Sum.inr j => (X - C (D.complexRe j)) ^ 2 + C (D.complexIm j ^ 2)

private lemma blockFactor_real (D : RealJordanDecomp A) (i : Fin D.kReal) :
    D.blockFactor (D.realBlock i) = X - C (D.realEig i) := by
  rw [blockFactor, ← D.blockEquiv_inl i, Equiv.symm_apply_apply]

private lemma blockFactor_complex (D : RealJordanDecomp A) (j : Fin D.kComplex) :
    D.blockFactor (D.complexBlock j) = (X - C (D.complexRe j)) ^ 2 + C (D.complexIm j ^ 2) := by
  rw [blockFactor, ← D.blockEquiv_inr j, Equiv.symm_apply_apply]

private lemma jordanMatrix_mulVec_realCol_mem (D : RealJordanDecomp A) (i : Fin D.kReal)
    {w : Fin d → ℝ} (hw : w ∈ D.coordBlockSubspace (D.realBlock i)) :
    D.jordanMatrix *ᵥ w = D.realEig i • w := by
  ext r; rw [Pi.smul_apply, smul_eq_mul, mulVec, dotProduct]
  by_cases hr : D.blockOfDim r = D.realBlock i
  · rw [D.blockOfDim_eq_realBlock_iff] at hr; subst hr; rw [Finset.sum_eq_single (D.realCol i)]
    · simp [mul_comm]
    · intro s _ hs; rw [mem_coordBlockSubspace_iff.mp hw s
        fun h ↦ hs ((D.blockOfDim_eq_realBlock_iff s i).mp h), mul_zero]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  · rw [mem_coordBlockSubspace_iff.mp hw r hr, mul_zero, Finset.sum_eq_zero]
    intro s _; by_cases hs : D.blockOfDim s = D.realBlock i
    · rw [D.jordanMatrix_apply_of_blockOfDim_ne (hs ▸ hr), zero_mul]
    · rw [mem_coordBlockSubspace_iff.mp hw s hs, mul_zero]

private lemma jordanMatrix_sub_smul_complex (D : RealJordanDecomp A) (j : Fin D.kComplex)
    {w : Fin d → ℝ} (hw : w ∈ D.coordBlockSubspace (D.complexBlock j)) (r : Fin d) :
    (D.jordanMatrix *ᵥ w - D.complexRe j • w) r =
      if r = D.complexColFst j then -D.complexIm j * w (D.complexColSnd j)
      else if r = D.complexColSnd j then D.complexIm j * w (D.complexColFst j) else 0 := by
  rw [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, mulVec, dotProduct]
  by_cases hrf : r = D.complexColFst j
  · subst hrf
    rw [Finset.sum_eq_add_of_mem (D.complexColFst j) (D.complexColSnd j)
      (Finset.mem_univ _) (Finset.mem_univ _) (D.complexColFst_ne_complexColSnd j j)
      (fun s _ h ↦ by
        rw [mem_coordBlockSubspace_iff.mp hw s fun hb ↦
          ((D.blockOfDim_eq_complexBlock_iff s j).mp hb).elim h.1 h.2, mul_zero])]
    simp
  · by_cases hrs : r = D.complexColSnd j
    · subst hrs
      rw [Finset.sum_eq_add_of_mem (D.complexColFst j) (D.complexColSnd j)
        (Finset.mem_univ _) (Finset.mem_univ _) (D.complexColFst_ne_complexColSnd j j)
        (fun s _ h ↦ by
          rw [mem_coordBlockSubspace_iff.mp hw s fun hb ↦
            ((D.blockOfDim_eq_complexBlock_iff s j).mp hb).elim h.1 h.2, mul_zero])]
      simp [hrf]
    · have hrne : D.blockOfDim r ≠ D.complexBlock j := fun h ↦
        ((D.blockOfDim_eq_complexBlock_iff r j).mp h).elim hrf hrs
      rw [mem_coordBlockSubspace_iff.mp hw r hrne, mul_zero, sub_zero, Finset.sum_eq_zero]
      · simp [hrf, hrs]
      · intro s _; by_cases hs : D.blockOfDim s = D.complexBlock j
        · rw [D.jordanMatrix_apply_of_blockOfDim_ne (hs ▸ hrne), zero_mul]
        · rw [mem_coordBlockSubspace_iff.mp hw s hs, mul_zero]

private lemma aeval_jordanMatrix_blockFactor (D : RealJordanDecomp A) (k : Fin D.numBlocks)
    {v : Fin d → ℝ} (hv : v ∈ D.coordBlockSubspace k) :
    Polynomial.aeval D.jordanMatrix.mulVecLin (D.blockFactor k) v = 0 := by
  obtain ⟨x, rfl⟩ := D.blockEquiv.surjective k
  rcases x with i | j
  · rw [blockEquiv_inl, blockFactor_real, map_sub, aeval_X, aeval_C,
      Algebra.algebraMap_eq_smul_one, LinearMap.sub_apply, mulVecLin_apply,
      LinearMap.smul_apply, one_apply_eq_self,
      D.jordanMatrix_mulVec_realCol_mem i (by simpa using hv), sub_self]
  · rw [blockEquiv_inr, blockFactor_complex, map_add, map_pow, map_sub, aeval_X, aeval_C, aeval_C,
      Algebra.algebraMap_eq_smul_one, LinearMap.add_apply, pow_two, mul_apply_eq_comp]
    simp only [LinearMap.sub_apply, LinearMap.smul_apply, one_apply_eq_self]
    have hv' : v ∈ D.coordBlockSubspace (D.complexBlock j) := by simpa using hv
    let T : Module.End ℝ (Fin d → ℝ) := D.jordanMatrix.mulVecLin - D.complexRe j • 1
    have hTv : T v ∈ D.coordBlockSubspace (D.complexBlock j) := by
      rw [mem_coordBlockSubspace_iff]; intro r hr
      have hrf : r ≠ D.complexColFst j := fun h ↦ hr (h ▸ D.blockOfDim_complexColFst j)
      have hrs : r ≠ D.complexColSnd j := fun h ↦ hr (h ▸ D.blockOfDim_complexColSnd j)
      change (D.jordanMatrix *ᵥ v - D.complexRe j • v) r = 0
      rw [D.jordanMatrix_sub_smul_complex j hv' r]; simp [hrf, hrs]
    ext r
    change (D.jordanMatrix *ᵥ T v - D.complexRe j • T v) r + (D.complexIm j ^ 2 • v) r = 0
    rw [D.jordanMatrix_sub_smul_complex j hTv r]
    change (if r = D.complexColFst j then
        -D.complexIm j * (D.jordanMatrix *ᵥ v - D.complexRe j • v) (D.complexColSnd j)
      else if r = D.complexColSnd j then
        D.complexIm j * (D.jordanMatrix *ᵥ v - D.complexRe j • v) (D.complexColFst j)
      else 0) + D.complexIm j ^ 2 * v r = 0
    by_cases hrf : r = D.complexColFst j
    · subst hrf; simp [D.jordanMatrix_sub_smul_complex j hv' (D.complexColSnd j),
        (D.complexColFst_ne_complexColSnd j j).symm]; ring
    · by_cases hrs : r = D.complexColSnd j
      · subst hrs; simp [hrf, D.jordanMatrix_sub_smul_complex j hv' (D.complexColFst j)]; ring
      · have hrne : D.blockOfDim r ≠ D.complexBlock j := fun h ↦
          ((D.blockOfDim_eq_complexBlock_iff r j).mp h).elim hrf hrs
        simp [hrf, hrs, mem_coordBlockSubspace_iff.mp hv' r hrne]

private lemma aeval_blockFactor_eq_zero_iff (D : RealJordanDecomp A) (k : Fin D.numBlocks)
    (z : ℂ) :
    Polynomial.aeval z (D.blockFactor k) = 0 ↔
      ∃ r : Fin d, D.blockOfDim r = k ∧ z = D.eigenvalue r := by
  obtain ⟨x, rfl⟩ := D.blockEquiv.surjective k
  rcases x with i | j
  · rw [blockEquiv_inl, blockFactor_real, map_sub, aeval_X, aeval_C, Complex.coe_algebraMap,
      sub_eq_zero]
    refine ⟨fun hz ↦ ⟨D.realCol i, D.blockOfDim_realCol i, by simp [hz]⟩, ?_⟩
    rintro ⟨r, hr, rfl⟩; rw [D.blockOfDim_eq_realBlock_iff] at hr; rw [hr, D.eigenvalue_realCol]
  · rw [blockEquiv_inr, blockFactor_complex]
    have hmap : Polynomial.aeval z ((X - C (D.complexRe j)) ^ 2 + C (D.complexIm j ^ 2)) =
        (z - ((D.complexRe j : ℂ) + D.complexIm j * Complex.I)) *
          (z - ((D.complexRe j : ℂ) - D.complexIm j * Complex.I)) := by
      simp only [map_add, map_pow, map_sub, aeval_X, aeval_C, Complex.coe_algebraMap]
      have hI2 : (Complex.I : ℂ) ^ 2 = -1 := Complex.I_sq
      calc
        (z - (D.complexRe j : ℂ)) ^ 2 + (D.complexIm j : ℂ) ^ 2 =
            (z - (D.complexRe j : ℂ)) ^ 2 - (D.complexIm j : ℂ) ^ 2 * Complex.I ^ 2 := by
          rw [hI2]; ring
        _ = (z - ((D.complexRe j : ℂ) + D.complexIm j * Complex.I)) *
              (z - ((D.complexRe j : ℂ) - D.complexIm j * Complex.I)) := by ring
    rw [hmap, mul_eq_zero, sub_eq_zero, sub_eq_zero]
    constructor
    · rintro (hz | hz)
      · exact ⟨D.complexColFst j, D.blockOfDim_complexColFst j, by simp [hz]⟩
      · exact ⟨D.complexColSnd j, D.blockOfDim_complexColSnd j, by simp [hz]⟩
    · rintro ⟨r, hr, rfl⟩; rw [D.blockOfDim_eq_complexBlock_iff] at hr
      rcases hr with rfl | rfl <;> simp

private lemma pairwise_isCoprime_blockFactor (D : RealJordanDecomp A)
    (hdist : D.HasDistinctEigenvalues) : Pairwise (IsCoprime on D.blockFactor) := by
  intro k₁ k₂ hne
  rw [Function.onFun, ← Polynomial.isCoprime_map (algebraMap ℝ ℂ),
    Polynomial.isCoprime_iff_aeval_ne_zero_of_isAlgClosed ℂ (K := ℂ)]
  intro z; rw [Polynomial.aeval_map_algebraMap, Polynomial.aeval_map_algebraMap]
  by_cases h1 : Polynomial.aeval z (D.blockFactor k₁) = 0
  · right; intro h2
    obtain ⟨r₁, hr₁, hz₁⟩ := (D.aeval_blockFactor_eq_zero_iff k₁ z).mp h1
    obtain ⟨r₂, hr₂, hz₂⟩ := (D.aeval_blockFactor_eq_zero_iff k₂ z).mp h2
    exact hne (hr₁ ▸ hr₂ ▸
      congrArg D.blockOfDim (D.injective_eigenvalue_iff.mpr hdist (hz₁.symm.trans hz₂)))
  · exact Or.inl h1

/-- Coordinate projection onto the `k`-th block along the remaining blocks. -/
def coordProj (D : RealJordanDecomp A) (k : Fin D.numBlocks) : Module.End ℝ (Fin d → ℝ) where
  toFun x r := if D.blockOfDim r = k then x r else 0
  map_add' x y := by ext r; by_cases h : D.blockOfDim r = k <;> simp [h]
  map_smul' c x := by ext r; by_cases h : D.blockOfDim r = k <;> simp [h]

@[simp, grind =] theorem coordProj_apply (D : RealJordanDecomp A) (k : Fin D.numBlocks)
    (x : Fin d → ℝ) (r : Fin d) :
    D.coordProj k x r = if D.blockOfDim r = k then x r else 0 := by simp [coordProj]

theorem coordProj_mem_coordBlockSubspace (D : RealJordanDecomp A) (k : Fin D.numBlocks)
    (x : Fin d → ℝ) : D.coordProj k x ∈ D.coordBlockSubspace k := by
  rw [mem_coordBlockSubspace_iff]; intro r hr; simp [hr]

theorem sum_coordProj (D : RealJordanDecomp A) (x : Fin d → ℝ) :
    ∑ k : Fin D.numBlocks, D.coordProj k x = x := by
  ext r; rw [Finset.sum_apply, Finset.sum_eq_single (D.blockOfDim r)]
  · simp [coordProj]
  · intro k _ hk; simp [coordProj, hk.symm]
  · intro hmem; exact absurd (Finset.mem_univ _) hmem

theorem coordProj_eq_aeval (D : RealJordanDecomp A) (hdist : D.HasDistinctEigenvalues)
    (k : Fin D.numBlocks) :
    ∃ q : ℝ[X], Polynomial.aeval D.jordanMatrix.mulVecLin q = D.coordProj k := by
  let rest : ℝ[X] := ∏ k' ∈ Finset.univ.erase k, D.blockFactor k'
  obtain ⟨u, v, huv⟩ := IsCoprime.prod_right fun k' hk' ↦
    D.pairwise_isCoprime_blockFactor hdist (Finset.ne_of_mem_erase hk').symm
  refine ⟨v * rest, LinearMap.ext fun x ↦ ?_⟩
  calc
    Polynomial.aeval D.jordanMatrix.mulVecLin (v * rest) x =
        Polynomial.aeval D.jordanMatrix.mulVecLin (v * rest)
          (∑ k' : Fin D.numBlocks, D.coordProj k' x) := by rw [D.sum_coordProj x]
    _ = ∑ k' : Fin D.numBlocks,
          Polynomial.aeval D.jordanMatrix.mulVecLin (v * rest) (D.coordProj k' x) := map_sum _ _ _
    _ = Polynomial.aeval D.jordanMatrix.mulVecLin (v * rest) (D.coordProj k x) := by
        rw [Finset.sum_eq_single k]
        · intro k' _ hk'
          have hrest_eq : rest =
              (∏ l ∈ (Finset.univ.erase k).erase k', D.blockFactor l) * D.blockFactor k' :=
            (Finset.prod_erase_mul (Finset.univ.erase k) D.blockFactor
              (Finset.mem_erase.mpr ⟨hk', Finset.mem_univ k'⟩)).symm
          rw [hrest_eq, ← mul_assoc, map_mul, mul_apply_eq_comp,
            D.aeval_jordanMatrix_blockFactor k' (D.coordProj_mem_coordBlockSubspace k' x), map_zero]
        · intro hmem; exact absurd (Finset.mem_univ _) hmem
    _ = D.coordProj k x := by
        have huv' := congrArg
          (fun p ↦ Polynomial.aeval D.jordanMatrix.mulVecLin p (D.coordProj k x)) huv
        simp only [map_add, LinearMap.add_apply, map_mul, map_one, one_apply_eq_self] at huv'
        rw [mul_apply_eq_comp,
          D.aeval_jordanMatrix_blockFactor k (D.coordProj_mem_coordBlockSubspace k x),
          map_zero, zero_add] at huv'
        rw [map_mul, mul_apply_eq_comp]
        exact huv'

private lemma complexBlock_simple_of_nonzero_im (D : RealJordanDecomp A) (j : Fin D.kComplex)
    (hb : D.complexIm j ≠ 0) {L : Submodule ℝ (Fin d → ℝ)}
    (hL_inv : L ∈ Module.End.invtSubmodule D.jordanMatrix.mulVecLin)
    (hL_le : L ≤ D.coordBlockSubspace (D.complexBlock j)) :
    L = ⊥ ∨ L = D.coordBlockSubspace (D.complexBlock j) := by
  by_cases hbot : L = ⊥
  · exact Or.inl hbot
  · right; refine le_antisymm hL_le ?_
    obtain ⟨v, hvL, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hbot
    have hv_mem := hL_le hvL
    let w : Fin d → ℝ := D.jordanMatrix *ᵥ v - D.complexRe j • v
    have hwL : w ∈ L := L.sub_mem (hL_inv hvL) (L.smul_mem (D.complexRe j) hvL)
    let f : Fin 2 → Fin d → ℝ := fun | 0 => v | 1 => w
    have hlin : LinearIndependent ℝ f := by
      rw [Fintype.linearIndependent_iff]; intro c hc
      have h0' : c 0 • v + c 1 • w = 0 := by simpa [f, Fin.sum_univ_two] using hc
      by_cases hc1 : c 1 = 0
      · simp only [hc1, zero_smul, add_zero, smul_eq_zero] at h0'
        intro s; rcases eq_zero_or_one s with rfl | rfl
        · exact h0'.resolve_right hv0
        · exact hc1
      · exfalso
        let μ : ℝ := -(c 0 / c 1)
        have hw_eq : w = μ • v := by
          have hsc := congrArg (fun z ↦ (c 1)⁻¹ • z) h0'
          simp only [smul_add, smul_smul, inv_mul_cancel₀ hc1, one_smul, smul_zero] at hsc
          ext r; have hr := congrFun hsc r
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hr
          simp only [Pi.smul_apply, smul_eq_mul, μ]
          have hcalc : w r = -((c 1)⁻¹ * c 0 * v r) := eq_neg_of_add_eq_zero_right hr
          rw [hcalc]; ring
        have h1 : (D.jordanMatrix *ᵥ v - D.complexRe j • v) (D.complexColFst j) =
            μ * v (D.complexColFst j) := congrFun hw_eq _
        have h2 : (D.jordanMatrix *ᵥ v - D.complexRe j • v) (D.complexColSnd j) =
            μ * v (D.complexColSnd j) := congrFun hw_eq _
        rw [D.jordanMatrix_sub_smul_complex j hv_mem (D.complexColFst j)] at h1
        rw [D.jordanMatrix_sub_smul_complex j hv_mem (D.complexColSnd j)] at h2
        simp only [↓reduceIte, (D.complexColFst_ne_complexColSnd j j).symm] at h1 h2
        have hsq_eq : (μ ^ 2 + D.complexIm j ^ 2) * v (D.complexColFst j) = 0 := by
          calc
            (μ ^ 2 + D.complexIm j ^ 2) * v (D.complexColFst j) =
                μ * (μ * v (D.complexColFst j)) + (-D.complexIm j) * (μ * v (D.complexColSnd j)) +
                  D.complexIm j * (μ * v (D.complexColSnd j)) +
                  D.complexIm j ^ 2 * v (D.complexColFst j) := by ring
            _ = μ * (-D.complexIm j * v (D.complexColSnd j)) +
                  (-D.complexIm j) * (D.complexIm j * v (D.complexColFst j)) +
                  D.complexIm j * (μ * v (D.complexColSnd j)) +
                  D.complexIm j ^ 2 * v (D.complexColFst j) := by rw [← h1, ← h2]
            _ = 0 := by ring
        have hvf : v (D.complexColFst j) = 0 := (mul_eq_zero.mp hsq_eq).resolve_left
          (add_pos_of_nonneg_of_pos (sq_nonneg μ) (sq_pos_of_ne_zero hb)).ne'
        have hvs : v (D.complexColSnd j) = 0 := by
          rw [hvf, mul_zero] at h1; exact (mul_eq_zero.mp h1).resolve_left (neg_ne_zero.mpr hb)
        apply hv0; ext r
        by_cases hrf : r = D.complexColFst j
        · rw [hrf, hvf]; rfl
        · by_cases hrs : r = D.complexColSnd j
          · rw [hrs, hvs]; rfl
          · exact mem_coordBlockSubspace_iff.mp hv_mem r fun h ↦
              ((D.blockOfDim_eq_complexBlock_iff r j).mp h).elim hrf hrs
    have hspan_le : Submodule.span ℝ (Set.range f) ≤ L := by
      rw [Submodule.span_le]; rintro _ ⟨s, rfl⟩
      rcases eq_zero_or_one s with rfl | rfl <;> assumption
    have hfin_eq : Submodule.span ℝ (Set.range f) = D.coordBlockSubspace (D.complexBlock j) :=
      Submodule.eq_of_le_of_finrank_eq (hspan_le.trans hL_le)
        (by rw [finrank_span_eq_card hlin, Fintype.card_fin,
          D.finrank_coordBlockSubspace_complexBlock])
    exact hfin_eq ▸ hspan_le

/-- Every `A`-invariant subspace is a supremum of block subspaces when
`D.HasDistinctEigenvalues`. -/
theorem mem_invtSubmodule_iff (D : RealJordanDecomp A) (hdist : D.HasDistinctEigenvalues)
    (L : Submodule ℝ (Fin d → ℝ)) :
    L ∈ Module.End.invtSubmodule A.mulVecLin ↔
      ∃ S : Finset (Fin D.numBlocks), L = ⨆ k ∈ S, D.blockSubspace k := by
  classical
  constructor
  · intro hL
    let M : Submodule ℝ (Fin d → ℝ) := L.map D.qLinearEquiv.symm.toLinearMap
    have hM_inv : M ∈ Module.End.invtSubmodule D.jordanMatrix.mulVecLin := by
      rw [← D.qLinearEquiv_symm_conj]
      exact (D.qLinearEquiv.symm.map_mem_invtSubmodule_conj_iff).mpr hL
    have hM_proj : ∀ k : Fin D.numBlocks, ∀ x ∈ M, D.coordProj k x ∈ M := by
      intro k x hx; obtain ⟨q, hq⟩ := D.coordProj_eq_aeval hdist k; rw [← hq]; clear hq
      induction q using Polynomial.induction_on' with
      | add f g hf hg => simp only [map_add, LinearMap.add_apply]; exact M.add_mem hf hg
      | monomial n a =>
        rw [← C_mul_X_pow_eq_monomial, map_mul, aeval_C, Algebra.algebraMap_eq_smul_one,
          mul_apply_eq_comp, LinearMap.smul_apply, one_apply_eq_self, aeval_X_pow]
        refine M.smul_mem a ?_
        induction n with
        | zero => simpa using hx
        | succ n ih => rw [pow_succ', mul_apply_eq_comp]; exact hM_inv ih
    let S : Finset (Fin D.numBlocks) := Finset.univ.filter fun k ↦ M ⊓ D.coordBlockSubspace k ≠ ⊥
    have hM_eq : M = ⨆ k ∈ S, D.coordBlockSubspace k := by
      refine le_antisymm ?_ ?_
      · intro x hx; rw [← D.sum_coordProj x]; refine Submodule.sum_mem _ fun k _ ↦ ?_
        by_cases hk0 : D.coordProj k x = 0
        · rw [hk0]; exact Submodule.zero_mem _
        · have hk_mem : D.coordProj k x ∈ M ⊓ D.coordBlockSubspace k :=
            ⟨hM_proj k x hx, D.coordProj_mem_coordBlockSubspace k x⟩
          have hk_S : k ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ k,
            fun hbot ↦ hk0 (by rw [← Submodule.mem_bot ℝ, ← hbot]; exact hk_mem)⟩
          exact (le_trans (le_iSup (fun (_ : k ∈ S) ↦ D.coordBlockSubspace k) hk_S)
            (le_iSup (fun k' ↦ ⨆ (_ : k' ∈ S), D.coordBlockSubspace k') k)) hk_mem.2
      · refine iSup₂_le fun k hk ↦ ?_
        have hne_bot : M ⊓ D.coordBlockSubspace k ≠ ⊥ := (Finset.mem_filter.mp hk).2
        have hmk_inv : M ⊓ D.coordBlockSubspace k ∈
            Module.End.invtSubmodule D.jordanMatrix.mulVecLin :=
          Sublattice.inf_mem hM_inv (D.coordBlockSubspace_mem_invtSubmodule k)
        obtain ⟨u, rfl⟩ := D.blockEquiv.surjective k
        rcases u with i | j
        · rw [D.blockEquiv_inl] at hne_bot ⊢
          have hfin1 : Module.finrank ℝ (↥(M ⊓ D.coordBlockSubspace (D.realBlock i))) = 1 := by
            have hle := Submodule.finrank_mono (inf_le_right :
              M ⊓ D.coordBlockSubspace (D.realBlock i) ≤ D.coordBlockSubspace (D.realBlock i))
            rw [D.finrank_coordBlockSubspace_realBlock i] at hle
            have hpos : 0 < Module.finrank ℝ (↥(M ⊓ D.coordBlockSubspace (D.realBlock i))) :=
              Module.finrank_pos_iff.mpr (Submodule.nontrivial_iff_ne_bot.mpr hne_bot)
            omega
          exact (Submodule.eq_of_le_of_finrank_eq inf_le_right
            (by rw [hfin1, D.finrank_coordBlockSubspace_realBlock i])).ge.trans inf_le_left
        · rw [D.blockEquiv_inr] at hne_bot hmk_inv ⊢
          rcases D.complexBlock_simple_of_nonzero_im j (hdist.2.1 j) hmk_inv inf_le_right with
            hbot' | heq'
          · exact absurd hbot' hne_bot
          · exact heq'.symm.le.trans inf_le_left
    refine ⟨S, ?_⟩
    have hL_eq : L = M.map D.qLinearEquiv.toLinearMap := by
      ext v; simp only [M, Submodule.mem_map, LinearEquiv.coe_coe, qLinearEquiv_symm_apply,
        qLinearEquiv_apply]
      exact ⟨fun hv ↦ ⟨D.Q⁻¹ *ᵥ v, ⟨v, hv, rfl⟩, by rw [mulVec_mulVec, D.mul_Q_inv, one_mulVec]⟩,
        fun ⟨_, ⟨w, hw, rfl⟩, h⟩ ↦ by rw [← h, mulVec_mulVec, D.mul_Q_inv, one_mulVec]; exact hw⟩
    rw [hL_eq, hM_eq, Submodule.map_iSup]
    refine iSup_congr fun k ↦ ?_; rw [Submodule.map_iSup]; exact iSup_congr fun _ ↦ rfl
  · rintro ⟨S, rfl⟩
    rw [Module.End.mem_invtSubmodule_iff_map_le]
    refine Submodule.map_le_iff_le_comap.mpr (iSup_le fun k ↦ iSup_le fun hk ↦ ?_)
    have hle_k : D.blockSubspace k ≤ ⨆ k' ∈ S, D.blockSubspace k' :=
      le_trans (le_iSup (fun (_ : k ∈ S) ↦ D.blockSubspace k) hk)
        (le_iSup (fun k' ↦ ⨆ (_ : k' ∈ S), D.blockSubspace k') k)
    exact (D.blockSubspace_mem_invtSubmodule k).trans (Submodule.comap_mono hle_k)

end RealJordanDecomp

end Papers.arxiv_2103_05660
