module

/- Source paper attribution (adapted work):
Title: Graph Laplacian for image deblurring
Authors: Davide Bianchi, Alessandro Buccini, Marco Donatelli, Emma Randazzo
Source: arXiv:2102.10327 (v1), https://arxiv.org/abs/2102.10327
Copyright: Copyright (c) 2021 Davide Bianchi, Alessandro Buccini, Marco Donatelli, Emma Randazzo
License: Creative Commons Attribution 4.0 International (CC BY 4.0)
License URL: https://creativecommons.org/licenses/by/4.0/
Legal code: https://creativecommons.org/licenses/by/4.0/legalcode
Disclaimer of warranties: Provided as-is without warranties (see Section 5 of CC BY 4.0).
Adaptation notice: AI-generated Lean 4 formalization adapted from the source preprint.
Non-endorsement: The original authors do not endorse this adapted work.
See README.md. -/

public import PaperLib.Analysis.Fourier.CircularConvolution2D
public import PaperLib.NumericalAnalysis.FiniteDifference.PeriodicLaplacian2D
public import Mathlib.Data.Matrix.ColumnRowPartitioned

/-!
# 2D Periodic TV Operator and Positive-Phase Unitary Fourier Diagonalization

Formalization of the 2D periodic total-variation operator (``) and positive-phase
unitary 2D DFT BCCB spectral decomposition (``) from Section 2 (``)
of Bianchi, Buccini, Donatelli, and Randazzo, *Graph Laplacian for image deblurring*
(`arXiv:2102.10327v1`).

## Main declarations

- **2D periodic TV operator & nullspace intersection**:
  `Papers.arxiv_2102_10327.zmodProdEquivFinProd`, `Papers.arxiv_2102_10327.zmodProdEquivFlat`,
  `Papers.arxiv_2102_10327.tvDiff1D`, `Papers.arxiv_2102_10327.tvBlockY`,
  `Papers.arxiv_2102_10327.tvBlockX`, `Papers.arxiv_2102_10327.tvBlockYFin`,
  `Papers.arxiv_2102_10327.tvBlockXFin`, `Papers.arxiv_2102_10327.tvOperator`,
  `Papers.arxiv_2102_10327.tvOperator_firstCol_blocks`,
  `Papers.arxiv_2102_10327.tvOperator_transpose_mul_tvOperator`,
  `Papers.arxiv_2102_10327.isBCCB2D_tvOperator_transpose_mul`,
  `Papers.arxiv_2102_10327.tvOperator_mulVec_const`,
  `Papers.arxiv_2102_10327.tvOperator_mulVec_eq_zero_iff`,
  `Papers.arxiv_2102_10327.ker_inter_ker_tvOperator_eq_zero_of_mulVec_ones_ne_zero`,
  `Papers.arxiv_2102_10327.ker_inter_ker_tvOperator_eq_zero_of_isBCCB2D_colSum_ne_zero`.
- **Positive-phase 2D unitary DFT & BCCB spectral decomposition**:
  `Papers.arxiv_2102_10327.posDFT1D`, `Papers.arxiv_2102_10327.posDFT2D`,
  `Papers.arxiv_2102_10327.posDFT2DFlat`, `Papers.arxiv_2102_10327.bccbEig2D`,
  `Papers.arxiv_2102_10327.bccbEigFlat`,
  `Papers.arxiv_2102_10327.sum_norm_sq_posDFT2DFlat_mulVec`,
  `Papers.arxiv_2102_10327.isBCCB2D_eq_conjTranspose_mul_diagonal_posDFT2D`,
  `Papers.arxiv_2102_10327.isBCCB2D_eq_conjTranspose_mul_diagonal_posDFT2DFlat`,
  `Papers.arxiv_2102_10327.bccbEigFlat_tvBlock_sq_sum`.

## Source correspondence

`final_arxiv.tex` (`arXiv:2102.10327v1`, ``):
L341–358 (``: `tvOperator`, `tvOperator_transpose_mul_tvOperator`), L359–371
(``: `posDFT1D`, `posDFT2D`, `posDFT2DFlat`, `bccbEigFlat`,
`ker_inter_ker_tvOperator_eq_zero_of_isBCCB2D_colSum_ne_zero`), and L421–424 (row-block slices
of `L_{TV}`).

## Formalization Notes

1. L423–424 write column slices `(L_{TV})_{(:, 1:N)}` and `(L_{TV})_{(:, N+1:2N)}` instead of the
   first columns of the upper and lower `N × N` row blocks `L_1 ⊗ I_n` and `I_n ⊗ L_1`.
-/

@[expose] public section

namespace Papers.arxiv_2102_10327

open scoped BigOperators Kronecker Matrix

/-! ### 1. 2D Periodic TV Operator and Nullspace Intersection -/

section TVOperator

/-- Equivalence `ZMod n × ZMod n ≃ Fin n × Fin n` for `[NeZero n]`. -/
def zmodProdEquivFinProd (n : ℕ) [NeZero n] : ZMod n × ZMod n ≃ Fin n × Fin n :=
  Equiv.prodCongr (ZMod.finEquiv n).symm.toEquiv (ZMod.finEquiv n).symm.toEquiv

/-- Equivalence `ZMod n × ZMod n ≃ Fin (n * n)` matching row-major lexicographic order. -/
def zmodProdEquivFlat (n : ℕ) [NeZero n] : ZMod n × ZMod n ≃ Fin (n * n) :=
  (zmodProdEquivFinProd n).trans finProdFinEquiv

/-- 1D periodic forward-difference matrix `L₁ ∈ ℝ^{n × n}` on `Fin n`. -/
def tvDiff1D (n : ℕ) [NeZero n] : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.reindex (ZMod.finEquiv n).symm (ZMod.finEquiv n).symm (Matrix.periodicDiffMatrix n)

@[simp, grind =]
lemma tvDiff1D_apply (n : ℕ) [NeZero n] (i j : Fin n) :
    tvDiff1D n i j = (if j = i + 1 then (1 : ℝ) else 0) - (if j = i then 1 else 0) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne n)
  rw [tvDiff1D, Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.periodicDiffMatrix_apply]; rfl

/-- Top `N × N` block `L₁ ⊗ I_n` of `L_{TV}` on `Fin n × Fin n`. -/
def tvBlockY (n : ℕ) [NeZero n] : Matrix (Fin n × Fin n) (Fin n × Fin n) ℝ :=
  tvDiff1D n ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℝ)

@[simp, grind =]
lemma tvBlockY_apply (n : ℕ) [NeZero n] (p q : Fin n × Fin n) :
    tvBlockY n p q = tvDiff1D n p.1 q.1 * (if p.2 = q.2 then 1 else 0) := by
  simp [tvBlockY, Matrix.one_apply]

/-- Bottom `N × N` block `I_n ⊗ L₁` of `L_{TV}` on `Fin n × Fin n`. -/
def tvBlockX (n : ℕ) [NeZero n] : Matrix (Fin n × Fin n) (Fin n × Fin n) ℝ :=
  (1 : Matrix (Fin n) (Fin n) ℝ) ⊗ₖ tvDiff1D n

@[simp, grind =]
lemma tvBlockX_apply (n : ℕ) [NeZero n] (p q : Fin n × Fin n) :
    tvBlockX n p q = (if p.1 = q.1 then 1 else 0) * tvDiff1D n p.2 q.2 := by
  simp [tvBlockX, Matrix.one_apply]

/-- Flattened top `N × N` block `L₁ ⊗ I_n` on `Fin (n * n)`. -/
def tvBlockYFin (n : ℕ) [NeZero n] : Matrix (Fin (n * n)) (Fin (n * n)) ℝ :=
  Matrix.reindex finProdFinEquiv finProdFinEquiv (tvBlockY n)

@[simp, grind =]
lemma tvBlockYFin_apply (n : ℕ) [NeZero n] (i j : Fin (n * n)) :
    tvBlockYFin n i j = tvBlockY n (finProdFinEquiv.symm i) (finProdFinEquiv.symm j) := rfl

/-- Flattened bottom `N × N` block `I_n ⊗ L₁` on `Fin (n * n)`. -/
def tvBlockXFin (n : ℕ) [NeZero n] : Matrix (Fin (n * n)) (Fin (n * n)) ℝ :=
  Matrix.reindex finProdFinEquiv finProdFinEquiv (tvBlockX n)

@[simp, grind =]
lemma tvBlockXFin_apply (n : ℕ) [NeZero n] (i j : Fin (n * n)) :
    tvBlockXFin n i j = tvBlockX n (finProdFinEquiv.symm i) (finProdFinEquiv.symm j) := rfl

/-- The 2D periodic total-variation operator `L_{TV} = [L₁ ⊗ I_n ; I_n ⊗ L₁] ∈ ℝ^{2N × N}`. -/
def tvOperator (n : ℕ) [NeZero n] : Matrix (Fin (n * n) ⊕ Fin (n * n)) (Fin (n * n)) ℝ :=
  Matrix.fromRows (tvBlockYFin n) (tvBlockXFin n)

/-- Normal matrix identity `L_{TV}ᵀ L_{TV} = (L_y)ᵀ L_y + (L_x)ᵀ L_x`. -/
theorem tvOperator_transpose_mul_eq (n : ℕ) [NeZero n] :
    (tvOperator n)ᵀ * tvOperator n =
      (tvBlockYFin n)ᵀ * tvBlockYFin n + (tvBlockXFin n)ᵀ * tvBlockXFin n := by
  rw [tvOperator, Matrix.transpose_fromRows, Matrix.fromCols_mul_fromRows]

/-- Both `tvBlockYFin n` and `tvBlockXFin n` are BCCB (`Matrix.IsBCCB2D`) on `Fin n × Fin n`. -/
theorem isBCCB2D_tvBlockFin (n : ℕ) [NeZero n] :
    Matrix.IsBCCB2D (Matrix.reindex finProdFinEquiv.symm finProdFinEquiv.symm (tvBlockYFin n)) ∧
      Matrix.IsBCCB2D
        (Matrix.reindex finProdFinEquiv.symm finProdFinEquiv.symm (tvBlockXFin n)) := by
  have hY : Matrix.reindex finProdFinEquiv.symm finProdFinEquiv.symm (tvBlockYFin n) =
      tvBlockY n := by ext p q; simp
  have hX : Matrix.reindex finProdFinEquiv.symm finProdFinEquiv.symm (tvBlockXFin n) =
      tvBlockX n := by ext p q; simp
  have hadd : ∀ a b c : Fin n, a + c = b + c + 1 ↔ a = b + 1 := fun a b c ↦
    ⟨fun h ↦ add_right_cancel (h.trans (add_right_comm b c 1)),
      fun h ↦ by rw [h, add_right_comm]⟩
  rw [hY, hX]
  exact ⟨by rw [Matrix.isBCCB2D_def]; rintro ⟨i₁, i₂⟩ ⟨j₁, j₂⟩ ⟨s₁, s₂⟩; simp [hadd],
    by rw [Matrix.isBCCB2D_def]; rintro ⟨i₁, i₂⟩ ⟨j₁, j₂⟩ ⟨s₁, s₂⟩; simp [hadd]⟩

/-- First-column sums of `tvBlockYFin n` and `tvBlockXFin n` vanish. -/
theorem tvBlock_col0_sum (n : ℕ) [NeZero n] :
    (∑ i : Fin (n * n), tvBlockYFin n i 0 = 0) ∧
      (∑ i : Fin (n * n), tvBlockXFin n i 0 = 0) := by
  have h0s : finProdFinEquiv.symm (0 : Fin (n * n)) = (0, 0) := by ext <;> simp
  have hdiff : ∑ q : Fin n, tvDiff1D n q 0 = 0 := by
    have hshift : ∑ q : Fin n, (if (0 : Fin n) = q + 1 then (1 : ℝ) else 0) =
        ∑ q : Fin n, (if (0 : Fin n) = q then (1 : ℝ) else 0) :=
      Fintype.sum_equiv (Equiv.addRight 1) _ _ fun _ ↦ rfl
    simp_rw [tvDiff1D_apply, Finset.sum_sub_distrib, hshift, sub_self]
  constructor
  · rw [← (finProdFinEquiv (m := n) (n := n)).sum_comp, Fintype.sum_prod_type]
    simp only [Equiv.symm_apply_apply, tvBlockYFin_apply, h0s, tvBlockY_apply, mul_ite, mul_one,
      mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    exact hdiff
  · rw [← (finProdFinEquiv (m := n) (n := n)).sum_comp, Fintype.sum_prod_type]
    simp only [Equiv.symm_apply_apply, tvBlockXFin_apply, h0s, tvBlockX_apply, ite_mul, one_mul,
      zero_mul]
    rw [Finset.sum_eq_single 0]
    · simp only [↓reduceIte]; exact hdiff
    · intro x _ hx; simp [hx]
    · intro h; exact absurd (Finset.mem_univ 0) h

/-- First-column access to the two `N × N` row blocks of `tvOperator n`. -/
theorem tvOperator_firstCol_blocks (n : ℕ) [NeZero n] (i : Fin (n * n)) :
    tvOperator n (Sum.inl i) 0 = tvBlockYFin n i 0 ∧
      tvOperator n (Sum.inr i) 0 = tvBlockXFin n i 0 := ⟨rfl, rfl⟩

/-- `tvBlockY n` is the reindexing of `Matrix.periodicDiffY n`. -/
theorem tvBlockY_eq_reindex_periodicDiffY (n : ℕ) [NeZero n] :
    tvBlockY n = Matrix.reindex (zmodProdEquivFinProd n) (zmodProdEquivFinProd n)
      (Matrix.periodicDiffY n) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne n)
  ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
  rw [tvBlockY, Matrix.kronecker_apply, tvDiff1D_apply, Matrix.one_apply, Matrix.reindex_apply,
    Matrix.submatrix_apply, Matrix.periodicDiffY_apply]
  change ((if j₁ = i₁ + 1 then (1 : ℝ) else 0) - if j₁ = i₁ then 1 else 0) *
      (if i₂ = j₂ then 1 else 0) =
    if i₂ = j₂ then (if j₁ = i₁ + 1 then 1 else 0) - if j₁ = i₁ then 1 else 0 else 0
  by_cases h2 : i₂ = j₂ <;> simp [h2]

/-- `tvBlockX n` is the reindexing of `Matrix.periodicDiffX n`. -/
theorem tvBlockX_eq_reindex_periodicDiffX (n : ℕ) [NeZero n] :
    tvBlockX n = Matrix.reindex (zmodProdEquivFinProd n) (zmodProdEquivFinProd n)
      (Matrix.periodicDiffX n) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne n)
  ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
  rw [tvBlockX, Matrix.kronecker_apply, tvDiff1D_apply, Matrix.one_apply, Matrix.reindex_apply,
    Matrix.submatrix_apply, Matrix.periodicDiffX_apply]
  change (if i₁ = j₁ then (1 : ℝ) else 0) *
      ((if j₂ = i₂ + 1 then 1 else 0) - if j₂ = i₂ then 1 else 0) =
    if i₁ = j₁ then (if j₂ = i₂ + 1 then 1 else 0) - if j₂ = i₂ then 1 else 0 else 0
  by_cases h1 : i₁ = j₁ <;> simp [h1]

/-- `tvBlockY n` is BCCB (`Matrix.IsBCCB2D`). -/
theorem isBCCB2D_tvBlockY (n : ℕ) [NeZero n] : Matrix.IsBCCB2D (tvBlockY n) := by
  rw [Matrix.isBCCB2D_def]; rintro ⟨i₁, i₂⟩ ⟨j₁, j₂⟩ ⟨s₁, s₂⟩
  simp only [tvBlockY, Matrix.kronecker_apply, tvDiff1D_apply, Matrix.one_apply]
  have hadd : ∀ a b c : Fin n, a + c = b + c + 1 ↔ a = b + 1 := fun a b c ↦
    ⟨fun h ↦ add_right_cancel (h.trans (add_right_comm b c 1)),
      fun h ↦ by rw [h, add_right_comm]⟩
  simp [hadd]

/-- `tvBlockX n` is BCCB (`Matrix.IsBCCB2D`). -/
theorem isBCCB2D_tvBlockX (n : ℕ) [NeZero n] : Matrix.IsBCCB2D (tvBlockX n) := by
  rw [Matrix.isBCCB2D_def]; rintro ⟨i₁, i₂⟩ ⟨j₁, j₂⟩ ⟨s₁, s₂⟩
  simp only [tvBlockX, Matrix.kronecker_apply, tvDiff1D_apply, Matrix.one_apply]
  have hadd : ∀ a b c : Fin n, a + c = b + c + 1 ↔ a = b + 1 := fun a b c ↦
    ⟨fun h ↦ add_right_cancel (h.trans (add_right_comm b c 1)),
      fun h ↦ by rw [h, add_right_comm]⟩
  simp [hadd]

private lemma reindex_transpose_mul_reindex {α β : Type*} [Fintype α] [Fintype β]
    (e : α ≃ β) (M : Matrix α α ℝ) :
    (Matrix.reindex e e M)ᵀ * Matrix.reindex e e M = Matrix.reindex e e (Mᵀ * M) := by
  rw [Matrix.transpose_reindex, Matrix.reindex_apply, Matrix.reindex_apply,
    Matrix.submatrix_mul_equiv]; rfl

/-- Exact link between `L_{TV}^T L_{TV}` and `Matrix.periodicLaplacian2D n`. -/
theorem tvOperator_transpose_mul_tvOperator (n : ℕ) [NeZero n] :
    (tvOperator n)ᵀ * tvOperator n =
      Matrix.reindex (zmodProdEquivFlat n) (zmodProdEquivFlat n)
        (Matrix.periodicLaplacian2D n) := by
  rw [tvOperator, Matrix.transpose_fromRows, Matrix.fromCols_mul_fromRows]
  have hY : (tvBlockYFin n)ᵀ * tvBlockYFin n =
      Matrix.reindex (zmodProdEquivFlat n) (zmodProdEquivFlat n)
        ((Matrix.periodicDiffY n)ᵀ * Matrix.periodicDiffY n) := by
    rw [tvBlockYFin, reindex_transpose_mul_reindex, tvBlockY_eq_reindex_periodicDiffY,
      reindex_transpose_mul_reindex]
    ext i j; simp [zmodProdEquivFlat]
  have hX : (tvBlockXFin n)ᵀ * tvBlockXFin n =
      Matrix.reindex (zmodProdEquivFlat n) (zmodProdEquivFlat n)
        ((Matrix.periodicDiffX n)ᵀ * Matrix.periodicDiffX n) := by
    rw [tvBlockXFin, reindex_transpose_mul_reindex, tvBlockX_eq_reindex_periodicDiffX,
      reindex_transpose_mul_reindex]
    ext i j; simp [zmodProdEquivFlat]
  rw [hY, hX]; ext i j; simp [Matrix.periodicLaplacian2D_def, add_comm]

/-- `(tvOperator n)ᵀ * tvOperator n` is BCCB (`Matrix.IsBCCB2D` on `Fin n × Fin n`). -/
theorem isBCCB2D_tvOperator_transpose_mul (n : ℕ) [NeZero n] :
    Matrix.IsBCCB2D (Matrix.reindex finProdFinEquiv.symm finProdFinEquiv.symm
      ((tvOperator n)ᵀ * tvOperator n)) := by
  rw [tvOperator, Matrix.transpose_fromRows, Matrix.fromCols_mul_fromRows, tvBlockYFin,
    tvBlockXFin, reindex_transpose_mul_reindex, reindex_transpose_mul_reindex]
  have hre : ∀ A B : Matrix (Fin n × Fin n) (Fin n × Fin n) ℝ,
      Matrix.reindex finProdFinEquiv.symm finProdFinEquiv.symm
        (Matrix.reindex finProdFinEquiv finProdFinEquiv A +
          Matrix.reindex finProdFinEquiv finProdFinEquiv B) = A + B := fun A B ↦ by
    ext p q; simp
  rw [hre]
  exact ((isBCCB2D_tvBlockY n).transpose.mul (isBCCB2D_tvBlockY n)).add
    ((isBCCB2D_tvBlockX n).transpose.mul (isBCCB2D_tvBlockX n))

/-- Constant vectors lie in the kernel of `tvOperator n`. -/
@[simp]
theorem tvOperator_mulVec_const (n : ℕ) [NeZero n] (c : ℝ) :
    tvOperator n *ᵥ (fun _ ↦ c) = 0 := by
  have hdiff : ∀ a : Fin n, ∑ x : Fin n, tvDiff1D n a x = 0 := fun a ↦ by
    have hshift : ∑ x : Fin n, (if x = a + 1 then (1 : ℝ) else 0) =
        ∑ x : Fin n, (if x = a then (1 : ℝ) else 0) :=
      Fintype.sum_equiv (Equiv.subRight 1) _ _ fun x ↦ by
        simp only [Equiv.subRight_apply, sub_eq_iff_eq_add]
    simp_rw [tvDiff1D_apply, Finset.sum_sub_distrib, hshift, sub_self]
  rw [tvOperator, Matrix.fromRows_mulVec]; ext (i | i)
  · simp only [Sum.elim_inl, Pi.zero_apply, tvBlockYFin, Matrix.mulVec, dotProduct,
      Matrix.reindex_apply, Matrix.submatrix_apply, ← Finset.sum_mul]
    rw [(finProdFinEquiv (m := n) (n := n)).symm.sum_comp
      (fun p : Fin n × Fin n ↦ tvBlockY n (finProdFinEquiv.symm i) p),
      Fintype.sum_prod_type]
    simp only [tvBlockY, Matrix.kroneckerMap_apply, Matrix.one_apply, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, hdiff, zero_mul]
  · simp only [Sum.elim_inr, Pi.zero_apply, tvBlockXFin, Matrix.mulVec, dotProduct,
      Matrix.reindex_apply, Matrix.submatrix_apply, ← Finset.sum_mul]
    rw [(finProdFinEquiv (m := n) (n := n)).symm.sum_comp
      (fun p : Fin n × Fin n ↦ tvBlockX n (finProdFinEquiv.symm i) p),
      Fintype.sum_prod_type_right]
    simp only [tvBlockX, Matrix.kroneckerMap_apply, Matrix.one_apply, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, hdiff, zero_mul]

/-- Exact kernel characterization of `tvOperator n`: `L_{TV} *ᵥ x = 0` iff `x` is constant. -/
theorem tvOperator_mulVec_eq_zero_iff (n : ℕ) [NeZero n] (x : Fin (n * n) → ℝ) :
    tvOperator n *ᵥ x = 0 ↔ ∀ i j : Fin (n * n), x i = x j := by
  constructor
  · intro hx
    have hL : ((tvOperator n)ᵀ * tvOperator n) *ᵥ x = 0 := by
      rw [← Matrix.mulVec_mulVec, hx, Matrix.mulVec_zero]
    rw [tvOperator_transpose_mul_tvOperator] at hL
    have hL2 : Matrix.periodicLaplacian2D n *ᵥ (x ∘ zmodProdEquivFlat n) = 0 := by
      ext p; have hp := congrFun hL (zmodProdEquivFlat n p)
      simp only [Matrix.mulVec, dotProduct, Matrix.reindex_apply, Matrix.submatrix_apply,
        Pi.zero_apply, Equiv.symm_apply_apply] at hp ⊢
      exact (Fintype.sum_equiv (zmodProdEquivFlat n)
        (fun q ↦ Matrix.periodicLaplacian2D n p q * (x ∘ zmodProdEquivFlat n) q)
        (fun i ↦ Matrix.periodicLaplacian2D n p ((zmodProdEquivFlat n).symm i) * x i)
        fun q ↦ by simp).trans hp
    have hconst := (Matrix.periodicLaplacian2D_mulVec_eq_zero_iff n (x ∘ zmodProdEquivFlat n)).mp
      hL2
    intro i j
    simpa using hconst ((zmodProdEquivFlat n).symm i) ((zmodProdEquivFlat n).symm j)
  · intro hconst; rw [show x = fun _ ↦ x 0 from funext fun i ↦ hconst i 0, tvOperator_mulVec_const]

/-- Sufficient condition for `ker(A) ∩ ker(L_{TV}) = {0}`: if `(A *ᵥ 1) 0 ≠ 0`, then any
vector annihilated by both `A` and `tvOperator n` is zero. -/
theorem ker_inter_ker_tvOperator_eq_zero_of_mulVec_ones_ne_zero (n : ℕ) [NeZero n]
    {A : Matrix (Fin (n * n)) (Fin (n * n)) ℝ} (hA1 : (A *ᵥ fun _ ↦ (1 : ℝ)) 0 ≠ 0) :
    ∀ x : Fin (n * n) → ℝ, A *ᵥ x = 0 → tvOperator n *ᵥ x = 0 → x = 0 := by
  intro x hAx hTVx
  have hconst := (tvOperator_mulVec_eq_zero_iff n x).mp hTVx
  have hx : x = (x 0) • (fun _ ↦ (1 : ℝ)) := funext fun i ↦ by simp [hconst i 0]
  rw [hx, Matrix.mulVec_smul] at hAx
  have h0 := congrFun hAx 0
  simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply, mul_eq_zero] at h0
  rw [hx, h0.resolve_right hA1, zero_smul]

/-- For any BCCB matrix `A`, `A *ᵥ 1` is constant with value equal to the first-column sum. -/
theorem isBCCB2D_mulVec_ones_eq_const (n : ℕ) [NeZero n]
    {A : Matrix (Fin (n * n)) (Fin (n * n)) ℝ}
    (hA : Matrix.IsBCCB2D (Matrix.reindex finProdFinEquiv.symm finProdFinEquiv.symm A))
    (i : Fin (n * n)) : (A *ᵥ fun _ ↦ (1 : ℝ)) i = ∑ j : Fin (n * n), A j 0 := by
  have h0 : finProdFinEquiv (0, 0) = (0 : Fin (n * n)) := Fin.ext rfl
  let p := finProdFinEquiv.symm i
  have hp : finProdFinEquiv p = i := finProdFinEquiv.apply_symm_apply i
  have hsum : (A *ᵥ fun _ ↦ (1 : ℝ)) i =
      ∑ q : Fin n × Fin n, A (finProdFinEquiv p) (finProdFinEquiv q) := by
    simp only [Matrix.mulVec, dotProduct, mul_one, hp]
    exact ((finProdFinEquiv (m := n) (n := n)).sum_comp fun j ↦ A i j).symm
  rw [hsum]
  have hshift : ∑ q : Fin n × Fin n, A (finProdFinEquiv p) (finProdFinEquiv q) =
      ∑ r : Fin n × Fin n, A (finProdFinEquiv r) 0 := by
    refine Fintype.sum_equiv (Equiv.subLeft p)
      (fun q ↦ A (finProdFinEquiv p) (finProdFinEquiv q))
      (fun r ↦ A (finProdFinEquiv r) 0) fun q ↦ ?_
    have hbccb := (Matrix.isBCCB2D_iff _).mp hA (p.1 - q.1, p.2 - q.2) (0, 0) q
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm,
      sub_add_cancel, zero_add, h0] at hbccb
    change A (finProdFinEquiv p) (finProdFinEquiv q) = A (finProdFinEquiv (p.1 - q.1, p.2 - q.2)) 0
    exact hbccb
  rw [hshift]
  exact (finProdFinEquiv (m := n) (n := n)).sum_comp fun j ↦ A j 0

/-- BCCB specialization: if `A` is BCCB with nonzero first-column sum `∑ j, A j 0 ≠ 0`, then
`ker(A) ∩ ker(L_{TV}) = {0}`. -/
theorem ker_inter_ker_tvOperator_eq_zero_of_isBCCB2D_colSum_ne_zero (n : ℕ) [NeZero n]
    {A : Matrix (Fin (n * n)) (Fin (n * n)) ℝ}
    (hA : Matrix.IsBCCB2D (Matrix.reindex finProdFinEquiv.symm finProdFinEquiv.symm A))
    (hsum : ∑ j : Fin (n * n), A j 0 ≠ 0) :
    ∀ x : Fin (n * n) → ℝ, A *ᵥ x = 0 → tvOperator n *ᵥ x = 0 → x = 0 := by
  refine ker_inter_ker_tvOperator_eq_zero_of_mulVec_ones_ne_zero n ?_
  rw [isBCCB2D_mulVec_ones_eq_const n hA 0]; exact hsum

end TVOperator

/-! ### 2. Normalized Positive-Phase 2D DFT and BCCB Spectral Decomposition -/

section PositivePhaseDFT

/-- Normalized positive-phase 1D DFT matrix `(F₁)_{j,k} = n^{-1/2} exp(2π i j k / n)`. -/
noncomputable def posDFT1D (n : ℕ) : Matrix (Fin n) (Fin n) ℂ := (Matrix.unitaryDFT1D n)ᴴ

@[simp, grind =]
theorem posDFT1D_apply (n : ℕ) (j k : Fin n) :
    posDFT1D n j k = (Real.sqrt n : ℂ)⁻¹ *
      Complex.exp (2 * Real.pi * Complex.I * (j : ℂ) * (k : ℂ) / (n : ℂ)) := by
  rw [posDFT1D, Matrix.conjTranspose_apply, Matrix.unitaryDFT1D_apply, RCLike.star_def,
    map_mul, map_inv₀, Complex.conj_ofReal, ← Complex.exp_conj]
  congr 2
  simp only [map_neg, map_div₀, map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I,
    Complex.conj_natCast]
  ring

/-- Normalized positive-phase 2D DFT matrix `F = F₁ ⊗ F₁` on `Fin n × Fin n`. -/
noncomputable def posDFT2D (n : ℕ) : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ :=
  posDFT1D n ⊗ₖ posDFT1D n

@[simp, grind =]
lemma posDFT2D_apply (n : ℕ) (p q : Fin n × Fin n) :
    posDFT2D n p q = posDFT1D n p.1 q.1 * posDFT1D n p.2 q.2 := rfl

/-- `posDFT2D n` is the conjugate transpose of `Matrix.unitaryDFT2D n n`. -/
theorem posDFT2D_eq_conjTranspose_unitaryDFT2D (n : ℕ) :
    posDFT2D n = (Matrix.unitaryDFT2D n n)ᴴ := by
  rw [posDFT2D, posDFT1D, ← Matrix.conjTranspose_kronecker, Matrix.unitaryDFT2D_def]

@[simp]
theorem posDFT2D_mul_conjTranspose (n : ℕ) [NeZero n] : posDFT2D n * (posDFT2D n)ᴴ = 1 := by
  rw [posDFT2D_eq_conjTranspose_unitaryDFT2D, Matrix.conjTranspose_conjTranspose,
    Matrix.conjTranspose_mul_unitaryDFT2D]

@[simp]
theorem conjTranspose_mul_posDFT2D (n : ℕ) [NeZero n] : (posDFT2D n)ᴴ * posDFT2D n = 1 := by
  rw [posDFT2D_eq_conjTranspose_unitaryDFT2D, Matrix.conjTranspose_conjTranspose,
    Matrix.unitaryDFT2D_mul_conjTranspose]

/-- Flattened normalized positive-phase 2D DFT matrix on `Fin (n * n)`. -/
noncomputable def posDFT2DFlat (n : ℕ) : Matrix (Fin (n * n)) (Fin (n * n)) ℂ :=
  Matrix.reindex finProdFinEquiv finProdFinEquiv (posDFT2D n)

@[simp, grind =]
lemma posDFT2DFlat_apply (n : ℕ) (i j : Fin (n * n)) :
    posDFT2DFlat n i j = posDFT2D n (finProdFinEquiv.symm i) (finProdFinEquiv.symm j) := rfl

/-- `posDFT2DFlat n` is the conjugate transpose of `Matrix.unitaryDFT2DFlat n n`. -/
theorem posDFT2DFlat_eq_conjTranspose_unitaryDFT2DFlat (n : ℕ) :
    posDFT2DFlat n = (Matrix.unitaryDFT2DFlat n n)ᴴ := by
  rw [posDFT2DFlat, posDFT2D_eq_conjTranspose_unitaryDFT2D, Matrix.unitaryDFT2DFlat_def,
    Matrix.conjTranspose_reindex]

@[simp]
theorem posDFT2DFlat_mul_conjTranspose (n : ℕ) [NeZero n] :
    posDFT2DFlat n * (posDFT2DFlat n)ᴴ = 1 := by
  rw [posDFT2DFlat_eq_conjTranspose_unitaryDFT2DFlat, Matrix.conjTranspose_conjTranspose,
    Matrix.conjTranspose_mul_unitaryDFT2DFlat]

@[simp]
theorem conjTranspose_mul_posDFT2DFlat (n : ℕ) [NeZero n] :
    (posDFT2DFlat n)ᴴ * posDFT2DFlat n = 1 := by
  rw [posDFT2DFlat_eq_conjTranspose_unitaryDFT2DFlat, Matrix.conjTranspose_conjTranspose,
    Matrix.unitaryDFT2DFlat_mul_conjTranspose]

/-- Plancherel norm-square preservation for `posDFT2DFlat n`. -/
theorem sum_norm_sq_posDFT2DFlat_mulVec (n : ℕ) [NeZero n] (v : Fin (n * n) → ℂ) :
    ∑ k : Fin (n * n), ‖(posDFT2DFlat n *ᵥ v) k‖ ^ 2 = ∑ i : Fin (n * n), ‖v i‖ ^ 2 := by
  have hdot : dotProduct (star (posDFT2DFlat n *ᵥ v)) (posDFT2DFlat n *ᵥ v) =
      dotProduct (star v) v := by
    rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec,
      conjTranspose_mul_posDFT2DFlat, Matrix.one_mulVec]
  have hre : ∀ w : Fin (n * n) → ℂ, (dotProduct (star w) w).re = ∑ i : Fin (n * n), ‖w i‖ ^ 2 :=
    fun w ↦ by
      rw [dotProduct, Complex.re_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by
        rw [Pi.star_apply, Complex.star_def, mul_comm, Complex.mul_conj', ← Complex.ofReal_pow,
          Complex.ofReal_re]
  simpa only [hre] using congrArg Complex.re hdot

private lemma unitaryDFT1D_neg_eq_posDFT1D (n : ℕ) [NeZero n] (k j : Fin n) :
    Matrix.unitaryDFT1D n (-k) j = posDFT1D n k j := by
  have hnne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  rw [Matrix.unitaryDFT1D_apply, posDFT1D_apply]; congr 1
  by_cases hk : (k : ℕ) = 0
  · obtain rfl : k = 0 := Fin.ext hk; simp
  · have hneg : ((-k : Fin n) : ℕ) = n - k := by
      rw [Fin.val_neg' k, Nat.mod_eq_of_lt (by omega)]
    rw [hneg, Nat.cast_sub k.isLt.le]
    have hsplit : -(2 * ↑Real.pi * Complex.I * ((n : ℂ) - (k : ℂ)) * (j : ℂ) / (n : ℂ)) =
        2 * ↑Real.pi * Complex.I * (k : ℂ) * (j : ℂ) / (n : ℂ) +
          ((-(j : ℤ) : ℤ) : ℂ) * (2 * ↑Real.pi * Complex.I) := by
      push_cast; field_simp [hnne]; ring
    rw [hsplit, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

private lemma unitaryDFT2D_neg_eq_posDFT2D (n : ℕ) [NeZero n] (k j : Fin n × Fin n) :
    Matrix.unitaryDFT2D n n (-k.1, -k.2) j = posDFT2D n k j := by
  rw [Matrix.unitaryDFT2D_apply, posDFT2D, Matrix.kronecker_apply,
    unitaryDFT1D_neg_eq_posDFT1D, unitaryDFT1D_neg_eq_posDFT1D]

/-- BCCB eigenvalue vector `√N • (posDFT2D n *ᵥ M.col (0, 0))` on `Fin n × Fin n`. -/
noncomputable def bccbEig2D (n : ℕ) [NeZero n] (M : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ)
    (k : Fin n × Fin n) : ℂ :=
  Real.sqrt ((n * n : ℕ) : ℝ) • (posDFT2D n *ᵥ fun p ↦ M p (0, 0)) k

/-- Flattened BCCB eigenvalue vector `√N • (posDFT2DFlat n *ᵥ M.col 0)` on `Fin (n * n)`. -/
noncomputable def bccbEigFlat (n : ℕ) [NeZero n] (M : Matrix (Fin (n * n)) (Fin (n * n)) ℂ)
    (k : Fin (n * n)) : ℂ :=
  Real.sqrt ((n * n : ℕ) : ℝ) • (posDFT2DFlat n *ᵥ M.col 0) k

/-- Spectral decomposition of any BCCB matrix `M` with `posDFT2D n`:
`M = Fᴴ * diag(√N • (F *ᵥ c₁)) * F`. -/
theorem isBCCB2D_eq_conjTranspose_mul_diagonal_posDFT2D {n : ℕ} [NeZero n]
    {M : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ} (hM : Matrix.IsBCCB2D M) :
    M = (posDFT2D n)ᴴ * Matrix.diagonal (bccbEig2D n M) * posDFT2D n := by
  have hU := hM.eq_conjTranspose_mul_diagonal_unitaryDFT2D
  ext p q; conv_lhs => rw [hU]
  simp only [Matrix.mul_apply, Matrix.diagonal_apply, mul_ite, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, ↓reduceIte, Matrix.conjTranspose_apply, bccbEig2D]
  refine (Equiv.sum_comp (Equiv.neg (Fin n × Fin n)) _).symm.trans (Finset.sum_congr rfl
    fun η _ ↦ ?_)
  have h3 : (Matrix.unitaryDFT2D n n *ᵥ fun r ↦ M r (0, 0)) (-η) =
      (posDFT2D n *ᵥ fun r ↦ M r (0, 0)) η := by
    simp only [Matrix.mulVec, dotProduct]
    exact Finset.sum_congr rfl fun r _ ↦ by
      have hne := unitaryDFT2D_neg_eq_posDFT2D n η r
      change Matrix.unitaryDFT2D n n (-η.1, -η.2) r * M r (0, 0) = _
      rw [hne]
  change star (Matrix.unitaryDFT2D n n (-η.1, -η.2) p) *
      (Real.sqrt ((n * n : ℕ) : ℝ) • (Matrix.unitaryDFT2D n n *ᵥ fun r ↦ M r (0, 0)) (-η)) *
      Matrix.unitaryDFT2D n n (-η.1, -η.2) q = _
  rw [unitaryDFT2D_neg_eq_posDFT2D n η p, unitaryDFT2D_neg_eq_posDFT2D n η q, h3]

/-- Flattened spectral decomposition of any BCCB matrix `M` on `Fin (n * n)` with
`posDFT2DFlat n`: `M = Fᴴ * diag(√N • (F *ᵥ M.col 0)) * F`. -/
theorem isBCCB2D_eq_conjTranspose_mul_diagonal_posDFT2DFlat {n : ℕ} [NeZero n]
    {M : Matrix (Fin (n * n)) (Fin (n * n)) ℂ}
    (hM : Matrix.IsBCCB2D (Matrix.reindex finProdFinEquiv.symm finProdFinEquiv.symm M)) :
    M = (posDFT2DFlat n)ᴴ * Matrix.diagonal (bccbEigFlat n M) * posDFT2DFlat n := by
  let M2D := Matrix.reindex finProdFinEquiv.symm finProdFinEquiv.symm M
  have h2D := isBCCB2D_eq_conjTranspose_mul_diagonal_posDFT2D hM
  have h0 : finProdFinEquiv (0, 0) = (0 : Fin (n * n)) := Fin.ext rfl
  have heig : ∀ k : Fin (n * n), bccbEigFlat n M k = bccbEig2D n M2D (finProdFinEquiv.symm k) := by
    intro k; simp only [bccbEigFlat, bccbEig2D, M2D, Matrix.mulVec, dotProduct, posDFT2DFlat,
      Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.col_apply]
    congr 1
    exact (Fintype.sum_equiv (finProdFinEquiv (m := n) (n := n))
      (fun p ↦ posDFT2D n (finProdFinEquiv.symm k) p * M (finProdFinEquiv p) 0)
      (fun i ↦ posDFT2D n (finProdFinEquiv.symm k) (finProdFinEquiv.symm i) * M i 0)
      fun p ↦ by simp only [Equiv.symm_apply_apply]).symm.trans
      (Finset.sum_congr rfl fun p _ ↦ by rw [← h0]; rfl)
  have hdiag : Matrix.reindex finProdFinEquiv finProdFinEquiv (Matrix.diagonal (bccbEig2D n M2D)) =
      Matrix.diagonal (bccbEigFlat n M) := by
    rw [Matrix.reindex_apply]; ext i j
    rw [Matrix.submatrix_apply, Matrix.diagonal_apply, Matrix.diagonal_apply]
    by_cases h1 : i = j
    · subst h1; simp [heig]
    · have hne : finProdFinEquiv.symm i ≠ finProdFinEquiv.symm j :=
        finProdFinEquiv.symm.injective.ne h1
      simp only [h1, hne, ite_false]
  have hM_re : Matrix.reindex finProdFinEquiv finProdFinEquiv M2D = M := by
    ext i j; dsimp only [M2D]; rw [Matrix.reindex_apply, Matrix.submatrix_apply,
      Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm, Equiv.apply_symm_apply,
      Equiv.apply_symm_apply]
  calc M = Matrix.reindex finProdFinEquiv finProdFinEquiv M2D := hM_re.symm
    _ = Matrix.reindex finProdFinEquiv finProdFinEquiv
          ((posDFT2D n)ᴴ * Matrix.diagonal (bccbEig2D n M2D) * posDFT2D n) := by rw [← h2D]
    _ = (posDFT2DFlat n)ᴴ * Matrix.diagonal (bccbEigFlat n M) * posDFT2DFlat n := by
        rw [posDFT2DFlat, Matrix.conjTranspose_reindex, ← hdiag]
        simp only [Matrix.reindex_apply, Matrix.submatrix_mul_equiv]

private lemma posDFT1D_neg_one (n : ℕ) [NeZero n] (k : Fin n) :
    posDFT1D n k (-1) = (Real.sqrt n : ℂ)⁻¹ *
      Complex.exp (-(2 * ↑Real.pi * Complex.I * (k : ℂ) / (n : ℂ))) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne n)
  rcases eq_or_ne m 0 with rfl | hm
  · obtain rfl : k = 0 := Subsingleton.elim k 0; simp [posDFT1D_apply]
  · have hval : ((-1 : Fin (m + 1)) : ℕ) = m := by
      rw [Fin.val_neg']; change (m + 1 - 1 % (m + 1)) % (m + 1) = m
      rw [Nat.mod_eq_of_lt (by omega : 1 < m + 1), Nat.add_sub_cancel,
        Nat.mod_eq_of_lt (Nat.lt_succ_self m)]
    rw [posDFT1D_apply, hval]; congr 1
    have hsplit : 2 * ↑Real.pi * Complex.I * (k : ℂ) * (m : ℂ) / ((m + 1 : ℕ) : ℂ) =
        -(2 * ↑Real.pi * Complex.I * (k : ℂ) / ((m + 1 : ℕ) : ℂ)) +
          (k.val : ℕ) * (2 * ↑Real.pi * Complex.I) := by
      have hm1 : ((m + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
      push_cast; field_simp [hm1]; ring
    rw [hsplit, Complex.exp_add, Complex.exp_nat_mul_two_pi_mul_I, mul_one]

private lemma star_sub_one_mul_self_exp (n : ℕ) [NeZero n] (k : Fin n) :
    star (Complex.exp (-(2 * ↑Real.pi * Complex.I * (k : ℂ) / (n : ℂ))) - 1) *
        (Complex.exp (-(2 * ↑Real.pi * Complex.I * (k : ℂ) / (n : ℂ))) - 1) =
      (Matrix.periodicLaplacianEig n ((ZMod.finEquiv n) k) : ℂ) := by
  let θ : ℝ := 2 * Real.pi * (k.val : ℝ) / (n : ℝ)
  have harg : -(2 * ↑Real.pi * Complex.I * (k : ℂ) / (n : ℂ)) = -(↑θ * Complex.I) := by
    simp only [θ]; push_cast; ring
  have hexp : Complex.exp (-(↑θ * Complex.I)) =
      (Real.cos θ : ℂ) - (Real.sin θ : ℂ) * Complex.I := by
    rw [show -(↑θ * Complex.I) = ((-θ : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_ofReal_mul_I]; simp [Real.cos_neg, Real.sin_neg, sub_eq_add_neg]
  have hcos : (Matrix.periodicLaplacianEig n ((ZMod.finEquiv n) k) : ℂ) =
      2 - 2 * (Real.cos θ : ℂ) := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne n)
    rw [Matrix.periodicLaplacianEig_eq_two_sub_two_cos]
    simp only [θ, ZMod.finEquiv, Complex.ofReal_sub, Complex.ofReal_ofNat, Complex.ofReal_mul]; rfl
  rw [harg, hexp, hcos]
  have hcs : (Real.cos θ : ℂ) ^ 2 + (Real.sin θ : ℂ) ^ 2 = 1 := by
    exact_mod_cast Real.cos_sq_add_sin_sq θ
  simp only [star_sub, star_one, Complex.star_def, Complex.conj_ofReal, map_mul, Complex.conj_I]
  calc ((Real.cos θ : ℂ) - (Real.sin θ : ℂ) * -Complex.I - 1) *
        ((Real.cos θ : ℂ) - (Real.sin θ : ℂ) * Complex.I - 1)
      = (Real.cos θ : ℂ) ^ 2 - (Real.sin θ : ℂ) ^ 2 * Complex.I ^ 2 + 1 - 2 * (Real.cos θ : ℂ) :=
        by ring
    _ = (Real.cos θ : ℂ) ^ 2 + (Real.sin θ : ℂ) ^ 2 + 1 - 2 * (Real.cos θ : ℂ) := by
        rw [Complex.I_sq]; ring
    _ = 2 - 2 * (Real.cos θ : ℂ) := by rw [hcs]; ring

private lemma sum_posDFT1D_tvDiff1D (n : ℕ) [NeZero n] (k : Fin n) :
    (Real.sqrt n : ℂ) * ∑ q : Fin n, posDFT1D n k q * (tvDiff1D n q 0 : ℂ) =
      Complex.exp (-(2 * ↑Real.pi * Complex.I * (k : ℂ) / (n : ℂ))) - 1 := by
  have hsqrt_ne : (Real.sqrt n : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (NeZero.pos n))).ne'
  have h1 : ∑ q : Fin n, posDFT1D n k q * (if (0 : Fin n) = q + 1 then (1 : ℂ) else 0) =
      posDFT1D n k (-1) := by
    rw [Finset.sum_eq_single (-1)]
    · simp
    · intro q _ hq; by_cases h0 : (0 : Fin n) = q + 1
      · exact absurd (eq_neg_of_add_eq_zero_left h0.symm) hq
      · simp [h0]
    · intro h; exact absurd (Finset.mem_univ (-1)) h
  have h2 : ∑ q : Fin n, posDFT1D n k q * (if (0 : Fin n) = q then (1 : ℂ) else 0) =
      posDFT1D n k 0 := by
    rw [Finset.sum_eq_single 0]
    · simp
    · intro q _ hq; simp [hq.symm]
    · intro h; exact absurd (Finset.mem_univ 0) h
  have hite : ∀ q : Fin n, (tvDiff1D n q 0 : ℂ) =
      (if (0 : Fin n) = q + 1 then (1 : ℂ) else 0) - if (0 : Fin n) = q then 1 else 0 :=
    fun q ↦ by rw [tvDiff1D_apply]; split_ifs <;> simp
  simp_rw [hite, mul_sub, Finset.sum_sub_distrib, h1, h2]
  rw [posDFT1D_neg_one, show posDFT1D n k 0 = (Real.sqrt n : ℂ)⁻¹ by simp [posDFT1D_apply]]
  field_simp [hsqrt_ne]

private lemma bccbEigFlat_tvBlock_apply (n : ℕ) [NeZero n] (k : Fin (n * n)) :
    let p := finProdFinEquiv.symm k
    bccbEigFlat n ((tvBlockYFin n).map Complex.ofReal) k =
        Complex.exp (-(2 * ↑Real.pi * Complex.I * (p.1 : ℂ) / (n : ℂ))) - 1 ∧
      bccbEigFlat n ((tvBlockXFin n).map Complex.ofReal) k =
        Complex.exp (-(2 * ↑Real.pi * Complex.I * (p.2 : ℂ) / (n : ℂ))) - 1 := by
  intro p
  have hsqrt : (Real.sqrt ((n * n : ℕ) : ℝ) : ℂ) = (Real.sqrt n : ℂ) * (Real.sqrt n : ℂ) := by
    rw [Nat.cast_mul, Real.sqrt_mul (Nat.cast_nonneg n), Complex.ofReal_mul]
  have hsqrt_ne : (Real.sqrt n : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (NeZero.pos n))).ne'
  have h0s : finProdFinEquiv.symm (0 : Fin (n * n)) = (0, 0) := by ext <;> simp
  have hp10 : posDFT1D n p.1 0 = (Real.sqrt n : ℂ)⁻¹ := by simp [posDFT1D_apply]
  have hp20 : posDFT1D n p.2 0 = (Real.sqrt n : ℂ)⁻¹ := by simp [posDFT1D_apply]
  constructor
  · rw [bccbEigFlat, Complex.real_smul, Matrix.mulVec, dotProduct]
    have hsum : ∑ j : Fin (n * n),
        posDFT2DFlat n k j * (((tvBlockYFin n).map Complex.ofReal).col 0) j =
        (∑ q₁ : Fin n, posDFT1D n p.1 q₁ * (tvDiff1D n q₁ 0 : ℂ)) * posDFT1D n p.2 0 := by
      rw [← (finProdFinEquiv (m := n) (n := n)).sum_comp, Fintype.sum_prod_type, Finset.sum_mul]
      refine Finset.sum_congr rfl fun q₁ _ ↦ ?_
      rw [Finset.sum_eq_single 0]
      · simp only [posDFT2DFlat, posDFT2D, tvBlockYFin, tvBlockY, Matrix.reindex_apply,
          Matrix.submatrix_apply, Matrix.kronecker_apply, Matrix.map_apply, Matrix.col_apply,
          Equiv.symm_apply_apply, h0s, Matrix.one_apply, ite_true, mul_one]
        change posDFT1D n p.1 q₁ * posDFT1D n p.2 0 * (tvDiff1D n q₁ 0 : ℂ) = _; ring
      · intro q₂ _ hq2
        simp [posDFT2DFlat, tvBlockYFin, tvBlockY, h0s, hq2]
      · intro h; exact absurd (Finset.mem_univ 0) h
    rw [hsum, hsqrt, hp20]; field_simp [hsqrt_ne]; rw [sum_posDFT1D_tvDiff1D]
  · rw [bccbEigFlat, Complex.real_smul, Matrix.mulVec, dotProduct]
    have hsum : ∑ j : Fin (n * n),
        posDFT2DFlat n k j * (((tvBlockXFin n).map Complex.ofReal).col 0) j =
        posDFT1D n p.1 0 * ∑ q₂ : Fin n, posDFT1D n p.2 q₂ * (tvDiff1D n q₂ 0 : ℂ) := by
      rw [← (finProdFinEquiv (m := n) (n := n)).sum_comp, Fintype.sum_prod_type_right,
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun q₂ _ ↦ ?_
      rw [Finset.sum_eq_single 0]
      · simp only [posDFT2DFlat, posDFT2D, tvBlockXFin, tvBlockX, Matrix.reindex_apply,
          Matrix.submatrix_apply, Matrix.kronecker_apply, Matrix.map_apply, Matrix.col_apply,
          Equiv.symm_apply_apply, h0s, Matrix.one_apply, ite_true, one_mul]
        change posDFT1D n p.1 0 * posDFT1D n p.2 q₂ * (tvDiff1D n q₂ 0 : ℂ) = _; ring
      · intro q₁ _ hq1
        simp [posDFT2DFlat, tvBlockXFin, tvBlockX, h0s, hq1]
      · intro h; exact absurd (Finset.mem_univ 0) h
    rw [hsum, hsqrt, hp10]; field_simp [hsqrt_ne]; rw [sum_posDFT1D_tvDiff1D]

/-- Exact identification of the spectral TV eigenvalues `|λ_y|^2 + |λ_x|^2` with
`Matrix.periodicLaplacian2DEig`. -/
theorem bccbEigFlat_tvBlock_sq_sum (n : ℕ) [NeZero n] (k : Fin (n * n)) :
    star (bccbEigFlat n ((tvBlockYFin n).map Complex.ofReal) k) *
        bccbEigFlat n ((tvBlockYFin n).map Complex.ofReal) k +
      star (bccbEigFlat n ((tvBlockXFin n).map Complex.ofReal) k) *
        bccbEigFlat n ((tvBlockXFin n).map Complex.ofReal) k =
      (Matrix.periodicLaplacian2DEig n ((zmodProdEquivFlat n).symm k) : ℂ) := by
  obtain ⟨hY, hX⟩ := bccbEigFlat_tvBlock_apply n k
  rw [hY, hX, star_sub_one_mul_self_exp, star_sub_one_mul_self_exp, ← Complex.ofReal_add,
    Matrix.periodicLaplacian2DEig_def]; rfl

end PositivePhaseDFT

end Papers.arxiv_2102_10327
