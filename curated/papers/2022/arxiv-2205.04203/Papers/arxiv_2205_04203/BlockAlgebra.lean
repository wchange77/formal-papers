module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Katherine J. Pearce, Ilse C. F. Ipsen,
   Mansoor A. Haider, Arvind K. Saibaba, Ralph C. Smith, "Robust Parameter Identifiability
   Analysis via Column Subset Selection", arXiv:2205.04203, https://arxiv.org/abs/2205.04203.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2205_04203.Defs

import PaperLib.NumericalAnalysis.LinearAlgebra.RankReduction.CPQR

/-!
# Block Matrix Calculus, Embedded Permutations, and Real Thin QR / Singular-Pair Helpers

Algebraic identities for the `Fin`-indexed block partitions (`colBlockLeft`, `colBlockRight`,
`block11`–`block22`, `fromFinBlocks`, `blockDiagJoin`), orthonormal/orthogonal equivalence
(`isOrthonormalCols_iff_mem_orthogonalGroup`), embedded permutations (`embedPermLeft`,
`embedPermRight`), permutation matrix identities (`mul_permMatrixHom`, `permMatrixHom_transpose`,
`permMatrixHom_isOrthonormalCols`, `permMatrixHom_transpose_mulVec`), real thin QR existence
(`exists_thin_qr_real`), and singular-pair extraction (`exists_singPair`), all inside
`namespace Papers.«arxiv-2205.04203»`.
-/

public section

open scoped Matrix

namespace Papers.arxiv_2205_04203

/-! ### 1. Block Partition Reconstruction and Multiplication -/

section BlockAlgebra

/-- Split a sum over `Fin p` at `k ≤ p` into `Fin k` and `Fin (p - k)`. -/
theorem sum_fin_split {p : ℕ} (k : ℕ) (hk : k ≤ p) {α : Type*} [AddCommMonoid α] (f : Fin p → α) :
    (∑ i : Fin p, f i) =
      (∑ i : Fin k, f (Fin.castLE hk i)) + ∑ j : Fin (p - k), f ⟨k + j.1, by omega⟩ := by
  let e : Fin (k + (p - k)) ≃ Fin p := finCongr (Nat.add_sub_of_le hk)
  rw [← Equiv.sum_comp e f, Fin.sum_univ_add]
  rfl

/-- Reassembling the four blocks of `A` recovers `A`. -/
theorem fromFinBlocks_eq_self {p : ℕ} (k : ℕ) (hk : k ≤ p) (A : Matrix (Fin p) (Fin p) ℝ) :
    fromFinBlocks k hk (block11 k hk A) (block12 k hk A) (block21 k hk A) (block22 k hk A) = A := by
  ext i j
  simp only [fromFinBlocks_apply, block11_apply, block12_apply, block21_apply, block22_apply]
  split_ifs with hi hj hj <;> congr 1 <;> ext <;> simp <;> omega

@[simp] theorem block11_fromFinBlocks {p : ℕ} (k : ℕ) (hk : k ≤ p)
    (A₁₁ : Matrix (Fin k) (Fin k) ℝ) (A₁₂ : Matrix (Fin k) (Fin (p - k)) ℝ)
    (A₂₁ : Matrix (Fin (p - k)) (Fin k) ℝ) (A₂₂ : Matrix (Fin (p - k)) (Fin (p - k)) ℝ) :
    block11 k hk (fromFinBlocks k hk A₁₁ A₁₂ A₂₁ A₂₂) = A₁₁ := by
  ext i j; simp [i.2, j.2]

@[simp] theorem block12_fromFinBlocks {p : ℕ} (k : ℕ) (hk : k ≤ p)
    (A₁₁ : Matrix (Fin k) (Fin k) ℝ) (A₁₂ : Matrix (Fin k) (Fin (p - k)) ℝ)
    (A₂₁ : Matrix (Fin (p - k)) (Fin k) ℝ) (A₂₂ : Matrix (Fin (p - k)) (Fin (p - k)) ℝ) :
    block12 k hk (fromFinBlocks k hk A₁₁ A₁₂ A₂₁ A₂₂) = A₁₂ := by
  ext i j; simp [i.2]

@[simp] theorem block21_fromFinBlocks {p : ℕ} (k : ℕ) (hk : k ≤ p)
    (A₁₁ : Matrix (Fin k) (Fin k) ℝ) (A₁₂ : Matrix (Fin k) (Fin (p - k)) ℝ)
    (A₂₁ : Matrix (Fin (p - k)) (Fin k) ℝ) (A₂₂ : Matrix (Fin (p - k)) (Fin (p - k)) ℝ) :
    block21 k hk (fromFinBlocks k hk A₁₁ A₁₂ A₂₁ A₂₂) = A₂₁ := by
  ext i j; simp [j.2]

@[simp] theorem block22_fromFinBlocks {p : ℕ} (k : ℕ) (hk : k ≤ p)
    (A₁₁ : Matrix (Fin k) (Fin k) ℝ) (A₁₂ : Matrix (Fin k) (Fin (p - k)) ℝ)
    (A₂₁ : Matrix (Fin (p - k)) (Fin k) ℝ) (A₂₂ : Matrix (Fin (p - k)) (Fin (p - k)) ℝ) :
    block22 k hk (fromFinBlocks k hk A₁₁ A₁₂ A₂₁ A₂₂) = A₂₂ := by
  ext i j; simp

/-- Transpose of a four-block `Fin`-indexed matrix. -/
theorem fromFinBlocks_transpose {p : ℕ} (k : ℕ) (hk : k ≤ p)
    (A₁₁ : Matrix (Fin k) (Fin k) ℝ) (A₁₂ : Matrix (Fin k) (Fin (p - k)) ℝ)
    (A₂₁ : Matrix (Fin (p - k)) (Fin k) ℝ) (A₂₂ : Matrix (Fin (p - k)) (Fin (p - k)) ℝ) :
    (fromFinBlocks k hk A₁₁ A₁₂ A₂₁ A₂₂)ᵀ = fromFinBlocks k hk A₁₁ᵀ A₂₁ᵀ A₁₂ᵀ A₂₂ᵀ := by
  ext i j
  simp only [Matrix.transpose_apply, fromFinBlocks_apply]
  split_ifs <;> rfl

/-- Product of two four-block `Fin`-indexed matrices. -/
theorem fromFinBlocks_mul {p : ℕ} (k : ℕ) (hk : k ≤ p)
    (A₁₁ : Matrix (Fin k) (Fin k) ℝ) (A₁₂ : Matrix (Fin k) (Fin (p - k)) ℝ)
    (A₂₁ : Matrix (Fin (p - k)) (Fin k) ℝ) (A₂₂ : Matrix (Fin (p - k)) (Fin (p - k)) ℝ)
    (B₁₁ : Matrix (Fin k) (Fin k) ℝ) (B₁₂ : Matrix (Fin k) (Fin (p - k)) ℝ)
    (B₂₁ : Matrix (Fin (p - k)) (Fin k) ℝ) (B₂₂ : Matrix (Fin (p - k)) (Fin (p - k)) ℝ) :
    fromFinBlocks k hk A₁₁ A₁₂ A₂₁ A₂₂ * fromFinBlocks k hk B₁₁ B₁₂ B₂₁ B₂₂ =
      fromFinBlocks k hk (A₁₁ * B₁₁ + A₁₂ * B₂₁) (A₁₁ * B₁₂ + A₁₂ * B₂₂)
        (A₂₁ * B₁₁ + A₂₂ * B₂₁) (A₂₁ * B₁₂ + A₂₂ * B₂₂) := by
  ext i j
  rw [Matrix.mul_apply, sum_fin_split k hk]
  simp only [fromFinBlocks_apply, Matrix.add_apply, Matrix.mul_apply, Fin.val_castLE]
  split_ifs with hi hj hj
  · congr 1
    · exact Finset.sum_congr rfl fun t _ ↦ by simp [t.2]
    · exact Finset.sum_congr rfl fun t _ ↦ by
        have ht : ¬ k + t.1 < k := by omega
        simp [ht]
  · congr 1
    · exact Finset.sum_congr rfl fun t _ ↦ by simp [t.2]
    · exact Finset.sum_congr rfl fun t _ ↦ by
        have ht : ¬ k + t.1 < k := by omega
        simp [ht]
  · congr 1
    · exact Finset.sum_congr rfl fun t _ ↦ by simp [t.2]
    · exact Finset.sum_congr rfl fun t _ ↦ by
        have ht : ¬ k + t.1 < k := by omega
        simp [ht]
  · congr 1
    · exact Finset.sum_congr rfl fun t _ ↦ by simp [t.2]
    · exact Finset.sum_congr rfl fun t _ ↦ by
        have ht : ¬ k + t.1 < k := by omega
        simp [ht]

/-- The block-diagonal join of identity matrices is the identity matrix. -/
@[simp] theorem blockDiagJoin_one {p : ℕ} (k : ℕ) (hk : k ≤ p) :
    blockDiagJoin k hk (1 : Matrix (Fin k) (Fin k) ℝ) (1 : Matrix (Fin (p - k)) (Fin (p - k)) ℝ) =
      1 := by
  ext i j
  simp only [blockDiagJoin_apply, Matrix.one_apply, Fin.ext_iff]
  split_ifs with hi hj hj <;> simp <;> omega

/-- Transpose of a block-diagonal join. -/
theorem blockDiagJoin_transpose {p : ℕ} (k : ℕ) (hk : k ≤ p)
    (A : Matrix (Fin k) (Fin k) ℝ) (B : Matrix (Fin (p - k)) (Fin (p - k)) ℝ) :
    (blockDiagJoin k hk A B)ᵀ = blockDiagJoin k hk Aᵀ Bᵀ := by
  rw [blockDiagJoin_def, blockDiagJoin_def, fromFinBlocks_transpose, Matrix.transpose_zero,
    Matrix.transpose_zero]

/-- Product of two block-diagonal joins. -/
theorem blockDiagJoin_mul {p : ℕ} (k : ℕ) (hk : k ≤ p)
    (A₁ A₂ : Matrix (Fin k) (Fin k) ℝ) (B₁ B₂ : Matrix (Fin (p - k)) (Fin (p - k)) ℝ) :
    blockDiagJoin k hk A₁ B₁ * blockDiagJoin k hk A₂ B₂ =
      blockDiagJoin k hk (A₁ * A₂) (B₁ * B₂) := by
  simp [blockDiagJoin_def, fromFinBlocks_mul]

/-- A block-diagonal join of orthonormal-column matrices has orthonormal columns. -/
theorem blockDiagJoin_isOrthonormalCols {p : ℕ} (k : ℕ) (hk : k ≤ p)
    {A : Matrix (Fin k) (Fin k) ℝ} {B : Matrix (Fin (p - k)) (Fin (p - k)) ℝ}
    (hA : A.IsOrthonormalCols) (hB : B.IsOrthonormalCols) :
    (blockDiagJoin k hk A B).IsOrthonormalCols := by
  rw [Matrix.isOrthonormalCols_iff, blockDiagJoin_transpose, blockDiagJoin_mul,
    Matrix.isOrthonormalCols_iff.mp hA, Matrix.isOrthonormalCols_iff.mp hB, blockDiagJoin_one]

/-- A square real matrix has orthonormal columns iff it belongs to `Matrix.orthogonalGroup`. -/
theorem isOrthonormalCols_iff_mem_orthogonalGroup {p : ℕ} (Q : Matrix (Fin p) (Fin p) ℝ) :
    Q.IsOrthonormalCols ↔ Q ∈ Matrix.orthogonalGroup (Fin p) ℝ := by
  rw [Matrix.isOrthonormalCols_iff, Matrix.mem_orthogonalGroup_iff']

/-- A block-diagonal join of orthogonal matrices is orthogonal. -/
theorem blockDiagJoin_mem_orthogonalGroup {p : ℕ} (k : ℕ) (hk : k ≤ p)
    {A : Matrix (Fin k) (Fin k) ℝ} {B : Matrix (Fin (p - k)) (Fin (p - k)) ℝ}
    (hA : A ∈ Matrix.orthogonalGroup (Fin k) ℝ)
    (hB : B ∈ Matrix.orthogonalGroup (Fin (p - k)) ℝ) :
    blockDiagJoin k hk A B ∈ Matrix.orthogonalGroup (Fin p) ℝ :=
  (isOrthonormalCols_iff_mem_orthogonalGroup _).mp <|
    blockDiagJoin_isOrthonormalCols k hk
      ((isOrthonormalCols_iff_mem_orthogonalGroup A).mpr hA)
      ((isOrthonormalCols_iff_mem_orthogonalGroup B).mpr hB)

/-- Four-block upper-triangularity criterion when the `(2, 1)` block vanishes. -/
theorem isUpperTriangular_fromFinBlocks_zero21 {p : ℕ} (k : ℕ) (hk : k ≤ p)
    {A₁₁ : Matrix (Fin k) (Fin k) ℝ} {A₁₂ : Matrix (Fin k) (Fin (p - k)) ℝ}
    {A₂₂ : Matrix (Fin (p - k)) (Fin (p - k)) ℝ}
    (h₁₁ : A₁₁.IsUpperTriangular) (h₂₂ : A₂₂.IsUpperTriangular) :
    (fromFinBlocks k hk A₁₁ A₁₂ 0 A₂₂).IsUpperTriangular := by
  intro i j hji
  simp only [fromFinBlocks_apply, Matrix.zero_apply]
  have hlt : j.1 < i.1 := hji
  split_ifs with hi hj hj
  · exact h₁₁ (show (⟨j.1, hj⟩ : Fin k) < ⟨i.1, hi⟩ from hlt)
  · omega
  · rfl
  · exact h₂₂ (show (⟨j.1 - k, by omega⟩ : Fin (p - k)) < ⟨i.1 - k, by omega⟩ by
      simp only [Fin.lt_def]; omega)

/-- The leading principal block of an upper-triangular matrix is upper triangular. -/
theorem block11_isUpperTriangular {p : ℕ} (k : ℕ) (hk : k ≤ p) {R : Matrix (Fin p) (Fin p) ℝ}
    (hR : R.IsUpperTriangular) : (block11 k hk R).IsUpperTriangular := by
  intro i j hji
  rw [block11_apply]
  exact hR (show (Fin.castLE hk j : Fin p) < Fin.castLE hk i from hji)

/-- The trailing principal block of an upper-triangular matrix is upper triangular. -/
theorem block22_isUpperTriangular {p : ℕ} (k : ℕ) (hk : k ≤ p) {R : Matrix (Fin p) (Fin p) ℝ}
    (hR : R.IsUpperTriangular) : (block22 k hk R).IsUpperTriangular := by
  intro i j hji
  rw [block22_apply]
  exact hR (show (⟨k + j.1, by omega⟩ : Fin p) < ⟨k + i.1, by omega⟩ by
    simp only [Fin.lt_def]; have : j.1 < i.1 := hji; omega)

/-- The bottom-left block `block21` of an upper-triangular matrix vanishes. -/
theorem block21_eq_zero_of_isUpperTriangular {p : ℕ} (k : ℕ) (hk : k ≤ p)
    {R : Matrix (Fin p) (Fin p) ℝ} (hR : R.IsUpperTriangular) : block21 k hk R = 0 := by
  ext i j
  rw [block21_apply, Matrix.zero_apply]
  exact hR (show (Fin.castLE hk j : Fin p) < ⟨k + i.1, by omega⟩ by
    simp only [Fin.lt_def, Fin.val_castLE]; omega)

/-- Leading columns of `Q * R` when `block21 k hk R = 0`: `(Q * R)₁ = Q₁ * R₁₁`. -/
theorem colBlockLeft_mul_of_block21_eq_zero {n p : ℕ} (k : ℕ) (hk : k ≤ p)
    (Q : Matrix (Fin n) (Fin p) ℝ) {R : Matrix (Fin p) (Fin p) ℝ} (h21 : block21 k hk R = 0) :
    colBlockLeft k hk (Q * R) = colBlockLeft k hk Q * block11 k hk R := by
  ext i j
  rw [colBlockLeft_apply, Matrix.mul_apply, sum_fin_split k hk, Matrix.mul_apply]
  have hzero :
      ∑ t : Fin (p - k), Q i ⟨k + t.1, by omega⟩ * R ⟨k + t.1, by omega⟩ (Fin.castLE hk j) = 0 :=
    Finset.sum_eq_zero fun t _ ↦ by
    have ht : R ⟨k + t.1, by omega⟩ (Fin.castLE hk j) = 0 := by
      simpa only [block21_apply, Matrix.zero_apply] using congrFun (congrFun h21 t) j
    rw [ht, mul_zero]
  rw [hzero, add_zero]
  simp only [colBlockLeft_apply, block11_apply]

/-- Trailing columns of `Q * R`: `(Q * R)₂ = Q₁ * R₁₂ + Q₂ * R₂₂`. -/
theorem colBlockRight_mul {n p : ℕ} (k : ℕ) (hk : k ≤ p) (Q : Matrix (Fin n) (Fin p) ℝ)
    (R : Matrix (Fin p) (Fin p) ℝ) :
    colBlockRight k hk (Q * R) =
      colBlockLeft k hk Q * block12 k hk R + colBlockRight k hk Q * block22 k hk R := by
  ext i j
  rw [colBlockRight_apply, Matrix.mul_apply, sum_fin_split k hk, Matrix.add_apply,
    Matrix.mul_apply, Matrix.mul_apply]
  simp only [colBlockLeft_apply, colBlockRight_apply, block12_apply, block22_apply]

/-- The leading `k` columns of an orthonormal-column matrix have orthonormal columns. -/
theorem colBlockLeft_isOrthonormalCols {n p : ℕ} (k : ℕ) (hk : k ≤ p)
    {Q : Matrix (Fin n) (Fin p) ℝ} (hQ : Q.IsOrthonormalCols) :
    (colBlockLeft k hk Q).IsOrthonormalCols := by
  rw [Matrix.isOrthonormalCols_iff] at hQ ⊢
  ext i j
  have h := congrFun (congrFun hQ (Fin.castLE hk i)) (Fin.castLE hk j)
  simpa only [Matrix.mul_apply, Matrix.transpose_apply, colBlockLeft_apply, Matrix.one_apply,
    (Fin.castLE_injective hk).eq_iff] using h

/-- The trailing `p - k` columns of an orthonormal-column matrix have orthonormal columns. -/
theorem colBlockRight_isOrthonormalCols {n p : ℕ} (k : ℕ) (hk : k ≤ p)
    {Q : Matrix (Fin n) (Fin p) ℝ} (hQ : Q.IsOrthonormalCols) :
    (colBlockRight k hk Q).IsOrthonormalCols := by
  rw [Matrix.isOrthonormalCols_iff] at hQ ⊢
  ext i j
  have h := congrFun (congrFun hQ ⟨k + i.1, by omega⟩) ⟨k + j.1, by omega⟩
  have hiff : ((⟨k + i.1, by omega⟩ : Fin p) = ⟨k + j.1, by omega⟩) ↔ i = j := by
    simp [Fin.ext_iff]
  simpa only [Matrix.mul_apply, Matrix.transpose_apply, colBlockRight_apply, Matrix.one_apply,
    hiff] using h

/-- Leading and trailing columns of an orthonormal-column matrix are mutually orthogonal. -/
theorem colBlockLeft_transpose_mul_colBlockRight {n p : ℕ} (k : ℕ) (hk : k ≤ p)
    {Q : Matrix (Fin n) (Fin p) ℝ} (hQ : Q.IsOrthonormalCols) :
    (colBlockLeft k hk Q)ᵀ * colBlockRight k hk Q = 0 := by
  rw [Matrix.isOrthonormalCols_iff] at hQ
  ext i j
  have hne : (Fin.castLE hk i : Fin p) ≠ ⟨k + j.1, by omega⟩ := by
    intro h; have := congrArg Fin.val h; simp at this; omega
  have h := congrFun (congrFun hQ (Fin.castLE hk i)) ⟨k + j.1, by omega⟩
  rw [Matrix.one_apply_ne hne] at h
  simpa only [Matrix.mul_apply, Matrix.transpose_apply, colBlockLeft_apply, colBlockRight_apply,
    Matrix.zero_apply] using h

/-- Trailing columns are orthogonal to leading columns: `Q₂ᵀ * Q₁ = 0`. -/
theorem colBlockRight_transpose_mul_colBlockLeft {n p : ℕ} (k : ℕ) (hk : k ≤ p)
    {Q : Matrix (Fin n) (Fin p) ℝ} (hQ : Q.IsOrthonormalCols) :
    (colBlockRight k hk Q)ᵀ * colBlockLeft k hk Q = 0 := by
  have h := congrArg Matrix.transpose (colBlockLeft_transpose_mul_colBlockRight k hk hQ)
  simpa only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_zero] using h

end BlockAlgebra

/-! ### 2. Permutation Matrix Homomorphism Identities -/

section PermAlgebra

/-- Right multiplication by `Matrix.permMatrixHom (R := ℝ) π` reindexes columns by `π`. -/
theorem mul_permMatrixHom {n p : ℕ} (A : Matrix (Fin n) (Fin p) ℝ) (π : Equiv.Perm (Fin p)) :
    A * Matrix.permMatrixHom (R := ℝ) π = A.submatrix id π := by
  rw [Matrix.permMatrixHom_apply, Matrix.mul_permMatrix, inv_inv]

/-- Transpose of `Matrix.permMatrixHom (R := ℝ) π` equals `Matrix.permMatrixHom (R := ℝ) π⁻¹`. -/
theorem permMatrixHom_transpose {p : ℕ} (π : Equiv.Perm (Fin p)) :
    (Matrix.permMatrixHom (R := ℝ) π)ᵀ = Matrix.permMatrixHom (R := ℝ) π⁻¹ := by
  simp [Matrix.permMatrixHom_apply, Matrix.transpose_permMatrix]

/-- Every real permutation matrix `Matrix.permMatrixHom (R := ℝ) π` has orthonormal columns. -/
theorem permMatrixHom_isOrthonormalCols {p : ℕ} (π : Equiv.Perm (Fin p)) :
    (Matrix.permMatrixHom (R := ℝ) π).IsOrthonormalCols := by
  rw [Matrix.isOrthonormalCols_iff, permMatrixHom_transpose, ← map_mul, inv_mul_cancel, map_one]

/-- Every real permutation matrix belongs to `Matrix.orthogonalGroup`. -/
theorem permMatrixHom_mem_orthogonalGroup {p : ℕ} (π : Equiv.Perm (Fin p)) :
    Matrix.permMatrixHom (R := ℝ) π ∈ Matrix.orthogonalGroup (Fin p) ℝ :=
  (isOrthonormalCols_iff_mem_orthogonalGroup _).mp (permMatrixHom_isOrthonormalCols π)

/-- Action of `(Matrix.permMatrixHom (R := ℝ) π)ᵀ` on a column vector: `(Pᵀ *ᵥ v) i = v (π i)`. -/
theorem permMatrixHom_transpose_mulVec {p : ℕ} (π : Equiv.Perm (Fin p)) (v : Fin p → ℝ) :
    (Matrix.permMatrixHom (R := ℝ) π)ᵀ *ᵥ v = v ∘ π := by
  rw [permMatrixHom_transpose, Matrix.permMatrixHom_apply, inv_inv, Matrix.permMatrix_mulVec]

/-- Permutation matrix of `embedPermLeft` is `blockDiagJoin k hk P' 1`. -/
theorem permMatrixHom_embedPermLeft {p : ℕ} (k : ℕ) (hk : k ≤ p) (π : Equiv.Perm (Fin k)) :
    Matrix.permMatrixHom (R := ℝ) (embedPermLeft k hk π) =
      blockDiagJoin k hk (Matrix.permMatrixHom (R := ℝ) π) 1 := by
  have h1 : Matrix.permMatrixHom (R := ℝ) (embedPermLeft k hk π) =
      (1 : Matrix (Fin p) (Fin p) ℝ).submatrix id (embedPermLeft k hk π) := by
    simpa only [Matrix.one_mul] using mul_permMatrixHom (1 : Matrix (Fin p) (Fin p) ℝ) _
  have hsub : Matrix.permMatrixHom (R := ℝ) π =
      (1 : Matrix (Fin k) (Fin k) ℝ).submatrix id π := by
    simpa only [Matrix.one_mul] using mul_permMatrixHom (1 : Matrix (Fin k) (Fin k) ℝ) π
  rw [h1]
  ext i j
  rw [Matrix.submatrix_apply, id_eq, embedPermLeft_apply, blockDiagJoin_apply]
  by_cases hi : i.1 < k <;> by_cases hj : j.1 < k
  · simp only [hi, hj, ↓reduceDIte, hsub, Matrix.submatrix_apply, id_eq, Matrix.one_apply,
      Fin.ext_iff, Fin.val_castLE]
  · simp only [Matrix.one_apply, hi, hj, ↓reduceDIte]
    have hne : i ≠ j := fun h ↦ hj (h ▸ hi)
    simp [hne]
  · simp only [Matrix.one_apply, hi, hj, ↓reduceDIte]
    have hne : i ≠ Fin.castLE hk (π ⟨j.1, hj⟩) := by
      intro h; have hv := congrArg Fin.val h; simp at hv; omega
    simp [hne]
  · simp only [Matrix.one_apply, hi, hj, ↓reduceDIte]
    have hiff : i = j ↔ (⟨i.1 - k, by omega⟩ : Fin (p - k)) = ⟨j.1 - k, by omega⟩ := by
      simp only [Fin.ext_iff]; omega
    simp [hiff]

/-- Permutation matrix of `embedPermRight` is `blockDiagJoin k hk 1 P'`. -/
theorem permMatrixHom_embedPermRight {p : ℕ} (k : ℕ) (hk : k ≤ p) (π : Equiv.Perm (Fin (p - k))) :
    Matrix.permMatrixHom (R := ℝ) (embedPermRight k hk π) =
      blockDiagJoin k hk 1 (Matrix.permMatrixHom (R := ℝ) π) := by
  have h1 : Matrix.permMatrixHom (R := ℝ) (embedPermRight k hk π) =
      (1 : Matrix (Fin p) (Fin p) ℝ).submatrix id (embedPermRight k hk π) := by
    simpa only [Matrix.one_mul] using mul_permMatrixHom (1 : Matrix (Fin p) (Fin p) ℝ) _
  have hsub : Matrix.permMatrixHom (R := ℝ) π =
      (1 : Matrix (Fin (p - k)) (Fin (p - k)) ℝ).submatrix id π := by
    simpa only [Matrix.one_mul] using mul_permMatrixHom (1 : Matrix (Fin (p - k)) (Fin (p - k)) ℝ) π
  rw [h1]
  ext i j
  rw [Matrix.submatrix_apply, id_eq, embedPermRight_apply, blockDiagJoin_apply]
  by_cases hi : i.1 < k <;> by_cases hj : j.1 < k
  · simp only [Matrix.one_apply, hi, hj, ↓reduceDIte]
    have hiff : i = j ↔ (⟨i.1, hi⟩ : Fin k) = ⟨j.1, hj⟩ := by
      simp only [Fin.ext_iff]
    simp [hiff]
  · simp only [Matrix.one_apply, hi, hj, ↓reduceDIte]
    have hne : i ≠ ⟨k + (π ⟨j.1 - k, by omega⟩).1, by omega⟩ := by
      intro h; have hv := congrArg Fin.val h; simp at hv; omega
    simp [hne]
  · simp only [Matrix.one_apply, hi, hj, ↓reduceDIte]
    have hne : i ≠ j := fun h ↦ hi (h ▸ hj)
    simp [hne]
  · simp only [Matrix.one_apply, hi, hj, ↓reduceDIte, hsub, Matrix.submatrix_apply, id_eq]
    have hiff :
        i = ⟨k + (π ⟨j.1 - k, by omega⟩).1, by omega⟩ ↔
          (⟨i.1 - k, by omega⟩ : Fin (p - k)) = π ⟨j.1 - k, by omega⟩ := by
      simp only [Fin.ext_iff]; omega
    simp [hiff]

end PermAlgebra

/-! ### 3. Real Thin QR Existence and Singular-Pair Extraction -/

section ExistenceBridges

/-- Every real matrix `S : Matrix (Fin n) (Fin p) ℝ` with `p ≤ n` admits a thin QR factorization
`S = Q * R` with nonnegative diagonal `IsNonnegDiag R` (and positive diagonal at full rank). -/
theorem exists_thin_qr_real {n p : ℕ} (hpn : p ≤ n) (S : Matrix (Fin n) (Fin p) ℝ) :
    ∃ (Q : Matrix (Fin n) (Fin p) ℝ) (R : Matrix (Fin p) (Fin p) ℝ),
      IsThinQR S Q R ∧ IsNonnegDiag R ∧ (S.rank = p → ∀ j : Fin p, 0 < R j j) := by
  obtain ⟨Q, R, hQ, hR_tri, hR_nn, hS, hfull⟩ := Matrix.exists_thin_qr_factorization hpn S
  have hQ_orth : Q.IsOrthonormalCols := by
    rw [Matrix.isOrthonormalCols_iff]
    simpa only [Matrix.isUnitaryCols_iff, Matrix.conjTranspose_eq_transpose_of_trivial] using hQ
  exact ⟨Q, R, (isThinQR_iff).mpr ⟨hQ_orth, hR_tri, hS⟩, (isNonnegDiag_iff).mpr hR_nn, hfull⟩

/-- Every real matrix `B : Matrix (Fin m) (Fin r) ℝ` admits a unit singular pair `(u, v)` for
every 0-indexed singular value `j < min m r`. -/
theorem exists_singPair {m r : ℕ} (B : Matrix (Fin m) (Fin r) ℝ) (j : ℕ) (hj : j < min m r) :
    ∃ (u : Fin m → ℝ) (v : Fin r → ℝ), IsSingPair B j u v := by
  obtain ⟨D, hD⟩ := Matrix.exists_orderedThinSVD B
  let idx : Fin (min m r) := ⟨j, hj⟩
  refine ⟨fun i ↦ D.U i idx, fun l ↦ D.V l idx, (isSingPair_iff).mpr ⟨?_, ?_, ?_, ?_⟩⟩
  · have hsq : ‖WithLp.toLp 2 (fun i ↦ D.U i idx)‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq]
      have hd := hD.1.dotProduct_col_U idx idx
      simp only [↓reduceIte, dotProduct] at hd
      simpa only [Real.norm_eq_abs, sq_abs, ← sq] using hd
    nlinarith [norm_nonneg (WithLp.toLp 2 (fun i ↦ D.U i idx))]
  · have hsq : ‖WithLp.toLp 2 (fun l ↦ D.V l idx)‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq]
      have hd := hD.1.dotProduct_col_V idx idx
      simp only [↓reduceIte, dotProduct] at hd
      simpa only [Real.norm_eq_abs, sq_abs, ← sq] using hd
    nlinarith [norm_nonneg (WithLp.toLp 2 (fun l ↦ D.V l idx))]
  · rw [hD.1.mulVec_col_V idx, hD.singularValues_eq idx]; rfl
  · rw [hD.1.transpose_mulVec_col_U idx, hD.singularValues_eq idx]; rfl

end ExistenceBridges

end Papers.arxiv_2205_04203
