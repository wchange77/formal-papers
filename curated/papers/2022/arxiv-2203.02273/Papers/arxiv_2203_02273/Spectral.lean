module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuchao He, Mengda Wu, Yonghui Xia, "The
   eigenvector-eigenvalue identity for the quaternion matrix with its algorithm and computer
   program", arXiv:2203.02273, https://arxiv.org/abs/2203.02273. Original paper copyright (c)
   2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Quaternion.DualSpectral
public import PaperLib.LinearAlgebra.Quaternion.RightSpectrum
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Papers.arxiv_2203_02273.QuaternionEmbedding

import TauCeti.Analysis.Quaternion.UnitaryMatrix

/-!
# Spectral Theory of Quaternion Hermitian Matrices and Real Embedding Spectrum

This module formalizes the spectral properties of quaternion Hermitian matrices from Section 2
and the eigenvalue multiplicity-4 correspondence under the real block embedding $\Phi$ from
Section 4 of Yuchao He, Mengda Wu, and Yonghui Xia (`arXiv:2203.02273`), using
`Matrix.IsRightEigenpair` and `Matrix.IsLeftEigenpair` from
`PaperLib.LinearAlgebra.Quaternion.RightSpectrum`.

## Main declarations

- `Papers.arxiv_2203_02273.IsQuatOrthonormal`: standard quaternionic orthonormality
  $\langle v_i, v_j \rangle = \delta_{ij}$.
- `Papers.arxiv_2203_02273.exists_real_of_isRightEigenpair`: reality of every right eigenvalue
  of a quaternion Hermitian matrix (Lemma 2.3).
- `Papers.arxiv_2203_02273.exists_unitary_conjTranspose_mul_mul_eq_diagonal`: unitary
  diagonalization $V^* A V = \mathrm{diag}(\lambda_1, \dots, \lambda_n)$ with real eigenvalues
  (Lemma 2.4).
- `Papers.arxiv_2203_02273.exists_orthonormal_rightEigenpairs`: existence of $n$ real right
  eigenvalues and standard orthonormal right eigenvectors (Lemma 2.3).
- `Papers.arxiv_2203_02273.charpoly_phiMatrix`,
  `Papers.arxiv_2203_02273.rootMultiplicity_charpoly_phiMatrix`: characteristic polynomial
  $\det(\lambda E - \Phi(A)) = \prod_{k=1}^n (\lambda - \lambda_k)^4$ and eigenvalue
  multiplicity-$4$ correspondence (Theorem 4.1).

## Source correspondence

- Section 2 (`main.tex`, lines 205–211): Lemma 2.3 and Lemma 2.4.
- Section 3 (`main.tex`, lines 262–264): coincidence of real
  left and right eigenvalues for Hermitian matrices.
- Section 4 (`main.tex`, lines 426–442): Theorem 4.1.
-/

public section

namespace Papers.arxiv_2203_02273

open Matrix Polynomial

/-- Standard quaternionic orthonormality of an $n$-tuple of vectors
$v_0, \dots, v_{n-1} \in \mathbb{H}^n$: $\langle v_i, v_j \rangle = \delta_{ij}$. -/
def IsQuatOrthonormal {n : ℕ} (v : Fin n → Fin n → Quaternion ℝ) : Prop :=
  ∀ i j : Fin n, star (v i) ⬝ᵥ v j = if i = j then 1 else 0

theorem isQuatOrthonormal_def {n : ℕ} (v : Fin n → Fin n → Quaternion ℝ) :
    IsQuatOrthonormal v =
      (∀ i j : Fin n, star (v i) ⬝ᵥ v j = if i = j then 1 else 0) :=
  (rfl)

@[simp]
theorem isQuatOrthonormal_iff {n : ℕ} (v : Fin n → Fin n → Quaternion ℝ) :
    IsQuatOrthonormal v ↔
      ∀ i j : Fin n, star (v i) ⬝ᵥ v j = if i = j then 1 else 0 :=
  Iff.rfl

/-- For a real scalar $r \in \mathbb{R}$, left and right eigenpair conditions coincide
(`main.tex`, line 263: $A v = v \lambda = \lambda v$). -/
theorem isLeftEigenpair_coe_iff_right {n : ℕ} (A : Matrix (Fin n) (Fin n) (Quaternion ℝ))
    (v : Fin n → Quaternion ℝ) (r : ℝ) :
    A.IsLeftEigenpair v (r : Quaternion ℝ) ↔ A.IsRightEigenpair v (r : Quaternion ℝ) := by
  rw [Matrix.isLeftEigenpair_iff, Matrix.isRightEigenpair_iff]
  refine and_congr_right fun _ ↦ ?_
  have hcomm : ((r : Quaternion ℝ) • v) = fun i ↦ v i * (r : Quaternion ℝ) :=
    funext fun i ↦ Quaternion.coe_commutes r (v i)
  rw [hcomm]

/-- Lemma 2.3 (`\label{right-eig}`, reality part): every right eigenvalue of a quaternion
Hermitian matrix is real. -/
theorem exists_real_of_isRightEigenpair {n : ℕ}
    {A : Matrix (Fin n) (Fin n) (Quaternion ℝ)} (hA : A.IsHermitian)
    {v : Fin n → Quaternion ℝ} {lam : Quaternion ℝ}
    (hv : A.IsRightEigenpair v lam) :
    ∃ r : ℝ, lam = (r : Quaternion ℝ) := by
  rw [Matrix.isRightEigenpair_iff] at hv
  let ip : Quaternion ℝ := star v ⬝ᵥ (A *ᵥ v)
  have hip1 : ip = ((∑ i : Fin n, Quaternion.normSq (v i) : ℝ) : Quaternion ℝ) * lam := by
    dsimp [ip]
    have hmul : star v ⬝ᵥ (A *ᵥ v) = (star v ⬝ᵥ v) * lam := by
      simp only [dotProduct, Pi.star_apply, hv.2, ← mul_assoc, Finset.sum_mul]
    rw [hmul, TauCeti.star_dotProduct_self_quaternion]
  have hip2 : star ip = ip := by
    dsimp [ip]
    simp only [dotProduct, Pi.star_apply, star_sum, star_mul, star_star, Matrix.mulVec,
      Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    have hij : star (A j i) = A i j := by
      have := congrFun (congrFun hA.eq i) j
      simpa [Matrix.conjTranspose_apply] using this
    rw [hij, mul_assoc]
  have hsum_pos : 0 < ∑ i : Fin n, Quaternion.normSq (v i) := by
    obtain ⟨i₀, hi₀⟩ : ∃ i₀, v i₀ ≠ 0 := Function.ne_iff.mp hv.1
    refine Finset.sum_pos' (fun i _ ↦ Quaternion.normSq_nonneg)
      ⟨i₀, Finset.mem_univ i₀, ?_⟩
    exact lt_of_le_of_ne Quaternion.normSq_nonneg (Ne.symm (mt Quaternion.normSq_eq_zero.mp hi₀))
  have hsum_ne : (∑ i : Fin n, Quaternion.normSq (v i)) ≠ 0 := ne_of_gt hsum_pos
  have himI : lam.imI = 0 := by
    have h := congrArg (fun q : Quaternion ℝ ↦ q.imI) hip2
    rw [hip1] at h
    have hmul : (∑ i : Fin n, Quaternion.normSq (v i)) * lam.imI = 0 := by
      simp at h
      linarith
    exact (mul_eq_zero.mp hmul).resolve_left hsum_ne
  have himJ : lam.imJ = 0 := by
    have h := congrArg (fun q : Quaternion ℝ ↦ q.imJ) hip2
    rw [hip1] at h
    have hmul : (∑ i : Fin n, Quaternion.normSq (v i)) * lam.imJ = 0 := by
      simp at h
      linarith
    exact (mul_eq_zero.mp hmul).resolve_left hsum_ne
  have himK : lam.imK = 0 := by
    have h := congrArg (fun q : Quaternion ℝ ↦ q.imK) hip2
    rw [hip1] at h
    have hmul : (∑ i : Fin n, Quaternion.normSq (v i)) * lam.imK = 0 := by
      simp at h
      linarith
    exact (mul_eq_zero.mp hmul).resolve_left hsum_ne
  refine ⟨lam.re, ?_⟩
  ext <;> simp [himI, himJ, himK]

/-- Lemma 2.4: for any quaternion Hermitian matrix
$A \in \mathbb{H}^{n \times n}$, there exists a unitary matrix $V \in \mathbb{H}^{n \times n}$
and monotonically ordered real right eigenvalues $\lambda_1 \le \dots \le \lambda_n$ such that
$V^* A V = \mathrm{diag}(\lambda_1, \dots, \lambda_n)$. -/
theorem exists_unitary_conjTranspose_mul_mul_eq_diagonal {n : ℕ}
    {A : Matrix (Fin n) (Fin n) (Quaternion ℝ)} (hA : A.IsHermitian) :
    ∃ (V : unitary (Matrix (Fin n) (Fin n) (Quaternion ℝ))) (lam : Fin n → ℝ),
      Monotone lam ∧ V.1ᴴ * A * V.1 = Matrix.diagonal (fun i ↦ (lam i : Quaternion ℝ)) :=
  hA.exists_quatUnitary_conjTranspose_mul_mul_eq_diagonal_monotone

/-- Columns of a quaternion unitary matrix form a standard orthonormal family of vectors. -/
theorem isQuatOrthonormal_cols_of_mem_unitary {n : ℕ}
    {V : Matrix (Fin n) (Fin n) (Quaternion ℝ)}
    (hV : V ∈ unitary (Matrix (Fin n) (Fin n) (Quaternion ℝ))) :
    IsQuatOrthonormal (fun j i ↦ V i j) := by
  rw [Unitary.mem_iff, Matrix.star_eq_conjTranspose] at hV
  rw [isQuatOrthonormal_iff]
  intro i j
  have hij := congrFun (congrFun hV.1 i) j
  simpa [dotProduct, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] using hij

/-- If $V^* A V = \mathrm{diag}(\lambda_1, \dots, \lambda_n)$ for unitary $V$, then each column
$v_j$ of $V$ is a right eigenvector of $A$ with right eigenvalue $\lambda_j$. -/
theorem isRightEigenpair_col_of_unitary_diag {n : ℕ}
    {A : Matrix (Fin n) (Fin n) (Quaternion ℝ)}
    {V : unitary (Matrix (Fin n) (Fin n) (Quaternion ℝ))}
    {lam : Fin n → ℝ}
    (hdiag : V.1ᴴ * A * V.1 = Matrix.diagonal (fun i ↦ (lam i : Quaternion ℝ)))
    (j : Fin n) :
    A.IsRightEigenpair (fun i ↦ V.1 i j) (lam j : Quaternion ℝ) := by
  have hV := V.2
  rw [Unitary.mem_iff, Matrix.star_eq_conjTranspose] at hV
  rw [Matrix.isRightEigenpair_iff]
  refine ⟨?_, ?_⟩
  · intro hzero
    have hnorm := isQuatOrthonormal_cols_of_mem_unitary V.2 j j
    have hzero' : ∀ i, V.1 i j = 0 := fun i ↦ congrFun hzero i
    simp [dotProduct, hzero'] at hnorm
  · have hAV : A * V.1 = V.1 * Matrix.diagonal (fun i ↦ (lam i : Quaternion ℝ)) := by
      calc
        A * V.1 = (V.1 * V.1ᴴ) * A * V.1 := by rw [hV.2, Matrix.one_mul]
        _ = V.1 * (V.1ᴴ * A * V.1) := by simp [Matrix.mul_assoc]
        _ = V.1 * Matrix.diagonal (fun i ↦ (lam i : Quaternion ℝ)) := by rw [hdiag]
    refine funext fun i ↦ ?_
    have hij := congrFun (congrFun hAV i) j
    simpa [Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.diagonal_apply] using hij

/-- Lemma 2.3: every $n \times n$ quaternion Hermitian matrix has $n$ real
right eigenvalues with corresponding standard orthonormal right eigenvectors. -/
theorem exists_orthonormal_rightEigenpairs {n : ℕ}
    {A : Matrix (Fin n) (Fin n) (Quaternion ℝ)} (hA : A.IsHermitian) :
    ∃ (lam : Fin n → ℝ) (v : Fin n → Fin n → Quaternion ℝ),
      Monotone lam ∧ IsQuatOrthonormal v ∧
      ∀ j : Fin n, A.IsRightEigenpair (v j) (lam j : Quaternion ℝ) := by
  obtain ⟨V, lam, hmono, hdiag⟩ := exists_unitary_conjTranspose_mul_mul_eq_diagonal hA
  exact ⟨lam, fun j i ↦ V.1 i j, hmono, isQuatOrthonormal_cols_of_mem_unitary V.2,
    isRightEigenpair_col_of_unitary_diag hdiag⟩

/-- Theorem 4.1 (`\label{eigenvalue calculation}`, characteristic polynomial identity):
if $V^* A V = \mathrm{diag}(\lambda_1, \dots, \lambda_n)$ for unitary $V$ and real $\lambda_i$,
then $\det(\lambda E - \Phi(A)) = \prod_{k=1}^n (\lambda - \lambda_k)^4$. -/
theorem charpoly_phiMatrix {n : ℕ} {A : Matrix (Fin n) (Fin n) (Quaternion ℝ)}
    {V : unitary (Matrix (Fin n) (Fin n) (Quaternion ℝ))}
    {lam : Fin n → ℝ}
    (hdiag : V.1ᴴ * A * V.1 = Matrix.diagonal (fun i ↦ (lam i : Quaternion ℝ))) :
    (phiMatrix A).charpoly = ∏ i : Fin n, (X - C (lam i)) ^ 4 := by
  have hV := V.2
  rw [Unitary.mem_iff, Matrix.star_eq_conjTranspose] at hV
  have hA : A = V.1 * Matrix.diagonal (fun i ↦ (lam i : Quaternion ℝ)) * V.1ᴴ := by
    calc
      A = (V.1 * V.1ᴴ) * A * (V.1 * V.1ᴴ) := by rw [hV.2, Matrix.one_mul, Matrix.mul_one]
      _ = V.1 * (V.1ᴴ * A * V.1) * V.1ᴴ := by simp [Matrix.mul_assoc]
      _ = V.1 * Matrix.diagonal (fun i ↦ (lam i : Quaternion ℝ)) * V.1ᴴ := by rw [hdiag]
  have hphiV_orth : (phiMatrix V.1)ᵀ * phiMatrix V.1 = 1 := by
    rw [← phiMatrix_conjTranspose, ← phiMatrix_mul, hV.1, phiMatrix_one]
  have hphiV_orth' : phiMatrix V.1 * (phiMatrix V.1)ᵀ = 1 := by
    rw [← phiMatrix_conjTranspose, ← phiMatrix_mul, hV.2, phiMatrix_one]
  let uV : (Matrix (Fin 4 × Fin n) (Fin 4 × Fin n) ℝ)ˣ :=
    ⟨phiMatrix V.1, (phiMatrix V.1)ᵀ, hphiV_orth', hphiV_orth⟩
  have huinv : uV.val⁻¹ = (phiMatrix V.1)ᵀ :=
    Matrix.inv_eq_right_inv hphiV_orth'
  have hphiA :
      phiMatrix A =
        uV.val * Matrix.diagonal (fun ⟨_, i⟩ ↦ lam i) * uV.val⁻¹ := by
    rw [huinv]
    change phiMatrix A = phiMatrix V.1 * Matrix.diagonal (fun ⟨_, i⟩ ↦ lam i) * (phiMatrix V.1)ᵀ
    rw [hA, phiMatrix_mul, phiMatrix_mul, phiMatrix_conjTranspose, phiMatrix_diagonal_coe]
  rw [hphiA, Matrix.charpoly_units_conj, Matrix.charpoly_diagonal, Fintype.prod_prod_type]
  rw [Finset.prod_comm]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  simp [Finset.prod_const]

private lemma rootMultiplicity_prod {R ι : Type*} [CommRing R] [IsDomain R]
    (r : R) (s : Finset ι) (f : ι → R[X]) (hf : ∀ i ∈ s, f i ≠ 0) :
    rootMultiplicity r (∏ i ∈ s, f i) = ∑ i ∈ s, rootMultiplicity r (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, rootMultiplicity_mul, ih]
    · exact fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    · exact mul_ne_zero (hf a (Finset.mem_insert_self a s))
        (Finset.prod_ne_zero_iff.mpr fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- Theorem 4.1 (`\label{eigenvalue calculation}`, multiplicity-4 statement):
the multiplicity of any real number $r$ as a root of $\det(\lambda E - \Phi(A))$ equals $4$ times
the multiplicity of $r$ among the right eigenvalues $(\lambda_1, \dots, \lambda_n)$ of $A$. -/
theorem rootMultiplicity_charpoly_phiMatrix {n : ℕ} {A : Matrix (Fin n) (Fin n) (Quaternion ℝ)}
    {V : unitary (Matrix (Fin n) (Fin n) (Quaternion ℝ))}
    {lam : Fin n → ℝ}
    (hdiag : V.1ᴴ * A * V.1 = Matrix.diagonal (fun i ↦ (lam i : Quaternion ℝ)))
    (r : ℝ) :
    rootMultiplicity r (phiMatrix A).charpoly =
      4 * (Finset.univ.filter (fun i : Fin n ↦ lam i = r)).card := by
  rw [charpoly_phiMatrix hdiag, rootMultiplicity_prod]
  · have hterm : ∀ i : Fin n,
        rootMultiplicity r ((X - C (lam i)) ^ 4) = if lam i = r then 4 else 0 := by
      intro i
      have hpow : (X - C (lam i)) ^ 4 = ∏ _ : Fin 4, (X - C (lam i)) := by
        simp [Finset.prod_const]
      rw [hpow, rootMultiplicity_prod _ _ _ (fun _ _ ↦ X_sub_C_ne_zero (lam i))]
      by_cases hir : lam i = r
      · simp [rootMultiplicity_X_sub_C, hir]
      · simp [rootMultiplicity_X_sub_C, hir, Ne.symm hir]
    simp_rw [hterm]
    simp [Finset.sum_ite, mul_comm]
  · intro i _
    exact pow_ne_zero 4 (X_sub_C_ne_zero (lam i))

/-- Theorem 4.1 (`\label{eigenvalue calculation}`, eigenvalue equivalence):
a real scalar $r \in \mathbb{R}$ admits a right eigenvector for Hermitian $A$ if and only if
$r$ admits a real eigenvector for $\Phi(A)$. -/
theorem exists_rightEigenvector_iff_exists_phiMatrix_eigenvector {n : ℕ}
    {A : Matrix (Fin n) (Fin n) (Quaternion ℝ)} (r : ℝ) :
    (∃ v : Fin n → Quaternion ℝ, A.IsRightEigenpair v (r : Quaternion ℝ)) ↔
      (∃ w : Fin 4 × Fin n → ℝ, w ≠ 0 ∧ phiMatrix A *ᵥ w = r • w) := by
  simp only [Matrix.isRightEigenpair_iff]
  constructor
  · rintro ⟨v, hv0, hv⟩
    refine ⟨psiVec v, ?_, ?_⟩
    · intro h0
      exact hv0 (psiVec_injective (by simpa using h0))
    · rw [phiMatrix_mulVec_psiVec, hv, ← psiVec_smul_coe_real]
      congr 1
      refine funext fun i ↦ ?_
      exact (Quaternion.coe_commutes r (v i)).symm
  · rintro ⟨w, hw0, hw⟩
    refine ⟨invPsiVec w, ?_, ?_⟩
    · intro h0
      apply hw0
      rw [← psiVec_invPsiVec w, h0, psiVec_zero]
    · apply psiVec_injective
      have hvec : (fun i ↦ invPsiVec w i * (r : Quaternion ℝ)) =
          (r : Quaternion ℝ) • invPsiVec w :=
        funext fun i ↦ (Quaternion.coe_commutes r (invPsiVec w i)).symm
      rw [← phiMatrix_mulVec_psiVec, psiVec_invPsiVec, hw, hvec, psiVec_smul_coe_real,
        psiVec_invPsiVec]

end Papers.arxiv_2203_02273

end
