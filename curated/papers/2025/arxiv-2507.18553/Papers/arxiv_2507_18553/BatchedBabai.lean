module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiale Chen, Yalda Shabanzadeh, Elvir
   Crnčević, Torsten Hoefler, Dan Alistarh, "The Geometry of LLM Quantization: GPTQ as Babai's
   Nearest Plane Algorithm", arXiv:2507.18553 (v4), https://arxiv.org/abs/2507.18553. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_18553.QuantizationCVP

import PaperLib.Analysis.Matrix.Cholesky
import TauCeti.Analysis.InnerProductSpace.GramSchmidtOrtho

/-!
# Babai's Quantization Order, QR Reuse, and Batched Babai-Quantize

This module formalizes channel-independent permutation orders in Babai's nearest plane algorithm,
concrete Gram-Schmidt QR factorization reuse across output channels, and the exact column-by-column
equivalence between Cholesky-based batched Babai quantization and Babai's nearest plane algorithm
from `arXiv:2507.18553v4` (*"The Geometry of LLM Quantization: GPTQ as Babai's Nearest Plane
Algorithm"*). All results are proved under standard Lean axioms.

## Main declarations

- `qrOrthoFactor`, `qrOrthoFactor_def`, `qrOrthoFactor_apply`, `matCol_qrOrthoFactor`,
  `qrUpperFactor`, `qrUpperFactor_def`, `qrUpperFactor_apply`,
  `qr_factorization_of_linearIndependent`: concrete column Gram-Schmidt QR factors `Φ` and `R`
  satisfying `Φᵀ * Φ = 1`, `R.IsUpperTriangular`, `0 < R j j`, and `A = Φ * R`.
- `diagonal_mul_permMatrix`, `gramSchmidtUnnormCol_mul_diagonal_perm`,
  `gramSchmidtNormedCol_mul_diagonal_perm_of_ne_zero`,
  `gramSchmidtNormedCol_mul_diagonal_perm_of_pos`, `babai_permute_qr_reuse`:
  permutation-diagonal commutation, Gram-Schmidt scaling invariance, and QR reuse across output
  channels under a shared permutation matrix.
- `gramSchmidt_upperTriangular_pos_diag`,
  `babaiQuantizeStep_eq_babaiNearestPlane_of_transpose_mul_self_eq`,
  `babaiQuantizeDefault_eq_babaiNearestPlane`, `babaiQuantize_eq_babaiNearestPlane`,
  `batchedBabai_witness_fin_three_two`: upper-triangular Gram-Schmidt trivialization, batched
  Cholesky `babaiQuantize` equivalence with `babaiNearestPlane`, and `3 × 2` witness.

## Source correspondence

- `main.tex` (`arXiv:2507.18553v4`): Section 4.3
  (`alg:babai_quantize_1`) and Appendix A (`sec:app_babai_quant_algo`, `thm:babai_permute`,
  `alg:babai_quantize`).
-/

public section

namespace Papers.arxiv_2507_18553

open Matrix InnerProductSpace

/-! ### Private Linear-Algebra, Permutation, and Gram-Schmidt Utilities -/

private lemma toEuclideanLin_toLp_eq {n c : ℕ} (X : Matrix (Fin n) (Fin c) ℝ) (v : Fin c → ℝ) :
    X.toEuclideanLin (WithLp.toLp 2 v) = WithLp.toLp 2 (X *ᵥ v) :=
  Matrix.toLpLin_apply 2 2 X (WithLp.toLp 2 v)

private lemma matCol_mul {m n c : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (B : Matrix (Fin n) (Fin c) ℝ)
    (j : Fin c) :
    matCol (A * B) j = A.toEuclideanLin (matCol B j) := by
  rw [matCol_def, toEuclideanLin_toLp_eq]
  ext i
  simp [matCol_apply, Matrix.mul_apply, Matrix.mulVec, dotProduct]

private lemma matCol_mul_eq_sum {m n c : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin c) ℝ) (j : Fin c) :
    matCol (A * B) j = ∑ k : Fin n, B k j • matCol A k := by
  ext i
  simp [matCol_apply, Matrix.mul_apply, Finset.sum_apply, mul_comm]

private lemma matCol_mul_diagonal {n c : ℕ} (A : Matrix (Fin n) (Fin c) ℝ)
    (s : Fin c → ℝ) (j : Fin c) :
    matCol (A * Matrix.diagonal s) j = s j • matCol A j := by
  ext i; simp [matCol_apply, Matrix.mul_diagonal, mul_comm]

private lemma gramSchmidt_smul_of_ne_zero {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {c : ℕ} (v : Fin c → E) {d : Fin c → ℝ} (hd : ∀ i, d i ≠ 0) :
    ∀ j : Fin c, InnerProductSpace.gramSchmidt ℝ (fun i ↦ d i • v i) j =
      d j • InnerProductSpace.gramSchmidt ℝ v j := by
  intro j
  induction j using WellFoundedLT.induction with
  | ind j ih =>
    have hv1 : InnerProductSpace.gramSchmidt ℝ (fun i ↦ d i • v i) j =
        d j • v j - ∑ i ∈ Finset.Iio j,
          (⟪InnerProductSpace.gramSchmidt ℝ (fun k ↦ d k • v k) i, d j • v j⟫_ℝ /
            ‖InnerProductSpace.gramSchmidt ℝ (fun k ↦ d k • v k) i‖ ^ 2) •
          InnerProductSpace.gramSchmidt ℝ (fun k ↦ d k • v k) i :=
      eq_sub_of_add_eq (InnerProductSpace.gramSchmidt_def'' (𝕜 := ℝ) (fun i ↦ d i • v i) j).symm
    have hv2 : InnerProductSpace.gramSchmidt ℝ v j =
        v j - ∑ i ∈ Finset.Iio j,
          (⟪InnerProductSpace.gramSchmidt ℝ v i, v j⟫_ℝ /
            ‖InnerProductSpace.gramSchmidt ℝ v i‖ ^ 2) •
          InnerProductSpace.gramSchmidt ℝ v i :=
      eq_sub_of_add_eq (InnerProductSpace.gramSchmidt_def'' (𝕜 := ℝ) v j).symm
    rw [hv1, hv2, smul_sub, Finset.smul_sum]
    congr 1
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [ih i (Finset.mem_Iio.mp hi), real_inner_smul_left, real_inner_smul_right, norm_smul,
      mul_pow, Real.norm_eq_abs, sq_abs, smul_smul, smul_smul]
    congr 1
    by_cases hn : ‖InnerProductSpace.gramSchmidt ℝ v i‖ = 0
    · simp [hn]
    · have hdi : d i ≠ 0 := hd i
      field_simp [hdi, hn]

private lemma gramSchmidtNormed_smul_of_ne_zero {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {c : ℕ} (v : Fin c → E) {d : Fin c → ℝ} (hd : ∀ i, d i ≠ 0)
    (j : Fin c) :
    InnerProductSpace.gramSchmidtNormed ℝ (fun i ↦ d i • v i) j =
      (|d j|⁻¹ * d j) • InnerProductSpace.gramSchmidtNormed ℝ v j := by
  simp only [InnerProductSpace.gramSchmidtNormed, RCLike.ofReal_real_eq_id, id_eq]
  rw [gramSchmidt_smul_of_ne_zero v hd j, norm_smul, Real.norm_eq_abs, mul_inv, smul_smul,
    smul_smul]
  congr 1; ring

private lemma permMatrix_apply {c : ℕ} (τ : Equiv.Perm (Fin c)) (i j : Fin c) :
    τ.permMatrix ℝ i j = if τ i = j then 1 else 0 := by
  simp [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply]

private lemma permMatrix_mul_transpose {c : ℕ} (τ : Equiv.Perm (Fin c)) :
    τ.permMatrix ℝ * (τ.permMatrix ℝ)ᵀ = 1 := by
  rw [Matrix.transpose_permMatrix, ← Matrix.permMatrix_mul, inv_mul_cancel, Matrix.permMatrix_one]

private lemma permMatrix_transpose_mul {c : ℕ} (τ : Equiv.Perm (Fin c)) :
    (τ.permMatrix ℝ)ᵀ * τ.permMatrix ℝ = 1 := by
  rw [Matrix.transpose_permMatrix, ← Matrix.permMatrix_mul, mul_inv_cancel, Matrix.permMatrix_one]

private lemma permMatrix_inv_eq_transpose {c : ℕ} (τ : Equiv.Perm (Fin c)) :
    (τ.permMatrix ℝ)⁻¹ = (τ.permMatrix ℝ)ᵀ :=
  Matrix.inv_eq_right_inv (permMatrix_mul_transpose τ)

private lemma permMatrix_int_map_cast {c : ℕ} (τ : Equiv.Perm (Fin c)) :
    (τ.permMatrix ℤ).map Int.cast = τ.permMatrix ℝ := by
  ext i j
  simp [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply]

private lemma map_intCast_one {c : ℕ} :
    (1 : Matrix (Fin c) (Fin c) ℤ).map Int.cast = (1 : Matrix (Fin c) (Fin c) ℝ) := by
  ext i j; simp [Matrix.one_apply]

private lemma matCol_mul_permMatrix {n c : ℕ} (X : Matrix (Fin n) (Fin c) ℝ)
    (τ : Equiv.Perm (Fin c)) :
    matCol (X * τ.permMatrix ℝ) = matCol X ∘ (τ⁻¹ : Equiv.Perm (Fin c)) := by
  funext j
  ext i
  rw [Function.comp_apply, matCol_apply, matCol_apply, Matrix.mul_apply,
    Fintype.sum_eq_single (τ⁻¹ j) fun k hk ↦ by
      rw [permMatrix_apply, ite_eq_right_iff.mpr
        (fun h ↦ absurd (by rw [← h]; simp) hk), mul_zero],
    permMatrix_apply, ite_eq_left_iff.mpr (fun h ↦ absurd (by simp) h), mul_one]

/-! ### Part 1: Concrete Gram-Schmidt QR Factorization and Permutation QR Reuse -/

section PermuteQRReuse

/-- Orthogonal factor `Φ` of the column Gram-Schmidt QR decomposition of `A`, whose columns are
`gramSchmidtNormedCol A`. -/
noncomputable def qrOrthoFactor {n c : ℕ} (A : Matrix (Fin n) (Fin c) ℝ) :
    Matrix (Fin n) (Fin c) ℝ :=
  matrixOfCols (gramSchmidtNormedCol A)

/-- Definitional expansion of `qrOrthoFactor`. -/
theorem qrOrthoFactor_def {n c : ℕ} (A : Matrix (Fin n) (Fin c) ℝ) :
    qrOrthoFactor A = matrixOfCols (gramSchmidtNormedCol A) := by rfl

@[simp, grind =]
theorem qrOrthoFactor_apply {n c : ℕ} (A : Matrix (Fin n) (Fin c) ℝ) (i : Fin n) (j : Fin c) :
    qrOrthoFactor A i j = gramSchmidtNormedCol A j i := by
  rw [qrOrthoFactor_def, matrixOfCols_apply]

@[simp]
theorem matCol_qrOrthoFactor {n c : ℕ} (A : Matrix (Fin n) (Fin c) ℝ) :
    matCol (qrOrthoFactor A) = gramSchmidtNormedCol A := by
  rw [qrOrthoFactor_def, matCol_matrixOfCols]

/-- Upper-triangular factor `R = Φᵀ * A` of the column Gram-Schmidt QR decomposition of `A`. -/
noncomputable def qrUpperFactor {n c : ℕ} (A : Matrix (Fin n) (Fin c) ℝ) :
    Matrix (Fin c) (Fin c) ℝ :=
  (qrOrthoFactor A)ᵀ * A

/-- Definitional expansion of `qrUpperFactor`. -/
theorem qrUpperFactor_def {n c : ℕ} (A : Matrix (Fin n) (Fin c) ℝ) :
    qrUpperFactor A = (qrOrthoFactor A)ᵀ * A := by rfl

@[simp, grind =]
theorem qrUpperFactor_apply {n c : ℕ} (A : Matrix (Fin n) (Fin c) ℝ) (i j : Fin c) :
    qrUpperFactor A i j = ⟪gramSchmidtNormedCol A i, matCol A j⟫_ℝ := by
  rw [qrUpperFactor_def, Matrix.mul_apply, PiLp.inner_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp [mul_comm]

/-- Concrete Gram-Schmidt QR decomposition of a matrix `A` with linearly independent columns:
`Φ = qrOrthoFactor A` has orthonormal columns (`Φᵀ * Φ = 1`), `R = qrUpperFactor A` is upper
triangular with strictly positive diagonal entries, and `A = Φ * R`. -/
theorem qr_factorization_of_linearIndependent {n c : ℕ} {A : Matrix (Fin n) (Fin c) ℝ}
    (hA : LinearIndependent ℝ (matCol A)) :
    (qrOrthoFactor A)ᵀ * qrOrthoFactor A = 1 ∧
    (qrUpperFactor A).IsUpperTriangular ∧
    (∀ j : Fin c, 0 < qrUpperFactor A j j) ∧
    A = qrOrthoFactor A * qrUpperFactor A := by
  have hortho : Orthonormal ℝ (gramSchmidtNormedCol A) := by
    rw [show gramSchmidtNormedCol A = InnerProductSpace.gramSchmidtNormed ℝ (matCol A) from
      funext (gramSchmidtNormedCol_def A)]
    exact InnerProductSpace.gramSchmidtNormed_orthonormal hA
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [← gram_matCol, matCol_qrOrthoFactor]
    ext i j
    rw [Matrix.gram_apply, Matrix.one_apply]
    by_cases hij : i = j
    · subst hij
      simp only [↓reduceIte]
      rw [real_inner_self_eq_norm_sq, hortho.1 i, one_pow]
    · simp only [hij, ↓reduceIte]
      exact hortho.2 hij
  · intro i j hij
    have hij' : j < i := hij
    rw [qrUpperFactor_apply, gramSchmidtNormedCol_def, InnerProductSpace.gramSchmidtNormed,
      real_inner_smul_left, InnerProductSpace.gramSchmidt_inv_triangular ℝ (matCol A) hij',
      mul_zero]
  · intro j
    rw [qrUpperFactor_apply, gramSchmidtNormedCol_def,
      InnerProductSpace.inner_gramSchmidtNormed_eq_norm]
    simp only [RCLike.ofReal_real_eq_id, id_eq]
    exact norm_pos_iff.mpr (InnerProductSpace.gramSchmidt_ne_zero j hA)
  · ext i j
    have hcol : matCol A j = matCol (qrOrthoFactor A * qrUpperFactor A) j := by
      rw [matCol_mul_eq_sum, matCol_qrOrthoFactor]
      simpa only [qrUpperFactor_apply, gramSchmidtNormedCol_def] using
        (InnerProductSpace.gramSchmidt_sum_univ_eq (𝕜 := ℝ) (matCol A) j).symm
    simpa only [matCol_apply] using congr_arg (fun v : EuclideanSpace ℝ (Fin n) ↦ v i) hcol

/-- Commutation of a diagonal scaling matrix with a permutation matrix:
`diag(s) * T = T * diag(T⁻¹ *ᵥ s)`, where `T⁻¹ *ᵥ s = Tᵀ *ᵥ s = s ∘ τ⁻¹`. -/
theorem diagonal_mul_permMatrix {c : ℕ} (τ : Equiv.Perm (Fin c)) (s : Fin c → ℝ) :
    let T := τ.permMatrix ℝ
    Matrix.diagonal s * T = T * Matrix.diagonal (T⁻¹ *ᵥ s) ∧
    T⁻¹ *ᵥ s = Tᵀ *ᵥ s ∧
    Tᵀ *ᵥ s = s ∘ (τ⁻¹ : Equiv.Perm (Fin c)) := by
  intro T
  have hinv : T⁻¹ = Tᵀ := permMatrix_inv_eq_transpose τ
  have hvec : Tᵀ *ᵥ s = s ∘ (τ⁻¹ : Equiv.Perm (Fin c)) := by
    simp [T, Matrix.transpose_permMatrix, Matrix.permMatrix_mulVec]
  refine ⟨?_, by rw [hinv], hvec⟩
  rw [hinv, hvec]
  ext i j
  rw [Matrix.diagonal_mul, Matrix.mul_diagonal,
    show T i j = if τ i = j then 1 else 0 from permMatrix_apply τ i j, Function.comp_apply]
  split_ifs with h
  · simp [← h]
  · simp

private lemma matCol_mul_diagonal_perm {n c : ℕ} (X : Matrix (Fin n) (Fin c) ℝ)
    (τ : Equiv.Perm (Fin c)) (s : Fin c → ℝ) :
    matCol (X * Matrix.diagonal s * τ.permMatrix ℝ) =
      fun k ↦ ((τ.permMatrix ℝ)⁻¹ *ᵥ s) k • matCol (X * τ.permMatrix ℝ) k :=
  funext fun k ↦ by
    rw [Matrix.mul_assoc, (diagonal_mul_permMatrix τ s).1, ← Matrix.mul_assoc,
      matCol_mul_diagonal]

private lemma permMatrix_inv_mulVec_apply {c : ℕ} (τ : Equiv.Perm (Fin c)) (s : Fin c → ℝ)
    (k : Fin c) :
    ((τ.permMatrix ℝ)⁻¹ *ᵥ s) k = s (τ⁻¹ k) := by
  rw [(diagonal_mul_permMatrix τ s).2.1, (diagonal_mul_permMatrix τ s).2.2]; rfl

/-- Unnormalized Gram-Schmidt scaling under permuted diagonal column scaling. -/
theorem gramSchmidtUnnormCol_mul_diagonal_perm {n c : ℕ} (X : Matrix (Fin n) (Fin c) ℝ)
    (τ : Equiv.Perm (Fin c)) {s : Fin c → ℝ} (hs : ∀ j, s j ≠ 0) (j : Fin c) :
    let T := τ.permMatrix ℝ
    gramSchmidtUnnormCol (X * Matrix.diagonal s * T) j =
      (T⁻¹ *ᵥ s) j • gramSchmidtUnnormCol (X * T) j := by
  intro T
  have hvec_ne : ∀ k, (T⁻¹ *ᵥ s) k ≠ 0 := fun k ↦ by
    rw [permMatrix_inv_mulVec_apply]; exact hs (τ⁻¹ k)
  rw [gramSchmidtUnnormCol_def, gramSchmidtUnnormCol_def, matCol_mul_diagonal_perm]
  exact gramSchmidt_smul_of_ne_zero (matCol (X * T)) hvec_ne j

/-- Signed normalized Gram-Schmidt invariance for arbitrary nonzero scales `s j ≠ 0`: each
normalized Gram-Schmidt column changes at most by the sign of `(T⁻¹ *ᵥ s) j`. -/
theorem gramSchmidtNormedCol_mul_diagonal_perm_of_ne_zero {n c : ℕ} (X : Matrix (Fin n) (Fin c) ℝ)
    (τ : Equiv.Perm (Fin c)) {s : Fin c → ℝ} (hs : ∀ j, s j ≠ 0) (j : Fin c) :
    let T := τ.permMatrix ℝ
    gramSchmidtNormedCol (X * Matrix.diagonal s * T) j =
      (|(T⁻¹ *ᵥ s) j|⁻¹ * (T⁻¹ *ᵥ s) j) • gramSchmidtNormedCol (X * T) j := by
  intro T
  have hvec_ne : ∀ k, (T⁻¹ *ᵥ s) k ≠ 0 := fun k ↦ by
    rw [permMatrix_inv_mulVec_apply]; exact hs (τ⁻¹ k)
  rw [gramSchmidtNormedCol_def, gramSchmidtNormedCol_def, matCol_mul_diagonal_perm]
  exact gramSchmidtNormed_smul_of_ne_zero _ hvec_ne j

/-- Exact normalized Gram-Schmidt (`Φ`) invariance for positive scales:
when `0 < s j` for all `j`, `gramSchmidtNormedCol (X * diag(s) * T)` equals
`gramSchmidtNormedCol (X * T)` independently of `s`. -/
theorem gramSchmidtNormedCol_mul_diagonal_perm_of_pos {n c : ℕ} (X : Matrix (Fin n) (Fin c) ℝ)
    (τ : Equiv.Perm (Fin c)) {s : Fin c → ℝ} (hs : ∀ j, 0 < s j) (j : Fin c) :
    let T := τ.permMatrix ℝ
    gramSchmidtNormedCol (X * Matrix.diagonal s * T) j = gramSchmidtNormedCol (X * T) j := by
  intro T
  have hpos : 0 < (T⁻¹ *ᵥ s) j := by rw [permMatrix_inv_mulVec_apply]; exact hs (τ⁻¹ j)
  rw [gramSchmidtNormedCol_mul_diagonal_perm_of_ne_zero X τ (fun k ↦ ne_of_gt (hs k)) j,
    abs_of_pos hpos, inv_mul_cancel₀ (ne_of_gt hpos), one_smul]

/-- Reuse of the orthogonal QR factor across output channels under a channel-independent
permutation matrix `T = τ.permMatrix ℝ`: for any matrix `X` with linearly independent columns and
any scale vector `s`, the concrete Gram-Schmidt QR decomposition `X * T = Φ * R` satisfies
`Φᵀ * Φ = 1`, `R.IsUpperTriangular`, and `(X * diag(s)) * T = Φ * (R * diag(T⁻¹ *ᵥ s))` with
`R * diag(T⁻¹ *ᵥ s)` upper triangular; moreover, whenever `0 < s j` for all `j`, the canonical
Gram-Schmidt QR factors of `(X * diag(s)) * T` are identically `Φ` and `R * diag(T⁻¹ *ᵥ s)`. -/
theorem babai_permute_qr_reuse {n c : ℕ} {X : Matrix (Fin n) (Fin c) ℝ}
    (hX : LinearIndependent ℝ (matCol X)) (τ : Equiv.Perm (Fin c)) (s : Fin c → ℝ) :
    let T := τ.permMatrix ℝ
    let Φ := qrOrthoFactor (X * T)
    let R := qrUpperFactor (X * T)
    Φᵀ * Φ = 1 ∧
    R.IsUpperTriangular ∧
    X * T = Φ * R ∧
    (X * Matrix.diagonal s) * T = Φ * (R * Matrix.diagonal (T⁻¹ *ᵥ s)) ∧
    (R * Matrix.diagonal (T⁻¹ *ᵥ s)).IsUpperTriangular ∧
    ((∀ j, 0 < s j) →
      qrOrthoFactor ((X * Matrix.diagonal s) * T) = Φ ∧
        qrUpperFactor ((X * Matrix.diagonal s) * T) = R * Matrix.diagonal (T⁻¹ *ᵥ s)) := by
  intro T Φ R
  dsimp only [Φ, R]
  have hXT : LinearIndependent ℝ (matCol (X * T)) := by
    rw [matCol_mul_permMatrix]
    exact hX.comp _ (τ⁻¹ : Equiv.Perm (Fin c)).injective
  obtain ⟨hΦ, hR_tri, _, hQR⟩ := qr_factorization_of_linearIndependent hXT
  have hscaled : (X * Matrix.diagonal s) * T =
      qrOrthoFactor (X * T) * (qrUpperFactor (X * T) * Matrix.diagonal (T⁻¹ *ᵥ s)) := by
    conv_lhs =>
      rw [Matrix.mul_assoc, (diagonal_mul_permMatrix τ s).1, ← Matrix.mul_assoc, hQR,
        Matrix.mul_assoc]
  have hscaled_tri : (qrUpperFactor (X * T) * Matrix.diagonal (T⁻¹ *ᵥ s)).IsUpperTriangular :=
    fun i j hij ↦ by rw [Matrix.mul_diagonal, hR_tri hij, zero_mul]
  refine ⟨hΦ, hR_tri, hQR, hscaled, hscaled_tri, fun hs ↦ ?_⟩
  have hΦ_eq : qrOrthoFactor ((X * Matrix.diagonal s) * T) = qrOrthoFactor (X * T) := by
    rw [qrOrthoFactor_def, qrOrthoFactor_def]
    exact congr_arg matrixOfCols (funext (gramSchmidtNormedCol_mul_diagonal_perm_of_pos X τ hs))
  refine ⟨hΦ_eq, ?_⟩
  rw [qrUpperFactor_def, hΦ_eq, Matrix.mul_assoc X, (diagonal_mul_permMatrix τ s).1,
    ← Matrix.mul_assoc X, ← Matrix.mul_assoc (qrOrthoFactor (X * T))ᵀ, ← qrUpperFactor_def]

end PermuteQRReuse

/-! ### Part 2: Batched Cholesky Babai-Quantize Equivalence -/

section BatchedBabaiQuantize

/-- For any upper-triangular matrix `A` with strictly positive diagonal entries, the unnormalized
Gram-Schmidt vectors are `A j j • e_j` and the normalized Gram-Schmidt vectors are the standard
basis `e_j`. -/
theorem gramSchmidt_upperTriangular_pos_diag {c : ℕ} {A : Matrix (Fin c) (Fin c) ℝ}
    (hU : A.IsUpperTriangular) (hpos : ∀ j, 0 < A j j) (j : Fin c) :
    gramSchmidtUnnormCol A j = A j j • EuclideanSpace.single j (1 : ℝ) ∧
      gramSchmidtNormedCol A j = EuclideanSpace.single j (1 : ℝ) := by
  have hunnorm : ∀ k : Fin c,
      gramSchmidtUnnormCol A k = A k k • EuclideanSpace.single k (1 : ℝ) := by
    intro k
    induction k using WellFoundedLT.induction with
    | ind k ih =>
      have hgs : gramSchmidtUnnormCol A k =
          matCol A k - ∑ i ∈ Finset.Iio k,
            (⟪gramSchmidtUnnormCol A i, matCol A k⟫_ℝ / ‖gramSchmidtUnnormCol A i‖ ^ 2) •
            gramSchmidtUnnormCol A i := by
        simp_rw [gramSchmidtUnnormCol_def]
        have hdef := InnerProductSpace.gramSchmidt_def'' (𝕜 := ℝ) (matCol A) k
        simp only [RCLike.ofReal_real_eq_id, id_eq] at hdef
        exact eq_sub_of_add_eq hdef.symm
      rw [hgs]
      have hterm : ∀ i ∈ Finset.Iio k,
          (⟪gramSchmidtUnnormCol A i, matCol A k⟫_ℝ / ‖gramSchmidtUnnormCol A i‖ ^ 2) •
            gramSchmidtUnnormCol A i = A i k • EuclideanSpace.single i (1 : ℝ) := by
        intro i hi
        rw [ih i (Finset.mem_Iio.mp hi), real_inner_smul_left, norm_smul, PiLp.norm_single,
          norm_one, mul_one, Real.norm_eq_abs, sq_abs, EuclideanSpace.inner_single_left,
          smul_smul]
        simp only [conj_trivial, one_mul, matCol_apply]
        congr 1
        have hpi : A i i ≠ 0 := ne_of_gt (hpos i)
        field_simp [hpi]
      rw [Finset.sum_congr rfl hterm]
      have hsum_eval : ∀ (s : Finset (Fin c)) (f : Fin c → EuclideanSpace ℝ (Fin c)) (m : Fin c),
          (∑ i ∈ s, f i) m = ∑ i ∈ s, f i m := by
        intro s f m
        induction s using Finset.cons_induction with
        | empty => simp
        | cons a s ha ih => simp
      ext m
      rw [PiLp.sub_apply, hsum_eval]
      simp only [matCol_apply, PiLp.smul_apply, smul_eq_mul, PiLp.single_apply]
      by_cases hmk : m = k
      · subst hmk
        have hsum0 : ∑ i ∈ Finset.Iio m, A i m * (if m = i then (1 : ℝ) else 0) = 0 :=
          Finset.sum_eq_zero fun i hi ↦ by simp [ne_of_gt (Finset.mem_Iio.mp hi)]
        rw [hsum0, sub_zero]
        simp
      · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hmk), mul_zero]
        by_cases hlt : m < k
        · rw [Finset.sum_eq_single m]
          · simp
          · intro i _ him; simp [him.symm]
          · intro hnot; exact absurd (Finset.mem_Iio.mpr hlt) hnot
        · have hgt : k < m := lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm hmk)
          have hsum0 : ∑ i ∈ Finset.Iio k, A i k * (if m = i then (1 : ℝ) else 0) = 0 :=
            Finset.sum_eq_zero fun i hi ↦ by
              simp [ne_of_gt (lt_trans (Finset.mem_Iio.mp hi) hgt)]
          rw [hU hgt, hsum0, sub_zero]
  refine ⟨hunnorm j, ?_⟩
  rw [gramSchmidtNormedCol_def, InnerProductSpace.gramSchmidtNormed, ← gramSchmidtUnnormCol_def,
    hunnorm j]
  simp only [RCLike.ofReal_real_eq_id, id_eq]
  rw [norm_smul, PiLp.norm_single, norm_one, mul_one, Real.norm_eq_abs,
    abs_of_pos (hpos j), smul_smul, inv_mul_cancel₀ (ne_of_gt (hpos j)), one_smul]

private lemma runBackward_babaiQuantizeStep_col {c r : ℕ}
    {A : Matrix (Fin c) (Fin c) ℝ} (hU : A.IsUpperTriangular) (hpos : ∀ j, 0 < A j j)
    (S : Matrix (Fin c) (Fin r) ℝ) (rnd : RoundingFn) (col : Fin r)
    (hScol : ∀ j, S j col ≠ 0) :
    let sCol : Fin c → ℝ := fun j ↦ S j col
    let B : Matrix (Fin c) (Fin c) ℝ := A * Matrix.diagonal sCol
    let φ := matrixOfCols (gramSchmidtNormedCol B)
    ∀ (k : ℕ) (hk : k ≤ c) (st : LoopState c r),
      let st' := runBackward (babaiQuantizeStep A S rnd) k hk st
      let res := babaiNearestPlaneDown B φ rnd k hk (matCol st.res col, fun a ↦ st.intW a col)
      matCol st'.res col = res.1 ∧ (fun a ↦ st'.intW a col) = res.2 := by
  intro sCol B φ k
  have hφ : ∀ j : Fin c,
      gramSchmidtNormedCol B j = (|sCol j|⁻¹ * sCol j) • EuclideanSpace.single j (1 : ℝ) := by
    intro j
    have hcol : matCol B = fun i ↦ sCol i • matCol A i := funext (matCol_mul_diagonal A sCol)
    rw [gramSchmidtNormedCol_def, hcol, gramSchmidtNormed_smul_of_ne_zero _ hScol j,
      ← gramSchmidtNormedCol_def, (gramSchmidt_upperTriangular_pos_diag hU hpos j).2]
  induction k with
  | zero =>
    intro hk st
    rw [runBackward_zero, babaiNearestPlaneDown_zero]
    exact ⟨rfl, rfl⟩
  | succ k ih =>
    intro hk st
    simp only [runBackward_succ, babaiNearestPlaneDown_succ]
    let j : Fin c := ⟨k, hk⟩
    have hsign_ne : |sCol j|⁻¹ * sCol j ≠ 0 :=
      mul_ne_zero (inv_ne_zero (abs_ne_zero.mpr (hScol j))) (hScol j)
    have hzeta :
        ⟪matCol φ j, matCol st.res col⟫_ℝ / ⟪matCol φ j, matCol B j⟫_ℝ =
          (st.res j col / A j j) / S j col := by
      rw [matCol_matrixOfCols, hφ j, real_inner_smul_left, real_inner_smul_left,
        EuclideanSpace.inner_single_left, EuclideanSpace.inner_single_left]
      simp only [conj_trivial, one_mul, matCol_apply, B, Matrix.mul_diagonal]
      have hAj : A j j ≠ 0 := ne_of_gt (hpos j)
      have hSj : S j col ≠ 0 := hScol j
      dsimp only [sCol]; field_simp [hsign_ne, hAj, hSj]
    have hstep_res : matCol (babaiQuantizeStep A S rnd j st).res col =
        (babaiStep B φ rnd j (matCol st.res col, fun a ↦ st.intW a col)).1 := by
      ext a
      rw [babaiQuantizeStep_def, babaiStep_def, hzeta]
      simp [matCol_apply, setRow_apply, colMulRow_apply, roundVec_apply, B, Matrix.mul_diagonal,
        sCol]
      ring
    have hstep_intW : (fun a ↦ (babaiQuantizeStep A S rnd j st).intW a col) =
        (babaiStep B φ rnd j (matCol st.res col, fun a ↦ st.intW a col)).2 := by
      funext a
      rw [babaiQuantizeStep_def, babaiStep_def, hzeta]
      simp [Function.update, roundVec_apply]
    have hpair := ih (Nat.le_of_lt hk) (babaiQuantizeStep A S rnd j st)
    rw [hstep_res, hstep_intW] at hpair
    exact hpair

/-- Undamped exact equivalence between batched `babaiQuantizeStep` with an upper-triangular
Cholesky factor `A` (`Aᵀ * A = (X * T)ᵀ * (X * T)`) and column-wise `babaiNearestPlane` on
`X * diag(s_col)` with permutation `Tℤ`. -/
theorem babaiQuantizeStep_eq_babaiNearestPlane_of_transpose_mul_self_eq {n c r : ℕ}
    (X : Matrix (Fin n) (Fin c) ℝ) (W S : Matrix (Fin c) (Fin r) ℝ)
    (τ : Equiv.Perm (Fin c)) {A : Matrix (Fin c) (Fin c) ℝ}
    (hU : A.IsUpperTriangular) (hpos : ∀ j, 0 < A j j)
    (hgram : Aᵀ * A = (X * τ.permMatrix ℝ)ᵀ * (X * τ.permMatrix ℝ))
    (rnd : RoundingFn) (col : Fin r) (hScol : ∀ j, S j col ≠ 0) :
    let T := τ.permMatrix ℝ
    let Tℤ := τ.permMatrix ℤ
    let out := runBackward (babaiQuantizeStep A (Tᵀ * S) rnd) c le_rfl ⟨A * (Tᵀ * W), Tᵀ * W, 0⟩
    (fun j ↦ (Tℤ * out.intW) j col) =
      babaiNearestPlane (X * Matrix.diagonal (fun j ↦ S j col)) Tℤ rnd
        (X.toEuclideanLin (WithLp.toLp 2 (fun j ↦ W j col))) := by
  intro T Tℤ out
  have hTScol : ∀ j, (Tᵀ * S) j col ≠ 0 := fun j ↦ by
    have hcol : (Tᵀ * S) j col = (Tᵀ *ᵥ (fun k ↦ S k col)) j := by
      simp [Matrix.mul_apply, Matrix.mulVec, dotProduct]
    rw [hcol, (diagonal_mul_permMatrix τ _).2.2]
    exact hScol (τ⁻¹ j)
  have hcol_out := (runBackward_babaiQuantizeStep_col hU hpos (Tᵀ * S) rnd col hTScol c le_rfl
    ⟨A * (Tᵀ * W), Tᵀ * W, 0⟩).2
  have hA_babai : (fun j ↦ out.intW j col) =
      babaiNearestPlane (A * Matrix.diagonal (fun j ↦ (Tᵀ * S) j col)) 1 rnd
        (A.toEuclideanLin (WithLp.toLp 2 (fun j ↦ (Tᵀ * W) j col))) := by
    rw [babaiNearestPlane_def]
    dsimp only
    have hAW : matCol (A * (Tᵀ * W)) col =
        A.toEuclideanLin (WithLp.toLp 2 (fun j ↦ (Tᵀ * W) j col)) := by
      rw [matCol_mul, matCol_def]
    rw [map_intCast_one, Matrix.mul_one, Matrix.one_mulVec, ← hAW]
    exact hcol_out
  have hXT_babai := babaiNearestPlane_eq_of_transpose_mul_self_eq hgram
    (fun j ↦ (Tᵀ * S) j col) (fun j ↦ (Tᵀ * W) j col) 1 rnd
  have hB_eq : (X * T) * Matrix.diagonal (fun j ↦ (Tᵀ * S) j col) =
      X * Matrix.diagonal (fun j ↦ S j col) * Tℤ.map Int.cast := by
    have hs : (fun j ↦ (Tᵀ * S) j col) = T⁻¹ *ᵥ (fun j ↦ S j col) := by
      rw [(diagonal_mul_permMatrix τ _).2.1]
      ext j
      simp only [Matrix.mul_apply, Matrix.mulVec, dotProduct]
      rfl
    rw [hs, permMatrix_int_map_cast, Matrix.mul_assoc, ← (diagonal_mul_permMatrix τ _).1,
      ← Matrix.mul_assoc]
  have hy_eq : (X * T).toEuclideanLin (WithLp.toLp 2 (fun j ↦ (Tᵀ * W) j col)) =
      X.toEuclideanLin (WithLp.toLp 2 (fun j ↦ W j col)) := by
    have hw : (fun j ↦ (Tᵀ * W) j col) = Tᵀ *ᵥ (fun j ↦ W j col) := by
      ext j; simp [Matrix.mul_apply, Matrix.mulVec, dotProduct]
    rw [hw, toEuclideanLin_toLp_eq, toEuclideanLin_toLp_eq, Matrix.mulVec_mulVec,
      Matrix.mul_assoc, permMatrix_mul_transpose τ, Matrix.mul_one]
  have hmul_col : (fun j ↦ (Tℤ * out.intW) j col) = Tℤ *ᵥ (fun j ↦ out.intW j col) := by
    ext j; simp [Matrix.mul_apply, Matrix.mulVec, dotProduct]
  rw [hmul_col, hA_babai, hXT_babai, babaiNearestPlane_def, babaiNearestPlane_def]
  dsimp only
  rw [map_intCast_one, Matrix.mul_one, Matrix.one_mulVec, hB_eq, hy_eq]

/-- Batched `babaiQuantizeDefault` coincides column-by-column with `babaiNearestPlane` for any
factor `X_fac` satisfying `X_facᵀ * X_fac = dampedHessian X damp`. -/
theorem babaiQuantizeDefault_eq_babaiNearestPlane {n m c r : ℕ}
    (X : Matrix (Fin n) (Fin c) ℝ) (W S : Matrix (Fin c) (Fin r) ℝ)
    {damp : ℝ} (hdamp : 0 < damp) (rnd : RoundingFn)
    {X_fac : Matrix (Fin m) (Fin c) ℝ} (hfac : X_facᵀ * X_fac = dampedHessian X damp)
    (col : Fin r) (hScol : ∀ j, S j col ≠ 0) :
    (fun j ↦ (babaiQuantizeDefault X W S hdamp rnd).1 j col) =
      babaiNearestPlane (X_fac * Matrix.diagonal (fun j ↦ S j col)) 1 rnd
        (X_fac.toEuclideanLin (WithLp.toLp 2 (fun j ↦ W j col))) := by
  let hH := posDef_dampedHessian X hdamp
  have hgram : hH.choleskyUpperᵀ * hH.choleskyUpper =
      (X_fac * (1 : Equiv.Perm (Fin c)).permMatrix ℝ)ᵀ *
      (X_fac * (1 : Equiv.Perm (Fin c)).permMatrix ℝ) := by
    rw [Matrix.permMatrix_one, Matrix.mul_one, hfac, hH.transpose_choleskyUpper_mul_self]
  have hmain := babaiQuantizeStep_eq_babaiNearestPlane_of_transpose_mul_self_eq
    X_fac W S 1 hH.isUpperTriangular_choleskyUpper hH.choleskyUpper_diag_pos hgram rnd col hScol
  rw [babaiQuantizeDefault_def]
  simpa [Matrix.permMatrix_one] using hmain

/-- Batched `babaiQuantize` with permutation `τ` coincides column-by-column with
`babaiNearestPlane` with integer permutation `τ.permMatrix ℤ` for any factor `X_fac` satisfying
`X_facᵀ * X_fac = dampedHessian X damp`. -/
theorem babaiQuantize_eq_babaiNearestPlane {n m c r : ℕ}
    (X : Matrix (Fin n) (Fin c) ℝ) (W S : Matrix (Fin c) (Fin r) ℝ)
    (τ : Equiv.Perm (Fin c)) {damp : ℝ} (hdamp : 0 < damp) (rnd : RoundingFn)
    {X_fac : Matrix (Fin m) (Fin c) ℝ} (hfac : X_facᵀ * X_fac = dampedHessian X damp)
    (col : Fin r) (hScol : ∀ j, S j col ≠ 0) :
    (fun j ↦ (babaiQuantize X W S τ hdamp rnd).1 j col) =
      babaiNearestPlane (X_fac * Matrix.diagonal (fun j ↦ S j col)) (τ.permMatrix ℤ) rnd
        (X_fac.toEuclideanLin (WithLp.toLp 2 (fun j ↦ W j col))) := by
  let T := τ.permMatrix ℝ
  have hH_perm : dampedHessian (X * T) damp = (X_fac * T)ᵀ * (X_fac * T) := by
    calc dampedHessian (X * T) damp
        = Tᵀ * Xᵀ * (X * T) + damp • (1 : Matrix (Fin c) (Fin c) ℝ) := by
          rw [dampedHessian_def, Matrix.transpose_mul]
      _ = Tᵀ * (Xᵀ * X + damp • 1) * T := by
          rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
            permMatrix_transpose_mul τ, Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_assoc]
      _ = Tᵀ * (X_facᵀ * X_fac) * T := by rw [← dampedHessian_def, ← hfac]
      _ = (X_fac * T)ᵀ * (X_fac * T) := by
          simp only [Matrix.transpose_mul, Matrix.mul_assoc]
  let hH := posDef_dampedHessian (X * T) hdamp
  have hgram : hH.choleskyUpperᵀ * hH.choleskyUpper = (X_fac * T)ᵀ * (X_fac * T) := by
    rw [hH.transpose_choleskyUpper_mul_self, hH_perm]
  have hmain := babaiQuantizeStep_eq_babaiNearestPlane_of_transpose_mul_self_eq
    X_fac W S τ hH.isUpperTriangular_choleskyUpper hH.choleskyUpper_diag_pos hgram rnd col hScol
  rw [babaiQuantize_def]
  dsimp only
  rw [babaiQuantizeDefault_def]
  exact hmain

end BatchedBabaiQuantize

/-! ### Part 3: Non-Vacuity Witness -/

section NonVacuityWitness

/-- Concrete non-degenerate `3 × 2` witness verifying concrete Gram-Schmidt QR reuse across
permuted scales, normalized Gram-Schmidt invariance, and batched `babaiQuantize` agreement with
`babaiNearestPlane`. -/
theorem batchedBabai_witness_fin_three_two :
    let X : Matrix (Fin 3) (Fin 2) ℝ := Matrix.of ![![3, 6], ![4, 8], ![0, 5]]
    let X_aug : Matrix (Fin 5) (Fin 2) ℝ :=
      Matrix.of ![![3, 6], ![4, 8], ![0, 5], ![1, 0], ![0, 1]]
    let W : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of ![![1 / 2], ![1 / 3]]
    let S : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of ![![2], ![3]]
    let s : Fin 2 → ℝ := fun j ↦ S j 0
    let τ : Equiv.Perm (Fin 2) := Equiv.swap 0 1
    let T := τ.permMatrix ℝ
    let Φ := qrOrthoFactor (X * T)
    let R := qrUpperFactor (X * T)
    Φᵀ * Φ = 1 ∧
    X * T = Φ * R ∧
    (X * Matrix.diagonal s) * T = Φ * (R * Matrix.diagonal (T⁻¹ *ᵥ s)) ∧
    qrOrthoFactor ((X * Matrix.diagonal s) * T) = Φ ∧
    qrUpperFactor ((X * Matrix.diagonal s) * T) = R * Matrix.diagonal (T⁻¹ *ᵥ s) ∧
    (∀ j : Fin 2,
      gramSchmidtNormedCol (X * Matrix.diagonal s * T) j =
        gramSchmidtNormedCol (X * T) j) ∧
    (fun j ↦ (babaiQuantize X W S τ zero_lt_one round).1 j 0) =
      babaiNearestPlane (X_aug * Matrix.diagonal s) (τ.permMatrix ℤ) round
        (X_aug.toEuclideanLin (WithLp.toLp 2 (fun j ↦ W j 0))) := by
  intro X X_aug W S s τ T Φ R
  have hX : LinearIndependent ℝ (matCol X) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have h0 : g 0 * 3 + g 1 * 6 = 0 := by
      simpa [Fin.sum_univ_two, X, matCol_apply] using
        congr_arg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 0) hg
    have h2 : g 1 * 5 = 0 := by
      simpa [Fin.sum_univ_two, X, matCol_apply] using
        congr_arg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 2) hg
    intro j
    fin_cases j
    · change g 0 = 0; linarith
    · change g 1 = 0; linarith
  have hs_pos : ∀ j : Fin 2, 0 < s j := fun j ↦ by fin_cases j <;> simp [s, S]
  have hS0 : ∀ j : Fin 2, S j 0 ≠ 0 := fun j ↦ ne_of_gt (hs_pos j)
  have hfac : X_augᵀ * X_aug = dampedHessian X 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [X, X_aug, dampedHessian_def, Matrix.mul_apply, Fin.sum_univ_five,
        Fin.sum_univ_three]
  obtain ⟨hΦ, _, hQR, hscaled, _, hpos_reuse⟩ := babai_permute_qr_reuse hX τ s
  obtain ⟨hΦ_eq, hR_eq⟩ := hpos_reuse hs_pos
  exact ⟨hΦ, hQR, hscaled, hΦ_eq, hR_eq,
    fun j ↦ gramSchmidtNormedCol_mul_diagonal_perm_of_pos X τ hs_pos j,
    babaiQuantize_eq_babaiNearestPlane X W S τ zero_lt_one round hfac 0 hS0⟩

end NonVacuityWitness

end Papers.arxiv_2507_18553
