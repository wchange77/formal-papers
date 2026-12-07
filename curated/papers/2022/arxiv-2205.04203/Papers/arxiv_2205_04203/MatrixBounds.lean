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

public import Papers.arxiv_2205_04203.BlockAlgebra

import PaperLib.NumericalAnalysis.LinearAlgebra.Conditioning
import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.Basic
import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.EckartYoung

/-!
# Singular-Value Inequalities and Orthogonal-Block Inverse Norm Identity

Matrix-analytic prerequisites shared across the paper's proof modules, all inside
`namespace Papers.«arxiv-2205.04203»`:

1. Singular-value product inequalities, orthogonal/permutation invariance, inverse-norm identity,
   diagonal singular values, and submatrix / block-triangular interlacing.
2. Complementary orthogonal block inverse norm equality `‖V₂₂⁻¹‖₂ = ‖V₁₁⁻¹‖₂` for
   `V ∈ orthogonalGroup (Fin p) ℝ`.
-/

public section

open scoped Matrix RealInnerProductSpace

namespace Papers.arxiv_2205_04203

/-! ### 1. Singular-Value Product, Orthogonal-Invariance, and Interlacing Bounds -/

section SingularValueBounds

private theorem toCLM_mul {l m n : ℕ} (A : Matrix (Fin l) (Fin m) ℝ)
    (B : Matrix (Fin m) (Fin n) ℝ) :
    LinearMap.toContinuousLinearMap (A * B).toEuclideanLin =
      (LinearMap.toContinuousLinearMap A.toEuclideanLin).comp
        (LinearMap.toContinuousLinearMap B.toEuclideanLin) := by
  ext x i
  exact (congrFun (Matrix.mulVec_mulVec x.ofLp A B) i).symm

private theorem singularValue_eq_clm {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (k : ℕ) :
    A.singularValue k =
      ((LinearMap.toContinuousLinearMap A.toEuclideanLin).singularValue k : ℝ) := by
  rw [Matrix.singularValue_def, ContinuousLinearMap.singularValue_eq_linearMap_singularValues]
  rfl

/-- Multiplicative Weyl inequality for matrix singular values:
`σ_{i + j}(A * B) ≤ σ_i(A) * σ_j(B)`. -/
theorem singularValue_mul_add_le {l m n : ℕ} (A : Matrix (Fin l) (Fin m) ℝ)
    (B : Matrix (Fin m) (Fin n) ℝ) (i j : ℕ) :
    (A * B).singularValue (i + j) ≤ A.singularValue i * B.singularValue j := by
  rw [singularValue_eq_clm, singularValue_eq_clm, singularValue_eq_clm, toCLM_mul]
  exact_mod_cast ContinuousLinearMap.singularValue_comp_add_le_mul
    (LinearMap.toContinuousLinearMap A.toEuclideanLin)
    (LinearMap.toContinuousLinearMap B.toEuclideanLin) i j

/-- Left spectral-norm bound on singular values: `σ_j(A * B) ≤ ‖A‖₂ * σ_j(B)`. -/
theorem singularValue_mul_le_spectralNorm_mul {l m n : ℕ} (A : Matrix (Fin l) (Fin m) ℝ)
    (B : Matrix (Fin m) (Fin n) ℝ) (j : ℕ) :
    (A * B).singularValue j ≤ Matrix.spectralNorm A * B.singularValue j := by
  rw [singularValue_eq_clm, singularValue_eq_clm, Matrix.spectralNorm_def, toCLM_mul]
  have h := ContinuousLinearMap.singularValue_comp_le_left
    (LinearMap.toContinuousLinearMap A.toEuclideanLin)
    (LinearMap.toContinuousLinearMap B.toEuclideanLin) j
  exact_mod_cast h

/-- Right spectral-norm bound on singular values: `σ_j(A * B) ≤ σ_j(A) * ‖B‖₂`. -/
theorem singularValue_mul_le_mul_spectralNorm {l m n : ℕ} (A : Matrix (Fin l) (Fin m) ℝ)
    (B : Matrix (Fin m) (Fin n) ℝ) (j : ℕ) :
    (A * B).singularValue j ≤ A.singularValue j * Matrix.spectralNorm B := by
  rw [singularValue_eq_clm, singularValue_eq_clm, Matrix.spectralNorm_def, toCLM_mul]
  have h := ContinuousLinearMap.singularValue_comp_le_right
    (LinearMap.toContinuousLinearMap A.toEuclideanLin)
    (LinearMap.toContinuousLinearMap B.toEuclideanLin) j
  exact_mod_cast h

/-- Lower bound via an invertible right factor: `σ_j(A) ≤ σ_j(A * B) * ‖B⁻¹‖₂`. -/
theorem singularValue_le_mul_spectralNorm_inv_right {m p : ℕ} (A : Matrix (Fin m) (Fin p) ℝ)
    {B : Matrix (Fin p) (Fin p) ℝ} (hB : IsUnit B) (j : ℕ) :
    A.singularValue j ≤ (A * B).singularValue j * Matrix.spectralNorm B⁻¹ := by
  have hinv : B * B⁻¹ = 1 := Matrix.mul_nonsing_inv B ((Matrix.isUnit_iff_isUnit_det B).mp hB)
  have hA : A = (A * B) * B⁻¹ := by rw [Matrix.mul_assoc, hinv, Matrix.mul_one]
  conv_lhs => rw [hA]
  exact singularValue_mul_le_mul_spectralNorm (A * B) B⁻¹ j

/-- Lower bound via an invertible left factor: `σ_j(B) ≤ ‖A⁻¹‖₂ * σ_j(A * B)`. -/
theorem singularValue_le_spectralNorm_inv_mul_left {m p : ℕ} {A : Matrix (Fin m) (Fin m) ℝ}
    (hA : IsUnit A) (B : Matrix (Fin m) (Fin p) ℝ) (j : ℕ) :
    B.singularValue j ≤ Matrix.spectralNorm A⁻¹ * (A * B).singularValue j := by
  have hinv : A⁻¹ * A = 1 := Matrix.nonsing_inv_mul A ((Matrix.isUnit_iff_isUnit_det A).mp hA)
  have hB : B = A⁻¹ * (A * B) := by rw [← Matrix.mul_assoc, hinv, Matrix.one_mul]
  conv_lhs => rw [hB]
  exact singularValue_mul_le_spectralNorm_mul A⁻¹ (A * B) j

/-- Right multiplication by an orthogonal matrix preserves all singular values. -/
theorem singularValue_mul_orthogonal_right {m p : ℕ} (A : Matrix (Fin m) (Fin p) ℝ)
    {V : Matrix (Fin p) (Fin p) ℝ} (hV : V ∈ Matrix.orthogonalGroup (Fin p) ℝ) (j : ℕ) :
    (A * V).singularValue j = A.singularValue j := by
  have hVt : Vᵀ.IsOrthonormalCols := by
    rw [Matrix.isOrthonormalCols_iff, Matrix.transpose_transpose]
    exact (Matrix.mem_orthogonalGroup_iff (Fin p) ℝ).mp hV
  simpa only [Matrix.transpose_transpose] using hVt.singularValue_mul_transpose_right A j

/-- Left multiplication by an orthogonal matrix preserves all singular values. -/
theorem singularValue_orthogonal_mul_left {m p : ℕ} {U : Matrix (Fin m) (Fin m) ℝ}
    (hU : U ∈ Matrix.orthogonalGroup (Fin m) ℝ) (A : Matrix (Fin m) (Fin p) ℝ) (j : ℕ) :
    (U * A).singularValue j = A.singularValue j :=
  ((isOrthonormalCols_iff_mem_orthogonalGroup U).mpr hU).singularValue_mul_left A j

/-- Right multiplication by a permutation matrix preserves all singular values. -/
theorem singularValue_mul_permMatrixHom {m p : ℕ} (A : Matrix (Fin m) (Fin p) ℝ)
    (π : Equiv.Perm (Fin p)) (j : ℕ) :
    (A * Matrix.permMatrixHom (R := ℝ) π).singularValue j = A.singularValue j :=
  singularValue_mul_orthogonal_right A (permMatrixHom_mem_orthogonalGroup π) j

/-- Left multiplication by a permutation matrix preserves all singular values. -/
theorem singularValue_permMatrixHom_mul {m p : ℕ} (π : Equiv.Perm (Fin m))
    (A : Matrix (Fin m) (Fin p) ℝ) (j : ℕ) :
    (Matrix.permMatrixHom (R := ℝ) π * A).singularValue j = A.singularValue j :=
  singularValue_orthogonal_mul_left (permMatrixHom_mem_orthogonalGroup π) A j

/-- Right multiplication by an orthogonal matrix preserves the spectral norm. -/
theorem spectralNorm_mul_orthogonal_right {m p : ℕ} (A : Matrix (Fin m) (Fin p) ℝ)
    {V : Matrix (Fin p) (Fin p) ℝ} (hV : V ∈ Matrix.orthogonalGroup (Fin p) ℝ) :
    Matrix.spectralNorm (A * V) = Matrix.spectralNorm A := by
  rw [← Matrix.singularValue_zero_eq_spectralNorm, ← Matrix.singularValue_zero_eq_spectralNorm]
  exact singularValue_mul_orthogonal_right A hV 0

/-- Right multiplication by a permutation matrix preserves the spectral norm. -/
theorem spectralNorm_mul_permMatrixHom {m p : ℕ} (A : Matrix (Fin m) (Fin p) ℝ)
    (π : Equiv.Perm (Fin p)) :
    Matrix.spectralNorm (A * Matrix.permMatrixHom (R := ℝ) π) = Matrix.spectralNorm A :=
  spectralNorm_mul_orthogonal_right A (permMatrixHom_mem_orthogonalGroup π)

/-- Left multiplication by an orthogonal matrix preserves the spectral norm. -/
theorem spectralNorm_orthogonal_mul_left {m p : ℕ} {U : Matrix (Fin m) (Fin m) ℝ}
    (hU : U ∈ Matrix.orthogonalGroup (Fin m) ℝ) (A : Matrix (Fin m) (Fin p) ℝ) :
    Matrix.spectralNorm (U * A) = Matrix.spectralNorm A :=
  ((isOrthonormalCols_iff_mem_orthogonalGroup U).mpr hU).spectralNorm_mul_left A

/-- Spectral norm of an inverse equals the reciprocal of the smallest singular value:
`‖A⁻¹‖₂ = σ_{k-1}(A)⁻¹` for invertible `A : Matrix (Fin k) (Fin k) ℝ` with `1 ≤ k`. -/
theorem spectralNorm_inv_eq_inv_singularValue_last {k : ℕ} (hk : 1 ≤ k)
    {A : Matrix (Fin k) (Fin k) ℝ} (hA : IsUnit A) :
    Matrix.spectralNorm A⁻¹ = (A.singularValue (k - 1))⁻¹ := by
  have : NeZero k := ⟨by omega⟩
  rw [Matrix.spectralNorm_eq_l2OpNorm, Matrix.singularValue_def]
  exact Matrix.l2_opNorm_inv_eq_inv_singularValues_pred hA

/-- A square matrix `A : Matrix (Fin k) (Fin k) ℝ` (`1 ≤ k`) is invertible iff its smallest
singular value `σ_{k-1}(A)` is strictly positive. -/
theorem isUnit_iff_singularValue_last_pos {k : ℕ} (hk : 1 ≤ k) (A : Matrix (Fin k) (Fin k) ℝ) :
    IsUnit A ↔ 0 < A.singularValue (k - 1) := by
  rw [Matrix.singularValue_pos_iff]
  have hle : A.rank ≤ k := by
    simpa only [Fintype.card_fin] using Matrix.rank_le_width A
  have hrk_iff : k - 1 < A.rank ↔ A.rank = k := by omega
  rw [hrk_iff, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
  constructor
  · intro hdet
    have hinj : Function.Injective A.mulVecLin := by
      intro x y hxy
      have hinv := Matrix.nonsing_inv_mul A (isUnit_iff_ne_zero.mpr hdet)
      have hx : A⁻¹ *ᵥ (A *ᵥ x) = A⁻¹ *ᵥ (A *ᵥ y) := congrArg (A⁻¹ *ᵥ ·) hxy
      simpa only [Matrix.mulVec_mulVec, hinv, Matrix.one_mulVec] using hx
    have hker : LinearMap.ker A.mulVecLin = ⊥ := LinearMap.ker_eq_bot.mpr hinj
    have hnull := LinearMap.finrank_range_add_finrank_ker A.mulVecLin
    rw [hker, finrank_bot, add_zero, Module.finrank_pi] at hnull
    simpa only [Matrix.rank, Fintype.card_fin] using hnull
  · intro hrk hdet
    obtain ⟨v, hv_ne, hv0⟩ := (Matrix.exists_mulVec_eq_zero_iff).mpr hdet
    have hmem : v ∈ LinearMap.ker A.mulVecLin := hv0
    have hker_ne : LinearMap.ker A.mulVecLin ≠ ⊥ := by
      intro hbot
      rw [hbot, Submodule.mem_bot] at hmem
      exact hv_ne hmem
    have hker_pos : 0 < Module.finrank ℝ (LinearMap.ker A.mulVecLin) :=
      Nat.pos_of_ne_zero
        (mt (Submodule.finrank_eq_zero (S := LinearMap.ker A.mulVecLin)).mp hker_ne)
    have hnull := LinearMap.finrank_range_add_finrank_ker A.mulVecLin
    rw [Module.finrank_pi, Fintype.card_fin] at hnull
    have hrk' : Module.finrank ℝ (LinearMap.range A.mulVecLin) = k := hrk
    omega

/-- Singular values of a diagonal matrix with nonnegative nonincreasing diagonal entries equal the
diagonal entries themselves. -/
theorem singularValue_diagonal_of_antitone {p : ℕ} {d : Fin p → ℝ}
    (hd_nn : ∀ i, 0 ≤ d i) (hd_anti : Antitone d) (j : Fin p) :
    (Matrix.diagonal d).singularValue j.1 = d j := by
  let D : Matrix.CompactSVD p p (min p p) :=
    { U := Matrix.of fun i (t : Fin (min p p)) ↦ if i.1 = t.1 then 1 else 0
      s := fun t ↦ d ⟨t.1, by omega⟩
      V := Matrix.of fun i (t : Fin (min p p)) ↦ if i.1 = t.1 then 1 else 0 }
  have hU_orth : D.U.IsOrthonormalCols := by
    rw [Matrix.isOrthonormalCols_iff]
    ext a b
    simp only [D, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Matrix.one_apply]
    rw [Finset.sum_eq_single (⟨a.1, by omega⟩ : Fin p)]
    · by_cases hab : a = b
      · subst hab; simp
      · have hne : a.1 ≠ b.1 := Fin.val_ne_of_ne hab
        simp [hab, hne]
    · intro x _ hx
      have hne : x.1 ≠ a.1 := fun h ↦ hx (Fin.ext h)
      simp [hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hord : D.IsOrderedThinSVD (Matrix.diagonal d) := by
    refine ⟨⟨hU_orth, hU_orth, fun t ↦ hd_nn _, ?_⟩, fun a b hab ↦ hd_anti hab⟩
    ext i l
    rw [D.eval_apply, Matrix.diagonal_apply]
    simp only [D, Matrix.of_apply]
    rw [Finset.sum_eq_single (⟨i.1, by omega⟩ : Fin (min p p))]
    · by_cases hil : i = l
      · subst hil; simp
      · have hne : l.1 ≠ i.1 := Fin.val_ne_of_ne (Ne.symm hil)
        simp [hil, hne]
    · intro x _ hx
      have hne : i.1 ≠ x.1 := fun h ↦ hx (Fin.ext h.symm)
      simp [hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  have heq := hord.singularValues_eq ⟨j.1, by omega⟩
  rw [Matrix.singularValue_def]
  exact (heq.symm : (Matrix.toEuclideanLin (Matrix.diagonal d)).singularValues j.1 = d j)

/-- Submatrix singular-value interlacing: for injective row and column maps `e₁, e₂`,
`σ_j(A.submatrix e₁ e₂) ≤ σ_j(A)`. -/
theorem singularValue_submatrix_le {m n m' n' : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    {e₁ : Fin m' → Fin m} {e₂ : Fin n' → Fin n}
    (he₁ : Function.Injective e₁) (he₂ : Function.Injective e₂) (j : ℕ) :
    (A.submatrix e₁ e₂).singularValue j ≤ A.singularValue j := by
  let E₁ : Matrix (Fin m') (Fin m) ℝ := Matrix.of fun i i' ↦ if e₁ i = i' then 1 else 0
  let E₂ : Matrix (Fin n) (Fin n') ℝ := Matrix.of fun l' l ↦ if l' = e₂ l then 1 else 0
  have hfac : A.submatrix e₁ e₂ = E₁ * A * E₂ := by
    ext i l
    simp only [Matrix.submatrix_apply, Matrix.mul_apply, E₁, E₂, Matrix.of_apply]
    have h1 : ∀ t : Fin n,
        (∑ s : Fin m, (if e₁ i = s then (1 : ℝ) else 0) * A s t) = A (e₁ i) t := by
      intro t
      rw [Finset.sum_eq_single (e₁ i)]
      · simp
      · intro s _ hs; simp [Ne.symm hs]
      · intro h; exact absurd (Finset.mem_univ _) h
    simp_rw [h1]
    rw [Finset.sum_eq_single (e₂ l)]
    · simp
    · intro t _ ht; simp [ht]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hE₁ : Matrix.spectralNorm E₁ ≤ 1 := by
    rw [Matrix.spectralNorm_le_iff zero_le_one]
    intro x
    rw [one_mul]
    refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    have hcoord : ∀ i : Fin m', ‖(E₁.toEuclideanLin x).ofLp i‖ ^ 2 = ‖x.ofLp (e₁ i)‖ ^ 2 := by
      intro i
      have hmul : (E₁.toEuclideanLin x).ofLp i = x.ofLp (e₁ i) := by
        change (E₁ *ᵥ x.ofLp) i = x.ofLp (e₁ i)
        simp only [Matrix.mulVec, dotProduct, E₁, Matrix.of_apply]
        rw [Finset.sum_eq_single (e₁ i)]
        · simp
        · intro s _ hs; simp [Ne.symm hs]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [hmul]
    simp_rw [hcoord]
    calc
      ∑ i : Fin m', ‖x.ofLp (e₁ i)‖ ^ 2 =
          ∑ s ∈ Finset.univ.image e₁, ‖x.ofLp s‖ ^ 2 := by
        rw [Finset.sum_image (fun a _ b _ hab ↦ he₁ hab)]
      _ ≤ ∑ s : Fin m, ‖x.ofLp s‖ ^ 2 :=
        Finset.sum_le_univ_sum_of_nonneg fun _ ↦ sq_nonneg _
  have hE₂ : Matrix.spectralNorm E₂ ≤ 1 := by
    rw [← Matrix.spectralNorm_transpose]
    rw [Matrix.spectralNorm_le_iff zero_le_one]
    intro x
    rw [one_mul]
    refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    have hcoord : ∀ l : Fin n', ‖(E₂ᵀ.toEuclideanLin x).ofLp l‖ ^ 2 = ‖x.ofLp (e₂ l)‖ ^ 2 := by
      intro l
      have hmul : (E₂ᵀ.toEuclideanLin x).ofLp l = x.ofLp (e₂ l) := by
        change (E₂ᵀ *ᵥ x.ofLp) l = x.ofLp (e₂ l)
        simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, E₂, Matrix.of_apply]
        rw [Finset.sum_eq_single (e₂ l)]
        · simp
        · intro s _ hs; simp [hs]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [hmul]
    simp_rw [hcoord]
    calc
      ∑ l : Fin n', ‖x.ofLp (e₂ l)‖ ^ 2 =
          ∑ s ∈ Finset.univ.image e₂, ‖x.ofLp s‖ ^ 2 := by
        rw [Finset.sum_image (fun a _ b _ hab ↦ he₂ hab)]
      _ ≤ ∑ s : Fin n, ‖x.ofLp s‖ ^ 2 :=
        Finset.sum_le_univ_sum_of_nonneg fun _ ↦ sq_nonneg _
  rw [hfac]
  calc
    (E₁ * A * E₂).singularValue j ≤ (E₁ * A).singularValue j * Matrix.spectralNorm E₂ :=
      singularValue_mul_le_mul_spectralNorm (E₁ * A) E₂ j
    _ ≤ (Matrix.spectralNorm E₁ * A.singularValue j) * 1 :=
      mul_le_mul (singularValue_mul_le_spectralNorm_mul E₁ A j) hE₂
        (Matrix.spectralNorm_nonneg E₂) (mul_nonneg (Matrix.spectralNorm_nonneg E₁)
          (Matrix.singularValue_nonneg A j))
    _ ≤ 1 * A.singularValue j * 1 := by
      nlinarith [Matrix.singularValue_nonneg A j]
    _ = A.singularValue j := by ring

/-- Leading principal block singular-value interlacing: `σ_j(block11 k hk M) ≤ σ_j(M)`. -/
theorem singularValue_block11_le {p : ℕ} (k : ℕ) (hk : k ≤ p)
    (M : Matrix (Fin p) (Fin p) ℝ) (j : ℕ) :
    (block11 k hk M).singularValue j ≤ M.singularValue j := by
  have heq : block11 k hk M = M.submatrix (Fin.castLE hk) (Fin.castLE hk) := by
    ext i l; simp [block11_apply]
  rw [heq]
  exact singularValue_submatrix_le M (Fin.castLE_injective hk) (Fin.castLE_injective hk) j

/-- Column-submatrix singular-value interlacing: `σ_j(colBlockLeft k hk S) ≤ σ_j(S)`. -/
theorem singularValue_colBlockLeft_le {n p : ℕ} (k : ℕ) (hk : k ≤ p)
    (S : Matrix (Fin n) (Fin p) ℝ) (j : ℕ) :
    (colBlockLeft k hk S).singularValue j ≤ S.singularValue j := by
  have heq : colBlockLeft k hk S = S.submatrix id (Fin.castLE hk) := by
    ext i l; simp [colBlockLeft_apply]
  rw [heq]
  exact singularValue_submatrix_le S Function.injective_id (Fin.castLE_injective hk) j

/-- Trailing block singular-value interlacing for block-upper-triangular matrices:
if `block21 k hk M = 0`, then `σ_{k + j}(M) ≤ σ_j(block22 k hk M)`. -/
theorem singularValue_add_le_block22 {p : ℕ} (k : ℕ) (hk : k ≤ p)
    {M : Matrix (Fin p) (Fin p) ℝ} (h21 : block21 k hk M = 0) (j : ℕ) :
    M.singularValue (k + j) ≤ (block22 k hk M).singularValue j := by
  let M_top : Matrix (Fin p) (Fin p) ℝ :=
    fromFinBlocks k hk (block11 k hk M) (block12 k hk M) 0 0
  let M_bot : Matrix (Fin p) (Fin p) ℝ :=
    fromFinBlocks k hk 0 0 0 (block22 k hk M)
  have hsplit : M = M_top + M_bot := by
    conv_lhs => rw [← fromFinBlocks_eq_self k hk M, h21]
    ext i l
    simp only [M_top, M_bot, Matrix.add_apply, fromFinBlocks_apply, Matrix.zero_apply]
    split_ifs <;> ring
  have hrank : M_top.rank ≤ k := by
    let E_top : Matrix (Fin p) (Fin k) ℝ :=
      Matrix.of fun i t ↦ if i.1 = t.1 then 1 else 0
    have hfac : M_top = E_top * rowBlockTop k hk M := by
      ext i l
      simp only [M_top, fromFinBlocks_apply, Matrix.mul_apply, E_top, Matrix.of_apply,
        rowBlockTop_apply, Matrix.zero_apply]
      by_cases hi : i.1 < k
      · rw [Finset.sum_eq_single (⟨i.1, hi⟩ : Fin k)]
        · by_cases hl : l.1 < k
          · simp [hi, hl, block11_apply]
          · have hlp : l.1 < p := l.2
            have hlk : (⟨k + (l.1 - k), by omega⟩ : Fin p) = l :=
              Fin.ext (by change k + (l.1 - k) = l.1; omega)
            simp [hi, hl, block12_apply, hlk]
        · intro t _ ht
          have hne : i.1 ≠ t.1 := fun h ↦ ht (Fin.ext h.symm)
          simp [hne]
        · intro h; exact absurd (Finset.mem_univ _) h
      · have hzero : ∀ t : Fin k, (if i.1 = t.1 then (1 : ℝ) else 0) *
            M (Fin.castLE hk t) l = 0 := fun t ↦ by
          have hne : i.1 ≠ t.1 := by omega
          simp [hne]
        simp [hi, hzero]
    rw [hfac]
    exact (Matrix.rank_mul_le_left E_top (rowBlockTop k hk M)).trans
      (by simpa only [Fintype.card_fin] using Matrix.rank_le_width E_top)
  have htop0 : M_top.singularValue k = 0 := Matrix.singularValue_eq_zero_of_rank_le hrank
  have hbot : M_bot.singularValue j = (block22 k hk M).singularValue j := by
    let E_bot : Matrix (Fin p) (Fin (p - k)) ℝ :=
      Matrix.of fun i t ↦ if i.1 = k + t.1 then 1 else 0
    have hE_eq : ∀ (a : Fin p) (b : Fin (p - k)), a.1 = k + b.1 → E_bot a b = 1 :=
      fun a b h ↦ by dsimp [E_bot]; exact ite_eq_left_iff.mpr fun hc ↦ absurd h hc
    have hE_ne : ∀ (a : Fin p) (b : Fin (p - k)), a.1 ≠ k + b.1 → E_bot a b = 0 :=
      fun a b h ↦ by dsimp [E_bot]; exact ite_eq_right_iff.mpr fun hc ↦ absurd hc h
    have hE_orth : E_bot.IsOrthonormalCols := by
      rw [Matrix.isOrthonormalCols_iff]
      ext a b
      simp only [E_bot, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply,
        Matrix.one_apply]
      rw [Finset.sum_eq_single (⟨k + a.1, by omega⟩ : Fin p)]
      · by_cases hab : a = b
        · subst hab; simp
        · have hne : a.1 ≠ b.1 := Fin.val_ne_of_ne hab
          simp [hab, hne]
      · intro x _ hx
        have hne : x.1 ≠ k + a.1 := fun h ↦ hx (Fin.ext h)
        simp [hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hE_mul_lt : ∀ {i : Fin p}, i.1 < k → ∀ x : Fin (p - k),
        (E_bot * block22 k hk M) i x = 0 := by
      intro i hi x
      rw [Matrix.mul_apply]
      refine Finset.sum_eq_zero fun s _ ↦ ?_
      rw [hE_ne i s (by omega), zero_mul]
    have hE_mul_ge : ∀ {i : Fin p} (hi : k ≤ i.1) (x : Fin (p - k)),
        (E_bot * block22 k hk M) i x =
          block22 k hk M ⟨i.1 - k, by have := i.2; omega⟩ x := by
      intro i hi x
      have hip : i.1 < p := i.2
      rw [Matrix.mul_apply]
      rw [Finset.sum_eq_single (⟨i.1 - k, by omega⟩ : Fin (p - k))]
      · rw [hE_eq i ⟨i.1 - k, by omega⟩ (by dsimp; omega), one_mul]
      · intro s _ hs
        have hne : i.1 ≠ k + s.1 := fun h ↦ hs (Fin.ext (by dsimp; omega))
        rw [hE_ne i s hne, zero_mul]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hfac : M_bot = E_bot * block22 k hk M * E_botᵀ := by
      ext i l
      simp only [M_bot, fromFinBlocks_apply, Matrix.zero_apply]
      rw [Matrix.mul_apply]
      by_cases hi : i.1 < k
      · have hsum : ∑ x : Fin (p - k), (E_bot * block22 k hk M) i x * E_botᵀ x l = 0 :=
          Finset.sum_eq_zero fun x _ ↦ by rw [hE_mul_lt hi x, zero_mul]
        rw [hsum]
        split_ifs <;> rfl
      · have hik : k ≤ i.1 := by omega
        by_cases hl : l.1 < k
        · have hsum : ∑ x : Fin (p - k), (E_bot * block22 k hk M) i x * E_botᵀ x l = 0 :=
            Finset.sum_eq_zero fun x _ ↦ by
              rw [Matrix.transpose_apply, hE_ne l x (by omega), mul_zero]
          rw [hsum]
          simp [hi, hl]
        · have hlp : l.1 < p := l.2
          simp only [hi, hl, ↓reduceDIte]
          symm
          rw [Finset.sum_eq_single (⟨l.1 - k, by omega⟩ : Fin (p - k))]
          · rw [hE_mul_ge hik, Matrix.transpose_apply,
              hE_eq l ⟨l.1 - k, by omega⟩ (by dsimp; omega), mul_one]
          · intro x _ hx
            have hne : l.1 ≠ k + x.1 := fun h ↦ hx (Fin.ext (by dsimp; omega))
            rw [Matrix.transpose_apply, hE_ne l x hne, mul_zero]
          · intro h; exact absurd (Finset.mem_univ _) h
    rw [hfac, hE_orth.singularValue_mul_transpose_right, hE_orth.singularValue_mul_left]
  rw [hsplit, singularValue_eq_clm]
  have hadd : LinearMap.toContinuousLinearMap (M_top + M_bot).toEuclideanLin =
      LinearMap.toContinuousLinearMap M_top.toEuclideanLin +
        LinearMap.toContinuousLinearMap M_bot.toEuclideanLin := by
    ext x i
    simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply]
  rw [hadd]
  have hweyl : (((LinearMap.toContinuousLinearMap M_top.toEuclideanLin +
      LinearMap.toContinuousLinearMap M_bot.toEuclideanLin).singularValue (k + j)) : ℝ) ≤
      (LinearMap.toContinuousLinearMap M_top.toEuclideanLin).singularValue k +
        (LinearMap.toContinuousLinearMap M_bot.toEuclideanLin).singularValue j := by
    exact_mod_cast ContinuousLinearMap.singularValue_add_index_le
      (LinearMap.toContinuousLinearMap M_top.toEuclideanLin)
      (LinearMap.toContinuousLinearMap M_bot.toEuclideanLin) k j
  rw [← singularValue_eq_clm, ← singularValue_eq_clm, htop0, hbot, zero_add] at hweyl
  simpa only [← hsplit] using hweyl

end SingularValueBounds

/-! ### 2. Complementary Orthogonal Block Inverse Norm Equality -/

section OrthogonalBlockInv

private theorem spectralNorm_inv_sq_eq_one_add {k r : ℕ} (hk : 1 ≤ k)
    {A : Matrix (Fin k) (Fin k) ℝ} {B : Matrix (Fin k) (Fin r) ℝ}
    (hA : IsUnit A) (hAB : A * Aᵀ + B * Bᵀ = 1) :
    Matrix.spectralNorm A⁻¹ ^ 2 = 1 + Matrix.spectralNorm (A⁻¹ * B) ^ 2 := by
  have hA_inv : A⁻¹ * A = 1 := Matrix.nonsing_inv_mul A ((Matrix.isUnit_iff_isUnit_det A).mp hA)
  have hAt_inv : Aᵀ * (A⁻¹)ᵀ = 1 := by
    simpa only [← Matrix.transpose_mul, Matrix.transpose_one] using congrArg Matrix.transpose hA_inv
  have hid : 1 + (A⁻¹ * B) * (A⁻¹ * B)ᵀ = A⁻¹ * (A⁻¹)ᵀ := by
    calc
      1 + (A⁻¹ * B) * (A⁻¹ * B)ᵀ
          = (A⁻¹ * A) * (Aᵀ * (A⁻¹)ᵀ) + A⁻¹ * B * Bᵀ * (A⁻¹)ᵀ := by
        rw [hA_inv, hAt_inv, Matrix.one_mul, Matrix.transpose_mul]
        simp only [Matrix.mul_assoc]
      _ = A⁻¹ * (A * Aᵀ + B * Bᵀ) * (A⁻¹)ᵀ := by
        simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
      _ = A⁻¹ * (A⁻¹)ᵀ := by rw [hAB, Matrix.mul_one]
  have hquad : ∀ x : EuclideanSpace ℝ (Fin k),
      ‖(A⁻¹)ᵀ.toEuclideanLin x‖ ^ 2 = ‖x‖ ^ 2 + ‖(A⁻¹ * B)ᵀ.toEuclideanLin x‖ ^ 2 := by
    intro x
    have hinner : ∀ {m : ℕ} (M : Matrix (Fin k) (Fin m) ℝ),
        ‖Mᵀ.toEuclideanLin x‖ ^ 2 = inner ℝ x ((M * Mᵀ).toEuclideanLin x) := by
      intro m M
      rw [← real_inner_self_eq_norm_sq]
      have hmul : (M * Mᵀ).toEuclideanLin x = M.toEuclideanLin (Mᵀ.toEuclideanLin x) := by
        ext i; exact (congrFun (Matrix.mulVec_mulVec x.ofLp M Mᵀ) i).symm
      have h1 : M.toEuclideanLin = LinearMap.adjoint Mᵀ.toEuclideanLin := by
        conv_lhs => rw [show M = (Mᵀ)ᴴ by ext i j; simp [Matrix.conjTranspose_apply]]
        exact Matrix.toEuclideanLin_conjTranspose_eq_adjoint Mᵀ
      rw [hmul, h1, LinearMap.adjoint_inner_right]
    rw [hinner A⁻¹, hinner (A⁻¹ * B), ← hid]
    have hadd : (1 + (A⁻¹ * B) * (A⁻¹ * B)ᵀ).toEuclideanLin x =
        x + ((A⁻¹ * B) * (A⁻¹ * B)ᵀ).toEuclideanLin x := by
      ext i; simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply]
    rw [hadd, inner_add_right, real_inner_self_eq_norm_sq]
  have hle1 : Matrix.spectralNorm A⁻¹ ^ 2 ≤ 1 + Matrix.spectralNorm (A⁻¹ * B) ^ 2 := by
    have hspec : Matrix.spectralNorm (A⁻¹)ᵀ ≤
        Real.sqrt (1 + Matrix.spectralNorm (A⁻¹ * B) ^ 2) := by
      rw [Matrix.spectralNorm_le_iff (Real.sqrt_nonneg _)]
      intro x
      refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
      rw [mul_pow, Real.sq_sqrt (by positivity), hquad x]
      have hBnorm : ‖(A⁻¹ * B)ᵀ.toEuclideanLin x‖ ≤
          Matrix.spectralNorm (A⁻¹ * B) * ‖x‖ := by
        simpa only [Matrix.spectralNorm_transpose] using
          Matrix.norm_toEuclideanLin_le_spectralNorm (A⁻¹ * B)ᵀ x
      have hBsq : ‖(A⁻¹ * B)ᵀ.toEuclideanLin x‖ ^ 2 ≤
          Matrix.spectralNorm (A⁻¹ * B) ^ 2 * ‖x‖ ^ 2 := by
        nlinarith [norm_nonneg ((A⁻¹ * B)ᵀ.toEuclideanLin x),
          mul_nonneg (Matrix.spectralNorm_nonneg (A⁻¹ * B)) (norm_nonneg x)]
      nlinarith
    rw [← Matrix.spectralNorm_transpose A⁻¹]
    exact (pow_le_pow_left₀ (Matrix.spectralNorm_nonneg _) hspec 2).trans_eq
      (Real.sq_sqrt (by positivity))
  have h1le : 1 ≤ Matrix.spectralNorm A⁻¹ ^ 2 := by
    let e0 : EuclideanSpace ℝ (Fin k) :=
      WithLp.toLp 2 (fun i : Fin k ↦ if i.1 = 0 then (1 : ℝ) else 0)
    have he0 : ‖e0‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq]
      rw [Finset.sum_eq_single (⟨0, by omega⟩ : Fin k)]
      · simp [e0]
      · intro i _ hi
        have hne : i.1 ≠ 0 := fun h ↦ hi (Fin.ext h)
        simp [e0, hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hle := Matrix.norm_toEuclideanLin_le_spectralNorm (A⁻¹)ᵀ e0
    rw [Matrix.spectralNorm_transpose] at hle
    have hsq : ‖(A⁻¹)ᵀ.toEuclideanLin e0‖ ^ 2 ≤ Matrix.spectralNorm A⁻¹ ^ 2 * ‖e0‖ ^ 2 := by
      nlinarith [norm_nonneg ((A⁻¹)ᵀ.toEuclideanLin e0),
        mul_nonneg (Matrix.spectralNorm_nonneg A⁻¹) (norm_nonneg e0)]
    nlinarith [hquad e0, sq_nonneg ‖(A⁻¹ * B)ᵀ.toEuclideanLin e0‖]
  have hle2 : 1 + Matrix.spectralNorm (A⁻¹ * B) ^ 2 ≤ Matrix.spectralNorm A⁻¹ ^ 2 := by
    have hspec : Matrix.spectralNorm (A⁻¹ * B)ᵀ ≤
        Real.sqrt (Matrix.spectralNorm A⁻¹ ^ 2 - 1) := by
      rw [Matrix.spectralNorm_le_iff (Real.sqrt_nonneg _)]
      intro x
      refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
      rw [mul_pow, Real.sq_sqrt (by linarith)]
      have hAnorm : ‖(A⁻¹)ᵀ.toEuclideanLin x‖ ≤ Matrix.spectralNorm A⁻¹ * ‖x‖ := by
        simpa only [Matrix.spectralNorm_transpose] using
          Matrix.norm_toEuclideanLin_le_spectralNorm (A⁻¹)ᵀ x
      have hAsq : ‖(A⁻¹)ᵀ.toEuclideanLin x‖ ^ 2 ≤ Matrix.spectralNorm A⁻¹ ^ 2 * ‖x‖ ^ 2 := by
        nlinarith [norm_nonneg ((A⁻¹)ᵀ.toEuclideanLin x),
          mul_nonneg (Matrix.spectralNorm_nonneg A⁻¹) (norm_nonneg x)]
      nlinarith [hquad x]
    rw [← Matrix.spectralNorm_transpose (A⁻¹ * B)]
    have hpow := (pow_le_pow_left₀ (Matrix.spectralNorm_nonneg _) hspec 2).trans_eq
      (Real.sq_sqrt (by linarith))
    linarith
  linarith

/-- **CS-decomposition complementary inverse-norm equality**: if `V ∈ orthogonalGroup (Fin p) ℝ`
and `1 ≤ k < p` with `block11 k hk V` invertible, then `block22 k hk V` is also invertible and
`‖(block22 k hk V)⁻¹‖₂ = ‖(block11 k hk V)⁻¹‖₂`. -/
theorem spectralNorm_block22_inv_eq_block11_inv {p : ℕ} (k : ℕ) (hk1 : 1 ≤ k) (hkp : k < p)
    {V : Matrix (Fin p) (Fin p) ℝ} (hV : V ∈ Matrix.orthogonalGroup (Fin p) ℝ)
    (h11 : IsUnit (block11 k hkp.le V)) :
    IsUnit (block22 k hkp.le V) ∧
      Matrix.spectralNorm (block22 k hkp.le V)⁻¹ = Matrix.spectralNorm (block11 k hkp.le V)⁻¹ := by
  have hk : k ≤ p := hkp.le
  set A := block11 k hk V
  set B := block12 k hk V
  set C := block21 k hk V
  set D := block22 k hk V
  have hVVt : V * Vᵀ = 1 := (Matrix.mem_orthogonalGroup_iff (Fin p) ℝ).mp hV
  have hV_eq : V = fromFinBlocks k hk A B C D := (fromFinBlocks_eq_self k hk V).symm
  have hmul : fromFinBlocks k hk (A * Aᵀ + B * Bᵀ) (A * Cᵀ + B * Dᵀ)
      (C * Aᵀ + D * Bᵀ) (C * Cᵀ + D * Dᵀ) = blockDiagJoin k hk 1 1 := by
    rw [blockDiagJoin_one, ← hVVt]
    conv_lhs => rw [← fromFinBlocks_mul, ← fromFinBlocks_transpose, ← hV_eq]
  have hAA : A * Aᵀ + B * Bᵀ = 1 := by
    have := congrArg (block11 k hk) hmul
    simpa only [block11_fromFinBlocks, blockDiagJoin_def] using this
  have hAC : A * Cᵀ + B * Dᵀ = 0 := by
    have := congrArg (block12 k hk) hmul
    simpa only [block12_fromFinBlocks, blockDiagJoin_def] using this
  have hCC : C * Cᵀ + D * Dᵀ = 1 := by
    have := congrArg (block22 k hk) hmul
    simpa only [block22_fromFinBlocks, blockDiagJoin_def] using this
  have hA_inv : A⁻¹ * A = 1 := Matrix.nonsing_inv_mul A ((Matrix.isUnit_iff_isUnit_det A).mp h11)
  have hD_unit : IsUnit D := by
    have hDt_det : Dᵀ.det ≠ 0 := by
      intro hdet
      obtain ⟨y, hy_ne, hDy⟩ := (Matrix.exists_mulVec_eq_zero_iff).mpr hdet
      have hACy : A *ᵥ (Cᵀ *ᵥ y) = 0 := by
        have h0 : (A * Cᵀ + B * Dᵀ) *ᵥ y = 0 := by rw [hAC, Matrix.zero_mulVec]
        rw [Matrix.add_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hDy,
          Matrix.mulVec_zero, add_zero] at h0
        exact h0
      have hCy : Cᵀ *ᵥ y = 0 := by
        have h1 := congrArg (A⁻¹ *ᵥ ·) hACy
        rwa [Matrix.mulVec_mulVec, hA_inv, Matrix.one_mulVec, Matrix.mulVec_zero] at h1
      have h1y : (C * Cᵀ + D * Dᵀ) *ᵥ y = y := by rw [hCC, Matrix.one_mulVec]
      rw [Matrix.add_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hCy, hDy,
        Matrix.mulVec_zero, Matrix.mulVec_zero, add_zero] at h1y
      exact hy_ne h1y.symm
    rw [Matrix.isUnit_iff_isUnit_det, ← Matrix.det_transpose]
    exact isUnit_iff_ne_zero.mpr hDt_det
  have hD_inv : D⁻¹ * D = 1 :=
    Matrix.nonsing_inv_mul D ((Matrix.isUnit_iff_isUnit_det D).mp hD_unit)
  have hDt_inv : Dᵀ * (D⁻¹)ᵀ = 1 := by
    simpa only [← Matrix.transpose_mul, Matrix.transpose_one] using congrArg Matrix.transpose hD_inv
  have hrel : A⁻¹ * B = -(D⁻¹ * C)ᵀ := by
    have h0 : A⁻¹ * (A * Cᵀ + B * Dᵀ) * (D⁻¹)ᵀ = 0 := by
      rw [hAC, Matrix.mul_zero, Matrix.zero_mul]
    rw [Matrix.mul_add, Matrix.add_mul, ← Matrix.mul_assoc A⁻¹ A Cᵀ, hA_inv, Matrix.one_mul,
      Matrix.mul_assoc A⁻¹ (B * Dᵀ) (D⁻¹)ᵀ, Matrix.mul_assoc B Dᵀ (D⁻¹)ᵀ, hDt_inv,
      Matrix.mul_one, ← Matrix.transpose_mul] at h0
    exact eq_neg_of_add_eq_zero_right h0
  have hsqA := spectralNorm_inv_sq_eq_one_add hk1 h11 hAA
  have hsqD :=
    spectralNorm_inv_sq_eq_one_add (by omega : 1 ≤ p - k) hD_unit (by rw [add_comm]; exact hCC)
  have hnorm_eq : Matrix.spectralNorm (A⁻¹ * B) = Matrix.spectralNorm (D⁻¹ * C) := by
    rw [hrel, Matrix.spectralNorm_neg, Matrix.spectralNorm_transpose]
  refine ⟨hD_unit, ?_⟩
  have hsq_eq : Matrix.spectralNorm D⁻¹ ^ 2 = Matrix.spectralNorm A⁻¹ ^ 2 := by
    rw [hsqD, hsqA, hnorm_eq]
  exact (sq_eq_sq₀ (Matrix.spectralNorm_nonneg D⁻¹) (Matrix.spectralNorm_nonneg A⁻¹)).mp hsq_eq

end OrthogonalBlockInv

end Papers.arxiv_2205_04203
