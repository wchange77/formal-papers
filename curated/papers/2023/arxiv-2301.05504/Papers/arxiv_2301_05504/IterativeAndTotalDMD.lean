module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stephen A Falconer, David J. B. Lloyd,
   Naratip Santitissadeekorn, "Combining Dynamic Mode Decomposition with Ensemble Kalman
   Filtering for Tracking and Forecasting", arXiv:2301.05504 (v1),
   https://arxiv.org/abs/2301.05504, DOI: https://doi.org/10.1016/j.physd.2023.133741. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.Woodbury
public import PaperLib.NumericalAnalysis.LinearAlgebra.LeastSquares
public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import Papers.arxiv_2301_05504.HankelDMD

import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Total DMD, Windowed/Online DMD Variants, and Cumulative SVD Variance (`arXiv:2301.05504v1`)

Formalization of Total DMD (TDMD), Windowed DMD/TDMD, exponentially weighted Online DMD with
Sherman–Morrison rank-1 updates, and cumulative SVD variance ratios from Stephen A. Falconer,
David J. B. Lloyd, and Naratip Santitissadeekorn, *Combining Dynamic Mode Decomposition with
Ensemble Kalman Filtering for Tracking and Forecasting* (`arXiv:2301.05504v1`,
`dave_template.tex`, lines 126, 267–269, 515, 650, 759, 873–898).

## Main declarations

- **Total DMD (TDMD)**:
  `Papers.arxiv_2301_05504.tdmdAugmentedMatrix`,
  `Papers.arxiv_2301_05504.tdmdProjData`,
  `Papers.arxiv_2301_05504.tdmdOperator`,
  `Papers.arxiv_2301_05504.pinv_mul_mul_transpose_of_orthonormalCols`,
  `Papers.arxiv_2301_05504.tdmdOperator_eq_dmdExactOperator`,
  `Papers.arxiv_2301_05504.tdmdOperator_mul_eq_of_linearConsistent`,
  `Papers.arxiv_2301_05504.tdmdAugmentedMatrix_truncatedSVD_rank_le`,
  `Papers.arxiv_2301_05504.tdmdAugmentedMatrix_truncatedSVD_frobenius_sq`,
  `Papers.arxiv_2301_05504.tdmdAugmentedMatrix_truncatedSVD_le_total_sq`.
- **Windowed DMD/TDMD and Online DMD**:
  `Papers.arxiv_2301_05504.windowedSnapshots`,
  `Papers.arxiv_2301_05504.windowedDMDOp`,
  `Papers.arxiv_2301_05504.windowedTDMDOp`,
  `Papers.arxiv_2301_05504.windowedDMDOp_mulVec_dmdStateIter`,
  `Papers.arxiv_2301_05504.windowedDMDOp_eq_of_dmdStateIter`,
  `Papers.arxiv_2301_05504.windowedTDMDOp_mul_dmdStateIter`,
  `Papers.arxiv_2301_05504.onlineWeight`,
  `Papers.arxiv_2301_05504.onlineSqrtWeightDiag`,
  `Papers.arxiv_2301_05504.onlineDMDWeightedOp`,
  `Papers.arxiv_2301_05504.sum_weighted_sq_sub_onlineDMD_le`,
  `Papers.arxiv_2301_05504.onlineDMDInvCovStep`,
  `Papers.arxiv_2301_05504.onlineDMDInvCovStep_mul_eq_one`,
  `Papers.arxiv_2301_05504.onlineDMDInvCovStep_pos_denom_of_posDef`,
  `Papers.arxiv_2301_05504.onlineDMDOpStep`,
  `Papers.arxiv_2301_05504.onlineDMDOpStep_eq_of_isHermitian`,
  `Papers.arxiv_2301_05504.onlineDMDOpStep_eq_of_posDef`.
- **Cumulative SVD variance & witnesses**:
  `Papers.arxiv_2301_05504.svdCumVarianceRatio`,
  `Papers.arxiv_2301_05504.svdCumVarianceRatio_nonneg`,
  `Papers.arxiv_2301_05504.svdCumVarianceRatio_le_one`,
  `Papers.arxiv_2301_05504.svdCumVarianceRatio_mono`,
  `Papers.arxiv_2301_05504.one_sub_svdCumVarianceRatio_eq_frobenius`,
  `Papers.arxiv_2301_05504.svdCumVarianceRatio_eq_one_of_rank_le`,
  `Papers.arxiv_2301_05504.hankel_iterative_nondegenerate_fin_two_witness`.

## Source correspondence

- `dave_template.tex`:
  - Sections 1, 2.1.2, 3.1, and 3.3 (lines 126, 267–269, 515, 650):
    `Papers.arxiv_2301_05504.tdmdAugmentedMatrix`,
    `Papers.arxiv_2301_05504.tdmdProjData`,
    `Papers.arxiv_2301_05504.tdmdOperator`,
    `Papers.arxiv_2301_05504.pinv_mul_mul_transpose_of_orthonormalCols`,
    `Papers.arxiv_2301_05504.tdmdOperator_eq_dmdExactOperator`,
    `Papers.arxiv_2301_05504.tdmdOperator_mul_eq_of_linearConsistent`,
    `Papers.arxiv_2301_05504.windowedSnapshots`,
    `Papers.arxiv_2301_05504.windowedDMDOp`,
    `Papers.arxiv_2301_05504.windowedTDMDOp`,
    `Papers.arxiv_2301_05504.onlineWeight`,
    `Papers.arxiv_2301_05504.onlineSqrtWeightDiag`,
    `Papers.arxiv_2301_05504.onlineDMDWeightedOp`,
    `Papers.arxiv_2301_05504.sum_weighted_sq_sub_onlineDMD_le`,
    `Papers.arxiv_2301_05504.onlineDMDInvCovStep`,
    `Papers.arxiv_2301_05504.onlineDMDInvCovStep_mul_eq_one`,
    `Papers.arxiv_2301_05504.onlineDMDOpStep`,
    `Papers.arxiv_2301_05504.onlineDMDOpStep_eq_of_posDef`.
  - Sections 4.2 and 4.4 (lines 759, 873–898):
    `Papers.arxiv_2301_05504.svdCumVarianceRatio`,
    `Papers.arxiv_2301_05504.svdCumVarianceRatio_nonneg`,
    `Papers.arxiv_2301_05504.svdCumVarianceRatio_le_one`,
    `Papers.arxiv_2301_05504.svdCumVarianceRatio_mono`,
    `Papers.arxiv_2301_05504.one_sub_svdCumVarianceRatio_eq_frobenius`,
    `Papers.arxiv_2301_05504.svdCumVarianceRatio_eq_one_of_rank_le`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2301_05504

open scoped Matrix Matrix.Norms.Frobenius

/-! ### 1. Total DMD (TDMD) and augmented low-rank approximation -/

section TotalDMD

/-- Augmented data matrix `[X; X'] : Matrix (Fin (n + n)) (Fin q) R` obtained by stacking `X`
over `X'` via `finSumFinEquiv.symm`. -/
def tdmdAugmentedMatrix {n q : ℕ} {R : Type*} (X X' : Matrix (Fin n) (Fin q) R) :
    Matrix (Fin (n + n)) (Fin q) R :=
  Matrix.reindex finSumFinEquiv (Equiv.refl (Fin q)) (Matrix.fromRows X X')

/-- Definitional expansion of `Papers.arxiv_2301_05504.tdmdAugmentedMatrix`. -/
theorem tdmdAugmentedMatrix_def {n q : ℕ} {R : Type*} (X X' : Matrix (Fin n) (Fin q) R) :
    tdmdAugmentedMatrix X X' =
      Matrix.reindex finSumFinEquiv (Equiv.refl (Fin q)) (Matrix.fromRows X X') := rfl

/-- Top-half row evaluation of `Papers.arxiv_2301_05504.tdmdAugmentedMatrix`. -/
@[simp, grind =]
theorem tdmdAugmentedMatrix_apply_castAdd {n q : ℕ} {R : Type*} (X X' : Matrix (Fin n) (Fin q) R)
    (i : Fin n) (j : Fin q) :
    tdmdAugmentedMatrix X X' (Fin.castAdd n i) j = X i j := by
  rw [tdmdAugmentedMatrix_def, Matrix.reindex_apply]
  change Matrix.fromRows X X' (finSumFinEquiv.symm (finSumFinEquiv (Sum.inl i))) j = X i j
  rw [Equiv.symm_apply_apply]
  rfl

/-- Bottom-half row evaluation of `Papers.arxiv_2301_05504.tdmdAugmentedMatrix` at
`i.addNat n`. -/
@[simp, grind =]
theorem tdmdAugmentedMatrix_apply_addNat {n q : ℕ} {R : Type*} (X X' : Matrix (Fin n) (Fin q) R)
    (i : Fin n) (j : Fin q) :
    tdmdAugmentedMatrix X X' (i.addNat n) j = X' i j := by
  rw [tdmdAugmentedMatrix_def, Matrix.reindex_apply, ← Fin.natAdd_eq_addNat]
  change Matrix.fromRows X X' (finSumFinEquiv.symm (finSumFinEquiv (Sum.inr i))) j = X' i j
  rw [Equiv.symm_apply_apply]
  rfl

/-- Bottom-half row evaluation of `Papers.arxiv_2301_05504.tdmdAugmentedMatrix`. -/
theorem tdmdAugmentedMatrix_apply_natAdd {n q : ℕ} {R : Type*} (X X' : Matrix (Fin n) (Fin q) R)
    (i : Fin n) (j : Fin q) :
    tdmdAugmentedMatrix X X' (Fin.natAdd n i) j = X' i j := by
  rw [Fin.natAdd_eq_addNat, tdmdAugmentedMatrix_apply_addNat]

/-- Orthogonal subspace projection `X * (Q * Qᵀ)` of snapshot matrix `X` onto the column space
of `Q`. -/
def tdmdProjData {n q r : ℕ} (X : Matrix (Fin n) (Fin q) ℝ) (Q : Matrix (Fin q) (Fin r) ℝ) :
    Matrix (Fin n) (Fin q) ℝ :=
  X * (Q * Qᵀ)

/-- Definitional expansion of `Papers.arxiv_2301_05504.tdmdProjData`. -/
theorem tdmdProjData_def {n q r : ℕ} (X : Matrix (Fin n) (Fin q) ℝ)
    (Q : Matrix (Fin q) (Fin r) ℝ) :
    tdmdProjData X Q = X * (Q * Qᵀ) := rfl

/-- Total DMD (TDMD) operator `(X' * Q) * (X * Q).pinv` on the subspace spanned by `Q`. -/
noncomputable def tdmdOperator {n q r : ℕ} (X X' : Matrix (Fin n) (Fin q) ℝ)
    (Q : Matrix (Fin q) (Fin r) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  (X' * Q) * (X * Q).pinv

/-- Definitional expansion of `Papers.arxiv_2301_05504.tdmdOperator`. -/
theorem tdmdOperator_def {n q r : ℕ} (X X' : Matrix (Fin n) (Fin q) ℝ)
    (Q : Matrix (Fin q) (Fin r) ℝ) :
    tdmdOperator X X' Q = (X' * Q) * (X * Q).pinv := rfl

/-- **Penrose right-isometry projection identity**: if `Qᵀ * Q = 1`, then
`(X * (Q * Qᵀ)).pinv = Q * (X * Q).pinv`. -/
theorem pinv_mul_mul_transpose_of_orthonormalCols {n q r : ℕ} (X : Matrix (Fin n) (Fin q) ℝ)
    {Q : Matrix (Fin q) (Fin r) ℝ} (hQ : Qᵀ * Q = 1) :
    (X * (Q * Qᵀ)).pinv = Q * (X * Q).pinv := by
  rw [Matrix.pinv_eq_iff_isMoorePenroseInverse, Matrix.isMoorePenroseInverse_iff]
  let M : Matrix (Fin n) (Fin q) ℝ := X * (Q * Qᵀ)
  let G : Matrix (Fin q) (Fin n) ℝ := Q * (X * Q).pinv
  have hMG : M * G = (X * Q) * (X * Q).pinv := by
    dsimp [M, G]
    calc (X * (Q * Qᵀ)) * (Q * (X * Q).pinv)
        = (X * Q) * (Qᵀ * Q) * (X * Q).pinv := by simp only [Matrix.mul_assoc]
      _ = (X * Q) * (X * Q).pinv := by rw [hQ, Matrix.mul_one]
  have hGM : G * M = Q * ((X * Q).pinv * (X * Q)) * Qᵀ := by
    dsimp [M, G]
    simp only [Matrix.mul_assoc]
  refine ⟨?_, ?_, ?_, ?_⟩
  · calc M * G * M = ((X * Q) * (X * Q).pinv * (X * Q)) * Qᵀ := by
          rw [hMG]; dsimp [M]; simp only [Matrix.mul_assoc]
      _ = (X * Q) * Qᵀ := by rw [Matrix.mul_pinv_mul_self]
      _ = M := by dsimp [M]; simp only [Matrix.mul_assoc]
  · calc G * M * G = Q * ((X * Q).pinv * (X * Q)) * (Qᵀ * Q) * (X * Q).pinv := by
          rw [hGM]; dsimp [G]; simp only [Matrix.mul_assoc]
      _ = Q * ((X * Q).pinv * (X * Q) * (X * Q).pinv) := by
          rw [hQ, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = G := by rw [Matrix.pinv_mul_self_mul_pinv]
  · rw [hMG]
    exact Matrix.isHermitian_mul_pinv (X * Q)
  · rw [hGM]
    have hHerm : ((X * Q).pinv * (X * Q)).IsHermitian := Matrix.isHermitian_pinv_mul (X * Q)
    have hQ_conj : Qᵀ = Qᴴ := (Matrix.conjTranspose_eq_transpose_of_trivial Q).symm
    rw [hQ_conj]
    exact Matrix.isHermitian_mul_mul_conjTranspose Q hHerm

/-- **TDMD operator as exact DMD on projected snapshots**: when `Qᵀ * Q = 1`, `tdmdOperator X X' Q`
coincides with `dmdExactOperator (tdmdProjData X Q) (tdmdProjData X' Q)`. -/
theorem tdmdOperator_eq_dmdExactOperator {n q r : ℕ} (X X' : Matrix (Fin n) (Fin q) ℝ)
    {Q : Matrix (Fin q) (Fin r) ℝ} (hQ : Qᵀ * Q = 1) :
    tdmdOperator X X' Q = dmdExactOperator (tdmdProjData X Q) (tdmdProjData X' Q) := by
  rw [tdmdOperator_def, dmdExactOperator_def, tdmdProjData_def, tdmdProjData_def,
    pinv_mul_mul_transpose_of_orthonormalCols X hQ]
  calc (X' * Q) * (X * Q).pinv
      = (X' * Q) * (Qᵀ * Q) * (X * Q).pinv := by rw [hQ, Matrix.mul_one]
    _ = (X' * (Q * Qᵀ)) * (Q * (X * Q).pinv) := by simp only [Matrix.mul_assoc]

/-- Exact reconstruction on `X * Q` when `ker (X * Q) ⊆ ker (X' * Q)`. -/
theorem tdmdOperator_mul_eq_of_linearConsistent {n q r : ℕ}
    {X X' : Matrix (Fin n) (Fin q) ℝ} {Q : Matrix (Fin q) (Fin r) ℝ}
    (hcons : ∀ v : Fin r → ℝ, (X * Q) *ᵥ v = 0 → (X' * Q) *ᵥ v = 0) :
    tdmdOperator X X' Q * (X * Q) = X' * Q := by
  rw [tdmdOperator_def]
  exact dmdExactOperator_mul_eq_shift_of_linearConsistent hcons

/-- Exact reconstruction on projected snapshots `tdmdProjData X Q` when
`ker (X * Q) ⊆ ker (X' * Q)`. -/
theorem tdmdOperator_mul_tdmdProjData_eq_of_linearConsistent {n q r : ℕ}
    {X X' : Matrix (Fin n) (Fin q) ℝ} {Q : Matrix (Fin q) (Fin r) ℝ}
    (hcons : ∀ v : Fin r → ℝ, (X * Q) *ᵥ v = 0 → (X' * Q) *ᵥ v = 0) :
    tdmdOperator X X' Q * tdmdProjData X Q = tdmdProjData X' Q := by
  rw [tdmdProjData_def, tdmdProjData_def]
  calc tdmdOperator X X' Q * (X * (Q * Qᵀ))
      = (tdmdOperator X X' Q * (X * Q)) * Qᵀ := by simp only [Matrix.mul_assoc]
    _ = (X' * Q) * Qᵀ := by rw [tdmdOperator_mul_eq_of_linearConsistent hcons]
    _ = X' * (Q * Qᵀ) := by simp only [Matrix.mul_assoc]

private lemma frobenius_norm_sq_real {a b : ℕ} (M : Matrix (Fin a) (Fin b) ℝ) :
    ‖M‖ ^ 2 = ∑ i : Fin a, ∑ j : Fin b, M i j ^ 2 := by
  rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow,
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity)]
  simp only [Real.rpow_two, Real.norm_eq_abs, sq_abs]

private lemma sum_singularValues_sq_filter_eq {a b : ℕ} (M : Matrix (Fin a) (Fin b) ℝ)
    (p : ℕ → Prop) [DecidablePred p] :
    ∑ j ∈ Finset.univ.filter
        (fun j : Fin (min (Fintype.card (Fin b)) (Fintype.card (Fin a))) ↦ p (j : ℕ)),
        ((Matrix.toEuclideanLin M).singularValues j) ^ 2 =
      ∑ j ∈ Finset.univ.filter (fun j : Fin (min b a) ↦ p (j : ℕ)),
        ((Matrix.toEuclideanLin M).singularValues j) ^ 2 := by
  refine Finset.sum_bij (fun j _ ↦ Fin.cast (by simp) j) ?_ ?_ ?_ ?_
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_cast] at hj ⊢
    exact hj
  · intro _ _ _ _ h
    exact Fin.cast_injective _ h
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
    exact ⟨Fin.cast (by simp) j, by simpa, rfl⟩
  · intro _ _
    rfl

/-- Squared Frobenius norm of `tdmdAugmentedMatrix X X'` splits as `‖X‖ ^ 2 + ‖X'‖ ^ 2`. -/
theorem frobenius_norm_sq_tdmdAugmentedMatrix {n q : ℕ} (X X' : Matrix (Fin n) (Fin q) ℝ) :
    ‖tdmdAugmentedMatrix X X'‖ ^ 2 = ‖X‖ ^ 2 + ‖X'‖ ^ 2 := by
  rw [frobenius_norm_sq_real, frobenius_norm_sq_real, frobenius_norm_sq_real, Fin.sum_univ_add]
  congr 1 <;> refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  · rw [tdmdAugmentedMatrix_apply_castAdd]
  · rw [tdmdAugmentedMatrix_apply_natAdd]

/-- Rank bound for the rank-`r` truncated SVD of `tdmdAugmentedMatrix X X'`. -/
theorem tdmdAugmentedMatrix_truncatedSVD_rank_le {n q : ℕ} (X X' : Matrix (Fin n) (Fin q) ℝ)
    (r : ℕ) :
    ((tdmdAugmentedMatrix X X').truncatedSVD r).rank ≤ r :=
  Matrix.rank_truncatedSVD_le (tdmdAugmentedMatrix X X') r

/-- Exact Frobenius tail error for the rank-`r` truncated SVD of `tdmdAugmentedMatrix X X'`. -/
theorem tdmdAugmentedMatrix_truncatedSVD_frobenius_sq {n q : ℕ}
    (X X' : Matrix (Fin n) (Fin q) ℝ) (r : ℕ) :
    ‖tdmdAugmentedMatrix X X' - (tdmdAugmentedMatrix X X').truncatedSVD r‖ ^ 2 =
      ∑ j ∈ Finset.univ.filter (fun j : Fin (min q (n + n)) ↦ r ≤ (j : ℕ)),
        ((Matrix.toEuclideanLin (tdmdAugmentedMatrix X X')).singularValues j) ^ 2 := by
  rw [Matrix.frobenius_norm_sub_truncatedSVD_sq (tdmdAugmentedMatrix X X') r]
  exact sum_singularValues_sq_filter_eq (tdmdAugmentedMatrix X X') (fun k ↦ r ≤ k)

/-- **TDMD total-least-squares low-rank optimality**: `(tdmdAugmentedMatrix X X').truncatedSVD r`
minimizes the joint Frobenius perturbation error `‖X - B₁‖ ^ 2 + ‖X' - B₂‖ ^ 2` over all rank
`≤ r` denoised pairs `(B₁, B₂)`. -/
theorem tdmdAugmentedMatrix_truncatedSVD_le_total_sq {n q r : ℕ}
    (X X' B₁ B₂ : Matrix (Fin n) (Fin q) ℝ)
    (hB : (tdmdAugmentedMatrix B₁ B₂).rank ≤ r) :
    ‖tdmdAugmentedMatrix X X' - (tdmdAugmentedMatrix X X').truncatedSVD r‖ ^ 2 ≤
      ‖X - B₁‖ ^ 2 + ‖X' - B₂‖ ^ 2 := by
  have hdiff : tdmdAugmentedMatrix X X' - tdmdAugmentedMatrix B₁ B₂ =
      tdmdAugmentedMatrix (X - B₁) (X' - B₂) := by
    ext i j
    refine Fin.addCases (fun i₁ ↦ ?_) (fun i₂ ↦ ?_) i
    · simp only [Matrix.sub_apply, tdmdAugmentedMatrix_apply_castAdd]
    · simp only [Matrix.sub_apply, tdmdAugmentedMatrix_apply_natAdd]
  rw [tdmdAugmentedMatrix_truncatedSVD_frobenius_sq,
    ← frobenius_norm_sq_tdmdAugmentedMatrix (X - B₁) (X' - B₂), ← hdiff,
    ← sum_singularValues_sq_filter_eq (tdmdAugmentedMatrix X X') (fun k ↦ r ≤ k)]
  exact Matrix.sum_sq_singularValues_le_frobenius_norm_sub_sq_of_rank_le
    (tdmdAugmentedMatrix X X') hB

end TotalDMD

/-! ### 2. Windowed DMD, Windowed TDMD, and Online DMD -/

section WindowedAndOnlineDMD

/-- Sliding window of the `w` most recent snapshots `x (t - (w - 1)), ..., x t` ending at time
`t` (guarded on `w - 1 ≤ t ∧ t < m` and defaulting to `0` out of bounds). -/
def windowedSnapshots {n m : ℕ} {R : Type*} [Zero R] (x : Fin m → Fin n → R) (t w : ℕ) :
    Fin w → Fin n → R :=
  if h : w - 1 ≤ t ∧ t < m then fun j ↦ x ⟨t - (w - 1) + j.1, by omega⟩ else fun _ _ ↦ 0

/-- Definitional expansion of `Papers.arxiv_2301_05504.windowedSnapshots`. -/
theorem windowedSnapshots_def {n m : ℕ} {R : Type*} [Zero R] (x : Fin m → Fin n → R)
    (t w : ℕ) :
    windowedSnapshots x t w =
      if h : w - 1 ≤ t ∧ t < m then fun j ↦ x ⟨t - (w - 1) + j.1, by omega⟩
      else fun _ _ ↦ 0 := rfl

/-- Evaluation of `Papers.arxiv_2301_05504.windowedSnapshots` inside the valid index domain
`w - 1 ≤ t` and `t < m`. -/
@[simp, grind =]
theorem windowedSnapshots_apply {n m : ℕ} {R : Type*} [Zero R] (x : Fin m → Fin n → R)
    {t w : ℕ} (htw : w - 1 ≤ t) (htm : t < m) (j : Fin w) :
    windowedSnapshots x t w j = x ⟨t - (w - 1) + j.1, by omega⟩ := by
  rw [windowedSnapshots_def, dite_eq_left ⟨htw, htm⟩]

/-- Last snapshot in a nonempty valid window equals `x ⟨t, htm⟩`. -/
theorem windowedSnapshots_last {n m : ℕ} {R : Type*} [Zero R] (x : Fin m → Fin n → R)
    {t w : ℕ} (hw : 0 < w) (htw : w - 1 ≤ t) (htm : t < m) :
    windowedSnapshots x t w ⟨w - 1, Nat.sub_lt hw Nat.one_pos⟩ = x ⟨t, htm⟩ := by
  rw [windowedSnapshots_apply x htw htm]
  congr 1
  ext
  dsimp only
  omega

/-- First snapshot in a nonempty valid window equals `x ⟨t - (w - 1), _⟩`. -/
theorem windowedSnapshots_zero {n m : ℕ} {R : Type*} [Zero R] (x : Fin m → Fin n → R)
    {t w : ℕ} (hw : 0 < w) (htw : w - 1 ≤ t) (htm : t < m) :
    windowedSnapshots x t w ⟨0, hw⟩ = x ⟨t - (w - 1), by omega⟩ := by
  rw [windowedSnapshots_apply x htw htm]
  congr 1

/-- Windowed exact DMD operator computed over the `w`-snapshot window ending at `t`. -/
noncomputable def windowedDMDOp {n m : ℕ} (x : Fin m → Fin n → ℝ) (t w : ℕ) :
    Matrix (Fin n) (Fin n) ℝ :=
  dmdExactOperator (dmdDataMatrix (windowedSnapshots x t w))
    (dmdShiftMatrix (windowedSnapshots x t w))

/-- Definitional expansion of `Papers.arxiv_2301_05504.windowedDMDOp`. -/
theorem windowedDMDOp_def {n m : ℕ} (x : Fin m → Fin n → ℝ) (t w : ℕ) :
    windowedDMDOp x t w =
      dmdExactOperator (dmdDataMatrix (windowedSnapshots x t w))
        (dmdShiftMatrix (windowedSnapshots x t w)) := rfl

/-- Windowed TDMD operator computed with right subspace `Q` over the `w`-snapshot window ending
at `t`. -/
noncomputable def windowedTDMDOp {n m r : ℕ} (x : Fin m → Fin n → ℝ) (t w : ℕ)
    (Q : Matrix (Fin (w - 1)) (Fin r) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  tdmdOperator (dmdDataMatrix (windowedSnapshots x t w))
    (dmdShiftMatrix (windowedSnapshots x t w)) Q

/-- Definitional expansion of `Papers.arxiv_2301_05504.windowedTDMDOp`. -/
theorem windowedTDMDOp_def {n m r : ℕ} (x : Fin m → Fin n → ℝ) (t w : ℕ)
    (Q : Matrix (Fin (w - 1)) (Fin r) ℝ) :
    windowedTDMDOp x t w Q =
      tdmdOperator (dmdDataMatrix (windowedSnapshots x t w))
        (dmdShiftMatrix (windowedSnapshots x t w)) Q := rfl

/-- When `Qᵀ * Q = 1`, `windowedTDMDOp` equals `dmdExactOperator` on the `Q`-projected window
data and shift matrices. -/
theorem windowedTDMDOp_eq_dmdExactOperator {n m r : ℕ} (x : Fin m → Fin n → ℝ) (t w : ℕ)
    {Q : Matrix (Fin (w - 1)) (Fin r) ℝ} (hQ : Qᵀ * Q = 1) :
    windowedTDMDOp x t w Q =
      dmdExactOperator (tdmdProjData (dmdDataMatrix (windowedSnapshots x t w)) Q)
        (tdmdProjData (dmdShiftMatrix (windowedSnapshots x t w)) Q) :=
  tdmdOperator_eq_dmdExactOperator _ _ hQ

private lemma dmdStateIter_add {n : ℕ} {R : Type*} [Semiring R] (A : Matrix (Fin n) (Fin n) R)
    (x₀ : Fin n → R) (a b : ℕ) :
    dmdStateIter A x₀ (a + b) = dmdStateIter A (dmdStateIter A x₀ a) b := by
  rw [dmdStateIter_def, dmdStateIter_def, dmdStateIter_def, add_comm, pow_add,
    Matrix.mulVec_mulVec]

/-- On a linear trajectory `dmdStateIter A x₀`, `windowedSnapshots` forms a linear trajectory
starting from `dmdStateIter A x₀ (t - (w - 1))`. -/
theorem windowedSnapshots_dmdStateIter {n m : ℕ} {R : Type*} [Semiring R]
    (A : Matrix (Fin n) (Fin n) R) (x₀ : Fin n → R) {t w : ℕ} (htw : w - 1 ≤ t) (htm : t < m)
    (j : Fin w) :
    windowedSnapshots (fun k : Fin m ↦ dmdStateIter A x₀ k.1) t w j =
      dmdStateIter A (dmdStateIter A x₀ (t - (w - 1))) j.1 := by
  rw [windowedSnapshots_apply _ htw htm]
  exact dmdStateIter_add A x₀ (t - (w - 1)) j.1

/-- On a linear trajectory `dmdStateIter A x₀`, `windowedDMDOp` exactly maps every snapshot in
the window `j : Fin (w - 1)` to the next snapshot. -/
theorem windowedDMDOp_mulVec_dmdStateIter {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (x₀ : Fin n → ℝ) {t w : ℕ} (htw : w - 1 ≤ t) (htm : t < m) (j : Fin (w - 1)) :
    windowedDMDOp (fun k : Fin m ↦ dmdStateIter A x₀ k.1) t w *ᵥ
        dmdStateIter A x₀ (t - (w - 1) + j.1) =
      dmdStateIter A x₀ (t - (w - 1) + j.1 + 1) := by
  let x : Fin m → Fin n → ℝ := fun k ↦ dmdStateIter A x₀ k.1
  let Xw := dmdDataMatrix (windowedSnapshots x t w)
  let Xw' := dmdShiftMatrix (windowedSnapshots x t w)
  have hshift : Xw' = A * Xw := by
    refine dmdShiftMatrix_eq_mul_dmdDataMatrix A (windowedSnapshots x t w) fun s ↦ ?_
    rw [windowedSnapshots_dmdStateIter A x₀ htw htm ⟨s.1 + 1, by omega⟩,
      windowedSnapshots_dmdStateIter A x₀ htw htm (Fin.castLE (Nat.sub_le w 1) s),
      Fin.val_castLE, dmdStateIter_succ]
  have hcons : ∀ v : Fin (w - 1) → ℝ, Xw *ᵥ v = 0 → Xw' *ᵥ v = 0 := fun v hv ↦ by
    rw [hshift, ← Matrix.mulVec_mulVec, hv, Matrix.mulVec_zero]
  have hrec := dmdExactOperator_mul_eq_shift_of_linearConsistent hcons
  have hcol := congrArg (· *ᵥ Pi.single j 1) hrec
  rw [← Matrix.mulVec_mulVec] at hcol
  have hleft : Xw *ᵥ Pi.single j (1 : ℝ) = dmdStateIter A x₀ (t - (w - 1) + j.1) := by
    ext i
    simp only [Xw, Matrix.mulVec_single, MulOpposite.op_one, one_smul, Matrix.col_apply,
      dmdDataMatrix_apply, windowedSnapshots_apply x htw htm, Fin.val_castLE, x]
  have hright : Xw' *ᵥ Pi.single j (1 : ℝ) = dmdStateIter A x₀ (t - (w - 1) + j.1 + 1) := by
    ext i
    simp only [Xw', Matrix.mulVec_single, MulOpposite.op_one, one_smul, Matrix.col_apply,
      dmdShiftMatrix_apply, windowedSnapshots_apply x htw htm, x]
    congr 1
  simpa only [windowedDMDOp_def, hleft, hright] using hcol

/-- Exact operator recovery for `windowedDMDOp` when the snapshot sequence is locally linear
on the window `t - (w - 1) ≤ s < t` and the window data matrix has surjective `mulVec`. -/
theorem windowedDMDOp_eq_of_dmdStateIter {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (x : Fin m → Fin n → ℝ) {t w : ℕ} (htw : w - 1 ≤ t) (htm : t < m)
    (hx : ∀ (s : ℕ), t - (w - 1) ≤ s → (hs2 : s < t) →
      x ⟨s + 1, by omega⟩ = A *ᵥ x ⟨s, by omega⟩)
    (hsurj : Function.Surjective (dmdDataMatrix (windowedSnapshots x t w)).mulVec) :
    windowedDMDOp x t w = A := by
  let Xw := dmdDataMatrix (windowedSnapshots x t w)
  let Xw' := dmdShiftMatrix (windowedSnapshots x t w)
  have hshift : Xw' = A * Xw := by
    refine dmdShiftMatrix_eq_mul_dmdDataMatrix A (windowedSnapshots x t w) fun s ↦ ?_
    have h1 : windowedSnapshots x t w ⟨s.1 + 1, by omega⟩ =
        x ⟨(t - (w - 1) + s.1) + 1, by omega⟩ := by
      rw [windowedSnapshots_apply x htw htm]
      congr 1
    have h2 : windowedSnapshots x t w (Fin.castLE (Nat.sub_le w 1) s) =
        x ⟨t - (w - 1) + s.1, by omega⟩ := by
      rw [windowedSnapshots_apply x htw htm]
      congr 1
    rw [h1, h2]
    exact hx (t - (w - 1) + s.1) (Nat.le_add_right _ _) (by omega)
  have hcons : ∀ v : Fin (w - 1) → ℝ, Xw *ᵥ v = 0 → Xw' *ᵥ v = 0 := fun v hv ↦ by
    rw [hshift, ← Matrix.mulVec_mulVec, hv, Matrix.mulVec_zero]
  have hrec := (dmdExactOperator_mul_eq_shift_of_linearConsistent hcons).trans hshift
  refine Matrix.toLin'.injective (LinearMap.ext fun b ↦ ?_)
  obtain ⟨v, hv⟩ := hsurj b
  rw [windowedDMDOp_def]
  simpa only [Matrix.toLin'_apply, ← hv, Matrix.mulVec_mulVec] using
    congrArg (· *ᵥ v) hrec

/-- Exact subspace recovery for `windowedTDMDOp` on linear trajectories `dmdStateIter A x₀`. -/
theorem windowedTDMDOp_mul_dmdStateIter {n m r : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (x₀ : Fin n → ℝ) {t w : ℕ} (htw : w - 1 ≤ t) (htm : t < m)
    (Q : Matrix (Fin (w - 1)) (Fin r) ℝ) :
    let x : Fin m → Fin n → ℝ := fun k ↦ dmdStateIter A x₀ k.1
    windowedTDMDOp x t w Q * (dmdDataMatrix (windowedSnapshots x t w) * Q) =
      A * (dmdDataMatrix (windowedSnapshots x t w) * Q) := by
  intro x
  let Xw := dmdDataMatrix (windowedSnapshots x t w)
  let Xw' := dmdShiftMatrix (windowedSnapshots x t w)
  have hshift : Xw' = A * Xw := by
    refine dmdShiftMatrix_eq_mul_dmdDataMatrix A (windowedSnapshots x t w) fun s ↦ ?_
    rw [windowedSnapshots_dmdStateIter A x₀ htw htm ⟨s.1 + 1, by omega⟩,
      windowedSnapshots_dmdStateIter A x₀ htw htm (Fin.castLE (Nat.sub_le w 1) s),
      Fin.val_castLE, dmdStateIter_succ]
  have hshiftQ : Xw' * Q = A * (Xw * Q) := by rw [hshift, Matrix.mul_assoc]
  have hcons : ∀ v : Fin r → ℝ, (Xw * Q) *ᵥ v = 0 → (Xw' * Q) *ᵥ v = 0 := fun v hv ↦ by
    rw [hshiftQ, ← Matrix.mulVec_mulVec, hv, Matrix.mulVec_zero]
  rw [windowedTDMDOp_def, tdmdOperator_mul_eq_of_linearConsistent hcons, hshiftQ]

/-- Exponential forgetting weight `ρ ^ (q - 1 - j)` on snapshot column `j : Fin q`. -/
def onlineWeight (ρ : ℝ) (q : ℕ) (j : Fin q) : ℝ :=
  ρ ^ (q - 1 - j.1)

/-- Definitional expansion of `Papers.arxiv_2301_05504.onlineWeight`. -/
theorem onlineWeight_def (ρ : ℝ) (q : ℕ) (j : Fin q) :
    onlineWeight ρ q j = ρ ^ (q - 1 - j.1) := rfl

/-- Coordinate evaluation of `Papers.arxiv_2301_05504.onlineWeight`. -/
@[simp, grind =]
theorem onlineWeight_apply (ρ : ℝ) (q : ℕ) (j : Fin q) :
    onlineWeight ρ q j = ρ ^ (q - 1 - j.1) := rfl

/-- The most recent snapshot (`j = q - 1`) receives weight `1`. -/
theorem onlineWeight_last (ρ : ℝ) {q : ℕ} (hq : 0 < q) :
    onlineWeight ρ q ⟨q - 1, Nat.sub_lt hq Nat.one_pos⟩ = 1 := by
  simp

/-- Nonnegativity of `onlineWeight` for `0 ≤ ρ`. -/
theorem onlineWeight_nonneg {ρ : ℝ} (hρ : 0 ≤ ρ) (q : ℕ) (j : Fin q) :
    0 ≤ onlineWeight ρ q j :=
  pow_nonneg hρ _

/-- Strict positivity of `onlineWeight` for `0 < ρ`. -/
theorem onlineWeight_pos {ρ : ℝ} (hρ : 0 < ρ) (q : ℕ) (j : Fin q) :
    0 < onlineWeight ρ q j :=
  pow_pos hρ _

/-- Diagonal matrix of square-root forgetting weights `√(ρ ^ (q - 1 - j))`. -/
noncomputable def onlineSqrtWeightDiag (ρ : ℝ) (q : ℕ) : Matrix (Fin q) (Fin q) ℝ :=
  Matrix.diagonal fun j ↦ Real.sqrt (onlineWeight ρ q j)

/-- Definitional expansion of `Papers.arxiv_2301_05504.onlineSqrtWeightDiag`. -/
theorem onlineSqrtWeightDiag_def (ρ : ℝ) (q : ℕ) :
    onlineSqrtWeightDiag ρ q = Matrix.diagonal fun j ↦ Real.sqrt (onlineWeight ρ q j) := rfl

/-- Squaring `onlineSqrtWeightDiag ρ q` recovers `Matrix.diagonal (onlineWeight ρ q)` when
`0 ≤ ρ`. -/
theorem onlineSqrtWeightDiag_sq {ρ : ℝ} (hρ : 0 ≤ ρ) (q : ℕ) :
    onlineSqrtWeightDiag ρ q * onlineSqrtWeightDiag ρ q =
      Matrix.diagonal (onlineWeight ρ q) := by
  rw [onlineSqrtWeightDiag_def, Matrix.diagonal_mul_diagonal]
  congr 1
  ext j
  exact Real.mul_self_sqrt (onlineWeight_nonneg hρ q j)

/-- Batch exponentially weighted Online DMD operator `dmdExactOperator (X * W) (X' * W)`. -/
noncomputable def onlineDMDWeightedOp {n q : ℕ} (X X' : Matrix (Fin n) (Fin q) ℝ) (ρ : ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  dmdExactOperator (X * onlineSqrtWeightDiag ρ q) (X' * onlineSqrtWeightDiag ρ q)

/-- Definitional expansion of `Papers.arxiv_2301_05504.onlineDMDWeightedOp`. -/
theorem onlineDMDWeightedOp_def {n q : ℕ} (X X' : Matrix (Fin n) (Fin q) ℝ) (ρ : ℝ) :
    onlineDMDWeightedOp X X' ρ =
      dmdExactOperator (X * onlineSqrtWeightDiag ρ q) (X' * onlineSqrtWeightDiag ρ q) := rfl

/-- Weighted Frobenius residual identity connecting column-weighted Frobenius norm to the
exponentially weighted sum of squared column errors. -/
theorem frobenius_norm_sq_mul_onlineSqrtWeightDiag {n q : ℕ}
    (X X' : Matrix (Fin n) (Fin q) ℝ) (A : Matrix (Fin n) (Fin n) ℝ)
    {ρ : ℝ} (hρ : 0 ≤ ρ) :
    ‖X' * onlineSqrtWeightDiag ρ q - A * (X * onlineSqrtWeightDiag ρ q)‖ ^ 2 =
      ∑ j : Fin q, onlineWeight ρ q j *
        ‖WithLp.toLp 2 (fun i ↦ X' i j) -
          A.toEuclideanLin (WithLp.toLp 2 (fun i ↦ X i j))‖ ^ 2 := by
  rw [frobenius_norm_sq_sub_mul_eq_sum_col]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  set w : ℝ := Real.sqrt (onlineWeight ρ q j)
  have hcol : WithLp.toLp 2 (fun i ↦ (X' * onlineSqrtWeightDiag ρ q) i j) -
      A.toEuclideanLin (WithLp.toLp 2 (fun i ↦ (X * onlineSqrtWeightDiag ρ q) i j)) =
      w • (WithLp.toLp 2 (fun i ↦ X' i j) -
        A.toEuclideanLin (WithLp.toLp 2 (fun i ↦ X i j))) := by
    have hX' : WithLp.toLp 2 (fun i ↦ (X' * onlineSqrtWeightDiag ρ q) i j) =
        w • WithLp.toLp 2 (fun i ↦ X' i j) := by
      ext i
      simp [onlineSqrtWeightDiag_def, w, mul_comm]
    have hX : WithLp.toLp 2 (fun i ↦ (X * onlineSqrtWeightDiag ρ q) i j) =
        w • WithLp.toLp 2 (fun i ↦ X i j) := by
      ext i
      simp [onlineSqrtWeightDiag_def, w, mul_comm]
    rw [hX', hX, LinearMap.map_smul, ← smul_sub]
  rw [hcol, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs,
    Real.sq_sqrt (onlineWeight_nonneg hρ q j)]

/-- **Exponentially weighted Frobenius optimality of Online DMD**: `onlineDMDWeightedOp X X' ρ`
globally minimizes `A ↦ ∑ j, ρ ^ (q - 1 - j) * ‖X'_j - A X_j‖_2^2`. -/
theorem sum_weighted_sq_sub_onlineDMD_le {n q : ℕ}
    (X X' : Matrix (Fin n) (Fin q) ℝ) (A : Matrix (Fin n) (Fin n) ℝ)
    {ρ : ℝ} (hρ : 0 ≤ ρ) :
    ∑ j : Fin q, onlineWeight ρ q j *
        ‖WithLp.toLp 2 (fun i ↦ X' i j) -
          (onlineDMDWeightedOp X X' ρ).toEuclideanLin (WithLp.toLp 2 (fun i ↦ X i j))‖ ^ 2 ≤
      ∑ j : Fin q, onlineWeight ρ q j *
        ‖WithLp.toLp 2 (fun i ↦ X' i j) -
          A.toEuclideanLin (WithLp.toLp 2 (fun i ↦ X i j))‖ ^ 2 := by
  rw [← frobenius_norm_sq_mul_onlineSqrtWeightDiag X X' (onlineDMDWeightedOp X X' ρ) hρ,
    ← frobenius_norm_sq_mul_onlineSqrtWeightDiag X X' A hρ, onlineDMDWeightedOp_def]
  exact frobenius_norm_sq_dmdExactOperator_le
    (X * onlineSqrtWeightDiag ρ q) (X' * onlineSqrtWeightDiag ρ q) A

/-- Sherman–Morrison rank-1 inverse covariance step
`ρ⁻¹ • (P - (ρ + x ⬝ᵥ (P *ᵥ x))⁻¹ • vecMulVec (P *ᵥ x) (x ᵥ* P))`. -/
noncomputable def onlineDMDInvCovStep {n : ℕ} (ρ : ℝ) (P : Matrix (Fin n) (Fin n) ℝ)
    (x : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  ρ⁻¹ • (P - (ρ + x ⬝ᵥ (P *ᵥ x))⁻¹ • Matrix.vecMulVec (P *ᵥ x) (x ᵥ* P))

/-- Definitional expansion of `Papers.arxiv_2301_05504.onlineDMDInvCovStep`. -/
theorem onlineDMDInvCovStep_def {n : ℕ} (ρ : ℝ) (P : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) :
    onlineDMDInvCovStep ρ P x =
      ρ⁻¹ • (P - (ρ + x ⬝ᵥ (P *ᵥ x))⁻¹ • Matrix.vecMulVec (P *ᵥ x) (x ᵥ* P)) := rfl

/-- When `P` is Hermitian (`Pᴴ = P`, i.e., `Pᵀ = P`), `x ᵥ* P = P *ᵥ x` in
`onlineDMDInvCovStep`. -/
theorem onlineDMDInvCovStep_symm {n : ℕ} (ρ : ℝ) {P : Matrix (Fin n) (Fin n) ℝ}
    (hP : P.IsHermitian) (x : Fin n → ℝ) :
    onlineDMDInvCovStep ρ P x =
      ρ⁻¹ • (P - (ρ + x ⬝ᵥ (P *ᵥ x))⁻¹ • Matrix.vecMulVec (P *ᵥ x) (P *ᵥ x)) := by
  have hvec : x ᵥ* P = P *ᵥ x := by
    rw [← Matrix.mulVec_transpose,
      show Pᵀ = P from by simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using hP.eq]
  rw [onlineDMDInvCovStep_def, hvec]

private lemma inv_smul_matrix_of_ne_zero {n : ℕ} {c : ℝ} (hc : c ≠ 0)
    (A : Matrix (Fin n) (Fin n) ℝ) : (c • A)⁻¹ = c⁻¹ • A⁻¹ := by
  by_cases hA : IsUnit A
  · let _ := invertibleOfNonzero hc
    simpa [invOf_eq_inv] using Matrix.inv_smul A c ((Matrix.isUnit_iff_isUnit_det A).mp hA)
  · have hcA : ¬ IsUnit (c • A).det := by
      rw [Matrix.det_smul, isUnit_iff_ne_zero, mul_ne_zero_iff]
      intro ⟨_, hAdet⟩
      exact hA ((Matrix.isUnit_iff_isUnit_det A).mpr (isUnit_iff_ne_zero.mpr hAdet))
    rw [Matrix.nonsing_inv_apply_not_isUnit (c • A) hcA,
      Matrix.nonsing_inv_apply_not_isUnit A (fun h ↦ hA ((Matrix.isUnit_iff_isUnit_det A).mpr h)),
      smul_zero]

private lemma onlineDMD_denom_ne_zero {n : ℕ} {ρ : ℝ} {G : Matrix (Fin n) (Fin n) ℝ}
    (hρ : 0 < ρ) (x : Fin n → ℝ) (hd : ρ + x ⬝ᵥ (G⁻¹ *ᵥ x) ≠ 0) :
    1 + ρ⁻¹ * (x ⬝ᵥ (G⁻¹ *ᵥ x)) ≠ 0 := by
  have heq : 1 + ρ⁻¹ * (x ⬝ᵥ (G⁻¹ *ᵥ x)) = (ρ + x ⬝ᵥ (G⁻¹ *ᵥ x)) / ρ := by
    field_simp [hρ.ne']
  rw [heq]
  exact div_ne_zero hd hρ.ne'

/-- Invertibility of the forgetting rank-1 covariance update `ρ • G + vecMulVec x x`. -/
theorem onlineDMDInvCovStep_isUnit {n : ℕ} {ρ : ℝ} {G : Matrix (Fin n) (Fin n) ℝ}
    (hG : IsUnit G) (hρ : 0 < ρ) (x : Fin n → ℝ) (hd : ρ + x ⬝ᵥ (G⁻¹ *ᵥ x) ≠ 0) :
    IsUnit (ρ • G + Matrix.vecMulVec x x) := by
  have hfac : ρ • G + Matrix.vecMulVec x x =
      (ρ • (1 : Matrix (Fin n) (Fin n) ℝ)) * (G + ρ⁻¹ • Matrix.vecMulVec x x) := by
    rw [Matrix.mul_add, Matrix.smul_mul, Matrix.one_mul, Matrix.smul_mul, Matrix.one_mul,
      smul_smul, mul_inv_cancel₀ hρ.ne', one_smul]
  have hρU : IsUnit (ρ • (1 : Matrix (Fin n) (Fin n) ℝ)) :=
    ⟨⟨ρ • 1, ρ⁻¹ • 1, by simp [smul_smul, hρ.ne'], by simp [smul_smul, hρ.ne']⟩, rfl⟩
  rw [hfac]
  exact hρU.mul
    ((Matrix.sherman_morrison_isUnit_add_smul_iff hG ρ⁻¹ x x).mpr
      (onlineDMD_denom_ne_zero hρ x hd))

/-- **Sherman–Morrison inverse formula for the Online DMD covariance update**:
`(ρ • G + vecMulVec x x)⁻¹ = onlineDMDInvCovStep ρ G⁻¹ x`. -/
theorem onlineDMDInvCovStep_eq_inv {n : ℕ} {ρ : ℝ} {G : Matrix (Fin n) (Fin n) ℝ}
    (hG : IsUnit G) (hρ : 0 < ρ) (x : Fin n → ℝ) (hd : ρ + x ⬝ᵥ (G⁻¹ *ᵥ x) ≠ 0) :
    (ρ • G + Matrix.vecMulVec x x)⁻¹ = onlineDMDInvCovStep ρ G⁻¹ x := by
  have hfac : ρ • G + Matrix.vecMulVec x x = ρ • (G + ρ⁻¹ • Matrix.vecMulVec x x) := by
    rw [smul_add, smul_smul, mul_inv_cancel₀ hρ.ne', one_smul]
  have hd' := onlineDMD_denom_ne_zero hρ x hd
  rw [hfac, inv_smul_matrix_of_ne_zero hρ.ne',
    Matrix.sherman_morrison_inv_add_smul_vecMulVec hG ρ⁻¹ hd', onlineDMDInvCovStep_def]
  congr 2
  field_simp [hρ.ne', hd]

/-- **Online DMD covariance-inverse identity**:
`(ρ • G + vecMulVec x x) * onlineDMDInvCovStep ρ G⁻¹ x = 1`. -/
theorem onlineDMDInvCovStep_mul_eq_one {n : ℕ} {ρ : ℝ} {G : Matrix (Fin n) (Fin n) ℝ}
    (hG : IsUnit G) (hρ : 0 < ρ) (x : Fin n → ℝ) (hd : ρ + x ⬝ᵥ (G⁻¹ *ᵥ x) ≠ 0) :
    (ρ • G + Matrix.vecMulVec x x) * onlineDMDInvCovStep ρ G⁻¹ x = 1 := by
  rw [← onlineDMDInvCovStep_eq_inv hG hρ x hd]
  exact Matrix.mul_nonsing_inv _
    ((Matrix.isUnit_iff_isUnit_det _).mp (onlineDMDInvCovStep_isUnit hG hρ x hd))

/-- When `0 < ρ` and `G.PosDef`, the Sherman–Morrison capacitance scalar `ρ + x ⬝ᵥ (G⁻¹ *ᵥ x)` is
strictly positive. -/
theorem onlineDMDInvCovStep_pos_denom_of_posDef {n : ℕ} {ρ : ℝ} {G : Matrix (Fin n) (Fin n) ℝ}
    (hρ : 0 < ρ) (hG : G.PosDef) (x : Fin n → ℝ) :
    0 < ρ + x ⬝ᵥ (G⁻¹ *ᵥ x) := by
  have hquad : 0 ≤ x ⬝ᵥ (G⁻¹ *ᵥ x) := by
    simpa only [star_trivial] using hG.inv.posSemidef.dotProduct_mulVec_nonneg x
  linarith

/-- Recursive rank-1 Online DMD operator update
`A + (ρ + x ⬝ᵥ (P *ᵥ x))⁻¹ • vecMulVec (x' - A *ᵥ x) (P *ᵥ x)`. -/
noncomputable def onlineDMDOpStep {n : ℕ} (ρ : ℝ) (A P : Matrix (Fin n) (Fin n) ℝ)
    (x x' : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  A + (ρ + x ⬝ᵥ (P *ᵥ x))⁻¹ • Matrix.vecMulVec (x' - A *ᵥ x) (P *ᵥ x)

/-- Definitional expansion of `Papers.arxiv_2301_05504.onlineDMDOpStep`. -/
theorem onlineDMDOpStep_def {n : ℕ} (ρ : ℝ) (A P : Matrix (Fin n) (Fin n) ℝ)
    (x x' : Fin n → ℝ) :
    onlineDMDOpStep ρ A P x x' =
      A + (ρ + x ⬝ᵥ (P *ᵥ x))⁻¹ • Matrix.vecMulVec (x' - A *ᵥ x) (P *ᵥ x) := rfl

/-- General (possibly nonsymmetric) recursive Online DMD operator identity: when `A = B * G⁻¹`,
`0 < ρ`, and `ρ + x ⬝ᵥ (G⁻¹ *ᵥ x) ≠ 0`, `(ρ • B + vecMulVec x' x) * (ρ • G + vecMulVec x x)⁻¹`
equals `A + (ρ + x ⬝ᵥ (G⁻¹ *ᵥ x))⁻¹ • vecMulVec (x' - A *ᵥ x) (x ᵥ* G⁻¹)`. -/
theorem onlineDMDOpStep_general_eq {n : ℕ} {ρ : ℝ} {A B G : Matrix (Fin n) (Fin n) ℝ}
    (hG : IsUnit G) (hρ : 0 < ρ) (hA : A = B * G⁻¹) (x x' : Fin n → ℝ)
    (hd : ρ + x ⬝ᵥ (G⁻¹ *ᵥ x) ≠ 0) :
    (ρ • B + Matrix.vecMulVec x' x) * (ρ • G + Matrix.vecMulVec x x)⁻¹ =
      A + (ρ + x ⬝ᵥ (G⁻¹ *ᵥ x))⁻¹ • Matrix.vecMulVec (x' - A *ᵥ x) (x ᵥ* G⁻¹) := by
  set P : Matrix (Fin n) (Fin n) ℝ := G⁻¹
  set s : ℝ := x ⬝ᵥ (P *ᵥ x)
  set γ : ℝ := (ρ + s)⁻¹
  rw [onlineDMDInvCovStep_eq_inv hG hρ x hd, onlineDMDInvCovStep_def]
  change (ρ • B + Matrix.vecMulVec x' x) *
      (ρ⁻¹ • (P - γ • Matrix.vecMulVec (P *ᵥ x) (x ᵥ* P))) =
    A + γ • Matrix.vecMulVec (x' - A *ᵥ x) (x ᵥ* P)
  have h1 : (ρ • B) * (ρ⁻¹ • (P - γ • Matrix.vecMulVec (P *ᵥ x) (x ᵥ* P))) =
      A - γ • Matrix.vecMulVec (A *ᵥ x) (x ᵥ* P) := by
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hρ.ne', one_smul,
      Matrix.mul_sub, Matrix.mul_smul, ← hA]
    congr 1
    rw [Matrix.mul_vecMulVec, Matrix.mulVec_mulVec, ← hA]
  have h2 : Matrix.vecMulVec x' x * (ρ⁻¹ • (P - γ • Matrix.vecMulVec (P *ᵥ x) (x ᵥ* P))) =
      γ • Matrix.vecMulVec x' (x ᵥ* P) := by
    rw [Matrix.mul_smul, Matrix.mul_sub, Matrix.mul_smul, Matrix.vecMulVec_mul,
      Matrix.vecMulVec_mul_vecMulVec]
    have hcoeff : ρ⁻¹ * (1 - γ * s) = γ := by
      dsimp [γ]
      field_simp [hρ.ne', hd]
      ring
    ext i j
    simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.vecMulVec_apply, Pi.smul_apply,
      smul_eq_mul]
    calc ρ⁻¹ * (x' i * (x ᵥ* P) j - γ * (x' i * (s * (x ᵥ* P) j)))
        = (ρ⁻¹ * (1 - γ * s)) * (x' i * (x ᵥ* P) j) := by ring
      _ = γ * (x' i * (x ᵥ* P) j) := by rw [hcoeff]
  rw [Matrix.add_mul, h1, h2]
  ext i j
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.vecMulVec_apply,
    Pi.sub_apply, smul_eq_mul]
  ring

/-- **Exact Online DMD recursive operator update** for symmetric invertible `G`: when `A = B * G⁻¹`,
`G.IsHermitian`, `0 < ρ`, and `ρ + x ⬝ᵥ (G⁻¹ *ᵥ x) ≠ 0`,
`(ρ • B + vecMulVec x' x) * (ρ • G + vecMulVec x x)⁻¹ = onlineDMDOpStep ρ A G⁻¹ x x'`. -/
theorem onlineDMDOpStep_eq_of_isHermitian {n : ℕ} {ρ : ℝ} {A B G : Matrix (Fin n) (Fin n) ℝ}
    (hG : IsUnit G) (hGH : G.IsHermitian) (hρ : 0 < ρ) (hA : A = B * G⁻¹) (x x' : Fin n → ℝ)
    (hd : ρ + x ⬝ᵥ (G⁻¹ *ᵥ x) ≠ 0) :
    (ρ • B + Matrix.vecMulVec x' x) * (ρ • G + Matrix.vecMulVec x x)⁻¹ =
      onlineDMDOpStep ρ A G⁻¹ x x' := by
  have hP : G⁻¹.IsHermitian := hGH.inv
  have hvec : x ᵥ* G⁻¹ = G⁻¹ *ᵥ x := by
    rw [← Matrix.mulVec_transpose,
      show G⁻¹ᵀ = G⁻¹ from by
        simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using hP.eq]
  rw [onlineDMDOpStep_general_eq hG hρ hA x x' hd, hvec, onlineDMDOpStep_def]

/-- **Hypothesis-free positive-definite Online DMD recursive operator update**: when `0 < ρ`,
`G.PosDef`, and `A = B * G⁻¹`, the denominator `ρ + x ⬝ᵥ (G⁻¹ *ᵥ x)` is strictly positive and
`(ρ • B + vecMulVec x' x) * (ρ • G + vecMulVec x x)⁻¹ = onlineDMDOpStep ρ A G⁻¹ x x'`. -/
theorem onlineDMDOpStep_eq_of_posDef {n : ℕ} {ρ : ℝ} {A B G : Matrix (Fin n) (Fin n) ℝ}
    (hρ : 0 < ρ) (hG : G.PosDef) (hA : A = B * G⁻¹) (x x' : Fin n → ℝ) :
    (ρ • B + Matrix.vecMulVec x' x) * (ρ • G + Matrix.vecMulVec x x)⁻¹ =
      onlineDMDOpStep ρ A G⁻¹ x x' :=
  onlineDMDOpStep_eq_of_isHermitian hG.isUnit hG.isHermitian hρ hA x x'
    (onlineDMDInvCovStep_pos_denom_of_posDef hρ hG x).ne'

end WindowedAndOnlineDMD

/-! ### 3. Cumulative SVD variance ratio -/

section SVDVariance

/-- Cumulative SVD variance ratio `(∑_{j < r} σ_j(A)^2) / ‖A‖_F^2` retained by the leading `r`
singular values of `A`. -/
noncomputable def svdCumVarianceRatio {n q : ℕ} (A : Matrix (Fin n) (Fin q) ℝ) (r : ℕ) : ℝ :=
  (∑ j ∈ Finset.univ.filter (fun j : Fin (min q n) ↦ (j : ℕ) < r),
    ((Matrix.toEuclideanLin A).singularValues j) ^ 2) / ‖A‖ ^ 2

/-- Definitional expansion of `Papers.arxiv_2301_05504.svdCumVarianceRatio`. -/
theorem svdCumVarianceRatio_def {n q : ℕ} (A : Matrix (Fin n) (Fin q) ℝ) (r : ℕ) :
    svdCumVarianceRatio A r =
      (∑ j ∈ Finset.univ.filter (fun j : Fin (min q n) ↦ (j : ℕ) < r),
        ((Matrix.toEuclideanLin A).singularValues j) ^ 2) / ‖A‖ ^ 2 := rfl

/-- Total squared singular values of `A` equal its squared Frobenius norm `‖A‖ ^ 2`. -/
theorem sum_sq_singularValues_eq_frobenius_sq {n q : ℕ} (A : Matrix (Fin n) (Fin q) ℝ) :
    ∑ j : Fin (min q n), ((Matrix.toEuclideanLin A).singularValues j) ^ 2 = ‖A‖ ^ 2 := by
  have h0 := Matrix.frobenius_norm_sub_truncatedSVD_sq A 0
  simp only [Matrix.truncatedSVD_zero, sub_zero, Nat.zero_le, Finset.filter_true] at h0
  rw [h0, ← Finset.filter_true (s := (Finset.univ : Finset (Fin (min q n)))),
    ← sum_singularValues_sq_filter_eq A (fun _ ↦ True), Finset.filter_true]

/-- Nonnegativity of `Papers.arxiv_2301_05504.svdCumVarianceRatio`. -/
theorem svdCumVarianceRatio_nonneg {n q : ℕ} (A : Matrix (Fin n) (Fin q) ℝ) (r : ℕ) :
    0 ≤ svdCumVarianceRatio A r := by
  rw [svdCumVarianceRatio_def]
  exact div_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (sq_nonneg _)

/-- Upper bound `svdCumVarianceRatio A r ≤ 1`. -/
theorem svdCumVarianceRatio_le_one {n q : ℕ} (A : Matrix (Fin n) (Fin q) ℝ) (r : ℕ) :
    svdCumVarianceRatio A r ≤ 1 := by
  rw [svdCumVarianceRatio_def]
  refine div_le_one_of_le₀ ?_ (sq_nonneg _)
  rw [← sum_sq_singularValues_eq_frobenius_sq A]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ ↦ sq_nonneg _

/-- Monotonicity of `Papers.arxiv_2301_05504.svdCumVarianceRatio` in the truncation rank `r`. -/
theorem svdCumVarianceRatio_mono {n q : ℕ} (A : Matrix (Fin n) (Fin q) ℝ) {r₁ r₂ : ℕ}
    (hr : r₁ ≤ r₂) :
    svdCumVarianceRatio A r₁ ≤ svdCumVarianceRatio A r₂ := by
  rw [svdCumVarianceRatio_def, svdCumVarianceRatio_def]
  refine div_le_div_of_nonneg_right ?_ (sq_nonneg _)
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ ↦ sq_nonneg _
  intro j hj
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
  exact lt_of_lt_of_le hj hr

/-- **Residual Frobenius variance identity**: for `A ≠ 0`,
`1 - svdCumVarianceRatio A r = ‖A - A.truncatedSVD r‖ ^ 2 / ‖A‖ ^ 2`. -/
theorem one_sub_svdCumVarianceRatio_eq_frobenius {n q : ℕ} {A : Matrix (Fin n) (Fin q) ℝ}
    (hA : A ≠ 0) (r : ℕ) :
    1 - svdCumVarianceRatio A r = ‖A - A.truncatedSVD r‖ ^ 2 / ‖A‖ ^ 2 := by
  have hnorm : ‖A‖ ≠ 0 := norm_ne_zero_iff.mpr hA
  have hpos : 0 < ‖A‖ ^ 2 := sq_pos_of_ne_zero hnorm
  have hsplit :
      (∑ j ∈ Finset.univ.filter (fun j : Fin (min q n) ↦ (j : ℕ) < r),
          ((Matrix.toEuclideanLin A).singularValues j) ^ 2) +
        ‖A - A.truncatedSVD r‖ ^ 2 = ‖A‖ ^ 2 := by
    have hsum := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin (min q n)))
      (fun j ↦ (j : ℕ) < r) (fun j ↦ ((Matrix.toEuclideanLin A).singularValues j) ^ 2)
    have htail :
        ∑ j ∈ Finset.univ.filter (fun j : Fin (min q n) ↦ ¬ (j : ℕ) < r),
          ((Matrix.toEuclideanLin A).singularValues j) ^ 2 = ‖A - A.truncatedSVD r‖ ^ 2 := by
      rw [Matrix.frobenius_norm_sub_truncatedSVD_sq A r,
        sum_singularValues_sq_filter_eq A (fun k ↦ r ≤ k)]
      refine Finset.sum_congr ?_ fun _ _ ↦ rfl
      ext j
      simp [not_lt]
    rw [htail, sum_sq_singularValues_eq_frobenius_sq] at hsum
    exact hsum
  rw [svdCumVarianceRatio_def, one_sub_div hpos.ne', eq_div_iff hpos.ne',
    div_mul_cancel₀ _ hpos.ne']
  linarith

/-- If `A ≠ 0` and `A.rank ≤ r`, then `svdCumVarianceRatio A r = 1`. -/
theorem svdCumVarianceRatio_eq_one_of_rank_le {n q : ℕ} {A : Matrix (Fin n) (Fin q) ℝ}
    (hA : A ≠ 0) {r : ℕ} (hAr : A.rank ≤ r) :
    svdCumVarianceRatio A r = 1 := by
  have hzero : ‖A - A.truncatedSVD r‖ ^ 2 = 0 := by
    rw [Matrix.frobenius_norm_sub_truncatedSVD_sq A r,
      sum_singularValues_sq_filter_eq A (fun k ↦ r ≤ k)]
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    have hrj : A.rank ≤ (j : ℕ) := hAr.trans (Finset.mem_filter.mp hj).2
    have hsing : (Matrix.toEuclideanLin A).singularValues j = 0 := by
      rw [LinearMap.singularValues_eq_zero_iff_le_finrank_range,
        ← Matrix.rank_eq_finrank_range_toEuclideanLin]
      exact hrj
    rw [hsing, zero_pow two_ne_zero]
  have hsub := one_sub_svdCumVarianceRatio_eq_frobenius hA r
  rw [hzero, zero_div] at hsub
  linarith

end SVDVariance

/-! ### 4. Non-degenerate `Fin 2` (`d = 2`) pipeline witness -/

section Witness

private lemma witness_rot_step {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (x₀ : Fin n → ℝ) :
    ∀ k : ℕ, dmdStateIter A x₀ (k + 1) = A *ᵥ dmdStateIter A x₀ k :=
  dmdStateIter_succ A x₀

private lemma witness_Q_orthonormal :
    let Q : Matrix (Fin 2) (Fin 1) ℝ :=
      Matrix.of fun i _ ↦ if i = 0 then (3 : ℝ) / 5 else 4 / 5
    Qᵀ * Q = 1 := by
  intro Q
  ext i j
  fin_cases i; fin_cases j
  simp [Q, Matrix.mul_apply, Fin.sum_univ_two]
  norm_num

private lemma witness_perm_unitary :
    let P : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = j then 0 else 1
    P ∈ Matrix.unitaryGroup (Fin 2) ℝ := by
  intro P
  rw [Matrix.mem_unitaryGroup_iff]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [P, Matrix.mul_apply, Fin.sum_univ_two]

private def witnessRotA : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i = 0 then (if j = 0 then 0 else -2) else (if j = 0 then 2 else 0)

private lemma witness_rot_traj_eval :
    let x := dmdStateIter witnessRotA ![1, 0]
    x 0 = ![1, 0] ∧ x 1 = ![0, 2] ∧ x 2 = ![-4, 0] ∧ x 3 = ![0, -8] := by
  intro x
  have h0 : x 0 = ![1, 0] := dmdStateIter_zero witnessRotA ![1, 0]
  have h1 : x 1 = ![0, 2] := by
    rw [show x 1 = witnessRotA *ᵥ x 0 from dmdStateIter_succ witnessRotA ![1, 0] 0, h0]
    ext i; fin_cases i <;> simp [witnessRotA, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have h2 : x 2 = ![-4, 0] := by
    rw [show x 2 = witnessRotA *ᵥ x 1 from dmdStateIter_succ witnessRotA ![1, 0] 1, h1]
    ext i; fin_cases i
    · simp [witnessRotA, Matrix.mulVec, dotProduct]; norm_num
    · simp [witnessRotA, Matrix.mulVec, dotProduct]
  have h3 : x 3 = ![0, -8] := by
    rw [show x 3 = witnessRotA *ᵥ x 2 from dmdStateIter_succ witnessRotA ![1, 0] 2, h2]
    ext i; fin_cases i
    · simp [witnessRotA, Matrix.mulVec, dotProduct]
    · simp [witnessRotA, Matrix.mulVec, dotProduct]; norm_num
  exact ⟨h0, h1, h2, h3⟩

private lemma witness_windowed_det_eight (Xw : Matrix (Fin 2) (Fin 2) ℝ)
    (xFin4 : Fin 4 → Fin 2 → ℝ) (hx : xFin4 = fun k ↦ dmdStateIter witnessRotA ![1, 0] k.1)
    (hXw : Xw = dmdDataMatrix (windowedSnapshots xFin4 3 3)) : Xw.det = 8 := by
  subst hXw; subst hx
  have hx1 := witness_rot_traj_eval.2.1
  have hx2 := witness_rot_traj_eval.2.2.1
  let M := dmdDataMatrix
    (windowedSnapshots (fun k : Fin 4 ↦ dmdStateIter witnessRotA ![1, 0] k.1) 3 3)
  have h00 : M 0 0 = 0 := by
    dsimp only [M]; rw [dmdDataMatrix_apply, windowedSnapshots_apply _ (by omega) (by omega)]
    exact congrFun hx1 0
  have h01 : M 0 1 = -4 := by
    dsimp only [M]; rw [dmdDataMatrix_apply, windowedSnapshots_apply _ (by omega) (by omega)]
    exact congrFun hx2 0
  have h10 : M 1 0 = 2 := by
    dsimp only [M]; rw [dmdDataMatrix_apply, windowedSnapshots_apply _ (by omega) (by omega)]
    exact congrFun hx1 1
  have h11 : M 1 1 = 0 := by
    dsimp only [M]; rw [dmdDataMatrix_apply, windowedSnapshots_apply _ (by omega) (by omega)]
    exact congrFun hx2 1
  change M.det = 8
  rw [Matrix.det_fin_two, h00, h01, h10, h11]
  norm_num

private lemma witness_data_eq_diag (X : Matrix (Fin 2) (Fin 2) ℝ) (xFin3 : Fin 3 → Fin 2 → ℝ)
    (hx : xFin3 = fun k ↦ dmdStateIter witnessRotA ![1, 0] k.1) (hX : X = dmdDataMatrix xFin3) :
    X = Matrix.diagonal ![1, 2] := by
  subst hX; subst hx
  have hx0 := witness_rot_traj_eval.1
  have hx1 := witness_rot_traj_eval.2.1
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [dmdDataMatrix_apply, Fin.val_castLE, Matrix.diagonal_apply]
  · rw [hx0]; simp
  · rw [hx1]; simp
  · rw [hx0]; simp
  · rw [hx1]; simp

private lemma witness_online_step_part (A G0 B0 : Matrix (Fin 2) (Fin 2) ℝ) (y y' : Fin 2 → ℝ)
    (hA : A = witnessRotA) (hG0 : G0 = Matrix.diagonal ![1 / 2, 4])
    (hB0 : B0 = Matrix.of fun i j ↦
      if i = 0 then (if j = 0 then 0 else -8) else (if j = 0 then 1 else 0))
    (hy : y = ![1, 1]) (hy' : y' = ![0, 1]) :
    0 < (1 / 2 : ℝ) + y ⬝ᵥ (G0⁻¹ *ᵥ y) ∧
      ((1 / 2 : ℝ) • B0 + Matrix.vecMulVec y' y) * ((1 / 2 : ℝ) • G0 + Matrix.vecMulVec y y)⁻¹ =
        onlineDMDOpStep (1 / 2) A G0⁻¹ y y' ∧
      onlineDMDOpStep (1 / 2) A G0⁻¹ y y' ≠ A := by
  subst hA; subst hG0; subst hB0; subst hy; subst hy'
  have hG0pos : (Matrix.diagonal (![1 / 2, 4] : Fin 2 → ℝ)).PosDef :=
    Matrix.PosDef.diagonal fun i ↦ by fin_cases i <;> norm_num
  have hG0inv : (Matrix.diagonal (![1 / 2, 4] : Fin 2 → ℝ))⁻¹ = Matrix.diagonal ![2, 1 / 4] :=
    Matrix.inv_eq_right_inv <| by
      ext i j; fin_cases i <;> fin_cases j <;> simp
  have hB0G0 : witnessRotA =
      (Matrix.of fun i j ↦
        if i = 0 then (if j = 0 then (0 : ℝ) else -8) else (if j = 0 then 1 else 0)) *
        (Matrix.diagonal (![1 / 2, 4] : Fin 2 → ℝ))⁻¹ := by
    rw [hG0inv]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [witnessRotA, Matrix.mul_apply, Fin.sum_univ_two]
    norm_num
  have hdenom : 0 < (1 / 2 : ℝ) + ![1, 1] ⬝ᵥ
      ((Matrix.diagonal (![1 / 2, 4] : Fin 2 → ℝ))⁻¹ *ᵥ ![1, 1]) :=
    onlineDMDInvCovStep_pos_denom_of_posDef (by norm_num) hG0pos ![1, 1]
  have honline_step :=
    onlineDMDOpStep_eq_of_posDef (by norm_num : (0 : ℝ) < 1 / 2) hG0pos hB0G0 ![1, 1] ![0, 1]
  have honline_ne : onlineDMDOpStep (1 / 2) witnessRotA
      (Matrix.diagonal (![1 / 2, 4] : Fin 2 → ℝ))⁻¹ ![1, 1] ![0, 1] ≠ witnessRotA := by
    intro h
    have h00 := congrFun (congrFun h 0) 0
    simp only [onlineDMDOpStep_def, hG0inv, Matrix.add_apply, Matrix.smul_apply,
      Matrix.vecMulVec_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.diagonal_apply,
      witnessRotA, Matrix.of_apply, Pi.sub_apply, Fin.isValue, Matrix.cons_val_zero,
      Matrix.cons_val_one, smul_eq_mul] at h00
    norm_num at h00
  exact ⟨hdenom, honline_step, honline_ne⟩

private lemma witness_svd_variance_part (X : Matrix (Fin 2) (Fin 2) ℝ)
    (hX : X = Matrix.diagonal ![1, 2]) :
    svdCumVarianceRatio X 0 = 0 ∧ svdCumVarianceRatio X 1 = 4 / 5 ∧
      svdCumVarianceRatio X 2 = 1 := by
  subst hX
  let P : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = j then 0 else 1
  have hXsvd : Matrix.diagonal (![1, 2] : Fin 2 → ℝ) = P * Matrix.diagonal ![2, 1] * P := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [P, Matrix.mul_apply, Fin.sum_univ_two]
  have hsing : ∀ i : Fin 2,
      (Matrix.toEuclideanLin (Matrix.diagonal (![1, 2] : Fin 2 → ℝ))).singularValues i =
        ![2, 1] i := fun i ↦
    Matrix.singularValues_toEuclideanLin_of_unitary_mul_diagonal_mul_unitary
      (Matrix.diagonal (![1, 2] : Fin 2 → ℝ)) ![2, 1]
      (fun k ↦ by fin_cases k <;> norm_num)
      (fun a b hab ↦ by fin_cases a <;> fin_cases b <;> simp at hab ⊢)
      ⟨P, witness_perm_unitary⟩ ⟨P, witness_perm_unitary⟩ hXsvd i
  have hs0 :
      (Matrix.toEuclideanLin (Matrix.diagonal (![1, 2] : Fin 2 → ℝ))).singularValues 0 = 2 := by
    simpa using hsing 0
  have hs1 :
      (Matrix.toEuclideanLin (Matrix.diagonal (![1, 2] : Fin 2 → ℝ))).singularValues 1 = 1 := by
    simpa using hsing 1
  have hmin :
      ∑ j : Fin (min 2 2),
          ((Matrix.toEuclideanLin (Matrix.diagonal (![1, 2] : Fin 2 → ℝ))).singularValues j) ^ 2 =
        ∑ j : Fin 2,
          ((Matrix.toEuclideanLin (Matrix.diagonal (![1, 2] : Fin 2 → ℝ))).singularValues j) ^ 2 :=
    Finset.sum_bij (fun j _ ↦ Fin.cast (Nat.min_self 2) j)
      (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ Fin.cast_injective _ h)
      (fun j _ ↦ ⟨Fin.cast (Nat.min_self 2).symm j, Finset.mem_univ _, rfl⟩)
      (fun _ _ ↦ rfl)
  have hXnorm : ‖Matrix.diagonal (![1, 2] : Fin 2 → ℝ)‖ ^ 2 = 5 := by
    rw [← sum_sq_singularValues_eq_frobenius_sq (Matrix.diagonal (![1, 2] : Fin 2 → ℝ)), hmin,
      Fin.sum_univ_two]
    change ((Matrix.toEuclideanLin (Matrix.diagonal (![1, 2] : Fin 2 → ℝ))).singularValues 0) ^ 2 +
        ((Matrix.toEuclideanLin (Matrix.diagonal (![1, 2] : Fin 2 → ℝ))).singularValues 1) ^ 2 =
      5
    rw [hs0, hs1]
    norm_num
  have hvar0 : svdCumVarianceRatio (Matrix.diagonal (![1, 2] : Fin 2 → ℝ)) 0 = 0 := by
    have h0 : Finset.univ.filter (fun j : Fin (min 2 2) ↦ (j : ℕ) < 0) = ∅ :=
      Finset.filter_eq_empty_iff.mpr fun j _ ↦ Nat.not_lt_zero j.1
    rw [svdCumVarianceRatio_def, h0, Finset.sum_empty, zero_div]
  have hvar1 : svdCumVarianceRatio (Matrix.diagonal (![1, 2] : Fin 2 → ℝ)) 1 = 4 / 5 := by
    rw [svdCumVarianceRatio_def, hXnorm]
    have hfilt :
        (Finset.univ.filter (fun j : Fin (min 2 2) ↦ (j : ℕ) < 1)) = {⟨0, by decide⟩} := by
      ext j; fin_cases j <;> simp
    rw [hfilt, Finset.sum_singleton, show (⟨0, by decide⟩ : Fin (min 2 2)).1 = 0 from rfl, hs0]
    norm_num
  have hvar2 : svdCumVarianceRatio (Matrix.diagonal (![1, 2] : Fin 2 → ℝ)) 2 = 1 := by
    have hXne : (Matrix.diagonal (![1, 2] : Fin 2 → ℝ)) ≠ 0 := fun h ↦ by
      have h00 := congrFun (congrFun h 0) 0; simp at h00
    exact svdCumVarianceRatio_eq_one_of_rank_le hXne
      (by simpa using (Matrix.diagonal (![1, 2] : Fin 2 → ℝ)).rank_le_card_height)
  exact ⟨hvar0, hvar1, hvar2⟩

/-- **Non-degenerate `Fin 2` (`d = 2`) Hankel and iterative DMD witness**: on the non-diagonal
rotation-scaling system `A = [[0, -2], [2, 0]]` with `x₀ = ![1, 0]`, verifies Hankel-DMD (`d = 2`),
TDMD (`Q = [3/5, 4/5]ᵀ`), Windowed DMD/TDMD (`w = 3`), Online DMD (`ρ = 1/2`), and cumulative
SVD variance ratio (`0`, `4/5`, `1`). -/
theorem hankel_iterative_nondegenerate_fin_two_witness :
    let A : Matrix (Fin 2) (Fin 2) ℝ :=
      Matrix.of fun i j ↦ if i = 0 then (if j = 0 then 0 else -2) else (if j = 0 then 2 else 0)
    let x₀ : Fin 2 → ℝ := ![1, 0]
    let x : ℕ → Fin 2 → ℝ := dmdStateIter A x₀
    let xFin4 : Fin 4 → Fin 2 → ℝ := fun k ↦ x k.1
    let xFin3 : Fin 3 → Fin 2 → ℝ := fun k ↦ x k.1
    let X := dmdDataMatrix xFin3
    let X' := dmdShiftMatrix xFin3
    let hd1 : 1 ≤ 2 := by omega
    let hd0 : 0 < 2 := by omega
    let HX := hankelDataMatrix 4 hd1 x
    let HX' := hankelShiftMatrix 4 hd1 x
    let Q : Matrix (Fin 2) (Fin 1) ℝ :=
      Matrix.of fun i _ ↦ if i = 0 then (3 : ℝ) / 5 else 4 / 5
    let G0 : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1 / 2, 4]
    let B0 : Matrix (Fin 2) (Fin 2) ℝ :=
      Matrix.of fun i j ↦ if i = 0 then (if j = 0 then 0 else -8) else (if j = 0 then 1 else 0)
    let y : Fin 2 → ℝ := ![1, 1]
    let y' : Fin 2 → ℝ := ![0, 1]
    A 0 1 ≠ 0 ∧ A 1 0 ≠ 0 ∧
      HX ≠ 0 ∧ HX' = hankelBlockDiagOp 2 A * HX ∧
      HX' (finProdFinEquiv (⟨1, by omega⟩, 0)) 0 = HX (finProdFinEquiv (⟨0, hd0⟩, 0)) 0 ∧
      hankelHeadProj hd0 ((hankelBlockDiagOp 2 A) ^ 2 *ᵥ hankelEmbed x 1) = A ^ 2 *ᵥ x 1 ∧
      Qᵀ * Q = 1 ∧ Q * Qᵀ ≠ 1 ∧
      tdmdOperator X X' Q = dmdExactOperator (tdmdProjData X Q) (tdmdProjData X' Q) ∧
      tdmdOperator X X' Q * (X * Q) = X' * Q ∧
      ((tdmdAugmentedMatrix X X').truncatedSVD 1).rank ≤ 1 ∧
      windowedDMDOp xFin4 3 3 = A ∧
      windowedTDMDOp xFin4 3 3 Q * (dmdDataMatrix (windowedSnapshots xFin4 3 3) * Q) =
        A * (dmdDataMatrix (windowedSnapshots xFin4 3 3) * Q) ∧
      onlineDMDWeightedOp X X' (1 / 2) = A ∧
      0 < (1 / 2 : ℝ) + y ⬝ᵥ (G0⁻¹ *ᵥ y) ∧
      ((1 / 2 : ℝ) • B0 + Matrix.vecMulVec y' y) * ((1 / 2 : ℝ) • G0 + Matrix.vecMulVec y y)⁻¹ =
        onlineDMDOpStep (1 / 2) A G0⁻¹ y y' ∧
      onlineDMDOpStep (1 / 2) A G0⁻¹ y y' ≠ A ∧
      svdCumVarianceRatio X 0 = 0 ∧ svdCumVarianceRatio X 1 = 4 / 5 ∧
        svdCumVarianceRatio X 2 = 1 := by
  intro A x₀ x xFin4 xFin3 X X' hd1 hd0 HX HX' Q G0 B0 y y'
  have hx0 : x 0 = ![1, 0] := witness_rot_traj_eval.1
  have hAne : A 0 1 ≠ 0 ∧ A 1 0 ≠ 0 := ⟨by simp [A], by simp [A]⟩
  have hHX0 : HX ≠ 0 := by
    intro h
    have h00 := congrFun (congrFun h (finProdFinEquiv (⟨1, by omega⟩, 0))) 0
    dsimp only [HX] at h00
    rw [hankelDataMatrix_apply_finProdFinEquiv] at h00
    simp only [Nat.reduceSub, Nat.add_zero, Fin.val_zero, Matrix.zero_apply] at h00
    have h00' : x 0 0 = 0 := by simpa only [Nat.sub_self] using h00
    rw [hx0] at h00'
    norm_num at h00'
  have hHXshift : HX' = hankelBlockDiagOp 2 A * HX :=
    hankelShiftMatrix_eq_hankelBlockDiagOp_mul_hankelDataMatrix 4 hd1 A x₀
  have hblock :
      HX' (finProdFinEquiv (⟨1, by omega⟩, 0)) 0 = HX (finProdFinEquiv (⟨0, hd0⟩, 0)) 0 :=
    hankelShiftMatrix_block_succ_eq_hankelDataMatrix 4 hd1 x (by omega) 0 0
  have hhead :
      hankelHeadProj hd0 ((hankelBlockDiagOp 2 A) ^ 2 *ᵥ hankelEmbed x 1) = A ^ 2 *ᵥ x 1 :=
    hankelHeadProj_pow_hankelBlockDiagOp_mulVec hd0 A x 1 2
  have hQ : Qᵀ * Q = 1 := witness_Q_orthonormal
  have hQnotId : Q * Qᵀ ≠ 1 := by
    intro h
    have h00 := congrFun (congrFun h 0) 0
    simp [Q, Matrix.mul_apply] at h00; norm_num at h00
  have hX'AX : X' = A * X := dmdShiftMatrix_dmdStateIter_eq_mul A x₀
  have hconsQ : ∀ v : Fin 1 → ℝ, (X * Q) *ᵥ v = 0 → (X' * Q) *ᵥ v = 0 := fun v hv ↦ by
    rw [hX'AX, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, hv, Matrix.mulVec_zero]
  have htdmd_eq := tdmdOperator_eq_dmdExactOperator X X' hQ
  have htdmd_mul := tdmdOperator_mul_eq_of_linearConsistent hconsQ
  have htdmd_rank := tdmdAugmentedMatrix_truncatedSVD_rank_le X X' 1
  have hwin_eq : windowedDMDOp xFin4 3 3 = A := by
    refine windowedDMDOp_eq_of_dmdStateIter A xFin4 (t := 3) (w := 3) (by omega) (by omega)
      (fun s _ _ ↦ witness_rot_step A x₀ s) ?_
    let Xw := dmdDataMatrix (windowedSnapshots xFin4 3 3)
    have hXwdet : Xw.det = 8 := witness_windowed_det_eight Xw xFin4 rfl rfl
    have hXwU : IsUnit Xw := (Matrix.isUnit_iff_isUnit_det Xw).mpr (by rw [hXwdet]; norm_num)
    exact Xw.mulVecLin.injective_iff_surjective.mp (Matrix.mulVec_injective_iff_isUnit.mpr hXwU)
  have hwinT := windowedTDMDOp_mul_dmdStateIter A x₀ (m := 4) (t := 3) (w := 3) (by omega)
    (by omega) Q
  have hXeq : X = Matrix.diagonal ![1, 2] := witness_data_eq_diag X xFin3 rfl rfl
  have honline_eq : onlineDMDWeightedOp X X' (1 / 2) = A := by
    let W := onlineSqrtWeightDiag (1 / 2) 2
    have hXdet : X.det = 2 := by rw [hXeq, Matrix.det_diagonal, Fin.prod_univ_two]; norm_num
    have hWdet : W.det ≠ 0 := by
      dsimp only [W]
      rw [onlineSqrtWeightDiag_def, Matrix.det_diagonal, Fin.prod_univ_two]
      simp only [onlineWeight_apply, Fin.val_zero, Fin.val_one]
      positivity
    have hXW_unit : IsUnit (X * W) := by
      rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_mul, hXdet]
      exact isUnit_iff_ne_zero.mpr (mul_ne_zero (by norm_num) hWdet)
    have hconsW : ∀ v : Fin 2 → ℝ, (X * W) *ᵥ v = 0 → (X' * W) *ᵥ v = 0 := fun v hv ↦ by
      rw [hX'AX, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, hv, Matrix.mulVec_zero]
    have hmul := dmdExactOperator_mul_eq_shift_of_linearConsistent hconsW
    conv_rhs at hmul => rw [hX'AX, Matrix.mul_assoc]
    simpa only [onlineDMDWeightedOp_def] using hXW_unit.mul_left_inj.mp hmul
  have honline := witness_online_step_part A G0 B0 y y' rfl rfl rfl rfl rfl
  have hvar := witness_svd_variance_part X hXeq
  exact ⟨hAne.1, hAne.2, hHX0, hHXshift, hblock, hhead, hQ, hQnotId, htdmd_eq, htdmd_mul,
    htdmd_rank, hwin_eq, hwinT, honline_eq, honline.1, honline.2.1, honline.2.2,
    hvar.1, hvar.2.1, hvar.2.2⟩

end Witness

end Papers.arxiv_2301_05504
