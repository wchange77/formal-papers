module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yarong Luo, Jianlang Hu, Chi Guo, "Kalman
   Filter from the Mutual Information Perspective", arXiv:2101.00757 (v1),
   https://arxiv.org/abs/2101.00757. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.SchurComplement
public import TauCeti.Analysis.Matrix.PosSemidef.Determinant
public import TauCeti.LinearAlgebra.Matrix.SchurComplement

/-!
# Schur Complements, Joseph Covariance, and Kalman Gain Optimality

This module formalizes the matrix-algebraic foundations of the discrete-time Kalman filter
covariance update and block-Gaussian determinant factorizations from Luo, Hu, and Guo,
*Kalman Filter from the Mutual Information Perspective* (`arXiv:2101.00757v1`, Section 2).

## Main declarations

* `schurComplement₁₁`, `schurComplement₂₂`, `schurComplement₁₁_def`,
  `schurComplement₂₂_def`: Schur complements of a `2 × 2` block matrix.
* `det_fromBlocks_eq_schur₁₁`, `det_fromBlocks_eq_schur₂₂`: block determinant factorizations
  via Schur complements (`\label{matrix_equality}`).
* `det_fromBlocks_posDef_le_mul`: Hadamard-type determinant inequality
  `det S ≤ det Sxx * det Syy` for positive definite block matrices, with equality iff `Sxy = 0`.
* `statePredictionCov`, `statePredictionCov_def`: one-step a priori state covariance
  propagation `Φ * Sprev * Φᵀ + Γ * Q * Γᵀ` (`\label{discrete_KF1}`).
* `josephCov`, `josephCov_def`: Joseph-form posterior state error covariance
  `(1 - K * H) * P * (1 - K * H)ᵀ + K * R * Kᵀ` (`\label{estimation_correction5}`).
* `josephCov_posDef`: strict positive definiteness of `josephCov` for every gain `K` when `P`
  and `R` are positive definite.
* `innovationCov`, `innovationCov_def`, `kalmanGain`, `kalmanGain_def`: innovation covariance
  and optimal Kalman gain `P * Hᵀ * (H * P * Hᵀ + R)⁻¹` (`\label{Kalman_filter_gain}`).
* `josephCov_eq_optimal_add`, `josephCov_loewner_ge`, `det_josephCov_ge`, `det_josephCov_eq_iff`:
  quadratic completion in the Loewner order and unique determinant minimization at `kalmanGain`.

## Source correspondence

* Equations `(\ref{discrete_KF1})`, `(\ref{discrete_noise_1})`, `(\ref{estimation_correction5})`,
  `(\ref{matrix_equality})`, and `(\ref{Kalman_filter_gain})` in
  `ref.tex`.

## Formalization notes

* Line 139 of `ref.tex` states that `(I - K_k H_k) Σ_{k|k-1} (I - K_k H_k)ᵀ` and `K_k R_k K_kᵀ`
  are individually positive definite; `not_posDef_gain_term_zero_gain` and
  `not_posDef_prior_term_identity_gain` construct counterexamples when `K = 0` or `K * H = 1`,
  while `josephCov_posDef` confirms their sum is strictly positive definite for all `K`.
-/

public section

open Matrix
open scoped MatrixOrder

namespace Papers.arxiv_2101_00757

private lemma posDef_add_posSemidef {ι : Type*} [Finite ι] {A B : Matrix ι ι ℝ}
    (hA : A.PosDef) (hB : B.PosSemidef) : (A + B).PosDef := by
  have := Fintype.ofFinite ι
  rw [Matrix.posDef_iff_dotProduct_mulVec] at hA ⊢
  refine ⟨hA.1.add hB.isHermitian, fun x hx ↦ ?_⟩
  have h1 := hA.2 hx
  have h2 : 0 ≤ star x ⬝ᵥ B *ᵥ x := by simpa using hB.re_dotProduct_nonneg x
  have hsum : star x ⬝ᵥ (A + B) *ᵥ x = star x ⬝ᵥ A *ᵥ x + star x ⬝ᵥ B *ᵥ x := by
    simp [add_mulVec, dotProduct_add]
  linarith

private lemma finset_one_le_prod_real {ι : Type*} (s : Finset ι) {f : ι → ℝ}
    (hf : ∀ i ∈ s, 1 ≤ f i) : 1 ≤ ∏ i ∈ s, f i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha]
    have ha1 : 1 ≤ f a := hf a (Finset.mem_insert_self a s)
    have hs1 : 1 ≤ ∏ i ∈ s, f i := ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    nlinarith

private lemma finset_prod_eq_one_of_one_le_real {ι : Type*} (s : Finset ι) {f : ι → ℝ}
    (hf : ∀ i ∈ s, 1 ≤ f i) (hprod : ∏ i ∈ s, f i = 1) : ∀ i ∈ s, f i = 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => intro i hi; exact False.elim (Finset.notMem_empty i hi)
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha] at hprod
    have ha1 : 1 ≤ f a := hf a (Finset.mem_insert_self a s)
    have hs1 : 1 ≤ ∏ i ∈ s, f i :=
      finset_one_le_prod_real s fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have ha_eq : f a = 1 := by nlinarith
    have hs_eq : ∏ i ∈ s, f i = 1 := by nlinarith
    intro i hi
    rcases Finset.mem_insert.mp hi with rfl | his
    · exact ha_eq
    · exact ih (fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)) hs_eq i his

section SchurComplement

/-- The Schur complement `Syy - Syx * Sxx⁻¹ * Sxy` of the top-left block `Sxx` in a
`2 × 2` block matrix. -/
noncomputable def schurComplement₁₁ {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    (Sxx : Matrix ι ι ℝ) (Sxy : Matrix ι κ ℝ)
    (Syx : Matrix κ ι ℝ) (Syy : Matrix κ κ ℝ) : Matrix κ κ ℝ :=
  Syy - Syx * Sxx⁻¹ * Sxy

/-- The Schur complement `Sxx - Sxy * Syy⁻¹ * Syx` of the bottom-right block `Syy` in a
`2 × 2` block matrix. -/
noncomputable def schurComplement₂₂ {ι κ : Type*} [Fintype κ] [DecidableEq κ]
    (Sxx : Matrix ι ι ℝ) (Sxy : Matrix ι κ ℝ)
    (Syx : Matrix κ ι ℝ) (Syy : Matrix κ κ ℝ) : Matrix ι ι ℝ :=
  Sxx - Sxy * Syy⁻¹ * Syx

lemma schurComplement₁₁_def {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    (Sxx : Matrix ι ι ℝ) (Sxy : Matrix ι κ ℝ)
    (Syx : Matrix κ ι ℝ) (Syy : Matrix κ κ ℝ) :
    schurComplement₁₁ Sxx Sxy Syx Syy = Syy - Syx * Sxx⁻¹ * Sxy := by
  unfold schurComplement₁₁; rfl

lemma schurComplement₂₂_def {ι κ : Type*} [Fintype κ] [DecidableEq κ]
    (Sxx : Matrix ι ι ℝ) (Sxy : Matrix ι κ ℝ)
    (Syx : Matrix κ ι ℝ) (Syy : Matrix κ κ ℝ) :
    schurComplement₂₂ Sxx Sxy Syx Syy = Sxx - Sxy * Syy⁻¹ * Syx := by
  unfold schurComplement₂₂; rfl

/-- Determinant factorization of a `2 × 2` block matrix around a positive definite top-left
block (`\label{matrix_equality}`). -/
theorem det_fromBlocks_eq_schur₁₁ {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ]
    {Sxx : Matrix ι ι ℝ} (hxx : Sxx.PosDef)
    (Sxy : Matrix ι κ ℝ) (Syx : Matrix κ ι ℝ) (Syy : Matrix κ κ ℝ) :
    (Matrix.fromBlocks Sxx Sxy Syx Syy).det =
      Sxx.det * (schurComplement₁₁ Sxx Sxy Syx Syy).det := by
  have : Invertible Sxx := hxx.isUnit.invertible
  rw [Matrix.det_fromBlocks₁₁, invOf_eq_nonsing_inv Sxx, schurComplement₁₁_def]

/-- Determinant factorization of a `2 × 2` block matrix around a positive definite bottom-right
block (`\label{matrix_equality}`). -/
theorem det_fromBlocks_eq_schur₂₂ {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ]
    (Sxx : Matrix ι ι ℝ) (Sxy : Matrix ι κ ℝ)
    (Syx : Matrix κ ι ℝ) {Syy : Matrix κ κ ℝ} (hyy : Syy.PosDef) :
    (Matrix.fromBlocks Sxx Sxy Syx Syy).det =
      Syy.det * (schurComplement₂₂ Sxx Sxy Syx Syy).det := by
  have : Invertible Syy := hyy.isUnit.invertible
  rw [Matrix.det_fromBlocks₂₂, invOf_eq_nonsing_inv Syy, schurComplement₂₂_def]

/-- The top-left diagonal block of a positive definite `2 × 2` block matrix is positive
definite. -/
theorem posDef_topLeft_of_fromBlocks {ι κ : Type*} {Sxx : Matrix ι ι ℝ} {Sxy : Matrix ι κ ℝ}
    {Syx : Matrix κ ι ℝ} {Syy : Matrix κ κ ℝ}
    (hS : (Matrix.fromBlocks Sxx Sxy Syx Syy).PosDef) : Sxx.PosDef := by
  have hsub : ((Matrix.fromBlocks Sxx Sxy Syx Syy).submatrix Sum.inl Sum.inl).PosDef :=
    hS.submatrix Sum.inl_injective
  have heq : (Matrix.fromBlocks Sxx Sxy Syx Syy).submatrix Sum.inl Sum.inl = Sxx := by
    ext i j; rfl
  rwa [← heq]

/-- The bottom-right diagonal block of a positive definite `2 × 2` block matrix is positive
definite. -/
theorem posDef_bottomRight_of_fromBlocks {ι κ : Type*} {Sxx : Matrix ι ι ℝ} {Sxy : Matrix ι κ ℝ}
    {Syx : Matrix κ ι ℝ} {Syy : Matrix κ κ ℝ}
    (hS : (Matrix.fromBlocks Sxx Sxy Syx Syy).PosDef) : Syy.PosDef := by
  have hsub : ((Matrix.fromBlocks Sxx Sxy Syx Syy).submatrix Sum.inr Sum.inr).PosDef :=
    hS.submatrix Sum.inr_injective
  have heq : (Matrix.fromBlocks Sxx Sxy Syx Syy).submatrix Sum.inr Sum.inr = Syy := by
    ext i j; rfl
  rwa [← heq]

/-- If `fromBlocks Sxx Sxy Sxyᵀ Syy` is positive definite, then the Schur complement
`schurComplement₁₁ Sxx Sxy Sxyᵀ Syy` is positive definite. -/
theorem schurComplement₁₁_posDef {ι κ : Type*} [Fintype ι] [Finite κ] [DecidableEq ι]
    {Sxx : Matrix ι ι ℝ} {Sxy : Matrix ι κ ℝ}
    {Syy : Matrix κ κ ℝ} (hS : (Matrix.fromBlocks Sxx Sxy Sxyᵀ Syy).PosDef) :
    (schurComplement₁₁ Sxx Sxy Sxyᵀ Syy).PosDef := by
  have := Fintype.ofFinite κ
  have hxx : Sxx.PosDef := posDef_topLeft_of_fromBlocks hS
  have hyy : Syy.PosDef := posDef_bottomRight_of_fromBlocks hS
  have hxx_symm : Sxxᵀ = Sxx := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hxx.isHermitian.eq
  have hyy_symm : Syyᵀ = Syy := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hyy.isHermitian.eq
  have hxx_inv_symm : Sxx⁻¹ᵀ = Sxx⁻¹ := by
    rw [Matrix.transpose_nonsing_inv, hxx_symm]
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨?_, fun y hy ↦ ?_⟩
  · rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial, schurComplement₁₁_def,
      Matrix.transpose_sub, Matrix.transpose_mul, Matrix.transpose_mul,
      Matrix.transpose_transpose, hxx_inv_symm, hyy_symm, Matrix.mul_assoc]
  · simp only [star_trivial]
    set x : ι → ℝ := -(Sxx⁻¹ *ᵥ (Sxy *ᵥ y))
    have hxy_ne : Sum.elim x y ≠ 0 := by
      intro h0
      exact hy (funext fun j ↦ congrFun h0 (Sum.inr j))
    have hpos := hS.dotProduct_mulVec_pos hxy_ne
    simp only [star_trivial] at hpos
    have htop : Sxx *ᵥ x + Sxy *ᵥ y = 0 := by
      have h1 : Sxx *ᵥ (Sxx⁻¹ *ᵥ (Sxy *ᵥ y)) = Sxy *ᵥ y := by
        rw [Matrix.mulVec_mulVec,
          Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det Sxx).mp hxx.isUnit),
          Matrix.one_mulVec]
      dsimp only [x]
      rw [Matrix.mulVec_neg, h1, neg_add_cancel]
    have hbot : Sxyᵀ *ᵥ x + Syy *ᵥ y = schurComplement₁₁ Sxx Sxy Sxyᵀ Syy *ᵥ y := by
      dsimp only [x]
      rw [schurComplement₁₁_def, Matrix.sub_mulVec, Matrix.mulVec_neg,
        Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc, sub_eq_add_neg, add_comm]
    have hquad : Sum.elim x y ⬝ᵥ (Matrix.fromBlocks Sxx Sxy Sxyᵀ Syy *ᵥ Sum.elim x y) =
        y ⬝ᵥ (schurComplement₁₁ Sxx Sxy Sxyᵀ Syy *ᵥ y) := by
      rw [Matrix.fromBlocks_mulVec]
      simp only [dotProduct, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
        Sum.elim_comp_inl, Sum.elim_comp_inr]
      have htop_sum : ∑ i, x i * (Sxx *ᵥ x + Sxy *ᵥ y) i = 0 := by
        simp only [htop, Pi.zero_apply, mul_zero, Finset.sum_const_zero]
      rw [htop_sum, zero_add]
      congr 1 with j
      exact congrArg (y j * ·) (congrFun hbot j)
    rwa [← hquad]

/-- If `fromBlocks Sxx Sxy Sxyᵀ Syy` is positive definite, then the Schur complement
`schurComplement₂₂ Sxx Sxy Sxyᵀ Syy` is positive definite. -/
theorem schurComplement₂₂_posDef {ι κ : Type*} [Finite ι] [Fintype κ] [DecidableEq κ]
    {Sxx : Matrix ι ι ℝ} {Sxy : Matrix ι κ ℝ}
    {Syy : Matrix κ κ ℝ} (hS : (Matrix.fromBlocks Sxx Sxy Sxyᵀ Syy).PosDef) :
    (schurComplement₂₂ Sxx Sxy Sxyᵀ Syy).PosDef := by
  have := Fintype.ofFinite ι
  have hxx : Sxx.PosDef := posDef_topLeft_of_fromBlocks hS
  have hyy : Syy.PosDef := posDef_bottomRight_of_fromBlocks hS
  have hxx_symm : Sxxᵀ = Sxx := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hxx.isHermitian.eq
  have hyy_symm : Syyᵀ = Syy := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hyy.isHermitian.eq
  have hyy_inv_symm : Syy⁻¹ᵀ = Syy⁻¹ := by
    rw [Matrix.transpose_nonsing_inv, hyy_symm]
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨?_, fun x hx ↦ ?_⟩
  · rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial, schurComplement₂₂_def,
      Matrix.transpose_sub, Matrix.transpose_mul, Matrix.transpose_mul,
      Matrix.transpose_transpose, hyy_inv_symm, hxx_symm, Matrix.mul_assoc]
  · simp only [star_trivial]
    set y : κ → ℝ := -(Syy⁻¹ *ᵥ (Sxyᵀ *ᵥ x))
    have hxy_ne : Sum.elim x y ≠ 0 := by
      intro h0
      exact hx (funext fun i ↦ congrFun h0 (Sum.inl i))
    have hpos := hS.dotProduct_mulVec_pos hxy_ne
    simp only [star_trivial] at hpos
    have hbot : Sxyᵀ *ᵥ x + Syy *ᵥ y = 0 := by
      have h1 : Syy *ᵥ (Syy⁻¹ *ᵥ (Sxyᵀ *ᵥ x)) = Sxyᵀ *ᵥ x := by
        rw [Matrix.mulVec_mulVec,
          Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det Syy).mp hyy.isUnit),
          Matrix.one_mulVec]
      dsimp only [y]
      rw [Matrix.mulVec_neg, h1, add_neg_cancel]
    have htop : Sxx *ᵥ x + Sxy *ᵥ y = schurComplement₂₂ Sxx Sxy Sxyᵀ Syy *ᵥ x := by
      dsimp only [y]
      rw [schurComplement₂₂_def, Matrix.sub_mulVec, Matrix.mulVec_neg,
        Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc, sub_eq_add_neg]
    have hquad : Sum.elim x y ⬝ᵥ (Matrix.fromBlocks Sxx Sxy Sxyᵀ Syy *ᵥ Sum.elim x y) =
        x ⬝ᵥ (schurComplement₂₂ Sxx Sxy Sxyᵀ Syy *ᵥ x) := by
      rw [Matrix.fromBlocks_mulVec]
      simp only [dotProduct, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
        Sum.elim_comp_inl, Sum.elim_comp_inr]
      have hbot_sum : ∑ j, y j * (Sxyᵀ *ᵥ x + Syy *ᵥ y) j = 0 := by
        simp only [hbot, Pi.zero_apply, mul_zero, Finset.sum_const_zero]
      rw [hbot_sum, add_zero]
      congr 1 with i
      exact congrArg (x i * ·) (congrFun htop i)
    rwa [← hquad]

end SchurComplement

section LoewnerDeterminant

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma exists_det_factor_of_posDef_le {A B : Matrix ι ι ℝ}
    (hB : B.PosDef) (hBA : B ≤ A) :
    ∃ N : Matrix ι ι ℝ, ∃ hN : N.IsHermitian,
      (∀ i, 1 ≤ hN.eigenvalues i) ∧ A.det = B.det * N.det ∧ (N = 1 → A = B) := by
  let C : Matrix ι ι ℝ := CFC.sqrt B
  have hC_sq : C * C = B := CFC.sqrt_mul_sqrt_self B hB.posSemidef.nonneg
  have hC_herm : C.IsHermitian := (CFC.sqrt_nonneg B).isSelfAdjoint
  have hC_symm : Cᵀ = C := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hC_herm.eq
  have hC_unit : IsUnit C := by
    rw [Matrix.isUnit_iff_isUnit_det]
    have hsq : C.det * C.det = B.det := by rw [← Matrix.det_mul, hC_sq]
    have hne : C.det ≠ 0 := fun h0 ↦ by rw [h0, zero_mul] at hsq; exact hB.det_pos.ne' hsq.symm
    exact IsUnit.mk0 _ hne
  have hC_det_unit : IsUnit C.det := (Matrix.isUnit_iff_isUnit_det C).mp hC_unit
  have hC_inv_symm : C⁻¹ᵀ = C⁻¹ := by
    rw [Matrix.transpose_nonsing_inv, hC_symm]
  let N : Matrix ι ι ℝ := C⁻¹ * A * C⁻¹
  have hN_sub : N - 1 = C⁻¹ * (A - B) * C⁻¹ᴴ := by
    rw [Matrix.conjTranspose_eq_transpose_of_trivial, hC_inv_symm]
    have h1 : C⁻¹ * C = 1 := Matrix.nonsing_inv_mul C hC_det_unit
    have h2 : C * C⁻¹ = 1 := Matrix.mul_nonsing_inv C hC_det_unit
    calc C⁻¹ * A * C⁻¹ - 1
        = C⁻¹ * A * C⁻¹ - (C⁻¹ * C) * (C * C⁻¹) := by rw [h1, h2, Matrix.mul_one]
      _ = C⁻¹ * (A - C * C) * C⁻¹ := by simp [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
      _ = C⁻¹ * (A - B) * C⁻¹ := by rw [hC_sq]
  have hN_ge_one : (1 : Matrix ι ι ℝ) ≤ N := by
    rw [Matrix.le_iff] at hBA ⊢
    rw [hN_sub]
    exact hBA.mul_mul_conjTranspose_same C⁻¹
  have hN_herm : N.IsHermitian := by
    have h1 : (N - 1).IsHermitian := hN_ge_one.isHermitian
    simpa using h1.add Matrix.isHermitian_one
  have hCNC : C * N * C = A := by
    have h1 : C⁻¹ * C = 1 := Matrix.nonsing_inv_mul C hC_det_unit
    have h2 : C * C⁻¹ = 1 := Matrix.mul_nonsing_inv C hC_det_unit
    calc C * (C⁻¹ * A * C⁻¹) * C
        = (C * C⁻¹) * A * (C⁻¹ * C) := by simp [Matrix.mul_assoc]
      _ = A := by rw [h2, h1, Matrix.one_mul, Matrix.mul_one]
  refine ⟨N, hN_herm, ?_, ?_, ?_⟩
  · intro i
    have hv : (N - 1) *ᵥ (⇑(hN_herm.eigenvectorBasis i)) =
        (hN_herm.eigenvalues i - 1) • (⇑(hN_herm.eigenvectorBasis i)) := by
      rw [Matrix.sub_mulVec, Matrix.one_mulVec, hN_herm.mulVec_eigenvectorBasis, sub_smul, one_smul]
    have hquad : 0 ≤ star (⇑(hN_herm.eigenvectorBasis i)) ⬝ᵥ
        ((N - 1) *ᵥ (⇑(hN_herm.eigenvectorBasis i))) := by
      simpa using hN_ge_one.re_dotProduct_nonneg (⇑(hN_herm.eigenvectorBasis i))
    rw [hv, dotProduct_smul, smul_eq_mul] at hquad
    have hnorm : star (⇑(hN_herm.eigenvectorBasis i)) ⬝ᵥ
        (⇑(hN_herm.eigenvectorBasis i)) = 1 := by
      have hsq : ‖hN_herm.eigenvectorBasis i‖ ^ 2 =
          ∑ j, ‖(hN_herm.eigenvectorBasis i) j‖ ^ 2 := EuclideanSpace.norm_sq_eq _
      rw [(hN_herm.eigenvectorBasis.orthonormal).1 i, one_pow] at hsq
      simp_rw [Real.norm_eq_abs, sq_abs] at hsq
      simpa only [star_trivial, dotProduct, sq] using hsq.symm
    rw [hnorm, mul_one] at hquad
    linarith
  · calc A.det = (C * N * C).det := by rw [hCNC]
      _ = C.det * N.det * C.det := by rw [Matrix.det_mul, Matrix.det_mul]
      _ = (C.det * C.det) * N.det := by ring
      _ = (C * C).det * N.det := by rw [← Matrix.det_mul]
      _ = B.det * N.det := by rw [hC_sq]
  · intro hN1
    rw [← hCNC, hN1, Matrix.mul_one, hC_sq]

/-- For real positive definite matrices `0 < B ≤ A` in the Loewner order, `B.det ≤ A.det`. -/
theorem det_posDef_le_of_le {A B : Matrix ι ι ℝ} (hB : B.PosDef) (hBA : B ≤ A) :
    B.det ≤ A.det :=
  hB.posSemidef.det_le_det hBA

/-- For real positive definite matrices `0 < B ≤ A`, equality `B.det = A.det` holds if and only
if `A = B`. -/
theorem det_posDef_eq_of_le_iff {A B : Matrix ι ι ℝ} (hB : B.PosDef) (hBA : B ≤ A) :
    B.det = A.det ↔ A = B := by
  refine ⟨fun hdet_eq ↦ ?_, fun h ↦ by rw [h]⟩
  obtain ⟨N, hN, heig, hdet, himp⟩ := exists_det_factor_of_posDef_le hB hBA
  have hN_det_one : N.det = 1 := by
    rw [hdet] at hdet_eq
    exact mul_left_cancel₀ hB.det_pos.ne' (hdet_eq.symm.trans (mul_one B.det).symm)
  have heig_one : ∀ i, hN.eigenvalues i = 1 := by
    rw [hN.det_eq_prod_eigenvalues] at hN_det_one
    exact fun i ↦ finset_prod_eq_one_of_one_le_real Finset.univ
      (fun j _ ↦ heig j) hN_det_one i (Finset.mem_univ i)
  have hN_one : N = 1 := by
    rw [hN.spectral_theorem]
    have hdiag : Matrix.diagonal (RCLike.ofReal ∘ hN.eigenvalues) = (1 : Matrix ι ι ℝ) := by
      ext i j
      by_cases hij : i = j
      · subst hij; simp [heig_one i]
      · simp [hij]
    rw [hdiag, map_one]
  exact himp hN_one

/-- Hadamard-type determinant inequality for a positive definite `2 × 2` block matrix:
`det S ≤ det Sxx * det Syy`, with equality if and only if the cross-covariance `Sxy = 0`. -/
theorem det_fromBlocks_posDef_le_mul {κ : Type*} [Fintype κ] [DecidableEq κ]
    {Sxx : Matrix ι ι ℝ} {Sxy : Matrix ι κ ℝ}
    {Syy : Matrix κ κ ℝ} (hS : (Matrix.fromBlocks Sxx Sxy Sxyᵀ Syy).PosDef) :
    (Matrix.fromBlocks Sxx Sxy Sxyᵀ Syy).det ≤ Sxx.det * Syy.det := by
  simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hS.posSemidef.det_fromBlocks_le

/-- Equality holds in `det_fromBlocks_posDef_le_mul` if and only if `Sxy = 0`. -/
theorem det_fromBlocks_posDef_eq_mul_iff {κ : Type*} [Fintype κ] [DecidableEq κ]
    {Sxx : Matrix ι ι ℝ} {Sxy : Matrix ι κ ℝ}
    {Syy : Matrix κ κ ℝ} (hS : (Matrix.fromBlocks Sxx Sxy Sxyᵀ Syy).PosDef) :
    (Matrix.fromBlocks Sxx Sxy Sxyᵀ Syy).det = Sxx.det * Syy.det ↔ Sxy = 0 := by
  have hxx : Sxx.PosDef := posDef_topLeft_of_fromBlocks hS
  have hschur : (schurComplement₁₁ Sxx Sxy Sxyᵀ Syy).PosDef := schurComplement₁₁_posDef hS
  have hle : schurComplement₁₁ Sxx Sxy Sxyᵀ Syy ≤ Syy := by
    rw [Matrix.le_iff, schurComplement₁₁_def, sub_sub_cancel]
    have hxx_inv : Sxx⁻¹.PosSemidef := hxx.inv.posSemidef
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
      hxx_inv.conjTranspose_mul_mul_same Sxy
  rw [det_fromBlocks_eq_schur₁₁ hxx Sxy Sxyᵀ Syy,
    mul_right_inj' hxx.det_pos.ne', det_posDef_eq_of_le_iff hschur hle]
  refine ⟨fun heq ↦ ?_, fun hzero ↦ by simp [schurComplement₁₁_def, hzero]⟩
  have hquad : Sxyᵀ * Sxx⁻¹ * Sxy = 0 := by
    have h1 : Syy - schurComplement₁₁ Sxx Sxy Sxyᵀ Syy = Syy - Syy := congrArg (Syy - ·) heq.symm
    simpa [schurComplement₁₁_def] using h1
  ext i j
  have hcol : (Sxyᵀ * Sxx⁻¹ * Sxy) j j = 0 := congrFun (congrFun hquad j) j
  have hvec : (fun r ↦ Sxy r j) ⬝ᵥ (Sxx⁻¹ *ᵥ fun r ↦ Sxy r j) = 0 := by
    simp only [Matrix.mul_apply, Matrix.transpose_apply, dotProduct, Matrix.mulVec,
      Finset.sum_mul, Finset.mul_sum] at hcol ⊢
    rw [Finset.sum_comm]
    refine (Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun s _ ↦ by ring).trans hcol
  by_contra hij
  have hcol_ne : (fun r ↦ Sxy r j) ≠ 0 := fun h0 ↦ hij (congrFun h0 i)
  have hpos := hxx.inv.dotProduct_mulVec_pos hcol_ne
  simp only [star_trivial] at hpos
  linarith

end LoewnerDeterminant

section KalmanCovariance

variable {ι κ ν : Type*} [Fintype ι]

/-- One-step a priori state covariance propagation `Φ * Sprev * Φᵀ + Γ * Q * Γᵀ` for the
discrete-time linear state-space model `X_k = Φ X_{k-1} + Γ W_{k-1}` (`\label{discrete_KF1}`). -/
def statePredictionCov [Fintype ν] (Φ : Matrix ι ι ℝ) (Sprev : Matrix ι ι ℝ)
    (Γ : Matrix ι ν ℝ) (Q : Matrix ν ν ℝ) : Matrix ι ι ℝ :=
  Φ * Sprev * Φᵀ + Γ * Q * Γᵀ

lemma statePredictionCov_def [Fintype ν] (Φ : Matrix ι ι ℝ) (Sprev : Matrix ι ι ℝ)
    (Γ : Matrix ι ν ℝ) (Q : Matrix ν ν ℝ) :
    statePredictionCov Φ Sprev Γ Q = Φ * Sprev * Φᵀ + Γ * Q * Γᵀ := by
  unfold statePredictionCov; rfl

/-- If `Sprev` and `Q` are positive definite and `Φ` is invertible, then the predicted state
covariance `statePredictionCov Φ Sprev Γ Q` is positive definite. -/
theorem statePredictionCov_posDef [Fintype ν] [DecidableEq ι] {Φ : Matrix ι ι ℝ}
    {Sprev : Matrix ι ι ℝ} {Γ : Matrix ι ν ℝ} {Q : Matrix ν ν ℝ}
    (hS : Sprev.PosDef) (hQ : Q.PosDef) (hΦ : IsUnit Φ) :
    (statePredictionCov Φ Sprev Γ Q).PosDef := by
  have h1 : (Φ * Sprev * Φᵀ).PosDef := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
      hS.mul_mul_conjTranspose_same (vecMul_injective_of_isUnit hΦ)
  have h2 : (Γ * Q * Γᵀ).PosSemidef := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
      hQ.posSemidef.mul_mul_conjTranspose_same Γ
  rw [statePredictionCov_def]
  exact posDef_add_posSemidef h1 h2

/-- Joseph-form posterior state error covariance
`Σ_k(K) = (I - K H) Σ_{k|k-1} (I - K H)ᵀ + K R Kᵀ` (`\label{estimation_correction5}`). -/
def josephCov [Fintype κ] [DecidableEq ι] (P : Matrix ι ι ℝ) (H : Matrix κ ι ℝ)
    (R : Matrix κ κ ℝ) (K : Matrix ι κ ℝ) : Matrix ι ι ℝ :=
  (1 - K * H) * P * (1 - K * H)ᵀ + K * R * Kᵀ

lemma josephCov_def [Fintype κ] [DecidableEq ι] (P : Matrix ι ι ℝ) (H : Matrix κ ι ℝ)
    (R : Matrix κ κ ℝ) (K : Matrix ι κ ℝ) :
    josephCov P H R K = (1 - K * H) * P * (1 - K * H)ᵀ + K * R * Kᵀ := by
  unfold josephCov; rfl

/-- When `P` and `R` are positive semidefinite, `josephCov P H R K` is positive semidefinite
for every gain matrix `K`. -/
theorem josephCov_posSemidef [Fintype κ] [DecidableEq ι] {P : Matrix ι ι ℝ} {H : Matrix κ ι ℝ}
    {R : Matrix κ κ ℝ} (hP : P.PosSemidef) (hR : R.PosSemidef) (K : Matrix ι κ ℝ) :
    (josephCov P H R K).PosSemidef := by
  have h1 : ((1 - K * H) * P * (1 - K * H)ᵀ).PosSemidef := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      hP.mul_mul_conjTranspose_same (1 - K * H)
  have h2 : (K * R * Kᵀ).PosSemidef := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      hR.mul_mul_conjTranspose_same K
  rw [josephCov_def]
  exact h1.add h2

/-- When `P` and `R` are positive definite, `josephCov P H R K` is strictly positive definite
for every gain matrix `K` (`\label{estimation_correction5}`). -/
theorem josephCov_posDef [Fintype κ] [DecidableEq ι] {P : Matrix ι ι ℝ} {H : Matrix κ ι ℝ}
    {R : Matrix κ κ ℝ} (hP : P.PosDef) (hR : R.PosDef) (K : Matrix ι κ ℝ) :
    (josephCov P H R K).PosDef := by
  have hpsd : (josephCov P H R K).PosSemidef :=
    josephCov_posSemidef hP.posSemidef hR.posSemidef K
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨hpsd.isHermitian, fun v hv ↦ ?_⟩
  have h1 : ((1 - K * H) * P * (1 - K * H)ᵀ).PosSemidef := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      hP.posSemidef.mul_mul_conjTranspose_same (1 - K * H)
  have h2 : (K * R * Kᵀ).PosSemidef := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      hR.posSemidef.mul_mul_conjTranspose_same K
  have hq1 : 0 ≤ v ⬝ᵥ ((1 - K * H) * P * (1 - K * H)ᵀ) *ᵥ v := by
    simpa using h1.re_dotProduct_nonneg v
  have hq2 : 0 ≤ v ⬝ᵥ (K * R * Kᵀ) *ᵥ v := by
    simpa using h2.re_dotProduct_nonneg v
  have hsum : star v ⬝ᵥ josephCov P H R K *ᵥ v =
      v ⬝ᵥ ((1 - K * H) * P * (1 - K * H)ᵀ) *ᵥ v + v ⬝ᵥ (K * R * Kᵀ) *ᵥ v := by
    simp [josephCov_def, add_mulVec, dotProduct_add]
  rw [hsum]
  by_contra hle
  push Not at hle
  have hz1 : v ⬝ᵥ ((1 - K * H) * P * (1 - K * H)ᵀ) *ᵥ v = 0 := by linarith
  have hz2 : v ⬝ᵥ (K * R * Kᵀ) *ᵥ v = 0 := by linarith
  have hw1 : (1 - K * H)ᵀ *ᵥ v = 0 := by
    by_contra hne
    have hpos := hP.dotProduct_mulVec_pos hne
    simp only [star_trivial] at hpos
    have heq : v ⬝ᵥ ((1 - K * H) * P * (1 - K * H)ᵀ) *ᵥ v =
        ((1 - K * H)ᵀ *ᵥ v) ⬝ᵥ (P *ᵥ ((1 - K * H)ᵀ *ᵥ v)) := by
      rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
        ← Matrix.mulVec_transpose]
    linarith
  have hw2 : Kᵀ *ᵥ v = 0 := by
    by_contra hne
    have hpos := hR.dotProduct_mulVec_pos hne
    simp only [star_trivial] at hpos
    have heq : v ⬝ᵥ (K * R * Kᵀ) *ᵥ v = (Kᵀ *ᵥ v) ⬝ᵥ (R *ᵥ (Kᵀ *ᵥ v)) := by
      rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
        ← Matrix.mulVec_transpose]
    linarith
  have hv0 : v = 0 := by
    calc v = (1 : Matrix ι ι ℝ) *ᵥ v := by simp
      _ = ((1 - K * H)ᵀ + Hᵀ * Kᵀ) *ᵥ v := by
        simp [Matrix.transpose_sub, Matrix.transpose_mul]
      _ = (1 - K * H)ᵀ *ᵥ v + Hᵀ *ᵥ (Kᵀ *ᵥ v) := by
        rw [Matrix.add_mulVec, Matrix.mulVec_mulVec]
      _ = 0 := by rw [hw1, hw2, Matrix.mulVec_zero, add_zero]
  exact hv hv0

/-- Counterexample to `ref.tex:139`: when `K = 0`, `K * R * Kᵀ = 0` is not positive definite
even though `R` is positive definite. -/
theorem not_posDef_gain_term_zero_gain :
    ¬ ((0 : Matrix (Fin 1) (Fin 1) ℝ) * (1 : Matrix (Fin 1) (Fin 1) ℝ) *
      (0 : Matrix (Fin 1) (Fin 1) ℝ)ᵀ).PosDef := by
  intro h
  have hdet := h.det_pos
  simp at hdet

/-- Counterexample to `ref.tex:139`: when `K = 1` and `H = 1`,
`(1 - K * H) * P * (1 - K * H)ᵀ = 0` is not positive definite even though `P` is positive
definite. -/
theorem not_posDef_prior_term_identity_gain :
    ¬ (((1 : Matrix (Fin 1) (Fin 1) ℝ) - (1 : Matrix (Fin 1) (Fin 1) ℝ) *
      (1 : Matrix (Fin 1) (Fin 1) ℝ)) * (1 : Matrix (Fin 1) (Fin 1) ℝ) *
      ((1 : Matrix (Fin 1) (Fin 1) ℝ) - (1 : Matrix (Fin 1) (Fin 1) ℝ) *
      (1 : Matrix (Fin 1) (Fin 1) ℝ))ᵀ).PosDef := by
  intro h
  have hdet := h.det_pos
  simp at hdet

/-- Innovation covariance matrix `S = H * P * Hᵀ + R`. -/
def innovationCov (P : Matrix ι ι ℝ) (H : Matrix κ ι ℝ) (R : Matrix κ κ ℝ) :
    Matrix κ κ ℝ :=
  H * P * Hᵀ + R

lemma innovationCov_def (P : Matrix ι ι ℝ) (H : Matrix κ ι ℝ) (R : Matrix κ κ ℝ) :
    innovationCov P H R = H * P * Hᵀ + R := by
  unfold innovationCov; rfl

/-- When `P` and `R` are positive definite, the innovation covariance `H * P * Hᵀ + R` is
positive definite. -/
theorem innovationCov_posDef [Finite κ] {P : Matrix ι ι ℝ} {H : Matrix κ ι ℝ}
    {R : Matrix κ κ ℝ} (hP : P.PosDef) (hR : R.PosDef) : (innovationCov P H R).PosDef := by
  have := Fintype.ofFinite κ
  have h1 : (H * P * Hᵀ).PosSemidef := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
      hP.posSemidef.mul_mul_conjTranspose_same H
  rw [innovationCov_def, add_comm]
  exact posDef_add_posSemidef hR h1

/-- Optimal Kalman gain `K* = P * Hᵀ * (H * P * Hᵀ + R)⁻¹` (`\label{Kalman_filter_gain}`). -/
noncomputable def kalmanGain [Fintype κ] [DecidableEq κ] (P : Matrix ι ι ℝ)
    (H : Matrix κ ι ℝ) (R : Matrix κ κ ℝ) : Matrix ι κ ℝ :=
  P * Hᵀ * (innovationCov P H R)⁻¹

lemma kalmanGain_def [Fintype κ] [DecidableEq κ] (P : Matrix ι ι ℝ) (H : Matrix κ ι ℝ)
    (R : Matrix κ κ ℝ) :
    kalmanGain P H R = P * Hᵀ * (innovationCov P H R)⁻¹ := by
  unfold kalmanGain; rfl

/-- Fundamental gain equation `K* * (H * P * Hᵀ + R) = P * Hᵀ` (`\label{derivative_K_k}`). -/
theorem kalmanGain_mul_innovationCov [Fintype κ] [DecidableEq κ] {P : Matrix ι ι ℝ}
    {H : Matrix κ ι ℝ} {R : Matrix κ κ ℝ} (hP : P.PosDef) (hR : R.PosDef) :
    kalmanGain P H R * innovationCov P H R = P * Hᵀ := by
  have hS := innovationCov_posDef (H := H) hP hR
  rw [kalmanGain_def, Matrix.mul_assoc,
    Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hS.isUnit), Matrix.mul_one]

/-- Transpose of the fundamental gain equation: `(H * P * Hᵀ + R) * (K*)ᵀ = H * P`. -/
theorem innovationCov_mul_kalmanGain_transpose [Fintype κ] [DecidableEq κ] {P : Matrix ι ι ℝ}
    {H : Matrix κ ι ℝ} {R : Matrix κ κ ℝ} (hP : P.PosDef) (hR : R.PosDef) :
    innovationCov P H R * (kalmanGain P H R)ᵀ = H * P := by
  have hS := innovationCov_posDef (H := H) hP hR
  have hP_symm : Pᵀ = P := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hP.isHermitian.eq
  have hS_symm : (innovationCov P H R)ᵀ = innovationCov P H R := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hS.isHermitian.eq
  have h := congrArg Matrix.transpose (kalmanGain_mul_innovationCov (H := H) hP hR)
  simpa [Matrix.transpose_mul, hP_symm, hS_symm] using h

/-- Simplified posterior covariance at the optimal Kalman gain:
`josephCov P H R (kalmanGain P H R) = P - P * Hᵀ * (H * P * Hᵀ + R)⁻¹ * H * P`. -/
theorem josephCov_at_kalmanGain [Fintype κ] [DecidableEq ι] [DecidableEq κ] {P : Matrix ι ι ℝ}
    {H : Matrix κ ι ℝ} {R : Matrix κ κ ℝ} (hP : P.PosDef) (hR : R.PosDef) :
    josephCov P H R (kalmanGain P H R) =
      P - P * Hᵀ * (innovationCov P H R)⁻¹ * H * P := by
  set K := kalmanGain P H R
  set S := innovationCov P H R
  have hKS : K * S = P * Hᵀ := kalmanGain_mul_innovationCov (H := H) hP hR
  have hexp : josephCov P H R K = P - K * H * P - P * Hᵀ * Kᵀ + K * S * Kᵀ := by
    simp only [josephCov_def, S, innovationCov_def, Matrix.transpose_sub, Matrix.transpose_mul,
      Matrix.transpose_one, Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul,
      Matrix.mul_one, Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
    abel
  rw [hexp, hKS, sub_add_cancel]
  dsimp only [K]
  rw [kalmanGain_def]

/-- The optimal Joseph posterior covariance equals the Schur complement
`schurComplement₂₂ P (P * Hᵀ) (H * P) (H * P * Hᵀ + R)`. -/
theorem josephCov_at_kalmanGain_eq_schur [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    {P : Matrix ι ι ℝ} {H : Matrix κ ι ℝ} {R : Matrix κ κ ℝ} (hP : P.PosDef) (hR : R.PosDef) :
    josephCov P H R (kalmanGain P H R) =
      schurComplement₂₂ P (P * Hᵀ) (H * P) (innovationCov P H R) := by
  rw [josephCov_at_kalmanGain hP hR, schurComplement₂₂_def]
  simp only [Matrix.mul_assoc]

/-- Exact quadratic completion identity for the Joseph posterior covariance around `kalmanGain`:
`Σ_k(K) = Σ_k(K*) + (K - K*) (H P Hᵀ + R) (K - K*)ᵀ`. -/
theorem josephCov_eq_optimal_add [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    {P : Matrix ι ι ℝ} {H : Matrix κ ι ℝ} {R : Matrix κ κ ℝ}
    (hP : P.PosDef) (hR : R.PosDef) (K : Matrix ι κ ℝ) :
    josephCov P H R K =
      josephCov P H R (kalmanGain P H R) +
        (K - kalmanGain P H R) * innovationCov P H R * (K - kalmanGain P H R)ᵀ := by
  set K0 := kalmanGain P H R
  set S := innovationCov P H R
  have hKS : K0 * S = P * Hᵀ := kalmanGain_mul_innovationCov (H := H) hP hR
  have hSK : S * K0ᵀ = H * P := innovationCov_mul_kalmanGain_transpose (H := H) hP hR
  have hsymmTerm : P * (Hᵀ * K0ᵀ) = K0 * (H * P) := by
    calc P * (Hᵀ * K0ᵀ) = (P * Hᵀ) * K0ᵀ := by rw [Matrix.mul_assoc]
      _ = (K0 * S) * K0ᵀ := by rw [hKS]
      _ = K0 * (S * K0ᵀ) := by rw [Matrix.mul_assoc]
      _ = K0 * (H * P) := by rw [hSK]
  have hexp (G : Matrix ι κ ℝ) :
      josephCov P H R G = P - G * H * P - P * Hᵀ * Gᵀ + G * S * Gᵀ := by
    simp only [josephCov_def, S, innovationCov_def, Matrix.transpose_sub, Matrix.transpose_mul,
      Matrix.transpose_one, Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul,
      Matrix.mul_one, Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
    abel
  rw [hexp K, hexp K0]
  have hquad : (K - K0) * S * (K - K0)ᵀ =
      K * S * Kᵀ - K * (S * K0ᵀ) - (K0 * S) * Kᵀ + (K0 * S) * K0ᵀ := by
    simp only [Matrix.transpose_sub, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_assoc]
    abel
  rw [hquad, hKS, hSK]
  simp only [Matrix.mul_assoc, hsymmTerm]
  abel_nf

/-- Loewner matrix inequality: `josephCov P H R (kalmanGain P H R) ≤ josephCov P H R K`
for every gain matrix `K`. -/
theorem josephCov_loewner_ge [Fintype κ] [DecidableEq ι] [DecidableEq κ] {P : Matrix ι ι ℝ}
    {H : Matrix κ ι ℝ} {R : Matrix κ κ ℝ} (hP : P.PosDef) (hR : R.PosDef) (K : Matrix ι κ ℝ) :
    josephCov P H R (kalmanGain P H R) ≤ josephCov P H R K := by
  rw [Matrix.le_iff, josephCov_eq_optimal_add hP hR K, add_sub_cancel_left]
  have hS := (innovationCov_posDef (H := H) hP hR).posSemidef
  simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
    hS.mul_mul_conjTranspose_same (K - kalmanGain P H R)

/-- Determinant minimization: `(josephCov P H R (kalmanGain P H R)).det ≤ (josephCov P H R K).det`
for every gain matrix `K`. -/
theorem det_josephCov_ge [Fintype κ] [DecidableEq ι] [DecidableEq κ] {P : Matrix ι ι ℝ}
    {H : Matrix κ ι ℝ} {R : Matrix κ κ ℝ} (hP : P.PosDef) (hR : R.PosDef) (K : Matrix ι κ ℝ) :
    (josephCov P H R (kalmanGain P H R)).det ≤ (josephCov P H R K).det :=
  det_posDef_le_of_le (josephCov_posDef hP hR (kalmanGain P H R))
    (josephCov_loewner_ge hP hR K)

/-- Uniqueness of the optimal Kalman gain: `(josephCov P H R K).det = (josephCov P H R K*).det`
holds if and only if `K = kalmanGain P H R`. -/
theorem det_josephCov_eq_iff [Fintype κ] [DecidableEq ι] [DecidableEq κ] {P : Matrix ι ι ℝ}
    {H : Matrix κ ι ℝ} {R : Matrix κ κ ℝ} (hP : P.PosDef) (hR : R.PosDef) (K : Matrix ι κ ℝ) :
    (josephCov P H R K).det = (josephCov P H R (kalmanGain P H R)).det ↔
      K = kalmanGain P H R := by
  rw [eq_comm, det_posDef_eq_of_le_iff (josephCov_posDef hP hR (kalmanGain P H R))
    (josephCov_loewner_ge hP hR K), josephCov_eq_optimal_add hP hR K, add_eq_left]
  set D := K - kalmanGain P H R
  set S := innovationCov P H R
  have hS := innovationCov_posDef (H := H) hP hR
  refine ⟨fun hquad ↦ ?_, fun h0 ↦ by simp [D, h0]⟩
  have hD0 : D = 0 := by
    ext i j
    have hdiag : (D * S * Dᵀ) i i = 0 := congrFun (congrFun hquad i) i
    have hvec : (fun r ↦ D i r) ⬝ᵥ (S *ᵥ fun r ↦ D i r) = 0 := by
      simp only [Matrix.mul_apply, Matrix.transpose_apply, dotProduct, Matrix.mulVec,
        Finset.sum_mul, Finset.mul_sum] at hdiag ⊢
      rw [Finset.sum_comm]
      refine (Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun s _ ↦ by ring).trans hdiag
    by_contra hij
    have hrow_ne : (fun r ↦ D i r) ≠ 0 := fun h0 ↦ hij (congrFun h0 j)
    have hpos := hS.dotProduct_mulVec_pos hrow_ne
    simp only [star_trivial] at hpos
    linarith
  exact sub_eq_zero.mp hD0

end KalmanCovariance

end Papers.arxiv_2101_00757
