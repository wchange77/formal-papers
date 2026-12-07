module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Charlie Cowen-Breen, Alekh Agarwal,
   Stephen Bates, William W. Cohen, Jacob Eisenstein, Amir Globerson, and Adam Fisch,
   "Multiple-Prediction-Powered Inference", arXiv:2603.27414 (v1),
   https://arxiv.org/abs/2603.27414v1. Original paper copyright (c) 2026 Charlie Cowen-Breen,
   Alekh Agarwal, Stephen Bates, William W. Cohen, Jacob Eisenstein, Amir Globerson, and
   Adam Fisch, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Matrix.PosDef
public import Papers.arxiv_2603_27414.CoordSupport
public import Papers.arxiv_2603_27414.SchurAndSDP

import PaperLib.Analysis.Matrix.Perturbation
import PaperLib.Analysis.Matrix.RayleighBound
import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm
import TauCeti.Analysis.Matrix.PosDef

/-!
# Singular-Plus-Perturbation Inverse Quadratic Form Estimates

Quantitative quadratic-form perturbation bounds for `(M + Ξ)⁻¹` when `M` is positive semidefinite
with coordinate-subspace column range `ℝ^J` and `Ξ` is a small positive-semidefinite perturbation
making `M + Ξ` positive definite, both along `range M` and along the complementary coordinates `Jᶜ`
(`arXiv:2603.27414v1`).

## Main declarations

* `Papers.arxiv_2603_27414.abs_quadForm_add_inv_sub_le`.
* `Papers.arxiv_2603_27414.quadForm_add_inv_ge_compl`.
* `Papers.arxiv_2603_27414.singular_perturbation_quadForm_bounds_of_le_eigenvalues₀_last`.

## Source correspondence

* `sections/appendix/proofs.tex`: `\label{lemma:l4}`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2603_27414

open Matrix
open scoped Matrix.Norms.L2Operator InnerProductSpace

/-! ### 4. Singular-plus-perturbation inverse quadratic bounds -/

section SingularPerturbation

private lemma submatrix_equiv_opNorm_le {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] (f : α ≃ β) (Q : Matrix α α ℝ) :
    ‖toEuclideanCLM (𝕜 := ℝ) (Q.submatrix f.symm f.symm)‖ ≤ ‖toEuclideanCLM (𝕜 := ℝ) Q‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x ↦ ?_
  let x' : EuclideanSpace ℝ α := WithLp.toLp 2 (fun i ↦ x.ofLp (f i))
  have hx'_norm : ‖x'‖ = ‖x‖ := by
    have hsq : ‖x'‖ ^ 2 = ‖x‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      simpa only [x'] using f.sum_comp (fun j ↦ ‖x.ofLp j‖ ^ 2)
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
  have hy_norm : ‖toEuclideanCLM (𝕜 := ℝ) (Q.submatrix f.symm f.symm) x‖ =
      ‖toEuclideanCLM (𝕜 := ℝ) Q x'‖ := by
    have hsq : ‖toEuclideanCLM (𝕜 := ℝ) (Q.submatrix f.symm f.symm) x‖ ^ 2 =
        ‖toEuclideanCLM (𝕜 := ℝ) Q x'‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, ← f.sum_comp]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      congr 1
      simp only [ofLp_toEuclideanCLM, mulVec, dotProduct, submatrix_apply, x',
        Equiv.symm_apply_apply]
      rw [← f.sum_comp]
      simp only [Equiv.symm_apply_apply]
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
  rw [hy_norm, ← hx'_norm]
  exact ContinuousLinearMap.le_opNorm _ x'

private lemma equiv_unitaryGroup {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] (e : ι ≃ κ) {P : Matrix ι ι ℝ} :
    ‖P.submatrix e.symm e.symm‖ = ‖P‖ := by
  rw [cstar_norm_def, cstar_norm_def]
  refine le_antisymm (submatrix_equiv_opNorm_le e P) ?_
  have hrev := submatrix_equiv_opNorm_le e.symm (P.submatrix e.symm e.symm)
  have hsub : (P.submatrix e.symm e.symm).submatrix e.symm.symm e.symm.symm = P := by
    ext i j; simp
  rwa [hsub] at hrev

private lemma quadForm_reindexed {ι κ : Type*} [Fintype ι] [Fintype κ] (e : ι ≃ κ)
    (P : Matrix ι ι ℝ) (x : ι → ℝ) :
    x ⬝ᵥ P *ᵥ x = (x ∘ e.symm) ⬝ᵥ (P.submatrix e.symm e.symm) *ᵥ (x ∘ e.symm) := by
  simp only [dotProduct, mulVec, submatrix_apply, Function.comp_apply]
  rw [← e.sum_comp]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [Equiv.symm_apply_apply]
  congr 1
  rw [← e.sum_comp]
  simp only [Equiv.symm_apply_apply]

private lemma abs_quadForm_le_opNorm_mul_sum_sq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (D : Matrix ι ι ℝ) (u : ι → ℝ) :
    |u ⬝ᵥ D *ᵥ u| ≤ ‖D‖ * (∑ i : ι, (u i) ^ 2) := by
  let uE : EuclideanSpace ℝ ι := WithLp.toLp 2 u
  have hdot : u ⬝ᵥ D *ᵥ u = ⟪uE, toEuclideanCLM (𝕜 := ℝ) D uE⟫_ℝ := by
    simp only [uE, PiLp.inner_apply, RCLike.inner_apply, conj_trivial, dotProduct,
      ofLp_toEuclideanCLM]
    exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
  have hnorm_sq : ‖uE‖ ^ 2 = ∑ i : ι, (u i) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp only [uE, Real.norm_eq_abs, sq_abs]
  rw [hdot, ← hnorm_sq]
  calc |⟪uE, toEuclideanCLM (𝕜 := ℝ) D uE⟫_ℝ|
      ≤ ‖uE‖ * ‖toEuclideanCLM (𝕜 := ℝ) D uE‖ := abs_real_inner_le_norm _ _
    _ ≤ ‖uE‖ * (‖toEuclideanCLM (𝕜 := ℝ) D‖ * ‖uE‖) :=
        mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ uE) (norm_nonneg uE)
    _ = ‖D‖ * ‖uE‖ ^ 2 := by rw [l2_opNorm_toEuclideanCLM]; ring

private lemma norm_inv_eq_inv_eigenvalues₀_last_of_posDef {ι : Type*} [Fintype ι] [DecidableEq ι]
    [Nonempty ι] {P : Matrix ι ι ℝ} (hP : P.PosDef) :
    ‖P⁻¹‖ =
      (hP.isHermitian.eigenvalues₀
        ⟨Fintype.card ι - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩)⁻¹ := by
  set lamMin := hP.isHermitian.eigenvalues₀
    ⟨Fintype.card ι - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩
  have hlam_pos : 0 < lamMin := by
    change 0 < hP.isHermitian.eigenvalues₀ _
    rw [← hP.isHermitian.eigenvalues_apply_equivOfCardEq]
    exact hP.eigenvalues_pos _
  have hdet : IsUnit P.det := P.isUnit_iff_isUnit_det.mp hP.isUnit
  apply le_antisymm
  · rw [cstar_norm_def]
    refine ContinuousLinearMap.opNorm_le_bound _ (inv_nonneg.mpr hlam_pos.le) fun u ↦ ?_
    let v : EuclideanSpace ℝ ι := toEuclideanCLM (𝕜 := ℝ) P⁻¹ u
    have hPv : P.toEuclideanLin v = u := by
      apply WithLp.ofLp_injective 2
      change P *ᵥ (P⁻¹ *ᵥ u.ofLp) = u.ofLp
      rw [mulVec_mulVec, mul_nonsing_inv P hdet, one_mulVec]
    have hlo := hP.posSemidef.eigenvalues₀_last_mul_norm_le_norm_toEuclideanLin v
    have hlo' : lamMin * ‖v‖ ≤ ‖u‖ := by simpa only [hPv, lamMin] using hlo
    exact (le_inv_mul_iff₀ hlam_pos).mpr (by linarith)
  · have hT := isSymmetric_toEuclideanLin_iff.mpr hP.isHermitian
    set b := hT.eigenvectorBasis finrank_euclideanSpace
    set idx : Fin (Fintype.card ι) :=
      ⟨Fintype.card ι - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩
    let u : EuclideanSpace ℝ ι := b idx
    have hu_norm : ‖u‖ = 1 := b.orthonormal.1 idx
    have hu_eig : P.toEuclideanLin u = lamMin • u :=
      hT.apply_eigenvectorBasis finrank_euclideanSpace idx
    have hPinv_u : toEuclideanCLM (𝕜 := ℝ) P⁻¹ u = lamMin⁻¹ • u := by
      apply WithLp.ofLp_injective 2
      have h1 : P *ᵥ u.ofLp = lamMin • u.ofLp := by
        simpa only [toEuclideanLin, toLpLin_apply, WithLp.ofLp_smul] using
          congrArg WithLp.ofLp hu_eig
      calc (toEuclideanCLM (𝕜 := ℝ) P⁻¹ u).ofLp
          = P⁻¹ *ᵥ (lamMin⁻¹ • (P *ᵥ u.ofLp)) := by
            rw [h1, smul_smul, inv_mul_cancel₀ hlam_pos.ne', one_smul]; rfl
        _ = lamMin⁻¹ • u.ofLp := by
            rw [mulVec_smul, mulVec_mulVec, nonsing_inv_mul P hdet, one_mulVec]
    have hatt : ‖toEuclideanCLM (𝕜 := ℝ) P⁻¹ u‖ = lamMin⁻¹ := by
      rw [hPinv_u, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hlam_pos.le), hu_norm, mul_one]
    rw [cstar_norm_def, ← hatt]
    simpa only [hu_norm, mul_one] using
      ContinuousLinearMap.le_opNorm (toEuclideanCLM (𝕜 := ℝ) P⁻¹) u

/-- Perturbation bound on the inverse quadratic form along the range of a singular
positive-semidefinite matrix: if `M, Ξ : Matrix (Fin ℓ) (Fin ℓ) ℝ` are positive semidefinite,
`(M + Ξ).PosDef`, `Set.range M.mulVec = {x | ∀ i ∉ J, x i = 0}`, and
`2 * ‖Ξ‖ * ‖(M.submatrix Subtype.val Subtype.val)⁻¹‖ ≤ 1`, then for every `x` supported on `J`,
`|x ⬝ᵥ (M + Ξ)⁻¹ *ᵥ x - x_J ⬝ᵥ M_J⁻¹ *ᵥ x_J| ≤ 2 * ‖M_J⁻¹‖ ^ 2 * ‖Ξ‖ * ∑ i, (x i) ^ 2`. -/
theorem abs_quadForm_add_inv_sub_le {ℓ : ℕ} {J : Finset (Fin ℓ)}
    {M Ξ : Matrix (Fin ℓ) (Fin ℓ) ℝ} (hM : M.PosSemidef) (hΞ : Ξ.PosSemidef)
    (hMΞ : (M + Ξ).PosDef)
    (hrange : Set.range M.mulVec = {x : Fin ℓ → ℝ | ∀ i ∉ J, x i = 0})
    (hsmall : 2 * ‖Ξ‖ *
      ‖(M.submatrix (Subtype.val : J → Fin ℓ) (Subtype.val : J → Fin ℓ))⁻¹‖ ≤ 1)
    {x : Fin ℓ → ℝ} (hx : ∀ i ∉ J, x i = 0) :
    |x ⬝ᵥ (M + Ξ)⁻¹ *ᵥ x -
        (fun i : J ↦ x i.1) ⬝ᵥ
          (M.submatrix (Subtype.val : J → Fin ℓ) (Subtype.val : J → Fin ℓ))⁻¹ *ᵥ
            (fun i : J ↦ x i.1)| ≤
      2 * ‖(M.submatrix (Subtype.val : J → Fin ℓ) (Subtype.val : J → Fin ℓ))⁻¹‖ ^ 2 *
        ‖Ξ‖ * (∑ i : Fin ℓ, (x i) ^ 2) := by
  obtain ⟨hzero, hMJ_pd⟩ := zero_off_support_and_posDef_of_range_mulVec hM hrange
  set M_J : Matrix J J ℝ := M.submatrix (Subtype.val : J → Fin ℓ) Subtype.val
  set x_J : J → ℝ := fun i ↦ x i.1
  let f : {i : Fin ℓ // i ∈ J} ⊕ {i : Fin ℓ // i ∉ J} ≃ Fin ℓ := Equiv.sumCompl (· ∈ J)
  let e : Fin ℓ ≃ {i : Fin ℓ // i ∈ J} ⊕ {i : Fin ℓ // i ∉ J} := f.symm
  set Ξ₁₁ : Matrix J J ℝ := Ξ.submatrix (Subtype.val : J → Fin ℓ) Subtype.val
  set Ξ₁₂ : Matrix J {i : Fin ℓ // i ∉ J} ℝ := Ξ.submatrix Subtype.val Subtype.val
  set Ξ₂₂ : Matrix {i : Fin ℓ // i ∉ J} {i : Fin ℓ // i ∉ J} ℝ :=
    Ξ.submatrix Subtype.val Subtype.val
  have hΞ_symm : ∀ i j : Fin ℓ, Ξ j i = Ξ i j := fun i j ↦ by
    simpa only [conjTranspose_apply, star_trivial] using hΞ.isHermitian.apply i j
  have hΞ_blocks : Ξ.submatrix f f = fromBlocks Ξ₁₁ Ξ₁₂ Ξ₁₂ᵀ Ξ₂₂ := by
    ext (⟨i, hi⟩ | ⟨i, hi⟩) (⟨j, hj⟩ | ⟨j, hj⟩)
    · rfl
    · rfl
    · simp [f, Ξ₁₂, hΞ_symm j i]
    · rfl
  have hM_blocks : M.submatrix f f = fromBlocks M_J 0 0 0 := by
    ext (⟨i, hi⟩ | ⟨i, hi⟩) (⟨j, hj⟩ | ⟨j, hj⟩)
    · rfl
    · exact hzero i j (Or.inr hj)
    · exact hzero i j (Or.inl hi)
    · exact hzero i j (Or.inl hi)
  have hN_eq : (M + Ξ).submatrix f f = fromBlocks (M_J + Ξ₁₁) Ξ₁₂ Ξ₁₂ᵀ Ξ₂₂ := by
    have hadd : (M + Ξ).submatrix f f = M.submatrix f f + Ξ.submatrix f f := by
      ext i j; rfl
    rw [hadd, hM_blocks, hΞ_blocks, fromBlocks_add]
    simp
  have hN_pd : (fromBlocks (M_J + Ξ₁₁) Ξ₁₂ Ξ₁₂ᵀ Ξ₂₂).PosDef := by
    rw [← hN_eq]
    exact hMΞ.submatrix f.injective
  have hΞ₂₂_pd : Ξ₂₂.PosDef := by
    have hsub := hN_pd.submatrix Sum.inr_injective
    have heq : (fromBlocks (M_J + Ξ₁₁) Ξ₁₂ Ξ₁₂ᵀ Ξ₂₂).submatrix Sum.inr Sum.inr = Ξ₂₂ := rfl
    rwa [heq] at hsub
  have hΞ_block_psd : (fromBlocks Ξ₁₁ Ξ₁₂ Ξ₁₂ᵀ Ξ₂₂).PosSemidef := by
    rw [← hΞ_blocks]
    exact hΞ.submatrix f
  set S : Matrix J J ℝ := Ξ₁₁ - Ξ₁₂ * Ξ₂₂⁻¹ * Ξ₁₂ᵀ
  have hS_norm : ‖S‖ ≤ ‖Ξ‖ := by
    calc ‖S‖ ≤ ‖fromBlocks Ξ₁₁ Ξ₁₂ Ξ₁₂ᵀ Ξ₂₂‖ := l2_opNorm_schurComplement₁₁_le hΞ_block_psd hΞ₂₂_pd
      _ = ‖Ξ.submatrix e.symm e.symm‖ := by rw [← hΞ_blocks]; rfl
      _ = ‖Ξ‖ := equiv_unitaryGroup e
  have hschur_eq : (M_J + Ξ₁₁) - Ξ₁₂ * Ξ₂₂⁻¹ * Ξ₁₂ᵀ = M_J + S := by
    simp only [S]; abel
  have hx_f : x ∘ f = Sum.elim x_J 0 := by
    ext (⟨i, hi⟩ | ⟨i, hi⟩)
    · rfl
    · exact hx i hi
  have hquad_eq : x ⬝ᵥ (M + Ξ)⁻¹ *ᵥ x = x_J ⬝ᵥ (M_J + S)⁻¹ *ᵥ x_J := by
    have hinv_sub : ((M + Ξ)⁻¹).submatrix f f = (fromBlocks (M_J + Ξ₁₁) Ξ₁₂ Ξ₁₂ᵀ Ξ₂₂)⁻¹ := by
      have h1 : ((M + Ξ)⁻¹).submatrix e.symm e.symm = ((M + Ξ).submatrix e.symm e.symm)⁻¹ :=
        (inv_submatrix_equiv (M + Ξ) e.symm e.symm).symm
      exact h1.trans (congrArg Inv.inv hN_eq)
    calc x ⬝ᵥ (M + Ξ)⁻¹ *ᵥ x
        = (x ∘ e.symm) ⬝ᵥ ((M + Ξ)⁻¹.submatrix e.symm e.symm) *ᵥ (x ∘ e.symm) :=
          quadForm_reindexed e (M + Ξ)⁻¹ x
      _ = (Sum.elim x_J 0) ⬝ᵥ (fromBlocks (M_J + Ξ₁₁) Ξ₁₂ Ξ₁₂ᵀ Ξ₂₂)⁻¹ *ᵥ (Sum.elim x_J 0) := by
          change (x ∘ f) ⬝ᵥ ((M + Ξ)⁻¹.submatrix f f) *ᵥ (x ∘ f) = _
          rw [hx_f, hinv_sub]
      _ = x_J ⬝ᵥ ((M_J + Ξ₁₁) - Ξ₁₂ * Ξ₂₂⁻¹ * Ξ₁₂ᵀ)⁻¹ *ᵥ x_J :=
          quadForm_fromBlocks_inv_inl_eq hN_pd x_J
      _ = x_J ⬝ᵥ (M_J + S)⁻¹ *ᵥ x_J := by rw [hschur_eq]
  rw [hquad_eq, ← dotProduct_sub, ← sub_mulVec]
  by_cases hJ_ne : Nonempty J
  · have hprod_le : ‖M_J⁻¹‖ * ‖S‖ ≤ (2 : ℝ)⁻¹ := by
      have h1 : 2 * ‖S‖ * ‖M_J⁻¹‖ ≤ 1 :=
        (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hS_norm zero_le_two) (norm_nonneg _)).trans hsmall
      linarith
    have hprod_lt : ‖M_J⁻¹‖ * ‖S‖ < 1 := by linarith
    obtain ⟨hunit_MS, hMS_inv_norm⟩ := isUnit_add_and_l2_opNorm_inv_le hMJ_pd.isUnit hprod_lt
    have hMS_bound : ‖(M_J + S)⁻¹‖ ≤ 2 * ‖M_J⁻¹‖ := by
      have hden : (2 : ℝ)⁻¹ ≤ 1 - ‖M_J⁻¹‖ * ‖S‖ := by linarith
      calc ‖(M_J + S)⁻¹‖ ≤ ‖M_J⁻¹‖ / (1 - ‖M_J⁻¹‖ * ‖S‖) := hMS_inv_norm
        _ ≤ ‖M_J⁻¹‖ / (2 : ℝ)⁻¹ :=
            div_le_div_of_nonneg_left (norm_nonneg _) (by norm_num) hden
        _ = 2 * ‖M_J⁻¹‖ := by ring
    have hdet_MJ : IsUnit M_J.det := M_J.isUnit_iff_isUnit_det.mp hMJ_pd.isUnit
    have hdet_MS : IsUnit (M_J + S).det := (M_J + S).isUnit_iff_isUnit_det.mp hunit_MS
    have hdiff_id : (M_J + S)⁻¹ - M_J⁻¹ = -(M_J⁻¹ * S * (M_J + S)⁻¹) := by
      have h1 : M_J⁻¹ * (M_J + S) * (M_J + S)⁻¹ = M_J⁻¹ := by
        rw [Matrix.mul_assoc, mul_nonsing_inv (M_J + S) hdet_MS, Matrix.mul_one]
      have h2 : M_J⁻¹ * (M_J + S) * (M_J + S)⁻¹ = (M_J + S)⁻¹ + M_J⁻¹ * S * (M_J + S)⁻¹ := by
        rw [Matrix.mul_add, nonsing_inv_mul M_J hdet_MJ, Matrix.add_mul, Matrix.one_mul]
      have hsum_eq : (M_J + S)⁻¹ + M_J⁻¹ * S * (M_J + S)⁻¹ = M_J⁻¹ := h2.symm.trans h1
      ext i j
      have hij := congrFun (congrFun hsum_eq i) j
      simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply] at hij ⊢
      linarith
    have hdiff_norm : ‖(M_J + S)⁻¹ - M_J⁻¹‖ ≤ 2 * ‖M_J⁻¹‖ ^ 2 * ‖Ξ‖ := by
      rw [hdiff_id, norm_neg]
      calc ‖M_J⁻¹ * S * (M_J + S)⁻¹‖
          ≤ ‖M_J⁻¹ * S‖ * ‖(M_J + S)⁻¹‖ := norm_mul_le _ _
        _ ≤ (‖M_J⁻¹‖ * ‖S‖) * ‖(M_J + S)⁻¹‖ :=
            mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)
        _ ≤ (‖M_J⁻¹‖ * ‖Ξ‖) * (2 * ‖M_J⁻¹‖) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hS_norm (norm_nonneg _)) hMS_bound
              (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))
        _ = 2 * ‖M_J⁻¹‖ ^ 2 * ‖Ξ‖ := by ring
    have hx_norm_le : (∑ i : J, (x_J i) ^ 2) ≤ ∑ i : Fin ℓ, (x i) ^ 2 := by
      rw [Finset.sum_coe_sort J (fun i ↦ (x i) ^ 2)]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ J) fun _ _ _ ↦ sq_nonneg _
    calc |x_J ⬝ᵥ ((M_J + S)⁻¹ - M_J⁻¹) *ᵥ x_J|
        ≤ ‖(M_J + S)⁻¹ - M_J⁻¹‖ * (∑ i : J, (x_J i) ^ 2) :=
          abs_quadForm_le_opNorm_mul_sum_sq _ x_J
      _ ≤ (2 * ‖M_J⁻¹‖ ^ 2 * ‖Ξ‖) * (∑ i : Fin ℓ, (x i) ^ 2) :=
          mul_le_mul hdiff_norm hx_norm_le (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
            (by positivity)
  · rw [not_nonempty_iff] at hJ_ne
    have h0 : x_J ⬝ᵥ ((M_J + S)⁻¹ - M_J⁻¹) *ᵥ x_J = 0 := by
      simp [Subsingleton.elim x_J 0]
    rw [h0, abs_zero]
    positivity

/-- Lower bound on the inverse quadratic form along the complementary coordinates `Jᶜ`: if
`M, Ξ : Matrix (Fin ℓ) (Fin ℓ) ℝ` are positive semidefinite, `(M + Ξ).PosDef`,
`Set.range M.mulVec = {x | ∀ i ∉ J, x i = 0}`, and `0 < ‖Ξ‖`, then for every `x : Fin ℓ → ℝ`,
`(2 * ‖Ξ‖)⁻¹ * (∑ i ∈ Jᶜ, (x i) ^ 2) ≤ x ⬝ᵥ (M + Ξ)⁻¹ *ᵥ x`. -/
theorem quadForm_add_inv_ge_compl {ℓ : ℕ} {J : Finset (Fin ℓ)}
    {M Ξ : Matrix (Fin ℓ) (Fin ℓ) ℝ} (hM : M.PosSemidef) (hΞ : Ξ.PosSemidef)
    (hMΞ : (M + Ξ).PosDef)
    (hrange : Set.range M.mulVec = {x : Fin ℓ → ℝ | ∀ i ∉ J, x i = 0})
    (hΞ_pos : 0 < ‖Ξ‖) (x : Fin ℓ → ℝ) :
    (2 * ‖Ξ‖)⁻¹ * (∑ i ∈ Jᶜ, (x i) ^ 2) ≤ x ⬝ᵥ (M + Ξ)⁻¹ *ᵥ x := by
  obtain ⟨hzero, _⟩ := zero_off_support_and_posDef_of_range_mulVec hM hrange
  set M_J : Matrix J J ℝ := M.submatrix (Subtype.val : J → Fin ℓ) Subtype.val
  let f : {i : Fin ℓ // i ∈ J} ⊕ {i : Fin ℓ // i ∉ J} ≃ Fin ℓ := Equiv.sumCompl (· ∈ J)
  let e : Fin ℓ ≃ {i : Fin ℓ // i ∈ J} ⊕ {i : Fin ℓ // i ∉ J} := f.symm
  set Ξ₁₁ : Matrix J J ℝ := Ξ.submatrix (Subtype.val : J → Fin ℓ) Subtype.val
  set Ξ₁₂ : Matrix J {i : Fin ℓ // i ∉ J} ℝ := Ξ.submatrix Subtype.val Subtype.val
  set Ξ₂₂ : Matrix {i : Fin ℓ // i ∉ J} {i : Fin ℓ // i ∉ J} ℝ :=
    Ξ.submatrix Subtype.val Subtype.val
  have hΞ_symm : ∀ i j : Fin ℓ, Ξ j i = Ξ i j := fun i j ↦ by
    simpa only [conjTranspose_apply, star_trivial] using hΞ.isHermitian.apply i j
  have hΞ_blocks : Ξ.submatrix f f = fromBlocks Ξ₁₁ Ξ₁₂ Ξ₁₂ᵀ Ξ₂₂ := by
    ext (⟨i, hi⟩ | ⟨i, hi⟩) (⟨j, hj⟩ | ⟨j, hj⟩)
    · rfl
    · rfl
    · simp [f, Ξ₁₂, hΞ_symm j i]
    · rfl
  have hM_blocks : M.submatrix f f = fromBlocks M_J 0 0 0 := by
    ext (⟨i, hi⟩ | ⟨i, hi⟩) (⟨j, hj⟩ | ⟨j, hj⟩)
    · rfl
    · exact hzero i j (Or.inr hj)
    · exact hzero i j (Or.inl hi)
    · exact hzero i j (Or.inl hi)
  have hN_eq : (M + Ξ).submatrix f f = fromBlocks (M_J + Ξ₁₁) Ξ₁₂ Ξ₁₂ᵀ Ξ₂₂ := by
    have hadd : (M + Ξ).submatrix f f = M.submatrix f f + Ξ.submatrix f f := by
      ext i j; rfl
    rw [hadd, hM_blocks, hΞ_blocks, fromBlocks_add]
    simp
  have hN_pd : (fromBlocks (M_J + Ξ₁₁) Ξ₁₂ Ξ₁₂ᵀ Ξ₂₂).PosDef := by
    rw [← hN_eq]
    exact hMΞ.submatrix f.injective
  have hΞ₂₂_pd : Ξ₂₂.PosDef := by
    have hsub := hN_pd.submatrix Sum.inr_injective
    have heq : (fromBlocks (M_J + Ξ₁₁) Ξ₁₂ Ξ₁₂ᵀ Ξ₂₂).submatrix Sum.inr Sum.inr = Ξ₂₂ := rfl
    rwa [heq] at hsub
  set x₁ : J → ℝ := fun i ↦ x i.1
  set y₂ : {i : Fin ℓ // i ∉ J} → ℝ := fun i ↦ x i.1
  have hx_f : x ∘ f = Sum.elim x₁ y₂ := by
    ext (⟨i, hi⟩ | ⟨i, hi⟩) <;> rfl
  have hquad_ge : y₂ ⬝ᵥ Ξ₂₂⁻¹ *ᵥ y₂ ≤ x ⬝ᵥ (M + Ξ)⁻¹ *ᵥ x := by
    have hinv_sub : ((M + Ξ)⁻¹).submatrix f f = (fromBlocks (M_J + Ξ₁₁) Ξ₁₂ Ξ₁₂ᵀ Ξ₂₂)⁻¹ := by
      have h1 : ((M + Ξ)⁻¹).submatrix e.symm e.symm = ((M + Ξ).submatrix e.symm e.symm)⁻¹ :=
        (inv_submatrix_equiv (M + Ξ) e.symm e.symm).symm
      exact h1.trans (congrArg Inv.inv hN_eq)
    calc y₂ ⬝ᵥ Ξ₂₂⁻¹ *ᵥ y₂
        ≤ (Sum.elim x₁ y₂) ⬝ᵥ (fromBlocks (M_J + Ξ₁₁) Ξ₁₂ Ξ₁₂ᵀ Ξ₂₂)⁻¹ *ᵥ (Sum.elim x₁ y₂) :=
          diagBlock₂₂_inv_quadForm_le hN_pd x₁ y₂
      _ = (x ∘ e.symm) ⬝ᵥ ((M + Ξ)⁻¹.submatrix e.symm e.symm) *ᵥ (x ∘ e.symm) := by
          change _ = (x ∘ f) ⬝ᵥ ((M + Ξ)⁻¹.submatrix f f) *ᵥ (x ∘ f)
          rw [hx_f, hinv_sub]
      _ = x ⬝ᵥ (M + Ξ)⁻¹ *ᵥ x := (quadForm_reindexed e (M + Ξ)⁻¹ x).symm
  have hΞ₂₂_norm : ‖Ξ₂₂‖ ≤ ‖Ξ‖ := by
    refine l2_opNorm_le_of_posSemidef_quadForm_le hΞ₂₂_pd.posSemidef hΞ fun z ↦ ?_
    let zExt : Fin ℓ → ℝ := fun i ↦ if hi : i ∉ J then z ⟨i, hi⟩ else 0
    refine ⟨zExt, ?_, ?_⟩
    · refine le_of_eq ?_
      have hsum_univ : ∑ j : Fin ℓ, (zExt j) ^ 2 = ∑ j ∈ Jᶜ, (zExt j) ^ 2 := by
        rw [← Finset.sum_subset (Finset.subset_univ Jᶜ)]
        intro j _ hj
        have hjJ : j ∈ J := Finset.notMem_compl.mp hj
        simp [zExt, hjJ]
      have hsum_z : ∑ j ∈ Jᶜ, (zExt j) ^ 2 = ∑ i : {i : Fin ℓ // i ∉ J}, (z i) ^ 2 := by
        rw [Finset.sum_subtype Jᶜ (fun _ ↦ Finset.mem_compl) (fun j ↦ (zExt j) ^ 2)]
        refine Finset.sum_congr rfl fun ⟨i, hi⟩ _ ↦ ?_
        simp [zExt, hi]
      exact hsum_univ.trans hsum_z
    · refine le_of_eq ?_
      rw [quadForm_reindexed e Ξ zExt]
      have hz_f : zExt ∘ f = Sum.elim (0 : J → ℝ) z := by
        ext (⟨i, hi⟩ | ⟨i, hi⟩)
        · simp [f, zExt, hi]
        · simp [f, zExt, hi]
      change _ = (zExt ∘ f) ⬝ᵥ (Ξ.submatrix f f) *ᵥ (zExt ∘ f)
      rw [hz_f, hΞ_blocks, fromBlocks_mulVec, dotProduct_block]
      simp
  have hsum_compl : ∑ i ∈ Jᶜ, (x i) ^ 2 = ∑ i : {i : Fin ℓ // i ∉ J}, (y₂ i) ^ 2 :=
    Finset.sum_subtype Jᶜ (fun _ ↦ Finset.mem_compl) (fun i ↦ (x i) ^ 2)
  rw [hsum_compl]
  refine le_trans ?_ hquad_ge
  by_cases hJc : Nonempty {i : Fin ℓ // i ∉ J}
  · have hΞ₂₂_inv_pd : Ξ₂₂⁻¹.PosDef := posDef_inv_of_posDef hΞ₂₂_pd
    have hnorm_Ξ₂₂ : ‖(Ξ₂₂⁻¹)⁻¹‖ = ‖Ξ₂₂‖ := by
      have hdet : IsUnit Ξ₂₂.det := Ξ₂₂.isUnit_iff_isUnit_det.mp hΞ₂₂_pd.isUnit
      rw [Matrix.inv_eq_right_inv (nonsing_inv_mul Ξ₂₂ hdet)]
    have hinv_lam := norm_inv_eq_inv_eigenvalues₀_last_of_posDef hΞ₂₂_inv_pd
    set lamMin := hΞ₂₂_inv_pd.isHermitian.eigenvalues₀
      ⟨Fintype.card {i : Fin ℓ // i ∉ J} - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩
    have hlam_pos : 0 < lamMin := by
      change 0 < hΞ₂₂_inv_pd.isHermitian.eigenvalues₀ _
      rw [← hΞ₂₂_inv_pd.isHermitian.eigenvalues_apply_equivOfCardEq]
      exact hΞ₂₂_inv_pd.eigenvalues_pos _
    have hΞ₂₂_eq : ‖Ξ₂₂‖ = lamMin⁻¹ := hnorm_Ξ₂₂.symm.trans hinv_lam
    have hlam_ge : ‖Ξ‖⁻¹ ≤ lamMin := by
      have h1 : lamMin⁻¹ ≤ ‖Ξ‖ := hΞ₂₂_eq ▸ hΞ₂₂_norm
      exact (inv_le_comm₀ hlam_pos hΞ_pos).mp h1
    let yE : EuclideanSpace ℝ {i : Fin ℓ // i ∉ J} := WithLp.toLp 2 y₂
    have hray := hΞ₂₂_inv_pd.isHermitian.eigenvalues₀_last_mul_norm_sq_le_inner_toEuclideanLin yE
    have hinner_eq : ⟪yE, Ξ₂₂⁻¹.toEuclideanLin yE⟫_ℝ = y₂ ⬝ᵥ Ξ₂₂⁻¹ *ᵥ y₂ := by
      simp only [yE, PiLp.inner_apply, RCLike.inner_apply, conj_trivial, dotProduct,
        toEuclideanLin, toLpLin_apply]
      exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
    have hnorm_sq : ‖yE‖ ^ 2 = ∑ i : {i : Fin ℓ // i ∉ J}, (y₂ i) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp only [yE, Real.norm_eq_abs, sq_abs]
    have hhalf : (2 * ‖Ξ‖)⁻¹ ≤ lamMin := by
      have h2 : (2 * ‖Ξ‖)⁻¹ ≤ ‖Ξ‖⁻¹ := by
        rw [_root_.mul_inv_rev]
        have hinv_nn : 0 ≤ ‖Ξ‖⁻¹ := inv_nonneg.mpr hΞ_pos.le
        linarith
      exact h2.trans hlam_ge
    rw [← hnorm_sq, ← hinner_eq]
    exact (mul_le_mul_of_nonneg_right hhalf (sq_nonneg _)).trans hray
  · rw [not_nonempty_iff] at hJc
    have hy0 : y₂ = 0 := Subsingleton.elim _ _
    simp [hy0]

/-- Eigenvalue-stated wrapper for singular-plus-perturbation inverse quadratic bounds when
`[Nonempty J]`: assuming `‖Ξ‖ ≤ λ_min(M_J) / 2`, we obtain both the quadratic-form perturbation
bound on `range M` and (when `0 < ‖Ξ‖`) the complementary lower bound on `Jᶜ`. -/
theorem singular_perturbation_quadForm_bounds_of_le_eigenvalues₀_last {ℓ : ℕ}
    {J : Finset (Fin ℓ)} [Nonempty J] {M Ξ : Matrix (Fin ℓ) (Fin ℓ) ℝ}
    (hM : M.PosSemidef) (hΞ : Ξ.PosSemidef) (hMΞ : (M + Ξ).PosDef)
    (hrange : Set.range M.mulVec = {x : Fin ℓ → ℝ | ∀ i ∉ J, x i = 0})
    (hsmall : ‖Ξ‖ ≤
      ((hM.submatrix (Subtype.val : J → Fin ℓ)).isHermitian.eigenvalues₀
        ⟨Fintype.card J - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩) / 2) :
    (∀ x : Fin ℓ → ℝ, (∀ i ∉ J, x i = 0) →
      |x ⬝ᵥ (M + Ξ)⁻¹ *ᵥ x -
          (fun i : J ↦ x i.1) ⬝ᵥ
            (M.submatrix (Subtype.val : J → Fin ℓ) (Subtype.val : J → Fin ℓ))⁻¹ *ᵥ
              (fun i : J ↦ x i.1)| ≤
        2 * ‖(M.submatrix (Subtype.val : J → Fin ℓ) (Subtype.val : J → Fin ℓ))⁻¹‖ ^ 2 *
          ‖Ξ‖ * (∑ i : Fin ℓ, (x i) ^ 2)) ∧
    (0 < ‖Ξ‖ → ∀ x : Fin ℓ → ℝ,
      (2 * ‖Ξ‖)⁻¹ * (∑ i ∈ Jᶜ, (x i) ^ 2) ≤ x ⬝ᵥ (M + Ξ)⁻¹ *ᵥ x) := by
  obtain ⟨_, hMJ_pd⟩ := zero_off_support_and_posDef_of_range_mulVec hM hrange
  have hinv_norm := norm_inv_eq_inv_eigenvalues₀_last_of_posDef hMJ_pd
  set lamMin := (hM.submatrix (Subtype.val : J → Fin ℓ)).isHermitian.eigenvalues₀
    ⟨Fintype.card J - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩
  have hlam_pos : 0 < lamMin := by
    rw [show lamMin = hMJ_pd.isHermitian.eigenvalues₀
        ⟨Fintype.card J - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ from rfl,
      ← hMJ_pd.isHermitian.eigenvalues_apply_equivOfCardEq]
    exact hMJ_pd.eigenvalues_pos _
  have hsmall_norm : 2 * ‖Ξ‖ *
      ‖(M.submatrix (Subtype.val : J → Fin ℓ) (Subtype.val : J → Fin ℓ))⁻¹‖ ≤ 1 := by
    rw [hinv_norm]
    calc 2 * ‖Ξ‖ * lamMin⁻¹ ≤ 2 * (lamMin / 2) * lamMin⁻¹ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsmall zero_le_two)
            (inv_nonneg.mpr hlam_pos.le)
      _ = lamMin * lamMin⁻¹ := by ring
      _ = 1 := mul_inv_cancel₀ hlam_pos.ne'
  exact ⟨fun x hx ↦ abs_quadForm_add_inv_sub_le hM hΞ hMΞ hrange hsmall_norm hx,
    fun hpos x ↦ quadForm_add_inv_ge_compl hM hΞ hMΞ hrange hpos x⟩

end SingularPerturbation

end Papers.arxiv_2603_27414
