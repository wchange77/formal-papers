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

public import PaperLib.Analysis.Matrix.SpectralPseudoinverse
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.RowCol
public import Papers.arxiv_2603_27414.CoordSupport

import Mathlib.LinearAlgebra.Matrix.SchurComplement
import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm
import TauCeti.Analysis.Matrix.PosDef
import TauCeti.LinearAlgebra.Matrix.SchurComplement

/-!
# Schur Complement Quadratic Bounds and Semidefinite Epigraph Block Equivalence

Schur complement definiteness, quadratic-form inequalities, Euclidean operator-norm contraction,
inverse block-slice equalities, inverse diagonal-block lower bounds, counterexample to global
inverse Schur-complement lower bounds, and the semidefinite-programming epigraph block
characterization for Multiple-Prediction-Powered Inference (`arXiv:2603.27414v1`).

## Main declarations

* `Papers.arxiv_2603_27414.posSemidef_schurComplement₁₁`,
  `Papers.arxiv_2603_27414.schurComplement₁₁_quadForm_le`,
  `Papers.arxiv_2603_27414.posDef_schurComplement₁₁`,
  `Papers.arxiv_2603_27414.l2_opNorm_le_of_posSemidef_quadForm_le`,
  `Papers.arxiv_2603_27414.l2_opNorm_schurComplement₁₁_le`.
* `Papers.arxiv_2603_27414.quadForm_fromBlocks_inv_inl_eq`,
  `Papers.arxiv_2603_27414.quadForm_fromBlocks_inv_inr_eq`,
  `Papers.arxiv_2603_27414.diagBlock₂₂_inv_quadForm_le`,
  `Papers.arxiv_2603_27414.diagBlock₁₁_inv_quadForm_le`,
  `Papers.arxiv_2603_27414.exists_schurComplement_inv_quadForm_counterexample`.
* `Papers.arxiv_2603_27414.sdpBlock_posSemidef_iff`.

## Source correspondence

* `sections/appendix/proofs.tex`: `\label{lemma:schur}`.
* `sections/appendix/computational.tex` and `sections/appendix/algorithm.tex`: SDP block
  equivalence.

## Formalization Notes

* In `sections/appendix/proofs.tex`, `\label{lemma:schur}` (line 607) in `arXiv:2603.27414v1`,
  the global inverse quadratic-form lower bound over all `(x, y)` holds for the inverse diagonal
  blocks `A⁻¹` on `x` (`diagBlock₁₁_inv_quadForm_le`) and `D⁻¹` on `y`
  (`diagBlock₂₂_inv_quadForm_le`), whereas the inverse Schur complements `(A - B D⁻¹ Bᵀ)⁻¹` and
  `(D - Bᵀ A⁻¹ B)⁻¹` give exact equalities on the coordinate slices `y = 0`
  (`quadForm_fromBlocks_inv_inl_eq`) and `x = 0` (`quadForm_fromBlocks_inv_inr_eq`) and do not hold
  globally over `(x, y)` (`exists_schurComplement_inv_quadForm_counterexample`).
-/

public section

namespace Papers.arxiv_2603_27414

open Matrix
open scoped Matrix.Norms.L2Operator InnerProductSpace

/-! ### 3. Properties of the Schur complement -/

section SchurComplement

private lemma dotProduct_transpose_mulVec {ι κ : Type*} [Fintype ι] [Fintype κ]
    (x : ι → ℝ) (M : Matrix ι κ ℝ) (y : κ → ℝ) :
    x ⬝ᵥ (M *ᵥ y) = (Mᵀ *ᵥ x) ⬝ᵥ y := by
  simp only [dotProduct, mulVec, transpose_apply, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring

private lemma quadForm_fromBlocks_decomp {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    {A : Matrix α α ℝ} {B : Matrix α β ℝ}
    {D : Matrix β β ℝ} (hD : D.PosDef) (x : α → ℝ) (y : β → ℝ) :
    (Sum.elim x y) ⬝ᵥ (fromBlocks A B Bᵀ D) *ᵥ (Sum.elim x y) =
      x ⬝ᵥ (A - B * D⁻¹ * Bᵀ) *ᵥ x +
        (D⁻¹ *ᵥ (Bᵀ *ᵥ x) + y) ⬝ᵥ D *ᵥ (D⁻¹ *ᵥ (Bᵀ *ᵥ x) + y) := by
  have hdet : IsUnit D.det := D.isUnit_iff_isUnit_det.mp hD.isUnit
  have hH_D : Dᵀ = D := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using hD.isHermitian.eq
  set u := D⁻¹ *ᵥ (Bᵀ *ᵥ x)
  have hDu : D *ᵥ u = Bᵀ *ᵥ x := by
    rw [mulVec_mulVec, mul_nonsing_inv D hdet, one_mulVec]
  have h1 : x ⬝ᵥ B *ᵥ y = u ⬝ᵥ D *ᵥ y := by
    calc x ⬝ᵥ B *ᵥ y = (Bᵀ *ᵥ x) ⬝ᵥ y := dotProduct_transpose_mulVec x B y
      _ = (D *ᵥ u) ⬝ᵥ y := by rw [hDu]
      _ = (Dᵀ *ᵥ u) ⬝ᵥ y := by rw [hH_D]
      _ = u ⬝ᵥ D *ᵥ y := (dotProduct_transpose_mulVec u D y).symm
  have h2 : y ⬝ᵥ Bᵀ *ᵥ x = y ⬝ᵥ D *ᵥ u := by rw [hDu]
  have h3 : u ⬝ᵥ D *ᵥ u = x ⬝ᵥ (B * D⁻¹ * Bᵀ) *ᵥ x := by
    calc u ⬝ᵥ D *ᵥ u = (D⁻¹ *ᵥ (Bᵀ *ᵥ x)) ⬝ᵥ (Bᵀ *ᵥ x) := by rw [hDu]
      _ = (Bᵀ *ᵥ x) ⬝ᵥ (D⁻¹ *ᵥ (Bᵀ *ᵥ x)) := dotProduct_comm _ _
      _ = x ⬝ᵥ (B *ᵥ (D⁻¹ *ᵥ (Bᵀ *ᵥ x))) := (dotProduct_transpose_mulVec x B _).symm
      _ = x ⬝ᵥ (B * D⁻¹ * Bᵀ) *ᵥ x := by simp only [mulVec_mulVec, Matrix.mul_assoc]
  have hsub : x ⬝ᵥ (A - B * D⁻¹ * Bᵀ) *ᵥ x = x ⬝ᵥ A *ᵥ x - x ⬝ᵥ (B * D⁻¹ * Bᵀ) *ᵥ x := by
    rw [sub_mulVec, dotProduct_sub]
  have hadd : (u + y) ⬝ᵥ D *ᵥ (u + y) =
      u ⬝ᵥ D *ᵥ u + u ⬝ᵥ D *ᵥ y + y ⬝ᵥ D *ᵥ u + y ⬝ᵥ D *ᵥ y := by
    rw [mulVec_add, dotProduct_add, add_dotProduct, add_dotProduct]
    ring
  rw [fromBlocks_mulVec, dotProduct_block]
  simp only [Sum.elim_comp_inl, Sum.elim_comp_inr, dotProduct_add, h1, h2, hsub, hadd, h3]
  ring

/-- For a positive-semidefinite block matrix `N = fromBlocks A B Bᵀ D` with positive-definite
bottom-right block `D`, the Schur complement `A - B * D⁻¹ * Bᵀ` is positive semidefinite. -/
theorem posSemidef_schurComplement₁₁ {α β : Type*} [Finite α] [Fintype β] [DecidableEq β]
    {A : Matrix α α ℝ} {B : Matrix α β ℝ} {D : Matrix β β ℝ}
    (hN : (fromBlocks A B Bᵀ D).PosSemidef) (hD : D.PosDef) :
    (A - B * D⁻¹ * Bᵀ).PosSemidef := by
  classical
  let _ := Fintype.ofFinite α
  have hN' : (fromBlocks A B Bᴴ D).PosSemidef := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using hN
  rw [posSemidef_fromBlocks_iff_hermitianPseudoInverse₂₂] at hN'
  simpa only [hermitianPseudoInverse_of_posDef hD, conjTranspose_eq_transpose_of_trivial]
    using hN'.2.2

/-- Quadratic-form lower bound for the Schur complement `A - B * D⁻¹ * Bᵀ`: when `D` is positive
definite, `x ⬝ᵥ (A - B * D⁻¹ * Bᵀ) *ᵥ x ≤ (Sum.elim x y) ⬝ᵥ (fromBlocks A B Bᵀ D) *ᵥ (Sum.elim x y)`
for all `x : α → ℝ` and `y : β → ℝ`. -/
theorem schurComplement₁₁_quadForm_le {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    {A : Matrix α α ℝ} {B : Matrix α β ℝ} {D : Matrix β β ℝ}
    (_hN : (fromBlocks A B Bᵀ D).PosSemidef) (hD : D.PosDef) (x : α → ℝ) (y : β → ℝ) :
    x ⬝ᵥ (A - B * D⁻¹ * Bᵀ) *ᵥ x ≤
      (Sum.elim x y) ⬝ᵥ (fromBlocks A B Bᵀ D) *ᵥ (Sum.elim x y) := by
  rw [quadForm_fromBlocks_decomp hD x y]
  exact le_add_of_nonneg_right (hD.posSemidef.dotProduct_mulVec_nonneg _)

/-- For a positive-definite block matrix `fromBlocks A B Bᵀ D`, the Schur complement
`A - B * D⁻¹ * Bᵀ` is positive definite. -/
theorem posDef_schurComplement₁₁ {α β : Type*} [Finite α] [Fintype β] [DecidableEq β]
    {A : Matrix α α ℝ} {B : Matrix α β ℝ} {D : Matrix β β ℝ}
    (hN : (fromBlocks A B Bᵀ D).PosDef) :
    (A - B * D⁻¹ * Bᵀ).PosDef := by
  classical
  let _ := Fintype.ofFinite α
  have hD : D.PosDef := by
    have hsub := hN.submatrix Sum.inr_injective
    have heq : (fromBlocks A B Bᵀ D).submatrix Sum.inr Sum.inr = D := rfl
    rwa [heq] at hsub
  have hS_psd := posSemidef_schurComplement₁₁ hN.posSemidef hD
  rw [posDef_iff_dotProduct_mulVec]
  refine ⟨hS_psd.isHermitian, fun x hx ↦ ?_⟩
  simp only [star_trivial]
  let y : β → ℝ := -(D⁻¹ *ᵥ (Bᵀ *ᵥ x))
  have hxy_ne : Sum.elim x y ≠ 0 := by
    intro h0
    apply hx
    ext i
    exact congrFun h0 (Sum.inl i)
  have hpos := hN.dotProduct_mulVec_pos hxy_ne
  simp only [star_trivial] at hpos
  rw [quadForm_fromBlocks_decomp hD x y] at hpos
  simpa [y] using hpos

/-- Operator-norm comparison for positive-semidefinite matrices from quadratic-form domination. -/
theorem l2_opNorm_le_of_posSemidef_quadForm_le {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] {S : Matrix ι ι ℝ} {N : Matrix κ κ ℝ}
    (hS : S.PosSemidef) (_hN : N.PosSemidef)
    (hbound : ∀ x : ι → ℝ, ∃ z : κ → ℝ,
      (∑ j : κ, (z j) ^ 2) ≤ (∑ i : ι, (x i) ^ 2) ∧ x ⬝ᵥ S *ᵥ x ≤ z ⬝ᵥ N *ᵥ z) :
    ‖S‖ ≤ ‖N‖ := by
  by_cases hι : Nonempty ι
  · rw [hS.l2_opNorm_eq_eigenvalues₀_zero]
    have hT := isSymmetric_toEuclideanLin_iff.mpr hS.isHermitian
    set b := hT.eigenvectorBasis finrank_euclideanSpace
    set idx : Fin (Fintype.card ι) := ⟨0, Fintype.card_pos⟩
    let u : EuclideanSpace ℝ ι := b idx
    have hu_norm : ‖u‖ = 1 := b.orthonormal.1 idx
    have hu_sq : ∑ i : ι, (u.ofLp i) ^ 2 = 1 := by
      have h := EuclideanSpace.norm_sq_eq u
      rw [hu_norm, one_pow] at h
      simpa only [Real.norm_eq_abs, sq_abs] using h.symm
    have hu_eig : S.toEuclideanLin u = hS.isHermitian.eigenvalues₀ idx • u :=
      hT.apply_eigenvectorBasis finrank_euclideanSpace idx
    have hu_quad : u.ofLp ⬝ᵥ S *ᵥ u.ofLp = hS.isHermitian.eigenvalues₀ idx := by
      have hinner : ⟪u, S.toEuclideanLin u⟫_ℝ = hS.isHermitian.eigenvalues₀ idx := by
        rw [hu_eig, real_inner_smul_right, real_inner_self_eq_norm_sq, hu_norm, one_pow, mul_one]
      have hdot : ⟪u, S.toEuclideanLin u⟫_ℝ = u.ofLp ⬝ᵥ S *ᵥ u.ofLp := by
        simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, dotProduct,
          toEuclideanLin, toLpLin_apply]
        exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
      exact hdot.symm.trans hinner
    obtain ⟨z, hz_sq, hz_le⟩ := hbound u.ofLp
    rw [hu_sq] at hz_sq
    let zE : EuclideanSpace ℝ κ := WithLp.toLp 2 z
    have hzE_norm_sq : ‖zE‖ ^ 2 ≤ 1 := by
      rw [EuclideanSpace.norm_sq_eq]
      simpa only [zE, Real.norm_eq_abs, sq_abs] using hz_sq
    have hz_quad : z ⬝ᵥ N *ᵥ z ≤ ‖N‖ := by
      have hdot : z ⬝ᵥ N *ᵥ z = ⟪zE, toEuclideanCLM (𝕜 := ℝ) N zE⟫_ℝ := by
        simp only [zE, PiLp.inner_apply, RCLike.inner_apply, conj_trivial, dotProduct,
          ofLp_toEuclideanCLM]
        exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
      rw [hdot]
      calc ⟪zE, toEuclideanCLM (𝕜 := ℝ) N zE⟫_ℝ
          ≤ ‖zE‖ * ‖toEuclideanCLM (𝕜 := ℝ) N zE‖ := real_inner_le_norm _ _
        _ ≤ ‖zE‖ * (‖toEuclideanCLM (𝕜 := ℝ) N‖ * ‖zE‖) :=
            mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ zE) (norm_nonneg zE)
        _ = ‖N‖ * ‖zE‖ ^ 2 := by rw [l2_opNorm_toEuclideanCLM]; ring
        _ ≤ ‖N‖ * 1 := mul_le_mul_of_nonneg_left hzE_norm_sq (norm_nonneg N)
        _ = ‖N‖ := mul_one _
    exact (hu_quad.symm.trans_le hz_le).trans hz_quad
  · rw [not_nonempty_iff] at hι
    have hS0 : ‖S‖ = 0 := by
      rw [cstar_norm_def]
      refine le_antisymm (ContinuousLinearMap.opNorm_le_bound _ le_rfl fun x ↦ ?_) (norm_nonneg _)
      simp [Subsingleton.elim x 0]
    rw [hS0]
    exact norm_nonneg N

/-- Euclidean `ℓ₂` operator-norm bound for the Schur complement: if `N = fromBlocks A B Bᵀ D` is
positive semidefinite and `D` is positive definite, then `‖A - B * D⁻¹ * Bᵀ‖ ≤ ‖N‖`. -/
theorem l2_opNorm_schurComplement₁₁_le {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] {A : Matrix α α ℝ} {B : Matrix α β ℝ} {D : Matrix β β ℝ}
    (hN : (fromBlocks A B Bᵀ D).PosSemidef) (hD : D.PosDef) :
    ‖A - B * D⁻¹ * Bᵀ‖ ≤ ‖fromBlocks A B Bᵀ D‖ := by
  refine l2_opNorm_le_of_posSemidef_quadForm_le (posSemidef_schurComplement₁₁ hN hD) hN fun x ↦
    ⟨Sum.elim x 0, ?_, schurComplement₁₁_quadForm_le hN hD x 0⟩
  simp [Fintype.sum_sum_type]

/-- Exact coordinate-slice identity for the block inverse quadratic form: for positive-definite
`N = fromBlocks A B Bᵀ D` and any `x : α → ℝ`,
`(Sum.elim x 0) ⬝ᵥ N⁻¹ *ᵥ (Sum.elim x 0) = x ⬝ᵥ (A - B * D⁻¹ * Bᵀ)⁻¹ *ᵥ x`. -/
theorem quadForm_fromBlocks_inv_inl_eq {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] {A : Matrix α α ℝ} {B : Matrix α β ℝ} {D : Matrix β β ℝ}
    (hN : (fromBlocks A B Bᵀ D).PosDef) (x : α → ℝ) :
    (Sum.elim x 0) ⬝ᵥ (fromBlocks A B Bᵀ D)⁻¹ *ᵥ (Sum.elim x 0) =
      x ⬝ᵥ (A - B * D⁻¹ * Bᵀ)⁻¹ *ᵥ x := by
  have hD : D.PosDef := by
    have hsub := hN.submatrix Sum.inr_injective
    have heq : (fromBlocks A B Bᵀ D).submatrix Sum.inr Sum.inr = D := rfl
    rwa [heq] at hsub
  have hS : (A - B * D⁻¹ * Bᵀ).PosDef := posDef_schurComplement₁₁ hN
  let iD : Invertible D := hD.isUnit.invertible
  have hS_eq : A - B * ⅟D * Bᵀ = A - B * D⁻¹ * Bᵀ := by rw [invOf_eq_nonsing_inv]
  let iS : Invertible (A - B * ⅟D * Bᵀ) := hS_eq.symm ▸ hS.isUnit.invertible
  let iN : Invertible (fromBlocks A B Bᵀ D) := hN.isUnit.invertible
  have hinv : (fromBlocks A B Bᵀ D)⁻¹ =
      fromBlocks (A - B * D⁻¹ * Bᵀ)⁻¹ (-((A - B * D⁻¹ * Bᵀ)⁻¹ * B * D⁻¹))
        (-(D⁻¹ * Bᵀ * (A - B * D⁻¹ * Bᵀ)⁻¹))
        (D⁻¹ + D⁻¹ * Bᵀ * (A - B * D⁻¹ * Bᵀ)⁻¹ * B * D⁻¹) := by
    have h := invOf_fromBlocks₂₂_eq A B Bᵀ D
    simpa only [invOf_eq_nonsing_inv] using h
  rw [hinv, fromBlocks_mulVec, dotProduct_block]
  simp

/-- Exact complementary coordinate-slice identity for the block inverse quadratic form: for
positive-definite `N = fromBlocks A B Bᵀ D` and any `y : β → ℝ`,
`(Sum.elim 0 y) ⬝ᵥ N⁻¹ *ᵥ (Sum.elim 0 y) = y ⬝ᵥ (D - Bᵀ * A⁻¹ * B)⁻¹ *ᵥ y`. -/
theorem quadForm_fromBlocks_inv_inr_eq {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] {A : Matrix α α ℝ} {B : Matrix α β ℝ} {D : Matrix β β ℝ}
    (hN : (fromBlocks A B Bᵀ D).PosDef) (y : β → ℝ) :
    (Sum.elim 0 y) ⬝ᵥ (fromBlocks A B Bᵀ D)⁻¹ *ᵥ (Sum.elim 0 y) =
      y ⬝ᵥ (D - Bᵀ * A⁻¹ * B)⁻¹ *ᵥ y := by
  have hA : A.PosDef := by
    have hsub := hN.submatrix Sum.inl_injective
    have heq : (fromBlocks A B Bᵀ D).submatrix Sum.inl Sum.inl = A := rfl
    rwa [heq] at hsub
  have hswap : (fromBlocks D Bᵀ (Bᵀ)ᵀ A).PosDef := by
    have h := hN.submatrix (Equiv.sumComm β α).injective
    simpa only [Equiv.sumComm_apply, fromBlocks_submatrix_sum_swap_sum_swap, transpose_transpose]
      using h
  have hS₂ : (D - Bᵀ * A⁻¹ * B).PosDef := by
    simpa only [transpose_transpose] using posDef_schurComplement₁₁ hswap
  let iA : Invertible A := hA.isUnit.invertible
  have hS₂_eq : D - Bᵀ * ⅟A * B = D - Bᵀ * A⁻¹ * B := by rw [invOf_eq_nonsing_inv]
  let iS₂ : Invertible (D - Bᵀ * ⅟A * B) := hS₂_eq.symm ▸ hS₂.isUnit.invertible
  let iN : Invertible (fromBlocks A B Bᵀ D) := hN.isUnit.invertible
  have hinv : (fromBlocks A B Bᵀ D)⁻¹ =
      fromBlocks (A⁻¹ + A⁻¹ * B * (D - Bᵀ * A⁻¹ * B)⁻¹ * Bᵀ * A⁻¹)
        (-(A⁻¹ * B * (D - Bᵀ * A⁻¹ * B)⁻¹))
        (-((D - Bᵀ * A⁻¹ * B)⁻¹ * Bᵀ * A⁻¹)) (D - Bᵀ * A⁻¹ * B)⁻¹ := by
    have h := invOf_fromBlocks₁₁_eq A B Bᵀ D
    simpa only [invOf_eq_nonsing_inv] using h
  rw [hinv, fromBlocks_mulVec, dotProduct_block]
  simp

/-- Global inverse quadratic-form lower bound on the second coordinate block: for positive-definite
`N = fromBlocks A B Bᵀ D` and all `x : α → ℝ`, `y : β → ℝ`,
`y ⬝ᵥ D⁻¹ *ᵥ y ≤ (Sum.elim x y) ⬝ᵥ N⁻¹ *ᵥ (Sum.elim x y)`. -/
theorem diagBlock₂₂_inv_quadForm_le {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] {A : Matrix α α ℝ} {B : Matrix α β ℝ} {D : Matrix β β ℝ}
    (hN : (fromBlocks A B Bᵀ D).PosDef) (x : α → ℝ) (y : β → ℝ) :
    y ⬝ᵥ D⁻¹ *ᵥ y ≤ (Sum.elim x y) ⬝ᵥ (fromBlocks A B Bᵀ D)⁻¹ *ᵥ (Sum.elim x y) := by
  have hD : D.PosDef := by
    have hsub := hN.submatrix Sum.inr_injective
    have heq : (fromBlocks A B Bᵀ D).submatrix Sum.inr Sum.inr = D := rfl
    rwa [heq] at hsub
  have hS : (A - B * D⁻¹ * Bᵀ).PosDef := posDef_schurComplement₁₁ hN
  let iD : Invertible D := hD.isUnit.invertible
  have hS_eq : A - B * ⅟D * Bᵀ = A - B * D⁻¹ * Bᵀ := by rw [invOf_eq_nonsing_inv]
  let iS : Invertible (A - B * ⅟D * Bᵀ) := hS_eq.symm ▸ hS.isUnit.invertible
  let iN : Invertible (fromBlocks A B Bᵀ D) := hN.isUnit.invertible
  set S := A - B * D⁻¹ * Bᵀ
  have hinv : (fromBlocks A B Bᵀ D)⁻¹ =
      fromBlocks S⁻¹ (-(S⁻¹ * B * D⁻¹)) (-(D⁻¹ * Bᵀ * S⁻¹))
        (D⁻¹ + D⁻¹ * Bᵀ * S⁻¹ * B * D⁻¹) := by
    have h := invOf_fromBlocks₂₂_eq A B Bᵀ D
    simpa only [invOf_eq_nonsing_inv, S] using h
  have hSinv_pd : S⁻¹.PosDef := posDef_inv_of_posDef hS
  have hH_Dinv : D⁻¹ᵀ = D⁻¹ := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using
      (posDef_inv_of_posDef hD).isHermitian.eq
  set v : α → ℝ := B *ᵥ (D⁻¹ *ᵥ y)
  have hdecomp : (Sum.elim x y) ⬝ᵥ (fromBlocks A B Bᵀ D)⁻¹ *ᵥ (Sum.elim x y) =
      y ⬝ᵥ D⁻¹ *ᵥ y + (x - v) ⬝ᵥ S⁻¹ *ᵥ (x - v) := by
    have h1 : x ⬝ᵥ (-(S⁻¹ * B * D⁻¹)) *ᵥ y = -(x ⬝ᵥ S⁻¹ *ᵥ v) := by
      simp only [neg_mulVec, dotProduct_neg, v, mulVec_mulVec, Matrix.mul_assoc]
    have h2 : y ⬝ᵥ (-(D⁻¹ * Bᵀ * S⁻¹)) *ᵥ x = -(v ⬝ᵥ S⁻¹ *ᵥ x) := by
      simp only [neg_mulVec, dotProduct_neg]
      congr 1
      calc y ⬝ᵥ (D⁻¹ * Bᵀ * S⁻¹) *ᵥ x
          = y ⬝ᵥ (D⁻¹ *ᵥ (Bᵀ *ᵥ (S⁻¹ *ᵥ x))) := by simp only [mulVec_mulVec, Matrix.mul_assoc]
        _ = (D⁻¹ᵀ *ᵥ y) ⬝ᵥ (Bᵀ *ᵥ (S⁻¹ *ᵥ x)) := dotProduct_transpose_mulVec y D⁻¹ _
        _ = (D⁻¹ *ᵥ y) ⬝ᵥ (Bᵀ *ᵥ (S⁻¹ *ᵥ x)) := by rw [hH_Dinv]
        _ = ((Bᵀ)ᵀ *ᵥ (D⁻¹ *ᵥ y)) ⬝ᵥ (S⁻¹ *ᵥ x) := dotProduct_transpose_mulVec _ Bᵀ _
        _ = v ⬝ᵥ S⁻¹ *ᵥ x := by rw [transpose_transpose]
    have h3 : y ⬝ᵥ (D⁻¹ * Bᵀ * S⁻¹ * B * D⁻¹) *ᵥ y = v ⬝ᵥ S⁻¹ *ᵥ v := by
      calc y ⬝ᵥ (D⁻¹ * Bᵀ * S⁻¹ * B * D⁻¹) *ᵥ y
          = y ⬝ᵥ (D⁻¹ *ᵥ (Bᵀ *ᵥ (S⁻¹ *ᵥ v))) := by
            simp only [v, mulVec_mulVec, Matrix.mul_assoc]
        _ = (D⁻¹ᵀ *ᵥ y) ⬝ᵥ (Bᵀ *ᵥ (S⁻¹ *ᵥ v)) := dotProduct_transpose_mulVec y D⁻¹ _
        _ = (D⁻¹ *ᵥ y) ⬝ᵥ (Bᵀ *ᵥ (S⁻¹ *ᵥ v)) := by rw [hH_Dinv]
        _ = ((Bᵀ)ᵀ *ᵥ (D⁻¹ *ᵥ y)) ⬝ᵥ (S⁻¹ *ᵥ v) := dotProduct_transpose_mulVec _ Bᵀ _
        _ = v ⬝ᵥ S⁻¹ *ᵥ v := by rw [transpose_transpose]
    have h4 : (x - v) ⬝ᵥ S⁻¹ *ᵥ (x - v) =
        x ⬝ᵥ S⁻¹ *ᵥ x - x ⬝ᵥ S⁻¹ *ᵥ v - v ⬝ᵥ S⁻¹ *ᵥ x + v ⬝ᵥ S⁻¹ *ᵥ v := by
      rw [mulVec_sub, dotProduct_sub, sub_dotProduct, sub_dotProduct]
      ring
    rw [hinv, fromBlocks_mulVec, dotProduct_block]
    simp only [Sum.elim_comp_inl, Sum.elim_comp_inr, add_mulVec, dotProduct_add, h1, h2, h3, h4]
    ring
  rw [hdecomp]
  exact le_add_of_nonneg_right (hSinv_pd.posSemidef.dotProduct_mulVec_nonneg _)

/-- Global inverse quadratic-form lower bound on the first coordinate block: for positive-definite
`N = fromBlocks A B Bᵀ D` and all `x : α → ℝ`, `y : β → ℝ`,
`x ⬝ᵥ A⁻¹ *ᵥ x ≤ (Sum.elim x y) ⬝ᵥ N⁻¹ *ᵥ (Sum.elim x y)`. -/
theorem diagBlock₁₁_inv_quadForm_le {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] {A : Matrix α α ℝ} {B : Matrix α β ℝ} {D : Matrix β β ℝ}
    (hN : (fromBlocks A B Bᵀ D).PosDef) (x : α → ℝ) (y : β → ℝ) :
    x ⬝ᵥ A⁻¹ *ᵥ x ≤ (Sum.elim x y) ⬝ᵥ (fromBlocks A B Bᵀ D)⁻¹ *ᵥ (Sum.elim x y) := by
  let e := Equiv.sumComm β α
  have hswap : (fromBlocks D Bᵀ (Bᵀ)ᵀ A).PosDef := by
    have h := hN.submatrix e.injective
    simpa only [e, Equiv.sumComm_apply, fromBlocks_submatrix_sum_swap_sum_swap, transpose_transpose]
      using h
  have hle := diagBlock₂₂_inv_quadForm_le hswap y x
  have hinv_swap : (fromBlocks D Bᵀ (Bᵀ)ᵀ A)⁻¹ = (fromBlocks A B Bᵀ D)⁻¹.submatrix e e := by
    have hmat : fromBlocks D Bᵀ (Bᵀ)ᵀ A = (fromBlocks A B Bᵀ D).submatrix e e := by
      ext (i | i) (j | j) <;> rfl
    rw [hmat, inv_submatrix_equiv]
  rw [hinv_swap] at hle
  refine hle.trans_eq ?_
  have helim : (fun i : α ⊕ β ↦ Sum.elim y x (e.symm i)) = Sum.elim x y := by
    ext (i | j) <;> rfl
  calc (Sum.elim y x) ⬝ᵥ ((fromBlocks A B Bᵀ D)⁻¹.submatrix e e) *ᵥ (Sum.elim y x)
      = (fun i ↦ Sum.elim y x (e.symm i)) ⬝ᵥ
          (fromBlocks A B Bᵀ D)⁻¹ *ᵥ (fun i ↦ Sum.elim y x (e.symm i)) := by
        simp only [dotProduct, mulVec, submatrix_apply]
        rw [← e.sum_comp]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp only [Equiv.symm_apply_apply]
        congr 1
        rw [← e.sum_comp]
        simp only [Equiv.symm_apply_apply]
    _ = (Sum.elim x y) ⬝ᵥ (fromBlocks A B Bᵀ D)⁻¹ *ᵥ (Sum.elim x y) := by rw [helim]

/-- Counterexample witness on `Unit ⊕ Unit`: for `A = [[2]]`, `B = [[1]]`, `D = [[2]]`, the block
matrix `N = fromBlocks A B Bᵀ D` is positive definite, yet neither inverse Schur complement
`(A - B * D⁻¹ * Bᵀ)⁻¹` nor `(D - Bᵀ * A⁻¹ * B)⁻¹` lower-bounds
`(Sum.elim x y) ⬝ᵥ N⁻¹ *ᵥ (Sum.elim x y)` globally over all `(x, y)`. -/
theorem exists_schurComplement_inv_quadForm_counterexample :
    ∃ (A B D : Matrix Unit Unit ℝ) (x₁ y₁ x₂ y₂ : Unit → ℝ),
      (fromBlocks A B Bᵀ D).PosDef ∧
      (Sum.elim x₁ y₁) ⬝ᵥ (fromBlocks A B Bᵀ D)⁻¹ *ᵥ (Sum.elim x₁ y₁) <
        x₁ ⬝ᵥ (A - B * D⁻¹ * Bᵀ)⁻¹ *ᵥ x₁ ∧
      (Sum.elim x₂ y₂) ⬝ᵥ (fromBlocks A B Bᵀ D)⁻¹ *ᵥ (Sum.elim x₂ y₂) <
        y₂ ⬝ᵥ (D - Bᵀ * A⁻¹ * B)⁻¹ *ᵥ y₂ := by
  let A : Matrix Unit Unit ℝ := Matrix.of fun _ _ ↦ 2
  let B : Matrix Unit Unit ℝ := Matrix.of fun _ _ ↦ 1
  let D : Matrix Unit Unit ℝ := Matrix.of fun _ _ ↦ 2
  have hD_inv : D⁻¹ = Matrix.of fun _ _ ↦ (2 : ℝ)⁻¹ := by
    refine Matrix.inv_eq_right_inv ?_
    ext ⟨⟩ ⟨⟩
    simp [D, Matrix.mul_apply]
  have hA_inv : A⁻¹ = Matrix.of fun _ _ ↦ (2 : ℝ)⁻¹ := hD_inv
  have hD_pd : D.PosDef := by
    rw [posDef_iff_dotProduct_mulVec]
    refine ⟨by ext ⟨⟩ ⟨⟩; simp [D], fun z hz ↦ ?_⟩
    have hz0 : z () ≠ 0 := fun h ↦ hz (funext fun ⟨⟩ ↦ h)
    simp only [star_trivial, dotProduct, mulVec, Fintype.sum_unique, D, of_apply]
    nlinarith [sq_pos_of_ne_zero hz0]
  have hS : A - B * D⁻¹ * Bᵀ = Matrix.of fun _ _ ↦ (3 / 2 : ℝ) := by
    ext ⟨⟩ ⟨⟩
    simp only [A, B, hD_inv, Matrix.sub_apply, Matrix.mul_apply, Fintype.sum_unique,
      transpose_apply, of_apply]
    norm_num
  have hS₂ : D - Bᵀ * A⁻¹ * B = Matrix.of fun _ _ ↦ (3 / 2 : ℝ) := by
    ext ⟨⟩ ⟨⟩
    simp only [D, B, hA_inv, Matrix.sub_apply, Matrix.mul_apply, Fintype.sum_unique,
      transpose_apply, of_apply]
    norm_num
  have hS_inv : (A - B * D⁻¹ * Bᵀ)⁻¹ = Matrix.of fun _ _ ↦ (2 / 3 : ℝ) := by
    rw [hS]
    refine Matrix.inv_eq_right_inv ?_
    ext ⟨⟩ ⟨⟩
    simp only [Matrix.mul_apply, Fintype.sum_unique, of_apply, Matrix.one_apply]
    norm_num
  have hS₂_inv : (D - Bᵀ * A⁻¹ * B)⁻¹ = Matrix.of fun _ _ ↦ (2 / 3 : ℝ) := by
    rw [hS₂]
    refine Matrix.inv_eq_right_inv ?_
    ext ⟨⟩ ⟨⟩
    simp only [Matrix.mul_apply, Fintype.sum_unique, of_apply, Matrix.one_apply]
    norm_num
  have hN_pd : (fromBlocks A B Bᵀ D).PosDef := by
    rw [posDef_iff_dotProduct_mulVec]
    refine ⟨isHermitian_fromBlocks_iff.mpr ⟨by ext ⟨⟩ ⟨⟩; simp [A],
      by ext ⟨⟩ ⟨⟩; simp [B], by ext ⟨⟩ ⟨⟩; simp [B], hD_pd.isHermitian⟩, fun z hz ↦ ?_⟩
    simp only [star_trivial]
    rw [← Sum.elim_comp_inl_inr z, quadForm_fromBlocks_decomp hD_pd]
    by_cases hx0 : z ∘ Sum.inl = 0
    · have hy0 : z ∘ Sum.inr ≠ 0 := fun hy ↦ hz (by
        rw [← Sum.elim_comp_inl_inr z, hx0, hy]; ext (⟨⟩ | ⟨⟩) <;> rfl)
      have hpos := hD_pd.dotProduct_mulVec_pos hy0
      rw [hx0]
      simpa using hpos
    · have hx_ne : z (Sum.inl ()) ≠ 0 := fun h ↦ hx0 (funext fun ⟨⟩ ↦ h)
      have hpos1 : 0 < (z ∘ Sum.inl) ⬝ᵥ (A - B * D⁻¹ * Bᵀ) *ᵥ (z ∘ Sum.inl) := by
        rw [hS]
        simp only [dotProduct, mulVec, Fintype.sum_unique, of_apply, Function.comp_apply]
        nlinarith [sq_pos_of_ne_zero hx_ne]
      exact add_pos_of_pos_of_nonneg hpos1 (hD_pd.posSemidef.dotProduct_mulVec_nonneg _)
  have hN_inv : (fromBlocks A B Bᵀ D)⁻¹ =
      fromBlocks (Matrix.of fun _ _ ↦ (2 / 3 : ℝ)) (Matrix.of fun _ _ ↦ (-1 / 3 : ℝ))
        (Matrix.of fun _ _ ↦ (-1 / 3 : ℝ)) (Matrix.of fun _ _ ↦ (2 / 3 : ℝ)) := by
    refine Matrix.inv_eq_right_inv ?_
    rw [fromBlocks_multiply]
    ext (⟨⟩ | ⟨⟩) (⟨⟩ | ⟨⟩) <;>
      simp only [A, B, D, fromBlocks_apply₁₁, fromBlocks_apply₁₂, fromBlocks_apply₂₁,
        fromBlocks_apply₂₂, Matrix.add_apply, Matrix.mul_apply, Fintype.sum_unique,
        transpose_apply, of_apply, Matrix.one_apply, reduceCtorEq, ↓reduceIte] <;>
      norm_num
  refine ⟨A, B, D, fun _ ↦ 1, fun _ ↦ (1 / 2 : ℝ), fun _ ↦ (1 / 2 : ℝ), fun _ ↦ 1, hN_pd, ?_, ?_⟩
  · rw [hN_inv, hS_inv, fromBlocks_mulVec, dotProduct_block]
    simp only [Sum.elim_comp_inl, Sum.elim_comp_inr, dotProduct, mulVec, Fintype.sum_unique,
      Pi.add_apply, of_apply]
    norm_num
  · rw [hN_inv, hS₂_inv, fromBlocks_mulVec, dotProduct_block]
    simp only [Sum.elim_comp_inl, Sum.elim_comp_inr, dotProduct, mulVec, Fintype.sum_unique,
      Pi.add_apply, of_apply]
    norm_num

end SchurComplement

/-! ### 5. Semidefinite programming block reduction -/

section SDPBlock

/-- Epigraph block characterization of the pseudoinverse quadratic form: for any
`M : Matrix (Fin k) (Fin k) ℝ`, `a : Fin k → ℝ`, and `t : ℝ`, the bordered `(k + 1) × (k + 1)`
block matrix `fromBlocks M (replicateCol Unit a) (replicateRow Unit a) (Matrix.of fun _ _ ↦ t)` is
positive semidefinite if and only if `M` is positive semidefinite, `a` belongs to the column space
of `M`, and `a ⬝ᵥ M.hermitianPseudoInverse *ᵥ a ≤ t`. -/
theorem sdpBlock_posSemidef_iff {k : ℕ} (M : Matrix (Fin k) (Fin k) ℝ) (a : Fin k → ℝ) (t : ℝ) :
    (fromBlocks M (replicateCol Unit a) (replicateRow Unit a)
        (Matrix.of fun _ _ : Unit ↦ t)).PosSemidef ↔
      M.PosSemidef ∧ (∃ u : Fin k → ℝ, M *ᵥ u = a) ∧ a ⬝ᵥ M.hermitianPseudoInverse *ᵥ a ≤ t := by
  have htr : (replicateCol Unit a)ᵀ = replicateRow Unit a := transpose_replicateCol a
  rw [← htr, posSemidef_fromBlocks_transpose_iff_hermitianPseudoInverse₁₁]
  refine and_congr_right fun hM ↦ and_congr ?_ ?_
  · refine ⟨fun hker ↦ ?_, fun ⟨u, hu⟩ ↦ ?_⟩
    · refine ⟨M.hermitianPseudoInverse *ᵥ a, ?_⟩
      have hcol : ((1 - M * M.hermitianPseudoInverse) * replicateCol Unit a) = 0 := hker
      ext i
      have hi := congrFun (congrFun hcol i) ()
      simp only [Matrix.sub_mul, Matrix.one_mul, Matrix.sub_apply, Matrix.zero_apply,
        replicateCol_apply] at hi
      have hmul : (M * M.hermitianPseudoInverse * replicateCol Unit a) i () =
          (M *ᵥ (M.hermitianPseudoInverse *ᵥ a)) i := by
        rw [← replicateCol_mulVec, replicateCol_apply, mulVec_mulVec]
      linarith
    · ext i ⟨⟩
      simp only [Matrix.sub_mul, Matrix.one_mul, Matrix.sub_apply, Matrix.zero_apply,
        replicateCol_apply]
      have hmul : (M * M.hermitianPseudoInverse * replicateCol Unit a) i () =
          ((M * M.hermitianPseudoInverse) *ᵥ a) i := by
        rw [← replicateCol_mulVec, replicateCol_apply]
      rw [hmul, ← hu, mulVec_mulVec, mul_hermitianPseudoInverse_mul hM.isHermitian]
      exact sub_self _
  · rw [htr]
    set q : ℝ := a ⬝ᵥ M.hermitianPseudoInverse *ᵥ a
    have hscalar : (Matrix.of fun _ _ : Unit ↦ t) -
          replicateRow Unit a * M.hermitianPseudoInverse * replicateCol Unit a =
        Matrix.of (fun _ _ : Unit ↦ t - q) := by
      ext ⟨⟩ ⟨⟩
      have hprod : (replicateRow Unit a * M.hermitianPseudoInverse * replicateCol Unit a) () () =
          q := by
        rw [Matrix.mul_assoc, ← replicateCol_mulVec, replicateRow_mul_replicateCol_apply]
      simp only [Matrix.sub_apply, of_apply, hprod]
    rw [hscalar]
    refine ⟨fun hpsd ↦ ?_, fun hle ↦ ?_⟩
    · have hnn := hpsd.dotProduct_mulVec_nonneg (fun _ : Unit ↦ (1 : ℝ))
      have hval : (fun _ : Unit ↦ (1 : ℝ)) ⬝ᵥ (Matrix.of fun _ _ : Unit ↦ t - q) *ᵥ
          (fun _ : Unit ↦ (1 : ℝ)) = t - q := by
        simp [dotProduct, mulVec]
      simp only [star_trivial] at hnn
      linarith
    · rw [posSemidef_iff_dotProduct_mulVec]
      refine ⟨by ext ⟨⟩ ⟨⟩; simp, fun z ↦ ?_⟩
      have hval : star z ⬝ᵥ (Matrix.of fun _ _ : Unit ↦ t - q) *ᵥ z =
          (t - q) * (z () * z ()) := by
        simp only [star_trivial, dotProduct, mulVec, Fintype.sum_unique, of_apply]
        ring
      rw [hval]
      exact mul_nonneg (sub_nonneg.mpr hle) (mul_self_nonneg (z ()))

end SDPBlock

end Papers.arxiv_2603_27414
