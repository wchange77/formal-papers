module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kai Lion, Liang Zhang, Bingcong Li, Niao
   He, "PoLAR: Polar-Decomposed Low-Rank Adapter Representation", arXiv:2506.03133 (v1),
   https://arxiv.org/abs/2506.03133v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_03133.Defs
public import Papers.arxiv_2506_03133.MatrixFacts

import PaperLib.Analysis.Matrix.Loewner.Basic
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Matrix.Spectrum
import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Asymmetric RGD Dynamics, Alignment Ascent, and Non-Increasing Misalignment
Appendix B.1–B.2, B.4, B.5 and `lem:increasing-alignment` of Lion–Zhang–Li–He
(`arXiv:2506.03133v1`), in `namespace Papers.arxiv_2506_03133`. Errata: none (`0 ≤ η`;
`lemma.residual-psi` uses `n` for the proof's `2 r_A ≤ m` typo). -/

public section
noncomputable section
open Matrix
open scoped MatrixOrder Matrix.Norms.Frobenius RealInnerProductSpace
namespace Papers.arxiv_2506_03133

/-! ### Private Matrix, Spectral, CFC, and Transpose-Duality Helpers -/
section Helpers
private lemma inv_cfcSqrt_tr {r : Type*} [Fintype r] [DecidableEq r] {S : Matrix r r ℝ}
    (hS : S.PosDef) : ((CFC.sqrt S)⁻¹)ᵀ = (CFC.sqrt S)⁻¹ := by
  rw [hS.posSemidef.inv_sqrt]; simpa only [conjTranspose_eq_transpose_of_trivial] using
    (nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg S⁻¹)).isHermitian.eq
private lemma inv_cfcSqrt_mul_tr {r : Type*} [Fintype r] [DecidableEq r] {S : Matrix r r ℝ}
    (hS : S.PosDef) : (CFC.sqrt S)⁻¹ * ((CFC.sqrt S)⁻¹)ᵀ = S⁻¹ := by
  rw [inv_cfcSqrt_tr hS, hS.posSemidef.inv_sqrt]
  exact CFC.sqrt_mul_sqrt_self S⁻¹ hS.inv.posSemidef.nonneg
private lemma inv_cfcSqrt_congr_one {r : Type*} [Fintype r] [DecidableEq r] {S : Matrix r r ℝ}
    (hS : S.PosDef) : ((CFC.sqrt S)⁻¹)ᵀ * S * (CFC.sqrt S)⁻¹ = 1 := by
  have hsq := CFC.sqrt_mul_sqrt_self S hS.posSemidef.nonneg
  have hu : IsUnit (CFC.sqrt S).det := isUnit_iff_ne_zero.mpr fun h ↦ by
    have hp := hS.det_pos; rw [← hsq, Matrix.det_mul, h, mul_zero] at hp; exact lt_irrefl 0 hp
  rw [inv_cfcSqrt_tr hS]; conv_lhs => arg 1; arg 2; rw [← hsq]
  simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc (CFC.sqrt S)⁻¹ (CFC.sqrt S),
    nonsing_inv_mul _ hu, Matrix.one_mul, mul_nonsing_inv _ hu]
private lemma specNorm_stiefel_mul {m rA r : ℕ} {U : Matrix (Fin m) (Fin rA) ℝ}
    (hU : U ∈ stiefelMatrixSet (Fin m) (Fin rA)) {X : Matrix (Fin m) (Fin r) ℝ}
    (hX : X ∈ stiefelMatrixSet (Fin m) (Fin r)) : spectralNorm (Uᵀ * X) ≤ 1 := by
  refine (spectralNorm_mul_le Uᵀ X).trans ?_; rw [spectralNorm_transpose]
  nlinarith [(mem_stiefelMatrixSet_iff.mp hU).spectralNorm_le_one, spectralNorm_nonneg U,
    (mem_stiefelMatrixSet_iff.mp hX).spectralNorm_le_one, spectralNorm_nonneg X]
private lemma spectralNorm_diag_le_one {rA : ℕ} {σ : Fin rA → ℝ} (h0 : ∀ i, 0 ≤ σ i)
    (h1 : ∀ i, σ i ≤ 1) : spectralNorm (diagonal σ) ≤ 1 := by
  refine (spectralNorm_le_iff zero_le_one).mpr fun x ↦ ?_; rw [one_mul]
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]; refine Finset.sum_le_sum fun i _ ↦ ?_
  simp only [toEuclideanLin, toLpLin_apply, mulVec_diagonal, Real.norm_eq_abs, sq_abs, mul_pow]
  simpa only [one_mul] using
    mul_le_mul_of_nonneg_right (by nlinarith [h0 i, h1 i] : σ i ^ 2 ≤ 1) (sq_nonneg _)
private lemma spectralNorm_sandwich {a b c d : ℕ} {L : Matrix (Fin a) (Fin b) ℝ}
    {M : Matrix (Fin b) (Fin c) ℝ} {R : Matrix (Fin c) (Fin d) ℝ}
    (hL : spectralNorm L ≤ 1) (hR : spectralNorm R ≤ 1) :
    spectralNorm (L * M * R) ≤ spectralNorm M := by
  have := spectralNorm_mul_le (L * M) R; have := spectralNorm_mul_le L M
  nlinarith [spectralNorm_nonneg M, spectralNorm_nonneg R, spectralNorm_nonneg (L * M)]
private lemma eigenvalues_le_one_of_one_sub_psd {r : ℕ} {H : Matrix (Fin r) (Fin r) ℝ}
    (hH : H.IsHermitian) (h1 : (1 - H).PosSemidef) (i : Fin r) : hH.eigenvalues i ≤ 1 := by
  let v := hH.eigenvectorBasis i; have hv := h1.dotProduct_mulVec_nonneg v.ofLp
  have hdot : v.ofLp ⬝ᵥ v.ofLp = 1 := by
    rw [← (by rw [EuclideanSpace.norm_sq_eq]; simp [dotProduct, sq] :
      ‖v‖ ^ 2 = v.ofLp ⬝ᵥ v.ofLp), hH.eigenvectorBasis.orthonormal.1 i, one_pow]
  rw [star_trivial, sub_mulVec, one_mulVec, dotProduct_sub, hH.mulVec_eigenvectorBasis i,
    dotProduct_smul, smul_eq_mul, hdot, mul_one] at hv; linarith
private lemma spectralNorm_le_one_of_psd_le_one {r : ℕ} {H : Matrix (Fin r) (Fin r) ℝ}
    (h0 : H.PosSemidef) (h1 : (1 - H).PosSemidef) : spectralNorm H ≤ 1 := by
  by_cases hr : r = 0; { subst hr; rw [Subsingleton.elim H 0, spectralNorm_zero]; norm_num }
  have : Nonempty (Fin r) := ⟨⟨0, by omega⟩⟩
  refine (spectralNorm_le_iff zero_le_one).mpr fun x ↦ ?_; rw [one_mul]
  refine (h0.norm_toEuclideanLin_le_eigenvalues₀_zero_mul_norm x).trans ?_
  rw [← h0.isHermitian.eigenvalues_apply_equivOfCardEq ⟨0, Fintype.card_pos⟩]
  simpa only [one_mul] using mul_le_mul_of_nonneg_right
    (eigenvalues_le_one_of_one_sub_psd h0.isHermitian h1 _) (norm_nonneg _)
private lemma le_smul_one_of_spec_le {r : ℕ} {G : Matrix (Fin r) (Fin r) ℝ}
    (hG : G.IsHermitian) {β : ℝ} (hβ : spectralNorm G ≤ β) :
    G ≤ β • (1 : Matrix (Fin r) (Fin r) ℝ) := by
  rw [Matrix.le_iff, posSemidef_iff_dotProduct_mulVec]
  refine ⟨(isHermitian_one.smul (isSelfAdjoint_iff.mpr rfl)).sub hG, fun x ↦ ?_⟩
  let v : EuclideanSpace ℝ (Fin r) := WithLp.toLp 2 x
  have hnv : x ⬝ᵥ x = ‖v‖ ^ 2 := by rw [EuclideanSpace.norm_sq_eq]; simp [v, dotProduct, sq]
  have hGv : x ⬝ᵥ G *ᵥ x = ⟪v, G.toEuclideanLin v⟫ := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]; rfl
  have hle : ⟪v, G.toEuclideanLin v⟫ ≤ β * ‖v‖ ^ 2 := (real_inner_le_norm _ _).trans <| by
    have := norm_toEuclideanLin_le_spectralNorm G v; nlinarith [norm_nonneg v]
  rw [star_trivial, sub_mulVec, smul_mulVec, one_mulVec, dotProduct_sub, dotProduct_smul,
    smul_eq_mul, hnv, hGv]; linarith
private lemma loewner_congr {m r : ℕ} (P : Matrix (Fin m) (Fin r) ℝ)
    {A B : Matrix (Fin r) (Fin r) ℝ} (h : A ≤ B) : P * A * Pᵀ ≤ P * B * Pᵀ := by
  rw [Matrix.le_iff] at h ⊢; rw [show P * B * Pᵀ - P * A * Pᵀ = P * (B - A) * Pᴴ by
    rw [conjTranspose_eq_transpose_of_trivial, Matrix.mul_sub, Matrix.sub_mul]]
  exact h.mul_mul_conjTranspose_same P
private lemma trace_step_ge_aux {rA r : ℕ} (hrA : 1 ≤ rA) (Φ : Matrix (Fin rA) (Fin r) ℝ)
    (hH0 : (Φ * Φᵀ).PosSemidef) (hH1 : (1 - Φ * Φᵀ).PosSemidef) {σ : Fin rA → ℝ} {κ : ℝ}
    (hκ : 0 < κ) (hσ_lo : ∀ i, κ⁻¹ ≤ σ i) (M : Matrix (Fin rA) (Fin r) ℝ)
    {G : Matrix (Fin r) (Fin r) ℝ} (hG_psd : G.PosSemidef) {β η : ℝ}
    (hG_ub : G ≤ β • (1 : Matrix (Fin r) (Fin r) ℝ)) (hβ1 : β ≤ 1) (hη0 : 0 ≤ η) (hη1 : η < 1)
    (H' : Matrix (Fin rA) (Fin rA) ℝ)
    (hH' : H' = (1 + η • ((1 - Φ * Φᵀ) * diagonal σ * M * Mᵀ * diagonal σ)) * Φ *
      (1 + (η ^ 2) • G)⁻¹ * Φᵀ * (1 + η • (diagonal σ * M * Mᵀ * diagonal σ * (1 - Φ * Φᵀ)))) :
    (1 - η ^ 2 * β) * ((Φ * Φᵀ).trace + 2 * η * (M.singularValue (rA - 1) ^ 2 / κ ^ 2) *
        ((1 - Φ * Φᵀ) * (Φ * Φᵀ)).trace) ≤ H'.trace := by
  let _ : Nonempty (Fin rA) := ⟨⟨0, hrA⟩⟩; let H := Φ * Φᵀ; let D := diagonal σ
  let C := D * (M * Mᵀ) * D; let B := (1 - H) * C; let P := 1 + η • B
  have hH_sym : Hᵀ = H := by simp only [H, transpose_mul, transpose_transpose]
  have hmid : (1 - η ^ 2 * β) • (1 : Matrix (Fin r) (Fin r) ℝ) ≤ (1 + (η ^ 2) • G)⁻¹ := by
    have hsm := smul_le_smul_of_nonneg_left hG_ub (sq_nonneg η); rw [smul_smul] at hsm
    have h2 : (1 - η ^ 2 * β) • (1 : Matrix (Fin r) (Fin r) ℝ) ≤ 1 - (η ^ 2) • G := by
      simpa only [sub_smul, one_smul] using sub_le_sub_left hsm (1 : Matrix (Fin r) (Fin r) ℝ)
    exact h2.trans (inv_one_add_ge_one_sub (hG_psd.smul (sq_nonneg η)))
  have hstep1 : (1 - η ^ 2 * β) • (P * H * Pᵀ) ≤ H' := by
    have hlhs : (P * Φ) * ((1 - η ^ 2 * β) • (1 : Matrix (Fin r) (Fin r) ℝ)) * (P * Φ)ᵀ =
        (1 - η ^ 2 * β) • (P * H * Pᵀ) := by
      rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, transpose_mul]
      simp only [H, Matrix.mul_assoc]
    have hrhs : (P * Φ) * (1 + (η ^ 2) • G)⁻¹ * (P * Φ)ᵀ = H' := by
      rw [hH', transpose_mul]; simp only [P, B, C, D, H, transpose_add, transpose_one,
        transpose_smul, transpose_mul, transpose_sub, transpose_transpose, diagonal_transpose,
        hH_sym, Matrix.mul_assoc]
    simpa only [hlhs, hrhs] using loewner_congr (P * Φ) hmid
  have hP_lb : H + η • (B * H) + η • (H * Bᵀ) ≤ P * H * Pᵀ := by
    rw [show P * H * Pᵀ = H + η • (B * H) + η • (H * Bᵀ) + (η ^ 2) • (B * H * Bᵀ) by
      rw [show Pᵀ = 1 + η • Bᵀ by simp [P, transpose_add, transpose_smul]]
      simp only [P, Matrix.add_mul, Matrix.one_mul, Matrix.mul_add, Matrix.mul_one,
        Matrix.smul_mul, Matrix.mul_smul, smul_add, smul_smul]; rw [← sq]; abel]
    exact le_add_of_nonneg_right <| Matrix.le_iff.mpr <| by
      simpa only [sub_zero, conjTranspose_eq_transpose_of_trivial, transpose_mul,
        Matrix.mul_assoc, H] using (posSemidef_self_mul_conjTranspose (B * Φ)).smul (sq_nonneg η)
  have hcoef_nn : 0 ≤ 1 - η ^ 2 * β := by nlinarith
  have htr_sym : (H * Bᵀ).trace = (B * H).trace := by
    rw [← trace_transpose (H * Bᵀ), transpose_mul, transpose_transpose, hH_sym, trace_mul_comm]
  have htr_ub : (1 - η ^ 2 * β) * (H.trace + 2 * η * (B * H).trace) ≤ H'.trace := by
    have htr : ((1 - η ^ 2 * β) • (H + η • (B * H) + η • (H * Bᵀ))).trace ≤ H'.trace :=
      (tracePositiveLinearMap (Fin rA) ℝ ℝ).monotone
        ((smul_le_smul_of_nonneg_left hP_lb hcoef_nn).trans hstep1)
    simp only [trace_smul, trace_add, smul_eq_mul, htr_sym] at htr
    rw [add_assoc, ← two_mul, ← mul_assoc] at htr; exact htr
  have hH_h := hH0.isHermitian; let lam := hH_h.eigenvalues; let UQ := hH_h.eigenvectorUnitary
  let Q : Matrix (Fin rA) (Fin rA) ℝ := UQ
  have hQQ : Q * Qᵀ = 1 := by simpa [Q, star_eq_conjTranspose,
    conjTranspose_eq_transpose_of_trivial] using Unitary.coe_mul_star_self UQ
  have hQtQ : Qᵀ * Q = 1 := by simpa [Q, star_eq_conjTranspose,
    conjTranspose_eq_transpose_of_trivial] using Unitary.coe_star_mul_self UQ
  have hH_evd : H = Q * diagonal lam * Qᵀ := by simpa [Q, lam, Unitary.conjStarAlgAut_apply,
    star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using hH_h.spectral_theorem
  have h1H_evd : 1 - H = Q * diagonal (fun i ↦ 1 - lam i) * Qᵀ := by
    rw [← diagonal_sub (fun _ ↦ 1) lam, diagonal_one, Matrix.mul_sub, Matrix.sub_mul,
      Matrix.mul_one, hQQ, ← hH_evd]
  have hlam0 := hH0.eigenvalues_nonneg; have hlam1 : ∀ i, 0 ≤ 1 - lam i := fun i ↦
    sub_nonneg.mpr (eigenvalues_le_one_of_one_sub_psd _ hH1 i)
  let S := (Mᵀ * D * Q)ᵀ * (Mᵀ * D * Q)
  have hconj_tr : ∀ X : Matrix (Fin rA) (Fin rA) ℝ, (Q * X * Qᵀ).trace = X.trace := fun X ↦ by
    rw [trace_mul_comm (Q * X) Qᵀ, ← Matrix.mul_assoc Qᵀ Q X, hQtQ, Matrix.one_mul]
  have htr_pq : (diagonal (fun i ↦ 1 - lam i) * diagonal lam).trace = ((1 - H) * H).trace := by
    rw [h1H_evd, hH_evd, ← hconj_tr (_ * _)]; congr 1
    simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc Qᵀ Q _, hQtQ, Matrix.one_mul]
  have htr_pq_nn : 0 ≤ ((1 - H) * H).trace := by
    rw [← htr_pq, diagonal_mul_diagonal, trace_diagonal]
    exact Finset.sum_nonneg fun i _ ↦ mul_nonneg (hlam1 i) (hlam0 i)
  have hsand : (M.singularValue (rA - 1) ^ 2 / κ ^ 2) * ((1 - H) * H).trace ≤ (B * H).trace := by
    have hmin := minEigenvalue_quad_sandwich_ge hrA hQtQ (inv_nonneg.mpr hκ.le) hσ_lo M
    have htr_rhs : (diagonal (fun i ↦ 1 - lam i) * S * diagonal lam).trace = (B * H).trace := by
      dsimp only [B]; rw [h1H_evd, hH_evd, show S = Qᵀ * C * Q by simp only [S, C, D,
        transpose_mul, transpose_transpose, diagonal_transpose, Matrix.mul_assoc],
        ← hconj_tr (_ * _ * _)]; congr 1; simp only [Matrix.mul_assoc]
    rw [← htr_rhs, div_eq_mul_inv, ← inv_pow, mul_comm (M.singularValue _ ^ 2)]
    refine (mul_le_mul_of_nonneg_right hmin htr_pq_nn).trans ?_; rw [← htr_pq]
    exact trace_diagonal_mul_hermitian_mul_ge _ _ hlam1 hlam0
      (posSemidef_transpose_mul_self _).isHermitian
  have hlin : H.trace + 2 * η * (M.singularValue (rA - 1) ^ 2 / κ ^ 2) * ((1 - H) * H).trace ≤
      H.trace + 2 * η * (B * H).trace := by
    have h1 := mul_le_mul_of_nonneg_left hsand (by positivity : 0 ≤ 2 * η); linarith
  exact (mul_le_mul_of_nonneg_left hlin hcoef_nn).trans (by linarith)
private lemma mul_tr_contraction_le {p r : ℕ} {Ω Ω' : Matrix (Fin p) (Fin r) ℝ}
    {S G : Matrix (Fin r) (Fin r) ℝ} (hS_psd : S.PosSemidef) (hS_norm : spectralNorm S ≤ 1)
    (hG_psd : G.PosSemidef) {η : ℝ} (hη0 : 0 ≤ η) (hη1 : η < 1)
    (hΩ' : Ω' = Ω * (1 - η • S) * (CFC.sqrt (1 + (η ^ 2) • G))⁻¹) : Ω' * Ω'ᵀ ≤ Ω * Ωᵀ := by
  let P := 1 - η • S; let R := 1 + (η ^ 2) • G
  have hR : R.PosDef := PosDef.one.add_posSemidef (hG_psd.smul (sq_nonneg η))
  have hS_sym : Sᵀ = S := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using hS_psd.isHermitian.eq
  have hP_sym : Pᵀ = P := by simp only [P, transpose_sub, transpose_one, transpose_smul, hS_sym]
  have hR_inv : R⁻¹ ≤ 1 := by
    have h0 : (0 : Matrix (Fin r) (Fin r) ℝ) ≤ (η ^ 2) • G := by
      rw [Matrix.le_iff, sub_zero]; exact hG_psd.smul (sq_nonneg η)
    simpa only [inv_one] using PosDef.inv_le_inv PosDef.one (le_add_of_nonneg_right h0)
  have hP_psd : P.PosSemidef := by
    have hS1 : (1 - S).PosSemidef := Matrix.le_iff.mp <| by
      simpa only [one_smul] using le_smul_one_of_spec_le hS_psd.isHermitian hS_norm
    rw [show P = (1 - η) • (1 : Matrix (Fin r) (Fin r) ℝ) + η • (1 - S) from by
      simp only [P, sub_smul, one_smul, smul_sub]; abel]
    exact (PosSemidef.one.smul (by linarith)).add (hS1.smul hη0)
  have hP_norm := spectralNorm_le_one_of_psd_le_one hP_psd <| by
    rw [show (1 : Matrix (Fin r) (Fin r) ℝ) - P = η • S from by simp only [P]; abel]
    exact hS_psd.smul hη0
  have hPP_le : P * P ≤ 1 := by
    have h1 := spectralNorm_transpose_mul_self P; rw [hP_sym] at h1
    simpa only [one_smul] using le_smul_one_of_spec_le (β := 1) (by simpa only [hP_sym,
      conjTranspose_eq_transpose_of_trivial] using (posSemidef_transpose_mul_self P).isHermitian)
      (by rw [h1]; nlinarith [spectralNorm_nonneg P])
  have hmid : P * R⁻¹ * Pᵀ ≤ 1 :=
    (loewner_congr P hR_inv).trans (by simpa only [Matrix.mul_one, hP_sym] using hPP_le)
  have hlhs : Ω * (P * R⁻¹ * Pᵀ) * Ωᵀ = Ω' * Ω'ᵀ := by
    rw [hΩ', transpose_mul, transpose_mul, Matrix.mul_assoc (Ω * P) (CFC.sqrt R)⁻¹,
      ← Matrix.mul_assoc (CFC.sqrt R)⁻¹ (CFC.sqrt R)⁻¹ᵀ, inv_cfcSqrt_mul_tr hR]
    dsimp only [P, R]; simp only [Matrix.mul_assoc]
  simpa only [hlhs, Matrix.mul_one] using loewner_congr Ω hmid
private def swapState {m n r : Type*} (s : AsymRGDState m n r) : AsymRGDState n m r :=
  ⟨s.Y, s.X, s.Θ_prevᵀ⟩
private lemma asymE_transpose {m n r : Type*} [Fintype m] [Fintype n] [Fintype r] [DecidableEq n]
    (A : Matrix m n ℝ) (X : Matrix m r ℝ) (Y : Matrix n r ℝ) (Θ : Matrix r r ℝ) :
    asymE Aᵀ Y X Θᵀ = asymF A X Y Θ := by rw [asymE_def, asymF_def, transpose_transpose]
private lemma diag_svd_tr {m n rA : ℕ} (U : Matrix (Fin m) (Fin rA) ℝ)
    (V : Matrix (Fin n) (Fin rA) ℝ) (σ : Fin rA → ℝ) :
    V * diagonal σ * Uᵀ = (U * diagonal σ * Vᵀ)ᵀ := by
  simp only [transpose_mul, transpose_transpose, diagonal_transpose, Matrix.mul_assoc]
private lemma asymTheta_swap {m n r rA : ℕ} (U : Matrix (Fin m) (Fin rA) ℝ)
    (V : Matrix (Fin n) (Fin rA) ℝ) (σ : Fin rA → ℝ) (s : AsymRGDState (Fin m) (Fin n) (Fin r)) :
    asymTheta (V * diagonal σ * Uᵀ) 1 (swapState s) =
      (asymTheta (U * diagonal σ * Vᵀ) 1 s)ᵀ := by
  rw [asymTheta_one, asymTheta_one]; simp only [swapState, transpose_mul, transpose_transpose,
    diagonal_transpose, Matrix.mul_assoc]
private lemma asymE_swap {m n r rA : ℕ} (U : Matrix (Fin m) (Fin rA) ℝ)
    (V : Matrix (Fin n) (Fin rA) ℝ) (σ : Fin rA → ℝ) (s : AsymRGDState (Fin m) (Fin n) (Fin r)) :
    let A := U * diagonal σ * Vᵀ; let B := V * diagonal σ * Uᵀ
    asymE B (swapState s).X (swapState s).Y (asymTheta B 1 (swapState s)) =
      asymF A s.X s.Y (asymTheta A 1 s) := by
  dsimp only; rw [asymTheta_swap, diag_svd_tr]; exact asymE_transpose _ _ _ _
private lemma asymRGDStep_Y_swap {m n r rA : ℕ} (U : Matrix (Fin m) (Fin rA) ℝ)
    (V : Matrix (Fin n) (Fin rA) ℝ) (σ : Fin rA → ℝ) (η : ℝ)
    (s : AsymRGDState (Fin m) (Fin n) (Fin r)) : (asymRGDStep (U * diagonal σ * Vᵀ) η 1 s).Y =
      (asymRGDStep (V * diagonal σ * Uᵀ) η 1 (swapState s)).X := by
  rw [asymRGDStep_def, asymRGDStep_def]; dsimp only [swapState]; rw [asymTheta_one, asymTheta_one,
    show s.Yᵀ * (V * diagonal σ * Uᵀ) * s.X = (s.Xᵀ * (U * diagonal σ * Vᵀ) * s.Y)ᵀ by
      simp only [transpose_mul, transpose_transpose, diagonal_transpose, Matrix.mul_assoc],
    diag_svd_tr U V σ, asymE_transpose]
end Helpers

/-! ### 1. Euclidean Gradients, Tangent Space, and Stiefel Preservation (Sec B.1) -/
section SecB1
variable {m n r : Type*} [Fintype m] [Fintype n] [Fintype r]
/-- Euclidean Fréchet derivative of `X ↦ asymPolarObj A X Y Θ`. -/
theorem hasFDerivAt_asymPolarObj_X (A : Matrix m n ℝ) (X : Matrix m r ℝ) (Y : Matrix n r ℝ)
    (Θ : Matrix r r ℝ) : HasFDerivAt (fun Z ↦ asymPolarObj A Z Y Θ)
      (frobeniusDualCLM ((X * Θ * Yᵀ - A) * Y * Θᵀ)) X := by
  let M : Matrix r n ℝ := Θ * Yᵀ; let R : m → n → ℝ := fun i j ↦ (X * Θ * Yᵀ - A) i j
  let L : m → n → (Matrix m r ℝ →L[ℝ] ℝ) := fun i j ↦ ContinuousLinearMap.mk
    { toFun := fun H ↦ (H * M) i j, map_add' := fun _ _ ↦ by simp [Matrix.add_mul]
      map_smul' := fun _ _ ↦ by simp [Matrix.smul_mul] }
    (by simp only [Matrix.mul_apply]; fun_prop)
  have hsq : ∀ i j, HasFDerivAt (fun Z : Matrix m r ℝ ↦ ((Z * M - A) i j) ^ 2)
      ((2 * R i j) • L i j) X := fun i j ↦ by
    have hL := ((L i j).hasFDerivAt (x := X)).sub_const (A i j)
    rw [show (fun Z : Matrix m r ℝ ↦ ((Z * M - A) i j) ^ 2) = fun Z ↦
      (Z * M - A) i j * (Z * M - A) i j from funext fun _ ↦ sq _]
    exact (hL.mul hL).congr_fderiv (ContinuousLinearMap.ext fun H ↦ by
      change (X * M - A) i j * L i j H + (X * M - A) i j * L i j H = 2 * R i j * L i j H
      simp only [R, M, Matrix.sub_apply, Matrix.mul_assoc]; ring)
  have hsum := (HasFDerivAt.fun_sum fun i (_ : i ∈ Finset.univ) ↦
    HasFDerivAt.fun_sum fun j (_ : j ∈ Finset.univ) ↦ hsq i j).const_mul (1 / 2 : ℝ)
  have hobj : (fun Z : Matrix m r ℝ ↦ (1 / 2 : ℝ) * ∑ i : m, ∑ j : n, ((Z * M - A) i j) ^ 2) =
      fun Z ↦ asymPolarObj A Z Y Θ := funext fun Z ↦ by
    rw [asymPolarObj_def, ← real_inner_self_eq_norm_sq, frobenius_real_inner_eq_sum_mul]
    simp only [M, Matrix.mul_assoc, sq]
  rw [hobj] at hsum; refine hsum.congr_fderiv (ContinuousLinearMap.ext fun H ↦ ?_)
  have hLHS : ((1 / 2 : ℝ) • ∑ i : m, ∑ j : n, (2 * R i j) • L i j) H =
      ∑ i : m, ∑ j : n, R i j * (H * M) i j := by
    simp only [FunLike.coe_smul, FunLike.coe_sum, Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ by
      change (1 / 2 : ℝ) * (2 * R i j * (H * M) i j) = R i j * (H * M) i j; ring
  have hRHS : (frobeniusDualCLM ((X * Θ * Yᵀ - A) * Y * Θᵀ)) H =
      ∑ i : m, ∑ j : n, R i j * (H * M) i j := by
    rw [frobeniusDualCLM_eq_inner, frobenius_inner_eq_trace_conjTranspose_mul,
      conjTranspose_eq_transpose_of_trivial, show ((X * Θ * Yᵀ - A) * Y * Θᵀ)ᵀ =
        M * (X * Θ * Yᵀ - A)ᵀ by simp [M, transpose_mul, Matrix.mul_assoc], trace_mul_comm,
      ← Matrix.mul_assoc H M _, trace_mul_comm,
      ← conjTranspose_eq_transpose_of_trivial (X * Θ * Yᵀ - A),
      ← frobenius_inner_eq_trace_conjTranspose_mul, frobenius_real_inner_eq_sum_mul]
  exact hLHS.trans hRHS.symm
/-- Euclidean Fréchet derivative of `Y ↦ asymPolarObj A X Y Θ`. -/
theorem hasFDerivAt_asymPolarObj_Y (A : Matrix m n ℝ) (X : Matrix m r ℝ) (Y : Matrix n r ℝ)
    (Θ : Matrix r r ℝ) : HasFDerivAt (fun Z ↦ asymPolarObj A X Z Θ)
      (frobeniusDualCLM ((X * Θ * Yᵀ - A)ᵀ * X * Θ)) Y := by
  rw [show (fun Z ↦ asymPolarObj A X Z Θ) = fun Z ↦ asymPolarObj Aᵀ Z X Θᵀ from funext fun Z ↦ by
      rw [asymPolarObj_def, asymPolarObj_def, ← frobenius_norm_transpose]
      simp only [transpose_sub, transpose_mul, transpose_transpose, Matrix.mul_assoc],
    show (X * Θ * Yᵀ - A)ᵀ * X * Θ = (Y * Θᵀ * Xᵀ - Aᵀ) * X * Θᵀᵀ from by
      simp only [transpose_sub, transpose_mul, transpose_transpose, Matrix.mul_assoc]]
  exact hasFDerivAt_asymPolarObj_X Aᵀ Y X Θᵀ
/-- For `γ = 1` and `Y ∈ St(n, r)`, the Euclidean gradient w.r.t. `X` equals `asymE`. -/
theorem euclidGradX_eq_asymE [DecidableEq m] [DecidableEq r] (A : Matrix m n ℝ) (X : Matrix m r ℝ)
    {Y : Matrix n r ℝ} (hY : Y ∈ stiefelMatrixSet n r) :
    let Θ := Xᵀ * A * Y; (X * Θ * Yᵀ - A) * Y * Θᵀ = asymE A X Y Θ := by
  intro Θ; rw [asymE_def]; simp only [Matrix.sub_mul, Matrix.neg_mul, Matrix.one_mul,
    Matrix.mul_assoc]
  rw [← Matrix.mul_assoc Yᵀ Y _, isOrthonormalCols_iff.mp (mem_stiefelMatrixSet_iff.mp hY),
    Matrix.one_mul, show X * (Θ * Θᵀ) = X * (Xᵀ * (A * (Y * Θᵀ))) by
      simp only [Θ, Matrix.mul_assoc]]; abel
/-- For `γ = 1` and `X ∈ St(m, r)`, the Euclidean gradient w.r.t. `Y` equals `asymF`. -/
theorem euclidGradY_eq_asymF [DecidableEq n] [DecidableEq r] (A : Matrix m n ℝ)
    {X : Matrix m r ℝ} (hX : X ∈ stiefelMatrixSet m r) (Y : Matrix n r ℝ) :
    let Θ := Xᵀ * A * Y; (X * Θ * Yᵀ - A)ᵀ * X * Θ = asymF A X Y Θ := by classical
  have h := euclidGradX_eq_asymE Aᵀ Y hX; dsimp only at h ⊢; rw [← asymE_transpose A X Y _]
  simpa only [transpose_sub, transpose_mul, transpose_transpose, Matrix.mul_assoc] using h
/-- For `X ∈ St(m, r)`, `Xᵀ * asymE A X Y Θ = 0`. -/
theorem transpose_mul_asymE_eq_zero [DecidableEq m] [DecidableEq r] (A : Matrix m n ℝ)
    {X : Matrix m r ℝ} (hX : X ∈ stiefelMatrixSet m r) (Y : Matrix n r ℝ) (Θ : Matrix r r ℝ) :
    Xᵀ * asymE A X Y Θ = 0 := by
  rw [asymE_def]; simp only [Matrix.neg_mul, Matrix.mul_neg, Matrix.mul_assoc]
  rw [← Matrix.mul_assoc Xᵀ ((1 : Matrix m m ℝ) - X * Xᵀ) _, Matrix.mul_sub, Matrix.mul_one,
    ← Matrix.mul_assoc Xᵀ X Xᵀ, isOrthonormalCols_iff.mp (mem_stiefelMatrixSet_iff.mp hX),
    Matrix.one_mul, sub_self, Matrix.zero_mul, neg_zero]
/-- For `Y ∈ St(n, r)`, `Yᵀ * asymF A X Y Θ = 0`. -/
theorem transpose_mul_asymF_eq_zero [DecidableEq n] [DecidableEq r] (A : Matrix m n ℝ)
    (X : Matrix m r ℝ) {Y : Matrix n r ℝ} (hY : Y ∈ stiefelMatrixSet n r) (Θ : Matrix r r ℝ) :
    Yᵀ * asymF A X Y Θ = 0 := by classical
  rw [← asymE_transpose]; exact transpose_mul_asymE_eq_zero Aᵀ hY X Θᵀ
/-- For `X ∈ St(m, r)`, `asymE A X Y Θ ∈ stiefelTangentSubspace X`. -/
theorem asymE_mem_stiefelTangentSubspace [DecidableEq m] [DecidableEq r] (A : Matrix m n ℝ)
    {X : Matrix m r ℝ} (hX : X ∈ stiefelMatrixSet m r) (Y : Matrix n r ℝ) (Θ : Matrix r r ℝ) :
    asymE A X Y Θ ∈ stiefelTangentSubspace X := by
  have h0 := transpose_mul_asymE_eq_zero A hX Y Θ
  rw [mem_stiefelTangentSubspace_iff, h0, show (asymE A X Y Θ)ᵀ * X = 0 from by
    simpa [transpose_mul] using congrArg transpose h0, add_zero]
/-- For `Y ∈ St(n, r)`, `asymF A X Y Θ ∈ stiefelTangentSubspace Y`. -/
theorem asymF_mem_stiefelTangentSubspace [DecidableEq n] [DecidableEq r] (A : Matrix m n ℝ)
    (X : Matrix m r ℝ) {Y : Matrix n r ℝ} (hY : Y ∈ stiefelMatrixSet n r) (Θ : Matrix r r ℝ) :
    asymF A X Y Θ ∈ stiefelTangentSubspace Y := by classical
  rw [← asymE_transpose]; exact asymE_mem_stiefelTangentSubspace Aᵀ hY X Θᵀ
/-- Under `γ = 1`, the canonical Stiefel gradient of `asymPolarObj` at `X` equals `asymE`. -/
theorem stiefelCanonicalGrad_euclidGradX_eq_asymE [DecidableEq m] [DecidableEq r]
    (A : Matrix m n ℝ) {X : Matrix m r ℝ} (hX : X ∈ stiefelMatrixSet m r) {Y : Matrix n r ℝ}
    (hY : Y ∈ stiefelMatrixSet n r) :
    let Θ := Xᵀ * A * Y; stiefelCanonicalGrad X ((X * Θ * Yᵀ - A) * Y * Θᵀ) = asymE A X Y Θ := by
  intro Θ; dsimp only [Θ]; rw [stiefelCanonicalGrad_def, euclidGradX_eq_asymE A X hY,
    Matrix.mul_assoc X, show (asymE A X Y (Xᵀ * A * Y))ᵀ * X = 0 from by
      simpa [transpose_mul] using congrArg transpose (transpose_mul_asymE_eq_zero A hX Y _),
    Matrix.mul_zero, sub_zero]
/-- Under `γ = 1`, the Euclidean tangent projection of `∇_X f` equals `asymE`. -/
theorem stiefelTangentProj_euclidGradX_eq_asymE [DecidableEq m] [DecidableEq r] (A : Matrix m n ℝ)
    {X : Matrix m r ℝ} (hX : X ∈ stiefelMatrixSet m r) {Y : Matrix n r ℝ}
    (hY : Y ∈ stiefelMatrixSet n r) :
    let Θ := Xᵀ * A * Y; stiefelTangentProj X ((X * Θ * Yᵀ - A) * Y * Θᵀ) = asymE A X Y Θ := by
  intro Θ; dsimp only [Θ]; rw [euclidGradX_eq_asymE A X hY]
  exact stiefelTangentProj_eq_self_of_mem (asymE_mem_stiefelTangentSubspace A hX Y _)
/-- Under `γ = 1`, the canonical Stiefel gradient of `asymPolarObj` at `Y` equals `asymF`. -/
theorem stiefelCanonicalGrad_euclidGradY_eq_asymF [DecidableEq n] [DecidableEq r]
    (A : Matrix m n ℝ) {X : Matrix m r ℝ} (hX : X ∈ stiefelMatrixSet m r) {Y : Matrix n r ℝ}
    (hY : Y ∈ stiefelMatrixSet n r) :
    let Θ := Xᵀ * A * Y; stiefelCanonicalGrad Y ((X * Θ * Yᵀ - A)ᵀ * X * Θ) = asymF A X Y Θ := by
  intro Θ; dsimp only [Θ]; rw [stiefelCanonicalGrad_def, euclidGradY_eq_asymF A hX Y,
    Matrix.mul_assoc Y, show (asymF A X Y (Xᵀ * A * Y))ᵀ * Y = 0 from by
      simpa [transpose_mul] using congrArg transpose (transpose_mul_asymF_eq_zero A X hY _),
    Matrix.mul_zero, sub_zero]
/-- Under `γ = 1`, the Euclidean tangent projection of `∇_Y f` equals `asymF`. -/
theorem stiefelTangentProj_euclidGradY_eq_asymF [DecidableEq n] [DecidableEq r] (A : Matrix m n ℝ)
    {X : Matrix m r ℝ} (hX : X ∈ stiefelMatrixSet m r) {Y : Matrix n r ℝ}
    (hY : Y ∈ stiefelMatrixSet n r) :
    let Θ := Xᵀ * A * Y; stiefelTangentProj Y ((X * Θ * Yᵀ - A)ᵀ * X * Θ) = asymF A X Y Θ := by
  intro Θ; dsimp only [Θ]; rw [euclidGradY_eq_asymF A hX Y]
  exact stiefelTangentProj_eq_self_of_mem (asymF_mem_stiefelTangentSubspace A X hY _)
/-- Polar retraction preserves Stiefel membership for any `D ∈ T_Z St(m, r)` and `η : ℝ`. -/
theorem polarRetractStep_mem_stiefel [DecidableEq r] (η : ℝ) {Z D : Matrix m r ℝ}
    (hZ : Z ∈ stiefelMatrixSet m r) (hD : D ∈ stiefelTangentSubspace Z) :
    polarRetractStep η Z D ∈ stiefelMatrixSet m r := by
  let S : Matrix r r ℝ := 1 + (η ^ 2) • (Dᵀ * D)
  have hgram : (Z - η • D)ᵀ * (Z - η • D) = S := by
    have hD' := eq_neg_of_add_eq_zero_left (mem_stiefelTangentSubspace_iff.mp hD)
    rw [transpose_sub, transpose_smul, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub,
      Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← sq,
      isOrthonormalCols_iff.mp (mem_stiefelMatrixSet_iff.mp hZ), hD', smul_neg]
    simp only [S]; abel
  rw [mem_stiefelMatrixSet_iff, isOrthonormalCols_iff, polarRetractStep_def, transpose_mul,
    Matrix.mul_assoc ((CFC.sqrt S)⁻¹)ᵀ (Z - η • D)ᵀ _, ← Matrix.mul_assoc (Z - η • D)ᵀ, hgram,
    ← Matrix.mul_assoc ((CFC.sqrt S)⁻¹)ᵀ S]
  exact inv_cfcSqrt_congr_one
    (PosDef.one.add_posSemidef ((posSemidef_transpose_mul_self D).smul (sq_nonneg η)))
/-- One step of Algorithm 1 preserves Stiefel membership for any `η, γ : ℝ`. -/
theorem asymRGDStep_mem_stiefel [DecidableEq m] [DecidableEq n] [DecidableEq r]
    (A : Matrix m n ℝ) (η γ : ℝ) {s : AsymRGDState m n r} (hsX : s.X ∈ stiefelMatrixSet m r)
    (hsY : s.Y ∈ stiefelMatrixSet n r) : (asymRGDStep A η γ s).X ∈ stiefelMatrixSet m r ∧
      (asymRGDStep A η γ s).Y ∈ stiefelMatrixSet n r := by
  rw [asymRGDStep_def]
  exact ⟨polarRetractStep_mem_stiefel η hsX (asymE_mem_stiefelTangentSubspace A hsX s.Y _),
    polarRetractStep_mem_stiefel η hsY (asymF_mem_stiefelTangentSubspace A s.X hsY _)⟩
/-- Every iterate `(X_t, Y_t)` of Algorithm 1 stays on `St(m, r) × St(n, r)` for all `t : ℕ`. -/
theorem asymRGDIter_mem_stiefel [DecidableEq m] [DecidableEq n] [DecidableEq r]
    (A : Matrix m n ℝ) (η γ : ℝ) {s₀ : AsymRGDState m n r} (hs₀X : s₀.X ∈ stiefelMatrixSet m r)
    (hs₀Y : s₀.Y ∈ stiefelMatrixSet n r) (t : ℕ) :
    (asymRGDIter A η γ s₀ t).X ∈ stiefelMatrixSet m r ∧
      (asymRGDIter A η γ s₀ t).Y ∈ stiefelMatrixSet n r := by
  refine Nat.rec (by simp [hs₀X, hs₀Y]) (fun t ih ↦ ?_) t
  rw [asymRGDIter_succ]; exact asymRGDStep_mem_stiefel A η γ ih.1 ih.2
end SecB1

/-! ### 2. General Dynamics and Gradient Norm Bounds (Sec B.2) -/
section SecB2
variable {m n r rA : ℕ}
/-- For `γ = 1` and `A = U * diagonal σ * Vᵀ`, `Θ_t = Φ_tᵀ * Σ * Ψ_t`. -/
theorem asymTheta_one_eq {U : Matrix (Fin m) (Fin rA) ℝ} {V : Matrix (Fin n) (Fin rA) ℝ}
    {σ : Fin rA → ℝ} (s : AsymRGDState (Fin m) (Fin n) (Fin r)) :
    asymTheta (U * diagonal σ * Vᵀ) 1 s = (Uᵀ * s.X)ᵀ * diagonal σ * (Vᵀ * s.Y) := by
  rw [asymTheta_one]; simp only [transpose_mul, transpose_transpose, Matrix.mul_assoc]
/-- `Uᵀ * E_t = -(1 - Φ_t * Φ_tᵀ) * Σ * Ψ_t * Θ_tᵀ` (Appendix B.2). -/
theorem transpose_mul_asymE_eq {U : Matrix (Fin m) (Fin rA) ℝ}
    (hU : U ∈ stiefelMatrixSet (Fin m) (Fin rA)) (V : Matrix (Fin n) (Fin rA) ℝ)
    (σ : Fin rA → ℝ) (X : Matrix (Fin m) (Fin r) ℝ) (Y : Matrix (Fin n) (Fin r) ℝ)
    (Θ : Matrix (Fin r) (Fin r) ℝ) : Uᵀ * asymE (U * diagonal σ * Vᵀ) X Y Θ =
      -((1 : Matrix (Fin rA) (Fin rA) ℝ) - (Uᵀ * X) * (Uᵀ * X)ᵀ) *
        diagonal σ * (Vᵀ * Y) * Θᵀ := by
  have h1 : Uᵀ * (1 - X * Xᵀ) * U = 1 - (Uᵀ * X) * (Uᵀ * X)ᵀ := by
    rw [Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul,
      isOrthonormalCols_iff.mp (mem_stiefelMatrixSet_iff.mp hU)]
    simp only [transpose_mul, transpose_transpose, Matrix.mul_assoc]
  rw [asymE_def]; simp only [Matrix.neg_mul, Matrix.mul_neg]; congr 1
  simp only [← Matrix.mul_assoc]; rw [h1]
/-- `E_tᵀ * E_t = Θ_t * Ψ_tᵀ * Σ * (1 - Φ_t * Φ_tᵀ) * Σ * Ψ_t * Θ_tᵀ` (Appendix B.2). -/
theorem asymE_transpose_mul_asymE_eq {U : Matrix (Fin m) (Fin rA) ℝ}
    (hU : U ∈ stiefelMatrixSet (Fin m) (Fin rA)) (V : Matrix (Fin n) (Fin rA) ℝ)
    (σ : Fin rA → ℝ) {X : Matrix (Fin m) (Fin r) ℝ} (hX : X ∈ stiefelMatrixSet (Fin m) (Fin r))
    (Y : Matrix (Fin n) (Fin r) ℝ) (Θ : Matrix (Fin r) (Fin r) ℝ) :
    let E := asymE (U * diagonal σ * Vᵀ) X Y Θ; let Φ := Uᵀ * X; let Ψ := Vᵀ * Y
    let D := diagonal σ; Eᵀ * E = Θ * Ψᵀ * D * (1 - Φ * Φᵀ) * D * Ψ * Θᵀ := by
  intro E Φ Ψ D
  have hid : ((1 : Matrix (Fin m) (Fin m) ℝ) - X * Xᵀ) * (1 - X * Xᵀ) = 1 - X * Xᵀ := by
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one,
      Matrix.mul_assoc X Xᵀ (X * Xᵀ), ← Matrix.mul_assoc Xᵀ X Xᵀ,
      isOrthonormalCols_iff.mp (mem_stiefelMatrixSet_iff.mp hX), Matrix.one_mul]; abel
  have hmid : Uᵀ * ((1 - X * Xᵀ) * U) = 1 - Φ * Φᵀ := by
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub,
      isOrthonormalCols_iff.mp (mem_stiefelMatrixSet_iff.mp hU)]
    simp only [Φ, transpose_mul, transpose_transpose, Matrix.mul_assoc]
  dsimp only [E]; rw [asymE_def]; simp only [Matrix.neg_mul, transpose_neg, Matrix.mul_neg,
    neg_neg, transpose_mul, transpose_transpose, diagonal_transpose, transpose_sub, transpose_one,
    Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (1 - X * Xᵀ) (1 - X * Xᵀ), hid, ← Matrix.mul_assoc (1 - X * Xᵀ) U _,
    ← Matrix.mul_assoc Uᵀ ((1 - X * Xᵀ) * U) _, hmid]
  simp only [Φ, Ψ, D, transpose_mul, transpose_transpose, Matrix.mul_assoc]
/-- For `X ∈ St(m, r)` and `U ∈ St(m, rA)`, `Φ * Φᵀ` and `1 - Φ * Φᵀ` are PSD with norm `≤ 1`. -/
theorem posSemidef_phi_mul_transpose_and_one_sub {U : Matrix (Fin m) (Fin rA) ℝ}
    (hU : U ∈ stiefelMatrixSet (Fin m) (Fin rA)) {X : Matrix (Fin m) (Fin r) ℝ}
    (hX : X ∈ stiefelMatrixSet (Fin m) (Fin r)) : let Φ := Uᵀ * X
    (Φ * Φᵀ).PosSemidef ∧ (1 - Φ * Φᵀ).PosSemidef ∧
      (1 - Φ * Φᵀ).singularValue 0 ∈ Set.Icc (0 : ℝ) 1 := by
  intro Φ
  have hΦ_psd : (Φ * Φᵀ).PosSemidef := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using posSemidef_self_mul_conjTranspose Φ
  have h1Φ_psd : (1 - Φ * Φᵀ).PosSemidef := Matrix.le_iff.mp <| by
    simpa only [one_smul] using le_smul_one_of_spec_le (β := 1) (by
      simpa only [conjTranspose_eq_transpose_of_trivial] using hΦ_psd.isHermitian) (by
      rw [spectralNorm_mul_transpose_self]; nlinarith [specNorm_stiefel_mul hU hX,
        spectralNorm_nonneg Φ])
  refine ⟨hΦ_psd, h1Φ_psd, singularValue_nonneg _ 0, ?_⟩; rw [singularValue_zero_eq_spectralNorm]
  exact spectralNorm_le_one_of_psd_le_one h1Φ_psd (by simpa only [sub_sub_cancel] using hΦ_psd)
private lemma specNorm_theta_one_le {U : Matrix (Fin m) (Fin rA) ℝ}
    (hU : U ∈ stiefelMatrixSet (Fin m) (Fin rA)) {V : Matrix (Fin n) (Fin rA) ℝ}
    (hV : V ∈ stiefelMatrixSet (Fin n) (Fin rA)) {σ : Fin rA → ℝ} (hσ_nn : ∀ i, 0 ≤ σ i)
    (hσ_hi : ∀ i, σ i ≤ 1) {X : Matrix (Fin m) (Fin r) ℝ}
    (hX : X ∈ stiefelMatrixSet (Fin m) (Fin r)) {Y : Matrix (Fin n) (Fin r) ℝ}
    (hY : Y ∈ stiefelMatrixSet (Fin n) (Fin r)) :
    spectralNorm ((Uᵀ * X)ᵀ * diagonal σ * (Vᵀ * Y)) ≤ 1 :=
  (spectralNorm_sandwich (by rw [spectralNorm_transpose]; exact specNorm_stiefel_mul hU hX)
    (specNorm_stiefel_mul hV hY)).trans (spectralNorm_diag_le_one hσ_nn hσ_hi)
/-- **Gradient norm bound (`eq.apdx.ub-GG`, Appendix B.2)**. -/
theorem asymE_gram_singularValue_zero_le {U : Matrix (Fin m) (Fin rA) ℝ}
    (hU : U ∈ stiefelMatrixSet (Fin m) (Fin rA)) {V : Matrix (Fin n) (Fin rA) ℝ}
    (hV : V ∈ stiefelMatrixSet (Fin n) (Fin rA)) {σ : Fin rA → ℝ} (hσ_nn : ∀ i, 0 ≤ σ i)
    (hσ_hi : ∀ i, σ i ≤ 1) {s : AsymRGDState (Fin m) (Fin n) (Fin r)}
    (hsX : s.X ∈ stiefelMatrixSet (Fin m) (Fin r))
    (hsY : s.Y ∈ stiefelMatrixSet (Fin n) (Fin r)) :
    let A := U * diagonal σ * Vᵀ; let Θ := asymTheta A 1 s; let E := asymE A s.X s.Y Θ
    (Eᵀ * E).singularValue 0 ≤ (1 - (Uᵀ * s.X) * (Uᵀ * s.X)ᵀ).singularValue 0 := by
  intro A Θ E; rw [singularValue_zero_eq_spectralNorm, singularValue_zero_eq_spectralNorm]
  have hE := asymE_transpose_mul_asymE_eq hU V σ hsX s.Y Θ; dsimp only at hE; rw [hE]
  have hΘ : spectralNorm Θᵀ ≤ 1 := by rw [spectralNorm_transpose]; simpa only [Θ, A,
    asymTheta_one_eq] using specNorm_theta_one_le hU hV hσ_nn hσ_hi hsX hsY
  have hR : spectralNorm (diagonal σ * (Vᵀ * s.Y) * Θᵀ) ≤ 1 := (spectralNorm_sandwich
    (spectralNorm_diag_le_one hσ_nn hσ_hi) hΘ).trans (specNorm_stiefel_mul hV hsY)
  have hL : spectralNorm (Θ * (Vᵀ * s.Y)ᵀ * diagonal σ) ≤ 1 := by
    rw [← spectralNorm_transpose]
    simpa only [transpose_mul, transpose_transpose, diagonal_transpose, Matrix.mul_assoc] using hR
  simpa only [Matrix.mul_assoc] using spectralNorm_sandwich hL hR
/-- Exact one-step recurrence for `Φ_{t+1} = Uᵀ * X_{t+1}` when `γ = 1`. -/
theorem asymPhi_step_eq {U : Matrix (Fin m) (Fin rA) ℝ}
    (hU : U ∈ stiefelMatrixSet (Fin m) (Fin rA)) (V : Matrix (Fin n) (Fin rA) ℝ)
    (σ : Fin rA → ℝ) (η : ℝ) (s : AsymRGDState (Fin m) (Fin n) (Fin r)) :
    let A := U * diagonal σ * Vᵀ; let Θ := asymTheta A 1 s; let E := asymE A s.X s.Y Θ
    let Φ := Uᵀ * s.X; let Ψ := Vᵀ * s.Y; let D := diagonal σ
    Uᵀ * (asymRGDStep A η 1 s).X =
      (1 + η • ((1 - Φ * Φᵀ) * D * Ψ * Ψᵀ * D)) * Φ * (CFC.sqrt (1 + (η ^ 2) • (Eᵀ * E)))⁻¹ := by
  intro A Θ E Φ Ψ D; rw [asymRGDStep_def]; dsimp only; rw [polarRetractStep_def,
    ← Matrix.mul_assoc]; congr 1
  rw [Matrix.mul_sub, Matrix.mul_smul, transpose_mul_asymE_eq hU V σ s.X s.Y _, asymTheta_one_eq]
  simp only [Φ, Ψ, D, transpose_mul, transpose_transpose, diagonal_transpose, Matrix.add_mul,
    Matrix.one_mul, Matrix.smul_mul, Matrix.neg_mul, smul_neg, sub_neg_eq_add, Matrix.mul_assoc]
/-- **Alignment Gram recurrence (`eq.phiphi`, Appendix B.2)** for `γ = 1`. -/
theorem asymPhi_mul_transpose_step_eq {U : Matrix (Fin m) (Fin rA) ℝ}
    (hU : U ∈ stiefelMatrixSet (Fin m) (Fin rA)) (V : Matrix (Fin n) (Fin rA) ℝ)
    (σ : Fin rA → ℝ) (η : ℝ) (s : AsymRGDState (Fin m) (Fin n) (Fin r)) :
    let A := U * diagonal σ * Vᵀ; let Θ := asymTheta A 1 s; let E := asymE A s.X s.Y Θ
    let Φ := Uᵀ * s.X; let Φ' := Uᵀ * (asymRGDStep A η 1 s).X; let Ψ := Vᵀ * s.Y
    let D := diagonal σ; Φ' * Φ'ᵀ = (1 + η • ((1 - Φ * Φᵀ) * D * Ψ * Ψᵀ * D)) * Φ *
      (1 + (η ^ 2) • (Eᵀ * E))⁻¹ * Φᵀ * (1 + η • (D * Ψ * Ψᵀ * D * (1 - Φ * Φᵀ))) := by
  intro A Θ E Φ Φ' Ψ D; have hΦ' := asymPhi_step_eq hU V σ η s
  dsimp only [A, Θ, E, Φ, Φ', Ψ, D] at hΦ' ⊢; rw [hΦ', transpose_mul _ (CFC.sqrt _)⁻¹,
    transpose_mul _ (Uᵀ * s.X), Matrix.mul_assoc (_ * (Uᵀ * s.X)) (CFC.sqrt _)⁻¹]
  rw [← Matrix.mul_assoc (CFC.sqrt _)⁻¹ ((CFC.sqrt _)⁻¹)ᵀ,
    inv_cfcSqrt_mul_tr (PosDef.one.add_posSemidef
      ((posSemidef_transpose_mul_self _).smul (sq_nonneg η)))]
  simp only [transpose_add, transpose_one, transpose_smul, transpose_mul, transpose_sub,
    transpose_transpose, diagonal_transpose, Matrix.mul_assoc]
/-- `Vᵀ * F_t = -(1 - Ψ_t * Ψ_tᵀ) * Σ * Φ_t * Θ_t` (Appendix B.2). -/
theorem transpose_mul_asymF_eq (U : Matrix (Fin m) (Fin rA) ℝ) {V : Matrix (Fin n) (Fin rA) ℝ}
    (hV : V ∈ stiefelMatrixSet (Fin n) (Fin rA)) (σ : Fin rA → ℝ) (X : Matrix (Fin m) (Fin r) ℝ)
    (Y : Matrix (Fin n) (Fin r) ℝ) (Θ : Matrix (Fin r) (Fin r) ℝ) :
    Vᵀ * asymF (U * diagonal σ * Vᵀ) X Y Θ =
      -((1 : Matrix (Fin rA) (Fin rA) ℝ) - (Vᵀ * Y) * (Vᵀ * Y)ᵀ) * diagonal σ * (Uᵀ * X) * Θ := by
  have h := transpose_mul_asymE_eq hV U σ Y X Θᵀ
  rwa [diag_svd_tr, asymE_transpose, transpose_transpose] at h
/-- `F_tᵀ * F_t = Θ_tᵀ * Φ_tᵀ * Σ * (1 - Ψ_t * Ψ_tᵀ) * Σ * Φ_t * Θ_t` (Appendix B.2). -/
theorem asymF_transpose_mul_asymF_eq (U : Matrix (Fin m) (Fin rA) ℝ)
    {V : Matrix (Fin n) (Fin rA) ℝ} (hV : V ∈ stiefelMatrixSet (Fin n) (Fin rA)) (σ : Fin rA → ℝ)
    (X : Matrix (Fin m) (Fin r) ℝ) {Y : Matrix (Fin n) (Fin r) ℝ}
    (hY : Y ∈ stiefelMatrixSet (Fin n) (Fin r)) (Θ : Matrix (Fin r) (Fin r) ℝ) :
    let F := asymF (U * diagonal σ * Vᵀ) X Y Θ; let Φ := Uᵀ * X; let Ψ := Vᵀ * Y
    let D := diagonal σ; Fᵀ * F = Θᵀ * Φᵀ * D * (1 - Ψ * Ψᵀ) * D * Φ * Θ := by
  have h := asymE_transpose_mul_asymE_eq hV U σ hY X Θᵀ
  dsimp only at h ⊢; rwa [diag_svd_tr, asymE_transpose, transpose_transpose] at h
/-- **Gradient norm bound (`eq.apdx.ub-FF`, Appendix B.2)**. -/
theorem asymF_gram_singularValue_zero_le {U : Matrix (Fin m) (Fin rA) ℝ}
    (hU : U ∈ stiefelMatrixSet (Fin m) (Fin rA)) {V : Matrix (Fin n) (Fin rA) ℝ}
    (hV : V ∈ stiefelMatrixSet (Fin n) (Fin rA)) {σ : Fin rA → ℝ} (hσ_nn : ∀ i, 0 ≤ σ i)
    (hσ_hi : ∀ i, σ i ≤ 1) {s : AsymRGDState (Fin m) (Fin n) (Fin r)}
    (hsX : s.X ∈ stiefelMatrixSet (Fin m) (Fin r))
    (hsY : s.Y ∈ stiefelMatrixSet (Fin n) (Fin r)) :
    let A := U * diagonal σ * Vᵀ; let Θ := asymTheta A 1 s; let F := asymF A s.X s.Y Θ
    (Fᵀ * F).singularValue 0 ≤ (1 - (Vᵀ * s.Y) * (Vᵀ * s.Y)ᵀ).singularValue 0 := by
  have h := asymE_gram_singularValue_zero_le hV hU hσ_nn hσ_hi hsY hsX (s := swapState s)
  dsimp only at h ⊢; rwa [asymE_swap] at h
/-- Exact one-step recurrence for `Ψ_{t+1} = Vᵀ * Y_{t+1}` when `γ = 1`. -/
theorem asymPsi_step_eq (U : Matrix (Fin m) (Fin rA) ℝ) {V : Matrix (Fin n) (Fin rA) ℝ}
    (hV : V ∈ stiefelMatrixSet (Fin n) (Fin rA)) (σ : Fin rA → ℝ) (η : ℝ)
    (s : AsymRGDState (Fin m) (Fin n) (Fin r)) :
    let A := U * diagonal σ * Vᵀ; let Θ := asymTheta A 1 s; let F := asymF A s.X s.Y Θ
    let Φ := Uᵀ * s.X; let Ψ := Vᵀ * s.Y; let D := diagonal σ
    Vᵀ * (asymRGDStep A η 1 s).Y =
      (1 + η • ((1 - Ψ * Ψᵀ) * D * Φ * Φᵀ * D)) * Ψ * (CFC.sqrt (1 + (η ^ 2) • (Fᵀ * F)))⁻¹ := by
  have h := asymPhi_step_eq hV U σ η (swapState s)
  dsimp only at h ⊢; rw [asymRGDStep_Y_swap]; rwa [asymE_swap] at h
/-- **Alignment Gram recurrence (`eq.psipsi`, Appendix B.2)** for `γ = 1`. -/
theorem asymPsi_mul_transpose_step_eq (U : Matrix (Fin m) (Fin rA) ℝ)
    {V : Matrix (Fin n) (Fin rA) ℝ} (hV : V ∈ stiefelMatrixSet (Fin n) (Fin rA)) (σ : Fin rA → ℝ)
    (η : ℝ) (s : AsymRGDState (Fin m) (Fin n) (Fin r)) :
    let A := U * diagonal σ * Vᵀ; let Θ := asymTheta A 1 s; let F := asymF A s.X s.Y Θ
    let Φ := Uᵀ * s.X; let Ψ := Vᵀ * s.Y; let Ψ' := Vᵀ * (asymRGDStep A η 1 s).Y
    let D := diagonal σ; Ψ' * Ψ'ᵀ = (1 + η • ((1 - Ψ * Ψᵀ) * D * Φ * Φᵀ * D)) * Ψ *
      (1 + (η ^ 2) • (Fᵀ * F))⁻¹ * Ψᵀ * (1 + η • (D * Φ * Φᵀ * D * (1 - Ψ * Ψᵀ))) := by
  have h := asymPhi_mul_transpose_step_eq hV U σ η (swapState s)
  dsimp only at h ⊢; rw [asymRGDStep_Y_swap]; rwa [asymE_swap] at h
end SecB2

/-! ### 3. Increasing Alignment (Sec B.4 and `lem:increasing-alignment`) -/
section SecB4
variable {m n r rA : ℕ} (hrA : 1 ≤ rA)
  {U : Matrix (Fin m) (Fin rA) ℝ} (hU : U ∈ stiefelMatrixSet (Fin m) (Fin rA))
  {V : Matrix (Fin n) (Fin rA) ℝ} (hV : V ∈ stiefelMatrixSet (Fin n) (Fin rA))
  {σ : Fin rA → ℝ} {κ : ℝ} (hκ : 0 < κ) (hσ_lo : ∀ i, κ⁻¹ ≤ σ i) (hσ_hi : ∀ i, σ i ≤ 1)
  {η : ℝ} (hη0 : 0 ≤ η) (hη1 : η < 1)
include hrA hU hV hκ hσ_lo hσ_hi hη0 hη1
section StepBounds
variable {s : AsymRGDState (Fin m) (Fin n) (Fin r)}
  (hsX : s.X ∈ stiefelMatrixSet (Fin m) (Fin r)) (hsY : s.Y ∈ stiefelMatrixSet (Fin n) (Fin r))
include s hsX hsY
/-- Product form of `eq.apdx.discrete-psl-goal` (Appendix B.4). -/
theorem asymPhi_trace_step_ge_mul : let A := U * diagonal σ * Vᵀ
    let Φ := Uᵀ * s.X; let Ψ := Vᵀ * s.Y; let Φ' := Uᵀ * (asymRGDStep A η 1 s).X
    let β := (1 - Φ * Φᵀ).singularValue 0; (1 - η ^ 2 * β) * ((Φ * Φᵀ).trace +
      2 * η * Ψ.singularValue (rA - 1) ^ 2 / κ ^ 2 * ((1 - Φ * Φᵀ) * (Φ * Φᵀ)).trace) ≤
        (Φ' * Φ'ᵀ).trace := by
  intro A Φ Ψ Φ' β; obtain ⟨hH0, hH1, -, hβ1⟩ := posSemidef_phi_mul_transpose_and_one_sub hU hsX
  let E := asymE A s.X s.Y (asymTheta A 1 s)
  have hE_ub : Eᵀ * E ≤ β • (1 : Matrix (Fin r) (Fin r) ℝ) :=
    le_smul_one_of_spec_le (posSemidef_transpose_mul_self E).isHermitian <| by
      rw [← singularValue_zero_eq_spectralNorm]
      exact asymE_gram_singularValue_zero_le hU hV
        (fun i ↦ (inv_nonneg.mpr hκ.le).trans (hσ_lo i)) hσ_hi hsX hsY
  have hrec := asymPhi_mul_transpose_step_eq hU V σ η s; dsimp only at hrec
  simpa only [mul_div_assoc'] using trace_step_ge_aux hrA Φ hH0 hH1 hκ hσ_lo Ψ (G := Eᵀ * E)
    (posSemidef_transpose_mul_self E) hE_ub hβ1 hη0 hη1 (Φ' * Φ'ᵀ) hrec
/-- **Alignment trace inequality (`eq.apdx.discrete-psl-goal`)**. -/
theorem asymPhi_trace_div_ge : let A := U * diagonal σ * Vᵀ; let Φ := Uᵀ * s.X
    let Ψ := Vᵀ * s.Y; let Φ' := Uᵀ * (asymRGDStep A η 1 s).X
    let β := (1 - Φ * Φᵀ).singularValue 0; (Φ * Φᵀ).trace + 2 * η *
      Ψ.singularValue (rA - 1) ^ 2 / κ ^ 2 * ((1 - Φ * Φᵀ) * (Φ * Φᵀ)).trace ≤
    (Φ' * Φ'ᵀ).trace / (1 - η ^ 2 * β) := by
  intro A Φ Ψ Φ' β; obtain ⟨-, -, hβ0, hβ1⟩ := posSemidef_phi_mul_transpose_and_one_sub hU hsX
  rw [le_div_iff₀ (by nlinarith : 0 < 1 - η ^ 2 * β), mul_comm]
  exact asymPhi_trace_step_ge_mul hrA hU hV hκ hσ_lo hσ_hi hη0 hη1 hsX hsY
/-- **Rearranged alignment gain (`eq.apdx.discrete-psl-goal-var`)**. -/
theorem asymPhi_trace_sub_ge : let A := U * diagonal σ * Vᵀ
    let Φ := Uᵀ * s.X; let Ψ := Vᵀ * s.Y; let Φ' := Uᵀ * (asymRGDStep A η 1 s).X
    let β := (1 - Φ * Φᵀ).singularValue 0; 2 * η * Ψ.singularValue (rA - 1) ^ 2 / κ ^ 2 *
      (1 - η ^ 2 * β) * ((1 - Φ * Φᵀ) * (Φ * Φᵀ)).trace - η ^ 2 * β * (Φ * Φᵀ).trace ≤
    (Φ' * Φ'ᵀ).trace - (Φ * Φᵀ).trace := by
  have h := asymPhi_trace_step_ge_mul hrA hU hV hκ hσ_lo hσ_hi hη0 hη1 hsX hsY
  dsimp only at h ⊢; linarith
/-- **Increasing alignment for `X_t` (`lemma.alignment-ascent`)**. -/
theorem asymPhi_trace_mono_step (hcond : let Φ := Uᵀ * s.X; let Ψ := Vᵀ * s.Y
      let β := (1 - Φ * Φᵀ).singularValue 0; η * β * (Φ * Φᵀ).trace ≤ 2 * (1 - η ^ 2 * β) *
        Ψ.singularValue (rA - 1) ^ 2 / κ ^ 2 * ((1 - Φ * Φᵀ) * (Φ * Φᵀ)).trace) :
    (Uᵀ * s.X * (Uᵀ * s.X)ᵀ).trace ≤ (Uᵀ * (asymRGDStep (U * diagonal σ * Vᵀ) η 1 s).X *
      (Uᵀ * (asymRGDStep (U * diagonal σ * Vᵀ) η 1 s).X)ᵀ).trace := by
  have hsub := asymPhi_trace_sub_ge hrA hU hV hκ hσ_lo hσ_hi hη0 hη1 hsX hsY
  have hηc := mul_le_mul_of_nonneg_left hcond hη0; dsimp only at hsub hηc
  ring_nf at hsub hηc; linarith
/-- Product form of `eq.apdx.discrete-psl-goal-psi` (Appendix B.4). -/
theorem asymPsi_trace_step_ge_mul : let A := U * diagonal σ * Vᵀ
    let Φ := Uᵀ * s.X; let Ψ := Vᵀ * s.Y; let Ψ' := Vᵀ * (asymRGDStep A η 1 s).Y
    let δ := (1 - Ψ * Ψᵀ).singularValue 0; (1 - η ^ 2 * δ) * ((Ψ * Ψᵀ).trace +
      2 * η * Φ.singularValue (rA - 1) ^ 2 / κ ^ 2 * ((1 - Ψ * Ψᵀ) * (Ψ * Ψᵀ)).trace) ≤
        (Ψ' * Ψ'ᵀ).trace := by
  have h := asymPhi_trace_step_ge_mul hrA hV hU hκ hσ_lo hσ_hi hη0 hη1 hsY hsX (s := swapState s)
  dsimp only at h ⊢; rwa [asymRGDStep_Y_swap]
/-- **Alignment trace inequality (`eq.apdx.discrete-psl-goal-psi`)**. -/
theorem asymPsi_trace_div_ge : let A := U * diagonal σ * Vᵀ; let Φ := Uᵀ * s.X
    let Ψ := Vᵀ * s.Y; let Ψ' := Vᵀ * (asymRGDStep A η 1 s).Y
    let δ := (1 - Ψ * Ψᵀ).singularValue 0; (Ψ * Ψᵀ).trace + 2 * η *
      Φ.singularValue (rA - 1) ^ 2 / κ ^ 2 * ((1 - Ψ * Ψᵀ) * (Ψ * Ψᵀ)).trace ≤
    (Ψ' * Ψ'ᵀ).trace / (1 - η ^ 2 * δ) := by
  intro A Φ Ψ Ψ' δ; obtain ⟨-, -, hδ0, hδ1⟩ := posSemidef_phi_mul_transpose_and_one_sub hV hsY
  rw [le_div_iff₀ (by nlinarith : 0 < 1 - η ^ 2 * δ), mul_comm]
  exact asymPsi_trace_step_ge_mul hrA hU hV hκ hσ_lo hσ_hi hη0 hη1 hsX hsY
/-- Rearranged `Ψ` alignment gain (`eq.apdx.discrete-psl-goal-var-psi`). -/
theorem asymPsi_trace_sub_ge : let A := U * diagonal σ * Vᵀ
    let Φ := Uᵀ * s.X; let Ψ := Vᵀ * s.Y; let Ψ' := Vᵀ * (asymRGDStep A η 1 s).Y
    let δ := (1 - Ψ * Ψᵀ).singularValue 0; 2 * η * Φ.singularValue (rA - 1) ^ 2 / κ ^ 2 *
      (1 - η ^ 2 * δ) * ((1 - Ψ * Ψᵀ) * (Ψ * Ψᵀ)).trace - η ^ 2 * δ * (Ψ * Ψᵀ).trace ≤
    (Ψ' * Ψ'ᵀ).trace - (Ψ * Ψᵀ).trace := by
  have h := asymPsi_trace_step_ge_mul hrA hU hV hκ hσ_lo hσ_hi hη0 hη1 hsX hsY
  dsimp only at h ⊢; linarith
/-- **Increasing alignment for `Y_t` (`lemma.alignment-ascent-psi`)**. -/
theorem asymPsi_trace_mono_step (hcond : let Φ := Uᵀ * s.X; let Ψ := Vᵀ * s.Y
      let δ := (1 - Ψ * Ψᵀ).singularValue 0; η * δ * (Ψ * Ψᵀ).trace ≤ 2 * (1 - η ^ 2 * δ) *
        Φ.singularValue (rA - 1) ^ 2 / κ ^ 2 * ((1 - Ψ * Ψᵀ) * (Ψ * Ψᵀ)).trace) :
    (Vᵀ * s.Y * (Vᵀ * s.Y)ᵀ).trace ≤ (Vᵀ * (asymRGDStep (U * diagonal σ * Vᵀ) η 1 s).Y *
      (Vᵀ * (asymRGDStep (U * diagonal σ * Vᵀ) η 1 s).Y)ᵀ).trace := by
  have h := asymPhi_trace_mono_step hrA hV hU hκ hσ_lo hσ_hi hη0 hη1 hsY hsX (s := swapState s)
  dsimp only at h ⊢; rw [asymRGDStep_Y_swap]; exact h hcond
end StepBounds
/-- **Main Text Lemma (`lem:increasing-alignment`)**. -/
theorem asymPhi_asymPsi_trace_mono_step {s₀ : AsymRGDState (Fin m) (Fin n) (Fin r)}
    (hs₀X : s₀.X ∈ stiefelMatrixSet (Fin m) (Fin r))
    (hs₀Y : s₀.Y ∈ stiefelMatrixSet (Fin n) (Fin r)) (t : ℕ)
    (hcondΦ : let A := U * diagonal σ * Vᵀ; let Φ := Uᵀ * (asymRGDIter A η 1 s₀ t).X
      let Ψ := Vᵀ * (asymRGDIter A η 1 s₀ t).Y; let β := (1 - Φ * Φᵀ).singularValue 0
      η * β * (Φ * Φᵀ).trace ≤ 2 * (1 - η ^ 2 * β) * Ψ.singularValue (rA - 1) ^ 2 / κ ^ 2 *
        ((1 - Φ * Φᵀ) * (Φ * Φᵀ)).trace)
    (hcondΨ : let A := U * diagonal σ * Vᵀ; let Φ := Uᵀ * (asymRGDIter A η 1 s₀ t).X
      let Ψ := Vᵀ * (asymRGDIter A η 1 s₀ t).Y; let δ := (1 - Ψ * Ψᵀ).singularValue 0
      η * δ * (Ψ * Ψᵀ).trace ≤ 2 * (1 - η ^ 2 * δ) * Φ.singularValue (rA - 1) ^ 2 / κ ^ 2 *
        ((1 - Ψ * Ψᵀ) * (Ψ * Ψᵀ)).trace) :
    let A := U * diagonal σ * Vᵀ
    let Φ_t := Uᵀ * (asymRGDIter A η 1 s₀ t).X; let Ψ_t := Vᵀ * (asymRGDIter A η 1 s₀ t).Y
    let Φ_next := Uᵀ * (asymRGDIter A η 1 s₀ (t + 1)).X
    let Ψ_next := Vᵀ * (asymRGDIter A η 1 s₀ (t + 1)).Y
    (Φ_t * Φ_tᵀ).trace ≤ (Φ_next * Φ_nextᵀ).trace ∧
      (Ψ_t * Ψ_tᵀ).trace ≤ (Ψ_next * Ψ_nextᵀ).trace := by
  have hm := asymRGDIter_mem_stiefel (U * diagonal σ * Vᵀ) η 1 hs₀X hs₀Y t; dsimp only
  rw [asymRGDIter_succ]; exact ⟨asymPhi_trace_mono_step hrA hU hV hκ hσ_lo hσ_hi hη0 hη1 hm.1 hm.2
    hcondΦ, asymPsi_trace_mono_step hrA hU hV hκ hσ_lo hσ_hi hη0 hη1 hm.1 hm.2 hcondΨ⟩
end SecB4

/-! ### 4. Non-Increasing Misalignment (Sec B.5: `lemma.residual`, `lemma.residual-psi`) -/
section SecB5
variable {m n r rA : ℕ}
/-- Exact one-step recurrence for `Ω_t = U_perpᵀ * X_t` when `γ = 1`. -/
theorem asymOmega_step_eq {U : Matrix (Fin m) (Fin rA) ℝ}
    {Uperp : Matrix (Fin m) (Fin (m - rA)) ℝ} (horth : Uᵀ * Uperp = 0)
    (V : Matrix (Fin n) (Fin rA) ℝ) (σ : Fin rA → ℝ) (η : ℝ)
    (s : AsymRGDState (Fin m) (Fin n) (Fin r)) :
    let A := U * diagonal σ * Vᵀ; let Θ := asymTheta A 1 s; let E := asymE A s.X s.Y Θ
    Uperpᵀ * (asymRGDStep A η 1 s).X =
      (Uperpᵀ * s.X) * (1 - η • (Θ * Θᵀ)) * (CFC.sqrt (1 + (η ^ 2) • (Eᵀ * E)))⁻¹ := by
  intro A Θ E; rw [asymRGDStep_def]; dsimp only; rw [polarRetractStep_def, ← Matrix.mul_assoc]
  congr 1; have hUpE : Uperpᵀ * E = (Uperpᵀ * s.X) * (Θ * Θᵀ) := by
    have hUpU := congrArg transpose horth
    simp only [transpose_mul, transpose_transpose, transpose_zero] at hUpU
    dsimp only [E]; rw [asymE_def]; simp only [Matrix.neg_mul, Matrix.mul_neg, Matrix.sub_mul,
      Matrix.one_mul, Matrix.mul_sub, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Uperpᵀ A _, show Uperpᵀ * A = 0 from by
      simp only [A, ← Matrix.mul_assoc, hUpU, Matrix.zero_mul], Matrix.zero_mul, zero_sub,
      neg_neg, show s.Xᵀ * (A * (s.Y * Θᵀ)) = Θ * Θᵀ from by
        dsimp only [Θ]; rw [asymTheta_one]; simp only [Matrix.mul_assoc]]
  rw [Matrix.mul_sub, Matrix.mul_smul, hUpE, Matrix.mul_sub, Matrix.mul_one, Matrix.mul_smul]
/-- Exact one-step recurrence for `Ωtilde_t = V_perpᵀ * Y_t` when `γ = 1`. -/
theorem asymOmegaTilde_step_eq (U : Matrix (Fin m) (Fin rA) ℝ) {V : Matrix (Fin n) (Fin rA) ℝ}
    {Vperp : Matrix (Fin n) (Fin (n - rA)) ℝ} (horth : Vᵀ * Vperp = 0) (σ : Fin rA → ℝ) (η : ℝ)
    (s : AsymRGDState (Fin m) (Fin n) (Fin r)) : let A := U * diagonal σ * Vᵀ
    let Θ := asymTheta A 1 s; let F := asymF A s.X s.Y Θ
    Vperpᵀ * (asymRGDStep A η 1 s).Y =
      (Vperpᵀ * s.Y) * (1 - η • (Θᵀ * Θ)) * (CFC.sqrt (1 + (η ^ 2) • (Fᵀ * F)))⁻¹ := by
  have h := asymOmega_step_eq horth U σ η (swapState s); dsimp only at h ⊢
  rw [asymRGDStep_Y_swap]; rwa [asymE_swap, asymTheta_swap, transpose_transpose] at h

section ResidualBounds
variable {U : Matrix (Fin m) (Fin rA) ℝ} (hU : U ∈ stiefelMatrixSet (Fin m) (Fin rA))
  {V : Matrix (Fin n) (Fin rA) ℝ} (hV : V ∈ stiefelMatrixSet (Fin n) (Fin rA))
  {σ : Fin rA → ℝ} (hσ_nn : ∀ i, 0 ≤ σ i) (hσ_hi : ∀ i, σ i ≤ 1)
  {η : ℝ} (hη0 : 0 ≤ η) (hη1 : η < 1)
include hU hV hσ_nn hσ_hi hη0 hη1
/-- **Non-increasing residual Gram (`lemma.residual` part 1)**. -/
theorem asymOmega_mul_transpose_antitone_step
    {Uperp : Matrix (Fin m) (Fin (m - rA)) ℝ} (horth : Uᵀ * Uperp = 0)
    {s : AsymRGDState (Fin m) (Fin n) (Fin r)} (hsX : s.X ∈ stiefelMatrixSet (Fin m) (Fin r))
    (hsY : s.Y ∈ stiefelMatrixSet (Fin n) (Fin r)) :
    let A := U * diagonal σ * Vᵀ; let Ω := Uperpᵀ * s.X
    let Ω' := Uperpᵀ * (asymRGDStep A η 1 s).X; Ω' * Ω'ᵀ ≤ Ω * Ωᵀ := by
  intro A Ω Ω'; let Θ := asymTheta A 1 s; let E := asymE A s.X s.Y Θ
  have hΘ : spectralNorm Θ ≤ 1 := by
    simpa only [Θ, A, asymTheta_one_eq] using specNorm_theta_one_le hU hV hσ_nn hσ_hi hsX hsY
  refine mul_tr_contraction_le (by simpa only [conjTranspose_eq_transpose_of_trivial] using
      posSemidef_self_mul_conjTranspose Θ) (by
    rw [spectralNorm_mul_transpose_self]; nlinarith [spectralNorm_nonneg Θ])
    (posSemidef_transpose_mul_self E) hη0 hη1 (asymOmega_step_eq horth V σ η s)
/-- **Non-increasing misalignment (`lemma.residual`)**: `σ_{r_A - 1}(Φ_t)^2` is monotone. -/
theorem asymPhi_minSingularValue_sq_mono_step (hrA : 1 ≤ rA)
    {s : AsymRGDState (Fin m) (Fin n) (Fin r)} (hsX : s.X ∈ stiefelMatrixSet (Fin m) (Fin r))
    (hsY : s.Y ∈ stiefelMatrixSet (Fin n) (Fin r)) : let A := U * diagonal σ * Vᵀ
    (Uᵀ * s.X).singularValue (rA - 1) ^ 2 ≤
      (Uᵀ * (asymRGDStep A η 1 s).X).singularValue (rA - 1) ^ 2 := by
  intro A; by_cases hr : rA ≤ r
  · obtain ⟨Uperp, -, horth, hsum⟩ :=
      exists_isOrthonormalCols_compl (mem_stiefelMatrixSet_iff.mp hU)
    have hsc1 := (singularValue_sq_add_compl_rev_eq_one hsX hsum ⟨rA - 1, by omega⟩).1
    have hsc2 := (singularValue_sq_add_compl_rev_eq_one
      (asymRGDStep_mem_stiefel A η 1 hsX hsY).1 hsum ⟨rA - 1, by omega⟩).1
    have hΩ := singularValue_sq_le_of_mul_transpose_le
      (asymOmega_mul_transpose_antitone_step hU hV hσ_nn hσ_hi hη0 hη1 horth hsX hsY) (r - rA)
    rw [show r - 1 - (rA - 1) = r - rA by omega] at hsc1 hsc2; linarith
  · rw [singularValue_eq_zero_of_rank_le (le_trans (rank_le_card_width _) (by simp; omega)),
      singularValue_eq_zero_of_rank_le (le_trans (rank_le_card_width _) (by simp; omega))]
/-- Multi-step monotonicity `σ_{r_A - 1}(Φ_0)^2 ≤ σ_{r_A - 1}(Φ_t)^2` for all `t : ℕ`. -/
theorem asymPhi_minSingularValue_sq_ge_init (hrA : 1 ≤ rA)
    {s₀ : AsymRGDState (Fin m) (Fin n) (Fin r)} (hs₀X : s₀.X ∈ stiefelMatrixSet (Fin m) (Fin r))
    (hs₀Y : s₀.Y ∈ stiefelMatrixSet (Fin n) (Fin r)) (t : ℕ) : let A := U * diagonal σ * Vᵀ
    (Uᵀ * s₀.X).singularValue (rA - 1) ^ 2 ≤
      (Uᵀ * (asymRGDIter A η 1 s₀ t).X).singularValue (rA - 1) ^ 2 := by
  refine Nat.rec (by simp) (fun t ih ↦ ?_) t; have hm := asymRGDIter_mem_stiefel
    (U * diagonal σ * Vᵀ) η 1 hs₀X hs₀Y t; dsimp only at ih ⊢; rw [asymRGDIter_succ]
  exact ih.trans (asymPhi_minSingularValue_sq_mono_step hU hV hσ_nn hσ_hi hη0 hη1 hrA hm.1 hm.2)
/-- **Non-increasing residual Gram (`lemma.residual-psi` part 1)**. -/
theorem asymOmegaTilde_mul_transpose_antitone_step
    {Vperp : Matrix (Fin n) (Fin (n - rA)) ℝ} (horth : Vᵀ * Vperp = 0)
    {s : AsymRGDState (Fin m) (Fin n) (Fin r)} (hsX : s.X ∈ stiefelMatrixSet (Fin m) (Fin r))
    (hsY : s.Y ∈ stiefelMatrixSet (Fin n) (Fin r)) :
    let A := U * diagonal σ * Vᵀ; let Ωt := Vperpᵀ * s.Y
    let Ωt' := Vperpᵀ * (asymRGDStep A η 1 s).Y; Ωt' * Ωt'ᵀ ≤ Ωt * Ωtᵀ := by
  have h := asymOmega_mul_transpose_antitone_step hV hU hσ_nn hσ_hi hη0 hη1 horth hsY hsX
    (s := swapState s); dsimp only at h ⊢; rwa [asymRGDStep_Y_swap]
/-- **Non-increasing misalignment (`lemma.residual-psi`)**: `σ_{r_A - 1}(Ψ_t)^2` is monotone. -/
theorem asymPsi_minSingularValue_sq_mono_step (hrA : 1 ≤ rA)
    {s : AsymRGDState (Fin m) (Fin n) (Fin r)} (hsX : s.X ∈ stiefelMatrixSet (Fin m) (Fin r))
    (hsY : s.Y ∈ stiefelMatrixSet (Fin n) (Fin r)) : let A := U * diagonal σ * Vᵀ
    (Vᵀ * s.Y).singularValue (rA - 1) ^ 2 ≤
      (Vᵀ * (asymRGDStep A η 1 s).Y).singularValue (rA - 1) ^ 2 := by
  have h := asymPhi_minSingularValue_sq_mono_step hV hU hσ_nn hσ_hi hη0 hη1 hrA hsY hsX
    (s := swapState s); dsimp only at h ⊢; rwa [asymRGDStep_Y_swap]
/-- Multi-step monotonicity `σ_{r_A - 1}(Ψ_0)^2 ≤ σ_{r_A - 1}(Ψ_t)^2` for all `t : ℕ`. -/
theorem asymPsi_minSingularValue_sq_ge_init (hrA : 1 ≤ rA)
    {s₀ : AsymRGDState (Fin m) (Fin n) (Fin r)} (hs₀X : s₀.X ∈ stiefelMatrixSet (Fin m) (Fin r))
    (hs₀Y : s₀.Y ∈ stiefelMatrixSet (Fin n) (Fin r)) (t : ℕ) : let A := U * diagonal σ * Vᵀ
    (Vᵀ * s₀.Y).singularValue (rA - 1) ^ 2 ≤
      (Vᵀ * (asymRGDIter A η 1 s₀ t).Y).singularValue (rA - 1) ^ 2 := by
  refine Nat.rec (by simp) (fun t ih ↦ ?_) t; have hm := asymRGDIter_mem_stiefel
    (U * diagonal σ * Vᵀ) η 1 hs₀X hs₀Y t; dsimp only at ih ⊢; rw [asymRGDIter_succ]
  exact ih.trans (asymPsi_minSingularValue_sq_mono_step hU hV hσ_nn hσ_hi hη0 hη1 hrA hm.1 hm.2)
end ResidualBounds
end SecB5
end Papers.arxiv_2506_03133
