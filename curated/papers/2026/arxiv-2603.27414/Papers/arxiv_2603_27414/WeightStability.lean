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
public import Papers.arxiv_2603_27414.Defs
public import Papers.arxiv_2603_27414.WeightDirection

import PaperLib.Analysis.Matrix.SpectralPseudoinverse
import Papers.arxiv_2603_27414.CoordSupport
import TauCeti.Analysis.Matrix.PosDef

/-!
# Uniform Coordinate Bounds for Scale-Invariant Optimal Weights

Pigeonhole gap argument establishing uniform boundedness of `optDirWeights ℐ A a ν I i` across
both active (`0 < ν₀ I`) and inactive (`ν₀ I = 0`) subsets near `(S, ν₀)` for `arXiv:2603.27414v1`.

## Source correspondence

* `sections/appendix/proofs.tex`: uniform weight boundedness for `\label{thm:asymptotic2}`
  (lines 78–142).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2603_27414

open Matrix
open scoped Matrix.Norms.L2Operator RealInnerProductSpace

/-! ### 2. Uniform coordinate bounds on `optDirWeights` -/

section WeightStability

variable {k : ℕ}

private lemma abs_mulVec_apply_le_opNorm_mul_sqrt {ι : Type*} [Fintype ι] [DecidableEq ι]
    (D : Matrix ι ι ℝ) (x : ι → ℝ) (i : ι) : |(D *ᵥ x) i| ≤ ‖D‖ * √(∑ j : ι, (x j) ^ 2) := by
  let xE : EuclideanSpace ℝ ι := WithLp.toLp 2 x
  rw [show |(D *ᵥ x) i| = ‖(toEuclideanCLM (𝕜 := ℝ) D xE).ofLp i‖ by
      rw [ofLp_toEuclideanCLM, Real.norm_eq_abs],
    ← show ‖xE‖ = √(∑ j : ι, (x j) ^ 2) by simp [xE, EuclideanSpace.norm_eq], cstar_norm_def]
  exact (PiLp.norm_apply_le _ i).trans (ContinuousLinearMap.le_opNorm _ xE)

private lemma abs_quadForm_le_opNorm_mul_sum_sq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (D : Matrix ι ι ℝ) (x : ι → ℝ) : |x ⬝ᵥ D *ᵥ x| ≤ ‖D‖ * ∑ j : ι, (x j) ^ 2 := by
  let xE : EuclideanSpace ℝ ι := WithLp.toLp 2 x
  rw [show x ⬝ᵥ D *ᵥ x = ⟪xE, toEuclideanCLM (𝕜 := ℝ) D xE⟫ by
      simp only [xE, PiLp.inner_apply, RCLike.inner_apply, conj_trivial, dotProduct,
        ofLp_toEuclideanCLM]; exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _,
    ← show ‖xE‖ ^ 2 = ∑ j : ι, (x j) ^ 2 by simp [xE, EuclideanSpace.norm_sq_eq], cstar_norm_def]
  exact (abs_real_inner_le_norm _ _).trans
    ((mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ xE) (norm_nonneg xE)).trans_eq
      (by ring))

private lemma psd_cauchy_schwarz {ι : Type*} [Fintype ι] {P : Matrix ι ι ℝ} (hP : P.PosSemidef)
    (x y : ι → ℝ) : (x ⬝ᵥ P *ᵥ y) ^ 2 ≤ (x ⬝ᵥ P *ᵥ x) * (y ⬝ᵥ P *ᵥ y) := by
  let a := x ⬝ᵥ P *ᵥ x; let b := x ⬝ᵥ P *ᵥ y; let c := y ⬝ᵥ P *ᵥ y
  have hyx : y ⬝ᵥ P *ᵥ x = b := by
    simpa only [b, dotProduct_mulVec, ← mulVec_transpose, show Pᵀ = P by simpa using
      hP.isHermitian.eq] using dotProduct_comm y (P *ᵥ x)
  have ha_nn : 0 ≤ a := by simpa only [star_trivial] using hP.dotProduct_mulVec_nonneg x
  rcases eq_or_lt_of_le ha_nn with ha0 | ha_pos
  · rw [show (x ⬝ᵥ P *ᵥ y) ^ 2 = b ^ 2 from rfl, show b = 0 by
      rw [← hyx, hP.dotProduct_mulVec_zero_iff.mp ha0.symm, dotProduct_zero]]
    simpa [a, c] using mul_nonneg ha_nn
      (by simpa [star_trivial] using hP.dotProduct_mulVec_nonneg y)
  · have hnn : 0 ≤ (a • y - b • x) ⬝ᵥ P *ᵥ (a • y - b • x) := by
      simpa only [star_trivial] using hP.dotProduct_mulVec_nonneg _
    simp only [sub_dotProduct, dotProduct_sub, mulVec_sub, smul_dotProduct, dotProduct_smul,
      mulVec_smul, smul_eq_mul, hyx] at hnn
    linarith [nonneg_of_mul_nonneg_right (by linear_combination hnn : 0 ≤ a * (a * c - b ^ 2))
      ha_pos]

private lemma quadForm_add_cross_pos {J : Type*} [Fintype J] [DecidableEq J] {k : ℕ}
    {A_I : Matrix J J ℝ} (hAI_pd : A_I.PosDef) {M_A M_inv Λ T : ℝ}
    (hAI_norm : ‖A_I‖ ≤ M_A) (hAI_inv_norm : ‖A_I⁻¹‖ ≤ M_inv) (hM_inv_nn : 0 ≤ M_inv)
    (hΛ_pos : 0 < Λ) (hΛ_alg : 4 * (k : ℝ) * M_A * M_inv ≤ Λ ^ 2)
    {w_I r_I : J → ℝ} (hw_ne : w_I ≠ 0) (hw_sq : (Λ * T) ^ 2 ≤ ∑ j : J, (w_I j) ^ 2)
    (hr_sq : ∑ j : J, (r_I j) ^ 2 ≤ (k : ℝ) * T ^ 2) :
    0 < w_I ⬝ᵥ A_I⁻¹ *ᵥ w_I + w_I ⬝ᵥ A_I⁻¹ *ᵥ r_I := by
  have hAI_inv_pd : A_I⁻¹.PosDef := posDef_inv_of_posDef hAI_pd
  have hquad_pos : 0 < w_I ⬝ᵥ A_I⁻¹ *ᵥ w_I := by
    simpa only [star_trivial] using hAI_inv_pd.dotProduct_mulVec_pos hw_ne
  have hsum_sq_le : ∑ j : J, (w_I j) ^ 2 ≤ ‖A_I‖ * (w_I ⬝ᵥ A_I⁻¹ *ᵥ w_I) := by
    obtain ⟨j₀, hj₀⟩ : ∃ j, w_I j ≠ 0 := by by_contra h; push Not at h; exact hw_ne (funext h)
    have hsp : 0 < ∑ j : J, (w_I j) ^ 2 := lt_of_lt_of_le (sq_pos_of_ne_zero hj₀)
      (Finset.single_le_sum (fun j _ ↦ sq_nonneg (w_I j)) (Finset.mem_univ j₀))
    have hcs := psd_cauchy_schwarz hAI_pd.posSemidef w_I (A_I⁻¹ *ᵥ w_I)
    rw [mulVec_mulVec, mul_nonsing_inv A_I (A_I.isUnit_iff_isUnit_det.mp hAI_pd.isUnit),
      one_mulVec, dotProduct_comm (A_I⁻¹ *ᵥ w_I) w_I,
      show w_I ⬝ᵥ w_I = ∑ j : J, (w_I j) ^ 2 by simp [dotProduct, sq]] at hcs
    have hsq := hcs.trans (mul_le_mul_of_nonneg_right
      ((le_abs_self _).trans (abs_quadForm_le_opNorm_mul_sum_sq A_I w_I)) hquad_pos.le)
    rw [sq, mul_comm ‖A_I‖ _, mul_assoc] at hsq; exact le_of_mul_le_mul_left hsq hsp
  have hw_quad : (Λ * T) ^ 2 ≤ M_A * (w_I ⬝ᵥ A_I⁻¹ *ᵥ w_I) :=
    hw_sq.trans (hsum_sq_le.trans (mul_le_mul_of_nonneg_right hAI_norm hquad_pos.le))
  have hr_quad : r_I ⬝ᵥ A_I⁻¹ *ᵥ r_I ≤ M_inv * (k : ℝ) * T ^ 2 :=
    ((le_abs_self _).trans (abs_quadForm_le_opNorm_mul_sum_sq A_I⁻¹ r_I)).trans
      ((mul_le_mul hAI_inv_norm hr_sq (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
        hM_inv_nn).trans_eq (by ring))
  have hbound : (k : ℝ) * M_A * M_inv / Λ ^ 2 ≤ 1 / 4 := by
    rw [div_le_iff₀ (sq_pos_of_pos hΛ_pos)]; linarith
  have hhr_mul : r_I ⬝ᵥ A_I⁻¹ *ᵥ r_I ≤ (w_I ⬝ᵥ A_I⁻¹ *ᵥ w_I) / 4 := calc
    r_I ⬝ᵥ A_I⁻¹ *ᵥ r_I ≤ (M_inv * (k : ℝ) / Λ ^ 2) * (Λ * T) ^ 2 := by
        rw [show (M_inv * (k : ℝ) / Λ ^ 2) * (Λ * T) ^ 2 = M_inv * (k : ℝ) * T ^ 2 by
          field_simp [hΛ_pos.ne']]; exact hr_quad
    _ ≤ (M_inv * (k : ℝ) / Λ ^ 2) * (M_A * (w_I ⬝ᵥ A_I⁻¹ *ᵥ w_I)) :=
        mul_le_mul_of_nonneg_left hw_quad (by positivity)
    _ ≤ (w_I ⬝ᵥ A_I⁻¹ *ᵥ w_I) / 4 := by
        rw [show (M_inv * (k : ℝ) / Λ ^ 2) * (M_A * (w_I ⬝ᵥ A_I⁻¹ *ᵥ w_I)) =
          ((k : ℝ) * M_A * M_inv / Λ ^ 2) * (w_I ⬝ᵥ A_I⁻¹ *ᵥ w_I) by ring]
        exact (mul_le_mul_of_nonneg_right hbound hquad_pos.le).trans_eq (by ring)
  have hcs := (psd_cauchy_schwarz hAI_inv_pd.posSemidef w_I r_I).trans
    (mul_le_mul_of_nonneg_left hhr_mul hquad_pos.le)
  linarith [(abs_le_of_sq_le_sq' (hcs.trans_eq (by ring))
    (div_nonneg hquad_pos.le zero_le_two)).1]

private lemma exists_pigeonhole_gap {k : ℕ} {B Λ : ℝ} (hB : 0 ≤ B) (hΛ : 1 < Λ)
    (u : Fin k → ℝ) : ∃ s ∈ Finset.range (k + 1),
      ¬ ∃ i : Fin k, Λ ^ s * B ≤ |u i| ∧ |u i| < Λ ^ (s + 1) * B := by
  classical
  by_contra hall; push Not at hall
  let f : ℕ → Fin k := fun s ↦ if hs : s ∈ Finset.range (k + 1) then (hall s hs).choose
    else ⟨0, Nat.zero_lt_of_lt (hall 0 (Finset.mem_range.mpr (Nat.zero_lt_succ k))).choose.isLt⟩
  have hf_mem {s : ℕ} (hs : s ∈ Finset.range (k + 1)) :
      Λ ^ s * B ≤ |u (f s)| ∧ |u (f s)| < Λ ^ (s + 1) * B := by
    simp only [f, hs, ↓reduceDIte]; exact (hall s hs).choose_spec
  have hf_ord {s₁ s₂ : ℕ} (hs₁ : s₁ ∈ Finset.range (k + 1)) (hs₂ : s₂ ∈ Finset.range (k + 1))
      (hlt : s₁ < s₂) : f s₁ ≠ f s₂ := fun hfeq ↦ by
    have h1 := (hf_mem hs₁).2; have h2 := (hf_mem hs₂).1; rw [hfeq] at h1
    linarith [mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hΛ.le (by omega : s₁ + 1 ≤ s₂)) hB]
  have hcard := Finset.card_le_card_of_injOn f (fun _ _ ↦ Finset.mem_univ _)
    fun s₁ hs₁ s₂ hs₂ hfeq ↦ lt_trichotomy s₁ s₂ |>.elim (fun h ↦ (hf_ord hs₁ hs₂ h hfeq).elim)
      fun h ↦ h.elim id fun h ↦ (hf_ord hs₂ hs₁ h hfeq.symm).elim
  simp only [Finset.card_range, Finset.card_univ, Fintype.card_fin] at hcard; omega

/-- Uniform boundedness of `optDirWeights` on all `I ∈ ℐ` via pigeonhole gap argument. -/
theorem exists_pos_forall_norm_optDirWeights_le {ℐ : Finset (Finset (Fin k))}
    {a : Fin k → ℝ} {ν₀ : Finset (Fin k) → ℝ} (hν₀ : ∀ I ∈ ℐ, 0 ≤ ν₀ I)
    (hcov₀ : CoversSupportReal ℐ a ν₀) {S : Matrix (Fin k) (Fin k) ℝ} (hS : S.PosDef) :
    ∃ δ > 0, ∃ C ≥ 0, ∀ (ν : Finset (Fin k) → ℝ) (A : Matrix (Fin k) (Fin k) ℝ),
      A.IsHermitian → ‖A - S‖ < δ → (∀ I ∈ ℐ, 0 ≤ ν I) → (∀ I ∈ ℐ, |ν I - ν₀ I| < δ) →
      A.PosDef ∧ CoversSupportReal ℐ a ν ∧
        ∀ I ∈ ℐ, ∀ i : I, |optDirWeights ℐ A a ν I i| ≤ C := by
  classical
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := exists_pos_forall_sub_optDirWeights_lt hν₀ hcov₀ hS 1 zero_lt_one
  by_cases hℐ_ne : ℐ.Nonempty; swap
  · exact ⟨δ₁, hδ₁_pos, 0, le_rfl, fun ν A hAh hAn hν_nn hν_d ↦
      let ⟨h1, h2, _⟩ := hδ₁ ν A hAh hAn hν_nn hν_d; ⟨h1, h2, fun I hI ↦ (hℐ_ne ⟨I, hI⟩).elim⟩⟩
  choose r hr_pos hr using fun I ↦
    Metric.continuousAt_iff.mp (continuousAt_inv_principalSubmatrix hS I) 1 zero_lt_one
  obtain ⟨I₀, hI₀⟩ := id hℐ_ne
  let M_A : ℝ := ‖S‖ + 1
  let M_inv : ℝ := 1 + ℐ.sup' hℐ_ne (fun I ↦ ‖(principalSubmatrix S I)⁻¹‖ + 1)
  have hM_A_pos : 0 < M_A := by positivity
  have hM_inv_pos : 0 < M_inv := by linarith [Finset.le_sup' (fun I : Finset (Fin k) ↦
    ‖(principalSubmatrix S I)⁻¹‖ + 1) hI₀, norm_nonneg (principalSubmatrix S I₀)⁻¹]
  set ℐ_pos := ℐ.filter (fun I ↦ 0 < ν₀ I); set I_pos := ℐ_pos.biUnion id
  let wSum (I : Finset (Fin k)) := if 0 < ν₀ I then ∑ j : I, (|optDirWeights ℐ S a ν₀ I j| + 1)
    else 0
  let W_pos : ℝ := 1 + ℐ.sup' hℐ_ne wSum
  have hW_nn : 0 ≤ W_pos := by
    have h0 : 0 ≤ wSum I₀ := by dsimp [wSum]; split_ifs <;> positivity
    linarith [h0, Finset.le_sup' wSum hI₀]
  let B_J : ℝ := 1 + M_A * W_pos; let Λ : ℝ := 2 * (k + 1 : ℝ) * M_A * M_inv + 2
  have hB_J_ge : 1 ≤ B_J := le_add_of_nonneg_right (mul_nonneg hM_A_pos.le hW_nn)
  have hΛ_gt : 1 < Λ := by dsimp [Λ]; nlinarith [mul_nonneg hM_A_pos.le hM_inv_pos.le]
  let U : ℝ := Λ ^ (k + 1) * B_J; let C : ℝ := M_inv * (k + 1 : ℝ) * U
  refine ⟨min (min δ₁ (ℐ.inf' hℐ_ne r)) 1, lt_min (lt_min hδ₁_pos ((Finset.lt_inf'_iff hℐ_ne).mpr
    fun I _ ↦ hr_pos I)) zero_lt_one, C, by positivity, fun ν A hAh hAn hν_nn hν_d ↦ ?_⟩
  obtain ⟨hApd, hcov_ν, hw_cl⟩ := hδ₁ ν A hAh (hAn.trans_le ((min_le_left _ _).trans
    (min_le_left _ _))) hν_nn fun I hI ↦ (hν_d I hI).trans_le ((min_le_left _ _).trans
    (min_le_left _ _))
  have hAI_norm (I : Finset (Fin k)) : ‖principalSubmatrix A I‖ ≤ M_A :=
    principalSubmatrix_def A I ▸ (l2_opNorm_submatrix_subtype_le I hApd.posSemidef).trans
      (by linarith [norm_sub_norm_le A S, hAn.trans_le (min_le_right _ _)])
  have hAI_inv {I : Finset (Fin k)} (hI : I ∈ ℐ) : ‖(principalSubmatrix A I)⁻¹‖ ≤ M_inv := by
    have hd := hr I (by rw [dist_eq_norm]; exact (hAn.trans_le ((min_le_left _ _).trans
      (min_le_right _ _))).trans_le (Finset.inf'_le r hI))
    rw [dist_eq_norm] at hd; linarith [norm_sub_norm_le (principalSubmatrix A I)⁻¹
      (principalSubmatrix S I)⁻¹, Finset.le_sup' (fun J : Finset (Fin k) ↦
        ‖(principalSubmatrix S J)⁻¹‖ + 1) hI]
  let M_tot := infoMatrix ℐ A ν; let u : Fin k → ℝ := M_tot.hermitianPseudoInverse *ᵥ a
  have hMu : M_tot *ᵥ u = a := by
    obtain ⟨y, hy⟩ := (mem_range_infoMatrix_mulVec_iff hApd hν_nn a).mpr hcov_ν
    dsimp [u, M_tot]; rw [← hy, mulVec_mulVec, mulVec_mulVec,
      mul_hermitianPseudoInverse_mul (isHermitian_infoMatrix ℐ A ν)]
  set ℐ_ν := ℐ.filter (fun I ↦ 0 < ν I); set I_ν := ℐ_ν.biUnion id
  have hMtot_c : IsCoordSupportedPosDef I_ν M_tot := by
    dsimp [M_tot]; rw [infoMatrix_eq_sum_filter_pos ℐ A hν_nn]; exact isCoordSupportedPosDef_sum
      fun I hI ↦ (isCoordSupportedPosDef_hermitianPseudoInverse_coordZeroPad hApd I).smul
        (Finset.mem_filter.mp hI).2
  have hu_off {i : Fin k} (hi : i ∉ I_ν) : u i = 0 := by
    dsimp [u]; rw [hermitianPseudoInverse_mulVec_eq_ite_of_isCoordSupportedPosDef I_ν hMtot_c,
      dite_eq_right_iff.mpr fun h ↦ absurd h hi]
  have hu_pos {i : Fin k} (hi : i ∈ I_pos) : |u i| ≤ B_J := by
    obtain ⟨I, hI, hiI⟩ := Finset.mem_biUnion.mp hi
    have hsub : (principalSubmatrix A I) *ᵥ optDirWeights ℐ A a ν I = coordProjVec I u := by
      rw [optDirWeights_def, mulVec_mulVec, mul_nonsing_inv _ ((principalSubmatrix A
        I).isUnit_iff_isUnit_det.mp (posDef_principalSubmatrix hApd I).isUnit), one_mulVec]
    have hui : u i = ∑ j : I, principalSubmatrix A I ⟨i, hiI⟩ j * optDirWeights ℐ A a ν I j := by
      simpa [coordProjVec_apply, mulVec, dotProduct] using (congrFun hsub ⟨i, hiI⟩).symm
    have hle_W : ∑ j : I, (|optDirWeights ℐ S a ν₀ I j| + 1) ≤ W_pos := by
      have hsup := Finset.le_sup' wSum (Finset.mem_filter.mp hI).1
      simp only [wSum, (Finset.mem_filter.mp hI).2, ↓reduceIte] at hsup; linarith
    have hsum_w : ∑ j : I, |optDirWeights ℐ A a ν I j| ≤ W_pos := (Finset.sum_le_sum fun j _ ↦ by
      linarith [(abs_sub_abs_le_abs_sub (optDirWeights ℐ A a ν I j)
        (optDirWeights ℐ S a ν₀ I j)).trans_lt (hw_cl I hI j)]).trans hle_W
    have habs : |u i| ≤ M_A * ∑ j : I, |optDirWeights ℐ A a ν I j| := by
      rw [hui, Finset.mul_sum]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
      have hij : |(principalSubmatrix A I) ⟨i, hiI⟩ j| ≤ M_A := (show
        |(principalSubmatrix A I) ⟨i, hiI⟩ j| ≤ ‖principalSubmatrix A I‖ by
          simpa [mulVec_single, Pi.single_apply] using abs_mulVec_apply_le_opNorm_mul_sqrt
            (principalSubmatrix A I) (Pi.single j 1) ⟨i, hiI⟩).trans (hAI_norm I)
      simpa [abs_mul] using mul_le_mul_of_nonneg_right hij (abs_nonneg _)
    exact habs.trans ((mul_le_mul_of_nonneg_left hsum_w hM_A_pos.le).trans
      (by dsimp [B_J]; linarith))
  have hu_all : ∀ i : Fin k, |u i| ≤ U := by
    by_contra hneg; push Not at hneg; obtain ⟨i_bad, hi_bad⟩ := hneg
    obtain ⟨s, hs_r, hno_gap⟩ := exists_pigeonhole_gap (by linarith : 0 ≤ B_J) hΛ_gt u
    let T : ℝ := Λ ^ s * B_J
    have hT_ge : B_J ≤ T := by have : (1 : ℝ) ≤ Λ ^ s := one_le_pow₀ hΛ_gt.le; nlinarith
    have hΛT_pos : 0 < Λ * T := by positivity
    have hΛT_le_U : Λ * T ≤ U := (show Λ * T = Λ ^ (s + 1) * B_J by dsimp [T]; ring).symm ▸
      mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hΛ_gt.le
        (Nat.succ_le_succ (Nat.le_of_lt_succ (Finset.mem_range.mp hs_r)))) (by linarith)
    let S_set : Finset (Fin k) := Finset.univ.filter (fun i ↦ Λ * T ≤ |u i|)
    have ha_zero {i : Fin k} (hi : i ∈ S_set) : a i = 0 := by
      by_contra hai; obtain ⟨K, hK, hKpos, hiK⟩ := (coversSupportReal_iff.mp hcov₀) i hai
      linarith [(Finset.mem_filter.mp hi).2, hu_pos (Finset.mem_biUnion.mpr ⟨K,
        Finset.mem_filter.mpr ⟨hK, hKpos⟩, hiK⟩), lt_of_le_of_lt hT_ge (lt_mul_left
        (lt_of_lt_of_le zero_lt_one (hB_J_ge.trans hT_ge)) hΛ_gt)]
    have hr_le {i : Fin k} (hi : i ∉ S_set) : |u i| ≤ T := by
      have hlt : |u i| < Λ * T := by simpa [S_set] using hi
      by_contra! hge; exact hno_gap ⟨i, hge.le, hlt.trans_eq (by dsimp [T]; ring)⟩
    let w : Fin k → ℝ := fun i ↦ if i ∈ S_set then u i else 0
    let r : Fin k → ℝ := fun i ↦ if i ∈ S_set then 0 else u i
    let q (I : Finset (Fin k)) := coordProjVec I w ⬝ᵥ (principalSubmatrix A I)⁻¹ *ᵥ
      coordProjVec I w + coordProjVec I w ⬝ᵥ (principalSubmatrix A I)⁻¹ *ᵥ coordProjVec I r
    have hquad_zero : ∑ I ∈ ℐ_ν, ν I * q I = 0 := by
      have hwa : w ⬝ᵥ a = 0 := Finset.sum_eq_zero fun i _ ↦ by
        by_cases hi : i ∈ S_set <;> simp [w, hi, ha_zero]
      have hM_sum : M_tot = ∑ I ∈ ℐ_ν, ν I • submatrixInvPad A I := by
        dsimp [M_tot, ℐ_ν]; rw [infoMatrix_eq_sum_filter_pos ℐ A hν_nn]
        exact Finset.sum_congr rfl fun I _ ↦ by rw [hermitianPseudoInverse_coordZeroPad_eq hApd I]
      have h0 : w ⬝ᵥ M_tot *ᵥ u = 0 := by rw [hMu, hwa]
      rw [show u = w + r from funext fun i ↦ by by_cases hi : i ∈ S_set <;> simp [w, r, hi],
        mulVec_add, dotProduct_add, hM_sum, sum_mulVec, dotProduct_sum, sum_mulVec,
        dotProduct_sum, ← Finset.sum_add_distrib] at h0
      refine h0.symm ▸ Finset.sum_congr rfl fun I _ ↦ ?_
      simp_rw [q, smul_mulVec, dotProduct_smul, smul_eq_mul, dotProduct_submatrixInvPad_mulVec]
      ring
    have hΛ_alg : 4 * (k : ℝ) * M_A * M_inv ≤ Λ ^ 2 := by
      have : (k : ℝ) ≤ k + 1 := by linarith
      have : 0 ≤ (k + 1 : ℝ) * M_A * M_inv := by positivity
      dsimp [Λ]; nlinarith [mul_nonneg hM_A_pos.le hM_inv_pos.le]
    have hr_sq (I : Finset (Fin k)) : ∑ j : I, (coordProjVec I r j) ^ 2 ≤ (k : ℝ) * T ^ 2 := by
      have hcard : (I.card : ℝ) ≤ k := Nat.cast_le.mpr (by simpa using Finset.card_le_univ I)
      refine (Finset.sum_le_sum (g := fun _ : I ↦ T ^ 2) fun j _ ↦ ?_).trans
        (by simpa [nsmul_eq_mul] using mul_le_mul_of_nonneg_right hcard (sq_nonneg T))
      by_cases hj : j.1 ∈ S_set; · simp [coordProjVec_apply, r, hj, sq_nonneg T]
      · simpa [coordProjVec_apply, r, hj, sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hr_le hj) 2
    have hpos_of {I : Finset (Fin k)} (hI : I ∈ ℐ_ν) {i₀ : Fin k} (hi₀ : i₀ ∈ I)
        (hiS : i₀ ∈ S_set) : 0 < q I := by
      have hge := (Finset.mem_filter.mp hiS).2
      have hw_ne : coordProjVec I w ≠ 0 := fun h ↦ by
        have h0 := congrFun h ⟨i₀, hi₀⟩
        simp only [coordProjVec_apply, w, hiS, ↓reduceIte, Pi.zero_apply] at h0
        rw [h0, abs_zero] at hge; linarith
      have hw_sq : (Λ * T) ^ 2 ≤ ∑ j : I, (coordProjVec I w j) ^ 2 :=
        (by simpa [coordProjVec_apply, w, hiS, sq_abs] using pow_le_pow_left₀ hΛT_pos.le hge 2 :
          (Λ * T) ^ 2 ≤ (coordProjVec I w ⟨i₀, hi₀⟩) ^ 2).trans
          (Finset.single_le_sum (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ _))
      exact quadForm_add_cross_pos (posDef_principalSubmatrix hApd I) (hAI_norm I)
        (hAI_inv (Finset.mem_filter.mp hI).1) hM_inv_pos.le (by linarith) hΛ_alg hw_ne hw_sq
        (hr_sq I)
    have hterm_ge (I : Finset (Fin k)) (hI : I ∈ ℐ_ν) : 0 ≤ q I := by
      by_cases hw0 : coordProjVec I w = 0; · simp [q, hw0]
      obtain ⟨i₀, hi₀⟩ : ∃ i₀ : I, coordProjVec I w i₀ ≠ 0 := by
        by_contra hno; push Not at hno; exact hw0 (funext hno)
      exact (hpos_of hI i₀.2 (by_contra fun hnot ↦ hi₀
        (by simp [coordProjVec_apply, w, hnot]))).le
    have hi_bad_mem : i_bad ∈ S_set :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hΛT_le_U.trans_lt hi_bad).le⟩
    have hi_bad_Iν : i_bad ∈ I_ν := by
      by_contra hnot; have h0 := hu_off hnot; have hge := (Finset.mem_filter.mp hi_bad_mem).2
      rw [h0, abs_zero] at hge; linarith
    obtain ⟨I₀, hI₀, hi₀I₀⟩ := Finset.mem_biUnion.mp hi_bad_Iν
    linarith [Finset.sum_pos' (fun I hI ↦ mul_nonneg (hν_nn I (Finset.mem_filter.mp hI).1)
      (hterm_ge I hI)) ⟨I₀, hI₀, mul_pos (Finset.mem_filter.mp hI₀).2
      (hpos_of hI₀ hi₀I₀ hi_bad_mem)⟩]
  refine ⟨hApd, hcov_ν, fun I hI i ↦ ?_⟩
  have hk1 : (I.card : ℝ) ≤ (k + 1 : ℝ) ^ 2 := by
    have : (I.card : ℝ) ≤ k := Nat.cast_le.mpr (by simpa using Finset.card_le_univ I); nlinarith
  have hsum_sq : ∑ j : I, (coordProjVec I u j) ^ 2 ≤ ((k + 1 : ℝ) * U) ^ 2 :=
    (Finset.sum_le_sum fun j _ ↦ by
      simpa [coordProjVec_apply, sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hu_all j.1) 2
    ).trans (by simpa using (mul_le_mul_of_nonneg_right hk1 (sq_nonneg U)).trans_eq (by ring))
  rw [optDirWeights_def]; exact (abs_mulVec_apply_le_opNorm_mul_sqrt (principalSubmatrix A I)⁻¹
    (coordProjVec I u) i).trans ((mul_le_mul (hAI_inv hI) ((Real.sqrt_le_sqrt hsum_sq).trans_eq
    (Real.sqrt_sq (by positivity))) (Real.sqrt_nonneg _) hM_inv_pos.le).trans_eq
    (by dsimp [C]; ring))

end WeightStability

end Papers.arxiv_2603_27414
