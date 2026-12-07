module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Isambi S. Mbalawata, Simo Särkkä, Matti
   Vihola, Heikki Haario, "Adaptive Metropolis Algorithm Using Variational Bayesian Adaptive
   Kalman Filter", arXiv:1308.5875, https://arxiv.org/abs/1308.5875. Original paper copyright
   (c) 2013 the author(s), licensed under CC BY 3.0
   (https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1308_5875.VBAKFreeEnergy
public import Mathlib.Analysis.Analytic.Constructions
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.InnerProductSpace.PiL2

import PaperLib.Analysis.Matrix.LogDetDivergence.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Topology.Algebra.Module.FiniteDimensionBilinear
import Mathlib.Topology.Instances.Matrix
import TauCeti.Analysis.Calculus.FDeriv.Det.Basic

/-!
# Variational Free-Energy Descent and Fréchet Derivative (`arXiv:1308.5875`, Theorem 7)

Formalizes the Bregman quadratic lower bound (`logDetDiv_ge_frobenius_sq`), real-analyticity
(`analyticAt_vbakfFreeEnergy`), exact Fréchet derivative (`hasFDerivAt_vbakfFreeEnergy_step`), and
quadratic descent inequality (`vbakf_full_descent`) for the VB-AKF inner recursion.
-/

public section
noncomputable section

open Matrix ProbabilityTheory Filter Topology
open scoped Matrix Matrix.Norms.Operator

namespace Papers.arxiv_1308_5875

/-! ### 1. Bregman Log-Determinant Quadratic Lower Bound -/

private lemma logDetScalar_ge_sq {b t : ℝ} (hb : 1 ≤ b) (ht : 0 < t) (htb : t ≤ b) :
    (1 / (2 * b)) * (t - 1) ^ 2 ≤ PaperLib.Matrix.logDetScalar t := by
  have hb_pos : 0 < b := zero_lt_one.trans_le hb
  let g : ℝ → ℝ := fun x ↦ x - Real.log x - 1 - (1 / (2 * b)) * (x - 1) ^ 2
  have hderiv : ∀ x : ℝ, 0 < x → HasDerivAt g ((x - 1) * (b - x) / (b * x)) x := fun x hx ↦ by
    have hd1 := ((hasDerivAt_id x).sub (Real.hasDerivAt_log hx.ne')).sub_const 1
    have hd2 := (((hasDerivAt_id x).sub_const 1).pow 2).const_mul (1 / (2 * b))
    refine ((hd1.sub hd2).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun y ↦ by simp [g])).congr_deriv ?_
    simp; field_simp [hb_pos.ne', hx.ne']
  have hcont : ∀ x : ℝ, 0 < x → ContinuousWithinAt g (Set.Icc 0 b) x := fun x hx ↦
    (((continuousAt_id.sub (Real.continuousAt_log hx.ne')).sub continuousAt_const).sub
      (continuousAt_const.mul ((continuousAt_id.sub continuousAt_const).pow 2))).continuousWithinAt
  suffices h0 : g 1 ≤ g t by
    rw [show g 1 = 0 by simp [g]] at h0
    dsimp only [g] at h0; rw [PaperLib.Matrix.logDetScalar_def]; linarith
  rcases le_or_gt 1 t with h1t | ht1
  · refine monotoneOn_of_deriv_nonneg (convex_Icc 1 b)
      (fun x hx ↦ (hcont x (by linarith [hx.1])).mono fun _ h ↦ ⟨by linarith [h.1], h.2⟩)
      (fun x hx ↦ (hderiv x (by rw [interior_Icc] at hx; linarith [hx.1])).differentiableAt
        |>.differentiableWithinAt)
      (fun x hx ↦ by
        rw [interior_Icc] at hx; exact ((hderiv x (by linarith [hx.1])).deriv).symm ▸
          div_nonneg (mul_nonneg (by linarith [hx.1]) (by linarith [hx.2]))
            (mul_nonneg hb_pos.le (by linarith [hx.1]))) ⟨le_rfl, h1t.trans htb⟩ ⟨h1t, htb⟩ h1t
  · refine antitoneOn_of_deriv_nonpos (convex_Ioc 0 1)
      (fun x hx ↦ (hcont x hx.1).mono fun _ h ↦ ⟨h.1.le, h.2.trans hb⟩)
      (fun x hx ↦ (hderiv x (by rw [interior_Ioc] at hx; exact hx.1)).differentiableAt
        |>.differentiableWithinAt)
      (fun x hx ↦ by
        rw [interior_Ioc] at hx; exact ((hderiv x hx.1).deriv).symm ▸ div_nonpos_of_nonpos_of_nonneg
          (mul_nonpos_of_nonpos_of_nonneg (by linarith [hx.2]) (by linarith [hx.2, hb]))
          (mul_nonneg hb_pos.le hx.1.le)) ⟨ht, ht1.le⟩ ⟨zero_lt_one, le_rfl⟩ ht1.le

private lemma trace_psd_mul {d : ℕ} {R B : Matrix (Fin d) (Fin d) ℝ}
    (hR : R.PosSemidef) (hB : B.PosSemidef) : 0 ≤ (R * B).trace := by
  let UR : Matrix (Fin d) (Fin d) ℝ := hR.isHermitian.eigenvectorUnitary
  let dR : Fin d → ℝ := hR.isHermitian.eigenvalues
  have hspecR : R = UR * diagonal dR * URᵀ := by
    simpa [UR, dR, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_eq_transpose_of_trivial, RCLike.ofReal_real_eq_id,
      Function.comp_def] using hR.isHermitian.spectral_theorem
  have hBconj : (URᵀ * B * UR).PosSemidef := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hB.conjTranspose_mul_mul_same UR
  have htr : (diagonal dR * (URᵀ * B * UR)).trace = ∑ i, dR i * (URᵀ * B * UR) i i := by
    simp [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.diagonal_apply]
  calc 0 ≤ ∑ i, dR i * (URᵀ * B * UR) i i :=
        Finset.sum_nonneg fun i _ ↦ mul_nonneg (hR.eigenvalues_nonneg i) hBconj.diag_nonneg
    _ = (diagonal dR * (URᵀ * B * UR)).trace := htr.symm
    _ = (R * B).trace := by
        rw [← Matrix.mul_assoc, Matrix.trace_mul_cycle, ← Matrix.mul_assoc, ← hspecR]

/-- Quadratic-to-Bregman lower bound relating `Matrix.logDetDiv X Y` to the squared Frobenius
distance between Loewner-bounded positive-definite matrices `X` and `Y`. -/
lemma logDetDiv_ge_frobenius_sq {d : ℕ} {w_lo w_hi : ℝ} (hw_lo : 0 < w_lo)
    (hw_le : w_lo ≤ w_hi) {X Y : Matrix (Fin d) (Fin d) ℝ} (hX : X.PosDef) (hY : Y.PosDef)
    (hX_ub : (w_hi • (1 : Matrix (Fin d) (Fin d) ℝ) - X).PosSemidef)
    (hY_lb : (Y - w_lo • (1 : Matrix (Fin d) (Fin d) ℝ)).PosSemidef)
    (hY_ub : (w_hi • (1 : Matrix (Fin d) (Fin d) ℝ) - Y).PosSemidef) :
    (w_lo / (2 * w_hi ^ 3)) * ∑ i, ∑ j, (X i j - Y i j) ^ 2 ≤ PaperLib.Matrix.logDetDiv X Y := by
  have hw_hi : 0 < w_hi := hw_lo.trans_le hw_le
  have hunitary : ∀ (K : Matrix (Fin d) (Fin d) ℝ) (hK : K.IsHermitian),
      (hK.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℝ) *
        (hK.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℝ)ᵀ = 1 ∧
      (hK.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℝ)ᵀ *
        (hK.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℝ) = 1 := fun K hK ↦
    ⟨by simpa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
        Unitary.coe_mul_star_self hK.eigenvectorUnitary,
     by simpa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
        Unitary.coe_star_mul_self hK.eigenvectorUnitary⟩
  have heig_quad : ∀ {K : Matrix (Fin d) (Fin d) ℝ} (hK : K.IsHermitian) (i : Fin d),
      ∃ u : Fin d → ℝ, u ⬝ᵥ u = 1 ∧ u ⬝ᵥ K *ᵥ u = hK.eigenvalues i := fun hK i ↦
    ⟨⇑(hK.eigenvectorBasis i),
     by simpa only [↓reduceIte, EuclideanSpace.inner_eq_star_dotProduct, star_trivial] using
       orthonormal_iff_ite.mp hK.eigenvectorBasis.orthonormal i i,
     by simpa [RCLike.re_to_real, star_trivial] using (hK.eigenvalues_eq i).symm⟩
  let U : Matrix (Fin d) (Fin d) ℝ := hY.isHermitian.eigenvectorUnitary
  let dY : Fin d → ℝ := hY.isHermitian.eigenvalues
  let Q : Matrix (Fin d) (Fin d) ℝ := U * diagonal (fun i ↦ Real.sqrt (dY i))
  obtain ⟨hUU, hUtU⟩ := hunitary Y hY.isHermitian
  have hdiag_sq : diagonal (fun i ↦ Real.sqrt (dY i)) *
      diagonal (fun i ↦ Real.sqrt (dY i)) = diagonal dY := by
    rw [diagonal_mul_diagonal]; congr 1; ext i; exact Real.mul_self_sqrt (hY.eigenvalues_pos i).le
  have hQQT : Q * Qᵀ = Y := by
    have hspec : Y = U * diagonal dY * Uᵀ := by
      simpa [U, dY, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
        Matrix.conjTranspose_eq_transpose_of_trivial, RCLike.ofReal_real_eq_id,
        Function.comp_def] using hY.isHermitian.spectral_theorem
    rw [show Q * Qᵀ = U * (diagonal (fun i ↦ Real.sqrt (dY i)) *
        diagonal (fun i ↦ Real.sqrt (dY i))) * Uᵀ by
      dsimp [Q]; rw [Matrix.transpose_mul, diagonal_transpose]; simp only [Matrix.mul_assoc],
      hdiag_sq, hspec]
  have hQtQ : Qᵀ * Q = diagonal dY := by
    rw [show Qᵀ * Q = diagonal (fun i ↦ Real.sqrt (dY i)) * (Uᵀ * U) *
        diagonal (fun i ↦ Real.sqrt (dY i)) by
      dsimp [Q]; rw [Matrix.transpose_mul, diagonal_transpose]; simp only [Matrix.mul_assoc],
      hUtU, Matrix.mul_one, hdiag_sq]
  have hU_unit : IsUnit U := ⟨⟨U, Uᵀ, hUU, hUtU⟩, rfl⟩
  have hD_unit : IsUnit (diagonal (fun i ↦ Real.sqrt (dY i))) :=
    (Matrix.isUnit_iff_isUnit_det _).mpr <| by
      rw [det_diagonal]; exact IsUnit.mk0 _
        (Finset.prod_ne_zero_iff.mpr fun i _ ↦ (Real.sqrt_pos.mpr (hY.eigenvalues_pos i)).ne')
  have hQ_unit : IsUnit Q := hU_unit.mul hD_unit
  have hQt_unit : IsUnit Qᵀ := (Matrix.isUnit_iff_isUnit_det _).mpr
    (by rw [Matrix.det_transpose]; exact (Matrix.isUnit_iff_isUnit_det _).mp hQ_unit)
  let _ := hQ_unit.invertible; let _ := hQt_unit.invertible; let _ := hY.isUnit.invertible
  let M : Matrix (Fin d) (Fin d) ℝ := Q⁻¹ * X * (Qᵀ)⁻¹
  have hM_pd : M.PosDef := by
    rw [show M = star (Qᵀ)⁻¹ * X * (Qᵀ)⁻¹ by rw [Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_nonsing_inv,
      Matrix.transpose_transpose]]
    exact (Matrix.IsUnit.posDef_star_left_conjugate_iff
      (isUnit_nonsing_inv_iff.mpr hQt_unit)).mpr hX
  have hQQT_inv : Q⁻¹ * (Q * Qᵀ) * (Qᵀ)⁻¹ = 1 := by
    rw [show Q⁻¹ * (Q * Qᵀ) * (Qᵀ)⁻¹ = (Q⁻¹ * Q) * (Qᵀ * (Qᵀ)⁻¹) by simp only [Matrix.mul_assoc],
      Matrix.inv_mul_of_invertible, Matrix.mul_inv_of_invertible, Matrix.mul_one]
  have hcongr : PaperLib.Matrix.logDetDiv M 1 = PaperLib.Matrix.logDetDiv X Y := by
    have h1 : Q⁻¹ * X * (Q⁻¹)ᴴ = M := by
      simp [M, Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_nonsing_inv]
    have h2 : Q⁻¹ * Y * (Q⁻¹)ᴴ = 1 := by
      rw [← hQQT, Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_nonsing_inv]
      exact hQQT_inv
    rw [← h1, ← h2]
    exact PaperLib.Matrix.PosDef.logDetDiv_congr hX hY (isUnit_nonsing_inv_iff.mpr hQ_unit)
  have hYinv_Q : (Qᵀ)⁻¹ * Q⁻¹ = Y⁻¹ := by
    symm; apply Matrix.inv_eq_right_inv; rw [← hQQT]
    rw [show (Q * Qᵀ) * ((Qᵀ)⁻¹ * Q⁻¹) = Q * (Qᵀ * (Qᵀ)⁻¹) * Q⁻¹ by simp only [Matrix.mul_assoc],
      Matrix.mul_inv_of_invertible, Matrix.mul_one, Matrix.mul_inv_of_invertible]
  have hQinv_Qtinv : Q⁻¹ * (Qᵀ)⁻¹ = diagonal (fun j ↦ (dY j)⁻¹) := by
    have hleft : diagonal (fun j ↦ (dY j)⁻¹) * (Qᵀ * Q) = 1 := by
      rw [hQtQ, diagonal_mul_diagonal]; ext i j; by_cases hij : i = j
      · subst hij; simpa using inv_mul_cancel₀ (hY.eigenvalues_pos i).ne'
      · simp [hij]
    rw [show Q⁻¹ * (Qᵀ)⁻¹ = (diagonal (fun j ↦ (dY j)⁻¹) * (Qᵀ * Q)) * (Q⁻¹ * (Qᵀ)⁻¹) by
        rw [hleft, Matrix.one_mul],
      show (diagonal (fun j ↦ (dY j)⁻¹) * (Qᵀ * Q)) * (Q⁻¹ * (Qᵀ)⁻¹) =
        diagonal (fun j ↦ (dY j)⁻¹) * ((Qᵀ * (Q * Q⁻¹)) * (Qᵀ)⁻¹) by simp only [Matrix.mul_assoc],
      Matrix.mul_inv_of_invertible, Matrix.mul_one, Matrix.mul_inv_of_invertible, Matrix.mul_one]
  have hdY_ge : ∀ j, w_lo ≤ dY j := fun j ↦ by
    obtain ⟨w, hw1, hwY⟩ := heig_quad hY.isHermitian j; have hd := hY_lb.dotProduct_mulVec_nonneg w
    simp only [star_trivial, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
      dotProduct_sub, dotProduct_smul, smul_eq_mul, sub_nonneg, hw1, mul_one, hwY] at hd; exact hd
  have heig_le : ∀ i, hM_pd.isHermitian.eigenvalues i ≤ w_hi / w_lo := fun i ↦ by
    obtain ⟨u, hu1, huM⟩ := heig_quad hM_pd.isHermitian i; let v : Fin d → ℝ := (Qᵀ)⁻¹ *ᵥ u
    have hvM : u ⬝ᵥ M *ᵥ u = v ⬝ᵥ X *ᵥ v := by
      have hmv : M *ᵥ u = Q⁻¹ *ᵥ (X *ᵥ v) := by
        dsimp [M, v]; simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
      rw [hmv, (Matrix.dotProduct_transpose_mulVec Q⁻¹ (X *ᵥ v) u).symm,
        Matrix.transpose_nonsing_inv, dotProduct_comm]
    have hvv : v ⬝ᵥ v ≤ w_lo⁻¹ := by
      have h1 : v ⬝ᵥ v = u ⬝ᵥ diagonal (fun j ↦ (dY j)⁻¹) *ᵥ u := by
        dsimp [v]; rw [(dotProduct_comm _ _).trans
          (Matrix.dotProduct_transpose_mulVec (Qᵀ)⁻¹ u _).symm, Matrix.transpose_nonsing_inv,
          Matrix.transpose_transpose, Matrix.mulVec_mulVec, hQinv_Qtinv]
      rw [h1]; simp only [dotProduct, Matrix.mulVec_diagonal]
      calc ∑ j, u j * ((dY j)⁻¹ * u j) = ∑ j, (dY j)⁻¹ * u j ^ 2 :=
            Finset.sum_congr rfl fun j _ ↦ by ring
        _ ≤ ∑ j, w_lo⁻¹ * u j ^ 2 := Finset.sum_le_sum fun j _ ↦
            mul_le_mul_of_nonneg_right (inv_anti₀ hw_lo (hdY_ge j)) (sq_nonneg (u j))
        _ = w_lo⁻¹ * ∑ j, u j * u j := by
            rw [← Finset.mul_sum]; exact congrArg (w_lo⁻¹ * ·)
              (Finset.sum_congr rfl fun j _ ↦ by ring)
        _ = w_lo⁻¹ := by rw [← dotProduct, hu1, mul_one]
    have h1 := hX_ub.dotProduct_mulVec_nonneg v
    simp only [star_trivial, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
      dotProduct_sub, dotProduct_smul, smul_eq_mul, sub_nonneg] at h1
    rw [← huM, hvM, div_eq_mul_inv]; exact h1.trans (mul_le_mul_of_nonneg_left hvv hw_hi.le)
  have hld_eig : (w_lo / (2 * w_hi)) * ∑ i, (hM_pd.isHermitian.eigenvalues i - 1) ^ 2 ≤
      PaperLib.Matrix.logDetDiv X Y := by
    rw [← hcongr, PaperLib.Matrix.PosDef.logDetDiv_one_right hM_pd, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [show w_lo / (2 * w_hi) = 1 / (2 * (w_hi / w_lo)) by field_simp [hw_lo.ne', hw_hi.ne']]
    exact logDetScalar_ge_sq ((one_le_div hw_lo).mpr hw_le) (hM_pd.eigenvalues_pos i) (heig_le i)
  have htr_eig : ∑ i, (hM_pd.isHermitian.eigenvalues i - 1) ^ 2 = ((M - 1) * (M - 1)).trace := by
    let V : Matrix (Fin d) (Fin d) ℝ := hM_pd.isHermitian.eigenvectorUnitary
    let dM : Fin d → ℝ := hM_pd.isHermitian.eigenvalues
    obtain ⟨hVVt, hVtV⟩ := hunitary M hM_pd.isHermitian
    have hspecM : M = V * diagonal dM * Vᵀ := by
      simpa [V, dM, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
        Matrix.conjTranspose_eq_transpose_of_trivial, RCLike.ofReal_real_eq_id,
        Function.comp_def] using hM_pd.isHermitian.spectral_theorem
    have hM1 : M - 1 = V * diagonal (fun i ↦ dM i - 1) * Vᵀ := by
      rw [show M - 1 = V * (diagonal dM - 1) * Vᵀ by
        rw [hspecM, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hVVt]]
      congr 2; ext i j; by_cases hij : i = j <;> simp [hij]
    have hsq : (M - 1) * (M - 1) = V * diagonal (fun i ↦ (dM i - 1) ^ 2) * Vᵀ := by
      rw [hM1, show V * diagonal (fun i ↦ dM i - 1) * Vᵀ *
          (V * diagonal (fun i ↦ dM i - 1) * Vᵀ) = V * (diagonal (fun i ↦ dM i - 1) *
            (Vᵀ * V) * diagonal (fun i ↦ dM i - 1)) * Vᵀ by simp only [Matrix.mul_assoc],
        hVtV, Matrix.mul_one, diagonal_mul_diagonal]
      congr 3; ext i; ring
    rw [hsq, Matrix.trace_mul_cycle, hVtV, Matrix.one_mul, Matrix.trace_diagonal]
  let A : Matrix (Fin d) (Fin d) ℝ := X - Y
  have hA_sym : A.IsSymm := hX.isHermitian.isSymm.sub hY.isHermitian.isSymm
  have htr_M1 : ((M - 1) * (M - 1)).trace = (Y⁻¹ * A * Y⁻¹ * A).trace := by
    rw [show M - 1 = Q⁻¹ * A * (Qᵀ)⁻¹ by dsimp [M, A]; rw [Matrix.mul_sub, Matrix.sub_mul,
      ← hQQT, hQQT_inv],
      show (Q⁻¹ * A * (Qᵀ)⁻¹ * (Q⁻¹ * A * (Qᵀ)⁻¹)).trace =
        ((Q⁻¹ * A * ((Qᵀ)⁻¹ * Q⁻¹) * A) * (Qᵀ)⁻¹).trace by simp only [Matrix.mul_assoc],
      Matrix.trace_mul_comm, show (Qᵀ)⁻¹ * (Q⁻¹ * A * ((Qᵀ)⁻¹ * Q⁻¹) * A) =
        ((Qᵀ)⁻¹ * Q⁻¹) * A * ((Qᵀ)⁻¹ * Q⁻¹) * A by simp only [Matrix.mul_assoc], hYinv_Q]
  have hYinv_lb : (Y⁻¹ - w_hi⁻¹ • (1 : Matrix (Fin d) (Fin d) ℝ)).PosSemidef := by
    have hinv := posDef_inv_sub_inv hY hY_ub; rwa [inv_smul_one hw_hi.ne'] at hinv
  have hAA_psd : (A * A).PosSemidef := by
    rw [show A * A = Aᵀ * A by rw [hA_sym.eq]]
    simpa using Matrix.PosSemidef.one.conjTranspose_mul_mul_same A
  have hAYinvA_psd : (A * Y⁻¹ * A).PosSemidef := by
    rw [show A * Y⁻¹ * A = Aᵀ * Y⁻¹ * A by rw [hA_sym.eq]]
    simpa using hY.inv.posSemidef.conjTranspose_mul_mul_same A
  have hstep1 : w_hi⁻¹ * (A * Y⁻¹ * A).trace ≤ (Y⁻¹ * A * Y⁻¹ * A).trace := by
    have hsub : (Y⁻¹ * A * Y⁻¹ * A).trace - w_hi⁻¹ * (A * Y⁻¹ * A).trace =
        ((Y⁻¹ - w_hi⁻¹ • 1) * (A * Y⁻¹ * A)).trace := by
      rw [Matrix.sub_mul Y⁻¹ (w_hi⁻¹ • 1) _, Matrix.trace_sub, Matrix.smul_mul,
        Matrix.trace_smul, smul_eq_mul, Matrix.one_mul]; simp only [Matrix.mul_assoc]
    linarith [trace_psd_mul hYinv_lb hAYinvA_psd]
  have hstep2 : w_hi⁻¹ * (A * A).trace ≤ (A * Y⁻¹ * A).trace := by
    have hsub : (A * Y⁻¹ * A).trace - w_hi⁻¹ * (A * A).trace =
        ((Y⁻¹ - w_hi⁻¹ • 1) * (A * A)).trace := by
      rw [show (A * Y⁻¹ * A).trace = (Y⁻¹ * (A * A)).trace by
        rw [Matrix.trace_mul_comm (A * Y⁻¹) A, ← Matrix.mul_assoc,
          Matrix.trace_mul_comm (A * A) Y⁻¹],
        Matrix.sub_mul Y⁻¹ (w_hi⁻¹ • 1) (A * A), Matrix.trace_sub, Matrix.smul_mul,
        Matrix.trace_smul, smul_eq_mul, Matrix.one_mul]
    linarith [trace_psd_mul hYinv_lb hAA_psd]
  have hAA_frob : (A * A).trace = ∑ i, ∑ j, (X i j - Y i j) ^ 2 := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hA_sym.apply i j]; dsimp [A]; ring
  calc (w_lo / (2 * w_hi ^ 3)) * ∑ i, ∑ j, (X i j - Y i j) ^ 2
      = (w_lo / (2 * w_hi)) * (w_hi⁻¹ * (w_hi⁻¹ * (A * A).trace)) := by
        rw [hAA_frob]; field_simp [hw_lo.ne', hw_hi.ne']
    _ ≤ (w_lo / (2 * w_hi)) * ((M - 1) * (M - 1)).trace := by
        rw [htr_M1]; exact mul_le_mul_of_nonneg_left
          ((mul_le_mul_of_nonneg_left hstep2 (inv_nonneg.mpr hw_hi.le)).trans hstep1)
          (div_nonneg hw_lo.le (by positivity))
    _ ≤ PaperLib.Matrix.logDetDiv X Y := htr_eig ▸ hld_eig

/-! ### 2. Variational Free-Energy Descent and Fréchet Derivative -/

/-- Variational free-energy objective in precision coordinates `(W, m, P)` with `W = Sigma⁻¹`. -/
@[expose] def vbakfFreeEnergyVal {n d : ℕ} (P_pred : Matrix (Fin n) (Fin n) ℝ)
    (m_pred : Fin n → ℝ) (H : Matrix (Fin d) (Fin n) ℝ) (y : Fin d → ℝ) (nuPred nuK : ℝ)
    (SigmaPred W : Matrix (Fin d) (Fin d) ℝ) (m : Fin n → ℝ) (P : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  (nuPred - d - 1) * (SigmaPred * W).trace - (nuK - d - 1) * Real.log W.det +
    (P_pred⁻¹ * P).trace + (m - m_pred) ⬝ᵥ (P_pred⁻¹ *ᵥ (m - m_pred)) - Real.log P.det +
    (W * (H * P * Hᵀ + Matrix.vecMulVec (y - H *ᵥ m) (y - H *ᵥ m))).trace

/-- Full monotone descent inequality for `vbakfFreeEnergyVal` along the repaired VB-AKF inner
iterate sequence. -/
lemma vbakfFreeEnergyVal_antitone_iterate_full {n d : ℕ}
    {P_pred : Matrix (Fin n) (Fin n) ℝ} (hP : P_pred.PosDef) (m_pred : Fin n → ℝ)
    (H : Matrix (Fin d) (Fin n) ℝ) (y : Fin d → ℝ) {nuPred nuK : ℝ}
    (hnu : (d : ℝ) + 1 < nuPred) (hnuK : nuK = nuPred + 1)
    {SigmaPred : Matrix (Fin d) (Fin d) ℝ} (hSigma0 : SigmaPred.PosDef) (j : ℕ) :
    let st := vbakfInnerIterate (vbakfInnerStepRepaired P_pred m_pred H y nuPred nuK SigmaPred)
      m_pred P_pred SigmaPred
    vbakfFreeEnergyVal P_pred m_pred H y nuPred nuK SigmaPred
        (st (j + 2)).Sigma⁻¹ (st (j + 2)).mean (st (j + 2)).cov +
      ((st (j + 1)).mean - (st (j + 2)).mean) ⬝ᵥ
        ((st (j + 2)).cov⁻¹ *ᵥ ((st (j + 1)).mean - (st (j + 2)).mean)) +
      PaperLib.Matrix.logDetDiv (st (j + 1)).cov (st (j + 2)).cov +
      (nuK - d - 1) * PaperLib.Matrix.logDetDiv (st (j + 1)).Sigma⁻¹ (st (j + 2)).Sigma⁻¹ ≤
      vbakfFreeEnergyVal P_pred m_pred H y nuPred nuK SigmaPred
        (st (j + 1)).Sigma⁻¹ (st (j + 1)).mean (st (j + 1)).cov := by
  dsimp only; let step := vbakfInnerStepRepaired P_pred m_pred H y nuPred nuK SigmaPred
  let st := vbakfInnerIterate step m_pred P_pred SigmaPred
  obtain ⟨_, _, _, _, _, _, _, _, _, _, hst_pd, _, _, hst_cov, _⟩ :=
    vbakfInnerIterate_posDef_and_bounds hP m_pred H y hnu hnuK hSigma0
  set s1 := st (j + 1); set s2 := st (j + 2)
  have hs1_pd : s1.Sigma.PosDef := hst_pd (j + 1)
  have hs2_pd : s2.Sigma.PosDef := hst_pd (j + 2)
  have hs1_cov : s1.cov.PosDef := (hst_cov j).1
  have hs2_cov : s2.cov.PosDef := (hst_cov (j + 1)).1
  have hs2_step : s2 = step s1 := (vbakfInnerIterate_succ step m_pred P_pred SigmaPred (j + 1)).symm
  have hcov_eq : s2.cov = kalmanMeasUpdateCov H s1.Sigma P_pred :=
    hs2_step ▸ vbakfInnerStepRepaired_cov_eq hP m_pred H y nuPred nuK SigmaPred hs1_pd
  have hcov_inv : s2.cov⁻¹ = P_pred⁻¹ + Hᵀ * s1.Sigma⁻¹ * H :=
    hcov_eq ▸ inv_kalmanMeasUpdateCov_eq_precision H hP hs1_pd
  have hnorm : (P_pred⁻¹ + Hᵀ * s1.Sigma⁻¹ * H) *ᵥ (s2.mean - m_pred) =
      Hᵀ *ᵥ (s1.Sigma⁻¹ *ᵥ (y - H *ᵥ m_pred)) :=
    hs2_step ▸ vbakfInnerStepRepaired_mean_normal hP m_pred H y nuPred nuK SigmaPred hs1_pd
  have hquad_sub : ((s1.mean - m_pred) ⬝ᵥ (P_pred⁻¹ *ᵥ (s1.mean - m_pred)) +
        (y - H *ᵥ s1.mean) ⬝ᵥ (s1.Sigma⁻¹ *ᵥ (y - H *ᵥ s1.mean))) -
      ((s2.mean - m_pred) ⬝ᵥ (P_pred⁻¹ *ᵥ (s2.mean - m_pred)) +
        (y - H *ᵥ s2.mean) ⬝ᵥ (s1.Sigma⁻¹ *ᵥ (y - H *ᵥ s2.mean))) =
      (s1.mean - s2.mean) ⬝ᵥ (s2.cov⁻¹ *ᵥ (s1.mean - s2.mean)) := by
    set δ := s1.mean - s2.mean; set dm := s2.mean - m_pred; set r := y - H *ᵥ s2.mean
    have hq1 : (s1.mean - m_pred) ⬝ᵥ (P_pred⁻¹ *ᵥ (s1.mean - m_pred)) =
        δ ⬝ᵥ (P_pred⁻¹ *ᵥ δ) + 2 * (δ ⬝ᵥ (P_pred⁻¹ *ᵥ dm)) + dm ⬝ᵥ (P_pred⁻¹ *ᵥ dm) := by
      rw [show s1.mean - m_pred = δ + dm by dsimp [δ, dm]; abel]
      simp only [Matrix.mulVec_add, add_dotProduct, dotProduct_add,
        hP.inv.isHermitian.isSymm.dotProduct_mulVec_comm (x := δ) (y := dm)]; ring
    have hq2 : (y - H *ᵥ s1.mean) ⬝ᵥ (s1.Sigma⁻¹ *ᵥ (y - H *ᵥ s1.mean)) =
        r ⬝ᵥ (s1.Sigma⁻¹ *ᵥ r) - 2 * (δ ⬝ᵥ (Hᵀ *ᵥ (s1.Sigma⁻¹ *ᵥ r))) +
          δ ⬝ᵥ ((Hᵀ * s1.Sigma⁻¹ * H) *ᵥ δ) := by
      rw [show y - H *ᵥ s1.mean = r - H *ᵥ δ by dsimp [δ, r]; rw [Matrix.mulVec_sub]; abel]
      have h1 : (H *ᵥ δ) ⬝ᵥ (s1.Sigma⁻¹ *ᵥ r) = δ ⬝ᵥ (Hᵀ *ᵥ (s1.Sigma⁻¹ *ᵥ r)) :=
        (dotProduct_comm _ _).trans (Matrix.dotProduct_transpose_mulVec H δ _).symm
      have h2 : (H *ᵥ δ) ⬝ᵥ (s1.Sigma⁻¹ *ᵥ (H *ᵥ δ)) = δ ⬝ᵥ ((Hᵀ * s1.Sigma⁻¹ * H) *ᵥ δ) := by
        rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
        exact (dotProduct_comm _ _).trans (Matrix.dotProduct_transpose_mulVec H δ _).symm
      rw [Matrix.mulVec_sub s1.Sigma⁻¹, sub_dotProduct, dotProduct_sub, dotProduct_sub,
        hs1_pd.inv.isHermitian.isSymm.dotProduct_mulVec_comm (x := r) (y := H *ᵥ δ), h1, h2]; ring
    have hcross : P_pred⁻¹ *ᵥ dm - Hᵀ *ᵥ (s1.Sigma⁻¹ *ᵥ r) = 0 := by
      rw [show r = (y - H *ᵥ m_pred) - H *ᵥ dm by dsimp [r, dm]; rw [Matrix.mulVec_sub]; abel,
        Matrix.mulVec_sub s1.Sigma⁻¹, Matrix.mulVec_sub Hᵀ, sub_sub_eq_add_sub,
        Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, ← Matrix.add_mulVec, hnorm, sub_self]
    have hcross_dot : δ ⬝ᵥ (P_pred⁻¹ *ᵥ dm) - δ ⬝ᵥ (Hᵀ *ᵥ (s1.Sigma⁻¹ *ᵥ r)) = 0 := by
      rw [← dotProduct_sub, hcross, dotProduct_zero]
    rw [hq1, hq2, hcov_inv, Matrix.add_mulVec, dotProduct_add]; linarith [hcross_dot]
  have hlogdetP := PaperLib.Matrix.PosDef.logDetDiv_eq_sub_log_det hs1_cov hs2_cov
  simp only [RCLike.re_to_real] at hlogdetP
  have htrP_id : (s2.cov⁻¹ * s2.cov).trace = (Fintype.card (Fin n) : ℝ) := by
    let _ := hs2_cov.isUnit.invertible
    rw [Matrix.inv_mul_of_invertible, Matrix.trace_one]
  have hP1 : (P_pred⁻¹ * s1.cov).trace + ((Hᵀ * s1.Sigma⁻¹ * H) * s1.cov).trace =
      (s1.cov * s2.cov⁻¹).trace := by
    rw [← Matrix.trace_add, ← Matrix.add_mul, ← hcov_inv, Matrix.trace_mul_comm]
  have hP2 : (P_pred⁻¹ * s2.cov).trace + ((Hᵀ * s1.Sigma⁻¹ * H) * s2.cov).trace =
      (Fintype.card (Fin n) : ℝ) := by
    rw [← Matrix.trace_add, ← Matrix.add_mul, ← hcov_inv, htrP_id]
  have hlogdetW := PaperLib.Matrix.PosDef.logDetDiv_eq_sub_log_det hs1_pd.inv hs2_pd.inv
  have hW2_inv : (s2.Sigma⁻¹)⁻¹ = s2.Sigma := by
    let _ := hs2_pd.isUnit.invertible; exact Matrix.inv_inv_of_invertible s2.Sigma
  simp only [RCLike.re_to_real, hW2_inv] at hlogdetW
  have htrW_id : (s2.Sigma * s2.Sigma⁻¹).trace = (Fintype.card (Fin d) : ℝ) := by
    let _ := hs2_pd.isUnit.invertible; rw [Matrix.mul_inv_of_invertible, Matrix.trace_one]
  set c₁ : ℝ := nuPred - d - 1; set c₂ : ℝ := nuK - d - 1
  have hc₂ : 0 < c₂ := by dsimp [c₂]; linarith
  set R : Matrix (Fin d) (Fin d) ℝ :=
    H * s2.cov * Hᵀ + Matrix.vecMulVec (y - H *ᵥ s2.mean) (y - H *ᵥ s2.mean)
  set M : Matrix (Fin d) (Fin d) ℝ := c₁ • SigmaPred + R
  have hM_eq : M = c₂ • s2.Sigma := by
    have hs_eq : s2.Sigma = (c₁ / c₂) • SigmaPred + (1 / c₂) • R := by
      have h1 : s2.Sigma = (step s1).Sigma := congrArg VBAKFInnerState.Sigma hs2_step
      have h2 : s2.cov = (step s1).cov := congrArg VBAKFInnerState.cov hs2_step
      have h3 : s2.mean = (step s1).mean := congrArg VBAKFInnerState.mean hs2_step
      dsimp only [R, c₁, c₂]; rw [h1, h2, h3]; dsimp only [step]
      rw [vbakfInnerStepRepaired_def]; dsimp only; rw [smul_add]; abel
    rw [hs_eq, smul_add, smul_smul, smul_smul, mul_div_cancel₀ _ hc₂.ne',
      mul_one_div_cancel hc₂.ne', one_smul]
  have hW_lin : ∀ W : Matrix (Fin d) (Fin d) ℝ,
      c₁ * (SigmaPred * W).trace + (W * R).trace = (M * W).trace := fun W ↦ by
    dsimp [M]; rw [Matrix.add_mul, Matrix.trace_add, Matrix.smul_mul, Matrix.trace_smul,
      smul_eq_mul, Matrix.trace_mul_comm W]
  have hMW : (M * s1.Sigma⁻¹).trace = c₂ * (s1.Sigma⁻¹ * s2.Sigma).trace := by
    rw [hM_eq, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, Matrix.trace_mul_comm]
  have hMW' : (M * s2.Sigma⁻¹).trace = c₂ * (Fintype.card (Fin d) : ℝ) := by
    rw [hM_eq, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, htrW_id]
  have hR_tr : ∀ W : Matrix (Fin d) (Fin d) ℝ, (W * R).trace =
      ((Hᵀ * W * H) * s2.cov).trace + (y - H *ᵥ s2.mean) ⬝ᵥ (W *ᵥ (y - H *ᵥ s2.mean)) :=
    fun W ↦ by dsimp [R]; rw [Matrix.mul_add, Matrix.trace_add, trace_mul_conjTranspose_right,
      trace_mul_vecMulVec]
  change vbakfFreeEnergyVal P_pred m_pred H y nuPred nuK SigmaPred s2.Sigma⁻¹ s2.mean s2.cov +
      (s1.mean - s2.mean) ⬝ᵥ (s2.cov⁻¹ *ᵥ (s1.mean - s2.mean)) +
      PaperLib.Matrix.logDetDiv s1.cov s2.cov +
      (nuK - d - 1) * PaperLib.Matrix.logDetDiv s1.Sigma⁻¹ s2.Sigma⁻¹ ≤
    vbakfFreeEnergyVal P_pred m_pred H y nuPred nuK SigmaPred s1.Sigma⁻¹ s1.mean s1.cov
  dsimp only [vbakfFreeEnergyVal]
  simp only [Matrix.mul_add, Matrix.trace_add, trace_mul_vecMulVec, trace_mul_conjTranspose_right]
  nlinarith [hquad_sub, hlogdetP, hP1, hP2, hW_lin s1.Sigma⁻¹, hW_lin s2.Sigma⁻¹,
    hMW, hMW', hlogdetW, hR_tr s1.Sigma⁻¹, hR_tr s2.Sigma⁻¹]

/-- Flattened finite index type for VB-AKF precision-mean-covariance state `(W, m, P)`. -/
abbrev VBAKFIdx (n d : ℕ) := (Fin d × Fin d) ⊕ Fin n ⊕ (Fin n × Fin n)
/-- Euclidean space `ℝ^N` carrying the flattened VB-AKF coordinates `(W, m, P)`. -/
abbrev VBAKFEucl (n d : ℕ) := EuclideanSpace ℝ (VBAKFIdx n d)
/-- Pack precision matrix `W`, mean `m`, and covariance `P` into `VBAKFEucl n d`. -/
@[expose] def vbakfPack {n d : ℕ} (W : Matrix (Fin d) (Fin d) ℝ) (m : Fin n → ℝ)
    (P : Matrix (Fin n) (Fin n) ℝ) : VBAKFEucl n d :=
  WithLp.toLp 2 (Sum.elim (fun p : Fin d × Fin d ↦ W p.1 p.2)
    (Sum.elim m (fun p : Fin n × Fin n ↦ P p.1 p.2)))
/-- Continuous linear projection extracting the `W` block from `VBAKFEucl n d`. -/
@[expose] def vbakfUnpackWCLM {n d : ℕ} : VBAKFEucl n d →L[ℝ] Matrix (Fin d) (Fin d) ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x ↦ Matrix.of fun i j ↦ x (Sum.inl (i, j)),
      map_add' := fun _ _ ↦ (by ext; rfl), map_smul' := fun _ _ ↦ (by ext; rfl) }
/-- Continuous linear projection extracting the `m` block from `VBAKFEucl n d`. -/
@[expose] def vbakfUnpackMCLM {n d : ℕ} : VBAKFEucl n d →L[ℝ] (Fin n → ℝ) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x i ↦ x (Sum.inr (Sum.inl i)),
      map_add' := fun _ _ ↦ (by ext; rfl), map_smul' := fun _ _ ↦ (by ext; rfl) }
/-- Continuous linear projection extracting the `P` block from `VBAKFEucl n d`. -/
@[expose] def vbakfUnpackPCLM {n d : ℕ} : VBAKFEucl n d →L[ℝ] Matrix (Fin n) (Fin n) ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x ↦ Matrix.of fun i j ↦ x (Sum.inr (Sum.inr (i, j))),
      map_add' := fun _ _ ↦ (by ext; rfl), map_smul' := fun _ _ ↦ (by ext; rfl) }
lemma vbakfUnpackWCLM_apply {n d : ℕ} (x : VBAKFEucl n d) (i j : Fin d) :
    vbakfUnpackWCLM x i j = x (Sum.inl (i, j)) := rfl
lemma vbakfUnpackMCLM_apply {n d : ℕ} (x : VBAKFEucl n d) (i : Fin n) :
    vbakfUnpackMCLM x i = x (Sum.inr (Sum.inl i)) := rfl
lemma vbakfUnpackPCLM_apply {n d : ℕ} (x : VBAKFEucl n d) (i j : Fin n) :
    vbakfUnpackPCLM x i j = x (Sum.inr (Sum.inr (i, j))) := rfl
@[simp] lemma vbakfUnpackWCLM_pack {n d : ℕ} (W : Matrix (Fin d) (Fin d) ℝ) (m : Fin n → ℝ)
    (P : Matrix (Fin n) (Fin n) ℝ) : vbakfUnpackWCLM (vbakfPack W m P) = W := by ext; rfl
@[simp] lemma vbakfUnpackMCLM_pack {n d : ℕ} (W : Matrix (Fin d) (Fin d) ℝ) (m : Fin n → ℝ)
    (P : Matrix (Fin n) (Fin n) ℝ) : vbakfUnpackMCLM (vbakfPack W m P) = m := by ext; rfl
@[simp] lemma vbakfUnpackPCLM_pack {n d : ℕ} (W : Matrix (Fin d) (Fin d) ℝ) (m : Fin n → ℝ)
    (P : Matrix (Fin n) (Fin n) ℝ) : vbakfUnpackPCLM (vbakfPack W m P) = P := by ext; rfl

/-- Squared Euclidean distance in `VBAKFEucl n d` decomposes as the sum of squared Frobenius
norms of the `W`, `m`, and `P` blocks. -/
lemma vbakfPack_dist_sq {n d : ℕ} (W₁ W₂ : Matrix (Fin d) (Fin d) ℝ)
    (m₁ m₂ : Fin n → ℝ) (P₁ P₂ : Matrix (Fin n) (Fin n) ℝ) :
    dist (vbakfPack W₁ m₁ P₁) (vbakfPack W₂ m₂ P₂) ^ 2 =
      (∑ i, ∑ j, (W₁ i j - W₂ i j) ^ 2) + (∑ i, (m₁ i - m₂ i) ^ 2) +
        (∑ i, ∑ j, (P₁ i j - P₂ i j) ^ 2) := by
  rw [dist_eq_norm, EuclideanSpace.norm_sq_eq]; simp only [vbakfPack, PiLp.sub_apply,
    Real.norm_eq_abs, sq_abs, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
    Fintype.sum_prod_type]; ring

/-- Real-analyticity of `vbakfFreeEnergyVal` on the open cone where `W` and `P` are
positive definite. -/
lemma analyticAt_vbakfFreeEnergy {n d : ℕ} (P_pred : Matrix (Fin n) (Fin n) ℝ)
    (m_pred : Fin n → ℝ) (H : Matrix (Fin d) (Fin n) ℝ) (y : Fin d → ℝ)
    (nuPred nuK : ℝ) (SigmaPred : Matrix (Fin d) (Fin d) ℝ)
    {x₀ : VBAKFEucl n d} (hW₀ : (vbakfUnpackWCLM x₀).PosDef)
    (hP₀ : (vbakfUnpackPCLM x₀).PosDef) :
    AnalyticAt ℝ (fun x : VBAKFEucl n d ↦
      vbakfFreeEnergyVal P_pred m_pred H y nuPred nuK SigmaPred
        (vbakfUnpackWCLM x) (vbakfUnpackMCLM x) (vbakfUnpackPCLM x)) x₀ := by
  have hW_e : ∀ i j, AnalyticAt ℝ (fun x : VBAKFEucl n d ↦ vbakfUnpackWCLM x i j) x₀ :=
    fun i j ↦ (EuclideanSpace.proj (𝕜 := ℝ) (Sum.inl (i, j)) : VBAKFEucl n d →L[ℝ] ℝ).analyticAt x₀
  have hm_e : ∀ i, AnalyticAt ℝ (fun x : VBAKFEucl n d ↦ vbakfUnpackMCLM x i) x₀ := fun i ↦
    (EuclideanSpace.proj (𝕜 := ℝ) (Sum.inr (Sum.inl i)) : VBAKFEucl n d →L[ℝ] ℝ).analyticAt x₀
  have hP_e : ∀ i j, AnalyticAt ℝ (fun x : VBAKFEucl n d ↦ vbakfUnpackPCLM x i j) x₀ :=
    fun i j ↦ (EuclideanSpace.proj (𝕜 := ℝ)
      (Sum.inr (Sum.inr (i, j))) : VBAKFEucl n d →L[ℝ] ℝ).analyticAt x₀
  have hdet_an : ∀ {m : ℕ} (M : VBAKFEucl n d → Matrix (Fin m) (Fin m) ℝ),
      (∀ i j, AnalyticAt ℝ (fun x ↦ M x i j) x₀) → AnalyticAt ℝ (fun x ↦ (M x).det) x₀ :=
    fun M hM ↦ by
      simp_rw [Matrix.det_apply']; exact Finset.analyticAt_fun_sum Finset.univ fun σ _ ↦
        (analyticAt_const (v := ((Equiv.Perm.sign σ : ℤ) : ℝ))).smul
          (Finset.analyticAt_fun_prod Finset.univ fun i _ ↦ hM (σ i) i)
  have htr_const : ∀ {m : ℕ} (C : Matrix (Fin m) (Fin m) ℝ)
      (M : VBAKFEucl n d → Matrix (Fin m) (Fin m) ℝ), (∀ i j, AnalyticAt ℝ (fun x ↦ M x i j) x₀) →
      AnalyticAt ℝ (fun x ↦ (C * M x).trace) x₀ := fun C M hM ↦ by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
    exact Finset.analyticAt_fun_sum Finset.univ fun i _ ↦
      Finset.analyticAt_fun_sum Finset.univ fun k _ ↦ analyticAt_const.mul (hM k i)
  have hquadM : AnalyticAt ℝ (fun x : VBAKFEucl n d ↦
      (vbakfUnpackMCLM x - m_pred) ⬝ᵥ (P_pred⁻¹ *ᵥ (vbakfUnpackMCLM x - m_pred))) x₀ := by
    simp only [dotProduct, Matrix.mulVec, Pi.sub_apply]
    exact Finset.analyticAt_fun_sum Finset.univ fun i _ ↦ ((hm_e i).sub analyticAt_const).mul
      (Finset.analyticAt_fun_sum Finset.univ fun j _ ↦
        analyticAt_const.mul ((hm_e j).sub analyticAt_const))
  have htrWHPH : AnalyticAt ℝ (fun x : VBAKFEucl n d ↦
      (vbakfUnpackWCLM x * (H * vbakfUnpackPCLM x * Hᵀ)).trace) x₀ := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply]
    exact Finset.analyticAt_fun_sum Finset.univ fun i _ ↦ Finset.analyticAt_fun_sum Finset.univ
      fun j _ ↦ (hW_e i j).mul (Finset.analyticAt_fun_sum Finset.univ fun k _ ↦
        (Finset.analyticAt_fun_sum Finset.univ fun l _ ↦
          analyticAt_const.mul (hP_e l k)).mul analyticAt_const)
  have htrWrr : AnalyticAt ℝ (fun x : VBAKFEucl n d ↦
      (vbakfUnpackWCLM x * Matrix.vecMulVec (y - H *ᵥ vbakfUnpackMCLM x)
        (y - H *ᵥ vbakfUnpackMCLM x)).trace) x₀ := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.vecMulVec_apply,
      Pi.sub_apply, Matrix.mulVec, dotProduct]
    exact Finset.analyticAt_fun_sum Finset.univ fun i _ ↦ Finset.analyticAt_fun_sum Finset.univ
      fun j _ ↦ (hW_e i j).mul ((analyticAt_const.sub (Finset.analyticAt_fun_sum Finset.univ
        fun k _ ↦ analyticAt_const.mul (hm_e k))).mul (analyticAt_const.sub
          (Finset.analyticAt_fun_sum Finset.univ fun k _ ↦ analyticAt_const.mul (hm_e k))))
  have hlogW := (analyticAt_log hW₀.det_pos).comp_of_eq (hdet_an _ hW_e) rfl
  have hlogP := (analyticAt_log hP₀.det_pos).comp_of_eq (hdet_an _ hP_e) rfl
  simp_rw [vbakfFreeEnergyVal, Matrix.mul_add, Matrix.trace_add]
  exact ((((analyticAt_const.mul (htr_const SigmaPred _ hW_e)).sub
    (analyticAt_const.mul hlogW)).add (htr_const P_pred⁻¹ _ hP_e)).add hquadM |>.sub
    hlogP).add (htrWHPH.add htrWrr)

/-- Fréchet derivative of `X ↦ log det X` at a positive-definite real matrix `X₀`. -/
lemma hasFDerivAt_log_det_posDef {m : ℕ} {X₀ : Matrix (Fin m) (Fin m) ℝ}
    (hX₀ : X₀.PosDef) :
    HasFDerivAt (fun X : Matrix (Fin m) (Fin m) ℝ ↦ Real.log X.det)
      ((⟨traceLinearMap (Fin m) ℝ ℝ, continuous_id.matrix_trace⟩ :
        Matrix (Fin m) (Fin m) ℝ →L[ℝ] ℝ).comp
        (ContinuousLinearMap.mul ℝ (Matrix (Fin m) (Fin m) ℝ) X₀⁻¹)) X₀ := by
  have hlog := (Real.hasDerivAt_log hX₀.det_pos.ne').comp_hasFDerivAt X₀
    (Matrix.hasFDerivAt_det ((Matrix.isUnit_iff_isUnit_det X₀).mp hX₀.isUnit))
  refine hlog.congr_fderiv (ContinuousLinearMap.ext fun dX ↦ ?_)
  change (X₀.det)⁻¹ * (X₀.det * (X₀⁻¹ * dX).trace) = (X₀⁻¹ * dX).trace
  rw [← mul_assoc, inv_mul_cancel₀ hX₀.det_pos.ne', one_mul]

/-- Exact Fréchet derivative of `vbakfFreeEnergyVal` after one repaired VB-AKF step. -/
lemma hasFDerivAt_vbakfFreeEnergy_step {n d : ℕ} {P_pred : Matrix (Fin n) (Fin n) ℝ}
    (hP : P_pred.PosDef) (m_pred : Fin n → ℝ) (H : Matrix (Fin d) (Fin n) ℝ)
    (y : Fin d → ℝ) {nuPred nuK : ℝ} (hnu : (d : ℝ) + 1 < nuPred) (hnuK : nuK = nuPred + 1)
    {SigmaPred : Matrix (Fin d) (Fin d) ℝ} (hSigma0 : SigmaPred.PosDef)
    {W₀ : Matrix (Fin d) (Fin d) ℝ} (hW₀ : W₀.PosDef) (m₀ : Fin n → ℝ)
    {P₀ : Matrix (Fin n) (Fin n) ℝ} (_hP₀ : P₀.PosDef) :
    let s₁ := vbakfInnerStepRepaired P_pred m_pred H y nuPred nuK SigmaPred ⟨W₀⁻¹, m₀, P₀⟩
    let W₁ := s₁.Sigma⁻¹; let x₁ := vbakfPack W₁ s₁.mean s₁.cov
    ∃ df : VBAKFEucl n d →L[ℝ] ℝ, HasFDerivAt (fun x : VBAKFEucl n d ↦
        vbakfFreeEnergyVal P_pred m_pred H y nuPred nuK SigmaPred
          (vbakfUnpackWCLM x) (vbakfUnpackMCLM x) (vbakfUnpackPCLM x)) df x₁ ∧
      ∀ dx : VBAKFEucl n d, df dx = -2 * (vbakfUnpackMCLM dx ⬝ᵥ
            (Hᵀ *ᵥ ((W₁ - W₀) *ᵥ (y - H *ᵥ s₁.mean)))) +
          ((Hᵀ * (W₁ - W₀) * H) * vbakfUnpackPCLM dx).trace := by
  dsimp only; let st₀ : VBAKFInnerState n d := ⟨W₀⁻¹, m₀, P₀⟩
  let s₁ := vbakfInnerStepRepaired P_pred m_pred H y nuPred nuK SigmaPred st₀
  let W₁ := s₁.Sigma⁻¹; let x₁ := vbakfPack W₁ s₁.mean s₁.cov
  set c₁ : ℝ := nuPred - d - 1; set c₂ : ℝ := nuK - d - 1
  have hc₁ : 0 < c₁ := by dsimp [c₁]; linarith
  have hc₂ : 0 < c₂ := by dsimp [c₂]; linarith
  have hW₀_inv_inv : (W₀⁻¹)⁻¹ = W₀ := by
    let _ := hW₀.isUnit.invertible; exact Matrix.inv_inv_of_invertible W₀
  have hcov_eq : s₁.cov = kalmanMeasUpdateCov H W₀⁻¹ P_pred :=
    vbakfInnerStepRepaired_cov_eq hP m_pred H y nuPred nuK SigmaPred (st := st₀) hW₀.inv
  have hP₁ : s₁.cov.PosDef := hcov_eq ▸ posDef_kalmanMeasUpdateCov_of_posDef H hP hW₀.inv
  have hP₁_inv : s₁.cov⁻¹ = P_pred⁻¹ + Hᵀ * W₀ * H := by
    rw [hcov_eq, inv_kalmanMeasUpdateCov_eq_precision H hP hW₀.inv, hW₀_inv_inv]
  have hs₁_pd : s₁.Sigma.PosDef := by
    have heq : s₁.Sigma = (c₁ / c₂) • SigmaPred + ((1 / c₂) • (H * s₁.cov * Hᵀ) +
        (1 / c₂) • Matrix.vecMulVec (y - H *ᵥ s₁.mean) (y - H *ᵥ s₁.mean)) := by
      dsimp only [s₁, c₁, c₂]; rw [vbakfInnerStepRepaired_def]; dsimp only; abel
    rw [heq]; exact (hSigma0.smul (div_pos hc₁ hc₂)).add_posSemidef
      (((hP₁.posSemidef.mul_mul_conjTranspose_same H).smul (div_pos zero_lt_one hc₂).le).add
        ((posSemidef_vecMulVec_self _).smul (div_pos zero_lt_one hc₂).le))
  have hW₁ : W₁.PosDef := hs₁_pd.inv
  have hW₁_inv : W₁⁻¹ = s₁.Sigma := by
    let _ := hs₁_pd.isUnit.invertible; exact Matrix.inv_inv_of_invertible s₁.Sigma
  have hx₁_W : vbakfUnpackWCLM x₁ = W₁ := vbakfUnpackWCLM_pack _ _ _
  have hx₁_m : vbakfUnpackMCLM x₁ = s₁.mean := vbakfUnpackMCLM_pack _ _ _
  have hx₁_P : vbakfUnpackPCLM x₁ = s₁.cov := vbakfUnpackPCLM_pack _ _ _
  let trW : Matrix (Fin d) (Fin d) ℝ →L[ℝ] ℝ :=
    ⟨traceLinearMap (Fin d) ℝ ℝ, continuous_id.matrix_trace⟩
  let trP : Matrix (Fin n) (Fin n) ℝ →L[ℝ] ℝ :=
    ⟨traceLinearMap (Fin n) ℝ ℝ, continuous_id.matrix_trace⟩
  let f1 : VBAKFEucl n d → ℝ := fun x ↦ c₁ * (SigmaPred * vbakfUnpackWCLM x).trace
  let df1 : VBAKFEucl n d →L[ℝ] ℝ := c₁ • (trW.comp
    ((ContinuousLinearMap.mul ℝ (Matrix (Fin d) (Fin d) ℝ) SigmaPred).comp vbakfUnpackWCLM))
  have h1 : HasFDerivAt f1 df1 x₁ := (trW.hasFDerivAt.comp x₁
    ((ContinuousLinearMap.mul ℝ (Matrix (Fin d) (Fin d) ℝ) SigmaPred).comp
      vbakfUnpackWCLM).hasFDerivAt).const_mul c₁
  let f2 : VBAKFEucl n d → ℝ := fun x ↦ c₂ * Real.log (vbakfUnpackWCLM x).det
  let df2 : VBAKFEucl n d →L[ℝ] ℝ := c₂ • (trW.comp
    ((ContinuousLinearMap.mul ℝ (Matrix (Fin d) (Fin d) ℝ) W₁⁻¹).comp vbakfUnpackWCLM))
  have h2 : HasFDerivAt f2 df2 x₁ := by
    have hlog := (hasFDerivAt_log_det_posDef (hx₁_W ▸ hW₁)).comp x₁ vbakfUnpackWCLM.hasFDerivAt
    rw [hx₁_W] at hlog; exact hlog.const_mul c₂
  let f3 : VBAKFEucl n d → ℝ := fun x ↦ (P_pred⁻¹ * vbakfUnpackPCLM x).trace
  let df3 : VBAKFEucl n d →L[ℝ] ℝ := trP.comp
    ((ContinuousLinearMap.mul ℝ (Matrix (Fin n) (Fin n) ℝ) P_pred⁻¹).comp vbakfUnpackPCLM)
  have h3 : HasFDerivAt f3 df3 x₁ := trP.hasFDerivAt.comp x₁
    ((ContinuousLinearMap.mul ℝ (Matrix (Fin n) (Fin n) ℝ) P_pred⁻¹).comp
      vbakfUnpackPCLM).hasFDerivAt
  let Bm : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ) →L[ℝ] ℝ :=
    (LinearMap.mk₂ ℝ (fun u v : Fin n → ℝ ↦ u ⬝ᵥ (P_pred⁻¹ *ᵥ v))
      (fun _ _ _ ↦ add_dotProduct _ _ _) (fun _ _ _ ↦ smul_dotProduct _ _ _)
      (fun _ _ _ ↦ by rw [Matrix.mulVec_add, dotProduct_add])
      (fun _ _ _ ↦ by rw [Matrix.mulVec_smul, dotProduct_smul])).toContinuousBilinearMap
  have h4 := Bm.hasFDerivAt_of_bilinear
    ((vbakfUnpackMCLM (n := n) (d := d)).hasFDerivAt (x := x₁) |>.sub_const m_pred)
    ((vbakfUnpackMCLM (n := n) (d := d)).hasFDerivAt (x := x₁) |>.sub_const m_pred)
  let f5 : VBAKFEucl n d → ℝ := fun x ↦ Real.log (vbakfUnpackPCLM x).det
  let df5 : VBAKFEucl n d →L[ℝ] ℝ := trP.comp
    ((ContinuousLinearMap.mul ℝ (Matrix (Fin n) (Fin n) ℝ) s₁.cov⁻¹).comp vbakfUnpackPCLM)
  have h5 : HasFDerivAt f5 df5 x₁ := by
    have hlog := (hasFDerivAt_log_det_posDef (hx₁_P ▸ hP₁)).comp x₁ vbakfUnpackPCLM.hasFDerivAt
    rwa [hx₁_P] at hlog
  let Bwp : VBAKFEucl n d →L[ℝ] VBAKFEucl n d →L[ℝ] ℝ :=
    (LinearMap.mk₂ ℝ (fun u v : VBAKFEucl n d ↦
        (vbakfUnpackWCLM u * (H * vbakfUnpackPCLM v * Hᵀ)).trace)
      (fun _ _ _ ↦ by simp only [map_add, Matrix.add_mul, Matrix.trace_add])
      (fun _ _ _ ↦ by simp only [map_smul, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul])
      (fun _ _ _ ↦ by simp only [map_add, Matrix.mul_add, Matrix.add_mul, Matrix.trace_add])
      (fun _ _ _ ↦ by simp only [map_smul, Matrix.mul_smul, Matrix.smul_mul, Matrix.trace_smul,
        smul_eq_mul])).toContinuousBilinearMap
  have h6 := Bwp.hasFDerivAt_of_bilinear
    ((ContinuousLinearMap.id ℝ (VBAKFEucl n d)).hasFDerivAt (x := x₁))
    ((ContinuousLinearMap.id ℝ (VBAKFEucl n d)).hasFDerivAt (x := x₁))
  let wProj : Fin d → Fin d → VBAKFEucl n d →L[ℝ] ℝ := fun i j ↦
    (EuclideanSpace.proj (𝕜 := ℝ) (Sum.inl (i, j)) : VBAKFEucl n d →L[ℝ] ℝ)
  let mProj : Fin n → VBAKFEucl n d →L[ℝ] ℝ := fun l ↦
    (EuclideanSpace.proj (𝕜 := ℝ) (Sum.inr (Sum.inl l)) : VBAKFEucl n d →L[ℝ] ℝ)
  let rProj : Fin d → VBAKFEucl n d →L[ℝ] ℝ := fun i ↦ - ∑ l : Fin n, H i l • mProj l
  set r₁ := y - H *ᵥ s₁.mean
  have hr_deriv : ∀ i : Fin d,
      HasFDerivAt (fun x ↦ (y - H *ᵥ vbakfUnpackMCLM x) i) (rProj i) x₁ := fun i ↦ by
    have hs := HasFDerivAt.sum (x := x₁) fun l (_ : l ∈ Finset.univ) ↦
      ((mProj l).hasFDerivAt (x := x₁)).const_mul (H i l)
    simpa [rProj, sub_eq_add_neg, Matrix.mulVec, dotProduct, mProj, vbakfUnpackMCLM_apply] using
      hs.neg.const_add (y i)
  let df7 : VBAKFEucl n d →L[ℝ] ℝ := ∑ i : Fin d, ∑ j : Fin d,
    (W₁ i j • (r₁ i • rProj j + r₁ j • rProj i) + (r₁ i * r₁ j) • wProj i j)
  have h7 : HasFDerivAt (fun x : VBAKFEucl n d ↦
      (vbakfUnpackWCLM x * Matrix.vecMulVec (y - H *ᵥ vbakfUnpackMCLM x)
        (y - H *ᵥ vbakfUnpackMCLM x)).trace) df7 x₁ := by
    have hterm : ∀ i j : Fin d, HasFDerivAt
        (fun x ↦ wProj i j x * ((y - H *ᵥ vbakfUnpackMCLM x) i * (y - H *ᵥ vbakfUnpackMCLM x) j))
        (W₁ i j • (r₁ i • rProj j + r₁ j • rProj i) + (r₁ i * r₁ j) • wProj i j) x₁ :=
      fun i j ↦ by
        refine ((wProj i j).hasFDerivAt.mul ((hr_deriv i).mul (hr_deriv j))).congr_fderiv
          (ContinuousLinearMap.ext fun dx ↦ ?_)
        have hw : wProj i j x₁ = W₁ i j := rfl
        have hri : (y - H *ᵥ vbakfUnpackMCLM x₁) i = r₁ i := by simp [r₁, hx₁_m]
        have hrj : (y - H *ᵥ vbakfUnpackMCLM x₁) j = r₁ j := by simp [r₁, hx₁_m]
        simp only [add_apply, smul_apply, smul_eq_mul, hw, hri, hrj]
        change W₁ i j * (r₁ i * rProj j dx + r₁ j * rProj i dx) +
            r₁ i * r₁ j * wProj i j dx = _; ring
    refine (HasFDerivAt.sum fun i (_ : i ∈ Finset.univ) ↦
      HasFDerivAt.sum fun j (_ : j ∈ Finset.univ) ↦ hterm i j).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun x ↦ ?_)
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.vecMulVec_apply,
      Finset.sum_apply]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    have hwx : wProj i j x = vbakfUnpackWCLM x i j := by simp [wProj, vbakfUnpackWCLM_apply]
    rw [hwx]; ring
  have hsum := (((h1.sub h2).add h3).add h4 |>.sub h5).add (h6.add h7)
  refine ⟨_, hsum.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x ↦ ?_), fun dx ↦ ?_⟩
  · change vbakfFreeEnergyVal P_pred m_pred H y nuPred nuK SigmaPred
        (vbakfUnpackWCLM x) (vbakfUnpackMCLM x) (vbakfUnpackPCLM x) =
      (((f1 x - f2 x + f3 x + Bm (vbakfUnpackMCLM x - m_pred) (vbakfUnpackMCLM x - m_pred)) -
        f5 x) + (Bwp x x +
        (vbakfUnpackWCLM x * Matrix.vecMulVec (y - H *ᵥ vbakfUnpackMCLM x)
          (y - H *ᵥ vbakfUnpackMCLM x)).trace))
    have hBm : Bm (vbakfUnpackMCLM x - m_pred) (vbakfUnpackMCLM x - m_pred) =
        (vbakfUnpackMCLM x - m_pred) ⬝ᵥ (P_pred⁻¹ *ᵥ (vbakfUnpackMCLM x - m_pred)) := rfl
    have hBwp : Bwp x x = (vbakfUnpackWCLM x * (H * vbakfUnpackPCLM x * Hᵀ)).trace := rfl
    rw [hBm, hBwp]; dsimp only [vbakfFreeEnergyVal, f1, f2, f3, f5]; rw [Matrix.mul_add,
      Matrix.trace_add]
  · set dW := vbakfUnpackWCLM dx; set dm := vbakfUnpackMCLM dx; set dP := vbakfUnpackPCLM dx
    have hsum_eval :
        (((((df1 - df2) + df3) +
          ((ContinuousLinearMap.precompR (VBAKFEucl n d) Bm) (vbakfUnpackMCLM x₁ - m_pred)
            vbakfUnpackMCLM + (ContinuousLinearMap.precompL (VBAKFEucl n d) Bm) vbakfUnpackMCLM
            (vbakfUnpackMCLM x₁ - m_pred))) - df5) +
          (((ContinuousLinearMap.precompR (VBAKFEucl n d) Bwp)
            ((ContinuousLinearMap.id ℝ (VBAKFEucl n d)) x₁)
            (ContinuousLinearMap.id ℝ _) +
            (ContinuousLinearMap.precompL (VBAKFEucl n d) Bwp) (ContinuousLinearMap.id ℝ _)
            ((ContinuousLinearMap.id ℝ (VBAKFEucl n d)) x₁)) +
            df7)) dx =
        (c₁ * (SigmaPred * dW).trace - c₂ * (W₁⁻¹ * dW).trace + (dW * (H * s₁.cov * Hᵀ)).trace) +
          ((P_pred⁻¹ * dP).trace - (s₁.cov⁻¹ * dP).trace + (W₁ * (H * dP * Hᵀ)).trace) +
          ((s₁.mean - m_pred) ⬝ᵥ (P_pred⁻¹ *ᵥ dm) + dm ⬝ᵥ (P_pred⁻¹ *ᵥ (s₁.mean - m_pred))) +
          df7 dx := by
      change (c₁ * (SigmaPred * dW).trace - c₂ * (W₁⁻¹ * dW).trace + (P_pred⁻¹ * dP).trace +
          ((vbakfUnpackMCLM x₁ - m_pred) ⬝ᵥ (P_pred⁻¹ *ᵥ dm) +
            dm ⬝ᵥ (P_pred⁻¹ *ᵥ (vbakfUnpackMCLM x₁ - m_pred))) - (s₁.cov⁻¹ * dP).trace) +
          ((vbakfUnpackWCLM x₁ * (H * dP * Hᵀ)).trace +
            (dW * (H * vbakfUnpackPCLM x₁ * Hᵀ)).trace + df7 dx) = _
      rw [hx₁_W, hx₁_m, hx₁_P]; ring
    trans (c₁ * (SigmaPred * dW).trace - c₂ * (W₁⁻¹ * dW).trace + (dW * (H * s₁.cov * Hᵀ)).trace) +
        ((P_pred⁻¹ * dP).trace - (s₁.cov⁻¹ * dP).trace + (W₁ * (H * dP * Hᵀ)).trace) +
        ((s₁.mean - m_pred) ⬝ᵥ (P_pred⁻¹ *ᵥ dm) + dm ⬝ᵥ (P_pred⁻¹ *ᵥ (s₁.mean - m_pred))) +
        df7 dx
    · exact hsum_eval
    have hdW_zero : c₁ * (SigmaPred * dW).trace - c₂ * (W₁⁻¹ * dW).trace +
        (dW * (H * s₁.cov * Hᵀ)).trace + (dW * Matrix.vecMulVec r₁ r₁).trace = 0 := by
      rw [Matrix.trace_mul_comm dW (H * s₁.cov * Hᵀ), Matrix.trace_mul_comm dW _]
      have hM_eq : c₁ • SigmaPred + H * s₁.cov * Hᵀ + Matrix.vecMulVec r₁ r₁ = c₂ • W₁⁻¹ := by
        rw [hW₁_inv]; have hs_eq : s₁.Sigma = (c₁ / c₂) • SigmaPred +
            (1 / c₂) • (H * s₁.cov * Hᵀ) + (1 / c₂) • Matrix.vecMulVec r₁ r₁ := by
          dsimp only [s₁, c₁, c₂, r₁]; rw [vbakfInnerStepRepaired_def]
        rw [hs_eq, smul_add, smul_add, smul_smul, smul_smul, smul_smul,
          mul_div_cancel₀ _ hc₂.ne', mul_one_div_cancel hc₂.ne', one_smul, one_smul]
      have htr := congrArg (fun M ↦ (M * dW).trace) hM_eq
      simp only [Matrix.add_mul, Matrix.trace_add, Matrix.smul_mul, Matrix.trace_smul,
        smul_eq_mul] at htr; linarith
    have h7_eval : df7 dx = -2 * (dm ⬝ᵥ (Hᵀ *ᵥ (W₁ *ᵥ r₁))) +
        (dW * Matrix.vecMulVec r₁ r₁).trace := by
      dsimp only [df7]; simp only [sum_apply, add_apply, smul_apply, smul_eq_mul]
      have hr_dx : ∀ i : Fin d, rProj i dx = - ∑ l : Fin n, H i l * dm l := fun i ↦ by
        simp [rProj, mProj, dm, vbakfUnpackMCLM_apply]
      have hw_dx : ∀ i j : Fin d, wProj i j dx = dW i j := fun _ _ ↦ rfl
      simp_rw [hr_dx, hw_dx]
      have hsum1 : (∑ i : Fin d, ∑ j : Fin d, W₁ i j * (r₁ i * - ∑ l : Fin n, H j l * dm l)) =
          -(dm ⬝ᵥ (Hᵀ *ᵥ (W₁ *ᵥ r₁))) := by
        simp only [dotProduct, Matrix.mulVec, Matrix.transpose_apply, mul_neg, Finset.mul_sum,
          Finset.sum_neg_distrib]
        congr 1; rw [Finset.sum_comm]
        refine (Finset.sum_congr rfl fun j _ ↦ Finset.sum_comm).trans ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun j _ ↦
          Finset.sum_congr rfl fun i _ ↦ ?_
        rw [hW₁.isHermitian.isSymm.apply j i]; ring
      have hsum2 : (∑ i : Fin d, ∑ j : Fin d, W₁ i j * (r₁ j * - ∑ l : Fin n, H i l * dm l)) =
          -(dm ⬝ᵥ (Hᵀ *ᵥ (W₁ *ᵥ r₁))) := by
        simp only [dotProduct, Matrix.mulVec, Matrix.transpose_apply, mul_neg, Finset.mul_sum,
          Finset.sum_neg_distrib]
        congr 1; rw [Finset.sum_comm]
        refine (Finset.sum_congr rfl fun j _ ↦ Finset.sum_comm).trans ?_
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun l _ ↦ Finset.sum_comm.trans
          (Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring)
      have hsum3 : (∑ i : Fin d, ∑ j : Fin d, (r₁ i * r₁ j) * dW i j) =
          (dW * Matrix.vecMulVec r₁ r₁).trace := by
        simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.vecMulVec_apply]
        exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
      simp_rw [mul_add, Finset.sum_add_distrib]; rw [hsum1, hsum2, hsum3]; ring
    have hdm_eq : ((s₁.mean - m_pred) ⬝ᵥ (P_pred⁻¹ *ᵥ dm) +
        dm ⬝ᵥ (P_pred⁻¹ *ᵥ (s₁.mean - m_pred))) -
        2 * (dm ⬝ᵥ (Hᵀ *ᵥ (W₁ *ᵥ r₁))) = -2 * (dm ⬝ᵥ (Hᵀ *ᵥ ((W₁ - W₀) *ᵥ r₁))) := by
      have hnorm := vbakfInnerStepRepaired_mean_normal hP m_pred H y nuPred nuK SigmaPred
        (st := st₀) hW₀.inv
      dsimp only [st₀] at hnorm; rw [hW₀_inv_inv] at hnorm
      have hPsym := hP.inv.isHermitian.isSymm.dotProduct_mulVec_comm (x := s₁.mean - m_pred)
        (y := dm)
      have hcross : P_pred⁻¹ *ᵥ (s₁.mean - m_pred) - Hᵀ *ᵥ (W₀ *ᵥ r₁) = 0 := by
        have hr_eq : Hᵀ *ᵥ (W₀ *ᵥ r₁) =
            Hᵀ *ᵥ (W₀ *ᵥ (y - H *ᵥ m_pred)) - (Hᵀ * W₀ * H) *ᵥ (s₁.mean - m_pred) := by
          dsimp [r₁]
          rw [show y - H *ᵥ s₁.mean = (y - H *ᵥ m_pred) - H *ᵥ (s₁.mean - m_pred) by
            rw [Matrix.mulVec_sub]; abel]
          simp only [Matrix.mulVec_sub, Matrix.mulVec_mulVec, Matrix.mul_assoc]
        rw [hr_eq, show P_pred⁻¹ *ᵥ (s₁.mean - m_pred) -
            (Hᵀ *ᵥ (W₀ *ᵥ (y - H *ᵥ m_pred)) - (Hᵀ * W₀ * H) *ᵥ (s₁.mean - m_pred)) =
            (P_pred⁻¹ + Hᵀ * W₀ * H) *ᵥ (s₁.mean - m_pred) - Hᵀ *ᵥ (W₀ *ᵥ (y - H *ᵥ m_pred)) by
          rw [Matrix.add_mulVec]; abel, hnorm, sub_self]
      have hd0 : dm ⬝ᵥ (P_pred⁻¹ *ᵥ (s₁.mean - m_pred)) - dm ⬝ᵥ (Hᵀ *ᵥ (W₀ *ᵥ r₁)) = 0 := by
        rw [← dotProduct_sub, hcross, dotProduct_zero]
      have hdot_diff : dm ⬝ᵥ (P_pred⁻¹ *ᵥ (s₁.mean - m_pred)) - dm ⬝ᵥ (Hᵀ *ᵥ (W₁ *ᵥ r₁)) =
          -(dm ⬝ᵥ (Hᵀ *ᵥ ((W₁ - W₀) *ᵥ r₁))) := by
        rw [← show Hᵀ *ᵥ (W₁ *ᵥ r₁) - Hᵀ *ᵥ (W₀ *ᵥ r₁) = Hᵀ *ᵥ ((W₁ - W₀) *ᵥ r₁) by
          rw [← Matrix.mulVec_sub, ← Matrix.sub_mulVec], dotProduct_sub]; linarith
      linarith
    have hdP_eq : (P_pred⁻¹ * dP).trace - (s₁.cov⁻¹ * dP).trace + (W₁ * (H * dP * Hᵀ)).trace =
        ((Hᵀ * (W₁ - W₀) * H) * dP).trace := by
      rw [hP₁_inv, trace_mul_conjTranspose_right W₁ H dP]
      have htr : ((P_pred⁻¹ - (P_pred⁻¹ + Hᵀ * W₀ * H) + Hᵀ * W₁ * H) * dP).trace =
          ((Hᵀ * (W₁ - W₀) * H) * dP).trace := by
        rw [show P_pred⁻¹ - (P_pred⁻¹ + Hᵀ * W₀ * H) + Hᵀ * W₁ * H = Hᵀ * (W₁ - W₀) * H by
          rw [Matrix.mul_sub, Matrix.sub_mul]; abel]
      simpa only [Matrix.add_mul, Matrix.sub_mul, Matrix.trace_add, Matrix.trace_sub] using htr
    linarith

/-- Quadratic descent inequality for `vbakfFreeEnergyVal` along the repaired VB-AKF inner
iterate sequence in flattened Euclidean coordinates `VBAKFEucl n d`. -/
lemma vbakf_full_descent {n d : ℕ} {P_pred : Matrix (Fin n) (Fin n) ℝ}
    (hP : P_pred.PosDef) (m_pred : Fin n → ℝ) (H : Matrix (Fin d) (Fin n) ℝ)
    (y : Fin d → ℝ) {nuPred nuK : ℝ} (hnu : (d : ℝ) + 1 < nuPred) (hnuK : nuK = nuPred + 1)
    {SigmaPred : Matrix (Fin d) (Fin d) ℝ} (hSigma0 : SigmaPred.PosDef)
    {w_lo w_hi p_lo p_hi : ℝ} (hw_lo : 0 < w_lo) (hw_le : w_lo ≤ w_hi)
    (hp_lo : 0 < p_lo) (hp_le : p_lo ≤ p_hi)
    (hW_bounds : ∀ k : ℕ,
      let st := vbakfInnerIterate (vbakfInnerStepRepaired P_pred m_pred H y nuPred nuK SigmaPred)
        m_pred P_pred SigmaPred
      (st (k + 2)).Sigma⁻¹.PosDef ∧
      ((st (k + 2)).Sigma⁻¹ - w_lo • (1 : Matrix (Fin d) (Fin d) ℝ)).PosSemidef ∧
      (w_hi • (1 : Matrix (Fin d) (Fin d) ℝ) - (st (k + 2)).Sigma⁻¹).PosSemidef)
    (hst_cov : ∀ j : ℕ,
      let st := vbakfInnerIterate (vbakfInnerStepRepaired P_pred m_pred H y nuPred nuK SigmaPred)
        m_pred P_pred SigmaPred
      (st (j + 1)).cov.PosDef ∧
      ((st (j + 1)).cov - p_lo • (1 : Matrix (Fin n) (Fin n) ℝ)).PosSemidef ∧
      (p_hi • (1 : Matrix (Fin n) (Fin n) ℝ) - (st (j + 1)).cov).PosSemidef) :
    let st := vbakfInnerIterate (vbakfInnerStepRepaired P_pred m_pred H y nuPred nuK SigmaPred)
      m_pred P_pred SigmaPred
    let x_seq : ℕ → VBAKFEucl n d := fun j ↦ vbakfPack (st j).Sigma⁻¹ (st j).mean (st j).cov
    let L_E : VBAKFEucl n d → ℝ := fun x ↦
      vbakfFreeEnergyVal P_pred m_pred H y nuPred nuK SigmaPred
        (vbakfUnpackWCLM x) (vbakfUnpackMCLM x) (vbakfUnpackPCLM x)
    ∃ κ_x > (0 : ℝ), ∀ k : ℕ,
      L_E (x_seq (k + 3)) + κ_x * dist (x_seq (k + 2)) (x_seq (k + 3)) ^ 2 ≤
        L_E (x_seq (k + 2)) := by
  dsimp only; let st := vbakfInnerIterate
    (vbakfInnerStepRepaired P_pred m_pred H y nuPred nuK SigmaPred) m_pred P_pred SigmaPred
  have hp_hi : 0 < p_hi := hp_lo.trans_le hp_le; have hw_hi : 0 < w_hi := hw_lo.trans_le hw_le
  set c₂ : ℝ := nuK - d - 1; have hc₂ : 0 < c₂ := by dsimp [c₂]; linarith
  let κ_W : ℝ := c₂ * (w_lo / (2 * w_hi ^ 3)); let κ_m : ℝ := p_hi⁻¹
  let κ_P : ℝ := p_lo / (2 * p_hi ^ 3); let κ_x : ℝ := min κ_W (min κ_m κ_P)
  have hκ_x : 0 < κ_x := lt_min (mul_pos hc₂ (div_pos hw_lo (by positivity)))
    (lt_min (inv_pos.mpr hp_hi) (div_pos hp_lo (mul_pos (by norm_num) (pow_pos hp_hi 3))))
  refine ⟨κ_x, hκ_x, fun k ↦ ?_⟩
  have hant := vbakfFreeEnergyVal_antitone_iterate_full hP m_pred H y hnu hnuK hSigma0 (k + 1)
  dsimp only at hant
  have hld_W := logDetDiv_ge_frobenius_sq hw_lo hw_le (hW_bounds k).1 (hW_bounds (k + 1)).1
    (hW_bounds k).2.2 (hW_bounds (k + 1)).2.1 (hW_bounds (k + 1)).2.2
  have hld_P := logDetDiv_ge_frobenius_sq hp_lo hp_le (hst_cov (k + 1)).1 (hst_cov (k + 2)).1
    (hst_cov (k + 1)).2.2 (hst_cov (k + 2)).2.1 (hst_cov (k + 2)).2.2
  have hPinv_lb : ((st (k + 3)).cov⁻¹ - p_hi⁻¹ • (1 : Matrix (Fin n) (Fin n) ℝ)).PosSemidef := by
    have hinv := posDef_inv_sub_inv (hst_cov (k + 2)).1 (hst_cov (k + 2)).2.2
    rwa [inv_smul_one hp_hi.ne'] at hinv
  have hquad_m : κ_m * ∑ i, ((st (k + 2)).mean i - (st (k + 3)).mean i) ^ 2 ≤
      ((st (k + 2)).mean - (st (k + 3)).mean) ⬝ᵥ
        ((st (k + 3)).cov⁻¹ *ᵥ ((st (k + 2)).mean - (st (k + 3)).mean)) := by
    set δm := (st (k + 2)).mean - (st (k + 3)).mean
    have hd := hPinv_lb.dotProduct_mulVec_nonneg δm
    simp only [star_trivial, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
      dotProduct_sub, dotProduct_smul, smul_eq_mul, sub_nonneg] at hd
    have hsq : (∑ i, ((st (k + 2)).mean i - (st (k + 3)).mean i) ^ 2) = δm ⬝ᵥ δm := by
      simp only [dotProduct, δm, Pi.sub_apply, sq]
    change p_hi⁻¹ * ∑ i, ((st (k + 2)).mean i - (st (k + 3)).mean i) ^ 2 ≤
      δm ⬝ᵥ ((st (k + 3)).cov⁻¹ *ᵥ δm); rwa [hsq]
  have hmul_W : κ_W * ∑ i, ∑ j, ((st (k + 2)).Sigma⁻¹ i j - (st (k + 3)).Sigma⁻¹ i j) ^ 2 ≤
      c₂ * PaperLib.Matrix.logDetDiv (st (k + 2)).Sigma⁻¹ (st (k + 3)).Sigma⁻¹ := by
    dsimp [κ_W]; rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hld_W hc₂.le
  set x₂ := vbakfPack (st (k + 2)).Sigma⁻¹ (st (k + 2)).mean (st (k + 2)).cov
  set x₃ := vbakfPack (st (k + 3)).Sigma⁻¹ (st (k + 3)).mean (st (k + 3)).cov
  have hkx_le : κ_x * dist x₂ x₃ ^ 2 ≤
      κ_W * (∑ i, ∑ j, ((st (k + 2)).Sigma⁻¹ i j - (st (k + 3)).Sigma⁻¹ i j) ^ 2) +
        κ_m * (∑ i, ((st (k + 2)).mean i - (st (k + 3)).mean i) ^ 2) +
        κ_P * (∑ i, ∑ j, ((st (k + 2)).cov i j - (st (k + 3)).cov i j) ^ 2) := by
    rw [vbakfPack_dist_sq, mul_add, mul_add]; exact add_le_add (add_le_add
      (mul_le_mul_of_nonneg_right (min_le_left _ _)
        (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
      (mul_le_mul_of_nonneg_right ((min_le_right _ _).trans (min_le_left _ _))
        (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)))
      (mul_le_mul_of_nonneg_right ((min_le_right _ _).trans (min_le_right _ _))
        (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
  dsimp only [x₂, x₃]; simp only [vbakfUnpackWCLM_pack, vbakfUnpackMCLM_pack, vbakfUnpackPCLM_pack]
  linarith

end Papers.arxiv_1308_5875
