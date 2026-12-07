module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Liangzu Peng, Uday Kiran Reddy Tadipatri,
   Ziqing Xu, Eric Eaton, René Vidal, "Recovery Guarantees for Continual Learning of Dependent
   Tasks: Memory, Data-Dependent Regularization, and Data-Dependent Weights", arXiv:2604.17578
   (v1), https://arxiv.org/abs/2604.17578. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2604_17578.TheoremGeneral

import Papers.arxiv_2604_17578.BasicLemmas
import Papers.arxiv_2604_17578.HighDimStats
import Papers.arxiv_2604_17578.ConcentrationBounds
import Papers.arxiv_2604_17578.NoiseConcentration

/-!
# Recovery Guarantee 1: Scale-Invariant Rate (`Corollary 3`), `theorem:general`, and Weights

Formalizes Corollary 3, `theorem:general` (`eq:stat_recovery`), and the Section 3.2 weight-choice
identities from `CL_AISTATS_2026.tex` (`arXiv:2604.17578v1`). Proves the scale-invariant
finite-sample rate (`corollary_three_rate`), the headline guarantee `theorem_general` for
arbitrary nonnegative weights `w`, and the weight-choice identities (`singleTaskWeight`,
`nEff_uniformWeight`, `wRatioMax_uniformWeight_one`, `samplePropWeight`).
-/

public section

open MeasureTheory ProbabilityTheory Real Set Filter
open scoped Topology NNReal ENNReal BigOperators InnerProductSpace

namespace Papers.arxiv_2604_17578

section ScaleInvariantGeneral

/-- For every nonnegative weight vector `w`, the product `wAvg T w * T * nEff M w` is bounded above
by the total sample budget `T * m` independently of the scaling of `w`. -/
lemma wAvg_mul_T_mul_nEff_le_T_mul_m {T m : ℕ} (M : Finset (Fin T × Fin m))
    {w : Fin T → ℝ} (hw : ∀ t, 0 ≤ w t) :
    wAvg T w * (T : ℝ) * nEff M w ≤ (T : ℝ) * (m : ℝ) := by
  by_cases hT : T = 0
  · subst hT; simp
  · have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hT)
    have hwT : wAvg T w * (T : ℝ) = ∑ t : Fin T, w t := by
      rw [wAvg_def, div_mul_cancel₀ _ hT_pos.ne']
    rw [hwT, Finset.sum_mul]
    calc ∑ t : Fin T, w t * nEff M w
        ≤ ∑ _t : Fin T, (m : ℝ) := by
          refine Finset.sum_le_sum fun t _ ↦ ?_
          by_cases hwt : 0 < w t
          · have hle : nEff M w * w t ≤ (taskSampleCount M t : ℝ) :=
              (le_div_iff₀ hwt).mp (nEff_le M hwt)
            have hcnt_le : taskSampleCount M t ≤ m := by
              rw [taskSampleCount_def]
              exact (Finset.card_le_univ _).trans_eq (Fintype.card_fin m)
            have hcast : (taskSampleCount M t : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hcnt_le
            linarith
          · have hw0 : w t = 0 := le_antisymm (not_lt.mp hwt) (hw t)
            rw [hw0, zero_mul]; positivity
      _ = (T : ℝ) * (m : ℝ) := by simp

/-- Weight-independent unit truncation-bias coefficient such that
`bsqCoeffVal T d_x w L_G σ M₂ = wAvg T w * bsqUnitCoeff d_x L_G σ M₂`. -/
@[expose]
noncomputable def bsqUnitCoeff (d_x : ℕ) (L_G σ M₂ : ℝ) : ℝ :=
  256 * (L_G ^ 2 * σ ^ 2 / (d_x : ℝ) ^ 2) * ((d_x : ℝ) + 64) +
    32 * (L_G * σ / (d_x : ℝ)) * Real.sqrt (2 * M₂ * ((d_x : ℝ) + 64))

lemma bsqCoeffVal_eq_wAvg_mul_unit (T d_x : ℕ) (w : Fin T → ℝ) (L_G σ M₂ : ℝ) :
    bsqCoeffVal T d_x w L_G σ M₂ = wAvg T w * bsqUnitCoeff d_x L_G σ M₂ := by
  rw [bsqCoeffVal_def, bsqUnitCoeff]; ring

lemma bsqUnitCoeff_pos {d_x : ℕ} (hd_x : 0 < d_x) {L_G σ M₂ : ℝ} (hL : 0 < L_G) (hσ : 0 < σ) :
    0 < bsqUnitCoeff d_x L_G σ M₂ := by
  have hdx_pos : (0 : ℝ) < (d_x : ℝ) := Nat.cast_pos.mpr hd_x
  have h1 : 0 < 256 * (L_G ^ 2 * σ ^ 2 / (d_x : ℝ) ^ 2) * ((d_x : ℝ) + 64) := by positivity
  have h2 : 0 ≤ 32 * (L_G * σ / (d_x : ℝ)) * Real.sqrt (2 * M₂ * ((d_x : ℝ) + 64)) :=
    mul_nonneg (by positivity) (Real.sqrt_nonneg _)
  dsimp [bsqUnitCoeff]; linarith

/-- Scale-invariant `\poly(σ)` numerator independent of `w` and `M`, used in Corollary 3 and
`theorem:general` (`eq:stat_recovery`). -/
@[expose]
noncomputable def scaleInvPolySigma (T m d_x d_y : ℕ) (C δ σ ν L_G α k_G M₂ : ℝ) : ℝ :=
  let r_v : ℝ := rBarV ν d_y (T * m) δ
  let D_unit : ℝ := (C + 1) + C * (1 + 4 * r_v)
  let γ : ℝ := (d_x : ℝ) / (256 * σ ^ 2)
  let β_up : ℝ := bsqUnitCoeff d_x L_G σ M₂ * ((T : ℝ) * (m : ℝ)) /
    ((2 : ℝ) ^ α * k_G * (C + 1))
  (2 : ℝ) ^ α * k_G * D_unit *
    (rBarX σ d_x m δ ^ α + (16 : ℝ) ^ α * σ ^ α / (d_x : ℝ) ^ (α / 2) +
      (max (256 * σ ^ 2 / (d_x : ℝ) * Real.log (β_up * γ ^ (α / 2))) 0) ^ (α / 2))

lemma scaleInvPolySigma_nonneg (T m d_x d_y : ℕ) (δ L_G α M₂ : ℝ) {C σ ν k_G : ℝ}
    (hC : 1 < C) (hσ : 0 ≤ σ) (hν : 0 ≤ ν) (hk_G : 0 ≤ k_G) :
    0 ≤ scaleInvPolySigma T m d_x d_y C δ σ ν L_G α k_G M₂ := by
  dsimp [scaleInvPolySigma]
  have hrv_nn : 0 ≤ rBarV ν d_y (T * m) δ := rBarV_nonneg hν d_y (T * m) δ
  have hrbar_nn : 0 ≤ rBarX σ d_x m δ := rBarX_nonneg hσ d_x m δ
  refine mul_nonneg (mul_nonneg (mul_nonneg (Real.rpow_nonneg (by norm_num) α) hk_G)
    (by nlinarith)) (add_nonneg (add_nonneg (Real.rpow_nonneg hrbar_nn α) ?_)
    (Real.rpow_nonneg (le_max_right _ _) _))
  exact div_nonneg (mul_nonneg (Real.rpow_nonneg (by norm_num) α) (Real.rpow_nonneg hσ α))
    (Real.rpow_nonneg (Nat.cast_nonneg d_x) _)

/-- Pure-real bound reducing `D * K_G r_x + 2 * Bsq` to `scaleInvPolySigma / (T * n_eff)`. -/
lemma scaleInvPolySigma_step_le {T m d_x d_y : ℕ} (hd_x : 0 < d_x)
    {C δ σ ν L_G α k_G M₂ w_avg n_eff K_Grx Bsq_val r_x : ℝ}
    (hT_pos : 0 < (T : ℝ)) (hm_pos : 0 < (m : ℝ)) (hnEff_pos : 0 < n_eff)
    (hw_prod_le : w_avg * (T : ℝ) * n_eff ≤ (T : ℝ) * (m : ℝ))
    (hC : 1 < C) (hσ : 0 < σ) (hν_nn : 0 ≤ ν) (hL_G : 0 < L_G) (hα : 0 < α) (hk_G : 0 < k_G)
    (hwAvg_pos : 0 < w_avg)
    (hbsq_le : 2 * Bsq_val ≤
      (w_avg * bsqUnitCoeff d_x L_G σ M₂) *
        Real.exp (-(d_x : ℝ) * (r_x - 2 * σ) ^ 2 / (256 * σ ^ 2)))
    (hr_opt :
      let D := ((C + 1) + C * (1 + 4 * rBarV ν d_y (T * m) δ)) / ((T : ℝ) * n_eff)
      let τ := w_avg * bsqUnitCoeff d_x L_G σ M₂
      let γ := (d_x : ℝ) / (256 * σ ^ 2)
      let β_opt := τ / ((2 : ℝ) ^ α * k_G * D)
      D * K_Grx + τ * Real.exp (-γ * (r_x - 2 * σ) ^ 2) ≤
        (2 : ℝ) ^ α * k_G * D *
          (rBarX σ d_x m δ ^ α + (16 : ℝ) ^ α * σ ^ α / (d_x : ℝ) ^ (α / 2) +
            (max (256 * σ ^ 2 / (d_x : ℝ) * Real.log (β_opt * γ ^ (α / 2))) 0) ^ (α / 2))) :
    (((C + 1) + C * (1 + 4 * rBarV ν d_y (T * m) δ)) / ((T : ℝ) * n_eff)) * K_Grx +
      2 * Bsq_val ≤
      scaleInvPolySigma T m d_x d_y C δ σ ν L_G α k_G M₂ / ((T : ℝ) * n_eff) := by
  have hC_pos : 0 < C := by linarith only [hC]
  have hrv_nn : 0 ≤ rBarV ν d_y (T * m) δ := rBarV_nonneg hν_nn d_y (T * m) δ
  obtain ⟨D_unit, hD_unit_def⟩ :
      ∃ v, (C + 1) + C * (1 + 4 * rBarV ν d_y (T * m) δ) = v := ⟨_, rfl⟩
  have hD_unit_pos : 0 < D_unit := hD_unit_def ▸ by nlinarith only [hC_pos, hrv_nn]
  have hD_pos : 0 < D_unit / ((T : ℝ) * n_eff) := div_pos hD_unit_pos (mul_pos hT_pos hnEff_pos)
  have hunit_pos : 0 < bsqUnitCoeff d_x L_G σ M₂ := bsqUnitCoeff_pos hd_x hL_G hσ
  have hτ_pos : 0 < w_avg * bsqUnitCoeff d_x L_G σ M₂ := mul_pos hwAvg_pos hunit_pos
  have hγ_pos : 0 < (d_x : ℝ) / (256 * σ ^ 2) :=
    div_pos (Nat.cast_pos.mpr hd_x) (mul_pos (by norm_num) (sq_pos_of_pos hσ))
  have h2α_pos : 0 < (2 : ℝ) ^ α := Real.rpow_pos_of_pos (by norm_num) α
  have hγ_rpow_pos : 0 < ((d_x : ℝ) / (256 * σ ^ 2)) ^ (α / 2) := Real.rpow_pos_of_pos hγ_pos _
  dsimp only at hr_opt
  rw [hD_unit_def] at hr_opt ⊢
  have hβ_le : (w_avg * bsqUnitCoeff d_x L_G σ M₂) /
        ((2 : ℝ) ^ α * k_G * (D_unit / ((T : ℝ) * n_eff))) ≤
      bsqUnitCoeff d_x L_G σ M₂ * ((T : ℝ) * (m : ℝ)) / ((2 : ℝ) ^ α * k_G * (C + 1)) := by
    have hrew : (w_avg * bsqUnitCoeff d_x L_G σ M₂) /
          ((2 : ℝ) ^ α * k_G * (D_unit / ((T : ℝ) * n_eff))) =
        bsqUnitCoeff d_x L_G σ M₂ * (w_avg * (T : ℝ) * n_eff) /
          ((2 : ℝ) ^ α * k_G * D_unit) := by
      field_simp [h2α_pos.ne', hk_G.ne', hD_unit_pos.ne', hT_pos.ne', hnEff_pos.ne']
    rw [hrew]
    have hnum_le : bsqUnitCoeff d_x L_G σ M₂ * (w_avg * (T : ℝ) * n_eff) ≤
        bsqUnitCoeff d_x L_G σ M₂ * ((T : ℝ) * (m : ℝ)) :=
      mul_le_mul_of_nonneg_left hw_prod_le hunit_pos.le
    have hden_ge : (2 : ℝ) ^ α * k_G * (C + 1) ≤ (2 : ℝ) ^ α * k_G * D_unit :=
      mul_le_mul_of_nonneg_left (by rw [← hD_unit_def]; nlinarith only [hC_pos, hrv_nn])
        (mul_pos h2α_pos hk_G).le
    exact (div_le_div_of_nonneg_right hnum_le
      (mul_pos (mul_pos h2α_pos hk_G) hD_unit_pos).le).trans
      (div_le_div_of_nonneg_left
        (mul_nonneg hunit_pos.le (mul_nonneg hT_pos.le hm_pos.le))
        (mul_pos (mul_pos h2α_pos hk_G) (by linarith only [hC_pos])) hden_ge)
  have hlog_le := Real.log_le_log
    (mul_pos (div_pos hτ_pos (mul_pos (mul_pos h2α_pos hk_G) hD_pos)) hγ_rpow_pos)
    (mul_le_mul_of_nonneg_right hβ_le hγ_rpow_pos.le)
  have hmax_rpow_le :
      (max (256 * σ ^ 2 / (d_x : ℝ) *
        Real.log (((w_avg * bsqUnitCoeff d_x L_G σ M₂) /
          ((2 : ℝ) ^ α * k_G * (D_unit / ((T : ℝ) * n_eff)))) *
          ((d_x : ℝ) / (256 * σ ^ 2)) ^ (α / 2))) 0) ^ (α / 2) ≤
      (max (256 * σ ^ 2 / (d_x : ℝ) *
        Real.log ((bsqUnitCoeff d_x L_G σ M₂ * ((T : ℝ) * (m : ℝ)) /
          ((2 : ℝ) ^ α * k_G * (C + 1))) *
          ((d_x : ℝ) / (256 * σ ^ 2)) ^ (α / 2))) 0) ^ (α / 2) :=
    Real.rpow_le_rpow (le_max_right _ _)
      (max_le_max_right 0 (mul_le_mul_of_nonneg_left hlog_le
        (div_nonneg (mul_nonneg (by norm_num) (sq_nonneg σ)) (Nat.cast_nonneg d_x))))
      (half_pos hα).le
  have hstep1 : (D_unit / ((T : ℝ) * n_eff)) * K_Grx + 2 * Bsq_val ≤
      (2 : ℝ) ^ α * k_G * (D_unit / ((T : ℝ) * n_eff)) *
        (rBarX σ d_x m δ ^ α + (16 : ℝ) ^ α * σ ^ α / (d_x : ℝ) ^ (α / 2) +
          (max (256 * σ ^ 2 / (d_x : ℝ) *
            Real.log (((w_avg * bsqUnitCoeff d_x L_G σ M₂) /
              ((2 : ℝ) ^ α * k_G * (D_unit / ((T : ℝ) * n_eff)))) *
              ((d_x : ℝ) / (256 * σ ^ 2)) ^ (α / 2))) 0) ^ (α / 2)) := by
    refine (add_le_add le_rfl hbsq_le).trans ?_
    rw [show -(d_x : ℝ) * (r_x - 2 * σ) ^ 2 / (256 * σ ^ 2) =
      -((d_x : ℝ) / (256 * σ ^ 2)) * (r_x - 2 * σ) ^ 2 by ring]
    exact hr_opt
  refine hstep1.trans ?_
  calc (2 : ℝ) ^ α * k_G * (D_unit / ((T : ℝ) * n_eff)) *
        (rBarX σ d_x m δ ^ α + (16 : ℝ) ^ α * σ ^ α / (d_x : ℝ) ^ (α / 2) +
          (max (256 * σ ^ 2 / (d_x : ℝ) *
            Real.log (((w_avg * bsqUnitCoeff d_x L_G σ M₂) /
              ((2 : ℝ) ^ α * k_G * (D_unit / ((T : ℝ) * n_eff)))) *
              ((d_x : ℝ) / (256 * σ ^ 2)) ^ (α / 2))) 0) ^ (α / 2))
      ≤ (2 : ℝ) ^ α * k_G * (D_unit / ((T : ℝ) * n_eff)) *
          (rBarX σ d_x m δ ^ α + (16 : ℝ) ^ α * σ ^ α / (d_x : ℝ) ^ (α / 2) +
            (max (256 * σ ^ 2 / (d_x : ℝ) *
              Real.log ((bsqUnitCoeff d_x L_G σ M₂ * ((T : ℝ) * (m : ℝ)) /
                ((2 : ℝ) ^ α * k_G * (C + 1))) *
                ((d_x : ℝ) / (256 * σ ^ 2)) ^ (α / 2))) 0) ^ (α / 2)) :=
        mul_le_mul_of_nonneg_left (add_le_add le_rfl hmax_rpow_le)
          (mul_pos (mul_pos h2α_pos hk_G) hD_pos).le
    _ = scaleInvPolySigma T m d_x d_y C δ σ ν L_G α k_G M₂ / ((T : ℝ) * n_eff) := by
        rw [scaleInvPolySigma, hD_unit_def]; ring

/-- **Corollary 3** (explicit scale-invariant finite-sample rate under `theorem:general-appendix_n`,
using `ε = 1 / (wAvg T w * T * nEff M w)` so the `w`-dependence enters cleanly as `1 / (T * n'')`).
-/
theorem corollary_three_rate {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω]
    {d_x d_y p T m : ℕ} (hT : 0 < T) (hm : 0 < m) (hd_x : 0 < d_x)
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    (M : Finset (Fin T × Fin m)) {w : Fin T → ℝ} (hw : ∀ t, 0 ≤ w t)
    (hw_pos : (posWeightTasks w).Nonempty) (hn_pos : 0 < nMin M)
    {Θ : Set (EuclideanSpace ℝ (Fin p))}
    {fParam : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin d_x) → EuclideanSpace ℝ (Fin d_y)}
    {fStar : EuclideanSpace ℝ (Fin d_x) → EuclideanSpace ℝ (Fin d_y)}
    {θStar : EuclideanSpace ℝ (Fin p)} (hθStar : θStar ∈ Θ) (hfStar : fParam θStar = fStar)
    {g : ∀ t : Fin T, (Fin t.1 → EuclideanSpace ℝ (Fin d_x)) → EuclideanSpace ℝ (Fin d_x)}
    {normF : (EuclideanSpace ℝ (Fin d_x) → EuclideanSpace ℝ (Fin d_y)) → ℝ}
    {L_F L_G σ ν α k_G C δ lam : ℝ} {K_G : ℝ → ℝ}
    {reg : EuclideanSpace ℝ (Fin p) → ℝ}
    {x₁ : Fin m → Ω → EuclideanSpace ℝ (Fin d_x)}
    {v : Fin T → Fin m → Ω → EuclideanSpace ℝ (Fin d_y)}
    (hσ : 0 < σ) (hα : 0 < α) (hk_G : 0 < k_G) (hC : 1 < C)
    (hδ_pos : 0 < δ) (hδ_le : δ ≤ 1)
    (hdm : IsDataModel μ g x₁ v σ ν)
    (hΘ : IsRealizableBoundedParam Θ fParam fStar)
    (hmom : HasFiniteDirectMoments μ (functionClass Θ fParam) fStar g (x₁ ⟨0, hm⟩))
    (hb_kappa : BddAbove (kurtosisRatioSet μ (functionClass Θ fParam) fStar g (x₁ ⟨0, hm⟩) w))
    (hlip : IsDirectDiffLipschitz Θ fParam fStar g normF L_F L_G K_G)
    (hKG_growth : ∀ r, rBarX σ d_x m δ ≤ r → K_G r ≤ k_G * r ^ α)
    (hlam_nn : 0 ≤ lam) (hlam_le : lam ≤ 4 * ν ^ 2 / ((T : ℝ) * nEff M w))
    (hreg_nn : ∀ θ ∈ Θ, 0 ≤ reg θ)
    (hn_sample :
      2 * kappaVal μ (functionClass Θ fParam) fStar g (x₁ ⟨0, hm⟩) w ^ 2 * C ^ 2 / (C - 1) ^ 2 *
        (Real.log (4 / δ) +
          (p : ℝ) * Real.log (1 + 2 * (L_F * Metric.diam Θ) * (T : ℝ) * (m : ℝ))) ≤
      (nMin M : ℝ))
    {θHat : Ω → EuclideanSpace ℝ (Fin p)}
    (hmin : ∀ ω, IsGlobalMinimizer
      (weightedReplayObj M w lam reg fParam
        (fun t i ↦ trajMap g t (x₁ i ω))
        (fun t i ↦ fStar (trajMap g t (x₁ i ω)) + v t i ω)) Θ (θHat ω)) :
    let x₁₀ := x₁ ⟨0, hm⟩
    let M₂ := M2Val μ (functionClass Θ fParam) fStar g x₁₀ w
    1 - δ ≤ μ.real {ω | weightedRecoveryError w g fStar (fParam (θHat ω)) x₁₀ μ ≤
      8 * C * ν ^ 2 *
          ((p : ℝ) * Real.log (1 + 2 * (L_F * Metric.diam Θ) * (T : ℝ) * (m : ℝ)) +
            reg θStar + Real.log (4 / δ)) /
          ((T : ℝ) * nEff M w) +
        scaleInvPolySigma T m d_x d_y C δ σ ν L_G α k_G M₂ / ((T : ℝ) * nEff M w)} := by
  dsimp only
  obtain ⟨x₁₀, hx₁₀_def⟩ : ∃ z, x₁ ⟨0, hm⟩ = z := ⟨_, rfl⟩
  rw [hx₁₀_def] at hmom hb_kappa hn_sample ⊢
  obtain ⟨M₂, hM₂_def⟩ : ∃ v, M2Val μ (functionClass Θ fParam) fStar g x₁₀ w = v := ⟨_, rfl⟩
  rw [hM₂_def]
  have hC_pos : 0 < C := by linarith only [hC]
  have hT_pos : 0 < (T : ℝ) := Nat.cast_pos.mpr hT
  have hm_pos : 0 < (m : ℝ) := Nat.cast_pos.mpr hm
  have hw_cnt : ∀ t, 0 < w t → 0 < taskSampleCount M t :=
    fun t _ ↦ lt_of_lt_of_le hn_pos (nMin_le M t)
  have hnEff_pos : 0 < nEff M w := nEff_pos hw_pos hw_cnt
  obtain ⟨B, hB_def⟩ : ∃ v, L_F * Metric.diam Θ = v := ⟨_, rfl⟩
  have hB_nn : 0 ≤ B := hB_def ▸ mul_nonneg hlip.L_F_pos.le Metric.diam_nonneg
  rw [hB_def] at hn_sample ⊢
  obtain ⟨Bnd, hBnd_def⟩ : ∃ Bnd, 8 * C * ν ^ 2 *
      ((p : ℝ) * Real.log (1 + 2 * B * (T : ℝ) * (m : ℝ)) + reg θStar + Real.log (4 / δ)) /
      ((T : ℝ) * nEff M w) +
    scaleInvPolySigma T m d_x d_y C δ σ ν L_G α k_G M₂ / ((T : ℝ) * nEff M w) = Bnd := ⟨_, rfl⟩
  rw [hBnd_def]
  have hBnd_nn : 0 ≤ Bnd := by
    have hlog1 : 0 ≤ Real.log (1 + 2 * B * (T : ℝ) * (m : ℝ)) :=
      Real.log_nonneg (le_add_of_nonneg_right
        (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hB_nn) hT_pos.le) hm_pos.le))
    have hlog4 : 0 ≤ Real.log (4 / δ) :=
      (Real.log_pos (by rw [one_lt_div hδ_pos]; linarith only [hδ_le])).le
    have hpoly_nn := scaleInvPolySigma_nonneg T m d_x d_y δ L_G α M₂ hC hσ.le hdm.nu_nonneg hk_G.le
    rw [← hBnd_def]
    exact add_nonneg
      (div_nonneg
        (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hC_pos.le) (sq_nonneg ν))
          (add_nonneg (add_nonneg (mul_nonneg (Nat.cast_nonneg p) hlog1) (hreg_nn θStar hθStar))
            hlog4))
        (mul_nonneg hT_pos.le hnEff_pos.le))
      (div_nonneg hpoly_nn (mul_nonneg hT_pos.le hnEff_pos.le))
  by_cases htriv : ∃ f ∈ functionClass Θ fParam, f ≠ fStar
  · obtain ⟨f₁, hf₁, hne₁⟩ := htriv
    obtain ⟨t₀, ht₀_mem⟩ := hw_pos
    have ht₀ : 0 < w t₀ := (mem_posWeightTasks w t₀).mp ht₀_mem
    have hκ_pos : 0 < kappaVal μ (functionClass Θ fParam) fStar g x₁₀ w :=
      lt_of_lt_of_le zero_lt_one (one_le_kappaVal hmom hb_kappa hf₁ hne₁ ht₀)
    have hsum_w_pos : 0 < ∑ t : Fin T, w t :=
      lt_of_lt_of_le ht₀ (Finset.single_le_sum (fun t _ ↦ hw t) (Finset.mem_univ t₀))
    have hwAvg_pos : 0 < wAvg T w := by rw [wAvg_def]; exact div_pos hsum_w_pos hT_pos
    have hw_prod_le := wAvg_mul_T_mul_nEff_le_T_mul_m M hw
    obtain ⟨r_v, hrv_def⟩ : ∃ v, rBarV ν d_y (T * m) δ = v := ⟨_, rfl⟩
    have hrv_nn : 0 ≤ r_v := hrv_def ▸ rBarV_nonneg hdm.nu_nonneg d_y (T * m) δ
    obtain ⟨ε, hε_def⟩ : ∃ v, 1 / (wAvg T w * (T : ℝ) * nEff M w) = v := ⟨_, rfl⟩
    have hε_pos : 0 < ε := hε_def ▸ one_div_pos.mpr (mul_pos (mul_pos hwAvg_pos hT_pos) hnEff_pos)
    obtain ⟨D, hD_def⟩ :
        ∃ v, ((C + 1) + C * (1 + 4 * r_v)) / ((T : ℝ) * nEff M w) = v := ⟨_, rfl⟩
    have hD_pos : 0 < D :=
      hD_def ▸ div_pos (by nlinarith only [hC_pos, hrv_nn]) (mul_pos hT_pos hnEff_pos)
    obtain ⟨τ, hτ_def⟩ : ∃ v, wAvg T w * bsqUnitCoeff d_x L_G σ M₂ = v := ⟨_, rfl⟩
    have hτ_pos : 0 < τ := hτ_def ▸ mul_pos hwAvg_pos (bsqUnitCoeff_pos hd_x hlip.L_G_pos hσ)
    obtain ⟨r_x, hr_x_ge, hr_opt⟩ := exists_radius_opt_bound hσ hd_x hm hδ_pos hδ_le
      hα hk_G hD_pos hτ_pos hKG_growth
    have hr3 : 3 * σ < r_x :=
      lt_of_lt_of_le (three_sigma_lt_rBarX hσ hd_x hm hδ_pos hδ_le) hr_x_ge
    have hr2 : 2 * σ < r_x := by linarith only [hσ, hr3]
    have hx₁₀_subG : IsSubGaussianCoordVec x₁₀ (σ ^ 2 / (d_x : ℝ)) μ :=
      hx₁₀_def ▸ hdm.x₁_subG ⟨0, hm⟩
    have hbsq_le : 2 * Bsq (functionClass Θ fParam) g fStar w r_x x₁₀ μ ≤
        (wAvg T w * bsqUnitCoeff d_x L_G σ M₂) *
          Real.exp (-(d_x : ℝ) * (r_x - 2 * σ) ^ 2 / (256 * σ ^ 2)) := by
      rw [← bsqCoeffVal_eq_wAvg_mul_unit, ← hM₂_def]
      exact two_mul_bsq_le_bsqCoeffVal_mul_exp hσ hr3 hd_x hw hx₁₀_subG hΘ hmom hlip
    have hpoly_bound : D * K_G r_x + 2 * Bsq (functionClass Θ fParam) g fStar w r_x x₁₀ μ ≤
        scaleInvPolySigma T m d_x d_y C δ σ ν L_G α k_G M₂ / ((T : ℝ) * nEff M w) := by
      rw [← hD_def, ← hrv_def]
      exact scaleInvPolySigma_step_le hd_x hT_pos hm_pos hnEff_pos hw_prod_le
        hC hσ hdm.nu_nonneg hlip.L_G_pos hα hk_G hwAvg_pos hbsq_le
        (by dsimp only at hr_opt ⊢; rwa [hrv_def, hD_def, hτ_def])
    obtain ⟨N_F, _, hNF_sub, hNF_net_both, hNF_card⟩ :=
      exists_finset_eps_net_functionClass hΘ hlip hε_pos
    have hNF_net : ∀ f ∈ functionClass Θ fParam, ∃ f' ∈ N_F, normF (f - f') ≤ ε :=
      fun f hf ↦ let ⟨f', hf', h1, _⟩ := hNF_net_both f hf; ⟨f', hf', h1⟩
    have hcard_exp : (N_F.card : ℝ) ≤
        Real.exp ((p : ℝ) * Real.log (1 + 2 * B * (T : ℝ) * (m : ℝ))) := by
      have hdiv_le : 1 + 2 * (L_F * Metric.diam Θ) / ε ≤ 1 + 2 * B * (T : ℝ) * (m : ℝ) := by
        rw [hB_def, ← hε_def]
        have hrew : 2 * B / (1 / (wAvg T w * (T : ℝ) * nEff M w)) =
            2 * B * (wAvg T w * (T : ℝ) * nEff M w) := by
          field_simp [hwAvg_pos.ne', hT_pos.ne', hnEff_pos.ne']
        rw [hrew]
        have hmul := mul_le_mul_of_nonneg_left hw_prod_le (show 0 ≤ 2 * B by linarith only [hB_nn])
        linarith only [hmul]
      have h1_pos : 0 < 1 + 2 * B * (T : ℝ) * (m : ℝ) :=
        add_pos_of_pos_of_nonneg zero_lt_one
          (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hB_nn) hT_pos.le) hm_pos.le)
      have h2B_nn : 0 ≤ 2 * (L_F * Metric.diam Θ) := by rw [hB_def]; linarith only [hB_nn]
      calc (N_F.card : ℝ) ≤ (1 + 2 * (L_F * Metric.diam Θ) / ε) ^ p := hNF_card
        _ ≤ (1 + 2 * B * (T : ℝ) * (m : ℝ)) ^ p :=
            pow_le_pow_left₀ (add_nonneg zero_le_one (div_nonneg h2B_nn hε_pos.le)) hdiv_le p
        _ = Real.exp ((p : ℝ) * Real.log (1 + 2 * B * (T : ℝ) * (m : ℝ))) := by
            rw [← Real.rpow_natCast, Real.rpow_def_of_pos h1_pos, mul_comm]
    have hBad_Q_le : μ.real {ω | ∃ f ∈ functionClass Θ fParam,
        2 * Bsq (functionClass Θ fParam) g fStar w r_x x₁₀ μ +
          (C + 1) * wAvg T w * K_G r_x * ε <
          QTerm M w g fStar f x₁₀ x₁ μ C ω} ≤ 3 * δ / 8 := by
      have hprob_Q := prob_exists_QTerm_gt_le M hw hσ.le hr2 hC hx₁₀_subG
        hdm.x₁_subG hdm.x₁_indep (fun i ↦ hx₁₀_def ▸ hdm.x₁_ident i ⟨0, hm⟩) hΘ hmom hb_kappa hlip
        hn_pos (fun t _ ↦ nMin_le M t) hNF_sub hNF_net
      have hnet_Q := card_mul_exp_q_le_div_four hC hκ_pos hδ_pos hcard_exp hn_sample
      have hrad_X := exp_rBarX_tail_le hσ hd_x hm hδ_pos hδ_le hr_x_ge
      linarith only [hprob_Q, hnet_Q, hrad_X]
    rcases eq_or_lt_of_le hdm.nu_nonneg with hν0 | hν_pos
    · symm at hν0
      have hlam0 : lam = 0 := le_antisymm
        (by rw [hν0] at hlam_le; norm_num at hlam_le; exact hlam_le) hlam_nn
      have hBad_V0_zero := measureReal_exists_noise_ne_zero_eq_zero hdm hν0
      refine one_sub_le_measureReal_of_compl_le ?_
      have hsub_bad : ({ω | weightedRecoveryError w g fStar (fParam (θHat ω)) x₁₀ μ ≤ Bnd})ᶜ ⊆
          {ω | ∃ f ∈ functionClass Θ fParam,
            2 * Bsq (functionClass Θ fParam) g fStar w r_x x₁₀ μ +
              (C + 1) * wAvg T w * K_G r_x * ε < QTerm M w g fStar f x₁₀ x₁ μ C ω} ∪
          {ω | ∃ (t : Fin T) (i : Fin m), v t i ω ≠ 0} := fun ω hω ↦ by
        by_contra hnot
        have hω' : Bnd < weightedRecoveryError w g fStar (fParam (θHat ω)) x₁₀ μ := not_le.mp hω
        simp only [Set.mem_union, not_or, Set.mem_ofPred, not_exists, not_and,
          not_lt, Classical.not_not] at hnot
        obtain ⟨hQ_le, hv_zero⟩ := hnot
        have hθ_mem : θHat ω ∈ Θ := ((isGlobalMinimizer_def _ _ _).mp (hmin ω)).1
        have hfHat_mem : fParam (θHat ω) ∈ functionClass Θ fParam :=
          (mem_functionClass).mpr ⟨θHat ω, hθ_mem, rfl⟩
        have hrec := replay_recovery_bound M w lam reg Θ fParam fStar g x₁₀ x₁ μ
          (fun t i ↦ trajMap g t (x₁ i ω)) v
          (fun t i ↦ fStar (trajMap g t (x₁ i ω)) + v t i ω)
          (hmin ω) hθStar hfStar (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) hw_cnt hC
        have hM_nonpos : MTerm M w g fStar (fParam (θHat ω)) x₁ v ω ≤ 0 := by
          rw [MTerm_def]
          refine mul_nonpos_of_nonneg_of_nonpos (one_div_nonneg.mpr hT_pos.le)
            (Finset.sum_nonpos fun q _ ↦ ?_)
          rw [hv_zero q.1 q.2, inner_zero_left, mul_zero, zero_sub, mul_neg]
          exact neg_nonpos.mpr
            (mul_nonneg (div_nonneg (hw q.1) (Nat.cast_nonneg _)) (sq_nonneg _))
        have hQ_hat := hQ_le (fParam (θHat ω)) hfHat_mem
        have hD_ge : (C + 1) * wAvg T w * K_G r_x * ε ≤ D * K_G r_x := by
          have hKG_nn := hlip.K_G_nonneg r_x (by linarith only [hσ, hr2])
          have hle1 : (C + 1) * wAvg T w * ε ≤ D := by
            rw [← hD_def, ← hε_def]
            have hcancel : (C + 1) * wAvg T w * (1 / (wAvg T w * (T : ℝ) * nEff M w)) =
                (C + 1) / ((T : ℝ) * nEff M w) := by
              field_simp [hwAvg_pos.ne', hT_pos.ne', hnEff_pos.ne']
            rw [hcancel]
            exact div_le_div_of_nonneg_right (by nlinarith only [hC_pos, hrv_nn])
              (mul_pos hT_pos hnEff_pos).le
          calc (C + 1) * wAvg T w * K_G r_x * ε
              = ((C + 1) * wAvg T w * ε) * K_G r_x := by ring
            _ ≤ D * K_G r_x := mul_le_mul_of_nonneg_right hle1 hKG_nn
        have hBnd_eq : Bnd =
            scaleInvPolySigma T m d_x d_y C δ σ 0 L_G α k_G M₂ / ((T : ℝ) * nEff M w) := by
          rw [← hBnd_def, hν0]; ring
        rw [hlam0] at hrec
        have hreg0 : 2 * C * 0 * (reg θStar - reg (θHat ω)) = 0 := by ring
        rw [hν0] at hpoly_bound
        have hCM : C * MTerm M w g fStar (fParam (θHat ω)) x₁ v ω ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos hC_pos.le hM_nonpos
        linarith only [hω', hrec, hreg0, hQ_hat, hD_ge, hBnd_eq, hpoly_bound, hCM]
      calc μ.real ({ω | weightedRecoveryError w g fStar (fParam (θHat ω)) x₁₀ μ ≤ Bnd})ᶜ
          ≤ μ.real ({ω | ∃ f ∈ functionClass Θ fParam,
              2 * Bsq (functionClass Θ fParam) g fStar w r_x x₁₀ μ +
                (C + 1) * wAvg T w * K_G r_x * ε < QTerm M w g fStar f x₁₀ x₁ μ C ω} ∪
              {ω | ∃ (t : Fin T) (i : Fin m), v t i ω ≠ 0}) := measureReal_mono hsub_bad
        _ ≤ μ.real {ω | ∃ f ∈ functionClass Θ fParam,
              2 * Bsq (functionClass Θ fParam) g fStar w r_x x₁₀ μ +
                (C + 1) * wAvg T w * K_G r_x * ε < QTerm M w g fStar f x₁₀ x₁ μ C ω} +
            μ.real {ω | ∃ (t : Fin T) (i : Fin m), v t i ω ≠ 0} := measureReal_union_le _ _
        _ ≤ δ := by linarith only [hBad_Q_le, hBad_V0_zero, hδ_pos]
    · obtain ⟨L₀, hL₀_def⟩ :
          ∃ v, (p : ℝ) * Real.log (1 + 2 * B * (T : ℝ) * (m : ℝ)) = v := ⟨_, rfl⟩
      have hlog4_pos : 0 < Real.log (4 / δ) :=
        Real.log_pos (by rw [one_lt_div hδ_pos]; linarith only [hδ_le])
      have hlogB_nn : 0 ≤ Real.log (1 + 2 * B * (T : ℝ) * (m : ℝ)) :=
        Real.log_nonneg (le_add_of_nonneg_right
          (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hB_nn) hT_pos.le) hm_pos.le))
      have hL₀_nn : 0 ≤ L₀ := hL₀_def ▸ mul_nonneg (Nat.cast_nonneg p) hlogB_nn
      obtain ⟨u_M, hu_M_def⟩ :
          ∃ v, 16 * ν ^ 2 * (Real.log (4 / δ) + L₀) / ((T : ℝ) * nEff M w) = v := ⟨_, rfl⟩
      have hu_M_pos : 0 < u_M := hu_M_def ▸
        div_pos (mul_pos (mul_pos (by norm_num) (sq_pos_of_pos hν_pos))
          (add_pos_of_pos_of_nonneg hlog4_pos hL₀_nn)) (mul_pos hT_pos hnEff_pos)
      have hrv_gt : 2 * ν * Real.sqrt (d_y : ℝ) < r_v :=
        hrv_def ▸ two_nu_sqrt_lt_rBarV hν_pos d_y (T * m) hδ_pos hδ_le
      have hBad_M_le : μ.real {ω | ∃ f ∈ functionClass Θ fParam,
          wAvg T w * K_G r_x * ε * (1 + 4 * r_v) + u_M / 2 <
            MTerm M w g fStar f x₁ v ω} ≤ 5 * δ / 8 := by
        have hprob_M := prob_exists_MTerm_gt_le M hw hw_cnt hdm hmom.directDiff_meas hlip
          hr2 hrv_gt hε_pos.le hu_M_pos hNF_sub hNF_net
        have hnet_M : (N_F.card : ℝ) *
            Real.exp (-u_M * ((T : ℝ) / (16 * ν ^ 2)) * nEff M w) ≤ δ / 4 := by
          rw [← hu_M_def]
          exact card_mul_exp_m_le_div (by norm_num) hδ_pos hν_pos hT_pos hnEff_pos
            (hL₀_def ▸ hcard_exp)
        have hrad_X := exp_rBarX_tail_le hσ hd_x hm hδ_pos hδ_le hr_x_ge
        have hMcard_le : (M.card : ℝ) ≤ ((T * m : ℕ) : ℝ) := Nat.cast_le.mpr
          ((Finset.card_le_univ M).trans_eq (by simp [Fintype.card_prod]))
        have hrad_V : (M.card : ℝ) *
            Real.exp (-(r_v - 2 * ν * Real.sqrt (d_y : ℝ)) ^ 2 / (128 * ν ^ 2)) ≤ δ / 4 :=
          (mul_le_mul_of_nonneg_right hMcard_le (Real.exp_pos _).le).trans
            (hrv_def ▸ exp_rBarV_tail_le hν_pos d_y (T * m) hδ_pos hδ_le)
        linarith only [hprob_M, hnet_M, hrad_X, hrad_V]
      refine one_sub_le_measureReal_of_compl_le ?_
      have hsub_bad : ({ω | weightedRecoveryError w g fStar (fParam (θHat ω)) x₁₀ μ ≤ Bnd})ᶜ ⊆
          {ω | ∃ f ∈ functionClass Θ fParam,
            2 * Bsq (functionClass Θ fParam) g fStar w r_x x₁₀ μ +
              (C + 1) * wAvg T w * K_G r_x * ε < QTerm M w g fStar f x₁₀ x₁ μ C ω} ∪
          {ω | ∃ f ∈ functionClass Θ fParam,
            wAvg T w * K_G r_x * ε * (1 + 4 * r_v) + u_M / 2 <
              MTerm M w g fStar f x₁ v ω} := fun ω hω ↦ by
        by_contra hnot
        have hω' : Bnd < weightedRecoveryError w g fStar (fParam (θHat ω)) x₁₀ μ := not_le.mp hω
        simp only [Set.mem_union, not_or, Set.mem_ofPred, not_exists, not_and, not_lt] at hnot
        obtain ⟨hQ_le, hM_le⟩ := hnot
        have hθ_mem : θHat ω ∈ Θ := ((isGlobalMinimizer_def _ _ _).mp (hmin ω)).1
        have hfHat_mem : fParam (θHat ω) ∈ functionClass Θ fParam :=
          (mem_functionClass).mpr ⟨θHat ω, hθ_mem, rfl⟩
        have hrec := replay_recovery_bound M w lam reg Θ fParam fStar g x₁₀ x₁ μ
          (fun t i ↦ trajMap g t (x₁ i ω)) v
          (fun t i ↦ fStar (trajMap g t (x₁ i ω)) + v t i ω)
          (hmin ω) hθStar hfStar (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) hw_cnt hC
        have hQ_hat := hQ_le (fParam (θHat ω)) hfHat_mem
        have hM_hat := mul_le_mul_of_nonneg_left (hM_le (fParam (θHat ω)) hfHat_mem) hC_pos.le
        have hreg_term := reg_diff_term_le hC_pos hlam_nn hlam_le (hreg_nn θStar hθStar)
          (hreg_nn (θHat ω) hθ_mem)
        have hcomb_D : (C + 1) * wAvg T w * K_G r_x * ε +
            C * (wAvg T w * K_G r_x * ε * (1 + 4 * r_v)) = D * K_G r_x := by
          rw [← hD_def, ← hε_def]
          field_simp [hwAvg_pos.ne', hT_pos.ne', hnEff_pos.ne']
        have hnoise_sum : C * (u_M / 2) + 8 * C * ν ^ 2 * reg θStar / ((T : ℝ) * nEff M w) =
            8 * C * ν ^ 2 *
              ((p : ℝ) * Real.log (1 + 2 * B * (T : ℝ) * (m : ℝ)) + reg θStar +
                Real.log (4 / δ)) /
              ((T : ℝ) * nEff M w) := by
          rw [← hu_M_def, ← hL₀_def]
          field_simp [hT_pos.ne', hnEff_pos.ne']
          ring
        have hCM_expand : C * (wAvg T w * K_G r_x * ε * (1 + 4 * r_v) + u_M / 2) =
            C * (wAvg T w * K_G r_x * ε * (1 + 4 * r_v)) + C * (u_M / 2) := by ring
        linarith only [hω', hBnd_def, hrec, hQ_hat, hM_hat, hreg_term, hcomb_D, hpoly_bound,
          hnoise_sum, hCM_expand]
      calc μ.real ({ω | weightedRecoveryError w g fStar (fParam (θHat ω)) x₁₀ μ ≤ Bnd})ᶜ
          ≤ μ.real ({ω | ∃ f ∈ functionClass Θ fParam,
              2 * Bsq (functionClass Θ fParam) g fStar w r_x x₁₀ μ +
                (C + 1) * wAvg T w * K_G r_x * ε < QTerm M w g fStar f x₁₀ x₁ μ C ω} ∪
              {ω | ∃ f ∈ functionClass Θ fParam,
                wAvg T w * K_G r_x * ε * (1 + 4 * r_v) + u_M / 2 <
                  MTerm M w g fStar f x₁ v ω}) := measureReal_mono hsub_bad
        _ ≤ μ.real {ω | ∃ f ∈ functionClass Θ fParam,
              2 * Bsq (functionClass Θ fParam) g fStar w r_x x₁₀ μ +
                (C + 1) * wAvg T w * K_G r_x * ε < QTerm M w g fStar f x₁₀ x₁ μ C ω} +
            μ.real {ω | ∃ f ∈ functionClass Θ fParam,
              wAvg T w * K_G r_x * ε * (1 + 4 * r_v) + u_M / 2 <
                MTerm M w g fStar f x₁ v ω} := measureReal_union_le _ _
        _ ≤ δ := by linarith only [hBad_Q_le, hBad_M_le]
  · have hall_eq : ∀ f ∈ functionClass Θ fParam, f = fStar := fun f hf ↦ by
      by_contra hne; exact htriv ⟨f, hf, hne⟩
    have hw_zero : weightedRecoveryError w g fStar fStar x₁₀ μ = 0 := by
      rw [weightedRecoveryError_def]; simp [directDiff_self]
    have huniv : {ω | weightedRecoveryError w g fStar (fParam (θHat ω)) x₁₀ μ ≤ Bnd} =
        Set.univ := by
      ext ω
      simp only [Set.mem_ofPred, Set.mem_univ, iff_true]
      have hθ : θHat ω ∈ Θ := ((isGlobalMinimizer_def _ _ _).mp (hmin ω)).1
      have hfeq : fParam (θHat ω) = fStar :=
        hall_eq _ ((mem_functionClass).mpr ⟨θHat ω, hθ, rfl⟩)
      rw [hfeq, hw_zero]
      exact hBnd_nn
    rw [huniv, probReal_univ]
    linarith only [hδ_pos]

/-- **Theorem 1** (`theorem:general`, `eq:stat_recovery`): finite-sample recovery guarantee for
weighted replay with arbitrary nonnegative weights `w` and data-independent regularization,
expressed directly in terms of `wRatioMax M w = max_{t : w_t > 0} (w_t / n_t)`. -/
theorem theorem_general {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω]
    {d_x d_y p T m : ℕ} (hT : 0 < T) (hm : 0 < m) (hd_x : 0 < d_x)
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    (M : Finset (Fin T × Fin m)) {w : Fin T → ℝ} (hw : ∀ t, 0 ≤ w t) (hn_pos : 0 < nMin M)
    {Θ : Set (EuclideanSpace ℝ (Fin p))}
    {fParam : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin d_x) → EuclideanSpace ℝ (Fin d_y)}
    {fStar : EuclideanSpace ℝ (Fin d_x) → EuclideanSpace ℝ (Fin d_y)}
    {θStar : EuclideanSpace ℝ (Fin p)} (hθStar : θStar ∈ Θ) (hfStar : fParam θStar = fStar)
    {g : ∀ t : Fin T, (Fin t.1 → EuclideanSpace ℝ (Fin d_x)) → EuclideanSpace ℝ (Fin d_x)}
    {normF : (EuclideanSpace ℝ (Fin d_x) → EuclideanSpace ℝ (Fin d_y)) → ℝ}
    {L_F L_G σ ν α k_G δ lam : ℝ} {K_G : ℝ → ℝ}
    {reg : EuclideanSpace ℝ (Fin p) → ℝ}
    {x₁ : Fin m → Ω → EuclideanSpace ℝ (Fin d_x)}
    {v : Fin T → Fin m → Ω → EuclideanSpace ℝ (Fin d_y)}
    (hσ : 0 < σ) (hα : 0 < α) (hk_G : 0 < k_G)
    (hδ_pos : 0 < δ) (hδ_le : δ ≤ 1)
    (hdm : IsDataModel μ g x₁ v σ ν)
    (hΘ : IsRealizableBoundedParam Θ fParam fStar)
    (hmom : HasFiniteDirectMoments μ (functionClass Θ fParam) fStar g (x₁ ⟨0, hm⟩))
    (hb_kappa : BddAbove (kurtosisRatioSet μ (functionClass Θ fParam) fStar g (x₁ ⟨0, hm⟩) w))
    (hlip : IsDirectDiffLipschitz Θ fParam fStar g normF L_F L_G K_G)
    (hKG_growth : ∀ r, rBarX σ d_x m δ ≤ r → K_G r ≤ k_G * r ^ α)
    (hlam_nn : 0 ≤ lam) (hlam_le : lam ≤ 4 * ν ^ 2 * (wRatioMax M w / (T : ℝ)))
    (hreg_nn : ∀ θ ∈ Θ, 0 ≤ reg θ)
    (hn_sample :
      8 * kappaVal μ (functionClass Θ fParam) fStar g (x₁ ⟨0, hm⟩) w ^ 2 *
        ((p : ℝ) * Real.log (1 + 2 * (L_F * Metric.diam Θ) * (T : ℝ) * (m : ℝ)) +
          Real.log (4 / δ)) ≤
      (nMin M : ℝ))
    {θHat : Ω → EuclideanSpace ℝ (Fin p)}
    (hmin : ∀ ω, IsGlobalMinimizer
      (weightedReplayObj M w lam reg fParam
        (fun t i ↦ trajMap g t (x₁ i ω))
        (fun t i ↦ fStar (trajMap g t (x₁ i ω)) + v t i ω)) Θ (θHat ω)) :
    let x₁₀ := x₁ ⟨0, hm⟩
    let M₂ := M2Val μ (functionClass Θ fParam) fStar g x₁₀ w
    1 - δ ≤ μ.real {ω | weightedRecoveryError w g fStar (fParam (θHat ω)) x₁₀ μ ≤
      ((16 * ν ^ 2 *
          ((p : ℝ) * Real.log (1 + 2 * (L_F * Metric.diam Θ) * (T : ℝ) * (m : ℝ)) +
            reg θStar + Real.log (4 / δ)) +
        scaleInvPolySigma T m d_x d_y 2 δ σ ν L_G α k_G M₂) / (T : ℝ)) *
      wRatioMax M w} := by
  dsimp only
  by_cases hw_pos : (posWeightTasks w).Nonempty
  · have hw_cnt : ∀ t, 0 < w t → 0 < taskSampleCount M t :=
      fun t _ ↦ lt_of_lt_of_le hn_pos (nMin_le M t)
    have hw_ratio : wRatioMax M w = (nEff M w)⁻¹ := wRatioMax_eq_inv_nEff hw hw_pos hw_cnt
    have hlam_le' : lam ≤ 4 * ν ^ 2 / ((T : ℝ) * nEff M w) := by
      refine hlam_le.trans_eq ?_
      rw [hw_ratio]; ring
    have hn_sample' :
        2 * kappaVal μ (functionClass Θ fParam) fStar g (x₁ ⟨0, hm⟩) w ^ 2 * (2 : ℝ) ^ 2 /
          ((2 : ℝ) - 1) ^ 2 *
          (Real.log (4 / δ) +
            (p : ℝ) * Real.log (1 + 2 * (L_F * Metric.diam Θ) * (T : ℝ) * (m : ℝ))) ≤
        (nMin M : ℝ) := by
      linarith only [hn_sample]
    have hcor := corollary_three_rate hT hm hd_x M hw hw_pos hn_pos hθStar hfStar
      hσ hα hk_G (by norm_num : (1 : ℝ) < 2) hδ_pos hδ_le hdm hΘ hmom hb_kappa hlip hKG_growth
      hlam_nn hlam_le' hreg_nn hn_sample' hmin
    dsimp only at hcor
    obtain ⟨M₂, hM₂_def⟩ : ∃ v,
        M2Val μ (functionClass Θ fParam) fStar g (x₁ ⟨0, hm⟩) w = v := ⟨_, rfl⟩
    rw [hM₂_def] at hcor ⊢
    have hrhs_eq :
        8 * (2 : ℝ) * ν ^ 2 *
            ((p : ℝ) * Real.log (1 + 2 * (L_F * Metric.diam Θ) * (T : ℝ) * (m : ℝ)) +
              reg θStar + Real.log (4 / δ)) /
            ((T : ℝ) * nEff M w) +
          scaleInvPolySigma T m d_x d_y 2 δ σ ν L_G α k_G M₂ / ((T : ℝ) * nEff M w) =
        ((16 * ν ^ 2 *
            ((p : ℝ) * Real.log (1 + 2 * (L_F * Metric.diam Θ) * (T : ℝ) * (m : ℝ)) +
              reg θStar + Real.log (4 / δ)) +
          scaleInvPolySigma T m d_x d_y 2 δ σ ν L_G α k_G M₂) / (T : ℝ)) *
        wRatioMax M w := by
      rw [hw_ratio]; ring
    rwa [hrhs_eq] at hcor
  · obtain ⟨M₂, hM₂_def⟩ : ∃ v,
        M2Val μ (functionClass Θ fParam) fStar g (x₁ ⟨0, hm⟩) w = v := ⟨_, rfl⟩
    rw [hM₂_def]
    have hw0 : ∀ t, w t = 0 := fun t ↦ le_antisymm
      (not_lt.mp fun hlt ↦ hw_pos ⟨t, (mem_posWeightTasks w t).mpr hlt⟩) (hw t)
    have hrat0 : wRatioMax M w = 0 := by
      rw [wRatioMax_def]
      simp only [hT, ↓reduceDIte, hw0, zero_div]
      exact Finset.sup'_const _ 0
    have hw_zero : ∀ f, weightedRecoveryError w g fStar f (x₁ ⟨0, hm⟩) μ = 0 := fun f ↦ by
      simp [weightedRecoveryError_def, hw0]
    have huniv : {ω | weightedRecoveryError w g fStar (fParam (θHat ω)) (x₁ ⟨0, hm⟩) μ ≤
        ((16 * ν ^ 2 *
            ((p : ℝ) * Real.log (1 + 2 * (L_F * Metric.diam Θ) * (T : ℝ) * (m : ℝ)) +
              reg θStar + Real.log (4 / δ)) +
          scaleInvPolySigma T m d_x d_y 2 δ σ ν L_G α k_G M₂) / (T : ℝ)) *
        wRatioMax M w} = Set.univ := by
      ext ω
      simp only [Set.mem_ofPred, Set.mem_univ, hw_zero, hrat0, mul_zero, le_rfl]
    rw [huniv, probReal_univ]
    linarith only [hδ_pos]

/-! ## Weight-Choice Specializations in Section 3.2 (`subsection:guarantee1`) -/

/-- Single-task indicator weight placing unit weight on `t₀` and `0` on all other tasks. -/
@[expose]
noncomputable def singleTaskWeight {T : ℕ} (t₀ : Fin T) : Fin T → ℝ :=
  fun t ↦ if t = t₀ then 1 else 0

lemma nEff_singleTaskWeight {T m : ℕ} (M : Finset (Fin T × Fin m)) (t₀ : Fin T) :
    nEff M (singleTaskWeight t₀) = (taskSampleCount M t₀ : ℝ) := by
  have hpos_eq : posWeightTasks (singleTaskWeight t₀) = {t₀} := by
    ext t
    simp only [mem_posWeightTasks, singleTaskWeight, Finset.mem_singleton]
    split_ifs with h <;> simp [h]
  simp [nEff_def, hpos_eq, singleTaskWeight]

lemma wRatioMax_singleTaskWeight {T m : ℕ} (M : Finset (Fin T × Fin m)) (t₀ : Fin T) :
    wRatioMax M (singleTaskWeight t₀) = 1 / (taskSampleCount M t₀ : ℝ) := by
  have hT : 0 < T := lt_of_le_of_lt (Nat.zero_le t₀.1) t₀.2
  apply le_antisymm
  · simp only [wRatioMax_def, hT, ↓reduceDIte]
    refine Finset.sup'_le _ _ fun t _ ↦ ?_
    by_cases ht : t = t₀
    · subst ht; simp [singleTaskWeight]
    · simp only [singleTaskWeight, ht, ↓reduceIte, zero_div]
      positivity
  · simpa [singleTaskWeight] using le_wRatioMax M (singleTaskWeight t₀) t₀

lemma weightedRecoveryError_singleTaskWeight {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {d_x d_y T : ℕ} (t₀ : Fin T)
    (g : ∀ t : Fin T, (Fin t.1 → EuclideanSpace ℝ (Fin d_x)) → EuclideanSpace ℝ (Fin d_x))
    (fStar f : EuclideanSpace ℝ (Fin d_x) → EuclideanSpace ℝ (Fin d_y))
    (x₁₀ : Ω → EuclideanSpace ℝ (Fin d_x)) :
    weightedRecoveryError (singleTaskWeight t₀) g fStar f x₁₀ μ =
      (1 / (T : ℝ)) * ∫ ω, ‖directDiff f fStar g t₀ (x₁₀ ω)‖ ^ 2 ∂μ := by
  rw [weightedRecoveryError_def]
  congr 1
  simp [singleTaskWeight]

lemma nEff_uniformWeight {T m : ℕ} (hT : 0 < T) (M : Finset (Fin T × Fin m))
    {c : ℝ} (hc : 0 < c) :
    nEff M (fun _ ↦ c) = (nMin M : ℝ) / c := by
  have hpos_eq : posWeightTasks (fun _ : Fin T ↦ c) = Finset.univ := by
    ext t; simp [mem_posWeightTasks, hc]
  have hne : (Finset.univ : Finset (Fin T)).Nonempty := ⟨⟨0, hT⟩, Finset.mem_univ _⟩
  simp only [nEff_def, hpos_eq, hne, ↓reduceDIte, nMin_def, hT]
  refine le_antisymm ?_ ?_
  · rw [le_div_iff₀ hc]
    have hmin_le : ∀ t : Fin T,
        (Finset.univ.inf' hne fun s ↦ (taskSampleCount M s : ℝ) / c) * c ≤
          (taskSampleCount M t : ℝ) := fun t ↦ by
      have h1 := Finset.inf'_le (fun s ↦ (taskSampleCount M s : ℝ) / c) (Finset.mem_univ t)
      exact (le_div_iff₀ hc).mp h1
    obtain ⟨t_min, _, ht_eq⟩ := Finset.exists_mem_eq_inf' hne (taskSampleCount M)
    rw [ht_eq]
    exact hmin_le t_min
  · refine Finset.le_inf' hne _ fun t _ ↦ div_le_div_of_nonneg_right ?_ hc.le
    exact Nat.cast_le.mpr (Finset.inf'_le (taskSampleCount M) (Finset.mem_univ t))

lemma wRatioMax_uniformWeight_one {T m : ℕ} (hT : 0 < T) (M : Finset (Fin T × Fin m))
    (hn : 0 < nMin M) :
    wRatioMax M (fun _ ↦ (1 : ℝ)) / (T : ℝ) = 1 / ((T : ℝ) * (nMin M : ℝ)) := by
  have hne : (posWeightTasks (fun _ : Fin T ↦ (1 : ℝ))).Nonempty :=
    ⟨⟨0, hT⟩, (mem_posWeightTasks _ _).mpr zero_lt_one⟩
  have hw_cnt : ∀ t, 0 < (1 : ℝ) → 0 < taskSampleCount M t :=
    fun t _ ↦ lt_of_lt_of_le hn (nMin_le M t)
  rw [wRatioMax_eq_inv_nEff (fun _ ↦ zero_le_one) hne hw_cnt,
    nEff_uniformWeight hT M zero_lt_one, div_one]
  ring

/-- Sample-proportional weights `w_t = T * n_t / (∑_s n_s)` (`subsection:guarantee1`), achieving
total-sample complexity `1 / (∑_s n_s)`. -/
@[expose]
noncomputable def samplePropWeight {T m : ℕ} (M : Finset (Fin T × Fin m)) : Fin T → ℝ :=
  fun t ↦ (T : ℝ) * (taskSampleCount M t : ℝ) / (∑ s : Fin T, (taskSampleCount M s : ℝ))

lemma wAvg_samplePropWeight {T m : ℕ} (hT : 0 < T) (M : Finset (Fin T × Fin m))
    (hsum : 0 < ∑ s : Fin T, taskSampleCount M s) :
    wAvg T (samplePropWeight M) = 1 := by
  have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT
  have hsum_pos : (0 : ℝ) < ∑ s : Fin T, (taskSampleCount M s : ℝ) := by
    rw [← Nat.cast_sum]; exact Nat.cast_pos.mpr hsum
  rw [wAvg_def]
  dsimp [samplePropWeight]
  simp_rw [mul_div_assoc]
  rw [← Finset.mul_sum, ← Finset.sum_div, div_self hsum_pos.ne', mul_one,
    div_self hT_pos.ne']

lemma nEff_samplePropWeight {T m : ℕ} (hT : 0 < T) (M : Finset (Fin T × Fin m))
    (hsum : 0 < ∑ s : Fin T, taskSampleCount M s) :
    nEff M (samplePropWeight M) = (∑ s : Fin T, (taskSampleCount M s : ℝ)) / (T : ℝ) := by
  have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT
  have hsum_pos : (0 : ℝ) < ∑ s : Fin T, (taskSampleCount M s : ℝ) := by
    rw [← Nat.cast_sum]; exact Nat.cast_pos.mpr hsum
  obtain ⟨t₀, _, ht₀_pos⟩ := Finset.sum_pos_iff.mp hsum
  have hwt₀ : 0 < samplePropWeight M t₀ :=
    div_pos (mul_pos hT_pos (Nat.cast_pos.mpr ht₀_pos)) hsum_pos
  have hne : (posWeightTasks (samplePropWeight M)).Nonempty :=
    ⟨t₀, (mem_posWeightTasks _ _).mpr hwt₀⟩
  simp only [nEff_def, hne, ↓reduceDIte]
  have hconst : ∀ t ∈ posWeightTasks (samplePropWeight M),
      (taskSampleCount M t : ℝ) / samplePropWeight M t =
        (∑ s : Fin T, (taskSampleCount M s : ℝ)) / (T : ℝ) := fun t ht ↦ by
    have hwt : 0 < samplePropWeight M t := (mem_posWeightTasks _ _).mp ht
    have hnt_pos : (0 : ℝ) < (taskSampleCount M t : ℝ) := by
      by_contra hle
      have hnt0 : (taskSampleCount M t : ℝ) = 0 :=
        le_antisymm (not_lt.mp hle) (Nat.cast_nonneg _)
      dsimp [samplePropWeight] at hwt
      rw [hnt0, mul_zero, zero_div] at hwt
      exact lt_irrefl 0 hwt
    dsimp [samplePropWeight]
    field_simp [hT_pos.ne', hsum_pos.ne', hnt_pos.ne']
  refine le_antisymm ?_ (Finset.le_inf' hne _ fun t ht ↦ (hconst t ht).ge)
  exact (Finset.inf'_le _ ((mem_posWeightTasks _ _).mpr hwt₀)).trans_eq
    (hconst t₀ ((mem_posWeightTasks _ _).mpr hwt₀))

lemma wRatioMax_samplePropWeight {T m : ℕ} (hT : 0 < T) (M : Finset (Fin T × Fin m))
    (hsum : 0 < ∑ s : Fin T, taskSampleCount M s) :
    wRatioMax M (samplePropWeight M) / (T : ℝ) =
      1 / (∑ s : Fin T, (taskSampleCount M s : ℝ)) := by
  have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT
  have hsum_pos : (0 : ℝ) < ∑ s : Fin T, (taskSampleCount M s : ℝ) := by
    rw [← Nat.cast_sum]; exact Nat.cast_pos.mpr hsum
  obtain ⟨t₀, _, ht₀_pos⟩ := Finset.sum_pos_iff.mp hsum
  have hwt₀ : 0 < samplePropWeight M t₀ :=
    div_pos (mul_pos hT_pos (Nat.cast_pos.mpr ht₀_pos)) hsum_pos
  have hne : (posWeightTasks (samplePropWeight M)).Nonempty :=
    ⟨t₀, (mem_posWeightTasks _ _).mpr hwt₀⟩
  have hw_nn : ∀ t, 0 ≤ samplePropWeight M t := fun t ↦
    div_nonneg (mul_nonneg hT_pos.le (Nat.cast_nonneg _)) hsum_pos.le
  have hw_cnt : ∀ t, 0 < samplePropWeight M t → 0 < taskSampleCount M t := fun t hwt ↦ by
    by_contra hle
    have hnt0 : taskSampleCount M t = 0 := Nat.eq_zero_of_not_pos hle
    dsimp [samplePropWeight] at hwt
    rw [hnt0] at hwt; norm_num at hwt
  rw [wRatioMax_eq_inv_nEff hw_nn hne hw_cnt, nEff_samplePropWeight hT M hsum]
  field_simp [hT_pos.ne', hsum_pos.ne']

end ScaleInvariantGeneral

end Papers.arxiv_2604_17578
