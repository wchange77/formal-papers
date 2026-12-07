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

public import Papers.arxiv_2604_17578.TheoremGeneralRate

import Papers.arxiv_2604_17578.BasicLemmas
import Papers.arxiv_2604_17578.HighDimStats
import Papers.arxiv_2604_17578.ConcentrationBounds
import Papers.arxiv_2604_17578.NoiseConcentration

/-!
# Recovery Guarantee 3: Data-Dependent Weights and Constrained Optimization

Formalizes `theorem:dependent-weights` (`subsection:guarantee3-weights`,
`eq:general-cl-dependent-weight`, `eq:stat_recovery-dependent-weights`) from `CL_AISTATS_2026.tex`
(`arXiv:2604.17578v1`), proving both:

- `theorem_dependent_weights_full`: general non-asymptotic guarantee for arbitrary random
  data-dependent weights `wTilde : Ω → Fin T → ℝ` taking values in `[1, W]` (`1 ≤ W`), without any
  measurability hypothesis on `wTilde` or `θHat`.
- `theorem_dependent_weights`: headline guarantee (`theorem:dependent-weights`) under
  `W ≤ 1 + 1 / (T * n_t)` for all `t ∈ [T]` (`W ≤ 1 + 1 / (T * nMin M)`), achieving the optimal
  `1 / (T * nMin M)` rate across tasks.
-/

public section

open MeasureTheory ProbabilityTheory Real Set Filter
open scoped Topology NNReal ENNReal BigOperators InnerProductSpace

namespace Papers.arxiv_2604_17578

section DataDependentWeights

/-- `\poly(σ)` numerator for data-dependent weights (accounting for the `2 * C` factor in front of
`MTerm` from Young's inequality in `dependentWeights_recovery_bound`). -/
@[expose]
noncomputable def depWeightsPolySigma (T m d_x d_y : ℕ) (C δ σ ν L_G α k_G M₂ : ℝ) : ℝ :=
  let r_v : ℝ := rBarV ν d_y (T * m) (δ / 2)
  let D_unit : ℝ := (C + 1) + 2 * C * (1 + 4 * r_v)
  let γ : ℝ := (d_x : ℝ) / (256 * σ ^ 2)
  let β_up : ℝ := bsqUnitCoeff d_x L_G σ M₂ * ((T : ℝ) * (m : ℝ)) /
    ((2 : ℝ) ^ α * k_G * (C + 1))
  (2 : ℝ) ^ α * k_G * D_unit *
    (rBarX σ d_x m δ ^ α + (16 : ℝ) ^ α * σ ^ α / (d_x : ℝ) ^ (α / 2) +
      (max (256 * σ ^ 2 / (d_x : ℝ) * Real.log (β_up * γ ^ (α / 2))) 0) ^ (α / 2))

lemma depWeightsPolySigma_nonneg (T m d_x d_y : ℕ) (δ L_G α M₂ : ℝ) {C σ ν k_G : ℝ}
    (hC : 1 < C) (hσ : 0 ≤ σ) (hν : 0 ≤ ν) (hk_G : 0 ≤ k_G) :
    0 ≤ depWeightsPolySigma T m d_x d_y C δ σ ν L_G α k_G M₂ := by
  dsimp [depWeightsPolySigma]
  have hrv_nn : 0 ≤ rBarV ν d_y (T * m) (δ / 2) := rBarV_nonneg hν d_y (T * m) (δ / 2)
  have hrbar_nn : 0 ≤ rBarX σ d_x m δ := rBarX_nonneg hσ d_x m δ
  refine mul_nonneg (mul_nonneg (mul_nonneg (Real.rpow_nonneg (by norm_num) α) hk_G)
    (by nlinarith)) (add_nonneg (add_nonneg (Real.rpow_nonneg hrbar_nn α) ?_)
    (Real.rpow_nonneg (le_max_right _ _) _))
  exact div_nonneg (mul_nonneg (Real.rpow_nonneg (by norm_num) α) (Real.rpow_nonneg hσ α))
    (Real.rpow_nonneg (Nat.cast_nonneg d_x) _)

/-- Pure-real bound reducing `D * K_G r_x + 2 * Bsq` to `depWeightsPolySigma / (T * n_min)`. -/
lemma depWeightsPolySigma_step_le {T m d_x d_y : ℕ} (hd_x : 0 < d_x)
    {C δ σ ν L_G α k_G M₂ n_min K_Grx Bsq_val r_x : ℝ}
    (hT_pos : 0 < (T : ℝ)) (hm_pos : 0 < (m : ℝ)) (hnMin_pos : 0 < n_min)
    (hnMin_le_m : n_min ≤ (m : ℝ))
    (hC : 1 < C) (hσ : 0 < σ) (hν_nn : 0 ≤ ν) (hL_G : 0 < L_G) (hα : 0 < α) (hk_G : 0 < k_G)
    (hbsq_le : 2 * Bsq_val ≤
      bsqUnitCoeff d_x L_G σ M₂ * Real.exp (-(d_x : ℝ) * (r_x - 2 * σ) ^ 2 / (256 * σ ^ 2)))
    (hr_opt :
      let D := ((C + 1) + 2 * C * (1 + 4 * rBarV ν d_y (T * m) (δ / 2))) / ((T : ℝ) * n_min)
      let τ := bsqUnitCoeff d_x L_G σ M₂
      let γ := (d_x : ℝ) / (256 * σ ^ 2)
      let β_opt := τ / ((2 : ℝ) ^ α * k_G * D)
      D * K_Grx + τ * Real.exp (-γ * (r_x - 2 * σ) ^ 2) ≤
        (2 : ℝ) ^ α * k_G * D *
          (rBarX σ d_x m δ ^ α + (16 : ℝ) ^ α * σ ^ α / (d_x : ℝ) ^ (α / 2) +
            (max (256 * σ ^ 2 / (d_x : ℝ) * Real.log (β_opt * γ ^ (α / 2))) 0) ^ (α / 2))) :
    (((C + 1) + 2 * C * (1 + 4 * rBarV ν d_y (T * m) (δ / 2))) / ((T : ℝ) * n_min)) * K_Grx +
      2 * Bsq_val ≤
      depWeightsPolySigma T m d_x d_y C δ σ ν L_G α k_G M₂ / ((T : ℝ) * n_min) := by
  have hC_pos : 0 < C := by linarith only [hC]
  have hrv_nn : 0 ≤ rBarV ν d_y (T * m) (δ / 2) := rBarV_nonneg hν_nn d_y (T * m) (δ / 2)
  obtain ⟨D_unit, hD_unit_def⟩ :
      ∃ v, (C + 1) + 2 * C * (1 + 4 * rBarV ν d_y (T * m) (δ / 2)) = v := ⟨_, rfl⟩
  have hD_unit_pos : 0 < D_unit := hD_unit_def ▸ by nlinarith only [hC_pos, hrv_nn]
  have hD_pos : 0 < D_unit / ((T : ℝ) * n_min) := div_pos hD_unit_pos (mul_pos hT_pos hnMin_pos)
  have hunit_pos : 0 < bsqUnitCoeff d_x L_G σ M₂ := bsqUnitCoeff_pos hd_x hL_G hσ
  have hγ_pos : 0 < (d_x : ℝ) / (256 * σ ^ 2) :=
    div_pos (Nat.cast_pos.mpr hd_x) (mul_pos (by norm_num) (sq_pos_of_pos hσ))
  have h2α_pos : 0 < (2 : ℝ) ^ α := Real.rpow_pos_of_pos (by norm_num) α
  have hγ_rpow_pos : 0 < ((d_x : ℝ) / (256 * σ ^ 2)) ^ (α / 2) := Real.rpow_pos_of_pos hγ_pos _
  dsimp only at hr_opt
  rw [hD_unit_def] at hr_opt ⊢
  have hβ_le : bsqUnitCoeff d_x L_G σ M₂ /
        ((2 : ℝ) ^ α * k_G * (D_unit / ((T : ℝ) * n_min))) ≤
      bsqUnitCoeff d_x L_G σ M₂ * ((T : ℝ) * (m : ℝ)) / ((2 : ℝ) ^ α * k_G * (C + 1)) := by
    have hrew : bsqUnitCoeff d_x L_G σ M₂ /
          ((2 : ℝ) ^ α * k_G * (D_unit / ((T : ℝ) * n_min))) =
        bsqUnitCoeff d_x L_G σ M₂ * ((T : ℝ) * n_min) / ((2 : ℝ) ^ α * k_G * D_unit) := by
      field_simp [h2α_pos.ne', hk_G.ne', hD_unit_pos.ne', hT_pos.ne', hnMin_pos.ne']
    rw [hrew]
    have hnum_le : bsqUnitCoeff d_x L_G σ M₂ * ((T : ℝ) * n_min) ≤
        bsqUnitCoeff d_x L_G σ M₂ * ((T : ℝ) * (m : ℝ)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hnMin_le_m hT_pos.le) hunit_pos.le
    have hden_ge : (2 : ℝ) ^ α * k_G * (C + 1) ≤ (2 : ℝ) ^ α * k_G * D_unit :=
      mul_le_mul_of_nonneg_left (by rw [← hD_unit_def]; nlinarith only [hC_pos, hrv_nn])
        (mul_pos h2α_pos hk_G).le
    exact (div_le_div_of_nonneg_right hnum_le
      (mul_pos (mul_pos h2α_pos hk_G) hD_unit_pos).le).trans
      (div_le_div_of_nonneg_left
        (mul_nonneg hunit_pos.le (mul_nonneg hT_pos.le hm_pos.le))
        (mul_pos (mul_pos h2α_pos hk_G) (by linarith only [hC_pos])) hden_ge)
  have hlog_le := Real.log_le_log
    (mul_pos (div_pos hunit_pos (mul_pos (mul_pos h2α_pos hk_G) hD_pos)) hγ_rpow_pos)
    (mul_le_mul_of_nonneg_right hβ_le hγ_rpow_pos.le)
  have hmax_rpow_le :
      (max (256 * σ ^ 2 / (d_x : ℝ) *
        Real.log ((bsqUnitCoeff d_x L_G σ M₂ /
          ((2 : ℝ) ^ α * k_G * (D_unit / ((T : ℝ) * n_min)))) *
          ((d_x : ℝ) / (256 * σ ^ 2)) ^ (α / 2))) 0) ^ (α / 2) ≤
      (max (256 * σ ^ 2 / (d_x : ℝ) *
        Real.log ((bsqUnitCoeff d_x L_G σ M₂ * ((T : ℝ) * (m : ℝ)) /
          ((2 : ℝ) ^ α * k_G * (C + 1))) *
          ((d_x : ℝ) / (256 * σ ^ 2)) ^ (α / 2))) 0) ^ (α / 2) :=
    Real.rpow_le_rpow (le_max_right _ _)
      (max_le_max_right 0 (mul_le_mul_of_nonneg_left hlog_le
        (div_nonneg (mul_nonneg (by norm_num) (sq_nonneg σ)) (Nat.cast_nonneg d_x))))
      (half_pos hα).le
  have hstep1 : (D_unit / ((T : ℝ) * n_min)) * K_Grx + 2 * Bsq_val ≤
      (2 : ℝ) ^ α * k_G * (D_unit / ((T : ℝ) * n_min)) *
        (rBarX σ d_x m δ ^ α + (16 : ℝ) ^ α * σ ^ α / (d_x : ℝ) ^ (α / 2) +
          (max (256 * σ ^ 2 / (d_x : ℝ) *
            Real.log ((bsqUnitCoeff d_x L_G σ M₂ /
              ((2 : ℝ) ^ α * k_G * (D_unit / ((T : ℝ) * n_min)))) *
              ((d_x : ℝ) / (256 * σ ^ 2)) ^ (α / 2))) 0) ^ (α / 2)) := by
    refine (add_le_add le_rfl hbsq_le).trans ?_
    rw [show -(d_x : ℝ) * (r_x - 2 * σ) ^ 2 / (256 * σ ^ 2) =
      -((d_x : ℝ) / (256 * σ ^ 2)) * (r_x - 2 * σ) ^ 2 by ring]
    exact hr_opt
  refine hstep1.trans ?_
  calc (2 : ℝ) ^ α * k_G * (D_unit / ((T : ℝ) * n_min)) *
        (rBarX σ d_x m δ ^ α + (16 : ℝ) ^ α * σ ^ α / (d_x : ℝ) ^ (α / 2) +
          (max (256 * σ ^ 2 / (d_x : ℝ) *
            Real.log ((bsqUnitCoeff d_x L_G σ M₂ /
              ((2 : ℝ) ^ α * k_G * (D_unit / ((T : ℝ) * n_min)))) *
              ((d_x : ℝ) / (256 * σ ^ 2)) ^ (α / 2))) 0) ^ (α / 2))
      ≤ (2 : ℝ) ^ α * k_G * (D_unit / ((T : ℝ) * n_min)) *
          (rBarX σ d_x m δ ^ α + (16 : ℝ) ^ α * σ ^ α / (d_x : ℝ) ^ (α / 2) +
            (max (256 * σ ^ 2 / (d_x : ℝ) *
              Real.log ((bsqUnitCoeff d_x L_G σ M₂ * ((T : ℝ) * (m : ℝ)) /
                ((2 : ℝ) ^ α * k_G * (C + 1))) *
                ((d_x : ℝ) / (256 * σ ^ 2)) ^ (α / 2))) 0) ^ (α / 2)) :=
        mul_le_mul_of_nonneg_left (add_le_add le_rfl hmax_rpow_le)
          (mul_pos (mul_pos h2α_pos hk_G) hD_pos).le
    _ = depWeightsPolySigma T m d_x d_y C δ σ ν L_G α k_G M₂ / ((T : ℝ) * n_min) := by
        rw [depWeightsPolySigma, hD_unit_def]; ring

/-- Full non-asymptotic recovery guarantee for arbitrary random data-dependent weights
`wTilde ω t ∈ [1, W]` in `eq:general-cl-dependent-weight`. -/
theorem theorem_dependent_weights_full {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω]
    {d_x d_y p T m : ℕ} (hT : 0 < T) (hm : 0 < m) (hd_x : 0 < d_x)
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    (M : Finset (Fin T × Fin m)) (hn_pos : 0 < nMin M)
    {wTilde : Ω → Fin T → ℝ} {W : ℝ}
    (hw_range : ∀ ω t, 1 ≤ wTilde ω t ∧ wTilde ω t ≤ W)
    {Θ : Set (EuclideanSpace ℝ (Fin p))}
    {fParam : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin d_x) → EuclideanSpace ℝ (Fin d_y)}
    {fStar : EuclideanSpace ℝ (Fin d_x) → EuclideanSpace ℝ (Fin d_y)}
    {g : ∀ t : Fin T, (Fin t.1 → EuclideanSpace ℝ (Fin d_x)) → EuclideanSpace ℝ (Fin d_x)}
    {normF : (EuclideanSpace ℝ (Fin d_x) → EuclideanSpace ℝ (Fin d_y)) → ℝ}
    {L_F L_G σ ν α k_G C δ : ℝ} {K_G : ℝ → ℝ}
    {reg : EuclideanSpace ℝ (Fin p) → ℝ}
    {x₁ : Fin m → Ω → EuclideanSpace ℝ (Fin d_x)}
    {v : Fin T → Fin m → Ω → EuclideanSpace ℝ (Fin d_y)}
    (hσ : 0 < σ) (hα : 0 < α) (hk_G : 0 < k_G) (hC : 1 < C)
    (hδ_pos : 0 < δ) (hδ_le : δ ≤ 1)
    (hdm : IsDataModel μ g x₁ v σ ν)
    (hΘ : IsRealizableBoundedParam Θ fParam fStar)
    (hmom : HasFiniteDirectMoments μ (functionClass Θ fParam) fStar g (x₁ ⟨0, hm⟩))
    (hb_kappa : BddAbove
      (kurtosisRatioSet μ (functionClass Θ fParam) fStar g (x₁ ⟨0, hm⟩) (fun _ ↦ 1)))
    (hlip : IsDirectDiffLipschitz Θ fParam fStar g normF L_F L_G K_G)
    (hKG_growth : ∀ r, rBarX σ d_x m δ ≤ r → K_G r ≤ k_G * r ^ α)
    (hn_sample :
      2 * kappaVal μ (functionClass Θ fParam) fStar g (x₁ ⟨0, hm⟩) (fun _ ↦ 1) ^ 2 *
        C ^ 2 / (C - 1) ^ 2 *
        (Real.log (4 / δ) +
          (p : ℝ) * Real.log (1 + 2 * (L_F * Metric.diam Θ) * (T : ℝ) * (m : ℝ))) ≤
      (nMin M : ℝ))
    {θHat : Ω → EuclideanSpace ℝ (Fin p)}
    (hmin : ∀ ω, IsGlobalMinimizer
      (weightedReplayObj M (wTilde ω) 0 reg fParam
        (fun t i ↦ trajMap g t (x₁ i ω))
        (fun t i ↦ fStar (trajMap g t (x₁ i ω)) + v t i ω)) Θ (θHat ω)) :
    let x₁₀ := x₁ ⟨0, hm⟩
    let M₂ := M2Val μ (functionClass Θ fParam) fStar g x₁₀ (fun _ ↦ 1)
    let r_v := rBarV ν d_y (T * m) (δ / 2)
    1 - δ ≤ μ.real {ω | weightedRecoveryError (fun _ ↦ 1) g fStar (fParam (θHat ω)) x₁₀ μ ≤
      16 * C * ν ^ 2 *
          ((p : ℝ) * Real.log (1 + 2 * (L_F * Metric.diam Θ) * (T : ℝ) * (m : ℝ)) +
            Real.log (8 / δ)) /
          ((T : ℝ) * (nMin M : ℝ)) +
        depWeightsPolySigma T m d_x d_y C δ σ ν L_G α k_G M₂ / ((T : ℝ) * (nMin M : ℝ)) +
        16 * C * (W - 1) ^ 2 * r_v ^ 2} := by
  dsimp only
  obtain ⟨θStar, hθStar, hfStar⟩ := hΘ.realizable
  obtain ⟨x₁₀, hx₁₀_def⟩ : ∃ z, x₁ ⟨0, hm⟩ = z := ⟨_, rfl⟩
  rw [hx₁₀_def] at hmom hb_kappa hn_sample ⊢
  obtain ⟨M₂, hM₂_def⟩ :
      ∃ v, M2Val μ (functionClass Θ fParam) fStar g x₁₀ (fun _ ↦ 1) = v := ⟨_, rfl⟩
  rw [hM₂_def]
  obtain ⟨r_v, hrv_def⟩ : ∃ v, rBarV ν d_y (T * m) (δ / 2) = v := ⟨_, rfl⟩
  rw [hrv_def]
  have hw1_nn : ∀ _ : Fin T, (0 : ℝ) ≤ 1 := fun _ ↦ zero_le_one
  have hcnt : ∀ t, 0 < taskSampleCount M t := fun t ↦ lt_of_lt_of_le hn_pos (nMin_le M t)
  have hC_pos : 0 < C := by linarith only [hC]
  have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hnMin_pos : (0 : ℝ) < (nMin M : ℝ) := Nat.cast_pos.mpr hn_pos
  have hnEff_eq : nEff M (fun _ ↦ 1) = (nMin M : ℝ) := by
    rw [nEff_uniformWeight hT M zero_lt_one, div_one]
  have hwAvg_eq : wAvg T (fun _ ↦ 1) = 1 := by
    rw [wAvg_def]; simp [div_self hT_pos.ne']
  have hnMin_le_m : (nMin M : ℝ) ≤ (m : ℝ) := by
    have h1 : nMin M ≤ taskSampleCount M ⟨0, hT⟩ := nMin_le M ⟨0, hT⟩
    have h2 : taskSampleCount M ⟨0, hT⟩ ≤ m := by
      rw [taskSampleCount_def]
      exact (Finset.card_le_univ _).trans_eq (Fintype.card_fin m)
    exact Nat.cast_le.mpr (h1.trans h2)
  obtain ⟨B, hB_def⟩ : ∃ v, L_F * Metric.diam Θ = v := ⟨_, rfl⟩
  have hB_nn : 0 ≤ B := hB_def ▸ mul_nonneg hlip.L_F_pos.le Metric.diam_nonneg
  rw [hB_def] at hn_sample ⊢
  obtain ⟨Bnd, hBnd_def⟩ : ∃ Bnd, 16 * C * ν ^ 2 *
      ((p : ℝ) * Real.log (1 + 2 * B * (T : ℝ) * (m : ℝ)) + Real.log (8 / δ)) /
      ((T : ℝ) * (nMin M : ℝ)) +
    depWeightsPolySigma T m d_x d_y C δ σ ν L_G α k_G M₂ / ((T : ℝ) * (nMin M : ℝ)) +
    16 * C * (W - 1) ^ 2 * r_v ^ 2 = Bnd := ⟨_, rfl⟩
  rw [hBnd_def]
  have hBnd_nn : 0 ≤ Bnd := by
    have hlog1 : 0 ≤ Real.log (1 + 2 * B * (T : ℝ) * (m : ℝ)) :=
      Real.log_nonneg (le_add_of_nonneg_right
        (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hB_nn) hT_pos.le) hm_pos.le))
    have hlog8 : 0 ≤ Real.log (8 / δ) :=
      (Real.log_pos (by rw [one_lt_div hδ_pos]; linarith only [hδ_le])).le
    have hpoly_nn :=
      depWeightsPolySigma_nonneg T m d_x d_y δ L_G α M₂ hC hσ.le hdm.nu_nonneg hk_G.le
    rw [← hBnd_def]
    exact add_nonneg (add_nonneg
      (div_nonneg
        (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hC_pos.le) (sq_nonneg ν))
          (add_nonneg (mul_nonneg (Nat.cast_nonneg p) hlog1) hlog8))
        (mul_nonneg hT_pos.le hnMin_pos.le))
      (div_nonneg hpoly_nn (mul_nonneg hT_pos.le hnMin_pos.le)))
      (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hC_pos.le) (sq_nonneg _)) (sq_nonneg _))
  by_cases htriv : ∃ f ∈ functionClass Θ fParam, f ≠ fStar
  · obtain ⟨f₁, hf₁, hne₁⟩ := htriv
    have hκ_pos : 0 < kappaVal μ (functionClass Θ fParam) fStar g x₁₀ (fun _ ↦ 1) :=
      lt_of_lt_of_le zero_lt_one (one_le_kappaVal hmom hb_kappa hf₁ hne₁ (t := ⟨0, hT⟩) zero_lt_one)
    have hrv_nn : 0 ≤ r_v := hrv_def ▸ rBarV_nonneg hdm.nu_nonneg d_y (T * m) (δ / 2)
    obtain ⟨ε, hε_def⟩ : ∃ v, 1 / ((T : ℝ) * (nMin M : ℝ)) = v := ⟨_, rfl⟩
    have hε_pos : 0 < ε := hε_def ▸ one_div_pos.mpr (mul_pos hT_pos hnMin_pos)
    obtain ⟨D, hD_def⟩ :
        ∃ v, ((C + 1) + 2 * C * (1 + 4 * r_v)) / ((T : ℝ) * (nMin M : ℝ)) = v := ⟨_, rfl⟩
    have hD_pos : 0 < D :=
      hD_def ▸ div_pos (by nlinarith only [hC_pos, hrv_nn]) (mul_pos hT_pos hnMin_pos)
    obtain ⟨τ, hτ_def⟩ : ∃ v, bsqUnitCoeff d_x L_G σ M₂ = v := ⟨_, rfl⟩
    have hτ_pos : 0 < τ := hτ_def ▸ bsqUnitCoeff_pos hd_x hlip.L_G_pos hσ
    obtain ⟨r_x, hr_x_ge, hr_opt⟩ := exists_radius_opt_bound hσ hd_x hm hδ_pos hδ_le
      hα hk_G hD_pos hτ_pos hKG_growth
    have hr3 : 3 * σ < r_x :=
      lt_of_lt_of_le (three_sigma_lt_rBarX hσ hd_x hm hδ_pos hδ_le) hr_x_ge
    have hr2 : 2 * σ < r_x := by linarith only [hσ, hr3]
    have hx₁₀_subG : IsSubGaussianCoordVec x₁₀ (σ ^ 2 / (d_x : ℝ)) μ :=
      hx₁₀_def ▸ hdm.x₁_subG ⟨0, hm⟩
    have hbsq_le : 2 * Bsq (functionClass Θ fParam) g fStar (fun _ ↦ 1) r_x x₁₀ μ ≤
        bsqUnitCoeff d_x L_G σ M₂ *
          Real.exp (-(d_x : ℝ) * (r_x - 2 * σ) ^ 2 / (256 * σ ^ 2)) := by
      have hb1 := two_mul_bsq_le_bsqCoeffVal_mul_exp hσ hr3 hd_x hw1_nn hx₁₀_subG hΘ hmom hlip
      rwa [hM₂_def, bsqCoeffVal_eq_wAvg_mul_unit, hwAvg_eq, one_mul] at hb1
    have hpoly_bound : D * K_G r_x +
          2 * Bsq (functionClass Θ fParam) g fStar (fun _ ↦ 1) r_x x₁₀ μ ≤
        depWeightsPolySigma T m d_x d_y C δ σ ν L_G α k_G M₂ / ((T : ℝ) * (nMin M : ℝ)) := by
      rw [← hD_def, ← hrv_def]
      exact depWeightsPolySigma_step_le hd_x hT_pos hm_pos hnMin_pos hnMin_le_m
        hC hσ hdm.nu_nonneg hlip.L_G_pos hα hk_G hbsq_le
        (by dsimp only at hr_opt ⊢; rwa [hrv_def, hD_def, hτ_def])
    obtain ⟨N_F, _, hNF_sub, hNF_net_both, hNF_card⟩ :=
      exists_finset_eps_net_functionClass hΘ hlip hε_pos
    have hNF_net : ∀ f ∈ functionClass Θ fParam, ∃ f' ∈ N_F, normF (f - f') ≤ ε :=
      fun f hf ↦ let ⟨f', hf', h1, _⟩ := hNF_net_both f hf; ⟨f', hf', h1⟩
    have hcard_exp : (N_F.card : ℝ) ≤
        Real.exp ((p : ℝ) * Real.log (1 + 2 * B * (T : ℝ) * (m : ℝ))) := by
      have hdiv_le : 1 + 2 * (L_F * Metric.diam Θ) / ε ≤ 1 + 2 * B * (T : ℝ) * (m : ℝ) := by
        rw [hB_def, ← hε_def]
        have hrew : 2 * B / (1 / ((T : ℝ) * (nMin M : ℝ))) = 2 * B * ((T : ℝ) * (nMin M : ℝ)) := by
          field_simp [hT_pos.ne', hnMin_pos.ne']
        rw [hrew]
        have htm : (T : ℝ) * (nMin M : ℝ) ≤ (T : ℝ) * (m : ℝ) :=
          mul_le_mul_of_nonneg_left hnMin_le_m hT_pos.le
        have hmul := mul_le_mul_of_nonneg_left htm (show 0 ≤ 2 * B by linarith only [hB_nn])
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
        2 * Bsq (functionClass Θ fParam) g fStar (fun _ ↦ 1) r_x x₁₀ μ +
          (C + 1) * wAvg T (fun _ ↦ 1) * K_G r_x * ε <
          QTerm M (fun _ ↦ 1) g fStar f x₁₀ x₁ μ C ω} ≤ 3 * δ / 8 := by
      have hprob_Q := prob_exists_QTerm_gt_le M hw1_nn hσ.le hr2 hC hx₁₀_subG
        hdm.x₁_subG hdm.x₁_indep (fun i ↦ hx₁₀_def ▸ hdm.x₁_ident i ⟨0, hm⟩) hΘ hmom hb_kappa hlip
        hn_pos (fun t _ ↦ nMin_le M t) hNF_sub hNF_net
      have hnet_Q := card_mul_exp_q_le_div_four hC hκ_pos hδ_pos hcard_exp hn_sample
      have hrad_X := exp_rBarX_tail_le hσ hd_x hm hδ_pos hδ_le hr_x_ge
      linarith only [hprob_Q, hnet_Q, hrad_X]
    have hrec_ω : ∀ ω, weightedRecoveryError (fun _ ↦ 1) g fStar (fParam (θHat ω)) x₁₀ μ ≤
        QTerm M (fun _ ↦ 1) g fStar (fParam (θHat ω)) x₁₀ x₁ μ C ω +
          2 * C * MTerm M (fun _ ↦ 1) g fStar (fParam (θHat ω)) x₁ v ω +
          (16 * C * (W - 1) ^ 2 / (T : ℝ)) * ∑ q ∈ M, (1 / (taskSampleCount M q.1 : ℝ)) *
            ‖v q.1 q.2 ω‖ ^ 2 := fun ω ↦
      dependentWeights_recovery_bound M (wTilde ω) (Δ := W - 1)
        (fun t ↦ ⟨(hw_range ω t).1, by linarith only [(hw_range ω t).2]⟩)
        reg Θ fParam fStar g x₁₀ x₁ μ
        (fun t i ↦ trajMap g t (x₁ i ω)) v
        (fun t i ↦ fStar (trajMap g t (x₁ i ω)) + v t i ω)
        (hmin ω) hθStar hfStar (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) hcnt hC
    rcases eq_or_lt_of_le hdm.nu_nonneg with hν0 | hν_pos
    · symm at hν0
      have hBad_V0_zero := measureReal_exists_noise_ne_zero_eq_zero hdm hν0
      refine one_sub_le_measureReal_of_compl_le ?_
      have hsub_bad : ({ω | weightedRecoveryError (fun _ ↦ 1) g fStar
            (fParam (θHat ω)) x₁₀ μ ≤ Bnd})ᶜ ⊆
          {ω | ∃ f ∈ functionClass Θ fParam,
            2 * Bsq (functionClass Θ fParam) g fStar (fun _ ↦ 1) r_x x₁₀ μ +
              (C + 1) * wAvg T (fun _ ↦ 1) * K_G r_x * ε <
              QTerm M (fun _ ↦ 1) g fStar f x₁₀ x₁ μ C ω} ∪
          {ω | ∃ (t : Fin T) (i : Fin m), v t i ω ≠ 0} := fun ω hω ↦ by
        by_contra hnot
        have hω' : Bnd < weightedRecoveryError (fun _ ↦ 1) g fStar (fParam (θHat ω)) x₁₀ μ :=
          not_le.mp hω
        simp only [Set.mem_union, not_or, Set.mem_ofPred, not_exists, not_and,
          not_lt, Classical.not_not] at hnot
        obtain ⟨hQ_le, hv_zero⟩ := hnot
        have hθ_mem : θHat ω ∈ Θ := ((isGlobalMinimizer_def _ _ _).mp (hmin ω)).1
        have hfHat_mem : fParam (θHat ω) ∈ functionClass Θ fParam :=
          (mem_functionClass).mpr ⟨θHat ω, hθ_mem, rfl⟩
        have hQ_hat := hQ_le (fParam (θHat ω)) hfHat_mem
        have hM_nonpos : MTerm M (fun _ ↦ 1) g fStar (fParam (θHat ω)) x₁ v ω ≤ 0 := by
          rw [MTerm_def]
          refine mul_nonpos_of_nonneg_of_nonpos (one_div_nonneg.mpr hT_pos.le)
            (Finset.sum_nonpos fun q _ ↦ ?_)
          rw [hv_zero q.1 q.2, inner_zero_left, mul_zero, zero_sub, mul_neg]
          exact neg_nonpos.mpr
            (mul_nonneg (div_nonneg (hw1_nn q.1) (Nat.cast_nonneg _)) (sq_nonneg _))
        have hv_sum0 : (16 * C * (W - 1) ^ 2 / (T : ℝ)) * ∑ q ∈ M,
            (1 / (taskSampleCount M q.1 : ℝ)) * ‖v q.1 q.2 ω‖ ^ 2 = 0 := by
          simp [hv_zero]
        have hD_ge : (C + 1) * wAvg T (fun _ ↦ 1) * K_G r_x * ε ≤ D * K_G r_x := by
          have hKG_nn := hlip.K_G_nonneg r_x (by linarith only [hσ, hr2])
          rw [hwAvg_eq, mul_one]
          have hle1 : (C + 1) * ε ≤ D := by
            rw [← hD_def, ← hε_def]
            calc (C + 1) * (1 / ((T : ℝ) * (nMin M : ℝ)))
                = (C + 1) / ((T : ℝ) * (nMin M : ℝ)) := by ring
              _ ≤ ((C + 1) + 2 * C * (1 + 4 * r_v)) / ((T : ℝ) * (nMin M : ℝ)) :=
                  div_le_div_of_nonneg_right (by nlinarith only [hC_pos, hrv_nn])
                    (mul_pos hT_pos hnMin_pos).le
          calc (C + 1) * K_G r_x * ε
              = ((C + 1) * ε) * K_G r_x := by ring
            _ ≤ D * K_G r_x := mul_le_mul_of_nonneg_right hle1 hKG_nn
        have hBnd_eq : Bnd =
            depWeightsPolySigma T m d_x d_y C δ σ 0 L_G α k_G M₂ / ((T : ℝ) * (nMin M : ℝ)) := by
          have hrv0 : r_v = 0 := by rw [← hrv_def, hν0, rBarV_zero]
          rw [← hBnd_def, hν0, hrv0]; ring
        rw [hBnd_eq] at hω'
        rw [hν0] at hpoly_bound
        have h2CM := mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ 2 * C by linarith only [hC_pos])
          hM_nonpos
        have hrec_here := hrec_ω ω
        linarith only [hω', hrec_here, hQ_hat, h2CM, hv_sum0, hD_ge, hpoly_bound]
      calc μ.real ({ω | weightedRecoveryError (fun _ ↦ 1) g fStar
              (fParam (θHat ω)) x₁₀ μ ≤ Bnd})ᶜ
          ≤ μ.real ({ω | ∃ f ∈ functionClass Θ fParam,
              2 * Bsq (functionClass Θ fParam) g fStar (fun _ ↦ 1) r_x x₁₀ μ +
                (C + 1) * wAvg T (fun _ ↦ 1) * K_G r_x * ε <
                QTerm M (fun _ ↦ 1) g fStar f x₁₀ x₁ μ C ω} ∪
              {ω | ∃ (t : Fin T) (i : Fin m), v t i ω ≠ 0}) := measureReal_mono hsub_bad
        _ ≤ μ.real {ω | ∃ f ∈ functionClass Θ fParam,
              2 * Bsq (functionClass Θ fParam) g fStar (fun _ ↦ 1) r_x x₁₀ μ +
                (C + 1) * wAvg T (fun _ ↦ 1) * K_G r_x * ε <
                QTerm M (fun _ ↦ 1) g fStar f x₁₀ x₁ μ C ω} +
            μ.real {ω | ∃ (t : Fin T) (i : Fin m), v t i ω ≠ 0} := measureReal_union_le _ _
        _ ≤ δ := by linarith only [hBad_Q_le, hBad_V0_zero, hδ_pos]
    · obtain ⟨L₀, hL₀_def⟩ :
          ∃ v, (p : ℝ) * Real.log (1 + 2 * B * (T : ℝ) * (m : ℝ)) = v := ⟨_, rfl⟩
      have hlog8_pos : 0 < Real.log (8 / δ) :=
        Real.log_pos (by rw [one_lt_div hδ_pos]; linarith only [hδ_le])
      have hlogB_nn : 0 ≤ Real.log (1 + 2 * B * (T : ℝ) * (m : ℝ)) :=
        Real.log_nonneg (le_add_of_nonneg_right
          (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hB_nn) hT_pos.le) hm_pos.le))
      have hL₀_nn : 0 ≤ L₀ := hL₀_def ▸ mul_nonneg (Nat.cast_nonneg p) hlogB_nn
      obtain ⟨u_M, hu_M_def⟩ :
          ∃ v, 16 * ν ^ 2 * (Real.log (8 / δ) + L₀) / ((T : ℝ) * (nMin M : ℝ)) = v := ⟨_, rfl⟩
      have hu_M_pos : 0 < u_M := hu_M_def ▸
        div_pos (mul_pos (mul_pos (by norm_num) (sq_pos_of_pos hν_pos))
          (add_pos_of_pos_of_nonneg hlog8_pos hL₀_nn)) (mul_pos hT_pos hnMin_pos)
      have hδ2_pos : 0 < δ / 2 := half_pos hδ_pos
      have hδ2_le : δ / 2 ≤ 1 := by linarith only [hδ_le]
      have hrv_gt : 2 * ν * Real.sqrt (d_y : ℝ) < r_v :=
        hrv_def ▸ two_nu_sqrt_lt_rBarV hν_pos d_y (T * m) hδ2_pos hδ2_le
      have hMcard_le : (M.card : ℝ) ≤ ((T * m : ℕ) : ℝ) := Nat.cast_le.mpr
        ((Finset.card_le_univ M).trans_eq (by simp [Fintype.card_prod]))
      have hrad_V : (M.card : ℝ) *
          Real.exp (-(r_v - 2 * ν * Real.sqrt (d_y : ℝ)) ^ 2 / (128 * ν ^ 2)) ≤ δ / 8 := by
        calc (M.card : ℝ) *
              Real.exp (-(r_v - 2 * ν * Real.sqrt (d_y : ℝ)) ^ 2 / (128 * ν ^ 2))
            ≤ ((T * m : ℕ) : ℝ) *
                Real.exp (-(r_v - 2 * ν * Real.sqrt (d_y : ℝ)) ^ 2 / (128 * ν ^ 2)) :=
              mul_le_mul_of_nonneg_right hMcard_le (Real.exp_pos _).le
          _ ≤ (δ / 2) / 4 := hrv_def ▸ exp_rBarV_tail_le hν_pos d_y (T * m) hδ2_pos hδ2_le
          _ = δ / 8 := by ring
      have hBad_M_le : μ.real {ω | ∃ f ∈ functionClass Θ fParam,
          wAvg T (fun _ ↦ 1) * K_G r_x * ε * (1 + 4 * r_v) + u_M / 2 <
            MTerm M (fun _ ↦ 1) g fStar f x₁ v ω} ≤ 3 * δ / 8 := by
        have hprob_M := prob_exists_MTerm_gt_le M hw1_nn (fun t _ ↦ hcnt t) hdm
          hmom.directDiff_meas hlip hr2 hrv_gt hε_pos.le hu_M_pos hNF_sub hNF_net
        have hnet_M : (N_F.card : ℝ) *
            Real.exp (-u_M * ((T : ℝ) / (16 * ν ^ 2)) * nEff M (fun _ ↦ 1)) ≤ δ / 8 := by
          rw [hnEff_eq, ← hu_M_def]
          exact card_mul_exp_m_le_div (by norm_num) hδ_pos hν_pos hT_pos hnMin_pos
            (hL₀_def ▸ hcard_exp)
        have hrad_X := exp_rBarX_tail_le hσ hd_x hm hδ_pos hδ_le hr_x_ge
        linarith only [hprob_M, hnet_M, hrad_X, hrad_V]
      have hE_v_le : μ.real {ω | ∃ q ∈ M, r_v < ‖v q.1 q.2 ω‖} ≤ δ / 8 :=
        (prob_exists_mem_condNoise_norm_gt_le M hdm hrv_gt).trans hrad_V
      refine one_sub_le_measureReal_of_compl_le ?_
      have hsub_bad : ({ω | weightedRecoveryError (fun _ ↦ 1) g fStar
            (fParam (θHat ω)) x₁₀ μ ≤ Bnd})ᶜ ⊆
          ({ω | ∃ f ∈ functionClass Θ fParam,
            2 * Bsq (functionClass Θ fParam) g fStar (fun _ ↦ 1) r_x x₁₀ μ +
              (C + 1) * wAvg T (fun _ ↦ 1) * K_G r_x * ε <
              QTerm M (fun _ ↦ 1) g fStar f x₁₀ x₁ μ C ω} ∪
            {ω | ∃ f ∈ functionClass Θ fParam,
              wAvg T (fun _ ↦ 1) * K_G r_x * ε * (1 + 4 * r_v) + u_M / 2 <
                MTerm M (fun _ ↦ 1) g fStar f x₁ v ω}) ∪
          {ω | ∃ q ∈ M, r_v < ‖v q.1 q.2 ω‖} := fun ω hω ↦ by
        by_contra hnot
        have hω' : Bnd < weightedRecoveryError (fun _ ↦ 1) g fStar (fParam (θHat ω)) x₁₀ μ :=
          not_le.mp hω
        simp only [Set.mem_union, not_or, Set.mem_ofPred, not_exists, not_and, not_lt] at hnot
        obtain ⟨⟨hQ_le, hM_le⟩, hv_le⟩ := hnot
        have hθ_mem : θHat ω ∈ Θ := ((isGlobalMinimizer_def _ _ _).mp (hmin ω)).1
        have hfHat_mem : fParam (θHat ω) ∈ functionClass Θ fParam :=
          (mem_functionClass).mpr ⟨θHat ω, hθ_mem, rfl⟩
        have hQ_hat := hQ_le (fParam (θHat ω)) hfHat_mem
        have h2M_hat := mul_le_mul_of_nonneg_left (hM_le (fParam (θHat ω)) hfHat_mem)
          (show 0 ≤ 2 * C by linarith only [hC_pos])
        have hv_sum_le : (16 * C * (W - 1) ^ 2 / (T : ℝ)) * ∑ q ∈ M,
            (1 / (taskSampleCount M q.1 : ℝ)) * ‖v q.1 q.2 ω‖ ^ 2 ≤
            16 * C * (W - 1) ^ 2 * r_v ^ 2 := by
          have hsum_rv : ∑ q ∈ M, (1 / (taskSampleCount M q.1 : ℝ)) * ‖v q.1 q.2 ω‖ ^ 2 ≤
              (T : ℝ) * r_v ^ 2 := by
            calc ∑ q ∈ M, (1 / (taskSampleCount M q.1 : ℝ)) * ‖v q.1 q.2 ω‖ ^ 2
                ≤ ∑ q ∈ M, (1 / (taskSampleCount M q.1 : ℝ)) * r_v ^ 2 :=
                  Finset.sum_le_sum fun q hq ↦ mul_le_mul_of_nonneg_left
                    (pow_le_pow_left₀ (norm_nonneg _) (hv_le q hq) 2)
                    (one_div_nonneg.mpr (Nat.cast_nonneg _))
              _ = (T : ℝ) * r_v ^ 2 := by
                  rw [sum_mem_eq_sum_rowSet M
                    (fun t _ ↦ (1 / (taskSampleCount M t : ℝ)) * r_v ^ 2)]
                  have hrow : ∀ t : Fin T,
                      ∑ _i ∈ rowSet M t, (1 / (taskSampleCount M t : ℝ)) * r_v ^ 2 = r_v ^ 2 :=
                    fun t ↦ by
                      rw [Finset.sum_const, ← taskSampleCount_def, nsmul_eq_mul,
                        ← mul_assoc, mul_one_div_cancel (Nat.cast_ne_zero.mpr (hcnt t).ne'),
                        one_mul]
                  simp_rw [hrow]; simp
          calc (16 * C * (W - 1) ^ 2 / (T : ℝ)) * ∑ q ∈ M,
                (1 / (taskSampleCount M q.1 : ℝ)) * ‖v q.1 q.2 ω‖ ^ 2
              ≤ (16 * C * (W - 1) ^ 2 / (T : ℝ)) * ((T : ℝ) * r_v ^ 2) :=
                mul_le_mul_of_nonneg_left hsum_rv
                  (div_nonneg (mul_nonneg (mul_nonneg (by norm_num) hC_pos.le) (sq_nonneg _))
                    hT_pos.le)
            _ = 16 * C * (W - 1) ^ 2 * r_v ^ 2 := by field_simp [hT_pos.ne']
        have hcomb_D : (C + 1) * wAvg T (fun _ ↦ 1) * K_G r_x * ε +
            2 * C * (wAvg T (fun _ ↦ 1) * K_G r_x * ε * (1 + 4 * r_v)) = D * K_G r_x := by
          rw [hwAvg_eq, ← hD_def, ← hε_def]; ring
        have hnoise_eq : 2 * C * (u_M / 2) =
            16 * C * ν ^ 2 *
              ((p : ℝ) * Real.log (1 + 2 * B * (T : ℝ) * (m : ℝ)) + Real.log (8 / δ)) /
              ((T : ℝ) * (nMin M : ℝ)) := by
          rw [← hu_M_def, ← hL₀_def]
          field_simp [hT_pos.ne', hnMin_pos.ne']
          ring
        have h2CM_expand :
            2 * C * (wAvg T (fun _ ↦ 1) * K_G r_x * ε * (1 + 4 * r_v) + u_M / 2) =
            2 * C * (wAvg T (fun _ ↦ 1) * K_G r_x * ε * (1 + 4 * r_v)) + 2 * C * (u_M / 2) := by
          ring
        have hrec_here := hrec_ω ω
        linarith only [hω', hBnd_def, hrec_here, hQ_hat, h2M_hat, h2CM_expand, hv_sum_le,
          hcomb_D, hpoly_bound, hnoise_eq]
      calc μ.real ({ω | weightedRecoveryError (fun _ ↦ 1) g fStar
              (fParam (θHat ω)) x₁₀ μ ≤ Bnd})ᶜ
          ≤ μ.real (({ω | ∃ f ∈ functionClass Θ fParam,
              2 * Bsq (functionClass Θ fParam) g fStar (fun _ ↦ 1) r_x x₁₀ μ +
                (C + 1) * wAvg T (fun _ ↦ 1) * K_G r_x * ε <
                QTerm M (fun _ ↦ 1) g fStar f x₁₀ x₁ μ C ω} ∪
              {ω | ∃ f ∈ functionClass Θ fParam,
                wAvg T (fun _ ↦ 1) * K_G r_x * ε * (1 + 4 * r_v) + u_M / 2 <
                  MTerm M (fun _ ↦ 1) g fStar f x₁ v ω}) ∪
              {ω | ∃ q ∈ M, r_v < ‖v q.1 q.2 ω‖}) := measureReal_mono hsub_bad
        _ ≤ μ.real ({ω | ∃ f ∈ functionClass Θ fParam,
              2 * Bsq (functionClass Θ fParam) g fStar (fun _ ↦ 1) r_x x₁₀ μ +
                (C + 1) * wAvg T (fun _ ↦ 1) * K_G r_x * ε <
                QTerm M (fun _ ↦ 1) g fStar f x₁₀ x₁ μ C ω} ∪
              {ω | ∃ f ∈ functionClass Θ fParam,
                wAvg T (fun _ ↦ 1) * K_G r_x * ε * (1 + 4 * r_v) + u_M / 2 <
                  MTerm M (fun _ ↦ 1) g fStar f x₁ v ω}) +
            μ.real {ω | ∃ q ∈ M, r_v < ‖v q.1 q.2 ω‖} := measureReal_union_le _ _
        _ ≤ μ.real {ω | ∃ f ∈ functionClass Θ fParam,
              2 * Bsq (functionClass Θ fParam) g fStar (fun _ ↦ 1) r_x x₁₀ μ +
                (C + 1) * wAvg T (fun _ ↦ 1) * K_G r_x * ε <
                QTerm M (fun _ ↦ 1) g fStar f x₁₀ x₁ μ C ω} +
            μ.real {ω | ∃ f ∈ functionClass Θ fParam,
              wAvg T (fun _ ↦ 1) * K_G r_x * ε * (1 + 4 * r_v) + u_M / 2 <
                MTerm M (fun _ ↦ 1) g fStar f x₁ v ω} +
            μ.real {ω | ∃ q ∈ M, r_v < ‖v q.1 q.2 ω‖} :=
            add_le_add (measureReal_union_le _ _) le_rfl
        _ ≤ δ := by linarith only [hBad_Q_le, hBad_M_le, hE_v_le, hδ_pos]
  · have hall_eq : ∀ f ∈ functionClass Θ fParam, f = fStar := fun f hf ↦ by
      by_contra hne; exact htriv ⟨f, hf, hne⟩
    have hw_zero : weightedRecoveryError (fun _ ↦ 1) g fStar fStar x₁₀ μ = 0 := by
      rw [weightedRecoveryError_def]; simp [directDiff_self]
    have huniv : {ω | weightedRecoveryError (fun _ ↦ 1) g fStar (fParam (θHat ω)) x₁₀ μ ≤ Bnd} =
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

/-- **Theorem 3** (`theorem:dependent-weights`, `eq:stat_recovery-dependent-weights`): under
`W ≤ 1 + 1 / (T * n_t)` for all `t ∈ [T]`, the average recovery error of the data-dependently
weighted estimator achieves the `1 / (T * nMin M)` rate. -/
theorem theorem_dependent_weights {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω]
    {d_x d_y p T m : ℕ} (hT : 0 < T) (hm : 0 < m) (hd_x : 0 < d_x)
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    (M : Finset (Fin T × Fin m)) (hn_pos : 0 < nMin M)
    {wTilde : Ω → Fin T → ℝ} {W : ℝ} (hW : 1 ≤ W)
    (hw_range : ∀ ω t, 1 ≤ wTilde ω t ∧ wTilde ω t ≤ W)
    (hW_le : ∀ t : Fin T, W ≤ 1 + 1 / ((T : ℝ) * (taskSampleCount M t : ℝ)))
    {Θ : Set (EuclideanSpace ℝ (Fin p))}
    {fParam : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin d_x) → EuclideanSpace ℝ (Fin d_y)}
    {fStar : EuclideanSpace ℝ (Fin d_x) → EuclideanSpace ℝ (Fin d_y)}
    {g : ∀ t : Fin T, (Fin t.1 → EuclideanSpace ℝ (Fin d_x)) → EuclideanSpace ℝ (Fin d_x)}
    {normF : (EuclideanSpace ℝ (Fin d_x) → EuclideanSpace ℝ (Fin d_y)) → ℝ}
    {L_F L_G σ ν α k_G δ : ℝ} {K_G : ℝ → ℝ}
    {reg : EuclideanSpace ℝ (Fin p) → ℝ}
    {x₁ : Fin m → Ω → EuclideanSpace ℝ (Fin d_x)}
    {v : Fin T → Fin m → Ω → EuclideanSpace ℝ (Fin d_y)}
    (hσ : 0 < σ) (hα : 0 < α) (hk_G : 0 < k_G)
    (hδ_pos : 0 < δ) (hδ_le : δ ≤ 1)
    (hdm : IsDataModel μ g x₁ v σ ν)
    (hΘ : IsRealizableBoundedParam Θ fParam fStar)
    (hmom : HasFiniteDirectMoments μ (functionClass Θ fParam) fStar g (x₁ ⟨0, hm⟩))
    (hb_kappa : BddAbove
      (kurtosisRatioSet μ (functionClass Θ fParam) fStar g (x₁ ⟨0, hm⟩) (fun _ ↦ 1)))
    (hlip : IsDirectDiffLipschitz Θ fParam fStar g normF L_F L_G K_G)
    (hKG_growth : ∀ r, rBarX σ d_x m δ ≤ r → K_G r ≤ k_G * r ^ α)
    (hn_sample :
      8 * kappaVal μ (functionClass Θ fParam) fStar g (x₁ ⟨0, hm⟩) (fun _ ↦ 1) ^ 2 *
        ((p : ℝ) * Real.log (1 + 2 * (L_F * Metric.diam Θ) * (T : ℝ) * (m : ℝ)) +
          Real.log (4 / δ)) ≤
      (nMin M : ℝ))
    {θHat : Ω → EuclideanSpace ℝ (Fin p)}
    (hmin : ∀ ω, IsGlobalMinimizer
      (weightedReplayObj M (wTilde ω) 0 reg fParam
        (fun t i ↦ trajMap g t (x₁ i ω))
        (fun t i ↦ fStar (trajMap g t (x₁ i ω)) + v t i ω)) Θ (θHat ω)) :
    let x₁₀ := x₁ ⟨0, hm⟩
    let M₂ := M2Val μ (functionClass Θ fParam) fStar g x₁₀ (fun _ ↦ 1)
    let r_v := rBarV ν d_y (T * m) (δ / 2)
    1 - δ ≤ μ.real {ω | weightedRecoveryError (fun _ ↦ 1) g fStar (fParam (θHat ω)) x₁₀ μ ≤
      (32 * ν ^ 2 *
          ((p : ℝ) * Real.log (1 + 2 * (L_F * Metric.diam Θ) * (T : ℝ) * (m : ℝ)) +
            Real.log (8 / δ)) +
        32 * r_v ^ 2 +
        depWeightsPolySigma T m d_x d_y 2 δ σ ν L_G α k_G M₂) /
      ((T : ℝ) * (nMin M : ℝ))} := by
  dsimp only
  have hn_sample' :
      2 * kappaVal μ (functionClass Θ fParam) fStar g (x₁ ⟨0, hm⟩) (fun _ ↦ 1) ^ 2 *
        (2 : ℝ) ^ 2 / ((2 : ℝ) - 1) ^ 2 *
        (Real.log (4 / δ) +
          (p : ℝ) * Real.log (1 + 2 * (L_F * Metric.diam Θ) * (T : ℝ) * (m : ℝ))) ≤
      (nMin M : ℝ) := by linarith only [hn_sample]
  have hfull := theorem_dependent_weights_full hT hm hd_x M hn_pos hw_range
    hσ hα hk_G (by norm_num : (1 : ℝ) < 2) hδ_pos hδ_le
    hdm hΘ hmom hb_kappa hlip hKG_growth hn_sample' hmin
  dsimp only at hfull
  obtain ⟨M₂, hM₂_def⟩ :
      ∃ v, M2Val μ (functionClass Θ fParam) fStar g (x₁ ⟨0, hm⟩) (fun _ ↦ 1) = v := ⟨_, rfl⟩
  rw [hM₂_def] at hfull ⊢
  obtain ⟨r_v, hrv_def⟩ : ∃ v, rBarV ν d_y (T * m) (δ / 2) = v := ⟨_, rfl⟩
  rw [hrv_def] at hfull ⊢
  obtain ⟨t_min, _, ht_eq⟩ :=
    Finset.exists_mem_eq_inf' ⟨⟨0, hT⟩, Finset.mem_univ _⟩ (taskSampleCount M)
  have hnt_min : taskSampleCount M t_min = nMin M := by
    rw [nMin_def]; simp [hT, ht_eq]
  have hW_min : W - 1 ≤ 1 / ((T : ℝ) * (nMin M : ℝ)) := by
    have h1 := hW_le t_min
    rw [hnt_min] at h1
    linarith only [h1]
  have hT_ge1 : (1 : ℝ) ≤ (T : ℝ) := Nat.one_le_cast.mpr hT
  have hn_ge1 : (1 : ℝ) ≤ (nMin M : ℝ) := Nat.one_le_cast.mpr hn_pos
  have hprod_ge1 : (1 : ℝ) ≤ (T : ℝ) * (nMin M : ℝ) :=
    one_le_mul_of_one_le_of_one_le hT_ge1 hn_ge1
  have hprod_pos : (0 : ℝ) < (T : ℝ) * (nMin M : ℝ) :=
    mul_pos (Nat.cast_pos.mpr hT) (Nat.cast_pos.mpr hn_pos)
  have hsq_le : (W - 1) ^ 2 ≤ 1 / ((T : ℝ) * (nMin M : ℝ)) := by
    calc (W - 1) ^ 2
        ≤ (1 / ((T : ℝ) * (nMin M : ℝ))) ^ 2 :=
          pow_le_pow_left₀ (sub_nonneg.mpr hW) hW_min 2
      _ = (1 / ((T : ℝ) * (nMin M : ℝ))) * (1 / ((T : ℝ) * (nMin M : ℝ))) := sq _
      _ ≤ (1 / ((T : ℝ) * (nMin M : ℝ))) * 1 :=
          mul_le_mul_of_nonneg_left ((div_le_one hprod_pos).mpr hprod_ge1)
            (one_div_nonneg.mpr hprod_pos.le)
      _ = 1 / ((T : ℝ) * (nMin M : ℝ)) := mul_one _
  refine hfull.trans (measureReal_mono fun ω hω ↦ ?_)
  change _ ≤ _ at hω ⊢
  have hpen_le : 16 * (2 : ℝ) * (W - 1) ^ 2 * r_v ^ 2 ≤
      32 * r_v ^ 2 / ((T : ℝ) * (nMin M : ℝ)) := by
    calc 16 * (2 : ℝ) * (W - 1) ^ 2 * r_v ^ 2
        = 32 * r_v ^ 2 * (W - 1) ^ 2 := by ring
      _ ≤ 32 * r_v ^ 2 * (1 / ((T : ℝ) * (nMin M : ℝ))) :=
          mul_le_mul_of_nonneg_left hsq_le (mul_nonneg (by norm_num) (sq_nonneg r_v))
      _ = 32 * r_v ^ 2 / ((T : ℝ) * (nMin M : ℝ)) := by ring
  have hrhs :
      16 * (2 : ℝ) * ν ^ 2 *
          ((p : ℝ) * Real.log (1 + 2 * (L_F * Metric.diam Θ) * (T : ℝ) * (m : ℝ)) +
            Real.log (8 / δ)) /
          ((T : ℝ) * (nMin M : ℝ)) +
        depWeightsPolySigma T m d_x d_y 2 δ σ ν L_G α k_G M₂ / ((T : ℝ) * (nMin M : ℝ)) +
        32 * r_v ^ 2 / ((T : ℝ) * (nMin M : ℝ)) =
      (32 * ν ^ 2 *
          ((p : ℝ) * Real.log (1 + 2 * (L_F * Metric.diam Θ) * (T : ℝ) * (m : ℝ)) +
            Real.log (8 / δ)) +
        32 * r_v ^ 2 +
        depWeightsPolySigma T m d_x d_y 2 δ σ ν L_G α k_G M₂) /
      ((T : ℝ) * (nMin M : ℝ)) := by ring
  linarith only [hω, hpen_le, hrhs]

end DataDependentWeights

end Papers.arxiv_2604_17578
