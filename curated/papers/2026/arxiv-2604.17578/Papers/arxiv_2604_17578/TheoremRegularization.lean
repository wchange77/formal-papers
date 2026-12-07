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
# Recovery Guarantee 2: Data-Dependent Regularization and Knowledge Distillation

Formalizes `theorem:regularization` (`subsection:guarantee2-regularization`, `eq:distill1-bound2`)
and its full non-asymptotic appendix version `theorem:regularization-full`
(`section:regularization-full`) from `CL_AISTATS_2026.tex` (`arXiv:2604.17578v1`) for both
knowledge-distillation regularizers:

- `eq:obj-distill1` (`distillPrevObj`), matching `f_θ` against `f_{\hat{θ}_{T-1}}` on stored memory
  samples: `theorem_regularization_full_prev` and `theorem_regularization_prev`.
- `eq:obj-distill2` (`distillTaskObj`), matching `f_θ` against `f_{\hat{θ}_t}` on each past task
  `t`: `theorem_regularization_full_task` and `theorem_regularization_task`.
-/

public section

open MeasureTheory ProbabilityTheory Real Set Filter
open scoped Topology NNReal ENNReal BigOperators InnerProductSpace

namespace Papers.arxiv_2604_17578

section DataDependentRegularization

/-- Exponential distillation schedule `β_t = (1 / 4)^(T - 1 - t)` (`1 / 4^(T - t)` in 1-based task
indexing, `theorem:regularization`). -/
@[expose]
noncomputable def distillBeta (T : ℕ) (t : Fin T) : ℝ :=
  (1 / (4 : ℝ)) ^ (T - 1 - t.1)

lemma distillBeta_pos (T : ℕ) (t : Fin T) : 0 < distillBeta T t := by
  rw [distillBeta]; positivity

lemma four_pow_mul_distillBeta (T : ℕ) (t : Fin T) :
    (4 : ℝ) ^ (T - 1 - t.1) * distillBeta T t = 1 := by
  rw [distillBeta, ← mul_pow]; norm_num

/-- Positive-weight invariance of `secondMomentSet`: any two strictly positive weight vectors have
the same support `Finset.univ`, hence identical `secondMomentSet`. -/
lemma secondMomentSet_eq_of_pos {Ω : Type*} [MeasurableSpace Ω] {d_x d_y T : ℕ}
    (μ : Measure Ω) (F : Set (EuclideanSpace ℝ (Fin d_x) → EuclideanSpace ℝ (Fin d_y)))
    (fStar : EuclideanSpace ℝ (Fin d_x) → EuclideanSpace ℝ (Fin d_y))
    (g : ∀ t : Fin T, (Fin t.1 → EuclideanSpace ℝ (Fin d_x)) → EuclideanSpace ℝ (Fin d_x))
    (x₁₀ : Ω → EuclideanSpace ℝ (Fin d_x))
    {w₁ w₂ : Fin T → ℝ} (hw₁ : ∀ t, 0 < w₁ t) (hw₂ : ∀ t, 0 < w₂ t) :
    secondMomentSet μ F fStar g x₁₀ w₁ = secondMomentSet μ F fStar g x₁₀ w₂ := by
  ext r
  simp only [mem_secondMomentSet]
  constructor <;> rintro ⟨f, hf, t, _, rfl⟩
  · exact ⟨f, hf, t, hw₂ t, rfl⟩
  · exact ⟨f, hf, t, hw₁ t, rfl⟩

lemma M2Val_eq_of_pos {Ω : Type*} [MeasurableSpace Ω] {d_x d_y T : ℕ}
    (μ : Measure Ω) (F : Set (EuclideanSpace ℝ (Fin d_x) → EuclideanSpace ℝ (Fin d_y)))
    (fStar : EuclideanSpace ℝ (Fin d_x) → EuclideanSpace ℝ (Fin d_y))
    (g : ∀ t : Fin T, (Fin t.1 → EuclideanSpace ℝ (Fin d_x)) → EuclideanSpace ℝ (Fin d_x))
    (x₁₀ : Ω → EuclideanSpace ℝ (Fin d_x))
    {w₁ w₂ : Fin T → ℝ} (hw₁ : ∀ t, 0 < w₁ t) (hw₂ : ∀ t, 0 < w₂ t) :
    M2Val μ F fStar g x₁₀ w₁ = M2Val μ F fStar g x₁₀ w₂ := by
  rw [M2Val_def, M2Val_def, secondMomentSet_eq_of_pos μ F fStar g x₁₀ hw₁ hw₂]

/-- Positive-weight invariance of `kurtosisRatioSet`. -/
lemma kurtosisRatioSet_eq_of_pos {Ω : Type*} [MeasurableSpace Ω] {d_x d_y T : ℕ}
    (μ : Measure Ω) (F : Set (EuclideanSpace ℝ (Fin d_x) → EuclideanSpace ℝ (Fin d_y)))
    (fStar : EuclideanSpace ℝ (Fin d_x) → EuclideanSpace ℝ (Fin d_y))
    (g : ∀ t : Fin T, (Fin t.1 → EuclideanSpace ℝ (Fin d_x)) → EuclideanSpace ℝ (Fin d_x))
    (x₁₀ : Ω → EuclideanSpace ℝ (Fin d_x))
    {w₁ w₂ : Fin T → ℝ} (hw₁ : ∀ t, 0 < w₁ t) (hw₂ : ∀ t, 0 < w₂ t) :
    kurtosisRatioSet μ F fStar g x₁₀ w₁ = kurtosisRatioSet μ F fStar g x₁₀ w₂ := by
  ext r
  simp only [mem_kurtosisRatioSet]
  constructor <;> rintro ⟨f, hf, hne, t, _, rfl⟩
  · exact ⟨f, hf, hne, t, hw₂ t, rfl⟩
  · exact ⟨f, hf, hne, t, hw₁ t, rfl⟩

lemma kappaVal_eq_of_pos {Ω : Type*} [MeasurableSpace Ω] {d_x d_y T : ℕ}
    (μ : Measure Ω) (F : Set (EuclideanSpace ℝ (Fin d_x) → EuclideanSpace ℝ (Fin d_y)))
    (fStar : EuclideanSpace ℝ (Fin d_x) → EuclideanSpace ℝ (Fin d_y))
    (g : ∀ t : Fin T, (Fin t.1 → EuclideanSpace ℝ (Fin d_x)) → EuclideanSpace ℝ (Fin d_x))
    (x₁₀ : Ω → EuclideanSpace ℝ (Fin d_x))
    {w₁ w₂ : Fin T → ℝ} (hw₁ : ∀ t, 0 < w₁ t) (hw₂ : ∀ t, 0 < w₂ t) :
    kappaVal μ F fStar g x₁₀ w₁ = kappaVal μ F fStar g x₁₀ w₂ := by
  rw [kappaVal_def, kappaVal_def, kurtosisRatioSet_eq_of_pos μ F fStar g x₁₀ hw₁ hw₂]

/-- Core statistical bound unifying `eq:obj-distill1` and `eq:obj-distill2` from their common
unrolled empirical inequality `eq:reg-recurrence-final-s=2`. -/
lemma regularization_core_bound {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω]
    {d_x d_y p T m : ℕ} (hT : 0 < T) (hm : 0 < m) (hd_x : 0 < d_x)
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    (M : Finset (Fin T × Fin m)) {β : Fin T → ℝ} (hβ : ∀ t, 0 < β t) (hn_pos : 0 < nMin M)
    {Θ : Set (EuclideanSpace ℝ (Fin p))}
    {fParam : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin d_x) → EuclideanSpace ℝ (Fin d_y)}
    {fStar : EuclideanSpace ℝ (Fin d_x) → EuclideanSpace ℝ (Fin d_y)}
    {g : ∀ t : Fin T, (Fin t.1 → EuclideanSpace ℝ (Fin d_x)) → EuclideanSpace ℝ (Fin d_x)}
    {normF : (EuclideanSpace ℝ (Fin d_x) → EuclideanSpace ℝ (Fin d_y)) → ℝ}
    {L_F L_G σ ν α k_G C δ : ℝ} {K_G : ℝ → ℝ}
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
    {θFinal : Ω → EuclideanSpace ℝ (Fin p)}
    {fTuple : Ω → Fin T → EuclideanSpace ℝ (Fin d_x) → EuclideanSpace ℝ (Fin d_y)}
    (hθFinal : ∀ ω, θFinal ω ∈ Θ)
    (hfTuple : ∀ ω t, fTuple ω t ∈ functionClass Θ fParam)
    (hemp : ∀ ω, ∑ t : Fin T, ∑ i ∈ rowSet M t,
      β t * ‖directDiff (fParam (θFinal ω)) fStar g t (x₁ i ω)‖ ^ 2 ≤
      ∑ t : Fin T, (4 : ℝ) ^ (T - 1 - t.1) * β t *
        MtTerm 2 g fStar (fTuple ω t) x₁ v t ω) :
    let x₁₀ := x₁ ⟨0, hm⟩
    let M₂ := M2Val μ (functionClass Θ fParam) fStar g x₁₀ (fun _ ↦ 1)
    let γMax := Finset.univ.sup' ⟨⟨0, hT⟩, Finset.mem_univ _⟩
      (fun t : Fin T ↦ (4 : ℝ) ^ (T - 1 - t.1) * β t)
    1 - δ ≤ μ.real {ω |
      ∑ t : Fin T, (taskSampleCount M t : ℝ) * β t *
          (∫ ω', ‖directDiff (fParam (θFinal ω)) fStar g t (x₁₀ ω')‖ ^ 2 ∂μ) ≤
        (8 * C * ν ^ 2 *
            ((p : ℝ) * (T : ℝ) *
              Real.log (1 + 2 * (L_F * Metric.diam Θ) * (T : ℝ) * (m : ℝ)) +
              Real.log (4 / δ)) +
          scaleInvPolySigma T m d_x d_y C δ σ ν L_G α k_G M₂) * γMax} := by
  dsimp only
  obtain ⟨x₁₀, hx₁₀_def⟩ : ∃ z, x₁ ⟨0, hm⟩ = z := ⟨_, rfl⟩
  rw [hx₁₀_def] at hmom hb_kappa hn_sample ⊢
  obtain ⟨M₂, hM₂_def⟩ :
      ∃ v, M2Val μ (functionClass Θ fParam) fStar g x₁₀ (fun _ ↦ 1) = v := ⟨_, rfl⟩
  rw [hM₂_def]
  obtain ⟨γ, hγ_def⟩ : ∃ g_fn : Fin T → ℝ,
      (fun t : Fin T ↦ (4 : ℝ) ^ (T - 1 - t.1) * β t) = g_fn := ⟨_, rfl⟩
  rw [hγ_def]
  obtain ⟨γMax, hγMax_def⟩ :
      ∃ v, Finset.univ.sup' ⟨⟨0, hT⟩, Finset.mem_univ _⟩ γ = v := ⟨_, rfl⟩
  rw [hγMax_def]
  obtain ⟨βPrime, hβPrime_def⟩ : ∃ b_fn : Fin T → ℝ,
      (fun t : Fin T ↦ (taskSampleCount M t : ℝ) / (m : ℝ) * β t) = b_fn := ⟨_, rfl⟩
  have hC_pos : 0 < C := by linarith only [hC]
  have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hcnt : ∀ t : Fin T, 0 < taskSampleCount M t :=
    fun t ↦ lt_of_lt_of_le hn_pos (nMin_le M t)
  have hβPrime_pos : ∀ t, 0 < βPrime t := fun t ↦ by
    rw [← hβPrime_def]
    exact mul_pos (div_pos (Nat.cast_pos.mpr (hcnt t)) hm_pos) (hβ t)
  have hγ_pos : ∀ t, 0 < γ t := fun t ↦ by
    rw [← hγ_def]
    exact mul_pos (pow_pos (by norm_num) _) (hβ t)
  have hγMax_pos : 0 < γMax :=
    hγMax_def ▸ lt_of_lt_of_le (hγ_pos ⟨0, hT⟩) (Finset.le_sup' γ (Finset.mem_univ ⟨0, hT⟩))
  have hβPrime_le_γ : ∀ t, βPrime t ≤ γ t := fun t ↦ by
    rw [← hβPrime_def, ← hγ_def]
    have hcnt_le : taskSampleCount M t ≤ m := by
      rw [taskSampleCount_def]
      exact (Finset.card_le_univ _).trans_eq (Fintype.card_fin m)
    have hdiv_le : (taskSampleCount M t : ℝ) / (m : ℝ) ≤ 1 :=
      (div_le_one hm_pos).mpr (Nat.cast_le.mpr hcnt_le)
    exact mul_le_mul_of_nonneg_right (hdiv_le.trans (one_le_pow₀ (by norm_num))) (hβ t).le
  have hwAvg_γ_le : wAvg T γ ≤ γMax := by
    rw [wAvg_def, div_le_iff₀ hT_pos]
    calc ∑ t : Fin T, γ t
        ≤ ∑ _t : Fin T, γMax :=
          Finset.sum_le_sum fun t _ ↦ hγMax_def ▸ Finset.le_sup' γ (Finset.mem_univ t)
      _ = γMax * (T : ℝ) := by simp [mul_comm]
  have hwAvg_βPrime_le : wAvg T βPrime ≤ γMax := by
    refine (?_ : wAvg T βPrime ≤ wAvg T γ).trans hwAvg_γ_le
    rw [wAvg_def, wAvg_def]
    exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun t _ ↦ hβPrime_le_γ t) hT_pos.le
  have hM2_eq : M2Val μ (functionClass Θ fParam) fStar g x₁₀ βPrime = M₂ := by
    rw [← hM₂_def]
    exact M2Val_eq_of_pos μ (functionClass Θ fParam) fStar g x₁₀ hβPrime_pos (fun _ ↦ zero_lt_one)
  have hκ_eq : kappaVal μ (functionClass Θ fParam) fStar g x₁₀ βPrime =
      kappaVal μ (functionClass Θ fParam) fStar g x₁₀ (fun _ ↦ 1) :=
    kappaVal_eq_of_pos μ (functionClass Θ fParam) fStar g x₁₀ hβPrime_pos (fun _ ↦ zero_lt_one)
  have hb_kappa' : BddAbove (kurtosisRatioSet μ (functionClass Θ fParam) fStar g x₁₀ βPrime) := by
    rwa [kurtosisRatioSet_eq_of_pos μ (functionClass Θ fParam) fStar g x₁₀ hβPrime_pos
      (fun _ ↦ zero_lt_one)]
  obtain ⟨B, hB_def⟩ : ∃ v, L_F * Metric.diam Θ = v := ⟨_, rfl⟩
  have hB_nn : 0 ≤ B := hB_def ▸ mul_nonneg hlip.L_F_pos.le Metric.diam_nonneg
  rw [hB_def] at hn_sample ⊢
  obtain ⟨RawBnd, hRawBnd_def⟩ : ∃ RawBnd,
    (8 * C * ν ^ 2 *
        ((p : ℝ) * (T : ℝ) * Real.log (1 + 2 * B * (T : ℝ) * (m : ℝ)) + Real.log (4 / δ)) +
      scaleInvPolySigma T m d_x d_y C δ σ ν L_G α k_G M₂) * γMax = RawBnd := ⟨_, rfl⟩
  rw [hRawBnd_def]
  have hRawBnd_nn : 0 ≤ RawBnd := by
    have hlog1 : 0 ≤ Real.log (1 + 2 * B * (T : ℝ) * (m : ℝ)) :=
      Real.log_nonneg (le_add_of_nonneg_right
        (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hB_nn) hT_pos.le) hm_pos.le))
    have hlog4 : 0 ≤ Real.log (4 / δ) :=
      (Real.log_pos (by rw [one_lt_div hδ_pos]; linarith only [hδ_le])).le
    have hpoly_nn := scaleInvPolySigma_nonneg T m d_x d_y δ L_G α M₂ hC hσ.le hdm.nu_nonneg hk_G.le
    rw [← hRawBnd_def]
    exact mul_nonneg (add_nonneg
      (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hC_pos.le) (sq_nonneg ν))
        (add_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg p) hT_pos.le) hlog1) hlog4))
      hpoly_nn) hγMax_pos.le
  by_cases htriv : ∃ f ∈ functionClass Θ fParam, f ≠ fStar
  · obtain ⟨f₁, hf₁, hne₁⟩ := htriv
    have hκ_pos : 0 < kappaVal μ (functionClass Θ fParam) fStar g x₁₀ βPrime :=
      lt_of_lt_of_le zero_lt_one
        (one_le_kappaVal hmom hb_kappa' hf₁ hne₁ (hβPrime_pos ⟨0, hT⟩))
    obtain ⟨r_v, hrv_def⟩ : ∃ v, rBarV ν d_y (T * m) δ = v := ⟨_, rfl⟩
    have hrv_nn : 0 ≤ r_v := hrv_def ▸ rBarV_nonneg hdm.nu_nonneg d_y (T * m) δ
    obtain ⟨ε, hε_def⟩ : ∃ v, 1 / ((T : ℝ) * (m : ℝ)) = v := ⟨_, rfl⟩
    have hε_pos : 0 < ε := hε_def ▸ one_div_pos.mpr (mul_pos hT_pos hm_pos)
    obtain ⟨D, hD_def⟩ :
        ∃ v, ((C + 1) + C * (1 + 4 * r_v)) * γMax / ((T : ℝ) * (m : ℝ)) = v := ⟨_, rfl⟩
    have hD_pos : 0 < D := hD_def ▸
      div_pos (mul_pos (by nlinarith only [hC_pos, hrv_nn]) hγMax_pos) (mul_pos hT_pos hm_pos)
    have hunit_pos : 0 < bsqUnitCoeff d_x L_G σ M₂ := bsqUnitCoeff_pos hd_x hlip.L_G_pos hσ
    obtain ⟨τ, hτ_def⟩ : ∃ v, γMax * bsqUnitCoeff d_x L_G σ M₂ = v := ⟨_, rfl⟩
    have hτ_pos : 0 < τ := hτ_def ▸ mul_pos hγMax_pos hunit_pos
    obtain ⟨r_x, hr_x_ge, hr_opt⟩ := exists_radius_opt_bound hσ hd_x hm hδ_pos hδ_le
      hα hk_G hD_pos hτ_pos hKG_growth
    have hr3 : 3 * σ < r_x :=
      lt_of_lt_of_le (three_sigma_lt_rBarX hσ hd_x hm hδ_pos hδ_le) hr_x_ge
    have hr2 : 2 * σ < r_x := by linarith only [hσ, hr3]
    have hx₁₀_subG : IsSubGaussianCoordVec x₁₀ (σ ^ 2 / (d_x : ℝ)) μ :=
      hx₁₀_def ▸ hdm.x₁_subG ⟨0, hm⟩
    have hbsq_le : 2 * Bsq (functionClass Θ fParam) g fStar βPrime r_x x₁₀ μ ≤
        (γMax * bsqUnitCoeff d_x L_G σ M₂) *
          Real.exp (-(d_x : ℝ) * (r_x - 2 * σ) ^ 2 / (256 * σ ^ 2)) := by
      have hb1 := two_mul_bsq_le_bsqCoeffVal_mul_exp hσ hr3 hd_x
        (fun t ↦ (hβPrime_pos t).le) hx₁₀_subG hΘ hmom hlip
      rw [hM2_eq, bsqCoeffVal_eq_wAvg_mul_unit] at hb1
      exact hb1.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hwAvg_βPrime_le hunit_pos.le) (Real.exp_pos _).le)
    have hpoly_bound : D * K_G r_x + 2 * Bsq (functionClass Θ fParam) g fStar βPrime r_x x₁₀ μ ≤
        scaleInvPolySigma T m d_x d_y C δ σ ν L_G α k_G M₂ * γMax / ((T : ℝ) * (m : ℝ)) := by
      have hm_div_pos : 0 < (m : ℝ) / γMax := div_pos hm_pos hγMax_pos
      have hw_prod_eq : γMax * (T : ℝ) * ((m : ℝ) / γMax) = (T : ℝ) * (m : ℝ) := by
        field_simp [hγMax_pos.ne']
      have hD_eq : ((C + 1) + C * (1 + 4 * rBarV ν d_y (T * m) δ)) /
          ((T : ℝ) * ((m : ℝ) / γMax)) = D := by
        rw [hrv_def, ← hD_def]
        field_simp [hT_pos.ne', hm_pos.ne', hγMax_pos.ne']
      have hstep := scaleInvPolySigma_step_le hd_x hT_pos hm_pos hm_div_pos hw_prod_eq.le
        hC hσ hdm.nu_nonneg hlip.L_G_pos hα hk_G hγMax_pos hbsq_le
        (by dsimp only at hr_opt ⊢; rwa [hD_eq, hτ_def])
      rw [hD_eq] at hstep
      refine hstep.trans_eq ?_
      field_simp [hT_pos.ne', hm_pos.ne', hγMax_pos.ne']
    obtain ⟨N_F, _, hNF_sub, hNF_net_both, hNF_card⟩ :=
      exists_finset_eps_net_functionClass hΘ hlip hε_pos
    have hNF_net : ∀ f ∈ functionClass Θ fParam, ∃ f' ∈ N_F, normF (f - f') ≤ ε :=
      fun f hf ↦ let ⟨f', hf', h1, _⟩ := hNF_net_both f hf; ⟨f', hf', h1⟩
    have hcard_exp : (N_F.card : ℝ) ≤
        Real.exp ((p : ℝ) * Real.log (1 + 2 * B * (T : ℝ) * (m : ℝ))) := by
      have hdiv_eq : 1 + 2 * (L_F * Metric.diam Θ) / ε = 1 + 2 * B * (T : ℝ) * (m : ℝ) := by
        rw [hB_def, ← hε_def]; field_simp [hT_pos.ne', hm_pos.ne']
      have h1_pos : 0 < 1 + 2 * B * (T : ℝ) * (m : ℝ) :=
        add_pos_of_pos_of_nonneg zero_lt_one
          (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hB_nn) hT_pos.le) hm_pos.le)
      calc (N_F.card : ℝ) ≤ (1 + 2 * (L_F * Metric.diam Θ) / ε) ^ p := hNF_card
        _ = (1 + 2 * B * (T : ℝ) * (m : ℝ)) ^ p := by rw [hdiv_eq]
        _ = Real.exp ((p : ℝ) * Real.log (1 + 2 * B * (T : ℝ) * (m : ℝ))) := by
            rw [← Real.rpow_natCast, Real.rpow_def_of_pos h1_pos, mul_comm]
    have hcard_T_exp : (N_F.card : ℝ) ^ T ≤
        Real.exp ((p : ℝ) * (T : ℝ) * Real.log (1 + 2 * B * (T : ℝ) * (m : ℝ))) := by
      calc (N_F.card : ℝ) ^ T
          ≤ Real.exp ((p : ℝ) * Real.log (1 + 2 * B * (T : ℝ) * (m : ℝ))) ^ T :=
            pow_le_pow_left₀ (Nat.cast_nonneg _) hcard_exp T
        _ = Real.exp ((p : ℝ) * (T : ℝ) * Real.log (1 + 2 * B * (T : ℝ) * (m : ℝ))) := by
            rw [← Real.exp_nat_mul]; congr 1; ring
    have hBad_Q_le : μ.real {ω | ∃ f ∈ functionClass Θ fParam,
        2 * Bsq (functionClass Θ fParam) g fStar βPrime r_x x₁₀ μ +
          (C + 1) * wAvg T βPrime * K_G r_x * ε <
          QTerm M βPrime g fStar f x₁₀ x₁ μ C ω} ≤ 3 * δ / 8 := by
      have hprob_Q := prob_exists_QTerm_gt_le M (fun t ↦ (hβPrime_pos t).le) hσ.le hr2 hC
        hx₁₀_subG hdm.x₁_subG hdm.x₁_indep (fun i ↦ hx₁₀_def ▸ hdm.x₁_ident i ⟨0, hm⟩)
        hΘ hmom hb_kappa' hlip hn_pos (fun t _ ↦ nMin_le M t) hNF_sub hNF_net
      have hn_sample_β :
          2 * kappaVal μ (functionClass Θ fParam) fStar g x₁₀ βPrime ^ 2 * C ^ 2 / (C - 1) ^ 2 *
            (Real.log (4 / δ) + (p : ℝ) * Real.log (1 + 2 * B * (T : ℝ) * (m : ℝ))) ≤
          (nMin M : ℝ) := by rwa [hκ_eq]
      have hnet_Q := card_mul_exp_q_le_div_four hC hκ_pos hδ_pos hcard_exp hn_sample_β
      have hrad_X := exp_rBarX_tail_le hσ hd_x hm hδ_pos hδ_le hr_x_ge
      linarith only [hprob_Q, hnet_Q, hrad_X]
    have hrec_ω : ∀ ω, weightedRecoveryError βPrime g fStar (fParam (θFinal ω)) x₁₀ μ ≤
        QTerm M βPrime g fStar (fParam (θFinal ω)) x₁₀ x₁ μ C ω +
          C * ∑ t : Fin T, (γ t / ((T : ℝ) * (m : ℝ))) *
            MtTerm 2 g fStar (fTuple ω t) x₁ v t ω := fun ω ↦ by
      have hpop : weightedRecoveryError βPrime g fStar (fParam (θFinal ω)) x₁₀ μ =
          (1 / (T : ℝ)) * ∑ q ∈ M, (βPrime q.1 / (taskSampleCount M q.1 : ℝ)) *
            (∫ ω', ‖directDiff (fParam (θFinal ω)) fStar g q.1 (x₁₀ ω')‖ ^ 2 ∂μ) := by
        rw [weightedRecoveryError_def, sum_mem_eq_sum_rowSet M
          (fun t _ ↦ (βPrime t / (taskSampleCount M t : ℝ)) *
            ∫ ω', ‖directDiff (fParam (θFinal ω)) fStar g t (x₁₀ ω')‖ ^ 2 ∂μ)]
        congr 1
        refine Finset.sum_congr rfl fun t _ ↦ ?_
        have hnt : (taskSampleCount M t : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (hcnt t).ne'
        rw [Finset.sum_const, ← taskSampleCount_def, nsmul_eq_mul, ← mul_assoc,
          mul_comm (taskSampleCount M t : ℝ), div_mul_cancel₀ _ hnt]
      have hQ : QTerm M βPrime g fStar (fParam (θFinal ω)) x₁₀ x₁ μ C ω =
          (1 / (T : ℝ)) * ∑ q ∈ M, (βPrime q.1 / (taskSampleCount M q.1 : ℝ)) *
            (∫ ω', ‖directDiff (fParam (θFinal ω)) fStar g q.1 (x₁₀ ω')‖ ^ 2 ∂μ) -
          C * ((1 / (T : ℝ)) * ∑ q ∈ M, (βPrime q.1 / (taskSampleCount M q.1 : ℝ)) *
            ‖directDiff (fParam (θFinal ω)) fStar g q.1 (x₁ q.2 ω)‖ ^ 2) := by
        rw [QTerm_def]
        simp only [mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
        congr 1
        exact Finset.sum_congr rfl fun _ _ ↦ by ring
      have hemp_scaled :
          (1 / (T : ℝ)) * ∑ q ∈ M, (βPrime q.1 / (taskSampleCount M q.1 : ℝ)) *
            ‖directDiff (fParam (θFinal ω)) fStar g q.1 (x₁ q.2 ω)‖ ^ 2 ≤
          ∑ t : Fin T, (γ t / ((T : ℝ) * (m : ℝ))) *
            MtTerm 2 g fStar (fTuple ω t) x₁ v t ω := by
        have hL : (1 / (T : ℝ)) * ∑ q ∈ M, (βPrime q.1 / (taskSampleCount M q.1 : ℝ)) *
              ‖directDiff (fParam (θFinal ω)) fStar g q.1 (x₁ q.2 ω)‖ ^ 2 =
            (1 / ((T : ℝ) * (m : ℝ))) * ∑ t : Fin T, ∑ i ∈ rowSet M t,
              β t * ‖directDiff (fParam (θFinal ω)) fStar g t (x₁ i ω)‖ ^ 2 := by
          rw [sum_mem_eq_sum_rowSet M
            (fun t i ↦ (βPrime t / (taskSampleCount M t : ℝ)) *
              ‖directDiff (fParam (θFinal ω)) fStar g t (x₁ i ω)‖ ^ 2),
            Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun t _ ↦ ?_
          rw [Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          have hnt : (taskSampleCount M t : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (hcnt t).ne'
          have hb_t : βPrime t = (taskSampleCount M t : ℝ) / (m : ℝ) * β t := by
            rw [← hβPrime_def]
          rw [hb_t]
          field_simp [hT_pos.ne', hm_pos.ne', hnt]
        have hR : (1 / ((T : ℝ) * (m : ℝ))) * ∑ t : Fin T, (4 : ℝ) ^ (T - 1 - t.1) * β t *
              MtTerm 2 g fStar (fTuple ω t) x₁ v t ω =
            ∑ t : Fin T, (γ t / ((T : ℝ) * (m : ℝ))) *
              MtTerm 2 g fStar (fTuple ω t) x₁ v t ω := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun t _ ↦ ?_
          have hg_t : γ t = (4 : ℝ) ^ (T - 1 - t.1) * β t := by rw [← hγ_def]
          rw [hg_t]; ring
        rw [hL, ← hR]
        exact mul_le_mul_of_nonneg_left (hemp ω)
          (one_div_nonneg.mpr (mul_nonneg hT_pos.le hm_pos.le))
      have hC_emp := mul_le_mul_of_nonneg_left hemp_scaled hC_pos.le
      linarith only [hpop, hQ, hC_emp]
    have hpop_tm : ∀ ω,
        ∑ t : Fin T, (taskSampleCount M t : ℝ) * β t *
            (∫ ω', ‖directDiff (fParam (θFinal ω)) fStar g t (x₁₀ ω')‖ ^ 2 ∂μ) =
          ((T : ℝ) * (m : ℝ)) *
            weightedRecoveryError βPrime g fStar (fParam (θFinal ω)) x₁₀ μ := fun ω ↦ by
      rw [weightedRecoveryError_def, ← mul_assoc,
        show (T : ℝ) * (m : ℝ) * (1 / (T : ℝ)) = (m : ℝ) by field_simp [hT_pos.ne'],
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      have hb_t : βPrime t = (taskSampleCount M t : ℝ) / (m : ℝ) * β t := by rw [← hβPrime_def]
      rw [hb_t]
      field_simp [hm_pos.ne']
    rcases eq_or_lt_of_le hdm.nu_nonneg with hν0 | hν_pos
    · symm at hν0
      have hBad_V0_zero := measureReal_exists_noise_ne_zero_eq_zero hdm hν0
      refine one_sub_le_measureReal_of_compl_le ?_
      have hsub_bad : ({ω | ∑ t : Fin T, (taskSampleCount M t : ℝ) * β t *
            (∫ ω', ‖directDiff (fParam (θFinal ω)) fStar g t (x₁₀ ω')‖ ^ 2 ∂μ) ≤ RawBnd})ᶜ ⊆
          {ω | ∃ f ∈ functionClass Θ fParam,
            2 * Bsq (functionClass Θ fParam) g fStar βPrime r_x x₁₀ μ +
              (C + 1) * wAvg T βPrime * K_G r_x * ε < QTerm M βPrime g fStar f x₁₀ x₁ μ C ω} ∪
          {ω | ∃ (t : Fin T) (i : Fin m), v t i ω ≠ 0} := fun ω hω ↦ by
        by_contra hnot
        have hω' : RawBnd < ∑ t : Fin T, (taskSampleCount M t : ℝ) * β t *
            (∫ ω', ‖directDiff (fParam (θFinal ω)) fStar g t (x₁₀ ω')‖ ^ 2 ∂μ) := not_le.mp hω
        simp only [Set.mem_union, not_or, Set.mem_ofPred, not_exists, not_and,
          not_lt, Classical.not_not] at hnot
        obtain ⟨hQ_le, hv_zero⟩ := hnot
        have hfFinal_mem : fParam (θFinal ω) ∈ functionClass Θ fParam :=
          (mem_functionClass).mpr ⟨θFinal ω, hθFinal ω, rfl⟩
        have hQ_hat := hQ_le (fParam (θFinal ω)) hfFinal_mem
        have hMt_nonpos : ∑ t : Fin T, (γ t / ((T : ℝ) * (m : ℝ))) *
            MtTerm 2 g fStar (fTuple ω t) x₁ v t ω ≤ 0 := by
          refine Finset.sum_nonpos fun t _ ↦ mul_nonpos_of_nonneg_of_nonpos
            (div_nonneg (hγ_pos t).le (mul_nonneg hT_pos.le hm_pos.le)) ?_
          rw [MtTerm_def]
          refine Finset.sum_nonpos fun i _ ↦ ?_
          rw [hv_zero t i, inner_zero_left, mul_zero, zero_sub]
          have hsq_nn := sq_nonneg ‖directDiff (fTuple ω t) fStar g t (x₁ i ω)‖
          linarith only [hsq_nn]
        have hD_ge : (C + 1) * wAvg T βPrime * K_G r_x * ε ≤ D * K_G r_x := by
          have hKG_nn := hlip.K_G_nonneg r_x (by linarith only [hσ, hr2])
          have hle1 : (C + 1) * wAvg T βPrime * ε ≤ D := by
            rw [← hD_def, ← hε_def]
            calc (C + 1) * wAvg T βPrime * (1 / ((T : ℝ) * (m : ℝ)))
                ≤ (C + 1) * γMax * (1 / ((T : ℝ) * (m : ℝ))) :=
                  mul_le_mul_of_nonneg_right
                    (mul_le_mul_of_nonneg_left hwAvg_βPrime_le (by linarith only [hC_pos]))
                    (one_div_nonneg.mpr (mul_nonneg hT_pos.le hm_pos.le))
              _ = (C + 1) * γMax / ((T : ℝ) * (m : ℝ)) := by ring
              _ ≤ ((C + 1) + C * (1 + 4 * r_v)) * γMax / ((T : ℝ) * (m : ℝ)) :=
                  div_le_div_of_nonneg_right
                    (mul_le_mul_of_nonneg_right (by nlinarith only [hC_pos, hrv_nn]) hγMax_pos.le)
                    (mul_nonneg hT_pos.le hm_pos.le)
          calc (C + 1) * wAvg T βPrime * K_G r_x * ε
              = ((C + 1) * wAvg T βPrime * ε) * K_G r_x := by ring
            _ ≤ D * K_G r_x := mul_le_mul_of_nonneg_right hle1 hKG_nn
        have hw_err : weightedRecoveryError βPrime g fStar (fParam (θFinal ω)) x₁₀ μ ≤
            RawBnd / ((T : ℝ) * (m : ℝ)) := by
          have hCMt := mul_nonpos_of_nonneg_of_nonpos hC_pos.le hMt_nonpos
          have hrw : RawBnd / ((T : ℝ) * (m : ℝ)) =
              scaleInvPolySigma T m d_x d_y C δ σ 0 L_G α k_G M₂ * γMax /
                ((T : ℝ) * (m : ℝ)) := by
            rw [← hRawBnd_def, hν0]; ring
          rw [hrw]; rw [hν0] at hpoly_bound
          have hrec_here := hrec_ω ω
          linarith only [hrec_here, hQ_hat, hCMt, hD_ge, hpoly_bound]
        have hmul := mul_le_mul_of_nonneg_left hw_err (mul_nonneg hT_pos.le hm_pos.le)
        rw [← hpop_tm ω, mul_div_cancel₀ _ (mul_pos hT_pos hm_pos).ne'] at hmul
        linarith only [hω', hmul]
      calc μ.real ({ω | ∑ t : Fin T, (taskSampleCount M t : ℝ) * β t *
              (∫ ω', ‖directDiff (fParam (θFinal ω)) fStar g t (x₁₀ ω')‖ ^ 2 ∂μ) ≤ RawBnd})ᶜ
          ≤ μ.real ({ω | ∃ f ∈ functionClass Θ fParam,
              2 * Bsq (functionClass Θ fParam) g fStar βPrime r_x x₁₀ μ +
                (C + 1) * wAvg T βPrime * K_G r_x * ε < QTerm M βPrime g fStar f x₁₀ x₁ μ C ω} ∪
              {ω | ∃ (t : Fin T) (i : Fin m), v t i ω ≠ 0}) := measureReal_mono hsub_bad
        _ ≤ μ.real {ω | ∃ f ∈ functionClass Θ fParam,
              2 * Bsq (functionClass Θ fParam) g fStar βPrime r_x x₁₀ μ +
                (C + 1) * wAvg T βPrime * K_G r_x * ε < QTerm M βPrime g fStar f x₁₀ x₁ μ C ω} +
            μ.real {ω | ∃ (t : Fin T) (i : Fin m), v t i ω ≠ 0} := measureReal_union_le _ _
        _ ≤ δ := by linarith only [hBad_Q_le, hBad_V0_zero, hδ_pos]
    · obtain ⟨L₀, hL₀_def⟩ :
          ∃ v, (p : ℝ) * (T : ℝ) * Real.log (1 + 2 * B * (T : ℝ) * (m : ℝ)) = v := ⟨_, rfl⟩
      have hlog4_pos : 0 < Real.log (4 / δ) :=
        Real.log_pos (by rw [one_lt_div hδ_pos]; linarith only [hδ_le])
      have hlogB_nn : 0 ≤ Real.log (1 + 2 * B * (T : ℝ) * (m : ℝ)) :=
        Real.log_nonneg (le_add_of_nonneg_right
          (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hB_nn) hT_pos.le) hm_pos.le))
      have hL₀_nn : 0 ≤ L₀ :=
        hL₀_def ▸ mul_nonneg (mul_nonneg (Nat.cast_nonneg p) hT_pos.le) hlogB_nn
      obtain ⟨u_M, hu_M_def⟩ :
          ∃ v, 16 * ν ^ 2 * (Real.log (4 / δ) + L₀) * γMax / ((T : ℝ) * (m : ℝ)) = v := ⟨_, rfl⟩
      have hu_M_pos : 0 < u_M := hu_M_def ▸
        div_pos (mul_pos (mul_pos (mul_pos (by norm_num) (sq_pos_of_pos hν_pos))
          (add_pos_of_pos_of_nonneg hlog4_pos hL₀_nn)) hγMax_pos) (mul_pos hT_pos hm_pos)
      have hrv_gt : 2 * ν * Real.sqrt (d_y : ℝ) < r_v :=
        hrv_def ▸ two_nu_sqrt_lt_rBarV hν_pos d_y (T * m) hδ_pos hδ_le
      have hmEff_eq : (Finset.univ.inf' ⟨⟨0, hT⟩, Finset.mem_univ _⟩ fun t ↦ (m : ℝ) / γ t) =
          (m : ℝ) / γMax := by
        refine le_antisymm ?_ ?_
        · obtain ⟨t_max, _, ht_max⟩ :=
            Finset.exists_mem_eq_sup' ⟨⟨0, hT⟩, Finset.mem_univ _⟩ γ
          calc (Finset.univ.inf' ⟨⟨0, hT⟩, Finset.mem_univ _⟩ fun t ↦ (m : ℝ) / γ t)
              ≤ (m : ℝ) / γ t_max := Finset.inf'_le _ (Finset.mem_univ t_max)
            _ = (m : ℝ) / γMax := by rw [← ht_max, hγMax_def]
        · refine Finset.le_inf' _ _ fun t _ ↦ div_le_div_of_nonneg_left hm_pos.le (hγ_pos t)
            (hγMax_def ▸ Finset.le_sup' γ (Finset.mem_univ t))
      have hBad_Mt_le : μ.real {ω |
          ∃ fTup : Fin T → EuclideanSpace ℝ (Fin d_x) → EuclideanSpace ℝ (Fin d_y),
            (∀ t, fTup t ∈ functionClass Θ fParam) ∧
            wAvg T γ * K_G r_x * ε * (1 + 4 * r_v) + u_M / 2 <
              ∑ t : Fin T, (γ t / ((T : ℝ) * (m : ℝ))) *
                MtTerm 2 g fStar (fTup t) x₁ v t ω} ≤ 5 * δ / 8 := by
        have hprob_Mt := prob_exists_tuple_sum_MtTerm_div_m_gt_le hT hm hγ_pos hdm
          hmom.directDiff_meas hlip hr2 hrv_gt hu_M_pos hNF_sub hNF_net
        have hnet_Mt : (N_F.card : ℝ) ^ T *
            Real.exp (-u_M * ((T : ℝ) / (16 * ν ^ 2)) *
              (Finset.univ.inf' ⟨⟨0, hT⟩, Finset.mem_univ _⟩ fun t ↦ (m : ℝ) / γ t)) ≤ δ / 4 := by
          rw [hmEff_eq]
          have hu_eq : u_M =
              16 * ν ^ 2 * (Real.log (4 / δ) + L₀) / ((T : ℝ) * ((m : ℝ) / γMax)) := by
            rw [← hu_M_def]
            field_simp [hT_pos.ne', hm_pos.ne', hγMax_pos.ne']
          rw [hu_eq]
          exact card_mul_exp_m_le_div (by norm_num) hδ_pos hν_pos hT_pos
            (div_pos hm_pos hγMax_pos) (hL₀_def ▸ hcard_T_exp)
        have hrad_X := exp_rBarX_tail_le hσ hd_x hm hδ_pos hδ_le hr_x_ge
        have hrad_V : ((T * m : ℕ) : ℝ) *
            Real.exp (-(r_v - 2 * ν * Real.sqrt (d_y : ℝ)) ^ 2 / (128 * ν ^ 2)) ≤ δ / 4 :=
          hrv_def ▸ exp_rBarV_tail_le hν_pos d_y (T * m) hδ_pos hδ_le
        linarith only [hprob_Mt, hnet_Mt, hrad_X, hrad_V]
      refine one_sub_le_measureReal_of_compl_le ?_
      have hsub_bad : ({ω | ∑ t : Fin T, (taskSampleCount M t : ℝ) * β t *
            (∫ ω', ‖directDiff (fParam (θFinal ω)) fStar g t (x₁₀ ω')‖ ^ 2 ∂μ) ≤ RawBnd})ᶜ ⊆
          {ω | ∃ f ∈ functionClass Θ fParam,
            2 * Bsq (functionClass Θ fParam) g fStar βPrime r_x x₁₀ μ +
              (C + 1) * wAvg T βPrime * K_G r_x * ε < QTerm M βPrime g fStar f x₁₀ x₁ μ C ω} ∪
          {ω | ∃ fTup : Fin T → EuclideanSpace ℝ (Fin d_x) → EuclideanSpace ℝ (Fin d_y),
            (∀ t, fTup t ∈ functionClass Θ fParam) ∧
            wAvg T γ * K_G r_x * ε * (1 + 4 * r_v) + u_M / 2 <
              ∑ t : Fin T, (γ t / ((T : ℝ) * (m : ℝ))) *
                MtTerm 2 g fStar (fTup t) x₁ v t ω} := fun ω hω ↦ by
        by_contra hnot
        have hω' : RawBnd < ∑ t : Fin T, (taskSampleCount M t : ℝ) * β t *
            (∫ ω', ‖directDiff (fParam (θFinal ω)) fStar g t (x₁₀ ω')‖ ^ 2 ∂μ) := not_le.mp hω
        simp only [Set.mem_union, not_or, Set.mem_ofPred, not_exists, not_and, not_lt] at hnot
        obtain ⟨hQ_le, hMt_le⟩ := hnot
        have hfFinal_mem : fParam (θFinal ω) ∈ functionClass Θ fParam :=
          (mem_functionClass).mpr ⟨θFinal ω, hθFinal ω, rfl⟩
        have hQ_hat := hQ_le (fParam (θFinal ω)) hfFinal_mem
        have hMt_hat := mul_le_mul_of_nonneg_left (hMt_le (fTuple ω) (hfTuple ω)) hC_pos.le
        have hcomb_D : (C + 1) * wAvg T βPrime * K_G r_x * ε +
            C * (wAvg T γ * K_G r_x * ε * (1 + 4 * r_v)) ≤ D * K_G r_x := by
          have hKG_nn := hlip.K_G_nonneg r_x (by linarith only [hσ, hr2])
          have h1 : (C + 1) * wAvg T βPrime + C * (wAvg T γ * (1 + 4 * r_v)) ≤
              ((C + 1) + C * (1 + 4 * r_v)) * γMax := by
            calc (C + 1) * wAvg T βPrime + C * (wAvg T γ * (1 + 4 * r_v))
                ≤ (C + 1) * γMax + C * (γMax * (1 + 4 * r_v)) :=
                  add_le_add (mul_le_mul_of_nonneg_left hwAvg_βPrime_le (by linarith only [hC_pos]))
                    (mul_le_mul_of_nonneg_left
                      (mul_le_mul_of_nonneg_right hwAvg_γ_le (by linarith only [hrv_nn])) hC_pos.le)
              _ = ((C + 1) + C * (1 + 4 * r_v)) * γMax := by ring
          calc (C + 1) * wAvg T βPrime * K_G r_x * ε +
                C * (wAvg T γ * K_G r_x * ε * (1 + 4 * r_v))
              = ((C + 1) * wAvg T βPrime + C * (wAvg T γ * (1 + 4 * r_v))) * ε * K_G r_x := by
                ring
            _ ≤ (((C + 1) + C * (1 + 4 * r_v)) * γMax) * ε * K_G r_x :=
                mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_right h1 hε_pos.le) hKG_nn
            _ = D * K_G r_x := by rw [← hD_def, ← hε_def]; ring
        have hw_err : weightedRecoveryError βPrime g fStar (fParam (θFinal ω)) x₁₀ μ ≤
            RawBnd / ((T : ℝ) * (m : ℝ)) := by
          have hnoise_eq : C * (u_M / 2) =
              8 * C * ν ^ 2 *
                ((p : ℝ) * (T : ℝ) * Real.log (1 + 2 * B * (T : ℝ) * (m : ℝ)) +
                  Real.log (4 / δ)) * γMax / ((T : ℝ) * (m : ℝ)) := by
            rw [← hu_M_def, ← hL₀_def]
            field_simp [hT_pos.ne', hm_pos.ne']
            ring
          have hraw_div : RawBnd / ((T : ℝ) * (m : ℝ)) =
              8 * C * ν ^ 2 *
                ((p : ℝ) * (T : ℝ) * Real.log (1 + 2 * B * (T : ℝ) * (m : ℝ)) +
                  Real.log (4 / δ)) * γMax / ((T : ℝ) * (m : ℝ)) +
              scaleInvPolySigma T m d_x d_y C δ σ ν L_G α k_G M₂ * γMax /
                ((T : ℝ) * (m : ℝ)) := by
            rw [← hRawBnd_def]; ring
          have hCM_expand : C * (wAvg T γ * K_G r_x * ε * (1 + 4 * r_v) + u_M / 2) =
              C * (wAvg T γ * K_G r_x * ε * (1 + 4 * r_v)) + C * (u_M / 2) := by ring
          have hrec_here := hrec_ω ω
          linarith only [hrec_here, hQ_hat, hMt_hat, hCM_expand, hcomb_D, hpoly_bound,
            hnoise_eq, hraw_div]
        have hmul := mul_le_mul_of_nonneg_left hw_err (mul_nonneg hT_pos.le hm_pos.le)
        rw [← hpop_tm ω, mul_div_cancel₀ _ (mul_pos hT_pos hm_pos).ne'] at hmul
        linarith only [hω', hmul]
      calc μ.real ({ω | ∑ t : Fin T, (taskSampleCount M t : ℝ) * β t *
              (∫ ω', ‖directDiff (fParam (θFinal ω)) fStar g t (x₁₀ ω')‖ ^ 2 ∂μ) ≤ RawBnd})ᶜ
          ≤ μ.real ({ω | ∃ f ∈ functionClass Θ fParam,
              2 * Bsq (functionClass Θ fParam) g fStar βPrime r_x x₁₀ μ +
                (C + 1) * wAvg T βPrime * K_G r_x * ε < QTerm M βPrime g fStar f x₁₀ x₁ μ C ω} ∪
              {ω | ∃ fTup : Fin T → EuclideanSpace ℝ (Fin d_x) → EuclideanSpace ℝ (Fin d_y),
                (∀ t, fTup t ∈ functionClass Θ fParam) ∧
                wAvg T γ * K_G r_x * ε * (1 + 4 * r_v) + u_M / 2 <
                  ∑ t : Fin T, (γ t / ((T : ℝ) * (m : ℝ))) *
                    MtTerm 2 g fStar (fTup t) x₁ v t ω}) := measureReal_mono hsub_bad
        _ ≤ μ.real {ω | ∃ f ∈ functionClass Θ fParam,
              2 * Bsq (functionClass Θ fParam) g fStar βPrime r_x x₁₀ μ +
                (C + 1) * wAvg T βPrime * K_G r_x * ε < QTerm M βPrime g fStar f x₁₀ x₁ μ C ω} +
            μ.real {ω | ∃ fTup : Fin T → EuclideanSpace ℝ (Fin d_x) → EuclideanSpace ℝ (Fin d_y),
              (∀ t, fTup t ∈ functionClass Θ fParam) ∧
              wAvg T γ * K_G r_x * ε * (1 + 4 * r_v) + u_M / 2 <
                ∑ t : Fin T, (γ t / ((T : ℝ) * (m : ℝ))) *
                  MtTerm 2 g fStar (fTup t) x₁ v t ω} := measureReal_union_le _ _
        _ ≤ δ := by linarith only [hBad_Q_le, hBad_Mt_le]
  · have hall_eq : ∀ f ∈ functionClass Θ fParam, f = fStar := fun f hf ↦ by
      by_contra hne; exact htriv ⟨f, hf, hne⟩
    have hsum_zero : ∑ t : Fin T, (taskSampleCount M t : ℝ) * β t *
        (∫ ω', ‖directDiff fStar fStar g t (x₁₀ ω')‖ ^ 2 ∂μ) = 0 := by
      simp [directDiff_self]
    have huniv : {ω | ∑ t : Fin T, (taskSampleCount M t : ℝ) * β t *
        (∫ ω', ‖directDiff (fParam (θFinal ω)) fStar g t (x₁₀ ω')‖ ^ 2 ∂μ) ≤ RawBnd} =
        Set.univ := by
      ext ω
      simp only [Set.mem_ofPred, Set.mem_univ, iff_true]
      have hfeq : fParam (θFinal ω) = fStar :=
        hall_eq _ ((mem_functionClass).mpr ⟨θFinal ω, hθFinal ω, rfl⟩)
      rw [hfeq, hsum_zero]
      exact hRawBnd_nn
    rw [huniv, probReal_univ]
    linarith only [hδ_pos]

private lemma distillPrev_raw_bound {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω]
    {d_x d_y p T m : ℕ} (hT : 0 < T) (hm : 0 < m) (hd_x : 0 < d_x)
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    (M : Finset (Fin T × Fin m)) {β : Fin T → ℝ} (hβ : ∀ t, 0 < β t) (hn_pos : 0 < nMin M)
    {Θ : Set (EuclideanSpace ℝ (Fin p))}
    {fParam : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin d_x) → EuclideanSpace ℝ (Fin d_y)}
    {fStar : EuclideanSpace ℝ (Fin d_x) → EuclideanSpace ℝ (Fin d_y)}
    {g : ∀ t : Fin T, (Fin t.1 → EuclideanSpace ℝ (Fin d_x)) → EuclideanSpace ℝ (Fin d_x)}
    {normF : (EuclideanSpace ℝ (Fin d_x) → EuclideanSpace ℝ (Fin d_y)) → ℝ}
    {L_F L_G σ ν α k_G C δ : ℝ} {K_G : ℝ → ℝ}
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
    {θHat : Ω → Fin T → EuclideanSpace ℝ (Fin p)}
    (hmin : ∀ ω (k : Fin T), IsGlobalMinimizer
      (distillPrevObj M β fParam
        (fun t i ↦ trajMap g t (x₁ i ω))
        (fun t i ↦ fStar (trajMap g t (x₁ i ω)) + v t i ω)
        (θHat ω ⟨k.1 - 1, lt_of_le_of_lt (Nat.sub_le k.1 1) k.2⟩) k) Θ (θHat ω k)) :
    1 - δ ≤ μ.real {ω |
      ∑ t : Fin T, (taskSampleCount M t : ℝ) * β t *
          (∫ ω', ‖directDiff (fParam (θHat ω ⟨T - 1, Nat.sub_lt hT Nat.one_pos⟩))
            fStar g t (x₁ ⟨0, hm⟩ ω')‖ ^ 2 ∂μ) ≤
        (8 * C * ν ^ 2 *
            ((p : ℝ) * (T : ℝ) *
              Real.log (1 + 2 * (L_F * Metric.diam Θ) * (T : ℝ) * (m : ℝ)) +
              Real.log (4 / δ)) +
          scaleInvPolySigma T m d_x d_y C δ σ ν L_G α k_G
            (M2Val μ (functionClass Θ fParam) fStar g (x₁ ⟨0, hm⟩) (fun _ ↦ 1))) *
          Finset.univ.sup' ⟨⟨0, hT⟩, Finset.mem_univ _⟩
            (fun t : Fin T ↦ (4 : ℝ) ^ (T - 1 - t.1) * β t)} := by
  obtain ⟨θStar, hθStar, hfStar⟩ := hΘ.realizable
  exact regularization_core_bound hT hm hd_x M hβ hn_pos hσ hα hk_G hC hδ_pos hδ_le
    hdm hΘ hmom hb_kappa hlip hKG_growth hn_sample
    (θFinal := fun ω ↦ θHat ω ⟨T - 1, Nat.sub_lt hT Nat.one_pos⟩)
    (fTuple := fun ω t ↦ fParam (θHat ω t))
    (fun ω ↦ ((isGlobalMinimizer_def _ _ _).mp (hmin ω _)).1)
    (fun ω t ↦ (mem_functionClass).mpr
      ⟨θHat ω t, ((isGlobalMinimizer_def _ _ _).mp (hmin ω t)).1, rfl⟩)
    (fun ω ↦ distillPrev_empirical_bound hT M β (fun t ↦ (hβ t).le) Θ fParam fStar g x₁
      (fun t i ↦ trajMap g t (x₁ i ω)) v
      (fun t i ↦ fStar (trajMap g t (x₁ i ω)) + v t i ω)
      (θHat ω) θStar ω (hmin ω) hθStar hfStar (fun _ _ ↦ rfl) (fun _ _ ↦ rfl))

private lemma distillTask_raw_bound {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω]
    {d_x d_y p T m : ℕ} (hT : 0 < T) (hm : 0 < m) (hd_x : 0 < d_x)
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    (M : Finset (Fin T × Fin m)) {β : Fin T → ℝ} (hβ : ∀ t, 0 < β t) (hn_pos : 0 < nMin M)
    {Θ : Set (EuclideanSpace ℝ (Fin p))}
    {fParam : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin d_x) → EuclideanSpace ℝ (Fin d_y)}
    {fStar : EuclideanSpace ℝ (Fin d_x) → EuclideanSpace ℝ (Fin d_y)}
    {g : ∀ t : Fin T, (Fin t.1 → EuclideanSpace ℝ (Fin d_x)) → EuclideanSpace ℝ (Fin d_x)}
    {normF : (EuclideanSpace ℝ (Fin d_x) → EuclideanSpace ℝ (Fin d_y)) → ℝ}
    {L_F L_G σ ν α k_G C δ : ℝ} {K_G : ℝ → ℝ}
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
    {θHat : Ω → Fin T → EuclideanSpace ℝ (Fin p)}
    (hmin : ∀ ω (k : Fin T), IsGlobalMinimizer
      (distillTaskObj M β fParam
        (fun t i ↦ trajMap g t (x₁ i ω))
        (fun t i ↦ fStar (trajMap g t (x₁ i ω)) + v t i ω)
        (θHat ω) k) Θ (θHat ω k)) :
    1 - δ ≤ μ.real {ω |
      ∑ t : Fin T, (taskSampleCount M t : ℝ) * β t *
          (∫ ω', ‖directDiff (fParam (θHat ω ⟨T - 1, Nat.sub_lt hT Nat.one_pos⟩))
            fStar g t (x₁ ⟨0, hm⟩ ω')‖ ^ 2 ∂μ) ≤
        (8 * C * ν ^ 2 *
            ((p : ℝ) * (T : ℝ) *
              Real.log (1 + 2 * (L_F * Metric.diam Θ) * (T : ℝ) * (m : ℝ)) +
              Real.log (4 / δ)) +
          scaleInvPolySigma T m d_x d_y C δ σ ν L_G α k_G
            (M2Val μ (functionClass Θ fParam) fStar g (x₁ ⟨0, hm⟩) (fun _ ↦ 1))) *
          Finset.univ.sup' ⟨⟨0, hT⟩, Finset.mem_univ _⟩
            (fun t : Fin T ↦ (4 : ℝ) ^ (T - 1 - t.1) * β t)} := by
  classical
  obtain ⟨θStar, hθStar, hfStar⟩ := hΘ.realizable
  have hfStar_mem : fStar ∈ functionClass Θ fParam :=
    (mem_functionClass).mpr ⟨θStar, hθStar, hfStar⟩
  exact regularization_core_bound hT hm hd_x M hβ hn_pos hσ hα hk_G hC hδ_pos hδ_le
    hdm hΘ hmom hb_kappa hlip hKG_growth hn_sample
    (θFinal := fun ω ↦ θHat ω ⟨T - 1, Nat.sub_lt hT Nat.one_pos⟩)
    (fTuple := fun ω t ↦
      if 0 ≤ MtTerm 2 g fStar (fParam (θHat ω t)) x₁ v t ω then fParam (θHat ω t) else fStar)
    (fun ω ↦ ((isGlobalMinimizer_def _ _ _).mp (hmin ω _)).1)
    (fun ω t ↦ by
      split_ifs
      · exact (mem_functionClass).mpr
          ⟨θHat ω t, ((isGlobalMinimizer_def _ _ _).mp (hmin ω t)).1, rfl⟩
      · exact hfStar_mem)
    (fun ω ↦ distillTask_empirical_bound hT M β (fun t ↦ (hβ t).le) Θ fParam fStar g x₁
      (fun t i ↦ trajMap g t (x₁ i ω)) v
      (fun t i ↦ fStar (trajMap g t (x₁ i ω)) + v t i ω)
      (θHat ω) θStar ω (hmin ω) hθStar hfStar (fun _ _ ↦ rfl) (fun _ _ ↦ rfl))

private lemma scale_by_nSum_of_raw {Ω : Type*} [MeasurableSpace Ω]
    {T m : ℕ} (hT : 0 < T) {μ : Measure Ω} [IsProbabilityMeasure μ]
    (M : Finset (Fin T × Fin m)) (hn_pos : 0 < nMin M)
    {A : Ω → ℝ} {B δ : ℝ}
    (hraw : 1 - δ ≤ μ.real {ω | A ω ≤ B}) :
    let nSum := ∑ t : Fin T, (taskSampleCount M t : ℝ)
    1 - δ ≤ μ.real {ω | A ω / nSum ≤ B / nSum} := by
  dsimp only
  have hnSum_pos : 0 < ∑ t : Fin T, (taskSampleCount M t : ℝ) := by
    refine lt_of_lt_of_le ?_ (Finset.single_le_sum
      (fun t _ ↦ Nat.cast_nonneg (taskSampleCount M t)) (Finset.mem_univ ⟨0, hT⟩))
    exact Nat.cast_pos.mpr (lt_of_lt_of_le hn_pos (nMin_le M ⟨0, hT⟩))
  exact hraw.trans (measureReal_mono fun _ hω ↦ div_le_div_of_nonneg_right hω hnSum_pos.le)

private lemma scale_by_wSum_of_distillBeta {Ω : Type*} [MeasurableSpace Ω]
    {T m : ℕ} (hT : 0 < T) {μ : Measure Ω} [IsProbabilityMeasure μ]
    (M : Finset (Fin T × Fin m)) (hn_pos : 0 < nMin M)
    {E : Ω → Fin T → ℝ} {ν2 L P δ : ℝ}
    (hraw : 1 - δ ≤ μ.real {ω |
      ∑ t : Fin T, (taskSampleCount M t : ℝ) * distillBeta T t * E ω t ≤
        (8 * (2 : ℝ) * ν2 * L + P) *
          Finset.univ.sup' ⟨⟨0, hT⟩, Finset.mem_univ _⟩
            (fun t : Fin T ↦ (4 : ℝ) ^ (T - 1 - t.1) * distillBeta T t)}) :
    let wSum := ∑ t : Fin T, distillBeta T t * (taskSampleCount M t : ℝ)
    1 - δ ≤ μ.real {ω |
      (∑ t : Fin T, (distillBeta T t * (taskSampleCount M t : ℝ) / wSum) * E ω t) ≤
        (16 * ν2 * L + P) / wSum} := by
  dsimp only
  obtain ⟨wSum, hwSum_def⟩ :
      ∃ v, (∑ t : Fin T, distillBeta T t * (taskSampleCount M t : ℝ)) = v := ⟨_, rfl⟩
  rw [hwSum_def]
  have hwSum_pos : 0 < wSum := by
    rw [← hwSum_def]
    refine lt_of_lt_of_le ?_ (Finset.single_le_sum
      (fun t _ ↦ mul_nonneg (distillBeta_pos T t).le (Nat.cast_nonneg _))
      (Finset.mem_univ ⟨0, hT⟩))
    exact mul_pos (distillBeta_pos T ⟨0, hT⟩)
      (Nat.cast_pos.mpr (lt_of_lt_of_le hn_pos (nMin_le M ⟨0, hT⟩)))
  have hγMax_one : (Finset.univ.sup' ⟨⟨0, hT⟩, Finset.mem_univ _⟩
      fun t : Fin T ↦ (4 : ℝ) ^ (T - 1 - t.1) * distillBeta T t) = 1 := by
    simp_rw [four_pow_mul_distillBeta]
    exact Finset.sup'_const _ _
  refine hraw.trans (measureReal_mono fun ω hω ↦ ?_)
  change _ ≤ _ at hω ⊢
  rw [hγMax_one, mul_one] at hω
  have hdiv := div_le_div_of_nonneg_right hω hwSum_pos.le
  refine (le_of_eq ?_).trans (hdiv.trans_eq (by ring))
  rw [Finset.sum_div]
  exact Finset.sum_congr rfl fun t _ ↦ by ring

/-- **Full Version of Theorem 2 for `eq:obj-distill1`** (`theorem:regularization-full`):
data-dependent knowledge distillation matching `f_θ` against `f_{\hat{θ}_{T-1}}`. -/
theorem theorem_regularization_full_prev {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω]
    {d_x d_y p T m : ℕ} (hT : 0 < T) (hm : 0 < m) (hd_x : 0 < d_x)
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    (M : Finset (Fin T × Fin m)) {β : Fin T → ℝ} (hβ : ∀ t, 0 < β t) (hn_pos : 0 < nMin M)
    {Θ : Set (EuclideanSpace ℝ (Fin p))}
    {fParam : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin d_x) → EuclideanSpace ℝ (Fin d_y)}
    {fStar : EuclideanSpace ℝ (Fin d_x) → EuclideanSpace ℝ (Fin d_y)}
    {g : ∀ t : Fin T, (Fin t.1 → EuclideanSpace ℝ (Fin d_x)) → EuclideanSpace ℝ (Fin d_x)}
    {normF : (EuclideanSpace ℝ (Fin d_x) → EuclideanSpace ℝ (Fin d_y)) → ℝ}
    {L_F L_G σ ν α k_G C δ : ℝ} {K_G : ℝ → ℝ}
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
    {θHat : Ω → Fin T → EuclideanSpace ℝ (Fin p)}
    (hmin : ∀ ω (k : Fin T), IsGlobalMinimizer
      (distillPrevObj M β fParam
        (fun t i ↦ trajMap g t (x₁ i ω))
        (fun t i ↦ fStar (trajMap g t (x₁ i ω)) + v t i ω)
        (θHat ω ⟨k.1 - 1, lt_of_le_of_lt (Nat.sub_le k.1 1) k.2⟩) k) Θ (θHat ω k)) :
    let x₁₀ := x₁ ⟨0, hm⟩
    let M₂ := M2Val μ (functionClass Θ fParam) fStar g x₁₀ (fun _ ↦ 1)
    let γMax := Finset.univ.sup' ⟨⟨0, hT⟩, Finset.mem_univ _⟩
      (fun t : Fin T ↦ (4 : ℝ) ^ (T - 1 - t.1) * β t)
    let nSum := ∑ t : Fin T, (taskSampleCount M t : ℝ)
    1 - δ ≤ μ.real {ω |
      (∑ t : Fin T, (taskSampleCount M t : ℝ) * β t *
          (∫ ω', ‖directDiff (fParam (θHat ω ⟨T - 1, Nat.sub_lt hT Nat.one_pos⟩))
            fStar g t (x₁₀ ω')‖ ^ 2 ∂μ)) / nSum ≤
        ((8 * C * ν ^ 2 *
            ((p : ℝ) * (T : ℝ) *
              Real.log (1 + 2 * (L_F * Metric.diam Θ) * (T : ℝ) * (m : ℝ)) +
              Real.log (4 / δ)) +
          scaleInvPolySigma T m d_x d_y C δ σ ν L_G α k_G M₂) * γMax) / nSum} :=
  scale_by_nSum_of_raw hT M hn_pos
    (distillPrev_raw_bound hT hm hd_x M hβ hn_pos hσ hα hk_G hC hδ_pos hδ_le
      hdm hΘ hmom hb_kappa hlip hKG_growth hn_sample hmin)

/-- **Full Version of Theorem 2 for `eq:obj-distill2`** (`theorem:regularization-full`):
data-dependent knowledge distillation matching `f_θ` against `f_{\hat{θ}_t}` on each past task. -/
theorem theorem_regularization_full_task {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω]
    {d_x d_y p T m : ℕ} (hT : 0 < T) (hm : 0 < m) (hd_x : 0 < d_x)
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    (M : Finset (Fin T × Fin m)) {β : Fin T → ℝ} (hβ : ∀ t, 0 < β t) (hn_pos : 0 < nMin M)
    {Θ : Set (EuclideanSpace ℝ (Fin p))}
    {fParam : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin d_x) → EuclideanSpace ℝ (Fin d_y)}
    {fStar : EuclideanSpace ℝ (Fin d_x) → EuclideanSpace ℝ (Fin d_y)}
    {g : ∀ t : Fin T, (Fin t.1 → EuclideanSpace ℝ (Fin d_x)) → EuclideanSpace ℝ (Fin d_x)}
    {normF : (EuclideanSpace ℝ (Fin d_x) → EuclideanSpace ℝ (Fin d_y)) → ℝ}
    {L_F L_G σ ν α k_G C δ : ℝ} {K_G : ℝ → ℝ}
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
    {θHat : Ω → Fin T → EuclideanSpace ℝ (Fin p)}
    (hmin : ∀ ω (k : Fin T), IsGlobalMinimizer
      (distillTaskObj M β fParam
        (fun t i ↦ trajMap g t (x₁ i ω))
        (fun t i ↦ fStar (trajMap g t (x₁ i ω)) + v t i ω)
        (θHat ω) k) Θ (θHat ω k)) :
    let x₁₀ := x₁ ⟨0, hm⟩
    let M₂ := M2Val μ (functionClass Θ fParam) fStar g x₁₀ (fun _ ↦ 1)
    let γMax := Finset.univ.sup' ⟨⟨0, hT⟩, Finset.mem_univ _⟩
      (fun t : Fin T ↦ (4 : ℝ) ^ (T - 1 - t.1) * β t)
    let nSum := ∑ t : Fin T, (taskSampleCount M t : ℝ)
    1 - δ ≤ μ.real {ω |
      (∑ t : Fin T, (taskSampleCount M t : ℝ) * β t *
          (∫ ω', ‖directDiff (fParam (θHat ω ⟨T - 1, Nat.sub_lt hT Nat.one_pos⟩))
            fStar g t (x₁₀ ω')‖ ^ 2 ∂μ)) / nSum ≤
        ((8 * C * ν ^ 2 *
            ((p : ℝ) * (T : ℝ) *
              Real.log (1 + 2 * (L_F * Metric.diam Θ) * (T : ℝ) * (m : ℝ)) +
              Real.log (4 / δ)) +
          scaleInvPolySigma T m d_x d_y C δ σ ν L_G α k_G M₂) * γMax) / nSum} :=
  scale_by_nSum_of_raw hT M hn_pos
    (distillTask_raw_bound hT hm hd_x M hβ hn_pos hσ hα hk_G hC hδ_pos hδ_le
      hdm hΘ hmom hb_kappa hlip hKG_growth hn_sample hmin)

/-- **Theorem 2 (Part 1, `eq:obj-distill1`)** (`theorem:regularization`, `eq:distill1-bound2`):
normalized weighted recovery error under `β_t = (1 / 4)^(T - 1 - t)` (`distillBeta`). -/
theorem theorem_regularization_prev {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω]
    {d_x d_y p T m : ℕ} (hT : 0 < T) (hm : 0 < m) (hd_x : 0 < d_x)
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    (M : Finset (Fin T × Fin m)) (hn_pos : 0 < nMin M)
    {Θ : Set (EuclideanSpace ℝ (Fin p))}
    {fParam : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin d_x) → EuclideanSpace ℝ (Fin d_y)}
    {fStar : EuclideanSpace ℝ (Fin d_x) → EuclideanSpace ℝ (Fin d_y)}
    {g : ∀ t : Fin T, (Fin t.1 → EuclideanSpace ℝ (Fin d_x)) → EuclideanSpace ℝ (Fin d_x)}
    {normF : (EuclideanSpace ℝ (Fin d_x) → EuclideanSpace ℝ (Fin d_y)) → ℝ}
    {L_F L_G σ ν α k_G δ : ℝ} {K_G : ℝ → ℝ}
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
    {θHat : Ω → Fin T → EuclideanSpace ℝ (Fin p)}
    (hmin : ∀ ω (k : Fin T), IsGlobalMinimizer
      (distillPrevObj M (distillBeta T) fParam
        (fun t i ↦ trajMap g t (x₁ i ω))
        (fun t i ↦ fStar (trajMap g t (x₁ i ω)) + v t i ω)
        (θHat ω ⟨k.1 - 1, lt_of_le_of_lt (Nat.sub_le k.1 1) k.2⟩) k) Θ (θHat ω k)) :
    let x₁₀ := x₁ ⟨0, hm⟩
    let M₂ := M2Val μ (functionClass Θ fParam) fStar g x₁₀ (fun _ ↦ 1)
    let wSum := ∑ t : Fin T, distillBeta T t * (taskSampleCount M t : ℝ)
    1 - δ ≤ μ.real {ω |
      (∑ t : Fin T, (distillBeta T t * (taskSampleCount M t : ℝ) / wSum) *
          (∫ ω', ‖directDiff (fParam (θHat ω ⟨T - 1, Nat.sub_lt hT Nat.one_pos⟩))
            fStar g t (x₁₀ ω')‖ ^ 2 ∂μ)) ≤
        (16 * ν ^ 2 *
            ((p : ℝ) * (T : ℝ) *
              Real.log (1 + 2 * (L_F * Metric.diam Θ) * (T : ℝ) * (m : ℝ)) +
              Real.log (4 / δ)) +
          scaleInvPolySigma T m d_x d_y 2 δ σ ν L_G α k_G M₂) / wSum} :=
  scale_by_wSum_of_distillBeta hT M hn_pos
    (distillPrev_raw_bound hT hm hd_x M (distillBeta_pos T) hn_pos
      hσ hα hk_G (by norm_num : (1 : ℝ) < 2) hδ_pos hδ_le
      hdm hΘ hmom hb_kappa hlip hKG_growth (by linarith only [hn_sample]) hmin)

/-- **Theorem 2 (Part 2, `eq:obj-distill2`)** (`theorem:regularization`, `eq:distill1-bound2`):
normalized weighted recovery error under `β_t = (1 / 4)^(T - 1 - t)` (`distillBeta`) for task-wise
knowledge distillation. -/
theorem theorem_regularization_task {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω]
    {d_x d_y p T m : ℕ} (hT : 0 < T) (hm : 0 < m) (hd_x : 0 < d_x)
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    (M : Finset (Fin T × Fin m)) (hn_pos : 0 < nMin M)
    {Θ : Set (EuclideanSpace ℝ (Fin p))}
    {fParam : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin d_x) → EuclideanSpace ℝ (Fin d_y)}
    {fStar : EuclideanSpace ℝ (Fin d_x) → EuclideanSpace ℝ (Fin d_y)}
    {g : ∀ t : Fin T, (Fin t.1 → EuclideanSpace ℝ (Fin d_x)) → EuclideanSpace ℝ (Fin d_x)}
    {normF : (EuclideanSpace ℝ (Fin d_x) → EuclideanSpace ℝ (Fin d_y)) → ℝ}
    {L_F L_G σ ν α k_G δ : ℝ} {K_G : ℝ → ℝ}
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
    {θHat : Ω → Fin T → EuclideanSpace ℝ (Fin p)}
    (hmin : ∀ ω (k : Fin T), IsGlobalMinimizer
      (distillTaskObj M (distillBeta T) fParam
        (fun t i ↦ trajMap g t (x₁ i ω))
        (fun t i ↦ fStar (trajMap g t (x₁ i ω)) + v t i ω)
        (θHat ω) k) Θ (θHat ω k)) :
    let x₁₀ := x₁ ⟨0, hm⟩
    let M₂ := M2Val μ (functionClass Θ fParam) fStar g x₁₀ (fun _ ↦ 1)
    let wSum := ∑ t : Fin T, distillBeta T t * (taskSampleCount M t : ℝ)
    1 - δ ≤ μ.real {ω |
      (∑ t : Fin T, (distillBeta T t * (taskSampleCount M t : ℝ) / wSum) *
          (∫ ω', ‖directDiff (fParam (θHat ω ⟨T - 1, Nat.sub_lt hT Nat.one_pos⟩))
            fStar g t (x₁₀ ω')‖ ^ 2 ∂μ)) ≤
        (16 * ν ^ 2 *
            ((p : ℝ) * (T : ℝ) *
              Real.log (1 + 2 * (L_F * Metric.diam Θ) * (T : ℝ) * (m : ℝ)) +
              Real.log (4 / δ)) +
          scaleInvPolySigma T m d_x d_y 2 δ σ ν L_G α k_G M₂) / wSum} :=
  scale_by_wSum_of_distillBeta hT M hn_pos
    (distillTask_raw_bound hT hm hd_x M (distillBeta_pos T) hn_pos
      hσ hα hk_G (by norm_num : (1 : ℝ) < 2) hδ_pos hδ_le
      hdm hΘ hmom hb_kappa hlip hKG_growth (by linarith only [hn_sample]) hmin)

end DataDependentRegularization

end Papers.arxiv_2604_17578
