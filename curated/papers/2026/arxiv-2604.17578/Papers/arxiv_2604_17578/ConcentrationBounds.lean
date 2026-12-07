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

public import Papers.arxiv_2604_17578.Defs

import Papers.arxiv_2604_17578.BasicLemmas
import Papers.arxiv_2604_17578.HighDimStats
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.Probability.Independence.Integration
import TauCeti.MeasureTheory.Integral.Bochner.CauchySchwarz

/-!
# Quadratic Concentration Propositions and Truncation Bias Estimates

Formalizes the projection variance lemma (`lemma:proj_var_sg`), the truncation bias bound
(`lemma:b_sq_n`), and pointwise and uniform empirical-to-population lower-tail bounds
(`lemma:er-point-wise-lhs` and `prop:final_e_1_n`).

## Main declarations

- `proj_var_sg_le`, `proj_var_sg_le_of_three_sigma_lt`: ball projection mean-squared error bounds
  (`lemma:proj_var_sg`).
- `bsq_le_of_three_sigma_lt`: truncation bias bound on `Bsq` (`lemma:b_sq_n`).
- `prob_empirical_le_population_le`, `prob_empirical_le_population_le_of_two_le`,
  `prob_QTerm_pos_le`: pointwise lower-tail concentration (`lemma:er-point-wise-lhs`).
- `prob_exists_QTerm_gt_le`: uniform concentration of `QTerm` over `functionClass`
  (`prop:final_e_1_n`).

## Source correspondence

Formalizes `lemma:proj_var_sg`, `lemma:b_sq_n`, `lemma:er-point-wise-lhs`, and `prop:final_e_1_n`
in Appendix B of `CL_AISTATS_2026.tex` (arXiv:2604.17578v1).

## Formalization notes

See `Papers/arxiv_2604_17578/README.md` (`## Formalization Notes`) for `(C - 1)^2` in
`lemma:er-point-wise-lhs` and `prop:final_e_1_n`, and linear `ε` (instead of `ε^2`) in
`prop:final_e_1_n`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace Papers.arxiv_2604_17578

/-! ## 1. Ball Projection Variance and `Bsq` Bounds (`lemma:proj_var_sg`, `lemma:b_sq_n`) -/

section ProjectionAndBsq

private lemma integral_exp_neg_const_mul_Ioi {a : ℝ} (ha : 0 < a) :
    IntegrableOn (fun τ : ℝ ↦ Real.exp (-a * τ)) (Set.Ioi 0) volume ∧
      ∫ τ in Set.Ioi (0 : ℝ), Real.exp (-a * τ) = 1 / a := by
  have hderiv : ∀ x ∈ Set.Ici (0 : ℝ),
      HasDerivAt (fun z : ℝ ↦ -(1 / a) * Real.exp (-a * z)) (Real.exp (-a * x)) x :=
    fun x _ ↦ by
      have h1 : HasDerivAt (fun z : ℝ ↦ -a * z) (-a) x :=
        ((hasDerivAt_id x).const_mul (-a)).congr_deriv (by ring)
      exact (h1.exp.const_mul (-(1 / a))).congr_deriv (by field_simp [ha.ne'])
  have htend : Filter.Tendsto (fun z : ℝ ↦ -(1 / a) * Real.exp (-a * z))
      Filter.atTop (nhds 0) := by
    have h1 : Filter.Tendsto (fun z : ℝ ↦ Real.exp (-(a * z))) Filter.atTop (nhds 0) :=
      Real.tendsto_exp_neg_atTop_nhds_zero.comp (Filter.tendsto_id.const_mul_atTop ha)
    simpa [neg_mul] using h1.const_mul (-(1 / a))
  have hint : IntegrableOn (fun τ : ℝ ↦ Real.exp (-a * τ)) (Set.Ioi 0) volume :=
    integrableOn_Ioi_deriv_of_nonneg' hderiv (fun x _ ↦ (Real.exp_pos _).le) htend
  refine ⟨hint, ?_⟩
  rw [integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hint htend]
  simp

/-- Mean-squared error of projecting a coordinate-wise sub-Gaussian vector onto `B_r(d)` under an
`L`-Lipschitz map for `2 * σ < r` (`lemma:proj_var_sg`). -/
lemma proj_var_sg_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {d d_y : ℕ} {z : Ω → EuclideanSpace ℝ (Fin d)} {σ r L : ℝ}
    {h : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d_y)}
    (hσ : 0 ≤ σ) (hr : 2 * σ < r) (hh_meas : Measurable h)
    (hh_lip : ∀ x y, ‖h x - h y‖ ≤ L * ‖x - y‖)
    (hz : IsSubGaussianCoordVec z (σ ^ 2 / (d : ℝ)) μ) :
    ∫ ω, ‖h (ballProj r (z ω)) - h (z ω)‖ ^ 2 ∂μ ≤
      L ^ 2 * (128 * σ ^ 2 / (d : ℝ) + 2 * 64 ^ 2 * σ ^ 4 / ((d : ℝ) ^ 2 * (r - 2 * σ) ^ 2)) *
        Real.exp (-(d : ℝ) * (r - 2 * σ) ^ 2 / (128 * σ ^ 2)) := by
  have hr_pos : 0 < r := lt_of_le_of_lt (by positivity) hr
  by_cases hd : d = 0
  · subst hd
    have h0 : ∀ ω, h (ballProj r (z ω)) - h (z ω) = 0 := fun ω ↦ by
      have hz0 : z ω = 0 := Subsingleton.elim _ _
      rw [hz0, ballProj_of_norm_le (by simp [hr_pos.le]), sub_self]
    simp [h0]
  · rcases eq_or_lt_of_le hσ with rfl | hσ_pos
    · rw [isSubGaussianCoordVec_def] at hz
      have hzero : ∀ j : Fin d, (fun ω ↦ z ω j) =ᵐ[μ] 0 := fun j ↦ by
        have h1 := hz.2.2 j
        simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div,
          Real.toNNReal_zero] at h1
        exact h1.ae_eq_zero_of_hasSubgaussianMGF_zero
      have hae0 : (fun ω ↦ ‖h (ballProj r (z ω)) - h (z ω)‖ ^ 2) =ᵐ[μ] fun _ ↦ (0 : ℝ) := by
        filter_upwards [ae_all_iff.mpr hzero] with ω hω
        have hz0 : z ω = 0 := by ext j; exact hω j
        have hb0 : ballProj r (0 : EuclideanSpace ℝ (Fin d)) = 0 :=
          ballProj_of_norm_le (by simp [hr_pos.le])
        simp [hz0, hb0]
      rw [integral_congr_ae hae0, integral_const]
      simp only [probReal_univ, smul_eq_mul, mul_zero]
      positivity
    · have hd_pos : 0 < (d : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hd)
      let W : Ω → ℝ := fun ω ↦ max (‖z ω‖ - r) 0 ^ 2
      have hnorm_int : Integrable (fun ω ↦ ‖z ω‖ ^ 2) μ := by
        rw [isSubGaussianCoordVec_def] at hz
        rw [show (fun ω ↦ ‖z ω‖ ^ 2) = fun ω ↦ ∑ j : Fin d, (z ω j) ^ 2 by
          ext ω; rw [EuclideanSpace.real_norm_sq_eq]]
        exact integrable_finsetSum _ fun j _ ↦ ((hz.2.2 j).memLp 2).integrable_sq
      have hW_meas : AEStronglyMeasurable W μ := by
        refine (((hz.aemeasurable.norm.sub_const r).max ?_).pow_const 2).aestronglyMeasurable
        exact aemeasurable_const
      have hW_le_norm : ∀ ω, W ω ≤ ‖z ω‖ ^ 2 := fun ω ↦ by
        dsimp [W]
        by_cases hle : ‖z ω‖ ≤ r
        · rw [max_eq_right (sub_nonpos.mpr hle), zero_pow (by decide)]
          exact sq_nonneg _
        · have hgt : r < ‖z ω‖ := lt_of_not_ge hle
          rw [max_eq_left (sub_nonneg.mpr hgt.le)]
          exact pow_le_pow_left₀ (sub_nonneg.mpr hgt.le) (by linarith) 2
      have hW_int : Integrable W μ := Integrable.mono' hnorm_int hW_meas
        (.of_forall fun ω ↦ by rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hW_le_norm ω)
      let a : ℝ := (d : ℝ) / (128 * σ ^ 2)
      have ha_pos : 0 < a := by positivity
      let E₀ : ℝ := Real.exp (-(d : ℝ) * (r - 2 * σ) ^ 2 / (128 * σ ^ 2))
      have htail_le : ∀ τ ∈ Set.Ioi (0 : ℝ),
          μ.real {ω | τ < W ω} ≤ E₀ * Real.exp (-a * τ) := fun τ hτ ↦ by
        change 0 < τ at hτ
        have hsub : {ω | τ < W ω} ⊆ {ω | r + Real.sqrt τ < ‖z ω‖} := fun ω (hω : τ < W ω) ↦ by
          dsimp [W] at hω
          have hm_pos : 0 < max (‖z ω‖ - r) 0 := by
            by_contra hle
            have h0 : max (‖z ω‖ - r) 0 = 0 := le_antisymm (not_lt.mp hle) (le_max_right _ _)
            rw [h0] at hω; norm_num at hω; linarith
          have hlt_sq : Real.sqrt τ < max (‖z ω‖ - r) 0 := by
            nlinarith [Real.sq_sqrt hτ.le, Real.sqrt_nonneg τ]
          have hm_eq : max (‖z ω‖ - r) 0 = ‖z ω‖ - r := max_eq_left (by
            by_contra hneg
            rw [max_eq_right (le_of_not_ge hneg)] at hm_pos
            linarith)
          rw [hm_eq] at hlt_sq
          change r + Real.sqrt τ < ‖z ω‖
          linarith
        have hr_tau : 2 * σ < r + Real.sqrt τ := by linarith [Real.sqrt_nonneg τ]
        have hb := (measureReal_mono hsub).trans
          (prob_norm_gt_le_of_isSubGaussianCoordVec hσ hr_tau hz)
        refine hb.trans ?_
        rw [← Real.exp_add]
        refine Real.exp_le_exp.mpr ?_
        dsimp [a]
        have hcross : 0 ≤ 2 * (r - 2 * σ) * Real.sqrt τ :=
          mul_nonneg (by linarith) (Real.sqrt_nonneg τ)
        have hsq_ge : (r - 2 * σ) ^ 2 + τ ≤ (r + Real.sqrt τ - 2 * σ) ^ 2 := by
          have : (r + Real.sqrt τ - 2 * σ) ^ 2 =
              (r - 2 * σ) ^ 2 + 2 * (r - 2 * σ) * Real.sqrt τ + Real.sqrt τ ^ 2 := by ring
          rw [this, Real.sq_sqrt hτ.le]
          linarith
        have hmul := div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left hsq_ge hd_pos.le) (by positivity : (0 : ℝ) ≤ 128 * σ ^ 2)
        linarith [show -(d : ℝ) * (r + Real.sqrt τ - 2 * σ) ^ 2 / (128 * σ ^ 2) =
            -((d : ℝ) * (r + Real.sqrt τ - 2 * σ) ^ 2 / (128 * σ ^ 2)) by ring,
          show -(d : ℝ) * (r - 2 * σ) ^ 2 / (128 * σ ^ 2) + -((d : ℝ) / (128 * σ ^ 2) * τ) =
            -((d : ℝ) * ((r - 2 * σ) ^ 2 + τ) / (128 * σ ^ 2)) by ring]
      obtain ⟨hexp_int, hexp_val⟩ := integral_exp_neg_const_mul_Ioi ha_pos
      have hW_bound : ∫ ω, W ω ∂μ ≤ (128 * σ ^ 2 / (d : ℝ)) * E₀ := by
        rw [hW_int.integral_eq_integral_meas_lt (.of_forall fun _ ↦ sq_nonneg _)]
        have hmeas_tail : IntegrableOn (fun τ : ℝ ↦ μ.real {ω | τ < W ω}) (Set.Ioi 0) volume := by
          refine Integrable.mono' (hexp_int.const_mul E₀) ?_ ?_
          · refine Measurable.aestronglyMeasurable (Measurable.ennreal_toReal ?_)
            exact Antitone.measurable fun _ _ hst ↦ measure_mono fun _ h ↦ lt_of_le_of_lt hst h
          · filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with τ hτ
            rw [Real.norm_of_nonneg measureReal_nonneg]
            exact htail_le τ hτ
        calc ∫ τ in Set.Ioi (0 : ℝ), μ.real {ω | τ < W ω}
            ≤ ∫ τ in Set.Ioi (0 : ℝ), E₀ * Real.exp (-a * τ) :=
              setIntegral_mono_on hmeas_tail (hexp_int.const_mul E₀) measurableSet_Ioi htail_le
          _ = E₀ * ∫ τ in Set.Ioi (0 : ℝ), Real.exp (-a * τ) := integral_const_mul E₀ _
          _ = (128 * σ ^ 2 / (d : ℝ)) * E₀ := by
              rw [hexp_val]; dsimp [a]; field_simp [hd_pos.ne', hσ_pos.ne']
      have hdiff_meas : AEStronglyMeasurable
          (fun ω ↦ ‖h (ballProj r (z ω)) - h (z ω)‖ ^ 2) μ :=
        (((hh_meas.comp (measurable_ballProj r)).comp_aemeasurable hz.aemeasurable |>.sub
          (hh_meas.comp_aemeasurable hz.aemeasurable)).norm.pow_const 2).aestronglyMeasurable
      have hdiff_le : ∀ ω, ‖h (ballProj r (z ω)) - h (z ω)‖ ^ 2 ≤ L ^ 2 * W ω := fun ω ↦ by
        have h1 := pow_le_pow_left₀ (norm_nonneg _) (hh_lip (ballProj r (z ω)) (z ω)) 2
        rwa [mul_pow, norm_ballProj_sub_eq_max hr_pos.le] at h1
      have hdiff_int : Integrable (fun ω ↦ ‖h (ballProj r (z ω)) - h (z ω)‖ ^ 2) μ :=
        Integrable.mono' (hW_int.const_mul (L ^ 2)) hdiff_meas
          (.of_forall fun ω ↦ by rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hdiff_le ω)
      calc ∫ ω, ‖h (ballProj r (z ω)) - h (z ω)‖ ^ 2 ∂μ
          ≤ ∫ ω, L ^ 2 * W ω ∂μ := integral_mono hdiff_int (hW_int.const_mul _) hdiff_le
        _ = L ^ 2 * ∫ ω, W ω ∂μ := integral_const_mul _ _
        _ ≤ L ^ 2 * ((128 * σ ^ 2 / (d : ℝ)) * E₀) :=
            mul_le_mul_of_nonneg_left hW_bound (sq_nonneg L)
        _ ≤ L ^ 2 * (128 * σ ^ 2 / (d : ℝ) +
              2 * 64 ^ 2 * σ ^ 4 / ((d : ℝ) ^ 2 * (r - 2 * σ) ^ 2)) * E₀ := by
            have hextra : 0 ≤ 2 * 64 ^ 2 * σ ^ 4 / ((d : ℝ) ^ 2 * (r - 2 * σ) ^ 2) := by
              positivity
            rw [mul_assoc]
            exact mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le) (sq_nonneg L)

/-- Simplified projection variance bound when `3 * σ < r` (`lemma:proj_var_sg`). -/
lemma proj_var_sg_le_of_three_sigma_lt {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {d d_y : ℕ} {z : Ω → EuclideanSpace ℝ (Fin d)} {σ r L : ℝ}
    {h : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d_y)}
    (hσ : 0 ≤ σ) (hr : 3 * σ < r) (hd : 0 < d) (hh_meas : Measurable h)
    (hh_lip : ∀ x y, ‖h x - h y‖ ≤ L * ‖x - y‖)
    (hz : IsSubGaussianCoordVec z (σ ^ 2 / (d : ℝ)) μ) :
    ∫ ω, ‖h (ballProj r (z ω)) - h (z ω)‖ ^ 2 ∂μ ≤
      128 * (L ^ 2 * σ ^ 2 / (d : ℝ) ^ 2) * ((d : ℝ) + 64) *
        Real.exp (-(d : ℝ) * (r - 2 * σ) ^ 2 / (128 * σ ^ 2)) := by
  have hr2 : 2 * σ < r := by linarith
  refine (proj_var_sg_le hσ hr2 hh_meas hh_lip hz).trans ?_
  have hd_pos : 0 < (d : ℝ) := Nat.cast_pos.mpr hd
  rcases eq_or_lt_of_le hσ with rfl | hσ_pos
  · simp
  · have hsub_gt : σ < r - 2 * σ := by linarith
    have hsq_le : σ ^ 2 ≤ (r - 2 * σ) ^ 2 := (pow_lt_pow_left₀ hsub_gt hσ_pos.le (by decide)).le
    have hfrac_le : σ ^ 4 / (r - 2 * σ) ^ 2 ≤ σ ^ 2 := by
      rw [div_le_iff₀ (sq_pos_of_pos (by linarith))]
      calc σ ^ 4 = σ ^ 2 * σ ^ 2 := by ring
        _ ≤ σ ^ 2 * (r - 2 * σ) ^ 2 := mul_le_mul_of_nonneg_left hsq_le (sq_nonneg σ)
    have hsum_le : 128 * σ ^ 2 / (d : ℝ) +
        2 * 64 ^ 2 * σ ^ 4 / ((d : ℝ) ^ 2 * (r - 2 * σ) ^ 2) ≤
        128 * (σ ^ 2 / (d : ℝ) ^ 2) * ((d : ℝ) + 64) := by
      have hterm2 : 2 * 64 ^ 2 * σ ^ 4 / ((d : ℝ) ^ 2 * (r - 2 * σ) ^ 2) ≤
          8192 * (σ ^ 2 / (d : ℝ) ^ 2) := by
        calc 2 * 64 ^ 2 * σ ^ 4 / ((d : ℝ) ^ 2 * (r - 2 * σ) ^ 2)
            = (8192 / (d : ℝ) ^ 2) * (σ ^ 4 / (r - 2 * σ) ^ 2) := by
              field_simp [hd_pos.ne', (sub_pos.mpr hr2).ne']; ring
          _ ≤ (8192 / (d : ℝ) ^ 2) * σ ^ 2 :=
              mul_le_mul_of_nonneg_left hfrac_le (by positivity)
          _ = 8192 * (σ ^ 2 / (d : ℝ) ^ 2) := by ring
      have hterm1 : 128 * σ ^ 2 / (d : ℝ) = 128 * (σ ^ 2 / (d : ℝ) ^ 2) * (d : ℝ) := by
        field_simp [hd_pos.ne']
      linarith
    calc L ^ 2 * (128 * σ ^ 2 / (d : ℝ) +
          2 * 64 ^ 2 * σ ^ 4 / ((d : ℝ) ^ 2 * (r - 2 * σ) ^ 2)) *
          Real.exp (-(d : ℝ) * (r - 2 * σ) ^ 2 / (128 * σ ^ 2))
        ≤ L ^ 2 * (128 * (σ ^ 2 / (d : ℝ) ^ 2) * ((d : ℝ) + 64)) *
            Real.exp (-(d : ℝ) * (r - 2 * σ) ^ 2 / (128 * σ ^ 2)) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hsum_le (sq_nonneg L)) (Real.exp_pos _).le
      _ = 128 * (L ^ 2 * σ ^ 2 / (d : ℝ) ^ 2) * ((d : ℝ) + 64) *
            Real.exp (-(d : ℝ) * (r - 2 * σ) ^ 2 / (128 * σ ^ 2)) := by ring

/-- Boundedness above of the truncation-bias set defining `Bsq` under Assumptions 1–4. -/
lemma bddAbove_bsqSet_of_assumptions {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {d_x d_y p T : ℕ}
    {Θ : Set (EuclideanSpace ℝ (Fin p))}
    {fParam : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin d_x) → EuclideanSpace ℝ (Fin d_y)}
    {fStar : EuclideanSpace ℝ (Fin d_x) → EuclideanSpace ℝ (Fin d_y)}
    {g : ∀ t : Fin T, (Fin t.1 → EuclideanSpace ℝ (Fin d_x)) → EuclideanSpace ℝ (Fin d_x)}
    {normF : (EuclideanSpace ℝ (Fin d_x) → EuclideanSpace ℝ (Fin d_y)) → ℝ}
    {L_F L_G σ r_x : ℝ} {K_G : ℝ → ℝ} {x₁₀ : Ω → EuclideanSpace ℝ (Fin d_x)} {w : Fin T → ℝ}
    (hx₁₀ : IsSubGaussianCoordVec x₁₀ (σ ^ 2 / (d_x : ℝ)) μ)
    (hΘ : IsRealizableBoundedParam Θ fParam fStar)
    (hlip : IsDirectDiffLipschitz Θ fParam fStar g normF L_F L_G K_G)
    (hr_x : 0 ≤ r_x) :
    BddAbove { b : ℝ | ∃ f ∈ functionClass Θ fParam,
      b = |(1 / (T : ℝ)) * ∑ t : Fin T, w t *
        ∫ ω, (‖truncDirectDiff f fStar g r_x t (x₁₀ ω)‖ ^ 2 -
          ‖directDiff f fStar g t (x₁₀ ω)‖ ^ 2) ∂μ| } := by
  obtain ⟨θStar, hθStar, hfStar⟩ := hΘ.realizable
  let C₀ : ℝ := K_G 0 * (L_F * Metric.diam Θ)
  let U : ℝ := (L_G * r_x + C₀) ^ 2 + (2 * L_G ^ 2 * σ ^ 2 + 2 * C₀ ^ 2)
  refine ⟨(1 / (T : ℝ)) * ∑ t : Fin T, |w t| * U, ?_⟩
  rintro b ⟨f, hf, rfl⟩
  rcases (mem_functionClass).mp hf with ⟨θ, hθ, rfl⟩
  have hθ_mem : fParam θ ∈ functionClass Θ fParam := (mem_functionClass).mpr ⟨θ, hθ, rfl⟩
  have hstar_mem : fParam θStar ∈ functionClass Θ fParam :=
    (mem_functionClass).mpr ⟨θStar, hθStar, rfl⟩
  have h0_le : ∀ t : Fin T, ‖directDiff (fParam θ) fStar g t 0‖ ≤ C₀ := fun t ↦ by
    have hlip0 := hlip.directDiff_lipschitz_f 0 le_rfl (fParam θ) hθ_mem
      (fParam θStar) hstar_mem t 0 (by simp)
    rw [hfStar, directDiff_self, sub_zero] at hlip0
    have hθ_dist : ‖θ - θStar‖ ≤ Metric.diam Θ :=
      Metric.dist_le_diam_of_mem hΘ.theta_bounded hθ hθStar
    calc ‖directDiff (fParam θ) fStar g t 0‖
        ≤ K_G 0 * normF (fParam θ - fParam θStar) := by rwa [hfStar]
      _ ≤ K_G 0 * (L_F * ‖θ - θStar‖) := mul_le_mul_of_nonneg_left
          (hlip.fParam_lipschitz θ hθ θStar hθStar) (hlip.K_G_nonneg 0 le_rfl)
      _ ≤ C₀ := mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hθ_dist hlip.L_F_pos.le) (hlip.K_G_nonneg 0 le_rfl)
  have hC₀_nn : 0 ≤ C₀ := by
    by_cases hT : 0 < T
    · exact (norm_nonneg _).trans (h0_le ⟨0, hT⟩)
    · exact mul_nonneg (hlip.K_G_nonneg 0 le_rfl)
        (mul_nonneg hlip.L_F_pos.le Metric.diam_nonneg)
  have hnorm_int : Integrable (fun ω ↦ ‖x₁₀ ω‖ ^ 2) μ := by
    rw [isSubGaussianCoordVec_def] at hx₁₀
    rw [show (fun ω ↦ ‖x₁₀ ω‖ ^ 2) = fun ω ↦ ∑ j : Fin d_x, (x₁₀ ω j) ^ 2 by
      ext ω; rw [EuclideanSpace.real_norm_sq_eq]]
    exact integrable_finsetSum _ fun j _ ↦ ((hx₁₀.2.2 j).memLp 2).integrable_sq
  have hterm_le : ∀ t : Fin T,
      |∫ ω, (‖truncDirectDiff (fParam θ) fStar g r_x t (x₁₀ ω)‖ ^ 2 -
        ‖directDiff (fParam θ) fStar g t (x₁₀ ω)‖ ^ 2) ∂μ| ≤ U := fun t ↦ by
    let D : Ω → ℝ := fun ω ↦ ‖truncDirectDiff (fParam θ) fStar g r_x t (x₁₀ ω)‖ ^ 2 -
      ‖directDiff (fParam θ) fStar g t (x₁₀ ω)‖ ^ 2
    by_cases hD_int : Integrable D μ
    · have hpt : ∀ ω, |D ω| ≤ (L_G * r_x + C₀) ^ 2 + (2 * L_G ^ 2 * ‖x₁₀ ω‖ ^ 2 + 2 * C₀ ^ 2) :=
        fun ω ↦ by
          have ht1 : ‖truncDirectDiff (fParam θ) fStar g r_x t (x₁₀ ω)‖ ≤ L_G * r_x + C₀ := by
            rw [truncDirectDiff_eq]
            calc ‖directDiff (fParam θ) fStar g t (ballProj r_x (x₁₀ ω))‖
                ≤ ‖directDiff (fParam θ) fStar g t (ballProj r_x (x₁₀ ω)) -
                    directDiff (fParam θ) fStar g t 0‖ +
                    ‖directDiff (fParam θ) fStar g t 0‖ := norm_le_norm_sub_add _ _
              _ ≤ L_G * ‖ballProj r_x (x₁₀ ω)‖ + C₀ := add_le_add (by
                  simpa using
                    hlip.directDiff_lipschitz_z (fParam θ) hθ_mem t (ballProj r_x (x₁₀ ω)) 0)
                  (h0_le t)
              _ ≤ L_G * r_x + C₀ := add_le_add
                  (mul_le_mul_of_nonneg_left (norm_ballProj_le hr_x _) hlip.L_G_pos.le) le_rfl
          have ht2 : ‖directDiff (fParam θ) fStar g t (x₁₀ ω)‖ ^ 2 ≤
              2 * L_G ^ 2 * ‖x₁₀ ω‖ ^ 2 + 2 * C₀ ^ 2 := by
            have htri : ‖directDiff (fParam θ) fStar g t (x₁₀ ω)‖ ≤ L_G * ‖x₁₀ ω‖ + C₀ :=
              (norm_le_norm_sub_add _ _).trans (add_le_add
                (by simpa using hlip.directDiff_lipschitz_z (fParam θ) hθ_mem t (x₁₀ ω) 0)
                (h0_le t))
            have hsq := pow_le_pow_left₀ (norm_nonneg _) htri 2
            nlinarith [sq_nonneg (L_G * ‖x₁₀ ω‖ - C₀)]
          have ht1_sq := pow_le_pow_left₀ (norm_nonneg _) ht1 2
          dsimp [D]
          exact (abs_sub _ _).trans (by
            rw [abs_of_nonneg (sq_nonneg _), abs_of_nonneg (sq_nonneg _)]
            linarith)
      have htail_int : Integrable (fun ω ↦ 2 * L_G ^ 2 * ‖x₁₀ ω‖ ^ 2 + 2 * C₀ ^ 2) μ :=
        (hnorm_int.const_mul _).add (integrable_const _)
      have habs_le := (abs_integral_le_integral_abs).trans
        (integral_mono hD_int.abs ((integrable_const _).add htail_int) hpt)
      dsimp only [Pi.add_apply] at habs_le
      rw [integral_add (integrable_const _) htail_int,
        integral_add (hnorm_int.const_mul _) (integrable_const _), integral_const_mul,
        integral_const, integral_const] at habs_le
      simp only [probReal_univ, smul_eq_mul, one_mul] at habs_le
      have hx_sq := integral_norm_sq_le_of_isSubGaussianCoordVec hx₁₀
      dsimp [U]
      nlinarith [mul_le_mul_of_nonneg_left hx_sq (by positivity : 0 ≤ 2 * L_G ^ 2)]
    · rw [integral_undef hD_int, abs_zero]
      dsimp [U]
      positivity
  rw [abs_mul, abs_of_nonneg (one_div_nonneg.mpr (Nat.cast_nonneg T))]
  refine mul_le_mul_of_nonneg_left ?_ (one_div_nonneg.mpr (Nat.cast_nonneg T))
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun t _ ↦ ?_)
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (hterm_le t) (abs_nonneg _)

/-- Truncation bias bound on `Bsq` when `3 * σ < r_x` (`lemma:b_sq_n`). -/
lemma bsq_le_of_three_sigma_lt {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {d_x d_y p T : ℕ}
    {Θ : Set (EuclideanSpace ℝ (Fin p))}
    {fParam : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin d_x) → EuclideanSpace ℝ (Fin d_y)}
    {fStar : EuclideanSpace ℝ (Fin d_x) → EuclideanSpace ℝ (Fin d_y)}
    {g : ∀ t : Fin T, (Fin t.1 → EuclideanSpace ℝ (Fin d_x)) → EuclideanSpace ℝ (Fin d_x)}
    {normF : (EuclideanSpace ℝ (Fin d_x) → EuclideanSpace ℝ (Fin d_y)) → ℝ}
    {L_F L_G σ r_x : ℝ} {K_G : ℝ → ℝ} {x₁₀ : Ω → EuclideanSpace ℝ (Fin d_x)} {w : Fin T → ℝ}
    (hσ : 0 ≤ σ) (hr_x : 3 * σ < r_x) (hd_x : 0 < d_x) (hw : ∀ t, 0 ≤ w t)
    (hx₁₀ : IsSubGaussianCoordVec x₁₀ (σ ^ 2 / (d_x : ℝ)) μ)
    (hΘ : IsRealizableBoundedParam Θ fParam fStar)
    (hmom : HasFiniteDirectMoments μ (functionClass Θ fParam) fStar g x₁₀)
    (hlip : IsDirectDiffLipschitz Θ fParam fStar g normF L_F L_G K_G) :
    Bsq (functionClass Θ fParam) g fStar w r_x x₁₀ μ ≤
      128 * wAvg T w * (L_G ^ 2 * σ ^ 2 / (d_x : ℝ) ^ 2) * ((d_x : ℝ) + 64) *
          Real.exp (-(d_x : ℝ) * (r_x - 2 * σ) ^ 2 / (128 * σ ^ 2)) +
        16 * wAvg T w * (L_G * σ / (d_x : ℝ)) *
          Real.sqrt (2 * M2Val μ (functionClass Θ fParam) fStar g x₁₀ w * ((d_x : ℝ) + 64)) *
          Real.exp (-(d_x : ℝ) * (r_x - 2 * σ) ^ 2 / (256 * σ ^ 2)) := by
  let F := functionClass Θ fParam
  let M₂ := M2Val μ F fStar g x₁₀ w
  obtain ⟨θStar, hθStar, _⟩ := hΘ.realizable
  have hF_ne : F.Nonempty := ⟨fParam θStar, (mem_functionClass).mpr ⟨θStar, hθStar, rfl⟩⟩
  have hb_m2 := bddAbove_secondMomentSet_of_assumptions (w := w) hx₁₀ hΘ hlip
  let P_err : ℝ := 128 * (L_G ^ 2 * σ ^ 2 / (d_x : ℝ) ^ 2) * ((d_x : ℝ) + 64) *
    Real.exp (-(d_x : ℝ) * (r_x - 2 * σ) ^ 2 / (128 * σ ^ 2))
  have hP_sqrt : 2 * Real.sqrt M₂ * Real.sqrt P_err =
      16 * (L_G * σ / (d_x : ℝ)) * Real.sqrt (2 * M₂ * ((d_x : ℝ) + 64)) *
        Real.exp (-(d_x : ℝ) * (r_x - 2 * σ) ^ 2 / (256 * σ ^ 2)) := by
    have hd_pos : 0 < (d_x : ℝ) := Nat.cast_pos.mpr hd_x
    have hLG_pos : 0 < L_G := hlip.L_G_pos
    have hLG_nn : 0 ≤ 8 * (L_G * σ / (d_x : ℝ)) := by positivity
    have hM2_nn : 0 ≤ M₂ := M2Val_nonneg
    have hcoeff : 128 * (L_G ^ 2 * σ ^ 2 / (d_x : ℝ) ^ 2) * ((d_x : ℝ) + 64) =
        (8 * (L_G * σ / (d_x : ℝ))) ^ 2 * (2 * ((d_x : ℝ) + 64)) := by ring
    have hexp_sq : Real.exp (-(d_x : ℝ) * (r_x - 2 * σ) ^ 2 / (128 * σ ^ 2)) =
        Real.exp (-(d_x : ℝ) * (r_x - 2 * σ) ^ 2 / (256 * σ ^ 2)) ^ 2 := by
      rw [← Real.exp_nat_mul]; congr 1; ring
    dsimp [P_err]
    rw [hcoeff, hexp_sq,
      Real.sqrt_mul (by positivity), Real.sqrt_mul (sq_nonneg _),
      Real.sqrt_sq hLG_nn, Real.sqrt_sq (Real.exp_pos _).le,
      show 2 * M₂ * ((d_x : ℝ) + 64) = M₂ * (2 * ((d_x : ℝ) + 64)) by ring,
      Real.sqrt_mul hM2_nn]
    ring
  refine Bsq_le_of_forall hF_ne fun f hf ↦ ?_
  have htask : ∀ t : Fin T,
      w t * |∫ ω, (‖truncDirectDiff f fStar g r_x t (x₁₀ ω)‖ ^ 2 -
        ‖directDiff f fStar g t (x₁₀ ω)‖ ^ 2) ∂μ| ≤
      w t * (P_err + 2 * Real.sqrt M₂ * Real.sqrt P_err) := fun t ↦ by
    by_cases hwt : 0 < w t
    · refine mul_le_mul_of_nonneg_left ?_ hwt.le
      let A : Ω → EuclideanSpace ℝ (Fin d_y) := fun ω ↦ truncDirectDiff f fStar g r_x t (x₁₀ ω)
      let B : Ω → EuclideanSpace ℝ (Fin d_y) := fun ω ↦ directDiff f fStar g t (x₁₀ ω)
      have hB_sq_int : Integrable (fun ω ↦ ‖B ω‖ ^ 2) μ := hmom.second_integrable f hf t
      have hAB_sq_le : ∫ ω, ‖A ω - B ω‖ ^ 2 ∂μ ≤ P_err := by
        dsimp [A, B]
        simp_rw [truncDirectDiff_eq]
        exact proj_var_sg_le_of_three_sigma_lt hσ hr_x hd_x
          (hmom.directDiff_meas f hf t) (hlip.directDiff_lipschitz_z f hf t) hx₁₀
      have hAB_meas : AEStronglyMeasurable (fun ω ↦ ‖A ω - B ω‖) μ := by
        dsimp [A, B]
        simp_rw [truncDirectDiff_eq]
        exact (((hmom.directDiff_meas f hf t).comp (measurable_ballProj r_x)).comp_aemeasurable
          hx₁₀.aemeasurable |>.sub
          ((hmom.directDiff_meas f hf t).comp_aemeasurable hx₁₀.aemeasurable)).norm
          |>.aestronglyMeasurable
      have hB_meas : AEStronglyMeasurable (fun ω ↦ ‖B ω‖) μ :=
        ((hmom.directDiff_meas f hf t).comp_aemeasurable hx₁₀.aemeasurable).norm
          |>.aestronglyMeasurable
      have hA_bdd : Integrable (fun ω ↦ ‖A ω‖ ^ 2) μ := by
        let C₁ : ℝ := ‖directDiff f fStar g t 0‖ + L_G * r_x
        dsimp [A]
        simp_rw [truncDirectDiff_eq]
        refine Integrable.mono' (integrable_const (C₁ ^ 2))
          (((hmom.directDiff_meas f hf t).comp (measurable_ballProj r_x)).comp_aemeasurable
            hx₁₀.aemeasurable |>.norm.pow_const 2).aestronglyMeasurable (.of_forall fun ω ↦ ?_)
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
        calc ‖directDiff f fStar g t (ballProj r_x (x₁₀ ω))‖
            ≤ ‖directDiff f fStar g t (ballProj r_x (x₁₀ ω)) - directDiff f fStar g t 0‖ +
                ‖directDiff f fStar g t 0‖ := norm_le_norm_sub_add _ _
          _ ≤ L_G * ‖ballProj r_x (x₁₀ ω)‖ + ‖directDiff f fStar g t 0‖ := add_le_add
              (by simpa using hlip.directDiff_lipschitz_z f hf t (ballProj r_x (x₁₀ ω)) 0) le_rfl
          _ ≤ C₁ := by
              dsimp [C₁]
              linarith [mul_le_mul_of_nonneg_left
                (norm_ballProj_le (by linarith : 0 ≤ r_x) (x₁₀ ω)) hlip.L_G_pos.le]
      have hAB_sq_int : Integrable (fun ω ↦ ‖A ω - B ω‖ ^ 2) μ := by
        refine Integrable.mono' ((hA_bdd.const_mul 2).add (hB_sq_int.const_mul 2))
          (hAB_meas.pow 2) (.of_forall fun ω ↦ ?_)
        dsimp only [Pi.add_apply]
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        have htri : ‖A ω - B ω‖ ≤ ‖A ω‖ + ‖B ω‖ := norm_sub_le _ _
        have hsq := pow_le_pow_left₀ (norm_nonneg _) htri 2
        nlinarith [sq_nonneg (‖A ω‖ - ‖B ω‖)]
      have hB_mem : MemLp (fun ω ↦ ‖B ω‖) 2 μ :=
        (memLp_two_iff_integrable_sq hB_meas).mpr hB_sq_int
      have hAB_mem : MemLp (fun ω ↦ ‖A ω - B ω‖) 2 μ :=
        (memLp_two_iff_integrable_sq hAB_meas).mpr hAB_sq_int
      have hpt : ∀ ω, |‖A ω‖ ^ 2 - ‖B ω‖ ^ 2| ≤
          ‖A ω - B ω‖ ^ 2 + 2 * (‖B ω‖ * ‖A ω - B ω‖) := fun ω ↦ by
        have hid : ‖A ω‖ ^ 2 - ‖B ω‖ ^ 2 =
            ‖A ω - B ω‖ ^ 2 + 2 * inner ℝ (B ω) (A ω - B ω) := by
          have := norm_add_sq_real (A ω - B ω) (B ω)
          rw [sub_add_cancel, real_inner_comm] at this
          linarith
        rw [hid]
        exact (abs_add_le _ _).trans (by
          rw [abs_of_nonneg (sq_nonneg _), abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
          exact add_le_add le_rfl
            (mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) (by norm_num)))
      have hcs : ∫ ω, ‖B ω‖ * ‖A ω - B ω‖ ∂μ ≤ Real.sqrt M₂ * Real.sqrt P_err := by
        have h1 := TauCeti.sq_integral_mul_le_integral_sq_mul_integral_sq hB_mem hAB_mem
        have h2 : (∫ ω, ‖B ω‖ ^ 2 ∂μ) * (∫ ω, ‖A ω - B ω‖ ^ 2 ∂μ) ≤
            (Real.sqrt M₂ * Real.sqrt P_err) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt M2Val_nonneg, Real.sq_sqrt (by dsimp [P_err]; positivity)]
          exact mul_le_mul (le_M2Val hb_m2 hf hwt) hAB_sq_le
            (integral_nonneg fun _ ↦ sq_nonneg _) M2Val_nonneg
        have hnn : 0 ≤ ∫ ω, ‖B ω‖ * ‖A ω - B ω‖ ∂μ :=
          integral_nonneg fun _ ↦ mul_nonneg (norm_nonneg _) (norm_nonneg _)
        nlinarith [sq_le_sq.mp (h1.trans h2),
          mul_nonneg (Real.sqrt_nonneg M₂) (Real.sqrt_nonneg P_err)]
      have hint_diff : Integrable (fun ω ↦ ‖A ω‖ ^ 2 - ‖B ω‖ ^ 2) μ := hA_bdd.sub hB_sq_int
      have hmul_int : Integrable (fun ω ↦ ‖B ω‖ * ‖A ω - B ω‖) μ := hB_mem.integrable_mul hAB_mem
      have habs_int := abs_integral_le_integral_abs.trans
        (integral_mono hint_diff.abs (hAB_sq_int.add (hmul_int.const_mul 2)) hpt)
      dsimp only [Pi.add_apply] at habs_int
      rw [integral_add hAB_sq_int (hmul_int.const_mul 2), integral_const_mul] at habs_int
      linarith
    · have hw0 : w t = 0 := le_antisymm (not_lt.mp hwt) (hw t)
      simp [hw0]
  rw [abs_mul, abs_of_nonneg (one_div_nonneg.mpr (Nat.cast_nonneg T))]
  calc (1 / (T : ℝ)) * |∑ t : Fin T, w t *
        ∫ ω, (‖truncDirectDiff f fStar g r_x t (x₁₀ ω)‖ ^ 2 -
          ‖directDiff f fStar g t (x₁₀ ω)‖ ^ 2) ∂μ|
      ≤ (1 / (T : ℝ)) * ∑ t : Fin T, w t *
          |∫ ω, (‖truncDirectDiff f fStar g r_x t (x₁₀ ω)‖ ^ 2 -
            ‖directDiff f fStar g t (x₁₀ ω)‖ ^ 2) ∂μ| := by
        refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans_eq ?_)
          (one_div_nonneg.mpr (Nat.cast_nonneg T))
        exact Finset.sum_congr rfl fun t _ ↦ by rw [abs_mul, abs_of_nonneg (hw t)]
    _ ≤ (1 / (T : ℝ)) * ∑ t : Fin T, w t * (P_err + 2 * Real.sqrt M₂ * Real.sqrt P_err) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun t _ ↦ htask t)
          (one_div_nonneg.mpr (Nat.cast_nonneg T))
    _ = wAvg T w * (P_err + 2 * Real.sqrt M₂ * Real.sqrt P_err) := by
        rw [← Finset.sum_mul, wAvg_def]; ring
    _ = _ := by rw [hP_sqrt]; dsimp [P_err]; ring

end ProjectionAndBsq

/-! ## 2. Empirical-to-Population Quadratic Concentration (`lemma:er-point-wise-lhs`,
`prop:final_e_1_n`) -/

section EmpiricalLowerTail

/-- Repaired pointwise lower-tail bound (`lemma:er-point-wise-lhs`) with sharp exponent
`-(C - 1)^2 * nMinPos / (2 * C^2 * κ^2)` for all `1 < C`. -/
lemma prob_empirical_le_population_le {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {d_x d_y T m : ℕ}
    (M : Finset (Fin T × Fin m)) {w : Fin T → ℝ} (hw : ∀ t, 0 ≤ w t)
    (hw_pos : (posWeightTasks w).Nonempty)
    {F : Set (EuclideanSpace ℝ (Fin d_x) → EuclideanSpace ℝ (Fin d_y))}
    {fStar f : EuclideanSpace ℝ (Fin d_x) → EuclideanSpace ℝ (Fin d_y)}
    (hf : f ∈ F) (hne : f ≠ fStar)
    {g : ∀ t : Fin T, (Fin t.1 → EuclideanSpace ℝ (Fin d_x)) → EuclideanSpace ℝ (Fin d_x)}
    {x₁₀ : Ω → EuclideanSpace ℝ (Fin d_x)}
    {x₁ : Fin m → Ω → EuclideanSpace ℝ (Fin d_x)}
    (hx₁_indep : iIndepFun x₁ μ)
    (hx₁_ident : ∀ i, IdentDistrib (x₁ i) x₁₀ μ μ)
    (hmom : HasFiniteDirectMoments μ F fStar g x₁₀)
    (hb_kappa : BddAbove (kurtosisRatioSet μ F fStar g x₁₀ w))
    {nMinPos : ℕ} (hnMin : 0 < nMinPos)
    (hcnt : ∀ t, 0 < w t → nMinPos ≤ taskSampleCount M t)
    {C : ℝ} (hC : 1 < C) :
    μ.real {ω | C * ((1 / (T : ℝ)) * ∑ q ∈ M, (w q.1 / (taskSampleCount M q.1 : ℝ)) *
        ‖directDiff f fStar g q.1 (x₁ q.2 ω)‖ ^ 2) ≤
      weightedRecoveryError w g fStar f x₁₀ μ} ≤
      Real.exp (-(C - 1) ^ 2 * (nMinPos : ℝ) /
        (2 * C ^ 2 * kappaVal μ F fStar g x₁₀ w ^ 2)) := by
  obtain ⟨t₀, ht₀_mem⟩ := hw_pos
  have ht₀ : 0 < w t₀ := (mem_posWeightTasks w t₀).mp ht₀_mem
  have hT_pos : 0 < (T : ℝ) := Nat.cast_pos.mpr (lt_of_le_of_lt (Nat.zero_le t₀.1) t₀.2)
  let κ := kappaVal μ F fStar g x₁₀ w
  have hκ_ge1 : 1 ≤ κ := one_le_kappaVal hmom hb_kappa hf hne ht₀
  have hκ_pos : 0 < κ := lt_of_lt_of_le one_pos hκ_ge1
  let eTask : Fin T → ℝ := fun t ↦ w t * ∫ ω', ‖directDiff f fStar g t (x₁₀ ω')‖ ^ 2 ∂μ
  have heTask_nn : ∀ t, 0 ≤ eTask t := fun t ↦
    mul_nonneg (hw t) (integral_nonneg fun _ ↦ sq_nonneg _)
  have heTask_pos : ∀ t, 0 < w t → 0 < eTask t := fun t hwt ↦
    mul_pos hwt (hmom.second_pos f hf hne t)
  let S_tot : ℝ := ∑ t : Fin T, eTask t
  have hS_pos : 0 < S_tot := lt_of_lt_of_le (heTask_pos t₀ ht₀)
    (Finset.single_le_sum (fun t _ ↦ heTask_nn t) (Finset.mem_univ t₀))
  let Z : Fin m → Ω → ℝ := fun i ω ↦
    ∑ t ∈ (colSet M i).filter (fun s ↦ 0 < w s),
      (w t / (taskSampleCount M t : ℝ)) * ‖directDiff f fStar g t (x₁ i ω)‖ ^ 2
  have hZ_meas_fn : ∀ i : Fin m, Measurable
      (fun z : EuclideanSpace ℝ (Fin d_x) ↦
        ∑ t ∈ (colSet M i).filter (fun s ↦ 0 < w s),
          (w t / (taskSampleCount M t : ℝ)) * ‖directDiff f fStar g t z‖ ^ 2) :=
    fun i ↦ Finset.measurable_fun_sum _ fun t _ ↦
      measurable_const.mul ((hmom.directDiff_meas f hf t).norm.pow_const 2)
  have hZ_indep : iIndepFun Z μ := hx₁_indep.comp _ hZ_meas_fn
  have hZ_nn : ∀ i ω, 0 ≤ Z i ω := fun i ω ↦
    Finset.sum_nonneg fun t _ ↦ mul_nonneg
      (div_nonneg (hw t) (Nat.cast_nonneg _)) (sq_nonneg _)
  have hident_sq : ∀ i t,
      IdentDistrib (fun ω ↦ ‖directDiff f fStar g t (x₁ i ω)‖ ^ 2)
        (fun ω ↦ ‖directDiff f fStar g t (x₁₀ ω)‖ ^ 2) μ μ := fun i t ↦
    (hx₁_ident i).comp ((hmom.directDiff_meas f hf t).norm.pow_const 2)
  have hident_pow4 : ∀ i t,
      IdentDistrib (fun ω ↦ ‖directDiff f fStar g t (x₁ i ω)‖ ^ 4)
        (fun ω ↦ ‖directDiff f fStar g t (x₁₀ ω)‖ ^ 4) μ μ := fun i t ↦
    (hx₁_ident i).comp ((hmom.directDiff_meas f hf t).norm.pow_const 4)
  let mCol : Fin m → ℝ := fun i ↦
    ∑ t ∈ colSet M i, eTask t / (taskSampleCount M t : ℝ)
  have hmCol_sum : ∑ i : Fin m, mCol i = S_tot := by
    dsimp [mCol]
    rw [← sum_mem_eq_sum_colSet (M := M) (φ := fun t _ ↦ eTask t / (taskSampleCount M t : ℝ)),
      sum_mem_eq_sum_rowSet (M := M) (φ := fun t _ ↦ eTask t / (taskSampleCount M t : ℝ))]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [Finset.sum_const, ← taskSampleCount_def, nsmul_eq_mul]
    by_cases hwt : 0 < w t
    · have hnt : (taskSampleCount M t : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (lt_of_lt_of_le hnMin (hcnt t hwt)).ne'
      field_simp [hnt]
    · have hw0 : w t = 0 := le_antisymm (not_lt.mp hwt) (hw t)
      simp [eTask, hw0]
  have hmCol_sq_sum : ∑ i : Fin m, mCol i ^ 2 ≤ (1 / (nMinPos : ℝ)) * S_tot ^ 2 := by
    refine sum_colSet_sq_div_taskSampleCount_le M heTask_nn hnMin fun t het ↦ ?_
    refine hcnt t ?_
    by_contra hle
    have hw0 : w t = 0 := le_antisymm (not_lt.mp hle) (hw t)
    simp [eTask, hw0] at het
  let α : ℝ := (C - 1) * (nMinPos : ℝ) / (C ^ 2 * S_tot * κ ^ 2)
  have hα_pos : 0 < α := div_pos (mul_pos (sub_pos.mpr hC) (Nat.cast_pos.mpr hnMin))
    (by positivity)
  have hZ_exp_le : ∀ i : Fin m,
      ∫ ω, Real.exp (-C * α * Z i ω) ∂μ ≤
        Real.exp (-C * α * mCol i + (C ^ 2 * α ^ 2 / 2) * κ ^ 2 * mCol i ^ 2) := fun i ↦ by
    let Si := (colSet M i).filter (fun s ↦ 0 < w s)
    have hmCol_eq : mCol i = ∑ t ∈ Si, eTask t / (taskSampleCount M t : ℝ) := by
      dsimp [mCol, Si]
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      split_ifs with hwt
      · rfl
      · have hw0 : w t = 0 := le_antisymm (not_lt.mp hwt) (hw t)
        simp [eTask, hw0]
    by_cases hSi : Si.Nonempty
    · let k := Si.card
      have hk : 0 < k := Finset.card_pos.mpr hSi
      let eqv : Fin k ≃ Si := (Si.equivFin).symm
      let z_sub : Fin k → Ω → ℝ := fun j ω ↦
        (w (eqv j).1 / (taskSampleCount M (eqv j).1 : ℝ)) *
          ‖directDiff f fStar g (eqv j).1 (x₁ i ω)‖ ^ 2
      have hZ_sum_eq : ∀ ω, Z i ω = ∑ j : Fin k, z_sub j ω := fun ω ↦ by
        dsimp [Z, z_sub]
        rw [← Finset.sum_coe_sort Si]
        exact (Equiv.sum_comp eqv _).symm
      have hz_nn : ∀ j, ∀ᵐ ω ∂μ, 0 ≤ z_sub j ω := fun j ↦ .of_forall fun ω ↦
        mul_nonneg (div_nonneg (hw _) (Nat.cast_nonneg _)) (sq_nonneg _)
      have hz_int : ∀ j, Integrable (z_sub j) μ := fun j ↦
        ((hident_sq i (eqv j).1).integrable_iff.mpr
          (hmom.second_integrable f hf (eqv j).1)).const_mul _
      have hz_sq_int : ∀ j, Integrable (fun ω ↦ z_sub j ω ^ 2) μ := fun j ↦ by
        have heq : (fun ω ↦ z_sub j ω ^ 2) = fun ω ↦
            (w (eqv j).1 / (taskSampleCount M (eqv j).1 : ℝ)) ^ 2 *
              ‖directDiff f fStar g (eqv j).1 (x₁ i ω)‖ ^ 4 := by
          ext ω; dsimp [z_sub]; ring
        rw [heq]
        exact ((hident_pow4 i (eqv j).1).integrable_iff.mpr
          (hmom.fourth_integrable f hf (eqv j).1)).const_mul _
      have hz_mean_eq : ∀ j, ∫ ω, z_sub j ω ∂μ =
          eTask (eqv j).1 / (taskSampleCount M (eqv j).1 : ℝ) := fun j ↦ by
        dsimp [z_sub, eTask]
        rw [integral_const_mul, (hident_sq i (eqv j).1).integral_eq]
        ring
      have hz_mean_ne : ∀ j, ∫ ω, z_sub j ω ∂μ ≠ 0 := fun j ↦ by
        rw [hz_mean_eq j]
        have hwt : 0 < w (eqv j).1 := (Finset.mem_filter.mp (eqv j).2).2
        exact (div_pos (heTask_pos _ hwt)
          (Nat.cast_pos.mpr (lt_of_lt_of_le hnMin (hcnt _ hwt)))).ne'
      have hsup_le : Finset.univ.sup' ⟨⟨0, hk⟩, Finset.mem_univ _⟩
          (fun j ↦ (∫ ω, z_sub j ω ^ 2 ∂μ) / (∫ ω, z_sub j ω ∂μ) ^ 2) ≤ κ ^ 2 := by
        refine Finset.sup'_le _ _ fun j _ ↦ ?_
        let t := (eqv j).1
        have hwt : 0 < w t := (Finset.mem_filter.mp (eqv j).2).2
        have hnt_pos : (0 : ℝ) < taskSampleCount M t :=
          Nat.cast_pos.mpr (lt_of_lt_of_le hnMin (hcnt t hwt))
        have hc_ne : w t / (taskSampleCount M t : ℝ) ≠ 0 := (div_pos hwt hnt_pos).ne'
        have hnum : ∫ ω, z_sub j ω ^ 2 ∂μ =
            (w t / (taskSampleCount M t : ℝ)) ^ 2 *
              ∫ ω, ‖directDiff f fStar g t (x₁₀ ω)‖ ^ 4 ∂μ := by
          have heq : (fun ω ↦ z_sub j ω ^ 2) = fun ω ↦
              (w t / (taskSampleCount M t : ℝ)) ^ 2 *
                ‖directDiff f fStar g t (x₁ i ω)‖ ^ 4 := by
            ext ω; dsimp [z_sub, t]; ring
          rw [heq, integral_const_mul, (hident_pow4 i t).integral_eq]
        have hden : (∫ ω, z_sub j ω ∂μ) ^ 2 =
            (w t / (taskSampleCount M t : ℝ)) ^ 2 *
              (∫ ω, ‖directDiff f fStar g t (x₁₀ ω)‖ ^ 2 ∂μ) ^ 2 := by
          rw [hz_mean_eq j]; dsimp [eTask, t]; ring
        rw [hnum, hden, mul_div_mul_left _ _ (pow_ne_zero 2 hc_ne)]
        have h2_pos := hmom.second_pos f hf hne t
        have hle_k := le_kappaVal hb_kappa hf hne hwt
        have hsq_k := pow_le_pow_left₀
          (div_nonneg (Real.sqrt_nonneg _) h2_pos.le) hle_k 2
        rwa [div_pow, Real.sq_sqrt (integral_nonneg fun _ ↦ by positivity)] at hsq_k
      have hsingle := integral_exp_neg_mul_sum_le hk hα_pos.le hC z_sub hz_nn hz_int
        hz_sq_int hz_mean_ne
      have hsum_mean : ∑ j : Fin k, ∫ ω, z_sub j ω ∂μ = mCol i := by
        simp_rw [hz_mean_eq]
        rw [hmCol_eq, ← Finset.sum_coe_sort Si]
        exact Equiv.sum_comp eqv (fun s : Si ↦ eTask s.1 / (taskSampleCount M s.1 : ℝ))
      simp_rw [← hZ_sum_eq] at hsingle
      rw [hsum_mean] at hsingle
      refine hsingle.trans (Real.exp_le_exp.mpr ?_)
      have := mul_le_mul_of_nonneg_left hsup_le
        (by positivity : 0 ≤ (C ^ 2 * α ^ 2 / 2) * mCol i ^ 2)
      linarith
    · rw [Finset.not_nonempty_iff_eq_empty] at hSi
      have hZ0 : ∀ ω, Z i ω = 0 := fun ω ↦ by dsimp [Z]; change ∑ t ∈ Si, _ = 0; simp [hSi]
      have hm0 : mCol i = 0 := by rw [hmCol_eq, hSi, Finset.sum_empty]
      simp [hZ0, hm0]
  have hsum_Z_eq : ∀ ω, ∑ q ∈ M, (w q.1 / (taskSampleCount M q.1 : ℝ)) *
      ‖directDiff f fStar g q.1 (x₁ q.2 ω)‖ ^ 2 = ∑ i : Fin m, Z i ω := fun ω ↦ by
    rw [sum_mem_eq_sum_colSet M
      (fun t i ↦ (w t / (taskSampleCount M t : ℝ)) * ‖directDiff f fStar g t (x₁ i ω)‖ ^ 2)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    dsimp [Z]
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    split_ifs with hwt
    · rfl
    · have hw0 : w t = 0 := le_antisymm (not_lt.mp hwt) (hw t)
      simp [hw0]
  have hexp_Z_meas : ∀ i : Fin m, AEMeasurable (fun ω ↦ Real.exp (-C * α * Z i ω)) μ :=
    fun i ↦ Real.continuous_exp.measurable.comp_aemeasurable
      (((hZ_meas_fn i).comp_aemeasurable (hx₁_ident i).aemeasurable_fst).const_mul (-C * α))
  have hexp_Z_indep : iIndepFun (fun i ω ↦ Real.exp (-C * α * Z i ω)) μ :=
    hZ_indep.comp (fun _ x ↦ Real.exp (-C * α * x))
      (fun _ ↦ Real.continuous_exp.measurable.comp (measurable_id.const_mul _))
  have hexp_Z_bdd : ∀ i : Fin m, Integrable (fun ω ↦ Real.exp (-C * α * Z i ω)) μ := fun i ↦ by
    refine Integrable.mono' (integrable_const 1) (hexp_Z_meas i).aestronglyMeasurable
      (.of_forall fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff]
    have h1 : 0 ≤ C * α * Z i ω := mul_nonneg (by positivity) (hZ_nn i ω)
    linarith
  have hprod_int : ∫ ω, Real.exp (-C * α * ∑ i : Fin m, Z i ω) ∂μ =
      ∏ i : Fin m, ∫ ω, Real.exp (-C * α * Z i ω) ∂μ := by
    have heq : (fun ω ↦ Real.exp (-C * α * ∑ i : Fin m, Z i ω)) =
        fun ω ↦ ∏ i : Fin m, Real.exp (-C * α * Z i ω) := by
      ext ω; rw [Finset.mul_sum, Real.exp_sum]
    rw [heq]
    exact hexp_Z_indep.integral_fun_prod_eq_prod_integral
      fun i ↦ (hexp_Z_meas i).aestronglyMeasurable
  have htot_mgf : ∫ ω, Real.exp (-C * α * ∑ i : Fin m, Z i ω) ∂μ ≤
      Real.exp (-C * α * S_tot +
        (C ^ 2 * α ^ 2 * κ ^ 2 / (2 * (nMinPos : ℝ))) * S_tot ^ 2) := by
    rw [hprod_int]
    calc ∏ i : Fin m, ∫ ω, Real.exp (-C * α * Z i ω) ∂μ
        ≤ ∏ i : Fin m,
            Real.exp (-C * α * mCol i + (C ^ 2 * α ^ 2 / 2) * κ ^ 2 * mCol i ^ 2) :=
          Finset.prod_le_prod₀ (fun _ _ ↦ integral_nonneg fun _ ↦ (Real.exp_pos _).le)
            (fun i _ ↦ hZ_exp_le i)
      _ = Real.exp (-C * α * ∑ i : Fin m, mCol i +
            (C ^ 2 * α ^ 2 / 2) * κ ^ 2 * ∑ i : Fin m, mCol i ^ 2) := by
          rw [← Real.exp_sum, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      _ ≤ Real.exp (-C * α * S_tot +
            (C ^ 2 * α ^ 2 * κ ^ 2 / (2 * (nMinPos : ℝ))) * S_tot ^ 2) := by
          rw [hmCol_sum]
          refine Real.exp_le_exp.mpr ?_
          have hmul := mul_le_mul_of_nonneg_left hmCol_sq_sum
            (by positivity : 0 ≤ (C ^ 2 * α ^ 2 / 2) * κ ^ 2)
          linarith [show (C ^ 2 * α ^ 2 / 2) * κ ^ 2 * ((1 / (nMinPos : ℝ)) * S_tot ^ 2) =
            (C ^ 2 * α ^ 2 * κ ^ 2 / (2 * (nMinPos : ℝ))) * S_tot ^ 2 by ring]
  have hsum_int : Integrable (fun ω ↦ Real.exp (-C * α * ∑ i : Fin m, Z i ω)) μ := by
    refine Integrable.mono' (integrable_const 1) ?_ (.of_forall fun ω ↦ ?_)
    · have heq : (fun ω ↦ Real.exp (-C * α * ∑ i : Fin m, Z i ω)) =
          fun ω ↦ ∏ i : Fin m, Real.exp (-C * α * Z i ω) := by
        ext ω; rw [Finset.mul_sum, Real.exp_sum]
      rw [heq]
      exact Finset.aemeasurable_fun_prod Finset.univ (fun i _ ↦ hexp_Z_meas i)
        |>.aestronglyMeasurable
    · rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff]
      have hsn : 0 ≤ ∑ i : Fin m, Z i ω := Finset.sum_nonneg fun i _ ↦ hZ_nn i ω
      have h1 : 0 ≤ C * α * ∑ i : Fin m, Z i ω := mul_nonneg (by positivity) hsn
      linarith
  have hsub : {ω | C * ((1 / (T : ℝ)) * ∑ q ∈ M, (w q.1 / (taskSampleCount M q.1 : ℝ)) *
        ‖directDiff f fStar g q.1 (x₁ q.2 ω)‖ ^ 2) ≤
      weightedRecoveryError w g fStar f x₁₀ μ} ⊆
      {ω | Real.exp (-α * S_tot) ≤ Real.exp (-C * α * ∑ i : Fin m, Z i ω)} := fun ω hω ↦ by
    change C * ((1 / (T : ℝ)) * ∑ q ∈ M, _) ≤ weightedRecoveryError w g fStar f x₁₀ μ at hω
    rw [weightedRecoveryError_def, hsum_Z_eq ω] at hω
    have hmulT := mul_le_mul_of_nonneg_left hω hT_pos.le
    have hlhs : (T : ℝ) * (C * ((1 / (T : ℝ)) * ∑ i : Fin m, Z i ω)) =
        C * ∑ i : Fin m, Z i ω := by field_simp [hT_pos.ne']
    have hrhs : (T : ℝ) * ((1 / (T : ℝ)) * ∑ t : Fin T,
        w t * ∫ ω', ‖directDiff f fStar g t (x₁₀ ω')‖ ^ 2 ∂μ) = S_tot := by
      dsimp [S_tot, eTask]; field_simp [hT_pos.ne']
    rw [hlhs, hrhs] at hmulT
    change Real.exp (-α * S_tot) ≤ Real.exp (-C * α * ∑ i : Fin m, Z i ω)
    rw [Real.exp_le_exp]
    linarith [mul_le_mul_of_nonneg_left hmulT hα_pos.le]
  have hmarkov := mul_meas_ge_le_integral_of_nonneg
    (.of_forall fun _ ↦ (Real.exp_pos _).le) hsum_int (Real.exp (-α * S_tot))
  calc μ.real {ω | C * ((1 / (T : ℝ)) * ∑ q ∈ M, (w q.1 / (taskSampleCount M q.1 : ℝ)) *
          ‖directDiff f fStar g q.1 (x₁ q.2 ω)‖ ^ 2) ≤
        weightedRecoveryError w g fStar f x₁₀ μ}
      ≤ μ.real {ω | Real.exp (-α * S_tot) ≤ Real.exp (-C * α * ∑ i : Fin m, Z i ω)} :=
        measureReal_mono hsub
    _ = Real.exp (α * S_tot) * (Real.exp (-α * S_tot) *
          μ.real {ω | Real.exp (-α * S_tot) ≤ Real.exp (-C * α * ∑ i : Fin m, Z i ω)}) := by
        rw [← mul_assoc, ← Real.exp_add]; simp
    _ ≤ Real.exp (α * S_tot) * ∫ ω, Real.exp (-C * α * ∑ i : Fin m, Z i ω) ∂μ :=
        mul_le_mul_of_nonneg_left hmarkov (Real.exp_pos _).le
    _ ≤ Real.exp (α * S_tot) *
          Real.exp (-C * α * S_tot +
            (C ^ 2 * α ^ 2 * κ ^ 2 / (2 * (nMinPos : ℝ))) * S_tot ^ 2) :=
        mul_le_mul_of_nonneg_left htot_mgf (Real.exp_pos _).le
    _ = Real.exp (-(C - 1) ^ 2 * (nMinPos : ℝ) / (2 * C ^ 2 * κ ^ 2)) := by
        rw [← Real.exp_add]; congr 1
        dsimp [α]
        have hC_ne : C ≠ 0 := by linarith
        have hS_ne : S_tot ≠ 0 := hS_pos.ne'
        have hκ_ne : κ ≠ 0 := hκ_pos.ne'
        have hn_ne : (nMinPos : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hnMin.ne'
        field_simp; ring

/-- When `2 ≤ C`, `(C - 1)^2 ≥ C - 1`, recovering the printed exponent of `lemma:er-point-wise-lhs`.
-/
lemma prob_empirical_le_population_le_of_two_le {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {d_x d_y T m : ℕ}
    (M : Finset (Fin T × Fin m)) {w : Fin T → ℝ} (hw : ∀ t, 0 ≤ w t)
    (hw_pos : (posWeightTasks w).Nonempty)
    {F : Set (EuclideanSpace ℝ (Fin d_x) → EuclideanSpace ℝ (Fin d_y))}
    {fStar f : EuclideanSpace ℝ (Fin d_x) → EuclideanSpace ℝ (Fin d_y)}
    (hf : f ∈ F) (hne : f ≠ fStar)
    {g : ∀ t : Fin T, (Fin t.1 → EuclideanSpace ℝ (Fin d_x)) → EuclideanSpace ℝ (Fin d_x)}
    {x₁₀ : Ω → EuclideanSpace ℝ (Fin d_x)}
    {x₁ : Fin m → Ω → EuclideanSpace ℝ (Fin d_x)}
    (hx₁_indep : iIndepFun x₁ μ)
    (hx₁_ident : ∀ i, IdentDistrib (x₁ i) x₁₀ μ μ)
    (hmom : HasFiniteDirectMoments μ F fStar g x₁₀)
    (hb_kappa : BddAbove (kurtosisRatioSet μ F fStar g x₁₀ w))
    {nMinPos : ℕ} (hnMin : 0 < nMinPos)
    (hcnt : ∀ t, 0 < w t → nMinPos ≤ taskSampleCount M t)
    {C : ℝ} (hC : 2 ≤ C) :
    μ.real {ω | C * ((1 / (T : ℝ)) * ∑ q ∈ M, (w q.1 / (taskSampleCount M q.1 : ℝ)) *
        ‖directDiff f fStar g q.1 (x₁ q.2 ω)‖ ^ 2) ≤
      weightedRecoveryError w g fStar f x₁₀ μ} ≤
      Real.exp (-(C - 1) * (nMinPos : ℝ) /
        (2 * C ^ 2 * kappaVal μ F fStar g x₁₀ w ^ 2)) := by
  refine (prob_empirical_le_population_le M hw hw_pos hf hne hx₁_indep hx₁_ident hmom
    hb_kappa hnMin hcnt (by linarith : 1 < C)).trans (Real.exp_le_exp.mpr ?_)
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  have hcm1 : 1 ≤ C - 1 := by linarith
  have hn_nn : 0 ≤ (nMinPos : ℝ) := Nat.cast_nonneg _
  have hsq : C - 1 ≤ (C - 1) ^ 2 := by nlinarith
  nlinarith

/-- Strict positivity tail bound `P(0 < Q(f, C)) ≤ exp (-(C - 1)^2 * nMinPos / (2 * C^2 * κ^2))`,
valid for all `f ∈ F` (including `f = fStar` and `w = 0`, where `{0 < Q} = ∅`). -/
lemma prob_QTerm_pos_le {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {d_x d_y T m : ℕ}
    (M : Finset (Fin T × Fin m)) {w : Fin T → ℝ} (hw : ∀ t, 0 ≤ w t)
    {F : Set (EuclideanSpace ℝ (Fin d_x) → EuclideanSpace ℝ (Fin d_y))}
    {fStar f : EuclideanSpace ℝ (Fin d_x) → EuclideanSpace ℝ (Fin d_y)} (hf : f ∈ F)
    {g : ∀ t : Fin T, (Fin t.1 → EuclideanSpace ℝ (Fin d_x)) → EuclideanSpace ℝ (Fin d_x)}
    {x₁₀ : Ω → EuclideanSpace ℝ (Fin d_x)}
    {x₁ : Fin m → Ω → EuclideanSpace ℝ (Fin d_x)}
    (hx₁_indep : iIndepFun x₁ μ)
    (hx₁_ident : ∀ i, IdentDistrib (x₁ i) x₁₀ μ μ)
    (hmom : HasFiniteDirectMoments μ F fStar g x₁₀)
    (hb_kappa : BddAbove (kurtosisRatioSet μ F fStar g x₁₀ w))
    {nMinPos : ℕ} (hnMin : 0 < nMinPos)
    (hcnt : ∀ t, 0 < w t → nMinPos ≤ taskSampleCount M t)
    {C : ℝ} (hC : 1 < C) :
    μ.real {ω | 0 < QTerm M w g fStar f x₁₀ x₁ μ C ω} ≤
      Real.exp (-(C - 1) ^ 2 * (nMinPos : ℝ) /
        (2 * C ^ 2 * kappaVal μ F fStar g x₁₀ w ^ 2)) := by
  by_cases hne_f : f = fStar
  · subst hne_f
    simp only [QTerm_self, lt_self_iff_false, Set.ofPred_false, measureReal_empty]
    exact (Real.exp_pos _).le
  · by_cases hw_pos : (posWeightTasks w).Nonempty
    · have hsub : {ω | 0 < QTerm M w g fStar f x₁₀ x₁ μ C ω} ⊆
          {ω | C * ((1 / (T : ℝ)) * ∑ q ∈ M, (w q.1 / (taskSampleCount M q.1 : ℝ)) *
              ‖directDiff f fStar g q.1 (x₁ q.2 ω)‖ ^ 2) ≤
            weightedRecoveryError w g fStar f x₁₀ μ} := fun ω hω ↦ by
        change 0 < QTerm M w g fStar f x₁₀ x₁ μ C ω at hω
        rw [QTerm_def] at hω
        have hpop_le : (1 / (T : ℝ)) * ∑ q ∈ M, (w q.1 / (taskSampleCount M q.1 : ℝ)) *
            (∫ ω', ‖directDiff f fStar g q.1 (x₁₀ ω')‖ ^ 2 ∂μ) ≤
            weightedRecoveryError w g fStar f x₁₀ μ := by
          rw [weightedRecoveryError_def, sum_mem_eq_sum_rowSet M
            (fun t _ ↦ (w t / (taskSampleCount M t : ℝ)) *
              ∫ ω', ‖directDiff f fStar g t (x₁₀ ω')‖ ^ 2 ∂μ)]
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun t _ ↦ ?_)
            (one_div_nonneg.mpr (Nat.cast_nonneg _))
          rw [Finset.sum_const, ← taskSampleCount_def, nsmul_eq_mul]
          by_cases hnt : taskSampleCount M t = 0
          · rw [hnt, Nat.cast_zero, zero_mul]
            exact mul_nonneg (hw t) (integral_nonneg fun _ ↦ sq_nonneg _)
          · rw [← mul_assoc, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hnt)]
        have hsplit : (1 / (T : ℝ)) * ∑ q ∈ M, (w q.1 / (taskSampleCount M q.1 : ℝ)) *
              ((∫ ω', ‖directDiff f fStar g q.1 (x₁₀ ω')‖ ^ 2 ∂μ) -
                C * ‖directDiff f fStar g q.1 (x₁ q.2 ω)‖ ^ 2) =
            (1 / (T : ℝ)) * ∑ q ∈ M, (w q.1 / (taskSampleCount M q.1 : ℝ)) *
              (∫ ω', ‖directDiff f fStar g q.1 (x₁₀ ω')‖ ^ 2 ∂μ) -
            C * ((1 / (T : ℝ)) * ∑ q ∈ M, (w q.1 / (taskSampleCount M q.1 : ℝ)) *
              ‖directDiff f fStar g q.1 (x₁ q.2 ω)‖ ^ 2) := by
          rw [mul_comm C _, mul_assoc, ← mul_sub]; congr 1
          rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun _ _ ↦ by ring
        rw [hsplit] at hω
        change _ ≤ weightedRecoveryError w g fStar f x₁₀ μ
        linarith
      exact (measureReal_mono hsub).trans (prob_empirical_le_population_le M hw hw_pos hf hne_f
        hx₁_indep hx₁_ident hmom hb_kappa hnMin hcnt hC)
    · have hw0 : ∀ t, w t = 0 := fun t ↦ le_antisymm
        (not_lt.mp fun hlt ↦ hw_pos ⟨t, (mem_posWeightTasks w t).mpr hlt⟩) (hw t)
      have hQ0 : ∀ ω, QTerm M w g fStar f x₁₀ x₁ μ C ω = 0 := fun ω ↦ by
        simp [QTerm_def, hw0]
      simp only [hQ0, lt_self_iff_false, Set.ofPred_false, measureReal_empty]
      exact (Real.exp_pos _).le

/-- Uniform high-probability upper bound on `QTerm` across `functionClass Θ fParam`
(repaired `prop:final_e_1_n`). -/
lemma prob_exists_QTerm_gt_le {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {d_x d_y p T m : ℕ}
    (M : Finset (Fin T × Fin m)) {w : Fin T → ℝ} (hw : ∀ t, 0 ≤ w t)
    {Θ : Set (EuclideanSpace ℝ (Fin p))}
    {fParam : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin d_x) → EuclideanSpace ℝ (Fin d_y)}
    {fStar : EuclideanSpace ℝ (Fin d_x) → EuclideanSpace ℝ (Fin d_y)}
    {g : ∀ t : Fin T, (Fin t.1 → EuclideanSpace ℝ (Fin d_x)) → EuclideanSpace ℝ (Fin d_x)}
    {normF : (EuclideanSpace ℝ (Fin d_x) → EuclideanSpace ℝ (Fin d_y)) → ℝ}
    {L_F L_G σ r_x ε C : ℝ} {K_G : ℝ → ℝ}
    {x₁₀ : Ω → EuclideanSpace ℝ (Fin d_x)}
    {x₁ : Fin m → Ω → EuclideanSpace ℝ (Fin d_x)}
    (hσ : 0 ≤ σ) (hr_x : 2 * σ < r_x) (hC : 1 < C)
    (hx₁₀ : IsSubGaussianCoordVec x₁₀ (σ ^ 2 / (d_x : ℝ)) μ)
    (hx₁_subG : ∀ i, IsSubGaussianCoordVec (x₁ i) (σ ^ 2 / (d_x : ℝ)) μ)
    (hx₁_indep : iIndepFun x₁ μ)
    (hx₁_ident : ∀ i, IdentDistrib (x₁ i) x₁₀ μ μ)
    (hΘ : IsRealizableBoundedParam Θ fParam fStar)
    (hmom : HasFiniteDirectMoments μ (functionClass Θ fParam) fStar g x₁₀)
    (hb_kappa : BddAbove (kurtosisRatioSet μ (functionClass Θ fParam) fStar g x₁₀ w))
    (hlip : IsDirectDiffLipschitz Θ fParam fStar g normF L_F L_G K_G)
    {nMinPos : ℕ} (hnMin : 0 < nMinPos)
    (hcnt : ∀ t, 0 < w t → nMinPos ≤ taskSampleCount M t)
    {N_F : Finset (EuclideanSpace ℝ (Fin d_x) → EuclideanSpace ℝ (Fin d_y))}
    (hNF_sub : (N_F : Set _) ⊆ functionClass Θ fParam)
    (hNF_net : ∀ f ∈ functionClass Θ fParam, ∃ f' ∈ N_F, normF (f - f') ≤ ε) :
    μ.real {ω | ∃ f ∈ functionClass Θ fParam,
        2 * Bsq (functionClass Θ fParam) g fStar w r_x x₁₀ μ +
          (C + 1) * wAvg T w * K_G r_x * ε <
        QTerm M w g fStar f x₁₀ x₁ μ C ω} ≤
      (N_F.card : ℝ) * Real.exp (-(C - 1) ^ 2 * (nMinPos : ℝ) /
          (2 * C ^ 2 * kappaVal μ (functionClass Θ fParam) fStar g x₁₀ w ^ 2)) +
        (m : ℝ) * Real.exp (-(d_x : ℝ) * (r_x - 2 * σ) ^ 2 / (128 * σ ^ 2)) := by
  let F := functionClass Θ fParam
  have hr_x_nn : 0 ≤ r_x := by linarith
  have hb_bsq := bddAbove_bsqSet_of_assumptions (w := w) hx₁₀ hΘ hlip hr_x_nn
  let E_net : Set Ω := {ω | ∃ f' ∈ N_F, 0 < QTerm M w g fStar f' x₁₀ x₁ μ C ω}
  let E_rad : Set Ω := {ω | ∃ i : Fin m, r_x < ‖x₁ i ω‖}
  have htrunc_int : ∀ h ∈ F, ∀ t : Fin T,
      Integrable (fun ω ↦ ‖truncDirectDiff h fStar g r_x t (x₁₀ ω)‖ ^ 2) μ := fun h hh t ↦ by
    let C₁ : ℝ := ‖directDiff h fStar g t 0‖ + L_G * r_x
    simp_rw [truncDirectDiff_eq]
    refine Integrable.mono' (integrable_const (C₁ ^ 2))
      (((hmom.directDiff_meas h hh t).comp (measurable_ballProj r_x)).comp_aemeasurable
        hx₁₀.aemeasurable |>.norm.pow_const 2).aestronglyMeasurable (.of_forall fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
    calc ‖directDiff h fStar g t (ballProj r_x (x₁₀ ω))‖
        ≤ ‖directDiff h fStar g t (ballProj r_x (x₁₀ ω)) - directDiff h fStar g t 0‖ +
            ‖directDiff h fStar g t 0‖ := norm_le_norm_sub_add _ _
      _ ≤ L_G * ‖ballProj r_x (x₁₀ ω)‖ + ‖directDiff h fStar g t 0‖ := add_le_add
          (by simpa using hlip.directDiff_lipschitz_z h hh t (ballProj r_x (x₁₀ ω)) 0) le_rfl
      _ ≤ C₁ := by
          dsimp [C₁]
          linarith [mul_le_mul_of_nonneg_left (norm_ballProj_le hr_x_nn (x₁₀ ω)) hlip.L_G_pos.le]
  have hsum_M_pop : ∀ α : Fin T → ℝ,
      (1 / (T : ℝ)) * ∑ q ∈ M, (w q.1 / (taskSampleCount M q.1 : ℝ)) * α q.1 =
      (1 / (T : ℝ)) * ∑ t : Fin T, w t * α t := fun α ↦ by
    congr 1
    rw [sum_mem_eq_sum_rowSet M (fun t _ ↦ (w t / (taskSampleCount M t : ℝ)) * α t)]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [Finset.sum_const, ← taskSampleCount_def, nsmul_eq_mul]
    by_cases hwt : 0 < w t
    · have hnt : (taskSampleCount M t : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (lt_of_lt_of_le hnMin (hcnt t hwt)).ne'
      rw [← mul_assoc, mul_div_cancel₀ _ hnt]
    · have hw0 : w t = 0 := le_antisymm (not_lt.mp hwt) (hw t)
      simp [hw0]
  have hsub : {ω | ∃ f ∈ F,
      2 * Bsq F g fStar w r_x x₁₀ μ + (C + 1) * wAvg T w * K_G r_x * ε <
        QTerm M w g fStar f x₁₀ x₁ μ C ω} ⊆ E_net ∪ E_rad := fun ω hω ↦ by
    by_contra hnot
    simp only [Set.mem_union, not_or, E_net, E_rad, Set.mem_ofPred, not_exists, not_and,
      not_lt] at hnot
    obtain ⟨hQ_le, hrad_le⟩ := hnot
    rcases hω with ⟨f, hf, hQ_gt⟩
    obtain ⟨f', hf'_mem, hff'⟩ := hNF_net f hf
    have hf'_in_F : f' ∈ F := hNF_sub (Finset.mem_coe.mpr hf'_mem)
    have hpt_trunc_diff : ∀ t : Fin T, ∀ z : EuclideanSpace ℝ (Fin d_x),
        |‖truncDirectDiff f fStar g r_x t z‖ ^ 2 -
          ‖truncDirectDiff f' fStar g r_x t z‖ ^ 2| ≤ K_G r_x * ε := fun t z ↦ by
      rw [truncDirectDiff_eq, truncDirectDiff_eq]
      exact (hlip.directDiff_sq_lipschitz_f r_x hr_x_nn f hf f' hf'_in_F t
        (ballProj r_x z) (norm_ballProj_le hr_x_nn z)).trans
        (mul_le_mul_of_nonneg_left hff' (hlip.K_G_nonneg r_x hr_x_nn))
    have hpop_f_le : (1 / (T : ℝ)) * ∑ t : Fin T,
          w t * ∫ ω', ‖directDiff f fStar g t (x₁₀ ω')‖ ^ 2 ∂μ -
        (1 / (T : ℝ)) * ∑ t : Fin T,
          w t * ∫ ω', ‖truncDirectDiff f fStar g r_x t (x₁₀ ω')‖ ^ 2 ∂μ ≤
        Bsq F g fStar w r_x x₁₀ μ := by
      have heq : (1 / (T : ℝ)) * ∑ t : Fin T,
            w t * ∫ ω', ‖directDiff f fStar g t (x₁₀ ω')‖ ^ 2 ∂μ -
          (1 / (T : ℝ)) * ∑ t : Fin T,
            w t * ∫ ω', ‖truncDirectDiff f fStar g r_x t (x₁₀ ω')‖ ^ 2 ∂μ =
          -((1 / (T : ℝ)) * ∑ t : Fin T, w t *
            ∫ ω', (‖truncDirectDiff f fStar g r_x t (x₁₀ ω')‖ ^ 2 -
              ‖directDiff f fStar g t (x₁₀ ω')‖ ^ 2) ∂μ) := by
        rw [← mul_sub, ← Finset.sum_sub_distrib, ← mul_neg, ← Finset.sum_neg_distrib]
        congr 1; refine Finset.sum_congr rfl fun t _ ↦ ?_
        rw [integral_sub (htrunc_int f hf t) (hmom.second_integrable f hf t)]; ring
      rw [heq]
      exact (neg_le_abs _).trans (abs_diff_trunc_le_Bsq hb_bsq hf)
    have hpop_f'_le : (1 / (T : ℝ)) * ∑ t : Fin T,
          w t * ∫ ω', ‖truncDirectDiff f' fStar g r_x t (x₁₀ ω')‖ ^ 2 ∂μ -
        (1 / (T : ℝ)) * ∑ t : Fin T,
          w t * ∫ ω', ‖directDiff f' fStar g t (x₁₀ ω')‖ ^ 2 ∂μ ≤
        Bsq F g fStar w r_x x₁₀ μ := by
      have heq : (1 / (T : ℝ)) * ∑ t : Fin T,
            w t * ∫ ω', ‖truncDirectDiff f' fStar g r_x t (x₁₀ ω')‖ ^ 2 ∂μ -
          (1 / (T : ℝ)) * ∑ t : Fin T,
            w t * ∫ ω', ‖directDiff f' fStar g t (x₁₀ ω')‖ ^ 2 ∂μ =
          (1 / (T : ℝ)) * ∑ t : Fin T, w t *
            ∫ ω', (‖truncDirectDiff f' fStar g r_x t (x₁₀ ω')‖ ^ 2 -
              ‖directDiff f' fStar g t (x₁₀ ω')‖ ^ 2) ∂μ := by
        rw [← mul_sub, ← Finset.sum_sub_distrib]
        congr 1; refine Finset.sum_congr rfl fun t _ ↦ ?_
        rw [integral_sub (htrunc_int f' hf'_in_F t) (hmom.second_integrable f' hf'_in_F t)]; ring
      rw [heq]
      exact (le_abs_self _).trans (abs_diff_trunc_le_Bsq hb_bsq hf'_in_F)
    have hpop_lip : (1 / (T : ℝ)) * ∑ t : Fin T,
          w t * ∫ ω', ‖truncDirectDiff f fStar g r_x t (x₁₀ ω')‖ ^ 2 ∂μ -
        (1 / (T : ℝ)) * ∑ t : Fin T,
          w t * ∫ ω', ‖truncDirectDiff f' fStar g r_x t (x₁₀ ω')‖ ^ 2 ∂μ ≤
        wAvg T w * (K_G r_x * ε) := by
      rw [← mul_sub, ← Finset.sum_sub_distrib]
      calc (1 / (T : ℝ)) * ∑ t : Fin T,
            (w t * ∫ ω', ‖truncDirectDiff f fStar g r_x t (x₁₀ ω')‖ ^ 2 ∂μ -
              w t * ∫ ω', ‖truncDirectDiff f' fStar g r_x t (x₁₀ ω')‖ ^ 2 ∂μ)
          ≤ (1 / (T : ℝ)) * ∑ t : Fin T, w t * (K_G r_x * ε) := by
            refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun t _ ↦ ?_)
              (one_div_nonneg.mpr (Nat.cast_nonneg T))
            rw [← mul_sub, ← integral_sub (htrunc_int f hf t) (htrunc_int f' hf'_in_F t)]
            refine mul_le_mul_of_nonneg_left ?_ (hw t)
            calc ∫ ω', (‖truncDirectDiff f fStar g r_x t (x₁₀ ω')‖ ^ 2 -
                  ‖truncDirectDiff f' fStar g r_x t (x₁₀ ω')‖ ^ 2) ∂μ
                ≤ ∫ _ω', (K_G r_x * ε) ∂μ :=
                  integral_mono ((htrunc_int f hf t).sub (htrunc_int f' hf'_in_F t))
                    (integrable_const _) fun ω' ↦
                    (le_abs_self _).trans (hpt_trunc_diff t (x₁₀ ω'))
              _ = K_G r_x * ε := by rw [integral_const, probReal_univ, smul_eq_mul, one_mul]
        _ = wAvg T w * (K_G r_x * ε) := by rw [← Finset.sum_mul, wAvg_def]; ring
    have hemp_lip : C * ((1 / (T : ℝ)) * ∑ q ∈ M, (w q.1 / (taskSampleCount M q.1 : ℝ)) *
          ‖directDiff f' fStar g q.1 (x₁ q.2 ω)‖ ^ 2) -
        C * ((1 / (T : ℝ)) * ∑ q ∈ M, (w q.1 / (taskSampleCount M q.1 : ℝ)) *
          ‖directDiff f fStar g q.1 (x₁ q.2 ω)‖ ^ 2) ≤
        C * wAvg T w * (K_G r_x * ε) := by
      rw [← mul_sub, ← mul_sub, ← Finset.sum_sub_distrib]
      calc C * ((1 / (T : ℝ)) * ∑ q ∈ M, ((w q.1 / (taskSampleCount M q.1 : ℝ)) *
              ‖directDiff f' fStar g q.1 (x₁ q.2 ω)‖ ^ 2 -
            (w q.1 / (taskSampleCount M q.1 : ℝ)) *
              ‖directDiff f fStar g q.1 (x₁ q.2 ω)‖ ^ 2))
          ≤ C * ((1 / (T : ℝ)) * ∑ q ∈ M, (w q.1 / (taskSampleCount M q.1 : ℝ)) *
              (K_G r_x * ε)) := by
            refine mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun q _ ↦ ?_)
                (one_div_nonneg.mpr (Nat.cast_nonneg T))) (by linarith : 0 ≤ C)
            rw [← mul_sub, ← truncDirectDiff_eq_of_norm_le f' fStar g q.1 (hrad_le q.2),
              ← truncDirectDiff_eq_of_norm_le f fStar g q.1 (hrad_le q.2)]
            refine mul_le_mul_of_nonneg_left ?_ (div_nonneg (hw q.1) (Nat.cast_nonneg _))
            exact (le_abs_self _).trans (by
              rw [abs_sub_comm]; exact hpt_trunc_diff q.1 (x₁ q.2 ω))
        _ = C * wAvg T w * (K_G r_x * ε) := by
            rw [hsum_M_pop (fun _ ↦ K_G r_x * ε), ← Finset.sum_mul, wAvg_def]; ring
    have hQ_f_split : QTerm M w g fStar f x₁₀ x₁ μ C ω =
        (1 / (T : ℝ)) * ∑ t : Fin T, w t * ∫ ω', ‖directDiff f fStar g t (x₁₀ ω')‖ ^ 2 ∂μ -
          C * ((1 / (T : ℝ)) * ∑ q ∈ M, (w q.1 / (taskSampleCount M q.1 : ℝ)) *
            ‖directDiff f fStar g q.1 (x₁ q.2 ω)‖ ^ 2) := by
      rw [QTerm_def, ← hsum_M_pop, mul_comm C _, mul_assoc, ← mul_sub]; congr 1
      rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    have hQ_f'_split : QTerm M w g fStar f' x₁₀ x₁ μ C ω =
        (1 / (T : ℝ)) * ∑ t : Fin T, w t * ∫ ω', ‖directDiff f' fStar g t (x₁₀ ω')‖ ^ 2 ∂μ -
          C * ((1 / (T : ℝ)) * ∑ q ∈ M, (w q.1 / (taskSampleCount M q.1 : ℝ)) *
            ‖directDiff f' fStar g q.1 (x₁ q.2 ω)‖ ^ 2) := by
      rw [QTerm_def, ← hsum_M_pop, mul_comm C _, mul_assoc, ← mul_sub]; congr 1
      rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    have hQf'_nonpos := hQ_le f' hf'_mem
    rw [hQ_f_split] at hQ_gt
    rw [hQ_f'_split] at hQf'_nonpos
    linarith
  have hE_net_le : μ.real E_net ≤ (N_F.card : ℝ) *
      Real.exp (-(C - 1) ^ 2 * (nMinPos : ℝ) /
        (2 * C ^ 2 * kappaVal μ F fStar g x₁₀ w ^ 2)) := by
    have heq : E_net = ⋃ f' ∈ N_F, {ω | 0 < QTerm M w g fStar f' x₁₀ x₁ μ C ω} := by
      ext ω; simp [E_net]
    rw [heq]
    calc μ.real (⋃ f' ∈ N_F, {ω | 0 < QTerm M w g fStar f' x₁₀ x₁ μ C ω})
        ≤ ∑ f' ∈ N_F, μ.real {ω | 0 < QTerm M w g fStar f' x₁₀ x₁ μ C ω} :=
          measureReal_biUnion_finset_le _ _
      _ ≤ ∑ _f' ∈ N_F, Real.exp (-(C - 1) ^ 2 * (nMinPos : ℝ) /
            (2 * C ^ 2 * kappaVal μ F fStar g x₁₀ w ^ 2)) :=
          Finset.sum_le_sum fun f' hf' ↦ prob_QTerm_pos_le M hw
            (hNF_sub (Finset.mem_coe.mpr hf')) hx₁_indep hx₁_ident hmom hb_kappa hnMin hcnt hC
      _ = (N_F.card : ℝ) * Real.exp (-(C - 1) ^ 2 * (nMinPos : ℝ) /
            (2 * C ^ 2 * kappaVal μ F fStar g x₁₀ w ^ 2)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
  have hE_rad_le : μ.real E_rad ≤
      (m : ℝ) * Real.exp (-(d_x : ℝ) * (r_x - 2 * σ) ^ 2 / (128 * σ ^ 2)) :=
    prob_exists_norm_gt_le hσ hr_x hx₁_subG
  exact (measureReal_mono hsub).trans ((measureReal_union_le _ _).trans
    (add_le_add hE_net_le hE_rad_le))

end EmpiricalLowerTail

end Papers.arxiv_2604_17578
