module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sahani Pathiraja, Wilhelm Stannat,
   "Analysis of the feedback particle filter with diffusion map based approximation of the
   gain", arXiv:2109.02761, https://arxiv.org/abs/2109.02761, DOI:
   https://doi.org/10.3934/fods.2021023. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2109_02761.EmpiricalSLLNCore

import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Empirical Law of Large Numbers Gain Bound on Compact Balls

This module proves a general operator Monte Carlo `L²` bound on `B(0, R)`, the `O(N⁻¹)`
mean-square empirical gain approximation bound (Lemma 4.6) on `B(0, R)`, and product-space
Fubini corollaries for common-noise conditional propagation of chaos.

All results in this file are proved under standard Lean axioms.
-/

open MeasureTheory ProbabilityTheory
open scoped BigOperators RealInnerProductSpace

namespace Papers.arxiv_2109_02761

public section
noncomputable section

variable {d N : ℕ}

/-! ### General Operator Monte Carlo `L²` Bound on `B(0, R)` -/

section OperatorMonteCarloL2

/-- Explicit `N`- and `d`-independent constant for the operator Monte Carlo `L²` bound
on `B(0, R)`. -/
def opErrConst (ε R c₀ B_f M_f V_f : ℝ) : ℝ :=
  (2 / (ballMinKernel ε R) ^ 2) *
    (2 * (B_f + M_f) ^ 2 / (c₀ * ballMinKernel ε R) + 4 * V_f +
      4 * M_f ^ 2 * (c₀⁻¹ * Real.exp (9 * R ^ 2 / (4 * ε))) +
      (B_f + M_f) ^ 2 / (c₀ * ballMinKernel ε R) ^ 3)

theorem opErrConst_def :
    opErrConst = fun ε R c₀ B_f M_f V_f ↦ (2 / (ballMinKernel ε R) ^ 2) *
      (2 * (B_f + M_f) ^ 2 / (c₀ * ballMinKernel ε R) + 4 * V_f +
        4 * M_f ^ 2 * (c₀⁻¹ * Real.exp (9 * R ^ 2 / (4 * ε))) +
        (B_f + M_f) ^ 2 / (c₀ * ballMinKernel ε R) ^ 3) := by rfl

@[simp] theorem opErrConst_apply (ε R c₀ B_f M_f V_f : ℝ) :
    opErrConst ε R c₀ B_f M_f V_f = (2 / (ballMinKernel ε R) ^ 2) *
      (2 * (B_f + M_f) ^ 2 / (c₀ * ballMinKernel ε R) + 4 * V_f +
        4 * M_f ^ 2 * (c₀⁻¹ * Real.exp (9 * R ^ 2 / (4 * ε))) +
        (B_f + M_f) ^ 2 / (c₀ * ballMinKernel ε R) ^ 3) := by rfl

theorem opErrConst_nonneg {ε R c₀ B_f M_f V_f : ℝ} (hc₀_pos : 0 < c₀) (hV : 0 ≤ V_f) :
    0 ≤ opErrConst ε R c₀ B_f M_f V_f := by
  rw [opErrConst_apply]
  have := ballMinKernel_pos ε R
  positivity

/-- General Monte Carlo `L²` approximation bound for the empirical diffusion map operator
against `transDensityMeas` on the compact-ball event `∀ m, ‖Xbar m ω‖ ≤ R`. -/
theorem integral_sq_empOp_sub_measOp_le_on_ball [NeZero N]
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    [MeasurableSpace F] [BorelSpace F] [SecondCountableTopology F]
    {μ : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure μ]
    {ε R c₀ B_f M_f V_f : ℝ}
    (hε : 0 < ε) (hR : 0 ≤ R) (hc₀_pos : 0 < c₀)
    (hc₀ : c₀ ≤ (μ (Metric.closedBall 0 R)).toReal)
    (hB_nn : 0 ≤ B_f) (hM_nn : 0 ≤ M_f) (hV_nn : 0 ≤ V_f)
    {Xbar : Fin N → Ω → EuclideanSpace ℝ (Fin d)}
    (hXbar_meas : ∀ m, Measurable (Xbar m))
    (hXbar_indep : iIndepFun Xbar P)
    (hXbar_law : ∀ m, P.map (Xbar m) = μ)
    {f : EuclideanSpace ℝ (Fin d) → F} (hf_meas : Measurable f)
    (hf_ball : ∀ x, ‖x‖ ≤ R → ‖f x‖ ≤ B_f)
    (hf_int : ∀ x, ‖x‖ ≤ R → Integrable (fun y ↦ qTildeMeas ε μ x y • f y) μ)
    (hf_mean_bd : ∀ x, ‖x‖ ≤ R → ‖∫ y, transDensityMeas ε μ x y • f y ∂μ‖ ≤ M_f)
    (hf_sq_int : ∀ x, ‖x‖ ≤ R → Integrable (fun y ↦ ‖f y‖ ^ 2 * qTildeMeas ε μ x y ^ 2) μ)
    (hf_var : ∀ x, ‖x‖ ≤ R → ∫ y, ‖f y‖ ^ 2 * qTildeMeas ε μ x y ^ 2 ∂μ ≤ V_f)
    (i : Fin N) :
    ∫ ω, (if ∀ m : Fin N, ‖Xbar m ω‖ ≤ R then
        ‖∑ k : Fin N, markovMat ε (fun m ↦ Xbar m ω) i k • f (Xbar k ω) -
          ∫ y, transDensityMeas ε μ (Xbar i ω) y • f y ∂μ‖ ^ 2 else 0) ∂P ≤
      opErrConst ε R c₀ B_f M_f V_f / (N : ℝ) := by
  classical
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne N))
  have hsN_pos : 0 < Real.sqrt (N : ℝ) := Real.sqrt_pos.mpr hN_pos
  set α : ℝ := ballMinKernel ε R
  have hα_pos : 0 < α := ballMinKernel_pos ε R
  have hc₀_le_one : c₀ ≤ 1 := by
    calc c₀ ≤ (μ (Metric.closedBall 0 R)).toReal := hc₀
      _ ≤ (μ Set.univ).toReal :=
        ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono (Set.subset_univ _))
      _ = 1 := by simp
  set Fbar : EuclideanSpace ℝ (Fin d) → F := fun x ↦ ∫ y, transDensityMeas ε μ x y • f y ∂μ
  have hFbar_meas : Measurable Fbar := measurable_transOp ε μ hf_meas
  set Ψ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → F :=
    fun x y ↦ qTildeMeas ε μ x y • (f y - Fbar x)
  have hΨ_meas : Measurable (Function.uncurry Ψ) :=
    (measurable_qTildeMeas_uncurry ε μ).smul
      ((hf_meas.comp measurable_snd).sub (hFbar_meas.comp measurable_fst))
  have hΨ_int : ∀ x, ‖x‖ ≤ R → Integrable (fun y ↦ Ψ x y) μ := fun x hx ↦ by
    have heq : (fun y ↦ Ψ x y) =
        fun y ↦ qTildeMeas ε μ x y • f y - qTildeMeas ε μ x y • Fbar x := by
      ext y; exact smul_sub _ _ _
    rw [heq]
    exact (hf_int x hx).sub
      ((integrable_qTildeMeas_right μ hε hR hc₀_pos hc₀ hx).smul_const (Fbar x))
  have hΨ_mean : ∀ x, ‖x‖ ≤ R → ∫ y, Ψ x y ∂μ = 0 := fun x hx ↦ by
    have heq : (fun y ↦ Ψ x y) =
        fun y ↦ qTildeMeas ε μ x y • f y - qTildeMeas ε μ x y • Fbar x := by
      ext y; exact smul_sub _ _ _
    rw [heq, integral_sub (hf_int x hx)
        ((integrable_qTildeMeas_right μ hε hR hc₀_pos hc₀ hx).smul_const (Fbar x)),
      integral_smul_const, ← sEpsMeas_apply]
    have hFbar_eq : Fbar x = (sEpsMeas ε μ x)⁻¹ • ∫ y, qTildeMeas ε μ x y • f y ∂μ := by
      have h1 : (fun y ↦ transDensityMeas ε μ x y • f y) =
          fun y ↦ (sEpsMeas ε μ x)⁻¹ • (qTildeMeas ε μ x y • f y) := by
        ext y; rw [transDensityMeas_apply, div_eq_inv_mul, mul_smul]
      rw [show Fbar x = ∫ y, transDensityMeas ε μ x y • f y ∂μ from rfl, h1, integral_smul]
    rw [hFbar_eq, smul_smul, mul_inv_cancel₀ (sEpsMeas_pos_on_ball μ hε hR hc₀_pos hc₀ hx).ne',
      one_smul, sub_self]
  set Kq : ℝ := c₀⁻¹ * Real.exp (9 * R ^ 2 / (4 * ε))
  have hΨ_sq_int : ∀ x, ‖x‖ ≤ R → Integrable (fun y ↦ ‖Ψ x y‖ ^ 2) μ := fun x hx ↦ by
    have hdom := ((hf_sq_int x hx).const_mul 2).add
      ((integrable_qTildeMeas_sq_right μ hε hR hc₀_pos hc₀ hx).const_mul (2 * M_f ^ 2))
    refine hdom.mono'
      ((hΨ_meas.comp
        (measurable_const.prodMk measurable_id)).norm.pow_const 2).aestronglyMeasurable
      (Filter.Eventually.of_forall fun y ↦ ?_)
    dsimp only [Ψ, Pi.add_apply]
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (qTildeMeas_nonneg ε μ x y), mul_pow]
    have hsub : ‖f y - Fbar x‖ ^ 2 ≤ 2 * ‖f y‖ ^ 2 + 2 * M_f ^ 2 := by
      have h1 := norm_add_sq_le_two_mul (f y) (-Fbar x)
      rw [norm_neg] at h1
      rw [sub_eq_add_neg]
      have hF : ‖Fbar x‖ ^ 2 ≤ M_f ^ 2 := by
        have := hf_mean_bd x hx; nlinarith [norm_nonneg (Fbar x)]
      linarith
    nlinarith [sq_nonneg (qTildeMeas ε μ x y)]
  have hΨ_var : ∀ x, ‖x‖ ≤ R → ∫ y, ‖Ψ x y‖ ^ 2 ∂μ ≤ 2 * V_f + 2 * M_f ^ 2 * Kq := fun x hx ↦ by
    have hdom := ((hf_sq_int x hx).const_mul 2).add
      ((integrable_qTildeMeas_sq_right μ hε hR hc₀_pos hc₀ hx).const_mul (2 * M_f ^ 2))
    calc ∫ y, ‖Ψ x y‖ ^ 2 ∂μ
        ≤ ∫ y, (2 * (‖f y‖ ^ 2 * qTildeMeas ε μ x y ^ 2) +
            2 * M_f ^ 2 * qTildeMeas ε μ x y ^ 2) ∂μ := by
          refine integral_mono (hΨ_sq_int x hx) hdom fun y ↦ ?_
          rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (qTildeMeas_nonneg ε μ x y), mul_pow]
          have hsub : ‖f y - Fbar x‖ ^ 2 ≤ 2 * ‖f y‖ ^ 2 + 2 * M_f ^ 2 := by
            have h1 := norm_add_sq_le_two_mul (f y) (-Fbar x)
            rw [norm_neg] at h1
            rw [sub_eq_add_neg]
            have hF : ‖Fbar x‖ ^ 2 ≤ M_f ^ 2 := by
              have := hf_mean_bd x hx; nlinarith [norm_nonneg (Fbar x)]
            linarith
          nlinarith [sq_nonneg (qTildeMeas ε μ x y)]
      _ = 2 * ∫ y, ‖f y‖ ^ 2 * qTildeMeas ε μ x y ^ 2 ∂μ +
            2 * M_f ^ 2 * ∫ y, qTildeMeas ε μ x y ^ 2 ∂μ := by
          rw [integral_add ((hf_sq_int x hx).const_mul 2)
            ((integrable_qTildeMeas_sq_right μ hε hR hc₀_pos hc₀ hx).const_mul _),
            integral_const_mul, integral_const_mul]
      _ ≤ 2 * V_f + 2 * M_f ^ 2 * Kq :=
          add_le_add (mul_le_mul_of_nonneg_left (hf_var x hx) zero_le_two)
            (mul_le_mul_of_nonneg_left (integral_qTildeMeas_sq_le μ hε hR hc₀_pos hc₀ hx)
              (by positivity))
  have hΨ_diag : ∀ x, ‖x‖ ≤ R → ‖Ψ x x‖ ≤ (B_f + M_f) / Real.sqrt (c₀ * α) := fun x hx ↦ by
    dsimp only [Ψ]
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (qTildeMeas_nonneg ε μ x x), qTildeMeas_apply,
      gaussKernel_self]
    have hconv_lo : c₀ * α ≤ gaussConvMeas ε μ x := by
      dsimp only [α]; rw [ballMinKernel_apply]; exact gaussConvMeas_ge_of_norm_le μ hε hc₀ hx
    have hq_le : 1 / Real.sqrt (gaussConvMeas ε μ x) ≤ 1 / Real.sqrt (c₀ * α) :=
      one_div_le_one_div_of_le (Real.sqrt_pos.mpr (by positivity)) (Real.sqrt_le_sqrt hconv_lo)
    have hdiff : ‖f x - Fbar x‖ ≤ B_f + M_f :=
      (norm_sub_le _ _).trans (add_le_add (hf_ball x hx) (hf_mean_bd x hx))
    exact (mul_le_mul hq_le hdiff (norm_nonneg _) (by positivity)).trans_eq (by ring)
  set T1 : Ω → ℝ := fun ω ↦ if ‖Xbar i ω‖ ≤ R then
    ‖(N : ℝ)⁻¹ • ∑ k : Fin N, Ψ (Xbar i ω) (Xbar k ω)‖ ^ 2 else 0
  set T2 : Ω → ℝ := fun ω ↦ ((B_f + M_f) ^ 2 / (4 * (c₀ * α) ^ 3)) *
    ((N : ℝ)⁻¹ * ∑ k : Fin N,
      ((N : ℝ)⁻¹ * empDegree ε (fun m ↦ Xbar m ω) k - gaussConvMeas ε μ (Xbar k ω)) ^ 2)
  have hT1_bound : ∫ ω, T1 ω ∂P ≤
      (2 * ((B_f + M_f) / Real.sqrt (c₀ * α)) ^ 2 + 2 * (2 * V_f + 2 * M_f ^ 2 * Kq)) / (N : ℝ) :=
    integral_sq_avg_centered_pair_le hXbar_meas hXbar_indep hXbar_law hΨ_meas
      (by positivity) hΨ_int hΨ_mean hΨ_sq_int hΨ_var hΨ_diag i
  have hdeg_int : ∀ k : Fin N, Integrable (fun ω ↦
      ((N : ℝ)⁻¹ * empDegree ε (fun m ↦ Xbar m ω) k -
        gaussConvMeas ε μ (Xbar k ω)) ^ 2) P := fun k ↦ by
    have hmeas : Measurable (fun ω ↦
        ((N : ℝ)⁻¹ * empDegree ε (fun m ↦ Xbar m ω) k -
          gaussConvMeas ε μ (Xbar k ω)) ^ 2) :=
      ((measurable_const.mul (measurable_empDegree_apply ε hXbar_meas k)).sub
        ((measurable_gaussConvMeas ε μ).comp (hXbar_meas k))).pow_const 2
    refine Integrable.of_bound hmeas.aestronglyMeasurable 1 (Filter.Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    have h1 : 0 ≤ (N : ℝ)⁻¹ * empDegree ε (fun m ↦ Xbar m ω) k :=
      mul_nonneg (inv_nonneg.mpr hN_pos.le) (empDegree_pos ε _ k).le
    have h2 : (N : ℝ)⁻¹ * empDegree ε (fun m ↦ Xbar m ω) k ≤ 1 := by
      calc (N : ℝ)⁻¹ * empDegree ε (fun m ↦ Xbar m ω) k
          ≤ (N : ℝ)⁻¹ * (N : ℝ) :=
            mul_le_mul_of_nonneg_left (empDegree_le_card hε.le _ k) (inv_nonneg.mpr hN_pos.le)
        _ = 1 := inv_mul_cancel₀ hN_pos.ne'
    have h3 : 0 ≤ gaussConvMeas ε μ (Xbar k ω) := by
      rw [gaussConvMeas_apply]; exact integral_nonneg fun y ↦ gaussKernel_nonneg ε _ y
    have h4 : gaussConvMeas ε μ (Xbar k ω) ≤ 1 := by
      rw [gaussConvMeas_apply]
      calc ∫ y, gaussKernel ε (Xbar k ω) y ∂μ ≤ ∫ _y, (1 : ℝ) ∂μ :=
            integral_mono (integrable_gaussKernel_right hε.le μ _) (integrable_const _)
              fun y ↦ gaussKernel_le_one hε.le _ y
        _ = 1 := by simp
    nlinarith
  have hT2_int : Integrable T2 P :=
    ((integrable_finsetSum Finset.univ fun k _ ↦ hdeg_int k).const_mul _).const_mul _
  have hT2_bound : ∫ ω, T2 ω ∂P ≤ ((B_f + M_f) ^ 2 / (c₀ * α) ^ 3) / (N : ℝ) := by
    dsimp only [T2]
    rw [integral_const_mul, integral_const_mul, integral_finsetSum _ fun k _ ↦ hdeg_int k]
    have hsum_le : ∑ k : Fin N, ∫ ω, ((N : ℝ)⁻¹ * empDegree ε (fun m ↦ Xbar m ω) k -
        gaussConvMeas ε μ (Xbar k ω)) ^ 2 ∂P ≤ (N : ℝ) * (4 / (N : ℝ)) := by
      calc ∑ k : Fin N, ∫ ω, ((N : ℝ)⁻¹ * empDegree ε (fun m ↦ Xbar m ω) k -
              gaussConvMeas ε μ (Xbar k ω)) ^ 2 ∂P
          ≤ ∑ _k : Fin N, (4 / (N : ℝ)) := Finset.sum_le_sum fun k _ ↦
            integral_sq_empDegree_div_sub_gaussConvMeas_le hε.le hXbar_meas hXbar_indep hXbar_law k
        _ = (N : ℝ) * (4 / (N : ℝ)) := by simp
    calc ((B_f + M_f) ^ 2 / (4 * (c₀ * α) ^ 3)) *
          ((N : ℝ)⁻¹ * ∑ k : Fin N, ∫ ω, ((N : ℝ)⁻¹ * empDegree ε (fun m ↦ Xbar m ω) k -
            gaussConvMeas ε μ (Xbar k ω)) ^ 2 ∂P)
        ≤ ((B_f + M_f) ^ 2 / (4 * (c₀ * α) ^ 3)) * ((N : ℝ)⁻¹ * ((N : ℝ) * (4 / (N : ℝ)))) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.mpr hN_pos.le)) (by positivity)
      _ = ((B_f + M_f) ^ 2 / (c₀ * α) ^ 3) / (N : ℝ) := by
          field_simp [hN_pos.ne', hc₀_pos.ne', hα_pos.ne']
  have hball_set : MeasurableSet {ω | ∀ m : Fin N, ‖Xbar m ω‖ ≤ R} := by
    rw [show {ω | ∀ m : Fin N, ‖Xbar m ω‖ ≤ R} =
        ⋂ m : Fin N, (fun ω ↦ ‖Xbar m ω‖) ⁻¹' Set.Iic R by ext ω; simp]
    exact MeasurableSet.iInter fun m ↦ (hXbar_meas m).norm measurableSet_Iic
  have hlhs_meas : Measurable (fun ω ↦ if ∀ m : Fin N, ‖Xbar m ω‖ ≤ R then
      ‖∑ k : Fin N, markovMat ε (fun m ↦ Xbar m ω) i k • f (Xbar k ω) - Fbar (Xbar i ω)‖ ^ 2
      else 0) :=
    Measurable.ite hball_set
      (((Finset.measurable_sum Finset.univ fun k _ ↦
        (measurable_markovMat_apply ε hXbar_meas i k).smul (hf_meas.comp (hXbar_meas k))).sub
        (hFbar_meas.comp (hXbar_meas i))).norm.pow_const 2)
      measurable_const
  have hlhs_int : Integrable (fun ω ↦ if ∀ m : Fin N, ‖Xbar m ω‖ ≤ R then
      ‖∑ k : Fin N, markovMat ε (fun m ↦ Xbar m ω) i k • f (Xbar k ω) - Fbar (Xbar i ω)‖ ^ 2
      else 0) P := by
    refine Integrable.of_bound hlhs_meas.aestronglyMeasurable ((B_f + M_f) ^ 2)
      (Filter.Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (by split_ifs <;> positivity)]
    split_ifs with hX
    · have hnorm : ‖∑ k : Fin N, markovMat ε (fun m ↦ Xbar m ω) i k • f (Xbar k ω) -
          Fbar (Xbar i ω)‖ ≤ B_f + M_f := by
        refine (norm_sub_le _ _).trans (add_le_add ?_ (hf_mean_bd (Xbar i ω) (hX i)))
        calc ‖∑ k : Fin N, markovMat ε (fun m ↦ Xbar m ω) i k • f (Xbar k ω)‖
            ≤ ∑ k : Fin N, ‖markovMat ε (fun m ↦ Xbar m ω) i k • f (Xbar k ω)‖ := norm_sum_le _ _
          _ ≤ ∑ k : Fin N, markovMat ε (fun m ↦ Xbar m ω) i k * B_f := by
              refine Finset.sum_le_sum fun k _ ↦ ?_
              rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (markovMat_nonneg ε _ i k)]
              exact mul_le_mul_of_nonneg_left (hf_ball (Xbar k ω) (hX k))
                (markovMat_nonneg ε _ i k)
          _ = B_f := by rw [← Finset.sum_mul, sum_markovMat_eq_one, one_mul]
      nlinarith [norm_nonneg (∑ k : Fin N, markovMat ε (fun m ↦ Xbar m ω) i k • f (Xbar k ω) -
        Fbar (Xbar i ω))]
    · positivity
  have hT1_int : Integrable T1 P := by
    have hT1_meas : Measurable T1 :=
      Measurable.ite ((hXbar_meas i).norm measurableSet_Iic)
        (((Finset.measurable_sum Finset.univ fun k _ ↦
          hΨ_meas.comp ((hXbar_meas i).prodMk (hXbar_meas k))).const_smul _).norm.pow_const 2)
        measurable_const
    -- T1 is bounded by the integrable upper bound from integral_sq_avg_centered_pair_le?
    -- Actually prove T1 is integrable directly via triangle + pairwise integrability?
    -- Simpler: use `lintegral` from `integral_sq_avg_centered_pair_le`? Wait: we already know
    -- `‖∑ k, Ψ (X i) (X k)‖^2 ≤ N * ∑ k, ‖Ψ (X i) (X k)‖^2`, and each `k` is integrable!
    -- Even better: directly prove each `k` is integrable!
    have hk_int : ∀ k : Fin N, Integrable (fun ω ↦
        if ‖Xbar i ω‖ ≤ R then ‖Ψ (Xbar i ω) (Xbar k ω)‖ ^ 2 else 0) P := fun k ↦ by
      by_cases hki : k = i
      · subst hki
        refine Integrable.of_bound
          (Measurable.ite ((hXbar_meas k).norm measurableSet_Iic)
            ((hΨ_meas.comp ((hXbar_meas k).prodMk (hXbar_meas k))).norm.pow_const 2)
            measurable_const).aestronglyMeasurable
          (((B_f + M_f) / Real.sqrt (c₀ * α)) ^ 2)
          (Filter.Eventually.of_forall fun ω ↦ ?_)
        rw [Real.norm_eq_abs, abs_of_nonneg (by split_ifs <;> positivity)]
        split_ifs with hx
        · have := hΨ_diag (Xbar k ω) hx; nlinarith [norm_nonneg (Ψ (Xbar k ω) (Xbar k ω))]
        · positivity
      · have hmap : P.map (fun ω ↦ (Xbar i ω, Xbar k ω)) = μ.prod μ := by
          rw [(indepFun_iff_map_prod_eq_prod_map_map (hXbar_meas i).aemeasurable
            (hXbar_meas k).aemeasurable).mp (hXbar_indep.indepFun (Ne.symm hki)),
            hXbar_law i, hXbar_law k]
        set g0 : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ :=
          fun p ↦ if ‖p.1‖ ≤ R then ‖Ψ p.1 p.2‖ ^ 2 else 0
        have hg0_meas : Measurable g0 :=
          Measurable.ite (measurable_fst.norm measurableSet_Iic)
            (hΨ_meas.norm.pow_const 2) measurable_const
        have hg0_int : Integrable g0 (μ.prod μ) := by
          refine ⟨hg0_meas.aestronglyMeasurable, ?_⟩
          rw [HasFiniteIntegral, lintegral_prod (fun p ↦ ‖g0 p‖ₑ) hg0_meas.eNorm.aemeasurable]
          have hrow : ∀ x, ∫⁻ y, ‖g0 (x, y)‖ₑ ∂μ ≤
              ENNReal.ofReal (2 * V_f + 2 * M_f ^ 2 * Kq) := fun x ↦ by
            by_cases hx : ‖x‖ ≤ R
            · have hpt : ∀ y, ‖g0 (x, y)‖ₑ = ENNReal.ofReal (‖Ψ x y‖ ^ 2) := fun y ↦ by
                simp only [g0, hx, ↓reduceIte, Real.eNorm_eq_ofReal (sq_nonneg _)]
              simp_rw [hpt]
              rw [← ofReal_integral_eq_lintegral_ofReal (hΨ_sq_int x hx)
                (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)]
              exact ENNReal.ofReal_le_ofReal (hΨ_var x hx)
            · have hpt : ∀ y, ‖g0 (x, y)‖ₑ = 0 := fun y ↦ by simp [g0, hx]
              simp_rw [hpt]; simp
          calc ∫⁻ x, ∫⁻ y, ‖g0 (x, y)‖ₑ ∂μ ∂μ
              ≤ ∫⁻ _x, ENNReal.ofReal (2 * V_f + 2 * M_f ^ 2 * Kq) ∂μ := lintegral_mono hrow
            _ = ENNReal.ofReal (2 * V_f + 2 * M_f ^ 2 * Kq) := by simp
            _ < ⊤ := ENNReal.ofReal_lt_top
        rw [show (fun ω ↦ if ‖Xbar i ω‖ ≤ R then ‖Ψ (Xbar i ω) (Xbar k ω)‖ ^ 2 else 0) =
            g0 ∘ fun ω ↦ (Xbar i ω, Xbar k ω) from rfl,
          integrable_comp_map_iff ((hXbar_meas i).prodMk (hXbar_meas k)) hg0_meas, hmap]
        exact hg0_int
    refine ((integrable_finsetSum Finset.univ fun k _ ↦ hk_int k).const_mul (N : ℝ)⁻¹).mono'
      hT1_meas.aestronglyMeasurable (Filter.Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (by dsimp only [T1]; split_ifs <;> positivity)]
    dsimp only [T1]; split_ifs with hx
    · rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hN_pos), mul_pow]
      have htri : ‖∑ k : Fin N, Ψ (Xbar i ω) (Xbar k ω)‖ ≤
          ∑ k : Fin N, ‖Ψ (Xbar i ω) (Xbar k ω)‖ := norm_sum_le _ _
      have hcs := cauchy_schwarz_avg_sq' (fun k : Fin N ↦ ‖Ψ (Xbar i ω) (Xbar k ω)‖)
      have hsq : ((N : ℝ)⁻¹ * ‖∑ k : Fin N, Ψ (Xbar i ω) (Xbar k ω)‖) ^ 2 ≤
          ((N : ℝ)⁻¹ * ∑ k : Fin N, ‖Ψ (Xbar i ω) (Xbar k ω)‖) ^ 2 := by
        have h1 : (N : ℝ)⁻¹ * ‖∑ k : Fin N, Ψ (Xbar i ω) (Xbar k ω)‖ ≤
            (N : ℝ)⁻¹ * ∑ k : Fin N, ‖Ψ (Xbar i ω) (Xbar k ω)‖ :=
          mul_le_mul_of_nonneg_left htri (inv_nonneg.mpr hN_pos.le)
        nlinarith [mul_nonneg (inv_nonneg.mpr hN_pos.le)
          (norm_nonneg (∑ k : Fin N, Ψ (Xbar i ω) (Xbar k ω)))]
      rw [mul_pow] at hsq
      exact hsq.trans hcs
    · simp
  have hpt : ∀ ω, (if ∀ m : Fin N, ‖Xbar m ω‖ ≤ R then
      ‖∑ k : Fin N, markovMat ε (fun m ↦ Xbar m ω) i k • f (Xbar k ω) - Fbar (Xbar i ω)‖ ^ 2
      else 0) ≤ (2 / α ^ 2) * (T1 ω + T2 ω) := fun ω ↦ by
    by_cases hX : ∀ m : Fin N, ‖Xbar m ω‖ ≤ R
    · rw [ite_eq_left_iff.mpr fun h ↦ (h hX).elim]
      set X : Fin N → EuclideanSpace ℝ (Fin d) := fun m ↦ Xbar m ω
      set qN : Fin N → ℝ := fun k ↦ Real.sqrt (N : ℝ) * qTilde ε X i k
      set sN : ℝ := (Real.sqrt (N : ℝ))⁻¹ * sEps ε X i
      have hsN_ge : α ≤ sN := by
        have h1 := (sEps_bounds_on_ball hε hX i).1
        dsimp only [sN, α]
        calc ballMinKernel ε R
            = (Real.sqrt (N : ℝ))⁻¹ * (ballMinKernel ε R * Real.sqrt (N : ℝ)) := by
              field_simp [hsN_pos.ne']
          _ ≤ (Real.sqrt (N : ℝ))⁻¹ * sEps ε X i :=
              mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hsN_pos.le)
      have hsN_pos' : 0 < sN := lt_of_lt_of_le hα_pos hsN_ge
      have hdecomp : ∑ k : Fin N, markovMat ε X i k • f (X k) - Fbar (X i) =
          sN⁻¹ • ((N : ℝ)⁻¹ • ∑ k : Fin N, qN k • (f (X k) - Fbar (X i))) := by
        have h1 : ∑ k : Fin N, markovMat ε X i k • f (X k) - Fbar (X i) =
            ∑ k : Fin N, markovMat ε X i k • (f (X k) - Fbar (X i)) := by
          simp_rw [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul,
            sum_markovMat_eq_one, one_smul]
        rw [h1, Finset.smul_sum, Finset.smul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [smul_smul, smul_smul]; congr 1
        dsimp only [sN, qN]; rw [markovMat_apply]
        have hsEps_ne := (sEps_pos ε X i).ne'
        field_simp [hN_pos.ne', hsN_pos.ne', hsEps_ne]
        rw [Real.sq_sqrt hN_pos.le]
      rw [hdecomp, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hsN_pos'), mul_pow]
      have hinv_sq : (sN⁻¹) ^ 2 ≤ α⁻¹ ^ 2 := by
        have hle : sN⁻¹ ≤ α⁻¹ := inv_anti₀ hα_pos hsN_ge
        nlinarith [inv_nonneg.mpr hsN_pos'.le]
      set U : F := (N : ℝ)⁻¹ • ∑ k : Fin N, Ψ (X i) (X k)
      set V : F := (N : ℝ)⁻¹ • ∑ k : Fin N,
        (qN k - qTildeMeas ε μ (X i) (X k)) • (f (X k) - Fbar (X i))
      have hsplit : (N : ℝ)⁻¹ • ∑ k : Fin N, qN k • (f (X k) - Fbar (X i)) = U + V := by
        dsimp only [U, V, Ψ]
        rw [← smul_add, ← Finset.sum_add_distrib]
        congr 1; refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [← add_smul, add_sub_cancel]
      rw [hsplit]
      have hUV := norm_add_sq_le_two_mul U V
      have hU_eq : ‖U‖ ^ 2 = T1 ω := by
        dsimp only [U, T1, X]; rw [ite_eq_left_iff.mpr fun h ↦ (h (hX i)).elim]
      have hV_le : ‖V‖ ^ 2 ≤ T2 ω := by
        have hqN_eq : ∀ k : Fin N,
            qN k = gaussKernel ε (X i) (X k) /
              Real.sqrt ((N : ℝ)⁻¹ * empDegree ε X k) := fun k ↦ by
          dsimp only [qN]; rw [qTilde_apply, Real.sqrt_mul (inv_nonneg.mpr hN_pos.le),
            Real.sqrt_inv]
          have hd_pos := (Real.sqrt_pos.mpr (empDegree_pos ε X k)).ne'
          field_simp [hsN_pos.ne', hd_pos]
        have hterm : ∀ k : Fin N,
            ‖(qN k - qTildeMeas ε μ (X i) (X k)) • (f (X k) - Fbar (X i))‖ ≤
              ((B_f + M_f) / (2 * (c₀ * α) * Real.sqrt (c₀ * α))) *
                |(N : ℝ)⁻¹ * empDegree ε X k - gaussConvMeas ε μ (X k)| := fun k ↦ by
          rw [norm_smul, Real.norm_eq_abs, hqN_eq k, qTildeMeas_apply,
            show gaussKernel ε (X i) (X k) / Real.sqrt ((N : ℝ)⁻¹ * empDegree ε X k) -
                gaussKernel ε (X i) (X k) / Real.sqrt (gaussConvMeas ε μ (X k)) =
              gaussKernel ε (X i) (X k) *
                (1 / Real.sqrt ((N : ℝ)⁻¹ * empDegree ε X k) -
                  1 / Real.sqrt (gaussConvMeas ε μ (X k))) by ring,
            abs_mul, abs_of_nonneg (gaussKernel_nonneg ε _ _)]
          have ha_ge : c₀ * α ≤ (N : ℝ)⁻¹ * empDegree ε X k := by
            have h1 := empDegree_ge_on_ball hε hX k
            have h2 : α ≤ (N : ℝ)⁻¹ * empDegree ε X k := by
              calc α = (N : ℝ)⁻¹ * (α * (N : ℝ)) := by field_simp [hN_pos.ne']
                _ ≤ (N : ℝ)⁻¹ * empDegree ε X k :=
                    mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hN_pos.le)
            nlinarith [hα_pos]
          have hb_ge : c₀ * α ≤ gaussConvMeas ε μ (X k) := by
            dsimp only [α]; rw [ballMinKernel_apply]
            exact gaussConvMeas_ge_of_norm_le μ hε hc₀ (hX k)
          have hsqrt_diff := abs_inv_sqrt_sub_le (mul_pos hc₀_pos hα_pos) ha_ge hb_ge
          have hdiff_f : ‖f (X k) - Fbar (X i)‖ ≤ B_f + M_f :=
            (norm_sub_le _ _).trans (add_le_add (hf_ball (X k) (hX k)) (hf_mean_bd (X i) (hX i)))
          have hg_le : gaussKernel ε (X i) (X k) ≤ 1 := gaussKernel_le_one hε.le _ _
          have hprod1 : gaussKernel ε (X i) (X k) *
              |1 / Real.sqrt ((N : ℝ)⁻¹ * empDegree ε X k) -
                1 / Real.sqrt (gaussConvMeas ε μ (X k))| ≤
              |(N : ℝ)⁻¹ * empDegree ε X k - gaussConvMeas ε μ (X k)| /
                (2 * (c₀ * α) * Real.sqrt (c₀ * α)) :=
            (mul_le_of_le_one_left (abs_nonneg _) hg_le).trans hsqrt_diff
          exact (mul_le_mul hprod1 hdiff_f (norm_nonneg _) (by positivity)).trans_eq (by ring)
        have hnormV : ‖V‖ ≤ ((B_f + M_f) / (2 * (c₀ * α) * Real.sqrt (c₀ * α))) *
            ((N : ℝ)⁻¹ * ∑ k : Fin N,
              |(N : ℝ)⁻¹ * empDegree ε X k - gaussConvMeas ε μ (X k)|) := by
          dsimp only [V]
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hN_pos)]
          calc (N : ℝ)⁻¹ * ‖∑ k : Fin N,
                (qN k - qTildeMeas ε μ (X i) (X k)) • (f (X k) - Fbar (X i))‖
              ≤ (N : ℝ)⁻¹ * ∑ k : Fin N,
                  ‖(qN k - qTildeMeas ε μ (X i) (X k)) • (f (X k) - Fbar (X i))‖ :=
                mul_le_mul_of_nonneg_left (norm_sum_le _ _) (inv_nonneg.mpr hN_pos.le)
            _ ≤ (N : ℝ)⁻¹ * ∑ k : Fin N,
                  ((B_f + M_f) / (2 * (c₀ * α) * Real.sqrt (c₀ * α))) *
                    |(N : ℝ)⁻¹ * empDegree ε X k - gaussConvMeas ε μ (X k)| :=
                mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ ↦ hterm k)
                  (inv_nonneg.mpr hN_pos.le)
            _ = _ := by rw [← Finset.mul_sum]; ring
        have hsqV : ‖V‖ ^ 2 ≤
            (((B_f + M_f) / (2 * (c₀ * α) * Real.sqrt (c₀ * α))) ^ 2) *
              (((N : ℝ)⁻¹ * ∑ k : Fin N,
                |(N : ℝ)⁻¹ * empDegree ε X k - gaussConvMeas ε μ (X k)|) ^ 2) := by
          have := mul_self_le_mul_self (norm_nonneg V) hnormV
          simpa only [sq, mul_mul_mul_comm] using this
        have hcs := cauchy_schwarz_avg_sq'
          (fun k : Fin N ↦ |(N : ℝ)⁻¹ * empDegree ε X k - gaussConvMeas ε μ (X k)|)
        simp_rw [sq_abs] at hcs
        have hconst_eq : ((B_f + M_f) / (2 * (c₀ * α) * Real.sqrt (c₀ * α))) ^ 2 =
            (B_f + M_f) ^ 2 / (4 * (c₀ * α) ^ 3) := by
          rw [div_pow, mul_pow, Real.sq_sqrt (mul_pos hc₀_pos hα_pos).le]; ring
        rw [hconst_eq] at hsqV
        exact hsqV.trans (mul_le_mul_of_nonneg_left hcs (by positivity))
      calc (sN⁻¹) ^ 2 * ‖U + V‖ ^ 2
          ≤ α⁻¹ ^ 2 * (2 * T1 ω + 2 * T2 ω) :=
            mul_le_mul hinv_sq (by linarith [hUV, hU_eq, hV_le]) (sq_nonneg _) (sq_nonneg _)
        _ = (2 / α ^ 2) * (T1 ω + T2 ω) := by field_simp [hα_pos.ne']
    · rw [ite_eq_right_iff.mpr fun h ↦ (hX h).elim]
      have hT1_nn : 0 ≤ T1 ω := by dsimp only [T1]; split_ifs <;> positivity
      have hT2_nn : 0 ≤ T2 ω := by
        dsimp only [T2]
        exact mul_nonneg (by positivity)
          (mul_nonneg (inv_nonneg.mpr hN_pos.le) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
      positivity
  calc ∫ ω, (if ∀ m : Fin N, ‖Xbar m ω‖ ≤ R then
        ‖∑ k : Fin N, markovMat ε (fun m ↦ Xbar m ω) i k • f (Xbar k ω) - Fbar (Xbar i ω)‖ ^ 2
        else 0) ∂P
      ≤ ∫ ω, (2 / α ^ 2) * (T1 ω + T2 ω) ∂P :=
        integral_mono hlhs_int ((hT1_int.add hT2_int).const_mul _) hpt
    _ = (2 / α ^ 2) * (∫ ω, T1 ω ∂P + ∫ ω, T2 ω ∂P) := by
        rw [integral_const_mul, integral_add hT1_int hT2_int]
    _ ≤ (2 / α ^ 2) *
          ((2 * ((B_f + M_f) / Real.sqrt (c₀ * α)) ^ 2 +
              2 * (2 * V_f + 2 * M_f ^ 2 * Kq)) / (N : ℝ) +
            ((B_f + M_f) ^ 2 / (c₀ * α) ^ 3) / (N : ℝ)) :=
        mul_le_mul_of_nonneg_left (add_le_add hT1_bound hT2_bound) (by positivity)
    _ = opErrConst ε R c₀ B_f M_f V_f / (N : ℝ) := by
        rw [opErrConst_apply, div_pow, Real.sq_sqrt (mul_pos hc₀_pos hα_pos).le]
        dsimp only [α, Kq]; ring

end OperatorMonteCarloL2

/-! ### Lemma 4.6: Empirical Gain `L²` Bound on `B(0, R)` and Product-Space Corollaries -/

section LemmaSLLN

/-- Explicit `N`- and `d`-independent constant in Lemma 4.6 on `B(0, R)`. -/
def sllnGainConst (ε R c₀ M_h M_φ : ℝ) : ℝ :=
  let α := ballMinKernel ε R
  let Kq := c₀⁻¹ * Real.exp (9 * R ^ 2 / (4 * ε))
  let Ky := (8 * ε * Real.exp (-1) / c₀) * Real.exp (19 * R ^ 2 / (4 * ε))
  let My := transMeanNormBound ε R c₀
  let MR := M_φ + ε * M_h
  2 * (16 * R ^ 2 / (ε ^ 2 * α ^ 6)) * opErrConst ε R c₀ M_φ M_φ (M_φ ^ 2 * Kq) +
    2 * (3 / (4 * ε ^ 2)) *
      (opErrConst ε R c₀ (MR * R) (MR * My) (MR ^ 2 * Ky) +
        R ^ 2 * opErrConst ε R c₀ MR MR (MR ^ 2 * Kq) +
        MR ^ 2 * opErrConst ε R c₀ R My Ky)

theorem sllnGainConst_def :
    sllnGainConst = fun ε R c₀ M_h M_φ ↦
      let α := ballMinKernel ε R
      let Kq := c₀⁻¹ * Real.exp (9 * R ^ 2 / (4 * ε))
      let Ky := (8 * ε * Real.exp (-1) / c₀) * Real.exp (19 * R ^ 2 / (4 * ε))
      let My := transMeanNormBound ε R c₀
      let MR := M_φ + ε * M_h
      2 * (16 * R ^ 2 / (ε ^ 2 * α ^ 6)) * opErrConst ε R c₀ M_φ M_φ (M_φ ^ 2 * Kq) +
        2 * (3 / (4 * ε ^ 2)) *
          (opErrConst ε R c₀ (MR * R) (MR * My) (MR ^ 2 * Ky) +
            R ^ 2 * opErrConst ε R c₀ MR MR (MR ^ 2 * Kq) +
            MR ^ 2 * opErrConst ε R c₀ R My Ky) := by rfl

@[simp] theorem sllnGainConst_apply (ε R c₀ M_h M_φ : ℝ) :
    sllnGainConst ε R c₀ M_h M_φ =
      let α := ballMinKernel ε R
      let Kq := c₀⁻¹ * Real.exp (9 * R ^ 2 / (4 * ε))
      let Ky := (8 * ε * Real.exp (-1) / c₀) * Real.exp (19 * R ^ 2 / (4 * ε))
      let My := transMeanNormBound ε R c₀
      let MR := M_φ + ε * M_h
      2 * (16 * R ^ 2 / (ε ^ 2 * α ^ 6)) * opErrConst ε R c₀ M_φ M_φ (M_φ ^ 2 * Kq) +
        2 * (3 / (4 * ε ^ 2)) *
          (opErrConst ε R c₀ (MR * R) (MR * My) (MR ^ 2 * Ky) +
            R ^ 2 * opErrConst ε R c₀ MR MR (MR ^ 2 * Kq) +
            MR ^ 2 * opErrConst ε R c₀ R My Ky) := by rfl

theorem sllnGainConst_nonneg {ε R c₀ M_h M_φ : ℝ} (hε : 0 < ε) (hc₀_pos : 0 < c₀) :
    0 ≤ sllnGainConst ε R c₀ M_h M_φ := by
  rw [sllnGainConst_apply]
  have h1 := opErrConst_nonneg (ε := ε) (R := R) (B_f := M_φ) (M_f := M_φ)
    (V_f := M_φ ^ 2 * (c₀⁻¹ * Real.exp (9 * R ^ 2 / (4 * ε)))) hc₀_pos (by positivity)
  have h2 := opErrConst_nonneg (ε := ε) (R := R)
    (B_f := (M_φ + ε * M_h) * R) (M_f := (M_φ + ε * M_h) * transMeanNormBound ε R c₀)
    (V_f := (M_φ + ε * M_h) ^ 2 * ((8 * ε * Real.exp (-1) / c₀) * Real.exp (19 * R ^ 2 / (4 * ε))))
    hc₀_pos (by positivity)
  have h3 := opErrConst_nonneg (ε := ε) (R := R)
    (B_f := M_φ + ε * M_h) (M_f := M_φ + ε * M_h)
    (V_f := (M_φ + ε * M_h) ^ 2 * (c₀⁻¹ * Real.exp (9 * R ^ 2 / (4 * ε)))) hc₀_pos (by positivity)
  have h4 := opErrConst_nonneg (ε := ε) (R := R)
    (B_f := R) (M_f := transMeanNormBound ε R c₀)
    (V_f := (8 * ε * Real.exp (-1) / c₀) * Real.exp (19 * R ^ 2 / (4 * ε))) hc₀_pos (by positivity)
  have hα := ballMinKernel_pos ε R
  positivity

private lemma empGainOfR_sub (ε : ℝ) (X : Fin N → EuclideanSpace ℝ (Fin d))
    (r₁ r₂ : Fin N → ℝ) (i : Fin N) :
    empGainOfR ε X r₁ i - empGainOfR ε X r₂ i = empGainOfR ε X (fun k ↦ r₁ k - r₂ k) i := by
  simp only [empGainOfR_apply, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← sub_smul]; congr 1
  simp only [gainWeight_apply, ← mul_sub, ← Finset.sum_sub_distrib]
  congr 1; refine Finset.sum_congr rfl fun k _ ↦ by ring

private lemma measurable_transDensityMeas_right {ε R c₀ : ℝ}
    (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure μ]
    (hε : 0 < ε) (hR : 0 ≤ R) (hc₀_pos : 0 < c₀)
    (hc₀ : c₀ ≤ (μ (Metric.closedBall 0 R)).toReal) (x : EuclideanSpace ℝ (Fin d)) :
    Measurable (fun y ↦ transDensityMeas ε μ x y) := by
  simp_rw [transDensityMeas_apply]
  exact (continuous_qTildeMeas_right μ hε hR hc₀_pos hc₀ x).measurable.div_const _

private lemma norm_empGain_sub_meanField_sq_pointwise [NeZero N]
    {ε R c₀ M_h M_φ : ℝ} {μ : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure μ]
    (hε : 0 < ε) (hR : 0 ≤ R) (hc₀_pos : 0 < c₀)
    (hc₀ : c₀ ≤ (μ (Metric.closedBall 0 R)).toReal)
    {h φ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hM_h : 0 ≤ M_h) (hh_meas : Measurable h) (hh_bound : ∀ x, |h x| ≤ M_h)
    (hM_φ : 0 ≤ M_φ) (hφ_meas : Measurable φ) (hφ_bound : ∀ x, |φ x| ≤ M_φ)
    (hfp : IsMeanFieldFixedPointMeas ε μ h φ)
    {X : Fin N → EuclideanSpace ℝ (Fin d)} (hX : ∀ m : Fin N, ‖X m‖ ≤ R) (i : Fin N) :
    ‖empGainInf ε X h i - meanFieldGainMeas ε μ h φ (X i)‖ ^ 2 ≤
      2 * (16 * R ^ 2 / (ε ^ 2 * (ballMinKernel ε R) ^ 6)) *
        ((N : ℝ)⁻¹ * ∑ m : Fin N,
          ‖∑ k : Fin N, markovMat ε X m k • φ (X k) -
            ∫ y, transDensityMeas ε μ (X m) y • φ y ∂μ‖ ^ 2) +
      2 * (3 / (4 * ε ^ 2)) * (
        ‖∑ k : Fin N, markovMat ε X i k • (meanFieldR ε h φ (X k) • X k) -
          ∫ y, transDensityMeas ε μ (X i) y • (meanFieldR ε h φ y • y) ∂μ‖ ^ 2 +
        R ^ 2 * ‖∑ k : Fin N, markovMat ε X i k • meanFieldR ε h φ (X k) -
          ∫ y, transDensityMeas ε μ (X i) y • meanFieldR ε h φ y ∂μ‖ ^ 2 +
        (M_φ + ε * M_h) ^ 2 * ‖∑ k : Fin N, markovMat ε X i k • X k -
          ∫ y, transDensityMeas ε μ (X i) y • y ∂μ‖ ^ 2) := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne N))
  set α : ℝ := ballMinKernel ε R
  have hα_pos : 0 < α := ballMinKernel_pos ε R
  have hα_le_one : α ≤ 1 := ballMinKernel_le_one hε
  set MR : ℝ := M_φ + ε * M_h
  have hMR_nn : 0 ≤ MR := by positivity
  set r_mf : Fin N → ℝ := fun k ↦ meanFieldR ε h φ (X k)
  set A : EuclideanSpace ℝ (Fin d) := empGainOfR ε X (rInf ε X h) i - empGainOfR ε X r_mf i
  set B : EuclideanSpace ℝ (Fin d) := empGainOfR ε X r_mf i - meanFieldGainMeas ε μ h φ (X i)
  have hsplit : empGainInf ε X h i - meanFieldGainMeas ε μ h φ (X i) = A + B := by
    rw [empGainInf_apply]; dsimp only [A, B]; abel
  rw [hsplit]
  refine (norm_add_sq_le_two_mul A B).trans (add_le_add ?_ ?_)
  · -- Part (a): fixed-point error bound via `abs_sub_fixedPoint_err_le_on_ball`
    set η : Fin N → ℝ := fun m ↦
      diffMapOpMeas ε μ φ (X m) - (markovMat ε X).mulVec (fun k ↦ φ (X k)) m
    set c : ℝ := ε * (∫ y, h y * piEpsMeas ε μ y ∂μ - empMeanPi ε X h)
    have he : ∀ m : Fin N, (phiInf ε X h m - φ (X m)) -
        (markovMat ε X).mulVec (fun k ↦ phiInf ε X h k - φ (X k)) m = c - η m := fun m ↦ by
      have h1 := phiInf_fixedPoint_apply ε X h m
      have h2 := (isMeanFieldFixedPointMeas_iff ε μ h φ).mp hfp (X m)
      have hlin : (markovMat ε X).mulVec (fun k ↦ phiInf ε X h k - φ (X k)) m =
          (markovMat ε X).mulVec (phiInf ε X h) m -
            (markovMat ε X).mulVec (fun k ↦ φ (X k)) m := by
        simp only [Matrix.mulVec, dotProduct, mul_sub, Finset.sum_sub_distrib]
      rw [centeredHVec_apply] at h1
      rw [hlin]
      dsimp only [c, η]; linarith
    have hA_eq : A = empGainOfR ε X (fun k ↦ phiInf ε X h k - φ (X k)) i := by
      dsimp only [A]; rw [empGainOfR_sub]
      congr 1; ext k; simp [rInf_apply, r_mf, meanFieldR_apply]
    have hα3 : α ^ (3 : ℝ) = α ^ 3 := by exact_mod_cast Real.rpow_natCast α 3
    have hα32_le : α ^ 3 ≤ α ^ ((3 : ℝ) / 2) := by
      rw [← hα3]
      exact Real.rpow_le_rpow_of_exponent_ge hα_pos hα_le_one (by norm_num)
    have hinv_le : 1 / α ^ ((3 : ℝ) / 2) ≤ 1 / α ^ 3 :=
      one_div_le_one_div_of_le (pow_pos hα_pos 3) hα32_le
    set avgη : ℝ := (N : ℝ)⁻¹ * ∑ m : Fin N, |η m|
    have havgη_nn : 0 ≤ avgη :=
      mul_nonneg (inv_nonneg.mpr hN_pos.le) (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
    have hrow_η : ∑ j : Fin N, markovMat ε X i j * |η j| ≤ (1 / α ^ 3) * avgη := by
      calc ∑ j : Fin N, markovMat ε X i j * |η j|
          ≤ ∑ j : Fin N, (1 / (α ^ ((3 : ℝ) / 2) * (N : ℝ))) * |η j| :=
            Finset.sum_le_sum fun j _ ↦
              mul_le_mul_of_nonneg_right (markovMat_bounds_on_ball hε hX i j).2 (abs_nonneg _)
        _ = (1 / α ^ ((3 : ℝ) / 2)) * avgη := by
            rw [← Finset.mul_sum]; dsimp only [avgη]; field_simp [hN_pos.ne']
        _ ≤ (1 / α ^ 3) * avgη := mul_le_mul_of_nonneg_right hinv_le havgη_nn
    have hA_norm : ‖A‖ ≤ (4 * R / (ε * α ^ 3)) * avgη := by
      rw [hA_eq, empGainOfR_eq_shifted, norm_smul, Real.norm_eq_abs,
        abs_of_pos (by positivity : 0 < 1 / (2 * ε))]
      have hsum_le : ‖∑ j : Fin N, ∑ k : Fin N,
          (markovMat ε X i j * markovMat ε X i k *
            ((phiInf ε X h j - φ (X j)) - (phiInf ε X h k - φ (X k)))) • (X j - X i)‖ ≤
          (2 * R) * ((4 / α ^ 3) * avgη) := by
        have hstep : ∀ j k : Fin N,
            ‖(markovMat ε X i j * markovMat ε X i k *
              ((phiInf ε X h j - φ (X j)) - (phiInf ε X h k - φ (X k)))) • (X j - X i)‖ ≤
              (2 * R) * (markovMat ε X i j * markovMat ε X i k *
                (|η j| + |η k| + (2 / α ^ 3) * avgη)) := fun j k ↦ by
          rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_mul,
            abs_of_nonneg (markovMat_nonneg ε X i j), abs_of_nonneg (markovMat_nonneg ε X i k)]
          have hdist : ‖X j - X i‖ ≤ 2 * R := by linarith [norm_sub_le (X j) (X i), hX j, hX i]
          have herr := abs_sub_fixedPoint_err_le_on_ball hε hX he j k
          rw [show (ballMinKernel ε R) ^ (3 : ℝ) = α ^ 3 from hα3] at herr
          have hmul := mul_le_mul_of_nonneg_left herr
            (mul_nonneg (markovMat_nonneg ε X i j) (markovMat_nonneg ε X i k))
          exact (mul_le_mul hmul hdist (norm_nonneg _)
            (mul_nonneg (mul_nonneg (markovMat_nonneg ε X i j) (markovMat_nonneg ε X i k))
              (by positivity))).trans_eq (by ring)
        refine ((norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ norm_sum_le _ _)).trans
          ((Finset.sum_le_sum fun j _ ↦ Finset.sum_le_sum fun k _ ↦ hstep j k).trans ?_)
        simp_rw [← Finset.mul_sum]
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        have hexp : ∑ j : Fin N, ∑ k : Fin N,
            markovMat ε X i j * markovMat ε X i k * (|η j| + |η k| + (2 / α ^ 3) * avgη) =
            (∑ j : Fin N, markovMat ε X i j * |η j|) +
              (∑ k : Fin N, markovMat ε X i k * |η k|) + (2 / α ^ 3) * avgη := by
          have h1 : ∀ j k : Fin N,
              markovMat ε X i j * markovMat ε X i k * (|η j| + |η k| + (2 / α ^ 3) * avgη) =
              markovMat ε X i j * |η j| * markovMat ε X i k +
                markovMat ε X i j * (markovMat ε X i k * |η k|) +
                markovMat ε X i j * markovMat ε X i k * ((2 / α ^ 3) * avgη) := fun j k ↦ by ring
          simp_rw [h1, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul,
            sum_markovMat_eq_one, mul_one, one_mul]
          have h11 : ∑ j : Fin N, ∑ k : Fin N, markovMat ε X i j * markovMat ε X i k = 1 := by
            simp_rw [← Finset.mul_sum, sum_markovMat_eq_one, mul_one]
            exact sum_markovMat_eq_one ε X i
          rw [h11, one_mul]
        have h4 : (1 / α ^ 3) * avgη + (1 / α ^ 3) * avgη + (2 / α ^ 3) * avgη =
            (4 / α ^ 3) * avgη := by ring
        rw [hexp]; linarith [hrow_η, h4]
      exact (mul_le_mul_of_nonneg_left hsum_le (by positivity)).trans_eq (by
        field_simp [hε.ne', hα_pos.ne'])
    have hA_sq : ‖A‖ ^ 2 ≤ (16 * R ^ 2 / (ε ^ 2 * α ^ 6)) * avgη ^ 2 := by
      have := pow_le_pow_left₀ (norm_nonneg A) hA_norm 2
      refine this.trans_eq ?_
      field_simp [hε.ne', hα_pos.ne']; ring
    have hcs := cauchy_schwarz_avg_sq' (fun m : Fin N ↦ |η m|)
    have hη_eq : ∀ m : Fin N, |η m| ^ 2 =
        ‖∑ k : Fin N, markovMat ε X m k • φ (X k) -
          ∫ y, transDensityMeas ε μ (X m) y • φ y ∂μ‖ ^ 2 := fun m ↦ by
      simp only [η, diffMapOpMeas_apply, Matrix.mulVec, dotProduct, smul_eq_mul, Real.norm_eq_abs,
        sq_abs]
      ring
    simp_rw [hη_eq] at hcs
    exact (mul_le_mul_of_nonneg_left
      (hA_sq.trans (mul_le_mul_of_nonneg_left hcs (by positivity))) zero_le_two).trans_eq (by ring)
  · -- Part (b): covariance operator error bound via `empGainOfR_eq_cov`
    set u₁ : EuclideanSpace ℝ (Fin d) :=
      ∑ k : Fin N, markovMat ε X i k • (meanFieldR ε h φ (X k) • X k)
    set v₁ : EuclideanSpace ℝ (Fin d) :=
      ∫ y, transDensityMeas ε μ (X i) y • (meanFieldR ε h φ y • y) ∂μ
    set a₂ : ℝ := ∑ k : Fin N, markovMat ε X i k • meanFieldR ε h φ (X k)
    set b₂ : ℝ := ∫ y, transDensityMeas ε μ (X i) y • meanFieldR ε h φ y ∂μ
    set u₃ : EuclideanSpace ℝ (Fin d) := ∑ k : Fin N, markovMat ε X i k • X k
    set v₃ : EuclideanSpace ℝ (Fin d) := ∫ y, transDensityMeas ε μ (X i) y • y ∂μ
    have hB_eq : B = (1 / (2 * ε)) • ((u₁ - v₁) + (-(a₂ - b₂) • u₃) + (-b₂ • (u₃ - v₃))) := by
      dsimp only [B]
      rw [empGainOfR_eq_cov, meanFieldGainMeas_apply, ← smul_sub]
      congr 1
      have hu₁ : ∑ k : Fin N, (markovMat ε X i k * r_mf k) • X k = u₁ := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_; rw [mul_smul]
      have hv₁ : ∫ y, (meanFieldR ε h φ y * transDensityMeas ε μ (X i) y) • y ∂μ = v₁ := by
        refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
        dsimp only; rw [mul_comm, mul_smul]
      have ha₂ : ∑ k : Fin N, markovMat ε X i k * r_mf k = a₂ := rfl
      have hb₂ : ∫ y, meanFieldR ε h φ y * transDensityMeas ε μ (X i) y ∂μ = b₂ := by
        refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
        dsimp only; rw [smul_eq_mul, mul_comm]
      rw [hu₁, hv₁, ha₂, hb₂]
      simp only [neg_smul, sub_smul, smul_sub]
      abel
    have hu₃_le : ‖u₃‖ ≤ R := by
      calc ‖∑ k : Fin N, markovMat ε X i k • X k‖
          ≤ ∑ k : Fin N, ‖markovMat ε X i k • X k‖ := norm_sum_le _ _
        _ ≤ ∑ k : Fin N, markovMat ε X i k * R := Finset.sum_le_sum fun k _ ↦ by
            rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (markovMat_nonneg ε X i k)]
            exact mul_le_mul_of_nonneg_left (hX k) (markovMat_nonneg ε X i k)
        _ = R := by rw [← Finset.sum_mul, sum_markovMat_eq_one, one_mul]
    have hb₂_le : |b₂| ≤ MR := by
      have hR_meas : Measurable (meanFieldR ε h φ) := by
        rw [meanFieldR_def]; exact hφ_meas.add (measurable_const.mul hh_meas)
      have hR_bd : ∀ y, |meanFieldR ε h φ y| ≤ MR := fun y ↦ by
        rw [meanFieldR_apply]
        calc |φ y + ε * h y| ≤ |φ y| + |ε * h y| := abs_add_le _ _
          _ = |φ y| + ε * |h y| := by rw [abs_mul, abs_of_pos hε]
          _ ≤ MR := add_le_add (hφ_bound y) (mul_le_mul_of_nonneg_left (hh_bound y) hε.le)
      have htd_int : Integrable (fun y ↦ transDensityMeas ε μ (X i) y) μ := by
        simp only [transDensityMeas_apply]
        exact (integrable_qTildeMeas_right μ hε hR hc₀_pos hc₀ (hX i)).div_const _
      have htd_meas := measurable_transDensityMeas_right μ hε hR hc₀_pos hc₀ (X i)
      have hint2 : Integrable (fun y ↦ transDensityMeas ε μ (X i) y • meanFieldR ε h φ y) μ :=
        (htd_int.const_mul MR).mono' (htd_meas.smul hR_meas).aestronglyMeasurable
          (Filter.Eventually.of_forall fun y ↦ by
            rw [smul_eq_mul, Real.norm_eq_abs, abs_mul,
              abs_of_nonneg (transDensityMeas_nonneg_on_ball μ hε hR hc₀_pos hc₀ (hX i) y),
              mul_comm]
            exact mul_le_mul_of_nonneg_right (hR_bd y)
              (transDensityMeas_nonneg_on_ball μ hε hR hc₀_pos hc₀ (hX i) y))
      calc |∫ y, transDensityMeas ε μ (X i) y • meanFieldR ε h φ y ∂μ|
          ≤ ∫ y, |transDensityMeas ε μ (X i) y • meanFieldR ε h φ y| ∂μ := by
            simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm
              (fun y ↦ transDensityMeas ε μ (X i) y • meanFieldR ε h φ y)
        _ ≤ ∫ y, MR * transDensityMeas ε μ (X i) y ∂μ :=
            integral_mono hint2.norm (htd_int.const_mul MR) fun y ↦ by
              rw [smul_eq_mul, abs_mul,
                abs_of_nonneg (transDensityMeas_nonneg_on_ball μ hε hR hc₀_pos hc₀ (hX i) y),
                mul_comm]
              exact mul_le_mul_of_nonneg_right (hR_bd y)
                (transDensityMeas_nonneg_on_ball μ hε hR hc₀_pos hc₀ (hX i) y)
        _ = MR := by
            rw [integral_const_mul, integral_transDensityMeas_eq_one μ hε hR hc₀_pos hc₀ (hX i),
              mul_one]
    rw [hB_eq, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity : 0 < 1 / (2 * ε)), mul_pow]
    have htri3 := norm_add_three_sq_le (u₁ - v₁) (-(a₂ - b₂) • u₃) (-b₂ • (u₃ - v₃))
    have ht2 : ‖-(a₂ - b₂) • u₃‖ ^ 2 ≤ R ^ 2 * ‖a₂ - b₂‖ ^ 2 := by
      rw [norm_smul, Real.norm_eq_abs, abs_neg, mul_pow, Real.norm_eq_abs]
      have h1 : ‖u₃‖ ^ 2 ≤ R ^ 2 := by nlinarith [norm_nonneg u₃]
      nlinarith [sq_nonneg |a₂ - b₂|]
    have ht3 : ‖-b₂ • (u₃ - v₃)‖ ^ 2 ≤ MR ^ 2 * ‖u₃ - v₃‖ ^ 2 := by
      rw [norm_smul, Real.norm_eq_abs, abs_neg, mul_pow]
      have h1 : |b₂| ^ 2 ≤ MR ^ 2 := by nlinarith [abs_nonneg b₂]
      nlinarith [sq_nonneg ‖u₃ - v₃‖]
    have hcomb : (1 / (2 * ε)) ^ 2 * ‖u₁ - v₁ + -(a₂ - b₂) • u₃ + -b₂ • (u₃ - v₃)‖ ^ 2 ≤
        (3 / (4 * ε ^ 2)) * (‖u₁ - v₁‖ ^ 2 + R ^ 2 * ‖a₂ - b₂‖ ^ 2 + MR ^ 2 * ‖u₃ - v₃‖ ^ 2) := by
      have h1 : ‖u₁ - v₁ + -(a₂ - b₂) • u₃ + -b₂ • (u₃ - v₃)‖ ^ 2 ≤
          3 * (‖u₁ - v₁‖ ^ 2 + R ^ 2 * ‖a₂ - b₂‖ ^ 2 + MR ^ 2 * ‖u₃ - v₃‖ ^ 2) := by linarith
      calc (1 / (2 * ε)) ^ 2 * ‖u₁ - v₁ + -(a₂ - b₂) • u₃ + -b₂ • (u₃ - v₃)‖ ^ 2
          ≤ (1 / (2 * ε)) ^ 2 *
              (3 * (‖u₁ - v₁‖ ^ 2 + R ^ 2 * ‖a₂ - b₂‖ ^ 2 + MR ^ 2 * ‖u₃ - v₃‖ ^ 2)) :=
            mul_le_mul_of_nonneg_left h1 (sq_nonneg _)
        _ = (3 / (4 * ε ^ 2)) *
              (‖u₁ - v₁‖ ^ 2 + R ^ 2 * ‖a₂ - b₂‖ ^ 2 + MR ^ 2 * ‖u₃ - v₃‖ ^ 2) := by
            field_simp [hε.ne']; ring
    exact (mul_le_mul_of_nonneg_left hcomb zero_le_two).trans_eq (by ring)

private lemma norm_integral_transDensityMeas_smul_scalar_le {ε R c₀ Mg : ℝ}
    {μ : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure μ]
    (hε : 0 < ε) (hR : 0 ≤ R) (hc₀_pos : 0 < c₀)
    (hc₀ : c₀ ≤ (μ (Metric.closedBall 0 R)).toReal)
    {g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hg_meas : Measurable g) (hg_bd : ∀ y, |g y| ≤ Mg)
    {x : EuclideanSpace ℝ (Fin d)} (hx : ‖x‖ ≤ R) :
    ‖∫ y, transDensityMeas ε μ x y • g y ∂μ‖ ≤ Mg := by
  have htd_int : Integrable (fun y ↦ transDensityMeas ε μ x y) μ := by
    simp_rw [transDensityMeas_apply]
    exact (integrable_qTildeMeas_right μ hε hR hc₀_pos hc₀ hx).div_const _
  have hint : Integrable (fun y ↦ transDensityMeas ε μ x y • g y) μ :=
    (htd_int.const_mul Mg).mono'
      ((measurable_transDensityMeas_right μ hε hR hc₀_pos hc₀ x).smul
        hg_meas).aestronglyMeasurable
      (Filter.Eventually.of_forall fun y ↦ by
        rw [smul_eq_mul, Real.norm_eq_abs, abs_mul,
          abs_of_nonneg (transDensityMeas_nonneg_on_ball μ hε hR hc₀_pos hc₀ hx y), mul_comm]
        exact mul_le_mul_of_nonneg_right (hg_bd y)
          (transDensityMeas_nonneg_on_ball μ hε hR hc₀_pos hc₀ hx y))
  calc ‖∫ y, transDensityMeas ε μ x y • g y ∂μ‖
      ≤ ∫ y, ‖transDensityMeas ε μ x y • g y‖ ∂μ := norm_integral_le_integral_norm _
    _ ≤ ∫ y, Mg * transDensityMeas ε μ x y ∂μ :=
        integral_mono hint.norm (htd_int.const_mul Mg) fun y ↦ by
          rw [smul_eq_mul, Real.norm_eq_abs, abs_mul,
            abs_of_nonneg (transDensityMeas_nonneg_on_ball μ hε hR hc₀_pos hc₀ hx y), mul_comm]
          exact mul_le_mul_of_nonneg_right (hg_bd y)
            (transDensityMeas_nonneg_on_ball μ hε hR hc₀_pos hc₀ hx y)
    _ = Mg := by
        rw [integral_const_mul, integral_transDensityMeas_eq_one μ hε hR hc₀_pos hc₀ hx, mul_one]

private lemma integrable_qTildeMeas_smul_weighted_id {ε R c₀ Mg : ℝ}
    {μ : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure μ]
    (hε : 0 < ε) (hR : 0 ≤ R) (hc₀_pos : 0 < c₀)
    (hc₀ : c₀ ≤ (μ (Metric.closedBall 0 R)).toReal)
    {g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hg_meas : Measurable g) (hg_bd : ∀ y, |g y| ≤ Mg)
    {x : EuclideanSpace ℝ (Fin d)} (hx : ‖x‖ ≤ R) :
    Integrable (fun y ↦ qTildeMeas ε μ x y • (g y • y)) μ := by
  have hgy_meas : Measurable (fun y ↦ g y • y) := hg_meas.smul measurable_id
  exact ((integrable_smul_qTildeMeas_right μ hε hR hc₀_pos hc₀ hx).norm.const_mul Mg).mono'
    ((continuous_qTildeMeas_right μ hε hR hc₀_pos hc₀ x).measurable.smul
      hgy_meas).aestronglyMeasurable
    (Filter.Eventually.of_forall fun y ↦ by
      rw [norm_smul, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_nonneg (qTildeMeas_nonneg ε μ x y)]
      have hcomm : qTildeMeas ε μ x y * (|g y| * ‖y‖) = |g y| * (qTildeMeas ε μ x y * ‖y‖) := by
        ring
      rw [hcomm]
      exact mul_le_mul_of_nonneg_right (hg_bd y)
        (mul_nonneg (qTildeMeas_nonneg ε μ x y) (norm_nonneg y)))

private lemma norm_integral_transDensityMeas_smul_weighted_id_le {ε R c₀ Mg : ℝ}
    {μ : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure μ]
    (hε : 0 < ε) (hR : 0 ≤ R) (hc₀_pos : 0 < c₀)
    (hc₀ : c₀ ≤ (μ (Metric.closedBall 0 R)).toReal)
    {g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hMg : 0 ≤ Mg) (hg_meas : Measurable g) (hg_bd : ∀ y, |g y| ≤ Mg)
    {x : EuclideanSpace ℝ (Fin d)} (hx : ‖x‖ ≤ R) :
    ‖∫ y, transDensityMeas ε μ x y • (g y • y) ∂μ‖ ≤ Mg * transMeanNormBound ε R c₀ := by
  have hs_lo := sEpsMeas_ge_on_ball μ hε hR hc₀_pos hc₀ hx
  have hs_pos := sEpsMeas_pos_on_ball μ hε hR hc₀_pos hc₀ hx
  have hint : Integrable (fun y ↦ transDensityMeas ε μ x y • (g y • y)) μ := by
    have h1 : (fun y ↦ transDensityMeas ε μ x y • (g y • y)) =
        fun y ↦ (sEpsMeas ε μ x)⁻¹ • (qTildeMeas ε μ x y • (g y • y)) := by
      ext y; rw [transDensityMeas_apply, div_eq_inv_mul, mul_smul]
    rw [h1]
    exact (integrable_qTildeMeas_smul_weighted_id hε hR hc₀_pos hc₀ hg_meas hg_bd hx).smul
      (sEpsMeas ε μ x)⁻¹
  calc ‖∫ y, transDensityMeas ε μ x y • (g y • y) ∂μ‖
      ≤ ∫ y, ‖transDensityMeas ε μ x y • (g y • y)‖ ∂μ := norm_integral_le_integral_norm _
    _ ≤ ∫ _y, Mg * transMeanNormBound ε R c₀ ∂μ := by
        refine integral_mono hint.norm (integrable_const _) fun y ↦ ?_
        rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
          abs_of_nonneg (transDensityMeas_nonneg_on_ball μ hε hR hc₀_pos hc₀ hx y),
          transDensityMeas_apply, div_eq_inv_mul]
        have hinv_le : (sEpsMeas ε μ x)⁻¹ ≤ (c₀ * ballMinKernel ε R)⁻¹ :=
          inv_anti₀ (mul_pos hc₀_pos (ballMinKernel_pos ε R)) hs_lo
        have hmul : (sEpsMeas ε μ x)⁻¹ * (‖y‖ * qTildeMeas ε μ x y) ≤
            transMeanNormBound ε R c₀ := by
          rw [transMeanNormBound_apply]
          exact mul_le_mul hinv_le (norm_mul_qTildeMeas_le μ hε hR hc₀_pos hc₀ hx y)
            (mul_nonneg (norm_nonneg y) (qTildeMeas_nonneg ε μ x y))
            (inv_nonneg.mpr (mul_nonneg hc₀_pos.le (ballMinKernel_nonneg ε R)))
        calc (sEpsMeas ε μ x)⁻¹ * qTildeMeas ε μ x y * (|g y| * ‖y‖)
            = |g y| * ((sEpsMeas ε μ x)⁻¹ * (‖y‖ * qTildeMeas ε μ x y)) := by ring
          _ ≤ Mg * transMeanNormBound ε R c₀ := mul_le_mul (hg_bd y) hmul
              (mul_nonneg (inv_nonneg.mpr hs_pos.le)
                (mul_nonneg (norm_nonneg y) (qTildeMeas_nonneg ε μ x y))) hMg
    _ = Mg * transMeanNormBound ε R c₀ := by simp

private lemma integral_sq_empOp_sub_measOp_scalar_le [NeZero N]
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {μ : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure μ]
    {ε R c₀ Mg : ℝ}
    (hε : 0 < ε) (hR : 0 ≤ R) (hc₀_pos : 0 < c₀)
    (hc₀ : c₀ ≤ (μ (Metric.closedBall 0 R)).toReal)
    {Xbar : Fin N → Ω → EuclideanSpace ℝ (Fin d)}
    (hXbar_meas : ∀ m, Measurable (Xbar m))
    (hXbar_indep : iIndepFun Xbar P)
    (hXbar_law : ∀ m, P.map (Xbar m) = μ)
    {g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hMg : 0 ≤ Mg) (hg_meas : Measurable g) (hg_bd : ∀ y, |g y| ≤ Mg) (m : Fin N) :
    ∫ ω, (if ∀ j : Fin N, ‖Xbar j ω‖ ≤ R then
        ‖∑ k : Fin N, markovMat ε (fun j ↦ Xbar j ω) m k • g (Xbar k ω) -
          ∫ y, transDensityMeas ε μ (Xbar m ω) y • g y ∂μ‖ ^ 2 else 0) ∂P ≤
      opErrConst ε R c₀ Mg Mg (Mg ^ 2 * (c₀⁻¹ * Real.exp (9 * R ^ 2 / (4 * ε)))) / (N : ℝ) := by
  have hsq_int : ∀ x, ‖x‖ ≤ R → Integrable (fun y ↦ ‖g y‖ ^ 2 * qTildeMeas ε μ x y ^ 2) μ :=
    fun x hx ↦ ((integrable_qTildeMeas_sq_right μ hε hR hc₀_pos hc₀ hx).const_mul (Mg ^ 2)).mono'
      ((hg_meas.norm.pow_const 2).mul
        ((continuous_qTildeMeas_right μ hε hR hc₀_pos hc₀ x).measurable.pow_const
          2)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun y ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), Real.norm_eq_abs]
        have h1 : |g y| ^ 2 ≤ Mg ^ 2 := by have := hg_bd y; nlinarith [abs_nonneg (g y)]
        exact mul_le_mul_of_nonneg_right h1 (sq_nonneg _))
  refine integral_sq_empOp_sub_measOp_le_on_ball hε hR hc₀_pos hc₀ hMg hMg (by positivity)
    hXbar_meas hXbar_indep hXbar_law hg_meas
    (fun x _ ↦ by simpa [Real.norm_eq_abs] using hg_bd x)
    (fun x hx ↦ ((integrable_qTildeMeas_right μ hε hR hc₀_pos hc₀ hx).const_mul Mg).mono'
      ((continuous_qTildeMeas_right μ hε hR hc₀_pos hc₀ x).measurable.smul
        hg_meas).aestronglyMeasurable
      (Filter.Eventually.of_forall fun y ↦ by
        rw [smul_eq_mul, Real.norm_eq_abs, abs_mul,
          abs_of_nonneg (qTildeMeas_nonneg ε μ x y), mul_comm]
        exact mul_le_mul_of_nonneg_right (hg_bd y) (qTildeMeas_nonneg ε μ x y)))
    (fun _ hx ↦ norm_integral_transDensityMeas_smul_scalar_le hε hR hc₀_pos hc₀ hg_meas
      hg_bd hx)
    hsq_int
    (fun x hx ↦ by
      calc ∫ y, ‖g y‖ ^ 2 * qTildeMeas ε μ x y ^ 2 ∂μ
          ≤ ∫ y, Mg ^ 2 * qTildeMeas ε μ x y ^ 2 ∂μ :=
            integral_mono (hsq_int x hx)
              ((integrable_qTildeMeas_sq_right μ hε hR hc₀_pos hc₀ hx).const_mul (Mg ^ 2))
              fun y ↦ by
                rw [Real.norm_eq_abs]
                have h1 : |g y| ^ 2 ≤ Mg ^ 2 := by have := hg_bd y; nlinarith [abs_nonneg (g y)]
                exact mul_le_mul_of_nonneg_right h1 (sq_nonneg _)
        _ = Mg ^ 2 * ∫ y, qTildeMeas ε μ x y ^ 2 ∂μ := integral_const_mul _ _
        _ ≤ Mg ^ 2 * (c₀⁻¹ * Real.exp (9 * R ^ 2 / (4 * ε))) := mul_le_mul_of_nonneg_left
              (integral_qTildeMeas_sq_le μ hε hR hc₀_pos hc₀ hx) (sq_nonneg _)) m

private lemma integral_sq_empOp_sub_measOp_weighted_id_le [NeZero N]
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {μ : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure μ]
    {ε R c₀ Mg : ℝ}
    (hε : 0 < ε) (hR : 0 ≤ R) (hc₀_pos : 0 < c₀)
    (hc₀ : c₀ ≤ (μ (Metric.closedBall 0 R)).toReal)
    {Xbar : Fin N → Ω → EuclideanSpace ℝ (Fin d)}
    (hXbar_meas : ∀ m, Measurable (Xbar m))
    (hXbar_indep : iIndepFun Xbar P)
    (hXbar_law : ∀ m, P.map (Xbar m) = μ)
    {g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hMg : 0 ≤ Mg) (hg_meas : Measurable g) (hg_bd : ∀ y, |g y| ≤ Mg) (i : Fin N) :
    ∫ ω, (if ∀ j : Fin N, ‖Xbar j ω‖ ≤ R then
        ‖∑ k : Fin N, markovMat ε (fun j ↦ Xbar j ω) i k • (g (Xbar k ω) • Xbar k ω) -
          ∫ y, transDensityMeas ε μ (Xbar i ω) y • (g y • y) ∂μ‖ ^ 2 else 0) ∂P ≤
      opErrConst ε R c₀ (Mg * R) (Mg * transMeanNormBound ε R c₀)
        (Mg ^ 2 * ((8 * ε * Real.exp (-1) / c₀) * Real.exp (19 * R ^ 2 / (4 * ε)))) / (N : ℝ) := by
  have hMy_nn : 0 ≤ transMeanNormBound ε R c₀ := transMeanNormBound_nonneg hc₀_pos
  have hgy_meas : Measurable (fun y : EuclideanSpace ℝ (Fin d) ↦ g y • y) :=
    hg_meas.smul measurable_id
  have hsq_int : ∀ x, ‖x‖ ≤ R →
      Integrable (fun y ↦ ‖g y • y‖ ^ 2 * qTildeMeas ε μ x y ^ 2) μ := fun x hx ↦
    ((integrable_norm_sq_mul_qTildeMeas_sq_right μ hε hR hc₀_pos hc₀ hx).const_mul (Mg ^ 2)).mono'
      ((hgy_meas.norm.pow_const 2).mul
        ((continuous_qTildeMeas_right μ hε hR hc₀_pos hc₀ x).measurable.pow_const
          2)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun y ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), norm_smul, Real.norm_eq_abs, mul_pow,
          mul_assoc]
        have h1 : |g y| ^ 2 ≤ Mg ^ 2 := by have := hg_bd y; nlinarith [abs_nonneg (g y)]
        exact mul_le_mul_of_nonneg_right h1 (by positivity))
  refine integral_sq_empOp_sub_measOp_le_on_ball hε hR hc₀_pos hc₀
    (mul_nonneg hMg hR) (mul_nonneg hMg hMy_nn) (by positivity)
    hXbar_meas hXbar_indep hXbar_law hgy_meas
    (fun x hx ↦ by
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul (hg_bd x) hx (norm_nonneg x) hMg)
    (fun _ hx ↦ integrable_qTildeMeas_smul_weighted_id hε hR hc₀_pos hc₀ hg_meas hg_bd hx)
    (fun _ hx ↦ norm_integral_transDensityMeas_smul_weighted_id_le hε hR hc₀_pos hc₀ hMg hg_meas
      hg_bd hx)
    hsq_int
    (fun x hx ↦ by
      calc ∫ y, ‖g y • y‖ ^ 2 * qTildeMeas ε μ x y ^ 2 ∂μ
          ≤ ∫ y, Mg ^ 2 * (‖y‖ ^ 2 * qTildeMeas ε μ x y ^ 2) ∂μ :=
            integral_mono (hsq_int x hx)
              ((integrable_norm_sq_mul_qTildeMeas_sq_right μ hε hR hc₀_pos hc₀ hx).const_mul _)
              fun y ↦ by
                rw [norm_smul, Real.norm_eq_abs, mul_pow, mul_assoc]
                have h1 : |g y| ^ 2 ≤ Mg ^ 2 := by have := hg_bd y; nlinarith [abs_nonneg (g y)]
                exact mul_le_mul_of_nonneg_right h1 (by positivity)
        _ = Mg ^ 2 * ∫ y, ‖y‖ ^ 2 * qTildeMeas ε μ x y ^ 2 ∂μ := integral_const_mul _ _
        _ ≤ Mg ^ 2 * ((8 * ε * Real.exp (-1) / c₀) * Real.exp (19 * R ^ 2 / (4 * ε))) :=
              mul_le_mul_of_nonneg_left
                (integral_norm_sq_mul_qTildeMeas_sq_le μ hε hR hc₀_pos hc₀ hx) (sq_nonneg _)) i

private lemma integrable_empOp_sub_measOp_sq_on_ball
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {μ : Measure (EuclideanSpace ℝ (Fin d))} [SFinite μ]
    {F' : Type*} [NormedAddCommGroup F'] [NormedSpace ℝ F'] [MeasurableSpace F']
    [BorelSpace F'] [SecondCountableTopology F']
    {ε R Bg Mg : ℝ}
    {Xbar : Fin N → Ω → EuclideanSpace ℝ (Fin d)}
    (hXbar_meas : ∀ m, Measurable (Xbar m))
    {g : EuclideanSpace ℝ (Fin d) → F'}
    (hBg : 0 ≤ Bg) (hMg : 0 ≤ Mg) (hg_meas : Measurable g)
    (hg_ball : ∀ x, ‖x‖ ≤ R → ‖g x‖ ≤ Bg)
    (hg_mean : ∀ x, ‖x‖ ≤ R → ‖∫ y, transDensityMeas ε μ x y • g y ∂μ‖ ≤ Mg)
    (m : Fin N) :
    Integrable (fun ω ↦ if ∀ j : Fin N, ‖Xbar j ω‖ ≤ R then
      ‖∑ k : Fin N, markovMat ε (fun j ↦ Xbar j ω) m k • g (Xbar k ω) -
        ∫ y, transDensityMeas ε μ (Xbar m ω) y • g y ∂μ‖ ^ 2 else 0) P := by
  classical
  have hball_set : MeasurableSet {ω | ∀ j : Fin N, ‖Xbar j ω‖ ≤ R} := by
    rw [show {ω | ∀ j : Fin N, ‖Xbar j ω‖ ≤ R} =
        ⋂ j : Fin N, (fun ω ↦ ‖Xbar j ω‖) ⁻¹' Set.Iic R by ext ω; simp]
    exact MeasurableSet.iInter fun j ↦ (hXbar_meas j).norm measurableSet_Iic
  have hmeas : Measurable (fun ω ↦ if ∀ j : Fin N, ‖Xbar j ω‖ ≤ R then
      ‖∑ k : Fin N, markovMat ε (fun j ↦ Xbar j ω) m k • g (Xbar k ω) -
        ∫ y, transDensityMeas ε μ (Xbar m ω) y • g y ∂μ‖ ^ 2 else 0) :=
    Measurable.ite hball_set
      (((Finset.measurable_sum Finset.univ fun k _ ↦
        (measurable_markovMat_apply ε hXbar_meas m k).smul (hg_meas.comp (hXbar_meas k))).sub
        ((measurable_transOp ε μ hg_meas).comp (hXbar_meas m))).norm.pow_const 2)
      measurable_const
  refine Integrable.of_bound hmeas.aestronglyMeasurable ((Bg + Mg) ^ 2)
    (Filter.Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (by split_ifs <;> positivity)]
  split_ifs with hX
  · have hnorm : ‖∑ k : Fin N, markovMat ε (fun j ↦ Xbar j ω) m k • g (Xbar k ω) -
        ∫ y, transDensityMeas ε μ (Xbar m ω) y • g y ∂μ‖ ≤ Bg + Mg := by
      refine (norm_sub_le _ _).trans (add_le_add ?_ (hg_mean (Xbar m ω) (hX m)))
      calc ‖∑ k : Fin N, markovMat ε (fun j ↦ Xbar j ω) m k • g (Xbar k ω)‖
          ≤ ∑ k : Fin N, ‖markovMat ε (fun j ↦ Xbar j ω) m k • g (Xbar k ω)‖ := norm_sum_le _ _
        _ ≤ ∑ k : Fin N, markovMat ε (fun j ↦ Xbar j ω) m k * Bg :=
            Finset.sum_le_sum fun k _ ↦ by
              rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (markovMat_nonneg ε _ m k)]
              exact mul_le_mul_of_nonneg_left (hg_ball (Xbar k ω) (hX k))
                (markovMat_nonneg ε _ m k)
        _ = Bg := by rw [← Finset.sum_mul, sum_markovMat_eq_one, one_mul]
    nlinarith [norm_nonneg (∑ k : Fin N, markovMat ε (fun j ↦ Xbar j ω) m k • g (Xbar k ω) -
      ∫ y, transDensityMeas ε μ (Xbar m ω) y • g y ∂μ)]
  · positivity

private lemma integrable_empGain_sub_meanField_sq_on_ball [NeZero N]
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {μ : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure μ]
    {ε R c₀ M_h M_φ : ℝ}
    (hε : 0 < ε) (hR : 0 ≤ R) (hc₀_pos : 0 < c₀)
    (hc₀ : c₀ ≤ (μ (Metric.closedBall 0 R)).toReal)
    {Xbar : Fin N → Ω → EuclideanSpace ℝ (Fin d)}
    (hXbar_meas : ∀ m, Measurable (Xbar m))
    {h φ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hM_h : 0 ≤ M_h) (hh_meas : Measurable h) (hh_bound : ∀ x, |h x| ≤ M_h)
    (hM_φ : 0 ≤ M_φ) (hφ_meas : Measurable φ) (hφ_bound : ∀ x, |φ x| ≤ M_φ)
    (i : Fin N) :
    Integrable (fun ω ↦ if ∀ m : Fin N, ‖Xbar m ω‖ ≤ R then
      ‖empGainInf ε (fun m ↦ Xbar m ω) h i -
        meanFieldGainMeas ε μ h φ (Xbar i ω)‖ ^ 2 else 0) P := by
  classical
  have hball_set : MeasurableSet {ω | ∀ m : Fin N, ‖Xbar m ω‖ ≤ R} := by
    rw [show {ω | ∀ m : Fin N, ‖Xbar m ω‖ ≤ R} =
        ⋂ m : Fin N, (fun ω ↦ ‖Xbar m ω‖) ⁻¹' Set.Iic R by ext ω; simp]
    exact MeasurableSet.iInter fun m ↦ (hXbar_meas m).norm measurableSet_Iic
  set Cgain : ℝ := (R / ε) * cGammaBall ε R M_h +
    ((M_φ + ε * M_h) / ε) * transMeanNormBound ε R c₀
  have hmeas : Measurable (fun ω ↦ if ∀ m : Fin N, ‖Xbar m ω‖ ≤ R then
      ‖empGainInf ε (fun m ↦ Xbar m ω) h i -
        meanFieldGainMeas ε μ h φ (Xbar i ω)‖ ^ 2 else 0) :=
    Measurable.ite hball_set
      (((measurable_empGainInf_apply ε hXbar_meas hh_meas i).sub
        ((measurable_meanFieldGainMeas ε μ hh_meas hφ_meas).comp
          (hXbar_meas i))).norm.pow_const 2)
      measurable_const
  refine Integrable.of_bound hmeas.aestronglyMeasurable (Cgain ^ 2)
    (Filter.Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (by split_ifs <;> positivity)]
  split_ifs with hX
  · have h1 := norm_empGainInf_le_of_bound_on_ball hε hX hM_h hh_bound i
    have h2 := norm_meanFieldGainMeas_le_on_ball μ hε hR hc₀_pos hc₀ hM_h hh_meas hh_bound
      hM_φ hφ_meas hφ_bound (hX i)
    have h3 : ‖empGainInf ε (fun m ↦ Xbar m ω) h i -
        meanFieldGainMeas ε μ h φ (Xbar i ω)‖ ≤ Cgain :=
      (norm_sub_le _ _).trans (add_le_add h1 h2)
    nlinarith [norm_nonneg (empGainInf ε (fun m ↦ Xbar m ω) h i -
      meanFieldGainMeas ε μ h φ (Xbar i ω))]
  · positivity

private lemma lemma_slln_empGain_on_ball_particle [NeZero N]
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {μ : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure μ]
    {ε R c₀ M_h M_φ : ℝ}
    (hε : 0 < ε) (hR : 0 ≤ R) (hc₀_pos : 0 < c₀)
    (hc₀ : c₀ ≤ (μ (Metric.closedBall 0 R)).toReal)
    {Xbar : Fin N → Ω → EuclideanSpace ℝ (Fin d)}
    (hXbar_meas : ∀ m, Measurable (Xbar m))
    (hXbar_indep : iIndepFun Xbar P)
    (hXbar_law : ∀ m, P.map (Xbar m) = μ)
    {h φ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hM_h : 0 ≤ M_h) (hh_meas : Measurable h) (hh_bound : ∀ x, |h x| ≤ M_h)
    (hM_φ : 0 ≤ M_φ) (hφ_meas : Measurable φ) (hφ_bound : ∀ x, |φ x| ≤ M_φ)
    (hfp : IsMeanFieldFixedPointMeas ε μ h φ) (i : Fin N) :
    ∫ ω, (if ∀ m : Fin N, ‖Xbar m ω‖ ≤ R then
        ‖empGainInf ε (fun m ↦ Xbar m ω) h i -
          meanFieldGainMeas ε μ h φ (Xbar i ω)‖ ^ 2 else 0) ∂P ≤
      sllnGainConst ε R c₀ M_h M_φ / (N : ℝ) := by
  classical
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne N))
  set α : ℝ := ballMinKernel ε R
  set Kq : ℝ := c₀⁻¹ * Real.exp (9 * R ^ 2 / (4 * ε))
  set Ky : ℝ := (8 * ε * Real.exp (-1) / c₀) * Real.exp (19 * R ^ 2 / (4 * ε))
  set My : ℝ := transMeanNormBound ε R c₀
  set MR : ℝ := M_φ + ε * M_h
  have hMR_nn : 0 ≤ MR := by positivity
  have hMy_nn : 0 ≤ My := transMeanNormBound_nonneg hc₀_pos
  have hR_meas : Measurable (meanFieldR ε h φ) := by
    rw [meanFieldR_def]; exact hφ_meas.add (measurable_const.mul hh_meas)
  have hRy_meas : Measurable (fun y : EuclideanSpace ℝ (Fin d) ↦ meanFieldR ε h φ y • y) :=
    hR_meas.smul measurable_id
  have hR_bd : ∀ y, |meanFieldR ε h φ y| ≤ MR := fun y ↦ by
    rw [meanFieldR_apply]
    calc |φ y + ε * h y| ≤ |φ y| + |ε * h y| := abs_add_le _ _
      _ = |φ y| + ε * |h y| := by rw [abs_mul, abs_of_pos hε]
      _ ≤ MR := add_le_add (hφ_bound y) (mul_le_mul_of_nonneg_left (hh_bound y) hε.le)
  set E_φ : Ω → ℝ := fun ω ↦ (N : ℝ)⁻¹ * ∑ m : Fin N,
    if ∀ j : Fin N, ‖Xbar j ω‖ ≤ R then
      ‖∑ k : Fin N, markovMat ε (fun j ↦ Xbar j ω) m k • φ (Xbar k ω) -
        ∫ y, transDensityMeas ε μ (Xbar m ω) y • φ y ∂μ‖ ^ 2 else 0
  set E_Ry : Ω → ℝ := fun ω ↦ if ∀ j : Fin N, ‖Xbar j ω‖ ≤ R then
    ‖∑ k : Fin N, markovMat ε (fun j ↦ Xbar j ω) i k •
        (meanFieldR ε h φ (Xbar k ω) • Xbar k ω) -
      ∫ y, transDensityMeas ε μ (Xbar i ω) y • (meanFieldR ε h φ y • y) ∂μ‖ ^ 2 else 0
  set E_R : Ω → ℝ := fun ω ↦ if ∀ j : Fin N, ‖Xbar j ω‖ ≤ R then
    ‖∑ k : Fin N, markovMat ε (fun j ↦ Xbar j ω) i k • meanFieldR ε h φ (Xbar k ω) -
      ∫ y, transDensityMeas ε μ (Xbar i ω) y • meanFieldR ε h φ y ∂μ‖ ^ 2 else 0
  set E_id : Ω → ℝ := fun ω ↦ if ∀ j : Fin N, ‖Xbar j ω‖ ≤ R then
    ‖∑ k : Fin N, markovMat ε (fun j ↦ Xbar j ω) i k • Xbar k ω -
      ∫ y, transDensityMeas ε μ (Xbar i ω) y • y ∂μ‖ ^ 2 else 0
  have hint_φ : ∀ m, Integrable (fun ω ↦ if ∀ j : Fin N, ‖Xbar j ω‖ ≤ R then
      ‖∑ k : Fin N, markovMat ε (fun j ↦ Xbar j ω) m k • φ (Xbar k ω) -
        ∫ y, transDensityMeas ε μ (Xbar m ω) y • φ y ∂μ‖ ^ 2 else 0) P :=
    integrable_empOp_sub_measOp_sq_on_ball hXbar_meas hM_φ hM_φ hφ_meas
      (fun x _ ↦ by simpa [Real.norm_eq_abs] using hφ_bound x)
      (fun _ hx ↦ norm_integral_transDensityMeas_smul_scalar_le hε hR hc₀_pos hc₀ hφ_meas
        hφ_bound hx)
  have hEφ_int : Integrable E_φ P :=
    (integrable_finsetSum Finset.univ fun m _ ↦ hint_φ m).const_mul _
  have hER_int : Integrable E_R P :=
    integrable_empOp_sub_measOp_sq_on_ball hXbar_meas hMR_nn hMR_nn hR_meas
      (fun x _ ↦ by simpa [Real.norm_eq_abs] using hR_bd x)
      (fun _ hx ↦ norm_integral_transDensityMeas_smul_scalar_le hε hR hc₀_pos hc₀ hR_meas
        hR_bd hx) i
  have hEid_int : Integrable E_id P :=
    integrable_empOp_sub_measOp_sq_on_ball hXbar_meas hR hMy_nn measurable_id (fun _ hx ↦ hx)
      (fun x hx ↦ norm_integral_transDensityMeas_smul_id_le μ hε hR hc₀_pos hc₀ hx) i
  have hERy_int : Integrable E_Ry P :=
    integrable_empOp_sub_measOp_sq_on_ball hXbar_meas (mul_nonneg hMR_nn hR)
      (mul_nonneg hMR_nn hMy_nn) hRy_meas
      (fun x hx ↦ by
        rw [norm_smul, Real.norm_eq_abs]
        exact mul_le_mul (hR_bd x) hx (norm_nonneg x) hMR_nn)
      (fun _ hx ↦ norm_integral_transDensityMeas_smul_weighted_id_le hε hR hc₀_pos hc₀ hMR_nn
        hR_meas hR_bd hx) i
  have hEφ_bd : ∫ ω, E_φ ω ∂P ≤ opErrConst ε R c₀ M_φ M_φ (M_φ ^ 2 * Kq) / (N : ℝ) := by
    dsimp only [E_φ]
    rw [integral_const_mul, integral_finsetSum _ fun m _ ↦ hint_φ m]
    calc (N : ℝ)⁻¹ * ∑ m : Fin N, _
        ≤ (N : ℝ)⁻¹ * ∑ _m : Fin N, (opErrConst ε R c₀ M_φ M_φ (M_φ ^ 2 * Kq) / (N : ℝ)) :=
          mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum fun m _ ↦ integral_sq_empOp_sub_measOp_scalar_le hε hR hc₀_pos
              hc₀ hXbar_meas hXbar_indep hXbar_law hM_φ hφ_meas hφ_bound m)
            (inv_nonneg.mpr hN_pos.le)
      _ = opErrConst ε R c₀ M_φ M_φ (M_φ ^ 2 * Kq) / (N : ℝ) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          field_simp [hN_pos.ne']
  have hERy_bd : ∫ ω, E_Ry ω ∂P ≤
      opErrConst ε R c₀ (MR * R) (MR * My) (MR ^ 2 * Ky) / (N : ℝ) :=
    integral_sq_empOp_sub_measOp_weighted_id_le hε hR hc₀_pos hc₀ hXbar_meas hXbar_indep
      hXbar_law hMR_nn hR_meas hR_bd i
  have hER_bd : ∫ ω, E_R ω ∂P ≤ opErrConst ε R c₀ MR MR (MR ^ 2 * Kq) / (N : ℝ) :=
    integral_sq_empOp_sub_measOp_scalar_le hε hR hc₀_pos hc₀ hXbar_meas hXbar_indep
      hXbar_law hMR_nn hR_meas hR_bd i
  have hEid_bd : ∫ ω, E_id ω ∂P ≤ opErrConst ε R c₀ R My Ky / (N : ℝ) :=
    integral_sq_empOp_sub_measOp_le_on_ball hε hR hc₀_pos hc₀ hR hMy_nn (by positivity)
      hXbar_meas hXbar_indep hXbar_law measurable_id (fun _ hx ↦ hx)
      (fun x hx ↦ integrable_smul_qTildeMeas_right μ hε hR hc₀_pos hc₀ hx)
      (fun x hx ↦ norm_integral_transDensityMeas_smul_id_le μ hε hR hc₀_pos hc₀ hx)
      (fun x hx ↦ integrable_norm_sq_mul_qTildeMeas_sq_right μ hε hR hc₀_pos hc₀ hx)
      (fun x hx ↦ integral_norm_sq_mul_qTildeMeas_sq_le μ hε hR hc₀_pos hc₀ hx) i
  have hgain_int := integrable_empGain_sub_meanField_sq_on_ball (P := P) hε hR hc₀_pos hc₀
    hXbar_meas hM_h hh_meas hh_bound hM_φ hφ_meas hφ_bound i
  have hpt : ∀ ω, (if ∀ m : Fin N, ‖Xbar m ω‖ ≤ R then
      ‖empGainInf ε (fun m ↦ Xbar m ω) h i - meanFieldGainMeas ε μ h φ (Xbar i ω)‖ ^ 2 else 0) ≤
      2 * (16 * R ^ 2 / (ε ^ 2 * α ^ 6)) * E_φ ω +
        2 * (3 / (4 * ε ^ 2)) * (E_Ry ω + R ^ 2 * E_R ω + MR ^ 2 * E_id ω) := fun ω ↦ by
    by_cases hX : ∀ m : Fin N, ‖Xbar m ω‖ ≤ R
    · have h1 := norm_empGain_sub_meanField_sq_pointwise hε hR hc₀_pos hc₀ hM_h hh_meas
        hh_bound hM_φ hφ_meas hφ_bound hfp hX i
      have hite : ∀ a b : ℝ, (if ∀ j : Fin N, ‖Xbar j ω‖ ≤ R then a else b) = a := fun _ _ ↦
        ite_eq_left_iff.mpr fun hc ↦ absurd hX hc
      dsimp only [E_φ, E_Ry, E_R, E_id, α, MR]
      simp only [hite]
      exact h1
    · simp only [hX, ↓reduceIte, E_φ, E_Ry, E_R, E_id, Finset.sum_const_zero, mul_zero,
        add_zero, le_refl]
  have hsum1_int : Integrable (fun ω ↦ E_Ry ω + R ^ 2 * E_R ω) P :=
    hERy_int.add (hER_int.const_mul _)
  have hsum_int : Integrable (fun ω ↦ E_Ry ω + R ^ 2 * E_R ω + MR ^ 2 * E_id ω) P :=
    hsum1_int.add (hEid_int.const_mul _)
  have hrhs_int : Integrable (fun ω ↦
      2 * (16 * R ^ 2 / (ε ^ 2 * α ^ 6)) * E_φ ω +
        2 * (3 / (4 * ε ^ 2)) * (E_Ry ω + R ^ 2 * E_R ω + MR ^ 2 * E_id ω)) P :=
    (hEφ_int.const_mul _).add (hsum_int.const_mul _)
  calc ∫ ω, (if ∀ m : Fin N, ‖Xbar m ω‖ ≤ R then
        ‖empGainInf ε (fun m ↦ Xbar m ω) h i -
          meanFieldGainMeas ε μ h φ (Xbar i ω)‖ ^ 2 else 0) ∂P
      ≤ ∫ ω, (2 * (16 * R ^ 2 / (ε ^ 2 * α ^ 6)) * E_φ ω +
          2 * (3 / (4 * ε ^ 2)) * (E_Ry ω + R ^ 2 * E_R ω + MR ^ 2 * E_id ω)) ∂P :=
        integral_mono hgain_int hrhs_int hpt
    _ = 2 * (16 * R ^ 2 / (ε ^ 2 * α ^ 6)) * ∫ ω, E_φ ω ∂P +
          2 * (3 / (4 * ε ^ 2)) *
            (∫ ω, E_Ry ω ∂P + R ^ 2 * ∫ ω, E_R ω ∂P + MR ^ 2 * ∫ ω, E_id ω ∂P) := by
        rw [integral_add (hEφ_int.const_mul _) (hsum_int.const_mul _),
          integral_const_mul (2 * (16 * R ^ 2 / (ε ^ 2 * α ^ 6))),
          integral_const_mul (2 * (3 / (4 * ε ^ 2))),
          integral_add hsum1_int (hEid_int.const_mul _),
          integral_add hERy_int (hER_int.const_mul _),
          integral_const_mul (R ^ 2), integral_const_mul (MR ^ 2)]
    _ ≤ 2 * (16 * R ^ 2 / (ε ^ 2 * α ^ 6)) *
          (opErrConst ε R c₀ M_φ M_φ (M_φ ^ 2 * Kq) / (N : ℝ)) +
        2 * (3 / (4 * ε ^ 2)) *
          (opErrConst ε R c₀ (MR * R) (MR * My) (MR ^ 2 * Ky) / (N : ℝ) +
            R ^ 2 * (opErrConst ε R c₀ MR MR (MR ^ 2 * Kq) / (N : ℝ)) +
            MR ^ 2 * (opErrConst ε R c₀ R My Ky / (N : ℝ))) := by
        refine add_le_add (mul_le_mul_of_nonneg_left hEφ_bd (by positivity))
          (mul_le_mul_of_nonneg_left (add_le_add
            (add_le_add hERy_bd (mul_le_mul_of_nonneg_left hER_bd (sq_nonneg _)))
            (mul_le_mul_of_nonneg_left hEid_bd (sq_nonneg _))) (by positivity))
    _ = sllnGainConst ε R c₀ M_h M_φ / (N : ℝ) := by
        rw [sllnGainConst_apply]; dsimp only [α, Kq, Ky, My, MR]; ring

/-- Lemma 4.6: `O(N⁻¹)` mean-square convergence of `empGainInf` to `meanFieldGainMeas` on
`B(0, R)`. -/
theorem lemma_slln_empGain_on_ball [NeZero N]
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {μ : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure μ]
    {ε R c₀ M_h M_φ : ℝ}
    (hε : 0 < ε) (hR : 0 ≤ R) (hc₀_pos : 0 < c₀)
    (hc₀ : c₀ ≤ (μ (Metric.closedBall 0 R)).toReal)
    {Xbar : Fin N → Ω → EuclideanSpace ℝ (Fin d)}
    (hXbar_meas : ∀ m, Measurable (Xbar m))
    (hXbar_indep : iIndepFun Xbar P)
    (hXbar_law : ∀ m, P.map (Xbar m) = μ)
    {h φ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hM_h : 0 ≤ M_h) (hh_meas : Measurable h) (hh_bound : ∀ x, |h x| ≤ M_h)
    (hM_φ : 0 ≤ M_φ) (hφ_meas : Measurable φ) (hφ_bound : ∀ x, |φ x| ≤ M_φ)
    (hfp : IsMeanFieldFixedPointMeas ε μ h φ) :
    ∫ ω, (if ∀ m : Fin N, ‖Xbar m ω‖ ≤ R then
        (N : ℝ)⁻¹ * ∑ i : Fin N,
          ‖empGainInf ε (fun m ↦ Xbar m ω) h i -
            meanFieldGainMeas ε μ h φ (Xbar i ω)‖ ^ 2
      else 0) ∂P ≤ sllnGainConst ε R c₀ M_h M_φ / (N : ℝ) := by
  classical
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne N))
  have hgain_int := integrable_empGain_sub_meanField_sq_on_ball (P := P) hε hR hc₀_pos hc₀
    hXbar_meas hM_h hh_meas hh_bound hM_φ hφ_meas hφ_bound
  have hper_i := lemma_slln_empGain_on_ball_particle hε hR hc₀_pos hc₀ hXbar_meas hXbar_indep
    hXbar_law hM_h hh_meas hh_bound hM_φ hφ_meas hφ_bound hfp
  have hrew : (fun ω ↦ if ∀ m : Fin N, ‖Xbar m ω‖ ≤ R then
        (N : ℝ)⁻¹ * ∑ i : Fin N,
          ‖empGainInf ε (fun m ↦ Xbar m ω) h i - meanFieldGainMeas ε μ h φ (Xbar i ω)‖ ^ 2
        else 0) =
      fun ω ↦ (N : ℝ)⁻¹ * ∑ i : Fin N,
        if ∀ m : Fin N, ‖Xbar m ω‖ ≤ R then
          ‖empGainInf ε (fun m ↦ Xbar m ω) h i - meanFieldGainMeas ε μ h φ (Xbar i ω)‖ ^ 2
        else 0 := by
    ext ω; split_ifs <;> simp
  rw [hrew, integral_const_mul, integral_finsetSum _ fun i _ ↦ hgain_int i]
  calc (N : ℝ)⁻¹ * ∑ i : Fin N, ∫ ω, (if ∀ m : Fin N, ‖Xbar m ω‖ ≤ R then
        ‖empGainInf ε (fun m ↦ Xbar m ω) h i - meanFieldGainMeas ε μ h φ (Xbar i ω)‖ ^ 2
        else 0) ∂P
      ≤ (N : ℝ)⁻¹ * ∑ _i : Fin N, (sllnGainConst ε R c₀ M_h M_φ / (N : ℝ)) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ hper_i i)
          (inv_nonneg.mpr hN_pos.le)
    _ = sllnGainConst ε R c₀ M_h M_φ / (N : ℝ) := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        field_simp [hN_pos.ne']

/-- Product-space (`P_Z.prod P_V`) Fubini corollary of Lemma 4.6 for common-noise conditional
propagation of chaos. -/
theorem lemma_slln_empGain_on_ball_prod [NeZero N]
    {Ω_Z Ω_V : Type*} [MeasurableSpace Ω_Z] [MeasurableSpace Ω_V]
    {P_Z : Measure Ω_Z} {P_V : Measure Ω_V} [IsProbabilityMeasure P_Z] [IsProbabilityMeasure P_V]
    {μ : Ω_Z → Measure (EuclideanSpace ℝ (Fin d))} [∀ ω_Z, IsProbabilityMeasure (μ ω_Z)]
    {ε R c₀ M_h M_φ : ℝ}
    (hε : 0 < ε) (hR : 0 ≤ R) (hc₀_pos : 0 < c₀)
    (hc₀ : ∀ ω_Z, c₀ ≤ (μ ω_Z (Metric.closedBall 0 R)).toReal)
    {Xbar : Fin N → Ω_Z × Ω_V → EuclideanSpace ℝ (Fin d)}
    (hXbar_meas : ∀ m, Measurable (Xbar m))
    (hXbar_indep : ∀ ω_Z, iIndepFun (fun m ω_V ↦ Xbar m (ω_Z, ω_V)) P_V)
    (hXbar_law : ∀ ω_Z m, P_V.map (fun ω_V ↦ Xbar m (ω_Z, ω_V)) = μ ω_Z)
    {h : EuclideanSpace ℝ (Fin d) → ℝ} {φ : Ω_Z → EuclideanSpace ℝ (Fin d) → ℝ}
    (hM_h : 0 ≤ M_h) (hh_meas : Measurable h) (hh_bound : ∀ x, |h x| ≤ M_h)
    (hM_φ : 0 ≤ M_φ) (hφ_meas : ∀ ω_Z, Measurable (φ ω_Z)) (hφ_bound : ∀ ω_Z x, |φ ω_Z x| ≤ M_φ)
    (hfp : ∀ ω_Z, IsMeanFieldFixedPointMeas ε (μ ω_Z) h (φ ω_Z))
    (hgain_meas : ∀ i : Fin N,
      Measurable (fun p : Ω_Z × Ω_V ↦ meanFieldGainMeas ε (μ p.1) h (φ p.1) (Xbar i p))) :
    ∫ p, (if ∀ m : Fin N, ‖Xbar m p‖ ≤ R then
        (N : ℝ)⁻¹ * ∑ i : Fin N,
          ‖empGainInf ε (fun m ↦ Xbar m p) h i -
            meanFieldGainMeas ε (μ p.1) h (φ p.1) (Xbar i p)‖ ^ 2
      else 0) ∂(P_Z.prod P_V) ≤ sllnGainConst ε R c₀ M_h M_φ / (N : ℝ) := by
  classical
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne N))
  set F : Ω_Z × Ω_V → ℝ := fun p ↦ if ∀ m : Fin N, ‖Xbar m p‖ ≤ R then
    (N : ℝ)⁻¹ * ∑ i : Fin N,
      ‖empGainInf ε (fun m ↦ Xbar m p) h i -
        meanFieldGainMeas ε (μ p.1) h (φ p.1) (Xbar i p)‖ ^ 2 else 0
  have hball_set : MeasurableSet {p : Ω_Z × Ω_V | ∀ m : Fin N, ‖Xbar m p‖ ≤ R} := by
    rw [show {p : Ω_Z × Ω_V | ∀ m : Fin N, ‖Xbar m p‖ ≤ R} =
        ⋂ m : Fin N, (fun p ↦ ‖Xbar m p‖) ⁻¹' Set.Iic R by ext p; simp]
    exact MeasurableSet.iInter fun m ↦ (hXbar_meas m).norm measurableSet_Iic
  have hF_meas : Measurable F :=
    Measurable.ite hball_set
      (measurable_const.mul (Finset.measurable_sum Finset.univ fun i _ ↦
        ((measurable_empGainInf_apply ε hXbar_meas hh_meas i).sub
          (hgain_meas i)).norm.pow_const 2))
      measurable_const
  set Cgain : ℝ := (R / ε) * cGammaBall ε R M_h +
    ((M_φ + ε * M_h) / ε) * transMeanNormBound ε R c₀
  have hF_int : Integrable F (P_Z.prod P_V) := by
    refine Integrable.of_bound hF_meas.aestronglyMeasurable (Cgain ^ 2)
      (Filter.Eventually.of_forall fun p ↦ ?_)
    have hF_nn : 0 ≤ F p := by
      dsimp only [F]; split_ifs
      · exact mul_nonneg (inv_nonneg.mpr hN_pos.le) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      · exact le_rfl
    rw [Real.norm_eq_abs, abs_of_nonneg hF_nn]
    dsimp only [F]; split_ifs with hX
    · calc (N : ℝ)⁻¹ * ∑ i : Fin N,
            ‖empGainInf ε (fun m ↦ Xbar m p) h i -
              meanFieldGainMeas ε (μ p.1) h (φ p.1) (Xbar i p)‖ ^ 2
          ≤ (N : ℝ)⁻¹ * ∑ _i : Fin N, Cgain ^ 2 := by
            refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ ?_)
              (inv_nonneg.mpr hN_pos.le)
            have h1 := norm_empGainInf_le_of_bound_on_ball hε hX hM_h hh_bound i
            have h2 := norm_meanFieldGainMeas_le_on_ball (μ p.1) hε hR hc₀_pos (hc₀ p.1) hM_h
              hh_meas hh_bound hM_φ (hφ_meas p.1) (hφ_bound p.1) (hX i)
            have h3 : ‖empGainInf ε (fun m ↦ Xbar m p) h i -
                meanFieldGainMeas ε (μ p.1) h (φ p.1) (Xbar i p)‖ ≤ Cgain :=
              (norm_sub_le _ _).trans (add_le_add h1 h2)
            nlinarith [norm_nonneg (empGainInf ε (fun m ↦ Xbar m p) h i -
              meanFieldGainMeas ε (μ p.1) h (φ p.1) (Xbar i p))]
        _ = Cgain ^ 2 := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            field_simp [hN_pos.ne']
    · positivity
  rw [integral_prod F hF_int]
  calc ∫ ω_Z, ∫ ω_V, F (ω_Z, ω_V) ∂P_V ∂P_Z
      ≤ ∫ _ω_Z, (sllnGainConst ε R c₀ M_h M_φ / (N : ℝ)) ∂P_Z := by
        refine integral_mono hF_int.integral_prod_left (integrable_const _) fun ω_Z ↦ ?_
        dsimp only [F]
        exact lemma_slln_empGain_on_ball hε hR hc₀_pos (hc₀ ω_Z)
          (fun m ↦ (hXbar_meas m).comp (measurable_const.prodMk measurable_id))
          (hXbar_indep ω_Z) (hXbar_law ω_Z) hM_h hh_meas hh_bound hM_φ (hφ_meas ω_Z)
          (hφ_bound ω_Z) (hfp ω_Z)
    _ = sllnGainConst ε R c₀ M_h M_φ / (N : ℝ) := by simp

/-- Product-space (`P_Z.prod P_V`) Fubini corollary of `lemma_slln_empMeanUnif`. -/
theorem lemma_slln_empMeanUnif_prod [NeZero N]
    {Ω_Z Ω_V : Type*} [MeasurableSpace Ω_Z] [MeasurableSpace Ω_V]
    {P_Z : Measure Ω_Z} {P_V : Measure Ω_V} [IsProbabilityMeasure P_Z] [IsProbabilityMeasure P_V]
    {μ : Ω_Z → Measure (EuclideanSpace ℝ (Fin d))} [∀ ω_Z, IsProbabilityMeasure (μ ω_Z)]
    {Xbar : Fin N → Ω_Z × Ω_V → EuclideanSpace ℝ (Fin d)}
    (hXbar_meas : ∀ m, Measurable (Xbar m))
    (hXbar_indep : ∀ ω_Z, iIndepFun (fun m ω_V ↦ Xbar m (ω_Z, ω_V)) P_V)
    (hXbar_law : ∀ ω_Z m, P_V.map (fun ω_V ↦ Xbar m (ω_Z, ω_V)) = μ ω_Z)
    {h : EuclideanSpace ℝ (Fin d) → ℝ} {M_h : ℝ}
    (hM_h : 0 ≤ M_h) (hh_meas : Measurable h) (hh_bound : ∀ x, |h x| ≤ M_h)
    (hmean_meas : Measurable (fun ω_Z ↦ ∫ y, h y ∂(μ ω_Z))) :
    ∫ p, (empMeanUnif (fun m ↦ Xbar m p) h - ∫ y, h y ∂(μ p.1)) ^ 2 ∂(P_Z.prod P_V) ≤
      M_h ^ 2 / (N : ℝ) := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne N))
  set F : Ω_Z × Ω_V → ℝ := fun p ↦ (empMeanUnif (fun m ↦ Xbar m p) h - ∫ y, h y ∂(μ p.1)) ^ 2
  have hF_meas : Measurable F :=
    ((measurable_empMeanUnif hXbar_meas hh_meas).sub (hmean_meas.comp measurable_fst)).pow_const 2
  have hF_int : Integrable F (P_Z.prod P_V) := by
    refine Integrable.of_bound hF_meas.aestronglyMeasurable ((2 * M_h) ^ 2)
      (Filter.Eventually.of_forall fun p ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    have h1 : |empMeanUnif (fun m ↦ Xbar m p) h| ≤ M_h := by
      rw [empMeanUnif_apply, abs_mul, abs_of_pos (inv_pos.mpr hN_pos)]
      calc (N : ℝ)⁻¹ * |∑ i : Fin N, h (Xbar i p)|
          ≤ (N : ℝ)⁻¹ * ∑ i : Fin N, |h (Xbar i p)| :=
            mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (inv_nonneg.mpr hN_pos.le)
        _ ≤ (N : ℝ)⁻¹ * ∑ _i : Fin N, M_h :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ hh_bound (Xbar i p))
              (inv_nonneg.mpr hN_pos.le)
        _ = M_h := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            field_simp [hN_pos.ne']
    have h2 : |∫ y, h y ∂(μ p.1)| ≤ M_h := by
      have hh_int : Integrable h (μ p.1) :=
        Integrable.of_bound hh_meas.aestronglyMeasurable M_h
          (Filter.Eventually.of_forall fun x ↦ by simpa [Real.norm_eq_abs] using hh_bound x)
      calc |∫ y, h y ∂(μ p.1)| ≤ ∫ y, |h y| ∂(μ p.1) := by
            simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm h
        _ ≤ ∫ _y, M_h ∂(μ p.1) := integral_mono hh_int.norm (integrable_const _) hh_bound
        _ = M_h := by simp
    have h3 : |empMeanUnif (fun m ↦ Xbar m p) h - ∫ y, h y ∂(μ p.1)| ≤ 2 * M_h :=
      (abs_sub _ _).trans (by linarith)
    dsimp only [F]
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) h3 2
  rw [integral_prod F hF_int]
  calc ∫ ω_Z, ∫ ω_V, F (ω_Z, ω_V) ∂P_V ∂P_Z
      ≤ ∫ _ω_Z, (M_h ^ 2 / (N : ℝ)) ∂P_Z := by
        refine integral_mono hF_int.integral_prod_left (integrable_const _) fun ω_Z ↦ ?_
        dsimp only [F]
        exact lemma_slln_empMeanUnif
          (fun m ↦ (hXbar_meas m).comp (measurable_const.prodMk measurable_id))
          (hXbar_indep ω_Z) (hXbar_law ω_Z) hM_h hh_meas hh_bound
    _ = M_h ^ 2 / (N : ℝ) := by simp

end LemmaSLLN

end
end
end Papers.arxiv_2109_02761
