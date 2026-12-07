module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Seyyed Ali Hashemi, Marco Mondelli, Arman
Fazeli, Alexander Vardy, John Cioffi, and Andrea Goldsmith, "Parallelism versus Latency in
Simplified Successive-Cancellation Decoding of Polar Codes", arXiv:2012.13378 (v1),
https://arxiv.org/abs/2012.13378v1. Original paper copyright (c) 2020 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md.
-/

public import Papers.arxiv_2012_13378.ChannelPolarization

import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.InformationTheory.KullbackLeibler.ChainRule

/-!
# Arıkan Capacity-Reliability Inequalities on Arbitrary Output Spaces

This module proves the Arıkan capacity-reliability bounds linking `symmetricCapacity W` and
`bhattacharyyaParam W` for binary-input Markov kernels `W : Kernel Bool Y` over arbitrary
measurable output alphabets `[MeasurableSpace Y]`, together with strict positivity of
`symmetricCapacity W` whenever `bhattacharyyaParam W < 1`.

## Main declarations

- `Papers.arxiv_2012_13378.symmetricCapacity_le_two_div_log_two_mul_one_sub`:
  $I(W) \le \frac{2}{\log 2} (1 - Z(W))$.
- `Papers.arxiv_2012_13378.one_sub_symmetricCapacity_le_two_div_log_two_mul`:
  $1 - I(W) \le \frac{2}{\log 2} Z(W)$.
- `Papers.arxiv_2012_13378.symmetricCapacity_pos_of_bhattacharyyaParam_lt_one`:
  strict positivity $I(W) > 0$ when $Z(W) < 1$.
- `Papers.arxiv_2012_13378.symmetricCapacity_lt_one_of_bhattacharyyaParam_pos`:
  strict non-unit capacity $I(W) < 1$ when $Z(W) > 0$.

## Source correspondence

In `main.tex`:
- Section II-A (`main.tex:145`): Arıkan's reliability-capacity bounds used in capacity
  convergence and non-degeneracy of BMS channels
  (`symmetricCapacity_le_two_div_log_two_mul_one_sub`,
  `one_sub_symmetricCapacity_le_two_div_log_two_mul`).

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2012_13378

open scoped BigOperators ENNReal NNReal
open Finset Set InformationTheory MeasureTheory ProbabilityTheory

section ReliabilityBounds

variable {Y : Type*} [MeasurableSpace Y]

private lemma klFun_two_add_eq_div {a b : ℝ} (hab : a + b = 1) :
    (1 / 4 : ℝ) * (klFun (2 * a) + klFun (2 * b)) =
      (1 / 2 : ℝ) * (a * Real.log (a / ((a + b) / 2)) +
        b * Real.log (b / ((a + b) / 2))) := by
  simp only [klFun_apply, hab]
  have h2a : a / ((1 : ℝ) / 2) = 2 * a := by ring
  have h2b : b / ((1 : ℝ) / 2) = 2 * b := by ring
  rw [h2a, h2b]
  linarith

private lemma negMulLog_le_self_bound {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    0 ≤ Real.negMulLog r ∧ Real.negMulLog r ≤ 1 := by
  refine ⟨Real.negMulLog_nonneg hr0 hr1, ?_⟩
  rcases eq_or_lt_of_le hr0 with rfl | hr_pos
  · simp
  · rw [Real.negMulLog, neg_mul]
    have h := Real.log_le_sub_one_of_pos (inv_pos.mpr hr_pos)
    rw [Real.log_inv] at h
    have hmul := mul_le_mul_of_nonneg_left h hr0
    rw [mul_sub, mul_one, mul_inv_cancel₀ hr_pos.ne'] at hmul
    linarith

private lemma toReal_klDiv_withDensity_withDensity {α : Type*} [MeasurableSpace α]
    {ξ : Measure α} [IsFiniteMeasure ξ] {f g : α → ℝ≥0∞}
    (hf : Measurable f) (hg : Measurable g)
    {c : ℝ≥0} (hc1 : 1 ≤ c) (hle : ∀ᵐ x ∂ξ, f x ≤ (c : ℝ≥0∞) * g x)
    (hf_lt : ∀ᵐ x ∂ξ, f x < ∞) (hg_lt : ∀ᵐ x ∂ξ, g x < ∞)
    [IsProbabilityMeasure (ξ.withDensity f)] [IsProbabilityMeasure (ξ.withDensity g)] :
    klDiv (ξ.withDensity f) (ξ.withDensity g) ≠ ∞ ∧
      (klDiv (ξ.withDensity f) (ξ.withDensity g)).toReal =
        ∫ x, (g x).toReal * klFun ((f x).toReal / (g x).toReal) ∂ξ := by
  set μ := ξ.withDensity f
  set ν := ξ.withDensity g
  have hle_meas : μ ≤ (c : ℝ≥0∞) • ν := by
    intro s
    rw [smul_apply, smul_eq_mul, withDensity_apply' f s, withDensity_apply' g s,
      ← lintegral_const_mul _ hg]
    exact setLIntegral_mono_ae (measurable_const.mul hg).aemeasurable (by
      filter_upwards [hle] with x hx _hxs
      exact hx)
  have h_ac : μ ≪ ν := ac_of_le_smul (c : ℝ≥0∞) hle_meas
  have hkl_ne_top : klDiv μ ν ≠ ∞ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top (klDiv_le_ofReal_log_of_le_smul hc1 hle_meas)
  refine ⟨hkl_ne_top, ?_⟩
  have hμ_eq : μ = ν.withDensity (fun x ↦ f x / g x) := by
    change ξ.withDensity f = (ξ.withDensity g).withDensity (f / g)
    rw [← withDensity_mul ξ hg (hf.div hg)]
    refine withDensity_congr_ae ?_
    filter_upwards [hle, hf_lt, hg_lt] with x hx_le _hx_f hx_g
    rcases eq_or_ne (g x) 0 with hg0 | hg_ne0
    · have hf0 : f x = 0 := le_antisymm (by simpa [hg0] using hx_le) (by positivity)
      simp [hg0, hf0]
    · exact (ENNReal.mul_div_cancel hg_ne0 hx_g.ne).symm
  have h_rn : μ.rnDeriv ν =ᵐ[ν] fun x ↦ f x / g x := by
    conv_lhs => rw [hμ_eq]
    exact Measure.rnDeriv_withDensity ν (hf.div hg)
  have h_kl : (klDiv μ ν).toReal = ∫ x, klFun ((f x).toReal / (g x).toReal) ∂ν := by
    rw [toReal_klDiv_eq_integral_klFun h_ac]
    refine integral_congr_ae ?_
    filter_upwards [h_rn] with x hx
    rw [hx, ENNReal.toReal_div]
  rw [h_kl, integral_withDensity_eq_integral_toReal_smul hg hg_lt]
  rfl

private lemma toReal_mutualInfo_uniform_eq (W : Kernel Bool Y) [IsMarkovKernel W] :
    let σ := W false + W true
    let p₀ : Y → ℝ := fun y ↦ ((W false).rnDeriv σ y).toReal
    let p₁ : Y → ℝ := fun y ↦ ((W true).rnDeriv σ y).toReal
    (mutualInfo (uniformBoolMeasure ⊗ₘ W)).toReal =
      ∫ y, (1 / 2 : ℝ) * (p₀ y * Real.log (p₀ y / ((p₀ y + p₁ y) / 2)) +
        p₁ y * Real.log (p₁ y / ((p₀ y + p₁ y) / 2))) ∂σ ∧
    (mutualInfo (uniformBoolMeasure ⊗ₘ W)).toReal =
      Real.log 2 - (1 / 2 : ℝ) * ∫ y, (Real.negMulLog (p₀ y) + Real.negMulLog (p₁ y)) ∂σ := by
  intro σ p₀ p₁
  have hbase := base_rnDeriv_ae W
  rcases hbase with ⟨⟨h0_ac, h1_ac⟩, hae_en, hae_re⟩
  set f₀ := (W false).rnDeriv σ
  set f₁ := (W true).rnDeriv σ
  have hf₀_meas : Measurable f₀ := Measure.measurable_rnDeriv _ _
  have hf₁_meas : Measurable f₁ := Measure.measurable_rnDeriv _ _
  have hw0 : W false = σ.withDensity f₀ := (Measure.withDensity_rnDeriv_eq _ _ h0_ac).symm
  have hw1 : W true = σ.withDensity f₁ := (Measure.withDensity_rnDeriv_eq _ _ h1_ac).symm
  have hν : W ∘ₘ uniformBoolMeasure = σ.withDensity (fun _ ↦ (2⁻¹ : ℝ≥0∞)) := uniform_bind_eq W
  have hle_two : ∀ (b : Bool), ∀ᵐ y ∂σ, (W b).rnDeriv σ y ≤ (2 : ℝ≥0) * (2⁻¹ : ℝ≥0∞) :=
    fun b ↦ by
      have h2 : (2 : ℝ≥0∞) * (2⁻¹ : ℝ≥0∞) = 1 :=
        ENNReal.mul_inv_cancel (by norm_num) (by norm_num)
      have hcoe : ((2 : ℝ≥0) : ℝ≥0∞) * (2⁻¹ : ℝ≥0∞) = 1 := by simpa using h2
      rw [hcoe]
      cases b
      · filter_upwards [hae_en] with y hy; exact hy.1
      · filter_upwards [hae_en] with y hy; exact hy.2.1
  have : IsProbabilityMeasure (σ.withDensity f₀) := by rw [← hw0]; infer_instance
  have : IsProbabilityMeasure (σ.withDensity f₁) := by rw [← hw1]; infer_instance
  have : IsProbabilityMeasure (σ.withDensity (fun _ ↦ (2⁻¹ : ℝ≥0∞))) := by
    rw [← hν]; infer_instance
  obtain ⟨hne0, hkl0⟩ := toReal_klDiv_withDensity_withDensity hf₀_meas measurable_const
    (by norm_num : (1 : ℝ≥0) ≤ 2) (hle_two false)
    (by filter_upwards [hae_en] with y hy; exact hy.2.2.2.1)
    (ae_of_all _ fun _ ↦ by norm_num)
  obtain ⟨hne1, hkl1⟩ := toReal_klDiv_withDensity_withDensity hf₁_meas measurable_const
    (by norm_num : (1 : ℝ≥0) ≤ 2) (hle_two true)
    (by filter_upwards [hae_en] with y hy; exact hy.2.2.2.2)
    (ae_of_all _ fun _ ↦ by norm_num)
  rw [← hw0, ← hν] at hne0 hkl0
  rw [← hw1, ← hν] at hne1 hkl1
  have hmi_eq : mutualInfo (uniformBoolMeasure ⊗ₘ W) =
      (2⁻¹ : ℝ≥0∞) * klDiv (W false) (W ∘ₘ uniformBoolMeasure) +
        (2⁻¹ : ℝ≥0∞) * klDiv (W true) (W ∘ₘ uniformBoolMeasure) := by
    rw [mutualInfo_def, Measure.fst_compProd, Measure.snd_compProd,
      ← Measure.compProd_const, TauCeti.klDiv_compProd_right, lintegral_fintype, Fintype.sum_bool]
    simp only [uniformBoolMeasure_singleton, Kernel.const_apply, mul_comm]
    exact add_comm _ _
  have htoReal : (mutualInfo (uniformBoolMeasure ⊗ₘ W)).toReal =
      (1 / 2 : ℝ) * (klDiv (W false) (W ∘ₘ uniformBoolMeasure)).toReal +
        (1 / 2 : ℝ) * (klDiv (W true) (W ∘ₘ uniformBoolMeasure)).toReal := by
    rw [hmi_eq, ENNReal.toReal_add (ENNReal.mul_ne_top (by simp) hne0)
      (ENNReal.mul_ne_top (by simp) hne1), ENNReal.toReal_mul, ENNReal.toReal_mul]
    norm_num
  have hint_kl0 : Integrable (fun y ↦ klFun (2 * p₀ y)) σ := by
    refine Integrable.of_mem_Icc 0 (2 * Real.log 2 + 1)
      (measurable_klFun.comp (measurable_const.mul hf₀_meas.ennreal_toReal)).aemeasurable ?_
    filter_upwards [hae_re] with y hy
    exact klFun_bound_on_Icc (by norm_num) (by linarith [hy.1.1]) (by linarith [hy.1.2])
  have hint_kl1 : Integrable (fun y ↦ klFun (2 * p₁ y)) σ := by
    refine Integrable.of_mem_Icc 0 (2 * Real.log 2 + 1)
      (measurable_klFun.comp (measurable_const.mul hf₁_meas.ennreal_toReal)).aemeasurable ?_
    filter_upwards [hae_re] with y hy
    exact klFun_bound_on_Icc (by norm_num) (by linarith [hy.2.1.1]) (by linarith [hy.2.1.2])
  have h_sum_eq : (mutualInfo (uniformBoolMeasure ⊗ₘ W)).toReal =
      ∫ y, (1 / 4 : ℝ) * (klFun (2 * p₀ y) + klFun (2 * p₁ y)) ∂σ := by
    rw [htoReal, hkl0, hkl1]
    simp only [ENNReal.toReal_inv, ENNReal.toReal_ofNat]
    have hc0 : (1 / 2 : ℝ) * ∫ y, (2 : ℝ)⁻¹ * klFun (p₀ y / (2 : ℝ)⁻¹) ∂σ =
        ∫ y, (1 / 4 : ℝ) * klFun (2 * p₀ y) ∂σ := by
      rw [← integral_const_mul]
      refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
      dsimp only
      rw [show p₀ y / (2 : ℝ)⁻¹ = 2 * p₀ y by ring]
      ring
    have hc1 : (1 / 2 : ℝ) * ∫ y, (2 : ℝ)⁻¹ * klFun (p₁ y / (2 : ℝ)⁻¹) ∂σ =
        ∫ y, (1 / 4 : ℝ) * klFun (2 * p₁ y) ∂σ := by
      rw [← integral_const_mul]
      refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
      dsimp only
      rw [show p₁ y / (2 : ℝ)⁻¹ = 2 * p₁ y by ring]
      ring
    rw [hc0, hc1, ← integral_add (hint_kl0.const_mul (1 / 4)) (hint_kl1.const_mul (1 / 4))]
    refine integral_congr_ae (ae_of_all _ fun y ↦ by ring)
  constructor
  · rw [h_sum_eq]
    refine integral_congr_ae ?_
    filter_upwards [hae_re] with y hy
    exact klFun_two_add_eq_div hy.2.2
  · rw [h_sum_eq]
    have hcongr : ∫ y, (1 / 4 : ℝ) * (klFun (2 * p₀ y) + klFun (2 * p₁ y)) ∂σ =
        ∫ y, ((1 / 2 : ℝ) * Real.log 2 -
          (1 / 2 : ℝ) * (Real.negMulLog (p₀ y) + Real.negMulLog (p₁ y))) ∂σ := by
      refine integral_congr_ae ?_
      filter_upwards [hae_re] with y hy
      rw [klFun_two_add hy.1.1 hy.2.1.1 hy.2.2]; ring
    have hneg0 : Integrable (fun y ↦ Real.negMulLog (p₀ y)) σ := by
      refine Integrable.of_mem_Icc 0 1
        (Real.continuous_negMulLog.measurable.comp hf₀_meas.ennreal_toReal).aemeasurable ?_
      filter_upwards [hae_re] with y hy
      exact negMulLog_le_self_bound hy.1.1 hy.1.2
    have hneg1 : Integrable (fun y ↦ Real.negMulLog (p₁ y)) σ := by
      refine Integrable.of_mem_Icc 0 1
        (Real.continuous_negMulLog.measurable.comp hf₁_meas.ennreal_toReal).aemeasurable ?_
      filter_upwards [hae_re] with y hy
      exact negMulLog_le_self_bound hy.2.1.1 hy.2.1.2
    have hsub_int : ∫ y, ((1 / 2 : ℝ) * Real.log 2 -
        (1 / 2 : ℝ) * (Real.negMulLog (p₀ y) + Real.negMulLog (p₁ y))) ∂σ =
        (∫ _y : Y, (1 / 2 : ℝ) * Real.log 2 ∂σ) -
          ∫ y, (1 / 2 : ℝ) * (Real.negMulLog (p₀ y) + Real.negMulLog (p₁ y)) ∂σ :=
      integral_sub (integrable_const _) ((hneg0.add hneg1).const_mul (1 / 2))
    rw [hcongr, hsub_int, integral_const, integral_const_mul]
    have hσ_univ : σ.real univ = 2 := by
      dsimp [σ]
      rw [measureReal_def, add_apply, measure_univ, measure_univ]
      norm_num
    rw [hσ_univ, smul_eq_mul]
    ring

private lemma mul_log_div_add_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (1 / 2 : ℝ) * (a * Real.log (a / ((a + b) / 2)) + b * Real.log (b / ((a + b) / 2))) ≤
      a + b - 2 * Real.sqrt (a * b) := by
  rcases eq_or_lt_of_le (add_nonneg ha hb) with hab0 | hab_pos
  · simp [show a = 0 by linarith, show b = 0 by linarith]
  · set s := (a + b) / 2
    have hs_pos : 0 < s := by dsimp [s]; linarith
    have hlog_le : ∀ {x : ℝ}, 0 ≤ x → x * Real.log (x / s) ≤ x * (x / s - 1) := fun {x} hx ↦ by
      rcases eq_or_lt_of_le hx with rfl | hx_pos
      · simp
      · exact mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos hx_pos hs_pos)) hx
    have hstep1 : (1 / 2 : ℝ) * (a * Real.log (a / s) + b * Real.log (b / s)) ≤
        (a - b) ^ 2 / (2 * (a + b)) := by
      have h1 := add_le_add (hlog_le ha) (hlog_le hb)
      have hid : (1 / 2 : ℝ) * (a * (a / s - 1) + b * (b / s - 1)) =
          (a - b) ^ 2 / (2 * (a + b)) := by dsimp [s]; have := hab_pos.ne'; field_simp; ring
      linarith
    refine hstep1.trans ((div_le_iff₀ (by positivity)).mpr ?_)
    set u := Real.sqrt a; set v := Real.sqrt b
    have hu : u ^ 2 = a := Real.sq_sqrt ha
    have hv : v ^ 2 = b := Real.sq_sqrt hb
    have huv : Real.sqrt (a * b) = u * v := Real.sqrt_mul ha b
    rw [huv, ← hu, ← hv]
    nlinarith [sq_nonneg (u - v),
      show (u ^ 2 + v ^ 2 - 2 * (u * v)) * (2 * (u ^ 2 + v ^ 2)) - (u ^ 2 - v ^ 2) ^ 2 =
        (u - v) ^ 2 * (u - v) ^ 2 by ring]

private lemma base_mi_integrability (W : Kernel Bool Y) [IsMarkovKernel W] :
    let σ := W false + W true
    let p₀ : Y → ℝ := fun y ↦ ((W false).rnDeriv σ y).toReal
    let p₁ : Y → ℝ := fun y ↦ ((W true).rnDeriv σ y).toReal
    Integrable p₀ σ ∧ Integrable p₁ σ ∧
      Integrable (fun y ↦ Real.sqrt (p₀ y * p₁ y)) σ ∧
      Integrable (fun y ↦ (1 / 2 : ℝ) * (p₀ y * Real.log (p₀ y / ((p₀ y + p₁ y) / 2)) +
        p₁ y * Real.log (p₁ y / ((p₀ y + p₁ y) / 2)))) σ := by
  intro σ p₀ p₁
  have hae_re := (base_rnDeriv_ae W).2.2
  have hp₀_meas : Measurable p₀ := (Measure.measurable_rnDeriv _ _).ennreal_toReal
  have hp₁_meas : Measurable p₁ := (Measure.measurable_rnDeriv _ _).ennreal_toReal
  have hp₀_int : Integrable p₀ σ := Measure.integrable_toReal_rnDeriv
  have hp₁_int : Integrable p₁ σ := Measure.integrable_toReal_rnDeriv
  have hZ_int : Integrable (fun y ↦ Real.sqrt (p₀ y * p₁ y)) σ := by
    refine Integrable.of_mem_Icc 0 1 (hp₀_meas.mul hp₁_meas).sqrt.aemeasurable ?_
    filter_upwards [hae_re] with y hy
    refine ⟨Real.sqrt_nonneg _, Real.sqrt_le_one.mpr ?_⟩
    nlinarith [hy.1.1, hy.1.2, hy.2.1.1, hy.2.1.2]
  have hint_mi : Integrable (fun y ↦ (1 / 2 : ℝ) *
      (p₀ y * Real.log (p₀ y / ((p₀ y + p₁ y) / 2)) +
        p₁ y * Real.log (p₁ y / ((p₀ y + p₁ y) / 2)))) σ := by
    have hhalf_meas : Measurable (fun y ↦ (p₀ y + p₁ y) / 2) :=
      (hp₀_meas.add hp₁_meas).div_const 2
    have hmeas : Measurable (fun y ↦ (1 / 2 : ℝ) *
        (p₀ y * Real.log (p₀ y / ((p₀ y + p₁ y) / 2)) +
          p₁ y * Real.log (p₁ y / ((p₀ y + p₁ y) / 2)))) :=
      measurable_const.mul ((hp₀_meas.mul (hp₀_meas.div hhalf_meas).log).add
        (hp₁_meas.mul (hp₁_meas.div hhalf_meas).log))
    refine Integrable.of_mem_Icc 0 (Real.log 2) hmeas.aemeasurable ?_
    filter_upwards [hae_re] with y hy
    rw [← klFun_two_add_eq_div hy.2.2]
    refine ⟨mul_nonneg (by norm_num) (add_nonneg (klFun_nonneg (by linarith [hy.1.1]))
      (klFun_nonneg (by linarith [hy.2.1.1]))), ?_⟩
    rw [klFun_two_add hy.1.1 hy.2.1.1 hy.2.2]
    have hnn0 := Real.negMulLog_nonneg hy.1.1 hy.1.2
    have hnn1 := Real.negMulLog_nonneg hy.2.1.1 hy.2.1.2
    have hlog2 : 0 ≤ Real.log 2 := (Real.log_pos (by norm_num)).le
    linarith
  exact ⟨hp₀_int, hp₁_int, hZ_int, hint_mi⟩

/-- **Reliability-to-capacity upper bound near $Z(W) = 1$**:
$I(W) \le \frac{2}{\log 2} (1 - Z(W))$. -/
theorem symmetricCapacity_le_two_div_log_two_mul_one_sub (W : Kernel Bool Y) [IsMarkovKernel W] :
    symmetricCapacity W ≤ (2 / Real.log 2) * (1 - bhattacharyyaParam W) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rw [symmetricCapacity_def, div_le_iff₀ hlog2]
  have hbase := base_rnDeriv_ae W
  rcases hbase with ⟨⟨h0_ac, h1_ac⟩, _, hae_re⟩
  obtain ⟨hp₀_int, hp₁_int, hZ_int, hint_lhs⟩ := base_mi_integrability W
  set σ := W false + W true
  set p₀ : Y → ℝ := fun y ↦ ((W false).rnDeriv σ y).toReal
  set p₁ : Y → ℝ := fun y ↦ ((W true).rnDeriv σ y).toReal
  have hint_rhs : Integrable (fun y ↦ p₀ y + p₁ y - 2 * Real.sqrt (p₀ y * p₁ y)) σ :=
    (hp₀_int.add hp₁_int).sub (hZ_int.const_mul 2)
  have hmono : (mutualInfo (uniformBoolMeasure ⊗ₘ W)).toReal ≤
      ∫ y, (p₀ y + p₁ y - 2 * Real.sqrt (p₀ y * p₁ y)) ∂σ := by
    rw [(toReal_mutualInfo_uniform_eq W).1]
    refine integral_mono_ae hint_lhs hint_rhs ?_
    filter_upwards [hae_re] with y hy
    exact mul_log_div_add_le hy.1.1 hy.2.1.1
  have hrhs_eq : ∫ y, (p₀ y + p₁ y - 2 * Real.sqrt (p₀ y * p₁ y)) ∂σ =
      2 * (1 - bhattacharyyaParam W) := by
    have hsub_eq : ∫ y, (p₀ y + p₁ y - 2 * Real.sqrt (p₀ y * p₁ y)) ∂σ =
        (∫ y, (p₀ y + p₁ y) ∂σ) - ∫ y, 2 * Real.sqrt (p₀ y * p₁ y) ∂σ :=
      integral_sub (hp₀_int.add hp₁_int) (hZ_int.const_mul 2)
    have hadd_eq : ∫ y, (p₀ y + p₁ y) ∂σ = (∫ y, p₀ y ∂σ) + ∫ y, p₁ y ∂σ :=
      integral_add hp₀_int hp₁_int
    rw [hsub_eq, hadd_eq, integral_const_mul,
      integral_rnDeriv_toReal h0_ac, integral_rnDeriv_toReal h1_ac,
      measure_univ, measure_univ, ENNReal.toReal_one,
      ← bhattacharyyaParam_eq_integral_of_ac W h0_ac h1_ac]
    ring
  have hrhs_mul : (2 / Real.log 2) * (1 - bhattacharyyaParam W) * Real.log 2 =
      2 * (1 - bhattacharyyaParam W) := by
    have := hlog2.ne'; field_simp
  linarith [hmono, hrhs_eq, hrhs_mul]

private lemma half_mul_log_add_div_le_sqrt {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    (x / 2) * Real.log ((x + y) / x) ≤ Real.sqrt (x * y) := by
  set u := Real.sqrt ((x + y) / x)
  have hu_pos : 0 < u := Real.sqrt_pos.mpr (by positivity)
  have hu_sq : u ^ 2 = (x + y) / x := Real.sq_sqrt (by positivity)
  have hlog : Real.log ((x + y) / x) = 2 * Real.log u := by rw [← hu_sq, Real.log_pow]; norm_num
  have h1 : Real.log u ≤ u - 1 := Real.log_le_sub_one_of_pos hu_pos
  have hle : u ≤ 1 + Real.sqrt (y / x) := by
    rw [Real.sqrt_le_iff]; refine ⟨by positivity, ?_⟩
    have hsq : (Real.sqrt (y / x)) ^ 2 = y / x := Real.sq_sqrt (by positivity)
    have hdiv : (x + y) / x = 1 + y / x := by field_simp
    nlinarith [Real.sqrt_nonneg (y / x)]
  have h3 : x * Real.sqrt (y / x) = Real.sqrt (x * y) := by
    calc
      x * Real.sqrt (y / x) = Real.sqrt (x ^ 2) * Real.sqrt (y / x) := by rw [Real.sqrt_sq hx.le]
      _ = Real.sqrt (x ^ 2 * (y / x)) := (Real.sqrt_mul (sq_nonneg x) _).symm
      _ = Real.sqrt (x * y) := by congr 1; have := hx.ne'; field_simp
  nlinarith

private lemma log_two_gap_pointwise_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    ((a + b) / 2) * Real.log 2 -
      (1 / 2 : ℝ) * (a * Real.log (a / ((a + b) / 2)) + b * Real.log (b / ((a + b) / 2))) ≤
      2 * Real.sqrt (a * b) := by
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · rcases eq_or_lt_of_le hb with rfl | hb_pos
    · simp
    · have hdiv : b / ((0 + b) / 2) = 2 := by field_simp; ring
      rw [hdiv]; simp; linarith
  · rcases eq_or_lt_of_le hb with rfl | hb_pos
    · have hdiv : a / ((a + 0) / 2) = 2 := by field_simp; ring
      rw [hdiv]; simp; linarith
    · have hloga : Real.log 2 - Real.log (a / ((a + b) / 2)) = Real.log ((a + b) / a) := by
        rw [← Real.log_div two_pos.ne' (by positivity)]; congr 1; field_simp
      have hlogb : Real.log 2 - Real.log (b / ((a + b) / 2)) = Real.log ((b + a) / b) := by
        rw [← Real.log_div two_pos.ne' (by positivity)]; congr 1; field_simp; ring
      have hid : ((a + b) / 2) * Real.log 2 -
          (1 / 2 : ℝ) * (a * Real.log (a / ((a + b) / 2)) + b * Real.log (b / ((a + b) / 2))) =
          (a / 2) * (Real.log 2 - Real.log (a / ((a + b) / 2))) +
            (b / 2) * (Real.log 2 - Real.log (b / ((a + b) / 2))) := by ring
      rw [hid, hloga, hlogb]
      have h_ba := half_mul_log_add_div_le_sqrt hb_pos ha_pos
      rw [mul_comm b a] at h_ba
      linarith [half_mul_log_add_div_le_sqrt ha_pos hb_pos]

/-- **Reliability-to-capacity gap bound near $Z(W) = 0$**:
$1 - I(W) \le \frac{2}{\log 2} Z(W)$. -/
theorem one_sub_symmetricCapacity_le_two_div_log_two_mul (W : Kernel Bool Y) [IsMarkovKernel W] :
    1 - symmetricCapacity W ≤ (2 / Real.log 2) * bhattacharyyaParam W := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2_ne : Real.log 2 ≠ 0 := hlog2.ne'
  refine le_of_mul_le_mul_right ?_ hlog2
  have hbase := base_rnDeriv_ae W
  rcases hbase with ⟨⟨h0_ac, h1_ac⟩, _, hae_re⟩
  obtain ⟨hp₀_int, hp₁_int, hZ_int, hint_mi⟩ := base_mi_integrability W
  set σ := W false + W true
  set p₀ : Y → ℝ := fun y ↦ ((W false).rnDeriv σ y).toReal
  set p₁ : Y → ℝ := fun y ↦ ((W true).rnDeriv σ y).toReal
  have hint_top : Integrable (fun y ↦ ((p₀ y + p₁ y) / 2) * Real.log 2) σ :=
    (((hp₀_int.add hp₁_int).div_const 2).mul_const (Real.log 2))
  have hlhs : (1 - symmetricCapacity W) * Real.log 2 =
      ∫ y, (((p₀ y + p₁ y) / 2) * Real.log 2 -
        (1 / 2 : ℝ) * (p₀ y * Real.log (p₀ y / ((p₀ y + p₁ y) / 2)) +
          p₁ y * Real.log (p₁ y / ((p₀ y + p₁ y) / 2)))) ∂σ := by
    have hsub_eq : ∫ y, (((p₀ y + p₁ y) / 2) * Real.log 2 -
        (1 / 2 : ℝ) * (p₀ y * Real.log (p₀ y / ((p₀ y + p₁ y) / 2)) +
          p₁ y * Real.log (p₁ y / ((p₀ y + p₁ y) / 2)))) ∂σ =
        (∫ y, ((p₀ y + p₁ y) / 2) * Real.log 2 ∂σ) -
          ∫ y, (1 / 2 : ℝ) * (p₀ y * Real.log (p₀ y / ((p₀ y + p₁ y) / 2)) +
            p₁ y * Real.log (p₁ y / ((p₀ y + p₁ y) / 2))) ∂σ :=
      integral_sub hint_top hint_mi
    have hadd_eq : ∫ y, (p₀ y + p₁ y) ∂σ = (∫ y, p₀ y ∂σ) + ∫ y, p₁ y ∂σ :=
      integral_add hp₀_int hp₁_int
    rw [hsub_eq, integral_mul_const, integral_div, hadd_eq,
      integral_rnDeriv_toReal h0_ac, integral_rnDeriv_toReal h1_ac,
      measure_univ, measure_univ, ENNReal.toReal_one, ← (toReal_mutualInfo_uniform_eq W).1,
      symmetricCapacity_def]
    field_simp; ring
  have hmono : ∫ y, (((p₀ y + p₁ y) / 2) * Real.log 2 -
      (1 / 2 : ℝ) * (p₀ y * Real.log (p₀ y / ((p₀ y + p₁ y) / 2)) +
        p₁ y * Real.log (p₁ y / ((p₀ y + p₁ y) / 2)))) ∂σ ≤
      ∫ y, 2 * Real.sqrt (p₀ y * p₁ y) ∂σ := by
    refine integral_mono_ae (hint_top.sub hint_mi) (hZ_int.const_mul 2) ?_
    filter_upwards [hae_re] with y hy
    exact log_two_gap_pointwise_le hy.1.1 hy.2.1.1
  have hrhs : (2 / Real.log 2) * bhattacharyyaParam W * Real.log 2 =
      ∫ y, 2 * Real.sqrt (p₀ y * p₁ y) ∂σ := by
    rw [integral_const_mul, ← bhattacharyyaParam_eq_integral_of_ac W h0_ac h1_ac]
    field_simp
  linarith

/-- Any binary-input Markov channel with `bhattacharyyaParam W < 1` has strictly positive
symmetric capacity `0 < symmetricCapacity W`. -/
theorem symmetricCapacity_pos_of_bhattacharyyaParam_lt_one {W : Kernel Bool Y}
    [IsMarkovKernel W] (hZ : bhattacharyyaParam W < 1) :
    0 < symmetricCapacity W := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rw [symmetricCapacity_def, div_pos_iff_of_pos_right hlog2]
  have hne0 : mutualInfo (uniformBoolMeasure ⊗ₘ W) ≠ 0 := by
    intro hzero
    rw [mutualInfo_eq_zero_iff, Measure.fst_compProd, Measure.snd_compProd] at hzero
    have hW_eq_pt : ∀ b : Bool, ∀ s : Set Y, MeasurableSet s →
        W b s = (W ∘ₘ uniformBoolMeasure) s := fun b s hs ↦ by
      have hb : (uniformBoolMeasure ⊗ₘ W) ({b} ×ˢ s) =
          (uniformBoolMeasure.prod (W ∘ₘ uniformBoolMeasure)) ({b} ×ˢ s) := by
        rw [hzero]
      rw [Measure.compProd_apply ((measurableSet_singleton b).prod hs), Measure.prod_prod,
        uniformBoolMeasure_singleton, lintegral_fintype, Fintype.sum_bool,
        uniformBoolMeasure_singleton, uniformBoolMeasure_singleton] at hb
      cases b
      · have hp1 : Prod.mk true ⁻¹' ({false} ×ˢ s) = ∅ := by ext y; simp
        have hp0 : Prod.mk false ⁻¹' ({false} ×ˢ s) = s := by ext y; simp
        rw [hp1, hp0, measure_empty, zero_mul, zero_add, mul_comm] at hb
        simpa [← mul_assoc, ENNReal.mul_inv_cancel (by norm_num : (2 : ℝ≥0∞) ≠ 0)
          (by norm_num : (2 : ℝ≥0∞) ≠ ∞)] using congrArg ((2 : ℝ≥0∞) * ·) hb
      · have hp1 : Prod.mk true ⁻¹' ({true} ×ˢ s) = s := by ext y; simp
        have hp0 : Prod.mk false ⁻¹' ({true} ×ˢ s) = ∅ := by ext y; simp
        rw [hp1, hp0, measure_empty, zero_mul, add_zero, mul_comm] at hb
        simpa [← mul_assoc, ENNReal.mul_inv_cancel (by norm_num : (2 : ℝ≥0∞) ≠ 0)
          (by norm_num : (2 : ℝ≥0∞) ≠ ∞)] using congrArg ((2 : ℝ≥0∞) * ·) hb
    have hW_eq : W false = W true :=
      Measure.ext fun s hs ↦ (hW_eq_pt false s hs).trans (hW_eq_pt true s hs).symm
    have hZ1 : bhattacharyyaParam W = 1 := by
      rw [bhattacharyyaParam_def, hW_eq, hellingerAffinity_self, measureReal_def,
        measure_univ, ENNReal.toReal_one]
    linarith
  have hlt_top : mutualInfo (uniformBoolMeasure ⊗ₘ W) ≠ ∞ := by
    have hle : uniformBoolMeasure ⊗ₘ W ≤
        ((2 : ℝ≥0) : ℝ≥0∞) • uniformBoolMeasure.prod (W ∘ₘ uniformBoolMeasure) := by
      refine Measure.le_iff.mpr fun s hs ↦ ?_
      rw [Measure.compProd_apply hs, smul_apply, smul_eq_mul, Measure.prod_apply hs,
        lintegral_fintype, lintegral_fintype, Fintype.sum_bool, Fintype.sum_bool,
        uniformBoolMeasure_singleton, uniformBoolMeasure_singleton]
      have hhalf : ∀ b : Bool, ∀ t : Set Y,
          W b t * 2⁻¹ ≤ (W ∘ₘ uniformBoolMeasure) t := fun b t ↦ by
        rw [bind_bool_eq, uniformBoolMeasure_singleton, uniformBoolMeasure_singleton,
          add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul, mul_comm (W b t) 2⁻¹]
        cases b
        · exact le_self_add
        · exact le_add_self
      have h2_id : ∀ a b : ℝ≥0∞, ((2 : ℝ≥0) : ℝ≥0∞) * (a * 2⁻¹ + b * 2⁻¹) = a + b := fun a b ↦ by
        rw [ENNReal.coe_ofNat, mul_add, mul_comm a 2⁻¹, mul_comm b 2⁻¹, ← mul_assoc, ← mul_assoc,
          ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_mul, one_mul]
      rw [h2_id]
      exact add_le_add (hhalf true _) (hhalf false _)
    rw [mutualInfo_def, Measure.fst_compProd, Measure.snd_compProd]
    exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top
      (klDiv_le_ofReal_log_of_le_smul (by norm_num : (1 : ℝ≥0) ≤ 2) hle)
  exact ENNReal.toReal_pos hne0 hlt_top

/-- **Capacity ceiling in terms of $Z(W)^2$**:
$I(W) \le 1 - \frac{Z(W)^2}{2 \log 2}$. -/
theorem symmetricCapacity_le_one_sub_sq_div (W : Kernel Bool Y) [IsMarkovKernel W] :
    symmetricCapacity W ≤ 1 - bhattacharyyaParam W ^ 2 / (2 * Real.log 2) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2_ne : Real.log 2 ≠ 0 := hlog2.ne'
  have hbase := base_rnDeriv_ae W
  rcases hbase with ⟨⟨h0_ac, h1_ac⟩, _, hae_re⟩
  obtain ⟨_hp₀_int, _hp₁_int, hZ_int, _hint_mi⟩ := base_mi_integrability W
  set σ := W false + W true
  set p₀ : Y → ℝ := fun y ↦ ((W false).rnDeriv σ y).toReal
  set p₁ : Y → ℝ := fun y ↦ ((W true).rnDeriv σ y).toReal
  set Z := bhattacharyyaParam W
  have hp₀_meas : Measurable p₀ := (Measure.measurable_rnDeriv _ _).ennreal_toReal
  have hp₁_meas : Measurable p₁ := (Measure.measurable_rnDeriv _ _).ennreal_toReal
  have hneg0 : Integrable (fun y ↦ Real.negMulLog (p₀ y)) σ := by
    refine Integrable.of_mem_Icc 0 1
      (Real.continuous_negMulLog.measurable.comp hp₀_meas).aemeasurable ?_
    filter_upwards [hae_re] with y hy
    exact negMulLog_le_self_bound hy.1.1 hy.1.2
  have hneg1 : Integrable (fun y ↦ Real.negMulLog (p₁ y)) σ := by
    refine Integrable.of_mem_Icc 0 1
      (Real.continuous_negMulLog.measurable.comp hp₁_meas).aemeasurable ?_
    filter_upwards [hae_re] with y hy
    exact negMulLog_le_self_bound hy.2.1.1 hy.2.1.2
  have hlin_int : Integrable (fun y ↦ 2 * Z * Real.sqrt (p₀ y * p₁ y) - Z ^ 2 / 2) σ :=
    (hZ_int.const_mul (2 * Z)).sub (integrable_const (Z ^ 2 / 2))
  have hpt : ∀ᵐ y ∂σ, 2 * Z * Real.sqrt (p₀ y * p₁ y) - Z ^ 2 / 2 ≤
      Real.negMulLog (p₀ y) + Real.negMulLog (p₁ y) := by
    filter_upwards [hae_re] with y ⟨⟨h00, _⟩, ⟨h10, _⟩, hsum⟩
    have hlog_ge : ∀ {x : ℝ}, 0 ≤ x → x * (1 - x) ≤ Real.negMulLog x := fun {x} hx ↦ by
      rcases eq_or_lt_of_le hx with rfl | hx_pos
      · simp
      · rw [Real.negMulLog, neg_mul]
        nlinarith [mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos hx_pos) hx]
    have hneg_ge : 2 * (p₀ y * p₁ y) ≤ Real.negMulLog (p₀ y) + Real.negMulLog (p₁ y) := by
      have hid : p₀ y * (1 - p₀ y) + p₁ y * (1 - p₁ y) = 2 * (p₀ y * p₁ y) := by
        calc p₀ y * (1 - p₀ y) + p₁ y * (1 - p₁ y)
            = p₀ y * (p₀ y + p₁ y - p₀ y) + p₁ y * (p₀ y + p₁ y - p₁ y) := by rw [hsum]
          _ = 2 * (p₀ y * p₁ y) := by ring
      linarith [hlog_ge h00, hlog_ge h10]
    have hcs_sq : 0 ≤ (2 * Real.sqrt (p₀ y * p₁ y) - Z) ^ 2 := sq_nonneg _
    have hsq : (Real.sqrt (p₀ y * p₁ y)) ^ 2 = p₀ y * p₁ y :=
      Real.sq_sqrt (mul_nonneg h00 h10)
    nlinarith
  have hmono := integral_mono_ae hlin_int (hneg0.add hneg1) hpt
  have hσ_univ : σ.real Set.univ = 2 := by
    dsimp [σ]
    rw [measureReal_def, add_apply, measure_univ, measure_univ]
    norm_num
  have hlhs_eq : ∫ y, (2 * Z * Real.sqrt (p₀ y * p₁ y) - Z ^ 2 / 2) ∂σ = Z ^ 2 := by
    rw [integral_sub (hZ_int.const_mul (2 * Z)) (integrable_const (Z ^ 2 / 2)),
      integral_const_mul, integral_const, hσ_univ, smul_eq_mul,
      ← bhattacharyyaParam_eq_integral_of_ac W h0_ac h1_ac]
    change 2 * Z * Z - 2 * (Z ^ 2 / 2) = Z ^ 2
    ring
  have hmi := (toReal_mutualInfo_uniform_eq W).2
  rw [symmetricCapacity_def, hmi, sub_div, div_self hlog2_ne]
  have hint_ge : Z ^ 2 ≤ ∫ y, (Real.negMulLog (p₀ y) + Real.negMulLog (p₁ y)) ∂σ := by
    simpa [hlhs_eq] using hmono
  have hdiv : Z ^ 2 / (2 * Real.log 2) ≤
      (1 / 2 * ∫ y, (Real.negMulLog (p₀ y) + Real.negMulLog (p₁ y)) ∂σ) / Real.log 2 := by
    rw [div_le_div_iff₀ (mul_pos two_pos hlog2) hlog2]
    linarith [mul_le_mul_of_nonneg_right hint_ge hlog2.le]
  linarith

/-- Any binary-input Markov channel with `0 < bhattacharyyaParam W` has symmetric capacity
strictly less than `1`. -/
theorem symmetricCapacity_lt_one_of_bhattacharyyaParam_pos {W : Kernel Bool Y}
    [IsMarkovKernel W] (hZ : 0 < bhattacharyyaParam W) :
    symmetricCapacity W < 1 := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hpos : 0 < bhattacharyyaParam W ^ 2 / (2 * Real.log 2) := by positivity
  linarith [symmetricCapacity_le_one_sub_sq_div W]

end ReliabilityBounds

end Papers.arxiv_2012_13378

end
