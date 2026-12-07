module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lotte Weedage, Clara Stegehuis, Suzan
   Bayhan, "Impact of Multi-connectivity on Channel Capacity and Outage Probability in Wireless
   Networks", arXiv:2104.09823 (v1), https://arxiv.org/abs/2104.09823, DOI:
   https://doi.org/10.1109/TVT.2023.3242358. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2104_09823.SnrCutoffAsymptotics

import PaperLib.Analysis.SpecialFunctions.IncompleteGammaTail
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import TauCeti.Probability.Density

/-!
# Inverse-SNR Expectation and Concave Jensen Bound for `I₂`

This module formalizes the inverse-SNR moment `E[SNR_j⁻¹]` and the `I₂` estimate of Appendix A-A
of Weedage, Stegehuis, and Bayhan, *Impact of Multi-connectivity on Channel Capacity and Outage
Probability in Wireless Networks* (`arXiv:2104.09823v1`), together with the concrete standing-regime
counterexample to the convexity reversal printed in `\label{eq:I2_approx}`.

## Main declarations

* `invSnrMomentFactor`, `invSnrMomentFactor_pos`, `integrable_inv_linkSNR`, `integral_inv_linkSNR`:
  closed form for the inverse-SNR expectation `E[SNR_j⁻¹]`.
* `snrIntegralI2_le_log_one_add_expectation`, `snrIntegralI2_le_expectation_inv_linkSNR`,
  `snrIntegralI2_gt_paper_bound_counterexample`: repaired concave-Jensen bound on `I₂` and
  concrete standing-parameter counterexample to `\label{eq:I2_approx}`.

## Source correspondence

* `7.appendix.tex`: Section A (`\label{eq:I2_approx}`, line 150).

## Formalization Notes

* Statement discrepancy in `7.appendix.tex`, line 150 (`\label{eq:I2_approx}`): the intermediate
  inequality `I₂ ≤ ln(1 + 1 / E[SNR_j])` reverses convexity of `x ↦ ln(1 + 1 / x)` and fails
  under standing high-SNR parameters (`rate * π = 1 / 16 < 1`, `α = 4`, `j = 1`, `c = 4096`,
  `ϕ = 4 > 1`); the true Jensen bound replaces `1 / E[SNR_j]` by `E[SNR_j⁻¹]`, formalized in
  `snrIntegralI2_le_log_one_add_expectation` and `snrIntegralI2_gt_paper_bound_counterexample`.
-/

public section

noncomputable section

namespace Papers.arxiv_2104_09823

open Asymptotics Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Topology

/-! ### Inverse-SNR Moment `E[SNR_j⁻¹]` and Concave Jensen Bound for `I₂` -/

/-- Exact `c`-independent prefactor in `E[SNR_j⁻¹] = c⁻¹ * invSnrMomentFactor lbs α j`. -/
def invSnrMomentFactor (lbs α : ℝ) (j : ℕ) : ℝ :=
  1 - Real.upperIncompleteGamma (j : ℝ) (lbs * Real.pi) / Real.Gamma (j : ℝ) +
    (lbs * Real.pi) ^ (-α / 2) *
      Real.upperIncompleteGamma ((j : ℝ) + α / 2) (lbs * Real.pi) / Real.Gamma (j : ℝ)

lemma invSnrMomentFactor_def :
    invSnrMomentFactor = fun lbs α (j : ℕ) ↦
      1 - Real.upperIncompleteGamma (j : ℝ) (lbs * Real.pi) / Real.Gamma (j : ℝ) +
        (lbs * Real.pi) ^ (-α / 2) *
          Real.upperIncompleteGamma ((j : ℝ) + α / 2) (lbs * Real.pi) / Real.Gamma (j : ℝ) := by rfl

@[simp, grind =]
lemma invSnrMomentFactor_apply (lbs α : ℝ) (j : ℕ) :
    invSnrMomentFactor lbs α j =
      1 - Real.upperIncompleteGamma (j : ℝ) (lbs * Real.pi) / Real.Gamma (j : ℝ) +
        (lbs * Real.pi) ^ (-α / 2) *
          Real.upperIncompleteGamma ((j : ℝ) + α / 2) (lbs * Real.pi) / Real.Gamma (j : ℝ) := by rfl

/-- Positivity of `invSnrMomentFactor lbs α j` whenever `0 < lbs` and `1 ≤ j`. -/
theorem invSnrMomentFactor_pos {lbs : ℝ} (hlbs : 0 < lbs) (α : ℝ) {j : ℕ} (hj : 1 ≤ j) :
    0 < invSnrMomentFactor lbs α j := by
  have hj_pos : 0 < (j : ℝ) := by exact_mod_cast hj
  have hlp : 0 < lbs * Real.pi := mul_pos hlbs Real.pi_pos
  have h1 := (one_sub_regularizedUpperGamma_nat_le hj hlp.le).1
  have h2 : 0 < (lbs * Real.pi) ^ (-α / 2) *
      Real.upperIncompleteGamma ((j : ℝ) + α / 2) (lbs * Real.pi) / Real.Gamma (j : ℝ) :=
    div_pos (mul_pos (Real.rpow_pos_of_pos hlp _)
      (Real.upperIncompleteGamma_pos_of_pos_right hlp)) (Real.Gamma_pos_of_pos hj_pos)
  rw [invSnrMomentFactor_apply]
  linarith

private lemma integrable_inv_linkSNR_mul_pdf {lbs c : ℝ} (hlbs : 0 < lbs) (hc : 0 < c)
    (α : ℝ) {j : ℕ} (hj : 1 ≤ j) :
    Integrable (fun r : ℝ ↦ (linkSNR c α r)⁻¹ * nearestDistPdf lbs j r) volume := by
  let rate : ℝ≥0 := Real.toNNReal lbs
  have hrate : 0 < rate := Real.toNNReal_pos.mpr hlbs
  have hcoe : (rate : ℝ) = lbs := Real.coe_toNNReal lbs hlbs.le
  have hPPP := isPoissonRandomMeasure_planarPoissonLaw rate
  have hmeasR : Measurable fun μ : Measure Plane2D ↦ kthNearestDist μ 0 j :=
    measurable_kthNearestDist 0 j
  have hmap := map_kthNearestDist_eq_withDensity hPPP hrate 0 hj
  dsimp only [id_eq] at hmap
  have hpdf_int : Integrable (nearestDistPdf lbs j) volume := by
    have h1 : Integrable (fun _ : ℝ ↦ (1 : ℝ))
        (volume.withDensity fun r ↦ ENNReal.ofReal (nearestDistPdf lbs j r)) := by
      have _ : IsProbabilityMeasure
          (volume.withDensity fun r ↦ ENNReal.ofReal (nearestDistPdf lbs j r)) := by
        rw [← hcoe, ← hmap]
        exact (Measure.isProbabilityMeasure_map_iff hmeasR.aemeasurable).mpr inferInstance
      exact integrable_const 1
    rw [MeasureTheory.integrable_withDensity_iff (measurable_nearestDistPdf lbs j).ennreal_ofReal
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)] at h1
    refine h1.congr (ae_of_all _ fun r ↦ ?_)
    dsimp only
    rw [one_mul, ENNReal.toReal_ofReal (nearestDistPdf_nonneg hlbs.le hj r)]
  have hIic : IntegrableOn (fun r : ℝ ↦ (linkSNR c α r)⁻¹ * nearestDistPdf lbs j r)
      (Iic 1) := by
    refine (hpdf_int.integrableOn.const_mul c⁻¹).mono' ?_ ?_
    · exact (((measurable_linkSNR c α).inv).mul
        (measurable_nearestDistPdf lbs j)).aestronglyMeasurable
    · filter_upwards [ae_restrict_mem measurableSet_Iic] with r (hr : r ≤ 1)
      have hpdf0 := nearestDistPdf_nonneg hlbs.le hj r
      have hpos := linkSNR_pos hc α r
      have hinv_le : (linkSNR c α r)⁻¹ ≤ c⁻¹ := by
        by_cases hr1 : r < 1
        · rw [linkSNR_of_lt_one c α hr1]
        · have heq1 : r = 1 := le_antisymm hr (not_lt.mp hr1)
          rw [heq1, linkSNR_of_one_le c α le_rfl, Real.one_rpow, mul_one]
      rw [Real.norm_of_nonneg (mul_nonneg (inv_nonneg.mpr hpos.le) hpdf0)]
      exact mul_le_mul_of_nonneg_right hinv_le hpdf0
  have hlp : 0 < lbs * Real.pi := mul_pos hlbs Real.pi_pos
  have hj_pos : 0 < (j : ℝ) := by exact_mod_cast hj
  let A : ℝ := (lbs * Real.pi) ^ (-(1 / 2 : ℝ))
  have hA : 0 < A := Real.rpow_pos_of_pos hlp _
  have hB : (0 : ℝ) < 1 / 2 := by norm_num
  have htail : IntegrableOn (fun t : ℝ ↦ t ^ (α + 2 * (j : ℝ) - 1) *
      Real.exp (-((t / A) ^ (1 / (1 / 2 : ℝ))))) (Ioi 1) :=
    Real.integrableOn_rpow_mul_exp_neg_div_rpow_Ioi (α + 2 * (j : ℝ) - 1) hA hB zero_lt_one
  have htail_mul : IntegrableOn
      (fun t : ℝ ↦ c⁻¹ * (2 * (lbs * Real.pi) ^ j / Real.Gamma (j : ℝ)) *
        (t ^ (α + 2 * (j : ℝ) - 1) * Real.exp (-((t / A) ^ (1 / (1 / 2 : ℝ)))))) (Ioi 1) :=
    htail.const_mul _
  have hIoi : IntegrableOn (fun r : ℝ ↦ (linkSNR c α r)⁻¹ * nearestDistPdf lbs j r)
      (Ioi 1) := by
    refine htail_mul.congr_fun (fun r (hr : 1 < r) ↦ ?_) measurableSet_Ioi
    have hr0 : 0 < r := zero_lt_one.trans hr
    rw [linkSNR_of_one_le c α hr.le, nearestDistPdf_of_pos lbs j hr0]
    have hpow_div : (r / A) ^ (1 / (1 / 2 : ℝ)) = lbs * Real.pi * r ^ 2 := by
      rw [show (1 : ℝ) / (1 / 2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, div_pow]
      dsimp only [A]
      rw [← Real.rpow_natCast ((lbs * Real.pi) ^ (-(1 / 2 : ℝ))) 2, ← Real.rpow_mul hlp.le,
        show (-(1 / 2 : ℝ)) * (2 : ℕ) = -1 by norm_num, Real.rpow_neg_one, div_inv_eq_mul]
      ring
    have hr_pow : r ^ α * r ^ (2 * j) / r = r ^ (α + 2 * (j : ℝ) - 1) := by
      rw [← Real.rpow_natCast r (2 * j), ← Real.rpow_add hr0, Real.rpow_sub_one hr0.ne']
      congr 2; push_cast; ring
    have hgam_ne : Real.Gamma (j : ℝ) ≠ 0 := (Real.Gamma_pos_of_pos hj_pos).ne'
    have hpow_j : (lbs * Real.pi * r ^ 2) ^ j = (lbs * Real.pi) ^ j * r ^ (2 * j) := by
      rw [mul_pow, ← pow_mul, mul_comm 2 j]
    dsimp only
    rw [hpow_div, mul_inv, Real.rpow_neg hr0.le, inv_inv, hpow_j, ← hr_pow]
    field_simp [hgam_ne, hr0.ne']
  rw [← integrableOn_univ, ← Iic_union_Ioi (a := (1 : ℝ))]
  exact hIic.union hIoi

/-- Integrability of `ω ↦ (linkSNR c α (kthNearestDist (N ω) u₀ j))⁻¹` under a homogeneous
planar PPP with `0 < rate`, `0 < c`, `0 < α`, and `1 ≤ j`. -/
theorem integrable_inv_linkSNR {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {N : Ω → Measure (EuclideanSpace ℝ (Fin 2))} {rate : ℝ≥0}
    (hPPP : TauCeti.Probability.IsPoissonRandomMeasure P N ((rate : ℝ≥0∞) • volume))
    (hrate : 0 < rate) (u₀ : EuclideanSpace ℝ (Fin 2)) {c : ℝ} (hc : 0 < c) (α : ℝ)
    {j : ℕ} (hj : 1 ≤ j) :
    Integrable (fun ω ↦ (linkSNR c α (kthNearestDist (N ω) u₀ j))⁻¹) P := by
  have hrate_pos : 0 < (rate : ℝ) := by exact_mod_cast hrate
  have hmeasR : Measurable fun ω ↦ kthNearestDist (N ω) u₀ j :=
    (measurable_kthNearestDist u₀ j).comp hPPP.measurable
  have hwd : Integrable (fun r : ℝ ↦ (linkSNR c α r)⁻¹)
      (volume.withDensity fun r ↦ ENNReal.ofReal (nearestDistPdf (rate : ℝ) j r)) := by
    rw [TauCeti.Probability.integrable_withDensity_ofReal_iff
      (measurable_nearestDistPdf _ _).aemeasurable
      (ae_of_all _ fun r ↦ nearestDistPdf_nonneg hrate_pos.le hj r)]
    exact (integrable_inv_linkSNR_mul_pdf hrate_pos hc α hj).congr
      (ae_of_all _ fun r ↦ by dsimp only; rw [smul_eq_mul, mul_comm])
  rw [← map_kthNearestDist_eq_withDensity hPPP hrate u₀ hj] at hwd
  exact (integrable_map_measure ((measurable_linkSNR c α).inv).aestronglyMeasurable
    hmeasR.aemeasurable).mp hwd

/-- Exact closed form `E[SNR_j⁻¹] = c⁻¹ * invSnrMomentFactor (rate : ℝ) α j` under a homogeneous
planar PPP (`0 < rate`, `0 < c`, `0 < α`, `1 ≤ j`). -/
theorem integral_inv_linkSNR {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {N : Ω → Measure (EuclideanSpace ℝ (Fin 2))} {rate : ℝ≥0}
    (hPPP : TauCeti.Probability.IsPoissonRandomMeasure P N ((rate : ℝ≥0∞) • volume))
    (hrate : 0 < rate) (u₀ : EuclideanSpace ℝ (Fin 2)) {c α : ℝ} (hc : 0 < c) (hα : 0 < α)
    {j : ℕ} (hj : 1 ≤ j) :
    (∫ ω, (linkSNR c α (kthNearestDist (N ω) u₀ j))⁻¹ ∂P) =
      c⁻¹ * invSnrMomentFactor (rate : ℝ) α j := by
  let _ : IsProbabilityMeasure P := hPPP.isProbabilityMeasure
  have hrate_pos : 0 < (rate : ℝ) := by exact_mod_cast hrate
  have hj_pos : 0 < (j : ℝ) := by exact_mod_cast hj
  have hlp : 0 < (rate : ℝ) * Real.pi := mul_pos hrate_pos Real.pi_pos
  have hmeasR : Measurable fun ω ↦ kthNearestDist (N ω) u₀ j :=
    (measurable_kthNearestDist u₀ j).comp hPPP.measurable
  rw [← integral_map (f := fun r ↦ (linkSNR c α r)⁻¹) hmeasR.aemeasurable
      ((measurable_linkSNR c α).inv).aestronglyMeasurable,
    map_kthNearestDist_eq_withDensity hPPP hrate u₀ hj,
    TauCeti.Probability.integral_withDensity_ofReal
      (measurable_nearestDistPdf _ _).aemeasurable
      (ae_of_all _ fun r ↦ nearestDistPdf_nonneg hrate_pos.le hj r)]
  have hint : Integrable (fun r : ℝ ↦ (linkSNR c α r)⁻¹ * nearestDistPdf (rate : ℝ) j r)
      volume := integrable_inv_linkSNR_mul_pdf hrate_pos hc α hj
  have hcongr : (∫ r, nearestDistPdf (rate : ℝ) j r • (linkSNR c α r)⁻¹) =
      ∫ r in Ioi (0 : ℝ), (linkSNR c α r)⁻¹ * nearestDistPdf (rate : ℝ) j r := by
    have hsmul : (fun r ↦ nearestDistPdf (rate : ℝ) j r • (linkSNR c α r)⁻¹) =
        fun r ↦ (linkSNR c α r)⁻¹ * nearestDistPdf (rate : ℝ) j r := by
      ext r; rw [smul_eq_mul, mul_comm]
    rw [hsmul]
    symm
    refine setIntegral_eq_integral_of_forall_compl_eq_zero fun r hr ↦ ?_
    rw [nearestDistPdf_of_nonpos _ _ (not_lt.mp hr), mul_zero]
  rw [hcongr, ← Ioc_union_Ioi_eq_Ioi (zero_le_one : (0 : ℝ) ≤ 1),
    setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
      hint.integrableOn hint.integrableOn]
  have hpart1 : (∫ r in Ioc (0 : ℝ) 1, (linkSNR c α r)⁻¹ * nearestDistPdf (rate : ℝ) j r) =
      c⁻¹ *
        (1 - Real.upperIncompleteGamma (j : ℝ) ((rate : ℝ) * Real.pi) / Real.Gamma (j : ℝ)) := by
    have hcongr1 : EqOn (fun r ↦ (linkSNR c α r)⁻¹ * nearestDistPdf (rate : ℝ) j r)
        (fun r ↦ c⁻¹ * nearestDistPdf (rate : ℝ) j r) (Ioc 0 1) := by
      intro r hr
      dsimp only
      rcases lt_or_eq_of_le hr.2 with hlt | rfl
      · rw [linkSNR_of_lt_one c α hlt]
      · rw [linkSNR_of_one_le c α le_rfl, Real.one_rpow, mul_one]
    rw [setIntegral_congr_fun measurableSet_Ioc hcongr1, integral_const_mul]
    have hIoc01 : ∫ r in Ioc (0 : ℝ) 1, nearestDistPdf (rate : ℝ) j r =
        1 - Real.upperIncompleteGamma (j : ℝ) ((rate : ℝ) * Real.pi) / Real.Gamma (j : ℝ) := by
      have hmap_prob : (P.map (fun ω ↦ kthNearestDist (N ω) u₀ j)).real (Ioc 0 1) =
          ∫ r in Ioc (0 : ℝ) 1, nearestDistPdf (rate : ℝ) j r := by
        rw [map_kthNearestDist_eq_withDensity hPPP hrate u₀ hj, measureReal_def,
          withDensity_apply _ measurableSet_Ioc]
        have hpdf_Ioc : IntegrableOn (nearestDistPdf (rate : ℝ) j) (Ioc 0 1) := by
          have hc_int :
              IntegrableOn (fun r ↦ c * ((linkSNR c α r)⁻¹ * nearestDistPdf (rate : ℝ) j r))
                (Ioc 0 1) := hint.integrableOn.const_mul c
          refine hc_int.congr_fun (fun r hr ↦ ?_) measurableSet_Ioc
          have hEq := hcongr1 hr
          dsimp only at hEq ⊢
          rw [hEq]; field_simp [hc.ne']
        rw [← ofReal_integral_eq_lintegral_ofReal hpdf_Ioc
          (ae_of_all _ fun r ↦ nearestDistPdf_nonneg hrate_pos.le hj r),
          ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_Ioc fun r _ ↦
            nearestDistPdf_nonneg hrate_pos.le hj r)]
      rw [← hmap_prob, map_measureReal_apply hmeasR measurableSet_Ioc]
      have hset : ((fun ω ↦ kthNearestDist (N ω) u₀ j) ⁻¹' Ioc 0 1) =
          {ω | kthNearestDist (N ω) u₀ j ≤ 1} \ {ω | kthNearestDist (N ω) u₀ j = 0} := by
        ext ω
        simp only [mem_preimage, mem_Ioc, Set.mem_sdiff, Set.mem_ofPred_eq]
        exact ⟨fun h ↦ ⟨h.2, h.1.ne'⟩,
          fun h ↦ ⟨lt_of_le_of_ne (kthNearestDist_nonneg _ _ _) (Ne.symm h.2), h.1⟩⟩
      have h0prob : P.real {ω | kthNearestDist (N ω) u₀ j = 0} = 0 :=
        kthNearestDist_prob_eq_zero hPPP hrate u₀ hj 0
      have hle_eq : P.real {ω | kthNearestDist (N ω) u₀ j ≤ 1} =
          1 - Real.upperIncompleteGamma (j : ℝ) ((rate : ℝ) * Real.pi) / Real.Gamma (j : ℝ) := by
        rw [← linkSNR_prob_eq_self hPPP hrate u₀ hc hα hj,
          linkSNR_prob_eq_self_eq_lt_one hPPP hrate u₀ hc hα hj]
        have huniv : {ω | kthNearestDist (N ω) u₀ j ≤ 1} =
            {ω | kthNearestDist (N ω) u₀ j < 1} ∪ {ω | kthNearestDist (N ω) u₀ j = 1} := by
          ext ω; simp only [Set.mem_ofPred_eq, mem_union, le_iff_lt_or_eq]
        rw [huniv, measureReal_union (s₁ := {ω | kthNearestDist (N ω) u₀ j < 1})
            (s₂ := {ω | kthNearestDist (N ω) u₀ j = 1})
            (Set.disjoint_left.mpr fun ω h1 h2 ↦ (ne_of_lt h1) h2)
            ((measurableSet_singleton 1).preimage hmeasR),
          kthNearestDist_prob_eq_zero hPPP hrate u₀ hj 1, add_zero]
      have hdiff_sub : {ω | kthNearestDist (N ω) u₀ j = 0} ⊆
          {ω | kthNearestDist (N ω) u₀ j ≤ 1} := fun ω h ↦ by
        simp only [Set.mem_ofPred_eq] at h ⊢; linarith
      rw [hset, MeasureTheory.measureReal_sdiff hdiff_sub
          ((measurableSet_singleton 0).preimage hmeasR), h0prob, sub_zero, hle_eq]
    rw [hIoc01]
  have hpart2 : (∫ r in Ioi (1 : ℝ), (linkSNR c α r)⁻¹ * nearestDistPdf (rate : ℝ) j r) =
      c⁻¹ * (((rate : ℝ) * Real.pi) ^ (-α / 2) *
        Real.upperIncompleteGamma ((j : ℝ) + α / 2) ((rate : ℝ) * Real.pi) /
          Real.Gamma (j : ℝ)) := by
    let A : ℝ := ((rate : ℝ) * Real.pi) ^ (-(1 / 2 : ℝ))
    have hA : 0 < A := Real.rpow_pos_of_pos hlp _
    have hB : (0 : ℝ) < 1 / 2 := by norm_num
    have hev : EqOn (fun r ↦ (linkSNR c α r)⁻¹ * nearestDistPdf (rate : ℝ) j r)
        (fun r ↦ c⁻¹ * (2 * ((rate : ℝ) * Real.pi) ^ j / Real.Gamma (j : ℝ)) *
          (r ^ (α + 2 * (j : ℝ) - 1) * Real.exp (-((r / A) ^ (1 / (1 / 2 : ℝ))))))
        (Ioi 1) := by
      intro r (hr : 1 < r)
      have hr0 : 0 < r := zero_lt_one.trans hr
      dsimp only
      rw [linkSNR_of_one_le c α hr.le, nearestDistPdf_of_pos (rate : ℝ) j hr0]
      have hpow_div : (r / A) ^ (1 / (1 / 2 : ℝ)) = (rate : ℝ) * Real.pi * r ^ 2 := by
        rw [show (1 : ℝ) / (1 / 2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, div_pow]
        dsimp only [A]
        rw [← Real.rpow_natCast (((rate : ℝ) * Real.pi) ^ (-(1 / 2 : ℝ))) 2,
          ← Real.rpow_mul hlp.le, show (-(1 / 2 : ℝ)) * (2 : ℕ) = -1 by norm_num,
          Real.rpow_neg_one, div_inv_eq_mul]
        ring
      have hr_pow : r ^ α * r ^ (2 * j) / r = r ^ (α + 2 * (j : ℝ) - 1) := by
        rw [← Real.rpow_natCast r (2 * j), ← Real.rpow_add hr0, Real.rpow_sub_one hr0.ne']
        congr 2; push_cast; ring
      have hgam_ne : Real.Gamma (j : ℝ) ≠ 0 := (Real.Gamma_pos_of_pos hj_pos).ne'
      have hpow_j : ((rate : ℝ) * Real.pi * r ^ 2) ^ j =
          ((rate : ℝ) * Real.pi) ^ j * r ^ (2 * j) := by
        rw [mul_pow, ← pow_mul, mul_comm 2 j]
      rw [hpow_div, mul_inv, Real.rpow_neg hr0.le, inv_inv, hpow_j, ← hr_pow]
      field_simp [hgam_ne, hr0.ne']
    rw [setIntegral_congr_fun measurableSet_Ioi hev, integral_const_mul,
      Real.integral_Ioi_rpow_mul_exp_neg_div_rpow (α + 2 * (j : ℝ) - 1) hA hB zero_lt_one]
    have harg1 : (α + 2 * (j : ℝ) - 1 + 1) * (1 / 2 : ℝ) = (j : ℝ) + α / 2 := by ring
    have harg2 : (1 / A) ^ (1 / (1 / 2 : ℝ)) = (rate : ℝ) * Real.pi := by
      rw [show (1 : ℝ) / (1 / 2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, div_pow,
        one_pow]
      dsimp only [A]
      rw [← Real.rpow_natCast (((rate : ℝ) * Real.pi) ^ (-(1 / 2 : ℝ))) 2,
        ← Real.rpow_mul hlp.le, show (-(1 / 2 : ℝ)) * (2 : ℕ) = -1 by norm_num,
        Real.rpow_neg_one, one_div, inv_inv]
    have hApow : A ^ (α + 2 * (j : ℝ) - 1 + 1) = ((rate : ℝ) * Real.pi) ^ (-((j : ℝ) + α / 2)) := by
      dsimp only [A]
      rw [← Real.rpow_mul hlp.le]; congr 1; ring
    have hcomb : ((rate : ℝ) * Real.pi) ^ j * ((rate : ℝ) * Real.pi) ^ (-((j : ℝ) + α / 2)) =
        ((rate : ℝ) * Real.pi) ^ (-α / 2) := by
      rw [← Real.rpow_natCast ((rate : ℝ) * Real.pi) j, ← Real.rpow_add hlp]; congr 1; ring
    rw [harg1, harg2, hApow]
    calc
      c⁻¹ * (2 * ((rate : ℝ) * Real.pi) ^ j / Real.Gamma (j : ℝ)) *
          (((rate : ℝ) * Real.pi) ^ (-((j : ℝ) + α / 2)) * (1 / 2 : ℝ) *
            Real.upperIncompleteGamma ((j : ℝ) + α / 2) ((rate : ℝ) * Real.pi))
        = c⁻¹ * (((rate : ℝ) * Real.pi) ^ j * ((rate : ℝ) * Real.pi) ^ (-((j : ℝ) + α / 2)) *
            Real.upperIncompleteGamma ((j : ℝ) + α / 2) ((rate : ℝ) * Real.pi) /
            Real.Gamma (j : ℝ)) := by ring
      _ = _ := by rw [hcomb]
  rw [hpart1, hpart2, invSnrMomentFactor_apply]; ring

private lemma concaveOn_log_one_add_Ici :
    ConcaveOn ℝ (Ici (0 : ℝ)) (fun t : ℝ ↦ Real.log (1 + t)) := by
  refine ⟨convex_Ici 0, fun x (hx : 0 ≤ x) y (hy : 0 ≤ y) a b ha hb hab ↦ ?_⟩
  have h1 := strictConcaveOn_log_Ioi.concaveOn.2
    (mem_Ioi.mpr (by linarith : (0 : ℝ) < 1 + x))
    (mem_Ioi.mpr (by linarith : (0 : ℝ) < 1 + y)) ha hb hab
  have harg : a • (1 + x) + b • (1 + y) = 1 + (a • x + b • y) := by
    simp only [smul_eq_mul]; linear_combination hab
  rwa [harg] at h1

/-- Repaired concave-Jensen upper bound on `I₂` (`\label{eq:I2_approx}`):
`0 ≤ I₂ ≤ ln(1 + E[SNR_j⁻¹]) ≤ E[SNR_j⁻¹]` under `0 < rate`, `1 ≤ c`, `0 < α`, `1 ≤ j`. -/
theorem snrIntegralI2_le_log_one_add_expectation {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {N : Ω → Measure (EuclideanSpace ℝ (Fin 2))} {rate : ℝ≥0}
    (hPPP : TauCeti.Probability.IsPoissonRandomMeasure P N ((rate : ℝ≥0∞) • volume))
    (hrate : 0 < rate) (u₀ : EuclideanSpace ℝ (Fin 2)) {c α : ℝ} (hc : 1 ≤ c) (hα : 0 < α)
    {j : ℕ} (hj : 1 ≤ j) :
    0 ≤ snrIntegralI2 (rate : ℝ) c α j ∧
      snrIntegralI2 (rate : ℝ) c α j ≤
        Real.log (1 + ∫ ω, (linkSNR c α (kthNearestDist (N ω) u₀ j))⁻¹ ∂P) ∧
      Real.log (1 + ∫ ω, (linkSNR c α (kthNearestDist (N ω) u₀ j))⁻¹ ∂P) ≤
        ∫ ω, (linkSNR c α (kthNearestDist (N ω) u₀ j))⁻¹ ∂P := by
  let _ : IsProbabilityMeasure P := hPPP.isProbabilityMeasure
  have hc0 : 0 < c := lt_of_lt_of_le zero_lt_one hc
  have hrate_pos : 0 < (rate : ℝ) := by exact_mod_cast hrate
  let S : Ω → ℝ := fun ω ↦ linkSNR c α (kthNearestDist (N ω) u₀ j)
  have hmeasS : Measurable S :=
    (measurable_linkSNR c α).comp ((measurable_kthNearestDist u₀ j).comp hPPP.measurable)
  let Y : Ω → ℝ := fun ω ↦ if 1 < S ω ∧ S ω < c then (S ω)⁻¹ else 0
  have hmeasY : Measurable Y :=
    Measurable.ite (measurableSet_Ioo.preimage hmeasS) hmeasS.inv measurable_const
  have hY_nonneg : ∀ ω : Ω, 0 ≤ Y ω := fun ω ↦ by
    by_cases h : 1 < S ω ∧ S ω < c
    · simp only [Y, h, and_self, ↓reduceIte, inv_nonneg]; exact (linkSNR_pos hc0 α _).le
    · simp [Y, h]
  have hY_le_inv : ∀ ω : Ω, Y ω ≤ (S ω)⁻¹ := fun ω ↦ by
    by_cases h : 1 < S ω ∧ S ω < c
    · simp [Y, h]
    · simp only [Y, h, ↓reduceIte, inv_nonneg]; exact (linkSNR_pos hc0 α _).le
  have hint_inv : Integrable (fun ω ↦ (S ω)⁻¹) P :=
    integrable_inv_linkSNR hPPP hrate u₀ hc0 α hj
  have hint_Y : Integrable Y P :=
    hint_inv.mono' hmeasY.aestronglyMeasurable (ae_of_all _ fun ω ↦ by
      rw [Real.norm_of_nonneg (hY_nonneg ω)]; exact hY_le_inv ω)
  have hint_logY : Integrable (fun ω ↦ Real.log (1 + Y ω)) P :=
    Integrable.of_bound (measurable_const.add hmeasY).log.aestronglyMeasurable (Real.log 2)
      (ae_of_all _ fun ω ↦ by
        have hY0 := hY_nonneg ω
        have hY1 : Y ω ≤ 1 := by
          by_cases h : 1 < S ω ∧ S ω < c
          · simp only [Y, h, and_self, ↓reduceIte]; exact inv_le_one_of_one_le₀ h.1.le
          · simp [Y, h]
        rw [Real.norm_of_nonneg (Real.log_nonneg (by linarith))]
        exact Real.log_le_log (by linarith) (by linarith))
  have hI2_eq : snrIntegralI2 (rate : ℝ) c α j = ∫ ω, Real.log (1 + Y ω) ∂P := by
    let g : ℝ → ℝ := fun x ↦ if 1 < x ∧ x < c then Real.log (1 + 1 / x) else 0
    have hmeas_g : Measurable g :=
      Measurable.ite measurableSet_Ioo
        (measurable_const.add (measurable_const.div measurable_id)).log measurable_const
    have hYg : (fun ω ↦ Real.log (1 + Y ω)) = fun ω ↦ g (S ω) := by
      ext ω
      by_cases h : 1 < S ω ∧ S ω < c
      · simp [Y, g, h, one_div]
      · simp [Y, g, h]
    rw [hYg, ← integral_map hmeasS.aemeasurable hmeas_g.aestronglyMeasurable,
      map_linkSNR_eq hPPP hrate u₀ hc0 hα hj]
    let w : ℝ :=
      1 - Real.upperIncompleteGamma (j : ℝ) ((rate : ℝ) * Real.pi) / Real.Gamma (j : ℝ)
    have hint_wd : Integrable g
        (volume.withDensity fun x ↦ ENNReal.ofReal (snrContPdf (rate : ℝ) c α j x)) := by
      rw [TauCeti.Probability.integrable_withDensity_ofReal_iff
        (measurable_snrContPdf _ _ _ _).aemeasurable
        (ae_of_all _ fun x ↦ snrContPdf_nonneg hrate_pos.le hc0 hα hj x)]
      refine ((integrable_snrContPdf hrate_pos hc0 hα hj).const_mul (Real.log 2)).mono'
        ((measurable_snrContPdf _ _ _ _).smul hmeas_g).aestronglyMeasurable
        (ae_of_all _ fun x ↦ ?_)
      have hpdf0 := snrContPdf_nonneg hrate_pos.le hc0 hα hj x
      rw [smul_eq_mul, Real.norm_eq_abs, abs_mul, abs_of_nonneg hpdf0]
      by_cases hx : 1 < x ∧ x < c
      · have hg0 : 0 ≤ g x := by
          simp only [g, hx, and_self, ↓reduceIte]
          exact Real.log_nonneg (by linarith [one_div_nonneg.mpr (zero_le_one.trans hx.1.le)])
        have hg2 : g x ≤ Real.log 2 := by
          simp only [g, hx, and_self, ↓reduceIte]
          exact Real.log_le_log (by linarith [one_div_pos.mpr (zero_lt_one.trans hx.1)])
            (by linarith [(div_le_one (zero_lt_one.trans hx.1)).mpr hx.1.le])
        rw [abs_of_nonneg hg0, mul_comm]
        exact mul_le_mul_of_nonneg_right hg2 hpdf0
      · simp only [g, hx, ↓reduceIte, abs_zero, mul_zero]
        exact mul_nonneg (Real.log_pos one_lt_two).le hpdf0
    have hint_atom : Integrable g (ENNReal.ofReal w • Measure.dirac c) :=
      (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
    rw [integral_add_measure hint_wd hint_atom, integral_smul_measure, integral_dirac,
      show g c = 0 by simp [g], smul_zero, add_zero,
      TauCeti.Probability.integral_withDensity_ofReal
        (measurable_snrContPdf _ _ _ _).aemeasurable
        (ae_of_all _ fun x ↦ snrContPdf_nonneg hrate_pos.le hc0 hα hj x),
      snrIntegralI2_apply, integral_Ioc_eq_integral_Ioo]
    have hg_eq : (∫ x, g x * snrContPdf (rate : ℝ) c α j x) =
        ∫ x in Ioo 1 c, Real.log (1 + 1 / x) * snrContPdf (rate : ℝ) c α j x := by
      have h1 : (∫ x in Ioo 1 c, g x * snrContPdf (rate : ℝ) c α j x) =
          ∫ x, g x * snrContPdf (rate : ℝ) c α j x :=
        setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
          dsimp only [g]
          rw [ite_eq_right (fun (h : 1 < x ∧ x < c) ↦ False.elim (hx h)), zero_mul]
      rw [← h1]
      refine setIntegral_congr_fun measurableSet_Ioo fun x hx ↦ ?_
      dsimp only [g]
      rw [ite_eq_left (show 1 < x ∧ x < c from hx)]
    simp_rw [smul_eq_mul, mul_comm (snrContPdf (rate : ℝ) c α j _)]
    exact hg_eq.symm
  have hI2_nn : 0 ≤ snrIntegralI2 (rate : ℝ) c α j := by
    rw [hI2_eq]
    exact integral_nonneg fun ω ↦ Real.log_nonneg (by linarith [hY_nonneg ω])
  have hjensen : (∫ ω, Real.log (1 + Y ω) ∂P) ≤ Real.log (1 + ∫ ω, Y ω ∂P) := by
    have hcont : ContinuousOn (fun t : ℝ ↦ Real.log (1 + t)) (Ici 0) := fun t (ht : 0 ≤ t) ↦
      (Real.continuousAt_log (by dsimp; linarith)).comp
        (continuousAt_const.add continuousAt_id) |>.continuousWithinAt
    exact concaveOn_log_one_add_Ici.le_map_integral hcont isClosed_Ici
      (ae_of_all _ fun ω ↦ hY_nonneg ω) hint_Y hint_logY
  have hmono_log : Real.log (1 + ∫ ω, Y ω ∂P) ≤
      Real.log (1 + ∫ ω, (S ω)⁻¹ ∂P) := by
    have hY_int_nn : 0 ≤ ∫ ω, Y ω ∂P := integral_nonneg hY_nonneg
    have hle_int : ∫ ω, Y ω ∂P ≤ ∫ ω, (S ω)⁻¹ ∂P :=
      integral_mono hint_Y hint_inv hY_le_inv
    exact Real.log_le_log (by linarith) (by linarith)
  have hinv_nn : 0 ≤ ∫ ω, (S ω)⁻¹ ∂P :=
    integral_nonneg fun ω ↦ (inv_pos.mpr (linkSNR_pos hc0 α _)).le
  have hlog_le_lin : Real.log (1 + ∫ ω, (S ω)⁻¹ ∂P) ≤ ∫ ω, (S ω)⁻¹ ∂P := by
    simpa using Real.log_le_sub_one_of_pos (by linarith : 0 < 1 + ∫ ω, (S ω)⁻¹ ∂P)
  refine ⟨hI2_nn, ?_, hlog_le_lin⟩
  rw [hI2_eq]
  exact hjensen.trans hmono_log

/-- Direct `I₂ ≤ E[SNR_j⁻¹]` bound (`\label{eq:I2_approx}`). -/
theorem snrIntegralI2_le_expectation_inv_linkSNR {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {N : Ω → Measure (EuclideanSpace ℝ (Fin 2))} {rate : ℝ≥0}
    (hPPP : TauCeti.Probability.IsPoissonRandomMeasure P N ((rate : ℝ≥0∞) • volume))
    (hrate : 0 < rate) (u₀ : EuclideanSpace ℝ (Fin 2)) {c α : ℝ} (hc : 1 ≤ c) (hα : 0 < α)
    {j : ℕ} (hj : 1 ≤ j) :
    snrIntegralI2 (rate : ℝ) c α j ≤
      ∫ ω, (linkSNR c α (kthNearestDist (N ω) u₀ j))⁻¹ ∂P :=
  have h := snrIntegralI2_le_log_one_add_expectation hPPP hrate u₀ hc hα hj
  h.2.1.trans h.2.2

/-- Concrete standing-parameter counterexample (`lbs * π = 1 / 16 < 1`, `α = 4`, `j = 1`,
`c = 4096`, `ϕ = 4 > 1`) on `planarPoissonLaw` proving that the intermediate inequality
`I₂ ≤ ln(1 + 1 / E[SNR_j])` printed in `\label{eq:I2_approx}` (`7.appendix.tex`, line 150) is
false. -/
theorem snrIntegralI2_gt_paper_bound_counterexample :
    let rate : ℝ≥0 := ⟨1 / (16 * Real.pi), by positivity⟩
    Real.log (1 + (∫ μ, linkSNR 4096 4 (kthNearestDist μ 0 1) ∂planarPoissonLaw rate)⁻¹) <
      snrIntegralI2 (rate : ℝ) 4096 4 1 := by
  let rate : ℝ≥0 := ⟨1 / (16 * Real.pi), by positivity⟩
  have hrate : 0 < rate := by change (0 : ℝ) < 1 / (16 * Real.pi); positivity
  have hPPP := isPoissonRandomMeasure_planarPoissonLaw rate
  have hcoe : (rate : ℝ) * Real.pi = 1 / 16 := by
    change 1 / (16 * Real.pi) * Real.pi = 1 / 16; field_simp [Real.pi_ne_zero]
  have hrate_pos : 0 < (rate : ℝ) := by exact_mod_cast hrate
  have hφ_eq : snrScalePhi (rate : ℝ) 4096 4 = 4 := by
    rw [snrScalePhi_apply, hcoe]
    have hpow : (4096 : ℝ) ^ ((2 : ℝ) / 4) = 64 := by
      have h2 : (4096 : ℝ) = (64 : ℝ) ^ (2 : ℕ) := by norm_num
      rw [show (2 : ℝ) / 4 = 1 / 2 by norm_num, h2, ← Real.rpow_natCast 64 2,
        ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 64)]
      norm_num
    rw [hpow]; norm_num
  have hint_snr : Integrable (fun μ ↦ linkSNR 4096 4 (kthNearestDist μ 0 1))
      (planarPoissonLaw rate) := by
    have hmeasS : Measurable fun μ : Measure Plane2D ↦ linkSNR 4096 4 (kthNearestDist μ 0 1) :=
      (measurable_linkSNR 4096 4).comp (measurable_kthNearestDist 0 1)
    refine Integrable.of_bound hmeasS.aestronglyMeasurable 4096 (ae_of_all _ fun μ ↦ ?_)
    have hpos := linkSNR_pos (by norm_num : (0 : ℝ) < 4096) 4 (kthNearestDist μ 0 1)
    have hle := linkSNR_le_self (by norm_num : (0 : ℝ) ≤ 4096) (by norm_num : (0 : ℝ) ≤ 4)
      (kthNearestDist μ 0 1)
    rw [Real.norm_of_nonneg hpos.le]; exact hle
  have hmeas_lt1 : MeasurableSet {μ : Measure Plane2D | kthNearestDist μ 0 1 < 1} :=
    measurableSet_Iio.preimage (measurable_kthNearestDist 0 1)
  have hint_ind : Integrable
      ({μ : Measure Plane2D | kthNearestDist μ 0 1 < 1}.indicator (fun _ ↦ (4096 : ℝ)))
      (planarPoissonLaw rate) :=
    (integrable_const (4096 : ℝ)).indicator hmeas_lt1
  have hsnr_ge : 4096 / 17 ≤ ∫ μ, linkSNR 4096 4 (kthNearestDist μ 0 1) ∂planarPoissonLaw rate := by
    have hmono :
        ∫ μ, ({μ : Measure Plane2D | kthNearestDist μ 0 1 < 1}.indicator (fun _ ↦ (4096 : ℝ)))
          μ ∂planarPoissonLaw rate ≤
        ∫ μ, linkSNR 4096 4 (kthNearestDist μ 0 1) ∂planarPoissonLaw rate := by
      refine integral_mono hint_ind hint_snr fun μ ↦ ?_
      by_cases hμ : kthNearestDist μ 0 1 < 1
      · rw [Set.indicator_of_mem
            (show μ ∈ {μ : Measure Plane2D | kthNearestDist μ 0 1 < 1} from hμ),
          linkSNR_of_lt_one _ _ hμ]
      · rw [Set.indicator_of_notMem
            (show μ ∉ {μ : Measure Plane2D | kthNearestDist μ 0 1 < 1} from hμ)]
        exact (linkSNR_pos (by norm_num : (0 : ℝ) < 4096) 4 _).le
    rw [integral_indicator hmeas_lt1, setIntegral_const, smul_eq_mul, mul_comm] at hmono
    have hprob_lt1 :
        (planarPoissonLaw rate).real {μ | kthNearestDist μ 0 1 < 1} = 1 - Real.exp (-(1 / 16)) := by
      have h1 := linkSNR_prob_eq_self_eq_lt_one hPPP hrate 0
        (by norm_num : (0 : ℝ) < 4096) (by norm_num : (0 : ℝ) < 4) (le_refl 1)
      have h2 := linkSNR_prob_eq_self hPPP hrate 0
        (by norm_num : (0 : ℝ) < 4096) (by norm_num : (0 : ℝ) < 4) (le_refl 1)
      dsimp only [id_eq] at h1 h2
      rw [← h1, h2, hcoe, Nat.cast_one, Real.upperIncompleteGamma_one_left (by norm_num),
        Real.Gamma_one, div_one]
    have hexp_le : Real.exp (-(1 / 16 : ℝ)) ≤ 16 / 17 := by
      rw [Real.exp_neg]
      have h1 : (17 / 16 : ℝ) ≤ Real.exp (1 / 16) := by
        linarith [Real.add_one_le_exp (1 / 16 : ℝ)]
      calc
        (Real.exp (1 / 16))⁻¹ ≤ (17 / 16 : ℝ)⁻¹ := inv_anti₀ (by norm_num) h1
        _ = 16 / 17 := by norm_num
    rw [hprob_lt1] at hmono; linarith
  have hlog_ub :
      Real.log (1 + (∫ μ, linkSNR 4096 4 (kthNearestDist μ 0 1) ∂planarPoissonLaw rate)⁻¹) ≤
        17 / 4096 := by
    have hE_pos : 0 < ∫ μ, linkSNR 4096 4 (kthNearestDist μ 0 1) ∂planarPoissonLaw rate := by
      linarith
    have hinv_inv : ((17 / 4096 : ℝ))⁻¹ = 4096 / 17 := by norm_num
    have hinv_le :
        (∫ μ, linkSNR 4096 4 (kthNearestDist μ 0 1) ∂planarPoissonLaw rate)⁻¹ ≤ 17 / 4096 :=
      inv_le_of_inv_le₀ (by norm_num) (hinv_inv ▸ hsnr_ge)
    have hinv_nn : 0 ≤ (∫ μ, linkSNR 4096 4 (kthNearestDist μ 0 1) ∂planarPoissonLaw rate)⁻¹ :=
      inv_nonneg.mpr hE_pos.le
    have hlog_le := Real.log_le_sub_one_of_pos (by linarith :
      0 < 1 + (∫ μ, linkSNR 4096 4 (kthNearestDist μ 0 1) ∂planarPoissonLaw rate)⁻¹)
    linarith
  have hI2_lb : 2 / 165 < snrIntegralI2 (rate : ℝ) 4096 4 1 := by
    have hc0 : (0 : ℝ) < 4096 := by norm_num
    have hα0 : (0 : ℝ) < 4 := by norm_num
    have hint_full : IntegrableOn
        (fun x ↦ Real.log (1 + 1 / x) * snrContPdf (rate : ℝ) 4096 4 1 x) (Ioc 1 4096) := by
      refine ((integrable_snrContPdf hrate_pos hc0 hα0 (le_refl 1)).integrableOn.const_mul
        (Real.log 2)).mono' ?_ ?_
      · exact (((measurable_const.add (measurable_const.div measurable_id)).log).mul
          (measurable_snrContPdf _ _ _ _)).aestronglyMeasurable
      · filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
        have hx0 : 0 < x := zero_lt_one.trans hx.1
        have h1x : 1 / x ≤ 1 := (div_le_one hx0).mpr hx.1.le
        have h1x_nn : 0 ≤ 1 / x := one_div_nonneg.mpr hx0.le
        have hpdf0 := snrContPdf_nonneg hrate_pos.le hc0 hα0 (le_refl 1) x
        rw [Real.norm_of_nonneg (mul_nonneg (Real.log_nonneg (by linarith)) hpdf0)]
        exact mul_le_mul_of_nonneg_right
          (Real.log_le_log (by linarith) (by linarith)) hpdf0
    have hsub_416 : Ioc (4 : ℝ) 16 ⊆ Ioc 1 4096 := Ioc_subset_Ioc (by norm_num) (by norm_num)
    have hI2_sub :
        (∫ x in Ioc (4 : ℝ) 16, Real.log (1 + 1 / x) * snrContPdf (rate : ℝ) 4096 4 1 x) ≤
          snrIntegralI2 (rate : ℝ) 4096 4 1 := by
      rw [snrIntegralI2_apply]
      refine setIntegral_mono_set hint_full ?_ hsub_416.eventuallySubset
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
      have h1x_nn : 0 ≤ 1 / x := one_div_nonneg.mpr (zero_le_one.trans hx.1.le)
      exact mul_nonneg (Real.log_nonneg (by linarith))
        (snrContPdf_nonneg hrate_pos.le hc0 hα0 (le_refl 1) x)
    have hpdf_int := integrable_snrContPdf hrate_pos hc0 hα0 (le_refl 1)
    have hIoc_416_pdf :
        ∫ x in Ioc (4 : ℝ) 16, snrContPdf (rate : ℝ) 4096 4 1 x =
          Real.exp (-1) - Real.exp (-2) := by
      have h16 := integral_snrContPdf_Ioc hrate_pos hc0 hα0 (le_refl 1)
        (by norm_num : (0 : ℝ) < 16) (by norm_num : (16 : ℝ) ≤ 4096)
      have h4 := integral_snrContPdf_Ioc hrate_pos hc0 hα0 (le_refl 1)
        (by norm_num : (0 : ℝ) < 4) (by norm_num : (4 : ℝ) ≤ 4096)
      have hpow16 : (16 : ℝ) ^ (-2 / (4 : ℝ)) = 1 / 4 := by
        rw [show (16 : ℝ) = 4 ^ (2 : ℕ) by norm_num, ← Real.rpow_natCast 4 2,
          ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 4)]
        norm_num
      have hpow4 : (4 : ℝ) ^ (-2 / (4 : ℝ)) = 1 / 2 := by
        rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, ← Real.rpow_natCast 2 2,
          ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
        norm_num
      rw [hφ_eq, hpow16, Nat.cast_one, show (4 : ℝ) * (1 / 4) = 1 by norm_num,
        Real.upperIncompleteGamma_one_left zero_le_one, Real.Gamma_one, div_one] at h16
      rw [hφ_eq, hpow4, Nat.cast_one, show (4 : ℝ) * (1 / 2) = 2 by norm_num,
        Real.upperIncompleteGamma_one_left (by norm_num), Real.Gamma_one, div_one] at h4
      have hu := setIntegral_union (s := Ioc (0 : ℝ) 4) (t := Ioc (4 : ℝ) 16)
        (Ioc_disjoint_Ioc_of_le (le_refl (4 : ℝ))) measurableSet_Ioc
        hpdf_int.integrableOn hpdf_int.integrableOn (f := snrContPdf (rate : ℝ) 4096 4 1)
      rw [Ioc_union_Ioc_eq_Ioc (by norm_num : (0 : ℝ) ≤ 4) (by norm_num : (4 : ℝ) ≤ 16)] at hu
      linarith
    have hlow_step : (2 / 33 : ℝ) * (Real.exp (-1) - Real.exp (-2)) ≤
        ∫ x in Ioc (4 : ℝ) 16, Real.log (1 + 1 / x) * snrContPdf (rate : ℝ) 4096 4 1 x := by
      rw [← hIoc_416_pdf, ← integral_const_mul]
      refine setIntegral_mono_on (hpdf_int.integrableOn.const_mul _)
        (hint_full.mono_set hsub_416) measurableSet_Ioc fun x hx ↦ ?_
      have hx0 : 0 < x := by linarith [hx.1]
      have hlog_ge : 2 / 33 ≤ Real.log (1 + 1 / x) := by
        have h1 := Real.le_log_one_add_of_nonneg (one_div_nonneg.mpr hx0.le)
        have hden : 0 < 1 / x + 2 := by positivity
        have h2 : 2 / 33 ≤ 2 * (1 / x) / (1 / x + 2) := by
          rw [div_le_div_iff₀ (by norm_num) hden]
          have hmul1 : (2 * (1 / x)) * 33 = 66 / x := by ring
          have hmul2 : 2 * (1 / x + 2) = 2 / x + 4 := by ring
          rw [hmul1, hmul2]
          have hx16 : 4 / 16 ≤ 4 / x := div_le_div_of_nonneg_left (by norm_num) hx0 hx.2
          have hinv : 1 / 16 ≤ 1 / x := div_le_div_of_nonneg_left zero_le_one hx0 hx.2
          linarith
        exact h2.trans h1
      exact mul_le_mul_of_nonneg_right hlog_ge
        (snrContPdf_nonneg hrate_pos.le hc0 hα0 (le_refl 1) x)
    have hexp_diff_gt : (1 / 5 : ℝ) < Real.exp (-1) - Real.exp (-2) := by
      have he_gt : (27 / 10 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
      have he_lt : Real.exp 1 < 28 / 10 := by linarith [Real.exp_one_lt_d9]
      have hem1_gt : (10 / 28 : ℝ) < Real.exp (-1) := by
        rw [Real.exp_neg, ← one_div]
        exact one_div_lt_one_div_of_lt (Real.exp_pos 1) he_lt |>.trans_eq' (by norm_num)
      have hem1_lt : Real.exp (-1) < 10 / 27 := by
        rw [Real.exp_neg, ← one_div]
        exact one_div_lt_one_div_of_lt (by norm_num) he_gt |>.trans_eq (by norm_num)
      have hexp2 : Real.exp (-2) = Real.exp (-1) * Real.exp (-1) := by
        rw [← Real.exp_add]; norm_num
      rw [hexp2]; nlinarith
    linarith
  exact hlog_ub.trans_lt (lt_trans (by norm_num) hI2_lb)

end Papers.arxiv_2104_09823

end
