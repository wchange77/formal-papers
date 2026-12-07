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

public import Papers.arxiv_2104_09823.InverseSnrMoment

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# High-SNR Log-SNR Asymptotics and `j > 1` Discrepancy Counterexample

This module completes the formalization of Theorem 1 Part 2 (Section IV-D and Appendix A-A) of
Weedage, Stegehuis, and Bayhan, *Impact of Multi-connectivity on Channel Capacity and Outage
Probability in Wireless Networks* (`arXiv:2104.09823v1`), proving the `j = 1` quantitative error
bound and four-term asymptotic expansion, the repaired `j ≥ 2` asymptotic expansion carrying the
Geddes residual `-α / (2 ln 2 * Γ(j)) * G_j(rate * π)`, and the general and concrete
counterexamples to the unadjusted `j > 1` claim in `\label{eq:approx_snr_thm}`.

## Main declarations

* `abs_expectation_log_snr_one_sub_le`, `expectation_log_snr_one_asymp`: uniform error bound
  and four-term high-SNR decomposition for `E[log₂(1 + SNR₁)]` (`\label{eq:approx_snr_k1_thm}`).
* `geddesIncompleteGammaSeries_pos_of_pos_le_one`, `expectation_log_snr_gt_one_asymp`: strict
  positivity of `G_j(x)` on `(0, 1]` and the repaired high-SNR decomposition for `j ≥ 2` retaining
  the `-α / (2 ln 2 * Γ(j)) * G_j(rate * π)` residual (`\label{eq:approx_snr_thm}`).
* `not_paper_delta_gt_one`, `not_isBigO_expectation_log_snr_paper_delta`: general impossibility
  proof and concrete `planarPoissonLaw (1 / 100)` counterexample showing that the unadjusted
  `j > 1` error term `δ_j` in `\label{eq:approx_snr_thm}` converges to a nonzero negative limit.

## Source correspondence

* `3.capacity_outage_analysis.tex`: Theorem 1 Part 2 (`\label{eq:approx_snr_k1_thm}`,
  `\label{eq:approx_snr_thm}`, lines 117-127).
* `7.appendix.tex`: Appendix A-A (`\label{eq:approx_snr_k1}`, `\label{eq:approx_snr}`,
  lines 153-163).

## Formalization Notes

* Statement discrepancy in Theorem 1 Part 2 (`\label{eq:approx_snr_thm}` in
  `3.capacity_outage_analysis.tex`, lines 120-125, and `\label{eq:approx_snr}` in
  `7.appendix.tex`, lines 156-162): for `j > 1` and fixed `0 < lbs ≤ 1 / π`, the error
  `E[log₂(1 + SNR_j)] - α / (2 ln 2) * (ln ϕ + γ - H_{j-1})` converges as `c → ∞` to the
  strictly negative constant `-α / (2 ln 2 * Γ(j)) * G_j(lbs * π)` (which is `O((lbs * π) ^ j)`
  as `lbs → 0+`), rather than vanishing like `δ_j` in line 125. Formalized in
  `expectation_log_snr_gt_one_asymp`, `not_paper_delta_gt_one`, and
  `not_isBigO_expectation_log_snr_paper_delta`.
-/

public section

noncomputable section

namespace Papers.arxiv_2104_09823

open Asymptotics Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Topology

/-! ### Theorem 1 Part 2: `j = 1` High-SNR Capacity Approximation -/

/-- Uniform quantitative `j = 1` high-SNR error bound (`\label{eq:approx_snr_k1_thm}`):
whenever `0 < rate`, `(rate : ℝ) * π ≤ 1`, `exp 1 ≤ c`, and `0 < α`, the difference between
`E[log₂(1 + SNR₁)]` and `(α / (2 ln 2)) * (ln ϕ + γ - rate * π)` is at most
`(1 + α / (2 ln 2)) * ϕ⁻¹ + (α / (8 ln 2)) * (rate * π)² + ln c * c⁻¹ / ln 2` plus
`(ln 2)⁻¹ * E[SNR₁⁻¹]`. -/
theorem abs_expectation_log_snr_one_sub_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {N : Ω → Measure (EuclideanSpace ℝ (Fin 2))} {rate : ℝ≥0}
    (hPPP : TauCeti.Probability.IsPoissonRandomMeasure P N ((rate : ℝ≥0∞) • volume))
    (hrate : 0 < rate) (hlp1 : (rate : ℝ) * Real.pi ≤ 1) (u₀ : EuclideanSpace ℝ (Fin 2))
    {c α : ℝ} (hc : Real.exp 1 ≤ c) (hα : 0 < α) :
    |(∫ ω, Real.logb 2 (1 + linkSNR c α (kthNearestDist (N ω) u₀ 1)) ∂P) -
        α / (2 * Real.log 2) *
          (Real.log (snrScalePhi (rate : ℝ) c α) + Real.eulerMascheroniConstant -
            (rate : ℝ) * Real.pi)| ≤
      (1 + α / (2 * Real.log 2)) * (snrScalePhi (rate : ℝ) c α)⁻¹ +
        α / (8 * Real.log 2) * ((rate : ℝ) * Real.pi) ^ 2 +
        Real.log c * c⁻¹ / Real.log 2 +
        (Real.log 2)⁻¹ * ∫ ω, (linkSNR c α (kthNearestDist (N ω) u₀ 1))⁻¹ ∂P := by
  have hc0 : 0 < c := lt_of_lt_of_le (Real.exp_pos 1) hc
  have hc1 : 1 ≤ c := le_trans (by linarith [Real.exp_one_gt_d9]) hc
  have hrate_pos : 0 < (rate : ℝ) := by exact_mod_cast hrate
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hdecomp := expectation_log_snr_decomp hPPP hrate u₀ hc1 hα (le_refl 1)
  have hlog_phi := log_snrScalePhi_sub_log_mul_pi hrate_pos hc0 α
  let mI3 : ℝ := Real.log c * Real.exp (-((rate : ℝ) * Real.pi)) +
    α / 2 * (Real.log ((rate : ℝ) * Real.pi) + Real.eulerMascheroniConstant -
      (rate : ℝ) * Real.pi)
  let mR : ℝ := Real.logb 2 c * (1 - Real.exp (-((rate : ℝ) * Real.pi)))
  have hmain_id : mI3 / Real.log 2 + mR =
      α / (2 * Real.log 2) *
        (Real.log (snrScalePhi (rate : ℝ) c α) + Real.eulerMascheroniConstant -
          (rate : ℝ) * Real.pi) := by
    have hphi_eq : Real.log (snrScalePhi (rate : ℝ) c α) =
        Real.log ((rate : ℝ) * Real.pi) + 2 / α * Real.log c := by linarith
    dsimp only [mI3, mR]
    rw [hphi_eq, Real.logb]
    field_simp [hlog2.ne', hα.ne']
    ring
  have hsplit : (∫ ω, Real.logb 2 (1 + linkSNR c α (kthNearestDist (N ω) u₀ 1)) ∂P) -
      α / (2 * Real.log 2) *
        (Real.log (snrScalePhi (rate : ℝ) c α) + Real.eulerMascheroniConstant -
          (rate : ℝ) * Real.pi) =
      snrIntegralI1 (rate : ℝ) c α 1 / Real.log 2 +
        snrIntegralI2 (rate : ℝ) c α 1 / Real.log 2 +
        ((snrIntegralI3 (rate : ℝ) c α 1 - mI3) / Real.log 2 +
          (snrAtomTermR (rate : ℝ) c 1 - mR)) := by
    rw [hdecomp, ← hmain_id]
    ring
  have hI1_0 := (snrIntegralI1_le_upperIncompleteGamma hrate_pos hc1 hα (le_refl 1)).1
  have hI1_le : |snrIntegralI1 (rate : ℝ) c α 1 / Real.log 2| ≤
      (snrScalePhi (rate : ℝ) c α)⁻¹ := by
    rw [abs_of_nonneg (div_nonneg hI1_0 hlog2.le)]
    have h1 := snrIntegralI1_one_le hrate_pos hc1 hα
    exact (div_le_div_of_nonneg_right h1 hlog2.le).trans_eq
      (by field_simp [hlog2.ne'])
  have hI2_nn := (snrIntegralI2_le_log_one_add_expectation hPPP hrate u₀ hc1 hα (le_refl 1)).1
  have hI2_le : |snrIntegralI2 (rate : ℝ) c α 1 / Real.log 2| ≤
      (Real.log 2)⁻¹ * ∫ ω, (linkSNR c α (kthNearestDist (N ω) u₀ 1))⁻¹ ∂P := by
    rw [abs_of_nonneg (div_nonneg hI2_nn hlog2.le), div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_left
      (snrIntegralI2_le_expectation_inv_linkSNR hPPP hrate u₀ hc1 hα (le_refl 1))
      (inv_nonneg.mpr hlog2.le)
  have hI3_le : |(snrIntegralI3 (rate : ℝ) c α 1 - mI3) / Real.log 2| ≤
      α / (2 * Real.log 2) * ((snrScalePhi (rate : ℝ) c α)⁻¹ +
        ((rate : ℝ) * Real.pi) ^ 2 / 4) := by
    rw [abs_div, abs_of_pos hlog2]
    have h3 := abs_snrIntegralI3_one_sub_le hrate_pos hlp1 hc1 hα
    exact (div_le_div_of_nonneg_right h3 hlog2.le).trans_eq (by ring)
  have hR_le : |snrAtomTermR (rate : ℝ) c 1 - mR| ≤ Real.log c * c⁻¹ / Real.log 2 :=
    snrAtomTermR_one_sub_le hrate_pos.le hc
  rw [hsplit]
  have htri := (abs_add_le _ _).trans
    (add_le_add ((abs_add_le _ _).trans (add_le_add hI1_le hI2_le))
      ((abs_add_le _ _).trans (add_le_add hI3_le hR_le)))
  have hexpand : α / (2 * Real.log 2) *
        ((snrScalePhi (rate : ℝ) c α)⁻¹ + ((rate : ℝ) * Real.pi) ^ 2 / 4) =
      α / (2 * Real.log 2) * (snrScalePhi (rate : ℝ) c α)⁻¹ +
        α / (8 * Real.log 2) * ((rate : ℝ) * Real.pi) ^ 2 := by ring
  linarith

/-- Asymptotic four-term error decomposition for `j = 1` (`\label{eq:approx_snr_k1_thm}`):
for any homogeneous planar PPP with `0 < rate`, `(rate : ℝ) * π ≤ 1`, `0 < α`, the `j = 1` error
splits into `δ₁ + δ₂ + δ₃ + δ₄` matching `O(ϕ⁻¹) + O((rate * π)²) + O(ln c * c⁻¹) + O(E[SNR₁⁻¹])`,
with `δ₂` bounded uniformly in `rate` and `c` by `(α / (8 ln 2)) * (rate * π)²`. -/
theorem expectation_log_snr_one_asymp {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {N : Ω → Measure (EuclideanSpace ℝ (Fin 2))} {rate : ℝ≥0}
    (hPPP : TauCeti.Probability.IsPoissonRandomMeasure P N ((rate : ℝ≥0∞) • volume))
    (hrate : 0 < rate) (hlp1 : (rate : ℝ) * Real.pi ≤ 1) (u₀ : EuclideanSpace ℝ (Fin 2))
    {α : ℝ} (hα : 0 < α) :
    ∃ δ₁ δ₂ δ₃ δ₄ : ℝ → ℝ,
      (∀ {c : ℝ}, Real.exp 1 ≤ c →
        (∫ ω, Real.logb 2 (1 + linkSNR c α (kthNearestDist (N ω) u₀ 1)) ∂P) -
            α / (2 * Real.log 2) *
              (Real.log (snrScalePhi (rate : ℝ) c α) + Real.eulerMascheroniConstant -
                (rate : ℝ) * Real.pi) =
          δ₁ c + δ₂ c + δ₃ c + δ₄ c) ∧
      δ₁ =O[atTop] (fun c : ℝ ↦ (snrScalePhi (rate : ℝ) c α)⁻¹) ∧
      (∀ c : ℝ, |δ₂ c| ≤ α / (8 * Real.log 2) * ((rate : ℝ) * Real.pi) ^ 2) ∧
      δ₃ =O[atTop] (fun c : ℝ ↦ Real.log c * c⁻¹) ∧
      δ₄ =O[atTop] (fun c : ℝ ↦ ∫ ω, (linkSNR c α (kthNearestDist (N ω) u₀ 1))⁻¹ ∂P) := by
  have hrate_pos : 0 < (rate : ℝ) := by exact_mod_cast hrate
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlp : 0 < (rate : ℝ) * Real.pi := mul_pos hrate_pos Real.pi_pos
  let δ₁ : ℝ → ℝ := fun c ↦
    snrIntegralI1 (rate : ℝ) c α 1 / Real.log 2 +
      α / (2 * Real.log 2) * Real.expIntegralE1 (snrScalePhi (rate : ℝ) c α)
  let δ₂ : ℝ → ℝ := fun _ ↦
    -(α / (2 * Real.log 2)) *
      (Real.geddesIncompleteGammaSeries 1 ((rate : ℝ) * Real.pi) - (rate : ℝ) * Real.pi)
  let δ₃ : ℝ → ℝ := fun c ↦
    snrAtomTermR (rate : ℝ) c 1 - Real.logb 2 c * (1 - Real.exp (-((rate : ℝ) * Real.pi)))
  let δ₄ : ℝ → ℝ := fun c ↦ snrIntegralI2 (rate : ℝ) c α 1 / Real.log 2
  refine ⟨δ₁, δ₂, δ₃, δ₄, ?_, ?_, ?_, ?_, ?_⟩
  · intro c hc
    have hc0 : 0 < c := lt_of_lt_of_le (Real.exp_pos 1) hc
    have hc1 : 1 ≤ c := le_trans (by linarith [Real.exp_one_gt_d9]) hc
    have hdecomp := expectation_log_snr_decomp hPPP hrate u₀ hc1 hα (le_refl 1)
    have hI3 := snrIntegralI3_one_eq_expIntegralE1 hrate_pos hc1 hα
    have hφ : 0 < snrScalePhi (rate : ℝ) c α := snrScalePhi_pos hrate_pos hc0 α
    have hG1 := geddesIncompleteGammaSeries_one_eq hlp
    have hlog := log_snrScalePhi_sub_log_mul_pi hrate_pos hc0 α
    rw [hdecomp, hI3, upperIncompleteGamma_zero_left_eq_expIntegralE1 hφ,
      upperIncompleteGamma_zero_left_eq_expIntegralE1 hlp]
    have hE1_lp : Real.expIntegralE1 ((rate : ℝ) * Real.pi) =
        Real.geddesIncompleteGammaSeries 1 ((rate : ℝ) * Real.pi) -
          (Real.log ((rate : ℝ) * Real.pi) + Real.eulerMascheroniConstant) := by linarith
    have hlog_phi : Real.log (snrScalePhi (rate : ℝ) c α) =
        Real.log ((rate : ℝ) * Real.pi) + 2 / α * Real.log c := by linarith
    dsimp only [δ₁, δ₂, δ₃, δ₄]
    rw [hE1_lp, hlog_phi, Real.logb]
    field_simp [hlog2.ne', hα.ne']
    ring
  · refine IsBigO.of_bound (1 + α / (2 * Real.log 2)) ?_
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with c hc1
    have hc0 : 0 < c := zero_lt_one.trans_le hc1
    have hφ : 0 < snrScalePhi (rate : ℝ) c α := snrScalePhi_pos hrate_pos hc0 α
    have hI1_0 := (snrIntegralI1_le_upperIncompleteGamma hrate_pos hc1 hα (le_refl 1)).1
    have hI1_le : |snrIntegralI1 (rate : ℝ) c α 1 / Real.log 2| ≤
        (snrScalePhi (rate : ℝ) c α)⁻¹ := by
      rw [abs_of_nonneg (div_nonneg hI1_0 hlog2.le)]
      exact (div_le_div_of_nonneg_right (snrIntegralI1_one_le hrate_pos hc1 hα)
        hlog2.le).trans_eq (by field_simp [hlog2.ne'])
    have hE1_pos : 0 < Real.expIntegralE1 (snrScalePhi (rate : ℝ) c α) :=
      Real.expIntegralE1_pos hφ
    have hE1_le : |Real.expIntegralE1 (snrScalePhi (rate : ℝ) c α)| ≤
        (snrScalePhi (rate : ℝ) c α)⁻¹ := by
      rw [abs_of_pos hE1_pos]
      refine (Real.expIntegralE1_le_exp_neg_div hφ).trans ?_
      rw [div_eq_mul_inv]
      exact mul_le_of_le_one_left (inv_nonneg.mpr hφ.le)
        (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hφ.le))
    rw [Real.norm_eq_abs, Real.norm_of_nonneg (inv_nonneg.mpr hφ.le)]
    calc
      |δ₁ c| ≤ |snrIntegralI1 (rate : ℝ) c α 1 / Real.log 2| +
          |α / (2 * Real.log 2) * Real.expIntegralE1 (snrScalePhi (rate : ℝ) c α)| :=
        abs_add_le _ _
      _ ≤ (snrScalePhi (rate : ℝ) c α)⁻¹ +
          (α / (2 * Real.log 2)) * (snrScalePhi (rate : ℝ) c α)⁻¹ := by
        rw [abs_mul, abs_of_pos (by positivity : 0 < α / (2 * Real.log 2))]
        gcongr
      _ = (1 + α / (2 * Real.log 2)) * (snrScalePhi (rate : ℝ) c α)⁻¹ := by ring
  · intro _
    dsimp only [δ₂]
    rw [abs_mul, abs_neg, abs_of_pos (by positivity : 0 < α / (2 * Real.log 2))]
    have hG1 := Real.abs_geddesIncompleteGammaSeries_one_sub_le hlp.le hlp1
    exact (mul_le_mul_of_nonneg_left hG1 (by positivity)).trans_eq (by ring)
  · refine IsBigO.of_bound (Real.log 2)⁻¹ ?_
    filter_upwards [eventually_ge_atTop (Real.exp 1)] with c hc
    have hc1 : 1 ≤ c := le_trans (by linarith [Real.exp_one_gt_d9]) hc
    have hc0 : 0 < c := zero_lt_one.trans_le hc1
    have hlogc_nn : 0 ≤ Real.log c * c⁻¹ :=
      mul_nonneg (Real.log_nonneg hc1) (inv_nonneg.mpr hc0.le)
    rw [Real.norm_eq_abs, Real.norm_of_nonneg hlogc_nn]
    exact (snrAtomTermR_one_sub_le hrate_pos.le hc).trans_eq (by ring)
  · refine IsBigO.of_bound (Real.log 2)⁻¹ ?_
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with c hc1
    have hI2_nn := (snrIntegralI2_le_log_one_add_expectation hPPP hrate u₀ hc1 hα (le_refl 1)).1
    have hE_nn : 0 ≤ ∫ ω, (linkSNR c α (kthNearestDist (N ω) u₀ 1))⁻¹ ∂P :=
      integral_nonneg fun _ ↦ (inv_pos.mpr (linkSNR_pos (zero_lt_one.trans_le hc1) α _)).le
    rw [Real.norm_of_nonneg (div_nonneg hI2_nn hlog2.le), Real.norm_of_nonneg hE_nn, div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_left
      (snrIntegralI2_le_expectation_inv_linkSNR hPPP hrate u₀ hc1 hα (le_refl 1))
      (inv_nonneg.mpr hlog2.le)

/-! ### Theorem 1 Part 2: Repaired `j > 1` Asymptotic and Counterexample -/

/-- Strict positivity of the Geddes series `G_j(x)` for all `1 ≤ j` and `0 < x ≤ 1`. -/
theorem geddesIncompleteGammaSeries_pos_of_pos_le_one {j : ℕ} (hj : 1 ≤ j) {x : ℝ} (hx0 : 0 < x)
    (hx1 : x ≤ 1) :
    0 < Real.geddesIncompleteGammaSeries j x := by
  have h1 := Real.abs_geddesIncompleteGammaSeries_sub_sum_le hj hx0.le hx1 1
  rw [Finset.sum_range_one, Real.geddesIncompleteGammaTerm_apply, pow_zero, add_zero, one_mul,
    Nat.factorial_zero, Nat.factorial_one, Nat.cast_one] at h1
  simp_rw [one_mul] at h1
  have hlow : x ^ j / (j : ℝ) ^ 2 - x ^ (j + 1) / ((j + 1 : ℕ) : ℝ) ^ 2 ≤
      Real.geddesIncompleteGammaSeries j x := by
    linarith [(abs_sub_le_iff.mp h1).2]
  have hj_pos : 0 < (j : ℝ) := by exact_mod_cast hj
  have hj1_lt : (j : ℝ) < ((j + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.lt_succ_self j
  have hsq_lt : (j : ℝ) ^ 2 < ((j + 1 : ℕ) : ℝ) ^ 2 :=
    sq_lt_sq' (by linarith) hj1_lt
  have hx_pow : x ^ (j + 1) ≤ x ^ j := by
    rw [pow_succ]
    exact mul_le_of_le_one_right (pow_nonneg hx0.le j) hx1
  have hnum_lt : x ^ (j + 1) / ((j + 1 : ℕ) : ℝ) ^ 2 < x ^ j / (j : ℝ) ^ 2 :=
    lt_of_le_of_lt (div_le_div_of_nonneg_right hx_pow (by positivity))
      (div_lt_div_of_pos_left (pow_pos hx0 j) (sq_pos_of_pos hj_pos) hsq_lt)
  linarith

private lemma isBigO_exp_mul_rpow_phi_atTop {rate α : ℝ} (hrate : 0 < rate) (hα : 0 < α)
    {j : ℕ} (hj : 1 ≤ j) :
    (fun c : ℝ ↦ Real.exp (-snrScalePhi rate c α) * (snrScalePhi rate c α) ^ j)
      =O[atTop]
    (fun c : ℝ ↦ (Real.Gamma (j : ℝ))⁻¹ * c ^ (-(2 * (j : ℝ) / α)) *
      (snrScalePhi rate c α) ^ (-(j : ℝ))) := by
  have hlp : 0 < rate * Real.pi := mul_pos hrate Real.pi_pos
  have hj_pos : 0 < (j : ℝ) := by exact_mod_cast hj
  have hγ_pos : 0 < Real.Gamma (j : ℝ) := Real.Gamma_pos_of_pos hj_pos
  have hphi_atTop : Tendsto (fun c : ℝ ↦ snrScalePhi rate c α) atTop atTop := by
    simp_rw [snrScalePhi_apply]
    exact Filter.Tendsto.const_mul_atTop hlp (tendsto_rpow_atTop (div_pos two_pos hα))
  have htend : Tendsto (fun φ : ℝ ↦ φ ^ (3 * (j : ℝ)) * Real.exp (-φ)) atTop (𝓝 0) := by
    simpa only [neg_one_mul] using
      tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (3 * (j : ℝ)) 1 zero_lt_one
  refine IsBigO.of_bound (Real.Gamma (j : ℝ) * (rate * Real.pi) ^ (-(j : ℝ))) ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ),
    (htend.comp hphi_atTop).eventually (Metric.ball_mem_nhds 0 zero_lt_one)] with c hc hball
  have hφ : 0 < snrScalePhi rate c α := snrScalePhi_pos hrate hc α
  rw [Function.comp_apply, dist_zero_right,
    Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg hφ.le _) (Real.exp_nonneg _))] at hball
  have hpow : (snrScalePhi rate c α) ^ (-(j : ℝ)) =
      (rate * Real.pi) ^ (-(j : ℝ)) * c ^ (-(2 * (j : ℝ) / α)) := by
    rw [snrScalePhi_apply, Real.mul_rpow hlp.le (Real.rpow_nonneg hc.le _),
      ← Real.rpow_mul hc.le]
    congr 1; congr 1; ring
  have hrhs_eq :
      (Real.Gamma (j : ℝ) * (rate * Real.pi) ^ (-(j : ℝ))) *
          ((Real.Gamma (j : ℝ))⁻¹ * c ^ (-(2 * (j : ℝ) / α)) *
            (snrScalePhi rate c α) ^ (-(j : ℝ))) =
        (snrScalePhi rate c α) ^ (-(2 * (j : ℝ))) := by
    rw [show -(2 * (j : ℝ)) = -(j : ℝ) + -(j : ℝ) by ring, Real.rpow_add hφ]
    nth_rw 2 [hpow]
    field_simp [hγ_pos.ne']
  have hlhs_eq : Real.exp (-snrScalePhi rate c α) * (snrScalePhi rate c α) ^ j =
      ((snrScalePhi rate c α) ^ (3 * (j : ℝ)) * Real.exp (-snrScalePhi rate c α)) *
        (snrScalePhi rate c α) ^ (-(2 * (j : ℝ))) := by
    rw [← Real.rpow_natCast (snrScalePhi rate c α) j]
    have hsplit_pow : (snrScalePhi rate c α) ^ (j : ℝ) =
        (snrScalePhi rate c α) ^ (3 * (j : ℝ)) * (snrScalePhi rate c α) ^ (-(2 * (j : ℝ))) := by
      rw [← Real.rpow_add hφ]
      congr 1; ring
    rw [hsplit_pow]
    ring
  rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_nonneg _) (pow_nonneg hφ.le j)),
    Real.norm_of_nonneg (by positivity), hlhs_eq, hrhs_eq]
  exact mul_le_of_le_one_left (Real.rpow_nonneg hφ.le _) hball.le

/-- Repaired high-SNR asymptotic decomposition of `E[log₂(1 + SNR_j)]` for `j ≥ 2`
(`\label{eq:approx_snr_thm}`), retaining the nonzero negative constant residual
`-α / (2 ln 2 * Γ(j)) * G_j(rate * π)` (which is `O((rate * π) ^ j)` for `rate * π ≤ 1`)
alongside decaying remainders as `c → ∞`. -/
theorem expectation_log_snr_gt_one_asymp {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {N : Ω → Measure (EuclideanSpace ℝ (Fin 2))} {rate : ℝ≥0}
    (hPPP : TauCeti.Probability.IsPoissonRandomMeasure P N ((rate : ℝ≥0∞) • volume))
    (hrate : 0 < rate) (u₀ : EuclideanSpace ℝ (Fin 2)) {α : ℝ} (hα : 0 < α) {j : ℕ}
    (hj : 2 ≤ j) :
    ∃ δ₁ δ₂ δ₃ δ₄ : ℝ → ℝ,
      (∀ {c : ℝ}, 1 ≤ c →
        (∫ ω, Real.logb 2 (1 + linkSNR c α (kthNearestDist (N ω) u₀ j)) ∂P) -
            (α / (2 * Real.log 2) *
                (Real.log (snrScalePhi (rate : ℝ) c α) + Real.eulerMascheroniConstant -
                  (harmonic (j - 1) : ℝ)) -
              α / (2 * Real.log 2 * Real.Gamma (j : ℝ)) *
                Real.geddesIncompleteGammaSeries j ((rate : ℝ) * Real.pi)) =
          δ₁ c + δ₂ c + δ₃ c + δ₄ c) ∧
      δ₁ =O[atTop] (fun c : ℝ ↦ Real.exp (-snrScalePhi (rate : ℝ) c α) *
        (snrScalePhi (rate : ℝ) c α) ^ j) ∧
      (fun c : ℝ ↦ δ₁ c + δ₂ c) =O[atTop] (fun c : ℝ ↦
        (Real.Gamma (j : ℝ))⁻¹ * c ^ (-(2 * (j : ℝ) / α)) *
          (snrScalePhi (rate : ℝ) c α) ^ (-(j : ℝ))) ∧
      δ₃ =O[atTop] (fun c : ℝ ↦ Real.log c * c⁻¹) ∧
      δ₄ =O[atTop] (fun c : ℝ ↦ ∫ ω, (linkSNR c α (kthNearestDist (N ω) u₀ j))⁻¹ ∂P) := by
  have hrate_pos : 0 < (rate : ℝ) := by exact_mod_cast hrate
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hj1 : 1 ≤ j := le_trans (by decide : 1 ≤ 2) hj
  have hj_pos : 0 < (j : ℝ) := by exact_mod_cast hj1
  have hγ_pos : 0 < Real.Gamma (j : ℝ) := Real.Gamma_pos_of_pos hj_pos
  have hlp : 0 < (rate : ℝ) * Real.pi := mul_pos hrate_pos Real.pi_pos
  let δ₁ : ℝ → ℝ := fun c ↦ snrIntegralI1 (rate : ℝ) c α j / Real.log 2
  let δ₂ : ℝ → ℝ := fun c ↦
    α / (2 * Real.log 2 * Real.Gamma (j : ℝ)) *
      (Real.geddesIncompleteGammaSeries j (snrScalePhi (rate : ℝ) c α) -
        Real.Gamma (j : ℝ) *
          (Real.log (snrScalePhi (rate : ℝ) c α) + Real.eulerMascheroniConstant -
            (harmonic (j - 1) : ℝ)))
  let δ₃ : ℝ → ℝ := fun c ↦
    Real.logb 2 (1 + 1 / c) *
      (1 - Real.upperIncompleteGamma (j : ℝ) ((rate : ℝ) * Real.pi) / Real.Gamma (j : ℝ))
  let δ₄ : ℝ → ℝ := fun c ↦ snrIntegralI2 (rate : ℝ) c α j / Real.log 2
  refine ⟨δ₁, δ₂, δ₃, δ₄, ?_, ?_, ?_, ?_, ?_⟩
  · intro c hc
    rw [expectation_log_snr_decomp hPPP hrate u₀ hc hα hj1,
      show (snrIntegralI1 (rate : ℝ) c α j + snrIntegralI2 (rate : ℝ) c α j +
          snrIntegralI3 (rate : ℝ) c α j) / Real.log 2 + snrAtomTermR (rate : ℝ) c j =
        snrIntegralI1 (rate : ℝ) c α j / Real.log 2 +
          snrIntegralI2 (rate : ℝ) c α j / Real.log 2 +
          (snrIntegralI3 (rate : ℝ) c α j / Real.log 2 + snrAtomTermR (rate : ℝ) c j) by ring,
      snrIntegralI3_div_log_two_add_snrAtomTermR_eq hrate_pos hc hα hj1]
    dsimp only [δ₁, δ₂, δ₃, δ₄]
    field_simp [hlog2.ne', hγ_pos.ne']
    ring
  · exact ((isBigO_snrIntegralI1_atTop hrate_pos hα hj1).const_mul_left (Real.log 2)⁻¹).congr'
      (Eventually.of_forall fun c ↦ by dsimp only [δ₁]; rw [div_eq_inv_mul]) EventuallyEq.rfl
  · have h1 : δ₁ =O[atTop] fun c : ℝ ↦
        (Real.Gamma (j : ℝ))⁻¹ * c ^ (-(2 * (j : ℝ) / α)) *
          (snrScalePhi (rate : ℝ) c α) ^ (-(j : ℝ)) :=
      (((isBigO_snrIntegralI1_atTop hrate_pos hα hj1).const_mul_left (Real.log 2)⁻¹).congr'
        (Eventually.of_forall fun c ↦ by dsimp only [δ₁]; rw [div_eq_inv_mul])
        EventuallyEq.rfl).trans (isBigO_exp_mul_rpow_phi_atTop hrate_pos hα hj1)
    have hphi_atTop : Tendsto (fun c : ℝ ↦ snrScalePhi (rate : ℝ) c α) atTop atTop := by
      simp_rw [snrScalePhi_apply]
      exact Filter.Tendsto.const_mul_atTop hlp (tendsto_rpow_atTop (div_pos two_pos hα))
    have hbig_φ := (Real.isBigO_geddesIncompleteGammaSeries_sub_rpow_atTop hj1 (-(2 * (j : ℝ))))
      |>.comp_tendsto hphi_atTop |>.const_mul_left (α / (2 * Real.log 2 * Real.Gamma (j : ℝ)))
    have hscale : (fun c : ℝ ↦ (snrScalePhi (rate : ℝ) c α) ^ (-(2 * (j : ℝ)))) =O[atTop]
        (fun c : ℝ ↦ (Real.Gamma (j : ℝ))⁻¹ * c ^ (-(2 * (j : ℝ) / α)) *
          (snrScalePhi (rate : ℝ) c α) ^ (-(j : ℝ))) := by
      refine IsBigO.of_bound |Real.Gamma (j : ℝ) * (rate * Real.pi) ^ (-(j : ℝ))| ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with c hc
      have hφ : 0 < snrScalePhi (rate : ℝ) c α := snrScalePhi_pos hrate_pos hc α
      have hpow : (snrScalePhi (rate : ℝ) c α) ^ (-(j : ℝ)) =
          (rate * Real.pi) ^ (-(j : ℝ)) * c ^ (-(2 * (j : ℝ) / α)) := by
        rw [snrScalePhi_apply, Real.mul_rpow hlp.le (Real.rpow_nonneg hc.le _),
          ← Real.rpow_mul hc.le]
        congr 1; congr 1; ring
      have heq : (snrScalePhi (rate : ℝ) c α) ^ (-(2 * (j : ℝ))) =
          Real.Gamma (j : ℝ) * (rate * Real.pi) ^ (-(j : ℝ)) *
            ((Real.Gamma (j : ℝ))⁻¹ * c ^ (-(2 * (j : ℝ) / α)) *
              (snrScalePhi (rate : ℝ) c α) ^ (-(j : ℝ))) := by
        rw [show -(2 * (j : ℝ)) = -(j : ℝ) + -(j : ℝ) by ring, Real.rpow_add hφ]
        nth_rw 1 [hpow]
        field_simp [hγ_pos.ne']
      rw [heq, norm_mul, Real.norm_eq_abs]
    exact h1.add (hbig_φ.trans hscale)
  · refine IsBigO.of_bound (Real.log 2)⁻¹ ?_
    filter_upwards [eventually_ge_atTop (Real.exp 1)] with c hc
    have hc1 : 1 ≤ c := le_trans (by linarith [Real.exp_one_gt_d9]) hc
    have hc0 : 0 < c := zero_lt_one.trans_le hc1
    have hcomp := one_sub_regularizedUpperGamma_nat_le hj1 hlp.le
    have hcomp_le : 1 - Real.upperIncompleteGamma (j : ℝ) ((rate : ℝ) * Real.pi) /
        Real.Gamma (j : ℝ) ≤ 1 := by
      have hpos : 0 ≤ Real.upperIncompleteGamma (j : ℝ) ((rate : ℝ) * Real.pi) /
          Real.Gamma (j : ℝ) :=
        div_nonneg (Real.upperIncompleteGamma_nonneg _ _) hγ_pos.le
      linarith
    have hlog_nn : 0 ≤ Real.logb 2 (1 + 1 / c) := by
      rw [Real.logb]
      exact div_nonneg (Real.log_nonneg (by linarith [one_div_nonneg.mpr hc0.le])) hlog2.le
    have hlog_le : Real.logb 2 (1 + 1 / c) ≤ c⁻¹ / Real.log 2 := by
      rw [Real.logb]
      refine div_le_div_of_nonneg_right ?_ hlog2.le
      simpa [one_div] using Real.log_le_sub_one_of_pos (add_pos zero_lt_one (one_div_pos.mpr hc0))
    have hlog_c_ge : 1 ≤ Real.log c := by
      rw [← Real.log_exp 1]
      exact Real.log_le_log (Real.exp_pos 1) hc
    have hc_inv_le : c⁻¹ ≤ Real.log c * c⁻¹ :=
      le_mul_of_one_le_left (inv_nonneg.mpr hc0.le) hlog_c_ge
    have hδ3_nn : 0 ≤ δ₃ c := mul_nonneg hlog_nn hcomp.1
    rw [Real.norm_of_nonneg hδ3_nn, Real.norm_of_nonneg (mul_nonneg (Real.log_nonneg hc1)
      (inv_nonneg.mpr hc0.le))]
    calc
      δ₃ c ≤ Real.logb 2 (1 + 1 / c) * 1 := mul_le_mul_of_nonneg_left hcomp_le hlog_nn
      _ ≤ c⁻¹ / Real.log 2 := by rw [mul_one]; exact hlog_le
      _ ≤ (Real.log 2)⁻¹ * (Real.log c * c⁻¹) := by
        rw [div_eq_inv_mul]
        exact mul_le_mul_of_nonneg_left hc_inv_le (inv_nonneg.mpr hlog2.le)
  · refine IsBigO.of_bound (Real.log 2)⁻¹ ?_
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with c hc1
    have hI2_nn := (snrIntegralI2_le_log_one_add_expectation hPPP hrate u₀ hc1 hα hj1).1
    have hE_nn : 0 ≤ ∫ ω, (linkSNR c α (kthNearestDist (N ω) u₀ j))⁻¹ ∂P :=
      integral_nonneg fun _ ↦ (inv_pos.mpr (linkSNR_pos (zero_lt_one.trans_le hc1) α _)).le
    rw [Real.norm_of_nonneg (div_nonneg hI2_nn hlog2.le), Real.norm_of_nonneg hE_nn, div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_left
      (snrIntegralI2_le_expectation_inv_linkSNR hPPP hrate u₀ hc1 hα hj1)
      (inv_nonneg.mpr hlog2.le)

/-- General impossibility result for the unadjusted `j > 1` error term `δ_j` in
`\label{eq:approx_snr_thm}`: for every homogeneous planar PPP with `0 < rate` and
`(rate : ℝ) * π ≤ 1`, `0 < α`, and `2 ≤ j`, the error
`E[log₂(1 + SNR_j)] - (α / (2 ln 2)) * (ln ϕ + γ - H_{j-1})` converges as `c → ∞` to the
strictly negative constant `-α / (2 ln 2 * Γ(j)) * G_j(rate * π)`, and thus cannot be written
as a sum of four functions satisfying the four `O(...)` bounds printed in
`3.capacity_outage_analysis.tex` line 125. -/
theorem not_paper_delta_gt_one {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {N : Ω → Measure (EuclideanSpace ℝ (Fin 2))} {rate : ℝ≥0}
    (hPPP : TauCeti.Probability.IsPoissonRandomMeasure P N ((rate : ℝ≥0∞) • volume))
    (hrate : 0 < rate) (hlp1 : (rate : ℝ) * Real.pi ≤ 1) (u₀ : EuclideanSpace ℝ (Fin 2))
    {α : ℝ} (hα : 0 < α) {j : ℕ} (hj : 2 ≤ j) :
    ¬ ∃ r₁ r₂ r₃ r₄ : ℝ → ℝ,
      (∀ᶠ c : ℝ in atTop,
        (∫ ω, Real.logb 2 (1 + linkSNR c α (kthNearestDist (N ω) u₀ j)) ∂P) -
            α / (2 * Real.log 2) *
              (Real.log (snrScalePhi (rate : ℝ) c α) + Real.eulerMascheroniConstant -
                (harmonic (j - 1) : ℝ)) =
          r₁ c + r₂ c + r₃ c + r₄ c) ∧
      r₁ =O[atTop] (fun c : ℝ ↦ c ^ (-(2 * (j : ℝ) / α)) *
        Real.log (snrScalePhi (rate : ℝ) c α)) ∧
      r₂ =O[atTop] (fun c : ℝ ↦ (Real.Gamma (j : ℝ))⁻¹ * c ^ (-(2 * (j : ℝ) / α)) *
        (snrScalePhi (rate : ℝ) c α) ^ (-(j : ℝ))) ∧
      r₃ =O[atTop] (fun c : ℝ ↦ Real.log c * c⁻¹) ∧
      r₄ =O[atTop] (fun c : ℝ ↦ ∫ ω, (linkSNR c α (kthNearestDist (N ω) u₀ j))⁻¹ ∂P) := by
  have hrate_pos : 0 < (rate : ℝ) := by exact_mod_cast hrate
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hj1 : 1 ≤ j := le_trans (by decide : 1 ≤ 2) hj
  have hj_pos : 0 < (j : ℝ) := by exact_mod_cast hj1
  have hγ_pos : 0 < Real.Gamma (j : ℝ) := Real.Gamma_pos_of_pos hj_pos
  have hlp : 0 < (rate : ℝ) * Real.pi := mul_pos hrate_pos Real.pi_pos
  have hphi_atTop : Tendsto (fun c : ℝ ↦ snrScalePhi (rate : ℝ) c α) atTop atTop := by
    simp_rw [snrScalePhi_apply]
    exact Filter.Tendsto.const_mul_atTop hlp (tendsto_rpow_atTop (div_pos two_pos hα))
  have ht1 : Tendsto (fun c : ℝ ↦ c ^ (-(2 * (j : ℝ) / α)) *
      Real.log (snrScalePhi (rate : ℝ) c α)) atTop (𝓝 0) := by
    have hp : 0 < 2 * (j : ℝ) / α := by positivity
    have ht_neg : Tendsto (fun c : ℝ ↦ c ^ (-(2 * (j : ℝ) / α))) atTop (𝓝 0) :=
      tendsto_rpow_neg_atTop hp
    have ht_log := (isLittleO_log_rpow_atTop hp).tendsto_div_nhds_zero
    have heq : (fun c : ℝ ↦ c ^ (-(2 * (j : ℝ) / α)) *
          Real.log (snrScalePhi (rate : ℝ) c α)) =ᶠ[atTop]
        (fun c : ℝ ↦ Real.log ((rate : ℝ) * Real.pi) * c ^ (-(2 * (j : ℝ) / α)) +
          2 / α * (Real.log c / c ^ (2 * (j : ℝ) / α))) := by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with c hc
      rw [snrScalePhi_apply, Real.log_mul hlp.ne' (Real.rpow_pos_of_pos hc _).ne',
        Real.log_rpow hc, Real.rpow_neg hc.le, div_eq_mul_inv]
      ring
    refine Tendsto.congr' heq.symm ?_
    simpa only [mul_zero, add_zero] using (ht_neg.const_mul _).add (ht_log.const_mul (2 / α))
  have ht2 : Tendsto (fun c : ℝ ↦ (Real.Gamma (j : ℝ))⁻¹ * c ^ (-(2 * (j : ℝ) / α)) *
      (snrScalePhi (rate : ℝ) c α) ^ (-(j : ℝ))) atTop (𝓝 0) := by
    have h1 : Tendsto (fun c : ℝ ↦ (Real.Gamma (j : ℝ))⁻¹ * c ^ (-(2 * (j : ℝ) / α)))
        atTop (𝓝 0) := by
      simpa only [mul_zero] using (tendsto_rpow_neg_atTop (by positivity :
        0 < 2 * (j : ℝ) / α)).const_mul (Real.Gamma (j : ℝ))⁻¹
    have h2 : Tendsto (fun c : ℝ ↦ (snrScalePhi (rate : ℝ) c α) ^ (-(j : ℝ))) atTop (𝓝 0) :=
      (tendsto_rpow_neg_atTop hj_pos).comp hphi_atTop
    simpa only [mul_zero] using h1.mul h2
  have ht3 : Tendsto (fun c : ℝ ↦ Real.log c * c⁻¹) atTop (𝓝 0) := by
    have ht := (isLittleO_log_rpow_atTop zero_lt_one).tendsto_div_nhds_zero
    refine ht.congr' ?_
    filter_upwards with c
    rw [Real.rpow_one, div_eq_mul_inv]
  have ht4 : Tendsto (fun c : ℝ ↦ ∫ ω, (linkSNR c α (kthNearestDist (N ω) u₀ j))⁻¹ ∂P)
      atTop (𝓝 0) := by
    have heq : (fun c : ℝ ↦ ∫ ω, (linkSNR c α (kthNearestDist (N ω) u₀ j))⁻¹ ∂P) =ᶠ[atTop]
        (fun c : ℝ ↦ c⁻¹ * invSnrMomentFactor (rate : ℝ) α j) := by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with c hc
      exact integral_inv_linkSNR hPPP hrate u₀ hc hα hj1
    refine Tendsto.congr' heq.symm ?_
    simpa only [zero_mul] using tendsto_inv_atTop_zero.mul_const (invSnrMomentFactor (rate : ℝ) α j)
  obtain ⟨δ₁, δ₂, δ₃, δ₄, hsplit, _, hδ12, hδ3, hδ4⟩ :=
    expectation_log_snr_gt_one_asymp hPPP hrate u₀ hα hj
  let bias : ℝ := -(α / (2 * Real.log 2 * Real.Gamma (j : ℝ)) *
    Real.geddesIncompleteGammaSeries j ((rate : ℝ) * Real.pi))
  have htrue_lim : Tendsto (fun c : ℝ ↦
      (∫ ω, Real.logb 2 (1 + linkSNR c α (kthNearestDist (N ω) u₀ j)) ∂P) -
        α / (2 * Real.log 2) *
          (Real.log (snrScalePhi (rate : ℝ) c α) + Real.eulerMascheroniConstant -
            (harmonic (j - 1) : ℝ))) atTop (𝓝 bias) := by
    have heq : (fun c : ℝ ↦ bias + ((δ₁ c + δ₂ c) + δ₃ c + δ₄ c)) =ᶠ[atTop]
        (fun c : ℝ ↦
          (∫ ω, Real.logb 2 (1 + linkSNR c α (kthNearestDist (N ω) u₀ j)) ∂P) -
            α / (2 * Real.log 2) *
              (Real.log (snrScalePhi (rate : ℝ) c α) + Real.eulerMascheroniConstant -
                (harmonic (j - 1) : ℝ))) := by
      filter_upwards [eventually_ge_atTop (1 : ℝ)] with c hc
      dsimp only [bias]
      linarith [hsplit hc]
    refine Tendsto.congr' heq ?_
    have hrem : Tendsto (fun c : ℝ ↦ (δ₁ c + δ₂ c) + δ₃ c + δ₄ c) atTop (𝓝 0) := by
      simpa only [add_zero] using
        ((hδ12.trans_tendsto ht2).add (hδ3.trans_tendsto ht3)).add (hδ4.trans_tendsto ht4)
    simpa only [add_zero] using tendsto_const_nhds.add hrem
  rintro ⟨r₁, r₂, r₃, r₄, hr_eq, hr1, hr2, hr3, hr4⟩
  have hr_lim : Tendsto (fun c : ℝ ↦
      (∫ ω, Real.logb 2 (1 + linkSNR c α (kthNearestDist (N ω) u₀ j)) ∂P) -
        α / (2 * Real.log 2) *
          (Real.log (snrScalePhi (rate : ℝ) c α) + Real.eulerMascheroniConstant -
            (harmonic (j - 1) : ℝ))) atTop (𝓝 0) := by
    refine Tendsto.congr' (hr_eq.mono fun _ h ↦ h.symm) ?_
    simpa only [add_zero] using (((hr1.trans_tendsto ht1).add (hr2.trans_tendsto ht2)).add
      (hr3.trans_tendsto ht3)).add (hr4.trans_tendsto ht4)
  have hbias_zero : bias = 0 := tendsto_nhds_unique htrue_lim hr_lim
  have hG_pos := geddesIncompleteGammaSeries_pos_of_pos_le_one hj1 hlp hlp1
  have hbias_neg : bias < 0 := by
    dsimp only [bias]
    exact neg_lt_zero.mpr (mul_pos (div_pos hα (mul_pos (mul_pos two_pos hlog2) hγ_pos)) hG_pos)
  exact hbias_neg.ne hbias_zero

/-- Concrete standing-parameter counterexample (`planarPoissonLaw (1 / 100)`, `u₀ = 0`, `α = 2`,
`j = 2`, where `lbs * π < 1`) witnessing that the unadjusted error term `δ_j` printed in
Theorem 1 (`\label{eq:approx_snr_thm}`) cannot satisfy the four `O(...)` bounds as `c → ∞`. -/
theorem not_isBigO_expectation_log_snr_paper_delta :
    ¬ ∃ r₁ r₂ r₃ r₄ : ℝ → ℝ,
      (∀ᶠ c : ℝ in atTop,
        (∫ μ, Real.logb 2 (1 + linkSNR c 2 (kthNearestDist μ 0 2))
            ∂planarPoissonLaw (1 / 100)) -
            (2 : ℝ) / (2 * Real.log 2) *
              (Real.log (snrScalePhi ((1 / 100 : ℝ≥0) : ℝ) c 2) +
                Real.eulerMascheroniConstant - (harmonic (2 - 1) : ℝ)) =
          r₁ c + r₂ c + r₃ c + r₄ c) ∧
      r₁ =O[atTop] (fun c : ℝ ↦ c ^ (-(2 * (2 : ℝ) / 2)) *
        Real.log (snrScalePhi ((1 / 100 : ℝ≥0) : ℝ) c 2)) ∧
      r₂ =O[atTop] (fun c : ℝ ↦ (Real.Gamma ((2 : ℕ) : ℝ))⁻¹ * c ^ (-(2 * (2 : ℝ) / 2)) *
        (snrScalePhi ((1 / 100 : ℝ≥0) : ℝ) c 2) ^ (-(2 : ℝ))) ∧
      r₃ =O[atTop] (fun c : ℝ ↦ Real.log c * c⁻¹) ∧
      r₄ =O[atTop] (fun c : ℝ ↦
        ∫ μ, (linkSNR c 2 (kthNearestDist μ 0 2))⁻¹ ∂planarPoissonLaw (1 / 100)) :=
  not_paper_delta_gt_one (isPoissonRandomMeasure_planarPoissonLaw (1 / 100)) (by norm_num)
    (by show ((1 / 100 : ℝ≥0) : ℝ) * Real.pi ≤ 1; norm_num; linarith [Real.pi_lt_four])
    0 two_pos (le_refl 2)

end Papers.arxiv_2104_09823

end
