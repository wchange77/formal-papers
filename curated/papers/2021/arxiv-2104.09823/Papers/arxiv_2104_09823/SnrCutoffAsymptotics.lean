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

public import Papers.arxiv_2104_09823.HighSnrAsymptotics

import PaperLib.Analysis.SpecialFunctions.IncompleteGammaTail
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Appendix A `j = 1` Integral, Cutoff Atom `R`, and Low-SNR Tail `I₁`

This module formalizes the second part of Appendix A-A of Weedage, Stegehuis, and Bayhan,
*Impact of Multi-connectivity on Channel Capacity and Outage Probability in Wireless Networks*
(`arXiv:2104.09823v1`), covering the `j = 1` exponential-integral reduction of `I₃`, exact
cancellation between `I₃ / ln 2` and the point mass `R`, high-SNR bounds on `R`, and the
low-SNR integral tail `I₁`.

## Main declarations

* `upperIncompleteGamma_zero_left_eq_expIntegralE1`, `geddesIncompleteGammaSeries_one_eq`,
  `snrIntegralI3_one_eq_expIntegralE1`, `abs_snrIntegralI3_one_sub_le`: exact and quantitative
  `j = 1` evaluation of `I₃`.
* `snrIntegralI3_div_log_two_add_snrAtomTermR_eq`, `snrAtomTermR_one_sub_le`,
  `snrAtomTermR_sub_two_term_le`: cutoff point-mass estimates and exact cancellation between
  `I₃ / ln 2` and `R`.
* `snrIntegralI1_le_prob_and_upperIncompleteGamma`, `snrIntegralI1_le_upperIncompleteGamma`,
  `snrIntegralI1_one_le`, `isBigO_snrIntegralI1_atTop`: upper bounds and exponential decay for
  `I₁`.

## Source correspondence

* `7.appendix.tex`: Section A (`\label{eq:I3_approximation_k1}`, `\label{eq:approximation_R}`,
  and `\label{eq:I1_approx}`, lines 133-149).
-/

public section

noncomputable section

namespace Papers.arxiv_2104_09823

open Asymptotics Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Topology

/-! ### Exact and Asymptotic `j = 1` Evaluation of `I₃` -/

/-- Exact identification `Γ(0, x) = E₁(x)` for `0 < x`. -/
theorem upperIncompleteGamma_zero_left_eq_expIntegralE1 {x : ℝ} (hx : 0 < x) :
    Real.upperIncompleteGamma 0 x = Real.expIntegralE1 x := by
  rw [Real.upperIncompleteGamma_eq_integral hx.le, Real.expIntegralE1_apply]
  refine setIntegral_congr_fun measurableSet_Ioi fun t (_ : x < t) ↦ ?_
  rw [show (0 : ℝ) - 1 = -1 by norm_num, Real.rpow_neg_one, inv_mul_eq_div]

/-- Exact Sweeney identity for the `j = 1` Geddes series:
`G₁(x) = ln x + γ + E₁(x)` for `0 < x`. -/
theorem geddesIncompleteGammaSeries_one_eq {x : ℝ} (hx : 0 < x) :
    Real.geddesIncompleteGammaSeries 1 x =
      Real.log x + Real.eulerMascheroniConstant + Real.expIntegralE1 x := by
  have h1 := Real.deriv_upperIncompleteGamma_nat_left (j := 1) le_rfl hx
  have h2 := Real.deriv_upperIncompleteGamma_one_sub_log_mul_eq hx
  rw [Nat.cast_one, Real.Gamma_one, one_mul, Nat.sub_self, harmonic_zero, Rat.cast_zero,
    sub_zero] at h1
  linarith

/-- Exact `j = 1` evaluation `I₃ = ln c * exp (-(lbs * π)) + α / 2 * (Γ(0, ϕ) - Γ(0, lbs * π))`
(`7.appendix.tex`, line 135). -/
theorem snrIntegralI3_one_eq_expIntegralE1 {lbs c α : ℝ} (hlbs : 0 < lbs) (hc : 1 ≤ c)
    (hα : 0 < α) :
    snrIntegralI3 lbs c α 1 =
      Real.log c * Real.exp (-(lbs * Real.pi)) +
        α / 2 *
          (Real.upperIncompleteGamma 0 (snrScalePhi lbs c α) -
            Real.upperIncompleteGamma 0 (lbs * Real.pi)) := by
  have hc0 : 0 < c := lt_of_lt_of_le zero_lt_one hc
  have hφ : 0 < snrScalePhi lbs c α := snrScalePhi_pos hlbs hc0 α
  have hlp : 0 < lbs * Real.pi := mul_pos hlbs Real.pi_pos
  rw [snrIntegralI3_eq_geddes hlbs hc hα (le_refl 1), Finset.sum_range_one, pow_zero,
    Nat.factorial_zero, Nat.cast_one, div_one, mul_one, Real.Gamma_one, mul_one,
    geddesIncompleteGammaSeries_one_eq hφ, geddesIncompleteGammaSeries_one_eq hlp,
    upperIncompleteGamma_zero_left_eq_expIntegralE1 hφ,
    upperIncompleteGamma_zero_left_eq_expIntegralE1 hlp]
  have hlog : Real.log (snrScalePhi lbs c α) - Real.log (lbs * Real.pi) = 2 / α * Real.log c :=
    log_snrScalePhi_sub_log_mul_pi hlbs hc0 α
  calc
    Real.log c * (Real.exp (-(lbs * Real.pi)) - 1) +
        α / 2 *
          (Real.log (snrScalePhi lbs c α) + Real.eulerMascheroniConstant +
              Real.expIntegralE1 (snrScalePhi lbs c α) -
            (Real.log (lbs * Real.pi) + Real.eulerMascheroniConstant +
              Real.expIntegralE1 (lbs * Real.pi)))
      = Real.log c * (Real.exp (-(lbs * Real.pi)) - 1) +
          α / 2 * (Real.log (snrScalePhi lbs c α) - Real.log (lbs * Real.pi)) +
          α / 2 * (Real.expIntegralE1 (snrScalePhi lbs c α) -
            Real.expIntegralE1 (lbs * Real.pi)) := by
        ring
    _ = Real.log c * (Real.exp (-(lbs * Real.pi)) - 1) +
          α / 2 * (2 / α * Real.log c) +
          α / 2 * (Real.expIntegralE1 (snrScalePhi lbs c α) -
            Real.expIntegralE1 (lbs * Real.pi)) := by
        rw [hlog]
    _ = Real.log c * Real.exp (-(lbs * Real.pi)) +
          α / 2 * (Real.expIntegralE1 (snrScalePhi lbs c α) -
            Real.expIntegralE1 (lbs * Real.pi)) := by
        field_simp [hα.ne']; ring

/-- Uniform quantitative asymptotic estimate for `j = 1` (`\label{eq:I3_approximation_k1}`):
whenever `0 < lbs`, `lbs * π ≤ 1`, `1 ≤ c`, and `0 < α`,
`|I₃ - (ln c * exp(-(lbs * π)) + α / 2 * (ln (lbs * π) + γ - lbs * π))|`
`≤ α / 2 * (ϕ⁻¹ + (lbs * π)² / 4)`. -/
theorem abs_snrIntegralI3_one_sub_le {lbs c α : ℝ} (hlbs : 0 < lbs) (hlp1 : lbs * Real.pi ≤ 1)
    (hc : 1 ≤ c) (hα : 0 < α) :
    |snrIntegralI3 lbs c α 1 -
        (Real.log c * Real.exp (-(lbs * Real.pi)) +
          α / 2 * (Real.log (lbs * Real.pi) + Real.eulerMascheroniConstant - lbs * Real.pi))| ≤
      α / 2 * ((snrScalePhi lbs c α)⁻¹ + (lbs * Real.pi) ^ 2 / 4) := by
  have hc0 : 0 < c := lt_of_lt_of_le zero_lt_one hc
  have hφ : 0 < snrScalePhi lbs c α := snrScalePhi_pos hlbs hc0 α
  have hlp : 0 < lbs * Real.pi := mul_pos hlbs Real.pi_pos
  rw [snrIntegralI3_one_eq_expIntegralE1 hlbs hc hα,
    upperIncompleteGamma_zero_left_eq_expIntegralE1 hφ,
    upperIncompleteGamma_zero_left_eq_expIntegralE1 hlp]
  have hG1 := geddesIncompleteGammaSeries_one_eq hlp
  have hdiff :
      Real.log c * Real.exp (-(lbs * Real.pi)) +
          α / 2 *
            (Real.expIntegralE1 (snrScalePhi lbs c α) - Real.expIntegralE1 (lbs * Real.pi)) -
        (Real.log c * Real.exp (-(lbs * Real.pi)) +
          α / 2 * (Real.log (lbs * Real.pi) + Real.eulerMascheroniConstant - lbs * Real.pi)) =
        α / 2 *
          (Real.expIntegralE1 (snrScalePhi lbs c α) -
            (Real.geddesIncompleteGammaSeries 1 (lbs * Real.pi) - lbs * Real.pi)) := by
    rw [hG1]; ring
  rw [hdiff, abs_mul, abs_of_pos (by positivity : 0 < α / 2)]
  have hE1_pos : 0 < Real.expIntegralE1 (snrScalePhi lbs c α) := Real.expIntegralE1_pos hφ
  have hexp_le1 : Real.exp (-(snrScalePhi lbs c α)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (neg_nonpos.mpr hφ.le)
  have hE1_le : |Real.expIntegralE1 (snrScalePhi lbs c α)| ≤ (snrScalePhi lbs c α)⁻¹ := by
    rw [abs_of_pos hE1_pos]
    refine (Real.expIntegralE1_le_exp_neg_div hφ).trans ?_
    rw [div_eq_mul_inv]
    exact mul_le_of_le_one_left (inv_nonneg.mpr hφ.le) hexp_le1
  have hG1_le : |Real.geddesIncompleteGammaSeries 1 (lbs * Real.pi) - lbs * Real.pi| ≤
      (lbs * Real.pi) ^ 2 / 4 :=
    Real.abs_geddesIncompleteGammaSeries_one_sub_le hlp.le hlp1
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  exact (abs_sub _ _).trans (add_le_add hE1_le hG1_le)

/-! ### Point Mass `R`, Cancellation with `I₃`, and Low-SNR Integral `I₁` -/

/-- Exact cancellation between `I₃ / ln 2` and the point mass `R` for every `1 ≤ j` (`0 < lbs`,
`1 ≤ c`, `0 < α`):
`I₃ / ln 2 + R = log₂(1 + 1 / c) * (1 - Γ(j, lbs * π) / Γ(j))`
`+ α / (2 ln 2 * Γ(j)) * (G_j(ϕ) - G_j(lbs * π))`. -/
theorem snrIntegralI3_div_log_two_add_snrAtomTermR_eq {lbs c α : ℝ} (hlbs : 0 < lbs) (hc : 1 ≤ c)
    (hα : 0 < α) {j : ℕ} (hj : 1 ≤ j) :
    snrIntegralI3 lbs c α j / Real.log 2 + snrAtomTermR lbs c j =
      Real.logb 2 (1 + 1 / c) *
          (1 - Real.upperIncompleteGamma (j : ℝ) (lbs * Real.pi) / Real.Gamma (j : ℝ)) +
        α / (2 * Real.log 2 * Real.Gamma (j : ℝ)) *
          (Real.geddesIncompleteGammaSeries j (snrScalePhi lbs c α) -
            Real.geddesIncompleteGammaSeries j (lbs * Real.pi)) := by
  have hc0 : 0 < c := lt_of_lt_of_le zero_lt_one hc
  have hlp : 0 ≤ lbs * Real.pi := mul_nonneg hlbs.le Real.pi_pos.le
  have hj_pos : 0 < (j : ℝ) := by exact_mod_cast hj
  have hγ_ne : Real.Gamma (j : ℝ) ≠ 0 := (Real.Gamma_pos_of_pos hj_pos).ne'
  have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
  have hlog_split : Real.logb 2 (1 + c) = Real.logb 2 c + Real.logb 2 (1 + 1 / c) := by
    have hmul : 1 + c = c * (1 + 1 / c) := by field_simp [hc0.ne']; ring
    rw [Real.logb, Real.logb, Real.logb, hmul,
      Real.log_mul hc0.ne' (by positivity : 0 < 1 + 1 / c).ne', add_div]
  rw [snrIntegralI3_eq_geddes hlbs hc hα hj, snrAtomTermR_apply, hlog_split,
    upperIncompleteGamma_nat_eq_erlang hj hlp, mul_assoc, mul_div_cancel_left₀ _ hγ_ne]
  simp only [Real.logb]
  field_simp [hlog2, hγ_ne]
  ring

/-- `j = 1` high-SNR bound on `R` (`\label{eq:approximation_R}`, `7.appendix.tex` line 143):
`|R - log₂ c * (1 - exp(-(lbs * π)))| ≤ ln c * c⁻¹ / ln 2` for `0 ≤ lbs` and `exp 1 ≤ c`. -/
theorem snrAtomTermR_one_sub_le {lbs c : ℝ} (hlbs : 0 ≤ lbs) (hc : Real.exp 1 ≤ c) :
    |snrAtomTermR lbs c 1 - Real.logb 2 c * (1 - Real.exp (-(lbs * Real.pi)))| ≤
      Real.log c * c⁻¹ / Real.log 2 := by
  have hc0 : 0 < c := lt_of_lt_of_le (Real.exp_pos 1) hc
  have hlp : 0 ≤ lbs * Real.pi := mul_nonneg hlbs Real.pi_pos.le
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  rw [snrAtomTermR_apply, Nat.cast_one, Real.upperIncompleteGamma_one_left hlp, Real.Gamma_one,
    div_one]
  have hlog_split : Real.logb 2 (1 + c) - Real.logb 2 c = Real.logb 2 (1 + 1 / c) := by
    have hmul : 1 + c = c * (1 + 1 / c) := by field_simp [hc0.ne']; ring
    rw [Real.logb, Real.logb, Real.logb, hmul,
      Real.log_mul hc0.ne' (by positivity : 0 < 1 + 1 / c).ne', add_div]
    ring
  rw [← sub_mul, hlog_split, abs_mul]
  have h1e_nn : 0 ≤ 1 - Real.exp (-(lbs * Real.pi)) :=
    sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hlp))
  have h1e_le : |1 - Real.exp (-(lbs * Real.pi))| ≤ 1 := by
    rw [abs_of_nonneg h1e_nn]; linarith [Real.exp_pos (-(lbs * Real.pi))]
  have hlog_nn : 0 ≤ Real.logb 2 (1 + 1 / c) := by
    rw [Real.logb]
    exact div_nonneg (Real.log_nonneg (by linarith [one_div_nonneg.mpr hc0.le])) hlog2.le
  have hlog_le : Real.logb 2 (1 + 1 / c) ≤ c⁻¹ / Real.log 2 := by
    rw [Real.logb]
    refine div_le_div_of_nonneg_right ?_ hlog2.le
    simpa [one_div] using Real.log_le_sub_one_of_pos (by positivity : 0 < 1 + 1 / c)
  have hlog_c_ge : 1 ≤ Real.log c := by
    rw [← Real.log_exp 1]
    exact Real.log_le_log (Real.exp_pos 1) hc
  have hc_inv_le : c⁻¹ ≤ Real.log c * c⁻¹ :=
    le_mul_of_one_le_left (inv_nonneg.mpr hc0.le) hlog_c_ge
  calc
    |Real.logb 2 (1 + 1 / c)| * |1 - Real.exp (-(lbs * Real.pi))|
      ≤ Real.logb 2 (1 + 1 / c) * 1 := by
        rw [abs_of_nonneg hlog_nn]
        exact mul_le_mul_of_nonneg_left h1e_le hlog_nn
    _ ≤ c⁻¹ / Real.log 2 := by rw [mul_one]; exact hlog_le
    _ ≤ Real.log c * c⁻¹ / Real.log 2 := div_le_div_of_nonneg_right hc_inv_le hlog2.le

/-- `j > 1` high-SNR bound on `R` (`\label{eq:approximation_R}`, `7.appendix.tex` line 144):
for `2 ≤ j`, `0 ≤ lbs`, `lbs * π ≤ 1`, and `exp 1 ≤ c`,
`|R - log₂ c * (1 - exp(-(lbs * π)) * (1 + lbs * π))|`
`≤ (lbs * π)^2 * log₂ c + ln c * c⁻¹ / ln 2`. -/
theorem snrAtomTermR_sub_two_term_le {j : ℕ} (hj : 2 ≤ j) {lbs c : ℝ} (hlbs : 0 ≤ lbs)
    (hlp1 : lbs * Real.pi ≤ 1) (hc : Real.exp 1 ≤ c) :
    |snrAtomTermR lbs c j -
        Real.logb 2 c * (1 - Real.exp (-(lbs * Real.pi)) * (1 + lbs * Real.pi))| ≤
      Real.logb 2 c * (lbs * Real.pi) ^ 2 + Real.log c * c⁻¹ / Real.log 2 := by
  have hc0 : 0 < c := lt_of_lt_of_le (Real.exp_pos 1) hc
  have hc1 : 1 ≤ c := le_trans (by linarith [Real.exp_one_gt_d9]) hc
  have hlp0 : 0 ≤ lbs * Real.pi := mul_nonneg hlbs Real.pi_pos.le
  have hj1 : 1 ≤ j := le_trans (by decide : 1 ≤ 2) hj
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlogb_c_nn : 0 ≤ Real.logb 2 c :=
    div_nonneg (Real.log_nonneg hc1) hlog2.le
  have hrem := regularizedUpperGamma_nat_sub_two_term_bounds hj hlp0 hlp1
  have hcomp := one_sub_regularizedUpperGamma_nat_le hj1 hlp0
  have hlog_split : Real.logb 2 (1 + c) = Real.logb 2 c + Real.logb 2 (1 + 1 / c) := by
    have hmul : 1 + c = c * (1 + 1 / c) := by field_simp [hc0.ne']; ring
    rw [Real.logb, Real.logb, Real.logb, hmul,
      Real.log_mul hc0.ne' (by positivity : 0 < 1 + 1 / c).ne', add_div]
  rw [snrAtomTermR_apply, hlog_split]
  have hrewrite :
      (Real.logb 2 c + Real.logb 2 (1 + 1 / c)) *
          (1 - Real.upperIncompleteGamma (j : ℝ) (lbs * Real.pi) / Real.Gamma (j : ℝ)) -
        Real.logb 2 c * (1 - Real.exp (-(lbs * Real.pi)) * (1 + lbs * Real.pi)) =
      -(Real.logb 2 c *
          (Real.upperIncompleteGamma (j : ℝ) (lbs * Real.pi) / Real.Gamma (j : ℝ) -
            Real.exp (-(lbs * Real.pi)) * (1 + lbs * Real.pi))) +
        Real.logb 2 (1 + 1 / c) *
          (1 - Real.upperIncompleteGamma (j : ℝ) (lbs * Real.pi) / Real.Gamma (j : ℝ)) := by
    ring
  rw [hrewrite]
  have h1 : |-(Real.logb 2 c *
        (Real.upperIncompleteGamma (j : ℝ) (lbs * Real.pi) / Real.Gamma (j : ℝ) -
          Real.exp (-(lbs * Real.pi)) * (1 + lbs * Real.pi)))| ≤
      Real.logb 2 c * (lbs * Real.pi) ^ 2 := by
    rw [abs_neg, abs_mul, abs_of_nonneg hlogb_c_nn, abs_of_nonneg hrem.1]
    exact mul_le_mul_of_nonneg_left hrem.2 hlogb_c_nn
  have h2 : |Real.logb 2 (1 + 1 / c) *
        (1 - Real.upperIncompleteGamma (j : ℝ) (lbs * Real.pi) / Real.Gamma (j : ℝ))| ≤
      Real.log c * c⁻¹ / Real.log 2 := by
    have hlog_nn : 0 ≤ Real.logb 2 (1 + 1 / c) := by
      rw [Real.logb]
      exact div_nonneg (Real.log_nonneg (by linarith [one_div_nonneg.mpr hc0.le])) hlog2.le
    have hlog_le : Real.logb 2 (1 + 1 / c) ≤ c⁻¹ / Real.log 2 := by
      rw [Real.logb]
      refine div_le_div_of_nonneg_right ?_ hlog2.le
      simpa [one_div] using Real.log_le_sub_one_of_pos (by positivity : 0 < 1 + 1 / c)
    have hlog_c_ge : 1 ≤ Real.log c := by
      rw [← Real.log_exp 1]
      exact Real.log_le_log (Real.exp_pos 1) hc
    have hc_inv_le : c⁻¹ ≤ Real.log c * c⁻¹ :=
      le_mul_of_one_le_left (inv_nonneg.mpr hc0.le) hlog_c_ge
    have hj_pos : 0 < (j : ℝ) := by exact_mod_cast hj1
    have hle1 : 1 - Real.upperIncompleteGamma (j : ℝ) (lbs * Real.pi) / Real.Gamma (j : ℝ) ≤ 1 := by
      have hpos : 0 ≤ Real.upperIncompleteGamma (j : ℝ) (lbs * Real.pi) / Real.Gamma (j : ℝ) :=
        div_nonneg (Real.upperIncompleteGamma_nonneg _ _) (Real.Gamma_pos_of_pos hj_pos).le
      linarith
    rw [abs_mul, abs_of_nonneg hlog_nn, abs_of_nonneg hcomp.1]
    calc
      Real.logb 2 (1 + 1 / c) *
          (1 - Real.upperIncompleteGamma (j : ℝ) (lbs * Real.pi) / Real.Gamma (j : ℝ))
        ≤ Real.logb 2 (1 + 1 / c) * 1 := mul_le_mul_of_nonneg_left hle1 hlog_nn
      _ ≤ c⁻¹ / Real.log 2 := by rw [mul_one]; exact hlog_le
      _ ≤ Real.log c * c⁻¹ / Real.log 2 := div_le_div_of_nonneg_right hc_inv_le hlog2.le
  exact (abs_add_le _ _).trans (add_le_add h1 h2)

/-- Low-SNR integral upper bound (`\label{eq:I1_approx}`):
`0 ≤ I₁ ≤ ln(2) * Γ(j, ϕ) / Γ(j)` for `0 < lbs`, `1 ≤ c`, `0 < α`, `1 ≤ j`, and when `1 < c`
also `Γ(j, ϕ) / Γ(j) = P(SNR_j ≤ 1)`. -/
theorem snrIntegralI1_le_prob_and_upperIncompleteGamma {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {N : Ω → Measure (EuclideanSpace ℝ (Fin 2))} {rate : ℝ≥0}
    (hPPP : TauCeti.Probability.IsPoissonRandomMeasure P N ((rate : ℝ≥0∞) • volume))
    (hrate : 0 < rate) (u₀ : EuclideanSpace ℝ (Fin 2)) {c α : ℝ} (hc : 1 < c) (hα : 0 < α)
    {j : ℕ} (hj : 1 ≤ j) :
    0 ≤ snrIntegralI1 (rate : ℝ) c α j ∧
      snrIntegralI1 (rate : ℝ) c α j ≤
        Real.log 2 * P.real {ω | linkSNR c α (kthNearestDist (N ω) u₀ j) ≤ 1} ∧
      P.real {ω | linkSNR c α (kthNearestDist (N ω) u₀ j) ≤ 1} =
        Real.upperIncompleteGamma (j : ℝ) (snrScalePhi (rate : ℝ) c α) / Real.Gamma (j : ℝ) := by
  have hc0 : 0 < c := zero_lt_one.trans hc
  have hrate_pos : 0 < (rate : ℝ) := by exact_mod_cast hrate
  have hcdf := linkSNR_cdf_of_lt hPPP hrate u₀ hc0 hα hj zero_lt_one hc
  rw [Real.one_rpow, mul_one] at hcdf
  have hcdf_int := integral_snrContPdf_Ioc hrate_pos hc0 hα hj zero_lt_one hc.le
  rw [Real.one_rpow, mul_one] at hcdf_int
  refine ⟨?_, ?_, hcdf⟩
  · rw [snrIntegralI1_apply]
    refine setIntegral_nonneg measurableSet_Ioc fun x hx ↦ ?_
    exact mul_nonneg (Real.log_nonneg (by linarith [hx.1]))
      (snrContPdf_nonneg hrate_pos.le hc0 hα hj x)
  · rw [hcdf, snrIntegralI1_apply, ← hcdf_int, ← integral_const_mul]
    have hint1 : IntegrableOn (fun x : ℝ ↦ Real.log (1 + x) * snrContPdf (rate : ℝ) c α j x)
        (Ioc 0 1) := by
      refine ((integrable_snrContPdf hrate_pos hc0 hα hj).integrableOn.const_mul
        (Real.log 2)).mono' ?_ ?_
      · exact (((measurable_const.add measurable_id).log).mul
          (measurable_snrContPdf _ _ _ _)).aestronglyMeasurable
      · filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
        have hln0 : 0 ≤ Real.log (1 + x) := Real.log_nonneg (by linarith [hx.1])
        have hln2 : Real.log (1 + x) ≤ Real.log 2 :=
          Real.log_le_log (by linarith [hx.1]) (by linarith [hx.2])
        have hpdf0 := snrContPdf_nonneg hrate_pos.le hc0 hα hj x
        rw [Real.norm_of_nonneg (mul_nonneg hln0 hpdf0)]
        exact mul_le_mul_of_nonneg_right hln2 hpdf0
    have hint2 : IntegrableOn (fun x : ℝ ↦ Real.log 2 * snrContPdf (rate : ℝ) c α j x) (Ioc 0 1) :=
      (integrable_snrContPdf hrate_pos hc0 hα hj).integrableOn.const_mul (Real.log 2)
    refine setIntegral_mono_on hint1 hint2 measurableSet_Ioc fun x hx ↦ ?_
    exact mul_le_mul_of_nonneg_right (Real.log_le_log (by linarith [hx.1]) (by linarith [hx.2]))
      (snrContPdf_nonneg hrate_pos.le hc0 hα hj x)

/-- Nonnegative and incomplete-gamma upper bound for `I₁` valid for all `1 ≤ c`. -/
theorem snrIntegralI1_le_upperIncompleteGamma {lbs c α : ℝ} (hlbs : 0 < lbs) (hc : 1 ≤ c)
    (hα : 0 < α) {j : ℕ} (hj : 1 ≤ j) :
    0 ≤ snrIntegralI1 lbs c α j ∧
      snrIntegralI1 lbs c α j ≤
        Real.log 2 *
          (Real.upperIncompleteGamma (j : ℝ) (snrScalePhi lbs c α) / Real.Gamma (j : ℝ)) := by
  have hc0 : 0 < c := lt_of_lt_of_le zero_lt_one hc
  have hcdf_int := integral_snrContPdf_Ioc hlbs hc0 hα hj zero_lt_one hc
  rw [Real.one_rpow, mul_one] at hcdf_int
  refine ⟨?_, ?_⟩
  · rw [snrIntegralI1_apply]
    refine setIntegral_nonneg measurableSet_Ioc fun x hx ↦ ?_
    exact mul_nonneg (Real.log_nonneg (by linarith [hx.1])) (snrContPdf_nonneg hlbs.le hc0 hα hj x)
  · rw [snrIntegralI1_apply, ← hcdf_int, ← integral_const_mul]
    have hint1 : IntegrableOn (fun x : ℝ ↦ Real.log (1 + x) * snrContPdf lbs c α j x)
        (Ioc 0 1) := by
      refine ((integrable_snrContPdf hlbs hc0 hα hj).integrableOn.const_mul
        (Real.log 2)).mono' ?_ ?_
      · exact (((measurable_const.add measurable_id).log).mul
          (measurable_snrContPdf _ _ _ _)).aestronglyMeasurable
      · filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
        have hln0 : 0 ≤ Real.log (1 + x) := Real.log_nonneg (by linarith [hx.1])
        have hln2 : Real.log (1 + x) ≤ Real.log 2 :=
          Real.log_le_log (by linarith [hx.1]) (by linarith [hx.2])
        have hpdf0 := snrContPdf_nonneg hlbs.le hc0 hα hj x
        rw [Real.norm_of_nonneg (mul_nonneg hln0 hpdf0)]
        exact mul_le_mul_of_nonneg_right hln2 hpdf0
    refine setIntegral_mono_on hint1
      ((integrable_snrContPdf hlbs hc0 hα hj).integrableOn.const_mul (Real.log 2))
      measurableSet_Ioc fun x hx ↦ ?_
    exact mul_le_mul_of_nonneg_right (Real.log_le_log (by linarith [hx.1]) (by linarith [hx.2]))
      (snrContPdf_nonneg hlbs.le hc0 hα hj x)

/-- Quantitative `j = 1` bound `I₁ ≤ ln 2 * ϕ⁻¹` for all `0 < lbs`, `1 ≤ c`, `0 < α`. -/
theorem snrIntegralI1_one_le {lbs c α : ℝ} (hlbs : 0 < lbs) (hc : 1 ≤ c) (hα : 0 < α) :
    snrIntegralI1 lbs c α 1 ≤ Real.log 2 * (snrScalePhi lbs c α)⁻¹ := by
  have hc0 : 0 < c := lt_of_lt_of_le zero_lt_one hc
  have hφ : 0 < snrScalePhi lbs c α := snrScalePhi_pos hlbs hc0 α
  have h := (snrIntegralI1_le_upperIncompleteGamma hlbs hc hα (le_refl 1)).2
  rw [Nat.cast_one, Real.upperIncompleteGamma_one_left hφ.le, Real.Gamma_one, div_one] at h
  have hexp_inv : Real.exp (-(snrScalePhi lbs c α)) ≤ (snrScalePhi lbs c α)⁻¹ := by
    rw [Real.exp_neg]
    exact inv_anti₀ hφ (by linarith [Real.add_one_le_exp (snrScalePhi lbs c α)])
  exact h.trans (mul_le_mul_of_nonneg_left hexp_inv (Real.log_pos one_lt_two).le)

/-- Exponential high-SNR decay `I₁ = O(exp (-ϕ) * ϕ ^ j)` as `c → ∞` (`\label{eq:I1_approx}`). -/
theorem isBigO_snrIntegralI1_atTop {lbs α : ℝ} (hlbs : 0 < lbs) (hα : 0 < α) {j : ℕ}
    (hj : 1 ≤ j) :
    (fun c : ℝ ↦ snrIntegralI1 lbs c α j) =O[atTop]
      (fun c : ℝ ↦ Real.exp (-snrScalePhi lbs c α) * (snrScalePhi lbs c α) ^ j) := by
  have hlp : 0 < lbs * Real.pi := mul_pos hlbs Real.pi_pos
  have hj_pos : 0 < (j : ℝ) := by exact_mod_cast hj
  have hγ_pos : 0 < Real.Gamma (j : ℝ) := Real.Gamma_pos_of_pos hj_pos
  have hphi_atTop : Tendsto (fun c : ℝ ↦ snrScalePhi lbs c α) atTop atTop := by
    simp_rw [snrScalePhi_apply]
    exact Filter.Tendsto.const_mul_atTop hlp (tendsto_rpow_atTop (div_pos two_pos hα))
  refine IsBigO.of_bound (Real.log 2 * ((j : ℝ) / Real.Gamma (j : ℝ))) ?_
  filter_upwards [eventually_ge_atTop (1 : ℝ),
    hphi_atTop.eventually (eventually_ge_atTop (max (j : ℝ) 1))] with c hc1 hφ_max
  have hφ_ge_j : (j : ℝ) ≤ snrScalePhi lbs c α := (le_max_left _ _).trans hφ_max
  have hφ_ge_1 : 1 ≤ snrScalePhi lbs c α := (le_max_right _ _).trans hφ_max
  have hφ_pos : 0 < snrScalePhi lbs c α := lt_of_lt_of_le zero_lt_one hφ_ge_1
  obtain ⟨h0, h1⟩ := snrIntegralI1_le_upperIncompleteGamma hlbs hc1 hα hj
  have hgab := Real.upperIncompleteGamma_le_mul_rpow_mul_exp (by exact_mod_cast hj) hφ_ge_j
  have hrpow_le : (snrScalePhi lbs c α) ^ ((j : ℝ) - 1) ≤ (snrScalePhi lbs c α) ^ j := by
    rw [← Real.rpow_natCast (snrScalePhi lbs c α) j]
    exact Real.rpow_le_rpow_of_exponent_le hφ_ge_1 (by linarith)
  rw [Real.norm_of_nonneg h0,
    Real.norm_of_nonneg (mul_nonneg (Real.exp_nonneg _) (pow_nonneg hφ_pos.le j))]
  calc
    snrIntegralI1 lbs c α j
      ≤ Real.log 2 *
          (Real.upperIncompleteGamma (j : ℝ) (snrScalePhi lbs c α) / Real.Gamma (j : ℝ)) := h1
    _ ≤ Real.log 2 *
          ((j : ℝ) * (snrScalePhi lbs c α) ^ ((j : ℝ) - 1) *
            Real.exp (-snrScalePhi lbs c α) / Real.Gamma (j : ℝ)) := by
        gcongr
    _ ≤ Real.log 2 *
          ((j : ℝ) * (snrScalePhi lbs c α) ^ j * Real.exp (-snrScalePhi lbs c α) /
            Real.Gamma (j : ℝ)) := by
        gcongr
    _ = Real.log 2 * ((j : ℝ) / Real.Gamma (j : ℝ)) *
          (Real.exp (-snrScalePhi lbs c α) * (snrScalePhi lbs c α) ^ j) := by ring

end Papers.arxiv_2104_09823

end
