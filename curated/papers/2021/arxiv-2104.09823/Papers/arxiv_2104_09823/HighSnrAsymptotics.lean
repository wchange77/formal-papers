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

public import Papers.arxiv_2104_09823.SnrExpectation

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Appendix A Erlang Expansion, Geddes Evaluation, and `₂F₂` Asymptotics for `I₃`

This module formalizes the first part of Appendix A-A of Weedage, Stegehuis, and Bayhan,
*Impact of Multi-connectivity on Channel Capacity and Outage Probability in Wireless Networks*
(`arXiv:2104.09823v1`), covering the finite-sum Erlang identity for `Γ(j, x)` and small-`x`
remainder estimates, the exact Geddes-series evaluation of `I₃`, the `₂F₂` hypergeometric
representation and Volkmer–Wood asymptotic decay, and the repaired high-SNR `I₃` expansion for
`j ≥ 1`.

## Main declarations

* `upperIncompleteGamma_nat_eq_erlang`, `one_sub_regularizedUpperGamma_nat_le`,
  `regularizedUpperGamma_nat_sub_two_term_bounds`: exact Erlang representation of `Γ(j, x)` and
  quantitative small-`x` remainder estimates.
* `log_snrScalePhi_sub_log_mul_pi`: logarithmic scale-factor identity
  `ln ϕ - ln(lbs * π) = (2 / α) * ln c`.
* `snrIntegralI3_eq_geddes`, `snrIntegralI3_eq_tsum`, `snrIntegralI3_ne_paper_I3exact`: repaired
  Geddes-series evaluation of `I₃` and standing-parameter counterexample to the sign inversion in
  `\label{eq:I3exact}`.
* `hypergeometric2F2Diag`, `summable_hypergeometric2F2DiagTerm`,
  `geddesIncompleteGammaSeries_eq_hypergeometric2F2Diag`, `hypergeometric2F2Diag_eq_deriv`,
  `hypergeometric2F2Diag_isBigO`, `snrIntegralI3_sub_main_isBigO`: `₂F₂({j, j}, {1 + j, 1 + j}, -ϕ)`
  identity, Volkmer–Wood tail decay, and repaired high-SNR decomposition of `I₃` for `j ≥ 1`.

## Source correspondence

* `7.appendix.tex`: Section A (`\label{eq:approximation_gamma}` through
  `\label{eq:I_3_approximation_kgeq1}`, lines 80-130).

## Formalization Notes

* Statement discrepancy in `7.appendix.tex`, lines 96-97 (`\label{eq:I3exact}`): the signs of the
  `(lbs * π) ^ (j + i)` and `ϕ ^ (j + i)` Geddes series are inverted (`G_j(lbs * π) - G_j(ϕ)`
  instead of `G_j(ϕ) - G_j(lbs * π)`), propagated from the line-47 sign slip. Line 103 also
  carries a `-` sign and an extra `Γ(j)` denominator factor before line 105 restores `+` and one
  `Γ(j)`. Formalized in `snrIntegralI3_eq_tsum` and `snrIntegralI3_ne_paper_I3exact`.
-/

public section

noncomputable section

namespace Papers.arxiv_2104_09823

open Asymptotics Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Topology

/-! ### Erlang Incomplete-Gamma Expansion and Small-Argument Bounds -/

/-- Exact finite-sum Erlang identity for `Γ(j, x)` at integer shape `1 ≤ j` and `0 ≤ x`
(`\label{eq:approximation_gamma}`). -/
theorem upperIncompleteGamma_nat_eq_erlang {j : ℕ} (hj : 1 ≤ j) {x : ℝ} (hx : 0 ≤ x) :
    Real.upperIncompleteGamma (j : ℝ) x =
      Real.Gamma (j : ℝ) * Real.exp (-x) *
        ∑ i ∈ Finset.range j, x ^ i / (i.factorial : ℝ) := by
  have hj_pos : 0 < (j : ℝ) := by exact_mod_cast hj
  have hreg := Real.regularizedUpperGamma_natCast (by omega : j ≠ 0) hx
  rw [Real.regularizedUpperGamma_of_pos_left hj_pos,
    div_eq_iff (Real.Gamma_pos_of_pos hj_pos).ne'] at hreg
  rw [hreg]
  ring

/-- Exact complement tail bound `0 ≤ 1 - Γ(j, x) / Γ(j) ≤ x ^ j / j!` for `1 ≤ j` and `0 ≤ x`. -/
theorem one_sub_regularizedUpperGamma_nat_le {j : ℕ} (hj : 1 ≤ j) {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ 1 - Real.upperIncompleteGamma (j : ℝ) x / Real.Gamma (j : ℝ) ∧
      1 - Real.upperIncompleteGamma (j : ℝ) x / Real.Gamma (j : ℝ) ≤
        x ^ j / (j.factorial : ℝ) := by
  have hj_pos : 0 < (j : ℝ) := by exact_mod_cast hj
  have hγ_pos : 0 < Real.Gamma (j : ℝ) := Real.Gamma_pos_of_pos hj_pos
  rw [← Real.regularizedUpperGamma_of_pos_left hj_pos, Real.regularizedUpperGamma_eq_one_sub hj_pos]
  have h1 : 1 - (1 - TauCeti.regularizedGamma (j : ℝ) x) =
      TauCeti.regularizedGamma (j : ℝ) x := by ring
  rw [h1]
  refine ⟨TauCeti.regularizedGamma_nonneg (j : ℝ) x, ?_⟩
  rw [TauCeti.regularizedGamma_eq_div, TauCeti.lowerIncompleteGamma_eq_integral hx]
  have hint1 : IntervalIntegrable (fun t : ℝ ↦ t ^ ((j : ℝ) - 1) * Real.exp (-t)) volume 0 x :=
    TauCeti.intervalIntegrable_rpow_mul_exp_neg (by linarith : (-1 : ℝ) < (j : ℝ) - 1) 0 x
  have hint2 : IntervalIntegrable (fun t : ℝ ↦ t ^ ((j : ℝ) - 1)) volume 0 x :=
    intervalIntegral.intervalIntegrable_rpow' (by linarith : (-1 : ℝ) < (j : ℝ) - 1)
  have hmono : ∫ t in (0 : ℝ)..x, t ^ ((j : ℝ) - 1) * Real.exp (-t) ≤
      ∫ t in (0 : ℝ)..x, t ^ ((j : ℝ) - 1) := by
    refine intervalIntegral.integral_mono_on hx hint1 hint2 fun t ht ↦ ?_
    have hexp : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [ht.1])
    exact mul_le_of_le_one_right (Real.rpow_nonneg ht.1 _) hexp
  have hrpow_int : ∫ t in (0 : ℝ)..x, t ^ ((j : ℝ) - 1) = x ^ j / (j : ℝ) := by
    rw [integral_rpow (Or.inl (by linarith : (-1 : ℝ) < (j : ℝ) - 1)), sub_add_cancel,
      Real.zero_rpow hj_pos.ne', sub_zero, Real.rpow_natCast]
  rw [hrpow_int] at hmono
  have hdiv : (∫ t in (0 : ℝ)..x, t ^ ((j : ℝ) - 1) * Real.exp (-t)) / Real.Gamma (j : ℝ) ≤
      (x ^ j / (j : ℝ)) / Real.Gamma (j : ℝ) := div_le_div_of_nonneg_right hmono hγ_pos.le
  refine hdiv.trans_eq ?_
  have hfac : (j.factorial : ℝ) = (j : ℝ) * Real.Gamma (j : ℝ) := by
    have hm := Nat.mul_factorial_pred (by omega : j ≠ 0)
    have hγm : Real.Gamma (j : ℝ) = ((j - 1).factorial : ℝ) := by
      have hj1 : ((j - 1 + 1 : ℕ) : ℝ) = (j : ℝ) := by exact_mod_cast Nat.sub_add_cancel hj
      rw [← hj1, Nat.cast_add_one, Real.Gamma_nat_eq_factorial]
    rw [hγm]
    exact_mod_cast hm.symm
  rw [hfac, div_div]

/-- Two-term Erlang truncation bounds on `[0, 1]` for `2 ≤ j`:
`0 ≤ Γ(j, x) / Γ(j) - exp (-x) * (1 + x) ≤ x ^ 2` (`7.appendix.tex`, lines 102 and 144). -/
theorem regularizedUpperGamma_nat_sub_two_term_bounds {j : ℕ} (hj : 2 ≤ j) {x : ℝ}
    (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    0 ≤ Real.upperIncompleteGamma (j : ℝ) x / Real.Gamma (j : ℝ) -
        Real.exp (-x) * (1 + x) ∧
      Real.upperIncompleteGamma (j : ℝ) x / Real.Gamma (j : ℝ) -
          Real.exp (-x) * (1 + x) ≤ x ^ 2 := by
  have hj1 : 1 ≤ j := le_trans (by decide : 1 ≤ 2) hj
  have hj_pos : 0 < (j : ℝ) := by exact_mod_cast hj1
  rw [upperIncompleteGamma_nat_eq_erlang hj1 hx0, mul_assoc,
    mul_div_cancel_left₀ _ (Real.Gamma_pos_of_pos hj_pos).ne']
  have hsplit : ∑ i ∈ Finset.range j, x ^ i / (i.factorial : ℝ) =
      (1 + x) + ∑ i ∈ Finset.Ico 2 j, x ^ i / (i.factorial : ℝ) := by
    have hsub : Finset.range 2 ⊆ Finset.range j := Finset.range_mono hj
    rw [← Finset.sum_sdiff hsub]
    have hdiff : Finset.range j \ Finset.range 2 = Finset.Ico 2 j := by
      ext i; simp only [Finset.mem_sdiff, Finset.mem_range, Finset.mem_Ico]; omega
    rw [hdiff, add_comm, Finset.sum_range_succ, Finset.sum_range_one]
    norm_num
  rw [hsplit, mul_add, add_sub_cancel_left]
  refine ⟨mul_nonneg (Real.exp_nonneg _)
    (Finset.sum_nonneg fun i _ ↦ div_nonneg (pow_nonneg hx0 i) (by positivity)), ?_⟩
  have hexp_tail : ∑ i ∈ Finset.Ico 2 j, x ^ i / (i.factorial : ℝ) ≤ x ^ 2 := by
    have hterm_le : ∀ i ∈ Finset.Ico 2 j,
        x ^ i / (i.factorial : ℝ) ≤ x ^ 2 * ((1 : ℝ) / (i.factorial : ℝ)) := by
      intro i hi
      have hi2 : 2 ≤ i := (Finset.mem_Ico.mp hi).1
      have hpow : x ^ i ≤ x ^ 2 := pow_le_pow_of_le_one hx0 hx1 hi2
      rw [mul_one_div]
      exact div_le_div_of_nonneg_right hpow (by positivity)
    have hsum_tail := Finset.sum_le_sum hterm_le
    rw [← Finset.mul_sum] at hsum_tail
    have hsub2 : Finset.range 2 ⊆ Finset.range j := Finset.range_mono hj
    have hfac_sum : (∑ i ∈ Finset.Ico 2 j, (1 : ℝ) / (i.factorial : ℝ)) ≤ Real.exp 1 - 2 := by
      have hdiff : Finset.range j \ Finset.range 2 = Finset.Ico 2 j := by
        ext i; simp only [Finset.mem_sdiff, Finset.mem_range, Finset.mem_Ico]; omega
      have hfull : ∑ i ∈ Finset.range j, (1 : ℝ) / (i.factorial : ℝ) =
          2 + ∑ i ∈ Finset.Ico 2 j, (1 : ℝ) / (i.factorial : ℝ) := by
        rw [← Finset.sum_sdiff hsub2, hdiff, add_comm, Finset.sum_range_succ, Finset.sum_range_one]
        norm_num
      have hexp := Real.sum_le_exp_of_nonneg zero_le_one j
      have hpow1 : ∀ i ∈ Finset.range j, (1 : ℝ) ^ i / (i.factorial : ℝ) =
          (1 : ℝ) / (i.factorial : ℝ) := fun i _ ↦ by rw [one_pow]
      rw [Finset.sum_congr rfl hpow1] at hexp
      linarith
    have he1 : Real.exp 1 - 2 ≤ 1 := by linarith [Real.exp_one_lt_d9]
    calc
      ∑ i ∈ Finset.Ico 2 j, x ^ i / (i.factorial : ℝ)
        ≤ x ^ 2 * ∑ i ∈ Finset.Ico 2 j, (1 : ℝ) / (i.factorial : ℝ) := hsum_tail
      _ ≤ x ^ 2 * 1 := mul_le_mul_of_nonneg_left (hfac_sum.trans he1) (sq_nonneg x)
      _ = x ^ 2 := mul_one _
  have hexp_le1 : Real.exp (-x) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hx0)
  calc
    Real.exp (-x) * ∑ i ∈ Finset.Ico 2 j, x ^ i / (i.factorial : ℝ)
      ≤ 1 * x ^ 2 := mul_le_mul hexp_le1 hexp_tail
        (Finset.sum_nonneg fun i _ ↦ div_nonneg (pow_nonneg hx0 i) (by positivity)) zero_le_one
    _ = x ^ 2 := one_mul _

/-! ### Exact Geddes-Series Evaluation of `I₃` and Sign-Inversion Erratum -/

/-- Logarithmic difference `ln(ϕ) - ln(lbs * π) = (2 / α) * ln c` for `0 < lbs`, `0 < c`. -/
theorem log_snrScalePhi_sub_log_mul_pi {lbs c : ℝ} (hlbs : 0 < lbs) (hc : 0 < c) (α : ℝ) :
    Real.log (snrScalePhi lbs c α) - Real.log (lbs * Real.pi) = 2 / α * Real.log c := by
  have hlp : 0 < lbs * Real.pi := mul_pos hlbs Real.pi_pos
  rw [snrScalePhi_apply, Real.log_mul hlp.ne' (Real.rpow_pos_of_pos hc _).ne',
    Real.log_rpow hc]
  ring

/-- Repaired exact Geddes-series identity for `I₃` (`\label{eq:I3exact}`): for `0 < lbs`,
`1 ≤ c`, `0 < α`, and `1 ≤ j`,
`I₃ = ln c * (exp (-(lbs * π)) * ∑_{i < j} (lbs * π)^i / i! - 1)`
`+ α / (2 Γ(j)) * (G_j(ϕ) - G_j(lbs * π))`. -/
theorem snrIntegralI3_eq_geddes {lbs c α : ℝ} (hlbs : 0 < lbs) (hc : 1 ≤ c) (hα : 0 < α)
    {j : ℕ} (hj : 1 ≤ j) :
    snrIntegralI3 lbs c α j =
      Real.log c *
          (Real.exp (-(lbs * Real.pi)) *
              ∑ i ∈ Finset.range j, (lbs * Real.pi) ^ i / (i.factorial : ℝ) - 1) +
        α / (2 * Real.Gamma (j : ℝ)) *
          (Real.geddesIncompleteGammaSeries j (snrScalePhi lbs c α) -
            Real.geddesIncompleteGammaSeries j (lbs * Real.pi)) := by
  have hc0 : 0 < c := lt_of_lt_of_le zero_lt_one hc
  let φ := snrScalePhi lbs c α
  have hφ : 0 < φ := snrScalePhi_pos hlbs hc0 α
  have hlp : 0 < lbs * Real.pi := mul_pos hlbs Real.pi_pos
  have hj_pos : 0 < (j : ℝ) := by exact_mod_cast hj
  have hγ_ne : Real.Gamma (j : ℝ) ≠ 0 := (Real.Gamma_pos_of_pos hj_pos).ne'
  rw [snrIntegralI3_eq hlbs hc hα hj]
  have hderiv_sub :
      deriv (fun a : ℝ ↦ Real.upperIncompleteGamma a (lbs * Real.pi) -
          Real.upperIncompleteGamma a φ) (j : ℝ) =
        deriv (fun a : ℝ ↦ Real.upperIncompleteGamma a (lbs * Real.pi)) (j : ℝ) -
          deriv (fun a : ℝ ↦ Real.upperIncompleteGamma a φ) (j : ℝ) :=
    deriv_sub (Real.differentiableAt_upperIncompleteGamma_left (j : ℝ) hlp)
      (Real.differentiableAt_upperIncompleteGamma_left (j : ℝ) hφ)
  rw [hderiv_sub, Real.deriv_upperIncompleteGamma_nat_left hj hlp,
    Real.deriv_upperIncompleteGamma_nat_left hj hφ,
    upperIncompleteGamma_nat_eq_erlang hj hlp.le]
  have hlog_diff : Real.log φ - Real.log (lbs * Real.pi) = 2 / α * Real.log c :=
    log_snrScalePhi_sub_log_mul_pi hlbs hc0 α
  have hinner : Real.log φ *
        (Real.Gamma (j : ℝ) * Real.exp (-(lbs * Real.pi)) *
            ∑ i ∈ Finset.range j, (lbs * Real.pi) ^ i / (i.factorial : ℝ) -
          Real.upperIncompleteGamma (j : ℝ) φ) -
      ((Real.log (lbs * Real.pi) *
          (Real.Gamma (j : ℝ) * Real.exp (-(lbs * Real.pi)) *
            ∑ i ∈ Finset.range j, (lbs * Real.pi) ^ i / (i.factorial : ℝ)) -
        Real.Gamma (j : ℝ) *
          (Real.log (lbs * Real.pi) + Real.eulerMascheroniConstant - (harmonic (j - 1) : ℝ)) +
        Real.geddesIncompleteGammaSeries j (lbs * Real.pi)) -
      (Real.log φ * Real.upperIncompleteGamma (j : ℝ) φ -
        Real.Gamma (j : ℝ) *
          (Real.log φ + Real.eulerMascheroniConstant - (harmonic (j - 1) : ℝ)) +
        Real.geddesIncompleteGammaSeries j φ)) =
      (Real.log φ - Real.log (lbs * Real.pi)) * Real.Gamma (j : ℝ) *
          (Real.exp (-(lbs * Real.pi)) *
            ∑ i ∈ Finset.range j, (lbs * Real.pi) ^ i / (i.factorial : ℝ) - 1) +
        (Real.geddesIncompleteGammaSeries j φ -
          Real.geddesIncompleteGammaSeries j (lbs * Real.pi)) := by ring
  rw [hinner, hlog_diff]
  dsimp only [φ]
  field_simp [hα.ne', hγ_ne]

/-- Repaired combined infinite-series form of `I₃` (`\label{eq:I3exact}`, `7.appendix.tex`
line 97). -/
theorem snrIntegralI3_eq_tsum {lbs c α : ℝ} (hlbs : 0 < lbs) (hc : 1 ≤ c) (hα : 0 < α)
    {j : ℕ} (hj : 1 ≤ j) :
    snrIntegralI3 lbs c α j =
      Real.log c *
          (Real.exp (-(lbs * Real.pi)) *
              ∑ i ∈ Finset.range j, (lbs * Real.pi) ^ i / (i.factorial : ℝ) - 1) +
        α / (2 * Real.Gamma (j : ℝ)) *
          ∑' i : ℕ, (-1 : ℝ) ^ i *
            ((snrScalePhi lbs c α) ^ (j + i) - (lbs * Real.pi) ^ (j + i)) /
            ((i.factorial : ℝ) * ((j + i : ℕ) : ℝ) ^ 2) := by
  rw [snrIntegralI3_eq_geddes hlbs hc hα hj, Real.geddesIncompleteGammaSeries_apply,
    Real.geddesIncompleteGammaSeries_apply,
    ← (Real.summable_geddesIncompleteGammaTerm hj (snrScalePhi lbs c α)).tsum_sub
      (Real.summable_geddesIncompleteGammaTerm hj (lbs * Real.pi))]
  congr 2
  refine tsum_congr fun i ↦ ?_
  rw [Real.geddesIncompleteGammaTerm_apply, Real.geddesIncompleteGammaTerm_apply]
  ring

/-- Standing-parameter counterexample (`lbs = 1 / 100`, `c = 100`, `α = 2`, `j = 1`, where
`lbs * π < 1 < ϕ`) showing that the sign-inverted series printed in `\label{eq:I3exact}`
(`7.appendix.tex`, lines 96-97) strictly differs from `snrIntegralI3 (1 / 100) 100 2 1`. -/
theorem snrIntegralI3_ne_paper_I3exact :
    snrIntegralI3 (1 / 100) 100 2 1 ≠
      Real.log 100 *
          (Real.exp (-((1 / 100 : ℝ) * Real.pi)) *
              ∑ i ∈ Finset.range 1, ((1 / 100 : ℝ) * Real.pi) ^ i / (i.factorial : ℝ) - 1) +
        (2 : ℝ) / (2 * Real.Gamma ((1 : ℕ) : ℝ)) *
          ∑' i : ℕ, (-1 : ℝ) ^ i *
            (((1 / 100 : ℝ) * Real.pi) ^ (1 + i) - (snrScalePhi (1 / 100) 100 2) ^ (1 + i)) /
            ((i.factorial : ℝ) * ((1 + i : ℕ) : ℝ) ^ 2) := by
  have htsum_eq :
      (∑' i : ℕ, (-1 : ℝ) ^ i *
          (((1 / 100 : ℝ) * Real.pi) ^ (1 + i) - (snrScalePhi (1 / 100) 100 2) ^ (1 + i)) /
          ((i.factorial : ℝ) * ((1 + i : ℕ) : ℝ) ^ 2)) =
        Real.geddesIncompleteGammaSeries 1 ((1 / 100 : ℝ) * Real.pi) -
          Real.geddesIncompleteGammaSeries 1 (snrScalePhi (1 / 100) 100 2) := by
    rw [Real.geddesIncompleteGammaSeries_apply, Real.geddesIncompleteGammaSeries_apply,
      ← (Real.summable_geddesIncompleteGammaTerm (le_refl 1) _).tsum_sub
        (Real.summable_geddesIncompleteGammaTerm (le_refl 1) _)]
    refine tsum_congr fun i ↦ ?_
    rw [Real.geddesIncompleteGammaTerm_apply, Real.geddesIncompleteGammaTerm_apply]
    ring
  rw [snrIntegralI3_eq_geddes (by norm_num) (by norm_num) two_pos (le_refl 1), htsum_eq]
  have hφ_eq : snrScalePhi (1 / 100) 100 2 = Real.pi := by
    rw [snrScalePhi_apply, show (2 : ℝ) / 2 = 1 by norm_num, Real.rpow_one]
    ring
  have hlp0 : 0 ≤ (1 / 100 : ℝ) * Real.pi := by positivity
  have hlp1 : (1 / 100 : ℝ) * Real.pi ≤ 1 := by linarith [Real.pi_lt_four]
  have hG_lp : Real.geddesIncompleteGammaSeries 1 ((1 / 100 : ℝ) * Real.pi) ≤ 1 / 25 := by
    have h1 := le_trans (le_abs_self _)
      (Real.abs_geddesIncompleteGammaSeries_le (le_refl 1) hlp0 hlp1)
    rw [pow_one, Nat.cast_one, one_pow, div_one] at h1
    linarith [Real.pi_lt_four]
  have hG_φ : 1 < Real.geddesIncompleteGammaSeries 1 (snrScalePhi (1 / 100) 100 2) := by
    rw [hφ_eq]
    have hsub := Real.geddesIncompleteGammaSeries_sub_nonneg (le_refl 1) Real.pi_pos
    rw [Nat.cast_one, Real.Gamma_one, one_mul, Nat.sub_self, harmonic_zero, Rat.cast_zero,
      sub_zero] at hsub
    have he_lt_pi : Real.exp 1 < Real.pi := by linarith [Real.exp_one_lt_d9, Real.pi_gt_three]
    have hlog_pi : 1 < Real.log Real.pi := by
      rw [← Real.log_exp 1]
      exact Real.log_lt_log (Real.exp_pos 1) he_lt_pi
    have hγ := Real.one_half_lt_eulerMascheroniConstant
    linarith
  have hγ1 : Real.Gamma ((1 : ℕ) : ℝ) = 1 := by simp
  intro heq
  rw [hγ1] at heq
  linarith

/-! ### Hypergeometric `₂F₂` Representation and High-SNR `I₃` Asymptotic -/

/-- Generalized hypergeometric series `₂F₂({j, j}, {1 + j, 1 + j}, x) =
∑' i : ℕ, (j / (j + i)) ^ 2 * x ^ i / i!` (`\label{eq:I3_approximation_kgreater1}`). -/
def hypergeometric2F2Diag (j : ℕ) (x : ℝ) : ℝ :=
  ∑' i : ℕ, (((j : ℝ) / ((j + i : ℕ) : ℝ)) ^ 2) * x ^ i / (i.factorial : ℝ)

lemma hypergeometric2F2Diag_def :
    hypergeometric2F2Diag = fun (j : ℕ) x ↦
      ∑' i : ℕ, (((j : ℝ) / ((j + i : ℕ) : ℝ)) ^ 2) * x ^ i / (i.factorial : ℝ) := by rfl

@[simp, grind =]
lemma hypergeometric2F2Diag_apply (j : ℕ) (x : ℝ) :
    hypergeometric2F2Diag j x =
      ∑' i : ℕ, (((j : ℝ) / ((j + i : ℕ) : ℝ)) ^ 2) * x ^ i / (i.factorial : ℝ) := by rfl

/-- Termwise summability of `hypergeometric2F2Diag j x` for every `j : ℕ` and `x : ℝ`. -/
theorem summable_hypergeometric2F2DiagTerm (j : ℕ) (x : ℝ) :
    Summable fun i : ℕ ↦ (((j : ℝ) / ((j + i : ℕ) : ℝ)) ^ 2) * x ^ i / (i.factorial : ℝ) := by
  refine Summable.of_norm_bounded (Real.summable_pow_div_factorial |x|) fun i ↦ ?_
  rw [Real.norm_eq_abs, abs_div, abs_mul, abs_pow,
    abs_of_nonneg (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)), abs_pow, Nat.abs_cast]
  have hrat : ((j : ℝ) / ((j + i : ℕ) : ℝ)) ^ 2 ≤ 1 := by
    by_cases h0 : j + i = 0
    · have hj0 : j = 0 := by omega
      simp [hj0]
    · have hle : (j : ℝ) ≤ ((j + i : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_right j i
      have hpos : 0 < ((j + i : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero h0)
      exact pow_le_one₀ (by positivity) ((div_le_one hpos).mpr hle)
  exact div_le_div_of_nonneg_right (mul_le_of_le_one_left (pow_nonneg (abs_nonneg x) i) hrat)
    (by positivity)

/-- Exact identification `(x ^ j / j ^ 2) * ₂F₂({j, j}, {1 + j, 1 + j}, -x) = G_j(x)` for `1 ≤ j`
(`\label{eq:I3_approximation_kgreater1}`). -/
theorem geddesIncompleteGammaSeries_eq_hypergeometric2F2Diag {j : ℕ} (hj : 1 ≤ j) (x : ℝ) :
    Real.geddesIncompleteGammaSeries j x =
      x ^ j / (j : ℝ) ^ 2 * hypergeometric2F2Diag j (-x) := by
  have hj_ne : (j : ℝ) ≠ 0 := (Nat.cast_pos.mpr hj).ne'
  rw [Real.geddesIncompleteGammaSeries_apply, hypergeometric2F2Diag_apply, ← tsum_mul_left]
  refine tsum_congr fun i ↦ ?_
  rw [Real.geddesIncompleteGammaTerm_apply, neg_eq_neg_one_mul x, mul_pow, pow_add]
  have hji_ne : ((j + i : ℕ) : ℝ) ≠ 0 := (Nat.cast_pos.mpr (by omega)).ne'
  field_simp [hj_ne, hji_ne]

/-- Exact parameter-derivative / Meijer-G identity for `₂F₂({j, j}, {1 + j, 1 + j}, -φ)`
(`\label{eq:Hypergeometric_approximation}`, `7.appendix.tex` line 110). -/
theorem hypergeometric2F2Diag_eq_deriv {j : ℕ} (hj : 1 ≤ j) {φ : ℝ} (hφ : 0 < φ) :
    hypergeometric2F2Diag j (-φ) =
      (j : ℝ) ^ 2 / φ ^ j *
        (Real.Gamma (j : ℝ) *
            (Real.log φ + Real.eulerMascheroniConstant - (harmonic (j - 1) : ℝ)) +
          (deriv (fun a : ℝ ↦ Real.upperIncompleteGamma a φ) (j : ℝ) -
            Real.log φ * Real.upperIncompleteGamma (j : ℝ) φ)) := by
  have hged := geddesIncompleteGammaSeries_eq_hypergeometric2F2Diag hj φ
  have hj_ne : (j : ℝ) ≠ 0 := (Nat.cast_pos.mpr hj).ne'
  have hφj : φ ^ j ≠ 0 := (pow_pos hφ j).ne'
  have hsub := Real.geddesIncompleteGammaSeries_sub_eq_deriv_sub hj hφ
  have hge_eq : φ ^ j / (j : ℝ) ^ 2 * hypergeometric2F2Diag j (-φ) =
      Real.Gamma (j : ℝ) *
          (Real.log φ + Real.eulerMascheroniConstant - (harmonic (j - 1) : ℝ)) +
        (deriv (fun a : ℝ ↦ Real.upperIncompleteGamma a φ) (j : ℝ) -
          Real.log φ * Real.upperIncompleteGamma (j : ℝ) φ) := by linarith
  calc
    hypergeometric2F2Diag j (-φ)
      = (j : ℝ) ^ 2 / φ ^ j * (φ ^ j / (j : ℝ) ^ 2 * hypergeometric2F2Diag j (-φ)) := by
          field_simp [hj_ne, hφj]
    _ = _ := by rw [hge_eq]

/-- Volkmer–Wood asymptotic approximation of `₂F₂({j, j}, {1 + j, 1 + j}, -φ)`
(`\label{eq:Hypergeometric_approximation}`, `7.appendix.tex` line 116):
`₂F₂({j, j}, {1 + j, 1 + j}, -φ) - (j² Γ(j) / φ^j) (ln φ + γ - H_{j-1}) = O(j² φ^{-2j})`
as `φ → ∞`. -/
theorem hypergeometric2F2Diag_isBigO {j : ℕ} (hj : 1 ≤ j) :
    (fun φ : ℝ ↦ hypergeometric2F2Diag j (-φ) -
        (j : ℝ) ^ 2 * Real.Gamma (j : ℝ) / φ ^ j *
          (Real.log φ + Real.eulerMascheroniConstant - (harmonic (j - 1) : ℝ)))
      =O[atTop] (fun φ : ℝ ↦ (j : ℝ) ^ 2 * φ ^ (-(2 * (j : ℝ)))) := by
  have hrem := Real.isBigO_geddesIncompleteGammaSeries_sub_atTop hj
  have hj_ne : (j : ℝ) ≠ 0 := (Nat.cast_pos.mpr hj).ne'
  have hscale : (fun φ : ℝ ↦ (j : ℝ) ^ 2 * φ ^ (-(j : ℝ))) =O[atTop]
      (fun φ : ℝ ↦ (j : ℝ) ^ 2 * φ ^ (-(j : ℝ))) := isBigO_refl _ _
  refine (hscale.mul hrem).congr' ?_ ?_
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with φ hφ
    rw [geddesIncompleteGammaSeries_eq_hypergeometric2F2Diag hj φ, Real.rpow_neg hφ.le,
      Real.rpow_natCast]
    field_simp [hj_ne, (pow_pos hφ j).ne']
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with φ hφ
    rw [mul_assoc ((j : ℝ) ^ 2), ← Real.rpow_add hφ]
    congr 2; ring

/-- Repaired high-SNR asymptotic approximation for `I₃` (`\label{eq:I_3_approximation_kgeq1}`,
`7.appendix.tex` lines 128-129), retaining the non-vanishing `-α / (2 Γ(j)) * G_j(lbs * π)`
residual term as `c → ∞`. -/
theorem snrIntegralI3_sub_main_isBigO {lbs α : ℝ} (hlbs : 0 < lbs) (hα : 0 < α) {j : ℕ}
    (hj : 1 ≤ j) :
    (fun c : ℝ ↦ snrIntegralI3 lbs c α j -
        (Real.log c *
            (Real.exp (-(lbs * Real.pi)) *
                ∑ i ∈ Finset.range j, (lbs * Real.pi) ^ i / (i.factorial : ℝ) - 1) +
          α / 2 *
            (Real.log (snrScalePhi lbs c α) + Real.eulerMascheroniConstant -
              (harmonic (j - 1) : ℝ)) -
          α / (2 * Real.Gamma (j : ℝ)) *
            Real.geddesIncompleteGammaSeries j (lbs * Real.pi)))
      =O[atTop] (fun c : ℝ ↦
        (Real.Gamma (j : ℝ))⁻¹ * c ^ (-(2 * (j : ℝ) / α)) *
          (snrScalePhi lbs c α) ^ (-(j : ℝ))) := by
  have hj_pos : 0 < (j : ℝ) := by exact_mod_cast hj
  have hγ_ne : Real.Gamma (j : ℝ) ≠ 0 := (Real.Gamma_pos_of_pos hj_pos).ne'
  have hlp : 0 < lbs * Real.pi := mul_pos hlbs Real.pi_pos
  have hphi_atTop : Tendsto (fun c : ℝ ↦ snrScalePhi lbs c α) atTop atTop := by
    simp_rw [snrScalePhi_apply]
    exact Filter.Tendsto.const_mul_atTop hlp (tendsto_rpow_atTop (div_pos two_pos hα))
  have hbig_φ : (fun φ : ℝ ↦ Real.geddesIncompleteGammaSeries j φ -
        Real.Gamma (j : ℝ) *
          (Real.log φ + Real.eulerMascheroniConstant - (harmonic (j - 1) : ℝ)))
      =O[atTop] (fun φ : ℝ ↦ φ ^ (-(2 * (j : ℝ)))) :=
    Real.isBigO_geddesIncompleteGammaSeries_sub_rpow_atTop hj (-(2 * (j : ℝ)))
  have hcomp := (hbig_φ.comp_tendsto hphi_atTop).const_mul_left (α / (2 * Real.Gamma (j : ℝ)))
  have hleft :
      (fun c : ℝ ↦ α / (2 * Real.Gamma (j : ℝ)) *
        (Real.geddesIncompleteGammaSeries j (snrScalePhi lbs c α) -
          Real.Gamma (j : ℝ) *
            (Real.log (snrScalePhi lbs c α) + Real.eulerMascheroniConstant -
              (harmonic (j - 1) : ℝ))))
      =ᶠ[atTop]
      (fun c : ℝ ↦ snrIntegralI3 lbs c α j -
        (Real.log c *
            (Real.exp (-(lbs * Real.pi)) *
                ∑ i ∈ Finset.range j, (lbs * Real.pi) ^ i / (i.factorial : ℝ) - 1) +
          α / 2 *
            (Real.log (snrScalePhi lbs c α) + Real.eulerMascheroniConstant -
              (harmonic (j - 1) : ℝ)) -
          α / (2 * Real.Gamma (j : ℝ)) *
            Real.geddesIncompleteGammaSeries j (lbs * Real.pi))) := by
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with c hc
    rw [snrIntegralI3_eq_geddes hlbs hc hα hj]
    field_simp [hγ_ne]
    ring
  have hscale :
      (fun c : ℝ ↦ (snrScalePhi lbs c α) ^ (-(2 * (j : ℝ)))) =O[atTop]
        (fun c : ℝ ↦
          (Real.Gamma (j : ℝ))⁻¹ * c ^ (-(2 * (j : ℝ) / α)) *
            (snrScalePhi lbs c α) ^ (-(j : ℝ))) := by
    refine IsBigO.of_bound |Real.Gamma (j : ℝ) * (lbs * Real.pi) ^ (-(j : ℝ))| ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with c hc
    have hφ : 0 < snrScalePhi lbs c α := snrScalePhi_pos hlbs hc α
    have hpow : (snrScalePhi lbs c α) ^ (-(j : ℝ)) =
        (lbs * Real.pi) ^ (-(j : ℝ)) * c ^ (-(2 * (j : ℝ) / α)) := by
      rw [snrScalePhi_apply, Real.mul_rpow hlp.le (Real.rpow_nonneg hc.le _),
        ← Real.rpow_mul hc.le]
      congr 1; congr 1; ring
    have heq : (snrScalePhi lbs c α) ^ (-(2 * (j : ℝ))) =
        Real.Gamma (j : ℝ) * (lbs * Real.pi) ^ (-(j : ℝ)) *
          ((Real.Gamma (j : ℝ))⁻¹ * c ^ (-(2 * (j : ℝ) / α)) *
            (snrScalePhi lbs c α) ^ (-(j : ℝ))) := by
      rw [show -(2 * (j : ℝ)) = -(j : ℝ) + -(j : ℝ) by ring, Real.rpow_add hφ]
      nth_rw 1 [hpow]
      field_simp [hγ_ne]
    rw [heq, norm_mul, Real.norm_eq_abs]
  exact (hcomp.congr' hleft EventuallyEq.rfl).trans hscale

end Papers.arxiv_2104_09823

end
