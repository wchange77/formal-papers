module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dor Tsur, Carol Xuan Long, Claudio Mayrink
   Verdun, Hsiang Hsu, Chen-Fu Chen, Haim Permuter, Sajani Vithana, Flavio P. Calmon,
   "HeavyWater and SimplexWater: Distortion-Free LLM Watermarks for Low-Entropy Next-Token
   Predictions", arXiv:2506.06409 (v1), https://arxiv.org/abs/2506.06409v1. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_06409.HeavyWaterSubexponential

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Data.Fin.Tuple.Sort

/-!
# HeavyWater Shifted-DKW Analytic Estimates for Finite-$k$ Detection Bounds

This module provides the elementary calculus, mean-value DKW shift, and shifted-index telescoping
estimates used in `Papers.arxiv_2506_06409.HeavyWaterNonAsymptotic` to prove the unconditional
finite-$k$ Remark 1 bound (`thm:detection-lb`, `appendix.tex:919-953`) across the entire parameter
region $\delta, \delta' \in (0, 1)$, $\delta_{\mathrm{ks}} \in (0, 1]$ with
$0 < 1 - \lambda - \eta_k(\delta_{\mathrm{ks}})$.

## Main declarations

- `dkwRadius_sub_ge`: mean-value lower bound on the DKW radius shift
  $\eta_k(a) - \eta_k(b) \ge (b - a) / (2.36 \sqrt{k})$ for $0 < a \le b \le 1$.
- `shifted_ks_event_bound`: deterministic shifted-index telescoping reduction showing that when
  $\eta_0 - \eta_1 \ge 1/k$, the fractional $(r+1)$-th order-statistic boundary term is absorbed
  by the quantile shift.
- `regime1_caseC_bound` and `regime2_caseC_bound`: boundary-regime analytic inequalities closing
  the small-shift case $\eta_0 - \eta_1 < 1/k$ for $\delta < 1/2$ and $\delta \ge 1/2$
  respectively.
-/

@[expose] public section

namespace Papers.arxiv_2506_06409

open scoped BigOperators ENNReal NNReal ProbabilityTheory Topology
open MeasureTheory ProbabilityTheory Set TauCeti

/-! ### Elementary logarithmic and DKW radius shift bounds -/

section DKWCalculus

lemma sq_mul_log_div_le {c x : ℝ} (hc : 2 ≤ c) (hx0 : 0 < x) (hx1 : x ≤ 1) :
    x ^ 2 * Real.log (c / x) ≤ Real.log c := by
  let φ : ℝ → ℝ := fun t ↦ t ^ 2 * Real.log (c / t)
  have hφ : ∀ t ∈ Icc x 1, HasDerivAt φ (t * (2 * Real.log (c / t) - 1)) t := fun t ht ↦ by
    have ht0 : 0 < t := hx0.trans_le ht.1
    have hlog : HasDerivAt (fun s : ℝ ↦ Real.log (c / s)) (-t⁻¹) t := by
      have h1 : HasDerivAt (fun s : ℝ ↦ c / s) (-c / t ^ 2) t := by
        simpa [div_eq_mul_inv] using (hasDerivAt_inv ht0.ne').const_mul c
      convert h1.log (by positivity) using 1
      field_simp
    have hsq : HasDerivAt (fun s : ℝ ↦ s ^ 2) (2 * t) t := by
      convert (hasDerivAt_id' t).pow 2 using 1; ring
    convert hsq.mul hlog using 1
    field_simp; ring
  have hmono : MonotoneOn φ (Icc x 1) :=
    monotoneOn_of_deriv_nonneg (convex_Icc x 1)
      (fun t ht ↦ (hφ t ht).continuousAt.continuousWithinAt)
      (fun t ht ↦ by
        rw [interior_Icc] at ht
        exact (hφ t (Ioo_subset_Icc_self ht)).differentiableAt.differentiableWithinAt)
      fun t ht ↦ by
        rw [interior_Icc] at ht
        rw [(hφ t (Ioo_subset_Icc_self ht)).deriv]
        have ht0 : 0 < t := hx0.trans ht.1
        have hge2 : (2 : ℝ) ≤ c / t := (le_div_iff₀ ht0).mpr (by nlinarith [ht.2])
        have hlog2 : (1 / 2 : ℝ) < Real.log (c / t) := by
          have := Real.log_le_log zero_lt_two hge2
          linarith [Real.log_two_gt_d9]
        nlinarith
  have hle := hmono (left_mem_Icc.mpr hx1) (right_mem_Icc.mpr hx1) hx1
  simpa [φ] using hle

lemma mul_log_div_le_of_three_le {c x : ℝ} (hc : 3 ≤ c) (hx0 : 0 < x) (hx1 : x ≤ 1) :
    x * Real.log (c / x) ≤ Real.log c := by
  let ψ : ℝ → ℝ := fun t ↦ t * Real.log (c / t)
  have hψ : ∀ t ∈ Icc x 1, HasDerivAt ψ (Real.log (c / t) - 1) t := fun t ht ↦ by
    have ht0 : 0 < t := hx0.trans_le ht.1
    have hlog : HasDerivAt (fun s : ℝ ↦ Real.log (c / s)) (-t⁻¹) t := by
      have h1 : HasDerivAt (fun s : ℝ ↦ c / s) (-c / t ^ 2) t := by
        simpa [div_eq_mul_inv] using (hasDerivAt_inv ht0.ne').const_mul c
      convert h1.log (by positivity) using 1
      field_simp
    convert (hasDerivAt_id' t).mul hlog using 1
    field_simp; ring
  have hlog3 : (1 : ℝ) < Real.log 3 := by
    have h32 : 1 / 3 ≤ Real.log (3 / 2 : ℝ) := by
      have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2 / 3)
      rw [show Real.log (2 / 3 : ℝ) = -Real.log (3 / 2 : ℝ) by
        rw [← Real.log_inv, inv_div]] at h
      linarith
    have hmul : Real.log 3 = Real.log 2 + Real.log (3 / 2 : ℝ) := by
      rw [← Real.log_mul (by norm_num) (by norm_num)]; norm_num
    linarith [Real.log_two_gt_d9]
  have hmono : MonotoneOn ψ (Icc x 1) :=
    monotoneOn_of_deriv_nonneg (convex_Icc x 1)
      (fun t ht ↦ (hψ t ht).continuousAt.continuousWithinAt)
      (fun t ht ↦ by
        rw [interior_Icc] at ht
        exact (hψ t (Ioo_subset_Icc_self ht)).differentiableAt.differentiableWithinAt)
      fun t ht ↦ by
        rw [interior_Icc] at ht
        rw [(hψ t (Ioo_subset_Icc_self ht)).deriv]
        have ht0 : 0 < t := hx0.trans ht.1
        have hge3 : (3 : ℝ) ≤ c / t := (le_div_iff₀ ht0).mpr (by nlinarith [ht.2])
        linarith [Real.log_le_log (by norm_num) hge3]
  have hle := hmono (left_mem_Icc.mpr hx1) (right_mem_Icc.mpr hx1) hx1
  simpa [ψ] using hle

lemma mul_log_two_div_le {x : ℝ} (hx0 : 0 < x) : x * Real.log (2 / x) ≤ 4 / 5 := by
  have hsplit : Real.log (2 / x) = Real.log (5 / 2 : ℝ) + Real.log ((4 / 5 : ℝ) / x) := by
    rw [← Real.log_mul (by norm_num) (by positivity)]
    congr 1; ring
  have h52 : Real.log (5 / 2 : ℝ) ≤ 0.944 := by
    have hmul : Real.log (5 / 2 : ℝ) = Real.log 2 + Real.log (5 / 4 : ℝ) := by
      rw [← Real.log_mul (by norm_num) (by norm_num)]; norm_num
    have h54 := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 5 / 4)
    linarith [Real.log_two_lt_d9]
  have h45 := Real.log_le_sub_one_of_pos (div_pos (by norm_num : (0 : ℝ) < 4 / 5) hx0)
  have hle : Real.log (2 / x) ≤ 0.944 + ((4 / 5 : ℝ) / x - 1) := by linarith
  have hmul := mul_le_mul_of_nonneg_left hle hx0.le
  have hsimp : x * (0.944 + ((4 / 5 : ℝ) / x - 1)) = 4 / 5 - 0.056 * x := by
    field_simp; ring
  linarith

/-- Mean-value lower bound on the DKW radius shift: for $0 < a \le b \le 1$,
$(b - a) / (2.36 \sqrt{k}) \le \eta_k(a) - \eta_k(b)$. -/
lemma dkwRadius_sub_ge {k : ℕ} [NeZero k] {a b : ℝ}
    (ha0 : 0 < a) (hab : a ≤ b) (hb1 : b ≤ 1) :
    (b - a) / (2.36 * Real.sqrt (k : ℝ)) ≤ dkwRadius k a - dkwRadius k b := by
  have hkR : (0 : ℝ) < k := Nat.cast_pos.mpr (NeZero.pos k)
  rcases hab.eq_or_lt with rfl | hlt
  · simp
  let g : ℝ → ℝ := fun t ↦ Real.sqrt (Real.log (2 / t))
  have hg_deriv : ∀ t ∈ Icc a b,
      HasDerivAt g (-(1 / (2 * t * Real.sqrt (Real.log (2 / t))))) t := fun t ht ↦ by
    have ht0 : 0 < t := ha0.trans_le ht.1
    have ht1 : t ≤ 1 := ht.2.trans hb1
    have h2t : 2 ≤ 2 / t := (le_div_iff₀ ht0).mpr (by linarith)
    have hlog_pos : 0 < Real.log (2 / t) := lt_of_lt_of_le (by linarith [Real.log_two_gt_d9])
      (Real.log_le_log zero_lt_two h2t)
    have hlog : HasDerivAt (fun s : ℝ ↦ Real.log (2 / s)) (-t⁻¹) t := by
      have h1 : HasDerivAt (fun s : ℝ ↦ 2 / s) (-2 / t ^ 2) t := by
        simpa [div_eq_mul_inv] using (hasDerivAt_inv ht0.ne').const_mul 2
      convert h1.log (by positivity) using 1
      field_simp
    change HasDerivAt ((fun x ↦ Real.sqrt x) ∘ fun s ↦ Real.log (2 / s)) _ t
    convert (Real.hasDerivAt_sqrt hlog_pos.ne').comp t hlog using 1
    field_simp
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope g
    (fun t ↦ -(1 / (2 * t * Real.sqrt (Real.log (2 / t))))) hlt
    (fun t ht ↦ (hg_deriv t ht).continuousAt.continuousWithinAt)
    (fun t ht ↦ hg_deriv t (Ioo_subset_Icc_self ht))
  have hc0 : 0 < c := ha0.trans hc.1
  have hc1 : c ≤ 1 := hc.2.le.trans hb1
  have hprod_le : c * Real.sqrt (Real.log (2 / c)) ≤ Real.sqrt (Real.log 2) := by
    have hsq := sq_mul_log_div_le le_rfl hc0 hc1
    calc c * Real.sqrt (Real.log (2 / c))
        = Real.sqrt (c ^ 2) * Real.sqrt (Real.log (2 / c)) := by rw [Real.sqrt_sq hc0.le]
      _ = Real.sqrt (c ^ 2 * Real.log (2 / c)) := (Real.sqrt_mul (sq_nonneg c) _).symm
      _ ≤ Real.sqrt (Real.log 2) := Real.sqrt_le_sqrt hsq
  have hlog2_pos : 0 < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have h2c_ge2 : 2 ≤ 2 / c := (le_div_iff₀ hc0).mpr (by linarith)
  have hlogc_pos : 0 < Real.log (2 / c) :=
    lt_of_lt_of_le hlog2_pos (Real.log_le_log zero_lt_two h2c_ge2)
  have hden_pos : 0 < 2 * c * Real.sqrt (Real.log (2 / c)) := by positivity
  have hinv_ge : 1 / (2 * Real.sqrt (Real.log 2)) ≤ 1 / (2 * c * Real.sqrt (Real.log (2 / c))) :=
    one_div_le_one_div_of_le hden_pos (by linarith)
  have hgb_ga : (b - a) / (2 * Real.sqrt (Real.log 2)) ≤ g a - g b := by
    have hba : 0 < b - a := sub_pos.mpr hlt
    have hmul := (div_eq_iff hba.ne').mp hslope.symm
    rw [div_le_iff₀ (by positivity)]
    have h1 : g a - g b = (b - a) / (2 * c * Real.sqrt (Real.log (2 / c))) := by
      have : g b - g a = -(1 / (2 * c * Real.sqrt (Real.log (2 / c)))) * (b - a) := hmul
      linarith [show -(1 / (2 * c * Real.sqrt (Real.log (2 / c)))) * (b - a) =
        -((b - a) / (2 * c * Real.sqrt (Real.log (2 / c)))) by ring]
    rw [h1]
    have := mul_le_mul_of_nonneg_left hinv_ge hba.le
    rw [mul_one_div, mul_one_div] at this
    exact (div_le_iff₀ (by positivity)).mp this
  have hdkw : ∀ t : ℝ, 0 < t → t ≤ 1 →
      dkwRadius k t = g t / Real.sqrt (2 * (k : ℝ)) := fun t ht0 ht1 ↦ by
    have hlog_nn : 0 ≤ Real.log (2 / t) := Real.log_nonneg ((one_le_div ht0).mpr (by linarith))
    rw [dkwRadius_def, Real.sqrt_div hlog_nn]
  rw [hdkw a ha0 (hab.trans hb1), hdkw b (ha0.trans hlt) hb1, ← sub_div]
  have hc0_le : 2 * Real.sqrt (Real.log 2) * Real.sqrt (2 * (k : ℝ)) ≤
      2.36 * Real.sqrt (k : ℝ) := by
    have hmul : Real.sqrt (Real.log 2) * Real.sqrt (2 * (k : ℝ)) =
        Real.sqrt (2 * Real.log 2) * Real.sqrt (k : ℝ) := by
      rw [Real.sqrt_mul zero_le_two, ← mul_assoc, ← Real.sqrt_mul hlog2_pos.le,
        mul_comm (Real.log 2)]
    rw [mul_assoc, hmul, ← mul_assoc]
    have h236 : 2 * Real.sqrt (2 * Real.log 2) ≤ 2.36 := by
      have h1 : Real.sqrt (2 * Real.log 2) ≤ 1.18 :=
        (Real.sqrt_le_left (by norm_num)).mpr (by linarith [Real.log_two_lt_d9])
      linarith
    exact mul_le_mul_of_nonneg_right h236 (Real.sqrt_nonneg _)
  calc (b - a) / (2.36 * Real.sqrt (k : ℝ))
      ≤ (b - a) / (2 * Real.sqrt (Real.log 2) * Real.sqrt (2 * (k : ℝ))) :=
        div_le_div_of_nonneg_left (sub_pos.mpr hlt).le (by positivity) hc0_le
    _ = ((b - a) / (2 * Real.sqrt (Real.log 2))) / Real.sqrt (2 * (k : ℝ)) :=
        (div_div _ _ _).symm
    _ ≤ (g a - g b) / Real.sqrt (2 * (k : ℝ)) :=
        div_le_div_of_nonneg_right hgb_ga (Real.sqrt_nonneg _)

private lemma four_log_le_four_sqrt_sub {k : ℕ} (hk : 2 ≤ k) :
    4 * Real.log (k : ℝ) ≤ 4 * Real.sqrt (k : ℝ) - 2.448 := by
  have hkR : (0 : ℝ) < k := by positivity
  have hs : 0 < Real.sqrt (k : ℝ) := Real.sqrt_pos.mpr hkR
  have hlog : Real.log (k : ℝ) = 2 * (Real.log 2 + Real.log (Real.sqrt (k : ℝ) / 2)) := by
    have h1 : Real.log (Real.sqrt (k : ℝ)) = Real.log (k : ℝ) / 2 := Real.log_sqrt hkR.le
    have h2 : Real.log (Real.sqrt (k : ℝ)) = Real.log 2 + Real.log (Real.sqrt (k : ℝ) / 2) := by
      rw [← Real.log_mul two_ne_zero (by positivity)]; congr 1; ring
    linarith
  have hub := Real.log_le_sub_one_of_pos (div_pos hs zero_lt_two)
  linarith [Real.log_two_lt_d9]

private lemma regime1_subcase_sqrt_bound {k : ℕ} {L dp : ℝ} (hk : 2 ≤ k)
    (hdp0 : 0 < dp) (hdp1 : dp < 1)
    (hL2 : Real.log 2 ≤ L) (hLdp : Real.log (1 / (1 - dp)) ≤ L) :
    2 * Real.sqrt (Real.log (k : ℝ)) ≤
      (2 * Real.sqrt 2 - 2) * Real.sqrt ((k : ℝ) * L) + 2 * Real.sqrt (Real.log (1 / dp)) := by
  have hkR : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hs_pos : 0 < Real.sqrt (k : ℝ) := Real.sqrt_pos.mpr (by linarith)
  have hL_pos : 0 < L := lt_of_lt_of_le (by linarith [Real.log_two_gt_d9]) hL2
  have halpha : (0.828 : ℝ) ≤ 2 * Real.sqrt 2 - 2 := by
    have : (1.414 : ℝ) ≤ Real.sqrt 2 := (Real.le_sqrt (by norm_num) (by norm_num)).mpr (by norm_num)
    linarith
  have hlog_inv_ge : ∀ {u : ℝ}, 0 < u → 1 - u ≤ Real.log (1 / u) := fun {u} hu ↦ by
    have := Real.log_le_sub_one_of_pos hu
    rw [one_div, Real.log_inv]; linarith
  have hquad : ∀ {a c : ℝ}, 0 ≤ a → 0 ≤ c →
      a ≤ 2 * Real.sqrt (Real.log (1 / dp)) →
      c * Real.sqrt (k : ℝ) ≤ (2 * Real.sqrt 2 - 2) * Real.sqrt ((k : ℝ) * L) →
      (a + c * Real.sqrt (k : ℝ)) ^ 2 ≥ 4 * Real.sqrt (k : ℝ) - 2.448 →
      2 * Real.sqrt (Real.log (k : ℝ)) ≤
        (2 * Real.sqrt 2 - 2) * Real.sqrt ((k : ℝ) * L) + 2 * Real.sqrt (Real.log (1 / dp)) := by
    intro a c ha hc h1 h2 hq
    have hRHS_ge : a + c * Real.sqrt (k : ℝ) ≤
        (2 * Real.sqrt 2 - 2) * Real.sqrt ((k : ℝ) * L) + 2 * Real.sqrt (Real.log (1 / dp)) := by
      linarith
    have hlog_nn : 0 ≤ Real.log (k : ℝ) := Real.log_nonneg (by linarith)
    have hsq_le : (2 * Real.sqrt (Real.log (k : ℝ))) ^ 2 ≤ (a + c * Real.sqrt (k : ℝ)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hlog_nn]
      linarith [four_log_le_four_sqrt_sub hk]
    have hle : 2 * Real.sqrt (Real.log (k : ℝ)) ≤ a + c * Real.sqrt (k : ℝ) := by
      nlinarith [Real.sqrt_nonneg (Real.log (k : ℝ)), mul_nonneg hc hs_pos.le]
    exact hle.trans hRHS_ge
  have hscale : ∀ {L₀ c : ℝ}, 0 ≤ L₀ → L₀ ≤ L → 0 ≤ c → c ≤ 0.828 * Real.sqrt L₀ →
      c * Real.sqrt (k : ℝ) ≤ (2 * Real.sqrt 2 - 2) * Real.sqrt ((k : ℝ) * L) := by
    intro L₀ c hL₀ hLL hc hcb
    rw [Real.sqrt_mul (by linarith : (0 : ℝ) ≤ k)]
    have h1 : 0.828 * Real.sqrt L₀ ≤ (2 * Real.sqrt 2 - 2) * Real.sqrt L :=
      mul_le_mul halpha (Real.sqrt_le_sqrt hLL) (Real.sqrt_nonneg _) (by linarith)
    nlinarith
  by_cases h1 : dp ≤ 5 / 8
  · refine hquad (a := 1.224) (c := 0.689) (by norm_num) (by norm_num) ?_ ?_ ?_
    · have hlog : (3 / 8 : ℝ) ≤ Real.log (1 / dp) := by linarith [hlog_inv_ge hdp0]
      have hsq1 : (0.612 : ℝ) ^ 2 ≤ 3 / 8 := by norm_num
      have hrt : (0.612 : ℝ) ≤ Real.sqrt (Real.log (1 / dp)) :=
        (Real.le_sqrt (by norm_num) (by linarith)).mpr (hsq1.trans hlog)
      linarith
    · refine hscale (L₀ := 0.693) (by norm_num) (by linarith [Real.log_two_gt_d9]) (by norm_num) ?_
      have : (0.8322 : ℝ) ≤ Real.sqrt 0.693 :=
        (Real.le_sqrt (by norm_num) (by norm_num)).mpr (by norm_num)
      linarith
    · nlinarith [sq_nonneg (Real.sqrt (k : ℝ) - 2.44)]
  push Not at h1
  by_cases h2 : dp ≤ 3 / 4
  · refine hquad (a := 1.0) (c := 0.804) (by norm_num) (by norm_num) ?_ ?_ ?_
    · have hlog : (1 / 4 : ℝ) ≤ Real.log (1 / dp) := by linarith [hlog_inv_ge hdp0]
      have hsq2 : (1 / 2 : ℝ) ^ 2 ≤ 1 / 4 := by norm_num
      have hrt : (1 / 2 : ℝ) ≤ Real.sqrt (Real.log (1 / dp)) :=
        (Real.le_sqrt (by norm_num) (by linarith)).mpr (hsq2.trans hlog)
      linarith
    · have hL83 : (0.943 : ℝ) ≤ L := by
        have hdiv : (8 / 3 : ℝ) ≤ 1 / (1 - dp) :=
          (le_div_iff₀ (sub_pos.mpr hdp1)).mpr (by linarith)
        have hmul : Real.log (8 / 3 : ℝ) = Real.log 2 + Real.log (4 / 3 : ℝ) := by
          rw [← Real.log_mul two_ne_zero (by norm_num)]; norm_num
        have h43 : (1 / 4 : ℝ) ≤ Real.log (4 / 3 : ℝ) := by
          have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3 / 4)
          rw [show Real.log (3 / 4 : ℝ) = -Real.log (4 / 3 : ℝ) by
            rw [← Real.log_inv, inv_div]] at this
          linarith
        have hle := Real.log_le_log (by norm_num) hdiv
        linarith [Real.log_two_gt_d9]
      refine hscale (L₀ := 0.943) (by norm_num) hL83 (by norm_num) ?_
      have : (0.97102 : ℝ) ≤ Real.sqrt 0.943 :=
        (Real.le_sqrt (by norm_num) (by norm_num)).mpr (by norm_num)
      linarith
    · nlinarith [sq_nonneg (Real.sqrt (k : ℝ) - 1.85)]
  push Not at h2
  by_cases h3 : dp ≤ 7 / 8
  · refine hquad (a := 0.707) (c := 0.974) (by norm_num) (by norm_num) ?_ ?_ ?_
    · have hlog : (1 / 8 : ℝ) ≤ Real.log (1 / dp) := by linarith [hlog_inv_ge hdp0]
      have hsq3 : (0.3535 : ℝ) ^ 2 ≤ 1 / 8 := by norm_num
      have hrt : (0.3535 : ℝ) ≤ Real.sqrt (Real.log (1 / dp)) :=
        (Real.le_sqrt (by norm_num) (by linarith)).mpr (hsq3.trans hlog)
      linarith
    · have hL4 : (1.386 : ℝ) ≤ L := by
        have hdiv : (4 : ℝ) ≤ 1 / (1 - dp) :=
          (le_div_iff₀ (sub_pos.mpr hdp1)).mpr (by linarith)
        have hle := Real.log_le_log (by norm_num) hdiv
        have h4 : Real.log (4 : ℝ) = 2 * Real.log 2 := by
          rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
        linarith [Real.log_two_gt_d9]
      refine hscale (L₀ := 1.386) (by norm_num) hL4 (by norm_num) ?_
      have : (1.1772 : ℝ) ≤ Real.sqrt 1.386 :=
        (Real.le_sqrt (by norm_num) (by norm_num)).mpr (by norm_num)
      linarith
    · nlinarith [sq_nonneg (Real.sqrt (k : ℝ) - 1.38)]
  push Not at h3
  by_cases h4 : dp ≤ 15 / 16
  · refine hquad (a := 0.5) (c := 1.193) (by norm_num) (by norm_num) ?_ ?_ ?_
    · have hlog : (1 / 16 : ℝ) ≤ Real.log (1 / dp) := by linarith [hlog_inv_ge hdp0]
      have hsq4 : (1 / 4 : ℝ) ^ 2 ≤ 1 / 16 := by norm_num
      have hrt : (1 / 4 : ℝ) ≤ Real.sqrt (Real.log (1 / dp)) :=
        (Real.le_sqrt (by norm_num) (by linarith)).mpr (hsq4.trans hlog)
      linarith
    · have hL8 : (2.079 : ℝ) ≤ L := by
        have hdiv : (8 : ℝ) ≤ 1 / (1 - dp) :=
          (le_div_iff₀ (sub_pos.mpr hdp1)).mpr (by linarith)
        have hle := Real.log_le_log (by norm_num) hdiv
        have h8 : Real.log (8 : ℝ) = 3 * Real.log 2 := by
          rw [show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow]; norm_num
        linarith [Real.log_two_gt_d9]
      refine hscale (L₀ := 2.079) (by norm_num) hL8 (by norm_num) ?_
      have : (1.4418 : ℝ) ≤ Real.sqrt 2.079 :=
        (Real.le_sqrt (by norm_num) (by norm_num)).mpr (by norm_num)
      linarith
    · nlinarith [sq_nonneg (Real.sqrt (k : ℝ) - 0.99)]
  push Not at h4
  have hL16 : (2.772 : ℝ) ≤ L := by
    have hdiv : (16 : ℝ) ≤ 1 / (1 - dp) := (le_div_iff₀ (sub_pos.mpr hdp1)).mpr (by linarith)
    have hle := Real.log_le_log (by norm_num) hdiv
    have h16 : Real.log (16 : ℝ) = 4 * Real.log 2 := by
      rw [show (16 : ℝ) = 2 ^ 4 by norm_num, Real.log_pow]; norm_num
    linarith [Real.log_two_gt_d9]
  have h4logk : 4 * Real.log (k : ℝ) ≤ (k : ℝ) + 1.552 := by
    have hsplit : Real.log (k : ℝ) = Real.log 4 + Real.log ((k : ℝ) / 4) := by
      rw [← Real.log_mul (by norm_num) (by positivity)]; congr 1; ring
    have h4 : Real.log (4 : ℝ) = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
    have hub := Real.log_le_sub_one_of_pos
      (div_pos (by linarith : (0 : ℝ) < k) (by norm_num : (0 : ℝ) < 4))
    linarith [Real.log_two_lt_d9]
  have hfirst : 2 * Real.sqrt (Real.log (k : ℝ)) ≤
      (2 * Real.sqrt 2 - 2) * Real.sqrt ((k : ℝ) * L) := by
    have hlog_nn : 0 ≤ Real.log (k : ℝ) := Real.log_nonneg (by linarith)
    have hsq : (2 * Real.sqrt (Real.log (k : ℝ))) ^ 2 ≤
        ((2 * Real.sqrt 2 - 2) * Real.sqrt ((k : ℝ) * L)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hlog_nn, mul_pow, Real.sq_sqrt (by positivity)]
      have hsq_a : (0.6855 : ℝ) ≤ (2 * Real.sqrt 2 - 2) ^ 2 := by nlinarith
      have hprod : 0.6855 * ((k : ℝ) * 2.772) ≤ (2 * Real.sqrt 2 - 2) ^ 2 * ((k : ℝ) * L) :=
        mul_le_mul hsq_a (mul_le_mul_of_nonneg_left hL16 (by linarith)) (by positivity)
          (sq_nonneg _)
      linarith
    have halpha_nn : 0 ≤ 2 * Real.sqrt 2 - 2 := by linarith
    have hprod_nn : 0 ≤ (2 * Real.sqrt 2 - 2) * Real.sqrt ((k : ℝ) * L) :=
      mul_nonneg halpha_nn (Real.sqrt_nonneg ((k : ℝ) * L))
    have hrt := Real.sqrt_le_sqrt hsq
    rwa [Real.sqrt_sq (by positivity), Real.sqrt_sq hprod_nn] at hrt
  linarith [Real.sqrt_nonneg (Real.log (1 / dp))]

private lemma regime1_subcase_linear_bound {k : ℕ} {L dp x : ℝ} (hk : 2 ≤ k)
    (hx0 : 0 < x) (hx1 : x ≤ 1) (hdp0 : 0 < dp) (hdp1 : dp < 1)
    (hL2 : Real.log 2 ≤ L) (hdp_mvt : dp < 2.36 / Real.sqrt (k : ℝ)) :
    1 ≤ (2 * Real.sqrt 2 - 2) * Real.sqrt L +
      (L + Real.log (1 / dp)) / (x * Real.log ((k : ℝ) / x)) := by
  have hkR : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hL_pos : 0 < L := lt_of_lt_of_le (by linarith [Real.log_two_gt_d9]) hL2
  have hkx_gt1 : 1 < (k : ℝ) / x := (one_lt_div hx0).mpr (by linarith)
  have hxlog_pos : 0 < x * Real.log ((k : ℝ) / x) := mul_pos hx0 (Real.log_pos hkx_gt1)
  have hCA : (0.689 : ℝ) ≤ (2 * Real.sqrt 2 - 2) * Real.sqrt L := by
    have ha : (0.828 : ℝ) ≤ 2 * Real.sqrt 2 - 2 := by
      have : (1.414 : ℝ) ≤ Real.sqrt 2 :=
        (Real.le_sqrt (by norm_num) (by norm_num)).mpr (by norm_num)
      linarith
    have hrt : (0.8322 : ℝ) ≤ Real.sqrt L :=
      (Real.le_sqrt (by norm_num) hL_pos.le).mpr (by linarith [Real.log_two_gt_d9])
    nlinarith
  have hdp_nn : 0 ≤ Real.log (1 / dp) := Real.log_nonneg ((one_le_div hdp0).mpr hdp1.le)
  by_cases hk2 : k = 2
  · subst hk2
    rw [Nat.cast_ofNat] at hxlog_pos ⊢
    have hxlog_le : x * Real.log ((2 : ℝ) / x) ≤ 4 / 5 := mul_log_two_div_le hx0
    have hDB : (0.311 : ℝ) ≤ (L + Real.log (1 / dp)) / (x * Real.log ((2 : ℝ) / x)) := by
      rw [le_div_iff₀ hxlog_pos]
      linarith [Real.log_two_gt_d9]
    linarith
  · have hk3 : (3 : ℝ) ≤ k := by exact_mod_cast (show 3 ≤ k by omega)
    have hxlog_le : x * Real.log ((k : ℝ) / x) ≤ Real.log (k : ℝ) :=
      mul_log_div_le_of_three_le hk3 hx0 hx1
    have hlogk_pos : 0 < Real.log (k : ℝ) := Real.log_pos (by linarith)
    have hlog3 : (1.026 : ℝ) ≤ Real.log (k : ℝ) := by
      have h32 : 1 / 3 ≤ Real.log (3 / 2 : ℝ) := by
        have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2 / 3)
        rw [show Real.log (2 / 3 : ℝ) = -Real.log (3 / 2 : ℝ) by
          rw [← Real.log_inv, inv_div]] at h
        linarith
      have hmul : Real.log 3 = Real.log 2 + Real.log (3 / 2 : ℝ) := by
        rw [← Real.log_mul (by norm_num) (by norm_num)]; norm_num
      linarith [Real.log_le_log (by norm_num) hk3, Real.log_two_gt_d9]
    have hlog236 : Real.log (2.36 : ℝ) ≤ 0.874 := by
      have hmul : Real.log (2.36 : ℝ) = Real.log 2 + Real.log (1.18 : ℝ) := by
        rw [← Real.log_mul (by norm_num) (by norm_num)]; norm_num
      have h118 := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 1.18)
      linarith [Real.log_two_lt_d9]
    have hlog_dp : (1 / 2 : ℝ) * Real.log (k : ℝ) - 0.874 ≤ Real.log (1 / dp) := by
      have hinv : Real.sqrt (k : ℝ) / 2.36 ≤ 1 / dp := by
        rw [div_le_div_iff₀ (by norm_num) hdp0]
        have := (lt_div_iff₀ (Real.sqrt_pos.mpr (by linarith : (0 : ℝ) < k))).mp hdp_mvt
        linarith
      have hle := Real.log_le_log (by positivity) hinv
      rw [Real.log_div (Real.sqrt_pos.mpr (by linarith : (0 : ℝ) < k)).ne' (by norm_num)] at hle
      have hsq : Real.log (Real.sqrt (k : ℝ)) = (1 / 2 : ℝ) * Real.log (k : ℝ) := by
        rw [Real.log_sqrt (by linarith : (0 : ℝ) ≤ k)]; ring
      linarith
    have hDB : (0.311 : ℝ) ≤ (L + Real.log (1 / dp)) / (x * Real.log ((k : ℝ) / x)) := by
      rw [le_div_iff₀ hxlog_pos]
      nlinarith [Real.log_two_gt_d9]
    linarith

private lemma regime2_piece {d dp lo : ℝ} {k n : ℕ} (hn : 2 ≤ n)
    (hlo_le : lo ≤ 1 - d) (hhi : 1 - d ≤ (2 : ℝ)⁻¹ ^ n)
    (hd0 : 0 < d) (hdp0 : 0 < dp) (hdp : dp < 1 - d)
    (hmvt : (1 / 2 - (2 : ℝ)⁻¹ ^ n) / 2.36 < (Real.sqrt (k : ℝ))⁻¹)
    (hnum : 1 ≤ 2 * Real.sqrt (2 * lo) +
      2 * Real.sqrt ((n : ℝ) * 0.693) * ((1 / 2 - (2 : ℝ)⁻¹ ^ n) / 2.36)) :
    1 ≤ 2 * Real.sqrt (2 * Real.log (1 / d)) +
      2 * Real.sqrt (Real.log (1 / dp)) / Real.sqrt (k : ℝ) := by
  have hlogd : lo ≤ Real.log (1 / d) := by
    have := Real.log_le_sub_one_of_pos hd0
    rw [show Real.log (1 / d) = -Real.log d by rw [one_div, Real.log_inv]]
    linarith
  have hlogdp : (n : ℝ) * 0.693 ≤ Real.log (1 / dp) := by
    have hpow : (2 : ℝ) ^ n ≤ 1 / dp := by
      rw [le_div_iff₀ hdp0, mul_comm]
      have h1 : dp * (2 : ℝ) ^ n ≤ (2 : ℝ)⁻¹ ^ n * (2 : ℝ) ^ n :=
        mul_le_mul_of_nonneg_right (hdp.le.trans hhi) (by positivity)
      rwa [← mul_pow, inv_mul_cancel₀ two_ne_zero, one_pow] at h1
    have hle := Real.log_le_log (by positivity) hpow
    rw [Real.log_pow] at hle
    have hnn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    nlinarith [Real.log_two_gt_d9]
  have h1 : 2 * Real.sqrt (2 * lo) ≤ 2 * Real.sqrt (2 * Real.log (1 / d)) :=
    mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by linarith)) zero_le_two
  have hnn_mvt : 0 ≤ (1 / 2 - (2 : ℝ)⁻¹ ^ n) / 2.36 := by
    have hpow : (2 : ℝ)⁻¹ ^ n ≤ (2 : ℝ)⁻¹ ^ 2 :=
      pow_le_pow_of_le_one (by positivity) (by norm_num) hn
    have hq : (2 : ℝ)⁻¹ ^ 2 = 1 / 4 := by norm_num
    apply div_nonneg _ (by norm_num)
    linarith
  have h2 : 2 * Real.sqrt ((n : ℝ) * 0.693) * ((1 / 2 - (2 : ℝ)⁻¹ ^ n) / 2.36) ≤
      2 * Real.sqrt (Real.log (1 / dp)) / Real.sqrt (k : ℝ) := by
    rw [div_eq_mul_inv]
    exact mul_le_mul (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hlogdp) zero_le_two)
      hmvt.le hnn_mvt (by positivity)
  linarith

private lemma regime2_numeric_bound {d dp : ℝ} {k : ℕ}
    (hdlo : 1 / 2 ≤ d) (hdp0 : 0 < dp) (hdp : dp < 1 - d)
    (hk : 2 ≤ k) (hmvt : dp + d - 1 / 2 < 2.36 / Real.sqrt (k : ℝ)) :
    1 ≤ 2 * Real.sqrt (2 * Real.log (1 / d)) +
      2 * Real.sqrt (Real.log (1 / dp)) / Real.sqrt (k : ℝ) := by
  have hkR : (0 : ℝ) < k := by positivity
  have hd0 : 0 < d := by linarith
  have hinv_mvt : ∀ {n : ℕ}, 1 - d ≤ (2 : ℝ)⁻¹ ^ n →
      (1 / 2 - (2 : ℝ)⁻¹ ^ n) / 2.36 < (Real.sqrt (k : ℝ))⁻¹ := fun {n} hhi ↦ by
    have h1 : 1 / 2 - (2 : ℝ)⁻¹ ^ n < dp + d - 1 / 2 := by linarith
    have h2 : 1 / 2 - (2 : ℝ)⁻¹ ^ n < 2.36 / Real.sqrt (k : ℝ) := h1.trans hmvt
    rw [div_lt_iff₀ (by norm_num : (0 : ℝ) < 2.36), mul_comm, ← div_eq_mul_inv]
    exact h2
  by_cases h78 : d ≤ 7 / 8
  · have hlogd : (1 / 8 : ℝ) ≤ Real.log (1 / d) := by
      have := Real.log_le_sub_one_of_pos hd0
      rw [show Real.log (1 / d) = -Real.log d by rw [one_div, Real.log_inv]]
      linarith
    have hrt : (1 / 2 : ℝ) ≤ Real.sqrt (2 * Real.log (1 / d)) :=
      (Real.le_sqrt (by norm_num) (by linarith)).mpr (by linarith)
    have hnn : 0 ≤ 2 * Real.sqrt (Real.log (1 / dp)) / Real.sqrt (k : ℝ) := by positivity
    linarith
  push Not at h78
  have hu3 : 1 - d ≤ (2 : ℝ)⁻¹ ^ 3 := by norm_num; linarith
  by_cases hu10 : 1 - d ≤ (2 : ℝ)⁻¹ ^ 10
  · refine regime2_piece (n := 10) (by omega) (lo := 0) (by linarith) hu10 hd0 hdp0 hdp
      (hinv_mvt hu10) ?_
    have hrt : (2.63 : ℝ) ≤ Real.sqrt ((10 : ℝ) * 0.693) :=
      (Real.le_sqrt (by norm_num) (by norm_num)).mpr (by norm_num)
    norm_num at hrt ⊢; linarith
  push Not at hu10
  by_cases hu8 : 1 - d ≤ (2 : ℝ)⁻¹ ^ 8
  · refine regime2_piece (n := 8) (by omega) (lo := (2 : ℝ)⁻¹ ^ 10) hu10.le hu8 hd0
      hdp0 hdp (hinv_mvt hu8) ?_
    have h1 : (0.044 : ℝ) ≤ Real.sqrt (2 * (2 : ℝ)⁻¹ ^ 10) :=
      (Real.le_sqrt (by norm_num) (by norm_num)).mpr (by norm_num)
    have h2 : (2.35 : ℝ) ≤ Real.sqrt ((8 : ℝ) * 0.693) :=
      (Real.le_sqrt (by norm_num) (by norm_num)).mpr (by norm_num)
    norm_num at h1 h2 ⊢; linarith
  push Not at hu8
  by_cases hu6 : 1 - d ≤ (2 : ℝ)⁻¹ ^ 6
  · refine regime2_piece (n := 6) (by omega) (lo := (2 : ℝ)⁻¹ ^ 8) hu8.le hu6 hd0
      hdp0 hdp (hinv_mvt hu6) ?_
    have h1 : (0.088 : ℝ) ≤ Real.sqrt (2 * (2 : ℝ)⁻¹ ^ 8) :=
      (Real.le_sqrt (by norm_num) (by norm_num)).mpr (by norm_num)
    have h2 : (2.039 : ℝ) ≤ Real.sqrt ((6 : ℝ) * 0.693) :=
      (Real.le_sqrt (by norm_num) (by norm_num)).mpr (by norm_num)
    norm_num at h1 h2 ⊢; linarith
  push Not at hu6
  by_cases hu5 : 1 - d ≤ (2 : ℝ)⁻¹ ^ 5
  · refine regime2_piece (n := 5) (by omega) (lo := (2 : ℝ)⁻¹ ^ 6) hu6.le hu5 hd0
      hdp0 hdp (hinv_mvt hu5) ?_
    have h1 : (0.176 : ℝ) ≤ Real.sqrt (2 * (2 : ℝ)⁻¹ ^ 6) :=
      (Real.le_sqrt (by norm_num) (by norm_num)).mpr (by norm_num)
    have h2 : (1.86 : ℝ) ≤ Real.sqrt ((5 : ℝ) * 0.693) :=
      (Real.le_sqrt (by norm_num) (by norm_num)).mpr (by norm_num)
    norm_num at h1 h2 ⊢; linarith
  push Not at hu5
  by_cases hu4 : 1 - d ≤ (2 : ℝ)⁻¹ ^ 4
  · refine regime2_piece (n := 4) (by omega) (lo := (2 : ℝ)⁻¹ ^ 5) hu5.le hu4 hd0
      hdp0 hdp (hinv_mvt hu4) ?_
    have h1 : (0.25 : ℝ) ≤ Real.sqrt (2 * (2 : ℝ)⁻¹ ^ 5) :=
      (Real.le_sqrt (by norm_num) (by norm_num)).mpr (by norm_num)
    have h2 : (1.66 : ℝ) ≤ Real.sqrt ((4 : ℝ) * 0.693) :=
      (Real.le_sqrt (by norm_num) (by norm_num)).mpr (by norm_num)
    norm_num at h1 h2 ⊢; linarith
  push Not at hu4
  refine regime2_piece (n := 3) (by omega) (lo := (2 : ℝ)⁻¹ ^ 4) hu4.le hu3 hd0 hdp0
    hdp (hinv_mvt hu3) ?_
  have h1 : (0.353 : ℝ) ≤ Real.sqrt (2 * (2 : ℝ)⁻¹ ^ 4) :=
    (Real.le_sqrt (by norm_num) (by norm_num)).mpr (by norm_num)
  have h2 : (1.44 : ℝ) ≤ Real.sqrt ((3 : ℝ) * 0.693) :=
    (Real.le_sqrt (by norm_num) (by norm_num)).mpr (by norm_num)
  norm_num at h1 h2 ⊢; linarith

end DKWCalculus

/-! ### Shifted-index telescoping and boundary-regime Case C bounds -/

section ShiftedTelescoping

/-- Deterministic shifted-index telescoping reduction: when the empirical KS error is at most
$\eta_1 \le \eta_0$ and $\eta_0 - \eta_1 \ge 1 / k$, shifting the Riemann sum indices by $1$
absorbs the fractional $(r+1)$-th boundary term without needing a separate tail bound; when
$\eta_0 - \eta_1 < 1 / k$, it reduces to the boundary-term estimate `hcaseC`. -/
lemma shifted_ks_event_bound {ι : Type*} [Fintype ι] {k : ℕ} [NeZero k]
    (f : ι → Fin k → ℝ) (i j : ι) (hij : i ≠ j) {lam : ℝ} (h0 : 0 < lam) (h1 : lam < 1)
    (μΔ : Measure ℝ) {η₀ η₁ ε₁ E T : ℝ}
    (hη₁_pos : 0 < η₁) (hη_le : η₁ ≤ η₀) (hpos : 0 < 1 - lam - η₀)
    (hE0 : 0 ≤ E) (hε_le : ε₁ ≤ E) (hT : 0 ≤ T)
    (hks : kolmogorovSmirnovDist
      (TauCeti.Probability.empiricalMeasureOfFintype (fun s ↦ f i s - f j s) : Measure ℝ)
      μΔ ≤ η₁)
    (hmean : lam * ((k : ℝ)⁻¹ * ∑ s : Fin k, (f i s - f j s)) ≤ ε₁)
    (hcaseC : η₀ - η₁ < (k : ℝ)⁻¹ →
      (lam - (Nat.floor (lam * (k : ℝ)) : ℝ) / (k : ℝ)) *
          (-μΔ.quantile (1 - (Nat.floor (lam * (k : ℝ)) : ℝ) / (k : ℝ) - η₁)) ≤
        (E - ε₁) + T / (k : ℝ)) :
    let r := Nat.floor (lam * (k : ℝ))
    (k : ℝ)⁻¹ * (∑ t : Fin r, μΔ.quantile (1 - (t.1 : ℝ) / (k : ℝ) - η₀)) -
        (E + T / (k : ℝ)) ≤
      detectionGapAt f (spikeDist i j hij lam h0.le h1.le) := by
  intro r
  have hkR : (0 : ℝ) < k := Nat.cast_pos.mpr (NeZero.pos k)
  have hr_lt : r < k := floor_mul_lt (NeZero.pos k) h0.le h1
  let Δ : Fin k → ℝ := fun s ↦ f i s - f j s
  let σ : Fin k ≃ Fin k := Tuple.sortDesc Δ
  have hσ : Antitone (Δ ∘ σ) := Tuple.antitone_sortDesc Δ
  have hrem0 : 0 ≤ lam - (r : ℝ) / (k : ℝ) :=
    sub_nonneg.mpr ((div_le_iff₀ hkR).mpr (Nat.floor_le (mul_nonneg h0.le hkR.le)))
  have hrem_le : lam - (r : ℝ) / (k : ℝ) ≤ (k : ℝ)⁻¹ := by
    rw [sub_le_iff_le_add, ← one_div, ← add_div, le_div_iff₀ hkR]
    linarith [Nat.lt_floor_add_one (lam * (k : ℝ))]
  let a : ℕ → ℝ := fun t ↦ μΔ.quantile (1 - (t : ℝ) / (k : ℝ) - η₀)
  let b : ℕ → ℝ := fun t ↦ μΔ.quantile (1 - (t : ℝ) / (k : ℝ) - η₁)
  have hgap_ge : (k : ℝ)⁻¹ * (∑ t : Fin r, b t.1) +
      (lam - (r : ℝ) / (k : ℝ)) * b r - ε₁ ≤
      detectionGapAt f (spikeDist i j hij lam h0.le h1.le) := by
    rw [detectionGapAt_spike_eq_sorted_sum f i j hij h0.le h1 σ hσ]
    change (k : ℝ)⁻¹ * (∑ t : Fin r, b t.1) + (lam - (r : ℝ) / (k : ℝ)) * b r - ε₁ ≤
      (k : ℝ)⁻¹ * (∑ t ∈ Finset.univ.filter (fun t : Fin k ↦ t.1 < r), Δ (σ t)) +
        (lam - (r : ℝ) / (k : ℝ)) * Δ (σ ⟨r, hr_lt⟩) - lam * ((k : ℝ)⁻¹ * ∑ s : Fin k, Δ s)
    rw [sum_filter_fin_lt_eq_sum_fin hr_lt.le (fun t ↦ Δ (σ t))]
    have hsum_le : ∑ t : Fin r, b t.1 ≤ ∑ t : Fin r, Δ (σ ⟨t.1, t.2.trans hr_lt⟩) :=
      Finset.sum_le_sum fun t _ ↦
        quantile_le_orderStat_of_ks_le Δ σ hσ μΔ hks ⟨t.1, t.2.trans hr_lt⟩ (by
          have ht_le : (t.1 : ℝ) / (k : ℝ) ≤ (r : ℝ) / (k : ℝ) :=
            div_le_div_of_nonneg_right (Nat.cast_le.mpr t.2.le) hkR.le
          linarith)
    have hbr_le : b r ≤ Δ (σ ⟨r, hr_lt⟩) :=
      quantile_le_orderStat_of_ks_le Δ σ hσ μΔ hks ⟨r, hr_lt⟩ (by linarith)
    have hsum_sc := mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.mpr hkR.le)
    have hbr_sc := mul_le_mul_of_nonneg_left hbr_le hrem0
    linarith
  have ha_le_b : ∀ t : Fin r, a t.1 ≤ b t.1 := fun t ↦
    quantile_mono_Ioo μΔ (by
      have ht_le : (t.1 : ℝ) / (k : ℝ) ≤ (r : ℝ) / (k : ℝ) :=
        div_le_div_of_nonneg_right (Nat.cast_le.mpr t.2.le) hkR.le
      linarith) (by
      have : (0 : ℝ) ≤ (t.1 : ℝ) / (k : ℝ) := div_nonneg (Nat.cast_nonneg _) hkR.le
      linarith) (by linarith)
  by_cases hshift : (k : ℝ)⁻¹ ≤ η₀ - η₁
  · have ha_le_b_succ : ∀ t : Fin r, a t.1 ≤ b (t.1 + 1) := fun t ↦ by
      refine quantile_mono_Ioo μΔ ?_ ?_ ?_
      · have ht_le : (t.1 : ℝ) / (k : ℝ) ≤ (r : ℝ) / (k : ℝ) :=
          div_le_div_of_nonneg_right (Nat.cast_le.mpr t.2.le) hkR.le
        linarith
      · have : (0 : ℝ) ≤ ((t.1 + 1 : ℕ) : ℝ) / (k : ℝ) := by positivity
        push_cast at this ⊢; linarith
      · push_cast; rw [add_div, one_div]; linarith
    by_cases hb0 : b 0 ≤ 0
    · have ha_nonpos : ∀ t : Fin r, a t.1 ≤ 0 := fun t ↦ by
        have hbt : b (t.1 + 1) ≤ b 0 := quantile_mono_Ioo μΔ (by
          have ht_le : ((t.1 + 1 : ℕ) : ℝ) / (k : ℝ) ≤ (r : ℝ) / (k : ℝ) :=
            div_le_div_of_nonneg_right (Nat.cast_le.mpr t.2) hkR.le
          push_cast at ht_le ⊢; linarith) (by simp; linarith) (by
          have : (0 : ℝ) ≤ ((t.1 + 1 : ℕ) : ℝ) / (k : ℝ) := by positivity
          push_cast at this ⊢; simp; linarith)
        exact (ha_le_b_succ t).trans (hbt.trans hb0)
      have hsum_np : ∑ t : Fin r, a t.1 ≤ 0 := Finset.sum_nonpos fun t _ ↦ ha_nonpos t
      have hT_div : 0 ≤ T / (k : ℝ) := div_nonneg hT hkR.le
      have hsc : (k : ℝ)⁻¹ * (∑ t : Fin r, a t.1) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr hkR.le) hsum_np
      linarith [detectionGapAt_nonneg f (spikeDist i j hij lam h0.le h1.le)]
    · push Not at hb0
      by_cases hbr : 0 ≤ b r
      · have hsum_le : ∑ t : Fin r, a t.1 ≤ ∑ t : Fin r, b t.1 :=
          Finset.sum_le_sum fun t _ ↦ ha_le_b t
        have hsc := mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.mpr hkR.le)
        have hbr_nn : 0 ≤ (lam - (r : ℝ) / (k : ℝ)) * b r := mul_nonneg hrem0 hbr
        have hT_nn : 0 ≤ T / (k : ℝ) := div_nonneg hT hkR.le
        linarith
      · push Not at hbr
        have htele : ∑ t : Fin r, b (t.1 + 1) + b 0 = ∑ t : Fin r, b t.1 + b r := by
          have h1 : ∑ t : Fin r, b (t.1 + 1) = ∑ i ∈ Finset.range r, b (i + 1) :=
            Fin.sum_univ_eq_sum_range (fun i ↦ b (i + 1)) r
          have h2 : ∑ t : Fin r, b t.1 = ∑ i ∈ Finset.range r, b i :=
            Fin.sum_univ_eq_sum_range b r
          rw [h1, h2, ← Finset.sum_range_succ' b r, Finset.sum_range_succ]
        have hsum_le : ∑ t : Fin r, a t.1 ≤ ∑ t : Fin r, b (t.1 + 1) :=
          Finset.sum_le_sum fun t _ ↦ ha_le_b_succ t
        have hbr_ge : (k : ℝ)⁻¹ * b r ≤ (lam - (r : ℝ) / (k : ℝ)) * b r :=
          mul_le_mul_of_nonpos_right hrem_le hbr.le
        have hsc : (k : ℝ)⁻¹ * (∑ t : Fin r, a t.1) ≤
            (k : ℝ)⁻¹ * (∑ t : Fin r, b t.1) + (lam - (r : ℝ) / (k : ℝ)) * b r := by
          have h1 : (k : ℝ)⁻¹ * (∑ t : Fin r, a t.1) ≤ (k : ℝ)⁻¹ * (∑ t : Fin r, b (t.1 + 1)) :=
            mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.mpr hkR.le)
          have h2 : (k : ℝ)⁻¹ * b 0 ≥ 0 := mul_nonneg (inv_nonneg.mpr hkR.le) hb0.le
          have h3 : (k : ℝ)⁻¹ * (∑ t : Fin r, b (t.1 + 1)) + (k : ℝ)⁻¹ * b 0 =
              (k : ℝ)⁻¹ * (∑ t : Fin r, b t.1) + (k : ℝ)⁻¹ * b r := by
            rw [← mul_add, ← mul_add, htele]
          linarith
        have hT_nn : 0 ≤ T / (k : ℝ) := div_nonneg hT hkR.le
        linarith
  · push Not at hshift
    have hsum_le : ∑ t : Fin r, a t.1 ≤ ∑ t : Fin r, b t.1 :=
      Finset.sum_le_sum fun t _ ↦ ha_le_b t
    have hsc := mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.mpr hkR.le)
    have hC := hcaseC hshift
    change (lam - (r : ℝ) / (k : ℝ)) * (-b r) ≤ E - ε₁ + T / (k : ℝ) at hC
    linarith

/-- Boundary-regime inequality for Regime 1 ($\delta < 1/2$) when the DKW radius shift satisfies
$\eta_k(\delta_{\mathrm{ks}}) - \eta_k(\delta_{\mathrm{ks}} + \delta') < 1 / k$. -/
lemma regime1_caseC_bound {k : ℕ} [NeZero k] (hk2 : 2 ≤ k) (μΔ : Measure ℝ)
    {lam ν b δ δ' δ_ks : ℝ}
    (hν : 0 < ν) (hb : 0 < b)
    (hδ0 : 0 < δ) (hδ_half : δ < 1 / 2) (hδ'0 : 0 < δ') (hδ'1 : δ' < 1)
    (hδks0 : 0 < δ_ks) (hsum1 : δ + δ' + δ_ks < 1)
    (hpos : 0 < 1 - lam - dkwRadius k δ_ks)
    (hr_pos : 1 ≤ Nat.floor (lam * (k : ℝ)))
    (hθ_pos : 0 < lam - (Nat.floor (lam * (k : ℝ)) : ℝ) / (k : ℝ))
    (hcheb : ∀ {q : ℝ}, 0 < q → q < 1 → -ν / Real.sqrt q ≤ μΔ.quantile q)
    (hsubtail : ∀ {q u : ℝ}, 0 < q → q < 1 → q < u → u < 1 →
      -subexpTailRadius ν b q ≤ μΔ.quantile u)
    (hshift : dkwRadius k δ_ks - dkwRadius k (δ_ks + δ') < (k : ℝ)⁻¹) :
    (lam - (Nat.floor (lam * (k : ℝ)) : ℝ) / (k : ℝ)) *
        (-μΔ.quantile (1 - (Nat.floor (lam * (k : ℝ)) : ℝ) / (k : ℝ) -
          dkwRadius k (δ_ks + δ'))) ≤
      (2 * subexpMeanRadius ν b δ k - subexpSharpMeanRadius ν b δ k) +
        subexpTailRadius ν b δ' / (k : ℝ) := by
  have hkR : (0 : ℝ) < k := Nat.cast_pos.mpr (NeZero.pos k)
  have hδ1 : δ < 1 := by linarith
  have hδ₁_pos : 0 < δ_ks + δ' := by linarith
  have hδ₁_lt1 : δ_ks + δ' < 1 := by linarith
  let r := Nat.floor (lam * (k : ℝ))
  let θ : ℝ := lam - (r : ℝ) / (k : ℝ)
  let η : ℝ := dkwRadius k δ_ks
  let η₁ : ℝ := dkwRadius k (δ_ks + δ')
  let ε₁ : ℝ := subexpSharpMeanRadius ν b δ k
  have hθ0 : 0 ≤ θ := hθ_pos.le
  have hθ_lt : θ < (k : ℝ)⁻¹ := by
    dsimp only [θ, r]; rw [sub_lt_iff_lt_add, ← one_div, ← add_div, lt_div_iff₀ hkR]
    linarith [Nat.lt_floor_add_one (lam * (k : ℝ))]
  have hη₁_pos : 0 < η₁ := by
    dsimp only [η₁]; rw [dkwRadius_def]; apply Real.sqrt_pos.mpr
    exact div_pos (Real.log_pos ((one_lt_div hδ₁_pos).mpr (by linarith))) (by positivity)
  have hmvt_raw := dkwRadius_sub_ge (k := k) hδks0 (by linarith) hδ₁_lt1.le
  have hη_le : η₁ ≤ η := by
    have : 0 ≤ (δ_ks + δ' - δ_ks) / (2.36 * Real.sqrt (k : ℝ)) :=
      div_nonneg (by linarith) (by positivity)
    dsimp only [η, η₁]; linarith
  have hT_nn : 0 ≤ subexpTailRadius ν b δ' := subexpTailRadius_nonneg hν hδ'0 hδ'1.le
  let u : ℝ := 1 - (r : ℝ) / (k : ℝ) - η₁
  let q : ℝ := θ + (η - η₁)
  have hu_lt1 : u < 1 := by
    have : (0 : ℝ) < (r : ℝ) / (k : ℝ) := div_pos (Nat.cast_pos.mpr hr_pos) hkR
    dsimp [u]; linarith
  have hq_lt_u : q < u := by dsimp [q, u, θ]; linarith
  have hq_pos : 0 < q := by dsimp [q]; linarith
  have hq_lt1 : q < 1 := hq_lt_u.trans hu_lt1
  by_cases hq_ge_δ' : δ' ≤ q
  · have hbr := hsubtail hδ'0 hδ'1 (hq_ge_δ'.trans_lt hq_lt_u) hu_lt1
    have h1' : θ * (-μΔ.quantile u) ≤ subexpTailRadius ν b δ' / (k : ℝ) := by
      calc θ * (-μΔ.quantile u)
          ≤ θ * subexpTailRadius ν b δ' := mul_le_mul_of_nonneg_left (by linarith) hθ0
        _ ≤ (k : ℝ)⁻¹ * subexpTailRadius ν b δ' := mul_le_mul_of_nonneg_right hθ_lt.le hT_nn
        _ = subexpTailRadius ν b δ' / (k : ℝ) := inv_mul_eq_div _ _
    have hslack_nn : 0 ≤ 2 * subexpMeanRadius ν b δ k - ε₁ :=
      sub_nonneg.mpr (subexpSharpMeanRadius_le_two_mul_meanRadius hν hb hδ0 hδ1)
    linarith
  push Not at hq_ge_δ'
  have hdp_mvt : δ' < 2.36 / Real.sqrt (k : ℝ) := by
    have h1' : δ' / (2.36 * Real.sqrt (k : ℝ)) < (k : ℝ)⁻¹ := by
      have : δ_ks + δ' - δ_ks = δ' := by ring
      rw [this] at hmvt_raw; exact hmvt_raw.trans_lt hshift
    rw [div_lt_iff₀ (by positivity)] at h1'
    rw [lt_div_iff₀ (Real.sqrt_pos.mpr hkR)]
    have hsq : Real.sqrt (k : ℝ) * Real.sqrt (k : ℝ) = (k : ℝ) := Real.mul_self_sqrt hkR.le
    have hinv : (k : ℝ)⁻¹ * (2.36 * Real.sqrt (k : ℝ)) * Real.sqrt (k : ℝ) = 2.36 := by
      rw [mul_assoc, mul_assoc, hsq]; field_simp
    nlinarith [Real.sqrt_pos.mpr hkR]
  have hbr_cheb : -μΔ.quantile u ≤ ν / Real.sqrt q := by
    have h1' := (hcheb hq_pos hq_lt1).trans (quantile_mono_Ioo μΔ hq_pos hu_lt1 hq_lt_u.le)
    rw [neg_div] at h1'; linarith
  have hθ_div_q : θ / Real.sqrt q ≤ 1 / Real.sqrt (k : ℝ) := by
    have h1' : Real.sqrt θ ≤ Real.sqrt q := Real.sqrt_le_sqrt (by dsimp [q]; linarith)
    have h2' : θ / Real.sqrt q ≤ Real.sqrt θ := by
      rw [div_le_iff₀ (Real.sqrt_pos.mpr hq_pos)]
      calc θ = Real.sqrt θ * Real.sqrt θ := (Real.mul_self_sqrt hθ0).symm
        _ ≤ Real.sqrt θ * Real.sqrt q := mul_le_mul_of_nonneg_left h1' (Real.sqrt_nonneg _)
    have h3' : Real.sqrt θ ≤ 1 / Real.sqrt (k : ℝ) := by
      rw [one_div, ← Real.sqrt_inv]; exact Real.sqrt_le_sqrt hθ_lt.le
    exact h2'.trans h3'
  have hcheb_bd : θ * (-μΔ.quantile u) ≤ ν / Real.sqrt (k : ℝ) := by
    calc θ * (-μΔ.quantile u)
        ≤ θ * (ν / Real.sqrt q) := mul_le_mul_of_nonneg_left hbr_cheb hθ0
      _ = ν * (θ / Real.sqrt q) := by ring
      _ ≤ ν * (1 / Real.sqrt (k : ℝ)) := mul_le_mul_of_nonneg_left hθ_div_q hν.le
      _ = ν / Real.sqrt (k : ℝ) := by ring
  let L : ℝ := Real.log (1 / δ)
  have hL_pos : 0 < L := Real.log_pos ((one_lt_div hδ0).mpr hδ1)
  have hL2 : Real.log 2 ≤ L :=
    Real.log_le_log zero_lt_two ((le_div_iff₀ hδ0).mpr (by linarith))
  have hLdp : Real.log (1 / (1 - δ')) ≤ L :=
    Real.log_le_log (by positivity)
      (div_le_div_of_nonneg_left zero_le_one hδ0 (by linarith))
  have h2mean_eq : 2 * subexpMeanRadius ν b δ k =
      2 * Real.sqrt 2 * ν * Real.sqrt (L / (k : ℝ)) + 2 * b * L / (k : ℝ) := by
    rw [subexpMeanRadius_def]
    have hsq : Real.sqrt (2 * ν ^ 2 * L / (k : ℝ)) =
        Real.sqrt 2 * ν * Real.sqrt (L / (k : ℝ)) := by
      have h1 : 2 * ν ^ 2 * L / (k : ℝ) = 2 * ν ^ 2 * (L / (k : ℝ)) := by ring
      rw [h1, Real.sqrt_mul (by positivity), Real.sqrt_mul zero_le_two, Real.sqrt_sq hν.le]
    change 2 * (Real.sqrt (2 * ν ^ 2 * L / (k : ℝ)) + b * L / (k : ℝ)) = _
    rw [hsq]; ring
  rcases le_total (2 * ν * Real.sqrt (L / (k : ℝ))) (2 * b * L / (k : ℝ)) with hlin | hsq
  · have hε₁_eq : ε₁ = 2 * b * L / (k : ℝ) := max_eq_right hlin
    have hslack : 2 * Real.sqrt 2 * ν * Real.sqrt (L / (k : ℝ)) =
        2 * subexpMeanRadius ν b δ k - ε₁ := by rw [h2mean_eq, hε₁_eq]; ring
    have h1' : (1 : ℝ) ≤ 2 * Real.sqrt 2 * Real.sqrt L := by
      have hrt2 : (1.414 : ℝ) ≤ Real.sqrt 2 :=
        (Real.le_sqrt (by norm_num) (by norm_num)).mpr (by norm_num)
      have hrtL : (0.83 : ℝ) ≤ Real.sqrt L :=
        (Real.le_sqrt (by norm_num) hL_pos.le).mpr (by linarith [Real.log_two_gt_d9])
      nlinarith
    have h2' : ν / Real.sqrt (k : ℝ) ≤ 2 * Real.sqrt 2 * ν * Real.sqrt (L / (k : ℝ)) := by
      rw [Real.sqrt_div hL_pos.le]
      have h3' := mul_le_mul_of_nonneg_left h1' (div_nonneg hν.le (Real.sqrt_nonneg (k : ℝ)))
      have h4' : ν / Real.sqrt (k : ℝ) * (2 * Real.sqrt 2 * Real.sqrt L) =
          2 * Real.sqrt 2 * ν * (Real.sqrt L / Real.sqrt (k : ℝ)) := by ring
      linarith
    have hT_div : 0 ≤ subexpTailRadius ν b δ' / (k : ℝ) := div_nonneg hT_nn hkR.le
    linarith
  · have hε₁_eq : ε₁ = 2 * ν * Real.sqrt (L / (k : ℝ)) := max_eq_left hsq
    have hslack : (2 * Real.sqrt 2 - 2) * ν * Real.sqrt (L / (k : ℝ)) + 2 * b * L / (k : ℝ) =
        2 * subexpMeanRadius ν b δ k - ε₁ := by rw [h2mean_eq, hε₁_eq]; ring
    have hbr_tail : -μΔ.quantile u ≤ subexpTailRadius ν b q := by
      linarith [hsubtail hq_pos hq_lt1 hq_lt_u hu_lt1]
    let x : ℝ := (k : ℝ) * θ
    have hx0 : 0 < x := mul_pos hkR hθ_pos
    have hx1 : x ≤ 1 := by
      dsimp [x]; have := mul_le_mul_of_nonneg_left hθ_lt.le hkR.le
      rwa [mul_inv_cancel₀ hkR.ne'] at this
    have hq_ge : x / (k : ℝ) ≤ q := by
      dsimp [x, q]; rw [mul_div_cancel_left₀ _ hkR.ne']; linarith
    have hlogq_le : Real.log (1 / q) ≤ Real.log ((k : ℝ) / x) := by
      refine Real.log_le_log (by positivity) ?_
      rw [one_div, inv_le_iff_one_le_mul₀ hq_pos]
      have := mul_le_mul_of_nonneg_left hq_ge (div_nonneg hkR.le hx0.le)
      have hsimp : (k : ℝ) / x * (x / (k : ℝ)) = 1 := by field_simp
      linarith
    rcases le_total (2 * b * Real.log (1 / q)) (2 * ν * Real.sqrt (Real.log (1 / q))) with
      ht_sq | ht_lin
    · have htq : subexpTailRadius ν b q = 2 * ν * Real.sqrt (Real.log (1 / q)) := max_eq_left ht_sq
      have hLHS : θ * (-μΔ.quantile u) ≤ 2 * ν * Real.sqrt (Real.log (k : ℝ)) / (k : ℝ) := by
        have h1' : θ * (-μΔ.quantile u) ≤ 2 * ν * (θ * Real.sqrt (Real.log (1 / q))) := by
          have := mul_le_mul_of_nonneg_left (hbr_tail.trans_eq htq) hθ0; linarith
        have h2' : (k : ℝ) * (θ * Real.sqrt (Real.log (1 / q))) ≤
            Real.sqrt (Real.log (k : ℝ)) := by
          have h3' : x * Real.sqrt (Real.log (1 / q)) ≤
              x * Real.sqrt (Real.log ((k : ℝ) / x)) :=
            mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hlogq_le) hx0.le
          have h4' : x * Real.sqrt (Real.log ((k : ℝ) / x)) ≤ Real.sqrt (Real.log (k : ℝ)) := by
            have hsq_le := sq_mul_log_div_le (show (2 : ℝ) ≤ k by exact_mod_cast hk2) hx0 hx1
            calc x * Real.sqrt (Real.log ((k : ℝ) / x))
                = Real.sqrt (x ^ 2) * Real.sqrt (Real.log ((k : ℝ) / x)) := by
                  rw [Real.sqrt_sq hx0.le]
              _ = Real.sqrt (x ^ 2 * Real.log ((k : ℝ) / x)) :=
                  (Real.sqrt_mul (sq_nonneg x) _).symm
              _ ≤ Real.sqrt (Real.log (k : ℝ)) := Real.sqrt_le_sqrt hsq_le
          have hx_eq : (k : ℝ) * (θ * Real.sqrt (Real.log (1 / q))) =
              x * Real.sqrt (Real.log (1 / q)) := by dsimp [x]; ring
          linarith
        have h3' : θ * Real.sqrt (Real.log (1 / q)) ≤ Real.sqrt (Real.log (k : ℝ)) / (k : ℝ) :=
          (le_div_iff₀ hkR).mpr (by linarith)
        have := mul_le_mul_of_nonneg_left h3' (by positivity : (0 : ℝ) ≤ 2 * ν)
        linarith [show 2 * ν * (Real.sqrt (Real.log (k : ℝ)) / (k : ℝ)) =
          2 * ν * Real.sqrt (Real.log (k : ℝ)) / (k : ℝ) by ring]
      have hnum := regime1_subcase_sqrt_bound hk2 hδ'0 hδ'1 hL2 hLdp
      have hmul := mul_le_mul_of_nonneg_left hnum (div_nonneg hν.le hkR.le)
      have hsqrt_kL : ν / (k : ℝ) * ((2 * Real.sqrt 2 - 2) * Real.sqrt ((k : ℝ) * L)) =
          (2 * Real.sqrt 2 - 2) * ν * Real.sqrt (L / (k : ℝ)) := by
        rw [Real.sqrt_mul hkR.le, Real.sqrt_div hL_pos.le]
        have hs_ne : Real.sqrt (k : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hkR).ne'
        field_simp
        rw [Real.sq_sqrt hkR.le]; ring
      have ht'_ge : 2 * ν * Real.sqrt (Real.log (1 / δ')) ≤ subexpTailRadius ν b δ' :=
        le_max_left _ _
      have h2b_nn : 0 ≤ 2 * b * L / (k : ℝ) := by positivity
      have hLHS' : ν / (k : ℝ) * (2 * Real.sqrt (Real.log (k : ℝ))) =
          2 * ν * Real.sqrt (Real.log (k : ℝ)) / (k : ℝ) := by ring
      have hRHS' : ν / (k : ℝ) * (2 * Real.sqrt (Real.log (1 / δ'))) ≤
          subexpTailRadius ν b δ' / (k : ℝ) := by
        rw [show ν / (k : ℝ) * (2 * Real.sqrt (Real.log (1 / δ'))) =
          (2 * ν * Real.sqrt (Real.log (1 / δ'))) / (k : ℝ) by ring]
        exact div_le_div_of_nonneg_right ht'_ge hkR.le
      rw [mul_add, hsqrt_kL, hLHS'] at hmul
      linarith
    · have htq : subexpTailRadius ν b q = 2 * b * Real.log (1 / q) := max_eq_right ht_lin
      let A : ℝ := 1 / Real.sqrt (k : ℝ)
      let B : ℝ := 2 * x * Real.log ((k : ℝ) / x) / (k : ℝ)
      let C : ℝ := (2 * Real.sqrt 2 - 2) * Real.sqrt (L / (k : ℝ))
      let D : ℝ := (2 * L + 2 * Real.log (1 / δ')) / (k : ℝ)
      have hA_pos : 0 < A := by dsimp [A]; positivity
      have hkx_gt1 : 1 < (k : ℝ) / x := (one_lt_div hx0).mpr (by
        have hk2R : (2 : ℝ) ≤ k := by exact_mod_cast hk2
        linarith)
      have hB_pos : 0 < B := by
        dsimp [B]; exact div_pos (mul_pos (by positivity) (Real.log_pos hkx_gt1)) hkR
      have hC_nn : 0 ≤ C := by
        dsimp [C]
        have : (1 : ℝ) ≤ Real.sqrt 2 :=
          (Real.le_sqrt (by norm_num) (by norm_num)).mpr (by norm_num)
        exact mul_nonneg (by linarith) (Real.sqrt_nonneg _)
      have hD_nn : 0 ≤ D := by
        have : 0 ≤ Real.log (1 / δ') := Real.log_nonneg ((one_le_div hδ'0).mpr hδ'1.le)
        dsimp [D]; positivity
      have hB_bd : θ * (-μΔ.quantile u) ≤ B * b := by
        have h1' : θ * (-μΔ.quantile u) ≤ θ * (2 * b * Real.log (1 / q)) :=
          mul_le_mul_of_nonneg_left (hbr_tail.trans_eq htq) hθ0
        have h2' : θ * (2 * b * Real.log (1 / q)) ≤ θ * (2 * b * Real.log ((k : ℝ) / x)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hlogq_le (by positivity)) hθ0
        have h3' : θ * (2 * b * Real.log ((k : ℝ) / x)) = B * b := by
          dsimp [B, x]; field_simp
        linarith
      have hA_bd : θ * (-μΔ.quantile u) ≤ A * ν := by
        dsimp [A]; linarith [show 1 / Real.sqrt (k : ℝ) * ν = ν / Real.sqrt (k : ℝ) by ring]
      have hCA_eq : C / A = (2 * Real.sqrt 2 - 2) * Real.sqrt L := by
        dsimp [C, A]; rw [Real.sqrt_div hL_pos.le]
        have hs_ne : Real.sqrt (k : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hkR).ne'
        field_simp
      have hDB_eq : D / B = (L + Real.log (1 / δ')) / (x * Real.log ((k : ℝ) / x)) := by
        dsimp [D, B]; field_simp
      have hsum_ge1 : 1 ≤ C / A + D / B := by
        rw [hCA_eq, hDB_eq]
        exact regime1_subcase_linear_bound hk2 hx0 hx1 hδ'0 hδ'1 hL2 hdp_mvt
      let m : ℝ := max 0 (θ * (-μΔ.quantile u))
      have hm_nn : 0 ≤ m := le_max_left _ _
      have hm_le_A : m ≤ A * ν := max_le (by positivity) hA_bd
      have hm_le_B : m ≤ B * b := max_le (by positivity) hB_bd
      have hm_le : m ≤ C * ν + D * b := by
        have h1' : C / A * m ≤ C * ν := by
          calc C / A * m ≤ C / A * (A * ν) :=
                mul_le_mul_of_nonneg_left hm_le_A (div_nonneg hC_nn hA_pos.le)
            _ = C / A * A * ν := (mul_assoc _ _ _).symm
            _ = C * ν := by rw [div_mul_cancel₀ _ hA_pos.ne']
        have h2' : D / B * m ≤ D * b := by
          calc D / B * m ≤ D / B * (B * b) :=
                mul_le_mul_of_nonneg_left hm_le_B (div_nonneg hD_nn hB_pos.le)
            _ = D / B * B * b := (mul_assoc _ _ _).symm
            _ = D * b := by rw [div_mul_cancel₀ _ hB_pos.ne']
        calc m = 1 * m := (one_mul m).symm
          _ ≤ (C / A + D / B) * m := mul_le_mul_of_nonneg_right hsum_ge1 hm_nn
          _ = C / A * m + D / B * m := add_mul _ _ _
          _ ≤ C * ν + D * b := add_le_add h1' h2'
      have ht'_ge : 2 * b * Real.log (1 / δ') ≤ subexpTailRadius ν b δ' := le_max_right _ _
      have hCD_le : C * ν + D * b ≤
          (2 * subexpMeanRadius ν b δ k - ε₁) + subexpTailRadius ν b δ' / (k : ℝ) := by
        rw [← hslack]
        have h1' : 2 * b * Real.log (1 / δ') / (k : ℝ) ≤ subexpTailRadius ν b δ' / (k : ℝ) :=
          div_le_div_of_nonneg_right ht'_ge hkR.le
        have h2' : C * ν + D * b =
            ((2 * Real.sqrt 2 - 2) * ν * Real.sqrt (L / (k : ℝ)) + 2 * b * L / (k : ℝ)) +
              2 * b * Real.log (1 / δ') / (k : ℝ) := by dsimp [C, D]; ring
        rw [h2']
        exact add_le_add le_rfl h1'
      exact (le_max_right 0 _).trans (hm_le.trans hCD_le)

/-- Boundary-regime inequality for Regime 2 ($\delta \ge 1/2$) when the DKW radius shift satisfies
$\eta_k(\delta_{\mathrm{ks}}) - \eta_k(\delta_{\mathrm{ks}} + \delta' + \delta - 1/2) < 1 / k$. -/
lemma regime2_caseC_bound {k : ℕ} [NeZero k] (hk2 : 2 ≤ k) (μΔ : Measure ℝ)
    {lam ν b δ δ' δ_ks : ℝ}
    (hν : 0 < ν) (hb : 0 < b)
    (hδ_half : 1 / 2 ≤ δ) (hδ1 : δ < 1) (hδ'0 : 0 < δ')
    (hδks0 : 0 < δ_ks) (hsum1 : δ + δ' + δ_ks < 1)
    (hpos : 0 < 1 - lam - dkwRadius k δ_ks)
    (hr_pos : 1 ≤ Nat.floor (lam * (k : ℝ)))
    (hθ_pos : 0 < lam - (Nat.floor (lam * (k : ℝ)) : ℝ) / (k : ℝ))
    (hcheb : ∀ {q : ℝ}, 0 < q → q < 1 → -ν / Real.sqrt q ≤ μΔ.quantile q)
    (hshift : dkwRadius k δ_ks - dkwRadius k (δ_ks + δ' + δ - 1 / 2) < (k : ℝ)⁻¹) :
    (lam - (Nat.floor (lam * (k : ℝ)) : ℝ) / (k : ℝ)) *
        (-μΔ.quantile (1 - (Nat.floor (lam * (k : ℝ)) : ℝ) / (k : ℝ) -
          dkwRadius k (δ_ks + δ' + δ - 1 / 2))) ≤
      (2 * subexpMeanRadius ν b δ k - 0) + subexpTailRadius ν b δ' / (k : ℝ) := by
  have hkR : (0 : ℝ) < k := Nat.cast_pos.mpr (NeZero.pos k)
  have hδ0 : 0 < δ := by linarith
  have hδ₁_pos : 0 < δ_ks + δ' + δ - 1 / 2 := by linarith
  have hδ₁_lt1 : δ_ks + δ' + δ - 1 / 2 < 1 := by linarith
  let r := Nat.floor (lam * (k : ℝ))
  let θ : ℝ := lam - (r : ℝ) / (k : ℝ)
  let η : ℝ := dkwRadius k δ_ks
  let η₁ : ℝ := dkwRadius k (δ_ks + δ' + δ - 1 / 2)
  have hθ0 : 0 ≤ θ := hθ_pos.le
  have hθ_lt : θ < (k : ℝ)⁻¹ := by
    dsimp only [θ, r]; rw [sub_lt_iff_lt_add, ← one_div, ← add_div, lt_div_iff₀ hkR]
    linarith [Nat.lt_floor_add_one (lam * (k : ℝ))]
  have hη₁_pos : 0 < η₁ := by
    dsimp only [η₁]; rw [dkwRadius_def]; apply Real.sqrt_pos.mpr
    exact div_pos (Real.log_pos ((one_lt_div hδ₁_pos).mpr (by linarith))) (by positivity)
  have hmvt_raw := dkwRadius_sub_ge (k := k) hδks0 (by linarith) hδ₁_lt1.le
  have hη_le : η₁ ≤ η := by
    have : 0 ≤ (δ_ks + δ' + δ - 1 / 2 - δ_ks) / (2.36 * Real.sqrt (k : ℝ)) := by
      apply div_nonneg <;> linarith [Real.sqrt_nonneg (k : ℝ)]
    dsimp only [η, η₁]; linarith
  let u : ℝ := 1 - (r : ℝ) / (k : ℝ) - η₁
  let q : ℝ := θ + (η - η₁)
  have hu_lt1 : u < 1 := by
    have : (0 : ℝ) < (r : ℝ) / (k : ℝ) := div_pos (Nat.cast_pos.mpr hr_pos) hkR
    dsimp [u]; linarith
  have hq_lt_u : q < u := by dsimp [q, u, θ]; linarith
  have hq_pos : 0 < q := by dsimp [q]; linarith
  have hq_lt1 : q < 1 := hq_lt_u.trans hu_lt1
  have hbr_cheb : -μΔ.quantile u ≤ ν / Real.sqrt q := by
    have h1' := (hcheb hq_pos hq_lt1).trans (quantile_mono_Ioo μΔ hq_pos hu_lt1 hq_lt_u.le)
    rw [neg_div] at h1'; linarith
  have hθ_div_q : θ / Real.sqrt q ≤ 1 / Real.sqrt (k : ℝ) := by
    have h1' : Real.sqrt θ ≤ Real.sqrt q := Real.sqrt_le_sqrt (by dsimp [q]; linarith)
    have h2' : θ / Real.sqrt q ≤ Real.sqrt θ := by
      rw [div_le_iff₀ (Real.sqrt_pos.mpr hq_pos)]
      calc θ = Real.sqrt θ * Real.sqrt θ := (Real.mul_self_sqrt hθ0).symm
        _ ≤ Real.sqrt θ * Real.sqrt q := mul_le_mul_of_nonneg_left h1' (Real.sqrt_nonneg _)
    have h3' : Real.sqrt θ ≤ 1 / Real.sqrt (k : ℝ) := by
      rw [one_div, ← Real.sqrt_inv]; exact Real.sqrt_le_sqrt hθ_lt.le
    exact h2'.trans h3'
  have hcheb_bd : θ * (-μΔ.quantile u) ≤ ν / Real.sqrt (k : ℝ) := by
    calc θ * (-μΔ.quantile u)
        ≤ θ * (ν / Real.sqrt q) := mul_le_mul_of_nonneg_left hbr_cheb hθ0
      _ = ν * (θ / Real.sqrt q) := by ring
      _ ≤ ν * (1 / Real.sqrt (k : ℝ)) := mul_le_mul_of_nonneg_left hθ_div_q hν.le
      _ = ν / Real.sqrt (k : ℝ) := by ring
  have hmvt : δ' + δ - 1 / 2 < 2.36 / Real.sqrt (k : ℝ) := by
    have h1' : (δ' + δ - 1 / 2) / (2.36 * Real.sqrt (k : ℝ)) < (k : ℝ)⁻¹ := by
      have : δ_ks + δ' + δ - 1 / 2 - δ_ks = δ' + δ - 1 / 2 := by ring
      rw [this] at hmvt_raw; exact hmvt_raw.trans_lt hshift
    rw [div_lt_iff₀ (by positivity)] at h1'
    rw [lt_div_iff₀ (Real.sqrt_pos.mpr hkR)]
    have hsq : Real.sqrt (k : ℝ) * Real.sqrt (k : ℝ) = (k : ℝ) := Real.mul_self_sqrt hkR.le
    have hinv : (k : ℝ)⁻¹ * (2.36 * Real.sqrt (k : ℝ)) * Real.sqrt (k : ℝ) = 2.36 := by
      rw [mul_assoc, mul_assoc, hsq]; field_simp
    nlinarith [Real.sqrt_pos.mpr hkR]
  have hnum := regime2_numeric_bound hδ_half hδ'0 (by linarith) hk2 hmvt
  have hmul := mul_le_mul_of_nonneg_left hnum (div_nonneg hν.le (Real.sqrt_nonneg (k : ℝ)))
  have hL_pos : 0 < Real.log (1 / δ) := Real.log_pos ((one_lt_div hδ0).mpr hδ1)
  have h2mean_eq : 2 * subexpMeanRadius ν b δ k =
      2 * Real.sqrt 2 * ν * Real.sqrt (Real.log (1 / δ) / (k : ℝ)) +
        2 * b * Real.log (1 / δ) / (k : ℝ) := by
    rw [subexpMeanRadius_def]
    have hsq : Real.sqrt (2 * ν ^ 2 * Real.log (1 / δ) / (k : ℝ)) =
        Real.sqrt 2 * ν * Real.sqrt (Real.log (1 / δ) / (k : ℝ)) := by
      have h1 : 2 * ν ^ 2 * Real.log (1 / δ) / (k : ℝ) =
          2 * ν ^ 2 * (Real.log (1 / δ) / (k : ℝ)) := by ring
      rw [h1, Real.sqrt_mul (by positivity), Real.sqrt_mul zero_le_two, Real.sqrt_sq hν.le]
    rw [hsq]; ring
  have hterm1 : ν / Real.sqrt (k : ℝ) * (2 * Real.sqrt (2 * Real.log (1 / δ))) ≤
      2 * subexpMeanRadius ν b δ k := by
    rw [h2mean_eq]
    have h1' : ν / Real.sqrt (k : ℝ) * (2 * Real.sqrt (2 * Real.log (1 / δ))) =
        2 * Real.sqrt 2 * ν * Real.sqrt (Real.log (1 / δ) / (k : ℝ)) := by
      rw [Real.sqrt_mul zero_le_two, Real.sqrt_div hL_pos.le]; ring
    have h2b_nn : 0 ≤ 2 * b * Real.log (1 / δ) / (k : ℝ) := by positivity
    linarith
  have hterm2 : ν / Real.sqrt (k : ℝ) *
      (2 * Real.sqrt (Real.log (1 / δ')) / Real.sqrt (k : ℝ)) ≤
      subexpTailRadius ν b δ' / (k : ℝ) := by
    have hsq : Real.sqrt (k : ℝ) * Real.sqrt (k : ℝ) = (k : ℝ) := Real.mul_self_sqrt hkR.le
    have h1' : ν / Real.sqrt (k : ℝ) *
        (2 * Real.sqrt (Real.log (1 / δ')) / Real.sqrt (k : ℝ)) =
        (2 * ν * Real.sqrt (Real.log (1 / δ'))) / (k : ℝ) := by
      rw [div_mul_div_comm, hsq]; ring
    rw [h1']
    exact div_le_div_of_nonneg_right (le_max_left _ _) hkR.le
  rw [mul_add, mul_one] at hmul
  linarith

end ShiftedTelescoping

end Papers.arxiv_2506_06409
