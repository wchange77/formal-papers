module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xabier de Juan, Santiago Mazuelas, "On the
   Optimality of the Median-of-Means Estimator under Adversarial Contamination",
   arXiv:2510.07867 (v1), https://arxiv.org/abs/2510.07867, DOI:
   https://doi.org/10.52202/085713-1138. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2510_07867.Defs
public import TauCeti.Probability.Moments.SubExponential

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Probability.Moments.SubGaussian
import Papers.arxiv_2510_07867.FastBerryEsseen
import Papers.arxiv_2510_07867.HeavyTails
import TauCeti.Probability.Cdf

/-!
# Light-Tailed Median-of-Means Upper Bounds

This module formalizes the light-tailed Median-of-Means (MoM) estimation error upper bounds from
Section 4 and Appendices A.3–A.5 of Xabier de Juan and Santiago Mazuelas, *"On the Optimality of
the Median-of-Means Estimator under Adversarial Contamination"* (`arXiv:2510.07867v1`, NeurIPS
2025).

## Main declarations

- `Papers.«arxiv-2510.07867».stdNormalQuantile_one_half_add_le_three_mul`: Minsker's linear
  standard normal quantile bound $\Phi^{-1}(1 / 2 + z) \le 3 z$ for $z \in [0, 1 / 3]$.
- `Papers.«arxiv-2510.07867».mom_error_le_normalApproxGap_prob`,
  `Papers.«arxiv-2510.07867».mom_error_le_normalApproxGap_prob_of_dvd`: high-probability MoM
  estimation error bound in terms of the normal-approximation discrepancy $g(m)$ (`Lemma A.2`).
- `Papers.«arxiv-2510.07867».hasSubexponentialMGF_of_memSubExponentialClass`: centered
  sub-exponential moment-generating-function bound for $\mathrm{p} \in \mathcal{P}_{\mathrm{SE}}$.
- `Papers.«arxiv-2510.07867».mom_subexponential_upper_bound`: $O(\sqrt{\log(2 / \delta) / n} +
  \alpha^{2/3})$ MoM error upper bound over the sub-exponential class $\mathcal{P}_{\mathrm{SE}}$
  (`Theorem 4.1`).
- `Papers.«arxiv-2510.07867».mom_subgaussian_moment_matched_upper_bound`:
  $O(\sqrt{\log(2 / \delta) / n} + \alpha^{s / (s + 1)})$ MoM error upper bound over the
  moment-matched sub-Gaussian class $\mathcal{P}_{\mathrm{SG}}^s$ (`Theorem 4.3`).

## Source correspondence

- Standard normal quantile bound (`\citep[Lemma 4]{minsker}`, `apendice.tex:270`) ->
  `stdNormalQuantile_one_half_add_le_three_mul`
- Lemma A.2 (`\label{lemma:SG}`, `apendice.tex:240-276`) ->
  `mom_error_le_normalApproxGap_prob`, `mom_error_le_normalApproxGap_prob_of_dvd`
- Theorem 4.1 (`\label{thm:SE}`, `paper.tex:386-395`, proof `apendice.tex:277-297`) ->
  `mom_subexponential_upper_bound`
- Theorem 4.3 (`\label{thm:SG_s}`, `paper.tex:447-455`, proof `apendice.tex:302-327`) ->
  `mom_subgaussian_moment_matched_upper_bound`

## Formalization notes

- Lemma A.2 (`apendice.tex:243`) omits the sign condition $\alpha n / k + g(m) < 1 / 3$ needed to
  invert $\delta > 2 \exp(-2 k (1 / 3 - \alpha n / k - g(m))^2)$ into
  $\sqrt{\log(2 / \delta) / (2 k)} + \alpha n / k + g(m) < 1 / 3$ (`apendice.tex:265`), and writes
  $\alpha m$ instead of $\alpha n / k$ when $k \nmid n$. Both are stated explicitly here (with the
  $k \mid n$ specialization proved alongside).
-/

public section

namespace Papers.arxiv_2510_07867

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

/-! ### 1. Standard Normal Quantile Bound and Local MoM Quantile Concentration -/

private lemma one_sub_add_sq_div_two_sub_cube_div_six_le_exp_neg {u : ℝ} (hu : 0 ≤ u) :
    1 - u + u ^ 2 / 2 - u ^ 3 / 6 ≤ Real.exp (-u) := by
  let h : ℝ → ℝ := fun t ↦ Real.exp (-t) - (1 - t + t ^ 2 / 2)
  have hhderiv : ∀ t : ℝ, HasDerivAt h ((1 - t) - Real.exp (-t)) t := fun t ↦ by
    have ht1 : HasDerivAt (fun s : ℝ ↦ Real.exp (-s)) (-Real.exp (-t)) t := by
      simpa using (hasDerivAt_neg t).exp
    have ht2 : HasDerivAt (fun s : ℝ ↦ 1 - s + s ^ 2 / 2) (-(1 - t)) t := by
      have hp2 := (hasDerivAt_pow 2 t).div_const 2
      exact (((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)).add hp2).congr_deriv (by ring)
    exact (ht1.sub ht2).congr_deriv (by ring)
  have hh_nonpos : ∀ t : ℝ, 0 ≤ t → h t ≤ 0 := fun t ht ↦ by
    rcases eq_or_lt_of_le ht with rfl | ht_pos
    · dsimp [h]; simp
    · obtain ⟨c, _, hc⟩ := exists_hasDerivAt_eq_slope h (fun s ↦ (1 - s) - Real.exp (-s)) ht_pos
        (fun s _ ↦ (hhderiv s).continuousAt.continuousWithinAt) (fun s _ ↦ hhderiv s)
      have hh0 : h 0 = 0 := by dsimp [h]; simp
      have hc_le : (1 - c) - Real.exp (-c) ≤ 0 := by linarith [Real.one_sub_le_exp_neg c]
      rw [hh0, sub_zero, sub_zero, eq_div_iff ht_pos.ne'] at hc
      nlinarith
  let g : ℝ → ℝ := fun x ↦ Real.exp (-x) - (1 - x + x ^ 2 / 2 - x ^ 3 / 6)
  have hgderiv : ∀ x : ℝ, HasDerivAt g (-h x) x := fun x ↦ by
    have h1 : HasDerivAt (fun t : ℝ ↦ Real.exp (-t)) (-Real.exp (-x)) x := by
      simpa using (hasDerivAt_neg x).exp
    have h2 : HasDerivAt (fun t : ℝ ↦ 1 - t + t ^ 2 / 2 - t ^ 3 / 6)
        (-(1 - x + x ^ 2 / 2)) x := by
      have hp2 := (hasDerivAt_pow 2 x).div_const 2
      have hp3 := (hasDerivAt_pow 3 x).div_const 6
      exact ((((hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x)).add hp2).sub hp3).congr_deriv
        (by ring)
    exact (h1.sub h2).congr_deriv (by dsimp [h]; ring)
  have hg_nonneg : 0 ≤ g u := by
    rcases eq_or_lt_of_le hu with rfl | hu_pos
    · dsimp [g]; simp
    · obtain ⟨c, hc_mem, hc⟩ := exists_hasDerivAt_eq_slope g (fun x ↦ -h x) hu_pos
        (fun s _ ↦ (hgderiv s).continuousAt.continuousWithinAt) (fun s _ ↦ hgderiv s)
      have hg0 : g 0 = 0 := by dsimp [g]; simp
      have hc_ge : 0 ≤ -h c := by linarith [hh_nonpos c hc_mem.1.le]
      rw [hg0, sub_zero, sub_zero, eq_div_iff hu_pos.ne'] at hc
      nlinarith
  dsimp [g] at hg_nonneg
  linarith

private lemma five_sixths_le_stdNormalCdf_one : (5 / 6 : ℝ) ≤ stdNormalCdf 1 := by
  have hcdf : stdNormalCdf 1 - 1 / 2 =
      ∫ t in (0 : ℝ)..1, gaussianPDFReal 0 1 t := by
    rw [stdNormalCdf_def, TauCeti.Probability.intervalIntegral_gaussianPDFReal,
      TauCeti.Probability.cdf_gaussianReal_eq (0 : ℝ) one_ne_zero 1,
      ← TauCeti.Probability.cdf_gaussianReal_self 0 one_ne_zero,
      TauCeti.Probability.cdf_gaussianReal_eq (0 : ℝ) one_ne_zero 0]
    simp; ring
  have hlow : ∀ t ∈ Icc (0 : ℝ) 1,
      (Real.sqrt (2 * Real.pi))⁻¹ * (1 - t ^ 2 / 2 + t ^ 4 / 8 - t ^ 6 / 48) ≤
        gaussianPDFReal 0 1 t := fun t _ ↦ by
    rw [gaussianPDFReal_def]
    simp only [NNReal.coe_one, mul_one, sub_zero]
    have hexp := one_sub_add_sq_div_two_sub_cube_div_six_le_exp_neg
      (u := t ^ 2 / 2) (by positivity)
    have hpoly : 1 - t ^ 2 / 2 + t ^ 4 / 8 - t ^ 6 / 48 =
        1 - t ^ 2 / 2 + (t ^ 2 / 2) ^ 2 / 2 - (t ^ 2 / 2) ^ 3 / 6 := by ring
    have hexp_eq : Real.exp (-(t ^ 2) / 2) = Real.exp (-(t ^ 2 / 2)) := by ring_nf
    rw [hpoly, hexp_eq]
    exact mul_le_mul_of_nonneg_left hexp (by positivity)
  let p_poly : ℝ → ℝ := fun t ↦ 1 - t ^ 2 / 2 + t ^ 4 / 8 - t ^ 6 / 48
  have hp_int : ∫ t in (0 : ℝ)..1, p_poly t = (479 / 560 : ℝ) := by
    have hd : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun s : ℝ ↦ s - s ^ 3 / 6 + s ^ 5 / 40 - s ^ 7 / 336) (p_poly t) t :=
      fun t _ ↦ ((((hasDerivAt_id t).sub ((hasDerivAt_pow 3 t).div_const 6)).add
        ((hasDerivAt_pow 5 t).div_const 40)).sub
        ((hasDerivAt_pow 7 t).div_const 336)).congr_deriv (by dsimp [p_poly]; ring)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      ((by fun_prop : Continuous p_poly).intervalIntegrable 0 1)]
    norm_num
  have hpdf_cont : Continuous (gaussianPDFReal 0 1) := by rw [gaussianPDFReal_def]; fun_prop
  have hint_low : (Real.sqrt (2 * Real.pi))⁻¹ * (479 / 560 : ℝ) ≤
      ∫ t in (0 : ℝ)..1, gaussianPDFReal 0 1 t := by
    have hm := intervalIntegral.integral_mono_on (μ := volume) (by norm_num)
      ((by fun_prop :
        Continuous fun t ↦ (Real.sqrt (2 * Real.pi))⁻¹ * p_poly t).intervalIntegrable 0 1)
      (hpdf_cont.intervalIntegrable 0 1) hlow
    rwa [intervalIntegral.integral_const_mul, hp_int] at hm
  have hpi : Real.pi < 3.15 := Real.pi_lt_d2
  have hsqrt_lt : Real.sqrt (2 * Real.pi) < 3 * (479 / 560 : ℝ) := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3 * (479 / 560))]
    exact Real.sqrt_lt_sqrt (by positivity) (by nlinarith)
  have hratio : (1 / 3 : ℝ) ≤ (Real.sqrt (2 * Real.pi))⁻¹ * (479 / 560 : ℝ) := by
    rw [← div_eq_inv_mul, le_div_iff₀ (Real.sqrt_pos.mpr (by positivity))]; linarith
  linarith

private lemma one_half_add_le_stdNormalCdf_three_mul {z : ℝ} (hz0 : 0 ≤ z) (hz1 : z ≤ 1 / 3) :
    1 / 2 + z ≤ stdNormalCdf (3 * z) := by
  rcases eq_or_lt_of_le hz0 with rfl | hz_pos
  · simp [stdNormalCdf_zero]
  · rcases eq_or_lt_of_le hz1 with rfl | hz_lt
    · rw [show (1 / 2 : ℝ) + 1 / 3 = 5 / 6 by norm_num, show (3 : ℝ) * (1 / 3) = 1 by norm_num]
      exact five_sixths_le_stdNormalCdf_one
    · by_contra hlt
      push Not at hlt
      rw [stdNormalCdf_def] at hlt
      let g : ℝ → ℝ := fun u ↦ cdf (gaussianReal 0 1) (3 * u) - (1 / 2 + u)
      have hg0 : g 0 = 0 := by
        dsimp [g]; rw [mul_zero, ← stdNormalCdf_def, stdNormalCdf_zero]; norm_num
      have hg1 : 0 ≤ g (1 / 3) := by
        dsimp [g]
        have h5 := five_sixths_le_stdNormalCdf_one
        rw [stdNormalCdf_def] at h5
        linarith [show (3 : ℝ) * (1 / 3) = 1 by norm_num]
      have hgz : g z < 0 := by dsimp [g]; exact sub_neg.mpr hlt
      have hgderiv : ∀ u : ℝ, HasDerivAt g (3 * gaussianPDFReal 0 1 (3 * u) - 1) u := fun u ↦ by
        have hcdf := (TauCeti.Probability.hasDerivAt_cdf_gaussianReal 0 one_ne_zero (3 * u)).comp
          u ((hasDerivAt_id u).const_mul (3 : ℝ))
        exact (hcdf.sub ((hasDerivAt_id u).const_add (1 / 2 : ℝ))).congr_deriv (by ring)
      obtain ⟨c₁, hc₁_mem, hc₁⟩ := exists_hasDerivAt_eq_slope g
        (fun u ↦ 3 * gaussianPDFReal 0 1 (3 * u) - 1) hz_pos
        (fun u _ ↦ (hgderiv u).continuousAt.continuousWithinAt) (fun u _ ↦ hgderiv u)
      obtain ⟨c₂, hc₂_mem, hc₂⟩ := exists_hasDerivAt_eq_slope g
        (fun u ↦ 3 * gaussianPDFReal 0 1 (3 * u) - 1) hz_lt
        (fun u _ ↦ (hgderiv u).continuousAt.continuousWithinAt) (fun u _ ↦ hgderiv u)
      have hslope1 : 3 * gaussianPDFReal 0 1 (3 * c₁) - 1 < 0 := by
        rw [hc₁, hg0, sub_zero, sub_zero]; exact div_neg_of_neg_of_pos hgz hz_pos
      have hslope2 : 0 < 3 * gaussianPDFReal 0 1 (3 * c₂) - 1 := by
        rw [hc₂]; exact div_pos (by linarith) (sub_pos.mpr hz_lt)
      have hpdf_anti : gaussianPDFReal 0 1 (3 * c₂) ≤ gaussianPDFReal 0 1 (3 * c₁) := by
        have hd1 := congrFun (gaussianPDFReal_def 0 1) (3 * c₁)
        have hd2 := congrFun (gaussianPDFReal_def 0 1) (3 * c₂)
        simp only [NNReal.coe_one, mul_one, sub_zero] at hd1 hd2
        have hc1_pos : 0 ≤ c₁ := hc₁_mem.1.le
        have hc1_lt_c2 : c₁ < c₂ := hc₁_mem.2.trans hc₂_mem.1
        have hexp_le : -((3 * c₂) ^ 2) / 2 ≤ -((3 * c₁) ^ 2) / 2 := by nlinarith
        rw [hd1, hd2]
        exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp_le) (by positivity)
      linarith

/-- Standard normal quantile linear upper bound (`\citep[Lemma 4]{minsker}`, `apendice.tex:270`):
for all $z \in [0, 1 / 3]$, $\Phi^{-1}(1 / 2 + z) \le 3 z$. -/
theorem stdNormalQuantile_one_half_add_le_three_mul {z : ℝ} (hz0 : 0 ≤ z) (hz1 : z ≤ 1 / 3) :
    (gaussianReal 0 1).quantile (1 / 2 + z) ≤ 3 * z := by
  rcases eq_or_lt_of_le hz1 with rfl | hz_lt
  · have hq : (gaussianReal 0 1).quantile (5 / 6) ≤ 1 := by
      rw [Measure.quantile_le_iff _ (by norm_num) (by norm_num)]
      have h5 := five_sixths_le_stdNormalCdf_one
      rwa [stdNormalCdf_def] at h5
    linarith [show (1 / 2 : ℝ) + 1 / 3 = 5 / 6 by norm_num,
      show (3 : ℝ) * (1 / 3) = 1 by norm_num]
  · rw [Measure.quantile_le_iff _ (by linarith) (by linarith)]
    have hle := one_half_add_le_stdNormalCdf_three_mul hz0 hz1
    rwa [stdNormalCdf_def] at hle

private lemma continuous_cdf_stdNormal : Continuous (cdf (gaussianReal 0 1)) :=
  continuous_iff_continuousAt.mpr fun x ↦
    (TauCeti.Probability.hasDerivAt_cdf_gaussianReal 0 one_ne_zero x).continuousAt

private lemma centeredMeanQuantile_one_half_add_le {p : Measure ℝ}
    {m : ℕ} {ε : ℝ} (hε0 : 0 ≤ ε) (hε_lt : ε + normalApproxGap p m < 1 / 2) :
    centeredMeanQuantile p m (1 / 2 + ε) ≤
      (distStdDev p / Real.sqrt m) *
        (gaussianReal 0 1).quantile (1 / 2 + ε + normalApproxGap p m) := by
  have hg0 : 0 ≤ normalApproxGap p m := normalApproxGap_nonneg p m
  have hr_mem : 1 / 2 + ε + normalApproxGap p m ∈ Ioo (0 : ℝ) 1 :=
    ⟨by linarith, by linarith⟩
  let t : ℝ := (gaussianReal 0 1).quantile (1 / 2 + ε + normalApproxGap p m)
  have hcdf_t : stdNormalCdf t = 1 / 2 + ε + normalApproxGap p m := by
    rw [stdNormalCdf_def]
    exact Measure.cdf_quantile _ continuous_cdf_stdNormal hr_mem.1 hr_mem.2
  have hgap := abs_centeredMeanCdf_sub_stdNormalCdf_le_normalApproxGap p m t
  have hfm : 1 / 2 + ε ≤ centeredMeanCdf p m ((distStdDev p / Real.sqrt m) * t) := by
    rw [abs_le] at hgap; rw [div_mul_eq_mul_div]; linarith
  rw [centeredMeanQuantile_def, Measure.quantile_le_iff _ (by linarith) (by linarith),
    ← centeredMeanCdf_def]
  exact hfm

private lemma sigma_div_sqrt_pos_of_normalApproxGap_lt_half {p : Measure ℝ}
    {m : ℕ} (hgap : normalApproxGap p m < 1 / 2) :
    0 < distStdDev p / Real.sqrt m := by
  by_contra hle
  push Not at hle
  have hzero : distStdDev p / Real.sqrt m = 0 :=
    le_antisymm hle (div_nonneg (distStdDev_nonneg p) (Real.sqrt_nonneg m))
  have hconst : ∀ t : ℝ, distStdDev p * t / Real.sqrt m = 0 := fun t ↦ by
    rw [← div_mul_eq_mul_div, hzero, zero_mul]
  let c : ℝ := centeredMeanCdf p m 0
  let η : ℝ := (1 / 2 - normalApproxGap p m) / 2
  have hη : 0 < η := by dsimp [η]; linarith
  rcases le_total c (1 / 2) with hc | hc
  · obtain ⟨t, ht⟩ :=
      ((ProbabilityTheory.tendsto_cdf_atTop (μ := gaussianReal 0 1)).eventually
        (Ioi_mem_nhds (by linarith : 1 - η < 1))).exists
    have hgap_t := abs_centeredMeanCdf_sub_stdNormalCdf_le_normalApproxGap p m t
    rw [hconst t, stdNormalCdf_def] at hgap_t
    have hsub : -normalApproxGap p m ≤ c - cdf (gaussianReal 0 1) t := (abs_le.mp hgap_t).1
    dsimp [η] at ht; linarith
  · obtain ⟨t, ht⟩ :=
      ((ProbabilityTheory.tendsto_cdf_atBot (μ := gaussianReal 0 1)).eventually
        (Iio_mem_nhds (by linarith : (0 : ℝ) < η))).exists
    have hgap_t := abs_centeredMeanCdf_sub_stdNormalCdf_le_normalApproxGap p m t
    rw [hconst t, stdNormalCdf_def] at hgap_t
    have hsub : c - cdf (gaussianReal 0 1) t ≤ normalApproxGap p m := (abs_le.mp hgap_t).2
    dsimp [η] at ht; linarith

private lemma neg_centeredMeanQuantile_one_half_sub_le {p : Measure ℝ}
    {m : ℕ} {ε : ℝ} (hε0 : 0 ≤ ε) (hε_lt : ε + normalApproxGap p m < 1 / 2) :
    -centeredMeanQuantile p m (1 / 2 - ε) ≤
      (distStdDev p / Real.sqrt m) *
        (gaussianReal 0 1).quantile (1 / 2 + ε + normalApproxGap p m) := by
  have hg0 : 0 ≤ normalApproxGap p m := normalApproxGap_nonneg p m
  have hσm : 0 < distStdDev p / Real.sqrt m :=
    sigma_div_sqrt_pos_of_normalApproxGap_lt_half (by linarith)
  let σm : ℝ := distStdDev p / Real.sqrt m
  let g : ℝ := normalApproxGap p m
  let t₀ : ℝ := (gaussianReal 0 1).quantile (1 / 2 + ε + g)
  change -centeredMeanQuantile p m (1 / 2 - ε) ≤ σm * t₀
  rw [neg_le]
  refine le_of_forall_lt fun y hy ↦ ?_
  let s : ℝ := y / σm
  have hs_lt : s < -t₀ := by
    rw [div_lt_iff₀ hσm]; linarith [show (-t₀) * σm = -(σm * t₀) by ring]
  have hcdf_lt : stdNormalCdf s < stdNormalCdf (-t₀) := by
    rw [stdNormalCdf_def]
    exact TauCeti.Probability.strictMono_cdf_gaussianReal 0 one_ne_zero hs_lt
  have hcdf_t₀ : stdNormalCdf t₀ = 1 / 2 + ε + g := by
    rw [stdNormalCdf_def]
    exact Measure.cdf_quantile _ continuous_cdf_stdNormal (by linarith) (by linarith)
  have hcdf_neg : stdNormalCdf (-t₀) = 1 / 2 - ε - g := by
    rw [stdNormalCdf_neg, hcdf_t₀]; ring
  have hgap_s := abs_centeredMeanCdf_sub_stdNormalCdf_le_normalApproxGap p m s
  have harg_s : distStdDev p * s / Real.sqrt m = y := by
    dsimp [s, σm]; rw [← div_mul_eq_mul_div, mul_div_cancel₀ _ hσm.ne']
  rw [harg_s] at hgap_s
  rw [centeredMeanQuantile_def,
    Measure.lt_quantile_iff (centeredMeanLaw p m) (by linarith) (by linarith),
    ← centeredMeanCdf_def]
  have := (abs_le.mp hgap_s).2
  linarith

/-! ### 2. Lemma A.2: MoM Upper Bound via Normal Approximation Discrepancy -/

private lemma two_mul_exp_neg_lt_iff {A δ : ℝ} (hδ0 : 0 < δ) :
    2 * Real.exp (-A) < δ ↔ Real.log (2 / δ) < A := by
  constructor
  · intro h
    have hexp : 2 / δ < Real.exp A := by
      rw [div_lt_iff₀ hδ0]
      calc (2 : ℝ) = 2 * Real.exp (-A) * Real.exp A := by rw [mul_assoc, ← Real.exp_add]; simp
        _ < δ * Real.exp A := mul_lt_mul_of_pos_right h (Real.exp_pos A)
        _ = Real.exp A * δ := mul_comm _ _
    simpa [Real.log_exp] using Real.log_lt_log (by positivity) hexp
  · intro h
    have hexp : 2 / δ < Real.exp A := by
      rw [← Real.exp_log (div_pos zero_lt_two hδ0)]; exact Real.exp_lt_exp.mpr h
    rw [div_lt_iff₀ hδ0] at hexp
    calc 2 * Real.exp (-A) < Real.exp A * δ * Real.exp (-A) :=
          mul_lt_mul_of_pos_right hexp (Real.exp_pos (-A))
      _ = δ * (Real.exp A * Real.exp (-A)) := by ring
      _ = δ := by rw [← Real.exp_add]; simp

private lemma inv_nat_div_le_two_mul_div {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    1 / ((n / k : ℕ) : ℝ) ≤ 2 * (k : ℝ) / (n : ℝ) := by
  have hm1 : 1 ≤ n / k := Nat.div_pos hkn hk1
  have hm0 : (0 : ℝ) < ((n / k : ℕ) : ℝ) := by exact_mod_cast hm1
  have hn0 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (hk1.trans hkn)
  have hlt : n < k * (n / k + 1) := Nat.lt_mul_div_succ n hk1
  have hle : n ≤ 2 * k * (n / k) := hlt.le.trans <| by
    rw [mul_comm 2 k, mul_assoc]; exact Nat.mul_le_mul_left k (by omega)
  have hleR : (n : ℝ) ≤ 2 * (k : ℝ) * ((n / k : ℕ) : ℝ) := by exact_mod_cast hle
  rw [div_le_div_iff₀ hm0 hn0]; linarith

/-- Lemma A.2 (`\label{lemma:SG}`, `apendice.tex:240-276`): high-probability bound on the
Median-of-Means estimation error in terms of the uniform normal-approximation discrepancy $g(m)$
for $m = \lfloor n / k \rfloor$. -/
theorem mom_error_le_normalApproxGap_prob {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {n k : ℕ} [NeZero k] (hkn : k ≤ n)
    {α : ℝ} (hα0 : 0 ≤ α) (hαk : 2 * α * (n : ℝ) < (k : ℝ))
    {blocks : Fin k → Finset (Fin n)} (hblocks : IsDisjointBlockFamily blocks)
    {p : Measure ℝ} (hint : Integrable (id : ℝ → ℝ) p)
    {Xstar X : Fin n → Ω → ℝ} (hcont : IsAlphaContaminated p α Xstar X P)
    (hgap : α * (n : ℝ) / k + normalApproxGap p (n / k) < 1 / 3)
    {δ : ℝ} (hδ : 2 * Real.exp (-2 * (k : ℝ) *
      (1 / 3 - α * (n : ℝ) / k - normalApproxGap p (n / k)) ^ 2) < δ)
    (hδ1 : δ ≤ 1) :
    1 - δ ≤ P.real {ω | |medianOfMeans blocks (X · ω) - distMean p| ≤
      6 * distStdDev p * (Real.sqrt (Real.log (2 / δ) / n) + α * Real.sqrt (n / k : ℕ) +
        normalApproxGap p (n / k) / Real.sqrt (n / k : ℕ))} := by
  have _ : IsProbabilityMeasure p :=
    (hcont.hasLaw_clean ⟨0, by have := NeZero.pos k; omega⟩).isProbabilityMeasure_iff.mp
      inferInstance
  have hk1 : 1 ≤ k := NeZero.one_le
  have hk0 : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk1
  have hn0 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (hk1.trans hkn)
  let m := n / k
  have hm1 : 1 ≤ m := Nat.div_pos hkn hk1
  have hm0 : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm1
  have hsqrt_m_pos : 0 < Real.sqrt (m : ℝ) := Real.sqrt_pos.mpr hm0
  have hδ0 : 0 < δ := lt_trans (by positivity) hδ
  have hlog_pos : 0 < Real.log (2 / δ) := Real.log_pos ((one_lt_div hδ0).mpr (by linarith))
  let g : ℝ := normalApproxGap p m
  have hg0 : 0 ≤ g := normalApproxGap_nonneg p m
  have hsub_pos : 0 < 1 / 3 - α * (n : ℝ) / k - g := by dsimp [g]; linarith
  have hlog_lt : Real.log (2 / δ) < 2 * (k : ℝ) * (1 / 3 - α * (n : ℝ) / k - g) ^ 2 := by
    refine (two_mul_exp_neg_lt_iff hδ0).mp ?_
    simpa [g, neg_mul] using hδ
  let η : ℝ := Real.sqrt (Real.log (2 / δ) / (2 * k))
  have hη0 : 0 ≤ η := Real.sqrt_nonneg _
  have hη_lt : η < 1 / 3 - α * (n : ℝ) / k - g := by
    rw [← Real.sqrt_sq hsub_pos.le]
    exact Real.sqrt_lt_sqrt (div_nonneg hlog_pos.le (by positivity))
      ((div_lt_iff₀ (by positivity)).mpr (by linarith))
  have hδ_mom : 2 * Real.exp (-2 * (k : ℝ) * (1 / 2 - α * (n : ℝ) / k) ^ 2) < δ := by
    have hsq_le : (1 / 3 - α * (n : ℝ) / k - g) ^ 2 ≤ (1 / 2 - α * (n : ℝ) / k) ^ 2 := by
      have h1 : 1 / 3 - α * (n : ℝ) / k - g ≤ 1 / 2 - α * (n : ℝ) / k := by linarith
      exact pow_le_pow_left₀ hsub_pos.le h1 2
    have hexp_le :
        2 * Real.exp (-2 * (k : ℝ) * (1 / 2 - α * (n : ℝ) / k) ^ 2) ≤
          2 * Real.exp (-2 * (k : ℝ) * (1 / 3 - α * (n : ℝ) / k - g) ^ 2) :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith)) zero_le_two
    exact hexp_le.trans_lt (by simpa [g] using hδ)
  let ε : ℝ := η + α * (n : ℝ) / k
  have hε0 : 0 ≤ ε := add_nonneg hη0 (div_nonneg (mul_nonneg hα0 hn0.le) hk0.le)
  have hεg_lt : ε + g < 1 / 3 := by dsimp [ε]; linarith
  have hq_std : (gaussianReal 0 1).quantile (1 / 2 + ε + g) ≤ 3 * (ε + g) := by
    rw [add_assoc]
    exact stdNormalQuantile_one_half_add_le_three_mul (by linarith) hεg_lt.le
  have hq_max :
      max (centeredMeanQuantile p m (1 / 2 + ε)) (-centeredMeanQuantile p m (1 / 2 - ε)) ≤
        (distStdDev p / Real.sqrt m) * (3 * (ε + g)) :=
    (max_le (centeredMeanQuantile_one_half_add_le hε0 (by linarith))
      (neg_centeredMeanQuantile_one_half_sub_le hε0 (by linarith))).trans
      (mul_le_mul_of_nonneg_left hq_std
        (div_nonneg (distStdDev_nonneg p) (Real.sqrt_nonneg m)))
  have hinv_m : 1 / (m : ℝ) ≤ 2 * (k : ℝ) / (n : ℝ) := inv_nat_div_le_two_mul_div hk1 hkn
  have hm_sqrt : 1 / Real.sqrt (m : ℝ) ≤ Real.sqrt (2 * (k : ℝ) / (n : ℝ)) := by
    rw [← Real.sqrt_one, ← Real.sqrt_div zero_le_one]
    exact Real.sqrt_le_sqrt hinv_m
  have hterm1 : η / Real.sqrt (m : ℝ) ≤ Real.sqrt (Real.log (2 / δ) / n) := by
    rw [div_eq_mul_one_div, mul_comm η]
    refine (mul_le_mul_of_nonneg_right hm_sqrt hη0).trans_eq ?_
    dsimp [η]
    rw [← Real.sqrt_mul (by positivity)]
    congr 1; field_simp [hk0.ne', hn0.ne']
  have hnk_le : (n : ℝ) / k ≤ 2 * (m : ℝ) := by
    rw [div_le_iff₀ hk0]
    have hlt : n < k * (m + 1) := Nat.lt_mul_div_succ n hk1
    have hle : n ≤ k * (2 * m) := hlt.le.trans (Nat.mul_le_mul_left k (by omega))
    have hleR : (n : ℝ) ≤ (k : ℝ) * (2 * (m : ℝ)) := by exact_mod_cast hle
    linarith
  have hterm2 : (α * (n : ℝ) / k) / Real.sqrt (m : ℝ) ≤ 2 * (α * Real.sqrt (m : ℝ)) := by
    have hdiv_le : (α * (n : ℝ) / k) / Real.sqrt (m : ℝ) ≤
        (α * (2 * (m : ℝ))) / Real.sqrt (m : ℝ) := by
      have : α * (n : ℝ) / k ≤ α * (2 * (m : ℝ)) := by
        rw [mul_div_assoc]; exact mul_le_mul_of_nonneg_left hnk_le hα0
      exact div_le_div_of_nonneg_right this hsqrt_m_pos.le
    refine hdiv_le.trans_eq ?_
    have hm_sq : (m : ℝ) = Real.sqrt (m : ℝ) * Real.sqrt (m : ℝ) :=
      (Real.mul_self_sqrt hm0.le).symm
    nth_rw 1 [hm_sq]
    field_simp [hsqrt_m_pos.ne']
  have hbound_rhs :
      (distStdDev p / Real.sqrt m) * (3 * (ε + g)) ≤
        6 * distStdDev p * (Real.sqrt (Real.log (2 / δ) / n) + α * Real.sqrt (m : ℝ) +
          g / Real.sqrt (m : ℝ)) := by
    have hσ := distStdDev_nonneg p
    have h1 : 3 * (η / Real.sqrt (m : ℝ)) ≤ 6 * Real.sqrt (Real.log (2 / δ) / n) := by
      have := Real.sqrt_nonneg (Real.log (2 / δ) / n)
      linarith
    have h2 : 3 * ((α * (n : ℝ) / k) / Real.sqrt (m : ℝ)) ≤ 6 * (α * Real.sqrt (m : ℝ)) := by
      linarith
    have h3 : 3 * (g / Real.sqrt (m : ℝ)) ≤ 6 * (g / Real.sqrt (m : ℝ)) := by
      have : 0 ≤ g / Real.sqrt (m : ℝ) := div_nonneg hg0 hsqrt_m_pos.le
      linarith
    have heq1 : (distStdDev p / Real.sqrt m) * (3 * (ε + g)) =
        distStdDev p * (3 * (η / Real.sqrt (m : ℝ)) +
          3 * ((α * (n : ℝ) / k) / Real.sqrt (m : ℝ)) + 3 * (g / Real.sqrt (m : ℝ))) := by
      dsimp [ε]; ring
    have heq2 : 6 * distStdDev p * (Real.sqrt (Real.log (2 / δ) / n) + α * Real.sqrt (m : ℝ) +
          g / Real.sqrt (m : ℝ)) =
        distStdDev p * (6 * Real.sqrt (Real.log (2 / δ) / n) + 6 * (α * Real.sqrt (m : ℝ)) +
          6 * (g / Real.sqrt (m : ℝ))) := by
      ring
    rw [heq1, heq2]
    exact mul_le_mul_of_nonneg_left (by linarith) hσ
  refine (mom_error_le_quantile_prob hkn hα0 hαk hblocks hint hcont hδ_mom hδ1).trans
    (measureReal_mono (μ := P) fun ω hω ↦ ?_)
  simp only [Set.mem_ofPred_eq] at hω ⊢
  rw [show 1 / 2 + Real.sqrt (Real.log (2 / δ) / (2 * k)) + α * (n : ℝ) / k = 1 / 2 + ε by
      dsimp [ε, η]; ring,
    show 1 / 2 - Real.sqrt (Real.log (2 / δ) / (2 * k)) - α * (n : ℝ) / k = 1 / 2 - ε by
      dsimp [ε, η]; ring] at hω
  exact hω.trans (hq_max.trans hbound_rhs)

/-- Specialization of `mom_error_le_normalApproxGap_prob` to $k \mid n$, where
$\alpha n / k = \alpha m$. -/
theorem mom_error_le_normalApproxGap_prob_of_dvd {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {n k : ℕ} [NeZero k] (hkn : k ≤ n) (hdvd : k ∣ n)
    {α : ℝ} (hα0 : 0 ≤ α) (hαk : 2 * α * (n : ℝ) < (k : ℝ))
    {blocks : Fin k → Finset (Fin n)} (hblocks : IsDisjointBlockFamily blocks)
    {p : Measure ℝ} (hint : Integrable (id : ℝ → ℝ) p)
    {Xstar X : Fin n → Ω → ℝ} (hcont : IsAlphaContaminated p α Xstar X P)
    (hgap : α * (n / k : ℕ) + normalApproxGap p (n / k) < 1 / 3)
    {δ : ℝ} (hδ : 2 * Real.exp (-2 * (k : ℝ) *
      (1 / 3 - α * (n / k : ℕ) - normalApproxGap p (n / k)) ^ 2) < δ)
    (hδ1 : δ ≤ 1) :
    1 - δ ≤ P.real {ω | |medianOfMeans blocks (X · ω) - distMean p| ≤
      6 * distStdDev p * (Real.sqrt (Real.log (2 / δ) / n) + α * Real.sqrt (n / k : ℕ) +
        normalApproxGap p (n / k) / Real.sqrt (n / k : ℕ))} := by
  have hdiv : α * ((n / k : ℕ) : ℝ) = α * (n : ℝ) / k := by
    rw [Nat.cast_div hdvd (Nat.cast_ne_zero.mpr (NeZero.ne k))]; ring
  rw [hdiv] at hgap hδ
  exact mom_error_le_normalApproxGap_prob hkn hα0 hαk hblocks hint hcont hgap hδ hδ1

/-! ### 3. Sub-Exponential MGF Bound and Clean-Subset Bernstein Inequality -/

private lemma hasSum_pow_div_factorial_real (x : ℝ) :
    HasSum (fun k : ℕ ↦ x ^ k / (k.factorial : ℝ)) (Real.exp x) := by
  rw [Real.exp_eq_exp_ℝ]
  simpa [smul_eq_mul, div_eq_inv_mul, mul_comm] using
    (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) (𝔸 := ℝ) x)

private lemma nat_pow_div_factorial_le_three_pow (k : ℕ) :
    (k : ℝ) ^ k / (k.factorial : ℝ) ≤ (3 : ℝ) ^ k := by
  have h1 : (k : ℝ) ^ k / (k.factorial : ℝ) ≤ Real.exp (k : ℝ) :=
    (Finset.single_le_sum (fun _ _ ↦ by positivity)
      (Finset.mem_range.mpr (Nat.lt_succ_self k))).trans
      (Real.sum_le_exp_of_nonneg (Nat.cast_nonneg k) (k + 1))
  have h2 : Real.exp (k : ℝ) = (Real.exp 1) ^ k := by
    rw [← Real.exp_nat_mul, mul_one]
  have h3 : (Real.exp 1) ^ k ≤ (3 : ℝ) ^ k :=
    pow_le_pow_left₀ (Real.exp_pos 1).le Real.exp_one_lt_three.le k
  exact h1.trans (h2 ▸ h3)

/-- Any distribution $\mathrm{p} \in \mathcal{P}_{\mathrm{SE}}(c)$ with positive standard
deviation $\sigma_{\mathrm{p}} > 0$ induces centered sub-exponential random variables with MGF
parameter $K = 12 c \sigma_{\mathrm{p}}$. -/
theorem hasSubexponentialMGF_of_memSubExponentialClass {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {c : ℝ} {p : Measure ℝ}
    (hp : MemSubExponentialClass c p) (hσ : 0 < distStdDev p)
    {X : Ω → ℝ} (hlaw : HasLaw X p P) :
    TauCeti.Probability.HasSubexponentialMGF (fun ω ↦ X ω - distMean p)
      (12 * c * distStdDev p) P := by
  have _ : IsProbabilityMeasure p := hp.memFiniteTwo.isProb
  have hc : 0 < c := hp.const_pos
  let K : ℝ := 12 * c * distStdDev p
  have hK : 0 < K := by positivity
  let Y : Ω → ℝ := fun ω ↦ X ω - distMean p
  have hY_meas : AEStronglyMeasurable Y P :=
    (hlaw.aemeasurable.sub_const (distMean p)).aestronglyMeasurable
  have hX_int : Integrable X P := hlaw.integrable_comp hp.memFiniteTwo.integrable_id
  have hY_int : Integrable Y P := hX_int.sub (integrable_const (distMean p))
  have hY_mean : P[Y] = 0 := by
    have hcomp : ∫ ω, Y ω ∂P = ∫ x : ℝ, (x - distMean p) ∂p :=
      hlaw.integral_comp (f := fun x : ℝ ↦ x - distMean p)
        (measurable_id.sub_const _).aestronglyMeasurable
    rw [hcomp, integral_sub (show Integrable (fun x : ℝ ↦ x) p from hp.memFiniteTwo.integrable_id)
      (integrable_const _), integral_const, probReal_univ, one_smul, ← distMean_def, sub_self]
  have hY_sq_int : Integrable (fun ω ↦ Y ω ^ 2) P := by
    have hsq_p : Integrable (fun x : ℝ ↦ (x - distMean p) ^ 2) p := by
      refine (hp.integrable_central_rpow 2 le_rfl).congr (Eventually.of_forall fun x ↦ ?_)
      dsimp only
      rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, sq_abs]
    exact hlaw.integrable_comp hsq_p
  have hY_sq_val : ∫ ω, Y ω ^ 2 ∂P = distStdDev p ^ 2 := by
    have hcomp : ∫ ω, Y ω ^ 2 ∂P = ∫ x : ℝ, (x - distMean p) ^ 2 ∂p :=
      hlaw.integral_comp (f := fun x : ℝ ↦ (x - distMean p) ^ 2)
        (by fun_prop : Continuous fun x : ℝ ↦ (x - distMean p) ^ 2).aestronglyMeasurable
    rw [hcomp, sq_distStdDev, variance_eq_integral
      (hp.memFiniteTwo.memLp_two_of_two_le le_rfl).aemeasurable]
    have hmean_id : (∫ x : ℝ, id x ∂p) = distMean p := (distMean_def p).symm
    simp_rw [hmean_id, id_eq]
  have hY_abs_le : ∫ ω, |Y ω| ∂P ≤ distStdDev p := by
    let μ_abs : ℝ := ∫ ω, |Y ω| ∂P
    have hμ_nn : 0 ≤ μ_abs := integral_nonneg fun _ ↦ abs_nonneg _
    have hdiff_nn : 0 ≤ ∫ ω, (|Y ω| - μ_abs) ^ 2 ∂P := integral_nonneg fun _ ↦ sq_nonneg _
    have hrew : (fun ω ↦ (|Y ω| - μ_abs) ^ 2) =
        fun ω ↦ Y ω ^ 2 - 2 * μ_abs * |Y ω| + μ_abs ^ 2 := by
      ext ω; rw [sub_sq, sq_abs]; ring
    have hadd : ∫ ω, Y ω ^ 2 - 2 * μ_abs * |Y ω| + μ_abs ^ 2 ∂P =
        (∫ ω, Y ω ^ 2 - 2 * μ_abs * |Y ω| ∂P) + ∫ _ω, μ_abs ^ 2 ∂P :=
      integral_add (hY_sq_int.sub ((hY_int.abs).const_mul (2 * μ_abs))) (integrable_const _)
    have hsub : ∫ ω, Y ω ^ 2 - 2 * μ_abs * |Y ω| ∂P =
        (∫ ω, Y ω ^ 2 ∂P) - ∫ ω, 2 * μ_abs * |Y ω| ∂P :=
      integral_sub hY_sq_int ((hY_int.abs).const_mul (2 * μ_abs))
    have hexpand : ∫ ω, (|Y ω| - μ_abs) ^ 2 ∂P = distStdDev p ^ 2 - μ_abs ^ 2 := by
      rw [hrew, hadd, hsub, integral_const_mul, integral_const, probReal_univ, one_smul,
        hY_sq_val]
      change distStdDev p ^ 2 - 2 * μ_abs * μ_abs + μ_abs ^ 2 = distStdDev p ^ 2 - μ_abs ^ 2
      ring
    have hsq_le : μ_abs ^ 2 ≤ distStdDev p ^ 2 := by linarith
    exact le_of_sq_le_sq hsq_le (distStdDev_nonneg p)
  have hc_ge_half : (1 : ℝ) ≤ 2 * c := by
    have hg := hp.moment_growth 2 le_rfl
    have habs2 : absCentralMoment p 2 = distStdDev p ^ 2 := by
      rw [absCentralMoment_def, sq_distStdDev, variance_eq_integral
        (hp.memFiniteTwo.memLp_two_of_two_le le_rfl).aemeasurable]
      have hmean_id : (∫ x : ℝ, id x ∂p) = distMean p := (distMean_def p).symm
      simp_rw [hmean_id, id_eq]
      refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
      dsimp only
      rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, sq_abs]
    rw [habs2, ← Real.sqrt_eq_rpow, Real.sqrt_sq (distStdDev_nonneg p)] at hg
    nlinarith
  have hY_pow_bound : ∀ k : ℕ, 2 ≤ k →
      Integrable (fun ω ↦ |Y ω| ^ k) P ∧
        ∫ ω, |Y ω| ^ k ∂P ≤ (c * distStdDev p * (k : ℝ)) ^ k := fun k hk ↦ by
    have hk_r : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have hk_pos : (0 : ℝ) < (k : ℝ) := by linarith
    have hint_p : Integrable (fun x : ℝ ↦ |x - distMean p| ^ k) p := by
      refine (hp.integrable_central_rpow (k : ℝ) hk_r).congr (Eventually.of_forall fun x ↦ ?_)
      dsimp only; rw [Real.rpow_natCast]
    have hint_P : Integrable (fun ω ↦ |Y ω| ^ k) P := hlaw.integrable_comp hint_p
    have hmom_eq : ∫ ω, |Y ω| ^ k ∂P = absCentralMoment p (k : ℝ) := by
      have hcomp : ∫ ω, |Y ω| ^ k ∂P = ∫ x : ℝ, |x - distMean p| ^ k ∂p :=
        hlaw.integral_comp (f := fun x : ℝ ↦ |x - distMean p| ^ k)
          (by fun_prop : Continuous fun x : ℝ ↦ |x - distMean p| ^ k).aestronglyMeasurable
      rw [hcomp, absCentralMoment_def]
      refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
      dsimp only; rw [Real.rpow_natCast]
    have hnn := absCentralMoment_nonneg p (k : ℝ)
    have hpow := Real.rpow_le_rpow (Real.rpow_nonneg hnn _) (hp.moment_growth (k : ℝ) hk_r)
      hk_pos.le
    rw [← Real.rpow_mul hnn, one_div_mul_cancel hk_pos.ne', Real.rpow_one, Real.rpow_natCast]
      at hpow
    exact ⟨hint_P, hmom_eq ▸ hpow⟩
  have hq_le : ∀ {t : ℝ}, |t| ≤ K⁻¹ → 3 * c * distStdDev p * |t| ≤ 1 / 4 := fun {t} ht ↦ by
    calc 3 * c * distStdDev p * |t| ≤ 3 * c * distStdDev p * K⁻¹ :=
          mul_le_mul_of_nonneg_left ht (by positivity)
      _ = 1 / 4 := by dsimp [K]; field_simp [hc.ne', hσ.ne']; ring
  have hstep : ∀ (t : ℝ) (k : ℕ),
      Integrable (fun ω ↦ (|t| * |Y ω|) ^ k / (k.factorial : ℝ)) P ∧
        ∫ ω, (|t| * |Y ω|) ^ k / (k.factorial : ℝ) ∂P ≤ (3 * c * distStdDev p * |t|) ^ k := by
    intro t k
    rcases eq_or_ne k 0 with rfl | hk0
    · simp
    · rcases eq_or_ne k 1 with rfl | hk1
      · refine ⟨(hY_int.abs.const_mul |t|).congr (Eventually.of_forall fun _ ↦ by simp), ?_⟩
        simp only [pow_one, Nat.factorial_one, Nat.cast_one, div_one, integral_const_mul]
        have h1 : |t| * ∫ ω, |Y ω| ∂P ≤ |t| * distStdDev p :=
          mul_le_mul_of_nonneg_left hY_abs_le (abs_nonneg t)
        have h2 : distStdDev p ≤ 3 * c * distStdDev p := by nlinarith
        exact h1.trans ((mul_le_mul_of_nonneg_left h2 (abs_nonneg t)).trans_eq (by ring))
      · have hk2 : 2 ≤ k := by omega
        obtain ⟨hint_k, hmom_k⟩ := hY_pow_bound k hk2
        have hrew : (fun ω ↦ (|t| * |Y ω|) ^ k / (k.factorial : ℝ)) =
            fun ω ↦ (|t| ^ k / (k.factorial : ℝ)) * |Y ω| ^ k := by
          ext ω; rw [mul_pow]; ring
        refine ⟨(hint_k.const_mul _).congr (Eventually.of_forall fun ω ↦ congrFun hrew.symm ω),
          ?_⟩
        rw [hrew, integral_const_mul]
        have h1 : (|t| ^ k / (k.factorial : ℝ)) * ∫ ω, |Y ω| ^ k ∂P ≤
            (|t| ^ k / (k.factorial : ℝ)) * (c * distStdDev p * (k : ℝ)) ^ k :=
          mul_le_mul_of_nonneg_left hmom_k (by positivity)
        have h2 : (|t| ^ k / (k.factorial : ℝ)) * (c * distStdDev p * (k : ℝ)) ^ k =
            ((k : ℝ) ^ k / (k.factorial : ℝ)) * (c * distStdDev p * |t|) ^ k := by
          rw [mul_pow, mul_pow]; ring
        have h3 : ((k : ℝ) ^ k / (k.factorial : ℝ)) * (c * distStdDev p * |t|) ^ k ≤
            (3 : ℝ) ^ k * (c * distStdDev p * |t|) ^ k :=
          mul_le_mul_of_nonneg_right (nat_pow_div_factorial_le_three_pow k) (by positivity)
        exact h1.trans (h2 ▸ h3.trans_eq (by rw [← mul_pow]; ring))
  have hdom_int : ∀ {t : ℝ}, |t| ≤ K⁻¹ → Integrable (fun ω ↦ Real.exp (|t| * |Y ω|)) P :=
    fun {t} ht ↦ by
      have hmeas : AEStronglyMeasurable (fun ω ↦ Real.exp (|t| * |Y ω|)) P :=
        (Real.continuous_exp.comp
          (continuous_const.mul continuous_abs)).comp_aestronglyMeasurable hY_meas
      refine ⟨hmeas, (hasFiniteIntegral_iff_ofReal
          (Eventually.of_forall fun ω ↦ (Real.exp_pos _).le)).mpr ?_⟩
      let f : ℕ → Ω → ℝ≥0∞ := fun k ω ↦ ENNReal.ofReal ((|t| * |Y ω|) ^ k / (k.factorial : ℝ))
      have hf_meas : ∀ k : ℕ, AEMeasurable (f k) P := fun k ↦
        ((hstep t k).1.aestronglyMeasurable.aemeasurable).ennreal_ofReal
      have hsum_eq : (fun ω ↦ ENNReal.ofReal (Real.exp (|t| * |Y ω|))) =
          fun ω ↦ ∑' k : ℕ, f k ω := by
        ext ω
        rw [← ENNReal.ofReal_tsum_of_nonneg (fun k ↦ by positivity)
          (hasSum_pow_div_factorial_real (|t| * |Y ω|)).summable,
          (hasSum_pow_div_factorial_real (|t| * |Y ω|)).tsum_eq]
      rw [hsum_eq, lintegral_tsum hf_meas]
      have hterm_le : ∀ k : ℕ, ∫⁻ ω, f k ω ∂P ≤ ENNReal.ofReal ((1 / 4 : ℝ) ^ k) := fun k ↦ by
        dsimp [f]
        rw [← ofReal_integral_eq_lintegral_ofReal (hstep t k).1
          (Eventually.of_forall fun _ ↦ by positivity)]
        exact ENNReal.ofReal_le_ofReal
          ((hstep t k).2.trans (pow_le_pow_left₀ (by positivity) (hq_le ht) k))
      have hsum_le : ∑' k : ℕ, ∫⁻ ω, f k ω ∂P ≤ ∑' k : ℕ, ENNReal.ofReal ((1 / 4 : ℝ) ^ k) :=
        tsum_le_tsum hterm_le
      have hgeom : (∑' k : ℕ, ENNReal.ofReal ((1 / 4 : ℝ) ^ k)) = ENNReal.ofReal (4 / 3 : ℝ) := by
        rw [← ENNReal.ofReal_tsum_of_nonneg (fun k ↦ by positivity)
          (hasSum_geometric_of_lt_one (by norm_num) (by norm_num)).summable,
          (hasSum_geometric_of_lt_one (by norm_num) (by norm_num)).tsum_eq]
        norm_num
      exact lt_of_le_of_lt (hsum_le.trans_eq hgeom) ENNReal.ofReal_lt_top
  refine ⟨hK, hY_int, ?_, ?_⟩
  · intro t ht
    have hexp_meas : AEStronglyMeasurable (fun ω ↦ Real.exp (t * (Y ω - P[Y]))) P := by
      simp_rw [hY_mean, sub_zero]
      exact (Real.continuous_exp.comp
        (continuous_const.mul continuous_id)).comp_aestronglyMeasurable hY_meas
    refine (hdom_int ht).mono' hexp_meas (Eventually.of_forall fun ω ↦ ?_)
    rw [hY_mean, sub_zero, Real.norm_of_nonneg (Real.exp_pos _).le]
    exact Real.exp_le_exp.mpr ((le_abs_self (t * Y ω)).trans (by rw [abs_mul]))
  · intro t ht
    let F : ℕ → Ω → ℝ := fun k ω ↦ (t * Y ω) ^ k / (k.factorial : ℝ)
    let bound : ℕ → Ω → ℝ := fun k ω ↦ (|t| * |Y ω|) ^ k / (k.factorial : ℝ)
    have hF_meas : ∀ k : ℕ, AEStronglyMeasurable (F k) P := fun k ↦
      (((continuous_const.mul continuous_id).pow k).div_const _).comp_aestronglyMeasurable
        hY_meas
    have h_bound : ∀ k : ℕ, ∀ᵐ ω ∂P, ‖F k ω‖ ≤ bound k ω := fun k ↦
      Eventually.of_forall fun ω ↦ by
        have hfac : (0 : ℝ) < (k.factorial : ℝ) := by positivity
        simp only [F, bound, Real.norm_eq_abs, abs_div, abs_pow, abs_mul, abs_of_pos hfac]
        rfl
    have bound_summable : ∀ᵐ ω ∂P, Summable (fun k : ℕ ↦ bound k ω) :=
      Eventually.of_forall fun ω ↦ (hasSum_pow_div_factorial_real (|t| * |Y ω|)).summable
    have bound_integrable : Integrable (fun ω ↦ ∑' k : ℕ, bound k ω) P := by
      refine (hdom_int ht).congr (Eventually.of_forall fun ω ↦ ?_)
      exact (hasSum_pow_div_factorial_real (|t| * |Y ω|)).tsum_eq.symm
    have h_lim : ∀ᵐ ω ∂P, HasSum (fun k : ℕ ↦ F k ω) (Real.exp (t * Y ω)) :=
      Eventually.of_forall fun ω ↦ hasSum_pow_div_factorial_real (t * Y ω)
    have hsum_int := MeasureTheory.hasSum_integral_of_dominated_convergence bound hF_meas
      h_bound bound_summable bound_integrable h_lim
    have hmgf_eq : mgf (fun ω ↦ Y ω - P[Y]) P t = ∑' k : ℕ, ∫ ω, F k ω ∂P := by
      rw [mgf]
      simp_rw [hY_mean, sub_zero]
      exact hsum_int.tsum_eq.symm
    have hterm0 : ∫ ω, F 0 ω ∂P = 1 := by simp [F]
    have hterm1 : ∫ ω, F 1 ω ∂P = 0 := by
      simp only [F, pow_one, Nat.factorial_one, Nat.cast_one, div_one, integral_const_mul]
      change t * P[Y] = 0
      rw [hY_mean, mul_zero]
    have htail_le : ∀ k : ℕ, ∫ ω, F (k + 2) ω ∂P ≤
        (9 * c ^ 2 * distStdDev p ^ 2 * t ^ 2) * (1 / 4 : ℝ) ^ k := fun k ↦ by
      have hint_F : Integrable (F (k + 2)) P :=
        (hstep t (k + 2)).1.mono' (hF_meas (k + 2)) (h_bound (k + 2))
      have hint_b : ∫ ω, F (k + 2) ω ∂P ≤ ∫ ω, bound (k + 2) ω ∂P :=
        integral_mono hint_F (hstep t (k + 2)).1 fun ω ↦
          (le_abs_self (F (k + 2) ω)).trans (by
            have hfac : (0 : ℝ) < ((k + 2).factorial : ℝ) := by positivity
            dsimp [F, bound]; rw [abs_div, abs_pow, abs_mul, abs_of_pos hfac])
      refine hint_b.trans ((hstep t (k + 2)).2.trans ?_)
      rw [pow_add, pow_two]
      have hk_pow : (3 * c * distStdDev p * |t|) ^ k ≤ (1 / 4 : ℝ) ^ k :=
        pow_le_pow_left₀ (by positivity) (hq_le ht) k
      calc (3 * c * distStdDev p * |t|) ^ k *
            ((3 * c * distStdDev p * |t|) * (3 * c * distStdDev p * |t|))
          ≤ (1 / 4 : ℝ) ^ k * ((3 * c * distStdDev p * |t|) * (3 * c * distStdDev p * |t|)) :=
            mul_le_mul_of_nonneg_right hk_pow (by positivity)
        _ = (9 * c ^ 2 * distStdDev p ^ 2 * t ^ 2) * (1 / 4 : ℝ) ^ k := by
            rw [mul_assoc, ← sq_abs t]; ring
    have hsum_tail_summable : Summable (fun k : ℕ ↦
        (9 * c ^ 2 * distStdDev p ^ 2 * t ^ 2) * (1 / 4 : ℝ) ^ k) :=
      (hasSum_geometric_of_lt_one (by norm_num) (by norm_num)).summable.mul_left _
    have hsum_F_shift : Summable (fun k : ℕ ↦ ∫ ω, F (k + 2) ω ∂P) :=
      (summable_nat_add_iff 2).mpr hsum_int.summable
    have hsplit : ∑' k : ℕ, ∫ ω, F k ω ∂P =
        1 + 0 + ∑' k : ℕ, ∫ ω, F (k + 2) ω ∂P := by
      have hs0 := hsum_int.summable
      rw [hs0.tsum_eq_zero_add, ((summable_nat_add_iff 1).mpr hs0).tsum_eq_zero_add,
        hterm0, hterm1]
      ring
    have hsum_tail_le : ∑' k : ℕ, ∫ ω, F (k + 2) ω ∂P ≤
        12 * c ^ 2 * distStdDev p ^ 2 * t ^ 2 := by
      calc ∑' k : ℕ, ∫ ω, F (k + 2) ω ∂P
          ≤ ∑' k : ℕ, (9 * c ^ 2 * distStdDev p ^ 2 * t ^ 2) * (1 / 4 : ℝ) ^ k :=
            hsum_F_shift.tsum_le_tsum htail_le hsum_tail_summable
        _ = (9 * c ^ 2 * distStdDev p ^ 2 * t ^ 2) * (∑' k : ℕ, (1 / 4 : ℝ) ^ k) :=
            tsum_mul_left
        _ = (9 * c ^ 2 * distStdDev p ^ 2 * t ^ 2) * (4 / 3 : ℝ) := by
            rw [(hasSum_geometric_of_lt_one (by norm_num) (by norm_num)).tsum_eq]
            norm_num
        _ = 12 * c ^ 2 * distStdDev p ^ 2 * t ^ 2 := by ring
    have hpoly_le : 1 + 12 * c ^ 2 * distStdDev p ^ 2 * t ^ 2 ≤ 1 + K ^ 2 * t ^ 2 := by
      have : 12 * c ^ 2 * distStdDev p ^ 2 * t ^ 2 ≤ K ^ 2 * t ^ 2 := by
        dsimp [K]
        nlinarith [sq_nonneg c, sq_nonneg (distStdDev p), sq_nonneg t]
      linarith
    rw [hmgf_eq, hsplit, add_zero]
    have h1 : 1 + ∑' k : ℕ, ∫ ω, F (k + 2) ω ∂P ≤ 1 + K ^ 2 * t ^ 2 := by linarith
    linarith [Real.add_one_le_exp (K ^ 2 * t ^ 2)]

private lemma card_contaminated_blocks_le_local {n k : ℕ} {blocks : Fin k → Finset (Fin n)}
    (hblocks : IsDisjointBlockFamily blocks) {α : ℝ} {xstar x : Fin n → ℝ}
    (hcont : IsSampleAlphaContaminated α xstar x) :
    (Finset.univ.filter fun i : Fin k ↦
      blockSampleMean (blocks i) x ≠ blockSampleMean (blocks i) xstar).card ≤ ⌊α * (n : ℝ)⌋₊ := by
  classical
  let D := Finset.univ.filter fun j : Fin n ↦ x j ≠ xstar j
  let Bbad := Finset.univ.filter fun i : Fin k ↦
    blockSampleMean (blocks i) x ≠ blockSampleMean (blocks i) xstar
  have hne : ∀ i ∈ Bbad, 1 ≤ (blocks i ∩ D).card := fun i hi ↦ Finset.one_le_card.mpr <| by
    by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp
    refine (Finset.mem_filter.mp hi).2 ?_
    rw [blockSampleMean_def, blockSampleMean_def]; congr 1
    exact Finset.sum_congr rfl fun j hj ↦ by_contra fun hjne ↦ Finset.notMem_empty j
      (hemp ▸ Finset.mem_inter.mpr ⟨hj, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hjne⟩⟩)
  have hdisj : (Bbad : Set (Fin k)).PairwiseDisjoint (fun i ↦ blocks i ∩ D) := fun _ _ _ _ h ↦
    (hblocks.pairwise_disjoint h).mono Finset.inter_subset_left Finset.inter_subset_left
  have hcard : Bbad.card ≤ (Bbad.biUnion fun i ↦ blocks i ∩ D).card := by
    rw [Finset.card_biUnion hdisj]; simpa using Finset.sum_le_sum hne
  have hsub : (Bbad.biUnion fun i ↦ blocks i ∩ D) ⊆ D := fun j hj ↦ by
    rcases Finset.mem_biUnion.mp hj with ⟨_, _, hji⟩; exact (Finset.mem_inter.mp hji).2
  exact (hcard.trans (Finset.card_le_card hsub)).trans
    (Nat.le_floor (isSampleAlphaContaminated_iff_card_ne_le.mp hcont))

private lemma one_sub_measureReal_compl_le_local {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (A : Set Ω) : 1 - P.real Aᶜ ≤ P.real A := by
  have huniv : (1 : ℝ) = P.real univ := probReal_univ.symm
  have hsub : P.real (A ∪ Aᶜ) ≤ P.real A + P.real Aᶜ := measureReal_union_le A Aᶜ
  rw [union_compl_self] at hsub; linarith

private lemma mom_clean_subset_bernstein_bound {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {n k : ℕ} [NeZero k] (hn : 1 ≤ n) (hkn : k ≤ n)
    {blocks : Fin k → Finset (Fin n)} (hblocks : IsDisjointBlockFamily blocks)
    {c ξ M₀ C_bern δ : ℝ} (hc : 0 < c) (hξ : 0 < ξ) (_hM₀ : 0 < M₀) (hC_pos : 0 < C_bern)
    {p : Measure ℝ} (hp : MemSubExponentialClass c p) (hσ : 0 < distStdDev p)
    {Xstar X : Fin n → Ω → ℝ} (hcont0 : IsAlphaContaminated p 0 Xstar X P)
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hk_small : (k : ℝ) ≤ M₀ * Real.log (2 / δ))
    (hlog_n : Real.log (2 / δ) ≤ ξ * (n : ℝ) / 18)
    (hC1 : (M₀ * Real.log 2 + 1) * (32 * (12 * c) ^ 2) ≤ C_bern ^ 2)
    (hC2 : M₀ * Real.log 2 + 1 ≤ C_bern * Real.sqrt (18 / ξ) / (32 * (12 * c))) :
    1 - δ ≤ P.real {ω | |medianOfMeans blocks (X · ω) - distMean p| ≤
      C_bern * distStdDev p * Real.sqrt (Real.log (2 / δ) / (n : ℝ))} := by
  classical
  have _ : IsProbabilityMeasure p := hp.memFiniteTwo.isProb
  have hk1 : 1 ≤ k := NeZero.one_le
  have hn0 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  let m : ℕ := n / k
  have hm1 : 1 ≤ m := Nat.div_pos hkn hk1
  have hm0 : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm1
  let r₀ : ℕ := (k - 1) / 2 + 1
  have hr₀_pos : 1 ≤ r₀ := Nat.succ_le_succ (Nat.zero_le _)
  have hk_le_2r₀ : k ≤ 2 * r₀ := by dsimp [r₀]; omega
  let N : ℕ := r₀ * m
  have hN_pos : 1 ≤ N := Nat.mul_pos hr₀_pos hm1
  have hN0 : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN_pos
  have hn_le_4N : (n : ℝ) ≤ 4 * (N : ℝ) := by
    have hlt : n < k * (m + 1) := Nat.lt_mul_div_succ n hk1
    have h1 : n ≤ k * (2 * m) := hlt.le.trans (Nat.mul_le_mul_left k (by omega))
    have h2 : n ≤ (2 * r₀) * (2 * m) := h1.trans (Nat.mul_le_mul_right (2 * m) hk_le_2r₀)
    have h3 : n ≤ 4 * N := h2.trans_eq (by dsimp [N]; ring)
    exact_mod_cast h3
  let L : ℝ := Real.log (2 / δ)
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hL_pos : 0 < L := Real.log_pos ((one_lt_div hδ0).mpr (by linarith))
  let B : ℝ := C_bern * distStdDev p * Real.sqrt (L / (n : ℝ))
  have hB_pos : 0 < B := by positivity
  let Y : Fin n → Ω → ℝ := fun j ω ↦ Xstar j ω - distMean p
  let K : ℝ := 12 * c * distStdDev p
  have hK_pos : 0 < K := by positivity
  have hindY : iIndepFun Y P :=
    hcont0.indep_clean.comp (fun _ x ↦ x - distMean p) (fun _ ↦ measurable_id.sub_const _)
  have hsubY : ∀ j : Fin n, TauCeti.Probability.HasSubexponentialMGF (Y j) K P := fun j ↦
    hasSubexponentialMGF_of_memSubExponentialClass hp hσ (hcont0.hasLaw_clean j)
  have hmeanY : ∀ j : Fin n, P[Y j] = 0 := fun j ↦ by
    have hcomp : ∫ ω, Y j ω ∂P = ∫ x : ℝ, (x - distMean p) ∂p :=
      (hcont0.hasLaw_clean j).integral_comp (f := fun x : ℝ ↦ x - distMean p)
        (measurable_id.sub_const _).aestronglyMeasurable
    rw [hcomp, integral_sub (show Integrable (fun x : ℝ ↦ x) p from hp.memFiniteTwo.integrable_id)
      (integrable_const _), integral_const, probReal_univ, one_smul, ← distMean_def, sub_self]
  let subsets : Finset (Finset (Fin k)) := (Finset.univ : Finset (Fin k)).powersetCard r₀
  have hcov : {ω | B < |medianOfMeans blocks (X · ω) - distMean p|} ⊆
      ⋃ S ∈ subsets, {ω | (N : ℝ) * B ≤ |∑ j ∈ S.biUnion blocks, Y j ω|} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq] at hω
    have hX_eq : (X · ω) = (Xstar · ω) :=
      isSampleAlphaContaminated_zero_iff.mp (hcont0.contaminated_bound ω)
    let u : Fin k → ℝ := fun i ↦ blockSampleMean (blocks i) (Xstar · ω) - distMean p
    have hu_sum : ∀ i : Fin k, u i = (m : ℝ)⁻¹ * ∑ j ∈ blocks i, Y j ω := fun i ↦ by
      dsimp [u, Y]
      have hne : (blocks i).Nonempty := Finset.card_pos.mp (by rw [hblocks.card_eq i]; omega)
      rw [← blockSampleMean_sub_const hne (Xstar · ω) (distMean p), blockSampleMean_def,
        hblocks.card_eq i]
    have hmom_eq : medianOfMeans blocks (X · ω) - distMean p =
        TauCeti.orderStatistic (momMedianIndex k) u := by
      rw [hX_eq, medianOfMeans_def]
      exact (TauCeti.orderStatistic_comp_of_monotone (fun t : ℝ ↦ t - distMean p)
        (fun _ _ hab ↦ sub_le_sub_right hab _) (momMedianIndex k)
        (fun i ↦ blockSampleMean (blocks i) (Xstar · ω))).symm
    rw [hmom_eq] at hω
    have hex : ∃ S ∈ subsets, (r₀ : ℝ) * B ≤ |∑ i ∈ S, u i| := by
      rcases lt_abs.mp hω with hgt | hlt
      · have hnot : ¬ TauCeti.orderStatistic (momMedianIndex k) u ≤ B := not_le.mpr hgt
        rw [TauCeti.orderStatistic_le_iff, val_momMedianIndex, not_lt] at hnot
        have hpart := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin k)))
          (fun i : Fin k ↦ u i ≤ B)
        simp only [Finset.card_univ, Fintype.card_fin, not_le] at hpart
        have hcard : r₀ ≤ (Finset.univ.filter fun i : Fin k ↦ B < u i).card := by
          dsimp [r₀]; omega
        obtain ⟨S, hSsub, hScard⟩ := Finset.exists_subset_card_eq hcard
        refine ⟨S, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ S, hScard⟩, ?_⟩
        have hsum : (r₀ : ℝ) * B ≤ ∑ i ∈ S, u i := by
          calc (r₀ : ℝ) * B = ∑ _i ∈ S, B := by
                rw [Finset.sum_const, hScard, nsmul_eq_mul]
            _ ≤ ∑ i ∈ S, u i := Finset.sum_le_sum fun i hi ↦
                (Finset.mem_filter.mp (hSsub hi)).2.le
        exact hsum.trans (le_abs_self _)
      · have hlt' : TauCeti.orderStatistic (momMedianIndex k) u < -B := by linarith
        rw [TauCeti.orderStatistic_lt_iff, val_momMedianIndex] at hlt'
        obtain ⟨S, hSsub, hScard⟩ :=
          Finset.exists_subset_card_eq (show r₀ ≤ _ by simpa [r₀] using hlt')
        refine ⟨S, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ S, hScard⟩, ?_⟩
        have hsum : ∑ i ∈ S, u i ≤ -((r₀ : ℝ) * B) := by
          calc ∑ i ∈ S, u i ≤ ∑ _i ∈ S, (-B) :=
                Finset.sum_le_sum fun i hi ↦ (Finset.mem_filter.mp (hSsub hi)).2.le
            _ = -((r₀ : ℝ) * B) := by rw [Finset.sum_const, hScard, nsmul_eq_mul]; ring
        have hneg : (r₀ : ℝ) * B ≤ -∑ i ∈ S, u i := by linarith
        exact hneg.trans (neg_le_abs _)
    obtain ⟨S, hSmem, hSabs⟩ := hex
    refine mem_iUnion₂.mpr ⟨S, hSmem, ?_⟩
    simp only [Set.mem_ofPred_eq]
    have hdisjS : (S : Set (Fin k)).PairwiseDisjoint blocks := fun i _ j _ hij ↦
      hblocks.pairwise_disjoint hij
    have hbi : ∑ i ∈ S, u i = (m : ℝ)⁻¹ * ∑ j ∈ S.biUnion blocks, Y j ω := by
      simp_rw [hu_sum, ← Finset.mul_sum, Finset.sum_biUnion hdisjS]
    rw [hbi, abs_mul, abs_of_pos (inv_pos.mpr hm0)] at hSabs
    have hmul := mul_le_mul_of_nonneg_left hSabs hm0.le
    rw [← mul_assoc (m : ℝ) (m : ℝ)⁻¹] at hmul
    rw [mul_inv_cancel₀ hm0.ne', one_mul] at hmul
    refine hmul.trans_eq' ?_
    dsimp [N]; push_cast; ring
  let A₀ : ℝ := M₀ * Real.log 2 + 1
  have hS_bound : ∀ S ∈ subsets,
      P.real {ω | (N : ℝ) * B ≤ |∑ j ∈ S.biUnion blocks, Y j ω|} ≤
        2 * Real.exp (-A₀ * L) := fun S hS ↦ by
    have hScard : S.card = r₀ := (Finset.mem_powersetCard.mp hS).2
    have hdisjS : (S : Set (Fin k)).PairwiseDisjoint blocks := fun i _ j _ hij ↦
      hblocks.pairwise_disjoint hij
    have hbi_card : (S.biUnion blocks).card = N := by
      rw [Finset.card_biUnion hdisjS]
      simp only [hblocks.card_eq, Finset.sum_const, hScard, smul_eq_mul]; rfl
    let t : ℝ := (N : ℝ) * B
    have ht_pos : 0 < t := mul_pos hN0 hB_pos
    have hbern := hindY.measureReal_abs_sum_ge_le_of_hasSubexponentialMGF (s := S.biUnion blocks)
      hK_pos (fun j _ ↦ hsubY j) (fun j _ ↦ hmeanY j) ht_pos
    rw [hbi_card] at hbern
    refine hbern.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) zero_le_two)
    rw [neg_div, neg_mul, neg_le_neg_iff]
    let u : ℝ := (N : ℝ) * K ^ 2
    let v : ℝ := K * t
    have hquad : A₀ * L ≤ t ^ 2 / (8 * u) := by
      have heq : t ^ 2 / (8 * u) = ((N : ℝ) / (n : ℝ)) * (C_bern ^ 2 / (32 * (12 * c) ^ 2)) * L *
          4 := by
        dsimp [t, u, B, K]
        rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt (div_nonneg hL_pos.le hn0.le)]
        field_simp [hN0.ne', hn0.ne', hσ.ne', hc.ne']; ring
      have hratio : (1 : ℝ) / 4 ≤ (N : ℝ) / (n : ℝ) := (le_div_iff₀ hn0).mpr (by linarith)
      have hC1' : A₀ ≤ C_bern ^ 2 / (32 * (12 * c) ^ 2) := (le_div_iff₀ (by positivity)).mpr hC1
      have := mul_le_mul_of_nonneg_right hratio
        (by positivity : 0 ≤ C_bern ^ 2 / (32 * (12 * c) ^ 2) * L * 4)
      linarith [mul_le_mul_of_nonneg_right hC1' hL_pos.le]
    have hlin : A₀ * L ≤ t / (8 * K) := by
      have hsqrt_nL : Real.sqrt (18 / ξ) * L ≤ Real.sqrt ((n : ℝ) * L) := by
        have h1 : (18 / ξ) * L ^ 2 ≤ (n : ℝ) * L := by
          have : (18 / ξ) * L ≤ (n : ℝ) := by rw [div_mul_eq_mul_div, div_le_iff₀ hξ]; linarith
          nlinarith [mul_le_mul_of_nonneg_right this hL_pos.le]
        nth_rw 1 [← Real.sqrt_sq hL_pos.le]
        rw [← Real.sqrt_mul (by positivity) (L ^ 2)]
        exact Real.sqrt_le_sqrt h1
      have hN_sqrt : Real.sqrt (18 / ξ) * L ≤ 4 * ((N : ℝ) * Real.sqrt (L / (n : ℝ))) := by
        have h1 : (n : ℝ) * Real.sqrt (L / (n : ℝ)) = Real.sqrt ((n : ℝ) * L) := by
          calc (n : ℝ) * Real.sqrt (L / (n : ℝ))
              = Real.sqrt ((n : ℝ) ^ 2) * Real.sqrt (L / (n : ℝ)) := by
                rw [Real.sqrt_sq hn0.le]
            _ = Real.sqrt ((n : ℝ) ^ 2 * (L / (n : ℝ))) :=
                (Real.sqrt_mul (sq_nonneg _) (L / (n : ℝ))).symm
            _ = Real.sqrt ((n : ℝ) * L) := by congr 1; field_simp [hn0.ne']
        linarith [mul_le_mul_of_nonneg_right hn_le_4N (Real.sqrt_nonneg (L / (n : ℝ)))]
      have heq : t / (8 * K) =
          (C_bern / (32 * (12 * c))) * (4 * ((N : ℝ) * Real.sqrt (L / (n : ℝ)))) := by
        dsimp [t, B, K]; field_simp [hc.ne', hσ.ne']; ring
      have hlow : (C_bern * Real.sqrt (18 / ξ) / (32 * (12 * c))) * L ≤ t / (8 * K) := by
        rw [heq]
        calc (C_bern * Real.sqrt (18 / ξ) / (32 * (12 * c))) * L
            = (C_bern / (32 * (12 * c))) * (Real.sqrt (18 / ξ) * L) := by ring
          _ ≤ (C_bern / (32 * (12 * c))) * (4 * ((N : ℝ) * Real.sqrt (L / (n : ℝ)))) :=
              mul_le_mul_of_nonneg_left hN_sqrt (by positivity)
      exact (mul_le_mul_of_nonneg_right hC2 hL_pos.le).trans hlow
    rcases le_total u v with huv | hvu
    · have hdiv : t ^ 2 / (8 * v) ≤ t ^ 2 / (4 * (u + v)) :=
        div_le_div_of_nonneg_left (sq_nonneg t) (by dsimp [u, v]; positivity) (by linarith)
      rw [show t ^ 2 / (8 * v) = t / (8 * K) by dsimp [v]; field_simp [ht_pos.ne', hK_pos.ne']]
        at hdiv
      linarith
    · have hdiv : t ^ 2 / (8 * u) ≤ t ^ 2 / (4 * (u + v)) :=
        div_le_div_of_nonneg_left (sq_nonneg t) (by dsimp [u, v]; positivity) (by linarith)
      linarith
  have hcards : (subsets.card : ℝ) ≤ Real.exp (M₀ * Real.log 2 * L) := by
    have hnat : subsets.card ≤ 2 ^ k := (Finset.card_le_card fun S hS ↦
      Finset.mem_powerset.mpr (Finset.mem_powersetCard.mp hS).1).trans_eq
      (by rw [Finset.card_powerset, Finset.card_univ, Fintype.card_fin])
    have h2exp : ((2 ^ k : ℕ) : ℝ) = Real.exp ((k : ℝ) * Real.log 2) := by
      push_cast; conv_lhs => rw [← Real.exp_log zero_lt_two, ← Real.exp_nat_mul]
    have hmul := mul_le_mul_of_nonneg_right hk_small hlog2_pos.le
    exact ((Nat.cast_le (α := ℝ)).mpr hnat).trans (h2exp ▸ Real.exp_le_exp.mpr (by linarith))
  have htail_compl : P.real {ω | |medianOfMeans blocks (X · ω) - distMean p| ≤ B}ᶜ ≤ δ := by
    rw [show {ω | |medianOfMeans blocks (X · ω) - distMean p| ≤ B}ᶜ =
        {ω | B < |medianOfMeans blocks (X · ω) - distMean p|} by ext ω; simp [not_le]]
    have h1 := (measureReal_mono (μ := P) hcov (measure_ne_top P _)).trans
      (measureReal_biUnion_finset_le subsets _)
    have h2 : ∑ S ∈ subsets, P.real {ω | (N : ℝ) * B ≤ |∑ j ∈ S.biUnion blocks, Y j ω|} ≤
        (subsets.card : ℝ) * (2 * Real.exp (-A₀ * L)) :=
      (Finset.sum_le_sum hS_bound).trans_eq (by rw [Finset.sum_const, nsmul_eq_mul])
    have h4 : Real.exp (M₀ * Real.log 2 * L) * (2 * Real.exp (-A₀ * L)) = δ := by
      calc Real.exp (M₀ * Real.log 2 * L) * (2 * Real.exp (-A₀ * L))
          = 2 * Real.exp (M₀ * Real.log 2 * L + -A₀ * L) := by rw [Real.exp_add]; ring
        _ = 2 * Real.exp (-L) := by dsimp [A₀]; congr 2; ring
        _ = 2 * (2 / δ)⁻¹ := by
            dsimp [L]; rw [Real.exp_neg, Real.exp_log (div_pos zero_lt_two hδ0)]
        _ = δ := by field_simp [hδ0.ne']
    exact h1.trans (h2.trans ((mul_le_mul_of_nonneg_right hcards (by positivity)).trans_eq h4))
  linarith [one_sub_measureReal_compl_le_local P
    {ω | |medianOfMeans blocks (X · ω) - distMean p| ≤ B}]

/-! ### 4. Unified Master Bound, Theorem 4.1 (Sub-Exponential), and Theorem 4.3 (Sub-Gaussian) -/

private lemma six_mul_sigma_le_of_sum_le {σ S A M C : ℝ} (hσ : 0 ≤ σ) (hSA : 0 ≤ S + A)
    {lhs : ℝ} (hlhs : lhs ≤ M * (S + A)) (hMC : 6 * M ≤ C) :
    6 * σ * lhs ≤ C * σ * (S + A) := by
  calc 6 * σ * lhs ≤ 6 * σ * (M * (S + A)) := mul_le_mul_of_nonneg_left hlhs (by positivity)
    _ = (6 * M) * σ * (S + A) := by ring
    _ ≤ C * σ * (S + A) := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hMC hσ) hSA

private lemma mom_upper_bound_of_normalApproxGap {c ξ C₃ r_gap : ℝ}
    (hc : 0 < c) (hξ : 0 < ξ) (hC₃ : 0 < C₃) (hr_gap : 1 / 2 ≤ r_gap) :
    ∃ C > 0, ∃ α_max > 0,
      ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
        {n k : ℕ} [NeZero k], 1 ≤ n →
        ∀ {α δ : ℝ}, 0 < α → α < α_max →
        2 * Real.exp (-ξ * (n : ℝ) ^ (r_gap / (r_gap + 1)) / 18) < δ → δ ≤ 1 →
        k = ⌈ξ * α ^ (1 / (r_gap + 1)) * (n : ℝ)⌉₊ →
        ∀ {blocks : Fin k → Finset (Fin n)}, IsDisjointBlockFamily blocks →
        ∀ {p : Measure ℝ}, MemSubExponentialClass c p →
        (∀ {m : ℕ}, 1 ≤ m → 0 < distStdDev p →
          normalApproxGap p m ≤ C₃ / (m : ℝ) ^ r_gap) →
        ∀ {Xstar X : Fin n → Ω → ℝ}, IsAlphaContaminated p α Xstar X P →
        1 - δ ≤ P.real {ω | |medianOfMeans blocks (X · ω) - distMean p| ≤
          C * distStdDev p *
            (Real.sqrt (Real.log (2 / δ) / (n : ℝ)) + α ^ ((r_gap + 1 / 2) / (r_gap + 1)))} := by
  let q_α : ℝ := 1 / (r_gap + 1)
  let q_δ : ℝ := r_gap / (r_gap + 1)
  let β_err : ℝ := (r_gap + 1 / 2) / (r_gap + 1)
  have hr_pos : 0 < r_gap := by linarith
  have hr1_pos : 0 < r_gap + 1 := by linarith
  have hqα_pos : 0 < q_α := by dsimp [q_α]; positivity
  have hqδ_pos : 0 < q_δ := by dsimp [q_δ]; positivity
  have hqδ_le_one : q_δ ≤ 1 := by dsimp [q_δ]; rw [div_le_one hr1_pos]; linarith
  have hβ_ge_half : 1 / 2 ≤ β_err := by
    dsimp [β_err]; rw [le_div_iff₀ hr1_pos]; linarith
  have hq_sum : q_α + q_δ = 1 := by dsimp [q_α, q_δ]; field_simp [hr1_pos.ne']; ring
  have h1_sub_qα : 1 - q_α = q_δ := by linarith
  have h1_sub_half_qα : 1 - q_α / 2 = β_err := by
    dsimp [q_α, β_err]; field_simp [hr1_pos.ne']; ring
  have hrq_prod : (r_gap + 1 / 2) * q_α = β_err := by
    dsimp [q_α, β_err]; field_simp [hr1_pos.ne']
  have hrgap_qα : r_gap * q_α = q_δ := by
    dsimp [q_α, q_δ]; field_simp [hr1_pos.ne']
  let m₀ : ℕ := ⌈(6 * C₃) ^ 2⌉₊ + 1
  let n₀ : ℝ := max (2 * (m₀ : ℝ)) ((2 * (m₀ : ℝ) * ξ) ^ (1 / q_α)) + 1
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  let M₀ : ℝ := max 18 ((ξ * n₀ ^ q_δ + 1) / Real.log 2)
  have hM₀_ge18 : 18 ≤ M₀ := le_max_left _ _
  have hM₀_pos : 0 < M₀ := lt_of_lt_of_le (by norm_num) hM₀_ge18
  let A₀ : ℝ := M₀ * Real.log 2 + 1
  let C_high : ℝ := 6 * (1 + Real.sqrt (1 / ξ) + C₃ * (4 * ξ) ^ (r_gap + 1 / 2))
  let C_low_A : ℝ := 6 * (1 + C₃ * (2 * (ξ + 1)) ^ (r_gap + 1 / 2) / Real.sqrt (Real.log 2))
  let C_bern : ℝ := max (Real.sqrt (32 * A₀) * (12 * c))
    (A₀ * (32 * (12 * c)) * Real.sqrt (ξ / 18))
  have hC_bern_pos : 0 < C_bern := lt_max_of_lt_left (by positivity)
  let C : ℝ := max C_high (max C_low_A C_bern)
  have hC_pos : 0 < C := lt_max_of_lt_left (by dsimp [C_high]; positivity)
  let a₁ : ℝ := (1 / ξ) ^ (1 / q_α)
  let a₂ : ℝ := (ξ / 12) ^ (1 / q_δ)
  let a₃ : ℝ := (1 / (12 * C₃ * (4 * ξ) ^ r_gap)) ^ (1 / q_δ)
  let α_max : ℝ := min a₁ (min a₂ a₃)
  have hα_max_pos : 0 < α_max := lt_min (by dsimp [a₁]; positivity)
    (lt_min (by dsimp [a₂]; positivity) (by dsimp [a₃]; positivity))
  refine ⟨C, hC_pos, α_max, hα_max_pos, ?_⟩
  intro Ω _ P _ n k _ hn α δ hα0 hα_max hδ hδ1 hk blocks hblocks p hp hgap_bd Xstar X hcont
  have _ : IsProbabilityMeasure p := hp.memFiniteTwo.isProb
  have hn0 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hk1 : 1 ≤ k := NeZero.one_le
  have hk0 : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk1
  have hδ0 : 0 < δ := lt_trans (by positivity) hδ
  have hlog2_le : Real.log 2 ≤ Real.log (2 / δ) :=
    Real.log_le_log (by positivity) ((le_div_iff₀ hδ0).mpr (by linarith))
  have hlog_pos : 0 < Real.log (2 / δ) := lt_of_lt_of_le hlog2_pos hlog2_le
  have hlog_lt : Real.log (2 / δ) < ξ * (n : ℝ) ^ q_δ / 18 :=
    (two_mul_exp_neg_lt_iff hδ0).mp <| by
      dsimp [q_δ]; rw [show -(ξ * (n : ℝ) ^ (r_gap / (r_gap + 1)) / 18) =
        -ξ * (n : ℝ) ^ (r_gap / (r_gap + 1)) / 18 by ring]; exact hδ
  have hk_ge : ξ * α ^ q_α * (n : ℝ) ≤ (k : ℝ) := hk ▸ Nat.le_ceil _
  have hα_lt_a₁ : α < a₁ := lt_of_lt_of_le hα_max (min_le_left _ _)
  have hα_lt_a₂ : α < a₂ := lt_of_lt_of_le hα_max ((min_le_right _ _).trans (min_le_left _ _))
  have hα_lt_a₃ : α < a₃ := lt_of_lt_of_le hα_max ((min_le_right _ _).trans (min_le_right _ _))
  have hξα_lt : ξ * α ^ q_α < 1 := by
    have hpow := Real.rpow_lt_rpow hα0.le hα_lt_a₁ hqα_pos
    dsimp [a₁] at hpow
    rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hqα_pos.ne', Real.rpow_one] at hpow
    exact (mul_lt_mul_of_pos_left hpow hξ).trans_eq (mul_one_div_cancel hξ.ne')
  have hαqδ_lt_a₂ : α ^ q_δ / ξ < 1 / 12 := by
    have hpow := Real.rpow_lt_rpow hα0.le hα_lt_a₂ hqδ_pos
    dsimp [a₂] at hpow
    rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hqδ_pos.ne', Real.rpow_one] at hpow
    exact (div_lt_div_of_pos_right hpow hξ).trans_eq (by field_simp [hξ.ne'])
  have hαqδ_lt_a₃ : C₃ * (4 * ξ) ^ r_gap * α ^ q_δ < 1 / 12 := by
    have hpow := Real.rpow_lt_rpow hα0.le hα_lt_a₃ hqδ_pos
    dsimp [a₃] at hpow
    rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hqδ_pos.ne', Real.rpow_one] at hpow
    refine (mul_lt_mul_of_pos_left hpow (by positivity : 0 < C₃ * (4 * ξ) ^ r_gap)).trans_eq ?_
    field_simp [hC₃.ne', (Real.rpow_pos_of_pos (by positivity : 0 < 4 * ξ) r_gap).ne']
  have hkn : k ≤ n := by
    rw [hk, Nat.ceil_le]
    exact (mul_le_mul_of_nonneg_right hξα_lt.le hn0.le).trans_eq (one_mul _)
  let m : ℕ := n / k
  have hm1 : 1 ≤ m := Nat.div_pos hkn hk1
  have hm0 : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm1
  have hinv_m : 1 / (m : ℝ) ≤ 2 * (k : ℝ) / (n : ℝ) := inv_nat_div_le_two_mul_div hk1 hkn
  have hαnk_of_ge : 1 / (n : ℝ) ≤ α → α * (n : ℝ) / k ≤ α ^ q_δ / ξ := fun _ ↦ by
    have h1 : α * (n : ℝ) / k ≤ α * (n : ℝ) / (ξ * α ^ q_α * (n : ℝ)) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) hk_ge
    refine h1.trans_eq ?_
    have hsub : α / α ^ q_α = α ^ q_δ := by
      nth_rw 1 [← Real.rpow_one α]
      rw [← Real.rpow_sub hα0, h1_sub_qα]
    rw [← hsub]; field_simp [hn0.ne', hξ.ne', (Real.rpow_pos_of_pos hα0 q_α).ne']
  rcases eq_or_lt_of_le (distStdDev_nonneg p) with hσ0 | hσ
  · have h2s_lt : 2 * ⌊α * (n : ℝ)⌋₊ < k := by
      rcases lt_or_ge α (1 / (n : ℝ)) with hα_lt | hα_ge
      · rw [Nat.floor_eq_zero.mpr (by rw [← lt_div_iff₀ hn0]; exact hα_lt)]; omega
      · have hαnk := (hαnk_of_ge hα_ge).trans_lt hαqδ_lt_a₂
        have h2αn : 2 * α * (n : ℝ) < (k : ℝ) := by rw [div_lt_iff₀ hk0] at hαnk; linarith
        exact_mod_cast (by linarith [Nat.floor_le (by positivity : 0 ≤ α * (n : ℝ))] :
          (2 * (⌊α * (n : ℝ)⌋₊ : ℝ)) < (k : ℝ))
    have hvar0 : variance id p = 0 := by rw [← sq_distStdDev, ← hσ0]; norm_num
    have hae_p : ∀ᵐ x ∂p, x = distMean p := by
      simpa [distMean_def] using ProbabilityTheory.ae_eq_integral_of_variance_eq_zero
        (hp.memFiniteTwo.memLp_two_of_two_le le_rfl) hvar0
    have hae_Xstar : ∀ᵐ ω ∂P, ∀ j : Fin n, Xstar j ω = distMean p := by
      rw [ae_all_iff]; intro j
      exact (ae_map_iff (hcont.hasLaw_clean j).aemeasurable measurableSet_eq).mp
        ((hcont.hasLaw_clean j).map_eq ▸ hae_p)
    have hae_mom : ∀ᵐ ω ∂P, |medianOfMeans blocks (X · ω) - distMean p| ≤
        C * distStdDev p * (Real.sqrt (Real.log (2 / δ) / (n : ℝ)) + α ^ β_err) := by
      filter_upwards [hae_Xstar] with ω hω
      let Bbad := Finset.univ.filter fun i : Fin k ↦
        blockSampleMean (blocks i) (X · ω) ≠ blockSampleMean (blocks i) (Xstar · ω)
      have hbad_le : Bbad.card ≤ ⌊α * (n : ℝ)⌋₊ :=
        card_contaminated_blocks_le_local hblocks (hcont.contaminated_bound ω)
      have hgood_val : ∀ i ∈ Finset.univ \ Bbad,
          blockSampleMean (blocks i) (X · ω) = distMean p := fun i hi ↦ by
        have hnot :
            blockSampleMean (blocks i) (X · ω) = blockSampleMean (blocks i) (Xstar · ω) :=
          not_ne_iff.mp (Finset.mem_filter.not.mp (Finset.mem_sdiff.mp hi).2 ∘
            fun h ↦ ⟨Finset.mem_univ i, h⟩)
        rw [hnot, blockSampleMean_def, Finset.sum_congr rfl fun j _ ↦ hω j, Finset.sum_const,
          nsmul_eq_mul, hblocks.card_eq i]
        dsimp [m] at hm0; field_simp [hm0.ne']
      have hgood_card : k - ⌊α * (n : ℝ)⌋₊ ≤ (Finset.univ \ Bbad).card := by
        have := Finset.card_sdiff_add_card_inter (Finset.univ : Finset (Fin k)) Bbad
        simp only [Finset.univ_inter, Finset.card_univ, Fintype.card_fin] at this; omega
      have hle_mu : medianOfMeans blocks (X · ω) ≤ distMean p := by
        rw [medianOfMeans_def, TauCeti.orderStatistic_le_iff, val_momMedianIndex]
        have hsub : Finset.univ \ Bbad ⊆
            Finset.univ.filter fun i : Fin k ↦ blockSampleMean (blocks i) (X · ω) ≤ distMean p :=
          fun i hi ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ i, (hgood_val i hi).le⟩
        have hfc := hgood_card.trans (Finset.card_le_card hsub); omega
      have hmu_le : distMean p ≤ medianOfMeans blocks (X · ω) := by
        by_contra hlt; push Not at hlt
        rw [medianOfMeans_def, TauCeti.orderStatistic_lt_iff, val_momMedianIndex] at hlt
        have hsub : Finset.univ.filter
            (fun i : Fin k ↦ blockSampleMean (blocks i) (X · ω) < distMean p) ⊆ Bbad := by
          intro i hi; by_contra hi_not
          have heq := hgood_val i (Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hi_not⟩)
          linarith [(Finset.mem_filter.mp hi).2]
        have hfc := (Finset.card_le_card hsub).trans hbad_le; omega
      rw [le_antisymm hle_mu hmu_le, sub_self, abs_zero, ← hσ0, mul_zero, zero_mul]
    have hcompl0 : P.real {ω | |medianOfMeans blocks (X · ω) - distMean p| ≤
        C * distStdDev p * (Real.sqrt (Real.log (2 / δ) / (n : ℝ)) + α ^ β_err)}ᶜ = 0 := by
      rw [measureReal_def, Set.compl_ofPred, ae_iff.mp hae_mom, ENNReal.toReal_zero]
    linarith [one_sub_measureReal_compl_le_local P
      {ω | |medianOfMeans blocks (X · ω) - distMean p| ≤
        C * distStdDev p * (Real.sqrt (Real.log (2 / δ) / (n : ℝ)) + α ^ β_err)}]
  · have hg_bd : normalApproxGap p m ≤ C₃ / (m : ℝ) ^ r_gap := hgap_bd hm1 hσ
    have hg_div_sqrt : normalApproxGap p m / Real.sqrt (m : ℝ) ≤
        C₃ * (1 / (m : ℝ)) ^ (r_gap + 1 / 2) := by
      refine (div_le_div_of_nonneg_right hg_bd (Real.sqrt_nonneg (m : ℝ))).trans_eq ?_
      rw [one_div, Real.inv_rpow hm0.le, ← div_eq_mul_inv, Real.rpow_add hm0,
        ← Real.sqrt_eq_rpow, div_div]
    have hB0 : 0 ≤ Real.sqrt (Real.log (2 / δ) / (n : ℝ)) + α ^ β_err :=
      add_nonneg (Real.sqrt_nonneg _) (Real.rpow_nonneg hα0.le _)
    rcases le_or_gt (1 / (n : ℝ)) α with hα_ge | hα_lt
    · have hαnk_lt : α * (n : ℝ) / k < 1 / 12 := (hαnk_of_ge hα_ge).trans_lt hαqδ_lt_a₂
      have h2αn : 2 * α * (n : ℝ) < (k : ℝ) := by rw [div_lt_iff₀ hk0] at hαnk_lt; linarith
      have hk_gt_12 : 12 < k := by
        have h1 : 1 ≤ α * (n : ℝ) := (div_le_iff₀ hn0).mp hα_ge
        rw [div_lt_iff₀ hk0] at hαnk_lt
        exact_mod_cast (by linarith : (12 : ℝ) < (k : ℝ))
      have hk_le_2ξ : (k : ℝ) ≤ 2 * ξ * α ^ q_α * (n : ℝ) := by
        have h11 : 11 < ξ * α ^ q_α * (n : ℝ) := by
          by_contra hle; push Not at hle
          have hceil : k ≤ 11 := hk ▸ Nat.ceil_le.mpr (by linarith); omega
        linarith [hk ▸ Nat.ceil_lt_add_one (by positivity : 0 ≤ ξ * α ^ q_α * (n : ℝ))]
      have hinv_m_le : 1 / (m : ℝ) ≤ 4 * ξ * α ^ q_α := by
        calc 1 / (m : ℝ) ≤ 2 * (k : ℝ) / (n : ℝ) := hinv_m
          _ ≤ 2 * (2 * ξ * α ^ q_α * (n : ℝ)) / (n : ℝ) :=
              div_le_div_of_nonneg_right (by linarith) hn0.le
          _ = 4 * ξ * α ^ q_α := by field_simp [hn0.ne']; ring
      have hm_le : (m : ℝ) ≤ (1 / ξ) * α ^ (-q_α) := by
        have hm_div : (m : ℝ) ≤ (n : ℝ) / (k : ℝ) :=
          (le_div_iff₀ hk0).mpr (by exact_mod_cast Nat.div_mul_le_self n k)
        refine (hm_div.trans (div_le_div_of_nonneg_left hn0.le (by positivity) hk_ge)).trans_eq ?_
        rw [Real.rpow_neg hα0.le]
        field_simp [hn0.ne', hξ.ne', (Real.rpow_pos_of_pos hα0 q_α).ne']
      have hg_lt : normalApproxGap p m < 1 / 12 := by
        have h1 : C₃ / (m : ℝ) ^ r_gap = C₃ * (1 / (m : ℝ)) ^ r_gap := by
          rw [one_div, Real.inv_rpow hm0.le, ← div_eq_mul_inv]
        have h2 : C₃ * (1 / (m : ℝ)) ^ r_gap ≤ C₃ * (4 * ξ * α ^ q_α) ^ r_gap :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hinv_m_le hr_pos.le) hC₃.le
        have h3 : (4 * ξ * α ^ q_α) ^ r_gap = (4 * ξ) ^ r_gap * α ^ q_δ := by
          rw [Real.mul_rpow (by positivity) (Real.rpow_nonneg hα0.le _),
            ← Real.rpow_mul hα0.le, mul_comm q_α r_gap, hrgap_qα]
        rw [← h1, h3, ← mul_assoc] at h2
        exact (hg_bd.trans h2).trans_lt hαqδ_lt_a₃
      have hgap_cond : α * (n : ℝ) / k + normalApproxGap p m < 1 / 3 := by linarith
      have hδ_cond : 2 * Real.exp (-2 * (k : ℝ) *
          (1 / 3 - α * (n : ℝ) / k - normalApproxGap p m) ^ 2) < δ := by
        have h2 : (1 / 36 : ℝ) ≤ (1 / 3 - α * (n : ℝ) / k - normalApproxGap p m) ^ 2 :=
          (by norm_num : (1 / 36 : ℝ) ≤ (1 / 6) ^ 2).trans
            (pow_le_pow_left₀ (by norm_num) (by linarith) 2)
        have h3 : (n : ℝ) ^ q_δ ≤ α ^ q_α * (n : ℝ) := by
          have hinv : (n : ℝ) ^ (-q_α) ≤ α ^ q_α := by
            rw [Real.rpow_neg hn0.le, ← Real.inv_rpow hn0.le, ← one_div]
            exact Real.rpow_le_rpow (by positivity) hα_ge hqα_pos.le
          have hpow : (n : ℝ) ^ (-q_α) * (n : ℝ) = (n : ℝ) ^ q_δ := by
            nth_rw 2 [← Real.rpow_one (n : ℝ)]
            rw [← Real.rpow_add hn0, show -q_α + 1 = q_δ by linarith]
          rw [← hpow]; exact mul_le_mul_of_nonneg_right hinv hn0.le
        have hk18 : (k : ℝ) / 18 ≤
            2 * (k : ℝ) * (1 / 3 - α * (n : ℝ) / k - normalApproxGap p m) ^ 2 :=
          le_of_eq_of_le (by ring) (mul_le_mul_of_nonneg_left h2 (by positivity))
        have hkn' : ξ * (n : ℝ) ^ q_δ ≤ (k : ℝ) :=
          ((mul_le_mul_of_nonneg_left h3 hξ.le).trans_eq (mul_assoc _ _ _).symm).trans hk_ge
        have h4 : ξ * (n : ℝ) ^ q_δ / 18 ≤
            2 * (k : ℝ) * (1 / 3 - α * (n : ℝ) / k - normalApproxGap p m) ^ 2 := by linarith
        have hexp : 2 * Real.exp (-2 * (k : ℝ) *
            (1 / 3 - α * (n : ℝ) / k - normalApproxGap p m) ^ 2) ≤
            2 * Real.exp (-ξ * (n : ℝ) ^ q_δ / 18) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) zero_le_two
        exact hexp.trans_lt (by dsimp [q_δ]; exact hδ)
      refine (mom_error_le_normalApproxGap_prob hkn hα0.le h2αn hblocks
        hp.memFiniteTwo.integrable_id hcont hgap_cond hδ_cond hδ1).trans
        (measureReal_mono (μ := P) fun ω hω ↦ ?_)
      simp only [Set.mem_ofPred_eq] at hω ⊢
      have hterm_α : α * Real.sqrt (m : ℝ) ≤ Real.sqrt (1 / ξ) * α ^ β_err := by
        calc α * Real.sqrt (m : ℝ)
            ≤ α * Real.sqrt ((1 / ξ) * α ^ (-q_α)) :=
              mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hm_le) hα0.le
          _ = Real.sqrt (1 / ξ) * (α * Real.sqrt (α ^ (-q_α))) := by
              rw [Real.sqrt_mul (by positivity)]; ring
          _ = Real.sqrt (1 / ξ) * α ^ β_err := by
              congr 1; rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hα0.le]
              nth_rw 1 [← Real.rpow_one α]
              rw [← Real.rpow_add hα0, show (1 : ℝ) + -q_α * (1 / 2) = β_err by linarith]
      have hterm_g : normalApproxGap p m / Real.sqrt (m : ℝ) ≤
          C₃ * (4 * ξ) ^ (r_gap + 1 / 2) * α ^ β_err := by
        have h2 : C₃ * (1 / (m : ℝ)) ^ (r_gap + 1 / 2) ≤
            C₃ * (4 * ξ * α ^ q_α) ^ (r_gap + 1 / 2) :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hinv_m_le (by positivity))
            hC₃.le
        refine hg_div_sqrt.trans (h2.trans_eq ?_)
        rw [Real.mul_rpow (by positivity) (Real.rpow_nonneg hα0.le _),
          ← Real.rpow_mul hα0.le, mul_comm q_α, hrq_prod, mul_assoc]
      have hsum : Real.sqrt (Real.log (2 / δ) / (n : ℝ)) + α * Real.sqrt (m : ℝ) +
          normalApproxGap p m / Real.sqrt (m : ℝ) ≤
          (1 + Real.sqrt (1 / ξ) + C₃ * (4 * ξ) ^ (r_gap + 1 / 2)) *
            (Real.sqrt (Real.log (2 / δ) / (n : ℝ)) + α ^ β_err) := by
        have ha : 0 ≤ (Real.sqrt (1 / ξ) + C₃ * (4 * ξ) ^ (r_gap + 1 / 2)) *
            Real.sqrt (Real.log (2 / δ) / (n : ℝ)) := by positivity
        have hb : 0 ≤ α ^ β_err := Real.rpow_nonneg hα0.le _
        have hid : (1 + Real.sqrt (1 / ξ) + C₃ * (4 * ξ) ^ (r_gap + 1 / 2)) *
            (Real.sqrt (Real.log (2 / δ) / (n : ℝ)) + α ^ β_err) =
            Real.sqrt (Real.log (2 / δ) / (n : ℝ)) +
              Real.sqrt (1 / ξ) * α ^ β_err + C₃ * (4 * ξ) ^ (r_gap + 1 / 2) * α ^ β_err +
              ((Real.sqrt (1 / ξ) + C₃ * (4 * ξ) ^ (r_gap + 1 / 2)) *
                Real.sqrt (Real.log (2 / δ) / (n : ℝ)) + α ^ β_err) := by ring
        linarith
      exact hω.trans (six_mul_sigma_le_of_sum_le hσ.le hB0 hsum (le_max_left C_high _))
    · have hcont0 : IsAlphaContaminated p 0 Xstar X P :=
        ⟨hcont.indep_clean, hcont.hasLaw_clean, hcont.measurable_contaminated, fun ω ↦ by
          rw [isSampleAlphaContaminated_iff_card_ne_le, zero_mul]
          have hcard := isSampleAlphaContaminated_iff_card_ne_le.mp (hcont.contaminated_bound ω)
          have hlt1 : (Finset.univ.filter fun j : Fin n ↦ X j ω ≠ Xstar j ω).card < 1 := by
            exact_mod_cast hcard.trans_lt ((lt_div_iff₀ hn0).mp hα_lt)
          simp [Nat.lt_one_iff.mp hlt1]⟩
      have hk_ub : (k : ℝ) ≤ ξ * (n : ℝ) ^ q_δ + 1 := by
        have h1 : α ^ q_α ≤ (n : ℝ) ^ (-q_α) := by
          rw [Real.rpow_neg hn0.le, ← Real.inv_rpow hn0.le, ← one_div]
          exact Real.rpow_le_rpow hα0.le hα_lt.le hqα_pos.le
        have hpow : (n : ℝ) ^ (-q_α) * (n : ℝ) = (n : ℝ) ^ q_δ := by
          nth_rw 2 [← Real.rpow_one (n : ℝ)]
          rw [← Real.rpow_add hn0, show -q_α + 1 = q_δ by linarith]
        have h2 : ξ * α ^ q_α * (n : ℝ) ≤ ξ * (n : ℝ) ^ q_δ :=
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 hξ.le) hn0.le).trans_eq
            (by rw [mul_assoc, hpow])
        linarith [hk ▸ Nat.ceil_lt_add_one (by positivity : 0 ≤ ξ * α ^ q_α * (n : ℝ))]
      rcases lt_or_ge (M₀ * Real.log (2 / δ)) (k : ℝ) with hk_big | hk_small
      · have hk18 : 18 * Real.log (2 / δ) < (k : ℝ) := by
          linarith [mul_le_mul_of_nonneg_right hM₀_ge18 hlog_pos.le]
        have hn_gt : n₀ < (n : ℝ) := by
          have h1 : ξ * n₀ ^ q_δ + 1 ≤ M₀ * Real.log 2 :=
            (div_le_iff₀ hlog2_pos).mp (le_max_right _ _)
          have h2 : M₀ * Real.log 2 ≤ M₀ * Real.log (2 / δ) :=
            mul_le_mul_of_nonneg_left hlog2_le hM₀_pos.le
          by_contra hle; push Not at hle
          linarith [mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hn0.le hle hqδ_pos.le) hξ.le]
        have hm_ge_m₀ : m₀ ≤ m := by
          have h2m₀ : (m₀ : ℝ) < (n : ℝ) / 2 := by
            have : 2 * (m₀ : ℝ) ≤ n₀ - 1 := by
              dsimp [n₀]
              linarith [le_max_left (2 * (m₀ : ℝ)) ((2 * (m₀ : ℝ) * ξ) ^ (1 / q_α))]
            linarith
          have hm₀ξ : (m₀ : ℝ) * ξ * (n : ℝ) ^ q_δ < (n : ℝ) / 2 := by
            have hpow_lt : (2 * (m₀ : ℝ) * ξ) ^ (1 / q_α) < (n : ℝ) := by
              dsimp [n₀] at hn_gt
              linarith [le_max_right (2 * (m₀ : ℝ)) ((2 * (m₀ : ℝ) * ξ) ^ (1 / q_α))]
            have hpow_qα := Real.rpow_lt_rpow (by positivity) hpow_lt hqα_pos
            rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hqα_pos.ne',
              Real.rpow_one] at hpow_qα
            have hmul := mul_lt_mul_of_pos_right hpow_qα (Real.rpow_pos_of_pos hn0 q_δ)
            rw [← Real.rpow_add hn0, hq_sum, Real.rpow_one] at hmul; linarith
          have hm₀k : (m₀ : ℝ) * (k : ℝ) ≤ (n : ℝ) := by
            have := mul_le_mul_of_nonneg_left hk_ub (Nat.cast_nonneg m₀); linarith
          exact (Nat.le_div_iff_mul_le hk1).mpr (by exact_mod_cast hm₀k)
        have hg_le_sixth : normalApproxGap p m ≤ 1 / 6 := by
          have hm_ge_sq : (6 * C₃) ^ 2 ≤ (m : ℝ) := by
            have h1 : (6 * C₃) ^ 2 < (m₀ : ℝ) := by
              dsimp [m₀]; push_cast; linarith [Nat.le_ceil ((6 * C₃) ^ 2)]
            linarith [show (m₀ : ℝ) ≤ (m : ℝ) from by exact_mod_cast hm_ge_m₀]
          have hpow_ge : Real.sqrt (m : ℝ) ≤ (m : ℝ) ^ r_gap := by
            rw [Real.sqrt_eq_rpow]
            exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hm1) hr_gap
          have h1 : normalApproxGap p m ≤ C₃ / Real.sqrt (m : ℝ) :=
            hg_bd.trans (div_le_div_of_nonneg_left hC₃.le (Real.sqrt_pos.mpr hm0) hpow_ge)
          have hsqrt_ge : 6 * C₃ ≤ Real.sqrt (m : ℝ) := by
            rw [← Real.sqrt_sq (by positivity : 0 ≤ 6 * C₃)]
            exact Real.sqrt_le_sqrt hm_ge_sq
          exact h1.trans ((div_le_iff₀ (Real.sqrt_pos.mpr hm0)).mpr (by linarith))
        have hgap_cond : 0 * (n : ℝ) / k + normalApproxGap p m < 1 / 3 := by
          simp only [zero_mul, zero_div, zero_add]; linarith
        have hδ_cond : 2 * Real.exp (-2 * (k : ℝ) *
            (1 / 3 - 0 * (n : ℝ) / k - normalApproxGap p m) ^ 2) < δ := by
          simp only [zero_mul, zero_div, sub_zero]
          have h2 : (1 / 36 : ℝ) ≤ (1 / 3 - normalApproxGap p m) ^ 2 :=
            (by norm_num : (1 / 36 : ℝ) ≤ (1 / 6) ^ 2).trans
              (pow_le_pow_left₀ (by norm_num) (by linarith) 2)
          have hk18' : (k : ℝ) / 18 ≤ 2 * (k : ℝ) * (1 / 3 - normalApproxGap p m) ^ 2 :=
            le_of_eq_of_le (by ring) (mul_le_mul_of_nonneg_left h2 (by positivity))
          rw [show -2 * (k : ℝ) * (1 / 3 - normalApproxGap p m) ^ 2 =
            -(2 * (k : ℝ) * (1 / 3 - normalApproxGap p m) ^ 2) by ring]
          exact (two_mul_exp_neg_lt_iff hδ0).mpr (by linarith)
        refine (mom_error_le_normalApproxGap_prob hkn le_rfl
          (by linarith : 2 * 0 * (n : ℝ) < k) hblocks hp.memFiniteTwo.integrable_id hcont0
          hgap_cond hδ_cond hδ1).trans (measureReal_mono (μ := P) fun ω hω ↦ ?_)
        simp only [Set.mem_ofPred_eq, zero_mul, add_zero] at hω ⊢
        have hnqδ : (1 : ℝ) ≤ (n : ℝ) ^ q_δ := Real.one_le_rpow hn1 hqδ_pos.le
        have hinv_m2 : 1 / (m : ℝ) ≤ 2 * (ξ + 1) * (n : ℝ) ^ (-q_α) := by
          calc 1 / (m : ℝ) ≤ 2 * (k : ℝ) / (n : ℝ) := hinv_m
            _ ≤ 2 * ((ξ + 1) * (n : ℝ) ^ q_δ) / (n : ℝ) :=
                div_le_div_of_nonneg_right (by rw [add_mul, one_mul]; linarith) hn0.le
            _ = 2 * (ξ + 1) * (n : ℝ) ^ (-q_α) := by
                have hp2 : (n : ℝ) ^ q_δ / (n : ℝ) = (n : ℝ) ^ (-q_α) := by
                  nth_rw 2 [← Real.rpow_one (n : ℝ)]
                  rw [← Real.rpow_sub hn0, show q_δ - 1 = -q_α by linarith]
                rw [← hp2]; ring
        have hg_term : normalApproxGap p m / Real.sqrt (m : ℝ) ≤
            (C₃ * (2 * (ξ + 1)) ^ (r_gap + 1 / 2) / Real.sqrt (Real.log 2)) *
              Real.sqrt (Real.log (2 / δ) / (n : ℝ)) := by
          have h2 : C₃ * (1 / (m : ℝ)) ^ (r_gap + 1 / 2) ≤
              C₃ * (2 * (ξ + 1)) ^ (r_gap + 1 / 2) * (n : ℝ) ^ (-β_err) := by
            refine (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hinv_m2
              (by positivity)) hC₃.le).trans_eq ?_
            rw [Real.mul_rpow (by positivity) (Real.rpow_nonneg hn0.le _),
              ← Real.rpow_mul hn0.le, neg_mul, mul_comm q_α, hrq_prod, mul_assoc]
          have h4 : (n : ℝ) ^ (-β_err) ≤
              Real.sqrt (Real.log (2 / δ) / (n : ℝ)) / Real.sqrt (Real.log 2) := by
            have hle_exp : -β_err ≤ -(1 / 2) := by linarith
            refine (Real.rpow_le_rpow_of_exponent_le hn1 hle_exp).trans ?_
            rw [Real.rpow_neg hn0.le, ← Real.sqrt_eq_rpow, ← one_div, Real.sqrt_div hlog_pos.le,
              div_div, mul_comm (Real.sqrt (n : ℝ)), ← div_div]
            exact div_le_div_of_nonneg_right
              ((one_le_div (Real.sqrt_pos.mpr hlog2_pos)).mpr (Real.sqrt_le_sqrt hlog2_le))
              (Real.sqrt_nonneg _)
          exact hg_div_sqrt.trans (h2.trans ((mul_le_mul_of_nonneg_left h4
            (by positivity)).trans_eq (by ring)))
        have hsum : Real.sqrt (Real.log (2 / δ) / (n : ℝ)) +
            normalApproxGap p m / Real.sqrt (m : ℝ) ≤
            (1 + C₃ * (2 * (ξ + 1)) ^ (r_gap + 1 / 2) / Real.sqrt (Real.log 2)) *
              (Real.sqrt (Real.log (2 / δ) / (n : ℝ)) + α ^ β_err) := by
          have hid : (1 + C₃ * (2 * (ξ + 1)) ^ (r_gap + 1 / 2) / Real.sqrt (Real.log 2)) *
              Real.sqrt (Real.log (2 / δ) / (n : ℝ)) =
              Real.sqrt (Real.log (2 / δ) / (n : ℝ)) +
                (C₃ * (2 * (ξ + 1)) ^ (r_gap + 1 / 2) / Real.sqrt (Real.log 2)) *
                  Real.sqrt (Real.log (2 / δ) / (n : ℝ)) := by ring
          have h1 : Real.sqrt (Real.log (2 / δ) / (n : ℝ)) +
              normalApproxGap p m / Real.sqrt (m : ℝ) ≤
              (1 + C₃ * (2 * (ξ + 1)) ^ (r_gap + 1 / 2) / Real.sqrt (Real.log 2)) *
                Real.sqrt (Real.log (2 / δ) / (n : ℝ)) := by linarith
          exact h1.trans (mul_le_mul_of_nonneg_left
            (le_add_of_nonneg_right (Real.rpow_nonneg hα0.le β_err)) (by positivity))
        exact hω.trans (six_mul_sigma_le_of_sum_le hσ.le hB0 hsum
          ((le_max_left _ _).trans (le_max_right _ _)))
      · have hlog_n : Real.log (2 / δ) ≤ ξ * (n : ℝ) / 18 := by
          have hnqδ : (n : ℝ) ^ q_δ ≤ (n : ℝ) := by
            conv_rhs => rw [← Real.rpow_one (n : ℝ)]
            exact Real.rpow_le_rpow_of_exponent_le hn1 hqδ_le_one
          linarith [mul_le_mul_of_nonneg_left hnqδ hξ.le]
        have hC1 : A₀ * (32 * (12 * c) ^ 2) ≤ C_bern ^ 2 := by
          have hsq := pow_le_pow_left₀ (by positivity)
            (le_max_left (Real.sqrt (32 * A₀) * (12 * c)) _ : _ ≤ C_bern) 2
          rw [mul_pow, Real.sq_sqrt (by positivity)] at hsq
          exact le_of_eq_of_le (by ring) hsq
        have hC2 : A₀ ≤ C_bern * Real.sqrt (18 / ξ) / (32 * (12 * c)) := by
          have hmul := mul_le_mul_of_nonneg_right
            (le_max_right _ (A₀ * (32 * (12 * c)) * Real.sqrt (ξ / 18)) : _ ≤ C_bern)
            (Real.sqrt_nonneg (18 / ξ))
          have hprod : Real.sqrt (ξ / 18) * Real.sqrt (18 / ξ) = 1 := by
            rw [← Real.sqrt_mul (by positivity),
              show (ξ / 18) * (18 / ξ) = 1 by field_simp [hξ.ne'], Real.sqrt_one]
          have h1 : A₀ * (32 * (12 * c)) ≤ C_bern * Real.sqrt (18 / ξ) := by
            calc A₀ * (32 * (12 * c))
                = (A₀ * (32 * (12 * c)) * Real.sqrt (ξ / 18)) * Real.sqrt (18 / ξ) := by
                  rw [mul_assoc, hprod, mul_one]
              _ ≤ C_bern * Real.sqrt (18 / ξ) := hmul
          exact (le_div_iff₀ (by positivity)).mpr h1
        have hbern := mom_clean_subset_bernstein_bound hn hkn hblocks hc hξ hM₀_pos hC_bern_pos
          hp hσ hcont0 hδ0 hδ1 hk_small hlog_n hC1 hC2
        have hC_ge : C_bern ≤ C := (le_max_right _ _).trans (le_max_right _ _)
        refine hbern.trans (measureReal_mono (μ := P) fun ω hω ↦ ?_)
        simp only [Set.mem_ofPred_eq] at hω ⊢
        have h1 : C_bern * distStdDev p * Real.sqrt (Real.log (2 / δ) / (n : ℝ)) ≤
            C * distStdDev p * Real.sqrt (Real.log (2 / δ) / (n : ℝ)) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC_ge hσ.le) (Real.sqrt_nonneg _)
        linarith [mul_nonneg (mul_nonneg hC_pos.le hσ.le) (Real.rpow_nonneg hα0.le β_err)]

/-- Theorem 4.1 (`\label{thm:SE}`, `paper.tex:386-395`, proof `apendice.tex:277-297`):
sub-exponential Median-of-Means upper bound of order
$O(\sqrt{\log(2 / \delta) / n} + \alpha^{2 / 3})$ over $\mathcal{P}_{\mathrm{SE}}(c)$ for block
count $k = \lceil \xi \alpha^{2 / 3} n \rceil$ and $\delta > 2 \exp(-\xi n^{1 / 3} / 18)$. -/
theorem mom_subexponential_upper_bound {c ξ : ℝ} (hc : 0 < c) (hξ : 0 < ξ) :
    ∃ C > 0, ∃ α_max > 0,
      ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
        {n k : ℕ} [NeZero k], 1 ≤ n →
        ∀ {α δ : ℝ}, 0 < α → α < α_max →
        2 * Real.exp (-ξ * (n : ℝ) ^ (1 / 3 : ℝ) / 18) < δ → δ ≤ 1 →
        k = ⌈ξ * α ^ (2 / 3 : ℝ) * (n : ℝ)⌉₊ →
        ∀ {blocks : Fin k → Finset (Fin n)}, IsDisjointBlockFamily blocks →
        ∀ {p : Measure ℝ}, MemSubExponentialClass c p →
        ∀ {Xstar X : Fin n → Ω → ℝ}, IsAlphaContaminated p α Xstar X P →
        1 - δ ≤ P.real {ω | |medianOfMeans blocks (X · ω) - distMean p| ≤
          C * distStdDev p * (Real.sqrt (Real.log (2 / δ) / (n : ℝ)) + α ^ (2 / 3 : ℝ))} := by
  obtain ⟨C, hC, α_max, hα_max, hbound⟩ :=
    mom_upper_bound_of_normalApproxGap (c := c) (ξ := ξ) (C₃ := 729 * c ^ 3) (r_gap := 1 / 2)
      hc hξ (by positivity) le_rfl
  refine ⟨C, hC, α_max, hα_max, ?_⟩
  intro Ω _ P _ n k _ hn α δ hα0 hαm hδ hδ1 hk blocks hblocks p hp Xstar X hcont
  have h13 : (1 / 2 : ℝ) / (1 / 2 + 1) = 1 / 3 := by norm_num
  have h23 : 1 / ((1 / 2 : ℝ) + 1) = 2 / 3 := by norm_num
  have hβ : ((1 / 2 : ℝ) + 1 / 2) / (1 / 2 + 1) = 2 / 3 := by norm_num
  rw [← hβ]
  exact hbound hn hα0 hαm (by rw [h13]; exact hδ) hδ1 (by rw [h23]; exact hk) hblocks hp
    (fun {m} hm hσ ↦ (normalApproxGap_le_of_memSubExponentialClass hp hσ hm).trans_eq
      (by rw [Real.sqrt_eq_rpow])) hcont

/-- Theorem 4.3 (`\label{thm:SG_s}`, `paper.tex:447-455`, proof `apendice.tex:302-327`):
moment-matched sub-Gaussian Median-of-Means upper bound of order
$O(\sqrt{\log(2 / \delta) / n} + \alpha^{s / (s + 1)})$ over
$\mathcal{P}_{\mathrm{SG}}^s(c, M)$ ($s \ge 3$) for block count
$k = \lceil \xi \alpha^{2 / (s + 1)} n \rceil$ and
$\delta > 2 \exp(-\xi n^{(s - 1) / (s + 1)} / 18)$. -/
theorem mom_subgaussian_moment_matched_upper_bound (s : ℕ) {c M ξ : ℝ}
    (hs : 3 ≤ s) (hc : 0 < c) (hM : 0 < M) (hξ : 0 < ξ) :
    ∃ C > 0, ∃ α_max > 0,
      ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
        {n k : ℕ} [NeZero k], 1 ≤ n →
        ∀ {α δ : ℝ}, 0 < α → α < α_max →
        2 * Real.exp (-ξ * (n : ℝ) ^ (((s : ℝ) - 1) / ((s : ℝ) + 1)) / 18) < δ → δ ≤ 1 →
        k = ⌈ξ * α ^ (2 / ((s : ℝ) + 1)) * (n : ℝ)⌉₊ →
        ∀ {blocks : Fin k → Finset (Fin n)}, IsDisjointBlockFamily blocks →
        ∀ {p : Measure ℝ}, MemMomentMatchedSubGaussianClass s c M p →
        ∀ {Xstar X : Fin n → Ω → ℝ}, IsAlphaContaminated p α Xstar X P →
        1 - δ ≤ P.real {ω | |medianOfMeans blocks (X · ω) - distMean p| ≤
          C * distStdDev p *
            (Real.sqrt (Real.log (2 / δ) / (n : ℝ)) + α ^ ((s : ℝ) / ((s : ℝ) + 1)))} := by
  obtain ⟨C₃, hC₃, hgap⟩ := normalApproxGap_le_of_memMomentMatchedSubGaussianClass s hs hc hM
  have hs_ge3 : (3 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs
  let r_gap : ℝ := ((s : ℝ) - 1) / 2
  have hr_gap : 1 / 2 ≤ r_gap := by dsimp [r_gap]; linarith
  obtain ⟨C, hC, α_max, hα_max, hbound⟩ :=
    mom_upper_bound_of_normalApproxGap (c := c) (ξ := ξ) (C₃ := C₃) (r_gap := r_gap)
      hc hξ hC₃ hr_gap
  refine ⟨C, hC, α_max, hα_max, ?_⟩
  intro Ω _ P _ n k _ hn α δ hα0 hαm hδ hδ1 hk blocks hblocks p hp Xstar X hcont
  have hr1 : r_gap + 1 = ((s : ℝ) + 1) / 2 := by dsimp [r_gap]; ring
  have hs1 : (s : ℝ) + 1 ≠ 0 := by linarith
  have h1 : r_gap / (r_gap + 1) = ((s : ℝ) - 1) / ((s : ℝ) + 1) := by
    rw [hr1]; dsimp [r_gap]; field_simp [hs1]
  have h2 : 1 / (r_gap + 1) = 2 / ((s : ℝ) + 1) := by
    rw [hr1]; field_simp [hs1]
  have h3 : (r_gap + 1 / 2) / (r_gap + 1) = (s : ℝ) / ((s : ℝ) + 1) := by
    rw [hr1]; dsimp [r_gap]; field_simp [hs1]; ring
  rw [← h3]
  exact hbound hn hα0 hαm (by rw [h1]; exact hδ) hδ1 (by rw [h2]; exact hk) hblocks
    hp.memSubGaussian.toSubExponential (fun {m} hm _ ↦ hgap hp hm) hcont

end Papers.arxiv_2510_07867
