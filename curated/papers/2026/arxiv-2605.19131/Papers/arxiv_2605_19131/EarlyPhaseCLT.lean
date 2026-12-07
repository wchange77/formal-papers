module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Julian Becker, Konstantinos Panagiotou,
   "Limit Laws for Consensus Protocols on the Complete Graph", arXiv:2605.19131 (v2),
   https://arxiv.org/abs/2605.19131v2. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Papers.arxiv_2605_19131.MarkovCoupling
public import Papers.arxiv_2605_19131.UpdateFunction

import PaperLib.Probability.Cdf.LatticeOscillation
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.MeasureTheory.Measure.TightNormed
import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Cdf
import TauCeti.Probability.Distributions.Binomial.Basic
import TauCeti.Probability.Distributions.Gaussian.Cdf

/-!
# Early-Phase Central Limit Theorem and Rescaled Majority Fluctuations

This module proves the early-round Gaussian central limit theorem and its Pólya
uniform upper-tail corollaries from Julian Becker and Konstantinos Panagiotou,
*Limit Laws for Consensus Protocols on the Complete Graph* (`arXiv:2605.19131v2`).

## Main declarations

* `Papers.arxiv_2605_19131.cltNormalized`: centered/rescaled fluctuation `(x - n/2) / √n`.
* `Papers.arxiv_2605_19131.tendstoInDistribution_cltNormalized`: early-round Gaussian central
  limit theorem `(X_t - n/2) / √n → N(μ_t, σ_t^2)`.
* `Papers.arxiv_2605_19131.tendstoInDistribution_majorityCount_cltNormalized` and
  `tendsto_sSup_majorityCount_sub_gaussian`: rescaled majority-count convergence and uniform
  upper-tail approximation for `M_{t_1}`.
* `Papers.arxiv_2605_19131.tendsto_scaledCltGaussian_along_pow`: weak convergence
  `Z_{γ^k} → N(d, 1 / (4(γ^2 - 1)))` as `k → ∞`.

## Source correspondence

* Section 1.2 (`\label{sec: proof overview}`, `main.tex:371–411`):
  `tendstoInDistribution_cltNormalized`,
  `tendstoInDistribution_majorityCount_cltNormalized`,
  `tendsto_sSup_majorityCount_sub_gaussian`, and
  `tendsto_scaledCltGaussian_along_pow`.
* Section 2 (`\label{subsec: Proof of CLT}`, `main.tex:749–826`): characteristic-function induction
  for `(X_t - n/2)/√n`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2605_19131

open BoundedContinuousFunction Complex Filter MeasureTheory ProbabilityTheory Set
open TauCeti.Probability
open scoped Asymptotics ENNReal NNReal ProbabilityTheory RealInnerProductSpace Topology unitInterval

/-! ### Rescaled Fluctuations and CLT Parameter Identities -/

/-- Centered and `√n`-rescaled opinion fluctuation `(x - n / 2) / √n`. -/
noncomputable def cltNormalized (n : ℕ) (x : ℝ) : ℝ :=
  (x - (n : ℝ) / 2) / √(n : ℝ)

/-- Definitional unfolding of `cltNormalized`. -/
theorem cltNormalized_def (n : ℕ) (x : ℝ) :
    cltNormalized n x = (x - (n : ℝ) / 2) / √(n : ℝ) := by rfl

@[simp]
theorem cltNormalized_apply (n : ℕ) (x : ℝ) :
    cltNormalized n x = (x - (n : ℝ) / 2) / √(n : ℝ) := by rfl

/-- Continuity of `cltNormalized n`. -/
@[fun_prop]
theorem continuous_cltNormalized (n : ℕ) : Continuous (cltNormalized n) :=
  (continuous_id.sub continuous_const).div_const _

/-- Measurability of `cltNormalized n`. -/
@[fun_prop]
theorem measurable_cltNormalized (n : ℕ) : Measurable (cltNormalized n) :=
  (continuous_cltNormalized n).measurable

/-- Inversion identity `n / 2 + cltNormalized n x * √n = x` for `1 ≤ n`. -/
theorem half_add_cltNormalized_mul_sqrt {n : ℕ} (hn : 1 ≤ n) (x : ℝ) :
    (n : ℝ) / 2 + cltNormalized n x * √(n : ℝ) = x := by
  have hsq : √(n : ℝ) ≠ 0 := Real.sqrt_ne_zero'.mpr (Nat.cast_pos.mpr hn)
  rw [cltNormalized_apply, div_mul_cancel₀ _ hsq]; ring

/-- Majority-count identity `majorityCount n X t ω = n / 2 + |X t ω - n / 2|` (line 387). -/
theorem majorityCount_eq_half_add_abs {Ω : Type*} (n : ℕ) (X : ℕ → Ω → ℝ) (t : ℕ) (ω : Ω) :
    majorityCount n X t ω = (n : ℝ) / 2 + |X t ω - (n : ℝ) / 2| := by
  rw [majorityCount_apply]
  rcases le_total ((n : ℝ) / 2) (X t ω) with h | h
  · rw [max_eq_left (by linarith), abs_of_nonneg (by linarith)]; ring
  · rw [max_eq_right (by linarith), abs_of_nonpos (by linarith)]; ring

/-- Rescaled majority count equals `|cltNormalized n (X t ω)|` (line 388). -/
theorem cltNormalized_majorityCount {Ω : Type*} (n : ℕ) (X : ℕ → Ω → ℝ) (t : ℕ) (ω : Ω) :
    cltNormalized n (majorityCount n X t ω) = |cltNormalized n (X t ω)| := by
  rw [majorityCount_eq_half_add_abs, cltNormalized_apply, cltNormalized_apply, add_sub_cancel_left,
    abs_div, abs_of_nonneg (Real.sqrt_nonneg _)]

private lemma tendsto_sqrt_natCast_atTop : Tendsto (fun n : ℕ ↦ √(n : ℝ)) atTop atTop :=
  Filter.tendsto_atTop_atTop.mpr fun b ↦ ⟨⌈max b 0 ^ 2⌉₊, fun n hn ↦ by
    rcases le_or_gt b 0 with hb | hb
    · exact hb.trans (Real.sqrt_nonneg _)
    · rw [← Real.sqrt_sq hb.le]
      refine Real.sqrt_le_sqrt ((le_trans ?_ (Nat.le_ceil _)).trans (Nat.cast_le.mpr hn))
      rw [max_eq_left hb.le]⟩

/-- Under `IsInitialConfig d x₀`, `(x₀ n - n / 2) / √n → d` as `n → ∞`. -/
theorem IsInitialConfig.tendsto_cltNormalized {d : ℝ} {x₀ : ℕ → ℝ} (hx₀ : IsInitialConfig d x₀) :
    Tendsto (fun n : ℕ ↦ cltNormalized n (x₀ n)) atTop (𝓝 d) := by
  rw [isInitialConfig_iff] at hx₀
  have hdiv := hx₀.tendsto_div_nhds_zero
  have hadd : Tendsto (fun n : ℕ ↦ d + (x₀ n - ((n : ℝ) / 2 + d * √(n : ℝ))) / √(n : ℝ))
      atTop (𝓝 (d + 0)) := tendsto_const_nhds.add hdiv
  rw [add_zero] at hadd
  refine hadd.congr' ?_
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
  have hsq : √(n : ℝ) ≠ 0 := Real.sqrt_ne_zero'.mpr (Nat.cast_pos.mpr hn)
  rw [cltNormalized_apply]; field_simp [hsq]; ring

/-- Under `IsInitialConfig d x₀`, eventually `1 ≤ n` and `x₀ n ∈ [0, n]`. -/
theorem IsInitialConfig.eventually_one_le_and_mem_Icc {d : ℝ} {x₀ : ℕ → ℝ}
    (hx₀ : IsInitialConfig d x₀) :
    ∀ᶠ n : ℕ in atTop, 1 ≤ n ∧ x₀ n ∈ Icc (0 : ℝ) (n : ℝ) := by
  have htend := hx₀.tendsto_cltNormalized
  have hball := htend.eventually (Metric.ball_mem_nhds d zero_lt_one)
  have hdiv : Tendsto (fun n : ℕ ↦ (|d| + 1) / √(n : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_sqrt_natCast_atTop
  filter_upwards [eventually_ge_atTop (1 : ℕ), hball,
    hdiv.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4))] with n hn hbd hsmall
  refine ⟨hn, ?_⟩
  have hnpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hsqpos : 0 < √(n : ℝ) := Real.sqrt_pos.mpr hnpos
  rw [Real.dist_eq] at hbd
  have habs : |cltNormalized n (x₀ n)| ≤ |d| + 1 := by
    have := abs_sub_abs_le_abs_sub (cltNormalized n (x₀ n)) d
    linarith [le_abs_self d, neg_le_abs d]
  have hdiff : |x₀ n - (n : ℝ) / 2| ≤ (|d| + 1) * √(n : ℝ) := by
    rwa [cltNormalized_apply, abs_div, abs_of_pos hsqpos, div_le_iff₀ hsqpos] at habs
  have hquarter : (|d| + 1) * √(n : ℝ) < (n : ℝ) / 4 := by
    have h1 := (div_lt_iff₀ hsqpos).mp (mem_Iio.mp hsmall)
    have h2 := mul_lt_mul_of_pos_right h1 hsqpos
    rwa [mul_assoc, Real.mul_self_sqrt hnpos.le,
      show 1 / 4 * (n : ℝ) = (n : ℝ) / 4 by ring] at h2
  have hb := abs_le.mp hdiff
  exact ⟨by linarith, by linarith⟩

/-- Mean recursion `cltMean γ d (t + 1) = γ * cltMean γ d t`. -/
theorem cltMean_succ (γ d : ℝ) (t : ℕ) : cltMean γ d (t + 1) = γ * cltMean γ d t := by
  simp only [cltMean_apply, pow_succ']; ring

/-- Variance recursion `(cltVar γ (t + 1) : ℝ) = 1 / 4 + γ^2 * (cltVar γ t : ℝ)` for `1 < γ`. -/
theorem coe_cltVar_succ {γ : ℝ} (hγ : 1 < γ) (t : ℕ) :
    (cltVar γ (t + 1) : ℝ) = 1 / 4 + γ ^ 2 * (cltVar γ t : ℝ) := by
  rw [coe_cltVar_of_gt_one hγ, coe_cltVar_of_gt_one hγ]
  have hden' : γ ^ 2 - 1 ≠ 0 := by nlinarith
  have hden : 4 * (γ ^ 2 - 1) ≠ 0 := by nlinarith
  have hpow : γ ^ (2 * (t + 1)) = γ ^ (2 * t) * γ ^ 2 := by rw [Nat.mul_add, pow_add]
  rw [hpow]
  field_simp [hden, hden']; ring

/-- At `t = 0` and `1 < γ`, `cltVar γ 0 = 0`. -/
theorem cltVar_zero_of_gt_one {γ : ℝ} (hγ : 1 < γ) : cltVar γ 0 = 0 := by
  apply NNReal.eq
  simp [coe_cltVar_of_gt_one hγ]

/-- Strict positivity of `cltVar γ t` for `1 < γ` and `1 ≤ t`. -/
theorem cltVar_pos_of_one_le {γ : ℝ} (hγ : 1 < γ) {t : ℕ} (ht : 1 ≤ t) :
    0 < (cltVar γ t : ℝ) := by
  rw [coe_cltVar_of_gt_one hγ]
  refine div_pos ?_ (by nlinarith)
  have hgt : (1 : ℝ) < γ ^ (2 * t) := one_lt_pow₀ hγ (by omega)
  linarith

/-- Non-vanishing `cltVar γ t ≠ 0` for `1 < γ` and `1 ≤ t`. -/
theorem cltVar_ne_zero {γ : ℝ} (hγ : 1 < γ) {t : ℕ} (ht : 1 ≤ t) : cltVar γ t ≠ 0 := by
  intro h0
  have hpos := cltVar_pos_of_one_le hγ ht
  rw [h0, NNReal.coe_zero] at hpos
  exact lt_irrefl 0 hpos

/-- Strict positivity of `asympVar γ` for `1 < γ`. -/
theorem asympVar_pos {γ : ℝ} (hγ : 1 < γ) : 0 < (asympVar γ : ℝ) := by
  rw [coe_asympVar_of_gt_one hγ]
  exact div_pos zero_lt_one (by nlinarith)

/-- Non-vanishing `asympVar γ ≠ 0` for `1 < γ`. -/
theorem asympVar_ne_zero {γ : ℝ} (hγ : 1 < γ) : asympVar γ ≠ 0 := by
  intro h0
  have hpos := asympVar_pos hγ
  rw [h0, NNReal.coe_zero] at hpos
  exact lt_irrefl 0 hpos

/-! ### Trigonometric and Characteristic-Function Approximation Helpers -/

private lemma norm_pow_sub_pow_le {u v : ℂ} (hu : ‖u‖ ≤ 1) (hv : ‖v‖ ≤ 1) (n : ℕ) :
    ‖u ^ n - v ^ n‖ ≤ (n : ℝ) * ‖u - v‖ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show u ^ (n + 1) - v ^ (n + 1) = u * (u ^ n - v ^ n) + (u - v) * v ^ n by ring,
      Nat.cast_add, Nat.cast_one]
    calc ‖u * (u ^ n - v ^ n) + (u - v) * v ^ n‖
        ≤ ‖u * (u ^ n - v ^ n)‖ + ‖(u - v) * v ^ n‖ := norm_add_le _ _
      _ = ‖u‖ * ‖u ^ n - v ^ n‖ + ‖u - v‖ * ‖v‖ ^ n := by rw [norm_mul, norm_mul, norm_pow]
      _ ≤ 1 * ((n : ℝ) * ‖u - v‖) + ‖u - v‖ * 1 :=
        add_le_add (mul_le_mul hu ih (norm_nonneg _) zero_le_one)
          (mul_le_mul_of_nonneg_left (pow_le_one₀ (norm_nonneg v) hv) (norm_nonneg _))
      _ = ((n : ℝ) + 1) * ‖u - v‖ := by ring

private lemma trig_taylor_nonneg {t : ℝ} (ht : 0 ≤ t) :
    t - t ^ 3 / 6 ≤ Real.sin t ∧ Real.sin t ≤ t ∧
      1 - t ^ 2 / 2 ≤ Real.cos t ∧ Real.cos t ≤ 1 - t ^ 2 / 2 + t ^ 4 / 24 := by
  have hz : (0 : ℝ) ∈ Ici (0 : ℝ) := le_rfl
  have h0_mono : MonotoneOn (fun x : ℝ ↦ x - Real.sin x) (Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0) (by fun_prop) (by fun_prop) fun x _ ↦ by
      have hd : HasDerivAt (fun y : ℝ ↦ y - Real.sin y) (1 - Real.cos x) x :=
        (hasDerivAt_id x).sub (Real.hasDerivAt_sin x)
      rw [hd.deriv]; linarith [Real.cos_le_one x]
  have hsin_le : ∀ x ≥ (0 : ℝ), Real.sin x ≤ x := fun x hx ↦ by
    have := h0_mono hz hx hx; simp at this; linarith
  have h1_mono : MonotoneOn (fun x : ℝ ↦ Real.cos x - (1 - x ^ 2 / 2)) (Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0) (by fun_prop) (by fun_prop) fun x hx ↦ by
      have hd : HasDerivAt (fun y : ℝ ↦ Real.cos y - (1 - y ^ 2 / 2)) (-Real.sin x + x) x :=
        ((Real.hasDerivAt_cos x).sub
          ((hasDerivAt_const x (1 : ℝ)).sub ((hasDerivAt_pow 2 x).div_const 2))).congr_deriv
          (by ring)
      rw [hd.deriv]; linarith [hsin_le x (interior_Ici (a := (0 : ℝ)) ▸ hx).le]
  have hcos_ge : ∀ x ≥ (0 : ℝ), 1 - x ^ 2 / 2 ≤ Real.cos x := fun x hx ↦ by
    have := h1_mono hz hx hx; simp at this; linarith
  have h2_mono : MonotoneOn (fun x : ℝ ↦ Real.sin x - (x - x ^ 3 / 6)) (Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0) (by fun_prop) (by fun_prop) fun x hx ↦ by
      have hd : HasDerivAt (fun y : ℝ ↦ Real.sin y - (y - y ^ 3 / 6))
          (Real.cos x - (1 - x ^ 2 / 2)) x :=
        ((Real.hasDerivAt_sin x).sub
          ((hasDerivAt_id x).sub ((hasDerivAt_pow 3 x).div_const 6))).congr_deriv (by ring)
      rw [hd.deriv]; linarith [hcos_ge x (interior_Ici (a := (0 : ℝ)) ▸ hx).le]
  have hsin_ge : ∀ x ≥ (0 : ℝ), x - x ^ 3 / 6 ≤ Real.sin x := fun x hx ↦ by
    have := h2_mono hz hx hx; simp at this; linarith
  have h3_mono : MonotoneOn (fun x : ℝ ↦ 1 - x ^ 2 / 2 + x ^ 4 / 24 - Real.cos x) (Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0) (by fun_prop) (by fun_prop) fun x hx ↦ by
      have hd : HasDerivAt (fun y : ℝ ↦ 1 - y ^ 2 / 2 + y ^ 4 / 24 - Real.cos y)
          (Real.sin x - (x - x ^ 3 / 6)) x := by
        refine ((((hasDerivAt_const x (1 : ℝ)).sub ((hasDerivAt_pow 2 x).div_const 2)).add
          ((hasDerivAt_pow 4 x).div_const 24)).sub (Real.hasDerivAt_cos x)).congr_deriv ?_
        ring
      rw [hd.deriv]; linarith [hsin_ge x (interior_Ici (a := (0 : ℝ)) ▸ hx).le]
  have hcos_le : 1 - t ^ 2 / 2 + t ^ 4 / 24 - Real.cos t ≥ 0 := by
    have := h3_mono hz ht ht; simp at this; linarith
  exact ⟨hsin_ge t ht, hsin_le t ht, hcos_ge t ht, by linarith⟩

private lemma abs_sin_sub_le (θ : ℝ) : |Real.sin θ - θ| ≤ |θ| ^ 3 := by
  rcases le_total 0 θ with hθ | hθ
  · obtain ⟨h1, h2, _, _⟩ := trig_taylor_nonneg hθ
    rw [abs_of_nonneg hθ]
    exact abs_le.mpr ⟨by nlinarith [pow_nonneg hθ 3], by nlinarith [pow_nonneg hθ 3]⟩
  · obtain ⟨h1, h2, _, _⟩ := trig_taylor_nonneg (neg_nonneg.mpr hθ)
    rw [Real.sin_neg] at h1 h2
    rw [abs_of_nonpos hθ]
    have hpow : (-θ) ^ 3 ≥ 0 := pow_nonneg (neg_nonneg.mpr hθ) 3
    exact abs_le.mpr ⟨by linarith, by linarith⟩

private lemma abs_cos_sub_le (θ : ℝ) : |Real.cos θ - (1 - θ ^ 2 / 2)| ≤ θ ^ 4 := by
  have h := trig_taylor_nonneg (abs_nonneg θ)
  rw [Real.cos_abs, sq_abs, show |θ| ^ 4 = θ ^ 4 by
    rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, sq_abs, ← pow_mul]] at h
  exact abs_le.mpr ⟨by nlinarith [show (0 : ℝ) ≤ θ ^ 4 by positivity],
    by nlinarith [show (0 : ℝ) ≤ θ ^ 4 by positivity]⟩

private lemma norm_cexp_sub_one_add_le {z : ℂ} (hz : ‖z‖ ≤ 1) :
    ‖Complex.exp z - (1 + z)‖ ≤ ‖z‖ ^ 2 := by
  have hb := Complex.exp_bound hz (n := 2) (by decide)
  rw [Finset.sum_range_succ, Finset.sum_range_one] at hb
  simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, pow_one, Nat.factorial_one] at hb
  exact hb.trans (mul_le_of_le_one_right (sq_nonneg _) (by norm_num [Nat.factorial]))

private noncomputable def binomStepFactor (p : unitInterval) (θ : ℝ) : ℂ :=
  (Real.cos θ : ℂ) + (((2 * (p : ℝ) - 1) * Real.sin θ : ℝ) : ℂ) * Complex.I

private lemma binomStepFactor_eq_exp (p : unitInterval) (θ : ℝ) :
    binomStepFactor p θ =
      (1 - (p : ℂ)) * Complex.exp (-(θ : ℂ) * Complex.I) +
        (p : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) := by
  rw [binomStepFactor, Complex.exp_mul_I, Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg]
  push_cast
  ring

private lemma norm_binomStepFactor_le_one (p : unitInterval) (θ : ℝ) :
    ‖binomStepFactor p θ‖ ≤ 1 := by
  rw [binomStepFactor_eq_exp]
  have hp0 : (0 : ℝ) ≤ (p : ℝ) := p.2.1
  have hp1 : (p : ℝ) ≤ 1 := p.2.2
  have he1 : ‖Complex.exp (-(θ : ℂ) * Complex.I)‖ = 1 := by
    simp [← Complex.ofReal_neg]
  have he2 : ‖Complex.exp ((θ : ℂ) * Complex.I)‖ = 1 := Complex.norm_exp_ofReal_mul_I θ
  have h1p : ‖(1 : ℂ) - (p : ℂ)‖ = 1 - (p : ℝ) := by
    rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real,
      Real.norm_of_nonneg (sub_nonneg.mpr hp1)]
  have hp_norm : ‖(p : ℂ)‖ = (p : ℝ) := by
    rw [Complex.norm_real, Real.norm_of_nonneg hp0]
  calc ‖(1 - (p : ℂ)) * Complex.exp (-(θ : ℂ) * Complex.I) +
          (p : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)‖
      ≤ ‖(1 - (p : ℂ)) * Complex.exp (-(θ : ℂ) * Complex.I)‖ +
          ‖(p : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)‖ := norm_add_le _ _
    _ = (1 - (p : ℝ)) * 1 + (p : ℝ) * 1 := by rw [norm_mul, norm_mul, h1p, hp_norm, he1, he2]
    _ = 1 := by ring

private lemma charFun_map_cltNormalized_binomial {n : ℕ} (hn : 1 ≤ n) (p : unitInterval) (ξ : ℝ) :
    charFun (Bin(ℝ, n, p).map (cltNormalized n)) ξ =
      (binomStepFactor p (ξ / (2 * √(n : ℝ)))) ^ n := by
  set θ : ℝ := ξ / (2 * √(n : ℝ))
  have hnpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hsq : √(n : ℝ) ≠ 0 := Real.sqrt_ne_zero'.mpr hnpos
  rw [charFun_apply_real, integral_map (measurable_cltNormalized n).aemeasurable (by fun_prop)]
  have hfactor : ∀ k : ℝ,
      Complex.exp ((ξ : ℂ) * (cltNormalized n k : ℂ) * Complex.I) =
        Complex.exp (((ξ / √(n : ℝ) : ℝ) : ℂ) * (k : ℂ) * Complex.I) *
          Complex.exp (-(θ : ℂ) * Complex.I) ^ n := fun k ↦ by
    rw [← Complex.exp_nat_mul, ← Complex.exp_add]
    congr 1
    have hreal : ξ * cltNormalized n k = (ξ / √(n : ℝ)) * k - (n : ℝ) * θ := by
      rw [cltNormalized_apply]
      dsimp only [θ]
      have hnsq : (n : ℝ) = √(n : ℝ) * √(n : ℝ) := (Real.mul_self_sqrt hnpos.le).symm
      calc ξ * ((k - (n : ℝ) / 2) / √(n : ℝ))
          = (ξ / √(n : ℝ)) * k - ξ * ((n : ℝ) / (2 * √(n : ℝ))) := by ring
        _ = (ξ / √(n : ℝ)) * k - ξ * ((√(n : ℝ) * √(n : ℝ)) / (2 * √(n : ℝ))) := by rw [← hnsq]
        _ = (ξ / √(n : ℝ)) * k - ξ * (√(n : ℝ) / 2) := by
            congr 2; field_simp [hsq]
        _ = (ξ / √(n : ℝ)) * k - (√(n : ℝ) * √(n : ℝ)) * (ξ / (2 * √(n : ℝ))) := by
            congr 1; field_simp [hsq]
        _ = (ξ / √(n : ℝ)) * k - (n : ℝ) * (ξ / (2 * √(n : ℝ))) := by rw [← hnsq]
    rw [← Complex.ofReal_mul, hreal]
    push_cast
    ring
  simp_rw [hfactor, integral_mul_const, ← charFun_apply_real, charFun_map_cast_binomial,
    ← mul_pow]
  congr 1
  rw [binomStepFactor_eq_exp]
  have h2θ : Complex.I * ((ξ / √(n : ℝ) : ℝ) : ℂ) = 2 * (θ : ℂ) * Complex.I := by
    dsimp only [θ]; push_cast; ring
  rw [h2θ, show (1 - (p : ℂ) + (p : ℂ) * Complex.exp (2 * (θ : ℂ) * Complex.I)) *
      Complex.exp (-(θ : ℂ) * Complex.I) =
      (1 - (p : ℂ)) * Complex.exp (-(θ : ℂ) * Complex.I) +
        (p : ℂ) * (Complex.exp (2 * (θ : ℂ) * Complex.I) * Complex.exp (-(θ : ℂ) * Complex.I))
      by ring, ← Complex.exp_add]
  congr 3; ring

private noncomputable def stepCharFun (f : ℝ → ℝ) (n : ℕ) (ξ w : ℝ) : ℂ :=
  charFun (Bin(ℝ, n, clampedUpdateProb f n ((n : ℝ) / 2 + w * √(n : ℝ))).map (cltNormalized n)) ξ

private lemma continuous_coe_clampedUpdateProb {f : ℝ → ℝ} (hf : ContinuousOn f (Icc (0 : ℝ) 1))
    (n : ℕ) : Continuous (fun x : ℝ ↦ (clampedUpdateProb f n x : ℝ)) := by
  rcases eq_or_ne n 0 with rfl | hn0
  · have hconst : (fun x : ℝ ↦ (clampedUpdateProb f 0 x : ℝ)) =
        fun _ ↦ (projIcc (0 : ℝ) 1 zero_le_one (f 0) : ℝ) := by
      funext x; simp [clampedUpdateProb_def]
    rw [hconst]; exact continuous_const
  · have harg : Continuous (fun x : ℝ ↦ (projIcc (0 : ℝ) 1 zero_le_one (x / (n : ℝ)) : ℝ)) :=
      continuous_subtype_val.comp (continuous_projIcc.comp (continuous_id.div_const _))
    have hf_comp : Continuous (fun x : ℝ ↦ f (projIcc (0 : ℝ) 1 zero_le_one (x / (n : ℝ)) : ℝ)) :=
      hf.comp_continuous harg fun x ↦ (projIcc (0 : ℝ) 1 zero_le_one (x / (n : ℝ))).2
    have hfull : (fun x : ℝ ↦ (clampedUpdateProb f n x : ℝ)) =
        fun x ↦ (projIcc (0 : ℝ) 1 zero_le_one
          (f (projIcc (0 : ℝ) 1 zero_le_one (x / (n : ℝ)) : ℝ)) : ℝ) := by
      funext x; simp [clampedUpdateProb_def, hn0]
    rw [hfull]
    exact continuous_subtype_val.comp (continuous_projIcc.comp hf_comp)

private lemma continuous_stepCharFun {f : ℝ → ℝ} (hf : ContinuousOn f (Icc (0 : ℝ) 1))
    (n : ℕ) (ξ : ℝ) : Continuous (stepCharFun f n ξ) := by
  rcases eq_or_ne n 0 with rfl | hn0
  · have hconst : stepCharFun f 0 ξ = fun _ ↦ 1 := by
      funext w; simp [stepCharFun]
    rw [hconst]; exact continuous_const
  · have hn : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn0
    have hform : stepCharFun f n ξ = fun w ↦
        ((Real.cos (ξ / (2 * √(n : ℝ))) : ℂ) +
          (((2 * (clampedUpdateProb f n ((n : ℝ) / 2 + w * √(n : ℝ)) : ℝ) - 1) *
            Real.sin (ξ / (2 * √(n : ℝ))) : ℝ) : ℂ) * Complex.I) ^ n := by
      funext w
      rw [stepCharFun, charFun_map_cltNormalized_binomial hn, binomStepFactor]
    rw [hform]
    have hcp : Continuous (fun w : ℝ ↦
        (clampedUpdateProb f n ((n : ℝ) / 2 + w * √(n : ℝ)) : ℝ)) :=
      (continuous_coe_clampedUpdateProb hf n).comp
        (continuous_const.add (continuous_id.mul continuous_const))
    fun_prop

private lemma norm_stepCharFun_le_one (f : ℝ → ℝ) (n : ℕ) (ξ w : ℝ) :
    ‖stepCharFun f n ξ w‖ ≤ 1 :=
  norm_charFun_le_one ξ

private noncomputable def limitStepCharBCF (γ ξ : ℝ) : ℝ →ᵇ ℂ :=
  BoundedContinuousFunction.mkOfBound
    ⟨fun w : ℝ ↦ Complex.exp (((γ * ξ * w : ℝ) : ℂ) * Complex.I - ((ξ ^ 2 / 8 : ℝ) : ℂ)),
      by fun_prop⟩
    2 (fun w₁ w₂ ↦ by
      have hnorm : ∀ w : ℝ,
          ‖Complex.exp (((γ * ξ * w : ℝ) : ℂ) * Complex.I - ((ξ ^ 2 / 8 : ℝ) : ℂ))‖ ≤ 1 := by
        intro w
        rw [Complex.norm_exp, Complex.sub_re, Complex.mul_I_re, Complex.ofReal_im,
          Complex.ofReal_re, neg_zero, zero_sub, Real.exp_le_one_iff]
        linarith [sq_nonneg ξ]
      exact (dist_le_norm_add_norm _ _).trans
        ((add_le_add (hnorm w₁) (hnorm w₂)).trans_eq (by norm_num)))

@[simp]
private lemma limitStepCharBCF_apply (γ ξ w : ℝ) :
    limitStepCharBCF γ ξ w =
      Complex.exp (((γ * ξ * w : ℝ) : ℂ) * Complex.I - ((ξ ^ 2 / 8 : ℝ) : ℂ)) := rfl

private lemma norm_limitStepCharBCF_le_one (γ ξ w : ℝ) :
    ‖limitStepCharBCF γ ξ w‖ ≤ 1 := by
  rw [limitStepCharBCF_apply, Complex.norm_exp, Complex.sub_re, Complex.mul_I_re,
    Complex.ofReal_im, Complex.ofReal_re, neg_zero, zero_sub, Real.exp_le_one_iff]
  linarith [sq_nonneg ξ]

private lemma uniform_stepCharFun_approx {f : ℝ → ℝ} {m : ℕ} {β γ : ℝ}
    (hf : IsMajorityTypeWith f m β γ) (ξ : ℝ) {M : ℝ} (hM : 0 < M) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ w : ℝ, |w| ≤ M →
      ‖stepCharFun f n ξ w - limitStepCharBCF γ ξ w‖ ≤ ε := by
  obtain ⟨Cf, hCf_bound⟩ := hf.isBigO_half.bound
  rw [Metric.eventually_nhds_iff] at hCf_bound
  obtain ⟨δ, hδ_pos, hδ_ball⟩ := hCf_bound
  set Cf' : ℝ := max Cf 1
  have hCf'_pos : 0 < Cf' := by positivity
  have hγ_pos : 0 < γ := hf.gamma_pos
  let B₁ : ℝ := |γ * ξ| * M + ξ ^ 2 / 8 + 1
  have hB₁_pos : 0 < B₁ := by positivity
  let B₂ : ℝ := ξ ^ 4 / 16 + Cf' * M ^ 2 * |ξ| + γ * M * |ξ| ^ 3 + B₁ ^ 2
  have hB₂_nn : 0 ≤ B₂ := by positivity
  have htend_inv_sqrt : Tendsto (fun n : ℕ ↦ M / √(n : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_sqrt_natCast_atTop
  have htend_B₁ : Tendsto (fun n : ℕ ↦ B₁ / (n : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have htend_err : Tendsto (fun n : ℕ ↦ B₂ / √(n : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_sqrt_natCast_atTop
  filter_upwards [eventually_ge_atTop 1,
    htend_inv_sqrt.eventually (Iio_mem_nhds (lt_min (hδ_pos) (by norm_num : (0 : ℝ) < 1 / 2))),
    htend_B₁.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1)),
    htend_err.eventually (Iio_mem_nhds hε)] with n hn hM_sqrt hB₁_small herr_small w hw
  have hnpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
  have hsq_pos : 0 < √(n : ℝ) := Real.sqrt_pos.mpr hnpos
  have hsq_ge_one : 1 ≤ √(n : ℝ) := Real.one_le_sqrt.mpr hn1
  have hw_div_lt : |w / √(n : ℝ)| < min δ (1 / 2) := by
    rw [abs_div, abs_of_pos hsq_pos]
    exact (div_le_div_of_nonneg_right hw hsq_pos.le).trans_lt hM_sqrt
  have hx_Icc : (n : ℝ) / 2 + w * √(n : ℝ) ∈ Icc (0 : ℝ) (n : ℝ) := by
    have hw_half : |w| / √(n : ℝ) < 1 / 2 := (lt_min_iff.mp (by rwa [abs_div, abs_of_pos hsq_pos]
      at hw_div_lt)).2
    have hmul : |w| * √(n : ℝ) < (n : ℝ) / 2 := by
      have h1 := (div_lt_iff₀ hsq_pos).mp hw_half
      have h2 := mul_lt_mul_of_pos_right h1 hsq_pos
      rwa [mul_assoc, Real.mul_self_sqrt hnpos.le,
        show 1 / 2 * (n : ℝ) = (n : ℝ) / 2 by ring] at h2
    have hmul' : |w * √(n : ℝ)| < (n : ℝ) / 2 := by
      rwa [abs_mul, abs_of_pos hsq_pos]
    have hb := abs_lt.mp hmul'
    exact ⟨by linarith, by linarith⟩
  let p : unitInterval := clampedUpdateProb f n ((n : ℝ) / 2 + w * √(n : ℝ))
  have hp_eq : (p : ℝ) = f (1 / 2 + w / √(n : ℝ)) := by
    dsimp only [p]
    rw [coe_clampedUpdateProb_of_mem_Icc hf.mapsTo hn hx_Icc]
    congr 1
    have hsq_ne : √(n : ℝ) ≠ 0 := hsq_pos.ne'
    have hnsq : (n : ℝ) = √(n : ℝ) * √(n : ℝ) := (Real.mul_self_sqrt hnpos.le).symm
    calc ((n : ℝ) / 2 + w * √(n : ℝ)) / (n : ℝ)
        = (n : ℝ) / (2 * (n : ℝ)) + w * √(n : ℝ) / (√(n : ℝ) * √(n : ℝ)) := by
          rw [← hnsq]; ring
      _ = 1 / 2 + w / √(n : ℝ) := by
          congr 1
          · field_simp [hnpos.ne']
          · field_simp [hsq_ne]
  have hf_tay : |f (1 / 2 + w / √(n : ℝ)) - (1 / 2 + γ * (w / √(n : ℝ)))| ≤
      Cf' * (w / √(n : ℝ)) ^ 2 := by
    have hdist : dist (w / √(n : ℝ)) 0 < δ := by
      rw [Real.dist_0_eq_abs]; exact (lt_min_iff.mp hw_div_lt).1
    have hb := hδ_ball hdist
    simp only [Real.norm_eq_abs] at hb
    rw [abs_pow, sq_abs] at hb
    exact hb.trans (mul_le_mul_of_nonneg_right (le_max_left Cf 1) (sq_nonneg _))
  set θ : ℝ := ξ / (2 * √(n : ℝ))
  let u : ℂ := binomStepFactor p θ
  let z : ℂ := (((γ * ξ * w : ℝ) : ℂ) * Complex.I - ((ξ ^ 2 / 8 : ℝ) : ℂ)) / (n : ℂ)
  let v : ℂ := Complex.exp z
  have hv_pow : v ^ n = limitStepCharBCF γ ξ w := by
    rw [limitStepCharBCF_apply, ← Complex.exp_nat_mul]
    congr 1; dsimp only [z]
    have hnc : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    field_simp [hnc]
  have hv_norm : ‖v‖ ≤ 1 := by
    dsimp only [v, z]; rw [Complex.norm_exp]
    have hre : ((((γ * ξ * w : ℝ) : ℂ) * Complex.I - ((ξ ^ 2 / 8 : ℝ) : ℂ)) / (n : ℂ)).re =
        -(ξ ^ 2 / 8) / (n : ℝ) := by
      rw [show ((((γ * ξ * w : ℝ) : ℂ) * Complex.I - ((ξ ^ 2 / 8 : ℝ) : ℂ)) / (n : ℂ)) =
          ((-(ξ ^ 2 / 8) / (n : ℝ) : ℝ) : ℂ) + ((γ * ξ * w / (n : ℝ) : ℝ) : ℂ) * Complex.I by
        push_cast; ring,
        Complex.add_re, Complex.mul_I_re, Complex.ofReal_re, Complex.ofReal_im, neg_zero, add_zero]
    rw [hre, Real.exp_le_one_iff]
    exact div_nonpos_of_nonpos_of_nonneg (by linarith [sq_nonneg ξ]) hnpos.le
  have hz_norm : ‖z‖ ≤ B₁ / (n : ℝ) := by
    dsimp only [z]
    rw [norm_div, Complex.norm_natCast]
    refine div_le_div_of_nonneg_right ?_ hnpos.le
    calc ‖((γ * ξ * w : ℝ) : ℂ) * Complex.I - ((ξ ^ 2 / 8 : ℝ) : ℂ)‖
        ≤ ‖((γ * ξ * w : ℝ) : ℂ) * Complex.I‖ + ‖((ξ ^ 2 / 8 : ℝ) : ℂ)‖ := norm_sub_le _ _
      _ = |γ * ξ * w| + ξ ^ 2 / 8 := by
          rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_real,
            Real.norm_eq_abs, Real.norm_of_nonneg (by positivity)]
      _ ≤ |γ * ξ| * M + ξ ^ 2 / 8 + 1 := by
          rw [abs_mul]; linarith [mul_le_mul_of_nonneg_left hw (abs_nonneg (γ * ξ))]
  have hz_le_one : ‖z‖ ≤ 1 := hz_norm.trans (mem_Iio.mp hB₁_small).le
  have hexp_diff : ‖v - (1 + z)‖ ≤ B₁ ^ 2 / (n : ℝ) ^ 2 :=
    (norm_cexp_sub_one_add_le hz_le_one).trans (by
      simpa [div_pow] using pow_le_pow_left₀ (norm_nonneg z) hz_norm 2)
  have hu_sub_1z : ‖u - (1 + z)‖ ≤
      (ξ ^ 4 / 16 + Cf' * M ^ 2 * |ξ| + γ * M * |ξ| ^ 3) / ((n : ℝ) * √(n : ℝ)) := by
    have hre_eq : (1 - θ ^ 2 / 2 : ℝ) = 1 - ξ ^ 2 / (8 * (n : ℝ)) := by
      dsimp only [θ]
      rw [div_pow, mul_pow, Real.sq_sqrt hnpos.le]; ring
    have him_eq : (2 * γ * (w / √(n : ℝ))) * θ = γ * ξ * w / (n : ℝ) := by
      dsimp only [θ]
      have hnsq : (n : ℝ) = √(n : ℝ) * √(n : ℝ) := (Real.mul_self_sqrt hnpos.le).symm
      calc 2 * γ * (w / √(n : ℝ)) * (ξ / (2 * √(n : ℝ)))
          = γ * ξ * w / (√(n : ℝ) * √(n : ℝ)) := by ring
        _ = γ * ξ * w / (n : ℝ) := by rw [← hnsq]
    have hdecomp : u - (1 + z) =
        ((Real.cos θ - (1 - θ ^ 2 / 2) : ℝ) : ℂ) +
          ((((2 * (p : ℝ) - 1) * Real.sin θ - (2 * γ * (w / √(n : ℝ))) * θ : ℝ) : ℂ) *
            Complex.I) := by
      dsimp only [u, binomStepFactor, z]
      rw [hre_eq, him_eq]
      push_cast; ring
    rw [hdecomp]
    have hcos_b : |Real.cos θ - (1 - θ ^ 2 / 2)| ≤ (ξ ^ 4 / 16) / ((n : ℝ) * √(n : ℝ)) := by
      have h1 : θ ^ 4 = (ξ ^ 4 / 16) / (n : ℝ) ^ 2 := by
        dsimp only [θ]
        rw [div_pow, mul_pow, show √(n : ℝ) ^ 4 = (√(n : ℝ) ^ 2) ^ 2 by ring,
          Real.sq_sqrt hnpos.le]; ring
      calc |Real.cos θ - (1 - θ ^ 2 / 2)|
          ≤ θ ^ 4 := abs_cos_sub_le θ
        _ = (ξ ^ 4 / 16) / (n : ℝ) ^ 2 := h1
        _ ≤ (ξ ^ 4 / 16) / ((n : ℝ) * √(n : ℝ)) := by
            refine div_le_div_of_nonneg_left (by positivity) (by positivity) ?_
            rw [sq]
            refine mul_le_mul_of_nonneg_left ?_ hnpos.le
            calc √(n : ℝ) = 1 * √(n : ℝ) := (one_mul _).symm
              _ ≤ √(n : ℝ) * √(n : ℝ) := mul_le_mul_of_nonneg_right hsq_ge_one hsq_pos.le
              _ = (n : ℝ) := Real.mul_self_sqrt hnpos.le
    have hsin_b : |(2 * (p : ℝ) - 1) * Real.sin θ - (2 * γ * (w / √(n : ℝ))) * θ| ≤
        (Cf' * M ^ 2 * |ξ| + γ * M * |ξ| ^ 3) / ((n : ℝ) * √(n : ℝ)) := by
      have hsplit : (2 * (p : ℝ) - 1) * Real.sin θ - (2 * γ * (w / √(n : ℝ))) * θ =
          2 * ((p : ℝ) - (1 / 2 + γ * (w / √(n : ℝ)))) * Real.sin θ +
            (2 * γ * (w / √(n : ℝ))) * (Real.sin θ - θ) := by ring
      rw [hsplit]
      have hθ_abs : |θ| = |ξ| / (2 * √(n : ℝ)) := by
        have h2sq : 0 < 2 * √(n : ℝ) := mul_pos zero_lt_two hsq_pos
        dsimp only [θ]; rw [abs_div, abs_of_pos h2sq]
      have hsin_abs : |Real.sin θ| ≤ |ξ| / (2 * √(n : ℝ)) :=
        (Real.abs_sin_le_abs).trans_eq hθ_abs
      have hp_diff : |2 * ((p : ℝ) - (1 / 2 + γ * (w / √(n : ℝ)))) * Real.sin θ| ≤
          (Cf' * M ^ 2 * |ξ|) / ((n : ℝ) * √(n : ℝ)) := by
        rw [abs_mul, abs_mul, abs_of_pos zero_lt_two, hp_eq]
        have hw_sq : (w / √(n : ℝ)) ^ 2 ≤ M ^ 2 / (n : ℝ) := by
          rw [div_pow, Real.sq_sqrt hnpos.le]
          exact div_le_div_of_nonneg_right (sq_le_sq.mpr (by rwa [abs_of_pos hM])) hnpos.le
        calc 2 * |f (1 / 2 + w / √(n : ℝ)) - (1 / 2 + γ * (w / √(n : ℝ)))| * |Real.sin θ|
            ≤ 2 * (Cf' * (M ^ 2 / (n : ℝ))) * (|ξ| / (2 * √(n : ℝ))) :=
              mul_le_mul (mul_le_mul_of_nonneg_left (hf_tay.trans
                (mul_le_mul_of_nonneg_left hw_sq hCf'_pos.le)) zero_le_two) hsin_abs
                (abs_nonneg _) (by positivity)
          _ = (Cf' * M ^ 2 * |ξ|) / ((n : ℝ) * √(n : ℝ)) := by ring
      have hθ_diff : |(2 * γ * (w / √(n : ℝ))) * (Real.sin θ - θ)| ≤
          (γ * M * |ξ| ^ 3) / ((n : ℝ) * √(n : ℝ)) := by
        rw [abs_mul]
        have h1 : |2 * γ * (w / √(n : ℝ))| ≤ 2 * γ * M / √(n : ℝ) := by
          rw [abs_mul, abs_mul, abs_of_pos zero_lt_two, abs_of_pos hγ_pos, abs_div,
            abs_of_pos hsq_pos, ← mul_div_assoc]
          exact div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_left hw (by positivity)) hsq_pos.le
        have h2 : |Real.sin θ - θ| ≤ |ξ| ^ 3 / (8 * (n : ℝ) * √(n : ℝ)) := by
          refine (abs_sin_sub_le θ).trans_eq ?_
          rw [hθ_abs, div_pow, mul_pow]
          have hcube : √(n : ℝ) ^ 3 = (n : ℝ) * √(n : ℝ) := by
            rw [pow_succ, Real.sq_sqrt hnpos.le]
          rw [hcube]; ring
        calc |2 * γ * (w / √(n : ℝ))| * |Real.sin θ - θ|
            ≤ (2 * γ * M / √(n : ℝ)) * (|ξ| ^ 3 / (8 * (n : ℝ) * √(n : ℝ))) :=
              mul_le_mul h1 h2 (abs_nonneg _) (by positivity)
          _ = (γ * M * |ξ| ^ 3) / (4 * (n : ℝ) ^ 2) := by
              have hnsq : √(n : ℝ) * √(n : ℝ) = (n : ℝ) := Real.mul_self_sqrt hnpos.le
              calc (2 * γ * M / √(n : ℝ)) * (|ξ| ^ 3 / (8 * (n : ℝ) * √(n : ℝ)))
                  = (2 * γ * M * |ξ| ^ 3) / (8 * (n : ℝ) * (√(n : ℝ) * √(n : ℝ))) := by ring
                _ = (γ * M * |ξ| ^ 3) / (4 * (n : ℝ) ^ 2) := by rw [hnsq]; ring
          _ ≤ (γ * M * |ξ| ^ 3) / ((n : ℝ) * √(n : ℝ)) := by
              refine div_le_div_of_nonneg_left (by positivity) (by positivity) ?_
              have hsqrt_le : √(n : ℝ) ≤ (n : ℝ) := by
                calc √(n : ℝ) = 1 * √(n : ℝ) := (one_mul _).symm
                  _ ≤ √(n : ℝ) * √(n : ℝ) := mul_le_mul_of_nonneg_right hsq_ge_one hsq_pos.le
                  _ = (n : ℝ) := Real.mul_self_sqrt hnpos.le
              nlinarith
      exact (abs_add_le _ _).trans (by
        have := add_le_add hp_diff hθ_diff; linarith [show
          (Cf' * M ^ 2 * |ξ|) / ((n : ℝ) * √(n : ℝ)) +
            (γ * M * |ξ| ^ 3) / ((n : ℝ) * √(n : ℝ)) =
            (Cf' * M ^ 2 * |ξ| + γ * M * |ξ| ^ 3) / ((n : ℝ) * √(n : ℝ)) by ring])
    calc ‖((Real.cos θ - (1 - θ ^ 2 / 2) : ℝ) : ℂ) +
            ((((2 * (p : ℝ) - 1) * Real.sin θ - (2 * γ * (w / √(n : ℝ))) * θ : ℝ) : ℂ) *
              Complex.I)‖
        ≤ ‖((Real.cos θ - (1 - θ ^ 2 / 2) : ℝ) : ℂ)‖ +
            ‖(((2 * (p : ℝ) - 1) * Real.sin θ - (2 * γ * (w / √(n : ℝ))) * θ : ℝ) : ℂ) *
              Complex.I‖ := norm_add_le _ _
      _ = |Real.cos θ - (1 - θ ^ 2 / 2)| +
            |(2 * (p : ℝ) - 1) * Real.sin θ - (2 * γ * (w / √(n : ℝ))) * θ| := by
          rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_real,
            Real.norm_eq_abs, Real.norm_eq_abs]
      _ ≤ (ξ ^ 4 / 16 + Cf' * M ^ 2 * |ξ| + γ * M * |ξ| ^ 3) / ((n : ℝ) * √(n : ℝ)) := by
          have := add_le_add hcos_b hsin_b
          linarith [show (ξ ^ 4 / 16) / ((n : ℝ) * √(n : ℝ)) +
            (Cf' * M ^ 2 * |ξ| + γ * M * |ξ| ^ 3) / ((n : ℝ) * √(n : ℝ)) =
            (ξ ^ 4 / 16 + Cf' * M ^ 2 * |ξ| + γ * M * |ξ| ^ 3) / ((n : ℝ) * √(n : ℝ)) by ring]
  have hstep_eq : stepCharFun f n ξ w = u ^ n := by
    rw [stepCharFun, charFun_map_cltNormalized_binomial hn]
  rw [hstep_eq, ← hv_pow]
  have huv : ‖u - v‖ ≤ B₂ / ((n : ℝ) * √(n : ℝ)) := by
    have h1 : B₁ ^ 2 / (n : ℝ) ^ 2 ≤ B₁ ^ 2 / ((n : ℝ) * √(n : ℝ)) := by
      refine div_le_div_of_nonneg_left (by positivity) (by positivity) ?_
      have hsqrt_le : √(n : ℝ) ≤ (n : ℝ) := by
        calc √(n : ℝ) = 1 * √(n : ℝ) := (one_mul _).symm
          _ ≤ √(n : ℝ) * √(n : ℝ) := mul_le_mul_of_nonneg_right hsq_ge_one hsq_pos.le
          _ = (n : ℝ) := Real.mul_self_sqrt hnpos.le
      nlinarith
    calc ‖u - v‖ = ‖(u - (1 + z)) - (v - (1 + z))‖ := by congr 1; ring
      _ ≤ ‖u - (1 + z)‖ + ‖v - (1 + z)‖ := norm_sub_le _ _
      _ ≤ (ξ ^ 4 / 16 + Cf' * M ^ 2 * |ξ| + γ * M * |ξ| ^ 3) / ((n : ℝ) * √(n : ℝ)) +
            B₁ ^ 2 / ((n : ℝ) * √(n : ℝ)) := add_le_add hu_sub_1z (hexp_diff.trans h1)
      _ = B₂ / ((n : ℝ) * √(n : ℝ)) := by dsimp only [B₂]; ring
  calc ‖u ^ n - v ^ n‖ ≤ (n : ℝ) * ‖u - v‖ :=
        norm_pow_sub_pow_le (norm_binomStepFactor_le_one p θ) hv_norm n
    _ ≤ (n : ℝ) * (B₂ / ((n : ℝ) * √(n : ℝ))) :=
        mul_le_mul_of_nonneg_left huv hnpos.le
    _ = B₂ / √(n : ℝ) := by field_simp [hnpos.ne', hsq_pos.ne']
    _ ≤ ε := (mem_Iio.mp herr_small).le

private lemma charFun_step_consensusLaw {f : ℝ → ℝ} (hf : ContinuousOn f (Icc (0 : ℝ) 1))
    {n : ℕ} (hn : 1 ≤ n) (x₀ : ℝ) (t : ℕ) (ξ : ℝ) :
    charFun ((consensusLaw f n x₀).map (cltNormalized n ∘ coordProcess (t + 1))) ξ =
      ∫ w, stepCharFun f n ξ w
        ∂((consensusLaw f n x₀).map (cltNormalized n ∘ coordProcess t)) := by
  set Q : Measure (ℕ → ℝ) := consensusLaw f n x₀
  have hcoord := isConsensusProcess_coordProcess f n x₀
  have hm_step : Measurable (stepCharFun f n ξ) := (continuous_stepCharFun hf n ξ).measurable
  cases t with
  | zero =>
    have h1 : Q.map (cltNormalized n ∘ coordProcess 1) =
        Bin(ℝ, n, clampedUpdateProb f n x₀).map (cltNormalized n) := by
      rw [← Measure.map_map (measurable_cltNormalized n) (measurable_coordProcess 1),
        hcoord.hasLaw_eval_one.map_eq]
    have h0 : Q.map (cltNormalized n ∘ coordProcess 0) =
        Measure.dirac (cltNormalized n x₀) := by
      have hae : (cltNormalized n ∘ coordProcess 0 : (ℕ → ℝ) → ℝ) =ᵐ[Q]
          fun _ ↦ cltNormalized n x₀ := by
        filter_upwards [hcoord.eval_zero_ae] with w hw
        rw [Function.comp_apply, hw]
      rw [Measure.map_congr hae, Measure.map_const, measure_univ, one_smul]
    rw [h1, h0, integral_dirac, stepCharFun, half_add_cltNormalized_mul_sqrt hn x₀]
  | succ r =>
    set t₀ : ℕ := r + 1
    have ht₀ : 1 ≤ t₀ := by omega
    let φ : ℝ → ℂ := fun y ↦ Complex.exp ((ξ : ℂ) * (cltNormalized n y : ℂ) * Complex.I)
    have hφ_cont : Continuous φ := by fun_prop
    have hφ_int : Integrable (fun w : ℕ → ℝ ↦ φ (coordProcess (t₀ + 1) w)) Q :=
      Integrable.mono' (integrable_const (1 : ℝ))
        (hφ_cont.measurable.comp (measurable_coordProcess (t₀ + 1))).aestronglyMeasurable
        (ae_of_all _ fun w ↦ by
          dsimp only [φ]
          simpa [mul_assoc] using
            (Complex.norm_exp_ofReal_mul_I (ξ * cltNormalized n (coordProcess (t₀ + 1) w))).le)
    have hstep_int : Integrable (fun w : ℕ → ℝ ↦
        stepCharFun f n ξ (cltNormalized n (coordProcess t₀ w))) Q :=
      Integrable.mono' (integrable_const (1 : ℝ))
        (hm_step.comp ((measurable_cltNormalized n).comp
          (measurable_coordProcess t₀))).aestronglyMeasurable
        (ae_of_all _ fun _ ↦ norm_stepCharFun_le_one f n ξ _)
    let E_k (k : ℕ) : Set (ℕ → ℝ) := coordProcess t₀ ⁻¹' {(k : ℝ)}
    have hE_meas (k : ℕ) : MeasurableSet (E_k k) :=
      (measurableSet_singleton _).preimage (measurable_coordProcess t₀)
    have hdisj : Pairwise fun i j : ℕ ↦ Disjoint (E_k i) (E_k j) :=
      fun i j hij ↦ Set.disjoint_left.2 fun w h1 h2 ↦
        hij (Nat.cast_injective (h1.symm.trans h2))
    have hae_univ : (⋃ k ∈ Finset.Iic n, E_k k : Set (ℕ → ℝ)) =ᵐ[Q] Set.univ := by
      filter_upwards [hcoord.exists_nat_eq_ae ht₀] with w ⟨k, hk, hEq⟩
      simp only [E_k, mem_univ, iff_true, mem_iUnion, Finset.mem_Iic, mem_preimage,
        mem_singleton_iff]
      exact ⟨k, hk, hEq⟩
    have hlhs : charFun (Q.map (cltNormalized n ∘ coordProcess (t₀ + 1))) ξ =
        ∫ w, φ (coordProcess (t₀ + 1) w) ∂Q := by
      rw [charFun_apply_real,
        integral_map ((measurable_cltNormalized n).comp (measurable_coordProcess _)).aemeasurable
          (by fun_prop)]
      rfl
    rw [hlhs, integral_map
      ((measurable_cltNormalized n).comp (measurable_coordProcess t₀)).aemeasurable
      hm_step.aestronglyMeasurable]
    dsimp only [Function.comp_apply]
    rw [← setIntegral_univ (f := fun w ↦ φ (coordProcess (t₀ + 1) w)),
      ← setIntegral_univ (f := fun w ↦ stepCharFun f n ξ (cltNormalized n (coordProcess t₀ w))),
      ← setIntegral_congr_set hae_univ, ← setIntegral_congr_set hae_univ,
      integral_biUnion_finset _ (fun k _ ↦ hE_meas k) (fun i _ j _ hij ↦ hdisj hij)
        (fun _ _ ↦ hφ_int.integrableOn),
      integral_biUnion_finset _ (fun k _ ↦ hE_meas k) (fun i _ j _ hij ↦ hdisj hij)
        (fun _ _ ↦ hstep_int.integrableOn)]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hmap_restrict : (Q.restrict (E_k k)).map (coordProcess (t₀ + 1)) =
        Q (E_k k) • Bin(ℝ, n, clampedUpdateProb f n (k : ℝ)) := by
      ext S hS
      rw [Measure.map_apply (measurable_coordProcess (t₀ + 1)) hS,
        Measure.restrict_apply (hS.preimage (measurable_coordProcess (t₀ + 1))),
        inter_comm, hcoord.measure_eval_eq_inter_succ ht₀ k hS, smul_apply, smul_eq_mul]
    have hint_lhs : ∫ w in E_k k, φ (coordProcess (t₀ + 1) w) ∂Q =
        Q.real (E_k k) • stepCharFun f n ξ (cltNormalized n (k : ℝ)) := by
      have h1 : ∫ w in E_k k, φ (coordProcess (t₀ + 1) w) ∂Q =
          ∫ y, φ y ∂((Q.restrict (E_k k)).map (coordProcess (t₀ + 1))) :=
        (integral_map (measurable_coordProcess (t₀ + 1)).aemeasurable
          hφ_cont.aestronglyMeasurable).symm
      rw [h1, hmap_restrict, integral_smul_measure, ← measureReal_def]
      congr 1
      rw [stepCharFun, half_add_cltNormalized_mul_sqrt hn (k : ℝ), charFun_apply_real,
        integral_map (measurable_cltNormalized n).aemeasurable (by fun_prop)]
    have hint_rhs : ∫ w in E_k k, stepCharFun f n ξ (cltNormalized n (coordProcess t₀ w)) ∂Q =
        Q.real (E_k k) • stepCharFun f n ξ (cltNormalized n (k : ℝ)) := by
      have hcongr : ∀ w ∈ E_k k,
          stepCharFun f n ξ (cltNormalized n (coordProcess t₀ w)) =
            stepCharFun f n ξ (cltNormalized n (k : ℝ)) := fun w hw ↦ by
        rw [mem_preimage, mem_singleton_iff] at hw; rw [hw]
      rw [setIntegral_congr_fun (hE_meas k) hcongr, setIntegral_const]
    rw [hint_lhs, hint_rhs]

private lemma integral_limitStepCharBCF_gaussianReal {γ : ℝ} (hγ : 1 < γ) (d : ℝ) (t : ℕ)
    (ξ : ℝ) :
    ∫ w, limitStepCharBCF γ ξ w ∂gaussianReal (cltMean γ d t) (cltVar γ t) =
      charFun (gaussianReal (cltMean γ d (t + 1)) (cltVar γ (t + 1))) ξ := by
  have hsplit : ∀ w : ℝ, limitStepCharBCF γ ξ w =
      Complex.exp (((γ * ξ : ℝ) : ℂ) * (w : ℂ) * Complex.I) *
        Complex.exp (-((ξ ^ 2 / 8 : ℝ) : ℂ)) := fun w ↦ by
    rw [limitStepCharBCF_apply, sub_eq_add_neg, Complex.exp_add]
    congr 2; push_cast; ring
  simp_rw [hsplit, integral_mul_const]
  have hcf : ∫ w : ℝ, Complex.exp (((γ * ξ : ℝ) : ℂ) * (w : ℂ) * Complex.I)
        ∂gaussianReal (cltMean γ d t) (cltVar γ t) =
      charFun (gaussianReal (cltMean γ d t) (cltVar γ t)) (γ * ξ) := by
    rw [charFun_apply_real]
  rw [hcf, charFun_gaussianReal, charFun_gaussianReal, ← Complex.exp_add]
  congr 1
  have hv_eq : ((cltVar γ (t + 1) : ℝ≥0) : ℂ) = (((cltVar γ (t + 1) : ℝ) : ℂ)) := rfl
  have hv_eq0 : ((cltVar γ t : ℝ≥0) : ℂ) = (((cltVar γ t : ℝ) : ℂ)) := rfl
  rw [cltMean_succ, hv_eq, hv_eq0, coe_cltVar_succ hγ t]
  push_cast
  ring

/-! ### Lemma 1.8: Early-Round Central Limit Theorem and Uniform Upper-Tail Corollaries -/

/-- **Lemma 1.8** (early-phase Gaussian central limit theorem): for any
majority-type update function `f` with parameters `(m, β, γ)`, initial configuration
`X_0(n) = n / 2 + d √n + o(√n)`, consensus protocols `(X n, P n)`, and fixed round `t ∈ ℕ`,
`(X_t - n / 2) / √n` converges in distribution as `n → ∞` to `N(μ_t, σ_t^2)` where
`μ_t = γ^t d` (`cltMean γ d t`) and `σ_t^2 = (γ^{2t} - 1) / (4(γ^2 - 1))` (`cltVar γ t`). -/
theorem tendstoInDistribution_cltNormalized {f : ℝ → ℝ} {m : ℕ} {β γ d : ℝ}
    (hf : IsMajorityTypeWith f m β γ) {x₀ : ℕ → ℝ} (hx₀ : IsInitialConfig d x₀)
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {P : ∀ n, Measure (Ω n)}
    [∀ n, IsProbabilityMeasure (P n)] {X : ∀ n, ℕ → Ω n → ℝ}
    (hX : ∀ n, IsConsensusProcess f n (x₀ n) (X n) (P n)) (t : ℕ) :
    TendstoInDistribution (fun n ω ↦ cltNormalized n (X n t ω)) atTop
      id P (gaussianReal (cltMean γ d t) (cltVar γ t)) := by
  have hae_meas : ∀ s n, AEMeasurable (fun ω ↦ cltNormalized n (X n s ω)) (P n) :=
    fun s n ↦ (measurable_cltNormalized n).comp_aemeasurable ((hX n).aemeasurable_eval s)
  have hmap_eq_law : ∀ s n,
      (P n).map (fun ω ↦ cltNormalized n (X n s ω)) =
        (consensusLaw f n (x₀ n)).map (cltNormalized n ∘ coordProcess s) := fun s n ↦ by
    have hcomp : (fun ω ↦ cltNormalized n (X n s ω)) =
        (cltNormalized n ∘ coordProcess s) ∘ (fun ω r ↦ X n r ω) := by
      ext ω; simp [coordProcess_apply]
    rw [hcomp, ← AEMeasurable.map_map_of_aemeasurable
      ((measurable_cltNormalized n).comp (measurable_coordProcess s)).aemeasurable
      (hX n).aemeasurable_path, (isConsensusProcess_iff.mp (hX n)).map_eq]
  induction t with
  | zero =>
    refine TendstoInDistribution.of_tendsto_charFun (hae_meas 0) aemeasurable_id fun ξ ↦ ?_
    rw [Measure.map_id, cltVar_zero_of_gt_one hf.gamma_gt_one, gaussianReal_zero_var, cltMean_apply,
      pow_zero, one_mul, charFun_dirac]
    have hdirac : ∀ n, (P n).map (fun ω ↦ cltNormalized n (X n 0 ω)) =
        Measure.dirac (cltNormalized n (x₀ n)) := fun n ↦ by
      rw [hmap_eq_law 0 n]
      have hae : (cltNormalized n ∘ coordProcess 0 : (ℕ → ℝ) → ℝ) =ᵐ[consensusLaw f n (x₀ n)]
          fun _ ↦ cltNormalized n (x₀ n) := by
        filter_upwards [(isConsensusProcess_coordProcess f n (x₀ n)).eval_zero_ae] with w hw
        rw [Function.comp_apply, hw]
      rw [Measure.map_congr hae, Measure.map_const, measure_univ, one_smul]
    simp_rw [hdirac, charFun_dirac]
    have hcont : Continuous (fun u : ℝ ↦ Complex.exp ((⟪u, ξ⟫ : ℂ) * Complex.I)) := by fun_prop
    exact (hcont.continuousAt.tendsto).comp hx₀.tendsto_cltNormalized
  | succ t ih =>
    refine TendstoInDistribution.of_tendsto_charFun (hae_meas (t + 1)) aemeasurable_id fun ξ ↦ ?_
    rw [Measure.map_id]
    let ν : ℕ → Measure ℝ := fun n ↦ (P n).map (fun ω ↦ cltNormalized n (X n t ω))
    have _ : ∀ n, IsProbabilityMeasure (ν n) := fun n ↦
      ⟨by rw [Measure.map_apply_of_aemeasurable (hae_meas t n) MeasurableSet.univ, preimage_univ,
        measure_univ]⟩
    have htight : IsTightMeasureSet (Set.range ν) := by
      refine isTightMeasureSet_of_tendsto_charFun (f := charFun (gaussianReal (cltMean γ d t)
          (cltVar γ t))) ?_ fun ζ ↦ ?_
      · rw [funext charFun_gaussianReal]; fun_prop
      · simpa [ν, Measure.map_id] using ih.tendsto_charFun ζ
    have htend_bcf : Tendsto (fun n ↦ ∫ w, limitStepCharBCF γ ξ w ∂(ν n)) atTop
        (𝓝 (charFun (gaussianReal (cltMean γ d (t + 1)) (cltVar γ (t + 1))) ξ)) := by
      rw [← integral_limitStepCharBCF_gaussianReal hf.gamma_gt_one d t ξ]
      have hpm := (ProbabilityMeasure.tendsto_iff_forall_integral_rclike_tendsto ℂ).mp ih.tendsto
        (limitStepCharBCF γ ξ)
      simpa [ν, Measure.map_id] using hpm
    rw [Metric.tendsto_nhds]
    intro ε hε
    have hε2 : 0 < ε / 2 := by positivity
    have hε8 : (0 : ℝ≥0∞) < ENNReal.ofReal (ε / 8) := ENNReal.ofReal_pos.mpr (by positivity)
    have hnorm_gt := tendsto_measure_norm_gt_of_isTightMeasureSet htight
    obtain ⟨M₀, hM₀⟩ := eventually_atTop.mp (hnorm_gt.eventually (Iio_mem_nhds hε8))
    let M : ℝ := max M₀ 1
    have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right M₀ 1)
    have htail : ∀ n, (ν n).real {w : ℝ | M < |w|} ≤ ε / 8 := fun n ↦ by
      have hlt : ⨆ μ ∈ Set.range ν, μ {w : ℝ | M < ‖w‖} < ENNReal.ofReal (ε / 8) :=
        hM₀ M (le_max_left M₀ 1)
      rw [iSup_range] at hlt
      have hle : ν n {w : ℝ | M < |w|} ≤ ENNReal.ofReal (ε / 8) := by
        simpa [Real.norm_eq_abs] using
          (le_iSup (fun m ↦ ν m {w : ℝ | M < ‖w‖}) n).trans hlt.le
      rw [measureReal_def]
      exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hle).trans_eq
        (ENNReal.toReal_ofReal (by positivity))
    have hunif := uniform_stepCharFun_approx hf ξ hM_pos (ε := ε / 4) (by positivity)
    have hlim_ev := (Metric.tendsto_nhds.mp htend_bcf) (ε / 2) hε2
    filter_upwards [eventually_ge_atTop (1 : ℕ), hunif, hlim_ev] with n hn hunif_n hlim_n
    have hcf_eq : charFun ((P n).map (fun ω ↦ cltNormalized n (X n (t + 1) ω))) ξ =
        ∫ w, stepCharFun f n ξ w ∂(ν n) := by
      rw [hmap_eq_law (t + 1) n, charFun_step_consensusLaw hf.continuousOn hn (x₀ n) t ξ,
        ← hmap_eq_law t n]
    rw [hcf_eq, dist_eq_norm]
    have hm_step : Measurable (stepCharFun f n ξ) :=
      (continuous_stepCharFun hf.continuousOn n ξ).measurable
    have hint1 : Integrable (stepCharFun f n ξ) (ν n) :=
      Integrable.mono' (integrable_const (1 : ℝ)) hm_step.aestronglyMeasurable
        (ae_of_all _ (norm_stepCharFun_le_one f n ξ))
    have hint2 : Integrable (fun w ↦ limitStepCharBCF γ ξ w) (ν n) :=
      (limitStepCharBCF γ ξ).integrable (ν n)
    have hdiff_le : ‖∫ w, stepCharFun f n ξ w ∂(ν n) - ∫ w, limitStepCharBCF γ ξ w ∂(ν n)‖ ≤
        ε / 2 := by
      rw [← integral_sub hint1 hint2]
      set g_diff : ℝ → ℝ := fun w ↦ ‖stepCharFun f n ξ w - limitStepCharBCF γ ξ w‖
      have hg_int : Integrable g_diff (ν n) := (hint1.sub hint2).norm
      have hg_le_two : ∀ w, g_diff w ≤ 2 := fun w ↦
        (norm_sub_le _ _).trans (by
          linarith [norm_stepCharFun_le_one f n ξ w, norm_limitStepCharBCF_le_one γ ξ w])
      let S_in : Set ℝ := {w : ℝ | |w| ≤ M}
      have hS_in : MeasurableSet S_in := measurableSet_Iic.preimage measurable_norm
      have hcompl : S_inᶜ = {w : ℝ | M < |w|} := by ext w; simp [S_in]
      have hsplit_int : ∫ w, g_diff w ∂(ν n) =
          (∫ w in S_in, g_diff w ∂(ν n)) + ∫ w in S_inᶜ, g_diff w ∂(ν n) :=
        (integral_add_compl hS_in hg_int).symm
      have hin_le : ∫ w in S_in, g_diff w ∂(ν n) ≤ ε / 4 := by
        have hprob_le : (ν n).real S_in ≤ 1 :=
          (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ
        calc ∫ w in S_in, g_diff w ∂(ν n)
            ≤ ∫ _w in S_in, (ε / 4 : ℝ) ∂(ν n) :=
              setIntegral_mono_on hg_int.integrableOn
                (integrableOn_const (hs := measure_ne_top _ _)) hS_in fun w hw ↦ hunif_n w hw
          _ = (ν n).real S_in * (ε / 4) := by rw [setIntegral_const, smul_eq_mul]
          _ ≤ 1 * (ε / 4) := mul_le_mul_of_nonneg_right hprob_le (by positivity)
          _ = ε / 4 := one_mul _
      have hout_le : ∫ w in S_inᶜ, g_diff w ∂(ν n) ≤ ε / 4 := by
        calc ∫ w in S_inᶜ, g_diff w ∂(ν n)
            ≤ ∫ _w in S_inᶜ, (2 : ℝ) ∂(ν n) :=
              setIntegral_mono_on hg_int.integrableOn
                (integrableOn_const (hs := measure_ne_top _ _)) hS_in.compl fun w _ ↦ hg_le_two w
          _ = (ν n).real S_inᶜ * 2 := by rw [setIntegral_const, smul_eq_mul]
          _ ≤ (ε / 8) * 2 := by
              rw [hcompl]; exact mul_le_mul_of_nonneg_right (htail n) zero_le_two
          _ = ε / 4 := by ring
      exact (norm_integral_le_integral_norm _).trans (by linarith [hsplit_int])
    rw [dist_eq_norm] at hlim_n
    have htri := norm_sub_le_norm_sub_add_norm_sub
      (∫ w, stepCharFun f n ξ w ∂(ν n))
      (∫ w, limitStepCharBCF γ ξ w ∂(ν n))
      (charFun (gaussianReal (cltMean γ d (t + 1)) (cltVar γ (t + 1))) ξ)
    linarith

/-- Continuous-mapping consequence for the rescaled majority count (`(M_t - n / 2) / √n → |N|`,
Section 1.2, line 388). -/
theorem tendstoInDistribution_majorityCount_cltNormalized {f : ℝ → ℝ} {m : ℕ} {β γ d : ℝ}
    (hf : IsMajorityTypeWith f m β γ) {x₀ : ℕ → ℝ} (hx₀ : IsInitialConfig d x₀)
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {P : ∀ n, Measure (Ω n)}
    [∀ n, IsProbabilityMeasure (P n)] {X : ∀ n, ℕ → Ω n → ℝ}
    (hX : ∀ n, IsConsensusProcess f n (x₀ n) (X n) (P n)) (t : ℕ) :
    TendstoInDistribution (fun n ω ↦ cltNormalized n (majorityCount n (X n) t ω)) atTop
      (fun z : ℝ ↦ |z|) P (gaussianReal (cltMean γ d t) (cltVar γ t)) := by
  have h := (tendstoInDistribution_cltNormalized hf hx₀ hX t).continuous_comp continuous_abs
  simpa only [Function.comp_def, id_eq, ← cltNormalized_majorityCount] using h

private lemma nullSingletonClass_map_neg {Ω' : Type*} [MeasurableSpace Ω'] (P' : Measure Ω')
    (Z : Ω' → ℝ) [NullSingletonClass (P'.map Z)] (hZ : AEMeasurable Z P') :
    NullSingletonClass (P'.map (fun ω' ↦ -Z ω')) := by
  refine ⟨fun y ↦ ?_⟩
  have hcomp : (fun ω' ↦ -Z ω') = Neg.neg ∘ Z := rfl
  rw [hcomp, ← AEMeasurable.map_map_of_aemeasurable measurable_neg.aemeasurable hZ,
    Measure.map_apply measurable_neg (measurableSet_singleton y)]
  have hpre : Neg.neg ⁻¹' ({y} : Set ℝ) = {-y} := by ext z; simp
  rw [hpre]
  exact measure_singleton (-y)

/-- Atomlessness of `|Z|` under a non-degenerate Gaussian law (`v ≠ 0`). -/
theorem nullSingletonClass_map_abs_gaussianReal (μ : ℝ) {v : ℝ≥0} (hv : v ≠ 0) :
    NullSingletonClass ((gaussianReal μ v).map (fun z : ℝ ↦ |z|)) := by
  let _ := nullSingletonClass_gaussianReal (μ := μ) hv
  refine ⟨fun y ↦ ?_⟩
  rw [Measure.map_apply continuous_abs.measurable (measurableSet_singleton y)]
  refine measure_mono_null (s := (fun z : ℝ ↦ |z|) ⁻¹' {y}) (t := {y} ∪ {-y}) (fun z hz ↦ ?_)
    (measure_union_null (measure_singleton y) (measure_singleton (-y)))
  rw [mem_preimage, mem_singleton_iff] at hz
  rcases le_total 0 z with h0 | h0
  · exact Or.inl (mem_singleton_iff.mpr (by rw [abs_of_nonneg h0] at hz; exact hz))
  · exact Or.inr (mem_singleton_iff.mpr (by rw [abs_of_nonpos h0] at hz; linarith))

/-- For any mean `m : ℝ`, nonzero variance `v : ℝ≥0` (`v ≠ 0`), and `x, y : ℝ`,
`|cdf (gaussianReal m v) x - cdf (gaussianReal m v) y| ≤ (√(2 * π * v))⁻¹ * |x - y|`. -/
theorem abs_cdf_gaussianReal_sub_le (m : ℝ) {v : ℝ≥0} (hv : v ≠ 0) (x y : ℝ) :
    |cdf (gaussianReal m v) x - cdf (gaussianReal m v) y| ≤
      (√(2 * Real.pi * (v : ℝ)))⁻¹ * |x - y| := by
  have hlip : LipschitzWith
      (NNReal.mk (√(2 * Real.pi * (v : ℝ)))⁻¹ (inv_nonneg.mpr (Real.sqrt_nonneg _)))
      (cdf (gaussianReal m v)) := by
    refine lipschitzWith_of_nnNorm_deriv_le
      (fun z ↦ (TauCeti.Probability.hasDerivAt_cdf_gaussianReal m hv z).differentiableAt)
      fun z ↦ ?_
    rw [← NNReal.coe_le_coe, coe_nnNorm, NNReal.coe_mk,
      (TauCeti.Probability.hasDerivAt_cdf_gaussianReal m hv z).deriv,
      Real.norm_of_nonneg (gaussianPDFReal_nonneg m v z), gaussianPDFReal_def]
    exact mul_le_of_le_one_right (inv_nonneg.mpr (Real.sqrt_nonneg _)) <| Real.exp_le_one_iff.mpr <|
      div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg (z - m))) (by positivity)
  simpa only [Real.dist_eq, NNReal.coe_mk] using hlip.dist_le_mul x y

/-- For finite measures `P` and `P'` and functions `X : Ω → ℝ` and `Z : Ω' → ℝ`, the range of
`x ↦ |P.real {ω | X ω ≤ x} - P'.real {ω' | Z ω' ≤ x}|` is bounded above. -/
theorem bddAbove_range_abs_measureReal_le_sub {Ω Ω' : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Ω'] (P : Measure Ω) [IsFiniteMeasure P] (P' : Measure Ω')
    [IsFiniteMeasure P'] (X : Ω → ℝ) (Z : Ω' → ℝ) :
    BddAbove (Set.range fun x : ℝ ↦ |P.real {ω | X ω ≤ x} - P'.real {ω' | Z ω' ≤ x}|) :=
  ⟨P.real Set.univ + P'.real Set.univ, by
    rintro _ ⟨x, rfl⟩
    exact (abs_sub _ _).trans <| add_le_add
      ((abs_of_nonneg measureReal_nonneg).trans_le (measureReal_mono (Set.subset_univ _)))
      ((abs_of_nonneg measureReal_nonneg).trans_le (measureReal_mono (Set.subset_univ _)))⟩

/-- Along a countably generated filter `l`, convergence in distribution `X i → Z` to a random
variable whose law `P'.map Z` is atomless is equivalent to uniform sublevel-probability convergence
`sSup (Set.range fun x ↦ |(P i).real {ω | X i ω ≤ x} - P'.real {ω' | Z ω' ≤ x}|) → 0`. -/
theorem tendstoInDistribution_iff_tendsto_sSup_abs_measureReal_le_sub {ι Ω' : Type*}
    {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)] {P : (i : ι) → Measure (Ω i)}
    [∀ i, IsProbabilityMeasure (P i)] [MeasurableSpace Ω'] {P' : Measure Ω'}
    [IsProbabilityMeasure P'] {X : (i : ι) → Ω i → ℝ} {Z : Ω' → ℝ} {l : Filter ι}
    [l.IsCountablyGenerated] [NullSingletonClass (P'.map Z)]
    (hX : ∀ i, AEMeasurable (X i) (P i)) (hZ : AEMeasurable Z P') :
    TendstoInDistribution X l Z P P' ↔
      Tendsto (fun i ↦ sSup (Set.range fun x : ℝ ↦
        |(P i).real {ω | X i ω ≤ x} - P'.real {ω' | Z ω' ≤ x}|)) l (𝓝 0) := by
  let _ : IsProbabilityMeasure (P'.map Z) :=
    ⟨by rw [Measure.map_apply_of_aemeasurable hZ .univ, Set.preimage_univ, measure_univ]⟩
  have hcdf_eq : ∀ (i : ι) (x : ℝ),
      (P i).real {ω | X i ω ≤ x} = cdf ((P i).map (X i)) x := fun i x ↦ by
    simpa [Set.preimage, Set.mem_Iic] using (Measure.cdf_map (P i) (X i) (hX i) x).symm
  have hcdf_lim : ∀ x : ℝ, P'.real {ω' | Z ω' ≤ x} = cdf (P'.map Z) x := fun x ↦ by
    simpa [Set.preimage, Set.mem_Iic] using (Measure.cdf_map P' Z hZ x).symm
  simp_rw [hcdf_eq, hcdf_lim]
  rw [MeasureTheory.tendstoInDistribution_iff_tendsto_cdf hX hZ]
  refine ⟨fun h ↦ ProbabilityTheory.tendsto_sSup_abs_sub_of_monotone_tendsto
      (Eventually.of_forall fun i ↦ monotone_cdf ((P i).map (X i)))
      (Eventually.of_forall fun i x ↦ ⟨cdf_nonneg _ x, cdf_le_one _ x⟩)
      (monotone_cdf (P'.map Z)) (Measure.continuous_cdf_of_noAtoms (P'.map Z))
      (tendsto_cdf_atBot (P'.map Z)) (tendsto_cdf_atTop (P'.map Z)) h,
    fun h x ↦ tendsto_iff_norm_sub_tendsto_zero.mpr <| squeeze_zero (fun _ ↦ norm_nonneg _)
      (fun i ↦ (Real.norm_eq_abs _).trans_le <| le_csSup
        (s := Set.range fun y : ℝ ↦ |cdf ((P i).map (X i)) y - cdf (P'.map Z) y|)
        ⟨2, by
          rintro _ ⟨y, rfl⟩
          exact (abs_sub _ _).trans (by
            have h1 : |cdf ((P i).map (X i)) y| ≤ 1 := by
              rw [abs_of_nonneg (cdf_nonneg _ _)]; exact cdf_le_one _ _
            have h2 : |cdf (P'.map Z) y| ≤ 1 := by
              rw [abs_of_nonneg (cdf_nonneg _ _)]; exact cdf_le_one _ _
            linarith)⟩ ⟨x, rfl⟩) h⟩

/-- Pólya uniform upper-tail convergence: if `W i → Z` in distribution along a countably generated
filter `l` and `P'.map Z` is atomless, then
`sup_{x ∈ ℝ} |P_i(W_i ≥ x) - P'(Z ≥ x)| → 0`. -/
theorem tendsto_sSup_abs_measureReal_ge_sub_of_tendstoInDistribution {ι Ω' : Type*}
    {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)] {P : ∀ i, Measure (Ω i)}
    [∀ i, IsProbabilityMeasure (P i)] [MeasurableSpace Ω'] {P' : Measure Ω'}
    [IsProbabilityMeasure P'] {W : ∀ i, Ω i → ℝ} {Z : Ω' → ℝ} {l : Filter ι}
    [l.IsCountablyGenerated] [NullSingletonClass (P'.map Z)]
    (h : TendstoInDistribution W l Z P P') :
    Tendsto (fun i ↦ sSup (Set.range fun x : ℝ ↦
      |(P i).real {ω | x ≤ W i ω} - P'.real {ω' | x ≤ Z ω'}|)) l (𝓝 0) := by
  let _ := nullSingletonClass_map_neg P' Z h.aemeasurable_limit
  have hneg : TendstoInDistribution (fun i ω ↦ -W i ω) l (fun ω' ↦ -Z ω') P P' :=
    h.continuous_comp continuous_neg
  have hpolya := (tendstoInDistribution_iff_tendsto_sSup_abs_measureReal_le_sub
    (fun i ↦ (h.forall_aemeasurable i).neg) h.aemeasurable_limit.neg).mp hneg
  simp only [Pi.neg_apply] at hpolya
  refine hpolya.congr fun i ↦ congrArg sSup ?_
  ext r
  simp only [mem_range]
  refine ⟨fun ⟨y, hy⟩ ↦ ⟨-y, ?_⟩, fun ⟨x, hx⟩ ↦ ⟨-x, ?_⟩⟩
  · have h1 : ({ω : Ω i | -y ≤ W i ω} : Set (Ω i)) = {ω | -W i ω ≤ y} := by
      ext ω; simp [neg_le]
    have h2 : ({ω' : Ω' | -y ≤ Z ω'} : Set Ω') = {ω' | -Z ω' ≤ y} := by
      ext ω'; simp [neg_le]
    rw [h1, h2, hy]
  · have h1 : ({ω : Ω i | -W i ω ≤ -x} : Set (Ω i)) = {ω | x ≤ W i ω} := by ext ω; simp
    have h2 : ({ω' : Ω' | -Z ω' ≤ -x} : Set Ω') = {ω' | x ≤ Z ω'} := by ext ω'; simp
    rw [h1, h2, hx]

/-- Rescaled CLT mean `μ_{t_1} / C` of the auxiliary Gaussian `Z_C` (`\label{eq:t1}`, line 395). -/
noncomputable def scaledCltMean (γ d C : ℝ) : ℝ :=
  cltMean γ d ⌊Real.logb γ C⌋₊ / C

/-- Definitional unfolding of `scaledCltMean`. -/
theorem scaledCltMean_def (γ d C : ℝ) :
    scaledCltMean γ d C = cltMean γ d ⌊Real.logb γ C⌋₊ / C := by rfl

/-- Rescaled CLT variance `σ_{t_1}^2 / C^2` of the auxiliary Gaussian `Z_C` (`\label{eq:t1}`,
line 395). -/
noncomputable def scaledCltVar (γ C : ℝ) : ℝ≥0 :=
  cltVar γ ⌊Real.logb γ C⌋₊ / NNReal.mk (C ^ 2) (sq_nonneg C)

/-- Definitional unfolding of `scaledCltVar`. -/
theorem scaledCltVar_def (γ C : ℝ) :
    scaledCltVar γ C = cltVar γ ⌊Real.logb γ C⌋₊ / NNReal.mk (C ^ 2) (sq_nonneg C) := by rfl

/-- Uniform upper-tail convergence for the majority count `M_{t_1}` (`\label{eq:cltM}`,
lines 399–402): for `C ≥ γ` (so `t_1 = ⌊log_γ C⌋₊ ≥ 1` and `Z_C` is non-degenerate),
`sup_{x ∈ ℝ} |P(M_{t_1} ≥ x) - P(n / 2 + |Z_C| C √n ≥ x)| → 0` as `n → ∞`. -/
theorem tendsto_sSup_majorityCount_sub_gaussian {f : ℝ → ℝ} {m : ℕ} {β γ d C : ℝ}
    (hf : IsMajorityTypeWith f m β γ) (hC : γ ≤ C) {x₀ : ℕ → ℝ} (hx₀ : IsInitialConfig d x₀)
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {P : ∀ n, Measure (Ω n)}
    [∀ n, IsProbabilityMeasure (P n)] {X : ∀ n, ℕ → Ω n → ℝ}
    (hX : ∀ n, IsConsensusProcess f n (x₀ n) (X n) (P n)) :
    Tendsto (fun n : ℕ ↦ sSup (Set.range fun x : ℝ ↦
      |(P n).real {ω | x ≤ majorityCount n (X n) ⌊Real.logb γ C⌋₊ ω} -
        (gaussianReal (scaledCltMean γ d C) (scaledCltVar γ C)).real
          {z : ℝ | x ≤ (n : ℝ) / 2 + |z| * C * √(n : ℝ)}|)) atTop (𝓝 0) := by
  set t₁ : ℕ := ⌊Real.logb γ C⌋₊
  have hγ1 : 1 < γ := hf.gamma_gt_one
  have hC_pos : 0 < C := zero_lt_one.trans (hγ1.trans_le hC)
  have ht₁_pos : 1 ≤ t₁ := Nat.one_le_iff_ne_zero.mpr <|
    (Nat.floor_pos.mpr ((Real.le_logb_iff_rpow_le hγ1 hC_pos).mpr (by simpa using hC))).ne'
  have hv_ne : cltVar γ t₁ ≠ 0 := cltVar_ne_zero hγ1 ht₁_pos
  let _ := nullSingletonClass_map_abs_gaussianReal (cltMean γ d t₁) hv_ne
  have hconv := tendsto_sSup_abs_measureReal_ge_sub_of_tendstoInDistribution
    (tendstoInDistribution_majorityCount_cltNormalized hf hx₀ hX t₁)
  have hlaw_ZC : HasLaw (fun u : ℝ ↦ u / C)
      (gaussianReal (scaledCltMean γ d C) (scaledCltVar γ C))
      (gaussianReal (cltMean γ d t₁) (cltVar γ t₁)) :=
    gaussianReal_div_const (HasLaw.id (μ := gaussianReal (cltMean γ d t₁) (cltVar γ t₁))) C
  refine hconv.congr' ?_
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
  have hnpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hsq_pos : 0 < √(n : ℝ) := Real.sqrt_pos.mpr hnpos
  refine congrArg sSup ?_
  ext r
  simp only [mem_range]
  have hprob_eq : ∀ y : ℝ,
      (gaussianReal (cltMean γ d t₁) (cltVar γ t₁)).real {u : ℝ | y ≤ |u|} =
        (gaussianReal (scaledCltMean γ d C) (scaledCltVar γ C)).real
          {z : ℝ | (n : ℝ) / 2 + y * √(n : ℝ) ≤ (n : ℝ) / 2 + |z| * C * √(n : ℝ)} := fun y ↦ by
    have hset : ({z : ℝ | (n : ℝ) / 2 + y * √(n : ℝ) ≤ (n : ℝ) / 2 + |z| * C * √(n : ℝ)} :
        Set ℝ) = {z : ℝ | y ≤ |z| * C} := by
      ext z; simp only [mem_ofPred_eq]
      exact ⟨fun h ↦ le_of_mul_le_mul_right (by linarith) hsq_pos,
        fun h ↦ by linarith [mul_le_mul_of_nonneg_right h hsq_pos.le]⟩
    have hmeas : MeasurableSet {z : ℝ | y ≤ |z| * C} :=
      measurableSet_Ici.preimage (measurable_norm.mul_const C)
    rw [hset, ← hlaw_ZC.map_eq, map_measureReal_apply (by fun_prop) hmeas]
    congr 1; ext u
    simp only [mem_preimage, mem_ofPred_eq, abs_div, abs_of_pos hC_pos,
      div_mul_cancel₀ _ hC_pos.ne']
  have hmaj_iff : ∀ (x : ℝ) (ω : Ω n),
      cltNormalized n x ≤ cltNormalized n (majorityCount n (X n) t₁ ω) ↔
        x ≤ majorityCount n (X n) t₁ ω := fun x ω ↦ by
    simp only [cltNormalized_apply, div_le_div_iff_of_pos_right hsq_pos, sub_le_sub_iff_right]
  refine ⟨fun ⟨y, hy⟩ ↦ ⟨(n : ℝ) / 2 + y * √(n : ℝ), ?_⟩,
    fun ⟨x, hx⟩ ↦ ⟨cltNormalized n x, ?_⟩⟩
  · have hclt_y : cltNormalized n ((n : ℝ) / 2 + y * √(n : ℝ)) = y := by
      rw [cltNormalized_apply, add_sub_cancel_left, mul_div_cancel_right₀ y hsq_pos.ne']
    have hs : ({ω : Ω n | (n : ℝ) / 2 + y * √(n : ℝ) ≤ majorityCount n (X n) t₁ ω} : Set (Ω n)) =
        {ω | y ≤ cltNormalized n (majorityCount n (X n) t₁ ω)} := by
      ext ω; simp only [mem_ofPred_eq, ← hmaj_iff, hclt_y]
    rw [hs, ← hprob_eq y, hy]
  · have hs : ({ω : Ω n | cltNormalized n x ≤ cltNormalized n (majorityCount n (X n) t₁ ω)} :
        Set (Ω n)) = {ω | x ≤ majorityCount n (X n) t₁ ω} := by
      ext ω; simp only [mem_ofPred_eq, hmaj_iff]
    rw [← hx, hprob_eq (cltNormalized n x), half_add_cltNormalized_mul_sqrt hn x, hs]

/-- Along `C = γ^k` (`k → ∞`), the rescaled Gaussian `Z_{γ^k}` converges in distribution to
`N(d, 1 / (4(γ^2 - 1)))` (`asympVar γ`, Section 1.2, line 405). -/
theorem tendsto_scaledCltGaussian_along_pow {γ : ℝ} (hγ : 1 < γ) (d : ℝ) :
    TendstoInDistribution (fun _ (z : ℝ) ↦ z) atTop id
      (fun k : ℕ ↦ gaussianReal (scaledCltMean γ d (γ ^ k)) (scaledCltVar γ (γ ^ k)))
      (gaussianReal d (asympVar γ)) := by
  refine TendstoInDistribution.of_tendsto_charFun (fun _ ↦ aemeasurable_id) aemeasurable_id
    fun ξ ↦ ?_
  have hfloor : ∀ k : ℕ, ⌊Real.logb γ (γ ^ k)⌋₊ = k := fun k ↦ by
    rw [← Real.rpow_natCast, Real.logb_rpow (zero_lt_one.trans hγ) hγ.ne', Nat.floor_natCast]
  have hmean : ∀ k : ℕ, scaledCltMean γ d (γ ^ k) = d := fun k ↦ by
    rw [scaledCltMean_def, hfloor k, cltMean_apply,
      mul_div_cancel_left₀ d (pow_ne_zero k (zero_lt_one.trans hγ).ne')]
  have hvar : Tendsto (fun k : ℕ ↦ (scaledCltVar γ (γ ^ k) : ℝ)) atTop (𝓝 (asympVar γ : ℝ)) := by
    have hcongr : ∀ k : ℕ, (scaledCltVar γ (γ ^ k) : ℝ) =
        (1 - (γ ^ 2)⁻¹ ^ k) / (4 * (γ ^ 2 - 1)) := fun k ↦ by
      rw [scaledCltVar_def, hfloor k, NNReal.coe_div, coe_cltVar_of_gt_one hγ, NNReal.coe_mk]
      have hpow2 : (γ ^ k) ^ 2 = γ ^ (2 * k) := by rw [← pow_mul, mul_comm]
      have hpow_ne : γ ^ (2 * k) ≠ 0 := pow_ne_zero _ (zero_lt_one.trans hγ).ne'
      have hinv : (γ ^ 2)⁻¹ ^ k = (γ ^ (2 * k))⁻¹ := by rw [inv_pow, ← pow_mul]
      rw [hpow2, hinv]; field_simp [hpow_ne]
    simp_rw [hcongr, coe_asympVar_of_gt_one hγ]
    have hq0 : 0 ≤ (γ ^ 2)⁻¹ := by positivity
    have hq1 : (γ ^ 2)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by nlinarith)
    have hlim : Tendsto (fun k : ℕ ↦ (1 - (γ ^ 2)⁻¹ ^ k) / (4 * (γ ^ 2 - 1))) atTop
        (𝓝 ((1 - 0) / (4 * (γ ^ 2 - 1)))) :=
      ((tendsto_const_nhds (x := (1 : ℝ))).sub
        (tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq1)).div_const (4 * (γ ^ 2 - 1))
    simpa only [sub_zero] using hlim
  have hmap_id : ∀ μ : Measure ℝ, μ.map (fun z : ℝ ↦ z) = μ := fun _ ↦ Measure.map_id
  simp_rw [hmap_id, Measure.map_id, charFun_gaussianReal, hmean]
  exact ((Complex.continuous_exp.continuousAt).tendsto).comp
    (tendsto_const_nhds.sub ((continuous_ofReal.continuousAt.tendsto.comp hvar).mul
      tendsto_const_nhds |>.div_const 2))

end Papers.arxiv_2605_19131
