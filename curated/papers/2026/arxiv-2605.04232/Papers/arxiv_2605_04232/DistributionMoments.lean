module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yichen Tao, Hongfei Fu, Jiawei Chen,
   Jean-Baptiste Jeannin, "Probabilistic Floating-Point Round-Off Analysis via Concentration
   Inequalities", arXiv:2605.04232 (v1), https://arxiv.org/abs/2605.04232. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import TauCeti.Probability.Distributions.Uniform.Basic
public import TauCeti.Probability.Distributions.TruncatedNormal.Basic
public import TauCeti.Probability.Distributions.Laplace.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import TauCeti.Probability.Distributions.TruncatedNormal.Moments
import TauCeti.Probability.Distributions.Gaussian.Basic
import TauCeti.Probability.Distributions.Gaussian.Cdf
import TauCeti.Probability.ConditionalProbability
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Moments of Positive-Negative Components for Bounded-Support and Truncated Laws

This module formalizes the positive-negative decomposition `posPart` / `negPart` of real
variables and the closed-form and recursive moment formulas from the appendix on symbolic
expectation computation for the three input distribution families supported by ProbTaylor:

* **Uniform distribution** on `[a, b]` (`TauCeti.Probability.uniformMeasure a b`);
* **Truncated standard normal distribution** on `[a, b]`
  (`TauCeti.Probability.truncatedNormalMeasure 0 1 (Set.Icc a b)`);
* **Truncated double exponential (Laplace) distribution** on `[a, b]` with scale `0 < σ`
  (`truncLaplaceMeasure σ a b`).

All proofs are carried out under standard Lean axioms.

## Main declarations

* `posPart`, `negPart`: `max x 0` and `max (-x) 0` together with algebraic, sign-split,
  factor-group reduction, continuity, and measurability lemmas.
* `integral_pow_uniformMeasure`, `integral_posPart_pow_uniformMeasure`,
  `integral_negPart_pow_uniformMeasure`: uniform raw and partial moments.
* `integral_pow_zero_truncatedNormalMeasure`, `integral_pow_one_truncatedNormalMeasure`,
  `integral_pow_succ_succ_truncatedNormalMeasure`: truncated standard normal raw moment
  base cases and recursion, together with half-interval recursions and partial moments.
* `truncLaplaceMeasure`, `laplaceAuxI`, `laplaceAuxI_zero`, `laplaceAuxI_succ`,
  `integral_pow_truncLaplaceMeasure_of_neg_pos`, `integral_pow_truncLaplaceMeasure_of_nonneg`,
  `integral_pow_truncLaplaceMeasure_of_nonpos`, `integral_posPart_pow_truncLaplaceMeasure`,
  `integral_negPart_pow_truncLaplaceMeasure`: truncated Laplace moments across all sign cases.
* `cdf_laplaceMeasure_of_nonpos`, `cdf_laplaceMeasure_of_pos`,
  `laplace_cdf_appendix_formula_ne`: exact Laplace cumulative distribution formulas with scale
  denominator `σ` and concrete counterexample to the denominator `b` in the appendix display.

## Source correspondence

Formalizes Appendix A (Section "Symbolic Computation of Expectations", subsections Uniform
Distribution, Truncated Standard Normal Distribution, and Truncated Double Exponential
Distribution) and the factor-group identities in the opening of Appendix A of
`arXiv:2605.04232v1`.

## Formalization Notes

In Appendix A, subsection "Truncated Double Exponential Distribution" of `arXiv:2605.04232v1`,
the displayed formula for the untruncated Laplace cumulative distribution function $\Phi(x)$
writes $\frac{1}{2}\exp(x / b)$ for $x \le 0$ and $1 - \frac{1}{2}\exp(-x / b)$ for $x > 0$,
using the truncation upper endpoint $b$ in the denominator in place of the Laplace scale
parameter $\sigma > 0$. All truncated Laplace identities in this module use the true cumulative
distribution function `cdf (laplaceMeasure 0 σ)` (given by `cdf_laplaceMeasure_of_nonpos` and
`cdf_laplaceMeasure_of_pos`), and `laplace_cdf_appendix_formula_ne` exhibits a concrete choice
(`σ = 1`, `b = 2` on `[-2, 2]`, `x = -1`) where the displayed formula differs from
`cdf (laplaceMeasure 0 σ) x`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set Real
open scoped Interval

namespace Papers.arxiv_2605_04232

open TauCeti.Probability

/-! ### Positive and negative parts -/

/-- The positive part `x⁺ = max x 0` of a real number. -/
def posPart (x : ℝ) : ℝ := max x 0

/-- The negative part `x⁻ = max (-x) 0` of a real number. -/
def negPart (x : ℝ) : ℝ := max (-x) 0

/-- Unfolding lemma for `posPart`. -/
theorem posPart_def (x : ℝ) : posPart x = max x 0 := by rfl

/-- Unfolding lemma for `negPart`. -/
theorem negPart_def (x : ℝ) : negPart x = max (-x) 0 := by rfl

/-- The positive part is nonnegative. -/
@[simp]
theorem posPart_nonneg (x : ℝ) : 0 ≤ posPart x :=
  le_max_right x 0

/-- The negative part is nonnegative. -/
@[simp]
theorem negPart_nonneg (x : ℝ) : 0 ≤ negPart x :=
  le_max_right (-x) 0

/-- On nonnegative numbers, `posPart x = x`. -/
@[simp]
theorem posPart_of_nonneg {x : ℝ} (hx : 0 ≤ x) : posPart x = x :=
  max_eq_left hx

/-- On nonpositive numbers, `posPart x = 0`. -/
@[simp]
theorem posPart_of_nonpos {x : ℝ} (hx : x ≤ 0) : posPart x = 0 :=
  max_eq_right hx

/-- On nonnegative numbers, `negPart x = 0`. -/
@[simp]
theorem negPart_of_nonneg {x : ℝ} (hx : 0 ≤ x) : negPart x = 0 :=
  max_eq_right (neg_nonpos.mpr hx)

/-- On nonpositive numbers, `negPart x = -x`. -/
@[simp]
theorem negPart_of_nonpos {x : ℝ} (hx : x ≤ 0) : negPart x = -x :=
  max_eq_left (neg_nonneg.mpr hx)

/-- The positive part at zero vanishes. -/
theorem posPart_zero : posPart 0 = 0 :=
  posPart_of_nonneg le_rfl

/-- The negative part at zero vanishes. -/
theorem negPart_zero : negPart 0 = 0 :=
  negPart_of_nonneg le_rfl

/-- Negating the input swaps `posPart` to `negPart`. -/
@[simp]
theorem posPart_neg (x : ℝ) : posPart (-x) = negPart x := by rfl

/-- Negating the input swaps `negPart` to `posPart`. -/
@[simp]
theorem negPart_neg (x : ℝ) : negPart (-x) = posPart x := by
  rw [negPart_def, posPart_def, neg_neg]

/-- Every real number decomposes as `posPart x - negPart x`. -/
@[simp]
theorem posPart_sub_negPart (x : ℝ) : posPart x - negPart x = x := by
  rcases le_total 0 x with hx | hx
  · simp [hx]
  · simp [hx]

/-- The positive and negative parts have disjoint supports: `posPart x * negPart x = 0`. -/
@[simp]
theorem posPart_mul_negPart (x : ℝ) : posPart x * negPart x = 0 := by
  rcases le_total 0 x with hx | hx <;> simp [hx]

/-- Commuted product identity `negPart x * posPart x = 0`. -/
@[simp]
theorem negPart_mul_posPart (x : ℝ) : negPart x * posPart x = 0 := by
  rw [mul_comm, posPart_mul_negPart]

/-- The sum of the positive and negative parts equals `|x|`. -/
@[simp]
theorem posPart_add_negPart (x : ℝ) : posPart x + negPart x = |x| := by
  rcases le_total 0 x with hx | hx
  · simp [hx, abs_of_nonneg hx]
  · simp [hx, abs_of_nonpos hx]

/-- `posPart` is continuous. -/
@[fun_prop]
theorem continuous_posPart : Continuous posPart := by
  rw [show posPart = fun x => max x 0 from funext posPart_def]
  exact continuous_id.max continuous_const

/-- `negPart` is continuous. -/
@[fun_prop]
theorem continuous_negPart : Continuous negPart := by
  rw [show negPart = fun x => max (-x) 0 from funext negPart_def]
  exact continuous_neg.max continuous_const

/-- `posPart` is measurable. -/
@[fun_prop]
theorem measurable_posPart : Measurable posPart :=
  continuous_posPart.measurable

/-- `negPart` is measurable. -/
@[fun_prop]
theorem measurable_negPart : Measurable negPart :=
  continuous_negPart.measurable

/-- `|posPart x| = posPart x`. -/
@[simp]
theorem abs_posPart (x : ℝ) : |posPart x| = posPart x :=
  abs_of_nonneg (posPart_nonneg x)

/-- `|negPart x| = negPart x`. -/
@[simp]
theorem abs_negPart (x : ℝ) : |negPart x| = negPart x :=
  abs_of_nonneg (negPart_nonneg x)

/-- `posPart x ≤ |x|`. -/
theorem posPart_le_abs (x : ℝ) : posPart x ≤ |x| := by
  linarith [posPart_add_negPart x, negPart_nonneg x]

/-- `negPart x ≤ |x|`. -/
theorem negPart_le_abs (x : ℝ) : negPart x ≤ |x| := by
  linarith [posPart_add_negPart x, posPart_nonneg x]

/-- For odd exponent `k`, `x ^ k = posPart x ^ k - negPart x ^ k`. -/
theorem pow_odd_eq_posPart_sub_negPart {k : ℕ} (hk : Odd k) (x : ℝ) :
    x ^ k = posPart x ^ k - negPart x ^ k := by
  have hk0 : k ≠ 0 := by
    rintro rfl
    exact (by decide : ¬ Odd 0) hk
  rcases le_total 0 x with hx | hx
  · simp [hx, zero_pow hk0]
  · simp [hx, zero_pow hk0, hk.neg_pow]

/-- Factor simplification `x ^ n * posPart x ^ m = posPart x ^ (n + m)` when `1 ≤ m`. -/
theorem pow_mul_posPart_pow (n : ℕ) {m : ℕ} (hm : 1 ≤ m) (x : ℝ) :
    x ^ n * posPart x ^ m = posPart x ^ (n + m) := by
  have hm0 : m ≠ 0 := by omega
  rcases le_total 0 x with hx | hx
  · simp [hx, pow_add]
  · simp [hx, zero_pow hm0, zero_pow (by omega : n + m ≠ 0)]

/-- Factor simplification `x ^ n * negPart x ^ m = (-1) ^ n * negPart x ^ (n + m)` when
`1 ≤ m`. -/
theorem pow_mul_negPart_pow (n : ℕ) {m : ℕ} (hm : 1 ≤ m) (x : ℝ) :
    x ^ n * negPart x ^ m = (-1 : ℝ) ^ n * negPart x ^ (n + m) := by
  have hm0 : m ≠ 0 := by omega
  rcases le_total 0 x with hx | hx
  · simp [hx, zero_pow hm0, zero_pow (by omega : n + m ≠ 0)]
  · rw [negPart_of_nonpos hx, pow_add, ← mul_assoc, ← mul_pow]
    simp

/-- Any product of positive powers of `posPart x` and `negPart x` vanishes. -/
theorem posPart_pow_mul_negPart_pow {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) (x : ℝ) :
    posPart x ^ n * negPart x ^ m = 0 := by
  rcases le_total 0 x with hx | hx
  · simp [hx, zero_pow (by omega : m ≠ 0)]
  · simp [hx, zero_pow (by omega : n ≠ 0)]

/-- Any product of positive powers of `posPart x` and `negPart x` with `x ^ k` vanishes. -/
theorem posPart_pow_mul_negPart_pow_mul_pow {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) (k : ℕ)
    (x : ℝ) :
    posPart x ^ n * negPart x ^ m * x ^ k = 0 := by
  rw [posPart_pow_mul_negPart_pow hn hm, zero_mul]

/-! ### Uniform distribution on `[a, b]` -/

/-- Every power `x ^ k` is integrable under `uniformMeasure a b`. -/
theorem integrable_pow_uniformMeasure (a b : ℝ) (k : ℕ) :
    Integrable (fun x => x ^ k) (uniformMeasure a b) :=
  integrable_uniformMeasure
    (((continuous_pow k).integrableOn_Icc (a := a) (b := b)).mono_set Ioc_subset_Icc_self)

/-- Every power `posPart x ^ k` is integrable under `uniformMeasure a b`. -/
theorem integrable_posPart_pow_uniformMeasure (a b : ℝ) (k : ℕ) :
    Integrable (fun x => posPart x ^ k) (uniformMeasure a b) :=
  integrable_uniformMeasure
    (((continuous_posPart.pow k).integrableOn_Icc (a := a) (b := b)).mono_set
      Ioc_subset_Icc_self)

/-- Every power `negPart x ^ k` is integrable under `uniformMeasure a b`. -/
theorem integrable_negPart_pow_uniformMeasure (a b : ℝ) (k : ℕ) :
    Integrable (fun x => negPart x ^ k) (uniformMeasure a b) :=
  integrable_uniformMeasure
    (((continuous_negPart.pow k).integrableOn_Icc (a := a) (b := b)).mono_set
      Ioc_subset_Icc_self)

/-- The `k`-th raw moment of `uniformMeasure a b` for `a < b`. -/
theorem integral_pow_uniformMeasure {a b : ℝ} (hab : a < b) (k : ℕ) :
    ∫ x, x ^ k ∂uniformMeasure a b =
      (b ^ (k + 1) - a ^ (k + 1)) / ((k + 1 : ℝ) * (b - a)) := by
  have hba : b - a ≠ 0 := (sub_pos.mpr hab).ne'
  rw [integral_uniformMeasure hab.le, integral_pow, smul_eq_mul]
  field_simp

/-- The `k`-th moment of `-x` under `uniformMeasure a b` for `a < b`. -/
theorem integral_neg_pow_uniformMeasure {a b : ℝ} (hab : a < b) (k : ℕ) :
    ∫ x, (-x) ^ k ∂uniformMeasure a b =
      ((-a) ^ (k + 1) - (-b) ^ (k + 1)) / ((k + 1 : ℝ) * (b - a)) := by
  have hba : b - a ≠ 0 := (sub_pos.mpr hab).ne'
  rw [integral_uniformMeasure hab.le,
    intervalIntegral.integral_comp_neg (fun x => x ^ k),
    integral_pow, smul_eq_mul]
  field_simp

/-- When `a < 0 < b` and `1 ≤ k`, the `k`-th moment of `posPart x` under `uniformMeasure a b`
equals `b ^ (k + 1) / ((k + 1) * (b - a))`. -/
theorem integral_posPart_pow_uniformMeasure {a b : ℝ} (ha : a < 0) (hb : 0 < b) {k : ℕ}
    (hk : 1 ≤ k) :
    ∫ x, posPart x ^ k ∂uniformMeasure a b =
      b ^ (k + 1) / ((k + 1 : ℝ) * (b - a)) := by
  have hab : a < b := ha.trans hb
  have hba : b - a ≠ 0 := (sub_pos.mpr hab).ne'
  have hk0 : k ≠ 0 := by omega
  have hcont : Continuous (fun x => posPart x ^ k) := continuous_posPart.pow k
  have hsplit : ∫ x in a..b, posPart x ^ k =
      (∫ x in a..0, posPart x ^ k) + ∫ x in (0 : ℝ)..b, posPart x ^ k :=
    (intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable a 0) (hcont.intervalIntegrable 0 b)).symm
  have hleft : ∫ x in a..0, posPart x ^ k = 0 := by
    have hcongr : ∫ x in a..0, posPart x ^ k = ∫ _ in a..0, (0 : ℝ) := by
      refine intervalIntegral.integral_congr fun x hx => ?_
      rw [uIcc_of_le ha.le] at hx
      simp [hx.2, zero_pow hk0]
    rw [hcongr, intervalIntegral.integral_zero]
  have hright : ∫ x in (0 : ℝ)..b, posPart x ^ k = b ^ (k + 1) / (k + 1 : ℝ) := by
    have hcongr : ∫ x in (0 : ℝ)..b, posPart x ^ k = ∫ x in (0 : ℝ)..b, x ^ k := by
      refine intervalIntegral.integral_congr fun x hx => ?_
      rw [uIcc_of_le hb.le] at hx
      simp [hx.1]
    rw [hcongr, integral_pow, zero_pow (Nat.succ_ne_zero k), sub_zero]
  rw [integral_uniformMeasure hab.le, smul_eq_mul, hsplit, hleft, hright, zero_add]
  field_simp

/-- When `a < 0 < b` and `1 ≤ k`, the `k`-th moment of `negPart x` under `uniformMeasure a b`
equals `(-a) ^ (k + 1) / ((k + 1) * (b - a))`. -/
theorem integral_negPart_pow_uniformMeasure {a b : ℝ} (ha : a < 0) (hb : 0 < b) {k : ℕ}
    (hk : 1 ≤ k) :
    ∫ x, negPart x ^ k ∂uniformMeasure a b =
      (-a) ^ (k + 1) / ((k + 1 : ℝ) * (b - a)) := by
  have hab : a < b := ha.trans hb
  have hba : b - a ≠ 0 := (sub_pos.mpr hab).ne'
  have hk0 : k ≠ 0 := by omega
  have hcont : Continuous (fun x => negPart x ^ k) := continuous_negPart.pow k
  have hsplit : ∫ x in a..b, negPart x ^ k =
      (∫ x in a..0, negPart x ^ k) + ∫ x in (0 : ℝ)..b, negPart x ^ k :=
    (intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable a 0) (hcont.intervalIntegrable 0 b)).symm
  have hleft : ∫ x in a..0, negPart x ^ k = (-a) ^ (k + 1) / (k + 1 : ℝ) := by
    have hcongr : ∫ x in a..0, negPart x ^ k = ∫ x in a..0, (-x) ^ k := by
      refine intervalIntegral.integral_congr fun x hx => ?_
      rw [uIcc_of_le ha.le] at hx
      simp [hx.2]
    rw [hcongr, intervalIntegral.integral_comp_neg (fun x => x ^ k), neg_zero,
      integral_pow, zero_pow (Nat.succ_ne_zero k), sub_zero]
  have hright : ∫ x in (0 : ℝ)..b, negPart x ^ k = 0 := by
    have hcongr : ∫ x in (0 : ℝ)..b, negPart x ^ k = ∫ _ in (0 : ℝ)..b, (0 : ℝ) := by
      refine intervalIntegral.integral_congr fun x hx => ?_
      rw [uIcc_of_le hb.le] at hx
      simp [hx.1, zero_pow hk0]
    rw [hcongr, intervalIntegral.integral_zero]
  rw [integral_uniformMeasure hab.le, smul_eq_mul, hsplit, hleft, hright, add_zero]
  field_simp

/-- When `0 ≤ a`, the `k`-th moment of `posPart x` under `uniformMeasure a b` agrees with the
`k`-th raw moment. -/
theorem integral_posPart_pow_uniformMeasure_of_nonneg {a b : ℝ} (ha : 0 ≤ a) (k : ℕ) :
    ∫ x, posPart x ^ k ∂uniformMeasure a b = ∫ x, x ^ k ∂uniformMeasure a b := by
  refine integral_congr_ae (ae_mem_Ioc_uniformMeasure.mono fun x hx => ?_)
  dsimp only
  rw [posPart_of_nonneg (ha.trans hx.1.le)]

/-- When `0 ≤ a` and `1 ≤ k`, the `k`-th moment of `negPart x` under `uniformMeasure a b`
vanishes. -/
theorem integral_negPart_pow_uniformMeasure_of_nonneg {a b : ℝ} (ha : 0 ≤ a) {k : ℕ}
    (hk : 1 ≤ k) :
    ∫ x, negPart x ^ k ∂uniformMeasure a b = 0 := by
  have hk0 : k ≠ 0 := by omega
  have hzero : ∫ x, negPart x ^ k ∂uniformMeasure a b = ∫ _ : ℝ, (0 : ℝ) ∂uniformMeasure a b := by
    refine integral_congr_ae (ae_mem_Ioc_uniformMeasure.mono fun x hx => ?_)
    dsimp only
    rw [negPart_of_nonneg (ha.trans hx.1.le), zero_pow hk0]
  rw [hzero, integral_zero]

/-- When `b ≤ 0`, the `k`-th moment of `negPart x` under `uniformMeasure a b` agrees with the
`k`-th moment of `-x`. -/
theorem integral_negPart_pow_uniformMeasure_of_nonpos {a b : ℝ} (hb : b ≤ 0) (k : ℕ) :
    ∫ x, negPart x ^ k ∂uniformMeasure a b = ∫ x, (-x) ^ k ∂uniformMeasure a b := by
  refine integral_congr_ae (ae_mem_Ioc_uniformMeasure.mono fun x hx => ?_)
  dsimp only
  rw [negPart_of_nonpos (hx.2.trans hb)]

/-- When `b ≤ 0` and `1 ≤ k`, the `k`-th moment of `posPart x` under `uniformMeasure a b`
vanishes. -/
theorem integral_posPart_pow_uniformMeasure_of_nonpos {a b : ℝ} (hb : b ≤ 0) {k : ℕ}
    (hk : 1 ≤ k) :
    ∫ x, posPart x ^ k ∂uniformMeasure a b = 0 := by
  have hk0 : k ≠ 0 := by omega
  have hzero : ∫ x, posPart x ^ k ∂uniformMeasure a b = ∫ _ : ℝ, (0 : ℝ) ∂uniformMeasure a b := by
    refine integral_congr_ae (ae_mem_Ioc_uniformMeasure.mono fun x hx => ?_)
    dsimp only
    rw [posPart_of_nonpos (hx.2.trans hb), zero_pow hk0]
  rw [hzero, integral_zero]

/-! ### Truncated standard normal distribution on `[a, b]` -/

/-- The standard normal law truncated to `[a, b]` with `a < b` is a probability measure. -/
theorem isProbabilityMeasure_truncatedNormalMeasure_Icc {a b : ℝ} (hab : a < b) :
    IsProbabilityMeasure (truncatedNormalMeasure 0 1 (Set.Icc a b)) :=
  isProbabilityMeasure_truncatedNormalMeasure_of_lt (m := 0) (v := 1) one_ne_zero
    (EReal.coe_lt_coe_iff.2 hab) (by rw [EReal.preimage_coe_Ioo]; exact Ioo_subset_Icc_self)

private lemma abs_le_max_abs_of_mem_Icc {a b x : ℝ} (hx : x ∈ Set.Icc a b) :
    |x| ≤ max |a| |b| :=
  abs_le.mpr ⟨by linarith [hx.1, neg_abs_le a, le_max_left |a| |b|],
    by linarith [hx.2, le_abs_self b, le_max_right |a| |b|]⟩

/-- Every power `x ^ k` is integrable under `truncatedNormalMeasure 0 1 (Set.Icc a b)`. -/
theorem integrable_pow_truncatedNormalMeasure (a b : ℝ) (k : ℕ) :
    Integrable (fun x => x ^ k) (truncatedNormalMeasure 0 1 (Set.Icc a b)) := by
  rw [truncatedNormalMeasure_def]
  refine integrable_cond_of_norm_le (by fun_prop) (C := (max |a| |b|) ^ k) fun x hx => ?_
  rw [Real.norm_eq_abs, abs_pow]
  exact pow_le_pow_left₀ (abs_nonneg x) (abs_le_max_abs_of_mem_Icc hx) k

/-- Every power `posPart x ^ k` is integrable under
`truncatedNormalMeasure 0 1 (Set.Icc a b)`. -/
theorem integrable_posPart_pow_truncatedNormalMeasure (a b : ℝ) (k : ℕ) :
    Integrable (fun x => posPart x ^ k) (truncatedNormalMeasure 0 1 (Set.Icc a b)) := by
  rw [truncatedNormalMeasure_def]
  refine integrable_cond_of_norm_le (by fun_prop) (C := (max |a| |b|) ^ k) fun x hx => ?_
  rw [Real.norm_eq_abs, abs_pow, abs_posPart]
  exact pow_le_pow_left₀ (posPart_nonneg x)
    ((posPart_le_abs x).trans (abs_le_max_abs_of_mem_Icc hx)) k

/-- Every power `negPart x ^ k` is integrable under
`truncatedNormalMeasure 0 1 (Set.Icc a b)`. -/
theorem integrable_negPart_pow_truncatedNormalMeasure (a b : ℝ) (k : ℕ) :
    Integrable (fun x => negPart x ^ k) (truncatedNormalMeasure 0 1 (Set.Icc a b)) := by
  rw [truncatedNormalMeasure_def]
  refine integrable_cond_of_norm_le (by fun_prop) (C := (max |a| |b|) ^ k) fun x hx => ?_
  rw [Real.norm_eq_abs, abs_pow, abs_negPart]
  exact pow_le_pow_left₀ (negPart_nonneg x)
    ((negPart_le_abs x).trans (abs_le_max_abs_of_mem_Icc hx)) k

private lemma measureReal_gaussianReal_Icc {a b : ℝ} (hab : a ≤ b) :
    (gaussianReal 0 1).real (Set.Icc a b) =
      cdf (gaussianReal 0 1) b - cdf (gaussianReal 0 1) a := by
  simpa using measureReal_gaussianReal_eq_cdf_zero_one 0 one_ne_zero hab Ioo_subset_Icc_self
    subset_rfl

private lemma continuous_gaussianPDFReal_zero_one : Continuous (gaussianPDFReal 0 1) := by
  rw [gaussianPDFReal_def]
  fun_prop

/-- Expectation under `truncatedNormalMeasure 0 1 (Set.Icc a b)` expressed as a weighted
interval integral over `a..b`. -/
theorem integral_truncatedNormalMeasure_zero_one {a b : ℝ} (hab : a < b) (g : ℝ → ℝ) :
    ∫ x, g x ∂truncatedNormalMeasure 0 1 (Set.Icc a b) =
      (∫ x in a..b, g x * gaussianPDFReal 0 1 x) /
        (cdf (gaussianReal 0 1) b - cdf (gaussianReal 0 1) a) := by
  have hint : ∫ x in Set.Icc a b, g x ∂gaussianReal 0 1 =
      ∫ x in a..b, g x * gaussianPDFReal 0 1 x := by
    rw [← integral_indicator measurableSet_Icc,
      integral_gaussianReal_eq_integral_smul one_ne_zero]
    have hcongr : (fun x => gaussianPDFReal 0 1 x • (Set.Icc a b).indicator g x) =
        (Set.Icc a b).indicator (fun x => g x * gaussianPDFReal 0 1 x) := by
      ext x
      by_cases hx : x ∈ Set.Icc a b <;> simp [hx, mul_comm]
    rw [hcongr, integral_indicator measurableSet_Icc, setIntegral_congr_set Ioc_ae_eq_Icc.symm,
      ← intervalIntegral.integral_of_le hab.le]
  rw [truncatedNormalMeasure_def, ProbabilityTheory.cond, integral_smul_measure,
    ENNReal.toReal_inv, ← measureReal_def, measureReal_gaussianReal_Icc hab.le, hint,
    smul_eq_mul, inv_mul_eq_div]

/-- The `0`-th moment of the truncated standard normal distribution is `1`. -/
theorem integral_pow_zero_truncatedNormalMeasure {a b : ℝ} (hab : a < b) :
    ∫ x, x ^ 0 ∂truncatedNormalMeasure 0 1 (Set.Icc a b) = 1 := by
  have := isProbabilityMeasure_truncatedNormalMeasure_Icc hab
  simp

/-- The first moment of the truncated standard normal distribution on `[a, b]`. -/
theorem integral_pow_one_truncatedNormalMeasure {a b : ℝ} (hab : a < b) :
    ∫ x, x ^ 1 ∂truncatedNormalMeasure 0 1 (Set.Icc a b) =
      (gaussianPDFReal 0 1 a - gaussianPDFReal 0 1 b) /
        (cdf (gaussianReal 0 1) b - cdf (gaussianReal 0 1) a) := by
  simpa using integral_id_truncatedNormalMeasure_eq_cdf_zero_one (m := 0) (v := 1) one_ne_zero hab
    Ioo_subset_Icc_self subset_rfl

private lemma intervalIntegral_pow_succ_succ_mul_gaussianPDFReal (a b : ℝ) (k : ℕ) :
    ∫ x in a..b, x ^ (k + 2) * gaussianPDFReal 0 1 x =
      (a ^ (k + 1) * gaussianPDFReal 0 1 a - b ^ (k + 1) * gaussianPDFReal 0 1 b) +
        (k + 1 : ℝ) * ∫ x in a..b, x ^ k * gaussianPDFReal 0 1 x := by
  have hu : ∀ x ∈ [[a, b]],
      HasDerivAt (fun y => y ^ (k + 1)) (((k + 1 : ℕ) : ℝ) * x ^ k) x := fun x _ => by
    simpa [Nat.cast_add, Nat.cast_one] using hasDerivAt_pow (k + 1) x
  have hv : ∀ x ∈ [[a, b]],
      HasDerivAt (fun y => -gaussianPDFReal 0 1 y) (x * gaussianPDFReal 0 1 x) x :=
    fun x _ => by
      simpa only [Pi.neg_def, sub_zero, NNReal.coe_one, div_one, neg_neg, neg_mul] using
        (hasDerivAt_gaussianPDFReal 0 1 x).neg
  have hu' : IntervalIntegrable (fun x : ℝ => ((k + 1 : ℕ) : ℝ) * x ^ k) volume a b :=
    (Continuous.intervalIntegrable (by fun_prop) a b)
  have hv' : IntervalIntegrable (fun x : ℝ => x * gaussianPDFReal 0 1 x) volume a b :=
    ((continuous_id.mul continuous_gaussianPDFReal_zero_one).intervalIntegrable a b)
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul hu hv hu' hv'
  have hlhs : ∫ x in a..b, x ^ (k + 2) * gaussianPDFReal 0 1 x =
      ∫ x in a..b, x ^ (k + 1) * (x * gaussianPDFReal 0 1 x) := by
    refine intervalIntegral.integral_congr fun x _ => by ring
  have hrhs : ∫ x in a..b, ((k + 1 : ℕ) : ℝ) * x ^ k * (-gaussianPDFReal 0 1 x) =
      -((k + 1 : ℝ) * ∫ x in a..b, x ^ k * gaussianPDFReal 0 1 x) := by
    have hcongr : (fun x : ℝ => ((k + 1 : ℕ) : ℝ) * x ^ k * (-gaussianPDFReal 0 1 x)) =
        fun x => -(k + 1 : ℝ) * (x ^ k * gaussianPDFReal 0 1 x) := by
      ext x
      push_cast
      ring
    rw [hcongr, intervalIntegral.integral_const_mul, neg_mul]
  rw [hlhs, hibp, hrhs]
  ring

/-- The two-step moment recursion for the truncated standard normal distribution on `[a, b]`. -/
theorem integral_pow_succ_succ_truncatedNormalMeasure {a b : ℝ} (hab : a < b) (k : ℕ) :
    ∫ x, x ^ (k + 2) ∂truncatedNormalMeasure 0 1 (Set.Icc a b) =
      (a ^ (k + 1) * gaussianPDFReal 0 1 a - b ^ (k + 1) * gaussianPDFReal 0 1 b) /
          (cdf (gaussianReal 0 1) b - cdf (gaussianReal 0 1) a) +
        (k + 1 : ℝ) * ∫ x, x ^ k ∂truncatedNormalMeasure 0 1 (Set.Icc a b) := by
  rw [integral_truncatedNormalMeasure_zero_one hab,
    integral_truncatedNormalMeasure_zero_one hab,
    intervalIntegral_pow_succ_succ_mul_gaussianPDFReal a b k, add_div, mul_div_assoc]

private lemma intervalIntegral_gaussianPDFReal_zero_one (a b : ℝ) :
    ∫ x in a..b, gaussianPDFReal 0 1 x =
      cdf (gaussianReal 0 1) b - cdf (gaussianReal 0 1) a := by
  refine intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x _ => hasDerivAt_cdf_gaussianReal 0 one_ne_zero x) ?_
  exact continuous_gaussianPDFReal_zero_one.intervalIntegrable a b

private lemma intervalIntegral_id_mul_gaussianPDFReal_zero_one (a b : ℝ) :
    ∫ x in a..b, x * gaussianPDFReal 0 1 x =
      gaussianPDFReal 0 1 a - gaussianPDFReal 0 1 b := by
  have hd : ∀ x ∈ [[a, b]],
      HasDerivAt (fun y => -gaussianPDFReal 0 1 y) (x * gaussianPDFReal 0 1 x) x :=
    fun x _ => by
      simpa only [Pi.neg_def, sub_zero, NNReal.coe_one, div_one, neg_neg, neg_mul] using
        (hasDerivAt_gaussianPDFReal 0 1 x).neg
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((continuous_id.mul continuous_gaussianPDFReal_zero_one).intervalIntegrable a b)]
  ring

/-- Base case `k = 0` for the upper half-interval integral `∫ x in Set.Icc 0 b, x ^ 0 * φ x`. -/
theorem setIntegral_pow_zero_mul_gaussianPDFReal_Icc_zero_right {b : ℝ} (hb : 0 ≤ b) :
    ∫ x in Set.Icc 0 b, x ^ 0 * gaussianPDFReal 0 1 x =
      cdf (gaussianReal 0 1) b - cdf (gaussianReal 0 1) 0 := by
  simp_rw [pow_zero, one_mul]
  rw [setIntegral_congr_set Ioc_ae_eq_Icc.symm, ← intervalIntegral.integral_of_le hb,
    intervalIntegral_gaussianPDFReal_zero_one]

/-- Base case `k = 1` for the upper half-interval integral `∫ x in Set.Icc 0 b, x ^ 1 * φ x`. -/
theorem setIntegral_pow_one_mul_gaussianPDFReal_Icc_zero_right {b : ℝ} (hb : 0 ≤ b) :
    ∫ x in Set.Icc 0 b, x ^ 1 * gaussianPDFReal 0 1 x =
      gaussianPDFReal 0 1 0 - gaussianPDFReal 0 1 b := by
  simp_rw [pow_one]
  rw [setIntegral_congr_set Ioc_ae_eq_Icc.symm, ← intervalIntegral.integral_of_le hb,
    intervalIntegral_id_mul_gaussianPDFReal_zero_one]

/-- Recursion for the upper half-interval integral `∫ x in Set.Icc 0 b, x ^ (k + 2) * φ x`. -/
theorem setIntegral_pow_succ_succ_mul_gaussianPDFReal_Icc_zero_right {b : ℝ} (hb : 0 ≤ b)
    (k : ℕ) :
    ∫ x in Set.Icc 0 b, x ^ (k + 2) * gaussianPDFReal 0 1 x =
      -(b ^ (k + 1) * gaussianPDFReal 0 1 b) +
        (k + 1 : ℝ) * ∫ x in Set.Icc 0 b, x ^ k * gaussianPDFReal 0 1 x := by
  rw [setIntegral_congr_set Ioc_ae_eq_Icc.symm, ← intervalIntegral.integral_of_le hb,
    setIntegral_congr_set Ioc_ae_eq_Icc.symm, ← intervalIntegral.integral_of_le hb,
    intervalIntegral_pow_succ_succ_mul_gaussianPDFReal 0 b k, zero_pow (Nat.succ_ne_zero k),
    zero_mul, zero_sub]

private lemma setIntegral_neg_pow_mul_gaussianPDFReal_Icc_left_zero {a : ℝ} (ha : a ≤ 0)
    (k : ℕ) :
    ∫ x in Set.Icc a 0, (-x) ^ k * gaussianPDFReal 0 1 x =
      ∫ u in Set.Icc 0 (-a), u ^ k * gaussianPDFReal 0 1 u := by
  have ha0 : 0 ≤ -a := neg_nonneg.mpr ha
  rw [setIntegral_congr_set Ioc_ae_eq_Icc.symm, ← intervalIntegral.integral_of_le ha,
    setIntegral_congr_set Ioc_ae_eq_Icc.symm, ← intervalIntegral.integral_of_le ha0]
  have heven : ∫ x in a..0, (-x) ^ k * gaussianPDFReal 0 1 x =
      ∫ x in a..0, (-x) ^ k * gaussianPDFReal 0 1 (-x) := by
    refine intervalIntegral.integral_congr fun x _ => ?_
    rw [gaussianPDFReal_zero_neg]
  rw [heven, intervalIntegral.integral_comp_neg (fun u => u ^ k * gaussianPDFReal 0 1 u),
    neg_zero]

/-- Base case `k = 0` for the lower half-interval integral
`∫ x in Set.Icc a 0, (-x) ^ 0 * φ x`. -/
theorem setIntegral_neg_pow_zero_mul_gaussianPDFReal_Icc_left_zero {a : ℝ} (ha : a ≤ 0) :
    ∫ x in Set.Icc a 0, (-x) ^ 0 * gaussianPDFReal 0 1 x =
      cdf (gaussianReal 0 1) 0 - cdf (gaussianReal 0 1) a := by
  rw [setIntegral_neg_pow_mul_gaussianPDFReal_Icc_left_zero ha 0,
    setIntegral_pow_zero_mul_gaussianPDFReal_Icc_zero_right (neg_nonneg.mpr ha),
    cdf_gaussianReal_zero_one_neg, cdf_gaussianReal_self 0 one_ne_zero]
  ring

/-- Base case `k = 1` for the lower half-interval integral
`∫ x in Set.Icc a 0, (-x) ^ 1 * φ x`. -/
theorem setIntegral_neg_pow_one_mul_gaussianPDFReal_Icc_left_zero {a : ℝ} (ha : a ≤ 0) :
    ∫ x in Set.Icc a 0, (-x) ^ 1 * gaussianPDFReal 0 1 x =
      gaussianPDFReal 0 1 0 - gaussianPDFReal 0 1 a := by
  rw [setIntegral_neg_pow_mul_gaussianPDFReal_Icc_left_zero ha 1,
    setIntegral_pow_one_mul_gaussianPDFReal_Icc_zero_right (neg_nonneg.mpr ha),
    gaussianPDFReal_zero_neg]

/-- Recursion for the lower half-interval integral
`∫ x in Set.Icc a 0, (-x) ^ (k + 2) * φ x`. -/
theorem setIntegral_neg_pow_succ_succ_mul_gaussianPDFReal_Icc_left_zero {a : ℝ} (ha : a ≤ 0)
    (k : ℕ) :
    ∫ x in Set.Icc a 0, (-x) ^ (k + 2) * gaussianPDFReal 0 1 x =
      (-1 : ℝ) ^ (k + 2) * a ^ (k + 1) * gaussianPDFReal 0 1 a +
        (k + 1 : ℝ) * ∫ x in Set.Icc a 0, (-x) ^ k * gaussianPDFReal 0 1 x := by
  rw [setIntegral_neg_pow_mul_gaussianPDFReal_Icc_left_zero ha (k + 2),
    setIntegral_neg_pow_mul_gaussianPDFReal_Icc_left_zero ha k,
    setIntegral_pow_succ_succ_mul_gaussianPDFReal_Icc_zero_right (neg_nonneg.mpr ha) k,
    gaussianPDFReal_zero_neg]
  have hsign : -((-a) ^ (k + 1)) = (-1 : ℝ) ^ (k + 2) * a ^ (k + 1) := by
    rw [neg_eq_neg_one_mul a, mul_pow, pow_add]
    ring
  rw [← neg_mul, hsign]

/-- Connection between `posPart` moments (`1 ≤ k`) and upper half-interval Gaussian density
integrals when `a < 0 < b`. -/
theorem integral_posPart_pow_truncatedNormalMeasure_eq_setIntegral {a b : ℝ} (ha : a < 0)
    (hb : 0 < b) {k : ℕ} (hk : 1 ≤ k) :
    ∫ x, posPart x ^ k ∂truncatedNormalMeasure 0 1 (Set.Icc a b) =
      (∫ x in Set.Icc 0 b, x ^ k * gaussianPDFReal 0 1 x) /
        (cdf (gaussianReal 0 1) b - cdf (gaussianReal 0 1) a) := by
  have hab : a < b := ha.trans hb
  have hk0 : k ≠ 0 := by omega
  have hcont : Continuous (fun x => posPart x ^ k * gaussianPDFReal 0 1 x) :=
    (continuous_posPart.pow k).mul continuous_gaussianPDFReal_zero_one
  have hsplit : ∫ x in a..b, posPart x ^ k * gaussianPDFReal 0 1 x =
      (∫ x in a..0, posPart x ^ k * gaussianPDFReal 0 1 x) +
        ∫ x in (0 : ℝ)..b, posPart x ^ k * gaussianPDFReal 0 1 x :=
    (intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable a 0) (hcont.intervalIntegrable 0 b)).symm
  have hleft : ∫ x in a..0, posPart x ^ k * gaussianPDFReal 0 1 x = 0 := by
    have hcongr : ∫ x in a..0, posPart x ^ k * gaussianPDFReal 0 1 x =
        ∫ _ in a..0, (0 : ℝ) := by
      refine intervalIntegral.integral_congr fun x hx => ?_
      rw [uIcc_of_le ha.le] at hx
      simp [hx.2, zero_pow hk0]
    rw [hcongr, intervalIntegral.integral_zero]
  have hright : ∫ x in (0 : ℝ)..b, posPart x ^ k * gaussianPDFReal 0 1 x =
      ∫ x in Set.Icc 0 b, x ^ k * gaussianPDFReal 0 1 x := by
    have hcongr : ∫ x in (0 : ℝ)..b, posPart x ^ k * gaussianPDFReal 0 1 x =
        ∫ x in (0 : ℝ)..b, x ^ k * gaussianPDFReal 0 1 x := by
      refine intervalIntegral.integral_congr fun x hx => ?_
      rw [uIcc_of_le hb.le] at hx
      simp [hx.1]
    rw [hcongr, intervalIntegral.integral_of_le hb.le, setIntegral_congr_set Ioc_ae_eq_Icc]
  rw [integral_truncatedNormalMeasure_zero_one hab, hsplit, hleft, hright, zero_add]

/-- Connection between `negPart` moments (`1 ≤ k`) and lower half-interval Gaussian density
integrals when `a < 0 < b`. -/
theorem integral_negPart_pow_truncatedNormalMeasure_eq_setIntegral {a b : ℝ} (ha : a < 0)
    (hb : 0 < b) {k : ℕ} (hk : 1 ≤ k) :
    ∫ x, negPart x ^ k ∂truncatedNormalMeasure 0 1 (Set.Icc a b) =
      (∫ x in Set.Icc a 0, (-x) ^ k * gaussianPDFReal 0 1 x) /
        (cdf (gaussianReal 0 1) b - cdf (gaussianReal 0 1) a) := by
  have hab : a < b := ha.trans hb
  have hk0 : k ≠ 0 := by omega
  have hcont : Continuous (fun x => negPart x ^ k * gaussianPDFReal 0 1 x) :=
    (continuous_negPart.pow k).mul continuous_gaussianPDFReal_zero_one
  have hsplit : ∫ x in a..b, negPart x ^ k * gaussianPDFReal 0 1 x =
      (∫ x in a..0, negPart x ^ k * gaussianPDFReal 0 1 x) +
        ∫ x in (0 : ℝ)..b, negPart x ^ k * gaussianPDFReal 0 1 x :=
    (intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable a 0) (hcont.intervalIntegrable 0 b)).symm
  have hleft : ∫ x in a..0, negPart x ^ k * gaussianPDFReal 0 1 x =
      ∫ x in Set.Icc a 0, (-x) ^ k * gaussianPDFReal 0 1 x := by
    have hcongr : ∫ x in a..0, negPart x ^ k * gaussianPDFReal 0 1 x =
        ∫ x in a..0, (-x) ^ k * gaussianPDFReal 0 1 x := by
      refine intervalIntegral.integral_congr fun x hx => ?_
      rw [uIcc_of_le ha.le] at hx
      simp [hx.2]
    rw [hcongr, intervalIntegral.integral_of_le ha.le, setIntegral_congr_set Ioc_ae_eq_Icc]
  have hright : ∫ x in (0 : ℝ)..b, negPart x ^ k * gaussianPDFReal 0 1 x = 0 := by
    have hcongr : ∫ x in (0 : ℝ)..b, negPart x ^ k * gaussianPDFReal 0 1 x =
        ∫ _ in (0 : ℝ)..b, (0 : ℝ) := by
      refine intervalIntegral.integral_congr fun x hx => ?_
      rw [uIcc_of_le hb.le] at hx
      simp [hx.1, zero_pow hk0]
    rw [hcongr, intervalIntegral.integral_zero]
  rw [integral_truncatedNormalMeasure_zero_one hab, hsplit, hleft, hright, add_zero]

/-- Base case `k = 1` for the `posPart` moment under `truncatedNormalMeasure 0 1 (Set.Icc a b)`
when `a < 0 < b`. -/
theorem integral_posPart_pow_one_truncatedNormalMeasure {a b : ℝ} (ha : a < 0) (hb : 0 < b) :
    ∫ x, posPart x ^ 1 ∂truncatedNormalMeasure 0 1 (Set.Icc a b) =
      (gaussianPDFReal 0 1 0 - gaussianPDFReal 0 1 b) /
        (cdf (gaussianReal 0 1) b - cdf (gaussianReal 0 1) a) := by
  rw [integral_posPart_pow_truncatedNormalMeasure_eq_setIntegral ha hb le_rfl,
    setIntegral_pow_one_mul_gaussianPDFReal_Icc_zero_right hb.le]

/-- Base case `k = 2` for the `posPart` moment under `truncatedNormalMeasure 0 1 (Set.Icc a b)`
when `a < 0 < b`. -/
theorem integral_posPart_pow_two_truncatedNormalMeasure {a b : ℝ} (ha : a < 0) (hb : 0 < b) :
    ∫ x, posPart x ^ 2 ∂truncatedNormalMeasure 0 1 (Set.Icc a b) =
      (-b * gaussianPDFReal 0 1 b + (cdf (gaussianReal 0 1) b - cdf (gaussianReal 0 1) 0)) /
        (cdf (gaussianReal 0 1) b - cdf (gaussianReal 0 1) a) := by
  rw [integral_posPart_pow_truncatedNormalMeasure_eq_setIntegral ha hb (by omega),
    setIntegral_pow_succ_succ_mul_gaussianPDFReal_Icc_zero_right hb.le 0,
    setIntegral_pow_zero_mul_gaussianPDFReal_Icc_zero_right hb.le]
  norm_num [neg_mul]

/-- Two-step recursion for the `posPart` moments (`1 ≤ k`) under
`truncatedNormalMeasure 0 1 (Set.Icc a b)` when `a < 0 < b`. -/
theorem integral_posPart_pow_succ_succ_truncatedNormalMeasure {a b : ℝ} (ha : a < 0) (hb : 0 < b)
    {k : ℕ} (hk : 1 ≤ k) :
    ∫ x, posPart x ^ (k + 2) ∂truncatedNormalMeasure 0 1 (Set.Icc a b) =
      (-(b ^ (k + 1) * gaussianPDFReal 0 1 b)) /
          (cdf (gaussianReal 0 1) b - cdf (gaussianReal 0 1) a) +
        (k + 1 : ℝ) * ∫ x, posPart x ^ k ∂truncatedNormalMeasure 0 1 (Set.Icc a b) := by
  rw [integral_posPart_pow_truncatedNormalMeasure_eq_setIntegral ha hb (by omega),
    integral_posPart_pow_truncatedNormalMeasure_eq_setIntegral ha hb hk,
    setIntegral_pow_succ_succ_mul_gaussianPDFReal_Icc_zero_right hb.le k, add_div, mul_div_assoc]

/-- Base case `k = 1` for the `negPart` moment under `truncatedNormalMeasure 0 1 (Set.Icc a b)`
when `a < 0 < b`. -/
theorem integral_negPart_pow_one_truncatedNormalMeasure {a b : ℝ} (ha : a < 0) (hb : 0 < b) :
    ∫ x, negPart x ^ 1 ∂truncatedNormalMeasure 0 1 (Set.Icc a b) =
      (gaussianPDFReal 0 1 0 - gaussianPDFReal 0 1 a) /
        (cdf (gaussianReal 0 1) b - cdf (gaussianReal 0 1) a) := by
  rw [integral_negPart_pow_truncatedNormalMeasure_eq_setIntegral ha hb le_rfl,
    setIntegral_neg_pow_one_mul_gaussianPDFReal_Icc_left_zero ha.le]

/-- Base case `k = 2` for the `negPart` moment under `truncatedNormalMeasure 0 1 (Set.Icc a b)`
when `a < 0 < b`. -/
theorem integral_negPart_pow_two_truncatedNormalMeasure {a b : ℝ} (ha : a < 0) (hb : 0 < b) :
    ∫ x, negPart x ^ 2 ∂truncatedNormalMeasure 0 1 (Set.Icc a b) =
      (a * gaussianPDFReal 0 1 a + (cdf (gaussianReal 0 1) 0 - cdf (gaussianReal 0 1) a)) /
        (cdf (gaussianReal 0 1) b - cdf (gaussianReal 0 1) a) := by
  rw [integral_negPart_pow_truncatedNormalMeasure_eq_setIntegral ha hb (by omega),
    setIntegral_neg_pow_succ_succ_mul_gaussianPDFReal_Icc_left_zero ha.le 0,
    setIntegral_neg_pow_zero_mul_gaussianPDFReal_Icc_left_zero ha.le]
  norm_num

/-- Two-step recursion for the `negPart` moments (`1 ≤ k`) under
`truncatedNormalMeasure 0 1 (Set.Icc a b)` when `a < 0 < b`. -/
theorem integral_negPart_pow_succ_succ_truncatedNormalMeasure {a b : ℝ} (ha : a < 0) (hb : 0 < b)
    {k : ℕ} (hk : 1 ≤ k) :
    ∫ x, negPart x ^ (k + 2) ∂truncatedNormalMeasure 0 1 (Set.Icc a b) =
      ((-1 : ℝ) ^ (k + 2) * a ^ (k + 1) * gaussianPDFReal 0 1 a) /
          (cdf (gaussianReal 0 1) b - cdf (gaussianReal 0 1) a) +
        (k + 1 : ℝ) * ∫ x, negPart x ^ k ∂truncatedNormalMeasure 0 1 (Set.Icc a b) := by
  rw [integral_negPart_pow_truncatedNormalMeasure_eq_setIntegral ha hb (by omega),
    integral_negPart_pow_truncatedNormalMeasure_eq_setIntegral ha hb hk,
    setIntegral_neg_pow_succ_succ_mul_gaussianPDFReal_Icc_left_zero ha.le k, add_div,
    mul_div_assoc (k + 1 : ℝ)]

/-- When `0 ≤ a`, the `k`-th moment of `posPart x` under
`truncatedNormalMeasure 0 1 (Set.Icc a b)` equals the `k`-th raw moment. -/
theorem integral_posPart_pow_truncatedNormalMeasure_of_nonneg {a b : ℝ} (ha : 0 ≤ a)
    (k : ℕ) :
    ∫ x, posPart x ^ k ∂truncatedNormalMeasure 0 1 (Set.Icc a b) =
      ∫ x, x ^ k ∂truncatedNormalMeasure 0 1 (Set.Icc a b) := by
  rw [truncatedNormalMeasure_def]
  refine integral_congr_ae
    ((ae_cond_mem measurableSet_Icc).mono fun x (hx : x ∈ Set.Icc a b) => ?_)
  dsimp only
  rw [posPart_of_nonneg (ha.trans hx.1)]

/-- When `0 ≤ a` and `1 ≤ k`, the `k`-th moment of `negPart x` under
`truncatedNormalMeasure 0 1 (Set.Icc a b)` vanishes. -/
theorem integral_negPart_pow_truncatedNormalMeasure_of_nonneg {a b : ℝ} (ha : 0 ≤ a) {k : ℕ}
    (hk : 1 ≤ k) :
    ∫ x, negPart x ^ k ∂truncatedNormalMeasure 0 1 (Set.Icc a b) = 0 := by
  have hk0 : k ≠ 0 := by omega
  have hzero : ∫ x, negPart x ^ k ∂truncatedNormalMeasure 0 1 (Set.Icc a b) =
      ∫ _ : ℝ, (0 : ℝ) ∂truncatedNormalMeasure 0 1 (Set.Icc a b) := by
    rw [truncatedNormalMeasure_def]
    refine integral_congr_ae
      ((ae_cond_mem measurableSet_Icc).mono fun x (hx : x ∈ Set.Icc a b) => ?_)
    dsimp only
    rw [negPart_of_nonneg (ha.trans hx.1), zero_pow hk0]
  rw [hzero, integral_zero]

/-- When `b ≤ 0`, the `k`-th moment of `negPart x` under
`truncatedNormalMeasure 0 1 (Set.Icc a b)` equals `(-1) ^ k` times the `k`-th raw moment. -/
theorem integral_negPart_pow_truncatedNormalMeasure_of_nonpos {a b : ℝ} (hb : b ≤ 0) (k : ℕ) :
    ∫ x, negPart x ^ k ∂truncatedNormalMeasure 0 1 (Set.Icc a b) =
      (-1 : ℝ) ^ k * ∫ x, x ^ k ∂truncatedNormalMeasure 0 1 (Set.Icc a b) := by
  rw [← integral_const_mul, truncatedNormalMeasure_def]
  refine integral_congr_ae
    ((ae_cond_mem measurableSet_Icc).mono fun x (hx : x ∈ Set.Icc a b) => ?_)
  dsimp only
  rw [negPart_of_nonpos (hx.2.trans hb), neg_eq_neg_one_mul x, mul_pow]

/-- When `b ≤ 0` and `1 ≤ k`, the `k`-th moment of `posPart x` under
`truncatedNormalMeasure 0 1 (Set.Icc a b)` vanishes. -/
theorem integral_posPart_pow_truncatedNormalMeasure_of_nonpos {a b : ℝ} (hb : b ≤ 0) {k : ℕ}
    (hk : 1 ≤ k) :
    ∫ x, posPart x ^ k ∂truncatedNormalMeasure 0 1 (Set.Icc a b) = 0 := by
  have hk0 : k ≠ 0 := by omega
  have hzero : ∫ x, posPart x ^ k ∂truncatedNormalMeasure 0 1 (Set.Icc a b) =
      ∫ _ : ℝ, (0 : ℝ) ∂truncatedNormalMeasure 0 1 (Set.Icc a b) := by
    rw [truncatedNormalMeasure_def]
    refine integral_congr_ae
      ((ae_cond_mem measurableSet_Icc).mono fun x (hx : x ∈ Set.Icc a b) => ?_)
    dsimp only
    rw [posPart_of_nonpos (hx.2.trans hb), zero_pow hk0]
  rw [hzero, integral_zero]

/-! ### Truncated double exponential (Laplace) distribution on `[a, b]` -/

/-- The zero-centered Laplace law with scale `σ` truncated to `[a, b]`. -/
def truncLaplaceMeasure (σ a b : ℝ) : Measure ℝ :=
  ProbabilityTheory.cond (laplaceMeasure 0 σ) (Set.Icc a b)

/-- Unfolding lemma for `truncLaplaceMeasure`. -/
theorem truncLaplaceMeasure_def (σ a b : ℝ) :
    truncLaplaceMeasure σ a b = ProbabilityTheory.cond (laplaceMeasure 0 σ) (Set.Icc a b) := by
  rfl

private lemma nullSingletonClass_laplaceMeasure (μ σ : ℝ) :
    NullSingletonClass (laplaceMeasure μ σ) := by
  rw [laplaceMeasure_eq_withDensity]
  exact ⟨fun x => withDensity_absolutelyContinuous _ _ (measure_singleton x)⟩

private lemma measureReal_laplaceMeasure_Icc {σ a b : ℝ} (hσ : 0 < σ) (hab : a ≤ b) :
    (laplaceMeasure 0 σ).real (Set.Icc a b) =
      cdf (laplaceMeasure 0 σ) b - cdf (laplaceMeasure 0 σ) a := by
  have := isProbabilityMeasure_laplaceMeasure hσ 0
  have := nullSingletonClass_laplaceMeasure 0 σ
  rw [measureReal_congr (Ioc_ae_eq_Icc' (measure_singleton a)).symm, ← Iic_sdiff_Iic,
    measureReal_sdiff (Iic_subset_Iic.2 hab) measurableSet_Iic, ← cdf_eq_real, ← cdf_eq_real]

private lemma cdf_laplaceMeasure_strictMono {σ : ℝ} (hσ : 0 < σ) :
    StrictMono (cdf (laplaceMeasure 0 σ)) := by
  intro x y hxy
  rw [cdf_laplaceMeasure_eq hσ, cdf_laplaceMeasure_eq hσ]
  split_ifs with hx hy hy
  · gcongr
  · have hx' : x / σ < 0 := div_neg_of_neg_of_pos hx hσ
    have hy' : -y / σ ≤ 0 := div_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 (not_lt.1 hy)) hσ.le
    have hexp1 : Real.exp ((x - 0) / σ) < 1 := by
      simpa [sub_zero] using Real.exp_lt_one_iff.2 hx'
    have hexp2 : Real.exp (-(y - 0) / σ) ≤ 1 := by
      simpa [sub_zero, neg_div] using Real.exp_le_one_iff.2 hy'
    linarith
  · exact absurd (hxy.trans hy) hx
  · have hyx : -(y - 0) / σ < -(x - 0) / σ := by
      rw [sub_zero, sub_zero]
      exact div_lt_div_of_pos_right (neg_lt_neg hxy) hσ
    have hexp := Real.exp_lt_exp.2 hyx
    linarith

/-- For `0 < σ` and `a < b`, `truncLaplaceMeasure σ a b` is a probability measure. -/
theorem isProbabilityMeasure_truncLaplaceMeasure {σ a b : ℝ} (hσ : 0 < σ) (hab : a < b) :
    IsProbabilityMeasure (truncLaplaceMeasure σ a b) := by
  have := isProbabilityMeasure_laplaceMeasure hσ 0
  have hpos : 0 < (laplaceMeasure 0 σ).real (Set.Icc a b) := by
    rw [measureReal_laplaceMeasure_Icc hσ hab.le]
    exact sub_pos.mpr (cdf_laplaceMeasure_strictMono hσ hab)
  rw [truncLaplaceMeasure_def]
  exact cond_isProbabilityMeasure ((measureReal_ne_zero_iff (measure_ne_top _ _)).mp hpos.ne')

/-- Every power `x ^ k` is integrable under `truncLaplaceMeasure σ a b`. -/
theorem integrable_pow_truncLaplaceMeasure (σ a b : ℝ) (k : ℕ) :
    Integrable (fun x => x ^ k) (truncLaplaceMeasure σ a b) := by
  rw [truncLaplaceMeasure_def]
  refine integrable_cond_of_norm_le (by fun_prop) (C := (max |a| |b|) ^ k) fun x hx => ?_
  rw [Real.norm_eq_abs, abs_pow]
  exact pow_le_pow_left₀ (abs_nonneg x) (abs_le_max_abs_of_mem_Icc hx) k

/-- Every power `posPart x ^ k` is integrable under `truncLaplaceMeasure σ a b`. -/
theorem integrable_posPart_pow_truncLaplaceMeasure (σ a b : ℝ) (k : ℕ) :
    Integrable (fun x => posPart x ^ k) (truncLaplaceMeasure σ a b) := by
  rw [truncLaplaceMeasure_def]
  refine integrable_cond_of_norm_le (by fun_prop) (C := (max |a| |b|) ^ k) fun x hx => ?_
  rw [Real.norm_eq_abs, abs_pow, abs_posPart]
  exact pow_le_pow_left₀ (posPart_nonneg x)
    ((posPart_le_abs x).trans (abs_le_max_abs_of_mem_Icc hx)) k

/-- Every power `negPart x ^ k` is integrable under `truncLaplaceMeasure σ a b`. -/
theorem integrable_negPart_pow_truncLaplaceMeasure (σ a b : ℝ) (k : ℕ) :
    Integrable (fun x => negPart x ^ k) (truncLaplaceMeasure σ a b) := by
  rw [truncLaplaceMeasure_def]
  refine integrable_cond_of_norm_le (by fun_prop) (C := (max |a| |b|) ^ k) fun x hx => ?_
  rw [Real.norm_eq_abs, abs_pow, abs_negPart]
  exact pow_le_pow_left₀ (negPart_nonneg x)
    ((negPart_le_abs x).trans (abs_le_max_abs_of_mem_Icc hx)) k

/-- Auxiliary integral `I(c, k) = ∫ x in 0..c, x ^ k * exp (-x)` for truncated Laplace
moments. -/
def laplaceAuxI (c : ℝ) (k : ℕ) : ℝ :=
  ∫ x in (0 : ℝ)..c, x ^ k * Real.exp (-x)

/-- Unfolding lemma for `laplaceAuxI`. -/
theorem laplaceAuxI_def (c : ℝ) (k : ℕ) :
    laplaceAuxI c k = ∫ x in (0 : ℝ)..c, x ^ k * Real.exp (-x) := by rfl

/-- Base case `I(c, 0) = 1 - exp (-c)`. -/
theorem laplaceAuxI_zero (c : ℝ) : laplaceAuxI c 0 = 1 - Real.exp (-c) := by
  rw [laplaceAuxI_def]
  have hd : ∀ x ∈ [[(0 : ℝ), c]], HasDerivAt (fun y => -Real.exp (-y)) (Real.exp (-x)) x :=
    fun x _ => (((hasDerivAt_id x).neg).exp).neg.congr_deriv (by simp)
  have hint : IntervalIntegrable (fun x => Real.exp (-x)) volume 0 c :=
    Continuous.intervalIntegrable (by fun_prop) 0 c
  have hcongr : ∫ x in (0 : ℝ)..c, x ^ 0 * Real.exp (-x) = ∫ x in (0 : ℝ)..c, Real.exp (-x) := by
    refine intervalIntegral.integral_congr fun x _ => by simp
  rw [hcongr, intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint]
  simp only [neg_zero, Real.exp_zero]
  ring

/-- Integration-by-parts recursion `I(c, k + 1) = (k + 1) * I(c, k) - c ^ (k + 1) * exp (-c)`. -/
theorem laplaceAuxI_succ (c : ℝ) (k : ℕ) :
    laplaceAuxI c (k + 1) =
      (k + 1 : ℝ) * laplaceAuxI c k - c ^ (k + 1) * Real.exp (-c) := by
  rw [laplaceAuxI_def, laplaceAuxI_def]
  have hu : ∀ x ∈ [[(0 : ℝ), c]],
      HasDerivAt (fun y => y ^ (k + 1)) (((k + 1 : ℕ) : ℝ) * x ^ k) x := fun x _ => by
    simpa [Nat.cast_add, Nat.cast_one] using hasDerivAt_pow (k + 1) x
  have hv : ∀ x ∈ [[(0 : ℝ), c]],
      HasDerivAt (fun y => -Real.exp (-y)) (Real.exp (-x)) x :=
    fun x _ => (((hasDerivAt_id x).neg).exp).neg.congr_deriv (by simp)
  have hu' : IntervalIntegrable (fun x : ℝ => ((k + 1 : ℕ) : ℝ) * x ^ k) volume 0 c :=
    Continuous.intervalIntegrable (by fun_prop) 0 c
  have hv' : IntervalIntegrable (fun x : ℝ => Real.exp (-x)) volume 0 c :=
    Continuous.intervalIntegrable (by fun_prop) 0 c
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul hu hv hu' hv'
  have hrhs : ∫ x in (0 : ℝ)..c, ((k + 1 : ℕ) : ℝ) * x ^ k * (-Real.exp (-x)) =
      -((k + 1 : ℝ) * ∫ x in (0 : ℝ)..c, x ^ k * Real.exp (-x)) := by
    have hcongr : (fun x : ℝ => ((k + 1 : ℕ) : ℝ) * x ^ k * (-Real.exp (-x))) =
        fun x => -(k + 1 : ℝ) * (x ^ k * Real.exp (-x)) := by
      ext x
      push_cast
      ring
    rw [hcongr, intervalIntegral.integral_const_mul, neg_mul]
  rw [hibp, hrhs, zero_pow (Nat.succ_ne_zero k)]
  ring

/-- Expectation under `truncLaplaceMeasure σ a b` expressed as a weighted interval integral over
`a..b`. -/
theorem integral_truncLaplaceMeasure {σ a b : ℝ} (hσ : 0 < σ) (hab : a < b) (g : ℝ → ℝ) :
    ∫ x, g x ∂truncLaplaceMeasure σ a b =
      (∫ x in a..b, g x * laplacePDFReal 0 σ x) /
        (cdf (laplaceMeasure 0 σ) b - cdf (laplaceMeasure 0 σ) a) := by
  have hint : ∫ x in Set.Icc a b, g x ∂laplaceMeasure 0 σ =
      ∫ x in a..b, g x * laplacePDFReal 0 σ x := by
    rw [← integral_indicator measurableSet_Icc, integral_laplaceMeasure_eq]
    have hcongr : (fun x => laplacePDFReal 0 σ x • (Set.Icc a b).indicator g x) =
        (Set.Icc a b).indicator (fun x => g x * laplacePDFReal 0 σ x) := by
      ext x
      by_cases hx : x ∈ Set.Icc a b <;> simp [hx, mul_comm]
    rw [hcongr, integral_indicator measurableSet_Icc, setIntegral_congr_set Ioc_ae_eq_Icc.symm,
      ← intervalIntegral.integral_of_le hab.le]
  rw [truncLaplaceMeasure_def, ProbabilityTheory.cond, integral_smul_measure,
    ENNReal.toReal_inv, ← measureReal_def, measureReal_laplaceMeasure_Icc hσ hab.le, hint,
    smul_eq_mul, inv_mul_eq_div]

private lemma intervalIntegral_pow_mul_laplacePDFReal_zero_right {σ c : ℝ} (hσ : 0 < σ)
    (hc : 0 ≤ c) (k : ℕ) :
    ∫ x in (0 : ℝ)..c, x ^ k * laplacePDFReal 0 σ x =
      (1 / 2 : ℝ) * σ ^ k * laplaceAuxI (c / σ) k := by
  have hσ0 : σ ≠ 0 := hσ.ne'
  have hcongr : ∫ x in (0 : ℝ)..c, x ^ k * laplacePDFReal 0 σ x =
      (2 * σ)⁻¹ * ∫ x in (0 : ℝ)..c, (σ * (x / σ)) ^ k * Real.exp (-(x / σ)) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun x hx => ?_
    rw [uIcc_of_le hc] at hx
    rw [laplacePDFReal_of_pos hσ, sub_zero, abs_of_nonneg hx.1, neg_div, mul_div_cancel₀ x hσ0]
    ring
  have hsubst : σ⁻¹ * ∫ x in (0 : ℝ)..c, (σ * (x / σ)) ^ k * Real.exp (-(x / σ)) =
      ∫ u in (0 : ℝ)..(c / σ), (σ * u) ^ k * Real.exp (-u) := by
    simpa [zero_div] using
      intervalIntegral.inv_mul_integral_comp_div
        (f := fun u => (σ * u) ^ k * Real.exp (-u)) (a := (0 : ℝ)) (b := c) σ
  have hpow : ∫ u in (0 : ℝ)..(c / σ), (σ * u) ^ k * Real.exp (-u) =
      σ ^ k * laplaceAuxI (c / σ) k := by
    rw [laplaceAuxI_def, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun u _ => ?_
    rw [mul_pow, mul_assoc]
  have hcomb : (2 * σ)⁻¹ * ∫ x in (0 : ℝ)..c, (σ * (x / σ)) ^ k * Real.exp (-(x / σ)) =
      (1 / 2 : ℝ) * (σ⁻¹ * ∫ x in (0 : ℝ)..c, (σ * (x / σ)) ^ k * Real.exp (-(x / σ))) := by
    field_simp
  rw [hcongr, hcomb, hsubst, hpow]
  ring

private lemma intervalIntegral_pow_mul_laplacePDFReal_left_zero {σ c : ℝ} (hσ : 0 < σ)
    (hc : c ≤ 0) (k : ℕ) :
    ∫ x in c..(0 : ℝ), x ^ k * laplacePDFReal 0 σ x =
      (1 / 2 : ℝ) * (-σ) ^ k * laplaceAuxI (-c / σ) k := by
  have heven : ∫ x in c..(0 : ℝ), x ^ k * laplacePDFReal 0 σ x =
      ∫ x in c..(0 : ℝ), (-1 : ℝ) ^ k * ((-x) ^ k * laplacePDFReal 0 σ (-x)) := by
    refine intervalIntegral.integral_congr fun x _ => ?_
    rw [laplacePDFReal_of_pos hσ, laplacePDFReal_of_pos hσ, sub_zero, sub_zero, abs_neg]
    have hx : x ^ k = (-1 : ℝ) ^ k * (-x) ^ k := by
      rw [← mul_pow]
      simp
    rw [hx]
    ring
  rw [heven, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_neg (fun u => u ^ k * laplacePDFReal 0 σ u), neg_zero,
    intervalIntegral_pow_mul_laplacePDFReal_zero_right hσ (neg_nonneg.mpr hc) k]
  rw [neg_eq_neg_one_mul σ, mul_pow]
  ring

private lemma intervalIntegral_neg_pow_mul_laplacePDFReal_left_zero {σ c : ℝ} (hσ : 0 < σ)
    (hc : c ≤ 0) (k : ℕ) :
    ∫ x in c..(0 : ℝ), (-x) ^ k * laplacePDFReal 0 σ x =
      (1 / 2 : ℝ) * σ ^ k * laplaceAuxI (-c / σ) k := by
  have heven : ∫ x in c..(0 : ℝ), (-x) ^ k * laplacePDFReal 0 σ x =
      ∫ x in c..(0 : ℝ), (-x) ^ k * laplacePDFReal 0 σ (-x) := by
    refine intervalIntegral.integral_congr fun x _ => ?_
    rw [laplacePDFReal_of_pos hσ, laplacePDFReal_of_pos hσ, sub_zero, sub_zero, abs_neg]
  rw [heven, intervalIntegral.integral_comp_neg (fun u => u ^ k * laplacePDFReal 0 σ u),
    neg_zero, intervalIntegral_pow_mul_laplacePDFReal_zero_right hσ (neg_nonneg.mpr hc) k]

/-- Closed-form `k`-th moment of `truncLaplaceMeasure σ a b` when `a < 0 < b`. -/
theorem integral_pow_truncLaplaceMeasure_of_neg_pos {σ a b : ℝ} (hσ : 0 < σ) (ha : a < 0)
    (hb : 0 < b) (k : ℕ) :
    ∫ x, x ^ k ∂truncLaplaceMeasure σ a b =
      ((1 / 2 : ℝ) * (-σ) ^ k * laplaceAuxI (-a / σ) k +
          (1 / 2 : ℝ) * σ ^ k * laplaceAuxI (b / σ) k) /
        (cdf (laplaceMeasure 0 σ) b - cdf (laplaceMeasure 0 σ) a) := by
  have hab : a < b := ha.trans hb
  have hcont : Continuous (fun x => x ^ k * laplacePDFReal 0 σ x) := by
    simp_rw [laplacePDFReal_of_pos hσ, sub_zero]
    fun_prop
  have hsplit : ∫ x in a..b, x ^ k * laplacePDFReal 0 σ x =
      (∫ x in a..0, x ^ k * laplacePDFReal 0 σ x) +
        ∫ x in (0 : ℝ)..b, x ^ k * laplacePDFReal 0 σ x :=
    (intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable a 0) (hcont.intervalIntegrable 0 b)).symm
  rw [integral_truncLaplaceMeasure hσ hab, hsplit,
    intervalIntegral_pow_mul_laplacePDFReal_left_zero hσ ha.le k,
    intervalIntegral_pow_mul_laplacePDFReal_zero_right hσ hb.le k]

/-- Closed-form `k`-th moment of `truncLaplaceMeasure σ a b` when `0 ≤ a < b`. -/
theorem integral_pow_truncLaplaceMeasure_of_nonneg {σ a b : ℝ} (hσ : 0 < σ) (ha : 0 ≤ a)
    (hab : a < b) (k : ℕ) :
    ∫ x, x ^ k ∂truncLaplaceMeasure σ a b =
      ((1 / 2 : ℝ) * σ ^ k * (laplaceAuxI (b / σ) k - laplaceAuxI (a / σ) k)) /
        (cdf (laplaceMeasure 0 σ) b - cdf (laplaceMeasure 0 σ) a) := by
  have hcont : Continuous (fun x => x ^ k * laplacePDFReal 0 σ x) := by
    simp_rw [laplacePDFReal_of_pos hσ, sub_zero]
    fun_prop
  have hsplit : ∫ x in a..b, x ^ k * laplacePDFReal 0 σ x =
      (∫ x in (0 : ℝ)..b, x ^ k * laplacePDFReal 0 σ x) -
        ∫ x in (0 : ℝ)..a, x ^ k * laplacePDFReal 0 σ x :=
    (intervalIntegral.integral_interval_sub_left
      (hcont.intervalIntegrable 0 b) (hcont.intervalIntegrable 0 a)).symm
  rw [integral_truncLaplaceMeasure hσ hab, hsplit,
    intervalIntegral_pow_mul_laplacePDFReal_zero_right hσ (ha.trans hab.le) k,
    intervalIntegral_pow_mul_laplacePDFReal_zero_right hσ ha k]
  ring

/-- Closed-form `k`-th moment of `truncLaplaceMeasure σ a b` when `a < b ≤ 0`. -/
theorem integral_pow_truncLaplaceMeasure_of_nonpos {σ a b : ℝ} (hσ : 0 < σ) (hab : a < b)
    (hb : b ≤ 0) (k : ℕ) :
    ∫ x, x ^ k ∂truncLaplaceMeasure σ a b =
      ((1 / 2 : ℝ) * (-σ) ^ k * (laplaceAuxI (-a / σ) k - laplaceAuxI (-b / σ) k)) /
        (cdf (laplaceMeasure 0 σ) b - cdf (laplaceMeasure 0 σ) a) := by
  have hcont : Continuous (fun x => x ^ k * laplacePDFReal 0 σ x) := by
    simp_rw [laplacePDFReal_of_pos hσ, sub_zero]
    fun_prop
  have hsplit : ∫ x in a..b, x ^ k * laplacePDFReal 0 σ x =
      (∫ x in a..0, x ^ k * laplacePDFReal 0 σ x) -
        ∫ x in b..0, x ^ k * laplacePDFReal 0 σ x := by
    have hadj := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
      (hcont.intervalIntegrable a b) (hcont.intervalIntegrable b 0)
    linarith
  rw [integral_truncLaplaceMeasure hσ hab, hsplit,
    intervalIntegral_pow_mul_laplacePDFReal_left_zero hσ (hab.le.trans hb) k,
    intervalIntegral_pow_mul_laplacePDFReal_left_zero hσ hb k]
  ring

/-- Closed-form `k`-th moment of `posPart x` under `truncLaplaceMeasure σ a b` when
`a < 0 < b` and `1 ≤ k`. -/
theorem integral_posPart_pow_truncLaplaceMeasure {σ a b : ℝ} (hσ : 0 < σ) (ha : a < 0)
    (hb : 0 < b) {k : ℕ} (hk : 1 ≤ k) :
    ∫ x, posPart x ^ k ∂truncLaplaceMeasure σ a b =
      ((1 / 2 : ℝ) * σ ^ k * laplaceAuxI (b / σ) k) /
        (cdf (laplaceMeasure 0 σ) b - cdf (laplaceMeasure 0 σ) a) := by
  have hab : a < b := ha.trans hb
  have hk0 : k ≠ 0 := by omega
  have hcont : Continuous (fun x => posPart x ^ k * laplacePDFReal 0 σ x) := by
    simp_rw [laplacePDFReal_of_pos hσ, sub_zero]
    fun_prop
  have hsplit : ∫ x in a..b, posPart x ^ k * laplacePDFReal 0 σ x =
      (∫ x in a..0, posPart x ^ k * laplacePDFReal 0 σ x) +
        ∫ x in (0 : ℝ)..b, posPart x ^ k * laplacePDFReal 0 σ x :=
    (intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable a 0) (hcont.intervalIntegrable 0 b)).symm
  have hleft : ∫ x in a..0, posPart x ^ k * laplacePDFReal 0 σ x = 0 := by
    have hcongr : ∫ x in a..0, posPart x ^ k * laplacePDFReal 0 σ x =
        ∫ _ in a..0, (0 : ℝ) := by
      refine intervalIntegral.integral_congr fun x hx => ?_
      rw [uIcc_of_le ha.le] at hx
      simp [hx.2, zero_pow hk0]
    rw [hcongr, intervalIntegral.integral_zero]
  have hright : ∫ x in (0 : ℝ)..b, posPart x ^ k * laplacePDFReal 0 σ x =
      ∫ x in (0 : ℝ)..b, x ^ k * laplacePDFReal 0 σ x := by
    refine intervalIntegral.integral_congr fun x hx => ?_
    rw [uIcc_of_le hb.le] at hx
    simp [hx.1]
  rw [integral_truncLaplaceMeasure hσ hab, hsplit, hleft, hright, zero_add,
    intervalIntegral_pow_mul_laplacePDFReal_zero_right hσ hb.le k]

/-- Closed-form `k`-th moment of `negPart x` under `truncLaplaceMeasure σ a b` when
`a < 0 < b` and `1 ≤ k`. -/
theorem integral_negPart_pow_truncLaplaceMeasure {σ a b : ℝ} (hσ : 0 < σ) (ha : a < 0)
    (hb : 0 < b) {k : ℕ} (hk : 1 ≤ k) :
    ∫ x, negPart x ^ k ∂truncLaplaceMeasure σ a b =
      ((1 / 2 : ℝ) * σ ^ k * laplaceAuxI (-a / σ) k) /
        (cdf (laplaceMeasure 0 σ) b - cdf (laplaceMeasure 0 σ) a) := by
  have hab : a < b := ha.trans hb
  have hk0 : k ≠ 0 := by omega
  have hcont : Continuous (fun x => negPart x ^ k * laplacePDFReal 0 σ x) := by
    simp_rw [laplacePDFReal_of_pos hσ, sub_zero]
    fun_prop
  have hsplit : ∫ x in a..b, negPart x ^ k * laplacePDFReal 0 σ x =
      (∫ x in a..0, negPart x ^ k * laplacePDFReal 0 σ x) +
        ∫ x in (0 : ℝ)..b, negPart x ^ k * laplacePDFReal 0 σ x :=
    (intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable a 0) (hcont.intervalIntegrable 0 b)).symm
  have hleft : ∫ x in a..0, negPart x ^ k * laplacePDFReal 0 σ x =
      ∫ x in a..0, (-x) ^ k * laplacePDFReal 0 σ x := by
    refine intervalIntegral.integral_congr fun x hx => ?_
    rw [uIcc_of_le ha.le] at hx
    simp [hx.2]
  have hright : ∫ x in (0 : ℝ)..b, negPart x ^ k * laplacePDFReal 0 σ x = 0 := by
    have hcongr : ∫ x in (0 : ℝ)..b, negPart x ^ k * laplacePDFReal 0 σ x =
        ∫ _ in (0 : ℝ)..b, (0 : ℝ) := by
      refine intervalIntegral.integral_congr fun x hx => ?_
      rw [uIcc_of_le hb.le] at hx
      simp [hx.1, zero_pow hk0]
    rw [hcongr, intervalIntegral.integral_zero]
  rw [integral_truncLaplaceMeasure hσ hab, hsplit, hleft, hright, add_zero,
    intervalIntegral_neg_pow_mul_laplacePDFReal_left_zero hσ ha.le k]

/-- When `0 ≤ a`, the `k`-th moment of `posPart x` under `truncLaplaceMeasure σ a b` agrees
with the `k`-th raw moment. -/
theorem integral_posPart_pow_truncLaplaceMeasure_of_nonneg {σ a b : ℝ} (ha : 0 ≤ a) (k : ℕ) :
    ∫ x, posPart x ^ k ∂truncLaplaceMeasure σ a b =
      ∫ x, x ^ k ∂truncLaplaceMeasure σ a b := by
  refine integral_congr_ae
    ((ae_cond_mem measurableSet_Icc).mono fun x (hx : x ∈ Set.Icc a b) => ?_)
  dsimp only
  rw [posPart_of_nonneg (ha.trans hx.1)]

/-- When `0 ≤ a` and `1 ≤ k`, the `k`-th moment of `negPart x` under `truncLaplaceMeasure σ a b`
vanishes. -/
theorem integral_negPart_pow_truncLaplaceMeasure_of_nonneg {σ a b : ℝ} (ha : 0 ≤ a) {k : ℕ}
    (hk : 1 ≤ k) :
    ∫ x, negPart x ^ k ∂truncLaplaceMeasure σ a b = 0 := by
  have hk0 : k ≠ 0 := by omega
  have hzero : ∫ x, negPart x ^ k ∂truncLaplaceMeasure σ a b =
      ∫ _ : ℝ, (0 : ℝ) ∂truncLaplaceMeasure σ a b := by
    refine integral_congr_ae
      ((ae_cond_mem measurableSet_Icc).mono fun x (hx : x ∈ Set.Icc a b) => ?_)
    dsimp only
    rw [negPart_of_nonneg (ha.trans hx.1), zero_pow hk0]
  rw [hzero, integral_zero]

/-- When `b ≤ 0`, the `k`-th moment of `negPart x` under `truncLaplaceMeasure σ a b` equals
`(-1) ^ k` times the `k`-th raw moment. -/
theorem integral_negPart_pow_truncLaplaceMeasure_of_nonpos {σ a b : ℝ} (hb : b ≤ 0) (k : ℕ) :
    ∫ x, negPart x ^ k ∂truncLaplaceMeasure σ a b =
      (-1 : ℝ) ^ k * ∫ x, x ^ k ∂truncLaplaceMeasure σ a b := by
  rw [← integral_const_mul]
  refine integral_congr_ae
    ((ae_cond_mem measurableSet_Icc).mono fun x (hx : x ∈ Set.Icc a b) => ?_)
  dsimp only
  rw [negPart_of_nonpos (hx.2.trans hb), neg_eq_neg_one_mul x, mul_pow]

/-- Closed-form `k`-th moment of `negPart x` under `truncLaplaceMeasure σ a b` when
`a < b ≤ 0`. -/
theorem integral_negPart_pow_truncLaplaceMeasure_of_nonpos_closed {σ a b : ℝ} (hσ : 0 < σ)
    (hab : a < b) (hb : b ≤ 0) (k : ℕ) :
    ∫ x, negPart x ^ k ∂truncLaplaceMeasure σ a b =
      ((1 / 2 : ℝ) * σ ^ k * (laplaceAuxI (-a / σ) k - laplaceAuxI (-b / σ) k)) /
        (cdf (laplaceMeasure 0 σ) b - cdf (laplaceMeasure 0 σ) a) := by
  rw [integral_negPart_pow_truncLaplaceMeasure_of_nonpos hb,
    integral_pow_truncLaplaceMeasure_of_nonpos hσ hab hb]
  rw [neg_eq_neg_one_mul σ, mul_pow]
  have hsq : (-1 : ℝ) ^ k * (-1 : ℝ) ^ k = 1 := by
    rw [← mul_pow]
    norm_num
  rw [mul_div_assoc']
  congr 1
  calc
    (-1 : ℝ) ^ k *
        (1 / 2 * ((-1 : ℝ) ^ k * σ ^ k) * (laplaceAuxI (-a / σ) k - laplaceAuxI (-b / σ) k))
        = ((-1 : ℝ) ^ k * (-1 : ℝ) ^ k) *
            ((1 / 2 : ℝ) * σ ^ k * (laplaceAuxI (-a / σ) k - laplaceAuxI (-b / σ) k)) := by
          ring
    _ = (1 / 2 : ℝ) * σ ^ k * (laplaceAuxI (-a / σ) k - laplaceAuxI (-b / σ) k) := by
          rw [hsq, one_mul]

/-- When `b ≤ 0` and `1 ≤ k`, the `k`-th moment of `posPart x` under `truncLaplaceMeasure σ a b`
vanishes. -/
theorem integral_posPart_pow_truncLaplaceMeasure_of_nonpos {σ a b : ℝ} (hb : b ≤ 0) {k : ℕ}
    (hk : 1 ≤ k) :
    ∫ x, posPart x ^ k ∂truncLaplaceMeasure σ a b = 0 := by
  have hk0 : k ≠ 0 := by omega
  have hzero : ∫ x, posPart x ^ k ∂truncLaplaceMeasure σ a b =
      ∫ _ : ℝ, (0 : ℝ) ∂truncLaplaceMeasure σ a b := by
    refine integral_congr_ae
      ((ae_cond_mem measurableSet_Icc).mono fun x (hx : x ∈ Set.Icc a b) => ?_)
    dsimp only
    rw [posPart_of_nonpos (hx.2.trans hb), zero_pow hk0]
  rw [hzero, integral_zero]

/-- For `0 < σ` and `x ≤ 0`, the cumulative distribution function of `laplaceMeasure 0 σ`
equals `(1 / 2) * exp (x / σ)`. -/
theorem cdf_laplaceMeasure_of_nonpos {σ x : ℝ} (hσ : 0 < σ) (hx : x ≤ 0) :
    cdf (laplaceMeasure 0 σ) x = (1 / 2 : ℝ) * Real.exp (x / σ) := by
  rw [cdf_laplaceMeasure_eq hσ]
  split_ifs with hlt
  · rw [sub_zero]
    ring
  · have hx0 : x = 0 := le_antisymm hx (not_lt.mp hlt)
    subst hx0
    simp
    norm_num

/-- For `0 < σ` and `0 < x`, the cumulative distribution function of `laplaceMeasure 0 σ`
equals `1 - (1 / 2) * exp (-x / σ)`. -/
theorem cdf_laplaceMeasure_of_pos {σ x : ℝ} (hσ : 0 < σ) (hx : 0 < x) :
    cdf (laplaceMeasure 0 σ) x = 1 - (1 / 2 : ℝ) * Real.exp (-x / σ) := by
  rw [cdf_laplaceMeasure_eq hσ]
  split_ifs with hlt
  · linarith
  · rw [sub_zero]
    ring

/-- Concrete counterexample (`σ = 1`, truncation interval `[-2, 2]` with upper bound `b = 2`,
and evaluation point `x = -1 ≤ 0`) showing that replacing the Laplace scale `σ` by the
interval endpoint `b` in `(1 / 2) * exp (x / b)` differs from `cdf (laplaceMeasure 0 σ) x`. -/
theorem laplace_cdf_appendix_formula_ne :
    let σ : ℝ := 1
    let a : ℝ := -2
    let b : ℝ := 2
    let x : ℝ := -1
    0 < σ ∧ a < 0 ∧ 0 < b ∧ x ∈ Set.Icc a b ∧ x ≤ 0 ∧
      (1 / 2 : ℝ) * Real.exp (x / b) ≠ cdf (laplaceMeasure 0 σ) x := by
  refine ⟨by norm_num, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, by norm_num, ?_⟩
  rw [cdf_laplaceMeasure_of_nonpos zero_lt_one (by norm_num)]
  intro heq
  have hexp : Real.exp ((-1 : ℝ) / 2) = Real.exp ((-1 : ℝ) / 1) := by linarith
  have harg := Real.exp_injective hexp
  norm_num at harg

end Papers.arxiv_2605_04232

end

end
