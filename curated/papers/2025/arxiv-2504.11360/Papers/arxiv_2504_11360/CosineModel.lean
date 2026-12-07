module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicola Bariletto, Bernardo Flores, Stephen
   G. Walker, "Posterior Consistency in Parametric Models via a Tighter Notion of
   Identifiability", arXiv:2504.11360, https://arxiv.org/abs/2504.11360. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
public import Mathlib.NumberTheory.Real.Irrational
public import Papers.arxiv_2504_11360.Defs

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Integrability.Log
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import TauCeti.MeasureTheory.Integral.Bochner.CauchySchwarz
import TauCeti.NumberTheory.DiophantineApproximation.Kronecker

/-!
# The Oscillatory Cosine Density Model and Generalized Adversarial Family

This module formalizes the illustrative oscillatory cosine density family on `[0, 1]` indexed by
`Θ = [0, ∞)` and the generalized two-parameter adversarial uniform-oscillation family `ℋ`,
establishing their metric, Kullback–Leibler, identifiability, weak-convergence, and Hellinger
properties under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2504_11360.CosineParam`, `Papers.arxiv_2504_11360.cosineDensity`:
  the parameter space `[0, ∞)` and oscillatory density `f_θ(x) = (1 + cos(θ x)) / (1 + sinc θ)` on
  `[0, 1]` (expressed via `Real.sinc`), together with uniform lower/upper bounds, exact cumulative
  distribution function, and exact `L²` inner-product identity bounded uniformly by `19 / 10`.
* `Papers.arxiv_2504_11360.abs_sqrt_cosineDensity_sub_le`,
  `Papers.arxiv_2504_11360.abs_cosineDensity_sub_le`,
  `Papers.arxiv_2504_11360.densityHellingerDist_cosineDensity_le`: uniform `1`-Lipschitz
  continuity of `θ ↦ √(f_θ(x))`, `2√3`-Lipschitz continuity of `θ ↦ f_θ(x)`, and Hellinger upper
  bound `d_h(f_θ, f_{θ'}) ≤ min √2 |θ - θ'|`.
* `Papers.arxiv_2504_11360.isIdentifiable_cosineDensity`,
  `Papers.arxiv_2504_11360.isMetricHellingerEquiv_cosineDensity`,
  `Papers.arxiv_2504_11360.tendsto_densityKL_cosineDensity_zero`,
  `Papers.arxiv_2504_11360.isInKLS_cosineDensity_of_forall_nhds_pos`,
  `Papers.arxiv_2504_11360.isSeqIdentifiableAt_cosineDensity_of_pos`,
  `Papers.arxiv_2504_11360.tendsto_weakDist_cosineDensity_atTop`,
  `Papers.arxiv_2504_11360.not_isSeqIdentifiableAt_cosineDensity_zero`,
  `Papers.arxiv_2504_11360.not_exists_tendsto_densityHellingerDist_cosineDensity_atTop`:
  global identifiability, Euclidean–Hellinger equivalence, KL continuity and prior support,
  sequential identifiability for `θ > 0`, weak convergence to `F_0` as `θ → ∞`, and failure of
  Hellinger convergence as `θ → ∞` (plus Kronecker divergence along `θ_k = 2πk` at irrationals).
* `Papers.arxiv_2504_11360.adversarialUniformDensity`: the two-parameter oscillatory family
  `h_{λ, ω}` perturbing `Uniform[0, λ]` for `λ ∈ [1, 2]`, proving Lebesgue density validity,
  recovery of `cosineDensity` at `(λ, μ) = (1, 1)`, weak convergence to `Uniform[0, λ]` as
  `ω → ∞`, Hellinger non-convergence, and sequential unidentifiability along `ω = 0`.

## Source correspondence

* `arxiv.tex`:
  Section 5, Section 5.1 generalized adversarial family
  `\mathcal{H}`, and Appendix (`\label{lem:hellinger<euclidean}` and proof of
  `\label{pro:properties_counterexample}`).

## Formalization Notes

None.
-/

public section

open Filter InformationTheory MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2504_11360

/-! ### 1. Cosine density carrier, oscillatory family `ℋ`, bounds, CDF, and `L²` inner product -/

/-- The parameter space `Θ = [0, ∞)` of the oscillatory cosine density model. -/
abbrev CosineParam : Type := Set.Ici (0 : ℝ)

private lemma mul_sinc (t : ℝ) : t * Real.sinc t = Real.sin t := by
  by_cases ht : t = 0 <;> simp [Real.sinc_apply, ht, mul_div_cancel₀]

private lemma abs_sinc_le_inv_abs {t : ℝ} (ht : t ≠ 0) : |Real.sinc t| ≤ |t|⁻¹ := by
  rw [Real.sinc_of_ne_zero ht, abs_div]
  refine div_le_of_le_mul₀ (abs_nonneg t) (inv_nonneg.mpr (abs_nonneg t)) ?_
  rw [inv_mul_cancel₀ (abs_ne_zero.mpr ht)]; exact Real.abs_sin_le_one t

private lemma tendsto_sinc_atTop : Tendsto Real.sinc atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ tendsto_inv_atTop_zero
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  rw [Real.norm_eq_abs]
  exact (abs_sinc_le_inv_abs ht.ne').trans_eq (congrArg Inv.inv (abs_of_pos ht))

private lemma sinc_nonneg_of_mem_Icc {t : ℝ} (ht0 : 0 ≤ t) (htpi : t ≤ π) : 0 ≤ Real.sinc t := by
  by_cases h0 : t = 0
  · simp [h0]
  · rw [Real.sinc_of_ne_zero h0]
    exact div_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi ht0 htpi) ht0

/-- Uniform lower bound `2 / 3 ≤ 1 + Real.sinc t` for all `t ≥ 0`. -/
theorem two_thirds_le_one_add_sinc {t : ℝ} (ht : 0 ≤ t) : (2 : ℝ) / 3 ≤ 1 + Real.sinc t := by
  rcases le_or_gt t π with hpi | hpi
  · linarith [sinc_nonneg_of_mem_Icc ht hpi]
  · have ht_pos : 0 < t := Real.pi_pos.trans hpi
    have ht3 : 3 < t := Real.pi_gt_three.trans hpi
    have habs : |Real.sinc t| ≤ t⁻¹ := by
      simpa [abs_of_pos ht_pos] using abs_sinc_le_inv_abs ht_pos.ne'
    have hinv : t⁻¹ ≤ (1 : ℝ) / 3 := by rw [one_div]; exact inv_anti₀ (by positivity) ht3.le
    linarith [(abs_le.mp habs).1]

private lemma one_add_sinc_pos {t : ℝ} (ht : 0 ≤ t) : 0 < 1 + Real.sinc t := by
  linarith [two_thirds_le_one_add_sinc ht]

private lemma hasDerivAt_mul_sinc_mul (c x : ℝ) :
    HasDerivAt (fun u ↦ u * Real.sinc (c * u)) (Real.cos (c * x)) x := by
  by_cases hc : c = 0
  · subst hc; simpa using hasDerivAt_id' x
  · have hfun : (fun u ↦ u * Real.sinc (c * u)) = fun u ↦ c⁻¹ * Real.sin (c * u) := by
      ext u
      calc u * Real.sinc (c * u) = c⁻¹ * ((c * u) * Real.sinc (c * u)) := by field_simp [hc]
        _ = c⁻¹ * Real.sin (c * u) := by rw [mul_sinc]
    rw [hfun]; convert (((hasDerivAt_id' x).const_mul c).sin).const_mul c⁻¹ using 1; field_simp [hc]

private lemma intervalIntegral_cos_mul (c a b : ℝ) :
    ∫ u in a..b, Real.cos (c * u) = b * Real.sinc (c * b) - a * Real.sinc (c * a) :=
  intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ hasDerivAt_mul_sinc_mul c x)
    ((by fun_prop : Continuous fun u ↦ Real.cos (c * u)).intervalIntegrable a b)

private lemma intervalIntegral_one_add_cos_mul (c x : ℝ) :
    ∫ u in (0 : ℝ)..x, (1 + Real.cos (c * u)) = x + x * Real.sinc (c * x) := by
  rw [intervalIntegral.integral_add intervalIntegrable_const
      ((by fun_prop : Continuous fun u ↦ Real.cos (c * u)).intervalIntegrable 0 x),
    intervalIntegral.integral_const, intervalIntegral_cos_mul]
  simp

private lemma intervalIntegral_adversarialNum (lam μ c x : ℝ) :
    ∫ u in (0 : ℝ)..x, (lam⁻¹ + μ * Real.cos (c * u)) = x / lam + μ * (x * Real.sinc (c * x)) := by
  rw [intervalIntegral.integral_add intervalIntegrable_const
      ((by fun_prop : Continuous fun u ↦ μ * Real.cos (c * u)).intervalIntegrable 0 x),
    intervalIntegral.integral_const, intervalIntegral.integral_const_mul, intervalIntegral_cos_mul]
  simp [div_eq_mul_inv]

/-- The oscillatory cosine probability density
`f_θ(x) = ((1 + cos(θ x)) / (1 + Real.sinc θ)) · 1_{[0, 1]}(x)` for `θ ∈ [0, ∞)`. -/
noncomputable def cosineDensity (θ : CosineParam) (x : ℝ) : ℝ :=
  (Set.Icc (0 : ℝ) 1).indicator
    (fun u ↦ (1 + Real.cos ((θ : ℝ) * u)) / (1 + Real.sinc (θ : ℝ))) x

/-- Definitional formula for `cosineDensity`. -/
theorem cosineDensity_def (θ : CosineParam) (x : ℝ) :
    cosineDensity θ x = (Set.Icc (0 : ℝ) 1).indicator
      (fun u ↦ (1 + Real.cos ((θ : ℝ) * u)) / (1 + Real.sinc (θ : ℝ))) x := by rfl

/-- At `θ = 0`, `cosineDensity` reduces to the uniform density `1_{[0, 1]}` on `[0, 1]`. -/
@[simp, grind =]
theorem cosineDensity_zero_apply (x : ℝ) :
    cosineDensity ⟨0, le_rfl⟩ x = (Set.Icc (0 : ℝ) 1).indicator 1 x := by
  rw [cosineDensity_def]
  by_cases hx : x ∈ Set.Icc (0 : ℝ) 1
  · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx]; norm_num
  · simp [hx]

/-- Evaluation of `cosineDensity θ x` for `x ∈ [0, 1]`. -/
theorem cosineDensity_of_mem_Icc {θ : CosineParam} {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    cosineDensity θ x = (1 + Real.cos ((θ : ℝ) * x)) / (1 + Real.sinc (θ : ℝ)) :=
  Set.indicator_of_mem hx _

/-- Outside `[0, 1]`, `cosineDensity θ x` vanishes. -/
theorem cosineDensity_of_notMem_Icc {θ : CosineParam} {x : ℝ} (hx : x ∉ Set.Icc (0 : ℝ) 1) :
    cosineDensity θ x = 0 := Set.indicator_of_notMem hx _

/-- Pointwise nonnegativity of `cosineDensity`. -/
theorem cosineDensity_nonneg (θ : CosineParam) (x : ℝ) : 0 ≤ cosineDensity θ x := by
  rw [cosineDensity_def]
  exact Set.indicator_nonneg (fun u _ ↦ div_nonneg
    (by linarith [Real.neg_one_le_cos ((θ : ℝ) * u)]) (one_add_sinc_pos θ.2).le) x

/-- Uniform pointwise upper bound `cosineDensity θ x ≤ 3` for all `θ ∈ [0, ∞)` and `x ∈ ℝ`. -/
theorem cosineDensity_le_three (θ : CosineParam) (x : ℝ) : cosineDensity θ x ≤ 3 := by
  by_cases hx : x ∈ Set.Icc (0 : ℝ) 1
  · rw [cosineDensity_of_mem_Icc hx, div_le_iff₀ (one_add_sinc_pos θ.2)]
    linarith [two_thirds_le_one_add_sinc θ.2, Real.cos_le_one ((θ : ℝ) * x)]
  · rw [cosineDensity_of_notMem_Icc hx]; norm_num

/-- The generalized oscillatory density family
`h_{λ, ω}(x) = ((λ⁻¹ + μ cos(ω x)) / (1 + μ λ Real.sinc(ω λ))) · 1_{[0, λ]}(x)` perturbing the
uniform distribution on `[0, λ]`. -/
noncomputable def adversarialUniformDensity (lam : ℝ) (μ : ℝ) (ω : CosineParam) (x : ℝ) : ℝ :=
  (Set.Icc 0 lam).indicator
    (fun u ↦ (lam⁻¹ + μ * Real.cos ((ω : ℝ) * u)) / (1 + μ * lam * Real.sinc ((ω : ℝ) * lam))) x

/-- Definitional formula for `adversarialUniformDensity`. -/
theorem adversarialUniformDensity_def (lam : ℝ) (μ : ℝ) (ω : CosineParam) (x : ℝ) :
    adversarialUniformDensity lam μ ω x = (Set.Icc 0 lam).indicator
      (fun u ↦ (lam⁻¹ + μ * Real.cos ((ω : ℝ) * u)) /
        (1 + μ * lam * Real.sinc ((ω : ℝ) * lam))) x := by rfl

/-- Evaluation of `adversarialUniformDensity` on `[0, λ]`. -/
theorem adversarialUniformDensity_of_mem_Icc {lam μ : ℝ} {ω : CosineParam} {x : ℝ}
    (hx : x ∈ Set.Icc 0 lam) :
    adversarialUniformDensity lam μ ω x =
      (lam⁻¹ + μ * Real.cos ((ω : ℝ) * x)) / (1 + μ * lam * Real.sinc ((ω : ℝ) * lam)) :=
  Set.indicator_of_mem hx _

/-- Outside `[0, λ]`, `adversarialUniformDensity` vanishes. -/
theorem adversarialUniformDensity_of_notMem_Icc {lam μ : ℝ} {ω : CosineParam} {x : ℝ}
    (hx : x ∉ Set.Icc 0 lam) : adversarialUniformDensity lam μ ω x = 0 :=
  Set.indicator_of_notMem hx _

/-- At `(λ, μ) = (1, 1)`, `adversarialUniformDensity` specializes identically to `cosineDensity`. -/
@[simp, grind =]
theorem adversarialUniformDensity_one_one (ω : CosineParam) :
    adversarialUniformDensity 1 1 ω = cosineDensity ω := by
  ext x; simp [adversarialUniformDensity_def, cosineDensity_def]

private lemma adversarialUniformDensity_zero_of_pos {lam μ : ℝ} (hlam : 0 < lam)
    (hden : 0 < 1 + μ * lam) :
    adversarialUniformDensity lam μ ⟨0, le_rfl⟩ = (Set.Icc 0 lam).indicator (fun _ ↦ lam⁻¹) := by
  ext x; by_cases hx : x ∈ Set.Icc 0 lam
  · rw [adversarialUniformDensity_of_mem_Icc hx, Set.indicator_of_mem hx]
    simp only [zero_mul, Real.cos_zero, mul_one, Real.sinc_zero]
    rw [div_eq_iff hden.ne']; field_simp [hlam.ne']
  · simp [adversarialUniformDensity_of_notMem_Icc hx, hx]

private lemma isLebesgueDensity_adversarial_of_bounds {lam μ : ℝ} (hlam : 0 < lam)
    (hden : ∀ ω : CosineParam, 0 < 1 + μ * lam * Real.sinc ((ω : ℝ) * lam))
    (hnum : ∀ (ω : CosineParam) {u : ℝ}, u ∈ Set.Icc 0 lam →
      0 ≤ lam⁻¹ + μ * Real.cos ((ω : ℝ) * u))
    (ω : CosineParam) : IsLebesgueDensity (adversarialUniformDensity lam μ ω) := by
  rw [isLebesgueDensity_iff]
  refine ⟨((by fun_prop : Continuous fun u ↦ (lam⁻¹ + μ * Real.cos ((ω : ℝ) * u)) /
    (1 + μ * lam * Real.sinc ((ω : ℝ) * lam))).measurable).indicator measurableSet_Icc,
    fun x ↦ Set.indicator_nonneg (fun _ hu ↦ div_nonneg (hnum ω hu) (hden ω).le) x, ?_⟩
  rw [funext (adversarialUniformDensity_def lam μ ω), integral_indicator measurableSet_Icc,
    MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hlam.le,
    intervalIntegral.integral_div, intervalIntegral_adversarialNum, div_self hlam.ne', ← mul_assoc]
  exact div_self (hden ω).ne'

private lemma cdf_adversarial_of_mem_Icc_of_bounds {lam μ : ℝ} (hlam : 0 < lam)
    (hden : ∀ ω : CosineParam, 0 < 1 + μ * lam * Real.sinc ((ω : ℝ) * lam))
    (hnum : ∀ (ω : CosineParam) {u : ℝ}, u ∈ Set.Icc 0 lam →
      0 ≤ lam⁻¹ + μ * Real.cos ((ω : ℝ) * u))
    (ω : CosineParam) {x : ℝ} (hx : x ∈ Set.Icc 0 lam) :
    cdf (densityMeasure (adversarialUniformDensity lam μ ω)) x =
      (x / lam + μ * x * Real.sinc ((ω : ℝ) * x)) /
        (1 + μ * lam * Real.sinc ((ω : ℝ) * lam)) := by
  have hf := isLebesgueDensity_adversarial_of_bounds hlam hden hnum ω
  let _ := hf.isProbabilityMeasure_densityMeasure
  rw [cdf_eq_real, densityMeasure_real_apply hf measurableSet_Iic,
    ← integral_indicator measurableSet_Iic]
  have hind : (Set.Iic x).indicator (adversarialUniformDensity lam μ ω) = (Set.Icc 0 x).indicator
      (fun u ↦ (lam⁻¹ + μ * Real.cos ((ω : ℝ) * u)) /
        (1 + μ * lam * Real.sinc ((ω : ℝ) * lam))) := by
    ext u; by_cases hu : u ≤ x
    · rw [Set.indicator_of_mem hu, adversarialUniformDensity_def]
      by_cases hu0 : 0 ≤ u
      · rw [Set.indicator_of_mem (⟨hu0, hu.trans hx.2⟩ : u ∈ Set.Icc 0 lam),
          Set.indicator_of_mem (⟨hu0, hu⟩ : u ∈ Set.Icc 0 x)]
      · rw [Set.indicator_of_notMem (fun h : u ∈ Set.Icc 0 lam ↦ hu0 h.1),
          Set.indicator_of_notMem (fun h : u ∈ Set.Icc 0 x ↦ hu0 h.1)]
    · rw [Set.indicator_of_notMem hu, Set.indicator_of_notMem (fun h : u ∈ Set.Icc 0 x ↦ hu h.2)]
  rw [hind, integral_indicator measurableSet_Icc, MeasureTheory.integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le hx.1, intervalIntegral.integral_div,
    intervalIntegral_adversarialNum, ← mul_assoc]

private lemma cdf_adversarial_of_lt_zero {lam μ : ℝ} (hlam : 0 < lam)
    (hden : ∀ ω : CosineParam, 0 < 1 + μ * lam * Real.sinc ((ω : ℝ) * lam))
    (hnum : ∀ (ω : CosineParam) {u : ℝ}, u ∈ Set.Icc 0 lam →
      0 ≤ lam⁻¹ + μ * Real.cos ((ω : ℝ) * u))
    (ω : CosineParam) {x : ℝ} (hx : x < 0) :
    cdf (densityMeasure (adversarialUniformDensity lam μ ω)) x = 0 := by
  have hf := isLebesgueDensity_adversarial_of_bounds hlam hden hnum ω
  let _ := hf.isProbabilityMeasure_densityMeasure
  rw [cdf_eq_real, densityMeasure_real_apply hf measurableSet_Iic]
  exact setIntegral_eq_zero_of_forall_eq_zero fun u hu ↦
    adversarialUniformDensity_of_notMem_Icc fun h ↦ by linarith [h.1, mem_Iic.mp hu]

private lemma cdf_adversarial_of_le {lam μ : ℝ} (hlam : 0 < lam)
    (hden : ∀ ω : CosineParam, 0 < 1 + μ * lam * Real.sinc ((ω : ℝ) * lam))
    (hnum : ∀ (ω : CosineParam) {u : ℝ}, u ∈ Set.Icc 0 lam →
      0 ≤ lam⁻¹ + μ * Real.cos ((ω : ℝ) * u))
    (ω : CosineParam) {x : ℝ} (hx : lam ≤ x) :
    cdf (densityMeasure (adversarialUniformDensity lam μ ω)) x = 1 := by
  have hf := isLebesgueDensity_adversarial_of_bounds hlam hden hnum ω
  let _ := hf.isProbabilityMeasure_densityMeasure
  rw [cdf_eq_real, densityMeasure_real_apply hf measurableSet_Iic,
    ← integral_indicator measurableSet_Iic]
  have hind : (Set.Iic x).indicator (adversarialUniformDensity lam μ ω) =
      adversarialUniformDensity lam μ ω := by
    ext u; by_cases hu : u ≤ x
    · exact Set.indicator_of_mem hu _
    · rw [Set.indicator_of_notMem hu,
        adversarialUniformDensity_of_notMem_Icc fun h ↦ hu (h.2.trans hx)]
  rw [hind, hf.integral_eq_one]

private lemma cosineDenom_pos (ω : CosineParam) :
    0 < 1 + (1 : ℝ) * 1 * Real.sinc ((ω : ℝ) * 1) := by
  simpa using one_add_sinc_pos ω.2

private lemma cosineNum_nonneg (ω : CosineParam) {u : ℝ} (_ : u ∈ Set.Icc (0 : ℝ) 1) :
    0 ≤ (1 : ℝ)⁻¹ + 1 * Real.cos ((ω : ℝ) * u) := by
  linarith [Real.neg_one_le_cos ((ω : ℝ) * u)]

/-- Every member `cosineDensity θ` is a Lebesgue probability density. -/
theorem isLebesgueDensity_cosineDensity (θ : CosineParam) :
    IsLebesgueDensity (cosineDensity θ) := by
  rw [← adversarialUniformDensity_one_one]
  exact isLebesgueDensity_adversarial_of_bounds zero_lt_one cosineDenom_pos cosineNum_nonneg θ

/-- `cosineDensity` is a measurable parametric Lebesgue probability density model on
`CosineParam`. -/
theorem isDensityModel_cosineDensity : IsDensityModel cosineDensity := by
  rw [isDensityModel_iff]; refine ⟨?_, isLebesgueDensity_cosineDensity⟩
  have heq : Function.uncurry cosineDensity =
      ((univ : Set CosineParam) ×ˢ Set.Icc (0 : ℝ) 1).indicator (fun p : CosineParam × ℝ ↦
        (1 + Real.cos ((p.1 : ℝ) * p.2)) / (1 + Real.sinc (p.1 : ℝ))) := by
    ext ⟨θ, x⟩; by_cases hx : x ∈ Set.Icc (0 : ℝ) 1 <;> simp [cosineDensity_def, hx]
  rw [heq]
  refine Measurable.indicator (Continuous.measurable ?_) (MeasurableSet.univ.prod measurableSet_Icc)
  exact (continuous_const.add (Real.continuous_cos.comp
    ((continuous_subtype_val.comp continuous_fst).mul continuous_snd))).div
    (continuous_const.add (Real.continuous_sinc.comp (continuous_subtype_val.comp continuous_fst)))
    fun p ↦ (one_add_sinc_pos p.1.2).ne'

/-- Exact cumulative distribution function of `cosineDensity θ` on `[0, 1]`:
`F_θ(x) = (x + x * Real.sinc(θ x)) / (1 + Real.sinc θ)`. -/
theorem cdf_cosineDensity_of_mem_Icc {θ : CosineParam} {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    cdf (densityMeasure (cosineDensity θ)) x =
      (x + x * Real.sinc ((θ : ℝ) * x)) / (1 + Real.sinc (θ : ℝ)) := by
  simpa [adversarialUniformDensity_one_one] using
    cdf_adversarial_of_mem_Icc_of_bounds zero_lt_one cosineDenom_pos cosineNum_nonneg θ hx

/-- Below `0`, the cumulative distribution function of `cosineDensity θ` vanishes. -/
theorem cdf_cosineDensity_of_lt_zero {θ : CosineParam} {x : ℝ} (hx : x < 0) :
    cdf (densityMeasure (cosineDensity θ)) x = 0 := by
  simpa [adversarialUniformDensity_one_one] using
    cdf_adversarial_of_lt_zero zero_lt_one cosineDenom_pos cosineNum_nonneg θ hx

/-- Above `1`, the cumulative distribution function of `cosineDensity θ` equals `1`. -/
theorem cdf_cosineDensity_of_one_le {θ : CosineParam} {x : ℝ} (hx : 1 ≤ x) :
    cdf (densityMeasure (cosineDensity θ)) x = 1 := by
  simpa [adversarialUniformDensity_one_one] using
    cdf_adversarial_of_le zero_lt_one cosineDenom_pos cosineNum_nonneg θ hx

/-- Exact `L²` inner product of any two cosine model densities `cosineDensity θ` and
`cosineDensity θ'`. -/
theorem integral_cosineDensity_mul_cosineDensity (θ θ' : CosineParam) :
    ∫ x, cosineDensity θ x * cosineDensity θ' x =
      (1 + Real.sinc (θ : ℝ) + Real.sinc (θ' : ℝ) +
        ((Real.sinc ((θ : ℝ) - (θ' : ℝ)) + Real.sinc ((θ : ℝ) + (θ' : ℝ))) / 2)) /
        ((1 + Real.sinc (θ : ℝ)) * (1 + Real.sinc (θ' : ℝ))) := by
  set a : ℝ := (θ : ℝ); set b : ℝ := (θ' : ℝ)
  have hind : (fun x ↦ cosineDensity θ x * cosineDensity θ' x) =
      (Set.Icc (0 : ℝ) 1).indicator (fun u ↦
        (1 + Real.cos (a * u) + Real.cos (b * u) +
          (Real.cos ((a - b) * u) + Real.cos ((a + b) * u)) / 2) /
          ((1 + Real.sinc a) * (1 + Real.sinc b))) := by
    ext u; by_cases hu : u ∈ Set.Icc (0 : ℝ) 1
    · rw [cosineDensity_of_mem_Icc hu, cosineDensity_of_mem_Icc hu, Set.indicator_of_mem hu,
        div_mul_div_comm]
      congr 1
      rw [show (a - b) * u = a * u - b * u by ring, show (a + b) * u = a * u + b * u by ring,
        Real.cos_sub, Real.cos_add]; ring
    · rw [cosineDensity_of_notMem_Icc hu, zero_mul, Set.indicator_of_notMem hu]
  rw [hind, integral_indicator measurableSet_Icc, MeasureTheory.integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_div]
  congr 1
  have hc (r : ℝ) : IntervalIntegrable (fun u ↦ Real.cos (r * u)) volume 0 1 :=
    (by fun_prop : Continuous fun u ↦ Real.cos (r * u)).intervalIntegrable 0 1
  rw [intervalIntegral.integral_add (((intervalIntegrable_const.add (hc a)).add (hc b)))
      (((hc (a - b)).add (hc (a + b))).div_const 2),
    intervalIntegral.integral_add (intervalIntegrable_const.add (hc a)) (hc b),
    intervalIntegral.integral_add intervalIntegrable_const (hc a), intervalIntegral.integral_div,
    intervalIntegral.integral_add (hc (a - b)) (hc (a + b)), intervalIntegral.integral_const]
  simp [intervalIntegral_cos_mul]

private lemma sinc_two_mul (t : ℝ) : Real.sinc (2 * t) = Real.sinc t * Real.cos t := by
  by_cases ht : t = 0
  · simp [ht]
  · rw [Real.sinc_of_ne_zero (mul_ne_zero two_ne_zero ht), Real.sinc_of_ne_zero ht,
      Real.sin_two_mul]
    ring

/-- Uniform `L²` norm bound `∫ x, cosineDensity θ x ^ 2 ≤ 19 / 10` for all `θ ∈ [0, ∞)`. -/
theorem integral_sq_cosineDensity_le (θ : CosineParam) :
    ∫ x, cosineDensity θ x ^ 2 ≤ 19 / 10 := by
  have heq : (fun x ↦ cosineDensity θ x ^ 2) = fun x ↦ cosineDensity θ x * cosineDensity θ x := by
    ext x; ring
  rw [heq, integral_cosineDensity_mul_cosineDensity]
  set t : ℝ := (θ : ℝ); have ht : 0 ≤ t := θ.2; set s : ℝ := Real.sinc t
  have hden_pos : 0 < (1 + s) * (1 + s) := mul_pos (one_add_sinc_pos ht) (one_add_sinc_pos ht)
  rw [sub_self, Real.sinc_zero, ← two_mul t, div_le_iff₀ hden_pos]
  rcases le_or_gt t π with hpi | hpi
  · have hs0 : 0 ≤ s := sinc_nonneg_of_mem_Icc ht hpi
    have hs2 : Real.sinc (2 * t) ≤ s := by rw [sinc_two_mul]; nlinarith [Real.cos_le_one t]
    nlinarith [sq_nonneg s]
  · rcases le_or_gt t 4 with ht4 | ht4
    · have hs_lb : -(43 : ℝ) / 200 ≤ s := by
        have hsin : Real.sin t = -Real.sin (t - π) := by rw [← Real.sin_add_pi (t - π)]; ring_nf
        rw [show s = Real.sin t / t from Real.sinc_of_ne_zero (by linarith [Real.pi_gt_three]),
          le_div_iff₀ (by linarith [Real.pi_gt_three])]
        linarith [Real.sin_le (by linarith : 0 ≤ t - π), Real.pi_gt_d2]
      have hs2_ub : Real.sinc (2 * t) ≤ 4 / 25 := by
        have h2t : 0 < 2 * t := by linarith [Real.pi_gt_three]
        have habs : |Real.sinc (2 * t)| ≤ (2 * t)⁻¹ := by
          simpa [abs_of_pos h2t] using abs_sinc_le_inv_abs h2t.ne'
        have hinv : (2 * t)⁻¹ ≤ 4 / 25 := by
          rw [inv_le_comm₀ h2t (by positivity)]; linarith [Real.pi_gt_d2]
        exact (le_abs_self _).trans (habs.trans hinv)
      nlinarith [sq_nonneg (s + 43 / 200)]
    · have ht_pos : 0 < t := by linarith
      have h2t_pos : 0 < 2 * t := by linarith
      have hs_lb : -(1 : ℝ) / 4 ≤ s := by
        have habs : |s| ≤ t⁻¹ := by
          simpa [s, abs_of_pos ht_pos] using abs_sinc_le_inv_abs ht_pos.ne'
        have hinv : t⁻¹ ≤ 1 / 4 := by rw [one_div]; exact inv_anti₀ (by positivity) ht4.le
        linarith [(abs_le.mp habs).1]
      have hs2_ub : Real.sinc (2 * t) ≤ 1 / 8 := by
        have habs : |Real.sinc (2 * t)| ≤ (2 * t)⁻¹ := by
          simpa [abs_of_pos h2t_pos] using abs_sinc_le_inv_abs h2t_pos.ne'
        have hinv : (2 * t)⁻¹ ≤ 1 / 8 := by
          rw [one_div]; exact inv_anti₀ (by positivity) (by linarith : (8 : ℝ) ≤ 2 * t)
        exact (le_abs_self _).trans (habs.trans hinv)
      nlinarith [sq_nonneg (s + 1 / 4)]

private lemma integrable_cosineDensity_mul (θ θ' : CosineParam) :
    Integrable (fun x ↦ cosineDensity θ x * cosineDensity θ' x) volume := by
  have hf := isLebesgueDensity_cosineDensity θ; have hg := isLebesgueDensity_cosineDensity θ'
  refine (hf.integrable.const_mul 3).mono' (hf.measurable.mul hg.measurable).aestronglyMeasurable
    (ae_of_all _ fun x ↦ ?_)
  rw [Real.norm_of_nonneg (mul_nonneg (cosineDensity_nonneg θ x) (cosineDensity_nonneg θ' x))]
  nlinarith [cosineDensity_nonneg θ x, cosineDensity_le_three θ' x]

/-- Uniform pairwise `L²` inner-product bound `∫ x, f_θ(x) f_{θ'}(x) ≤ 19 / 10` for all
`θ, θ' ∈ [0, ∞)`. -/
theorem integral_cosineDensity_mul_cosineDensity_le (θ θ' : CosineParam) :
    ∫ x, cosineDensity θ x * cosineDensity θ' x ≤ 19 / 10 := by
  have hlp (ϑ : CosineParam) : MemLp (cosineDensity ϑ) 2 volume :=
    (memLp_two_iff_integrable_sq
      (isLebesgueDensity_cosineDensity ϑ).measurable.aestronglyMeasurable).mpr
      ((integrable_cosineDensity_mul ϑ ϑ).congr (ae_of_all _ fun x ↦ by ring))
  have hcs := TauCeti.sq_integral_mul_le_integral_sq_mul_integral_sq (hlp θ) (hlp θ')
  have h1 := integral_sq_cosineDensity_le θ; have h2 := integral_sq_cosineDensity_le θ'
  have hnn1 : 0 ≤ ∫ x, cosineDensity θ x ^ 2 := integral_nonneg fun _ ↦ sq_nonneg _
  have hnn : 0 ≤ ∫ x, cosineDensity θ x * cosineDensity θ' x :=
    integral_nonneg fun x ↦ mul_nonneg (cosineDensity_nonneg θ x) (cosineDensity_nonneg θ' x)
  have hsq : (∫ x, cosineDensity θ x * cosineDensity θ' x) ^ 2 ≤ (19 / 10 : ℝ) ^ 2 := by nlinarith
  nlinarith [Real.sqrt_le_sqrt hsq, Real.sqrt_sq hnn,
    Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 19 / 10)]

/-! ### 2. Uniform Lipschitz bounds and Hellinger–Euclidean upper bound -/

private noncomputable def sincDeriv (t : ℝ) : ℝ :=
  if t = 0 then 0 else (t * Real.cos t - Real.sin t) / t ^ 2

private lemma hasDerivAt_sinc (t : ℝ) : HasDerivAt Real.sinc (sincDeriv t) t := by
  by_cases ht : t = 0
  · subst ht
    rw [hasDerivAt_iff_tendsto_slope, show sincDeriv 0 = 0 by simp [sincDeriv],
      tendsto_zero_iff_norm_tendsto_zero]
    have hlim : Tendsto (fun u : ℝ ↦ |u| / 6) (𝓝[≠] 0) (𝓝 0) := by
      simpa using ((continuous_abs.tendsto (0 : ℝ)).div_const 6).mono_left nhdsWithin_le_nhds
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hlim
    filter_upwards [self_mem_nhdsWithin] with u hu
    have hu0 : u ≠ 0 := hu
    rw [slope_def_field, sub_zero, Real.sinc_zero, Real.sinc_of_ne_zero hu0, Real.norm_eq_abs,
      show (Real.sin u / u - 1) / u = (Real.sin u - u) / u ^ 2 by field_simp [hu0],
      abs_div, abs_sub_comm, abs_pow, div_le_iff₀ (sq_pos_of_pos (abs_pos.mpr hu0))]
    calc |u - Real.sin u| ≤ |u| ^ 3 / 6 := Real.abs_sub_sin_le u
      _ = |u| / 6 * |u| ^ 2 := by ring
  · rw [sincDeriv, ite_eq_right ht]
    have hd : HasDerivAt (fun u ↦ Real.sin u / u) ((t * Real.cos t - Real.sin t) / t ^ 2) t := by
      convert (Real.hasDerivAt_sin t).div (hasDerivAt_id' t) ht using 1; ring
    exact hd.congr_of_eventuallyEq
      (by filter_upwards [isOpen_ne.mem_nhds ht] with u hu using Real.sinc_of_ne_zero hu)

private lemma sq_sincDeriv_le_of_pos {t : ℝ} (ht : 0 < t) :
    sincDeriv t ^ 2 ≤ (t ^ 2 + 1) / t ^ 4 := by
  rw [sincDeriv, ite_eq_right ht.ne', div_pow, ← pow_mul]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  nlinarith [Real.sin_sq_add_cos_sq t, sq_nonneg (t * Real.sin t + Real.cos t)]

private lemma abs_sincDeriv_le_half_of_nonneg {t : ℝ} (ht : 0 ≤ t) :
    |sincDeriv t| ≤ t / 2 := by
  rcases ht.eq_or_lt with rfl | ht_pos
  · simp [sincDeriv]
  · rw [sincDeriv, ite_eq_right ht_pos.ne', abs_div, abs_of_pos (sq_pos_of_pos ht_pos),
      div_le_iff₀ (sq_pos_of_pos ht_pos), abs_le]
    have h1 := Real.sin_le ht; have h2 := Real.sin_ge_sub_cube ht
    have h3 := Real.cos_le_one t; have h4 : 1 - t ^ 2 / 2 ≤ Real.cos t :=
      Real.one_sub_sq_div_two_le_cos
    constructor <;> nlinarith

private noncomputable def sqrtCosineAux (x t : ℝ) : ℝ :=
  √2 * Real.cos (t * x / 2) / √(1 + Real.sinc t)

private lemma abs_sqrtCosineAux_eq {θ : CosineParam} {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    |sqrtCosineAux x (θ : ℝ)| = √(cosineDensity θ x) := by
  rw [cosineDensity_of_mem_Icc hx, Real.sqrt_div (by linarith [Real.neg_one_le_cos ((θ : ℝ) * x)]),
    sqrtCosineAux, abs_div, abs_mul, abs_of_nonneg (Real.sqrt_nonneg 2),
    abs_of_nonneg (Real.sqrt_nonneg _)]
  congr 1
  have hcos : 1 + Real.cos ((θ : ℝ) * x) = 2 * Real.cos ((θ : ℝ) * x / 2) ^ 2 := by
    have h2 := Real.cos_two_mul ((θ : ℝ) * x / 2); ring_nf at h2 ⊢; linarith
  rw [hcos, Real.sqrt_mul zero_le_two, Real.sqrt_sq_eq_abs]

private lemma norm_deriv_sqrtCosineAux_le_one {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1)
    {t : ℝ} (ht : 0 ≤ t) :
    ∃ d : ℝ, HasDerivAt (sqrtCosineAux x) d t ∧ |d| ≤ 1 := by
  have hs_pos : 0 < 1 + Real.sinc t := one_add_sinc_pos ht
  have hnum : HasDerivAt (fun u ↦ √2 * Real.cos (u * x / 2))
      (-(√2 * (x / 2) * Real.sin (t * x / 2))) t := by
    have hlin : HasDerivAt (fun u ↦ u * x / 2) (x / 2) t := by
      simpa using ((hasDerivAt_id' t).mul_const x).div_const 2
    convert (hlin.cos).const_mul √2 using 1; ring
  have hden : HasDerivAt (fun u ↦ √(1 + Real.sinc u))
      (sincDeriv t / (2 * √(1 + Real.sinc t))) t :=
    ((hasDerivAt_sinc t).const_add 1).sqrt hs_pos.ne'
  refine ⟨_, hnum.div hden (Real.sqrt_ne_zero'.mpr hs_pos), ?_⟩
  set α : ℝ := t * x / 2
  set A : ℝ := x / √(1 + Real.sinc t)
  set B : ℝ := sincDeriv t / (√(1 + Real.sinc t) * (1 + Real.sinc t))
  have hd_eq : (-(√2 * (x / 2) * Real.sin α) * √(1 + Real.sinc t) -
      √2 * Real.cos α * (sincDeriv t / (2 * √(1 + Real.sinc t)))) / √(1 + Real.sinc t) ^ 2 =
      -(√2 / 2) * (A * Real.sin α + B * Real.cos α) := by
    have hsq : √(1 + Real.sinc t) ^ 2 = 1 + Real.sinc t := Real.sq_sqrt hs_pos.le
    have hsr_ne : √(1 + Real.sinc t) ≠ 0 := Real.sqrt_ne_zero'.mpr hs_pos
    rw [hsq]; dsimp [A, B]; field_simp [hs_pos.ne', hsr_ne]; rw [hsq]; ring
  rw [hd_eq]
  have hsq_le : (-(√2 / 2) * (A * Real.sin α + B * Real.cos α)) ^ 2 ≤ 1 := by
    have hcs : (A * Real.sin α + B * Real.cos α) ^ 2 ≤ A ^ 2 + B ^ 2 := by
      nlinarith [Real.sin_sq_add_cos_sq α, sq_nonneg (A * Real.cos α - B * Real.sin α)]
    have hhalf : (-(√2 / 2) * (A * Real.sin α + B * Real.cos α)) ^ 2 =
        (A * Real.sin α + B * Real.cos α) ^ 2 / 2 := by
      rw [mul_pow, neg_sq, div_pow, Real.sq_sqrt zero_le_two]; ring
    have hA2 : A ^ 2 ≤ 1 / (1 + Real.sinc t) := by
      dsimp [A]; rw [div_pow, Real.sq_sqrt hs_pos.le]
      exact div_le_div_of_nonneg_right (by nlinarith [hx.1, hx.2]) hs_pos.le
    have hB2 : B ^ 2 = sincDeriv t ^ 2 / (1 + Real.sinc t) ^ 3 := by
      dsimp [B]; rw [div_pow, mul_pow, Real.sq_sqrt hs_pos.le]; ring
    suffices hphi : 1 / (1 + Real.sinc t) + sincDeriv t ^ 2 / (1 + Real.sinc t) ^ 3 ≤ 2 by linarith
    rcases le_or_gt t π with hpi | hpi
    · have hs1 : 1 ≤ 1 + Real.sinc t := by linarith [sinc_nonneg_of_mem_Icc ht hpi]
      have hd1 : sincDeriv t ^ 2 ≤ 1 := by
        rcases le_or_gt t 2 with ht2 | ht2
        · have hle1 : |sincDeriv t| ≤ 1 := by linarith [abs_sincDeriv_le_half_of_nonneg ht]
          simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hle1 2
        · refine (sq_sincDeriv_le_of_pos (by positivity)).trans ?_
          rw [div_le_one (by positivity)]; nlinarith [sq_nonneg (t ^ 2 - 2)]
      have hterm1 : 1 / (1 + Real.sinc t) ≤ 1 := div_le_one_of_le₀ hs1 hs_pos.le
      have hterm2 : sincDeriv t ^ 2 / (1 + Real.sinc t) ^ 3 ≤ 1 :=
        div_le_one_of_le₀ (hd1.trans (by nlinarith [sq_nonneg (1 + Real.sinc t - 1)]))
          (by positivity)
      linarith
    · have ht3 : 3 < t := Real.pi_gt_three.trans hpi
      have hs23 : (2 : ℝ) / 3 ≤ 1 + Real.sinc t := two_thirds_le_one_add_sinc ht
      have hd81 : sincDeriv t ^ 2 ≤ 10 / 81 := by
        refine (sq_sincDeriv_le_of_pos (by positivity)).trans ?_
        rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith [sq_nonneg (t - 3)]
      have hterm1 : 1 / (1 + Real.sinc t) ≤ 3 / 2 := by
        rw [div_le_div_iff₀ hs_pos (by positivity)]; linarith
      have hterm2 : sincDeriv t ^ 2 / (1 + Real.sinc t) ^ 3 ≤ 5 / 12 := by
        have hcube : (8 : ℝ) / 27 ≤ (1 + Real.sinc t) ^ 3 := by
          nlinarith [sq_nonneg (1 + Real.sinc t - 2 / 3)]
        rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
      linarith
  exact abs_le_one_iff_mul_self_le_one.mpr (by simpa [sq] using hsq_le)

/-- Uniform `1`-Lipschitz continuity of `θ ↦ √(cosineDensity θ x)` across all `x ∈ ℝ` and
`θ, θ' ∈ [0, ∞)`. -/
theorem abs_sqrt_cosineDensity_sub_le (θ θ' : CosineParam) (x : ℝ) :
    |√(cosineDensity θ x) - √(cosineDensity θ' x)| ≤ |(θ : ℝ) - (θ' : ℝ)| := by
  by_cases hx : x ∈ Set.Icc (0 : ℝ) 1
  · rw [← abs_sqrtCosineAux_eq hx, ← abs_sqrtCosineAux_eq hx]
    refine (abs_abs_sub_abs_le _ _).trans ?_
    classical
    let f' : ℝ → ℝ := fun t ↦
      if ht : 0 ≤ t then (norm_deriv_sqrtCosineAux_le_one hx ht).choose else 0
    have hfeq {t : ℝ} (ht0 : 0 ≤ t) :
        f' t = (norm_deriv_sqrtCosineAux_le_one hx ht0).choose := by
      dsimp only [f']; split_ifs; rfl
    have hf' : ∀ t ∈ Set.Ici (0 : ℝ), HasDerivWithinAt (sqrtCosineAux x) (f' t) (Set.Ici 0) t :=
      fun t ht ↦ hfeq ht ▸ (norm_deriv_sqrtCosineAux_le_one hx ht).choose_spec.1.hasDerivWithinAt
    have hnorm : ∀ t ∈ Set.Ici (0 : ℝ), ‖f' t‖ ≤ (1 : ℝ) := fun t ht ↦ by
      rw [hfeq ht, Real.norm_eq_abs]; exact (norm_deriv_sqrtCosineAux_le_one hx ht).choose_spec.2
    simpa [Real.norm_eq_abs, one_mul] using
      (convex_Ici (0 : ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le hf' hnorm θ'.2 θ.2
  · simp [cosineDensity_of_notMem_Icc hx]

/-- Uniform `2√3`-Lipschitz continuity of `θ ↦ cosineDensity θ x` across all `x ∈ ℝ` and
`θ, θ' ∈ [0, ∞)`. -/
theorem abs_cosineDensity_sub_le (θ θ' : CosineParam) (x : ℝ) :
    |cosineDensity θ x - cosineDensity θ' x| ≤ 2 * √3 * |(θ : ℝ) - (θ' : ℝ)| := by
  have ha : √(cosineDensity θ x) ≤ √3 := Real.sqrt_le_sqrt (cosineDensity_le_three θ x)
  have hb : √(cosineDensity θ' x) ≤ √3 := Real.sqrt_le_sqrt (cosineDensity_le_three θ' x)
  have hprod : cosineDensity θ x - cosineDensity θ' x =
      (√(cosineDensity θ x) - √(cosineDensity θ' x)) *
        (√(cosineDensity θ x) + √(cosineDensity θ' x)) := by
    conv_lhs => rw [← Real.sq_sqrt (cosineDensity_nonneg θ x),
      ← Real.sq_sqrt (cosineDensity_nonneg θ' x)]
    ring
  rw [hprod, abs_mul, abs_of_nonneg (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))]
  calc |√(cosineDensity θ x) - √(cosineDensity θ' x)| *
        (√(cosineDensity θ x) + √(cosineDensity θ' x))
      ≤ |(θ : ℝ) - (θ' : ℝ)| * (2 * √3) := mul_le_mul (abs_sqrt_cosineDensity_sub_le θ θ' x)
          (by linarith) (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) (abs_nonneg _)
    _ = 2 * √3 * |(θ : ℝ) - (θ' : ℝ)| := by ring

/-- Hellinger–Euclidean upper bound `d_h(f_θ, f_{θ'}) ≤ min √2 |θ - θ'|` on `CosineParam`. -/
theorem densityHellingerDist_cosineDensity_le (θ θ' : CosineParam) :
    densityHellingerDist (cosineDensity θ) (cosineDensity θ') ≤
      min √2 |(θ : ℝ) - (θ' : ℝ)| := by
  refine le_min
    (densityHellingerDist_le_sqrt_two (isLebesgueDensity_cosineDensity θ)
      (isLebesgueDensity_cosineDensity θ')) ?_
  have hsq : densityHellingerDist (cosineDensity θ) (cosineDensity θ') ^ 2 ≤
      |(θ : ℝ) - (θ' : ℝ)| ^ 2 := by
    rw [sq_densityHellingerDist_eq_integral (isLebesgueDensity_cosineDensity θ)
      (isLebesgueDensity_cosineDensity θ')]
    have hdom : ∀ x, (√(cosineDensity θ x) - √(cosineDensity θ' x)) ^ 2 ≤
        (Set.Icc (0 : ℝ) 1).indicator (fun _ ↦ |(θ : ℝ) - (θ' : ℝ)| ^ 2) x := fun x ↦ by
      by_cases hx : x ∈ Set.Icc (0 : ℝ) 1
      · rw [Set.indicator_of_mem hx, ← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (abs_sqrt_cosineDensity_sub_le θ θ' x) 2
      · simp [cosineDensity_of_notMem_Icc hx, hx]
    have hint_dom : Integrable
        ((Set.Icc (0 : ℝ) 1).indicator (fun _ ↦ |(θ : ℝ) - (θ' : ℝ)| ^ 2)) volume :=
      (integrable_indicator_iff measurableSet_Icc).mpr (integrableOn_const (hs := by simp))
    have hint_lhs : Integrable
        (fun x ↦ (√(cosineDensity θ x) - √(cosineDensity θ' x)) ^ 2) volume :=
      hint_dom.mono' (((isLebesgueDensity_cosineDensity θ).measurable.sqrt.sub
        (isLebesgueDensity_cosineDensity θ').measurable.sqrt).pow_const 2).aestronglyMeasurable
        (ae_of_all _ fun x ↦ by rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hdom x)
    refine (integral_mono hint_lhs hint_dom hdom).trans_eq ?_
    rw [integral_indicator measurableSet_Icc, setIntegral_const,
      Real.volume_real_Icc_of_le zero_le_one]; ring
  have h1 := Real.sqrt_le_sqrt hsq
  rwa [Real.sqrt_sq (densityHellingerDist_nonneg _ _), Real.sqrt_sq (abs_nonneg _)] at h1

/-! ### 3. Shared asymptotic infrastructure for oscillatory families -/

private lemma tendsto_weakDist_densityMeasure_zero_of_tendsto_cdf
    {fs : ℕ → ℝ → ℝ} {g : ℝ → ℝ}
    (hfs : ∀ j, IsLebesgueDensity (fs j)) (hg : IsLebesgueDensity g)
    (hcdf : ∀ x : ℝ, Tendsto (fun j ↦ cdf (densityMeasure (fs j)) x) atTop
      (𝓝 (cdf (densityMeasure g) x))) :
    Tendsto (fun j ↦ weakDist (densityMeasure (fs j)) (densityMeasure g)) atTop (𝓝 0) := by
  let _ : NullSingletonClass (densityProbMeasure hg : Measure ℝ) := by
    rw [coe_densityProbMeasure]; exact hg.noAtoms_densityMeasure
  have hcdf' : ∀ x : ℝ, Tendsto (fun j ↦ cdf (densityProbMeasure (hfs j) : Measure ℝ) x) atTop
      (𝓝 (cdf (densityProbMeasure hg : Measure ℝ) x)) := by
    simpa only [coe_densityProbMeasure] using hcdf
  have hprob : Tendsto (fun j ↦ densityProbMeasure (hfs j)) atTop (𝓝 (densityProbMeasure hg)) :=
    (MeasureTheory.ProbabilityMeasure.tendsto_iff_tendsto_cdf
      (μs := fun j ↦ densityProbMeasure (hfs j)) (μ := densityProbMeasure hg)).mpr hcdf'
  simpa only [coe_densityProbMeasure] using
    (tendsto_weakDist_zero_iff_tendsto_probabilityMeasure
      (Ps := fun j ↦ densityProbMeasure (hfs j)) (P := densityProbMeasure hg)).mpr hprob

private lemma densityMeasure_eq_of_tendsto_weakDist_zero {fs : ℕ → ℝ → ℝ} {g₁ g₂ : ℝ → ℝ}
    (hfs : ∀ j, IsLebesgueDensity (fs j)) (hg₁ : IsLebesgueDensity g₁)
    (hg₂ : IsLebesgueDensity g₂)
    (h₁ : Tendsto (fun j ↦ weakDist (densityMeasure (fs j)) (densityMeasure g₁)) atTop (𝓝 0))
    (h₂ : Tendsto (fun j ↦ weakDist (densityMeasure (fs j)) (densityMeasure g₂)) atTop (𝓝 0)) :
    densityMeasure g₁ = densityMeasure g₂ := by
  have hp₁ := (tendsto_weakDist_zero_iff_tendsto_probabilityMeasure
    (Ps := fun j ↦ densityProbMeasure (hfs j)) (P := densityProbMeasure hg₁)).mp
    (by simpa only [coe_densityProbMeasure] using h₁)
  have hp₂ := (tendsto_weakDist_zero_iff_tendsto_probabilityMeasure
    (Ps := fun j ↦ densityProbMeasure (hfs j)) (P := densityProbMeasure hg₂)).mp
    (by simpa only [coe_densityProbMeasure] using h₂)
  simpa only [coe_densityProbMeasure] using
    congrArg (fun P : ProbabilityMeasure ℝ ↦ (P : Measure ℝ)) (tendsto_nhds_unique hp₁ hp₂)

private lemma tendsto_weakDist_adversarial_zero_of_bounds {lam μ : ℝ} (hlam : 0 < lam)
    (hden : ∀ ω : CosineParam, 0 < 1 + μ * lam * Real.sinc ((ω : ℝ) * lam))
    (hnum : ∀ (ω : CosineParam) {u : ℝ}, u ∈ Set.Icc 0 lam →
      0 ≤ lam⁻¹ + μ * Real.cos ((ω : ℝ) * u))
    {ωs : ℕ → CosineParam} (hωs : Tendsto (fun j ↦ (ωs j : ℝ)) atTop atTop) :
    Tendsto (fun j ↦ weakDist
      (densityMeasure (adversarialUniformDensity lam μ (ωs j)))
      (densityMeasure (adversarialUniformDensity lam μ ⟨0, le_rfl⟩))) atTop (𝓝 0) := by
  have hf := isLebesgueDensity_adversarial_of_bounds hlam hden hnum
  refine tendsto_weakDist_densityMeasure_zero_of_tendsto_cdf
    (fun j ↦ hf (ωs j)) (hf ⟨0, le_rfl⟩) fun x ↦ ?_
  rcases lt_trichotomy x 0 with hx0 | rfl | hx_pos
  · simp_rw [cdf_adversarial_of_lt_zero hlam hden hnum _ hx0]; exact tendsto_const_nhds
  · simp_rw [cdf_adversarial_of_mem_Icc_of_bounds hlam hden hnum _ ⟨le_rfl, hlam.le⟩,
      zero_div, mul_zero, zero_mul, add_zero, zero_div]
    exact tendsto_const_nhds
  · rcases le_or_gt x lam with hxlam | hxlam
    · simp_rw [cdf_adversarial_of_mem_Icc_of_bounds hlam hden hnum _ ⟨hx_pos.le, hxlam⟩]
      have hden0 : 0 < 1 + μ * lam := by simpa using hden ⟨0, le_rfl⟩
      have h0_val : (x / lam + μ * x * Real.sinc (((⟨0, le_rfl⟩ : CosineParam) : ℝ) * x)) /
          (1 + μ * lam * Real.sinc (((⟨0, le_rfl⟩ : CosineParam) : ℝ) * lam)) = x / lam := by
        simp only [zero_mul, Real.sinc_zero, mul_one]
        rw [div_eq_iff hden0.ne']; field_simp [hlam.ne']
      rw [h0_val]
      have hs1 := tendsto_sinc_atTop.comp (hωs.atTop_mul_const hx_pos)
      have hs2 := tendsto_sinc_atTop.comp (hωs.atTop_mul_const hlam)
      have hn : Tendsto (fun j ↦ x / lam + μ * x * Real.sinc ((ωs j : ℝ) * x))
          atTop (𝓝 (x / lam)) := by
        simpa [Function.comp_def, mul_assoc] using tendsto_const_nhds.add (hs1.const_mul (μ * x))
      have hd : Tendsto (fun j ↦ 1 + μ * lam * Real.sinc ((ωs j : ℝ) * lam)) atTop (𝓝 1) := by
        simpa [Function.comp_def, mul_assoc] using tendsto_const_nhds.add (hs2.const_mul (μ * lam))
      convert hn.div hd one_ne_zero using 2; rw [div_one]
    · simp_rw [cdf_adversarial_of_le hlam hden hnum _ hxlam.le]; exact tendsto_const_nhds

private lemma not_exists_tendsto_hellinger_adversarial_of_bounds {lam μ : ℝ}
    (hlam : 0 < lam) (hμ_pos : 0 < μ)
    (hden : ∀ ω : CosineParam, 0 < 1 + μ * lam * Real.sinc ((ω : ℝ) * lam))
    (hnum : ∀ (ω : CosineParam) {u : ℝ}, u ∈ Set.Icc 0 lam →
      0 ≤ lam⁻¹ + μ * Real.cos ((ω : ℝ) * u))
    {ωs : ℕ → CosineParam} (hωs : Tendsto (fun j ↦ (ωs j : ℝ)) atTop atTop) :
    ¬ ∃ g : ℝ → ℝ, IsLebesgueDensity g ∧
      Tendsto (fun j ↦ densityHellingerDist (adversarialUniformDensity lam μ (ωs j)) g)
        atTop (𝓝 0) := by
  rintro ⟨g, hg, hdh⟩
  let ω₀ : CosineParam := ⟨0, le_rfl⟩
  let f : ℕ → ℝ → ℝ := fun j ↦ adversarialUniformDensity lam μ (ωs j)
  let f₀ : ℝ → ℝ := adversarialUniformDensity lam μ ω₀
  have hf := isLebesgueDensity_adversarial_of_bounds hlam hden hnum
  have hf₀ : IsLebesgueDensity f₀ := hf ω₀
  have hfs : ∀ j, IsLebesgueDensity (f j) := fun j ↦ hf (ωs j)
  have hden0 : 0 < 1 + μ * lam := by simpa [ω₀] using hden ω₀
  have hmeas_eq := densityMeasure_eq_of_tendsto_weakDist_zero hfs hg hf₀
    (tendsto_weakDist_zero_of_tendsto_densityHellingerDist_zero hfs hg hdh)
    (tendsto_weakDist_adversarial_zero_of_bounds hlam hden hnum hωs)
  have hdh_0 : Tendsto (fun j ↦ densityHellingerDist (f j) f₀) atTop (𝓝 0) :=
    hdh.congr fun j ↦ by rw [densityHellingerDist_def, densityHellingerDist_def, hmeas_eq]
  have hl1 : Tendsto (fun j ↦ ∫ x, |f j x - f₀ x|) atTop (𝓝 0) :=
    (tendsto_densityHellingerDist_zero_iff_tendsto_l1 hfs hf₀).mp hdh_0
  let C : ℕ → ℝ := fun j ↦ ∫ u in (0 : ℝ)..lam, (f j u - f₀ u) * Real.cos ((ωs j : ℝ) * u)
  have hC_le : ∀ j, |C j| ≤ ∫ x, |f j x - f₀ x| := fun j ↦ by
    have hint_diff := (hfs j).integrable.sub hf₀.integrable
    dsimp [C]; rw [intervalIntegral.integral_of_le hlam.le]
    calc |∫ u in Set.Ioc 0 lam, (f j u - f₀ u) * Real.cos ((ωs j : ℝ) * u)|
        ≤ ∫ u in Set.Ioc 0 lam, |(f j u - f₀ u) * Real.cos ((ωs j : ℝ) * u)| :=
          abs_integral_le_integral_abs
      _ ≤ ∫ u in Set.Ioc 0 lam, |f j u - f₀ u| := by
          refine setIntegral_mono_on ?_ hint_diff.abs.integrableOn measurableSet_Ioc fun u _ ↦ ?_
          · refine hint_diff.abs.integrableOn.mono'
              ((((hfs j).measurable.sub hf₀.measurable).mul
                (by fun_prop : Measurable fun u ↦ Real.cos ((ωs j : ℝ) * u))).norm
                |>.aestronglyMeasurable) (ae_of_all _ fun u ↦ ?_)
            rw [Real.norm_eq_abs, abs_abs, abs_mul]
            exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)
          · rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)
      _ ≤ ∫ x, |f j x - f₀ x| :=
          setIntegral_le_integral hint_diff.abs (ae_of_all _ fun _ ↦ abs_nonneg _)
  have hC_zero : Tendsto C atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr
      (squeeze_zero (fun _ ↦ norm_nonneg _) (fun j ↦ by simpa [Real.norm_eq_abs] using hC_le j) hl1)
  have hC_eval : ∀ j, C j =
      (Real.sinc ((ωs j : ℝ) * lam) + μ * (lam + lam * Real.sinc (2 * (ωs j : ℝ) * lam)) / 2) /
        (1 + μ * lam * Real.sinc ((ωs j : ℝ) * lam)) - Real.sinc ((ωs j : ℝ) * lam) := fun j ↦ by
    set w : ℝ := (ωs j : ℝ); set D : ℝ := 1 + μ * lam * Real.sinc (w * lam)
    have hcongr : EqOn (fun u ↦ (f j u - f₀ u) * Real.cos (w * u))
        (fun u ↦ (lam⁻¹ * Real.cos (w * u) + μ * ((1 + Real.cos (2 * w * u)) / 2)) / D -
          lam⁻¹ * Real.cos (w * u)) (Set.uIcc 0 lam) := fun u hu ↦ by
      rw [Set.uIcc_of_le hlam.le] at hu; dsimp only [f, f₀]
      rw [adversarialUniformDensity_of_mem_Icc hu,
        adversarialUniformDensity_zero_of_pos hlam hden0, Set.indicator_of_mem hu]
      have h2 : Real.cos (w * u) * Real.cos (w * u) = (1 + Real.cos (2 * w * u)) / 2 := by
        have hc2 := Real.cos_two_mul (w * u); ring_nf at hc2 ⊢; linarith
      dsimp [D]; rw [sub_mul, div_mul_eq_mul_div, add_mul, mul_assoc μ, h2]
    dsimp [C]; rw [intervalIntegral.integral_congr hcongr]
    have hc1 : IntervalIntegrable (fun u ↦ lam⁻¹ * Real.cos (w * u)) volume 0 lam :=
      (by fun_prop : Continuous fun u ↦ lam⁻¹ * Real.cos (w * u)).intervalIntegrable 0 lam
    have hc2 : IntervalIntegrable (fun u ↦ μ * ((1 + Real.cos (2 * w * u)) / 2)) volume 0 lam :=
      (by fun_prop : Continuous fun u ↦ μ * ((1 + Real.cos (2 * w * u)) / 2)).intervalIntegrable
        0 lam
    rw [intervalIntegral.integral_sub ((hc1.add hc2).div_const D) hc1,
      intervalIntegral.integral_div, intervalIntegral.integral_add hc1 hc2,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_div, intervalIntegral_one_add_cos_mul (2 * w) lam,
      intervalIntegral_cos_mul w 0 lam]
    simp only [mul_zero, zero_mul, sub_zero]
    rw [← mul_assoc lam⁻¹, inv_mul_cancel₀ hlam.ne', one_mul, mul_div_assoc]
  have hC_pos : Tendsto C atTop (𝓝 (μ * lam / 2)) := by
    rw [funext hC_eval]
    have hs1 : Tendsto (fun j ↦ Real.sinc ((ωs j : ℝ) * lam)) atTop (𝓝 0) :=
      tendsto_sinc_atTop.comp (hωs.atTop_mul_const hlam)
    have hs2 : Tendsto (fun j ↦ Real.sinc (2 * (ωs j : ℝ) * lam)) atTop (𝓝 0) :=
      tendsto_sinc_atTop.comp ((hωs.const_mul_atTop zero_lt_two).atTop_mul_const hlam)
    have hn : Tendsto (fun j ↦ Real.sinc ((ωs j : ℝ) * lam) +
        μ * (lam + lam * Real.sinc (2 * (ωs j : ℝ) * lam)) / 2) atTop (𝓝 (μ * lam / 2)) := by
      simpa using hs1.add (((tendsto_const_nhds (x := lam)).add
        (hs2.const_mul lam)).const_mul μ |>.div_const 2)
    have hd : Tendsto (fun j ↦ 1 + μ * lam * Real.sinc ((ωs j : ℝ) * lam)) atTop (𝓝 1) := by
      simpa [mul_assoc] using (tendsto_const_nhds (x := (1 : ℝ))).add (hs1.const_mul (μ * lam))
    simpa using (hn.div hd one_ne_zero).sub hs1
  have heq := tendsto_nhds_unique hC_zero hC_pos
  nlinarith

private lemma not_isSeqIdentifiableAt_zero_of_weakDist {f : CosineParam → ℝ → ℝ}
    (hw : Tendsto (fun j : ℕ ↦ weakDist (densityMeasure (f ⟨(j : ℝ), Nat.cast_nonneg j⟩))
      (densityMeasure (f ⟨0, le_rfl⟩))) atTop (𝓝 0)) :
    ¬ IsSeqIdentifiableAt f ⟨0, le_rfl⟩ := by
  rw [isSeqIdentifiableAt_iff]; intro hseq
  have hd := hseq (fun j : ℕ ↦ ⟨(j : ℝ), Nat.cast_nonneg j⟩) hw
  have hdist : (fun j : ℕ ↦ dist (⟨(j : ℝ), Nat.cast_nonneg j⟩ : CosineParam) ⟨0, le_rfl⟩) =
      fun j : ℕ ↦ (j : ℝ) := by ext j; simp [Subtype.dist_eq]
  rw [hdist] at hd
  exact not_tendsto_nhds_of_tendsto_atTop tendsto_natCast_atTop_atTop 0 hd

/-! ### 4. Cosine model properties: identifiability, asymptotics, equivalence, and KLS -/

private lemma hasDerivAt_cdfFormula (θ : CosineParam) (x : ℝ) :
    HasDerivAt (fun u ↦ (u + u * Real.sinc ((θ : ℝ) * u)) / (1 + Real.sinc (θ : ℝ)))
      ((1 + Real.cos ((θ : ℝ) * x)) / (1 + Real.sinc (θ : ℝ))) x :=
  ((hasDerivAt_id' x).add (hasDerivAt_mul_sinc_mul (θ : ℝ) x)).div_const _

/-- Global identifiability of the oscillatory cosine density model on `CosineParam`. -/
theorem isIdentifiable_cosineDensity : IsIdentifiable cosineDensity := by
  rw [isIdentifiable_iff]; intro θ_star; rw [isIdentifiableAt_iff]; intro θ hne hmeas; apply hne
  have hθ0 : 0 ≤ (θ : ℝ) := θ.2; have hθs0 : 0 ≤ (θ_star : ℝ) := θ_star.2
  have hcdf_eq : ∀ x ∈ Set.Icc (0 : ℝ) 1,
      (x + x * Real.sinc ((θ : ℝ) * x)) / (1 + Real.sinc (θ : ℝ)) =
        (x + x * Real.sinc ((θ_star : ℝ) * x)) / (1 + Real.sinc (θ_star : ℝ)) := fun x hx ↦ by
    rw [← cdf_cosineDensity_of_mem_Icc hx, ← cdf_cosineDensity_of_mem_Icc hx, hmeas]
  have hdens_Ioo : ∀ x ∈ Set.Ioo (0 : ℝ) 1,
      (1 + Real.cos ((θ : ℝ) * x)) / (1 + Real.sinc (θ : ℝ)) =
        (1 + Real.cos ((θ_star : ℝ) * x)) / (1 + Real.sinc (θ_star : ℝ)) := fun x hx ↦ by
    have hev : (fun u ↦ (u + u * Real.sinc ((θ : ℝ) * u)) / (1 + Real.sinc (θ : ℝ))) =ᶠ[𝓝 x]
        fun u ↦ (u + u * Real.sinc ((θ_star : ℝ) * u)) / (1 + Real.sinc (θ_star : ℝ)) := by
      filter_upwards [Icc_mem_nhds hx.1 hx.2] with u hu using hcdf_eq u hu
    rw [← (hasDerivAt_cdfFormula θ x).deriv, ← (hasDerivAt_cdfFormula θ_star x).deriv,
      hev.deriv_eq]
  have hnorm_eq : 1 + Real.sinc (θ : ℝ) = 1 + Real.sinc (θ_star : ℝ) := by
    let xs : ℕ → ℝ := fun k ↦ ((k : ℝ) + 2)⁻¹
    have hxs_mem : ∀ k, xs k ∈ Set.Ioo (0 : ℝ) 1 := fun k ↦
      ⟨by positivity, inv_lt_one_of_one_lt₀ (by linarith [Nat.cast_nonneg (α := ℝ) k])⟩
    have hxs_zero : Tendsto xs atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have hlim (ϑ : CosineParam) :
        Tendsto (fun k ↦ (1 + Real.cos ((ϑ : ℝ) * xs k)) / (1 + Real.sinc (ϑ : ℝ))) atTop
          (𝓝 (2 / (1 + Real.sinc (ϑ : ℝ)))) := by
      have hc : Continuous (fun u : ℝ ↦
          (1 + Real.cos ((ϑ : ℝ) * u)) / (1 + Real.sinc (ϑ : ℝ))) := by fun_prop
      simpa only [Function.comp_def, mul_zero, Real.cos_zero, one_add_one_eq_two] using
        (hc.tendsto 0).comp hxs_zero
    have heq_lim : 2 / (1 + Real.sinc (θ : ℝ)) = 2 / (1 + Real.sinc (θ_star : ℝ)) :=
      tendsto_nhds_unique (hlim θ)
        ((hlim θ_star).congr fun k ↦ (hdens_Ioo (xs k) (hxs_mem k)).symm)
    have hpos1 := one_add_sinc_pos hθ0; have hpos2 := one_add_sinc_pos hθs0
    field_simp [hpos1.ne', hpos2.ne'] at heq_lim; linarith
  set x₀ : ℝ := 1 / (2 + (θ : ℝ) + (θ_star : ℝ))
  have hden_ge : 2 ≤ 2 + (θ : ℝ) + (θ_star : ℝ) := by linarith
  have hx₀_pos : 0 < x₀ := by dsimp [x₀]; positivity
  have hx₀_lt : x₀ < 1 := by dsimp [x₀]; rw [div_lt_one (by linarith)]; linarith
  have heq_x₀ := hdens_Ioo x₀ ⟨hx₀_pos, hx₀_lt⟩
  rw [hnorm_eq, div_left_inj₀ (one_add_sinc_pos hθs0).ne'] at heq_x₀
  have hcos_eq : Real.cos ((θ : ℝ) * x₀) = Real.cos ((θ_star : ℝ) * x₀) := by linarith
  have hmem1 : (θ : ℝ) * x₀ ∈ Set.Icc 0 π := by
    refine ⟨mul_nonneg hθ0 hx₀_pos.le, ?_⟩
    have hle1 : (θ : ℝ) * x₀ ≤ 1 := by
      dsimp [x₀]; rw [mul_one_div, div_le_one (by linarith)]; linarith
    linarith [Real.pi_gt_three]
  have hmem2 : (θ_star : ℝ) * x₀ ∈ Set.Icc 0 π := by
    refine ⟨mul_nonneg hθs0 hx₀_pos.le, ?_⟩
    have hle1 : (θ_star : ℝ) * x₀ ≤ 1 := by
      dsimp [x₀]; rw [mul_one_div, div_le_one (by linarith)]; linarith
    linarith [Real.pi_gt_three]
  exact Subtype.ext
    (mul_right_cancel₀ hx₀_pos.ne' (Real.strictAntiOn_cos.injOn hmem1 hmem2 hcos_eq))

/-- Along any parameter sequence `θs` diverging to `∞`, the cosine model distributions converge
weakly to the uniform law `F_0`. -/
theorem tendsto_weakDist_cosineDensity_zero_of_tendsto_atTop {θs : ℕ → CosineParam}
    (hθs : Tendsto (fun j ↦ (θs j : ℝ)) atTop atTop) :
    Tendsto (fun j ↦ weakDist (densityMeasure (cosineDensity (θs j)))
      (densityMeasure (cosineDensity ⟨0, le_rfl⟩))) atTop (𝓝 0) := by
  simpa only [adversarialUniformDensity_one_one] using
    tendsto_weakDist_adversarial_zero_of_bounds (lam := 1) (μ := 1) zero_lt_one
      (fun ω ↦ by simpa using one_add_sinc_pos ω.2)
      (fun ω u _ ↦ by linarith [Real.neg_one_le_cos ((ω : ℝ) * u)]) hθs

/-- As `t → ∞`, the cosine model distributions `F_t` converge weakly to `F_0`. -/
theorem tendsto_weakDist_cosineDensity_atTop :
    Tendsto (fun t : ℝ ↦ weakDist
      (densityMeasure (cosineDensity ⟨max t 0, le_max_right _ _⟩))
      (densityMeasure (cosineDensity ⟨0, le_rfl⟩))) atTop (𝓝 0) := by
  rw [tendsto_iff_seq_tendsto]; intro ts hts
  refine tendsto_weakDist_cosineDensity_zero_of_tendsto_atTop
    (θs := fun j ↦ ⟨max (ts j) 0, le_max_right _ _⟩) (hts.congr' ?_)
  filter_upwards [hts.eventually_ge_atTop 0] with j hj using (max_eq_left hj).symm

/-- The cosine density model fails sequential identifiability at `θ = 0`. -/
theorem not_isSeqIdentifiableAt_cosineDensity_zero :
    ¬ IsSeqIdentifiableAt cosineDensity ⟨0, le_rfl⟩ :=
  not_isSeqIdentifiableAt_zero_of_weakDist
    (tendsto_weakDist_cosineDensity_zero_of_tendsto_atTop tendsto_natCast_atTop_atTop)

/-- Along any parameter sequence `θs` diverging to `∞`, `cosineDensity (θs j)` fails to converge
in Hellinger distance to any Lebesgue probability density `g`. -/
theorem not_exists_tendsto_densityHellingerDist_cosineDensity_of_tendsto_atTop
    {θs : ℕ → CosineParam} (hθs : Tendsto (fun j ↦ (θs j : ℝ)) atTop atTop) :
    ¬ ∃ g : ℝ → ℝ, IsLebesgueDensity g ∧
      Tendsto (fun j ↦ densityHellingerDist (cosineDensity (θs j)) g) atTop (𝓝 0) := by
  simpa only [adversarialUniformDensity_one_one] using
    not_exists_tendsto_hellinger_adversarial_of_bounds (lam := 1) (μ := 1) zero_lt_one zero_lt_one
      (fun ω ↦ by simpa using one_add_sinc_pos ω.2)
      (fun ω u _ ↦ by linarith [Real.neg_one_le_cos ((ω : ℝ) * u)]) hθs

/-- As `t → ∞`, `cosineDensity` fails to converge in Hellinger distance to any Lebesgue
probability density `g`. -/
theorem not_exists_tendsto_densityHellingerDist_cosineDensity_atTop :
    ¬ ∃ g : ℝ → ℝ, IsLebesgueDensity g ∧
      Tendsto (fun t : ℝ ↦
        densityHellingerDist (cosineDensity ⟨max t 0, le_max_right _ _⟩) g) atTop (𝓝 0) := by
  rintro ⟨g, hg, hdh⟩
  refine not_exists_tendsto_densityHellingerDist_cosineDensity_of_tendsto_atTop
    (θs := fun j : ℕ ↦ ⟨(j : ℝ), Nat.cast_nonneg j⟩) tendsto_natCast_atTop_atTop ⟨g, hg, ?_⟩
  refine (hdh.comp tendsto_natCast_atTop_atTop).congr fun j ↦ ?_
  dsimp only [Function.comp_apply]; congr 2; exact Subtype.ext (max_eq_left (Nat.cast_nonneg j))

private noncomputable def twoPiMulParam (k : ℕ) : CosineParam :=
  ⟨2 * π * k, mul_nonneg (mul_nonneg zero_le_two Real.pi_pos.le) (Nat.cast_nonneg k)⟩

/-- For any irrational `x ∈ [0, 1]`, the sequence `k ↦ f_{2πk}(x)` oscillates densely via
Kronecker's approximation theorem and therefore admits no real limit as `k → ∞`. -/
theorem not_exists_tendsto_cosineDensity_two_pi_mul_of_irrational
    {x : ℝ} (hx_mem : x ∈ Set.Icc (0 : ℝ) 1) (hx_irr : Irrational x) :
    ¬ ∃ L : ℝ, Tendsto (fun k : ℕ ↦ cosineDensity
      ⟨2 * π * k, mul_nonneg (mul_nonneg zero_le_two Real.pi_pos.le) (Nat.cast_nonneg k)⟩ x)
      atTop (𝓝 L) := by
  change ¬ ∃ L : ℝ, Tendsto (fun k : ℕ ↦ cosineDensity (twoPiMulParam k) x) atTop (𝓝 L)
  have hlin : ∀ p : ℤ × (Unit → ℤ),
      (p.1 : ℝ) + ∑ i : Unit, (p.2 i : ℝ) * (fun _ : Unit ↦ x) i = 0 → p = 0 := by
    rintro ⟨a, b⟩ hrel; simp only [Fintype.univ_punit, Finset.sum_singleton] at hrel
    by_cases hb0 : b () = 0
    · exact Prod.ext (by exact_mod_cast (by simpa [hb0] using hrel : (a : ℝ) = 0))
        (funext fun u ↦ by cases u; exact hb0)
    · exfalso
      have hcast_ne : (b () : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hb0
      exact hx_irr ⟨(-a : ℚ) / (b () : ℚ), by push_cast; field_simp [hcast_ne]; linarith⟩
  have hval : ∀ k : ℕ, 1 ≤ k →
      cosineDensity (twoPiMulParam k) x = 1 + Real.cos (2 * π * (x * k)) := fun k hk ↦ by
    rw [cosineDensity_of_mem_Icc hx_mem]
    have hk_pos : (0 : ℝ) < k := by exact_mod_cast (Nat.succ_le_iff.mp hk)
    have hsin0 : Real.sinc (2 * π * k) = 0 := by
      rw [Real.sinc_of_ne_zero (by positivity),
        show 2 * π * (k : ℝ) = ((2 * k : ℕ) : ℝ) * π by push_cast; ring,
        Real.sin_nat_mul_pi, zero_div]
    dsimp only [twoPiMulParam]; rw [hsin0, add_zero, div_one]; congr 2; ring
  have hcos_lb : ∀ δ : ℝ, |δ| ≤ 1 / 8 → (1 : ℝ) / 2 ≤ Real.cos (2 * π * δ) := fun δ hδ ↦ by
    have hupi : |2 * π * δ| ≤ π / 2 := by
      rw [abs_mul, abs_of_pos (by positivity : 0 < 2 * π)]; nlinarith [Real.pi_pos]
    have hj := Real.one_sub_mul_le_cos (abs_nonneg _) hupi; rw [Real.cos_abs] at hj
    have hmul : 2 / π * |2 * π * δ| ≤ 1 / 2 := by
      rw [abs_mul, abs_of_pos (by positivity : 0 < 2 * π)]
      have h1 : 2 / π * (2 * π * |δ|) = 4 * |δ| := by field_simp [Real.pi_pos.ne']; ring
      linarith
    linarith
  have hkr (t : ℝ) : ∃ᶠ k : ℕ in atTop, ∃ m : ℤ, 1 ≤ k ∧ |x * (k : ℝ) - m - t| ≤ 1 / 8 := by
    rw [Nat.frequently_atTop_iff_infinite]
    refine ((TauCeti.kronecker_approximation_nat hlin (fun _ : Unit ↦ t)
      (ε := 1 / 8) (by positivity)).sdiff (Set.finite_singleton 0)).mono ?_
    rintro k ⟨⟨m, hm⟩, hk0⟩
    exact ⟨m (), Nat.one_le_iff_ne_zero.mpr hk0, by simpa using hm ()⟩
  have hhi : ∃ᶠ k : ℕ in atTop, (3 : ℝ) / 2 ≤ cosineDensity (twoPiMulParam k) x := by
    refine (hkr 0).mono fun k ⟨m, hk1, hm0⟩ ↦ ?_
    rw [hval k hk1, show 2 * π * (x * (k : ℝ)) = 2 * π * (x * k - m) + m * (2 * π) by ring,
      Real.cos_add_int_mul_two_pi]
    linarith [hcos_lb _ (by simpa using hm0)]
  have hlo : ∃ᶠ k : ℕ in atTop, cosineDensity (twoPiMulParam k) x ≤ (1 : ℝ) / 2 := by
    refine (hkr (1 / 2)).mono fun k ⟨m, hk1, hm0⟩ ↦ ?_
    rw [hval k hk1, show 2 * π * (x * (k : ℝ)) =
        (2 * π * (x * k - m - 1 / 2) + π) + m * (2 * π) by ring,
      Real.cos_add_int_mul_two_pi, Real.cos_add_pi]
    linarith [hcos_lb _ hm0]
  rintro ⟨L, hL⟩
  rcases lt_or_ge L 1 with hL1 | hL1
  · obtain ⟨k, hk1, hk2⟩ := (hhi.and_eventually (hL.eventually (gt_mem_nhds hL1))).exists
    change cosineDensity (twoPiMulParam k) x < 1 at hk2; linarith
  · obtain ⟨k, hk1, hk2⟩ :=
      (hlo.and_eventually (hL.eventually (lt_mem_nhds (by linarith : (3 : ℝ) / 4 < L)))).exists
    change (3 : ℝ) / 4 < cosineDensity (twoPiMulParam k) x at hk2; linarith

private lemma exists_strictMono_of_forall_exists_ge {P : ℕ → Prop}
    (h : ∀ N : ℕ, ∃ n ≥ N, P n) : ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ k, P (φ k) := by
  classical
  choose next hge hP using h
  let φ : ℕ → ℕ := fun k ↦ Nat.rec (next 0) (fun _ prev ↦ next (prev + 1)) k
  refine ⟨φ, strictMono_nat_of_lt_succ fun k ↦ Nat.lt_of_succ_le (hge (φ k + 1)), fun k ↦ ?_⟩
  cases k with
  | zero => exact hP 0
  | succ k => exact hP (φ k + 1)

private lemma tendsto_dist_of_tendsto_weakDist_of_no_unbounded_subseq
    {θ : CosineParam} {θs : ℕ → CosineParam}
    (hw : Tendsto (fun j ↦ weakDist (densityMeasure (cosineDensity (θs j)))
      (densityMeasure (cosineDensity θ))) atTop (𝓝 0))
    (hbdd_sub : ∀ ψ : ℕ → ℕ, StrictMono ψ →
      ¬ Tendsto (fun m ↦ (θs (ψ m) : ℝ)) atTop atTop) :
    Tendsto (fun j ↦ dist (θs j) θ) atTop (𝓝 0) := by
  by_contra hnot; rw [Metric.tendsto_nhds] at hnot; push Not at hnot
  obtain ⟨ε, hε_pos, hfreq⟩ := hnot; rw [Filter.frequently_atTop] at hfreq
  obtain ⟨φ, hφ_mono, hφ_dist⟩ := exists_strictMono_of_forall_exists_ge hfreq
  by_cases hub : BddAbove (range fun k ↦ (θs (φ k) : ℝ))
  · obtain ⟨M, hM⟩ := hub
    obtain ⟨t_lim, ht_lim, ψ, hψ_mono, hψ_lim⟩ := isCompact_Icc.tendsto_subseq
      (x := fun k ↦ (θs (φ k) : ℝ)) (s := Set.Icc 0 (max M 0))
      fun k ↦ ⟨(θs (φ k)).2, (hM ⟨k, rfl⟩).trans (le_max_left M 0)⟩
    let θ_lim : CosineParam := ⟨t_lim, ht_lim.1⟩
    have hdh_lim : Tendsto (fun m ↦
        densityHellingerDist (cosineDensity (θs (φ (ψ m)))) (cosineDensity θ_lim))
        atTop (𝓝 0) :=
      squeeze_zero (fun _ ↦ densityHellingerDist_nonneg _ _)
        (fun _ ↦ (densityHellingerDist_cosineDensity_le _ _).trans (min_le_right _ _))
        (by simpa [Real.dist_eq] using tendsto_iff_dist_tendsto_zero.mp hψ_lim)
    have hmeas_eq := densityMeasure_eq_of_tendsto_weakDist_zero
      (fun m ↦ isLebesgueDensity_cosineDensity (θs (φ (ψ m))))
      (isLebesgueDensity_cosineDensity θ_lim) (isLebesgueDensity_cosineDensity θ)
      (tendsto_weakDist_zero_of_tendsto_densityHellingerDist_zero
        (fun m ↦ isLebesgueDensity_cosineDensity (θs (φ (ψ m))))
        (isLebesgueDensity_cosineDensity θ_lim) hdh_lim)
      (hw.comp (hφ_mono.comp hψ_mono).tendsto_atTop)
    have hθ_eq : θ_lim = θ := by
      by_contra hne
      exact isIdentifiableAt_iff.mp (isIdentifiable_iff.mp isIdentifiable_cosineDensity θ)
        θ_lim hne hmeas_eq
    subst hθ_eq
    have hdist_zero : Tendsto (fun m ↦ dist (θs (φ (ψ m))) θ_lim) atTop (𝓝 0) := by
      simpa [Subtype.dist_eq] using tendsto_iff_dist_tendsto_zero.mp hψ_lim
    obtain ⟨m₀, hm₀⟩ := eventually_atTop.mp (hdist_zero.eventually (gt_mem_nhds hε_pos))
    have hge := hφ_dist (ψ m₀)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg dist_nonneg] at hge; linarith [hm₀ m₀ le_rfl]
  · rw [not_bddAbove_iff] at hub
    have hex : ∀ N : ℕ, ∃ k ≥ N, (N : ℝ) ≤ (θs (φ k) : ℝ) := fun N ↦ by
      obtain ⟨B, hB⟩ := ((Set.finite_lt_nat N).image fun k ↦ (θs (φ k) : ℝ)).bddAbove
      obtain ⟨_, ⟨k, rfl⟩, hk⟩ := hub (max (N : ℝ) B)
      refine ⟨k, ?_, (le_max_left _ _).trans hk.le⟩
      by_contra hlt; push Not at hlt; linarith [hB ⟨k, hlt, rfl⟩, le_max_right (N : ℝ) B]
    classical
    choose next hge hval using hex
    let ψ : ℕ → ℕ := fun m ↦ Nat.rec (next 0) (fun k prev ↦ next (max (prev + 1) (k + 1))) m
    have hψ_mono : StrictMono ψ := strictMono_nat_of_lt_succ fun m ↦
      Nat.lt_of_succ_le ((le_max_left _ _).trans (hge _))
    have hψ_val : ∀ m : ℕ, (m : ℝ) ≤ (θs (φ (ψ m)) : ℝ) := fun m ↦ by
      cases m with
      | zero => simpa [ψ] using hval 0
      | succ k =>
          exact (Nat.cast_le.mpr (le_max_right (ψ k + 1) (k + 1)) :
            ((k + 1 : ℕ) : ℝ) ≤ ((max (ψ k + 1) (k + 1) : ℕ) : ℝ)).trans (hval _)
    exact hbdd_sub (φ ∘ ψ) (hφ_mono.comp hψ_mono)
      (tendsto_atTop_mono hψ_val tendsto_natCast_atTop_atTop)

/-- Sequential identifiability of the oscillatory cosine density model at every strictly positive
parameter `θ > 0`. -/
theorem isSeqIdentifiableAt_cosineDensity_of_pos {θ : CosineParam} (hθ : 0 < (θ : ℝ)) :
    IsSeqIdentifiableAt cosineDensity θ := by
  rw [isSeqIdentifiableAt_iff]; intro θs hw
  refine tendsto_dist_of_tendsto_weakDist_of_no_unbounded_subseq hw fun ψ hψ htop ↦ ?_
  let θ₀ : CosineParam := ⟨0, le_rfl⟩
  have hmeas_eq := densityMeasure_eq_of_tendsto_weakDist_zero
    (fun m ↦ isLebesgueDensity_cosineDensity (θs (ψ m)))
    (isLebesgueDensity_cosineDensity θ) (isLebesgueDensity_cosineDensity θ₀)
    (hw.comp hψ.tendsto_atTop) (tendsto_weakDist_cosineDensity_zero_of_tendsto_atTop htop)
  exact isIdentifiableAt_iff.mp (isIdentifiable_iff.mp isIdentifiable_cosineDensity θ₀)
    θ (fun h ↦ by subst h; simp [θ₀] at hθ) hmeas_eq

/-- Topological equivalence of Euclidean and Hellinger convergence on `CosineParam`. -/
theorem isMetricHellingerEquiv_cosineDensity : IsMetricHellingerEquiv cosineDensity := by
  rw [isMetricHellingerEquiv_iff]; intro θ θs
  refine ⟨fun hdist ↦ squeeze_zero (fun _ ↦ densityHellingerDist_nonneg _ _)
    (fun _ ↦ (densityHellingerDist_cosineDensity_le _ _).trans (min_le_right _ _))
    (by simpa [Subtype.dist_eq, Real.dist_eq] using hdist), fun hdh ↦ ?_⟩
  refine tendsto_dist_of_tendsto_weakDist_of_no_unbounded_subseq
    (tendsto_weakDist_zero_of_tendsto_densityHellingerDist_zero
      (fun k ↦ isLebesgueDensity_cosineDensity (θs k))
      (isLebesgueDensity_cosineDensity θ) hdh) fun ψ hψ htop ↦
    not_exists_tendsto_densityHellingerDist_cosineDensity_of_tendsto_atTop htop
      ⟨cosineDensity θ, isLebesgueDensity_cosineDensity θ, hdh.comp hψ.tendsto_atTop⟩

private lemma ae_one_add_cos_mul_pos (c : ℝ) : ∀ᵐ x ∂volume, 0 < 1 + Real.cos (c * x) := by
  by_cases hc : c = 0
  · subst hc; exact ae_of_all _ fun _ ↦ by norm_num
  · have hsub : {x : ℝ | ¬ 0 < 1 + Real.cos (c * x)} ⊆
        range (fun n : ℤ ↦ ((n : ℝ) * (2 * π) + π) / c) := fun x hx ↦ by
      simp only [Set.mem_ofPred_eq, not_lt] at hx
      obtain ⟨n, hn⟩ := (Real.cos_eq_one_iff (c * x - π)).mp
        (by rw [Real.cos_sub_pi]; linarith [Real.neg_one_le_cos (c * x)])
      exact ⟨n, by field_simp [hc]; linarith⟩
    rw [ae_iff]; exact measure_mono_null hsub ((Set.countable_range _).measure_zero volume)

private lemma intervalIntegrable_log_one_add_cos_mul (c a b : ℝ) :
    IntervalIntegrable (fun y ↦ Real.log (1 + Real.cos (c * y))) volume a b := by
  have hana : AnalyticOnNhd ℝ (fun y : ℝ ↦ 1 + Real.cos (c * y)) univ := fun _ _ ↦
    analyticAt_const.add (Real.analyticAt_cos.comp (analyticAt_const.mul analyticAt_id))
  exact (hana.mono (subset_univ _)).meromorphicOn.intervalIntegrable_log

private lemma integrableOn_Icc_mul_log_one_add_cos_mul (a b : ℝ) :
    IntegrableOn (fun x ↦ (1 + Real.cos (a * x)) * Real.log (1 + Real.cos (b * x)))
      (Set.Icc (0 : ℝ) 1) volume := by
  refine (((intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one).mp
    (intervalIntegrable_log_one_add_cos_mul b 0 1)).norm.const_mul 2).mono'
    ((by fun_prop : Measurable fun x ↦
      (1 + Real.cos (a * x)) * Real.log (1 + Real.cos (b * x))).aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with x _
  rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs,
    abs_of_nonneg (by linarith [Real.neg_one_le_cos (a * x)])]
  exact mul_le_mul_of_nonneg_right (by linarith [Real.cos_le_one (a * x)]) (abs_nonneg _)

private noncomputable def cosineLogCrossIntegral (a b : ℝ) : ℝ :=
  ∫ x in (0 : ℝ)..1, (1 + Real.cos (a * x)) * Real.log (1 + Real.cos (b * x))

private lemma densityKL_cosineDensity_eq_ofReal (θ θ' : CosineParam) :
    densityKL (cosineDensity θ) (cosineDensity θ') =
      ENNReal.ofReal (Real.log ((1 + Real.sinc (θ' : ℝ)) / (1 + Real.sinc (θ : ℝ))) +
        (cosineLogCrossIntegral (θ : ℝ) (θ : ℝ) -
          cosineLogCrossIntegral (θ : ℝ) (θ' : ℝ)) / (1 + Real.sinc (θ : ℝ))) := by
  set a : ℝ := (θ : ℝ); set b : ℝ := (θ' : ℝ)
  have hf := isLebesgueDensity_cosineDensity θ; have hg := isLebesgueDensity_cosineDensity θ'
  have ha_pos := one_add_sinc_pos θ.2; have hb_pos := one_add_sinc_pos θ'.2
  have hsupp : ∀ᵐ x ∂volume, 0 < cosineDensity θ x → 0 < cosineDensity θ' x := by
    filter_upwards [ae_one_add_cos_mul_pos b] with x hbx hfx
    have hx : x ∈ Set.Icc (0 : ℝ) 1 := by
      by_contra hnot; rw [cosineDensity_of_notMem_Icc hnot] at hfx; exact lt_irrefl 0 hfx
    rw [cosineDensity_of_mem_Icc hx]; exact div_pos hbx hb_pos
  set L : ℝ := Real.log ((1 + Real.sinc b) / (1 + Real.sinc a))
  let gSub : ℝ → ℝ := fun u ↦ ((1 + Real.cos (a * u)) * Real.log (1 + Real.cos (a * u)) -
    (1 + Real.cos (a * u)) * Real.log (1 + Real.cos (b * u))) / (1 + Real.sinc a)
  let rhsFun : ℝ → ℝ := fun x ↦ cosineDensity θ x * L + (Set.Icc (0 : ℝ) 1).indicator gSub x
  have hae_eq : (fun x ↦ cosineDensity θ x * Real.log (cosineDensity θ x / cosineDensity θ' x))
      =ᵐ[volume] rhsFun := by
    filter_upwards [ae_one_add_cos_mul_pos a, ae_one_add_cos_mul_pos b] with x hax hbx
    dsimp [rhsFun, gSub]; by_cases hx : x ∈ Set.Icc (0 : ℝ) 1
    · rw [cosineDensity_of_mem_Icc hx, cosineDensity_of_mem_Icc hx, Set.indicator_of_mem hx,
        show (1 + Real.cos (a * x)) / (1 + Real.sinc a) /
          ((1 + Real.cos (b * x)) / (1 + Real.sinc b)) =
          ((1 + Real.sinc b) / (1 + Real.sinc a)) *
            ((1 + Real.cos (a * x)) / (1 + Real.cos (b * x))) by
          field_simp [ha_pos.ne', hb_pos.ne', hbx.ne'],
        Real.log_mul (div_pos hb_pos ha_pos).ne' (div_pos hax hbx).ne',
        Real.log_div hax.ne' hbx.ne']
      dsimp [L]; ring
    · simp [cosineDensity_of_notMem_Icc hx, hx]
  have hint_aa := integrableOn_Icc_mul_log_one_add_cos_mul a a
  have hint_ab := integrableOn_Icc_mul_log_one_add_cos_mul a b
  have hint_ind : Integrable ((Set.Icc (0 : ℝ) 1).indicator gSub) volume :=
    (integrable_indicator_iff measurableSet_Icc).mpr ((hint_aa.sub hint_ab).div_const _)
  have hint_rhs : Integrable rhsFun volume := (hf.integrable.mul_const L).add hint_ind
  rw [densityKL_eq_ofReal_integral hf hg hsupp (hint_rhs.congr hae_eq.symm),
    integral_congr_ae hae_eq]
  dsimp [rhsFun, gSub]
  rw [integral_add (hf.integrable.mul_const L) hint_ind, integral_mul_const,
    hf.integral_eq_one, one_mul, integral_indicator measurableSet_Icc,
    integral_div, integral_sub hint_aa hint_ab, MeasureTheory.integral_Icc_eq_integral_Ioc,
    MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one,
    ← intervalIntegral.integral_of_le zero_le_one]
  rfl

private lemma tendsto_cosineLogCrossIntegral_self (θ : CosineParam) :
    Tendsto (fun θ' : CosineParam ↦ cosineLogCrossIntegral (θ : ℝ) (θ' : ℝ))
      (𝓝 θ) (𝓝 (cosineLogCrossIntegral (θ : ℝ) (θ : ℝ))) := by
  set a : ℝ := (θ : ℝ); have ha0_le : 0 ≤ a := θ.2
  rcases ha0_le.eq_or_lt with ha0 | ha_pos
  · have ha_eq : a = 0 := ha0.symm
    have hconv (u : ℝ) : cosineLogCrossIntegral a u = ∫ x, (Set.Ioc (0 : ℝ) 1).indicator
        (fun x ↦ (1 + Real.cos (a * x)) * Real.log (1 + Real.cos (u * x))) x := by
      rw [cosineLogCrossIntegral, intervalIntegral.integral_of_le zero_le_one,
        integral_indicator measurableSet_Ioc]
    simp_rw [hconv]
    refine tendsto_integral_filter_of_dominated_convergence
      ((Set.Ioc (0 : ℝ) 1).indicator (fun _ ↦ 2 * Real.log 2))
      (Eventually.of_forall fun θ' ↦ ((by fun_prop : Measurable fun x ↦
        (1 + Real.cos (a * x)) * Real.log (1 + Real.cos ((θ' : ℝ) * x))).indicator
        measurableSet_Ioc).aestronglyMeasurable) ?_
      ((integrable_indicator_iff measurableSet_Ioc).mpr (integrableOn_const (hs := by simp))) ?_
    · filter_upwards [(continuous_subtype_val.tendsto θ).eventually
        (gt_mem_nhds (by change a < 1; linarith))] with θ' hθ'1
      have hθ'0 : 0 ≤ (θ' : ℝ) := θ'.2
      refine ae_of_all _ fun x ↦ ?_
      by_cases hx : x ∈ Set.Ioc (0 : ℝ) 1
      · rw [Real.norm_eq_abs, Set.indicator_of_mem hx, Set.indicator_of_mem hx, abs_mul]
        have h1 : |1 + Real.cos (a * x)| ≤ 2 := by
          rw [abs_of_nonneg (by linarith [Real.neg_one_le_cos (a * x)])]
          linarith [Real.cos_le_one (a * x)]
        have harg0 : 0 ≤ (θ' : ℝ) * x := mul_nonneg hθ'0 hx.1.le
        have harg_pi2 : (θ' : ℝ) * x ≤ π / 2 := by
          have hle1 : (θ' : ℝ) * x ≤ 1 := by nlinarith [hx.2, hx.1]
          linarith [Real.pi_gt_three]
        have hcos_nn : 0 ≤ Real.cos ((θ' : ℝ) * x) :=
          Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], harg_pi2⟩
        have hlog_nn : 0 ≤ Real.log (1 + Real.cos ((θ' : ℝ) * x)) := Real.log_nonneg (by linarith)
        rw [abs_of_nonneg hlog_nn]
        exact mul_le_mul h1 (Real.log_le_log (by linarith)
          (by linarith [Real.cos_le_one ((θ' : ℝ) * x)])) hlog_nn zero_le_two
      · simp [hx]
    · refine ae_of_all _ fun x ↦ ?_; by_cases hx : x ∈ Set.Ioc (0 : ℝ) 1
      · simp only [Set.indicator_of_mem hx]
        refine ContinuousAt.tendsto (continuousAt_const.mul (ContinuousAt.log ?_ ?_))
        · exact continuousAt_const.add (Real.continuous_cos.continuousAt.comp
            (continuous_subtype_val.continuousAt.mul continuousAt_const))
        · change 1 + Real.cos (a * x) ≠ 0; rw [ha_eq]; norm_num
      · simp [hx]
  · let r : CosineParam → ℝ := fun θ' ↦ (θ' : ℝ) / a
    have hr_cont : Continuous r := continuous_subtype_val.div_const a
    have hr_self : r θ = 1 := div_self ha_pos.ne'
    have hr_tendsto : Tendsto r (𝓝 θ) (𝓝 1) := hr_self ▸ hr_cont.tendsto θ
    let F : CosineParam → ℝ → ℝ := fun θ' y ↦ (Set.Ioc 0 (r θ')).indicator
      (fun y ↦ (1 + Real.cos (a * (y / r θ'))) * Real.log (1 + Real.cos (a * y))) y
    let f₀ : ℝ → ℝ := fun y ↦ (Set.Ioc (0 : ℝ) 1).indicator
      (fun y ↦ (1 + Real.cos (a * y)) * Real.log (1 + Real.cos (a * y))) y
    have hint_f₀ : ∫ y, f₀ y = cosineLogCrossIntegral a a := by
      dsimp [f₀, cosineLogCrossIntegral]
      rw [integral_indicator measurableSet_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
    have hev_r : ∀ᶠ θ' : CosineParam in 𝓝 θ, r θ' ∈ Set.Ioo (1 / 2 : ℝ) 2 :=
      hr_tendsto.eventually (Ioo_mem_nhds (by norm_num) (by norm_num))
    have hF_eq : ∀ᶠ θ' : CosineParam in 𝓝 θ,
        cosineLogCrossIntegral a (θ' : ℝ) = (r θ')⁻¹ * ∫ y, F θ' y := by
      filter_upwards [hev_r] with θ' hr_mem
      have hr_pos : 0 < r θ' := by linarith [hr_mem.1]
      dsimp [cosineLogCrossIntegral, F]
      rw [integral_indicator measurableSet_Ioc, ← intervalIntegral.integral_of_le hr_pos.le]
      have hchg := intervalIntegral.integral_comp_mul_left
        (f := fun y ↦ (1 + Real.cos (a * (y / r θ'))) * Real.log (1 + Real.cos (a * y)))
        (a := (0 : ℝ)) (b := 1) hr_pos.ne'
      simp only [mul_zero, mul_one, smul_eq_mul] at hchg; rw [← hchg]
      refine intervalIntegral.integral_congr fun x _ ↦ ?_; dsimp [r]
      rw [mul_div_cancel_left₀ x hr_pos.ne',
        show a * ((θ' : ℝ) / a * x) = (θ' : ℝ) * x by field_simp [ha_pos.ne']]
    have hF_tendsto : Tendsto (fun θ' ↦ ∫ y, F θ' y) (𝓝 θ) (𝓝 (∫ y, f₀ y)) := by
      have hlog2 : IntegrableOn (fun y ↦ |Real.log (1 + Real.cos (a * y))|)
          (Set.Ioc (0 : ℝ) 2) volume :=
        (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_two).mp
          ((intervalIntegrable_log_one_add_cos_mul a 0 2).norm)
      refine tendsto_integral_filter_of_dominated_convergence
        ((Set.Ioc (0 : ℝ) 2).indicator (fun y ↦ 2 * |Real.log (1 + Real.cos (a * y))|))
        (Eventually.of_forall fun θ' ↦ ((by fun_prop : Measurable fun y ↦
          (1 + Real.cos (a * (y / r θ'))) * Real.log (1 + Real.cos (a * y))).indicator
          measurableSet_Ioc).aestronglyMeasurable) ?_
        ((integrable_indicator_iff measurableSet_Ioc).mpr (hlog2.const_mul 2)) ?_
      · filter_upwards [hev_r] with θ' hr_mem; refine ae_of_all _ fun y ↦ ?_
        rw [Real.norm_eq_abs]; dsimp [F]; by_cases hy : y ∈ Set.Ioc 0 (r θ')
        · have hy2 : y ∈ Set.Ioc (0 : ℝ) 2 := ⟨hy.1, hy.2.trans hr_mem.2.le⟩
          rw [Set.indicator_of_mem hy, Set.indicator_of_mem hy2, abs_mul,
            abs_of_nonneg (by linarith [Real.neg_one_le_cos (a * (y / r θ'))])]
          exact mul_le_mul_of_nonneg_right
            (by linarith [Real.cos_le_one (a * (y / r θ'))]) (abs_nonneg _)
        · rw [Set.indicator_of_notMem hy, abs_zero]
          exact Set.indicator_nonneg (fun _ _ ↦ by positivity) y
      · have hne1 : ∀ᵐ y ∂volume, y ≠ (1 : ℝ) := by rw [ae_iff]; simp
        filter_upwards [hne1] with y hy1; dsimp [F, f₀]
        by_cases hy0 : y ≤ 0
        · rw [Set.indicator_of_notMem (fun h : y ∈ Set.Ioc (0 : ℝ) 1 ↦ hy0.not_gt h.1)]
          exact tendsto_const_nhds.congr' (Eventually.of_forall fun θ' ↦
            (Set.indicator_of_notMem (fun h : y ∈ Set.Ioc 0 (r θ') ↦ hy0.not_gt h.1) _).symm)
        · push Not at hy0; rcases lt_or_gt_of_ne hy1 with hy_lt1 | hy_gt1
          · rw [Set.indicator_of_mem (⟨hy0, hy_lt1.le⟩ : y ∈ Set.Ioc 0 1)]
            have hcont_at : ContinuousAt (fun θ' : CosineParam ↦
                (1 + Real.cos (a * (y / r θ'))) * Real.log (1 + Real.cos (a * y))) θ :=
              (continuousAt_const.add (Real.continuous_cos.continuousAt.comp
                (continuousAt_const.mul (continuousAt_const.div hr_cont.continuousAt
                  (by rw [hr_self]; exact one_ne_zero))))).mul continuousAt_const
            have hval_self : (1 + Real.cos (a * (y / r θ))) * Real.log (1 + Real.cos (a * y)) =
                (1 + Real.cos (a * y)) * Real.log (1 + Real.cos (a * y)) := by rw [hr_self, div_one]
            refine (hval_self ▸ hcont_at.tendsto).congr' ?_
            filter_upwards [hr_tendsto.eventually (lt_mem_nhds hy_lt1)] with θ' hyr
            have hyr_mem : y ∈ Set.Ioc 0 (r θ') := ⟨hy0, hyr.le⟩
            rw [Set.indicator_of_mem hyr_mem]
          · rw [Set.indicator_of_notMem (fun h : y ∈ Set.Ioc (0 : ℝ) 1 ↦ hy_gt1.not_ge h.2)]
            refine tendsto_const_nhds.congr' ?_
            filter_upwards [hr_tendsto.eventually (gt_mem_nhds hy_gt1)] with θ' hry
            have hn_r : y ∉ Set.Ioc 0 (r θ') := fun h ↦ hry.not_ge h.2
            rw [Set.indicator_of_notMem hn_r]
    have hmul := (hr_tendsto.inv₀ one_ne_zero).mul hF_tendsto
    rw [inv_one, one_mul, hint_f₀] at hmul
    exact hmul.congr' (by filter_upwards [hF_eq] with θ' hθ' using hθ'.symm)

/-- Continuity of Kullback–Leibler divergence `θ' ↦ KL(f_θ, f_{θ'})` at `θ' = θ` on
`CosineParam`. -/
theorem tendsto_densityKL_cosineDensity_zero (θ : CosineParam) :
    Tendsto (fun θ' : CosineParam ↦ densityKL (cosineDensity θ) (cosineDensity θ'))
      (𝓝 θ) (𝓝 0) := by
  simp_rw [densityKL_cosineDensity_eq_ofReal θ]
  have hs_pos := one_add_sinc_pos θ.2
  have hlog : Tendsto (fun θ' : CosineParam ↦
      Real.log ((1 + Real.sinc (θ' : ℝ)) / (1 + Real.sinc (θ : ℝ)))) (𝓝 θ) (𝓝 0) := by
    have hc : ContinuousAt (fun θ' : CosineParam ↦
        Real.log ((1 + Real.sinc (θ' : ℝ)) / (1 + Real.sinc (θ : ℝ)))) θ :=
      ContinuousAt.log ((continuousAt_const.add
        (Real.continuous_sinc.continuousAt.comp continuous_subtype_val.continuousAt)).div_const _)
        (div_pos hs_pos hs_pos).ne'
    simpa [div_self hs_pos.ne'] using hc.tendsto
  have hcross : Tendsto (fun θ' : CosineParam ↦
      (cosineLogCrossIntegral (θ : ℝ) (θ : ℝ) -
        cosineLogCrossIntegral (θ : ℝ) (θ' : ℝ)) / (1 + Real.sinc (θ : ℝ))) (𝓝 θ) (𝓝 0) := by
    simpa using ((tendsto_const_nhds (x := cosineLogCrossIntegral (θ : ℝ) (θ : ℝ))).sub
      (tendsto_cosineLogCrossIntegral_self θ)).div_const (1 + Real.sinc (θ : ℝ))
  have hreal : Tendsto (fun θ' : CosineParam ↦
      Real.log ((1 + Real.sinc (θ' : ℝ)) / (1 + Real.sinc (θ : ℝ))) +
        (cosineLogCrossIntegral (θ : ℝ) (θ : ℝ) -
          cosineLogCrossIntegral (θ : ℝ) (θ' : ℝ)) / (1 + Real.sinc (θ : ℝ))) (𝓝 θ) (𝓝 0) := by
    simpa using hlog.add hcross
  simpa only [Function.comp_def, ENNReal.ofReal_zero] using
    (ENNReal.continuous_ofReal.tendsto 0).comp hreal

/-- Every parameter `θ ∈ [0, ∞)` belongs to the Kullback–Leibler support `IsInKLS cosineDensity π₀`
whenever the prior `π₀` assigns positive mass to every Euclidean neighborhood of `θ`. -/
theorem isInKLS_cosineDensity_of_forall_nhds_pos {π₀ : Measure CosineParam}
    {θ : CosineParam} (hπ : ∀ A ∈ 𝓝 θ, 0 < π₀ A) :
    IsInKLS cosineDensity π₀ θ := by
  rw [isInKLS_iff]; intro ε hε
  exact hπ _ ((tendsto_densityKL_cosineDensity_zero θ).eventually
    (gt_mem_nhds (ENNReal.ofReal_pos.mpr hε)))

/-! ### 5. Properties of the generalized adversarial family `ℋ` on `[1, 2] × [0, ∞)` -/

private lemma adversarialDenom_pos {lam μ : ℝ} (hlam : lam ∈ Set.Icc (1 : ℝ) 2)
    (hμ : μ ∈ Set.Ioo (0 : ℝ) (1 / 2)) (ω : CosineParam) :
    0 < 1 + μ * lam * Real.sinc ((ω : ℝ) * lam) := by
  have hprod_lt : μ * lam < 1 := by nlinarith [hlam.1, hlam.2, hμ.1, hμ.2]
  have hprod_pos : 0 < μ * lam := mul_pos hμ.1 (by linarith [hlam.1])
  nlinarith [(abs_le.mp (Real.abs_sinc_le_one ((ω : ℝ) * lam))).1]

private lemma adversarialNum_pos {lam μ : ℝ} (hlam : lam ∈ Set.Icc (1 : ℝ) 2)
    (hμ : μ ∈ Set.Ioo (0 : ℝ) (1 / 2)) (ω : CosineParam) (u : ℝ) :
    0 < lam⁻¹ + μ * Real.cos ((ω : ℝ) * u) := by
  have hlam_pos : 0 < lam := by linarith [hlam.1]
  have hinv : (1 : ℝ) / 2 ≤ lam⁻¹ := by rw [one_div]; exact inv_anti₀ hlam_pos hlam.2
  nlinarith [Real.neg_one_le_cos ((ω : ℝ) * u), hμ.1, hμ.2]

/-- At `ω = 0`, `adversarialUniformDensity lam μ` reduces to the uniform density `λ⁻¹ · 1_{[0, λ]}`
for `λ ∈ [1, 2]` and `μ ∈ (0, 1 / 2)`. -/
theorem adversarialUniformDensity_zero_eq {lam μ : ℝ} (hlam : lam ∈ Set.Icc (1 : ℝ) 2)
    (hμ : μ ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    adversarialUniformDensity lam μ ⟨0, le_rfl⟩ = (Set.Icc 0 lam).indicator (fun _ ↦ lam⁻¹) :=
  adversarialUniformDensity_zero_of_pos (by linarith [hlam.1]) (by nlinarith [hlam.1, hμ.1])

/-- Strict positivity of `adversarialUniformDensity lam μ ω` on `[0, λ]` for `λ ∈ [1, 2]` and
`μ ∈ (0, 1 / 2)`. -/
theorem adversarialUniformDensity_pos_of_mem_Icc {lam μ : ℝ} (hlam : lam ∈ Set.Icc (1 : ℝ) 2)
    (hμ : μ ∈ Set.Ioo (0 : ℝ) (1 / 2)) (ω : CosineParam) {x : ℝ} (hx : x ∈ Set.Icc 0 lam) :
    0 < adversarialUniformDensity lam μ ω x := by
  rw [adversarialUniformDensity_of_mem_Icc hx]
  exact div_pos (adversarialNum_pos hlam hμ ω x) (adversarialDenom_pos hlam hμ ω)

/-- Every member of `adversarialUniformDensity lam μ` with `λ ∈ [1, 2]` and `μ ∈ (0, 1 / 2)` is a
Lebesgue probability density on `ℝ`. -/
theorem isLebesgueDensity_adversarialUniformDensity {lam μ : ℝ}
    (hlam : lam ∈ Set.Icc (1 : ℝ) 2) (hμ : μ ∈ Set.Ioo (0 : ℝ) (1 / 2)) (ω : CosineParam) :
    IsLebesgueDensity (adversarialUniformDensity lam μ ω) :=
  isLebesgueDensity_adversarial_of_bounds (by linarith [hlam.1]) (adversarialDenom_pos hlam hμ)
    (fun ω u _ ↦ (adversarialNum_pos hlam hμ ω u).le) ω

/-- The two-parameter adversarial family `(λ, ω) ↦ adversarialUniformDensity λ μ ω` on
`[1, 2] × [0, ∞)` is a measurable parametric Lebesgue density model for every `μ ∈ (0, 1 / 2)`. -/
theorem isDensityModel_adversarialUniformDensity {μ : ℝ} (hμ : μ ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    IsDensityModel
      (fun p : Set.Icc (1 : ℝ) 2 × CosineParam ↦ adversarialUniformDensity (p.1 : ℝ) μ p.2) := by
  rw [isDensityModel_iff]
  refine ⟨?_, fun p ↦ isLebesgueDensity_adversarialUniformDensity p.1.2 hμ p.2⟩
  let S : Set ((Set.Icc (1 : ℝ) 2 × CosineParam) × ℝ) := {q | 0 ≤ q.2 ∧ q.2 ≤ (q.1.1 : ℝ)}
  have hS : MeasurableSet S := (measurableSet_le measurable_const measurable_snd).inter
    (measurableSet_le measurable_snd
      (measurable_subtype_coe.comp (measurable_fst.comp measurable_fst)))
  have heq : Function.uncurry
      (fun p : Set.Icc (1 : ℝ) 2 × CosineParam ↦ adversarialUniformDensity (p.1 : ℝ) μ p.2) =
      S.indicator (fun q ↦ (((q.1.1 : ℝ))⁻¹ + μ * Real.cos ((q.1.2 : ℝ) * q.2)) /
        (1 + μ * (q.1.1 : ℝ) * Real.sinc ((q.1.2 : ℝ) * (q.1.1 : ℝ)))) := by
    ext ⟨⟨lam, ω⟩, x⟩
    by_cases hx : x ∈ Set.Icc 0 (lam : ℝ)
    · have hq : ((lam, ω), x) ∈ S := hx
      rw [Function.uncurry_apply_pair, adversarialUniformDensity_of_mem_Icc hx,
        Set.indicator_of_mem hq]
    · have hq : ((lam, ω), x) ∉ S := hx
      rw [Function.uncurry_apply_pair, adversarialUniformDensity_of_notMem_Icc hx,
        Set.indicator_of_notMem hq]
  rw [heq]; refine Measurable.indicator (Continuous.measurable ?_) hS
  have hcont_lam : Continuous (fun q : (Set.Icc (1 : ℝ) 2 × CosineParam) × ℝ ↦ (q.1.1 : ℝ)) :=
    continuous_subtype_val.comp (continuous_fst.comp continuous_fst)
  have hcont_ω : Continuous (fun q : (Set.Icc (1 : ℝ) 2 × CosineParam) × ℝ ↦ (q.1.2 : ℝ)) :=
    continuous_subtype_val.comp (continuous_snd.comp continuous_fst)
  exact ((hcont_lam.inv₀ fun q ↦ by linarith [q.1.1.2.1]).add
    (continuous_const.mul (Real.continuous_cos.comp (hcont_ω.mul continuous_snd)))).div
    (continuous_const.add ((continuous_const.mul hcont_lam).mul
      (Real.continuous_sinc.comp (hcont_ω.mul hcont_lam))))
    fun q ↦ (adversarialDenom_pos q.1.1.2 hμ q.1.2).ne'

/-- Exact cumulative distribution function of `adversarialUniformDensity lam μ ω` on `[0, λ]`. -/
theorem cdf_adversarialUniformDensity_of_mem_Icc {lam μ : ℝ}
    (hlam : lam ∈ Set.Icc (1 : ℝ) 2) (hμ : μ ∈ Set.Ioo (0 : ℝ) (1 / 2))
    (ω : CosineParam) {x : ℝ} (hx : x ∈ Set.Icc 0 lam) :
    cdf (densityMeasure (adversarialUniformDensity lam μ ω)) x =
      (x / lam + μ * x * Real.sinc ((ω : ℝ) * x)) /
        (1 + μ * lam * Real.sinc ((ω : ℝ) * lam)) :=
  cdf_adversarial_of_mem_Icc_of_bounds (by linarith [hlam.1]) (adversarialDenom_pos hlam hμ)
    (fun ω u _ ↦ (adversarialNum_pos hlam hμ ω u).le) ω hx

/-- Along any oscillation sequence `ωs` diverging to `∞`, the adversarial model distributions
`H_{λ, ω_j}` converge weakly to `G_λ = H_{λ, 0}`. -/
theorem tendsto_weakDist_adversarialUniformDensity_zero_of_tendsto_atTop {lam μ : ℝ}
    (hlam : lam ∈ Set.Icc (1 : ℝ) 2) (hμ : μ ∈ Set.Ioo (0 : ℝ) (1 / 2))
    {ωs : ℕ → CosineParam} (hωs : Tendsto (fun j ↦ (ωs j : ℝ)) atTop atTop) :
    Tendsto (fun j ↦ weakDist
      (densityMeasure (adversarialUniformDensity lam μ (ωs j)))
      (densityMeasure (adversarialUniformDensity lam μ ⟨0, le_rfl⟩))) atTop (𝓝 0) :=
  tendsto_weakDist_adversarial_zero_of_bounds (by linarith [hlam.1]) (adversarialDenom_pos hlam hμ)
    (fun ω u _ ↦ (adversarialNum_pos hlam hμ ω u).le) hωs

/-- As `t → ∞`, the adversarial model distributions `H_{λ, t}` converge weakly to `H_{λ, 0}`. -/
theorem tendsto_weakDist_adversarialUniformDensity_atTop {lam μ : ℝ}
    (hlam : lam ∈ Set.Icc (1 : ℝ) 2) (hμ : μ ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    Tendsto (fun t : ℝ ↦ weakDist
      (densityMeasure (adversarialUniformDensity lam μ ⟨max t 0, le_max_right _ _⟩))
      (densityMeasure (adversarialUniformDensity lam μ ⟨0, le_rfl⟩))) atTop (𝓝 0) := by
  rw [tendsto_iff_seq_tendsto]; intro ts hts
  refine tendsto_weakDist_adversarialUniformDensity_zero_of_tendsto_atTop hlam hμ
    (ωs := fun j ↦ ⟨max (ts j) 0, le_max_right _ _⟩) (hts.congr' ?_)
  filter_upwards [hts.eventually_ge_atTop 0] with j hj using (max_eq_left hj).symm

/-- Along any oscillation sequence `ωs` diverging to `∞`, `adversarialUniformDensity lam μ (ωs j)`
fails to converge in Hellinger distance to any Lebesgue probability density `g`. -/
theorem not_exists_tendsto_hellinger_adversarialUniformDensity_of_atTop {lam μ : ℝ}
    (hlam : lam ∈ Set.Icc (1 : ℝ) 2) (hμ : μ ∈ Set.Ioo (0 : ℝ) (1 / 2))
    {ωs : ℕ → CosineParam} (hωs : Tendsto (fun j ↦ (ωs j : ℝ)) atTop atTop) :
    ¬ ∃ g : ℝ → ℝ, IsLebesgueDensity g ∧
      Tendsto (fun j ↦ densityHellingerDist (adversarialUniformDensity lam μ (ωs j)) g)
        atTop (𝓝 0) :=
  not_exists_tendsto_hellinger_adversarial_of_bounds (by linarith [hlam.1]) hμ.1
    (adversarialDenom_pos hlam hμ) (fun ω u _ ↦ (adversarialNum_pos hlam hμ ω u).le) hωs

/-- As `t → ∞`, `adversarialUniformDensity lam μ` fails to converge in Hellinger distance to any
Lebesgue probability density `g`. -/
theorem not_exists_tendsto_hellinger_adversarialUniformDensity_atTop {lam μ : ℝ}
    (hlam : lam ∈ Set.Icc (1 : ℝ) 2) (hμ : μ ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    ¬ ∃ g : ℝ → ℝ, IsLebesgueDensity g ∧
      Tendsto (fun t : ℝ ↦ densityHellingerDist
        (adversarialUniformDensity lam μ ⟨max t 0, le_max_right _ _⟩) g) atTop (𝓝 0) := by
  rintro ⟨g, hg, hdh⟩
  refine not_exists_tendsto_hellinger_adversarialUniformDensity_of_atTop hlam hμ
    (ωs := fun j : ℕ ↦ ⟨(j : ℝ), Nat.cast_nonneg j⟩) tendsto_natCast_atTop_atTop ⟨g, hg, ?_⟩
  refine (hdh.comp tendsto_natCast_atTop_atTop).congr fun j ↦ ?_
  dsimp only [Function.comp_apply]; congr 2; exact Subtype.ext (max_eq_left (Nat.cast_nonneg j))

/-- For every `λ ∈ [1, 2]` and `μ ∈ (0, 1 / 2)`, the slice `ω ↦ adversarialUniformDensity λ μ ω`
is sequentially unidentifiable at `ω = 0`. -/
theorem not_isSeqIdentifiableAt_adversarialUniformDensity_zero {lam μ : ℝ}
    (hlam : lam ∈ Set.Icc (1 : ℝ) 2) (hμ : μ ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    ¬ IsSeqIdentifiableAt (adversarialUniformDensity lam μ) ⟨0, le_rfl⟩ :=
  not_isSeqIdentifiableAt_zero_of_weakDist
    (tendsto_weakDist_adversarialUniformDensity_zero_of_tendsto_atTop hlam hμ
      tendsto_natCast_atTop_atTop)

/-- Across the entire continuum `λ ∈ [1, 2]`, the two-parameter family
`p ↦ adversarialUniformDensity p.1 μ p.2` on `[1, 2] × [0, ∞)` is sequentially unidentifiable at
every baseline point `(λ, 0)`. -/
theorem not_isSeqIdentifiableAt_adversarialUniformModel {μ : ℝ}
    (hμ : μ ∈ Set.Ioo (0 : ℝ) (1 / 2)) (lam : Set.Icc (1 : ℝ) 2) :
    ¬ IsSeqIdentifiableAt
      (fun p : Set.Icc (1 : ℝ) 2 × CosineParam ↦ adversarialUniformDensity (p.1 : ℝ) μ p.2)
      (lam, ⟨0, le_rfl⟩) := by
  rw [isSeqIdentifiableAt_iff]; intro hseq
  let ps : ℕ → Set.Icc (1 : ℝ) 2 × CosineParam := fun j ↦ (lam, ⟨(j : ℝ), Nat.cast_nonneg j⟩)
  have hd := hseq ps (tendsto_weakDist_adversarialUniformDensity_zero_of_tendsto_atTop lam.2 hμ
    (ωs := fun j : ℕ ↦ ⟨(j : ℝ), Nat.cast_nonneg j⟩) tendsto_natCast_atTop_atTop)
  rw [show (fun j ↦ dist (ps j) (lam, ⟨0, le_rfl⟩)) = fun j : ℕ ↦ (j : ℝ) by
    ext j; simp [ps, Prod.dist_eq, Subtype.dist_eq]] at hd
  exact not_tendsto_nhds_of_tendsto_atTop tendsto_natCast_atTop_atTop 0 hd

end Papers.arxiv_2504_11360
