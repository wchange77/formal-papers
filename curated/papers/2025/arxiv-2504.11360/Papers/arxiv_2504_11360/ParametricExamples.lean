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

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.Geometry.Convex.ConvexSpace.CompactSpaceStdSimplex
public import Mathlib.MeasureTheory.Measure.OpenPos
public import Mathlib.Probability.Distributions.Exponential
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Papers.arxiv_2504_11360.SequentialConsistency

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
import Mathlib.Topology.Instances.EReal.Lemmas

/-!
# Sequential Identifiability and Consistency of Classical Parametric Families

This module formalizes Examples 1–3 of the paper, proving model measurability,
parameter–Hellinger metric equivalence, global sequential identifiability, and Bayesian posterior
consistency under Kullback–Leibler prior support for canonical exponential families (exemplified by
the exponential rate model), the uniform scale model on `[0, θ]`, and `K`-component normal mixture
models `ℱ^K`, together with concrete full-support non-vacuity priors, under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2504_11360.expFamilyDensity`,
  `Papers.arxiv_2504_11360.isLebesgueDensity_expFamilyDensity`,
  `Papers.arxiv_2504_11360.expRateDensity`,
  `Papers.arxiv_2504_11360.isDensityModel_expRateDensity`,
  `Papers.arxiv_2504_11360.isMetricHellingerEquiv_expRateDensity`,
  `Papers.arxiv_2504_11360.isSeqIdentifiable_expRateDensity`,
  `Papers.arxiv_2504_11360.isInKLS_expRateDensity_of_isOpenPosMeasure`,
  `Papers.arxiv_2504_11360.isPosteriorConsistentAt_expRateDensity`,
  `Papers.arxiv_2504_11360.expPosPrior`: canonical exponential families and the exponential rate
  model `exponentialPDFReal θ` on `(0, ∞)`, instantiated unconditionally on `expPosPrior`.
* `Papers.arxiv_2504_11360.uniformScaleDensity`,
  `Papers.arxiv_2504_11360.isDensityModel_uniformScaleDensity`,
  `Papers.arxiv_2504_11360.isMetricHellingerEquiv_uniformScaleDensity`,
  `Papers.arxiv_2504_11360.isSeqIdentifiable_uniformScaleDensity`,
  `Papers.arxiv_2504_11360.isInKLS_uniformScaleDensity_of_isOpenPosMeasure`,
  `Papers.arxiv_2504_11360.isPosteriorConsistentAt_uniformScaleDensity`: uniform scale family on
  `[0, θ]` for `θ ∈ (0, ∞)`, instantiated unconditionally on `expPosPrior`.
* `Papers.arxiv_2504_11360.normalMixtureDensity`, `Papers.arxiv_2504_11360.NormalMixtureSpace`,
  `Papers.arxiv_2504_11360.normalMixtureModel`,
  `Papers.arxiv_2504_11360.isDensityModel_normalMixtureModel`,
  `Papers.arxiv_2504_11360.isMetricHellingerEquiv_normalMixtureModel`,
  `Papers.arxiv_2504_11360.isSeqIdentifiable_normalMixtureModel`,
  `Papers.arxiv_2504_11360.isPosteriorConsistentAt_normalMixtureModel`: finite normal mixture
  models `ℱ^K` over `Convexity.StdSimplex ℝ (Fin K)` and `ProbabilityTheory.gaussianPDFReal 0 1`,
  sequential identifiability, and posterior consistency.

## Source correspondence

* `arxiv.tex`:
  Sections 4.2–4.4 (Examples 1–3, lines 527–553) and Section 6 discussion of degenerate Gaussian
  mixture boundary limits (line 745).

## Formalization Notes

None.
-/

public section

open Convexity Filter Function InformationTheory MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2504_11360

/-! ### 1. Canonical exponential families and the exponential rate model -/

/-- Canonical `p`-parameter exponential family density `h(x) * exp (⟪θ, T(x)⟫ - A(θ))` on `ℝ`. -/
noncomputable def expFamilyDensity {p : ℕ} (h : ℝ → ℝ) (T : ℝ → EuclideanSpace ℝ (Fin p))
    (logPartition : EuclideanSpace ℝ (Fin p) → ℝ) (θ : EuclideanSpace ℝ (Fin p)) (x : ℝ) : ℝ :=
  h x * Real.exp (inner ℝ θ (T x) - logPartition θ)

/-- Definitional formula for `expFamilyDensity`. -/
theorem expFamilyDensity_def {p : ℕ} (h : ℝ → ℝ) (T : ℝ → EuclideanSpace ℝ (Fin p))
    (logPartition : EuclideanSpace ℝ (Fin p) → ℝ) (θ : EuclideanSpace ℝ (Fin p)) :
    expFamilyDensity h T logPartition θ =
      fun x ↦ h x * Real.exp (inner ℝ θ (T x) - logPartition θ) := by rfl

/-- Pointwise evaluation of `expFamilyDensity`. -/
@[simp, grind =]
theorem expFamilyDensity_apply {p : ℕ} (h : ℝ → ℝ) (T : ℝ → EuclideanSpace ℝ (Fin p))
    (logPartition : EuclideanSpace ℝ (Fin p) → ℝ) (θ : EuclideanSpace ℝ (Fin p)) (x : ℝ) :
    expFamilyDensity h T logPartition θ x =
      h x * Real.exp (inner ℝ θ (T x) - logPartition θ) := by rfl

/-- When `h` is measurable and nonnegative, `T` is measurable, and the unnormalized exponential
tilting integrates to `exp (logPartition θ)`, `expFamilyDensity h T logPartition θ` is a Lebesgue
probability density. -/
theorem isLebesgueDensity_expFamilyDensity {p : ℕ} {h : ℝ → ℝ}
    {T : ℝ → EuclideanSpace ℝ (Fin p)} {logPartition : EuclideanSpace ℝ (Fin p) → ℝ}
    {θ : EuclideanSpace ℝ (Fin p)} (hh_meas : Measurable h) (hh_nn : ∀ x, 0 ≤ h x)
    (hT_meas : Measurable T)
    (hnorm : ∫ x, h x * Real.exp (inner ℝ θ (T x)) = Real.exp (logPartition θ)) :
    IsLebesgueDensity (expFamilyDensity h T logPartition θ) := by
  rw [isLebesgueDensity_iff]
  refine ⟨hh_meas.mul (((continuous_const.inner continuous_id).measurable.comp hT_meas).sub
    measurable_const).exp, fun x ↦ mul_nonneg (hh_nn x) (Real.exp_nonneg _), ?_⟩
  have hcongr : expFamilyDensity h T logPartition θ =
      fun x ↦ (h x * Real.exp (inner ℝ θ (T x))) * Real.exp (-logPartition θ) := by
    ext x; rw [expFamilyDensity_apply, sub_eq_add_neg, Real.exp_add, mul_assoc]
  rw [hcongr, integral_mul_const, hnorm, ← Real.exp_add, add_neg_cancel, Real.exp_zero]

/-- The exponential rate density `exponentialPDFReal θ` (`θ * exp (-θ * x)` on `[0, ∞)`) for
`θ ∈ Set.Ioi (0 : ℝ)`. -/
noncomputable def expRateDensity (θ : Set.Ioi (0 : ℝ)) (x : ℝ) : ℝ :=
  exponentialPDFReal (θ : ℝ) x

/-- Definitional formula for `expRateDensity` in terms of `ProbabilityTheory.exponentialPDFReal`. -/
theorem expRateDensity_def (θ : Set.Ioi (0 : ℝ)) :
    expRateDensity θ = exponentialPDFReal (θ : ℝ) := by rfl

/-- Pointwise evaluation of `expRateDensity`. -/
@[simp, grind =]
theorem expRateDensity_apply (θ : Set.Ioi (0 : ℝ)) (x : ℝ) :
    expRateDensity θ x = if 0 ≤ x then (θ : ℝ) * Real.exp (-(θ : ℝ) * x) else 0 := by
  simp [expRateDensity, exponentialPDFReal, gammaPDFReal, neg_mul]

/-- Realization of `expRateDensity` as a `1`-dimensional `expFamilyDensity` on `(0, ∞)`. -/
theorem expRateDensity_eq_expFamilyDensity (θ : Set.Ioi (0 : ℝ)) (x : ℝ) :
    expRateDensity θ x = expFamilyDensity (p := 1) ((Ici (0 : ℝ)).indicator 1)
      (fun y ↦ WithLp.toLp 2 fun _ ↦ -y) (fun η ↦ -Real.log (η.ofLp 0))
      (WithLp.toLp 2 fun _ ↦ (θ : ℝ)) x := by
  rw [expRateDensity_apply, expFamilyDensity_apply]
  by_cases hx : 0 ≤ x
  · rw [ite_eq_left hx, Set.indicator_of_mem hx, Pi.one_apply, one_mul]
    have hinner : inner ℝ (WithLp.toLp 2 fun _ : Fin 1 ↦ (θ : ℝ))
        (WithLp.toLp 2 fun _ : Fin 1 ↦ -x) = -(θ : ℝ) * x := by
      simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]; ring
    rw [hinner, sub_neg_eq_add, add_comm]
    change (θ : ℝ) * Real.exp (-(θ : ℝ) * x) = Real.exp (Real.log (θ : ℝ) + -(θ : ℝ) * x)
    rw [Real.exp_add, Real.exp_log θ.2]
  · rw [ite_eq_right hx, Set.indicator_of_notMem hx, zero_mul]

private lemma expRateDensity_eq_indicator (θ : Set.Ioi (0 : ℝ)) :
    expRateDensity θ = (Ici 0).indicator (fun x ↦ (θ : ℝ) * Real.exp (-(θ : ℝ) * x)) := by
  ext x; by_cases hx : 0 ≤ x <;> simp [expRateDensity_apply, hx]

/-- Each member `expRateDensity θ` (`θ > 0`) is a Lebesgue probability density on `ℝ`. -/
theorem isLebesgueDensity_expRateDensity (θ : Set.Ioi (0 : ℝ)) :
    IsLebesgueDensity (expRateDensity θ) := by
  rw [isLebesgueDensity_iff, expRateDensity_eq_indicator]; have hθ_pos : 0 < (θ : ℝ) := θ.2
  refine ⟨((measurable_const.mul measurable_id).exp.const_mul (θ : ℝ)).indicator measurableSet_Ici,
    fun x ↦ Set.indicator_nonneg (fun _ _ ↦ mul_nonneg hθ_pos.le (Real.exp_nonneg _)) x, ?_⟩
  rw [integral_indicator measurableSet_Ici, integral_Ici_eq_integral_Ioi,
    integral_const_mul, integral_exp_mul_Ioi (neg_lt_zero.mpr hθ_pos) 0, mul_zero, Real.exp_zero]
  field_simp [hθ_pos.ne']

/-- `expRateDensity` is a jointly measurable parametric density model on `Set.Ioi (0 : ℝ)`. -/
theorem isDensityModel_expRateDensity : IsDensityModel expRateDensity := by
  rw [isDensityModel_iff]; refine ⟨?_, isLebesgueDensity_expRateDensity⟩
  have hcongr : Function.uncurry expRateDensity =
      {p : Set.Ioi (0 : ℝ) × ℝ | 0 ≤ p.2}.indicator
        (fun p ↦ (p.1 : ℝ) * Real.exp (-(p.1 : ℝ) * p.2)) := by
    ext ⟨θ, x⟩; by_cases hx : 0 ≤ x <;> simp [expRateDensity_apply, hx]
  rw [hcongr]
  exact ((measurable_subtype_coe.comp measurable_fst).mul
    (((measurable_subtype_coe.comp measurable_fst).neg.mul measurable_snd).exp)).indicator
      (measurableSet_le measurable_const measurable_snd)

/-- Closed-form squared Hellinger distance `2 * (√a - √b)^2 / (a + b)` for `expRateDensity`. -/
theorem sq_densityHellingerDist_expRateDensity (a b : Set.Ioi (0 : ℝ)) :
    densityHellingerDist (expRateDensity a) (expRateDensity b) ^ 2 =
      2 * (√(a : ℝ) - √(b : ℝ)) ^ 2 / ((a : ℝ) + (b : ℝ)) := by
  have ha : 0 < (a : ℝ) := a.2; have hb : 0 < (b : ℝ) := b.2
  rw [sq_densityHellingerDist_eq_two_sub_two_integral_sqrt_mul
    (isLebesgueDensity_expRateDensity a) (isLebesgueDensity_expRateDensity b)]
  have hprod : (fun x ↦ √(expRateDensity a x * expRateDensity b x)) = (Ici 0).indicator
      (fun x ↦ √((a : ℝ) * (b : ℝ)) * Real.exp (-(((a : ℝ) + (b : ℝ)) / 2) * x)) := by
    ext x; by_cases hx : 0 ≤ x
    · rw [expRateDensity_apply, expRateDensity_apply, ite_eq_left hx, ite_eq_left hx,
        Set.indicator_of_mem hx]
      have hmul : (a : ℝ) * Real.exp (-(a : ℝ) * x) * ((b : ℝ) * Real.exp (-(b : ℝ) * x)) =
          ((a : ℝ) * (b : ℝ)) * (Real.exp (-(((a : ℝ) + (b : ℝ)) / 2) * x)) ^ 2 := by
        rw [sq, mul_mul_mul_comm, ← Real.exp_add, ← Real.exp_add]; congr 2; ring
      rw [hmul, Real.sqrt_mul (mul_nonneg ha.le hb.le), Real.sqrt_sq (Real.exp_nonneg _)]
    · simp [expRateDensity_apply, hx]
  have hab_pos : 0 < (a : ℝ) + (b : ℝ) := add_pos ha hb
  rw [hprod, integral_indicator measurableSet_Ici, integral_Ici_eq_integral_Ioi,
    integral_const_mul, integral_exp_mul_Ioi (by linarith) 0, mul_zero, Real.exp_zero,
    Real.sqrt_mul ha.le (b : ℝ), sub_sq, Real.sq_sqrt ha.le, Real.sq_sqrt hb.le]
  field_simp [hab_pos.ne']; ring

/-- Equivalence of Euclidean parameter convergence and Hellinger convergence on `expRateDensity`. -/
theorem isMetricHellingerEquiv_expRateDensity : IsMetricHellingerEquiv expRateDensity := by
  rw [isMetricHellingerEquiv_iff]; intro θ θs; have hθ : 0 < (θ : ℝ) := θ.2
  refine ⟨fun hdist ↦ ?_, fun hhell ↦ ?_⟩
  · have hθs : Tendsto (fun k ↦ (θs k : ℝ)) atTop (𝓝 (θ : ℝ)) :=
      tendsto_iff_dist_tendsto_zero.mpr (by simpa only [Subtype.dist_eq] using hdist)
    have hsq : Tendsto (fun k ↦ densityHellingerDist (expRateDensity (θs k)) (expRateDensity θ) ^ 2)
        atTop (𝓝 0) := by
      simp_rw [sq_densityHellingerDist_expRateDensity]
      have hsub := ((Real.continuous_sqrt.tendsto (θ : ℝ)).comp hθs).sub_const (√(θ : ℝ))
      have hnum : Tendsto (fun k ↦ 2 * (√(θs k : ℝ) - √(θ : ℝ)) ^ 2) atTop (𝓝 0) := by
        simpa [sub_self] using (hsub.pow 2).const_mul 2
      simpa [Pi.div_def] using hnum.div (hθs.add_const (θ : ℝ)) (by linarith)
    simpa [Function.comp_def, Real.sqrt_sq (densityHellingerDist_nonneg _ _)] using
      (Real.continuous_sqrt.tendsto 0).comp hsq
  · have hsq : Tendsto (fun k ↦ densityHellingerDist (expRateDensity (θs k)) (expRateDensity θ) ^ 2)
        atTop (𝓝 0) := by simpa using hhell.pow 2
    simp_rw [sq_densityHellingerDist_expRateDensity] at hsq
    let q : ℕ → ℝ := fun k ↦ 2 * (√(θs k : ℝ) - √(θ : ℝ)) ^ 2 / ((θs k : ℝ) + (θ : ℝ))
    have hsq_mul : Tendsto (fun k ↦ 4 * (θ : ℝ) * q k) atTop (𝓝 0) := by
      simpa [q, mul_zero] using hsq.const_mul (4 * (θ : ℝ))
    have hdiff_sq : Tendsto (fun k ↦ (√(θs k : ℝ) - √(θ : ℝ)) ^ 2) atTop (𝓝 0) := by
      refine squeeze_zero' (Eventually.of_forall fun _ ↦ sq_nonneg _) ?_ hsq_mul
      filter_upwards [(tendsto_order.mp hsq).2 (1 / 2) (by norm_num)] with k hk
      have hθk : 0 < (θs k : ℝ) := (θs k).2
      have hsum_pos : 0 < (θs k : ℝ) + (θ : ℝ) := add_pos hθk hθ
      have h_eq : 2 * (√(θs k : ℝ) - √(θ : ℝ)) ^ 2 = q k * ((θs k : ℝ) + (θ : ℝ)) := by
        dsimp [q]; field_simp [hsum_pos.ne']
      have h0 : 0 ≤ (√(θs k : ℝ) - 2 * √(θ : ℝ)) ^ 2 := sq_nonneg _
      rw [sub_sq, Real.sq_sqrt hθk.le, mul_pow, Real.sq_sqrt hθ.le] at h0
      have h1 : 2 * (√(θs k : ℝ) - √(θ : ℝ)) ^ 2 =
          2 * (θs k : ℝ) - 4 * √(θs k : ℝ) * √(θ : ℝ) + 2 * (θ : ℝ) := by
        rw [sub_sq, Real.sq_sqrt hθk.le, Real.sq_sqrt hθ.le]; ring
      have hq_nn : 0 ≤ q k := by dsimp [q]; positivity
      have hq_lt : q k < 1 / 2 := hk; nlinarith
    have habs : Tendsto (fun k ↦ |√(θs k : ℝ) - √(θ : ℝ)|) atTop (𝓝 0) := by
      simpa [Function.comp_def, Real.sqrt_sq_eq_abs] using
        (Real.continuous_sqrt.tendsto 0).comp hdiff_sq
    have hsqrt_lim : Tendsto (fun k ↦ √(θs k : ℝ)) atTop (𝓝 (√(θ : ℝ))) :=
      tendsto_iff_dist_tendsto_zero.mpr (by simpa [Real.dist_eq] using habs)
    have hsq_lim := hsqrt_lim.pow 2
    have hcongr : (fun k ↦ √(θs k : ℝ) ^ 2) = fun k ↦ (θs k : ℝ) :=
      funext fun k ↦ Real.sq_sqrt (θs k).2.le
    rw [hcongr, Real.sq_sqrt hθ.le] at hsq_lim
    simpa only [Subtype.dist_eq] using tendsto_iff_dist_tendsto_zero.mp hsq_lim

/-- Cumulative distribution function of `expRateDensity θ` at any nonnegative point `x ≥ 0`. -/
theorem cdf_expRateDensity_of_nonneg (θ : Set.Ioi (0 : ℝ)) {x : ℝ} (hx : 0 ≤ x) :
    cdf (densityMeasure (expRateDensity θ)) x = 1 - Real.exp (-(θ : ℝ) * x) := by
  let _ := (isLebesgueDensity_expRateDensity θ).isProbabilityMeasure_densityMeasure
  have hθ_pos : 0 < (θ : ℝ) := θ.2
  have htail : (densityMeasure (expRateDensity θ)).real (Ioi x) = Real.exp (-(θ : ℝ) * x) := by
    rw [densityMeasure_real_apply (isLebesgueDensity_expRateDensity θ) measurableSet_Ioi]
    have hcongr : EqOn (expRateDensity θ) (fun t ↦ (θ : ℝ) * Real.exp (-(θ : ℝ) * t)) (Ioi x) :=
      fun t ht ↦ by rw [expRateDensity_apply, ite_eq_left (hx.trans (mem_Ioi.mp ht).le)]
    rw [setIntegral_congr_fun measurableSet_Ioi hcongr, integral_const_mul,
      integral_exp_mul_Ioi (neg_lt_zero.mpr hθ_pos) x]; field_simp [hθ_pos.ne']
  linarith [Measure.measureReal_Ioi_eq_one_sub_cdf (densityMeasure (expRateDensity θ)) x]

/-- Global sequential identifiability of the exponential rate model on `(0, ∞)`. -/
theorem isSeqIdentifiable_expRateDensity : IsSeqIdentifiable expRateDensity := by
  rw [isSeqIdentifiable_iff]; intro θ_star
  rw [isSeqIdentifiableAt_iff_tendsto_probabilityMeasure isLebesgueDensity_expRateDensity]
  intro θs hw
  have hcont : ContinuousAt
      (cdf (densityProbMeasure (isLebesgueDensity_expRateDensity θ_star) : Measure ℝ)) 1 := by
    rw [coe_densityProbMeasure]
    exact (isLebesgueDensity_expRateDensity θ_star).continuous_cdf_densityMeasure.continuousAt
  have hcdf := ProbabilityMeasure.tendsto_cdf_of_tendsto_of_continuousAt hw hcont
  simp only [coe_densityProbMeasure, cdf_expRateDensity_of_nonneg _ zero_le_one, mul_one] at hcdf
  have hexp : Tendsto (fun j ↦ Real.exp (-(θs j : ℝ))) atTop (𝓝 (Real.exp (-(θ_star : ℝ)))) := by
    simpa using hcdf.const_sub 1
  have hreal : Tendsto (fun j ↦ (θs j : ℝ)) atTop (𝓝 (θ_star : ℝ)) := by
    simpa [Function.comp_def, Real.log_exp] using
      ((Real.continuousAt_log (Real.exp_pos _).ne').tendsto.comp hexp).neg
  simpa only [Subtype.dist_eq] using tendsto_iff_dist_tendsto_zero.mp hreal

/-- Posterior consistency for `expRateDensity` at any parameter in the KL support of the prior. -/
theorem isPosteriorConsistentAt_expRateDensity {π₀ : Measure (Set.Ioi (0 : ℝ))}
    [IsProbabilityMeasure π₀] {θ_star : Set.Ioi (0 : ℝ)}
    (hkls : IsInKLS expRateDensity π₀ θ_star) :
    IsPosteriorConsistentAt expRateDensity π₀ θ_star :=
  isPosteriorConsistentAt_of_isSeqIdentifiableAt isDensityModel_expRateDensity hkls
    (isSeqIdentifiable_iff.mp isSeqIdentifiable_expRateDensity θ_star)

/-! ### 2. Uniform scale model on `[0, θ]` for `θ ∈ (0, ∞)` -/

/-- The uniform density `(Set.Icc 0 θ).indicator (fun _ ↦ θ⁻¹)` for `θ ∈ Set.Ioi (0 : ℝ)`. -/
noncomputable def uniformScaleDensity (θ : Set.Ioi (0 : ℝ)) (x : ℝ) : ℝ :=
  (Set.Icc 0 (θ : ℝ)).indicator (fun _ ↦ (θ : ℝ)⁻¹) x

/-- Definitional formula for `uniformScaleDensity`. -/
theorem uniformScaleDensity_def (θ : Set.Ioi (0 : ℝ)) :
    uniformScaleDensity θ = (Set.Icc 0 (θ : ℝ)).indicator (fun _ ↦ (θ : ℝ)⁻¹) := by rfl

/-- Pointwise evaluation of `uniformScaleDensity`. -/
@[simp, grind =]
theorem uniformScaleDensity_apply (θ : Set.Ioi (0 : ℝ)) (x : ℝ) :
    uniformScaleDensity θ x = (Set.Icc 0 (θ : ℝ)).indicator (fun _ ↦ (θ : ℝ)⁻¹) x := by rfl

/-- Each `uniformScaleDensity θ` (`θ > 0`) is a Lebesgue probability density on `ℝ`. -/
theorem isLebesgueDensity_uniformScaleDensity (θ : Set.Ioi (0 : ℝ)) :
    IsLebesgueDensity (uniformScaleDensity θ) := by
  rw [isLebesgueDensity_iff, uniformScaleDensity_def]; have hθ : 0 < (θ : ℝ) := θ.2
  refine ⟨measurable_const.indicator measurableSet_Icc,
    fun x ↦ Set.indicator_nonneg (fun _ _ ↦ inv_nonneg.mpr hθ.le) x, ?_⟩
  rw [integral_indicator measurableSet_Icc, setIntegral_const, Real.volume_real_Icc_of_le hθ.le,
    sub_zero, smul_eq_mul, mul_inv_cancel₀ hθ.ne']

/-- `uniformScaleDensity` is a jointly measurable parametric density model on `Set.Ioi (0 : ℝ)`. -/
theorem isDensityModel_uniformScaleDensity : IsDensityModel uniformScaleDensity := by
  rw [isDensityModel_iff]; refine ⟨?_, isLebesgueDensity_uniformScaleDensity⟩
  have hcongr : Function.uncurry uniformScaleDensity =
      {p : Set.Ioi (0 : ℝ) × ℝ | 0 ≤ p.2 ∧ p.2 ≤ (p.1 : ℝ)}.indicator (fun p ↦ (p.1 : ℝ)⁻¹) := by
    ext ⟨θ, x⟩; by_cases hx : 0 ≤ x ∧ x ≤ (θ : ℝ) <;> simp [uniformScaleDensity_apply, mem_Icc, hx]
  rw [hcongr]
  exact (measurable_subtype_coe.comp measurable_fst).inv.indicator
    ((measurableSet_le measurable_const measurable_snd).inter
      (measurableSet_le measurable_snd (measurable_subtype_coe.comp measurable_fst)))

/-- Closed-form $L^1$ distance `2 * (1 - a / b)` for `0 < a ≤ b` in `uniformScaleDensity`. -/
theorem integral_abs_sub_uniformScaleDensity_of_le {a b : Set.Ioi (0 : ℝ)}
    (hab : (a : ℝ) ≤ (b : ℝ)) :
    ∫ x, |uniformScaleDensity a x - uniformScaleDensity b x| = 2 * (1 - (a : ℝ) / (b : ℝ)) := by
  have ha : 0 < (a : ℝ) := a.2; have hb : 0 < (b : ℝ) := b.2
  rcases eq_or_lt_of_le hab with heq | hlt
  · obtain rfl : a = b := Subtype.ext heq; simp [div_self ha.ne']
  · rw [integral_abs_sub_eq_two_mul_measureReal_sub (isLebesgueDensity_uniformScaleDensity a)
      (isLebesgueDensity_uniformScaleDensity b)]
    have hinv_lt : (b : ℝ)⁻¹ < (a : ℝ)⁻¹ := inv_strictAnti₀ ha hlt
    have hset : {x : ℝ | uniformScaleDensity b x < uniformScaleDensity a x} = Icc 0 (a : ℝ) := by
      ext x; simp only [mem_ofPred_eq, uniformScaleDensity_apply]
      by_cases hxa : x ∈ Icc 0 (a : ℝ)
      · simp [hxa, show x ∈ Icc 0 (b : ℝ) from ⟨hxa.1, hxa.2.trans hlt.le⟩, hinv_lt]
      · simp [hxa, Set.indicator_nonneg (fun _ _ ↦ inv_nonneg.mpr hb.le) x]
    rw [hset, densityMeasure_real_apply (isLebesgueDensity_uniformScaleDensity a) measurableSet_Icc,
      densityMeasure_real_apply (isLebesgueDensity_uniformScaleDensity b) measurableSet_Icc]
    have ha_int : ∫ x in Icc 0 (a : ℝ), uniformScaleDensity a x = 1 := by
      rw [uniformScaleDensity_def, setIntegral_indicator measurableSet_Icc, inter_self,
        setIntegral_const, Real.volume_real_Icc_of_le ha.le, sub_zero, smul_eq_mul,
        mul_inv_cancel₀ ha.ne']
    have hb_int : ∫ x in Icc 0 (a : ℝ), uniformScaleDensity b x = (a : ℝ) / (b : ℝ) := by
      rw [uniformScaleDensity_def, setIntegral_indicator measurableSet_Icc,
        inter_eq_left.mpr (Icc_subset_Icc_right hlt.le), setIntegral_const,
        Real.volume_real_Icc_of_le ha.le, sub_zero, smul_eq_mul, div_eq_mul_inv]
    rw [ha_int, hb_int]

/-- Symmetric $L^1$ formula `2 * |a - b| / max a b` for `uniformScaleDensity`. -/
theorem integral_abs_sub_uniformScaleDensity (a b : Set.Ioi (0 : ℝ)) :
    ∫ x, |uniformScaleDensity a x - uniformScaleDensity b x| =
      2 * |(a : ℝ) - (b : ℝ)| / max (a : ℝ) (b : ℝ) := by
  have ha : 0 < (a : ℝ) := a.2; have hb : 0 < (b : ℝ) := b.2
  rcases le_total (a : ℝ) (b : ℝ) with hab | hba
  · rw [integral_abs_sub_uniformScaleDensity_of_le hab, max_eq_right hab,
      abs_of_nonpos (sub_nonpos.mpr hab)]; field_simp [hb.ne']; ring
  · have hcomm : (fun x ↦ |uniformScaleDensity a x - uniformScaleDensity b x|) =
        fun x ↦ |uniformScaleDensity b x - uniformScaleDensity a x| :=
      funext fun _ ↦ abs_sub_comm _ _
    rw [hcomm, integral_abs_sub_uniformScaleDensity_of_le hba, max_eq_left hba,
      abs_of_nonneg (sub_nonneg.mpr hba)]; field_simp [ha.ne']

/-- Equivalence of parameter convergence and Hellinger convergence on `uniformScaleDensity`. -/
theorem isMetricHellingerEquiv_uniformScaleDensity :
    IsMetricHellingerEquiv uniformScaleDensity := by
  rw [isMetricHellingerEquiv_iff]; intro θ θs; have hθ : 0 < (θ : ℝ) := θ.2
  rw [tendsto_densityHellingerDist_zero_iff_tendsto_l1
    (fun k ↦ isLebesgueDensity_uniformScaleDensity (θs k))
    (isLebesgueDensity_uniformScaleDensity θ)]; simp_rw [integral_abs_sub_uniformScaleDensity]
  refine ⟨fun hdist ↦ ?_, fun hl1 ↦ ?_⟩
  · have hmul_lim : Tendsto (fun k ↦ 2 / (θ : ℝ) * dist (θs k) θ) atTop (𝓝 0) := by
      simpa [mul_zero] using hdist.const_mul (2 / (θ : ℝ))
    refine squeeze_zero (fun k ↦ ?_) (fun k ↦ ?_) hmul_lim
    · have hmax_pos : 0 < max (θs k : ℝ) (θ : ℝ) := lt_of_lt_of_le hθ (le_max_right _ _); positivity
    · have hdist_eq : |(θs k : ℝ) - (θ : ℝ)| = dist (θs k) θ := rfl
      rw [hdist_eq, div_mul_eq_mul_div]
      exact div_le_div_of_nonneg_left (mul_nonneg zero_le_two dist_nonneg) hθ (le_max_right _ _)
  · have hl1_mul : Tendsto
        (fun k ↦ (θ : ℝ) * (2 * |(θs k : ℝ) - (θ : ℝ)| / max (θs k : ℝ) (θ : ℝ)))
        atTop (𝓝 0) := by simpa [mul_zero] using hl1.const_mul (θ : ℝ)
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ dist_nonneg) ?_ hl1_mul
    filter_upwards [(tendsto_order.mp hl1).2 1 zero_lt_one] with k hk
    set q := 2 * |(θs k : ℝ) - (θ : ℝ)| / max (θs k : ℝ) (θ : ℝ)
    have hmax_pos : 0 < max (θs k : ℝ) (θ : ℝ) := lt_of_lt_of_le hθ (le_max_right _ _)
    have h_eq : 2 * dist (θs k) θ = q * max (θs k : ℝ) (θ : ℝ) := by
      change 2 * |(θs k : ℝ) - (θ : ℝ)| = _; dsimp [q]; field_simp [hmax_pos.ne']
    have hmax_le : max (θs k : ℝ) (θ : ℝ) ≤ (θ : ℝ) + dist (θs k) θ := by
      change max (θs k : ℝ) (θ : ℝ) ≤ (θ : ℝ) + |(θs k : ℝ) - (θ : ℝ)|
      exact max_le (by linarith [le_abs_self ((θs k : ℝ) - (θ : ℝ))])
        (by linarith [abs_nonneg ((θs k : ℝ) - (θ : ℝ))])
    have hq_nn : 0 ≤ q := by dsimp [q]; positivity
    have hq_lt : q < 1 := hk; nlinarith [dist_nonneg (x := θs k) (y := θ)]

/-- Cumulative distribution function `min (x / θ) 1` of `uniformScaleDensity θ` at `x ≥ 0`. -/
theorem cdf_uniformScaleDensity_of_nonneg (θ : Set.Ioi (0 : ℝ)) {x : ℝ} (hx : 0 ≤ x) :
    cdf (densityMeasure (uniformScaleDensity θ)) x = min (x / (θ : ℝ)) 1 := by
  let _ := (isLebesgueDensity_uniformScaleDensity θ).isProbabilityMeasure_densityMeasure
  have hθ : 0 < (θ : ℝ) := θ.2
  rw [cdf_eq_real, densityMeasure_real_apply (isLebesgueDensity_uniformScaleDensity θ)
    measurableSet_Iic, uniformScaleDensity_def, setIntegral_indicator measurableSet_Icc]
  have hinter : Iic x ∩ Icc 0 (θ : ℝ) = Icc 0 (min x (θ : ℝ)) := by
    ext t; simp only [mem_inter_iff, mem_Iic, mem_Icc, le_min_iff]; tauto
  rw [hinter, setIntegral_const, Real.volume_real_Icc_of_le (le_min hx hθ.le), sub_zero,
    smul_eq_mul]
  rcases le_total x (θ : ℝ) with hxθ | hθx
  · rw [min_eq_left hxθ, min_eq_left ((div_le_one hθ).mpr hxθ), div_eq_mul_inv]
  · rw [min_eq_right hθx, mul_inv_cancel₀ hθ.ne', min_eq_right ((one_le_div hθ).mpr hθx)]

/-- Global sequential identifiability of the uniform scale model on `(0, ∞)`. -/
theorem isSeqIdentifiable_uniformScaleDensity : IsSeqIdentifiable uniformScaleDensity := by
  rw [isSeqIdentifiable_iff]; intro θ_star
  rw [isSeqIdentifiableAt_iff_tendsto_probabilityMeasure isLebesgueDensity_uniformScaleDensity]
  intro θs hw; have hθ_star : 0 < (θ_star : ℝ) := θ_star.2
  let x₀ : ℝ := (θ_star : ℝ) / 2; have hx₀_pos : 0 < x₀ := half_pos hθ_star
  have hcont : ContinuousAt
      (cdf (densityProbMeasure (isLebesgueDensity_uniformScaleDensity θ_star) : Measure ℝ)) x₀ := by
    rw [coe_densityProbMeasure]
    exact (isLebesgueDensity_uniformScaleDensity θ_star).continuous_cdf_densityMeasure.continuousAt
  have hcdf := ProbabilityMeasure.tendsto_cdf_of_tendsto_of_continuousAt hw hcont
  simp only [coe_densityProbMeasure, cdf_uniformScaleDensity_of_nonneg _ hx₀_pos.le] at hcdf
  have hstar_val : min (x₀ / (θ_star : ℝ)) 1 = (1 : ℝ) / 2 := by
    have hdiv : x₀ / (θ_star : ℝ) = 1 / 2 := by dsimp [x₀]; field_simp [hθ_star.ne']
    rw [hdiv, min_eq_left (by norm_num)]
  rw [hstar_val] at hcdf
  have hdiv_lim : Tendsto (fun j ↦ x₀ / (θs j : ℝ)) atTop (𝓝 (1 / 2)) :=
    hcdf.congr' (((tendsto_order.mp hcdf).2 1 (by norm_num)).mono fun j hj ↦ min_eq_left <|
      le_of_not_gt fun hgt ↦ lt_irrefl _ (min_eq_right hgt.le ▸ hj))
  have hreal : Tendsto (fun j ↦ (θs j : ℝ)) atTop (𝓝 (θ_star : ℝ)) := by
    have h1 : Tendsto (fun j ↦ x₀ / (x₀ / (θs j : ℝ))) atTop (𝓝 (x₀ / (1 / 2))) :=
      tendsto_const_nhds.div hdiv_lim (by norm_num)
    have h_eq : (fun j ↦ x₀ / (x₀ / (θs j : ℝ))) = fun j ↦ (θs j : ℝ) := funext fun j ↦ by
      have hθj : 0 < (θs j : ℝ) := (θs j).2; field_simp [hx₀_pos.ne', hθj.ne']
    have h_star : x₀ / (1 / 2 : ℝ) = (θ_star : ℝ) := by dsimp [x₀]; ring
    rwa [h_eq, h_star] at h1
  simpa only [Subtype.dist_eq] using tendsto_iff_dist_tendsto_zero.mp hreal

/-- Posterior consistency for `uniformScaleDensity` at any parameter in the KL support of `π₀`. -/
theorem isPosteriorConsistentAt_uniformScaleDensity {π₀ : Measure (Set.Ioi (0 : ℝ))}
    [IsProbabilityMeasure π₀] {θ_star : Set.Ioi (0 : ℝ)}
    (hkls : IsInKLS uniformScaleDensity π₀ θ_star) :
    IsPosteriorConsistentAt uniformScaleDensity π₀ θ_star :=
  isPosteriorConsistentAt_of_isSeqIdentifiableAt isDensityModel_uniformScaleDensity hkls
    (isSeqIdentifiable_iff.mp isSeqIdentifiable_uniformScaleDensity θ_star)

/-- Standard unit-rate exponential probability prior `e^{-θ} dθ` on `Set.Ioi (0 : ℝ)`. -/
noncomputable def expPosPrior : Measure (Set.Ioi (0 : ℝ)) :=
  (Measure.comap (Subtype.val : Set.Ioi (0 : ℝ) → ℝ) volume).withDensity
    fun θ ↦ ENNReal.ofReal (Real.exp (-(θ : ℝ)))

/-- Definitional formula for `expPosPrior`. -/
theorem expPosPrior_def :
    expPosPrior = (Measure.comap (Subtype.val : Set.Ioi (0 : ℝ) → ℝ) volume).withDensity
      fun θ ↦ ENNReal.ofReal (Real.exp (-(θ : ℝ))) := by rfl

/-- `expPosPrior` is a probability measure on `(0, ∞)`. -/
instance instIsProbabilityMeasureExpPosPrior : IsProbabilityMeasure expPosPrior := by
  refine ⟨?_⟩
  rw [expPosPrior_def, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    lintegral_subtype_comap measurableSet_Ioi (fun t : ℝ ↦ ENNReal.ofReal (Real.exp (-t))),
    ← ofReal_integral_eq_lintegral_ofReal (integrableOn_exp_neg_Ioi 0)
      (ae_of_all _ fun _ ↦ Real.exp_nonneg _),
    integral_exp_neg_Ioi_zero, ENNReal.ofReal_one]

/-- `expPosPrior` assigns strictly positive mass to every nonempty open subset of `(0, ∞)`. -/
instance instIsOpenPosMeasureExpPosPrior : expPosPrior.IsOpenPosMeasure := by
  refine ⟨fun U hU ⟨θ₀, hθ₀⟩ ↦ ?_⟩
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp hU θ₀ hθ₀
  set m : Measure (Set.Ioi (0 : ℝ)) := Measure.comap (Subtype.val : Set.Ioi (0 : ℝ) → ℝ) volume
  let J : Set (Set.Ioi (0 : ℝ)) := Subtype.val ⁻¹' Set.Icc (θ₀ : ℝ) ((θ₀ : ℝ) + r / 2)
  have hJ_sub : J ⊆ U := fun θ ⟨hlo, hhi⟩ ↦ hr_sub (by
    rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq, abs_of_nonneg (by linarith)]; linarith)
  have hvol_J : m J = ENNReal.ofReal (r / 2) := by
    rw [(MeasurableEmbedding.subtype_coe measurableSet_Ioi).comap_apply]
    have himg : Subtype.val '' J = Set.Icc (θ₀ : ℝ) ((θ₀ : ℝ) + r / 2) := by
      ext t; exact ⟨by rintro ⟨_, hθ, rfl⟩; exact hθ, fun ht ↦ ⟨⟨t, θ₀.2.trans_le ht.1⟩, ht, rfl⟩⟩
    rw [himg, Real.volume_Icc, add_sub_cancel_left]
  set c : ℝ≥0∞ := ENNReal.ofReal (Real.exp (-((θ₀ : ℝ) + r / 2)))
  have hpos : 0 < c * m J := by
    rw [hvol_J]
    exact ENNReal.mul_pos (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne'
      (ENNReal.ofReal_pos.mpr (half_pos hr_pos)).ne'
  rw [expPosPrior_def, withDensity_apply _ hU.measurableSet]
  refine (hpos.trans_le ?_).ne'
  calc c * m J = ∫⁻ _ in J, c ∂m := (setLIntegral_const J c).symm
    _ ≤ ∫⁻ θ in J, ENNReal.ofReal (Real.exp (-(θ : ℝ))) ∂m :=
        setLIntegral_mono (measurable_subtype_coe.neg.exp.ennreal_ofReal) fun θ hθ ↦
          ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (neg_le_neg hθ.2))
    _ ≤ ∫⁻ θ in U, ENNReal.ofReal (Real.exp (-(θ : ℝ))) ∂m := lintegral_mono_set hJ_sub

/-- Closed-form Kullback–Leibler divergence `log (a / b) + b / a - 1` for `expRateDensity`. -/
theorem densityKL_expRateDensity (a b : Set.Ioi (0 : ℝ)) :
    densityKL (expRateDensity a) (expRateDensity b) =
      ENNReal.ofReal (Real.log ((a : ℝ) / (b : ℝ)) + (b : ℝ) / (a : ℝ) - 1) := by
  have ha : 0 < (a : ℝ) := a.2; have hb : 0 < (b : ℝ) := b.2
  have hf := isLebesgueDensity_expRateDensity a; have hg := isLebesgueDensity_expRateDensity b
  have hsupp : ∀ᵐ x ∂volume, 0 < expRateDensity a x → 0 < expRateDensity b x :=
    ae_of_all _ fun x hx ↦ by
      by_cases h0 : 0 ≤ x
      · rw [expRateDensity_apply, ite_eq_left h0]; exact mul_pos hb (Real.exp_pos _)
      · rw [expRateDensity_apply, ite_eq_right h0] at hx; exact (lt_irrefl 0 hx).elim
  have hmean : IntegrableOn (fun x : ℝ ↦ (a : ℝ) * x * Real.exp (-(a : ℝ) * x)) (Ioi 0) volume ∧
      ∫ x in Ioi (0 : ℝ), (a : ℝ) * x * Real.exp (-(a : ℝ) * x) = (a : ℝ)⁻¹ := by
    have hint :
        IntegrableOn (fun x : ℝ ↦ (a : ℝ) * x * Real.exp (-(a : ℝ) * x)) (Ioi 0) volume := by
      refine ((integrableOn_exp_mul_Ioi (neg_lt_zero.mpr (half_pos ha)) 0).const_mul 2).mono'
        ((measurable_const.mul measurable_id).mul
          (measurable_const.mul measurable_id).exp).aestronglyMeasurable
        ((ae_restrict_mem measurableSet_Ioi).mono fun x hx ↦ ?_)
      have hx_pos : 0 < x := hx
      rw [Real.norm_of_nonneg (by positivity)]
      have hlin : (a : ℝ) * x ≤ 2 * Real.exp ((a : ℝ) / 2 * x) := by
        have := Real.add_one_le_exp ((a : ℝ) / 2 * x); linarith
      calc (a : ℝ) * x * Real.exp (-(a : ℝ) * x)
          ≤ 2 * Real.exp ((a : ℝ) / 2 * x) * Real.exp (-(a : ℝ) * x) :=
            mul_le_mul_of_nonneg_right hlin (Real.exp_nonneg _)
        _ = 2 * Real.exp (-((a : ℝ) / 2) * x) := by
            rw [mul_assoc, ← Real.exp_add]; congr 2; ring
    refine ⟨hint, ?_⟩
    have hd : ∀ x ∈ Ici (0 : ℝ), HasDerivAt (fun u ↦ -(u + (a : ℝ)⁻¹) * Real.exp (-(a : ℝ) * u))
        ((a : ℝ) * x * Real.exp (-(a : ℝ) * x)) x := fun x _ ↦ by
      have h1 := ((hasDerivAt_id' x).add_const (a : ℝ)⁻¹).neg.mul
        (((hasDerivAt_id' x).const_mul (-(a : ℝ))).exp)
      convert h1 using 1; dsimp only [Pi.neg_apply]; field_simp [ha.ne']; ring
    have htend : Tendsto (fun u : ℝ ↦ -(u + (a : ℝ)⁻¹) * Real.exp (-(a : ℝ) * u)) atTop (𝓝 0) := by
      have h1 : Tendsto (fun u : ℝ ↦ -((a : ℝ)⁻¹ * ((a : ℝ) * u * Real.exp (-((a : ℝ) * u)))) -
          (a : ℝ)⁻¹ * Real.exp (-((a : ℝ) * u))) atTop (𝓝 0) := by
        have hm := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp
          (tendsto_id.const_mul_atTop ha)
        have he := Real.tendsto_exp_atBot.comp
          (tendsto_neg_atTop_atBot.comp (tendsto_id.const_mul_atTop ha))
        simpa [Function.comp_def, pow_one] using (hm.const_mul (a : ℝ)⁻¹).neg.sub
          (he.const_mul (a : ℝ)⁻¹)
      exact h1.congr fun u ↦ by field_simp [ha.ne']; ring
    simpa [ha.ne'] using integral_Ioi_of_hasDerivAt_of_tendsto' hd hint htend
  let rhs : ℝ → ℝ := (Ici (0 : ℝ)).indicator fun x ↦
    Real.log ((a : ℝ) / (b : ℝ)) * ((a : ℝ) * Real.exp (-(a : ℝ) * x)) +
      ((b : ℝ) - (a : ℝ)) * ((a : ℝ) * x * Real.exp (-(a : ℝ) * x))
  have hcongr : (fun x ↦ expRateDensity a x * Real.log (expRateDensity a x / expRateDensity b x)) =
      rhs := by
    ext x; dsimp [rhs]; by_cases hx : 0 ≤ x
    · rw [expRateDensity_apply, expRateDensity_apply, ite_eq_left hx, ite_eq_left hx,
        Set.indicator_of_mem hx,
        show (a : ℝ) * Real.exp (-(a : ℝ) * x) / ((b : ℝ) * Real.exp (-(b : ℝ) * x)) =
          ((a : ℝ) / (b : ℝ)) * Real.exp (((b : ℝ) - (a : ℝ)) * x) by
          rw [← div_mul_div_comm, ← Real.exp_sub]; congr 2; ring,
        Real.log_mul (div_pos ha hb).ne' (Real.exp_pos _).ne', Real.log_exp]
      ring
    · simp [expRateDensity_apply, hx]
  have hint_e :
      IntegrableOn (fun x : ℝ ↦ (a : ℝ) * Real.exp (-(a : ℝ) * x)) (Ici 0) volume := by
    rw [integrableOn_Ici_iff_integrableOn_Ioi]
    exact (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr ha) 0).const_mul (a : ℝ)
  have hint_m :
      IntegrableOn (fun x : ℝ ↦ (a : ℝ) * x * Real.exp (-(a : ℝ) * x)) (Ici 0) volume := by
    rw [integrableOn_Ici_iff_integrableOn_Ioi]; exact hmean.1
  have hint_rhs : Integrable rhs volume :=
    (integrable_indicator_iff measurableSet_Ici).mpr
      ((hint_e.const_mul _).add (hint_m.const_mul _))
  rw [densityKL_eq_ofReal_integral hf hg hsupp (hcongr.symm ▸ hint_rhs), hcongr]
  dsimp [rhs]
  rw [integral_indicator measurableSet_Ici, integral_add (hint_e.const_mul _) (hint_m.const_mul _),
    integral_const_mul, integral_const_mul, integral_const_mul, integral_Ici_eq_integral_Ioi,
    integral_Ici_eq_integral_Ioi, hmean.2,
    integral_exp_mul_Ioi (neg_lt_zero.mpr ha) 0, mul_zero, Real.exp_zero]
  congr 1; field_simp [ha.ne']; ring

/-- Every open-positive prior on `(0, ∞)` contains every `θ_star ∈ (0, ∞)` in its KL support for
`expRateDensity`. -/
theorem isInKLS_expRateDensity_of_isOpenPosMeasure {π₀ : Measure (Set.Ioi (0 : ℝ))}
    [π₀.IsOpenPosMeasure] (θ_star : Set.Ioi (0 : ℝ)) :
    IsInKLS expRateDensity π₀ θ_star := by
  rw [isInKLS_iff]; intro ε hε; have ha : 0 < (θ_star : ℝ) := θ_star.2
  have hc : ContinuousAt (fun b : Set.Ioi (0 : ℝ) ↦
      ENNReal.ofReal (Real.log ((θ_star : ℝ) / (b : ℝ)) + (b : ℝ) / (θ_star : ℝ) - 1)) θ_star :=
    (ENNReal.continuous_ofReal.continuousAt).comp (((ContinuousAt.log
      (continuousAt_const.div continuous_subtype_val.continuousAt ha.ne')
      (div_pos ha ha).ne').add (continuous_subtype_val.continuousAt.div_const _)).sub
        continuousAt_const)
  have hval : ENNReal.ofReal
      (Real.log ((θ_star : ℝ) / (θ_star : ℝ)) + (θ_star : ℝ) / (θ_star : ℝ) - 1) = 0 := by
    simp [div_self ha.ne']
  have hev : {b : Set.Ioi (0 : ℝ) | densityKL (expRateDensity θ_star) (expRateDensity b) <
      ENNReal.ofReal ε} ∈ 𝓝 θ_star := by
    simp_rw [densityKL_expRateDensity]
    exact (hval ▸ hc.tendsto).eventually (gt_mem_nhds (ENNReal.ofReal_pos.mpr hε))
  exact π₀.measure_pos_of_mem_nhds hev

/-- Concrete unconditional instantiation of posterior consistency for `expRateDensity` under
`expPosPrior`. -/
theorem isPosteriorConsistentAt_expRateDensity_expPosPrior (θ_star : Set.Ioi (0 : ℝ)) :
    IsPosteriorConsistentAt expRateDensity expPosPrior θ_star :=
  isPosteriorConsistentAt_expRateDensity (isInKLS_expRateDensity_of_isOpenPosMeasure θ_star)

/-- Exact Kullback–Leibler divergence `log (b / a)` for `uniformScaleDensity` when `0 < a ≤ b`. -/
theorem densityKL_uniformScaleDensity_of_le {a b : Set.Ioi (0 : ℝ)} (hab : (a : ℝ) ≤ (b : ℝ)) :
    densityKL (uniformScaleDensity a) (uniformScaleDensity b) =
      ENNReal.ofReal (Real.log ((b : ℝ) / (a : ℝ))) := by
  have ha : 0 < (a : ℝ) := a.2; have hb : 0 < (b : ℝ) := b.2
  have hf := isLebesgueDensity_uniformScaleDensity a
  have hg := isLebesgueDensity_uniformScaleDensity b
  have hsupp : ∀ᵐ x ∂volume, 0 < uniformScaleDensity a x → 0 < uniformScaleDensity b x :=
    ae_of_all _ fun x hx ↦ by
      by_cases hxa : x ∈ Icc 0 (a : ℝ)
      · have hxb : x ∈ Icc 0 (b : ℝ) := ⟨hxa.1, hxa.2.trans hab⟩
        rw [uniformScaleDensity_apply, Set.indicator_of_mem hxb]
        exact inv_pos.mpr hb
      · rw [uniformScaleDensity_apply, Set.indicator_of_notMem hxa] at hx
        exact (lt_irrefl 0 hx).elim
  have hcongr : (fun x ↦ uniformScaleDensity a x *
      Real.log (uniformScaleDensity a x / uniformScaleDensity b x)) =
      (Icc 0 (a : ℝ)).indicator (fun _ ↦ (a : ℝ)⁻¹ * Real.log ((b : ℝ) / (a : ℝ))) := by
    ext x; by_cases hxa : x ∈ Icc 0 (a : ℝ)
    · have hxb : x ∈ Icc 0 (b : ℝ) := ⟨hxa.1, hxa.2.trans hab⟩
      rw [uniformScaleDensity_apply, uniformScaleDensity_apply, Set.indicator_of_mem hxa,
        Set.indicator_of_mem hxb, Set.indicator_of_mem hxa, inv_div_inv]
    · simp [uniformScaleDensity_apply, hxa]
  have hint : Integrable
      ((Icc 0 (a : ℝ)).indicator (fun _ ↦ (a : ℝ)⁻¹ * Real.log ((b : ℝ) / (a : ℝ)))) volume :=
    (integrable_indicator_iff measurableSet_Icc).mpr
      (integrableOn_const (hs := measure_Icc_lt_top.ne))
  rw [densityKL_eq_ofReal_integral hf hg hsupp (hcongr.symm ▸ hint), hcongr,
    integral_indicator measurableSet_Icc, setIntegral_const, Real.volume_real_Icc_of_le ha.le,
    sub_zero, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ ha.ne', one_mul]

/-- Every open-positive prior on `(0, ∞)` contains every `θ_star ∈ (0, ∞)` in its KL support for
`uniformScaleDensity` (via the upper open ray `(θ_star, θ_star * exp ε)`). -/
theorem isInKLS_uniformScaleDensity_of_isOpenPosMeasure {π₀ : Measure (Set.Ioi (0 : ℝ))}
    [π₀.IsOpenPosMeasure] (θ_star : Set.Ioi (0 : ℝ)) :
    IsInKLS uniformScaleDensity π₀ θ_star := by
  rw [isInKLS_iff]; intro ε hε; have ha : 0 < (θ_star : ℝ) := θ_star.2
  let U : Set (Set.Ioi (0 : ℝ)) :=
    {b | (θ_star : ℝ) < (b : ℝ) ∧ (b : ℝ) < (θ_star : ℝ) * Real.exp ε}
  have hU_open : IsOpen U := (isOpen_lt continuous_const continuous_subtype_val).inter
    (isOpen_lt continuous_subtype_val continuous_const)
  have hU_ne : U.Nonempty := ⟨⟨(θ_star : ℝ) * Real.exp (ε / 2), mul_pos ha (Real.exp_pos _)⟩,
    lt_mul_of_one_lt_right ha (Real.one_lt_exp_iff.mpr (half_pos hε)),
    mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr (half_lt_self hε)) ha⟩
  refine (hU_open.measure_pos π₀ hU_ne).trans_le (measure_mono fun b hb ↦ ?_)
  rw [Set.mem_ofPred_eq, densityKL_uniformScaleDensity_of_le hb.1.le]
  exact (ENNReal.ofReal_lt_ofReal_iff hε).mpr
    ((Real.log_lt_iff_lt_exp (div_pos b.2 ha)).mpr ((div_lt_iff₀ ha).mpr (by linarith [hb.2])))

/-- Concrete unconditional instantiation of posterior consistency for `uniformScaleDensity` under
`expPosPrior`. -/
theorem isPosteriorConsistentAt_uniformScaleDensity_expPosPrior (θ_star : Set.Ioi (0 : ℝ)) :
    IsPosteriorConsistentAt uniformScaleDensity expPosPrior θ_star :=
  isPosteriorConsistentAt_uniformScaleDensity
    (isInKLS_uniformScaleDensity_of_isOpenPosMeasure θ_star)

/-! ### 3. Finite normal mixture models `ℱ^K` -/

/-- The `K`-component normal mixture density
`∑ k, w_k * √λ_k * φ(√λ_k * (x - μ_k))` with weights `w : StdSimplex ℝ (Fin K)`, means `μ`, and
precisions `lam`, where `φ = gaussianPDFReal 0 1` is the canonical standard normal density. -/
noncomputable def normalMixtureDensity {K : ℕ} (w : StdSimplex ℝ (Fin K)) (μ lam : Fin K → ℝ)
    (x : ℝ) : ℝ :=
  ∑ k, w.weights k * Real.sqrt (lam k) * gaussianPDFReal 0 1 (Real.sqrt (lam k) * (x - μ k))

/-- Definitional formula for `normalMixtureDensity`. -/
theorem normalMixtureDensity_def {K : ℕ} (w : StdSimplex ℝ (Fin K)) (μ lam : Fin K → ℝ) :
    normalMixtureDensity w μ lam = fun x ↦
      ∑ k, w.weights k * Real.sqrt (lam k) * gaussianPDFReal 0 1 (Real.sqrt (lam k) * (x - μ k)) :=
  by rfl

/-- Pointwise evaluation of `normalMixtureDensity`. -/
@[simp, grind =]
theorem normalMixtureDensity_apply {K : ℕ} (w : StdSimplex ℝ (Fin K)) (μ lam : Fin K → ℝ) (x : ℝ) :
    normalMixtureDensity w μ lam x =
      ∑ k, w.weights k * Real.sqrt (lam k) * gaussianPDFReal 0 1 (Real.sqrt (lam k) * (x - μ k)) :=
  by rfl

private lemma gaussianPDFReal_zero_one_apply (x : ℝ) :
    gaussianPDFReal 0 1 x = (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(x ^ 2) / 2) := by
  simp [gaussianPDFReal_def]

private lemma isLebesgueDensity_gaussianPDFReal_zero_one :
    IsLebesgueDensity (gaussianPDFReal 0 1) :=
  isLebesgueDensity_iff.mpr ⟨measurable_gaussianPDFReal 0 1, gaussianPDFReal_nonneg 0 1,
    integral_gaussianPDFReal_eq_one 0 one_ne_zero⟩

private noncomputable def normalCompPDF (μ lam x : ℝ) : ℝ :=
  Real.sqrt lam * gaussianPDFReal 0 1 (Real.sqrt lam * (x - μ))

@[simp]
private lemma normalCompPDF_apply (μ lam x : ℝ) :
    normalCompPDF μ lam x = Real.sqrt lam * gaussianPDFReal 0 1 (Real.sqrt lam * (x - μ)) := rfl

private lemma normalCompPDF_eq_gaussianPDFReal {μ lam : ℝ} (hlam : 0 < lam) (x : ℝ) :
    normalCompPDF μ lam x = gaussianPDFReal μ (⟨lam⁻¹, inv_nonneg.mpr hlam.le⟩ : ℝ≥0) x := by
  let v : ℝ≥0 := ⟨lam⁻¹, inv_nonneg.mpr hlam.le⟩
  have hv : (v : ℝ) = lam⁻¹ := rfl
  change normalCompPDF μ lam x = gaussianPDFReal μ v x
  rw [normalCompPDF_apply, gaussianPDFReal_zero_one_apply, gaussianPDFReal_def, hv]
  dsimp only
  have hsqrt : (√(2 * Real.pi * lam⁻¹))⁻¹ = √lam * (√(2 * Real.pi))⁻¹ := by
    rw [Real.sqrt_mul (by positivity), Real.sqrt_inv, mul_inv, inv_inv, mul_comm]
  have hexp_arg : -(x - μ) ^ 2 / (2 * lam⁻¹) = -((√lam * (x - μ)) ^ 2) / 2 := by
    rw [mul_pow, Real.sq_sqrt hlam.le]; field_simp [hlam.ne']
  rw [hsqrt, hexp_arg, mul_assoc]

private lemma isLebesgueDensity_normalCompPDF (μ : ℝ) {lam : ℝ} (hlam : 0 < lam) :
    IsLebesgueDensity (normalCompPDF μ lam) := by
  let v : ℝ≥0 := ⟨lam⁻¹, inv_nonneg.mpr hlam.le⟩
  have hv : v ≠ 0 := fun h0 ↦ inv_ne_zero hlam.ne' (congrArg NNReal.toReal h0)
  rw [isLebesgueDensity_iff, funext (normalCompPDF_eq_gaussianPDFReal hlam)]
  exact ⟨measurable_gaussianPDFReal μ v, gaussianPDFReal_nonneg μ v,
    integral_gaussianPDFReal_eq_one μ hv⟩

private lemma continuous_normalCompPDF (μ lam : ℝ) : Continuous (normalCompPDF μ lam) := by
  unfold normalCompPDF; simp_rw [gaussianPDFReal_zero_one_apply]; fun_prop

private lemma continuous_normalMixtureDensity {K : ℕ} (w : StdSimplex ℝ (Fin K))
    (μ lam : Fin K → ℝ) : Continuous (normalMixtureDensity w μ lam) := by
  rw [normalMixtureDensity_def]; refine continuous_finsetSum Finset.univ fun k _ ↦ ?_
  simpa [normalCompPDF, mul_assoc] using
    (continuous_normalCompPDF (μ k) (lam k)).const_mul (w.weights k)

/-- Every `normalMixtureDensity w μ lam` with `w : StdSimplex ℝ (Fin K)` and positive precisions
`lam > 0` is a continuous Lebesgue probability density on `ℝ`. -/
theorem isLebesgueDensity_normalMixtureDensity {K : ℕ} (w : StdSimplex ℝ (Fin K))
    {μ lam : Fin K → ℝ} (hlam : ∀ k, 0 < lam k) :
    IsLebesgueDensity (normalMixtureDensity w μ lam) := by
  rw [isLebesgueDensity_iff]
  refine ⟨(continuous_normalMixtureDensity w μ lam).measurable,
    fun x ↦ Finset.sum_nonneg fun k _ ↦
      mul_nonneg (mul_nonneg (w.weights_nonneg k) (Real.sqrt_nonneg _))
        (gaussianPDFReal_nonneg 0 1 _), ?_⟩
  have hcongr : normalMixtureDensity w μ lam =
      fun x ↦ ∑ k, w.weights k * normalCompPDF (μ k) (lam k) x :=
    funext fun x ↦ by simp [normalMixtureDensity_apply, mul_assoc]
  rw [hcongr, integral_finsetSum Finset.univ fun k _ ↦
    (isLebesgueDensity_normalCompPDF (μ k) (hlam k)).integrable.const_mul (w.weights k)]
  simp_rw [integral_const_mul, (isLebesgueDensity_normalCompPDF (μ _) (hlam _)).integral_eq_one,
    mul_one]
  exact w.total_of_fintype

/-- The space `ℱ^K` of `K`-component normal mixture densities on `ℝ`. -/
def NormalMixtureSpace (K : ℕ) : Type :=
  {f : ℝ → ℝ // ∃ (w : StdSimplex ℝ (Fin K)) (μ lam : Fin K → ℝ),
    (∀ k, 0 < lam k) ∧ f = normalMixtureDensity w μ lam}

/-- Canonical constructor packaging mixture weights `w : StdSimplex ℝ (Fin K)`, means `μ`, and
positive precisions `lam > 0` into an element of `NormalMixtureSpace K`. -/
noncomputable def NormalMixtureSpace.mk {K : ℕ} (w : StdSimplex ℝ (Fin K)) (μ lam : Fin K → ℝ)
    (hlam : ∀ k, 0 < lam k) : NormalMixtureSpace K :=
  ⟨normalMixtureDensity w μ lam, w, μ, lam, hlam, rfl⟩

/-- The canonical evaluation map of the `K`-component normal mixture model `ℱ^K`. -/
noncomputable def normalMixtureModel {K : ℕ} (f : NormalMixtureSpace K) : ℝ → ℝ := Subtype.val f

/-- Evaluation of `normalMixtureModel` on `NormalMixtureSpace.mk`. -/
@[simp, grind =]
theorem normalMixtureModel_mk {K : ℕ} (w : StdSimplex ℝ (Fin K)) (μ lam : Fin K → ℝ)
    (hlam : ∀ k, 0 < lam k) :
    normalMixtureModel (NormalMixtureSpace.mk w μ lam hlam) = normalMixtureDensity w μ lam := by
  rfl

/-- Every element of `NormalMixtureSpace K` is represented by mixture weights in
`StdSimplex ℝ (Fin K)`, component means, and positive precisions. -/
theorem exists_normalMixtureDensity {K : ℕ} (f : NormalMixtureSpace K) :
    ∃ (w : StdSimplex ℝ (Fin K)) (μ lam : Fin K → ℝ), (∀ k, 0 < lam k) ∧
      normalMixtureModel f = normalMixtureDensity w μ lam := f.2

/-- For `K ≥ 1`, `NormalMixtureSpace K` is inhabited (witnessed by `gaussianPDFReal 0 1`). -/
instance instNonemptyNormalMixtureSpace {K : ℕ} [NeZero K] : Nonempty (NormalMixtureSpace K) :=
  ⟨NormalMixtureSpace.mk (StdSimplex.single ⟨0, Nat.pos_of_ne_zero (NeZero.ne K)⟩) 0 1
    fun _ ↦ zero_lt_one⟩

/-- Every density in `NormalMixtureSpace K` is continuous on `ℝ`. -/
theorem continuous_normalMixtureModel {K : ℕ} (f : NormalMixtureSpace K) :
    Continuous (normalMixtureModel f) := by
  obtain ⟨_, w, μ, lam, -, rfl⟩ := f; exact continuous_normalMixtureDensity w μ lam

/-- Every member of `NormalMixtureSpace K` is a Lebesgue probability density on `ℝ`. -/
theorem isLebesgueDensity_normalMixtureModel {K : ℕ} (f : NormalMixtureSpace K) :
    IsLebesgueDensity (normalMixtureModel f) := by
  obtain ⟨_, w, μ, lam, hlam, rfl⟩ := f; exact isLebesgueDensity_normalMixtureDensity w hlam

/-- Hellinger metric space structure on `NormalMixtureSpace K`. -/
noncomputable instance instMetricSpaceNormalMixtureSpace (K : ℕ) :
    MetricSpace (NormalMixtureSpace K) where
  dist f g := densityHellingerDist (normalMixtureModel f) (normalMixtureModel g)
  dist_self f := densityHellingerDist_self (normalMixtureModel f)
  dist_comm f g := densityHellingerDist_comm (normalMixtureModel f) (normalMixtureModel g)
  dist_triangle f g h :=
    densityHellingerDist_triangle (isLebesgueDensity_normalMixtureModel f)
      (isLebesgueDensity_normalMixtureModel g) (isLebesgueDensity_normalMixtureModel h)
  eq_of_dist_eq_zero {f g} h0 := by
    have hf := isLebesgueDensity_normalMixtureModel f
    have hg := isLebesgueDensity_normalMixtureModel g
    have hl1_eq : ∫ x, |normalMixtureModel f x - normalMixtureModel g x| = 0 := le_antisymm
      (by linarith [integral_abs_sub_le_two_mul_densityHellingerDist hf hg])
      (integral_nonneg fun _ ↦ abs_nonneg _)
    have hae := (integral_eq_zero_iff_of_nonneg (fun _ ↦ abs_nonneg _)
      (hf.integrable.sub hg.integrable).abs).mp hl1_eq
    exact Subtype.ext (((continuous_normalMixtureModel f).ae_eq_iff_eq volume
      (continuous_normalMixtureModel g)).mp
      (hae.mono fun _ hx ↦ sub_eq_zero.mp (abs_eq_zero.mp hx)))

/-- Distance formula on `NormalMixtureSpace K`. -/
@[simp, grind =]
theorem dist_normalMixtureSpace {K : ℕ} (f g : NormalMixtureSpace K) :
    dist f g = densityHellingerDist (normalMixtureModel f) (normalMixtureModel g) := by rfl

/-- Borel measurable space instance on `NormalMixtureSpace K`. -/
noncomputable instance instMeasurableSpaceNormalMixtureSpace (K : ℕ) :
    MeasurableSpace (NormalMixtureSpace K) := borel (NormalMixtureSpace K)

/-- `NormalMixtureSpace K` is a `BorelSpace` under its Hellinger metric topology. -/
instance instBorelSpaceNormalMixtureSpace (K : ℕ) : BorelSpace (NormalMixtureSpace K) := ⟨rfl⟩

/-- Parameter metric convergence and Hellinger convergence coincide on `NormalMixtureSpace K`. -/
theorem isMetricHellingerEquiv_normalMixtureModel {K : ℕ} :
    IsMetricHellingerEquiv (normalMixtureModel (K := K)) := by
  rw [isMetricHellingerEquiv_iff]; exact fun _ _ ↦ Iff.rfl

/-- `normalMixtureModel` is a jointly Borel measurable parametric density model. -/
theorem isDensityModel_normalMixtureModel {K : ℕ} :
    IsDensityModel (normalMixtureModel (K := K)) := by
  rw [isDensityModel_iff]; refine ⟨?_, isLebesgueDensity_normalMixtureModel⟩
  let r : ℕ → ℝ := fun m ↦ 1 / ((m : ℝ) + 1)
  have hr_pos : ∀ m, 0 < r m := fun m ↦ by dsimp [r]; positivity
  let Φ : ℕ → NormalMixtureSpace K × ℝ → ℝ := fun m p ↦
    (2 * r m)⁻¹ * (densityMeasure (normalMixtureModel p.1)).real (Ioc (p.2 - r m) (p.2 + r m))
  have hΦ_cont : ∀ m, Continuous (Φ m) := fun m ↦
    continuous_const.mul <| continuous_iff_seqContinuous.mpr fun ps p₀ hps ↦ by
      have hg := isLebesgueDensity_normalMixtureModel p₀.1
      let _ := hg.isProbabilityMeasure_densityMeasure
      have h1 := tendsto_iff_dist_tendsto_zero.mp ((continuous_fst.tendsto p₀).comp hps)
      have hcdf_c : Continuous (fun x : ℝ ↦
          cdf (densityMeasure (normalMixtureModel p₀.1)) (x + r m) -
            cdf (densityMeasure (normalMixtureModel p₀.1)) (x - r m)) :=
        (hg.continuous_cdf_densityMeasure.comp (continuous_id.add continuous_const)).sub
          (hg.continuous_cdf_densityMeasure.comp (continuous_id.sub continuous_const))
      have h2 := ((hcdf_c.tendsto p₀.2).comp ((continuous_snd.tendsto p₀).comp hps)).sub_const
        (cdf (densityMeasure (normalMixtureModel p₀.1)) (p₀.2 + r m) -
          cdf (densityMeasure (normalMixtureModel p₀.1)) (p₀.2 - r m)) |>.abs
      have hsum : Tendsto (fun n ↦ 2 * dist (ps n).1 p₀.1 +
          |(cdf (densityMeasure (normalMixtureModel p₀.1)) ((ps n).2 + r m) -
              cdf (densityMeasure (normalMixtureModel p₀.1)) ((ps n).2 - r m)) -
            (cdf (densityMeasure (normalMixtureModel p₀.1)) (p₀.2 + r m) -
              cdf (densityMeasure (normalMixtureModel p₀.1)) (p₀.2 - r m))|) atTop (𝓝 0) := by
        simpa [mul_zero, sub_self] using (h1.const_mul 2).add h2
      refine tendsto_iff_dist_tendsto_zero.mpr <|
        squeeze_zero (fun _ ↦ dist_nonneg) (fun n ↦ ?_) hsum
      have hf := isLebesgueDensity_normalMixtureModel (ps n).1
      let _ := hf.isProbabilityMeasure_densityMeasure
      set J := Ioc ((ps n).2 - r m) ((ps n).2 + r m); set J₀ := Ioc (p₀.2 - r m) (p₀.2 + r m)
      have hd1 : |(densityMeasure (normalMixtureModel (ps n).1)).real J -
          (densityMeasure (normalMixtureModel p₀.1)).real J| ≤ 2 * dist (ps n).1 p₀.1 := by
        rw [densityMeasure_real_apply hf measurableSet_Ioc,
          densityMeasure_real_apply hg measurableSet_Ioc,
          ← integral_sub hf.integrable.integrableOn hg.integrable.integrableOn]
        have hn := norm_integral_le_integral_norm (μ := volume.restrict J)
          (fun x ↦ normalMixtureModel (ps n).1 x - normalMixtureModel p₀.1 x)
        simp only [Real.norm_eq_abs] at hn
        exact (hn.trans (setIntegral_le_integral (hf.integrable.sub hg.integrable).abs
          (ae_of_all _ fun _ ↦ abs_nonneg _))).trans
          (integral_abs_sub_le_two_mul_densityHellingerDist hf hg)
      have hd2 : |(densityMeasure (normalMixtureModel p₀.1)).real J -
          (densityMeasure (normalMixtureModel p₀.1)).real J₀| =
          |(cdf (densityMeasure (normalMixtureModel p₀.1)) ((ps n).2 + r m) -
              cdf (densityMeasure (normalMixtureModel p₀.1)) ((ps n).2 - r m)) -
            (cdf (densityMeasure (normalMixtureModel p₀.1)) (p₀.2 + r m) -
              cdf (densityMeasure (normalMixtureModel p₀.1)) (p₀.2 - r m))| := by
        rw [Measure.measureReal_Ioc_eq_cdf_sub _ (by linarith [hr_pos m]),
          Measure.measureReal_Ioc_eq_cdf_sub _ (by linarith [hr_pos m])]
      rw [Real.dist_eq]; dsimp only [Function.comp_apply]
      linarith [abs_sub_le ((densityMeasure (normalMixtureModel (ps n).1)).real J)
        ((densityMeasure (normalMixtureModel p₀.1)).real J)
        ((densityMeasure (normalMixtureModel p₀.1)).real J₀)]
  refine measurable_of_tendsto_metrizable (fun m ↦ (hΦ_cont m).measurable)
    (tendsto_pi_nhds.mpr fun ⟨f, x⟩ ↦ Metric.tendsto_nhds.mpr fun ε hε ↦ ?_)
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp
    ((continuous_normalMixtureModel f).continuousAt (x := x)) (ε / 2) (half_pos hε)
  filter_upwards [(tendsto_order.mp tendsto_one_div_add_atTop_nhds_zero_nat).2 δ hδ_pos] with m hm
  have hf := isLebesgueDensity_normalMixtureModel f; set J := Ioc (x - r m) (x + r m)
  have hvol : volume.real J = 2 * r m := by
    rw [Real.volume_real_Ioc_of_le (by linarith [hr_pos m])]; ring
  have hpt : ∀ t ∈ J, |normalMixtureModel f t - normalMixtureModel f x| ≤ ε / 2 := fun t ht ↦
    (hδ (by rw [Real.dist_eq, abs_lt]; exact ⟨by linarith [ht.1, hm], by linarith [ht.2, hm]⟩)).le
  have havg_eq : Φ m (f, x) - normalMixtureModel f x =
      (2 * r m)⁻¹ * ∫ t in J, (normalMixtureModel f t - normalMixtureModel f x) := by
    dsimp [Φ]; rw [densityMeasure_real_apply hf measurableSet_Ioc,
      integral_sub hf.integrable.integrableOn (integrableOn_const (hs := measure_Ioc_lt_top.ne)),
      setIntegral_const, hvol, smul_eq_mul]
    have hr_ne : r m ≠ 0 := (hr_pos m).ne'; field_simp [hr_ne]
  change dist (Φ m (f, x)) (normalMixtureModel f x) < ε
  rw [Real.dist_eq, havg_eq, abs_mul, abs_of_pos (inv_pos.mpr (by positivity))]
  have hn := norm_integral_le_integral_norm (μ := volume.restrict J)
    (fun t ↦ normalMixtureModel f t - normalMixtureModel f x)
  simp only [Real.norm_eq_abs] at hn
  have hint_le : |∫ t in J, (normalMixtureModel f t - normalMixtureModel f x)| ≤
      (2 * r m) * (ε / 2) := (hn.trans (setIntegral_mono_on
    (hf.integrable.integrableOn.sub (integrableOn_const (hs := measure_Ioc_lt_top.ne))).abs
    (integrableOn_const (hs := measure_Ioc_lt_top.ne)) measurableSet_Ioc hpt)).trans_eq
    (by rw [setIntegral_const, hvol, smul_eq_mul])
  have h2rm_pos : 0 < 2 * r m := by positivity
  exact ((mul_le_mul_of_nonneg_left hint_le (inv_nonneg.mpr h2rm_pos.le)).trans_eq
    (inv_mul_cancel_left₀ h2rm_pos.ne' _)).trans_lt (half_lt_self hε)

private lemma inv_sqrt_two_pi_le_one : (Real.sqrt (2 * Real.pi))⁻¹ ≤ 1 :=
  inv_le_one_of_one_le₀ (Real.sqrt_one ▸ Real.sqrt_le_sqrt (by linarith [Real.two_le_pi]))

private lemma mul_exp_neg_half_sq_le_one (u : ℝ) : u * Real.exp (-(u ^ 2) / 2) ≤ 1 := by
  have hexp : u ≤ Real.exp (u ^ 2 / 2) :=
    (by nlinarith [sq_nonneg (u - 1)] : u ≤ u ^ 2 / 2 + 1).trans (Real.add_one_le_exp (u ^ 2 / 2))
  exact (mul_le_mul_of_nonneg_right hexp (Real.exp_nonneg _)).trans_eq
    (by rw [← Real.exp_add]; ring_nf; exact Real.exp_zero)

private lemma normalCompPDF_le_sqrt {μ lam : ℝ} (x : ℝ) : normalCompPDF μ lam x ≤ √lam := by
  rw [normalCompPDF_apply, gaussianPDFReal_zero_one_apply]
  have hexp_le : Real.exp (-((√lam * (x - μ)) ^ 2) / 2) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg (√lam * (x - μ))])
  exact (mul_le_mul_of_nonneg_left
    (mul_le_mul inv_sqrt_two_pi_le_one hexp_le (Real.exp_nonneg _) zero_le_one)
    (Real.sqrt_nonneg _)).trans_eq (by ring)

private lemma normalCompPDF_le_inv_dist {μ lam d x : ℝ} (hd : 0 < d) (hdx : d ≤ |x - μ|) :
    normalCompPDF μ lam x ≤ d⁻¹ := by
  rw [normalCompPDF_apply, gaussianPDFReal_zero_one_apply]
  have habs : √lam * d ≤ |√lam * (x - μ)| := by
    rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
    exact mul_le_mul_of_nonneg_left hdx (Real.sqrt_nonneg _)
  have hsq : (√lam * d) ^ 2 ≤ (√lam * (x - μ)) ^ 2 := by
    nlinarith [sq_abs (√lam * (x - μ)), mul_nonneg (Real.sqrt_nonneg lam) hd.le]
  have hexp_le : Real.exp (-((√lam * (x - μ)) ^ 2) / 2) ≤ Real.exp (-((√lam * d) ^ 2) / 2) :=
    Real.exp_le_exp.mpr (by linarith)
  calc √lam * ((√(2 * Real.pi))⁻¹ * Real.exp (-((√lam * (x - μ)) ^ 2) / 2))
      ≤ √lam * (1 * Real.exp (-((√lam * d) ^ 2) / 2)) := mul_le_mul_of_nonneg_left
        (mul_le_mul inv_sqrt_two_pi_le_one hexp_le (Real.exp_nonneg _) zero_le_one)
        (Real.sqrt_nonneg _)
    _ = d⁻¹ * ((√lam * d) * Real.exp (-((√lam * d) ^ 2) / 2)) := by field_simp [hd.ne']
    _ ≤ d⁻¹ * 1 := mul_le_mul_of_nonneg_left (mul_exp_neg_half_sq_le_one _) (inv_nonneg.mpr hd.le)
    _ = d⁻¹ := mul_one _

private lemma measureReal_normalMixtureDensity_eq_sum {K : ℕ} (w : StdSimplex ℝ (Fin K))
    {μ lam : Fin K → ℝ} (hlam : ∀ k, 0 < lam k) {S : Set ℝ} (hSm : MeasurableSet S) :
    (densityMeasure (normalMixtureDensity w μ lam)).real S =
      ∑ k : Fin K, w.weights k * ∫ x in S, normalCompPDF (μ k) (lam k) x := by
  rw [densityMeasure_real_apply (isLebesgueDensity_normalMixtureDensity w hlam) hSm]
  have hcongr : normalMixtureDensity w μ lam =
      fun x ↦ ∑ k, w.weights k * normalCompPDF (μ k) (lam k) x :=
    funext fun x ↦ by simp [normalMixtureDensity_apply, mul_assoc]
  rw [hcongr, integral_finsetSum Finset.univ fun k _ ↦
    ((isLebesgueDensity_normalCompPDF (μ k) (hlam k)).integrable.const_mul
      (w.weights k)).integrableOn]
  simp_rw [integral_const_mul]

private lemma setIntegral_normalMixture_le_one_sub {K : ℕ} (w : StdSimplex ℝ (Fin K))
    {μ lam : Fin K → ℝ} (hlam : ∀ k, 0 < lam k) {S : Set ℝ} (hSm : MeasurableSet S)
    (k₀ : Fin K) : (densityMeasure (normalMixtureDensity w μ lam)).real S ≤
      1 - w.weights k₀ + w.weights k₀ * ∫ x in S, normalCompPDF (μ k₀) (lam k₀) x := by
  rw [measureReal_normalMixtureDensity_eq_sum w hlam hSm]
  have hle_k : ∀ k : Fin K, ∫ x in S, normalCompPDF (μ k) (lam k) x ≤ 1 := fun k ↦
    (setIntegral_le_integral (isLebesgueDensity_normalCompPDF (μ k) (hlam k)).integrable
      (ae_of_all _ (isLebesgueDensity_normalCompPDF (μ k) (hlam k)).nonneg)).trans_eq
      (isLebesgueDensity_normalCompPDF (μ k) (hlam k)).integral_eq_one
  have herase_le : ∑ k ∈ Finset.univ.erase k₀,
      w.weights k * (∫ x in S, normalCompPDF (μ k) (lam k) x) ≤
      ∑ k ∈ Finset.univ.erase k₀, w.weights k * 1 :=
    Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left (hle_k k) (w.weights_nonneg k)
  simp only [mul_one] at herase_le
  linarith [Finset.add_sum_erase Finset.univ
    (fun k ↦ w.weights k * ∫ x in S, normalCompPDF (μ k) (lam k) x) (Finset.mem_univ k₀),
    Finset.add_sum_erase Finset.univ (fun k ↦ w.weights k) (Finset.mem_univ k₀),
    w.total_of_fintype]

private lemma w_mul_setIntegral_le_normalMixture {K : ℕ} (w : StdSimplex ℝ (Fin K))
    {μ lam : Fin K → ℝ} (hlam : ∀ k, 0 < lam k) {S : Set ℝ} (hSm : MeasurableSet S)
    (k₀ : Fin K) : w.weights k₀ * (∫ x in S, normalCompPDF (μ k₀) (lam k₀) x) ≤
      (densityMeasure (normalMixtureDensity w μ lam)).real S := by
  rw [measureReal_normalMixtureDensity_eq_sum w hlam hSm]
  exact Finset.single_le_sum (fun k _ ↦ mul_nonneg (w.weights_nonneg k)
    (setIntegral_nonneg hSm fun x _ ↦ (isLebesgueDensity_normalCompPDF (μ k) (hlam k)).nonneg x))
    (Finset.mem_univ k₀)

private lemma tendsto_l1_normalCompPDF {μs lams : ℕ → ℝ} {μ₀ lam₀ : ℝ}
    (hlam_pos : ∀ j, 0 < lams j) (hlam₀ : 0 < lam₀)
    (hμ : Tendsto μs atTop (𝓝 μ₀)) (hlam : Tendsto lams atTop (𝓝 lam₀)) :
    Tendsto (fun j ↦ ∫ x, |normalCompPDF (μs j) (lams j) x - normalCompPDF μ₀ lam₀ x|)
      atTop (𝓝 0) := by
  let bound : ℝ → ℝ := fun x ↦
    √(2 * lam₀) * Real.exp (lam₀ / 4) * Real.exp (-(lam₀ / 8) * (x - μ₀) ^ 2) +
      normalCompPDF μ₀ lam₀ x
  have hbound_int : Integrable bound volume :=
    (((integrable_exp_neg_mul_sq (by positivity)).comp_sub_right μ₀).const_mul _).add
      (isLebesgueDensity_normalCompPDF μ₀ hlam₀).integrable
  have hpt : ∀ x,
      Tendsto (fun j ↦ |normalCompPDF (μs j) (lams j) x - normalCompPDF μ₀ lam₀ x|) atTop (𝓝 0) :=
    fun x ↦ by
      have hc : Continuous (fun p : ℝ × ℝ ↦ normalCompPDF p.1 p.2 x) := by
        unfold normalCompPDF; simp_rw [gaussianPDFReal_zero_one_apply]; fun_prop
      simpa [sub_self] using (((hc.tendsto (μ₀, lam₀)).comp (hμ.prodMk_nhds hlam)).sub_const
        (normalCompPDF μ₀ lam₀ x)).abs
  have hev_dom : ∀ᶠ j in atTop, ∀ x,
      ‖|normalCompPDF (μs j) (lams j) x - normalCompPDF μ₀ lam₀ x|‖ ≤ bound x := by
    have hμ_ev : ∀ᶠ j in atTop, |μs j - μ₀| < 1 := by
      simpa [Real.dist_eq] using Metric.tendsto_nhds.mp hμ 1 zero_lt_one
    filter_upwards [hμ_ev, (tendsto_order.mp hlam).1 (lam₀ / 2) (half_lt_self hlam₀),
      (tendsto_order.mp hlam).2 (2 * lam₀) (by linarith)] with j hμj hlo hhi x
    rw [Real.norm_of_nonneg (abs_nonneg _)]
    have hquad_ge : (x - μ₀) ^ 2 / 2 - 1 ≤ (x - μs j) ^ 2 := by
      nlinarith [sq_nonneg (x - 2 * μs j + μ₀), abs_lt.mp hμj]
    have hexp_arg : -(lams j * (x - μs j) ^ 2) / 2 ≤ lam₀ / 4 + -(lam₀ / 8) * (x - μ₀) ^ 2 := by
      by_cases hx2 : (x - μ₀) ^ 2 ≤ 2
      · nlinarith [mul_nonneg (hlam_pos j).le (sq_nonneg (x - μs j))]
      · push Not at hx2
        linarith [(mul_le_mul_of_nonneg_right hlo.le (by linarith : 0 ≤ (x - μ₀) ^ 2 / 2 - 1)).trans
          (mul_le_mul_of_nonneg_left hquad_ge (hlam_pos j).le)]
    have hcomp_le : normalCompPDF (μs j) (lams j) x ≤
        √(2 * lam₀) * Real.exp (lam₀ / 4) * Real.exp (-(lam₀ / 8) * (x - μ₀) ^ 2) := by
      rw [normalCompPDF_apply, gaussianPDFReal_zero_one_apply]
      have h2 : (√(2 * Real.pi))⁻¹ * Real.exp (-((√(lams j) * (x - μs j)) ^ 2) / 2) ≤
          Real.exp (lam₀ / 4) * Real.exp (-(lam₀ / 8) * (x - μ₀) ^ 2) := by
        rw [mul_pow, Real.sq_sqrt (hlam_pos j).le, ← Real.exp_add]
        exact (mul_le_mul inv_sqrt_two_pi_le_one (Real.exp_le_exp.mpr hexp_arg)
          (Real.exp_nonneg _) zero_le_one).trans_eq (one_mul _)
      simpa [mul_assoc] using mul_le_mul (Real.sqrt_le_sqrt hhi.le) h2 (by positivity)
        (Real.sqrt_nonneg _)
    have hnn1 := (isLebesgueDensity_normalCompPDF (μs j) (hlam_pos j)).nonneg x
    have hnn2 := (isLebesgueDensity_normalCompPDF μ₀ hlam₀).nonneg x
    have habs_le : |normalCompPDF (μs j) (lams j) x - normalCompPDF μ₀ lam₀ x| ≤
        normalCompPDF (μs j) (lams j) x + normalCompPDF μ₀ lam₀ x := by
      rw [sub_eq_add_neg]
      exact (abs_add_le _ _).trans_eq (by rw [abs_neg, abs_of_nonneg hnn1, abs_of_nonneg hnn2])
    exact habs_le.trans (add_le_add hcomp_le le_rfl)
  simpa [integral_zero] using tendsto_integral_filter_of_dominated_convergence bound
    (Eventually.of_forall fun j ↦ ((isLebesgueDensity_normalCompPDF (μs j)
      (hlam_pos j)).integrable.sub (isLebesgueDensity_normalCompPDF μ₀
        hlam₀).integrable).abs.aestronglyMeasurable)
    (hev_dom.mono fun j hj ↦ ae_of_all _ hj) hbound_int (ae_of_all _ hpt)

private lemma setIntegral_normalCompPDF_symm {μ lam r : ℝ} (hlam : 0 < lam) :
    ∫ x in Ioo (μ - r) (μ + r), normalCompPDF μ lam x =
      ∫ u in Ioo (-(√lam * r)) (√lam * r), gaussianPDFReal 0 1 u := by
  have hshift : ∫ x in Ioo (μ - r) (μ + r), normalCompPDF μ lam x =
      ∫ z in Ioo (-r) r, √lam * gaussianPDFReal 0 1 (√lam * z) := by
    rw [← integral_indicator measurableSet_Ioo, ← integral_indicator measurableSet_Ioo,
      ← integral_sub_right_eq_self (μ := volume)
        (fun z ↦ (Ioo (-r) r).indicator (fun t ↦ √lam * gaussianPDFReal 0 1 (√lam * t)) z) μ]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_); dsimp only
    by_cases hx : x - μ ∈ Ioo (-r) r
    · rw [Set.indicator_of_mem (show x ∈ Ioo (μ - r) (μ + r) from
        ⟨by linarith [hx.1], by linarith [hx.2]⟩), Set.indicator_of_mem hx, normalCompPDF_apply]
    · simp [hx, show x ∉ Ioo (μ - r) (μ + r) from fun h ↦ hx ⟨by linarith [h.1], by linarith [h.2]⟩]
  rw [hshift, ← integral_indicator measurableSet_Ioo, ← integral_indicator measurableSet_Ioo]
  have hsqrt_pos : 0 < √lam := Real.sqrt_pos.mpr hlam
  have hcomp := Measure.integral_comp_mul_left
    (fun u ↦ (Ioo (-(√lam * r)) (√lam * r)).indicator (gaussianPDFReal 0 1) u) √lam
  rw [abs_inv, abs_of_pos hsqrt_pos, eq_inv_smul_iff₀ hsqrt_pos.ne'] at hcomp
  rw [← hcomp, smul_eq_mul, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
  by_cases hz : z ∈ Ioo (-r) r
  · simp [hz, show √lam * z ∈ Ioo (-(√lam * r)) (√lam * r) from
      ⟨by nlinarith [hz.1], by nlinarith [hz.2]⟩]
  · simp [hz, show √lam * z ∉ Ioo (-(√lam * r)) (√lam * r) from
      fun h ↦ hz ⟨by nlinarith [h.1], by nlinarith [h.2]⟩]

private lemma exists_Ioc_symm_measureReal_gt {f : ℝ → ℝ} (hf : IsLebesgueDensity f) {p : ℝ}
    (hp : p < 1) : ∃ R > 0, p < (densityMeasure f).real (Ioc (-R) R) := by
  let _ := hf.isProbabilityMeasure_densityMeasure
  have h1 : Tendsto (fun R : ℝ ↦ cdf (densityMeasure f) R - cdf (densityMeasure f) (-R))
      atTop (𝓝 (1 - 0)) :=
    (tendsto_cdf_atTop _).sub ((tendsto_cdf_atBot _).comp tendsto_neg_atTop_atBot)
  rw [sub_zero] at h1
  have htail : Tendsto (fun R : ℝ ↦ (densityMeasure f).real (Ioc (-R) R)) atTop (𝓝 1) :=
    h1.congr' (by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
      exact (Measure.measureReal_Ioc_eq_cdf_sub _ (by linarith)).symm)
  obtain ⟨M, hM⟩ := eventually_atTop.mp ((tendsto_order.mp htail).1 p hp)
  exact ⟨max M 1, lt_of_lt_of_le zero_lt_one (le_max_right M 1), hM (max M 1) (le_max_left M 1)⟩

/-- **Global sequential identifiability of finite normal mixture models `ℱ^K`**. -/
theorem isSeqIdentifiable_normalMixtureModel {K : ℕ} :
    IsSeqIdentifiable (normalMixtureModel (K := K)) := by
  rw [isSeqIdentifiable_iff]; intro g
  rw [isSeqIdentifiableAt_iff_tendsto_probabilityMeasure isLebesgueDensity_normalMixtureModel]
  intro fs hw; have hg := isLebesgueDensity_normalMixtureModel g
  let _ := hg.isProbabilityMeasure_densityMeasure; let _ := hg.noAtoms_densityMeasure
  refine tendsto_of_subseq_tendsto fun ns hns ↦ ?_
  classical
  choose ws μs lams hlams hfs_eq using fun j ↦ exists_normalMixtureDensity (fs (ns j))
  let _ : FirstCountableTopology (StdSimplex ℝ (Fin K)) :=
    (StdSimplex.isEmbedding_toFun_comp_weights ℝ (Fin K)).isInducing.firstCountableTopology
  let S_comp : Set (StdSimplex ℝ (Fin K) × (Fin K → EReal) × (Fin K → EReal)) :=
    univ ×ˢ ((univ : Set (Fin K → EReal)) ×ˢ (univ.pi fun _ ↦ Icc (0 : EReal) ⊤))
  have hS_compact : IsCompact S_comp :=
    isCompact_univ.prod (isCompact_univ.prod (isCompact_univ_pi fun _ ↦ isCompact_Icc))
  obtain ⟨⟨w_lim, μ_lim, lam_lim⟩, hz_lim_mem, ms, hms_mono, hz_lim⟩ :=
    hS_compact.tendsto_subseq (x := fun j ↦
      (ws j, fun k ↦ (μs j k : EReal), fun k ↦ (lams j k : EReal))) fun j ↦
      ⟨trivial, trivial, fun k _ ↦ ⟨EReal.coe_nonneg.mpr (hlams j k).le, le_top⟩⟩
  have hw_sub := hw.comp (hns.comp hms_mono.tendsto_atTop)
  have hcdf_Ioc : ∀ {a b : ℝ}, a ≤ b →
      Tendsto (fun j ↦ (densityMeasure
        (normalMixtureDensity (ws (ms j)) (μs (ms j)) (lams (ms j)))).real (Ioc a b))
        atTop (𝓝 ((densityMeasure (normalMixtureModel g)).real (Ioc a b))) := fun {a b} hab ↦ by
    have hca : ∀ y : ℝ, ContinuousAt (cdf (densityProbMeasure hg : Measure ℝ)) y := fun y ↦ by
      rw [coe_densityProbMeasure]; exact hg.continuous_cdf_densityMeasure.continuousAt
    have hsub := (ProbabilityMeasure.tendsto_cdf_of_tendsto_of_continuousAt hw_sub (hca b)).sub
      (ProbabilityMeasure.tendsto_cdf_of_tendsto_of_continuousAt hw_sub (hca a))
    simp only [coe_densityProbMeasure] at hsub
    rw [← Measure.measureReal_Ioc_eq_cdf_sub (densityMeasure (normalMixtureModel g)) hab] at hsub
    refine hsub.congr' (Eventually.of_forall fun j ↦ ?_)
    let _ := (isLebesgueDensity_normalMixtureDensity (ws (ms j)) (μ := μs (ms j))
      (hlams (ms j))).isProbabilityMeasure_densityMeasure
    simp only [Function.comp_apply, coe_densityProbMeasure, hfs_eq (ms j)]
    exact (Measure.measureReal_Ioc_eq_cdf_sub _ hab).symm
  have hw_coord : ∀ k, Tendsto (fun j ↦ (ws (ms j)).weights k) atTop (𝓝 (w_lim.weights k)) :=
    fun k ↦
      (((StdSimplex.continuous_weights_apply (R := ℝ) k).comp continuous_fst).tendsto _).comp hz_lim
  have hμ_coord : ∀ k, Tendsto (fun j ↦ (μs (ms j) k : EReal)) atTop (𝓝 (μ_lim k)) := fun k ↦
    (((continuous_apply k).comp (continuous_fst.comp continuous_snd)).tendsto _).comp hz_lim
  have hlam_coord : ∀ k, Tendsto (fun j ↦ (lams (ms j) k : EReal)) atTop (𝓝 (lam_lim k)) :=
    fun k ↦ (((continuous_apply k).comp (continuous_snd.comp continuous_snd)).tendsto _).comp hz_lim
  have hgood : ∀ k : Fin K, 0 < w_lim.weights k → ∃ (m_k c_k : ℝ), 0 < c_k ∧
      Tendsto (fun j ↦ μs (ms j) k) atTop (𝓝 m_k) ∧
      Tendsto (fun j ↦ lams (ms j) k) atTop (𝓝 c_k) := fun k₀ hwk₀ ↦ by
    obtain ⟨R, hR_pos, hR_mass⟩ :=
      exists_Ioc_symm_measureReal_gt hg (p := 1 - w_lim.weights k₀ / 2) (by linarith)
    have hR_le : -R ≤ R := by linarith
    have hint_ub_contra : ∀ (c : ℕ → ℝ), Tendsto c atTop (𝓝 0) →
        (∀ᶠ j in atTop, ∀ x ∈ Ioc (-R) R, normalCompPDF (μs (ms j) k₀) (lams (ms j) k₀) x ≤ c j) →
        False := fun c hc hpt_c ↦ by
      have hbd : ∀ᶠ j in atTop,
          ∫ x in Ioc (-R) R, normalCompPDF (μs (ms j) k₀) (lams (ms j) k₀) x ≤ 2 * R * c j :=
        hpt_c.mono fun j hcj ↦ calc
          ∫ x in Ioc (-R) R, normalCompPDF (μs (ms j) k₀) (lams (ms j) k₀) x
              ≤ ∫ _ in Ioc (-R) R, c j :=
                setIntegral_mono_on
                  (isLebesgueDensity_normalCompPDF (μs (ms j) k₀)
                    (hlams (ms j) k₀)).integrable.integrableOn
                  (integrableOn_const (hs := measure_Ioc_lt_top.ne)) measurableSet_Ioc hcj
          _ = 2 * R * c j := by
                rw [setIntegral_const, Real.volume_real_Ioc_of_le hR_le, smul_eq_mul]; ring
      have hint0 : Tendsto
          (fun j ↦ ∫ x in Ioc (-R) R, normalCompPDF (μs (ms j) k₀) (lams (ms j) k₀) x)
          atTop (𝓝 0) := squeeze_zero' (Eventually.of_forall fun j ↦
          setIntegral_nonneg measurableSet_Ioc fun x _ ↦
            (isLebesgueDensity_normalCompPDF (μs (ms j) k₀) (hlams (ms j) k₀)).nonneg x)
        hbd (by simpa [mul_zero] using hc.const_mul (2 * R))
      have hub_lim : Tendsto (fun j ↦ 1 - (ws (ms j)).weights k₀ +
          (ws (ms j)).weights k₀ *
            ∫ x in Ioc (-R) R, normalCompPDF (μs (ms j) k₀) (lams (ms j) k₀) x)
          atTop (𝓝 (1 - w_lim.weights k₀)) := by
        simpa using (tendsto_const_nhds.sub (hw_coord k₀)).add ((hw_coord k₀).mul hint0)
      linarith [le_of_tendsto_of_tendsto (hcdf_Ioc hR_le) hub_lim (Eventually.of_forall fun j ↦
        setIntegral_normalMixture_le_one_sub (ws (ms j)) (hlams (ms j)) measurableSet_Ioc k₀)]
    have hlam_ne_zero : lam_lim k₀ ≠ (0 : EReal) := fun hlam0 ↦ by
      have hlam_r0 := EReal.tendsto_coe.mp (hlam0 ▸ hlam_coord k₀)
      exact hint_ub_contra (fun j ↦ √(lams (ms j) k₀))
        (by simpa [Function.comp_def] using (Real.continuous_sqrt.tendsto 0).comp hlam_r0)
        (Eventually.of_forall fun _ x _ ↦ normalCompPDF_le_sqrt x)
    have hnot_abs_atTop : ¬ Tendsto (fun j ↦ |μs (ms j) k₀|) atTop atTop := fun habs_top ↦ by
      have hd_top := tendsto_atTop_add_const_right atTop (-R) habs_top
      exact hint_ub_contra (fun j ↦ (|μs (ms j) k₀| - R)⁻¹) (tendsto_inv_atTop_zero.comp hd_top)
        ((tendsto_atTop.mp hd_top 1).mono fun j hdj x hx ↦ normalCompPDF_le_inv_dist (by linarith)
          (by have hx_abs : |x| ≤ R := abs_le.mpr ⟨hx.1.le, hx.2⟩
              linarith [abs_sub_abs_le_abs_sub (μs (ms j) k₀) x, abs_sub_comm x (μs (ms j) k₀)]))
    obtain ⟨m_k, hm_k⟩ : ∃ m_k : ℝ, Tendsto (fun j ↦ μs (ms j) k₀) atTop (𝓝 m_k) := by
      cases hμ_val : μ_lim k₀ using EReal.rec with
      | bot => exact False.elim (hnot_abs_atTop (tendsto_abs_atBot_atTop.comp
          (EReal.tendsto_coe_nhds_bot_iff.mp (hμ_val ▸ hμ_coord k₀))))
      | top => exact False.elim (hnot_abs_atTop (tendsto_abs_atTop_atTop.comp
          (EReal.tendsto_coe_nhds_top_iff.mp (hμ_val ▸ hμ_coord k₀))))
      | coe m_k => exact ⟨m_k, EReal.tendsto_coe.mp (hμ_val ▸ hμ_coord k₀)⟩
    have hlam_nonneg : (0 : EReal) ≤ lam_lim k₀ := (hz_lim_mem.2.2 k₀ trivial).1
    cases hlam_val : lam_lim k₀ using EReal.rec with
    | bot => exact False.elim (not_le_of_gt EReal.bot_lt_zero (hlam_val ▸ hlam_nonneg))
    | coe c_k =>
      exact ⟨m_k, c_k, lt_of_le_of_ne (EReal.coe_nonneg.mp (hlam_val ▸ hlam_nonneg))
        (fun hc0 ↦ hlam_ne_zero (by rw [hlam_val, ← hc0, EReal.coe_zero])), hm_k,
        EReal.tendsto_coe.mp (hlam_val ▸ hlam_coord k₀)⟩
    | top =>
      exfalso; have hlam_top := EReal.tendsto_coe_nhds_top_iff.mp (hlam_val ▸ hlam_coord k₀)
      obtain ⟨M, hM_pos, hM_mass⟩ :
          ∃ M > 0, (1 : ℝ) / 2 < ∫ u in Ioo (-M) M, gaussianPDFReal 0 1 u := by
        obtain ⟨M, hM_pos, h1⟩ := exists_Ioc_symm_measureReal_gt
          isLebesgueDensity_gaussianPDFReal_zero_one (p := 1 / 2) (by norm_num)
        rw [densityMeasure_real_apply isLebesgueDensity_gaussianPDFReal_zero_one measurableSet_Ioc,
          integral_Ioc_eq_integral_Ioo] at h1; exact ⟨M, hM_pos, h1⟩
      have hG_cont : Continuous (fun δ : ℝ ↦ cdf (densityMeasure (normalMixtureModel g)) (m_k + δ) -
          cdf (densityMeasure (normalMixtureModel g)) (m_k - δ)) :=
        (hg.continuous_cdf_densityMeasure.comp (continuous_const.add continuous_id)).sub
          (hg.continuous_cdf_densityMeasure.comp (continuous_const.sub continuous_id))
      obtain ⟨δ₀, hδ₀_pos, hδ₀_small⟩ := Metric.continuousAt_iff.mp
        (hG_cont.continuousAt (x := 0)) (w_lim.weights k₀ / 4) (by positivity)
      let δ := δ₀ / 2
      have hδ_pos : 0 < δ := half_pos hδ₀_pos
      have hδ_lt : δ < δ₀ := half_lt_self hδ₀_pos
      have hG_small : (densityMeasure (normalMixtureModel g)).real (Ioc (m_k - δ) (m_k + δ)) <
          w_lim.weights k₀ / 4 := by
        rw [Measure.measureReal_Ioc_eq_cdf_sub _ (by linarith)]
        have h2 := hδ₀_small (x := δ) (by rwa [Real.dist_eq, sub_zero, abs_of_pos hδ_pos])
        simp only [add_zero, sub_zero, sub_self, Real.dist_eq, sub_zero] at h2
        exact (le_abs_self _).trans_lt h2
      have hev_lb : ∀ᶠ j in atTop, (ws (ms j)).weights k₀ * (1 / 2) ≤
          (densityMeasure (normalMixtureDensity (ws (ms j)) (μs (ms j)) (lams (ms j)))).real
            (Ioc (m_k - δ) (m_k + δ)) := by
        have hμ_ev : ∀ᶠ j in atTop, |μs (ms j) k₀ - m_k| < δ / 2 := by
          simpa [Real.dist_eq] using Metric.tendsto_nhds.mp hm_k (δ / 2) (half_pos hδ_pos)
        filter_upwards [hμ_ev, (tendsto_atTop.mp hlam_top) ((2 * M / δ) ^ 2)] with j hμj hlamj
        have hsub_I : Ioo (μs (ms j) k₀ - δ / 2) (μs (ms j) k₀ + δ / 2) ⊆
            Ioc (m_k - δ) (m_k + δ) := fun x hx ↦
          ⟨by linarith [(abs_lt.mp hμj).1, hx.1], by linarith [(abs_lt.mp hμj).2, hx.2]⟩
        have hM_le : M ≤ √(lams (ms j) k₀) * (δ / 2) := by
          have h1 := Real.sqrt_le_sqrt hlamj; rw [Real.sqrt_sq (by positivity)] at h1
          have h2 : (2 * M / δ) * (δ / 2) = M := by field_simp [hδ_pos.ne']
          nlinarith
        have hsub_M : Ioo (-M) M ⊆
            Ioo (-(√(lams (ms j) k₀) * (δ / 2))) (√(lams (ms j) k₀) * (δ / 2)) :=
          fun u hu ↦ ⟨by linarith [hu.1], by linarith [hu.2]⟩
        have hj_dens := isLebesgueDensity_normalCompPDF (μs (ms j) k₀) (hlams (ms j) k₀)
        have hint_ge : (1 : ℝ) / 2 ≤
            ∫ x in Ioc (m_k - δ) (m_k + δ), normalCompPDF (μs (ms j) k₀) (lams (ms j) k₀) x :=
          (hM_mass.le.trans (setIntegral_mono_set
            isLebesgueDensity_gaussianPDFReal_zero_one.integrable.integrableOn
            (ae_of_all _ isLebesgueDensity_gaussianPDFReal_zero_one.nonneg)
            hsub_M.eventuallySubset)).trans
            ((setIntegral_normalCompPDF_symm (r := δ / 2) (hlams (ms j) k₀)).symm.trans_le
              (setIntegral_mono_set hj_dens.integrable.integrableOn
                (ae_of_all _ hj_dens.nonneg) hsub_I.eventuallySubset))
        exact (mul_le_mul_of_nonneg_left hint_ge ((ws (ms j)).weights_nonneg k₀)).trans
          (w_mul_setIntegral_le_normalMixture (ws (ms j)) (hlams (ms j)) measurableSet_Ioc k₀)
      have hlb_lim : Tendsto (fun j ↦ (ws (ms j)).weights k₀ * (1 / 2 : ℝ)) atTop
          (𝓝 (w_lim.weights k₀ / 2)) := by
        simpa [div_eq_mul_inv] using (hw_coord k₀).mul_const (1 / 2 : ℝ)
      linarith [le_of_tendsto_of_tendsto hlb_lim
        (hcdf_Ioc (a := m_k - δ) (b := m_k + δ) (by linarith)) hev_lb]
  let μ_star : Fin K → ℝ := fun k ↦ if h : 0 < w_lim.weights k then (hgood k h).choose else 0
  let lam_star : Fin K → ℝ := fun k ↦
    if h : 0 < w_lim.weights k then (hgood k h).choose_spec.choose else 1
  have hlam_star_pos : ∀ k, 0 < lam_star k := fun k ↦ by
    dsimp [lam_star]; split_ifs with h
    · exact (hgood k h).choose_spec.choose_spec.1
    · exact zero_lt_one
  let h_mix := NormalMixtureSpace.mk w_lim μ_star lam_star hlam_star_pos
  have hl1_lim : Tendsto (fun j ↦ ∫ x,
      |normalMixtureModel (fs (ns (ms j))) x - normalMixtureModel h_mix x|) atTop (𝓝 0) := by
    have hcomp_lim : ∀ k : Fin K, Tendsto (fun j ↦ ∫ x,
        |(ws (ms j)).weights k * normalCompPDF (μs (ms j) k) (lams (ms j) k) x -
          w_lim.weights k * normalCompPDF (μ_star k) (lam_star k) x|) atTop (𝓝 0) := fun k ↦ by
      by_cases hwk : 0 < w_lim.weights k
      · have hμk : Tendsto (fun j ↦ μs (ms j) k) atTop (𝓝 (μ_star k)) := by
          dsimp [μ_star]; rw [dite_eq_left hwk]; exact (hgood k hwk).choose_spec.choose_spec.2.1
        have hlamk : Tendsto (fun j ↦ lams (ms j) k) atTop (𝓝 (lam_star k)) := by
          dsimp [lam_star]; rw [dite_eq_left hwk]; exact (hgood k hwk).choose_spec.choose_spec.2.2
        have hl1_k := tendsto_l1_normalCompPDF (fun j ↦ hlams (ms j) k) (hlam_star_pos k) hμk hlamk
        have hdom_sum : Tendsto (fun j ↦ |(ws (ms j)).weights k - w_lim.weights k| +
            w_lim.weights k * ∫ x, |normalCompPDF (μs (ms j) k) (lams (ms j) k) x -
              normalCompPDF (μ_star k) (lam_star k) x|) atTop (𝓝 0) := by
          have hw_abs : Tendsto (fun j ↦ |(ws (ms j)).weights k - w_lim.weights k|) atTop (𝓝 0) :=
            by simpa [sub_self] using ((hw_coord k).sub_const (w_lim.weights k)).abs
          simpa [mul_zero] using hw_abs.add (hl1_k.const_mul (w_lim.weights k))
        refine squeeze_zero (fun _ ↦ integral_nonneg fun _ ↦ abs_nonneg _) (fun j ↦ ?_) hdom_sum
        have hj_dens := isLebesgueDensity_normalCompPDF (μs (ms j) k) (hlams (ms j) k)
        have hstar_dens := isLebesgueDensity_normalCompPDF (μ_star k) (hlam_star_pos k)
        have hpt : ∀ x, |(ws (ms j)).weights k * normalCompPDF (μs (ms j) k) (lams (ms j) k) x -
            w_lim.weights k * normalCompPDF (μ_star k) (lam_star k) x| ≤
            |(ws (ms j)).weights k - w_lim.weights k| *
              normalCompPDF (μs (ms j) k) (lams (ms j) k) x +
              w_lim.weights k * |normalCompPDF (μs (ms j) k) (lams (ms j) k) x -
                normalCompPDF (μ_star k) (lam_star k) x| := fun x ↦ by
          have hsplit : (ws (ms j)).weights k * normalCompPDF (μs (ms j) k) (lams (ms j) k) x -
              w_lim.weights k * normalCompPDF (μ_star k) (lam_star k) x =
              ((ws (ms j)).weights k - w_lim.weights k) *
                normalCompPDF (μs (ms j) k) (lams (ms j) k) x +
                w_lim.weights k * (normalCompPDF (μs (ms j) k) (lams (ms j) k) x -
                  normalCompPDF (μ_star k) (lam_star k) x) := by ring
          rw [hsplit]; exact (abs_add_le _ _).trans_eq
            (by rw [abs_mul, abs_of_nonneg (hj_dens.nonneg x), abs_mul, abs_of_nonneg hwk.le])
        have hint1 : Integrable (fun x ↦ |(ws (ms j)).weights k - w_lim.weights k| *
            normalCompPDF (μs (ms j) k) (lams (ms j) k) x) volume :=
          hj_dens.integrable.const_mul _
        have hint2 : Integrable
            (fun x ↦ w_lim.weights k * |normalCompPDF (μs (ms j) k) (lams (ms j) k) x -
              normalCompPDF (μ_star k) (lam_star k) x|) volume :=
          (hj_dens.integrable.sub hstar_dens.integrable).abs.const_mul _
        calc ∫ x, |(ws (ms j)).weights k * normalCompPDF (μs (ms j) k) (lams (ms j) k) x -
                w_lim.weights k * normalCompPDF (μ_star k) (lam_star k) x|
            ≤ ∫ x, (|(ws (ms j)).weights k - w_lim.weights k| *
                normalCompPDF (μs (ms j) k) (lams (ms j) k) x +
                w_lim.weights k * |normalCompPDF (μs (ms j) k) (lams (ms j) k) x -
                  normalCompPDF (μ_star k) (lam_star k) x|) :=
              integral_mono
                ((hj_dens.integrable.const_mul _).sub (hstar_dens.integrable.const_mul _)).abs
                (hint1.add hint2) hpt
          _ = |(ws (ms j)).weights k - w_lim.weights k| +
                w_lim.weights k * ∫ x, |normalCompPDF (μs (ms j) k) (lams (ms j) k) x -
                  normalCompPDF (μ_star k) (lam_star k) x| := by
              rw [integral_add hint1 hint2, integral_const_mul, hj_dens.integral_eq_one, mul_one,
                integral_const_mul]
      · have hwk0 : w_lim.weights k = 0 := le_antisymm (not_lt.mp hwk) (w_lim.weights_nonneg k)
        have heq : ∀ j,
            (∫ x, |(ws (ms j)).weights k * normalCompPDF (μs (ms j) k) (lams (ms j) k) x -
              w_lim.weights k * normalCompPDF (μ_star k) (lam_star k) x|) =
            (ws (ms j)).weights k := fun j ↦ by
          have hj_dens := isLebesgueDensity_normalCompPDF (μs (ms j) k) (hlams (ms j) k)
          have hcongr :
              (fun x ↦ |(ws (ms j)).weights k * normalCompPDF (μs (ms j) k) (lams (ms j) k) x -
                w_lim.weights k * normalCompPDF (μ_star k) (lam_star k) x|) =
              fun x ↦ (ws (ms j)).weights k * normalCompPDF (μs (ms j) k) (lams (ms j) k) x :=
            funext fun x ↦ by rw [hwk0, zero_mul, sub_zero,
              abs_of_nonneg (mul_nonneg ((ws (ms j)).weights_nonneg k) (hj_dens.nonneg x))]
          rw [hcongr, integral_const_mul, hj_dens.integral_eq_one, mul_one]
        exact (hwk0 ▸ hw_coord k).congr' (Eventually.of_forall fun j ↦ (heq j).symm)
    have hsum_lim : Tendsto (fun j ↦ ∑ k : Fin K, ∫ x,
        |(ws (ms j)).weights k * normalCompPDF (μs (ms j) k) (lams (ms j) k) x -
          w_lim.weights k * normalCompPDF (μ_star k) (lam_star k) x|) atTop (𝓝 0) := by
      simpa using tendsto_finsetSum Finset.univ fun k _ ↦ hcomp_lim k
    refine squeeze_zero (fun _ ↦ integral_nonneg fun _ ↦ abs_nonneg _) (fun j ↦ ?_) hsum_lim
    have hpt : ∀ x, |normalMixtureModel (fs (ns (ms j))) x - normalMixtureModel h_mix x| ≤
        ∑ k : Fin K, |(ws (ms j)).weights k * normalCompPDF (μs (ms j) k) (lams (ms j) k) x -
          w_lim.weights k * normalCompPDF (μ_star k) (lam_star k) x| := fun x ↦ by
      rw [hfs_eq (ms j), normalMixtureModel_mk, normalMixtureDensity_apply,
        normalMixtureDensity_apply, ← Finset.sum_sub_distrib]
      simp only [← normalCompPDF_apply, mul_assoc]
      exact Finset.abs_sum_le_sum_abs _ Finset.univ
    have hint_k : ∀ k : Fin K, Integrable (fun x ↦
        |(ws (ms j)).weights k * normalCompPDF (μs (ms j) k) (lams (ms j) k) x -
          w_lim.weights k * normalCompPDF (μ_star k) (lam_star k) x|) volume := fun k ↦
      (((isLebesgueDensity_normalCompPDF (μs (ms j) k) (hlams (ms j) k)).integrable.const_mul _).sub
        ((isLebesgueDensity_normalCompPDF (μ_star k) (hlam_star_pos k)).integrable.const_mul _)).abs
    exact (integral_mono
      (((isLebesgueDensity_normalMixtureModel _).integrable.sub
        (isLebesgueDensity_normalMixtureModel h_mix).integrable).abs)
      (integrable_finsetSum Finset.univ fun k _ ↦ hint_k k) hpt).trans_eq
      (integral_finsetSum Finset.univ fun k _ ↦ hint_k k)
  have hh_hell : Tendsto (fun j ↦ densityHellingerDist
      (normalMixtureModel (fs (ns (ms j)))) (normalMixtureModel h_mix)) atTop (𝓝 0) :=
    (tendsto_densityHellingerDist_zero_iff_tendsto_l1
      (fun j ↦ isLebesgueDensity_normalMixtureModel (fs (ns (ms j))))
      (isLebesgueDensity_normalMixtureModel h_mix)).mpr hl1_lim
  have hh_weak : Tendsto (fun j ↦ densityProbMeasure
      (isLebesgueDensity_normalMixtureModel (fs (ns (ms j)))))
      atTop (𝓝 (densityProbMeasure (isLebesgueDensity_normalMixtureModel h_mix))) := by
    rw [← tendsto_weakDist_zero_iff_tendsto_probabilityMeasure]
    simpa only [coe_densityProbMeasure] using
      tendsto_weakDist_zero_of_tendsto_densityHellingerDist_zero
        (fun j ↦ isLebesgueDensity_normalMixtureModel (fs (ns (ms j))))
        (isLebesgueDensity_normalMixtureModel h_mix) hh_hell
  have hmeas_eq : densityMeasure (normalMixtureModel h_mix) =
      densityMeasure (normalMixtureModel g) := by
    simpa only [coe_densityProbMeasure] using
      congrArg (fun P : ProbabilityMeasure ℝ ↦ (P : Measure ℝ)) (tendsto_nhds_unique hh_weak hw_sub)
  obtain rfl : h_mix = g := eq_of_dist_eq_zero
    (by rw [dist_normalMixtureSpace, densityHellingerDist_def, hmeas_eq, hellingerDist_self])
  exact ⟨ms, hh_hell⟩

/-- Posterior consistency for `normalMixtureModel` at any density in the KL support of `π₀`. -/
theorem isPosteriorConsistentAt_normalMixtureModel {K : ℕ}
    {π₀ : Measure (NormalMixtureSpace K)} [IsProbabilityMeasure π₀] {g : NormalMixtureSpace K}
    (hkls : IsInKLS normalMixtureModel π₀ g) :
    IsPosteriorConsistentAt normalMixtureModel π₀ g :=
  isPosteriorConsistentAt_of_isSeqIdentifiableAt isDensityModel_normalMixtureModel hkls
    (isSeqIdentifiable_iff.mp isSeqIdentifiable_normalMixtureModel g)

end Papers.arxiv_2504_11360
