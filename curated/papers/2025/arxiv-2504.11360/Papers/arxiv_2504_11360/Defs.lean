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

public import PaperLib.InformationTheory.KullbackLeibler.DivergenceBounds
public import PaperLib.Statistics.Bayesian.GibbsPosterior
public import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
public import Mathlib.Probability.ProductMeasure
public import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Cdf

import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.UniformSpace.HeineCantor
import TauCeti.MeasureTheory.Integral.Bochner.CauchySchwarz

/-!
# Parametric Density Models, Sequential Identifiability, and Posterior Consistency

This module develops the foundational carriers, metric and divergence bridges, Bayesian posterior
and predictive density infrastructure, and classical regularity conditions for parametric density
estimation on `ℝ` under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2504_11360.IsLebesgueDensity`, `Papers.arxiv_2504_11360.densityMeasure`,
  `Papers.arxiv_2504_11360.densityProbMeasure`: Lebesgue probability densities on `ℝ`, their
  induced probability measures, atomlessness, and uniform continuity of their cumulative
  distribution functions.
* `Papers.arxiv_2504_11360.densityHellingerDist`, `Papers.arxiv_2504_11360.densityKL`,
  `Papers.arxiv_2504_11360.weakDist`: Hellinger distance, Kullback–Leibler divergence, and
  Lévy–Prokhorov metric bridges on Lebesgue densities and real probability measures.
* `Papers.arxiv_2504_11360.IsDensityModel`, `Papers.arxiv_2504_11360.IsMetricHellingerEquiv`,
  `Papers.arxiv_2504_11360.IsInKLS`, `Papers.arxiv_2504_11360.IsIdentifiableAt`,
  `Papers.arxiv_2504_11360.IsIdentifiable`, `Papers.arxiv_2504_11360.IsSeqIdentifiableAt`,
  `Papers.arxiv_2504_11360.IsSeqIdentifiable`: measurable parametric density families, parameter
  and Hellinger metric equivalence, Kullback–Leibler prior support, identifiability, and sequential
  identifiability.
* `Papers.arxiv_2504_11360.iidSampleMeasure`, `Papers.arxiv_2504_11360.sampleLikelihood`,
  `Papers.arxiv_2504_11360.posteriorMeasure`, `Papers.arxiv_2504_11360.mixtureDensity`,
  `Papers.arxiv_2504_11360.posteriorPredictiveDensity`: infinite i.i.d. sample law, likelihood
  products, Bayesian posterior measure, mixture density, and posterior predictive density with
  Jensen Hellinger convexity.
* `Papers.arxiv_2504_11360.IsWeaklyConsistentAt`,
  `Papers.arxiv_2504_11360.IsPosteriorConsistentAt`,
  `Papers.arxiv_2504_11360.IsHellingerConsistentAt`: weak, parameter, and Hellinger posterior
  consistency predicates.
* `Papers.arxiv_2504_11360.IsWalkerW1`, `Papers.arxiv_2504_11360.IsWalkerW2`,
  `Papers.arxiv_2504_11360.IsWalkerW3`: classical Walker (1969) regularity assumptions.

## Source correspondence

* `arxiv.tex`:
  Section 1.1,
  Section 2,
  Section 3 (`\label{sec:classical_conditions}`, `\label{walker_ass1}`–`\label{walker_ass3}`),
  Section 4.

## Formalization Notes

None.
-/

public section

open Filter InformationTheory MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2504_11360

/-! ### 1. Lebesgue densities and induced probability measures on `ℝ` -/

/-- A function `f : ℝ → ℝ` is a probability density with respect to Lebesgue measure if it is
Borel measurable, pointwise nonnegative, and has total Lebesgue integral `1`. -/
def IsLebesgueDensity (f : ℝ → ℝ) : Prop :=
  Measurable f ∧ (∀ x, 0 ≤ f x) ∧ ∫ x, f x = 1

/-- Unfolding characterization of `IsLebesgueDensity`. -/
@[simp, grind =]
theorem isLebesgueDensity_iff {f : ℝ → ℝ} :
    IsLebesgueDensity f ↔ Measurable f ∧ (∀ x, 0 ≤ f x) ∧ ∫ x, f x = 1 := by rfl

/-- A Lebesgue probability density is measurable. -/
theorem IsLebesgueDensity.measurable {f : ℝ → ℝ} (hf : IsLebesgueDensity f) : Measurable f :=
  hf.1

/-- A Lebesgue probability density is pointwise nonnegative. -/
theorem IsLebesgueDensity.nonneg {f : ℝ → ℝ} (hf : IsLebesgueDensity f) (x : ℝ) : 0 ≤ f x :=
  hf.2.1 x

/-- A Lebesgue probability density integrates to `1` over `ℝ`. -/
theorem IsLebesgueDensity.integral_eq_one {f : ℝ → ℝ} (hf : IsLebesgueDensity f) :
    ∫ x, f x = 1 :=
  hf.2.2

/-- Every `IsLebesgueDensity` is integrable with respect to Lebesgue measure on `ℝ`. -/
theorem IsLebesgueDensity.integrable {f : ℝ → ℝ} (hf : IsLebesgueDensity f) :
    Integrable f volume := by
  by_contra hnot
  linarith [hf.integral_eq_one, integral_undef hnot]

/-- The measure on `ℝ` with Radon–Nikodym density `x ↦ ENNReal.ofReal (f x)` with respect to
Lebesgue measure. -/
noncomputable def densityMeasure (f : ℝ → ℝ) : Measure ℝ :=
  volume.withDensity (fun x ↦ ENNReal.ofReal (f x))

/-- Definitional formula for `densityMeasure`. -/
theorem densityMeasure_def (f : ℝ → ℝ) :
    densityMeasure f = volume.withDensity (fun x ↦ ENNReal.ofReal (f x)) := by rfl

/-- Evaluation of `densityMeasure f` on a measurable set `s`. -/
@[simp, grind =]
theorem densityMeasure_apply (f : ℝ → ℝ) {s : Set ℝ} (hs : MeasurableSet s) :
    densityMeasure f s = ∫⁻ x in s, ENNReal.ofReal (f x) :=
  withDensity_apply _ hs

/-- Real measure evaluation of `densityMeasure f` as a set integral for a Lebesgue density `f`. -/
theorem densityMeasure_real_apply {f : ℝ → ℝ} (hf : IsLebesgueDensity f) {s : Set ℝ}
    (hs : MeasurableSet s) :
    (densityMeasure f).real s = ∫ x in s, f x := by
  rw [measureReal_def, densityMeasure_apply f hs,
    ← ofReal_integral_eq_lintegral_ofReal hf.integrable.integrableOn
      (ae_of_all _ fun x ↦ hf.nonneg x),
    ENNReal.toReal_ofReal (setIntegral_nonneg hs fun x _ ↦ hf.nonneg x)]

/-- `densityMeasure f` is absolutely continuous with respect to Lebesgue measure. -/
theorem densityMeasure_absolutelyContinuous (f : ℝ → ℝ) : densityMeasure f ≪ volume :=
  withDensity_absolutelyContinuous volume _

/-- If `f` is a Lebesgue probability density, `densityMeasure f` is a probability measure. -/
theorem IsLebesgueDensity.isProbabilityMeasure_densityMeasure {f : ℝ → ℝ}
    (hf : IsLebesgueDensity f) : IsProbabilityMeasure (densityMeasure f) := by
  refine ⟨?_⟩
  rw [densityMeasure_apply f MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal hf.integrable (ae_of_all _ hf.nonneg),
    hf.integral_eq_one, ENNReal.ofReal_one]

/-- If `f` is a Lebesgue probability density, `densityMeasure f` assigns mass zero to singletons. -/
theorem IsLebesgueDensity.noAtoms_densityMeasure {f : ℝ → ℝ} (_hf : IsLebesgueDensity f) :
    NullSingletonClass (densityMeasure f) :=
  ⟨fun x ↦ densityMeasure_absolutelyContinuous f (measure_singleton x)⟩

/-- Integration against `densityMeasure f` reduces to Lebesgue integration against `f`. -/
theorem IsLebesgueDensity.integral_densityMeasure {f : ℝ → ℝ} (hf : IsLebesgueDensity f)
    (g : ℝ → ℝ) :
    ∫ x, g x ∂(densityMeasure f) = ∫ x, g x * f x := by
  rw [densityMeasure_def, integral_withDensity_eq_integral_toReal_smul hf.measurable.ennreal_ofReal
    (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  dsimp only
  rw [ENNReal.toReal_ofReal (hf.nonneg x), smul_eq_mul, mul_comm]

/-- The cumulative distribution function of `densityMeasure f` is continuous on `ℝ`. -/
theorem IsLebesgueDensity.continuous_cdf_densityMeasure {f : ℝ → ℝ} (hf : IsLebesgueDensity f) :
    Continuous (cdf (densityMeasure f)) := by
  let _ : IsProbabilityMeasure (densityMeasure f) := hf.isProbabilityMeasure_densityMeasure
  let _ : NullSingletonClass (densityMeasure f) := hf.noAtoms_densityMeasure
  exact Measure.continuous_cdf_of_noAtoms (densityMeasure f)

private lemma uniformContinuous_of_continuous_of_tendsto_atBot_atTop {F : ℝ → ℝ} {a b : ℝ}
    (hcont : Continuous F) (hbot : Tendsto F atBot (𝓝 a)) (htop : Tendsto F atTop (𝓝 b)) :
    UniformContinuous F := by
  rw [Metric.uniformContinuous_iff]
  intro ε hε
  obtain ⟨L, hL⟩ := eventually_atBot.mp (Metric.tendsto_nhds.mp hbot (ε / 2) (half_pos hε))
  obtain ⟨R, hR⟩ := eventually_atTop.mp (Metric.tendsto_nhds.mp htop (ε / 2) (half_pos hε))
  let A : ℝ := min L 0 - 1
  let B : ℝ := max R 0 + 1
  have hAL1 : A + 1 ≤ L := by dsimp [A]; linarith [min_le_left L 0]
  have hRB1 : R ≤ B - 1 := by dsimp [B]; linarith [le_max_left R 0]
  have hAL : A ≤ L := by linarith
  have hRB : R ≤ B := by linarith
  obtain ⟨δ₀, hδ₀, hIcc⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous (s := Icc A B) hcont.continuousOn) ε hε
  refine ⟨min δ₀ 1, lt_min hδ₀ zero_lt_one, fun x y hxy ↦ ?_⟩
  have hxy_lt : x - y < 1 ∧ -(1 : ℝ) < x - y := by
    have h1 : |x - y| < 1 := by simpa [Real.dist_eq] using hxy.trans_le (min_le_right δ₀ 1)
    exact ⟨(abs_lt.mp h1).2, (abs_lt.mp h1).1⟩
  by_cases hxL : x ≤ A
  · exact (dist_triangle_right _ _ a).trans_lt
      ((add_lt_add (hL x (hxL.trans hAL)) (hL y (by linarith [hxy_lt.2]))).trans_eq (add_halves ε))
  · by_cases hxB : B ≤ x
    · exact (dist_triangle_right _ _ b).trans_lt ((add_lt_add (hR x (hRB.trans hxB))
        (hR y (by linarith [hxy_lt.1]))).trans_eq (add_halves ε))
    · push Not at hxL hxB
      by_cases hyAB : y ∈ Icc A B
      · exact hIcc x ⟨hxL.le, hxB.le⟩ y hyAB (hxy.trans_le (min_le_left δ₀ 1))
      · rw [mem_Icc, not_and_or] at hyAB; push Not at hyAB
        rcases hyAB with hyA | hyB
        · exact (dist_triangle_right _ _ a).trans_lt ((add_lt_add (hL x (by linarith [hxy_lt.1]))
            (hL y (hyA.le.trans hAL))).trans_eq (add_halves ε))
        · exact (dist_triangle_right _ _ b).trans_lt ((add_lt_add (hR x (by linarith [hxy_lt.2]))
            (hR y (hRB.trans hyB.le))).trans_eq (add_halves ε))

/-- The cumulative distribution function of `densityMeasure f` is uniformly continuous on `ℝ`. -/
theorem IsLebesgueDensity.uniformContinuous_cdf_densityMeasure {f : ℝ → ℝ}
    (hf : IsLebesgueDensity f) : UniformContinuous (cdf (densityMeasure f)) :=
  uniformContinuous_of_continuous_of_tendsto_atBot_atTop hf.continuous_cdf_densityMeasure
    (tendsto_cdf_atBot (densityMeasure f)) (tendsto_cdf_atTop (densityMeasure f))

/-- The bundled `ProbabilityMeasure ℝ` associated with a Lebesgue probability density `f`. -/
noncomputable def densityProbMeasure {f : ℝ → ℝ} (hf : IsLebesgueDensity f) :
    ProbabilityMeasure ℝ :=
  ⟨densityMeasure f, hf.isProbabilityMeasure_densityMeasure⟩

/-- Coercing `densityProbMeasure hf` to `Measure ℝ` recovers `densityMeasure f`. -/
@[simp, grind =]
theorem coe_densityProbMeasure {f : ℝ → ℝ} (hf : IsLebesgueDensity f) :
    (densityProbMeasure hf : Measure ℝ) = densityMeasure f := by rfl

/-! ### 2. Hellinger distance, KL divergence, and Lévy–Prokhorov distance bridges -/

/-- The Hellinger distance $d_h(f, g)$ between real density functions `f` and `g`, defined via
`InformationTheory.hellingerDist` on `densityMeasure f` and `densityMeasure g`. -/
noncomputable def densityHellingerDist (f g : ℝ → ℝ) : ℝ :=
  hellingerDist (densityMeasure f) (densityMeasure g)

/-- Definitional formula for `densityHellingerDist`. -/
theorem densityHellingerDist_def (f g : ℝ → ℝ) :
    densityHellingerDist f g = hellingerDist (densityMeasure f) (densityMeasure g) := by rfl

/-- The Hellinger distance from a density function to itself is zero. -/
@[simp, grind =]
theorem densityHellingerDist_self (f : ℝ → ℝ) : densityHellingerDist f f = 0 := by
  simp [densityHellingerDist_def]

/-- Symmetry of `densityHellingerDist`. -/
theorem densityHellingerDist_comm (f g : ℝ → ℝ) :
    densityHellingerDist f g = densityHellingerDist g f := by
  rw [densityHellingerDist_def, densityHellingerDist_def, hellingerDist_comm]

/-- `densityHellingerDist` is always nonnegative. -/
theorem densityHellingerDist_nonneg (f g : ℝ → ℝ) : 0 ≤ densityHellingerDist f g :=
  hellingerDist_nonneg _ _

/-- Triangle inequality for `densityHellingerDist` on Lebesgue probability densities. -/
theorem densityHellingerDist_triangle {f g h : ℝ → ℝ}
    (hf : IsLebesgueDensity f) (hg : IsLebesgueDensity g) (hh : IsLebesgueDensity h) :
    densityHellingerDist f h ≤ densityHellingerDist f g + densityHellingerDist g h := by
  let _ := hf.isProbabilityMeasure_densityMeasure
  let _ := hg.isProbabilityMeasure_densityMeasure
  let _ := hh.isProbabilityMeasure_densityMeasure
  exact hellingerDist_triangle (densityMeasure f) (densityMeasure g) (densityMeasure h)

/-- Upper bound `densityHellingerDist f g ≤ √2` on Lebesgue probability densities. -/
theorem densityHellingerDist_le_sqrt_two {f g : ℝ → ℝ}
    (hf : IsLebesgueDensity f) (hg : IsLebesgueDensity g) :
    densityHellingerDist f g ≤ √2 := by
  let _ := hf.isProbabilityMeasure_densityMeasure
  let _ := hg.isProbabilityMeasure_densityMeasure
  exact hellingerDist_le_sqrt_two (densityMeasure f) (densityMeasure g)

/-- Squared Hellinger distance integral formula `d_h(f, g)^2 = ∫ x, (√(f x) - √(g x))^2`. -/
theorem sq_densityHellingerDist_eq_integral {f g : ℝ → ℝ}
    (hf : IsLebesgueDensity f) (hg : IsLebesgueDensity g) :
    densityHellingerDist f g ^ 2 = ∫ x, (√(f x) - √(g x)) ^ 2 := by
  rw [densityHellingerDist_def, sq_hellingerDist, densityMeasure_def, densityMeasure_def,
    hellingerSq_withDensity_ofReal hf.measurable.aemeasurable hg.measurable.aemeasurable
      (ae_of_all _ hf.nonneg) (ae_of_all _ hg.nonneg)]

/-- Hellinger distance integral formula `d_h(f, g) = √(∫ x, (√(f x) - √(g x))^2)`. -/
theorem densityHellingerDist_eq_sqrt_integral {f g : ℝ → ℝ}
    (hf : IsLebesgueDensity f) (hg : IsLebesgueDensity g) :
    densityHellingerDist f g = √(∫ x, (√(f x) - √(g x)) ^ 2) := by
  rw [← Real.sqrt_sq (densityHellingerDist_nonneg f g), sq_densityHellingerDist_eq_integral hf hg]

private lemma integrable_sqrt_mul_of_isLebesgueDensity {f g : ℝ → ℝ}
    (hf : IsLebesgueDensity f) (hg : IsLebesgueDensity g) :
    Integrable (fun x ↦ √(f x * g x)) volume := by
  refine ((hf.integrable.add hg.integrable).div_const 2).mono'
    ((hf.measurable.mul hg.measurable).sqrt.aestronglyMeasurable) ?_
  filter_upwards with x
  rw [Real.norm_of_nonneg (Real.sqrt_nonneg _), Pi.add_apply]
  have hsq : 0 ≤ (√(f x) - √(g x)) ^ 2 := sq_nonneg _
  rw [sub_sq, Real.sq_sqrt (hf.nonneg x), Real.sq_sqrt (hg.nonneg x), mul_assoc,
    ← Real.sqrt_mul (hf.nonneg x)] at hsq
  linarith

private lemma integrable_sq_sqrt_sub_of_isLebesgueDensity {f g : ℝ → ℝ}
    (hf : IsLebesgueDensity f) (hg : IsLebesgueDensity g) :
    Integrable (fun x ↦ (√(f x) - √(g x)) ^ 2) volume := by
  refine ((hf.integrable.add hg.integrable).sub
    ((integrable_sqrt_mul_of_isLebesgueDensity hf hg).const_mul 2)).congr ?_
  filter_upwards with x
  change f x + g x - 2 * √(f x * g x) = (√(f x) - √(g x)) ^ 2
  rw [sub_sq, Real.sq_sqrt (hf.nonneg x), Real.sq_sqrt (hg.nonneg x), mul_assoc,
    ← Real.sqrt_mul (hf.nonneg x)]
  ring

/-- Affinity expansion `d_h(f, g)^2 = 2 - 2 * ∫ x, √(f x * g x)` for Lebesgue densities. -/
theorem sq_densityHellingerDist_eq_two_sub_two_integral_sqrt_mul {f g : ℝ → ℝ}
    (hf : IsLebesgueDensity f) (hg : IsLebesgueDensity g) :
    densityHellingerDist f g ^ 2 = 2 - 2 * ∫ x, √(f x * g x) := by
  rw [sq_densityHellingerDist_eq_integral hf hg]
  have hcongr : (fun x ↦ (√(f x) - √(g x)) ^ 2) =
      fun x ↦ (f x + g x) - 2 * √(f x * g x) := by
    ext x
    rw [sub_sq, Real.sq_sqrt (hf.nonneg x), Real.sq_sqrt (hg.nonneg x), mul_assoc,
      ← Real.sqrt_mul (hf.nonneg x)]
    ring
  have hfg_int : Integrable (fun x ↦ f x + g x) volume := hf.integrable.add hg.integrable
  rw [hcongr, integral_sub hfg_int
    ((integrable_sqrt_mul_of_isLebesgueDensity hf hg).const_mul 2),
    integral_add hf.integrable hg.integrable, integral_const_mul,
    hf.integral_eq_one, hg.integral_eq_one]
  ring

/-- Lower $L^1$ comparison bound `d_h(f, g)^2 ≤ ∫ x, |f x - g x|`. -/
theorem sq_densityHellingerDist_le_integral_abs_sub {f g : ℝ → ℝ}
    (hf : IsLebesgueDensity f) (hg : IsLebesgueDensity g) :
    densityHellingerDist f g ^ 2 ≤ ∫ x, |f x - g x| := by
  rw [sq_densityHellingerDist_eq_integral hf hg]
  refine integral_mono (integrable_sq_sqrt_sub_of_isLebesgueDensity hf hg)
    (hf.integrable.sub hg.integrable).abs fun x ↦ ?_
  dsimp only
  have habs_le : |√(f x) - √(g x)| ≤ √(f x) + √(g x) :=
    abs_le.mpr ⟨by linarith [Real.sqrt_nonneg (f x)], by linarith [Real.sqrt_nonneg (g x)]⟩
  have hprod : (√(f x) - √(g x)) * (√(f x) + √(g x)) = f x - g x := by
    conv_rhs => rw [← Real.sq_sqrt (hf.nonneg x), ← Real.sq_sqrt (hg.nonneg x)]
    ring
  calc (√(f x) - √(g x)) ^ 2
      = |√(f x) - √(g x)| * |√(f x) - √(g x)| := by rw [← sq_abs, sq]
    _ ≤ |√(f x) - √(g x)| * (√(f x) + √(g x)) :=
        mul_le_mul_of_nonneg_left habs_le (abs_nonneg _)
    _ = |√(f x) - √(g x)| * |√(f x) + √(g x)| := by
        rw [abs_of_nonneg (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))]
    _ = |f x - g x| := by rw [← abs_mul, hprod]

/-- Scheffé identity `∫ x, |f x - g x| = 2 * ((densityMeasure f).real {g < f} - ...)` on
Lebesgue densities. -/
theorem integral_abs_sub_eq_two_mul_measureReal_sub {f g : ℝ → ℝ}
    (hf : IsLebesgueDensity f) (hg : IsLebesgueDensity g) :
    ∫ x, |f x - g x| =
      2 * ((densityMeasure f).real {x | g x < f x} -
        (densityMeasure g).real {x | g x < f x}) := by
  set A := {x : ℝ | g x < f x}
  have hA : MeasurableSet A := measurableSet_lt hg.measurable hf.measurable
  have hsub : Integrable (fun x ↦ f x - g x) volume := hf.integrable.sub hg.integrable
  have hsplit_sub : (∫ x in A, (f x - g x)) + ∫ x in Aᶜ, (f x - g x) = 0 := by
    rw [integral_add_compl hA hsub, integral_sub hf.integrable hg.integrable,
      hf.integral_eq_one, hg.integral_eq_one, sub_self]
  have hA_abs : ∫ x in A, |f x - g x| = ∫ x in A, (f x - g x) :=
    setIntegral_congr_fun hA fun _ hx ↦ abs_of_pos (sub_pos.mpr hx)
  have hAc_abs : ∫ x in Aᶜ, |f x - g x| = -∫ x in Aᶜ, (f x - g x) := by
    rw [← integral_neg]
    exact setIntegral_congr_fun hA.compl fun _ hx ↦ abs_of_nonpos (sub_nonpos.mpr (not_lt.mp hx))
  rw [← integral_add_compl hA hsub.abs, hA_abs, hAc_abs, densityMeasure_real_apply hf hA,
    densityMeasure_real_apply hg hA, ← integral_sub hf.integrable.integrableOn
      hg.integrable.integrableOn]
  linarith

/-- Squared Hellinger upper bound in terms of the positive-excess event `{x | g x < f x}`. -/
theorem sq_densityHellingerDist_le_two_mul_measureReal_sub {f g : ℝ → ℝ}
    (hf : IsLebesgueDensity f) (hg : IsLebesgueDensity g) :
    densityHellingerDist f g ^ 2 ≤
      2 * ((densityMeasure f).real {x | g x < f x} -
        (densityMeasure g).real {x | g x < f x}) :=
  (sq_densityHellingerDist_le_integral_abs_sub hf hg).trans_eq
    (integral_abs_sub_eq_two_mul_measureReal_sub hf hg)

/-- Upper $L^1$ comparison bound `∫ x, |f x - g x| ≤ 2 * d_h(f, g)` via Cauchy–Schwarz. -/
theorem integral_abs_sub_le_two_mul_densityHellingerDist {f g : ℝ → ℝ}
    (hf : IsLebesgueDensity f) (hg : IsLebesgueDensity g) :
    ∫ x, |f x - g x| ≤ 2 * densityHellingerDist f g := by
  let u : ℝ → ℝ := fun x ↦ |√(f x) - √(g x)|
  let v : ℝ → ℝ := fun x ↦ √(f x) + √(g x)
  have hu_meas : Measurable u := (hf.measurable.sqrt.sub hg.measurable.sqrt).norm
  have hv_meas : Measurable v := hf.measurable.sqrt.add hg.measurable.sqrt
  have hu2_eq : (fun x ↦ u x ^ 2) = fun x ↦ (√(f x) - √(g x)) ^ 2 := funext fun _ ↦ sq_abs _
  have hv2_int : Integrable (fun x ↦ v x ^ 2) volume := by
    refine ((hf.integrable.add hg.integrable).add
      ((integrable_sqrt_mul_of_isLebesgueDensity hf hg).const_mul 2)).congr ?_
    filter_upwards with x
    change f x + g x + 2 * √(f x * g x) = (√(f x) + √(g x)) ^ 2
    rw [add_sq, Real.sq_sqrt (hf.nonneg x), Real.sq_sqrt (hg.nonneg x), mul_assoc,
      ← Real.sqrt_mul (hf.nonneg x)]
    ring
  have hu_lp : MemLp u 2 volume :=
    (memLp_two_iff_integrable_sq hu_meas.aestronglyMeasurable).mpr
      (hu2_eq ▸ integrable_sq_sqrt_sub_of_isLebesgueDensity hf hg)
  have hv_lp : MemLp v 2 volume :=
    (memLp_two_iff_integrable_sq hv_meas.aestronglyMeasurable).mpr hv2_int
  have huv_eq : (fun x ↦ u x * v x) = fun x ↦ |f x - g x| := by
    ext x; dsimp only [u, v]
    have hprod : (√(f x) - √(g x)) * (√(f x) + √(g x)) = f x - g x := by
      conv_rhs => rw [← Real.sq_sqrt (hf.nonneg x), ← Real.sq_sqrt (hg.nonneg x)]
      ring
    rw [← abs_of_nonneg (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)), ← abs_mul, hprod]
  have hcs := TauCeti.sq_integral_mul_le_integral_sq_mul_integral_sq hu_lp hv_lp
  rw [huv_eq, hu2_eq, ← sq_densityHellingerDist_eq_integral hf hg] at hcs
  have hv2_le : ∫ x, v x ^ 2 ≤ 4 := by
    have hpt : ∀ x, v x ^ 2 ≤ 2 * (f x + g x) := fun x ↦ by
      have h0 : 0 ≤ (√(f x) - √(g x)) ^ 2 := sq_nonneg _
      dsimp only [v]
      rw [add_sq, Real.sq_sqrt (hf.nonneg x), Real.sq_sqrt (hg.nonneg x)]
      rw [sub_sq, Real.sq_sqrt (hf.nonneg x), Real.sq_sqrt (hg.nonneg x)] at h0
      linarith
    have hfg_int : Integrable (fun x ↦ f x + g x) volume := hf.integrable.add hg.integrable
    calc ∫ x, v x ^ 2 ≤ ∫ x, 2 * (f x + g x) :=
          integral_mono hv2_int (hfg_int.const_mul 2) hpt
      _ = 2 * ((∫ x, f x) + ∫ x, g x) := by
          rw [integral_const_mul, integral_add hf.integrable hg.integrable]
      _ = 4 := by rw [hf.integral_eq_one, hg.integral_eq_one]; norm_num
  have hsq : (∫ x, |f x - g x|) ^ 2 ≤ (2 * densityHellingerDist f g) ^ 2 := by
    calc (∫ x, |f x - g x|) ^ 2
        ≤ densityHellingerDist f g ^ 2 * ∫ x, v x ^ 2 := hcs
      _ ≤ densityHellingerDist f g ^ 2 * 4 := mul_le_mul_of_nonneg_left hv2_le (sq_nonneg _)
      _ = (2 * densityHellingerDist f g) ^ 2 := by ring
  have hnn_lhs : 0 ≤ ∫ x, |f x - g x| := integral_nonneg fun _ ↦ abs_nonneg _
  have hnn_rhs : 0 ≤ 2 * densityHellingerDist f g :=
    mul_nonneg zero_le_two (densityHellingerDist_nonneg f g)
  nlinarith [Real.sqrt_le_sqrt hsq, Real.sqrt_sq hnn_lhs, Real.sqrt_sq hnn_rhs]

/-- Topological equivalence of Hellinger convergence and $L^1$ convergence on Lebesgue probability
densities. -/
theorem tendsto_densityHellingerDist_zero_iff_tendsto_l1 {fs : ℕ → ℝ → ℝ} {g : ℝ → ℝ}
    (hfs : ∀ k, IsLebesgueDensity (fs k)) (hg : IsLebesgueDensity g) :
    Tendsto (fun k ↦ densityHellingerDist (fs k) g) atTop (𝓝 0) ↔
      Tendsto (fun k ↦ ∫ x, |fs k x - g x|) atTop (𝓝 0) := by
  refine ⟨fun h ↦ squeeze_zero (fun k ↦ integral_nonneg fun _ ↦ abs_nonneg _)
    (fun k ↦ integral_abs_sub_le_two_mul_densityHellingerDist (hfs k) hg) ?_, fun h ↦ ?_⟩
  · simpa using h.const_mul 2
  · have hsq : Tendsto (fun k ↦ densityHellingerDist (fs k) g ^ 2) atTop (𝓝 0) :=
      squeeze_zero (fun k ↦ sq_nonneg _)
        (fun k ↦ sq_densityHellingerDist_le_integral_abs_sub (hfs k) hg) h
    have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hsq
    simpa [Real.sqrt_zero, Function.comp_def,
      Real.sqrt_sq (densityHellingerDist_nonneg _ g)] using hsqrt

/-- The Kullback–Leibler divergence $\mathrm{KL}(f, g)$ between real density functions `f` and `g`,
defined via `InformationTheory.klDiv` on `densityMeasure f` and `densityMeasure g`. -/
noncomputable def densityKL (f g : ℝ → ℝ) : ℝ≥0∞ :=
  klDiv (densityMeasure f) (densityMeasure g)

/-- Definitional formula for `densityKL`. -/
theorem densityKL_def (f g : ℝ → ℝ) :
    densityKL f g = klDiv (densityMeasure f) (densityMeasure g) := by rfl

/-- The Kullback–Leibler divergence from any real density function to itself is zero. -/
@[simp, grind =]
theorem densityKL_self (f : ℝ → ℝ) : densityKL f f = 0 := by
  rw [densityKL_def, densityMeasure_def]
  exact klDiv_self _

private lemma ae_pos_self_densityMeasure {f : ℝ → ℝ} (hf : IsLebesgueDensity f) :
    ∀ᵐ x ∂(densityMeasure f), 0 < f x := by
  have hS : MeasurableSet {x : ℝ | f x ≤ 0} := measurableSet_le hf.measurable measurable_const
  have hnull : densityMeasure f {x : ℝ | f x ≤ 0} = 0 := by
    rw [densityMeasure_apply f hS, lintegral_eq_zero_iff hf.measurable.ennreal_ofReal]
    filter_upwards [ae_restrict_mem hS] with x hx using ENNReal.ofReal_eq_zero.mpr hx
  rw [ae_iff]
  convert hnull using 2
  ext x; simp

private lemma rnDeriv_densityMeasure_toReal_ae_eq {f g : ℝ → ℝ}
    (hf : IsLebesgueDensity f) (hg : IsLebesgueDensity g)
    (hac : densityMeasure f ≪ densityMeasure g)
    (hg_pos : ∀ᵐ x ∂(densityMeasure f), 0 < g x) :
    ∀ᵐ x ∂(densityMeasure f),
      ((densityMeasure f).rnDeriv (densityMeasure g) x).toReal = f x / g x := by
  let _ := hf.isProbabilityMeasure_densityMeasure
  let _ := hg.isProbabilityMeasure_densityMeasure
  have hchain := Measure.rnDeriv_mul_rnDeriv (κ := volume) hac
  have h_rn_f : (densityMeasure f).rnDeriv volume =ᵐ[volume] fun x ↦ ENNReal.ofReal (f x) :=
    Measure.rnDeriv_withDensity volume hf.measurable.ennreal_ofReal
  have h_rn_g : (densityMeasure g).rnDeriv volume =ᵐ[volume] fun x ↦ ENNReal.ofReal (g x) :=
    Measure.rnDeriv_withDensity volume hg.measurable.ennreal_ofReal
  filter_upwards [hg_pos, (densityMeasure_absolutelyContinuous f).ae_le hchain,
    (densityMeasure_absolutelyContinuous f).ae_le h_rn_f,
    (densityMeasure_absolutelyContinuous f).ae_le h_rn_g,
    hac.ae_le ((densityMeasure f).rnDeriv_lt_top (densityMeasure g))]
    with x hgx hch hrf hrg hrtop
  have h1 : ((densityMeasure f).rnDeriv (densityMeasure g) x *
      (densityMeasure g).rnDeriv volume x).toReal = f x := by
    rw [Pi.mul_apply] at hch
    rw [hch, hrf, ENNReal.toReal_ofReal (hf.nonneg x)]
  rw [ENNReal.toReal_mul, hrg, ENNReal.toReal_ofReal hgx.le] at h1
  exact eq_div_of_mul_eq hgx.ne' h1

/-- Integral formula `densityKL f g = ENNReal.ofReal (∫ x, f x * log (f x / g x))` when `g > 0`
almost everywhere on `{f > 0}` and `f * log (f / g)` is Lebesgue integrable. -/
theorem densityKL_eq_ofReal_integral {f g : ℝ → ℝ}
    (hf : IsLebesgueDensity f) (hg : IsLebesgueDensity g)
    (hsupp : ∀ᵐ x ∂volume, 0 < f x → 0 < g x)
    (hint : Integrable (fun x ↦ f x * Real.log (f x / g x)) volume) :
    densityKL f g = ENNReal.ofReal (∫ x, f x * Real.log (f x / g x)) := by
  let _ := hf.isProbabilityMeasure_densityMeasure
  let _ := hg.isProbabilityMeasure_densityMeasure
  have hac : densityMeasure f ≪ densityMeasure g := by
    intro s hs
    obtain ⟨t, hst, htm, hgt0⟩ := exists_measurable_superset_of_null hs
    refine measure_mono_null hst ?_
    rw [densityMeasure_apply g htm, lintegral_eq_zero_iff hg.measurable.ennreal_ofReal] at hgt0
    rw [densityMeasure_apply f htm, lintegral_eq_zero_iff hf.measurable.ennreal_ofReal]
    filter_upwards [ae_restrict_of_ae hsupp, hgt0] with x hx hgx0
    rw [Pi.zero_apply, ENNReal.ofReal_eq_zero] at hgx0 ⊢
    by_contra hfx
    exact absurd (hx (lt_of_not_ge hfx)) (not_lt.mpr hgx0)
  have hg_pos : ∀ᵐ x ∂(densityMeasure f), 0 < g x := by
    filter_upwards [(densityMeasure_absolutelyContinuous f).ae_le hsupp,
      ae_pos_self_densityMeasure hf] with x hx hfx using hx hfx
  have hllr_ae : llr (densityMeasure f) (densityMeasure g) =ᵐ[densityMeasure f]
      fun x ↦ Real.log (f x / g x) := by
    filter_upwards [rnDeriv_densityMeasure_toReal_ae_eq hf hg hac hg_pos] with x hx
    change Real.log (((densityMeasure f).rnDeriv (densityMeasure g) x).toReal) = _
    rw [hx]
  have hint_df : Integrable (fun x ↦ Real.log (f x / g x)) (densityMeasure f) := by
    rw [densityMeasure_def, integrable_withDensity_iff hf.measurable.ennreal_ofReal
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
    refine hint.congr (ae_of_all _ fun x ↦ ?_)
    dsimp only; rw [ENNReal.toReal_ofReal (hf.nonneg x), mul_comm]
  rw [densityKL_def, klDiv_of_ac_of_integrable hac (hint_df.congr hllr_ae.symm),
    probReal_univ, probReal_univ, add_sub_cancel_right, integral_congr_ae hllr_ae,
    hf.integral_densityMeasure]
  congr 1; exact integral_congr_ae (ae_of_all _ fun _ ↦ mul_comm _ _)

/-- Consequences of finite KL divergence `densityKL f g < ⊤` between Lebesgue densities `f, g`:
absolute continuity, almost-everywhere joint positivity under `densityMeasure f`, integrability and
$L^1$ bound `∫ |log (g / f)| dF ≤ KL(f, g) + 2`, and expectation `∫ log (g / f) dF = -KL(f, g)`. -/
theorem of_densityKL_lt_top {f g : ℝ → ℝ}
    (hf : IsLebesgueDensity f) (hg : IsLebesgueDensity g) (hkl : densityKL f g < ⊤) :
    densityMeasure f ≪ densityMeasure g ∧
      (∀ᵐ x ∂(densityMeasure f), 0 < f x ∧ 0 < g x) ∧
      Integrable (fun x ↦ Real.log (g x / f x)) (densityMeasure f) ∧
      ∫ x, |Real.log (g x / f x)| ∂(densityMeasure f) ≤ (densityKL f g).toReal + 2 ∧
      ∫ x, Real.log (g x / f x) ∂(densityMeasure f) = -(densityKL f g).toReal := by
  let _ := hf.isProbabilityMeasure_densityMeasure
  let _ := hg.isProbabilityMeasure_densityMeasure
  obtain ⟨hac, hllr_int⟩ := klDiv_ne_top_iff.mp hkl.ne
  have hg_zero_null : densityMeasure g {x | g x ≤ 0} = 0 := by
    rw [densityMeasure_apply g (measurableSet_le hg.measurable measurable_const),
      lintegral_eq_zero_iff hg.measurable.ennreal_ofReal]
    filter_upwards [ae_restrict_mem (measurableSet_le hg.measurable measurable_const)] with x hx
    exact ENNReal.ofReal_eq_zero.mpr hx
  have hg_pos : ∀ᵐ x ∂(densityMeasure f), 0 < g x := by
    rw [ae_iff]; convert hac hg_zero_null using 2; ext x; simp
  have hfg_pos : ∀ᵐ x ∂(densityMeasure f), 0 < f x ∧ 0 < g x :=
    (ae_pos_self_densityMeasure hf).and hg_pos
  have hlog_neg_ae : (fun x ↦ Real.log (g x / f x)) =ᵐ[densityMeasure f]
      fun x ↦ -llr (densityMeasure f) (densityMeasure g) x := by
    filter_upwards [rnDeriv_densityMeasure_toReal_ae_eq hf hg hac hg_pos] with x hrx
    change Real.log (g x / f x) =
      -Real.log (((densityMeasure f).rnDeriv (densityMeasure g) x).toReal)
    rw [hrx, ← Real.log_inv, inv_div]
  have hint_log : Integrable (fun x ↦ Real.log (g x / f x)) (densityMeasure f) :=
    hllr_int.neg.congr hlog_neg_ae.symm
  have hint_eq : ∫ x, Real.log (g x / f x) ∂(densityMeasure f) = -(densityKL f g).toReal := by
    rw [integral_congr_ae hlog_neg_ae, integral_neg, densityKL_def, toReal_klDiv hac hllr_int,
      probReal_univ, probReal_univ, add_sub_cancel_right]
  have hl1_bound :
      ∫ x, |Real.log (g x / f x)| ∂(densityMeasure f) ≤ (densityKL f g).toReal + 2 := by
    set E := {x : ℝ | 0 < f x ∧ f x ≤ g x}
    have hE : MeasurableSet E :=
      (measurableSet_lt measurable_const hf.measurable).inter
        (measurableSet_le hf.measurable hg.measurable)
    have h_ident : ∀ᵐ x ∂(densityMeasure f),
        |Real.log (g x / f x)| =
          2 * E.indicator (fun y ↦ Real.log (g y / f y)) x - Real.log (g x / f x) := by
      filter_upwards [hfg_pos] with x ⟨hfx, hgx⟩
      by_cases hxE : x ∈ E
      · rw [Set.indicator_of_mem hxE, abs_of_nonneg (Real.log_nonneg ((one_le_div hfx).mpr hxE.2))]
        ring
      · have hlt : g x < f x := lt_of_not_ge fun hle ↦ hxE ⟨hfx, hle⟩
        rw [Set.indicator_of_notMem hxE,
          abs_of_nonpos (Real.log_nonpos (div_pos hgx hfx).le ((div_lt_one hfx).mpr hlt).le)]
        ring
    have hint_ind : Integrable (E.indicator (fun y ↦ Real.log (g y / f y))) (densityMeasure f) :=
      hint_log.indicator hE
    have h_gf_eq : (fun x ↦ E.indicator (fun y ↦ g y / f y - 1) x * f x) =
        E.indicator (fun x ↦ g x - f x) := by
      ext x; by_cases hxE : x ∈ E
      · rw [Set.indicator_of_mem hxE, Set.indicator_of_mem hxE]; field_simp [hxE.1.ne']
      · simp [hxE]
    have hint_gf : Integrable (E.indicator (fun y ↦ g y / f y - 1)) (densityMeasure f) := by
      rw [densityMeasure_def, integrable_withDensity_iff hf.measurable.ennreal_ofReal
        (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
      refine ((hg.integrable.sub hf.integrable).indicator hE).congr ?_
      filter_upwards with x
      change E.indicator (fun x ↦ g x - f x) x =
        E.indicator (fun y ↦ g y / f y - 1) x * (ENNReal.ofReal (f x)).toReal
      rw [ENNReal.toReal_ofReal (hf.nonneg x), ← congrFun h_gf_eq x]
    have hind_le : ∫ x, E.indicator (fun y ↦ Real.log (g y / f y)) x ∂(densityMeasure f) ≤ 1 := by
      have h_pt : ∀ᵐ x ∂(densityMeasure f),
          E.indicator (fun y ↦ Real.log (g y / f y)) x ≤
            E.indicator (fun y ↦ g y / f y - 1) x := by
        filter_upwards [hfg_pos] with x ⟨hfx, hgx⟩
        by_cases hxE : x ∈ E
        · rw [Set.indicator_of_mem hxE, Set.indicator_of_mem hxE]
          exact Real.log_le_sub_one_of_pos (div_pos hgx hfx)
        · simp [hxE]
      calc ∫ x, E.indicator (fun y ↦ Real.log (g y / f y)) x ∂(densityMeasure f)
          ≤ ∫ x, E.indicator (fun y ↦ g y / f y - 1) x ∂(densityMeasure f) :=
            integral_mono_ae hint_ind hint_gf h_pt
        _ = ∫ x, E.indicator (fun x ↦ g x - f x) x := by
            rw [hf.integral_densityMeasure, h_gf_eq]
        _ ≤ ∫ x, g x := integral_mono ((hg.integrable.sub hf.integrable).indicator hE) hg.integrable
            fun x ↦ by
              by_cases hxE : x ∈ E
              · rw [Set.indicator_of_mem hxE]; linarith [hf.nonneg x]
              · rw [Set.indicator_of_notMem hxE]; exact hg.nonneg x
        _ = 1 := hg.integral_eq_one
    rw [integral_congr_ae h_ident, integral_sub (hint_ind.const_mul 2) hint_log,
      integral_const_mul, hint_eq]
    linarith
  exact ⟨hac, hfg_pos, hint_log, hl1_bound, hint_eq⟩

/-- The Lévy–Prokhorov distance $d_w(F, G)$ on measures on `ℝ`, wrapping
`MeasureTheory.levyProkhorovDist`. -/
noncomputable def weakDist (F G : Measure ℝ) : ℝ :=
  levyProkhorovDist F G

/-- Definitional formula for `weakDist`. -/
theorem weakDist_def (F G : Measure ℝ) : weakDist F G = levyProkhorovDist F G := by rfl

/-- `weakDist` from any measure to itself vanishes. -/
@[simp, grind =]
theorem weakDist_self (F : Measure ℝ) : weakDist F F = 0 :=
  levyProkhorovDist_self F

/-- Symmetry of `weakDist`. -/
theorem weakDist_comm (F G : Measure ℝ) : weakDist F G = weakDist G F :=
  levyProkhorovDist_comm F G

/-- `weakDist` is always nonnegative. -/
theorem weakDist_nonneg (F G : Measure ℝ) : 0 ≤ weakDist F G :=
  ENNReal.toReal_nonneg

/-- Triangle inequality for `weakDist` on finite measures on `ℝ`. -/
theorem weakDist_triangle (F G H : Measure ℝ)
    [IsFiniteMeasure F] [IsFiniteMeasure G] [IsFiniteMeasure H] :
    weakDist F H ≤ weakDist F G + weakDist G H :=
  levyProkhorovDist_triangle F G H

/-- Real infimum characterization of the Lévy–Prokhorov metric on probability measures on `ℝ`:
`d_w(F, G) = sInf {δ > 0 | ∀ A measurable, F(A) ≤ G(A^δ) + δ ∧ G(A) ≤ F(A^δ) + δ}`. -/
theorem weakDist_eq_sInf_thickening (F G : Measure ℝ)
    [IsProbabilityMeasure F] [IsProbabilityMeasure G] :
    weakDist F G =
      sInf {δ : ℝ | 0 < δ ∧ ∀ A : Set ℝ, MeasurableSet A →
        F.real A ≤ G.real (Metric.thickening δ A) + δ ∧
        G.real A ≤ F.real (Metric.thickening δ A) + δ} := by
  set S : Set ℝ := {δ : ℝ | 0 < δ ∧ ∀ A : Set ℝ, MeasurableSet A →
      F.real A ≤ G.real (Metric.thickening δ A) + δ ∧
      G.real A ≤ F.real (Metric.thickening δ A) + δ}
  have hle1 : ∀ (μ : Measure ℝ) [IsProbabilityMeasure μ] (A : Set ℝ), μ.real A ≤ 1 := fun μ _ A ↦
    (measureReal_mono (subset_univ A)).trans_eq probReal_univ
  have hSne : S.Nonempty := ⟨1, zero_lt_one, fun A _ ↦
    ⟨by linarith [hle1 F A, @measureReal_nonneg ℝ _ G (Metric.thickening 1 A)],
     by linarith [hle1 G A, @measureReal_nonneg ℝ _ F (Metric.thickening 1 A)]⟩⟩
  have hSbdd : BddBelow S := ⟨0, fun _ hδ ↦ hδ.1.le⟩
  refine le_antisymm (le_csInf hSne fun δ ⟨hδ_pos, hδ⟩ ↦ ?_)
    (le_of_forall_pos_lt_add fun ε hε ↦ ?_)
  · rw [weakDist_def]
    refine levyProkhorovDist_le_of_forall_le F G hδ_pos.le fun ε B hδε hBm ↦ ?_
    have hε_pos : 0 < ε := hδ_pos.trans hδε
    rw [← ofReal_measureReal (μ := F) (s := B),
      ← ofReal_measureReal (μ := G) (s := Metric.thickening ε B),
      ← ENNReal.ofReal_add measureReal_nonneg hε_pos.le]
    exact ENNReal.ofReal_le_ofReal (by
      linarith [(hδ B hBm).1, measureReal_mono (Metric.thickening_mono hδε.le B) (μ := G)])
  · set c : ℝ := weakDist F G + ε / 2
    have hc_pos : 0 < c := by dsimp [c]; linarith [weakDist_nonneg F G]
    have hlt_edist : levyProkhorovEDist F G < ENNReal.ofReal c := by
      rw [← ENNReal.ofReal_toReal (levyProkhorovEDist_ne_top F G)]
      exact (ENNReal.ofReal_lt_ofReal_iff hc_pos).mpr
        (by dsimp [c, weakDist, levyProkhorovDist]; linarith)
    have hc_mem : c ∈ S := by
      refine ⟨hc_pos, fun A hAm ↦ ⟨?_, ?_⟩⟩
      · have htr := ENNReal.toReal_mono
          (ENNReal.add_ne_top.mpr ⟨measure_ne_top G _, ENNReal.ofReal_ne_top⟩)
          (left_measure_le_of_levyProkhorovEDist_lt hlt_edist hAm)
        rwa [ENNReal.toReal_add (measure_ne_top G _) ENNReal.ofReal_ne_top,
          ENNReal.toReal_ofReal hc_pos.le, ← measureReal_def, ← measureReal_def] at htr
      · have htr := ENNReal.toReal_mono
          (ENNReal.add_ne_top.mpr ⟨measure_ne_top F _, ENNReal.ofReal_ne_top⟩)
          (right_measure_le_of_levyProkhorovEDist_lt hlt_edist hAm)
        rwa [ENNReal.toReal_add (measure_ne_top F _) ENNReal.ofReal_ne_top,
          ENNReal.toReal_ofReal hc_pos.le, ← measureReal_def, ← measureReal_def] at htr
    have hcsInf : sInf S ≤ c := csInf_le hSbdd hc_mem
    dsimp [c] at hcsInf; linarith

/-- `weakDist` metrizes weak convergence on `ProbabilityMeasure ℝ`. -/
theorem tendsto_weakDist_zero_iff_tendsto_probabilityMeasure
    {Ps : ℕ → ProbabilityMeasure ℝ} {P : ProbabilityMeasure ℝ} :
    Tendsto (fun j ↦ weakDist (Ps j : Measure ℝ) (P : Measure ℝ)) atTop (𝓝 0) ↔
      Tendsto Ps atTop (𝓝 P) := by
  let homeo := LevyProkhorov.probabilityMeasureHomeomorph (Ω := ℝ)
  have h1 : Tendsto Ps atTop (𝓝 P) ↔ Tendsto (homeo ∘ Ps) atTop (𝓝 (homeo P)) :=
    homeo.isInducing.tendsto_nhds_iff
  have h2 : Tendsto (homeo ∘ Ps) atTop (𝓝 (homeo P)) ↔
      Tendsto (fun j ↦ dist (homeo (Ps j)) (homeo P)) atTop (𝓝 0) :=
    tendsto_iff_dist_tendsto_zero
  exact (h1.trans h2).symm

/-- Upper bound `weakDist F G ≤ ∫ x, |f x - g x|` on Lebesgue probability densities. -/
theorem weakDist_densityMeasure_le_integral_abs_sub {f g : ℝ → ℝ}
    (hf : IsLebesgueDensity f) (hg : IsLebesgueDensity g) :
    weakDist (densityMeasure f) (densityMeasure g) ≤ ∫ x, |f x - g x| := by
  let _ := hf.isProbabilityMeasure_densityMeasure
  let _ := hg.isProbabilityMeasure_densityMeasure
  set δ := ∫ x, |f x - g x|
  have hδ_nn : 0 ≤ δ := integral_nonneg fun _ ↦ abs_nonneg _
  rw [weakDist_def]
  refine levyProkhorovDist_le_of_forall_le (densityMeasure f) (densityMeasure g) hδ_nn
    fun ε B hδε hBm ↦ ?_
  have hε_pos : 0 < ε := hδ_nn.trans_lt hδε
  have hdiff : (densityMeasure f).real B - (densityMeasure g).real B ≤ δ := by
    rw [densityMeasure_real_apply hf hBm, densityMeasure_real_apply hg hBm,
      ← integral_sub hf.integrable.integrableOn hg.integrable.integrableOn]
    exact (setIntegral_mono_on (hf.integrable.sub hg.integrable).integrableOn
      (hf.integrable.sub hg.integrable).abs.integrableOn hBm fun x _ ↦ le_abs_self _).trans
      (setIntegral_le_integral (hf.integrable.sub hg.integrable).abs
        (ae_of_all _ fun _ ↦ abs_nonneg _))
  rw [← ofReal_measureReal (μ := densityMeasure f) (s := B),
    ← ofReal_measureReal (μ := densityMeasure g) (s := Metric.thickening ε B),
    ← ENNReal.ofReal_add measureReal_nonneg hε_pos.le]
  exact ENNReal.ofReal_le_ofReal (by
    linarith [measureReal_mono (Metric.self_subset_thickening hε_pos B) (μ := densityMeasure g)])

/-- Convergence in Hellinger distance implies convergence in `weakDist` (weak convergence). -/
theorem tendsto_weakDist_zero_of_tendsto_densityHellingerDist_zero
    {fs : ℕ → ℝ → ℝ} {g : ℝ → ℝ} (hfs : ∀ j, IsLebesgueDensity (fs j)) (hg : IsLebesgueDensity g)
    (h : Tendsto (fun j ↦ densityHellingerDist (fs j) g) atTop (𝓝 0)) :
    Tendsto (fun j ↦ weakDist (densityMeasure (fs j)) (densityMeasure g)) atTop (𝓝 0) :=
  squeeze_zero (fun _ ↦ weakDist_nonneg _ _)
    (fun j ↦ weakDist_densityMeasure_le_integral_abs_sub (hfs j) hg)
    ((tendsto_densityHellingerDist_zero_iff_tendsto_l1 hfs hg).mp h)

/-! ### 3. Parametric density models, KL support, and sequential identifiability -/

/-- A family `f : Θ → ℝ → ℝ` on a measurable parameter space `Θ` is a parametric density model if
`(θ, x) ↦ f θ x` is jointly measurable and each `f θ` is a Lebesgue probability density. -/
def IsDensityModel {Θ : Type*} [MeasurableSpace Θ] (f : Θ → ℝ → ℝ) : Prop :=
  Measurable (Function.uncurry f) ∧ ∀ θ, IsLebesgueDensity (f θ)

/-- Unfolding characterization of `IsDensityModel`. -/
@[simp, grind =]
theorem isDensityModel_iff {Θ : Type*} [MeasurableSpace Θ] {f : Θ → ℝ → ℝ} :
    IsDensityModel f ↔ Measurable (Function.uncurry f) ∧ ∀ θ, IsLebesgueDensity (f θ) := by rfl

/-- Joint measurability of `Function.uncurry f` for a parametric density model. -/
theorem IsDensityModel.measurable_uncurry {Θ : Type*} [MeasurableSpace Θ] {f : Θ → ℝ → ℝ}
    (hf : IsDensityModel f) : Measurable (Function.uncurry f) :=
  hf.1

/-- Each member `f θ` of an `IsDensityModel` is a Lebesgue probability density. -/
theorem IsDensityModel.isLebesgueDensity {Θ : Type*} [MeasurableSpace Θ] {f : Θ → ℝ → ℝ}
    (hf : IsDensityModel f) (θ : Θ) : IsLebesgueDensity (f θ) :=
  hf.2 θ

/-- Sample measurability of `x ↦ f θ x` for fixed parameter `θ`. -/
theorem IsDensityModel.measurable_apply {Θ : Type*} [MeasurableSpace Θ] {f : Θ → ℝ → ℝ}
    (hf : IsDensityModel f) (θ : Θ) : Measurable (f θ) :=
  (hf.isLebesgueDensity θ).measurable

/-- Parameter measurability of `θ ↦ f θ x` for fixed observation `x : ℝ`. -/
theorem IsDensityModel.measurable_eval {Θ : Type*} [MeasurableSpace Θ] {f : Θ → ℝ → ℝ}
    (hf : IsDensityModel f) (x : ℝ) : Measurable (fun θ ↦ f θ x) :=
  hf.measurable_uncurry.comp (measurable_id.prodMk measurable_const)

/-- Equivalence of sequential convergence in parameter metric and Hellinger metric on `f`. -/
def IsMetricHellingerEquiv {Θ : Type*} [PseudoMetricSpace Θ] (f : Θ → ℝ → ℝ) : Prop :=
  ∀ (θ : Θ) (θs : ℕ → Θ),
    Tendsto (fun k ↦ dist (θs k) θ) atTop (𝓝 0) ↔
      Tendsto (fun k ↦ densityHellingerDist (f (θs k)) (f θ)) atTop (𝓝 0)

/-- Unfolding characterization of `IsMetricHellingerEquiv`. -/
@[simp, grind =]
theorem isMetricHellingerEquiv_iff {Θ : Type*} [PseudoMetricSpace Θ] {f : Θ → ℝ → ℝ} :
    IsMetricHellingerEquiv f ↔ ∀ (θ : Θ) (θs : ℕ → Θ),
      Tendsto (fun k ↦ dist (θs k) θ) atTop (𝓝 0) ↔
        Tendsto (fun k ↦ densityHellingerDist (f (θs k)) (f θ)) atTop (𝓝 0) := by rfl

/-- Kullback–Leibler support condition $\theta_\star \in \mathrm{KLS}(\Pi)$: every positive KL
neighborhood of `f θ_star` carries positive prior mass under `π₀`. -/
def IsInKLS {Θ : Type*} [MeasurableSpace Θ] (f : Θ → ℝ → ℝ) (π₀ : Measure Θ) (θ_star : Θ) : Prop :=
  ∀ ε : ℝ, 0 < ε → 0 < π₀ {θ : Θ | densityKL (f θ_star) (f θ) < ENNReal.ofReal ε}

/-- Unfolding characterization of `IsInKLS`. -/
@[simp, grind =]
theorem isInKLS_iff {Θ : Type*} [MeasurableSpace Θ] {f : Θ → ℝ → ℝ} {π₀ : Measure Θ}
    {θ_star : Θ} :
    IsInKLS f π₀ θ_star ↔
      ∀ ε : ℝ, 0 < ε → 0 < π₀ {θ : Θ | densityKL (f θ_star) (f θ) < ENNReal.ofReal ε} := by rfl

/-- Pointwise model identifiability at `θ_star`: distinct parameters yield distinct probability
distributions. -/
def IsIdentifiableAt {Θ : Type*} (f : Θ → ℝ → ℝ) (θ_star : Θ) : Prop :=
  ∀ θ : Θ, θ ≠ θ_star → densityMeasure (f θ) ≠ densityMeasure (f θ_star)

/-- Unfolding characterization of `IsIdentifiableAt`. -/
@[simp, grind =]
theorem isIdentifiableAt_iff {Θ : Type*} {f : Θ → ℝ → ℝ} {θ_star : Θ} :
    IsIdentifiableAt f θ_star ↔
      ∀ θ : Θ, θ ≠ θ_star → densityMeasure (f θ) ≠ densityMeasure (f θ_star) := by rfl

/-- Global model identifiability on `Θ`. -/
def IsIdentifiable {Θ : Type*} (f : Θ → ℝ → ℝ) : Prop :=
  ∀ θ_star : Θ, IsIdentifiableAt f θ_star

/-- Unfolding characterization of `IsIdentifiable`. -/
@[simp, grind =]
theorem isIdentifiable_iff {Θ : Type*} {f : Θ → ℝ → ℝ} :
    IsIdentifiable f ↔ ∀ θ_star : Θ, IsIdentifiableAt f θ_star := by rfl

/-- Sequential identifiability of `f` at `θ_star`: any parameter sequence `θs` whose induced
distributions converge weakly to `densityMeasure (f θ_star)` converges to `θ_star` in metric. -/
def IsSeqIdentifiableAt {Θ : Type*} [PseudoMetricSpace Θ] (f : Θ → ℝ → ℝ) (θ_star : Θ) : Prop :=
  ∀ θs : ℕ → Θ,
    Tendsto (fun j ↦ weakDist (densityMeasure (f (θs j))) (densityMeasure (f θ_star)))
      atTop (𝓝 0) →
    Tendsto (fun j ↦ dist (θs j) θ_star) atTop (𝓝 0)

/-- Unfolding characterization of `IsSeqIdentifiableAt`. -/
@[simp, grind =]
theorem isSeqIdentifiableAt_iff {Θ : Type*} [PseudoMetricSpace Θ] {f : Θ → ℝ → ℝ} {θ_star : Θ} :
    IsSeqIdentifiableAt f θ_star ↔
      ∀ θs : ℕ → Θ,
        Tendsto (fun j ↦ weakDist (densityMeasure (f (θs j))) (densityMeasure (f θ_star)))
          atTop (𝓝 0) →
        Tendsto (fun j ↦ dist (θs j) θ_star) atTop (𝓝 0) := by rfl

/-- Global sequential identifiability on `Θ`. -/
def IsSeqIdentifiable {Θ : Type*} [PseudoMetricSpace Θ] (f : Θ → ℝ → ℝ) : Prop :=
  ∀ θ_star : Θ, IsSeqIdentifiableAt f θ_star

/-- Unfolding characterization of `IsSeqIdentifiable`. -/
@[simp, grind =]
theorem isSeqIdentifiable_iff {Θ : Type*} [PseudoMetricSpace Θ] {f : Θ → ℝ → ℝ} :
    IsSeqIdentifiable f ↔ ∀ θ_star : Θ, IsSeqIdentifiableAt f θ_star := by rfl

/-- Characterization of `IsSeqIdentifiableAt` via weak convergence in `ProbabilityMeasure ℝ`. -/
theorem isSeqIdentifiableAt_iff_tendsto_probabilityMeasure {Θ : Type*} [PseudoMetricSpace Θ]
    {f : Θ → ℝ → ℝ} (hf : ∀ θ, IsLebesgueDensity (f θ)) (θ_star : Θ) :
    IsSeqIdentifiableAt f θ_star ↔
      ∀ θs : ℕ → Θ,
        Tendsto (fun j ↦ densityProbMeasure (hf (θs j))) atTop
          (𝓝 (densityProbMeasure (hf θ_star))) →
        Tendsto (fun j ↦ dist (θs j) θ_star) atTop (𝓝 0) := by
  rw [isSeqIdentifiableAt_iff]
  refine forall_congr' fun θs ↦ imp_congr_left ?_
  simpa only [coe_densityProbMeasure] using
    tendsto_weakDist_zero_iff_tendsto_probabilityMeasure
      (Ps := fun j ↦ densityProbMeasure (hf (θs j))) (P := densityProbMeasure (hf θ_star))

/-- Quantitative modulus form of sequential identifiability: for every `ε > 0`, there exists
`δ > 0` such that `weakDist (densityMeasure (f θ)) (densityMeasure (f θ_star)) ≤ δ` implies
`dist θ θ_star < ε`. -/
theorem IsSeqIdentifiableAt.exists_weakDist_le_imp_dist_lt {Θ : Type*} [PseudoMetricSpace Θ]
    {f : Θ → ℝ → ℝ} {θ_star : Θ} (hseq : IsSeqIdentifiableAt f θ_star)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ θ : Θ,
      weakDist (densityMeasure (f θ)) (densityMeasure (f θ_star)) ≤ δ → dist θ θ_star < ε := by
  by_contra hnot; push Not at hnot
  choose θs hθs_weak hθs_dist using fun j : ℕ ↦ hnot (1 / ((j : ℝ) + 1)) (by positivity)
  have hd := hseq θs (squeeze_zero (fun _ ↦ weakDist_nonneg _ _) hθs_weak
    tendsto_one_div_add_atTop_nhds_zero_nat)
  obtain ⟨N, hN⟩ := eventually_atTop.mp ((tendsto_order.mp hd).2 ε hε)
  linarith [hN N le_rfl, hθs_dist N]

/-- Pointwise sequential identifiability implies pointwise identifiability on any metric parameter
space. -/
theorem IsSeqIdentifiableAt.isIdentifiableAt {Θ : Type*} [MetricSpace Θ]
    {f : Θ → ℝ → ℝ} {θ_star : Θ} (hseq : IsSeqIdentifiableAt f θ_star) :
    IsIdentifiableAt f θ_star := by
  intro θ hne heq
  have hd := hseq (fun _ ↦ θ) (by simp [heq])
  rw [tendsto_const_nhds_iff, dist_eq_zero] at hd
  exact hne hd

/-- Global sequential identifiability implies global identifiability on any metric parameter space.
-/
theorem IsSeqIdentifiable.isIdentifiable {Θ : Type*} [MetricSpace Θ]
    {f : Θ → ℝ → ℝ} (hseq : IsSeqIdentifiable f) :
    IsIdentifiable f :=
  fun θ_star ↦ (hseq θ_star).isIdentifiableAt

/-! ### 4. Bayesian posterior measure, predictive density, and consistency predicates -/

/-- The infinite product i.i.d. sample distribution $F_{\theta_\star}^\infty$ on `ℕ → ℝ`. -/
noncomputable def iidSampleMeasure {Θ : Type*} (f : Θ → ℝ → ℝ) (θ_star : Θ) : Measure (ℕ → ℝ) :=
  Measure.infinitePi (fun _ : ℕ ↦ densityMeasure (f θ_star))

/-- Definitional formula for `iidSampleMeasure`. -/
theorem iidSampleMeasure_def {Θ : Type*} (f : Θ → ℝ → ℝ) (θ_star : Θ) :
    iidSampleMeasure f θ_star = Measure.infinitePi (fun _ : ℕ ↦ densityMeasure (f θ_star)) := by
  rfl

/-- `iidSampleMeasure f θ_star` is a probability measure when `f θ_star` is a Lebesgue density. -/
theorem IsLebesgueDensity.isProbabilityMeasure_iidSampleMeasure {Θ : Type*} {f : Θ → ℝ → ℝ}
    {θ_star : Θ} (hf : IsLebesgueDensity (f θ_star)) :
    IsProbabilityMeasure (iidSampleMeasure f θ_star) := by
  let _ : ∀ _ : ℕ, IsProbabilityMeasure (densityMeasure (f θ_star)) :=
    fun _ ↦ hf.isProbabilityMeasure_densityMeasure
  rw [iidSampleMeasure_def]; infer_instance

/-- The real $n$-sample product likelihood $\prod_{i=0}^{n-1} f_\theta(\omega_i)$. -/
noncomputable def sampleLikelihood {Θ : Type*} (f : Θ → ℝ → ℝ) (n : ℕ) (ω : ℕ → ℝ) (θ : Θ) : ℝ :=
  ∏ i ∈ Finset.range n, f θ (ω i)

/-- Definitional formula for `sampleLikelihood`. -/
theorem sampleLikelihood_def {Θ : Type*} (f : Θ → ℝ → ℝ) (n : ℕ) (ω : ℕ → ℝ) :
    sampleLikelihood f n ω = fun θ ↦ ∏ i ∈ Finset.range n, f θ (ω i) := by rfl

/-- Pointwise evaluation of `sampleLikelihood`. -/
@[simp, grind =]
theorem sampleLikelihood_apply {Θ : Type*} (f : Θ → ℝ → ℝ) (n : ℕ) (ω : ℕ → ℝ) (θ : Θ) :
    sampleLikelihood f n ω θ = ∏ i ∈ Finset.range n, f θ (ω i) := by rfl

/-- The `ℝ≥0∞`-valued $n$-sample product likelihood. -/
noncomputable def sampleLikelihoodENNReal {Θ : Type*} (f : Θ → ℝ → ℝ) (n : ℕ) (ω : ℕ → ℝ)
    (θ : Θ) : ℝ≥0∞ :=
  ∏ i ∈ Finset.range n, ENNReal.ofReal (f θ (ω i))

/-- Definitional formula for `sampleLikelihoodENNReal`. -/
theorem sampleLikelihoodENNReal_def {Θ : Type*} (f : Θ → ℝ → ℝ) (n : ℕ) (ω : ℕ → ℝ) :
    sampleLikelihoodENNReal f n ω =
      fun θ ↦ ∏ i ∈ Finset.range n, ENNReal.ofReal (f θ (ω i)) := by rfl

/-- Pointwise evaluation of `sampleLikelihoodENNReal`. -/
@[simp, grind =]
theorem sampleLikelihoodENNReal_apply {Θ : Type*} (f : Θ → ℝ → ℝ) (n : ℕ) (ω : ℕ → ℝ) (θ : Θ) :
    sampleLikelihoodENNReal f n ω θ = ∏ i ∈ Finset.range n, ENNReal.ofReal (f θ (ω i)) := by rfl

/-- For a density model `f`, `sampleLikelihoodENNReal f n ω θ` equals
`ENNReal.ofReal (sampleLikelihood f n ω θ)`. -/
theorem IsDensityModel.sampleLikelihoodENNReal_eq_ofReal {Θ : Type*} [MeasurableSpace Θ]
    {f : Θ → ℝ → ℝ} (hf : IsDensityModel f) (n : ℕ) (ω : ℕ → ℝ) (θ : Θ) :
    sampleLikelihoodENNReal f n ω θ = ENNReal.ofReal (sampleLikelihood f n ω θ) := by
  rw [sampleLikelihoodENNReal_apply, sampleLikelihood_apply,
    ENNReal.ofReal_prod_of_nonneg fun i _ ↦ (hf.isLebesgueDensity θ).nonneg (ω i)]

/-- Parameter measurability of `sampleLikelihoodENNReal f n ω`. -/
theorem IsDensityModel.measurable_sampleLikelihoodENNReal {Θ : Type*} [MeasurableSpace Θ]
    {f : Θ → ℝ → ℝ} (hf : IsDensityModel f) (n : ℕ) (ω : ℕ → ℝ) :
    Measurable (sampleLikelihoodENNReal f n ω) := by
  rw [sampleLikelihoodENNReal_def]
  exact Finset.measurable_prod (Finset.range n) fun i _ ↦ (hf.measurable_eval (ω i)).ennreal_ofReal

/-- Parameter measurability of `sampleLikelihood f n ω`. -/
theorem IsDensityModel.measurable_sampleLikelihood {Θ : Type*} [MeasurableSpace Θ]
    {f : Θ → ℝ → ℝ} (hf : IsDensityModel f) (n : ℕ) (ω : ℕ → ℝ) :
    Measurable (sampleLikelihood f n ω) := by
  rw [sampleLikelihood_def]
  exact Finset.measurable_prod (Finset.range n) fun i _ ↦ hf.measurable_eval (ω i)

/-- The Bayesian marginal likelihood $\int_\Theta \prod_{i=0}^{n-1} f_\theta(\omega_i) \,
\mathrm{d}\Pi(\theta)$ in `ℝ≥0∞`. -/
noncomputable def posteriorMarginalENNReal {Θ : Type*} [MeasurableSpace Θ] (f : Θ → ℝ → ℝ)
    (π₀ : Measure Θ) (n : ℕ) (ω : ℕ → ℝ) : ℝ≥0∞ :=
  ∫⁻ θ, sampleLikelihoodENNReal f n ω θ ∂π₀

/-- Definitional formula for `posteriorMarginalENNReal`. -/
theorem posteriorMarginalENNReal_def {Θ : Type*} [MeasurableSpace Θ] (f : Θ → ℝ → ℝ)
    (π₀ : Measure Θ) (n : ℕ) (ω : ℕ → ℝ) :
    posteriorMarginalENNReal f π₀ n ω = ∫⁻ θ, sampleLikelihoodENNReal f n ω θ ∂π₀ := by rfl

/-- The Bayesian posterior measure $\Pi(\mathrm{d}\theta \mid X_{1:n})$, falling back to the prior
`π₀` on the measure-zero event where the marginal likelihood is `0` or `∞`. -/
noncomputable def posteriorMeasure {Θ : Type*} [MeasurableSpace Θ] (f : Θ → ℝ → ℝ)
    (π₀ : Measure Θ) (n : ℕ) (ω : ℕ → ℝ) : Measure Θ :=
  if posteriorMarginalENNReal f π₀ n ω = 0 ∨ posteriorMarginalENNReal f π₀ n ω = ⊤ then π₀
  else π₀.withDensity (fun θ ↦ sampleLikelihoodENNReal f n ω θ / posteriorMarginalENNReal f π₀ n ω)

/-- Definitional formula for `posteriorMeasure`. -/
theorem posteriorMeasure_def {Θ : Type*} [MeasurableSpace Θ] (f : Θ → ℝ → ℝ)
    (π₀ : Measure Θ) (n : ℕ) (ω : ℕ → ℝ) :
    posteriorMeasure f π₀ n ω =
      if posteriorMarginalENNReal f π₀ n ω = 0 ∨ posteriorMarginalENNReal f π₀ n ω = ⊤ then π₀
      else π₀.withDensity
        (fun θ ↦ sampleLikelihoodENNReal f n ω θ / posteriorMarginalENNReal f π₀ n ω) := by rfl

/-- For any parametric density model and proper prior `π₀`, `posteriorMeasure f π₀ n ω` is always a
probability measure. -/
theorem IsDensityModel.isProbabilityMeasure_posteriorMeasure {Θ : Type*} [MeasurableSpace Θ]
    {f : Θ → ℝ → ℝ} (_hf : IsDensityModel f) (π₀ : Measure Θ) [IsProbabilityMeasure π₀]
    (n : ℕ) (ω : ℕ → ℝ) :
    IsProbabilityMeasure (posteriorMeasure f π₀ n ω) := by
  rw [posteriorMeasure_def]
  split_ifs with hZ
  · infer_instance
  · push Not at hZ
    refine ⟨?_⟩
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    simp_rw [div_eq_mul_inv]
    rw [lintegral_mul_const' _ _ (ENNReal.inv_ne_top.mpr hZ.1), ← posteriorMarginalENNReal_def,
      ENNReal.mul_inv_cancel hZ.1 hZ.2]

/-- Under any finite measure `π₀`, the marginal likelihood `posteriorMarginalENNReal f π₀ n ω` is
finite almost surely under `iidSampleMeasure f θ_star`. -/
theorem IsDensityModel.ae_posteriorMarginalENNReal_lt_top {Θ : Type*} [MeasurableSpace Θ]
    {f : Θ → ℝ → ℝ} (hf : IsDensityModel f) (π₀ : Measure Θ) [IsFiniteMeasure π₀]
    (θ_star : Θ) (n : ℕ) :
    ∀ᵐ ω ∂(iidSampleMeasure f θ_star), posteriorMarginalENNReal f π₀ n ω < ⊤ := by
  let hP_star : IsProbabilityMeasure (densityMeasure (f θ_star)) :=
    (hf.isLebesgueDensity θ_star).isProbabilityMeasure_densityMeasure
  let hSF_star : SigmaFinite (densityMeasure (f θ_star)) := inferInstance
  let _ : ∀ _ : ℕ, IsProbabilityMeasure (densityMeasure (f θ_star)) := fun _ ↦ hP_star
  let I : Finset ℕ := Finset.range n
  let _ : ∀ _ : I, SigmaFinite (densityMeasure (f θ_star)) := fun _ ↦ hSF_star
  let Φ : (∀ _ : I, ℝ) → Θ → ℝ≥0∞ := fun y θ ↦ ∏ i : I, ENNReal.ofReal (f θ (y i))
  have hΦ_meas : Measurable (Function.uncurry Φ) :=
    Finset.measurable_prod Finset.univ fun i _ ↦
      (hf.measurable_uncurry.comp
        (measurable_snd.prodMk ((measurable_pi_apply i).comp measurable_fst))).ennreal_ofReal
  let gFin : (∀ _ : I, ℝ) → ℝ≥0∞ := fun y ↦ ∫⁻ θ, Φ y θ ∂π₀
  have hgFin_meas : Measurable gFin := hΦ_meas.lintegral_prod_right'
  have h_restrict_eq : ∀ ω : ℕ → ℝ, posteriorMarginalENNReal f π₀ n ω = gFin (I.restrict ω) :=
    fun ω ↦ lintegral_congr fun θ ↦
      (Finset.prod_attach I (fun j ↦ ENNReal.ofReal (f θ (ω j)))).symm
  have h_tonelli_vol : ∫⁻ y, gFin y ∂(Measure.pi fun _ : I ↦ (volume : Measure ℝ)) = π₀ univ := by
    dsimp [gFin]; rw [lintegral_lintegral_swap hΦ_meas.aemeasurable]
    have h_inner : ∀ θ : Θ, ∫⁻ y, Φ y θ ∂(Measure.pi fun _ : I ↦ (volume : Measure ℝ)) = 1 := by
      intro θ
      have h_eq_ofR : ∀ y : ∀ _ : I, ℝ, Φ y θ = ENNReal.ofReal (∏ i : I, f θ (y i)) :=
        fun y ↦ (ENNReal.ofReal_prod_of_nonneg
          fun i _ ↦ (hf.isLebesgueDensity θ).nonneg (y i)).symm
      rw [lintegral_congr h_eq_ofR, ← ofReal_integral_eq_lintegral_ofReal
        (Integrable.fintype_prod fun _ ↦ (hf.isLebesgueDensity θ).integrable)
        (ae_of_all _ fun y ↦ Finset.prod_nonneg fun i _ ↦ (hf.isLebesgueDensity θ).nonneg (y i)),
        integral_fintype_prod_eq_pow (f θ), (hf.isLebesgueDensity θ).integral_eq_one,
        one_pow, ENNReal.ofReal_one]
    simp_rw [h_inner, lintegral_one]
  have h_ae_vol : ∀ᵐ y ∂(Measure.pi fun _ : I ↦ (volume : Measure ℝ)), gFin y < ⊤ :=
    ae_lt_top hgFin_meas (h_tonelli_vol.trans_lt (measure_lt_top π₀ univ)).ne
  have h_pi_eq : Measure.pi (fun _ : I ↦ densityMeasure (f θ_star)) =
      (Measure.pi fun _ : I ↦ (volume : Measure ℝ)).withDensity
        (fun y : ∀ _ : I, ℝ ↦ ENNReal.ofReal (∏ i : I, f θ_star (y i))) := by
    refine Measure.pi_eq fun s hs ↦ ?_
    have h_ind : ∀ i : I, Integrable ((s i).indicator (f θ_star)) volume :=
      fun i ↦ (hf.isLebesgueDensity θ_star).integrable.indicator (hs i)
    have hind_eq : (univ.pi s).indicator
        (fun y : ∀ _ : I, ℝ ↦ ENNReal.ofReal (∏ i : I, f θ_star (y i))) =
        fun y ↦ ENNReal.ofReal (∏ i : I, (s i).indicator (f θ_star) (y i)) := by
      ext y; by_cases hy : y ∈ univ.pi s
      · rw [Set.indicator_of_mem hy]; exact congrArg ENNReal.ofReal
          (Finset.prod_congr rfl fun i _ ↦ (Set.indicator_of_mem (hy i trivial) _).symm)
      · rw [Set.indicator_of_notMem hy]; rw [mem_univ_pi, not_forall] at hy; obtain ⟨i, hi⟩ := hy
        rw [Finset.prod_eq_zero (Finset.mem_univ i) (Set.indicator_of_notMem hi _),
          ENNReal.ofReal_zero]
    rw [withDensity_apply _ (MeasurableSet.univ_pi hs),
      ← lintegral_indicator (MeasurableSet.univ_pi hs), hind_eq,
      ← ofReal_integral_eq_lintegral_ofReal (Integrable.fintype_prod h_ind)
        (ae_of_all _ fun _ ↦ Finset.prod_nonneg fun _ _ ↦
          Set.indicator_nonneg (fun _ _ ↦ (hf.isLebesgueDensity θ_star).nonneg _) _),
      integral_fintype_prod_eq_prod, ENNReal.ofReal_prod_of_nonneg (fun _ _ ↦ integral_nonneg
        fun _ ↦ Set.indicator_nonneg (fun _ _ ↦ (hf.isLebesgueDensity θ_star).nonneg _) _)]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [ofReal_integral_eq_lintegral_ofReal (h_ind i) (ae_of_all _ fun _ ↦
      Set.indicator_nonneg (fun _ _ ↦ (hf.isLebesgueDensity θ_star).nonneg _) _),
      densityMeasure_apply (f θ_star) (hs i), ← lintegral_indicator (hs i)]
    exact (lintegral_congr fun x ↦ by by_cases hx : x ∈ s i <;> simp [hx]).symm
  have h_ae_pi : ∀ᵐ y ∂(Measure.pi fun _ : I ↦ densityMeasure (f θ_star)), gFin y < ⊤ :=
    (h_pi_eq ▸ withDensity_absolutelyContinuous _ _).ae_le h_ae_vol
  have h_map : (iidSampleMeasure f θ_star).map I.restrict =
      Measure.pi (fun _ : I ↦ densityMeasure (f θ_star)) := by
    rw [iidSampleMeasure_def]
    exact Measure.infinitePi_map_restrict (fun _ : ℕ ↦ densityMeasure (f θ_star))
  rw [← h_map] at h_ae_pi
  have h_ae_ω := (ae_map_iff (Finset.measurable_restrict I).aemeasurable
    (measurableSet_lt hgFin_meas measurable_const)).mp h_ae_pi
  filter_upwards [h_ae_ω] with ω hω using (h_restrict_eq ω).symm ▸ hω

/-- Exact Bayes ratio formula for `(posteriorMeasure f π₀ n ω).real s` on measurable sets `s` when
`0 < posteriorMarginalENNReal f π₀ n ω < ⊤`. -/
theorem IsDensityModel.posteriorMeasure_real_apply_eq_div {Θ : Type*} [MeasurableSpace Θ]
    {f : Θ → ℝ → ℝ} (hf : IsDensityModel f) (π₀ : Measure Θ)
    {n : ℕ} {ω : ℕ → ℝ} (hZ0 : posteriorMarginalENNReal f π₀ n ω ≠ 0)
    (hZtop : posteriorMarginalENNReal f π₀ n ω ≠ ⊤) {s : Set Θ} (hs : MeasurableSet s) :
    (posteriorMeasure f π₀ n ω).real s =
      (∫ θ in s, sampleLikelihood f n ω θ ∂π₀) / (∫ θ, sampleLikelihood f n ω θ ∂π₀) := by
  have hL_nn : ∀ θ, 0 ≤ sampleLikelihood f n ω θ :=
    fun θ ↦ Finset.prod_nonneg fun i _ ↦ (hf.isLebesgueDensity θ).nonneg (ω i)
  have hL_int : Integrable (sampleLikelihood f n ω) π₀ := by
    refine ⟨(hf.measurable_sampleLikelihood n ω).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ hL_nn)]
    simp_rw [← hf.sampleLikelihoodENNReal_eq_ofReal]; exact hZtop.lt_top
  have hZ_eq : posteriorMarginalENNReal f π₀ n ω =
      ENNReal.ofReal (∫ θ, sampleLikelihood f n ω θ ∂π₀) := by
    rw [posteriorMarginalENNReal_def,
      lintegral_congr fun θ ↦ hf.sampleLikelihoodENNReal_eq_ofReal n ω θ,
      ofReal_integral_eq_lintegral_ofReal hL_int (ae_of_all _ hL_nn)]
  have hnum_eq : ∫⁻ θ in s, sampleLikelihoodENNReal f n ω θ ∂π₀ =
      ENNReal.ofReal (∫ θ in s, sampleLikelihood f n ω θ ∂π₀) := by
    rw [lintegral_congr fun θ ↦ hf.sampleLikelihoodENNReal_eq_ofReal n ω θ,
      ofReal_integral_eq_lintegral_ofReal hL_int.integrableOn (ae_of_all _ hL_nn)]
  rw [measureReal_def, posteriorMeasure_def, ite_eq_right (not_or.mpr ⟨hZ0, hZtop⟩),
    withDensity_apply _ hs]
  simp_rw [div_eq_mul_inv]
  rw [lintegral_mul_const' _ _ (ENNReal.inv_ne_top.mpr hZ0), hnum_eq,
    ENNReal.toReal_mul, ENNReal.toReal_inv,
    ENNReal.toReal_ofReal (setIntegral_nonneg hs fun θ _ ↦ hL_nn θ),
    hZ_eq, ENNReal.toReal_ofReal (integral_nonneg hL_nn)]

/-- Outer-measure Bayes ratio upper bound valid for every subset `s ⊆ B` with measurable `B`. -/
theorem posteriorMeasure_real_apply_le_div {Θ : Type*} [MeasurableSpace Θ]
    (f : Θ → ℝ → ℝ) (π₀ : Measure Θ) {n : ℕ} {ω : ℕ → ℝ}
    (hZ0 : posteriorMarginalENNReal f π₀ n ω ≠ 0)
    (hZtop : posteriorMarginalENNReal f π₀ n ω ≠ ⊤)
    {B : Set Θ} (hB : MeasurableSet B) {s : Set Θ} (hsB : s ⊆ B) :
    (posteriorMeasure f π₀ n ω).real s ≤
      (∫⁻ θ in B, sampleLikelihoodENNReal f n ω θ ∂π₀).toReal /
        (posteriorMarginalENNReal f π₀ n ω).toReal := by
  have hmono : (posteriorMeasure f π₀ n ω).real s ≤ (posteriorMeasure f π₀ n ω).real B := by
    let _ : IsFiniteMeasure (posteriorMeasure f π₀ n ω) := by
      rw [posteriorMeasure_def, ite_eq_right (not_or.mpr ⟨hZ0, hZtop⟩)]
      refine isFiniteMeasure_withDensity ?_
      simp_rw [div_eq_mul_inv]
      rw [lintegral_mul_const' _ _ (ENNReal.inv_ne_top.mpr hZ0), ← posteriorMarginalENNReal_def,
        ENNReal.mul_inv_cancel hZ0 hZtop]
      exact ENNReal.one_ne_top
    exact measureReal_mono hsB
  refine hmono.trans_eq ?_
  rw [measureReal_def, posteriorMeasure_def, ite_eq_right (not_or.mpr ⟨hZ0, hZtop⟩),
    withDensity_apply _ hB]
  simp_rw [div_eq_mul_inv]
  rw [lintegral_mul_const' _ _ (ENNReal.inv_ne_top.mpr hZ0), ENNReal.toReal_mul, ENNReal.toReal_inv]

/-- Likelihood-ratio cancellation formula for `(posteriorMeasure f π₀ n ω).real s` when the true
density is positive at all observed sample points `ω 0, ..., ω (n - 1)`. -/
theorem IsDensityModel.posteriorMeasure_real_apply_eq_likelihoodRatio_div
    {Θ : Type*} [MeasurableSpace Θ] {f : Θ → ℝ → ℝ} (hf : IsDensityModel f)
    (π₀ : Measure Θ) {θ_star : Θ} {n : ℕ} {ω : ℕ → ℝ}
    (hω_pos : ∀ i ∈ Finset.range n, 0 < f θ_star (ω i))
    (hZ0 : posteriorMarginalENNReal f π₀ n ω ≠ 0)
    (hZtop : posteriorMarginalENNReal f π₀ n ω ≠ ⊤) {s : Set Θ} (hs : MeasurableSet s) :
    (posteriorMeasure f π₀ n ω).real s =
      (∫ θ in s, (sampleLikelihood f n ω θ / sampleLikelihood f n ω θ_star) ∂π₀) /
        (∫ θ, (sampleLikelihood f n ω θ / sampleLikelihood f n ω θ_star) ∂π₀) := by
  have hstar_pos : 0 < sampleLikelihood f n ω θ_star := Finset.prod_pos hω_pos
  rw [hf.posteriorMeasure_real_apply_eq_div π₀ hZ0 hZtop hs]
  simp_rw [div_eq_mul_inv (sampleLikelihood f n ω _) (sampleLikelihood f n ω θ_star),
    integral_mul_const]
  exact (mul_div_mul_right _ _ (inv_ne_zero hstar_pos.ne')).symm

/-- The mixture density $\int_\Theta f_\theta(x) \, \mathrm{d}Q(\theta)$ induced by a measure `Q`
on the parameter space `Θ`. -/
noncomputable def mixtureDensity {Θ : Type*} [MeasurableSpace Θ] (f : Θ → ℝ → ℝ)
    (Q : Measure Θ) (x : ℝ) : ℝ :=
  ∫ θ, f θ x ∂Q

/-- Definitional formula for `mixtureDensity`. -/
theorem mixtureDensity_def {Θ : Type*} [MeasurableSpace Θ] (f : Θ → ℝ → ℝ) (Q : Measure Θ) :
    mixtureDensity f Q = fun x ↦ ∫ θ, f θ x ∂Q := by rfl

/-- Pointwise evaluation of `mixtureDensity`. -/
@[simp, grind =]
theorem mixtureDensity_apply {Θ : Type*} [MeasurableSpace Θ] (f : Θ → ℝ → ℝ)
    (Q : Measure Θ) (x : ℝ) :
    mixtureDensity f Q x = ∫ θ, f θ x ∂Q := by rfl

/-- The Bayesian posterior predictive density $\hat{f}_n(x) = \int_\Theta f_\theta(x) \,
\Pi(\mathrm{d}\theta \mid X_{1:n})$. -/
noncomputable def posteriorPredictiveDensity {Θ : Type*} [MeasurableSpace Θ] (f : Θ → ℝ → ℝ)
    (π₀ : Measure Θ) (n : ℕ) (ω : ℕ → ℝ) (x : ℝ) : ℝ :=
  mixtureDensity f (posteriorMeasure f π₀ n ω) x

/-- Definitional formula for `posteriorPredictiveDensity`. -/
theorem posteriorPredictiveDensity_def {Θ : Type*} [MeasurableSpace Θ] (f : Θ → ℝ → ℝ)
    (π₀ : Measure Θ) (n : ℕ) (ω : ℕ → ℝ) :
    posteriorPredictiveDensity f π₀ n ω = mixtureDensity f (posteriorMeasure f π₀ n ω) := by rfl

/-- Pointwise evaluation of `posteriorPredictiveDensity`. -/
@[simp, grind =]
theorem posteriorPredictiveDensity_apply {Θ : Type*} [MeasurableSpace Θ] (f : Θ → ℝ → ℝ)
    (π₀ : Measure Θ) (n : ℕ) (ω : ℕ → ℝ) (x : ℝ) :
    posteriorPredictiveDensity f π₀ n ω x = ∫ θ, f θ x ∂(posteriorMeasure f π₀ n ω) := by rfl

private lemma mixtureDensity_eq_toReal_lintegral {Θ : Type*} [MeasurableSpace Θ]
    {f : Θ → ℝ → ℝ} (hf : IsDensityModel f) (Q : Measure Θ) (x : ℝ) :
    mixtureDensity f Q x = (∫⁻ θ, ENNReal.ofReal (f θ x) ∂Q).toReal := by
  rw [mixtureDensity_apply]
  have hnn : ∀ θ, 0 ≤ f θ x := fun θ ↦ (hf.isLebesgueDensity θ).nonneg x
  by_cases hint : Integrable (fun θ ↦ f θ x) Q
  · rw [← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ hnn),
      ENNReal.toReal_ofReal (integral_nonneg hnn)]
  · have htop : ∫⁻ θ, ENNReal.ofReal (f θ x) ∂Q = ⊤ := by
      by_contra hne
      exact hint ⟨(hf.measurable_eval x).aestronglyMeasurable,
        (hasFiniteIntegral_iff_ofReal (ae_of_all _ hnn)).mpr (lt_top_iff_ne_top.mpr hne)⟩
    rw [integral_undef hint, htop, ENNReal.toReal_top]

/-- For any parametric density model `f` and probability measure `Q` on `Θ`, `mixtureDensity f Q`
is a genuine Lebesgue probability density on `ℝ`. -/
theorem IsDensityModel.isLebesgueDensity_mixtureDensity {Θ : Type*} [MeasurableSpace Θ]
    {f : Θ → ℝ → ℝ} (hf : IsDensityModel f) (Q : Measure Θ) [IsProbabilityMeasure Q] :
    IsLebesgueDensity (mixtureDensity f Q) := by
  have h_eq : mixtureDensity f Q = fun x ↦ (∫⁻ θ, ENNReal.ofReal (f θ x) ∂Q).toReal :=
    funext (mixtureDensity_eq_toReal_lintegral hf Q)
  have h_swap_meas : Measurable (fun p : ℝ × Θ ↦ ENNReal.ofReal (f p.2 p.1)) :=
    (hf.measurable_uncurry.comp measurable_swap).ennreal_ofReal
  have h_lint_meas : Measurable (fun x : ℝ ↦ ∫⁻ θ, ENNReal.ofReal (f θ x) ∂Q) :=
    h_swap_meas.lintegral_prod_right'
  have h_meas : Measurable (mixtureDensity f Q) := h_eq ▸ h_lint_meas.ennreal_toReal
  have h_nn : ∀ x, 0 ≤ mixtureDensity f Q x :=
    fun x ↦ integral_nonneg fun θ ↦ (hf.isLebesgueDensity θ).nonneg x
  have h_tonelli : ∫⁻ x, (∫⁻ θ, ENNReal.ofReal (f θ x) ∂Q) ∂volume = 1 := by
    rw [lintegral_lintegral_swap h_swap_meas.aemeasurable]
    have h_inner : ∀ θ, ∫⁻ x, ENNReal.ofReal (f θ x) ∂volume = 1 := fun θ ↦ by
      rw [← ofReal_integral_eq_lintegral_ofReal (hf.isLebesgueDensity θ).integrable
        (ae_of_all _ (hf.isLebesgueDensity θ).nonneg),
        (hf.isLebesgueDensity θ).integral_eq_one, ENNReal.ofReal_one]
    simp_rw [h_inner, lintegral_one, measure_univ]
  have h_ofReal_ae : (fun x ↦ ENNReal.ofReal (mixtureDensity f Q x)) =ᵐ[volume]
      fun x ↦ ∫⁻ θ, ENNReal.ofReal (f θ x) ∂Q := by
    filter_upwards [ae_lt_top h_lint_meas (by rw [h_tonelli]; exact ENNReal.one_ne_top)] with x hx
    rw [h_eq, ENNReal.ofReal_toReal hx.ne]
  have hint_mix : Integrable (mixtureDensity f Q) volume :=
    ⟨h_meas.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal (ae_of_all _ h_nn)).mpr
      (by rw [lintegral_congr_ae h_ofReal_ae, h_tonelli]; exact ENNReal.one_lt_top)⟩
  have h1 := ofReal_integral_eq_lintegral_ofReal hint_mix (ae_of_all _ h_nn)
  rw [lintegral_congr_ae h_ofReal_ae, h_tonelli] at h1
  have h2 := congrArg ENNReal.toReal h1
  rw [ENNReal.toReal_ofReal (integral_nonneg h_nn), ENNReal.toReal_one] at h2
  exact ⟨h_meas, h_nn, h2⟩

/-- **Convexity of squared Hellinger distance in the mixture measure**: for any density model `f`,
probability measure `Q` on `Θ`, and target Lebesgue density `g`,
`d_h(∫ f_θ dQ, g)^2 ≤ ∫ d_h(f_θ, g)^2 dQ`. -/
theorem IsDensityModel.sq_densityHellingerDist_mixtureDensity_le {Θ : Type*} [MeasurableSpace Θ]
    {f : Θ → ℝ → ℝ} (hf : IsDensityModel f) (Q : Measure Θ) [IsProbabilityMeasure Q]
    {g : ℝ → ℝ} (hg : IsLebesgueDensity g) :
    densityHellingerDist (mixtureDensity f Q) g ^ 2 ≤
      ∫ θ, densityHellingerDist (f θ) g ^ 2 ∂Q := by
  have hmix := hf.isLebesgueDensity_mixtureDensity Q
  have h_swap_meas : Measurable (fun p : ℝ × Θ ↦ ENNReal.ofReal (f p.2 p.1)) :=
    (hf.measurable_uncurry.comp measurable_swap).ennreal_ofReal
  have h_tonelli : ∫⁻ x, (∫⁻ θ, ENNReal.ofReal (f θ x) ∂Q) ∂volume = 1 := by
    rw [lintegral_lintegral_swap h_swap_meas.aemeasurable]
    have h_inner : ∀ θ, ∫⁻ x, ENNReal.ofReal (f θ x) ∂volume = 1 := fun θ ↦ by
      rw [← ofReal_integral_eq_lintegral_ofReal (hf.isLebesgueDensity θ).integrable
        (ae_of_all _ (hf.isLebesgueDensity θ).nonneg),
        (hf.isLebesgueDensity θ).integral_eq_one, ENNReal.ofReal_one]
    simp_rw [h_inner, lintegral_one, measure_univ]
  have h_ae_int : ∀ᵐ x ∂volume, Integrable (fun θ ↦ f θ x) Q := by
    filter_upwards [ae_lt_top h_swap_meas.lintegral_prod_right'
      (by rw [h_tonelli]; exact ENNReal.one_ne_top)] with x hx
    exact ⟨(hf.measurable_eval x).aestronglyMeasurable,
      (hasFiniteIntegral_iff_ofReal
        (ae_of_all _ fun θ ↦ (hf.isLebesgueDensity θ).nonneg x)).mpr hx⟩
  have h_ae_sqrt : ∀ᵐ x ∂volume,
      (∫ θ, √(f θ x * g x) ∂Q) ≤ √(mixtureDensity f Q x * g x) := by
    filter_upwards [h_ae_int] with x hint
    have hlp_sqrt : MemLp (fun θ ↦ √(f θ x)) 2 Q :=
      (memLp_two_iff_integrable_sq ((hf.measurable_eval x).sqrt).aestronglyMeasurable).mpr
        (hint.congr (ae_of_all _ fun θ ↦ (Real.sq_sqrt ((hf.isLebesgueDensity θ).nonneg x)).symm))
    have hcs := TauCeti.sq_integral_mul_le_integral_sq_mul_integral_sq hlp_sqrt (memLp_const 1)
    simp only [mul_one, one_pow, integral_const, probReal_univ, smul_eq_mul] at hcs
    have hsq_eq : ∫ θ, (√(f θ x)) ^ 2 ∂Q = mixtureDensity f Q x := by
      rw [mixtureDensity_apply]
      exact integral_congr_ae (ae_of_all _ fun θ ↦
        Real.sq_sqrt ((hf.isLebesgueDensity θ).nonneg x))
    rw [hsq_eq] at hcs
    have hle_sqrt : ∫ θ, √(f θ x) ∂Q ≤ √(mixtureDensity f Q x) := by
      have h := Real.sqrt_le_sqrt hcs
      rwa [Real.sqrt_sq (integral_nonneg fun _ ↦ Real.sqrt_nonneg _)] at h
    have hcongr : (fun θ ↦ √(f θ x * g x)) = fun θ ↦ √(f θ x) * √(g x) :=
      funext fun θ ↦ Real.sqrt_mul ((hf.isLebesgueDensity θ).nonneg x) (g x)
    rw [hcongr, integral_mul_const, Real.sqrt_mul (hmix.nonneg x) (g x)]
    exact mul_le_mul_of_nonneg_right hle_sqrt (Real.sqrt_nonneg _)
  let Ψ : Θ × ℝ → ℝ := fun p ↦ √(f p.1 p.2 * g p.2)
  have hΨ_meas : Measurable Ψ :=
    (hf.measurable_uncurry.mul (hg.measurable.comp measurable_snd)).sqrt
  have hΨ_int : Integrable Ψ (Q.prod volume) := by
    refine ⟨hΨ_meas.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun _ ↦ Real.sqrt_nonneg _),
      lintegral_prod _ hΨ_meas.ennreal_ofReal.aemeasurable]
    have h_le : ∀ θ : Θ, ∫⁻ x, ENNReal.ofReal (Ψ (θ, x)) ∂volume ≤ 1 := fun θ ↦ by
      rw [← ofReal_integral_eq_lintegral_ofReal
        (integrable_sqrt_mul_of_isLebesgueDensity (hf.isLebesgueDensity θ) hg)
        (ae_of_all _ fun _ ↦ Real.sqrt_nonneg _)]
      have h0 := sq_nonneg (densityHellingerDist (f θ) g)
      rw [sq_densityHellingerDist_eq_two_sub_two_integral_sqrt_mul (hf.isLebesgueDensity θ) hg]
        at h0
      exact (ENNReal.ofReal_le_ofReal (by linarith)).trans_eq ENNReal.ofReal_one
    exact ((lintegral_mono h_le).trans_eq (by rw [lintegral_one, measure_univ])).trans_lt
      ENNReal.one_lt_top
  have h_fub : ∫ θ, (∫ x, √(f θ x * g x)) ∂Q = ∫ x, (∫ θ, √(f θ x * g x) ∂Q) :=
    (integral_prod Ψ hΨ_int).symm.trans (integral_prod_symm Ψ hΨ_int)
  have h_aff_le : ∫ θ, (∫ x, √(f θ x * g x)) ∂Q ≤ ∫ x, √(mixtureDensity f Q x * g x) := by
    rw [h_fub]
    exact integral_mono_ae hΨ_int.integral_prod_right
      (integrable_sqrt_mul_of_isLebesgueDensity hmix hg) h_ae_sqrt
  have h_rhs_eq : ∫ θ, densityHellingerDist (f θ) g ^ 2 ∂Q =
      2 - 2 * ∫ θ, (∫ x, √(f θ x * g x)) ∂Q := by
    have hcongr : (fun θ ↦ densityHellingerDist (f θ) g ^ 2) =
        fun θ ↦ 2 - 2 * ∫ x, √(f θ x * g x) :=
      funext fun θ ↦
        sq_densityHellingerDist_eq_two_sub_two_integral_sqrt_mul (hf.isLebesgueDensity θ) hg
    rw [hcongr, integral_sub (integrable_const 2) (hΨ_int.integral_prod_left.const_mul 2),
      integral_const, probReal_univ, smul_eq_mul, one_mul, integral_const_mul]
  rw [sq_densityHellingerDist_eq_two_sub_two_integral_sqrt_mul hmix hg, h_rhs_eq]
  linarith

/-- Quantitative tail bound for the mixture squared Hellinger distance:
`d_h(∫ f_θ dQ, g)^2 ≤ ε^2 + 2 * Q.real {θ | ε ≤ d_h(f_θ, g)}`. -/
theorem IsDensityModel.sq_densityHellingerDist_mixtureDensity_le_add_tail
    {Θ : Type*} [MeasurableSpace Θ] {f : Θ → ℝ → ℝ} (hf : IsDensityModel f)
    (Q : Measure Θ) [IsProbabilityMeasure Q] {g : ℝ → ℝ} (hg : IsLebesgueDensity g)
    {ε : ℝ} (hε : 0 ≤ ε) :
    densityHellingerDist (mixtureDensity f Q) g ^ 2 ≤
      ε ^ 2 + 2 * Q.real {θ : Θ | ε ≤ densityHellingerDist (f θ) g} := by
  have h_meas_dh : Measurable (fun θ ↦ densityHellingerDist (f θ) g ^ 2) := by
    have hcongr : (fun θ ↦ densityHellingerDist (f θ) g ^ 2) =
        fun θ ↦ 2 - 2 * ∫ x, √(f θ x * g x) :=
      funext fun θ ↦
        sq_densityHellingerDist_eq_two_sub_two_integral_sqrt_mul (hf.isLebesgueDensity θ) hg
    rw [hcongr]
    exact (stronglyMeasurable_const.sub
      (((hf.measurable_uncurry.mul (hg.measurable.comp measurable_snd)).sqrt).stronglyMeasurable
        |>.integral_prod_right.const_mul 2)).measurable
  set S := {θ : Θ | ε ≤ densityHellingerDist (f θ) g}
  have hS : MeasurableSet S := by
    have h_eq : S = {θ : Θ | ε ^ 2 ≤ densityHellingerDist (f θ) g ^ 2} := by
      ext θ; simp only [S, Set.mem_ofPred_eq]
      exact ⟨fun h ↦ pow_le_pow_left₀ hε h 2, fun h ↦ by
        have h1 := Real.sqrt_le_sqrt h
        rwa [Real.sqrt_sq hε, Real.sqrt_sq (densityHellingerDist_nonneg _ _)] at h1⟩
    rw [h_eq]; exact measurableSet_le measurable_const h_meas_dh
  have hdh_le2 : ∀ θ, densityHellingerDist (f θ) g ^ 2 ≤ 2 := fun θ ↦
    (pow_le_pow_left₀ (densityHellingerDist_nonneg _ _)
      (densityHellingerDist_le_sqrt_two (hf.isLebesgueDensity θ) hg) 2).trans_eq
      (Real.sq_sqrt zero_le_two)
  have hint_dh : Integrable (fun θ ↦ densityHellingerDist (f θ) g ^ 2) Q :=
    Integrable.of_bound h_meas_dh.aestronglyMeasurable 2 (ae_of_all _ fun θ ↦ by
      rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hdh_le2 θ)
  have hint_ind : Integrable (S.indicator (1 : Θ → ℝ)) Q := (integrable_const (1 : ℝ)).indicator hS
  have hint_maj : Integrable (fun θ ↦ ε ^ 2 + 2 * S.indicator (1 : Θ → ℝ) θ) Q :=
    (integrable_const (ε ^ 2)).add (hint_ind.const_mul 2)
  calc densityHellingerDist (mixtureDensity f Q) g ^ 2
      ≤ ∫ θ, densityHellingerDist (f θ) g ^ 2 ∂Q :=
        hf.sq_densityHellingerDist_mixtureDensity_le Q hg
    _ ≤ ∫ θ, (ε ^ 2 + 2 * S.indicator (1 : Θ → ℝ) θ) ∂Q :=
        integral_mono hint_dh hint_maj fun θ ↦ by
          by_cases hθ : θ ∈ S
          · rw [Set.indicator_of_mem hθ, Pi.one_apply, mul_one]; linarith [hdh_le2 θ, sq_nonneg ε]
          · rw [Set.indicator_of_notMem hθ, mul_zero, add_zero]
            exact pow_le_pow_left₀ (densityHellingerDist_nonneg _ _) (not_le.mp hθ).le 2
    _ = ε ^ 2 + 2 * Q.real S := by
        rw [integral_add (integrable_const (ε ^ 2)) (hint_ind.const_mul 2),
          integral_const, probReal_univ, smul_eq_mul, one_mul, integral_const_mul,
          integral_indicator_one hS]

/-- Weak posterior consistency at `θ_star`: for every `ε > 0`, the posterior mass of
`{θ | ε < weakDist (densityMeasure (f θ)) (densityMeasure (f θ_star))}` tends to `0` almost surely
under `iidSampleMeasure f θ_star`. -/
def IsWeaklyConsistentAt {Θ : Type*} [MeasurableSpace Θ] (f : Θ → ℝ → ℝ) (π₀ : Measure Θ)
    (θ_star : Θ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᵐ ω ∂(iidSampleMeasure f θ_star),
    Tendsto (fun n ↦ (posteriorMeasure f π₀ n ω).real
      {θ : Θ | ε < weakDist (densityMeasure (f θ)) (densityMeasure (f θ_star))}) atTop (𝓝 0)

/-- Unfolding characterization of `IsWeaklyConsistentAt`. -/
@[simp, grind =]
theorem isWeaklyConsistentAt_iff {Θ : Type*} [MeasurableSpace Θ] {f : Θ → ℝ → ℝ} {π₀ : Measure Θ}
    {θ_star : Θ} :
    IsWeaklyConsistentAt f π₀ θ_star ↔
      ∀ ε : ℝ, 0 < ε → ∀ᵐ ω ∂(iidSampleMeasure f θ_star),
        Tendsto (fun n ↦ (posteriorMeasure f π₀ n ω).real
          {θ : Θ | ε < weakDist (densityMeasure (f θ)) (densityMeasure (f θ_star))})
          atTop (𝓝 0) := by rfl

/-- Parameter posterior consistency at `θ_star`: for every `ε > 0`, the posterior mass of
`{θ | ε ≤ dist θ θ_star}` tends to `0` almost surely under `iidSampleMeasure f θ_star`. -/
def IsPosteriorConsistentAt {Θ : Type*} [PseudoMetricSpace Θ] [MeasurableSpace Θ]
    (f : Θ → ℝ → ℝ) (π₀ : Measure Θ) (θ_star : Θ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᵐ ω ∂(iidSampleMeasure f θ_star),
    Tendsto (fun n ↦ (posteriorMeasure f π₀ n ω).real {θ : Θ | ε ≤ dist θ θ_star}) atTop (𝓝 0)

/-- Unfolding characterization of `IsPosteriorConsistentAt`. -/
@[simp, grind =]
theorem isPosteriorConsistentAt_iff {Θ : Type*} [PseudoMetricSpace Θ] [MeasurableSpace Θ]
    {f : Θ → ℝ → ℝ} {π₀ : Measure Θ} {θ_star : Θ} :
    IsPosteriorConsistentAt f π₀ θ_star ↔
      ∀ ε : ℝ, 0 < ε → ∀ᵐ ω ∂(iidSampleMeasure f θ_star),
        Tendsto (fun n ↦ (posteriorMeasure f π₀ n ω).real {θ : Θ | ε ≤ dist θ θ_star})
          atTop (𝓝 0) := by rfl

/-- Hellinger posterior consistency at `θ_star`: for every `ε > 0`, the posterior mass of
`{θ | ε ≤ densityHellingerDist (f θ) (f θ_star)}` tends to `0` almost surely under
`iidSampleMeasure f θ_star`. -/
def IsHellingerConsistentAt {Θ : Type*} [MeasurableSpace Θ] (f : Θ → ℝ → ℝ) (π₀ : Measure Θ)
    (θ_star : Θ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᵐ ω ∂(iidSampleMeasure f θ_star),
    Tendsto (fun n ↦ (posteriorMeasure f π₀ n ω).real
      {θ : Θ | ε ≤ densityHellingerDist (f θ) (f θ_star)}) atTop (𝓝 0)

/-- Unfolding characterization of `IsHellingerConsistentAt`. -/
@[simp, grind =]
theorem isHellingerConsistentAt_iff {Θ : Type*} [MeasurableSpace Θ] {f : Θ → ℝ → ℝ}
    {π₀ : Measure Θ} {θ_star : Θ} :
    IsHellingerConsistentAt f π₀ θ_star ↔
      ∀ ε : ℝ, 0 < ε → ∀ᵐ ω ∂(iidSampleMeasure f θ_star),
        Tendsto (fun n ↦ (posteriorMeasure f π₀ n ω).real
          {θ : Θ | ε ≤ densityHellingerDist (f θ) (f θ_star)}) atTop (𝓝 0) := by rfl

private lemma exists_dist_lt_imp_hellinger_lt_of_equiv {Θ : Type*} [PseudoMetricSpace Θ]
    {f : Θ → ℝ → ℝ} (hequiv : IsMetricHellingerEquiv f) (θ_star : Θ) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ θ : Θ, dist θ θ_star < δ → densityHellingerDist (f θ) (f θ_star) < ε := by
  by_contra hnot; push Not at hnot
  choose θs hdist hhell using fun k : ℕ ↦ hnot (1 / ((k : ℝ) + 1)) (by positivity)
  have hh := (hequiv θ_star θs).mp (squeeze_zero (fun _ ↦ dist_nonneg) (fun k ↦ (hdist k).le)
    tendsto_one_div_add_atTop_nhds_zero_nat)
  obtain ⟨N, hN⟩ := eventually_atTop.mp ((tendsto_order.mp hh).2 ε hε)
  linarith [hN N le_rfl, hhell N]

private lemma exists_hellinger_lt_imp_dist_lt_of_equiv {Θ : Type*} [PseudoMetricSpace Θ]
    {f : Θ → ℝ → ℝ} (hequiv : IsMetricHellingerEquiv f) (θ_star : Θ) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ θ : Θ, densityHellingerDist (f θ) (f θ_star) < δ → dist θ θ_star < ε := by
  by_contra hnot; push Not at hnot
  choose θs hhell hdist using fun k : ℕ ↦ hnot (1 / ((k : ℝ) + 1)) (by positivity)
  have hd := (hequiv θ_star θs).mpr (squeeze_zero (fun _ ↦ densityHellingerDist_nonneg _ _)
    (fun k ↦ (hhell k).le) tendsto_one_div_add_atTop_nhds_zero_nat)
  obtain ⟨N, hN⟩ := eventually_atTop.mp ((tendsto_order.mp hd).2 ε hε)
  linarith [hN N le_rfl, hdist N]

/-- Under `IsMetricHellingerEquiv f` and a proper prior `π₀`, parameter posterior consistency and
Hellinger posterior consistency at `θ_star` are equivalent. -/
theorem IsDensityModel.isPosteriorConsistentAt_iff_isHellingerConsistentAt
    {Θ : Type*} [PseudoMetricSpace Θ] [MeasurableSpace Θ] {f : Θ → ℝ → ℝ} (hf : IsDensityModel f)
    (π₀ : Measure Θ) [IsProbabilityMeasure π₀] (hequiv : IsMetricHellingerEquiv f) (θ_star : Θ) :
    IsPosteriorConsistentAt f π₀ θ_star ↔ IsHellingerConsistentAt f π₀ θ_star := by
  refine ⟨fun hpost ε hε ↦ ?_, fun hhell ε hε ↦ ?_⟩
  · obtain ⟨δ, hδ_pos, hδ⟩ := exists_dist_lt_imp_hellinger_lt_of_equiv hequiv θ_star hε
    filter_upwards [hpost δ hδ_pos] with ω hω
    refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun n ↦ ?_) hω
    let _ := hf.isProbabilityMeasure_posteriorMeasure π₀ n ω
    exact measureReal_mono fun θ hθ ↦ le_of_not_gt fun hlt ↦ (hδ θ hlt).not_ge hθ
  · obtain ⟨δ, hδ_pos, hδ⟩ := exists_hellinger_lt_imp_dist_lt_of_equiv hequiv θ_star hε
    filter_upwards [hhell δ hδ_pos] with ω hω
    refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun n ↦ ?_) hω
    let _ := hf.isProbabilityMeasure_posteriorMeasure π₀ n ω
    exact measureReal_mono fun θ hθ ↦ le_of_not_gt fun hlt ↦ (hδ θ hlt).not_ge hθ

/-! ### 5. Classical Walker (1969) regularity conditions W1–W3 -/

/-- Walker's (1969) support-invariance condition W1: the zero locus `{x : ℝ | f θ x = 0}` is
independent of the parameter `θ ∈ Θ`. -/
def IsWalkerW1 {Θ : Type*} (f : Θ → ℝ → ℝ) : Prop :=
  ∀ θ θ' : Θ, {x : ℝ | f θ x = 0} = {x : ℝ | f θ' x = 0}

/-- Unfolding characterization of `IsWalkerW1`. -/
@[simp, grind =]
theorem isWalkerW1_iff {Θ : Type*} {f : Θ → ℝ → ℝ} :
    IsWalkerW1 f ↔ ∀ θ θ' : Θ, {x : ℝ | f θ x = 0} = {x : ℝ | f θ' x = 0} := by rfl

/-- Walker's (1969) local log-likelihood continuity condition W2 on a subset `Θ ⊆ ℝ`. -/
def IsWalkerW2 (Θ : Set ℝ) (f : Θ → ℝ → ℝ) : Prop :=
  ∀ θ : Θ, ∃ H : ℝ → ℝ → ℝ,
    (∀ x : ℝ, ∃ δ₀ > 0, ∀ δ ∈ Set.Ioo 0 δ₀, ∀ θ' : Θ, |(θ : ℝ) - (θ' : ℝ)| < δ →
      0 < f θ x → 0 < f θ' x → |Real.log (f θ x) - Real.log (f θ' x)| < H δ x) ∧
    (∀ x : ℝ, Tendsto (fun δ ↦ H δ x) (𝓝[>] 0) (𝓝 0)) ∧
    ∀ θ_star : Θ, (∃ δ₁ > 0, ∀ δ ∈ Set.Ioo 0 δ₁, Integrable (fun x ↦ H δ x * f θ_star x) volume) ∧
      Tendsto (fun δ ↦ ∫ x, H δ x * f θ_star x) (𝓝[>] 0) (𝓝 0)

/-- Unfolding characterization of `IsWalkerW2`. -/
@[simp, grind =]
theorem isWalkerW2_iff {Θ : Set ℝ} {f : Θ → ℝ → ℝ} :
    IsWalkerW2 Θ f ↔ ∀ θ : Θ, ∃ H : ℝ → ℝ → ℝ,
      (∀ x : ℝ, ∃ δ₀ > 0, ∀ δ ∈ Set.Ioo 0 δ₀, ∀ θ' : Θ, |(θ : ℝ) - (θ' : ℝ)| < δ →
        0 < f θ x → 0 < f θ' x → |Real.log (f θ x) - Real.log (f θ' x)| < H δ x) ∧
      (∀ x : ℝ, Tendsto (fun δ ↦ H δ x) (𝓝[>] 0) (𝓝 0)) ∧
      ∀ θ_star : Θ,
        (∃ δ₁ > 0, ∀ δ ∈ Set.Ioo 0 δ₁, Integrable (fun x ↦ H δ x * f θ_star x) volume) ∧
        Tendsto (fun δ ↦ ∫ x, H δ x * f θ_star x) (𝓝[>] 0) (𝓝 0) := by rfl

/-- Walker's (1969) tail log-likelihood decay condition W3 on a subset `Θ ⊆ ℝ`. -/
def IsWalkerW3 (Θ : Set ℝ) (f : Θ → ℝ → ℝ) : Prop :=
  (¬ Bornology.IsBounded Θ) → ∀ θ_star : Θ, ∃ (M₀ : ℝ) (K : ℝ → ℝ → ℝ), 0 < M₀ ∧
    (∀ M ≥ M₀, Integrable (fun x ↦ K M x * f θ_star x) volume ∧ ∀ θ : Θ, M < |(θ : ℝ)| →
      ∀ x : ℝ, 0 < f θ_star x → 0 < f θ x → Real.log (f θ x) - Real.log (f θ_star x) < K M x) ∧
    ∃ L < 0, Tendsto (fun M ↦ ∫ x, K M x * f θ_star x) atTop (𝓝 L)

/-- Unfolding characterization of `IsWalkerW3`. -/
@[simp, grind =]
theorem isWalkerW3_iff {Θ : Set ℝ} {f : Θ → ℝ → ℝ} :
    IsWalkerW3 Θ f ↔ ((¬ Bornology.IsBounded Θ) → ∀ θ_star : Θ, ∃ (M₀ : ℝ) (K : ℝ → ℝ → ℝ),
      0 < M₀ ∧ (∀ M ≥ M₀, Integrable (fun x ↦ K M x * f θ_star x) volume ∧ ∀ θ : Θ, M < |(θ : ℝ)| →
        ∀ x : ℝ, 0 < f θ_star x → 0 < f θ x → Real.log (f θ x) - Real.log (f θ_star x) < K M x) ∧
      ∃ L < 0, Tendsto (fun M ↦ ∫ x, K M x * f θ_star x) atTop (𝓝 L)) := by rfl

end Papers.arxiv_2504_11360
