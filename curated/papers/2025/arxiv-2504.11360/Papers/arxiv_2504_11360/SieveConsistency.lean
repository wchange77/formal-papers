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

public import Papers.arxiv_2504_11360.CosineModel

import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.Lebesgue.Map
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
import Papers.arxiv_2504_11360.SequentialConsistency

/-!
# Hellinger Sieves, Square-Root Summability, and Consistency at Zero (Propositions 3 and 4)

This module formalizes Hellinger-ball root-marginal contraction, Walker's (2004) square-root prior
summability criterion, Ghosal–van der Vaart Hellinger sieve consistency, and Propositions 3 and 4 of
`arXiv:2504.11360` (Section 5.3, lines 690–710, and Supplementary Material, lines 1223–1284),
establishing Bayesian posterior consistency of `cosineDensity` at the sequentially unidentifiable
uniform parameter `θ_⋆ = ⟨0, le_rfl⟩` under superlinear logarithmic and logarithmic-polynomial
prior tails, under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2504_11360.cosinePriorWithDensity`: prior measure carrier on
  `CosineParam = [0, ∞)` induced by a Lebesgue density `dens : ℝ → ℝ`.
* `Papers.arxiv_2504_11360.integral_sqrt_setIntegral_likelihoodRatio_le`: Hellinger-ball
  root-marginal contraction bound `exp (-2 * δ^2 * n) * √(π₀.real B)`.
* `Papers.arxiv_2504_11360.isHellingerConsistentAt_of_sqrt_prior_summable`: Walker's (2004)
  square-root prior summability theorem for Hellinger consistency.
* `Papers.arxiv_2504_11360.isHellingerConsistentAt_of_hellinger_sieve`: Ghosal–van der Vaart
  Hellinger metric-entropy sieve theorem for Hellinger consistency.
* `Papers.arxiv_2504_11360.isPosteriorConsistentAt_cosineDensity_zero_of_superlinear_log_tail`:
  Proposition 3 (`pro:G-VdV_consistency`).
* `Papers.arxiv_2504_11360.isPosteriorConsistentAt_cosineDensity_zero_of_walker2004`:
  Proposition 4 (`pro:consistency_walker2004`).

## Source correspondence

* `arxiv.tex`:
  Section 5.3 (Propositions 3 and 4, lines 684–710) and Supplementary Material (proofs of
  Propositions 3 and 4, lines 1223–1284).

## Formalization Notes

None.
-/

public section

open Filter Function InformationTheory MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2504_11360

/-! ### 1. Prior density carrier on `CosineParam = [0, ∞)` -/

/-- Measure on `CosineParam = Set.Ici (0 : ℝ)` with density `θ ↦ ENNReal.ofReal (dens (θ : ℝ))`. -/
noncomputable def cosinePriorWithDensity (dens : ℝ → ℝ) : Measure CosineParam :=
  (Measure.comap Subtype.val (volume : Measure ℝ)).withDensity
    (fun θ : CosineParam ↦ ENNReal.ofReal (dens (θ : ℝ)))

/-- Definitional formula for `cosinePriorWithDensity`. -/
theorem cosinePriorWithDensity_def (dens : ℝ → ℝ) :
    cosinePriorWithDensity dens = (Measure.comap Subtype.val (volume : Measure ℝ)).withDensity
      (fun θ : CosineParam ↦ ENNReal.ofReal (dens (θ : ℝ))) := by rfl

/-- Evaluation of `cosinePriorWithDensity dens` on a measurable set `S ⊆ CosineParam`. -/
theorem cosinePriorWithDensity_apply (dens : ℝ → ℝ) {S : Set CosineParam} (hS : MeasurableSet S) :
    cosinePriorWithDensity dens S = ∫⁻ t in Subtype.val '' S, ENNReal.ofReal (dens t) ∂volume := by
  rw [cosinePriorWithDensity_def, withDensity_apply _ hS,
    setLIntegral_subtype measurableSet_Ici S (fun t ↦ ENNReal.ofReal (dens t))]

private lemma image_Icc {a b : ℝ} (ha : 0 ≤ a) :
    Subtype.val '' {θ : CosineParam | a ≤ (θ : ℝ) ∧ (θ : ℝ) ≤ b} = Set.Icc a b :=
  Set.ext fun _ ↦ ⟨fun ⟨_, hθ, hv⟩ ↦ hv ▸ hθ, fun ht ↦ ⟨⟨_, ha.trans ht.1⟩, ht, rfl⟩⟩

private lemma image_Ioi {M : ℝ} (hM : 0 ≤ M) :
    Subtype.val '' {θ : CosineParam | M < (θ : ℝ)} = Set.Ioi M :=
  Set.ext fun _ ↦ ⟨fun ⟨_, hθ, hv⟩ ↦ hv ▸ hθ, fun ht ↦ ⟨⟨_, hM.trans ht.le⟩, ht, rfl⟩⟩

private lemma image_Ici {M : ℝ} (hM : 0 ≤ M) :
    Subtype.val '' {θ : CosineParam | M ≤ (θ : ℝ)} = Set.Ici M :=
  Set.ext fun _ ↦ ⟨fun ⟨_, hθ, hv⟩ ↦ hv ▸ hθ, fun ht ↦ ⟨⟨_, hM.trans ht⟩, ht, rfl⟩⟩

private lemma measurableSet_Icc_cosineParam (a b : ℝ) :
    MeasurableSet {θ : CosineParam | a ≤ (θ : ℝ) ∧ (θ : ℝ) ≤ b} :=
  (measurableSet_le measurable_const measurable_subtype_coe).inter
    (measurableSet_le measurable_subtype_coe measurable_const)

/-- Evaluation of `cosinePriorWithDensity dens` on bounded closed intervals `[a, b] ⊆ [0, ∞)`. -/
theorem cosinePriorWithDensity_Icc (dens : ℝ → ℝ) {a b : ℝ} (ha : 0 ≤ a) :
    cosinePriorWithDensity dens {θ : CosineParam | a ≤ (θ : ℝ) ∧ (θ : ℝ) ≤ b} =
      ∫⁻ t in Set.Icc a b, ENNReal.ofReal (dens t) ∂volume := by
  rw [cosinePriorWithDensity_apply dens (measurableSet_Icc_cosineParam a b), image_Icc ha]

/-- Evaluation of `cosinePriorWithDensity dens` on open upper tails `(M, ∞)` for `0 ≤ M`. -/
theorem cosinePriorWithDensity_Ioi (dens : ℝ → ℝ) {M : ℝ} (hM : 0 ≤ M) :
    cosinePriorWithDensity dens {θ : CosineParam | M < (θ : ℝ)} =
      ∫⁻ t in Set.Ioi M, ENNReal.ofReal (dens t) ∂volume := by
  rw [cosinePriorWithDensity_apply dens (measurableSet_lt measurable_const measurable_subtype_coe),
    image_Ioi hM]

/-- Evaluation of `cosinePriorWithDensity dens` on closed upper tails `[M, ∞)` for `0 ≤ M`. -/
theorem cosinePriorWithDensity_Ici (dens : ℝ → ℝ) {M : ℝ} (hM : 0 ≤ M) :
    cosinePriorWithDensity dens {θ : CosineParam | M ≤ (θ : ℝ)} =
      ∫⁻ t in Set.Ici M, ENNReal.ofReal (dens t) ∂volume := by
  rw [cosinePriorWithDensity_apply dens (measurableSet_le measurable_const measurable_subtype_coe),
    image_Ici hM]

private lemma cosinePrior_real_eq {dens : ℝ → ℝ} (hnn : ∀ t ≥ 0, 0 ≤ dens t)
    (hint : IntegrableOn dens (Set.Ici 0) volume) {S : Set CosineParam} {T : Set ℝ}
    (hSm : MeasurableSet S) (hTm : MeasurableSet T) (himg : Subtype.val '' S = T)
    (hsub : T ⊆ Set.Ici 0) : (cosinePriorWithDensity dens).real S = ∫ t in T, dens t := by
  rw [measureReal_def, cosinePriorWithDensity_apply dens hSm, himg,
    ← ofReal_integral_eq_lintegral_ofReal (hint.mono_set hsub) ((ae_restrict_mem hTm).mono
      fun t ht ↦ hnn t (hsub ht)),
    ENNReal.toReal_ofReal (setIntegral_nonneg hTm fun t ht ↦ hnn t (hsub ht))]

/-- Real measure evaluation of `cosinePriorWithDensity dens` on `[a, b] ⊆ [0, ∞)`. -/
theorem cosinePriorWithDensity_real_Icc {dens : ℝ → ℝ} (hnn : ∀ t ≥ 0, 0 ≤ dens t)
    (hint : IntegrableOn dens (Set.Ici 0) volume) {a b : ℝ} (ha : 0 ≤ a) :
    (cosinePriorWithDensity dens).real {θ : CosineParam | a ≤ (θ : ℝ) ∧ (θ : ℝ) ≤ b} =
      ∫ t in Set.Icc a b, dens t :=
  cosinePrior_real_eq hnn hint (measurableSet_Icc_cosineParam a b) measurableSet_Icc
    (image_Icc ha) fun _ ht ↦ ha.trans ht.1

/-- Real measure evaluation of `cosinePriorWithDensity dens` on `(M, ∞)` for `0 ≤ M`. -/
theorem cosinePriorWithDensity_real_Ioi {dens : ℝ → ℝ} (hnn : ∀ t ≥ 0, 0 ≤ dens t)
    (hint : IntegrableOn dens (Set.Ici 0) volume) {M : ℝ} (hM : 0 ≤ M) :
    (cosinePriorWithDensity dens).real {θ : CosineParam | M < (θ : ℝ)} =
      ∫ t in Set.Ioi M, dens t :=
  cosinePrior_real_eq hnn hint (measurableSet_lt measurable_const measurable_subtype_coe)
    measurableSet_Ioi (image_Ioi hM) fun _ ht ↦ hM.trans (mem_Ioi.mp ht).le

/-- Real measure evaluation of `cosinePriorWithDensity dens` on `[M, ∞)` for `0 ≤ M`. -/
theorem cosinePriorWithDensity_real_Ici {dens : ℝ → ℝ} (hnn : ∀ t ≥ 0, 0 ≤ dens t)
    (hint : IntegrableOn dens (Set.Ici 0) volume) {M : ℝ} (hM : 0 ≤ M) :
    (cosinePriorWithDensity dens).real {θ : CosineParam | M ≤ (θ : ℝ)} =
      ∫ t in Set.Ici M, dens t :=
  cosinePrior_real_eq hnn hint (measurableSet_le measurable_const measurable_subtype_coe)
    measurableSet_Ici (image_Ici hM) (Set.Ici_subset_Ici.mpr hM)

/-- If `dens ≥ 0` on `[0, ∞)` integrates to `1`, `cosinePriorWithDensity dens` is a probability
measure. -/
theorem isProbabilityMeasure_cosinePriorWithDensity {dens : ℝ → ℝ}
    (hnn : ∀ t ≥ 0, 0 ≤ dens t) (hone : ∫ t in Set.Ici (0 : ℝ), dens t = 1) :
    IsProbabilityMeasure (cosinePriorWithDensity dens) := by
  have hint : IntegrableOn dens (Set.Ici 0) volume := by
    by_contra hnot; have h0 := integral_undef hnot; linarith
  refine ⟨?_⟩; rw [cosinePriorWithDensity_apply dens MeasurableSet.univ, Subtype.coe_image_univ,
    ← ofReal_integral_eq_lintegral_ofReal hint ((ae_restrict_mem measurableSet_Ici).mono
      fun t ht ↦ hnn t ht), hone, ENNReal.ofReal_one]

private lemma cosinePrior_Icc_pos {dens : ℝ → ℝ} {a b c : ℝ} (ha : 0 ≤ a) (hab : a < b)
    (hc : 0 < c) (hd : ∀ t ∈ Set.Icc a b, c ≤ dens t) :
    0 < cosinePriorWithDensity dens {θ : CosineParam | a ≤ (θ : ℝ) ∧ (θ : ℝ) ≤ b} := by
  rw [cosinePriorWithDensity_Icc dens ha]
  have hlow : ENNReal.ofReal c * ENNReal.ofReal (b - a) ≤
      ∫⁻ t in Set.Icc a b, ENNReal.ofReal (dens t) ∂volume :=
    (by rw [setLIntegral_const, Real.volume_Icc] : ENNReal.ofReal c * ENNReal.ofReal (b - a) =
      ∫⁻ _ in Set.Icc a b, ENNReal.ofReal c ∂volume).trans_le
      (setLIntegral_mono' measurableSet_Icc fun t ht ↦ ENNReal.ofReal_le_ofReal (hd t ht))
  exact (ENNReal.mul_pos (ENNReal.ofReal_pos.mpr hc).ne'
    (ENNReal.ofReal_pos.mpr (sub_pos.mpr hab)).ne').trans_le hlow

/-- If `dens` is continuous and strictly positive on `[0, ∞)`, `cosinePriorWithDensity dens` is
open-positive. -/
theorem isOpenPosMeasure_cosinePriorWithDensity {dens : ℝ → ℝ}
    (hcont : ContinuousOn dens (Set.Ici 0)) (hpos : ∀ t ≥ 0, 0 < dens t) :
    Measure.IsOpenPosMeasure (cosinePriorWithDensity dens) := by
  refine ⟨fun U hU ⟨θ₀, hθ₀⟩ ↦ ?_⟩; obtain ⟨r, hr_pos, hball⟩ := Metric.isOpen_iff.mp hU θ₀ hθ₀
  have hsub : Set.Icc (θ₀ : ℝ) ((θ₀ : ℝ) + r / 2) ⊆ Set.Ici 0 := fun _ ht ↦ θ₀.2.trans ht.1
  obtain ⟨t_min, ht_mem, ht_min⟩ :=
    isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr (by linarith)) (hcont.mono hsub)
  exact ((cosinePrior_Icc_pos θ₀.2 (by linarith) (hpos t_min (hsub ht_mem)) fun _ ht ↦ ht_min ht
    ).trans_le (measure_mono fun θ hθ ↦ hball (by
      rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq, abs_lt]
      exact ⟨by linarith [hθ.1], by linarith [hθ.2]⟩))).ne'

/-- Any open-positive measure on `CosineParam` contains `⟨0, le_rfl⟩` in its KL support. -/
theorem isInKLS_cosineDensity_zero_of_isOpenPosMeasure (π₀ : Measure CosineParam)
    [Measure.IsOpenPosMeasure π₀] : IsInKLS cosineDensity π₀ ⟨0, le_rfl⟩ :=
  isInKLS_cosineDensity_of_forall_nhds_pos fun _ hA ↦ π₀.measure_pos_of_mem_nhds hA

/-- If `dens ≥ c > 0` on `[0, δ)` for some `δ > 0`, `⟨0, le_rfl⟩` lies in the KL support of
`cosinePriorWithDensity dens`. -/
theorem isInKLS_cosineDensity_zero_cosinePriorWithDensity {dens : ℝ → ℝ}
    (hlow : ∃ δ > 0, ∃ c > 0, ∀ t ∈ Set.Ico (0 : ℝ) δ, c ≤ dens t) :
    IsInKLS cosineDensity (cosinePriorWithDensity dens) ⟨0, le_rfl⟩ := by
  obtain ⟨δ, hδ, c, hc, hdens⟩ := hlow
  refine isInKLS_cosineDensity_of_forall_nhds_pos fun A hA ↦ ?_
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hA
  exact (cosinePrior_Icc_pos le_rfl (lt_min (half_pos hδ) (half_pos hr)) hc fun t ht ↦
    hdens t ⟨ht.1, ht.2.trans_lt ((min_le_left _ _).trans_lt (half_lt_self hδ))⟩).trans_le
    (measure_mono fun θ hθ ↦ hball (by
      rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq, sub_zero, abs_of_nonneg θ.2]
      exact hθ.2.trans_lt ((min_le_right _ _).trans_lt (half_lt_self hr))))

/-! ### 2. Hellinger-ball contraction, Walker square-root summability, and Hellinger sieves -/

/-- Extended nonnegative Lebesgue integral of the `n`-sample likelihood ratio over `B ⊆ Θ`. -/
noncomputable def likelihoodRatioSetLIntegral {Θ : Type*} [MeasurableSpace Θ]
    (f : Θ → ℝ → ℝ) (π₀ : Measure Θ) (θ_star : Θ) (B : Set Θ) (n : ℕ) (ω : ℕ → ℝ) : ℝ≥0∞ :=
  ∫⁻ θ in B, ENNReal.ofReal (sampleLikelihood f n ω θ / sampleLikelihood f n ω θ_star) ∂π₀

/-- Definitional formula for `likelihoodRatioSetLIntegral`. -/
theorem likelihoodRatioSetLIntegral_def {Θ : Type*} [MeasurableSpace Θ]
    (f : Θ → ℝ → ℝ) (π₀ : Measure Θ) (θ_star : Θ) (B : Set Θ) (n : ℕ) (ω : ℕ → ℝ) :
    likelihoodRatioSetLIntegral f π₀ θ_star B n ω =
      ∫⁻ θ in B, ENNReal.ofReal (sampleLikelihood f n ω θ / sampleLikelihood f n ω θ_star) ∂π₀ :=
  by rfl

private lemma measurable_prod_ratio {Θ : Type*} [MeasurableSpace Θ] {ι : Type*}
    {f : Θ → ℝ → ℝ} (hf : IsDensityModel f) (θ_star : Θ) (s : Finset ι) :
    Measurable (fun p : (ι → ℝ) × Θ ↦ ∏ i ∈ s, (f p.2 (p.1 i) / f θ_star (p.1 i))) :=
  Finset.measurable_prod s fun i _ ↦ (hf.measurable_uncurry.comp
    (measurable_snd.prodMk ((measurable_pi_apply i).comp measurable_fst))).div
    ((hf.measurable_apply θ_star).comp ((measurable_pi_apply i).comp measurable_fst))

private lemma measurable_likelihoodRatioSetLIntegral {Θ : Type*} [MeasurableSpace Θ]
    {f : Θ → ℝ → ℝ} (hf : IsDensityModel f) (π₀ : Measure Θ) [SFinite π₀] (θ_star : Θ)
    (B : Set Θ) (n : ℕ) : Measurable (likelihoodRatioSetLIntegral f π₀ θ_star B n) := by
  have hm : Measurable (fun p : (ℕ → ℝ) × Θ ↦
      sampleLikelihood f n p.1 p.2 / sampleLikelihood f n p.1 θ_star) := by
    simp_rw [sampleLikelihood_apply, ← Finset.prod_div_distrib]
    exact measurable_prod_ratio hf θ_star (Finset.range n)
  exact hm.ennreal_ofReal.lintegral_prod_right'

/-- Whenever the marginal likelihood `posteriorMarginalENNReal f π₀ n ω` is finite, the real
sample likelihood `sampleLikelihood f n ω` is Bochner integrable under `π₀`. -/
theorem integrable_sampleLikelihood_of_marginal_lt_top {Θ : Type*} [MeasurableSpace Θ]
    {f : Θ → ℝ → ℝ} (hf : IsDensityModel f) (π₀ : Measure Θ) (n : ℕ) (ω : ℕ → ℝ)
    (hZ : posteriorMarginalENNReal f π₀ n ω < ⊤) : Integrable (sampleLikelihood f n ω) π₀ :=
  ⟨(hf.measurable_sampleLikelihood n ω).aestronglyMeasurable, by
    rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun θ ↦ by
      rw [sampleLikelihood_apply]
      exact Finset.prod_nonneg fun i _ ↦ (hf.isLebesgueDensity θ).nonneg (ω i))]
    simp_rw [← hf.sampleLikelihoodENNReal_eq_ofReal]; rwa [← posteriorMarginalENNReal_def]⟩

private lemma integrable_densityMeasure_of_le {g p h : ℝ → ℝ} (hp : IsLebesgueDensity p)
    (hg_meas : Measurable g) (hg_nn : ∀ x, 0 ≤ g x) (hh_int : Integrable h volume)
    (hbound : ∀ x, g x * p x ≤ h x) : Integrable g (densityMeasure p) := by
  rw [densityMeasure_def, integrable_withDensity_iff hp.measurable.ennreal_ofReal
    (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  refine hh_int.mono' (hg_meas.mul
    hp.measurable.ennreal_ofReal.ennreal_toReal).aestronglyMeasurable
    (ae_of_all _ fun x ↦ ?_)
  rw [ENNReal.toReal_ofReal (hp.nonneg x),
    Real.norm_of_nonneg (mul_nonneg (hg_nn x) (hp.nonneg x))]; exact hbound x

private lemma lintegral_map_finRestrict {Θ : Type*} {f : Θ → ℝ → ℝ} {θ_star : Θ}
    (hg₀ : IsLebesgueDensity (f θ_star)) (n : ℕ) {φ : (Fin n → ℝ) → ℝ≥0∞} (hφ : Measurable φ) :
    ∫⁻ ω : ℕ → ℝ, φ (fun i : Fin n ↦ ω (i : ℕ)) ∂(iidSampleMeasure f θ_star) =
      ∫⁻ y : Fin n → ℝ, φ y ∂(Measure.pi fun _ : Fin n ↦ densityMeasure (f θ_star)) := by
  let G : Measure ℝ := densityMeasure (f θ_star)
  let _ : IsProbabilityMeasure G := hg₀.isProbabilityMeasure_densityMeasure
  let _ : ∀ _ : ℕ, IsProbabilityMeasure G := fun _ ↦ inferInstance
  let _ : ∀ _ : Fin n, SigmaFinite G := fun _ ↦ inferInstance
  have hm_proj : Measurable (fun (ω : ℕ → ℝ) (i : Fin n) ↦ ω (i : ℕ)) :=
    measurable_pi_iff.mpr fun i ↦ measurable_pi_apply (i : ℕ)
  have hmap : (iidSampleMeasure f θ_star).map (fun (ω : ℕ → ℝ) (i : Fin n) ↦ ω (i : ℕ)) =
      Measure.pi (fun _ : Fin n ↦ G) := by
    symm; refine Measure.pi_eq fun s hs ↦ ?_
    rw [Measure.map_apply hm_proj (MeasurableSet.univ_pi hs)]
    let t : ℕ → Set ℝ := fun j ↦ if h : j < n then s ⟨j, h⟩ else Set.univ
    have hpre : (fun (ω : ℕ → ℝ) (i : Fin n) ↦ ω (i : ℕ)) ⁻¹' Set.univ.pi s =
        Set.pi (Finset.range n) t := by
      ext ω; simp only [Set.mem_preimage, Set.mem_pi, t]; exact ⟨fun h j hj ↦ by
          have hjn := Finset.mem_range.mp hj; rw [dite_eq_left hjn]; exact h ⟨j, hjn⟩ trivial,
        fun h ⟨j, hj⟩ _ ↦ by
          have h1 := h j (Finset.mem_range.mpr hj); rwa [dite_eq_left hj] at h1⟩
    rw [hpre, iidSampleMeasure_def, Measure.infinitePi_pi]
    · rw [← Fin.prod_univ_eq_prod_range (fun j ↦ G (t j))]
      exact Finset.prod_congr rfl fun i _ ↦ by dsimp only [t]; rw [dite_eq_left i.isLt]
    · intro j hj; have hjn := Finset.mem_range.mp hj
      dsimp only [t]; rw [dite_eq_left hjn]; exact hs ⟨j, hjn⟩
  rw [← hmap, lintegral_map hφ hm_proj]

/-- Under `iidSampleMeasure f θ_star`, the extended nonnegative expectation of an `n`-fold product
`∏ i < n, g (ω i)` of a nonnegative integrable observable `g` equals `(∫ x, g x)^n`. -/
theorem lintegral_ofReal_prod_range_eq_pow {Θ : Type*} {f : Θ → ℝ → ℝ} {θ_star : Θ}
    (hg₀ : IsLebesgueDensity (f θ_star)) (n : ℕ) {g : ℝ → ℝ} (hg_meas : Measurable g)
    (hg_nn : ∀ x, 0 ≤ g x) (hg_int : Integrable g (densityMeasure (f θ_star))) :
    ∫⁻ ω : ℕ → ℝ, ENNReal.ofReal (∏ i ∈ Finset.range n, g (ω i)) ∂(iidSampleMeasure f θ_star) =
      ENNReal.ofReal ((∫ x, g x ∂(densityMeasure (f θ_star))) ^ n) := by
  let G : Measure ℝ := densityMeasure (f θ_star)
  let _ : IsProbabilityMeasure G := hg₀.isProbabilityMeasure_densityMeasure
  let _ : ∀ _ : Fin n, IsProbabilityMeasure G := fun _ ↦ inferInstance
  let Pfin : (Fin n → ℝ) → ℝ := fun y ↦ ∏ i : Fin n, g (y i); have hP_meas : Measurable Pfin :=
    Finset.measurable_prod Finset.univ fun i _ ↦ hg_meas.comp (measurable_pi_apply i)
  simp_rw [show ∀ ω : ℕ → ℝ,
      ENNReal.ofReal (∏ i ∈ Finset.range n, g (ω i)) = ENNReal.ofReal (Pfin (fun i ↦ ω (i : ℕ)))
    from fun ω ↦ by dsimp only [Pfin]; rw [Finset.prod_range (fun j ↦ g (ω j))]]
  rw [lintegral_map_finRestrict hg₀ n hP_meas.ennreal_ofReal,
    ← ofReal_integral_eq_lintegral_ofReal (Integrable.fintype_prod fun _ ↦ hg_int)
      (ae_of_all _ fun _ ↦ Finset.prod_nonneg fun _ _ ↦ hg_nn _),
    show ∫ y : Fin n → ℝ, Pfin y ∂(Measure.pi fun _ : Fin n ↦ G) = (∫ x, g x ∂G) ^ n by
      dsimp only [Pfin]; rw [integral_fintype_prod_eq_pow, Fintype.card_fin]]

private lemma sqrt_div_mul_self_eq {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    √(a / b) * b = √(a * b) := by
  rcases eq_or_lt_of_le hb with rfl | hb_pos
  · simp
  · calc √(a / b) * b = √(a / b) * √(b ^ 2) := by rw [Real.sqrt_sq hb_pos.le]
      _ = √(a / b * b ^ 2) := (Real.sqrt_mul (div_nonneg ha hb_pos.le) _).symm
      _ = √(a * b) := by congr 1; field_simp [hb_pos.ne']

private lemma integral_sqrt_div_densityMeasure {p q : ℝ → ℝ}
    (hp : IsLebesgueDensity p) (hq : IsLebesgueDensity q) :
    Integrable (fun x ↦ √(p x / q x)) (densityMeasure q) ∧
    ∫ x, √(p x / q x) ∂(densityMeasure q) = ∫ x, √(p x * q x) := by
  refine ⟨integrable_densityMeasure_of_le hq (hp.measurable.div hq.measurable).sqrt
      (fun _ ↦ Real.sqrt_nonneg _) ((hp.integrable.add hq.integrable).div_const 2) fun x ↦ by
        rw [sqrt_div_mul_self_eq (hp.nonneg x) (hq.nonneg x)]
        have hsq0 : 0 ≤ (√(p x) - √(q x)) ^ 2 := sq_nonneg _
        rw [sub_sq, Real.sq_sqrt (hp.nonneg x), Real.sq_sqrt (hq.nonneg x), mul_assoc,
          ← Real.sqrt_mul (hp.nonneg x)] at hsq0; dsimp only [Pi.add_apply, Pi.div_apply]; linarith,
    ?_⟩
  rw [hq.integral_densityMeasure]
  exact integral_congr_ae (ae_of_all _ fun x ↦ sqrt_div_mul_self_eq (hp.nonneg x) (hq.nonneg x))

private lemma lintegral_sqrt_fin_likelihoodRatio_le {Θ : Type*} [MeasurableSpace Θ]
    {f : Θ → ℝ → ℝ} (hf : IsDensityModel f) {π₀ : Measure Θ} [IsFiniteMeasure π₀]
    {θ_star θ_c : Θ} {δ : ℝ} (hδ : 0 < δ)
    (hsep : 3 * δ ≤ densityHellingerDist (f θ_c) (f θ_star)) {B : Set Θ} (hBm : MeasurableSet B)
    (hB_ball : B ⊆ {θ : Θ | densityHellingerDist (f θ) (f θ_c) ≤ δ}) (n : ℕ) :
    ∫⁻ y : Fin n → ℝ,
      (∫⁻ θ in B, ENNReal.ofReal (∏ i : Fin n, (f θ (y i) / f θ_star (y i))) ∂π₀) ^
        (1 / 2 : ℝ) ∂(Measure.pi fun _ : Fin n ↦ densityMeasure (f θ_star)) ≤
    ENNReal.ofReal (Real.exp (-2 * δ ^ 2 * (n : ℝ))) * (π₀ B) ^ (1 / 2 : ℝ) := by
  have hg₀ := hf.isLebesgueDensity θ_star; have hgc := hf.isLebesgueDensity θ_c
  let G : Measure ℝ := densityMeasure (f θ_star)
  let _ : IsProbabilityMeasure G := hg₀.isProbabilityMeasure_densityMeasure
  have hG_pos : ∀ᵐ x ∂G, 0 < f θ_star x := by
    have hS : MeasurableSet {x : ℝ | f θ_star x ≤ 0} :=
      measurableSet_le hg₀.measurable measurable_const
    rw [ae_iff, show {x : ℝ | ¬0 < f θ_star x} = {x : ℝ | f θ_star x ≤ 0} by ext; simp,
      densityMeasure_apply _ hS, lintegral_eq_zero_iff hg₀.measurable.ennreal_ofReal]
    filter_upwards [ae_restrict_mem hS] with x hx using ENNReal.ofReal_eq_zero.mpr hx
  induction n with
  | zero => let _ : IsProbabilityMeasure (Measure.pi fun _ : Fin 0 ↦ G) := inferInstance; simp
  | succ n ih =>
    let μn : Measure (Fin n → ℝ) := Measure.pi (fun _ : Fin n ↦ G)
    let _ : SigmaFinite G := inferInstance; let _ : IsProbabilityMeasure μn := inferInstance
    let R : (Fin n → ℝ) → Θ → ℝ := fun y θ ↦ ∏ i : Fin n, (f θ (y i) / f θ_star (y i))
    have hR_nn : ∀ y θ, 0 ≤ R y θ := fun y θ ↦
      Finset.prod_nonneg fun i _ ↦ div_nonneg ((hf.isLebesgueDensity θ).nonneg _) (hg₀.nonneg _)
    have hR_meas : Measurable (Function.uncurry R) := measurable_prod_ratio hf θ_star Finset.univ
    let Zn : (Fin n → ℝ) → ℝ≥0∞ := fun y ↦ ∫⁻ θ in B, ENNReal.ofReal (R y θ) ∂π₀
    have hZn_meas : Measurable Zn := hR_meas.ennreal_ofReal.lintegral_prod_right'
    let Zsucc : (Fin (n + 1) → ℝ) → ℝ≥0∞ := fun w ↦
      ∫⁻ θ in B, ENNReal.ofReal (∏ i : Fin (n + 1), (f θ (w i) / f θ_star (w i))) ∂π₀
    have hZsucc_meas : Measurable Zsucc :=
      (measurable_prod_ratio hf θ_star Finset.univ).ennreal_ofReal.lintegral_prod_right'
    set e : ℝ × (Fin n → ℝ) ≃ᵐ (Fin (n + 1) → ℝ) :=
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) 0).symm
    have hmp : MeasurePreserving e (G.prod μn) (Measure.pi fun _ : Fin (n + 1) ↦ G) :=
      (measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ G) 0).symm
    have he_prod : ∀ (x : ℝ) (y : Fin n → ℝ) (θ : Θ),
        (∏ i : Fin (n + 1), (f θ (e (x, y) i) / f θ_star (e (x, y) i))) =
          (f θ x / f θ_star x) * R y θ := fun x y θ ↦ by
      rw [Fin.prod_univ_succ]; simp [e, R, MeasurableEquiv.piFinSuccAbove_symm_apply]
    have hae_Zn_lt_top : ∀ᵐ y ∂μn, Zn y < ⊤ := by
      have hlt : ∫⁻ y, (Zn y) ^ (1 / 2 : ℝ) ∂μn < ⊤ := ih.trans_lt (ENNReal.mul_lt_top
        ENNReal.ofReal_lt_top (ENNReal.rpow_lt_top_of_nonneg (by positivity)
          (measure_lt_top π₀ B).ne))
      filter_upwards [ae_lt_top (hZn_meas.pow_const (1 / 2 : ℝ)) hlt.ne] with y hy
      by_contra htop
      rw [eq_top_iff.mpr (not_lt.mp htop), ENNReal.top_rpow_of_pos (by positivity)] at hy
      exact lt_irrefl ⊤ hy
    have h_cond_bound : ∀ᵐ y ∂μn, ∫⁻ x, (Zsucc (e (x, y))) ^ (1 / 2 : ℝ) ∂G ≤
        ENNReal.ofReal (Real.exp (-2 * δ ^ 2)) * (Zn y) ^ (1 / 2 : ℝ) := by
      filter_upwards [hae_Zn_lt_top] with y hy_top
      have hRy_meas : Measurable (R y) := hR_meas.comp (measurable_const.prodMk measurable_id)
      rcases eq_or_lt_of_le (zero_le : 0 ≤ Zn y) with hy0 | hy_pos
      · have hae_zero : (fun θ ↦ ENNReal.ofReal (R y θ)) =ᵐ[π₀.restrict B] 0 :=
          (lintegral_eq_zero_iff hRy_meas.ennreal_ofReal).mp hy0.symm
        have hZsucc_zero : ∀ x : ℝ, Zsucc (e (x, y)) = 0 := fun x ↦ by
          dsimp only [Zsucc]
          refine (lintegral_eq_zero_iff ((measurable_prod_ratio hf θ_star Finset.univ).comp
            (measurable_const.prodMk measurable_id)).ennreal_ofReal).mpr
            (hae_zero.mono fun θ hθ ↦ ?_)
          dsimp only [Pi.zero_apply, Function.comp_apply, id_eq] at hθ ⊢
          rw [he_prod, ENNReal.ofReal_mul (div_nonneg ((hf.isLebesgueDensity θ).nonneg x)
            (hg₀.nonneg x)), hθ, mul_zero]
        simp [hZsucc_zero]
      · set z : ℝ := (Zn y).toReal
        have hz_pos : 0 < z := ENNReal.toReal_pos hy_pos.ne' hy_top.ne
        have hz_ofR : ENNReal.ofReal z = Zn y := ENNReal.ofReal_toReal hy_top.ne
        let Q : Measure Θ := (π₀.restrict B).withDensity (fun θ ↦ ENNReal.ofReal (R y θ / z))
        let _ : IsProbabilityMeasure Q := ⟨by
          rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
          simp_rw [div_eq_mul_inv, ENNReal.ofReal_mul (hR_nn y _), ENNReal.ofReal_inv_of_pos hz_pos]
          rw [lintegral_mul_const _ hRy_meas.ennreal_ofReal, hz_ofR,
            ENNReal.mul_inv_cancel hy_pos.ne' hy_top.ne]⟩
        have hQ_Bc : Q Bᶜ = 0 := by
          rw [withDensity_apply _ hBm.compl, Measure.restrict_restrict hBm.compl,
            Set.compl_inter_self, Measure.restrict_empty, lintegral_zero_measure]
        have hmix := hf.isLebesgueDensity_mixtureDensity Q
        have hdh_mix_c : densityHellingerDist (mixtureDensity f Q) (f θ_c) ≤ δ := by
          have hint_dh : Integrable (fun θ ↦ densityHellingerDist (f θ) (f θ_c) ^ 2) Q :=
            Integrable.of_bound
              ((hf.measurable_densityHellingerDist_left hgc).pow_const 2).aestronglyMeasurable 2
              (ae_of_all _ fun θ ↦ by
                rw [Real.norm_of_nonneg (sq_nonneg _)]
                exact (pow_le_pow_left₀ (densityHellingerDist_nonneg _ _)
                  (densityHellingerDist_le_sqrt_two (hf.isLebesgueDensity θ) hgc) 2).trans_eq
                  (Real.sq_sqrt zero_le_two))
          have h1 := Real.sqrt_le_sqrt ((hf.sq_densityHellingerDist_mixtureDensity_le Q hgc).trans
            ((integral_mono_ae hint_dh (integrable_const (δ ^ 2))
              ((ae_iff.mpr hQ_Bc).mono fun θ hθ ↦ pow_le_pow_left₀
                (densityHellingerDist_nonneg _ _) (hB_ball hθ) 2)).trans_eq
              (by rw [integral_const, probReal_univ, smul_eq_mul, one_mul])))
          rwa [Real.sqrt_sq (densityHellingerDist_nonneg _ _), Real.sqrt_sq hδ.le] at h1
        have h_aff : ∫ x, √(mixtureDensity f Q x * f θ_star x) ≤ Real.exp (-2 * δ ^ 2) := by
          have htri := densityHellingerDist_triangle hgc hmix hg₀
          rw [densityHellingerDist_comm (f θ_c) (mixtureDensity f Q)] at htri
          have hsq := pow_le_pow_left₀ (by positivity : 0 ≤ 2 * δ) (by linarith) 2
          rw [sq_densityHellingerDist_eq_two_sub_two_integral_sqrt_mul hmix hg₀] at hsq
          linarith [Real.add_one_le_exp (-2 * δ ^ 2)]
        have h_swap_meas : Measurable (fun p : ℝ × Θ ↦ ENNReal.ofReal (f p.2 p.1)) :=
          (hf.measurable_uncurry.comp measurable_swap).ennreal_ofReal
        have hG_mix_lt_top : ∀ᵐ x ∂G, ∫⁻ θ, ENNReal.ofReal (f θ x) ∂Q < ⊤ := by
          refine (densityMeasure_absolutelyContinuous (f θ_star)).ae_le
            (ae_lt_top h_swap_meas.lintegral_prod_right' ?_)
          rw [lintegral_lintegral_swap h_swap_meas.aemeasurable]
          simp_rw [fun θ ↦ (ofReal_integral_eq_lintegral_ofReal (hf.isLebesgueDensity θ).integrable
            (ae_of_all _ (hf.isLebesgueDensity θ).nonneg)).symm,
            fun θ ↦ (hf.isLebesgueDensity θ).integral_eq_one, ENNReal.ofReal_one]
          simp [ENNReal.one_ne_top]
        have hZsucc_ae : ∀ᵐ x ∂G, (Zsucc (e (x, y))) ^ (1 / 2 : ℝ) =
            ENNReal.ofReal (√z * √(mixtureDensity f Q x / f θ_star x)) := by
          filter_upwards [hG_pos, hG_mix_lt_top] with x hx_pos hx_lt
          have hmix_ofR : ENNReal.ofReal (mixtureDensity f Q x) =
              ∫⁻ θ, ENNReal.ofReal (f θ x) ∂Q := by
            rw [mixtureDensity_apply]; exact ofReal_integral_eq_lintegral_ofReal
              ⟨(hf.measurable_eval x).aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal
                (ae_of_all _ fun θ ↦ (hf.isLebesgueDensity θ).nonneg x)).mpr hx_lt⟩
              (ae_of_all _ fun θ ↦ (hf.isLebesgueDensity θ).nonneg x)
          have hZ_eq : Zsucc (e (x, y)) =
              ENNReal.ofReal (z * (mixtureDensity f Q x / f θ_star x)) := by
            dsimp only [Zsucc]; simp_rw [show ∀ θ, ENNReal.ofReal (∏ i : Fin (n + 1),
                (f θ (e (x, y) i) / f θ_star (e (x, y) i))) = ENNReal.ofReal (z / f θ_star x) *
                ((fun θ ↦ ENNReal.ofReal (R y θ / z)) * (fun θ ↦ ENNReal.ofReal (f θ x))) θ from
              fun θ ↦ by
                dsimp only [Pi.mul_apply]
                rw [he_prod, ← ENNReal.ofReal_mul (div_nonneg (hR_nn y θ) hz_pos.le),
                  ← ENNReal.ofReal_mul (div_nonneg hz_pos.le hx_pos.le)]
                congr 1; field_simp [hz_pos.ne', hx_pos.ne']]
            rw [lintegral_const_mul _ ((hRy_meas.div_const z).ennreal_ofReal.mul
                (hf.measurable_eval x).ennreal_ofReal),
              ← lintegral_withDensity_eq_lintegral_mul (π₀.restrict B)
                (hRy_meas.div_const z).ennreal_ofReal (hf.measurable_eval x).ennreal_ofReal,
              ← hmix_ofR, ← ENNReal.ofReal_mul (div_nonneg hz_pos.le hx_pos.le)]; congr 1; ring
          rw [hZ_eq, ENNReal.ofReal_rpow_of_nonneg (mul_nonneg hz_pos.le
            (div_nonneg (hmix.nonneg x) hx_pos.le)) (by positivity), ← Real.sqrt_eq_rpow,
            Real.sqrt_mul hz_pos.le]
        obtain ⟨hint_sqrt_G, h_int_eq⟩ := integral_sqrt_div_densityMeasure hmix hg₀
        rw [lintegral_congr_ae hZsucc_ae, ← ofReal_integral_eq_lintegral_ofReal
          (hint_sqrt_G.const_mul √z) (ae_of_all _ fun _ ↦ mul_nonneg (Real.sqrt_nonneg _)
            (Real.sqrt_nonneg _)), integral_const_mul, h_int_eq, ← hz_ofR,
          ENNReal.ofReal_rpow_of_nonneg hz_pos.le (by positivity), ← Real.sqrt_eq_rpow,
          ← ENNReal.ofReal_mul (Real.exp_nonneg _)]
        exact ENNReal.ofReal_le_ofReal (by
          rw [mul_comm √z]; exact mul_le_mul_of_nonneg_right h_aff (Real.sqrt_nonneg z))
    have h_step_swap : ∫⁻ w, (Zsucc w) ^ (1 / 2 : ℝ) ∂(Measure.pi fun _ : Fin (n + 1) ↦ G) =
        ∫⁻ y, (∫⁻ x, (Zsucc (e (x, y))) ^ (1 / 2 : ℝ) ∂G) ∂μn := by
      change ∫⁻ w, (Zsucc w) ^ (1 / 2 : ℝ) ∂(Measure.pi fun _ : Fin (n + 1) ↦ G) = _
      rw [← hmp.lintegral_comp (hZsucc_meas.pow_const (1 / 2 : ℝ))]
      exact lintegral_prod_symm (fun p : ℝ × (Fin n → ℝ) ↦ Zsucc (e p) ^ (1 / 2 : ℝ))
        ((hZsucc_meas.comp e.measurable).pow_const (1 / 2 : ℝ)).aemeasurable
    rw [h_step_swap]; refine ((lintegral_mono_ae h_cond_bound).trans_eq
      (lintegral_const_mul _ (hZn_meas.pow_const (1 / 2 : ℝ)))).trans
      ((mul_le_mul_right ih _).trans_eq ?_)
    rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add]; congr 3
    push_cast; ring

private lemma lintegral_rpow_half_likelihoodRatioSetLIntegral_le {Θ : Type*} [MeasurableSpace Θ]
    {f : Θ → ℝ → ℝ} (hf : IsDensityModel f) {π₀ : Measure Θ} [IsFiniteMeasure π₀]
    {θ_star θ_c : Θ} {δ : ℝ} (hδ : 0 < δ)
    (hsep : 3 * δ ≤ densityHellingerDist (f θ_c) (f θ_star)) {B : Set Θ} (hBm : MeasurableSet B)
    (hB_ball : B ⊆ {θ : Θ | densityHellingerDist (f θ) (f θ_c) ≤ δ}) (n : ℕ) :
    ∫⁻ ω, (likelihoodRatioSetLIntegral f π₀ θ_star B n ω) ^ (1 / 2 : ℝ)
      ∂(iidSampleMeasure f θ_star) ≤
      ENNReal.ofReal (Real.exp (-2 * δ ^ 2 * (n : ℝ))) * (π₀ B) ^ (1 / 2 : ℝ) := by
  let Zfin : (Fin n → ℝ) → ℝ≥0∞ :=
    fun y ↦ ∫⁻ θ in B, ENNReal.ofReal (∏ i : Fin n, (f θ (y i) / f θ_star (y i))) ∂π₀
  have hZfin_meas : Measurable Zfin :=
    (measurable_prod_ratio hf θ_star Finset.univ).ennreal_ofReal.lintegral_prod_right'
  simp_rw [show ∀ ω : ℕ → ℝ, likelihoodRatioSetLIntegral f π₀ θ_star B n ω =
      Zfin (fun i : Fin n ↦ ω (i : ℕ)) from fun ω ↦ lintegral_congr fun θ ↦
    congrArg ENNReal.ofReal (by rw [sampleLikelihood_apply, sampleLikelihood_apply,
      ← Finset.prod_div_distrib, Finset.prod_range (fun j ↦ f θ (ω j) / f θ_star (ω j))])]
  rw [lintegral_map_finRestrict (hf.isLebesgueDensity θ_star) n (hZfin_meas.pow_const (1 / 2 : ℝ))]
  exact lintegral_sqrt_fin_likelihoodRatio_le hf hδ hsep hBm hB_ball n

/-- **Root-marginal contraction on a separated Hellinger ball**: for any parametric density model
`f`, finite prior measure `π₀`, center `θ_c` at Hellinger distance at least `3 * δ` from `θ_star`,
and measurable subset `B` of the Hellinger `δ`-ball around `f θ_c`, the expected square root of
the `B`-restricted integrated likelihood ratio decays as `exp (-2 * δ^2 * n) * √(π₀.real B)`. -/
theorem integral_sqrt_setIntegral_likelihoodRatio_le {Θ : Type*} [MeasurableSpace Θ]
    {f : Θ → ℝ → ℝ} (hf : IsDensityModel f) {π₀ : Measure Θ} [IsFiniteMeasure π₀]
    {θ_star θ_c : Θ} {δ : ℝ} (hδ : 0 < δ)
    (hsep : 3 * δ ≤ densityHellingerDist (f θ_c) (f θ_star)) {B : Set Θ} (hBm : MeasurableSet B)
    (hB_ball : B ⊆ {θ : Θ | densityHellingerDist (f θ) (f θ_c) ≤ δ}) (n : ℕ) :
    ∫ ω, √(∫ θ in B, (sampleLikelihood f n ω θ / sampleLikelihood f n ω θ_star) ∂π₀)
      ∂(iidSampleMeasure f θ_star) ≤ Real.exp (-2 * δ ^ 2 * (n : ℝ)) * √(π₀.real B) := by
  let μ : Measure (ℕ → ℝ) := iidSampleMeasure f θ_star; let Zreal : (ℕ → ℝ) → ℝ :=
    fun ω ↦ √(∫ θ in B, (sampleLikelihood f n ω θ / sampleLikelihood f n ω θ_star) ∂π₀)
  have hlint_bound := lintegral_rpow_half_likelihoodRatioSetLIntegral_le (π₀ := π₀)
    hf hδ hsep hBm hB_ball n
  have hae_eq : ∀ᵐ ω ∂μ, ENNReal.ofReal (Zreal ω) =
      (likelihoodRatioSetLIntegral f π₀ θ_star B n ω) ^ (1 / 2 : ℝ) := by
    filter_upwards [ae_forall_pos_sampleLikelihood_true hf θ_star,
      hf.ae_posteriorMarginalENNReal_lt_top π₀ θ_star n] with ω hω_pos hω_top
    have hL_nn : ∀ θ, 0 ≤ sampleLikelihood f n ω θ := fun θ ↦ by
      rw [sampleLikelihood_apply]; exact Finset.prod_nonneg fun i _ ↦
        (hf.isLebesgueDensity θ).nonneg _
    rw [likelihoodRatioSetLIntegral, ← ofReal_integral_eq_lintegral_ofReal
        ((integrable_sampleLikelihood_of_marginal_lt_top hf π₀ n ω hω_top).div_const
          _).integrableOn
        (ae_of_all _ fun θ ↦ div_nonneg (hL_nn θ) (hω_pos n).le),
      ENNReal.ofReal_rpow_of_nonneg (setIntegral_nonneg hBm fun θ _ ↦
        div_nonneg (hL_nn θ) (hω_pos n).le) (by positivity), ← Real.sqrt_eq_rpow]
  have hint_Z : Integrable Zreal μ :=
    ⟨(((measurable_likelihoodRatioSetLIntegral hf π₀ θ_star B n).pow_const
        (1 / 2 : ℝ)).ennreal_toReal).aestronglyMeasurable.congr (hae_eq.mono fun ω hω ↦ by
          dsimp only; rw [← hω, ENNReal.toReal_ofReal (Real.sqrt_nonneg _)]),
      (hasFiniteIntegral_iff_ofReal (ae_of_all _ fun _ ↦ Real.sqrt_nonneg _)).mpr
        (by rw [lintegral_congr_ae hae_eq]; exact hlint_bound.trans_lt (ENNReal.mul_lt_top
          ENNReal.ofReal_lt_top (ENNReal.rpow_lt_top_of_nonneg (by positivity)
            (measure_lt_top π₀ B).ne)))⟩
  have henn : ENNReal.ofReal (∫ ω, Zreal ω ∂μ) ≤
      ENNReal.ofReal (Real.exp (-2 * δ ^ 2 * (n : ℝ)) * √(π₀.real B)) := by
    rw [ofReal_integral_eq_lintegral_ofReal hint_Z (ae_of_all _ fun _ ↦ Real.sqrt_nonneg _),
      lintegral_congr_ae hae_eq, ENNReal.ofReal_mul (Real.exp_nonneg _), Real.sqrt_eq_rpow,
      ← ENNReal.ofReal_rpow_of_nonneg measureReal_nonneg (by positivity),
      ofReal_measureReal (μ := π₀) (s := B)]; exact hlint_bound
  have htr := ENNReal.toReal_mono ENNReal.ofReal_ne_top henn
  rwa [ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ Real.sqrt_nonneg _),
    ENNReal.toReal_ofReal (mul_nonneg (Real.exp_nonneg _) (Real.sqrt_nonneg _))] at htr

private lemma ennreal_rpow_half_add_le (a b : ℝ≥0∞) :
    (a + b) ^ (1 / 2 : ℝ) ≤ a ^ (1 / 2 : ℝ) + b ^ (1 / 2 : ℝ) := by
  by_cases ha : a = ⊤; · simp [ha]
  by_cases hb : b = ⊤; · simp [hb]
  have hreal : √(a.toReal + b.toReal) ≤ √a.toReal + √b.toReal := by
    rw [← Real.sqrt_sq (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))]
    refine Real.sqrt_le_sqrt ?_
    rw [add_sq, Real.sq_sqrt ENNReal.toReal_nonneg, Real.sq_sqrt ENNReal.toReal_nonneg]
    linarith [mul_nonneg (Real.sqrt_nonneg a.toReal) (Real.sqrt_nonneg b.toReal)]
  rw [← ENNReal.ofReal_toReal ha, ← ENNReal.ofReal_toReal hb,
    ← ENNReal.ofReal_add ENNReal.toReal_nonneg ENNReal.toReal_nonneg,
    ENNReal.ofReal_rpow_of_nonneg (add_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
      (by positivity), ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg (by positivity),
    ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg (by positivity), ← Real.sqrt_eq_rpow,
    ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow,
    ← ENNReal.ofReal_add (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)]
  exact ENNReal.ofReal_le_ofReal hreal

private lemma ennreal_rpow_half_sum_le {ι : Type*} (s : Finset ι) (g : ι → ℝ≥0∞) :
    (∑ i ∈ s, g i) ^ (1 / 2 : ℝ) ≤ ∑ i ∈ s, (g i) ^ (1 / 2 : ℝ) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t hat ih =>
    rw [Finset.sum_insert hat, Finset.sum_insert hat]
    exact (ennreal_rpow_half_add_le _ _).trans (add_le_add le_rfl ih)

private lemma ennreal_rpow_half_tsum_le (g : ℕ → ℝ≥0∞) :
    (∑' k : ℕ, g k) ^ (1 / 2 : ℝ) ≤ ∑' k : ℕ, (g k) ^ (1 / 2 : ℝ) := by
  rw [tsum_eq_iSup_sum]
  change (ENNReal.orderIsoRpow (1 / 2 : ℝ) (by positivity)) (⨆ s : Finset ℕ, ∑ i ∈ s, g i) ≤ _
  rw [OrderIso.map_iSup]
  exact iSup_le fun s ↦ (ennreal_rpow_half_sum_le s g).trans (sum_le_tsum s)

/-- Convergence in `ℝ≥0∞` of the geometric series `∑' n : ℕ, ENNReal.ofReal (exp (-γ * n))` for
`0 < γ`. -/
theorem tsum_ofReal_exp_neg_lt_top {γ : ℝ} (hγ : 0 < γ) :
    (∑' n : ℕ, ENNReal.ofReal (Real.exp (-γ * (n : ℝ)))) < ⊤ := by
  set r : ℝ≥0∞ := ENNReal.ofReal (Real.exp (-γ)); have hr_lt : r < 1 := by
    rw [← ENNReal.ofReal_one]; exact (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mpr
      (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hγ))
  simp_rw [show ∀ n : ℕ, ENNReal.ofReal (Real.exp (-γ * (n : ℝ))) = r ^ n from fun n ↦ by
    dsimp [r]; rw [← ENNReal.ofReal_pow (Real.exp_nonneg _), ← Real.exp_nat_mul]; congr 2; ring]
  rw [ENNReal.tsum_geometric]; exact ENNReal.inv_lt_top.mpr (tsub_pos_iff_lt.mpr hr_lt)

/-- Exponential decay `exp (-γ * n) → 0` as `n → ∞` for `0 < γ`. -/
theorem tendsto_exp_neg_nat {γ : ℝ} (hγ : 0 < γ) :
    Tendsto (fun n : ℕ ↦ Real.exp (-γ * (n : ℝ))) atTop (𝓝 0) :=
  (tendsto_pow_atTop_nhds_zero_of_lt_one (Real.exp_nonneg (-γ))
    (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hγ))).congr fun n ↦ by
      rw [← Real.exp_nat_mul]; congr 1; ring

/-- Eventual comparison test for `ℝ≥0∞` series whose terms are all finite. -/
theorem tsum_ennreal_ne_top_of_eventually_le {f g : ℕ → ℝ≥0∞}
    (hf_fin : ∀ n, f n ≠ ⊤) (hg : ∑' n : ℕ, g n ≠ ⊤) (hfg : ∀ᶠ n : ℕ in atTop, f n ≤ g n) :
    ∑' n : ℕ, f n ≠ ⊤ := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp hfg
  let h : ℕ → ℝ≥0∞ := fun n ↦ if n < N then f n else g n; have hsum_h : ∑' n : ℕ, h n ≠ ⊤ := by
    rw [← sum_add_tsum_compl (Finset.range N) h]
    refine ENNReal.add_ne_top.mpr ⟨ENNReal.sum_ne_top.mpr fun i hi ↦ ?_, ?_⟩
    · dsimp only [h]; rw [ite_eq_left (Finset.mem_range.mp hi)]; exact hf_fin i
    · have hg_compl : ∑' i : ↥((Finset.range N : Set ℕ)ᶜ), g i ≠ ⊤ := fun htop ↦
        hg (by rw [← sum_add_tsum_compl (Finset.range N) g, htop, add_top])
      exact ne_top_of_le_ne_top hg_compl (tsum_le_tsum fun ⟨i, hi⟩ ↦ by
        dsimp only [h]; rw [ite_eq_right (by simpa using hi)])
  exact ne_top_of_le_ne_top hsum_h (tsum_le_tsum fun n ↦ by
    dsimp only [h]; split_ifs with hn; exacts [le_rfl, hN n (not_lt.mp hn)])

/-- Tonelli's theorem gives `∫⁻ ω, likelihoodRatioSetLIntegral f π₀ θ_star E n ω ≤ π₀ E`. -/
theorem lintegral_likelihoodRatioSetLIntegral_le_prior {Θ : Type*} [MeasurableSpace Θ]
    {f : Θ → ℝ → ℝ} (hf : IsDensityModel f) (π₀ : Measure Θ) [SFinite π₀] (θ_star : Θ)
    (E : Set Θ) (n : ℕ) :
    ∫⁻ ω, likelihoodRatioSetLIntegral f π₀ θ_star E n ω ∂(iidSampleMeasure f θ_star) ≤ π₀ E := by
  have hg₀ := hf.isLebesgueDensity θ_star
  let _ : IsProbabilityMeasure (iidSampleMeasure f θ_star) :=
    hg₀.isProbabilityMeasure_iidSampleMeasure
  let Φ : (ℕ → ℝ) → Θ → ℝ≥0∞ :=
    fun ω θ ↦ ENNReal.ofReal (sampleLikelihood f n ω θ / sampleLikelihood f n ω θ_star)
  have hΦ_meas : Measurable (Function.uncurry Φ) := by
    have hm : Measurable (fun p : (ℕ → ℝ) × Θ ↦
        sampleLikelihood f n p.1 p.2 / sampleLikelihood f n p.1 θ_star) := by
      simp_rw [sampleLikelihood_apply, ← Finset.prod_div_distrib]
      exact measurable_prod_ratio hf θ_star (Finset.range n)
    exact hm.ennreal_ofReal
  dsimp only [likelihoodRatioSetLIntegral]; rw [lintegral_lintegral_swap hΦ_meas.aemeasurable]
  refine (lintegral_mono fun θ ↦ ?_).trans_eq (setLIntegral_one E)
  have hgθ := hf.isLebesgueDensity θ; let r_θ : ℝ → ℝ := fun x ↦ f θ x / f θ_star x
  have hr_nn : ∀ x, 0 ≤ r_θ x := fun x ↦ div_nonneg (hgθ.nonneg x) (hg₀.nonneg x)
  have hr_mul_le : ∀ x, r_θ x * f θ_star x ≤ f θ x := fun x ↦ by
    dsimp only [r_θ]
    rcases eq_or_lt_of_le (hg₀.nonneg x) with h0 | hpos
    · simp [← h0, hgθ.nonneg x]
    · rw [div_mul_cancel₀ _ hpos.ne']
  have hr_int_G := integrable_densityMeasure_of_le hg₀ (hgθ.measurable.div hg₀.measurable)
    hr_nn hgθ.integrable hr_mul_le
  have hr_int_le : ∫ x, r_θ x ∂(densityMeasure (f θ_star)) ≤ 1 := by
    rw [hg₀.integral_densityMeasure]
    have h_int_vol : Integrable (fun x ↦ r_θ x * f θ_star x) volume := by
      have h1 := hr_int_G; rw [densityMeasure_def, integrable_withDensity_iff
        hg₀.measurable.ennreal_ofReal (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)] at h1
      exact h1.congr (ae_of_all _ fun x ↦ by dsimp; rw [ENNReal.toReal_ofReal (hg₀.nonneg x)])
    exact (integral_mono h_int_vol hgθ.integrable hr_mul_le).trans_eq hgθ.integral_eq_one
  simp_rw [show ∀ ω : ℕ → ℝ, Φ ω θ = ENNReal.ofReal (∏ i ∈ Finset.range n, r_θ (ω i)) from
    fun ω ↦ by dsimp only [Φ, r_θ]; rw [sampleLikelihood_apply, sampleLikelihood_apply,
      ← Finset.prod_div_distrib]]
  rw [lintegral_ofReal_prod_range_eq_pow hg₀ n (g := r_θ) (hgθ.measurable.div hg₀.measurable)
    hr_nn hr_int_G]
  exact (ENNReal.ofReal_le_ofReal (pow_le_one₀ (integral_nonneg hr_nn) hr_int_le)).trans_eq
    ENNReal.ofReal_one

/-- Markov's inequality and the first Borel–Cantelli lemma turn an exponential `p`-moment bound
(`p ∈ {1, 1/2}`) on `likelihoodRatioSetLIntegral` into almost-sure eventual exponential decay. -/
theorem ae_eventually_setLIntegral_lt_of_markov {Θ : Type*} [MeasurableSpace Θ]
    {f : Θ → ℝ → ℝ} (hf : IsDensityModel f) {π₀ : Measure Θ} [IsFiniteMeasure π₀]
    (θ_star : Θ) (S : ℕ → Set Θ) {C γ : ℝ} (hC : 0 ≤ C) (hγ : 0 < γ)
    (p : ℝ) (hp : p = 1 ∨ p = 1 / 2) (hbound : ∀ᶠ n : ℕ in atTop,
      ∫⁻ ω, (likelihoodRatioSetLIntegral f π₀ θ_star (S n) n ω) ^ p ∂(iidSampleMeasure f θ_star) ≤
        ENNReal.ofReal (C * Real.exp (-γ * (n : ℝ)))) :
    ∀ᵐ ω ∂(iidSampleMeasure f θ_star), ∀ᶠ n : ℕ in atTop,
      likelihoodRatioSetLIntegral f π₀ θ_star (S n) n ω <
        ENNReal.ofReal (Real.exp (-(γ / 2) * (n : ℝ))) := by
  let _ : IsProbabilityMeasure (iidSampleMeasure f θ_star) :=
    (hf.isLebesgueDensity θ_star).isProbabilityMeasure_iidSampleMeasure
  let Bad : ℕ → Set (ℕ → ℝ) := fun n ↦ {ω : ℕ → ℝ |
    ENNReal.ofReal (Real.exp (-(γ / 2) * (n : ℝ))) ≤
      (likelihoodRatioSetLIntegral f π₀ θ_star (S n) n ω) ^ p}
  have hBad_le : ∀ᶠ n : ℕ in atTop, (iidSampleMeasure f θ_star) (Bad n) ≤
        ENNReal.ofReal C * ENNReal.ofReal (Real.exp (-(γ / 2) * (n : ℝ))) := by
    filter_upwards [hbound] with n hn
    set thr : ℝ≥0∞ := ENNReal.ofReal (Real.exp (-(γ / 2) * (n : ℝ)))
    have hmarkov := mul_meas_ge_le_lintegral₀ (μ := iidSampleMeasure f θ_star)
      ((measurable_likelihoodRatioSetLIntegral hf π₀ θ_star (S n) n).pow_const p).aemeasurable thr
    have hprod : ENNReal.ofReal (C * Real.exp (-γ * (n : ℝ))) = thr * (ENNReal.ofReal C * thr) := by
      dsimp [thr]; rw [mul_left_comm, ← ENNReal.ofReal_mul (Real.exp_nonneg _),
        ← ENNReal.ofReal_mul hC, ← Real.exp_add,
        show -(γ / 2) * (n : ℝ) + -(γ / 2) * (n : ℝ) = -γ * (n : ℝ) by ring]
    exact (ENNReal.mul_le_mul_iff_right (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne'
      ENNReal.ofReal_ne_top).mp (hmarkov.trans (hn.trans_eq hprod))
  have hBad_sum : (∑' n : ℕ, (iidSampleMeasure f θ_star) (Bad n)) ≠ ⊤ :=
    tsum_ennreal_ne_top_of_eventually_le (fun n ↦ measure_ne_top _ (Bad n))
      (by rw [ENNReal.tsum_mul_left]; exact (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
            (tsum_ofReal_exp_neg_lt_top (half_pos hγ)).ne)) hBad_le
  filter_upwards [ae_eventually_notMem hBad_sum] with ω hω
  filter_upwards [hω] with n hn; simp only [Bad, Set.mem_ofPred_eq, not_le] at hn
  rcases hp with rfl | rfl
  · simpa only [ENNReal.rpow_one] using hn
  · rw [show likelihoodRatioSetLIntegral f π₀ θ_star (S n) n ω =
        ((likelihoodRatioSetLIntegral f π₀ θ_star (S n) n ω) ^ (1 / 2 : ℝ)) ^ (2 : ℝ) by
      rw [← ENNReal.rpow_mul]; norm_num]
    exact (ENNReal.rpow_lt_rpow hn (by positivity)).trans_le (by
      rw [ENNReal.rpow_two, sq, ← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add]
      exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (by
        nlinarith [show (0 : ℝ) ≤ γ * (n : ℝ) by positivity])))

/-- Combining Barron's KL-support denominator lower bound with almost-sure exponential numerator
decay on `S n` yields almost-sure vanishing posterior mass `(posteriorMeasure f π₀ n ω).real (S n)`.
-/
theorem ae_eventually_posteriorMeasure_lt_of_setLIntegral_lt {Θ : Type*} [MeasurableSpace Θ]
    {f : Θ → ℝ → ℝ} (hf : IsDensityModel f) {π₀ : Measure Θ} [IsProbabilityMeasure π₀]
    {θ_star : Θ} (hkls : IsInKLS f π₀ θ_star) {S : ℕ → Set Θ} (hSm : ∀ n, MeasurableSet (S n))
    {γ : ℝ} (hγ : 0 < γ) (hnum : ∀ᵐ ω ∂(iidSampleMeasure f θ_star), ∀ᶠ n : ℕ in atTop,
      likelihoodRatioSetLIntegral f π₀ θ_star (S n) n ω <
        ENNReal.ofReal (Real.exp (-γ * (n : ℝ)))) :
    ∀ᵐ ω ∂(iidSampleMeasure f θ_star),
      Tendsto (fun n ↦ (posteriorMeasure f π₀ n ω).real (S n)) atTop (𝓝 0) := by
  filter_upwards [ae_forall_pos_true_density hf θ_star,
    ae_eventually_posteriorMarginalENNReal_gt_exp_neg hf hkls (d := γ / 2) (half_pos hγ),
    ae_eventually_integral_likelihoodRatio_gt_exp_neg hf hkls (d := γ / 2) (half_pos hγ),
    hnum] with ω hω_star ⟨hω_Z, _⟩ hω_den hω_num
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
    (tendsto_exp_neg_nat (half_pos hγ))
  filter_upwards [hω_den, hω_num] with n hn_den hn_num
  have hL_nn : ∀ θ, 0 ≤ sampleLikelihood f n ω θ := fun θ ↦ by
    rw [sampleLikelihood_apply]; exact Finset.prod_nonneg fun i _ ↦
      (hf.isLebesgueDensity θ).nonneg (ω i)
  have hstar_pos : 0 < sampleLikelihood f n ω θ_star := by
    rw [sampleLikelihood_apply]; exact Finset.prod_pos fun i _ ↦ hω_star i
  have hint_L := integrable_sampleLikelihood_of_marginal_lt_top hf π₀ n ω (hω_Z n).2.lt_top
  rw [likelihoodRatioSetLIntegral, ← ofReal_integral_eq_lintegral_ofReal
      (hint_L.div_const _).integrableOn
      (ae_of_all _ fun θ ↦ div_nonneg (hL_nn θ) hstar_pos.le)] at hn_num
  have hnum_real := (ENNReal.ofReal_lt_ofReal_iff (Real.exp_pos _)).mp hn_num
  rw [hf.posteriorMeasure_real_apply_eq_likelihoodRatio_div π₀
    (fun i _ ↦ hω_star i) (hω_Z n).1 (hω_Z n).2 (hSm n)]
  calc (∫ θ in S n, (sampleLikelihood f n ω θ / sampleLikelihood f n ω θ_star) ∂π₀) /
        (∫ θ, (sampleLikelihood f n ω θ / sampleLikelihood f n ω θ_star) ∂π₀)
      ≤ Real.exp (-γ * (n : ℝ)) /
          (∫ θ, (sampleLikelihood f n ω θ / sampleLikelihood f n ω θ_star) ∂π₀) :=
        div_le_div_of_nonneg_right hnum_real.le
          (integral_nonneg fun θ ↦ div_nonneg (hL_nn θ) hstar_pos.le)
    _ ≤ Real.exp (-γ * (n : ℝ)) / Real.exp (-(γ / 2) * (n : ℝ)) :=
        div_le_div_of_nonneg_left (Real.exp_nonneg _) (Real.exp_pos _) hn_den.le
    _ = Real.exp (-(γ / 2) * (n : ℝ)) := by rw [← Real.exp_sub]; congr 1; ring

private noncomputable def trimBall {Θ : Type*} (A E : Set Θ) : Set Θ := by
  classical exact if (A ∩ E).Nonempty then A ∩ E else ∅

private lemma lintegral_rpow_half_trimBall_le {Θ : Type*} [MeasurableSpace Θ]
    {f : Θ → ℝ → ℝ} (hf : IsDensityModel f) {π₀ : Measure Θ} [IsFiniteMeasure π₀]
    {θ_star θ_c : Θ} {δ : ℝ} (hδ : 0 < δ)
    {A E : Set Θ} (hAm : MeasurableSet A) (hEm : MeasurableSet E)
    (hA_ball : A ⊆ {θ : Θ | densityHellingerDist (f θ) (f θ_c) ≤ δ})
    (hE_far : E ⊆ {θ : Θ | 4 * δ ≤ densityHellingerDist (f θ) (f θ_star)}) (n : ℕ) :
    ∫⁻ ω, (likelihoodRatioSetLIntegral f π₀ θ_star (trimBall A E) n ω) ^ (1 / 2 : ℝ)
      ∂(iidSampleMeasure f θ_star) ≤
      ENNReal.ofReal (Real.exp (-2 * δ ^ 2 * (n : ℝ))) * (π₀ A) ^ (1 / 2 : ℝ) := by
  classical
  dsimp only [trimBall]; split_ifs with hne
  · obtain ⟨θ₀, hθ₀A, hθ₀E⟩ := hne
    have htri := densityHellingerDist_triangle (hf.isLebesgueDensity θ₀)
      (hf.isLebesgueDensity θ_c) (hf.isLebesgueDensity θ_star)
    have h1 : densityHellingerDist (f θ₀) (f θ_c) ≤ δ := hA_ball hθ₀A
    have h2 : 4 * δ ≤ densityHellingerDist (f θ₀) (f θ_star) := hE_far hθ₀E
    have hsep : 3 * δ ≤ densityHellingerDist (f θ_c) (f θ_star) := by linarith
    exact (lintegral_rpow_half_likelihoodRatioSetLIntegral_le hf hδ hsep (hAm.inter hEm)
      (fun θ hθ ↦ hA_ball hθ.1) n).trans (mul_le_mul_right
        (ENNReal.rpow_le_rpow (measure_mono Set.inter_subset_left) (by positivity)) _)
  · simp [likelihoodRatioSetLIntegral]

/-- Subadditivity squeeze for vanishing probability measure on a set covered by `S₁ n ∪ S₂ n`. -/
theorem tendsto_measureReal_of_subset_union {Θ : Type*} [MeasurableSpace Θ]
    (μ : ℕ → Measure Θ) [∀ n, IsProbabilityMeasure (μ n)] {S : Set Θ} {S₁ S₂ : ℕ → Set Θ}
    (hsub : ∀ n, S ⊆ S₁ n ∪ S₂ n) (h₁ : Tendsto (fun n ↦ (μ n).real (S₁ n)) atTop (𝓝 0))
    (h₂ : Tendsto (fun n ↦ (μ n).real (S₂ n)) atTop (𝓝 0)) :
    Tendsto (fun n ↦ (μ n).real S) atTop (𝓝 0) :=
  squeeze_zero (fun _ ↦ measureReal_nonneg)
    (fun n ↦ (measureReal_mono (hsub n)).trans (measureReal_union_le _ _))
    (by simpa using h₁.add h₂)

/-- **Walker (2004) square-root prior summability criterion**: if `θ_star` lies in the
Kullback–Leibler support of a proper prior `π₀`, and for every `δ > 0` the parameter space admits
a countable cover by measurable sets `As k` contained in Hellinger `δ`-balls `B_h(θs k, δ)` such
that `∑' k, √(π₀.real (As k))` converges, then the posterior is Hellinger consistent at `θ_star`.
-/
theorem isHellingerConsistentAt_of_sqrt_prior_summable {Θ : Type*} [MeasurableSpace Θ]
    {f : Θ → ℝ → ℝ} (hf : IsDensityModel f) {π₀ : Measure Θ} [IsProbabilityMeasure π₀]
    {θ_star : Θ} (hkls : IsInKLS f π₀ θ_star)
    (hcover : ∀ δ : ℝ, 0 < δ → ∃ (θs : ℕ → Θ) (As : ℕ → Set Θ), (∀ k, MeasurableSet (As k)) ∧
      (∀ k, As k ⊆ {θ : Θ | densityHellingerDist (f θ) (f (θs k)) ≤ δ}) ∧
      Set.univ ⊆ ⋃ k : ℕ, As k ∧ Summable (fun k : ℕ ↦ √(π₀.real (As k)))) :
    IsHellingerConsistentAt f π₀ θ_star := by
  classical
  rw [isHellingerConsistentAt_iff]; intro ε hε
  set δ : ℝ := ε / 4; have hδ : 0 < δ := by positivity
  obtain ⟨θs, As, hAm, hA_ball, hA_cover, hsum⟩ := hcover δ hδ
  set S : Set Θ := {θ : Θ | ε ≤ densityHellingerDist (f θ) (f θ_star)}
  have hS_meas := hf.measurableSet_le_densityHellingerDist (hf.isLebesgueDensity θ_star) ε
  let Bs : ℕ → Set Θ := fun k ↦ trimBall (As k) S
  have hS_sub : S ⊆ ⋃ k : ℕ, Bs k := fun θ hθS ↦ by
    obtain ⟨k, hk⟩ := Set.mem_iUnion.mp (hA_cover (Set.mem_univ θ))
    exact Set.mem_iUnion.mpr ⟨k, by
      dsimp only [Bs, trimBall]; rw [ite_eq_left ⟨θ, hk, hθS⟩]; exact ⟨hk, hθS⟩⟩
  let Csum : ℝ := ∑' k : ℕ, √(π₀.real (As k))
  have htsum_enn : ∑' k : ℕ, (π₀ (As k)) ^ (1 / 2 : ℝ) = ENNReal.ofReal Csum := by
    simp_rw [show ∀ k, (π₀ (As k)) ^ (1 / 2 : ℝ) = ENNReal.ofReal (√(π₀.real (As k))) from
      fun k ↦ by rw [← ofReal_measureReal (μ := π₀) (s := As k),
        ENNReal.ofReal_rpow_of_nonneg measureReal_nonneg (by positivity), ← Real.sqrt_eq_rpow]]
    exact (ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ Real.sqrt_nonneg _) hsum).symm
  have h_expect_S : ∀ n : ℕ, ∫⁻ ω, (likelihoodRatioSetLIntegral f π₀ θ_star S n ω) ^ (1 / 2 : ℝ)
        ∂(iidSampleMeasure f θ_star) ≤
        ENNReal.ofReal (Csum * Real.exp (-(2 * δ ^ 2) * (n : ℝ))) := fun n ↦ by
    calc ∫⁻ ω, (likelihoodRatioSetLIntegral f π₀ θ_star S n ω) ^ (1 / 2 : ℝ)
          ∂(iidSampleMeasure f θ_star)
        ≤ ∫⁻ ω, ∑' k : ℕ, (likelihoodRatioSetLIntegral f π₀ θ_star (Bs k) n ω) ^ (1 / 2 : ℝ)
            ∂(iidSampleMeasure f θ_star) := lintegral_mono fun ω ↦
          (ENNReal.rpow_le_rpow ((lintegral_mono_set hS_sub).trans (lintegral_iUnion_le _ _))
            (by positivity)).trans (ennreal_rpow_half_tsum_le _)
      _ = ∑' k : ℕ, ∫⁻ ω, (likelihoodRatioSetLIntegral f π₀ θ_star (Bs k) n ω) ^ (1 / 2 : ℝ)
            ∂(iidSampleMeasure f θ_star) := lintegral_tsum fun k ↦
          ((measurable_likelihoodRatioSetLIntegral hf π₀ θ_star (Bs k) n).pow_const
            (1 / 2 : ℝ)).aemeasurable
      _ ≤ ∑' k : ℕ, ENNReal.ofReal (Real.exp (-2 * δ ^ 2 * (n : ℝ))) *
            (π₀ (As k)) ^ (1 / 2 : ℝ) := tsum_le_tsum fun k ↦
          lintegral_rpow_half_trimBall_le hf hδ (hAm k) hS_meas (hA_ball k)
            (fun _ h ↦ by dsimp [δ]; linarith [show ε ≤ _ from h]) n
      _ = ENNReal.ofReal (Csum * Real.exp (-(2 * δ ^ 2) * (n : ℝ))) := by
          rw [ENNReal.tsum_mul_left, htsum_enn, ← ENNReal.ofReal_mul (Real.exp_nonneg _),
            mul_comm Csum]; congr 3; ring
  exact ae_eventually_posteriorMeasure_lt_of_setLIntegral_lt hf hkls (fun _ ↦ hS_meas)
    (by positivity : 0 < (2 * δ ^ 2) / 2)
    (ae_eventually_setLIntegral_lt_of_markov hf θ_star (fun _ ↦ S)
      (tsum_nonneg fun _ ↦ Real.sqrt_nonneg _) (by positivity : 0 < 2 * δ ^ 2) (1 / 2 : ℝ)
      (Or.inr rfl) (Eventually.of_forall h_expect_S))

/-- **Ghosal–van der Vaart Hellinger sieve consistency**: if `θ_star` lies in the
Kullback–Leibler support of a proper prior `π₀`, and for every `δ > 0` there exist measurable
sieves `Θs n` whose complements decay exponentially (`π₀ (Θs n)ᶜ ≤ exp (-c * n)`) and which can
eventually be covered by `N n ≤ C * exp (δ^2 * n)` Hellinger `δ`-balls, then the posterior is
Hellinger consistent at `θ_star`. -/
theorem isHellingerConsistentAt_of_hellinger_sieve {Θ : Type*} [MeasurableSpace Θ]
    {f : Θ → ℝ → ℝ} (hf : IsDensityModel f) {π₀ : Measure Θ} [IsProbabilityMeasure π₀]
    {θ_star : Θ} (hkls : IsInKLS f π₀ θ_star)
    (hsieve : ∀ δ : ℝ, 0 < δ → ∃ (Θs : ℕ → Set Θ) (c C : ℝ),
      0 < c ∧ 0 ≤ C ∧ (∀ n, MeasurableSet (Θs n)) ∧
      (∀ᶠ n : ℕ in atTop, π₀.real (Θs n)ᶜ ≤ Real.exp (-c * (n : ℝ))) ∧
      (∀ᶠ n : ℕ in atTop, ∃ (m : ℕ) (θs : Fin m → Θ), (m : ℝ) ≤ C * Real.exp (δ ^ 2 * (n : ℝ)) ∧
        Θs n ⊆ ⋃ j : Fin m, {θ : Θ | densityHellingerDist (f θ) (f (θs j)) ≤ δ})) :
    IsHellingerConsistentAt f π₀ θ_star := by
  classical
  rw [isHellingerConsistentAt_iff]; intro ε hε
  set δ : ℝ := ε / 4; have hδ : 0 < δ := by positivity
  obtain ⟨Θs, c, C, hc, hC, hΘm, htail, hcov⟩ := hsieve δ hδ
  set S : Set Θ := {θ : Θ | ε ≤ densityHellingerDist (f θ) (f θ_star)}
  have hS_meas := hf.measurableSet_le_densityHellingerDist (hf.isLebesgueDensity θ_star) ε
  let S₁ : ℕ → Set Θ := fun n ↦ Θs n ∩ S; let S₂ : ℕ → Set Θ := fun n ↦ (Θs n)ᶜ ∩ S
  have hcov_nn : ∀ᶠ n : ℕ in atTop,
      ∫⁻ ω, (likelihoodRatioSetLIntegral f π₀ θ_star (S₁ n) n ω) ^ (1 / 2 : ℝ)
        ∂(iidSampleMeasure f θ_star) ≤ ENNReal.ofReal (C * Real.exp (-δ ^ 2 * (n : ℝ))) := by
    filter_upwards [hcov] with n ⟨m, θs, hm_le, hm_cov⟩; let B : Fin m → Set Θ :=
      fun j ↦ trimBall {θ : Θ | densityHellingerDist (f θ) (f (θs j)) ≤ δ} (S₁ n)
    have hS₁_sub : S₁ n ⊆ ⋃ j : Fin m, B j := fun θ hθ ↦ by
      obtain ⟨j, hj⟩ := Set.mem_iUnion.mp (hm_cov hθ.1); exact Set.mem_iUnion.mpr ⟨j, by
        dsimp only [B, trimBall]; rw [ite_eq_left ⟨θ, hj, hθ⟩]; exact ⟨hj, hθ⟩⟩
    have hj_le : ∀ j : Fin m,
        ∫⁻ ω, (likelihoodRatioSetLIntegral f π₀ θ_star (B j) n ω) ^ (1 / 2 : ℝ)
          ∂(iidSampleMeasure f θ_star) ≤ ENNReal.ofReal (Real.exp (-2 * δ ^ 2 * (n : ℝ))) :=
      fun j ↦ (lintegral_rpow_half_trimBall_le (π₀ := π₀) hf hδ
        (measurableSet_le (hf.measurable_densityHellingerDist_left
          (hf.isLebesgueDensity (θs j))) measurable_const) ((hΘm n).inter hS_meas) Subset.rfl
        (fun _ h ↦ by dsimp [δ]; linarith [show ε ≤ _ from h.2]) n).trans (by
          simpa using mul_le_mul_right ((ENNReal.rpow_le_rpow
            ((measure_mono (Set.subset_univ _)).trans_eq measure_univ) (by positivity)).trans_eq
            (ENNReal.one_rpow _)) _)
    calc ∫⁻ ω, (likelihoodRatioSetLIntegral f π₀ θ_star (S₁ n) n ω) ^ (1 / 2 : ℝ)
          ∂(iidSampleMeasure f θ_star)
        ≤ ∫⁻ ω, ∑ j : Fin m, (likelihoodRatioSetLIntegral f π₀ θ_star (B j) n ω) ^ (1 / 2 : ℝ)
            ∂(iidSampleMeasure f θ_star) := lintegral_mono fun ω ↦
          (ENNReal.rpow_le_rpow (((lintegral_mono_set hS₁_sub).trans
            (lintegral_iUnion_le _ _)).trans_eq (tsum_fintype _)) (by positivity)).trans
            (ennreal_rpow_half_sum_le Finset.univ _)
      _ = ∑ j : Fin m, ∫⁻ ω, (likelihoodRatioSetLIntegral f π₀ θ_star (B j) n ω) ^ (1 / 2 : ℝ)
            ∂(iidSampleMeasure f θ_star) := lintegral_finsetSum Finset.univ fun j _ ↦
          (measurable_likelihoodRatioSetLIntegral hf π₀ θ_star (B j) n).pow_const (1 / 2 : ℝ)
      _ ≤ (m : ℝ≥0∞) * ENNReal.ofReal (Real.exp (-2 * δ ^ 2 * (n : ℝ))) := by
          have hsum := Finset.sum_le_sum (s := Finset.univ) fun j _ ↦ hj_le j
          simpa [Finset.sum_const, Finset.card_univ, Fintype.card_fin] using hsum
      _ ≤ ENNReal.ofReal (C * Real.exp (δ ^ 2 * (n : ℝ))) *
            ENNReal.ofReal (Real.exp (-2 * δ ^ 2 * (n : ℝ))) := mul_le_mul_left
          (by simpa [ENNReal.ofReal_natCast] using ENNReal.ofReal_le_ofReal hm_le) _
      _ = ENNReal.ofReal (C * Real.exp (-δ ^ 2 * (n : ℝ))) := by
          rw [← ENNReal.ofReal_mul (mul_nonneg hC (Real.exp_nonneg _)), mul_assoc, ← Real.exp_add,
            show δ ^ 2 * (n : ℝ) + -2 * δ ^ 2 * (n : ℝ) = -δ ^ 2 * (n : ℝ) by ring]
  have hS₁_tendsto := ae_eventually_posteriorMeasure_lt_of_setLIntegral_lt hf hkls
    (fun n ↦ (hΘm n).inter hS_meas) (by positivity : 0 < δ ^ 2 / 2)
    (ae_eventually_setLIntegral_lt_of_markov hf θ_star S₁ hC (sq_pos_of_pos hδ) (1 / 2 : ℝ)
      (Or.inr rfl) hcov_nn)
  have hS₂_expect : ∀ᶠ n : ℕ in atTop,
      ∫⁻ ω, (likelihoodRatioSetLIntegral f π₀ θ_star (S₂ n) n ω) ^ (1 : ℝ)
        ∂(iidSampleMeasure f θ_star) ≤ ENNReal.ofReal (1 * Real.exp (-c * (n : ℝ))) := by
    filter_upwards [htail] with n hn; simp_rw [ENNReal.rpow_one]
    exact (lintegral_likelihoodRatioSetLIntegral_le_prior hf π₀ θ_star (S₂ n) n).trans
      ((measure_mono Set.inter_subset_left).trans
        ((ofReal_measureReal (μ := π₀) (s := (Θs n)ᶜ)).symm.trans_le
          (ENNReal.ofReal_le_ofReal (by simpa using hn))))
  have hS₂_tendsto := ae_eventually_posteriorMeasure_lt_of_setLIntegral_lt hf hkls
    (fun n ↦ (hΘm n).compl.inter hS_meas) (half_pos hc)
    (ae_eventually_setLIntegral_lt_of_markov hf θ_star S₂ zero_le_one hc (1 : ℝ) (Or.inl rfl)
      hS₂_expect)
  filter_upwards [hS₁_tendsto, hS₂_tendsto] with ω hω₁ hω₂
  let _ := fun n ↦ hf.isProbabilityMeasure_posteriorMeasure π₀ n ω
  exact tendsto_measureReal_of_subset_union (fun n ↦ posteriorMeasure f π₀ n ω)
    (fun n θ hθ ↦ by by_cases hθn : θ ∈ Θs n; exacts [Or.inl ⟨hθn, hθ⟩, Or.inr ⟨hθn, hθ⟩])
    hω₁ hω₂

/-! ### 3. Propositions 3 and 4: Ghosal–van der Vaart sieve and Walker (2004) tails -/

/-- Covering of `[0, θ_bar]` in `CosineParam` by at most `m` closed Hellinger `δ`-balls with
`(m : ℝ) ≤ θ_bar / δ + 1`. -/
theorem exists_hellinger_cover_cosineDensity_Iic {δ θ_bar : ℝ} (hδ : 0 < δ) (hθ : 0 ≤ θ_bar) :
    ∃ (m : ℕ) (θs : Fin m → CosineParam), (m : ℝ) ≤ θ_bar / δ + 1 ∧
      {θ : CosineParam | (θ : ℝ) ≤ θ_bar} ⊆
        ⋃ j : Fin m, {θ : CosineParam |
          densityHellingerDist (cosineDensity θ) (cosineDensity (θs j)) ≤ δ} := by
  set m : ℕ := Nat.floor (θ_bar / (2 * δ)) + 1; let θs : Fin m → CosineParam := fun j ↦
    ⟨(2 * (j : ℝ) + 1) * δ, mul_nonneg (by positivity) hδ.le⟩
  refine ⟨m, θs, ?_, fun θ hθ_le ↦ ?_⟩
  · have hm1 : ((Nat.floor (θ_bar / (2 * δ)) : ℕ) : ℝ) ≤ θ_bar / (2 * δ) :=
      Nat.floor_le (div_nonneg hθ (by positivity))
    have hm2 : θ_bar / (2 * δ) ≤ θ_bar / δ := div_le_div_of_nonneg_left hθ hδ (by linarith)
    dsimp only [m]; push_cast; linarith
  · set k : ℕ := Nat.floor ((θ : ℝ) / (2 * δ))
    have hk_lt_m : k < m := Nat.lt_succ_of_le (Nat.floor_mono
      (div_le_div_of_nonneg_right hθ_le (by positivity)))
    have h1 := (le_div_iff₀ (by positivity : 0 < 2 * δ)).mp
      (Nat.floor_le (div_nonneg θ.2 (by positivity)))
    have h2 := (div_lt_iff₀ (by positivity : 0 < 2 * δ)).mp
      (Nat.lt_floor_add_one ((θ : ℝ) / (2 * δ)))
    exact Set.mem_iUnion.mpr ⟨⟨k, hk_lt_m⟩,
      (densityHellingerDist_cosineDensity_le θ (θs ⟨k, hk_lt_m⟩)).trans
        ((min_le_right _ _).trans (abs_le.mpr
          ⟨by dsimp [θs]; linarith, by dsimp [θs]; linarith⟩))⟩

/-- **Proposition 3 (`pro:G-VdV_consistency`)**: if `⟨0, le_rfl⟩` lies in the Kullback–Leibler
support of `π₀` and the prior tail satisfies `1 - Π(θ) ≤ exp (-φ (ln θ))` eventually as `θ → ∞`
for some function `φ : ℝ → ℝ` with `φ(t) / t → ∞` as `t → ∞`, then the posterior is parameter
consistent (and hence Hellinger consistent) at `θ_⋆ = 0`. -/
theorem isPosteriorConsistentAt_cosineDensity_zero_of_superlinear_log_tail
    {π₀ : Measure CosineParam} [IsProbabilityMeasure π₀]
    (hkls : IsInKLS cosineDensity π₀ ⟨0, le_rfl⟩) {φ : ℝ → ℝ}
    (hφ_super : Tendsto (fun t ↦ φ t / t) atTop atTop)
    (htail : ∀ᶠ θ : ℝ in atTop,
      π₀.real {ϑ : CosineParam | θ < (ϑ : ℝ)} ≤ Real.exp (-φ (Real.log θ))) :
    IsPosteriorConsistentAt cosineDensity π₀ ⟨0, le_rfl⟩ := by
  rw [isDensityModel_cosineDensity.isPosteriorConsistentAt_iff_isHellingerConsistentAt π₀
    isMetricHellingerEquiv_cosineDensity]
  refine isHellingerConsistentAt_of_hellinger_sieve isDensityModel_cosineDensity hkls
    fun δ hδ ↦ ?_
  let θ_bar : ℕ → ℝ := fun n ↦ δ * Real.exp (δ ^ 2 * (n : ℝ))
  let Θs : ℕ → Set CosineParam := fun n ↦ {θ : CosineParam | (θ : ℝ) ≤ θ_bar n}
  refine ⟨Θs, δ ^ 2, 2, sq_pos_of_pos hδ, zero_le_two, fun _ ↦
    measurableSet_le measurable_subtype_coe measurable_const, ?_, ?_⟩
  · have h_tend_bar : Tendsto θ_bar atTop atTop :=
      (Real.tendsto_exp_atTop.comp
        (tendsto_natCast_atTop_atTop.const_mul_atTop (sq_pos_of_pos hδ))).const_mul_atTop hδ
    have h_ev_log_tend : Tendsto (fun n ↦ Real.log (θ_bar n)) atTop atTop :=
      Real.tendsto_log_atTop.comp h_tend_bar
    filter_upwards [h_tend_bar.eventually htail,
      h_ev_log_tend.eventually (hφ_super.eventually_ge_atTop 2),
      eventually_ge_atTop (Nat.ceil (-Real.log δ / (δ ^ 2 / 2)) + 1),
      h_ev_log_tend.eventually_gt_atTop 0] with n hntail hnratio hn hlog_pos
    have hlog_eq : Real.log (θ_bar n) = Real.log δ + δ ^ 2 * (n : ℝ) := by
      dsimp only [θ_bar]; rw [Real.log_mul hδ.ne' (Real.exp_pos _).ne', Real.log_exp]
    have hn_ge : -Real.log δ / (δ ^ 2 / 2) ≤ (n : ℝ) :=
      (Nat.le_ceil _).trans (Nat.cast_le.mpr (by omega))
    have h_log_ge : δ ^ 2 / 2 * (n : ℝ) ≤ Real.log (θ_bar n) := by
      linarith [(div_le_iff₀ (by positivity : 0 < δ ^ 2 / 2)).mp hn_ge]
    have hφ_ge : δ ^ 2 * (n : ℝ) ≤ φ (Real.log (θ_bar n)) := by
      linarith [(le_div_iff₀ hlog_pos).mp hnratio]
    rw [show (Θs n)ᶜ = {ϑ : CosineParam | θ_bar n < (ϑ : ℝ)} by ext ϑ; simp [Θs]]
    exact hntail.trans (Real.exp_le_exp.mpr (by linarith))
  · filter_upwards [eventually_ge_atTop 1] with n _
    obtain ⟨m, θs, hm_le, hcov⟩ := exists_hellinger_cover_cosineDensity_Iic hδ
      (mul_nonneg hδ.le (Real.exp_pos _).le : 0 ≤ θ_bar n)
    refine ⟨m, θs, ?_, hcov⟩
    rw [show θ_bar n / δ = Real.exp (δ ^ 2 * (n : ℝ)) by dsimp only [θ_bar]; field_simp [hδ.ne']]
      at hm_le
    linarith [Real.one_le_exp (mul_nonneg (sq_nonneg δ) (Nat.cast_nonneg n))]

/-- Convergence of the logarithmic critical series `∑' k, 1 / (k * (ln (2kδ)) ^ (1 + β / 2))`
shifted past `k₀` with `1 < 2 * k₀ * δ`, proved via Mathlib's Cauchy condensation test
`summable_condensed_iff_of_eventually_nonneg` and `Real.summable_one_div_nat_rpow`. -/
theorem summable_one_div_mul_log_rpow {δ β : ℝ} (hδ : 0 < δ) (hβ : 0 < β) (k₀ : ℕ)
    (hk₀ : 1 < 2 * (k₀ : ℝ) * δ) : Summable (fun j : ℕ ↦
      1 / (((j + k₀ : ℕ) : ℝ) * Real.log (2 * ((j + k₀ : ℕ) : ℝ) * δ) ^ (1 + β / 2))) := by
  have hk₀_pos : 0 < k₀ := by
    by_contra h0; have hk0 := Nat.eq_zero_of_not_pos h0; subst hk0; norm_num at hk₀
  let f : ℕ → ℝ := fun k ↦
    if k₀ ≤ k then 1 / ((k : ℝ) * Real.log (2 * (k : ℝ) * δ) ^ (1 + β / 2)) else 0
  have hcongr : (fun j : ℕ ↦ f (j + k₀)) = (fun j : ℕ ↦
      1 / (((j + k₀ : ℕ) : ℝ) * Real.log (2 * ((j + k₀ : ℕ) : ℝ) * δ) ^ (1 + β / 2))) :=
    funext fun j ↦ by dsimp only [f]; rw [ite_eq_left (Nat.le_add_left k₀ j)]
  rw [← hcongr, summable_nat_add_iff k₀]
  have h_log_gt : ∀ k : ℕ, k₀ ≤ k → 0 < Real.log (2 * (k : ℝ) * δ) := fun k hk ↦
    Real.log_pos (hk₀.trans_le (by have : (k₀ : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hk; nlinarith))
  have h_f_nn : ∀ k : ℕ, 0 ≤ f k := fun k ↦ by
    dsimp only [f]; split_ifs with hk
    · have : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (hk₀_pos.trans_le hk)
      have := h_log_gt k hk; positivity
    · exact le_rfl
  have h_mono : ∀ᶠ k in atTop, f (k + 1) ≤ f k := by
    filter_upwards [eventually_ge_atTop k₀] with k hk
    dsimp only [f]; rw [ite_eq_left hk, ite_eq_left (hk.trans (Nat.le_succ k))]
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (hk₀_pos.trans_le hk)
    have hlog_k := h_log_gt k hk
    have hkle : (k : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ k
    have hlog_le := Real.log_le_log (by nlinarith)
      (show 2 * (k : ℝ) * δ ≤ 2 * ((k + 1 : ℕ) : ℝ) * δ by nlinarith)
    exact one_div_le_one_div_of_le (mul_pos hk_pos (Real.rpow_pos_of_pos hlog_k _))
      (mul_le_mul hkle (Real.rpow_le_rpow hlog_k.le hlog_le (by positivity))
        (Real.rpow_pos_of_pos hlog_k _).le (by positivity))
  rw [← summable_condensed_iff_of_eventually_nonneg (Eventually.of_forall h_f_nn) h_mono]
  obtain ⟨m₁, hm₁⟩ := exists_nat_gt (2 * |Real.log (2 * δ)| / Real.log 2)
  set M : ℕ := max k₀ m₁ + 1; have h2M : k₀ ≤ 2 ^ M := (le_max_left k₀ m₁).trans
    ((Nat.lt_two_pow_self.le).trans (Nat.pow_le_pow_right zero_lt_two (Nat.le_succ _)))
  refine (summable_nat_add_iff M).mp (Summable.of_nonneg_of_le
    (fun m ↦ mul_nonneg (by positivity) (h_f_nn _)) (fun m ↦ ?_)
    ((((Real.summable_one_div_nat_rpow (p := 1 + β / 2)).mpr (by linarith)).mul_left
      (1 / (Real.log 2 / 2) ^ (1 + β / 2))).comp_injective (add_left_injective M)))
  have hm_ge : M ≤ m + M := Nat.le_add_left M m
  have h2mM_pos : (0 : ℝ) < (2 : ℝ) ^ (m + M) := by positivity
  dsimp only [f]
  rw [ite_eq_left (h2M.trans (Nat.pow_le_pow_right zero_lt_two hm_ge)), Nat.cast_pow,
    Nat.cast_two, one_div, mul_inv, ← mul_assoc ((2 : ℝ) ^ (m + M)),
    mul_inv_cancel₀ h2mM_pos.ne', one_mul]
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlog_eq : Real.log (2 * (2 : ℝ) ^ (m + M) * δ) =
      ((m + M : ℕ) : ℝ) * Real.log 2 + Real.log (2 * δ) := by
    rw [show 2 * (2 : ℝ) ^ (m + M) * δ = (2 : ℝ) ^ (m + M) * (2 * δ) by ring,
      Real.log_mul h2mM_pos.ne' (by positivity), Real.log_pow]
  have hc_bound : |Real.log (2 * δ)| ≤ ((m + M : ℕ) : ℝ) * Real.log 2 / 2 := by
    have hm₁_lt : (m₁ : ℝ) < ((m + M : ℕ) : ℝ) := by
      exact_mod_cast (Nat.lt_succ_of_le (le_max_right k₀ m₁)).trans_le hm_ge
    have := (div_lt_iff₀ hlog2_pos).mp (hm₁.trans hm₁_lt); linarith
  have hmM_pos : (0 : ℝ) < ((m + M : ℕ) : ℝ) := by exact_mod_cast (Nat.succ_pos _).trans_le hm_ge
  have hpow_le : ((m + M : ℕ) : ℝ) ^ (1 + β / 2) * (Real.log 2 / 2) ^ (1 + β / 2) ≤
      Real.log (2 * (2 : ℝ) ^ (m + M) * δ) ^ (1 + β / 2) := by
    rw [← Real.mul_rpow hmM_pos.le (by positivity)]
    exact Real.rpow_le_rpow (mul_nonneg hmM_pos.le (by positivity))
      (by rw [hlog_eq]; linarith [(abs_le.mp hc_bound).1]) (by positivity)
  refine (inv_anti₀ (mul_pos (Real.rpow_pos_of_pos hmM_pos _)
    (Real.rpow_pos_of_pos (half_pos hlog2_pos) _)) hpow_le).trans_eq ?_
  simp only [Function.comp_apply, one_div, mul_inv, mul_comm]

/-- **Proposition 4 (`pro:consistency_walker2004`)**: if `π₀ = cosinePriorWithDensity dens`
satisfies `0 ∈ KLS(Π)` and `dens` is decreasing on `[M₀, ∞)` (`1 < M₀`) with tail
`dens(θ) ≤ C / (θ ^ 2 * (ln θ) ^ (2 + β))` for some `β, C > 0`, then the posterior is parameter
consistent (and hence Hellinger consistent) at `θ_⋆ = 0`. -/
theorem isPosteriorConsistentAt_cosineDensity_zero_of_walker2004
    {π₀ : Measure CosineParam} [IsProbabilityMeasure π₀] {dens : ℝ → ℝ}
    (hπ₀ : π₀ = cosinePriorWithDensity dens) (hkls : IsInKLS cosineDensity π₀ ⟨0, le_rfl⟩)
    {β C M₀ : ℝ} (hβ : 0 < β) (hC : 0 < C) (hM₀ : 1 < M₀) (hdec : AntitoneOn dens (Set.Ici M₀))
    (htail : ∀ θ ≥ M₀, dens θ ≤ C / (θ ^ 2 * Real.log θ ^ (2 + β))) :
    IsPosteriorConsistentAt cosineDensity π₀ ⟨0, le_rfl⟩ := by
  rw [isDensityModel_cosineDensity.isPosteriorConsistentAt_iff_isHellingerConsistentAt π₀
    isMetricHellingerEquiv_cosineDensity]
  refine isHellingerConsistentAt_of_sqrt_prior_summable isDensityModel_cosineDensity hkls
    fun δ hδ ↦ ?_
  let θs : ℕ → CosineParam := fun k ↦ ⟨(1 + 2 * (k : ℝ)) * δ, mul_nonneg (by positivity) hδ.le⟩
  let As : ℕ → Set CosineParam := fun k ↦
    {θ : CosineParam | 2 * (k : ℝ) * δ ≤ (θ : ℝ) ∧ (θ : ℝ) ≤ (2 * (k : ℝ) + 2) * δ}
  refine ⟨θs, As, fun _ ↦ measurableSet_Icc_cosineParam _ _,
    fun k θ hθ ↦ (densityHellingerDist_cosineDensity_le θ (θs k)).trans
      ((min_le_right _ _).trans (abs_le.mpr ⟨by dsimp [θs, As] at hθ ⊢; linarith [hθ.1],
        by dsimp [θs, As] at hθ ⊢; linarith [hθ.2]⟩)),
    fun θ _ ↦ by
      set k : ℕ := Nat.floor ((θ : ℝ) / (2 * δ))
      have h1 := (le_div_iff₀ (by positivity : 0 < 2 * δ)).mp
        (Nat.floor_le (div_nonneg θ.2 (by positivity)))
      have h2 := (div_lt_iff₀ (by positivity : 0 < 2 * δ)).mp
        (Nat.lt_floor_add_one ((θ : ℝ) / (2 * δ)))
      exact Set.mem_iUnion.mpr ⟨k, by linarith, by linarith⟩, ?_⟩
  obtain ⟨k₀, hk₀⟩ := exists_nat_gt (M₀ / (2 * δ))
  have hk₀_cond : 1 < 2 * (k₀ : ℝ) * δ := by
    have := (div_lt_iff₀ (by positivity : 0 < 2 * δ)).mp hk₀; linarith
  refine (summable_nat_add_iff k₀).mp (Summable.of_nonneg_of_le (fun _ ↦ Real.sqrt_nonneg _)
    (fun j ↦ ?_) ((summable_one_div_mul_log_rpow hδ hβ k₀ hk₀_cond).mul_left √(C / (2 * δ))))
  set t0 : ℝ := 2 * ((j + k₀ : ℕ) : ℝ) * δ; set t1 : ℝ := (2 * ((j + k₀ : ℕ) : ℝ) + 2) * δ
  have ht0_M₀ : M₀ ≤ t0 := by
    have := (div_lt_iff₀ (by positivity : 0 < 2 * δ)).mp
      (hk₀.trans_le (Nat.cast_le.mpr (Nat.le_add_left k₀ j)))
    dsimp only [t0]; linarith
  have ht0_gt1 : 1 < t0 := hM₀.trans_le ht0_M₀
  have hlog_pos : 0 < Real.log t0 := Real.log_pos ht0_gt1; have h_enn_le : π₀ (As (j + k₀)) ≤
      ENNReal.ofReal (2 * δ * (C / (t0 ^ 2 * Real.log t0 ^ (2 + β)))) := by
    rw [hπ₀, cosinePriorWithDensity_Icc dens (zero_le_one.trans ht0_gt1.le)]
    refine (setLIntegral_mono' measurableSet_Icc fun _ ht ↦ ENNReal.ofReal_le_ofReal
      ((hdec ht0_M₀ (ht0_M₀.trans ht.1) ht.1).trans (htail t0 ht0_M₀))).trans_eq ?_
    rw [setLIntegral_const, Real.volume_Icc,
      show t1 - t0 = 2 * δ by dsimp [t0, t1]; push_cast; ring, mul_comm,
      ← ENNReal.ofReal_mul (by positivity)]
  have h_meas_le : π₀.real (As (j + k₀)) ≤ 2 * δ * (C / (t0 ^ 2 * Real.log t0 ^ (2 + β))) := by
    have htr := ENNReal.toReal_mono ENNReal.ofReal_ne_top h_enn_le
    rwa [← measureReal_def, ENNReal.toReal_ofReal (by positivity)] at htr
  have hj_pos : (0 : ℝ) < ((j + k₀ : ℕ) : ℝ) := by
    by_contra h0
    have heq : ((j + k₀ : ℕ) : ℝ) = 0 := le_antisymm (not_lt.mp h0) (Nat.cast_nonneg _)
    dsimp only [t0] at ht0_gt1; rw [heq, mul_zero, zero_mul] at ht0_gt1; linarith
  have h_eq_sq : 2 * δ * (C / (t0 ^ 2 * Real.log t0 ^ (2 + β))) =
      (√(C / (2 * δ)) * (1 / (((j + k₀ : ℕ) : ℝ) * Real.log t0 ^ (1 + β / 2)))) ^ 2 := by
    have ht0_sq : t0 ^ 2 = 4 * δ ^ 2 * ((j + k₀ : ℕ) : ℝ) ^ 2 := by dsimp only [t0]; ring
    have hpow_add : Real.log t0 ^ (2 + β) = (Real.log t0 ^ (1 + β / 2)) ^ 2 := by
      rw [← Real.rpow_two (Real.log t0 ^ (1 + β / 2)), ← Real.rpow_mul hlog_pos.le,
        show (1 + β / 2) * 2 = 2 + β by ring]
    rw [ht0_sq, hpow_add, mul_pow, Real.sq_sqrt (by positivity)]
    field_simp [hδ.ne', hj_pos.ne', (Real.rpow_pos_of_pos hlog_pos (1 + β / 2)).ne']; ring
  exact (Real.sqrt_le_sqrt (h_meas_le.trans_eq h_eq_sq)).trans_eq
    (Real.sqrt_sq (mul_nonneg (Real.sqrt_nonneg _) (by positivity)))

end Papers.arxiv_2504_11360
