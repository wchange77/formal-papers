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

public import Papers.arxiv_2504_11360.Defs

import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Moments.SubGaussian
import Mathlib.Probability.StrongLaw

/-!
# Schwartz's Theorem, Sequential Identifiability Consistency, and the Walker–Hjort Condition

This module establishes the core asymptotic Bayesian consistency theorems for parametric density
estimation on `ℝ` under standard Lean axioms: Barron's Kullback–Leibler marginal likelihood
denominator lower bound, Schwartz's weak posterior consistency theorem without topological
restrictions on the parameter space, parameter and predictive density consistency under sequential
identifiability, and Hellinger posterior consistency under the Walker–Hjort maximum likelihood
growth condition.

## Main declarations

* `Papers.arxiv_2504_11360.IsDensityModel.measurable_densityKL_right`: measurability of the
  right-argument Kullback–Leibler divergence `θ ↦ densityKL (f θ_star) (f θ)`.
* `Papers.arxiv_2504_11360.ae_forall_pos_true_density`,
  `Papers.arxiv_2504_11360.ae_eventually_integral_likelihoodRatio_gt_exp_neg`,
  `Papers.arxiv_2504_11360.ae_eventually_posteriorMarginalENNReal_gt_exp_neg`: almost-sure
  positivity of the true density along infinite i.i.d. samples and Barron's exponential lower bound
  for the Bayesian marginal likelihood under Kullback–Leibler prior support.
* `Papers.arxiv_2504_11360.schwartz_weak_consistency`: Schwartz's weak posterior consistency
  theorem in the Lévy–Prokhorov metric under `IsInKLS f π₀ θ_star`.
* `Papers.arxiv_2504_11360.isPosteriorConsistentAt_of_isSeqIdentifiableAt`,
  `Papers.arxiv_2504_11360.tendsto_posteriorPredictiveDensity_of_isHellingerConsistentAt`,
  `Papers.arxiv_2504_11360.general_parametric_consistency`: posterior parameter consistency and
  Hellinger consistency of the posterior predictive density under sequential identifiability.
* `Papers.arxiv_2504_11360.ae_eventually_integral_sqrt_likelihoodRatio_lt`,
  `Papers.arxiv_2504_11360.walker_hjort_condition_iff`,
  `Papers.arxiv_2504_11360.isHellingerConsistentAt_of_walkerHjort`: exponential decay of the
  integrated root-likelihood ratio on Hellinger complements and Hellinger consistency under the
  Walker–Hjort condition.

## Source correspondence

* `arxiv.tex`:
  Section 3.1,
  Section 4,
  Supplementary Material (`Proof of Theorem~\ref{thm:general_parametric_consistency}` and
  `\label{eq:our_denominator}`–`\label{eq:walkerhjort_numerator}`).

## Formalization Notes

None.
-/

public section

open Filter InformationTheory MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2504_11360

/-! ### 1. Measurability of divergences, true likelihood positivity, and KL denominator bound -/

private lemma ae_pos_self_of_isLebesgueDensity {g : ℝ → ℝ} (hg : IsLebesgueDensity g) :
    ∀ᵐ x ∂(densityMeasure g), 0 < g x := by
  have hS : MeasurableSet {x : ℝ | g x ≤ 0} := measurableSet_le hg.measurable measurable_const
  have hnull : densityMeasure g {x : ℝ | g x ≤ 0} = 0 := by
    rw [densityMeasure_apply g hS, lintegral_eq_zero_iff hg.measurable.ennreal_ofReal]
    filter_upwards [ae_restrict_mem hS] with x hx using ENNReal.ofReal_eq_zero.mpr hx
  rw [ae_iff]
  convert hnull using 2; ext x; simp

private lemma integrable_sqrt_mul {f g : ℝ → ℝ}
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

private lemma iidSampleMeasure_map_eval {Θ : Type*} {f : Θ → ℝ → ℝ} {θ : Θ}
    (hg : IsLebesgueDensity (f θ)) (i : ℕ) :
    (iidSampleMeasure f θ).map (fun ω : ℕ → ℝ ↦ ω i) = densityMeasure (f θ) := by
  let _ : IsProbabilityMeasure (densityMeasure (f θ)) := hg.isProbabilityMeasure_densityMeasure
  let _ : ∀ _ : ℕ, IsProbabilityMeasure (densityMeasure (f θ)) := fun _ ↦ inferInstance
  rw [iidSampleMeasure_def]
  exact Measure.infinitePi_map_eval (fun _ : ℕ ↦ densityMeasure (f θ)) i

private lemma iIndepFun_iidSampleMeasure {Θ α : Type*} [MeasurableSpace α]
    {f : Θ → ℝ → ℝ} {θ : Θ} (hg : IsLebesgueDensity (f θ)) {g : ℝ → α} (hg_meas : Measurable g) :
    iIndepFun (fun i (ω : ℕ → ℝ) ↦ g (ω i)) (iidSampleMeasure f θ) := by
  let _ : IsProbabilityMeasure (densityMeasure (f θ)) := hg.isProbabilityMeasure_densityMeasure
  let _ : ∀ _ : ℕ, IsProbabilityMeasure (densityMeasure (f θ)) := fun _ ↦ inferInstance
  rw [iidSampleMeasure_def]
  exact iIndepFun_infinitePi (P := fun _ : ℕ ↦ densityMeasure (f θ)) fun _ ↦ hg_meas

private lemma ae_forall_coord_of_ae_densityMeasure {Θ : Type*} {f : Θ → ℝ → ℝ} {θ : Θ}
    (hg : IsLebesgueDensity (f θ)) {P : ℝ → Prop} (hPm : MeasurableSet {x : ℝ | P x})
    (hae : ∀ᵐ x ∂(densityMeasure (f θ)), P x) :
    ∀ᵐ ω ∂(iidSampleMeasure f θ), ∀ i : ℕ, P (ω i) := by
  rw [ae_all_iff]
  intro i
  exact (ae_map_iff (measurable_pi_apply i).aemeasurable hPm).mp
    ((iidSampleMeasure_map_eval hg i).symm ▸ hae)

private lemma sampleLikelihood_nonneg {Θ : Type*} [MeasurableSpace Θ] {f : Θ → ℝ → ℝ}
    (hf : IsDensityModel f) (n : ℕ) (ω : ℕ → ℝ) (θ : Θ) :
    0 ≤ sampleLikelihood f n ω θ := by
  rw [sampleLikelihood_apply]
  exact Finset.prod_nonneg fun i _ ↦ (hf.isLebesgueDensity θ).nonneg (ω i)

private lemma sampleLikelihood_pos_of_forall {Θ : Type*} {f : Θ → ℝ → ℝ}
    (n : ℕ) {ω : ℕ → ℝ} {θ : Θ} (h : ∀ i : ℕ, 0 < f θ (ω i)) :
    0 < sampleLikelihood f n ω θ := by
  rw [sampleLikelihood_apply]
  exact Finset.prod_pos fun i _ ↦ h i

private lemma integrable_sampleLikelihood_of_marginal_ne_top {Θ : Type*} [MeasurableSpace Θ]
    {f : Θ → ℝ → ℝ} (hf : IsDensityModel f) {π₀ : Measure Θ} {n : ℕ} {ω : ℕ → ℝ}
    (hZ : posteriorMarginalENNReal f π₀ n ω ≠ ⊤) :
    Integrable (sampleLikelihood f n ω) π₀ := by
  refine ⟨(hf.measurable_sampleLikelihood n ω).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ (sampleLikelihood_nonneg hf n ω))]
  simp_rw [← hf.sampleLikelihoodENNReal_eq_ofReal]
  rw [← posteriorMarginalENNReal_def]
  exact hZ.lt_top

private lemma tendsto_exp_neg_mul_nat {α : ℝ} (hα : 0 < α) :
    Tendsto (fun n : ℕ ↦ Real.exp (-α * (n : ℝ))) atTop (𝓝 0) := by
  have h1 : Tendsto (fun n : ℕ ↦ (Real.exp (-α)) ^ n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (Real.exp_nonneg _)
      (Real.exp_lt_one_iff.mpr (by linarith))
  refine h1.congr fun n ↦ ?_
  rw [← Real.exp_nat_mul]; congr 1; ring

private lemma tsum_ofReal_exp_neg_mul_lt_top {α : ℝ} (hα : 0 < α) :
    (∑' n : ℕ, ENNReal.ofReal (Real.exp (-α * (n : ℝ)))) < ⊤ := by
  set r : ℝ≥0∞ := ENNReal.ofReal (Real.exp (-α))
  have hr_lt : r < 1 := by
    rw [← ENNReal.ofReal_one]
    exact (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mpr (Real.exp_lt_one_iff.mpr (by linarith))
  have hcongr : ∀ n : ℕ, ENNReal.ofReal (Real.exp (-α * (n : ℝ))) = r ^ n := fun n ↦ by
    dsimp [r]; rw [← ENNReal.ofReal_pow (Real.exp_nonneg _), ← Real.exp_nat_mul]; congr 2; ring
  simp_rw [hcongr]; rw [ENNReal.tsum_geometric]
  exact ENNReal.inv_lt_top.mpr (tsub_pos_iff_lt.mpr hr_lt)

/-- For any parametric density model `f` and reference parameter `θ_star`, the Kullback–Leibler
divergence `θ ↦ densityKL (f θ_star) (f θ)` is measurable on `Θ`. -/
theorem IsDensityModel.measurable_densityKL_right {Θ : Type*} [MeasurableSpace Θ]
    {f : Θ → ℝ → ℝ} (hf : IsDensityModel f) (θ_star : Θ) :
    Measurable (fun θ ↦ densityKL (f θ_star) (f θ)) := by
  have hg₀ : IsLebesgueDensity (f θ_star) := hf.isLebesgueDensity θ_star
  let Z : Set (Θ × ℝ) := {p : Θ × ℝ | f p.1 p.2 ≤ 0}
  have hZ_meas : MeasurableSet Z := measurableSet_le hf.measurable_uncurry measurable_const
  let M₁ : Θ → ℝ≥0∞ :=
    fun θ ↦ ∫⁻ x, Z.indicator (fun p ↦ ENNReal.ofReal (f θ_star p.2)) (θ, x) ∂volume
  have hM₁_meas : Measurable M₁ :=
    (((hg₀.measurable.comp measurable_snd).ennreal_ofReal).indicator hZ_meas).lintegral_prod_right'
  let ψ : Θ × ℝ → ℝ := fun p ↦ f θ_star p.2 * Real.log (f θ_star p.2 / f p.1 p.2)
  have hψ_meas : Measurable ψ :=
    (hg₀.measurable.comp measurable_snd).mul
      (((hg₀.measurable.comp measurable_snd).div hf.measurable_uncurry).log)
  let M₂ : Θ → ℝ≥0∞ := fun θ ↦ ∫⁻ x, ‖ψ (θ, x)‖ₑ ∂volume
  have hM₂_meas : Measurable M₂ := hψ_meas.eNorm.lintegral_prod_right'
  let M₃ : Θ → ℝ := fun θ ↦ ∫ x, ψ (θ, x) ∂volume
  have hM₃_meas : Measurable M₃ := hψ_meas.stronglyMeasurable.integral_prod_right.measurable
  set S : Set Θ := {θ : Θ | M₁ θ = 0} ∩ {θ : Θ | M₂ θ < ⊤}
  have hS_meas : MeasurableSet S :=
    (measurableSet_eq_fun hM₁_meas measurable_const).inter
      (measurableSet_lt hM₂_meas measurable_const)
  have h_eq : (fun θ ↦ densityKL (f θ_star) (f θ)) =
      S.piecewise (fun θ ↦ ENNReal.ofReal (M₃ θ)) (fun _ ↦ ⊤) := by
    ext θ
    have hgθ : IsLebesgueDensity (f θ) := hf.isLebesgueDensity θ
    have hSm : MeasurableSet {x : ℝ | f θ x ≤ 0} :=
      measurableSet_le hgθ.measurable measurable_const
    have hM₁_iff : M₁ θ = 0 ↔ ∀ᵐ x ∂volume, 0 < f θ_star x → 0 < f θ x := by
      have h_ind : (fun x ↦ Z.indicator (fun p ↦ ENNReal.ofReal (f θ_star p.2)) (θ, x)) =
          {x : ℝ | f θ x ≤ 0}.indicator (fun x ↦ ENNReal.ofReal (f θ_star x)) := by
        ext x; by_cases hx : f θ x ≤ 0 <;> simp [Z, hx]
      dsimp only [M₁]
      rw [h_ind, lintegral_indicator hSm, lintegral_eq_zero_iff hg₀.measurable.ennreal_ofReal]
      change (∀ᵐ x ∂volume.restrict {x : ℝ | f θ x ≤ 0}, ENNReal.ofReal (f θ_star x) = 0) ↔ _
      rw [ae_restrict_iff' hSm]
      refine eventually_congr (ae_of_all _ fun x ↦ ?_)
      simp only [Set.mem_ofPred_eq, ENNReal.ofReal_eq_zero]
      exact ⟨fun h hpos ↦ lt_of_not_ge fun hle ↦ (h hle).not_gt hpos,
        fun h hle ↦ le_of_not_gt fun hpos ↦ hle.not_gt (h hpos)⟩
    have hM₂_iff : M₂ θ < ⊤ ↔ Integrable (fun x ↦ ψ (θ, x)) volume := by
      have hm : AEStronglyMeasurable (fun x ↦ ψ (θ, x)) volume :=
        (hψ_meas.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
      exact ⟨fun hlt ↦ ⟨hm, hlt⟩, fun hint ↦ hint.2⟩
    by_cases hθS : θ ∈ S
    · rw [Set.piecewise_eq_of_mem _ _ _ hθS]
      exact densityKL_eq_ofReal_integral hg₀ hgθ (hM₁_iff.mp hθS.1) (hM₂_iff.mp hθS.2)
    · rw [Set.piecewise_eq_of_notMem _ _ _ hθS, ← not_lt_top_iff]
      intro hlt
      obtain ⟨_, hpos, hint_df, _, _⟩ := of_densityKL_lt_top hg₀ hgθ hlt
      apply hθS
      refine ⟨hM₁_iff.mpr ?_, hM₂_iff.mpr ?_⟩
      · have hnull : densityMeasure (f θ_star) {x : ℝ | f θ x ≤ 0} = 0 := by
          have heq : {x : ℝ | f θ x ≤ 0} = {x : ℝ | ¬ 0 < f θ x} := by ext x; simp
          rw [heq, ← ae_iff]
          filter_upwards [hpos] with x hx using hx.2
        rw [densityMeasure_apply _ hSm,
          lintegral_eq_zero_iff hg₀.measurable.ennreal_ofReal] at hnull
        have hnull' : ∀ᵐ x ∂volume, x ∈ {x : ℝ | f θ x ≤ 0} →
            ENNReal.ofReal (f θ_star x) = 0 := (ae_restrict_iff' hSm).mp hnull
        filter_upwards [hnull'] with x hx hfx
        by_contra hle
        exact ((ENNReal.ofReal_eq_zero.mp (hx (not_lt.mp hle))).not_gt) hfx
      · rw [densityMeasure_def, integrable_withDensity_iff hg₀.measurable.ennreal_ofReal
          (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)] at hint_df
        refine hint_df.neg.congr (ae_of_all _ fun x ↦ ?_)
        dsimp only [ψ, Pi.neg_apply]
        rw [ENNReal.toReal_ofReal (hg₀.nonneg x), ← inv_div (f θ x) (f θ_star x), Real.log_inv]
        ring
  rw [h_eq]
  exact Measurable.piecewise hS_meas hM₃_meas.ennreal_ofReal measurable_const

/-- For any parametric density model `f` and Lebesgue probability density `g`, the Hellinger
distance `θ ↦ densityHellingerDist (f θ) g` is measurable on `Θ`. -/
theorem IsDensityModel.measurable_densityHellingerDist_left {Θ : Type*} [MeasurableSpace Θ]
    {f : Θ → ℝ → ℝ} (hf : IsDensityModel f) {g : ℝ → ℝ} (hg : IsLebesgueDensity g) :
    Measurable (fun θ ↦ densityHellingerDist (f θ) g) := by
  have hcongr : (fun θ ↦ densityHellingerDist (f θ) g) =
      fun θ ↦ √(2 - 2 * ∫ x, √(f θ x * g x)) := by
    ext θ
    rw [← sq_densityHellingerDist_eq_two_sub_two_integral_sqrt_mul (hf.isLebesgueDensity θ) hg,
      Real.sqrt_sq (densityHellingerDist_nonneg _ _)]
  rw [hcongr]
  exact (stronglyMeasurable_const.sub
    (((hf.measurable_uncurry.mul (hg.measurable.comp measurable_snd)).sqrt).stronglyMeasurable
      |>.integral_prod_right.const_mul 2)).measurable.sqrt

/-- For any parametric density model `f`, Lebesgue density `g`, and threshold `ε : ℝ`, the Hellinger
complement `{θ : Θ | ε ≤ densityHellingerDist (f θ) g}` is measurable. -/
theorem IsDensityModel.measurableSet_le_densityHellingerDist {Θ : Type*} [MeasurableSpace Θ]
    {f : Θ → ℝ → ℝ} (hf : IsDensityModel f) {g : ℝ → ℝ} (hg : IsLebesgueDensity g) (ε : ℝ) :
    MeasurableSet {θ : Θ | ε ≤ densityHellingerDist (f θ) g} :=
  measurableSet_le measurable_const (hf.measurable_densityHellingerDist_left hg)

/-- Under the infinite i.i.d. sample law `iidSampleMeasure f θ_star`, the true density `f θ_star` is
almost surely strictly positive at every sample coordinate `ω i`. -/
theorem ae_forall_pos_true_density {Θ : Type*} [MeasurableSpace Θ]
    {f : Θ → ℝ → ℝ} (hf : IsDensityModel f) (θ_star : Θ) :
    ∀ᵐ ω ∂(iidSampleMeasure f θ_star), ∀ i : ℕ, 0 < f θ_star (ω i) :=
  ae_forall_coord_of_ae_densityMeasure (hf.isLebesgueDensity θ_star)
    (measurableSet_lt measurable_const (hf.measurable_apply θ_star))
    (ae_pos_self_of_isLebesgueDensity (hf.isLebesgueDensity θ_star))

/-- Under `iidSampleMeasure f θ_star`, the true sample likelihood `sampleLikelihood f n ω θ_star` is
almost surely strictly positive for every sample size `n : ℕ`. -/
theorem ae_forall_pos_sampleLikelihood_true {Θ : Type*} [MeasurableSpace Θ]
    {f : Θ → ℝ → ℝ} (hf : IsDensityModel f) (θ_star : Θ) :
    ∀ᵐ ω ∂(iidSampleMeasure f θ_star), ∀ n : ℕ, 0 < sampleLikelihood f n ω θ_star := by
  filter_upwards [ae_forall_pos_true_density hf θ_star] with ω hω n
  exact sampleLikelihood_pos_of_forall n hω

private lemma exp_integral_le_integral_exp {Θ : Type*} [MeasurableSpace Θ] {ν : Measure Θ}
    [IsProbabilityMeasure ν] {S : Θ → ℝ} (hS : Integrable S ν)
    (hexp : Integrable (fun θ ↦ Real.exp (S θ)) ν) :
    Real.exp (∫ θ, S θ ∂ν) ≤ ∫ θ, Real.exp (S θ) ∂ν := by
  set m : ℝ := ∫ θ, S θ ∂ν
  have h_pt : ∀ θ, (1 - m) + S θ ≤ Real.exp (-m) * Real.exp (S θ) := fun θ ↦ by
    rw [← Real.exp_add]
    have h1 := Real.add_one_le_exp (S θ - m)
    have h2 : -m + S θ = S θ - m := by ring
    linarith [h2 ▸ h1]
  have h_int := integral_mono ((integrable_const (1 - m)).fun_add hS)
    (hexp.const_mul (Real.exp (-m))) h_pt
  rw [integral_add (integrable_const (1 - m)) hS, integral_const, probReal_univ,
    smul_eq_mul, one_mul, sub_add_cancel, integral_const_mul] at h_int
  have hmul := mul_le_mul_of_nonneg_left h_int (Real.exp_pos m).le
  rwa [mul_one, ← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul] at hmul

private lemma ae_barron_core {Θ : Type*} [MeasurableSpace Θ] {f : Θ → ℝ → ℝ} (hf : IsDensityModel f)
    {π₀ : Measure Θ} [IsProbabilityMeasure π₀] {θ_star : Θ} (hkls : IsInKLS f π₀ θ_star)
    {d : ℝ} (hd : 0 < d) :
    ∀ᵐ ω ∂(iidSampleMeasure f θ_star),
      (∀ i : ℕ, 0 < f θ_star (ω i)) ∧
      (∀ n : ℕ, posteriorMarginalENNReal f π₀ n ω ≠ 0 ∧ posteriorMarginalENNReal f π₀ n ω ≠ ⊤) ∧
      ∀ᶠ n : ℕ in atTop,
        Real.exp (-d * (n : ℝ)) <
          ∫ θ, (sampleLikelihood f n ω θ / sampleLikelihood f n ω θ_star) ∂π₀ := by
  have hg₀ : IsLebesgueDensity (f θ_star) := hf.isLebesgueDensity θ_star
  let G : Measure ℝ := densityMeasure (f θ_star)
  let _ : IsProbabilityMeasure G := hg₀.isProbabilityMeasure_densityMeasure
  set B : Set Θ := {θ : Θ | densityKL (f θ_star) (f θ) < ENNReal.ofReal (d / 2)}
  have hB_meas : MeasurableSet B :=
    measurableSet_lt (hf.measurable_densityKL_right θ_star) measurable_const
  have hB_pos : 0 < π₀ B := isInKLS_iff.mp hkls (d / 2) (half_pos hd)
  have hB_ne_zero : π₀ B ≠ 0 := hB_pos.ne'
  have hB_ne_top : π₀ B ≠ ⊤ := (measure_lt_top π₀ B).ne
  set ν : Measure Θ := (π₀ B)⁻¹ • π₀.restrict B
  let _ : IsProbabilityMeasure ν := by
    refine ⟨?_⟩
    rw [smul_apply, Measure.restrict_apply MeasurableSet.univ, univ_inter, smul_eq_mul,
      ENNReal.inv_mul_cancel hB_ne_zero hB_ne_top]
  have hν_ae_B : ∀ᵐ θ ∂ν, θ ∈ B := by
    have hcompl : {θ : Θ | θ ∉ B} = Bᶜ := rfl
    rw [ae_iff, hcompl, smul_apply, Measure.restrict_apply hB_meas.compl, compl_inter_self,
      measure_empty, smul_zero]
  -- Step 1: Tonelli for joint positivity of `f θ x` under `G` and `ν`
  let Z : Set (Θ × ℝ) := {p : Θ × ℝ | f p.1 p.2 ≤ 0}
  have hZ_meas : MeasurableSet Z := measurableSet_le hf.measurable_uncurry measurable_const
  let indZ : Θ × ℝ → ℝ≥0∞ := Z.indicator 1
  have hindZ_meas : Measurable indZ := measurable_const.indicator hZ_meas
  have hindZ_swap_meas : Measurable (fun p : ℝ × Θ ↦ indZ (p.2, p.1)) :=
    hindZ_meas.comp measurable_swap
  have h_tonelli_zero : ∫⁻ x, (∫⁻ θ, indZ (θ, x) ∂ν) ∂G = 0 := by
    rw [lintegral_lintegral_swap hindZ_swap_meas.aemeasurable]
    refine (lintegral_eq_zero_iff hindZ_meas.lintegral_prod_right').mpr ?_
    filter_upwards [hν_ae_B] with θ hθB
    obtain ⟨_, hpos, _, _, _⟩ :=
      of_densityKL_lt_top hg₀ (hf.isLebesgueDensity θ) (hθB.trans_le le_top)
    have h_ind : (fun x ↦ indZ (θ, x)) = {x : ℝ | f θ x ≤ 0}.indicator 1 := by
      ext x; by_cases hx : f θ x ≤ 0 <;> simp [indZ, Z, hx]
    have heq : {x : ℝ | f θ x ≤ 0} = {x : ℝ | ¬ 0 < f θ x} := by ext x; simp
    rw [Pi.zero_apply, h_ind,
      lintegral_indicator_one (measurableSet_le (hf.measurable_apply θ) measurable_const),
      heq, ← ae_iff]
    filter_upwards [hpos] with x hx using hx.2
  have hG_ae_ν_pos : ∀ᵐ x ∂G, ∀ᵐ θ ∂ν, 0 < f θ x := by
    have h0 := (lintegral_eq_zero_iff hindZ_swap_meas.lintegral_prod_right').mp h_tonelli_zero
    filter_upwards [h0] with x hx
    have h_ind : (fun θ ↦ indZ (θ, x)) = {θ : Θ | f θ x ≤ 0}.indicator 1 := by
      ext θ; by_cases hθ : f θ x ≤ 0 <;> simp [indZ, Z, hθ]
    rw [Pi.zero_apply, h_ind,
      lintegral_indicator_one (measurableSet_le (hf.measurable_eval x) measurable_const)] at hx
    rw [ae_iff]; convert hx using 2; ext θ; simp
  -- Step 2: Joint integrability of `log (f θ x / f θ_star x)` on `ν.prod G`
  let φ : Θ × ℝ → ℝ := fun p ↦ Real.log (f p.1 p.2 / f θ_star p.2)
  have hφ_meas : Measurable φ :=
    (hf.measurable_uncurry.div (hg₀.measurable.comp measurable_snd)).log
  have hφ_swap_meas : Measurable (fun p : ℝ × Θ ↦ φ (p.2, p.1)) := hφ_meas.comp measurable_swap
  have hφ_enorm_lt : ∫⁻ p, ‖φ p‖ₑ ∂(ν.prod G) < ⊤ := by
    rw [lintegral_prod _ hφ_meas.eNorm.aemeasurable]
    have h_bound : ∀ᵐ θ ∂ν,
        ∫⁻ x, ‖φ (θ, x)‖ₑ ∂G ≤ ENNReal.ofReal (d / 2 + 2) := by
      filter_upwards [hν_ae_B] with θ hθB
      obtain ⟨_, _, hint_log, hl1_le, _⟩ :=
        of_densityKL_lt_top hg₀ (hf.isLebesgueDensity θ) (hθB.trans_le le_top)
      simp_rw [Real.eNorm_eq_ofReal_abs]
      rw [← ofReal_integral_eq_lintegral_ofReal hint_log.abs (ae_of_all _ fun _ ↦ abs_nonneg _)]
      have hkl_le : (densityKL (f θ_star) (f θ)).toReal ≤ d / 2 := by
        have htr := ENNReal.toReal_mono ENNReal.ofReal_ne_top hθB.le
        rwa [ENNReal.toReal_ofReal (half_pos hd).le] at htr
      exact ENNReal.ofReal_le_ofReal (hl1_le.trans (by linarith))
    calc ∫⁻ θ, (∫⁻ x, ‖φ (θ, x)‖ₑ ∂G) ∂ν
        ≤ ∫⁻ _, ENNReal.ofReal (d / 2 + 2) ∂ν := lintegral_mono_ae h_bound
      _ = ENNReal.ofReal (d / 2 + 2) := by rw [lintegral_const, measure_univ, mul_one]
      _ < ⊤ := ENNReal.ofReal_lt_top
  have hφ_int_prod : Integrable φ (ν.prod G) := ⟨hφ_meas.aestronglyMeasurable, hφ_enorm_lt⟩
  -- Step 3: Averaged log-likelihood ratio `Y x = ∫ θ, φ (θ, x) ∂ν` and Kolmogorov SLLN
  let Y : ℝ → ℝ := fun x ↦ ∫ θ, φ (θ, x) ∂ν
  have hY_meas : Measurable Y := hφ_swap_meas.stronglyMeasurable.integral_prod_right.measurable
  have hY_int : Integrable Y G := hφ_int_prod.swap.integral_prod_left
  have hG_ae_int_ν : ∀ᵐ x ∂G, Integrable (fun θ ↦ φ (θ, x)) ν := by
    have hswap_lt : ∫⁻ x, (∫⁻ θ, ‖φ (θ, x)‖ₑ ∂ν) ∂G < ⊤ := by
      rw [lintegral_lintegral_swap hφ_swap_meas.eNorm.aemeasurable,
        ← lintegral_prod _ hφ_meas.eNorm.aemeasurable]
      exact hφ_enorm_lt
    filter_upwards [ae_lt_top hφ_swap_meas.eNorm.lintegral_prod_right' hswap_lt.ne] with x hx
    exact ⟨(hφ_meas.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable, hx⟩
  have hY_expect : -(d / 2) ≤ ∫ x, Y x ∂G := by
    rw [(integral_prod_symm φ hφ_int_prod).symm.trans (integral_prod φ hφ_int_prod)]
    have h_ae_ge : ∀ᵐ θ ∂ν, -(d / 2) ≤ ∫ x, φ (θ, x) ∂G := by
      filter_upwards [hν_ae_B] with θ hθB
      obtain ⟨_, _, _, _, hint_eq⟩ :=
        of_densityKL_lt_top hg₀ (hf.isLebesgueDensity θ) (hθB.trans_le le_top)
      change -(d / 2) ≤ ∫ x, Real.log (f θ x / f θ_star x) ∂G
      rw [hint_eq, neg_le_neg_iff]
      have htr := ENNReal.toReal_mono ENNReal.ofReal_ne_top hθB.le
      rwa [ENNReal.toReal_ofReal (half_pos hd).le] at htr
    calc -(d / 2) = ∫ _, -(d / 2) ∂ν := by
          rw [integral_const, probReal_univ, smul_eq_mul, one_mul]
      _ ≤ ∫ θ, (∫ x, φ (θ, x) ∂G) ∂ν :=
          integral_mono_ae (integrable_const _) hφ_int_prod.integral_prod_left h_ae_ge
  -- Lift coordinatewise a.e. events and SLLN to `iidSampleMeasure f θ_star`
  have h_pos_set_m : MeasurableSet {x : ℝ | ∀ᵐ θ ∂ν, 0 < f θ x} := by
    have h_eq : {x : ℝ | ∀ᵐ θ ∂ν, 0 < f θ x} = {x : ℝ | ∫⁻ θ, indZ (θ, x) ∂ν = 0} := by
      ext x
      have h_ind : (fun θ ↦ indZ (θ, x)) = {θ : Θ | f θ x ≤ 0}.indicator 1 := by
        ext θ; by_cases hθ : f θ x ≤ 0 <;> simp [indZ, Z, hθ]
      simp only [Set.mem_ofPred_eq, h_ind,
        lintegral_indicator_one (measurableSet_le (hf.measurable_eval x) measurable_const), ae_iff]
      have hcompl : {θ : Θ | ¬ 0 < f θ x} = {θ : Θ | f θ x ≤ 0} := by ext θ; simp
      rw [hcompl]
    rw [h_eq]
    exact measurableSet_eq_fun hindZ_swap_meas.lintegral_prod_right' measurable_const
  have h_int_set_m : MeasurableSet {x : ℝ | Integrable (fun θ ↦ φ (θ, x)) ν} := by
    have h_eq : {x : ℝ | Integrable (fun θ ↦ φ (θ, x)) ν} =
        {x : ℝ | ∫⁻ θ, ‖φ (θ, x)‖ₑ ∂ν < ⊤} := by
      ext x; simp only [Set.mem_ofPred_eq]
      exact ⟨fun h ↦ h.2,
        fun h ↦ ⟨(hφ_meas.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable, h⟩⟩
    rw [h_eq]
    exact measurableSet_lt hφ_swap_meas.eNorm.lintegral_prod_right' measurable_const
  have hae_coord_pos := ae_forall_coord_of_ae_densityMeasure hg₀ h_pos_set_m hG_ae_ν_pos
  have hae_coord_int := ae_forall_coord_of_ae_densityMeasure hg₀ h_int_set_m hG_ae_int_ν
  have hae_Z_lt_top : ∀ᵐ ω ∂(iidSampleMeasure f θ_star),
      ∀ n : ℕ, posteriorMarginalENNReal f π₀ n ω < ⊤ :=
    ae_all_iff.mpr (hf.ae_posteriorMarginalENNReal_lt_top π₀ θ_star)
  let X : ℕ → (ℕ → ℝ) → ℝ := fun i ω ↦ Y (ω i)
  have hX_indep : iIndepFun X (iidSampleMeasure f θ_star) := iIndepFun_iidSampleMeasure hg₀ hY_meas
  have hX0_int : Integrable (X 0) (iidSampleMeasure f θ_star) := by
    have hY_map : Integrable Y ((iidSampleMeasure f θ_star).map (fun ω : ℕ → ℝ ↦ ω 0)) := by
      rw [iidSampleMeasure_map_eval hg₀ 0]; exact hY_int
    exact hY_map.comp_measurable (measurable_pi_apply 0)
  have hX_ident : ∀ i : ℕ,
      IdentDistrib (X i) (X 0) (iidSampleMeasure f θ_star) (iidSampleMeasure f θ_star) := by
    intro i
    refine ⟨(hY_meas.comp (measurable_pi_apply i)).aemeasurable,
      (hY_meas.comp (measurable_pi_apply 0)).aemeasurable, ?_⟩
    change Measure.map (Y ∘ fun ω : ℕ → ℝ ↦ ω i) (iidSampleMeasure f θ_star) =
      Measure.map (Y ∘ fun ω : ℕ → ℝ ↦ ω 0) (iidSampleMeasure f θ_star)
    rw [← Measure.map_map hY_meas (measurable_pi_apply i),
      ← Measure.map_map hY_meas (measurable_pi_apply 0),
      iidSampleMeasure_map_eval hg₀ i, iidSampleMeasure_map_eval hg₀ 0]
  have hX0_mean : (iidSampleMeasure f θ_star)[X 0] = ∫ x, Y x ∂G := by
    have hY_aesm :
        AEStronglyMeasurable Y ((iidSampleMeasure f θ_star).map (fun ω : ℕ → ℝ ↦ ω 0)) := by
      rw [iidSampleMeasure_map_eval hg₀ 0]; exact hY_int.aestronglyMeasurable
    change ∫ ω, Y (ω 0) ∂(iidSampleMeasure f θ_star) = ∫ x, Y x ∂G
    rw [← integral_map (measurable_pi_apply 0).aemeasurable hY_aesm,
      iidSampleMeasure_map_eval hg₀ 0]
  have hae_slln := strong_law_ae_real X hX0_int (fun i j hij ↦ hX_indep.indepFun hij) hX_ident
  rw [hX0_mean] at hae_slln
  have hpB_pos : 0 < (π₀ B).toReal := ENNReal.toReal_pos hB_ne_zero hB_ne_top
  have h_ev_const : ∀ᶠ n : ℕ in atTop, Real.exp (-(d / 4) * (n : ℝ)) < (π₀ B).toReal :=
    (tendsto_order.mp (tendsto_exp_neg_mul_nat (by linarith : 0 < d / 4))).2 (π₀ B).toReal hpB_pos
  -- Combine all full-measure events
  filter_upwards [ae_forall_pos_true_density hf θ_star, hae_coord_pos, hae_coord_int,
    hae_Z_lt_top, hae_slln] with ω hω_star hω_pos hω_int hω_Ztop hω_slln
  have hZ_ne_zero : ∀ n : ℕ, posteriorMarginalENNReal f π₀ n ω ≠ 0 := by
    intro n
    have hae_prod_pos : ∀ᵐ θ ∂ν, 0 < sampleLikelihood f n ω θ := by
      have hall : ∀ᵐ θ ∂ν, ∀ i ∈ Finset.range n, 0 < f θ (ω i) :=
        (ae_ball_iff (Finset.countable_toSet _)).mpr fun i _ ↦ hω_pos i
      filter_upwards [hall] with θ hθ; rw [sampleLikelihood_apply]; exact Finset.prod_pos hθ
    have h_ν_lint_pos : 0 < ∫⁻ θ, sampleLikelihoodENNReal f n ω θ ∂ν := by
      rw [lintegral_pos_iff_support (hf.measurable_sampleLikelihoodENNReal n ω)]
      have h_sub : {θ : Θ | 0 < sampleLikelihood f n ω θ} ⊆
          Function.support (sampleLikelihoodENNReal f n ω) := fun θ hθ ↦ by
        rw [Function.mem_support, hf.sampleLikelihoodENNReal_eq_ofReal]
        exact (ENNReal.ofReal_pos.mpr hθ).ne'
      have h_pos_meas : ν {θ : Θ | 0 < sampleLikelihood f n ω θ} = 1 :=
        (prob_compl_eq_zero_iff (measurableSet_lt measurable_const
          (hf.measurable_sampleLikelihood n ω))).mp (ae_iff.mp hae_prod_pos)
      exact (h_pos_meas.symm ▸ zero_lt_one).trans_le (measure_mono h_sub)
    rw [lintegral_smul_measure, smul_eq_mul] at h_ν_lint_pos
    intro hzero
    have hle : ∫⁻ θ in B, sampleLikelihoodENNReal f n ω θ ∂π₀ ≤
        posteriorMarginalENNReal f π₀ n ω := by
      rw [posteriorMarginalENNReal_def]; exact setLIntegral_le_lintegral B _
    rw [hzero, nonpos_iff_eq_zero] at hle
    rw [hle, mul_zero] at h_ν_lint_pos
    exact lt_irrefl 0 h_ν_lint_pos
  refine ⟨hω_star, fun n ↦ ⟨hZ_ne_zero n, (hω_Ztop n).ne⟩, ?_⟩
  have h_ev_slln : ∀ᶠ n : ℕ in atTop,
      -(3 * d / 4) < (∑ i ∈ Finset.range n, Y (ω i)) / (n : ℝ) :=
    (tendsto_order.mp hω_slln).1 (-(3 * d / 4)) (by linarith)
  filter_upwards [h_ev_slln, h_ev_const, eventually_ge_atTop (1 : ℕ)] with n hn_slln hn_const hn1
  have hsum_gt : -(3 * d / 4) * (n : ℝ) < ∑ i ∈ Finset.range n, Y (ω i) :=
    (lt_div_iff₀ (Nat.cast_pos.mpr hn1)).mp hn_slln
  set S_n : Θ → ℝ := fun θ ↦ ∑ i ∈ Finset.range n, φ (θ, ω i)
  have hSn_int : Integrable S_n ν := integrable_finsetSum _ fun i _ ↦ hω_int i
  have hSn_mean : ∫ θ, S_n θ ∂ν = ∑ i ∈ Finset.range n, Y (ω i) :=
    integral_finsetSum _ fun i _ ↦ hω_int i
  have hL_nn : ∀ θ, 0 ≤ sampleLikelihood f n ω θ := sampleLikelihood_nonneg hf n ω
  have hL_star_pos : 0 < sampleLikelihood f n ω θ_star := sampleLikelihood_pos_of_forall n hω_star
  let ratio : Θ → ℝ := fun θ ↦ sampleLikelihood f n ω θ / sampleLikelihood f n ω θ_star
  have hratio_int_π₀ : Integrable ratio π₀ :=
    (integrable_sampleLikelihood_of_marginal_ne_top hf (hω_Ztop n).ne).div_const _
  have hratio_int_ν : Integrable ratio ν :=
    hratio_int_π₀.integrableOn.smul_measure (ENNReal.inv_ne_top.mpr hB_ne_zero)
  have hexp_ae_eq : (fun θ ↦ Real.exp (S_n θ)) =ᵐ[ν] ratio := by
    have hall : ∀ᵐ θ ∂ν, ∀ i ∈ Finset.range n, 0 < f θ (ω i) :=
      (ae_ball_iff (Finset.countable_toSet _)).mpr fun i _ ↦ hω_pos i
    filter_upwards [hall] with θ hθ
    dsimp only [S_n, φ, ratio]
    rw [Real.exp_sum, sampleLikelihood_apply, sampleLikelihood_apply, ← Finset.prod_div_distrib]
    exact Finset.prod_congr rfl fun i hi ↦ Real.exp_log (div_pos (hθ i hi) (hω_star i))
  have hjensen : Real.exp (-(3 * d / 4) * (n : ℝ)) ≤ ∫ θ, ratio θ ∂ν :=
    (Real.exp_le_exp.mpr (hSn_mean ▸ hsum_gt.le)).trans
      ((exp_integral_le_integral_exp hSn_int (hratio_int_ν.congr hexp_ae_eq.symm)).trans_eq
        (integral_congr_ae hexp_ae_eq))
  have h_ν_eq : (π₀ B).toReal * ∫ θ, ratio θ ∂ν = ∫ θ in B, ratio θ ∂π₀ := by
    dsimp only [ν]
    rw [integral_smul_measure, smul_eq_mul, ENNReal.toReal_inv, ← mul_assoc,
      mul_inv_cancel₀ hpB_pos.ne', one_mul]
  calc Real.exp (-d * (n : ℝ))
      = Real.exp (-(d / 4) * (n : ℝ)) * Real.exp (-(3 * d / 4) * (n : ℝ)) := by
        rw [← Real.exp_add]; congr 1; ring
    _ < (π₀ B).toReal * Real.exp (-(3 * d / 4) * (n : ℝ)) :=
        mul_lt_mul_of_pos_right hn_const (Real.exp_pos _)
    _ ≤ (π₀ B).toReal * ∫ θ, ratio θ ∂ν := mul_le_mul_of_nonneg_left hjensen hpB_pos.le
    _ = ∫ θ in B, ratio θ ∂π₀ := h_ν_eq
    _ ≤ ∫ θ, ratio θ ∂π₀ :=
        setIntegral_le_integral hratio_int_π₀
          (ae_of_all _ fun θ ↦ div_nonneg (hL_nn θ) hL_star_pos.le)

/-- **Barron's KL denominator lower bound (likelihood-ratio form)**: if `θ_star` lies in the
Kullback–Leibler support of `π₀`, then for every `d > 0`, the prior-integrated likelihood ratio
exceeds `exp (-d * n)` eventually almost surely under `iidSampleMeasure f θ_star`. -/
theorem ae_eventually_integral_likelihoodRatio_gt_exp_neg
    {Θ : Type*} [MeasurableSpace Θ] {f : Θ → ℝ → ℝ} (hf : IsDensityModel f)
    {π₀ : Measure Θ} [IsProbabilityMeasure π₀] {θ_star : Θ} (hkls : IsInKLS f π₀ θ_star)
    {d : ℝ} (hd : 0 < d) :
    ∀ᵐ ω ∂(iidSampleMeasure f θ_star),
      ∀ᶠ n : ℕ in atTop,
        Real.exp (-d * (n : ℝ)) <
          ∫ θ, (sampleLikelihood f n ω θ / sampleLikelihood f n ω θ_star) ∂π₀ := by
  filter_upwards [ae_barron_core hf hkls hd] with ω hω using hω.2.2

/-- **Barron's KL denominator lower bound (marginal-likelihood form)**: if `θ_star` lies in the
Kullback–Leibler support of `π₀`, then almost surely under `iidSampleMeasure f θ_star`, the
marginal likelihood `posteriorMarginalENNReal f π₀ n ω` is positive and finite for all `n` and
eventually exceeds `exp (-d * n) * sampleLikelihood f n ω θ_star`. -/
theorem ae_eventually_posteriorMarginalENNReal_gt_exp_neg
    {Θ : Type*} [MeasurableSpace Θ] {f : Θ → ℝ → ℝ} (hf : IsDensityModel f)
    {π₀ : Measure Θ} [IsProbabilityMeasure π₀] {θ_star : Θ} (hkls : IsInKLS f π₀ θ_star)
    {d : ℝ} (hd : 0 < d) :
    ∀ᵐ ω ∂(iidSampleMeasure f θ_star),
      (∀ n : ℕ, posteriorMarginalENNReal f π₀ n ω ≠ 0 ∧ posteriorMarginalENNReal f π₀ n ω ≠ ⊤) ∧
      ∀ᶠ n : ℕ in atTop,
        Real.exp (-d * (n : ℝ)) * sampleLikelihood f n ω θ_star <
          (posteriorMarginalENNReal f π₀ n ω).toReal := by
  filter_upwards [ae_barron_core hf hkls hd] with ω ⟨hω_star, hω_Z, hω_ev⟩
  refine ⟨hω_Z, ?_⟩
  filter_upwards [hω_ev] with n hn
  have hL_nn : ∀ θ, 0 ≤ sampleLikelihood f n ω θ := sampleLikelihood_nonneg hf n ω
  have hL_star_pos : 0 < sampleLikelihood f n ω θ_star := sampleLikelihood_pos_of_forall n hω_star
  have hL_int := integrable_sampleLikelihood_of_marginal_ne_top hf (hω_Z n).2
  have hZ_toReal : (posteriorMarginalENNReal f π₀ n ω).toReal =
      ∫ θ, sampleLikelihood f n ω θ ∂π₀ := by
    rw [posteriorMarginalENNReal_def,
      lintegral_congr fun θ ↦ hf.sampleLikelihoodENNReal_eq_ofReal n ω θ,
      ← ofReal_integral_eq_lintegral_ofReal hL_int (ae_of_all _ hL_nn),
      ENNReal.toReal_ofReal (integral_nonneg hL_nn)]
  have hmul := mul_lt_mul_of_pos_right hn hL_star_pos
  have h_cancel : (∫ θ, (sampleLikelihood f n ω θ / sampleLikelihood f n ω θ_star) ∂π₀) *
      sampleLikelihood f n ω θ_star = ∫ θ, sampleLikelihood f n ω θ ∂π₀ := by
    rw [← integral_mul_const]
    exact integral_congr_ae (ae_of_all _ fun θ ↦ div_mul_cancel₀ _ hL_star_pos.ne')
  rwa [h_cancel, ← hZ_toReal] at hmul

/-! ### 2. Schwartz's weak posterior consistency theorem -/

private lemma biUnion_range_Ioc_eq_Ioc (a : ℝ) {h : ℝ} (hh : 0 ≤ h) :
    ∀ N : ℕ, (⋃ k ∈ Finset.range N, Set.Ioc (a + (k : ℝ) * h) (a + ((k : ℝ) + 1) * h)) =
      Set.Ioc a (a + (N : ℝ) * h)
  | 0 => by simp
  | N + 1 => by
    have hunion :
        (⋃ k ∈ Finset.range (N + 1), Set.Ioc (a + (k : ℝ) * h) (a + ((k : ℝ) + 1) * h)) =
          (⋃ k ∈ Finset.range N, Set.Ioc (a + (k : ℝ) * h) (a + ((k : ℝ) + 1) * h)) ∪
            Set.Ioc (a + (N : ℝ) * h) (a + ((N : ℝ) + 1) * h) := by
      ext x
      simp only [Finset.mem_range, Set.mem_iUnion, Set.mem_union, exists_prop]
      constructor
      · rintro ⟨i, hi, hx⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | rfl
        · exact Or.inl ⟨i, hlt, hx⟩
        · exact Or.inr hx
      · rintro (⟨i, hlt, hx⟩ | hx)
        · exact ⟨i, Nat.lt_succ_of_lt hlt, hx⟩
        · exact ⟨N, Nat.lt_succ_self N, hx⟩
    rw [hunion, biUnion_range_Ioc_eq_Ioc a hh N]
    have h1 : a ≤ a + (N : ℝ) * h := by linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) N) hh]
    have h2 : a + (N : ℝ) * h ≤ a + ((N : ℝ) + 1) * h := by linarith
    rw [Set.Ioc_union_Ioc_eq_Ioc h1 h2]; push_cast; ring_nf

private lemma exists_levyProkhorov_grid (G : Measure ℝ) [IsProbabilityMeasure G]
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ (M : ℕ) (J : Fin M → Set ℝ) (η : ℝ),
      0 < η ∧ (∀ r : Fin M, MeasurableSet (J r)) ∧
      ∀ (F : Measure ℝ) [IsProbabilityMeasure F],
        (∀ r : Fin M, F.real (J r) ≤ G.real (J r) + η) → weakDist F G ≤ δ := by
  obtain ⟨L₁, hL₁⟩ := eventually_atBot.mp
    ((tendsto_order.mp (tendsto_cdf_atBot G)).2 (δ / 4) (by positivity))
  obtain ⟨L₂, hL₂⟩ := eventually_atTop.mp
    ((tendsto_order.mp (tendsto_cdf_atTop G)).1 (1 - δ / 4) (by linarith))
  set R : ℝ := max (max (-L₁) L₂) 1
  have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hR_L₁ : -R ≤ L₁ := by
    linarith [(le_max_left (-L₁) L₂).trans (le_max_left (max (-L₁) L₂) 1)]
  have hR_L₂ : L₂ ≤ R := (le_max_right (-L₁) L₂).trans (le_max_left _ _)
  have hG_left : G.real (Set.Iic (-R)) ≤ δ / 4 :=
    cdf_eq_real G (-R) ▸ (hL₁ (-R) hR_L₁).le
  have hG_right : G.real (Set.Ioi R) ≤ δ / 4 := by
    rw [← Set.compl_Iic, probReal_compl_eq_one_sub measurableSet_Iic, ← cdf_eq_real G R]
    linarith [hL₂ R hR_L₂]
  set N : ℕ := Nat.floor (2 * R / δ) + 1
  have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
  set h : ℝ := 2 * R / (N : ℝ)
  have hh_pos : 0 < h := div_pos (by positivity) hN_pos
  have hh_lt_δ : h < δ := by
    have hgt : 2 * R / δ < (N : ℝ) := by
      dsimp [N]; push_cast; exact Nat.lt_floor_add_one (2 * R / δ)
    rw [div_lt_iff₀ hδ] at hgt
    exact (div_lt_iff₀ hN_pos).mpr (by linarith)
  let cell : Fin N → Set ℝ := fun k ↦ Set.Ioc (-R + (k : ℝ) * h) (-R + ((k : ℝ) + 1) * h)
  let J : Fin (N + 2) → Set ℝ := Fin.cons (Set.Iic (-R)) (Fin.cons (Set.Ioi R) cell)
  set η : ℝ := δ / (2 * ((N : ℝ) + 2))
  have hη_pos : 0 < η := by dsimp [η]; positivity
  have hJ_meas : ∀ r : Fin (N + 2), MeasurableSet (J r) :=
    Fin.cons measurableSet_Iic (Fin.cons measurableSet_Ioi fun _ ↦ measurableSet_Ioc)
  refine ⟨N + 2, J, η, hη_pos, hJ_meas, fun F _ hFJ ↦ ?_⟩
  classical
  rw [weakDist_def]
  refine levyProkhorovDist_le_of_forall_le F G hδ.le fun r B hδr _ ↦ ?_
  have hr_pos : 0 < r := hδ.trans hδr
  let S_B : Finset (Fin N) := Finset.univ.filter fun k ↦ (cell k ∩ B).Nonempty
  have h_cover : B ⊆ Set.Iic (-R) ∪ Set.Ioi R ∪ ⋃ k ∈ S_B, cell k := by
    intro x hxB
    by_cases hx1 : x ≤ -R
    · exact Or.inl (Or.inl hx1)
    · by_cases hx2 : R < x
      · exact Or.inl (Or.inr hx2)
      · push Not at hx1 hx2
        have hx_Ioc : x ∈ Set.Ioc (-R) (-R + (N : ℝ) * h) := by
          have hNh : -R + (N : ℝ) * h = R := by
            dsimp [h]; rw [mul_div_cancel₀ _ hN_pos.ne']; ring
          rw [hNh]; exact ⟨hx1, hx2⟩
        rw [← biUnion_range_Ioc_eq_Ioc (-R) hh_pos.le N, Set.mem_iUnion₂] at hx_Ioc
        obtain ⟨k, hk_mem, hxk⟩ := hx_Ioc
        let kf : Fin N := ⟨k, Finset.mem_range.mp hk_mem⟩
        have hkf_SB : kf ∈ S_B :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨x, hxk, hxB⟩⟩
        exact Or.inr (Set.mem_biUnion hkf_SB hxk)
  have h_disj : Set.PairwiseDisjoint (↑S_B : Set (Fin N)) cell := by
    intro i _ j _ hij
    rw [Function.onFun, Set.disjoint_iff]
    intro x ⟨hxi, hxj⟩
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hgt
    · have hij_le : ((i : ℕ) : ℝ) + 1 ≤ ((j : ℕ) : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hlt
      linarith [hxi.2, hxj.1, mul_le_mul_of_nonneg_right hij_le hh_pos.le]
    · have hji_le : ((j : ℕ) : ℝ) + 1 ≤ ((i : ℕ) : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hgt
      linarith [hxj.2, hxi.1, mul_le_mul_of_nonneg_right hji_le hh_pos.le]
  have h_thick : (⋃ k ∈ S_B, cell k) ⊆ Metric.thickening r B := by
    intro x hx
    rw [Set.mem_iUnion₂] at hx
    obtain ⟨k, hk_SB, hxk⟩ := hx
    obtain ⟨y, hyk, hyB⟩ := (Finset.mem_filter.mp hk_SB).2
    exact Metric.mem_thickening_iff.mpr ⟨y, hyB, by
      rw [Real.dist_eq, abs_lt]
      constructor <;> linarith [hxk.1, hxk.2, hyk.1, hyk.2, hh_lt_δ, hδr]⟩
  have hF_sub : F.real B ≤
      F.real (Set.Iic (-R)) + F.real (Set.Ioi R) + ∑ k ∈ S_B, F.real (cell k) :=
    (measureReal_mono h_cover).trans ((measureReal_union_le _ _).trans
      (add_le_add (measureReal_union_le _ _) (measureReal_biUnion_finset_le S_B cell)))
  have hF_left : F.real (Set.Iic (-R)) ≤ G.real (Set.Iic (-R)) + η := hFJ 0
  have hF_right : F.real (Set.Ioi R) ≤ G.real (Set.Ioi R) + η := hFJ 1
  have hF_cells : ∑ k ∈ S_B, F.real (cell k) ≤
      (∑ k ∈ S_B, G.real (cell k)) + (S_B.card : ℝ) * η := by
    calc ∑ k ∈ S_B, F.real (cell k)
        ≤ ∑ k ∈ S_B, (G.real (cell k) + η) := Finset.sum_le_sum fun k _ ↦ hFJ k.succ.succ
      _ = (∑ k ∈ S_B, G.real (cell k)) + (S_B.card : ℝ) * η := by
          rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
  have hG_cells : ∑ k ∈ S_B, G.real (cell k) ≤ G.real (Metric.thickening r B) := by
    rw [← measureReal_biUnion_finset h_disj (fun _ _ ↦ measurableSet_Ioc)]
    exact measureReal_mono h_thick
  have hcard_le : (S_B.card : ℝ) ≤ (N : ℝ) := by
    exact_mod_cast (Finset.card_le_univ S_B).trans_eq (Fintype.card_fin N)
  have hη_sum : η + η + (S_B.card : ℝ) * η ≤ δ / 2 := by
    have h1 : η + η + (S_B.card : ℝ) * η ≤ ((N : ℝ) + 2) * η := by nlinarith [hη_pos, hcard_le]
    have h2 : ((N : ℝ) + 2) * η = δ / 2 := by
      dsimp [η]; field_simp [show ((N : ℝ) + 2) ≠ 0 by positivity]
    linarith
  have hF_real_le : F.real B ≤ G.real (Metric.thickening r B) + r := by
    linarith [hF_sub, hF_left, hF_right, hF_cells, hG_cells, hG_left, hG_right, hη_sum, hδr]
  rw [← ofReal_measureReal (μ := F) (s := B),
    ← ofReal_measureReal (μ := G) (s := Metric.thickening r B),
    ← ENNReal.ofReal_add measureReal_nonneg hr_pos.le]
  exact ENNReal.ofReal_le_ofReal hF_real_le

private lemma iidSampleMeasure_map_restrict_eq_withDensity {Θ : Type*}
    {f : Θ → ℝ → ℝ} {θ : Θ} (hg : IsLebesgueDensity (f θ)) (I : Finset ℕ) :
    (iidSampleMeasure f θ).map I.restrict =
      (Measure.pi fun _ : I ↦ (volume : Measure ℝ)).withDensity
        (fun y : ∀ _ : I, ℝ ↦ ∏ i : I, ENNReal.ofReal (f θ (y i))) := by
  let _ : IsProbabilityMeasure (densityMeasure (f θ)) := hg.isProbabilityMeasure_densityMeasure
  let _ : ∀ _ : ℕ, IsProbabilityMeasure (densityMeasure (f θ)) := fun _ ↦ inferInstance
  let _ : ∀ _ : I, SigmaFinite (densityMeasure (f θ)) := fun _ ↦ inferInstance
  rw [iidSampleMeasure_def, Measure.infinitePi_map_restrict (fun _ : ℕ ↦ densityMeasure (f θ))]
  refine Measure.pi_eq fun s hs ↦ ?_
  have h_ind : ∀ i : I, Integrable ((s i).indicator (f θ)) volume :=
    fun i ↦ hg.integrable.indicator (hs i)
  have hind_eq : (univ.pi s).indicator
      (fun y : ∀ _ : I, ℝ ↦ ∏ i : I, ENNReal.ofReal (f θ (y i))) =
      fun y ↦ ENNReal.ofReal (∏ i : I, (s i).indicator (f θ) (y i)) := by
    ext y
    by_cases hy : y ∈ univ.pi s
    · rw [Set.indicator_of_mem hy, ENNReal.ofReal_prod_of_nonneg
        fun i _ ↦ Set.indicator_nonneg (fun _ _ ↦ hg.nonneg _) _]
      exact Finset.prod_congr rfl fun i _ ↦
        congrArg ENNReal.ofReal (Set.indicator_of_mem (hy i trivial) _).symm
    · rw [Set.indicator_of_notMem hy]; rw [mem_univ_pi, not_forall] at hy; obtain ⟨i, hi⟩ := hy
      rw [Finset.prod_eq_zero (Finset.mem_univ i) (Set.indicator_of_notMem hi _),
        ENNReal.ofReal_zero]
  rw [withDensity_apply _ (MeasurableSet.univ_pi hs),
    ← lintegral_indicator (MeasurableSet.univ_pi hs), hind_eq,
    ← ofReal_integral_eq_lintegral_ofReal (Integrable.fintype_prod h_ind)
      (ae_of_all _ fun _ ↦ Finset.prod_nonneg fun _ _ ↦
        Set.indicator_nonneg (fun _ _ ↦ hg.nonneg _) _),
    integral_fintype_prod_eq_prod, ENNReal.ofReal_prod_of_nonneg (fun _ _ ↦ integral_nonneg
      fun _ ↦ Set.indicator_nonneg (fun _ _ ↦ hg.nonneg _) _)]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [ofReal_integral_eq_lintegral_ofReal (h_ind i)
    (ae_of_all _ fun _ ↦ Set.indicator_nonneg (fun _ _ ↦ hg.nonneg _) _),
    densityMeasure_apply (f θ) (hs i), ← lintegral_indicator (hs i)]
  exact (lintegral_congr fun x ↦ by by_cases hx : x ∈ s i <;> simp [hx]).symm

private lemma hoeffding_indicator_tail {Θ : Type*} {f : Θ → ℝ → ℝ} {θ : Θ}
    (hg : IsLebesgueDensity (f θ)) {S : Set ℝ} (hS : MeasurableSet S)
    {γ : ℝ} (hγ : 0 ≤ γ) {n : ℕ} (hn : 1 ≤ n) :
    (iidSampleMeasure f θ).real
        {ω : ℕ → ℝ | ((densityMeasure (f θ)).real S + γ) * (n : ℝ) ≤
          ∑ i ∈ Finset.range n, S.indicator (1 : ℝ → ℝ) (ω i)} ≤
      Real.exp (-(2 * γ ^ 2) * (n : ℝ)) ∧
    (iidSampleMeasure f θ).real
        {ω : ℕ → ℝ | ∑ i ∈ Finset.range n, S.indicator (1 : ℝ → ℝ) (ω i) ≤
          ((densityMeasure (f θ)).real S - γ) * (n : ℝ)} ≤
      Real.exp (-(2 * γ ^ 2) * (n : ℝ)) := by
  let μ : Measure (ℕ → ℝ) := iidSampleMeasure f θ
  let _ : IsProbabilityMeasure (densityMeasure (f θ)) := hg.isProbabilityMeasure_densityMeasure
  let _ : IsProbabilityMeasure μ := hg.isProbabilityMeasure_iidSampleMeasure
  set p : ℝ := (densityMeasure (f θ)).real S
  let Z : ℕ → (ℕ → ℝ) → ℝ := fun i ω ↦ S.indicator (1 : ℝ → ℝ) (ω i)
  have hZ_meas : ∀ i, Measurable (Z i) :=
    fun i ↦ (measurable_const.indicator hS).comp (measurable_pi_apply i)
  have hZ_Icc : ∀ i, ∀ᵐ ω ∂μ, Z i ω ∈ Set.Icc (0 : ℝ) 1 :=
    fun i ↦ ae_of_all _ fun ω ↦ by dsimp only [Z]; by_cases hx : ω i ∈ S <;> simp [hx]
  have hZ_mean : ∀ i, μ[Z i] = p := fun i ↦ by
    change ∫ ω, S.indicator (1 : ℝ → ℝ) (ω i) ∂(iidSampleMeasure f θ) = p
    rw [← integral_map (measurable_pi_apply i).aemeasurable
      (measurable_const.indicator hS).aestronglyMeasurable,
      iidSampleMeasure_map_eval hg i, integral_indicator_one hS]
  let Y : ℕ → (ℕ → ℝ) → ℝ := fun i ω ↦ Z i ω - p
  have hY_indep : iIndepFun Y μ :=
    iIndepFun_iidSampleMeasure hg ((measurable_const.indicator hS).sub measurable_const)
  have hnegY_indep : iIndepFun (fun i ω ↦ -Y i ω) μ :=
    iIndepFun_iidSampleMeasure hg ((measurable_const.indicator hS).sub measurable_const).neg
  set cParam : ℝ≥0 := (‖(1 : ℝ) - 0‖₊ / 2) ^ 2
  have hc_val : (cParam : ℝ) = 1 / 4 := by dsimp [cParam]; norm_num
  have hY_subG : ∀ i : ℕ, HasSubgaussianMGF (Y i) cParam μ := fun i ↦ by
    have h := hasSubgaussianMGF_of_mem_Icc (hZ_meas i).aemeasurable (hZ_Icc i)
    rwa [hZ_mean i] at h
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hexp_eq :
      Real.exp (-(γ * (n : ℝ)) ^ 2 / (2 * (n : ℝ) * (cParam : ℝ))) =
        Real.exp (-(2 * γ ^ 2) * (n : ℝ)) := by
    congr 1; rw [hc_val]; field_simp [hn_pos.ne']; ring
  constructor
  · have h1 := HasSubgaussianMGF.measure_sum_range_ge_le_of_iIndepFun (n := n) hY_indep
      (fun i _ ↦ hY_subG i) (ε := γ * (n : ℝ)) (mul_nonneg hγ hn_pos.le)
    rw [hexp_eq] at h1
    refine (le_of_eq ?_).trans h1; congr 1; ext ω
    simp only [Set.mem_ofPred_eq, Y, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range,
      nsmul_eq_mul]
    constructor <;> intro h <;> linarith
  · have h2 := HasSubgaussianMGF.measure_sum_range_ge_le_of_iIndepFun (n := n) hnegY_indep
      (fun i _ ↦ (hY_subG i).neg) (ε := γ * (n : ℝ)) (mul_nonneg hγ hn_pos.le)
    rw [hexp_eq] at h2
    refine (le_of_eq ?_).trans h2; congr 1; ext ω
    simp only [Set.mem_ofPred_eq, Y, neg_sub, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_range, nsmul_eq_mul]
    constructor <;> intro h <;> linarith

private lemma ennreal_div_mul_le (a : ℝ≥0∞) {b : ℝ≥0∞} (hb : b ≠ ⊤) :
    (a / b) * b ≤ a := by
  by_cases hb0 : b = 0
  · simp [hb0]
  · exact (ENNReal.div_mul_cancel hb0 hb).le

private lemma tendsto_posteriorMeasure_set_excess {Θ : Type*} [MeasurableSpace Θ]
    {f : Θ → ℝ → ℝ} (hf : IsDensityModel f) {π₀ : Measure Θ} [IsProbabilityMeasure π₀]
    {θ_star : Θ} (hkls : IsInKLS f π₀ θ_star) {S : Set ℝ} (hS : MeasurableSet S)
    {η : ℝ} (hη : 0 < η) :
    ∀ᵐ ω ∂(iidSampleMeasure f θ_star),
      Tendsto (fun n ↦ (posteriorMeasure f π₀ n ω).real
        {θ : Θ | (densityMeasure (f θ_star)).real S + η < (densityMeasure (f θ)).real S})
        atTop (𝓝 0) := by
  have hg₀ := hf.isLebesgueDensity θ_star
  let G : Measure ℝ := densityMeasure (f θ_star)
  set U : Set Θ := {θ : Θ | G.real S + η < (densityMeasure (f θ)).real S}
  have hU_meas : MeasurableSet U := by
    have h_eq : (fun θ ↦ (densityMeasure (f θ)).real S) = fun θ ↦ ∫ x, S.indicator (f θ) x := by
      ext θ; rw [densityMeasure_real_apply (hf.isLebesgueDensity θ) hS, integral_indicator hS]
    have h_ind_meas : Measurable (fun p : Θ × ℝ ↦ S.indicator (f p.1) p.2) :=
      hf.measurable_uncurry.indicator (hS.preimage measurable_snd)
    rw [show U = {θ : Θ | G.real S + η < (fun θ ↦ (densityMeasure (f θ)).real S) θ} from rfl, h_eq]
    exact measurableSet_lt measurable_const
      h_ind_meas.stronglyMeasurable.integral_prod_right.measurable
  set c : ℝ := η ^ 2 / 2
  have hc_pos : 0 < c := by dsimp [c]; positivity
  let E : ℕ → Set (ℕ → ℝ) := fun n ↦
    {ω : ℕ → ℝ | (G.real S + η / 2) * (n : ℝ) ≤
      ∑ i ∈ Finset.range n, S.indicator (1 : ℝ → ℝ) (ω i)}
  let R_num : ℕ → (ℕ → ℝ) → ℝ≥0∞ := fun n ω ↦
    (∫⁻ θ in U, sampleLikelihoodENNReal f n ω θ ∂π₀) / sampleLikelihoodENNReal f n ω θ_star
  have hR_meas : ∀ n : ℕ, Measurable (R_num n) := fun n ↦ by
    have h1 : Measurable (fun p : (ℕ → ℝ) × Θ ↦ sampleLikelihoodENNReal f n p.1 p.2) := by
      simp_rw [sampleLikelihoodENNReal_apply]
      exact Finset.measurable_prod (Finset.range n) fun i _ ↦
        (hf.measurable_uncurry.comp
          (measurable_snd.prodMk ((measurable_pi_apply i).comp measurable_fst))).ennreal_ofReal
    have h2 : Measurable (fun ω : ℕ → ℝ ↦ sampleLikelihoodENNReal f n ω θ_star) := by
      simp_rw [sampleLikelihoodENNReal_apply]
      exact Finset.measurable_prod (Finset.range n) fun i _ ↦
        (hg₀.measurable.comp (measurable_pi_apply i)).ennreal_ofReal
    exact h1.lintegral_prod_right'.div h2
  -- Key Tonelli + likelihood-ratio bound on `(E n)ᶜ` for `n ≥ 1`
  have h_lint_Enc : ∀ n : ℕ, 1 ≤ n →
      ∫⁻ ω in (E n)ᶜ, R_num n ω ∂(iidSampleMeasure f θ_star) ≤
        ENNReal.ofReal (Real.exp (-c * (n : ℝ))) := by
    intro n hn1
    let I : Finset ℕ := Finset.range n
    let D : Set (∀ _ : I, ℝ) :=
      {y | ∑ i : I, S.indicator (1 : ℝ → ℝ) (y i) < (G.real S + η / 2) * (n : ℝ)}
    have hD_meas : MeasurableSet D :=
      measurableSet_lt
        (Finset.measurable_sum Finset.univ fun i _ ↦
          (measurable_const.indicator hS).comp (measurable_pi_apply i))
        measurable_const
    have hpre_D : I.restrict ⁻¹' D = (E n)ᶜ := by
      ext ω
      simp only [D, E, I, Set.mem_preimage, Set.mem_compl_iff, Set.mem_ofPred_eq, not_le,
        Finset.restrict_def]
      rw [Finset.univ_eq_attach,
        Finset.sum_attach (Finset.range n) (fun j ↦ S.indicator (1 : ℝ → ℝ) (ω j))]
    let L_fin : Θ → (∀ _ : I, ℝ) → ℝ≥0∞ := fun θ y ↦ ∏ i : I, ENNReal.ofReal (f θ (y i))
    have hL_fin_meas : Measurable (Function.uncurry L_fin) :=
      Finset.measurable_prod Finset.univ fun i _ ↦
        (hf.measurable_uncurry.comp
          (measurable_fst.prodMk ((measurable_pi_apply i).comp measurable_snd))).ennreal_ofReal
    have hL_swap_meas : Measurable (fun p : (∀ _ : I, ℝ) × Θ ↦ L_fin p.2 p.1) :=
      hL_fin_meas.comp measurable_swap
    have hL_star_meas : Measurable (L_fin θ_star) :=
      hL_fin_meas.comp (measurable_const.prodMk measurable_id)
    let Ψ : (∀ _ : I, ℝ) → ℝ≥0∞ := fun y ↦ (∫⁻ θ in U, L_fin θ y ∂π₀) / L_fin θ_star y
    have hΨ_meas : Measurable Ψ := hL_swap_meas.lintegral_prod_right'.div hL_star_meas
    have hΨ_comp : ∀ ω : ℕ → ℝ, R_num n ω = Ψ (I.restrict ω) := fun ω ↦ by
      dsimp only [R_num, Ψ, L_fin, I]; congr 1
      · refine lintegral_congr fun θ ↦ ?_
        rw [sampleLikelihoodENNReal_apply]
        exact (Finset.prod_attach (Finset.range n) (fun j ↦ ENNReal.ofReal (f θ (ω j)))).symm
      · rw [sampleLikelihoodENNReal_apply]
        exact (Finset.prod_attach (Finset.range n) (fun j ↦ ENNReal.ofReal (f θ_star (ω j)))).symm
    have h_step1 : ∫⁻ ω in (E n)ᶜ, R_num n ω ∂(iidSampleMeasure f θ_star) =
        ∫⁻ y in D, (L_fin θ_star * Ψ) y ∂(Measure.pi fun _ : I ↦ (volume : Measure ℝ)) := by
      rw [← hpre_D]
      have hcongr : ∫⁻ ω in I.restrict ⁻¹' D, R_num n ω ∂(iidSampleMeasure f θ_star) =
          ∫⁻ ω in I.restrict ⁻¹' D, Ψ (I.restrict ω) ∂(iidSampleMeasure f θ_star) :=
        lintegral_congr fun ω ↦ hΨ_comp ω
      rw [hcongr, ← setLIntegral_map hD_meas hΨ_meas (Finset.measurable_restrict I),
        iidSampleMeasure_map_restrict_eq_withDensity hg₀ I,
        setLIntegral_withDensity_eq_setLIntegral_mul _ hL_star_meas hΨ_meas hD_meas]
    have h_step2 : ∀ y : ∀ _ : I, ℝ, (L_fin θ_star * Ψ) y ≤ ∫⁻ θ in U, L_fin θ y ∂π₀ := fun y ↦ by
      dsimp only [Pi.mul_apply, Ψ]; rw [mul_comm]
      have hne_top : L_fin θ_star y ≠ ⊤ := by
        dsimp only [L_fin]
        rw [← ENNReal.ofReal_prod_of_nonneg fun i _ ↦ hg₀.nonneg (y i)]
        exact ENNReal.ofReal_ne_top
      exact ennreal_div_mul_le _ hne_top
    have h_step3 : ∫⁻ y in D, (∫⁻ θ in U, L_fin θ y ∂π₀)
        ∂(Measure.pi fun _ : I ↦ (volume : Measure ℝ)) =
        ∫⁻ θ in U, (iidSampleMeasure f θ) (E n)ᶜ ∂π₀ := by
      rw [lintegral_lintegral_swap hL_swap_meas.aemeasurable]
      refine setLIntegral_congr_fun hU_meas fun θ _ ↦ ?_
      rw [← withDensity_apply _ hD_meas,
        ← iidSampleMeasure_map_restrict_eq_withDensity (hf.isLebesgueDensity θ) I,
        Measure.map_apply (Finset.measurable_restrict I) hD_meas, hpre_D]
    have h_step4 : ∀ θ ∈ U,
        (iidSampleMeasure f θ) (E n)ᶜ ≤ ENNReal.ofReal (Real.exp (-c * (n : ℝ))) := by
      intro θ hθU
      have hgθ := hf.isLebesgueDensity θ
      let _ := hgθ.isProbabilityMeasure_iidSampleMeasure
      have h_sub : (E n)ᶜ ⊆
          {ω : ℕ → ℝ | ∑ i ∈ Finset.range n, S.indicator (1 : ℝ → ℝ) (ω i) ≤
            ((densityMeasure (f θ)).real S - η / 2) * (n : ℝ)} := fun ω hω ↦ by
        simp only [E, Set.mem_compl_iff, Set.mem_ofPred_eq, not_le] at hω ⊢
        have hn_nn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
        have hp_gt : G.real S + η < (densityMeasure (f θ)).real S := hθU
        nlinarith
      have hhoeff := (hoeffding_indicator_tail hgθ hS (by positivity : 0 ≤ η / 2) hn1).2
      have hcexp : -(2 * (η / 2) ^ 2) * (n : ℝ) = -c * (n : ℝ) := by dsimp [c]; ring
      rw [hcexp] at hhoeff
      rw [← ofReal_measureReal (μ := iidSampleMeasure f θ) (s := (E n)ᶜ)]
      exact ENNReal.ofReal_le_ofReal ((measureReal_mono h_sub).trans hhoeff)
    calc ∫⁻ ω in (E n)ᶜ, R_num n ω ∂(iidSampleMeasure f θ_star)
        = ∫⁻ y in D, (L_fin θ_star * Ψ) y ∂(Measure.pi fun _ : I ↦ (volume : Measure ℝ)) := h_step1
      _ ≤ ∫⁻ y in D, (∫⁻ θ in U, L_fin θ y ∂π₀) ∂(Measure.pi fun _ : I ↦ (volume : Measure ℝ)) :=
          lintegral_mono h_step2
      _ = ∫⁻ θ in U, (iidSampleMeasure f θ) (E n)ᶜ ∂π₀ := h_step3
      _ ≤ ∫⁻ _ in U, ENNReal.ofReal (Real.exp (-c * (n : ℝ))) ∂π₀ :=
          setLIntegral_mono_ae aemeasurable_const (ae_of_all _ h_step4)
      _ = ENNReal.ofReal (Real.exp (-c * (n : ℝ))) * π₀ U := setLIntegral_const U _
      _ ≤ ENNReal.ofReal (Real.exp (-c * (n : ℝ))) * 1 :=
          mul_le_mul_right ((measure_mono (subset_univ U)).trans_eq measure_univ) _
      _ = ENNReal.ofReal (Real.exp (-c * (n : ℝ))) := mul_one _
  -- First Borel–Cantelli on the bad event `Bad n := E n ∪ {ω | ofReal (exp (-(c/2) * n)) ≤ R_num}`
  let Bad : ℕ → Set (ℕ → ℝ) := fun n ↦
    E n ∪ {ω : ℕ → ℝ | ENNReal.ofReal (Real.exp (-(c / 2) * (n : ℝ))) ≤ R_num n ω}
  have hBad_sum : (∑' n : ℕ, (iidSampleMeasure f θ_star) (Bad n)) ≠ ⊤ := by
    let _ := hg₀.isProbabilityMeasure_iidSampleMeasure
    have hBad_le : ∀ n : ℕ, (iidSampleMeasure f θ_star) (Bad n) ≤
        2 * ENNReal.ofReal (Real.exp (-(c / 2) * (n : ℝ))) := by
      intro n
      by_cases hn0 : n = 0
      · subst hn0
        simp only [Nat.cast_zero, mul_zero, Real.exp_zero, ENNReal.ofReal_one, mul_one]
        exact (measure_mono (subset_univ _)).trans (by rw [measure_univ]; norm_num)
      · have hn1 : 1 ≤ n := Nat.pos_of_ne_zero hn0
        have h_union : Bad n = E n ∪ ((E n)ᶜ ∩
            {ω : ℕ → ℝ | ENNReal.ofReal (Real.exp (-(c / 2) * (n : ℝ))) ≤ R_num n ω}) := by
          ext ω; by_cases hω : ω ∈ E n <;> simp [Bad, hω]
        have hEn_le : (iidSampleMeasure f θ_star) (E n) ≤
            ENNReal.ofReal (Real.exp (-(c / 2) * (n : ℝ))) := by
          have hhoeff := (hoeffding_indicator_tail hg₀ hS (by positivity : 0 ≤ η / 2) hn1).1
          have hcexp : -(2 * (η / 2) ^ 2) * (n : ℝ) = -c * (n : ℝ) := by dsimp [c]; ring
          rw [hcexp] at hhoeff
          have hmono_exp : Real.exp (-c * (n : ℝ)) ≤ Real.exp (-(c / 2) * (n : ℝ)) :=
            Real.exp_le_exp.mpr (by have := Nat.cast_nonneg (α := ℝ) n; nlinarith)
          rw [← ofReal_measureReal]
          exact ENNReal.ofReal_le_ofReal (hhoeff.trans hmono_exp)
        set thr : ℝ≥0∞ := ENNReal.ofReal (Real.exp (-(c / 2) * (n : ℝ)))
        have hthr_ne0 : thr ≠ 0 := (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne'
        have hthr_netop : thr ≠ ⊤ := ENNReal.ofReal_ne_top
        have hmarkov := mul_meas_ge_le_lintegral₀
          (μ := (iidSampleMeasure f θ_star).restrict (E n)ᶜ) (hR_meas n).aemeasurable thr
        rw [Measure.restrict_apply (measurableSet_le measurable_const (hR_meas n)),
          Set.inter_comm] at hmarkov
        have hprod_exp : ENNReal.ofReal (Real.exp (-c * (n : ℝ))) = thr * thr := by
          dsimp [thr]; rw [← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add]; congr 2; ring
        have hEnc_le : (iidSampleMeasure f θ_star)
            ((E n)ᶜ ∩ {ω : ℕ → ℝ | thr ≤ R_num n ω}) ≤ thr :=
          (ENNReal.mul_le_mul_iff_right hthr_ne0 hthr_netop).mp
            (hmarkov.trans ((h_lint_Enc n hn1).trans_eq hprod_exp))
        rw [h_union]
        exact (measure_union_le _ _).trans ((add_le_add hEn_le hEnc_le).trans_eq (two_mul thr).symm)
    refine ne_top_of_le_ne_top ?_ (tsum_le_tsum hBad_le)
    rw [ENNReal.tsum_mul_left]
    exact ENNReal.mul_ne_top (by norm_num) (tsum_ofReal_exp_neg_mul_lt_top (half_pos hc_pos)).ne
  -- Combine Borel–Cantelli numerator bound with Barron's KL denominator bound (`d = c / 4`)
  have hbc := ae_eventually_notMem hBad_sum
  have hbarron := ae_eventually_posteriorMarginalENNReal_gt_exp_neg hf hkls
    (d := c / 4) (by positivity)
  filter_upwards [ae_forall_pos_sampleLikelihood_true hf θ_star, hbc, hbarron]
    with ω hω_star hω_bc ⟨hω_Z, hω_den⟩
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
    (tendsto_exp_neg_mul_nat (by positivity : 0 < c / 4))
  filter_upwards [hω_bc, hω_den] with n hn_notBad hn_den
  have hn_lt : R_num n ω < ENNReal.ofReal (Real.exp (-(c / 2) * (n : ℝ))) := by
    simp only [Bad, Set.mem_union, Set.mem_ofPred_eq, not_or, not_le] at hn_notBad
    exact hn_notBad.2
  have hL_star_pos : 0 < sampleLikelihood f n ω θ_star := hω_star n
  have hL_star_enn : sampleLikelihoodENNReal f n ω θ_star =
      ENNReal.ofReal (sampleLikelihood f n ω θ_star) :=
    hf.sampleLikelihoodENNReal_eq_ofReal n ω θ_star
  have hL_star_ne0 : sampleLikelihoodENNReal f n ω θ_star ≠ 0 := by
    rw [hL_star_enn]; exact (ENNReal.ofReal_pos.mpr hL_star_pos).ne'
  have hL_star_netop : sampleLikelihoodENNReal f n ω θ_star ≠ ⊤ := by
    rw [hL_star_enn]; exact ENNReal.ofReal_ne_top
  have hnum_le_enn : ∫⁻ θ in U, sampleLikelihoodENNReal f n ω θ ∂π₀ ≤
      ENNReal.ofReal (Real.exp (-(c / 2) * (n : ℝ)) * sampleLikelihood f n ω θ_star) := by
    dsimp only [R_num] at hn_lt
    have hmul := (ENNReal.div_le_iff_le_mul (Or.inl hL_star_ne0) (Or.inl hL_star_netop)).mp
      hn_lt.le
    rwa [hL_star_enn, ← ENNReal.ofReal_mul (Real.exp_nonneg _)] at hmul
  have hnum_toReal_le :
      (∫⁻ θ in U, sampleLikelihoodENNReal f n ω θ ∂π₀).toReal ≤
        Real.exp (-(c / 2) * (n : ℝ)) * sampleLikelihood f n ω θ_star := by
    have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top hnum_le_enn
    rwa [ENNReal.toReal_ofReal (mul_nonneg (Real.exp_nonneg _) hL_star_pos.le)] at h
  have hden_pos : 0 < Real.exp (-(c / 4) * (n : ℝ)) * sampleLikelihood f n ω θ_star :=
    mul_pos (Real.exp_pos _) hL_star_pos
  calc (posteriorMeasure f π₀ n ω).real U
      ≤ (∫⁻ θ in U, sampleLikelihoodENNReal f n ω θ ∂π₀).toReal /
          (posteriorMarginalENNReal f π₀ n ω).toReal :=
        posteriorMeasure_real_apply_le_div f π₀ (hω_Z n).1 (hω_Z n).2 hU_meas Subset.rfl
    _ ≤ (Real.exp (-(c / 2) * (n : ℝ)) * sampleLikelihood f n ω θ_star) /
          (posteriorMarginalENNReal f π₀ n ω).toReal :=
        div_le_div_of_nonneg_right hnum_toReal_le ENNReal.toReal_nonneg
    _ ≤ (Real.exp (-(c / 2) * (n : ℝ)) * sampleLikelihood f n ω θ_star) /
          (Real.exp (-(c / 4) * (n : ℝ)) * sampleLikelihood f n ω θ_star) :=
        div_le_div_of_nonneg_left (mul_nonneg (Real.exp_nonneg _) hL_star_pos.le)
          hden_pos hn_den.le
    _ = Real.exp (-(c / 4) * (n : ℝ)) := by
        rw [mul_div_mul_right _ _ hL_star_pos.ne', ← Real.exp_sub]; congr 1; ring

private lemma tendsto_sum_zero {α : Type*} (s : Finset α) {g : α → ℕ → ℝ}
    (hg : ∀ a ∈ s, Tendsto (g a) atTop (𝓝 0)) :
    Tendsto (fun n ↦ ∑ a ∈ s, g a n) atTop (𝓝 0) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert b t hbt ih =>
    simp_rw [Finset.sum_insert hbt]
    simpa using (hg b (Finset.mem_insert_self b t)).add
      (ih fun a ha ↦ hg a (Finset.mem_insert_of_mem ha))

/-- **Schwartz's weak posterior consistency theorem**: for any measurable parametric density model
`f` on `ℝ` and proper prior `π₀`, if `θ_star` lies in the Kullback–Leibler support of `π₀`, then
the Bayesian posterior is weakly consistent at `θ_star` in the Lévy–Prokhorov metric. -/
theorem schwartz_weak_consistency {Θ : Type*} [MeasurableSpace Θ]
    {f : Θ → ℝ → ℝ} (hf : IsDensityModel f) {π₀ : Measure Θ} [IsProbabilityMeasure π₀]
    {θ_star : Θ} (hkls : IsInKLS f π₀ θ_star) :
    IsWeaklyConsistentAt f π₀ θ_star := by
  rw [isWeaklyConsistentAt_iff]
  intro ε hε
  have hg₀ := hf.isLebesgueDensity θ_star
  set G : Measure ℝ := densityMeasure (f θ_star)
  let _ : IsProbabilityMeasure G := hg₀.isProbabilityMeasure_densityMeasure
  obtain ⟨M, J, η, hη_pos, hJ_meas, hgrid⟩ := exists_levyProkhorov_grid G (half_pos hε)
  let U : Fin M → Set Θ :=
    fun r ↦ {θ : Θ | G.real (J r) + η < (densityMeasure (f θ)).real (J r)}
  have h_sub : {θ : Θ | ε < weakDist (densityMeasure (f θ)) G} ⊆ ⋃ r : Fin M, U r := by
    intro θ hθ
    by_contra hnot
    rw [Set.mem_iUnion, not_exists] at hnot
    let _ : IsProbabilityMeasure (densityMeasure (f θ)) :=
      (hf.isLebesgueDensity θ).isProbabilityMeasure_densityMeasure
    have hle : weakDist (densityMeasure (f θ)) G ≤ ε / 2 :=
      hgrid (densityMeasure (f θ)) fun r ↦ not_lt.mp (hnot r)
    have hgt : ε < weakDist (densityMeasure (f θ)) G := hθ
    linarith
  have hae_each : ∀ᵐ ω ∂(iidSampleMeasure f θ_star), ∀ r : Fin M,
      Tendsto (fun n ↦ (posteriorMeasure f π₀ n ω).real (U r)) atTop (𝓝 0) :=
    ae_all_iff.mpr fun r ↦ tendsto_posteriorMeasure_set_excess hf hkls (hJ_meas r) hη_pos
  filter_upwards [hae_each] with ω hω
  refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun n ↦ ?_)
    (tendsto_sum_zero Finset.univ fun r _ ↦ hω r)
  let _ := hf.isProbabilityMeasure_posteriorMeasure π₀ n ω
  calc (posteriorMeasure f π₀ n ω).real {θ : Θ | ε < weakDist (densityMeasure (f θ)) G}
      ≤ (posteriorMeasure f π₀ n ω).real (⋃ r : Fin M, U r) := measureReal_mono h_sub
    _ = (posteriorMeasure f π₀ n ω).real (⋃ r ∈ (Finset.univ : Finset (Fin M)), U r) := by simp
    _ ≤ ∑ r : Fin M, (posteriorMeasure f π₀ n ω).real (U r) :=
        measureReal_biUnion_finset_le Finset.univ U

/-! ### 3. Sequential identifiability and posterior predictive consistency -/

/-- **Posterior consistency from sequential identifiability**: if `θ_star` lies in the
Kullback–Leibler support of `π₀` and `f` is sequentially identifiable at `θ_star`, then the
posterior measure is consistent at `θ_star` in the parameter metric. -/
theorem isPosteriorConsistentAt_of_isSeqIdentifiableAt
    {Θ : Type*} [PseudoMetricSpace Θ] [MeasurableSpace Θ]
    {f : Θ → ℝ → ℝ} (hf : IsDensityModel f) {π₀ : Measure Θ} [IsProbabilityMeasure π₀]
    {θ_star : Θ} (hkls : IsInKLS f π₀ θ_star) (hseq : IsSeqIdentifiableAt f θ_star) :
    IsPosteriorConsistentAt f π₀ θ_star := by
  rw [isPosteriorConsistentAt_iff]
  intro ε hε
  obtain ⟨δ, hδ_pos, hδ⟩ := hseq.exists_weakDist_le_imp_dist_lt hε
  filter_upwards [isWeaklyConsistentAt_iff.mp (schwartz_weak_consistency hf hkls) δ hδ_pos]
    with ω hω
  refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun n ↦ ?_) hω
  let _ := hf.isProbabilityMeasure_posteriorMeasure π₀ n ω
  exact measureReal_mono fun θ hθ ↦ lt_of_not_ge fun hle ↦ (hδ θ hle).not_ge hθ

/-- **Predictive density consistency from Hellinger posterior consistency**: if the posterior is
Hellinger consistent at `θ_star`, then the posterior predictive density converges almost surely in
Hellinger distance to `f θ_star`. -/
theorem tendsto_posteriorPredictiveDensity_of_isHellingerConsistentAt
    {Θ : Type*} [MeasurableSpace Θ] {f : Θ → ℝ → ℝ} (hf : IsDensityModel f)
    {π₀ : Measure Θ} [IsProbabilityMeasure π₀] {θ_star : Θ}
    (hcons : IsHellingerConsistentAt f π₀ θ_star) :
    ∀ᵐ ω ∂(iidSampleMeasure f θ_star),
      Tendsto (fun n ↦ densityHellingerDist (posteriorPredictiveDensity f π₀ n ω) (f θ_star))
        atTop (𝓝 0) := by
  have hg₀ := hf.isLebesgueDensity θ_star
  let rad : ℕ → ℝ := fun k ↦ 1 / ((k : ℝ) + 1)
  have hrad_pos : ∀ k : ℕ, 0 < rad k := fun k ↦ by dsimp [rad]; positivity
  have hae_all : ∀ᵐ ω ∂(iidSampleMeasure f θ_star), ∀ k : ℕ,
      Tendsto (fun n ↦ (posteriorMeasure f π₀ n ω).real
        {θ : Θ | rad k ≤ densityHellingerDist (f θ) (f θ_star)}) atTop (𝓝 0) :=
    ae_all_iff.mpr fun k ↦ isHellingerConsistentAt_iff.mp hcons (rad k) (hrad_pos k)
  filter_upwards [hae_all] with ω hω
  rw [tendsto_order]
  refine ⟨fun r hr ↦ Eventually.of_forall fun _ ↦
    lt_of_lt_of_le hr (densityHellingerDist_nonneg _ _), fun r hr ↦ ?_⟩
  have hr2 : 0 < r ^ 2 := sq_pos_of_pos hr
  obtain ⟨k, hk⟩ := eventually_atTop.mp
    ((tendsto_order.mp tendsto_one_div_add_atTop_nhds_zero_nat).2 (r / 2) (half_pos hr))
  have hrad_sq : rad k ^ 2 < r ^ 2 / 4 := by
    have h1 := pow_lt_pow_left₀ (hk k le_rfl) (hrad_pos k).le (by decide : 2 ≠ 0)
    linarith [show (r / 2) ^ 2 = r ^ 2 / 4 by ring]
  filter_upwards [(tendsto_order.mp (hω k)).2 (r ^ 2 / 4) (by positivity)] with n hn_tail
  let _ := hf.isProbabilityMeasure_posteriorMeasure π₀ n ω
  have hbound := hf.sq_densityHellingerDist_mixtureDensity_le_add_tail
    (posteriorMeasure f π₀ n ω) hg₀ (hrad_pos k).le
  rw [← posteriorPredictiveDensity_def] at hbound
  have hsq_lt : densityHellingerDist (posteriorPredictiveDensity f π₀ n ω) (f θ_star) ^ 2 <
      r ^ 2 := by linarith
  by_contra hge
  linarith [pow_le_pow_left₀ hr.le (not_lt.mp hge) 2]

/-- **General parametric posterior and predictive consistency**: under parameter–Hellinger metric
equivalence `IsMetricHellingerEquiv f`, Kullback–Leibler support `IsInKLS f π₀ θ_star`, and
sequential identifiability `IsSeqIdentifiableAt f θ_star`, the posterior measure is parameter
consistent at `θ_star` and the posterior predictive density converges almost surely in Hellinger
distance to `f θ_star`. -/
theorem general_parametric_consistency
    {Θ : Type*} [PseudoMetricSpace Θ] [MeasurableSpace Θ]
    {f : Θ → ℝ → ℝ} (hf : IsDensityModel f) {π₀ : Measure Θ} [IsProbabilityMeasure π₀]
    (hequiv : IsMetricHellingerEquiv f) {θ_star : Θ} (hkls : IsInKLS f π₀ θ_star)
    (hseq : IsSeqIdentifiableAt f θ_star) :
    IsPosteriorConsistentAt f π₀ θ_star ∧
      ∀ᵐ ω ∂(iidSampleMeasure f θ_star),
        Tendsto (fun n ↦ densityHellingerDist (posteriorPredictiveDensity f π₀ n ω) (f θ_star))
          atTop (𝓝 0) := by
  have hpost := isPosteriorConsistentAt_of_isSeqIdentifiableAt hf hkls hseq
  have hhell := (hf.isPosteriorConsistentAt_iff_isHellingerConsistentAt π₀ hequiv θ_star).mp hpost
  exact ⟨hpost, tendsto_posteriorPredictiveDensity_of_isHellingerConsistentAt hf hhell⟩

/-! ### 4. Hellinger half-affinity bound and Walker–Hjort consistency condition -/

private lemma sqrt_div_mul_self_eq_sqrt_mul {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    √(a / b) * b = √(a * b) := by
  rcases eq_or_lt_of_le hb with rfl | hb_pos
  · simp
  · calc √(a / b) * b
        = √(a / b) * √(b ^ 2) := by rw [Real.sqrt_sq hb_pos.le]
      _ = √(a / b * b ^ 2) := (Real.sqrt_mul (div_nonneg ha hb_pos.le) (b ^ 2)).symm
      _ = √(a * b) := by congr 1; field_simp [hb_pos.ne']

/-- **Exponential decay and integrability of the integrated root-likelihood ratio on Hellinger
complements**: for any finite measure `π₀`, `ε > 0`, and subset
`B ⊆ {θ | ε ≤ densityHellingerDist (f θ) (f θ_star)}`, almost surely under
`iidSampleMeasure f θ_star`, eventually `θ ↦ √(sampleLikelihood f n ω θ / ...)` is integrable on
`B` and its integral is strictly less than `exp (-(ε^2 / 4) * n)`. -/
theorem ae_eventually_integrableOn_and_integral_sqrt_likelihoodRatio_lt
    {Θ : Type*} [MeasurableSpace Θ] {f : Θ → ℝ → ℝ} (hf : IsDensityModel f)
    {π₀ : Measure Θ} [IsFiniteMeasure π₀] {θ_star : Θ} {ε : ℝ} (hε : 0 < ε)
    {B : Set Θ} (hB_sub : B ⊆ {θ : Θ | ε ≤ densityHellingerDist (f θ) (f θ_star)}) :
    ∀ᵐ ω ∂(iidSampleMeasure f θ_star),
      ∀ᶠ n : ℕ in atTop,
        IntegrableOn (fun θ ↦ √(sampleLikelihood f n ω θ / sampleLikelihood f n ω θ_star)) B π₀ ∧
        ∫ θ in B, √(sampleLikelihood f n ω θ / sampleLikelihood f n ω θ_star) ∂π₀ <
          Real.exp (-(ε ^ 2 / 4) * (n : ℝ)) := by
  have hg₀ := hf.isLebesgueDensity θ_star
  let G : Measure ℝ := densityMeasure (f θ_star)
  let _ : IsProbabilityMeasure G := hg₀.isProbabilityMeasure_densityMeasure
  let _ : IsProbabilityMeasure (iidSampleMeasure f θ_star) :=
    hg₀.isProbabilityMeasure_iidSampleMeasure
  have h_aff_le : ∀ θ ∈ B, ∫ x, √(f θ x / f θ_star x) ∂G ≤ Real.exp (-(ε ^ 2 / 2)) := by
    intro θ hθB
    have hgθ := hf.isLebesgueDensity θ
    have hdh_sq : ε ^ 2 ≤ densityHellingerDist (f θ) (f θ_star) ^ 2 :=
      pow_le_pow_left₀ hε.le (hB_sub hθB) 2
    rw [sq_densityHellingerDist_eq_two_sub_two_integral_sqrt_mul hgθ hg₀] at hdh_sq
    have h_int_eq : ∫ x, √(f θ x / f θ_star x) ∂G = ∫ x, √(f θ x * f θ_star x) := by
      rw [hg₀.integral_densityMeasure]
      exact integral_congr_ae (ae_of_all _ fun x ↦
        sqrt_div_mul_self_eq_sqrt_mul (hgθ.nonneg x) (hg₀.nonneg x))
    rw [h_int_eq]
    linarith [Real.add_one_le_exp (-(ε ^ 2 / 2))]
  let Φ : ℕ → (ℕ → ℝ) → Θ → ℝ≥0∞ :=
    fun n ω θ ↦ ENNReal.ofReal √(sampleLikelihood f n ω θ / sampleLikelihood f n ω θ_star)
  have hΦ_meas : ∀ n : ℕ, Measurable (Function.uncurry (Φ n)) := fun n ↦ by
    have h1 : Measurable (fun p : (ℕ → ℝ) × Θ ↦ sampleLikelihood f n p.1 p.2) := by
      simp_rw [sampleLikelihood_apply]
      exact Finset.measurable_prod (Finset.range n) fun i _ ↦
        hf.measurable_uncurry.comp
          (measurable_snd.prodMk ((measurable_pi_apply i).comp measurable_fst))
    have h2 : Measurable (fun p : (ℕ → ℝ) × Θ ↦ sampleLikelihood f n p.1 θ_star) := by
      simp_rw [sampleLikelihood_apply]
      exact Finset.measurable_prod (Finset.range n) fun i _ ↦
        hg₀.measurable.comp ((measurable_pi_apply i).comp measurable_fst)
    exact (h1.div h2).sqrt.ennreal_ofReal
  let Q_lint : ℕ → (ℕ → ℝ) → ℝ≥0∞ := fun n ω ↦ ∫⁻ θ in B, Φ n ω θ ∂π₀
  have hQ_meas : ∀ n : ℕ, Measurable (Q_lint n) := fun n ↦ (hΦ_meas n).lintegral_prod_right'
  have hQ_expect : ∀ n : ℕ,
      ∫⁻ ω, Q_lint n ω ∂(iidSampleMeasure f θ_star) ≤
        π₀ B * ENNReal.ofReal (Real.exp (-(ε ^ 2 / 2) * (n : ℝ))) := by
    intro n
    let I : Finset ℕ := Finset.range n
    let _ : ∀ _ : ℕ, IsProbabilityMeasure G := fun _ ↦ inferInstance
    let _ : ∀ _ : I, SigmaFinite G := fun _ ↦ inferInstance
    dsimp only [Q_lint]
    rw [lintegral_lintegral_swap (hΦ_meas n).aemeasurable]
    have h_inner : ∀ θ ∈ B,
        ∫⁻ ω, Φ n ω θ ∂(iidSampleMeasure f θ_star) ≤
          ENNReal.ofReal (Real.exp (-(ε ^ 2 / 2) * (n : ℝ))) := by
      intro θ hθB
      have hgθ := hf.isLebesgueDensity θ
      let h_θ : ℝ → ℝ := fun x ↦ √(f θ x / f θ_star x)
      have hh_meas : Measurable h_θ := (hgθ.measurable.div hg₀.measurable).sqrt
      have hh_int : Integrable h_θ G := by
        change Integrable h_θ (densityMeasure (f θ_star))
        rw [densityMeasure_def, integrable_withDensity_iff hg₀.measurable.ennreal_ofReal
          (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
        refine (integrable_sqrt_mul hgθ hg₀).congr (ae_of_all _ fun x ↦ ?_)
        dsimp only [h_θ]
        rw [ENNReal.toReal_ofReal (hg₀.nonneg x),
          sqrt_div_mul_self_eq_sqrt_mul (hgθ.nonneg x) (hg₀.nonneg x)]
      let P_fin : (∀ _ : I, ℝ) → ℝ := fun y ↦ ∏ i : I, h_θ (y i)
      have hP_meas : Measurable P_fin :=
        Finset.measurable_prod Finset.univ fun i _ ↦ hh_meas.comp (measurable_pi_apply i)
      have hΦ_eq : ∀ ω : ℕ → ℝ, Φ n ω θ = ENNReal.ofReal (P_fin (I.restrict ω)) := fun ω ↦ by
        dsimp only [Φ, P_fin, h_θ, I]; congr 1
        rw [sampleLikelihood_apply, sampleLikelihood_apply, ← Finset.prod_div_distrib,
          Real.sqrt_prod _ fun i _ ↦ div_nonneg (hgθ.nonneg _) (hg₀.nonneg _)]
        exact (Finset.prod_attach (Finset.range n)
          (fun j ↦ √(f θ (ω j) / f θ_star (ω j)))).symm
      have hmap : (iidSampleMeasure f θ_star).map I.restrict = Measure.pi (fun _ : I ↦ G) := by
        rw [iidSampleMeasure_def]
        exact Measure.infinitePi_map_restrict (fun _ : ℕ ↦ G)
      have hcard : Fintype.card I = n := by simp [I]
      rw [lintegral_congr hΦ_eq,
        ← lintegral_map hP_meas.ennreal_ofReal (Finset.measurable_restrict I), hmap,
        ← ofReal_integral_eq_lintegral_ofReal (Integrable.fintype_prod fun _ ↦ hh_int)
          (ae_of_all _ fun y ↦ Finset.prod_nonneg fun _ _ ↦ Real.sqrt_nonneg _),
        integral_fintype_prod_eq_pow, hcard]
      exact ENNReal.ofReal_le_ofReal
        ((pow_le_pow_left₀ (integral_nonneg fun _ ↦ Real.sqrt_nonneg _) (h_aff_le θ hθB) n).trans_eq
          (by rw [← Real.exp_nat_mul]; congr 1; ring))
    calc ∫⁻ θ in B, (∫⁻ ω, Φ n ω θ ∂(iidSampleMeasure f θ_star)) ∂π₀
        ≤ ∫⁻ _ in B, ENNReal.ofReal (Real.exp (-(ε ^ 2 / 2) * (n : ℝ))) ∂π₀ :=
          setLIntegral_mono_ae aemeasurable_const (ae_of_all _ h_inner)
      _ = ENNReal.ofReal (Real.exp (-(ε ^ 2 / 2) * (n : ℝ))) * π₀ B := setLIntegral_const B _
      _ = π₀ B * ENNReal.ofReal (Real.exp (-(ε ^ 2 / 2) * (n : ℝ))) := mul_comm _ _
  let Bad : ℕ → Set (ℕ → ℝ) := fun n ↦
    {ω : ℕ → ℝ | ENNReal.ofReal (Real.exp (-(ε ^ 2 / 4) * (n : ℝ))) ≤ Q_lint n ω}
  have hBad_sum : (∑' n : ℕ, (iidSampleMeasure f θ_star) (Bad n)) ≠ ⊤ := by
    have hBad_le : ∀ n : ℕ, (iidSampleMeasure f θ_star) (Bad n) ≤
        π₀ B * ENNReal.ofReal (Real.exp (-(ε ^ 2 / 4) * (n : ℝ))) := fun n ↦ by
      set thr : ℝ≥0∞ := ENNReal.ofReal (Real.exp (-(ε ^ 2 / 4) * (n : ℝ)))
      have hthr_ne0 : thr ≠ 0 := (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne'
      have hthr_netop : thr ≠ ⊤ := ENNReal.ofReal_ne_top
      have hmarkov := mul_meas_ge_le_lintegral₀
        (μ := iidSampleMeasure f θ_star) (hQ_meas n).aemeasurable thr
      have hprod_exp : ENNReal.ofReal (Real.exp (-(ε ^ 2 / 2) * (n : ℝ))) = thr * thr := by
        dsimp [thr]; rw [← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add]; congr 2; ring
      have hle : thr * (iidSampleMeasure f θ_star) (Bad n) ≤ thr * (π₀ B * thr) :=
        hmarkov.trans ((hprod_exp ▸ hQ_expect n).trans_eq (by ring))
      exact (ENNReal.mul_le_mul_iff_right hthr_ne0 hthr_netop).mp hle
    refine ne_top_of_le_ne_top ?_ (tsum_le_tsum hBad_le)
    rw [ENNReal.tsum_mul_left]
    exact ENNReal.mul_ne_top (measure_lt_top π₀ B).ne
      (tsum_ofReal_exp_neg_mul_lt_top (by positivity : 0 < ε ^ 2 / 4)).ne
  filter_upwards [ae_eventually_notMem hBad_sum] with ω hω
  filter_upwards [hω] with n hn
  simp only [Bad, Set.mem_ofPred_eq, not_le] at hn
  dsimp only [Q_lint, Φ] at hn
  have hm_sqrt : Measurable (fun θ ↦ √(sampleLikelihood f n ω θ / sampleLikelihood f n ω θ_star)) :=
    ((hf.measurable_sampleLikelihood n ω).div measurable_const).sqrt
  have hint_B : IntegrableOn
      (fun θ ↦ √(sampleLikelihood f n ω θ / sampleLikelihood f n ω θ_star)) B π₀ := by
    refine ⟨hm_sqrt.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun _ ↦ Real.sqrt_nonneg _)]
    exact hn.trans_le le_top
  refine ⟨hint_B, ?_⟩
  rw [← ofReal_integral_eq_lintegral_ofReal hint_B (ae_of_all _ fun _ ↦ Real.sqrt_nonneg _)] at hn
  exact (ENNReal.ofReal_lt_ofReal_iff (Real.exp_pos _)).mp hn

/-- **Exponential decay of the integrated root-likelihood ratio on Hellinger complements**: for any
finite measure `π₀`, `ε > 0`, and subset `B ⊆ {θ | ε ≤ densityHellingerDist (f θ) (f θ_star)}`,
almost surely under `iidSampleMeasure f θ_star`, eventually the integral of
`√(sampleLikelihood f n ω θ / sampleLikelihood f n ω θ_star)` over `B` is strictly less than
`exp (-(ε^2 / 4) * n)`. -/
theorem ae_eventually_integral_sqrt_likelihoodRatio_lt
    {Θ : Type*} [MeasurableSpace Θ] {f : Θ → ℝ → ℝ} (hf : IsDensityModel f)
    {π₀ : Measure Θ} [IsFiniteMeasure π₀] {θ_star : Θ} {ε : ℝ} (hε : 0 < ε)
    {B : Set Θ} (hB_sub : B ⊆ {θ : Θ | ε ≤ densityHellingerDist (f θ) (f θ_star)}) :
    ∀ᵐ ω ∂(iidSampleMeasure f θ_star),
      ∀ᶠ n : ℕ in atTop,
        ∫ θ in B, √(sampleLikelihood f n ω θ / sampleLikelihood f n ω θ_star) ∂π₀ <
          Real.exp (-(ε ^ 2 / 4) * (n : ℝ)) := by
  filter_upwards [ae_eventually_integrableOn_and_integral_sqrt_likelihoodRatio_lt
    (π₀ := π₀) hf hε hB_sub] with ω hω
  filter_upwards [hω] with n hn using hn.2

/-- **Equivalence of multiplicative and log-likelihood forms of the Walker–Hjort condition**: for
`n ≥ 1` and strictly positive density evaluations `f_hat i > 0` and `f_star i > 0` across
`i ∈ Finset.range n`, the root-likelihood product bound `∏ √(f_hat i / f_star i) < exp (c * n / 2)`
is equivalent to the average log-likelihood ratio bound `(1 / n) * ∑ log (f_hat i / f_star i) < c`.
-/
theorem walker_hjort_condition_iff {n : ℕ} (hn : 1 ≤ n) {f_hat f_star : ℕ → ℝ}
    (h_hat : ∀ i ∈ Finset.range n, 0 < f_hat i)
    (h_star : ∀ i ∈ Finset.range n, 0 < f_star i) (c : ℝ) :
    (∏ i ∈ Finset.range n, √(f_hat i / f_star i)) < Real.exp (c * (n : ℝ) / 2) ↔
      (1 / (n : ℝ)) * ∑ i ∈ Finset.range n, Real.log (f_hat i / f_star i) < c := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hprod_eq : (∏ i ∈ Finset.range n, √(f_hat i / f_star i)) =
      Real.exp ((∑ i ∈ Finset.range n, Real.log (f_hat i / f_star i)) / 2) := by
    rw [Finset.sum_div, Real.exp_sum]
    refine Finset.prod_congr rfl fun i hi ↦ ?_
    have hr_pos : 0 < f_hat i / f_star i := div_pos (h_hat i hi) (h_star i hi)
    have hsq : (Real.exp (Real.log (f_hat i / f_star i) / 2)) ^ 2 = f_hat i / f_star i := by
      rw [sq, ← Real.exp_add, add_halves, Real.exp_log hr_pos]
    calc √(f_hat i / f_star i)
        = √((Real.exp (Real.log (f_hat i / f_star i) / 2)) ^ 2) := by rw [hsq]
      _ = Real.exp (Real.log (f_hat i / f_star i) / 2) := Real.sqrt_sq (Real.exp_nonneg _)
  rw [hprod_eq, Real.exp_lt_exp]
  constructor <;> intro h
  · rw [one_div, inv_mul_lt_iff₀ hn_pos]; linarith
  · rw [one_div, inv_mul_lt_iff₀ hn_pos] at h; linarith

/-- **Posterior tail decay on a fixed Hellinger complement under a restricted Walker–Hjort bound**:
if `θ_star` lies in the Kullback–Leibler support of `π₀` and `θ_hat n ω` upper-bounds
`sampleLikelihood f n ω` on `{θ | ε ≤ densityHellingerDist (f θ) (f θ_star)}` while satisfying the
multiplicative Walker–Hjort growth bound eventually almost surely for every `c > 0`, then the
posterior mass of `{θ | ε ≤ densityHellingerDist (f θ) (f θ_star)}` tends to `0` almost surely. -/
theorem tendsto_posteriorMeasure_hellingerCompl_of_walkerHjort
    {Θ : Type*} [MeasurableSpace Θ] {f : Θ → ℝ → ℝ} (hf : IsDensityModel f)
    {π₀ : Measure Θ} [IsProbabilityMeasure π₀] {θ_star : Θ} (hkls : IsInKLS f π₀ θ_star)
    {ε : ℝ} (hε : 0 < ε) {θ_hat : ℕ → (ℕ → ℝ) → Θ}
    (hmle : ∀ (n : ℕ) (ω : ℕ → ℝ) (θ : Θ),
      ε ≤ densityHellingerDist (f θ) (f θ_star) →
      sampleLikelihood f n ω θ ≤ sampleLikelihood f n ω (θ_hat n ω))
    (hwh : ∀ c : ℝ, 0 < c → ∀ᵐ ω ∂(iidSampleMeasure f θ_star), ∀ᶠ n : ℕ in atTop,
      (∏ i ∈ Finset.range n, √(f (θ_hat n ω) (ω i) / f θ_star (ω i))) <
        Real.exp (c * (n : ℝ) / 2)) :
    ∀ᵐ ω ∂(iidSampleMeasure f θ_star),
      Tendsto (fun n ↦ (posteriorMeasure f π₀ n ω).real
        {θ : Θ | ε ≤ densityHellingerDist (f θ) (f θ_star)}) atTop (𝓝 0) := by
  have hg₀ := hf.isLebesgueDensity θ_star
  set S : Set Θ := {θ : Θ | ε ≤ densityHellingerDist (f θ) (f θ_star)}
  have hS_meas : MeasurableSet S := hf.measurableSet_le_densityHellingerDist hg₀ ε
  have hae_num := ae_eventually_integrableOn_and_integral_sqrt_likelihoodRatio_lt
    (π₀ := π₀) hf hε (B := S) Subset.rfl
  have hae_wh := hwh (ε ^ 2 / 4) (by positivity)
  have hae_bar := ae_barron_core hf hkls (d := ε ^ 2 / 16) (by positivity)
  filter_upwards [hae_num, hae_wh, hae_bar] with ω hn_num hn_wh ⟨hω_star, hω_Z, hn_den⟩
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
    (tendsto_exp_neg_mul_nat (by positivity : 0 < ε ^ 2 / 16))
  filter_upwards [hn_num, hn_wh, hn_den] with n ⟨hint_sqrt, hlt_sqrt⟩ hlt_wh hgt_den
  have hL_nn : ∀ θ, 0 ≤ sampleLikelihood f n ω θ := sampleLikelihood_nonneg hf n ω
  have hL_star_pos : 0 < sampleLikelihood f n ω θ_star := sampleLikelihood_pos_of_forall n hω_star
  let ratio : Θ → ℝ := fun θ ↦ sampleLikelihood f n ω θ / sampleLikelihood f n ω θ_star
  have hratio_int_S : IntegrableOn ratio S π₀ :=
    ((integrable_sampleLikelihood_of_marginal_ne_top hf (hω_Z n).2).div_const _).integrableOn
  have hhat_prod_eq : √(ratio (θ_hat n ω)) =
      ∏ i ∈ Finset.range n, √(f (θ_hat n ω) (ω i) / f θ_star (ω i)) := by
    dsimp only [ratio]
    rw [sampleLikelihood_apply, sampleLikelihood_apply, ← Finset.prod_div_distrib,
      Real.sqrt_prod _ fun i _ ↦ div_nonneg ((hf.isLebesgueDensity _).nonneg _) (hω_star i).le]
  have h_pt : ∀ θ ∈ S, ratio θ ≤ √(ratio (θ_hat n ω)) * √(ratio θ) := fun θ hθS ↦ by
    have hr_nn : 0 ≤ ratio θ := div_nonneg (hL_nn θ) hL_star_pos.le
    have hr_le : ratio θ ≤ ratio (θ_hat n ω) :=
      div_le_div_of_nonneg_right (hmle n ω θ hθS) hL_star_pos.le
    exact (Real.mul_self_sqrt hr_nn).symm.trans_le
      (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hr_le) (Real.sqrt_nonneg _))
  have hnum_bound : ∫ θ in S, ratio θ ∂π₀ ≤ Real.exp (-(ε ^ 2 / 8) * (n : ℝ)) := by
    calc ∫ θ in S, ratio θ ∂π₀
        ≤ ∫ θ in S, (√(ratio (θ_hat n ω)) * √(ratio θ)) ∂π₀ :=
          setIntegral_mono_on hratio_int_S (hint_sqrt.const_mul _) hS_meas h_pt
      _ = √(ratio (θ_hat n ω)) * ∫ θ in S, √(ratio θ) ∂π₀ := integral_const_mul _ _
      _ ≤ Real.exp ((ε ^ 2 / 4) * (n : ℝ) / 2) * Real.exp (-(ε ^ 2 / 4) * (n : ℝ)) := by
          rw [hhat_prod_eq]
          exact mul_le_mul hlt_wh.le hlt_sqrt.le
            (setIntegral_nonneg hS_meas fun _ _ ↦ Real.sqrt_nonneg _) (Real.exp_nonneg _)
      _ = Real.exp (-(ε ^ 2 / 8) * (n : ℝ)) := by rw [← Real.exp_add]; congr 1; ring
  rw [hf.posteriorMeasure_real_apply_eq_likelihoodRatio_div π₀
    (fun i _ ↦ hω_star i) (hω_Z n).1 (hω_Z n).2 hS_meas]
  calc (∫ θ in S, ratio θ ∂π₀) / (∫ θ, ratio θ ∂π₀)
      ≤ Real.exp (-(ε ^ 2 / 8) * (n : ℝ)) / (∫ θ, ratio θ ∂π₀) :=
        div_le_div_of_nonneg_right hnum_bound
          (integral_nonneg fun θ ↦ div_nonneg (hL_nn θ) hL_star_pos.le)
    _ ≤ Real.exp (-(ε ^ 2 / 8) * (n : ℝ)) / Real.exp (-(ε ^ 2 / 16) * (n : ℝ)) :=
        div_le_div_of_nonneg_left (Real.exp_nonneg _) (Real.exp_pos _) hgt_den.le
    _ = Real.exp (-(ε ^ 2 / 16) * (n : ℝ)) := by rw [← Real.exp_sub]; congr 1; ring

/-- **Hellinger posterior consistency under the Walker–Hjort condition**: if `θ_star` lies in the
Kullback–Leibler support of `π₀` and an estimator sequence `θ_hat n ω` upper-bounds the sample
likelihood away from `f θ_star` in Hellinger distance and satisfies the Walker–Hjort condition
eventually almost surely for every `c > 0`, then the posterior is Hellinger consistent at `θ_star`.
-/
theorem isHellingerConsistentAt_of_walkerHjort
    {Θ : Type*} [MeasurableSpace Θ] {f : Θ → ℝ → ℝ} (hf : IsDensityModel f)
    {π₀ : Measure Θ} [IsProbabilityMeasure π₀] {θ_star : Θ} (hkls : IsInKLS f π₀ θ_star)
    {θ_hat : ℕ → (ℕ → ℝ) → Θ}
    (hmle : ∀ ε : ℝ, 0 < ε → ∀ (n : ℕ) (ω : ℕ → ℝ) (θ : Θ),
      ε ≤ densityHellingerDist (f θ) (f θ_star) →
      sampleLikelihood f n ω θ ≤ sampleLikelihood f n ω (θ_hat n ω))
    (hwh : ∀ c : ℝ, 0 < c → ∀ᵐ ω ∂(iidSampleMeasure f θ_star), ∀ᶠ n : ℕ in atTop,
      (∏ i ∈ Finset.range n, √(f (θ_hat n ω) (ω i) / f θ_star (ω i))) <
        Real.exp (c * (n : ℝ) / 2)) :
    IsHellingerConsistentAt f π₀ θ_star := by
  rw [isHellingerConsistentAt_iff]
  intro ε hε
  exact tendsto_posteriorMeasure_hellingerCompl_of_walkerHjort hf hkls hε (hmle ε hε) hwh

/-- **Hellinger posterior consistency under the log-likelihood Walker–Hjort MLE condition**: if
`θ_star` lies in the Kullback–Leibler support of `π₀`, `θ_hat n ω` maximizes (or upper-bounds) the
sample likelihood across `Θ`, and `(1 / n) * ∑ log (f (θ_hat n ω) (ω i) / f θ_star (ω i)) < c`
eventually almost surely for every `c > 0`, then the posterior is Hellinger consistent at `θ_star`.
-/
theorem isHellingerConsistentAt_of_walkerHjort_log
    {Θ : Type*} [MeasurableSpace Θ] {f : Θ → ℝ → ℝ} (hf : IsDensityModel f)
    {π₀ : Measure Θ} [IsProbabilityMeasure π₀] {θ_star : Θ} (hkls : IsInKLS f π₀ θ_star)
    {θ_hat : ℕ → (ℕ → ℝ) → Θ}
    (hmle : ∀ (n : ℕ) (ω : ℕ → ℝ) (θ : Θ),
      sampleLikelihood f n ω θ ≤ sampleLikelihood f n ω (θ_hat n ω))
    (hwh_log : ∀ c : ℝ, 0 < c → ∀ᵐ ω ∂(iidSampleMeasure f θ_star), ∀ᶠ n : ℕ in atTop,
      (1 / (n : ℝ)) * ∑ i ∈ Finset.range n,
        Real.log (f (θ_hat n ω) (ω i) / f θ_star (ω i)) < c) :
    IsHellingerConsistentAt f π₀ θ_star := by
  refine isHellingerConsistentAt_of_walkerHjort hf hkls (fun _ _ n ω θ _ ↦ hmle n ω θ)
    fun c hc ↦ ?_
  filter_upwards [ae_forall_pos_true_density hf θ_star, hwh_log c hc] with ω hω_star hω_log
  filter_upwards [hω_log, eventually_ge_atTop (1 : ℕ)] with n hn_log hn1
  have hL_star_pos : 0 < sampleLikelihood f n ω θ_star := sampleLikelihood_pos_of_forall n hω_star
  have hL_hat_pos : 0 < sampleLikelihood f n ω (θ_hat n ω) :=
    hL_star_pos.trans_le (hmle n ω θ_star)
  have h_hat_pos : ∀ i ∈ Finset.range n, 0 < f (θ_hat n ω) (ω i) := by
    intro i hi
    by_contra hle
    have hzero : f (θ_hat n ω) (ω i) = 0 :=
      le_antisymm (not_lt.mp hle) ((hf.isLebesgueDensity _).nonneg _)
    rw [sampleLikelihood_apply, Finset.prod_eq_zero hi hzero] at hL_hat_pos
    exact lt_irrefl 0 hL_hat_pos
  exact (walker_hjort_condition_iff hn1 h_hat_pos (fun i _ ↦ hω_star i) c).mpr hn_log

end Papers.arxiv_2504_11360
