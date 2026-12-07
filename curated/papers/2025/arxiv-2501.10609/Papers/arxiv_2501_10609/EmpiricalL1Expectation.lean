module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pumiao Yan, Jiwon Jeong, Naomi Sagan,
   Tsachy Weissman, "Universal Discrete Filtering With Lookahead or Delay", arXiv:2501.10609,
   https://arxiv.org/abs/2501.10609, DOI: https://doi.org/10.1109/tit.2025.3633236. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Concentration.EmpiricalL1
public import Mathlib.Probability.ProbabilityMassFunction.Constructions

import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

/-!
# Empirical $\ell_1$ Concentration and Expected Deviation Bound

Formalizes the Weissman empirical $\ell_1$ tail inequality in exponential-product form and
integrates the tail bound over $(0, \infty)$ to obtain the expected $\ell_1$ empirical deviation
bound $2^{|A|} \sqrt{\pi / (2 M)}$.

## Main declarations

- `Papers.arxiv_2501_10609.empiricalL1Dist_tail_le`: exponential-product Weissman tail inequality.
- `Papers.arxiv_2501_10609.integrable_empiricalL1Dist`: integrability of `empiricalL1Dist`.
- `Papers.arxiv_2501_10609.integral_empiricalL1Dist_le`: expected $\ell_1$ deviation bound.
- `Papers.arxiv_2501_10609.integral_empiricalL1Dist_le_div`: division form of the expectation
  bound.
- `Papers.arxiv_2501_10609.integral_empiricalL1Dist_le_of_map_eq`: `PMF`-law specialization.

## Source correspondence

Corresponds to `main.tex` Appendix A, Lemma A.5
(`\label{lem:empirical_distr_bound}`, lines 1445–1459).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2501_10609

noncomputable section

open MeasureTheory ProbabilityTheory Set

/-- **Weissman empirical $\ell_1$ tail inequality** in exponential-product form: for `M > 0`
mutually independent `AEMeasurable` random variables `S : Fin M → Ω → A` into a finite
measurable singleton space `A` with common marginal `p₀` and any `ε ≥ 0`,
`μ.real {ω | ε ≤ empiricalL1Dist S p₀ ω} ≤ 2 ^ |A| * exp (-M * ε ^ 2 / 2)`. -/
theorem empiricalL1Dist_tail_le {M : ℕ} (hM : 0 < M) {Ω A : Type*} [MeasurableSpace Ω]
    [Fintype A] [DecidableEq A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {S : Fin M → Ω → A}
    (hS : ∀ k, AEMeasurable (S k) μ) (h_indep : iIndepFun S μ) {p₀ : A → ℝ}
    (hlaw : ∀ k a, μ.real {ω | S k ω = a} = p₀ a) {ε : ℝ} (hε : 0 ≤ ε) :
    μ.real {ω | ε ≤ empiricalL1Dist S p₀ ω} ≤
      (2 : ℝ) ^ Fintype.card A * Real.exp (-(M : ℝ) * ε ^ 2 / 2) := by
  refine (weissman_l1_tail_le hM hS h_indep hlaw hε).trans_eq ?_
  rw [Real.exp_add, mul_comm, Real.exp_nat_mul, Real.exp_log (by norm_num)]

/-- For `AEMeasurable` random variables `S : Fin M → Ω → A` into a finite measurable singleton
space `A` over a finite measure space `μ`, and any target vector `p₀ : A → ℝ`, the empirical
$\ell_1$ deviation `empiricalL1Dist S p₀` is integrable with respect to `μ`. -/
theorem integrable_empiricalL1Dist {M : ℕ} {Ω A : Type*} [MeasurableSpace Ω]
    [Fintype A] [DecidableEq A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {μ : Measure Ω} [IsFiniteMeasure μ] {S : Fin M → Ω → A}
    (hS : ∀ k, AEMeasurable (S k) μ) (p₀ : A → ℝ) :
    Integrable (empiricalL1Dist S p₀) μ := by
  let S' : Fin M → Ω → A := fun k ↦ (hS k).mk (S k)
  have hS'_meas : Measurable (empiricalL1Dist S' p₀) :=
    measurable_empiricalL1Dist (fun k ↦ (hS k).measurable_mk) p₀
  have h_ae : empiricalL1Dist S' p₀ =ᵐ[μ] empiricalL1Dist S p₀ := by
    have hall : ∀ᵐ ω ∂μ, ∀ k : Fin M, S k ω = S' k ω :=
      ae_all_iff.mpr fun k ↦ (hS k).ae_eq_mk
    filter_upwards [hall] with ω hω
    simp only [empiricalL1Dist_def, empiricalFreq_def]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    have hsum : (∑ k : Fin M, if S' k ω = a then (1 : ℝ) else 0) =
        ∑ k : Fin M, if S k ω = a then (1 : ℝ) else 0 :=
      Finset.sum_congr rfl fun k _ ↦ by rw [hω k]
    rw [hsum]
  have h_bdd : ∀ ω, ‖empiricalL1Dist S' p₀ ω‖ ≤ ∑ a : A, (1 + |p₀ a|) := fun ω ↦ by
    rw [Real.norm_of_nonneg (empiricalL1Dist_nonneg S' p₀ ω), empiricalL1Dist_def]
    refine Finset.sum_le_sum fun a _ ↦ ?_
    have hle : |empiricalFreq S' ω a| ≤ 1 := by
      rw [abs_of_nonneg (empiricalFreq_nonneg S' ω a)]
      exact empiricalFreq_le_one S' ω a
    exact (abs_sub _ _).trans (add_le_add hle le_rfl)
  have hint' : Integrable (empiricalL1Dist S' p₀) μ :=
    Integrable.of_bound hS'_meas.aestronglyMeasurable (∑ a : A, (1 + |p₀ a|))
      (ae_of_all _ h_bdd)
  exact hint'.congr h_ae

/-- **Expected $\ell_1$ empirical deviation bound**: for `M > 0` mutually independent
`AEMeasurable` random variables `S : Fin M → Ω → A` into a finite measurable singleton space `A`
with common marginal distribution `p₀`, the expected $\ell_1$ distance between the empirical
frequency distribution and `p₀` is at most `2 ^ |A| * √(π / 2) * (1 / √M)`. -/
theorem integral_empiricalL1Dist_le {M : ℕ} (hM : 0 < M) {Ω A : Type*} [MeasurableSpace Ω]
    [Fintype A] [DecidableEq A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {S : Fin M → Ω → A}
    (hS : ∀ k, AEMeasurable (S k) μ) (h_indep : iIndepFun S μ) {p₀ : A → ℝ}
    (hlaw : ∀ k a, μ.real {ω | S k ω = a} = p₀ a) :
    ∫ ω, empiricalL1Dist S p₀ ω ∂μ ≤
      (2 : ℝ) ^ Fintype.card A * Real.sqrt (Real.pi / 2) * (1 / Real.sqrt (M : ℝ)) := by
  let f : Ω → ℝ := empiricalL1Dist S p₀
  have hf_int : Integrable f μ := integrable_empiricalL1Dist hS p₀
  have hf_nn : 0 ≤ᵐ[μ] f := ae_of_all _ (empiricalL1Dist_nonneg S p₀)
  have hlayer : ∫ ω, f ω ∂μ = ∫ ε in Ioi (0 : ℝ), μ.real {ω | ε ≤ f ω} :=
    hf_int.integral_eq_integral_meas_le hf_nn
  let b : ℝ := (M : ℝ) / 2
  have hb_pos : 0 < b := div_pos (Nat.cast_pos.mpr hM) (by norm_num)
  let g : ℝ → ℝ := fun ε ↦ (2 : ℝ) ^ Fintype.card A * Real.exp (-b * ε ^ 2)
  have hg_int : IntegrableOn g (Ioi (0 : ℝ)) volume :=
    (integrable_exp_neg_mul_sq hb_pos).integrableOn.const_mul _
  have htail_meas : AEStronglyMeasurable (fun ε ↦ μ.real {ω | ε ≤ f ω})
      (volume.restrict (Ioi (0 : ℝ))) := by
    refine Measurable.aestronglyMeasurable (Measurable.ennreal_toReal ?_)
    exact Antitone.measurable fun ε₁ ε₂ hε ↦ measure_mono fun ω hω ↦ hε.trans hω
  have htail_le : ∀ ε ∈ Ioi (0 : ℝ), μ.real {ω | ε ≤ f ω} ≤ g ε := fun ε hε ↦ by
    have hε0 : 0 ≤ ε := le_of_lt hε
    refine (empiricalL1Dist_tail_le hM hS h_indep hlaw hε0).trans_eq ?_
    dsimp only [g, b]
    ring_nf
  have htail_int : IntegrableOn (fun ε ↦ μ.real {ω | ε ≤ f ω}) (Ioi (0 : ℝ)) volume := by
    refine hg_int.mono' htail_meas ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with ε hε
    rw [Real.norm_of_nonneg measureReal_nonneg]
    exact htail_le ε hε
  have hmono : ∫ ε in Ioi (0 : ℝ), μ.real {ω | ε ≤ f ω} ≤ ∫ ε in Ioi (0 : ℝ), g ε :=
    setIntegral_mono_on htail_int hg_int measurableSet_Ioi htail_le
  have hg_eval : ∫ ε in Ioi (0 : ℝ), g ε =
      (2 : ℝ) ^ Fintype.card A * Real.sqrt (Real.pi / 2) * (1 / Real.sqrt (M : ℝ)) := by
    dsimp only [g]
    rw [integral_const_mul, integral_gaussian_Ioi b, mul_assoc]
    congr 1
    have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr hM
    have hsqrt_eq : Real.sqrt (Real.pi / b) / 2 =
        Real.sqrt (Real.pi / 2) * (1 / Real.sqrt (M : ℝ)) := by
      have harg : Real.pi / b = Real.pi / 2 / (M : ℝ) * (2 : ℝ) ^ 2 := by
        dsimp only [b]
        field_simp [hM_pos.ne']
      rw [harg, Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num),
        Real.sqrt_div (by positivity), mul_div_cancel_right₀ _ two_ne_zero, div_eq_mul_one_div]
    exact hsqrt_eq
  linarith

/-- Division form of `integral_empiricalL1Dist_le`: for `M > 0` mutually independent
`AEMeasurable` random variables `S : Fin M → Ω → A` into a finite measurable singleton space `A`
with common marginal `p₀`, `∫ ω, empiricalL1Dist S p₀ ω ∂μ ≤ 2 ^ |A| * √(π / 2) / √M`. -/
theorem integral_empiricalL1Dist_le_div {M : ℕ} (hM : 0 < M) {Ω A : Type*} [MeasurableSpace Ω]
    [Fintype A] [DecidableEq A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {S : Fin M → Ω → A}
    (hS : ∀ k, AEMeasurable (S k) μ) (h_indep : iIndepFun S μ) {p₀ : A → ℝ}
    (hlaw : ∀ k a, μ.real {ω | S k ω = a} = p₀ a) :
    ∫ ω, empiricalL1Dist S p₀ ω ∂μ ≤
      (2 : ℝ) ^ Fintype.card A * Real.sqrt (Real.pi / 2) / Real.sqrt (M : ℝ) := by
  simpa only [mul_one_div, mul_div_assoc] using
    integral_empiricalL1Dist_le hM hS h_indep hlaw

/-- Probability-mass-function form of `integral_empiricalL1Dist_le`: if `M > 0` mutually independent
`AEMeasurable` random variables `S : Fin M → Ω → A` each have pushforward law `Q.toMeasure` for
`Q : PMF A`, then
`∫ ω, empiricalL1Dist S (fun a ↦ (Q a).toReal) ω ∂μ ≤ 2 ^ |A| * √(π / 2) * (1 / √M)`. -/
theorem integral_empiricalL1Dist_le_of_map_eq {M : ℕ} (hM : 0 < M) {Ω A : Type*}
    [MeasurableSpace Ω] [Fintype A] [DecidableEq A] [MeasurableSpace A]
    [MeasurableSingletonClass A] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {S : Fin M → Ω → A} (hS : ∀ k, AEMeasurable (S k) μ) (h_indep : iIndepFun S μ)
    {Q : PMF A} (hmap : ∀ k, μ.map (S k) = Q.toMeasure) :
    ∫ ω, empiricalL1Dist S (fun a ↦ (Q a).toReal) ω ∂μ ≤
      (2 : ℝ) ^ Fintype.card A * Real.sqrt (Real.pi / 2) * (1 / Real.sqrt (M : ℝ)) := by
  have hlaw : ∀ k a, μ.real {ω | S k ω = a} = (Q a).toReal := fun k a ↦ by
    have hpre : ({ω | S k ω = a} : Set Ω) = S k ⁻¹' {a} := rfl
    rw [hpre, measureReal_def,
      ← Measure.map_apply_of_aemeasurable (hS k) (measurableSet_singleton a),
      hmap k, Q.toMeasure_apply_singleton a (measurableSet_singleton a)]
  exact integral_empiricalL1Dist_le hM hS h_indep hlaw

end

end Papers.arxiv_2501_10609
