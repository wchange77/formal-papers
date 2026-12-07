module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xuelin Yang, Baihe Huang, Yilong Hou, Guido
   Imbens, Michael I. Jordan, "PICPIs: Prediction-Interval-Conditional Prediction Intervals",
   arXiv:2609.25388 (v2), https://arxiv.org/abs/2609.25388. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Probability.Independence.Integration
public import Mathlib.Probability.Moments.SubGaussian
public import Papers.arxiv_2609_25388.Basic

/-!
# Finite-Sample Population Validity of Calibration

This module formalizes the finite-sample validity guarantee for population-mode calibration
(Theorem 2.2, Appendix A) of `arXiv:2609.25388v2` using slice-conditioned Hoeffding concentration
bounds:

- **Sample-slice decomposition**: `sampleSliceEvent` partitions the sample space by the exact subset
  `S ⊆ Fin n` of calibration indices falling into a candidate stratum `I`.
- **Conditional Hoeffding concentration**: `measureReal_count_ge_and_abs_sub_condOutcomeMean_ge_le`
  and `measureReal_count_pos_and_abs_sub_condOutcomeMean_gt_le` bound the joint probability that an
  interval receives sufficiently many (or positive) observations while its empirical mean deviates
  from its conditional expectation.
- **Population validity (Theorem 2.2)**: `algorithm_population_boundary_valid` and
  `algorithm_population_valid` prove that with probability at least `1 - δ`, every interval returned
  by `calibrationPopulationBoundary` and `calibrationPopulation` is a PICPI.
- **Boundary-indicator counterexamples**: `eq21_literal_rejects_zero_outcome` and
  `eq21_literal_violates_population_validity` formalize counterexamples showing that the literal
  boundary indicators `1{a = 0}` and `1{b = 1}` printed in the Appendix A proof of Theorem 2.2
  both reject `[0, 1]` when `Y = 0` and violate `1 - δ` PICPI validity on interior intervals.

## Main declarations

- `Papers.arxiv_2609_25388.sampleSliceEvent`: sample slice indexed by active indices `S`.
- `Papers.arxiv_2609_25388.measureReal_count_ge_and_abs_sub_condOutcomeMean_ge_le`:
  conditional Hoeffding inequality at fixed minimum count `m₀ > 0`.
- `Papers.arxiv_2609_25388.measureReal_count_pos_and_abs_sub_condOutcomeProb_gt_le`:
  binary conditional Hoeffding bound for adaptive `hoeffdingMargin`.
- `Papers.arxiv_2609_25388.algorithm_population_boundary_valid`,
  `Papers.arxiv_2609_25388.algorithm_population_valid`: finite-sample PICPI validity.
- `Papers.arxiv_2609_25388.eq21_literal_rejects_zero_outcome`,
  `Papers.arxiv_2609_25388.eq21_literal_violates_population_validity`: counterexamples to
  literal `1{a = 0}`, `1{b = 1}` in `proof_thm_algorithm_population.tex`.

## Source correspondence

- `sections/3-alg.tex` & `sections/proofs/proofs_3-alg/proof_thm_algorithm_population.tex`:
  - Theorem 2.2: `algorithm_population_valid`, `algorithm_population_boundary_valid`.
  - Appendix A boundary variant: `calibrationPopulationBoundary` (with `1{a ≠ 0}` and `1{b ≠ 1}`).
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Set Finset
open scoped ENNReal NNReal ProbabilityTheory

namespace Papers.arxiv_2609_25388

section PopulationValidity

variable {Ω 𝒳 : Type*}

/-- For a fixed index subset `S ⊆ Fin n`, defines the sample slice event
`{ω | ∀ k : Fin n, p (X_sample k ω) ∈ I ↔ k ∈ S}`. -/
def sampleSliceEvent {n : ℕ} (p : 𝒳 → ℝ) (X_sample : Fin n → Ω → 𝒳) (I : Set ℝ)
    (S : Finset (Fin n)) : Set Ω :=
  ⋂ k : Fin n, if k ∈ S then {ω | p (X_sample k ω) ∈ I} else {ω | p (X_sample k ω) ∉ I}

lemma mem_sampleSliceEvent_iff_forall {n : ℕ} {p : 𝒳 → ℝ} {X_sample : Fin n → Ω → 𝒳}
    {I : Set ℝ} {S : Finset (Fin n)} {ω : Ω} :
    ω ∈ sampleSliceEvent p X_sample I S ↔
      ∀ k : Fin n, p (X_sample k ω) ∈ I ↔ k ∈ S := by
  unfold sampleSliceEvent
  simp only [Set.mem_iInter]
  refine forall_congr' fun k ↦ ?_
  by_cases hk : k ∈ S <;> simp [hk]

lemma empiricalCount_eq_card_of_mem_sampleSliceEvent {n : ℕ} {p : 𝒳 → ℝ}
    {X_sample : Fin n → Ω → 𝒳} {I : Set ℝ} {S : Finset (Fin n)} {ω : Ω}
    (hω : ω ∈ sampleSliceEvent p X_sample I S) :
    empiricalCount p (fun k ↦ X_sample k ω) I = S.card := by
  classical
  rw [empiricalCount_def]
  refine congrArg Finset.card ?_
  ext k
  simp [mem_sampleSliceEvent_iff_forall.mp hω k]

lemma empiricalLabelSum_eq_sum_of_mem_sampleSliceEvent {n : ℕ} {p : 𝒳 → ℝ}
    {X_sample : Fin n → Ω → 𝒳} {Y_sample : Fin n → Ω → ℝ} {I : Set ℝ}
    {S : Finset (Fin n)} {ω : Ω}
    (hω : ω ∈ sampleSliceEvent p X_sample I S) :
    empiricalLabelSum p (fun k ↦ X_sample k ω) (fun k ↦ Y_sample k ω) I =
      ∑ k ∈ S, Y_sample k ω := by
  classical
  rw [empiricalLabelSum_def]
  refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext k
  simp [mem_sampleSliceEvent_iff_forall.mp hω k]

lemma disjoint_sampleSliceEvent {n : ℕ} (p : 𝒳 → ℝ) (X_sample : Fin n → Ω → 𝒳) (I : Set ℝ)
    {S₁ S₂ : Finset (Fin n)} (hne : S₁ ≠ S₂) :
    Disjoint (sampleSliceEvent p X_sample I S₁) (sampleSliceEvent p X_sample I S₂) := by
  rw [Set.disjoint_left]
  intro ω h₁ h₂
  apply hne
  ext k
  rw [← mem_sampleSliceEvent_iff_forall.mp h₁ k, mem_sampleSliceEvent_iff_forall.mp h₂ k]

variable [MeasurableSpace Ω]

lemma measurableSet_sampleSliceEvent {n : ℕ} {p : 𝒳 → ℝ} {X_sample : Fin n → Ω → 𝒳}
    {I : Set ℝ} (hE : ∀ k, MeasurableSet {ω | p (X_sample k ω) ∈ I}) (S : Finset (Fin n)) :
    MeasurableSet (sampleSliceEvent p X_sample I S) := by
  unfold sampleSliceEvent
  refine MeasurableSet.iInter fun k ↦ ?_
  split_ifs
  · exact hE k
  · exact (hE k).compl

/-- Single-observation conditional MGF bound: for a pair `(X, Y)` on a probability space `μ`
with `Y ∈ [0, 1]` a.e. and a measurable prediction stratum `E = {ω | p (X ω) ∈ I}`, if
`μ₀ = condOutcomeMean μ p X Y I`, then for every tilt `u : ℝ`,
`∫ ω, E.indicator (fun ω ↦ exp (u * (Y ω - μ₀))) ω ∂μ ≤ predMass μ p X I * exp (u ^ 2 / 8)`. -/
lemma integral_indicator_exp_mul_sub_condOutcomeMean_le
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {p : 𝒳 → ℝ} {X : Ω → 𝒳} {Y : Ω → ℝ} {I : Set ℝ}
    (hE : MeasurableSet {ω | p (X ω) ∈ I})
    (hY_meas : AEMeasurable Y μ)
    (hY_Icc : ∀ᵐ ω ∂μ, Y ω ∈ Set.Icc (0 : ℝ) 1) (u : ℝ) :
    ∫ ω, ({ω | p (X ω) ∈ I} : Set Ω).indicator
      (fun ω ↦ Real.exp (u * (Y ω - condOutcomeMean μ p X Y I))) ω ∂μ ≤
      predMass μ p X I * Real.exp (u ^ 2 / 8) := by
  set E : Set Ω := {ω | p (X ω) ∈ I}
  rw [integral_indicator hE]
  by_cases hE0 : μ E = 0
  · have hrestrict : μ.restrict E = 0 := Measure.restrict_eq_zero.mpr hE0
    rw [hrestrict, integral_zero_measure]
    exact mul_nonneg (predMass_nonneg μ p X I) (Real.exp_pos _).le
  · have : IsProbabilityMeasure (μ[|E]) := ProbabilityTheory.cond_isProbabilityMeasure hE0
    have hY_meas_cond : AEMeasurable Y (μ[|E]) :=
      hY_meas.mono_ac ProbabilityTheory.cond_absolutelyContinuous
    have hY_Icc_cond : ∀ᵐ ω ∂(μ[|E]), Y ω ∈ Set.Icc (0 : ℝ) 1 :=
      ProbabilityTheory.cond_absolutelyContinuous hY_Icc
    have hsubG := ProbabilityTheory.hasSubgaussianMGF_of_mem_Icc hY_meas_cond hY_Icc_cond
    have hmgf := hsubG.mgf_le u
    have hpar : (((‖(1 : ℝ) - 0‖₊ / 2) ^ 2 : ℝ≥0) : ℝ) * u ^ 2 / 2 = u ^ 2 / 8 := by
      norm_num
      ring
    rw [hpar] at hmgf
    have hscale := Measure.toNNReal_smul_integral_cond_eq_setIntegral μ E
      (fun ω ↦ Real.exp (u * (Y ω - condOutcomeMean μ p X Y I))) (measure_ne_top μ E)
    rw [NNReal.smul_def, smul_eq_mul, ENNReal.coe_toNNReal_eq_toReal] at hscale
    rw [← hscale, predMass_def]
    exact mul_le_mul_of_nonneg_left hmgf measureReal_nonneg

private lemma sum_measureReal_sampleSliceEvent_le_one
    {n : ℕ} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {p : 𝒳 → ℝ} {X_sample : Fin n → Ω → 𝒳} {I : Set ℝ}
    (hE : ∀ k, MeasurableSet {ω | p (X_sample k ω) ∈ I})
    (ℱ : Finset (Finset (Fin n))) :
    ∑ S ∈ ℱ, μ.real (sampleSliceEvent p X_sample I S) ≤ 1 := by
  rw [← measureReal_biUnion_finset]
  · exact measureReal_le_one
  · intro S₁ _ S₂ _ hne
    exact disjoint_sampleSliceEvent p X_sample I hne
  · intro S _
    exact measurableSet_sampleSliceEvent hE S

variable [MeasurableSpace 𝒳]

private lemma integral_sampleSliceEvent_exp_le
    {n : ℕ} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {p : 𝒳 → ℝ} {X : Ω → 𝒳} {Y : Ω → ℝ}
    {X_sample : Fin n → Ω → 𝒳} {Y_sample : Fin n → Ω → ℝ} {I : Set ℝ}
    (hp : Measurable p) (hI : MeasurableSet I)
    (hXY_meas : Measurable fun ω ↦ (X ω, Y ω))
    (h_sample_meas : ∀ k, Measurable fun ω ↦ (X_sample k ω, Y_sample k ω))
    (h_indep : iIndepFun (fun k ω ↦ (X_sample k ω, Y_sample k ω)) μ)
    (h_ident : ∀ k, IdentDistrib (fun ω ↦ (X_sample k ω, Y_sample k ω))
      (fun ω ↦ (X ω, Y ω)) μ μ)
    (hY_Icc : ∀ᵐ ω ∂μ, Y ω ∈ Set.Icc (0 : ℝ) 1)
    (S : Finset (Fin n)) (u : ℝ) :
    ∫ ω, (sampleSliceEvent p X_sample I S).indicator
      (fun ω ↦ Real.exp (u * ∑ k ∈ S, (Y_sample k ω - condOutcomeMean μ p X Y I))) ω ∂μ ≤
      μ.real (sampleSliceEvent p X_sample I S) * Real.exp ((S.card : ℝ) * u ^ 2 / 8) := by
  classical
  set μ₀ := condOutcomeMean μ p X Y I
  let φ : Fin n → ℝ → 𝒳 × ℝ → ℝ := fun k v xy ↦
    if k ∈ S then
      (p ⁻¹' I).indicator (fun _ ↦ Real.exp (v * (xy.2 - μ₀))) xy.1
    else
      (p ⁻¹' I)ᶜ.indicator (fun _ ↦ (1 : ℝ)) xy.1
  have hφ_meas : ∀ k v, Measurable (φ k v) := by
    intro k v
    unfold φ
    split_ifs
    · have h1 : Measurable fun xy : 𝒳 × ℝ ↦ Real.exp (v * (xy.2 - μ₀)) := by fun_prop
      change Measurable (fun xy : 𝒳 × ℝ ↦
        (Prod.fst ⁻¹' (p ⁻¹' I)).indicator (fun xy : 𝒳 × ℝ ↦ Real.exp (v * (xy.2 - μ₀))) xy)
      exact h1.indicator ((hp hI).preimage measurable_fst)
    · change Measurable (fun xy : 𝒳 × ℝ ↦
        (Prod.fst ⁻¹' (p ⁻¹' I)ᶜ).indicator (fun _ : 𝒳 × ℝ ↦ (1 : ℝ)) xy)
      exact measurable_const.indicator ((hp hI).compl.preimage measurable_fst)
  have h_prod_eq : ∀ (v : ℝ) (ω : Ω),
      (sampleSliceEvent p X_sample I S).indicator
        (fun ω ↦ Real.exp (v * ∑ k ∈ S, (Y_sample k ω - μ₀))) ω =
        ∏ k : Fin n, φ k v (X_sample k ω, Y_sample k ω) := by
    intro v ω
    by_cases hω : ω ∈ sampleSliceEvent p X_sample I S
    · rw [Set.indicator_of_mem hω]
      have hω_iff := mem_sampleSliceEvent_iff_forall.mp hω
      rw [← Finset.prod_subset (Finset.subset_univ S)]
      · rw [Finset.mul_sum, Real.exp_sum]
        refine Finset.prod_congr rfl fun k hk ↦ ?_
        have hkE : X_sample k ω ∈ p ⁻¹' I := (hω_iff k).mpr hk
        simp [φ, hk, Set.indicator_of_mem hkE]
      · intro k _ hkS
        have hkE : X_sample k ω ∈ (p ⁻¹' I)ᶜ := by
          simp only [Set.mem_compl_iff, Set.mem_preimage]
          exact fun h ↦ hkS ((hω_iff k).mp h)
        simp [φ, hkS, Set.indicator_of_mem hkE]
    · rw [Set.indicator_of_notMem hω]
      rw [mem_sampleSliceEvent_iff_forall] at hω
      push Not at hω
      rcases hω with ⟨k₀, hk₀⟩
      symm
      refine Finset.prod_eq_zero (Finset.mem_univ k₀) ?_
      by_cases hkS : k₀ ∈ S
      · have hkE : X_sample k₀ ω ∉ p ⁻¹' I := by
          simp only [Set.mem_preimage]
          tauto
        simp [φ, hkS, Set.indicator_of_notMem hkE]
      · have hkE : X_sample k₀ ω ∉ (p ⁻¹' I)ᶜ := by
          simp only [Set.mem_compl_iff, Set.mem_preimage, not_not]
          tauto
        simp [φ, hkS, Set.indicator_of_notMem hkE]
  have h_int_prod : ∀ v : ℝ,
      ∫ ω, (sampleSliceEvent p X_sample I S).indicator
        (fun ω ↦ Real.exp (v * ∑ k ∈ S, (Y_sample k ω - μ₀))) ω ∂μ =
        ∏ k : Fin n, ∫ ω, φ k v (X_sample k ω, Y_sample k ω) ∂μ := by
    intro v
    simp_rw [h_prod_eq v]
    exact h_indep.integral_fun_prod_comp (fun k ↦ (h_sample_meas k).aemeasurable)
      (fun k ↦ (hφ_meas k v).aestronglyMeasurable)
  have h_slice_meas : MeasurableSet (sampleSliceEvent p X_sample I S) :=
    measurableSet_sampleSliceEvent
      (fun k ↦ (hp hI).preimage (measurable_fst.comp (h_sample_meas k))) S
  have h_v0 : μ.real (sampleSliceEvent p X_sample I S) =
      ∏ k : Fin n, ∫ ω, φ k 0 (X_sample k ω, Y_sample k ω) ∂μ := by
    have h0 := h_int_prod 0
    simp only [zero_mul, Real.exp_zero] at h0
    rw [← h0]
    exact (integral_indicator_one h_slice_meas).symm
  rw [h_int_prod u, h_v0]
  have hE_base : MeasurableSet {ω | p (X ω) ∈ I} :=
    (hp hI).preimage (measurable_fst.comp hXY_meas)
  have hY_base_meas : AEMeasurable Y μ := (measurable_snd.comp hXY_meas).aemeasurable
  have h_factor_le : ∀ k : Fin n,
      ∫ ω, φ k u (X_sample k ω, Y_sample k ω) ∂μ ≤
        (∫ ω, φ k 0 (X_sample k ω, Y_sample k ω) ∂μ) *
          (if k ∈ S then Real.exp (u ^ 2 / 8) else 1) := by
    intro k
    have h_eq_u := (h_ident k).comp (hφ_meas k u) |>.integral_eq
    have h_eq_0 := (h_ident k).comp (hφ_meas k 0) |>.integral_eq
    dsimp [Function.comp] at h_eq_u h_eq_0
    rw [h_eq_u, h_eq_0]
    by_cases hk : k ∈ S
    · simp only [φ, hk, ↓reduceIte]
      have h0_val : ∫ x, (p ⁻¹' I).indicator (fun _ ↦ Real.exp (0 * (Y x - μ₀))) (X x) ∂μ =
          predMass μ p X I := by
        simp only [zero_mul, Real.exp_zero]
        exact integral_indicator_one hE_base
      rw [h0_val]
      exact integral_indicator_exp_mul_sub_condOutcomeMean_le hE_base hY_base_meas hY_Icc u
    · simp [φ, hk]
  have h_factor_nonneg : ∀ k : Fin n,
      0 ≤ ∫ ω, φ k u (X_sample k ω, Y_sample k ω) ∂μ := by
    intro k
    refine integral_nonneg fun ω ↦ ?_
    unfold φ
    split_ifs
    · exact Set.indicator_nonneg (fun _ _ ↦ (Real.exp_pos _).le) _
    · exact Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _
  calc ∏ k : Fin n, ∫ ω, φ k u (X_sample k ω, Y_sample k ω) ∂μ
    _ ≤ ∏ k : Fin n, ((∫ ω, φ k 0 (X_sample k ω, Y_sample k ω) ∂μ) *
          (if k ∈ S then Real.exp (u ^ 2 / 8) else 1)) := by
      gcongr with k
      · exact fun i _ ↦ h_factor_nonneg i
      · exact h_factor_le k
    _ = (∏ k : Fin n, ∫ ω, φ k 0 (X_sample k ω, Y_sample k ω) ∂μ) *
          ∏ k : Fin n, (if k ∈ S then Real.exp (u ^ 2 / 8) else 1) :=
      Finset.prod_mul_distrib
    _ = (∏ k : Fin n, ∫ ω, φ k 0 (X_sample k ω, Y_sample k ω) ∂μ) *
          Real.exp ((S.card : ℝ) * u ^ 2 / 8) := by
      congr 1
      rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.filter_mem_eq_inter,
        Finset.univ_inter, Finset.prod_const, ← Real.exp_nat_mul]
      ring_nf

private lemma measureReal_sampleSliceEvent_abs_sum_ge_le
    {n : ℕ} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {p : 𝒳 → ℝ} {X : Ω → 𝒳} {Y : Ω → ℝ}
    {X_sample : Fin n → Ω → 𝒳} {Y_sample : Fin n → Ω → ℝ} {I : Set ℝ}
    (hp : Measurable p) (hI : MeasurableSet I)
    (hXY_meas : Measurable fun ω ↦ (X ω, Y ω))
    (h_sample_meas : ∀ k, Measurable fun ω ↦ (X_sample k ω, Y_sample k ω))
    (h_indep : iIndepFun (fun k ω ↦ (X_sample k ω, Y_sample k ω)) μ)
    (h_ident : ∀ k, IdentDistrib (fun ω ↦ (X_sample k ω, Y_sample k ω))
      (fun ω ↦ (X ω, Y ω)) μ μ)
    (hY_Icc : ∀ᵐ ω ∂μ, Y ω ∈ Set.Icc (0 : ℝ) 1)
    {S : Finset (Fin n)} {ε : ℝ} (hε : 0 ≤ ε) :
    μ.real (sampleSliceEvent p X_sample I S ∩
      {ω | (S.card : ℝ) * ε ≤ |∑ k ∈ S, (Y_sample k ω - condOutcomeMean μ p X Y I)|}) ≤
      2 * μ.real (sampleSliceEvent p X_sample I S) * Real.exp (-2 * (S.card : ℝ) * ε ^ 2) := by
  classical
  set μ₀ := condOutcomeMean μ p X Y I
  set m : ℝ := (S.card : ℝ)
  set A := sampleSliceEvent p X_sample I S
  set Z : Ω → ℝ := fun ω ↦ ∑ k ∈ S, (Y_sample k ω - μ₀)
  have h_slice_meas : MeasurableSet A :=
    measurableSet_sampleSliceEvent
      (fun k ↦ (hp hI).preimage (measurable_fst.comp (h_sample_meas k))) S
  have hZ_meas : Measurable Z :=
    Finset.measurable_fun_sum S fun k _ ↦
      (measurable_snd.comp (h_sample_meas k)).sub measurable_const
  have hY_sample_Icc : ∀ k : Fin n, ∀ᵐ ω ∂μ, Y_sample k ω ∈ Set.Icc (0 : ℝ) 1 := by
    intro k
    have hid : IdentDistrib Y (Y_sample k) μ μ :=
      (h_ident k).symm.comp measurable_snd
    exact hid.ae_mem_snd measurableSet_Icc hY_Icc
  have hZ_Icc : ∀ᵐ ω ∂μ, Z ω ∈ Set.Icc (-m * |μ₀|) (m * (1 + |μ₀|)) := by
    have h_all : ∀ᵐ ω ∂μ, ∀ k : Fin n, Y_sample k ω ∈ Set.Icc (0 : ℝ) 1 :=
      ae_all_iff.mpr hY_sample_Icc
    filter_upwards [h_all] with ω hω
    have h_lower : -m * |μ₀| ≤ Z ω := by
      calc -m * |μ₀| = ∑ _k ∈ S, (-|μ₀|) := by simp [m]
        _ ≤ ∑ k ∈ S, (Y_sample k ω - μ₀) := by
          refine Finset.sum_le_sum fun k _ ↦ ?_
          linarith [(hω k).1, le_abs_self μ₀]
    have h_upper : Z ω ≤ m * (1 + |μ₀|) := by
      calc ∑ k ∈ S, (Y_sample k ω - μ₀) ≤ ∑ _k ∈ S, (1 + |μ₀|) := by
            refine Finset.sum_le_sum fun k _ ↦ ?_
            linarith [(hω k).2, neg_le_abs μ₀]
        _ = m * (1 + |μ₀|) := by simp [m, mul_add]
    exact ⟨h_lower, h_upper⟩
  have h_int_exp : ∀ u : ℝ,
      Integrable (A.indicator (fun ω ↦ Real.exp (u * Z ω))) μ := fun u ↦
    (integrable_exp_mul_of_mem_Icc hZ_meas.aemeasurable hZ_Icc).indicator h_slice_meas
  have h_tail : ∀ sgn : ℝ, sgn = 1 ∨ sgn = -1 →
      μ.real (A ∩ {ω | m * ε ≤ sgn * Z ω}) ≤
        μ.real A * Real.exp (-2 * m * ε ^ 2) := by
    intro sgn hsgn
    set E := A ∩ {ω | m * ε ≤ sgn * Z ω}
    have hE_meas : MeasurableSet E :=
      h_slice_meas.inter (measurableSet_Ici.preimage (measurable_const.mul hZ_meas))
    set u := sgn * (4 * ε)
    have hu_sq : u ^ 2 = 16 * ε ^ 2 := by
      rcases hsgn with rfl | rfl <;> ring
    have h_pt : ∀ ω, E.indicator (fun _ ↦ Real.exp (4 * m * ε ^ 2)) ω ≤
        A.indicator (fun ω ↦ Real.exp (u * Z ω)) ω := by
      intro ω
      by_cases hωE : ω ∈ E
      · rw [Set.indicator_of_mem hωE, Set.indicator_of_mem hωE.1]
        apply Real.exp_le_exp.mpr
        have h1 : m * ε ≤ sgn * Z ω := hωE.2
        have h2 : 4 * ε * (m * ε) ≤ 4 * ε * (sgn * Z ω) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
        calc 4 * m * ε ^ 2 = 4 * ε * (m * ε) := by ring
          _ ≤ 4 * ε * (sgn * Z ω) := h2
          _ = u * Z ω := by dsimp [u]; ring
      · rw [Set.indicator_of_notMem hωE]
        exact Set.indicator_nonneg (fun _ _ ↦ (Real.exp_pos _).le) _
    have h_int_le := integral_mono (integrable_const _ |>.indicator hE_meas) (h_int_exp u) h_pt
    rw [integral_indicator_const _ hE_meas, smul_eq_mul] at h_int_le
    have h_mgf := integral_sampleSliceEvent_exp_le hp hI hXY_meas h_sample_meas h_indep h_ident
      hY_Icc S u
    have h_comb := h_int_le.trans h_mgf
    calc μ.real E
      _ = (μ.real E * Real.exp (4 * m * ε ^ 2)) * Real.exp (-4 * m * ε ^ 2) := by
        rw [mul_assoc, ← Real.exp_add]
        simp
      _ ≤ (μ.real A * Real.exp (m * u ^ 2 / 8)) * Real.exp (-4 * m * ε ^ 2) :=
        mul_le_mul_of_nonneg_right h_comb (Real.exp_pos _).le
      _ = μ.real A * Real.exp (-2 * m * ε ^ 2) := by
        rw [mul_assoc, ← Real.exp_add, hu_sq]
        congr 2
        ring
  have h_sub : A ∩ {ω | m * ε ≤ |Z ω|} ⊆
      (A ∩ {ω | m * ε ≤ 1 * Z ω}) ∪ (A ∩ {ω | m * ε ≤ (-1) * Z ω}) := by
    intro ω ⟨hωA, hωZ⟩
    simp only [Set.mem_ofPred_eq] at hωZ
    rcases le_abs.mp hωZ with hpos | hneg
    · left
      exact ⟨hωA, by simpa using hpos⟩
    · right
      exact ⟨hωA, by simpa using hneg⟩
  calc μ.real (A ∩ {ω | m * ε ≤ |Z ω|})
    _ ≤ μ.real ((A ∩ {ω | m * ε ≤ 1 * Z ω}) ∪ (A ∩ {ω | m * ε ≤ (-1) * Z ω})) :=
      measureReal_mono h_sub (measure_ne_top μ _)
    _ ≤ μ.real (A ∩ {ω | m * ε ≤ 1 * Z ω}) + μ.real (A ∩ {ω | m * ε ≤ (-1) * Z ω}) :=
      measureReal_union_le _ _
    _ ≤ μ.real A * Real.exp (-2 * m * ε ^ 2) + μ.real A * Real.exp (-2 * m * ε ^ 2) :=
      add_le_add (h_tail 1 (Or.inl rfl)) (h_tail (-1) (Or.inr rfl))
    _ = 2 * μ.real A * Real.exp (-2 * m * ε ^ 2) := by ring

/-- Filtered-sample conditional Hoeffding bound at a fixed count threshold `m₀ > 0`: for i.i.d.
draws `(X_sample k, Y_sample k)` from `(X, Y)` with `Y ∈ [0, 1]` a.e., the probability that
`empiricalCount ≥ m₀` and `|empiricalLabelMean - condOutcomeMean| ≥ ε` is at most
`2 * exp(-2 * m₀ * ε^2)`. -/
theorem measureReal_count_ge_and_abs_sub_condOutcomeMean_ge_le
    {n : ℕ} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {p : 𝒳 → ℝ} {X : Ω → 𝒳} {Y : Ω → ℝ}
    {X_sample : Fin n → Ω → 𝒳} {Y_sample : Fin n → Ω → ℝ} {I : Set ℝ}
    (hp : Measurable p) (hI : MeasurableSet I)
    (hXY_meas : Measurable fun ω ↦ (X ω, Y ω))
    (h_sample_meas : ∀ k, Measurable fun ω ↦ (X_sample k ω, Y_sample k ω))
    (h_indep : iIndepFun (fun k ω ↦ (X_sample k ω, Y_sample k ω)) μ)
    (h_ident : ∀ k, IdentDistrib (fun ω ↦ (X_sample k ω, Y_sample k ω))
      (fun ω ↦ (X ω, Y ω)) μ μ)
    (hY_Icc : ∀ᵐ ω ∂μ, Y ω ∈ Set.Icc (0 : ℝ) 1)
    {m₀ ε : ℝ} (hm₀ : 0 < m₀) (hε : 0 ≤ ε) :
    μ.real {ω | m₀ ≤ (empiricalCount p (fun k ↦ X_sample k ω) I : ℝ) ∧
      ε ≤ |empiricalLabelMean p (fun k ↦ X_sample k ω) (fun k ↦ Y_sample k ω) I -
        condOutcomeMean μ p X Y I|} ≤
      2 * Real.exp (-2 * m₀ * ε ^ 2) := by
  classical
  set μ₀ := condOutcomeMean μ p X Y I
  set ℱ := (Finset.univ : Finset (Finset (Fin n))).filter fun S ↦ m₀ ≤ (S.card : ℝ)
  set B := {ω | m₀ ≤ (empiricalCount p (fun k ↦ X_sample k ω) I : ℝ) ∧
    ε ≤ |empiricalLabelMean p (fun k ↦ X_sample k ω) (fun k ↦ Y_sample k ω) I - μ₀|}
  have h_sub : B ⊆ ⋃ S ∈ ℱ, (sampleSliceEvent p X_sample I S ∩
      {ω | (S.card : ℝ) * ε ≤ |∑ k ∈ S, (Y_sample k ω - μ₀)|}) := by
    intro ω ⟨hcount, hdev⟩
    let S := (Finset.univ : Finset (Fin n)).filter fun k ↦ p (X_sample k ω) ∈ I
    have hωS : ω ∈ sampleSliceEvent p X_sample I S := by
      rw [mem_sampleSliceEvent_iff_forall]
      intro k
      simp [S]
    have hN : empiricalCount p (fun k ↦ X_sample k ω) I = S.card :=
      empiricalCount_eq_card_of_mem_sampleSliceEvent hωS
    have hsum : empiricalLabelSum p (fun k ↦ X_sample k ω) (fun k ↦ Y_sample k ω) I =
        ∑ k ∈ S, Y_sample k ω :=
      empiricalLabelSum_eq_sum_of_mem_sampleSliceEvent hωS
    have hmS : m₀ ≤ (S.card : ℝ) := by rwa [← hN]
    have hS_pos : (0 : ℝ) < S.card := hm₀.trans_le hmS
    rw [Set.mem_iUnion₂]
    refine ⟨S, Finset.mem_filter.mpr ⟨Finset.mem_univ S, hmS⟩, hωS, ?_⟩
    simp only [Set.mem_ofPred_eq]
    have hdiff : ∑ k ∈ S, (Y_sample k ω - μ₀) =
        (S.card : ℝ) *
          (empiricalLabelMean p (fun k ↦ X_sample k ω) (fun k ↦ Y_sample k ω) I - μ₀) := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, ← hsum,
        empiricalLabelMean_def, hN, mul_sub, mul_div_cancel₀ _ hS_pos.ne']
    rw [hdiff, abs_mul, abs_of_pos hS_pos]
    exact mul_le_mul_of_nonneg_left hdev hS_pos.le
  calc μ.real B
    _ ≤ μ.real (⋃ S ∈ ℱ, (sampleSliceEvent p X_sample I S ∩
          {ω | (S.card : ℝ) * ε ≤ |∑ k ∈ S, (Y_sample k ω - μ₀)|})) :=
      measureReal_mono h_sub (measure_ne_top μ _)
    _ ≤ ∑ S ∈ ℱ, μ.real (sampleSliceEvent p X_sample I S ∩
          {ω | (S.card : ℝ) * ε ≤ |∑ k ∈ S, (Y_sample k ω - μ₀)|}) :=
      measureReal_biUnion_finset_le _ _
    _ ≤ ∑ S ∈ ℱ, 2 * μ.real (sampleSliceEvent p X_sample I S) *
          Real.exp (-2 * (S.card : ℝ) * ε ^ 2) := by
      refine Finset.sum_le_sum fun S _ ↦ ?_
      exact measureReal_sampleSliceEvent_abs_sum_ge_le hp hI hXY_meas h_sample_meas
        h_indep h_ident hY_Icc hε
    _ ≤ ∑ S ∈ ℱ, 2 * Real.exp (-2 * m₀ * ε ^ 2) *
          μ.real (sampleSliceEvent p X_sample I S) := by
      refine Finset.sum_le_sum fun S hS ↦ ?_
      have hmS : m₀ ≤ (S.card : ℝ) := (Finset.mem_filter.mp hS).2
      have hexp : Real.exp (-2 * (S.card : ℝ) * ε ^ 2) ≤ Real.exp (-2 * m₀ * ε ^ 2) :=
        Real.exp_le_exp.mpr (by nlinarith [sq_nonneg ε])
      nlinarith [measureReal_nonneg (μ := μ) (s := sampleSliceEvent p X_sample I S)]
    _ = 2 * Real.exp (-2 * m₀ * ε ^ 2) *
          ∑ S ∈ ℱ, μ.real (sampleSliceEvent p X_sample I S) := by
      rw [← Finset.mul_sum]
    _ ≤ 2 * Real.exp (-2 * m₀ * ε ^ 2) * 1 := by
      gcongr
      exact sum_measureReal_sampleSliceEvent_le_one
        (fun k ↦ (hp hI).preimage (measurable_fst.comp (h_sample_meas k))) ℱ
    _ = 2 * Real.exp (-2 * m₀ * ε ^ 2) := mul_one _

/-- Filtered-sample conditional Hoeffding bound for the adaptive margin `hoeffdingMargin K δ N`:
for i.i.d. draws `(X_sample k, Y_sample k)` from `(X, Y)` with `Y ∈ [0, 1]` a.e. and
`0 < δ ≤ K^2`, the probability that `empiricalCount > 0` and
`|empiricalLabelMean - condOutcomeMean| > hoeffdingMargin K δ empiricalCount` is at most
`2 * (δ / K^2)^8`. -/
theorem measureReal_count_pos_and_abs_sub_condOutcomeMean_gt_le
    {n : ℕ} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {p : 𝒳 → ℝ} {X : Ω → 𝒳} {Y : Ω → ℝ}
    {X_sample : Fin n → Ω → 𝒳} {Y_sample : Fin n → Ω → ℝ} {I : Set ℝ}
    (hp : Measurable p) (hI : MeasurableSet I)
    (hXY_meas : Measurable fun ω ↦ (X ω, Y ω))
    (h_sample_meas : ∀ k, Measurable fun ω ↦ (X_sample k ω, Y_sample k ω))
    (h_indep : iIndepFun (fun k ω ↦ (X_sample k ω, Y_sample k ω)) μ)
    (h_ident : ∀ k, IdentDistrib (fun ω ↦ (X_sample k ω, Y_sample k ω))
      (fun ω ↦ (X ω, Y ω)) μ μ)
    (hY_Icc : ∀ᵐ ω ∂μ, Y ω ∈ Set.Icc (0 : ℝ) 1)
    {K : ℕ} {δ : ℝ} (hδ : 0 < δ) (hδK : δ ≤ (K : ℝ) ^ 2) :
    μ.real {ω | 0 < empiricalCount p (fun k ↦ X_sample k ω) I ∧
      hoeffdingMargin K δ (empiricalCount p (fun k ↦ X_sample k ω) I) <
        |empiricalLabelMean p (fun k ↦ X_sample k ω) (fun k ↦ Y_sample k ω) I -
          condOutcomeMean μ p X Y I|} ≤
      2 * (δ / (K : ℝ) ^ 2) ^ 8 := by
  classical
  set μ₀ := condOutcomeMean μ p X Y I
  set ℱ := (Finset.univ : Finset (Finset (Fin n))).filter fun S ↦ 0 < S.card
  set B := {ω | 0 < empiricalCount p (fun k ↦ X_sample k ω) I ∧
    hoeffdingMargin K δ (empiricalCount p (fun k ↦ X_sample k ω) I) <
      |empiricalLabelMean p (fun k ↦ X_sample k ω) (fun k ↦ Y_sample k ω) I - μ₀|}
  have hK2_pos : 0 < (K : ℝ) ^ 2 := hδ.trans_le hδK
  have h_log_nonneg : 0 ≤ Real.log ((K : ℝ) ^ 2 / δ) :=
    Real.log_nonneg ((one_le_div hδ).mpr hδK)
  have h_sub : B ⊆ ⋃ S ∈ ℱ, (sampleSliceEvent p X_sample I S ∩
      {ω | (S.card : ℝ) * hoeffdingMargin K δ S.card ≤ |∑ k ∈ S, (Y_sample k ω - μ₀)|}) := by
    intro ω ⟨hcount, hdev⟩
    let S := (Finset.univ : Finset (Fin n)).filter fun k ↦ p (X_sample k ω) ∈ I
    have hωS : ω ∈ sampleSliceEvent p X_sample I S := by
      rw [mem_sampleSliceEvent_iff_forall]
      intro k
      simp [S]
    have hN : empiricalCount p (fun k ↦ X_sample k ω) I = S.card :=
      empiricalCount_eq_card_of_mem_sampleSliceEvent hωS
    have hsum : empiricalLabelSum p (fun k ↦ X_sample k ω) (fun k ↦ Y_sample k ω) I =
        ∑ k ∈ S, Y_sample k ω :=
      empiricalLabelSum_eq_sum_of_mem_sampleSliceEvent hωS
    have hmS : 0 < S.card := by rwa [← hN]
    have hS_pos : (0 : ℝ) < S.card := Nat.cast_pos.mpr hmS
    rw [Set.mem_iUnion₂]
    refine ⟨S, Finset.mem_filter.mpr ⟨Finset.mem_univ S, hmS⟩, hωS, ?_⟩
    simp only [Set.mem_ofPred_eq]
    have hdiff : ∑ k ∈ S, (Y_sample k ω - μ₀) =
        (S.card : ℝ) *
          (empiricalLabelMean p (fun k ↦ X_sample k ω) (fun k ↦ Y_sample k ω) I - μ₀) := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, ← hsum,
        empiricalLabelMean_def, hN, mul_sub, mul_div_cancel₀ _ hS_pos.ne']
    rw [hN] at hdev
    rw [hdiff, abs_mul, abs_of_pos hS_pos]
    exact mul_le_mul_of_nonneg_left hdev.le hS_pos.le
  have h_exp_margin : ∀ S ∈ ℱ,
      Real.exp (-2 * (S.card : ℝ) * (hoeffdingMargin K δ S.card) ^ 2) =
        (δ / (K : ℝ) ^ 2) ^ 8 := by
    intro S hS
    have hS_pos : (0 : ℝ) < S.card := Nat.cast_pos.mpr (Finset.mem_filter.mp hS).2
    rw [hoeffdingMargin_def]
    have h_sq : (2 * Real.sqrt (Real.log ((K : ℝ) ^ 2 / δ) / (S.card : ℝ))) ^ 2 =
        4 * (Real.log ((K : ℝ) ^ 2 / δ) / (S.card : ℝ)) := by
      rw [mul_pow, Real.sq_sqrt (div_nonneg h_log_nonneg hS_pos.le)]
      norm_num
    rw [h_sq]
    have h_alg : -2 * (S.card : ℝ) * (4 * (Real.log ((K : ℝ) ^ 2 / δ) / (S.card : ℝ))) =
        (8 : ℕ) * (-Real.log ((K : ℝ) ^ 2 / δ)) := by
      push_cast
      field_simp [hS_pos.ne']
      ring
    rw [h_alg, Real.exp_nat_mul, Real.exp_neg, Real.exp_log (div_pos hK2_pos hδ), inv_div]
  calc μ.real B
    _ ≤ μ.real (⋃ S ∈ ℱ, (sampleSliceEvent p X_sample I S ∩
          {ω | (S.card : ℝ) * hoeffdingMargin K δ S.card ≤ |∑ k ∈ S, (Y_sample k ω - μ₀)|})) :=
      measureReal_mono h_sub (measure_ne_top μ _)
    _ ≤ ∑ S ∈ ℱ, μ.real (sampleSliceEvent p X_sample I S ∩
          {ω | (S.card : ℝ) * hoeffdingMargin K δ S.card ≤ |∑ k ∈ S, (Y_sample k ω - μ₀)|}) :=
      measureReal_biUnion_finset_le _ _
    _ ≤ ∑ S ∈ ℱ, 2 * μ.real (sampleSliceEvent p X_sample I S) *
          Real.exp (-2 * (S.card : ℝ) * (hoeffdingMargin K δ S.card) ^ 2) := by
      refine Finset.sum_le_sum fun S _ ↦ ?_
      exact measureReal_sampleSliceEvent_abs_sum_ge_le hp hI hXY_meas h_sample_meas
        h_indep h_ident hY_Icc (hoeffdingMargin_nonneg K δ S.card)
    _ = ∑ S ∈ ℱ, 2 * (δ / (K : ℝ) ^ 2) ^ 8 *
          μ.real (sampleSliceEvent p X_sample I S) := by
      refine Finset.sum_congr rfl fun S hS ↦ by rw [h_exp_margin S hS]; ring
    _ = 2 * (δ / (K : ℝ) ^ 2) ^ 8 *
          ∑ S ∈ ℱ, μ.real (sampleSliceEvent p X_sample I S) := by
      rw [← Finset.mul_sum]
    _ ≤ 2 * (δ / (K : ℝ) ^ 2) ^ 8 * 1 := by
      gcongr
      exact sum_measureReal_sampleSliceEvent_le_one
        (fun k ↦ (hp hI).preimage (measurable_fst.comp (h_sample_meas k))) ℱ
    _ = 2 * (δ / (K : ℝ) ^ 2) ^ 8 := mul_one _

/-- Binary-outcome specialization of
`measureReal_count_pos_and_abs_sub_condOutcomeMean_gt_le`. -/
theorem measureReal_count_pos_and_abs_sub_condOutcomeProb_gt_le
    {n : ℕ} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {p : 𝒳 → ℝ} {X : Ω → 𝒳} {Y : Ω → ℝ}
    {X_sample : Fin n → Ω → 𝒳} {Y_sample : Fin n → Ω → ℝ} {I : Set ℝ}
    (hp : Measurable p) (hI : MeasurableSet I)
    (hXY_meas : Measurable fun ω ↦ (X ω, Y ω))
    (h_sample_meas : ∀ k, Measurable fun ω ↦ (X_sample k ω, Y_sample k ω))
    (h_indep : iIndepFun (fun k ω ↦ (X_sample k ω, Y_sample k ω)) μ)
    (h_ident : ∀ k, IdentDistrib (fun ω ↦ (X_sample k ω, Y_sample k ω))
      (fun ω ↦ (X ω, Y ω)) μ μ)
    (hY_binary : ∀ᵐ ω ∂μ, Y ω = 0 ∨ Y ω = 1)
    {K : ℕ} {δ : ℝ} (hδ : 0 < δ) (hδK : δ ≤ (K : ℝ) ^ 2) :
    μ.real {ω | 0 < empiricalCount p (fun k ↦ X_sample k ω) I ∧
      hoeffdingMargin K δ (empiricalCount p (fun k ↦ X_sample k ω) I) <
        |empiricalLabelMean p (fun k ↦ X_sample k ω) (fun k ↦ Y_sample k ω) I -
          condOutcomeProb μ p X Y I|} ≤
      2 * (δ / (K : ℝ) ^ 2) ^ 8 := by
  have hY_meas1 : MeasurableSet {ω | Y ω = 1} :=
    (measurableSet_singleton 1).preimage (measurable_snd.comp hXY_meas)
  have hY_Icc : ∀ᵐ ω ∂μ, Y ω ∈ Set.Icc (0 : ℝ) 1 := by
    filter_upwards [hY_binary] with ω hω
    rcases hω with h0 | h1
    · simp [h0]
    · simp [h1]
  rw [← condOutcomeMean_eq_condOutcomeProb μ hY_meas1 hY_binary]
  exact measureReal_count_pos_and_abs_sub_condOutcomeMean_gt_le
    hp hI hXY_meas h_sample_meas h_indep h_ident hY_Icc hδ hδK

/-- Suppose `{(X_sample k, Y_sample k)}_{k=1}^n` are drawn i.i.d. from the joint distribution of
`(X, Y)` with binary `{0, 1}`-valued `Y`, and `p` is measurable. Then for any grid resolution
`K ≥ 1` and failure probability `δ ∈ (0, 1]`, with probability at least `1 - δ` over the
calibration sample, every interval returned by `calibrationPopulationBoundary` is a PICPI with
respect to `p`. -/
theorem algorithm_population_boundary_valid
    {n : ℕ} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {p : 𝒳 → ℝ} {X : Ω → 𝒳} {Y : Ω → ℝ}
    {X_sample : Fin n → Ω → 𝒳} {Y_sample : Fin n → Ω → ℝ}
    (hp : Measurable p)
    (hXY_meas : Measurable fun ω ↦ (X ω, Y ω))
    (h_sample_meas : ∀ k, Measurable fun ω ↦ (X_sample k ω, Y_sample k ω))
    (h_indep : iIndepFun (fun k ω ↦ (X_sample k ω, Y_sample k ω)) μ)
    (h_ident : ∀ k, IdentDistrib (fun ω ↦ (X_sample k ω, Y_sample k ω))
      (fun ω ↦ (X ω, Y ω)) μ μ)
    (hY_binary : ∀ᵐ ω ∂μ, Y ω = 0 ∨ Y ω = 1)
    {K : ℕ} (hK : 1 ≤ K) {δ : ℝ} (hδ_pos : 0 < δ) (hδ_le : δ ≤ 1) :
    1 - δ ≤ μ.real {ω | IsPICPISet μ p X Y
      (calibrationPopulationBoundary K δ p (fun k ↦ X_sample k ω) (fun k ↦ Y_sample k ω))} := by
  classical
  rcases eq_or_lt_of_le hK with rfl | hK2
  · have h_univ : {ω | IsPICPISet μ p X Y
        (calibrationPopulationBoundary 1 δ p (fun k ↦ X_sample k ω) (fun k ↦ Y_sample k ω))} =
        Set.univ := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true, isPICPISet_iff]
      intro ab hab
      rw [mem_calibrationPopulationBoundary_iff, mem_gridCandidates_iff] at hab
      rcases hab.1 with ⟨i, hi, j, hj, hij, rfl⟩
      have hi0 : i = 0 := by omega
      have hj1 : j = 1 := by omega
      subst hi0 hj1
      simpa using isPICPI_unitInterval μ p X Y
    rw [h_univ, probReal_univ]
    linarith
  · set G := {ω | IsPICPISet μ p X Y
      (calibrationPopulationBoundary K δ p (fun k ↦ X_sample k ω) (fun k ↦ Y_sample k ω))}
    let Bad : ℝ × ℝ → Set Ω := fun ab ↦
      {ω | 0 < empiricalCount p (fun k ↦ X_sample k ω) (Set.Icc ab.1 ab.2) ∧
        hoeffdingMargin K δ (empiricalCount p (fun k ↦ X_sample k ω) (Set.Icc ab.1 ab.2)) <
          |empiricalLabelMean p (fun k ↦ X_sample k ω) (fun k ↦ Y_sample k ω) (Set.Icc ab.1 ab.2) -
            condOutcomeProb μ p X Y (Set.Icc ab.1 ab.2)|}
    have h_compl_sub : Gᶜ ⊆ ⋃ ab ∈ gridCandidates K, Bad ab := by
      intro ω hω
      simp only [G, Set.mem_compl_iff, Set.mem_ofPred_eq, isPICPISet_iff, not_forall] at hω
      rcases hω with ⟨ab, hab_cal, hnot_picpi⟩
      rw [mem_calibrationPopulationBoundary_iff] at hab_cal
      rcases hab_cal with ⟨hab_grid, hN_pos, hmean_Icc⟩
      rw [Set.mem_iUnion₂]
      refine ⟨ab, hab_grid, hN_pos, ?_⟩
      by_contra! hle
      apply hnot_picpi
      intro _hmas_pos
      have h_abs := abs_le.mp hle
      have hprob_bounds := condOutcomeProb_mem_unitInterval μ p X Y (Set.Icc ab.1 ab.2)
      constructor
      · by_cases ha0 : ab.1 = 0
        · linarith [hprob_bounds.1, ha0]
        · have hL : ab.1 + hoeffdingMargin K δ
              (empiricalCount p (fun k ↦ X_sample k ω) (Set.Icc ab.1 ab.2)) ≤
              empiricalLabelMean p (fun k ↦ X_sample k ω) (fun k ↦ Y_sample k ω)
                (Set.Icc ab.1 ab.2) := by
            simpa [ha0] using hmean_Icc.1
          linarith [h_abs.2]
      · by_cases hb1 : ab.2 = 1
        · linarith [hprob_bounds.2, hb1]
        · have hR : empiricalLabelMean p (fun k ↦ X_sample k ω) (fun k ↦ Y_sample k ω)
              (Set.Icc ab.1 ab.2) ≤ ab.2 - hoeffdingMargin K δ
              (empiricalCount p (fun k ↦ X_sample k ω) (Set.Icc ab.1 ab.2)) := by
            simpa [hb1] using hmean_Icc.2
          linarith [h_abs.1]
    have hK_ge2 : (2 : ℝ) ≤ K := Nat.cast_le.mpr hK2
    have hK2_ge4 : (4 : ℝ) ≤ (K : ℝ) ^ 2 := by nlinarith
    have hK2_pos : (0 : ℝ) < (K : ℝ) ^ 2 := by linarith
    have hδK : δ ≤ (K : ℝ) ^ 2 := hδ_le.trans (by linarith)
    have h_union_le : μ.real (⋃ ab ∈ gridCandidates K, Bad ab) ≤ δ := by
      have hq_nonneg : 0 ≤ δ / (K : ℝ) ^ 2 := div_nonneg hδ_pos.le hK2_pos.le
      have hq_le : δ / (K : ℝ) ^ 2 ≤ 1 / 4 := by
        rw [div_le_iff₀ hK2_pos]
        linarith
      have hq7 : (δ / (K : ℝ) ^ 2) ^ 7 ≤ 1 / 2 := by
        have h1 : (δ / (K : ℝ) ^ 2) ^ 7 ≤ (1 / 4 : ℝ) ^ 7 :=
          pow_le_pow_left₀ hq_nonneg hq_le 7
        linarith
      calc μ.real (⋃ ab ∈ gridCandidates K, Bad ab)
        _ ≤ ∑ ab ∈ gridCandidates K, μ.real (Bad ab) :=
          measureReal_biUnion_finset_le _ _
        _ ≤ ∑ _ab ∈ gridCandidates K, 2 * (δ / (K : ℝ) ^ 2) ^ 8 := by
          refine Finset.sum_le_sum fun ab _ ↦ ?_
          exact measureReal_count_pos_and_abs_sub_condOutcomeProb_gt_le
            hp measurableSet_Icc hXY_meas h_sample_meas h_indep h_ident hY_binary hδ_pos hδK
        _ = ((gridCandidates K).card : ℝ) * (2 * (δ / (K : ℝ) ^ 2) ^ 8) := by simp
        _ ≤ (K : ℝ) ^ 2 * (2 * (δ / (K : ℝ) ^ 2) ^ 8) := by
          gcongr
          exact_mod_cast card_gridCandidates_le_sq K
        _ = (K : ℝ) ^ 2 * (δ / (K : ℝ) ^ 2) * (2 * (δ / (K : ℝ) ^ 2) ^ 7) := by ring
        _ = δ * (2 * (δ / (K : ℝ) ^ 2) ^ 7) := by
          rw [mul_div_cancel₀ _ hK2_pos.ne']
        _ ≤ δ * 1 := by nlinarith
        _ = δ := mul_one δ
    have h_univ_sub : (Set.univ : Set Ω) ⊆ G ∪ ⋃ ab ∈ gridCandidates K, Bad ab := by
      intro ω _
      by_cases hω : ω ∈ G
      · exact Or.inl hω
      · exact Or.inr (h_compl_sub hω)
    have h_one_le : 1 ≤ μ.real G + μ.real (⋃ ab ∈ gridCandidates K, Bad ab) := by
      calc (1 : ℝ) = μ.real Set.univ := probReal_univ.symm
        _ ≤ μ.real (G ∪ ⋃ ab ∈ gridCandidates K, Bad ab) :=
          measureReal_mono h_univ_sub (measure_ne_top μ _)
        _ ≤ μ.real G + μ.real (⋃ ab ∈ gridCandidates K, Bad ab) :=
          measureReal_union_le _ _
    linarith

/-- Suppose `{(X_sample k, Y_sample k)}_{k=1}^n` are drawn i.i.d. from the joint distribution of
`(X, Y)` with binary `{0, 1}`-valued `Y`, and `p` is measurable. Then for any grid resolution
`K ≥ 1` and failure probability `δ ∈ (0, 1]`, with probability at least `1 - δ` over the
calibration sample, every interval returned by `calibrationPopulation` is a PICPI with respect to
`p`. -/
theorem algorithm_population_valid
    {n : ℕ} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {p : 𝒳 → ℝ} {X : Ω → 𝒳} {Y : Ω → ℝ}
    {X_sample : Fin n → Ω → 𝒳} {Y_sample : Fin n → Ω → ℝ}
    (hp : Measurable p)
    (hXY_meas : Measurable fun ω ↦ (X ω, Y ω))
    (h_sample_meas : ∀ k, Measurable fun ω ↦ (X_sample k ω, Y_sample k ω))
    (h_indep : iIndepFun (fun k ω ↦ (X_sample k ω, Y_sample k ω)) μ)
    (h_ident : ∀ k, IdentDistrib (fun ω ↦ (X_sample k ω, Y_sample k ω))
      (fun ω ↦ (X ω, Y ω)) μ μ)
    (hY_binary : ∀ᵐ ω ∂μ, Y ω = 0 ∨ Y ω = 1)
    {K : ℕ} (hK : 1 ≤ K) {δ : ℝ} (hδ_pos : 0 < δ) (hδ_le : δ ≤ 1) :
    1 - δ ≤ μ.real {ω | IsPICPISet μ p X Y
      (calibrationPopulation K δ p (fun k ↦ X_sample k ω) (fun k ↦ Y_sample k ω))} := by
  refine (algorithm_population_boundary_valid hp hXY_meas h_sample_meas h_indep h_ident
    hY_binary hK hδ_pos hδ_le).trans (measureReal_mono (fun ω hω ab hab ↦ ?_) (measure_ne_top μ _))
  exact hω ab (calibrationPopulation_subset_calibrationPopulationBoundary K δ p _ _ hab)

end PopulationValidity

/-! ### Boundary-Indicator Counterexamples (Appendix A, Proof of Theorem 2.2) -/

section ErrataEq21

variable {𝒳 : Type*}

/-- Literal acceptance predicate written in Appendix `\label{proof_thm:algorithm_population}`,
which places indicators `\mathbbm{1}\{a = 0\}` and `\mathbbm{1}\{b = 1\}` rather than `a ≠ 0`
and `b ≠ 1`. -/
def acceptsEq21Literal {n : ℕ} (K : ℕ) (δ : ℝ) (p : 𝒳 → ℝ) (x : Fin n → 𝒳) (y : Fin n → ℝ)
    (ab : ℝ × ℝ) : Prop :=
  let I := Set.Icc ab.1 ab.2
  let N := empiricalCount p x I
  let m := hoeffdingMargin K δ N
  let mL := if ab.1 = 0 then m else (0 : ℝ)
  let mR := if ab.2 = 1 then m else (0 : ℝ)
  0 < N ∧ empiricalLabelMean p x y I ∈ Set.Icc (ab.1 + mL) (ab.2 - mR)

/-- The literal `\label{proof_thm:algorithm_population}` rule rejects even `[0, 1]` whenever
`Y = 0` everywhere, `K ≥ 1`, `0 < δ < 1`, and `n ≥ 1`. -/
theorem eq21_literal_rejects_zero_outcome
    {n K : ℕ} (hn : 0 < n) (hK : 1 ≤ K) {δ : ℝ} (hδ_pos : 0 < δ) (hδ_lt : δ < 1)
    {p : 𝒳 → ℝ} {x : Fin n → 𝒳} (hp : ∀ k, p (x k) ∈ Set.Icc (0 : ℝ) 1) :
    ¬ acceptsEq21Literal K δ p x (fun _ ↦ 0) (0, 1) := by
  rintro ⟨_hN, hL, _hR⟩
  have hsum0 : empiricalLabelSum p x (fun _ ↦ (0 : ℝ)) (Set.Icc 0 1) = 0 := by
    rw [empiricalLabelSum_eq_sum_indicator]
    simp
  have hcnt : (empiricalCount p x (Set.Icc 0 1) : ℝ) = n := by
    rw [empiricalCount_eq_sum_indicator]
    simp [hp]
  have hmean0 : empiricalLabelMean p x (fun _ ↦ (0 : ℝ)) (Set.Icc 0 1) = 0 := by
    rw [empiricalLabelMean_def, hsum0, zero_div]
  have hcnt_nat : empiricalCount p x (Set.Icc 0 1) = n := Nat.cast_injective hcnt
  have hK2 : (1 : ℝ) < (K : ℝ) ^ 2 / δ := by
    have hK1 : (1 : ℝ) ≤ (K : ℝ) ^ 2 := by
      have : (1 : ℝ) ≤ K := Nat.one_le_cast.mpr hK
      nlinarith
    exact (one_lt_div hδ_pos).mpr (lt_of_lt_of_le hδ_lt hK1)
  have hm_pos : 0 < hoeffdingMargin K δ n := by
    rw [hoeffdingMargin_def]
    have hlog : 0 < Real.log ((K : ℝ) ^ 2 / δ) := Real.log_pos hK2
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    positivity
  rw [hmean0, hcnt_nat] at hL
  simp only [↓reduceIte, zero_add] at hL
  linarith

/-- The literal `\label{proof_thm:algorithm_population}` rule violates `1 - δ` population PICPI
validity on interior intervals `[a, b]`: with `n = 2`, `K = 4`, `δ = 1 / 100`, `p ≡ 1 / 2`, and
`Y ~ Ber(1 / 8)` i.i.d., `[1 / 4, 3 / 4]` has true `condOutcomeProb = 1 / 8 ∉ [1 / 4, 3 / 4]`,
yet the literal rule admits `[1 / 4, 3 / 4]` whenever `y_0 ≠ y_1` (probability `7 / 32 > 1 / 100`).
-/
theorem eq21_literal_violates_population_validity :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (_ : IsProbabilityMeasure μ)
      (X : Ω → Unit) (Y : Ω → ℝ) (X_sample : Fin 2 → Ω → Unit) (Y_sample : Fin 2 → Ω → ℝ)
      (p : Unit → ℝ) (K : ℕ) (δ : ℝ),
      Measurable p ∧
      Measurable (fun ω ↦ (X ω, Y ω)) ∧
      (∀ k, Measurable fun ω ↦ (X_sample k ω, Y_sample k ω)) ∧
      iIndepFun (fun k ω ↦ (X_sample k ω, Y_sample k ω)) μ ∧
      (∀ k, IdentDistrib (fun ω ↦ (X_sample k ω, Y_sample k ω)) (fun ω ↦ (X ω, Y ω)) μ μ) ∧
      (∀ᵐ ω ∂μ, Y ω = 0 ∨ Y ω = 1) ∧
      1 ≤ K ∧ 0 < δ ∧ δ ≤ 1 ∧
      μ.real {ω | ∀ ab ∈ gridCandidates K,
          acceptsEq21Literal K δ p (fun k ↦ X_sample k ω) (fun k ↦ Y_sample k ω) ab →
            IsPICPI μ p X Y (Set.Icc ab.1 ab.2)} < 1 - δ := by
  classical
  let μ0 : Measure Bool :=
    (1 / 8 : ℝ≥0∞) • Measure.dirac true + (7 / 8 : ℝ≥0∞) • Measure.dirac false
  have hμ0_prob : IsProbabilityMeasure μ0 := by
    refine ⟨?_⟩
    simp only [μ0, add_apply, smul_apply, smul_eq_mul,
      Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply, mul_one]
    rw [← ENNReal.add_div]
    norm_num [ENNReal.div_self]
  have h_ber_true : μ0 {true} = (1 / 8 : ℝ≥0∞) := by
    simp only [μ0, add_apply, smul_apply, smul_eq_mul,
      Measure.dirac_apply' _ (measurableSet_singleton _), Set.indicator_apply,
      Set.mem_singleton_iff, Pi.one_apply]
    norm_num
  have h_ber_false : μ0 {false} = (7 / 8 : ℝ≥0∞) := by
    simp only [μ0, add_apply, smul_apply, smul_eq_mul,
      Measure.dirac_apply' _ (measurableSet_singleton _), Set.indicator_apply,
      Set.mem_singleton_iff, Pi.one_apply]
    norm_num
  have h_ber_univ : μ0 Set.univ = 1 := @measure_univ Bool _ μ0 hμ0_prob
  let μ : Measure (Fin 3 → Bool) := Measure.pi fun _ ↦ μ0
  have hμ_prob : IsProbabilityMeasure μ := Measure.pi.instIsProbabilityMeasure _
  let X : (Fin 3 → Bool) → Unit := fun _ ↦ ()
  let Y : (Fin 3 → Bool) → ℝ := fun ω ↦ if ω 2 then 1 else 0
  let X_sample : Fin 2 → (Fin 3 → Bool) → Unit := fun _ _ ↦ ()
  let Y_sample : Fin 2 → (Fin 3 → Bool) → ℝ :=
    fun k ω ↦ if ω (Fin.castSucc k) then 1 else 0
  let p : Unit → ℝ := fun _ ↦ 1 / 2
  have hp_meas : Measurable p := measurable_const
  have hXY_meas : Measurable fun ω ↦ (X ω, Y ω) := measurable_of_finite _
  have h_sample_meas : ∀ k : Fin 2, Measurable fun ω ↦ (X_sample k ω, Y_sample k ω) :=
    fun _ ↦ measurable_of_finite _
  have h_eval_indep : iIndepFun (fun i (ω : Fin 3 → Bool) ↦ ω i) μ :=
    ProbabilityTheory.iIndepFun_pi (fun _ ↦ measurable_id.aemeasurable)
  have h_indep : iIndepFun (fun k ω ↦ (X_sample k ω, Y_sample k ω)) μ := by
    have h_pre : iIndepFun (fun k (ω : Fin 3 → Bool) ↦ ω (Fin.castSucc k)) μ :=
      h_eval_indep.precomp (Fin.castSucc_injective 2)
    exact h_pre.comp (fun _ b ↦ ((), if b then (1 : ℝ) else 0)) (fun _ ↦ measurable_of_finite _)
  have h_ident : ∀ k : Fin 2,
      IdentDistrib (fun ω ↦ (X_sample k ω, Y_sample k ω)) (fun ω ↦ (X ω, Y ω)) μ μ := by
    intro k
    have h_eval : ∀ j : Fin 3, IdentDistrib (fun ω : Fin 3 → Bool ↦ ω j) id μ μ0 := by
      intro j
      refine ⟨(measurable_pi_apply j).aemeasurable, measurable_id.aemeasurable, ?_⟩
      simpa using (MeasureTheory.measurePreserving_eval (fun _ : Fin 3 ↦ μ0) j).map_eq
    have h_same : IdentDistrib (fun ω : Fin 3 → Bool ↦ ω (Fin.castSucc k)) (fun ω ↦ ω 2) μ μ :=
      (h_eval (Fin.castSucc k)).trans (h_eval 2).symm
    exact h_same.comp (measurable_of_finite fun b ↦ ((), if b then (1 : ℝ) else 0))
  have hY_binary : ∀ᵐ ω ∂μ, Y ω = 0 ∨ Y ω = 1 := by
    refine Filter.Eventually.of_forall fun ω ↦ ?_
    dsimp [Y]; split_ifs <;> simp
  have h_not_picpi : ¬ IsPICPI μ p X Y (Set.Icc (1 / 4 : ℝ) (3 / 4)) := by
    intro hpicpi
    have h_univ_I : {ω : Fin 3 → Bool | p (X ω) ∈ Set.Icc (1 / 4 : ℝ) (3 / 4)} = Set.univ := by
      ext ω; simp [p]; norm_num
    have hmass : predMass μ p X (Set.Icc (1 / 4 : ℝ) (3 / 4)) = 1 := by
      rw [predMass_def, h_univ_I, probReal_univ]
    have hmem := hpicpi (by linarith)
    rw [condOutcomeProb_def, h_univ_I, ProbabilityTheory.cond_univ] at hmem
    have h_pre : {ω : Fin 3 → Bool | Y ω = 1} = (fun ω : Fin 3 → Bool ↦ ω 2) ⁻¹' {true} := by
      ext ω; simp [Y]
    have h_mp := MeasureTheory.measurePreserving_eval (fun _ : Fin 3 ↦ μ0) 2
    have h_prob : μ.real {ω : Fin 3 → Bool | Y ω = 1} = 1 / 8 := by
      rw [h_pre, measureReal_def,
        h_mp.measure_preimage (measurableSet_singleton true).nullMeasurableSet, h_ber_true]
      norm_num
    rw [h_prob] at hmem
    norm_num at hmem
  let E_diff : Set (Fin 3 → Bool) := {ω | ω 0 ≠ ω 1}
  have h_diff_prob : μ.real E_diff = 7 / 32 := by
    have h_split : E_diff =
        (Set.pi Set.univ (fun i : Fin 3 ↦
          if i = 0 then ({true} : Set Bool) else if i = 1 then {false} else Set.univ)) ∪
        (Set.pi Set.univ (fun i : Fin 3 ↦
          if i = 0 then ({false} : Set Bool) else if i = 1 then {true} else Set.univ)) := by
      ext ω
      simp only [E_diff, Set.mem_ofPred_eq, Set.mem_union, Set.mem_pi, Set.mem_univ,
        forall_true_left]
      constructor
      · intro hne
        cases h0 : ω 0 <;> cases h1 : ω 1
        · exact absurd (h0.trans h1.symm) hne
        · right; intro i; fin_cases i <;> simp [h0, h1]
        · left; intro i; fin_cases i <;> simp [h0, h1]
        · exact absurd (h0.trans h1.symm) hne
      · rintro (h | h)
        · have h0 := h 0; have h1 := h 1; simp at h0 h1; simp [h0, h1]
        · have h0 := h 0; have h1 := h 1; simp at h0 h1; simp [h0, h1]
    have h_disj : Disjoint
        (Set.pi Set.univ (fun i : Fin 3 ↦
          if i = 0 then ({true} : Set Bool) else if i = 1 then {false} else Set.univ))
        (Set.pi Set.univ (fun i : Fin 3 ↦
          if i = 0 then ({false} : Set Bool) else if i = 1 then {true} else Set.univ)) := by
      rw [Set.disjoint_left]; intro ω h1 h2
      have := h1 0 (Set.mem_univ 0); have := h2 0 (Set.mem_univ 0); simp_all
    have h_meas2 : MeasurableSet
        (Set.pi Set.univ (fun i : Fin 3 ↦
          if i = 0 then ({false} : Set Bool) else if i = 1 then {true} else Set.univ)) :=
      MeasurableSet.univ_pi fun _ ↦ .of_discrete
    rw [h_split, measureReal_union h_disj h_meas2, measureReal_def, measureReal_def,
      Measure.pi_pi, Measure.pi_pi, Fin.prod_univ_three, Fin.prod_univ_three]
    simp only [Fin.isValue, Fin.reduceEq, ↓reduceIte]
    rw [h_ber_true, h_ber_false, h_ber_univ]
    norm_num
  have h_sub_compl : E_diff ⊆
      {ω | ∀ ab ∈ gridCandidates 4,
          acceptsEq21Literal 4 (1 / 100) p (fun k ↦ X_sample k ω) (fun k ↦ Y_sample k ω) ab →
            IsPICPI μ p X Y (Set.Icc ab.1 ab.2)}ᶜ := by
    intro ω hω h_all
    apply h_not_picpi
    apply h_all (1 / 4, 3 / 4)
      (mem_gridCandidates_iff.mpr ⟨1, by omega, 3, by omega, by omega, by norm_num⟩)
    have hcnt :
        (empiricalCount p (fun k ↦ X_sample k ω) (Set.Icc (1 / 4 : ℝ) (3 / 4)) : ℝ) = 2 := by
      rw [empiricalCount_eq_sum_indicator, Fin.sum_univ_two]
      have hp_in : p () ∈ Set.Icc (1 / 4 : ℝ) (3 / 4) := by simp [p]; norm_num
      dsimp only [X_sample]
      rw [Set.indicator_of_mem hp_in]
      norm_num
    have hcnt_nat : empiricalCount p (fun k ↦ X_sample k ω) (Set.Icc (1 / 4 : ℝ) (3 / 4)) = 2 :=
      Nat.cast_injective hcnt
    have hsum : empiricalLabelSum p (fun k ↦ X_sample k ω) (fun k ↦ Y_sample k ω)
        (Set.Icc (1 / 4 : ℝ) (3 / 4)) = 1 := by
      rw [empiricalLabelSum_eq_sum_indicator, Fin.sum_univ_two]
      have hp_in : p () ∈ Set.Icc (1 / 4 : ℝ) (3 / 4) := by simp [p]; norm_num
      simp only [X_sample, Y_sample, Set.indicator_of_mem hp_in,
        Fin.castSucc_zero, Fin.castSucc_one]
      have hne : ω 0 ≠ ω 1 := hω
      by_cases h0 : ω 0 = true <;> by_cases h1 : ω 1 = true
      · exact absurd (h0.trans h1.symm) hne
      · simp [h0, h1]
      · simp [h0, h1]
      · have hf0 : ω 0 = false := Bool.eq_false_iff.mpr h0
        have hf1 : ω 1 = false := Bool.eq_false_iff.mpr h1
        exact absurd (hf0.trans hf1.symm) hne
    have hmean : empiricalLabelMean p (fun k ↦ X_sample k ω) (fun k ↦ Y_sample k ω)
        (Set.Icc (1 / 4 : ℝ) (3 / 4)) = 1 / 2 := by
      rw [empiricalLabelMean_def, hsum, hcnt]
    refine ⟨by rw [hcnt_nat]; omega, ?_⟩
    have hmL : (if (1 / 4 : ℝ) = 0 then hoeffdingMargin 4 (1 / 100)
          (empiricalCount p (fun k ↦ X_sample k ω) (Set.Icc (1 / 4 : ℝ) (3 / 4)))
        else 0) = 0 := ite_eq_right_iff.mpr fun h ↦ absurd h (by norm_num)
    have hmR : (if (3 / 4 : ℝ) = 1 then hoeffdingMargin 4 (1 / 100)
          (empiricalCount p (fun k ↦ X_sample k ω) (Set.Icc (1 / 4 : ℝ) (3 / 4)))
        else 0) = 0 := ite_eq_right_iff.mpr fun h ↦ absurd h (by norm_num)
    dsimp only
    rw [hmean, hmL, hmR]
    simp only [Set.mem_Icc]
    norm_num
  have h_le_compl : μ.real {ω | ∀ ab ∈ gridCandidates 4,
        acceptsEq21Literal 4 (1 / 100) p (fun k ↦ X_sample k ω) (fun k ↦ Y_sample k ω) ab →
          IsPICPI μ p X Y (Set.Icc ab.1 ab.2)} ≤ 1 - 7 / 32 := by
    have h1 := measureReal_mono h_sub_compl (measure_ne_top μ _)
    rw [measureReal_compl .of_discrete, probReal_univ, h_diff_prob] at h1
    linarith
  refine ⟨Fin 3 → Bool, inferInstance, μ, hμ_prob, X, Y, X_sample, Y_sample, p, 4, 1 / 100,
    hp_meas, hXY_meas, h_sample_meas, h_indep, h_ident, hY_binary, by omega, by norm_num,
    by norm_num, ?_⟩
  linarith

end ErrataEq21

end Papers.arxiv_2609_25388
