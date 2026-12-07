module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yurui Zheng, Ying Jin, "Prediction Sets for
   Counterfactual Decisions: Coverage, Optimality, and Conformal Prediction", arXiv:2607.02206
   (v1), https://arxiv.org/abs/2607.02206. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2607_02206.CalibrationAlgorithm

/-!
# Finite-Sample Policy-Coupled Conformal Coverage, Plug-in Baseline, and Real-Data Evaluation

This module formalizes the observational counterfactual law, propensity covariate-shift identity,
and finite-sample policy-coupled coverage guarantees of Section 4 / Appendix B.9, together with
the plug-in baseline (Appendix C.2) and randomized-trial coverage identification (Appendix C.3),
in Zheng and Jin (2026), *"Prediction Sets for Counterfactual Decisions: Coverage, Optimality, and
Conformal Prediction"* (`arXiv:2607.02206v1`):

* **Logged counterfactual data & propensity covariate shift**: Observational law `loggedObsLaw` of
  `(X, A, Y(A))` under behavior policy `π_b`, active selection probability positivity
  `loggedObsLaw_sel_ne_zero`, and Bayes importance-weighting identity
  `loggedObsLaw_restrict_withDensity_eq`.
* **Finite-sample policy-coupled coverage (`PC-RACP`)**: Marginal coverage `≥ 1 - α` for both the
  exact/full set `pcRacpFullSet` and split set `pcRacpSet` along fixed `aHat`
  (`pcRacp_full_and_split_coverage_aHat`), under preferred-action max--min tie-breaking `piRAPref`
  (`pcRacp_full_and_split_coverage_piRAPref`), under canonical set-only `piRA` with strict
  dominance of non-selected actions (`pcRacp_full_and_split_coverage_piRA`), and end-to-end across
  the 3-split Algorithm 1 with training-dependent `κ_hat` and learned $\hat{\beta}, \hat{a}$
  (`pcRacp_algorithm1_threeSplit_coverage`, `pcRacp_algorithm1_threeSplit_coverage_piRA`,
  `pcRacp_algorithm1_fixedModel_coverage`).
* **Appendices C.2 & C.3**: Plug-in baseline `pluginPredSet` with exact `piRA` / `nuRA`
  characterization, and randomized-trial coverage identification
  `randomized_trial_coverage_identification` / `randomized_trial_binary_coverage_identification`.

## Main declarations

* `Papers.arxiv_2607_02206.loggedObsLaw`,
  `Papers.arxiv_2607_02206.hasLaw_loggedObsLaw_of_behaviorPolicy`,
  `Papers.arxiv_2607_02206.loggedObsLaw_restrict_withDensity_eq`: logged counterfactual law and
  inverse-propensity covariate-shift identity.
* `Papers.arxiv_2607_02206.calibAndTestFamily`,
  `Papers.arxiv_2607_02206.pcRacp_full_and_split_coverage_aHat`,
  `Papers.arxiv_2607_02206.pcRacp_full_and_split_coverage_piRAPref`,
  `Papers.arxiv_2607_02206.pcRacp_full_and_split_coverage_piRA`,
  `Papers.arxiv_2607_02206.pcRacp_algorithm1_threeSplit_coverage`,
  `Papers.arxiv_2607_02206.pcRacp_algorithm1_threeSplit_coverage_piRA`,
  `Papers.arxiv_2607_02206.pcRacp_algorithm1_fixedModel_coverage`: repaired finite-sample
  coverage guarantees for `PC-RACP`.
* `Papers.arxiv_2607_02206.pluginPredSet`,
  `Papers.arxiv_2607_02206.piRA_pluginPredSet_eq_pluginAction`,
  `Papers.arxiv_2607_02206.nuRA_pluginPredSet_eq_pluginTheta`: Appendix C.2 plug-in baseline.
* `Papers.arxiv_2607_02206.randomized_trial_coverage_identification`,
  `Papers.arxiv_2607_02206.randomized_trial_binary_coverage_identification`: Appendix C.3
  randomized-trial coverage identification.

## Source correspondence

* `04_cpset.tex` & `06_appendix.tex`:
  - Theorem 4.2, Algorithm 1, and
    Appendix B.9 Step 2 (`04_cpset.tex:131-163`, `06_appendix.tex:1062-1100`):
    `loggedObsLaw`, `loggedObsLaw_restrict_withDensity_eq`,
    `pcRacp_full_and_split_coverage_aHat`, `pcRacp_full_and_split_coverage_piRAPref`,
    `pcRacp_full_and_split_coverage_piRA`, `pcRacp_algorithm1_threeSplit_coverage`,
    `pcRacp_algorithm1_threeSplit_coverage_piRA`, `pcRacp_algorithm1_fixedModel_coverage`.
  - Appendix C.2 (`06_appendix.tex:1198-1229`): `pluginPredSet`, `pluginAction`, `pluginTheta`,
    `piRA_pluginPredSet_eq_pluginAction`, `nuRA_pluginPredSet_eq_pluginTheta`.
  - Appendix C.3 (`06_appendix.tex:1231-1246`): `randomized_trial_coverage_identification`,
    `randomized_trial_binary_coverage_identification`.

## Formalization Notes

See `README.md#formalization-notes` and `Papers/arxiv_2607_02206/Counterexamples.lean`.
-/

public section

open MeasureTheory Set Finset Filter ProbabilityTheory
open scoped ENNReal NNReal BigOperators Topology unitInterval ProbabilityTheory

namespace Papers.arxiv_2607_02206

section MeasurabilityHelpers

private lemma measure_finset_sum_apply {α ι : Type*} [MeasurableSpace α]
    (s : Finset ι) (μ : ι → Measure α) (B : Set α) :
    (∑ i ∈ s, μ i) B = ∑ i ∈ s, μ i B := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

private lemma lintegral_finset_sum_fn {α ι : Type*} [MeasurableSpace α]
    (μ : Measure α) (s : Finset ι) {f : ι → α → ℝ≥0∞}
    (hf : ∀ i ∈ s, Measurable (f i)) :
    (∫⁻ x, ∑ i ∈ s, f i x ∂μ) = ∑ i ∈ s, ∫⁻ x, f i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      simp_rw [Finset.sum_insert ha]
      rw [lintegral_add_left (hf a (Finset.mem_insert_self a s)),
        ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))]

private lemma lintegral_finset_sum_meas {α ι : Type*} [MeasurableSpace α]
    (s : Finset ι) (μ : ι → Measure α) (f : α → ℝ≥0∞) :
    (∫⁻ x, f x ∂(∑ i ∈ s, μ i)) = ∑ i ∈ s, ∫⁻ x, f x ∂(μ i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, lintegral_add_measure, ih]

private lemma measurable_utility_uncurry {𝒜 𝒴 : Type*} [Countable 𝒜]
    [MeasurableSpace 𝒜] [MeasurableSingletonClass 𝒜] [MeasurableSpace 𝒴]
    {u : 𝒜 → 𝒴 → ℝ} (hu : ∀ a, Measurable (u a)) :
    Measurable fun q : 𝒜 × 𝒴 ↦ u q.1 q.2 := by
  intro s hs
  have hpre : (fun q : 𝒜 × 𝒴 ↦ u q.1 q.2) ⁻¹' s =
      ⋃ a : 𝒜, ({a} : Set 𝒜) ×ˢ (u a ⁻¹' s) := by
    ext ⟨a, y⟩
    simp
  rw [hpre]
  exact MeasurableSet.iUnion fun a ↦ (measurableSet_singleton a).prod (hu a hs)

/-- Measurability of `{z | pcRacpSel aHat z}` for measurable `aHat : 𝒳 → 𝒜`. -/
theorem measurableSet_pcRacpSel {𝒳 𝒜 𝒴 : Type*} [MeasurableSpace 𝒳] [Countable 𝒜]
    [MeasurableSpace 𝒜] [MeasurableSingletonClass 𝒜] [MeasurableSpace 𝒴]
    {aHat : 𝒳 → 𝒜} (haHat : Measurable aHat) :
    MeasurableSet {z : 𝒳 × 𝒜 × 𝒴 | pcRacpSel aHat z} := by
  have heq : {z : 𝒳 × 𝒜 × 𝒴 | pcRacpSel aHat z} =
      ⋃ a : 𝒜, {z : 𝒳 × 𝒜 × 𝒴 | z.2.1 = a} ∩ {z : 𝒳 × 𝒜 × 𝒴 | aHat z.1 = a} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff, pcRacpSel_def]
    exact ⟨fun h ↦ ⟨z.2.1, rfl, h.symm⟩, fun ⟨_, h1, h2⟩ ↦ h1.trans h2.symm⟩
  rw [heq]
  exact MeasurableSet.iUnion fun a ↦
    ((measurableSet_singleton a).preimage (measurable_fst.comp measurable_snd)).inter
      ((measurableSet_singleton a).preimage (haHat.comp measurable_fst))

/-- Measurability of `propensityWeight π_b aHat` on `𝒳 × 𝒜 × 𝒴`. -/
theorem measurable_propensityWeight {𝒳 𝒜 : Type*} (𝒴 : Type*)
    [MeasurableSpace 𝒳] [Countable 𝒜] [MeasurableSpace 𝒜] [MeasurableSingletonClass 𝒜]
    [MeasurableSpace 𝒴] {π_b : 𝒳 → 𝒜 → ℝ≥0}
    (hπ : ∀ a, Measurable fun x ↦ π_b x a) {aHat : 𝒳 → 𝒜} (haHat : Measurable aHat) :
    Measurable (propensityWeight (𝒴 := 𝒴) π_b aHat) := by
  have hbase : Measurable fun x : 𝒳 ↦ π_b x (aHat x) := by
    intro s hs
    have hpre : (fun x : 𝒳 ↦ π_b x (aHat x)) ⁻¹' s =
        ⋃ a : 𝒜, (aHat ⁻¹' {a}) ∩ ((fun x ↦ π_b x a) ⁻¹' s) := by
      ext x; simp
    rw [hpre]
    exact MeasurableSet.iUnion fun a ↦ (haHat (measurableSet_singleton a)).inter (hπ a hs)
  have heq : propensityWeight (𝒴 := 𝒴) π_b aHat = fun z ↦ (π_b z.1 (aHat z.1))⁻¹ :=
    funext fun z ↦ propensityWeight_def π_b aHat z
  rw [heq]
  exact (hbase.comp measurable_fst).inv

/-- Joint measurability of `{(z, b) | pcRacpRel κ_hat u u_max z b}` on `(𝒳 × 𝒜 × 𝒴) × ℝ≥0∞`. -/
theorem measurableSet_pcRacpRel {𝒳 𝒜 𝒴 : Type*} [MeasurableSpace 𝒳]
    [Fintype 𝒜] [Nonempty 𝒜] [MeasurableSpace 𝒜] [MeasurableSingletonClass 𝒜]
    [MeasurableSpace 𝒴] (κ_hat : Kernel 𝒳 (𝒜 → 𝒴)) [IsMarkovKernel κ_hat]
    {u : 𝒜 → 𝒴 → ℝ} {u_min u_max : ℝ} (hu : ∀ a, Measurable (u a))
    (hmin : ∀ a y, u_min ≤ u a y) (hmax : ∀ a y, u a y ≤ u_max) :
    MeasurableSet {p : (𝒳 × 𝒜 × 𝒴) × ℝ≥0∞ | pcRacpRel κ_hat u u_max p.1 p.2} := by
  have heq : {p : (𝒳 × 𝒜 × 𝒴) × ℝ≥0∞ | pcRacpRel κ_hat u u_max p.1 p.2} =
      {p | p.2 = ⊤} ∪ {p | 0 ≤ u p.1.2.1 p.1.2.2 -
        theta κ_hat u u_max p.1.1 (gOpt κ_hat u u_max p.1.1 p.2.toReal)} := by
    ext p
    simp [pcRacpRel_def, calibScore_def]
  rw [heq]
  have htop : MeasurableSet {p : (𝒳 × 𝒜 × 𝒴) × ℝ≥0∞ | p.2 = ⊤} :=
    (measurableSet_singleton ⊤).preimage measurable_snd
  have hu_meas : Measurable fun p : (𝒳 × 𝒜 × 𝒴) × ℝ≥0∞ ↦ u p.1.2.1 p.1.2.2 :=
    (measurable_utility_uncurry hu).comp (measurable_snd.comp measurable_fst)
  have hθ_meas : Measurable fun p : (𝒳 × 𝒜 × 𝒴) × ℝ≥0∞ ↦
      theta κ_hat u u_max p.1.1 (gOpt κ_hat u u_max p.1.1 p.2.toReal) :=
    (measurable_theta_gOpt_prod κ_hat hu hmin hmax).comp
      ((measurable_fst.comp measurable_fst).prodMk (ENNReal.measurable_toReal.comp measurable_snd))
  exact htop.union (measurableSet_le measurable_const (hu_meas.sub hθ_meas))

end MeasurabilityHelpers

section LoggedObsLawDefs

variable {𝒳 𝒜 𝒴 : Type*} [MeasurableSpace 𝒳] [Fintype 𝒜] [MeasurableSpace 𝒜] [MeasurableSpace 𝒴]

/-- Observational joint law on `𝒳 × 𝒜 × 𝒴` of a logged triplet `(X, A, Y(A))` generated from
potential-outcome law `P_XY : Measure (𝒳 × (𝒜 → 𝒴))` under behavior policy `π_b : 𝒳 → 𝒜 → ℝ≥0`. -/
noncomputable def loggedObsLaw (P_XY : Measure (𝒳 × (𝒜 → 𝒴))) (π_b : 𝒳 → 𝒜 → ℝ≥0) :
    Measure (𝒳 × 𝒜 × 𝒴) :=
  ∑ a : 𝒜,
    (P_XY.withDensity (fun xy ↦ (π_b xy.1 a : ℝ≥0∞))).map (fun xy ↦ (xy.1, a, xy.2 a))

/-- Definitional equality for `Papers.arxiv_2607_02206.loggedObsLaw`. -/
theorem loggedObsLaw_def (P_XY : Measure (𝒳 × (𝒜 → 𝒴))) (π_b : 𝒳 → 𝒜 → ℝ≥0) :
    loggedObsLaw P_XY π_b =
      ∑ a : 𝒜,
        (P_XY.withDensity (fun xy ↦ (π_b xy.1 a : ℝ≥0∞))).map (fun xy ↦ (xy.1, a, xy.2 a)) := by
  rfl

omit [Fintype 𝒜] in
private lemma measurable_obs_proj (a : 𝒜) :
    Measurable fun xy : 𝒳 × (𝒜 → 𝒴) ↦ (xy.1, a, xy.2 a) :=
  measurable_fst.prodMk (measurable_const.prodMk ((measurable_pi_apply a).comp measurable_snd))

/-- `loggedObsLaw P_XY π_b` is a probability measure whenever `P_XY` is a probability measure and
`π_b` is a measurable behavior policy summing to `1` at every `x`. -/
theorem isProbabilityMeasure_loggedObsLaw (P_XY : Measure (𝒳 × (𝒜 → 𝒴)))
    [IsProbabilityMeasure P_XY] {π_b : 𝒳 → 𝒜 → ℝ≥0}
    (hπ_meas : ∀ a, Measurable fun x ↦ π_b x a) (hπ_sum : ∀ x, ∑ a : 𝒜, π_b x a = 1) :
    IsProbabilityMeasure (loggedObsLaw P_XY π_b) := by
  refine ⟨?_⟩
  rw [loggedObsLaw_def, measure_finset_sum_apply]
  have hterm : ∀ a : 𝒜,
      ((P_XY.withDensity (fun xy ↦ (π_b xy.1 a : ℝ≥0∞))).map
        (fun xy ↦ (xy.1, a, xy.2 a))) Set.univ =
        ∫⁻ xy, (π_b xy.1 a : ℝ≥0∞) ∂P_XY := fun a ↦ by
    rw [Measure.map_apply (measurable_obs_proj a) MeasurableSet.univ, Set.preimage_univ,
      withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  simp_rw [hterm]
  rw [← lintegral_finset_sum_fn P_XY Finset.univ (f := fun a xy ↦ (π_b xy.1 a : ℝ≥0∞))
    (fun a _ ↦ ((hπ_meas a).comp measurable_fst).coe_nnreal_ennreal)]
  have hsum1 : (fun xy : 𝒳 × (𝒜 → 𝒴) ↦ ∑ a : 𝒜, (π_b xy.1 a : ℝ≥0∞)) = fun _ ↦ 1 := by
    ext xy
    have hcoe : ∀ s : Finset 𝒜,
        (∑ a ∈ s, (π_b xy.1 a : ℝ≥0∞)) = ((∑ a ∈ s, π_b xy.1 a : ℝ≥0) : ℝ≥0∞) := fun s ↦ by
      classical
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
          rw [Finset.sum_insert ha, Finset.sum_insert ha, ENNReal.coe_add, ih]
    rw [hcoe Finset.univ, hπ_sum xy.1, ENNReal.coe_one]
  rw [hsum1, lintegral_const, one_mul, measure_univ]

/-- Any logged triple `(X, A, Y(A))` with `(X, Y) ~ P_XY` and conditional action probabilities
`P((X, Y) ∈ E ∧ A = a) = ∫⁻ xy in E, π_b xy.1 a ∂P_XY` has law `loggedObsLaw P_XY π_b`. -/
theorem hasLaw_loggedObsLaw_of_behaviorPolicy {Ω : Type*} [MeasurableSpace Ω]
    [MeasurableSingletonClass 𝒜] {P : Measure Ω}
    {P_XY : Measure (𝒳 × (𝒜 → 𝒴))} {π_b : 𝒳 → 𝒜 → ℝ≥0}
    {X : Ω → 𝒳} {A : Ω → 𝒜} {Y : Ω → 𝒜 → 𝒴}
    (hX : Measurable X) (hA : Measurable A) (hY : ∀ a, Measurable fun ω ↦ Y ω a)
    (hcond : ∀ (a : 𝒜) {E : Set (𝒳 × (𝒜 → 𝒴))}, MeasurableSet E →
      P ((fun ω ↦ (X ω, Y ω)) ⁻¹' E ∩ {ω | A ω = a}) =
        ∫⁻ xy in E, (π_b xy.1 a : ℝ≥0∞) ∂P_XY) :
    HasLaw (fun ω ↦ (X ω, A ω, Y ω (A ω))) (loggedObsLaw P_XY π_b) P := by
  have hY_pi : Measurable Y := measurable_pi_iff.mpr hY
  have hobs_meas : Measurable fun ω ↦ (X ω, A ω, Y ω (A ω)) := by
    refine hX.prodMk (hA.prodMk ?_)
    intro s hs
    have hpre : (fun ω ↦ Y ω (A ω)) ⁻¹' s =
        ⋃ a : 𝒜, (A ⁻¹' {a}) ∩ ((fun ω ↦ Y ω a) ⁻¹' s) := by
      ext ω; simp
    rw [hpre]
    exact MeasurableSet.iUnion fun a ↦ (hA (measurableSet_singleton a)).inter (hY a hs)
  refine ⟨hobs_meas.aemeasurable, Measure.ext fun B hB ↦ ?_⟩
  rw [Measure.map_apply hobs_meas hB, loggedObsLaw_def, measure_finset_sum_apply]
  let E_a : 𝒜 → Set Ω := fun a ↦
    (fun ω ↦ (X ω, Y ω)) ⁻¹' ((fun xy ↦ (xy.1, a, xy.2 a)) ⁻¹' B) ∩ {ω | A ω = a}
  have hE_meas : ∀ a, MeasurableSet (E_a a) := fun a ↦
    (((measurable_obs_proj a) hB).preimage (hX.prodMk hY_pi)).inter
      (hA (measurableSet_singleton a))
  have hdisj : Pairwise fun a₁ a₂ : 𝒜 ↦ Disjoint (E_a a₁) (E_a a₂) := fun a₁ a₂ hne ↦ by
    dsimp only
    rw [Set.disjoint_left]
    intro ω h₁ h₂
    exact hne (h₁.2.symm.trans h₂.2)
  have hunion : (fun ω ↦ (X ω, A ω, Y ω (A ω))) ⁻¹' B =
      ⋃ a ∈ (Finset.univ : Finset 𝒜), E_a a := by
    ext ω
    simp [E_a]
  rw [hunion, measure_biUnion_finset (fun a₁ _ a₂ _ hne ↦ hdisj hne) (fun a _ ↦ hE_meas a)]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [hcond a ((measurable_obs_proj a) hB), Measure.map_apply (measurable_obs_proj a) hB,
    withDensity_apply _ ((measurable_obs_proj a) hB)]

/-- Positivity of active selection probability `(loggedObsLaw P_XY π_b) {z | pcRacpSel aHat z} ≠ 0`
under positive propensity on selected actions. -/
theorem loggedObsLaw_sel_ne_zero [MeasurableSingletonClass 𝒜]
    (P_XY : Measure (𝒳 × (𝒜 → 𝒴))) [IsProbabilityMeasure P_XY]
    {π_b : 𝒳 → 𝒜 → ℝ≥0} (hπ_meas : ∀ a, Measurable fun x ↦ π_b x a)
    {aHat : 𝒳 → 𝒜} (haHat : Measurable aHat) (hπ_pos : ∀ x, 0 < π_b x (aHat x)) :
    loggedObsLaw P_XY π_b {z | pcRacpSel aHat z} ≠ 0 := by
  classical
  have hsel := measurableSet_pcRacpSel (𝒴 := 𝒴) haHat
  rw [loggedObsLaw_def, measure_finset_sum_apply]
  have hterm : ∀ a : 𝒜,
      ((P_XY.withDensity (fun xy ↦ (π_b xy.1 a : ℝ≥0∞))).map
        (fun xy ↦ (xy.1, a, xy.2 a))) {z | pcRacpSel aHat z} =
        ∫⁻ xy, Set.indicator {xy : 𝒳 × (𝒜 → 𝒴) | a = aHat xy.1}
          (fun xy ↦ (π_b xy.1 a : ℝ≥0∞)) xy ∂P_XY := fun a ↦ by
    have hpre_eq : (fun xy : 𝒳 × (𝒜 → 𝒴) ↦ (xy.1, a, xy.2 a)) ⁻¹' {z | pcRacpSel aHat z} =
        {xy | a = aHat xy.1} := by
      ext xy; simp [pcRacpSel_def]
    have hmeas_a : MeasurableSet {xy : 𝒳 × (𝒜 → 𝒴) | a = aHat xy.1} := by
      rw [← hpre_eq]
      exact (measurable_obs_proj a) hsel
    rw [Measure.map_apply (measurable_obs_proj a) hsel,
      withDensity_apply _ ((measurable_obs_proj a) hsel), hpre_eq,
      lintegral_indicator hmeas_a]
  simp_rw [hterm]
  have hmeas_ind : ∀ a : 𝒜, Measurable (Set.indicator {xy : 𝒳 × (𝒜 → 𝒴) | a = aHat xy.1}
      (fun xy ↦ (π_b xy.1 a : ℝ≥0∞))) := fun a ↦ by
    have hmeas_a : MeasurableSet {xy : 𝒳 × (𝒜 → 𝒴) | a = aHat xy.1} := by
      have heq : {xy : 𝒳 × (𝒜 → 𝒴) | a = aHat xy.1} = (aHat ∘ Prod.fst) ⁻¹' {a} := by
        ext xy; simp [eq_comm]
      rw [heq]
      exact (haHat.comp measurable_fst) (measurableSet_singleton a)
    exact (((hπ_meas a).comp measurable_fst).coe_nnreal_ennreal).indicator hmeas_a
  rw [← lintegral_finset_sum_fn P_XY Finset.univ fun a _ ↦ hmeas_ind a]
  have hsum_eq : (fun xy : 𝒳 × (𝒜 → 𝒴) ↦
      ∑ a : 𝒜, Set.indicator {xy' : 𝒳 × (𝒜 → 𝒴) | a = aHat xy'.1}
        (fun xy' ↦ (π_b xy'.1 a : ℝ≥0∞)) xy) =
      fun xy ↦ (π_b xy.1 (aHat xy.1) : ℝ≥0∞) := by
    ext xy
    have hpoint : ∀ a : 𝒜,
        Set.indicator {xy' : 𝒳 × (𝒜 → 𝒴) | a = aHat xy'.1}
          (fun xy' ↦ (π_b xy'.1 a : ℝ≥0∞)) xy =
          if a = aHat xy.1 then (π_b xy.1 a : ℝ≥0∞) else 0 := fun a ↦ by
      by_cases h : a = aHat xy.1 <;> simp [Set.indicator, h]
    simp_rw [hpoint]
    simp
  rw [hsum_eq]
  have hmeas_sel : Measurable fun xy : 𝒳 × (𝒜 → 𝒴) ↦ (π_b xy.1 (aHat xy.1) : ℝ≥0∞) := by
    rw [← hsum_eq]
    exact Finset.measurable_sum Finset.univ fun a _ ↦ hmeas_ind a
  refine ne_of_gt ?_
  rw [lintegral_pos_iff_support hmeas_sel]
  have hsupp : Function.support (fun xy : 𝒳 × (𝒜 → 𝒴) ↦ (π_b xy.1 (aHat xy.1) : ℝ≥0∞)) =
      Set.univ := by
    ext xy
    simp [(hπ_pos xy.1).ne']
  rw [hsupp, measure_univ]
  exact zero_lt_one

/-- Bayes propensity covariate-shift identity (`06_appendix.tex:1073-1077`): restricting
`loggedObsLaw P_XY π_b` to `{z | A = aHat X}` and reweighting by `propensityWeight π_b aHat`
yields the exact law of `(X_test, aHat X_test, Y_test(aHat X_test))`. -/
theorem loggedObsLaw_restrict_withDensity_eq [MeasurableSingletonClass 𝒜]
    (P_XY : Measure (𝒳 × (𝒜 → 𝒴))) {π_b : 𝒳 → 𝒜 → ℝ≥0}
    (hπ_meas : ∀ a, Measurable fun x ↦ π_b x a)
    {aHat : 𝒳 → 𝒜} (haHat : Measurable aHat) (hπ_pos : ∀ x, 0 < π_b x (aHat x)) :
    ((loggedObsLaw P_XY π_b).restrict {z | pcRacpSel aHat z}).withDensity
        (fun z ↦ (propensityWeight π_b aHat z : ℝ≥0∞)) =
      P_XY.map (fun xy ↦ (xy.1, aHat xy.1, xy.2 (aHat xy.1))) := by
  classical
  have hsel := measurableSet_pcRacpSel (𝒴 := 𝒴) haHat
  have hw := (measurable_propensityWeight 𝒴 hπ_meas haHat).coe_nnreal_ennreal
  have htest_proj : Measurable fun xy : 𝒳 × (𝒜 → 𝒴) ↦ (xy.1, aHat xy.1, xy.2 (aHat xy.1)) := by
    refine measurable_fst.prodMk ((haHat.comp measurable_fst).prodMk ?_)
    intro s hs
    have hpre : (fun xy : 𝒳 × (𝒜 → 𝒴) ↦ xy.2 (aHat xy.1)) ⁻¹' s =
        ⋃ a : 𝒜, ((aHat ∘ Prod.fst) ⁻¹' {a}) ∩ ((fun xy : 𝒳 × (𝒜 → 𝒴) ↦ xy.2 a) ⁻¹' s) := by
      ext xy; simp
    rw [hpre]
    exact MeasurableSet.iUnion fun a ↦
      ((haHat.comp measurable_fst) (measurableSet_singleton a)).inter
        (((measurable_pi_apply a).comp measurable_snd) hs)
  ext B hB
  rw [withDensity_apply _ hB, Measure.restrict_restrict hB,
    Measure.map_apply htest_proj hB]
  let S : Set (𝒳 × 𝒜 × 𝒴) := B ∩ {z | pcRacpSel aHat z}
  have hS : MeasurableSet S := hB.inter hsel
  let f : 𝒳 × 𝒜 × 𝒴 → ℝ≥0∞ := S.indicator fun z ↦ (propensityWeight π_b aHat z : ℝ≥0∞)
  have hf : Measurable f := hw.indicator hS
  rw [← lintegral_indicator hS]
  change ∫⁻ z, f z ∂loggedObsLaw P_XY π_b = _
  rw [loggedObsLaw_def, lintegral_finset_sum_meas]
  have hterm : ∀ a : 𝒜,
      ∫⁻ z, f z ∂((P_XY.withDensity (fun xy ↦ (π_b xy.1 a : ℝ≥0∞))).map
        (fun xy ↦ (xy.1, a, xy.2 a))) =
        ∫⁻ xy, (π_b xy.1 a : ℝ≥0∞) * f (xy.1, a, xy.2 a) ∂P_XY := fun a ↦ by
    rw [lintegral_map hf (measurable_obs_proj a)]
    exact lintegral_withDensity_eq_lintegral_mul P_XY
      (((hπ_meas a).comp measurable_fst).coe_nnreal_ennreal)
      (hf.comp (measurable_obs_proj a))
  simp_rw [hterm]
  rw [← lintegral_finset_sum_fn P_XY Finset.univ
    (f := fun a xy ↦ (π_b xy.1 a : ℝ≥0∞) * f (xy.1, a, xy.2 a)) fun a _ ↦
    (((hπ_meas a).comp measurable_fst).coe_nnreal_ennreal).mul (hf.comp (measurable_obs_proj a))]
  have hpoint : (fun xy : 𝒳 × (𝒜 → 𝒴) ↦ ∑ a : 𝒜, (π_b xy.1 a : ℝ≥0∞) * f (xy.1, a, xy.2 a)) =
      ((fun xy : 𝒳 × (𝒜 → 𝒴) ↦ (xy.1, aHat xy.1, xy.2 (aHat xy.1))) ⁻¹' B).indicator
        (fun _ ↦ 1) := by
    ext xy
    by_cases hmem : (xy.1, aHat xy.1, xy.2 (aHat xy.1)) ∈ B
    · have hsum_one : (∑ a : 𝒜, (π_b xy.1 a : ℝ≥0∞) * f (xy.1, a, xy.2 a)) = 1 := by
        have h_each : ∀ a : 𝒜, (π_b xy.1 a : ℝ≥0∞) * f (xy.1, a, xy.2 a) =
            if a = aHat xy.1 then 1 else 0 := fun a ↦ by
          by_cases ha : a = aHat xy.1
          · subst ha
            have hS_mem : (xy.1, aHat xy.1, xy.2 (aHat xy.1)) ∈ S :=
              ⟨hmem, (pcRacpSel_def aHat _).mpr rfl⟩
            simp only [↓reduceIte, f, Set.indicator_of_mem hS_mem, propensityWeight_def,
              ← ENNReal.coe_mul, mul_inv_cancel₀ (hπ_pos xy.1).ne', ENNReal.coe_one]
          · have hS_not : (xy.1, a, xy.2 a) ∉ S :=
              fun h ↦ ha ((pcRacpSel_def aHat _).mp h.2)
            simp [ha, f, Set.indicator_of_notMem hS_not]
        simp_rw [h_each]
        simp
      simp [hmem, hsum_one]
    · have h_each : ∀ a : 𝒜, (π_b xy.1 a : ℝ≥0∞) * f (xy.1, a, xy.2 a) = 0 := fun a ↦ by
        have hS_not : (xy.1, a, xy.2 a) ∉ S := by
          rintro ⟨hB_a, hsel_a⟩
          have hsel_eq := (pcRacpSel_def aHat _).mp hsel_a
          dsimp only at hsel_eq
          subst hsel_eq
          exact hmem hB_a
        simp [f, Set.indicator_of_notMem hS_not]
      simp [hmem, h_each]
  rw [hpoint, lintegral_indicator (htest_proj hB), lintegral_const, one_mul,
    Measure.restrict_apply_univ]

end LoggedObsLawDefs

section CalibAndTestFamilyDef

/-- Dependent codomain for `calibAndTestFamily`: `𝒳 × (𝒜 → 𝒴)` at `none` (the test point) and
`𝒳 × 𝒜 × 𝒴` at `some i` (the `i`-th calibration point). -/
abbrev CalibOrTestSpace {m : ℕ} (𝒳 𝒜 𝒴 : Type*) (o : Option (Fin m)) : Type _ :=
  Option.elim o (𝒳 × (𝒜 → 𝒴)) (fun _ ↦ 𝒳 × 𝒜 × 𝒴)

@[nolint defsWithUnderscore] instance instMeasurableSpaceCalibOrTestSpace {m : ℕ} {𝒳 𝒜 𝒴 : Type*}
    [MeasurableSpace 𝒳] [MeasurableSpace 𝒜] [MeasurableSpace 𝒴] (o : Option (Fin m)) :
    MeasurableSpace (CalibOrTestSpace 𝒳 𝒜 𝒴 o) :=
  match o with
  | none => inferInstanceAs (MeasurableSpace (𝒳 × (𝒜 → 𝒴)))
  | some _ => inferInstanceAs (MeasurableSpace (𝒳 × 𝒜 × 𝒴))

/-- Joint family combining the calibration fold `Z_cal : Fin m → Ω → 𝒳 × 𝒜 × 𝒴` (`some i`) and
the test pair `(X_test, Y_test)` (`none`) for stating mutual independence. -/
abbrev calibAndTestFamily {Ω 𝒳 𝒜 𝒴 : Type*} {m : ℕ}
    (Z_cal : Fin m → Ω → 𝒳 × 𝒜 × 𝒴) (X_test : Ω → 𝒳) (Y_test : Ω → 𝒜 → 𝒴)
    (o : Option (Fin m)) : Ω → CalibOrTestSpace 𝒳 𝒜 𝒴 o :=
  match o with
  | none => fun ω ↦ (X_test ω, Y_test ω)
  | some i => Z_cal i

end CalibAndTestFamilyDef

section CoverageTheorems

variable {Ω 𝒳 𝒜 𝒴 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒳]
  [Fintype 𝒜] [Nonempty 𝒜] [MeasurableSpace 𝒜] [MeasurableSingletonClass 𝒜]
  [MeasurableSpace 𝒴]

omit [Fintype 𝒜] [Nonempty 𝒜] [MeasurableSingletonClass 𝒜] in
private lemma iIndepFun_snoc_of_calibAndTestFamily {m : ℕ} {P : Measure Ω}
    {Z_cal : Fin m → Ω → 𝒳 × 𝒜 × 𝒴} {X_test : Ω → 𝒳} {Y_test : Ω → 𝒜 → 𝒴}
    (hindep : iIndepFun (calibAndTestFamily Z_cal X_test Y_test) P)
    {aHat : 𝒳 → 𝒜}
    (hproj : Measurable fun xy : 𝒳 × (𝒜 → 𝒴) ↦ (xy.1, aHat xy.1, xy.2 (aHat xy.1))) :
    iIndepFun (fun k ω ↦ Fin.snoc (α := fun _ ↦ Ω → 𝒳 × 𝒜 × 𝒴) Z_cal
      (fun ω' ↦ (X_test ω', aHat (X_test ω'), Y_test ω' (aHat (X_test ω')))) k ω) P := by
  let emb : Fin (m + 1) ↪ Option (Fin m) :=
    ⟨fun k ↦ Fin.lastCases none some k, fun k₁ k₂ heq ↦ by
      induction k₁ using Fin.lastCases with
      | last =>
          induction k₂ using Fin.lastCases with
          | last => rfl
          | cast j => simp at heq
      | cast i =>
          induction k₂ using Fin.lastCases with
          | last => simp at heq
          | cast j =>
              simp only [Fin.lastCases_castSucc, Option.some.injEq] at heq
              exact congrArg Fin.castSucc heq⟩
  have hemb_last : emb (Fin.last m) = none := by
    change Fin.lastCases none some (Fin.last m) = none
    exact Fin.lastCases_last
  have hemb_cast : ∀ i : Fin m, emb i.castSucc = some i := fun i ↦ by
    change Fin.lastCases none some i.castSucc = some i
    exact Fin.lastCases_castSucc i
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
  intro S sets hsets
  let sets' : (o : Option (Fin m)) → Set (CalibOrTestSpace 𝒳 𝒜 𝒴 o)
    | none => (fun xy : 𝒳 × (𝒜 → 𝒴) ↦ (xy.1, aHat xy.1, xy.2 (aHat xy.1))) ⁻¹'
        sets (Fin.last m)
    | some i => sets i.castSucc
  have hsets' : ∀ o ∈ S.map emb, MeasurableSet (sets' o) := by
    intro o ho
    rcases Finset.mem_map.mp ho with ⟨k, hkS, rfl⟩
    induction k using Fin.lastCases with
    | last =>
        rw [hemb_last]
        exact hproj (hsets (Fin.last m) hkS)
    | cast i =>
        rw [hemb_cast i]
        exact hsets i.castSucc hkS
  have hterm_eq : ∀ k : Fin (m + 1),
      ((fun ω ↦ Fin.snoc (α := fun _ ↦ Ω → 𝒳 × 𝒜 × 𝒴) Z_cal
        (fun ω' ↦ (X_test ω', aHat (X_test ω'), Y_test ω' (aHat (X_test ω')))) k ω) ⁻¹' sets k) =
      calibAndTestFamily Z_cal X_test Y_test (emb k) ⁻¹' sets' (emb k) := fun k ↦ by
    induction k using Fin.lastCases with
    | last =>
        rw [hemb_last]
        ext ω
        simp [sets', calibAndTestFamily]
    | cast i =>
        rw [hemb_cast i]
        ext ω
        simp [sets', calibAndTestFamily]
  have hinter : (⋂ k ∈ S, (fun ω ↦ Fin.snoc (α := fun _ ↦ Ω → 𝒳 × 𝒜 × 𝒴) Z_cal
      (fun ω' ↦ (X_test ω', aHat (X_test ω'), Y_test ω' (aHat (X_test ω')))) k ω) ⁻¹' sets k) =
      ⋂ o ∈ S.map emb, calibAndTestFamily Z_cal X_test Y_test o ⁻¹' sets' o := by
    ext ω
    simp only [Set.mem_iInter, Finset.mem_map]
    constructor
    · rintro h o ⟨k, hkS, rfl⟩
      rw [← hterm_eq k]
      exact h k hkS
    · intro h k hkS
      rw [hterm_eq k]
      exact h (emb k) ⟨k, hkS, rfl⟩
  rw [hinter, hindep.measure_inter_preimage_eq_mul (S.map emb) hsets', Finset.prod_map]
  exact Finset.prod_congr rfl fun k _ ↦ by rw [hterm_eq k]

/-- Direct finite-sample conformal coverage along any fixed measurable policy `aHat : 𝒳 → 𝒜` for
both `pcRacpFullSet` and `pcRacpSet`. -/
theorem pcRacp_full_and_split_coverage_aHat {m : ℕ}
    {P : Measure Ω} [IsProbabilityMeasure P]
    (P_XY : Measure (𝒳 × (𝒜 → 𝒴))) [IsProbabilityMeasure P_XY]
    (κ_hat : Kernel 𝒳 (𝒜 → 𝒴)) [IsMarkovKernel κ_hat]
    {u : 𝒜 → 𝒴 → ℝ} {u_min u_max : ℝ} (hu : ∀ a, Measurable (u a))
    (hmin : ∀ a y, u_min ≤ u a y) (hmax : ∀ a y, u a y ≤ u_max)
    {π_b : 𝒳 → 𝒜 → ℝ≥0} (hπ_meas : ∀ a, Measurable fun x ↦ π_b x a)
    (hπ_sum : ∀ x, ∑ a : 𝒜, π_b x a = 1)
    {aHat : 𝒳 → 𝒜} (haHat : Measurable aHat) (hπ_pos : ∀ x, 0 < π_b x (aHat x))
    {Z_cal : Fin m → Ω → 𝒳 × 𝒜 × 𝒴} (hZ_cal : ∀ i, Measurable (Z_cal i))
    {X_test : Ω → 𝒳} (hX_test : Measurable X_test)
    {Y_test : Ω → 𝒜 → 𝒴} (hY_test : ∀ a, Measurable fun ω ↦ Y_test ω a)
    (hindep : iIndepFun (calibAndTestFamily Z_cal X_test Y_test) P)
    (hcal_law : ∀ i : Fin m, HasLaw (Z_cal i) (loggedObsLaw P_XY π_b) P)
    (htest_law : HasLaw (fun ω ↦ (X_test ω, Y_test ω)) P_XY P)
    {α : ℝ} (hα₀ : 0 ≤ α) :
    ENNReal.ofReal (1 - α) ≤ P {ω | Y_test ω (aHat (X_test ω)) ∈
      pcRacpFullSet κ_hat u u_max π_b aHat α (fun i ↦ Z_cal i ω)
        (X_test ω) (aHat (X_test ω))} ∧
    ENNReal.ofReal (1 - α) ≤ P {ω | Y_test ω (aHat (X_test ω)) ∈
      pcRacpSet κ_hat u u_max π_b aHat α (fun i ↦ Z_cal i ω)
        (X_test ω) (aHat (X_test ω))} := by
  let μ_cal := loggedObsLaw P_XY π_b
  have _ : IsProbabilityMeasure μ_cal := isProbabilityMeasure_loggedObsLaw P_XY hπ_meas hπ_sum
  let proj_test : 𝒳 × (𝒜 → 𝒴) → 𝒳 × 𝒜 × 𝒴 := fun xy ↦ (xy.1, aHat xy.1, xy.2 (aHat xy.1))
  have hproj_test : Measurable proj_test := by
    refine measurable_fst.prodMk ((haHat.comp measurable_fst).prodMk ?_)
    intro s hs
    have hpre : (fun xy : 𝒳 × (𝒜 → 𝒴) ↦ xy.2 (aHat xy.1)) ⁻¹' s =
        ⋃ a : 𝒜, ((aHat ∘ Prod.fst) ⁻¹' {a}) ∩ ((fun xy : 𝒳 × (𝒜 → 𝒴) ↦ xy.2 a) ⁻¹' s) := by
      ext xy; simp
    rw [hpre]
    exact MeasurableSet.iUnion fun a ↦
      ((haHat.comp measurable_fst) (measurableSet_singleton a)).inter
        (((measurable_pi_apply a).comp measurable_snd) hs)
  have hY_pi : Measurable Y_test := measurable_pi_iff.mpr hY_test
  let Z_test : Ω → 𝒳 × 𝒜 × 𝒴 := proj_test ∘ fun ω ↦ (X_test ω, Y_test ω)
  have hZ_test : Measurable Z_test := hproj_test.comp (hX_test.prodMk hY_pi)
  have hindep_Z := iIndepFun_snoc_of_calibAndTestFamily hindep hproj_test
  have htest_dens :
      P.map Z_test = (μ_cal.restrict {z | pcRacpSel aHat z}).withDensity
        (fun z ↦ (propensityWeight π_b aHat z : ℝ≥0∞)) := by
    rw [← Measure.map_map hproj_test (hX_test.prodMk hY_pi), htest_law.map_eq,
      loggedObsLaw_restrict_withDensity_eq P_XY hπ_meas haHat hπ_pos]
  obtain ⟨hcov_full, hcov_split⟩ := activeSubset_conformal_coverage_of_withDensity μ_cal
    (measurableSet_pcRacpSel haHat) (measurable_propensityWeight 𝒴 hπ_meas haHat)
    hZ_cal hZ_test hindep_Z hcal_law
    (loggedObsLaw_sel_ne_zero P_XY hπ_meas haHat hπ_pos) htest_dens
    (measurableSet_pcRacpRel κ_hat hu hmin hmax)
    (fun z ↦ pcRacpRel_mono κ_hat hu hmin hmax z)
    (fun z ↦ pcRacpRel_rightClosed κ_hat hu hmin hmax z)
    (pcRacpRel_top κ_hat u u_max) hα₀
  refine ⟨hcov_full.trans (measure_mono fun ω hω ↦ ?_),
    hcov_split.trans (measure_mono fun ω hω ↦ ?_)⟩
  · dsimp only [Set.mem_ofPred_eq] at hω ⊢
    rw [mem_pcRacpFullSet_aHat_iff, pcRacpBetaFull_def]
    exact hω
  · dsimp only [Set.mem_ofPred_eq] at hω ⊢
    rw [mem_pcRacpSet_aHat_iff,
      pcRacpBetaStar_eq_activeSubsetSplitThreshold κ_hat u u_max π_b aHat α
        (fun i ↦ Z_cal i ω) (X_test ω) (aHat (X_test ω)) (Y_test ω (aHat (X_test ω)))]
    exact hω

omit [MeasurableSpace 𝒳] [MeasurableSpace 𝒜] [MeasurableSingletonClass 𝒜] in
private lemma mem_pcRacpFullSet_of_rel {m : ℕ} (κ_hat : 𝒳 → Measure (𝒜 → 𝒴))
    (u : 𝒜 → 𝒴 → ℝ) (u_max : ℝ) (π_b : 𝒳 → 𝒜 → ℝ≥0) (aHat : 𝒳 → 𝒜)
    (α : ℝ) (Z_cal : Fin m → 𝒳 × 𝒜 × 𝒴) {x : 𝒳} {y : 𝒜 → 𝒴} {a_sel : 𝒜}
    (hrel : pcRacpRel κ_hat u u_max (x, aHat x, y (aHat x))
      (pcRacpBetaFull κ_hat u u_max π_b aHat α Z_cal x (y (aHat x))))
    (hsel : pcRacpBetaFullMax κ_hat u u_max π_b aHat α Z_cal x ≠ ⊤ → a_sel = aHat x) :
    y a_sel ∈ pcRacpFullSet κ_hat u u_max π_b aHat α Z_cal x a_sel := by
  by_cases hb0 : pcRacpBetaFullMax κ_hat u u_max π_b aHat α Z_cal x = ⊤
  · by_cases ha : a_sel = aHat x
    · rw [ha]; exact (mem_pcRacpFullSet_aHat_iff _ _ _ _ _ _ _ _ _).mpr hrel
    · rw [pcRacpFullSet_of_ne_of_top _ _ _ _ _ _ _ ha hb0]; exact Set.mem_univ _
  · rw [hsel hb0]; exact (mem_pcRacpFullSet_aHat_iff _ _ _ _ _ _ _ _ _).mpr hrel

omit [MeasurableSpace 𝒳] [MeasurableSpace 𝒜] [MeasurableSingletonClass 𝒜] in
private lemma mem_pcRacpSet_of_rel {m : ℕ} (κ_hat : 𝒳 → Measure (𝒜 → 𝒴))
    (u : 𝒜 → 𝒴 → ℝ) (u_max : ℝ) (π_b : 𝒳 → 𝒜 → ℝ≥0) (aHat : 𝒳 → 𝒜)
    (α : ℝ) (Z_cal : Fin m → 𝒳 × 𝒜 × 𝒴) {x : 𝒳} {y : 𝒜 → 𝒴} {a_sel : 𝒜}
    (hrel : pcRacpRel κ_hat u u_max (x, aHat x, y (aHat x))
      (pcRacpBetaStar κ_hat u u_max π_b aHat α Z_cal x))
    (hsel : pcRacpBetaStar κ_hat u u_max π_b aHat α Z_cal x ≠ ⊤ → a_sel = aHat x) :
    y a_sel ∈ pcRacpSet κ_hat u u_max π_b aHat α Z_cal x a_sel := by
  by_cases hb : pcRacpBetaStar κ_hat u u_max π_b aHat α Z_cal x = ⊤
  · rw [pcRacpSet_of_top _ _ _ _ _ _ _ hb a_sel]; exact Set.mem_univ _
  · rw [hsel hb]; exact (mem_pcRacpSet_aHat_iff _ _ _ _ _ _ _ _ _).mpr hrel

/-- **Finite-sample policy-coupled coverage of `PC-RACP` under `piRAPref`**:
Both `pcRacpFullSet` and `pcRacpSet` achieve marginal policy-coupled coverage
`≥ ENNReal.ofReal (1 - α)` for `piRAPref u u_max aHat` without requiring any action-tie uniqueness
condition. -/
theorem pcRacp_full_and_split_coverage_piRAPref {m : ℕ}
    {P : Measure Ω} [IsProbabilityMeasure P]
    (P_XY : Measure (𝒳 × (𝒜 → 𝒴))) [IsProbabilityMeasure P_XY]
    (κ_hat : Kernel 𝒳 (𝒜 → 𝒴)) [IsMarkovKernel κ_hat]
    {u : 𝒜 → 𝒴 → ℝ} {u_min u_max : ℝ} (hu : ∀ a, Measurable (u a))
    (hmin : ∀ a y, u_min ≤ u a y) (hmax : ∀ a y, u a y ≤ u_max)
    {π_b : 𝒳 → 𝒜 → ℝ≥0} (hπ_meas : ∀ a, Measurable fun x ↦ π_b x a)
    (hπ_sum : ∀ x, ∑ a : 𝒜, π_b x a = 1)
    {aHat : 𝒳 → 𝒜} (haHat : Measurable aHat) (hπ_pos : ∀ x, 0 < π_b x (aHat x))
    {Z_cal : Fin m → Ω → 𝒳 × 𝒜 × 𝒴} (hZ_cal : ∀ i, Measurable (Z_cal i))
    {X_test : Ω → 𝒳} (hX_test : Measurable X_test)
    {Y_test : Ω → 𝒜 → 𝒴} (hY_test : ∀ a, Measurable fun ω ↦ Y_test ω a)
    (hindep : iIndepFun (calibAndTestFamily Z_cal X_test Y_test) P)
    (hcal_law : ∀ i : Fin m, HasLaw (Z_cal i) (loggedObsLaw P_XY π_b) P)
    (htest_law : HasLaw (fun ω ↦ (X_test ω, Y_test ω)) P_XY P)
    {α : ℝ} (hα₀ : 0 ≤ α) :
    (let C_full := fun ω ↦ pcRacpFullSet κ_hat u u_max π_b aHat α (fun i ↦ Z_cal i ω)
     ENNReal.ofReal (1 - α) ≤ P {ω |
       let a_sel := piRAPref u u_max aHat (C_full ω) (X_test ω)
       Y_test ω a_sel ∈ C_full ω (X_test ω) a_sel}) ∧
    (let C_split := fun ω ↦ pcRacpSet κ_hat u u_max π_b aHat α (fun i ↦ Z_cal i ω)
     ENNReal.ofReal (1 - α) ≤ P {ω |
       let a_sel := piRAPref u u_max aHat (C_split ω) (X_test ω)
       Y_test ω a_sel ∈ C_split ω (X_test ω) a_sel}) := by
  obtain ⟨hcov_full, hcov_split⟩ := pcRacp_full_and_split_coverage_aHat P_XY κ_hat hu hmin hmax
    hπ_meas hπ_sum haHat hπ_pos hZ_cal hX_test hY_test hindep hcal_law htest_law hα₀
  exact ⟨hcov_full.trans (measure_mono fun ω hω ↦
      mem_pcRacpFullSet_of_rel κ_hat u u_max π_b aHat α (fun i ↦ Z_cal i ω)
        ((mem_pcRacpFullSet_aHat_iff _ _ _ _ _ _ _ _ _).mp hω) fun hb0 ↦
        piRAPref_pcRacpFullSet_eq_aHat κ_hat hu hmin hmax π_b aHat α
          (fun i ↦ Z_cal i ω) (X_test ω) hb0),
    hcov_split.trans (measure_mono fun ω hω ↦
      mem_pcRacpSet_of_rel κ_hat u u_max π_b aHat α (fun i ↦ Z_cal i ω)
        ((mem_pcRacpSet_aHat_iff _ _ _ _ _ _ _ _ _).mp hω) fun hb ↦
        piRAPref_pcRacpSet_eq_aHat κ_hat hu hmin hmax π_b aHat α
          (fun i ↦ Z_cal i ω) (X_test ω) hb)⟩

/-- **Finite-sample policy-coupled coverage of `PC-RACP` under canonical `piRA`**:
Under almost-sure strict dominance of `theta` over `gamma` for non-selected actions `a ≠ aHat x`
at finite calibrated multipliers, both `pcRacpFullSet` and `pcRacpSet` achieve marginal
policy-coupled coverage `≥ ENNReal.ofReal (1 - α)` for canonical set-only `piRA u u_max`. -/
theorem pcRacp_full_and_split_coverage_piRA {m : ℕ}
    {P : Measure Ω} [IsProbabilityMeasure P]
    (P_XY : Measure (𝒳 × (𝒜 → 𝒴))) [IsProbabilityMeasure P_XY]
    (κ_hat : Kernel 𝒳 (𝒜 → 𝒴)) [IsMarkovKernel κ_hat]
    {u : 𝒜 → 𝒴 → ℝ} {u_min u_max : ℝ} (hu : ∀ a, Measurable (u a))
    (hmin : ∀ a y, u_min ≤ u a y) (hmax : ∀ a y, u a y ≤ u_max)
    {π_b : 𝒳 → 𝒜 → ℝ≥0} (hπ_meas : ∀ a, Measurable fun x ↦ π_b x a)
    (hπ_sum : ∀ x, ∑ a : 𝒜, π_b x a = 1)
    {aHat : 𝒳 → 𝒜} (haHat : Measurable aHat) (hπ_pos : ∀ x, 0 < π_b x (aHat x))
    {Z_cal : Fin m → Ω → 𝒳 × 𝒜 × 𝒴} (hZ_cal : ∀ i, Measurable (Z_cal i))
    {X_test : Ω → 𝒳} (hX_test : Measurable X_test)
    {Y_test : Ω → 𝒜 → 𝒴} (hY_test : ∀ a, Measurable fun ω ↦ Y_test ω a)
    (hindep : iIndepFun (calibAndTestFamily Z_cal X_test Y_test) P)
    (hcal_law : ∀ i : Fin m, HasLaw (Z_cal i) (loggedObsLaw P_XY π_b) P)
    (htest_law : HasLaw (fun ω ↦ (X_test ω, Y_test ω)) P_XY P)
    {α : ℝ} (hα₀ : 0 ≤ α)
    (hstrict_full : ∀ᵐ ω ∂P,
      pcRacpBetaFullMax κ_hat u u_max π_b aHat α (fun i ↦ Z_cal i ω) (X_test ω) ≠ ⊤ →
      let b := (pcRacpBetaFullMax κ_hat u u_max π_b aHat α (fun i ↦ Z_cal i ω) (X_test ω)).toReal
      ∀ a ≠ aHat (X_test ω),
        gamma κ_hat u u_max (X_test ω) (gOpt κ_hat u u_max (X_test ω) b) a <
          theta κ_hat u u_max (X_test ω) (gOpt κ_hat u u_max (X_test ω) b))
    (hstrict_split : ∀ᵐ ω ∂P,
      pcRacpBetaStar κ_hat u u_max π_b aHat α (fun i ↦ Z_cal i ω) (X_test ω) ≠ ⊤ →
      let b := (pcRacpBetaStar κ_hat u u_max π_b aHat α (fun i ↦ Z_cal i ω) (X_test ω)).toReal
      ∀ a ≠ aHat (X_test ω),
        gamma κ_hat u u_max (X_test ω) (gOpt κ_hat u u_max (X_test ω) b) a <
          theta κ_hat u u_max (X_test ω) (gOpt κ_hat u u_max (X_test ω) b)) :
    (let C_full := fun ω ↦ pcRacpFullSet κ_hat u u_max π_b aHat α (fun i ↦ Z_cal i ω)
     ENNReal.ofReal (1 - α) ≤ P {ω |
       let a_sel := piRA u u_max (C_full ω) (X_test ω)
       Y_test ω a_sel ∈ C_full ω (X_test ω) a_sel}) ∧
    (let C_split := fun ω ↦ pcRacpSet κ_hat u u_max π_b aHat α (fun i ↦ Z_cal i ω)
     ENNReal.ofReal (1 - α) ≤ P {ω |
       let a_sel := piRA u u_max (C_split ω) (X_test ω)
       Y_test ω a_sel ∈ C_split ω (X_test ω) a_sel}) := by
  obtain ⟨hcov_full, hcov_split⟩ := pcRacp_full_and_split_coverage_aHat P_XY κ_hat hu hmin hmax
    hπ_meas hπ_sum haHat hπ_pos hZ_cal hX_test hY_test hindep hcal_law htest_law hα₀
  exact ⟨hcov_full.trans (measure_mono_ae (hstrict_full.mono fun ω hstr hω ↦
      mem_pcRacpFullSet_of_rel κ_hat u u_max π_b aHat α (fun i ↦ Z_cal i ω)
        ((mem_pcRacpFullSet_aHat_iff _ _ _ _ _ _ _ _ _).mp hω) fun hb0 ↦
        piRA_pcRacpFullSet_eq_aHat_of_strict κ_hat hu hmin hmax π_b aHat α
          (fun i ↦ Z_cal i ω) (X_test ω) hb0 (hstr hb0))),
    hcov_split.trans (measure_mono_ae (hstrict_split.mono fun ω hstr hω ↦
      mem_pcRacpSet_of_rel κ_hat u u_max π_b aHat α (fun i ↦ Z_cal i ω)
        ((mem_pcRacpSet_aHat_iff _ _ _ _ _ _ _ _ _).mp hω) fun hb ↦
        piRA_pcRacpSet_eq_aHat_of_strict κ_hat hu hmin hmax π_b aHat α
          (fun i ↦ Z_cal i ω) (X_test ω) hb (hstr hb)))⟩

private lemma activeSubsetSplitThreshold_le_iff_of_ne_top {α₀ : Type*} {m : ℕ}
    (sel : α₀ → Prop) (w : α₀ → ℝ≥0) {R : α₀ → ℝ≥0∞ → Prop}
    (hR_mono : ∀ a {b₁ b₂ : ℝ≥0∞}, b₁ ≤ b₂ → R a b₁ → R a b₂)
    (hR_rc : ∀ a {b : ℝ≥0∞}, (∀ r > b, R a r) → R a b)
    (α : ℝ) (Z_cal : Fin m → α₀) (Z_test : α₀) {b : ℝ≥0∞} (hb : b ≠ ⊤) :
    activeSubsetSplitThreshold sel w R α Z_cal Z_test ≤ b ↔
      (by
        classical
        exact ENNReal.ofReal (1 - α) *
          ((∑ i : Fin m, if sel (Z_cal i) then (w (Z_cal i) : ℝ≥0∞) else 0) + (w Z_test : ℝ≥0∞)) ≤
          ∑ i : Fin m,
            if sel (Z_cal i) ∧ R (Z_cal i) b then (w (Z_cal i) : ℝ≥0∞) else 0) := by
  classical
  rw [activeSubsetSplitThreshold_def]
  let L := ENNReal.ofReal (1 - α) *
    ((∑ i : Fin m, if sel (Z_cal i) then (w (Z_cal i) : ℝ≥0∞) else 0) + (w Z_test : ℝ≥0∞))
  let P_i : Fin m → ℝ≥0∞ → Prop := fun i r ↦ sel (Z_cal i) ∧ R (Z_cal i) r
  let u_i : Fin m → ℝ≥0∞ := fun i ↦ (w (Z_cal i) : ℝ≥0∞)
  set q : ℝ≥0∞ := sInf {r : ℝ≥0∞ | L ≤ ∑ i : Fin m, if P_i i r then u_i i else 0}
  change q ≤ b ↔ L ≤ ∑ i : Fin m, if P_i i b then u_i i else 0
  refine ⟨fun hqb ↦ ?_, fun hb_mem ↦ sInf_le hb_mem⟩
  have hq_ne_top : q ≠ ⊤ := ne_top_of_le_ne_top hb hqb
  let J : Finset (Fin m) := Finset.univ.filter fun i ↦ ¬ P_i i q
  by_cases hJ : J = ∅
  · obtain ⟨b₀, hb₀S, _⟩ := sInf_lt_iff.mp (lt_top_iff_ne_top.mpr hq_ne_top)
    simp only [Set.mem_ofPred_eq] at hb₀S
    refine hb₀S.trans (Finset.sum_le_sum fun i _ ↦ ?_)
    have hPi_q : P_i i q := by
      by_contra hnot
      have hiJ : i ∈ J := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hnot⟩
      rw [hJ] at hiJ
      exact Finset.notMem_empty i hiJ
    have hPi_b : P_i i b := ⟨hPi_q.1, hR_mono (Z_cal i) hqb hPi_q.2⟩
    by_cases h0 : P_i i b₀ <;> simp [h0, hPi_b]
  · have hJ_ne : J.Nonempty := Finset.nonempty_iff_ne_empty.mpr hJ
    have hbad : ∀ i : Fin m, ∃ r : ℝ≥0∞, q < r ∧ (i ∈ J → ¬ P_i i r) := fun i ↦ by
      by_cases hi : i ∈ J
      · have hnot : ¬ P_i i q := (Finset.mem_filter.mp hi).2
        by_cases hsel_i : sel (Z_cal i)
        · have hnotR : ¬ R (Z_cal i) q := fun hR ↦ hnot ⟨hsel_i, hR⟩
          have hnot_all : ¬ (∀ r > q, R (Z_cal i) r) := fun hall ↦ hnotR (hR_rc (Z_cal i) hall)
          push Not at hnot_all
          obtain ⟨r, hqr, hnr⟩ := hnot_all
          exact ⟨r, hqr, fun _ hp ↦ hnr hp.2⟩
        · exact ⟨⊤, lt_top_iff_ne_top.mpr hq_ne_top, fun _ hp ↦ hsel_i hp.1⟩
      · exact ⟨⊤, lt_top_iff_ne_top.mpr hq_ne_top, fun hmem ↦ False.elim (hi hmem)⟩
    choose r hqr hnr using hbad
    let r₀ : ℝ≥0∞ := J.inf' hJ_ne r
    have hqr₀ : q < r₀ := (Finset.lt_inf'_iff hJ_ne).mpr fun i _ ↦ hqr i
    obtain ⟨b₁, hb₁S, hb₁r₀⟩ := sInf_lt_iff.mp hqr₀
    simp only [Set.mem_ofPred_eq] at hb₁S
    refine hb₁S.trans (Finset.sum_le_sum fun i _ ↦ ?_)
    by_cases hiJ : i ∈ J
    · have hbri : b₁ < r i := hb₁r₀.trans_le (Finset.inf'_le r hiJ)
      have hnot_b₁ : ¬ P_i i b₁ := fun hp ↦
        hnr i hiJ ⟨hp.1, hR_mono (Z_cal i) hbri.le hp.2⟩
      simp [hnot_b₁]
    · have hPi_q : P_i i q := by
        by_contra hnot
        exact hiJ (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hnot⟩)
      have hPi_b : P_i i b := ⟨hPi_q.1, hR_mono (Z_cal i) hqb hPi_q.2⟩
      by_cases h1 : P_i i b₁ <;> simp [h1, hPi_b]

private lemma activeSubsetFullThreshold_le_iff_of_nonneg {α₀ : Type*} {m : ℕ}
    (sel : α₀ → Prop) (w : α₀ → ℝ≥0) {R : α₀ → ℝ≥0∞ → Prop}
    (hR_mono : ∀ a {b₁ b₂ : ℝ≥0∞}, b₁ ≤ b₂ → R a b₁ → R a b₂)
    (hR_rc : ∀ a {b : ℝ≥0∞}, (∀ r > b, R a r) → R a b)
    (hR_top : ∀ a, R a ⊤) {α : ℝ} (hα : 0 ≤ α)
    (Z_cal : Fin m → α₀) (Z_test : α₀) (b : ℝ≥0∞) :
    activeSubsetFullThreshold sel w R α Z_cal Z_test ≤ b ↔
      (by
        classical
        exact ENNReal.ofReal (1 - α) *
          ((∑ i : Fin m, if sel (Z_cal i) then (w (Z_cal i) : ℝ≥0∞) else 0) + (w Z_test : ℝ≥0∞)) ≤
          (∑ i : Fin m, if sel (Z_cal i) ∧ R (Z_cal i) b then (w (Z_cal i) : ℝ≥0∞) else 0) +
            (if R Z_test b then (w Z_test : ℝ≥0∞) else 0)) := by
  classical
  rw [activeSubsetFullThreshold_def]
  let L := ENNReal.ofReal (1 - α) *
    ((∑ i : Fin m, if sel (Z_cal i) then (w (Z_cal i) : ℝ≥0∞) else 0) + (w Z_test : ℝ≥0∞))
  set q : ℝ≥0∞ := sInf {r : ℝ≥0∞ | L ≤
    (∑ i : Fin m, if sel (Z_cal i) ∧ R (Z_cal i) r then (w (Z_cal i) : ℝ≥0∞) else 0) +
      (if R Z_test r then (w Z_test : ℝ≥0∞) else 0)}
  change q ≤ b ↔ L ≤
    (∑ i : Fin m, if sel (Z_cal i) ∧ R (Z_cal i) b then (w (Z_cal i) : ℝ≥0∞) else 0) +
      (if R Z_test b then (w Z_test : ℝ≥0∞) else 0)
  by_cases hb : b = ⊤
  · subst hb
    simp only [le_top, hR_top, and_true, ↓reduceIte, true_iff, L]
    exact (mul_le_mul' (ENNReal.ofReal_le_one.mpr (sub_le_self 1 hα)) le_rfl).trans_eq (one_mul _)
  · let Z_ext : Fin (m + 1) → α₀ := Fin.snoc (α := fun _ ↦ α₀) Z_cal Z_test
    let sel_ext : Fin (m + 1) → Prop :=
      Fin.snoc (α := fun _ ↦ Prop) (fun i ↦ sel (Z_cal i)) True
    let P_ext : Fin (m + 1) → ℝ≥0∞ → Prop := fun k r ↦ sel_ext k ∧ R (Z_ext k) r
    let u_ext : Fin (m + 1) → ℝ≥0∞ := fun k ↦ if sel_ext k then (w (Z_ext k) : ℝ≥0∞) else 0
    have hnum : ∀ r : ℝ≥0∞,
        ((∑ i : Fin m, if sel (Z_cal i) ∧ R (Z_cal i) r then (w (Z_cal i) : ℝ≥0∞) else 0) +
          (if R Z_test r then (w Z_test : ℝ≥0∞) else 0)) =
        ∑ k : Fin (m + 1), if P_ext k r then u_ext k else 0 := fun r ↦ by
      rw [Fin.sum_univ_castSucc]
      congr 1
      · refine Finset.sum_congr rfl fun i _ ↦ ?_
        by_cases hs : sel (Z_cal i) <;> by_cases hr : R (Z_cal i) r <;>
          simp [P_ext, u_ext, sel_ext, Z_ext, hs, hr]
      · by_cases hr : R Z_test r <;> simp [P_ext, u_ext, sel_ext, Z_ext, hr]
    refine ⟨fun hqb ↦ ?_, fun hb_mem ↦ sInf_le hb_mem⟩
    have hq_ne_top : q ≠ ⊤ := ne_top_of_le_ne_top hb hqb
    let J : Finset (Fin (m + 1)) := Finset.univ.filter fun k ↦ ¬ P_ext k q
    by_cases hJ : J = ∅
    · obtain ⟨b₀, hb₀S, _⟩ := sInf_lt_iff.mp (lt_top_iff_ne_top.mpr hq_ne_top)
      simp only [Set.mem_ofPred_eq] at hb₀S
      rw [hnum b₀] at hb₀S
      rw [hnum b]
      refine hb₀S.trans (Finset.sum_le_sum fun k _ ↦ ?_)
      have hPk_q : P_ext k q := by
        by_contra hnot
        have hkJ : k ∈ J := Finset.mem_filter.mpr ⟨Finset.mem_univ k, hnot⟩
        rw [hJ] at hkJ
        exact Finset.notMem_empty k hkJ
      have hPk_b : P_ext k b := ⟨hPk_q.1, hR_mono (Z_ext k) hqb hPk_q.2⟩
      by_cases h0 : P_ext k b₀ <;> simp [h0, hPk_b]
    · have hJ_ne : J.Nonempty := Finset.nonempty_iff_ne_empty.mpr hJ
      have hbad : ∀ k : Fin (m + 1), ∃ r : ℝ≥0∞, q < r ∧ (k ∈ J → ¬ P_ext k r) := fun k ↦ by
        by_cases hk : k ∈ J
        · have hnot : ¬ P_ext k q := (Finset.mem_filter.mp hk).2
          by_cases hsel_k : sel_ext k
          · have hnotR : ¬ R (Z_ext k) q := fun hR ↦ hnot ⟨hsel_k, hR⟩
            have hnot_all : ¬ (∀ r > q, R (Z_ext k) r) := fun hall ↦ hnotR (hR_rc (Z_ext k) hall)
            push Not at hnot_all
            obtain ⟨r, hqr, hnr⟩ := hnot_all
            exact ⟨r, hqr, fun _ hp ↦ hnr hp.2⟩
          · exact ⟨⊤, lt_top_iff_ne_top.mpr hq_ne_top, fun _ hp ↦ hsel_k hp.1⟩
        · exact ⟨⊤, lt_top_iff_ne_top.mpr hq_ne_top, fun hmem ↦ False.elim (hk hmem)⟩
      choose r hqr hnr using hbad
      let r₀ : ℝ≥0∞ := J.inf' hJ_ne r
      have hqr₀ : q < r₀ := (Finset.lt_inf'_iff hJ_ne).mpr fun k _ ↦ hqr k
      obtain ⟨b₁, hb₁S, hb₁r₀⟩ := sInf_lt_iff.mp hqr₀
      simp only [Set.mem_ofPred_eq] at hb₁S
      rw [hnum b₁] at hb₁S
      rw [hnum b]
      refine hb₁S.trans (Finset.sum_le_sum fun k _ ↦ ?_)
      by_cases hkJ : k ∈ J
      · have hbrk : b₁ < r k := hb₁r₀.trans_le (Finset.inf'_le r hkJ)
        have hnot_b₁ : ¬ P_ext k b₁ := fun hp ↦
          hnr k hkJ ⟨hp.1, hR_mono (Z_ext k) hbrk.le hp.2⟩
        simp [hnot_b₁]
      · have hPk_q : P_ext k q := by
          by_contra hnot
          exact hkJ (Finset.mem_filter.mpr ⟨Finset.mem_univ k, hnot⟩)
        have hPk_b : P_ext k b := ⟨hPk_q.1, hR_mono (Z_ext k) hqb hPk_q.2⟩
        by_cases h1 : P_ext k b₁ <;> simp [h1, hPk_b]

omit [MeasurableSpace Ω] [MeasurableSpace 𝒜] [MeasurableSingletonClass 𝒜] in
/-- Galois characterization of `pcRacpBetaStar` at finite thresholds `b ≠ ⊤`. -/
theorem pcRacpBetaStar_le_iff_of_ne_top [Nonempty 𝒴] {m : ℕ}
    (κ_hat : Kernel 𝒳 (𝒜 → 𝒴)) [IsMarkovKernel κ_hat]
    {u : 𝒜 → 𝒴 → ℝ} {u_min u_max : ℝ} (hu : ∀ a, Measurable (u a))
    (hmin : ∀ a y, u_min ≤ u a y) (hmax : ∀ a y, u a y ≤ u_max)
    (π_b : 𝒳 → 𝒜 → ℝ≥0) (aHat : 𝒳 → 𝒜) (α : ℝ)
    (Z_cal : Fin m → 𝒳 × 𝒜 × 𝒴) (x_test : 𝒳) {b : ℝ≥0∞} (hb : b ≠ ⊤) :
    pcRacpBetaStar κ_hat u u_max π_b aHat α Z_cal x_test ≤ b ↔
      (by
        classical
        exact ENNReal.ofReal (1 - α) *
          ((∑ i : Fin m, if pcRacpSel aHat (Z_cal i)
            then (propensityWeight π_b aHat (Z_cal i) : ℝ≥0∞) else 0) +
            (((π_b x_test (aHat x_test))⁻¹ : ℝ≥0) : ℝ≥0∞)) ≤
          ∑ i : Fin m, if pcRacpSel aHat (Z_cal i) ∧ pcRacpRel κ_hat u u_max (Z_cal i) b
            then (propensityWeight π_b aHat (Z_cal i) : ℝ≥0∞) else 0) := by
  classical
  let y₀ : 𝒴 := Classical.arbitrary 𝒴
  rw [pcRacpBetaStar_eq_activeSubsetSplitThreshold κ_hat u u_max π_b aHat α
    Z_cal x_test (aHat x_test) y₀]
  have hw : (propensityWeight π_b aHat (x_test, aHat x_test, y₀) : ℝ≥0∞) =
      (((π_b x_test (aHat x_test))⁻¹ : ℝ≥0) : ℝ≥0∞) := by
    rw [propensityWeight_def]
  rw [← hw]
  exact activeSubsetSplitThreshold_le_iff_of_ne_top (pcRacpSel aHat) (propensityWeight π_b aHat)
    (fun z ↦ pcRacpRel_mono κ_hat hu hmin hmax z)
    (fun z ↦ pcRacpRel_rightClosed κ_hat hu hmin hmax z)
    α Z_cal (x_test, aHat x_test, y₀) hb

omit [MeasurableSpace Ω] [MeasurableSpace 𝒜] [MeasurableSingletonClass 𝒜] in
/-- Galois characterization of `pcRacpBetaFull` for `0 ≤ α`. -/
theorem pcRacpBetaFull_le_iff_of_nonneg {m : ℕ}
    (κ_hat : Kernel 𝒳 (𝒜 → 𝒴)) [IsMarkovKernel κ_hat]
    {u : 𝒜 → 𝒴 → ℝ} {u_min u_max : ℝ} (hu : ∀ a, Measurable (u a))
    (hmin : ∀ a y, u_min ≤ u a y) (hmax : ∀ a y, u a y ≤ u_max)
    (π_b : 𝒳 → 𝒜 → ℝ≥0) (aHat : 𝒳 → 𝒜) {α : ℝ} (hα : 0 ≤ α)
    (Z_cal : Fin m → 𝒳 × 𝒜 × 𝒴) (x_test : 𝒳) (y : 𝒴) (b : ℝ≥0∞) :
    pcRacpBetaFull κ_hat u u_max π_b aHat α Z_cal x_test y ≤ b ↔
      (by
        classical
        exact ENNReal.ofReal (1 - α) *
          ((∑ i : Fin m, if pcRacpSel aHat (Z_cal i)
            then (propensityWeight π_b aHat (Z_cal i) : ℝ≥0∞) else 0) +
            (((π_b x_test (aHat x_test))⁻¹ : ℝ≥0) : ℝ≥0∞)) ≤
          (∑ i : Fin m, if pcRacpSel aHat (Z_cal i) ∧ pcRacpRel κ_hat u u_max (Z_cal i) b
            then (propensityWeight π_b aHat (Z_cal i) : ℝ≥0∞) else 0) +
            (if pcRacpRel κ_hat u u_max (x_test, aHat x_test, y) b
              then (((π_b x_test (aHat x_test))⁻¹ : ℝ≥0) : ℝ≥0∞) else 0)) := by
  classical
  rw [pcRacpBetaFull_def]
  have hw : (propensityWeight π_b aHat (x_test, aHat x_test, y) : ℝ≥0∞) =
      (((π_b x_test (aHat x_test))⁻¹ : ℝ≥0) : ℝ≥0∞) := by
    rw [propensityWeight_def]
  rw [← hw]
  exact activeSubsetFullThreshold_le_iff_of_nonneg (pcRacpSel aHat) (propensityWeight π_b aHat)
    (fun z ↦ pcRacpRel_mono κ_hat hu hmin hmax z)
    (fun z ↦ pcRacpRel_rightClosed κ_hat hu hmin hmax z)
    (pcRacpRel_top κ_hat u u_max) hα Z_cal (x_test, aHat x_test, y) b

private lemma measurable_pi_eval_act {Λ Γ 𝒳₀ 𝒜₀ 𝒴₀ : Type*}
    [MeasurableSpace Λ] [MeasurableSpace Γ] [MeasurableSpace 𝒳₀]
    [Countable 𝒜₀] [MeasurableSpace 𝒜₀] [MeasurableSingletonClass 𝒜₀] [MeasurableSpace 𝒴₀]
    {aL : Λ → 𝒳₀ → 𝒜₀} (haL : Measurable fun p : Λ × 𝒳₀ ↦ aL p.1 p.2)
    {gx : Λ × Γ → 𝒳₀} (hgx : Measurable gx)
    {f : Λ × Γ → 𝒜₀ → 𝒴₀} (hf : ∀ a, Measurable fun p ↦ f p a) :
    Measurable fun p : Λ × Γ ↦ f p (aL p.1 (gx p)) := by
  intro s hs
  have ha : Measurable fun p : Λ × Γ ↦ aL p.1 (gx p) := haL.comp (measurable_fst.prodMk hgx)
  have hpre : (fun p : Λ × Γ ↦ f p (aL p.1 (gx p))) ⁻¹' s =
      ⋃ a : 𝒜₀, {p | aL p.1 (gx p) = a} ∩ ((fun p : Λ × Γ ↦ f p a) ⁻¹' s) := by
    ext p; simp
  rw [hpre]
  exact MeasurableSet.iUnion fun a ↦
    ((measurableSet_singleton a).preimage ha).inter ((hf a) hs)

private lemma pcRacp_algorithm1_threeSplit_rel_coverage {n_train n_learn m : ℕ}
    (hn : 0 < n_learn) {P : Measure Ω} [IsProbabilityMeasure P]
    (P_XY : Measure (𝒳 × (𝒜 → 𝒴))) [IsProbabilityMeasure P_XY]
    (κ_hat : Kernel ((Fin n_train → 𝒳 × 𝒜 × 𝒴) × 𝒳) (𝒜 → 𝒴)) [IsMarkovKernel κ_hat]
    {u : 𝒜 → 𝒴 → ℝ} {u_min u_max : ℝ} (hu : ∀ a, Measurable (u a))
    (hmin : ∀ a y, u_min ≤ u a y) (hmax : ∀ a y, u a y ≤ u_max)
    {π_b : 𝒳 → 𝒜 → ℝ≥0} (hπ_meas : ∀ a, Measurable fun x ↦ π_b x a)
    (hπ_sum : ∀ x, ∑ a : 𝒜, π_b x a = 1) (hπ_pos : ∀ x a, 0 < π_b x a)
    {Z_train : Fin n_train → Ω → 𝒳 × 𝒜 × 𝒴} (hZ_train : ∀ k, Measurable (Z_train k))
    {X_learn : Fin n_learn → Ω → 𝒳} (hX_learn : ∀ j, Measurable (X_learn j))
    {Z_cal : Fin m → Ω → 𝒳 × 𝒜 × 𝒴} (hZ_cal : ∀ i, Measurable (Z_cal i))
    {X_test : Ω → 𝒳} (hX_test : Measurable X_test)
    {Y_test : Ω → 𝒜 → 𝒴} (hY_test : ∀ a, Measurable fun ω ↦ Y_test ω a)
    (hindep_tl : IndepFun (fun ω ↦ (fun k ↦ Z_train k ω, fun j ↦ X_learn j ω))
      (fun ω ↦ (fun i ↦ Z_cal i ω, (X_test ω, Y_test ω))) P)
    (hindep_cal : iIndepFun (calibAndTestFamily Z_cal X_test Y_test) P)
    (hcal_law : ∀ i : Fin m, HasLaw (Z_cal i) (loggedObsLaw P_XY π_b) P)
    (htest_law : HasLaw (fun ω ↦ (X_test ω, Y_test ω)) P_XY P)
    {α : ℝ} (hα₀ : 0 < α) :
    let κ_fit : Ω → Kernel 𝒳 (𝒜 → 𝒴) := fun ω ↦ condTrainKernel κ_hat (fun k ↦ Z_train k ω)
    let β_hat : Ω → ℝ := fun ω ↦ learnedBeta (κ_fit ω) u u_max α (fun j ↦ X_learn j ω)
    let aHat : Ω → 𝒳 → 𝒜 := fun ω x ↦ learnedPolicy (κ_fit ω) u u_max (β_hat ω) x
    (ENNReal.ofReal (1 - α) ≤ P {ω |
       pcRacpRel (κ_fit ω) u u_max (X_test ω, aHat ω (X_test ω), Y_test ω (aHat ω (X_test ω)))
         (pcRacpBetaFull (κ_fit ω) u u_max π_b (aHat ω) α (fun i ↦ Z_cal i ω)
           (X_test ω) (Y_test ω (aHat ω (X_test ω))))}) ∧
    (ENNReal.ofReal (1 - α) ≤ P {ω |
       pcRacpRel (κ_fit ω) u u_max (X_test ω, aHat ω (X_test ω), Y_test ω (aHat ω (X_test ω)))
         (pcRacpBetaStar (κ_fit ω) u u_max π_b (aHat ω) α (fun i ↦ Z_cal i ω)
           (X_test ω))}) := by
  classical
  intro κ_fit β_hat aHat
  let 𝒯 := Fin n_train → 𝒳 × 𝒜 × 𝒴
  let Λ := 𝒯 × (Fin n_learn → 𝒳)
  let Γ := (Fin m → 𝒳 × 𝒜 × 𝒴) × (𝒳 × (𝒜 → 𝒴))
  let W : Ω → Λ := fun ω ↦ (fun k ↦ Z_train k ω, fun j ↦ X_learn j ω)
  let G : Ω → Γ := fun ω ↦ (fun i ↦ Z_cal i ω, (X_test ω, Y_test ω))
  have hW : Measurable W := (measurable_pi_iff.mpr hZ_train).prodMk (measurable_pi_iff.mpr hX_learn)
  have hG : Measurable G :=
    (measurable_pi_iff.mpr hZ_cal).prodMk (hX_test.prodMk (measurable_pi_iff.mpr hY_test))
  let μ_W : Measure Λ := P.map W
  let Q : Measure Γ := P.map G
  have _ : IsProbabilityMeasure μ_W :=
    (Measure.isProbabilityMeasure_map_iff hW.aemeasurable).mpr inferInstance
  have _ : IsProbabilityMeasure Q :=
    (Measure.isProbabilityMeasure_map_iff hG.aemeasurable).mpr inferInstance
  have hprod_law : P.map (fun ω ↦ (W ω, G ω)) = μ_W.prod Q :=
    hindep_tl.map_prod_eq_prod_map_map hW.aemeasurable hG.aemeasurable
  let βL : Λ → ℝ := fun l ↦ learnedBeta (condTrainKernel κ_hat l.1) u u_max α l.2
  have hβL_meas : Measurable βL := by
    refine measurable_of_Iic fun r ↦ ?_
    by_cases hr : 0 ≤ r
    · have hpre : βL ⁻¹' Set.Iic r = {l : Λ | 1 - α ≤
          (∑ j : Fin n_learn, gOpt κ_hat u u_max (l.1, l.2 j) r) / (n_learn : ℝ)} := by
        ext l
        change learnedBeta (condTrainKernel κ_hat l.1) u u_max α l.2 ≤ r ↔ _
        rw [learnedBeta_le_iff (condTrainKernel κ_hat l.1) hu hmin hmax hα₀ hn l.2 hr,
          empiricalMeanCoverage_def]
        simp_rw [gOpt_condTrainKernel]
        rfl
      rw [hpre]
      exact measurableSet_le measurable_const ((Finset.measurable_sum Finset.univ fun j _ ↦
        (measurable_gOpt_prod κ_hat hu hmin hmax).comp
          ((measurable_fst.prodMk ((measurable_pi_apply j).comp measurable_snd)).prodMk
            measurable_const)).div_const _)
    · have hpre : βL ⁻¹' Set.Iic r = ∅ := by
        ext l
        simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_empty_iff_false, iff_false, not_le]
        exact lt_of_lt_of_le (not_le.mp hr) (learnedBeta_nonneg _ u u_max α l.2)
      rw [hpre]; exact MeasurableSet.empty
  let aL : Λ → 𝒳 → 𝒜 := fun l x ↦ learnedPolicy (condTrainKernel κ_hat l.1) u u_max (βL l) x
  have haL_prod : Measurable fun p : Λ × 𝒳 ↦ aL p.1 p.2 := by
    have heq : (fun p : Λ × 𝒳 ↦ aL p.1 p.2) = fun p ↦ optAction κ_hat u u_max (p.1.1, p.2)
        (gOptUI κ_hat u u_max (p.1.1, p.2) (βL p.1) : ℝ) := by
      ext p; dsimp [aL]
      rw [learnedPolicy_def, learnedCoverage_def, ← gOptUI_coe _ hu hmin hmax,
        optAction_condTrainKernel, gOptUI_condTrainKernel]
    rw [heq]
    have htx : Measurable fun p : Λ × 𝒳 ↦ (p.1.1, p.2) :=
      (measurable_fst.comp measurable_fst).prodMk measurable_snd
    exact (measurable_optAction_prod κ_hat hu u_max).comp
      (htx.prodMk ((measurable_gOptUI_prod κ_hat hu hmin hmax).comp
        (htx.prodMk (hβL_meas.comp measurable_fst))))
  have haL : ∀ l : Λ, Measurable (aL l) := fun l ↦
    haL_prod.comp (measurable_const.prodMk measurable_id)
  have hQ_indep : iIndepFun
      (calibAndTestFamily (fun i (γ : Γ) ↦ γ.1 i) (fun γ ↦ γ.2.1) (fun γ ↦ γ.2.2)) Q := by
    let ψ := calibAndTestFamily (fun i (γ : Γ) ↦ γ.1 i) (fun γ ↦ γ.2.1) (fun γ ↦ γ.2.2)
    let hψ_meas : ∀ o : Option (Fin m), Measurable (ψ o)
      | none => measurable_snd
      | some i => (measurable_pi_apply i).comp measurable_fst
    rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
    intro S sets hsets
    have hG_pre : ∀ o : Option (Fin m), G ⁻¹' (ψ o ⁻¹' sets o) =
        calibAndTestFamily Z_cal X_test Y_test o ⁻¹' sets o := fun o ↦ by
      cases o <;> rfl
    have hmeas_inter : MeasurableSet (⋂ o ∈ S, ψ o ⁻¹' sets o) :=
      MeasurableSet.biInter (Finset.countable_toSet S) fun o ho ↦ (hψ_meas o) (hsets o ho)
    change (P.map G) (⋂ o ∈ S, ψ o ⁻¹' sets o) = ∏ o ∈ S, (P.map G) (ψ o ⁻¹' sets o)
    rw [Measure.map_apply hG hmeas_inter, Set.preimage_iInter₂]
    simp_rw [hG_pre]
    rw [hindep_cal.measure_inter_preimage_eq_mul S hsets]
    exact Finset.prod_congr rfl fun o ho ↦ by
      rw [Measure.map_apply hG ((hψ_meas o) (hsets o ho)), hG_pre o]
  have hQ_cal : ∀ i : Fin m, HasLaw (fun γ : Γ ↦ γ.1 i) (loggedObsLaw P_XY π_b) Q := fun i ↦
    let hm_i : Measurable fun γ : Γ ↦ γ.1 i := (measurable_pi_apply i).comp measurable_fst
    ⟨hm_i.aemeasurable, by rw [Measure.map_map hm_i hG]; exact (hcal_law i).map_eq⟩
  have hQ_test : HasLaw (fun γ : Γ ↦ γ.2) P_XY Q :=
    ⟨measurable_snd.aemeasurable, by rw [Measure.map_map measurable_snd hG]; exact htest_law.map_eq⟩
  have hR_meas := measurableSet_pcRacpRel κ_hat hu hmin hmax
  have hx_test : Measurable fun p : Λ × Γ ↦ p.2.2.1 :=
    measurable_fst.comp (measurable_snd.comp measurable_snd)
  let zTestP : Λ × Γ → 𝒳 × 𝒜 × 𝒴 := fun p ↦
    (p.2.2.1, aL p.1 p.2.2.1, p.2.2.2 (aL p.1 p.2.2.1))
  have hzTestP_meas : Measurable zTestP := hx_test.prodMk
    ((haL_prod.comp (measurable_fst.prodMk hx_test)).prodMk
      (measurable_pi_eval_act haL_prod hx_test fun a ↦
        (measurable_pi_apply a).comp (measurable_snd.comp (measurable_snd.comp measurable_snd))))
  have hw_cal_meas : ∀ i : Fin m, Measurable fun p : Λ × Γ ↦
      (propensityWeight π_b (aL p.1) (p.2.1 i) : ℝ≥0∞) := fun i ↦ by
    have hx_i : Measurable fun p : Λ × Γ ↦ (p.2.1 i).1 :=
      measurable_fst.comp ((measurable_pi_apply i).comp (measurable_fst.comp measurable_snd))
    simp_rw [propensityWeight_def]
    exact (measurable_pi_eval_act haL_prod hx_i
      fun a ↦ (hπ_meas a).comp hx_i).inv.coe_nnreal_ennreal
  have hw_test_meas : Measurable fun p : Λ × Γ ↦
      (propensityWeight π_b (aL p.1) (zTestP p) : ℝ≥0∞) := by
    simp_rw [propensityWeight_def]
    exact (measurable_pi_eval_act haL_prod hx_test
      fun a ↦ (hπ_meas a).comp hx_test).inv.coe_nnreal_ennreal
  have hsel_cal_meas : ∀ i : Fin m, MeasurableSet {p : Λ × Γ | pcRacpSel (aL p.1) (p.2.1 i)} :=
    fun i ↦ by
      have hz_i : Measurable fun p : Λ × Γ ↦ p.2.1 i :=
        (measurable_pi_apply i).comp (measurable_fst.comp measurable_snd)
      have ha_i : Measurable fun p : Λ × Γ ↦ aL p.1 (p.2.1 i).1 :=
        haL_prod.comp (measurable_fst.prodMk (measurable_fst.comp hz_i))
      have heq : {p : Λ × Γ | pcRacpSel (aL p.1) (p.2.1 i)} =
          ⋃ a : 𝒜, {p | (p.2.1 i).2.1 = a} ∩ {p | aL p.1 (p.2.1 i).1 = a} := by
        ext p; simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff, pcRacpSel_def]
        exact ⟨fun h ↦ ⟨(p.2.1 i).2.1, rfl, h.symm⟩, fun ⟨_, h1, h2⟩ ↦ h1.trans h2.symm⟩
      rw [heq]
      exact MeasurableSet.iUnion fun a ↦ ((measurableSet_singleton a).preimage
        (measurable_fst.comp (measurable_snd.comp hz_i))).inter
        ((measurableSet_singleton a).preimage ha_i)
  have hLHS_meas : Measurable fun p : Λ × Γ ↦ ENNReal.ofReal (1 - α) *
      ((∑ i : Fin m, if pcRacpSel (aL p.1) (p.2.1 i)
        then (propensityWeight π_b (aL p.1) (p.2.1 i) : ℝ≥0∞) else 0) +
        (propensityWeight π_b (aL p.1) (zTestP p) : ℝ≥0∞)) :=
    ((Finset.measurable_sum Finset.univ fun i _ ↦
      Measurable.ite (hsel_cal_meas i) (hw_cal_meas i) measurable_const).add
      hw_test_meas).const_mul _
  have hR_lift : ∀ (f : Λ × Γ → 𝒳 × 𝒜 × 𝒴) (hf : Measurable f)
      (g : Λ × Γ → ℝ≥0∞) (hg : Measurable g),
      MeasurableSet {p : Λ × Γ | pcRacpRel (condTrainKernel κ_hat p.1.1) u u_max (f p) (g p)} :=
    fun f hf g hg ↦ by
      have heq : {p : Λ × Γ | pcRacpRel (condTrainKernel κ_hat p.1.1) u u_max (f p) (g p)} =
          (fun p : Λ × Γ ↦ (((p.1.1, (f p).1), (f p).2.1, (f p).2.2), g p)) ⁻¹'
            {q : ((𝒯 × 𝒳) × 𝒜 × 𝒴) × ℝ≥0∞ | pcRacpRel κ_hat u u_max q.1 q.2} := by
        ext p; simp [pcRacpRel_condTrainKernel]
      rw [heq]
      exact hR_meas.preimage
        (((((measurable_fst.comp measurable_fst).prodMk (measurable_fst.comp hf)).prodMk
          ((measurable_fst.comp (measurable_snd.comp hf)).prodMk
            (measurable_snd.comp (measurable_snd.comp hf))))).prodMk hg)
  have hbFull_meas : Measurable fun p : Λ × Γ ↦
      pcRacpBetaFull (condTrainKernel κ_hat p.1.1) u u_max π_b (aL p.1) α p.2.1 p.2.2.1
        (p.2.2.2 (aL p.1 p.2.2.1)) := by
    refine measurable_of_Iic fun b ↦ ?_
    have hpre : (fun p : Λ × Γ ↦ pcRacpBetaFull (condTrainKernel κ_hat p.1.1) u u_max π_b
        (aL p.1) α p.2.1 p.2.2.1 (p.2.2.2 (aL p.1 p.2.2.1))) ⁻¹' Set.Iic b =
        {p : Λ × Γ | ENNReal.ofReal (1 - α) *
          ((∑ i : Fin m, if pcRacpSel (aL p.1) (p.2.1 i)
            then (propensityWeight π_b (aL p.1) (p.2.1 i) : ℝ≥0∞) else 0) +
            (propensityWeight π_b (aL p.1) (zTestP p) : ℝ≥0∞)) ≤
          (∑ i : Fin m, if pcRacpSel (aL p.1) (p.2.1 i) ∧
              pcRacpRel (condTrainKernel κ_hat p.1.1) u u_max (p.2.1 i) b
            then (propensityWeight π_b (aL p.1) (p.2.1 i) : ℝ≥0∞) else 0) +
            (if pcRacpRel (condTrainKernel κ_hat p.1.1) u u_max (zTestP p) b
              then (propensityWeight π_b (aL p.1) (zTestP p) : ℝ≥0∞) else 0)} := by
      ext p; simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_ofPred_eq]; rw [pcRacpBetaFull_def]
      exact activeSubsetFullThreshold_le_iff_of_nonneg (pcRacpSel (aL p.1))
        (propensityWeight π_b (aL p.1))
        (fun z ↦ pcRacpRel_mono (condTrainKernel κ_hat p.1.1) hu hmin hmax z)
        (fun z ↦ pcRacpRel_rightClosed (condTrainKernel κ_hat p.1.1) hu hmin hmax z)
        (pcRacpRel_top (condTrainKernel κ_hat p.1.1) u u_max) hα₀.le p.2.1 (zTestP p) b
    rw [hpre]
    exact measurableSet_le hLHS_meas
      ((Finset.measurable_sum Finset.univ fun i _ ↦ Measurable.ite ((hsel_cal_meas i).inter
        (hR_lift (fun p ↦ p.2.1 i)
          ((measurable_pi_apply i).comp (measurable_fst.comp measurable_snd)) _ measurable_const))
        (hw_cal_meas i) measurable_const).add
        (Measurable.ite (hR_lift zTestP hzTestP_meas _ measurable_const)
          hw_test_meas measurable_const))
  have hbSplit_meas : Measurable fun p : Λ × Γ ↦
      pcRacpBetaStar (condTrainKernel κ_hat p.1.1) u u_max π_b (aL p.1) α p.2.1 p.2.2.1 := by
    refine measurable_of_Iic fun b ↦ ?_
    by_cases hb : b = ⊤
    · subst hb; simp
    · have hpre : (fun p : Λ × Γ ↦
          pcRacpBetaStar (condTrainKernel κ_hat p.1.1) u u_max π_b (aL p.1) α p.2.1 p.2.2.1) ⁻¹'
            Set.Iic b =
          {p : Λ × Γ | ENNReal.ofReal (1 - α) *
            ((∑ i : Fin m, if pcRacpSel (aL p.1) (p.2.1 i)
              then (propensityWeight π_b (aL p.1) (p.2.1 i) : ℝ≥0∞) else 0) +
              (propensityWeight π_b (aL p.1) (zTestP p) : ℝ≥0∞)) ≤
            ∑ i : Fin m, if pcRacpSel (aL p.1) (p.2.1 i) ∧
                pcRacpRel (condTrainKernel κ_hat p.1.1) u u_max (p.2.1 i) b
              then (propensityWeight π_b (aL p.1) (p.2.1 i) : ℝ≥0∞) else 0} := by
        ext p; simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_ofPred_eq]
        rw [pcRacpBetaStar_eq_activeSubsetSplitThreshold (condTrainKernel κ_hat p.1.1) u u_max π_b
          (aL p.1) α p.2.1 p.2.2.1 (aL p.1 p.2.2.1) (p.2.2.2 (aL p.1 p.2.2.1))]
        exact activeSubsetSplitThreshold_le_iff_of_ne_top (pcRacpSel (aL p.1))
          (propensityWeight π_b (aL p.1))
          (fun z ↦ pcRacpRel_mono (condTrainKernel κ_hat p.1.1) hu hmin hmax z)
          (fun z ↦ pcRacpRel_rightClosed (condTrainKernel κ_hat p.1.1) hu hmin hmax z)
          α p.2.1 (zTestP p) hb
      rw [hpre]
      exact measurableSet_le hLHS_meas (Finset.measurable_sum Finset.univ fun i _ ↦
        Measurable.ite ((hsel_cal_meas i).inter
          (hR_lift (fun p ↦ p.2.1 i)
            ((measurable_pi_apply i).comp (measurable_fst.comp measurable_snd)) _ measurable_const))
          (hw_cal_meas i) measurable_const)
  let E_full : Set (Λ × Γ) := {p | pcRacpRel (condTrainKernel κ_hat p.1.1) u u_max (zTestP p)
    (pcRacpBetaFull (condTrainKernel κ_hat p.1.1) u u_max π_b (aL p.1) α p.2.1 p.2.2.1
      (p.2.2.2 (aL p.1 p.2.2.1)))}
  let E_split : Set (Λ × Γ) := {p | pcRacpRel (condTrainKernel κ_hat p.1.1) u u_max (zTestP p)
    (pcRacpBetaStar (condTrainKernel κ_hat p.1.1) u u_max π_b (aL p.1) α p.2.1 p.2.2.1)}
  have hE_full_meas : MeasurableSet E_full := hR_lift zTestP hzTestP_meas _ hbFull_meas
  have hE_split_meas : MeasurableSet E_split := hR_lift zTestP hzTestP_meas _ hbSplit_meas
  have hslice : ∀ l : Λ,
      ENNReal.ofReal (1 - α) ≤ Q (Prod.mk l ⁻¹' E_full) ∧
      ENNReal.ofReal (1 - α) ≤ Q (Prod.mk l ⁻¹' E_split) := fun l ↦ by
    have hcov_l := pcRacp_full_and_split_coverage_aHat (P := Q) P_XY
      (condTrainKernel κ_hat l.1) hu hmin hmax hπ_meas hπ_sum (haL l)
      (fun x ↦ hπ_pos x (aL l x)) (fun i ↦ (measurable_pi_apply i).comp measurable_fst)
      (measurable_fst.comp measurable_snd)
      (fun a ↦ (measurable_pi_apply a).comp (measurable_snd.comp measurable_snd))
      hQ_indep hQ_cal hQ_test hα₀.le
    exact ⟨hcov_l.1.trans (measure_mono fun γ hγ ↦
        (mem_pcRacpFullSet_aHat_iff _ _ _ _ _ _ _ _ _).mp hγ),
      hcov_l.2.trans (measure_mono fun γ hγ ↦
        (mem_pcRacpSet_aHat_iff _ _ _ _ _ _ _ _ _).mp hγ)⟩
  have hlift : ∀ {E : Set (Λ × Γ)}, MeasurableSet E →
      (∀ l : Λ, ENNReal.ofReal (1 - α) ≤ Q (Prod.mk l ⁻¹' E)) →
      ENNReal.ofReal (1 - α) ≤ P ((fun ω ↦ (W ω, G ω)) ⁻¹' E) := fun {E} hE hQ ↦ by
    rw [← Measure.map_apply (hW.prodMk hG) hE, hprod_law, Measure.prod_apply hE]
    calc ENNReal.ofReal (1 - α) = ∫⁻ _l, ENNReal.ofReal (1 - α) ∂μ_W := by simp [measure_univ]
      _ ≤ ∫⁻ l, Q (Prod.mk l ⁻¹' E) ∂μ_W := lintegral_mono hQ
  exact ⟨hlift hE_full_meas fun l ↦ (hslice l).1, hlift hE_split_meas fun l ↦ (hslice l).2⟩

/-- **End-to-end 3-split Algorithm 1 coverage theorem (`PC-RACP`)**:
Given a training fold `Z_train : Fin n_train → Ω → 𝒳 × 𝒜 × 𝒴` fitting a training-dependent
Markov outcome model `κ_hat : Kernel ((Fin n_train → 𝒳 × 𝒜 × 𝒴) × 𝒳) (𝒜 → 𝒴)`, a nonempty
learning fold `X_learn : Fin n_learn → Ω → 𝒳` (`0 < n_learn`) from which $\hat{\beta}(\omega)$
and $\hat{a}_\omega(\cdot)$ are learned via `learnedBeta` and `learnedPolicy`, and an independent
calibration fold `Z_cal : Fin m → Ω → 𝒳 × 𝒜 × 𝒴` plus test pair `(X_test, Y_test)`, both
`pcRacpFullSet` and `pcRacpSet` achieve unconditional marginal policy-coupled coverage
`≥ ENNReal.ofReal (1 - α)` for `piRAPref` (`0 < α`). -/
theorem pcRacp_algorithm1_threeSplit_coverage {n_train n_learn m : ℕ} (hn : 0 < n_learn)
    {P : Measure Ω} [IsProbabilityMeasure P]
    (P_XY : Measure (𝒳 × (𝒜 → 𝒴))) [IsProbabilityMeasure P_XY]
    (κ_hat : Kernel ((Fin n_train → 𝒳 × 𝒜 × 𝒴) × 𝒳) (𝒜 → 𝒴)) [IsMarkovKernel κ_hat]
    {u : 𝒜 → 𝒴 → ℝ} {u_min u_max : ℝ} (hu : ∀ a, Measurable (u a))
    (hmin : ∀ a y, u_min ≤ u a y) (hmax : ∀ a y, u a y ≤ u_max)
    {π_b : 𝒳 → 𝒜 → ℝ≥0} (hπ_meas : ∀ a, Measurable fun x ↦ π_b x a)
    (hπ_sum : ∀ x, ∑ a : 𝒜, π_b x a = 1) (hπ_pos : ∀ x a, 0 < π_b x a)
    {Z_train : Fin n_train → Ω → 𝒳 × 𝒜 × 𝒴} (hZ_train : ∀ k, Measurable (Z_train k))
    {X_learn : Fin n_learn → Ω → 𝒳} (hX_learn : ∀ j, Measurable (X_learn j))
    {Z_cal : Fin m → Ω → 𝒳 × 𝒜 × 𝒴} (hZ_cal : ∀ i, Measurable (Z_cal i))
    {X_test : Ω → 𝒳} (hX_test : Measurable X_test)
    {Y_test : Ω → 𝒜 → 𝒴} (hY_test : ∀ a, Measurable fun ω ↦ Y_test ω a)
    (hindep_tl : IndepFun (fun ω ↦ (fun k ↦ Z_train k ω, fun j ↦ X_learn j ω))
      (fun ω ↦ (fun i ↦ Z_cal i ω, (X_test ω, Y_test ω))) P)
    (hindep_cal : iIndepFun (calibAndTestFamily Z_cal X_test Y_test) P)
    (hcal_law : ∀ i : Fin m, HasLaw (Z_cal i) (loggedObsLaw P_XY π_b) P)
    (htest_law : HasLaw (fun ω ↦ (X_test ω, Y_test ω)) P_XY P)
    {α : ℝ} (hα₀ : 0 < α) :
    let κ_fit : Ω → Kernel 𝒳 (𝒜 → 𝒴) := fun ω ↦ condTrainKernel κ_hat (fun k ↦ Z_train k ω)
    let β_hat : Ω → ℝ := fun ω ↦ learnedBeta (κ_fit ω) u u_max α (fun j ↦ X_learn j ω)
    let aHat : Ω → 𝒳 → 𝒜 := fun ω x ↦ learnedPolicy (κ_fit ω) u u_max (β_hat ω) x
    (ENNReal.ofReal (1 - α) ≤ P {ω |
       let C_full := pcRacpFullSet (κ_fit ω) u u_max π_b (aHat ω) α (fun i ↦ Z_cal i ω)
       let a_sel := piRAPref u u_max (aHat ω) C_full (X_test ω)
       Y_test ω a_sel ∈ C_full (X_test ω) a_sel}) ∧
    (ENNReal.ofReal (1 - α) ≤ P {ω |
       let C_split := pcRacpSet (κ_fit ω) u u_max π_b (aHat ω) α (fun i ↦ Z_cal i ω)
       let a_sel := piRAPref u u_max (aHat ω) C_split (X_test ω)
       Y_test ω a_sel ∈ C_split (X_test ω) a_sel}) := by
  intro κ_fit β_hat aHat
  have hrel := pcRacp_algorithm1_threeSplit_rel_coverage hn P_XY κ_hat hu hmin hmax hπ_meas
    hπ_sum hπ_pos hZ_train hX_learn hZ_cal hX_test hY_test hindep_tl hindep_cal hcal_law
    htest_law hα₀
  exact ⟨hrel.1.trans (measure_mono fun ω hω ↦
      mem_pcRacpFullSet_of_rel (κ_fit ω) u u_max π_b (aHat ω) α (fun i ↦ Z_cal i ω) hω fun hb0 ↦
        piRAPref_pcRacpFullSet_eq_aHat (κ_fit ω) hu hmin hmax π_b (aHat ω) α
          (fun i ↦ Z_cal i ω) (X_test ω) hb0),
    hrel.2.trans (measure_mono fun ω hω ↦
      mem_pcRacpSet_of_rel (κ_fit ω) u u_max π_b (aHat ω) α (fun i ↦ Z_cal i ω) hω fun hb ↦
        piRAPref_pcRacpSet_eq_aHat (κ_fit ω) hu hmin hmax π_b (aHat ω) α
          (fun i ↦ Z_cal i ω) (X_test ω) hb)⟩

/-- **End-to-end 3-split Algorithm 1 coverage theorem (`PC-RACP`) under canonical `piRA`**:
Under almost-sure strict dominance of `theta` over `gamma` for non-selected actions
`a ≠ aHat ω (X_test ω)` at finite calibrated multipliers, both `pcRacpFullSet` and `pcRacpSet`
achieve unconditional marginal policy-coupled coverage `≥ ENNReal.ofReal (1 - α)` for canonical
set-only `piRA u u_max`. -/
theorem pcRacp_algorithm1_threeSplit_coverage_piRA {n_train n_learn m : ℕ} (hn : 0 < n_learn)
    {P : Measure Ω} [IsProbabilityMeasure P]
    (P_XY : Measure (𝒳 × (𝒜 → 𝒴))) [IsProbabilityMeasure P_XY]
    (κ_hat : Kernel ((Fin n_train → 𝒳 × 𝒜 × 𝒴) × 𝒳) (𝒜 → 𝒴)) [IsMarkovKernel κ_hat]
    {u : 𝒜 → 𝒴 → ℝ} {u_min u_max : ℝ} (hu : ∀ a, Measurable (u a))
    (hmin : ∀ a y, u_min ≤ u a y) (hmax : ∀ a y, u a y ≤ u_max)
    {π_b : 𝒳 → 𝒜 → ℝ≥0} (hπ_meas : ∀ a, Measurable fun x ↦ π_b x a)
    (hπ_sum : ∀ x, ∑ a : 𝒜, π_b x a = 1) (hπ_pos : ∀ x a, 0 < π_b x a)
    {Z_train : Fin n_train → Ω → 𝒳 × 𝒜 × 𝒴} (hZ_train : ∀ k, Measurable (Z_train k))
    {X_learn : Fin n_learn → Ω → 𝒳} (hX_learn : ∀ j, Measurable (X_learn j))
    {Z_cal : Fin m → Ω → 𝒳 × 𝒜 × 𝒴} (hZ_cal : ∀ i, Measurable (Z_cal i))
    {X_test : Ω → 𝒳} (hX_test : Measurable X_test)
    {Y_test : Ω → 𝒜 → 𝒴} (hY_test : ∀ a, Measurable fun ω ↦ Y_test ω a)
    (hindep_tl : IndepFun (fun ω ↦ (fun k ↦ Z_train k ω, fun j ↦ X_learn j ω))
      (fun ω ↦ (fun i ↦ Z_cal i ω, (X_test ω, Y_test ω))) P)
    (hindep_cal : iIndepFun (calibAndTestFamily Z_cal X_test Y_test) P)
    (hcal_law : ∀ i : Fin m, HasLaw (Z_cal i) (loggedObsLaw P_XY π_b) P)
    (htest_law : HasLaw (fun ω ↦ (X_test ω, Y_test ω)) P_XY P)
    {α : ℝ} (hα₀ : 0 < α)
    (hstrict_full : ∀ᵐ ω ∂P,
      let κ_fit := condTrainKernel κ_hat (fun k ↦ Z_train k ω)
      let β_hat := learnedBeta κ_fit u u_max α (fun j ↦ X_learn j ω)
      let aHat := fun x ↦ learnedPolicy κ_fit u u_max β_hat x
      pcRacpBetaFullMax κ_fit u u_max π_b aHat α (fun i ↦ Z_cal i ω) (X_test ω) ≠ ⊤ →
      let b := (pcRacpBetaFullMax κ_fit u u_max π_b aHat α
        (fun i ↦ Z_cal i ω) (X_test ω)).toReal
      ∀ a ≠ aHat (X_test ω),
        gamma κ_fit u u_max (X_test ω) (gOpt κ_fit u u_max (X_test ω) b) a <
          theta κ_fit u u_max (X_test ω) (gOpt κ_fit u u_max (X_test ω) b))
    (hstrict_split : ∀ᵐ ω ∂P,
      let κ_fit := condTrainKernel κ_hat (fun k ↦ Z_train k ω)
      let β_hat := learnedBeta κ_fit u u_max α (fun j ↦ X_learn j ω)
      let aHat := fun x ↦ learnedPolicy κ_fit u u_max β_hat x
      pcRacpBetaStar κ_fit u u_max π_b aHat α (fun i ↦ Z_cal i ω) (X_test ω) ≠ ⊤ →
      let b := (pcRacpBetaStar κ_fit u u_max π_b aHat α
        (fun i ↦ Z_cal i ω) (X_test ω)).toReal
      ∀ a ≠ aHat (X_test ω),
        gamma κ_fit u u_max (X_test ω) (gOpt κ_fit u u_max (X_test ω) b) a <
          theta κ_fit u u_max (X_test ω) (gOpt κ_fit u u_max (X_test ω) b)) :
    let κ_fit : Ω → Kernel 𝒳 (𝒜 → 𝒴) := fun ω ↦ condTrainKernel κ_hat (fun k ↦ Z_train k ω)
    let β_hat : Ω → ℝ := fun ω ↦ learnedBeta (κ_fit ω) u u_max α (fun j ↦ X_learn j ω)
    let aHat : Ω → 𝒳 → 𝒜 := fun ω x ↦ learnedPolicy (κ_fit ω) u u_max (β_hat ω) x
    (ENNReal.ofReal (1 - α) ≤ P {ω |
       let C_full := pcRacpFullSet (κ_fit ω) u u_max π_b (aHat ω) α (fun i ↦ Z_cal i ω)
       let a_sel := piRA u u_max C_full (X_test ω)
       Y_test ω a_sel ∈ C_full (X_test ω) a_sel}) ∧
    (ENNReal.ofReal (1 - α) ≤ P {ω |
       let C_split := pcRacpSet (κ_fit ω) u u_max π_b (aHat ω) α (fun i ↦ Z_cal i ω)
       let a_sel := piRA u u_max C_split (X_test ω)
       Y_test ω a_sel ∈ C_split (X_test ω) a_sel}) := by
  intro κ_fit β_hat aHat
  have hrel := pcRacp_algorithm1_threeSplit_rel_coverage hn P_XY κ_hat hu hmin hmax hπ_meas
    hπ_sum hπ_pos hZ_train hX_learn hZ_cal hX_test hY_test hindep_tl hindep_cal hcal_law
    htest_law hα₀
  refine ⟨hrel.1.trans (measure_mono_ae ?_), hrel.2.trans (measure_mono_ae ?_)⟩
  · filter_upwards [hstrict_full] with ω hs hω
    exact mem_pcRacpFullSet_of_rel (κ_fit ω) u u_max π_b (aHat ω) α (fun i ↦ Z_cal i ω) hω
      fun hb0 ↦ piRA_pcRacpFullSet_eq_aHat_of_strict (κ_fit ω) hu hmin hmax π_b (aHat ω) α
        (fun i ↦ Z_cal i ω) (X_test ω) hb0 (hs hb0)
  · filter_upwards [hstrict_split] with ω hs hω
    exact mem_pcRacpSet_of_rel (κ_fit ω) u u_max π_b (aHat ω) α (fun i ↦ Z_cal i ω) hω
      fun hb ↦ piRA_pcRacpSet_eq_aHat_of_strict (κ_fit ω) hu hmin hmax π_b (aHat ω) α
        (fun i ↦ Z_cal i ω) (X_test ω) hb (hs hb)

/-- **Fixed-model corollary of `pcRacp_algorithm1_threeSplit_coverage`** (conditioning on the
training fold via a fixed Markov kernel `κ_hat : Kernel 𝒳 (𝒜 → 𝒴)`, matching Appendix B.9). -/
theorem pcRacp_algorithm1_fixedModel_coverage {n_learn m : ℕ} (hn : 0 < n_learn)
    {P : Measure Ω} [IsProbabilityMeasure P]
    (P_XY : Measure (𝒳 × (𝒜 → 𝒴))) [IsProbabilityMeasure P_XY]
    (κ_hat : Kernel 𝒳 (𝒜 → 𝒴)) [IsMarkovKernel κ_hat]
    {u : 𝒜 → 𝒴 → ℝ} {u_min u_max : ℝ} (hu : ∀ a, Measurable (u a))
    (hmin : ∀ a y, u_min ≤ u a y) (hmax : ∀ a y, u a y ≤ u_max)
    {π_b : 𝒳 → 𝒜 → ℝ≥0} (hπ_meas : ∀ a, Measurable fun x ↦ π_b x a)
    (hπ_sum : ∀ x, ∑ a : 𝒜, π_b x a = 1) (hπ_pos : ∀ x a, 0 < π_b x a)
    {X_learn : Fin n_learn → Ω → 𝒳} (hX_learn : ∀ j, Measurable (X_learn j))
    {Z_cal : Fin m → Ω → 𝒳 × 𝒜 × 𝒴} (hZ_cal : ∀ i, Measurable (Z_cal i))
    {X_test : Ω → 𝒳} (hX_test : Measurable X_test)
    {Y_test : Ω → 𝒜 → 𝒴} (hY_test : ∀ a, Measurable fun ω ↦ Y_test ω a)
    (hindep_learn : IndepFun (fun ω j ↦ X_learn j ω)
      (fun ω ↦ (fun i ↦ Z_cal i ω, (X_test ω, Y_test ω))) P)
    (hindep_cal : iIndepFun (calibAndTestFamily Z_cal X_test Y_test) P)
    (hcal_law : ∀ i : Fin m, HasLaw (Z_cal i) (loggedObsLaw P_XY π_b) P)
    (htest_law : HasLaw (fun ω ↦ (X_test ω, Y_test ω)) P_XY P)
    {α : ℝ} (hα₀ : 0 < α) :
    let β_hat : Ω → ℝ := fun ω ↦ learnedBeta κ_hat u u_max α (fun j ↦ X_learn j ω)
    let aHat : Ω → 𝒳 → 𝒜 := fun ω x ↦ learnedPolicy κ_hat u u_max (β_hat ω) x
    (ENNReal.ofReal (1 - α) ≤ P {ω |
       let C_full := pcRacpFullSet κ_hat u u_max π_b (aHat ω) α (fun i ↦ Z_cal i ω)
       let a_sel := piRAPref u u_max (aHat ω) C_full (X_test ω)
       Y_test ω a_sel ∈ C_full (X_test ω) a_sel}) ∧
    (ENNReal.ofReal (1 - α) ≤ P {ω |
       let C_split := pcRacpSet κ_hat u u_max π_b (aHat ω) α (fun i ↦ Z_cal i ω)
       let a_sel := piRAPref u u_max (aHat ω) C_split (X_test ω)
       Y_test ω a_sel ∈ C_split (X_test ω) a_sel}) := by
  let κ' : Kernel ((Fin 0 → 𝒳 × 𝒜 × 𝒴) × 𝒳) (𝒜 → 𝒴) := κ_hat.comap Prod.snd measurable_snd
  let Z0 : Fin 0 → Ω → 𝒳 × 𝒜 × 𝒴 := fun k ↦ k.elim0
  have hindep' : IndepFun (fun ω ↦ (fun k ↦ Z0 k ω, fun j ↦ X_learn j ω))
      (fun ω ↦ (fun i ↦ Z_cal i ω, (X_test ω, Y_test ω))) P := by
    let e : (Fin n_learn → 𝒳) → (Fin 0 → 𝒳 × 𝒜 × 𝒴) × (Fin n_learn → 𝒳) :=
      fun l ↦ (Fin.elim0, l)
    have he : Measurable e := measurable_const.prodMk measurable_id
    have hfun : (fun ω ↦ (fun k ↦ Z0 k ω, fun j ↦ X_learn j ω)) =
        e ∘ (fun ω j ↦ X_learn j ω) := by
      ext ω : 1
      refine Prod.ext (funext fun k ↦ k.elim0) rfl
    rw [hfun]
    exact hindep_learn.comp he measurable_id
  have hκ_eq : ∀ z : Fin 0 → 𝒳 × 𝒜 × 𝒴,
      (condTrainKernel κ' z : 𝒳 → Measure (𝒜 → 𝒴)) = κ_hat := fun z ↦ by
    ext x s
    simp [κ', Kernel.comap_apply]
  simpa [hκ_eq] using pcRacp_algorithm1_threeSplit_coverage (n_train := 0) hn P_XY κ' hu hmin
    hmax hπ_meas hπ_sum hπ_pos (fun k ↦ k.elim0) hX_learn hZ_cal hX_test hY_test hindep'
    hindep_cal hcal_law htest_law hα₀

end CoverageTheorems

section PluginAndRandomizedEvaluation

/-- Plug-in baseline prediction set (`06_appendix.tex:1224-1227`):
$\widehat{C}_{\mathrm{plug}}(x, a) := \{y \in \mathcal{Y} : u(a, y) \ge
\hat{\gamma}(x, 1 - \alpha, a)\}$. -/
@[nolint defsWithUnderscore] noncomputable def pluginPredSet {𝒳 𝒜 𝒴 : Type*} [MeasurableSpace 𝒴]
    (κ_hat : 𝒳 → Measure (𝒜 → 𝒴)) (u : 𝒜 → 𝒴 → ℝ) (u_max α : ℝ)
    (x : 𝒳) (a : 𝒜) : Set 𝒴 :=
  optimalThresholdSet κ_hat u u_max (1 - α) x a

/-- Plug-in baseline action $\hat{a}_{\mathrm{plug}}(x, 1 - \alpha)$
(`06_appendix.tex:1212-1215`). -/
noncomputable def pluginAction {𝒳 𝒜 𝒴 : Type*} [Fintype 𝒜] [Nonempty 𝒜] [MeasurableSpace 𝒴]
    (κ_hat : 𝒳 → Measure (𝒜 → 𝒴)) (u : 𝒜 → 𝒴 → ℝ) (u_max α : ℝ) (x : 𝒳) : 𝒜 :=
  optAction κ_hat u u_max x (1 - α)

/-- Plug-in baseline worst-case utility threshold $\hat{\theta}_{\mathrm{plug}}(x, 1 - \alpha)$
(`06_appendix.tex:1218-1221`). -/
noncomputable def pluginTheta {𝒳 𝒜 𝒴 : Type*} [Fintype 𝒜] [Nonempty 𝒜] [MeasurableSpace 𝒴]
    (κ_hat : 𝒳 → Measure (𝒜 → 𝒴)) (u : 𝒜 → 𝒴 → ℝ) (u_max α : ℝ) (x : 𝒳) : ℝ :=
  theta κ_hat u u_max x (1 - α)

/-- Exact equality $\pi_{\mathrm{RA}}(x; \widehat{C}_{\mathrm{plug}}) =
\hat{a}_{\mathrm{plug}}(x, 1 - \alpha)$ for the plug-in baseline (`06_appendix.tex:1228`). -/
theorem piRA_pluginPredSet_eq_pluginAction {𝒳 𝒜 𝒴 : Type*} [Fintype 𝒜] [Nonempty 𝒜]
    [MeasurableSpace 𝒴] (κ_hat : 𝒳 → Measure (𝒜 → 𝒴)) {u : 𝒜 → 𝒴 → ℝ}
    {u_min u_max : ℝ} (hu : ∀ a, Measurable (u a))
    (hmin : ∀ a y, u_min ≤ u a y) (hmax : ∀ a y, u a y ≤ u_max)
    {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) (x : 𝒳) [IsProbabilityMeasure (κ_hat x)] :
    piRA u u_max (pluginPredSet κ_hat u u_max α) x =
      pluginAction κ_hat u u_max α x := by
  have ht : 1 - α ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [hα.2], by linarith [hα.1]⟩
  rw [piRA_def, pluginAction, optAction_def]
  congr 1
  ext a
  exact infUtility_optimalThresholdSet κ_hat (x := x) a (hu a) (hmin a) (hmax a) ht

/-- Exact equality $\nu_{\mathrm{RA}}(x; \widehat{C}_{\mathrm{plug}}) =
\hat{\theta}_{\mathrm{plug}}(x, 1 - \alpha)$ for the plug-in baseline
(`06_appendix.tex:1218-1228`). -/
theorem nuRA_pluginPredSet_eq_pluginTheta {𝒳 𝒜 𝒴 : Type*} [Fintype 𝒜] [Nonempty 𝒜]
    [MeasurableSpace 𝒴] (κ_hat : 𝒳 → Measure (𝒜 → 𝒴)) {u : 𝒜 → 𝒴 → ℝ}
    {u_min u_max : ℝ} (hu : ∀ a, Measurable (u a))
    (hmin : ∀ a y, u_min ≤ u a y) (hmax : ∀ a y, u a y ≤ u_max)
    {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) (x : 𝒳) [IsProbabilityMeasure (κ_hat x)] :
    nuRA u u_max (pluginPredSet κ_hat u u_max α) x =
      pluginTheta κ_hat u u_max α x := by
  have ht : 1 - α ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [hα.2], by linarith [hα.1]⟩
  rw [nuRA_def, pluginTheta, theta_def]
  congr 1
  ext a
  exact infUtility_optimalThresholdSet κ_hat (x := x) a (hu a) (hmin a) (hmax a) ht

/-- Randomized-trial coverage identification (`06_appendix.tex:1239-1245`): when treatment
assignment `T_test : Ω → 𝒜` is independent of `(X_test, Y_test)` with `P {T_test = t} ≠ 0` for
every arm `t : 𝒜`, policy-coupled coverage of a fixed rule `(aHat, C_hat)` equals the sum over
arms `t : 𝒜` of the arm-conditioned probability that `aHat X_test = t` and the observed outcome
`Y_test ω (T_test ω)` belongs to `C_hat (X_test ω)`. -/
theorem randomized_trial_coverage_identification {Ω 𝒳 𝒜 𝒴 : Type*}
    [MeasurableSpace Ω] [MeasurableSpace 𝒳] [Fintype 𝒜] [MeasurableSpace 𝒜]
    [MeasurableSingletonClass 𝒜] [MeasurableSpace 𝒴]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {X_test : Ω → 𝒳} (hX : Measurable X_test)
    {Y_test : Ω → 𝒜 → 𝒴} (hY : ∀ a, Measurable fun ω ↦ Y_test ω a)
    {T_test : Ω → 𝒜} (hT : Measurable T_test)
    (hindep : IndepFun (fun ω ↦ (X_test ω, Y_test ω)) T_test P)
    (hT_pos : ∀ t : 𝒜, P {ω | T_test ω = t} ≠ 0)
    {aHat : 𝒳 → 𝒜} (haHat : Measurable aHat)
    {C_hat : 𝒳 → Set 𝒴}
    (hC_meas : MeasurableSet {xy : 𝒳 × 𝒴 | xy.2 ∈ C_hat xy.1}) :
    P.real {ω | Y_test ω (aHat (X_test ω)) ∈ C_hat (X_test ω)} =
      ∑ t : 𝒜, (P[|{ω | T_test ω = t}]).real
        {ω | aHat (X_test ω) = t ∧ Y_test ω (T_test ω) ∈ C_hat (X_test ω)} := by
  let E_arm : 𝒜 → Set Ω := fun t ↦ {ω | aHat (X_test ω) = t ∧ Y_test ω t ∈ C_hat (X_test ω)}
  have hY_pi : Measurable Y_test := measurable_pi_iff.mpr hY
  have hB_meas : ∀ t : 𝒜,
      MeasurableSet {xy : 𝒳 × (𝒜 → 𝒴) | aHat xy.1 = t ∧ xy.2 t ∈ C_hat xy.1} := fun t ↦
    ((haHat.comp measurable_fst) (measurableSet_singleton t)).inter
      (hC_meas.preimage (measurable_fst.prodMk ((measurable_pi_apply t).comp measurable_snd)))
  have hE_meas : ∀ t : 𝒜, MeasurableSet (E_arm t) := fun t ↦
    (hB_meas t).preimage (hX.prodMk hY_pi)
  have hdisj : Pairwise fun t₁ t₂ : 𝒜 ↦ Disjoint (E_arm t₁) (E_arm t₂) := fun t₁ t₂ hne ↦ by
    dsimp only
    rw [Set.disjoint_left]
    intro ω h₁ h₂
    exact hne (h₁.1.symm.trans h₂.1)
  have hunion : {ω | Y_test ω (aHat (X_test ω)) ∈ C_hat (X_test ω)} =
      ⋃ t ∈ (Finset.univ : Finset 𝒜), E_arm t := by
    ext ω
    simp [E_arm]
  have hsum_ennreal : P {ω | Y_test ω (aHat (X_test ω)) ∈ C_hat (X_test ω)} =
      ∑ t : 𝒜, (P[|{ω | T_test ω = t}])
        {ω | aHat (X_test ω) = t ∧ Y_test ω (T_test ω) ∈ C_hat (X_test ω)} := by
    rw [hunion, measure_biUnion_finset (fun t₁ _ a₂ _ hne ↦ hdisj hne) (fun t _ ↦ hE_meas t)]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    have hT_meas : MeasurableSet {ω | T_test ω = t} := hT (measurableSet_singleton t)
    have hT_top : P {ω | T_test ω = t} ≠ ⊤ := measure_ne_top _ _
    have hinter_obs : ({ω | T_test ω = t} ∩
        {ω | aHat (X_test ω) = t ∧ Y_test ω (T_test ω) ∈ C_hat (X_test ω)}) =
        {ω | T_test ω = t} ∩ E_arm t := by
      ext ω
      simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, E_arm]
      exact ⟨fun ⟨ht, ha, hy⟩ ↦ ⟨ht, ha, ht ▸ hy⟩, fun ⟨ht, ha, hy⟩ ↦ ⟨ht, ha, ht.symm ▸ hy⟩⟩
    have hindep_t : P ({ω | T_test ω = t} ∩ E_arm t) =
        P {ω | T_test ω = t} * P (E_arm t) := by
      rw [Set.inter_comm]
      change P ((fun ω ↦ (X_test ω, Y_test ω)) ⁻¹'
        {xy | aHat xy.1 = t ∧ xy.2 t ∈ C_hat xy.1} ∩ T_test ⁻¹' {t}) =
        P {ω | T_test ω = t} * P (E_arm t)
      rw [hindep.measure_inter_preimage_eq_mul _ _ (hB_meas t) (measurableSet_singleton t),
        mul_comm]
      rfl
    rw [cond_apply hT_meas, hinter_obs, hindep_t, ← mul_assoc,
      ENNReal.inv_mul_cancel (hT_pos t) hT_top, one_mul]
  rw [measureReal_def, hsum_ennreal, ENNReal.toReal_sum fun t _ ↦ measure_ne_top _ _]
  rfl

/-- Binary-arm (`Fin 2`, control `0` and treated `1`) specialization of
`randomized_trial_coverage_identification` matching `06_appendix.tex:1239-1245` term-for-term. -/
theorem randomized_trial_binary_coverage_identification {Ω 𝒳 𝒴 : Type*}
    [MeasurableSpace Ω] [MeasurableSpace 𝒳] [MeasurableSpace 𝒴]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {X_test : Ω → 𝒳} (hX : Measurable X_test)
    {Y_test : Ω → Fin 2 → 𝒴} (hY : ∀ a, Measurable fun ω ↦ Y_test ω a)
    {T_test : Ω → Fin 2} (hT : Measurable T_test)
    (hindep : IndepFun (fun ω ↦ (X_test ω, Y_test ω)) T_test P)
    (hT_pos : ∀ t : Fin 2, P {ω | T_test ω = t} ≠ 0)
    {aHat : 𝒳 → Fin 2} (haHat : Measurable aHat)
    {C_hat : 𝒳 → Set 𝒴}
    (hC_meas : MeasurableSet {xy : 𝒳 × 𝒴 | xy.2 ∈ C_hat xy.1}) :
    P.real {ω | Y_test ω (aHat (X_test ω)) ∈ C_hat (X_test ω)} =
      (P[|{ω | T_test ω = 1}]).real
        {ω | aHat (X_test ω) = 1 ∧ Y_test ω (T_test ω) ∈ C_hat (X_test ω)} +
      (P[|{ω | T_test ω = 0}]).real
        {ω | aHat (X_test ω) = 0 ∧ Y_test ω (T_test ω) ∈ C_hat (X_test ω)} := by
  rw [randomized_trial_coverage_identification hX hY hT hindep hT_pos haHat hC_meas,
    Fin.sum_univ_two, add_comm]

end PluginAndRandomizedEvaluation
attribute [nolint defsWithUnderscore] loggedObsLaw CalibOrTestSpace calibAndTestFamily
attribute [nolint defsWithUnderscore] pluginAction pluginTheta
end Papers.arxiv_2607_02206
