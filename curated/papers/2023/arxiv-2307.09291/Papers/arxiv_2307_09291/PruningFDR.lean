module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ying Jin, Emmanuel J. Candès, "Model-free
   selective inference under covariate shift via weighted conformal p-values", arXiv:2307.09291
   (v1), https://arxiv.org/abs/2307.09291. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2307_09291.Pruning

/-!
# Second-Step WCS Pruning FDR Reduction Lemmas

This module proves the second-step pruning false discovery rate (`FDR`) reduction lemmas for
deterministic (`wcsDtmSet`), homogeneous (`wcsHomoSet`), and heterogeneous (`wcsHeteSet`)
Weighted Conformalized Selection (`WCS`), reducing the expected false discovery proportion
(`wcsEmpiricalFDP`) to the first-step leave-one-out sum
`∑ j, ∫ ω, (if p j ω ≤ wcsThreshold q (k_loo · ω) j ∧ H0 j ω then (k_loo j ω : ℝ)⁻¹ else 0) ∂μ`
both for random null events `H0` and for fixed null subsets `I₀`.

## Main declarations

- `Papers.arxiv_2307_09291.wcsEmpiricalFDP`,
  `Papers.arxiv_2307_09291.wcsEmpiricalFDP_wcsDtmSet_le`,
  `Papers.arxiv_2307_09291.integral_wcsEmpiricalFDP_wcsDtmSet_le`,
  `Papers.arxiv_2307_09291.integral_wcsEmpiricalFDP_wcsHomoSet_le`,
  `Papers.arxiv_2307_09291.integral_wcsEmpiricalFDP_wcsHeteSet_le`,
  `Papers.arxiv_2307_09291.integral_wcsDtmSet_fdp_le`,
  `Papers.arxiv_2307_09291.integral_wcsHomoSet_fdp_le`,
  `Papers.arxiv_2307_09291.integral_wcsHeteSet_fdp_le`,
  `Papers.arxiv_2307_09291.wcsPruningWitness_fin2`.

## Source correspondence

- Appendix C.1--C.2, Lemma C.1:
  `wcsEmpiricalFDP_wcsDtmSet_le`, `integral_wcsEmpiricalFDP_wcsDtmSet_le`,
  `integral_wcsEmpiricalFDP_wcsHomoSet_le`, `integral_wcsEmpiricalFDP_wcsHeteSet_le`.
- Appendix C.4, Lemma C.5:
  `integral_wcsEmpiricalFDP_wcsDtmSet_le`, `integral_wcsEmpiricalFDP_wcsHomoSet_le`,
  `integral_wcsEmpiricalFDP_wcsHeteSet_le`.
- Appendix C.5--C.6, Lemma C.6:
  `integral_wcsDtmSet_fdp_le`, `integral_wcsHomoSet_fdp_le`, `integral_wcsHeteSet_fdp_le`.

## Formalization Notes

None.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Statistics
open scoped Finset

namespace Papers.arxiv_2307_09291

section PruningFDRReduction

variable {ι Ω : Type*}

/-- Empirical false discovery proportion `#(R.filter H0) / max #R 1`. -/
noncomputable def wcsEmpiricalFDP (R : Finset ι) (H0 : ι → Prop) : ℝ := by
  classical
  exact (#(R.filter H0) : ℝ) / max (#R : ℝ) 1

/-- Definitional equality for `wcsEmpiricalFDP`. -/
theorem wcsEmpiricalFDP_def (R : Finset ι) (H0 : ι → Prop) :
    wcsEmpiricalFDP R H0 =
      (#(@Finset.filter ι H0 (Classical.decPred _) R) : ℝ) / max (#R : ℝ) 1 :=
  rfl

/-- `wcsEmpiricalFDP` is nonnegative. -/
theorem wcsEmpiricalFDP_nonneg (R : Finset ι) (H0 : ι → Prop) :
    0 ≤ wcsEmpiricalFDP R H0 := by
  rw [wcsEmpiricalFDP_def]; positivity

/-- `wcsEmpiricalFDP` is bounded above by `1`. -/
theorem wcsEmpiricalFDP_le_one (R : Finset ι) (H0 : ι → Prop) :
    wcsEmpiricalFDP R H0 ≤ 1 := by
  classical
  rw [wcsEmpiricalFDP_def]
  refine div_le_one_of_le₀ ?_ (by positivity)
  exact (Nat.cast_le.mpr (Finset.card_filter_le R H0)).trans (le_max_left _ _)

/-- For a deterministic null finset `I₀ : Finset ι`, `wcsEmpiricalFDP R (· ∈ I₀)` equals
`#(R ∩ I₀) / max #R 1`. -/
theorem wcsEmpiricalFDP_mem_eq [DecidableEq ι] (R I₀ : Finset ι) :
    wcsEmpiricalFDP R (· ∈ I₀) = (#(R ∩ I₀) : ℝ) / max (#R : ℝ) 1 := by
  classical
  rw [wcsEmpiricalFDP_def]
  have hfilt : @Finset.filter ι (· ∈ I₀) (Classical.decPred _) R = R ∩ I₀ := by ext j; simp
  rw [hfilt]

/-- Coordinate sum decomposition of `wcsEmpiricalFDP`. -/
theorem wcsEmpiricalFDP_eq_sum [Fintype ι] [DecidableEq ι]
    (R : Finset ι) (H0 : ι → Prop) [DecidablePred H0] :
    wcsEmpiricalFDP R H0 =
      ∑ j : ι, if j ∈ R ∧ H0 j then (max (#R : ℝ) 1)⁻¹ else 0 := by
  rw [wcsEmpiricalFDP_def, div_eq_mul_inv]
  have hfilt : @Finset.filter ι H0 (Classical.decPred _) R =
      Finset.univ.filter fun j ↦ j ∈ R ∧ H0 j := by ext j; simp
  rw [hfilt, Finset.card_filter, Nat.cast_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  split_ifs <;> simp

private theorem integral_ite_const [MeasurableSpace Ω] {μ : Measure Ω}
    {P : Ω → Prop} [DecidablePred P] (hP : MeasurableSet {ω | P ω}) (c : ℝ) :
    ∫ ω, (if P ω then c else 0) ∂μ = μ.real {ω | P ω} * c := by
  have h_ind : (fun ω ↦ if P ω then c else 0) = {ω | P ω}.indicator (fun _ ↦ c) := by
    ext ω; simp [Set.indicator]
  rw [h_ind, integral_indicator hP, setIntegral_const, smul_eq_mul]

private theorem integrable_ite_const [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {P : Ω → Prop} [DecidablePred P] (hP : MeasurableSet {ω | P ω}) (c : ℝ) :
    Integrable (fun ω ↦ if P ω then c else 0) μ := by
  have h_ind : (fun ω ↦ if P ω then c else 0) = {ω | P ω}.indicator (fun _ ↦ c) := by
    ext ω; simp [Set.indicator]
  rw [h_ind]; exact (integrable_const c).indicator hP

private theorem measureReal_le_of_superUniform [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {f : Ω → ℝ}
    (hf : ∀ u ∈ Set.Icc (0 : ℝ) 1, μ.real {ω | f ω ≤ u} ≤ u) {v : ℝ} (hv : 0 ≤ v) :
    μ.real {ω | f ω ≤ v} ≤ v := by
  by_cases hv1 : v ≤ 1
  · exact hf v ⟨hv, hv1⟩
  · have h1 : μ.real {ω | f ω ≤ v} ≤ 1 := by simp
    linarith

private theorem measurable_of_finset [Finite ι] {β : Type*} [MeasurableSpace β]
    (f : Finset ι → β) : Measurable f :=
  fun s _ ↦ (Set.toFinite (f ⁻¹' s)).measurableSet

private theorem measurableSet_mem_finset [MeasurableSpace Ω] [Finite ι]
    {R : Ω → Finset ι} (hR : Measurable R) (j : ι) :
    MeasurableSet {ω | j ∈ R ω} :=
  (Set.toFinite {S : Finset ι | j ∈ S}).measurableSet.preimage hR

private theorem measurable_wcsEffectiveScore [MeasurableSpace Ω] [Fintype ι]
    (q : ℝ) {p : ι → Ω → ℝ} (hp : ∀ j, Measurable (p j))
    {k_loo : ι → Ω → ℕ} (hk : ∀ j, Measurable (k_loo j))
    {ξ : ι → Ω → ℝ} (hξ : ∀ j, Measurable (ξ j)) (j : ι) :
    Measurable fun ω ↦ wcsEffectiveScore q (p · ω) (k_loo · ω) (ξ · ω) j := by
  classical
  have hkj_real : Measurable fun ω ↦ (k_loo j ω : ℝ) :=
    (Measurable.of_discrete (f := fun n : ℕ ↦ (n : ℝ))).comp (hk j)
  have hthresh : Measurable fun ω ↦ wcsThreshold q (k_loo · ω) j :=
    (measurable_const.mul hkj_real).div_const _
  have h_eq : (fun ω ↦ wcsEffectiveScore q (p · ω) (k_loo · ω) (ξ · ω) j) =
      fun ω ↦ if p j ω ≤ wcsThreshold q (k_loo · ω) j then ξ j ω * (k_loo j ω : ℝ)
        else (Fintype.card ι : ℝ) + 1 :=
    funext fun ω ↦ wcsEffectiveScore_def q (p · ω) (k_loo · ω) (ξ · ω) j
  rw [h_eq]
  exact Measurable.ite (measurableSet_le (hp j) hthresh) ((hξ j).mul hkj_real) measurable_const

private theorem integrable_coord_empiricalFDP [MeasurableSpace Ω] [Finite ι]
    {μ : Measure Ω} [IsFiniteMeasure μ] {R : Ω → Finset ι} (hR : Measurable R)
    {H0 : ι → Ω → Prop} [∀ j, DecidablePred (H0 j)]
    (hH0 : ∀ j, MeasurableSet {ω | H0 j ω}) (j : ι) :
    let := Classical.decEq ι
    Integrable (fun ω ↦ if j ∈ R ω ∧ H0 j ω then (max (#(R ω) : ℝ) 1)⁻¹ else 0) μ := by
  let := Classical.decEq ι
  have hcard : Measurable fun ω ↦ (max (#(R ω) : ℝ) 1)⁻¹ :=
    (measurable_of_finset fun S : Finset ι ↦ (max (#S : ℝ) 1)⁻¹).comp hR
  have hm : Measurable fun ω ↦ if j ∈ R ω ∧ H0 j ω then (max (#(R ω) : ℝ) 1)⁻¹ else 0 :=
    Measurable.ite (p := fun ω ↦ j ∈ R ω ∧ H0 j ω)
      ((measurableSet_mem_finset hR j).inter (hH0 j)) hcard measurable_const
  refine Integrable.of_bound hm.aestronglyMeasurable 1 (ae_of_all μ fun ω ↦ ?_)
  split_ifs
  · rw [Real.norm_of_nonneg (by positivity)]; exact inv_le_one_of_one_le₀ (le_max_right _ _)
  · simp

private theorem integrable_wcsEmpiricalFDP_comp [MeasurableSpace Ω] [Finite ι]
    {μ : Measure Ω} [IsFiniteMeasure μ]
    {R : Ω → Finset ι} (hR : Measurable R)
    {H0 : ι → Ω → Prop} (hH0 : ∀ j, MeasurableSet {ω | H0 j ω}) :
    Integrable (fun ω ↦ wcsEmpiricalFDP (R ω) (H0 · ω)) μ := by
  classical
  have := Fintype.ofFinite ι
  have h_eq : (fun ω ↦ wcsEmpiricalFDP (R ω) (H0 · ω)) =
      fun ω ↦ ∑ j : ι, if j ∈ R ω ∧ H0 j ω then (max (#(R ω) : ℝ) 1)⁻¹ else 0 :=
    funext fun ω ↦ wcsEmpiricalFDP_eq_sum (R ω) (H0 · ω)
  rw [h_eq]
  exact MeasureTheory.integrable_finsetSum _ fun j _ ↦ integrable_coord_empiricalFDP hR hH0 j

private theorem integral_wcsEmpiricalFDP_eq_sum [MeasurableSpace Ω] [Fintype ι]
    {μ : Measure Ω} [IsFiniteMeasure μ] {R : Ω → Finset ι} (hR : Measurable R)
    {H0 : ι → Ω → Prop} [∀ j, DecidablePred (H0 j)]
    (hH0 : ∀ j, MeasurableSet {ω | H0 j ω}) :
    let := Classical.decEq ι
    ∫ ω, wcsEmpiricalFDP (R ω) (H0 · ω) ∂μ =
      ∑ j : ι, ∫ ω, (if j ∈ R ω ∧ H0 j ω then (max (#(R ω) : ℝ) 1)⁻¹ else 0) ∂μ := by
  let := Classical.decEq ι
  have h_eq : (fun ω ↦ wcsEmpiricalFDP (R ω) (H0 · ω)) =
      fun ω ↦ ∑ j : ι, if j ∈ R ω ∧ H0 j ω then (max (#(R ω) : ℝ) 1)⁻¹ else 0 :=
    funext fun ω ↦ wcsEmpiricalFDP_eq_sum (R ω) (H0 · ω)
  rw [h_eq]
  exact MeasureTheory.integral_finsetSum _ fun j _ ↦ integrable_coord_empiricalFDP hR hH0 j

private theorem integrable_firstStepBound_term [MeasurableSpace Ω] [Fintype ι]
    {μ : Measure Ω} [IsFiniteMeasure μ]
    (q : ℝ) {p : ι → Ω → ℝ} (hp : ∀ j, Measurable (p j))
    {k_loo : ι → Ω → ℕ} (hk : ∀ j, Measurable (k_loo j))
    {H0 : ι → Ω → Prop} [∀ j, DecidablePred (H0 j)]
    (hH0 : ∀ j, MeasurableSet {ω | H0 j ω}) (j : ι) :
    Integrable (fun ω ↦
      if p j ω ≤ wcsThreshold q (k_loo · ω) j ∧ H0 j ω then (k_loo j ω : ℝ)⁻¹ else 0) μ := by
  have hkj_real : Measurable fun ω ↦ (k_loo j ω : ℝ) :=
    (Measurable.of_discrete (f := fun n : ℕ ↦ (n : ℝ))).comp (hk j)
  have hthresh : Measurable fun ω ↦ wcsThreshold q (k_loo · ω) j :=
    (measurable_const.mul hkj_real).div_const _
  have hm : Measurable fun ω ↦
      if p j ω ≤ wcsThreshold q (k_loo · ω) j ∧ H0 j ω then (k_loo j ω : ℝ)⁻¹ else 0 :=
    Measurable.ite ((measurableSet_le (hp j) hthresh).inter (hH0 j)) hkj_real.inv measurable_const
  refine Integrable.of_bound hm.aestronglyMeasurable 1 (ae_of_all μ fun ω ↦ ?_)
  split_ifs
  · rw [Real.norm_of_nonneg (by positivity)]
    by_cases h0 : k_loo j ω = 0
    · simp [h0]
    · exact inv_le_one_of_one_le₀ (by exact_mod_cast Nat.pos_of_ne_zero h0)
  · simp

/-- Pointwise deterministic pruning FDP bound (Case 3 of Lemma C.1, C.5, C.6):
`wcsEmpiricalFDP (wcsDtmSet q p k_loo) H0 ≤
  ∑ j, if p j ≤ wcsThreshold q k_loo j ∧ H0 j then (k_loo j : ℝ)⁻¹ else 0`. -/
theorem wcsEmpiricalFDP_wcsDtmSet_le [Fintype ι]
    (q : ℝ) (p : ι → ℝ) {k_loo : ι → ℕ} (hk_loo : ∀ j, 1 ≤ k_loo j)
    (H0 : ι → Prop) [DecidablePred H0] :
    wcsEmpiricalFDP (wcsDtmSet q p k_loo) H0 ≤
      ∑ j : ι, if p j ≤ wcsThreshold q k_loo j ∧ H0 j then (k_loo j : ℝ)⁻¹ else 0 := by
  classical
  rw [wcsEmpiricalFDP_eq_sum]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  by_cases hj : j ∈ wcsDtmSet q p k_loo ∧ H0 j
  · have hmem := (mem_wcsDtmSet_iff q p k_loo j).mp hj.1
    have hcard : (#(wcsDtmSet q p k_loo) : ℝ) = (wcsDtmCount q p k_loo : ℝ) := by
      exact_mod_cast card_wcsDtmSet q p k_loo
    have hmax : max (#(wcsDtmSet q p k_loo) : ℝ) 1 = (wcsDtmCount q p k_loo : ℝ) := by
      rw [hcard, max_eq_left (by exact_mod_cast hmem.1)]
    simp only [hj.1, hj.2, and_self, ↓reduceIte, hmem.2.1, hmax]
    exact inv_anti₀ (Nat.cast_pos.mpr (hk_loo j)) hmem.2.2
  · simp only [hj, ↓reduceIte]; split_ifs <;> positivity

/-- Deterministic WCS pruning FDR reduction (Case 3 of Lemma C.1 and Lemma C.5). -/
theorem integral_wcsEmpiricalFDP_wcsDtmSet_le [MeasurableSpace Ω] [Fintype ι]
    {μ : Measure Ω} [IsFiniteMeasure μ]
    (q : ℝ) {p : ι → Ω → ℝ} (hp : ∀ j, Measurable (p j))
    {k_loo : ι → Ω → ℕ} (hk_meas : ∀ j, Measurable (k_loo j))
    (hk_pos : ∀ j ω, 1 ≤ k_loo j ω)
    {H0 : ι → Ω → Prop} [∀ j, DecidablePred (H0 j)]
    (hH0 : ∀ j, MeasurableSet {ω | H0 j ω}) :
    ∫ ω, wcsEmpiricalFDP (wcsDtmSet q (p · ω) (k_loo · ω)) (H0 · ω) ∂μ ≤
      ∑ j : ι, ∫ ω,
        (if p j ω ≤ wcsThreshold q (k_loo · ω) j ∧ H0 j ω
          then (k_loo j ω : ℝ)⁻¹ else 0) ∂μ := by
  have hR_meas : Measurable fun ω ↦ wcsDtmSet q (p · ω) (k_loo · ω) :=
    measurable_stepUpSet idThreshold fun j ↦
      measurable_wcsEffectiveScore q hp hk_meas (fun _ ↦ measurable_const) j
  rw [← MeasureTheory.integral_finsetSum _ fun j _ ↦
    integrable_firstStepBound_term q hp hk_meas hH0 j]
  exact integral_mono (integrable_wcsEmpiricalFDP_comp hR_meas hH0)
    (MeasureTheory.integrable_finsetSum _ fun j _ ↦
      integrable_firstStepBound_term q hp hk_meas hH0 j)
    fun ω ↦ wcsEmpiricalFDP_wcsDtmSet_le q (p · ω) (fun j ↦ hk_pos j ω) (H0 · ω)

/-- Deterministic WCS pruning FDR reduction for a fixed null subset `I₀ : Finset ι` (Case 3 of
Lemma C.6). -/
theorem integral_wcsDtmSet_fdp_le [MeasurableSpace Ω] [Fintype ι] [DecidableEq ι]
    {μ : Measure Ω} [IsFiniteMeasure μ]
    (I₀ : Finset ι) (q : ℝ) {p : ι → Ω → ℝ} (hp : ∀ j, Measurable (p j))
    {k_loo : ι → Ω → ℕ} (hk_meas : ∀ j, Measurable (k_loo j))
    (hk_pos : ∀ j ω, 1 ≤ k_loo j ω) :
    ∫ ω, (#(wcsDtmSet q (p · ω) (k_loo · ω) ∩ I₀) : ℝ) /
        max (#(wcsDtmSet q (p · ω) (k_loo · ω)) : ℝ) 1 ∂μ ≤
      ∑ j ∈ I₀, ∫ ω,
        (if p j ω ≤ wcsThreshold q (k_loo · ω) j then (k_loo j ω : ℝ)⁻¹ else 0) ∂μ := by
  simp_rw [← wcsEmpiricalFDP_mem_eq]
  have hle := integral_wcsEmpiricalFDP_wcsDtmSet_le (μ := μ) q hp hk_meas hk_pos
    (H0 := fun j _ ↦ j ∈ I₀) (fun j ↦ MeasurableSet.const (j ∈ I₀))
  refine hle.trans_eq ?_
  rw [← Finset.sum_subset (Finset.subset_univ I₀)]
  · exact Finset.sum_congr rfl fun j hj ↦ by simp [hj]
  · intro j _ hj; simp [hj]

/-! #### Unified conditional randomization lemma for heterogeneous and homogeneous pruning -/

private theorem integral_coord_pruning_le_of_auxCount [MeasurableSpace Ω]
    [Fintype ι] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (q : ℝ) {p : ι → Ω → ℝ} (hp : ∀ j, Measurable (p j))
    {k_loo : ι → Ω → ℕ} (hk_meas : ∀ j, Measurable (k_loo j))
    (hk_pos : ∀ j ω, 1 ≤ k_loo j ω) (hk_le : ∀ j ω, k_loo j ω ≤ Fintype.card ι)
    {H0 : ι → Ω → Prop} [∀ j, DecidablePred (H0 j)] (hH0 : ∀ j, MeasurableSet {ω | H0 j ω})
    {R : Ω → Finset ι} (hR : Measurable R) (j : ι)
    {U : Ω → ℝ} (hU_meas : Measurable U)
    (hU_unif : ∀ u ∈ Set.Icc (0 : ℝ) 1, μ.real {ω | U ω ≤ u} ≤ u)
    {K : Ω → ℕ} (hK_meas : Measurable K)
    (hK_mem : ∀ ω, K ω ∈ Finset.Icc 1 (Fintype.card ι))
    (h_indep : ∀ k r : ℕ,
      μ.real ({ω | U ω ≤ (k : ℝ) / (r : ℝ)} ∩
          {ω | p j ω ≤ wcsThreshold q (k_loo · ω) j ∧ H0 j ω ∧ k_loo j ω = r ∧ K ω = k}) =
        μ.real {ω | U ω ≤ (k : ℝ) / (r : ℝ)} *
          μ.real {ω | p j ω ≤ wcsThreshold q (k_loo · ω) j ∧ H0 j ω ∧ k_loo j ω = r ∧ K ω = k})
    (h_bound : ∀ ω, j ∈ R ω → H0 j ω →
      p j ω ≤ wcsThreshold q (k_loo · ω) j ∧
        U ω ≤ (K ω : ℝ) / (k_loo j ω : ℝ) ∧
        (max (#(R ω) : ℝ) 1)⁻¹ ≤ (K ω : ℝ)⁻¹) :
    let := Classical.decEq ι
    ∫ ω, (if j ∈ R ω ∧ H0 j ω then (max (#(R ω) : ℝ) 1)⁻¹ else 0) ∂μ ≤
      ∫ ω, (if p j ω ≤ wcsThreshold q (k_loo · ω) j ∧ H0 j ω
        then (k_loo j ω : ℝ)⁻¹ else 0) ∂μ := by
  classical
  have hkj_real : Measurable fun ω ↦ (k_loo j ω : ℝ) :=
    (Measurable.of_discrete (f := fun n : ℕ ↦ (n : ℝ))).comp (hk_meas j)
  have hthresh : Measurable fun ω ↦ wcsThreshold q (k_loo · ω) j :=
    (measurable_const.mul hkj_real).div_const _
  have hPj_meas : MeasurableSet {ω | p j ω ≤ wcsThreshold q (k_loo · ω) j} :=
    measurableSet_le (hp j) hthresh
  have hr_eq (r : ℕ) : MeasurableSet {ω | k_loo j ω = r} :=
    measurableSet_eq_fun (hk_meas j) measurable_const
  have hk_eq (k : ℕ) : MeasurableSet {ω | K ω = k} :=
    measurableSet_eq_fun hK_meas measurable_const
  have hB_meas (r k : ℕ) :
      MeasurableSet {ω | p j ω ≤ wcsThreshold q (k_loo · ω) j ∧ H0 j ω ∧
        k_loo j ω = r ∧ K ω = k} :=
    hPj_meas.inter ((hH0 j).inter ((hr_eq r).inter (hk_eq k)))
  have hAB_meas (r k : ℕ) :
      MeasurableSet ({ω | U ω ≤ (k : ℝ) / (r : ℝ)} ∩
        {ω | p j ω ≤ wcsThreshold q (k_loo · ω) j ∧ H0 j ω ∧ k_loo j ω = r ∧ K ω = k}) :=
    (measurableSet_le hU_meas measurable_const).inter (hB_meas r k)
  have hEr_meas (r : ℕ) :
      MeasurableSet {ω | p j ω ≤ wcsThreshold q (k_loo · ω) j ∧ H0 j ω ∧ k_loo j ω = r} :=
    hPj_meas.inter ((hH0 j).inter (hr_eq r))
  let F (r k : ℕ) (ω : Ω) : ℝ :=
    if ω ∈ {ω' | U ω' ≤ (k : ℝ) / (r : ℝ)} ∩
      {ω' | p j ω' ≤ wcsThreshold q (k_loo · ω') j ∧ H0 j ω' ∧ k_loo j ω' = r ∧ K ω' = k}
    then (k : ℝ)⁻¹ else 0
  have h_pw (ω : Ω) :
      (if j ∈ R ω ∧ H0 j ω then (max (#(R ω) : ℝ) 1)⁻¹ else 0) ≤
        ∑ r ∈ Finset.Icc 1 (Fintype.card ι), ∑ k ∈ Finset.Icc 1 (Fintype.card ι), F r k ω := by
    have hnonneg : 0 ≤ ∑ r ∈ Finset.Icc 1 (Fintype.card ι),
        ∑ k ∈ Finset.Icc 1 (Fintype.card ι), F r k ω :=
      Finset.sum_nonneg fun r _ ↦ Finset.sum_nonneg fun k _ ↦ by dsimp [F]; split_ifs <;> positivity
    by_cases hj : j ∈ R ω ∧ H0 j ω
    · obtain ⟨hpj, hUj, hinv⟩ := h_bound ω hj.1 hj.2
      simp only [hj, and_self, ↓reduceIte]
      have hr_mem : k_loo j ω ∈ Finset.Icc 1 (Fintype.card ι) :=
        Finset.mem_Icc.mpr ⟨hk_pos j ω, hk_le j ω⟩
      rw [Finset.sum_eq_single (k_loo j ω)]
      · rw [Finset.sum_eq_single (K ω)]
        · have hmem : ω ∈ {ω' | U ω' ≤ (K ω : ℝ) / (k_loo j ω : ℝ)} ∩
              {ω' | p j ω' ≤ wcsThreshold q (k_loo · ω') j ∧ H0 j ω' ∧
                k_loo j ω' = k_loo j ω ∧ K ω' = K ω} := ⟨hUj, hpj, hj.2, rfl, rfl⟩
          dsimp [F]; simp only [hmem, ↓reduceIte]; exact hinv
        · intro k _ hk_ne; simp [F, Set.mem_inter_iff, hk_ne.symm]
        · intro hnot; exact absurd (hK_mem ω) hnot
      · intro r _ hr_ne
        exact Finset.sum_eq_zero fun k _ ↦ by simp [F, Set.mem_inter_iff, hr_ne.symm]
      · intro hnot; exact absurd hr_mem hnot
    · simp only [hj, ↓reduceIte]; exact hnonneg
  have hint_r (r : ℕ) (_ : r ∈ Finset.Icc 1 (Fintype.card ι)) :
      Integrable (fun ω ↦ ∑ k ∈ Finset.Icc 1 (Fintype.card ι), F r k ω) μ :=
    MeasureTheory.integrable_finsetSum _ fun k _ ↦ integrable_ite_const (hAB_meas r k) (k : ℝ)⁻¹
  refine (integral_mono (integrable_coord_empiricalFDP hR hH0 j)
    (MeasureTheory.integrable_finsetSum _ hint_r) h_pw).trans ?_
  rw [MeasureTheory.integral_finsetSum _ hint_r]
  have h_sum_r (r : ℕ) (hr : r ∈ Finset.Icc 1 (Fintype.card ι)) :
      ∫ ω, (∑ k ∈ Finset.Icc 1 (Fintype.card ι), F r k ω) ∂μ ≤
        ∫ ω, (if p j ω ≤ wcsThreshold q (k_loo · ω) j ∧ H0 j ω ∧ k_loo j ω = r
          then (r : ℝ)⁻¹ else 0) ∂μ := by
    have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr (Finset.mem_Icc.mp hr).1
    have hsum_int : ∫ ω, (∑ k ∈ Finset.Icc 1 (Fintype.card ι), F r k ω) ∂μ =
        ∑ k ∈ Finset.Icc 1 (Fintype.card ι), ∫ ω, F r k ω ∂μ :=
      MeasureTheory.integral_finsetSum _ fun k _ ↦ integrable_ite_const (hAB_meas r k) (k : ℝ)⁻¹
    rw [hsum_int, integral_ite_const (hEr_meas r) (r : ℝ)⁻¹]
    have h_step :
        ∑ k ∈ Finset.Icc 1 (Fintype.card ι), ∫ ω, F r k ω ∂μ ≤
          ∑ k ∈ Finset.Icc 1 (Fintype.card ι),
            μ.real {ω | p j ω ≤ wcsThreshold q (k_loo · ω) j ∧ H0 j ω ∧
              k_loo j ω = r ∧ K ω = k} * (r : ℝ)⁻¹ := by
      refine Finset.sum_le_sum fun k hk ↦ ?_
      have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (Finset.mem_Icc.mp hk).1
      have hInt : ∫ ω, F r k ω ∂μ =
          μ.real ({ω | U ω ≤ (k : ℝ) / (r : ℝ)} ∩
            {ω | p j ω ≤ wcsThreshold q (k_loo · ω) j ∧ H0 j ω ∧
              k_loo j ω = r ∧ K ω = k}) * (k : ℝ)⁻¹ :=
        integral_ite_const (hAB_meas r k) (k : ℝ)⁻¹
      rw [hInt, h_indep k r]
      have hU_le : μ.real {ω | U ω ≤ (k : ℝ) / (r : ℝ)} ≤ (k : ℝ) / (r : ℝ) :=
        measureReal_le_of_superUniform hU_unif (by positivity)
      have hmul : μ.real {ω | U ω ≤ (k : ℝ) / (r : ℝ)} * (k : ℝ)⁻¹ ≤ (r : ℝ)⁻¹ :=
        (mul_le_mul_of_nonneg_right hU_le (by positivity)).trans_eq (by field_simp [hk_pos.ne'])
      calc μ.real {ω | U ω ≤ (k : ℝ) / (r : ℝ)} *
          μ.real {ω | p j ω ≤ wcsThreshold q (k_loo · ω) j ∧ H0 j ω ∧
            k_loo j ω = r ∧ K ω = k} * (k : ℝ)⁻¹
        = μ.real {ω | p j ω ≤ wcsThreshold q (k_loo · ω) j ∧ H0 j ω ∧
            k_loo j ω = r ∧ K ω = k} *
            (μ.real {ω | U ω ≤ (k : ℝ) / (r : ℝ)} * (k : ℝ)⁻¹) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hmul measureReal_nonneg
    refine h_step.trans_eq ?_
    rw [← Finset.sum_mul]
    congr 1
    have hdisj : (Finset.Icc 1 (Fintype.card ι) : Set ℕ).PairwiseDisjoint fun k ↦
        {ω | p j ω ≤ wcsThreshold q (k_loo · ω) j ∧ H0 j ω ∧ k_loo j ω = r ∧ K ω = k} :=
      fun _ _ _ _ hne ↦ Set.disjoint_left.mpr fun _ hx₁ hx₂ ↦
        hne (hx₁.2.2.2.symm.trans hx₂.2.2.2)
    rw [← measureReal_biUnion_finset hdisj (fun k _ ↦ hB_meas r k)]
    congr 1; ext ω; simp only [Set.mem_iUnion, Set.mem_ofPred_eq]
    exact ⟨fun ⟨k, _, h⟩ ↦ ⟨h.1, h.2.1, h.2.2.1⟩, fun h ↦ ⟨K ω, hK_mem ω, h.1, h.2.1, h.2.2, rfl⟩⟩
  refine (Finset.sum_le_sum h_sum_r).trans_eq ?_
  rw [← MeasureTheory.integral_finsetSum _ fun r _ ↦ integrable_ite_const (hEr_meas r) (r : ℝ)⁻¹]
  refine integral_congr_ae (ae_of_all μ fun ω ↦ ?_)
  have hr_mem : k_loo j ω ∈ Finset.Icc 1 (Fintype.card ι) :=
    Finset.mem_Icc.mpr ⟨hk_pos j ω, hk_le j ω⟩
  dsimp only
  rw [Finset.sum_eq_single (k_loo j ω)]
  · simp
  · intro r _ hr_ne; simp [hr_ne.symm]
  · intro hnot; exact absurd hr_mem hnot

/-! #### Case 1: Heterogeneous WCS pruning (`wcsHeteSet`) -/

/-- Heterogeneous WCS pruning FDR reduction (Case 1 of Lemma C.1 and Lemma C.5). -/
theorem integral_wcsEmpiricalFDP_wcsHeteSet_le [MeasurableSpace Ω]
    [Fintype ι] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (q : ℝ) {p : ι → Ω → ℝ} (hp : ∀ j, Measurable (p j))
    {k_loo : ι → Ω → ℕ} (hk_meas : ∀ j, Measurable (k_loo j))
    (hk_pos : ∀ j ω, 1 ≤ k_loo j ω) (hk_le : ∀ j ω, k_loo j ω ≤ Fintype.card ι)
    {H0 : ι → Ω → Prop} [∀ j, DecidablePred (H0 j)] (hH0 : ∀ j, MeasurableSet {ω | H0 j ω})
    {ξ : ι → Ω → ℝ} (hξ_meas : ∀ j, Measurable (ξ j))
    (hξ_unif : ∀ j, ∀ u ∈ Set.Icc (0 : ℝ) 1, μ.real {ω | ξ j ω ≤ u} ≤ u)
    (hξ_indep : ∀ j, IndepFun (ξ j)
      (fun ω ↦ (fun l ↦ p l ω, fun l ↦ k_loo l ω, decide (H0 j ω),
        fun l : {l : ι // l ≠ j} ↦ ξ l.1 ω)) μ) :
    ∫ ω, wcsEmpiricalFDP (wcsHeteSet q (p · ω) (k_loo · ω) (ξ · ω)) (H0 · ω) ∂μ ≤
      ∑ j : ι, ∫ ω,
        (if p j ω ≤ wcsThreshold q (k_loo · ω) j ∧ H0 j ω
          then (k_loo j ω : ℝ)⁻¹ else 0) ∂μ := by
  classical
  have hscore_meas (l : ι) :
      Measurable fun ω ↦ wcsEffectiveScore q (p · ω) (k_loo · ω) (ξ · ω) l :=
    measurable_wcsEffectiveScore q hp hk_meas hξ_meas l
  have hR_meas : Measurable fun ω ↦ wcsHeteSet q (p · ω) (k_loo · ω) (ξ · ω) :=
    measurable_stepUpSet idThreshold hscore_meas
  rw [integral_wcsEmpiricalFDP_eq_sum hR_meas hH0]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  let K : Ω → ℕ := fun ω ↦ wcsHeteLeaveOneOutCount q (p · ω) (k_loo · ω) (ξ · ω) j
  have hK_meas : Measurable K := measurable_stepUpLeaveOneOutCount idThreshold hscore_meas j
  have hK_mem (ω : Ω) : K ω ∈ Finset.Icc 1 (Fintype.card ι) :=
    Finset.mem_Icc.mpr ⟨one_le_stepUpLeaveOneOutCount idThreshold _ j,
      stepUpLeaveOneOutCount_le_card idThreshold _ j⟩
  let DataType := (ι → ℝ) × (ι → ℕ) × Bool × ({l : ι // l ≠ j} → ℝ)
  let looRest (d : DataType) : ℕ :=
    stepUpLeaveOneOutCount idThreshold
      (wcsEffectiveScore q d.1 d.2.1 (fun m ↦ if hmj : m = j then 0 else d.2.2.2 ⟨m, hmj⟩)) j
  have hlooRest_eq (ω : Ω) :
      looRest (fun l ↦ p l ω, fun l ↦ k_loo l ω, decide (H0 j ω),
        fun l : {l : ι // l ≠ j} ↦ ξ l.1 ω) = K ω :=
    stepUpLeaveOneOutCount_congr idThreshold fun l hlj ↦
      wcsEffectiveScore_congr_xi q (p · ω) (k_loo · ω) (by simp [hlj])
  have h_indep (k r : ℕ) :
      μ.real ({ω | ξ j ω ≤ (k : ℝ) / (r : ℝ)} ∩
          {ω | p j ω ≤ wcsThreshold q (k_loo · ω) j ∧ H0 j ω ∧ k_loo j ω = r ∧ K ω = k}) =
        μ.real {ω | ξ j ω ≤ (k : ℝ) / (r : ℝ)} *
          μ.real {ω | p j ω ≤ wcsThreshold q (k_loo · ω) j ∧ H0 j ω ∧ k_loo j ω = r ∧ K ω = k} := by
    let B_set : Set DataType :=
      {d | d.1 j ≤ wcsThreshold q d.2.1 j ∧ d.2.2.1 = true ∧ d.2.1 j = r ∧ looRest d = k}
    have hB_meas : MeasurableSet B_set := by
      have hp_pi (l : ι) : Measurable fun d : DataType ↦ d.1 l :=
        (measurable_pi_apply l).comp measurable_fst
      have hk_pi (l : ι) : Measurable fun d : DataType ↦ d.2.1 l :=
        (measurable_pi_apply l).comp (measurable_fst.comp measurable_snd)
      have hkj_real : Measurable fun d : DataType ↦ (d.2.1 j : ℝ) :=
        (Measurable.of_discrete (f := fun n : ℕ ↦ (n : ℝ))).comp (hk_pi j)
      have hthresh : Measurable fun d : DataType ↦ wcsThreshold q d.2.1 j :=
        (measurable_const.mul hkj_real).div_const _
      have hbool : Measurable fun d : DataType ↦ d.2.2.1 :=
        measurable_fst.comp (measurable_snd.comp measurable_snd)
      have hξ_rest (m : ι) :
          Measurable fun d : DataType ↦ if hmj : m = j then (0 : ℝ) else d.2.2.2 ⟨m, hmj⟩ := by
        by_cases hmj : m = j
        · simp [hmj, measurable_const]
        · simp only [hmj, ↓reduceDIte]
          exact (measurable_pi_apply (⟨m, hmj⟩ : {l : ι // l ≠ j})).comp
            (measurable_snd.comp (measurable_snd.comp measurable_snd))
      have hloo_d : Measurable looRest :=
        measurable_stepUpLeaveOneOutCount idThreshold
          (fun l ↦ measurable_wcsEffectiveScore q hp_pi hk_pi hξ_rest l) j
      have h1 : MeasurableSet {d : DataType | d.1 j ≤ wcsThreshold q d.2.1 j} :=
        measurableSet_le (hp_pi j) hthresh
      have h2 : MeasurableSet {d : DataType | d.2.2.1 = true} :=
        measurableSet_eq_fun hbool measurable_const
      have h3 : MeasurableSet {d : DataType | d.2.1 j = r} :=
        measurableSet_eq_fun (hk_pi j) measurable_const
      have h4 : MeasurableSet {d : DataType | looRest d = k} :=
        measurableSet_eq_fun hloo_d measurable_const
      exact h1.inter (h2.inter (h3.inter h4))
    have hpre :
        (fun ω ↦ (fun l ↦ p l ω, fun l ↦ k_loo l ω, decide (H0 j ω),
          fun l : {l : ι // l ≠ j} ↦ ξ l.1 ω)) ⁻¹' B_set =
        {ω | p j ω ≤ wcsThreshold q (k_loo · ω) j ∧ H0 j ω ∧ k_loo j ω = r ∧ K ω = k} := by
      ext ω
      change (p j ω ≤ wcsThreshold q (fun l ↦ k_loo l ω) j ∧ decide (H0 j ω) = true ∧
        k_loo j ω = r ∧ looRest (fun l ↦ p l ω, fun l ↦ k_loo l ω, decide (H0 j ω),
          fun l : {l : ι // l ≠ j} ↦ ξ l.1 ω) = k) ↔
        p j ω ≤ wcsThreshold q (k_loo · ω) j ∧ H0 j ω ∧ k_loo j ω = r ∧ K ω = k
      rw [decide_eq_true_eq, hlooRest_eq ω]
    have hmul := (hξ_indep j).measure_inter_preimage_eq_mul
      (Set.Iic ((k : ℝ) / (r : ℝ))) B_set measurableSet_Iic hB_meas
    have hpre_U : ξ j ⁻¹' Set.Iic ((k : ℝ) / (r : ℝ)) = {ω | ξ j ω ≤ (k : ℝ) / (r : ℝ)} := rfl
    rw [hpre_U, hpre] at hmul
    simp only [Measure.real, hmul, ENNReal.toReal_mul]
  refine integral_coord_pruning_le_of_auxCount q hp hk_meas hk_pos hk_le hH0 hR_meas j
    (hξ_meas j) (hξ_unif j) hK_meas hK_mem h_indep fun ω hj_mem _ ↦ ?_
  have hcard_pos : 1 ≤ #(wcsHeteSet q (p · ω) (k_loo · ω) (ξ · ω)) :=
    Finset.card_pos.mpr ⟨j, hj_mem⟩
  have hloo := (mem_wcsHeteSet_and_card_eq_iff q (p · ω) (k_loo · ω) (ξ · ω)
    hcard_pos (Finset.card_le_univ _)).mp ⟨hj_mem, rfl⟩
  have hK_eq : #(wcsHeteSet q (p · ω) (k_loo · ω) (ξ · ω)) = K ω := hloo.2.symm
  have hmax : max (#(wcsHeteSet q (p · ω) (k_loo · ω) (ξ · ω)) : ℝ) 1 = (K ω : ℝ) := by
    rw [hK_eq, max_eq_left (by exact_mod_cast (hK_eq ▸ hcard_pos))]
  refine ⟨hloo.1.1, ?_, by rw [hmax]⟩
  rw [le_div_iff₀ (Nat.cast_pos.mpr (hk_pos j ω)), ← hK_eq]
  exact hloo.1.2

/-- Heterogeneous WCS pruning FDR reduction for a fixed null subset `I₀ : Finset ι` (Case 1 of
Lemma C.6). -/
theorem integral_wcsHeteSet_fdp_le [MeasurableSpace Ω]
    [Fintype ι] [DecidableEq ι] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (I₀ : Finset ι) (q : ℝ) {p : ι → Ω → ℝ} (hp : ∀ j, Measurable (p j))
    {k_loo : ι → Ω → ℕ} (hk_meas : ∀ j, Measurable (k_loo j))
    (hk_pos : ∀ j ω, 1 ≤ k_loo j ω) (hk_le : ∀ j ω, k_loo j ω ≤ Fintype.card ι)
    {ξ : ι → Ω → ℝ} (hξ_meas : ∀ j, Measurable (ξ j))
    (hξ_unif : ∀ j, ∀ u ∈ Set.Icc (0 : ℝ) 1, μ.real {ω | ξ j ω ≤ u} ≤ u)
    (hξ_indep : ∀ j, IndepFun (ξ j)
      (fun ω ↦ (fun l ↦ p l ω, fun l ↦ k_loo l ω,
        fun l : {l : ι // l ≠ j} ↦ ξ l.1 ω)) μ) :
    ∫ ω, (#(wcsHeteSet q (p · ω) (k_loo · ω) (ξ · ω) ∩ I₀) : ℝ) /
        max (#(wcsHeteSet q (p · ω) (k_loo · ω) (ξ · ω)) : ℝ) 1 ∂μ ≤
      ∑ j ∈ I₀, ∫ ω,
        (if p j ω ≤ wcsThreshold q (k_loo · ω) j then (k_loo j ω : ℝ)⁻¹ else 0) ∂μ := by
  simp_rw [← wcsEmpiricalFDP_mem_eq]
  have hind' (j : ι) : IndepFun (ξ j)
      (fun ω ↦ (fun l ↦ p l ω, fun l ↦ k_loo l ω, decide (j ∈ I₀),
        fun l : {l : ι // l ≠ j} ↦ ξ l.1 ω)) μ := by
    let φ : ((ι → ℝ) × (ι → ℕ) × ({l : ι // l ≠ j} → ℝ)) →
        ((ι → ℝ) × (ι → ℕ) × Bool × ({l : ι // l ≠ j} → ℝ)) :=
      fun d ↦ (d.1, d.2.1, decide (j ∈ I₀), d.2.2)
    have hφ : Measurable φ :=
      measurable_fst.prodMk ((measurable_fst.comp measurable_snd).prodMk
        (measurable_const.prodMk (measurable_snd.comp measurable_snd)))
    exact (hξ_indep j).comp measurable_id hφ
  have hle := integral_wcsEmpiricalFDP_wcsHeteSet_le q hp hk_meas hk_pos hk_le
    (H0 := fun j _ ↦ j ∈ I₀) (fun j ↦ MeasurableSet.const (j ∈ I₀)) hξ_meas hξ_unif hind'
  refine hle.trans_eq ?_
  rw [← Finset.sum_subset (Finset.subset_univ I₀)]
  · exact Finset.sum_congr rfl fun j hj ↦ by simp [hj]
  · intro j _ hj; simp [hj]

/-! #### Case 2: Homogeneous WCS pruning (`wcsHomoSet`) -/

private def foldMinFixed (l : List ℕ) (m : ℕ) (f : ℕ → ℕ) : ℕ :=
  l.foldr (fun k acc ↦ if f k ≤ k then min k acc else acc) m

private theorem foldMinFixed_le (l : List ℕ) (m : ℕ) (f : ℕ → ℕ) :
    foldMinFixed l m f ≤ m := by
  induction l with
  | nil => exact le_rfl
  | cons k l ih =>
    simp only [foldMinFixed, List.foldr_cons]; split_ifs
    · exact (min_le_right k _).trans ih
    · exact ih

private theorem one_le_foldMinFixed (l : List ℕ) {m : ℕ} (hm : 1 ≤ m)
    (hl : ∀ k ∈ l, 1 ≤ k) (f : ℕ → ℕ) :
    1 ≤ foldMinFixed l m f := by
  induction l with
  | nil => exact hm
  | cons k l ih =>
    simp only [foldMinFixed, List.foldr_cons]
    have ihl := ih fun x hx ↦ hl x (List.mem_cons_of_mem k hx)
    split_ifs
    · exact le_min (hl k List.mem_cons_self) ihl
    · exact ihl

private theorem app_le_foldMinFixed (l : List ℕ) (m : ℕ) (f : ℕ → ℕ) (hfm : f m ≤ m) :
    f (foldMinFixed l m f) ≤ foldMinFixed l m f := by
  induction l with
  | nil => exact hfm
  | cons k l ih =>
    change f (if f k ≤ k then min k (foldMinFixed l m f) else foldMinFixed l m f) ≤
      (if f k ≤ k then min k (foldMinFixed l m f) else foldMinFixed l m f)
    split_ifs with hfk
    · rcases min_cases k (foldMinFixed l m f) with ⟨hmin, _⟩ | ⟨hmin, _⟩ <;>
        rw [hmin] <;> [exact hfk; exact ih]
    · exact ih

private theorem foldMinFixed_le_of_mem (l : List ℕ) (m : ℕ) (f : ℕ → ℕ)
    {k : ℕ} (hk : k ∈ l) (hfk : f k ≤ k) :
    foldMinFixed l m f ≤ k := by
  induction l with
  | nil => cases hk
  | cons a l ih =>
    simp only [foldMinFixed, List.foldr_cons]
    rcases List.mem_cons.mp hk with rfl | hkl
    · simp [hfk]
    · split_ifs
      · exact (min_le_right a _).trans (ih hkl)
      · exact ih hkl

private theorem measurable_foldMinFixed {𝒳 : Type*} [MeasurableSpace 𝒳]
    (l : List ℕ) (m : ℕ) {F : ℕ → 𝒳 → ℕ} (hF : ∀ k ∈ l, Measurable (F k)) :
    Measurable fun x ↦ foldMinFixed l m (fun k ↦ F k x) := by
  induction l with
  | nil => exact measurable_const
  | cons a l ih =>
    have ha := hF a List.mem_cons_self
    have ihl := ih fun k hk ↦ hF k (List.mem_cons_of_mem a hk)
    have h_eq : (fun x ↦ foldMinFixed (a :: l) m (fun k ↦ F k x)) =
        fun x ↦ if F a x ≤ a then
          (if a ≤ foldMinFixed l m (fun k ↦ F k x) then a
            else foldMinFixed l m (fun k ↦ F k x))
          else foldMinFixed l m (fun k ↦ F k x) := by
      ext x; simp only [foldMinFixed, List.foldr_cons, min_def]
    rw [h_eq]
    exact Measurable.ite (measurableSet_le ha measurable_const)
      (Measurable.ite (measurableSet_le measurable_const ihl) measurable_const ihl) ihl

private noncomputable def wcsHomoStarCount [Fintype ι]
    (q : ℝ) (p : ι → ℝ) (k_loo : ι → ℕ) (j : ι) : ℕ :=
  foldMinFixed ((List.range (Fintype.card ι)).map (· + 1)) (Fintype.card ι)
    (fun k ↦ wcsHomoCount q p k_loo ((k : ℝ) / (k_loo j : ℝ)))

private theorem wcsHomoStarCount_mem_Icc [Fintype ι] [Nonempty ι]
    (q : ℝ) (p : ι → ℝ) (k_loo : ι → ℕ) (j : ι) :
    wcsHomoStarCount q p k_loo j ∈ Finset.Icc 1 (Fintype.card ι) := by
  rw [Finset.mem_Icc, wcsHomoStarCount]
  refine ⟨one_le_foldMinFixed _ Fintype.card_pos (fun k hk ↦ ?_) _, foldMinFixed_le _ _ _⟩
  rcases List.mem_map.mp hk with ⟨i, _, rfl⟩; omega

private theorem wcsHomoCount_le_wcsHomoStarCount [Fintype ι]
    (q : ℝ) (p : ι → ℝ) (k_loo : ι → ℕ) (j : ι) :
    wcsHomoCount q p k_loo ((wcsHomoStarCount q p k_loo j : ℝ) / (k_loo j : ℝ)) ≤
      wcsHomoStarCount q p k_loo j :=
  app_le_foldMinFixed ((List.range (Fintype.card ι)).map (· + 1)) (Fintype.card ι)
    (fun k ↦ wcsHomoCount q p k_loo ((k : ℝ) / (k_loo j : ℝ)))
    (wcsHomoCount_le_card q p k_loo _)

private theorem wcsHomoStarCount_bounds_of_mem [Fintype ι]
    (q : ℝ) (p : ι → ℝ) {k_loo : ι → ℕ} (hk_loo : ∀ l, 1 ≤ k_loo l) (ξ₀ : ℝ) {j : ι}
    (hj : j ∈ wcsHomoSet q p k_loo ξ₀) :
    p j ≤ wcsThreshold q k_loo j ∧
      ξ₀ ≤ (wcsHomoStarCount q p k_loo j : ℝ) / (k_loo j : ℝ) ∧
      (max (#(wcsHomoSet q p k_loo ξ₀) : ℝ) 1)⁻¹ ≤ (wcsHomoStarCount q p k_loo j : ℝ)⁻¹ := by
  have hmem := (mem_wcsHomoSet_iff q p k_loo ξ₀ j).mp hj
  set k := wcsHomoCount q p k_loo ξ₀
  have hk₁ : 1 ≤ k := hmem.1
  have hk₂ : k ≤ Fintype.card ι := wcsHomoCount_le_card q p k_loo ξ₀
  have hkj_pos : (0 : ℝ) < (k_loo j : ℝ) := Nat.cast_pos.mpr (hk_loo j)
  have hξ_le_k : ξ₀ ≤ (k : ℝ) / (k_loo j : ℝ) := (le_div_iff₀ hkj_pos).mpr hmem.2.2
  have hk_list : k ∈ (List.range (Fintype.card ι)).map (· + 1) :=
    List.mem_map.mpr ⟨k - 1, List.mem_range.mpr (by omega), by omega⟩
  have hstar_le : wcsHomoStarCount q p k_loo j ≤ k :=
    foldMinFixed_le_of_mem _ _ _ hk_list (wcsHomoCount_anti_xi q p k_loo hξ_le_k)
  have hstar_pos : (0 : ℝ) < (wcsHomoStarCount q p k_loo j : ℝ) := by
    have : Nonempty ι := ⟨j⟩
    exact Nat.cast_pos.mpr (Finset.mem_Icc.mp (wcsHomoStarCount_mem_Icc q p k_loo j)).1
  have hξ_le_star : ξ₀ ≤ (wcsHomoStarCount q p k_loo j : ℝ) / (k_loo j : ℝ) := by
    by_contra hgt
    have hlt : (wcsHomoStarCount q p k_loo j : ℝ) / (k_loo j : ℝ) < ξ₀ := lt_of_not_ge hgt
    have hk_le_star := (wcsHomoCount_anti_xi q p k_loo hlt.le).trans
      (wcsHomoCount_le_wcsHomoStarCount q p k_loo j)
    have hlt' : (wcsHomoStarCount q p k_loo j : ℝ) < ξ₀ * (k_loo j : ℝ) :=
      (div_lt_iff₀ hkj_pos).mp hlt
    have hle' : ξ₀ * (k_loo j : ℝ) ≤ (wcsHomoStarCount q p k_loo j : ℝ) :=
      hmem.2.2.trans (Nat.cast_le.mpr hk_le_star)
    linarith
  have hmax : max (#(wcsHomoSet q p k_loo ξ₀) : ℝ) 1 = (k : ℝ) := by
    rw [card_wcsHomoSet, max_eq_left (by exact_mod_cast hk₁)]
  refine ⟨hmem.2.1, hξ_le_star, ?_⟩
  rw [hmax]; exact inv_anti₀ hstar_pos (Nat.cast_le.mpr hstar_le)

/-- Homogeneous WCS pruning FDR reduction (Case 2 of Lemma C.1 and Lemma C.5). -/
theorem integral_wcsEmpiricalFDP_wcsHomoSet_le [MeasurableSpace Ω]
    [Fintype ι] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (q : ℝ) {p : ι → Ω → ℝ} (hp : ∀ j, Measurable (p j))
    {k_loo : ι → Ω → ℕ} (hk_meas : ∀ j, Measurable (k_loo j))
    (hk_pos : ∀ j ω, 1 ≤ k_loo j ω) (hk_le : ∀ j ω, k_loo j ω ≤ Fintype.card ι)
    {H0 : ι → Ω → Prop} [∀ j, DecidablePred (H0 j)] (hH0 : ∀ j, MeasurableSet {ω | H0 j ω})
    {ξ₀ : Ω → ℝ} (hξ₀_meas : Measurable ξ₀)
    (hξ₀_unif : ∀ u ∈ Set.Icc (0 : ℝ) 1, μ.real {ω | ξ₀ ω ≤ u} ≤ u)
    (hξ₀_indep : ∀ j, IndepFun ξ₀
      (fun ω ↦ (fun l ↦ p l ω, fun l ↦ k_loo l ω, decide (H0 j ω))) μ) :
    ∫ ω, wcsEmpiricalFDP (wcsHomoSet q (p · ω) (k_loo · ω) (ξ₀ ω)) (H0 · ω) ∂μ ≤
      ∑ j : ι, ∫ ω,
        (if p j ω ≤ wcsThreshold q (k_loo · ω) j ∧ H0 j ω
          then (k_loo j ω : ℝ)⁻¹ else 0) ∂μ := by
  classical
  have hscore_meas (l : ι) :
      Measurable fun ω ↦ wcsEffectiveScore q (p · ω) (k_loo · ω) (fun _ ↦ ξ₀ ω) l :=
    measurable_wcsEffectiveScore q hp hk_meas (fun _ ↦ hξ₀_meas) l
  have hR_meas : Measurable fun ω ↦ wcsHomoSet q (p · ω) (k_loo · ω) (ξ₀ ω) :=
    measurable_stepUpSet idThreshold hscore_meas
  rw [integral_wcsEmpiricalFDP_eq_sum hR_meas hH0]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  have : Nonempty ι := ⟨j⟩
  let K : Ω → ℕ := fun ω ↦ wcsHomoStarCount q (p · ω) (k_loo · ω) j
  have hK_meas : Measurable K := by
    refine measurable_foldMinFixed _ _ fun k _ ↦ ?_
    have hkj_real : Measurable fun ω ↦ (k_loo j ω : ℝ) :=
      (Measurable.of_discrete (f := fun n : ℕ ↦ (n : ℝ))).comp (hk_meas j)
    exact measurable_stepUpCount idThreshold fun l ↦
      measurable_wcsEffectiveScore q hp hk_meas (fun _ ↦ measurable_const.div hkj_real) l
  have hK_mem (ω : Ω) : K ω ∈ Finset.Icc 1 (Fintype.card ι) :=
    wcsHomoStarCount_mem_Icc q (p · ω) (k_loo · ω) j
  let DataType := (ι → ℝ) × (ι → ℕ) × Bool
  have h_indep (k r : ℕ) :
      μ.real ({ω | ξ₀ ω ≤ (k : ℝ) / (r : ℝ)} ∩
          {ω | p j ω ≤ wcsThreshold q (k_loo · ω) j ∧ H0 j ω ∧ k_loo j ω = r ∧ K ω = k}) =
        μ.real {ω | ξ₀ ω ≤ (k : ℝ) / (r : ℝ)} *
          μ.real {ω | p j ω ≤ wcsThreshold q (k_loo · ω) j ∧ H0 j ω ∧ k_loo j ω = r ∧ K ω = k} := by
    let B_set : Set DataType :=
      {d | d.1 j ≤ wcsThreshold q d.2.1 j ∧ d.2.2 = true ∧ d.2.1 j = r ∧
        wcsHomoStarCount q d.1 d.2.1 j = k}
    have hB_meas : MeasurableSet B_set := by
      have hp_pi (l : ι) : Measurable fun d : DataType ↦ d.1 l :=
        (measurable_pi_apply l).comp measurable_fst
      have hk_pi (l : ι) : Measurable fun d : DataType ↦ d.2.1 l :=
        (measurable_pi_apply l).comp (measurable_fst.comp measurable_snd)
      have hkj_real : Measurable fun d : DataType ↦ (d.2.1 j : ℝ) :=
        (Measurable.of_discrete (f := fun n : ℕ ↦ (n : ℝ))).comp (hk_pi j)
      have hthresh : Measurable fun d : DataType ↦ wcsThreshold q d.2.1 j :=
        (measurable_const.mul hkj_real).div_const _
      have hbool : Measurable fun d : DataType ↦ d.2.2 := measurable_snd.comp measurable_snd
      have hstar_d : Measurable fun d : DataType ↦ wcsHomoStarCount q d.1 d.2.1 j :=
        measurable_foldMinFixed _ _ fun m _ ↦
          measurable_stepUpCount idThreshold fun l ↦
            measurable_wcsEffectiveScore q hp_pi hk_pi
              (fun _ ↦ measurable_const.div hkj_real) l
      have h1 : MeasurableSet {d : DataType | d.1 j ≤ wcsThreshold q d.2.1 j} :=
        measurableSet_le (hp_pi j) hthresh
      have h2 : MeasurableSet {d : DataType | d.2.2 = true} :=
        measurableSet_eq_fun hbool measurable_const
      have h3 : MeasurableSet {d : DataType | d.2.1 j = r} :=
        measurableSet_eq_fun (hk_pi j) measurable_const
      have h4 : MeasurableSet {d : DataType | wcsHomoStarCount q d.1 d.2.1 j = k} :=
        measurableSet_eq_fun hstar_d measurable_const
      exact h1.inter (h2.inter (h3.inter h4))
    have hpre :
        (fun ω ↦ (fun l ↦ p l ω, fun l ↦ k_loo l ω, decide (H0 j ω))) ⁻¹' B_set =
        {ω | p j ω ≤ wcsThreshold q (k_loo · ω) j ∧ H0 j ω ∧ k_loo j ω = r ∧ K ω = k} := by
      ext ω
      change (p j ω ≤ wcsThreshold q (fun l ↦ k_loo l ω) j ∧ decide (H0 j ω) = true ∧
        k_loo j ω = r ∧ wcsHomoStarCount q (fun l ↦ p l ω) (fun l ↦ k_loo l ω) j = k) ↔
        p j ω ≤ wcsThreshold q (k_loo · ω) j ∧ H0 j ω ∧ k_loo j ω = r ∧ K ω = k
      rw [decide_eq_true_eq]
    have hmul := (hξ₀_indep j).measure_inter_preimage_eq_mul
      (Set.Iic ((k : ℝ) / (r : ℝ))) B_set measurableSet_Iic hB_meas
    have hpre_U : ξ₀ ⁻¹' Set.Iic ((k : ℝ) / (r : ℝ)) = {ω | ξ₀ ω ≤ (k : ℝ) / (r : ℝ)} := rfl
    rw [hpre_U, hpre] at hmul
    simp only [Measure.real, hmul, ENNReal.toReal_mul]
  exact integral_coord_pruning_le_of_auxCount q hp hk_meas hk_pos hk_le hH0 hR_meas j
    hξ₀_meas hξ₀_unif hK_meas hK_mem h_indep fun ω hj_mem _ ↦
      wcsHomoStarCount_bounds_of_mem q (p · ω) (fun l ↦ hk_pos l ω) (ξ₀ ω) hj_mem

/-- Homogeneous WCS pruning FDR reduction for a fixed null subset `I₀ : Finset ι` (Case 2 of
Lemma C.6). -/
theorem integral_wcsHomoSet_fdp_le [MeasurableSpace Ω]
    [Fintype ι] [DecidableEq ι] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (I₀ : Finset ι) (q : ℝ) {p : ι → Ω → ℝ} (hp : ∀ j, Measurable (p j))
    {k_loo : ι → Ω → ℕ} (hk_meas : ∀ j, Measurable (k_loo j))
    (hk_pos : ∀ j ω, 1 ≤ k_loo j ω) (hk_le : ∀ j ω, k_loo j ω ≤ Fintype.card ι)
    {ξ₀ : Ω → ℝ} (hξ₀_meas : Measurable ξ₀)
    (hξ₀_unif : ∀ u ∈ Set.Icc (0 : ℝ) 1, μ.real {ω | ξ₀ ω ≤ u} ≤ u)
    (hξ₀_indep : IndepFun ξ₀ (fun ω ↦ (fun l ↦ p l ω, fun l ↦ k_loo l ω)) μ) :
    ∫ ω, (#(wcsHomoSet q (p · ω) (k_loo · ω) (ξ₀ ω) ∩ I₀) : ℝ) /
        max (#(wcsHomoSet q (p · ω) (k_loo · ω) (ξ₀ ω)) : ℝ) 1 ∂μ ≤
      ∑ j ∈ I₀, ∫ ω,
        (if p j ω ≤ wcsThreshold q (k_loo · ω) j then (k_loo j ω : ℝ)⁻¹ else 0) ∂μ := by
  simp_rw [← wcsEmpiricalFDP_mem_eq]
  have hind' (j : ι) : IndepFun ξ₀
      (fun ω ↦ (fun l ↦ p l ω, fun l ↦ k_loo l ω, decide (j ∈ I₀))) μ := by
    let φ : ((ι → ℝ) × (ι → ℕ)) → ((ι → ℝ) × (ι → ℕ) × Bool) :=
      fun d ↦ (d.1, d.2, decide (j ∈ I₀))
    exact hξ₀_indep.comp measurable_id
      (measurable_fst.prodMk (measurable_snd.prodMk measurable_const) : Measurable φ)
  have hle := integral_wcsEmpiricalFDP_wcsHomoSet_le q hp hk_meas hk_pos hk_le
    (H0 := fun j _ ↦ j ∈ I₀) (fun j ↦ MeasurableSet.const (j ∈ I₀)) hξ₀_meas hξ₀_unif hind'
  refine hle.trans_eq ?_
  rw [← Finset.sum_subset (Finset.subset_univ I₀)]
  · exact Finset.sum_congr rfl fun j hj ↦ by simp [hj]
  · intro j _ hj; simp [hj]

end PruningFDRReduction

/-! ### Non-vacuity witness on `Fin 2` -/

section Witness

/-- Concrete `[Nontrivial]` non-vacuity witness on `Fin 2`: at level `q = 1 / 2` with
`k_loo = (2, 2)`, `p = (1 / 4, 3 / 4)`, and `ξ₀ = 1 / 2`, deterministic pruning rejects `∅` while
homogeneous pruning rejects `{0}` and coincides with eBH on `wcsEValue / (1 / 2)`. -/
theorem wcsPruningWitness_fin2 :
    let q : ℝ := 1 / 2
    let p : Fin 2 → ℝ := fun i ↦ if i = 0 then 1 / 4 else 3 / 4
    let k_loo : Fin 2 → ℕ := fun _ ↦ 2
    Nontrivial (Fin 2) ∧
      wcsFirstStepSet q p k_loo = {0} ∧
      wcsDtmSet q p k_loo = ∅ ∧
      wcsHomoSet q p k_loo (1 / 2) = {0} ∧
      wcsDtmSet q p k_loo ⊂ wcsHomoSet q p k_loo (1 / 2) ∧
      wcsHomoSet q p k_loo (1 / 2) =
        ebhSet q (fun j ↦ wcsEValue q p k_loo j / (1 / 2)) := by
  classical
  intro q p k_loo
  have hthresh (j : Fin 2) : wcsThreshold q k_loo j = 1 / 2 := by
    rw [wcsThreshold_def]; norm_num [q, k_loo]
  have hfirst : wcsFirstStepSet q p k_loo = {0} := by
    ext i; fin_cases i <;> rw [mem_wcsFirstStepSet_iff, hthresh] <;> simp [p] <;> norm_num
  have hdtm_count : wcsDtmCount q p k_loo = 0 := by
    rw [wcsDtmCount_def, wcsHomoCount_def, wcsHeteCount_def]
    by_contra hne
    have hpos := Nat.pos_of_ne_zero hne
    have hle := stepUpCount_le_card_filter_of_pos idThreshold
      (wcsEffectiveScore q p k_loo (fun _ ↦ 1)) hpos
    have hle2 := stepUpCount_le_card idThreshold (wcsEffectiveScore q p k_loo (fun _ ↦ 1))
    have hsub : (Finset.univ.filter fun i : Fin 2 ↦
        wcsEffectiveScore q p k_loo (fun _ ↦ 1) i ≤
          idThreshold (stepUpCount idThreshold (wcsEffectiveScore q p k_loo (fun _ ↦ 1)))) ⊆
        {0} := by
      intro i hi; rw [Finset.mem_filter] at hi; fin_cases i
      · simp
      · exfalso
        have h1 : ¬ (p 1 ≤ wcsThreshold q k_loo 1) := by rw [hthresh]; norm_num [p]
        exact h1 ((wcsEffectiveScore_le_natCast_iff q p k_loo (fun _ ↦ 1) 1 hle2).mp hi.2).1
    have hcard_le := hle.trans (Finset.card_le_card hsub)
    simp only [Finset.card_singleton] at hcard_le
    have hk1 : stepUpCount idThreshold (wcsEffectiveScore q p k_loo (fun _ ↦ 1)) = 1 := by omega
    rw [hk1] at hle
    have hem : (Finset.univ.filter fun i : Fin 2 ↦
        wcsEffectiveScore q p k_loo (fun _ ↦ 1) i ≤ idThreshold 1) = ∅ := by
      ext i; rw [Finset.mem_filter, idThreshold_def,
        wcsEffectiveScore_le_natCast_iff q p k_loo (fun _ ↦ 1) i (by decide)]
      fin_cases i <;> simp [hthresh, p, k_loo]
    rw [hem] at hle; simp at hle
  have hdtm_set : wcsDtmSet q p k_loo = ∅ := by ext i; simp [mem_wcsDtmSet_iff, hdtm_count]
  have hhomo_ge : 1 ≤ wcsHomoCount q p k_loo (1 / 2) := by
    rw [wcsHomoCount_def, wcsHeteCount_def]
    refine le_stepUpCount_of_le_card_filter _ _ le_rfl (by decide) ?_
    have h0 : (0 : Fin 2) ∈ Finset.univ.filter fun i : Fin 2 ↦
        wcsEffectiveScore q p k_loo (fun _ ↦ 1 / 2) i ≤ idThreshold 1 := by
      rw [Finset.mem_filter, idThreshold_def,
        wcsEffectiveScore_le_natCast_iff q p k_loo (fun _ ↦ 1 / 2) 0 (by decide), hthresh]
      norm_num [p, k_loo]
    exact Finset.one_le_card.mpr ⟨0, h0⟩
  have hhomo_le : wcsHomoCount q p k_loo (1 / 2) ≤ 1 := by
    rw [wcsHomoCount_def, wcsHeteCount_def]
    have hle := stepUpCount_le_card_filter_of_pos idThreshold
      (wcsEffectiveScore q p k_loo (fun _ ↦ 1 / 2)) hhomo_ge
    have hle2 := stepUpCount_le_card idThreshold (wcsEffectiveScore q p k_loo (fun _ ↦ 1 / 2))
    have hsub : (Finset.univ.filter fun i : Fin 2 ↦
        wcsEffectiveScore q p k_loo (fun _ ↦ 1 / 2) i ≤
          idThreshold (stepUpCount idThreshold (wcsEffectiveScore q p k_loo (fun _ ↦ 1 / 2)))) ⊆
        {0} := by
      intro i hi; rw [Finset.mem_filter] at hi; fin_cases i
      · simp
      · exfalso
        have h1 : ¬ (p 1 ≤ wcsThreshold q k_loo 1) := by rw [hthresh]; norm_num [p]
        exact h1 ((wcsEffectiveScore_le_natCast_iff q p k_loo (fun _ ↦ 1 / 2) 1 hle2).mp hi.2).1
    exact (hle.trans (Finset.card_le_card hsub)).trans_eq (Finset.card_singleton 0)
  have hhomo_count : wcsHomoCount q p k_loo (1 / 2) = 1 := le_antisymm hhomo_le hhomo_ge
  have hhomo_set : wcsHomoSet q p k_loo (1 / 2) = {0} := by
    ext i; rw [mem_wcsHomoSet_iff, hhomo_count, hthresh]
    fin_cases i <;> simp [p, k_loo] <;> norm_num
  have hebh : wcsHomoSet q p k_loo (1 / 2) =
      ebhSet q (fun j ↦ wcsEValue q p k_loo j / (1 / 2)) :=
    wcsHomoSet_eq_ebhSet (by norm_num [q]) p (fun _ ↦ by simp [k_loo]) (by norm_num)
  refine ⟨inferInstance, hfirst, hdtm_set, hhomo_set, ?_, hebh⟩
  rw [hdtm_set, hhomo_set]; simp

end Witness

end Papers.arxiv_2307_09291
