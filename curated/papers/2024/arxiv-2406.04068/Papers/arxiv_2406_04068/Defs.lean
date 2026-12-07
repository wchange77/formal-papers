module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Muthu Chidambaram, Rong Ge, "Reassessing
   How to Compare and Improve the Calibration of Machine Learning Models", arXiv:2406.04068
   (v1), https://arxiv.org/abs/2406.04068v1. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.FormalizedPaper.BregmanDivergence
public import PaperLib.Probability.ProbabilityMassFunction.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.Probability.Kernel.CondDistrib

import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut

/-!
# Definitions, Calibration Conditions, Proper Scoring Rules, and Mean Replacement Recalibration

This module formalizes Section 2 (`sec:prelim`) and Section 3 (`sec:pitfalls`) of
Chidambaram and Ge (2024), *"Reassessing How to Compare and Improve the Calibration of Machine
Learning Models"* (`arXiv:2406.04068v1`):

1. Canonical simplex carriers `simplexSet`, one-hot label vectors `oneHotSimplex`, marginal
   distributions `marginalVec`, and regular conditional probability vectors `condProbVec`.
2. Canonical deterministic top-class classifier `standardClassifier` and maximum confidence
   `standardConfidence`.
3. Full calibration (`IsFullCalibrated`), confidence calibration (`IsConfCalibrated`), $L^q$ and
   $L^1$ Expected Calibration Error (`confLqECE`, `ece`, `fullLqECE`), and proper / strictly
   proper scoring rules (`IsProperScoringRule`, `IsStrictlyProperScoringRule`, `scoreDivergence`).
4. Trivial calibration constructions from Section 3: constant marginal predictor
   `constPredictor_isFullCalibrated` and Mean Replacement Recalibration (`mrrConfidence`,
   `mrr_isConfCalibrated`, `mrr_ece_eq_zero`, `mrrSimplexPredictor`).
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_2406_04068

section Simplex

/-- The $(k - 1)$-dimensional probability simplex $\Delta^{k - 1} \subset \mathbb{R}^k$,
represented inside `EuclideanSpace ℝ (Fin k)` via `ProbabilityTheory.IsProbDist`. -/
def simplexSet (k : ℕ) : Set (EuclideanSpace ℝ (Fin k)) :=
  {v | IsProbDist (WithLp.ofLp v)}

@[simp]
lemma mem_simplexSet_iff {k : ℕ} {v : EuclideanSpace ℝ (Fin k)} :
    v ∈ simplexSet k ↔ IsProbDist (WithLp.ofLp v) :=
  Iff.rfl

lemma isClosed_simplexSet (k : ℕ) : IsClosed (simplexSet k) := by
  have h1 : IsClosed {v : EuclideanSpace ℝ (Fin k) | ∀ i, 0 ≤ v i} := by
    rw [show {v : EuclideanSpace ℝ (Fin k) | ∀ i, 0 ≤ v i} =
        ⋂ i : Fin k, {v : EuclideanSpace ℝ (Fin k) | 0 ≤ EuclideanSpace.proj i v} by
      ext v
      simp [PiLp.proj_apply]]
    exact isClosed_iInter fun i ↦ isClosed_le continuous_const (EuclideanSpace.proj i).continuous
  have h2 : IsClosed {v : EuclideanSpace ℝ (Fin k) | ∑ i, v i = 1} := by
    rw [show {v : EuclideanSpace ℝ (Fin k) | ∑ i, v i = 1} =
        {v : EuclideanSpace ℝ (Fin k) | ∑ i, EuclideanSpace.proj i v = 1} by
      ext v
      simp [PiLp.proj_apply]]
    exact isClosed_eq (by fun_prop) continuous_const
  simpa [simplexSet, isProbDist_iff, Set.ofPred_and] using h1.inter h2

lemma measurableSet_simplexSet (k : ℕ) : MeasurableSet (simplexSet k) :=
  (isClosed_simplexSet k).measurableSet

lemma convex_simplexSet (k : ℕ) : Convex ℝ (simplexSet k) := by
  intro u hu v hv a b ha hb hab
  rw [mem_simplexSet_iff, isProbDist_iff] at hu hv ⊢
  refine ⟨fun i ↦ ?_, ?_⟩
  · simpa using add_nonneg (mul_nonneg ha (hu.1 i)) (mul_nonneg hb (hv.1 i))
  · simp only [WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Finset.sum_add_distrib, ← Finset.mul_sum, hu.2, hv.2, mul_one]
    exact hab

lemma norm_le_sqrt_of_mem_simplexSet {k : ℕ} {v : EuclideanSpace ℝ (Fin k)}
    (hv : v ∈ simplexSet k) : ‖v‖ ≤ √(k : ℝ) := by
  rw [EuclideanSpace.norm_eq]
  refine Real.sqrt_le_sqrt ?_
  calc ∑ i : Fin k, ‖v i‖ ^ 2
      ≤ ∑ _i : Fin k, (1 : ℝ) := Finset.sum_le_sum fun i _ ↦ by
        have hmem := (mem_simplexSet_iff.mp hv).mem_Icc i
        rw [Real.norm_of_nonneg hmem.1]
        nlinarith [hmem.1, hmem.2]
    _ = (k : ℝ) := by simp

lemma isCompact_simplexSet (k : ℕ) : IsCompact (simplexSet k) := by
  refine Metric.isCompact_of_isClosed_isBounded (isClosed_simplexSet k) ?_
  refine (Metric.isBounded_iff_subset_closedBall (0 : EuclideanSpace ℝ (Fin k))).mpr
    ⟨√(k : ℝ), fun _ hv ↦ ?_⟩
  simpa [dist_zero_right] using norm_le_sqrt_of_mem_simplexSet hv

/-- One-hot standard basis vector $e_y \in \Delta^{k - 1}$ associated with $y \in \mathrm{Fin}\,k$.
-/
noncomputable def oneHotSimplex {k : ℕ} (y : Fin k) : EuclideanSpace ℝ (Fin k) :=
  EuclideanSpace.single y (1 : ℝ)

@[simp]
lemma oneHotSimplex_apply {k : ℕ} (y i : Fin k) :
    oneHotSimplex y i = if i = y then 1 else 0 := by
  rw [oneHotSimplex, EuclideanSpace.single]
  simp [PiLp.single_apply, eq_comm]

lemma oneHotSimplex_mem_simplexSet {k : ℕ} (y : Fin k) :
    oneHotSimplex y ∈ simplexSet k := by
  rw [mem_simplexSet_iff]
  convert isProbDist_ite_eq y using 1
  ext i
  exact oneHotSimplex_apply y i

@[fun_prop]
lemma measurable_oneHotSimplex {k : ℕ} : Measurable (oneHotSimplex (k := k)) :=
  Measurable.of_discrete

lemma norm_oneHotSimplex {k : ℕ} (y : Fin k) : ‖oneHotSimplex y‖ = 1 := by
  rw [EuclideanSpace.norm_eq]
  simp only [oneHotSimplex_apply]
  have hsum : ∑ i : Fin k, ‖if i = y then (1 : ℝ) else 0‖ ^ 2 = 1 := by
    rw [Finset.sum_eq_single y]
    · simp
    · intro i _ hne
      simp [hne]
    · intro hmem
      exact absurd (Finset.mem_univ y) hmem
  rw [hsum, Real.sqrt_one]

lemma integrable_oneHotSimplex {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsFiniteMeasure μ] {k : ℕ} {Y : Ω → Fin k} (hY : AEMeasurable Y μ) :
    Integrable (fun ω ↦ oneHotSimplex (Y ω)) μ := by
  refine Integrable.of_bound
    (Measurable.comp_aemeasurable measurable_oneHotSimplex hY).aestronglyMeasurable 1 ?_
  exact ae_of_all _ fun ω ↦ (norm_oneHotSimplex (Y ω)).le

end Simplex

section MarginalAndConditionalVectors

variable {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]

/-- Marginal label distribution vector $\pi_Y \in \Delta^{k - 1}$. -/
noncomputable def marginalVec (μ : Measure Ω) {k : ℕ} (Y : Ω → Fin k) :
    EuclideanSpace ℝ (Fin k) :=
  WithLp.toLp 2 (fun i : Fin k ↦ (μ.map Y).real {i})

@[simp]
lemma marginalVec_apply (μ : Measure Ω) {k : ℕ} (Y : Ω → Fin k) (i : Fin k) :
    marginalVec μ Y i = (μ.map Y).real {i} :=
  rfl

lemma marginalVec_mem_simplexSet (μ : Measure Ω) [IsProbabilityMeasure μ]
    {k : ℕ} {Y : Ω → Fin k} (hY : AEMeasurable Y μ) :
    marginalVec μ Y ∈ simplexSet k := by
  rw [mem_simplexSet_iff, isProbDist_iff]
  refine ⟨fun _ ↦ measureReal_nonneg, ?_⟩
  have hprob : IsProbabilityMeasure (μ.map Y) :=
    (Measure.isProbabilityMeasure_map_iff hY).mpr inferInstance
  have hsum : (∑ i : Fin k, (μ.map Y).real {i}) =
      (μ.map Y).real (⋃ i ∈ (Finset.univ : Finset (Fin k)), ({i} : Set (Fin k))) := by
    rw [measureReal_biUnion_finset (fun i _ j _ hij ↦ Set.disjoint_singleton.mpr hij)
      (fun _ _ ↦ measurableSet_singleton _)]
  have huniv : (⋃ i ∈ (Finset.univ : Finset (Fin k)), ({i} : Set (Fin k))) = Set.univ := by
    ext x
    simp
  simp_rw [marginalVec_apply]
  rw [hsum, huniv, probReal_univ]

lemma integral_oneHotSimplex_eq_marginalVec (μ : Measure Ω) [IsFiniteMeasure μ]
    {k : ℕ} {Y : Ω → Fin k} (hY : AEMeasurable Y μ) :
    (∫ ω, oneHotSimplex (Y ω) ∂μ) = marginalVec μ Y := by
  ext i
  rw [← PiLp.proj_apply (𝕜 := ℝ) 2 (fun _ : Fin k ↦ ℝ) i (∫ ω, oneHotSimplex (Y ω) ∂μ),
    ← ContinuousLinearMap.integral_comp_comm _ (integrable_oneHotSimplex μ hY)]
  have hproj : (fun ω ↦ EuclideanSpace.proj i (oneHotSimplex (Y ω))) =
      fun ω ↦ ({i} : Set (Fin k)).indicator (1 : Fin k → ℝ) (Y ω) := by
    ext ω
    by_cases h : Y ω = i
    · simp [PiLp.proj_apply, h]
    · simp [PiLp.proj_apply, h, Ne.symm h]
  change (∫ ω, EuclideanSpace.proj i (oneHotSimplex (Y ω)) ∂μ) = (μ.map Y).real {i}
  rw [hproj, ← integral_map hY (by fun_prop),
    integral_indicator_one (measurableSet_singleton i)]

/-- Regular conditional label distribution vector $\pi_{Y \mid X = x} \in \Delta^{k - 1}$ for
nonempty label space `[NeZero k]`. -/
noncomputable def condProbVec (μ : Measure Ω) [IsFiniteMeasure μ] (X : Ω → α)
    {k : ℕ} [NeZero k] (Y : Ω → Fin k) (x : α) : EuclideanSpace ℝ (Fin k) :=
  WithLp.toLp 2 (fun i : Fin k ↦ (condDistrib Y X μ x).real {i})

@[simp]
lemma condProbVec_apply (μ : Measure Ω) [IsFiniteMeasure μ] (X : Ω → α)
    {k : ℕ} [NeZero k] (Y : Ω → Fin k) (x : α) (i : Fin k) :
    condProbVec μ X Y x i = (condDistrib Y X μ x).real {i} :=
  rfl

lemma condProbVec_mem_simplexSet (μ : Measure Ω) [IsFiniteMeasure μ] (X : Ω → α)
    {k : ℕ} [NeZero k] (Y : Ω → Fin k) (x : α) :
    condProbVec μ X Y x ∈ simplexSet k := by
  rw [mem_simplexSet_iff, isProbDist_iff]
  refine ⟨fun _ ↦ measureReal_nonneg, ?_⟩
  have hsum : (∑ i : Fin k, (condDistrib Y X μ x).real {i}) =
      (condDistrib Y X μ x).real
        (⋃ i ∈ (Finset.univ : Finset (Fin k)), ({i} : Set (Fin k))) := by
    rw [measureReal_biUnion_finset (fun i _ j _ hij ↦ Set.disjoint_singleton.mpr hij)
      (fun _ _ ↦ measurableSet_singleton _)]
  have huniv : (⋃ i ∈ (Finset.univ : Finset (Fin k)), ({i} : Set (Fin k))) = Set.univ := by
    ext y
    simp
  simp_rw [condProbVec_apply]
  rw [hsum, huniv, probReal_univ]

@[fun_prop]
lemma measurable_condProbVec (μ : Measure Ω) [IsFiniteMeasure μ] (X : Ω → α)
    {k : ℕ} [NeZero k] (Y : Ω → Fin k) :
    Measurable (condProbVec μ X Y) := by
  refine (WithLp.measurable_toLp 2 (Fin k → ℝ)).comp ?_
  refine measurable_pi_iff.mpr fun i ↦ ?_
  exact (Kernel.measurable_coe _ (measurableSet_singleton i)).ennreal_toReal

lemma integrable_condProbVec (μ : Measure Ω) [IsFiniteMeasure μ] (X : Ω → α)
    {k : ℕ} [NeZero k] (Y : Ω → Fin k) (hX : AEMeasurable X μ) :
    Integrable (fun ω ↦ condProbVec μ X Y (X ω)) μ := by
  refine Integrable.of_bound
    ((measurable_condProbVec μ X Y).comp_aemeasurable hX).aestronglyMeasurable √(k : ℝ) ?_
  exact ae_of_all _ fun ω ↦ norm_le_sqrt_of_mem_simplexSet (condProbVec_mem_simplexSet μ X Y (X ω))

lemma integral_oneHotSimplex_condDistrib (μ : Measure Ω) [IsFiniteMeasure μ] (X : Ω → α)
    {k : ℕ} [NeZero k] (Y : Ω → Fin k) (x : α) :
    (∫ y, oneHotSimplex y ∂condDistrib Y X μ x) = condProbVec μ X Y x :=
  integral_oneHotSimplex_eq_marginalVec (condDistrib Y X μ x) aemeasurable_id |>.trans <| by
    ext i
    simp [marginalVec_apply, condProbVec_apply, Measure.map_id]

lemma condProbVec_comp_ae_eq_condExp (μ : Measure Ω) [IsFiniteMeasure μ] {X : Ω → α}
    (hX : Measurable X) {k : ℕ} [NeZero k] {Y : Ω → Fin k} (hY : AEMeasurable Y μ) :
    (fun ω ↦ condProbVec μ X Y (X ω)) =ᵐ[μ]
      μ[fun ω ↦ oneHotSimplex (Y ω) | MeasurableSpace.comap X inferInstance] := by
  have hcond := condExp_ae_eq_integral_condDistrib hX hY
    (measurable_oneHotSimplex.stronglyMeasurable) (integrable_oneHotSimplex μ hY)
  filter_upwards [hcond] with ω hω
  rw [hω, integral_oneHotSimplex_condDistrib]

omit [MeasurableSpace Ω] in
lemma condExp_condProbVec_ae_eq {m₁ : MeasurableSpace Ω} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] {X : Ω → α} (hX : Measurable X)
    {k : ℕ} [NeZero k] {Y : Ω → Fin k} (hY : AEMeasurable Y μ)
    (hm₁ : m₁ ≤ MeasurableSpace.comap X inferInstance) :
    μ[fun ω ↦ condProbVec μ X Y (X ω) | m₁] =ᵐ[μ]
      μ[fun ω ↦ oneHotSimplex (Y ω) | m₁] := by
  have hce : μ[fun ω ↦ condProbVec μ X Y (X ω) | m₁] =ᵐ[μ]
      μ[μ[fun ω ↦ oneHotSimplex (Y ω) | MeasurableSpace.comap X inferInstance] | m₁] :=
    condExp_congr_ae (condProbVec_comp_ae_eq_condExp μ hX hY)
  exact hce.trans (condExp_condExp_of_le hm₁ hX.comap_le)

lemma condExp_condProbVec_comap_ae_eq {β : Type*} [MeasurableSpace β]
    (μ : Measure Ω) [IsFiniteMeasure μ] {X : Ω → α} (hX : Measurable X)
    {k : ℕ} [NeZero k] {Y : Ω → Fin k} (hY : AEMeasurable Y μ) {Z : Ω → β}
    (hZX : MeasurableSpace.comap Z inferInstance ≤ MeasurableSpace.comap X inferInstance) :
    μ[fun ω ↦ condProbVec μ X Y (X ω) | MeasurableSpace.comap Z inferInstance] =ᵐ[μ]
      μ[fun ω ↦ oneHotSimplex (Y ω) | MeasurableSpace.comap Z inferInstance] :=
  condExp_condProbVec_ae_eq μ hX hY hZX

end MarginalAndConditionalVectors

section StandardConfidenceAndClassifier

/-- Maximum predicted probability $\max_i z_i$ for standard confidence calibration. -/
noncomputable def standardConfidence {k : ℕ} [NeZero k] (z : EuclideanSpace ℝ (Fin k)) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun i ↦ z i)

/-- Deterministic tie-broken top-class predictor $\arg\max_i z_i$ choosing the smallest
maximizing index. -/
noncomputable def standardClassifier {k : ℕ} [NeZero k] (z : EuclideanSpace ℝ (Fin k)) : Fin k :=
  (Finset.univ.filter (fun i : Fin k ↦ z i = standardConfidence z)).min' <| by
    obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun i : Fin k ↦ z i)
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi.symm⟩⟩

lemma apply_le_standardConfidence {k : ℕ} [NeZero k] (z : EuclideanSpace ℝ (Fin k)) (i : Fin k) :
    z i ≤ standardConfidence z :=
  Finset.le_sup' (fun j : Fin k ↦ z j) (Finset.mem_univ i)

lemma standardConfidence_apply_standardClassifier {k : ℕ} [NeZero k]
    (z : EuclideanSpace ℝ (Fin k)) :
    z (standardClassifier z) = standardConfidence z := by
  have hmem := Finset.min'_mem
    (Finset.univ.filter (fun i : Fin k ↦ z i = standardConfidence z))
    (by
      obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun i : Fin k ↦ z i)
      exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi.symm⟩⟩)
  exact (Finset.mem_filter.mp hmem).2

lemma standardConfidence_mem_Icc {k : ℕ} [NeZero k] {z : EuclideanSpace ℝ (Fin k)}
    (hz : z ∈ simplexSet k) :
    standardConfidence z ∈ Set.Icc (0 : ℝ) 1 := by
  rw [← standardConfidence_apply_standardClassifier z]
  exact (mem_simplexSet_iff.mp hz).mem_Icc (standardClassifier z)

lemma continuous_standardConfidence {k : ℕ} [NeZero k] :
    Continuous (standardConfidence (k := k)) := by
  unfold standardConfidence
  rw [show (fun z : EuclideanSpace ℝ (Fin k) ↦
      Finset.univ.sup' Finset.univ_nonempty (fun i ↦ z i)) =
      fun z ↦ Finset.univ.sup' Finset.univ_nonempty
        (fun i ↦ (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin k) → ℝ) z) by
    ext z
    simp [PiLp.proj_apply]]
  exact Continuous.finset_sup'_apply Finset.univ_nonempty
    fun i _ ↦ (EuclideanSpace.proj i).continuous

@[fun_prop]
lemma measurable_standardConfidence {k : ℕ} [NeZero k] :
    Measurable (standardConfidence (k := k)) :=
  continuous_standardConfidence.measurable

@[fun_prop]
lemma measurable_standardClassifier {k : ℕ} [NeZero k] :
    Measurable (standardClassifier (k := k)) := by
  refine measurable_to_countable' fun i₀ ↦ ?_
  have hpre : standardClassifier ⁻¹' ({i₀} : Set (Fin k)) =
      {z : EuclideanSpace ℝ (Fin k) | z i₀ = standardConfidence z} ∩
        ⋂ j < i₀, {z : EuclideanSpace ℝ (Fin k) | z j ≠ standardConfidence z} := by
    ext z
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_inter_iff, Set.mem_ofPred_eq,
      Set.mem_iInter]
    constructor
    · intro h
      refine ⟨h ▸ standardConfidence_apply_standardClassifier z, fun j hj hEq ↦ ?_⟩
      have hmem : j ∈ Finset.univ.filter (fun i : Fin k ↦ z i = standardConfidence z) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ j, hEq⟩
      have hle : standardClassifier z ≤ j := Finset.min'_le _ j hmem
      exact absurd (h ▸ hle) (not_le_of_gt hj)
    · rintro ⟨hi₀, hlt⟩
      refine le_antisymm ?_ ?_
      · exact Finset.min'_le _ i₀ (Finset.mem_filter.mpr ⟨Finset.mem_univ i₀, hi₀⟩)
      · by_contra! hgt
        exact hlt (standardClassifier z) hgt (standardConfidence_apply_standardClassifier z)
  rw [hpre]
  refine (measurableSet_eq_fun (EuclideanSpace.proj i₀).continuous.measurable
    measurable_standardConfidence).inter ?_
  refine MeasurableSet.iInter fun j ↦ MeasurableSet.iInter fun _ ↦ ?_
  exact (measurableSet_eq_fun (EuclideanSpace.proj j).continuous.measurable
    measurable_standardConfidence).compl

end StandardConfidenceAndClassifier

section CalibrationDefinitions

variable {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]

/-- Full calibration (`\eqref{calcondition}`): $\mathbb{P}(Y \mid g(X) = v) = v$. -/
def IsFullCalibrated (μ : Measure Ω) [IsFiniteMeasure μ] (X : Ω → α)
    {k : ℕ} [NeZero k] (Y : Ω → Fin k) (g : α → EuclideanSpace ℝ (Fin k)) : Prop :=
  ∀ᵐ ω ∂μ, condProbVec μ (fun ω' ↦ g (X ω')) Y (g (X ω)) = g (X ω)

omit [MeasurableSpace α] in
lemma isFullCalibrated_iff_condExp (μ : Measure Ω) [IsFiniteMeasure μ] {X : Ω → α}
    {k : ℕ} [NeZero k] {Y : Ω → Fin k} (hY : AEMeasurable Y μ)
    {g : α → EuclideanSpace ℝ (Fin k)} (hgX : Measurable (fun ω ↦ g (X ω))) :
    IsFullCalibrated μ X Y g ↔
      μ[fun ω ↦ oneHotSimplex (Y ω) | MeasurableSpace.comap (fun ω ↦ g (X ω)) inferInstance] =ᵐ[μ]
        fun ω ↦ g (X ω) := by
  have hcond := condProbVec_comp_ae_eq_condExp μ hgX hY
  constructor <;> intro h
  · exact hcond.symm.trans h
  · exact hcond.trans h

omit [MeasurableSpace α] in
lemma isFullCalibrated_iff_map_ae (μ : Measure Ω) [IsFiniteMeasure μ] {X : Ω → α}
    {k : ℕ} [NeZero k] (Y : Ω → Fin k)
    {g : α → EuclideanSpace ℝ (Fin k)} (hgX : AEMeasurable (fun ω ↦ g (X ω)) μ) :
    IsFullCalibrated μ X Y g ↔
      ∀ᵐ v ∂(μ.map fun ω ↦ g (X ω)), condProbVec μ (fun ω' ↦ g (X ω')) Y v = v := by
  have hset : MeasurableSet
      {v : EuclideanSpace ℝ (Fin k) | condProbVec μ (fun ω' ↦ g (X ω')) Y v = v} :=
    measurableSet_eq_fun (measurable_condProbVec _ _ _) measurable_id
  exact (ae_map_iff hgX hset (p := fun v ↦ condProbVec μ (fun ω' ↦ g (X ω')) Y v = v)).symm

/-- Confidence calibration (`\eqref{confcal}`):
$\mathbb{P}(Y = c(g(X)) \mid h(g(X)) = p) = p$. -/
def IsConfCalibrated (μ : Measure Ω) [IsFiniteMeasure μ] (X : Ω → α)
    {k : ℕ} (Y : Ω → Fin k) (g : α → EuclideanSpace ℝ (Fin k))
    (c : EuclideanSpace ℝ (Fin k) → Fin k) (h : EuclideanSpace ℝ (Fin k) → ℝ) : Prop :=
  ∀ᵐ ω ∂μ,
    (condDistrib (fun ω' ↦ decide (Y ω' = c (g (X ω')))) (fun ω' ↦ h (g (X ω'))) μ
      (h (g (X ω)))).real {true} = h (g (X ω))

/-- Indicator random variable $\mathbf{1}_{Y = c(g(X))}$ valued in $\mathbb{R}$. -/
noncomputable def accuracyIndicator {k : ℕ} (X : Ω → α) (Y : Ω → Fin k)
    (g : α → EuclideanSpace ℝ (Fin k)) (c : EuclideanSpace ℝ (Fin k) → Fin k) (ω : Ω) : ℝ :=
  if Y ω = c (g (X ω)) then 1 else 0

omit [MeasurableSpace Ω] [MeasurableSpace α] in
lemma accuracyIndicator_def {k : ℕ} (X : Ω → α) (Y : Ω → Fin k)
    (g : α → EuclideanSpace ℝ (Fin k)) (c : EuclideanSpace ℝ (Fin k) → Fin k) (ω : Ω) :
    accuracyIndicator X Y g c ω = if Y ω = c (g (X ω)) then 1 else 0 :=
  rfl

omit [MeasurableSpace α] in
@[fun_prop]
lemma measurable_accuracyIndicator {k : ℕ} {X : Ω → α} {Y : Ω → Fin k}
    {g : α → EuclideanSpace ℝ (Fin k)} {c : EuclideanSpace ℝ (Fin k) → Fin k}
    (hY : Measurable Y) (hcX : Measurable (fun ω ↦ c (g (X ω)))) :
    Measurable (accuracyIndicator X Y g c) := by
  unfold accuracyIndicator
  refine Measurable.ite ?_ measurable_const measurable_const
  exact measurableSet_eq_fun hY hcX

omit [MeasurableSpace α] in
lemma integrable_accuracyIndicator {μ : Measure Ω} [IsFiniteMeasure μ] {k : ℕ} {X : Ω → α}
    {Y : Ω → Fin k} {g : α → EuclideanSpace ℝ (Fin k)} {c : EuclideanSpace ℝ (Fin k) → Fin k}
    (hY : Measurable Y) (hcX : Measurable (fun ω ↦ c (g (X ω)))) :
    Integrable (accuracyIndicator X Y g c) μ := by
  refine Integrable.of_bound
    (measurable_accuracyIndicator hY hcX).aestronglyMeasurable 1 (ae_of_all _ fun ω ↦ ?_)
  dsimp [accuracyIndicator]
  split_ifs <;> norm_num

omit [MeasurableSpace α] in
lemma condDistrib_accuracy_ae_eq_condExp (μ : Measure Ω) [IsFiniteMeasure μ] {X : Ω → α}
    {k : ℕ} {Y : Ω → Fin k} (hY : Measurable Y) {g : α → EuclideanSpace ℝ (Fin k)}
    {c : EuclideanSpace ℝ (Fin k) → Fin k} (hcX : Measurable (fun ω ↦ c (g (X ω))))
    {h : EuclideanSpace ℝ (Fin k) → ℝ} (hhX : Measurable (fun ω ↦ h (g (X ω)))) :
    (fun ω ↦ (condDistrib (fun ω' ↦ decide (Y ω' = c (g (X ω'))))
        (fun ω' ↦ h (g (X ω'))) μ (h (g (X ω)))).real {true}) =ᵐ[μ]
      μ[accuracyIndicator X Y g c |
        MeasurableSpace.comap (fun ω' ↦ h (g (X ω'))) inferInstance] := by
  have hdec : Measurable (fun ω' ↦ decide (Y ω' = c (g (X ω')))) := by
    refine measurable_to_countable' fun b ↦ ?_
    cases b
    · convert (measurableSet_eq_fun hY hcX).compl using 1
      ext ω'
      simp
    · convert measurableSet_eq_fun hY hcX using 1
      ext ω'
      simp
  have hcd := condDistrib_ae_eq_condExp (μ := μ) hhX hdec (measurableSet_singleton true)
  refine hcd.trans (condExp_congr_ae (ae_of_all _ fun ω ↦ ?_))
  by_cases heq : Y ω = c (g (X ω)) <;> simp [accuracyIndicator, heq]

omit [MeasurableSpace α] in
lemma isConfCalibrated_iff_condExp (μ : Measure Ω) [IsFiniteMeasure μ] {X : Ω → α}
    {k : ℕ} {Y : Ω → Fin k} (hY : Measurable Y) {g : α → EuclideanSpace ℝ (Fin k)}
    {c : EuclideanSpace ℝ (Fin k) → Fin k} (hcX : Measurable (fun ω ↦ c (g (X ω))))
    {h : EuclideanSpace ℝ (Fin k) → ℝ} (hhX : Measurable (fun ω ↦ h (g (X ω)))) :
    IsConfCalibrated μ X Y g c h ↔
      μ[accuracyIndicator X Y g c | MeasurableSpace.comap (fun ω' ↦ h (g (X ω'))) inferInstance]
        =ᵐ[μ] fun ω ↦ h (g (X ω)) := by
  have hcd := condDistrib_accuracy_ae_eq_condExp μ hY hcX hhX
  constructor <;> intro H
  · exact hcd.symm.trans H
  · exact hcd.trans H

/-- $L^q$ Expected Calibration Error (`\eqref{ecedef}`), raised to power $q$:
$\mathbb{E}[|\mathbb{P}(Y = c(X) \mid h(X)) - h(X)|^q]$. -/
noncomputable def confLqECE (q : ℕ) (μ : Measure Ω) (X : Ω → α) {k : ℕ} (Y : Ω → Fin k)
    (g : α → EuclideanSpace ℝ (Fin k)) (c : EuclideanSpace ℝ (Fin k) → Fin k)
    (h : EuclideanSpace ℝ (Fin k) → ℝ) : ℝ :=
  ∫ ω, |μ[accuracyIndicator X Y g c |
      MeasurableSpace.comap (fun ω' ↦ h (g (X ω'))) inferInstance] ω - h (g (X ω))| ^ q ∂μ

omit [MeasurableSpace α] in
lemma confLqECE_def (q : ℕ) (μ : Measure Ω) (X : Ω → α) {k : ℕ} (Y : Ω → Fin k)
    (g : α → EuclideanSpace ℝ (Fin k)) (c : EuclideanSpace ℝ (Fin k) → Fin k)
    (h : EuclideanSpace ℝ (Fin k) → ℝ) :
    confLqECE q μ X Y g c h =
      ∫ ω, |μ[accuracyIndicator X Y g c |
          MeasurableSpace.comap (fun ω' ↦ h (g (X ω'))) inferInstance] ω - h (g (X ω))| ^ q ∂μ :=
  rfl

/-- $L^1$ Expected Calibration Error (`\eqref{ecedef}`):
$\mathrm{ECE}_\pi(c, h, g) = \mathbb{E}[|\mathbb{P}(Y = c(X) \mid h(X)) - h(X)|]$. -/
noncomputable def ece (μ : Measure Ω) (X : Ω → α) {k : ℕ} (Y : Ω → Fin k)
    (g : α → EuclideanSpace ℝ (Fin k)) (c : EuclideanSpace ℝ (Fin k) → Fin k)
    (h : EuclideanSpace ℝ (Fin k) → ℝ) : ℝ :=
  confLqECE 1 μ X Y g c h

omit [MeasurableSpace α] in
lemma ece_def (μ : Measure Ω) (X : Ω → α) {k : ℕ} (Y : Ω → Fin k)
    (g : α → EuclideanSpace ℝ (Fin k)) (c : EuclideanSpace ℝ (Fin k) → Fin k)
    (h : EuclideanSpace ℝ (Fin k) → ℝ) :
    ece μ X Y g c h = confLqECE 1 μ X Y g c h :=
  rfl

omit [MeasurableSpace α] in
lemma confLqECE_eq_integral_condDistrib (q : ℕ) (μ : Measure Ω) [IsFiniteMeasure μ]
    {X : Ω → α} {k : ℕ} {Y : Ω → Fin k} (hY : Measurable Y)
    {g : α → EuclideanSpace ℝ (Fin k)} {c : EuclideanSpace ℝ (Fin k) → Fin k}
    (hcX : Measurable (fun ω ↦ c (g (X ω)))) {h : EuclideanSpace ℝ (Fin k) → ℝ}
    (hhX : Measurable (fun ω ↦ h (g (X ω)))) :
    confLqECE q μ X Y g c h =
      ∫ ω, |(condDistrib (fun ω' ↦ decide (Y ω' = c (g (X ω'))))
        (fun ω' ↦ h (g (X ω'))) μ (h (g (X ω)))).real {true} - h (g (X ω))| ^ q ∂μ := by
  refine integral_congr_ae ?_
  filter_upwards [condDistrib_accuracy_ae_eq_condExp μ hY hcX hhX] with ω hω
  rw [hω]

/-- Full multi-class $L^q$ Expected Calibration Error (raised to power $q$, Proposition `lpece`):
$\mathbb{E}[\|\mathbb{E}[e_Y \mid g(X)] - g(X)\|_q^q]$. -/
noncomputable def fullLqECE (q : ℕ) (μ : Measure Ω) (X : Ω → α) {k : ℕ} (Y : Ω → Fin k)
    (g : α → EuclideanSpace ℝ (Fin k)) : ℝ :=
  ∫ ω, ∑ i : Fin k,
    |μ[fun ω' ↦ oneHotSimplex (Y ω') |
      MeasurableSpace.comap (fun ω' ↦ g (X ω')) inferInstance] ω i - g (X ω) i| ^ q ∂μ

omit [MeasurableSpace α] in
lemma fullLqECE_def (q : ℕ) (μ : Measure Ω) (X : Ω → α) {k : ℕ} (Y : Ω → Fin k)
    (g : α → EuclideanSpace ℝ (Fin k)) :
    fullLqECE q μ X Y g =
      ∫ ω, ∑ i : Fin k,
        |μ[fun ω' ↦ oneHotSimplex (Y ω') |
          MeasurableSpace.comap (fun ω' ↦ g (X ω')) inferInstance] ω i - g (X ω) i| ^ q ∂μ :=
  rfl

omit [MeasurableSpace α] in
lemma fullLqECE_two_eq_bregmanDivergence (μ : Measure Ω) (X : Ω → α) {k : ℕ} (Y : Ω → Fin k)
    (g : α → EuclideanSpace ℝ (Fin k)) :
    fullLqECE 2 μ X Y g =
      ∫ ω, bregmanDivergence (fun z : EuclideanSpace ℝ (Fin k) ↦ ‖z‖ ^ 2)
        (μ[fun ω' ↦ oneHotSimplex (Y ω') |
          MeasurableSpace.comap (fun ω' ↦ g (X ω')) inferInstance] ω)
        (g (X ω)) ∂μ := by
  refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
  dsimp only
  conv_rhs =>
    rw [show (fun z : EuclideanSpace ℝ (Fin k) ↦ ‖z‖ ^ 2) =
      fun z ↦ 2 * ((1 / 2 : ℝ) * ‖z‖ ^ 2) by ext z; ring]
  rw [bregmanDivergence_const_mul, bregmanDivergence_half_norm_sq,
    EuclideanSpace.real_norm_sq_eq]
  simp_rw [PiLp.sub_apply, sq_abs]
  rw [← mul_assoc, mul_one_div_cancel (by norm_num : (2 : ℝ) ≠ 0), one_mul]

end CalibrationDefinitions

section ProperScoringRules

/-- A real-valued scoring rule `S : Δ^{k-1} × Δ^{k-1} → ℝ` is proper on `simplexSet k` if
$S(u, u) \ge S(u, v)$ for all $u, v \in \Delta^{k-1}$. -/
def IsProperScoringRule (k : ℕ) (S : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin k) → ℝ) :
    Prop :=
  ∀ u ∈ simplexSet k, ∀ v ∈ simplexSet k, S u v ≤ S u u

/-- A scoring rule `S` is strictly proper on `simplexSet k` if it is proper and $S(u, v) = S(u, u)$
implies $v = u$ for $u, v \in \Delta^{k-1}$. -/
def IsStrictlyProperScoringRule (k : ℕ)
    (S : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin k) → ℝ) : Prop :=
  IsProperScoringRule k S ∧ ∀ u ∈ simplexSet k, ∀ v ∈ simplexSet k, S u v = S u u → v = u

/-- Divergence $d_S(u, v) = S(u, u) - S(u, v)$ associated with a scoring rule $S$. -/
def scoreDivergence {k : ℕ} (S : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin k) → ℝ)
    (u v : EuclideanSpace ℝ (Fin k)) : ℝ :=
  S u u - S u v

lemma scoreDivergence_nonneg {k : ℕ}
    {S : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin k) → ℝ}
    (hS : IsProperScoringRule k S) {u v : EuclideanSpace ℝ (Fin k)}
    (hu : u ∈ simplexSet k) (hv : v ∈ simplexSet k) :
    0 ≤ scoreDivergence S u v :=
  sub_nonneg.mpr (hS u hu v hv)

lemma scoreDivergence_eq_zero_iff {k : ℕ}
    {S : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin k) → ℝ}
    (hS : IsStrictlyProperScoringRule k S) {u v : EuclideanSpace ℝ (Fin k)}
    (hu : u ∈ simplexSet k) (hv : v ∈ simplexSet k) :
    scoreDivergence S u v = 0 ↔ v = u :=
  ⟨fun h ↦ hS.2 u hu v hv (sub_eq_zero.mp h).symm, fun h ↦ by simp [scoreDivergence, h]⟩

end ProperScoringRules

section TrivialCalibration

variable {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]

omit [MeasurableSpace α] in
/-- The constant marginal predictor $g(x) = \pi_Y$ is always fully calibrated. -/
theorem constPredictor_isFullCalibrated (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : Ω → α) {k : ℕ} [NeZero k] {Y : Ω → Fin k} (hY : AEMeasurable Y μ) :
    IsFullCalibrated μ X Y (fun _ ↦ marginalVec μ Y) := by
  have hm_const : MeasurableSpace.comap (fun ω : Ω ↦ (fun _ : α ↦ marginalVec μ Y) (X ω))
      inferInstance = ⊥ :=
    MeasurableSpace.comap_const (marginalVec μ Y)
  rw [isFullCalibrated_iff_condExp μ hY (g := fun _ : α ↦ marginalVec μ Y) measurable_const,
    hm_const, condExp_bot, integral_oneHotSimplex_eq_marginalVec μ hY]

/-- Mean Replacement Recalibration (MRR) confidence function $h(z) = \mathbb{P}(Y = c(g(X)))$. -/
noncomputable def mrrConfidence (μ : Measure Ω) {k : ℕ} (X : Ω → α) (Y : Ω → Fin k)
    (g : α → EuclideanSpace ℝ (Fin k)) (c : EuclideanSpace ℝ (Fin k) → Fin k) :
    EuclideanSpace ℝ (Fin k) → ℝ :=
  fun _ ↦ μ.real {ω | Y ω = c (g (X ω))}

omit [MeasurableSpace α] in
/-- MRR achieves exact confidence calibration (`\eqref{trivialcal}`). -/
theorem mrr_isConfCalibrated (μ : Measure Ω) [IsProbabilityMeasure μ] {X : Ω → α}
    {k : ℕ} {Y : Ω → Fin k} (hY : Measurable Y) {g : α → EuclideanSpace ℝ (Fin k)}
    {c : EuclideanSpace ℝ (Fin k) → Fin k} (hcX : Measurable (fun ω ↦ c (g (X ω)))) :
    IsConfCalibrated μ X Y g c (mrrConfidence μ X Y g c) := by
  rw [isConfCalibrated_iff_condExp μ hY hcX measurable_const]
  have hcomap : MeasurableSpace.comap (fun ω ↦ mrrConfidence μ X Y g c (g (X ω))) inferInstance =
      ⊥ :=
    MeasurableSpace.comap_const (μ.real {ω | Y ω = c (g (X ω))})
  rw [hcomap, condExp_bot]
  have hint : ∫ ω, accuracyIndicator X Y g c ω ∂μ = μ.real {ω | Y ω = c (g (X ω))} := by
    have heq : accuracyIndicator X Y g c =
        {ω | Y ω = c (g (X ω))}.indicator (1 : Ω → ℝ) := by
      ext ω
      by_cases h : Y ω = c (g (X ω)) <;> simp [accuracyIndicator, h]
    rw [heq, integral_indicator_one (measurableSet_eq_fun hY hcX)]
  rw [hint]
  rfl

omit [MeasurableSpace α] in
/-- MRR has zero Expected Calibration Error (`\eqref{trivialcal}`). -/
theorem mrr_ece_eq_zero (μ : Measure Ω) [IsProbabilityMeasure μ] {X : Ω → α}
    {k : ℕ} {Y : Ω → Fin k} (hY : Measurable Y) {g : α → EuclideanSpace ℝ (Fin k)}
    {c : EuclideanSpace ℝ (Fin k) → Fin k} (hcX : Measurable (fun ω ↦ c (g (X ω)))) :
    ece μ X Y g c (mrrConfidence μ X Y g c) = 0 := by
  unfold ece confLqECE
  have hcal := (isConfCalibrated_iff_condExp μ hY hcX measurable_const).mp
    (mrr_isConfCalibrated μ hY hcX)
  refine integral_eq_zero_of_ae ?_
  filter_upwards [hcal] with ω hω
  simp [hω]

/-- Simplex embedding of an MRR predictor (Section 3): predicted class gets confidence $p$,
and every other class gets $(1 - p)/(k - 1)$. -/
noncomputable def mrrSimplexPredictor {k : ℕ} (c : EuclideanSpace ℝ (Fin k) → Fin k)
    (p : ℝ) (z : EuclideanSpace ℝ (Fin k)) : EuclideanSpace ℝ (Fin k) :=
  WithLp.toLp 2 (fun i : Fin k ↦ if i = c z then p else (1 - p) / ((k : ℝ) - 1))

lemma mrrSimplexPredictor_mem_simplexSet {k : ℕ} (hk : 2 ≤ k)
    (c : EuclideanSpace ℝ (Fin k) → Fin k) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (z : EuclideanSpace ℝ (Fin k)) :
    mrrSimplexPredictor c p z ∈ simplexSet k := by
  rw [mem_simplexSet_iff, isProbDist_iff]
  have hk_pos : (0 : ℝ) < (k : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    linarith
  refine ⟨fun i ↦ ?_, ?_⟩
  · by_cases hi : i = c z
    · simpa [mrrSimplexPredictor, hi] using hp0
    · simp only [mrrSimplexPredictor, hi, ↓reduceIte]
      exact div_nonneg (sub_nonneg.mpr hp1) hk_pos.le
  · have hsum : ∑ i : Fin k, (if i = c z then p else (1 - p) / ((k : ℝ) - 1)) =
        p + ((k : ℝ) - 1) * ((1 - p) / ((k : ℝ) - 1)) := by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (c z))]
      simp only [↓reduceIte]
      congr 1
      have hcongr : ∑ x ∈ Finset.univ.erase (c z),
          (if x = c z then p else (1 - p) / ((k : ℝ) - 1)) =
          ∑ _x ∈ Finset.univ.erase (c z), (1 - p) / ((k : ℝ) - 1) :=
        Finset.sum_congr rfl fun x hx ↦
          ite_eq_right_iff.mpr fun h ↦ absurd h (Finset.mem_erase.mp hx).1
      rw [hcongr, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ (c z)),
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_sub (by omega), Nat.cast_one]
    simp only [mrrSimplexPredictor]
    rw [hsum, mul_div_cancel₀ _ hk_pos.ne']
    ring

end TrivialCalibration

end Papers.arxiv_2406_04068
