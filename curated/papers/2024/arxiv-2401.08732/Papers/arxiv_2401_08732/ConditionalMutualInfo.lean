module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Linfeng Ye, Shayan Mohajer Hamidi, Renhao
   Tan, En-Hui Yang, "Bayes Conditional Distribution Estimation for Knowledge Distillation Based
   on Conditional Mutual Information", arXiv:2401.08732 (v1), https://arxiv.org/abs/2401.08732v1.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.KullbackLeibler.ConditionalMutualInformation
public import Mathlib.Probability.ConditionalProbability
public import Papers.arxiv_2401_08732.Defs

import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import TauCeti.InformationTheory.KullbackLeibler.ChainRule
import TauCeti.InformationTheory.KullbackLeibler.Finite

/-!
# Population Conditional Mutual Information, Class Centroids, and Cluster Concentration

Population conditional mutual information (CMI) identities, label-conditioned output centroids,
fiberwise and total CMI bridges between `InformationTheory.mutualInfoRV` /
`InformationTheory.condMutualInfoRV` / `InformationTheory.condMutualInfoRVReal` and `modelCMI`,
and per-class and global cluster-concentration characterizations for `arXiv:2401.08732v1`.
All results hold under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2401_08732.classCentroid_nonneg`,
  `Papers.arxiv_2401_08732.sum_classCentroid_eq_one`,
  `Papers.arxiv_2401_08732.classCentroidSimplex`,
  `Papers.arxiv_2401_08732.ae_weights_eq_zero_of_classCentroid_eq_zero`,
  `Papers.arxiv_2401_08732.integrable_discreteKLDiv_classCentroid`.
* `Papers.arxiv_2401_08732.condProb_modelPredictedRV_given_label_eq_classCentroid`,
  `Papers.arxiv_2401_08732.cond_modelPredictedRV_given_label_real_eq_classCentroid`.
* `Papers.arxiv_2401_08732.condEntropyRVReal_modelInputRV_modelTrueLabelRV`,
  `Papers.arxiv_2401_08732.condMutualInfoRVReal_eq_condEntropyReal_sub`,
  `Papers.arxiv_2401_08732.condMutualInfoRVReal_le_iff_condEntropyRVReal_le`.
* `Papers.arxiv_2401_08732.classConditionalCMI`,
  `Papers.arxiv_2401_08732.modelCMI_eq_sum_classConditionalCMI`,
  `Papers.arxiv_2401_08732.classConditionalCMI_nonneg`,
  `Papers.arxiv_2401_08732.classConditionalCMI_eq_zero_iff`,
  `Papers.arxiv_2401_08732.mutualInfoRV_cond_label_eq_classConditionalCMI`,
  `Papers.arxiv_2401_08732.toReal_mutualInfoRV_cond_label_eq_classConditionalCMI`.
* `Papers.arxiv_2401_08732.condMutualInfoRV_modelPredictionLaw`,
  `Papers.arxiv_2401_08732.toReal_condMutualInfoRV_modelPredictionLaw`,
  `Papers.arxiv_2401_08732.condMutualInfoRVReal_modelPredictionLaw`,
  `Papers.arxiv_2401_08732.modelCMI_nonneg`,
  `Papers.arxiv_2401_08732.modelCMI_le_log_card`,
  `Papers.arxiv_2401_08732.modelCMI_eq_zero_iff`.

## Source correspondence

In `main.tex` (`arXiv:2401.08732v1`):
* Section 4.1 (`main.tex:224-228`): `condEntropyRVReal_modelInputRV_modelTrueLabelRV`,
  `condMutualInfoRVReal_eq_condEntropyReal_sub`, `condMutualInfoRVReal_le_iff_condEntropyRVReal_le`.
* Section 4.2, and `\label{eq:CMI}` (`main.tex:234-248`):
  `condProb_modelPredictedRV_given_label_eq_classCentroid`,
  `cond_modelPredictedRV_given_label_real_eq_classCentroid`,
  `classConditionalCMI`, `mutualInfoRV_cond_label_eq_classConditionalCMI`,
  `toReal_mutualInfoRV_cond_label_eq_classConditionalCMI`, `modelCMI_eq_sum_classConditionalCMI`,
  `condMutualInfoRV_modelPredictionLaw`, `toReal_condMutualInfoRV_modelPredictionLaw`,
  `condMutualInfoRVReal_modelPredictionLaw`.
* Appendix A.4.1 (`main.tex:650-655`): `classConditionalCMI_nonneg`,
  `classConditionalCMI_eq_zero_iff`, `modelCMI_nonneg`, `modelCMI_le_log_card`,
  `modelCMI_eq_zero_iff`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2401_08732

open Convexity Filter InformationTheory MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal

section PrivateHelpers

private lemma integrable_sum_finset {α ι : Type*} [MeasurableSpace α] (s : Finset ι)
    {μ : Measure α} {g : ι → α → ℝ} (hg : ∀ i ∈ s, Integrable (g i) μ) :
    Integrable (fun x ↦ ∑ i ∈ s, g i x) μ := by
  classical
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s _ ih =>
    simp_rw [Finset.sum_cons]
    exact (hg a (Finset.mem_cons_self a s)).add (ih fun i hi ↦ hg i (Finset.mem_cons_of_mem hi))

private lemma integral_sum_finset {α ι : Type*} [MeasurableSpace α] (s : Finset ι)
    {μ : Measure α} (g : ι → α → ℝ) (hg : ∀ i ∈ s, Integrable (g i) μ) :
    ∫ x, (∑ i ∈ s, g i x) ∂μ = ∑ i ∈ s, ∫ x, g i x ∂μ := by
  classical
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s _ ih =>
    simp_rw [Finset.sum_cons]
    rw [integral_add (hg a (Finset.mem_cons_self a s))
      (integrable_sum_finset s fun i hi ↦ hg i (Finset.mem_cons_of_mem hi)),
      ih fun i hi ↦ hg i (Finset.mem_cons_of_mem hi)]

private lemma ae_iff_forall_fiber {𝒳 L : Type*} [MeasurableSpace 𝒳] [Countable L]
    [MeasurableSpace L] (ρ : Measure (𝒳 × L)) {p : 𝒳 × L → Prop} :
    (∀ᵐ z ∂ρ, p z) ↔ ∀ y : L, ∀ᵐ z ∂(ρ.restrict (Prod.snd ⁻¹' ({y} : Set L))), p z := by
  have huniv : (Set.univ : Set (𝒳 × L)) = ⋃ y : L, Prod.snd ⁻¹' ({y} : Set L) := by ext z; simp
  conv_lhs => rw [← Measure.restrict_univ (μ := ρ), huniv]
  exact ae_restrict_iUnion_iff _ _

private lemma restrict_snd_eq_zero {𝒳 L : Type*} [MeasurableSpace 𝒳] [MeasurableSpace L]
    [MeasurableSingletonClass L] (ρ : Measure (𝒳 × L)) {y : L} (hy : ρ.snd {y} = 0) :
    ρ.restrict (Prod.snd ⁻¹' ({y} : Set L)) = 0 :=
  Measure.restrict_eq_zero.2 (by rwa [← Measure.snd_apply (measurableSet_singleton y)])

private lemma snd_real_ne_zero {𝒳 L : Type*} [MeasurableSpace 𝒳] [MeasurableSpace L]
    (ρ : Measure (𝒳 × L)) [IsFiniteMeasure ρ] {y : L} (hy : ρ.snd {y} ≠ 0) :
    ρ.snd.real {y} ≠ 0 := by
  rw [Measure.real]; exact ENNReal.toReal_ne_zero.2 ⟨hy, measure_ne_top _ _⟩

private lemma univ_eq_biUnion_snd {𝒳 L : Type*} [Fintype L] :
    (Set.univ : Set (𝒳 × L)) =
      ⋃ y ∈ (Finset.univ : Finset L), (Prod.snd ⁻¹' ({y} : Set L) : Set (𝒳 × L)) := by
  ext z; simp

private lemma pairwiseDisjoint_snd {𝒳 L : Type*} [Fintype L] :
    PairwiseDisjoint (Finset.univ : Finset L)
      (fun y : L ↦ (Prod.snd ⁻¹' ({y} : Set L) : Set (𝒳 × L))) :=
  fun _ _ _ _ hne ↦ Disjoint.preimage Prod.snd (disjoint_singleton.2 hne)

end PrivateHelpers

section ClassCentroidsAndIntegrability

variable {𝒳 L : Type*} [MeasurableSpace 𝒳] [MeasurableSpace L]

private lemma integrable_weights_fst (ρ : Measure (𝒳 × L)) [IsFiniteMeasure ρ]
    {f : 𝒳 → StdSimplex ℝ L} (hf : ∀ c : L, Measurable fun x ↦ (f x).weights c) (c : L) :
    Integrable (fun z : 𝒳 × L ↦ (f z.1).weights c) ρ := by
  refine Integrable.mono' (integrable_const (1 : ℝ))
    ((hf c).comp measurable_fst).aestronglyMeasurable (Filter.Eventually.of_forall fun z ↦ ?_)
  rw [Real.norm_of_nonneg ((f z.1).weights_nonneg c)]; exact (f z.1).weights_apply_le_one c

/-- Every coordinate of `classCentroid ρ f y` is nonnegative. -/
theorem classCentroid_nonneg [MeasurableSingletonClass L] (ρ : Measure (𝒳 × L))
    (f : 𝒳 → StdSimplex ℝ L) (y c : L) : 0 ≤ classCentroid ρ f y c := by
  by_cases hy : ρ.snd {y} = 0
  · rw [classCentroid_apply_of_eq_zero ρ f hy]
  · rw [classCentroid_apply_of_ne_zero ρ f hy]
    exact div_nonneg (setIntegral_nonneg (measurable_snd (measurableSet_singleton y))
      fun z _ ↦ (f z.1).weights_nonneg c) measureReal_nonneg

/-- Whenever `ρ.snd {y} ≠ 0`, the coordinates of `classCentroid ρ f y` sum to `1`. -/
theorem sum_classCentroid_eq_one [Fintype L] [MeasurableSingletonClass L]
    (ρ : Measure (𝒳 × L)) [IsFiniteMeasure ρ] {f : 𝒳 → StdSimplex ℝ L}
    (hf : ∀ c : L, Measurable fun x ↦ (f x).weights c) {y : L} (hy : ρ.snd {y} ≠ 0) :
    ∑ c : L, classCentroid ρ f y c = 1 := by
  simp_rw [classCentroid_apply_of_ne_zero ρ f hy]
  rw [← Finset.sum_div, ← integral_sum_finset Finset.univ (fun c (z : 𝒳 × L) ↦ (f z.1).weights c)
    fun c _ ↦ (integrable_weights_fst ρ hf c).integrableOn]
  simp_rw [(f _).total_of_fintype]
  rw [setIntegral_const, smul_eq_mul, mul_one,
    show ρ.real (Prod.snd ⁻¹' ({y} : Set L)) = ρ.snd.real {y} by
      rw [Measure.real, Measure.real, Measure.snd_apply (measurableSet_singleton y)]]
  exact div_self (snd_real_ne_zero ρ hy)

/-- Population class-conditional output centroid $Q^y \in \Delta^L$ packaged in `StdSimplex ℝ L`
whenever `ρ.snd {y} ≠ 0`. -/
def classCentroidSimplex [Fintype L] [MeasurableSingletonClass L] (ρ : Measure (𝒳 × L))
    [IsFiniteMeasure ρ] (f : 𝒳 → StdSimplex ℝ L)
    (hf : ∀ c : L, Measurable fun x ↦ (f x).weights c) (y : L) (hy : ρ.snd {y} ≠ 0) :
    StdSimplex ℝ L where
  weights := Finsupp.equivFunOnFinite.symm (classCentroid ρ f y)
  nonneg c := by simpa using classCentroid_nonneg ρ f y c
  total := by rw [Finsupp.sum_fintype _ _ (by simp)]; simpa using sum_classCentroid_eq_one ρ hf hy

@[simp, grind =]
lemma weights_classCentroidSimplex_apply [Fintype L] [MeasurableSingletonClass L]
    (ρ : Measure (𝒳 × L)) [IsFiniteMeasure ρ] (f : 𝒳 → StdSimplex ℝ L)
    (hf : ∀ c : L, Measurable fun x ↦ (f x).weights c) (y : L) (hy : ρ.snd {y} ≠ 0) (c : L) :
    (classCentroidSimplex ρ f hf y hy).weights c = classCentroid ρ f y c := by
  simp [classCentroidSimplex]

private lemma weights_classCentroidSimplex [Fintype L] [MeasurableSingletonClass L]
    (ρ : Measure (𝒳 × L)) [IsFiniteMeasure ρ] (f : 𝒳 → StdSimplex ℝ L)
    (hf : ∀ c : L, Measurable fun x ↦ (f x).weights c) (y : L) (hy : ρ.snd {y} ≠ 0) :
    ⇑(classCentroidSimplex ρ f hf y hy).weights = classCentroid ρ f y := by
  ext c; exact weights_classCentroidSimplex_apply ρ f hf y hy c

/-- Almost-everywhere support domination on each class fiber: if `classCentroid ρ f y c = 0`, then
`(f z.1).weights c = 0` for `ρ`-a.e. `z` in `Prod.snd ⁻¹' {y}`. -/
theorem ae_weights_eq_zero_of_classCentroid_eq_zero [MeasurableSingletonClass L]
    (ρ : Measure (𝒳 × L)) [IsFiniteMeasure ρ] {f : 𝒳 → StdSimplex ℝ L}
    (hf : ∀ c : L, Measurable fun x ↦ (f x).weights c) (y c : L)
    (hc : classCentroid ρ f y c = 0) :
    ∀ᵐ z ∂(ρ.restrict (Prod.snd ⁻¹' ({y} : Set L))), (f z.1).weights c = 0 := by
  by_cases hy : ρ.snd {y} = 0
  · simp [restrict_snd_eq_zero ρ hy]
  · rw [classCentroid_apply_of_ne_zero ρ f hy] at hc
    exact (setIntegral_eq_zero_iff_of_nonneg_ae
      (Filter.Eventually.of_forall fun z : 𝒳 × L ↦ (f z.1).weights_nonneg c)
      (integrable_weights_fst ρ hf c).integrableOn).1
      ((div_eq_zero_iff.1 hc).resolve_right (snd_real_ne_zero ρ hy))

private lemma ae_all_support_classCentroid_fiber [Countable L] [MeasurableSingletonClass L]
    (ρ : Measure (𝒳 × L)) [IsFiniteMeasure ρ] {f : 𝒳 → StdSimplex ℝ L}
    (hf : ∀ c : L, Measurable fun x ↦ (f x).weights c) (y : L) :
    ∀ᵐ z ∂(ρ.restrict (Prod.snd ⁻¹' ({y} : Set L))),
      ∀ c : L, classCentroid ρ f y c = 0 → (f z.1).weights c = 0 := by
  rw [ae_all_iff]; intro c
  by_cases hc : classCentroid ρ f y c = 0
  · filter_upwards [ae_weights_eq_zero_of_classCentroid_eq_zero ρ hf y c hc] with z hz _
    exact hz
  · exact Filter.Eventually.of_forall fun _ h ↦ absurd h hc

private lemma abs_mul_log_div_le {u : ℝ} (hu₀ : 0 ≤ u) (hu₁ : u ≤ 1) (v : ℝ) :
    |u * Real.log (u / v)| ≤ 1 + |Real.log v| := by
  by_cases hu : u = 0
  · simp only [hu, zero_mul, abs_zero]; positivity
  · by_cases hv : v = 0
    · simp [hv]
    · have hu_pos : 0 < u := lt_of_le_of_ne hu₀ (Ne.symm hu)
      rw [Real.log_div hu hv, mul_sub]
      have h1 : |u * Real.log u| ≤ 1 := by
        have hinv := Real.log_le_sub_one_of_pos (inv_pos.2 hu_pos)
        rw [Real.log_inv] at hinv
        have hmul := mul_le_mul_of_nonneg_left hinv hu_pos.le
        have hsimp : u * (u⁻¹ - 1) = 1 - u := by field_simp [hu]
        rw [abs_of_nonpos
          (mul_nonpos_of_nonneg_of_nonpos hu_pos.le (Real.log_nonpos hu_pos.le hu₁))]
        linarith
      have h2 : |u * Real.log v| ≤ |Real.log v| := by
        rw [abs_mul, abs_of_pos hu_pos]; exact mul_le_of_le_one_left (abs_nonneg _) hu₁
      exact (abs_sub _ _).trans (add_le_add h1 h2)

/-- Pointwise KL divergence $\mathrm{KL}(P_X \Vert Q^Y)$ to the population class centroid is
automatically Bochner integrable under any finite measure `ρ` when `L` is finite. -/
theorem integrable_discreteKLDiv_classCentroid [Fintype L] [MeasurableSingletonClass L]
    (ρ : Measure (𝒳 × L)) [IsFiniteMeasure ρ] {f : 𝒳 → StdSimplex ℝ L}
    (hf : ∀ c : L, Measurable fun x ↦ (f x).weights c) :
    Integrable (fun z : 𝒳 × L ↦ discreteKLDiv (f z.1).weights (classCentroid ρ f z.2)) ρ := by
  let M : ℝ := ∑ c : L, (1 + ∑ y : L, |Real.log (classCentroid ρ f y c)|)
  have hmeas : Measurable fun z : 𝒳 × L ↦
      discreteKLDiv (f z.1).weights (classCentroid ρ f z.2) := by
    simp_rw [discreteKLDiv_eq_sum]
    refine Finset.measurable_sum _ fun c _ ↦ ((hf c).comp measurable_fst).mul
      (Real.measurable_log.comp (((hf c).comp measurable_fst).div ?_))
    exact (Measurable.of_discrete (f := fun y : L ↦ classCentroid ρ f y c)).comp measurable_snd
  refine Integrable.mono' (integrable_const M) hmeas.aestronglyMeasurable
    (Filter.Eventually.of_forall fun z ↦ ?_)
  rw [Real.norm_eq_abs, discreteKLDiv_eq_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun c _ ↦ ?_)
  refine (abs_mul_log_div_le ((f z.1).weights_nonneg c) ((f z.1).weights_apply_le_one c) _).trans ?_
  gcongr
  exact Finset.single_le_sum (fun y _ ↦ abs_nonneg (Real.log (classCentroid ρ f y c)))
    (Finset.mem_univ z.2)

end ClassCentroidsAndIntegrability

section PopulationCMIBridges

variable {𝒳 L : Type*} [MeasurableSpace 𝒳] [Fintype L] [MeasurableSpace L]

private lemma modelPredictionLaw_trueLabel_singleton [MeasurableSingletonClass L]
    (ρ : Measure (𝒳 × L)) [IsFiniteMeasure ρ] (f : 𝒳 → StdSimplex ℝ L)
    (hf : ∀ c : L, Measurable fun x ↦ (f x).weights c) (y : L) :
    modelPredictionLaw ρ f hf (modelTrueLabelRV ⁻¹' {y}) = ρ.snd {y} := by
  have hpre : (modelTrueLabelRV ⁻¹' ({y} : Set L) : Set ((𝒳 × L) × L)) =
      Prod.fst ⁻¹' (Prod.snd ⁻¹' ({y} : Set L)) := by ext ω; simp
  rw [hpre, ← Measure.map_apply measurable_fst (measurable_snd (measurableSet_singleton y)),
    ← Measure.fst, fst_modelPredictionLaw, Measure.snd_apply (measurableSet_singleton y)]

private lemma modelPredictionLaw_trueLabel_inter_inputPredicted [MeasurableSingletonClass L]
    (ρ : Measure (𝒳 × L)) [IsFiniteMeasure ρ] (f : 𝒳 → StdSimplex ℝ L)
    (hf : ∀ c : L, Measurable fun x ↦ (f x).weights c) (y : L)
    {E : Set (𝒳 × L)} (hE : MeasurableSet E) :
    modelPredictionLaw ρ f hf
        (modelTrueLabelRV ⁻¹' {y} ∩ (fun ω ↦ (modelInputRV ω, modelPredictedRV ω)) ⁻¹' E) =
      ∫⁻ z in Prod.snd ⁻¹' ({y} : Set L),
        classifierKernel f hf z.1 (Prod.mk z.1 ⁻¹' E) ∂ρ := by
  let S : Set ((𝒳 × L) × L) :=
    modelTrueLabelRV ⁻¹' {y} ∩ (fun ω ↦ (modelInputRV ω, modelPredictedRV ω)) ⁻¹' E
  have hS : MeasurableSet S := (measurable_modelTrueLabelRV (measurableSet_singleton y)).inter
    ((measurable_modelInputRV.prodMk measurable_modelPredictedRV) hE)
  rw [modelPredictionLaw_def, Measure.compProd_apply hS,
    ← lintegral_indicator (measurable_snd (measurableSet_singleton y))]
  refine lintegral_congr fun z ↦ ?_
  by_cases hz : z.2 = y
  · have hp : Prod.mk z ⁻¹' S = Prod.mk z.1 ⁻¹' E := by ext c; simp [S, hz]
    simp [mem_preimage, mem_singleton_iff, hz, hp]
  · have hp : Prod.mk z ⁻¹' S = ∅ := by ext c; simp [S, hz]
    simp [mem_preimage, mem_singleton_iff, hz, hp]

/-- Label-conditioned output probability identity: under `P := modelPredictionLaw ρ f hf`, the
conditional probability $\mathbb{P}(\hat{Y} = c \mid Y = y)$ equals the population class centroid
$Q^y[c] = \mathbb{E}[P_X[c] \mid Y = y]$. -/
theorem condProb_modelPredictedRV_given_label_eq_classCentroid [MeasurableSingletonClass L]
    (ρ : Measure (𝒳 × L)) [IsFiniteMeasure ρ] {f : 𝒳 → StdSimplex ℝ L}
    (hf : ∀ c : L, Measurable fun x ↦ (f x).weights c) {y : L} (hy : ρ.snd {y} ≠ 0) (c : L) :
    (modelPredictionLaw ρ f hf).real (modelPredictedRV ⁻¹' {c} ∩ modelTrueLabelRV ⁻¹' {y}) /
        (modelPredictionLaw ρ f hf).real (modelTrueLabelRV ⁻¹' {y}) =
      classCentroid ρ f y c := by
  have hev : (modelPredictedRV ⁻¹' ({c} : Set L) ∩ modelTrueLabelRV ⁻¹' ({y} : Set L) :
      Set ((𝒳 × L) × L)) = modelTrueLabelRV ⁻¹' {y} ∩
        (fun ω ↦ (modelInputRV ω, modelPredictedRV ω)) ⁻¹' (Set.univ ×ˢ {c}) := by
    ext ω; simp [and_comm]
  have hnum : modelPredictionLaw ρ f hf (modelPredictedRV ⁻¹' {c} ∩ modelTrueLabelRV ⁻¹' {y}) =
      ENNReal.ofReal (∫ z in Prod.snd ⁻¹' ({y} : Set L), (f z.1).weights c ∂ρ) := by
    rw [hev, modelPredictionLaw_trueLabel_inter_inputPredicted ρ f hf y
      (MeasurableSet.univ.prod (measurableSet_singleton c)),
      ofReal_integral_eq_lintegral_ofReal (integrable_weights_fst ρ hf c).integrableOn
        (Filter.Eventually.of_forall fun z ↦ (f z.1).weights_nonneg c)]
    exact lintegral_congr fun z ↦ by simp [mk_preimage_prod_right (mem_univ z.1)]
  rw [Measure.real, hnum, ENNReal.toReal_ofReal
      (setIntegral_nonneg (measurable_snd (measurableSet_singleton y))
        fun z _ ↦ (f z.1).weights_nonneg c),
    Measure.real, modelPredictionLaw_trueLabel_singleton ρ f hf y, ← Measure.real,
    classCentroid_apply_of_ne_zero ρ f hy c]

/-- Conditional-measure form of the label-conditioned output probability identity:
$P_{\hat{Y} \mid Y}(\hat{Y} = c \mid Y = y) = Q^y[c]$ under `ProbabilityTheory.cond`. -/
theorem cond_modelPredictedRV_given_label_real_eq_classCentroid [MeasurableSingletonClass L]
    (ρ : Measure (𝒳 × L)) [IsFiniteMeasure ρ] {f : 𝒳 → StdSimplex ℝ L}
    (hf : ∀ c : L, Measurable fun x ↦ (f x).weights c) {y : L} (hy : ρ.snd {y} ≠ 0) (c : L) :
    ((modelPredictionLaw ρ f hf)[|modelTrueLabelRV ⁻¹' {y}]).real (modelPredictedRV ⁻¹' {c}) =
      classCentroid ρ f y c := by
  rw [Measure.real, ProbabilityTheory.cond_apply
      (measurable_modelTrueLabelRV (measurableSet_singleton y)),
    Set.inter_comm, ENNReal.toReal_mul, ENNReal.toReal_inv, ← div_eq_inv_mul, ← Measure.real,
    ← Measure.real, condProb_modelPredictedRV_given_label_eq_classCentroid ρ hf hy c]

/-- Conditional entropy $H(X \mid Y)$ under `modelPredictionLaw ρ f hf` equals `condEntropyReal ρ`
and is independent of the classifier `f`. -/
theorem condEntropyRVReal_modelInputRV_modelTrueLabelRV [Fintype 𝒳] (ρ : Measure (𝒳 × L))
    [IsFiniteMeasure ρ] (f : 𝒳 → StdSimplex ℝ L)
    (hf : ∀ c : L, Measurable fun x ↦ (f x).weights c) :
    condEntropyRVReal modelInputRV modelTrueLabelRV (modelPredictionLaw ρ f hf) =
      condEntropyReal ρ := by
  have hfn : (fun ω : (𝒳 × L) × L ↦ (modelInputRV ω, modelTrueLabelRV ω)) = Prod.fst := by
    ext ω <;> simp
  rw [condEntropyRVReal_def, hfn, ← Measure.fst, fst_modelPredictionLaw]

/-- Entropy-drop decomposition $I(X; \hat{Y} \mid Y) = H(X \mid Y) - H(X \mid \hat{Y}, Y)$ on a
finite input space. -/
theorem condMutualInfoRVReal_eq_condEntropyReal_sub [Fintype 𝒳] [MeasurableSingletonClass 𝒳]
    [MeasurableSingletonClass L] (ρ : Measure (𝒳 × L)) [IsFiniteMeasure ρ]
    (f : 𝒳 → StdSimplex ℝ L) (hf : ∀ c : L, Measurable fun x ↦ (f x).weights c) :
    condMutualInfoRVReal modelInputRV modelPredictedRV modelTrueLabelRV
        (modelPredictionLaw ρ f hf) = condEntropyReal ρ -
      condEntropyRVReal modelInputRV (fun ω ↦ (modelPredictedRV ω, modelTrueLabelRV ω))
        (modelPredictionLaw ρ f hf) := by
  have : IsFiniteMeasure (modelPredictionLaw ρ f hf) := by
    rw [modelPredictionLaw_def]; infer_instance
  rw [condMutualInfoRVReal_eq_cond_sub measurable_modelInputRV.aemeasurable
    measurable_modelPredictedRV.aemeasurable measurable_modelTrueLabelRV.aemeasurable,
    condEntropyRVReal_modelInputRV_modelTrueLabelRV]

/-- Maximizing $I(X; \hat{Y} \mid Y)$ over classifiers on the same dataset law `ρ` is equivalent to
minimizing remaining input uncertainty $H(X \mid \hat{Y}, Y)$. -/
theorem condMutualInfoRVReal_le_iff_condEntropyRVReal_le [Fintype 𝒳]
    [MeasurableSingletonClass 𝒳] [MeasurableSingletonClass L] (ρ : Measure (𝒳 × L))
    [IsFiniteMeasure ρ] (f₁ f₂ : 𝒳 → StdSimplex ℝ L)
    (hf₁ : ∀ c : L, Measurable fun x ↦ (f₁ x).weights c)
    (hf₂ : ∀ c : L, Measurable fun x ↦ (f₂ x).weights c) :
    condMutualInfoRVReal modelInputRV modelPredictedRV modelTrueLabelRV
        (modelPredictionLaw ρ f₁ hf₁) ≤
      condMutualInfoRVReal modelInputRV modelPredictedRV modelTrueLabelRV
        (modelPredictionLaw ρ f₂ hf₂) ↔
      condEntropyRVReal modelInputRV (fun ω ↦ (modelPredictedRV ω, modelTrueLabelRV ω))
        (modelPredictionLaw ρ f₂ hf₂) ≤
      condEntropyRVReal modelInputRV (fun ω ↦ (modelPredictedRV ω, modelTrueLabelRV ω))
        (modelPredictionLaw ρ f₁ hf₁) := by
  rw [condMutualInfoRVReal_eq_condEntropyReal_sub, condMutualInfoRVReal_eq_condEntropyReal_sub]
  constructor <;> intro h <;> linarith

/-- Fiberwise conditional mutual information
$I(X; \hat{Y} \mid Y = y) = \mathbb{E}_{X \mid Y}[\mathrm{KL}(P_X \Vert Q^y) \mid Y = y]$
for a fixed label `y : L` (taking value `0` when `ρ.snd {y} = 0`). -/
def classConditionalCMI (ρ : Measure (𝒳 × L)) (f : 𝒳 → StdSimplex ℝ L) (y : L) : ℝ :=
  (ρ.snd.real {y})⁻¹ * ∫ z in Prod.snd ⁻¹' ({y} : Set L),
    discreteKLDiv (f z.1).weights (classCentroid ρ f y) ∂ρ

lemma classConditionalCMI_def (ρ : Measure (𝒳 × L)) (f : 𝒳 → StdSimplex ℝ L) (y : L) :
    classConditionalCMI ρ f y = (ρ.snd.real {y})⁻¹ * ∫ z in Prod.snd ⁻¹' ({y} : Set L),
      discreteKLDiv (f z.1).weights (classCentroid ρ f y) ∂ρ := by rfl

@[simp, grind =]
lemma classConditionalCMI_of_eq_zero (ρ : Measure (𝒳 × L)) (f : 𝒳 → StdSimplex ℝ L) {y : L}
    (hy : ρ.snd {y} = 0) : classConditionalCMI ρ f y = 0 := by
  simp [classConditionalCMI_def, Measure.real, hy]

/-- Law of total expectation for model CMI:
$\mathrm{CMI}(f) = \sum_{y \in L} P_Y(y) \, I(X; \hat{Y} \mid Y = y)$. -/
theorem modelCMI_eq_sum_classConditionalCMI [MeasurableSingletonClass L] (ρ : Measure (𝒳 × L))
    [IsFiniteMeasure ρ] {f : 𝒳 → StdSimplex ℝ L}
    (hf : ∀ c : L, Measurable fun x ↦ (f x).weights c) :
    modelCMI ρ f = ∑ y : L, ρ.snd.real {y} * classConditionalCMI ρ f y := by
  rw [modelCMI_def, ← setIntegral_univ, univ_eq_biUnion_snd,
    integral_biUnion_finset Finset.univ (fun y _ ↦ measurable_snd (measurableSet_singleton y))
      pairwiseDisjoint_snd (fun y _ ↦ (integrable_discreteKLDiv_classCentroid ρ hf).integrableOn)]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  have hcongr : ∫ z in Prod.snd ⁻¹' ({y} : Set L),
      discreteKLDiv (f z.1).weights (classCentroid ρ f z.2) ∂ρ =
      ∫ z in Prod.snd ⁻¹' ({y} : Set L),
        discreteKLDiv (f z.1).weights (classCentroid ρ f y) ∂ρ :=
    setIntegral_congr_fun (measurable_snd (measurableSet_singleton y)) fun z hz ↦ by
      rw [mem_singleton_iff.1 (mem_preimage.1 hz)]
  rw [hcongr]
  by_cases hy : ρ.snd {y} = 0
  · simp [restrict_snd_eq_zero ρ hy, classConditionalCMI_of_eq_zero ρ f hy]
  · rw [classConditionalCMI_def, mul_inv_cancel_left₀ (snd_real_ne_zero ρ hy)]

omit [MeasurableSpace 𝒳] in
private lemma klDiv_eq_ofReal_discreteKLDiv [MeasurableSingletonClass L] (μ ν : Measure L)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hsupp : ∀ c : L, ν.real {c} = 0 → μ.real {c} = 0) :
    klDiv μ ν = ENNReal.ofReal (discreteKLDiv (fun c ↦ μ.real {c}) (fun c ↦ ν.real {c})) := by
  have hac : μ ≪ ν := Measure.AbsolutelyContinuous.mk fun s _ hs ↦ by
    rw [← (Set.toFinite s).coe_toFinset, ← sum_measure_singleton]
    refine Finset.sum_eq_zero fun c hc ↦ ?_
    have hνc := measure_mono_null (singleton_subset_iff.2 ((Set.toFinite s).mem_toFinset.1 hc)) hs
    exact ((ENNReal.toReal_eq_zero_iff _).1
      (hsupp c (by simp [Measure.real, hνc]))).resolve_right (measure_ne_top μ _)
  rw [klDiv_of_ac_of_integrable hac Integrable.of_finite,
    integral_fintype (f := llr μ ν) (μ := μ) Integrable.of_finite, probReal_univ, probReal_univ,
    add_sub_cancel_right, discreteKLDiv_eq_sum]
  congr 1; refine Finset.sum_congr rfl fun c _ ↦ ?_
  simp only [smul_eq_mul]
  by_cases hνc : ν {c} = 0
  · simp [hsupp c (by simp [Measure.real, hνc])]
  · rw [Measure.llr_eq_log_real_div_real_singleton μ ν c hνc (measure_ne_top ν _)]

private lemma ae_nonneg_discreteKLDiv_classCentroid_fiber [MeasurableSingletonClass L]
    (ρ : Measure (𝒳 × L)) [IsFiniteMeasure ρ] {f : 𝒳 → StdSimplex ℝ L}
    (hf : ∀ c : L, Measurable fun x ↦ (f x).weights c) (y : L) :
    ∀ᵐ z ∂(ρ.restrict (Prod.snd ⁻¹' ({y} : Set L))),
      0 ≤ discreteKLDiv (f z.1).weights (classCentroid ρ f y) := by
  by_cases hy : ρ.snd {y} = 0
  · simp [restrict_snd_eq_zero ρ hy]
  · filter_upwards [ae_all_support_classCentroid_fiber ρ hf y] with z hz
    rw [← weights_classCentroidSimplex ρ f hf y hy, ← simplexKLDiv_def]
    exact simplexKLDiv_nonneg fun c hc ↦ hz c (by rwa [weights_classCentroidSimplex_apply] at hc)

private lemma ae_nonneg_discreteKLDiv_classCentroid [MeasurableSingletonClass L]
    (ρ : Measure (𝒳 × L)) [IsFiniteMeasure ρ] {f : 𝒳 → StdSimplex ℝ L}
    (hf : ∀ c : L, Measurable fun x ↦ (f x).weights c) :
    ∀ᵐ z ∂ρ, 0 ≤ discreteKLDiv (f z.1).weights (classCentroid ρ f z.2) := by
  rw [ae_iff_forall_fiber]; intro y
  filter_upwards [ae_nonneg_discreteKLDiv_classCentroid_fiber ρ hf y,
    ae_restrict_mem (measurable_snd (measurableSet_singleton y))] with z hz hyz
  rwa [mem_singleton_iff.1 (mem_preimage.1 hyz)]

private lemma integrableOn_discreteKLDiv_classCentroid_fiber [MeasurableSingletonClass L]
    (ρ : Measure (𝒳 × L)) [IsFiniteMeasure ρ] {f : 𝒳 → StdSimplex ℝ L}
    (hf : ∀ c : L, Measurable fun x ↦ (f x).weights c) (y : L) :
    IntegrableOn (fun z : 𝒳 × L ↦ discreteKLDiv (f z.1).weights (classCentroid ρ f y))
      (Prod.snd ⁻¹' ({y} : Set L)) ρ :=
  ((integrable_discreteKLDiv_classCentroid ρ hf).integrableOn).congr_fun
    (fun z hz ↦ by dsimp only; rw [mem_singleton_iff.1 (mem_preimage.1 hz)])
    (measurable_snd (measurableSet_singleton y))

/-- Fiberwise conditional mutual information $I(X; \hat{Y} \mid Y = y)$ is nonnegative for every
measurable classifier `f` and label `y`. -/
theorem classConditionalCMI_nonneg [MeasurableSingletonClass L] (ρ : Measure (𝒳 × L))
    [IsFiniteMeasure ρ] {f : 𝒳 → StdSimplex ℝ L}
    (hf : ∀ c : L, Measurable fun x ↦ (f x).weights c) (y : L) :
    0 ≤ classConditionalCMI ρ f y := by
  rw [classConditionalCMI_def]
  exact mul_nonneg (inv_nonneg.2 measureReal_nonneg)
    (integral_nonneg_of_ae (ae_nonneg_discreteKLDiv_classCentroid_fiber ρ hf y))

/-- Per-class cluster-concentration characterization: for an active class `y` (`ρ.snd {y} ≠ 0`),
$I(X; \hat{Y} \mid Y = y) = 0$ if and only if $P_X$ equals the class centroid $Q^y$ almost
everywhere on the class-$y$ fiber. -/
theorem classConditionalCMI_eq_zero_iff [MeasurableSingletonClass L] (ρ : Measure (𝒳 × L))
    [IsFiniteMeasure ρ] {f : 𝒳 → StdSimplex ℝ L}
    (hf : ∀ c : L, Measurable fun x ↦ (f x).weights c) {y : L} (hy : ρ.snd {y} ≠ 0) :
    classConditionalCMI ρ f y = 0 ↔
      ∀ᵐ z ∂(ρ.restrict (Prod.snd ⁻¹' ({y} : Set L))),
        ⇑(f z.1).weights = classCentroid ρ f y := by
  rw [classConditionalCMI_def, mul_eq_zero, inv_eq_zero, or_iff_right (snd_real_ne_zero ρ hy),
    integral_eq_zero_iff_of_nonneg_ae (ae_nonneg_discreteKLDiv_classCentroid_fiber ρ hf y)
      (integrableOn_discreteKLDiv_classCentroid_fiber ρ hf y)]
  change (∀ᵐ z ∂(ρ.restrict (Prod.snd ⁻¹' ({y} : Set L))),
    discreteKLDiv (f z.1).weights (classCentroid ρ f y) = 0) ↔ _
  refine ⟨fun hae ↦ ?_, fun hae ↦ ?_⟩
  · filter_upwards [hae, ae_all_support_classCentroid_fiber ρ hf y] with z hz hsupp
    rw [← weights_classCentroidSimplex ρ f hf y hy, ← simplexKLDiv_def] at hz
    rw [(simplexKLDiv_eq_zero_iff fun c hc ↦
        hsupp c (by rwa [weights_classCentroidSimplex_apply] at hc)).1 hz,
      weights_classCentroidSimplex]
  · filter_upwards [hae] with z hz
    rw [hz, discreteKLDiv_self]

/-- Population CMI $\mathrm{CMI}(f)$ is nonnegative for every measurable classifier `f`. -/
theorem modelCMI_nonneg [MeasurableSingletonClass L] (ρ : Measure (𝒳 × L)) [IsFiniteMeasure ρ]
    {f : 𝒳 → StdSimplex ℝ L} (hf : ∀ c : L, Measurable fun x ↦ (f x).weights c) :
    0 ≤ modelCMI ρ f := by
  rw [modelCMI_def]; exact integral_nonneg_of_ae (ae_nonneg_discreteKLDiv_classCentroid ρ hf)

private lemma mutualInfo_fiberCompProd [MeasurableSingletonClass L] (ρ : Measure (𝒳 × L))
    [IsFiniteMeasure ρ] {f : 𝒳 → StdSimplex ℝ L}
    (hf : ∀ c : L, Measurable fun x ↦ (f x).weights c) {y : L} (hy : ρ.snd {y} ≠ 0) :
    mutualInfo (((ρ.snd {y})⁻¹ • (ρ.restrict (Prod.snd ⁻¹' ({y} : Set L))).map Prod.fst) ⊗ₘ
        classifierKernel f hf) =
      (ρ.snd {y})⁻¹ * ∫⁻ z in Prod.snd ⁻¹' ({y} : Set L),
        ENNReal.ofReal (discreteKLDiv (f z.1).weights (classCentroid ρ f y)) ∂ρ := by
  let μy : Measure 𝒳 := (ρ.snd {y})⁻¹ • (ρ.restrict (Prod.snd ⁻¹' ({y} : Set L))).map Prod.fst
  have : IsProbabilityMeasure μy := ⟨by
    rw [smul_apply, smul_eq_mul, Measure.map_apply measurable_fst MeasurableSet.univ,
      preimage_univ, Measure.restrict_apply_univ,
      ← Measure.snd_apply (measurableSet_singleton y)]
    exact ENNReal.inv_mul_cancel hy (measure_ne_top _ _)⟩
  set Qy := μy ⊗ₘ classifierKernel f hf; set νy := Qy.snd
  have : IsProbabilityMeasure νy := inferInstance
  have hνy_real : ∀ c : L, νy.real {c} = classCentroid ρ f y c := fun c ↦ by
    have hνc : νy {c} = (ρ.snd {y})⁻¹ * ∫⁻ z in Prod.snd ⁻¹' ({y} : Set L),
        ENNReal.ofReal ((f z.1).weights c) ∂ρ := by
      rw [Measure.snd_apply (measurableSet_singleton c),
        show (Prod.snd ⁻¹' ({c} : Set L) : Set (𝒳 × L)) = Set.univ ×ˢ {c} by ext ⟨x, k⟩; simp,
        Measure.compProd_apply (MeasurableSet.univ.prod (measurableSet_singleton c)),
        lintegral_smul_measure, smul_eq_mul]
      congr 1
      have hker_c : (∫⁻ x, classifierKernel f hf x (Prod.mk x ⁻¹' (Set.univ ×ˢ {c})) ∂
          (ρ.restrict (Prod.snd ⁻¹' ({y} : Set L))).map Prod.fst) =
          ∫⁻ x, ENNReal.ofReal ((f x).weights c) ∂
            (ρ.restrict (Prod.snd ⁻¹' ({y} : Set L))).map Prod.fst :=
        lintegral_congr fun x ↦ by simp [mk_preimage_prod_right (mem_univ x)]
      rw [hker_c, lintegral_map (hf c).ennreal_ofReal measurable_fst]
    rw [Measure.real, hνc, ENNReal.toReal_mul, ENNReal.toReal_inv,
      ← ofReal_integral_eq_lintegral_ofReal (integrable_weights_fst ρ hf c).integrableOn
        (Filter.Eventually.of_forall fun z ↦ (f z.1).weights_nonneg c),
      ENNReal.toReal_ofReal (setIntegral_nonneg (measurable_snd (measurableSet_singleton y))
        fun z _ ↦ (f z.1).weights_nonneg c),
      classCentroid_apply_of_ne_zero ρ f hy, div_eq_inv_mul, Measure.real]
  rw [mutualInfo_def, Measure.fst_compProd, ← Measure.compProd_const,
    TauCeti.klDiv_compProd_right, lintegral_smul_measure, smul_eq_mul,
    lintegral_map (Kernel.measurable_klDiv (classifierKernel f hf) (Kernel.const 𝒳 νy))
      measurable_fst]
  congr 1
  refine lintegral_congr_ae ?_
  filter_upwards [ae_all_support_classCentroid_fiber ρ hf y] with z hz
  simp only [Kernel.const_apply]
  rw [klDiv_eq_ofReal_discreteKLDiv (classifierKernel f hf z.1) νy fun c hc ↦ by
    rw [classifierKernel_real_singleton]; exact hz c (by rwa [hνy_real c] at hc)]
  congr 2 <;> ext c
  · exact classifierKernel_real_singleton f hf z.1 c
  · exact hνy_real c

/-- Fiberwise CMI bridge: for an active label `y` (`ρ.snd {y} ≠ 0`), the mutual information
$I(X; \hat{Y} \mid Y = y)$ between `modelInputRV` and `modelPredictedRV` under the
label-conditioned probability measure `(modelPredictionLaw ρ f hf)[|modelTrueLabelRV ⁻¹' {y}]`
equals `ENNReal.ofReal (classConditionalCMI ρ f y)`. -/
theorem mutualInfoRV_cond_label_eq_classConditionalCMI [MeasurableSingletonClass L]
    (ρ : Measure (𝒳 × L)) [IsFiniteMeasure ρ] {f : 𝒳 → StdSimplex ℝ L}
    (hf : ∀ c : L, Measurable fun x ↦ (f x).weights c) {y : L} (hy : ρ.snd {y} ≠ 0) :
    mutualInfoRV modelInputRV modelPredictedRV
        ((modelPredictionLaw ρ f hf)[|modelTrueLabelRV ⁻¹' {y}]) =
      ENNReal.ofReal (classConditionalCMI ρ f y) := by
  let π : (𝒳 × L) × L → 𝒳 × L := fun ω ↦ (modelInputRV ω, modelPredictedRV ω)
  have hπ : Measurable π := measurable_modelInputRV.prodMk measurable_modelPredictedRV
  have hmap : ((modelPredictionLaw ρ f hf)[|modelTrueLabelRV ⁻¹' {y}]).map π =
      ((ρ.snd {y})⁻¹ • (ρ.restrict (Prod.snd ⁻¹' ({y} : Set L))).map Prod.fst) ⊗ₘ
        classifierKernel f hf := Measure.ext fun E hE ↦ by
    rw [Measure.map_apply hπ hE, ProbabilityTheory.cond_apply
        (measurable_modelTrueLabelRV (measurableSet_singleton y)),
      modelPredictionLaw_trueLabel_singleton ρ f hf y,
      modelPredictionLaw_trueLabel_inter_inputPredicted ρ f hf y hE,
      Measure.compProd_apply hE, lintegral_smul_measure, smul_eq_mul,
      lintegral_map (Kernel.measurable_kernel_prodMk_left hE) measurable_fst]
  have hy_pos : 0 < ρ.snd.real {y} := ENNReal.toReal_pos hy (measure_ne_top _ _)
  rw [mutualInfoRV_def, hmap, mutualInfo_fiberCompProd ρ hf hy, classConditionalCMI_def,
    ENNReal.ofReal_mul (inv_nonneg.2 hy_pos.le), ENNReal.ofReal_inv_of_pos hy_pos,
    Measure.real, ENNReal.ofReal_toReal (measure_ne_top _ _),
    ofReal_integral_eq_lintegral_ofReal (integrableOn_discreteKLDiv_classCentroid_fiber ρ hf y)
      (ae_nonneg_discreteKLDiv_classCentroid_fiber ρ hf y)]

/-- Real-valued fiberwise CMI bridge:
$(I(X; \hat{Y} \mid Y = y))_{\mathbb{R}} = \mathbb{E}_{X \mid Y}[\mathrm{KL}(P_X \Vert Q^y) \mid
Y = y]$. -/
theorem toReal_mutualInfoRV_cond_label_eq_classConditionalCMI [MeasurableSingletonClass L]
    (ρ : Measure (𝒳 × L)) [IsFiniteMeasure ρ] {f : 𝒳 → StdSimplex ℝ L}
    (hf : ∀ c : L, Measurable fun x ↦ (f x).weights c) {y : L} (hy : ρ.snd {y} ≠ 0) :
    (mutualInfoRV modelInputRV modelPredictedRV
        ((modelPredictionLaw ρ f hf)[|modelTrueLabelRV ⁻¹' {y}])).toReal =
      classConditionalCMI ρ f y := by
  rw [mutualInfoRV_cond_label_eq_classConditionalCMI ρ hf hy,
    ENNReal.toReal_ofReal (classConditionalCMI_nonneg ρ hf y)]

/-- General measure-theoretic CMI bridge on arbitrary standard Borel input spaces (including
$\mathcal{X} = \mathbb{R}^d$): $I(X; \hat{Y} \mid Y)$ under `modelPredictionLaw ρ f hf` equals
`ENNReal.ofReal (modelCMI ρ f)`. -/
theorem condMutualInfoRV_modelPredictionLaw [StandardBorelSpace 𝒳] [Nonempty 𝒳]
    [MeasurableSingletonClass L] [Nonempty L] (ρ : Measure (𝒳 × L)) [IsProbabilityMeasure ρ]
    {f : 𝒳 → StdSimplex ℝ L} (hf : ∀ c : L, Measurable fun x ↦ (f x).weights c) :
    condMutualInfoRV modelInputRV modelPredictedRV modelTrueLabelRV (modelPredictionLaw ρ f hf) =
      ENNReal.ofReal (modelCMI ρ f) := by
  set P := modelPredictionLaw ρ f hf with hP_def
  let g : (𝒳 × L) × L → L × (𝒳 × L) :=
    fun ω ↦ (modelTrueLabelRV ω, (modelInputRV ω, modelPredictedRV ω))
  have hg : Measurable g :=
    measurable_modelTrueLabelRV.prodMk (measurable_modelInputRV.prodMk measurable_modelPredictedRV)
  set σ : Measure (L × (𝒳 × L)) := P.map g
  have : IsProbabilityMeasure σ := (Measure.isProbabilityMeasure_map_iff hg.aemeasurable).2
    inferInstance
  have hσ_fst : σ.fst = ρ.snd := by
    have hcomp : Prod.fst ∘ g = Prod.snd ∘ Prod.fst := by ext ω; simp [g]
    rw [Measure.fst, Measure.map_map measurable_fst hg, hcomp,
      ← Measure.map_map measurable_snd measurable_fst, ← Measure.fst, fst_modelPredictionLaw,
      ← Measure.snd]
  rw [condMutualInfoRV_def]
  change ∫⁻ y, mutualInfo (σ.condKernel y) ∂σ.fst = ENNReal.ofReal (modelCMI ρ f)
  rw [lintegral_fintype, hσ_fst]
  have hterm : ∀ y : L, mutualInfo (σ.condKernel y) * ρ.snd {y} =
      ∫⁻ z in Prod.snd ⁻¹' ({y} : Set L),
        ENNReal.ofReal (discreteKLDiv (f z.1).weights (classCentroid ρ f z.2)) ∂ρ := fun y ↦ by
    by_cases hy : ρ.snd {y} = 0
    · simp [hy, restrict_snd_eq_zero ρ hy]
    · let μy : Measure 𝒳 :=
        (ρ.snd {y})⁻¹ • (ρ.restrict (Prod.snd ⁻¹' ({y} : Set L))).map Prod.fst
      have hcond : σ.condKernel y = μy ⊗ₘ classifierKernel f hf := Measure.ext fun E hE ↦ by
        have hdis := congrArg (fun m : Measure (L × (𝒳 × L)) ↦ m ({y} ×ˢ E))
          (σ.disintegrate σ.condKernel)
        rw [Measure.compProd_apply ((measurableSet_singleton y).prod hE), lintegral_fintype,
          Finset.sum_eq_single y] at hdis
        · simp only [mk_preimage_prod_right (mem_singleton y), hσ_fst] at hdis
          have hmapE : σ ({y} ×ˢ E) = ∫⁻ z in Prod.snd ⁻¹' ({y} : Set L),
              classifierKernel f hf z.1 (Prod.mk z.1 ⁻¹' E) ∂ρ := by
            rw [Measure.map_apply hg ((measurableSet_singleton y).prod hE), hP_def]
            exact modelPredictionLaw_trueLabel_inter_inputPredicted ρ f hf y hE
          have hcompE : (μy ⊗ₘ classifierKernel f hf) E * ρ.snd {y} =
              ∫⁻ z in Prod.snd ⁻¹' ({y} : Set L),
                classifierKernel f hf z.1 (Prod.mk z.1 ⁻¹' E) ∂ρ := by
            rw [Measure.compProd_apply hE, lintegral_smul_measure, smul_eq_mul,
              lintegral_map (Kernel.measurable_kernel_prodMk_left hE) measurable_fst, mul_comm,
              ← mul_assoc, ENNReal.mul_inv_cancel hy (measure_ne_top _ _), one_mul]
          exact (ENNReal.mul_left_inj hy (measure_ne_top _ _)).1 (by rw [hdis, hmapE, ← hcompE])
        · intro y' _ hy'
          have hp : Prod.mk y' ⁻¹' (({y} : Set L) ×ˢ E) = ∅ := by ext u; simp [hy']
          simp [hp]
        · exact fun hmem ↦ absurd (Finset.mem_univ y) hmem
      rw [hcond, mutualInfo_fiberCompProd ρ hf hy, mul_comm, ← mul_assoc,
        ENNReal.mul_inv_cancel hy (measure_ne_top _ _), one_mul]
      refine setLIntegral_congr_fun (measurable_snd (measurableSet_singleton y)) fun z hz ↦ ?_
      rw [mem_singleton_iff.1 (mem_preimage.1 hz)]
  simp_rw [hterm]
  rw [← lintegral_biUnion_finset pairwiseDisjoint_snd
      fun y _ ↦ measurable_snd (measurableSet_singleton y),
    ← univ_eq_biUnion_snd, Measure.restrict_univ, modelCMI_def,
    ofReal_integral_eq_lintegral_ofReal (integrable_discreteKLDiv_classCentroid ρ hf)
      (ae_nonneg_discreteKLDiv_classCentroid ρ hf)]

/-- Real-valued standard Borel CMI bridge:
$(I(X; \hat{Y} \mid Y))_{\mathbb{R}} = \mathrm{CMI}(f)$. -/
theorem toReal_condMutualInfoRV_modelPredictionLaw [StandardBorelSpace 𝒳] [Nonempty 𝒳]
    [MeasurableSingletonClass L] [Nonempty L] (ρ : Measure (𝒳 × L)) [IsProbabilityMeasure ρ]
    {f : 𝒳 → StdSimplex ℝ L} (hf : ∀ c : L, Measurable fun x ↦ (f x).weights c) :
    (condMutualInfoRV modelInputRV modelPredictedRV modelTrueLabelRV
        (modelPredictionLaw ρ f hf)).toReal = modelCMI ρ f := by
  rw [condMutualInfoRV_modelPredictionLaw ρ hf, ENNReal.toReal_ofReal (modelCMI_nonneg ρ hf)]

/-- Discrete Shannon-entropy CMI bridge: when $\mathcal{X}$ is finite, `condMutualInfoRVReal` under
`modelPredictionLaw ρ f hf` equals `modelCMI ρ f`. -/
theorem condMutualInfoRVReal_modelPredictionLaw [Fintype 𝒳] [MeasurableSingletonClass 𝒳]
    [MeasurableSingletonClass L] (ρ : Measure (𝒳 × L)) [IsProbabilityMeasure ρ]
    {f : 𝒳 → StdSimplex ℝ L} (hf : ∀ c : L, Measurable fun x ↦ (f x).weights c) :
    condMutualInfoRVReal modelInputRV modelPredictedRV modelTrueLabelRV
        (modelPredictionLaw ρ f hf) = modelCMI ρ f := by
  have ⟨z₀⟩ : Nonempty (𝒳 × L) := nonempty_of_isProbabilityMeasure ρ
  have : Nonempty 𝒳 := ⟨z₀.1⟩; have : Nonempty L := ⟨z₀.2⟩
  set P := modelPredictionLaw ρ f hf
  have hX : AEMeasurable (modelInputRV (𝒳 := 𝒳) (L := L)) P := measurable_modelInputRV.aemeasurable
  have hYhat : AEMeasurable (modelPredictedRV (𝒳 := 𝒳) (L := L)) P :=
    measurable_modelPredictedRV.aemeasurable
  have hY : AEMeasurable (modelTrueLabelRV (𝒳 := 𝒳) (L := L)) P :=
    measurable_modelTrueLabelRV.aemeasurable
  have hfin_Y : mutualInfoRV modelInputRV modelTrueLabelRV P ≠ ∞ :=
    mutualInfoRV_ne_top_of_fintype _ _ P
  have hfin_cmi : condMutualInfoRV modelInputRV modelPredictedRV modelTrueLabelRV P ≠ ∞ := by
    rw [condMutualInfoRV_modelPredictionLaw ρ hf]; exact ENNReal.ofReal_ne_top
  have htoReal := congrArg ENNReal.toReal (mutualInfoRV_prod_right_eq_add hX hYhat hY)
  rw [ENNReal.toReal_add hfin_Y hfin_cmi, toReal_mutualInfoRV_eq_sub_condEntropyRVReal hX
    (hYhat.prodMk hY), toReal_mutualInfoRV_eq_sub_condEntropyRVReal hX hY,
    toReal_condMutualInfoRV_modelPredictionLaw ρ hf] at htoReal
  rw [condMutualInfoRVReal_eq_cond_sub hX hYhat hY]; linarith

omit [MeasurableSpace 𝒳] in
private lemma simplexEntropy_le_log_card [MeasurableSingletonClass L] (p : StdSimplex ℝ L) :
    simplexEntropy p ≤ Real.log (Fintype.card L) := by
  have heq : simplexEntropy p = shannonEntropyReal (simplexToPMF p).toMeasure := by
    rw [simplexEntropy_def, shannonEntropyReal_def]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    rw [Measure.real, (simplexToPMF p).toMeasure_apply_singleton c (measurableSet_singleton c),
      toReal_simplexToPMF_apply]
  rw [heq]; exact shannonEntropyReal_le_log_card _

/-- Population CMI $\mathrm{CMI}(f)$ is bounded above by $\log |L|$. -/
theorem modelCMI_le_log_card [Nonempty L] [MeasurableSingletonClass L] (ρ : Measure (𝒳 × L))
    [IsProbabilityMeasure ρ] {f : 𝒳 → StdSimplex ℝ L}
    (hf : ∀ c : L, Measurable fun x ↦ (f x).weights c) :
    modelCMI ρ f ≤ Real.log (Fintype.card L) := by
  have hlog_nn : 0 ≤ Real.log (Fintype.card L) :=
    Real.log_nonneg (by exact_mod_cast Fintype.card_pos)
  rw [modelCMI_eq_sum_classConditionalCMI ρ hf]
  have hfiber : ∀ y : L, classConditionalCMI ρ f y ≤ Real.log (Fintype.card L) := fun y ↦ by
    by_cases hy : ρ.snd {y} = 0
    · rw [classConditionalCMI_of_eq_zero ρ f hy]; exact hlog_nn
    · set qy := classCentroidSimplex ρ f hf y hy
      have hy_pos : 0 < ρ.snd.real {y} := ENNReal.toReal_pos hy (measure_ne_top _ _)
      have hae : (fun z : 𝒳 × L ↦ discreteKLDiv (f z.1).weights (classCentroid ρ f y))
          ≤ᵐ[ρ.restrict (Prod.snd ⁻¹' ({y} : Set L))] fun z ↦ simplexCrossEntropy (f z.1) qy := by
        filter_upwards [ae_all_support_classCentroid_fiber ρ hf y] with z hz
        have hsupp : ∀ c : L, qy.weights c = 0 → (f z.1).weights c = 0 := fun c hc ↦
          hz c (by rwa [weights_classCentroidSimplex_apply] at hc)
        rw [← weights_classCentroidSimplex ρ f hf y hy, ← simplexKLDiv_def]
        linarith [simplexCrossEntropy_eq_add_simplexKLDiv hsupp, simplexEntropy_nonneg (f z.1)]
      have hint_ce : IntegrableOn (fun z : 𝒳 × L ↦ simplexCrossEntropy (f z.1) qy)
          (Prod.snd ⁻¹' ({y} : Set L)) ρ := by
        simp_rw [simplexCrossEntropy_def]
        exact integrable_sum_finset Finset.univ fun c _ ↦
          ((integrable_weights_fst ρ hf c).neg.mul_const _).integrableOn
      have hce_int : (ρ.snd.real {y})⁻¹ *
          ∫ z in Prod.snd ⁻¹' ({y} : Set L), simplexCrossEntropy (f z.1) qy ∂ρ =
          simplexEntropy qy := by
        simp_rw [simplexCrossEntropy_def]
        rw [integral_sum_finset Finset.univ
          (fun c (z : 𝒳 × L) ↦ -(f z.1).weights c * Real.log (qy.weights c))
          (fun c _ ↦ ((integrable_weights_fst ρ hf c).neg.mul_const _).integrableOn),
          Finset.mul_sum, simplexEntropy_def]
        refine Finset.sum_congr rfl fun c _ ↦ ?_
        simp_rw [neg_mul]
        rw [integral_neg, integral_mul_const, mul_neg, ← mul_assoc, ← div_eq_inv_mul,
          ← classCentroid_apply_of_ne_zero ρ f hy,
          ← weights_classCentroidSimplex_apply ρ f hf y hy, Real.negMulLog, neg_mul]
      rw [classConditionalCMI_def]
      exact (mul_le_mul_of_nonneg_left
        (integral_mono_ae (integrableOn_discreteKLDiv_classCentroid_fiber ρ hf y) hint_ce hae)
        (inv_nonneg.2 hy_pos.le)).trans (hce_int.trans_le (simplexEntropy_le_log_card qy))
  calc ∑ y : L, ρ.snd.real {y} * classConditionalCMI ρ f y
    _ ≤ ∑ y : L, ρ.snd.real {y} * Real.log (Fintype.card L) :=
        Finset.sum_le_sum fun y _ ↦ mul_le_mul_of_nonneg_left (hfiber y) measureReal_nonneg
    _ = (∑ y : L, ρ.snd.real {y}) * Real.log (Fintype.card L) := (Finset.sum_mul _ _ _).symm
    _ = Real.log (Fintype.card L) := by
        have huniv : (Set.univ : Set L) = ↑(Finset.univ : Finset L) := by simp
        have hsum : ∑ y : L, ρ.snd.real {y} = 1 := by
          rw [← probReal_univ (μ := ρ.snd), huniv, Measure.real, ← sum_measure_singleton,
            ENNReal.toReal_sum fun _ _ ↦ measure_ne_top ρ.snd _]; rfl
        rw [hsum, one_mul]

/-- Cluster-concentration characterization of zero model CMI: $\mathrm{CMI}(f) = 0$ if and only if
for every active class $y$ (`ρ.snd {y} ≠ 0`), $P_X$ equals the class centroid $Q^y$ almost
everywhere on the class-$y$ fiber. -/
theorem modelCMI_eq_zero_iff [MeasurableSingletonClass L] (ρ : Measure (𝒳 × L))
    [IsFiniteMeasure ρ] {f : 𝒳 → StdSimplex ℝ L}
    (hf : ∀ c : L, Measurable fun x ↦ (f x).weights c) :
    modelCMI ρ f = 0 ↔ ∀ y : L, ρ.snd {y} ≠ 0 →
      ∀ᵐ z ∂(ρ.restrict (Prod.snd ⁻¹' ({y} : Set L))), ⇑(f z.1).weights = classCentroid ρ f y := by
  rw [modelCMI_eq_sum_classConditionalCMI ρ hf,
    Finset.sum_eq_zero_iff_of_nonneg fun y _ ↦
      mul_nonneg measureReal_nonneg (classConditionalCMI_nonneg ρ hf y)]
  refine ⟨fun h y hy ↦ (classConditionalCMI_eq_zero_iff ρ hf hy).1 <|
      (mul_eq_zero.1 (h y (Finset.mem_univ y))).resolve_left (snd_real_ne_zero ρ hy),
    fun h y _ ↦ ?_⟩
  by_cases hy : ρ.snd {y} = 0
  · simp [classConditionalCMI_of_eq_zero ρ f hy]
  · rw [(classConditionalCMI_eq_zero_iff ρ hf hy).2 (h y hy), mul_zero]

end PopulationCMIBridges

end Papers.arxiv_2401_08732

end
