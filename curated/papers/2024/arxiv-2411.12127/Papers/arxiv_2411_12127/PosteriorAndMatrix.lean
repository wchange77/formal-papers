module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jesse Friedbaum, Sudarshan Adiga, Ravi
   Tandon, "Fine-Grained Uncertainty Quantification via Collisions", arXiv:2411.12127,
   https://arxiv.org/abs/2411.12127, DOI: https://doi.org/10.1109/tit.2026.3675977. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Statistics.Bayesian.NaiveBayes
public import Mathlib.Analysis.Convex.DoublyStochasticMatrix
public import TauCeti.Analysis.Convex.StdSimplex

import TauCeti.MeasureTheory.Covering.Besicovitch

/-!
# Posterior Class Distributions, Class Collisions, and the Collision Matrix

Measure-theoretic formalization of Section 2.1 (Definitions 1–3), Section 2.3 (Proposition 1), and
Appendix 6.1.1 (Besicovitch closed-ball posterior differentiation and density integral formula) of
Friedbaum, Adiga, and Tandon, *"Fine-Grained Uncertainty Quantification via Collisions"*
(`arXiv:2411.12127`).

## Main declarations

* `Papers.arxiv_2411_12127.IsOneHotPosterior`, `Papers.arxiv_2411_12127.classPrior`,
  `Papers.arxiv_2411_12127.classCondMeasure`, `Papers.arxiv_2411_12127.posteriorSliceMeasure`,
  `Papers.arxiv_2411_12127.posteriorProb`, `Papers.arxiv_2411_12127.mixtureJointMeasure`,
  `Papers.arxiv_2411_12127.ae_tendsto_closedBall_posterior_mixtureJointMeasure`.
* `Papers.arxiv_2411_12127.IsClassCollision`,
  `Papers.arxiv_2411_12127.prod_isClassCollision_eq_zero`,
  `Papers.arxiv_2411_12127.collisionMatrix`,
  `Papers.arxiv_2411_12127.collisionMatrix_mem_rowStochastic`,
  `Papers.arxiv_2411_12127.collisionMatrix_isSymm_of_uniform`,
  `Papers.arxiv_2411_12127.collisionMatrix_mem_doublyStochastic_of_uniform`,
  `Papers.arxiv_2411_12127.collisionMatrix_mixtureJointMeasure`,
  `Papers.arxiv_2411_12127.collisionMatrix_mixtureJointMeasure_uniform`,
  `Papers.arxiv_2411_12127.collisionMatrix_mixtureJointMeasure_euclidean`,
  `Papers.arxiv_2411_12127.collisionMatrix_mixtureJointMeasure_euclidean_uniform`.

## Source correspondence

Anchored to `main.tex` (`arXiv:2411.12127`):

* `\label{def:true_probs}`, `\label{eqn:prob_expanded}`: `classPrior`,
  `classCondMeasure`, `posteriorSliceMeasure`, `posteriorProb`, `posteriorProb_mem_stdSimplex`,
  `IsOneHotPosterior`, `mixtureJointMeasure`, `ae_tendsto_closedBall_posterior_mixtureJointMeasure`.
* `\label{def:class_collision}`, `\label{app:s_properties}`: `IsClassCollision`,
  `prod_isClassCollision_eq_zero`, `collisionMatrix`, `collisionMatrix_mem_rowStochastic`,
  `classPrior_mul_collisionMatrix`, `classPrior_mul_collisionMatrix_comm`,
  `collisionMatrix_isSymm_of_uniform`, `collisionMatrix_mem_doublyStochastic_of_uniform`,
  `collisionMatrix_mixtureJointMeasure`, `collisionMatrix_mixtureJointMeasure_uniform`,
  `collisionMatrix_mixtureJointMeasure_euclidean`,
  `collisionMatrix_mixtureJointMeasure_euclidean_uniform`.

## Formalization Notes

None.
-/

public section
namespace Papers.arxiv_2411_12127

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal ProbabilityTheory Topology Matrix

/-! ### Section 2.1: Class priors, conditional laws, posteriors, and mixture joint laws -/

private lemma univ_prod_singleton_eq_preimage_snd {X κ : Type*} (k : κ) :
    (Set.univ : Set X) ×ˢ ({k} : Set κ) = Prod.snd ⁻¹' {k} := by ext ⟨_, _⟩; simp

private lemma pairwiseDisjoint_prod_singleton {X κ : Type*} (s : Finset κ) (A : κ → Set X) :
    Set.PairwiseDisjoint (↑s : Set κ) (fun k : κ ↦ A k ×ˢ ({k} : Set κ)) :=
  fun _ _ _ _ hij ↦ Set.disjoint_left.mpr fun ⟨_, _⟩ hi hj ↦
    hij (by simpa using hi.2.symm.trans hj.2)

private lemma nonneg_bayesMarginalDensity {X κ : Type*} [Fintype κ] {π : κ → ℝ} {f : κ → X → ℝ}
    (hπ_nn : ∀ k, 0 ≤ π k) (hf_nn : ∀ k x, 0 ≤ f k x) (x : X) :
    0 ≤ bayesMarginalDensity π f x := by
  rw [bayesMarginalDensity_apply]
  exact Finset.sum_nonneg fun k _ ↦ mul_nonneg (hπ_nn k) (hf_nn k x)

private lemma measurable_bayesMarginalDensity {X κ : Type*} [MeasurableSpace X] [Fintype κ]
    {π : κ → ℝ} {f : κ → X → ℝ} (hf_meas : ∀ k, Measurable (f k)) :
    Measurable (bayesMarginalDensity π f) := by
  rw [show bayesMarginalDensity π f = fun x ↦ ∑ k : κ, π k * f k x by
    ext x; simp [bayesMarginalDensity_apply]]
  exact Finset.measurable_sum Finset.univ fun k _ ↦ (hf_meas k).const_mul (π k)

/-- Predicate asserting that a class probability vector `y : κ → ℝ` is one-hot. -/
def IsOneHotPosterior {κ : Type*} [DecidableEq κ] (y : κ → ℝ) : Prop :=
  ∃ i : κ, y = Pi.single i 1

lemma isOneHotPosterior_def {κ : Type*} [DecidableEq κ] (y : κ → ℝ) :
    IsOneHotPosterior y = (∃ i : κ, y = Pi.single i 1) := by rfl

@[simp, grind =] lemma isOneHotPosterior_iff {κ : Type*} [DecidableEq κ] (y : κ → ℝ) :
    IsOneHotPosterior y ↔ ∃ i : κ, y = Pi.single i 1 := by rfl

section ClassPriorsAndPosteriors
variable {X κ : Type*} [MeasurableSpace X] [MeasurableSpace κ]

/-- Class prior probability `π_k = ℙ_{(x, c) ~ D}(c = k)` under `D`. -/
noncomputable def classPrior (D : Measure (X × κ)) (k : κ) : ℝ := D.real (Set.univ ×ˢ {k})

lemma classPrior_def (D : Measure (X × κ)) :
    classPrior D = fun k ↦ D.real (Set.univ ×ˢ {k}) := by rfl

@[simp, grind =] lemma classPrior_apply (D : Measure (X × κ)) (k : κ) :
    classPrior D k = D.real (Set.univ ×ˢ {k}) := by rfl

/-- Class priors are nonnegative. -/
lemma classPrior_nonneg (D : Measure (X × κ)) (k : κ) : 0 ≤ classPrior D k := measureReal_nonneg

/-- Over a finite measurable-singleton class space, the class priors of `D` sum to `1`. -/
theorem sum_classPrior_eq_one [MeasurableSingletonClass κ] [Fintype κ]
    (D : Measure (X × κ)) [IsProbabilityMeasure D] : ∑ k : κ, classPrior D k = 1 := by
  have hu : (⋃ k ∈ (Finset.univ : Finset κ), (Set.univ : Set X) ×ˢ ({k} : Set κ)) = Set.univ := by
    ext ⟨_, _⟩; simp
  exact (measureReal_biUnion_finset (pairwiseDisjoint_prod_singleton Finset.univ fun _ ↦ Set.univ)
    fun k _ ↦ MeasurableSet.univ.prod (measurableSet_singleton k)).symm.trans
      (by rw [hu, probReal_univ])

/-- Class-conditional feature distribution `D_k = ℙ_D(· | c = k)` on `X`. -/
noncomputable def classCondMeasure (D : Measure (X × κ)) (k : κ) : Measure X :=
  (ProbabilityTheory.cond D (Prod.snd ⁻¹' {k})).map Prod.fst

lemma classCondMeasure_def (D : Measure (X × κ)) (k : κ) :
    classCondMeasure D k = (ProbabilityTheory.cond D (Prod.snd ⁻¹' {k})).map Prod.fst := by rfl

/-- Each class-conditional feature law `classCondMeasure D k` is a finite measure. -/
instance instIsFiniteMeasureClassCondMeasure (D : Measure (X × κ)) (k : κ) :
    IsFiniteMeasure (classCondMeasure D k) := by rw [classCondMeasure_def]; infer_instance

/-- When `D` is finite and `0 < classPrior D k`, `classCondMeasure D k` is a probability measure. -/
lemma isProbabilityMeasure_classCondMeasure (D : Measure (X × κ)) [IsFiniteMeasure D] {k : κ}
    (hpos : 0 < classPrior D k) : IsProbabilityMeasure (classCondMeasure D k) := by
  have hne : D (Prod.snd ⁻¹' {k}) ≠ 0 := by
    rw [← univ_prod_singleton_eq_preimage_snd]; intro h0
    rw [classPrior_apply, measureReal_def, h0, ENNReal.toReal_zero] at hpos; exact lt_irrefl 0 hpos
  have hcond := cond_isProbabilityMeasure (μ := D) hne
  exact ⟨by rw [classCondMeasure_def, Measure.map_apply measurable_fst MeasurableSet.univ,
    Set.preimage_univ, measure_univ]⟩

/-- Unnormalized class-`k` slice measure sending `A subseteq X` to `D(A × {k})`. -/
noncomputable def posteriorSliceMeasure (D : Measure (X × κ)) (k : κ) : Measure X :=
  (D.restrict (Set.univ ×ˢ {k})).map Prod.fst

lemma posteriorSliceMeasure_def (D : Measure (X × κ)) (k : κ) :
    posteriorSliceMeasure D k = (D.restrict (Set.univ ×ˢ {k})).map Prod.fst := by rfl

@[simp, grind =] lemma posteriorSliceMeasure_apply [MeasurableSingletonClass κ]
    (D : Measure (X × κ)) (k : κ) {A : Set X} (hA : MeasurableSet A) :
    posteriorSliceMeasure D k A = D (A ×ˢ {k}) := by
  rw [posteriorSliceMeasure_def, Measure.map_apply measurable_fst hA,
    Measure.restrict_apply' (MeasurableSet.univ.prod (measurableSet_singleton k))]
  congr 1; ext ⟨_, _⟩; simp [and_comm]

/-- When `D` is finite, `posteriorSliceMeasure D k` is a finite measure. -/
instance instIsFiniteMeasurePosteriorSliceMeasure (D : Measure (X × κ)) [IsFiniteMeasure D]
    (k : κ) : IsFiniteMeasure (posteriorSliceMeasure D k) := by
  rw [posteriorSliceMeasure_def]; infer_instance

/-- Every class slice measure is absolutely continuous with respect to the feature marginal. -/
theorem posteriorSliceMeasure_absolutelyContinuous (D : Measure (X × κ)) (k : κ) :
    posteriorSliceMeasure D k ≪ D.map Prod.fst := by
  rw [posteriorSliceMeasure_def]
  exact (Measure.map_mono Measure.restrict_le_self measurable_fst).absolutelyContinuous

/-- Summing `posteriorSliceMeasure D k` across all classes recovers the feature marginal. -/
theorem sum_posteriorSliceMeasure [MeasurableSingletonClass κ] [Fintype κ]
    (D : Measure (X × κ)) : ∑ k : κ, posteriorSliceMeasure D k = D.map Prod.fst := by
  ext A hA; rw [sum_apply, Measure.map_apply measurable_fst hA]
  simp_rw [posteriorSliceMeasure_apply D _ hA]
  rw [← measure_biUnion_finset (pairwiseDisjoint_prod_singleton Finset.univ fun _ ↦ A)
    fun k _ ↦ hA.prod (measurableSet_singleton k)]; congr 1; ext ⟨_, _⟩; simp

/-- Decomposition of `posteriorSliceMeasure D k` as prior times class-conditional law. -/
theorem posteriorSliceMeasure_eq_smul_classCondMeasure (D : Measure (X × κ)) [IsFiniteMeasure D]
    (k : κ) :
    posteriorSliceMeasure D k = ENNReal.ofReal (classPrior D k) • classCondMeasure D k := by
  have hs := univ_prod_singleton_eq_preimage_snd (X := X) k
  have hr : ENNReal.ofReal (classPrior D k) = D (Prod.snd ⁻¹' {k}) := by
    rw [classPrior_apply, measureReal_def, hs, ENNReal.ofReal_toReal (measure_ne_top D _)]
  rw [posteriorSliceMeasure_def, classCondMeasure_def, ProbabilityTheory.cond, hr, hs]
  rcases eq_or_ne (D (Prod.snd ⁻¹' {k})) 0 with h0 | hne
  · simp [h0, Measure.restrict_eq_zero.mpr h0]
  · rw [← Measure.map_smul _ measurable_fst.aemeasurable, smul_smul,
      ENNReal.mul_inv_cancel hne (measure_ne_top D _), one_smul]

/-- Marginal mixture decomposition `D.map Prod.fst = ∑ k, π_k • D_k`. -/
theorem map_fst_eq_sum_classPrior_smul_classCondMeasure [MeasurableSingletonClass κ] [Fintype κ]
    (D : Measure (X × κ)) [IsFiniteMeasure D] :
    D.map Prod.fst = ∑ k : κ, ENNReal.ofReal (classPrior D k) • classCondMeasure D k := by
  rw [← sum_posteriorSliceMeasure D]
  exact Finset.sum_congr rfl fun k _ ↦ posteriorSliceMeasure_eq_smul_classCondMeasure D k

private lemma rnDeriv_sum_posteriorSliceMeasure_ae (D : Measure (X × κ)) [IsFiniteMeasure D]
    (s : Finset κ) :
    (∑ j ∈ s, posteriorSliceMeasure D j).rnDeriv (D.map Prod.fst) =ᵐ[D.map Prod.fst]
      ∑ j ∈ s, (posteriorSliceMeasure D j).rnDeriv (D.map Prod.fst) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hfin : IsFiniteMeasure (∑ j ∈ s, posteriorSliceMeasure D j) :=
      ⟨by rw [sum_apply]; exact ENNReal.sum_lt_top.mpr fun j _ ↦ measure_lt_top _ _⟩
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    filter_upwards [Measure.rnDeriv_add (posteriorSliceMeasure D a)
      (∑ j ∈ s, posteriorSliceMeasure D j) (D.map Prod.fst), ih] with x hadd hih
    simp only [Pi.add_apply, Finset.sum_apply] at hadd hih ⊢; rw [hadd, hih]

section PosteriorProb
variable [Fintype κ]

/-- Posterior class probability `y_k(x) = ℙ_D(c = k | x)`. -/
noncomputable def posteriorProb (D : Measure (X × κ)) (x : X) (k : κ) : ℝ :=
  let s := ∑ j : κ, ((posteriorSliceMeasure D j).rnDeriv (D.map Prod.fst) x).toReal
  if s = 0 then (Fintype.card κ : ℝ)⁻¹
  else ((posteriorSliceMeasure D k).rnDeriv (D.map Prod.fst) x).toReal / s

lemma posteriorProb_def (D : Measure (X × κ)) (x : X) (k : κ) : posteriorProb D x k =
    let s := ∑ j : κ, ((posteriorSliceMeasure D j).rnDeriv (D.map Prod.fst) x).toReal
    if s = 0 then (Fintype.card κ : ℝ)⁻¹
    else ((posteriorSliceMeasure D k).rnDeriv (D.map Prod.fst) x).toReal / s := by rfl

/-- Posterior class probabilities are nonnegative. -/
lemma posteriorProb_nonneg (D : Measure (X × κ)) (x : X) (k : κ) : 0 ≤ posteriorProb D x k := by
  rw [posteriorProb_def]; dsimp only; split_ifs
  · positivity
  · exact div_nonneg ENNReal.toReal_nonneg (Finset.sum_nonneg fun _ _ ↦ ENNReal.toReal_nonneg)

/-- Over a nonempty finite class space, `posteriorProb D x` sums to `1`. -/
@[simp, grind =] theorem sum_posteriorProb_eq_one [Nonempty κ] (D : Measure (X × κ)) (x : X) :
    ∑ k : κ, posteriorProb D x k = 1 := by
  simp only [posteriorProb_def]
  set s := ∑ j : κ, ((posteriorSliceMeasure D j).rnDeriv (D.map Prod.fst) x).toReal
  by_cases hs : s = 0
  · simp only [hs, ↓reduceIte, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    exact mul_inv_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
  · simp only [hs, ↓reduceIte, ← Finset.sum_div]; exact div_self hs

/-- Every coordinate of `posteriorProb D x` is bounded above by `1`. -/
lemma posteriorProb_le_one (D : Measure (X × κ)) (x : X) (k : κ) :
    posteriorProb D x k ≤ 1 := by
  have hne : Nonempty κ := ⟨k⟩
  exact sum_posteriorProb_eq_one D x ▸
    Finset.single_le_sum (fun j _ ↦ posteriorProb_nonneg D x j) (Finset.mem_univ k)

/-- `posteriorProb D x` always lies in the standard probability simplex in `ℝ^κ`. -/
theorem posteriorProb_mem_stdSimplex [Nonempty κ] (D : Measure (X × κ)) (x : X) :
    posteriorProb D x ∈ Set.range (fun t : Convexity.StdSimplex ℝ κ ↦ ⇑t.weights) :=
  Convexity.StdSimplex.mem_range_toFun_comp_weights_iff.mpr
    ⟨posteriorProb_nonneg D x, sum_posteriorProb_eq_one D x⟩

/-- Each coordinate `x ↦ posteriorProb D x k` is measurable. -/
@[fun_prop] lemma measurable_posteriorProb (D : Measure (X × κ)) (k : κ) :
    Measurable (fun x ↦ posteriorProb D x k) := by
  have hr : ∀ j : κ,
      Measurable (fun x ↦ ((posteriorSliceMeasure D j).rnDeriv (D.map Prod.fst) x).toReal) :=
    fun j ↦ ((posteriorSliceMeasure D j).measurable_rnDeriv (D.map Prod.fst)).ennreal_toReal
  have hs := Finset.measurable_sum Finset.univ fun j _ ↦ hr j
  exact Measurable.ite (measurableSet_eq_fun hs measurable_const) measurable_const ((hr k).div hs)

/-- `posteriorProb D · k` is integrable under every finite measure on `X`. -/
lemma integrable_posteriorProb (D : Measure (X × κ)) (μ : Measure X) [IsFiniteMeasure μ]
    (k : κ) : Integrable (fun x ↦ posteriorProb D x k) μ := by
  refine (integrable_const (1 : ℝ)).mono' (measurable_posteriorProb D k).aestronglyMeasurable ?_
  filter_upwards with x
  rw [Real.norm_of_nonneg (posteriorProb_nonneg D x k)]; exact posteriorProb_le_one D x k

/-- Almost-everywhere Radon–Nikodym characterization of `posteriorProb`. -/
theorem posteriorProb_ae_eq_toReal_rnDeriv [MeasurableSingletonClass κ] (D : Measure (X × κ))
    [IsFiniteMeasure D] (k : κ) : (fun x ↦ posteriorProb D x k) =ᵐ[D.map Prod.fst]
      fun x ↦ ((posteriorSliceMeasure D k).rnDeriv (D.map Prod.fst) x).toReal := by
  have hrn := rnDeriv_sum_posteriorSliceMeasure_ae D Finset.univ
  rw [show ∑ j ∈ Finset.univ, posteriorSliceMeasure D j = D.map Prod.fst from
    sum_posteriorSliceMeasure D] at hrn
  filter_upwards [hrn, (D.map Prod.fst).rnDeriv_self, ae_all_iff.mpr fun j ↦
    (posteriorSliceMeasure D j).rnDeriv_ne_top (D.map Prod.fst)] with x hsum hself hfin
  have h1 : ∑ j : κ, ((posteriorSliceMeasure D j).rnDeriv (D.map Prod.fst) x).toReal = 1 := by
    rw [← ENNReal.toReal_sum (fun j _ ↦ hfin j), show ∑ j : κ,
      (posteriorSliceMeasure D j).rnDeriv (D.map Prod.fst) x = 1 by
        simpa only [Finset.sum_apply] using hsum.symm.trans hself, ENNReal.toReal_one]
  simp only [posteriorProb_def, h1, one_ne_zero, ↓reduceIte, div_one]

/-- Regular conditional probability identity `∫ x in A, y_k(x) dD_X = D.real(A × {k})`. -/
theorem setIntegral_posteriorProb_eq [MeasurableSingletonClass κ] (D : Measure (X × κ))
    [IsFiniteMeasure D] (k : κ) {A : Set X} (hA : MeasurableSet A) :
    ∫ x in A, posteriorProb D x k ∂(D.map Prod.fst) = D.real (A ×ˢ {k}) := by
  rw [setIntegral_congr_ae hA ((posteriorProb_ae_eq_toReal_rnDeriv D k).mono fun _ hx _ ↦ hx),
    Measure.setIntegral_toReal_rnDeriv (posteriorSliceMeasure_absolutelyContinuous D k) A,
    measureReal_def, posteriorSliceMeasure_apply D k hA, ← measureReal_def]

/-- Law of total expectation recovering `classPrior D k` by integrating `posteriorProb D x k`. -/
theorem integral_posteriorProb_eq_classPrior [MeasurableSingletonClass κ] (D : Measure (X × κ))
    [IsFiniteMeasure D] (k : κ) :
    ∫ x, posteriorProb D x k ∂(D.map Prod.fst) = classPrior D k := by
  rw [← setIntegral_univ, setIntegral_posteriorProb_eq D k MeasurableSet.univ, classPrior_apply]
end PosteriorProb

/-- Joint feature-label measure generated by priors `π` and `μ`-densities `f`. -/
noncomputable def mixtureJointMeasure [Fintype κ] (μ : Measure X) (π : κ → ℝ)
    (f : κ → X → ℝ) : Measure (X × κ) :=
  ∑ k : κ, ENNReal.ofReal (π k) •
    ((μ.withDensity fun x ↦ ENNReal.ofReal (f k x)).map fun x ↦ (x, k))

lemma mixtureJointMeasure_def [Fintype κ] (μ : Measure X) (π : κ → ℝ) (f : κ → X → ℝ) :
    mixtureJointMeasure μ π f = ∑ k : κ, ENNReal.ofReal (π k) •
      ((μ.withDensity fun x ↦ ENNReal.ofReal (f k x)).map fun x ↦ (x, k)) := by rfl

private lemma integrable_of_integral_eq_one {μ : Measure X} {g : X → ℝ}
    (hg : ∫ x, g x ∂μ = 1) : Integrable g μ := by
  by_contra hnot; rw [integral_undef hnot] at hg; exact zero_ne_one hg

private lemma withDensity_ofReal_univ_eq_one {μ : Measure X} {g : X → ℝ} (hg_nn : ∀ x, 0 ≤ g x)
    (hg_one : ∫ x, g x ∂μ = 1) : (μ.withDensity fun x ↦ ENNReal.ofReal (g x)) Set.univ = 1 := by
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal (integrable_of_integral_eq_one hg_one)
      (ae_of_all _ hg_nn), hg_one, ENNReal.ofReal_one]

/-- When `π` is a probability vector and each `f k` is a `μ`-probability density,
`mixtureJointMeasure μ π f` is a probability measure. -/
theorem isProbabilityMeasure_mixtureJointMeasure [Fintype κ] {μ : Measure X} {π : κ → ℝ}
    {f : κ → X → ℝ} (hπ_nn : ∀ k, 0 ≤ π k) (hπ_sum : ∑ k, π k = 1) (hf_nn : ∀ k x, 0 ≤ f k x)
    (hf_int : ∀ k, ∫ x, f k x ∂μ = 1) : IsProbabilityMeasure (mixtureJointMeasure μ π f) := by
  refine ⟨?_⟩; rw [mixtureJointMeasure_def, sum_apply]
  have ht : ∀ k : κ, (ENNReal.ofReal (π k) •
      ((μ.withDensity fun x ↦ ENNReal.ofReal (f k x)).map fun x ↦ (x, k))) Set.univ =
      ENNReal.ofReal (π k) := fun k ↦ by
    have hmk : Measurable (fun x : X ↦ (x, k)) := by fun_prop
    rw [smul_apply, smul_eq_mul, Measure.map_apply hmk MeasurableSet.univ, Set.preimage_univ,
      withDensity_ofReal_univ_eq_one (hf_nn k) (hf_int k), mul_one]
  simp_rw [ht]; rw [← ENNReal.ofReal_sum_of_nonneg (fun k _ ↦ hπ_nn k), hπ_sum, ENNReal.ofReal_one]

section MixtureModel
variable [MeasurableSingletonClass κ] [Fintype κ]

private lemma posteriorSliceMeasure_mixtureJointMeasure (μ : Measure X) (π : κ → ℝ)
    (f : κ → X → ℝ) (k : κ) : posteriorSliceMeasure (mixtureJointMeasure μ π f) k =
      ENNReal.ofReal (π k) • μ.withDensity (fun x ↦ ENNReal.ofReal (f k x)) := by
  classical
  ext A hA; rw [posteriorSliceMeasure_apply _ k hA, mixtureJointMeasure_def, sum_apply]
  have ht : ∀ j : κ, (ENNReal.ofReal (π j) •
      ((μ.withDensity fun x ↦ ENNReal.ofReal (f j x)).map fun x ↦ (x, j))) (A ×ˢ {k}) =
      if j = k then ENNReal.ofReal (π k) * (μ.withDensity fun x ↦ ENNReal.ofReal (f k x)) A
      else 0 := fun j ↦ by
    have hmj : Measurable (fun x : X ↦ (x, j)) := by fun_prop
    rw [smul_apply, smul_eq_mul, Measure.map_apply hmj (hA.prod (measurableSet_singleton k))]
    by_cases hjk : j = k
    · subst hjk; simp [show (fun x : X ↦ (x, j)) ⁻¹' (A ×ˢ {j}) = A by ext; simp]
    · simp [hjk, show (fun x : X ↦ (x, j)) ⁻¹' (A ×ˢ {k}) = ∅ by ext; simp [hjk]]
  simp_rw [ht]; simp [smul_eq_mul]

variable {μ : Measure X} {π : κ → ℝ} {f : κ → X → ℝ}

private lemma posteriorSliceMeasure_mixtureJointMeasure_eq_withDensity
    (hπ_nn : ∀ k, 0 ≤ π k) (k : κ) : posteriorSliceMeasure (mixtureJointMeasure μ π f) k =
      μ.withDensity (fun x ↦ ENNReal.ofReal (bayesDiscriminant π f k x)) := by
  rw [posteriorSliceMeasure_mixtureJointMeasure, ← withDensity_smul' _ _ ENNReal.ofReal_ne_top]
  congr 1; ext x; rw [Pi.smul_apply, smul_eq_mul, ← ENNReal.ofReal_mul (hπ_nn k)]; simp

/-- The class prior of `mixtureJointMeasure μ π f` at `k` equals `π k`. -/
theorem classPrior_mixtureJointMeasure {k : κ} (hπ_nn : 0 ≤ π k) (hf_nn : ∀ x, 0 ≤ f k x)
    (hf_int : ∫ x, f k x ∂μ = 1) : classPrior (mixtureJointMeasure μ π f) k = π k := by
  rw [classPrior_apply, measureReal_def, ← posteriorSliceMeasure_apply _ k MeasurableSet.univ,
    posteriorSliceMeasure_mixtureJointMeasure, smul_apply, smul_eq_mul,
    withDensity_ofReal_univ_eq_one hf_nn hf_int, mul_one, ENNReal.toReal_ofReal hπ_nn]

/-- When `0 < π k`, `classCondMeasure (mixtureJointMeasure μ π f) k` equals
`μ.withDensity (ENNReal.ofReal ∘ f k)`. -/
theorem classCondMeasure_mixtureJointMeasure {k : κ} (hπ_pos : 0 < π k) (hf_nn : ∀ x, 0 ≤ f k x)
    (hf_int : ∫ x, f k x ∂μ = 1) : classCondMeasure (mixtureJointMeasure μ π f) k =
      μ.withDensity (fun x ↦ ENNReal.ofReal (f k x)) := by
  have hs := (univ_prod_singleton_eq_preimage_snd (X := X) k).symm
  have hmk : mixtureJointMeasure μ π f (Set.univ ×ˢ {k}) = ENNReal.ofReal (π k) := by
    rw [← posteriorSliceMeasure_apply _ k MeasurableSet.univ,
      posteriorSliceMeasure_mixtureJointMeasure, smul_apply, smul_eq_mul,
      withDensity_ofReal_univ_eq_one hf_nn hf_int, mul_one]
  rw [classCondMeasure_def, ProbabilityTheory.cond, hs, hmk,
    Measure.map_smul _ measurable_fst.aemeasurable, ← posteriorSliceMeasure_def,
    posteriorSliceMeasure_mixtureJointMeasure, smul_smul,
    ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr hπ_pos).ne' ENNReal.ofReal_ne_top, one_smul]

/-- The feature marginal of `mixtureJointMeasure μ π f` has density `bayesMarginalDensity π f`. -/
theorem map_fst_mixtureJointMeasure (hπ_nn : ∀ k, 0 ≤ π k) (hf_meas : ∀ k, Measurable (f k))
    (hf_nn : ∀ k x, 0 ≤ f k x) : (mixtureJointMeasure μ π f).map Prod.fst =
      μ.withDensity (fun x ↦ ENNReal.ofReal (bayesMarginalDensity π f x)) := by
  rw [← sum_posteriorSliceMeasure (mixtureJointMeasure μ π f)]
  simp_rw [posteriorSliceMeasure_mixtureJointMeasure_eq_withDensity hπ_nn]
  ext A hA; simp only [sum_apply, withDensity_apply _ hA]
  rw [← lintegral_finsetSum Finset.univ fun k _ ↦ by
    simp only [bayesDiscriminant_apply]; exact ((hf_meas k).const_mul (π k)).ennreal_ofReal]
  refine lintegral_congr fun x ↦ ?_; rw [bayesMarginalDensity_apply,
    ENNReal.ofReal_sum_of_nonneg fun k _ ↦ by
      rw [bayesDiscriminant_apply]; exact mul_nonneg (hπ_nn k) (hf_nn k x)]

private lemma ae_bayesMarginalDensity_pos (hπ_nn : ∀ k, 0 ≤ π k) (hf_meas : ∀ k, Measurable (f k))
    (hf_nn : ∀ k x, 0 ≤ f k x) :
    ∀ᵐ x ∂((mixtureJointMeasure μ π f).map Prod.fst), 0 < bayesMarginalDensity π f x := by
  have hms : MeasurableSet {x | bayesMarginalDensity π f x = 0} :=
    measurableSet_eq_fun (measurable_bayesMarginalDensity (π := π) hf_meas) measurable_const
  have hset : {x | ¬ 0 < bayesMarginalDensity π f x} = {x | bayesMarginalDensity π f x = 0} := by
    ext x; change ¬ 0 < bayesMarginalDensity π f x ↔ bayesMarginalDensity π f x = 0
    exact ⟨fun h ↦ le_antisymm (not_lt.mp h) (nonneg_bayesMarginalDensity hπ_nn hf_nn x),
      fun h ↦ by rw [h]; exact lt_irrefl 0⟩
  rw [ae_iff, hset, map_fst_mixtureJointMeasure hπ_nn hf_meas hf_nn, withDensity_apply _ hms,
    show ∫⁻ x in {x | bayesMarginalDensity π f x = 0},
        ENNReal.ofReal (bayesMarginalDensity π f x) ∂μ =
      ∫⁻ _ in {x | bayesMarginalDensity π f x = 0}, 0 ∂μ from
      setLIntegral_congr_fun hms fun x hx ↦ by
        change bayesMarginalDensity π f x = 0 at hx; rw [hx, ENNReal.ofReal_zero], lintegral_zero]

/-- Bayes' rule for `mixtureJointMeasure μ π f` almost everywhere under `D.map Prod.fst`. -/
theorem posteriorProb_mixtureJointMeasure_ae_eq [SigmaFinite μ] (hπ_nn : ∀ k, 0 ≤ π k)
    (hπ_sum : ∑ k, π k = 1) (hf_meas : ∀ k, Measurable (f k)) (hf_nn : ∀ k x, 0 ≤ f k x)
    (hf_int : ∀ k, ∫ x, f k x ∂μ = 1) (k : κ) : ∀ᵐ x ∂((mixtureJointMeasure μ π f).map Prod.fst),
      posteriorProb (mixtureJointMeasure μ π f) x k = bayesPosterior π f k x := by
  set D := mixtureJointMeasure μ π f
  have hD_prob := isProbabilityMeasure_mixtureJointMeasure hπ_nn hπ_sum hf_nn hf_int
  have hmarg := map_fst_mixtureJointMeasure (μ := μ) hπ_nn hf_meas hf_nn
  have hac : D.map Prod.fst ≪ μ := hmarg ▸ withDensity_absolutelyContinuous μ _
  have hrn_m : (D.map Prod.fst).rnDeriv μ =ᵐ[μ]
      fun x ↦ ENNReal.ofReal (bayesMarginalDensity π f x) :=
    hmarg ▸ Measure.rnDeriv_withDensity μ (measurable_bayesMarginalDensity hf_meas).ennreal_ofReal
  have hrn_s : (posteriorSliceMeasure D k).rnDeriv μ =ᵐ[μ]
      fun x ↦ ENNReal.ofReal (bayesDiscriminant π f k x) :=
    posteriorSliceMeasure_mixtureJointMeasure_eq_withDensity (μ := μ) (f := f) hπ_nn k ▸
      Measure.rnDeriv_withDensity μ (by
        simp only [bayesDiscriminant_apply]; exact ((hf_meas k).const_mul (π k)).ennreal_ofReal)
  filter_upwards [posteriorProb_ae_eq_toReal_rnDeriv D k,
    ae_bayesMarginalDensity_pos hπ_nn hf_meas hf_nn, hac hrn_m, hac hrn_s,
    hac (Measure.rnDeriv_mul_rnDeriv (posteriorSliceMeasure_absolutelyContinuous D k))]
    with x hpost hpos hrm hrs hch
  have htoReal := congrArg ENNReal.toReal (show (posteriorSliceMeasure D k).rnDeriv
      (D.map Prod.fst) x * ENNReal.ofReal (bayesMarginalDensity π f x) =
      ENNReal.ofReal (bayesDiscriminant π f k x) by rw [← hrm, ← hrs]; exact hch)
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hpos.le, ENNReal.toReal_ofReal
    (by rw [bayesDiscriminant_apply]; exact mul_nonneg (hπ_nn k) (hf_nn k x))] at htoReal
  rw [hpost, bayesPosterior_apply, eq_div_iff hpos.ne']; exact htoReal

/-- Class-conditional Bayes' rule when `0 < π i`. -/
theorem posteriorProb_mixtureJointMeasure_classCondMeasure_ae_eq [SigmaFinite μ]
    (hπ_nn : ∀ k, 0 ≤ π k) (hπ_sum : ∑ k, π k = 1) (hf_meas : ∀ k, Measurable (f k))
    (hf_nn : ∀ k x, 0 ≤ f k x) (hf_int : ∀ k, ∫ x, f k x ∂μ = 1) {i : κ} (hπi : 0 < π i)
    (k : κ) : ∀ᵐ x ∂(classCondMeasure (mixtureJointMeasure μ π f) i),
      posteriorProb (mixtureJointMeasure μ π f) x k = bayesPosterior π f k x := by
  set D := mixtureJointMeasure μ π f
  have hD_prob := isProbabilityMeasure_mixtureJointMeasure hπ_nn hπ_sum hf_nn hf_int
  have hπi_p : 0 < classPrior D i := by
    rwa [classPrior_mixtureJointMeasure (hπ_nn i) (hf_nn i) (hf_int i)]
  have heq : classCondMeasure D i =
      (ENNReal.ofReal (classPrior D i))⁻¹ • posteriorSliceMeasure D i := by
    rw [posteriorSliceMeasure_eq_smul_classCondMeasure D i, smul_smul,
      ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr hπi_p).ne' ENNReal.ofReal_ne_top, one_smul]
  exact (heq ▸ Measure.smul_absolutelyContinuous.trans
    (posteriorSliceMeasure_absolutelyContinuous D i))
    (posteriorProb_mixtureJointMeasure_ae_eq hπ_nn hπ_sum hf_meas hf_nn hf_int k)
end MixtureModel
end ClassPriorsAndPosteriors

section BesicovitchPosteriorLimit

private lemma measureReal_withDensity_ofReal {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {g : X → ℝ} {B : Set X} (hB : MeasurableSet B) (hg_int : Integrable g μ)
    (hg_nn : ∀ x, 0 ≤ g x) :
    (μ.withDensity fun x ↦ ENNReal.ofReal (g x)).real B = ∫ x in B, g x ∂μ := by
  rw [measureReal_def, withDensity_apply _ hB,
    ← ofReal_integral_eq_lintegral_ofReal hg_int.integrableOn (ae_of_all _ hg_nn),
    ENNReal.toReal_ofReal (integral_nonneg hg_nn)]

/-- Euclidean closed-ball differentiation of posterior class probabilities
(`\eqref{eqn:prob_expanded}`) on `EuclideanSpace ℝ (Fin d)`. -/
theorem ae_tendsto_closedBall_posterior_mixtureJointMeasure {d : ℕ} {κ : Type*}
    [MeasurableSpace κ] [MeasurableSingletonClass κ] [Fintype κ] {π : κ → ℝ}
    {f : κ → EuclideanSpace ℝ (Fin d) → ℝ} (hπ_nn : ∀ k, 0 ≤ π k) (hf_meas : ∀ k, Measurable (f k))
    (hf_nn : ∀ k x, 0 ≤ f k x) (hf_int : ∀ k, ∫ x, f k x ∂volume = 1) (j : κ) :
    let D := mixtureJointMeasure (volume : Measure (EuclideanSpace ℝ (Fin d))) π f
    ∀ᵐ x ∂(D.map Prod.fst), Tendsto (fun ε : ℝ ↦
      D.real (Metric.closedBall x ε ×ˢ {j}) / (D.map Prod.fst).real (Metric.closedBall x ε))
      (𝓝[>] 0) (𝓝 (bayesPosterior π f j x)) := by
  intro D
  have hg_int : Integrable (bayesDiscriminant π f j) volume := by
    rw [show bayesDiscriminant π f j = fun x ↦ π j * f j x by ext x; simp]
    exact (integrable_of_integral_eq_one (hf_int j)).const_mul (π j)
  have hm_int : Integrable (bayesMarginalDensity π f) volume := by
    rw [show bayesMarginalDensity π f = fun x ↦ ∑ k : κ, π k * f k x by
      ext x; simp [bayesMarginalDensity_apply]]
    exact integrable_finsetSum Finset.univ fun k _ ↦
      (integrable_of_integral_eq_one (hf_int k)).const_mul (π k)
  have hac : D.map Prod.fst ≪ volume :=
    (map_fst_mixtureJointMeasure hπ_nn hf_meas hf_nn) ▸ withDensity_absolutelyContinuous volume _
  filter_upwards [hac (Besicovitch.ae_tendsto_average_closedBall volume hg_int.locallyIntegrable),
    hac (Besicovitch.ae_tendsto_average_closedBall volume hm_int.locallyIntegrable),
    ae_bayesMarginalDensity_pos (μ := volume) hπ_nn hf_meas hf_nn] with x hxg hxm hmpos
  refine (bayesPosterior_apply π f j x ▸ hxg.div hxm hmpos.ne').congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
  set B : Set (EuclideanSpace ℝ (Fin d)) := Metric.closedBall x ε
  have hB_pos : 0 < volume.real B := ENNReal.toReal_pos
    (Metric.measure_closedBall_pos volume x hε).ne' (isCompact_closedBall x ε).measure_lt_top.ne
  have hnum : D.real (B ×ˢ {j}) = ∫ z in B, bayesDiscriminant π f j z ∂volume := by
    rw [measureReal_def, ← posteriorSliceMeasure_apply D j measurableSet_closedBall,
      posteriorSliceMeasure_mixtureJointMeasure_eq_withDensity hπ_nn j, ← measureReal_def,
      measureReal_withDensity_ofReal measurableSet_closedBall hg_int
        (fun z ↦ by rw [bayesDiscriminant_apply]; exact mul_nonneg (hπ_nn j) (hf_nn j z))]
  have hden : (D.map Prod.fst).real B = ∫ z in B, bayesMarginalDensity π f z ∂volume := by
    rw [map_fst_mixtureJointMeasure hπ_nn hf_meas hf_nn, measureReal_withDensity_ofReal
      measurableSet_closedBall hm_int (nonneg_bayesMarginalDensity hπ_nn hf_nn)]
  dsimp only [Pi.div_apply]; rw [setAverage_eq, setAverage_eq, smul_eq_mul, smul_eq_mul, hnum, hden,
    mul_div_mul_left _ _ (inv_ne_zero hB_pos.ne')]
end BesicovitchPosteriorLimit

/-! ### Section 2.1 & 2.3: Class collisions, the collision matrix, and Proposition 1 -/

section CollisionsAndMatrix
variable {X κ : Type*}

/-- Class collision between `(x, c)` and `(x', c')`. -/
def IsClassCollision (p q : X × κ) : Prop := p.1 = q.1 ∧ p.2 ≠ q.2

lemma isClassCollision_def (p q : X × κ) : IsClassCollision p q = (p.1 = q.1 ∧ p.2 ≠ q.2) := by rfl

@[simp, grind =] lemma isClassCollision_iff (p q : X × κ) :
    IsClassCollision p q ↔ p.1 = q.1 ∧ p.2 ≠ q.2 := by rfl

/-- Zero raw collision probability under independent draws when `D.map Prod.fst` is atomless. -/
theorem prod_isClassCollision_eq_zero [MeasurableSpace X] [MeasurableEq X] [MeasurableSpace κ]
    (D : Measure (X × κ)) [IsFiniteMeasure D] [NullSingletonClass (D.map Prod.fst)] :
    (D.prod D) {pq : (X × κ) × (X × κ) | IsClassCollision pq.1 pq.2} = 0 := by
  set μ : Measure X := D.map Prod.fst
  have hdiag : (μ.prod μ) (Set.diagonal X) = 0 := by
    rw [Measure.prod_apply measurableSet_diagonal]
    simp [fun x : X ↦ show μ (Prod.mk x ⁻¹' Set.diagonal X) = 0 by
      rw [show Prod.mk x ⁻¹' Set.diagonal X = {x} by ext _; simp [eq_comm], measure_singleton]]
  have hsub : {pq : (X × κ) × (X × κ) | IsClassCollision pq.1 pq.2} ⊆
      Prod.map Prod.fst Prod.fst ⁻¹' Set.diagonal X := fun ⟨_, _⟩ h ↦ h.1
  refine measure_mono_null hsub ?_
  rw [← Measure.map_apply (measurable_fst.prodMap measurable_fst) measurableSet_diagonal,
    ← Measure.map_prod_map D D measurable_fst measurable_fst]; exact hdiag

section MatrixProps
variable [MeasurableSpace X] [MeasurableSpace κ] [Fintype κ]

/-- Collision matrix `S : Matrix κ κ ℝ`. -/
noncomputable def collisionMatrix (D : Measure (X × κ)) : Matrix κ κ ℝ :=
  Matrix.of fun i j ↦ ∫ x, posteriorProb D x j ∂(classCondMeasure D i)

lemma collisionMatrix_def (D : Measure (X × κ)) :
    collisionMatrix D = Matrix.of fun i j ↦ ∫ x, posteriorProb D x j ∂(classCondMeasure D i) := by
  rfl

@[simp, grind =] lemma collisionMatrix_apply (D : Measure (X × κ)) (i j : κ) :
    collisionMatrix D i j = ∫ x, posteriorProb D x j ∂(classCondMeasure D i) := by rfl

/-- Entries of `collisionMatrix D` are nonnegative. -/
lemma collisionMatrix_nonneg (D : Measure (X × κ)) (i j : κ) : 0 ≤ collisionMatrix D i j :=
  integral_nonneg fun x ↦ posteriorProb_nonneg D x j

/-- Each row `i` of `collisionMatrix D` sums to `1` whenever `0 < classPrior D i`. -/
theorem sum_collisionMatrix_row_eq_one (D : Measure (X × κ)) [IsFiniteMeasure D] {i : κ}
    (hpos : 0 < classPrior D i) : ∑ j : κ, collisionMatrix D i j = 1 := by
  have hne : Nonempty κ := ⟨i⟩; have hcond_i := isProbabilityMeasure_classCondMeasure D hpos
  simp only [collisionMatrix_apply]
  rw [← integral_finsetSum Finset.univ
    fun j _ ↦ integrable_posteriorProb D (classCondMeasure D i) j]; simp [sum_posteriorProb_eq_one]

/-- Row-stochasticity of `collisionMatrix D` when all class priors are positive. -/
theorem collisionMatrix_mem_rowStochastic [DecidableEq κ] (D : Measure (X × κ))
    [IsProbabilityMeasure D] (hpos : ∀ k : κ, 0 < classPrior D k) :
    collisionMatrix D ∈ Matrix.rowStochastic ℝ κ :=
  Matrix.mem_rowStochastic_iff_sum.mpr
    ⟨collisionMatrix_nonneg D, fun i ↦ sum_collisionMatrix_row_eq_one D (hpos i)⟩

/-- Detailed-balance integral identity `π_i * S_{i, j} = ∫ x, y_i(x) * y_j(x) dD_X`. -/
theorem classPrior_mul_collisionMatrix [MeasurableSingletonClass κ] (D : Measure (X × κ))
    [IsFiniteMeasure D] (i j : κ) : classPrior D i * collisionMatrix D i j =
      ∫ x, posteriorProb D x i * posteriorProb D x j ∂(D.map Prod.fst) := by
  have hslice : ∫ x, posteriorProb D x j ∂(posteriorSliceMeasure D i) =
      classPrior D i * collisionMatrix D i j := by
    rw [posteriorSliceMeasure_eq_smul_classCondMeasure D i, integral_smul_measure,
      ENNReal.toReal_ofReal (classPrior_nonneg D i), smul_eq_mul, collisionMatrix_apply]
  rw [← hslice, ← integral_toReal_rnDeriv_mul (posteriorSliceMeasure_absolutelyContinuous D i)]
  refine integral_congr_ae ?_; filter_upwards [posteriorProb_ae_eq_toReal_rnDeriv D i] with _ hx
  rw [hx]

/-- Detailed-balance symmetry `π_i * S_{i, j} = π_j * S_{j, i}`. -/
theorem classPrior_mul_collisionMatrix_comm [MeasurableSingletonClass κ] (D : Measure (X × κ))
    [IsFiniteMeasure D] (i j : κ) :
    classPrior D i * collisionMatrix D i j = classPrior D j * collisionMatrix D j i := by
  rw [classPrior_mul_collisionMatrix, classPrior_mul_collisionMatrix]; congr 1; ext _; ring

/-- Symmetry of `collisionMatrix D` under uniform priors. -/
theorem collisionMatrix_isSymm_of_uniform [MeasurableSingletonClass κ] (D : Measure (X × κ))
    [IsProbabilityMeasure D] (hunif : ∀ k : κ, classPrior D k = (Fintype.card κ : ℝ)⁻¹) :
    (collisionMatrix D).IsSymm := by
  ext i j; have hne : Nonempty κ := ⟨i⟩; rw [Matrix.transpose_apply]
  have hcomm := classPrior_mul_collisionMatrix_comm D j i; rw [hunif j, hunif i] at hcomm
  exact mul_left_cancel₀ (inv_ne_zero (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)) hcomm

/-- Double stochasticity of `collisionMatrix D` under uniform priors. -/
theorem collisionMatrix_mem_doublyStochastic_of_uniform [MeasurableSingletonClass κ]
    [DecidableEq κ] (D : Measure (X × κ)) [IsProbabilityMeasure D]
    (hunif : ∀ k : κ, classPrior D k = (Fintype.card κ : ℝ)⁻¹) :
    collisionMatrix D ∈ doublyStochastic ℝ κ := by
  have hrow := collisionMatrix_mem_rowStochastic D fun k ↦ by
    have hne : Nonempty κ := ⟨k⟩; rw [hunif k]
    exact inv_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos)
  rw [mem_doublyStochastic_iff_mem_rowStochastic_and_mem_colStochastic,
    ← Matrix.transpose_mem_rowStochastic_iff_mem_colStochastic,
    (collisionMatrix_isSymm_of_uniform D hunif).eq]; exact ⟨hrow, hrow⟩

/-- Dominating-density formula for `collisionMatrix` (`\eqref{eqn:element_expanded}`). -/
theorem collisionMatrix_mixtureJointMeasure [MeasurableSingletonClass κ] {μ : Measure X}
    [SigmaFinite μ] {π : κ → ℝ} {f : κ → X → ℝ} (hπ_pos : ∀ k, 0 < π k) (hπ_sum : ∑ k, π k = 1)
    (hf_meas : ∀ k, Measurable (f k)) (hf_nn : ∀ k x, 0 ≤ f k x)
    (hf_int : ∀ k, ∫ x, f k x ∂μ = 1) (i j : κ) :
    collisionMatrix (mixtureJointMeasure μ π f) i j =
      π j * ∫ x, f i x * f j x / (∑ k : κ, π k * f k x) ∂μ := by
  rw [collisionMatrix_apply, integral_congr_ae
      (posteriorProb_mixtureJointMeasure_classCondMeasure_ae_eq (fun k ↦ (hπ_pos k).le) hπ_sum
        hf_meas hf_nn hf_int (hπ_pos i) j),
    classCondMeasure_mixtureJointMeasure (hπ_pos i) (hf_nn i) (hf_int i),
    integral_withDensity_eq_integral_toReal_smul (hf_meas i).ennreal_ofReal
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top),
    show (fun x ↦ (ENNReal.ofReal (f i x)).toReal • bayesPosterior π f j x) =
      fun x ↦ π j * (f i x * f j x / ∑ k : κ, π k * f k x) by
        ext x; rw [ENNReal.toReal_ofReal (hf_nn i x), smul_eq_mul, bayesPosterior_apply,
          bayesDiscriminant_apply, bayesMarginalDensity_apply]
        simp only [bayesDiscriminant_apply]; ring, integral_const_mul]

/-- Uniform-prior dominating-density formula for `collisionMatrix`. -/
theorem collisionMatrix_mixtureJointMeasure_uniform [MeasurableSingletonClass κ] {μ : Measure X}
    [SigmaFinite μ] {f : κ → X → ℝ} (hf_meas : ∀ k, Measurable (f k))
    (hf_nn : ∀ k x, 0 ≤ f k x) (hf_int : ∀ k, ∫ x, f k x ∂μ = 1) (i j : κ) :
    collisionMatrix (mixtureJointMeasure μ (fun _ : κ ↦ (Fintype.card κ : ℝ)⁻¹) f) i j =
      ∫ x, f i x * f j x / (∑ k : κ, f k x) ∂μ := by
  have hne : Nonempty κ := ⟨i⟩
  have hc : (0 : ℝ) < Fintype.card κ := Nat.cast_pos.mpr Fintype.card_pos
  have hπ_sum : ∑ _ : κ, (Fintype.card κ : ℝ)⁻¹ = 1 := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_inv_cancel₀ hc.ne']
  rw [collisionMatrix_mixtureJointMeasure (fun _ ↦ inv_pos.mpr hc) hπ_sum hf_meas hf_nn hf_int i j,
    ← integral_const_mul]; congr 1; ext x
  rw [← Finset.mul_sum, div_mul_eq_div_div_swap, mul_div_cancel₀ _ (inv_ne_zero hc.ne')]
end MatrixProps

/-- Euclidean Lebesgue specialization of `\eqref{eqn:element_expanded}`. -/
theorem collisionMatrix_mixtureJointMeasure_euclidean {d K : ℕ} {π : Fin K → ℝ}
    {f : Fin K → EuclideanSpace ℝ (Fin d) → ℝ} (hπ_pos : ∀ k, 0 < π k) (hπ_sum : ∑ k, π k = 1)
    (hf_meas : ∀ k, Measurable (f k)) (hf_nn : ∀ k x, 0 ≤ f k x)
    (hf_int : ∀ k, ∫ x, f k x ∂volume = 1) (i j : Fin K) :
    collisionMatrix (mixtureJointMeasure (volume : Measure (EuclideanSpace ℝ (Fin d))) π f) i j =
      π j * ∫ x, f i x * f j x / (∑ k : Fin K, π k * f k x) ∂volume :=
  collisionMatrix_mixtureJointMeasure hπ_pos hπ_sum hf_meas hf_nn hf_int i j

/-- Euclidean Lebesgue uniform-prior specialization of `\eqref{eqn:element_expanded}`. -/
theorem collisionMatrix_mixtureJointMeasure_euclidean_uniform {d K : ℕ}
    {f : Fin K → EuclideanSpace ℝ (Fin d) → ℝ} (hf_meas : ∀ k, Measurable (f k))
    (hf_nn : ∀ k x, 0 ≤ f k x) (hf_int : ∀ k, ∫ x, f k x ∂volume = 1) (i j : Fin K) :
    collisionMatrix (mixtureJointMeasure (volume : Measure (EuclideanSpace ℝ (Fin d)))
      (fun _ : Fin K ↦ (K : ℝ)⁻¹) f) i j =
      ∫ x, f i x * f j x / (∑ k : Fin K, f k x) ∂volume := by
  simpa [Fintype.card_fin] using collisionMatrix_mixtureJointMeasure_uniform
    (μ := (volume : Measure (EuclideanSpace ℝ (Fin d)))) hf_meas hf_nn hf_int i j
end CollisionsAndMatrix

end Papers.arxiv_2411_12127
