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

public import PaperLib.InformationTheory.FDivergence.Collision
public import Papers.arxiv_2411_12127.PosteriorAndMatrix

/-!
# Bayes Classifiers, PBER, Binary Collision Divergence, and Similarity Definitions

Measure-theoretic formalization of Section 2.2 (Definitions 4–5, confusion-matrix precision and
recall, Probabilistic Bayes Error Rate, Cover–Hart bounds, and zero-uncertainty characterizations),
Section 2.3 (binary uniform-prior case study, AM–HM inequality, and Definition 6 collision
divergence), and population Definitions 7–9 (pairwise similarity, row Gramian, and expected
similarity scores) of Friedbaum, Adiga, and Tandon, *"Fine-Grained Uncertainty Quantification via
Collisions"* (`arXiv:2411.12127`).

## Main declarations

* `Papers.arxiv_2411_12127.confusionRecall`, `Papers.arxiv_2411_12127.confusionPrecision`,
  `Papers.arxiv_2411_12127.pbcKernel`,
  `Papers.arxiv_2411_12127.classCondMeasure_bind_pbcKernel_real_singleton`,
  `Papers.arxiv_2411_12127.probBayesErrorRate`,
  `Papers.arxiv_2411_12127.bayesOptimalClassifier`, `Papers.arxiv_2411_12127.bayesErrorRate`,
  `Papers.arxiv_2411_12127.bayesErrorRate_le_probBayesErrorRate`,
  `Papers.arxiv_2411_12127.probBayesErrorRate_le_two_mul_bayesErrorRate`.
* `Papers.arxiv_2411_12127.two_mul_div_add_le_add_div_two`,
  `Papers.arxiv_2411_12127.collisionMatrix_binary_uniform_zero_one`,
  `Papers.arxiv_2411_12127.one_sub_two_mul_collisionMatrix_binary_uniform_eq_collisionDiv`,
  `Papers.arxiv_2411_12127.one_sub_two_mul_collisionMatrix_binary_uniform_eq_sub_integrals`,
  `Papers.arxiv_2411_12127.collisionMatrix_uniform_Icc_zero_two_one_three`.
* `Papers.arxiv_2411_12127.posteriorSim`, `Papers.arxiv_2411_12127.collisionGramian`,
  `Papers.arxiv_2411_12127.expectedSimVec`.

## Source correspondence

Anchored to `main.tex` (`arXiv:2411.12127`):

* `\label{sec:BER}`, `\label{eqn:PBER}`: `confusionRecall`, `confusionPrecision`,
  `pbcKernel`, `classCondMeasure_bind_pbcKernel_real_singleton`, `confusionRecall_collisionMatrix`,
  `confusionPrecision_collisionMatrix`, `probBayesErrorRate`, `probBayesErrorRate_eq_one_sub_sum`,
  `probBayesErrorRate_eq_one_sub_trace_div_of_uniform`, `bayesOptimalClassifier`, `bayesErrorRate`,
  `bayesErrorRate_eq_one_sub_integral`, `bayesErrorRate_le`, `bayesErrorRate_le_probBayesErrorRate`,
  `probBayesErrorRate_le_two_mul_bayesErrorRate`,
  `probBayesErrorRate_eq_zero_iff_ae_isOneHotPosterior`,
  `probBayesErrorRate_eq_zero_iff_collisionMatrix_eq_one`,
  `probBayesErrorRate_eq_zero_iff_bayesErrorRate_eq_zero`.
* `\label{case_study}`,
  `\label{eqn:coll_interp}`: `two_mul_div_add_le_add_div_two`,
  `collisionMatrix_binary_uniform_zero_one`, `collisionMatrix_binary_uniform_nonneg`,
  `collisionMatrix_binary_uniform_le_half`, `probBayesErrorRate_binary_uniform`,
  `one_sub_two_mul_collisionMatrix_binary_uniform_eq_collisionDiv`,
  `collisionMatrix_binary_uniform_eq_zero_iff_mutuallySingular`,
  `collisionMatrix_binary_uniform_eq_half_iff_eq`,
  `one_sub_two_mul_collisionMatrix_binary_uniform_eq_sub_integrals`,
  `collisionMatrix_uniform_Icc_zero_two_one_three`.
* `\label{def:sim}`,
  `\label{eqn:eprob_vec}`: `posteriorSim`, `pbcKernel_prod_real_eq_posteriorSim`,
  `collisionGramian`, `expectedSimVec`.
-/

public section
namespace Papers.arxiv_2411_12127

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal ProbabilityTheory Topology Matrix

private lemma pairwiseDisjoint_prod_singleton {X κ : Type*} (s : Finset κ) (A : κ → Set X) :
    Set.PairwiseDisjoint (↑s : Set κ) (fun k : κ ↦ A k ×ˢ ({k} : Set κ)) :=
  fun _ _ _ _ hij ↦ Set.disjoint_left.mpr fun ⟨_, _⟩ hi hj ↦
    hij (by simpa using hi.2.symm.trans hj.2)

private lemma nonempty_of_isProbabilityMeasure {X κ : Type*} [MeasurableSpace X]
    [MeasurableSpace κ] (D : Measure (X × κ)) [IsProbabilityMeasure D] : Nonempty κ := by
  by_contra h; rw [not_nonempty_iff] at h
  have hemp : (Set.univ : Set (X × κ)) = ∅ :=
    Set.eq_empty_iff_forall_notMem.mpr fun ⟨_, k⟩ _ ↦ IsEmpty.false k
  exact zero_ne_one ((measure_empty (μ := D)).symm.trans (hemp ▸ measure_univ))

/-! ### Section 2.2: Bayes optimal classifier, BER, Probabilistic Bayes Classifier, and PBER -/

section ConfusionMetrics
variable {κ : Type*} [Fintype κ]

/-- Class-`i` recall of a row-conditional confusion matrix. -/
noncomputable def confusionRecall (C : Matrix κ κ ℝ) (i : κ) : ℝ := C i i / ∑ k : κ, C i k

lemma confusionRecall_def (C : Matrix κ κ ℝ) :
    confusionRecall C = fun i ↦ C i i / ∑ k : κ, C i k := by rfl

@[simp, grind =] lemma confusionRecall_apply (C : Matrix κ κ ℝ) (i : κ) :
    confusionRecall C i = C i i / ∑ k : κ, C i k := by rfl

/-- Class-`i` precision of a row-conditional confusion matrix under priors `π`. -/
noncomputable def confusionPrecision (π : κ → ℝ) (C : Matrix κ κ ℝ) (i : κ) : ℝ :=
  (π i * C i i) / ∑ k : κ, π k * C k i

lemma confusionPrecision_def (π : κ → ℝ) (C : Matrix κ κ ℝ) :
    confusionPrecision π C = fun i ↦ (π i * C i i) / ∑ k : κ, π k * C k i := by rfl

@[simp, grind =] lemma confusionPrecision_apply (π : κ → ℝ) (C : Matrix κ κ ℝ) (i : κ) :
    confusionPrecision π C i = (π i * C i i) / ∑ k : κ, π k * C k i := by rfl

private lemma sum_sq_le_one_of_simplex {y : κ → ℝ} (hnn : ∀ k, 0 ≤ y k) (hsum : ∑ k, y k = 1) :
    ∑ k : κ, y k ^ 2 ≤ 1 := by
  have hle1 : ∀ k : κ, y k ≤ 1 := fun k ↦
    hsum ▸ Finset.single_le_sum (fun j _ ↦ hnn j) (Finset.mem_univ k)
  exact (Finset.sum_le_sum fun k _ ↦ by
    rw [sq]; exact mul_le_of_le_one_right (hnn k) (hle1 k)).trans_eq hsum

private lemma one_sub_sum_sq_eq_zero_iff_isOneHotPosterior [DecidableEq κ] {y : κ → ℝ}
    (hnn : ∀ k, 0 ≤ y k) (hsum : ∑ k, y k = 1) :
    1 - ∑ k : κ, y k ^ 2 = 0 ↔ IsOneHotPosterior y := by
  have hle1 : ∀ k : κ, y k ≤ 1 := fun k ↦
    hsum ▸ Finset.single_le_sum (fun j _ ↦ hnn j) (Finset.mem_univ k)
  rw [show 1 - ∑ k : κ, y k ^ 2 = ∑ k : κ, y k * (1 - y k) by
      simp_rw [mul_sub, mul_one, ← sq, Finset.sum_sub_distrib, hsum],
    Finset.sum_eq_zero_iff_of_nonneg (fun k _ ↦ mul_nonneg (hnn k) (sub_nonneg.mpr (hle1 k))),
    isOneHotPosterior_iff]
  refine ⟨fun hall ↦ ?_, fun ⟨i, hi⟩ k _ ↦ by subst hi; by_cases h : k = i <;> simp [h]⟩
  have ⟨i, hi_ne⟩ : ∃ i : κ, y i ≠ 0 := by
    by_contra hzero; push Not at hzero
    exact zero_ne_one ((Finset.sum_eq_zero fun k _ ↦ hzero k).symm.trans hsum)
  have hi1 : y i = 1 := by
    linarith [(mul_eq_zero.mp (hall i (Finset.mem_univ i))).resolve_left hi_ne]
  refine ⟨i, funext fun k ↦ ?_⟩; by_cases hki : k = i
  · subst hki; simp [hi1]
  · rw [Pi.single_eq_of_ne hki]
    have hp : y i + y k ≤ ∑ j : κ, y j := by
      rw [← Finset.sum_pair (Ne.symm hki)]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun j _ _ ↦ hnn j
    linarith [hnn k]
end ConfusionMetrics

section BayesAndPBC
variable {X : Type*} [MeasurableSpace X]

section GeneralKappa
variable {κ : Type*} [MeasurableSpace κ] [Fintype κ]

/-- Probabilistic Bayes Classifier Markov kernel `M_prob : X ↝ κ`. -/
noncomputable def pbcKernel (D : Measure (X × κ)) : Kernel X κ where
  toFun x := ∑ k : κ, ENNReal.ofReal (posteriorProb D x k) • Measure.dirac k
  measurable' := by
    refine Measure.measurable_of_measurable_coe _ fun s _ ↦ ?_
    rw [show (fun x ↦ (∑ k : κ, ENNReal.ofReal (posteriorProb D x k) • Measure.dirac k) s) =
      fun x ↦ ∑ k : κ, ENNReal.ofReal (posteriorProb D x k) * Measure.dirac k s by
        ext x; simp [smul_eq_mul]]
    exact Finset.measurable_sum Finset.univ fun k _ ↦
      (measurable_posteriorProb D k).ennreal_ofReal.mul measurable_const

lemma pbcKernel_def (D : Measure (X × κ)) :
    ⇑(pbcKernel D) = fun x ↦ ∑ k : κ, ENNReal.ofReal (posteriorProb D x k) • Measure.dirac k := by
  rfl

@[simp, grind =] lemma pbcKernel_apply (D : Measure (X × κ)) (x : X) :
    pbcKernel D x = ∑ k : κ, ENNReal.ofReal (posteriorProb D x k) • Measure.dirac k := by rfl

/-- Over a nonempty finite class space, `pbcKernel D` is a Markov kernel. -/
instance instIsMarkovKernelPbcKernel [Nonempty κ] (D : Measure (X × κ)) :
    IsMarkovKernel (pbcKernel D) where
  isProbabilityMeasure x := ⟨by
    rw [pbcKernel_apply, sum_apply]
    simp only [smul_apply, Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ,
      Pi.one_apply, smul_eq_mul, mul_one]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun k _ ↦ posteriorProb_nonneg D x k),
      sum_posteriorProb_eq_one, ENNReal.ofReal_one]⟩

/-- Evaluation of `pbcKernel D x` on a singleton `{j}`. -/
@[grind =] lemma pbcKernel_apply_singleton [MeasurableSingletonClass κ]
    (D : Measure (X × κ)) (x : X) (j : κ) :
    pbcKernel D x {j} = ENNReal.ofReal (posteriorProb D x j) := by
  classical
  rw [pbcKernel_apply, sum_apply]
  have ht : ∀ k : κ, (ENNReal.ofReal (posteriorProb D x k) • Measure.dirac k) {j} =
      if k = j then ENNReal.ofReal (posteriorProb D x j) else 0 := fun k ↦ by
    rw [smul_apply, Measure.dirac_apply' _ (measurableSet_singleton j), smul_eq_mul]
    by_cases hkj : k = j <;> simp [hkj]
  simp_rw [ht]; simp

/-- Expected confusion-matrix identity for `pbcKernel D`. -/
theorem classCondMeasure_bind_pbcKernel_real_singleton [MeasurableSingletonClass κ]
    (D : Measure (X × κ)) (i j : κ) :
    ((classCondMeasure D i).bind (pbcKernel D)).real {j} = collisionMatrix D i j := by
  rw [measureReal_def, Measure.bind_apply (measurableSet_singleton j) (pbcKernel D).aemeasurable]
  simp_rw [pbcKernel_apply_singleton]
  rw [← ofReal_integral_eq_lintegral_ofReal (integrable_posteriorProb D (classCondMeasure D i) j)
      (ae_of_all _ fun x ↦ posteriorProb_nonneg D x j),
    ENNReal.toReal_ofReal (integral_nonneg fun x ↦ posteriorProb_nonneg D x j),
    collisionMatrix_apply]

/-- Population recall of `pbcKernel D` on class `i` equals `S_{i, i}`. -/
theorem confusionRecall_collisionMatrix (D : Measure (X × κ)) [IsFiniteMeasure D] {i : κ}
    (hpos : 0 < classPrior D i) :
    confusionRecall (collisionMatrix D) i = collisionMatrix D i i := by
  rw [confusionRecall_apply, sum_collisionMatrix_row_eq_one D hpos, div_one]

/-- Population precision of `pbcKernel D` on class `i` equals `S_{i, i}` by detailed balance. -/
theorem confusionPrecision_collisionMatrix [MeasurableSingletonClass κ] (D : Measure (X × κ))
    [IsFiniteMeasure D] {i : κ} (hpos : 0 < classPrior D i) :
    confusionPrecision (classPrior D) (collisionMatrix D) i = collisionMatrix D i i := by
  rw [confusionPrecision_apply, show ∑ k : κ, classPrior D k * collisionMatrix D k i =
    classPrior D i by simp_rw [classPrior_mul_collisionMatrix_comm D _ i, ← Finset.mul_sum,
      sum_collisionMatrix_row_eq_one D hpos, mul_one], mul_div_cancel_left₀ _ hpos.ne']

/-- Probabilistic Bayes Error Rate `PBER(D) = ∑ k, π_k * (1 - S_{k, k})` (`\eqref{eqn:PBER}`). -/
noncomputable def probBayesErrorRate (D : Measure (X × κ)) : ℝ :=
  ∑ k : κ, classPrior D k * (1 - collisionMatrix D k k)

lemma probBayesErrorRate_def (D : Measure (X × κ)) :
    probBayesErrorRate D = ∑ k : κ, classPrior D k * (1 - collisionMatrix D k k) := by rfl

/-- Expanded trace-like formula `PBER(D) = 1 - ∑ k, π_k * S_{k, k}` (`\eqref{eqn:PBER}`). -/
theorem probBayesErrorRate_eq_one_sub_sum [MeasurableSingletonClass κ] (D : Measure (X × κ))
    [IsProbabilityMeasure D] :
    probBayesErrorRate D = 1 - ∑ k : κ, classPrior D k * collisionMatrix D k k := by
  rw [probBayesErrorRate_def]
  simp_rw [mul_sub, mul_one, Finset.sum_sub_distrib, sum_classPrior_eq_one D]

private lemma integrable_posteriorProb_sq (D : Measure (X × κ)) (μ : Measure X)
    [IsFiniteMeasure μ] (k : κ) : Integrable (fun x ↦ posteriorProb D x k ^ 2) μ := by
  refine (integrable_posteriorProb D μ k).mono'
    ((measurable_posteriorProb D k).pow_const 2).aestronglyMeasurable ?_
  filter_upwards with x; rw [Real.norm_of_nonneg (sq_nonneg _), sq]
  exact mul_le_of_le_one_right (posteriorProb_nonneg D x k) (posteriorProb_le_one D x k)

private lemma integrable_one_sub_sum_posteriorProb_sq (D : Measure (X × κ)) (μ : Measure X)
    [IsFiniteMeasure μ] : Integrable (fun x ↦ 1 - ∑ k : κ, posteriorProb D x k ^ 2) μ :=
  (integrable_const (1 : ℝ)).sub
    (integrable_finsetSum Finset.univ fun k _ ↦ integrable_posteriorProb_sq D μ k)

/-- Gini-impurity integral representation `PBER(D) = ∫ x, (1 - ∑ k, y_k(x)^2) dD_X`. -/
theorem probBayesErrorRate_eq_integral_one_sub_sum_sq [MeasurableSingletonClass κ]
    (D : Measure (X × κ)) [IsProbabilityMeasure D] :
    probBayesErrorRate D = ∫ x, (1 - ∑ k : κ, posteriorProb D x k ^ 2) ∂(D.map Prod.fst) := by
  rw [probBayesErrorRate_eq_one_sub_sum D]; simp_rw [classPrior_mul_collisionMatrix D, ← sq]
  rw [← integral_finsetSum Finset.univ (fun k _ ↦ integrable_posteriorProb_sq D (D.map Prod.fst) k),
    integral_sub (integrable_const 1)
      (integrable_finsetSum Finset.univ fun k _ ↦ integrable_posteriorProb_sq D (D.map Prod.fst) k),
    integral_const, probReal_univ, one_smul]

/-- Under uniform class priors, `PBER(D) = 1 - Tr(S) / K`. -/
theorem probBayesErrorRate_eq_one_sub_trace_div_of_uniform [MeasurableSingletonClass κ]
    (D : Measure (X × κ)) [IsProbabilityMeasure D]
    (hunif : ∀ k : κ, classPrior D k = (Fintype.card κ : ℝ)⁻¹) :
    probBayesErrorRate D = 1 - Matrix.trace (collisionMatrix D) / (Fintype.card κ : ℝ) := by
  rw [probBayesErrorRate_eq_one_sub_sum D]
  simp_rw [hunif, ← Finset.mul_sum, Matrix.trace, Matrix.diag_apply, inv_mul_eq_div]

/-- `probBayesErrorRate D` is nonnegative. -/
lemma probBayesErrorRate_nonneg [MeasurableSingletonClass κ] (D : Measure (X × κ))
    [IsProbabilityMeasure D] : 0 ≤ probBayesErrorRate D := by
  have hne := nonempty_of_isProbabilityMeasure D
  rw [probBayesErrorRate_eq_integral_one_sub_sum_sq D]
  exact integral_nonneg fun x ↦ sub_nonneg.mpr
    (sum_sq_le_one_of_simplex (posteriorProb_nonneg D x) (sum_posteriorProb_eq_one D x))

/-- `probBayesErrorRate D = 0` iff `posteriorProb D x` is `(D.map Prod.fst)`-a.e. one-hot. -/
theorem probBayesErrorRate_eq_zero_iff_ae_isOneHotPosterior [MeasurableSingletonClass κ]
    [DecidableEq κ] (D : Measure (X × κ)) [IsProbabilityMeasure D] :
    probBayesErrorRate D = 0 ↔ ∀ᵐ x ∂(D.map Prod.fst), IsOneHotPosterior (posteriorProb D x) := by
  have hne := nonempty_of_isProbabilityMeasure D
  have hnn : 0 ≤ᵐ[D.map Prod.fst] fun x ↦ 1 - ∑ k : κ, posteriorProb D x k ^ 2 :=
    ae_of_all _ fun x ↦ sub_nonneg.mpr
      (sum_sq_le_one_of_simplex (posteriorProb_nonneg D x) (sum_posteriorProb_eq_one D x))
  rw [probBayesErrorRate_eq_integral_one_sub_sum_sq D, integral_eq_zero_iff_of_nonneg_ae hnn
    (integrable_one_sub_sum_posteriorProb_sq D (D.map Prod.fst))]
  exact eventually_congr (ae_of_all _ fun x ↦
    one_sub_sum_sq_eq_zero_iff_isOneHotPosterior
      (posteriorProb_nonneg D x) (sum_posteriorProb_eq_one D x))

/-- When all class priors are positive, `probBayesErrorRate D = 0` iff `collisionMatrix D = 1`. -/
theorem probBayesErrorRate_eq_zero_iff_collisionMatrix_eq_one [DecidableEq κ]
    (D : Measure (X × κ)) [IsProbabilityMeasure D] (hpos : ∀ k : κ, 0 < classPrior D k) :
    probBayesErrorRate D = 0 ↔ collisionMatrix D = 1 := by
  have hstoch := collisionMatrix_mem_rowStochastic D hpos
  refine ⟨fun hzero ↦ ?_, fun hone ↦ by rw [probBayesErrorRate_def, hone]; simp⟩
  rw [probBayesErrorRate_def, Finset.sum_eq_zero_iff_of_nonneg (fun k _ ↦ mul_nonneg (hpos k).le
    (sub_nonneg.mpr (Matrix.le_one_of_mem_rowStochastic hstoch)))] at hzero
  ext i j
  have hii : collisionMatrix D i i = 1 := by
    linarith [(mul_eq_zero.mp (hzero i (Finset.mem_univ i))).resolve_left (hpos i).ne']
  by_cases hij : i = j
  · subst hij; rw [Matrix.one_apply_eq, hii]
  · rw [Matrix.one_apply_ne hij]
    have hrow := Matrix.sum_row_of_mem_rowStochastic hstoch i
    have hpair : collisionMatrix D i i + collisionMatrix D i j ≤
        ∑ k : κ, collisionMatrix D i k := by
      rw [← Finset.sum_pair hij]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        fun k _ _ ↦ collisionMatrix_nonneg D i k
    linarith [collisionMatrix_nonneg D i j]
end GeneralKappa

/-- Canonical measurable Bayes optimal classifier `M_opt : X → Fin K`
(`\eqref{eqn:bayes_optimal}`). -/
noncomputable def bayesOptimalClassifier {K : ℕ} [NeZero K] (D : Measure (X × Fin K))
    (x : X) : Fin K :=
  (Finset.univ.filter fun k : Fin K ↦ posteriorProb D x k =
    Finset.univ.sup' Finset.univ_nonempty (posteriorProb D x)).min' (by
      obtain ⟨k, _, hk⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (posteriorProb D x)
      exact ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk.symm⟩⟩)

lemma bayesOptimalClassifier_def {K : ℕ} [NeZero K] (D : Measure (X × Fin K)) (x : X) :
    bayesOptimalClassifier D x = (Finset.univ.filter fun k : Fin K ↦ posteriorProb D x k =
      Finset.univ.sup' Finset.univ_nonempty (posteriorProb D x)).min' (by
        obtain ⟨k, _, hk⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (posteriorProb D x)
        exact ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk.symm⟩⟩) := by rfl

@[simp, grind =] lemma posteriorProb_bayesOptimalClassifier_eq_sup' {K : ℕ} [NeZero K]
    (D : Measure (X × Fin K)) (x : X) : posteriorProb D x (bayesOptimalClassifier D x) =
      Finset.univ.sup' Finset.univ_nonempty (posteriorProb D x) := by
  set S := Finset.univ.filter fun k : Fin K ↦
    posteriorProb D x k = Finset.univ.sup' Finset.univ_nonempty (posteriorProb D x)
  have hne : S.Nonempty := by
    obtain ⟨k, _, hk⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (posteriorProb D x)
    exact ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk.symm⟩⟩
  rw [bayesOptimalClassifier_def]; exact (Finset.mem_filter.mp (Finset.min'_mem S hne)).2

/-- `bayesOptimalClassifier D x` maximizes `posteriorProb D x` across all classes. -/
lemma le_posteriorProb_bayesOptimalClassifier {K : ℕ} [NeZero K] (D : Measure (X × Fin K))
    (x : X) (k : Fin K) : posteriorProb D x k ≤ posteriorProb D x (bayesOptimalClassifier D x) := by
  rw [posteriorProb_bayesOptimalClassifier_eq_sup']
  exact Finset.le_sup' (posteriorProb D x) (Finset.mem_univ k)

private lemma bayesOptimalClassifier_eq_iff {K : ℕ} [NeZero K] (D : Measure (X × Fin K))
    (x : X) (k : Fin K) : bayesOptimalClassifier D x = k ↔
      (∀ j : Fin K, posteriorProb D x j ≤ posteriorProb D x k) ∧
        (∀ j : Fin K, j < k → posteriorProb D x j < posteriorProb D x k) := by
  rw [bayesOptimalClassifier_def]
  set S := Finset.univ.filter fun i : Fin K ↦
    posteriorProb D x i = Finset.univ.sup' Finset.univ_nonempty (posteriorProb D x)
  have hne : S.Nonempty := by
    obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (posteriorProb D x)
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi.symm⟩⟩
  constructor
  · rintro rfl
    have hk_eq := (Finset.mem_filter.mp (Finset.min'_mem S hne)).2
    have hle : ∀ j : Fin K, posteriorProb D x j ≤ posteriorProb D x (S.min' hne) := fun j ↦ by
      rw [hk_eq]; exact Finset.le_sup' (posteriorProb D x) (Finset.mem_univ j)
    refine ⟨hle, fun j hj ↦ lt_of_le_of_ne (hle j) ?_⟩
    rw [hk_eq]; exact fun h ↦
      not_le_of_gt hj (Finset.min'_le S j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, h⟩))
  · rintro ⟨hle, hlt⟩
    have hk_mem : k ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ k, le_antisymm
      (Finset.le_sup' (posteriorProb D x) (Finset.mem_univ k))
      (Finset.sup'_le Finset.univ_nonempty _ fun j _ ↦ hle j)⟩
    refine le_antisymm (Finset.min'_le S k hk_mem) ?_
    by_contra hnot
    exact (hlt _ (lt_of_not_ge hnot)).ne (((Finset.mem_filter.mp (Finset.min'_mem S hne)).2).trans
      (Finset.mem_filter.mp hk_mem).2.symm)

/-- Measurability of `bayesOptimalClassifier D`. -/
@[fun_prop] theorem measurable_bayesOptimalClassifier {K : ℕ} [NeZero K]
    (D : Measure (X × Fin K)) : Measurable (bayesOptimalClassifier D) := by
  classical
  intro s _; rw [show bayesOptimalClassifier D ⁻¹' s =
    ⋃ k ∈ Finset.univ.filter (· ∈ s), {x : X | bayesOptimalClassifier D x = k} by ext; simp]
  refine Finset.measurableSet_biUnion _ fun k _ ↦ ?_
  rw [show {x : X | bayesOptimalClassifier D x = k} =
    (⋂ j : Fin K, {x : X | posteriorProb D x j ≤ posteriorProb D x k}) ∩
      (⋂ j ∈ Finset.univ.filter (· < k), {x : X | posteriorProb D x j < posteriorProb D x k}) by
    ext; simp [bayesOptimalClassifier_eq_iff]]
  exact (MeasurableSet.iInter fun j ↦
      measurableSet_le (measurable_posteriorProb D j) (measurable_posteriorProb D k)).inter
    (Finset.measurableSet_biInter _ fun j _ ↦
      measurableSet_lt (measurable_posteriorProb D j) (measurable_posteriorProb D k))

private lemma posteriorProb_comp_eq_sum_indicator {K : ℕ} (D : Measure (X × Fin K))
    (M : X → Fin K) (x : X) : posteriorProb D x (M x) =
      ∑ k : Fin K, Set.indicator {z : X | M z = k} (fun z ↦ posteriorProb D z k) x := by
  have ht : ∀ k : Fin K, Set.indicator {z : X | M z = k} (fun z ↦ posteriorProb D z k) x =
      if M x = k then posteriorProb D x k else 0 := fun k ↦ by by_cases hk : M x = k <;> simp [hk]
  simp_rw [ht]; simp

private lemma integrable_posteriorProb_comp {K : ℕ} (D : Measure (X × Fin K)) (μ : Measure X)
    [IsFiniteMeasure μ] {M : X → Fin K} (hM : Measurable M) :
    Integrable (fun x ↦ posteriorProb D x (M x)) μ := by
  have hm : Measurable (fun x ↦ posteriorProb D x (M x)) := by
    rw [funext (posteriorProb_comp_eq_sum_indicator D M)]
    exact Finset.measurable_sum Finset.univ fun k _ ↦
      (measurable_posteriorProb D k).indicator (hM (measurableSet_singleton k))
  refine (integrable_const (1 : ℝ)).mono' hm.aestronglyMeasurable ?_
  filter_upwards with x
  rw [Real.norm_of_nonneg (posteriorProb_nonneg D x (M x))]; exact posteriorProb_le_one D x (M x)

private lemma integrable_sup'_posteriorProb {K : ℕ} [NeZero K] (D : Measure (X × Fin K))
    (μ : Measure X) [IsFiniteMeasure μ] :
    Integrable (fun x ↦ Finset.univ.sup' Finset.univ_nonempty (posteriorProb D x)) μ := by
  rw [show (fun x ↦ Finset.univ.sup' Finset.univ_nonempty (posteriorProb D x)) =
    fun x ↦ posteriorProb D x (bayesOptimalClassifier D x) from
      funext fun x ↦ (posteriorProb_bayesOptimalClassifier_eq_sup' D x).symm]
  exact integrable_posteriorProb_comp D μ (measurable_bayesOptimalClassifier D)

/-- Bayes Error Rate `BER(D) = ℙ_{(x, c) ~ D}(M_opt(x) ≠ c)`. -/
noncomputable def bayesErrorRate {K : ℕ} [NeZero K] (D : Measure (X × Fin K)) : ℝ :=
  D.real {p : X × Fin K | bayesOptimalClassifier D p.1 ≠ p.2}

lemma bayesErrorRate_def {K : ℕ} [NeZero K] (D : Measure (X × Fin K)) :
    bayesErrorRate D = D.real {p : X × Fin K | bayesOptimalClassifier D p.1 ≠ p.2} := by rfl

private lemma bayesErrorRate_nonneg {K : ℕ} [NeZero K] (D : Measure (X × Fin K)) :
    0 ≤ bayesErrorRate D := measureReal_nonneg

private lemma measureReal_classifier_ne_eq_one_sub_integral {K : ℕ} (D : Measure (X × Fin K))
    [IsProbabilityMeasure D] {M : X → Fin K} (hM : Measurable M) :
    D.real {p : X × Fin K | M p.1 ≠ p.2} =
      1 - ∫ x, posteriorProb D x (M x) ∂(D.map Prod.fst) := by
  have hm_eq : MeasurableSet {p : X × Fin K | M p.1 = p.2} :=
    measurableSet_eq_fun (hM.comp measurable_fst) measurable_snd
  have hMk : ∀ k : Fin K, MeasurableSet {x : X | M x = k} := fun k ↦ hM (measurableSet_singleton k)
  change D.real {p : X × Fin K | M p.1 = p.2}ᶜ = _
  rw [probReal_compl_eq_one_sub hm_eq, show {p : X × Fin K | M p.1 = p.2} =
      ⋃ k ∈ (Finset.univ : Finset (Fin K)), {x : X | M x = k} ×ˢ ({k} : Set (Fin K)) by
        ext ⟨_, _⟩; simp [eq_comm],
    measureReal_biUnion_finset
      (pairwiseDisjoint_prod_singleton Finset.univ fun k ↦ {x : X | M x = k})
      (fun k _ ↦ (hMk k).prod (measurableSet_singleton k))]
  simp_rw [← setIntegral_posteriorProb_eq D _ (hMk _), ← integral_indicator (hMk _)]
  rw [← integral_finsetSum Finset.univ
    (fun k _ ↦ (integrable_posteriorProb D (D.map Prod.fst) k).indicator (hMk k))]
  congr 2; exact (funext (posteriorProb_comp_eq_sum_indicator D M)).symm

/-- Integral formula `BER(D) = 1 - ∫ x, max_k y_k(x) dD_X(x)`. -/
theorem bayesErrorRate_eq_one_sub_integral {K : ℕ} [NeZero K] (D : Measure (X × Fin K))
    [IsProbabilityMeasure D] : bayesErrorRate D =
      1 - ∫ x, Finset.univ.sup' Finset.univ_nonempty (posteriorProb D x) ∂(D.map Prod.fst) := by
  rw [bayesErrorRate_def,
    measureReal_classifier_ne_eq_one_sub_integral D (measurable_bayesOptimalClassifier D)]
  simp_rw [posteriorProb_bayesOptimalClassifier_eq_sup']

/-- **Bayes optimality of `bayesOptimalClassifier`**: every measurable classifier has error rate at
least `bayesErrorRate D`. -/
theorem bayesErrorRate_le {K : ℕ} [NeZero K] (D : Measure (X × Fin K)) [IsProbabilityMeasure D]
    (M : X → Fin K) (hM : Measurable M) :
    bayesErrorRate D ≤ D.real {p : X × Fin K | M p.1 ≠ p.2} := by
  rw [bayesErrorRate_eq_one_sub_integral D, measureReal_classifier_ne_eq_one_sub_integral D hM]
  linarith [integral_mono (integrable_posteriorProb_comp D (D.map Prod.fst) hM)
    (integrable_sup'_posteriorProb D (D.map Prod.fst))
    fun x ↦ Finset.le_sup' (posteriorProb D x) (Finset.mem_univ (M x))]

/-- **Cover–Hart lower bound**: `BER(D) ≤ PBER(D)`. -/
theorem bayesErrorRate_le_probBayesErrorRate {K : ℕ} [NeZero K] (D : Measure (X × Fin K))
    [IsProbabilityMeasure D] : bayesErrorRate D ≤ probBayesErrorRate D := by
  have hmax_int := integrable_sup'_posteriorProb D (D.map Prod.fst)
  rw [show bayesErrorRate D =
      ∫ x, (1 - Finset.univ.sup' Finset.univ_nonempty (posteriorProb D x)) ∂(D.map Prod.fst) by
        rw [integral_sub (integrable_const 1) hmax_int, integral_const, probReal_univ, one_smul,
          bayesErrorRate_eq_one_sub_integral D], probBayesErrorRate_eq_integral_one_sub_sum_sq D]
  refine integral_mono ((integrable_const 1).sub hmax_int)
    (integrable_one_sub_sum_posteriorProb_sq D (D.map Prod.fst)) fun x ↦ ?_
  set m := Finset.univ.sup' Finset.univ_nonempty (posteriorProb D x)
  have hsq_le : ∑ k : Fin K, posteriorProb D x k ^ 2 ≤ m := by
    calc ∑ k : Fin K, posteriorProb D x k ^ 2
        ≤ ∑ k : Fin K, m * posteriorProb D x k := Finset.sum_le_sum fun k _ ↦ by
          rw [sq]; exact mul_le_mul_of_nonneg_right
            (Finset.le_sup' (posteriorProb D x) (Finset.mem_univ k)) (posteriorProb_nonneg D x k)
      _ = m * ∑ k : Fin K, posteriorProb D x k := (Finset.mul_sum _ _ _).symm
      _ = m := by rw [sum_posteriorProb_eq_one, mul_one]
  linarith

/-- **Cover–Hart upper bound**: `PBER(D) ≤ 2 * BER(D)`. -/
theorem probBayesErrorRate_le_two_mul_bayesErrorRate {K : ℕ} [NeZero K]
    (D : Measure (X × Fin K)) [IsProbabilityMeasure D] :
    probBayesErrorRate D ≤ 2 * bayesErrorRate D := by
  have hmax_int := integrable_sup'_posteriorProb D (D.map Prod.fst)
  rw [probBayesErrorRate_eq_integral_one_sub_sum_sq D, show 2 * bayesErrorRate D =
      ∫ x, 2 * (1 - Finset.univ.sup' Finset.univ_nonempty (posteriorProb D x)) ∂(D.map Prod.fst) by
        rw [integral_const_mul, integral_sub (integrable_const 1) hmax_int, integral_const,
          probReal_univ, one_smul, bayesErrorRate_eq_one_sub_integral D]]
  refine integral_mono (integrable_one_sub_sum_posteriorProb_sq D (D.map Prod.fst))
    (((integrable_const 1).sub hmax_int).const_mul 2) fun x ↦ ?_
  set k₀ := bayesOptimalClassifier D x
  have hsq_ge : posteriorProb D x k₀ ^ 2 ≤ ∑ k : Fin K, posteriorProb D x k ^ 2 :=
    Finset.single_le_sum (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ k₀)
  rw [← posteriorProb_bayesOptimalClassifier_eq_sup' D x]
  nlinarith [sq_nonneg (1 - posteriorProb D x k₀)]

/-- `probBayesErrorRate D = 0` holds if and only if `bayesErrorRate D = 0`. -/
theorem probBayesErrorRate_eq_zero_iff_bayesErrorRate_eq_zero {K : ℕ} [NeZero K]
    (D : Measure (X × Fin K)) [IsProbabilityMeasure D] :
    probBayesErrorRate D = 0 ↔ bayesErrorRate D = 0 :=
  ⟨fun hp ↦ le_antisymm (hp ▸ bayesErrorRate_le_probBayesErrorRate D) (bayesErrorRate_nonneg D),
    fun hb ↦ le_antisymm (by linarith [probBayesErrorRate_le_two_mul_bayesErrorRate D])
      (probBayesErrorRate_nonneg D)⟩
end BayesAndPBC

/-! ### Section 2.3: Binary uniform-prior case study and collision divergence -/

section BinaryCaseStudy

/-- Pointwise AM–HM inequality (`\eqref{eq: AM-HM inequality}`):
`2 * a * b / (a + b) ≤ (a + b) / 2` for `a, b ≥ 0`. -/
theorem two_mul_div_add_le_add_div_two {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    2 * a * b / (a + b) ≤ (a + b) / 2 := by
  rcases eq_or_lt_of_le (add_nonneg ha hb) with hab | hab
  · simp [← hab]
  · rw [div_le_div_iff₀ hab zero_lt_two]; nlinarith [sq_nonneg (a - b)]

variable {X : Type*} [MeasurableSpace X]

private lemma collisionMatrix_fin_two_of_uniform (D : Measure (X × Fin 2))
    [IsProbabilityMeasure D] (hunif : ∀ k : Fin 2, classPrior D k = 1 / 2) :
    collisionMatrix D = Matrix.of fun i j : Fin 2 ↦
      if i = j then 1 - collisionMatrix D 0 1 else collisionMatrix D 0 1 := by
  have hunif' : ∀ k : Fin 2, classPrior D k = (Fintype.card (Fin 2) : ℝ)⁻¹ := fun k ↦ by
    rw [hunif k, Fintype.card_fin]; norm_num
  have hsymm := collisionMatrix_isSymm_of_uniform D hunif'
  have hpos : ∀ k : Fin 2, 0 < classPrior D k := fun k ↦ by rw [hunif k]; norm_num
  have hrow0 : collisionMatrix D 0 0 + collisionMatrix D 0 1 = 1 := by
    simpa [Fin.sum_univ_two] using sum_collisionMatrix_row_eq_one D (hpos 0)
  have hrow1 : collisionMatrix D 1 0 + collisionMatrix D 1 1 = 1 := by
    simpa [Fin.sum_univ_two] using sum_collisionMatrix_row_eq_one D (hpos 1)
  have h10 : collisionMatrix D 1 0 = collisionMatrix D 0 1 := by
    simpa [Matrix.transpose_apply] using congrFun (congrFun hsymm.eq 0) 1
  ext i j; fin_cases i <;> fin_cases j <;> dsimp [Matrix.of_apply]
  · linarith
  · exact h10
  · linarith

private lemma withDensity_ofReal_univ_eq_one {μ : Measure X} {g : X → ℝ} (hg_nn : ∀ x, 0 ≤ g x)
    (hg_one : ∫ x, g x ∂μ = 1) : (μ.withDensity fun x ↦ ENNReal.ofReal (g x)) Set.univ = 1 := by
  have hg_int : Integrable g μ := by
    by_contra hnot; rw [integral_undef hnot] at hg_one; exact zero_ne_one hg_one
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal hg_int (ae_of_all _ hg_nn), hg_one, ENNReal.ofReal_one]

private lemma isProbabilityMeasure_withDensity_of_integral_eq_one {μ : Measure X} {g : X → ℝ}
    (hg_nn : ∀ x, 0 ≤ g x) (hg_int : ∫ x, g x ∂μ = 1) :
    IsProbabilityMeasure (μ.withDensity (ENNReal.ofReal ∘ g)) :=
  ⟨withDensity_ofReal_univ_eq_one hg_nn hg_int⟩

private lemma isProbabilityMeasure_binary_uniform {μ : Measure X} {f₁ f₂ : X → ℝ}
    (hf₁_nn : ∀ x, 0 ≤ f₁ x) (hf₂_nn : ∀ x, 0 ≤ f₂ x)
    (hf₁_int : ∫ x, f₁ x ∂μ = 1) (hf₂_int : ∫ x, f₂ x ∂μ = 1) :
    IsProbabilityMeasure (mixtureJointMeasure μ ![(1 / 2 : ℝ), 1 / 2] ![f₁, f₂]) ∧
      ∀ k : Fin 2,
        classPrior (mixtureJointMeasure μ ![(1 / 2 : ℝ), 1 / 2] ![f₁, f₂]) k = 1 / 2 := by
  have hπ_nn : ∀ k : Fin 2, 0 ≤ ![(1 / 2 : ℝ), 1 / 2] k := fun k ↦ by fin_cases k <;> norm_num
  have hπ_sum : ∑ k : Fin 2, ![(1 / 2 : ℝ), 1 / 2] k = 1 := by simp [Fin.sum_univ_two]; norm_num
  have hf_nn : ∀ (k : Fin 2) x, 0 ≤ ![f₁, f₂] k x := fun k x ↦ by
    fin_cases k <;> [exact hf₁_nn x; exact hf₂_nn x]
  have hf_int : ∀ k : Fin 2, ∫ x, ![f₁, f₂] k x ∂μ = 1 := fun k ↦ by
    fin_cases k <;> [exact hf₁_int; exact hf₂_int]
  refine ⟨isProbabilityMeasure_mixtureJointMeasure hπ_nn hπ_sum hf_nn hf_int, fun k ↦ ?_⟩
  rw [classPrior_mixtureJointMeasure (hπ_nn k) (hf_nn k) (hf_int k)]; fin_cases k <;> rfl

/-- Nonnegativity of `S_{0, 1}` in the binary uniform-prior mixture setting. -/
theorem collisionMatrix_binary_uniform_nonneg (μ : Measure X) (f₁ f₂ : X → ℝ) :
    0 ≤ collisionMatrix (mixtureJointMeasure μ ![(1 / 2 : ℝ), 1 / 2] ![f₁, f₂]) 0 1 :=
  collisionMatrix_nonneg _ 0 1

/-- In the binary uniform-prior mixture setting, `probBayesErrorRate D = S_{0, 1}`. -/
theorem probBayesErrorRate_binary_uniform {μ : Measure X} {f₁ f₂ : X → ℝ}
    (hf₁_nn : ∀ x, 0 ≤ f₁ x) (hf₂_nn : ∀ x, 0 ≤ f₂ x)
    (hf₁_int : ∫ x, f₁ x ∂μ = 1) (hf₂_int : ∫ x, f₂ x ∂μ = 1) :
    let D := mixtureJointMeasure μ ![(1 / 2 : ℝ), 1 / 2] ![f₁, f₂]
    probBayesErrorRate D = collisionMatrix D 0 1 := by
  intro D
  obtain ⟨hprob, hunif⟩ := isProbabilityMeasure_binary_uniform hf₁_nn hf₂_nn hf₁_int hf₂_int
  have hmat := collisionMatrix_fin_two_of_uniform D hunif
  have h00 := congrFun (congrFun hmat 0) 0; have h11 := congrFun (congrFun hmat 1) 1
  simp only [Matrix.of_apply, ↓reduceIte] at h00 h11
  rw [probBayesErrorRate_def, Fin.sum_univ_two, hunif 0, hunif 1, h00, h11]; ring

section SigmaFiniteBinary
variable {μ : Measure X} [SigmaFinite μ] {f₁ f₂ : X → ℝ}
  (hf₁_meas : Measurable f₁) (hf₂_meas : Measurable f₂)
  (hf₁_nn : ∀ x, 0 ≤ f₁ x) (hf₂_nn : ∀ x, 0 ≤ f₂ x)
  (hf₁_int : ∫ x, f₁ x ∂μ = 1) (hf₂_int : ∫ x, f₂ x ∂μ = 1)
include hf₁_meas hf₂_meas hf₁_nn hf₂_nn hf₁_int hf₂_int

/-- Binary uniform-prior off-diagonal collision formula (`\eqref{eqn:2by2}`). -/
theorem collisionMatrix_binary_uniform_zero_one :
    collisionMatrix (mixtureJointMeasure μ ![(1 / 2 : ℝ), 1 / 2] ![f₁, f₂]) 0 1 =
      ∫ x, f₁ x * f₂ x / (f₁ x + f₂ x) ∂μ := by
  have hf_meas : ∀ k : Fin 2, Measurable (![f₁, f₂] k) := fun k ↦ by fin_cases k <;> simpa
  have hf_nn : ∀ (k : Fin 2) x, 0 ≤ ![f₁, f₂] k x := fun k x ↦ by
    fin_cases k <;> [exact hf₁_nn x; exact hf₂_nn x]
  have hf_int : ∀ k : Fin 2, ∫ x, ![f₁, f₂] k x ∂μ = 1 := fun k ↦ by
    fin_cases k <;> [exact hf₁_int; exact hf₂_int]
  rw [show ![(1 / 2 : ℝ), 1 / 2] = fun _ : Fin 2 ↦ (Fintype.card (Fin 2) : ℝ)⁻¹ by
      ext i; fin_cases i <;> simp [Fintype.card_fin],
    collisionMatrix_mixtureJointMeasure_uniform hf_meas hf_nn hf_int 0 1]; simp [Fin.sum_univ_two]

/-- Exact bridge to `InformationTheory.collisionDiv` (Definition 6):
`1 - 2 * S_{0, 1} = D_collision(D_1, D_2)`. -/
theorem one_sub_two_mul_collisionMatrix_binary_uniform_eq_collisionDiv :
    1 - 2 * collisionMatrix (mixtureJointMeasure μ ![(1 / 2 : ℝ), 1 / 2] ![f₁, f₂]) 0 1 =
      InformationTheory.collisionDiv
        (μ.withDensity (ENNReal.ofReal ∘ f₁)) (μ.withDensity (ENNReal.ofReal ∘ f₂)) := by
  have hμ₁ := isProbabilityMeasure_withDensity_of_integral_eq_one hf₁_nn hf₁_int
  have hμ₂ := isProbabilityMeasure_withDensity_of_integral_eq_one hf₂_nn hf₂_int
  rw [InformationTheory.collisionDiv_eq_one_sub_integral_of_withDensity
      hf₁_meas hf₂_meas hf₁_nn hf₂_nn rfl rfl,
    collisionMatrix_binary_uniform_zero_one hf₁_meas hf₂_meas hf₁_nn hf₂_nn hf₁_int hf₂_int,
    ← integral_const_mul]; congr 2; ext x; ring

/-- Upper bound `S_{0, 1} ≤ 1 / 2` in the binary uniform-prior mixture setting. -/
theorem collisionMatrix_binary_uniform_le_half :
    collisionMatrix (mixtureJointMeasure μ ![(1 / 2 : ℝ), 1 / 2] ![f₁, f₂]) 0 1 ≤ 1 / 2 := by
  have hμ₁ := isProbabilityMeasure_withDensity_of_integral_eq_one hf₁_nn hf₁_int
  have hμ₂ := isProbabilityMeasure_withDensity_of_integral_eq_one hf₂_nn hf₂_int
  linarith [(InformationTheory.collisionDiv_mem_Icc
      (μ := μ.withDensity (ENNReal.ofReal ∘ f₁)) (ν := μ.withDensity (ENNReal.ofReal ∘ f₂))).1,
    one_sub_two_mul_collisionMatrix_binary_uniform_eq_collisionDiv
      hf₁_meas hf₂_meas hf₁_nn hf₂_nn hf₁_int hf₂_int]

/-- Lower-bound attainment: `S_{0, 1} = 0` iff the two class distributions are mutually singular. -/
theorem collisionMatrix_binary_uniform_eq_zero_iff_mutuallySingular :
    collisionMatrix (mixtureJointMeasure μ ![(1 / 2 : ℝ), 1 / 2] ![f₁, f₂]) 0 1 = 0 ↔
      μ.withDensity (ENNReal.ofReal ∘ f₁) ⟂ₘ μ.withDensity (ENNReal.ofReal ∘ f₂) := by
  have hμ₁ := isProbabilityMeasure_withDensity_of_integral_eq_one hf₁_nn hf₁_int
  have hμ₂ := isProbabilityMeasure_withDensity_of_integral_eq_one hf₂_nn hf₂_int
  rw [← InformationTheory.collisionDiv_eq_one_iff,
    ← one_sub_two_mul_collisionMatrix_binary_uniform_eq_collisionDiv
      hf₁_meas hf₂_meas hf₁_nn hf₂_nn hf₁_int hf₂_int]; constructor <;> intro h <;> linarith

/-- Upper-bound attainment: `S_{0, 1} = 1 / 2` iff the two class distributions coincide. -/
theorem collisionMatrix_binary_uniform_eq_half_iff_eq :
    collisionMatrix (mixtureJointMeasure μ ![(1 / 2 : ℝ), 1 / 2] ![f₁, f₂]) 0 1 = 1 / 2 ↔
      μ.withDensity (ENNReal.ofReal ∘ f₁) = μ.withDensity (ENNReal.ofReal ∘ f₂) := by
  have hμ₁ := isProbabilityMeasure_withDensity_of_integral_eq_one hf₁_nn hf₁_int
  have hμ₂ := isProbabilityMeasure_withDensity_of_integral_eq_one hf₂_nn hf₂_int
  rw [← InformationTheory.collisionDiv_eq_zero_iff,
    ← one_sub_two_mul_collisionMatrix_binary_uniform_eq_collisionDiv
      hf₁_meas hf₂_meas hf₁_nn hf₂_nn hf₁_int hf₂_int]; constructor <;> intro h <;> linarith

/-- Difference-of-expectations identity (`\eqref{eqn:coll_interp}`). -/
theorem one_sub_two_mul_collisionMatrix_binary_uniform_eq_sub_integrals :
    1 - 2 * collisionMatrix (mixtureJointMeasure μ ![(1 / 2 : ℝ), 1 / 2] ![f₁, f₂]) 0 1 =
      (∫ x, f₁ x * (f₁ x / (f₁ x + f₂ x)) ∂μ) - (∫ x, f₁ x * (f₂ x / (f₁ x + f₂ x)) ∂μ) := by
  have hμ₁ := isProbabilityMeasure_withDensity_of_integral_eq_one hf₁_nn hf₁_int
  have hμ₂ := isProbabilityMeasure_withDensity_of_integral_eq_one hf₂_nn hf₂_int
  rw [one_sub_two_mul_collisionMatrix_binary_uniform_eq_collisionDiv
      hf₁_meas hf₂_meas hf₁_nn hf₂_nn hf₁_int hf₂_int,
    InformationTheory.collisionDiv_eq_integral_sub_of_withDensity
      hf₁_meas hf₂_meas hf₁_nn hf₂_nn rfl rfl]
end SigmaFiniteBinary

/-- Explicit continuous binary witness on `ℝ` (`Unif[0, 2]` vs `Unif[1, 3]`). -/
theorem collisionMatrix_uniform_Icc_zero_two_one_three :
    let f₁ : ℝ → ℝ := Set.indicator (Set.Icc 0 2) (fun _ ↦ 1 / 2)
    let f₂ : ℝ → ℝ := Set.indicator (Set.Icc 1 3) (fun _ ↦ 1 / 2)
    let D : Measure (ℝ × Fin 2) := mixtureJointMeasure volume ![(1 / 2 : ℝ), 1 / 2] ![f₁, f₂]
    collisionMatrix D = Matrix.of fun i j : Fin 2 ↦ if i = j then (3 / 4 : ℝ) else 1 / 4 := by
  intro f₁ f₂ D
  have hf₁_nn : ∀ x, 0 ≤ f₁ x := fun x ↦ Set.indicator_nonneg (fun _ _ ↦ by norm_num) x
  have hf₂_nn : ∀ x, 0 ≤ f₂ x := fun x ↦ Set.indicator_nonneg (fun _ _ ↦ by norm_num) x
  have hf₁_int : ∫ x, f₁ x ∂volume = 1 := by
    rw [integral_indicator_const _ measurableSet_Icc, measureReal_def, Real.volume_Icc,
      ENNReal.toReal_ofReal (by norm_num), smul_eq_mul]; norm_num
  have hf₂_int : ∫ x, f₂ x ∂volume = 1 := by
    rw [integral_indicator_const _ measurableSet_Icc, measureReal_def, Real.volume_Icc,
      ENNReal.toReal_ofReal (by norm_num), smul_eq_mul]; norm_num
  have h01 : collisionMatrix D 0 1 = 1 / 4 := by
    linarith [InformationTheory.collisionDiv_uniform_Icc_zero_two_one_three.2.2.2.2.1,
      one_sub_two_mul_collisionMatrix_binary_uniform_eq_collisionDiv
        (measurable_const.indicator measurableSet_Icc)
        (measurable_const.indicator measurableSet_Icc) hf₁_nn hf₂_nn hf₁_int hf₂_int]
  obtain ⟨hprob, hunif⟩ := isProbabilityMeasure_binary_uniform hf₁_nn hf₂_nn hf₁_int hf₂_int
  rw [collisionMatrix_fin_two_of_uniform D hunif, h01]
  ext i j; simp only [Matrix.of_apply]; split_ifs <;> norm_num
end BinaryCaseStudy

/-! ### Shared population definitions for Sections 3–4: similarity, Gramian, and expected scores -/

section SimilarityAndGramian
variable {X κ : Type*} [MeasurableSpace X] [MeasurableSpace κ] [Fintype κ]

/-- Pairwise posterior similarity `Sim(x, y) = ∑ k, y_k(x) * y_k(y)`. -/
noncomputable def posteriorSim (D : Measure (X × κ)) (x y : X) : ℝ :=
  ∑ k : κ, posteriorProb D x k * posteriorProb D y k

lemma posteriorSim_def (D : Measure (X × κ)) :
    posteriorSim D = fun x y ↦ ∑ k : κ, posteriorProb D x k * posteriorProb D y k := by rfl

@[simp, grind =] lemma posteriorSim_apply (D : Measure (X × κ)) (x y : X) :
    posteriorSim D x y = ∑ k : κ, posteriorProb D x k * posteriorProb D y k := by rfl

/-- `posteriorSim D` is symmetric in its two feature inputs. -/
lemma posteriorSim_comm (D : Measure (X × κ)) (x y : X) :
    posteriorSim D x y = posteriorSim D y x := by simp only [posteriorSim_apply, mul_comm]

/-- `posteriorSim D x y` is nonnegative. -/
lemma posteriorSim_nonneg (D : Measure (X × κ)) (x y : X) : 0 ≤ posteriorSim D x y :=
  Finset.sum_nonneg fun k _ ↦ mul_nonneg (posteriorProb_nonneg D x k) (posteriorProb_nonneg D y k)

/-- Joint measurability of `(x, y) ↦ posteriorSim D x y`. -/
@[fun_prop] lemma measurable_posteriorSim (D : Measure (X × κ)) :
    Measurable (fun p : X × X ↦ posteriorSim D p.1 p.2) :=
  Finset.measurable_sum Finset.univ fun k _ ↦
    ((measurable_posteriorProb D k).comp measurable_fst).mul
      ((measurable_posteriorProb D k).comp measurable_snd)

/-- Independent label draws from `pbcKernel D x` and `pbcKernel D y` coincide with probability
`posteriorSim D x y` (`\eqref{eqn:similarity}`). -/
theorem pbcKernel_prod_real_eq_posteriorSim [MeasurableSingletonClass κ]
    (D : Measure (X × κ)) (x y : X) :
    ((pbcKernel D x).prod (pbcKernel D y)).real {pq : κ × κ | pq.1 = pq.2} =
      posteriorSim D x y := by
  rcases isEmpty_or_nonempty κ with hκ | hκ
  · rw [Set.eq_empty_of_isEmpty {pq : κ × κ | pq.1 = pq.2}, measureReal_empty,
      posteriorSim_apply, Finset.univ_eq_empty, Finset.sum_empty]
  rw [show {pq : κ × κ | pq.1 = pq.2} =
      ⋃ k ∈ (Finset.univ : Finset κ), ({k} : Set κ) ×ˢ ({k} : Set κ) by ext ⟨_, _⟩; simp,
    measureReal_biUnion_finset (pairwiseDisjoint_prod_singleton Finset.univ fun k ↦ {k})
      (fun k _ ↦ (measurableSet_singleton k).prod (measurableSet_singleton k)), posteriorSim_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [measureReal_def, Measure.prod_prod, pbcKernel_apply_singleton, pbcKernel_apply_singleton,
    ← ENNReal.ofReal_mul (posteriorProb_nonneg D x k),
    ENNReal.toReal_ofReal (mul_nonneg (posteriorProb_nonneg D x k) (posteriorProb_nonneg D y k))]

/-- Row Gramian matrix `G = S * Sᵀ` of the collision matrix. -/
noncomputable def collisionGramian (D : Measure (X × κ)) : Matrix κ κ ℝ :=
  collisionMatrix D * (collisionMatrix D)ᵀ

lemma collisionGramian_def (D : Measure (X × κ)) :
    collisionGramian D = collisionMatrix D * (collisionMatrix D)ᵀ := by rfl

@[simp, grind =] lemma collisionGramian_apply (D : Measure (X × κ)) (i j : κ) :
    collisionGramian D i j = ∑ k : κ, collisionMatrix D i k * collisionMatrix D j k := by
  simp [collisionGramian_def, Matrix.mul_apply]

/-- Class-conditional expected similarity score vector `q(x) ∈ ℝ^κ` (`\eqref{eqn:eprob_vec}`). -/
noncomputable def expectedSimVec (D : Measure (X × κ)) (x : X) : κ → ℝ :=
  fun i ↦ ∫ y, posteriorSim D x y ∂(classCondMeasure D i)

lemma expectedSimVec_def (D : Measure (X × κ)) (x : X) :
    expectedSimVec D x = fun i ↦ ∫ y, posteriorSim D x y ∂(classCondMeasure D i) := by rfl

@[simp, grind =] lemma expectedSimVec_apply (D : Measure (X × κ)) (x : X) (i : κ) :
    expectedSimVec D x i = ∫ y, posteriorSim D x y ∂(classCondMeasure D i) := by rfl
end SimilarityAndGramian

end Papers.arxiv_2411_12127
