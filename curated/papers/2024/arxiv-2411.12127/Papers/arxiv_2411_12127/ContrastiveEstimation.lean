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

public import PaperLib.Probability.Concentration.StratifiedPairwisePAC
public import Papers.arxiv_2411_12127.GramianRecovery

/-!
# Pairwise Contrastive Gramian Estimation and Frobenius Optimization

Measure-theoretic and matrix-analytic formalization of Sections 3.2 and 3.3 of Friedbaum, Adiga,
and Tandon, *"Fine-Grained Uncertainty Quantification via Collisions"* (`arXiv:2411.12127`):

1. **Row Gramian and similarity bounds**:
   symmetry, positive semidefiniteness, uniform-prior double stochasticity, and Fubini / PBC
   iterated expectation identities for `collisionGramian D`; `[0, 1]` bounds on `posteriorSim D`;
   and expected self-similarity `1 - probBayesErrorRate D`.
2. **Difference training data, class-imbalance constant-zero accuracy,
   contrastive risks, and empirical Gramians**: `card = n ^ 2`, balanced negative-pair
   proportion `1 - 1 / K`
   (`9 / 10` at `K = 10`), exact unbiasedness of `contrastiveEmpiricalRisk`, and exact unbiasedness
   of `empiricalGramianStratified`.
3. **Frobenius Gramian optimization**: exact zero characterizations and global unique-minimizer
   guarantees for `collisionMatrix D`.

## Main declarations

* `Papers.arxiv_2411_12127.collisionGramian_isSymm`,
  `Papers.arxiv_2411_12127.collisionGramian_posSemidef`,
  `Papers.arxiv_2411_12127.collisionGramian_mem_doublyStochastic_of_uniform`,
  `Papers.arxiv_2411_12127.collisionGramian_eq_integral_prod_posteriorSim`,
  `Papers.arxiv_2411_12127.collisionGramian_eq_iterated_integral_posteriorSim`,
  `Papers.arxiv_2411_12127.collisionGramian_eq_iterated_integral_pbcKernel`,
  `Papers.arxiv_2411_12127.posteriorSim_mem_Icc`.
* `Papers.arxiv_2411_12127.differenceTrainingData`,
  `Papers.arxiv_2411_12127.differenceTrainingData_card`,
  `Papers.arxiv_2411_12127.balanced_differenceTrainingData_zero_proportion`,
  `Papers.arxiv_2411_12127.contrastiveRisk`,
  `Papers.arxiv_2411_12127.rawContrastiveEmpiricalRisk`,
  `Papers.arxiv_2411_12127.contrastiveEmpiricalRisk`,
  `Papers.arxiv_2411_12127.integral_contrastiveEmpiricalRisk_eq`,
  `Papers.arxiv_2411_12127.empiricalGramianGrid`,
  `Papers.arxiv_2411_12127.empiricalGramianStratified`,
  `Papers.arxiv_2411_12127.integral_empiricalGramianStratified_eq_of_posteriorSim`.
* `Papers.arxiv_2411_12127.gramianFitObjective`,
  `Papers.arxiv_2411_12127.stochasticPenalty`,
  `Papers.arxiv_2411_12127.penalizedGramianObjective`,
  `Papers.arxiv_2411_12127.penalizedGramianObjective_eq_zero_iff`,
  `Papers.arxiv_2411_12127.unique_minimizer_gramianFitObjective_of_uniform`.

## Source correspondence

Anchored to `main.tex` (`arXiv:2411.12127`):

* `\label{eqn:gramian_element}`, `\label{def:sim}`:
  `collisionGramian_isSymm`, `collisionGramian_posSemidef`,
  `collisionGramian_mem_doublyStochastic_of_uniform`,
  `collisionGramian_eq_integral_prod_posteriorSim`,
  `collisionGramian_eq_iterated_integral_posteriorSim`,
  `collisionGramian_eq_iterated_integral_pbcKernel`, `posteriorSim_le_one`,
  `posteriorSim_mem_Icc`, `integral_posteriorSim_diag_eq_one_sub_probBayesErrorRate`.
* `\label{eqn:diff_data}`, `\label{alg:collision_estimation}`:
  `differenceTrainingData`, `differenceTrainingData_card`,
  `balanced_differenceTrainingData_zero_proportion`, `contrastiveRisk`, `contrastiveRisk_eq`,
  `rawContrastiveEmpiricalRisk`, `contrastiveEmpiricalRisk`, `integral_contrastiveEmpiricalRisk_eq`,
  `empiricalGramianGrid`, `empiricalGramianStratified`,
  `integral_empiricalGramianStratified_eq_of_posteriorSim`.
* `\label{sec:collision_algorithm}`, `\label{eqn:objective}`:
  `gramianFitObjective`, `stochasticPenalty`, `penalizedGramianObjective`,
  `gramianFitObjective_eq_zero_iff`, `stochasticPenalty_eq_zero_iff_mem_rowStochastic`,
  `penalizedGramianObjective_eq_zero_iff`,
  `unique_minimizer_gramianFitObjective_of_uniform`.

## Formalization Notes

In `\eqref{eqn:V_E_risk}` (`main.tex`, line 538), the within-class
normalization denominator is printed as `(n / K)^2 - n` instead of `(n / K) * ((n / K) - 1)`,
causing division by zero when `n = K^2` and negative weighting when `n < K^2`. Both
`rawContrastiveEmpiricalRisk` (source formula) and `contrastiveEmpiricalRisk` (repaired U-statistic)
are provided here; the PAC generalization analysis is established in `PosteriorEstimation.lean`.
-/

public section
namespace Papers.arxiv_2411_12127

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal ProbabilityTheory Matrix

/-! ### Section 3.2: Row Gramian properties, similarity bounds, and contrastive risks -/

section ContrastiveLearning

section GramianAndSimProps
variable {X κ : Type*} [MeasurableSpace X] [MeasurableSpace κ] [Fintype κ]

/-- `collisionGramian D` is always symmetric. -/
theorem collisionGramian_isSymm (D : Measure (X × κ)) : (collisionGramian D).IsSymm := by
  ext i j
  simp only [Matrix.transpose_apply, collisionGramian_apply, mul_comm]

/-- `collisionGramian D` is always positive semidefinite. -/
theorem collisionGramian_posSemidef (D : Measure (X × κ)) : (collisionGramian D).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun x ↦ ?_
  · rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
    exact collisionGramian_isSymm D
  · rw [collisionGramian_def, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
      Matrix.mulVec_transpose, star_trivial]
    exact Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _

/-- Under uniform class priors, `collisionGramian D` is doubly stochastic. -/
theorem collisionGramian_mem_doublyStochastic_of_uniform [MeasurableSingletonClass κ]
    [DecidableEq κ] (D : Measure (X × κ)) [IsProbabilityMeasure D]
    (hunif : ∀ k : κ, classPrior D k = (Fintype.card κ : ℝ)⁻¹) :
    collisionGramian D ∈ doublyStochastic ℝ κ := by
  have hS := collisionMatrix_mem_doublyStochastic_of_uniform D hunif
  rw [collisionGramian_def]
  exact mul_mem hS (transpose_mem_doublyStochastic_iff.mpr hS)

private lemma integrable_posteriorProb_prod {μ ν : Measure X} [IsFiniteMeasure μ]
    [IsFiniteMeasure ν] (D : Measure (X × κ)) (k : κ) :
    Integrable (fun p : X × X ↦ posteriorProb D p.1 k * posteriorProb D p.2 k) (μ.prod ν) := by
  refine Integrable.of_bound
    (((measurable_posteriorProb D k).comp measurable_fst).mul
      ((measurable_posteriorProb D k).comp measurable_snd)).aestronglyMeasurable
    1 (ae_of_all _ fun p ↦ ?_)
  rw [Real.norm_of_nonneg
    (mul_nonneg (posteriorProb_nonneg D p.1 k) (posteriorProb_nonneg D p.2 k))]
  exact (mul_le_of_le_one_left (posteriorProb_nonneg D p.2 k)
    (posteriorProb_le_one D p.1 k)).trans (posteriorProb_le_one D p.2 k)

/-- Product-measure Fubini formula expressing `collisionGramian D i j` as the expected posterior
similarity over `(classCondMeasure D i).prod (classCondMeasure D j)`. -/
theorem collisionGramian_eq_integral_prod_posteriorSim (D : Measure (X × κ)) (i j : κ) :
    collisionGramian D i j =
      ∫ p : X × X, posteriorSim D p.1 p.2 ∂(classCondMeasure D i).prod (classCondMeasure D j) := by
  simp only [collisionGramian_apply, collisionMatrix_apply, posteriorSim_apply]
  have hprod : ∀ k : κ, (∫ x, posteriorProb D x k ∂classCondMeasure D i) *
      (∫ y, posteriorProb D y k ∂classCondMeasure D j) =
      ∫ p : X × X, posteriorProb D p.1 k * posteriorProb D p.2 k
        ∂(classCondMeasure D i).prod (classCondMeasure D j) := fun k ↦
    (integral_prod_mul (fun x ↦ posteriorProb D x k) (fun y ↦ posteriorProb D y k)).symm
  simp_rw [hprod]
  rw [← integral_finsetSum Finset.univ fun k _ ↦
    integrable_posteriorProb_prod D (μ := classCondMeasure D i) (ν := classCondMeasure D j) k]

/-- Iterated expectation formula for `collisionGramian D i j` via `posteriorSim D`
(`\eqref{eqn:Gramian_element}`). -/
theorem collisionGramian_eq_iterated_integral_posteriorSim (D : Measure (X × κ)) (i j : κ) :
    collisionGramian D i j =
      ∫ x, (∫ y, posteriorSim D x y ∂classCondMeasure D j) ∂classCondMeasure D i := by
  have hint : Integrable (fun p : X × X ↦ posteriorSim D p.1 p.2)
      ((classCondMeasure D i).prod (classCondMeasure D j)) := by
    simp_rw [posteriorSim_apply]
    exact integrable_finsetSum Finset.univ fun k _ ↦ integrable_posteriorProb_prod D k
  rw [collisionGramian_eq_integral_prod_posteriorSim, integral_prod _ hint]

/-- Probabilistic Bayes Classifier interpretation of `collisionGramian D i j`: `G_{i, j}` equals
the expected probability that independent label draws from `pbcKernel D x` and `pbcKernel D y`
coincide when `x ~ D_i` and `y ~ D_j` (`\eqref{eqn:gramian_element}`). -/
theorem collisionGramian_eq_iterated_integral_pbcKernel [MeasurableSingletonClass κ]
    (D : Measure (X × κ)) (i j : κ) :
    collisionGramian D i j = ∫ x, (∫ y,
      ((pbcKernel D x).prod (pbcKernel D y)).real {pq : κ × κ | pq.1 = pq.2}
      ∂classCondMeasure D j) ∂classCondMeasure D i := by
  simp_rw [pbcKernel_prod_real_eq_posteriorSim]
  exact collisionGramian_eq_iterated_integral_posteriorSim D i j

/-- Upper bound `posteriorSim D x y ≤ 1`. -/
theorem posteriorSim_le_one [Nonempty κ] (D : Measure (X × κ)) (x y : X) :
    posteriorSim D x y ≤ 1 := by
  rw [posteriorSim_apply]
  calc
    ∑ k : κ, posteriorProb D x k * posteriorProb D y k
        ≤ ∑ k : κ, posteriorProb D x k * 1 :=
      Finset.sum_le_sum fun k _ ↦
        mul_le_mul_of_nonneg_left (posteriorProb_le_one D y k) (posteriorProb_nonneg D x k)
    _ = 1 := by simp [sum_posteriorProb_eq_one]

/-- Every `posteriorSim D x y` lies in `[0, 1]`. -/
theorem posteriorSim_mem_Icc [Nonempty κ] (D : Measure (X × κ)) (x y : X) :
    posteriorSim D x y ∈ Set.Icc 0 1 :=
  ⟨posteriorSim_nonneg D x y, posteriorSim_le_one D x y⟩

/-- Expected self-similarity equals `1 - probBayesErrorRate D`. -/
theorem integral_posteriorSim_diag_eq_one_sub_probBayesErrorRate [MeasurableSingletonClass κ]
    (D : Measure (X × κ)) [IsProbabilityMeasure D] :
    ∫ x, posteriorSim D x x ∂(D.map Prod.fst) = 1 - probBayesErrorRate D := by
  rw [probBayesErrorRate_eq_integral_one_sub_sum_sq D]
  have hsub : (1 : ℝ) - ∫ x, (1 - ∑ k : κ, posteriorProb D x k ^ 2) ∂(D.map Prod.fst) =
      ∫ x, (∑ k : κ, posteriorProb D x k ^ 2) ∂(D.map Prod.fst) := by
    have hint_k : ∀ k : κ, Integrable (fun x ↦ posteriorProb D x k ^ 2) (D.map Prod.fst) := by
      intro k
      refine Integrable.of_bound ((measurable_posteriorProb D k).pow_const 2).aestronglyMeasurable
        1 (ae_of_all _ fun x ↦ ?_)
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact pow_le_one₀ (posteriorProb_nonneg D x k) (posteriorProb_le_one D x k)
    have hint_sum : Integrable (fun x ↦ ∑ k : κ, posteriorProb D x k ^ 2) (D.map Prod.fst) :=
      integrable_finsetSum Finset.univ fun k _ ↦ hint_k k
    rw [integral_sub (integrable_const 1) hint_sum, integral_const, probReal_univ, smul_eq_mul,
      one_mul]
    ring
  rw [hsub]
  congr 1; ext x; simp [posteriorSim_apply, sq]

end GramianAndSimProps

section ContrastiveDataAndRisk

/-- Pairwise difference training dataset: all ordered pairs of feature vectors from
`T : Fin n → X × κ` labeled `1` iff their classes match and `0` otherwise
(`\eqref{eqn:diff_data}`). -/
def differenceTrainingData {X κ : Type*} [DecidableEq κ] {n : ℕ} (T : Fin n → X × κ)
    (p : Fin n × Fin n) : (X × X) × ℝ :=
  (((T p.1).1, (T p.2).1), if (T p.1).2 = (T p.2).2 then 1 else 0)

lemma differenceTrainingData_def {X κ : Type*} [DecidableEq κ] {n : ℕ} (T : Fin n → X × κ) :
    differenceTrainingData T =
      fun p ↦ (((T p.1).1, (T p.2).1), if (T p.1).2 = (T p.2).2 then 1 else 0) := by rfl

@[simp, grind =] lemma differenceTrainingData_apply {X κ : Type*} [DecidableEq κ] {n : ℕ}
    (T : Fin n → X × κ) (p : Fin n × Fin n) :
    differenceTrainingData T p =
      (((T p.1).1, (T p.2).1), if (T p.1).2 = (T p.2).2 then 1 else 0) := by rfl

/-- The index domain of `differenceTrainingData T` has exact cardinality `n ^ 2`. -/
theorem differenceTrainingData_card (n : ℕ) : Fintype.card (Fin n × Fin n) = n ^ 2 := by
  simp [Fintype.card_prod, sq]

/-- **Class imbalance of unstratified `differenceTrainingData`**: on any balanced dataset
`T : Fin n → X × κ` with `(classPartition T k).card = m ≥ 1` for every class `k : κ` (`n = K * m`),
the proportion of ordered pairs labeled `0` (hence accurately classified by the constant-zero
classifier `V ≡ 0`) equals `1 - (Fintype.card κ : ℝ)⁻¹` (e.g. `9 / 10` for `10` classes). -/
theorem balanced_differenceTrainingData_zero_proportion {X κ : Type*} [Fintype κ] [DecidableEq κ]
    [Nonempty κ] {n m : ℕ} (hm : 1 ≤ m) {T : Fin n → X × κ}
    (hbal : ∀ k : κ, (classPartition T k).card = m) :
    ((Finset.univ.filter fun p : Fin n × Fin n ↦ (differenceTrainingData T p).2 = 0).card : ℝ) /
      (n ^ 2 : ℝ) = 1 - (Fintype.card κ : ℝ)⁻¹ := by
  have hn_part : ∑ k : κ, (classPartition T k).card = n := by
    simpa [classPartition_def] using
      (Finset.card_eq_sum_card_fiberwise (f := fun i : Fin n ↦ (T i).2)
        (s := Finset.univ) (t := Finset.univ) (fun _ _ ↦ Finset.mem_univ _)).symm
  have hn : n = Fintype.card κ * m := by
    rw [← hn_part, Finset.sum_congr rfl fun k _ ↦ hbal k, Finset.sum_const, Finset.card_univ,
      smul_eq_mul]
  have hsame : (Finset.univ.filter fun p : Fin n × Fin n ↦ (T p.1).2 = (T p.2).2).card =
      Fintype.card κ * m ^ 2 := by
    have hbij : (Finset.univ.filter fun p : Fin n × Fin n ↦ (T p.1).2 = (T p.2).2) =
        Finset.biUnion Finset.univ (fun k : κ ↦ classPartition T k ×ˢ classPartition T k) := by
      ext ⟨i, j⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
        Finset.mem_product, mem_classPartition_iff]
      exact ⟨fun h ↦ ⟨(T i).2, rfl, h.symm⟩, fun ⟨_, hi, hj⟩ ↦ hi.trans hj.symm⟩
    have hdisj : Set.PairwiseDisjoint (↑(Finset.univ : Finset κ))
        (fun k : κ ↦ classPartition T k ×ˢ classPartition T k) :=
      fun a _ b _ hab ↦ Finset.disjoint_left.mpr fun ⟨i, _⟩ ha hb ↦
        hab ((mem_classPartition_iff.mp (Finset.mem_product.mp ha).1).symm.trans
          (mem_classPartition_iff.mp (Finset.mem_product.mp hb).1))
    rw [hbij, Finset.card_biUnion hdisj]
    simp_rw [Finset.card_product, hbal, ← sq, Finset.sum_const, Finset.card_univ, smul_eq_mul]
  have hfilt : (Finset.univ.filter fun p : Fin n × Fin n ↦ (differenceTrainingData T p).2 = 0) =
      (Finset.univ.filter fun p : Fin n × Fin n ↦ (T p.1).2 = (T p.2).2)ᶜ := by
    ext p; simp [differenceTrainingData_apply]
  have hcard0 : (Finset.univ.filter fun p : Fin n × Fin n ↦
      (differenceTrainingData T p).2 = 0).card = n ^ 2 - Fintype.card κ * m ^ 2 := by
    rw [hfilt, Finset.card_compl, Fintype.card_prod, Fintype.card_fin, ← sq, hsame]
  have hle : Fintype.card κ * m ^ 2 ≤ n ^ 2 := by
    rw [hn, mul_pow]
    exact Nat.mul_le_mul_right (m ^ 2) (Nat.le_self_pow two_ne_zero _)
  have hκ_ne : (Fintype.card κ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [hcard0, Nat.cast_sub hle, hn]
  push_cast
  field_simp [hκ_ne, hm_ne]

/-- Population pairwise contrastive risk `R(V)` balanced across distinct-class and same-class
class-conditional pairs (`\eqref{eqn:V_risk}`). -/
noncomputable def contrastiveRisk {X κ : Type*} [MeasurableSpace X] [MeasurableSpace κ] [Fintype κ]
    (D : Measure (X × κ)) (ℓ : Bool → ℝ → ℝ) (V : X × X → ℝ) : ℝ :=
  pairwiseClassifierRisk (classCondMeasure D) ℓ V

lemma contrastiveRisk_def {X κ : Type*} [MeasurableSpace X] [MeasurableSpace κ] [Fintype κ]
    (D : Measure (X × κ)) (ℓ : Bool → ℝ → ℝ) (V : X × X → ℝ) :
    contrastiveRisk D ℓ V = pairwiseClassifierRisk (classCondMeasure D) ℓ V := by rfl

/-- Explicit expansion of `contrastiveRisk D ℓ V` into cross-class and within-class sums. -/
theorem contrastiveRisk_eq {X κ : Type*} [MeasurableSpace X] [MeasurableSpace κ] [Fintype κ]
    [DecidableEq κ] (D : Measure (X × κ)) (ℓ : Bool → ℝ → ℝ) (V : X × X → ℝ) :
    contrastiveRisk D ℓ V =
      ((Fintype.card κ * (Fintype.card κ - 1) : ℕ) : ℝ)⁻¹ *
          ∑ i : κ, ∑ j ∈ Finset.univ.erase i,
            ∫ p, ℓ false (V p) ∂(classCondMeasure D i).prod (classCondMeasure D j) +
        ((Fintype.card κ : ℕ) : ℝ)⁻¹ *
          ∑ k : κ, ∫ p, ℓ true (V p) ∂(classCondMeasure D k).prod (classCondMeasure D k) := by
  rw [contrastiveRisk_def, pairwiseClassifierRisk_def, stratifiedPairwiseMean_def,
    crossStratumPairwiseMean_def, withinStratumPairwiseMean_def]

/-- Literal within-class normalization formula from the source empirical contrastive risk
(`\eqref{eqn:V_E_risk}`), using `(m^2 - K * m)` as the within-class denominator on `m = n / K`
samples per class. -/
noncomputable def rawContrastiveEmpiricalRisk {X κ : Type*} [Fintype κ] [DecidableEq κ] (m : ℕ)
    (ℓ : Bool → ℝ → ℝ) (V : X × X → ℝ) (S : κ × Fin m → X) : ℝ :=
  ((Fintype.card κ * (Fintype.card κ - 1) : ℕ) : ℝ)⁻¹ *
      ∑ i : κ, ∑ j ∈ Finset.univ.erase i,
        ((m : ℝ) ^ 2)⁻¹ * ∑ r : Fin m, ∑ s : Fin m, ℓ false (V (S (i, r), S (j, s))) +
    ((Fintype.card κ : ℕ) : ℝ)⁻¹ *
      ∑ k : κ, (((m : ℝ) ^ 2 - (Fintype.card κ : ℝ) * (m : ℝ))⁻¹ *
        ∑ r : Fin m, ∑ s ∈ Finset.univ.erase r, ℓ true (V (S (k, r), S (k, s))))

lemma rawContrastiveEmpiricalRisk_def {X κ : Type*} [Fintype κ] [DecidableEq κ] (m : ℕ)
    (ℓ : Bool → ℝ → ℝ) (V : X × X → ℝ) (S : κ × Fin m → X) :
    rawContrastiveEmpiricalRisk m ℓ V S =
      ((Fintype.card κ * (Fintype.card κ - 1) : ℕ) : ℝ)⁻¹ *
          ∑ i : κ, ∑ j ∈ Finset.univ.erase i,
            ((m : ℝ) ^ 2)⁻¹ * ∑ r : Fin m, ∑ s : Fin m, ℓ false (V (S (i, r), S (j, s))) +
        ((Fintype.card κ : ℕ) : ℝ)⁻¹ *
          ∑ k : κ, (((m : ℝ) ^ 2 - (Fintype.card κ : ℝ) * (m : ℝ))⁻¹ *
            ∑ r : Fin m, ∑ s ∈ Finset.univ.erase r, ℓ true (V (S (k, r), S (k, s)))) := by rfl

/-- Unbiased stratified empirical contrastive risk with exact within-class pair count
`m * (m - 1)`. -/
noncomputable def contrastiveEmpiricalRisk {X κ : Type*} [Fintype κ] (m : ℕ) (ℓ : Bool → ℝ → ℝ)
    (V : X × X → ℝ) (S : κ × Fin m → X) : ℝ :=
  empiricalPairwiseClassifierRisk m ℓ V S

lemma contrastiveEmpiricalRisk_def {X κ : Type*} [Fintype κ] (m : ℕ) (ℓ : Bool → ℝ → ℝ)
    (V : X × X → ℝ) (S : κ × Fin m → X) :
    contrastiveEmpiricalRisk m ℓ V S = empiricalPairwiseClassifierRisk m ℓ V S := by rfl

/-- **Exact unbiasedness of `contrastiveEmpiricalRisk`**: for `2 ≤ Fintype.card κ`, `2 ≤ m`,
positive priors, and bounded measurable losses `ℓ b y ∈ [0, B_ℓ]`, the expectation of
`contrastiveEmpiricalRisk m ℓ V` equals `contrastiveRisk D ℓ V`. -/
theorem integral_contrastiveEmpiricalRisk_eq {X κ : Type*} [MeasurableSpace X] [MeasurableSpace κ]
    [Fintype κ] (D : Measure (X × κ)) [IsFiniteMeasure D] (hpos : ∀ k : κ, 0 < classPrior D k)
    (hκ : 2 ≤ Fintype.card κ) {m : ℕ} (hm : 2 ≤ m) {ℓ : Bool → ℝ → ℝ}
    (hℓ : ∀ b, Measurable (ℓ b)) {Bℓ : ℝ} (hℓ_bdd : ∀ b y, ℓ b y ∈ Set.Icc 0 Bℓ)
    {V : X × X → ℝ} (hV : Measurable V) :
    ∫ S, contrastiveEmpiricalRisk m ℓ V S ∂stratifiedSampleMeasure (classCondMeasure D) m =
      contrastiveRisk D ℓ V := by
  have hprob : ∀ k, IsProbabilityMeasure (classCondMeasure D k) := fun k ↦
    isProbabilityMeasure_classCondMeasure D (hpos k)
  exact integral_empiricalPairwiseClassifierRisk_eq (classCondMeasure D) hκ hm hℓ hℓ_bdd hV

/-- Partition-based empirical Gramian estimator averaging pairwise similarity outputs over class
subsets `T i` and `T j` (`\eqref{eqn:gram_element_est}`). -/
noncomputable def empiricalGramianGrid {X κ : Type*} (T : κ → Finset X)
    (V : X × X → ℝ) : Matrix κ κ ℝ :=
  Matrix.of fun i j ↦ (((T i).card * (T j).card : ℕ) : ℝ)⁻¹ * ∑ x ∈ T i, ∑ y ∈ T j, V (x, y)

lemma empiricalGramianGrid_def {X κ : Type*} (T : κ → Finset X) (V : X × X → ℝ) :
    empiricalGramianGrid T V = Matrix.of fun i j ↦
      (((T i).card * (T j).card : ℕ) : ℝ)⁻¹ * ∑ x ∈ T i, ∑ y ∈ T j, V (x, y) := by rfl

@[simp, grind =] lemma empiricalGramianGrid_apply {X κ : Type*} (T : κ → Finset X)
    (V : X × X → ℝ) (i j : κ) :
    empiricalGramianGrid T V i j =
      (((T i).card * (T j).card : ℕ) : ℝ)⁻¹ * ∑ x ∈ T i, ∑ y ∈ T j, V (x, y) := by rfl

/-- Stratified U-statistic Gramian estimator averaging all distinct-sample pairs per `(i, j)`. -/
noncomputable def empiricalGramianStratified {X κ : Type*} [DecidableEq κ] (m : ℕ)
    (V : X × X → ℝ) (S : κ × Fin m → X) : Matrix κ κ ℝ :=
  Matrix.of fun i j ↦
    if i = j then
      ((m * (m - 1) : ℕ) : ℝ)⁻¹ * ∑ r : Fin m, ∑ s ∈ Finset.univ.erase r, V (S (i, r), S (i, s))
    else ((m ^ 2 : ℕ) : ℝ)⁻¹ * ∑ r : Fin m, ∑ s : Fin m, V (S (i, r), S (j, s))

lemma empiricalGramianStratified_def {X κ : Type*} [DecidableEq κ] (m : ℕ)
    (V : X × X → ℝ) (S : κ × Fin m → X) :
    empiricalGramianStratified m V S = Matrix.of fun i j ↦
      if i = j then
        ((m * (m - 1) : ℕ) : ℝ)⁻¹ * ∑ r : Fin m, ∑ s ∈ Finset.univ.erase r, V (S (i, r), S (i, s))
      else ((m ^ 2 : ℕ) : ℝ)⁻¹ * ∑ r : Fin m, ∑ s : Fin m, V (S (i, r), S (j, s)) := by rfl

@[simp, grind =] lemma empiricalGramianStratified_apply {X κ : Type*} [DecidableEq κ]
    (m : ℕ) (V : X × X → ℝ) (S : κ × Fin m → X) (i j : κ) :
    empiricalGramianStratified m V S i j =
      if i = j then
        ((m * (m - 1) : ℕ) : ℝ)⁻¹ * ∑ r : Fin m, ∑ s ∈ Finset.univ.erase r, V (S (i, r), S (i, s))
      else ((m ^ 2 : ℕ) : ℝ)⁻¹ * ∑ r : Fin m, ∑ s : Fin m, V (S (i, r), S (j, s)) := by rfl

/-- Exact unbiasedness of `empiricalGramianStratified m (posteriorSim D)` for `collisionGramian D`
over all `(i, j)` whenever `2 ≤ m` and all class priors are positive. -/
theorem integral_empiricalGramianStratified_eq_of_posteriorSim {X κ : Type*} [MeasurableSpace X]
    [MeasurableSpace κ] [Fintype κ] [DecidableEq κ] (D : Measure (X × κ)) [IsFiniteMeasure D]
    (hpos : ∀ k : κ, 0 < classPrior D k) {m : ℕ} (hm : 2 ≤ m) (i j : κ) :
    ∫ S, empiricalGramianStratified m (fun p : X × X ↦ posteriorSim D p.1 p.2) S i j
        ∂stratifiedSampleMeasure (classCondMeasure D) m = collisionGramian D i j := by
  have hprob : ∀ k, IsProbabilityMeasure (classCondMeasure D k) := fun k ↦
    isProbabilityMeasure_classCondMeasure D (hpos k)
  have hne_κ : Nonempty κ := ⟨i⟩
  have hV_meas : Measurable (fun p : X × X ↦ posteriorSim D p.1 p.2) := measurable_posteriorSim D
  have hpair : ∀ {p q : κ × Fin m}, p ≠ q →
      Integrable (fun S : κ × Fin m → X ↦ posteriorSim D (S p) (S q))
        (stratifiedSampleMeasure (classCondMeasure D) m) ∧
      ∫ S, posteriorSim D (S p) (S q) ∂stratifiedSampleMeasure (classCondMeasure D) m =
        collisionGramian D p.1 q.1 := by
    intro p q hpq
    have hm_pq : Measurable (fun S : κ × Fin m → X ↦ posteriorSim D (S p) (S q)) := by
      change Measurable
        ((fun z : X × X ↦ posteriorSim D z.1 z.2) ∘ fun S : κ × Fin m → X ↦ (S p, S q))
      exact hV_meas.comp ((measurable_pi_apply p).prodMk (measurable_pi_apply q))
    have hint : Integrable (fun S : κ × Fin m → X ↦ posteriorSim D (S p) (S q))
        (stratifiedSampleMeasure (classCondMeasure D) m) :=
      Integrable.of_bound hm_pq.aestronglyMeasurable 1 (ae_of_all _ fun S ↦ by
        rw [Real.norm_of_nonneg (posteriorSim_nonneg D _ _)]
        exact posteriorSim_le_one D _ _)
    refine ⟨hint, ?_⟩
    have hmap := integral_map (μ := stratifiedSampleMeasure (classCondMeasure D) m)
      ((measurable_pi_apply p).prodMk (measurable_pi_apply q)).aemeasurable
      hV_meas.aestronglyMeasurable
    rw [map_pair_stratifiedSampleMeasure (classCondMeasure D) hpq,
      ← collisionGramian_eq_integral_prod_posteriorSim] at hmap
    exact hmap.symm
  by_cases hij : i = j
  · subst hij
    simp only [empiricalGramianStratified_apply, ↓reduceIte]
    have hIt : ∀ (r s : Fin m), s ∈ Finset.univ.erase r →
        Integrable (fun S : κ × Fin m → X ↦ posteriorSim D (S (i, r)) (S (i, s)))
          (stratifiedSampleMeasure (classCondMeasure D) m) := fun r s hs ↦
      (hpair (fun h ↦ (Finset.mem_erase.mp hs).1 (Prod.ext_iff.mp h).2.symm)).1
    rw [integral_const_mul, integral_finsetSum Finset.univ fun r _ ↦
      integrable_finsetSum _ fun s hs ↦ hIt r s hs]
    have hrow : ∀ r : Fin m, ∫ S, ∑ s ∈ Finset.univ.erase r, posteriorSim D (S (i, r)) (S (i, s))
        ∂stratifiedSampleMeasure (classCondMeasure D) m =
          ((m - 1 : ℕ) : ℝ) * collisionGramian D i i := fun r ↦ by
      rw [integral_finsetSum _ fun s hs ↦ hIt r s hs]
      have hs_eq : ∀ s ∈ Finset.univ.erase r,
          ∫ S, posteriorSim D (S (i, r)) (S (i, s))
            ∂stratifiedSampleMeasure (classCondMeasure D) m = collisionGramian D i i :=
        fun s hs ↦ (hpair (fun h ↦ (Finset.mem_erase.mp hs).1 (Prod.ext_iff.mp h).2.symm)).2
      rw [Finset.sum_congr rfl hs_eq, Finset.sum_const]
      rw [Finset.card_erase_of_mem (Finset.mem_univ r), Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]
    simp_rw [hrow, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hm1_ne : ((m - 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [show ((m * (m - 1) : ℕ) : ℝ) = (m : ℝ) * ((m - 1 : ℕ) : ℝ) by push_cast; ring]
    field_simp [hm_ne, hm1_ne]
  · simp only [empiricalGramianStratified_apply, hij, ↓reduceIte]
    have hIt : ∀ (r s : Fin m),
        Integrable (fun S : κ × Fin m → X ↦ posteriorSim D (S (i, r)) (S (j, s)))
          (stratifiedSampleMeasure (classCondMeasure D) m) := fun r s ↦
      (hpair (fun h ↦ hij (Prod.ext_iff.mp h).1)).1
    rw [integral_const_mul, integral_finsetSum Finset.univ fun r _ ↦
      integrable_finsetSum Finset.univ fun s _ ↦ hIt r s]
    have hrow : ∀ r : Fin m, ∫ S, ∑ s : Fin m, posteriorSim D (S (i, r)) (S (j, s))
        ∂stratifiedSampleMeasure (classCondMeasure D) m =
          (m : ℝ) * collisionGramian D i j := fun r ↦ by
      rw [integral_finsetSum Finset.univ fun s _ ↦ hIt r s]
      have hs_eq : ∀ s : Fin m,
          ∫ S, posteriorSim D (S (i, r)) (S (j, s))
            ∂stratifiedSampleMeasure (classCondMeasure D) m = collisionGramian D i j :=
        fun s ↦ (hpair (fun h ↦ hij (Prod.ext_iff.mp h).1)).2
      rw [Finset.sum_congr rfl fun s _ ↦ hs_eq s, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul]
    simp_rw [hrow, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    push_cast
    field_simp [hm_ne]

end ContrastiveDataAndRisk

end ContrastiveLearning

/-! ### Section 3.3: Gramian optimization and penalized objective -/

section FrobeniusOptimization

open scoped Matrix.Norms.Frobenius

section FrobeniusDefs

variable {κ : Type*} [Fintype κ]

/-- Unpenalized Frobenius Gramian fit objective `‖S * Sᵀ - Ghat‖_F`
(`\eqref{eqn:optimization}`). -/
noncomputable def gramianFitObjective (Ghat S : Matrix κ κ ℝ) : ℝ := ‖S * Sᵀ - Ghat‖

lemma gramianFitObjective_def (Ghat S : Matrix κ κ ℝ) :
    gramianFitObjective Ghat S = ‖S * Sᵀ - Ghat‖ := by rfl

/-- `gramianFitObjective Ghat S` is nonnegative. -/
lemma gramianFitObjective_nonneg (Ghat S : Matrix κ κ ℝ) : 0 ≤ gramianFitObjective Ghat S :=
  norm_nonneg _

/-- Exact zero characterization of `gramianFitObjective`. -/
theorem gramianFitObjective_eq_zero_iff (Ghat S : Matrix κ κ ℝ) :
    gramianFitObjective Ghat S = 0 ↔ S * Sᵀ = Ghat := by
  rw [gramianFitObjective_def, norm_eq_zero, sub_eq_zero]

/-- Row-stochasticity penalty `∑ i, |∑ j, S i j - 1| - ∑ i, ∑ j, min (S i j) 0`
(`\eqref{eqn:objective}`). -/
def stochasticPenalty (S : Matrix κ κ ℝ) : ℝ :=
  (∑ i : κ, |∑ j : κ, S i j - 1|) - ∑ i : κ, ∑ j : κ, min (S i j) 0

lemma stochasticPenalty_def (S : Matrix κ κ ℝ) :
    stochasticPenalty S =
      (∑ i : κ, |∑ j : κ, S i j - 1|) - ∑ i : κ, ∑ j : κ, min (S i j) 0 := by rfl

/-- `stochasticPenalty S` is nonnegative. -/
lemma stochasticPenalty_nonneg (S : Matrix κ κ ℝ) : 0 ≤ stochasticPenalty S := by
  rw [stochasticPenalty_def, sub_eq_add_neg, ← Finset.sum_neg_distrib]
  refine add_nonneg (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
    (Finset.sum_nonneg fun i _ ↦ ?_)
  rw [← Finset.sum_neg_distrib]
  exact Finset.sum_nonneg fun j _ ↦ neg_nonneg.mpr (min_le_right _ _)

/-- The row-stochasticity penalty vanishes if and only if `S` is row-stochastic. -/
theorem stochasticPenalty_eq_zero_iff_mem_rowStochastic [DecidableEq κ] (S : Matrix κ κ ℝ) :
    stochasticPenalty S = 0 ↔ S ∈ Matrix.rowStochastic ℝ κ := by
  rw [stochasticPenalty_def, sub_eq_add_neg, ← Finset.sum_neg_distrib,
    add_eq_zero_iff_of_nonneg (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
      (Finset.sum_nonneg fun _ _ ↦
        neg_nonneg.mpr (Finset.sum_nonpos fun _ _ ↦ min_le_right _ _)),
    Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ abs_nonneg _),
    Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦
      neg_nonneg.mpr (Finset.sum_nonpos fun _ _ ↦ min_le_right _ _)),
    Matrix.mem_rowStochastic_iff_sum]
  constructor
  · rintro ⟨hrow, hneg⟩
    refine ⟨fun i j ↦ ?_, fun i ↦ sub_eq_zero.mp (abs_eq_zero.mp (hrow i (Finset.mem_univ i)))⟩
    have hi := Finset.sum_eq_zero_iff_of_nonpos (fun k _ ↦ min_le_right (S i k) 0) |>.mp
      (neg_eq_zero.mp (hneg i (Finset.mem_univ i))) j (Finset.mem_univ j)
    have hle := min_le_left (S i j) 0
    linarith
  · rintro ⟨hnn, hrow⟩
    refine ⟨fun i _ ↦ by rw [hrow i, sub_self, abs_zero], fun i _ ↦ ?_⟩
    rw [neg_eq_zero]
    exact Finset.sum_eq_zero fun j _ ↦ min_eq_right (hnn i j)

/-- Penalized Gramian optimization objective
`gramianFitObjective Ghat S + lam * stochasticPenalty S` (`\eqref{eqn:objective}`). -/
noncomputable def penalizedGramianObjective (lam : ℝ) (Ghat S : Matrix κ κ ℝ) : ℝ :=
  gramianFitObjective Ghat S + lam * stochasticPenalty S

lemma penalizedGramianObjective_def (lam : ℝ) (Ghat S : Matrix κ κ ℝ) :
    penalizedGramianObjective lam Ghat S = gramianFitObjective Ghat S + lam * stochasticPenalty S :=
  by rfl

/-- For `0 ≤ lam`, `penalizedGramianObjective lam Ghat S` is nonnegative. -/
lemma penalizedGramianObjective_nonneg {lam : ℝ} (hlam : 0 ≤ lam) (Ghat S : Matrix κ κ ℝ) :
    0 ≤ penalizedGramianObjective lam Ghat S :=
  add_nonneg (gramianFitObjective_nonneg Ghat S) (mul_nonneg hlam (stochasticPenalty_nonneg S))

/-- For `0 < lam`, `penalizedGramianObjective lam Ghat S = 0` holds if and only if `S * Sᵀ = Ghat`
and `S ∈ Matrix.rowStochastic ℝ κ`. -/
theorem penalizedGramianObjective_eq_zero_iff [DecidableEq κ] {lam : ℝ} (hlam : 0 < lam)
    (Ghat S : Matrix κ κ ℝ) :
    penalizedGramianObjective lam Ghat S = 0 ↔
      S * Sᵀ = Ghat ∧ S ∈ Matrix.rowStochastic ℝ κ := by
  rw [penalizedGramianObjective_def,
    add_eq_zero_iff_of_nonneg (gramianFitObjective_nonneg Ghat S)
      (mul_nonneg hlam.le (stochasticPenalty_nonneg S)),
    gramianFitObjective_eq_zero_iff, mul_eq_zero,
    stochasticPenalty_eq_zero_iff_mem_rowStochastic]
  simp [hlam.ne']

end FrobeniusDefs

/-- **Global optimality and uniqueness theorem**: under uniform
class priors and strict row diagonal dominance of `S = collisionMatrix D`, `S` globally minimizes
both `gramianFitObjective` and `penalizedGramianObjective` at value `0`, and is the unique symmetric
weakly row diagonally dominant nonnegative minimizer (and unique symmetric weakly row diagonally
dominant zero of the penalized objective). -/
theorem unique_minimizer_gramianFitObjective_of_uniform {X κ : Type*} [MeasurableSpace X]
    [MeasurableSpace κ] [MeasurableSingletonClass κ] [Fintype κ] [DecidableEq κ]
    (D : Measure (X × κ)) [IsProbabilityMeasure D]
    (hunif : ∀ k : κ, classPrior D k = (Fintype.card κ : ℝ)⁻¹)
    (hS_dom : (collisionMatrix D).IsStrictlyRowDiagDominant) {lam : ℝ} (hlam : 0 < lam) :
    let S := collisionMatrix D
    let G := collisionGramian D
    gramianFitObjective G S = 0 ∧
      penalizedGramianObjective lam G S = 0 ∧
      (∀ L : Matrix κ κ ℝ, L.IsRowDiagDominant → (∀ i j, 0 ≤ L i j) → L.IsSymm →
        (∀ M : Matrix κ κ ℝ, gramianFitObjective G L ≤ gramianFitObjective G M) → L = S) ∧
      (∀ L : Matrix κ κ ℝ, L.IsRowDiagDominant → L.IsSymm →
        penalizedGramianObjective lam G L = 0 → L = S) := by
  dsimp only
  set S := collisionMatrix D
  set G := collisionGramian D
  have hS_row : S ∈ Matrix.rowStochastic ℝ κ :=
    collisionMatrix_mem_rowStochastic D fun k ↦ by
      have hne : Nonempty κ := ⟨k⟩; rw [hunif k]
      exact inv_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos)
  have hfit0 : gramianFitObjective G S = 0 :=
    (gramianFitObjective_eq_zero_iff G S).mpr (collisionGramian_def D).symm
  have hpen0 : penalizedGramianObjective lam G S = 0 :=
    (penalizedGramianObjective_eq_zero_iff hlam G S).mpr ⟨(collisionGramian_def D).symm, hS_row⟩
  refine ⟨hfit0, hpen0, fun L hL_dom hL_nn hL_symm hmin ↦ ?_, fun L hL_dom hL_symm hL0 ↦ ?_⟩
  · have hL0 : gramianFitObjective G L = 0 :=
      le_antisymm ((hmin S).trans_eq hfit0) (gramianFitObjective_nonneg G L)
    exact collisionMatrix_eq_of_isRowDiagDominant_of_uniform D hunif hS_dom hL_dom hL_nn hL_symm
      ((gramianFitObjective_eq_zero_iff G L).mp hL0)
  · obtain ⟨hgram, hL_row⟩ := (penalizedGramianObjective_eq_zero_iff hlam G L).mp hL0
    exact collisionMatrix_eq_of_isRowDiagDominant_of_uniform D hunif hS_dom hL_dom
      (fun _ _ ↦ Matrix.nonneg_of_mem_rowStochastic hL_row) hL_symm hgram

end FrobeniusOptimization

end Papers.arxiv_2411_12127
