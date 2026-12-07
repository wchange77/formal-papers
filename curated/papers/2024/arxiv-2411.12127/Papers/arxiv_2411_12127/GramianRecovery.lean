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

public import PaperLib.Analysis.Matrix.LinearSystemPerturb
public import PaperLib.LinearAlgebra.Matrix.GramFactorization
public import PaperLib.Probability.Concentration.StratifiedPairwise
public import Papers.arxiv_2411_12127.BayesAndCaseStudy

/-!
# Baseline Estimators and Row Gramian Recoverability

Measure-theoretic and matrix-analytic formalization of Section 3 (baseline posterior-averaging
estimator `\eqref{eqn:naive_approx}` and Algorithm 3 `\label{alg:baseline}`), Section 3.1
(strict diagonal dominance characterizations, Remark on Symmetry non-uniqueness witness, Gerschgorin
Circle Theorem, orthogonal row-Gramian equivalence `\label{lemma:unique_ortho}`, and unique row
Gramian recovery `\label{thm:unique_root}`), and Appendix 6.1.2 of
Friedbaum, Adiga, and Tandon, *"Fine-Grained Uncertainty Quantification via Collisions"*
(`arXiv:2411.12127`).

## Main declarations

* `Papers.arxiv_2411_12127.classPartition`,
  `Papers.arxiv_2411_12127.baselineCollisionMatrix`,
  `Papers.arxiv_2411_12127.baselineCollisionStratified`,
  `Papers.arxiv_2411_12127.integral_baselineCollisionStratified_eq_collisionMatrix`.
* `Papers.arxiv_2411_12127.isStrictlyRowDiagDominant_collisionMatrix_iff_half_lt`,
  `Papers.arxiv_2411_12127.isStrictlyRowDiagDominant_collisionMatrix_iff_expectation`,
  `Papers.arxiv_2411_12127.exists_dominanceFactor_lt_one_collisionMatrix`,
  `Papers.arxiv_2411_12127.nonUniformMeasureThree`,
  `Papers.arxiv_2411_12127.nonUniform_gramian_nonunique`.
* `Papers.arxiv_2411_12127.gershgorin_circle_theorem`,
  `Papers.arxiv_2411_12127.posDef_of_isStrictlyRowDiagDominant_of_isSymm`,
  `Papers.arxiv_2411_12127.unique_posSemidef_sqrt_of_sq_eq`,
  `Papers.arxiv_2411_12127.orthogonal_mul_eq_iff_gram_eq`,
  `Papers.arxiv_2411_12127.unique_diagDom_nonneg_symm_of_mul_transpose_eq`,
  `Papers.arxiv_2411_12127.existsUnique_diagDom_nonneg_symm_of_gram`,
  `Papers.arxiv_2411_12127.collisionMatrix_eq_of_isRowDiagDominant_of_uniform`.

## Source correspondence

Anchored to `main.tex` (`arXiv:2411.12127`):

* `\label{eqn:naive_approx}`, `\label{alg:baseline}`: `classPartition`, `baselineCollisionMatrix`,
  `baselineCollisionStratified`, `baselineCollisionMatrix_mem_rowStochastic`,
  `integral_baselineCollisionStratified_eq_collisionMatrix`.
* `\label{eqn:daigonal_dominance}`, `\label{eqn:dominance_interpretation}`:
  `isStrictlyRowDiagDominant_collisionMatrix_iff_half_lt`,
  `isStrictlyRowDiagDominant_collisionMatrix_iff_expectation`,
  `exists_dominanceFactor_lt_one_collisionMatrix`.
* Remark on Symmetry: `nonUniformPriorThree`,
  `nonUniformDensFinThree`, `nonUniformMeasureThree`, `nonUniformRotationFinThree`,
  `nonUniform_gramian_nonunique`.
* Gerschgorin (`theorem*`), `\label{thm:unique_root}`: `gershgorin_circle_theorem`,
  `posDef_of_isStrictlyRowDiagDominant_of_isSymm`, `unique_posSemidef_sqrt_of_sq_eq`,
  `orthogonal_mul_eq_iff_gram_eq`, `unique_diagDom_nonneg_symm_of_mul_transpose_eq`,
  `existsUnique_diagDom_nonneg_symm_of_gram`,
  `collisionMatrix_eq_of_isRowDiagDominant_of_uniform`.

## Formalization Notes

None.
-/

public section
namespace Papers.arxiv_2411_12127

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal ProbabilityTheory Matrix

/-! ### Section 3 (Intro): Baseline posterior-averaging estimator (`\eqref{eqn:naive_approx}`) -/

section Baseline

/-- Index subset `T_k = {i ∈ Fin n | (T i).2 = k}` partitioning a labeled sample
`T : Fin n → X × κ`. -/
def classPartition {X κ : Type*} [DecidableEq κ] {n : ℕ} (T : Fin n → X × κ) (k : κ) :
    Finset (Fin n) :=
  Finset.univ.filter fun idx ↦ (T idx).2 = k

lemma classPartition_def {X κ : Type*} [DecidableEq κ] {n : ℕ} (T : Fin n → X × κ) (k : κ) :
    classPartition T k = Finset.univ.filter fun idx ↦ (T idx).2 = k := by rfl

@[simp, grind =] lemma mem_classPartition_iff {X κ : Type*} [DecidableEq κ] {n : ℕ}
    {T : Fin n → X × κ} {k : κ} {idx : Fin n} :
    idx ∈ classPartition T k ↔ (T idx).2 = k := by
  simp [classPartition_def]

/-- Baseline empirical collision matrix averaging classifier probability vectors over each class
partition (`\eqref{eqn:naive_approx}`). -/
noncomputable def baselineCollisionMatrix {X κ : Type*} [DecidableEq κ] {n : ℕ}
    (T : Fin n → X × κ) (M : X → κ → ℝ) : Matrix κ κ ℝ :=
  Matrix.of fun i j ↦
    (((classPartition T i).card : ℝ)⁻¹) * ∑ idx ∈ classPartition T i, M (T idx).1 j

lemma baselineCollisionMatrix_def {X κ : Type*} [DecidableEq κ] {n : ℕ}
    (T : Fin n → X × κ) (M : X → κ → ℝ) :
    baselineCollisionMatrix T M =
      Matrix.of fun i j ↦
        (((classPartition T i).card : ℝ)⁻¹) * ∑ idx ∈ classPartition T i, M (T idx).1 j := by rfl

@[simp, grind =] lemma baselineCollisionMatrix_apply {X κ : Type*} [DecidableEq κ]
    {n : ℕ} (T : Fin n → X × κ) (M : X → κ → ℝ) (i j : κ) :
    baselineCollisionMatrix T M i j =
      (((classPartition T i).card : ℝ)⁻¹) * ∑ idx ∈ classPartition T i, M (T idx).1 j := by rfl

/-- When `M` outputs simplex vectors and every class partition is nonempty,
`baselineCollisionMatrix T M` is row-stochastic. -/
theorem baselineCollisionMatrix_mem_rowStochastic {X κ : Type*} [DecidableEq κ] [Fintype κ] {n : ℕ}
    {T : Fin n → X × κ} {M : X → κ → ℝ} (hM_nn : ∀ x j, 0 ≤ M x j)
    (hM_sum : ∀ x, ∑ j : κ, M x j = 1) (hne : ∀ i : κ, (classPartition T i).Nonempty) :
    baselineCollisionMatrix T M ∈ Matrix.rowStochastic ℝ κ := by
  rw [Matrix.mem_rowStochastic_iff_sum]
  refine ⟨fun i j ↦ mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
    (Finset.sum_nonneg fun idx _ ↦ hM_nn (T idx).1 j), fun i ↦ ?_⟩
  simp_rw [baselineCollisionMatrix_apply, ← Finset.mul_sum]
  rw [Finset.sum_comm]
  simp_rw [hM_sum, Finset.sum_const, nsmul_eq_mul, mul_one]
  have hpos : ((classPartition T i).card : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (hne i).card_pos.ne'
  exact inv_mul_cancel₀ hpos

/-- Stratified oracle/classifier empirical collision matrix over `m` samples per class. -/
noncomputable def baselineCollisionStratified {X κ : Type*} (m : ℕ) (M : X → κ → ℝ)
    (S : κ × Fin m → X) : Matrix κ κ ℝ :=
  Matrix.of fun i j ↦ (m : ℝ)⁻¹ * ∑ r : Fin m, M (S (i, r)) j

lemma baselineCollisionStratified_def {X κ : Type*} (m : ℕ) (M : X → κ → ℝ)
    (S : κ × Fin m → X) :
    baselineCollisionStratified m M S =
      Matrix.of fun i j ↦ (m : ℝ)⁻¹ * ∑ r : Fin m, M (S (i, r)) j := by rfl

@[simp, grind =] lemma baselineCollisionStratified_apply {X κ : Type*} (m : ℕ)
    (M : X → κ → ℝ) (S : κ × Fin m → X) (i j : κ) :
    baselineCollisionStratified m M S i j = (m : ℝ)⁻¹ * ∑ r : Fin m, M (S (i, r)) j := by rfl

/-- Under stratified i.i.d. draws from `classCondMeasure D`, replacing `M` by the oracle posterior
`posteriorProb D` yields an exact unbiased estimator of `collisionMatrix D`. -/
theorem integral_baselineCollisionStratified_eq_collisionMatrix {X κ : Type*} [MeasurableSpace X]
    [MeasurableSpace κ] [Fintype κ] (D : Measure (X × κ)) [IsFiniteMeasure D]
    (hpos : ∀ k : κ, 0 < classPrior D k) {m : ℕ} (hm : 1 ≤ m) (i j : κ) :
    ∫ S, baselineCollisionStratified m (posteriorProb D) S i j
        ∂stratifiedSampleMeasure (classCondMeasure D) m = collisionMatrix D i j := by
  have hprob : ∀ k, IsProbabilityMeasure (classCondMeasure D k) := fun k ↦
    isProbabilityMeasure_classCondMeasure D (hpos k)
  have hint : ∀ r : Fin m, Integrable (fun S : κ × Fin m → X ↦ posteriorProb D (S (i, r)) j)
      (stratifiedSampleMeasure (classCondMeasure D) m) := fun r ↦ by
    have hm_r : Measurable (fun S : κ × Fin m → X ↦ posteriorProb D (S (i, r)) j) :=
      (measurable_posteriorProb D j).comp (measurable_pi_apply (i, r))
    refine Integrable.of_bound hm_r.aestronglyMeasurable 1 (ae_of_all _ fun S ↦ ?_)
    rw [Real.norm_of_nonneg (posteriorProb_nonneg D (S (i, r)) j)]
    exact posteriorProb_le_one D (S (i, r)) j
  have heq : ∀ r : Fin m, ∫ S, posteriorProb D (S (i, r)) j
      ∂stratifiedSampleMeasure (classCondMeasure D) m = collisionMatrix D i j := fun r ↦ by
    have hmap := integral_map (μ := stratifiedSampleMeasure (classCondMeasure D) m)
      (measurable_pi_apply (i, r)).aemeasurable
      (measurable_posteriorProb D j).aestronglyMeasurable
    rw [map_eval_stratifiedSampleMeasure (classCondMeasure D) (i, r),
      ← collisionMatrix_apply] at hmap
    exact hmap.symm
  simp_rw [baselineCollisionStratified_apply]
  rw [integral_const_mul, integral_finsetSum Finset.univ fun r _ ↦ hint r]
  simp_rw [heq, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  field_simp [hm_ne]

end Baseline

/-! ### Section 3.1: Diagonal dominance, non-uniform priors, Gerschgorin, and Gramian uniqueness -/

section GramianRecoverability

/-- **Characterization of strict row diagonal dominance**: when all class priors are positive,
`collisionMatrix D` is strictly row diagonally dominant if and only if every diagonal collision
rate exceeds `1 / 2`. -/
theorem isStrictlyRowDiagDominant_collisionMatrix_iff_half_lt {X κ : Type*} [MeasurableSpace X]
    [MeasurableSpace κ] [Fintype κ] [DecidableEq κ] (D : Measure (X × κ))
    [IsProbabilityMeasure D] (hpos : ∀ k : κ, 0 < classPrior D k) :
    (collisionMatrix D).IsStrictlyRowDiagDominant ↔ ∀ i : κ, 1 / 2 < collisionMatrix D i i := by
  have hstoch := collisionMatrix_mem_rowStochastic D hpos
  rw [Matrix.isStrictlyRowDiagDominant_iff_rowDomMargin_pos]
  refine forall_congr' fun i ↦ ?_
  rw [Matrix.rowDomMargin_eq_two_mul_diag_sub_one_of_mem_rowStochastic hstoch i]
  constructor <;> intro h <;> linarith

/-- **Expectation dominance equivalence** (`\eqref{eqn:dominance_interpretation}`): strict row
diagonal dominance of `collisionMatrix D` holds if and only if for every class `i`, the expected
class-`i` posterior under `D_i` exceeds the expected probability of all other classes combined. -/
theorem isStrictlyRowDiagDominant_collisionMatrix_iff_expectation {X κ : Type*} [MeasurableSpace X]
    [MeasurableSpace κ] [Fintype κ] [DecidableEq κ] (D : Measure (X × κ))
    [IsProbabilityMeasure D] (hpos : ∀ k : κ, 0 < classPrior D k) :
    (collisionMatrix D).IsStrictlyRowDiagDominant ↔
      ∀ i : κ, (∫ x, (1 - posteriorProb D x i) ∂classCondMeasure D i) <
        ∫ x, posteriorProb D x i ∂classCondMeasure D i := by
  have hprob : ∀ k, IsProbabilityMeasure (classCondMeasure D k) := fun k ↦
    isProbabilityMeasure_classCondMeasure D (hpos k)
  rw [isStrictlyRowDiagDominant_collisionMatrix_iff_half_lt D hpos]
  refine forall_congr' fun i ↦ ?_
  rw [integral_sub (integrable_const 1) (integrable_posteriorProb D (classCondMeasure D i) i),
    integral_const, probReal_univ, smul_eq_mul, one_mul, ← collisionMatrix_apply]
  constructor <;> intro h <;> linarith

/-- Every strictly row diagonally dominant collision matrix over positive priors admits a dominance
factor `ε ∈ [0, 1)` bounding `offDiagRowSum i ≤ ε * S i i` for all `i`. -/
theorem exists_dominanceFactor_lt_one_collisionMatrix {X κ : Type*} [MeasurableSpace X]
    [MeasurableSpace κ] [Fintype κ] [DecidableEq κ] [Nonempty κ] (D : Measure (X × κ))
    [IsProbabilityMeasure D] (hpos : ∀ k : κ, 0 < classPrior D k)
    (hstrict : (collisionMatrix D).IsStrictlyRowDiagDominant) :
    ∃ ε : ℝ, 0 ≤ ε ∧ ε < 1 ∧
      ∀ i : κ, (collisionMatrix D).offDiagRowSum i ≤ ε * collisionMatrix D i i :=
  Matrix.exists_dominanceFactor_lt_one_of_mem_rowStochastic
    (collisionMatrix_mem_rowStochastic D hpos) hstrict

/-- Non-uniform 3-class prior vector `(1 / 2, 1 / 4, 1 / 4)`. -/
noncomputable def nonUniformPriorThree : Fin 3 → ℝ := ![1 / 2, 1 / 4, 1 / 4]

lemma nonUniformPriorThree_def : nonUniformPriorThree = ![1 / 2, 1 / 4, 1 / 4] := by rfl

@[simp, grind =] lemma nonUniformPriorThree_apply (k : Fin 3) :
    nonUniformPriorThree k = ![1 / 2, 1 / 4, 1 / 4] k := by rfl

/-- Symmetric peaked 3-class discrete conditional pmfs on `Fin 3`. -/
noncomputable def nonUniformDensFinThree : Fin 3 → Fin 3 → ℝ :=
  Matrix.of fun k x : Fin 3 ↦ if k = x then 7 / 9 else 1 / 9

lemma nonUniformDensFinThree_def :
    nonUniformDensFinThree = Matrix.of fun k x : Fin 3 ↦ if k = x then 7 / 9 else 1 / 9 := by rfl

@[simp, grind =] lemma nonUniformDensFinThree_apply (k x : Fin 3) :
    nonUniformDensFinThree k x = if k = x then 7 / 9 else 1 / 9 := by rfl

/-- Genuine non-uniform-prior joint probability measure on `Fin 3 × Fin 3`. -/
noncomputable def nonUniformMeasureThree : Measure (Fin 3 × Fin 3) :=
  mixtureJointMeasure Measure.count nonUniformPriorThree nonUniformDensFinThree

lemma nonUniformMeasureThree_def :
    nonUniformMeasureThree =
      mixtureJointMeasure Measure.count nonUniformPriorThree nonUniformDensFinThree := by rfl

/-- Explicit rational orthogonal rotation fixing the all-ones vector `(1, 1, 1)` on `Fin 3`. -/
noncomputable def nonUniformRotationFinThree : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j : Fin 3 ↦ match i, j with
    | 0, 0 => 99 / 103 | 0, 1 => 22 / 103 | 0, 2 => -18 / 103
    | 1, 0 => -18 / 103 | 1, 1 => 99 / 103 | 1, 2 => 22 / 103
    | 2, 0 => 22 / 103 | 2, 1 => -18 / 103 | 2, 2 => 99 / 103

lemma nonUniformRotationFinThree_def :
    nonUniformRotationFinThree =
      Matrix.of fun i j : Fin 3 ↦ match i, j with
        | 0, 0 => 99 / 103 | 0, 1 => 22 / 103 | 0, 2 => -18 / 103
        | 1, 0 => -18 / 103 | 1, 1 => 99 / 103 | 1, 2 => 22 / 103
        | 2, 0 => 22 / 103 | 2, 1 => -18 / 103 | 2, 2 => 99 / 103 := by rfl

@[simp, grind =] lemma nonUniformRotationFinThree_apply (i j : Fin 3) :
    nonUniformRotationFinThree i j =
      (match i, j with
        | 0, 0 => 99 / 103 | 0, 1 => 22 / 103 | 0, 2 => -18 / 103
        | 1, 0 => -18 / 103 | 1, 1 => 99 / 103 | 1, 2 => 22 / 103
        | 2, 0 => 22 / 103 | 2, 1 => -18 / 103 | 2, 2 => 99 / 103) := by rfl

/-- **Non-uniform prior Gramian non-uniqueness**: when priors are non-uniform, `collisionMatrix D`
need not be symmetric, and there can exist a distinct row-stochastic, entrywise positive, strictly
row diagonally dominant matrix `L ≠ S` sharing the exact same row Gramian
`L * Lᵀ = collisionGramian D`. Witnessed by `nonUniformMeasureThree` and
`L = S * nonUniformRotationFinThree`. -/
theorem nonUniform_gramian_nonunique :
    let S := collisionMatrix nonUniformMeasureThree
    let L := S * nonUniformRotationFinThree
    IsProbabilityMeasure nonUniformMeasureThree ∧
      ¬ S.IsSymm ∧ S ∈ Matrix.rowStochastic ℝ (Fin 3) ∧ S.IsStrictlyRowDiagDominant ∧
      L ∈ Matrix.rowStochastic ℝ (Fin 3) ∧ (∀ i j, 0 < L i j) ∧
      L.IsStrictlyRowDiagDominant ∧
      L * Lᵀ = collisionGramian nonUniformMeasureThree ∧ L ≠ S := by
  dsimp only
  set S := collisionMatrix nonUniformMeasureThree
  set L := S * nonUniformRotationFinThree
  have hπ_pos : ∀ k : Fin 3, 0 < nonUniformPriorThree k := fun k ↦ by fin_cases k <;> norm_num
  have hπ_nn : ∀ k : Fin 3, 0 ≤ nonUniformPriorThree k := fun k ↦ (hπ_pos k).le
  have hπ_sum : ∑ k : Fin 3, nonUniformPriorThree k = 1 := by
    simp [Fin.sum_univ_three]; norm_num
  have hf_meas : ∀ k : Fin 3, Measurable (nonUniformDensFinThree k) := fun _ ↦ .of_discrete
  have hf_nn : ∀ (k x : Fin 3), 0 ≤ nonUniformDensFinThree k x := fun k x ↦ by
    fin_cases k <;> fin_cases x <;> simp <;> norm_num
  have hf_int : ∀ k : Fin 3, ∫ x, nonUniformDensFinThree k x ∂Measure.count = 1 := fun k ↦ by
    rw [integral_count]
    fin_cases k <;> simp [Fin.sum_univ_three] <;> norm_num
  have hprob : IsProbabilityMeasure nonUniformMeasureThree :=
    isProbabilityMeasure_mixtureJointMeasure hπ_nn hπ_sum hf_nn hf_int
  have hprior : ∀ k : Fin 3, classPrior nonUniformMeasureThree k = nonUniformPriorThree k :=
    fun k ↦ classPrior_mixtureJointMeasure (hπ_nn k) (hf_nn k) (hf_int k)
  have hS_val : S = Matrix.of fun i j : Fin 3 ↦ match i, j with
      | 0, 0 => 29 / 40 | 0, 1 => 11 / 80 | 0, 2 => 11 / 80
      | 1, 0 => 11 / 40 | 1, 1 => 9 / 16 | 1, 2 => 13 / 80
      | 2, 0 => 11 / 40 | 2, 1 => 13 / 80 | 2, 2 => 9 / 16 := by
    ext i j
    change collisionMatrix nonUniformMeasureThree i j = _
    rw [nonUniformMeasureThree_def,
      collisionMatrix_mixtureJointMeasure hπ_pos hπ_sum hf_meas hf_nn hf_int i j,
      integral_count]
    fin_cases i <;> fin_cases j <;> simp [Fin.sum_univ_three] <;> norm_num
  have hS_nsymm : ¬ S.IsSymm := by
    intro hs
    have h01 : S 0 1 = S 1 0 := (congrFun (congrFun hs.eq 0) 1).symm
    rw [hS_val] at h01
    norm_num at h01
  have hS_row : S ∈ Matrix.rowStochastic ℝ (Fin 3) :=
    collisionMatrix_mem_rowStochastic nonUniformMeasureThree fun k ↦ by
      rw [hprior k]; exact hπ_pos k
  have hS_dom : S.IsStrictlyRowDiagDominant := by
    rw [isStrictlyRowDiagDominant_collisionMatrix_iff_half_lt nonUniformMeasureThree fun k ↦ by
      rw [hprior k]; exact hπ_pos k]
    intro i
    change 1 / 2 < S i i
    fin_cases i <;> rw [hS_val] <;> norm_num
  have hQ_orth : nonUniformRotationFinThree * nonUniformRotationFinThreeᵀ = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_three] <;> norm_num
  have hQ_sum : ∀ i : Fin 3, ∑ j : Fin 3, nonUniformRotationFinThree i j = 1 := fun i ↦ by
    fin_cases i <;> simp [Fin.sum_univ_three] <;> norm_num
  have hL_val : ∀ i j : Fin 3, L i j =
      ∑ k : Fin 3, S i k * nonUniformRotationFinThree k j := fun i j ↦ rfl
  have hL_pos : ∀ i j : Fin 3, 0 < L i j := fun i j ↦ by
    rw [hL_val, hS_val]
    fin_cases i <;> fin_cases j <;> simp [Fin.sum_univ_three] <;> norm_num
  have hL_row : L ∈ Matrix.rowStochastic ℝ (Fin 3) := by
    rw [Matrix.mem_rowStochastic_iff_sum]
    refine ⟨fun i j ↦ (hL_pos i j).le, fun i ↦ ?_⟩
    simp_rw [hL_val]
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum, hQ_sum, mul_one]
    exact Matrix.sum_row_of_mem_rowStochastic hS_row i
  have hL_dom : L.IsStrictlyRowDiagDominant := fun i ↦ by
    have hdiag : (1 : ℝ) / 2 < L i i := by
      rw [hL_val, hS_val]
      fin_cases i <;> simp [Fin.sum_univ_three] <;> norm_num
    have hoff : L.offDiagRowSum i = 1 - L i i := by
      have h1 := Matrix.diag_add_offDiagRowSum_eq_one_of_mem_rowStochastic hL_row i
      linarith
    rw [Real.norm_of_nonneg (hL_pos i i).le, hoff]
    linarith
  have hL_gram : L * Lᵀ = collisionGramian nonUniformMeasureThree := by
    rw [collisionGramian_def]
    calc
      (S * nonUniformRotationFinThree) * (S * nonUniformRotationFinThree)ᵀ
          = S * (nonUniformRotationFinThree * nonUniformRotationFinThreeᵀ) * Sᵀ := by
            rw [Matrix.transpose_mul, ← Matrix.mul_assoc, ← Matrix.mul_assoc]
      _ = S * Sᵀ := by rw [hQ_orth, Matrix.mul_one]
  have hL_ne : L ≠ S := by
    intro hEq
    have h02 := congrFun (congrFun hEq 0) 2
    rw [hL_val, hS_val] at h02
    simp [Fin.sum_univ_three] at h02
    norm_num at h02
  exact ⟨hprob, hS_nsymm, hS_row, hS_dom, hL_row, hL_pos, hL_dom, hL_gram, hL_ne⟩

/-- **Gerschgorin Circle Theorem**: every complex eigenvalue of `A : Matrix κ κ ℂ` belongs to
at least one closed Gerschgorin row disk `Metric.closedBall (A i i) (A.offDiagRowSum i)`. -/
theorem gerschgorin_circle_theorem {κ : Type*} [Fintype κ] [DecidableEq κ] (A : Matrix κ κ ℂ)
    {μ : ℂ} (hμ : Module.End.HasEigenvalue (Matrix.toLin' A) μ) :
    ∃ i : κ, μ ∈ Metric.closedBall (A i i) (A.offDiagRowSum i) := by
  obtain ⟨i, hi⟩ := Matrix.exists_mem_gershgorinRowDisk_of_hasEigenvalue hμ
  rw [Matrix.gershgorinRowDisk_eq_closedBall] at hi
  exact ⟨i, hi⟩

/-- Real symmetric matrices with nonnegative diagonal entries and strict row diagonal dominance are
positive definite (`IsHermitian.posDef_of_isStrictlyRowDiagDominant`). -/
theorem posDef_of_isStrictlyRowDiagDominant_of_isSymm {κ : Type*} [Fintype κ] [DecidableEq κ]
    {S : Matrix κ κ ℝ} (hS_symm : S.IsSymm) (hS_diag : ∀ i, 0 ≤ S i i)
    (hS_dom : S.IsStrictlyRowDiagDominant) : S.PosDef := by
  have hS_herm : S.IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
    exact hS_symm
  exact hS_herm.posDef_of_isStrictlyRowDiagDominant (fun i ↦ by simpa using hS_diag i) hS_dom

/-- Uniqueness of symmetric positive semidefinite square roots (`\eqref{eqn:equal_roots}`). -/
theorem unique_posSemidef_sqrt_of_sq_eq {κ : Type*} [Fintype κ]
    {P Q : Matrix κ κ ℝ} (hP : P.PosSemidef) (hQ : Q.PosSemidef) (hsq : P * P = Q * Q) :
    P = Q := by
  classical
  have hPsymm : Pᵀ = P := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hP.isHermitian.eq
  have hQsymm : Qᵀ = Q := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hQ.isHermitian.eq
  exact hP.eq_of_mul_transpose_self_eq hQ (by rw [hPsymm, hQsymm, hsq])

/-- **Orthogonal row-Gramian equivalence**: two square real matrices
`A, B : Matrix κ κ ℝ` have equal row Gramians `A * Aᵀ = B * Bᵀ` if and only if there exists an
orthogonal matrix `Q : Matrix.orthogonalGroup κ ℝ` such that `A = B * (Q : Matrix κ κ ℝ)`. -/
theorem orthogonal_mul_eq_iff_gram_eq {κ : Type*} [Fintype κ] [DecidableEq κ]
    (A B : Matrix κ κ ℝ) :
    A * Aᵀ = B * Bᵀ ↔ ∃ Q : Matrix.orthogonalGroup κ ℝ, A = B * (Q : Matrix κ κ ℝ) := by
  rw [eq_comm (a := A * Aᵀ), Matrix.mul_transpose_self_eq_iff_exists_mul_orthogonal]

/-- **Uniqueness of nonnegative symmetric row-Gramian roots**: if
`S : Matrix κ κ ℝ` is strictly row diagonally dominant, entrywise nonnegative, and symmetric, then
any (weakly) row diagonally dominant, entrywise nonnegative, symmetric matrix `L` satisfying
`L * Lᵀ = S * Sᵀ` equals `S`. -/
theorem unique_diagDom_nonneg_symm_of_mul_transpose_eq {κ : Type*} [Fintype κ] [DecidableEq κ]
    {S L : Matrix κ κ ℝ} (hS_dom : S.IsStrictlyRowDiagDominant) (hS_nn : ∀ i j, 0 ≤ S i j)
    (hS_symm : S.IsSymm) (hL_dom : L.IsRowDiagDominant) (hL_nn : ∀ i j, 0 ≤ L i j)
    (hL_symm : L.IsSymm) (hgram : L * Lᵀ = S * Sᵀ) : L = S :=
  (Matrix.eq_of_isStrictlyRowDiagDominant_of_nonneg_of_mul_transpose_eq
    hS_symm hL_symm hS_nn hL_nn hS_dom hL_dom hgram.symm).symm

/-- Unique-existence formulation of symmetric nonnegative row-Gramian recovery under strict row
diagonal dominance. -/
theorem existsUnique_diagDom_nonneg_symm_of_gram {κ : Type*} [Fintype κ] [DecidableEq κ]
    {S : Matrix κ κ ℝ} (hS_dom : S.IsStrictlyRowDiagDominant) (hS_nn : ∀ i j, 0 ≤ S i j)
    (hS_symm : S.IsSymm) :
    ∃! L : Matrix κ κ ℝ,
      L.IsRowDiagDominant ∧ (∀ i j, 0 ≤ L i j) ∧ L.IsSymm ∧ L * Lᵀ = S * Sᵀ :=
  ⟨S, ⟨hS_dom.isRowDiagDominant, hS_nn, hS_symm, rfl⟩,
    fun _ ⟨hL_dom, hL_nn, hL_symm, hgram⟩ ↦
      unique_diagDom_nonneg_symm_of_mul_transpose_eq
        hS_dom hS_nn hS_symm hL_dom hL_nn hL_symm hgram⟩

/-- **Collision matrix Gramian recovery corollary**: under uniform class priors and strict row
diagonal dominance of `collisionMatrix D`, `collisionMatrix D` is uniquely recovered from
`collisionGramian D` among all weakly row diagonally dominant, entrywise nonnegative, symmetric
matrices. -/
theorem collisionMatrix_eq_of_isRowDiagDominant_of_uniform {X κ : Type*} [MeasurableSpace X]
    [MeasurableSpace κ] [MeasurableSingletonClass κ] [Fintype κ] [DecidableEq κ]
    (D : Measure (X × κ)) [IsProbabilityMeasure D]
    (hunif : ∀ k : κ, classPrior D k = (Fintype.card κ : ℝ)⁻¹)
    (hS_dom : (collisionMatrix D).IsStrictlyRowDiagDominant)
    {L : Matrix κ κ ℝ} (hL_dom : L.IsRowDiagDominant) (hL_nn : ∀ i j, 0 ≤ L i j)
    (hL_symm : L.IsSymm) (hgram : L * Lᵀ = collisionGramian D) :
    L = collisionMatrix D :=
  unique_diagDom_nonneg_symm_of_mul_transpose_eq
    hS_dom (collisionMatrix_nonneg D) (collisionMatrix_isSymm_of_uniform D hunif)
    hL_dom hL_nn hL_symm (by simpa only [collisionGramian_def] using hgram)

end GramianRecoverability

end Papers.arxiv_2411_12127
