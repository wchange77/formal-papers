module

/- Source paper attribution (adapted work):
   Adapted from: James Flagg and Esteban A. Hernandez-Vargas, "A Control-Theoretic
   Approach for Resource-Aware Consensus in Multi-Agent AI", arXiv:2608.25099 (v1),
   https://arxiv.org/abs/2608.25099. Copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without
   warranties (Section 5). Modifications: AI-generated Lean 4 formalization adapted
   from the preprint; no endorsement by the original authors is implied.
-/

public import Papers.arxiv_2608_25099.ConsensusFramework

/-!
# Benchmark Communication Topologies, Adaptive Consensus Algorithm, and Initial Belief State

This module formalizes the benchmark communication weight matrices, the executable norm-threshold
adaptive consensus procedure, and the five-agent six-feature initial belief matrix from the
Numerical Results section of James Flagg and Esteban A. Hernandez-Vargas, *A Control-Theoretic
Approach for Resource-Aware Consensus in Multi-Agent AI* (`arXiv:2608.25099v1`).

## Main declarations

All declarations live in `namespace Papers.arxiv_2608_25099`:

* **Uniform-mixing doubly stochastic family**:
  * `avgMatrix_mem_doublyStochastic`, `toEuclideanLin_avgMatrix_of_mem_disagreementSubspace`.
  * `uniformMixMatrix`, `isSymm_uniformMixMatrix`, `uniformMixMatrix_mem_doublyStochastic`,
    `uniformMixMatrix_mem_doublyStochastic_of_mem_Icc`,
    `uniformMixMatrix_mem_doublyStochastic_of_le_one`,
    `toEuclideanLin_uniformMixMatrix_of_mem_disagreementSubspace`,
    `consensusContractionRate_uniformMixMatrix`, `disagreementLevel_uniformMixMatrix_mul`.
* **Benchmark `K₅` and `C₅` communication topologies**:
  * `completeWeightMatrix5`, `completeWeightMatrix5_diag`, `completeWeightMatrix5_offDiag`,
    `commEdges_completeWeightMatrix5`, `completeWeightMatrix5_eq_uniformMixMatrix`,
    `isSymm_completeWeightMatrix5`, `completeWeightMatrix5_mem_doublyStochastic`,
    `consensusContractionRate_completeWeightMatrix5`,
    `isConsensusContracting_completeWeightMatrix5`, `disagreementLevel_completeWeightMatrix5_mul`.
  * `ringWeightMatrix5`, `ringWeightMatrix5_diag`, `ringWeightMatrix5_adj_succ`,
    `ringWeightMatrix5_adj_pred`, `mem_commEdges_ringWeightMatrix5_iff`,
    `isSymm_ringWeightMatrix5`, `ringWeightMatrix5_mem_doublyStochastic`,
    `consensusContractionRate_ringWeightMatrix5`,
    `consensusContractionRate_ringWeightMatrix5_bounds`,
    `isConsensusContracting_ringWeightMatrix5`,
    `consensusContractionRate_completeWeightMatrix5_lt_ringWeightMatrix5`.
* **Executable norm-threshold adaptive consensus algorithm**:
  * `AdaptiveConsensusResult`, `AdaptiveConsensusResult.addRounds`, `runAdaptiveConsensusAux`,
    `runAdaptiveConsensus`.
  * `runAdaptiveConsensusAux_eq_of_lt_mul`, `runAdaptiveConsensus_eq_aux_of_div_lt`,
    `runAdaptiveConsensus_of_le`, `runAdaptiveConsensus_of_budgetFail`,
    `runAdaptiveConsensus_of_step`, `runAdaptiveConsensus_eq_consensus_of_first_hit`,
    `runAdaptiveConsensus_eq_budgetFail_of_first_exhaust`,
    `normThresholdState_mem_epsConsensusSafeSet_of_first_hit`,
    `runAdaptiveConsensus_of_mem_epsConsensusSafeSet`.
* **Benchmark five-agent initial belief matrix**:
  * `table3InitialBelief`, `table3InitialBelief_entries_mem_Icc`,
    `disagreementLevel_sq_table3InitialBelief`, `disagreementLevel_table3InitialBelief_bounds`.

## Source correspondence

Corresponds to `arXiv:2608.25099v1` (`main.tex`, Section V):
* Table III (complete `K₅` and ring `C₅` weight matrices and spectral rates
  `λ₁ = 0.25`, `λ₂ ≈ 0.724`): `uniformMixMatrix`, `consensusContractionRate_uniformMixMatrix`,
  `completeWeightMatrix5`, `consensusContractionRate_completeWeightMatrix5`,
  `disagreementLevel_completeWeightMatrix5_mul`, `ringWeightMatrix5`,
  `consensusContractionRate_ringWeightMatrix5`, `consensusContractionRate_ringWeightMatrix5_bounds`.
* Algorithm 1 (Norm-Threshold Adaptive Consensus):
  `AdaptiveConsensusResult`, `runAdaptiveConsensusAux`, `runAdaptiveConsensus`,
  `runAdaptiveConsensus_of_le`, `runAdaptiveConsensus_of_budgetFail`,
  `runAdaptiveConsensus_of_step`, `runAdaptiveConsensus_eq_consensus_of_first_hit`,
  `runAdaptiveConsensus_eq_budgetFail_of_first_exhaust`,
  `runAdaptiveConsensus_of_mem_epsConsensusSafeSet`.
* Table IV (initial `5 × 6` belief matrix `X₀ ∈ [0, 1]^{5 × 6}`,
  formalized as `table3InitialBelief`): `table3InitialBelief`,
  `table3InitialBelief_entries_mem_Icc`, `disagreementLevel_sq_table3InitialBelief`,
  `disagreementLevel_table3InitialBelief_bounds`.
-/

@[expose] public section

namespace Papers.arxiv_2608_25099

open Matrix
open scoped BigOperators

/-! ### 1. Uniform-Mixing Doubly Stochastic Family -/

section UniformMixMatrix

/-- The uniform averaging matrix `avgMatrix n` is doubly stochastic on any finite index type `n`. -/
theorem avgMatrix_mem_doublyStochastic (n : Type*) [Fintype n] [DecidableEq n] :
    avgMatrix n ∈ doublyStochastic ℝ n := by
  rw [mem_doublyStochastic_iff_sum]
  refine ⟨fun _ _ ↦ by rw [avgMatrix_apply]; positivity, fun i ↦ ?_, fun j ↦ ?_⟩
  · have hne : (Fintype.card n : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Fintype.card_pos_iff.mpr ⟨i⟩).ne'
    simp [avgMatrix_apply, mul_inv_cancel₀ hne]
  · have hne : (Fintype.card n : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Fintype.card_pos_iff.mpr ⟨j⟩).ne'
    simp [avgMatrix_apply, mul_inv_cancel₀ hne]

/-- `avgMatrix n` annihilates every vector in `disagreementSubspace n`. -/
theorem toEuclideanLin_avgMatrix_of_mem_disagreementSubspace {n : Type*} [Fintype n]
    [DecidableEq n] {v : EuclideanSpace ℝ n} (hv : v ∈ disagreementSubspace n) :
    Matrix.toEuclideanLin (avgMatrix n) v = 0 := by
  have hsum : ∑ j : n, v j = 0 := mem_disagreementSubspace.mp hv
  ext i
  simp [Matrix.toLpLin_apply, mulVec, dotProduct, ← Finset.mul_sum, hsum]

/-- Affine combination `(1 - α) • 1 + α • avgMatrix n` interpolating between the identity matrix
and the uniform averaging matrix `avgMatrix n` at mixing weight `α`. -/
noncomputable def uniformMixMatrix (n : Type*) [Fintype n] [DecidableEq n] (α : ℝ) :
    Matrix n n ℝ :=
  (1 - α) • (1 : Matrix n n ℝ) + α • avgMatrix n

theorem uniformMixMatrix_def (n : Type*) [Fintype n] [DecidableEq n] (α : ℝ) :
    uniformMixMatrix n α = (1 - α) • (1 : Matrix n n ℝ) + α • avgMatrix n := rfl

@[simp, grind =]
theorem uniformMixMatrix_apply {n : Type*} [Fintype n] [DecidableEq n] (α : ℝ) (i j : n) :
    uniformMixMatrix n α i j = (if i = j then 1 - α else 0) + α * (Fintype.card n : ℝ)⁻¹ := by
  simp [uniformMixMatrix_def, Matrix.one_apply]

/-- Diagonal entry formula `1 - α + α / |n|` for `uniformMixMatrix n α`. -/
theorem uniformMixMatrix_diag {n : Type*} [Fintype n] [DecidableEq n] (α : ℝ) (i : n) :
    uniformMixMatrix n α i i = 1 - α + α * (Fintype.card n : ℝ)⁻¹ := by
  simp

/-- Off-diagonal entry formula `α / |n|` for `uniformMixMatrix n α` when `i ≠ j`. -/
theorem uniformMixMatrix_offDiag {n : Type*} [Fintype n] [DecidableEq n] (α : ℝ) {i j : n}
    (h : i ≠ j) : uniformMixMatrix n α i j = α * (Fintype.card n : ℝ)⁻¹ := by
  simp [h]

@[simp]
theorem transpose_uniformMixMatrix {n : Type*} [Fintype n] [DecidableEq n] (α : ℝ) :
    (uniformMixMatrix n α)ᵀ = uniformMixMatrix n α := by
  ext i j
  simp [eq_comm]

/-- Every uniform-mixing matrix `uniformMixMatrix n α` is symmetric. -/
theorem isSymm_uniformMixMatrix {n : Type*} [Fintype n] [DecidableEq n] (α : ℝ) :
    (uniformMixMatrix n α).IsSymm :=
  transpose_uniformMixMatrix α

/-- On any finite index type `n` with `1 < card n`, `uniformMixMatrix n α` is doubly stochastic
whenever `0 ≤ α` and `α ≤ card n / (card n - 1)`. -/
theorem uniformMixMatrix_mem_doublyStochastic {n : Type*} [Fintype n] [DecidableEq n]
    (hn : 1 < Fintype.card n) {α : ℝ} (hα₀ : 0 ≤ α)
    (hα₁ : α ≤ (Fintype.card n : ℝ) / ((Fintype.card n : ℝ) - 1)) :
    uniformMixMatrix n α ∈ doublyStochastic ℝ n := by
  set N : ℝ := (Fintype.card n : ℝ)
  have hN1 : (1 : ℝ) < N := Nat.one_lt_cast.mpr hn
  have hN_pos : 0 < N := zero_lt_one.trans hN1
  have hN_sub_pos : 0 < N - 1 := sub_pos.mpr hN1
  rw [mem_doublyStochastic_iff_sum]
  refine ⟨fun i j ↦ ?_, fun i ↦ ?_, fun j ↦ ?_⟩
  · by_cases hij : i = j
    · subst hij
      rw [uniformMixMatrix_diag]
      have hmul : α * (N - 1) ≤ N := (le_div_iff₀ hN_sub_pos).mp hα₁
      have hdiv : α * (N - 1) * N⁻¹ ≤ 1 := by
        rw [← div_eq_mul_inv]
        exact (div_le_one hN_pos).mpr hmul
      have hid : 1 - α + α * N⁻¹ = 1 - α * (N - 1) * N⁻¹ := by
        field_simp [hN_pos.ne']
        ring
      linarith
    · rw [uniformMixMatrix_offDiag α hij]
      exact mul_nonneg hα₀ (inv_nonneg.mpr hN_pos.le)
  · simp only [uniformMixMatrix_apply, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ,
      ↓reduceIte, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hcancel : N * (α * N⁻¹) = α := by field_simp [hN_pos.ne']
    linarith
  · simp only [uniformMixMatrix_apply, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ,
      ↓reduceIte, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hcancel : N * (α * N⁻¹) = α := by field_simp [hN_pos.ne']
    linarith

/-- For `α ∈ [0, 1]`, `uniformMixMatrix n α` is doubly stochastic on any finite index type `n`
(as a convex combination of `1` and `avgMatrix n`). -/
theorem uniformMixMatrix_mem_doublyStochastic_of_mem_Icc {n : Type*} [Fintype n] [DecidableEq n]
    {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) :
    uniformMixMatrix n α ∈ doublyStochastic ℝ n := by
  rw [uniformMixMatrix_def]
  exact convex_doublyStochastic (Submonoid.one_mem _) (avgMatrix_mem_doublyStochastic n)
    (sub_nonneg.mpr hα.2) hα.1 (sub_add_cancel 1 α)

/-- When `0 ≤ α` and `α ≤ 1`, `uniformMixMatrix n α` is doubly stochastic on any finite index type
`n`. -/
theorem uniformMixMatrix_mem_doublyStochastic_of_le_one {n : Type*} [Fintype n] [DecidableEq n]
    {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1) :
    uniformMixMatrix n α ∈ doublyStochastic ℝ n :=
  uniformMixMatrix_mem_doublyStochastic_of_mem_Icc ⟨hα₀, hα₁⟩

/-- On `disagreementSubspace n`, `uniformMixMatrix n α` acts as scalar multiplication by `1 - α`. -/
theorem toEuclideanLin_uniformMixMatrix_of_mem_disagreementSubspace {n : Type*} [Fintype n]
    [DecidableEq n] (α : ℝ) {v : EuclideanSpace ℝ n} (hv : v ∈ disagreementSubspace n) :
    Matrix.toEuclideanLin (uniformMixMatrix n α) v = (1 - α) • v := by
  rw [uniformMixMatrix_def, map_add, map_smul, map_smul, LinearMap.add_apply,
    LinearMap.smul_apply, LinearMap.smul_apply,
    toEuclideanLin_avgMatrix_of_mem_disagreementSubspace hv, smul_zero, add_zero]
  ext i
  simp

/-- When `1 < card n`, the consensus-contraction rate of `uniformMixMatrix n α` equals `|1 - α|`. -/
theorem consensusContractionRate_uniformMixMatrix {n : Type*} [Fintype n] [DecidableEq n]
    (hn : 1 < Fintype.card n) (α : ℝ) :
    consensusContractionRate (uniformMixMatrix n α) = |1 - α| := by
  refine consensusContractionRate_eq_of_bound_and_eigenvector (uniformMixMatrix n α)
    (abs_nonneg _) (fun v hv ↦ ?_) ?_
  · rw [toEuclideanLin_uniformMixMatrix_of_mem_disagreementSubspace α hv, norm_smul,
      Real.norm_eq_abs]
  · obtain ⟨i₁, i₂, hne⟩ := Fintype.exists_pair_of_one_lt_card hn
    let v₀ : EuclideanSpace ℝ n := EuclideanSpace.single i₁ 1 - EuclideanSpace.single i₂ 1
    have hv₀_mem : v₀ ∈ disagreementSubspace n := by
      rw [mem_disagreementSubspace]
      simp [v₀]
    have hv₀_ne : v₀ ≠ 0 := fun h0 ↦ by
      have hi₁ := congrFun (congrArg WithLp.ofLp h0) i₁
      simp [v₀, hne] at hi₁
    refine ⟨v₀, hv₀_mem, hv₀_ne, ?_⟩
    rw [toEuclideanLin_uniformMixMatrix_of_mem_disagreementSubspace α hv₀_mem]
    rcases le_total 0 (1 - α) with hge | hle
    · left; rw [abs_of_nonneg hge]
    · right; rw [abs_of_nonpos hle, neg_neg]

private lemma consensusProjMatrix_mul_uniformMixMatrix {n : Type*} [Fintype n] [DecidableEq n]
    (α : ℝ) :
    consensusProjMatrix n * uniformMixMatrix n α = (1 - α) • consensusProjMatrix n := by
  have havg : consensusProjMatrix n * avgMatrix n = 0 := by
    rw [consensusProjMatrix_eq_one_sub_avgMatrix, sub_mul, one_mul,
      avgMatrix_mul_of_mem_doublyStochastic (avgMatrix_mem_doublyStochastic n), sub_self]
  rw [uniformMixMatrix_def, mul_add, Matrix.mul_smul, mul_one, Matrix.mul_smul, havg, smul_zero,
    add_zero]

/-- Exact one-step disagreement scaling `D(uniformMixMatrix n α * X) = |1 - α| * D(X)` for any
collective belief matrix `X`. -/
theorem disagreementLevel_uniformMixMatrix_mul {n d : Type*} [Fintype n] [DecidableEq n]
    [Fintype d] (α : ℝ) (X : Matrix n d ℝ) :
    disagreementLevel (uniformMixMatrix n α * X) = |1 - α| * disagreementLevel X := by
  open scoped Matrix.Norms.Frobenius in
  have hproj : consensusProjMatrix n * (uniformMixMatrix n α * X) =
      consensusProjMatrix n * ((1 - α) • X) := by
    rw [← Matrix.mul_assoc, consensusProjMatrix_mul_uniformMixMatrix, Matrix.smul_mul,
      Matrix.mul_smul]
  rw [disagreementLevel_def (uniformMixMatrix n α * X), hproj, ← disagreementLevel_def,
    disagreementLevel_smul]

end UniformMixMatrix

/-! ### 2. Benchmark `K₅` and `C₅` Communication Topologies (Table III) -/

section CompleteTopology5

/-- Five-agent complete-graph (`K₅`) symmetric circulant communication weight matrix with
self-weight `2 / 5` (`0.4`) and off-diagonal peer weights `3 / 20` (`0.15`). -/
noncomputable def completeWeightMatrix5 : Matrix (Fin 5) (Fin 5) ℝ :=
  Matrix.rowCirculant ![2 / 5, 3 / 20, 3 / 20, 3 / 20, 3 / 20]

theorem completeWeightMatrix5_def :
    completeWeightMatrix5 = Matrix.rowCirculant ![2 / 5, 3 / 20, 3 / 20, 3 / 20, 3 / 20] := rfl

/-- Diagonal self-weight `completeWeightMatrix5 i i = 2 / 5` (`0.4`). -/
@[simp]
theorem completeWeightMatrix5_diag (i : Fin 5) : completeWeightMatrix5 i i = 2 / 5 := by
  rw [completeWeightMatrix5_def, rowCirculant_apply, sub_self]
  rfl

/-- Off-diagonal peer weight `completeWeightMatrix5 i j = 3 / 20` (`0.15`) for `i ≠ j`. -/
theorem completeWeightMatrix5_offDiag {i j : Fin 5} (h : i ≠ j) :
    completeWeightMatrix5 i j = 3 / 20 := by
  fin_cases i <;> fin_cases j <;> simp_all [completeWeightMatrix5_def, rowCirculant_apply]

/-- Every ordered pair of agents in `Fin 5 × Fin 5` carries a strictly positive weight in
`completeWeightMatrix5`. -/
@[simp]
theorem commEdges_completeWeightMatrix5 : commEdges completeWeightMatrix5 = Set.univ := by
  ext ⟨i, j⟩
  rw [mem_commEdges]
  by_cases hij : i = j
  · subst hij; rw [completeWeightMatrix5_diag]; norm_num
  · rw [completeWeightMatrix5_offDiag hij]; norm_num

/-- `completeWeightMatrix5` coincides with `uniformMixMatrix (Fin 5) (3 / 4)`. -/
theorem completeWeightMatrix5_eq_uniformMixMatrix :
    completeWeightMatrix5 = uniformMixMatrix (Fin 5) (3 / 4) := by
  ext i j
  by_cases hij : i = j
  · subst hij
    rw [completeWeightMatrix5_diag, uniformMixMatrix_diag]
    norm_num
  · rw [completeWeightMatrix5_offDiag hij, uniformMixMatrix_offDiag _ hij]
    norm_num

@[simp]
theorem transpose_completeWeightMatrix5 : completeWeightMatrix5ᵀ = completeWeightMatrix5 := by
  rw [completeWeightMatrix5_eq_uniformMixMatrix]
  exact transpose_uniformMixMatrix (3 / 4)

/-- `completeWeightMatrix5` is symmetric. -/
theorem isSymm_completeWeightMatrix5 : completeWeightMatrix5.IsSymm :=
  transpose_completeWeightMatrix5

/-- `completeWeightMatrix5` is doubly stochastic. -/
theorem completeWeightMatrix5_mem_doublyStochastic :
    completeWeightMatrix5 ∈ doublyStochastic ℝ (Fin 5) := by
  rw [completeWeightMatrix5_eq_uniformMixMatrix]
  exact uniformMixMatrix_mem_doublyStochastic (by decide) (by norm_num) (by norm_num)

/-- Exact consensus-contraction rate `λ₁ = 1 / 4` (`0.25`) of `completeWeightMatrix5`. -/
@[simp]
theorem consensusContractionRate_completeWeightMatrix5 :
    consensusContractionRate completeWeightMatrix5 = 1 / 4 := by
  rw [completeWeightMatrix5_eq_uniformMixMatrix,
    consensusContractionRate_uniformMixMatrix (by decide)]
  norm_num

/-- `completeWeightMatrix5` is consensus contracting (`λ₁ = 1 / 4 < 1`). -/
theorem isConsensusContracting_completeWeightMatrix5 :
    IsConsensusContracting completeWeightMatrix5 := by
  rw [isConsensusContracting_iff, consensusContractionRate_completeWeightMatrix5]
  norm_num

/-- Exact one-step disagreement scaling `D(completeWeightMatrix5 * X) = (1 / 4) * D(X)` for any
five-agent belief matrix `X`. -/
theorem disagreementLevel_completeWeightMatrix5_mul {d : Type*} [Fintype d]
    (X : Matrix (Fin 5) d ℝ) :
    disagreementLevel (completeWeightMatrix5 * X) = (1 / 4) * disagreementLevel X := by
  rw [completeWeightMatrix5_eq_uniformMixMatrix, disagreementLevel_uniformMixMatrix_mul]
  norm_num

end CompleteTopology5

section RingTopology5

/-- Five-agent ring-graph (`C₅`) symmetric circulant communication weight matrix with self-weight
`3 / 5` (`0.6`), nearest-neighbor weights `1 / 5` (`0.2`), and non-neighbor weights `0`. -/
noncomputable def ringWeightMatrix5 : Matrix (Fin 5) (Fin 5) ℝ :=
  Matrix.rowCirculant ![3 / 5, 1 / 5, 0, 0, 1 / 5]

theorem ringWeightMatrix5_def :
    ringWeightMatrix5 = Matrix.rowCirculant ![3 / 5, 1 / 5, 0, 0, 1 / 5] := rfl

/-- Diagonal self-weight `ringWeightMatrix5 i i = 3 / 5` (`0.6`). -/
@[simp]
theorem ringWeightMatrix5_diag (i : Fin 5) : ringWeightMatrix5 i i = 3 / 5 := by
  rw [ringWeightMatrix5_def, rowCirculant_apply, sub_self]
  rfl

/-- Forward neighbor weight `ringWeightMatrix5 i (i + 1) = 1 / 5` (`0.2`) on `C₅`. -/
theorem ringWeightMatrix5_adj_succ (i : Fin 5) : ringWeightMatrix5 i (i + 1) = 1 / 5 := by
  fin_cases i <;> simp [ringWeightMatrix5_def, rowCirculant_apply]

/-- Backward neighbor weight `ringWeightMatrix5 i (i - 1) = 1 / 5` (`0.2`) on `C₅`. -/
theorem ringWeightMatrix5_adj_pred (i : Fin 5) : ringWeightMatrix5 i (i - 1) = 1 / 5 := by
  fin_cases i <;> simp [ringWeightMatrix5_def, rowCirculant_apply]

/-- An ordered pair `(i, j)` is an active communication link of `ringWeightMatrix5` if and only if
`j` is `i` or an immediate cyclic neighbor `i + 1` or `i - 1`. -/
theorem mem_commEdges_ringWeightMatrix5_iff (i j : Fin 5) :
    (i, j) ∈ commEdges ringWeightMatrix5 ↔ j = i ∨ j = i + 1 ∨ j = i - 1 := by
  have hj : (j = i ∨ j = i + 1 ∨ j = i - 1) ↔ (j - i = 0 ∨ j - i = 1 ∨ j - i = 4) := by
    fin_cases i <;> fin_cases j <;> decide
  rw [mk_mem_commEdges, hj, ringWeightMatrix5_def, rowCirculant_apply]
  generalize j - i = k
  fin_cases k <;> norm_num

@[simp]
theorem transpose_ringWeightMatrix5 : ringWeightMatrix5ᵀ = ringWeightMatrix5 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [ringWeightMatrix5_def, rowCirculant_apply]

/-- `ringWeightMatrix5` is symmetric. -/
theorem isSymm_ringWeightMatrix5 : ringWeightMatrix5.IsSymm :=
  transpose_ringWeightMatrix5

/-- `ringWeightMatrix5` is doubly stochastic. -/
theorem ringWeightMatrix5_mem_doublyStochastic :
    ringWeightMatrix5 ∈ doublyStochastic ℝ (Fin 5) := by
  rw [mem_doublyStochastic_iff_sum]
  refine ⟨fun i j ↦ ?_, fun i ↦ ?_, fun j ↦ ?_⟩
  · fin_cases i <;> fin_cases j <;> simp [ringWeightMatrix5_def, rowCirculant_apply] <;> norm_num
  · fin_cases i <;> simp [Fin.sum_univ_five, ringWeightMatrix5_def, rowCirculant_apply] <;>
      norm_num
  · fin_cases j <;> simp [Fin.sum_univ_five, ringWeightMatrix5_def, rowCirculant_apply] <;>
      norm_num

private lemma ringWeightMatrix5_shifted_gram :
    (ringWeightMatrix5 - (1 / 2 : ℝ) • (1 : Matrix (Fin 5) (Fin 5) ℝ))ᵀ *
        (ringWeightMatrix5 - (1 / 2 : ℝ) • (1 : Matrix (Fin 5) (Fin 5) ℝ)) =
      (1 / 20 : ℝ) • (1 : Matrix (Fin 5) (Fin 5) ℝ) + (1 / 5 : ℝ) • avgMatrix (Fin 5) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_five, ringWeightMatrix5_def, rowCirculant_apply,
      Matrix.one_apply] <;>
    norm_num

private lemma norm_toEuclideanLin_ringWeightMatrix5_sub_half {v : EuclideanSpace ℝ (Fin 5)}
    (hv : v ∈ disagreementSubspace (Fin 5)) :
    ‖Matrix.toEuclideanLin
        (ringWeightMatrix5 - (1 / 2 : ℝ) • (1 : Matrix (Fin 5) (Fin 5) ℝ)) v‖ =
      (Real.sqrt 5 / 10) * ‖v‖ := by
  set M : Matrix (Fin 5) (Fin 5) ℝ :=
    ringWeightMatrix5 - (1 / 2 : ℝ) • (1 : Matrix (Fin 5) (Fin 5) ℝ)
  have hrhs_nonneg : 0 ≤ (Real.sqrt 5 / 10) * ‖v‖ := by positivity
  rw [← sq_eq_sq₀ (norm_nonneg _) hrhs_nonneg, EuclideanSpace.real_norm_sq_eq, mul_pow,
    EuclideanSpace.real_norm_sq_eq]
  have hsq_sqrt : (Real.sqrt 5 / 10) ^ 2 = 1 / 20 := by
    rw [div_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  have hsum_zero : ∑ j : Fin 5, v j = 0 := mem_disagreementSubspace.mp hv
  have hdot : ∑ i : Fin 5, ((Matrix.toEuclideanLin M v) i) ^ 2 =
      v.ofLp ⬝ᵥ ((Mᵀ * M) *ᵥ v.ofLp) := by
    rw [← mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose, transpose_transpose]
    simp [Matrix.toLpLin_apply, dotProduct, sq]
  rw [hdot, ringWeightMatrix5_shifted_gram, add_mulVec, smul_mulVec, one_mulVec, smul_mulVec,
    dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul, hsq_sqrt]
  have havg_zero : v.ofLp ⬝ᵥ (avgMatrix (Fin 5) *ᵥ v.ofLp) = 0 := by
    have hmul : avgMatrix (Fin 5) *ᵥ v.ofLp = 0 := by
      ext i
      simp [mulVec, dotProduct, ← Finset.mul_sum, hsum_zero]
    simp [hmul]
  rw [havg_zero, mul_zero, add_zero]
  simp [dotProduct, sq]

/-- Exact consensus-contraction rate `λ₂ = (5 + √5) / 10` of `ringWeightMatrix5` on `C₅`. -/
theorem consensusContractionRate_ringWeightMatrix5 :
    consensusContractionRate ringWeightMatrix5 = (5 + Real.sqrt 5) / 10 := by
  set μ : ℝ := (5 + Real.sqrt 5) / 10
  have hμ : 0 ≤ μ := by dsimp only [μ]; positivity
  refine consensusContractionRate_eq_of_bound_and_eigenvector ringWeightMatrix5 hμ
    (fun v hv ↦ ?_) ?_
  · set M : Matrix (Fin 5) (Fin 5) ℝ :=
      ringWeightMatrix5 - (1 / 2 : ℝ) • (1 : Matrix (Fin 5) (Fin 5) ℝ)
    have hsplit : Matrix.toEuclideanLin ringWeightMatrix5 v =
        (1 / 2 : ℝ) • v + Matrix.toEuclideanLin M v := by
      have hW : ringWeightMatrix5 = (1 / 2 : ℝ) • (1 : Matrix (Fin 5) (Fin 5) ℝ) + M := by
        simp [M]
      conv_lhs => rw [hW]
      rw [map_add, map_smul]
      ext i
      simp [Matrix.toLpLin_apply]
    calc ‖Matrix.toEuclideanLin ringWeightMatrix5 v‖
        = ‖(1 / 2 : ℝ) • v + Matrix.toEuclideanLin M v‖ := by rw [hsplit]
      _ ≤ ‖(1 / 2 : ℝ) • v‖ + ‖Matrix.toEuclideanLin M v‖ := norm_add_le _ _
      _ = (1 / 2) * ‖v‖ + (Real.sqrt 5 / 10) * ‖v‖ := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by norm_num),
            norm_toEuclideanLin_ringWeightMatrix5_sub_half hv]
      _ = μ * ‖v‖ := by dsimp only [μ]; ring
  · set s : ℝ := Real.sqrt 5
    have hs : s ^ 2 = 5 := Real.sq_sqrt (by norm_num)
    let v₀ : EuclideanSpace ℝ (Fin 5) := WithLp.toLp 2 ![4, s - 1, -s - 1, -s - 1, s - 1]
    have hv₀_mem : v₀ ∈ disagreementSubspace (Fin 5) := by
      rw [mem_disagreementSubspace, Fin.sum_univ_five]
      simp [v₀]
      ring
    have hv₀_ne : v₀ ≠ 0 := fun h0 ↦ by
      have h4 := congrFun (congrArg WithLp.ofLp h0) 0
      norm_num [v₀] at h4
    refine ⟨v₀, hv₀_mem, hv₀_ne, Or.inl ?_⟩
    ext i
    fin_cases i <;>
      simp [v₀, μ, Matrix.toLpLin_apply, mulVec, dotProduct, Fin.sum_univ_five,
        ringWeightMatrix5_def, rowCirculant_apply] <;>
      nlinarith [hs]

/-- Strict lower bound `0.7236 < consensusContractionRate ringWeightMatrix5`. -/
theorem consensusContractionRate_ringWeightMatrix5_gt :
    0.7236 < consensusContractionRate ringWeightMatrix5 := by
  rw [consensusContractionRate_ringWeightMatrix5]
  have hsqrt : 2.236 < Real.sqrt 5 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2.236)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  linarith

/-- Strict upper bound `consensusContractionRate ringWeightMatrix5 < 0.7237`. -/
theorem consensusContractionRate_ringWeightMatrix5_lt :
    consensusContractionRate ringWeightMatrix5 < 0.7237 := by
  rw [consensusContractionRate_ringWeightMatrix5]
  have hsqrt : Real.sqrt 5 < 2.237 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2.237)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  linarith

/-- Four-decimal numerical enclosure `0.7236 < consensusContractionRate ringWeightMatrix5 < 0.7237`.
-/
theorem consensusContractionRate_ringWeightMatrix5_bounds :
    0.7236 < consensusContractionRate ringWeightMatrix5 ∧
      consensusContractionRate ringWeightMatrix5 < 0.7237 :=
  ⟨consensusContractionRate_ringWeightMatrix5_gt, consensusContractionRate_ringWeightMatrix5_lt⟩

/-- `ringWeightMatrix5` is consensus contracting (`λ₂ < 1`). -/
theorem isConsensusContracting_ringWeightMatrix5 :
    IsConsensusContracting ringWeightMatrix5 := by
  rw [isConsensusContracting_iff]
  linarith [consensusContractionRate_ringWeightMatrix5_lt]

/-- Complete-graph communication contracts disagreement strictly faster than ring communication on
five agents (`λ₁ = 0.25 < λ₂ ≈ 0.724`). -/
theorem consensusContractionRate_completeWeightMatrix5_lt_ringWeightMatrix5 :
    consensusContractionRate completeWeightMatrix5 <
      consensusContractionRate ringWeightMatrix5 := by
  rw [consensusContractionRate_completeWeightMatrix5]
  linarith [consensusContractionRate_ringWeightMatrix5_gt]

end RingTopology5

/-! ### 3. Algorithm 1: Norm-Threshold Adaptive Consensus -/

section AdaptiveConsensusAlgorithm

/-- Terminal outcome of the norm-threshold adaptive consensus procedure, recording the collective
belief matrix, remaining token budget, and number of executed communication rounds upon either
reaching `ε`-consensus or halting due to insufficient budget. -/
inductive AdaptiveConsensusResult (n d : Type*) where
  /-- Successful termination at `ε`-consensus (`disagreementLevel state ≤ ε`) after `rounds`
  communication rounds with remaining token `budget`. -/
  | consensus (state : Matrix n d ℝ) (budget : ℝ) (rounds : ℕ)
  /-- Early termination (`BudgetFail`) after `rounds` communication rounds when the remaining
  token `budget` is strictly below the active mode's communication cost. -/
  | budgetFail (state : Matrix n d ℝ) (budget : ℝ) (rounds : ℕ)

/-- Shift the recorded round counter of an `AdaptiveConsensusResult` by `m` rounds. -/
def AdaptiveConsensusResult.addRounds {n d : Type*} (m : ℕ) :
    AdaptiveConsensusResult n d → AdaptiveConsensusResult n d
  | .consensus X b k => .consensus X b (k + m)
  | .budgetFail X b k => .budgetFail X b (k + m)

theorem AdaptiveConsensusResult.addRounds_def {n d : Type*} (m : ℕ)
    (r : AdaptiveConsensusResult n d) :
    r.addRounds m =
      match r with
      | .consensus X b k => .consensus X b (k + m)
      | .budgetFail X b k => .budgetFail X b (k + m) := rfl

@[simp, grind =]
theorem AdaptiveConsensusResult.addRounds_consensus {n d : Type*} (m : ℕ) (X : Matrix n d ℝ)
    (b : ℝ) (k : ℕ) :
    (AdaptiveConsensusResult.consensus X b k).addRounds m = .consensus X b (k + m) := rfl

@[simp, grind =]
theorem AdaptiveConsensusResult.addRounds_budgetFail {n d : Type*} (m : ℕ) (X : Matrix n d ℝ)
    (b : ℝ) (k : ℕ) :
    (AdaptiveConsensusResult.budgetFail X b k).addRounds m = .budgetFail X b (k + m) := rfl

@[simp]
theorem AdaptiveConsensusResult.addRounds_zero {n d : Type*} (r : AdaptiveConsensusResult n d) :
    r.addRounds 0 = r := by
  cases r <;> simp

section WithFintype

variable {n d : Type*} [Fintype n] [DecidableEq n] [Fintype d]

/-- Step-bounded worker loop for norm-threshold adaptive consensus, executing at most `fuel`
communication rounds starting from collective state `X`, remaining budget `b`, and round index
`k`. -/
noncomputable def runAdaptiveConsensusAux (W₁ W₂ : Matrix n n ℝ) (c₁ c₂ η ε : ℝ) :
    ℕ → Matrix n d ℝ → ℝ → ℕ → AdaptiveConsensusResult n d
  | 0, X, b, k =>
      if disagreementLevel X ≤ ε then .consensus X b k else .budgetFail X b k
  | fuel + 1, X, b, k =>
      if disagreementLevel X ≤ ε then .consensus X b k
      else
        let c := if η < disagreementLevel X then c₁ else c₂
        let W := if η < disagreementLevel X then W₁ else W₂
        if b < c then .budgetFail X b k
        else runAdaptiveConsensusAux W₁ W₂ c₁ c₂ η ε fuel (W * X) (b - c) (k + 1)

@[simp, grind =]
theorem runAdaptiveConsensusAux_zero (W₁ W₂ : Matrix n n ℝ) (c₁ c₂ η ε : ℝ) (X : Matrix n d ℝ)
    (b : ℝ) (k : ℕ) :
    runAdaptiveConsensusAux W₁ W₂ c₁ c₂ η ε 0 X b k =
      if disagreementLevel X ≤ ε then .consensus X b k else .budgetFail X b k := rfl

@[simp, grind =]
theorem runAdaptiveConsensusAux_succ (W₁ W₂ : Matrix n n ℝ) (c₁ c₂ η ε : ℝ) (fuel : ℕ)
    (X : Matrix n d ℝ) (b : ℝ) (k : ℕ) :
    runAdaptiveConsensusAux W₁ W₂ c₁ c₂ η ε (fuel + 1) X b k =
      if disagreementLevel X ≤ ε then .consensus X b k
      else if b < (if η < disagreementLevel X then c₁ else c₂) then .budgetFail X b k
      else runAdaptiveConsensusAux W₁ W₂ c₁ c₂ η ε fuel
        ((if η < disagreementLevel X then W₁ else W₂) * X)
        (b - if η < disagreementLevel X then c₁ else c₂) (k + 1) := rfl

/-- Executable norm-threshold adaptive consensus procedure with canonical token-budget fuel bound
`⌊max 0 b₀ / min c₁ c₂⌋₊ + 2`, starting from initial belief `X₀` and initial token budget `b₀`. -/
noncomputable def runAdaptiveConsensus (W₁ W₂ : Matrix n n ℝ) (c₁ c₂ η ε : ℝ)
    (X₀ : Matrix n d ℝ) (b₀ : ℝ) : AdaptiveConsensusResult n d :=
  runAdaptiveConsensusAux W₁ W₂ c₁ c₂ η ε (⌊max 0 b₀ / min c₁ c₂⌋₊ + 2) X₀ b₀ 0

theorem runAdaptiveConsensus_def (W₁ W₂ : Matrix n n ℝ) (c₁ c₂ η ε : ℝ) (X₀ : Matrix n d ℝ)
    (b₀ : ℝ) :
    runAdaptiveConsensus W₁ W₂ c₁ c₂ η ε X₀ b₀ =
      runAdaptiveConsensusAux W₁ W₂ c₁ c₂ η ε (⌊max 0 b₀ / min c₁ c₂⌋₊ + 2) X₀ b₀ 0 := rfl

private lemma runAdaptiveConsensusAux_add_rounds (W₁ W₂ : Matrix n n ℝ) (c₁ c₂ η ε : ℝ) :
    ∀ (fuel : ℕ) (X : Matrix n d ℝ) (b : ℝ) (k m : ℕ),
      runAdaptiveConsensusAux W₁ W₂ c₁ c₂ η ε fuel X b (k + m) =
        (runAdaptiveConsensusAux W₁ W₂ c₁ c₂ η ε fuel X b k).addRounds m
  | 0, X, b, k, m => by
      rw [runAdaptiveConsensusAux_zero, runAdaptiveConsensusAux_zero]
      by_cases hD : disagreementLevel X ≤ ε <;> simp only [hD, ↓reduceIte] <;> rfl
  | fuel + 1, X, b, k, m => by
      rw [runAdaptiveConsensusAux_succ, runAdaptiveConsensusAux_succ]
      by_cases hD : disagreementLevel X ≤ ε
      · simp only [hD, ↓reduceIte]; rfl
      · simp only [hD, ↓reduceIte]
        by_cases hb : b < if η < disagreementLevel X then c₁ else c₂
        · simp only [hb, ↓reduceIte]; rfl
        · simp only [hb, ↓reduceIte, Nat.add_right_comm k m 1]
          exact runAdaptiveConsensusAux_add_rounds W₁ W₂ c₁ c₂ η ε fuel _ _ (k + 1) m

private lemma min_cost_le_active_cost (c₁ c₂ η : ℝ) (X : Matrix n d ℝ) :
    min c₁ c₂ ≤ if η < disagreementLevel X then c₁ else c₂ := by
  split_ifs
  · exact min_le_left c₁ c₂
  · exact min_le_right c₁ c₂

private lemma budget_lt_canonical_fuel_mul {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (b : ℝ) :
    b < ((⌊max 0 b / min c₁ c₂⌋₊ + 1 : ℕ) : ℝ) * min c₁ c₂ := by
  have hcmin : 0 < min c₁ c₂ := lt_min hc₁ hc₂
  have hlt : max 0 b / min c₁ c₂ < (⌊max 0 b / min c₁ c₂⌋₊ : ℝ) + 1 :=
    Nat.lt_floor_add_one (max 0 b / min c₁ c₂)
  have hmax : max 0 b < ((⌊max 0 b / min c₁ c₂⌋₊ + 1 : ℕ) : ℝ) * min c₁ c₂ := by
    push_cast
    exact (div_lt_iff₀ hcmin).mp hlt
  exact (le_max_right 0 b).trans_lt hmax

/-- Fuel-invariance of `runAdaptiveConsensusAux`: for positive per-round costs `0 < c₁` and
`0 < c₂`, any two fuel bounds strictly exceeding `b / min c₁ c₂` (written multiplication-first as
`b < fuel * min c₁ c₂`) produce identical outcomes. -/
theorem runAdaptiveConsensusAux_eq_of_lt_mul (W₁ W₂ : Matrix n n ℝ) {c₁ c₂ : ℝ}
    (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (η ε : ℝ) :
    ∀ {fuel₁ fuel₂ : ℕ} (X : Matrix n d ℝ) (b : ℝ) (k : ℕ),
      b < (fuel₁ : ℝ) * min c₁ c₂ →
      b < (fuel₂ : ℝ) * min c₁ c₂ →
      runAdaptiveConsensusAux W₁ W₂ c₁ c₂ η ε fuel₁ X b k =
        runAdaptiveConsensusAux W₁ W₂ c₁ c₂ η ε fuel₂ X b k
  | 0, 0, _, _, _, _, _ => rfl
  | 0, fuel₂ + 1, X, b, k, h₁, _ => by
      have hb_neg : b < 0 := by simpa using h₁
      have hlt : b < if η < disagreementLevel X then c₁ else c₂ :=
        hb_neg.trans ((lt_min hc₁ hc₂).trans_le (min_cost_le_active_cost c₁ c₂ η X))
      rw [runAdaptiveConsensusAux_zero, runAdaptiveConsensusAux_succ]
      by_cases hD : disagreementLevel X ≤ ε <;> simp only [hD, hlt, ↓reduceIte]
  | fuel₁ + 1, 0, X, b, k, _, h₂ => by
      have hb_neg : b < 0 := by simpa using h₂
      have hlt : b < if η < disagreementLevel X then c₁ else c₂ :=
        hb_neg.trans ((lt_min hc₁ hc₂).trans_le (min_cost_le_active_cost c₁ c₂ η X))
      rw [runAdaptiveConsensusAux_succ, runAdaptiveConsensusAux_zero]
      by_cases hD : disagreementLevel X ≤ ε <;> simp only [hD, hlt, ↓reduceIte]
  | fuel₁ + 1, fuel₂ + 1, X, b, k, h₁, h₂ => by
      rw [runAdaptiveConsensusAux_succ, runAdaptiveConsensusAux_succ]
      by_cases hD : disagreementLevel X ≤ ε
      · simp only [hD, ↓reduceIte]
      · simp only [hD, ↓reduceIte]
        by_cases hb : b < if η < disagreementLevel X then c₁ else c₂
        · simp only [hb, ↓reduceIte]
        · simp only [hb, ↓reduceIte]
          have hcmin : min c₁ c₂ ≤ if η < disagreementLevel X then c₁ else c₂ :=
            min_cost_le_active_cost c₁ c₂ η X
          have h₁' : b - (if η < disagreementLevel X then c₁ else c₂) <
              (fuel₁ : ℝ) * min c₁ c₂ := by
            push_cast at h₁
            linarith
          have h₂' : b - (if η < disagreementLevel X then c₁ else c₂) <
              (fuel₂ : ℝ) * min c₁ c₂ := by
            push_cast at h₂
            linarith
          exact runAdaptiveConsensusAux_eq_of_lt_mul W₁ W₂ hc₁ hc₂ η ε _ _ (k + 1) h₁' h₂'

/-- For positive mode costs `0 < c₁` and `0 < c₂`, `runAdaptiveConsensus` agrees with
`runAdaptiveConsensusAux` for every fuel strictly exceeding `b₀ / min c₁ c₂`. -/
theorem runAdaptiveConsensus_eq_aux_of_div_lt (W₁ W₂ : Matrix n n ℝ) {c₁ c₂ : ℝ}
    (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (η ε : ℝ) (X₀ : Matrix n d ℝ) (b₀ : ℝ) {fuel : ℕ}
    (hfuel : b₀ / min c₁ c₂ < (fuel : ℝ)) :
    runAdaptiveConsensus W₁ W₂ c₁ c₂ η ε X₀ b₀ =
      runAdaptiveConsensusAux W₁ W₂ c₁ c₂ η ε fuel X₀ b₀ 0 := by
  have hcmin : 0 < min c₁ c₂ := lt_min hc₁ hc₂
  have hb_canon : b₀ < ((⌊max 0 b₀ / min c₁ c₂⌋₊ + 2 : ℕ) : ℝ) * min c₁ c₂ := by
    have h1 := budget_lt_canonical_fuel_mul hc₁ hc₂ b₀
    push_cast at h1 ⊢
    linarith
  exact runAdaptiveConsensusAux_eq_of_lt_mul W₁ W₂ hc₁ hc₂ η ε X₀ b₀ 0 hb_canon
    ((div_lt_iff₀ hcmin).mp hfuel)

/-- Immediate consensus exit of `runAdaptiveConsensus` when `disagreementLevel X₀ ≤ ε`. -/
theorem runAdaptiveConsensus_of_le (W₁ W₂ : Matrix n n ℝ) (c₁ c₂ η : ℝ) {ε : ℝ}
    {X₀ : Matrix n d ℝ} (b₀ : ℝ) (hD : disagreementLevel X₀ ≤ ε) :
    runAdaptiveConsensus W₁ W₂ c₁ c₂ η ε X₀ b₀ = .consensus X₀ b₀ 0 := by
  rw [runAdaptiveConsensus_def,
    show ⌊max 0 b₀ / min c₁ c₂⌋₊ + 2 = (⌊max 0 b₀ / min c₁ c₂⌋₊ + 1) + 1 by omega,
    runAdaptiveConsensusAux_succ, ite_eq_left hD]

/-- Immediate budget-failure exit of `runAdaptiveConsensus` when `ε < disagreementLevel X₀` and
the initial token budget `b₀` is strictly less than the selected mode cost. -/
theorem runAdaptiveConsensus_of_budgetFail (W₁ W₂ : Matrix n n ℝ) (c₁ c₂ η : ℝ) {ε : ℝ}
    {X₀ : Matrix n d ℝ} {b₀ : ℝ} (hD : ε < disagreementLevel X₀)
    (hb : b₀ < if η < disagreementLevel X₀ then c₁ else c₂) :
    runAdaptiveConsensus W₁ W₂ c₁ c₂ η ε X₀ b₀ = .budgetFail X₀ b₀ 0 := by
  rw [runAdaptiveConsensus_def,
    show ⌊max 0 b₀ / min c₁ c₂⌋₊ + 2 = (⌊max 0 b₀ / min c₁ c₂⌋₊ + 1) + 1 by omega,
    runAdaptiveConsensusAux_succ, ite_eq_right (not_le_of_gt hD), ite_eq_left hb]

/-- Fuel-free one-step while-loop unfolding of `runAdaptiveConsensus` when `0 < c₁`, `0 < c₂`,
`ε < disagreementLevel X₀`, and `b₀` covers the selected communication round cost. -/
theorem runAdaptiveConsensus_of_step (W₁ W₂ : Matrix n n ℝ) {c₁ c₂ : ℝ} (hc₁ : 0 < c₁)
    (hc₂ : 0 < c₂) (η : ℝ) {ε : ℝ} {X₀ : Matrix n d ℝ} {b₀ : ℝ}
    (hD : ε < disagreementLevel X₀)
    (hb : (if η < disagreementLevel X₀ then c₁ else c₂) ≤ b₀) :
    runAdaptiveConsensus W₁ W₂ c₁ c₂ η ε X₀ b₀ =
      (runAdaptiveConsensus W₁ W₂ c₁ c₂ η ε
        ((if η < disagreementLevel X₀ then W₁ else W₂) * X₀)
        (b₀ - if η < disagreementLevel X₀ then c₁ else c₂)).addRounds 1 := by
  set c := if η < disagreementLevel X₀ then c₁ else c₂
  set W := if η < disagreementLevel X₀ then W₁ else W₂
  set f₀ := ⌊max 0 b₀ / min c₁ c₂⌋₊ + 1
  rw [runAdaptiveConsensus_def, show ⌊max 0 b₀ / min c₁ c₂⌋₊ + 2 = f₀ + 1 by omega,
    runAdaptiveConsensusAux_succ, ite_eq_right (not_le_of_gt hD),
    ite_eq_right (not_lt_of_ge hb),
    show (0 + 1 : ℕ) = 0 + 1 from rfl, runAdaptiveConsensusAux_add_rounds]
  congr 1
  have hcmin : min c₁ c₂ ≤ c := min_cost_le_active_cost c₁ c₂ η X₀
  have hlt₁ : b₀ - c < (f₀ : ℝ) * min c₁ c₂ := by
    have h0 := budget_lt_canonical_fuel_mul hc₁ hc₂ b₀
    have hc_pos : 0 < c := (lt_min hc₁ hc₂).trans_le hcmin
    dsimp only [f₀]
    linarith
  have hlt₂ : b₀ - c < ((⌊max 0 (b₀ - c) / min c₁ c₂⌋₊ + 2 : ℕ) : ℝ) * min c₁ c₂ := by
    have h1 := budget_lt_canonical_fuel_mul hc₁ hc₂ (b₀ - c)
    have hcmin_pos : 0 < min c₁ c₂ := lt_min hc₁ hc₂
    push_cast at h1 ⊢
    linarith
  exact runAdaptiveConsensusAux_eq_of_lt_mul W₁ W₂ hc₁ hc₂ η ε (W * X₀) (b₀ - c) 0 hlt₁ hlt₂

private lemma runAdaptiveConsensusAux_advance_traj (W₁ W₂ : Matrix n n ℝ) (c₁ c₂ η ε : ℝ)
    (X₀ : Matrix n d ℝ) (b₀ : ℝ) :
    ∀ (K fuel : ℕ),
      (∀ j < K, ε < disagreementLevel (normThresholdBelief W₁ W₂ η X₀ j)) →
      (∀ j < K,
        (if η < disagreementLevel (normThresholdBelief W₁ W₂ η X₀ j) then c₁ else c₂) ≤
          normThresholdBudget W₁ W₂ c₁ c₂ η X₀ b₀ j) →
      runAdaptiveConsensusAux W₁ W₂ c₁ c₂ η ε (fuel + K) X₀ b₀ 0 =
        runAdaptiveConsensusAux W₁ W₂ c₁ c₂ η ε fuel
          (normThresholdBelief W₁ W₂ η X₀ K)
          (normThresholdBudget W₁ W₂ c₁ c₂ η X₀ b₀ K) K
  | 0, fuel, _, _ => by simp
  | K + 1, fuel, hBefore, hBudget => by
      have ih := runAdaptiveConsensusAux_advance_traj W₁ W₂ c₁ c₂ η ε X₀ b₀ K (fuel + 1)
        (fun j hj ↦ hBefore j (Nat.lt_succ_of_lt hj))
        (fun j hj ↦ hBudget j (Nat.lt_succ_of_lt hj))
      rw [show fuel + (K + 1) = (fuel + 1) + K by omega, ih, runAdaptiveConsensusAux_succ,
        ite_eq_right (not_le_of_gt (hBefore K (Nat.lt_succ_self K))),
        ite_eq_right (not_lt_of_ge (hBudget K (Nat.lt_succ_self K))),
        ← normThresholdBelief_succ, ← normThresholdBudget_succ]

private lemma div_min_cost_lt_canonical_add {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (b₀ : ℝ)
    (K : ℕ) :
    b₀ / min c₁ c₂ <
      ((((⌊max 0 b₀ / min c₁ c₂⌋₊ + 1) + 1) + K : ℕ) : ℝ) := by
  have hcmin : 0 < min c₁ c₂ := lt_min hc₁ hc₂
  have h0 : b₀ / min c₁ c₂ < ((⌊max 0 b₀ / min c₁ c₂⌋₊ + 1 : ℕ) : ℝ) :=
    (div_lt_iff₀ hcmin).mpr (budget_lt_canonical_fuel_mul hc₁ hc₂ b₀)
  have hle : ((⌊max 0 b₀ / min c₁ c₂⌋₊ + 1 : ℕ) : ℝ) ≤
      ((((⌊max 0 b₀ / min c₁ c₂⌋₊ + 1) + 1) + K : ℕ) : ℝ) := by exact_mod_cast (by omega)
  exact h0.trans_le hle

/-- Exact trajectory characterization of consensus termination: if `K` is the first round at which
`disagreementLevel (normThresholdBelief W₁ W₂ η X₀ K) ≤ ε` and every preceding round `j < K` has
sufficient remaining budget `normThresholdBudget W₁ W₂ c₁ c₂ η X₀ b₀ j` to cover its active mode
cost (with `0 < c₁` and `0 < c₂`), then `runAdaptiveConsensus` returns
`.consensus (normThresholdBelief W₁ W₂ η X₀ K) (normThresholdBudget W₁ W₂ c₁ c₂ η X₀ b₀ K) K`. -/
theorem runAdaptiveConsensus_eq_consensus_of_first_hit (W₁ W₂ : Matrix n n ℝ) {c₁ c₂ : ℝ}
    (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (η : ℝ) {ε : ℝ} {X₀ : Matrix n d ℝ} {b₀ : ℝ} {K : ℕ}
    (hHit : disagreementLevel (normThresholdBelief W₁ W₂ η X₀ K) ≤ ε)
    (hBefore : ∀ j < K, ε < disagreementLevel (normThresholdBelief W₁ W₂ η X₀ j))
    (hBudget : ∀ j < K,
      (if η < disagreementLevel (normThresholdBelief W₁ W₂ η X₀ j) then c₁ else c₂) ≤
        normThresholdBudget W₁ W₂ c₁ c₂ η X₀ b₀ j) :
    runAdaptiveConsensus W₁ W₂ c₁ c₂ η ε X₀ b₀ =
      .consensus (normThresholdBelief W₁ W₂ η X₀ K)
        (normThresholdBudget W₁ W₂ c₁ c₂ η X₀ b₀ K) K := by
  rw [runAdaptiveConsensus_eq_aux_of_div_lt W₁ W₂ hc₁ hc₂ η ε X₀ b₀
      (div_min_cost_lt_canonical_add hc₁ hc₂ b₀ K),
    runAdaptiveConsensusAux_advance_traj W₁ W₂ c₁ c₂ η ε X₀ b₀ K
      ((⌊max 0 b₀ / min c₁ c₂⌋₊ + 1) + 1) hBefore hBudget,
    runAdaptiveConsensusAux_succ, ite_eq_left hHit]

/-- Exact trajectory characterization of budget exhaustion: if disagreement remains strictly above
`ε` through round `K`, every round `j < K` has sufficient budget, and round `K` cannot afford its
selected mode cost (with `0 < c₁` and `0 < c₂`), then `runAdaptiveConsensus` returns
`.budgetFail (normThresholdBelief W₁ W₂ η X₀ K) (normThresholdBudget W₁ W₂ c₁ c₂ η X₀ b₀ K) K`. -/
theorem runAdaptiveConsensus_eq_budgetFail_of_first_exhaust (W₁ W₂ : Matrix n n ℝ) {c₁ c₂ : ℝ}
    (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (η : ℝ) {ε : ℝ} {X₀ : Matrix n d ℝ} {b₀ : ℝ} {K : ℕ}
    (hAbove : ∀ j ≤ K, ε < disagreementLevel (normThresholdBelief W₁ W₂ η X₀ j))
    (hBudgetBefore : ∀ j < K,
      (if η < disagreementLevel (normThresholdBelief W₁ W₂ η X₀ j) then c₁ else c₂) ≤
        normThresholdBudget W₁ W₂ c₁ c₂ η X₀ b₀ j)
    (hExhaust : normThresholdBudget W₁ W₂ c₁ c₂ η X₀ b₀ K <
      if η < disagreementLevel (normThresholdBelief W₁ W₂ η X₀ K) then c₁ else c₂) :
    runAdaptiveConsensus W₁ W₂ c₁ c₂ η ε X₀ b₀ =
      .budgetFail (normThresholdBelief W₁ W₂ η X₀ K)
        (normThresholdBudget W₁ W₂ c₁ c₂ η X₀ b₀ K) K := by
  rw [runAdaptiveConsensus_eq_aux_of_div_lt W₁ W₂ hc₁ hc₂ η ε X₀ b₀
      (div_min_cost_lt_canonical_add hc₁ hc₂ b₀ K),
    runAdaptiveConsensusAux_advance_traj W₁ W₂ c₁ c₂ η ε X₀ b₀ K
      ((⌊max 0 b₀ / min c₁ c₂⌋₊ + 1) + 1) (fun j hj ↦ hAbove j hj.le) hBudgetBefore,
    runAdaptiveConsensusAux_succ,
    ite_eq_right (not_le_of_gt (hAbove K le_rfl)),
    ite_eq_left hExhaust]

/-- Whenever `0 ≤ b₀` and every round `j < K` satisfies the pre-step budget guard, the augmented
closed-loop state at consensus round `K` lies in `epsConsensusSafeSet n d ε`. -/
theorem normThresholdState_mem_epsConsensusSafeSet_of_first_hit (W₁ W₂ : Matrix n n ℝ)
    (c₁ c₂ η : ℝ) {ε : ℝ} {X₀ : Matrix n d ℝ} {b₀ : ℝ} {K : ℕ} (hb₀ : 0 ≤ b₀)
    (hHit : disagreementLevel (normThresholdBelief W₁ W₂ η X₀ K) ≤ ε)
    (hBudget : ∀ j < K,
      (if η < disagreementLevel (normThresholdBelief W₁ W₂ η X₀ j) then c₁ else c₂) ≤
        normThresholdBudget W₁ W₂ c₁ c₂ η X₀ b₀ j) :
    normThresholdState W₁ W₂ c₁ c₂ η X₀ b₀ K ∈ epsConsensusSafeSet n d ε := by
  rw [mem_epsConsensusSafeSet, normThresholdState_fst, normThresholdState_snd]
  refine ⟨hHit, ?_⟩
  cases K with
  | zero => simpa using hb₀
  | succ m =>
    rw [normThresholdBudget_succ]
    exact sub_nonneg.mpr (hBudget m (Nat.lt_succ_self m))

/-- Forward-invariance / immediate safety on `epsConsensusSafeSet`: if `(X₀, b₀)` already belongs
to `epsConsensusSafeSet n d ε`, `runAdaptiveConsensus` terminates immediately at round `0` in
consensus while preserving membership in `epsConsensusSafeSet n d ε`. -/
theorem runAdaptiveConsensus_of_mem_epsConsensusSafeSet (W₁ W₂ : Matrix n n ℝ) (c₁ c₂ η : ℝ)
    {ε : ℝ} {X₀ : Matrix n d ℝ} {b₀ : ℝ} (hz : (X₀, b₀) ∈ epsConsensusSafeSet n d ε) :
    runAdaptiveConsensus W₁ W₂ c₁ c₂ η ε X₀ b₀ = .consensus X₀ b₀ 0 ∧
      (X₀, b₀) ∈ epsConsensusSafeSet n d ε :=
  ⟨runAdaptiveConsensus_of_le W₁ W₂ c₁ c₂ η b₀ (mem_epsConsensusSafeSet.mp hz).1, hz⟩

end WithFintype

end AdaptiveConsensusAlgorithm

/-! ### 4. Table IV Initial Five-Agent Belief Matrix -/

section Table3InitialBelief

/-- Five-agent six-feature benchmark initial collective belief matrix `X₀ ∈ [0, 1]^{5 × 6}`. -/
noncomputable def table3InitialBelief : Matrix (Fin 5) (Fin 6) ℝ :=
  Matrix.of ![
    ![57 / 100, 54 / 100, 57 / 100, 13 / 100, 55 / 100, 52 / 100],
    ![39 / 100, 22 / 100, 57 / 100,  9 / 100, 74 / 100, 57 / 100],
    ![56 / 100, 31 / 100, 46 / 100, 58 / 100, 48 / 100, 75 / 100],
    ![79 / 100, 44 / 100, 40 / 100, 28 / 100, 64 / 100, 56 / 100],
    ![33 / 100, 63 / 100, 37 / 100, 49 / 100, 53 / 100, 66 / 100]
  ]

theorem table3InitialBelief_def :
    table3InitialBelief = Matrix.of ![
      ![57 / 100, 54 / 100, 57 / 100, 13 / 100, 55 / 100, 52 / 100],
      ![39 / 100, 22 / 100, 57 / 100,  9 / 100, 74 / 100, 57 / 100],
      ![56 / 100, 31 / 100, 46 / 100, 58 / 100, 48 / 100, 75 / 100],
      ![79 / 100, 44 / 100, 40 / 100, 28 / 100, 64 / 100, 56 / 100],
      ![33 / 100, 63 / 100, 37 / 100, 49 / 100, 53 / 100, 66 / 100]
    ] := rfl

/-- Every entry of `table3InitialBelief` belongs to `[0, 1]`. -/
theorem table3InitialBelief_entries_mem_Icc (i : Fin 5) (j : Fin 6) :
    table3InitialBelief i j ∈ Set.Icc (0 : ℝ) 1 := by
  fin_cases i <;> fin_cases j <;> simp [table3InitialBelief_def] <;> norm_num

private lemma consensusProjMatrix_mul_apply_eq_sub_avg {n d : Type*} [Fintype n] [DecidableEq n]
    (X : Matrix n d ℝ) (i : n) (j : d) :
    (consensusProjMatrix n * X) i j = X i j - (∑ k : n, X k j) / (Fintype.card n : ℝ) := by
  simpa [Matrix.mul_apply, mulVec, dotProduct] using
    consensusProjMatrix_mulVec_apply (fun k : n ↦ X k j) i

/-- Exact rational value `D(X₀)^2 = 26938 / 250000` (`= 0.107752`) of the squared aggregate
disagreement of `table3InitialBelief`. -/
theorem disagreementLevel_sq_table3InitialBelief :
    disagreementLevel table3InitialBelief ^ 2 = 26938 / 250000 := by
  rw [disagreementLevel_sq]
  simp_rw [consensusProjMatrix_mul_apply_eq_sub_avg, Fintype.card_fin]
  rw [Fin.sum_univ_five]
  simp only [Fin.sum_univ_six, Fin.sum_univ_five, table3InitialBelief_def, of_apply,
    cons_val_zero, cons_val_one, cons_val_two, cons_val_three, cons_val_four, cons_val]
  norm_num

/-- Tight rational bounds `328 / 1000 < disagreementLevel table3InitialBelief < 329 / 1000`. -/
theorem disagreementLevel_table3InitialBelief_bounds :
    328 / 1000 < disagreementLevel table3InitialBelief ∧
      disagreementLevel table3InitialBelief < 329 / 1000 := by
  have hnonneg : 0 ≤ disagreementLevel table3InitialBelief :=
    disagreementLevel_nonneg table3InitialBelief
  have hsq := disagreementLevel_sq_table3InitialBelief
  constructor
  · nlinarith
  · nlinarith

end Table3InitialBelief

end Papers.arxiv_2608_25099
