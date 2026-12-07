module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marwa El Halabi, Suraj Srinivas, Simon
   Lacoste-Julien, "Data-Efficient Structured Pruning via Submodular Optimization",
   arXiv:2203.04940 (v1), https://arxiv.org/abs/2203.04940. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Optimization.SubmodularityRatio.Greedy
public import Papers.arxiv_2203_04940.Defs

/-!
# Pruning Objectives, Optimal Reweighting, Channels, and Greedy Preliminaries

Symmetric and asymmetric reweighted input-change pruning objectives, optimal next-layer weight
matrices, weight-merging formulas, CNN channel and regular-region block mappings, weak
submodularity, greedy subset selection, and per-layer budget allocation for `arXiv:2203.04940v1`
under standard Lean axioms:

* **Pruning objectives and reweighting**: `asymPruningObj` ($\tilde{F}$), `pruningObj` ($F$),
  coefficient matrices `asymSparseLSMatrix` and `sparseLSMatrix`, optimal reweighted matrices
  `asymOptWeights` and `optWeights`, explicit weight-merging formula `optWeights_eq_merge`, and
  exact matrix-infimum identities `asymPruningObj_eq_sub_sInf`, `pruningObj_eq_sub_sInf`, and
  `sInf_reweighted_error_eq_sub_pruningObj`.
* **Channel / regular-region block objectives**: block union map `channelMap` ($M$) with
  disjointness and cardinality lemmas, `channelObj` ($G$) and `asymChannelObj` ($\tilde{G}$),
  canonical CNN filter-patch block `cnnChannelBlock`, and 4D tensor unfoldings `unfoldActivations`
  and `unfoldFilters`.
* **Weak submodularity, greedy pruning, and budget allocation**: `IsWeaklySubmodular` bridged to
  `submodularityRatio`, `greedyPrune` bridged to `greedyPoolSet` with `(1 - e^{-\gamma})` and
  `(1 - 1/e)` approximation bounds, and per-layer budget feasibility/optimality
  (`IsFeasibleBudget`, `IsOptimalBudgetAllocation`, `exists_feasibleBudget_mono_threshold`).

## Main declarations

* `Papers.arxiv_2203_04940.pruningObj`, `Papers.arxiv_2203_04940.asymPruningObj`,
  `Papers.arxiv_2203_04940.optWeights`, `Papers.arxiv_2203_04940.asymOptWeights`,
  `Papers.arxiv_2203_04940.optWeights_eq_merge`
* `Papers.arxiv_2203_04940.channelMap`, `Papers.arxiv_2203_04940.channelObj`,
  `Papers.arxiv_2203_04940.asymChannelObj`, `Papers.arxiv_2203_04940.cnnChannelBlock`,
  `Papers.arxiv_2203_04940.unfoldActivations`, `Papers.arxiv_2203_04940.unfoldFilters`
* `Papers.arxiv_2203_04940.IsWeaklySubmodular`, `Papers.arxiv_2203_04940.greedyPrune`,
  `Papers.arxiv_2203_04940.greedy_weaklySubmodular_approx`,
  `Papers.arxiv_2203_04940.greedy_submodular_approx`,
  `Papers.arxiv_2203_04940.IsOptimalBudgetAllocation`

## Source correspondence

* `preliminaries.tex`:
  `IsWeaklySubmodular`, `greedyPrune`, `greedy_submodular_approx`,
  `greedy_weaklySubmodular_approx`.
* `onelayer-neurons.tex`: `pruningObj`, `optWeights`, `optWeights_eq_merge`,
  `sInf_reweighted_error_eq_sub_pruningObj`.
* `onelayer-channels.tex`: `channelMap`, `channelObj`,
  `cnnChannelBlock`, `unfoldActivations`, `unfoldFilters`.
* `multiple-layers.tex`: `asymPruningObj`,
  `asymChannelObj`, `asymOptWeights`, `IsFeasibleBudget`, `IsOptimalBudgetAllocation`,
  `exists_feasibleBudget_mono_threshold`.

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2203_04940

open scoped BigOperators InnerProductSpace Matrix Matrix.Norms.Frobenius

/-! ### 1. Reweighted Input Change Objectives, Optimal Weights, and Merging -/

/-- Asymmetric reweighted input change objective
$\tilde{F}(S) = \|A W\|_F^2 - \min_{\tilde{W}} \|A W - B_S \tilde{W}\|_F^2$. -/
noncomputable def asymPruningObj {N V M : Type*} [Fintype N] [Fintype V] [Fintype M]
    (A B : Matrix N V ℝ) (W : Matrix V M ℝ) (S : Finset V) : ℝ :=
  ‖A * W‖ ^ 2 - ∑ m : M, ‖colSpanRes B S (colVec (A * W) m)‖ ^ 2

/-- Symmetric single-layer reweighted input change objective
$F(S) = \|A W\|_F^2 - \min_{\tilde{W}} \|A W - A_S \tilde{W}\|_F^2$. -/
noncomputable def pruningObj {N V M : Type*} [Fintype N] [Fintype V] [Fintype M]
    (A : Matrix N V ℝ) (W : Matrix V M ℝ) (S : Finset V) : ℝ :=
  asymPruningObj A A W S

theorem asymPruningObj_def {N V M : Type*} [Fintype N] [Fintype V] [Fintype M]
    (A B : Matrix N V ℝ) (W : Matrix V M ℝ) (S : Finset V) :
    asymPruningObj A B W S =
      ‖A * W‖ ^ 2 - ∑ m : M, ‖colSpanRes B S (colVec (A * W) m)‖ ^ 2 := by rfl

theorem pruningObj_def {N V M : Type*} [Fintype N] [Fintype V] [Fintype M]
    (A : Matrix N V ℝ) (W : Matrix V M ℝ) (S : Finset V) :
    pruningObj A W S = asymPruningObj A A W S := by rfl

/-- Pythagorean representation
$\tilde{F}(S) = \sum_m \|\mathrm{proj}_{\mathrm{col}(B_S)}((AW)_m)\|_2^2$. -/
theorem asymPruningObj_eq_sum_proj_sq {N V M : Type*} [Fintype N] [Fintype V] [Fintype M]
    (A B : Matrix N V ℝ) (W : Matrix V M ℝ) (S : Finset V) :
    asymPruningObj A B W S = ∑ m : M, ‖colSpanProj B S (colVec (A * W) m)‖ ^ 2 := by
  rw [asymPruningObj_def, frobenius_norm_sq_eq_sum_colVec (A * W), ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  linarith [norm_sq_eq_colSpanProj_add_colSpanRes B S (colVec (A * W) m)]

theorem pruningObj_eq_sum_proj_sq {N V M : Type*} [Fintype N] [Fintype V] [Fintype M]
    (A : Matrix N V ℝ) (W : Matrix V M ℝ) (S : Finset V) :
    pruningObj A W S = ∑ m : M, ‖colSpanProj A S (colVec (A * W) m)‖ ^ 2 :=
  asymPruningObj_eq_sum_proj_sq A A W S

/-- Asymmetric regression coefficient matrix $x^S(A) \in \mathbb{R}^{V \times V}$ whose `j`-th
column is `sparseLS B S (colVec A j)`. -/
noncomputable def asymSparseLSMatrix {N V : Type*} [Fintype N] [Fintype V]
    (A B : Matrix N V ℝ) (S : Finset V) : Matrix V V ℝ :=
  Matrix.of fun i j ↦ sparseLS B S (colVec A j) i

@[simp]
theorem asymSparseLSMatrix_apply {N V : Type*} [Fintype N] [Fintype V]
    (A B : Matrix N V ℝ) (S : Finset V) (i j : V) :
    asymSparseLSMatrix A B S i j = sparseLS B S (colVec A j) i := by rfl

/-- Symmetric regression coefficient matrix $x^S(A) \in \mathbb{R}^{V \times V}$, equal to the
standard basis column $\mathbf{1}_j$ on kept indices $j \in S$ and `sparseLS A S (colVec A j)` on
pruned indices $j \notin S$. -/
noncomputable def sparseLSMatrix {N V : Type*} [Fintype N] [Fintype V]
    (A : Matrix N V ℝ) (S : Finset V) : Matrix V V ℝ :=
  by classical exact Matrix.of fun i j ↦
    if j ∈ S then (if i = j then 1 else 0) else sparseLS A S (colVec A j) i

@[simp]
theorem sparseLSMatrix_apply {N V : Type*} [Fintype N] [Fintype V] [DecidableEq V]
    (A : Matrix N V ℝ) (S : Finset V) (i j : V) :
    sparseLSMatrix A S i j =
      if j ∈ S then (if i = j then 1 else 0) else sparseLS A S (colVec A j) i := by
  unfold sparseLSMatrix
  rw [Matrix.of_apply]
  by_cases hj : j ∈ S <;> by_cases hij : i = j <;> simp [hj, hij]

theorem colVec_sparseLSMatrix_isSparseLSMinimizer {N V : Type*} [Fintype N] [Fintype V]
    (A : Matrix N V ℝ) (S : Finset V) (j : V) :
    IsSparseLSMinimizer A S (colVec A j) (colVec (sparseLSMatrix A S) j) := by
  classical
  by_cases hj : j ∈ S
  · refine isSparseLSMinimizer_iff_proj.mpr ⟨fun i hi ↦ ?_, ?_⟩
    · have hij : i ≠ j := fun h ↦ hi (h ▸ hj)
      simp [hj, hij]
    · have heq : colVec (sparseLSMatrix A S) j = EuclideanSpace.single j 1 := by
        ext i
        rw [colVec_apply, sparseLSMatrix_apply, PiLp.single_apply]
        by_cases hij : i = j <;> simp [hj, hij]
      rw [heq, matVecLin_single, one_smul, colSpanProj_eq_self_of_mem (colVec_mem_colSubspace A hj)]
  · have heq : colVec (sparseLSMatrix A S) j = sparseLS A S (colVec A j) := by
      ext i; simp [hj]
    rw [heq]
    exact sparseLS_isSparseLSMinimizer A S (colVec A j)

/-- Asymmetric optimal reweighted matrix $\tilde{W} = x^S(A) W$. -/
noncomputable def asymOptWeights {N V M : Type*} [Fintype N] [Fintype V]
    (A B : Matrix N V ℝ) (W : Matrix V M ℝ) (S : Finset V) : Matrix V M ℝ :=
  asymSparseLSMatrix A B S * W

/-- Symmetric optimal reweighted matrix $\tilde{W} = x^S(A) W$. -/
noncomputable def optWeights {N V M : Type*} [Fintype N] [Fintype V]
    (A : Matrix N V ℝ) (W : Matrix V M ℝ) (S : Finset V) : Matrix V M ℝ :=
  sparseLSMatrix A S * W

theorem asymOptWeights_def {N V M : Type*} [Fintype N] [Fintype V]
    (A B : Matrix N V ℝ) (W : Matrix V M ℝ) (S : Finset V) :
    asymOptWeights A B W S = asymSparseLSMatrix A B S * W := by rfl

theorem optWeights_def {N V M : Type*} [Fintype N] [Fintype V]
    (A : Matrix N V ℝ) (W : Matrix V M ℝ) (S : Finset V) :
    optWeights A W S = sparseLSMatrix A S * W := by rfl

/-- Explicit weight-merging formula: kept indices $i \in S$ add
$\sum_{j \notin S} [x^S(A)]_{ij} W_{jm}$ to $W_{im}$, while pruned rows $i \notin S$ vanish. -/
theorem optWeights_eq_merge {N V M : Type*} [Fintype N] [Fintype V] [DecidableEq V]
    (A : Matrix N V ℝ) (W : Matrix V M ℝ) (S : Finset V) (i : V) (m : M) :
    optWeights A W S i m =
      if i ∈ S then
        W i m + ∑ j ∈ Finset.univ.filter (· ∉ S), sparseLSMatrix A S i j * W j m
      else 0 := by
  rw [optWeights_def, Matrix.mul_apply]
  by_cases hi : i ∈ S
  · simp only [hi, ↓reduceIte]
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ S)]
    congr 1
    have hsub : ∀ j ∈ Finset.univ.filter (· ∈ S),
        sparseLSMatrix A S i j * W j m = if j = i then W j m else 0 := by
      intro j hj
      have hjS : j ∈ S := (Finset.mem_filter.mp hj).2
      rw [sparseLSMatrix_apply]
      simp only [hjS, ↓reduceIte]
      by_cases hji : j = i
      · subst hji; simp
      · have hij : i ≠ j := Ne.symm hji
        simp [hji, hij]
    rw [Finset.sum_congr rfl hsub]
    simp [hi]
  · simp only [hi, ↓reduceIte]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    have h0 : colVec (sparseLSMatrix A S) j i = 0 :=
      (isSparseLSMinimizer_iff.mp (colVec_sparseLSMatrix_isSparseLSMinimizer A S j)).1 i hi
    rw [colVec_apply] at h0
    rw [h0, zero_mul]

/-- Each column of `colRestrict B S * asymOptWeights A B W S` equals the orthogonal projection
`colSpanProj B S (colVec (A * W) m)`. -/
theorem colVec_colRestrict_mul_asymOptWeights {N V M : Type*} [Fintype N] [Fintype V]
    (A B : Matrix N V ℝ) (W : Matrix V M ℝ) (S : Finset V) (m : M) :
    colVec (colRestrict B S * asymOptWeights A B W S) m = colSpanProj B S (colVec (A * W) m) := by
  rw [colVec_mul]
  have hsupp : vecSupp (colVec (asymOptWeights A B W S) m) ⊆ S := by
    rw [vecSupp_subset_iff]
    intro i hi
    simp only [colVec_apply, asymOptWeights_def, Matrix.mul_apply, asymSparseLSMatrix_apply]
    exact Finset.sum_eq_zero fun j _ ↦ by simp [sparseLS_apply_of_notMem B _ hi]
  rw [matVecLin_colRestrict_of_supp_subset hsupp]
  have hlin : colVec (asymOptWeights A B W S) m =
      ∑ j : V, W j m • sparseLS B S (colVec A j) := by
    ext i
    simp [asymOptWeights_def, Matrix.mul_apply, Finset.sum_apply, mul_comm]
  have haw : colVec (A * W) m = ∑ j : V, W j m • colVec A j := by
    rw [colVec_mul, matVecLin_apply_eq_sum]
    simp only [colVec_apply]
  rw [hlin, map_sum, haw, map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [map_smul, map_smul, matVecLin_sparseLS]

/-- Each column of `colRestrict A S * optWeights A W S` equals
`colSpanProj A S (colVec (A * W) m)`. -/
theorem colVec_colRestrict_mul_optWeights {N V M : Type*} [Fintype N] [Fintype V]
    (A : Matrix N V ℝ) (W : Matrix V M ℝ) (S : Finset V) (m : M) :
    colVec (colRestrict A S * optWeights A W S) m = colSpanProj A S (colVec (A * W) m) := by
  rw [colVec_mul]
  have hsupp : vecSupp (colVec (optWeights A W S) m) ⊆ S := by
    rw [vecSupp_subset_iff]
    intro i hi
    simp only [colVec_apply, optWeights_def, Matrix.mul_apply]
    exact Finset.sum_eq_zero fun j _ ↦ by
      have h0 :=
        (isSparseLSMinimizer_iff.mp (colVec_sparseLSMatrix_isSparseLSMinimizer A S j)).1 i hi
      rw [colVec_apply] at h0
      rw [h0, zero_mul]
  rw [matVecLin_colRestrict_of_supp_subset hsupp]
  have hlin : colVec (optWeights A W S) m =
      ∑ j : V, W j m • colVec (sparseLSMatrix A S) j := by
    ext i
    simp [optWeights_def, Matrix.mul_apply, Finset.sum_apply, mul_comm]
  have haw : colVec (A * W) m = ∑ j : V, W j m • colVec A j := by
    rw [colVec_mul, matVecLin_apply_eq_sum]
    simp only [colVec_apply]
  rw [hlin, map_sum, haw, map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [map_smul, map_smul,
    (isSparseLSMinimizer_iff_proj.mp (colVec_sparseLSMatrix_isSparseLSMinimizer A S j)).2]

/-- Global optimality of `asymOptWeights` over all matrices `Wtilde : Matrix V M ℝ`. -/
theorem norm_sq_sub_asymOptWeights_le {N V M : Type*} [Fintype N] [Fintype V] [Fintype M]
    (A B : Matrix N V ℝ) (W Wtilde : Matrix V M ℝ) (S : Finset V) :
    ‖A * W - colRestrict B S * asymOptWeights A B W S‖ ^ 2 ≤
      ‖A * W - colRestrict B S * Wtilde‖ ^ 2 := by
  rw [frobenius_norm_sq_eq_sum_colVec, frobenius_norm_sq_eq_sum_colVec]
  refine Finset.sum_le_sum fun m _ ↦ ?_
  rw [colVec_sub, colVec_sub, colVec_colRestrict_mul_asymOptWeights, colVec_mul (colRestrict B S),
    matVecLin_colRestrict]
  have hmin := (isSparseLSMinimizer_iff.mp
    (sparseLS_isSparseLSMinimizer B S (colVec (A * W) m))).2
    (euclidRestrict S (colVec Wtilde m))
    (vecSupp_subset_iff.mp (vecSupp_euclidRestrict_subset S _))
  rwa [matVecLin_sparseLS] at hmin

/-- Global optimality of `optWeights` over all matrices `Wtilde : Matrix V M ℝ`. -/
theorem norm_sq_sub_optWeights_le {N V M : Type*} [Fintype N] [Fintype V] [Fintype M]
    (A : Matrix N V ℝ) (W Wtilde : Matrix V M ℝ) (S : Finset V) :
    ‖A * W - colRestrict A S * optWeights A W S‖ ^ 2 ≤
      ‖A * W - colRestrict A S * Wtilde‖ ^ 2 := by
  rw [frobenius_norm_sq_eq_sum_colVec, frobenius_norm_sq_eq_sum_colVec]
  refine Finset.sum_le_sum fun m _ ↦ ?_
  rw [colVec_sub, colVec_sub, colVec_colRestrict_mul_optWeights, colVec_mul (colRestrict A S),
    matVecLin_colRestrict]
  have hmin := (isSparseLSMinimizer_iff.mp
    (sparseLS_isSparseLSMinimizer A S (colVec (A * W) m))).2
    (euclidRestrict S (colVec Wtilde m))
    (vecSupp_subset_iff.mp (vecSupp_euclidRestrict_subset S _))
  rwa [matVecLin_sparseLS] at hmin

/-- Exact matrix-infimum identity
$\tilde{F}(S) = \|A W\|_F^2 - \inf_{\tilde{W}} \|A W - B_S \tilde{W}\|_F^2$. -/
theorem asymPruningObj_eq_sub_sInf {N V M : Type*} [Fintype N] [Fintype V] [Fintype M]
    (A B : Matrix N V ℝ) (W : Matrix V M ℝ) (S : Finset V) :
    asymPruningObj A B W S =
      ‖A * W‖ ^ 2 -
        sInf ((fun Wtilde : Matrix V M ℝ ↦ ‖A * W - colRestrict B S * Wtilde‖ ^ 2) ''
          Set.univ) := by
  let g : Matrix V M ℝ → ℝ := fun Wtilde ↦ ‖A * W - colRestrict B S * Wtilde‖ ^ 2
  have heq_opt : g (asymOptWeights A B W S) =
      ∑ m : M, ‖colSpanRes B S (colVec (A * W) m)‖ ^ 2 := by
    dsimp [g]
    rw [frobenius_norm_sq_eq_sum_colVec]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [colVec_sub, colVec_colRestrict_mul_asymOptWeights, colSpanRes_def]
  have hsInf : sInf (g '' Set.univ) = g (asymOptWeights A B W S) := by
    apply le_antisymm
    · exact csInf_le ⟨0, fun _ ⟨_, _, heq⟩ ↦ heq ▸ sq_nonneg _⟩
        ⟨asymOptWeights A B W S, Set.mem_univ _, rfl⟩
    · exact le_csInf ⟨g 0, ⟨0, Set.mem_univ _, rfl⟩⟩
        fun _ ⟨Wtilde, _, heq⟩ ↦ heq ▸ norm_sq_sub_asymOptWeights_le A B W Wtilde S
  change asymPruningObj A B W S = ‖A * W‖ ^ 2 - sInf (g '' Set.univ)
  rw [asymPruningObj_def, hsInf, heq_opt]

/-- Exact matrix-infimum identity
$F(S) = \|A W\|_F^2 - \inf_{\tilde{W}} \|A W - A_S \tilde{W}\|_F^2$. -/
theorem pruningObj_eq_sub_sInf {N V M : Type*} [Fintype N] [Fintype V] [Fintype M]
    (A : Matrix N V ℝ) (W : Matrix V M ℝ) (S : Finset V) :
    pruningObj A W S =
      ‖A * W‖ ^ 2 -
        sInf ((fun Wtilde : Matrix V M ℝ ↦ ‖A * W - colRestrict A S * Wtilde‖ ^ 2) ''
          Set.univ) :=
  asymPruningObj_eq_sub_sInf A A W S

theorem norm_sq_sub_asymOptWeights_eq {N V M : Type*} [Fintype N] [Fintype V] [Fintype M]
    (A B : Matrix N V ℝ) (W : Matrix V M ℝ) (S : Finset V) :
    ‖A * W - colRestrict B S * asymOptWeights A B W S‖ ^ 2 =
      ‖A * W‖ ^ 2 - asymPruningObj A B W S := by
  rw [asymPruningObj_def, frobenius_norm_sq_eq_sum_colVec (A * W - _)]
  have hsum : ∑ m : M, ‖colVec (A * W - colRestrict B S * asymOptWeights A B W S) m‖ ^ 2 =
      ∑ m : M, ‖colSpanRes B S (colVec (A * W) m)‖ ^ 2 :=
    Finset.sum_congr rfl fun m _ ↦ by
      rw [colVec_sub, colVec_colRestrict_mul_asymOptWeights, colSpanRes_def]
  linarith

theorem norm_sq_sub_optWeights_eq {N V M : Type*} [Fintype N] [Fintype V] [Fintype M]
    (A : Matrix N V ℝ) (W : Matrix V M ℝ) (S : Finset V) :
    ‖A * W - colRestrict A S * optWeights A W S‖ ^ 2 =
      ‖A * W‖ ^ 2 - pruningObj A W S := by
  rw [pruningObj_def, frobenius_norm_sq_eq_sum_colVec (A * W - _), asymPruningObj_def]
  have hsum : ∑ m : M, ‖colVec (A * W - colRestrict A S * optWeights A W S) m‖ ^ 2 =
      ∑ m : M, ‖colSpanRes A S (colVec (A * W) m)‖ ^ 2 :=
    Finset.sum_congr rfl fun m _ ↦ by
      rw [colVec_sub, colVec_colRestrict_mul_optWeights, colSpanRes_def]
  linarith

/-- Complementary identity between minimum squared reweighting error and $F(S)$. -/
theorem sInf_reweighted_error_eq_sub_pruningObj {N V M : Type*} [Fintype N] [Fintype V]
    [Fintype M] (A : Matrix N V ℝ) (W : Matrix V M ℝ) (S : Finset V) :
    sInf ((fun Wtilde : Matrix V M ℝ ↦ ‖A * W - colRestrict A S * Wtilde‖ ^ 2) '' Set.univ) =
      ‖A * W‖ ^ 2 - pruningObj A W S := by
  linarith [pruningObj_eq_sub_sInf A W S]

@[simp]
theorem asymPruningObj_empty {N V M : Type*} [Fintype N] [Fintype V] [Fintype M]
    (A B : Matrix N V ℝ) (W : Matrix V M ℝ) :
    asymPruningObj A B W ∅ = 0 := by
  simp [asymPruningObj_eq_sum_proj_sq]

@[simp]
theorem pruningObj_empty {N V M : Type*} [Fintype N] [Fintype V] [Fintype M]
    (A : Matrix N V ℝ) (W : Matrix V M ℝ) :
    pruningObj A W ∅ = 0 :=
  asymPruningObj_empty A A W

@[simp]
theorem pruningObj_univ {N V M : Type*} [Fintype N] [Fintype V] [Fintype M]
    (A : Matrix N V ℝ) (W : Matrix V M ℝ) :
    pruningObj A W Finset.univ = ‖A * W‖ ^ 2 := by
  rw [pruningObj_def, asymPruningObj_def]
  have hres0 : ∀ m : M, colSpanRes A Finset.univ (colVec (A * W) m) = 0 := fun m ↦ by
    refine colSpanRes_of_mem (mem_colSubspace_iff.mpr ⟨colVec W m,
      fun _ hj ↦ False.elim (hj (Finset.mem_univ _)), ?_⟩)
    exact (colVec_mul A W m).symm
  simp [hres0]

theorem asymPruningObj_univ {N V M : Type*} [Fintype N] [Fintype V] [Fintype M]
    (A B : Matrix N V ℝ) (W : Matrix V M ℝ) :
    asymPruningObj A B W Finset.univ =
      ‖A * W‖ ^ 2 - sInf ((fun Wtilde : Matrix V M ℝ ↦ ‖A * W - B * Wtilde‖ ^ 2) '' Set.univ) := by
  simpa [colRestrict_univ] using asymPruningObj_eq_sub_sInf A B W Finset.univ

theorem monotone_asymPruningObj {N V M : Type*} [Fintype N] [Fintype V] [Fintype M]
    (A B : Matrix N V ℝ) (W : Matrix V M ℝ) :
    Monotone (asymPruningObj A B W) := by
  intro S T hST
  rw [asymPruningObj_def, asymPruningObj_def]
  refine sub_le_sub_left (Finset.sum_le_sum fun m _ ↦ ?_) _
  exact pow_le_pow_left₀ (norm_nonneg _) (norm_colSpanRes_anti B hST (colVec (A * W) m)) 2

theorem monotone_pruningObj {N V M : Type*} [Fintype N] [Fintype V] [Fintype M]
    (A : Matrix N V ℝ) (W : Matrix V M ℝ) :
    Monotone (pruningObj A W) :=
  monotone_asymPruningObj A A W

theorem asymPruningObj_nonneg {N V M : Type*} [Fintype N] [Fintype V] [Fintype M]
    (A B : Matrix N V ℝ) (W : Matrix V M ℝ) (S : Finset V) :
    0 ≤ asymPruningObj A B W S := by
  rw [asymPruningObj_eq_sum_proj_sq]
  exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

theorem pruningObj_nonneg {N V M : Type*} [Fintype N] [Fintype V] [Fintype M]
    (A : Matrix N V ℝ) (W : Matrix V M ℝ) (S : Finset V) :
    0 ≤ pruningObj A W S :=
  asymPruningObj_nonneg A A W S

/-! ### 2. Channel / Regular-Region Mapping, Weak Submodularity, Greedy, and Budget Selection -/

/-- Set map $M : 2^V \to 2^{V'}$ sending each subset of channels or regular regions `S` to the
union of its column blocks `block c`. -/
def channelMap {V V' : Type*} [DecidableEq V'] (block : V → Finset V') (S : Finset V) :
    Finset V' :=
  S.biUnion block

theorem channelMap_def {V V' : Type*} [DecidableEq V'] (block : V → Finset V') (S : Finset V) :
    channelMap block S = S.biUnion block := by rfl

@[simp]
theorem mem_channelMap_iff {V V' : Type*} [DecidableEq V'] {block : V → Finset V'} {S : Finset V}
    {x : V'} :
    x ∈ channelMap block S ↔ ∃ c ∈ S, x ∈ block c := by
  rw [channelMap_def, Finset.mem_biUnion]

@[simp]
theorem channelMap_empty {V V' : Type*} [DecidableEq V'] (block : V → Finset V') :
    channelMap block ∅ = ∅ := by rfl

@[simp]
theorem channelMap_singleton {V V' : Type*} [DecidableEq V'] (block : V → Finset V') (c : V) :
    channelMap block {c} = block c := by
  unfold channelMap
  exact Finset.singleton_biUnion

theorem channelMap_insert {V V' : Type*} [DecidableEq V] [DecidableEq V'] (block : V → Finset V')
    (c : V) (S : Finset V) :
    channelMap block (insert c S) = block c ∪ channelMap block S := by
  ext x
  simp [or_and_right, exists_or]

theorem channelMap_union {V V' : Type*} [DecidableEq V] [DecidableEq V'] (block : V → Finset V')
    (S T : Finset V) :
    channelMap block (S ∪ T) = channelMap block S ∪ channelMap block T := by
  ext x
  simp [or_and_right, exists_or]

theorem channelMap_mono {V V' : Type*} [DecidableEq V'] (block : V → Finset V') :
    Monotone (channelMap block) := by
  intro S T hST
  unfold channelMap
  exact Finset.biUnion_subset_biUnion_of_subset_left block hST

theorem disjoint_channelMap {V V' : Type*} [DecidableEq V'] {block : V → Finset V'}
    (hdisj : (Set.univ : Set V).PairwiseDisjoint block) {S T : Finset V} (hST : Disjoint S T) :
    Disjoint (channelMap block S) (channelMap block T) := by
  rw [Finset.disjoint_left]
  intro x hxS hxT
  rcases mem_channelMap_iff.mp hxS with ⟨c₁, hc₁, hxc₁⟩
  rcases mem_channelMap_iff.mp hxT with ⟨c₂, hc₂, hxc₂⟩
  have hne : c₁ ≠ c₂ := fun h ↦ Finset.disjoint_left.mp hST hc₁ (h ▸ hc₂)
  exact Finset.disjoint_left.mp (hdisj (Set.mem_univ _) (Set.mem_univ _) hne) hxc₁ hxc₂

theorem card_channelMap_of_pairwiseDisjoint {V V' : Type*} [DecidableEq V']
    {block : V → Finset V'} (hdisj : (Set.univ : Set V).PairwiseDisjoint block) (S : Finset V) :
    (channelMap block S).card = ∑ c ∈ S, (block c).card := by
  rw [channelMap_def, Finset.card_biUnion]
  intro c₁ _ c₂ _ hne
  exact hdisj (Set.mem_univ _) (Set.mem_univ _) hne

/-- Symmetric channel pruning objective $G(S) = F(M(S))$. -/
noncomputable def channelObj {N V V' M : Type*} [Fintype N] [Fintype V'] [DecidableEq V']
    [Fintype M] (A : Matrix N V' ℝ) (W : Matrix V' M ℝ) (block : V → Finset V')
    (S : Finset V) : ℝ :=
  pruningObj A W (channelMap block S)

/-- Asymmetric channel pruning objective $\tilde{G}(S) = \tilde{F}(M(S))$. -/
noncomputable def asymChannelObj {N V V' M : Type*} [Fintype N] [Fintype V'] [DecidableEq V']
    [Fintype M] (A B : Matrix N V' ℝ) (W : Matrix V' M ℝ) (block : V → Finset V')
    (S : Finset V) : ℝ :=
  asymPruningObj A B W (channelMap block S)

theorem channelObj_def {N V V' M : Type*} [Fintype N] [Fintype V'] [DecidableEq V'] [Fintype M]
    (A : Matrix N V' ℝ) (W : Matrix V' M ℝ) (block : V → Finset V') (S : Finset V) :
    channelObj A W block S = pruningObj A W (channelMap block S) := by rfl

theorem asymChannelObj_def {N V V' M : Type*} [Fintype N] [Fintype V'] [DecidableEq V']
    [Fintype M] (A B : Matrix N V' ℝ) (W : Matrix V' M ℝ) (block : V → Finset V')
    (S : Finset V) :
    asymChannelObj A B W block S = asymPruningObj A B W (channelMap block S) := by rfl

@[simp]
theorem channelObj_empty {N V V' M : Type*} [Fintype N] [Fintype V'] [DecidableEq V']
    [Fintype M] (A : Matrix N V' ℝ) (W : Matrix V' M ℝ) (block : V → Finset V') :
    channelObj A W block ∅ = 0 := by simp [channelObj]

@[simp]
theorem asymChannelObj_empty {N V V' M : Type*} [Fintype N] [Fintype V'] [DecidableEq V']
    [Fintype M] (A B : Matrix N V' ℝ) (W : Matrix V' M ℝ) (block : V → Finset V') :
    asymChannelObj A B W block ∅ = 0 := by simp [asymChannelObj]

theorem monotone_channelObj {N V V' M : Type*} [Fintype N] [Fintype V'] [DecidableEq V']
    [Fintype M] (A : Matrix N V' ℝ) (W : Matrix V' M ℝ) (block : V → Finset V') :
    Monotone (channelObj A W block) :=
  (monotone_pruningObj A W).comp (channelMap_mono block)

theorem monotone_asymChannelObj {N V V' M : Type*} [Fintype N] [Fintype V'] [DecidableEq V']
    [Fintype M] (A B : Matrix N V' ℝ) (W : Matrix V' M ℝ) (block : V → Finset V') :
    Monotone (asymChannelObj A B W block) :=
  (monotone_asymPruningObj A B W).comp (channelMap_mono block)

/-- Canonical CNN patch-channel block mapping each channel `c : V` to its `rh × rw` filter-patch
columns in `V × Fin rh × Fin rw`. -/
def cnnChannelBlock {V : Type*} (rh rw : ℕ) (c : V) : Finset (V × Fin rh × Fin rw) :=
  ({c} : Finset V) ×ˢ (Finset.univ : Finset (Fin rh × Fin rw))

@[simp]
theorem mem_cnnChannelBlock_iff {V : Type*} {rh rw : ℕ} {c : V} {q : V × Fin rh × Fin rw} :
    q ∈ cnnChannelBlock rh rw c ↔ q.1 = c := by
  rcases q with ⟨c', a, b⟩
  simp [cnnChannelBlock, eq_comm]

theorem pairwiseDisjoint_cnnChannelBlock {V : Type*} (rh rw : ℕ) :
    (Set.univ : Set V).PairwiseDisjoint (cnnChannelBlock rh rw) := by
  classical
  intro c₁ _ c₂ _ hne
  change Disjoint (cnnChannelBlock rh rw c₁) (cnnChannelBlock rh rw c₂)
  rw [Finset.disjoint_left]
  intro p hp₁ hp₂
  exact hne ((mem_cnnChannelBlock_iff.mp hp₁).symm.trans (mem_cnnChannelBlock_iff.mp hp₂))

@[simp]
theorem card_cnnChannelBlock {V : Type*} (rh rw : ℕ) (c : V) :
    (cnnChannelBlock rh rw c).card = rh * rw := by
  simp [cnnChannelBlock]

/-- Unfolding 4D CNN patch activations $X \in \mathbb{R}^{N \times V \times r_h \times r_w}$
into $A \in \mathbb{R}^{N \times (V \times r_h \times r_w)}$. -/
def unfoldActivations {N V : Type*} {rh rw : ℕ} (X : N → V → Fin rh → Fin rw → ℝ) :
    Matrix N (V × Fin rh × Fin rw) ℝ :=
  Matrix.of fun p q ↦ X p q.1 q.2.1 q.2.2

@[simp]
theorem unfoldActivations_apply {N V : Type*} {rh rw : ℕ} (X : N → V → Fin rh → Fin rw → ℝ)
    (p : N) (q : V × Fin rh × Fin rw) :
    unfoldActivations X p q = X p q.1 q.2.1 q.2.2 := by rfl

/-- Unfolding 4D CNN filter weights
$F \in \mathbb{R}^{M \times V \times r_h \times r_w}$ into
$W \in \mathbb{R}^{(V \times r_h \times r_w) \times M}$. -/
def unfoldFilters {V M : Type*} {rh rw : ℕ} (Flt : M → V → Fin rh → Fin rw → ℝ) :
    Matrix (V × Fin rh × Fin rw) M ℝ :=
  Matrix.of fun q m ↦ Flt m q.1 q.2.1 q.2.2

@[simp]
theorem unfoldFilters_apply {V M : Type*} {rh rw : ℕ} (Flt : M → V → Fin rh → Fin rw → ℝ)
    (q : V × Fin rh × Fin rw) (m : M) :
    unfoldFilters Flt q m = Flt m q.1 q.2.1 q.2.2 := by rfl

/-- A set function `F : Finset E → ℝ` is `γ`-weakly submodular with respect to `U` and `k` if
`γ > 0` and `γ * (F (S ∪ L) - F L) ≤ ∑ i ∈ S, (F (insert i L) - F L)` for all disjoint `L, S` with
`L ⊆ U` and `S.card ≤ k`. -/
def IsWeaklySubmodular {E : Type*} [DecidableEq E] (F : Finset E → ℝ) (U : Finset E) (k : ℕ)
    (γ : ℝ) : Prop :=
  0 < γ ∧ ∀ L S : Finset E, L ⊆ U → S.card ≤ k → Disjoint L S →
    γ * contractSetFn F L S ≤ ∑ i ∈ S, marginalReturn F i L

@[simp]
theorem isWeaklySubmodular_iff {E : Type*} [DecidableEq E] {F : Finset E → ℝ} {U : Finset E}
    {k : ℕ} {γ : ℝ} :
    IsWeaklySubmodular F U k γ ↔
      0 < γ ∧ ∀ L S : Finset E, L ⊆ U → S.card ≤ k → Disjoint L S →
        γ * contractSetFn F L S ≤ ∑ i ∈ S, marginalReturn F i L := by rfl

/-- Bridge between `IsWeaklySubmodular` and the canonical `submodularityRatio` from
`PaperLib.Optimization.SubmodularityRatio.Basic`. -/
theorem isWeaklySubmodular_submodularityRatio {E : Type*} [Fintype E] [DecidableEq E]
    {F : Finset E → ℝ} (hF : Monotone F) {U : Finset E} {k : ℕ}
    (hpos : 0 < submodularityRatio F U k) :
    IsWeaklySubmodular F U k (submodularityRatio F U k) :=
  ⟨hpos, fun _ _ hLU hSk hLS ↦ hF.submodularityRatio_mul_contractSetFn_le hLU hSk hLS⟩

theorem IsWeaklySubmodular.le_submodularityRatio {E : Type*} [Fintype E] [DecidableEq E]
    {F : Finset E → ℝ} (hF : Monotone F) {U : Finset E} {k : ℕ} {γ : ℝ}
    (hγ : IsWeaklySubmodular F U k γ)
    (hne : (activeSubmodularPairs F U k).Nonempty) :
    γ ≤ submodularityRatio F U k := by
  refine (le_submodularityRatio_iff_of_nonempty hne).mpr fun L S hLU hSk hLS hne0 ↦ ?_
  have hpos : 0 < contractSetFn F L S := by
    refine lt_of_le_of_ne ?_ (Ne.symm hne0)
    rw [contractSetFn_def]
    exact sub_nonneg.mpr (hF Finset.subset_union_right)
  exact (le_div_iff₀ hpos).mpr (hγ.2 L S hLU hSk hLS)

/-- `k`-step greedy subset selection over the ground set `Finset.univ`, defined via canonical
`greedyPoolSet`. -/
noncomputable def greedyPrune {E : Type*} [Fintype E] [DecidableEq E] (F : Finset E → ℝ)
    (k : ℕ) : Finset E :=
  greedyPoolSet (fun i S ↦ F (insert i S)) Finset.univ k

theorem greedyPrune_def {E : Type*} [Fintype E] [DecidableEq E] (F : Finset E → ℝ) (k : ℕ) :
    greedyPrune F k = greedyPoolSet (fun i S ↦ F (insert i S)) Finset.univ k := by rfl

@[simp]
theorem greedyPrune_zero {E : Type*} [Fintype E] [DecidableEq E] (F : Finset E → ℝ) :
    greedyPrune F 0 = ∅ := by
  rw [greedyPrune_def, greedyPoolSet_zero]

theorem card_greedyPrune_le {E : Type*} [Fintype E] [DecidableEq E] (F : Finset E → ℝ) (k : ℕ) :
    (greedyPrune F k).card ≤ k :=
  card_greedyPoolSet_le _ Finset.univ k

/-- Das–Kempe / Elenberg et al. greedy weak-submodular guarantee:
$F(\hat{S}) \ge (1 - e^{-\gamma_{\hat{S}, k}}) F(T)$ for every subset $T$ with $|T| \le k$. -/
theorem greedy_weaklySubmodular_approx {E : Type*} [Fintype E] [DecidableEq E]
    {F : Finset E → ℝ} (h0 : 0 ≤ F ∅) (hm : Monotone F) {k : ℕ} (hk : 1 ≤ k)
    {T : Finset E} (hTk : T.card ≤ k) :
    (1 - Real.exp (- submodularityRatio F (greedyPrune F k) k)) * F T ≤ F (greedyPrune F k) := by
  let score : E → Finset E → ℝ := fun i S ↦ F (insert i S)
  let S_hat := greedyPrune F k
  let seq := greedyPoolSeq score Finset.univ
  let A : ℕ → ℝ := fun i ↦ F (seq (i + 1)) - F (seq i)
  let γ := submodularityRatio F S_hat k
  have hS_hat_eq : S_hat = greedyPoolSet score Finset.univ k := greedyPrune_def F k
  have hP : 0 ≤ F T - F ∅ := sub_nonneg.mpr (hm (Finset.empty_subset T))
  have hγ0 : 0 ≤ γ := hm.submodularityRatio_nonneg S_hat k
  have hγk : γ ≤ k := (submodularityRatio_le_one F S_hat hk).trans (by exact_mod_cast hk)
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by omega))
  have hsum_seq : ∀ i : ℕ, ∑ j ∈ Finset.range i, A j = F (seq i) - F ∅ := fun i ↦ by
    induction i with
    | zero => simp [seq]
    | succ m ih =>
      rw [Finset.sum_range_succ, ih]
      dsimp [A]
      ring
  have hstep : ∀ i < k, γ / k * ((F T - F ∅) - ∑ j ∈ Finset.range i, A j) ≤ A i := by
    intro i hi
    rw [hsum_seq i]
    have hAi_nonneg : 0 ≤ A i :=
      sub_nonneg.mpr (hm (subset_greedyPoolStep score Finset.univ (seq i)))
    have hrem_eq : (F T - F ∅) - (F (seq i) - F ∅) = F T - F (seq i) := by ring
    rw [hrem_eq]
    by_cases hrem : F T - F (seq i) ≤ 0
    · exact (mul_nonpos_of_nonneg_of_nonpos (div_nonneg hγ0 hk_pos.le) hrem).trans hAi_nonneg
    · push Not at hrem
      let Ri := T \ seq i
      have hRi_ne : Ri.Nonempty := by
        rw [Finset.nonempty_iff_ne_empty]
        intro hRi0
        linarith [hm (Finset.sdiff_eq_empty_iff_subset.mp hRi0)]
      have hU_ne : (Finset.univ : Finset E).Nonempty := hRi_ne.mono (Finset.subset_univ Ri)
      obtain ⟨m, _, hm_eq, hm_max⟩ :=
        exists_mem_greedyPoolStep (score := score) (S := seq i) hU_ne
      have hseq_sub : seq i ⊆ S_hat := by
        rw [hS_hat_eq]
        exact greedyPoolSeq_mono score Finset.univ (Nat.le_of_lt hi)
      have hRi_card : Ri.card ≤ k := (Finset.card_le_card Finset.sdiff_subset).trans hTk
      have hdisj : Disjoint (seq i) Ri := Finset.disjoint_sdiff
      have hmul := hm.submodularityRatio_mul_contractSetFn_le hseq_sub hRi_card hdisj
      have hT_le : F T - F (seq i) ≤ contractSetFn F (seq i) Ri := by
        rw [contractSetFn_def]
        have hsubT : T ⊆ Ri ∪ seq i := by
          intro x hx
          by_cases hx_seq : x ∈ seq i
          · exact Finset.mem_union_right _ hx_seq
          · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hx, hx_seq⟩)
        linarith [hm hsubT]
      have hsum_le : ∑ x ∈ Ri, marginalReturn F x (seq i) ≤ (k : ℝ) * A i := by
        have hterm : ∀ x ∈ Ri, marginalReturn F x (seq i) ≤ A i := by
          intro x _
          have hsc := hm_max x (Finset.mem_univ x)
          dsimp [A, seq]
          rw [greedyPoolSeq_succ, hm_eq, marginalReturn_def]
          exact sub_le_sub_right hsc (F (seq i))
        calc ∑ x ∈ Ri, marginalReturn F x (seq i)
            ≤ ∑ _x ∈ Ri, A i := Finset.sum_le_sum hterm
          _ = (Ri.card : ℝ) * A i := by rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ (k : ℝ) * A i :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast hRi_card) hAi_nonneg
      have hmain : γ * (F T - F (seq i)) ≤ (k : ℝ) * A i := by
        calc γ * (F T - F (seq i))
            ≤ γ * contractSetFn F (seq i) Ri := mul_le_mul_of_nonneg_left hT_le hγ0
          _ ≤ ∑ x ∈ Ri, marginalReturn F x (seq i) := hmul
          _ ≤ (k : ℝ) * A i := hsum_le
      rw [div_mul_eq_mul_div, div_le_iff₀ hk_pos]
      linarith
  have hbound := (greedy_approx_of_step_gain hk hP hγk hstep).2
  have htot : ∑ j ∈ Finset.range k, A j = F S_hat - F ∅ := by
    rw [hS_hat_eq, greedyPoolSet_def]
    exact hsum_seq k
  rw [htot] at hbound
  linarith [mul_nonneg (Real.exp_pos (-γ)).le h0]

/-- Nemhauser–Wolsey–Fisher `(1 - 1 / e)` guarantee for non-negative monotone submodular set
functions. -/
theorem greedy_submodular_approx {E : Type*} [Fintype E] [DecidableEq E]
    {F : Finset E → ℝ} (h0 : 0 ≤ F ∅) (hm : Monotone F) (hsub : TauCeti.IsSubmodular F)
    {k : ℕ} (hk : 1 ≤ k) {T : Finset E} (hTk : T.card ≤ k) :
    (1 - Real.exp (-1)) * F T ≤ F (greedyPrune F k) := by
  have h1 : submodularityRatio F (greedyPrune F k) k = 1 :=
    hm.submodularityRatio_eq_one_of_isSubmodular hsub (greedyPrune F k) hk
  simpa [h1] using greedy_weaklySubmodular_approx h0 hm hk hTk

/-- Feasible per-layer budget tuple `(k, τ)` satisfying per-layer accuracy bound
`P ℓ (k ℓ) ≥ Porig - τ` and global compressed size `C k ≤ Corig / c`. -/
def IsFeasibleBudget {L : ℕ} (allowed : Fin L → Finset ℕ) (P : Fin L → ℕ → ℝ) (Porig : ℝ)
    (C : (Fin L → ℕ) → ℝ) (Corig c : ℝ) (k : Fin L → ℕ) (τ : ℝ) : Prop :=
  (∀ ℓ, k ℓ ∈ allowed ℓ) ∧ (∀ ℓ, Porig - τ ≤ P ℓ (k ℓ)) ∧ C k ≤ Corig / c

@[simp]
theorem isFeasibleBudget_iff {L : ℕ} {allowed : Fin L → Finset ℕ} {P : Fin L → ℕ → ℝ} {Porig : ℝ}
    {C : (Fin L → ℕ) → ℝ} {Corig c : ℝ} {k : Fin L → ℕ} {τ : ℝ} :
    IsFeasibleBudget allowed P Porig C Corig c k τ ↔
      (∀ ℓ, k ℓ ∈ allowed ℓ) ∧ (∀ ℓ, Porig - τ ≤ P ℓ (k ℓ)) ∧ C k ≤ Corig / c := by rfl

/-- Optimal per-layer budget allocation `(k, τ)` minimizing worst-case per-layer accuracy drop `τ`
subject to global model compression. -/
def IsOptimalBudgetAllocation {L : ℕ} (allowed : Fin L → Finset ℕ) (P : Fin L → ℕ → ℝ)
    (Porig : ℝ) (C : (Fin L → ℕ) → ℝ) (Corig c : ℝ) (k : Fin L → ℕ) (τ : ℝ) : Prop :=
  IsFeasibleBudget allowed P Porig C Corig c k τ ∧
    ∀ (k' : Fin L → ℕ) (τ' : ℝ), IsFeasibleBudget allowed P Porig C Corig c k' τ' → τ ≤ τ'

@[simp]
theorem isOptimalBudgetAllocation_iff {L : ℕ} {allowed : Fin L → Finset ℕ} {P : Fin L → ℕ → ℝ}
    {Porig : ℝ} {C : (Fin L → ℕ) → ℝ} {Corig c : ℝ} {k : Fin L → ℕ} {τ : ℝ} :
    IsOptimalBudgetAllocation allowed P Porig C Corig c k τ ↔
      IsFeasibleBudget allowed P Porig C Corig c k τ ∧
        ∀ (k' : Fin L → ℕ) (τ' : ℝ), IsFeasibleBudget allowed P Porig C Corig c k' τ' → τ ≤ τ' :=
  by rfl

/-- Monotonicity of threshold feasibility in `τ`, justifying binary search over `τ`. -/
theorem exists_feasibleBudget_mono_threshold {L : ℕ} (allowed : Fin L → Finset ℕ)
    (P : Fin L → ℕ → ℝ) (Porig : ℝ) (C : (Fin L → ℕ) → ℝ) (Corig c : ℝ)
    {τ₁ τ₂ : ℝ} (hτ : τ₁ ≤ τ₂) :
    (∃ k, IsFeasibleBudget allowed P Porig C Corig c k τ₁) →
      ∃ k, IsFeasibleBudget allowed P Porig C Corig c k τ₂ := by
  rintro ⟨k, hk_mem, hk_acc, hk_size⟩
  exact ⟨k, hk_mem, fun ℓ ↦ (sub_le_sub_left hτ Porig).trans (hk_acc ℓ), hk_size⟩

end Papers.arxiv_2203_04940
