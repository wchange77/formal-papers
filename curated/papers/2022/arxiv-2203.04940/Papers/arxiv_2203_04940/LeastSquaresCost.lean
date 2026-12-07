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

public import Papers.arxiv_2203_04940.PruningObjectives

/-!
# Rank-One and Block Least-Squares Updates and Greedy Computational Cost

One-dimensional and block residual orthogonal projections, incremental sparse least-squares
minimizer updates, rank-one and block marginal-gain representations for symmetric, asymmetric,
and channel pruning objectives, and explicit greedy arithmetic operation-count bounds for
`arXiv:2203.04940v1` under standard Lean axioms:

* **Rank-one and block residual projections**: scalar regression optimality `IsScalarLSMinimizer`,
  canonical coefficient `scalarLS`, rank-one projection `resVecProj`, residual column matrix
  `colSpanResMatrix`, block least-squares optimality `IsBlockLSMinimizer`, canonical block
  minimizer `blockResLS`, block residual projection `blockResProj`, and zero-extension coordinate
  embedding `coordEmbed`.
* **Incremental sparse least-squares updates**: singleton update `isSparseLSMinimizer_insert` and
  `colSpanProj_insert`, block update `isSparseLSMinimizer_union` and `colSpanProj_union`, residual
  recurrences `colSpanRes_insert` and `colSpanRes_union`, and sparse eigenvalue residual lower
  bound `sparseMinEigSq_le_norm_sq_colSpanRes_colVec`.
* **Asymmetric, symmetric, and channel marginal returns**: residual projection matrices
  `resProjMatrix` and `blockResProjMatrix`, asymmetric marginal and contraction identities
  `marginalReturn_asymPruningObj`, `marginalReturn_asymPruningObj_eq_factored`,
  `marginalReturn_asymPruningObj_eq_norm_sq_unit`, and `contractSetFn_asymPruningObj`, kept-column
  orthogonality `resVecProj_colSpanRes_colVec_of_mem` and `blockResProj_colVec_of_mem`, symmetric
  marginal and contraction identities `marginalReturn_pruningObj` and `contractSetFn_pruningObj`,
  and channel block marginal identities `marginalReturn_asymChannelObj` and
  `marginalReturn_channelObj`.
* **Greedy state-update and computational cost bounds**: incremental objective and coefficient
  state updates `asymPruningObj_insert`, `pruningObj_insert`, and `sparseLS_insert_step`, sparse
  row-support formulas `optWeights_apply_ite` and `asymOptWeights_apply_ite`, and explicit scalar
  floating-point operation counts `greedyMarginalFlops`, `greedyTotalFlops`, and `reweightFlops`
  with polynomial upper bounds `greedyTotalFlops_le` and `reweightFlops_le`.

## Main declarations

* `Papers.arxiv_2203_04940.IsScalarLSMinimizer`, `Papers.arxiv_2203_04940.scalarLS`,
  `Papers.arxiv_2203_04940.resVecProj`, `Papers.arxiv_2203_04940.colSpanResMatrix`,
  `Papers.arxiv_2203_04940.IsBlockLSMinimizer`, `Papers.arxiv_2203_04940.blockResLS`,
  `Papers.arxiv_2203_04940.blockResProj`, `Papers.arxiv_2203_04940.coordEmbed`
* `Papers.arxiv_2203_04940.isSparseLSMinimizer_insert`,
  `Papers.arxiv_2203_04940.colSpanProj_insert`,
  `Papers.arxiv_2203_04940.isSparseLSMinimizer_union`,
  `Papers.arxiv_2203_04940.colSpanProj_union`
* `Papers.arxiv_2203_04940.resProjMatrix`, `Papers.arxiv_2203_04940.blockResProjMatrix`,
  `Papers.arxiv_2203_04940.marginalReturn_asymPruningObj`,
  `Papers.arxiv_2203_04940.marginalReturn_asymPruningObj_eq_factored`,
  `Papers.arxiv_2203_04940.contractSetFn_asymPruningObj`,
  `Papers.arxiv_2203_04940.marginalReturn_pruningObj`,
  `Papers.arxiv_2203_04940.contractSetFn_pruningObj`
* `Papers.arxiv_2203_04940.optWeights_apply_ite`,
  `Papers.arxiv_2203_04940.asymOptWeights_apply_ite`,
  `Papers.arxiv_2203_04940.greedyMarginalFlops`,
  `Papers.arxiv_2203_04940.greedyTotalFlops`,
  `Papers.arxiv_2203_04940.greedyTotalFlops_le`,
  `Papers.arxiv_2203_04940.reweightFlops`,
  `Papers.arxiv_2203_04940.reweightFlops_le`

## Source correspondence

* `onelayer-neurons.tex` (, , Proposition 3.2): symmetric
  marginal return formula `marginalReturn_pruningObj`, incremental state updates
  `pruningObj_insert` and `colSpanRes_insert`, and complexity bounds `greedyMarginalFlops_le`,
  `greedyTotalFlops_le`, and `reweightFlops_le`.
* `appendix-proofs.tex` (,  Lemma B.4,
   Lemma B.5,  Lemma B.6,
   Proposition B.7): singleton and block least-squares updates,
  asymmetric and symmetric marginal-gain and contraction identities, factored rank-one marginal
  return `marginalReturn_asymPruningObj_eq_factored`, and channel extensions
  `marginalReturn_asymChannelObj` and `marginalReturn_channelObj`.

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2203_04940

open scoped BigOperators InnerProductSpace Matrix Matrix.Norms.Frobenius

/-! ### 1. One-Dimensional and Block Residual Projections and Coordinate Embedding -/

/-- Optimality predicate that `γ : ℝ` minimizes the one-dimensional squared Euclidean residual
`c ↦ ‖y - c • r‖ ^ 2`. -/
def IsScalarLSMinimizer {N : Type*} [Fintype N] (r y : EuclideanSpace ℝ N) (γ : ℝ) : Prop :=
  ∀ c : ℝ, ‖y - γ • r‖ ^ 2 ≤ ‖y - c • r‖ ^ 2

theorem isScalarLSMinimizer_def {N : Type*} [Fintype N] (r y : EuclideanSpace ℝ N) (γ : ℝ) :
    IsScalarLSMinimizer r y γ = ∀ c : ℝ, ‖y - γ • r‖ ^ 2 ≤ ‖y - c • r‖ ^ 2 := by rfl

@[simp]
theorem isScalarLSMinimizer_iff {N : Type*} [Fintype N] {r y : EuclideanSpace ℝ N} {γ : ℝ} :
    IsScalarLSMinimizer r y γ ↔ ∀ c : ℝ, ‖y - γ • r‖ ^ 2 ≤ ‖y - c • r‖ ^ 2 := by rfl

/-- Canonical one-dimensional least-squares coefficient `⟪r, y⟫ / ‖r‖ ^ 2`, defaulting to `0`
when `r = 0`. -/
noncomputable def scalarLS {N : Type*} [Fintype N] (r y : EuclideanSpace ℝ N) : ℝ :=
  if ‖r‖ = 0 then 0 else ⟪r, y⟫_ℝ / ‖r‖ ^ 2

theorem scalarLS_def {N : Type*} [Fintype N] (r y : EuclideanSpace ℝ N) :
    scalarLS r y = if ‖r‖ = 0 then 0 else ⟪r, y⟫_ℝ / ‖r‖ ^ 2 := by rfl

@[simp]
theorem scalarLS_zero_left {N : Type*} [Fintype N] (y : EuclideanSpace ℝ N) :
    scalarLS 0 y = 0 := by
  simp [scalarLS_def]

@[simp]
theorem scalarLS_zero_right {N : Type*} [Fintype N] (r : EuclideanSpace ℝ N) :
    scalarLS r 0 = 0 := by
  simp [scalarLS_def]

theorem scalarLS_of_ne_zero {N : Type*} [Fintype N] {r : EuclideanSpace ℝ N} (hr : r ≠ 0)
    (y : EuclideanSpace ℝ N) :
    scalarLS r y = ⟪r, y⟫_ℝ / ‖r‖ ^ 2 := by
  rw [scalarLS_def, ite_eq_right_iff.mpr fun h ↦ absurd (norm_eq_zero.mp h) hr]

theorem scalarLS_self {N : Type*} [Fintype N] {r : EuclideanSpace ℝ N} (hr : r ≠ 0) :
    scalarLS r r = 1 := by
  have hnorm : ‖r‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hr)
  rw [scalarLS_of_ne_zero hr, real_inner_self_eq_norm_sq, div_self hnorm]

theorem scalarLS_add {N : Type*} [Fintype N] (r y₁ y₂ : EuclideanSpace ℝ N) :
    scalarLS r (y₁ + y₂) = scalarLS r y₁ + scalarLS r y₂ := by
  rw [scalarLS_def, scalarLS_def, scalarLS_def]
  split_ifs with h0
  · ring
  · rw [inner_add_right, add_div]

theorem scalarLS_smul {N : Type*} [Fintype N] (r : EuclideanSpace ℝ N) (c : ℝ)
    (y : EuclideanSpace ℝ N) :
    scalarLS r (c • y) = c * scalarLS r y := by
  rw [scalarLS_def, scalarLS_def]
  split_ifs with h0
  · ring
  · rw [real_inner_smul_right, mul_div_assoc]

/-- Normal equation orthogonality `⟪r, scalarLS r y • r - y⟫ = 0` for the canonical scalar
regression coefficient. -/
theorem inner_scalarLS_smul_sub_eq_zero {N : Type*} [Fintype N]
    (r y : EuclideanSpace ℝ N) :
    ⟪r, scalarLS r y • r - y⟫_ℝ = 0 := by
  by_cases hr : r = 0
  · simp [hr]
  · have hnorm : ‖r‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hr)
    rw [scalarLS_of_ne_zero hr, inner_sub_right, real_inner_smul_right,
      real_inner_self_eq_norm_sq, div_mul_cancel₀ _ hnorm, sub_self]

private theorem norm_sub_smul_sq_eq_scalarLS {N : Type*} [Fintype N]
    (r y : EuclideanSpace ℝ N) (c : ℝ) :
    ‖y - c • r‖ ^ 2 = ‖y - scalarLS r y • r‖ ^ 2 + ‖(scalarLS r y - c) • r‖ ^ 2 := by
  have hsplit : y - c • r = (y - scalarLS r y • r) + (scalarLS r y - c) • r := by
    rw [sub_smul]; abel
  have horth : ⟪y - scalarLS r y • r, (scalarLS r y - c) • r⟫_ℝ = 0 := by
    rw [real_inner_smul_right, real_inner_comm r (y - scalarLS r y • r),
      ← neg_sub (scalarLS r y • r), inner_neg_right, inner_scalarLS_smul_sub_eq_zero,
      neg_zero, mul_zero]
  rw [hsplit, norm_add_sq_real, horth, mul_zero, add_zero]

/-- The canonical coefficient `scalarLS r y` minimizes `c ↦ ‖y - c • r‖ ^ 2`. -/
theorem scalarLS_isScalarLSMinimizer {N : Type*} [Fintype N] (r y : EuclideanSpace ℝ N) :
    IsScalarLSMinimizer r y (scalarLS r y) := by
  rw [isScalarLSMinimizer_iff]
  intro c
  rw [norm_sub_smul_sq_eq_scalarLS r y c]
  linarith [sq_nonneg ‖(scalarLS r y - c) • r‖]

/-- Orthogonal projection `scalarLS r y • r` of `y` onto the one-dimensional subspace spanned by
`r`. -/
noncomputable def resVecProj {N : Type*} [Fintype N] (r y : EuclideanSpace ℝ N) :
    EuclideanSpace ℝ N :=
  scalarLS r y • r

theorem resVecProj_def {N : Type*} [Fintype N] (r y : EuclideanSpace ℝ N) :
    resVecProj r y = scalarLS r y • r := by rfl

@[simp]
theorem resVecProj_apply {N : Type*} [Fintype N] (r y : EuclideanSpace ℝ N) (n : N) :
    resVecProj r y n = scalarLS r y * r n := by rfl

@[simp]
theorem resVecProj_zero_left {N : Type*} [Fintype N] (y : EuclideanSpace ℝ N) :
    resVecProj 0 y = 0 := by
  simp [resVecProj_def]

@[simp]
theorem resVecProj_zero_right {N : Type*} [Fintype N] (r : EuclideanSpace ℝ N) :
    resVecProj r 0 = 0 := by
  simp [resVecProj_def]

theorem resVecProj_add {N : Type*} [Fintype N] (r y₁ y₂ : EuclideanSpace ℝ N) :
    resVecProj r (y₁ + y₂) = resVecProj r y₁ + resVecProj r y₂ := by
  rw [resVecProj_def, resVecProj_def, resVecProj_def, scalarLS_add, add_smul]

theorem resVecProj_smul {N : Type*} [Fintype N] (r : EuclideanSpace ℝ N) (c : ℝ)
    (y : EuclideanSpace ℝ N) :
    resVecProj r (c • y) = c • resVecProj r y := by
  rw [resVecProj_def, resVecProj_def, scalarLS_smul, mul_smul]

theorem resVecProj_sum {N ι : Type*} [Fintype N] (r : EuclideanSpace ℝ N) (s : Finset ι)
    (f : ι → EuclideanSpace ℝ N) :
    resVecProj r (∑ i ∈ s, f i) = ∑ i ∈ s, resVecProj r (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => rw [Finset.sum_insert ha, resVecProj_add, ih, Finset.sum_insert ha]

/-- Every one-dimensional least-squares minimizer `γ` induces the same projection vector
`resVecProj r y = γ • r`, including when `r = 0`. -/
theorem resVecProj_eq_smul_of_isScalarLSMinimizer {N : Type*} [Fintype N]
    {r y : EuclideanSpace ℝ N} {γ : ℝ} (hγ : IsScalarLSMinimizer r y γ) :
    resVecProj r y = γ • r := by
  have hle : ‖y - γ • r‖ ^ 2 ≤ ‖y - scalarLS r y • r‖ ^ 2 :=
    (isScalarLSMinimizer_iff.mp hγ) (scalarLS r y)
  have heq := norm_sub_smul_sq_eq_scalarLS r y γ
  have hzero : ‖(scalarLS r y - γ) • r‖ ^ 2 = 0 :=
    le_antisymm (by linarith) (sq_nonneg _)
  have hsub : (scalarLS r y - γ) • r = 0 :=
    norm_eq_zero.mp (sq_eq_zero_iff.mp hzero)
  rw [sub_smul, sub_eq_zero] at hsub
  rw [resVecProj_def, hsub]

/-- Normal-equation characterization of one-dimensional least-squares minimizers:
`IsScalarLSMinimizer r y γ` holds if and only if `⟪r, γ • r - y⟫ = 0`. -/
theorem isScalarLSMinimizer_iff_normal_eq {N : Type*} [Fintype N]
    {r y : EuclideanSpace ℝ N} {γ : ℝ} :
    IsScalarLSMinimizer r y γ ↔ ⟪r, γ • r - y⟫_ℝ = 0 := by
  constructor
  · intro hγ
    rw [← resVecProj_eq_smul_of_isScalarLSMinimizer hγ, resVecProj_def]
    exact inner_scalarLS_smul_sub_eq_zero r y
  · intro hnorm
    have hdiff : ⟪r, (γ - scalarLS r y) • r⟫_ℝ = 0 := by
      have h1 : (γ - scalarLS r y) • r = (γ • r - y) - (scalarLS r y • r - y) := by
        rw [sub_smul]; abel
      rw [h1, inner_sub_right, hnorm, inner_scalarLS_smul_sub_eq_zero, sub_self]
    rw [real_inner_smul_right, real_inner_self_eq_norm_sq, mul_eq_zero, sq_eq_zero_iff,
      norm_eq_zero] at hdiff
    have hsmul : γ • r = scalarLS r y • r := by
      rcases hdiff with hγ0 | hr0
      · rw [sub_eq_zero.mp hγ0]
      · simp [hr0]
    rw [isScalarLSMinimizer_iff]
    intro c
    rw [hsmul]
    exact (isScalarLSMinimizer_iff.mp (scalarLS_isScalarLSMinimizer r y)) c

/-- Orthogonality `⟪r, y - resVecProj r y⟫ = 0` of the one-dimensional residual. -/
theorem inner_sub_resVecProj_eq_zero {N : Type*} [Fintype N] (r y : EuclideanSpace ℝ N) :
    ⟪r, y - resVecProj r y⟫_ℝ = 0 := by
  rw [resVecProj_def, ← neg_sub (scalarLS r y • r), inner_neg_right,
    inner_scalarLS_smul_sub_eq_zero, neg_zero]

/-- Orthogonality between any rank-one projection onto `r` and any rank-one residual along `r`. -/
theorem inner_resVecProj_sub_resVecProj {N : Type*} [Fintype N]
    (r y y' : EuclideanSpace ℝ N) :
    ⟪resVecProj r y', y - resVecProj r y⟫_ℝ = 0 := by
  rw [resVecProj_def r y', real_inner_smul_left, inner_sub_resVecProj_eq_zero, mul_zero]

/-- Pythagorean decomposition `‖y‖ ^ 2 = ‖resVecProj r y‖ ^ 2 + ‖y - resVecProj r y‖ ^ 2`. -/
theorem norm_sq_eq_resVecProj_add_sub {N : Type*} [Fintype N] (r y : EuclideanSpace ℝ N) :
    ‖y‖ ^ 2 = ‖resVecProj r y‖ ^ 2 + ‖y - resVecProj r y‖ ^ 2 := by
  have hy : y = resVecProj r y + (y - resVecProj r y) := (add_sub_cancel _ _).symm
  conv_lhs => rw [hy]
  rw [norm_add_sq_real, inner_resVecProj_sub_resVecProj r y y, mul_zero, add_zero]

theorem norm_resVecProj_sq {N : Type*} [Fintype N] (r y : EuclideanSpace ℝ N) :
    ‖resVecProj r y‖ ^ 2 = (scalarLS r y) ^ 2 * ‖r‖ ^ 2 := by
  rw [resVecProj_def, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]

/-- Residual column matrix `R_S(D_I) ∈ ℝ^{N × I}` whose `i`-th column is
`colSpanRes D S (colVec D i.1)`. -/
noncomputable def colSpanResMatrix {N V : Type*} [Fintype N] [Fintype V] (D : Matrix N V ℝ)
    (S I : Finset V) : Matrix N I ℝ :=
  Matrix.of fun n i ↦ colSpanRes D S (colVec D i.1) n

theorem colSpanResMatrix_def {N V : Type*} [Fintype N] [Fintype V] (D : Matrix N V ℝ)
    (S I : Finset V) :
    colSpanResMatrix D S I = Matrix.of fun n i ↦ colSpanRes D S (colVec D i.1) n := by rfl

@[simp]
theorem colSpanResMatrix_apply {N V : Type*} [Fintype N] [Fintype V] (D : Matrix N V ℝ)
    (S I : Finset V) (n : N) (i : I) :
    colSpanResMatrix D S I n i = colSpanRes D S (colVec D i.1) n := by rfl

@[simp]
theorem colVec_colSpanResMatrix {N V : Type*} [Fintype N] [Fintype V] (D : Matrix N V ℝ)
    (S I : Finset V) (i : I) :
    colVec (colSpanResMatrix D S I) i = colSpanRes D S (colVec D i.1) := by
  ext n; simp

/-- Block residual least-squares optimality predicate
`γ ∈ argmin_{z ∈ ℝ^I} ‖y - R_S(D_I) z‖_2^2`. -/
def IsBlockLSMinimizer {N V : Type*} [Fintype N] [Fintype V] (D : Matrix N V ℝ)
    (S I : Finset V) (y : EuclideanSpace ℝ N) (γ : EuclideanSpace ℝ I) : Prop :=
  IsSparseLSMinimizer (colSpanResMatrix D S I) Finset.univ y γ

theorem isBlockLSMinimizer_def {N V : Type*} [Fintype N] [Fintype V] (D : Matrix N V ℝ)
    (S I : Finset V) (y : EuclideanSpace ℝ N) (γ : EuclideanSpace ℝ I) :
    IsBlockLSMinimizer D S I y γ =
      IsSparseLSMinimizer (colSpanResMatrix D S I) Finset.univ y γ := by rfl

@[simp]
theorem isBlockLSMinimizer_iff {N V : Type*} [Fintype N] [Fintype V] {D : Matrix N V ℝ}
    {S I : Finset V} {y : EuclideanSpace ℝ N} {γ : EuclideanSpace ℝ I} :
    IsBlockLSMinimizer D S I y γ ↔
      IsSparseLSMinimizer (colSpanResMatrix D S I) Finset.univ y γ := by rfl

/-- Canonical block residual least-squares coefficient vector `γ^{S, I}(y) ∈ ℝ^I`. -/
noncomputable def blockResLS {N V : Type*} [Fintype N] [Fintype V] (D : Matrix N V ℝ)
    (S I : Finset V) (y : EuclideanSpace ℝ N) : EuclideanSpace ℝ I :=
  sparseLS (colSpanResMatrix D S I) Finset.univ y

theorem blockResLS_def {N V : Type*} [Fintype N] [Fintype V] (D : Matrix N V ℝ)
    (S I : Finset V) (y : EuclideanSpace ℝ N) :
    blockResLS D S I y = sparseLS (colSpanResMatrix D S I) Finset.univ y := by rfl

/-- Orthogonal projection `proj_{R_S(D_I)}(y)` onto the column space of
`colSpanResMatrix D S I`. -/
noncomputable def blockResProj {N V : Type*} [Fintype N] [Fintype V] (D : Matrix N V ℝ)
    (S I : Finset V) (y : EuclideanSpace ℝ N) : EuclideanSpace ℝ N :=
  colSpanProj (colSpanResMatrix D S I) Finset.univ y

theorem blockResProj_def {N V : Type*} [Fintype N] [Fintype V] (D : Matrix N V ℝ)
    (S I : Finset V) (y : EuclideanSpace ℝ N) :
    blockResProj D S I y = colSpanProj (colSpanResMatrix D S I) Finset.univ y := by rfl

@[simp]
theorem blockResProj_zero {N V : Type*} [Fintype N] [Fintype V] (D : Matrix N V ℝ)
    (S I : Finset V) :
    blockResProj D S I 0 = 0 := by
  rw [blockResProj_def, map_zero]

theorem blockResProj_add {N V : Type*} [Fintype N] [Fintype V] (D : Matrix N V ℝ)
    (S I : Finset V) (y₁ y₂ : EuclideanSpace ℝ N) :
    blockResProj D S I (y₁ + y₂) = blockResProj D S I y₁ + blockResProj D S I y₂ := by
  rw [blockResProj_def, blockResProj_def, blockResProj_def, map_add]

theorem blockResProj_smul {N V : Type*} [Fintype N] [Fintype V] (D : Matrix N V ℝ)
    (S I : Finset V) (c : ℝ) (y : EuclideanSpace ℝ N) :
    blockResProj D S I (c • y) = c • blockResProj D S I y := by
  rw [blockResProj_def, blockResProj_def, map_smul]

theorem blockResProj_sum {N V ι : Type*} [Fintype N] [Fintype V] (D : Matrix N V ℝ)
    (S I : Finset V) (s : Finset ι) (f : ι → EuclideanSpace ℝ N) :
    blockResProj D S I (∑ k ∈ s, f k) = ∑ k ∈ s, blockResProj D S I (f k) := by
  rw [blockResProj_def, map_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ (blockResProj_def D S I _).symm

theorem blockResLS_isBlockLSMinimizer {N V : Type*} [Fintype N] [Fintype V] (D : Matrix N V ℝ)
    (S I : Finset V) (y : EuclideanSpace ℝ N) :
    IsBlockLSMinimizer D S I y (blockResLS D S I y) := by
  rw [isBlockLSMinimizer_iff, blockResLS_def]
  exact sparseLS_isSparseLSMinimizer (colSpanResMatrix D S I) Finset.univ y

@[simp]
theorem matVecLin_blockResLS {N V : Type*} [Fintype N] [Fintype V] (D : Matrix N V ℝ)
    (S I : Finset V) (y : EuclideanSpace ℝ N) :
    matVecLin (colSpanResMatrix D S I) (blockResLS D S I y) = blockResProj D S I y := by
  rw [blockResLS_def, blockResProj_def, matVecLin_sparseLS]

/-- Projection characterization of block residual least-squares minimizers. -/
theorem isBlockLSMinimizer_iff_proj {N V : Type*} [Fintype N] [Fintype V] {D : Matrix N V ℝ}
    {S I : Finset V} {y : EuclideanSpace ℝ N} {γ : EuclideanSpace ℝ I} :
    IsBlockLSMinimizer D S I y γ ↔
      matVecLin (colSpanResMatrix D S I) γ = blockResProj D S I y := by
  rw [isBlockLSMinimizer_iff, isSparseLSMinimizer_iff_proj, blockResProj_def]
  simp

/-- Normal-equation characterization of block residual least-squares minimizers. -/
theorem isBlockLSMinimizer_iff_normal_eq {N V : Type*} [Fintype N] [Fintype V]
    {D : Matrix N V ℝ} {S I : Finset V} {y : EuclideanSpace ℝ N} {γ : EuclideanSpace ℝ I} :
    IsBlockLSMinimizer D S I y γ ↔
      ∀ i : I, ⟪colSpanRes D S (colVec D i.1),
        matVecLin (colSpanResMatrix D S I) γ - y⟫_ℝ = 0 := by
  rw [isBlockLSMinimizer_iff, isSparseLSMinimizer_iff_normal_eq]
  simp

theorem blockResProj_eq_matVecLin_of_isBlockLSMinimizer {N V : Type*} [Fintype N] [Fintype V]
    {D : Matrix N V ℝ} {S I : Finset V} {y : EuclideanSpace ℝ N} {γ : EuclideanSpace ℝ I}
    (hγ : IsBlockLSMinimizer D S I y γ) :
    blockResProj D S I y = matVecLin (colSpanResMatrix D S I) γ :=
  (isBlockLSMinimizer_iff_proj.mp hγ).symm

/-- Zero-extension coordinate embedding `e_I γ ∈ ℝ^V` placing `γ ⟨j, hj⟩` at `j ∈ I` and `0`
outside `I`. -/
noncomputable def coordEmbed {V : Type*} (I : Finset V) (γ : EuclideanSpace ℝ I) :
    EuclideanSpace ℝ V :=
  by classical exact WithLp.toLp 2 fun j ↦ if hj : j ∈ I then γ ⟨j, hj⟩ else 0

theorem coordEmbed_def {V : Type*} [DecidableEq V] (I : Finset V) (γ : EuclideanSpace ℝ I) :
    coordEmbed I γ = WithLp.toLp 2 fun j ↦ if hj : j ∈ I then γ ⟨j, hj⟩ else 0 := by
  unfold coordEmbed
  congr 1
  ext j
  by_cases hj : j ∈ I <;> simp [hj]

@[simp]
theorem coordEmbed_apply {V : Type*} [DecidableEq V] (I : Finset V) (γ : EuclideanSpace ℝ I)
    (j : V) :
    coordEmbed I γ j = if hj : j ∈ I then γ ⟨j, hj⟩ else 0 := by
  rw [coordEmbed_def, WithLp.ofLp_toLp]

theorem matVecLin_coordEmbed {N V : Type*} [Fintype V] (D : Matrix N V ℝ) (I : Finset V)
    (γ : EuclideanSpace ℝ I) :
    matVecLin D (coordEmbed I γ) = ∑ i : I, γ i • colVec D i.1 := by
  classical
  rw [matVecLin_apply_eq_sum, ← Finset.sum_subset (Finset.subset_univ I)]
  · rw [← Finset.sum_attach I (fun j ↦ coordEmbed I γ j • colVec D j), Finset.attach_eq_univ]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [i.2]
  · intro j _ hj
    simp [hj]

/-! ### 2. Singleton and Block Sparse Least-Squares and Projection Updates -/

/-- Every linear combination of residual columns `colSpanRes D S (colVec D i)` is orthogonal to
`colSubspace D S`. -/
theorem inner_mem_colSubspace_matVecLin_colSpanResMatrix {N V : Type*} [Fintype N] [Fintype V]
    {D : Matrix N V ℝ} {S : Finset V} (I : Finset V) {u : EuclideanSpace ℝ N}
    (hu : u ∈ colSubspace D S) (γ : EuclideanSpace ℝ I) :
    ⟪u, matVecLin (colSpanResMatrix D S I) γ⟫_ℝ = 0 := by
  rw [matVecLin_apply_eq_sum, inner_sum]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  rw [colVec_colSpanResMatrix, real_inner_smul_right, inner_colSpanRes_eq_zero_of_mem hu,
    mul_zero]

/-- The block residual projection `blockResProj D S I y` is orthogonal to every vector in
`colSubspace D S`. -/
theorem inner_mem_colSubspace_blockResProj {N V : Type*} [Fintype N] [Fintype V]
    {D : Matrix N V ℝ} {S : Finset V} (I : Finset V) {u : EuclideanSpace ℝ N}
    (hu : u ∈ colSubspace D S) (y : EuclideanSpace ℝ N) :
    ⟪u, blockResProj D S I y⟫_ℝ = 0 := by
  rw [← matVecLin_blockResLS]
  exact inner_mem_colSubspace_matVecLin_colSpanResMatrix I hu (blockResLS D S I y)

/-- Singleton sparse least-squares update: from minimizers `xSy` of `y` on `S`, `xSdi` of
`colVec D i` on `S`, and `γ` of `y` along `colSpanRes D S (colVec D i)`, the updated vector
`(xSy - γ • xSdi) + γ • indicatorVec {i}` minimizes `‖y - D x‖ ^ 2` on `insert i S`. -/
theorem isSparseLSMinimizer_insert {N V : Type*} [Fintype N] [Fintype V] [DecidableEq V]
    {D : Matrix N V ℝ} {S : Finset V} {i : V} {y : EuclideanSpace ℝ N}
    {xSy xSdi : EuclideanSpace ℝ V} {γ : ℝ}
    (hxSy : IsSparseLSMinimizer D S y xSy)
    (hxSdi : IsSparseLSMinimizer D S (colVec D i) xSdi)
    (hγ : IsScalarLSMinimizer (colSpanRes D S (colVec D i)) y γ) :
    IsSparseLSMinimizer D (insert i S) y ((xSy - γ • xSdi) + γ • indicatorVec {i}) := by
  rcases isSparseLSMinimizer_iff_proj.mp hxSy with ⟨hxSy_supp, hxSy_proj⟩
  rcases isSparseLSMinimizer_iff_proj.mp hxSdi with ⟨hxSdi_supp, hxSdi_proj⟩
  have hγ_norm : ⟪colSpanRes D S (colVec D i),
      γ • colSpanRes D S (colVec D i) - y⟫_ℝ = 0 :=
    isScalarLSMinimizer_iff_normal_eq.mp hγ
  let xhat := (xSy - γ • xSdi) + γ • indicatorVec {i}
  have hxhat_img : matVecLin D xhat =
      colSpanProj D S y + γ • colSpanRes D S (colVec D i) := by
    simp only [xhat, map_add, map_sub, map_smul, hxSy_proj, hxSdi_proj, indicatorVec_singleton,
      matVecLin_single, one_smul, colSpanRes_def, smul_sub]
    abel
  refine isSparseLSMinimizer_iff_normal_eq.mpr ⟨fun j hj ↦ ?_, fun k hk ↦ ?_⟩
  · have hji : j ≠ i := fun h ↦ hj (h ▸ Finset.mem_insert_self i S)
    have hjS : j ∉ S := fun h ↦ hj (Finset.mem_insert_of_mem h)
    dsimp only [xhat]
    simp [hxSy_supp j hjS, hxSdi_supp j hjS, hji]
  · rw [hxhat_img]
    rcases Finset.mem_insert.mp hk with rfl | hkS
    · have hdecomp : colVec D k =
          colSpanProj D S (colVec D k) + colSpanRes D S (colVec D k) :=
        (colSpanProj_add_colSpanRes D S (colVec D k)).symm
      have h1 : ⟪colSpanProj D S (colVec D k),
          colSpanProj D S y + γ • colSpanRes D S (colVec D k) - y⟫_ℝ = 0 := by
        have hrew : colSpanProj D S y + γ • colSpanRes D S (colVec D k) - y =
            -colSpanRes D S y + γ • colSpanRes D S (colVec D k) := by
          rw [colSpanRes_def D S y]; abel
        rw [hrew, inner_add_right, inner_neg_right, real_inner_smul_right,
          inner_colSpanRes_eq_zero_of_mem (colSpanProj_mem D S (colVec D k)) y,
          inner_colSpanRes_eq_zero_of_mem (colSpanProj_mem D S (colVec D k)) (colVec D k),
          neg_zero, mul_zero, add_zero]
      have h2 : ⟪colSpanRes D S (colVec D k),
          colSpanProj D S y + γ • colSpanRes D S (colVec D k) - y⟫_ℝ = 0 := by
        have hrew : colSpanProj D S y + γ • colSpanRes D S (colVec D k) - y =
            colSpanProj D S y + (γ • colSpanRes D S (colVec D k) - y) := by abel
        rw [hrew, inner_add_right,
          real_inner_comm (colSpanProj D S y) (colSpanRes D S (colVec D k)),
          inner_colSpanRes_eq_zero_of_mem (colSpanProj_mem D S y) (colVec D k), hγ_norm, add_zero]
      nth_rw 1 [hdecomp]
      rw [inner_add_left, h1, h2, add_zero]
    · have hrew : colSpanProj D S y + γ • colSpanRes D S (colVec D i) - y =
          -colSpanRes D S y + γ • colSpanRes D S (colVec D i) := by
        rw [colSpanRes_def D S y]; abel
      rw [hrew, inner_add_right, inner_neg_right, real_inner_smul_right,
        inner_colVec_colSpanRes_eq_zero D hkS y,
        inner_colVec_colSpanRes_eq_zero D hkS (colVec D i), neg_zero, mul_zero, add_zero]

/-- Coordinate decomposition of the singleton sparse least-squares update when `i ∉ S`. -/
theorem isSparseLSMinimizer_insert_coords {N V : Type*} [Fintype N] [Fintype V]
    {D : Matrix N V ℝ} {S : Finset V} {i : V} (hi : i ∉ S) {y : EuclideanSpace ℝ N}
    {xSy xSdi : EuclideanSpace ℝ V} {γ : ℝ}
    (hxSy : IsSparseLSMinimizer D S y xSy)
    (hxSdi : IsSparseLSMinimizer D S (colVec D i) xSdi) :
    let xhat := (xSy - γ • xSdi) + γ • indicatorVec {i}
    xhat i = γ ∧ ∀ j ∈ S, xhat j = xSy j - γ * xSdi j := by
  classical
  have hxSy0 := (isSparseLSMinimizer_iff.mp hxSy).1 i hi
  have hxSdi0 := (isSparseLSMinimizer_iff.mp hxSdi).1 i hi
  refine ⟨by simp [hxSy0, hxSdi0], fun j hj ↦ ?_⟩
  have hji : j ≠ i := fun h ↦ hi (h ▸ hj)
  simp [hji]

/-- Orthogonal projection update when adjoining a single column `i` to `S`:
`colSpanProj D (insert i S) y = colSpanProj D S y + γ • colSpanRes D S (colVec D i)` for any
one-dimensional minimizer `γ`. -/
theorem colSpanProj_insert_of_isScalarLSMinimizer {N V : Type*} [Fintype N] [Fintype V]
    [DecidableEq V] (D : Matrix N V ℝ) (S : Finset V) (i : V) (y : EuclideanSpace ℝ N)
    {γ : ℝ} (hγ : IsScalarLSMinimizer (colSpanRes D S (colVec D i)) y γ) :
    colSpanProj D (insert i S) y = colSpanProj D S y + γ • colSpanRes D S (colVec D i) := by
  have hmin := isSparseLSMinimizer_insert (sparseLS_isSparseLSMinimizer D S y)
    (sparseLS_isSparseLSMinimizer D S (colVec D i)) hγ
  have hproj := (isSparseLSMinimizer_iff_proj.mp hmin).2
  rw [← hproj]
  simp only [map_add, map_sub, map_smul, matVecLin_sparseLS, indicatorVec_singleton,
    matVecLin_single, one_smul, colSpanRes_def, smul_sub]
  abel

/-- Canonical rank-one orthogonal projection update when adjoining `i` to `S`. -/
theorem colSpanProj_insert {N V : Type*} [Fintype N] [Fintype V] [DecidableEq V]
    (D : Matrix N V ℝ) (S : Finset V) (i : V) (y : EuclideanSpace ℝ N) :
    colSpanProj D (insert i S) y =
      colSpanProj D S y + resVecProj (colSpanRes D S (colVec D i)) y := by
  rw [resVecProj_def]
  exact colSpanProj_insert_of_isScalarLSMinimizer D S i y (scalarLS_isScalarLSMinimizer _ _)

/-- Block sparse least-squares update: from minimizers `xSy` of `y` on `S`, `xSd i` of
`colVec D i.1` on `S`, and `γ` of `y` on `colSpanResMatrix D S I`, the updated vector
`xSy - (∑ i : I, γ i • xSd i) + coordEmbed I γ` minimizes `‖y - D x‖ ^ 2` on `S ∪ I`. -/
theorem isSparseLSMinimizer_union {N V : Type*} [Fintype N] [Fintype V] [DecidableEq V]
    {D : Matrix N V ℝ} {S I : Finset V} {y : EuclideanSpace ℝ N}
    {xSy : EuclideanSpace ℝ V} {xSd : I → EuclideanSpace ℝ V} {γ : EuclideanSpace ℝ I}
    (hxSy : IsSparseLSMinimizer D S y xSy)
    (hxSd : ∀ i : I, IsSparseLSMinimizer D S (colVec D i.1) (xSd i))
    (hγ : IsBlockLSMinimizer D S I y γ) :
    IsSparseLSMinimizer D (S ∪ I) y (xSy - (∑ i : I, γ i • xSd i) + coordEmbed I γ) := by
  rcases isSparseLSMinimizer_iff_proj.mp hxSy with ⟨hxSy_supp, hxSy_proj⟩
  have hxSd_supp : ∀ (i : I) (j : V), j ∉ S → xSd i j = 0 :=
    fun i ↦ (isSparseLSMinimizer_iff.mp (hxSd i)).1
  have hxSd_proj : ∀ i : I, matVecLin D (xSd i) = colSpanProj D S (colVec D i.1) :=
    fun i ↦ (isSparseLSMinimizer_iff_proj.mp (hxSd i)).2
  have hγ_norm := isBlockLSMinimizer_iff_normal_eq.mp hγ
  let xhat := xSy - (∑ i : I, γ i • xSd i) + coordEmbed I γ
  have hxhat_img : matVecLin D xhat =
      colSpanProj D S y + matVecLin (colSpanResMatrix D S I) γ := by
    simp only [xhat, map_add, map_sub, map_sum, map_smul, hxSy_proj, hxSd_proj,
      matVecLin_coordEmbed]
    have hres : matVecLin (colSpanResMatrix D S I) γ =
        ∑ i : I, γ i • colVec D i.1 - ∑ i : I, γ i • colSpanProj D S (colVec D i.1) := by
      rw [matVecLin_apply_eq_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [colVec_colSpanResMatrix, colSpanRes_def, smul_sub]
    rw [hres]
    abel
  refine isSparseLSMinimizer_iff_normal_eq.mpr ⟨fun j hj ↦ ?_, fun k hk ↦ ?_⟩
  · have hjS : j ∉ S := fun h ↦ hj (Finset.mem_union_left I h)
    have hjI : j ∉ I := fun h ↦ hj (Finset.mem_union_right S h)
    have h0 : ∀ i : I, xSd i j = 0 := fun i ↦ hxSd_supp i j hjS
    dsimp only [xhat]
    simp [hxSy_supp j hjS, h0, hjI]
  · rw [hxhat_img]
    rcases Finset.mem_union.mp hk with hkS | hkI
    · have hrew : colSpanProj D S y + matVecLin (colSpanResMatrix D S I) γ - y =
          -colSpanRes D S y + matVecLin (colSpanResMatrix D S I) γ := by
        rw [colSpanRes_def D S y]; abel
      rw [hrew, inner_add_right, inner_neg_right, inner_colVec_colSpanRes_eq_zero D hkS y,
        inner_mem_colSubspace_matVecLin_colSpanResMatrix I (colVec_mem_colSubspace D hkS) γ,
        neg_zero, add_zero]
    · let i : I := ⟨k, hkI⟩
      have hdecomp : colVec D k =
          colSpanProj D S (colVec D i.1) + colSpanRes D S (colVec D i.1) :=
        (colSpanProj_add_colSpanRes D S (colVec D k)).symm
      have h1 : ⟪colSpanProj D S (colVec D i.1),
          colSpanProj D S y + matVecLin (colSpanResMatrix D S I) γ - y⟫_ℝ = 0 := by
        have hrew : colSpanProj D S y + matVecLin (colSpanResMatrix D S I) γ - y =
            -colSpanRes D S y + matVecLin (colSpanResMatrix D S I) γ := by
          rw [colSpanRes_def D S y]; abel
        rw [hrew, inner_add_right, inner_neg_right,
          inner_colSpanRes_eq_zero_of_mem (colSpanProj_mem D S (colVec D i.1)) y,
          inner_mem_colSubspace_matVecLin_colSpanResMatrix I
            (colSpanProj_mem D S (colVec D i.1)) γ,
          neg_zero, add_zero]
      have h2 : ⟪colSpanRes D S (colVec D i.1),
          colSpanProj D S y + matVecLin (colSpanResMatrix D S I) γ - y⟫_ℝ = 0 := by
        have hrew : colSpanProj D S y + matVecLin (colSpanResMatrix D S I) γ - y =
            colSpanProj D S y + (matVecLin (colSpanResMatrix D S I) γ - y) := by abel
        rw [hrew, inner_add_right,
          real_inner_comm (colSpanProj D S y) (colSpanRes D S (colVec D i.1)),
          inner_colSpanRes_eq_zero_of_mem (colSpanProj_mem D S y) (colVec D i.1),
          hγ_norm i, add_zero]
      nth_rw 1 [hdecomp]
      rw [inner_add_left, h1, h2, add_zero]

/-- Coordinate decomposition of the block sparse least-squares update when `Disjoint S I`. -/
theorem isSparseLSMinimizer_union_coords {N V : Type*} [Fintype N] [Fintype V]
    {D : Matrix N V ℝ} {S I : Finset V} (hSI : Disjoint S I) {y : EuclideanSpace ℝ N}
    {xSy : EuclideanSpace ℝ V} {xSd : I → EuclideanSpace ℝ V} {γ : EuclideanSpace ℝ I}
    (hxSy : IsSparseLSMinimizer D S y xSy)
    (hxSd : ∀ i : I, IsSparseLSMinimizer D S (colVec D i.1) (xSd i)) :
    let xhat := xSy - (∑ i : I, γ i • xSd i) + coordEmbed I γ
    (∀ i : I, xhat i.1 = γ i) ∧
      ∀ j ∈ S, xhat j = xSy j - ∑ i : I, γ i * xSd i j := by
  classical
  refine ⟨fun i ↦ ?_, fun j hj ↦ ?_⟩
  · have hiS : i.1 ∉ S := Finset.disjoint_right.mp hSI i.2
    have h0 : ∀ k : I, xSd k i.1 = 0 :=
      fun k ↦ (isSparseLSMinimizer_iff.mp (hxSd k)).1 i.1 hiS
    simp [(isSparseLSMinimizer_iff.mp hxSy).1 i.1 hiS, h0, i.2]
  · have hjI : j ∉ I := Finset.disjoint_left.mp hSI hj
    simp [hjI]

/-- Orthogonal projection update when adjoining a block `I` of columns to `S`:
`colSpanProj D (S ∪ I) y = colSpanProj D S y + blockResProj D S I y`. -/
theorem colSpanProj_union {N V : Type*} [Fintype N] [Fintype V] [DecidableEq V]
    (D : Matrix N V ℝ) (S I : Finset V) (y : EuclideanSpace ℝ N) :
    colSpanProj D (S ∪ I) y = colSpanProj D S y + blockResProj D S I y := by
  have hmin := isSparseLSMinimizer_union (sparseLS_isSparseLSMinimizer D S y)
    (fun i : I ↦ sparseLS_isSparseLSMinimizer D S (colVec D i.1))
    (blockResLS_isBlockLSMinimizer D S I y)
  have hproj := (isSparseLSMinimizer_iff_proj.mp hmin).2
  rw [← hproj]
  simp only [map_add, map_sub, map_sum, map_smul, matVecLin_sparseLS, matVecLin_coordEmbed]
  have hres : blockResProj D S I y =
      ∑ i : I, blockResLS D S I y i • colVec D i.1 -
        ∑ i : I, blockResLS D S I y i • colSpanProj D S (colVec D i.1) := by
    rw [← matVecLin_blockResLS, matVecLin_apply_eq_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [colVec_colSpanResMatrix, colSpanRes_def, smul_sub]
  rw [hres]
  abel

/-- Residual recurrence when adjoining a single column `i` to `S`. -/
theorem colSpanRes_insert {N V : Type*} [Fintype N] [Fintype V] [DecidableEq V]
    (D : Matrix N V ℝ) (S : Finset V) (i : V) (y : EuclideanSpace ℝ N) :
    colSpanRes D (insert i S) y =
      colSpanRes D S y - resVecProj (colSpanRes D S (colVec D i)) y := by
  rw [colSpanRes_def D (insert i S) y, colSpanProj_insert, ← sub_sub, ← colSpanRes_def D S y]

/-- Residual recurrence when adjoining a block `I` of columns to `S`. -/
theorem colSpanRes_union {N V : Type*} [Fintype N] [Fintype V] [DecidableEq V]
    (D : Matrix N V ℝ) (S I : Finset V) (y : EuclideanSpace ℝ N) :
    colSpanRes D (S ∪ I) y = colSpanRes D S y - blockResProj D S I y := by
  rw [colSpanRes_def D (S ∪ I) y, colSpanProj_union, ← sub_sub, ← colSpanRes_def D S y]

/-- Pythagorean projection increment for adjoining a single column `i` to `S`. -/
theorem norm_colSpanProj_insert_sq {N V : Type*} [Fintype N] [Fintype V] [DecidableEq V]
    (D : Matrix N V ℝ) (S : Finset V) (i : V) (y : EuclideanSpace ℝ N) :
    ‖colSpanProj D (insert i S) y‖ ^ 2 =
      ‖colSpanProj D S y‖ ^ 2 + ‖resVecProj (colSpanRes D S (colVec D i)) y‖ ^ 2 := by
  have horth : ⟪colSpanProj D S y, resVecProj (colSpanRes D S (colVec D i)) y⟫_ℝ = 0 := by
    rw [resVecProj_def, real_inner_smul_right,
      inner_colSpanRes_eq_zero_of_mem (colSpanProj_mem D S y) (colVec D i), mul_zero]
  rw [colSpanProj_insert, norm_add_sq_real, horth, mul_zero, add_zero]

/-- Pythagorean projection increment for adjoining a block `I` of columns to `S`. -/
theorem norm_colSpanProj_union_sq {N V : Type*} [Fintype N] [Fintype V] [DecidableEq V]
    (D : Matrix N V ℝ) (S I : Finset V) (y : EuclideanSpace ℝ N) :
    ‖colSpanProj D (S ∪ I) y‖ ^ 2 =
      ‖colSpanProj D S y‖ ^ 2 + ‖blockResProj D S I y‖ ^ 2 := by
  have horth : ⟪colSpanProj D S y, blockResProj D S I y⟫_ℝ = 0 :=
    inner_mem_colSubspace_blockResProj I (colSpanProj_mem D S y) y
  rw [colSpanProj_union, norm_add_sq_real, horth, mul_zero, add_zero]

/-! ### 3. Asymmetric Marginal Returns and Contractions -/

/-- Rank-one residual projection matrix `proj_r(A) ∈ ℝ^{N × V}` whose `j`-th column is
`resVecProj r (colVec A j)`. -/
noncomputable def resProjMatrix {N V : Type*} [Fintype N] (r : EuclideanSpace ℝ N)
    (A : Matrix N V ℝ) : Matrix N V ℝ :=
  Matrix.of fun n j ↦ resVecProj r (colVec A j) n

theorem resProjMatrix_def {N V : Type*} [Fintype N] (r : EuclideanSpace ℝ N)
    (A : Matrix N V ℝ) :
    resProjMatrix r A = Matrix.of fun n j ↦ resVecProj r (colVec A j) n := by rfl

@[simp]
theorem resProjMatrix_apply {N V : Type*} [Fintype N] (r : EuclideanSpace ℝ N)
    (A : Matrix N V ℝ) (n : N) (j : V) :
    resProjMatrix r A n j = resVecProj r (colVec A j) n := by rfl

@[simp]
theorem colVec_resProjMatrix {N V : Type*} [Fintype N] (r : EuclideanSpace ℝ N)
    (A : Matrix N V ℝ) (j : V) :
    colVec (resProjMatrix r A) j = resVecProj r (colVec A j) := by
  ext n; simp

theorem matVecLin_resProjMatrix {N V : Type*} [Fintype N] [Fintype V] (r : EuclideanSpace ℝ N)
    (A : Matrix N V ℝ) (w : EuclideanSpace ℝ V) :
    matVecLin (resProjMatrix r A) w = resVecProj r (matVecLin A w) := by
  rw [matVecLin_apply_eq_sum, matVecLin_apply_eq_sum, resVecProj_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [colVec_resProjMatrix, resVecProj_smul]

theorem matVecLin_resProjMatrix_eq_smul {N V : Type*} [Fintype N] [Fintype V]
    (r : EuclideanSpace ℝ N) (A : Matrix N V ℝ) (w : EuclideanSpace ℝ V) :
    matVecLin (resProjMatrix r A) w = (∑ j : V, scalarLS r (colVec A j) * w j) • r := by
  rw [matVecLin_apply_eq_sum, Finset.sum_smul]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [colVec_resProjMatrix, resVecProj_def, smul_smul, mul_comm]

/-- Block residual projection matrix `proj_{R_S(B_I)}(A) ∈ ℝ^{N × V}` whose `j`-th column is
`blockResProj B S I (colVec A j)`. -/
noncomputable def blockResProjMatrix {N V : Type*} [Fintype N] [Fintype V]
    (B : Matrix N V ℝ) (S I : Finset V) (A : Matrix N V ℝ) : Matrix N V ℝ :=
  Matrix.of fun n j ↦ blockResProj B S I (colVec A j) n

theorem blockResProjMatrix_def {N V : Type*} [Fintype N] [Fintype V]
    (B : Matrix N V ℝ) (S I : Finset V) (A : Matrix N V ℝ) :
    blockResProjMatrix B S I A = Matrix.of fun n j ↦ blockResProj B S I (colVec A j) n := by rfl

@[simp]
theorem blockResProjMatrix_apply {N V : Type*} [Fintype N] [Fintype V]
    (B : Matrix N V ℝ) (S I : Finset V) (A : Matrix N V ℝ) (n : N) (j : V) :
    blockResProjMatrix B S I A n j = blockResProj B S I (colVec A j) n := by rfl

@[simp]
theorem colVec_blockResProjMatrix {N V : Type*} [Fintype N] [Fintype V]
    (B : Matrix N V ℝ) (S I : Finset V) (A : Matrix N V ℝ) (j : V) :
    colVec (blockResProjMatrix B S I A) j = blockResProj B S I (colVec A j) := by
  ext n; simp

theorem matVecLin_blockResProjMatrix {N V : Type*} [Fintype N] [Fintype V]
    (B : Matrix N V ℝ) (S I : Finset V) (A : Matrix N V ℝ) (w : EuclideanSpace ℝ V) :
    matVecLin (blockResProjMatrix B S I A) w = blockResProj B S I (matVecLin A w) := by
  rw [matVecLin_apply_eq_sum, matVecLin_apply_eq_sum, blockResProj_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [colVec_blockResProjMatrix, blockResProj_smul]

/-- Marginal return of `asymPruningObj A B W` on adjoining `i` to `S` expressed via the rank-one
residual projection matrix `resProjMatrix (colSpanRes B S (colVec B i)) A`. -/
theorem marginalReturn_asymPruningObj {N V M : Type*} [Fintype N] [Fintype V] [DecidableEq V]
    [Fintype M] (A B : Matrix N V ℝ) (W : Matrix V M ℝ) (i : V) (S : Finset V) :
    marginalReturn (asymPruningObj A B W) i S =
      ∑ m : M, ‖matVecLin (resProjMatrix (colSpanRes B S (colVec B i)) A) (colVec W m)‖ ^ 2 := by
  rw [marginalReturn_def, asymPruningObj_eq_sum_proj_sq, asymPruningObj_eq_sum_proj_sq,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [norm_colSpanProj_insert_sq, add_sub_cancel_left, matVecLin_resProjMatrix, colVec_mul]

/-- Frobenius-norm form of the marginal return of `asymPruningObj A B W`. -/
theorem marginalReturn_asymPruningObj_eq_frobenius {N V M : Type*} [Fintype N] [Fintype V]
    [DecidableEq V] [Fintype M] (A B : Matrix N V ℝ) (W : Matrix V M ℝ) (i : V)
    (S : Finset V) :
    marginalReturn (asymPruningObj A B W) i S =
      ‖resProjMatrix (colSpanRes B S (colVec B i)) A * W‖ ^ 2 := by
  rw [marginalReturn_asymPruningObj, frobenius_norm_sq_eq_sum_colVec]
  exact Finset.sum_congr rfl fun m _ ↦ by rw [colVec_mul]

/-- Factored rank-one scalar representation of `marginalReturn (asymPruningObj A B W) i S`. -/
theorem marginalReturn_asymPruningObj_eq_factored {N V M : Type*} [Fintype N] [Fintype V]
    [DecidableEq V] [Fintype M] (A B : Matrix N V ℝ) (W : Matrix V M ℝ) (i : V)
    (S : Finset V) :
    marginalReturn (asymPruningObj A B W) i S =
      ∑ m : M,
        (∑ j : V, scalarLS (colSpanRes B S (colVec B i)) (colVec A j) * W j m) ^ 2 *
          ‖colSpanRes B S (colVec B i)‖ ^ 2 := by
  rw [marginalReturn_asymPruningObj]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [matVecLin_resProjMatrix_eq_smul, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  simp only [colVec_apply]

/-- When the residual `colSpanRes B S (colVec B i)` vanishes, the marginal return of `i` on `S`
is zero. -/
theorem marginalReturn_asymPruningObj_of_colSpanRes_eq_zero {N V M : Type*} [Fintype N]
    [Fintype V] [DecidableEq V] [Fintype M] (A B : Matrix N V ℝ) (W : Matrix V M ℝ) {i : V}
    {S : Finset V} (hr : colSpanRes B S (colVec B i) = 0) :
    marginalReturn (asymPruningObj A B W) i S = 0 := by
  rw [marginalReturn_asymPruningObj_eq_factored, hr, norm_zero]
  simp

/-- Unit-residual quadratic form representation of `marginalReturn (asymPruningObj A B W) i S`
when `colSpanRes B S (colVec B i) ≠ 0`. -/
theorem marginalReturn_asymPruningObj_eq_norm_sq_unit {N V M : Type*} [Fintype N] [Fintype V]
    [DecidableEq V] [Fintype M] (A B : Matrix N V ℝ) (W : Matrix V M ℝ) {i : V}
    {S : Finset V} (hr : colSpanRes B S (colVec B i) ≠ 0) :
    let r := colSpanRes B S (colVec B i)
    marginalReturn (asymPruningObj A B W) i S =
      ‖matVecLin (A * W)ᵀ (‖r‖⁻¹ • r)‖ ^ 2 := by
  intro r
  have hnorm : ‖r‖ ≠ 0 := norm_ne_zero_iff.mpr hr
  rw [marginalReturn_asymPruningObj]
  have hlhs : ∀ m : M,
      ‖matVecLin (resProjMatrix r A) (colVec W m)‖ ^ 2 =
        (matVecLin (A * W)ᵀ (‖r‖⁻¹ • r) m) ^ 2 := fun m ↦ by
    rw [matVecLin_resProjMatrix, ← colVec_mul A W m, norm_resVecProj_sq, scalarLS_of_ne_zero hr]
    have hsq : (⟪r, colVec (A * W) m⟫_ℝ / ‖r‖ ^ 2) ^ 2 * ‖r‖ ^ 2 =
        (⟪r, colVec (A * W) m⟫_ℝ / ‖r‖) ^ 2 := by
      field_simp [hnorm]
    have hinner : ⟪r, colVec (A * W) m⟫_ℝ / ‖r‖ =
        matVecLin (A * W)ᵀ (‖r‖⁻¹ • r) m := by
      simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, matVecLin_apply_apply,
        Matrix.transpose_apply, PiLp.smul_apply, smul_eq_mul, colVec_apply, div_eq_inv_mul,
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      ring
    exact hsq.trans (congrArg (· ^ 2) hinner)
  have hrhs : ‖matVecLin (A * W)ᵀ (‖r‖⁻¹ • r)‖ ^ 2 =
      ∑ m : M, (matVecLin (A * W)ᵀ (‖r‖⁻¹ • r) m) ^ 2 := by
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
    simp only [Real.norm_eq_abs, sq_abs]
  rw [hrhs]
  exact Finset.sum_congr rfl fun m _ ↦ hlhs m

/-- Block marginal gain `contractSetFn (asymPruningObj A B W) S I` expressed via
`blockResProjMatrix B S I A`. -/
theorem contractSetFn_asymPruningObj {N V M : Type*} [Fintype N] [Fintype V] [DecidableEq V]
    [Fintype M] (A B : Matrix N V ℝ) (W : Matrix V M ℝ) (S I : Finset V) :
    contractSetFn (asymPruningObj A B W) S I =
      ∑ m : M, ‖matVecLin (blockResProjMatrix B S I A) (colVec W m)‖ ^ 2 := by
  rw [contractSetFn_def, Finset.union_comm, asymPruningObj_eq_sum_proj_sq,
    asymPruningObj_eq_sum_proj_sq, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [norm_colSpanProj_union_sq, add_sub_cancel_left, matVecLin_blockResProjMatrix, colVec_mul]

/-- Frobenius-norm form of the block marginal gain `contractSetFn (asymPruningObj A B W) S I`. -/
theorem contractSetFn_asymPruningObj_eq_frobenius {N V M : Type*} [Fintype N] [Fintype V]
    [DecidableEq V] [Fintype M] (A B : Matrix N V ℝ) (W : Matrix V M ℝ) (S I : Finset V) :
    contractSetFn (asymPruningObj A B W) S I =
      ‖blockResProjMatrix B S I A * W‖ ^ 2 := by
  rw [contractSetFn_asymPruningObj, frobenius_norm_sq_eq_sum_colVec]
  exact Finset.sum_congr rfl fun m _ ↦ by rw [colVec_mul]

/-! ### 4. Symmetric and Channel Marginal Returns and Residual Eigenvalue Bounds -/

/-- Any kept column `j ∈ S` has zero scalar regression coefficient along
`colSpanRes A S (colVec A i)`. -/
theorem scalarLS_colSpanRes_colVec_of_mem {N V : Type*} [Fintype N] [Fintype V]
    (A : Matrix N V ℝ) (i : V) {S : Finset V} {j : V} (hj : j ∈ S) :
    scalarLS (colSpanRes A S (colVec A i)) (colVec A j) = 0 := by
  rw [scalarLS_def]
  split_ifs with h0
  · rfl
  · rw [real_inner_comm (colVec A j) (colSpanRes A S (colVec A i)),
      inner_colVec_colSpanRes_eq_zero A hj (colVec A i), zero_div]

/-- Any kept column `j ∈ S` has zero rank-one projection onto `colSpanRes A S (colVec A i)`. -/
@[simp]
theorem resVecProj_colSpanRes_colVec_of_mem {N V : Type*} [Fintype N] [Fintype V]
    (A : Matrix N V ℝ) (i : V) {S : Finset V} {j : V} (hj : j ∈ S) :
    resVecProj (colSpanRes A S (colVec A i)) (colVec A j) = 0 := by
  rw [resVecProj_def, scalarLS_colSpanRes_colVec_of_mem A i hj, zero_smul]

/-- Any kept column `j ∈ S` has zero block residual projection onto
`colSpanResMatrix A S I`. -/
@[simp]
theorem blockResProj_colVec_of_mem {N V : Type*} [Fintype N] [Fintype V]
    (A : Matrix N V ℝ) {S : Finset V} (I : Finset V) {j : V} (hj : j ∈ S) :
    blockResProj A S I (colVec A j) = 0 := by
  have hmin : IsBlockLSMinimizer A S I (colVec A j) 0 := by
    rw [isBlockLSMinimizer_iff_normal_eq]
    intro i
    rw [map_zero, zero_sub, inner_neg_right,
      real_inner_comm (colVec A j) (colSpanRes A S (colVec A i.1)),
      inner_colVec_colSpanRes_eq_zero A hj (colVec A i.1), neg_zero]
  rw [blockResProj_eq_matVecLin_of_isBlockLSMinimizer hmin, map_zero]

theorem resProjMatrix_colSpanRes_eq_colRestrict {N V : Type*} [Fintype N] [Fintype V]
    [DecidableEq V] (A : Matrix N V ℝ) (S : Finset V) (i : V) :
    resProjMatrix (colSpanRes A S (colVec A i)) A =
      colRestrict (resProjMatrix (colSpanRes A S (colVec A i)) A) (Finset.univ \ S) := by
  ext n j
  rw [colRestrict_apply]
  by_cases hj : j ∈ S
  · have hnot : j ∉ Finset.univ \ S := fun h ↦ (Finset.mem_sdiff.mp h).2 hj
    simp [hnot, resVecProj_colSpanRes_colVec_of_mem A i hj]
  · have hmem : j ∈ Finset.univ \ S := Finset.mem_sdiff.mpr ⟨Finset.mem_univ j, hj⟩
    simp [hmem]

theorem blockResProjMatrix_self_eq_colRestrict {N V : Type*} [Fintype N] [Fintype V]
    [DecidableEq V] (A : Matrix N V ℝ) (S I : Finset V) :
    blockResProjMatrix A S I A =
      colRestrict (blockResProjMatrix A S I A) (Finset.univ \ S) := by
  ext n j
  rw [colRestrict_apply]
  by_cases hj : j ∈ S
  · have hnot : j ∉ Finset.univ \ S := fun h ↦ (Finset.mem_sdiff.mp h).2 hj
    simp [hnot, blockResProj_colVec_of_mem A I hj]
  · have hmem : j ∈ Finset.univ \ S := Finset.mem_sdiff.mpr ⟨Finset.mem_univ j, hj⟩
    simp [hmem]

/-- Symmetric marginal return `marginalReturn (pruningObj A W) i S` summed over columns restricted
to unselected coordinates `Finset.univ \ S`. -/
theorem marginalReturn_pruningObj {N V M : Type*} [Fintype N] [Fintype V] [DecidableEq V]
    [Fintype M] (A : Matrix N V ℝ) (W : Matrix V M ℝ) (i : V) (S : Finset V) :
    marginalReturn (pruningObj A W) i S =
      ∑ m : M,
        ‖matVecLin (colRestrict (resProjMatrix (colSpanRes A S (colVec A i)) A)
          (Finset.univ \ S)) (colVec W m)‖ ^ 2 := by
  have heq : pruningObj A W = asymPruningObj A A W := funext (pruningObj_def A W)
  rw [heq, marginalReturn_asymPruningObj, ← resProjMatrix_colSpanRes_eq_colRestrict]

/-- Frobenius-norm form of `marginalReturn (pruningObj A W) i S` restricted to
`Finset.univ \ S`. -/
theorem marginalReturn_pruningObj_eq_frobenius {N V M : Type*} [Fintype N] [Fintype V]
    [DecidableEq V] [Fintype M] (A : Matrix N V ℝ) (W : Matrix V M ℝ) (i : V)
    (S : Finset V) :
    marginalReturn (pruningObj A W) i S =
      ‖colRestrict (resProjMatrix (colSpanRes A S (colVec A i)) A)
        (Finset.univ \ S) * W‖ ^ 2 := by
  rw [marginalReturn_pruningObj, frobenius_norm_sq_eq_sum_colVec]
  exact Finset.sum_congr rfl fun m _ ↦ by rw [colVec_mul]

/-- Factored rank-one representation of `marginalReturn (pruningObj A W) i S` summing strictly
over unselected indices `j ∈ Finset.univ \ S`. -/
theorem marginalReturn_pruningObj_eq_factored {N V M : Type*} [Fintype N] [Fintype V]
    [DecidableEq V] [Fintype M] (A : Matrix N V ℝ) (W : Matrix V M ℝ) (i : V)
    (S : Finset V) :
    marginalReturn (pruningObj A W) i S =
      ∑ m : M,
        (∑ j ∈ Finset.univ \ S,
          scalarLS (colSpanRes A S (colVec A i)) (colVec A j) * W j m) ^ 2 *
          ‖colSpanRes A S (colVec A i)‖ ^ 2 := by
  have heq : pruningObj A W = asymPruningObj A A W := funext (pruningObj_def A W)
  rw [heq, marginalReturn_asymPruningObj_eq_factored]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  congr 2
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ \ S))]
  intro j _ hj
  have hjS : j ∈ S := by
    by_contra hjS
    exact hj (Finset.mem_sdiff.mpr ⟨Finset.mem_univ j, hjS⟩)
  rw [scalarLS_colSpanRes_colVec_of_mem A i hjS, zero_mul]

/-- Symmetric block contraction `contractSetFn (pruningObj A W) S I` restricted to unselected
columns `Finset.univ \ S`. -/
theorem contractSetFn_pruningObj {N V M : Type*} [Fintype N] [Fintype V] [DecidableEq V]
    [Fintype M] (A : Matrix N V ℝ) (W : Matrix V M ℝ) (S I : Finset V) :
    contractSetFn (pruningObj A W) S I =
      ∑ m : M,
        ‖matVecLin (colRestrict (blockResProjMatrix A S I A) (Finset.univ \ S))
          (colVec W m)‖ ^ 2 := by
  have heq : pruningObj A W = asymPruningObj A A W := funext (pruningObj_def A W)
  rw [heq, contractSetFn_asymPruningObj, ← blockResProjMatrix_self_eq_colRestrict]

/-- Frobenius-norm form of `contractSetFn (pruningObj A W) S I`. -/
theorem contractSetFn_pruningObj_eq_frobenius {N V M : Type*} [Fintype N] [Fintype V]
    [DecidableEq V] [Fintype M] (A : Matrix N V ℝ) (W : Matrix V M ℝ) (S I : Finset V) :
    contractSetFn (pruningObj A W) S I =
      ‖colRestrict (blockResProjMatrix A S I A) (Finset.univ \ S) * W‖ ^ 2 := by
  rw [contractSetFn_pruningObj, frobenius_norm_sq_eq_sum_colVec]
  exact Finset.sum_congr rfl fun m _ ↦ by rw [colVec_mul]

/-- Marginal return of `asymChannelObj A B W block` on adjoining channel `c` to `S` expressed via
block residual projection onto `block c`. -/
theorem marginalReturn_asymChannelObj {N V V' M : Type*} [Fintype N] [DecidableEq V]
    [Fintype V'] [DecidableEq V'] [Fintype M] (A B : Matrix N V' ℝ) (W : Matrix V' M ℝ)
    (block : V → Finset V') (c : V) (S : Finset V) :
    marginalReturn (asymChannelObj A B W block) c S =
      ∑ m : M,
        ‖matVecLin (blockResProjMatrix B (channelMap block S) (block c) A) (colVec W m)‖ ^ 2 := by
  rw [marginalReturn_def, asymChannelObj_def, asymChannelObj_def, channelMap_insert,
    ← contractSetFn_def (asymPruningObj A B W) (channelMap block S) (block c),
    contractSetFn_asymPruningObj]

/-- Marginal return of `channelObj A W block` on adjoining channel `c` to `S` restricted to
`Finset.univ \ channelMap block S`. -/
theorem marginalReturn_channelObj {N V V' M : Type*} [Fintype N] [DecidableEq V] [Fintype V']
    [DecidableEq V'] [Fintype M] (A : Matrix N V' ℝ) (W : Matrix V' M ℝ)
    (block : V → Finset V') (c : V) (S : Finset V) :
    marginalReturn (channelObj A W block) c S =
      ∑ m : M,
        ‖matVecLin (colRestrict (blockResProjMatrix A (channelMap block S) (block c) A)
          (Finset.univ \ channelMap block S)) (colVec W m)‖ ^ 2 := by
  rw [marginalReturn_def, channelObj_def, channelObj_def, channelMap_insert,
    ← contractSetFn_def (pruningObj A W) (channelMap block S) (block c),
    contractSetFn_pruningObj]

/-- Self-inner-product identity `⟪colSpanRes D S y, y⟫ = ‖colSpanRes D S y‖ ^ 2`. -/
theorem inner_colSpanRes_self_right {N V : Type*} [Fintype N] [Fintype V] (D : Matrix N V ℝ)
    (S : Finset V) (y : EuclideanSpace ℝ N) :
    ⟪colSpanRes D S y, y⟫_ℝ = ‖colSpanRes D S y‖ ^ 2 := by
  nth_rw 2 [← colSpanProj_add_colSpanRes D S y]
  rw [inner_add_right, real_inner_comm (colSpanProj D S y) (colSpanRes D S y),
    inner_colSpanRes_eq_zero_of_mem (colSpanProj_mem D S y) y, zero_add,
    real_inner_self_eq_norm_sq]

/-- Unit scalar regression coefficient `scalarLS (colSpanRes D S y) y = 1` whenever
`colSpanRes D S y ≠ 0`. -/
theorem scalarLS_colSpanRes_self {N V : Type*} [Fintype N] [Fintype V] (D : Matrix N V ℝ)
    (S : Finset V) {y : EuclideanSpace ℝ N} (hr : colSpanRes D S y ≠ 0) :
    scalarLS (colSpanRes D S y) y = 1 := by
  have hnorm : ‖colSpanRes D S y‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hr)
  rw [scalarLS_of_ne_zero hr, inner_colSpanRes_self_right, div_self hnorm]

/-- Lower bound `sparseMinEigSq D (S.card + 1) ≤ ‖colSpanRes D S (colVec D i)‖ ^ 2` for every
unselected column `i ∉ S`. -/
theorem sparseMinEigSq_le_norm_sq_colSpanRes_colVec {N V : Type*} [Fintype N] [Fintype V]
    (D : Matrix N V ℝ) {S : Finset V} {i : V} (hi : i ∉ S) :
    sparseMinEigSq D (S.card + 1) ≤ ‖colSpanRes D S (colVec D i)‖ ^ 2 := by
  classical
  let v : EuclideanSpace ℝ V := indicatorVec {i} - sparseLS D S (colVec D i)
  have hv_supp : vecSupp v ⊆ insert i S := by
    rw [vecSupp_subset_iff]
    intro j hj
    have hji : j ≠ i := fun h ↦ hj (h ▸ Finset.mem_insert_self i S)
    have hjS : j ∉ S := fun h ↦ hj (Finset.mem_insert_of_mem h)
    simp [v, hji, sparseLS_apply_of_notMem D (colVec D i) hjS]
  have hv_l0 : v.l0Norm ≤ S.card + 1 := by
    rw [← card_vecSupp_eq_l0Norm]
    exact (Finset.card_le_card hv_supp).trans (Finset.card_insert_le i S)
  have hvi : v i = 1 := by
    simp [v, sparseLS_apply_of_notMem D (colVec D i) hi]
  have hv_norm : 1 ≤ ‖v‖ ^ 2 := by
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
    have hmem : i ∈ (Finset.univ : Finset V) := Finset.mem_univ i
    have hle := Finset.single_le_sum (f := fun j : V ↦ ‖v j‖ ^ 2)
      (fun _ _ ↦ sq_nonneg _) hmem
    simpa [Real.norm_eq_abs, sq_abs, hvi] using hle
  have hDv : matVecLin D v = colSpanRes D S (colVec D i) := by
    simp [v, map_sub, indicatorVec_singleton, matVecLin_single, colSpanRes_def]
  calc sparseMinEigSq D (S.card + 1)
      = sparseMinEigSq D (S.card + 1) * 1 := (mul_one _).symm
    _ ≤ sparseMinEigSq D (S.card + 1) * ‖v‖ ^ 2 :=
        mul_le_mul_of_nonneg_left hv_norm (sparseMinEigSq_nonneg D (S.card + 1))
    _ ≤ ‖matVecLin D v‖ ^ 2 := sparseMinEigSq_mul_norm_sq_le D hv_l0
    _ = ‖colSpanRes D S (colVec D i)‖ ^ 2 := by rw [hDv]

/-! ### 5. Incremental Greedy State Updates, Sparse Reweighting, and Operation-Count Bounds -/

/-- Replacing a target `y` by its cached residual `colSpanRes B S y` leaves the scalar regression
coefficient along `colSpanRes B S (colVec B i)` unchanged. -/
theorem scalarLS_colSpanRes_right {N V : Type*} [Fintype N] [Fintype V] (B : Matrix N V ℝ)
    (S : Finset V) (i : V) (y : EuclideanSpace ℝ N) :
    scalarLS (colSpanRes B S (colVec B i)) (colSpanRes B S y) =
      scalarLS (colSpanRes B S (colVec B i)) y := by
  rw [scalarLS_def, scalarLS_def]
  split_ifs with h0
  · rfl
  · congr 1
    rw [colSpanRes_def B S y, inner_sub_right,
      real_inner_comm (colSpanProj B S y) (colSpanRes B S (colVec B i)),
      inner_colSpanRes_eq_zero_of_mem (colSpanProj_mem B S y) (colVec B i), sub_zero]

/-- Replacing `y` by `colSpanRes B S y` leaves `resVecProj (colSpanRes B S (colVec B i))`
unchanged. -/
theorem resVecProj_colSpanRes_right {N V : Type*} [Fintype N] [Fintype V] (B : Matrix N V ℝ)
    (S : Finset V) (i : V) (y : EuclideanSpace ℝ N) :
    resVecProj (colSpanRes B S (colVec B i)) (colSpanRes B S y) =
      resVecProj (colSpanRes B S (colVec B i)) y := by
  rw [resVecProj_def, resVecProj_def, scalarLS_colSpanRes_right]

/-- Incremental rank-one update of `asymPruningObj A B W (insert i S)` from
`asymPruningObj A B W S` and the residual vector `colSpanRes B S (colVec B i)`. -/
theorem asymPruningObj_insert {N V M : Type*} [Fintype N] [Fintype V] [DecidableEq V]
    [Fintype M] (A B : Matrix N V ℝ) (W : Matrix V M ℝ) (S : Finset V) (i : V) :
    asymPruningObj A B W (insert i S) =
      asymPruningObj A B W S +
        ∑ m : M,
          (∑ j : V, scalarLS (colSpanRes B S (colVec B i)) (colVec A j) * W j m) ^ 2 *
            ‖colSpanRes B S (colVec B i)‖ ^ 2 := by
  rw [← add_marginalReturn (asymPruningObj A B W) i S, marginalReturn_asymPruningObj_eq_factored]

/-- Incremental rank-one update of `pruningObj A W (insert i S)` from `pruningObj A W S` summing
only over unselected columns `j ∈ Finset.univ \ S`. -/
theorem pruningObj_insert {N V M : Type*} [Fintype N] [Fintype V] [DecidableEq V]
    [Fintype M] (A : Matrix N V ℝ) (W : Matrix V M ℝ) (S : Finset V) (i : V) :
    pruningObj A W (insert i S) =
      pruningObj A W S +
        ∑ m : M,
          (∑ j ∈ Finset.univ \ S,
            scalarLS (colSpanRes A S (colVec A i)) (colVec A j) * W j m) ^ 2 *
            ‖colSpanRes A S (colVec A i)‖ ^ 2 := by
  rw [← add_marginalReturn (pruningObj A W) i S, marginalReturn_pruningObj_eq_factored]

/-- Complete single-iteration state transition for greedy subset selection: from cached minimizers
`xSb` of columns of `B` and `xSa` of columns of `A` on `S`, adjoining `i` updates the residual
`r_i = colVec B i - matVecLin B (xSb i)`, objective value, column projections, and least-squares
minimizers on `insert i S`. -/
theorem sparseLS_insert_step {N V M : Type*} [Fintype N] [Fintype V] [DecidableEq V]
    [Fintype M] (A B : Matrix N V ℝ) (W : Matrix V M ℝ) (S : Finset V) (i : V)
    {xSb xSa : V → EuclideanSpace ℝ V}
    (hxSb : ∀ j ∉ S, IsSparseLSMinimizer B S (colVec B j) (xSb j))
    (hxSa : ∀ j : V, IsSparseLSMinimizer B S (colVec A j) (xSa j)) (hi : i ∉ S) :
    let r := colVec B i - matVecLin B (xSb i)
    r = colSpanRes B S (colVec B i) ∧
      asymPruningObj A B W (insert i S) =
        asymPruningObj A B W S +
          ∑ m : M, (∑ j : V, scalarLS r (colVec A j) * W j m) ^ 2 * ‖r‖ ^ 2 ∧
      (∀ j ∉ insert i S,
        colSpanProj B (insert i S) (colVec B j) =
          matVecLin B (xSb j) + scalarLS r (colVec B j) • r ∧
        IsSparseLSMinimizer B (insert i S) (colVec B j)
          ((xSb j - scalarLS r (colVec B j) • xSb i) +
            scalarLS r (colVec B j) • indicatorVec {i})) ∧
      (∀ j : V,
        IsSparseLSMinimizer B (insert i S) (colVec A j)
          ((xSa j - scalarLS r (colVec A j) • xSb i) +
            scalarLS r (colVec A j) • indicatorVec {i})) := by
  intro r
  have hr : r = colSpanRes B S (colVec B i) := by
    dsimp only [r]
    rw [colSpanRes_def, (isSparseLSMinimizer_iff_proj.mp (hxSb i hi)).2]
  refine ⟨hr, ?_, fun j hj ↦ ?_, fun j ↦ ?_⟩
  · rw [hr, asymPruningObj_insert]
  · have hjS : j ∉ S := fun h ↦ hj (Finset.mem_insert_of_mem h)
    refine ⟨?_, ?_⟩
    · rw [colSpanProj_insert, (isSparseLSMinimizer_iff_proj.mp (hxSb j hjS)).2, hr,
        resVecProj_def]
    · rw [hr]
      exact isSparseLSMinimizer_insert (hxSb j hjS) (hxSb i hi)
        (scalarLS_isScalarLSMinimizer _ _)
  · rw [hr]
    exact isSparseLSMinimizer_insert (hxSa j) (hxSb i hi) (scalarLS_isScalarLSMinimizer _ _)

/-- Sparse row-restricted matrix-product formula for `optWeights`: rows `i ∈ S` equal the matrix
product row `∑ j : V, sparseLSMatrix A S i j * W j m`, while rows `i ∉ S` vanish. -/
theorem optWeights_apply_ite {N V M : Type*} [Fintype N] [Fintype V] [DecidableEq V]
    (A : Matrix N V ℝ) (W : Matrix V M ℝ) (S : Finset V) (i : V) (m : M) :
    optWeights A W S i m =
      if i ∈ S then ∑ j : V, sparseLSMatrix A S i j * W j m else 0 := by
  by_cases hi : i ∈ S
  · simp [hi, optWeights_def, Matrix.mul_apply]
  · rw [optWeights_eq_merge]
    simp [hi]

/-- Sparse row-restricted matrix-product formula for `asymOptWeights`: rows `i ∈ S` equal
`∑ j : V, asymSparseLSMatrix A B S i j * W j m`, while rows `i ∉ S` vanish. -/
theorem asymOptWeights_apply_ite {N V M : Type*} [Fintype N] [Fintype V] [DecidableEq V]
    (A B : Matrix N V ℝ) (W : Matrix V M ℝ) (S : Finset V) (i : V) (m : M) :
    asymOptWeights A B W S i m =
      if i ∈ S then ∑ j : V, asymSparseLSMatrix A B S i j * W j m else 0 := by
  rw [asymOptWeights_def, Matrix.mul_apply]
  by_cases hi : i ∈ S
  · simp [hi]
  · simp only [hi, ↓reduceIte, asymSparseLSMatrix_apply]
    exact Finset.sum_eq_zero fun j _ ↦ by simp [sparseLS_apply_of_notMem B _ hi]

theorem optWeights_apply_of_notMem {N V M : Type*} [Fintype N] [Fintype V]
    (A : Matrix N V ℝ) (W : Matrix V M ℝ) {S : Finset V} {i : V} (hi : i ∉ S) (m : M) :
    optWeights A W S i m = 0 := by
  classical
  rw [optWeights_apply_ite, ite_eq_right_iff.mpr fun h ↦ (hi h).elim]

theorem asymOptWeights_apply_of_notMem {N V M : Type*} [Fintype N] [Fintype V]
    (A B : Matrix N V ℝ) (W : Matrix V M ℝ) {S : Finset V} {i : V} (hi : i ∉ S) (m : M) :
    asymOptWeights A B W S i m = 0 := by
  classical
  rw [asymOptWeights_apply_ite, ite_eq_right_iff.mpr fun h ↦ (hi h).elim]

/-- Every column of `optWeights A W S` is supported inside `S`. -/
theorem vecSupp_colVec_optWeights_subset {N V M : Type*} [Fintype N] [Fintype V]
    (A : Matrix N V ℝ) (W : Matrix V M ℝ) (S : Finset V) (m : M) :
    vecSupp (colVec (optWeights A W S) m) ⊆ S := by
  rw [vecSupp_subset_iff]
  intro i hi
  rw [colVec_apply]
  exact optWeights_apply_of_notMem A W hi m

/-- Every column of `asymOptWeights A B W S` is supported inside `S`. -/
theorem vecSupp_colVec_asymOptWeights_subset {N V M : Type*} [Fintype N] [Fintype V]
    (A B : Matrix N V ℝ) (W : Matrix V M ℝ) (S : Finset V) (m : M) :
    vecSupp (colVec (asymOptWeights A B W S) m) ⊆ S := by
  rw [vecSupp_subset_iff]
  intro i hi
  rw [colVec_apply]
  exact asymOptWeights_apply_of_notMem A B W hi m

/-- Scalar floating-point operation count `2 * u * (n_next + n)` for evaluating one candidate's
factored marginal return over `u` unselected columns in sample dimension `n` and output width
`n_next`. -/
def greedyMarginalFlops (u n n_next : ℕ) : ℕ :=
  2 * u * (n_next + n)

theorem greedyMarginalFlops_def (u n n_next : ℕ) :
    greedyMarginalFlops u n n_next = 2 * u * (n_next + n) := by rfl

theorem greedyMarginalFlops_le {u n n_ℓ n_next : ℕ} (hu : u ≤ n_ℓ) :
    greedyMarginalFlops u n n_next ≤ 2 * n_ℓ * (n_next + n) := by
  rw [greedyMarginalFlops_def]
  exact Nat.mul_le_mul_right (n_next + n) (Nat.mul_le_mul_left 2 hu)

/-- Total scalar floating-point operation count of `min k n_ℓ` iterations of greedy subset
selection, summing candidate marginal evaluations, sparse coefficient updates, and inter-iteration
residual updates. -/
def greedyTotalFlops (k n n_ℓ n_next : ℕ) : ℕ :=
  ∑ t ∈ Finset.range (min k n_ℓ),
    ((n_ℓ - t) * greedyMarginalFlops (n_ℓ - t) n n_next +
      2 * (n_ℓ - t) * t +
      if t + 1 < min k n_ℓ then 2 * (n_ℓ - t - 1) * n else 0)

theorem greedyTotalFlops_def (k n n_ℓ n_next : ℕ) :
    greedyTotalFlops k n n_ℓ n_next =
      ∑ t ∈ Finset.range (min k n_ℓ),
        ((n_ℓ - t) * greedyMarginalFlops (n_ℓ - t) n n_next +
          2 * (n_ℓ - t) * t +
          if t + 1 < min k n_ℓ then 2 * (n_ℓ - t - 1) * n else 0) := by rfl

/-- Polynomial operation-count bound for `k`-step greedy subset selection:
`greedyTotalFlops k n n_ℓ n_next ≤ 2 * k * n_ℓ ^ 2 * (n_next + n + k)`. -/
theorem greedyTotalFlops_le (k n n_ℓ n_next : ℕ) :
    greedyTotalFlops k n n_ℓ n_next ≤ 2 * k * n_ℓ ^ 2 * (n_next + n + k) := by
  rw [greedyTotalFlops_def]
  set m := min k n_ℓ
  have hmk : m ≤ k := Nat.min_le_left k n_ℓ
  have hmn : m ≤ n_ℓ := Nat.min_le_right k n_ℓ
  rcases m.eq_zero_or_pos with hm0 | hm_pos
  · simp [hm0]
  · obtain ⟨m', hm'⟩ := Nat.exists_eq_add_one.mpr hm_pos
    have hsplit : ∑ t ∈ Finset.range m,
        ((n_ℓ - t) * greedyMarginalFlops (n_ℓ - t) n n_next + 2 * (n_ℓ - t) * t +
          if t + 1 < m then 2 * (n_ℓ - t - 1) * n else 0) =
        (∑ t ∈ Finset.range m, 2 * (n_ℓ - t) ^ 2 * n_next) +
          ((∑ t ∈ Finset.range m, 2 * (n_ℓ - t) ^ 2 * n) +
            ∑ t ∈ Finset.range m, if t + 1 < m then 2 * (n_ℓ - t - 1) * n else 0) +
          ∑ t ∈ Finset.range m, 2 * (n_ℓ - t) * t := by
      simp only [greedyMarginalFlops_def, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      ring
    have h1 : ∑ t ∈ Finset.range m, 2 * (n_ℓ - t) ^ 2 * n_next ≤
        2 * k * n_ℓ ^ 2 * n_next := by
      calc ∑ t ∈ Finset.range m, 2 * (n_ℓ - t) ^ 2 * n_next
          ≤ ∑ _ ∈ Finset.range m, 2 * n_ℓ ^ 2 * n_next :=
            Finset.sum_le_sum fun t _ ↦
              Nat.mul_le_mul_right n_next
                (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left (Nat.sub_le n_ℓ t) 2))
        _ = m * (2 * n_ℓ ^ 2 * n_next) := by simp
        _ ≤ k * (2 * n_ℓ ^ 2 * n_next) := Nat.mul_le_mul_right _ hmk
        _ = 2 * k * n_ℓ ^ 2 * n_next := by ring
    have h2 : (∑ t ∈ Finset.range m, 2 * (n_ℓ - t) ^ 2 * n) +
        (∑ t ∈ Finset.range m, if t + 1 < m then 2 * (n_ℓ - t - 1) * n else 0) ≤
        2 * k * n_ℓ ^ 2 * n := by
      rw [hm', Finset.sum_range_succ' (fun t ↦ 2 * (n_ℓ - t) ^ 2 * n) m',
        Finset.sum_range_succ (fun t ↦ if t + 1 < m' + 1 then 2 * (n_ℓ - t - 1) * n else 0) m']
      simp only [Nat.sub_zero, lt_self_iff_false, ↓reduceIte, add_zero]
      have hpair : (∑ t ∈ Finset.range m', 2 * (n_ℓ - (t + 1)) ^ 2 * n) +
          (∑ t ∈ Finset.range m', if t + 1 < m' + 1 then 2 * (n_ℓ - t - 1) * n else 0) ≤
          ∑ _ ∈ Finset.range m', 2 * n_ℓ ^ 2 * n := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun t ht ↦ ?_
        have htm : t < m' := Finset.mem_range.mp ht
        have hcond : t + 1 < m' + 1 := Nat.succ_lt_succ htm
        rw [ite_eq_left_iff.mpr fun h ↦ (h hcond).elim]
        have hsub : n_ℓ - (t + 1) = n_ℓ - t - 1 := rfl
        rw [hsub]
        have hw_lt : n_ℓ - t - 1 < n_ℓ := by omega
        have hw_sq : (n_ℓ - t - 1) ^ 2 + (n_ℓ - t - 1) ≤ n_ℓ ^ 2 := by
          nlinarith
        calc 2 * (n_ℓ - t - 1) ^ 2 * n + 2 * (n_ℓ - t - 1) * n
            = 2 * ((n_ℓ - t - 1) ^ 2 + (n_ℓ - t - 1)) * n := by ring
          _ ≤ 2 * n_ℓ ^ 2 * n :=
              Nat.mul_le_mul_right n (Nat.mul_le_mul_left 2 hw_sq)
      have hsum_m' : (∑ _ ∈ Finset.range m', 2 * n_ℓ ^ 2 * n) + 2 * n_ℓ ^ 2 * n =
          m * (2 * n_ℓ ^ 2 * n) := by
        rw [Finset.sum_const, Finset.card_range, smul_eq_mul, hm']
        ring
      calc (∑ t ∈ Finset.range m', 2 * (n_ℓ - (t + 1)) ^ 2 * n + 2 * n_ℓ ^ 2 * n) +
            (∑ t ∈ Finset.range m', if t + 1 < m' + 1 then 2 * (n_ℓ - t - 1) * n else 0)
          = ((∑ t ∈ Finset.range m', 2 * (n_ℓ - (t + 1)) ^ 2 * n) +
              (∑ t ∈ Finset.range m', if t + 1 < m' + 1 then 2 * (n_ℓ - t - 1) * n else 0)) +
              2 * n_ℓ ^ 2 * n := by ring
        _ ≤ (∑ _ ∈ Finset.range m', 2 * n_ℓ ^ 2 * n) + 2 * n_ℓ ^ 2 * n :=
            Nat.add_le_add_right hpair _
        _ = m * (2 * n_ℓ ^ 2 * n) := hsum_m'
        _ ≤ k * (2 * n_ℓ ^ 2 * n) := Nat.mul_le_mul_right _ hmk
        _ = 2 * k * n_ℓ ^ 2 * n := by ring
    have h3 : ∑ t ∈ Finset.range m, 2 * (n_ℓ - t) * t ≤ 2 * k * n_ℓ ^ 2 * k := by
      have hn1 : 1 ≤ n_ℓ := hm_pos.trans_le hmn
      have hnn : n_ℓ ≤ n_ℓ ^ 2 := by nlinarith
      calc ∑ t ∈ Finset.range m, 2 * (n_ℓ - t) * t
          ≤ ∑ _ ∈ Finset.range m, 2 * n_ℓ ^ 2 * k := by
            refine Finset.sum_le_sum fun t ht ↦ ?_
            have htk : t ≤ k := (Finset.mem_range.mp ht).le.trans hmk
            have hnt : n_ℓ - t ≤ n_ℓ ^ 2 := (Nat.sub_le n_ℓ t).trans hnn
            exact Nat.mul_le_mul (Nat.mul_le_mul_left 2 hnt) htk
        _ = m * (2 * n_ℓ ^ 2 * k) := by simp
        _ ≤ k * (2 * n_ℓ ^ 2 * k) := Nat.mul_le_mul_right _ hmk
        _ = 2 * k * n_ℓ ^ 2 * k := by ring
    rw [hsplit]
    calc (∑ t ∈ Finset.range m, 2 * (n_ℓ - t) ^ 2 * n_next) +
          ((∑ t ∈ Finset.range m, 2 * (n_ℓ - t) ^ 2 * n) +
            ∑ t ∈ Finset.range m, if t + 1 < m then 2 * (n_ℓ - t - 1) * n else 0) +
          ∑ t ∈ Finset.range m, 2 * (n_ℓ - t) * t
        ≤ 2 * k * n_ℓ ^ 2 * n_next + 2 * k * n_ℓ ^ 2 * n + 2 * k * n_ℓ ^ 2 * k :=
          Nat.add_le_add (Nat.add_le_add h1 h2) h3
      _ = 2 * k * n_ℓ ^ 2 * (n_next + n + k) := by ring

/-- Scalar floating-point operation count `2 * s * n_ℓ * n_next` for computing the `s` active rows
of `optWeights` or `asymOptWeights` at the end of greedy selection. -/
def reweightFlops (s n_ℓ n_next : ℕ) : ℕ :=
  2 * s * n_ℓ * n_next

theorem reweightFlops_def (s n_ℓ n_next : ℕ) :
    reweightFlops s n_ℓ n_next = 2 * s * n_ℓ * n_next := by rfl

/-- Operation-count bound `reweightFlops S.card n_ℓ n_next ≤ 2 * k * n_ℓ * n_next` whenever
`S.card ≤ k`. -/
theorem reweightFlops_le {V : Type*} {S : Finset V} {k : ℕ} (hS : S.card ≤ k)
    (n_ℓ n_next : ℕ) :
    reweightFlops S.card n_ℓ n_next ≤ 2 * k * n_ℓ * n_next := by
  rw [reweightFlops_def]
  exact Nat.mul_le_mul_right n_next
    (Nat.mul_le_mul_right n_ℓ (Nat.mul_le_mul_left 2 hS))

end Papers.arxiv_2203_04940
