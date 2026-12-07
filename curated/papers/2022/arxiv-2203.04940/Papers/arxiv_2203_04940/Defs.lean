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

public import PaperLib.Optimization.SparseSphere.Basic
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import TauCeti.Analysis.Matrix.EuclideanLin
public import TauCeti.Analysis.Matrix.Frobenius

import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Topology.Compactness.Compact

/-!
# Core Matrix, Sparse Eigenvalue, and Orthogonal Projection Primitives

Foundational matrix-column primitives, sparse unit spheres, sparse extremal singular-value
squares, orthogonal subspace projections, and sparse least-squares regression characterizations for
`arXiv:2203.04940v1` under standard Lean axioms:

* **Matrix and sparse-sphere primitives**: Euclidean column extraction `colVec`, matrix-vector
  linear map `matVecLin` (matching `Matrix.toEuclideanLin` without requiring `[DecidableEq]`),
  column restriction `colRestrict` ($X_S$), indicator vectors `indicatorVec` ($\mathbf{1}_S$),
  support finsets `vecSupp`, sparse unit spheres `sparseUnitSphere`, and sparse extremal
  singular-value squares `sparseMinEigSq` and `sparseMaxEigSq` with compactness, attainment,
  homogeneous quadratic bounds, and column linear-independence characterizations.
* **Subspace orthogonal projection and sparse least squares**: support subspaces `suppSubspace`,
  restricted column spaces `colSubspace`, orthogonal projections `colSpanProj` ($\mathrm{proj}_S$)
  and residuals `colSpanRes` ($R_S$), sparse least-squares optimality `IsSparseLSMinimizer`, normal
  equations, and canonical coefficient map `sparseLS`.

## Main declarations

* `Papers.arxiv_2203_04940.colVec`, `Papers.arxiv_2203_04940.colRestrict`,
  `Papers.arxiv_2203_04940.matVecLin`, `Papers.arxiv_2203_04940.euclidRestrict`,
  `Papers.arxiv_2203_04940.vecSupp`
* `Papers.arxiv_2203_04940.sparseUnitSphere`, `Papers.arxiv_2203_04940.sparseMinEigSq`,
  `Papers.arxiv_2203_04940.sparseMaxEigSq`,
  `Papers.arxiv_2203_04940.sparseMinEigSq_pos_iff_linearIndependent`
* `Papers.arxiv_2203_04940.colSubspace`, `Papers.arxiv_2203_04940.colSpanProj`,
  `Papers.arxiv_2203_04940.colSpanRes`, `Papers.arxiv_2203_04940.IsSparseLSMinimizer`,
  `Papers.arxiv_2203_04940.isSparseLSMinimizer_iff_proj`,
  `Papers.arxiv_2203_04940.isSparseLSMinimizer_iff_normal_eq`,
  `Papers.arxiv_2203_04940.sparseLS`

## Source correspondence

* `onelayer-neurons.tex`: sparse extremal singular
  values `sparseMinEigSq` and `sparseMaxEigSq`, column-space projection `colSpanProj` and residual
  `colSpanRes`, and sparse least-squares minimizers `IsSparseLSMinimizer` and `sparseLS`.

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2203_04940

open scoped BigOperators InnerProductSpace Matrix Matrix.Norms.Frobenius

/-! ### 1. Matrix Columns, Column Restriction, Support, and Frobenius Norm Identities -/

/-- The `j`-th column of a real matrix `D : Matrix N V ℝ` viewed in `EuclideanSpace ℝ N`. -/
noncomputable def colVec {N V : Type*} (D : Matrix N V ℝ) (j : V) : EuclideanSpace ℝ N :=
  WithLp.toLp 2 (D.col j)

theorem colVec_def {N V : Type*} (D : Matrix N V ℝ) (j : V) :
    colVec D j = WithLp.toLp 2 (D.col j) := by rfl

@[simp]
theorem colVec_apply {N V : Type*} (D : Matrix N V ℝ) (j : V) (i : N) :
    colVec D j i = D i j := by rfl

@[simp]
theorem colVec_zero {N V : Type*} (j : V) : colVec (0 : Matrix N V ℝ) j = 0 := by
  ext i; rfl

@[simp]
theorem colVec_add {N V : Type*} (A B : Matrix N V ℝ) (j : V) :
    colVec (A + B) j = colVec A j + colVec B j := by
  ext i; rfl

@[simp]
theorem colVec_sub {N V : Type*} (A B : Matrix N V ℝ) (j : V) :
    colVec (A - B) j = colVec A j - colVec B j := by
  ext i; rfl

@[simp]
theorem colVec_smul {N V : Type*} (c : ℝ) (A : Matrix N V ℝ) (j : V) :
    colVec (c • A) j = c • colVec A j := by
  ext i; rfl

/-- Column-restricted matrix $D_S$ retaining columns in `S` and zeroing columns outside `S`. -/
noncomputable def colRestrict {N V : Type*} (D : Matrix N V ℝ) (S : Finset V) : Matrix N V ℝ :=
  by classical exact Matrix.of fun i j ↦ if j ∈ S then D i j else 0

theorem colRestrict_def {N V : Type*} [DecidableEq V] (D : Matrix N V ℝ) (S : Finset V) :
    colRestrict D S = Matrix.of fun i j ↦ if j ∈ S then D i j else 0 := by
  unfold colRestrict; congr 1; ext i j; by_cases h : j ∈ S <;> simp [h]

@[simp]
theorem colRestrict_apply {N V : Type*} [DecidableEq V] (D : Matrix N V ℝ) (S : Finset V)
    (i : N) (j : V) :
    colRestrict D S i j = if j ∈ S then D i j else 0 := by
  rw [colRestrict_def, Matrix.of_apply]

@[simp]
theorem colRestrict_empty {N V : Type*} (D : Matrix N V ℝ) : colRestrict D ∅ = 0 := by
  classical ext i j; simp

@[simp]
theorem colRestrict_univ {N V : Type*} [Fintype V] (D : Matrix N V ℝ) :
    colRestrict D Finset.univ = D := by
  classical ext i j; simp

@[simp]
theorem colVec_colRestrict {N V : Type*} [DecidableEq V] (D : Matrix N V ℝ) (S : Finset V)
    (j : V) :
    colVec (colRestrict D S) j = if j ∈ S then colVec D j else 0 := by
  ext i; by_cases hj : j ∈ S <;> simp [hj]

/-- Indicator vector $\mathbf{1}_S \in \mathbb{R}^V$ with entry `1` on `S` and `0` outside `S`. -/
noncomputable def indicatorVec {V : Type*} (S : Finset V) : EuclideanSpace ℝ V :=
  by classical exact WithLp.toLp 2 fun j ↦ if j ∈ S then (1 : ℝ) else 0

@[simp]
theorem indicatorVec_apply {V : Type*} [DecidableEq V] (S : Finset V) (j : V) :
    indicatorVec S j = if j ∈ S then 1 else 0 := by
  unfold indicatorVec
  rw [WithLp.ofLp_toLp]
  by_cases h : j ∈ S <;> simp [h]

theorem indicatorVec_singleton {V : Type*} [DecidableEq V] (i : V) :
    indicatorVec ({i} : Finset V) = EuclideanSpace.single i 1 := by
  ext j
  rw [indicatorVec_apply, PiLp.single_apply]
  by_cases h : j = i <;> simp [h]

/-- Coordinate truncation `[x]_S` of `x : EuclideanSpace ℝ V` onto `S : Finset V`. -/
noncomputable def euclidRestrict {V : Type*} (S : Finset V) (x : EuclideanSpace ℝ V) :
    EuclideanSpace ℝ V :=
  by classical exact WithLp.toLp 2 fun j ↦ if j ∈ S then x j else 0

@[simp]
theorem euclidRestrict_apply {V : Type*} [DecidableEq V] (S : Finset V) (x : EuclideanSpace ℝ V)
    (j : V) :
    euclidRestrict S x j = if j ∈ S then x j else 0 := by
  unfold euclidRestrict
  rw [WithLp.ofLp_toLp]
  by_cases h : j ∈ S <;> simp [h]

/-- Support finset $\{j \in V \mid x_j \neq 0\}$ of `x : EuclideanSpace ℝ V`. -/
noncomputable def vecSupp {V : Type*} [Fintype V] (x : EuclideanSpace ℝ V) : Finset V :=
  by classical exact Finset.univ.filter fun j ↦ x j ≠ 0

@[simp]
theorem mem_vecSupp_iff {V : Type*} [Fintype V] {x : EuclideanSpace ℝ V} {j : V} :
    j ∈ vecSupp x ↔ x j ≠ 0 := by
  classical simp [vecSupp]

@[simp]
theorem card_vecSupp_eq_l0Norm {V : Type*} [Fintype V] (x : EuclideanSpace ℝ V) :
    (vecSupp x).card = x.l0Norm := by
  classical simp [vecSupp, EuclideanSpace.l0Norm_def]

@[simp]
theorem vecSupp_zero {V : Type*} [Fintype V] : vecSupp (0 : EuclideanSpace ℝ V) = ∅ := by
  ext j; simp

theorem vecSupp_subset_iff {V : Type*} [Fintype V] {x : EuclideanSpace ℝ V} {S : Finset V} :
    vecSupp x ⊆ S ↔ ∀ j, j ∉ S → x j = 0 := by
  constructor
  · intro h j hj
    by_contra hne
    exact hj (h (mem_vecSupp_iff.mpr hne))
  · intro h j hj
    by_contra hjS
    exact mem_vecSupp_iff.mp hj (h j hjS)

theorem vecSupp_euclidRestrict_subset {V : Type*} [Fintype V] (S : Finset V)
    (x : EuclideanSpace ℝ V) :
    vecSupp (euclidRestrict S x) ⊆ S := by
  classical
  rw [vecSupp_subset_iff]
  intro j hj
  simp [hj]

theorem norm_sq_euclidRestrict {V : Type*} [Fintype V] (S : Finset V) (x : EuclideanSpace ℝ V) :
    ‖euclidRestrict S x‖ ^ 2 = ∑ j ∈ S, (x j) ^ 2 := by
  classical
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
  simp only [Real.norm_eq_abs, sq_abs, euclidRestrict_apply]
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ S)]
  have h1 : Finset.univ.filter (· ∈ S) = S := by ext j; simp
  have h2 : ∑ j ∈ Finset.univ.filter (fun j ↦ j ∉ S),
      (if j ∈ S then x j else 0) ^ 2 = 0 :=
    Finset.sum_eq_zero fun j hj ↦ by
      have hj' : j ∉ S := (Finset.mem_filter.mp hj).2
      simp [hj']
  rw [h2, add_zero, h1]
  exact Finset.sum_congr rfl fun j hj ↦ by simp [hj]

/-- Matrix-vector linear map `EuclideanSpace ℝ V →ₗ[ℝ] EuclideanSpace ℝ N` induced by
`D : Matrix N V ℝ` without requiring `[DecidableEq V]`. -/
noncomputable def matVecLin {N V : Type*} [Fintype V] (D : Matrix N V ℝ) :
    EuclideanSpace ℝ V →ₗ[ℝ] EuclideanSpace ℝ N :=
  (WithLp.linearEquiv 2 ℝ (N → ℝ)).symm.toLinearMap.comp
    (D.mulVecLin.comp (WithLp.linearEquiv 2 ℝ (V → ℝ)).toLinearMap)

@[simp]
theorem matVecLin_apply_apply {N V : Type*} [Fintype V] (D : Matrix N V ℝ)
    (x : EuclideanSpace ℝ V) (i : N) :
    matVecLin D x i = ∑ j : V, D i j * x j := by
  rfl

/-- Bridge identifying `matVecLin D` with `Matrix.toEuclideanLin D` when `[DecidableEq V]` is
present. -/
theorem matVecLin_eq_toEuclideanLin {N V : Type*} [Fintype V] [DecidableEq V]
    (D : Matrix N V ℝ) :
    matVecLin D = D.toEuclideanLin := by
  ext x i
  simp [Matrix.toEuclideanLin, Matrix.mulVec, dotProduct]

theorem matVecLin_apply_eq_sum {N V : Type*} [Fintype V] (D : Matrix N V ℝ)
    (x : EuclideanSpace ℝ V) :
    matVecLin D x = ∑ j : V, x j • colVec D j := by
  ext i
  simp [Finset.sum_apply, mul_comm]

@[simp]
theorem matVecLin_single {N V : Type*} [Fintype V] [DecidableEq V] (D : Matrix N V ℝ)
    (j : V) (c : ℝ) :
    matVecLin D (EuclideanSpace.single j c) = c • colVec D j := by
  ext i
  rw [matVecLin_apply_apply]
  simp [PiLp.smul_apply, smul_eq_mul, mul_comm]

theorem matVecLin_colRestrict {N V : Type*} [Fintype V] (D : Matrix N V ℝ) (S : Finset V)
    (x : EuclideanSpace ℝ V) :
    matVecLin (colRestrict D S) x = matVecLin D (euclidRestrict S x) := by
  classical
  ext i
  simp only [matVecLin_apply_apply, colRestrict_apply, euclidRestrict_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases hj : j ∈ S <;> simp [hj]

theorem matVecLin_colRestrict_of_supp_subset {N V : Type*} [Fintype V] {D : Matrix N V ℝ}
    {S : Finset V} {x : EuclideanSpace ℝ V} (hx : vecSupp x ⊆ S) :
    matVecLin (colRestrict D S) x = matVecLin D x := by
  classical
  rw [matVecLin_colRestrict]
  congr 1
  ext j
  by_cases hj : j ∈ S
  · simp [hj]
  · simp [hj, vecSupp_subset_iff.mp hx j hj]

/-- The squared Frobenius norm of `X : Matrix N M ℝ` equals the sum of squared Euclidean norms of
its columns. -/
theorem frobenius_norm_sq_eq_sum_colVec {N M : Type*} [Fintype N] [Fintype M]
    (X : Matrix N M ℝ) :
    ‖X‖ ^ 2 = ∑ m : M, ‖colVec X m‖ ^ 2 := by
  have hsum : ∀ m : M, ‖colVec X m‖ ^ 2 = ∑ i : N, (X i m) ^ 2 := fun m ↦ by
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
    simp [Real.norm_eq_abs, sq_abs]
  have hfrob : ‖X‖ ^ 2 = ∑ i : N, ∑ m : M, (X i m) ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_real_inner_eq_sum_mul]
    simp [sq]
  rw [hfrob, Finset.sum_comm]
  exact Finset.sum_congr rfl fun m _ ↦ (hsum m).symm

theorem colVec_mul {N V M : Type*} [Fintype V] (A : Matrix N V ℝ) (W : Matrix V M ℝ) (m : M) :
    colVec (A * W) m = matVecLin A (colVec W m) := by
  ext i
  simp [Matrix.mul_apply]

theorem inner_matVecLin_left {N V : Type*} [Fintype N] [Fintype V] (D : Matrix N V ℝ)
    (x : EuclideanSpace ℝ V) (y : EuclideanSpace ℝ N) :
    ⟪matVecLin D x, y⟫_ℝ = ⟪x, matVecLin Dᵀ y⟫_ℝ := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, matVecLin_apply_apply,
    Matrix.transpose_apply, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  ring

/-! ### 2. Sparse Unit Spheres and Sparse Extremal Eigenvalues -/

/-- The `m`-sparse Euclidean unit sphere
$\{z \in \mathbb{R}^V \mid \|z\|_2 = 1,\; \|z\|_0 \le m\}$. -/
def sparseUnitSphere (V : Type*) [Fintype V] (m : ℕ) : Set (EuclideanSpace ℝ V) :=
  {z : EuclideanSpace ℝ V | ‖z‖ = 1 ∧ z.l0Norm ≤ m}

@[simp]
theorem mem_sparseUnitSphere_iff {V : Type*} [Fintype V] {m : ℕ} {z : EuclideanSpace ℝ V} :
    z ∈ sparseUnitSphere V m ↔ ‖z‖ = 1 ∧ z.l0Norm ≤ m := by rfl

/-- Sparse minimum squared singular value $\min_{\|z\|_2 = 1, \|z\|_0 \le m} \|D z\|_2^2$. -/
noncomputable def sparseMinEigSq {N V : Type*} [Fintype N] [Fintype V]
    (D : Matrix N V ℝ) (m : ℕ) : ℝ :=
  sInf ((fun z : EuclideanSpace ℝ V ↦ ‖matVecLin D z‖ ^ 2) '' sparseUnitSphere V m)

/-- Sparse maximum squared singular value $\max_{\|z\|_2 = 1, \|z\|_0 \le m} \|D z\|_2^2$. -/
noncomputable def sparseMaxEigSq {N V : Type*} [Fintype N] [Fintype V]
    (D : Matrix N V ℝ) (m : ℕ) : ℝ :=
  sSup ((fun z : EuclideanSpace ℝ V ↦ ‖matVecLin D z‖ ^ 2) '' sparseUnitSphere V m)

theorem sparseMinEigSq_def {N V : Type*} [Fintype N] [Fintype V] (D : Matrix N V ℝ) (m : ℕ) :
    sparseMinEigSq D m =
      sInf ((fun z : EuclideanSpace ℝ V ↦ ‖matVecLin D z‖ ^ 2) '' sparseUnitSphere V m) := by
  rfl

theorem sparseMaxEigSq_def {N V : Type*} [Fintype N] [Fintype V] (D : Matrix N V ℝ) (m : ℕ) :
    sparseMaxEigSq D m =
      sSup ((fun z : EuclideanSpace ℝ V ↦ ‖matVecLin D z‖ ^ 2) '' sparseUnitSphere V m) := by
  rfl

/-- The `m`-sparse unit sphere is nonempty whenever `V` is nonempty and `1 ≤ m`. -/
theorem sparseUnitSphere_nonempty {V : Type*} [Fintype V] [Nonempty V] {m : ℕ} (hm : 1 ≤ m) :
    (sparseUnitSphere V m).Nonempty := by
  classical
  obtain ⟨j₀⟩ := ‹Nonempty V›
  refine ⟨EuclideanSpace.single j₀ (1 : ℝ), ?_⟩
  rw [mem_sparseUnitSphere_iff]
  refine ⟨by simp, ?_⟩
  rw [EuclideanSpace.l0Norm_single_of_ne_zero j₀ one_ne_zero]
  exact hm

/-- The `m`-sparse unit sphere is compact on any finite index type `V`. -/
theorem isCompact_sparseUnitSphere {V : Type*} [Fintype V] (m : ℕ) :
    IsCompact (sparseUnitSphere V m) := by
  classical
  have heq : sparseUnitSphere V m =
      ⋃ S ∈ (Finset.univ : Finset (Finset V)).filter (fun S ↦ S.card ≤ m),
        Metric.sphere (0 : EuclideanSpace ℝ V) 1 ∩ {z | ∀ j ∉ S, z j = 0} := by
    ext z
    simp only [mem_sparseUnitSphere_iff, Set.mem_iUnion, Finset.mem_filter, Finset.mem_univ,
      true_and, Set.mem_inter_iff, mem_sphere_zero_iff_norm, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨hz1, hzm⟩
      refine ⟨vecSupp z, by simpa using hzm, hz1, vecSupp_subset_iff.mp subset_rfl⟩
    · rintro ⟨S, hSm, hz1, hzS⟩
      refine ⟨hz1, ?_⟩
      rw [← card_vecSupp_eq_l0Norm]
      exact (Finset.card_le_card (vecSupp_subset_iff.mpr hzS)).trans hSm
  rw [heq]
  refine Finset.isCompact_biUnion _ fun S _ ↦ (isCompact_sphere 0 1).inter_right ?_
  have hcl : {z : EuclideanSpace ℝ V | ∀ j ∉ S, z j = 0} =
      ⋂ j ∈ Finset.univ.filter (· ∉ S), {z : EuclideanSpace ℝ V | z j = 0} := by
    ext z; simp
  rw [hcl]
  exact isClosed_biInter fun j _ ↦ isClosed_eq (PiLp.continuous_apply 2 _ j) continuous_const

/-- `sparseMinEigSq D m` is attained on `sparseUnitSphere V m` whenever `[Nonempty V]` and
`1 ≤ m`. -/
theorem exists_mem_sparseUnitSphere_eq_sparseMinEigSq {N V : Type*} [Fintype N] [Fintype V]
    [Nonempty V] (D : Matrix N V ℝ) {m : ℕ} (hm : 1 ≤ m) :
    ∃ z ∈ sparseUnitSphere V m, ‖matVecLin D z‖ ^ 2 = sparseMinEigSq D m := by
  have hcomp : IsCompact ((fun z : EuclideanSpace ℝ V ↦ ‖matVecLin D z‖ ^ 2) ''
      sparseUnitSphere V m) :=
    (isCompact_sparseUnitSphere m).image
      (((matVecLin D).continuous_of_finiteDimensional.norm).pow 2)
  have hne := (sparseUnitSphere_nonempty (V := V) hm).image
    (fun z : EuclideanSpace ℝ V ↦ ‖matVecLin D z‖ ^ 2)
  exact hcomp.sInf_mem hne

/-- `sparseMaxEigSq D m` is attained on `sparseUnitSphere V m` whenever `[Nonempty V]` and
`1 ≤ m`. -/
theorem exists_mem_sparseUnitSphere_eq_sparseMaxEigSq {N V : Type*} [Fintype N] [Fintype V]
    [Nonempty V] (D : Matrix N V ℝ) {m : ℕ} (hm : 1 ≤ m) :
    ∃ z ∈ sparseUnitSphere V m, ‖matVecLin D z‖ ^ 2 = sparseMaxEigSq D m := by
  have hcomp : IsCompact ((fun z : EuclideanSpace ℝ V ↦ ‖matVecLin D z‖ ^ 2) ''
      sparseUnitSphere V m) :=
    (isCompact_sparseUnitSphere m).image
      (((matVecLin D).continuous_of_finiteDimensional.norm).pow 2)
  have hne := (sparseUnitSphere_nonempty (V := V) hm).image
    (fun z : EuclideanSpace ℝ V ↦ ‖matVecLin D z‖ ^ 2)
  exact hcomp.sSup_mem hne

theorem sparseMinEigSq_nonneg {N V : Type*} [Fintype N] [Fintype V]
    (D : Matrix N V ℝ) (m : ℕ) : 0 ≤ sparseMinEigSq D m :=
  Real.sInf_nonneg fun _ ⟨_, _, heq⟩ ↦ heq ▸ sq_nonneg _

theorem sparseMaxEigSq_nonneg {N V : Type*} [Fintype N] [Fintype V] [Nonempty V]
    (D : Matrix N V ℝ) {m : ℕ} (hm : 1 ≤ m) :
    0 ≤ sparseMaxEigSq D m := by
  obtain ⟨z, _, heq⟩ := exists_mem_sparseUnitSphere_eq_sparseMaxEigSq D hm
  rw [← heq]
  exact sq_nonneg _

/-- Homogeneous lower bound: for any `z` with `z.l0Norm ≤ m`,
`sparseMinEigSq D m * ‖z‖ ^ 2 ≤ ‖D z‖ ^ 2`. -/
theorem sparseMinEigSq_mul_norm_sq_le {N V : Type*} [Fintype N] [Fintype V] (D : Matrix N V ℝ)
    {m : ℕ} {z : EuclideanSpace ℝ V} (hz : z.l0Norm ≤ m) :
    sparseMinEigSq D m * ‖z‖ ^ 2 ≤ ‖matVecLin D z‖ ^ 2 := by
  by_cases hz0 : z = 0
  · simp [hz0]
  · have hn : 0 < ‖z‖ := norm_pos_iff.mpr hz0
    let u : EuclideanSpace ℝ V := (‖z‖)⁻¹ • z
    have hu_mem : u ∈ sparseUnitSphere V m := by
      rw [mem_sparseUnitSphere_iff]
      refine ⟨?_, ?_⟩
      · rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hn.le), inv_mul_cancel₀ hn.ne']
      · rw [EuclideanSpace.l0Norm_smul_of_ne_zero (inv_ne_zero hn.ne')]
        exact hz
    have hbdd : BddBelow ((fun w : EuclideanSpace ℝ V ↦ ‖matVecLin D w‖ ^ 2) ''
        sparseUnitSphere V m) := ⟨0, fun _ ⟨_, _, heq⟩ ↦ heq ▸ sq_nonneg _⟩
    have hle : sparseMinEigSq D m ≤ ‖matVecLin D u‖ ^ 2 :=
      csInf_le hbdd ⟨u, hu_mem, rfl⟩
    have hDu : ‖matVecLin D u‖ ^ 2 = (‖z‖ ^ 2)⁻¹ * ‖matVecLin D z‖ ^ 2 := by
      simp only [u, map_smul, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hn.le), mul_pow,
        inv_pow]
    rw [mul_comm]
    exact (le_inv_mul_iff₀ (sq_pos_of_pos hn)).mp (hle.trans_eq hDu)

/-- Homogeneous upper bound: for `[Nonempty V]`, `1 ≤ m`, and `z.l0Norm ≤ m`,
`‖D z‖ ^ 2 ≤ sparseMaxEigSq D m * ‖z‖ ^ 2`. -/
theorem norm_sq_le_sparseMaxEigSq_mul_norm_sq {N V : Type*} [Fintype N] [Fintype V] [Nonempty V]
    (D : Matrix N V ℝ) {m : ℕ} (hm : 1 ≤ m) {z : EuclideanSpace ℝ V} (hz : z.l0Norm ≤ m) :
    ‖matVecLin D z‖ ^ 2 ≤ sparseMaxEigSq D m * ‖z‖ ^ 2 := by
  have _ := ‹Nonempty V›
  have _ := hm
  by_cases hz0 : z = 0
  · simp [hz0]
  · have hn : 0 < ‖z‖ := norm_pos_iff.mpr hz0
    let u : EuclideanSpace ℝ V := (‖z‖)⁻¹ • z
    have hu_mem : u ∈ sparseUnitSphere V m := by
      rw [mem_sparseUnitSphere_iff]
      refine ⟨?_, ?_⟩
      · rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hn.le), inv_mul_cancel₀ hn.ne']
      · rw [EuclideanSpace.l0Norm_smul_of_ne_zero (inv_ne_zero hn.ne')]
        exact hz
    have hcomp : IsCompact ((fun w : EuclideanSpace ℝ V ↦ ‖matVecLin D w‖ ^ 2) ''
        sparseUnitSphere V m) :=
      (isCompact_sparseUnitSphere m).image
        (((matVecLin D).continuous_of_finiteDimensional.norm).pow 2)
    have hle : ‖matVecLin D u‖ ^ 2 ≤ sparseMaxEigSq D m :=
      le_csSup hcomp.bddAbove ⟨u, hu_mem, rfl⟩
    have hDu : ‖matVecLin D u‖ ^ 2 = (‖z‖ ^ 2)⁻¹ * ‖matVecLin D z‖ ^ 2 := by
      simp only [u, map_smul, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hn.le), mul_pow,
        inv_pow]
    have h1 : (‖z‖ ^ 2)⁻¹ * ‖matVecLin D z‖ ^ 2 ≤ sparseMaxEigSq D m := hDu ▸ hle
    have h2 := mul_le_mul_of_nonneg_left h1 (sq_nonneg ‖z‖)
    rwa [mul_inv_cancel_left₀ (pow_ne_zero 2 hn.ne'), mul_comm (‖z‖ ^ 2)] at h2

theorem sparseMinEigSq_anti {N V : Type*} [Fintype N] [Fintype V] [Nonempty V]
    (D : Matrix N V ℝ) {m₁ m₂ : ℕ} (hm₁ : 1 ≤ m₁) (hle : m₁ ≤ m₂) :
    sparseMinEigSq D m₂ ≤ sparseMinEigSq D m₁ := by
  obtain ⟨z, hz, heq⟩ := exists_mem_sparseUnitSphere_eq_sparseMinEigSq D hm₁
  rw [mem_sparseUnitSphere_iff] at hz
  rw [← heq, ← mul_one (sparseMinEigSq D m₂), ← one_pow 2, ← hz.1]
  exact sparseMinEigSq_mul_norm_sq_le D (hz.2.trans hle)

theorem sparseMaxEigSq_mono {N V : Type*} [Fintype N] [Fintype V] [Nonempty V]
    (D : Matrix N V ℝ) {m₁ m₂ : ℕ} (hm₁ : 1 ≤ m₁) (hle : m₁ ≤ m₂) :
    sparseMaxEigSq D m₁ ≤ sparseMaxEigSq D m₂ := by
  obtain ⟨z, hz, heq⟩ := exists_mem_sparseUnitSphere_eq_sparseMaxEigSq D hm₁
  rw [mem_sparseUnitSphere_iff] at hz
  rw [← heq]
  have h := norm_sq_le_sparseMaxEigSq_mul_norm_sq D (hm₁.trans hle) (hz.2.trans hle)
  rwa [hz.1, one_pow, mul_one] at h

theorem sparseMinEigSq_le_sparseMaxEigSq {N V : Type*} [Fintype N] [Fintype V] [Nonempty V]
    (D : Matrix N V ℝ) {m : ℕ} (hm : 1 ≤ m) :
    sparseMinEigSq D m ≤ sparseMaxEigSq D m := by
  obtain ⟨z, hz, heq⟩ := exists_mem_sparseUnitSphere_eq_sparseMinEigSq D hm
  rw [mem_sparseUnitSphere_iff] at hz
  have h := norm_sq_le_sparseMaxEigSq_mul_norm_sq D hm hz.2
  rwa [heq, hz.1, one_pow, mul_one] at h

/-- `sparseMaxEigSq D m > 0` whenever `D ≠ 0` and `1 ≤ m`. -/
theorem sparseMaxEigSq_pos_of_ne_zero {N V : Type*} [Fintype N] [Fintype V] [Nonempty V]
    {D : Matrix N V ℝ} (hD : D ≠ 0) {m : ℕ} (hm : 1 ≤ m) :
    0 < sparseMaxEigSq D m := by
  classical
  have hex : ∃ i j, D i j ≠ 0 := by
    by_contra hall; push Not at hall
    exact hD (Matrix.ext hall)
  obtain ⟨i, j, hij⟩ := hex
  let z := EuclideanSpace.single j (1 : ℝ)
  have hz_norm : ‖z‖ = 1 := by simp [z]
  have hz_l0 : z.l0Norm ≤ m := by
    rw [EuclideanSpace.l0Norm_single_of_ne_zero j one_ne_zero]; exact hm
  have hDz : matVecLin D z ≠ 0 := by
    intro h0
    have hi : matVecLin D z i = 0 := by rw [h0]; rfl
    rw [matVecLin_single, one_smul, colVec_apply] at hi
    exact hij hi
  have hpos : 0 < ‖matVecLin D z‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hDz)
  have hle := norm_sq_le_sparseMaxEigSq_mul_norm_sq D hm hz_l0
  rw [hz_norm, one_pow, mul_one] at hle
  exact hpos.trans_le hle

/-- `sparseMinEigSq D m > 0` if and only if every subset `S` of size `≤ m` indexes linearly
independent columns of `D`. -/
theorem sparseMinEigSq_pos_iff_linearIndependent {N V : Type*} [Fintype N] [Fintype V]
    [Nonempty V] (D : Matrix N V ℝ) {m : ℕ} (hm : 1 ≤ m) :
    0 < sparseMinEigSq D m ↔
      ∀ S : Finset V, S.card ≤ m → LinearIndependent ℝ (fun j : S ↦ colVec D j.1) := by
  classical
  constructor
  · intro hpos S hSm
    rw [Fintype.linearIndependent_iff]
    intro g hg j
    let z : EuclideanSpace ℝ V := WithLp.toLp 2 fun v ↦ if hv : v ∈ S then g ⟨v, hv⟩ else 0
    have hz_supp : vecSupp z ⊆ S := by
      rw [vecSupp_subset_iff]
      intro v hv; simp [z, hv]
    have hz_l0 : z.l0Norm ≤ m := by
      rw [← card_vecSupp_eq_l0Norm]
      exact (Finset.card_le_card hz_supp).trans hSm
    have hDz : matVecLin D z = 0 := by
      rw [matVecLin_apply_eq_sum, ← Finset.sum_subset (Finset.subset_univ S)]
      · rw [← Finset.sum_attach S (fun v ↦ z v • colVec D v), Finset.attach_eq_univ, ← hg]
        refine Finset.sum_congr rfl fun v _ ↦ ?_
        simp [z, v.2]
      · intro v _ hv; simp [z, hv]
    have hle := sparseMinEigSq_mul_norm_sq_le D hz_l0
    rw [hDz, norm_zero, zero_pow two_ne_zero] at hle
    have hnorm0 : ‖z‖ ^ 2 = 0 :=
      le_antisymm (nonpos_of_mul_nonpos_right hle hpos) (sq_nonneg _)
    have hz0 : z = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm0)
    have hj : z j.1 = 0 := by rw [hz0]; rfl
    simpa [z, j.2] using hj
  · intro hli
    obtain ⟨z, hz, heq⟩ := exists_mem_sparseUnitSphere_eq_sparseMinEigSq D hm
    rcases mem_sparseUnitSphere_iff.mp hz with ⟨hz1, hzm⟩
    rw [← heq]
    refine sq_pos_of_pos (norm_pos_iff.mpr fun hDz ↦ ?_)
    let S := vecSupp z
    have hSm : S.card ≤ m := by rwa [card_vecSupp_eq_l0Norm]
    have hlin := Fintype.linearIndependent_iff.mp (hli S hSm) (fun j : S ↦ z j.1)
    have hsum : ∑ j : S, z j.1 • colVec D j.1 = 0 := by
      rw [← Finset.attach_eq_univ, Finset.sum_attach S (fun v ↦ z v • colVec D v),
        Finset.sum_subset (Finset.subset_univ S), ← matVecLin_apply_eq_sum]
      · exact hDz
      · intro v _ hv
        have hv0 : z v = 0 := by_contra fun hne ↦ hv (mem_vecSupp_iff.mpr hne)
        simp [hv0]
    have hall0 : z = 0 := by
      ext v
      by_cases hv : v ∈ S
      · exact hlin hsum ⟨v, hv⟩
      · exact by_contra fun hne ↦ hv (mem_vecSupp_iff.mpr hne)
    rw [hall0, norm_zero] at hz1
    exact zero_ne_one hz1

/-! ### 3. Orthogonal Projections, Sparse Least Squares, and Normal Equations -/

/-- Coordinate subspace $\{x \in \mathbb{R}^V \mid \forall j \notin S,\; x_j = 0\}$. -/
def suppSubspace (V : Type*) (S : Finset V) : Submodule ℝ (EuclideanSpace ℝ V) where
  carrier := {x | ∀ j ∉ S, x j = 0}
  add_mem' ha hb j hj := by simp [ha j hj, hb j hj]
  zero_mem' j _ := rfl
  smul_mem' c _ hx j hj := by simp [hx j hj]

@[simp]
theorem mem_suppSubspace_iff {V : Type*} {S : Finset V} {x : EuclideanSpace ℝ V} :
    x ∈ suppSubspace V S ↔ ∀ j ∉ S, x j = 0 := by rfl

/-- Column subspace $\mathrm{col}(D_S) \subseteq \mathbb{R}^N$ spanned by `{colVec D j | j ∈ S}`. -/
noncomputable def colSubspace {N V : Type*} [Fintype V] (D : Matrix N V ℝ) (S : Finset V) :
    Submodule ℝ (EuclideanSpace ℝ N) :=
  (suppSubspace V S).map (matVecLin D)

theorem mem_colSubspace_iff {N V : Type*} [Fintype V] {D : Matrix N V ℝ} {S : Finset V}
    {u : EuclideanSpace ℝ N} :
    u ∈ colSubspace D S ↔ ∃ x : EuclideanSpace ℝ V, (∀ j ∉ S, x j = 0) ∧ matVecLin D x = u := by
  rfl

theorem colVec_mem_colSubspace {N V : Type*} [Fintype V] (D : Matrix N V ℝ) {S : Finset V}
    {j : V} (hj : j ∈ S) :
    colVec D j ∈ colSubspace D S := by
  classical
  rw [mem_colSubspace_iff]
  refine ⟨EuclideanSpace.single j 1, fun v hv ↦ ?_, ?_⟩
  · have hvj : v ≠ j := fun h ↦ hv (h ▸ hj)
    simp [hvj]
  · simp

theorem colSubspace_mono {N V : Type*} [Fintype V] (D : Matrix N V ℝ) {S T : Finset V}
    (hST : S ⊆ T) :
    colSubspace D S ≤ colSubspace D T :=
  Submodule.map_mono fun _ hx j hj ↦ hx j fun hjS ↦ hj (hST hjS)

@[simp]
theorem colSubspace_empty {N V : Type*} [Fintype V] (D : Matrix N V ℝ) :
    colSubspace D ∅ = ⊥ := by
  rw [eq_bot_iff]
  intro u hu
  rcases mem_colSubspace_iff.mp hu with ⟨x, hx, rfl⟩
  have hx0 : x = 0 := by ext j; exact hx j (Finset.notMem_empty j)
  simp [hx0]

/-- Orthogonal projection $\mathrm{proj}_S(y)$ onto the column space $\mathrm{col}(D_S)$. -/
noncomputable def colSpanProj {N V : Type*} [Fintype N] [Fintype V] (D : Matrix N V ℝ)
    (S : Finset V) :
    EuclideanSpace ℝ N →L[ℝ] EuclideanSpace ℝ N :=
  (colSubspace D S).starProjection

theorem colSpanProj_def {N V : Type*} [Fintype N] [Fintype V] (D : Matrix N V ℝ)
    (S : Finset V) :
    colSpanProj D S = (colSubspace D S).starProjection := by rfl

/-- Least-squares residual $R_S(y) = y - \mathrm{proj}_S(y)$. -/
noncomputable def colSpanRes {N V : Type*} [Fintype N] [Fintype V] (D : Matrix N V ℝ)
    (S : Finset V) (y : EuclideanSpace ℝ N) :
    EuclideanSpace ℝ N :=
  y - colSpanProj D S y

theorem colSpanRes_def {N V : Type*} [Fintype N] [Fintype V] (D : Matrix N V ℝ)
    (S : Finset V) (y : EuclideanSpace ℝ N) :
    colSpanRes D S y = y - colSpanProj D S y := by rfl

@[simp]
theorem colSpanProj_add_colSpanRes {N V : Type*} [Fintype N] [Fintype V] (D : Matrix N V ℝ)
    (S : Finset V) (y : EuclideanSpace ℝ N) :
    colSpanProj D S y + colSpanRes D S y = y := add_sub_cancel _ _

theorem colSpanProj_mem {N V : Type*} [Fintype N] [Fintype V] (D : Matrix N V ℝ)
    (S : Finset V) (y : EuclideanSpace ℝ N) :
    colSpanProj D S y ∈ colSubspace D S :=
  Submodule.starProjection_apply_mem (colSubspace D S) y

@[simp]
theorem colSpanProj_empty {N V : Type*} [Fintype N] [Fintype V] (D : Matrix N V ℝ)
    (y : EuclideanSpace ℝ N) :
    colSpanProj D ∅ y = 0 := by
  simp [colSpanProj]

@[simp]
theorem colSpanRes_empty {N V : Type*} [Fintype N] [Fintype V] (D : Matrix N V ℝ)
    (y : EuclideanSpace ℝ N) :
    colSpanRes D ∅ y = y := by
  simp [colSpanRes]

theorem colSpanProj_eq_self_of_mem {N V : Type*} [Fintype N] [Fintype V] {D : Matrix N V ℝ}
    {S : Finset V} {u : EuclideanSpace ℝ N} (hu : u ∈ colSubspace D S) :
    colSpanProj D S u = u :=
  Submodule.starProjection_eq_self_iff.mpr hu

@[simp]
theorem colSpanRes_of_mem {N V : Type*} [Fintype N] [Fintype V] {D : Matrix N V ℝ}
    {S : Finset V} {u : EuclideanSpace ℝ N} (hu : u ∈ colSubspace D S) :
    colSpanRes D S u = 0 := by
  rw [colSpanRes_def, colSpanProj_eq_self_of_mem hu, sub_self]

/-- Orthogonality of the residual $R_S(y)$ to every vector in $\mathrm{col}(D_S)$. -/
theorem inner_colSpanRes_eq_zero_of_mem {N V : Type*} [Fintype N] [Fintype V]
    {D : Matrix N V ℝ} {S : Finset V} {u : EuclideanSpace ℝ N} (hu : u ∈ colSubspace D S)
    (y : EuclideanSpace ℝ N) :
    ⟪u, colSpanRes D S y⟫_ℝ = 0 := by
  have hmem : colSpanRes D S y ∈ (colSubspace D S)ᗮ :=
    Submodule.sub_starProjection_mem_orthogonal y
  exact (Submodule.mem_orthogonal (colSubspace D S) _).mp hmem u hu

/-- Self-adjointness of orthogonal projection onto $\mathrm{col}(D_S)$. -/
theorem inner_colSpanProj_left {N V : Type*} [Fintype N] [Fintype V] (D : Matrix N V ℝ)
    (S : Finset V) (x y : EuclideanSpace ℝ N) :
    ⟪colSpanProj D S x, y⟫_ℝ = ⟪x, colSpanProj D S y⟫_ℝ := by
  have h1 := inner_colSpanRes_eq_zero_of_mem (colSpanProj_mem D S x) y
  have h2 := inner_colSpanRes_eq_zero_of_mem (colSpanProj_mem D S y) x
  rw [colSpanRes_def, inner_sub_right, sub_eq_zero] at h1 h2
  calc ⟪colSpanProj D S x, y⟫_ℝ
      = ⟪colSpanProj D S x, colSpanProj D S y⟫_ℝ := h1
    _ = ⟪colSpanProj D S y, colSpanProj D S x⟫_ℝ := real_inner_comm _ _
    _ = ⟪colSpanProj D S y, x⟫_ℝ := h2.symm
    _ = ⟪x, colSpanProj D S y⟫_ℝ := real_inner_comm _ _

/-- Normal equation orthogonality: $\langle d_j, R_S(y) \rangle = 0$ for every $j \in S$. -/
theorem inner_colVec_colSpanRes_eq_zero {N V : Type*} [Fintype N] [Fintype V] (D : Matrix N V ℝ)
    {S : Finset V} {j : V} (hj : j ∈ S) (y : EuclideanSpace ℝ N) :
    ⟪colVec D j, colSpanRes D S y⟫_ℝ = 0 :=
  inner_colSpanRes_eq_zero_of_mem (colVec_mem_colSubspace D hj) y

/-- Pythagorean decomposition $\|y\|_2^2 = \|\mathrm{proj}_S(y)\|_2^2 + \|R_S(y)\|_2^2$. -/
theorem norm_sq_eq_colSpanProj_add_colSpanRes {N V : Type*} [Fintype N] [Fintype V]
    (D : Matrix N V ℝ) (S : Finset V) (y : EuclideanSpace ℝ N) :
    ‖y‖ ^ 2 = ‖colSpanProj D S y‖ ^ 2 + ‖colSpanRes D S y‖ ^ 2 := by
  have horth : ⟪colSpanProj D S y, colSpanRes D S y⟫_ℝ = 0 :=
    inner_colSpanRes_eq_zero_of_mem (colSpanProj_mem D S y) y
  have hy : y = colSpanProj D S y + colSpanRes D S y := (add_sub_cancel _ _).symm
  conv_lhs => rw [hy]
  rw [norm_add_sq_real, horth, mul_zero, add_zero]

/-- Orthogonal projection does not increase Euclidean norm. -/
theorem norm_colSpanProj_le {N V : Type*} [Fintype N] [Fintype V] (D : Matrix N V ℝ)
    (S : Finset V) (y : EuclideanSpace ℝ N) :
    ‖colSpanProj D S y‖ ≤ ‖y‖ := by
  have hsq : ‖colSpanProj D S y‖ ^ 2 ≤ ‖y‖ ^ 2 := by
    linarith [norm_sq_eq_colSpanProj_add_colSpanRes D S y, sq_nonneg ‖colSpanRes D S y‖]
  rw [sq, sq] at hsq
  exact nonneg_le_nonneg_of_sq_le_sq (norm_nonneg _) hsq

/-- Monotonicity of residual norms: if $S \subseteq T$, then $\|R_T(y)\|_2 \le \|R_S(y)\|_2$. -/
theorem norm_colSpanRes_anti {N V : Type*} [Fintype N] [Fintype V] (D : Matrix N V ℝ)
    {S T : Finset V} (hST : S ⊆ T) (y : EuclideanSpace ℝ N) :
    ‖colSpanRes D T y‖ ≤ ‖colSpanRes D S y‖ := by
  have hmem : colSpanProj D S y ∈ colSubspace D T :=
    colSubspace_mono D hST (colSpanProj_mem D S y)
  have hdiff : colSpanProj D T y - colSpanProj D S y ∈ colSubspace D T :=
    (colSubspace D T).sub_mem (colSpanProj_mem D T y) hmem
  have horth : ⟪colSpanRes D T y, colSpanProj D T y - colSpanProj D S y⟫_ℝ = 0 := by
    rw [real_inner_comm]
    exact inner_colSpanRes_eq_zero_of_mem hdiff y
  have hdecomp : colSpanRes D S y =
      colSpanRes D T y + (colSpanProj D T y - colSpanProj D S y) := by
    simp [colSpanRes_def]
  have hsq : ‖colSpanRes D T y‖ ^ 2 ≤ ‖colSpanRes D S y‖ ^ 2 := by
    rw [hdecomp, norm_add_sq_real, horth, mul_zero, add_zero]
    linarith [sq_nonneg ‖colSpanProj D T y - colSpanProj D S y‖]
  rw [sq, sq] at hsq
  exact nonneg_le_nonneg_of_sq_le_sq (norm_nonneg _) hsq

/-- Predicate `x ∈ argmin_{supp(z) ⊆ S} ‖y - D z‖_2^2` for sparse least-squares regression. -/
def IsSparseLSMinimizer {N V : Type*} [Fintype N] [Fintype V] (D : Matrix N V ℝ) (S : Finset V)
    (y : EuclideanSpace ℝ N) (x : EuclideanSpace ℝ V) : Prop :=
  (∀ j ∉ S, x j = 0) ∧
    ∀ z : EuclideanSpace ℝ V, (∀ j ∉ S, z j = 0) →
      ‖y - matVecLin D x‖ ^ 2 ≤ ‖y - matVecLin D z‖ ^ 2

theorem isSparseLSMinimizer_iff {N V : Type*} [Fintype N] [Fintype V] {D : Matrix N V ℝ}
    {S : Finset V} {y : EuclideanSpace ℝ N} {x : EuclideanSpace ℝ V} :
    IsSparseLSMinimizer D S y x ↔
      (∀ j ∉ S, x j = 0) ∧
        ∀ z : EuclideanSpace ℝ V, (∀ j ∉ S, z j = 0) →
          ‖y - matVecLin D x‖ ^ 2 ≤ ‖y - matVecLin D z‖ ^ 2 := by rfl

/-- Characterization of sparse least-squares minimizers via `colSpanProj`. -/
theorem isSparseLSMinimizer_iff_proj {N V : Type*} [Fintype N] [Fintype V] {D : Matrix N V ℝ}
    {S : Finset V} {y : EuclideanSpace ℝ N} {x : EuclideanSpace ℝ V} :
    IsSparseLSMinimizer D S y x ↔
      (∀ j ∉ S, x j = 0) ∧ matVecLin D x = colSpanProj D S y := by
  rw [isSparseLSMinimizer_iff]
  constructor
  · rintro ⟨hxS, hmin⟩
    refine ⟨hxS, ?_⟩
    obtain ⟨x₀, hx₀S, hx₀_eq⟩ := mem_colSubspace_iff.mp (colSpanProj_mem D S y)
    have hle : ‖y - matVecLin D x‖ ^ 2 ≤ ‖colSpanRes D S y‖ ^ 2 := by
      rw [colSpanRes_def, ← hx₀_eq]
      exact hmin x₀ hx₀S
    have hmem_diff : matVecLin D x - colSpanProj D S y ∈ colSubspace D S :=
      (colSubspace D S).sub_mem (mem_colSubspace_iff.mpr ⟨x, hxS, rfl⟩) (colSpanProj_mem D S y)
    have horth : ⟪colSpanRes D S y, colSpanProj D S y - matVecLin D x⟫_ℝ = 0 := by
      rw [real_inner_comm, ← neg_sub (matVecLin D x), inner_neg_left,
        inner_colSpanRes_eq_zero_of_mem hmem_diff y, neg_zero]
    have hpyth : ‖y - matVecLin D x‖ ^ 2 =
        ‖colSpanRes D S y‖ ^ 2 + ‖colSpanProj D S y - matVecLin D x‖ ^ 2 := by
      have hsplit : y - matVecLin D x =
          colSpanRes D S y + (colSpanProj D S y - matVecLin D x) := by
        simp [colSpanRes_def]
      rw [hsplit, norm_add_sq_real, horth, mul_zero, add_zero]
    have hzero : ‖colSpanProj D S y - matVecLin D x‖ ^ 2 = 0 :=
      le_antisymm (by linarith) (sq_nonneg _)
    exact (sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hzero))).symm
  · rintro ⟨hxS, hproj⟩
    refine ⟨hxS, fun z hzS ↦ ?_⟩
    rw [hproj]
    have hmem_diff : colSpanProj D S y - matVecLin D z ∈ colSubspace D S :=
      (colSubspace D S).sub_mem (colSpanProj_mem D S y) (mem_colSubspace_iff.mpr ⟨z, hzS, rfl⟩)
    have horth : ⟪colSpanRes D S y, colSpanProj D S y - matVecLin D z⟫_ℝ = 0 := by
      rw [real_inner_comm]
      exact inner_colSpanRes_eq_zero_of_mem hmem_diff y
    have hsplit : y - matVecLin D z =
        colSpanRes D S y + (colSpanProj D S y - matVecLin D z) := by
      simp [colSpanRes_def]
    have hexp : ‖y - matVecLin D z‖ ^ 2 =
        ‖colSpanRes D S y‖ ^ 2 + ‖colSpanProj D S y - matVecLin D z‖ ^ 2 := by
      rw [hsplit, norm_add_sq_real, horth, mul_zero, add_zero]
    rw [← colSpanRes_def, hexp]
    linarith [sq_nonneg ‖colSpanProj D S y - matVecLin D z‖]

/-- Characterization of sparse least-squares minimizers via normal equations
$D_S^\top (D x - y) = 0$. -/
theorem isSparseLSMinimizer_iff_normal_eq {N V : Type*} [Fintype N] [Fintype V]
    {D : Matrix N V ℝ} {S : Finset V} {y : EuclideanSpace ℝ N} {x : EuclideanSpace ℝ V} :
    IsSparseLSMinimizer D S y x ↔
      (∀ j ∉ S, x j = 0) ∧ ∀ j ∈ S, ⟪colVec D j, matVecLin D x - y⟫_ℝ = 0 := by
  rw [isSparseLSMinimizer_iff_proj]
  constructor
  · rintro ⟨hxS, hproj⟩
    refine ⟨hxS, fun j hj ↦ ?_⟩
    rw [hproj, ← neg_sub y, inner_neg_right, ← colSpanRes_def,
      inner_colVec_colSpanRes_eq_zero D hj y, neg_zero]
  · rintro ⟨hxS, hnorm⟩
    refine ⟨hxS, ?_⟩
    symm
    refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero
      (mem_colSubspace_iff.mpr ⟨x, hxS, rfl⟩) ?_
    intro u hu
    rcases mem_colSubspace_iff.mp hu with ⟨z, hzS, rfl⟩
    rw [real_inner_comm, matVecLin_apply_eq_sum D z, sum_inner]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    by_cases hj : j ∈ S
    · rw [real_inner_smul_left, ← neg_sub (matVecLin D x), inner_neg_right, hnorm j hj,
        neg_zero, mul_zero]
    · simp [hzS j hj]

/-- Every target `y` admits a sparse least-squares minimizer supported on `S`. -/
theorem exists_isSparseLSMinimizer {N V : Type*} [Fintype N] [Fintype V] (D : Matrix N V ℝ)
    (S : Finset V) (y : EuclideanSpace ℝ N) :
    ∃ x : EuclideanSpace ℝ V, IsSparseLSMinimizer D S y x := by
  obtain ⟨x, hxS, hx_eq⟩ := mem_colSubspace_iff.mp (colSpanProj_mem D S y)
  exact ⟨x, isSparseLSMinimizer_iff_proj.mpr ⟨hxS, hx_eq⟩⟩

/-- Canonical sparse least-squares coefficient vector $x^S(y) \in \mathbb{R}^V$. -/
noncomputable def sparseLS {N V : Type*} [Fintype N] [Fintype V] (D : Matrix N V ℝ)
    (S : Finset V) (y : EuclideanSpace ℝ N) : EuclideanSpace ℝ V :=
  by classical exact if S = ∅ then 0 else Classical.choose (exists_isSparseLSMinimizer D S y)

theorem sparseLS_isSparseLSMinimizer {N V : Type*} [Fintype N] [Fintype V] (D : Matrix N V ℝ)
    (S : Finset V) (y : EuclideanSpace ℝ N) :
    IsSparseLSMinimizer D S y (sparseLS D S y) := by
  classical
  unfold sparseLS
  split_ifs with h0
  · subst h0
    exact isSparseLSMinimizer_iff_proj.mpr ⟨fun _ _ ↦ rfl, by simp⟩
  · exact Classical.choose_spec (exists_isSparseLSMinimizer D S y)

@[simp]
theorem sparseLS_apply_of_notMem {N V : Type*} [Fintype N] [Fintype V] (D : Matrix N V ℝ)
    {S : Finset V} (y : EuclideanSpace ℝ N) {j : V} (hj : j ∉ S) :
    sparseLS D S y j = 0 :=
  ((isSparseLSMinimizer_iff.mp (sparseLS_isSparseLSMinimizer D S y)).1) j hj

@[simp]
theorem matVecLin_sparseLS {N V : Type*} [Fintype N] [Fintype V] (D : Matrix N V ℝ)
    (S : Finset V) (y : EuclideanSpace ℝ N) :
    matVecLin D (sparseLS D S y) = colSpanProj D S y :=
  (isSparseLSMinimizer_iff_proj.mp (sparseLS_isSparseLSMinimizer D S y)).2

@[simp]
theorem sparseLS_empty {N V : Type*} [Fintype N] [Fintype V] (D : Matrix N V ℝ)
    (y : EuclideanSpace ℝ N) :
    sparseLS D ∅ y = 0 := by
  classical
  unfold sparseLS
  simp

end Papers.arxiv_2203_04940
