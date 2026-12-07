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

public import PaperLib.LinearAlgebra.Matrix.CirculantSpectral
public import PaperLib.LinearAlgebra.Matrix.ConsensusProjection
public import Mathlib.Analysis.Convex.DoublyStochasticMatrix

/-!
# Multi-Agent Consensus Framework, Disagreement Contraction, and Norm-Threshold Dynamics

This module formalizes the control-theoretic consensus and token-budget framework of
James Flagg and Esteban A. Hernandez-Vargas, *A Control-Theoretic Approach for Resource-Aware
Consensus in Multi-Agent AI* (`arXiv:2608.25099v1`), covering Preliminaries, the Multi-Agent
Systems Consensus Framework, and the spectral calculation of consensus-contraction rates for
symmetric and circulant weight matrices.

## Main declarations

All declarations live in `namespace Papers.arxiv_2608_25099`:

* **Communication links and consensus manifold**:
  * `commEdges`, `transpose_mulVec_one_of_mem_doublyStochastic`.
  * `consensusManifold`, `mem_consensusManifold_iff_rows_eq`,
    `mul_eq_right_of_mem_rowStochastic_of_mem_consensusManifold`,
    `mul_mem_consensusManifold_of_mem_rowStochastic`,
    `mul_mem_consensusManifold_of_mem_doublyStochastic`.
* **Average matrix, disagreement subspace, orthogonal projection, and disagreement level**:
  * `avgMatrix`, `consensusProjMatrix_eq_one_sub_avgMatrix`,
    `eq_avgMatrix_mul_add_consensusProjMatrix_mul`.
  * `allOnesEuclid`, `disagreementSubspace`, `mem_disagreementSubspace`,
    `toEuclideanLin_consensusProjMatrix_mem_disagreementSubspace`,
    `toEuclideanLin_consensusProjMatrix_eq_self_of_mem`,
    `starProjection_disagreementSubspace_apply`, `norm_toEuclideanLin_consensusProjMatrix_le`.
  * `disagreementLevel`, `disagreementLevel_sq`, `disagreementLevel_eq_sqrt_sum_col_norm_sq`,
    `disagreementLevel_eq_zero_iff_mem_consensusManifold`,
    `disagreementLevel_pos_iff_notMem_consensusManifold`.
* **Consensus-contraction rate and doubly stochastic invariance**:
  * `consensusContractionRate`, `norm_toEuclideanLin_le_consensusContractionRate`,
    `consensusContractionRate_le_of_bound`, `isLeast_nonneg_consensusContractionRate`,
    `isLeast_consensusContractionRate`, `IsConsensusContracting`,
    `norm_toEuclideanLin_le_of_mem_doublyStochastic`,
    `consensusContractionRate_le_one_of_mem_doublyStochastic`.
  * `toEuclideanLin_mem_disagreementSubspace_of_mem_doublyStochastic`,
    `avgMatrix_mul_of_mem_doublyStochastic`, `mul_avgMatrix_of_mem_doublyStochastic`,
    `avgMatrix_mul_mul_of_mem_doublyStochastic`,
    `consensusProjMatrix_mul_comm_of_mem_doublyStochastic`, `disagreementLevel_mul_le`,
    `disagreementLevel_pow_mul_le`, `disagreementLevel_mul_lt_of_isConsensusContracting`,
    `disagreementLevel_mul_le_of_mem_doublyStochastic`.
* **Switched belief/budget trajectories, norm-threshold switching, and safe set**:
  * `switchedBeliefTraj`, `disagreementLevel_switchedBeliefTraj_succ_le`, `switchedBudgetTraj`,
    `switchedBudgetTraj_eq_sub_sum`.
  * `normThresholdMode`, `normThresholdBelief`, `normThresholdSignal`, `normThresholdBudget`,
    `normThresholdState`, `normThresholdBelief_eq_switchedBeliefTraj`,
    `disagreementLevel_normThresholdBelief_succ_le_of_gt`,
    `disagreementLevel_normThresholdBelief_succ_le_of_le`,
    `disagreementLevel_normThresholdBelief_antitone`.
  * `epsConsensusSafeSet`, `mem_epsConsensusSafeSet`.
* **Spectral and Discrete Fourier Transform formulas for contraction rates**:
  * `consensusContractionRate_eq_of_bound_and_eigenvector`,
    `exists_eigenvector_mem_disagreementSubspace_abs_eq_consensusContractionRate`,
    `isGreatest_abs_eigenvalue_disagreementSubspace`.
  * `dftRoot`, `dftModeVec`, `dftMatrix`, `isSymm_dftMatrix`, `rowCirculant_dftModeVec_mulVec`,
    `rowCirculant_dftModeVec_mulVec_eq_dftMatrix_mulVec`, `sum_dftModeVec_of_ne_zero`,
    `isGreatest_norm_dftMatrix_mulVec_consensusContractionRate`, `dftMatrix_mulVec_of_isSymm`,
    `isGreatest_abs_cos_sum_consensusContractionRate`.

## Source correspondence

Corresponds to `arXiv:2608.25099v1` (`main.tex`):
* `\label{sec:model}`:
  * `\label{def:agent}`, `\label{def:doubly stochastic}`:
    `commEdges`, `transpose_mulVec_one_of_mem_doublyStochastic`.
  * `\label{def:consensus}`: `consensusManifold`, `mem_consensusManifold_iff_rows_eq`,
    `mul_mem_consensusManifold_of_mem_rowStochastic`,
    `mul_mem_consensusManifold_of_mem_doublyStochastic`.
  * `\label{def:disagreement}`, `\label{eq:disagreement}`: `avgMatrix`,
    `eq_avgMatrix_mul_add_consensusProjMatrix_mul`, `allOnesEuclid`, `disagreementSubspace`,
    `starProjection_disagreementSubspace_apply`, `disagreementLevel`,
    `disagreementLevel_eq_zero_iff_mem_consensusManifold`.
  * `\label{def:contraction}`: `consensusContractionRate`,
    `isLeast_nonneg_consensusContractionRate`, `isLeast_consensusContractionRate`,
    `IsConsensusContracting`, `consensusContractionRate_le_one_of_mem_doublyStochastic`.
  * `\label{eq:consensus}`, `\label{eq:contracting}`:
    `toEuclideanLin_mem_disagreementSubspace_of_mem_doublyStochastic`,
    `consensusProjMatrix_mul_comm_of_mem_doublyStochastic`, `disagreementLevel_mul_le`,
    `switchedBeliefTraj`, `disagreementLevel_switchedBeliefTraj_succ_le`.
  * `\label{def:budget}`, `\label{eq:budget}`: `switchedBudgetTraj`,
    `switchedBudgetTraj_eq_sub_sum`, `normThresholdBudget`.
  * `\label{def:switch}`, `\label{eq:rule}`: `normThresholdMode`, `normThresholdBelief`,
    `normThresholdSignal`, `normThresholdState`, `disagreementLevel_normThresholdBelief_antitone`.
  * `\label{def:epssafe}`, `\label{eq:omega_ep}`: `epsConsensusSafeSet`,
    `mem_epsConsensusSafeSet`.
* Spectral and circulant contraction rate calculation (Section IV, Remark 6):
  `consensusContractionRate_eq_of_bound_and_eigenvector`,
  `exists_eigenvector_mem_disagreementSubspace_abs_eq_consensusContractionRate`,
  `isGreatest_abs_eigenvalue_disagreementSubspace`, `dftRoot`, `dftModeVec`, `dftMatrix`,
  `rowCirculant_dftModeVec_mulVec`, `rowCirculant_dftModeVec_mulVec_eq_dftMatrix_mulVec`,
  `sum_dftModeVec_of_ne_zero`, `isGreatest_norm_dftMatrix_mulVec_consensusContractionRate`,
  `dftMatrix_mulVec_of_isSymm`, `isGreatest_abs_cos_sum_consensusContractionRate`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2608_25099

open Matrix
open scoped BigOperators InnerProductSpace

/-! ### 1. Directed Communication Edges and Doubly Stochastic Identities -/

section CommEdges

/-- Active directed communication links `{(i, j) | 0 < W i j}` induced by a weight matrix `W`. -/
def commEdges {n : Type*} (W : Matrix n n ℝ) : Set (n × n) := {p | 0 < W p.1 p.2}

theorem commEdges_def {n : Type*} (W : Matrix n n ℝ) : commEdges W = {p | 0 < W p.1 p.2} := rfl

@[simp, grind =] theorem mem_commEdges {n : Type*} (W : Matrix n n ℝ) (p : n × n) :
    p ∈ commEdges W ↔ 0 < W p.1 p.2 := Iff.rfl

@[grind =] theorem mk_mem_commEdges {n : Type*} (W : Matrix n n ℝ) (i j : n) :
    (i, j) ∈ commEdges W ↔ 0 < W i j := Iff.rfl

/-- If `W` is doubly stochastic, its transpose fixes the all-ones vector: `Wᵀ *ᵥ 1 = 1`. -/
theorem transpose_mulVec_one_of_mem_doublyStochastic {n : Type*} [Fintype n] [DecidableEq n]
    {W : Matrix n n ℝ} (hW : W ∈ doublyStochastic ℝ n) : Wᵀ *ᵥ 1 = 1 :=
  mulVec_one_of_mem_doublyStochastic (transpose_mem_doublyStochastic_iff.mpr hW)

end CommEdges

/-! ### 2. Consensus Manifold -/

section ConsensusManifold

/-- The consensus manifold `{X ∈ ℝ^{n × d} | ∃ c : d → ℝ, X = Matrix.of fun _ j ↦ c j}`
of collective belief matrices with identical agent rows. -/
def consensusManifold (n d : Type*) : Set (Matrix n d ℝ) :=
  {X | ∃ c : d → ℝ, X = Matrix.of fun _ j ↦ c j}

theorem consensusManifold_def (n d : Type*) :
    consensusManifold n d = {X | ∃ c : d → ℝ, X = Matrix.of fun _ j ↦ c j} := rfl

@[simp, grind =] theorem mem_consensusManifold {n d : Type*} {X : Matrix n d ℝ} :
    X ∈ consensusManifold n d ↔ ∃ c : d → ℝ, X = Matrix.of fun _ j ↦ c j := Iff.rfl

/-- On a nonempty agent index type `n`, a collective state matrix `X` lies in the consensus
manifold if and only if every pair of rows is equal. -/
theorem mem_consensusManifold_iff_rows_eq {n d : Type*} [Nonempty n] {X : Matrix n d ℝ} :
    X ∈ consensusManifold n d ↔ ∀ i₁ i₂ : n, X i₁ = X i₂ := by
  rw [mem_consensusManifold]
  refine ⟨fun ⟨_, hc⟩ _ _ ↦ by rw [hc]; rfl, fun h ↦ ?_⟩
  obtain ⟨i₀⟩ := ‹Nonempty n›
  exact ⟨X i₀, ext fun i j ↦ congrFun (h i i₀) j⟩

/-- The zero state matrix belongs to the consensus manifold. -/
theorem zero_mem_consensusManifold {n d : Type*} : (0 : Matrix n d ℝ) ∈ consensusManifold n d :=
  ⟨0, by ext; simp⟩

/-- Any row-constant matrix belongs to the consensus manifold. -/
theorem of_const_mem_consensusManifold {n d : Type*} (c : d → ℝ) :
    (Matrix.of fun (_ : n) (j : d) ↦ c j) ∈ consensusManifold n d := ⟨c, rfl⟩

/-- Left multiplication by a row-stochastic matrix fixes every element of the consensus
manifold. -/
theorem mul_eq_right_of_mem_rowStochastic_of_mem_consensusManifold {n d : Type*} [Fintype n]
    [DecidableEq n] {W : Matrix n n ℝ} (hW : W ∈ rowStochastic ℝ n) {X : Matrix n d ℝ}
    (hX : X ∈ consensusManifold n d) : W * X = X := by
  obtain ⟨c, rfl⟩ := hX
  ext i j
  simp only [Matrix.mul_apply, of_apply, ← Finset.sum_mul, sum_row_of_mem_rowStochastic hW i,
    one_mul]

/-- The consensus manifold is invariant under left multiplication by any row-stochastic matrix. -/
theorem mul_mem_consensusManifold_of_mem_rowStochastic {n d : Type*} [Fintype n] [DecidableEq n]
    {W : Matrix n n ℝ} (hW : W ∈ rowStochastic ℝ n) {X : Matrix n d ℝ}
    (hX : X ∈ consensusManifold n d) : W * X ∈ consensusManifold n d := by
  rwa [mul_eq_right_of_mem_rowStochastic_of_mem_consensusManifold hW hX]

/-- The consensus manifold is invariant under left multiplication by any doubly stochastic
matrix. -/
theorem mul_mem_consensusManifold_of_mem_doublyStochastic {n d : Type*} [Fintype n]
    [DecidableEq n] {W : Matrix n n ℝ} (hW : W ∈ doublyStochastic ℝ n) {X : Matrix n d ℝ}
    (hX : X ∈ consensusManifold n d) : W * X ∈ consensusManifold n d :=
  mul_mem_consensusManifold_of_mem_rowStochastic
    (mem_doublyStochastic_iff_mem_rowStochastic_and_mem_colStochastic.mp hW).1 hX

end ConsensusManifold

/-! ### 3. Average Matrix, Disagreement Subspace, Orthogonal Projection, and Disagreement Level -/

section AverageAndSubspace

/-- Uniform averaging matrix `(1 / |n|) 1 1ᵀ` whose entries are all `(card n : ℝ)⁻¹`. -/
noncomputable def avgMatrix (n : Type*) [Fintype n] : Matrix n n ℝ :=
  (Fintype.card n : ℝ)⁻¹ • Matrix.of fun _ _ ↦ (1 : ℝ)

theorem avgMatrix_def (n : Type*) [Fintype n] :
    avgMatrix n = (Fintype.card n : ℝ)⁻¹ • Matrix.of fun _ _ ↦ (1 : ℝ) := rfl

@[simp, grind =] theorem avgMatrix_apply {n : Type*} [Fintype n] (i j : n) :
    avgMatrix n i j = (Fintype.card n : ℝ)⁻¹ := by simp [avgMatrix]

@[simp] theorem transpose_avgMatrix {n : Type*} [Fintype n] : (avgMatrix n)ᵀ = avgMatrix n := by
  ext i j; simp

/-- The consensus centering projection `P` equals `1 - avgMatrix n`. -/
theorem consensusProjMatrix_eq_one_sub_avgMatrix (n : Type*) [Fintype n] [DecidableEq n] :
    consensusProjMatrix n = 1 - avgMatrix n := by
  rw [consensusProjMatrix_def, avgMatrix_def]

/-- Collective state decomposition `X = (1 / |n|) 1 1ᵀ X + P X` into average and disagreement
components. -/
theorem eq_avgMatrix_mul_add_consensusProjMatrix_mul {n d : Type*} [Fintype n] [DecidableEq n]
    (X : Matrix n d ℝ) : X = avgMatrix n * X + consensusProjMatrix n * X := by
  rw [consensusProjMatrix_eq_one_sub_avgMatrix, Matrix.sub_mul, Matrix.one_mul, add_sub_cancel]

/-- The all-ones vector `1 ∈ EuclideanSpace ℝ n`. -/
def allOnesEuclid (n : Type*) : EuclideanSpace ℝ n := WithLp.toLp 2 (fun _ : n ↦ (1 : ℝ))

theorem allOnesEuclid_def (n : Type*) :
    allOnesEuclid n = WithLp.toLp 2 (fun _ : n ↦ (1 : ℝ)) := rfl

@[simp, grind =] theorem allOnesEuclid_apply {n : Type*} (i : n) : allOnesEuclid n i = 1 := rfl

/-- The disagreement subspace `1^⊥ ⊆ EuclideanSpace ℝ n`, defined as the orthogonal complement
of `span ℝ {allOnesEuclid n}`. -/
noncomputable def disagreementSubspace (n : Type*) [Fintype n] :
    Submodule ℝ (EuclideanSpace ℝ n) := (Submodule.span ℝ {allOnesEuclid n})ᗮ

theorem disagreementSubspace_def (n : Type*) [Fintype n] :
    disagreementSubspace n = (Submodule.span ℝ {allOnesEuclid n})ᗮ := rfl

@[simp, grind =] theorem mem_disagreementSubspace {n : Type*} [Fintype n]
    {v : EuclideanSpace ℝ n} : v ∈ disagreementSubspace n ↔ ∑ i : n, v i = 0 := by
  rw [disagreementSubspace_def, Submodule.mem_orthogonal_singleton_iff_inner_right]
  simp [PiLp.inner_apply]

/-- `consensusProjMatrix n` maps every vector in `EuclideanSpace ℝ n` into
`disagreementSubspace n`. -/
theorem toEuclideanLin_consensusProjMatrix_mem_disagreementSubspace {n : Type*} [Fintype n]
    [DecidableEq n] (x : EuclideanSpace ℝ n) :
    Matrix.toEuclideanLin (consensusProjMatrix n) x ∈ disagreementSubspace n := by
  rw [mem_disagreementSubspace]
  simpa [Matrix.toLpLin_apply, dotProduct] using
    const_dotProduct_consensusProjMatrix (1 : ℝ) x.ofLp

/-- `consensusProjMatrix n` acts as the identity on `disagreementSubspace n`. -/
theorem toEuclideanLin_consensusProjMatrix_eq_self_of_mem {n : Type*} [Fintype n] [DecidableEq n]
    {v : EuclideanSpace ℝ n} (hv : v ∈ disagreementSubspace n) :
    Matrix.toEuclideanLin (consensusProjMatrix n) v = v := by
  have hsum : ∑ j : n, v j = 0 := mem_disagreementSubspace.mp hv
  ext i
  simp [Matrix.toLpLin_apply, consensusProjMatrix_mulVec_apply, hsum]

/-- `consensusProjMatrix n` is norm-nonexpansive on `EuclideanSpace ℝ n`. -/
theorem norm_toEuclideanLin_consensusProjMatrix_le {n : Type*} [Fintype n] [DecidableEq n]
    (x : EuclideanSpace ℝ n) : ‖Matrix.toEuclideanLin (consensusProjMatrix n) x‖ ≤ ‖x‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.real_norm_sq_eq,
    EuclideanSpace.real_norm_sq_eq]
  have hdot : (consensusProjMatrix n *ᵥ x.ofLp) ⬝ᵥ (consensusProjMatrix n *ᵥ x.ofLp) =
      x.ofLp ⬝ᵥ x.ofLp - (consensusUnitVec n ⬝ᵥ x.ofLp) ^ 2 := by
    rw [dotProduct_mulVec, ← mulVec_transpose, transpose_consensusProjMatrix, mulVec_mulVec,
      consensusProjMatrix_mul_self, dotProduct_comm, dotProduct_consensusProjMatrix_mulVec_eq_sub]
  have hle : (consensusProjMatrix n *ᵥ x.ofLp) ⬝ᵥ (consensusProjMatrix n *ᵥ x.ofLp) ≤
      x.ofLp ⬝ᵥ x.ofLp := by
    linarith [sq_nonneg (consensusUnitVec n ⬝ᵥ x.ofLp)]
  simpa [Matrix.toLpLin_apply, dotProduct, sq] using hle

/-- Mathlib's orthogonal projection onto `disagreementSubspace n` agrees with the linear action
of `consensusProjMatrix n` on `EuclideanSpace ℝ n`. -/
theorem starProjection_disagreementSubspace_apply {n : Type*} [Fintype n] [DecidableEq n]
    (x : EuclideanSpace ℝ n) :
    (disagreementSubspace n).starProjection x =
      Matrix.toEuclideanLin (consensusProjMatrix n) x := by
  refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero
    (toEuclideanLin_consensusProjMatrix_mem_disagreementSubspace x) fun y hy ↦ ?_
  have hy_sum : ∑ i : n, y i = 0 := mem_disagreementSubspace.mp hy
  have hsub : ∀ i : n,
      x i - (Matrix.toEuclideanLin (consensusProjMatrix n) x) i =
        (∑ k : n, x k) / (Fintype.card n : ℝ) := fun i ↦ by
    simp [Matrix.toLpLin_apply, consensusProjMatrix_mulVec_apply]
  simp only [PiLp.inner_apply, PiLp.sub_apply, RCLike.inner_apply, conj_trivial, hsub,
    ← Finset.sum_mul, hy_sum, zero_mul]

end AverageAndSubspace

section DisagreementLevel

variable {n d : Type*} [Fintype n] [DecidableEq n] [Fintype d]

open scoped Matrix.Norms.Frobenius in
/-- Aggregate disagreement level `D(X) = ‖P X‖_F / √|n|` of a collective belief matrix `X`. -/
noncomputable def disagreementLevel (X : Matrix n d ℝ) : ℝ :=
  ‖consensusProjMatrix n * X‖ / Real.sqrt (Fintype.card n : ℝ)

open scoped Matrix.Norms.Frobenius in
theorem disagreementLevel_def (X : Matrix n d ℝ) :
    disagreementLevel X = ‖consensusProjMatrix n * X‖ / Real.sqrt (Fintype.card n : ℝ) := rfl

/-- The aggregate disagreement level is always nonnegative. -/
theorem disagreementLevel_nonneg (X : Matrix n d ℝ) : 0 ≤ disagreementLevel X := by
  open scoped Matrix.Norms.Frobenius in
  exact div_nonneg (norm_nonneg _) (Real.sqrt_nonneg _)

/-- Squared disagreement formula `D(X)^2 = (∑ i, ∑ j, (P X)_{i j}^2) / |n|`. -/
theorem disagreementLevel_sq (X : Matrix n d ℝ) :
    disagreementLevel X ^ 2 =
      (∑ i : n, ∑ j : d, (consensusProjMatrix n * X) i j ^ 2) / (Fintype.card n : ℝ) := by
  open scoped Matrix.Norms.Frobenius in
  rw [disagreementLevel_def, div_pow, Real.sq_sqrt (Nat.cast_nonneg _), frobenius_norm_def,
    ← Real.sqrt_eq_rpow,
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity)]
  simp

/-- Column-wise Euclidean norm representation of `disagreementLevel`. -/
theorem disagreementLevel_eq_sqrt_sum_col_norm_sq (X : Matrix n d ℝ) :
    disagreementLevel X =
      Real.sqrt
        ((∑ j : d, ‖WithLp.toLp 2 (fun i : n ↦ (consensusProjMatrix n * X) i j)‖ ^ 2) /
          (Fintype.card n : ℝ)) := by
  have hsum : ∑ j : d, ‖WithLp.toLp 2 (fun i : n ↦ (consensusProjMatrix n * X) i j)‖ ^ 2 =
      ∑ i : n, ∑ j : d, (consensusProjMatrix n * X) i j ^ 2 := by
    rw [← Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [EuclideanSpace.real_norm_sq_eq]
  rw [← Real.sqrt_sq (disagreementLevel_nonneg X), disagreementLevel_sq, hsum]

/-- Scalar homogeneity `D(c • X) = |c| * D(X)` of the disagreement level. -/
theorem disagreementLevel_smul (c : ℝ) (X : Matrix n d ℝ) :
    disagreementLevel (c • X) = |c| * disagreementLevel X := by
  open scoped Matrix.Norms.Frobenius in
  rw [disagreementLevel_def, disagreementLevel_def, Matrix.mul_smul, norm_smul, Real.norm_eq_abs,
    mul_div_assoc]

@[simp] theorem disagreementLevel_zero : disagreementLevel (0 : Matrix n d ℝ) = 0 := by
  simpa using disagreementLevel_smul 0 (0 : Matrix n d ℝ)

@[simp] theorem disagreementLevel_neg (X : Matrix n d ℝ) :
    disagreementLevel (-X) = disagreementLevel X := by
  simpa using disagreementLevel_smul (-1) X

/-- On a nonempty agent set, `disagreementLevel X = 0` if and only if `X` lies in the consensus
manifold. -/
@[simp]
theorem disagreementLevel_eq_zero_iff_mem_consensusManifold [Nonempty n] (X : Matrix n d ℝ) :
    disagreementLevel X = 0 ↔ X ∈ consensusManifold n d := by
  open scoped Matrix.Norms.Frobenius in
  have hpos : (0 : ℝ) < Fintype.card n := Nat.cast_pos.mpr Fintype.card_pos
  have hsqrt_ne : Real.sqrt (Fintype.card n : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
  rw [disagreementLevel_def, div_eq_zero_iff, or_iff_left hsqrt_ne, norm_eq_zero,
    mem_consensusManifold]
  constructor
  · intro hPX
    refine ⟨fun j ↦ (∑ k : n, X k j) / Fintype.card n, ext fun i j ↦ ?_⟩
    have hij : (consensusProjMatrix n *ᵥ fun k ↦ X k j) i = 0 := by
      simpa [Matrix.mul_apply, mulVec, dotProduct] using congrFun (congrFun hPX i) j
    rwa [consensusProjMatrix_mulVec_apply, sub_eq_zero] at hij
  · rintro ⟨c, rfl⟩
    ext i j
    have hij := congrFun (consensusProjMatrix_mulVec_const (ι := n) (c j)) i
    simpa [Matrix.mul_apply, mulVec, dotProduct] using hij

/-- On a nonempty agent set, `0 < disagreementLevel X` if and only if `X` is not in consensus. -/
theorem disagreementLevel_pos_iff_notMem_consensusManifold [Nonempty n] (X : Matrix n d ℝ) :
    0 < disagreementLevel X ↔ X ∉ consensusManifold n d :=
  (disagreementLevel_nonneg X).lt_iff_ne'.trans
    (disagreementLevel_eq_zero_iff_mem_consensusManifold X).not

end DisagreementLevel

/-! ### 4. Consensus-Contraction Rate -/

section ConsensusContractionRate

/-- Consensus-contraction rate `λ = ‖W|_{1^⊥}‖₂` of a weight matrix `W`, defined as the
Euclidean operator norm of `W` restricted to `disagreementSubspace n`. -/
noncomputable def consensusContractionRate {n : Type*} [Fintype n] (W : Matrix n n ℝ) : ℝ := by
  classical
  exact ‖(Matrix.toEuclideanLin W).toContinuousLinearMap.comp (disagreementSubspace n).subtypeL‖

/-- A weight matrix `W` is consensus contracting when `consensusContractionRate W < 1`. -/
def IsConsensusContracting {n : Type*} [Fintype n] (W : Matrix n n ℝ) : Prop :=
  consensusContractionRate W < 1

@[simp, grind =] theorem isConsensusContracting_iff {n : Type*} [Fintype n] {W : Matrix n n ℝ} :
    IsConsensusContracting W ↔ consensusContractionRate W < 1 := Iff.rfl

/-- The consensus-contraction rate of any weight matrix is nonnegative. -/
theorem consensusContractionRate_nonneg {n : Type*} [Fintype n] (W : Matrix n n ℝ) :
    0 ≤ consensusContractionRate W := by classical exact norm_nonneg _

private lemma exists_ne_zero_mem_disagreementSubspace_of_one_lt_card {n : Type*} [Fintype n]
    (hn : 1 < Fintype.card n) : ∃ v ∈ disagreementSubspace n, v ≠ 0 := by
  classical
  obtain ⟨i₁, i₂, hne⟩ := Fintype.exists_pair_of_one_lt_card hn
  refine ⟨EuclideanSpace.single i₁ 1 - EuclideanSpace.single i₂ 1, ?_, fun h0 ↦ ?_⟩
  · rw [mem_disagreementSubspace]; simp
  · have hi₁ := congrFun (congrArg WithLp.ofLp h0) i₁; simp [hne] at hi₁

section WithDecidableEq

variable {n : Type*} [Fintype n] [DecidableEq n]

theorem consensusContractionRate_def (W : Matrix n n ℝ) :
    consensusContractionRate W =
      ‖(Matrix.toEuclideanLin W).toContinuousLinearMap.comp (disagreementSubspace n).subtypeL‖ :=
  rfl

/-- Fundamental operator-norm bound `‖W v‖₂ ≤ consensusContractionRate W * ‖v‖₂` for every
`v ∈ disagreementSubspace n`. -/
theorem norm_toEuclideanLin_le_consensusContractionRate (W : Matrix n n ℝ)
    {v : EuclideanSpace ℝ n} (hv : v ∈ disagreementSubspace n) :
    ‖Matrix.toEuclideanLin W v‖ ≤ consensusContractionRate W * ‖v‖ := by
  simpa [consensusContractionRate_def] using
    ((Matrix.toEuclideanLin W).toContinuousLinearMap.comp
      (disagreementSubspace n).subtypeL).le_opNorm ⟨v, hv⟩

/-- Any nonnegative constant bounding `‖W v‖₂ ≤ c * ‖v‖₂` on `disagreementSubspace n` dominates
`consensusContractionRate W`. -/
theorem consensusContractionRate_le_of_bound (W : Matrix n n ℝ) {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ v ∈ disagreementSubspace n, ‖Matrix.toEuclideanLin W v‖ ≤ c * ‖v‖) :
    consensusContractionRate W ≤ c := by
  rw [consensusContractionRate_def]
  exact ContinuousLinearMap.opNorm_le_bound _ hc fun u ↦ h u.1 u.2

/-- `consensusContractionRate W` is the least nonnegative Lipschitz constant for `W` on
`disagreementSubspace n`. -/
theorem isLeast_nonneg_consensusContractionRate (W : Matrix n n ℝ) :
    IsLeast {c : ℝ | 0 ≤ c ∧ ∀ v ∈ disagreementSubspace n, ‖Matrix.toEuclideanLin W v‖ ≤ c * ‖v‖}
      (consensusContractionRate W) :=
  ⟨⟨consensusContractionRate_nonneg W, fun _ hv ↦
      norm_toEuclideanLin_le_consensusContractionRate W hv⟩,
    fun _ ⟨hc, h⟩ ↦ consensusContractionRate_le_of_bound W hc h⟩

/-- When `1 < card n`, `consensusContractionRate W` is the least constant `c : ℝ` satisfying
`‖W v‖₂ ≤ c * ‖v‖₂` for all `v ∈ disagreementSubspace n`. -/
theorem isLeast_consensusContractionRate (hn : 1 < Fintype.card n) (W : Matrix n n ℝ) :
    IsLeast {c : ℝ | ∀ v ∈ disagreementSubspace n, ‖Matrix.toEuclideanLin W v‖ ≤ c * ‖v‖}
      (consensusContractionRate W) := by
  refine ⟨fun _ hv ↦ norm_toEuclideanLin_le_consensusContractionRate W hv, fun c hc ↦ ?_⟩
  obtain ⟨v, hv_mem, hv_ne⟩ := exists_ne_zero_mem_disagreementSubspace_of_one_lt_card hn
  have hc_nonneg : 0 ≤ c :=
    nonneg_of_mul_nonneg_left ((norm_nonneg _).trans (hc v hv_mem)) (norm_pos_iff.mpr hv_ne)
  exact consensusContractionRate_le_of_bound W hc_nonneg hc

/-- Every doubly stochastic matrix is a contraction in the Euclidean norm on `ℝ^n`. -/
theorem norm_toEuclideanLin_le_of_mem_doublyStochastic {W : Matrix n n ℝ}
    (hW : W ∈ doublyStochastic ℝ n) (v : EuclideanSpace ℝ n) :
    ‖Matrix.toEuclideanLin W v‖ ≤ ‖v‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.real_norm_sq_eq,
    EuclideanSpace.real_norm_sq_eq]
  have hrow : ∀ i : n, ((Matrix.toEuclideanLin W v) i) ^ 2 ≤ ∑ j : n, W i j * v j ^ 2 := fun i ↦ by
    have hsplit : ∑ j : n, W i j * v j =
        ∑ j : n, Real.sqrt (W i j) * (Real.sqrt (W i j) * v j) :=
      Finset.sum_congr rfl fun j _ ↦ by
        rw [← mul_assoc, Real.mul_self_sqrt (nonneg_of_mem_doublyStochastic hW)]
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
      (fun j : n ↦ Real.sqrt (W i j)) (fun j : n ↦ Real.sqrt (W i j) * v j)
    have h1 : ∑ j : n, Real.sqrt (W i j) ^ 2 = 1 := by
      simp_rw [Real.sq_sqrt (nonneg_of_mem_doublyStochastic hW)]
      exact sum_row_of_mem_doublyStochastic hW i
    have h2 : ∑ j : n, (Real.sqrt (W i j) * v j) ^ 2 = ∑ j : n, W i j * v j ^ 2 :=
      Finset.sum_congr rfl fun j _ ↦ by
        rw [mul_pow, Real.sq_sqrt (nonneg_of_mem_doublyStochastic hW)]
    rw [h1, one_mul, h2] at hcs
    simp only [Matrix.toLpLin_apply, PiLp.toLp_apply, mulVec, dotProduct]
    rwa [hsplit]
  calc ∑ i : n, ((Matrix.toEuclideanLin W v) i) ^ 2
      ≤ ∑ i : n, ∑ j : n, W i j * v j ^ 2 := Finset.sum_le_sum fun i _ ↦ hrow i
    _ = ∑ j : n, (∑ i : n, W i j) * v j ^ 2 := by
        rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun j _ ↦ (Finset.sum_mul _ _ _).symm
    _ = ∑ j : n, v j ^ 2 := by simp [sum_col_of_mem_doublyStochastic hW]

/-- Every doubly stochastic matrix has consensus-contraction rate at most `1`. -/
theorem consensusContractionRate_le_one_of_mem_doublyStochastic {W : Matrix n n ℝ}
    (hW : W ∈ doublyStochastic ℝ n) : consensusContractionRate W ≤ 1 :=
  consensusContractionRate_le_of_bound W zero_le_one fun v _ ↦ by
    simpa using norm_toEuclideanLin_le_of_mem_doublyStochastic hW v

end WithDecidableEq

@[simp] theorem consensusContractionRate_zero {n : Type*} [Fintype n] :
    consensusContractionRate (0 : Matrix n n ℝ) = 0 := by
  classical simp [consensusContractionRate_def]

end ConsensusContractionRate

/-! ### 5. Invariance of `W`, Commutation with `P`, and Fundamental Contraction Inequality -/

section InvarianceAndContraction

variable {n d : Type*} [Fintype n] [DecidableEq n]

/-- The disagreement subspace `1^⊥` is invariant under every doubly stochastic matrix `W`. -/
theorem toEuclideanLin_mem_disagreementSubspace_of_mem_doublyStochastic {W : Matrix n n ℝ}
    (hW : W ∈ doublyStochastic ℝ n) {v : EuclideanSpace ℝ n} (hv : v ∈ disagreementSubspace n) :
    Matrix.toEuclideanLin W v ∈ disagreementSubspace n := by
  rw [mem_disagreementSubspace] at hv ⊢
  simpa [Matrix.toLpLin_apply] using (sum_mulVec_of_mem_doublyStochastic hW (x := v.ofLp)).trans hv

/-- Left-multiplying a doubly stochastic matrix by `avgMatrix n` yields `avgMatrix n`. -/
theorem avgMatrix_mul_of_mem_doublyStochastic {W : Matrix n n ℝ}
    (hW : W ∈ doublyStochastic ℝ n) : avgMatrix n * W = avgMatrix n := by
  ext i j
  simp only [Matrix.mul_apply, avgMatrix_apply, ← Finset.mul_sum,
    sum_col_of_mem_doublyStochastic hW j, mul_one]

/-- Right-multiplying a doubly stochastic matrix by `avgMatrix n` yields `avgMatrix n`. -/
theorem mul_avgMatrix_of_mem_doublyStochastic {W : Matrix n n ℝ}
    (hW : W ∈ doublyStochastic ℝ n) : W * avgMatrix n = avgMatrix n := by
  ext i j
  simp only [Matrix.mul_apply, avgMatrix_apply, ← Finset.sum_mul,
    sum_row_of_mem_doublyStochastic hW i, one_mul]

/-- Doubly stochastic belief updates preserve the collective average matrix `avgMatrix n * X`. -/
theorem avgMatrix_mul_mul_of_mem_doublyStochastic {W : Matrix n n ℝ}
    (hW : W ∈ doublyStochastic ℝ n) (X : Matrix n d ℝ) :
    avgMatrix n * (W * X) = avgMatrix n * X := by
  rw [← Matrix.mul_assoc, avgMatrix_mul_of_mem_doublyStochastic hW]

/-- Every doubly stochastic matrix commutes with the centering projection
`consensusProjMatrix n`. -/
theorem consensusProjMatrix_mul_comm_of_mem_doublyStochastic {W : Matrix n n ℝ}
    (hW : W ∈ doublyStochastic ℝ n) :
    consensusProjMatrix n * W = W * consensusProjMatrix n := by
  rw [consensusProjMatrix_eq_one_sub_avgMatrix, sub_mul, mul_sub, one_mul, mul_one,
    avgMatrix_mul_of_mem_doublyStochastic hW, mul_avgMatrix_of_mem_doublyStochastic hW]

variable [Fintype d]

/-- Fundamental one-step disagreement contraction inequality
`disagreementLevel (W * X) ≤ consensusContractionRate W * disagreementLevel X`. -/
theorem disagreementLevel_mul_le {W : Matrix n n ℝ} (hW : W ∈ doublyStochastic ℝ n)
    (X : Matrix n d ℝ) :
    disagreementLevel (W * X) ≤ consensusContractionRate W * disagreementLevel X := by
  have hcol_le :
      ∑ j : d, ‖WithLp.toLp 2 (fun i : n ↦ (consensusProjMatrix n * (W * X)) i j)‖ ^ 2 ≤
        consensusContractionRate W ^ 2 *
          ∑ j : d, ‖WithLp.toLp 2 (fun i : n ↦ (consensusProjMatrix n * X) i j)‖ ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    let v : EuclideanSpace ℝ n := WithLp.toLp 2 (fun i : n ↦ (consensusProjMatrix n * X) i j)
    have hv_eq : v = Matrix.toEuclideanLin (consensusProjMatrix n)
        (WithLp.toLp 2 fun i : n ↦ X i j) := by
      ext i; simp [v, Matrix.toLpLin_apply, Matrix.mul_apply, mulVec, dotProduct]
    have hv_mem : v ∈ disagreementSubspace n :=
      hv_eq ▸ toEuclideanLin_consensusProjMatrix_mem_disagreementSubspace _
    have hcol : WithLp.toLp 2 (fun i : n ↦ (consensusProjMatrix n * (W * X)) i j) =
        Matrix.toEuclideanLin W v := by
      have hcomm : consensusProjMatrix n * (W * X) = W * (consensusProjMatrix n * X) := by
        rw [← Matrix.mul_assoc, consensusProjMatrix_mul_comm_of_mem_doublyStochastic hW,
          Matrix.mul_assoc]
      rw [hcomm]
      ext i; simp [v, Matrix.toLpLin_apply, Matrix.mul_apply, mulVec, dotProduct]
    rw [hcol, ← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _)
      (norm_toEuclideanLin_le_consensusContractionRate W hv_mem) 2
  rw [disagreementLevel_eq_sqrt_sum_col_norm_sq (W * X),
    disagreementLevel_eq_sqrt_sum_col_norm_sq X,
    ← Real.sqrt_sq (consensusContractionRate_nonneg W), ← Real.sqrt_mul (sq_nonneg _),
    ← mul_div_assoc]
  exact Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hcol_le (Nat.cast_nonneg _))

/-- Multi-step disagreement contraction inequality for powers of a doubly stochastic matrix `W`. -/
theorem disagreementLevel_pow_mul_le {W : Matrix n n ℝ} (hW : W ∈ doublyStochastic ℝ n)
    (X : Matrix n d ℝ) (k : ℕ) :
    disagreementLevel (W ^ k * X) ≤ consensusContractionRate W ^ k * disagreementLevel X := by
  induction k with
  | zero => simp
  | succ m ih =>
    rw [pow_succ' W m, Matrix.mul_assoc, pow_succ' (consensusContractionRate W) m, mul_assoc]
    exact (disagreementLevel_mul_le hW (W ^ m * X)).trans
      (mul_le_mul_of_nonneg_left ih (consensusContractionRate_nonneg W))

/-- Strict disagreement contraction in a single communication round for any consensus-contracting
doubly stochastic matrix outside the consensus manifold. -/
theorem disagreementLevel_mul_lt_of_isConsensusContracting {W : Matrix n n ℝ}
    (hW : W ∈ doublyStochastic ℝ n) (hC : IsConsensusContracting W) {X : Matrix n d ℝ}
    (hX : 0 < disagreementLevel X) : disagreementLevel (W * X) < disagreementLevel X :=
  (disagreementLevel_mul_le hW X).trans_lt (mul_lt_of_lt_one_left hX hC)

/-- Left multiplication by any doubly stochastic matrix never increases `disagreementLevel`. -/
theorem disagreementLevel_mul_le_of_mem_doublyStochastic {W : Matrix n n ℝ}
    (hW : W ∈ doublyStochastic ℝ n) (X : Matrix n d ℝ) :
    disagreementLevel (W * X) ≤ disagreementLevel X :=
  (disagreementLevel_mul_le hW X).trans (mul_le_of_le_one_left (disagreementLevel_nonneg X)
    (consensusContractionRate_le_one_of_mem_doublyStochastic hW))

end InvarianceAndContraction

/-! ### 6. Switched System, Budget Dynamics, Norm-Threshold Switching, and Safe Set -/

section OpenLoopSwitched

/-- Open-loop collective belief trajectory `X_{k+1} = W(σ_k) X_k` starting at `X₀`. -/
def switchedBeliefTraj {Mode n d : Type*} [Fintype n] (W : Mode → Matrix n n ℝ) (σ : ℕ → Mode)
    (X₀ : Matrix n d ℝ) : ℕ → Matrix n d ℝ
  | 0 => X₀
  | k + 1 => W (σ k) * switchedBeliefTraj W σ X₀ k

theorem switchedBeliefTraj_def {Mode n d : Type*} [Fintype n] (W : Mode → Matrix n n ℝ)
    (σ : ℕ → Mode) (X₀ : Matrix n d ℝ) (k : ℕ) :
    switchedBeliefTraj W σ X₀ k = Nat.rec X₀ (fun m X ↦ W (σ m) * X) k := by
  induction k with | zero => rfl | succ m ih => simp [switchedBeliefTraj, ih]

@[simp, grind =] theorem switchedBeliefTraj_zero {Mode n d : Type*} [Fintype n]
    (W : Mode → Matrix n n ℝ) (σ : ℕ → Mode) (X₀ : Matrix n d ℝ) :
    switchedBeliefTraj W σ X₀ 0 = X₀ := rfl

@[simp, grind =] theorem switchedBeliefTraj_succ {Mode n d : Type*} [Fintype n]
    (W : Mode → Matrix n n ℝ) (σ : ℕ → Mode) (X₀ : Matrix n d ℝ) (k : ℕ) :
    switchedBeliefTraj W σ X₀ (k + 1) = W (σ k) * switchedBeliefTraj W σ X₀ k := rfl

/-- One-step disagreement contraction along an open-loop switched doubly stochastic trajectory. -/
theorem disagreementLevel_switchedBeliefTraj_succ_le {Mode n d : Type*} [Fintype n]
    [DecidableEq n] [Fintype d] {W : Mode → Matrix n n ℝ} {σ : ℕ → Mode} {k : ℕ}
    (hW : W (σ k) ∈ doublyStochastic ℝ n) (X₀ : Matrix n d ℝ) :
    disagreementLevel (switchedBeliefTraj W σ X₀ (k + 1)) ≤
      consensusContractionRate (W (σ k)) * disagreementLevel (switchedBeliefTraj W σ X₀ k) := by
  rw [switchedBeliefTraj_succ]; exact disagreementLevel_mul_le hW (switchedBeliefTraj W σ X₀ k)

/-- Open-loop remaining token budget trajectory `b_{k+1} = b_k - cost(σ_k)` starting at `b₀`. -/
def switchedBudgetTraj {Mode : Type*} (cost : Mode → ℝ) (σ : ℕ → Mode) (b₀ : ℝ) : ℕ → ℝ
  | 0 => b₀
  | k + 1 => switchedBudgetTraj cost σ b₀ k - cost (σ k)

theorem switchedBudgetTraj_def {Mode : Type*} (cost : Mode → ℝ) (σ : ℕ → Mode) (b₀ : ℝ) (k : ℕ) :
    switchedBudgetTraj cost σ b₀ k = Nat.rec b₀ (fun m b ↦ b - cost (σ m)) k := by
  induction k with | zero => rfl | succ m ih => simp [switchedBudgetTraj, ih]

@[simp, grind =] theorem switchedBudgetTraj_zero {Mode : Type*} (cost : Mode → ℝ) (σ : ℕ → Mode)
    (b₀ : ℝ) : switchedBudgetTraj cost σ b₀ 0 = b₀ := rfl

@[simp, grind =] theorem switchedBudgetTraj_succ {Mode : Type*} (cost : Mode → ℝ) (σ : ℕ → Mode)
    (b₀ : ℝ) (k : ℕ) :
    switchedBudgetTraj cost σ b₀ (k + 1) = switchedBudgetTraj cost σ b₀ k - cost (σ k) := rfl

/-- Closed-form cumulative expenditure formula `b_k = b₀ - ∑_{j < k} cost(σ_j)` for the token
budget trajectory. -/
theorem switchedBudgetTraj_eq_sub_sum {Mode : Type*} (cost : Mode → ℝ) (σ : ℕ → Mode) (b₀ : ℝ)
    (k : ℕ) : switchedBudgetTraj cost σ b₀ k = b₀ - ∑ j ∈ Finset.range k, cost (σ j) := by
  induction k with
  | zero => simp
  | succ m ih => rw [switchedBudgetTraj_succ, ih, Finset.sum_range_succ, sub_sub]

end OpenLoopSwitched

section NormThresholdClosedLoop

/-- Norm-threshold mode selector returning `0` (high-disagreement Mode 1) when `η < D` and `1`
(low-disagreement Mode 2) when `D ≤ η`. -/
noncomputable def normThresholdMode (η D : ℝ) : Fin 2 := if η < D then 0 else 1

theorem normThresholdMode_def (η D : ℝ) : normThresholdMode η D = if η < D then 0 else 1 := rfl

@[simp] theorem normThresholdMode_of_gt {η D : ℝ} (h : η < D) : normThresholdMode η D = 0 := by
  simp [normThresholdMode_def, h]

@[simp] theorem normThresholdMode_of_le {η D : ℝ} (h : D ≤ η) : normThresholdMode η D = 1 := by
  simp [normThresholdMode_def, not_lt.mpr h]

@[grind =] theorem normThresholdMode_eq_zero_iff {η D : ℝ} :
    normThresholdMode η D = 0 ↔ η < D := by
  rw [normThresholdMode_def]; split_ifs with h <;> simp [h]

@[grind =] theorem normThresholdMode_eq_one_iff {η D : ℝ} :
    normThresholdMode η D = 1 ↔ D ≤ η := by
  rw [normThresholdMode_def]; split_ifs with h
  · simp [not_le_of_gt h]
  · simp [le_of_not_gt h]

variable {n d : Type*} [Fintype n] [DecidableEq n] [Fintype d]

/-- Closed-loop collective belief trajectory under norm-threshold switching between Mode 1 (`W₁`,
active when `η < D(X_k)`) and Mode 2 (`W₂`, active when `D(X_k) ≤ η`). -/
noncomputable def normThresholdBelief (W₁ W₂ : Matrix n n ℝ) (η : ℝ) (X₀ : Matrix n d ℝ) :
    ℕ → Matrix n d ℝ
  | 0 => X₀
  | k + 1 =>
    (if η < disagreementLevel (normThresholdBelief W₁ W₂ η X₀ k) then W₁ else W₂) *
      normThresholdBelief W₁ W₂ η X₀ k

theorem normThresholdBelief_def (W₁ W₂ : Matrix n n ℝ) (η : ℝ) (X₀ : Matrix n d ℝ) (k : ℕ) :
    normThresholdBelief W₁ W₂ η X₀ k =
      Nat.rec X₀ (fun _ X ↦ (if η < disagreementLevel X then W₁ else W₂) * X) k := by
  induction k with | zero => rfl | succ m ih => simp [normThresholdBelief, ih]

@[simp, grind =] theorem normThresholdBelief_zero (W₁ W₂ : Matrix n n ℝ) (η : ℝ)
    (X₀ : Matrix n d ℝ) : normThresholdBelief W₁ W₂ η X₀ 0 = X₀ := rfl

@[simp, grind =] theorem normThresholdBelief_succ (W₁ W₂ : Matrix n n ℝ) (η : ℝ)
    (X₀ : Matrix n d ℝ) (k : ℕ) :
    normThresholdBelief W₁ W₂ η X₀ (k + 1) =
      (if η < disagreementLevel (normThresholdBelief W₁ W₂ η X₀ k) then W₁ else W₂) *
        normThresholdBelief W₁ W₂ η X₀ k := rfl

theorem normThresholdBelief_succ_of_gt {W₁ W₂ : Matrix n n ℝ} {η : ℝ} {X₀ : Matrix n d ℝ}
    {k : ℕ} (h : η < disagreementLevel (normThresholdBelief W₁ W₂ η X₀ k)) :
    normThresholdBelief W₁ W₂ η X₀ (k + 1) = W₁ * normThresholdBelief W₁ W₂ η X₀ k := by simp [h]

theorem normThresholdBelief_succ_of_le {W₁ W₂ : Matrix n n ℝ} {η : ℝ} {X₀ : Matrix n d ℝ}
    {k : ℕ} (h : disagreementLevel (normThresholdBelief W₁ W₂ η X₀ k) ≤ η) :
    normThresholdBelief W₁ W₂ η X₀ (k + 1) = W₂ * normThresholdBelief W₁ W₂ η X₀ k := by
  simp [not_lt.mpr h]

/-- Closed-loop switching signal `σ_k ∈ Fin 2` generated by `normThresholdBelief`. -/
noncomputable def normThresholdSignal (W₁ W₂ : Matrix n n ℝ) (η : ℝ) (X₀ : Matrix n d ℝ)
    (k : ℕ) : Fin 2 := normThresholdMode η (disagreementLevel (normThresholdBelief W₁ W₂ η X₀ k))

theorem normThresholdSignal_def (W₁ W₂ : Matrix n n ℝ) (η : ℝ) (X₀ : Matrix n d ℝ) (k : ℕ) :
    normThresholdSignal W₁ W₂ η X₀ k =
      normThresholdMode η (disagreementLevel (normThresholdBelief W₁ W₂ η X₀ k)) := rfl

@[simp, grind =] theorem normThresholdSignal_of_gt {W₁ W₂ : Matrix n n ℝ} {η : ℝ}
    {X₀ : Matrix n d ℝ} {k : ℕ} (h : η < disagreementLevel (normThresholdBelief W₁ W₂ η X₀ k)) :
    normThresholdSignal W₁ W₂ η X₀ k = 0 := normThresholdMode_of_gt h

@[simp, grind =] theorem normThresholdSignal_of_le {W₁ W₂ : Matrix n n ℝ} {η : ℝ}
    {X₀ : Matrix n d ℝ} {k : ℕ} (h : disagreementLevel (normThresholdBelief W₁ W₂ η X₀ k) ≤ η) :
    normThresholdSignal W₁ W₂ η X₀ k = 1 := normThresholdMode_of_le h

@[grind =] theorem normThresholdSignal_eq_zero_iff {W₁ W₂ : Matrix n n ℝ} {η : ℝ}
    {X₀ : Matrix n d ℝ} {k : ℕ} :
    normThresholdSignal W₁ W₂ η X₀ k = 0 ↔
      η < disagreementLevel (normThresholdBelief W₁ W₂ η X₀ k) := normThresholdMode_eq_zero_iff

@[grind =] theorem normThresholdSignal_eq_one_iff {W₁ W₂ : Matrix n n ℝ} {η : ℝ}
    {X₀ : Matrix n d ℝ} {k : ℕ} :
    normThresholdSignal W₁ W₂ η X₀ k = 1 ↔
      disagreementLevel (normThresholdBelief W₁ W₂ η X₀ k) ≤ η := normThresholdMode_eq_one_iff

/-- Closed-loop remaining token budget trajectory `b_k` under per-round mode costs `c₁` and
`c₂`. -/
noncomputable def normThresholdBudget (W₁ W₂ : Matrix n n ℝ) (c₁ c₂ η : ℝ) (X₀ : Matrix n d ℝ)
    (b₀ : ℝ) (k : ℕ) : ℝ :=
  switchedBudgetTraj ![c₁, c₂] (normThresholdSignal W₁ W₂ η X₀) b₀ k

theorem normThresholdBudget_def (W₁ W₂ : Matrix n n ℝ) (c₁ c₂ η : ℝ) (X₀ : Matrix n d ℝ)
    (b₀ : ℝ) (k : ℕ) :
    normThresholdBudget W₁ W₂ c₁ c₂ η X₀ b₀ k =
      switchedBudgetTraj ![c₁, c₂] (normThresholdSignal W₁ W₂ η X₀) b₀ k := rfl

@[simp, grind =] theorem normThresholdBudget_zero (W₁ W₂ : Matrix n n ℝ) (c₁ c₂ η : ℝ)
    (X₀ : Matrix n d ℝ) (b₀ : ℝ) : normThresholdBudget W₁ W₂ c₁ c₂ η X₀ b₀ 0 = b₀ := rfl

@[simp, grind =] theorem normThresholdBudget_succ (W₁ W₂ : Matrix n n ℝ) (c₁ c₂ η : ℝ)
    (X₀ : Matrix n d ℝ) (b₀ : ℝ) (k : ℕ) :
    normThresholdBudget W₁ W₂ c₁ c₂ η X₀ b₀ (k + 1) =
      normThresholdBudget W₁ W₂ c₁ c₂ η X₀ b₀ k -
        if η < disagreementLevel (normThresholdBelief W₁ W₂ η X₀ k) then c₁ else c₂ := by
  rw [normThresholdBudget_def, switchedBudgetTraj_succ, ← normThresholdBudget_def,
    normThresholdSignal_def, normThresholdMode_def]; split_ifs <;> rfl

theorem normThresholdBudget_succ_of_gt {W₁ W₂ : Matrix n n ℝ} {c₁ c₂ η : ℝ}
    {X₀ : Matrix n d ℝ} {b₀ : ℝ} {k : ℕ}
    (h : η < disagreementLevel (normThresholdBelief W₁ W₂ η X₀ k)) :
    normThresholdBudget W₁ W₂ c₁ c₂ η X₀ b₀ (k + 1) =
      normThresholdBudget W₁ W₂ c₁ c₂ η X₀ b₀ k - c₁ := by simp [h]

theorem normThresholdBudget_succ_of_le {W₁ W₂ : Matrix n n ℝ} {c₁ c₂ η : ℝ}
    {X₀ : Matrix n d ℝ} {b₀ : ℝ} {k : ℕ}
    (h : disagreementLevel (normThresholdBelief W₁ W₂ η X₀ k) ≤ η) :
    normThresholdBudget W₁ W₂ c₁ c₂ η X₀ b₀ (k + 1) =
      normThresholdBudget W₁ W₂ c₁ c₂ η X₀ b₀ k - c₂ := by simp [not_lt.mpr h]

/-- Closed-form sum representation of `normThresholdBudget` in terms of `normThresholdSignal`. -/
theorem normThresholdBudget_eq_sub_sum (W₁ W₂ : Matrix n n ℝ) (c₁ c₂ η : ℝ) (X₀ : Matrix n d ℝ)
    (b₀ : ℝ) (k : ℕ) :
    normThresholdBudget W₁ W₂ c₁ c₂ η X₀ b₀ k =
      b₀ - ∑ j ∈ Finset.range k, ![c₁, c₂] (normThresholdSignal W₁ W₂ η X₀ j) :=
  switchedBudgetTraj_eq_sub_sum ![c₁, c₂] (normThresholdSignal W₁ W₂ η X₀) b₀ k

/-- Closed-form sum representation of `normThresholdBudget` in terms of step-wise threshold
comparisons. -/
theorem normThresholdBudget_eq_sub_sum_ite (W₁ W₂ : Matrix n n ℝ) (c₁ c₂ η : ℝ)
    (X₀ : Matrix n d ℝ) (b₀ : ℝ) (k : ℕ) :
    normThresholdBudget W₁ W₂ c₁ c₂ η X₀ b₀ k =
      b₀ - ∑ j ∈ Finset.range k,
        if η < disagreementLevel (normThresholdBelief W₁ W₂ η X₀ j) then c₁ else c₂ := by
  rw [normThresholdBudget_eq_sub_sum]; congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [normThresholdSignal_def, normThresholdMode_def]; split_ifs <;> rfl

/-- Augmented closed-loop state `z_k = (X_k, b_k) ∈ ℝ^{n × d} × ℝ` pairing the collective belief
matrix and remaining token budget. -/
noncomputable def normThresholdState (W₁ W₂ : Matrix n n ℝ) (c₁ c₂ η : ℝ) (X₀ : Matrix n d ℝ)
    (b₀ : ℝ) (k : ℕ) : Matrix n d ℝ × ℝ :=
  (normThresholdBelief W₁ W₂ η X₀ k, normThresholdBudget W₁ W₂ c₁ c₂ η X₀ b₀ k)

theorem normThresholdState_def (W₁ W₂ : Matrix n n ℝ) (c₁ c₂ η : ℝ) (X₀ : Matrix n d ℝ)
    (b₀ : ℝ) (k : ℕ) :
    normThresholdState W₁ W₂ c₁ c₂ η X₀ b₀ k =
      (normThresholdBelief W₁ W₂ η X₀ k, normThresholdBudget W₁ W₂ c₁ c₂ η X₀ b₀ k) := rfl

@[simp, grind =] theorem normThresholdState_fst (W₁ W₂ : Matrix n n ℝ) (c₁ c₂ η : ℝ)
    (X₀ : Matrix n d ℝ) (b₀ : ℝ) (k : ℕ) :
    (normThresholdState W₁ W₂ c₁ c₂ η X₀ b₀ k).1 = normThresholdBelief W₁ W₂ η X₀ k := rfl

@[simp, grind =] theorem normThresholdState_snd (W₁ W₂ : Matrix n n ℝ) (c₁ c₂ η : ℝ)
    (X₀ : Matrix n d ℝ) (b₀ : ℝ) (k : ℕ) :
    (normThresholdState W₁ W₂ c₁ c₂ η X₀ b₀ k).2 = normThresholdBudget W₁ W₂ c₁ c₂ η X₀ b₀ k := rfl

@[simp, grind =] theorem normThresholdState_zero (W₁ W₂ : Matrix n n ℝ) (c₁ c₂ η : ℝ)
    (X₀ : Matrix n d ℝ) (b₀ : ℝ) : normThresholdState W₁ W₂ c₁ c₂ η X₀ b₀ 0 = (X₀, b₀) := rfl

/-- The closed-loop `normThresholdBelief` trajectory coincides with the open-loop
`switchedBeliefTraj` driven by `normThresholdSignal`. -/
theorem normThresholdBelief_eq_switchedBeliefTraj (W₁ W₂ : Matrix n n ℝ) (η : ℝ)
    (X₀ : Matrix n d ℝ) (k : ℕ) :
    normThresholdBelief W₁ W₂ η X₀ k =
      switchedBeliefTraj ![W₁, W₂] (normThresholdSignal W₁ W₂ η X₀) X₀ k := by
  induction k with
  | zero => rfl
  | succ m ih =>
    rw [switchedBeliefTraj_succ, ← ih]
    rcases lt_or_ge η (disagreementLevel (normThresholdBelief W₁ W₂ η X₀ m)) with h | h
    · rw [normThresholdBelief_succ_of_gt h, normThresholdSignal_of_gt h]; rfl
    · rw [normThresholdBelief_succ_of_le h, normThresholdSignal_of_le h]; rfl

/-- High-disagreement one-step contraction bound `D(X_{k+1}) ≤ λ₁ * D(X_k)` when `η < D(X_k)`. -/
theorem disagreementLevel_normThresholdBelief_succ_le_of_gt {W₁ W₂ : Matrix n n ℝ}
    (hW₁ : W₁ ∈ doublyStochastic ℝ n) {η : ℝ} {X₀ : Matrix n d ℝ} {k : ℕ}
    (h : η < disagreementLevel (normThresholdBelief W₁ W₂ η X₀ k)) :
    disagreementLevel (normThresholdBelief W₁ W₂ η X₀ (k + 1)) ≤
      consensusContractionRate W₁ * disagreementLevel (normThresholdBelief W₁ W₂ η X₀ k) := by
  rw [normThresholdBelief_succ_of_gt h]; exact disagreementLevel_mul_le hW₁ _

/-- Low-disagreement one-step contraction bound `D(X_{k+1}) ≤ λ₂ * D(X_k)` when `D(X_k) ≤ η`. -/
theorem disagreementLevel_normThresholdBelief_succ_le_of_le {W₁ W₂ : Matrix n n ℝ}
    (hW₂ : W₂ ∈ doublyStochastic ℝ n) {η : ℝ} {X₀ : Matrix n d ℝ} {k : ℕ}
    (h : disagreementLevel (normThresholdBelief W₁ W₂ η X₀ k) ≤ η) :
    disagreementLevel (normThresholdBelief W₁ W₂ η X₀ (k + 1)) ≤
      consensusContractionRate W₂ * disagreementLevel (normThresholdBelief W₁ W₂ η X₀ k) := by
  rw [normThresholdBelief_succ_of_le h]; exact disagreementLevel_mul_le hW₂ _

/-- When both modes are doubly stochastic, the closed-loop disagreement sequence `k ↦ D(X_k)` is
antitone. -/
theorem disagreementLevel_normThresholdBelief_antitone {W₁ W₂ : Matrix n n ℝ}
    (hW₁ : W₁ ∈ doublyStochastic ℝ n) (hW₂ : W₂ ∈ doublyStochastic ℝ n) (η : ℝ)
    (X₀ : Matrix n d ℝ) :
    Antitone (fun k ↦ disagreementLevel (normThresholdBelief W₁ W₂ η X₀ k)) := by
  refine antitone_nat_of_succ_le fun k ↦ ?_
  rcases lt_or_ge η (disagreementLevel (normThresholdBelief W₁ W₂ η X₀ k)) with h | h
  · rw [normThresholdBelief_succ_of_gt h]
    exact disagreementLevel_mul_le_of_mem_doublyStochastic hW₁ _
  · rw [normThresholdBelief_succ_of_le h]
    exact disagreementLevel_mul_le_of_mem_doublyStochastic hW₂ _

end NormThresholdClosedLoop

section SafeSet

/-- The `ε`-consensus safe set `Ω_ε = {(X, b) ∈ ℝ^{n × d} × ℝ | D(X) ≤ ε ∧ 0 ≤ b}`. -/
def epsConsensusSafeSet (n d : Type*) [Fintype n] [DecidableEq n] [Fintype d] (ε : ℝ) :
    Set (Matrix n d ℝ × ℝ) := {z | disagreementLevel z.1 ≤ ε ∧ 0 ≤ z.2}

theorem epsConsensusSafeSet_def (n d : Type*) [Fintype n] [DecidableEq n] [Fintype d] (ε : ℝ) :
    epsConsensusSafeSet n d ε = {z | disagreementLevel z.1 ≤ ε ∧ 0 ≤ z.2} := rfl

@[simp, grind =] theorem mem_epsConsensusSafeSet {n d : Type*} [Fintype n] [DecidableEq n]
    [Fintype d] {ε : ℝ} {z : Matrix n d ℝ × ℝ} :
    z ∈ epsConsensusSafeSet n d ε ↔ disagreementLevel z.1 ≤ ε ∧ 0 ≤ z.2 := Iff.rfl

/-- The `ε`-consensus safe sets are monotone with respect to the tolerance `ε`. -/
theorem epsConsensusSafeSet_mono {n d : Type*} [Fintype n] [DecidableEq n] [Fintype d]
    {ε₁ ε₂ : ℝ} (hε : ε₁ ≤ ε₂) :
    epsConsensusSafeSet n d ε₁ ⊆ epsConsensusSafeSet n d ε₂ :=
  fun _ ⟨hD, hb⟩ ↦ ⟨hD.trans hε, hb⟩

end SafeSet

/-! ### 7. Spectral Attainment and Circulant Discrete Fourier Transform Formulas -/

section SpectralAndCirculant

section SpectralAttainment

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- If `0 ≤ μ` bounds `‖W v‖₂ ≤ μ * ‖v‖₂` on `disagreementSubspace n` and `W` admits a nonzero
vector `v₀ ∈ disagreementSubspace n` with `W v₀ = μ • v₀` or `W v₀ = (-μ) • v₀`, then
`consensusContractionRate W = μ`. -/
theorem consensusContractionRate_eq_of_bound_and_eigenvector (W : Matrix n n ℝ) {μ : ℝ}
    (hμ : 0 ≤ μ)
    (hbound : ∀ v ∈ disagreementSubspace n, ‖Matrix.toEuclideanLin W v‖ ≤ μ * ‖v‖)
    (heig : ∃ v₀ ∈ disagreementSubspace n, v₀ ≠ 0 ∧
      (Matrix.toEuclideanLin W v₀ = μ • v₀ ∨ Matrix.toEuclideanLin W v₀ = (-μ) • v₀)) :
    consensusContractionRate W = μ := by
  refine le_antisymm (consensusContractionRate_le_of_bound W hμ hbound) ?_
  obtain ⟨v₀, hv₀_mem, hv₀_ne, hv₀_eq⟩ := heig
  have hnorm_pos : 0 < ‖v₀‖ := norm_pos_iff.mpr hv₀_ne
  have hnorm_eq : ‖Matrix.toEuclideanLin W v₀‖ = μ * ‖v₀‖ := by
    rcases hv₀_eq with h | h <;> rw [h, norm_smul, Real.norm_eq_abs]
    · rw [abs_of_nonneg hμ]
    · rw [abs_neg, abs_of_nonneg hμ]
  have hle := norm_toEuclideanLin_le_consensusContractionRate W hv₀_mem
  rw [hnorm_eq] at hle
  exact le_of_mul_le_mul_right hle hnorm_pos

/-- For any symmetric doubly stochastic matrix `W` on a finite domain with `1 < card n`, there
exists a real eigenvalue `μ` and a nonzero eigenvector `v ∈ disagreementSubspace n` satisfying
`W v = μ • v` and `consensusContractionRate W = |μ|`. -/
theorem exists_eigenvector_mem_disagreementSubspace_abs_eq_consensusContractionRate
    (hn : 1 < Fintype.card n) {W : Matrix n n ℝ} (hSymm : W.IsSymm)
    (hW : W ∈ doublyStochastic ℝ n) :
    ∃ μ : ℝ, ∃ v ∈ disagreementSubspace n, v ≠ 0 ∧
      Matrix.toEuclideanLin W v = μ • v ∧ consensusContractionRate W = |μ| := by
  let S := disagreementSubspace n
  let T : S →ₗ[ℝ] S :=
    { toFun := fun x ↦ ⟨Matrix.toEuclideanLin W x.1,
        toEuclideanLin_mem_disagreementSubspace_of_mem_doublyStochastic hW x.2⟩
      map_add' := fun x y ↦ Subtype.ext (map_add (Matrix.toEuclideanLin W) x.1 y.1)
      map_smul' := fun c x ↦ Subtype.ext (map_smul (Matrix.toEuclideanLin W) c x.1) }
  have hTsymm : T.IsSymmetric := fun x y ↦ by
    change ⟪Matrix.toEuclideanLin W x.1, y.1⟫_ℝ = ⟪x.1, Matrix.toEuclideanLin W y.1⟫_ℝ
    simp only [PiLp.inner_apply, Matrix.toLpLin_apply, RCLike.inner_apply, conj_trivial, mulVec,
      dotProduct, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [show W j i = W i j from congrFun (congrFun hSymm i) j]; ring
  obtain ⟨v₁, hv₁_mem, hv₁_ne⟩ := exists_ne_zero_mem_disagreementSubspace_of_one_lt_card hn
  have hS_nontriv : Nontrivial S :=
    ⟨⟨0, ⟨v₁, hv₁_mem⟩, fun h ↦ hv₁_ne (congrArg Subtype.val h).symm⟩⟩
  set m := Module.finrank ℝ S
  have hFin_ne : (Finset.univ : Finset (Fin m)).Nonempty :=
    ⟨⟨0, Module.finrank_pos⟩, Finset.mem_univ _⟩
  let b : OrthonormalBasis (Fin m) ℝ S := hTsymm.eigenvectorBasis rfl
  let eig : Fin m → ℝ := hTsymm.eigenvalues rfl
  obtain ⟨k₀, -, hk₀_max⟩ :=
    Finset.exists_max_image Finset.univ (fun k : Fin m ↦ |eig k|) hFin_ne
  let u₀ : S := b k₀
  have hu₀_norm : ‖(u₀ : EuclideanSpace ℝ n)‖ = 1 := b.orthonormal.1 k₀
  have hu₀_ne : (u₀ : EuclideanSpace ℝ n) ≠ 0 := fun h0 ↦ by simp [h0] at hu₀_norm
  have hu₀_eig : Matrix.toEuclideanLin W u₀.1 = eig k₀ • u₀.1 :=
    congrArg Subtype.val (hTsymm.apply_eigenvectorBasis rfl k₀)
  have hbound : ∀ v ∈ S, ‖Matrix.toEuclideanLin W v‖ ≤ |eig k₀| * ‖v‖ := by
    intro v hv
    let x : S := ⟨v, hv⟩
    have hTx : ‖Matrix.toEuclideanLin W v‖ = ‖T x‖ := rfl
    have hxv : ‖v‖ = ‖x‖ := rfl
    rw [hTx, hxv, ← sq_le_sq₀ (norm_nonneg _) (by positivity),
      ← b.repr.norm_map (T x), ← b.repr.norm_map x, mul_pow,
      EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq, Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ ↦ ?_
    have hrepr : (b.repr (T x)) k = eig k * (b.repr x) k := by
      simpa [b, eig] using hTsymm.eigenvectorBasis_apply_self_apply rfl x k
    rw [hrepr, mul_pow, ← sq_abs (eig k)]
    exact mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (abs_nonneg _) (hk₀_max k (Finset.mem_univ k)) 2) (sq_nonneg _)
  have heig_abs : Matrix.toEuclideanLin W u₀.1 = |eig k₀| • u₀.1 ∨
      Matrix.toEuclideanLin W u₀.1 = (-|eig k₀|) • u₀.1 := by
    rcases le_total 0 (eig k₀) with hge | hle
    · left; rwa [abs_of_nonneg hge]
    · right; rwa [abs_of_nonpos hle, neg_neg]
  refine ⟨eig k₀, u₀.1, u₀.2, hu₀_ne, hu₀_eig,
    consensusContractionRate_eq_of_bound_and_eigenvector W (abs_nonneg _) hbound
      ⟨u₀.1, u₀.2, hu₀_ne, heig_abs⟩⟩

/-- For any symmetric doubly stochastic matrix `W` on a finite domain with `1 < card n`,
`consensusContractionRate W` is the greatest absolute value of a real eigenvalue of `W` restricted
to `disagreementSubspace n`. -/
theorem isGreatest_abs_eigenvalue_disagreementSubspace (hn : 1 < Fintype.card n)
    {W : Matrix n n ℝ} (hSymm : W.IsSymm) (hW : W ∈ doublyStochastic ℝ n) :
    IsGreatest
      {r : ℝ | ∃ μ : ℝ, r = |μ| ∧ ∃ v ∈ disagreementSubspace n, v ≠ 0 ∧
        Matrix.toEuclideanLin W v = μ • v}
      (consensusContractionRate W) := by
  refine ⟨?_, ?_⟩
  · obtain ⟨μ, v, hv, hv_ne, heig, hrate⟩ :=
      exists_eigenvector_mem_disagreementSubspace_abs_eq_consensusContractionRate hn hSymm hW
    exact ⟨μ, hrate, v, hv, hv_ne, heig⟩
  · rintro r ⟨μ, rfl, v, hv, hv_ne, heig⟩
    have hpos : 0 < ‖v‖ := norm_pos_iff.mpr hv_ne
    have hle := norm_toEuclideanLin_le_consensusContractionRate W hv
    rw [heig, norm_smul, Real.norm_eq_abs] at hle
    exact le_of_mul_le_mul_right hle hpos

end SpectralAttainment

section CirculantDFT

/-- Primitive `N`-th root of unity `ω_N = exp(2 π i / N)` for the Discrete Fourier Transform. -/
noncomputable def dftRoot (N : ℕ) : ℂ := Complex.exp (2 * Real.pi * Complex.I / N)

theorem dftRoot_def (N : ℕ) : dftRoot N = Complex.exp (2 * Real.pi * Complex.I / N) := rfl

@[simp] theorem dftRoot_pow_self {N : ℕ} [NeZero N] : dftRoot N ^ N = 1 := by
  have hN : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  rw [dftRoot_def, ← Complex.exp_nat_mul, mul_div_cancel₀ _ hN, Complex.exp_two_pi_mul_I]

/-- The `k`-th Discrete Fourier Transform mode vector `x^{(k)}_l = ω_N^{l k}` on `Fin N`. -/
noncomputable def dftModeVec (N : ℕ) (k : Fin N) (l : Fin N) : ℂ := dftRoot N ^ ((l : ℕ) * (k : ℕ))

theorem dftModeVec_def (N : ℕ) (k : Fin N) :
    dftModeVec N k = fun l : Fin N ↦ dftRoot N ^ ((l : ℕ) * (k : ℕ)) := rfl

@[simp, grind =] theorem dftModeVec_apply (N : ℕ) (k l : Fin N) :
    dftModeVec N k l = dftRoot N ^ ((l : ℕ) * (k : ℕ)) := rfl

/-- Discrete Fourier Transform matrix `F_{j k} = ω_N^{j k}` whose `k`-th column is
`dftModeVec N k`. -/
noncomputable def dftMatrix (N : ℕ) : Matrix (Fin N) (Fin N) ℂ :=
  Matrix.of fun j k ↦ dftModeVec N k j

theorem dftMatrix_def (N : ℕ) :
    dftMatrix N = Matrix.of fun j k ↦ dftModeVec N k j := rfl

@[simp, grind =] theorem dftMatrix_apply (N : ℕ) (j k : Fin N) :
    dftMatrix N j k = dftRoot N ^ ((j : ℕ) * (k : ℕ)) := rfl

/-- The Discrete Fourier Transform matrix `dftMatrix N` is symmetric. -/
theorem isSymm_dftMatrix (N : ℕ) : (dftMatrix N).IsSymm := by
  ext j k; simp [dftMatrix_apply, mul_comm]

/-- Discrete Fourier Transform eigenvector formula for real row-circulant matrices: for every
`k : Fin N`, `dftModeVec N k` is a complex eigenvector of `rowCirculant w` with eigenvalue
`∑ j : Fin N, w j * ω_N^{j k}`. -/
theorem rowCirculant_dftModeVec_mulVec {N : ℕ} [NeZero N] (w : Fin N → ℝ) (k : Fin N) :
    (Matrix.rowCirculant w).map Complex.ofReal *ᵥ dftModeVec N k =
      (∑ j : Fin N, (w j : ℂ) * dftRoot N ^ ((j : ℕ) * (k : ℕ))) • dftModeVec N k := by
  let r : ℂ := dftRoot N ^ (k : ℕ)
  have hr : r ^ N = 1 := by
    dsimp only [r]; rw [← pow_mul, mul_comm, pow_mul, dftRoot_pow_self, one_pow]
  have hvec : dftModeVec N k = fun l : Fin N ↦ r ^ (l : ℕ) := by
    ext l; simp only [dftModeVec_apply, r, ← pow_mul, mul_comm (k : ℕ) (l : ℕ)]
  have heval : (Matrix.circulantPoly (fun j : Fin N ↦ (w j : ℂ))).eval r =
      ∑ j : Fin N, (w j : ℂ) * dftRoot N ^ ((j : ℕ) * (k : ℕ)) := by
    rw [Matrix.eval_circulantPoly]
    exact Finset.sum_congr rfl fun j _ ↦ by simp only [r, ← pow_mul, mul_comm (k : ℕ) (j : ℕ)]
  rw [Matrix.map_rowCirculant, hvec, Matrix.rowCirculant_mulVec_pow hr, heval]

/-- Matrix-vector Discrete Fourier Transform eigenvalue identity `W x^{(k)} = (F w)_k x^{(k)}`
expressing the `k`-th eigenvalue of `rowCirculant w` as the `k`-th entry of `dftMatrix N *ᵥ w`. -/
theorem rowCirculant_dftModeVec_mulVec_eq_dftMatrix_mulVec {N : ℕ} [NeZero N] (w : Fin N → ℝ)
    (k : Fin N) :
    (Matrix.rowCirculant w).map Complex.ofReal *ᵥ dftModeVec N k =
      ((dftMatrix N *ᵥ fun j ↦ (w j : ℂ)) k) • dftModeVec N k := by
  rw [rowCirculant_dftModeVec_mulVec]
  congr 1
  simp [mulVec, dotProduct, dftMatrix_apply, mul_comm]

private lemma norm_dftRoot (N : ℕ) : ‖dftRoot N‖ = 1 := by
  have h : (2 * (Real.pi : ℂ) * Complex.I / (N : ℂ)) =
      ((2 * Real.pi / (N : ℝ) : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [dftRoot_def, h, Complex.norm_exp_ofReal_mul_I]

private lemma norm_dftModeVec (N : ℕ) (k l : Fin N) : ‖dftModeVec N k l‖ = 1 := by
  rw [dftModeVec_apply, norm_pow, norm_dftRoot, one_pow]

/-- Every nonzero Discrete Fourier Transform mode vector `dftModeVec N k` (`k ≠ 0`) has
coordinate sum equal to zero. -/
theorem sum_dftModeVec_of_ne_zero {N : ℕ} [NeZero N] {k : Fin N} (hk : k ≠ 0) :
    ∑ l : Fin N, dftModeVec N k l = 0 := by
  let r : ℂ := dftRoot N ^ (k : ℕ)
  have hr_pow : r ^ N = 1 := by
    dsimp only [r]; rw [← pow_mul, mul_comm, pow_mul, dftRoot_pow_self, one_pow]
  have hr_ne : r ≠ 1 := by
    intro hr1
    have hexp : Complex.exp (((k : ℕ) : ℂ) * (2 * ↑Real.pi * Complex.I / (N : ℂ))) = 1 := by
      simpa [r, dftRoot_def, ← Complex.exp_nat_mul] using hr1
    obtain ⟨m, hm⟩ := Complex.exp_eq_one_iff.mp hexp
    have hN_ne : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
    have hpi_ne : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 :=
      mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
        Complex.I_ne_zero
    have hmul : ((k : ℕ) : ℂ) * (2 * ↑Real.pi * Complex.I) =
        ((m : ℂ) * (N : ℂ)) * (2 * ↑Real.pi * Complex.I) := by
      calc ((k : ℕ) : ℂ) * (2 * ↑Real.pi * Complex.I)
          = ((k : ℕ) : ℂ) * ((2 * ↑Real.pi * Complex.I / (N : ℂ)) * (N : ℂ)) := by
              rw [div_mul_cancel₀ _ hN_ne]
        _ = (((k : ℕ) : ℂ) * (2 * ↑Real.pi * Complex.I / (N : ℂ))) * (N : ℂ) := by ring
        _ = ((m : ℂ) * (2 * ↑Real.pi * Complex.I)) * (N : ℂ) := by rw [hm]
        _ = ((m : ℂ) * (N : ℂ)) * (2 * ↑Real.pi * Complex.I) := by ring
    have hcancel : ((k : ℕ) : ℂ) = (m : ℂ) * (N : ℂ) := mul_right_cancel₀ hpi_ne hmul
    have hint : ((k : ℕ) : ℤ) = m * (N : ℤ) := by exact_mod_cast hcancel
    have hk_pos : (0 : ℤ) < ((k : ℕ) : ℤ) :=
      Int.natCast_pos.mpr (Nat.pos_of_ne_zero (Fin.val_ne_of_ne hk))
    have hk_lt : ((k : ℕ) : ℤ) < (N : ℤ) := Int.ofNat_lt.mpr k.isLt
    rcases le_or_gt m 0 with hm0 | hm0
    · have hle : m * (N : ℤ) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hm0 (by positivity)
      omega
    · have hge : (N : ℤ) ≤ m * (N : ℤ) := by
        simpa using mul_le_mul_of_nonneg_right hm0 (show (0 : ℤ) ≤ (N : ℤ) by positivity)
      omega
  have hvec : ∀ l : Fin N, dftModeVec N k l = r ^ (l : ℕ) := fun l ↦ by
    simp only [dftModeVec_apply, r, ← pow_mul, mul_comm (k : ℕ) (l : ℕ)]
  simp_rw [hvec]
  rw [Fin.sum_univ_eq_sum_range]
  have hgeom : (∑ l ∈ Finset.range N, r ^ l) * (r - 1) = 0 := by
    rw [geom_sum_mul, hr_pow, sub_self]
  exact (mul_eq_zero.mp hgeom).resolve_right (sub_ne_zero.mpr hr_ne)

private lemma star_dftMatrix_mul_dftMatrix {N : ℕ} [NeZero N] (l j k : Fin N) :
    star (dftMatrix N l j) * dftMatrix N l k = dftModeVec N (k - j) l := by
  let r : ℂ := dftRoot N ^ (l : ℕ)
  have hr : r ^ N = 1 := by
    dsimp only [r]; rw [← pow_mul, mul_comm, pow_mul, dftRoot_pow_self, one_pow]
  have hmod : ∀ m : ℕ, r ^ (m % N) = r ^ m := fun m ↦ by
    conv_rhs => rw [← Nat.div_add_mod m N]
    rw [pow_add, pow_mul, hr, one_pow, one_mul]
  have hmul : dftMatrix N l k = dftModeVec N (k - j) l * dftMatrix N l j := by
    have hk_eq : k = (k - j) + j := (sub_add_cancel k j).symm
    have hval : (k : ℕ) = (((k - j : Fin N) : ℕ) + (j : ℕ)) % N := by
      conv_lhs => rw [hk_eq]
      exact Fin.val_add (k - j) j
    have hpow : r ^ (k : ℕ) = r ^ ((k - j : Fin N) : ℕ) * r ^ (j : ℕ) := by
      rw [hval, hmod, pow_add]
    simpa only [dftMatrix_apply, dftModeVec_apply, r, ← pow_mul] using hpow
  have hconj : star (dftMatrix N l j) * dftMatrix N l j = 1 := by
    change (starRingEnd ℂ) (dftMatrix N l j) * dftMatrix N l j = 1
    rw [Complex.conj_mul', dftMatrix_def, Matrix.of_apply, norm_dftModeVec, Complex.ofReal_one,
      one_pow]
  calc star (dftMatrix N l j) * dftMatrix N l k
      = star (dftMatrix N l j) * (dftModeVec N (k - j) l * dftMatrix N l j) := by rw [hmul]
    _ = dftModeVec N (k - j) l * (star (dftMatrix N l j) * dftMatrix N l j) := by ring
    _ = dftModeVec N (k - j) l := by rw [hconj, mul_one]

private lemma conjTranspose_dftMatrix_mul_self {N : ℕ} [NeZero N] :
    (dftMatrix N)ᴴ * dftMatrix N = (N : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ) := by
  ext j k
  rw [Matrix.mul_apply]
  simp_rw [Matrix.conjTranspose_apply, star_dftMatrix_mul_dftMatrix]
  by_cases hjk : j = k
  · subst hjk
    simp [dftModeVec_apply]
  · rw [sum_dftModeVec_of_ne_zero (sub_ne_zero.mpr (Ne.symm hjk))]
    simp [hjk]

private lemma dftMatrix_mul_conjTranspose_self {N : ℕ} [NeZero N] :
    dftMatrix N * (dftMatrix N)ᴴ = (N : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ) := by
  have hsymm : ∀ a b : Fin N, dftMatrix N a b = dftMatrix N b a := fun a b ↦
    congrFun (congrFun (isSymm_dftMatrix N) b) a
  ext j k
  have hkj := congrFun (congrFun (conjTranspose_dftMatrix_mul_self (N := N)) k) j
  have heq : (dftMatrix N * (dftMatrix N)ᴴ) j k = ((dftMatrix N)ᴴ * dftMatrix N) k j := by
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [hsymm j l, hsymm k l, mul_comm]
  rw [heq, hkj]
  simp [Matrix.one_apply, eq_comm]

private lemma sum_norm_sq_conjTranspose_dftMatrix_mulVec {N : ℕ} [NeZero N] (u : Fin N → ℂ) :
    ∑ k : Fin N, ‖((dftMatrix N)ᴴ *ᵥ u) k‖ ^ 2 = (N : ℝ) * ∑ j : Fin N, ‖u j‖ ^ 2 := by
  apply Complex.ofReal_injective
  have hdot : ∀ z : Fin N → ℂ,
      ((∑ k : Fin N, ‖z k‖ ^ 2 : ℝ) : ℂ) = star z ⬝ᵥ z := fun z ↦ by
    push_cast
    simp only [dotProduct, Pi.star_apply]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    exact (Complex.conj_mul' (z k)).symm
  rw [hdot, Complex.ofReal_mul, Complex.ofReal_natCast, hdot, Matrix.star_mulVec,
    Matrix.conjTranspose_conjTranspose, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec,
    dftMatrix_mul_conjTranspose_self, Matrix.smul_mulVec, Matrix.one_mulVec,
    dotProduct_smul, smul_eq_mul]

private lemma conjTranspose_dftMatrix_mulVec_rowCirculant {N : ℕ} [NeZero N] (w : Fin N → ℝ)
    (u : Fin N → ℂ) (k : Fin N) :
    ((dftMatrix N)ᴴ *ᵥ ((Matrix.rowCirculant w).map Complex.ofReal *ᵥ u)) k =
      (dftMatrix N *ᵥ fun j ↦ (w j : ℂ)) k * ((dftMatrix N)ᴴ *ᵥ u) k := by
  set Wc : Matrix (Fin N) (Fin N) ℂ := (Matrix.rowCirculant w).map Complex.ofReal
  set eig : Fin N → ℂ := dftMatrix N *ᵥ fun j ↦ (w j : ℂ)
  set F : Matrix (Fin N) (Fin N) ℂ := dftMatrix N
  have hWF : Wc * F = F * Matrix.diagonal eig := by
    ext i m
    have heig := congrFun (rowCirculant_dftModeVec_mulVec_eq_dftMatrix_mulVec w m) i
    rw [Matrix.mul_diagonal]
    simp only [Matrix.mul_apply, F, dftMatrix_def, Matrix.of_apply]
    simpa [Wc, eig, mulVec, dotProduct, mul_comm] using heig
  have hmul : (N : ℂ) • (Fᴴ * Wc) = (N : ℂ) • (Matrix.diagonal eig * Fᴴ) := by
    calc (N : ℂ) • (Fᴴ * Wc)
        = (Fᴴ * Wc) * ((N : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ)) := by
            rw [Matrix.mul_smul, Matrix.mul_one]
      _ = (Fᴴ * Wc) * (F * Fᴴ) := by rw [dftMatrix_mul_conjTranspose_self]
      _ = Fᴴ * (Wc * F) * Fᴴ := by simp only [Matrix.mul_assoc]
      _ = Fᴴ * (F * Matrix.diagonal eig) * Fᴴ := by rw [hWF]
      _ = (Fᴴ * F) * (Matrix.diagonal eig * Fᴴ) := by simp only [Matrix.mul_assoc]
      _ = ((N : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ)) * (Matrix.diagonal eig * Fᴴ) := by
            rw [conjTranspose_dftMatrix_mul_self]
      _ = (N : ℂ) • (Matrix.diagonal eig * Fᴴ) := by rw [Matrix.smul_mul, Matrix.one_mul]
  have hN_ne : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have hFHW : Fᴴ * Wc = Matrix.diagonal eig * Fᴴ := by
    ext i j
    exact mul_left_cancel₀ hN_ne (congrFun (congrFun hmul i) j)
  have hvec : Fᴴ *ᵥ (Wc *ᵥ u) = Matrix.diagonal eig *ᵥ (Fᴴ *ᵥ u) := by
    rw [Matrix.mulVec_mulVec, hFHW, ← Matrix.mulVec_mulVec]
  simpa [F, Wc, eig, Matrix.mulVec_diagonal] using congrFun hvec k

private lemma norm_dftMatrix_mulVec_le_consensusContractionRate {N : ℕ} [NeZero N]
    (w : Fin N → ℝ) {k : Fin N} (hk : k ≠ 0) :
    ‖(dftMatrix N *ᵥ fun j ↦ (w j : ℂ)) k‖ ≤
      consensusContractionRate (Matrix.rowCirculant w) := by
  set W : Matrix (Fin N) (Fin N) ℝ := Matrix.rowCirculant w
  set z : Fin N → ℂ := dftModeVec N k
  set μ : ℂ := (dftMatrix N *ᵥ fun j ↦ (w j : ℂ)) k
  let x : EuclideanSpace ℝ (Fin N) := WithLp.toLp 2 fun l ↦ (z l).re
  let y : EuclideanSpace ℝ (Fin N) := WithLp.toLp 2 fun l ↦ (z l).im
  have hsum_z : ∑ l : Fin N, z l = 0 := sum_dftModeVec_of_ne_zero hk
  have hx_mem : x ∈ disagreementSubspace (Fin N) := by
    rw [mem_disagreementSubspace]
    simpa [x, ← Complex.re_sum] using congrArg Complex.re hsum_z
  have hy_mem : y ∈ disagreementSubspace (Fin N) := by
    rw [mem_disagreementSubspace]
    simpa [y, ← Complex.im_sum] using congrArg Complex.im hsum_z
  have hWx : ∀ l : Fin N, (Matrix.toEuclideanLin W x) l = (μ * z l).re := fun l ↦ by
    have heig := congrArg Complex.re
      (congrFun (rowCirculant_dftModeVec_mulVec_eq_dftMatrix_mulVec w k) l)
    simpa [W, z, μ, x, Matrix.toLpLin_apply, mulVec, dotProduct, Complex.re_sum] using heig
  have hWy : ∀ l : Fin N, (Matrix.toEuclideanLin W y) l = (μ * z l).im := fun l ↦ by
    have heig := congrArg Complex.im
      (congrFun (rowCirculant_dftModeVec_mulVec_eq_dftMatrix_mulVec w k) l)
    simpa [W, z, μ, y, Matrix.toLpLin_apply, mulVec, dotProduct, Complex.im_sum] using heig
  have hxy_sq : ∀ l : Fin N, x l ^ 2 + y l ^ 2 = 1 := fun l ↦ by
    have hn : Complex.normSq (z l) = 1 := by
      rw [Complex.normSq_eq_norm_sq, norm_dftModeVec, one_pow]
    simpa [x, y, sq, Complex.normSq_apply] using hn
  have hWxy_sq : ∀ l : Fin N,
      ((Matrix.toEuclideanLin W x) l) ^ 2 + ((Matrix.toEuclideanLin W y) l) ^ 2 = ‖μ‖ ^ 2 :=
    fun l ↦ by
      rw [hWx l, hWy l]
      have hn : Complex.normSq (μ * z l) = ‖μ‖ ^ 2 := by
        rw [Complex.normSq_eq_norm_sq, norm_mul, norm_dftModeVec, mul_one]
      simpa [sq, Complex.normSq_apply] using hn
  have hxy_norm : ‖x‖ ^ 2 + ‖y‖ ^ 2 = (N : ℝ) := by
    rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq, ← Finset.sum_add_distrib]
    simp_rw [hxy_sq]
    simp
  have hWxy_norm :
      ‖Matrix.toEuclideanLin W x‖ ^ 2 + ‖Matrix.toEuclideanLin W y‖ ^ 2 = ‖μ‖ ^ 2 * (N : ℝ) := by
    rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq, ← Finset.sum_add_distrib]
    simp_rw [hWxy_sq]
    simp [mul_comm]
  have hx_le : ‖Matrix.toEuclideanLin W x‖ ^ 2 ≤ (consensusContractionRate W * ‖x‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (norm_toEuclideanLin_le_consensusContractionRate W hx_mem) 2
  have hy_le : ‖Matrix.toEuclideanLin W y‖ ^ 2 ≤ (consensusContractionRate W * ‖y‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (norm_toEuclideanLin_le_consensusContractionRate W hy_mem) 2
  have hsum_le : ‖μ‖ ^ 2 * (N : ℝ) ≤ consensusContractionRate W ^ 2 * (N : ℝ) := by
    calc ‖μ‖ ^ 2 * (N : ℝ)
        = ‖Matrix.toEuclideanLin W x‖ ^ 2 + ‖Matrix.toEuclideanLin W y‖ ^ 2 := hWxy_norm.symm
      _ ≤ (consensusContractionRate W * ‖x‖) ^ 2 + (consensusContractionRate W * ‖y‖) ^ 2 :=
            add_le_add hx_le hy_le
      _ = consensusContractionRate W ^ 2 * (‖x‖ ^ 2 + ‖y‖ ^ 2) := by ring
      _ = consensusContractionRate W ^ 2 * (N : ℝ) := by rw [hxy_norm]
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne N))
  exact (sq_le_sq₀ (norm_nonneg _) (consensusContractionRate_nonneg W)).mp
    (le_of_mul_le_mul_right hsum_le hN_pos)

/-- For `1 < N` and any first-row vector `w : Fin N → ℝ`, the consensus-contraction rate of the
real circulant matrix `Matrix.rowCirculant w` is the greatest modulus of the nonzero-mode Discrete
Fourier Transform eigenvalues `(dftMatrix N *ᵥ fun j ↦ (w j : ℂ)) k` (`k ≠ 0`). -/
theorem isGreatest_norm_dftMatrix_mulVec_consensusContractionRate {N : ℕ} [NeZero N] (hN : 1 < N)
    (w : Fin N → ℝ) :
    IsGreatest
      {r : ℝ | ∃ k : Fin N, k ≠ 0 ∧ r = ‖(dftMatrix N *ᵥ fun j ↦ (w j : ℂ)) k‖}
      (consensusContractionRate (Matrix.rowCirculant w)) := by
  set W : Matrix (Fin N) (Fin N) ℝ := Matrix.rowCirculant w
  set eig : Fin N → ℂ := dftMatrix N *ᵥ fun j ↦ (w j : ℂ)
  let s : Finset (Fin N) := Finset.univ.filter (· ≠ 0)
  have hs_ne : s.Nonempty :=
    ⟨⟨1, hN⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.ne_of_val_ne (by simp)⟩⟩
  obtain ⟨k₀, hk₀_mem, hk₀_max⟩ := Finset.exists_max_image s (fun k ↦ ‖eig k‖) hs_ne
  have hk₀_ne : k₀ ≠ 0 := (Finset.mem_filter.mp hk₀_mem).2
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hupper : consensusContractionRate W ≤ ‖eig k₀‖ := by
    refine consensusContractionRate_le_of_bound W (norm_nonneg (eig k₀)) fun v hv ↦ ?_
    let u : Fin N → ℂ := fun j ↦ (v j : ℂ)
    have hu_norm : ∑ j : Fin N, ‖u j‖ ^ 2 = ‖v‖ ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp [u]
    have hWu_norm :
        ∑ i : Fin N, ‖((W.map Complex.ofReal) *ᵥ u) i‖ ^ 2 =
          ‖Matrix.toEuclideanLin W v‖ ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hi : ((W.map Complex.ofReal) *ᵥ u) i = ((Matrix.toEuclideanLin W v) i : ℂ) := by
        simp [u, Matrix.toLpLin_apply, mulVec, dotProduct]
      rw [hi, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    have hu0 : ((dftMatrix N)ᴴ *ᵥ u) 0 = 0 := by
      have hv_sum : ∑ j : Fin N, v j = 0 := mem_disagreementSubspace.mp hv
      have hsum_c : ∑ j : Fin N, (v j : ℂ) = 0 := by exact_mod_cast hv_sum
      simpa [u, mulVec, dotProduct, dftMatrix_apply] using hsum_c
    have hterm_le : ∀ k : Fin N,
        ‖((dftMatrix N)ᴴ *ᵥ ((W.map Complex.ofReal) *ᵥ u)) k‖ ^ 2 ≤
          ‖eig k₀‖ ^ 2 * ‖((dftMatrix N)ᴴ *ᵥ u) k‖ ^ 2 := fun k ↦ by
      rw [conjTranspose_dftMatrix_mulVec_rowCirculant, norm_mul, mul_pow]
      by_cases hk : k = 0
      · subst hk; simp [hu0]
      · exact mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ (norm_nonneg _)
            (hk₀_max k (Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk⟩)) 2)
          (sq_nonneg _)
    have hN_sq : (N : ℝ) * ‖Matrix.toEuclideanLin W v‖ ^ 2 ≤
        (N : ℝ) * (‖eig k₀‖ * ‖v‖) ^ 2 := by
      calc (N : ℝ) * ‖Matrix.toEuclideanLin W v‖ ^ 2
          = (N : ℝ) * ∑ i : Fin N, ‖((W.map Complex.ofReal) *ᵥ u) i‖ ^ 2 := by rw [hWu_norm]
        _ = ∑ k : Fin N, ‖((dftMatrix N)ᴴ *ᵥ ((W.map Complex.ofReal) *ᵥ u)) k‖ ^ 2 :=
              (sum_norm_sq_conjTranspose_dftMatrix_mulVec _).symm
        _ ≤ ∑ k : Fin N, ‖eig k₀‖ ^ 2 * ‖((dftMatrix N)ᴴ *ᵥ u) k‖ ^ 2 :=
              Finset.sum_le_sum fun k _ ↦ hterm_le k
        _ = ‖eig k₀‖ ^ 2 * ∑ k : Fin N, ‖((dftMatrix N)ᴴ *ᵥ u) k‖ ^ 2 :=
              (Finset.mul_sum _ _ _).symm
        _ = ‖eig k₀‖ ^ 2 * ((N : ℝ) * ∑ j : Fin N, ‖u j‖ ^ 2) := by
              rw [sum_norm_sq_conjTranspose_dftMatrix_mulVec]
        _ = (N : ℝ) * (‖eig k₀‖ * ‖v‖) ^ 2 := by rw [hu_norm]; ring
    exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
      (le_of_mul_le_mul_left hN_sq hN_pos)
  have hrate : consensusContractionRate W = ‖eig k₀‖ :=
    le_antisymm hupper (norm_dftMatrix_mulVec_le_consensusContractionRate w hk₀_ne)
  exact ⟨⟨k₀, hk₀_ne, hrate⟩, fun r ⟨k, hk, hr⟩ ↦
    hr ▸ norm_dftMatrix_mulVec_le_consensusContractionRate w hk⟩

/-- When `Matrix.rowCirculant w` is symmetric, every Discrete Fourier Transform eigenvalue
`(dftMatrix N *ᵥ fun j ↦ (w j : ℂ)) k` is real and equals the cosine sum
`∑ j : Fin N, w j * Real.cos (2 * Real.pi * (j : ℕ) * (k : ℕ) / N)`. -/
theorem dftMatrix_mulVec_of_isSymm {N : ℕ} [NeZero N] {w : Fin N → ℝ}
    (hSymm : (Matrix.rowCirculant w).IsSymm) (k : Fin N) :
    (dftMatrix N *ᵥ fun j ↦ (w j : ℂ)) k =
      ↑(∑ j : Fin N, w j * Real.cos (2 * Real.pi * (j : ℕ) * (k : ℕ) / N)) := by
  have hw_neg : ∀ j : Fin N, w (-j) = w j := fun j ↦ by
    have h0j := congrFun (congrFun hSymm 0) j
    simpa [Matrix.transpose_apply, Matrix.rowCirculant_apply] using h0j
  have hstar_dft : ∀ j : Fin N, star (dftMatrix N k j) = dftMatrix N k (-j) := fun j ↦ by
    have h := star_dftMatrix_mul_dftMatrix k j 0
    simpa [dftMatrix_def, dftModeVec_apply] using h
  set S : ℂ := (dftMatrix N *ᵥ fun j ↦ (w j : ℂ)) k
  have hstar_S : star S = S := by
    have h1 : star S = ∑ j : Fin N, dftMatrix N k (-j) * (w (-j) : ℂ) := by
      simp only [S, mulVec, dotProduct, star_sum, star_mul']
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [hstar_dft j, hw_neg j]
      simp [mul_comm]
    rw [h1]
    exact Equiv.sum_comp (Equiv.neg (Fin N)) fun j ↦ dftMatrix N k j * (w j : ℂ)
  have him_S : S.im = 0 := by
    have h : -S.im = S.im := by
      simpa using congrArg Complex.im hstar_S
    linarith
  have hre_dft : ∀ j : Fin N,
      (dftMatrix N k j).re = Real.cos (2 * Real.pi * (j : ℕ) * (k : ℕ) / N) := fun j ↦ by
    have hexp : dftMatrix N k j =
        Complex.exp (((2 * Real.pi * (j : ℕ) * (k : ℕ) / N : ℝ) : ℂ) * Complex.I) := by
      rw [dftMatrix_apply, dftRoot_def, ← Complex.exp_nat_mul]
      congr 1
      push_cast
      ring
    rw [hexp, Complex.exp_ofReal_mul_I_re]
  have hre_S : S.re = ∑ j : Fin N, w j * Real.cos (2 * Real.pi * (j : ℕ) * (k : ℕ) / N) := by
    rw [show S = ∑ j : Fin N, dftMatrix N k j * (w j : ℂ) from rfl, Complex.re_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero, hre_dft j,
      mul_comm]
  rw [← hre_S]
  apply Complex.ext
  · simp
  · simp [him_S]

/-- For `1 < N` and any symmetric real circulant matrix `Matrix.rowCirculant w`,
`consensusContractionRate (Matrix.rowCirculant w)` is the greatest absolute value of the nonzero
Discrete Fourier Transform cosine sums
`|∑ j : Fin N, w j * Real.cos (2 * Real.pi * (j : ℕ) * (k : ℕ) / N)|` (`k ≠ 0`). -/
theorem isGreatest_abs_cos_sum_consensusContractionRate {N : ℕ} [NeZero N] (hN : 1 < N)
    {w : Fin N → ℝ} (hSymm : (Matrix.rowCirculant w).IsSymm) :
    IsGreatest
      {r : ℝ | ∃ k : Fin N, k ≠ 0 ∧
        r = |∑ j : Fin N, w j * Real.cos (2 * Real.pi * (j : ℕ) * (k : ℕ) / N)|}
      (consensusContractionRate (Matrix.rowCirculant w)) := by
  have hset :
      {r : ℝ | ∃ k : Fin N, k ≠ 0 ∧
        r = |∑ j : Fin N, w j * Real.cos (2 * Real.pi * (j : ℕ) * (k : ℕ) / N)|} =
      {r : ℝ | ∃ k : Fin N, k ≠ 0 ∧ r = ‖(dftMatrix N *ᵥ fun j ↦ (w j : ℂ)) k‖} := by
    ext r
    simp only [Set.mem_ofPred_eq, dftMatrix_mulVec_of_isSymm hSymm, Complex.norm_real,
      Real.norm_eq_abs]
  rw [hset]
  exact isGreatest_norm_dftMatrix_mulVec_consensusContractionRate hN w

end CirculantDFT

end SpectralAndCirculant

end Papers.arxiv_2608_25099
