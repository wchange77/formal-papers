module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Truman Hickok and Sriram Nagaraj,
   "Marrying Compressed Sensing and Deep Signal Separation", arXiv:2406.15623 (v1, 2024-06-21),
   https://arxiv.org/abs/2406.15623v1. Original paper copyright (c) 2024 Truman Hickok and Sriram
   Nagaraj, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode, Section 5).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/
public import PaperLib.Statistics.HighDimensional.SparseRegression

import Mathlib.Data.Fin.Tuple.Sort

/-!
# Signal Model, Homomorphic Sensing, and Compressive Autoencoder Definitions

This module formalizes the mathematical signal model, mixing operators, stacked signal spaces,
homomorphic compressive sensing assumptions, separation oracle notions, and autoencoder
architectures studied in Truman Hickok and Sriram Nagaraj, *Marrying Compressed Sensing and Deep
Signal Separation* (`arXiv:2406.15623v1`):

1. **Sparsity in a basis and restricted isometry bounds**: coordinate support cardinality
   (`Papers.arxiv_2406_15623.supportCard`), $k$-sparsity with respect to a fixed invertible basis
   matrix (`Papers.arxiv_2406_15623.IsKSparseInBasis`), existential $k$-sparsity
   (`Papers.arxiv_2406_15623.IsKSparse`) with the per-signal basis trivialization
   (`Papers.arxiv_2406_15623.isKSparse_of_one_le`), and the restricted isometry property
   (`Papers.arxiv_2406_15623.HasRestrictedIsometry`) with Euclidean norm distortion bounds
   (`Papers.arxiv_2406_15623.norm_sq_toEuclideanLin_bounds_of_hasRestrictedIsometry`).
2. **Commutative distributive mixing operators and $k$-fold signal mixtures**: abstract mixing
   operators (`Papers.arxiv_2406_15623.IsMixingOp`) and their non-unital commutative ring structure
   (`Papers.arxiv_2406_15623.IsMixingOp.toNonUnitalCommRing`), entrywise Hadamard mixing
   (`Papers.arxiv_2406_15623.hadamardMix`), $k$-fold iterated mixtures
   (`Papers.arxiv_2406_15623.iteratedMix`) with full permutation invariance
   (`Papers.arxiv_2406_15623.IsMixingOp.iteratedMix_comp_perm`), and $k$-fold mixed signal sets
   (`Papers.arxiv_2406_15623.mixedSignals`).
3. **Stacked signal spaces and Kronecker block-diagonal lifts**: the linear isometry equivalence
   identifying $k$-tuples in $\mathbb{R}^D$ with $\mathbb{R}^{k \times D}$
   (`Papers.arxiv_2406_15623.stackedEquiv`), componentwise block maps
   (`Papers.arxiv_2406_15623.blockMap`), and linear Kronecker block-diagonal lifts
   (`Papers.arxiv_2406_15623.kroneckerLift`) together with their matrix representation via
   $I_k \otimes \Phi$ (`Papers.arxiv_2406_15623.stackedEquiv_kroneckerLift_eq_kroneckerMap`).
4. **Homomorphic sensing, perfect reconstruction, and separation operators**: homomorphic
   compressive sensing (`Papers.arxiv_2406_15623.IsSensingHom`), compressed mixed signal sets
   (`Papers.arxiv_2406_15623.compressedMixedSignals`), perfect reconstruction over all mixture
   orders $1 \le m \le N$ (`Papers.arxiv_2406_15623.IsPerfectReconstructor`), ordered,
   canonical-monotone, and permutation-invariant separation oracles
   (`Papers.arxiv_2406_15623.IsOrderedSeparator`, `Papers.arxiv_2406_15623.IsCanonicalSeparator`,
   `Papers.arxiv_2406_15623.IsPermSeparator`), and the compressed separation operator
   $\hat{\mathcal{O}} = (I_k \otimes \Phi) \circ \mathcal{O} \circ R$
   (`Papers.arxiv_2406_15623.compressedSeparator`).
5. **Symmetric linear decoding and two-branch compressive autoencoders**: transposed-weight linear
   decoding (`Papers.arxiv_2406_15623.symmetricLinearDecoder`) with exact reconstruction identities
   under column or row orthonormality, and two-branch encoder-decoder architectures
   (`Papers.arxiv_2406_15623.twoBranchAutoencoder`).

## Formalization notes

- **Per-signal vs fixed-basis sparsity quantifier (Section II.A, line 81)**: Section II.A defines a
  single vector $x \in \mathbb{R}^D$ to be $k$-sparse if there exists an invertible matrix $\Psi$
  such that $\Psi x$ has at most $k$ nonzero entries (`Papers.arxiv_2406_15623.IsKSparse`). When
  $\Psi$ may depend on $x$, every vector in $\mathbb{R}^D$ is $1$-sparse
  (`Papers.arxiv_2406_15623.isKSparse_of_one_le`); compressive sensing recovery and restricted
  isometry guarantees instead require sparsity with respect to a fixed basis
  (`Papers.arxiv_2406_15623.IsKSparseInBasis`).
- **Kronecker factor order on stacked block vectors (Section II.C, lines 87, 90, 96)**: The paper
  writes $\Phi \otimes I_k$ for the block-diagonal operator $\mathrm{diag}(\Phi, \dots, \Phi)$
  acting on vertically stacked blocks $(x_{i_1}; \dots; x_{i_k}) \in \mathbb{R}^{kD}$. Under
  standard row-major block indexing `(j, i) : Fin k × Fin D`, $\mathrm{diag}(\Phi, \dots, \Phi)$
  corresponds to $I_k \otimes \Phi$, formalized by
  `Papers.arxiv_2406_15623.stackedEquiv_kroneckerLift_eq_kroneckerMap`.

## Main declarations

- `Papers.arxiv_2406_15623.supportCard`, `Papers.arxiv_2406_15623.IsKSparseInBasis`,
  `Papers.arxiv_2406_15623.IsKSparse`, `Papers.arxiv_2406_15623.isKSparse_of_one_le`,
  `Papers.arxiv_2406_15623.HasRestrictedIsometry`,
  `Papers.arxiv_2406_15623.norm_sq_toEuclideanLin_bounds_of_hasRestrictedIsometry`.
- `Papers.arxiv_2406_15623.IsMixingOp`, `Papers.arxiv_2406_15623.IsMixingOp.toNonUnitalCommRing`,
  `Papers.arxiv_2406_15623.hadamardMix`, `Papers.arxiv_2406_15623.iteratedMix`,
  `Papers.arxiv_2406_15623.IsMixingOp.iteratedMix_comp_perm`,
  `Papers.arxiv_2406_15623.mixedSignals`,
  `Papers.arxiv_2406_15623.IsMixingOp.mixedSignals_eq_monotone_setOf`.
- `Papers.arxiv_2406_15623.stackedEquiv`, `Papers.arxiv_2406_15623.blockMap`,
  `Papers.arxiv_2406_15623.kroneckerLift`,
  `Papers.arxiv_2406_15623.stackedEquiv_kroneckerLift_eq_kroneckerMap`.
- `Papers.arxiv_2406_15623.IsSensingHom`, `Papers.arxiv_2406_15623.compressedMixedSignals`,
  `Papers.arxiv_2406_15623.IsPerfectReconstructor`, `Papers.arxiv_2406_15623.IsOrderedSeparator`,
  `Papers.arxiv_2406_15623.IsCanonicalSeparator`, `Papers.arxiv_2406_15623.IsPermSeparator`,
  `Papers.arxiv_2406_15623.IsMixingOp.isPermSeparator_of_isCanonicalSeparator`,
  `Papers.arxiv_2406_15623.compressedSeparator`.
- `Papers.arxiv_2406_15623.symmetricLinearDecoder`,
  `Papers.arxiv_2406_15623.toEuclideanLin_symmetricLinearDecoder_apply_of_transpose_mul_eq_one`,
  `Papers.arxiv_2406_15623.twoBranchAutoencoder`.

## Source correspondence

Corresponds to compiled `cdss.tex` (`arXiv:2406.15623v1`):
- Section I.A (line 70): `Papers.arxiv_2406_15623.symmetricLinearDecoder`,
  `Papers.arxiv_2406_15623.toEuclideanLin_symmetricLinearDecoder_apply_of_transpose_mul_eq_one`,
  `toEuclideanLin_symmetricLinearDecoder_of_mem_range_of_mul_transpose_eq_one`.
- Section II.A (line 81): `Papers.arxiv_2406_15623.supportCard`,
  `Papers.arxiv_2406_15623.IsKSparseInBasis`, `Papers.arxiv_2406_15623.IsKSparse`,
  `Papers.arxiv_2406_15623.isKSparse_of_one_le`,
  `Papers.arxiv_2406_15623.HasRestrictedIsometry`,
  `Papers.arxiv_2406_15623.norm_sq_toEuclideanLin_bounds_of_hasRestrictedIsometry`.
- Section II.B (line 84): `Papers.arxiv_2406_15623.IsMixingOp`,
  `Papers.arxiv_2406_15623.hadamardMix`, `Papers.arxiv_2406_15623.iteratedMix`,
  `Papers.arxiv_2406_15623.IsMixingOp.iteratedMix_comp_perm`,
  `Papers.arxiv_2406_15623.mixedSignals`, `Papers.arxiv_2406_15623.stackedEquiv`,
  `Papers.arxiv_2406_15623.blockMap`, `Papers.arxiv_2406_15623.kroneckerLift`.
- Section II.C, Equation (1) (lines 86–96): `Papers.arxiv_2406_15623.IsSensingHom`,
  `Papers.arxiv_2406_15623.compressedMixedSignals`,
  `Papers.arxiv_2406_15623.IsPerfectReconstructor`, `Papers.arxiv_2406_15623.IsOrderedSeparator`,
  `Papers.arxiv_2406_15623.IsCanonicalSeparator`, `Papers.arxiv_2406_15623.IsPermSeparator`,
  `Papers.arxiv_2406_15623.compressedSeparator` (participating in Theorem 1 and the subsequent
  error-propagation theorem).
- Section III.A–B (lines 101–118): `Papers.arxiv_2406_15623.twoBranchAutoencoder`.
-/

@[expose] public section

namespace Papers.arxiv_2406_15623

/-! ### Section II.A: Sparsity in a Basis and Restricted Isometry Bridge -/

section Sparsity

/-- Number of nonzero coordinates $|\{i \in \mathrm{Fin}\, D : x_i \ne 0\}|$ of a vector
$x \in \mathbb{R}^D$, defined without requiring decidable equality on $\mathbb{R}$. -/
noncomputable def supportCard {D : ℕ} (x : EuclideanSpace ℝ (Fin D)) : ℕ :=
  {i : Fin D | x.ofLp i ≠ 0}.toFinite.toFinset.card

/-- Definitional unfolding of `EuclideanSpace.supportCard`. -/
lemma supportCard_def {D : ℕ} (x : EuclideanSpace ℝ (Fin D)) :
    supportCard x = {i : Fin D | x.ofLp i ≠ 0}.toFinite.toFinset.card := rfl

/-- Representation of `EuclideanSpace.supportCard` as the cardinality of a filtered `Finset.univ`
under any decidability instance on coordinate nonvanishing. -/
lemma supportCard_eq_card_filter {D : ℕ} (x : EuclideanSpace ℝ (Fin D))
    [DecidablePred fun i : Fin D ↦ x.ofLp i ≠ 0] :
    supportCard x = (Finset.univ.filter fun i : Fin D ↦ x.ofLp i ≠ 0).card := by
  rw [supportCard_def]
  congr 1
  ext i
  simp

/-- The zero vector in $\mathbb{R}^D$ has support cardinality zero. -/
@[simp, grind =] lemma supportCard_zero {D : ℕ} :
    supportCard (0 : EuclideanSpace ℝ (Fin D)) = 0 := by
  classical
  rw [supportCard_eq_card_filter]
  simp

/-- The support cardinality of any vector in $\mathbb{R}^D$ is at most $D$. -/
lemma supportCard_le {D : ℕ} (x : EuclideanSpace ℝ (Fin D)) : supportCard x ≤ D := by
  classical
  rw [supportCard_eq_card_filter]
  exact (Finset.card_filter_le _ _).trans (by simp)

/-- If every coordinate of $x$ outside a finset $S \subseteq \mathrm{Fin}\, D$ vanishes, then
`supportCard x` is at most $|S|$. -/
lemma supportCard_le_card_of_forall_notMem {D : ℕ} {x : EuclideanSpace ℝ (Fin D)}
    {S : Finset (Fin D)} (hx : ∀ i ∉ S, x.ofLp i = 0) : supportCard x ≤ S.card := by
  classical
  rw [supportCard_eq_card_filter]
  refine Finset.card_le_card fun i hi ↦ ?_
  by_contra hiS
  exact (Finset.mem_filter.mp hi).2 (hx i hiS)

/-- The support cardinality of $x \in \mathbb{R}^D$ vanishes if and only if $x = 0$. -/
@[simp, grind =] lemma supportCard_eq_zero_iff {D : ℕ} {x : EuclideanSpace ℝ (Fin D)} :
    supportCard x = 0 ↔ x = 0 := by
  classical
  rw [supportCard_eq_card_filter, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  refine ⟨fun h ↦ PiLp.ext fun i ↦ not_not.mp (h (Finset.mem_univ i)), fun hx i _ ↦ by simp [hx]⟩

/-- Support cardinality is invariant under negation. -/
@[simp, grind =] lemma supportCard_neg {D : ℕ} (x : EuclideanSpace ℝ (Fin D)) :
    supportCard (-x) = supportCard x := by
  classical
  rw [supportCard_eq_card_filter, supportCard_eq_card_filter]
  simp

/-- Any coordinate basis multiple `EuclideanSpace.single i a` has support cardinality at most $1$.
-/
lemma supportCard_single_le_one {D : ℕ} (i : Fin D) (a : ℝ) :
    supportCard (EuclideanSpace.single i a) ≤ 1 := by
  refine (supportCard_le_card_of_forall_notMem (S := {i}) fun j hj ↦ ?_).trans (by simp)
  simp [Finset.notMem_singleton.mp hj]

/-- Any nonzero coordinate basis multiple `EuclideanSpace.single i a` ($a \ne 0$) has support
cardinality $1$. -/
@[simp, grind =] lemma supportCard_single_of_ne_zero {D : ℕ} (i : Fin D) {a : ℝ} (ha : a ≠ 0) :
    supportCard (EuclideanSpace.single i a) = 1 := by
  classical
  rw [supportCard_eq_card_filter]
  have hsub :
      (Finset.univ.filter fun j : Fin D ↦ (EuclideanSpace.single i a).ofLp j ≠ 0) = {i} := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    by_cases hji : j = i
    · subst hji; simp [ha]
    · simp [hji]
  rw [hsub, Finset.card_singleton]

/-- A vector $x \in \mathbb{R}^D$ is $k$-sparse in the basis represented by $\Psi \in
\mathbb{R}^{D \times D}$ if $\det \Psi$ is a unit and $\Psi x$ has at most $k$ nonzero coordinates.
-/
def IsKSparseInBasis {D : ℕ} (Ψ : Matrix (Fin D) (Fin D) ℝ) (k : ℕ)
    (x : EuclideanSpace ℝ (Fin D)) : Prop :=
  IsUnit Ψ.det ∧ supportCard (Matrix.toEuclideanLin Ψ x) ≤ k

/-- Definitional unfolding of `EuclideanSpace.IsKSparseInBasis`. -/
lemma isKSparseInBasis_def {D : ℕ} (Ψ : Matrix (Fin D) (Fin D) ℝ) (k : ℕ)
    (x : EuclideanSpace ℝ (Fin D)) :
    IsKSparseInBasis Ψ k x = (IsUnit Ψ.det ∧ supportCard (Matrix.toEuclideanLin Ψ x) ≤ k) := rfl

/-- Characterization of `EuclideanSpace.IsKSparseInBasis`. -/
@[simp, grind =] lemma isKSparseInBasis_iff {D : ℕ} {Ψ : Matrix (Fin D) (Fin D) ℝ} {k : ℕ}
    {x : EuclideanSpace ℝ (Fin D)} :
    IsKSparseInBasis Ψ k x ↔ IsUnit Ψ.det ∧ supportCard (Matrix.toEuclideanLin Ψ x) ≤ k := Iff.rfl

/-- Extracting invertibility of $\det \Psi$ from `EuclideanSpace.IsKSparseInBasis`. -/
lemma IsKSparseInBasis.isUnit_det {D : ℕ} {Ψ : Matrix (Fin D) (Fin D) ℝ} {k : ℕ}
    {x : EuclideanSpace ℝ (Fin D)} (h : IsKSparseInBasis Ψ k x) : IsUnit Ψ.det := h.1

/-- Extracting the support bound $\mathrm{supportCard}(\Psi x) \le k$ from
`EuclideanSpace.IsKSparseInBasis`. -/
lemma IsKSparseInBasis.supportCard_le {D : ℕ} {Ψ : Matrix (Fin D) (Fin D) ℝ} {k : ℕ}
    {x : EuclideanSpace ℝ (Fin D)} (h : IsKSparseInBasis Ψ k x) :
    supportCard (Matrix.toEuclideanLin Ψ x) ≤ k := h.2

/-- Monotonicity of `EuclideanSpace.IsKSparseInBasis` in the sparsity level $k$. -/
lemma IsKSparseInBasis.mono {D : ℕ} {Ψ : Matrix (Fin D) (Fin D) ℝ} {k₁ k₂ : ℕ}
    {x : EuclideanSpace ℝ (Fin D)} (hk : k₁ ≤ k₂) (h : IsKSparseInBasis Ψ k₁ x) :
    IsKSparseInBasis Ψ k₂ x :=
  ⟨h.1, h.2.trans hk⟩

/-- The zero vector is $k$-sparse in every invertible basis $\Psi$. -/
lemma isKSparseInBasis_zero {D : ℕ} {Ψ : Matrix (Fin D) (Fin D) ℝ} (hΨ : IsUnit Ψ.det) (k : ℕ) :
    IsKSparseInBasis Ψ k (0 : EuclideanSpace ℝ (Fin D)) :=
  ⟨hΨ, by simp⟩

/-- Existential $k$-sparsity of a single vector $x \in \mathbb{R}^D$: there exists an invertible
matrix $\Psi \in \mathbb{R}^{D \times D}$ such that $x$ is $k$-sparse in the basis $\Psi$. -/
def IsKSparse {D : ℕ} (k : ℕ) (x : EuclideanSpace ℝ (Fin D)) : Prop :=
  ∃ Ψ : Matrix (Fin D) (Fin D) ℝ, IsKSparseInBasis Ψ k x

/-- Definitional unfolding of `EuclideanSpace.IsKSparse`. -/
lemma isKSparse_def {D : ℕ} (k : ℕ) (x : EuclideanSpace ℝ (Fin D)) :
    IsKSparse k x = ∃ Ψ : Matrix (Fin D) (Fin D) ℝ, IsKSparseInBasis Ψ k x := rfl

/-- Characterization of `EuclideanSpace.IsKSparse`. -/
@[simp, grind =] lemma isKSparse_iff {D : ℕ} {k : ℕ} {x : EuclideanSpace ℝ (Fin D)} :
    IsKSparse k x ↔ ∃ Ψ : Matrix (Fin D) (Fin D) ℝ, IsKSparseInBasis Ψ k x := Iff.rfl

/-- Any vector that is $k$-sparse in a specific basis $\Psi$ satisfies existential $k$-sparsity. -/
lemma IsKSparseInBasis.isKSparse {D : ℕ} {Ψ : Matrix (Fin D) (Fin D) ℝ} {k : ℕ}
    {x : EuclideanSpace ℝ (Fin D)} (h : IsKSparseInBasis Ψ k x) : IsKSparse k x :=
  ⟨Ψ, h⟩

/-- Monotonicity of `EuclideanSpace.IsKSparse` in the sparsity level $k$. -/
lemma IsKSparse.mono {D : ℕ} {k₁ k₂ : ℕ} {x : EuclideanSpace ℝ (Fin D)} (hk : k₁ ≤ k₂)
    (h : IsKSparse k₁ x) : IsKSparse k₂ x :=
  let ⟨Ψ, hΨ⟩ := h
  ⟨Ψ, hΨ.mono hk⟩

/-- When the invertible basis matrix $\Psi$ may vary with the signal $x$, every vector
$x \in \mathbb{R}^D$ is $k$-sparse for every $k \ge 1$. -/
theorem isKSparse_of_one_le {D k : ℕ} (hk : 1 ≤ k) (x : EuclideanSpace ℝ (Fin D)) :
    IsKSparse k x := by
  classical
  by_cases hx : x = 0
  · subst hx
    exact ⟨1, isKSparseInBasis_zero (by simp) k⟩
  · have ⟨i₀, hi₀⟩ : ∃ i₀ : Fin D, x.ofLp i₀ ≠ 0 := by
      by_contra hAll
      push Not at hAll
      exact hx (PiLp.ext hAll)
    let N : Matrix (Fin D) (Fin D) ℝ :=
      Matrix.of fun i j ↦ if i ≠ i₀ ∧ j = i₀ then x.ofLp i / x.ofLp i₀ else 0
    have hN_sq : N * N = 0 := by
      ext i m
      simp only [Matrix.mul_apply, N, Matrix.of_apply, Matrix.zero_apply]
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      by_cases hj : j = i₀ <;> simp [hj]
    have hmul : (1 - N) * (1 + N) = 1 := by
      rw [sub_mul, one_mul, mul_add, mul_one, hN_sq, add_zero, add_sub_cancel_right]
    have hdet : IsUnit (1 - N).det :=
      IsUnit.of_mul_eq_one (1 + N).det (by rw [← Matrix.det_mul, hmul, Matrix.det_one])
    have hsupp : ∀ i ∉ ({i₀} : Finset (Fin D)),
        (Matrix.toEuclideanLin (1 - N) x).ofLp i = 0 := by
      intro i hi
      have hii₀ : i ≠ i₀ := Finset.notMem_singleton.mp hi
      change (1 - N).mulVec x.ofLp i = 0
      rw [Matrix.sub_mulVec, Matrix.one_mulVec, Pi.sub_apply, Matrix.mulVec, dotProduct]
      have hsum : (∑ j : Fin D, N i j * x.ofLp j) = x.ofLp i := by
        rw [Finset.sum_eq_single i₀]
        · simp [N, hii₀, div_mul_cancel₀ _ hi₀]
        · intro j _ hj
          simp [N, hj]
        · intro habs
          exact absurd (Finset.mem_univ i₀) habs
      rw [hsum, sub_self]
    exact ⟨1 - N, hdet, (supportCard_le_card_of_forall_notMem hsupp).trans (by simpa using hk)⟩

/-- Restricted isometry property of order $k$ with constant $\delta$ for a sensing matrix
$\Phi \in \mathbb{R}^{d \times D}$: $(1 - \delta) \|v\|_2^2 \le \frac{1}{d} \|\Phi v\|_2^2 \le
(1 + \delta) \|v\|_2^2$ for every $k$-sparse vector $v \in \mathbb{R}^D$. -/
def HasRestrictedIsometry {d D : ℕ} (Φ : Matrix (Fin d) (Fin D) ℝ) (k : ℕ) (δ : ℝ) : Prop :=
  ∀ T : Finset (Fin D), T.card ≤ k → ∀ v : Fin D → ℝ, (∀ j ∉ T, v j = 0) →
    (1 - δ) * (∑ j : Fin D, v j ^ 2) ≤ (1 / (d : ℝ)) * (∑ i : Fin d, (Φ.mulVec v i) ^ 2) ∧
      (1 / (d : ℝ)) * (∑ i : Fin d, (Φ.mulVec v i) ^ 2) ≤ (1 + δ) * (∑ j : Fin D, v j ^ 2)

/-- Bridge from `Papers.arxiv_2406_15623.HasRestrictedIsometry` to unnormalized Euclidean norm
bounds: if $\Phi \in \mathbb{R}^{d \times D}$ satisfies the restricted isometry property of order
$k$ with constant $\delta$ and $x \in \mathbb{R}^D$ is $k$-sparse in the standard basis, then
$(1 - \delta) d \|x\|_2^2 \le \|\Phi x\|_2^2 \le (1 + \delta) d \|x\|_2^2$. -/
theorem norm_sq_toEuclideanLin_bounds_of_hasRestrictedIsometry {d D k : ℕ} {δ : ℝ}
    {Φ : Matrix (Fin d) (Fin D) ℝ} (hRIP : HasRestrictedIsometry Φ k δ)
    {x : EuclideanSpace ℝ (Fin D)} (hx : IsKSparseInBasis (1 : Matrix (Fin D) (Fin D) ℝ) k x) :
    (1 - δ) * (d : ℝ) * ‖x‖ ^ 2 ≤ ‖Matrix.toEuclideanLin Φ x‖ ^ 2 ∧
      ‖Matrix.toEuclideanLin Φ x‖ ^ 2 ≤ (1 + δ) * (d : ℝ) * ‖x‖ ^ 2 := by
  by_cases hd : d = 0
  · subst hd
    simp [EuclideanSpace.real_norm_sq_eq]
  · let T : Finset (Fin D) := {j : Fin D | x.ofLp j ≠ 0}.toFinite.toFinset
    have hT : T.card ≤ k := by
      have h1 := hx.supportCard_le
      simpa [supportCard_def, T] using h1
    have hv : ∀ j ∉ T, x.ofLp j = 0 := by
      intro j hj
      by_contra hj0
      exact hj (by simpa [T] using hj0)
    obtain ⟨hL, hU⟩ := hRIP T hT x.ofLp hv
    have hx_norm : (∑ j : Fin D, x.ofLp j ^ 2) = ‖x‖ ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq]
    have hΦ_norm : (d : ℝ) * ((1 / (d : ℝ)) * ∑ i : Fin d, (Φ.mulVec x.ofLp i) ^ 2) =
        ‖Matrix.toEuclideanLin Φ x‖ ^ 2 := by
      have hd0 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd
      rw [← mul_assoc, mul_one_div_cancel hd0, one_mul, EuclideanSpace.real_norm_sq_eq]
      rfl
    have hd_nonneg : (0 : ℝ) ≤ d := Nat.cast_nonneg d
    have hL' := mul_le_mul_of_nonneg_left hL hd_nonneg
    have hU' := mul_le_mul_of_nonneg_left hU hd_nonneg
    rw [hΦ_norm, hx_norm] at hL' hU'
    exact ⟨by linarith, by linarith⟩

end Sparsity

/-! ### Section II.B: Mixing Operators, Iterated Mixtures, and Mixed Signal Sets -/

section Mixing

/-- An abstract signal-mixing operator $\circledast : E \to E \to E$ on an abelian group $E$ that
is commutative, associative, and left-distributive over addition. -/
def IsMixingOp {E : Type*} [AddCommGroup E] (op : E → E → E) : Prop :=
  (∀ x y, op x y = op y x) ∧
    (∀ x y z, op x (op y z) = op (op x y) z) ∧
    (∀ x y z, op x (y + z) = op x y + op x z)

/-- Definitional unfolding of `EuclideanSpace.IsMixingOp`. -/
lemma isMixingOp_def {E : Type*} [AddCommGroup E] (op : E → E → E) :
    IsMixingOp op =
      ((∀ x y, op x y = op y x) ∧
        (∀ x y z, op x (op y z) = op (op x y) z) ∧
        (∀ x y z, op x (y + z) = op x y + op x z)) := rfl

/-- Characterization of `EuclideanSpace.IsMixingOp` via commutativity, associativity, and left
distributivity. -/
@[simp, grind =] lemma isMixingOp_iff {E : Type*} [AddCommGroup E] {op : E → E → E} :
    IsMixingOp op ↔
      (∀ x y, op x y = op y x) ∧
        (∀ x y z, op x (op y z) = op (op x y) z) ∧
        (∀ x y z, op x (y + z) = op x y + op x z) := Iff.rfl

/-- Commutativity $x \circledast y = y \circledast x$ of a mixing operator. -/
lemma IsMixingOp.comm {E : Type*} [AddCommGroup E] {op : E → E → E} (hop : IsMixingOp op)
    (x y : E) : op x y = op y x := hop.1 x y

/-- Associativity $x \circledast (y \circledast z) = (x \circledast y) \circledast z$ of a mixing
operator. -/
lemma IsMixingOp.assoc {E : Type*} [AddCommGroup E] {op : E → E → E} (hop : IsMixingOp op)
    (x y z : E) : op x (op y z) = op (op x y) z := hop.2.1 x y z

/-- Left distributivity $x \circledast (y + z) = x \circledast y + x \circledast z$ of a mixing
operator. -/
lemma IsMixingOp.left_distrib {E : Type*} [AddCommGroup E] {op : E → E → E} (hop : IsMixingOp op)
    (x y z : E) : op x (y + z) = op x y + op x z := hop.2.2 x y z

/-- Right distributivity $(x + y) \circledast z = x \circledast z + y \circledast z$ of a mixing
operator. -/
lemma IsMixingOp.right_distrib {E : Type*} [AddCommGroup E] {op : E → E → E} (hop : IsMixingOp op)
    (x y z : E) : op (x + y) z = op x z + op y z := by
  rw [hop.comm (x + y) z, hop.left_distrib, hop.comm z x, hop.comm z y]

/-- Right annihilation $x \circledast 0 = 0$ for a mixing operator. -/
lemma IsMixingOp.op_zero {E : Type*} [AddCommGroup E] {op : E → E → E} (hop : IsMixingOp op)
    (x : E) : op x 0 = 0 := by
  simpa using (hop.left_distrib x 0 0).symm

/-- Left annihilation $0 \circledast x = 0$ for a mixing operator. -/
lemma IsMixingOp.zero_op {E : Type*} [AddCommGroup E] {op : E → E → E} (hop : IsMixingOp op)
    (x : E) : op 0 x = 0 := by
  rw [hop.comm, hop.op_zero]

/-- Right negation $x \circledast (-y) = -(x \circledast y)$ for a mixing operator. -/
lemma IsMixingOp.op_neg {E : Type*} [AddCommGroup E] {op : E → E → E} (hop : IsMixingOp op)
    (x y : E) : op x (-y) = -op x y :=
  eq_neg_of_add_eq_zero_left <| by rw [← hop.left_distrib, neg_add_cancel, hop.op_zero]

/-- Left negation $(-x) \circledast y = -(x \circledast y)$ for a mixing operator. -/
lemma IsMixingOp.neg_op {E : Type*} [AddCommGroup E] {op : E → E → E} (hop : IsMixingOp op)
    (x y : E) : op (-x) y = -op x y := by
  rw [hop.comm, hop.op_neg, hop.comm]

/-- Right subtraction $x \circledast (y - z) = x \circledast y - x \circledast z$ for a mixing
operator. -/
lemma IsMixingOp.op_sub {E : Type*} [AddCommGroup E] {op : E → E → E} (hop : IsMixingOp op)
    (x y z : E) : op x (y - z) = op x y - op x z := by
  rw [sub_eq_add_neg, hop.left_distrib, hop.op_neg, ← sub_eq_add_neg]

/-- Left subtraction $(x - y) \circledast z = x \circledast z - y \circledast z$ for a mixing
operator. -/
lemma IsMixingOp.sub_op {E : Type*} [AddCommGroup E] {op : E → E → E} (hop : IsMixingOp op)
    (x y z : E) : op (x - y) z = op x z - op y z := by
  rw [hop.comm, hop.op_sub, hop.comm z x, hop.comm z y]

/-- Packaging an abelian group $E$ together with a mixing operator `op` as a
`NonUnitalCommRing E`. -/
@[instance_reducible]
def IsMixingOp.toNonUnitalCommRing {E : Type*} [AddCommGroup E] {op : E → E → E}
    (hop : IsMixingOp op) : NonUnitalCommRing E :=
  { ‹AddCommGroup E› with
    mul := op
    left_distrib := hop.left_distrib
    right_distrib := hop.right_distrib
    zero_mul := hop.zero_op
    mul_zero := hop.op_zero
    mul_assoc := fun a b c ↦ (hop.assoc a b c).symm
    mul_comm := hop.comm }

/-- Entrywise Hadamard product $(x \odot y)_i = x_i y_i$ on $\mathbb{R}^D$, providing a canonical
nontrivial example of `EuclideanSpace.IsMixingOp`. -/
def hadamardMix {D : ℕ} (x y : EuclideanSpace ℝ (Fin D)) : EuclideanSpace ℝ (Fin D) :=
  WithLp.toLp 2 fun i ↦ x.ofLp i * y.ofLp i

/-- Definitional unfolding of `EuclideanSpace.hadamardMix`. -/
lemma hadamardMix_def {D : ℕ} (x y : EuclideanSpace ℝ (Fin D)) :
    hadamardMix x y = WithLp.toLp 2 fun i ↦ x.ofLp i * y.ofLp i := rfl

/-- Coordinatewise evaluation of `EuclideanSpace.hadamardMix`. -/
@[simp, grind =] lemma ofLp_hadamardMix_apply {D : ℕ} (x y : EuclideanSpace ℝ (Fin D))
    (i : Fin D) : (hadamardMix x y).ofLp i = x.ofLp i * y.ofLp i := rfl

/-- Commutativity of `EuclideanSpace.hadamardMix`. -/
lemma hadamardMix_comm {D : ℕ} (x y : EuclideanSpace ℝ (Fin D)) :
    hadamardMix x y = hadamardMix y x := by
  ext i
  exact mul_comm _ _

/-- Associativity of `EuclideanSpace.hadamardMix`. -/
lemma hadamardMix_assoc {D : ℕ} (x y z : EuclideanSpace ℝ (Fin D)) :
    hadamardMix x (hadamardMix y z) = hadamardMix (hadamardMix x y) z := by
  ext i
  exact (mul_assoc _ _ _).symm

/-- Left distributivity of `EuclideanSpace.hadamardMix` over vector addition. -/
lemma hadamardMix_add {D : ℕ} (x y z : EuclideanSpace ℝ (Fin D)) :
    hadamardMix x (y + z) = hadamardMix x y + hadamardMix x z := by
  ext i
  exact mul_add _ _ _

/-- Right distributivity of `EuclideanSpace.hadamardMix` over vector addition. -/
lemma add_hadamardMix {D : ℕ} (x y z : EuclideanSpace ℝ (Fin D)) :
    hadamardMix (x + y) z = hadamardMix x z + hadamardMix y z := by
  ext i
  exact add_mul _ _ _

/-- Right zero law for `EuclideanSpace.hadamardMix`. -/
@[simp, grind =] lemma hadamardMix_zero {D : ℕ} (x : EuclideanSpace ℝ (Fin D)) :
    hadamardMix x 0 = 0 := by
  ext i
  simp

/-- Left zero law for `EuclideanSpace.hadamardMix`. -/
@[simp, grind =] lemma zero_hadamardMix {D : ℕ} (x : EuclideanSpace ℝ (Fin D)) :
    hadamardMix 0 x = 0 := by
  ext i
  simp

/-- Entrywise Hadamard multiplication on $\mathbb{R}^D$ satisfies `EuclideanSpace.IsMixingOp`. -/
theorem isMixingOp_hadamardMix {D : ℕ} : IsMixingOp (hadamardMix (D := D)) :=
  ⟨hadamardMix_comm, hadamardMix_assoc, hadamardMix_add⟩

/-- Right-associated $k$-fold mixture $u_0 \circledast u_1 \circledast \dots \circledast u_{k-1}$
of a tuple $u : \mathrm{Fin}\, k \to E$, defaulting to $0$ when $k = 0$ and returning $u_0$ when
$k = 1$. -/
def iteratedMix {E : Type*} [Zero E] (op : E → E → E) : ∀ {k : ℕ}, (Fin k → E) → E
  | 0, _ => 0
  | 1, u => u 0
  | _ + 2, u => op (u 0) (iteratedMix op (u ∘ Fin.succ))

/-- Evaluating `EuclideanSpace.iteratedMix` on an empty tuple ($k = 0$) returns $0$. -/
@[simp, grind =] lemma iteratedMix_zero {E : Type*} [Zero E] (op : E → E → E) (u : Fin 0 → E) :
    iteratedMix op u = 0 := rfl

/-- Evaluating `EuclideanSpace.iteratedMix` on a $1$-tuple returns its sole component $u_0$. -/
@[simp, grind =] lemma iteratedMix_one {E : Type*} [Zero E] (op : E → E → E) (u : Fin 1 → E) :
    iteratedMix op u = u 0 := rfl

/-- Evaluating `EuclideanSpace.iteratedMix` on a $2$-tuple returns $u_0 \circledast u_1$. -/
@[simp, grind =] lemma iteratedMix_two {E : Type*} [Zero E] (op : E → E → E) (u : Fin 2 → E) :
    iteratedMix op u = op (u 0) (u 1) := rfl

/-- Evaluating `EuclideanSpace.iteratedMix` on a $3$-tuple returns
$u_0 \circledast (u_1 \circledast u_2)$. -/
@[simp, grind =] lemma iteratedMix_three {E : Type*} [Zero E] (op : E → E → E) (u : Fin 3 → E) :
    iteratedMix op u = op (u 0) (op (u 1) (u 2)) := rfl

/-- Recursive unfolding of `EuclideanSpace.iteratedMix` for $(k + 2)$-tuples. -/
lemma iteratedMix_succ_succ {E : Type*} [Zero E] (op : E → E → E) {k : ℕ}
    (u : Fin (k + 2) → E) :
    iteratedMix op u = op (u 0) (iteratedMix op (u ∘ Fin.succ)) := rfl

/-- Coordinatewise product formula for $k$-fold Hadamard mixtures when $k \ge 1$. -/
@[simp, grind =] lemma ofLp_iteratedMix_hadamardMix {D k : ℕ} (hk : 1 ≤ k)
    (u : Fin k → EuclideanSpace ℝ (Fin D)) (i : Fin D) :
    (iteratedMix hadamardMix u).ofLp i = ∏ j : Fin k, (u j).ofLp i := by
  induction k with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero => simp
    | succ n =>
      rw [iteratedMix_succ_succ, ofLp_hadamardMix_apply, ih (by omega) (u ∘ Fin.succ),
        Fin.prod_univ_succ fun j ↦ (u j).ofLp i]
      rfl

private lemma IsMixingOp.iteratedMix_comp_swap_zero_one {E : Type*} [AddCommGroup E]
    {op : E → E → E} (hop : IsMixingOp op) {k : ℕ} (u : Fin (k + 2) → E) :
    iteratedMix op (u ∘ Equiv.swap 0 1) = iteratedMix op u := by
  cases k with
  | zero =>
    simp only [iteratedMix_two, Function.comp_apply, Equiv.swap_apply_left, Equiv.swap_apply_right]
    exact hop.comm (u 1) (u 0)
  | succ m =>
    rw [iteratedMix_succ_succ (u := u ∘ Equiv.swap 0 1),
      iteratedMix_succ_succ (u := (u ∘ Equiv.swap 0 1) ∘ Fin.succ),
      iteratedMix_succ_succ (u := u), iteratedMix_succ_succ (u := u ∘ Fin.succ)]
    have htail : ((u ∘ Equiv.swap 0 1) ∘ Fin.succ) ∘ Fin.succ =
        (u ∘ Fin.succ) ∘ Fin.succ := by
      ext j
      simp only [Function.comp_apply]
      rw [Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero _) (by
        intro h
        have hv := congrArg Fin.val h
        simp at hv)]
    simp only [Function.comp_apply, Fin.succ_zero_eq_one, Equiv.swap_apply_left,
      Equiv.swap_apply_right, htail]
    rw [hop.assoc, hop.comm (u 1) (u 0), ← hop.assoc]

private lemma swap_zero_succ_eq_conj {n : ℕ} (q : Fin (n + 1)) :
    Equiv.swap (0 : Fin (n + 2)) q.succ =
      (Equiv.Perm.decomposeFin.symm (0, Equiv.swap 0 q)).trans
        ((Equiv.swap 0 1).trans (Equiv.Perm.decomposeFin.symm (0, Equiv.swap 0 q))) := by
  ext i
  refine Fin.cases ?_ (fun r ↦ ?_) i
  · simp only [Equiv.swap_apply_left, Equiv.trans_apply,
      Equiv.Perm.decomposeFin_symm_apply_zero]
    rw [← Fin.succ_zero_eq_one, Equiv.Perm.decomposeFin_symm_apply_succ, Equiv.swap_self,
      Equiv.refl_apply, Equiv.swap_apply_left]
  · simp only [Equiv.trans_apply, Equiv.Perm.decomposeFin_symm_apply_succ, Equiv.swap_self,
      Equiv.refl_apply]
    by_cases hr0 : r = 0
    · subst hr0
      rw [Fin.succ_zero_eq_one, Equiv.swap_apply_left]
      by_cases hq0 : q = 0
      · subst hq0
        rw [Fin.succ_zero_eq_one, Equiv.swap_self, Equiv.swap_apply_right,
          Equiv.Perm.decomposeFin_symm_apply_zero]
      · have hq1 : q.succ ≠ (1 : Fin (n + 2)) := by
          rw [← Fin.succ_zero_eq_one]
          exact fun h ↦ hq0 (Fin.succ_inj.mp h)
        have h10 : (1 : Fin (n + 2)) ≠ 0 := by
          rw [← Fin.succ_zero_eq_one]
          exact Fin.succ_ne_zero 0
        rw [Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero q) hq1,
          Equiv.swap_apply_of_ne_of_ne h10 hq1.symm,
          Equiv.Perm.decomposeFin_symm_apply_succ, Equiv.swap_self, Equiv.refl_apply,
          Equiv.swap_apply_right, Fin.succ_zero_eq_one]
    · by_cases hrq : r = q
      · subst hrq
        rw [Equiv.swap_apply_right, Equiv.swap_apply_right, Fin.succ_zero_eq_one,
          Equiv.swap_apply_right, Equiv.Perm.decomposeFin_symm_apply_zero]
      · have hswap : Equiv.swap 0 q r = r := Equiv.swap_apply_of_ne_of_ne hr0 hrq
        have hr1 : r.succ ≠ (1 : Fin (n + 2)) := by
          rw [← Fin.succ_zero_eq_one]
          exact fun h ↦ hr0 (Fin.succ_inj.mp h)
        have hrq' : r.succ ≠ q.succ := fun h ↦ hrq (Fin.succ_inj.mp h)
        rw [Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero r) hrq', hswap,
          Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero r) hr1,
          Equiv.Perm.decomposeFin_symm_apply_succ, Equiv.swap_self, Equiv.refl_apply, hswap]

/-- Permutation invariance of $k$-fold iterated mixtures under any commutative associative mixing
operator satisfying `EuclideanSpace.IsMixingOp`. -/
theorem IsMixingOp.iteratedMix_comp_perm {E : Type*} [AddCommGroup E] {op : E → E → E}
    (hop : IsMixingOp op) {k : ℕ} (u : Fin k → E) (σ : Equiv.Perm (Fin k)) :
    iteratedMix op (u ∘ σ) = iteratedMix op u := by
  induction k with
  | zero => rfl
  | succ m ih =>
    cases m with
    | zero =>
      simp only [iteratedMix_one, Function.comp_apply, Fin.eq_zero (σ 0)]
    | succ n =>
      have h_fix : ∀ (v : Fin (n + 2) → E) (e : Equiv.Perm (Fin (n + 1))),
          iteratedMix op (v ∘ Equiv.Perm.decomposeFin.symm (0, e)) = iteratedMix op v := by
        intro v e
        rw [iteratedMix_succ_succ, iteratedMix_succ_succ (u := v)]
        have htail : (v ∘ Equiv.Perm.decomposeFin.symm (0, e)) ∘ Fin.succ =
            (v ∘ Fin.succ) ∘ e := by
          ext j
          simp
        simp only [Function.comp_apply, Equiv.Perm.decomposeFin_symm_apply_zero, htail, ih]
      have h_swap : ∀ (v : Fin (n + 2) → E) (p : Fin (n + 2)),
          iteratedMix op (v ∘ Equiv.swap 0 p) = iteratedMix op v := by
        intro v p
        refine Fin.cases ?_ (fun q ↦ ?_) p
        · simp
        · rw [swap_zero_succ_eq_conj q]
          change iteratedMix op
            (((v ∘ Equiv.Perm.decomposeFin.symm (0, Equiv.swap 0 q)) ∘ Equiv.swap 0 1) ∘
              Equiv.Perm.decomposeFin.symm (0, Equiv.swap 0 q)) = iteratedMix op v
          rw [h_fix, hop.iteratedMix_comp_swap_zero_one, h_fix]
      obtain ⟨⟨p, e⟩, rfl⟩ := Equiv.Perm.decomposeFin.symm.surjective σ
      have h_decomp : u ∘ Equiv.Perm.decomposeFin.symm (p, e) =
          (u ∘ Equiv.swap 0 p) ∘ Equiv.Perm.decomposeFin.symm (0, e) := by
        ext i
        refine Fin.cases ?_ (fun j ↦ ?_) i <;> simp
      rw [h_decomp, h_fix, h_swap]

/-- Set $\bar{\mathcal{X}}_k = \{x_{i_1} \circledast \dots \circledast x_{i_k} : 1 \le i_1, \dots,
i_k \le N\}$ of $k$-fold mixtures drawn from an indexed signal family $x : \mathrm{Fin}\, N \to
\mathbb{R}^D$. -/
def mixedSignals {D N : ℕ}
    (op : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D))
    (x : Fin N → EuclideanSpace ℝ (Fin D)) (k : ℕ) : Set (EuclideanSpace ℝ (Fin D)) :=
  Set.range fun idx : Fin k → Fin N ↦ iteratedMix op (x ∘ idx)

/-- Definitional unfolding of `EuclideanSpace.mixedSignals`. -/
lemma mixedSignals_def {D N : ℕ}
    (op : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D))
    (x : Fin N → EuclideanSpace ℝ (Fin D)) (k : ℕ) :
    mixedSignals op x k = Set.range fun idx : Fin k → Fin N ↦ iteratedMix op (x ∘ idx) := rfl

/-- Membership characterization for `EuclideanSpace.mixedSignals`. -/
@[simp, grind =] lemma mem_mixedSignals_iff {D N : ℕ}
    {op : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D)}
    {x : Fin N → EuclideanSpace ℝ (Fin D)} {k : ℕ} {z : EuclideanSpace ℝ (Fin D)} :
    z ∈ mixedSignals op x k ↔ ∃ idx : Fin k → Fin N, iteratedMix op (x ∘ idx) = z := Iff.rfl

/-- Every $k$-fold iterated mixture of signals from $x$ lies in `EuclideanSpace.mixedSignals`. -/
lemma iteratedMix_mem_mixedSignals {D N : ℕ}
    (op : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D))
    (x : Fin N → EuclideanSpace ℝ (Fin D)) {k : ℕ} (idx : Fin k → Fin N) :
    iteratedMix op (x ∘ idx) ∈ mixedSignals op x k :=
  ⟨idx, rfl⟩

/-- For $k = 1$, the set of $1$-fold mixed signals $\bar{\mathcal{X}}_1$ coincides with the
underlying signal set $\mathcal{X} = \mathrm{range}(x)$. -/
@[simp, grind =] lemma mixedSignals_one_eq_range {D N : ℕ}
    (op : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D))
    (x : Fin N → EuclideanSpace ℝ (Fin D)) :
    mixedSignals op x 1 = Set.range x := by
  ext z
  simp only [mem_mixedSignals_iff, Set.mem_range, iteratedMix_one, Function.comp_apply]
  exact ⟨fun ⟨idx, h⟩ ↦ ⟨idx 0, h⟩, fun ⟨i, h⟩ ↦ ⟨fun _ ↦ i, h⟩⟩

/-- Under `EuclideanSpace.IsMixingOp`, every $k$-fold mixed signal admits a canonically sorted
monotone index tuple. -/
theorem IsMixingOp.mixedSignals_eq_monotone_setOf {D N : ℕ}
    {op : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D)}
    (hop : IsMixingOp op) (x : Fin N → EuclideanSpace ℝ (Fin D)) (k : ℕ) :
    mixedSignals op x k =
      {z | ∃ idx : Fin k → Fin N, Monotone idx ∧ iteratedMix op (x ∘ idx) = z} := by
  ext z
  simp only [mem_mixedSignals_iff, Set.mem_ofPred]
  refine ⟨fun ⟨idx, h⟩ ↦ ⟨idx ∘ Tuple.sort idx, Tuple.monotone_sort idx, ?_⟩,
    fun ⟨idx, _, h⟩ ↦ ⟨idx, h⟩⟩
  rw [← Function.comp_assoc, hop.iteratedMix_comp_perm, h]

end Mixing

/-! ### Stacked Signal Space $\mathbb{R}^{kD}$ and Kronecker Block-Diagonal Lifts -/

section StackedAndKronecker

/-- Linear isometry equivalence identifying a stacked $k$-tuple of signals in $\mathbb{R}^D$ with a
single Euclidean vector indexed by $\mathrm{Fin}\, k \times \mathrm{Fin}\, D$. -/
noncomputable def stackedEquiv (k D : ℕ) :
    PiLp 2 (fun _ : Fin k ↦ EuclideanSpace ℝ (Fin D)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin k × Fin D) :=
  (LinearIsometryEquiv.piLpCurry ℝ 2 (fun (_ : Fin k) (_ : Fin D) ↦ ℝ)).symm.trans
    (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (Equiv.sigmaEquivProd (Fin k) (Fin D)))

/-- Definitional unfolding of `EuclideanSpace.stackedEquiv`. -/
lemma stackedEquiv_def (k D : ℕ) :
    stackedEquiv k D =
      (LinearIsometryEquiv.piLpCurry ℝ 2 (fun (_ : Fin k) (_ : Fin D) ↦ ℝ)).symm.trans
        (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (Equiv.sigmaEquivProd (Fin k) (Fin D))) := rfl

/-- Coordinatewise evaluation of `EuclideanSpace.stackedEquiv` at a block-coordinate pair
$p \in \mathrm{Fin}\, k \times \mathrm{Fin}\, D$. -/
@[simp, grind =] lemma ofLp_stackedEquiv_apply (k D : ℕ)
    (u : PiLp 2 (fun _ : Fin k ↦ EuclideanSpace ℝ (Fin D))) (p : Fin k × Fin D) :
    (stackedEquiv k D u).ofLp p = (u.ofLp p.1).ofLp p.2 := rfl

/-- Coordinatewise evaluation of the inverse of `EuclideanSpace.stackedEquiv`. -/
@[simp, grind =] lemma ofLp_stackedEquiv_symm_apply (k D : ℕ)
    (w : EuclideanSpace ℝ (Fin k × Fin D)) (j : Fin k) (i : Fin D) :
    (((stackedEquiv k D).symm w).ofLp j).ofLp i = w.ofLp (j, i) := rfl

/-- Componentwise block map $(R \otimes I_k)$ applying a (possibly nonlinear) map $f : E \to F$
independently to each of the $k$ components in `PiLp 2`. -/
def blockMap (k : ℕ) {E F : Type*} (f : E → F) (u : PiLp 2 (fun _ : Fin k ↦ E)) :
    PiLp 2 (fun _ : Fin k ↦ F) :=
  WithLp.toLp 2 fun j ↦ f (u.ofLp j)

/-- Definitional unfolding of `EuclideanSpace.blockMap`. -/
lemma blockMap_def (k : ℕ) {E F : Type*} (f : E → F) (u : PiLp 2 (fun _ : Fin k ↦ E)) :
    blockMap k f u = WithLp.toLp 2 fun j ↦ f (u.ofLp j) := rfl

/-- Componentwise evaluation of `EuclideanSpace.blockMap`. -/
@[simp, grind =] lemma ofLp_blockMap_apply (k : ℕ) {E F : Type*} (f : E → F)
    (u : PiLp 2 (fun _ : Fin k ↦ E)) (j : Fin k) :
    (blockMap k f u).ofLp j = f (u.ofLp j) := rfl

/-- Applying `EuclideanSpace.blockMap` with the identity function acts as the identity. -/
@[simp, grind =] lemma blockMap_id (k : ℕ) {E : Type*} (u : PiLp 2 (fun _ : Fin k ↦ E)) :
    blockMap k id u = u := rfl

/-- Functorial composition law for `EuclideanSpace.blockMap`. -/
lemma blockMap_comp (k : ℕ) {E F G : Type*} (g : F → G) (f : E → F)
    (u : PiLp 2 (fun _ : Fin k ↦ E)) :
    blockMap k g (blockMap k f u) = blockMap k (g ∘ f) u := rfl

/-- Evaluating `EuclideanSpace.blockMap` on `WithLp.toLp 2 u`. -/
@[simp, grind =] lemma blockMap_toLp (k : ℕ) {E F : Type*} (f : E → F) (u : Fin k → E) :
    blockMap k f (WithLp.toLp 2 u) = WithLp.toLp 2 (fun j ↦ f (u j)) := rfl

/-- Linear block-diagonal lift applying $\Phi \in \mathbb{R}^{d \times D}$ independently to each of
the $k$ signal blocks. -/
noncomputable def kroneckerLift (k : ℕ) {d D : ℕ} (Φ : Matrix (Fin d) (Fin D) ℝ) :
    PiLp 2 (fun _ : Fin k ↦ EuclideanSpace ℝ (Fin D)) →ₗ[ℝ]
      PiLp 2 (fun _ : Fin k ↦ EuclideanSpace ℝ (Fin d)) where
  toFun := blockMap k (Matrix.toEuclideanLin Φ)
  map_add' u v := by ext j i; simp [blockMap]
  map_smul' c u := by ext j i; simp [blockMap]

/-- Definitional evaluation of `EuclideanSpace.kroneckerLift`. -/
lemma kroneckerLift_def (k : ℕ) {d D : ℕ} (Φ : Matrix (Fin d) (Fin D) ℝ)
    (u : PiLp 2 (fun _ : Fin k ↦ EuclideanSpace ℝ (Fin D))) :
    kroneckerLift k Φ u = WithLp.toLp 2 fun j ↦ Matrix.toEuclideanLin Φ (u.ofLp j) := rfl

/-- Blockwise evaluation of `EuclideanSpace.kroneckerLift`. -/
@[simp, grind =] lemma ofLp_kroneckerLift_apply (k : ℕ) {d D : ℕ} (Φ : Matrix (Fin d) (Fin D) ℝ)
    (u : PiLp 2 (fun _ : Fin k ↦ EuclideanSpace ℝ (Fin D))) (j : Fin k) :
    (kroneckerLift k Φ u).ofLp j = Matrix.toEuclideanLin Φ (u.ofLp j) := rfl

/-- Evaluating `EuclideanSpace.kroneckerLift` on `WithLp.toLp 2 u`. -/
@[simp, grind =] lemma kroneckerLift_toLp (k : ℕ) {d D : ℕ} (Φ : Matrix (Fin d) (Fin D) ℝ)
    (u : Fin k → EuclideanSpace ℝ (Fin D)) :
    kroneckerLift k Φ (WithLp.toLp 2 u) =
      WithLp.toLp 2 (fun j ↦ Matrix.toEuclideanLin Φ (u j)) := rfl

/-- Expressing `EuclideanSpace.kroneckerLift` in terms of `EuclideanSpace.blockMap`. -/
lemma kroneckerLift_apply_eq_blockMap (k : ℕ) {d D : ℕ} (Φ : Matrix (Fin d) (Fin D) ℝ)
    (u : PiLp 2 (fun _ : Fin k ↦ EuclideanSpace ℝ (Fin D))) :
    kroneckerLift k Φ u = blockMap k (Matrix.toEuclideanLin Φ) u := rfl

/-- Under `EuclideanSpace.stackedEquiv`, the block-diagonal lift `EuclideanSpace.kroneckerLift`
coincides with multiplication by the Kronecker product matrix $I_k \otimes \Phi$. -/
theorem stackedEquiv_kroneckerLift_eq_kroneckerMap (k : ℕ) {d D : ℕ}
    (Φ : Matrix (Fin d) (Fin D) ℝ) (u : PiLp 2 (fun _ : Fin k ↦ EuclideanSpace ℝ (Fin D))) :
    stackedEquiv k d (kroneckerLift k Φ u) =
      Matrix.toEuclideanLin (Matrix.kroneckerMap (· * ·) (1 : Matrix (Fin k) (Fin k) ℝ) Φ)
        (stackedEquiv k D u) := by
  ext ⟨j, r⟩
  simp only [ofLp_stackedEquiv_apply, ofLp_kroneckerLift_apply, Matrix.ofLp_toLpLin,
    Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Matrix.kroneckerMap_apply, Matrix.one_apply]
  rw [Fintype.sum_prod_type]
  rw [Finset.sum_eq_single j]
  · simp
  · intro j' _ hj'
    simp [Ne.symm hj']
  · intro habs
    exact absurd (Finset.mem_univ j) habs

end StackedAndKronecker

/-! ### Section II.C: Homomorphic Sensing, Perfect Reconstruction, and Separation Oracles -/

section CompressiveSeparation

/-- Homomorphic compressive sensing property on $k$-fold mixtures of a signal collection
$x : \mathrm{Fin}\, N \to \mathbb{R}^D$:
$\Phi(x_{i_1} \circledast \dots \circledast x_{i_k}) =
\Phi x_{i_1} \circledast \dots \circledast \Phi x_{i_k}$. -/
def IsSensingHom {d D N : ℕ} (Φ : Matrix (Fin d) (Fin D) ℝ)
    (opD : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D))
    (opd : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : Fin N → EuclideanSpace ℝ (Fin D)) (k : ℕ) : Prop :=
  ∀ idx : Fin k → Fin N,
    Matrix.toEuclideanLin Φ (iteratedMix opD (x ∘ idx)) =
      iteratedMix opd (fun j ↦ Matrix.toEuclideanLin Φ (x (idx j)))

/-- Definitional unfolding of `EuclideanSpace.IsSensingHom`. -/
lemma isSensingHom_def {d D N : ℕ} (Φ : Matrix (Fin d) (Fin D) ℝ)
    (opD : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D))
    (opd : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : Fin N → EuclideanSpace ℝ (Fin D)) (k : ℕ) :
    IsSensingHom Φ opD opd x k =
      (∀ idx : Fin k → Fin N,
        Matrix.toEuclideanLin Φ (iteratedMix opD (x ∘ idx)) =
          iteratedMix opd (fun j ↦ Matrix.toEuclideanLin Φ (x (idx j)))) := rfl

/-- Characterization of `EuclideanSpace.IsSensingHom`. -/
@[simp, grind =] lemma isSensingHom_iff {d D N : ℕ} {Φ : Matrix (Fin d) (Fin D) ℝ}
    {opD : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D)}
    {opd : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {x : Fin N → EuclideanSpace ℝ (Fin D)} {k : ℕ} :
    IsSensingHom Φ opD opd x k ↔
      ∀ idx : Fin k → Fin N,
        Matrix.toEuclideanLin Φ (iteratedMix opD (x ∘ idx)) =
          iteratedMix opd (fun j ↦ Matrix.toEuclideanLin Φ (x (idx j))) := Iff.rfl

/-- Applying `EuclideanSpace.IsSensingHom` to an index tuple `idx`. -/
lemma IsSensingHom.apply {d D N : ℕ} {Φ : Matrix (Fin d) (Fin D) ℝ}
    {opD : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D)}
    {opd : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {x : Fin N → EuclideanSpace ℝ (Fin D)} {k : ℕ} (h : IsSensingHom Φ opD opd x k)
    (idx : Fin k → Fin N) :
    Matrix.toEuclideanLin Φ (iteratedMix opD (x ∘ idx)) =
      iteratedMix opd (fun j ↦ Matrix.toEuclideanLin Φ (x (idx j))) :=
  h idx

/-- Any binary mixing homomorphism $\Phi(u \circledast v) = \Phi u \circledast \Phi v$ induces
`EuclideanSpace.IsSensingHom` for every $k \in \mathbb{N}$. -/
theorem isSensingHom_of_map_mix {d D N : ℕ} {Φ : Matrix (Fin d) (Fin D) ℝ}
    {opD : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D)}
    {opd : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hmap : ∀ u v, Matrix.toEuclideanLin Φ (opD u v) =
      opd (Matrix.toEuclideanLin Φ u) (Matrix.toEuclideanLin Φ v))
    (x : Fin N → EuclideanSpace ℝ (Fin D)) (k : ℕ) :
    IsSensingHom Φ opD opd x k := by
  have hgen : ∀ {m : ℕ} (u : Fin m → EuclideanSpace ℝ (Fin D)),
      Matrix.toEuclideanLin Φ (iteratedMix opD u) =
        iteratedMix opd (fun j ↦ Matrix.toEuclideanLin Φ (u j)) := by
    intro m
    induction m with
    | zero =>
      intro u
      simp
    | succ r ih =>
      cases r with
      | zero =>
        intro u
        rfl
      | succ s =>
        intro u
        rw [iteratedMix_succ_succ, iteratedMix_succ_succ, hmap, ih (u ∘ Fin.succ)]
        rfl
  intro idx
  exact hgen (x ∘ idx)

/-- Compressed $k$-fold mixed signal set
$\Phi \bar{\mathcal{X}}_k = \{\Phi x_{i_1} \circledast \dots \circledast \Phi x_{i_k} :
1 \le i_1, \dots, i_k \le N\} \subseteq \mathbb{R}^d$. -/
noncomputable def compressedMixedSignals {d D N : ℕ} (Φ : Matrix (Fin d) (Fin D) ℝ)
    (opd : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : Fin N → EuclideanSpace ℝ (Fin D)) (k : ℕ) : Set (EuclideanSpace ℝ (Fin d)) :=
  mixedSignals opd (fun i ↦ Matrix.toEuclideanLin Φ (x i)) k

/-- Definitional unfolding of `EuclideanSpace.compressedMixedSignals`. -/
lemma compressedMixedSignals_def {d D N : ℕ} (Φ : Matrix (Fin d) (Fin D) ℝ)
    (opd : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : Fin N → EuclideanSpace ℝ (Fin D)) (k : ℕ) :
    compressedMixedSignals Φ opd x k =
      mixedSignals opd (fun i ↦ Matrix.toEuclideanLin Φ (x i)) k := rfl

/-- Membership characterization for `EuclideanSpace.compressedMixedSignals`. -/
@[simp, grind =] lemma mem_compressedMixedSignals_iff {d D N : ℕ} {Φ : Matrix (Fin d) (Fin D) ℝ}
    {opd : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {x : Fin N → EuclideanSpace ℝ (Fin D)} {k : ℕ} {y : EuclideanSpace ℝ (Fin d)} :
    y ∈ compressedMixedSignals Φ opd x k ↔
      ∃ idx : Fin k → Fin N,
        iteratedMix opd (fun j ↦ Matrix.toEuclideanLin Φ (x (idx j))) = y := Iff.rfl

/-- Under `EuclideanSpace.IsSensingHom`, the compressed mixed signal set
`compressedMixedSignals Φ opd x k` equals the image of `mixedSignals opD x k` under $\Phi$. -/
theorem IsSensingHom.compressedMixedSignals_eq_image {d D N : ℕ} {Φ : Matrix (Fin d) (Fin D) ℝ}
    {opD : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D)}
    {opd : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {x : Fin N → EuclideanSpace ℝ (Fin D)} {k : ℕ} (h : IsSensingHom Φ opD opd x k) :
    compressedMixedSignals Φ opd x k = Matrix.toEuclideanLin Φ '' mixedSignals opD x k := by
  ext y
  simp only [mem_compressedMixedSignals_iff, Set.mem_image, mem_mixedSignals_iff]
  refine ⟨fun ⟨idx, hy⟩ ↦ ⟨iteratedMix opD (x ∘ idx), ⟨idx, rfl⟩, ?_⟩,
    fun ⟨_, ⟨idx, rfl⟩, hy⟩ ↦ ⟨idx, ?_⟩⟩
  · rw [h.apply idx, hy]
  · rw [← h.apply idx, hy]

/-- Under `EuclideanSpace.IsMixingOp` in the compressed space, every compressed $k$-fold mixture
admits a monotone index tuple. -/
theorem IsMixingOp.compressedMixedSignals_eq_monotone_setOf {d D N : ℕ}
    {opd : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hopd : IsMixingOp opd) (Φ : Matrix (Fin d) (Fin D) ℝ)
    (x : Fin N → EuclideanSpace ℝ (Fin D)) (k : ℕ) :
    compressedMixedSignals Φ opd x k =
      {y | ∃ idx : Fin k → Fin N, Monotone idx ∧
        iteratedMix opd (fun j ↦ Matrix.toEuclideanLin Φ (x (idx j))) = y} :=
  hopd.mixedSignals_eq_monotone_setOf (fun i ↦ Matrix.toEuclideanLin Φ (x i)) k

/-- Perfect compressive reconstruction predicate: $R(\Phi z) = z$ for all $z \in
\bigcup_{m = 1}^N \bar{\mathcal{X}}_m$. -/
def IsPerfectReconstructor {d D N : ℕ} (Φ : Matrix (Fin d) (Fin D) ℝ)
    (R : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin D))
    (opD : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D))
    (x : Fin N → EuclideanSpace ℝ (Fin D)) : Prop :=
  ∀ m ∈ Finset.Icc 1 N, ∀ z ∈ mixedSignals opD x m, R (Matrix.toEuclideanLin Φ z) = z

/-- Definitional unfolding of `EuclideanSpace.IsPerfectReconstructor`. -/
lemma isPerfectReconstructor_def {d D N : ℕ} (Φ : Matrix (Fin d) (Fin D) ℝ)
    (R : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin D))
    (opD : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D))
    (x : Fin N → EuclideanSpace ℝ (Fin D)) :
    IsPerfectReconstructor Φ R opD x =
      (∀ m ∈ Finset.Icc 1 N, ∀ z ∈ mixedSignals opD x m, R (Matrix.toEuclideanLin Φ z) = z) := rfl

/-- Characterization of `EuclideanSpace.IsPerfectReconstructor`. -/
@[simp, grind =] lemma isPerfectReconstructor_iff {d D N : ℕ} {Φ : Matrix (Fin d) (Fin D) ℝ}
    {R : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin D)}
    {opD : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D)}
    {x : Fin N → EuclideanSpace ℝ (Fin D)} :
    IsPerfectReconstructor Φ R opD x ↔
      ∀ m ∈ Finset.Icc 1 N, ∀ z ∈ mixedSignals opD x m, R (Matrix.toEuclideanLin Φ z) = z :=
  Iff.rfl

/-- Exact reconstruction $R(\Phi z) = z$ on any $k$-fold mixed signal $z \in \bar{\mathcal{X}}_k$
with $1 \le k \le N$. -/
lemma IsPerfectReconstructor.apply_of_mem_mixedSignals {d D N k : ℕ}
    {Φ : Matrix (Fin d) (Fin D) ℝ} {R : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin D)}
    {opD : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D)}
    {x : Fin N → EuclideanSpace ℝ (Fin D)} (hR : IsPerfectReconstructor Φ R opD x)
    (hk₁ : 1 ≤ k) (hkN : k ≤ N) {z : EuclideanSpace ℝ (Fin D)} (hz : z ∈ mixedSignals opD x k) :
    R (Matrix.toEuclideanLin Φ z) = z :=
  hR k (Finset.mem_Icc.mpr ⟨hk₁, hkN⟩) z hz

/-- Exact reconstruction on any $k$-fold iterated mixture with $1 \le k \le N$. -/
lemma IsPerfectReconstructor.apply_iteratedMix {d D N k : ℕ} {Φ : Matrix (Fin d) (Fin D) ℝ}
    {R : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin D)}
    {opD : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D)}
    {x : Fin N → EuclideanSpace ℝ (Fin D)} (hR : IsPerfectReconstructor Φ R opD x)
    (hk₁ : 1 ≤ k) (hkN : k ≤ N) (idx : Fin k → Fin N) :
    R (Matrix.toEuclideanLin Φ (iteratedMix opD (x ∘ idx))) = iteratedMix opD (x ∘ idx) :=
  hR.apply_of_mem_mixedSignals hk₁ hkN (iteratedMix_mem_mixedSignals opD x idx)

/-- Exact reconstruction on each unmixed source signal $x_i$ ($i \in \mathrm{Fin}\, N$). -/
lemma IsPerfectReconstructor.apply_signal {d D N : ℕ} {Φ : Matrix (Fin d) (Fin D) ℝ}
    {R : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin D)}
    {opD : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D)}
    {x : Fin N → EuclideanSpace ℝ (Fin D)} (hR : IsPerfectReconstructor Φ R opD x) (i : Fin N) :
    R (Matrix.toEuclideanLin Φ (x i)) = x i :=
  hR.apply_of_mem_mixedSignals le_rfl (by have := i.isLt; omega)
    (by rw [mixedSignals_one_eq_range]; exact ⟨i, rfl⟩)

/-- Ordered separation oracle predicate: $\mathcal{O}(x_{i_1} \circledast \dots \circledast
x_{i_k}) = (x_{i_1}, \dots, x_{i_k})$ for every index tuple `idx`. -/
def IsOrderedSeparator {D N : ℕ}
    (op : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D))
    (x : Fin N → EuclideanSpace ℝ (Fin D)) (k : ℕ)
    (O : EuclideanSpace ℝ (Fin D) → PiLp 2 (fun _ : Fin k ↦ EuclideanSpace ℝ (Fin D))) : Prop :=
  ∀ idx : Fin k → Fin N, O (iteratedMix op (x ∘ idx)) = WithLp.toLp 2 (x ∘ idx)

/-- Definitional unfolding of `EuclideanSpace.IsOrderedSeparator`. -/
lemma isOrderedSeparator_def {D N : ℕ}
    (op : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D))
    (x : Fin N → EuclideanSpace ℝ (Fin D)) (k : ℕ)
    (O : EuclideanSpace ℝ (Fin D) → PiLp 2 (fun _ : Fin k ↦ EuclideanSpace ℝ (Fin D))) :
    IsOrderedSeparator op x k O =
      (∀ idx : Fin k → Fin N, O (iteratedMix op (x ∘ idx)) = WithLp.toLp 2 (x ∘ idx)) := rfl

/-- Characterization of `EuclideanSpace.IsOrderedSeparator`. -/
@[simp, grind =] lemma isOrderedSeparator_iff {D N : ℕ}
    {op : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D)}
    {x : Fin N → EuclideanSpace ℝ (Fin D)} {k : ℕ}
    {O : EuclideanSpace ℝ (Fin D) → PiLp 2 (fun _ : Fin k ↦ EuclideanSpace ℝ (Fin D))} :
    IsOrderedSeparator op x k O ↔
      ∀ idx : Fin k → Fin N, O (iteratedMix op (x ∘ idx)) = WithLp.toLp 2 (x ∘ idx) := Iff.rfl

/-- Applying an ordered separation oracle to an index tuple `idx`. -/
lemma IsOrderedSeparator.apply {D N : ℕ}
    {op : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D)}
    {x : Fin N → EuclideanSpace ℝ (Fin D)} {k : ℕ}
    {O : EuclideanSpace ℝ (Fin D) → PiLp 2 (fun _ : Fin k ↦ EuclideanSpace ℝ (Fin D))}
    (hO : IsOrderedSeparator op x k O) (idx : Fin k → Fin N) :
    O (iteratedMix op (x ∘ idx)) = WithLp.toLp 2 (x ∘ idx) :=
  hO idx

/-- Canonical monotone-index separation oracle predicate: $\mathcal{O}$ recovers
$(x_{i_1}, \dots, x_{i_k})$ whenever $i_1 \le \dots \le i_k$. -/
def IsCanonicalSeparator {D N : ℕ}
    (op : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D))
    (x : Fin N → EuclideanSpace ℝ (Fin D)) (k : ℕ)
    (O : EuclideanSpace ℝ (Fin D) → PiLp 2 (fun _ : Fin k ↦ EuclideanSpace ℝ (Fin D))) : Prop :=
  ∀ idx : Fin k → Fin N, Monotone idx → O (iteratedMix op (x ∘ idx)) = WithLp.toLp 2 (x ∘ idx)

/-- Definitional unfolding of `EuclideanSpace.IsCanonicalSeparator`. -/
lemma isCanonicalSeparator_def {D N : ℕ}
    (op : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D))
    (x : Fin N → EuclideanSpace ℝ (Fin D)) (k : ℕ)
    (O : EuclideanSpace ℝ (Fin D) → PiLp 2 (fun _ : Fin k ↦ EuclideanSpace ℝ (Fin D))) :
    IsCanonicalSeparator op x k O =
      (∀ idx : Fin k → Fin N, Monotone idx →
        O (iteratedMix op (x ∘ idx)) = WithLp.toLp 2 (x ∘ idx)) := rfl

/-- Characterization of `EuclideanSpace.IsCanonicalSeparator`. -/
@[simp, grind =] lemma isCanonicalSeparator_iff {D N : ℕ}
    {op : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D)}
    {x : Fin N → EuclideanSpace ℝ (Fin D)} {k : ℕ}
    {O : EuclideanSpace ℝ (Fin D) → PiLp 2 (fun _ : Fin k ↦ EuclideanSpace ℝ (Fin D))} :
    IsCanonicalSeparator op x k O ↔
      ∀ idx : Fin k → Fin N, Monotone idx →
        O (iteratedMix op (x ∘ idx)) = WithLp.toLp 2 (x ∘ idx) := Iff.rfl

/-- Applying a canonical separation oracle to a monotone index tuple `idx`. -/
lemma IsCanonicalSeparator.apply {D N : ℕ}
    {op : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D)}
    {x : Fin N → EuclideanSpace ℝ (Fin D)} {k : ℕ}
    {O : EuclideanSpace ℝ (Fin D) → PiLp 2 (fun _ : Fin k ↦ EuclideanSpace ℝ (Fin D))}
    (hO : IsCanonicalSeparator op x k O) {idx : Fin k → Fin N} (hmono : Monotone idx) :
    O (iteratedMix op (x ∘ idx)) = WithLp.toLp 2 (x ∘ idx) :=
  hO idx hmono

/-- Permutation-invariant separation oracle predicate: $\mathcal{O}$ recovers the $k$ constituent
signals up to a permutation $\sigma \in \mathfrak{S}_k$. -/
def IsPermSeparator {D N : ℕ}
    (op : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D))
    (x : Fin N → EuclideanSpace ℝ (Fin D)) (k : ℕ)
    (O : EuclideanSpace ℝ (Fin D) → PiLp 2 (fun _ : Fin k ↦ EuclideanSpace ℝ (Fin D))) : Prop :=
  ∀ idx : Fin k → Fin N, ∃ σ : Equiv.Perm (Fin k),
    O (iteratedMix op (x ∘ idx)) = WithLp.toLp 2 (x ∘ idx ∘ σ)

/-- Definitional unfolding of `EuclideanSpace.IsPermSeparator`. -/
lemma isPermSeparator_def {D N : ℕ}
    (op : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D))
    (x : Fin N → EuclideanSpace ℝ (Fin D)) (k : ℕ)
    (O : EuclideanSpace ℝ (Fin D) → PiLp 2 (fun _ : Fin k ↦ EuclideanSpace ℝ (Fin D))) :
    IsPermSeparator op x k O =
      (∀ idx : Fin k → Fin N, ∃ σ : Equiv.Perm (Fin k),
        O (iteratedMix op (x ∘ idx)) = WithLp.toLp 2 (x ∘ idx ∘ σ)) := rfl

/-- Characterization of `EuclideanSpace.IsPermSeparator`. -/
@[simp, grind =] lemma isPermSeparator_iff {D N : ℕ}
    {op : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D)}
    {x : Fin N → EuclideanSpace ℝ (Fin D)} {k : ℕ}
    {O : EuclideanSpace ℝ (Fin D) → PiLp 2 (fun _ : Fin k ↦ EuclideanSpace ℝ (Fin D))} :
    IsPermSeparator op x k O ↔
      ∀ idx : Fin k → Fin N, ∃ σ : Equiv.Perm (Fin k),
        O (iteratedMix op (x ∘ idx)) = WithLp.toLp 2 (x ∘ idx ∘ σ) := Iff.rfl

/-- Applying a permutation separation oracle to an index tuple `idx`. -/
lemma IsPermSeparator.apply {D N : ℕ}
    {op : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D)}
    {x : Fin N → EuclideanSpace ℝ (Fin D)} {k : ℕ}
    {O : EuclideanSpace ℝ (Fin D) → PiLp 2 (fun _ : Fin k ↦ EuclideanSpace ℝ (Fin D))}
    (hO : IsPermSeparator op x k O) (idx : Fin k → Fin N) :
    ∃ σ : Equiv.Perm (Fin k), O (iteratedMix op (x ∘ idx)) = WithLp.toLp 2 (x ∘ idx ∘ σ) :=
  hO idx

/-- Every ordered separation oracle is a canonical monotone-index separation oracle. -/
lemma IsOrderedSeparator.isCanonicalSeparator {D N : ℕ}
    {op : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D)}
    {x : Fin N → EuclideanSpace ℝ (Fin D)} {k : ℕ}
    {O : EuclideanSpace ℝ (Fin D) → PiLp 2 (fun _ : Fin k ↦ EuclideanSpace ℝ (Fin D))}
    (hO : IsOrderedSeparator op x k O) : IsCanonicalSeparator op x k O :=
  fun idx _ ↦ hO idx

/-- Every ordered separation oracle is a permutation separation oracle (via the identity
permutation). -/
lemma IsOrderedSeparator.isPermSeparator {D N : ℕ}
    {op : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D)}
    {x : Fin N → EuclideanSpace ℝ (Fin D)} {k : ℕ}
    {O : EuclideanSpace ℝ (Fin D) → PiLp 2 (fun _ : Fin k ↦ EuclideanSpace ℝ (Fin D))}
    (hO : IsOrderedSeparator op x k O) : IsPermSeparator op x k O :=
  fun idx ↦ ⟨Equiv.refl (Fin k), hO idx⟩

/-- Under a commutative associative mixing operator satisfying `EuclideanSpace.IsMixingOp`, every
canonical monotone-index separation oracle is a permutation separation oracle. -/
theorem IsMixingOp.isPermSeparator_of_isCanonicalSeparator {D N : ℕ}
    {op : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D)}
    (hop : IsMixingOp op) {x : Fin N → EuclideanSpace ℝ (Fin D)} {k : ℕ}
    {O : EuclideanSpace ℝ (Fin D) → PiLp 2 (fun _ : Fin k ↦ EuclideanSpace ℝ (Fin D))}
    (hO : IsCanonicalSeparator op x k O) : IsPermSeparator op x k O := by
  intro idx
  refine ⟨Tuple.sort idx, ?_⟩
  have hperm : iteratedMix op (x ∘ (idx ∘ Tuple.sort idx)) = iteratedMix op (x ∘ idx) := by
    rw [← Function.comp_assoc]
    exact hop.iteratedMix_comp_perm (x ∘ idx) (Tuple.sort idx)
  rw [← hperm, hO.apply (Tuple.monotone_sort idx)]

/-- Compressed separation operator $\hat{\mathcal{O}}(y) = (I_k \otimes \Phi)(\mathcal{O}(R(y)))$
constructed from a sensing matrix $\Phi$, an uncompressed separation operator $\mathcal{O}$, and a
reconstruction map $R$. -/
noncomputable def compressedSeparator {d D k : ℕ} (Φ : Matrix (Fin d) (Fin D) ℝ)
    (O : EuclideanSpace ℝ (Fin D) → PiLp 2 (fun _ : Fin k ↦ EuclideanSpace ℝ (Fin D)))
    (R : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin D))
    (y : EuclideanSpace ℝ (Fin d)) : PiLp 2 (fun _ : Fin k ↦ EuclideanSpace ℝ (Fin d)) :=
  kroneckerLift k Φ (O (R y))

/-- Definitional unfolding of `EuclideanSpace.compressedSeparator` as a function. -/
lemma compressedSeparator_def {d D k : ℕ} (Φ : Matrix (Fin d) (Fin D) ℝ)
    (O : EuclideanSpace ℝ (Fin D) → PiLp 2 (fun _ : Fin k ↦ EuclideanSpace ℝ (Fin D)))
    (R : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin D)) :
    compressedSeparator Φ O R = fun y ↦ kroneckerLift k Φ (O (R y)) := rfl

/-- Pointwise evaluation of `EuclideanSpace.compressedSeparator`. -/
@[simp, grind =] lemma compressedSeparator_apply {d D k : ℕ} (Φ : Matrix (Fin d) (Fin D) ℝ)
    (O : EuclideanSpace ℝ (Fin D) → PiLp 2 (fun _ : Fin k ↦ EuclideanSpace ℝ (Fin D)))
    (R : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin D)) (y : EuclideanSpace ℝ (Fin d)) :
    compressedSeparator Φ O R y = kroneckerLift k Φ (O (R y)) := rfl

/-- Componentwise evaluation of `EuclideanSpace.compressedSeparator` at block $j \in
\mathrm{Fin}\, k$. -/
@[grind =] lemma ofLp_compressedSeparator_apply {d D k : ℕ} (Φ : Matrix (Fin d) (Fin D) ℝ)
    (O : EuclideanSpace ℝ (Fin D) → PiLp 2 (fun _ : Fin k ↦ EuclideanSpace ℝ (Fin D)))
    (R : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin D)) (y : EuclideanSpace ℝ (Fin d))
    (j : Fin k) :
    (compressedSeparator Φ O R y).ofLp j = Matrix.toEuclideanLin Φ ((O (R y)).ofLp j) := rfl

end CompressiveSeparation

/-! ### Section III: Two-Branch Compressive Autoencoder Architecture -/

section Autoencoder

/-- Two-branch compressive separation autoencoder mapping a compressed input $y \in \mathbb{R}^d$
via an encoder $\mathcal{E} : \mathbb{R}^d \to \mathbb{R}^l \times \mathbb{R}^l$ and branch
decoders $\mathcal{D}_1, \mathcal{D}_2 : \mathbb{R}^l \to \mathbb{R}^d$ to a separated pair in
$\Pi_{L^2}(\mathrm{Fin}\, 2, \mathbb{R}^d)$. -/
def twoBranchAutoencoder {d l : ℕ}
    (enc : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin l))
    (dec₁ dec₂ : EuclideanSpace ℝ (Fin l) → EuclideanSpace ℝ (Fin d))
    (y : EuclideanSpace ℝ (Fin d)) : PiLp 2 (fun _ : Fin 2 ↦ EuclideanSpace ℝ (Fin d)) :=
  WithLp.toLp 2 (Fin.cases (dec₁ (enc y).1) (fun _ ↦ dec₂ (enc y).2))

/-- Definitional unfolding of `EuclideanSpace.twoBranchAutoencoder`. -/
lemma twoBranchAutoencoder_def {d l : ℕ}
    (enc : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin l))
    (dec₁ dec₂ : EuclideanSpace ℝ (Fin l) → EuclideanSpace ℝ (Fin d))
    (y : EuclideanSpace ℝ (Fin d)) :
    twoBranchAutoencoder enc dec₁ dec₂ y =
      WithLp.toLp 2 (Fin.cases (dec₁ (enc y).1) (fun _ ↦ dec₂ (enc y).2)) := rfl

/-- First output branch of `EuclideanSpace.twoBranchAutoencoder`. -/
@[simp, grind =] lemma ofLp_twoBranchAutoencoder_zero {d l : ℕ}
    (enc : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin l))
    (dec₁ dec₂ : EuclideanSpace ℝ (Fin l) → EuclideanSpace ℝ (Fin d))
    (y : EuclideanSpace ℝ (Fin d)) :
    (twoBranchAutoencoder enc dec₁ dec₂ y).ofLp 0 = dec₁ (enc y).1 := rfl

/-- Second output branch of `EuclideanSpace.twoBranchAutoencoder`. -/
@[simp, grind =] lemma ofLp_twoBranchAutoencoder_one {d l : ℕ}
    (enc : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin l))
    (dec₁ dec₂ : EuclideanSpace ℝ (Fin l) → EuclideanSpace ℝ (Fin d))
    (y : EuclideanSpace ℝ (Fin d)) :
    (twoBranchAutoencoder enc dec₁ dec₂ y).ofLp 1 = dec₂ (enc y).2 := rfl

end Autoencoder

/-! ### Section I.A: Symmetric Linear Autoencoder Decoder -/

section SymmetricAutoencoder

/-- Transposed-weight linear decoder $W^\top \in \mathbb{R}^{n \times m}$ associated to a linear
encoder matrix $W \in \mathbb{R}^{m \times n}$. -/
def symmetricLinearDecoder {m n : Type*} (W : Matrix m n ℝ) : Matrix n m ℝ :=
  W.transpose

/-- Definitional unfolding of `Papers.arxiv_2406_15623.symmetricLinearDecoder`. -/
lemma symmetricLinearDecoder_def {m n : Type*} (W : Matrix m n ℝ) :
    symmetricLinearDecoder W = W.transpose := rfl

/-- Entrywise evaluation of `Papers.arxiv_2406_15623.symmetricLinearDecoder`. -/
@[simp, grind =] lemma symmetricLinearDecoder_apply {m n : Type*} (W : Matrix m n ℝ) (j : n)
    (i : m) : symmetricLinearDecoder W j i = W i j := rfl

/-- Exact matrix-level left-inverse identity $W^\top W = I$ for
`Papers.arxiv_2406_15623.symmetricLinearDecoder` when $W$ has orthonormal columns. -/
theorem symmetricLinearDecoder_mul_self_of_transpose_mul_eq_one {m n : Type*} [Fintype m]
    [DecidableEq n] {W : Matrix m n ℝ} (hW : W.transpose * W = 1) :
    symmetricLinearDecoder W * W = 1 :=
  hW

/-- Exact Euclidean reconstruction $W^\top (W x) = x$ for every $x \in \mathbb{R}^D$ when the
encoder weight matrix $W \in \mathbb{R}^{d \times D}$ satisfies $W^\top W = I_D$. -/
theorem toEuclideanLin_symmetricLinearDecoder_apply_of_transpose_mul_eq_one {d D : ℕ}
    {W : Matrix (Fin d) (Fin D) ℝ} (hW : W.transpose * W = 1) (x : EuclideanSpace ℝ (Fin D)) :
    Matrix.toEuclideanLin (symmetricLinearDecoder W) (Matrix.toEuclideanLin W x) = x := by
  change (Matrix.toEuclideanLin (symmetricLinearDecoder W) ∘ₗ Matrix.toEuclideanLin W) x = x
  rw [← Matrix.toLpLin_mul_same, symmetricLinearDecoder_def, hW, Matrix.toLpLin_one,
    LinearMap.id_apply]

/-- Exact subspace reconstruction $W^\top (W y) = y$ on the span $\mathrm{range}(W^\top) \subseteq
\mathbb{R}^d$ when a compressive linear encoder $W \in \mathbb{R}^{l \times d}$ has orthonormal
rows ($W W^\top = I_l$). -/
theorem toEuclideanLin_symmetricLinearDecoder_of_mem_range_of_mul_transpose_eq_one {l d : ℕ}
    {W : Matrix (Fin l) (Fin d) ℝ} (hW : W * W.transpose = 1) {y : EuclideanSpace ℝ (Fin d)}
    (hy : y ∈ Set.range (Matrix.toEuclideanLin (symmetricLinearDecoder W))) :
    Matrix.toEuclideanLin (symmetricLinearDecoder W) (Matrix.toEuclideanLin W y) = y := by
  obtain ⟨z, rfl⟩ := hy
  have hcomp :
      Matrix.toEuclideanLin W (Matrix.toEuclideanLin (symmetricLinearDecoder W) z) = z := by
    change (Matrix.toEuclideanLin W ∘ₗ Matrix.toEuclideanLin (symmetricLinearDecoder W)) z = z
    rw [← Matrix.toLpLin_mul_same, symmetricLinearDecoder_def, hW, Matrix.toLpLin_one,
      LinearMap.id_apply]
  rw [hcomp]

end SymmetricAutoencoder

end Papers.arxiv_2406_15623
