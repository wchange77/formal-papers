module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cameron R. Wolfe, Anastasios Kyrillidis,
   "i-SpaSP: Structured Neural Pruning via Sparse Signal Recovery", arXiv:2112.04905 (v1),
   https://arxiv.org/abs/2112.04905. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Statistics.HighDimensional.CompressibleRecovery
public import PaperLib.NumericalAnalysis.NeuralNetwork.Operations
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Linear

/-!
# Preliminaries, Two-Layer Network Architecture, and the i-SpaSP Algorithm

This module formalizes the foundational matrix operators, row-sparsity and row-compressibility
predicates, two-layer ReLU feed-forward network architecture, Frobenius pruning objective and its
exact Fréchet gradient, iterative Sparse Structured Pruning (i-SpaSP) algorithm, and Restricted
Isometry Property assumption from `arXiv:2112.04905v1`:

1. **Column-sum operator $\mu(\cdot)$, vectorization, and row structure**: `matrixColSum`, linear
   and multiplicative identities (`matrixColSum_mul`, `matrixColSum_add`), column-stacking
   vectorization `matrixVec` and `matrixVecL1Norm`, row support `rowSupport`, `IsRowSparse`,
   submatrices `rowSubmatrix` and `colSubmatrix`, row-masking `rowMask`, and `IsRowCompressible`.
2. **Two-layer ReLU network and pruning objective**: `reluMatrix`, `twoLayerHidden`, `twoLayerNet`,
   `prunedLayerOutput`, `pruningObjective`, and the exact Fréchet derivative / Frobenius gradient
   identity `hasFDerivAt_pruningObjective` identifying $(W^{(1)})^\top V$ as $\nabla_H \mathcal{L}$.
3. **Algorithm i-SpaSP and RIP assumption**: single-iteration update `iSpaSPStep`, $t$-iteration
   active neuron set `iSpaSPActiveSet`, output residual `iSpaSPResidual`, returned pruned weight
   pair `iSpaSPPrunedWeights`, and `SatisfiesRIPAssumption`.

All declarations are proved under standard Lean axioms inside `namespace Papers.arxiv_2112_04905`.

## Main declarations

- `Papers.arxiv_2112_04905.matrixColSum`, `Papers.arxiv_2112_04905.matrixColSum_mul`,
  `Papers.arxiv_2112_04905.matrixColSum_add`.
- `Papers.arxiv_2112_04905.matrixVec`, `Papers.arxiv_2112_04905.matrixVecL1Norm`,
  `Papers.arxiv_2112_04905.rowSupport`, `Papers.arxiv_2112_04905.IsRowSparse`,
  `Papers.arxiv_2112_04905.rowSubmatrix`, `Papers.arxiv_2112_04905.colSubmatrix`,
  `Papers.arxiv_2112_04905.rowMask`, `Papers.arxiv_2112_04905.IsRowCompressible`.
- `Papers.arxiv_2112_04905.reluMatrix`, `Papers.arxiv_2112_04905.twoLayerHidden`,
  `Papers.arxiv_2112_04905.twoLayerNet`, `Papers.arxiv_2112_04905.prunedLayerOutput`,
  `Papers.arxiv_2112_04905.pruningObjective`,
  `Papers.arxiv_2112_04905.hasFDerivAt_pruningObjective`.
- `Papers.arxiv_2112_04905.iSpaSPStep`, `Papers.arxiv_2112_04905.iSpaSPActiveSet`,
  `Papers.arxiv_2112_04905.iSpaSPResidual`, `Papers.arxiv_2112_04905.iSpaSPPrunedWeights`,
  `Papers.arxiv_2112_04905.SatisfiesRIPAssumption`.

## Source correspondence

Corresponds to `i-SpaSP_l4dc2022.tex` (`arXiv:2112.04905v1`):
- `\label{S:prelim}` and `\label{eq:2layer_nn}`: `matrixColSum`, `matrixVec`, `matrixVecL1Norm`,
  `rowSupport`, `IsRowSparse`, `rowSubmatrix`, `colSubmatrix`, `rowMask`, `IsRowCompressible`,
  `reluMatrix`, `twoLayerHidden`, `twoLayerNet`, `prunedLayerOutput`.
- `\label{L:mu}`: `matrixColSum_mul`, `matrixColSum_add`.
- `\label{S:method}`, and `\label{eq:prune_obj}`: `pruningObjective`,
  `hasFDerivAt_pruningObjective`, `iSpaSPStep`, `iSpaSPActiveSet`, `iSpaSPResidual`,
  `iSpaSPPrunedWeights`.
- `\label{assm:rip}`: `SatisfiesRIPAssumption`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2112_04905

open Matrix
open PaperLib.Matrix
open scoped Matrix.Norms.Frobenius

/-! ### 1. Column-sum operator $\mu(\cdot)$, vectorization, and Lemma `\label{L:mu}` -/

section MatrixOperators

variable {m n p : Type*}

/-- Column-sum operator $\mu(X) = \sum_j X_{:, j}$ mapping a matrix $X \in \mathbb{R}^{m \times n}$
to the column vector in $\mathbb{R}^m$ of its row-wise sums across columns. -/
def matrixColSum [Fintype n] (X : Matrix m n ℝ) : m → ℝ :=
  fun i ↦ ∑ j : n, X i j

/-- Definitional unfolding of `matrixColSum`. -/
lemma matrixColSum_def [Fintype n] (X : Matrix m n ℝ) :
    matrixColSum X = fun i ↦ ∑ j : n, X i j := by rfl

@[simp]
lemma matrixColSum_apply [Fintype n] (X : Matrix m n ℝ) (i : m) :
    matrixColSum X i = ∑ j : n, X i j := by rfl

@[simp]
lemma matrixColSum_zero [Fintype n] : matrixColSum (0 : Matrix m n ℝ) = 0 := by
  ext i
  simp

/-- Multiplicative equivariance of $\mu(\cdot)$: for $A \in \mathbb{R}^{m \times n}$ and
$B \in \mathbb{R}^{n \times p}$, $\mu(A B) = A \mu(B)$. -/
theorem matrixColSum_mul [Fintype n] [Fintype p] (A : Matrix m n ℝ) (B : Matrix n p ℝ) :
    matrixColSum (A * B) = A *ᵥ matrixColSum B := by
  ext i
  simp only [matrixColSum_apply, Matrix.mul_apply, mulVec]
  calc ∑ k : p, ∑ j : n, A i j * B j k
    _ = ∑ j : n, ∑ k : p, A i j * B j k := Finset.sum_comm
    _ = ∑ j : n, A i j * ∑ k : p, B j k :=
        Finset.sum_congr rfl fun j _ ↦ (Finset.mul_sum _ _ _).symm

/-- Additivity of $\mu(\cdot)$: for $A, B \in \mathbb{R}^{m \times n}$,
$\mu(A + B) = \mu(A) + \mu(B)$. -/
@[simp]
theorem matrixColSum_add [Fintype n] (A B : Matrix m n ℝ) :
    matrixColSum (A + B) = matrixColSum A + matrixColSum B := by
  ext i
  simp [Finset.sum_add_distrib]

@[simp]
lemma matrixColSum_neg [Fintype n] (A : Matrix m n ℝ) :
    matrixColSum (-A) = -matrixColSum A := by
  ext i
  simp [Finset.sum_neg_distrib]

@[simp]
lemma matrixColSum_sub [Fintype n] (A B : Matrix m n ℝ) :
    matrixColSum (A - B) = matrixColSum A - matrixColSum B := by
  ext i
  simp [Finset.sum_sub_distrib]

@[simp]
lemma matrixColSum_smul [Fintype n] (c : ℝ) (A : Matrix m n ℝ) :
    matrixColSum (c • A) = c • matrixColSum A := by
  ext i
  simp [Finset.mul_sum]

/-- Column-stacking vectorization $\mathrm{vec}(X) : n \times m \to \mathbb{R}$ sending
$(j, i)$ to the $i$-th entry of the $j$-th column $X_{:, j}$. -/
def matrixVec (X : Matrix m n ℝ) : n × m → ℝ :=
  fun p ↦ X p.2 p.1

/-- Definitional unfolding of `matrixVec`. -/
lemma matrixVec_def (X : Matrix m n ℝ) : matrixVec X = fun p ↦ X p.2 p.1 := by rfl

@[simp]
lemma matrixVec_apply (X : Matrix m n ℝ) (p : n × m) : matrixVec X p = X p.2 p.1 := by rfl

/-- Entrywise $\ell_1$ norm $\|\mathrm{vec}(X)\|_1$ of the column-stacked vectorization of $X$. -/
noncomputable def matrixVecL1Norm [Fintype m] [Fintype n] (X : Matrix m n ℝ) : ℝ :=
  vecL1Norm (matrixVec X)

/-- Definitional unfolding of `matrixVecL1Norm`. -/
lemma matrixVecL1Norm_def [Fintype m] [Fintype n] (X : Matrix m n ℝ) :
    matrixVecL1Norm X = vecL1Norm (matrixVec X) := by rfl

/-- Double-sum expansion $\|\mathrm{vec}(X)\|_1 = \sum_{i, j} |X_{i, j}|$. -/
theorem matrixVecL1Norm_eq_sum [Fintype m] [Fintype n] (X : Matrix m n ℝ) :
    matrixVecL1Norm X = ∑ i : m, ∑ j : n, |X i j| := by
  rw [matrixVecL1Norm_def, vecL1Norm_def, Fintype.sum_prod_type, Finset.sum_comm]
  rfl

lemma matrixVecL1Norm_nonneg [Fintype m] [Fintype n] (X : Matrix m n ℝ) :
    0 ≤ matrixVecL1Norm X :=
  vecL1Norm_nonneg (matrixVec X)

@[simp]
lemma matrixVecL1Norm_zero [Fintype m] [Fintype n] :
    matrixVecL1Norm (0 : Matrix m n ℝ) = 0 := by
  rw [matrixVecL1Norm_eq_sum]
  simp

lemma matrixVecL1Norm_add_le [Fintype m] [Fintype n] (A B : Matrix m n ℝ) :
    matrixVecL1Norm (A + B) ≤ matrixVecL1Norm A + matrixVecL1Norm B :=
  vecL1Norm_add_le (matrixVec A) (matrixVec B)

@[simp]
lemma matrixVecL1Norm_neg [Fintype m] [Fintype n] (A : Matrix m n ℝ) :
    matrixVecL1Norm (-A) = matrixVecL1Norm A :=
  vecL1Norm_neg (matrixVec A)

end MatrixOperators

/-! ### 2. Row support, row-sparsity, submatrices, row-masking, and row-compressibility -/

section RowSparsityAndSubmatrices

variable {m n p : Type*}

/-- Row support $\mathrm{rsupp}(X)$ consisting of all row indices containing a nonzero entry. -/
noncomputable def rowSupport [Fintype m] [Fintype n] (X : Matrix m n ℝ) : Finset m := by
  classical
  exact Finset.univ.filter fun i ↦ ∃ j : n, X i j ≠ 0

/-- Definitional unfolding of `rowSupport`. -/
lemma rowSupport_def [Fintype m] [Fintype n] (X : Matrix m n ℝ) :
    rowSupport X = (by classical exact Finset.univ.filter fun i ↦ ∃ j : n, X i j ≠ 0) := by rfl

@[simp]
lemma mem_rowSupport_iff [Fintype m] [Fintype n] {X : Matrix m n ℝ} {i : m} :
    i ∈ rowSupport X ↔ ∃ j : n, X i j ≠ 0 := by
  classical
  simp [rowSupport_def]

lemma apply_eq_zero_of_notMem_rowSupport [Fintype m] [Fintype n] {X : Matrix m n ℝ} {i : m}
    (hi : i ∉ rowSupport X) (j : n) : X i j = 0 := by
  by_contra hne
  exact hi (mem_rowSupport_iff.mpr ⟨j, hne⟩)

/-- A matrix $X \in \mathbb{R}^{m \times n}$ is $s$-row-sparse if $|\mathrm{rsupp}(X)| \le s$. -/
def IsRowSparse [Fintype m] [Fintype n] (s : ℕ) (X : Matrix m n ℝ) : Prop :=
  (rowSupport X).card ≤ s

/-- Definitional unfolding of `IsRowSparse`. -/
lemma isRowSparse_def [Fintype m] [Fintype n] (s : ℕ) (X : Matrix m n ℝ) :
    IsRowSparse s X = ((rowSupport X).card ≤ s) := by rfl

@[simp]
lemma isRowSparse_iff [Fintype m] [Fintype n] {s : ℕ} {X : Matrix m n ℝ} :
    IsRowSparse s X ↔ (rowSupport X).card ≤ s := by rfl

@[simp]
lemma rowSupport_zero [Fintype m] [Fintype n] : rowSupport (0 : Matrix m n ℝ) = ∅ := by
  ext i
  simp

lemma isRowSparse_zero [Fintype m] [Fintype n] (s : ℕ) : IsRowSparse s (0 : Matrix m n ℝ) := by
  rw [isRowSparse_iff, rowSupport_zero]
  exact Nat.zero_le s

/-- If $X$ is $s$-row-sparse, its column-sum vector $\mu(X)$ is $s$-sparse, with support contained
in $\mathrm{rsupp}(X)$. -/
theorem IsRowSparse.isSparseVec_matrixColSum [Fintype m] [Fintype n] {s : ℕ}
    {X : Matrix m n ℝ} (hX : IsRowSparse s X) :
    IsSparseVec s (matrixColSum X) :=
  ⟨rowSupport X, hX, fun _ hi ↦
    Finset.sum_eq_zero fun j _ ↦ apply_eq_zero_of_notMem_rowSupport hi j⟩

/-- Row submatrix $X_{\mathcal{S}, :} \in \mathbb{R}^{\mathcal{S} \times n}$ indexed by rows in
$\mathcal{S}$. -/
def rowSubmatrix (S : Finset m) (X : Matrix m n ℝ) : Matrix S n ℝ :=
  X.submatrix Subtype.val id

/-- Definitional unfolding of `rowSubmatrix`. -/
lemma rowSubmatrix_def (S : Finset m) (X : Matrix m n ℝ) :
    rowSubmatrix S X = X.submatrix Subtype.val id := by rfl

@[simp]
lemma rowSubmatrix_apply (S : Finset m) (X : Matrix m n ℝ) (i : S) (j : n) :
    rowSubmatrix S X i j = X i.1 j := by rfl

/-- Column submatrix $W_{:, \mathcal{S}} \in \mathbb{R}^{m \times \mathcal{S}}$ indexed by columns
in $\mathcal{S}$. -/
def colSubmatrix (S : Finset n) (W : Matrix m n ℝ) : Matrix m S ℝ :=
  W.submatrix id Subtype.val

/-- Definitional unfolding of `colSubmatrix`. -/
lemma colSubmatrix_def (S : Finset n) (W : Matrix m n ℝ) :
    colSubmatrix S W = W.submatrix id Subtype.val := by rfl

@[simp]
lemma colSubmatrix_apply (S : Finset n) (W : Matrix m n ℝ) (i : m) (j : S) :
    colSubmatrix S W i j = W i j.1 := by rfl

/-- Ambient row-masked matrix keeping rows in $\mathcal{S}$ and setting rows outside $\mathcal{S}$
to zero. -/
def rowMask [DecidableEq m] (S : Finset m) (X : Matrix m n ℝ) : Matrix m n ℝ :=
  Matrix.of fun i j ↦ if i ∈ S then X i j else 0

/-- Definitional unfolding of `rowMask`. -/
lemma rowMask_def [DecidableEq m] (S : Finset m) (X : Matrix m n ℝ) :
    rowMask S X = Matrix.of fun i j ↦ if i ∈ S then X i j else 0 := by rfl

@[simp]
lemma rowMask_apply [DecidableEq m] (S : Finset m) (X : Matrix m n ℝ) (i : m) (j : n) :
    rowMask S X i j = if i ∈ S then X i j else 0 := by rfl

@[simp]
lemma rowMask_empty [DecidableEq m] (X : Matrix m n ℝ) :
    rowMask (∅ : Finset m) X = 0 := by
  ext i j
  simp

@[simp]
lemma rowMask_zero [DecidableEq m] (S : Finset m) :
    rowMask S (0 : Matrix m n ℝ) = 0 := by
  ext i j
  simp

lemma rowMask_add [DecidableEq m] (S : Finset m) (A B : Matrix m n ℝ) :
    rowMask S (A + B) = rowMask S A + rowMask S B := by
  ext i j
  simp only [rowMask_apply, Matrix.add_apply]
  split_ifs <;> ring

lemma rowMask_sub [DecidableEq m] (S : Finset m) (A B : Matrix m n ℝ) :
    rowMask S (A - B) = rowMask S A - rowMask S B := by
  ext i j
  simp only [rowMask_apply, Matrix.sub_apply]
  split_ifs <;> ring

/-- Multiplying the column submatrix $W_{:, \mathcal{S}}$ by the row submatrix $H_{\mathcal{S}, :}$
equals multiplying $W$ by the row-masked matrix `rowMask S H`. -/
theorem colSubmatrix_mul_rowSubmatrix [Fintype n] [DecidableEq n] (S : Finset n)
    (W : Matrix m n ℝ) (H : Matrix n p ℝ) :
    colSubmatrix S W * rowSubmatrix S H = W * rowMask S H := by
  ext i j
  simp only [Matrix.mul_apply, colSubmatrix_apply, rowSubmatrix_apply, rowMask_apply, mul_ite,
    mul_zero]
  rw [Finset.sum_coe_sort S (fun k ↦ W i k * H k j), ← Finset.sum_filter]
  refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext k
  simp

/-- Column-sum $\mu(\cdot)$ commutes with row masking via coordinate restriction. -/
@[simp]
theorem matrixColSum_rowMask [Fintype n] [DecidableEq m] (S : Finset m) (X : Matrix m n ℝ) :
    matrixColSum (rowMask S X) = vecRestrict S (matrixColSum X) := by
  ext i
  rw [matrixColSum_apply, vecRestrict_apply]
  by_cases hi : i ∈ S <;> simp [hi]

lemma rowSupport_rowMask_subset [Fintype m] [Fintype n] [DecidableEq m] (S : Finset m)
    (X : Matrix m n ℝ) : rowSupport (rowMask S X) ⊆ S := by
  intro i hi
  rcases mem_rowSupport_iff.mp hi with ⟨j, hj⟩
  by_contra hiS
  simp [hiS] at hj

/-- Row-masking to a set $\mathcal{S}$ of cardinality at most $s$ produces an $s$-row-sparse
matrix. -/
theorem isRowSparse_rowMask [Fintype m] [Fintype n] [DecidableEq m] {s : ℕ} {S : Finset m}
    (hS : S.card ≤ s) (X : Matrix m n ℝ) : IsRowSparse s (rowMask S X) :=
  (Finset.card_le_card (rowSupport_rowMask_subset S X)).trans hS

/-- If $Z$ is $s$-row-sparse, then $Z - Z_{\mathcal{S}, :}$ is also $s$-row-sparse because its row
support is contained in $\mathrm{rsupp}(Z) \setminus \mathcal{S}$. -/
theorem IsRowSparse.sub_rowMask [Fintype m] [Fintype n] [DecidableEq m] {s : ℕ}
    {Z : Matrix m n ℝ} (hZ : IsRowSparse s Z) (S : Finset m) :
    IsRowSparse s (Z - rowMask S Z) := by
  have hsub : rowSupport (Z - rowMask S Z) ⊆ rowSupport Z := by
    intro i hi
    rcases mem_rowSupport_iff.mp hi with ⟨j, hj⟩
    refine mem_rowSupport_iff.mpr ⟨j, fun h0 ↦ hj ?_⟩
    simp [h0]
  exact (Finset.card_le_card hsub).trans hZ

/-- A matrix $X \in \mathbb{R}^{m \times n}$ is $p$-row-compressible with magnitude $R \ge 0$ if
its column-sum vector $\mu(X)$ satisfies $|\mu(X)|_{(i)} \le R / i^{1/p}$ for all $1 \le i \le |m|$,
i.e., `Matrix.IsPowerLawCompressible p R (matrixColSum X)`. -/
def IsRowCompressible [Fintype m] [Fintype n] (p R : ℝ) (X : Matrix m n ℝ) : Prop :=
  IsPowerLawCompressible p R (matrixColSum X)

/-- Definitional unfolding of `IsRowCompressible`. -/
lemma isRowCompressible_def [Fintype m] [Fintype n] (p R : ℝ) (X : Matrix m n ℝ) :
    IsRowCompressible p R X = IsPowerLawCompressible p R (matrixColSum X) := by rfl

@[simp]
lemma isRowCompressible_iff [Fintype m] [Fintype n] {p R : ℝ} {X : Matrix m n ℝ} :
    IsRowCompressible p R X ↔ IsPowerLawCompressible p R (matrixColSum X) := by rfl

end RowSparsityAndSubmatrices

/-! ### 3. Two-layer ReLU architecture and pruning objective gradient -/

section ArchitectureAndObjective

variable {d_in d_hid d_out B : Type*}

/-- Entrywise ReLU activation $\sigma(A)_{i, j} = \max(A_{i, j}, 0)$ on matrices. -/
def reluMatrix {m n : Type*} (A : Matrix m n ℝ) : Matrix m n ℝ :=
  A.map NeuralNetwork.relu

/-- Definitional unfolding of `reluMatrix`. -/
lemma reluMatrix_def {m n : Type*} (A : Matrix m n ℝ) :
    reluMatrix A = A.map NeuralNetwork.relu := by rfl

@[simp]
lemma reluMatrix_apply {m n : Type*} (A : Matrix m n ℝ) (i : m) (j : n) :
    reluMatrix A i j = NeuralNetwork.relu (A i j) := by rfl

@[simp]
lemma reluMatrix_zero {m n : Type*} : reluMatrix (0 : Matrix m n ℝ) = 0 := by
  ext i j
  simp [NeuralNetwork.relu_zero]

lemma reluMatrix_nonneg {m n : Type*} (A : Matrix m n ℝ) (i : m) (j : n) :
    0 ≤ reluMatrix A i j :=
  NeuralNetwork.relu_nonneg (A i j)

/-- Hidden representation matrix $H = \sigma(W^{(0)} X) \in \mathbb{R}^{d_{\mathrm{hid}} \times B}$
of a two-layer ReLU feed-forward network. -/
def twoLayerHidden [Fintype d_in] (W0 : Matrix d_hid d_in ℝ) (X : Matrix d_in B ℝ) :
    Matrix d_hid B ℝ :=
  reluMatrix (W0 * X)

/-- Definitional unfolding of `twoLayerHidden`. -/
lemma twoLayerHidden_def [Fintype d_in] (W0 : Matrix d_hid d_in ℝ) (X : Matrix d_in B ℝ) :
    twoLayerHidden W0 X = reluMatrix (W0 * X) := by rfl

@[simp]
lemma twoLayerHidden_apply [Fintype d_in] (W0 : Matrix d_hid d_in ℝ) (X : Matrix d_in B ℝ)
    (i : d_hid) (j : B) :
    twoLayerHidden W0 X i j = NeuralNetwork.relu ((W0 * X) i j) := by rfl

lemma twoLayerHidden_nonneg [Fintype d_in] (W0 : Matrix d_hid d_in ℝ) (X : Matrix d_in B ℝ)
    (i : d_hid) (j : B) : 0 ≤ twoLayerHidden W0 X i j :=
  reluMatrix_nonneg (W0 * X) i j

/-- Dense two-layer ReLU feed-forward network output
$f(X, \mathcal{W}) = W^{(1)} \sigma(W^{(0)} X) \in \mathbb{R}^{d_{\mathrm{out}} \times B}$. -/
def twoLayerNet [Fintype d_in] [Fintype d_hid] (W0 : Matrix d_hid d_in ℝ)
    (W1 : Matrix d_out d_hid ℝ) (X : Matrix d_in B ℝ) : Matrix d_out B ℝ :=
  W1 * twoLayerHidden W0 X

/-- Definitional unfolding of `twoLayerNet`. -/
lemma twoLayerNet_def [Fintype d_in] [Fintype d_hid] (W0 : Matrix d_hid d_in ℝ)
    (W1 : Matrix d_out d_hid ℝ) (X : Matrix d_in B ℝ) :
    twoLayerNet W0 W1 X = W1 * twoLayerHidden W0 X := by rfl

/-- Pruned layer output $U' = W^{(1)}_{:, \mathcal{S}} H_{\mathcal{S}, :}$ using active neurons
$\mathcal{S}$. -/
def prunedLayerOutput (W1 : Matrix d_out d_hid ℝ) (H : Matrix d_hid B ℝ) (S : Finset d_hid) :
    Matrix d_out B ℝ :=
  colSubmatrix S W1 * rowSubmatrix S H

/-- Definitional unfolding of `prunedLayerOutput`. -/
lemma prunedLayerOutput_def (W1 : Matrix d_out d_hid ℝ) (H : Matrix d_hid B ℝ)
    (S : Finset d_hid) :
    prunedLayerOutput W1 H S = colSubmatrix S W1 * rowSubmatrix S H := by rfl

theorem prunedLayerOutput_eq_mul_rowMask [Fintype d_hid] [DecidableEq d_hid]
    (W1 : Matrix d_out d_hid ℝ) (H : Matrix d_hid B ℝ) (S : Finset d_hid) :
    prunedLayerOutput W1 H S = W1 * rowMask S H :=
  colSubmatrix_mul_rowSubmatrix S W1 H

/-- Squared-Frobenius discrepancy objective
$\mathcal{L}(U, U') = \frac{1}{2} \|W^{(1)} H - U'\|_F^2$ parameterized by $H$ for fixed pruned
output $U'$. -/
noncomputable def pruningObjective [Fintype d_hid] [Fintype d_out] [Fintype B]
    (W1 : Matrix d_out d_hid ℝ) (H : Matrix d_hid B ℝ) (U' : Matrix d_out B ℝ) : ℝ :=
  (1 / 2 : ℝ) * ‖W1 * H - U'‖ ^ 2

/-- Definitional unfolding of `pruningObjective`. -/
lemma pruningObjective_def [Fintype d_hid] [Fintype d_out] [Fintype B]
    (W1 : Matrix d_out d_hid ℝ) (H : Matrix d_hid B ℝ) (U' : Matrix d_out B ℝ) :
    pruningObjective W1 H U' = (1 / 2 : ℝ) * ‖W1 * H - U'‖ ^ 2 := by rfl

/-- Sum-of-squares expansion of `pruningObjective`:
$\frac{1}{2}\|W^{(1)} H - U'\|_F^2 = \frac{1}{2}\sum_{i, j} ((W^{(1)} H)_{i, j} - U'_{i, j})^2$. -/
theorem pruningObjective_eq_half_sum_sq [Fintype d_hid] [Fintype d_out] [Fintype B]
    (W1 : Matrix d_out d_hid ℝ) (H : Matrix d_hid B ℝ) (U' : Matrix d_out B ℝ) :
    pruningObjective W1 H U' =
      (1 / 2 : ℝ) * ∑ i : d_out, ∑ j : B, ((W1 * H) i j - U' i j) ^ 2 := by
  rw [pruningObjective_def, Matrix.frobenius_norm_def]
  have hsum_nonneg : 0 ≤ ∑ i : d_out, ∑ j : B, ‖(W1 * H - U') i j‖ ^ (2 : ℝ) :=
    Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦
      Real.rpow_nonneg (norm_nonneg _) _
  rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hsum_nonneg]
  norm_num

private noncomputable def matrixEntryCLM [Fintype d_hid] [Fintype B] (k : d_hid) (z : B) :
    Matrix d_hid B ℝ →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun M ↦ M k z
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
    1 fun M ↦ by
      change |M k z| ≤ 1 * ‖M‖
      rw [one_mul, ← Real.norm_eq_abs]
      exact Matrix.norm_apply_le_frobenius_norm M k z

@[simp]
private lemma matrixEntryCLM_apply [Fintype d_hid] [Fintype B] (k : d_hid) (z : B)
    (M : Matrix d_hid B ℝ) : matrixEntryCLM k z M = M k z := rfl

/-- Continuous linear functional $\Delta H \mapsto \mathrm{tr}(G^\top \Delta H) =
\sum_{k, z} G_{k, z} \Delta H_{k, z}$ representing the Frobenius inner product with $G$. -/
noncomputable def frobeniusInnerCLM [Fintype d_hid] [Fintype B] (G : Matrix d_hid B ℝ) :
    Matrix d_hid B ℝ →L[ℝ] ℝ :=
  ∑ k : d_hid, ∑ z : B, G k z • matrixEntryCLM k z

@[simp]
lemma frobeniusInnerCLM_apply [Fintype d_hid] [Fintype B] (G ΔH : Matrix d_hid B ℝ) :
    frobeniusInnerCLM G ΔH = ∑ k : d_hid, ∑ z : B, G k z * ΔH k z := by
  simp [frobeniusInnerCLM]

private lemma hasFDerivAt_finset_sum {ι E : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] (s : Finset ι) (f : ι → E → ℝ) (f' : ι → E →L[ℝ] ℝ) (x : E)
    (hf : ∀ i ∈ s, HasFDerivAt (f i) (f' i) x) :
    HasFDerivAt (fun y ↦ ∑ i ∈ s, f i y) (∑ i ∈ s, f' i) x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      simpa using hasFDerivAt_const (0 : ℝ) x
  | insert a s ha ih =>
      have h_eq : (fun y ↦ ∑ i ∈ insert a s, f i y) =
          fun y ↦ f a y + ∑ i ∈ s, f i y := by
        ext y
        exact Finset.sum_insert ha
      rw [h_eq, Finset.sum_insert ha, hasFDerivAt_iff_isLittleOTVS]
      have h1 := hasFDerivAt_iff_isLittleOTVS.mp (hf a (Finset.mem_insert_self a s))
      have h2 := hasFDerivAt_iff_isLittleOTVS.mp
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
      exact (h1.add h2).congr_left fun p ↦ by
        simp only [Pi.add_apply, add_apply]
        ring

/-- Exact Fréchet derivative of the pruning objective $H \mapsto \frac{1}{2}\|W^{(1)} H - U'\|_F^2$
for fixed $U'$: its Frobenius-inner-product gradient at $H$ is
$\nabla_H \mathcal{L}(U, U') = (W^{(1)})^\top (W^{(1)} H - U')$. -/
theorem hasFDerivAt_pruningObjective [Fintype d_hid] [Fintype d_out] [Fintype B]
    (W1 : Matrix d_out d_hid ℝ) (H : Matrix d_hid B ℝ) (U' : Matrix d_out B ℝ) :
    HasFDerivAt (fun M : Matrix d_hid B ℝ ↦ pruningObjective W1 M U')
      (frobeniusInnerCLM (W1ᵀ * (W1 * H - U'))) H := by
  have hfn : (fun M : Matrix d_hid B ℝ ↦ pruningObjective W1 M U') =
      fun M ↦ ∑ i : d_out, ∑ j : B,
        (1 / 2 : ℝ) * ((∑ k : d_hid, W1 i k * M k j) - U' i j) ^ 2 := by
    ext M
    rw [pruningObjective_eq_half_sum_sq, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [Matrix.mul_apply]
  let L_ij : d_out → B → (Matrix d_hid B ℝ →L[ℝ] ℝ) := fun i j ↦
    ∑ k : d_hid, W1 i k • matrixEntryCLM k j
  have hL_apply : ∀ i j (M : Matrix d_hid B ℝ), L_ij i j M = ∑ k : d_hid, W1 i k * M k j := by
    intro i j M
    simp [L_ij, sum_apply, smul_apply, smul_eq_mul]
  have hterm : ∀ i j,
      HasFDerivAt
        (fun M : Matrix d_hid B ℝ ↦
          (1 / 2 : ℝ) * ((∑ k : d_hid, W1 i k * M k j) - U' i j) ^ 2)
        (((W1 * H - U') i j) • L_ij i j) H := by
    intro i j
    have hd1 : HasDerivAt (fun t : ℝ ↦ (1 / 2 : ℝ) * (t - U' i j) ^ 2)
        ((1 / 2 : ℝ) * (2 * (L_ij i j H - U' i j) ^ 1 * 1)) (L_ij i j H) :=
      (((hasDerivAt_id (L_ij i j H)).sub_const (U' i j)).pow 2).const_mul (1 / 2 : ℝ)
    have hd : HasDerivAt (fun t : ℝ ↦ (1 / 2 : ℝ) * (t - U' i j) ^ 2)
        ((W1 * H - U') i j) (L_ij i j H) := by
      convert hd1 using 1
      rw [hL_apply]
      simp only [Matrix.sub_apply, Matrix.mul_apply, pow_one, mul_one]
      ring
    have hcomp := hd.comp_hasFDerivAt H (L_ij i j).hasFDerivAt
    have hfn_eq : ((fun t : ℝ ↦ (1 / 2 : ℝ) * (t - U' i j) ^ 2) ∘ L_ij i j) =
        fun M : Matrix d_hid B ℝ ↦
          (1 / 2 : ℝ) * ((∑ k : d_hid, W1 i k * M k j) - U' i j) ^ 2 := by
      ext M
      simp [Function.comp_apply, hL_apply]
    rw [hfn_eq] at hcomp
    exact hcomp
  have htotal : HasFDerivAt
      (fun M : Matrix d_hid B ℝ ↦ ∑ i : d_out, ∑ j : B,
        (1 / 2 : ℝ) * ((∑ k : d_hid, W1 i k * M k j) - U' i j) ^ 2)
      (∑ i : d_out, ∑ j : B, ((W1 * H - U') i j) • L_ij i j) H :=
    hasFDerivAt_finset_sum Finset.univ _ _ H fun i _ ↦
      hasFDerivAt_finset_sum Finset.univ _ _ H fun j _ ↦ hterm i j
  rw [hfn]
  convert htotal using 1
  ext ΔH
  simp only [frobeniusInnerCLM_apply, sum_apply, smul_apply, L_ij, matrixEntryCLM_apply,
    smul_eq_mul, Matrix.mul_apply, Matrix.transpose_apply]
  have h1 : (∑ k : d_hid, ∑ z : B, (∑ i : d_out, W1 i k * (W1 * H - U') i z) * ΔH k z) =
      ∑ k : d_hid, ∑ z : B, ∑ i : d_out, (W1 * H - U') i z * (W1 i k * ΔH k z) :=
    Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun z _ ↦ by
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
  have h2 : (∑ k : d_hid, ∑ z : B, ∑ i : d_out, (W1 * H - U') i z * (W1 i k * ΔH k z)) =
      ∑ i : d_out, ∑ z : B, ∑ k : d_hid, (W1 * H - U') i z * (W1 i k * ΔH k z) := by
    rw [Finset.sum_comm]
    have h2' : (∑ z : B, ∑ k : d_hid, ∑ i : d_out, (W1 * H - U') i z * (W1 i k * ΔH k z)) =
        ∑ z : B, ∑ i : d_out, ∑ k : d_hid, (W1 * H - U') i z * (W1 i k * ΔH k z) :=
      Finset.sum_congr rfl fun z _ ↦ Finset.sum_comm
    rw [h2', Finset.sum_comm]
  rw [h1, h2]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun z _ ↦
    (Finset.mul_sum _ _ _).symm

/-- Automatic-differentiation importance computation: summing the
gradient $\nabla_H \mathcal{L}(U, U') = (W^{(1)})^\top (W^{(1)} H - U')$ across batch examples
recovers the importance vector $y = \mu((W^{(1)})^\top V)$. -/
theorem autodiff_importance_eq [Fintype d_hid] [Fintype d_out] [Fintype B]
    (W1 : Matrix d_out d_hid ℝ) (H : Matrix d_hid B ℝ) (S : Finset d_hid) :
    matrixColSum (W1ᵀ * (W1 * H - prunedLayerOutput W1 H S)) =
      W1ᵀ *ᵥ matrixColSum (W1 * H - prunedLayerOutput W1 H S) :=
  matrixColSum_mul W1ᵀ _

end ArchitectureAndObjective

/-! ### 4. Algorithm i-SpaSP and RIP assumption -/

section AlgorithmAndRIP

variable {d_in d_hid d_out B : Type*}

/-- One iteration of i-SpaSP on weight matrix $W^{(1)}$ and hidden representation $H$, updating the
active neuron set $\mathcal{S}$ to $\mathcal{S}'$ of cardinality at most $s$:
1. $V = W^{(1)} H - W^{(1)}_{:, \mathcal{S}} H_{\mathcal{S}, :}$, $Y = (W^{(1)})^\top V$,
   $y = \mu(Y)$, $\Omega = \mathrm{supp}(y_{2s})$;
2. $\Omega^\star = \Omega \cup \mathcal{S}$, $b = \mu(H)|_{\Omega^\star}$,
   $\mathcal{S}' = \mathrm{supp}(b_s)$. -/
noncomputable def iSpaSPStep [Fintype d_hid] [Fintype d_out] [Fintype B] [DecidableEq d_hid]
    (s : ℕ) (W1 : Matrix d_out d_hid ℝ) (H : Matrix d_hid B ℝ) (S : Finset d_hid) :
    Finset d_hid :=
  let V := W1 * H - prunedLayerOutput W1 H S
  let Y := W1ᵀ * V
  let y := matrixColSum Y
  let Ω := sparseSupport (bestSparseApprox (2 * s) y)
  let ΩStar := Ω ∪ S
  let b := vecRestrict ΩStar (matrixColSum H)
  sparseSupport (bestSparseApprox s b)

/-- Definitional unfolding of `iSpaSPStep`. -/
lemma iSpaSPStep_def [Fintype d_hid] [Fintype d_out] [Fintype B] [DecidableEq d_hid]
    (s : ℕ) (W1 : Matrix d_out d_hid ℝ) (H : Matrix d_hid B ℝ) (S : Finset d_hid) :
    iSpaSPStep s W1 H S =
      sparseSupport (bestSparseApprox s
        (vecRestrict (sparseSupport (bestSparseApprox (2 * s)
          (matrixColSum (W1ᵀ * (W1 * H - prunedLayerOutput W1 H S)))) ∪ S)
          (matrixColSum H))) := by rfl

/-- Every i-SpaSP iteration returns an active set of cardinality at most $s$. -/
theorem card_iSpaSPStep_le [Fintype d_hid] [Fintype d_out] [Fintype B] [DecidableEq d_hid]
    (s : ℕ) (W1 : Matrix d_out d_hid ℝ) (H : Matrix d_hid B ℝ) (S : Finset d_hid) :
    (iSpaSPStep s W1 H S).card ≤ s := by
  rw [iSpaSPStep_def]
  exact card_sparseSupport_bestSparseApprox_le s _

/-- Active neuron set $\mathcal{S}_t \subseteq d_{\mathrm{hid}}$ after $t$ iterations of i-SpaSP
starting from $\mathcal{S}_0 = \emptyset$. -/
noncomputable def iSpaSPActiveSet [Fintype d_hid] [Fintype d_out] [Fintype B] [DecidableEq d_hid]
    (t s : ℕ) (W1 : Matrix d_out d_hid ℝ) (H : Matrix d_hid B ℝ) : Finset d_hid :=
  (iSpaSPStep s W1 H)^[t] ∅

/-- Definitional unfolding of `iSpaSPActiveSet`. -/
lemma iSpaSPActiveSet_def [Fintype d_hid] [Fintype d_out] [Fintype B] [DecidableEq d_hid]
    (t s : ℕ) (W1 : Matrix d_out d_hid ℝ) (H : Matrix d_hid B ℝ) :
    iSpaSPActiveSet t s W1 H = (iSpaSPStep s W1 H)^[t] ∅ := by rfl

@[simp]
lemma iSpaSPActiveSet_zero [Fintype d_hid] [Fintype d_out] [Fintype B] [DecidableEq d_hid]
    (s : ℕ) (W1 : Matrix d_out d_hid ℝ) (H : Matrix d_hid B ℝ) :
    iSpaSPActiveSet 0 s W1 H = ∅ := by rfl

@[simp]
lemma iSpaSPActiveSet_succ [Fintype d_hid] [Fintype d_out] [Fintype B] [DecidableEq d_hid]
    (t s : ℕ) (W1 : Matrix d_out d_hid ℝ) (H : Matrix d_hid B ℝ) :
    iSpaSPActiveSet (t + 1) s W1 H =
      iSpaSPStep s W1 H (iSpaSPActiveSet t s W1 H) :=
  Function.iterate_succ_apply' (iSpaSPStep s W1 H) t ∅

/-- For every iteration $t \in \mathbb{N}$, $|\mathcal{S}_t| \le s$. -/
theorem card_iSpaSPActiveSet_le [Fintype d_hid] [Fintype d_out] [Fintype B] [DecidableEq d_hid]
    (t s : ℕ) (W1 : Matrix d_out d_hid ℝ) (H : Matrix d_hid B ℝ) :
    (iSpaSPActiveSet t s W1 H).card ≤ s := by
  cases t with
  | zero => simp
  | succ t =>
      rw [iSpaSPActiveSet_succ]
      exact card_iSpaSPStep_le s W1 H _

/-- Layer output residual $V_t = W^{(1)} H - W^{(1)}_{:, \mathcal{S}_t} H_{\mathcal{S}_t, :}$ after
$t$ iterations of i-SpaSP. -/
noncomputable def iSpaSPResidual [Fintype d_hid] [Fintype d_out] [Fintype B] [DecidableEq d_hid]
    (t s : ℕ) (W1 : Matrix d_out d_hid ℝ) (H : Matrix d_hid B ℝ) : Matrix d_out B ℝ :=
  W1 * H - prunedLayerOutput W1 H (iSpaSPActiveSet t s W1 H)

/-- Definitional unfolding of `iSpaSPResidual`. -/
lemma iSpaSPResidual_def [Fintype d_hid] [Fintype d_out] [Fintype B] [DecidableEq d_hid]
    (t s : ℕ) (W1 : Matrix d_out d_hid ℝ) (H : Matrix d_hid B ℝ) :
    iSpaSPResidual t s W1 H =
      W1 * H - prunedLayerOutput W1 H (iSpaSPActiveSet t s W1 H) := by rfl

theorem iSpaSPResidual_eq_mul_sub_rowMask [Fintype d_hid] [Fintype d_out] [Fintype B]
    [DecidableEq d_hid] (t s : ℕ) (W1 : Matrix d_out d_hid ℝ) (H : Matrix d_hid B ℝ) :
    iSpaSPResidual t s W1 H = W1 * (H - rowMask (iSpaSPActiveSet t s W1 H) H) := by
  rw [iSpaSPResidual_def, prunedLayerOutput_eq_mul_rowMask, Matrix.mul_sub]

/-- Pruned two-layer sub-network weight matrices
$(W^{(0)}_{\mathcal{S}_T, :}, W^{(1)}_{:, \mathcal{S}_T})$ returned by $T$ iterations of i-SpaSP on
$(W^{(0)}, W^{(1)}, X)$. -/
noncomputable def iSpaSPPrunedWeights [Fintype d_in] [Fintype d_hid] [Fintype d_out] [Fintype B]
    [DecidableEq d_hid] (T s : ℕ) (W0 : Matrix d_hid d_in ℝ) (W1 : Matrix d_out d_hid ℝ)
    (X : Matrix d_in B ℝ) :
    Σ S : Finset d_hid, Matrix S d_in ℝ × Matrix d_out S ℝ :=
  let S := iSpaSPActiveSet T s W1 (twoLayerHidden W0 X)
  ⟨S, (rowSubmatrix S W0, colSubmatrix S W1)⟩

/-- Definitional unfolding of `iSpaSPPrunedWeights`. -/
lemma iSpaSPPrunedWeights_def [Fintype d_in] [Fintype d_hid] [Fintype d_out] [Fintype B]
    [DecidableEq d_hid] (T s : ℕ) (W0 : Matrix d_hid d_in ℝ) (W1 : Matrix d_out d_hid ℝ)
    (X : Matrix d_in B ℝ) :
    iSpaSPPrunedWeights T s W0 W1 X =
      ⟨iSpaSPActiveSet T s W1 (twoLayerHidden W0 X),
        (rowSubmatrix (iSpaSPActiveSet T s W1 (twoLayerHidden W0 X)) W0,
         colSubmatrix (iSpaSPActiveSet T s W1 (twoLayerHidden W0 X)) W1)⟩ := by rfl

/-- Restricted Isometry Property assumption: $W^{(1)}$ satisfies the
Restricted Isometry Property of order $r = 4s$ with restricted isometry constant
$\delta_{4s} \le 0.1$. -/
def SatisfiesRIPAssumption [Fintype d_hid] [Fintype d_out] (s : ℕ)
    (W1 : Matrix d_out d_hid ℝ) : Prop :=
  ∃ δ : ℝ, δ ≤ (1 / 10 : ℝ) ∧ W1.IsRestrictedIsometry (4 * s) δ

/-- Definitional unfolding of `SatisfiesRIPAssumption`. -/
lemma satisfiesRIPAssumption_def [Fintype d_hid] [Fintype d_out] (s : ℕ)
    (W1 : Matrix d_out d_hid ℝ) :
    SatisfiesRIPAssumption s W1 =
      (∃ δ : ℝ, δ ≤ (1 / 10 : ℝ) ∧ W1.IsRestrictedIsometry (4 * s) δ) := by rfl

@[simp]
lemma satisfiesRIPAssumption_iff [Fintype d_hid] [Fintype d_out] {s : ℕ}
    {W1 : Matrix d_out d_hid ℝ} :
    SatisfiesRIPAssumption s W1 ↔
      ∃ δ : ℝ, δ ≤ (1 / 10 : ℝ) ∧ W1.IsRestrictedIsometry (4 * s) δ := by rfl

/-- Any matrix with orthonormal columns satisfies `SatisfiesRIPAssumption s` with $\delta = 0$. -/
theorem satisfiesRIPAssumption_of_isOrthonormalCols [Fintype d_hid] [Fintype d_out]
    [DecidableEq d_hid] {W1 : Matrix d_out d_hid ℝ} (hW : W1.IsOrthonormalCols) (s : ℕ) :
    SatisfiesRIPAssumption s W1 :=
  ⟨0, by norm_num, hW.isRestrictedIsometry (4 * s) le_rfl⟩

end AlgorithmAndRIP

end Papers.arxiv_2112_04905
