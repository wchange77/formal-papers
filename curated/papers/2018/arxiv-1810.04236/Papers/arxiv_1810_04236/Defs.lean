module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wei Kang, Liang Xu, "Sparsity-Based Kalman
   Filters for Data Assimilation", arXiv:1810.04236v1, https://arxiv.org/abs/1810.04236. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.LinearAlgebra.Sparsity.Subspaces
public import PaperLib.Probability.Filtering.KalmanRecursion

/-!
# Sparsity Patterns, Component Operators, and Matrix Calculus for Sparse Kalman Filters

Foundational definitions and algebraic/combinatorial lemmas in Lean under standard Lean axioms for
Wei Kang and Liang Xu, *Sparsity-Based Kalman Filters for Data Assimilation* (`arXiv:1810.04236v1`,
https://arxiv.org/abs/1810.04236, released under CC0 1.0 Public Domain Dedication,
https://creativecommons.org/publicdomain/zero/1.0/), in `namespace Papers.arxiv_1810_04236`:

1. **Nonlinear discrete-time state-space trajectories and linear specialization**:
   sample/deterministic nonlinear state-transition recursion `nonlinearStateTraj` and observation
   sequence `nonlinearObsSeq`, together with exact specialization bridges to
   `ProbabilityTheory.stateTrajectory` and `ProbabilityTheory.measurementSeq`.
2. **Symmetric sparsity patterns, linearity of `Matrix.sparsityProj`, columnwise sparsity bound
   $N_{\mathrm{sp}}$, and symmetric storage reduction**:
   `IsSymmPattern`, commutation of `Matrix.sparsityProj` with transposition and matrix linear
   operations, maximum column sparsity `maxColSparsity` and `maxColNnz`, global nonzero bounds,
   constant-column formulas, and the upper-triangular storage identity
   `2 * (symmUpperStorage S).ncard = S.ncard + (S ∩ Matrix.diagSparsity ι).ncard`.
3. **Sparse vector projections, component-based model evaluation, and vector merging**:
   coordinatewise masking `vecProj`, two-index and output-indexed component model evaluations
   `compEvalTwo` and `compEval` with local-stencil exactness, and sparse-dense vector merging
   `vecMerge` ($z = \underline{x} \triangleright_{\mathcal{I}} y$) with absorption and difference
   identities.
4. **Sparsity-masked matrix multiplication and columnwise vector-matrix operations**:
   `sparseMatMul` ($\underline{A B}$) with an explicit symmetric tridiagonal counterexample on
   `Fin 3` showing $A B \neq \underline{A B}$ for sparse symmetric matrices, together with
   columnwise broadcasting/evaluation `vecAddCols`, `vecSubCols`, `mapCols`, `compMapCols`, and
   component-subtraction exactness `sparsityProj_vecSubCols_compMapCols`.

## Main declarations

- **Nonlinear state-space recursion**: `nonlinearStateTraj`, `nonlinearStateTraj_def`,
  `nonlinearStateTraj_zero`, `nonlinearStateTraj_succ`, `nonlinearObsSeq`, `nonlinearObsSeq_def`,
  `nonlinearObsSeq_apply`, `nonlinearStateTraj_linear`, `nonlinearObsSeq_linear`,
  `nonlinearStateTraj_linear_unit`, `nonlinearObsSeq_linear_unit`.
- **Symmetric sparsity patterns, `Matrix.sparsityProj` linearity, column bound $N_{\mathrm{sp}}$,
  and symmetric storage reduction**: `IsSymmPattern`, `isSymmPattern_def`, `isSymmPattern_iff`,
  `IsSymmPattern.mem_iff`, `isSymmPattern_univ`, `isSymmPattern_empty`,
  `isSymmPattern_diagSparsity`, `isSymmPattern_blockDiagSparsity`, `sparsityProj_transpose`,
  `isSymm_sparsityProj`, `sparsityProj_zero`, `sparsityProj_add`, `sparsityProj_neg`,
  `sparsityProj_sub`, `sparsityProj_smul`, `sparsityProj_sum`, `sparsityProj_univ`,
  `maxColSparsity`, `maxColSparsity_def`, `maxColNnz`, `maxColNnz_def`,
  `colSparsity_ncard_le_maxColSparsity`, `maxColSparsity_mono`,
  `maxColNnz_le_maxColSparsity_of_mem_sparsitySubmodule`, `ncard_eq_sum_colSparsity_ncard`,
  `ncard_le_card_mul_maxColSparsity`, `nnz_le_card_mul_maxColNnz`, `maxColSparsity_eq_of_const`,
  `ncard_eq_card_mul_of_const`, `symmUpperStorage`, `symmUpperStorage_def`,
  `mem_symmUpperStorage_iff`, `two_mul_ncard_symmUpperStorage`,
  `two_mul_ncard_symmUpperStorage_of_diagSparsity_subset`.
- **Sparse vector projection, component-based evaluation, and vector merging**: `vecProj`,
  `vecProj_def`, `vecProj_apply`, `vecProj_of_mem`, `vecProj_of_notMem`, `vecProj_univ`,
  `vecProj_empty`, `vecProj_zero`, `vecProj_idem`, `vecProj_add`, `vecProj_neg`, `vecProj_sub`,
  `vecProj_smul`, `compEvalTwo`, `compEvalTwo_def`, `compEvalTwo_apply`, `compEval`,
  `compEval_def`, `compEval_apply`, `compEvalTwo_univ_left`, `compEval_univ`,
  `compEvalTwo_eq_compEval_of_local`, `vecMerge`, `vecMerge_def`, `vecMerge_apply`,
  `vecMerge_of_mem`, `vecMerge_of_notMem`, `vecMerge_univ`, `vecMerge_empty`, `vecMerge_self`,
  `vecMerge_idem_left`, `vecMerge_vecProj_left`, `vecMerge_zero_right`, `vecMerge_compEval`,
  `vecMerge_compEvalTwo`, `vecMerge_sub_right`.
- **Sparsity-masked matrix multiplication and columnwise vector-matrix operations**:
  `sparseMatMul`, `sparseMatMul_def`, `sparseMatMul_apply`, `sparseMatMul_univ`,
  `sparseMatMul_mem_sparsitySubmodule`, `exists_symm_mem_sparsitySubmodule_mul_ne_sparseMatMul`,
  `vecAddCols`, `vecAddCols_def`, `vecAddCols_apply`, `col_vecAddCols`, `vecSubCols`,
  `vecSubCols_def`, `vecSubCols_apply`, `col_vecSubCols`, `mapCols`, `mapCols_def`,
  `mapCols_apply`, `col_mapCols`, `compMapCols`, `compMapCols_def`, `compMapCols_apply`,
  `compMapCols_univ`, `compMapCols_mem_sparsitySubmodule`, `compMapCols_col_eq_compEval`,
  `sparsityProj_vecSubCols_compMapCols`.

## Source correspondence

- `arXiv:1810.04236v1` (`root_SparsityKF_tex_v2.tex`):
  - Section 2, Eq. (1) (lines 106–115): `nonlinearStateTraj`, `nonlinearObsSeq`,
    `nonlinearStateTraj_linear`, `nonlinearObsSeq_linear`, `nonlinearStateTraj_linear_unit`,
    `nonlinearObsSeq_linear_unit`.
  - Section 2, sparse vectors, $N_{\mathrm{sp}}$, component-based evaluation Eqs. (2)–(3),
    and merging $\underline{x} \triangleright y$ in Eq. (4) (lines 116–132): `maxColSparsity`,
    `maxColNnz`, `colSparsity_ncard_le_maxColSparsity`, `ncard_le_card_mul_maxColSparsity`,
    `nnz_le_card_mul_maxColNnz`, `maxColSparsity_eq_of_const`, `ncard_eq_card_mul_of_const`,
    `vecProj`, `compEvalTwo`, `compEval`, `compEvalTwo_eq_compEval_of_local`, `vecMerge`,
    `vecMerge_vecProj_left`, `vecMerge_compEval`, `vecMerge_compEvalTwo`, `vecMerge_sub_right`.
  - Section 2, sparsity-masked matrix product $\underline{\underline{A} * \underline{B}}$ vs
    $\underline{A} * \underline{B}$ (lines 133–134): `sparseMatMul`,
    `sparseMatMul_mem_sparsitySubmodule`,
    `exists_symm_mem_sparsitySubmodule_mul_ne_sparseMatMul`.
  - Section 2.2, symmetric covariance storage reduction (lines 275 and 286): `IsSymmPattern`,
    `sparsityProj_transpose`, `isSymm_sparsityProj`, `symmUpperStorage`,
    `two_mul_ncard_symmUpperStorage`, `two_mul_ncard_symmUpperStorage_of_diagSparsity_subset`.
  - Section 3.1–3.2, columnwise vector-matrix broadcasting and component-evaluated finite
    differences in Eqs. (25) and (28) (lines 382–386 and 409–410):
    `vecAddCols`, `vecSubCols`, `mapCols`, `compMapCols`, `compMapCols_col_eq_compEval`,
    `sparsityProj_vecSubCols_compMapCols`.
-/

@[expose] public section

namespace Papers.arxiv_1810_04236

open Matrix

/-! ### 1. Nonlinear discrete-time state-space recursion and linear specialization -/

section NonlinearStateSpace

/-- Discrete-time nonlinear state trajectory evolving from initial state `x0` via
$x(k + 1) = \mathcal{M}(x(k)) + \eta_k$. -/
def nonlinearStateTraj {ι : Type*} (M : (ι → ℝ) → (ι → ℝ)) (x0 : ι → ℝ)
    (η : ℕ → (ι → ℝ)) : ℕ → (ι → ℝ)
  | 0 => x0
  | k + 1 => M (nonlinearStateTraj M x0 η k) + η k

/-- Definitional recursor form of `nonlinearStateTraj`. -/
theorem nonlinearStateTraj_def {ι : Type*} (M : (ι → ℝ) → (ι → ℝ)) (x0 : ι → ℝ)
    (η : ℕ → (ι → ℝ)) :
    nonlinearStateTraj M x0 η = Nat.rec x0 fun k xk ↦ M xk + η k := by
  funext k
  induction k with
  | zero => rfl
  | succ k ih => simp [nonlinearStateTraj, ih]

@[simp, grind =] theorem nonlinearStateTraj_zero {ι : Type*} (M : (ι → ℝ) → (ι → ℝ))
    (x0 : ι → ℝ) (η : ℕ → (ι → ℝ)) :
    nonlinearStateTraj M x0 η 0 = x0 := rfl

@[simp, grind =] theorem nonlinearStateTraj_succ {ι : Type*} (M : (ι → ℝ) → (ι → ℝ))
    (x0 : ι → ℝ) (η : ℕ → (ι → ℝ)) (k : ℕ) :
    nonlinearStateTraj M x0 η (k + 1) = M (nonlinearStateTraj M x0 η k) + η k := rfl

/-- Nonlinear observation sequence $y(k) = \mathcal{H}(x(k)) + \delta_k$ along
`nonlinearStateTraj M x0 η`. -/
def nonlinearObsSeq {ι μ : Type*} (M : (ι → ℝ) → (ι → ℝ)) (H : (ι → ℝ) → (μ → ℝ))
    (x0 : ι → ℝ) (η : ℕ → (ι → ℝ)) (δ : ℕ → (μ → ℝ)) (k : ℕ) : μ → ℝ :=
  H (nonlinearStateTraj M x0 η k) + δ k

theorem nonlinearObsSeq_def {ι μ : Type*} (M : (ι → ℝ) → (ι → ℝ))
    (H : (ι → ℝ) → (μ → ℝ)) (x0 : ι → ℝ) (η : ℕ → (ι → ℝ)) (δ : ℕ → (μ → ℝ)) :
    nonlinearObsSeq M H x0 η δ = fun k ↦ H (nonlinearStateTraj M x0 η k) + δ k := rfl

@[simp, grind =] theorem nonlinearObsSeq_apply {ι μ : Type*} (M : (ι → ℝ) → (ι → ℝ))
    (H : (ι → ℝ) → (μ → ℝ)) (x0 : ι → ℝ) (η : ℕ → (ι → ℝ)) (δ : ℕ → (μ → ℝ)) (k : ℕ) :
    nonlinearObsSeq M H x0 η δ k = H (nonlinearStateTraj M x0 η k) + δ k := rfl

/-- Linear specialization of `nonlinearStateTraj`: when $\mathcal{M}(x) = F x + B u$ and
$\eta_k = G_k w_k(\omega)$, `nonlinearStateTraj` agrees at every epoch with
`ProbabilityTheory.stateTrajectory`. -/
theorem nonlinearStateTraj_linear {ι κ ν Ω : Type*} [Fintype ι] [Fintype κ] [Fintype ν]
    (F : Matrix ι ι ℝ) (B : Matrix ι κ ℝ) (u : κ → ℝ) (G : ℕ → Matrix ι ν ℝ)
    (x₀ : Ω → ι → ℝ) (w : ℕ → Ω → ν → ℝ) (k : ℕ) (ω : Ω) :
    nonlinearStateTraj (fun x ↦ F *ᵥ x + B *ᵥ u) (x₀ ω) (fun j ↦ G j *ᵥ w j ω) k =
      ProbabilityTheory.stateTrajectory (fun _ ↦ F) (fun _ ↦ B) (fun _ ↦ u) G x₀ w k ω := by
  induction k with
  | zero => simp
  | succ k ih => simp [ih]

/-- Linear specialization of `nonlinearObsSeq`: when $\mathcal{M}(x) = F x + B u$ and
$\mathcal{H}(x) = C x$, the observation at step `k + 1` matches
`ProbabilityTheory.measurementSeq` at index `k`. -/
theorem nonlinearObsSeq_linear {ι κ ν μ Ω : Type*} [Fintype ι] [Fintype κ] [Fintype ν]
    (F : Matrix ι ι ℝ) (B : Matrix ι κ ℝ) (u : κ → ℝ) (G : ℕ → Matrix ι ν ℝ)
    (C : Matrix μ ι ℝ) (x₀ : Ω → ι → ℝ) (w : ℕ → Ω → ν → ℝ) (δ : ℕ → Ω → μ → ℝ)
    (k : ℕ) (ω : Ω) :
    nonlinearObsSeq (fun x ↦ F *ᵥ x + B *ᵥ u) (fun x ↦ C *ᵥ x) (x₀ ω)
        (fun j ↦ G j *ᵥ w j ω) (fun j ↦ δ j ω) (k + 1) =
      ProbabilityTheory.measurementSeq (fun _ ↦ F) (fun _ ↦ B) (fun _ ↦ u) G
        (fun _ ↦ C) x₀ w (fun j ω' ↦ δ (j + 1) ω') k ω := by
  simp [nonlinearStateTraj_linear]

/-- Deterministic/sample-free linear specialization of `nonlinearStateTraj` with identity process
noise matrix $G_k = I$. -/
theorem nonlinearStateTraj_linear_unit {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    (F : Matrix ι ι ℝ) (B : Matrix ι κ ℝ) (u : κ → ℝ) (x0 : ι → ℝ) (η : ℕ → (ι → ℝ)) (k : ℕ) :
    nonlinearStateTraj (fun x ↦ F *ᵥ x + B *ᵥ u) x0 η k =
      ProbabilityTheory.stateTrajectory (fun _ ↦ F) (fun _ ↦ B) (fun _ ↦ u)
        (fun _ ↦ (1 : Matrix ι ι ℝ)) (fun _ : PUnit ↦ x0) (fun j _ ↦ η j) k PUnit.unit := by
  simpa [Matrix.one_mulVec] using
    nonlinearStateTraj_linear F B u (fun _ ↦ (1 : Matrix ι ι ℝ))
      (fun _ : PUnit ↦ x0) (fun j _ ↦ η j) k PUnit.unit

/-- Deterministic/sample-free linear specialization of `nonlinearObsSeq` with identity process
noise matrix $G_k = I$. -/
theorem nonlinearObsSeq_linear_unit {ι κ μ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    (F : Matrix ι ι ℝ) (B : Matrix ι κ ℝ) (u : κ → ℝ) (C : Matrix μ ι ℝ)
    (x0 : ι → ℝ) (η : ℕ → (ι → ℝ)) (δ : ℕ → (μ → ℝ)) (k : ℕ) :
    nonlinearObsSeq (fun x ↦ F *ᵥ x + B *ᵥ u) (fun x ↦ C *ᵥ x) x0 η δ (k + 1) =
      ProbabilityTheory.measurementSeq (fun _ ↦ F) (fun _ ↦ B) (fun _ ↦ u)
        (fun _ ↦ (1 : Matrix ι ι ℝ)) (fun _ ↦ C) (fun _ : PUnit ↦ x0)
        (fun j _ ↦ η j) (fun j _ ↦ δ (j + 1)) k PUnit.unit := by
  simpa [Matrix.one_mulVec] using
    nonlinearObsSeq_linear F B u (fun _ ↦ (1 : Matrix ι ι ℝ)) C
      (fun _ : PUnit ↦ x0) (fun j _ ↦ η j) (fun j _ ↦ δ j) k PUnit.unit

end NonlinearStateSpace

/-! ### 2. Symmetric sparsity patterns, `Matrix.sparsityProj` linearity, $N_{\mathrm{sp}}$, and
symmetric storage reduction -/

section SparsityAndSymmetry

/-- A square sparsity pattern `S ⊆ ι × ι` is symmetric if `(i, j) ∈ S` implies `(j, i) ∈ S`. -/
def IsSymmPattern {ι : Type*} (S : Set (ι × ι)) : Prop :=
  ∀ ⦃i j : ι⦄, (i, j) ∈ S → (j, i) ∈ S

theorem isSymmPattern_def {ι : Type*} (S : Set (ι × ι)) :
    IsSymmPattern S ↔ ∀ ⦃i j : ι⦄, (i, j) ∈ S → (j, i) ∈ S := Iff.rfl

@[simp, grind =] theorem isSymmPattern_iff {ι : Type*} {S : Set (ι × ι)} :
    IsSymmPattern S ↔ ∀ ⦃i j : ι⦄, (i, j) ∈ S → (j, i) ∈ S := Iff.rfl

/-- Under `IsSymmPattern S`, membership `(i, j) ∈ S` is symmetric in `i` and `j`. -/
theorem IsSymmPattern.mem_iff {ι : Type*} {S : Set (ι × ι)} (hS : IsSymmPattern S) {i j : ι} :
    (i, j) ∈ S ↔ (j, i) ∈ S :=
  ⟨fun h ↦ hS h, fun h ↦ hS h⟩

/-- The full pattern `Set.univ` on `ι × ι` is symmetric. -/
theorem isSymmPattern_univ (ι : Type*) : IsSymmPattern (Set.univ : Set (ι × ι)) :=
  fun _ _ _ ↦ Set.mem_univ _

/-- The empty pattern `∅` on `ι × ι` is symmetric. -/
theorem isSymmPattern_empty (ι : Type*) : IsSymmPattern (∅ : Set (ι × ι)) :=
  fun _ _ h ↦ h

/-- The diagonal sparsity pattern `Matrix.diagSparsity ι` is symmetric. -/
theorem isSymmPattern_diagSparsity (ι : Type*) : IsSymmPattern (Matrix.diagSparsity ι) :=
  fun _ _ h ↦ Matrix.mem_diagSparsity_iff.mpr (Matrix.mem_diagSparsity_iff.mp h).symm

/-- Every block-diagonal sparsity pattern `Matrix.blockDiagSparsity b` is symmetric. -/
theorem isSymmPattern_blockDiagSparsity {ι β : Type*} (b : ι → β) :
    IsSymmPattern (Matrix.blockDiagSparsity b) :=
  fun _ _ h ↦ Matrix.mem_blockDiagSparsity_iff.mpr (Matrix.mem_blockDiagSparsity_iff.mp h).symm

/-- For a symmetric sparsity pattern `S`, `Matrix.sparsityProj S` commutes with transposition. -/
theorem sparsityProj_transpose {ι R : Type*} [Zero R] {S : Set (ι × ι)}
    [DecidablePred (· ∈ S)] (hS : IsSymmPattern S) (A : Matrix ι ι R) :
    (Matrix.sparsityProj S A)ᵀ = Matrix.sparsityProj S Aᵀ := by
  ext i j
  by_cases hij : (i, j) ∈ S
  · have hji : (j, i) ∈ S := hS hij
    simp [hij, hji]
  · have hji : (j, i) ∉ S := fun h ↦ hij (hS h)
    simp [hij, hji]

/-- Projecting a symmetric matrix onto a symmetric sparsity pattern preserves symmetry. -/
theorem isSymm_sparsityProj {ι R : Type*} [Zero R] {S : Set (ι × ι)}
    [DecidablePred (· ∈ S)] {A : Matrix ι ι R} (hS : IsSymmPattern S) (hA : A.IsSymm) :
    (Matrix.sparsityProj S A).IsSymm :=
  (sparsityProj_transpose hS A).trans (congrArg (Matrix.sparsityProj S) hA.eq)

/-- `Matrix.sparsityProj S` maps the zero matrix to zero. -/
theorem sparsityProj_zero {m n R : Type*} [Zero R] (S : Set (m × n))
    [DecidablePred (· ∈ S)] :
    Matrix.sparsityProj S (0 : Matrix m n R) = 0 :=
  Matrix.sparsityProj_zero S

/-- Additivity of `Matrix.sparsityProj S`. -/
theorem sparsityProj_add {m n R : Type*} [AddZeroClass R] (S : Set (m × n))
    [DecidablePred (· ∈ S)] (A B : Matrix m n R) :
    Matrix.sparsityProj S (A + B) = Matrix.sparsityProj S A + Matrix.sparsityProj S B := by
  ext i j
  by_cases hij : (i, j) ∈ S <;> simp [hij]

/-- Commutation of `Matrix.sparsityProj S` with matrix negation. -/
theorem sparsityProj_neg {m n R : Type*} [NegZeroClass R] (S : Set (m × n))
    [DecidablePred (· ∈ S)] (A : Matrix m n R) :
    Matrix.sparsityProj S (-A) = -Matrix.sparsityProj S A := by
  ext i j
  by_cases hij : (i, j) ∈ S <;> simp [hij]

/-- Linearity of `Matrix.sparsityProj S` under matrix subtraction. -/
theorem sparsityProj_sub {m n R : Type*} [SubNegZeroMonoid R] (S : Set (m × n))
    [DecidablePred (· ∈ S)] (A B : Matrix m n R) :
    Matrix.sparsityProj S (A - B) = Matrix.sparsityProj S A - Matrix.sparsityProj S B := by
  ext i j
  by_cases hij : (i, j) ∈ S <;> simp [hij]

/-- Homogeneity of `Matrix.sparsityProj S` under scalar multiplication. -/
theorem sparsityProj_smul {m n R M : Type*} [Zero M] [SMulZeroClass R M] (S : Set (m × n))
    [DecidablePred (· ∈ S)] (c : R) (A : Matrix m n M) :
    Matrix.sparsityProj S (c • A) = c • Matrix.sparsityProj S A := by
  ext i j
  by_cases hij : (i, j) ∈ S <;> simp [hij]

/-- Commutation of `Matrix.sparsityProj S` with finite sums of matrices. -/
theorem sparsityProj_sum {m n κ R : Type*} [AddCommMonoid R] (S : Set (m × n))
    [DecidablePred (· ∈ S)] (s : Finset κ) (f : κ → Matrix m n R) :
    Matrix.sparsityProj S (∑ k ∈ s, f k) = ∑ k ∈ s, Matrix.sparsityProj S (f k) := by
  ext i j
  by_cases hij : (i, j) ∈ S <;> simp [Matrix.sum_apply, hij]

/-- Projecting onto `Set.univ` leaves every matrix unchanged. -/
@[simp, grind =] theorem sparsityProj_univ {m n R : Type*} [Zero R]
    [DecidablePred (· ∈ (Set.univ : Set (m × n)))] (A : Matrix m n R) :
    Matrix.sparsityProj Set.univ A = A := by
  ext i j; simp

/-- Maximum column sparsity $N_{\mathrm{sp}}(S) = \max_{j} |\{i \mid (i, j) \in S\}|$ of a
sparsity pattern `S ⊆ m × n` over a finite column index type `n`. -/
noncomputable def maxColSparsity {m n : Type*} [Fintype n] (S : Set (m × n)) : ℕ :=
  Finset.univ.sup fun j ↦ (Matrix.colSparsity S j).ncard

theorem maxColSparsity_def {m n : Type*} [Fintype n] (S : Set (m × n)) :
    maxColSparsity S = Finset.univ.sup fun j ↦ (Matrix.colSparsity S j).ncard := rfl

/-- Maximum number of nonzero entries in any column of `A : Matrix m n R`. -/
noncomputable def maxColNnz {m n R : Type*} [Zero R] [Fintype n] (A : Matrix m n R) : ℕ :=
  maxColSparsity A.supportPattern

theorem maxColNnz_def {m n R : Type*} [Zero R] [Fintype n] (A : Matrix m n R) :
    maxColNnz A = maxColSparsity A.supportPattern := rfl

/-- Every column sparsity count `(Matrix.colSparsity S j).ncard` is bounded by
`maxColSparsity S`. -/
theorem colSparsity_ncard_le_maxColSparsity {m n : Type*} [Fintype n]
    (S : Set (m × n)) (j : n) :
    (Matrix.colSparsity S j).ncard ≤ maxColSparsity S :=
  Finset.le_sup (f := fun j ↦ (Matrix.colSparsity S j).ncard) (Finset.mem_univ j)

/-- Monotonicity of `maxColSparsity` with respect to pattern inclusion when `m` is finite. -/
theorem maxColSparsity_mono {m n : Type*} [Finite m] [Fintype n]
    {S T : Set (m × n)} (hST : S ⊆ T) :
    maxColSparsity S ≤ maxColSparsity T := by
  rw [maxColSparsity_def]
  refine Finset.sup_le fun j _ ↦ ?_
  have hcol : Matrix.colSparsity S j ⊆ Matrix.colSparsity T j :=
    fun _ hi ↦ Matrix.mem_colSparsity_iff.mpr (hST (Matrix.mem_colSparsity_iff.mp hi))
  exact (Set.ncard_le_ncard hcol (Set.toFinite _)).trans
    (colSparsity_ncard_le_maxColSparsity T j)

/-- Any matrix `A ∈ Matrix.sparsitySubmodule R S` has maximum column nonzero count bounded by
`maxColSparsity S`. -/
theorem maxColNnz_le_maxColSparsity_of_mem_sparsitySubmodule {m n R : Type*} [Semiring R]
    [Finite m] [Fintype n] {S : Set (m × n)} {A : Matrix m n R}
    (hA : A ∈ Matrix.sparsitySubmodule R S) :
    maxColNnz A ≤ maxColSparsity S :=
  maxColSparsity_mono (Matrix.mem_sparsitySubmodule_iff_supportPattern_subset.mp hA)

/-- Columnwise decomposition of the total pattern cardinality:
`S.ncard = ∑ j, (Matrix.colSparsity S j).ncard`. -/
theorem ncard_eq_sum_colSparsity_ncard {m n : Type*} [Finite m] [Fintype n]
    (S : Set (m × n)) :
    S.ncard = ∑ j : n, (Matrix.colSparsity S j).ncard := by
  have _ : Fintype m := Fintype.ofFinite m
  classical
  let g : n → Finset (m × n) := fun j ↦
    (Matrix.colSparsity S j).toFinset.map ⟨fun i ↦ (i, j), fun _ _ h ↦ (Prod.mk.inj h).1⟩
  have hdisj : ((Finset.univ : Finset n) : Set n).PairwiseDisjoint g := by
    intro j₁ _ j₂ _ hne
    refine Finset.disjoint_left.mpr fun p hp₁ hp₂ ↦ ?_
    rcases Finset.mem_map.mp hp₁ with ⟨i₁, _, rfl⟩
    rcases Finset.mem_map.mp hp₂ with ⟨i₂, _, heq⟩
    exact hne (Prod.mk.inj heq).2.symm
  have hbij : S.toFinset = Finset.univ.biUnion g := by
    ext ⟨i, j⟩
    simp only [Set.mem_toFinset, Finset.mem_biUnion, Finset.mem_univ, true_and, g,
      Finset.mem_map, Matrix.mem_colSparsity_iff]
    exact ⟨fun h ↦ ⟨j, i, h, rfl⟩, fun ⟨a, a_1, ha, heq⟩ ↦ by
      rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
      exact ha⟩
  rw [Set.ncard_eq_toFinset_card', hbij, Finset.card_biUnion hdisj]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Finset.card_map, ← Set.ncard_eq_toFinset_card']

/-- Total pattern cardinality bound `S.ncard ≤ Fintype.card n * maxColSparsity S`. -/
theorem ncard_le_card_mul_maxColSparsity {m n : Type*} [Finite m] [Fintype n]
    (S : Set (m × n)) :
    S.ncard ≤ Fintype.card n * maxColSparsity S := by
  rw [ncard_eq_sum_colSparsity_ncard]
  simpa [Finset.card_univ] using
    Finset.sum_le_card_nsmul Finset.univ (fun j ↦ (Matrix.colSparsity S j).ncard)
      (maxColSparsity S) (fun j _ ↦ colSparsity_ncard_le_maxColSparsity S j)

/-- Total matrix nonzero bound `A.nnz ≤ Fintype.card n * maxColNnz A`. -/
theorem nnz_le_card_mul_maxColNnz {m n R : Type*} [Zero R] [Finite m] [Fintype n]
    (A : Matrix m n R) :
    A.nnz ≤ Fintype.card n * maxColNnz A := by
  rw [Matrix.nnz_def, maxColNnz_def]
  exact ncard_le_card_mul_maxColSparsity A.supportPattern

/-- When every column of `S` has constant cardinality `k` on a nonempty column index type `n`,
`maxColSparsity S = k`. -/
theorem maxColSparsity_eq_of_const {m n : Type*} [Fintype n] [Nonempty n]
    {S : Set (m × n)} {k : ℕ} (hconst : ∀ j : n, (Matrix.colSparsity S j).ncard = k) :
    maxColSparsity S = k := by
  rw [maxColSparsity_def]
  rw [Finset.sup_congr rfl fun j _ ↦ hconst j, Finset.sup_const Finset.univ_nonempty]

/-- When every column of `S` has constant cardinality `k`, the total pattern cardinality equals
`Fintype.card n * k`. -/
theorem ncard_eq_card_mul_of_const {m n : Type*} [Finite m] [Fintype n]
    {S : Set (m × n)} {k : ℕ} (hconst : ∀ j : n, (Matrix.colSparsity S j).ncard = k) :
    S.ncard = Fintype.card n * k := by
  rw [ncard_eq_sum_colSparsity_ncard]
  simp [hconst]

/-- Upper-triangular storage subset `{p ∈ S | p.1 ≤ p.2}` of a square sparsity pattern `S` on a
linearly ordered index type `ι`. -/
def symmUpperStorage {ι : Type*} [LinearOrder ι] (S : Set (ι × ι)) : Set (ι × ι) :=
  {p ∈ S | p.1 ≤ p.2}

theorem symmUpperStorage_def {ι : Type*} [LinearOrder ι] (S : Set (ι × ι)) :
    symmUpperStorage S = {p ∈ S | p.1 ≤ p.2} := rfl

@[simp, grind =] theorem mem_symmUpperStorage_iff {ι : Type*} [LinearOrder ι]
    {S : Set (ι × ι)} {p : ι × ι} :
    p ∈ symmUpperStorage S ↔ p ∈ S ∧ p.1 ≤ p.2 := Iff.rfl

/-- Symmetric storage reduction identity: for any symmetric sparsity pattern `S` on a finite
linearly ordered index type `ι`, storing only the upper-triangular entries `symmUpperStorage S`
satisfies `2 * (symmUpperStorage S).ncard = S.ncard + (S ∩ Matrix.diagSparsity ι).ncard`. -/
theorem two_mul_ncard_symmUpperStorage {ι : Type*} [LinearOrder ι] [Finite ι]
    {S : Set (ι × ι)} (hS : IsSymmPattern S) :
    2 * (symmUpperStorage S).ncard = S.ncard + (S ∩ Matrix.diagSparsity ι).ncard := by
  let U : Set (ι × ι) := symmUpperStorage S
  let L : Set (ι × ι) := Prod.swap '' U
  have hmemL : ∀ i j : ι, (i, j) ∈ L ↔ (i, j) ∈ S ∧ j ≤ i := by
    intro i j
    constructor
    · rintro ⟨⟨a, b⟩, hab, heq⟩
      rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
      exact ⟨hS hab.1, hab.2⟩
    · rintro ⟨hij, hji⟩
      exact ⟨(j, i), ⟨hS hij, hji⟩, rfl⟩
  have hunion : U ∪ L = S := by
    ext ⟨i, j⟩
    simp only [Set.mem_union, U, mem_symmUpperStorage_iff, hmemL]
    refine ⟨fun h ↦ h.elim And.left And.left, fun hij ↦ ?_⟩
    rcases le_total i j with hij_le | hji_le
    · exact Or.inl ⟨hij, hij_le⟩
    · exact Or.inr ⟨hij, hji_le⟩
  have hinter : U ∩ L = S ∩ Matrix.diagSparsity ι := by
    ext ⟨i, j⟩
    simp only [Set.mem_inter_iff, U, mem_symmUpperStorage_iff, hmemL, Matrix.mem_diagSparsity_iff]
    exact ⟨fun ⟨⟨hs, h1⟩, ⟨_, h2⟩⟩ ↦ ⟨hs, le_antisymm h1 h2⟩,
      fun ⟨hs, heq⟩ ↦ ⟨⟨hs, heq.le⟩, ⟨hs, heq.ge⟩⟩⟩
  have hcardL : L.ncard = U.ncard := Set.ncard_image_of_injective U Prod.swap_injective
  have hie := Set.ncard_union_add_ncard_inter U L (Set.toFinite U) (Set.toFinite L)
  rw [hunion, hinter, hcardL, ← two_mul] at hie
  exact hie.symm

/-- Symmetric storage reduction when `S` contains the full diagonal `Matrix.diagSparsity ι`:
`2 * (symmUpperStorage S).ncard = S.ncard + Fintype.card ι`. -/
theorem two_mul_ncard_symmUpperStorage_of_diagSparsity_subset {ι : Type*}
    [LinearOrder ι] [Fintype ι] {S : Set (ι × ι)} (hS : IsSymmPattern S)
    (hdiag : Matrix.diagSparsity ι ⊆ S) :
    2 * (symmUpperStorage S).ncard = S.ncard + Fintype.card ι := by
  have hrange : Matrix.diagSparsity ι = Set.range (fun i : ι ↦ (i, i)) := by
    ext ⟨i, j⟩; simp [eq_comm]
  have hcard : (Matrix.diagSparsity ι).ncard = Fintype.card ι := by
    rw [hrange, Set.ncard_range_of_injective (fun _ _ h ↦ (Prod.mk.inj h).1),
      Nat.card_eq_fintype_card]
  rw [two_mul_ncard_symmUpperStorage hS, Set.inter_eq_self_of_subset_right hdiag, hcard]

end SparsityAndSymmetry

/-! ### 3. Sparse vector masking, component-based model evaluation, and vector merging -/

section SparseVectorsAndMerging

/-- Coordinatewise projection $\underline{x}$ of a vector `x : ι → R` onto an index set `I ⊆ ι`,
keeping coordinates in `I` and setting coordinates outside `I` to `0`. -/
def vecProj {ι R : Type*} [Zero R] (I : Set ι) [DecidablePred (· ∈ I)] (x : ι → R) : ι → R :=
  fun i ↦ if i ∈ I then x i else 0

theorem vecProj_def {ι R : Type*} [Zero R] (I : Set ι) [DecidablePred (· ∈ I)] (x : ι → R) :
    vecProj I x = fun i ↦ if i ∈ I then x i else 0 := rfl

@[simp, grind =] theorem vecProj_apply {ι R : Type*} [Zero R] (I : Set ι)
    [DecidablePred (· ∈ I)] (x : ι → R) (i : ι) :
    vecProj I x i = if i ∈ I then x i else 0 := rfl

/-- On `i ∈ I`, `vecProj I x i` equals `x i`. -/
theorem vecProj_of_mem {ι R : Type*} [Zero R] {I : Set ι} [DecidablePred (· ∈ I)]
    (x : ι → R) {i : ι} (hi : i ∈ I) :
    vecProj I x i = x i := ite_eq_left hi

/-- Outside `I`, `vecProj I x i` vanishes. -/
theorem vecProj_of_notMem {ι R : Type*} [Zero R] {I : Set ι} [DecidablePred (· ∈ I)]
    (x : ι → R) {i : ι} (hi : i ∉ I) :
    vecProj I x i = 0 := ite_eq_right hi

@[simp, grind =] theorem vecProj_univ {ι R : Type*} [Zero R]
    [DecidablePred (· ∈ (Set.univ : Set ι))] (x : ι → R) :
    vecProj Set.univ x = x := by
  ext i; simp

@[simp, grind =] theorem vecProj_empty {ι R : Type*} [Zero R]
    [DecidablePred (· ∈ (∅ : Set ι))] (x : ι → R) :
    vecProj ∅ x = 0 := by
  ext i; simp

@[simp, grind =] theorem vecProj_zero {ι R : Type*} [Zero R] (I : Set ι)
    [DecidablePred (· ∈ I)] :
    vecProj I (0 : ι → R) = 0 := by
  ext i; simp

@[simp, grind =] theorem vecProj_idem {ι R : Type*} [Zero R] (I : Set ι)
    [DecidablePred (· ∈ I)] (x : ι → R) :
    vecProj I (vecProj I x) = vecProj I x := by
  ext i; by_cases hi : i ∈ I <;> simp [hi]

/-- Additivity of `vecProj I`. -/
theorem vecProj_add {ι R : Type*} [AddZeroClass R] (I : Set ι) [DecidablePred (· ∈ I)]
    (x y : ι → R) :
    vecProj I (x + y) = vecProj I x + vecProj I y := by
  ext i; by_cases hi : i ∈ I <;> simp [hi]

/-- Commutation of `vecProj I` with vector negation. -/
theorem vecProj_neg {ι R : Type*} [NegZeroClass R] (I : Set ι) [DecidablePred (· ∈ I)]
    (x : ι → R) :
    vecProj I (-x) = -vecProj I x := by
  ext i; by_cases hi : i ∈ I <;> simp [hi]

/-- Linearity of `vecProj I` under vector subtraction. -/
theorem vecProj_sub {ι R : Type*} [SubNegZeroMonoid R] (I : Set ι) [DecidablePred (· ∈ I)]
    (x y : ι → R) :
    vecProj I (x - y) = vecProj I x - vecProj I y := by
  ext i; by_cases hi : i ∈ I <;> simp [hi]

/-- Homogeneity of `vecProj I` under scalar multiplication. -/
theorem vecProj_smul {ι R M : Type*} [Zero M] [SMulZeroClass R M] (I : Set ι)
    [DecidablePred (· ∈ I)] (c : R) (x : ι → M) :
    vecProj I (c • x) = c • vecProj I x := by
  ext i; by_cases hi : i ∈ I <;> simp [hi]

/-- Two-index component-based model evaluation $\mathcal{M}(\underline{x}; \mathcal{I}_1;
\mathcal{I}_2) = \mathrm{vecProj}_{\mathcal{I}_2}(\mathcal{M}(\mathrm{vecProj}_{\mathcal{I}_1} x))$,
masking the input onto `I₁` and evaluating only output components in `I₂`. -/
def compEvalTwo {ι : Type*} (M : (ι → ℝ) → (ι → ℝ)) (I₁ I₂ : Set ι)
    [DecidablePred (· ∈ I₁)] [DecidablePred (· ∈ I₂)] (x : ι → ℝ) : ι → ℝ :=
  vecProj I₂ (M (vecProj I₁ x))

theorem compEvalTwo_def {ι : Type*} (M : (ι → ℝ) → (ι → ℝ)) (I₁ I₂ : Set ι)
    [DecidablePred (· ∈ I₁)] [DecidablePred (· ∈ I₂)] (x : ι → ℝ) :
    compEvalTwo M I₁ I₂ x = vecProj I₂ (M (vecProj I₁ x)) := rfl

@[simp, grind =] theorem compEvalTwo_apply {ι : Type*} (M : (ι → ℝ) → (ι → ℝ))
    (I₁ I₂ : Set ι) [DecidablePred (· ∈ I₁)] [DecidablePred (· ∈ I₂)] (x : ι → ℝ) (i : ι) :
    compEvalTwo M I₁ I₂ x i = if i ∈ I₂ then M (vecProj I₁ x) i else 0 := rfl

/-- Single-index component-based model evaluation $\mathcal{M}(x; \mathcal{I}) =
\mathrm{vecProj}_{\mathcal{I}}(\mathcal{M}(x))$, evaluating only output components in `I` and
setting all other entries to zero. -/
def compEval {ι : Type*} (M : (ι → ℝ) → (ι → ℝ)) (I : Set ι)
    [DecidablePred (· ∈ I)] (x : ι → ℝ) : ι → ℝ :=
  vecProj I (M x)

theorem compEval_def {ι : Type*} (M : (ι → ℝ) → (ι → ℝ)) (I : Set ι)
    [DecidablePred (· ∈ I)] (x : ι → ℝ) :
    compEval M I x = vecProj I (M x) := rfl

@[simp, grind =] theorem compEval_apply {ι : Type*} (M : (ι → ℝ) → (ι → ℝ)) (I : Set ι)
    [DecidablePred (· ∈ I)] (x : ι → ℝ) (i : ι) :
    compEval M I x i = if i ∈ I then M x i else 0 := rfl

/-- When the input index set is `Set.univ`, `compEvalTwo M Set.univ I₂ x` reduces to
`compEval M I₂ x`. -/
@[simp, grind =] theorem compEvalTwo_univ_left {ι : Type*} (M : (ι → ℝ) → (ι → ℝ))
    (I₂ : Set ι) [DecidablePred (· ∈ (Set.univ : Set ι))] [DecidablePred (· ∈ I₂)]
    (x : ι → ℝ) :
    compEvalTwo M Set.univ I₂ x = compEval M I₂ x := by
  rw [compEvalTwo_def, vecProj_univ, compEval_def]

/-- When the output index set is `Set.univ`, `compEval M Set.univ x` equals the full evaluation
`M x`. -/
@[simp, grind =] theorem compEval_univ {ι : Type*} (M : (ι → ℝ) → (ι → ℝ))
    [DecidablePred (· ∈ (Set.univ : Set ι))] (x : ι → ℝ) :
    compEval M Set.univ x = M x := by
  rw [compEval_def, vecProj_univ]

/-- Local-stencil exactness of component-based evaluation: if the coordinates of `M u` in `I₂`
depend only on the input coordinates in `I₁`, then masking the input onto `I₁` does not alter
the output on `I₂`, so `compEvalTwo M I₁ I₂ x = compEval M I₂ x`. -/
theorem compEvalTwo_eq_compEval_of_local {ι : Type*} (M : (ι → ℝ) → (ι → ℝ))
    (I₁ I₂ : Set ι) [DecidablePred (· ∈ I₁)] [DecidablePred (· ∈ I₂)]
    (hloc : ∀ u v : ι → ℝ, (∀ j ∈ I₁, u j = v j) → ∀ i ∈ I₂, M u i = M v i)
    (x : ι → ℝ) :
    compEvalTwo M I₁ I₂ x = compEval M I₂ x := by
  ext i
  by_cases hi : i ∈ I₂
  · simp [hi, hloc (vecProj I₁ x) x (fun j hj ↦ vecProj_of_mem x hj) i hi]
  · simp [hi]

/-- Sparse-dense vector merging $z = \underline{x} \triangleright_{\mathcal{I}} y$, taking the
`i`-th component of `x` when `i ∈ I` and the `i`-th component of `y` when `i ∉ I`. -/
def vecMerge {ι R : Type*} (I : Set ι) [DecidablePred (· ∈ I)] (x y : ι → R) : ι → R :=
  fun i ↦ if i ∈ I then x i else y i

theorem vecMerge_def {ι R : Type*} (I : Set ι) [DecidablePred (· ∈ I)] (x y : ι → R) :
    vecMerge I x y = fun i ↦ if i ∈ I then x i else y i := rfl

@[simp, grind =] theorem vecMerge_apply {ι R : Type*} (I : Set ι) [DecidablePred (· ∈ I)]
    (x y : ι → R) (i : ι) :
    vecMerge I x y i = if i ∈ I then x i else y i := rfl

/-- On `i ∈ I`, `vecMerge I x y i` selects `x i`. -/
theorem vecMerge_of_mem {ι R : Type*} {I : Set ι} [DecidablePred (· ∈ I)]
    (x y : ι → R) {i : ι} (hi : i ∈ I) :
    vecMerge I x y i = x i := ite_eq_left hi

/-- Outside `I`, `vecMerge I x y i` selects `y i`. -/
theorem vecMerge_of_notMem {ι R : Type*} {I : Set ι} [DecidablePred (· ∈ I)]
    (x y : ι → R) {i : ι} (hi : i ∉ I) :
    vecMerge I x y i = y i := ite_eq_right hi

@[simp, grind =] theorem vecMerge_univ {ι R : Type*}
    [DecidablePred (· ∈ (Set.univ : Set ι))] (x y : ι → R) :
    vecMerge Set.univ x y = x := by
  ext i; simp

@[simp, grind =] theorem vecMerge_empty {ι R : Type*}
    [DecidablePred (· ∈ (∅ : Set ι))] (x y : ι → R) :
    vecMerge ∅ x y = y := by
  ext i; simp

@[simp, grind =] theorem vecMerge_self {ι R : Type*} (I : Set ι) [DecidablePred (· ∈ I)]
    (y : ι → R) :
    vecMerge I y y = y := by
  ext i; simp

/-- Left absorption of `vecMerge I`: `vecMerge I (vecMerge I x y) z = vecMerge I x z`. -/
@[simp, grind =] theorem vecMerge_idem_left {ι R : Type*} (I : Set ι)
    [DecidablePred (· ∈ I)] (x y z : ι → R) :
    vecMerge I (vecMerge I x y) z = vecMerge I x z := by
  ext i; by_cases hi : i ∈ I <;> simp [hi]

/-- Merging `vecProj I x` on `I` with `y` outside `I` recovers `vecMerge I x y`. -/
@[simp, grind =] theorem vecMerge_vecProj_left {ι R : Type*} [Zero R] (I : Set ι)
    [DecidablePred (· ∈ I)] (x y : ι → R) :
    vecMerge I (vecProj I x) y = vecMerge I x y := by
  ext i; by_cases hi : i ∈ I <;> simp [hi]

/-- Merging `x` on `I` with `0` outside `I` equals `vecProj I x`. -/
@[simp, grind =] theorem vecMerge_zero_right {ι R : Type*} [Zero R] (I : Set ι)
    [DecidablePred (· ∈ I)] (x : ι → R) :
    vecMerge I x 0 = vecProj I x := rfl

/-- Merging a component-evaluated vector `compEval M I x` with a background vector `y` agrees with
merging the full model output `M x` with `y` along `I`. -/
@[simp, grind =] theorem vecMerge_compEval {ι : Type*} (M : (ι → ℝ) → (ι → ℝ))
    (I : Set ι) [DecidablePred (· ∈ I)] (x y : ι → ℝ) :
    vecMerge I (compEval M I x) y = vecMerge I (M x) y := by
  rw [compEval_def, vecMerge_vecProj_left]

/-- Merging a two-index component-evaluated vector `compEvalTwo M I₁ I₂ x` along `I₂` with `y`
agrees with merging `M (vecProj I₁ x)` with `y` along `I₂`. -/
@[simp, grind =] theorem vecMerge_compEvalTwo {ι : Type*} (M : (ι → ℝ) → (ι → ℝ))
    (I₁ I₂ : Set ι) [DecidablePred (· ∈ I₁)] [DecidablePred (· ∈ I₂)] (x y : ι → ℝ) :
    vecMerge I₂ (compEvalTwo M I₁ I₂ x) y = vecMerge I₂ (M (vecProj I₁ x)) y := by
  rw [compEvalTwo_def, vecMerge_vecProj_left]

/-- Subtracting the dense baseline `y` from `vecMerge I x y` yields the sparse difference
`vecProj I (x - y)` supported on `I`. -/
theorem vecMerge_sub_right {ι R : Type*} [AddGroup R] (I : Set ι) [DecidablePred (· ∈ I)]
    (x y : ι → R) :
    vecMerge I x y - y = vecProj I (x - y) := by
  ext i; by_cases hi : i ∈ I <;> simp [hi]

end SparseVectorsAndMerging

/-! ### 4. Sparsity-masked matrix multiplication and columnwise vector-matrix operations -/

section SparseMatrixOperations

/-- Sparsity-masked matrix product $\underline{A B}$, evaluating the matrix product `A * B` only
on `(i, j) ∈ S` and setting all entries outside `S` to zero. -/
def sparseMatMul {m l n R : Type*} [Fintype l] [Mul R] [AddCommMonoid R]
    (S : Set (m × n)) [DecidablePred (· ∈ S)] (A : Matrix m l R) (B : Matrix l n R) :
    Matrix m n R :=
  Matrix.sparsityProj S (A * B)

theorem sparseMatMul_def {m l n R : Type*} [Fintype l] [Mul R] [AddCommMonoid R]
    (S : Set (m × n)) [DecidablePred (· ∈ S)] (A : Matrix m l R) (B : Matrix l n R) :
    sparseMatMul S A B = Matrix.sparsityProj S (A * B) := rfl

@[simp, grind =] theorem sparseMatMul_apply {m l n R : Type*} [Fintype l] [Mul R]
    [AddCommMonoid R] (S : Set (m × n)) [DecidablePred (· ∈ S)]
    (A : Matrix m l R) (B : Matrix l n R) (i : m) (j : n) :
    sparseMatMul S A B i j = if (i, j) ∈ S then (A * B) i j else 0 := rfl

@[simp, grind =] theorem sparseMatMul_univ {m l n R : Type*} [Fintype l] [Mul R]
    [AddCommMonoid R] [DecidablePred (· ∈ (Set.univ : Set (m × n)))]
    (A : Matrix m l R) (B : Matrix l n R) :
    sparseMatMul Set.univ A B = A * B := by
  rw [sparseMatMul_def, sparsityProj_univ]

/-- The sparsity-masked product `sparseMatMul S A B` always lies in
`Matrix.sparsitySubmodule R S`. -/
theorem sparseMatMul_mem_sparsitySubmodule {m l n R : Type*} [Fintype l] [Semiring R]
    (S : Set (m × n)) [DecidablePred (· ∈ S)] (A : Matrix m l R) (B : Matrix l n R) :
    sparseMatMul S A B ∈ Matrix.sparsitySubmodule R S :=
  Matrix.sparsityProj_mem_sparsitySubmodule S (A * B)

/-- Explicit symmetric tridiagonal counterexample on `Fin 3` demonstrating fill-in under
conventional matrix multiplication: there exist a symmetric sparsity pattern `S` containing the
diagonal and symmetric matrices `A, B ∈ Matrix.sparsitySubmodule ℝ S` such that
`A * B ≠ sparseMatMul S A B`. -/
theorem exists_symm_mem_sparsitySubmodule_mul_ne_sparseMatMul :
    ∃ (S : Set (Fin 3 × Fin 3)) (_ : DecidablePred (· ∈ S))
      (A B : Matrix (Fin 3) (Fin 3) ℝ),
      A ∈ Matrix.sparsitySubmodule ℝ S ∧
      B ∈ Matrix.sparsitySubmodule ℝ S ∧
      A.IsSymm ∧
      B.IsSymm ∧
      IsSymmPattern S ∧
      Matrix.diagSparsity (Fin 3) ⊆ S ∧
      A * B ≠ sparseMatMul S A B := by
  let S : Set (Fin 3 × Fin 3) := {p | p ≠ (0, 2) ∧ p ≠ (2, 0)}
  have hS : IsSymmPattern S := by
    rintro i j ⟨h1, h2⟩
    refine ⟨?_, ?_⟩
    · intro h
      exact h2 (Prod.ext (Prod.mk.inj h).2 (Prod.mk.inj h).1)
    · intro h
      exact h1 (Prod.ext (Prod.mk.inj h).2 (Prod.mk.inj h).1)
  have hdiag : Matrix.diagSparsity (Fin 3) ⊆ S := by
    rintro ⟨i, j⟩ hij
    have heq : i = j := Matrix.mem_diagSparsity_iff.mp hij
    subst heq
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · exact absurd ((Prod.mk.inj h).1.symm.trans (Prod.mk.inj h).2) (by decide)
    · exact absurd ((Prod.mk.inj h).1.symm.trans (Prod.mk.inj h).2) (by decide)
  let ones : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun _ _ ↦ 1
  let A : Matrix (Fin 3) (Fin 3) ℝ := Matrix.sparsityProj S ones
  have hAmem : A ∈ Matrix.sparsitySubmodule ℝ S :=
    Matrix.sparsityProj_mem_sparsitySubmodule S ones
  have hAsymm : A.IsSymm := isSymm_sparsityProj hS (by ext; rfl)
  refine ⟨S, inferInstance, A, A, hAmem, hAmem, hAsymm, hAsymm, hS, hdiag, ?_⟩
  intro heq
  have h02 := congrFun (congrFun heq 0) 2
  have hnotS : ((0 : Fin 3), (2 : Fin 3)) ∉ S := fun h ↦ h.1 rfl
  have h01 : ((0 : Fin 3), (1 : Fin 3)) ∈ S := ⟨by decide, by decide⟩
  have h12 : ((1 : Fin 3), (2 : Fin 3)) ∈ S := ⟨by decide, by decide⟩
  rw [sparseMatMul_apply, ite_eq_right hnotS, Matrix.mul_apply, Fin.sum_univ_three] at h02
  simp only [A, ones, Matrix.sparsityProj_apply, Matrix.of_apply, ite_eq_left h01,
    ite_eq_left h12, ite_eq_right hnotS] at h02
  norm_num at h02

/-- Columnwise vector-matrix addition $x + A$, adding the vector `x : m → R` to every column of
`A : Matrix m n R`. -/
def vecAddCols {m n R : Type*} [Add R] (x : m → R) (A : Matrix m n R) : Matrix m n R :=
  Matrix.of fun i j ↦ x i + A i j

theorem vecAddCols_def {m n R : Type*} [Add R] (x : m → R) (A : Matrix m n R) :
    vecAddCols x A = Matrix.of fun i j ↦ x i + A i j := rfl

@[simp, grind =] theorem vecAddCols_apply {m n R : Type*} [Add R]
    (x : m → R) (A : Matrix m n R) (i : m) (j : n) :
    vecAddCols x A i j = x i + A i j := rfl

@[simp, grind =] theorem col_vecAddCols {m n R : Type*} [Add R]
    (x : m → R) (A : Matrix m n R) (j : n) :
    (vecAddCols x A).col j = x + A.col j := rfl

/-- Columnwise matrix-vector subtraction $A - x$, subtracting the vector `x : m → R` from every
column of `A : Matrix m n R`. -/
def vecSubCols {m n R : Type*} [Sub R] (A : Matrix m n R) (x : m → R) : Matrix m n R :=
  Matrix.of fun i j ↦ A i j - x i

theorem vecSubCols_def {m n R : Type*} [Sub R] (A : Matrix m n R) (x : m → R) :
    vecSubCols A x = Matrix.of fun i j ↦ A i j - x i := rfl

@[simp, grind =] theorem vecSubCols_apply {m n R : Type*} [Sub R]
    (A : Matrix m n R) (x : m → R) (i : m) (j : n) :
    vecSubCols A x i j = A i j - x i := rfl

@[simp, grind =] theorem col_vecSubCols {m n R : Type*} [Sub R]
    (A : Matrix m n R) (x : m → R) (j : n) :
    (vecSubCols A x).col j = A.col j - x := rfl

/-- Columnwise operator application $\mathcal{M}(A)$, applying `M : (m₁ → R₁) → (m₂ → R₂)`
independently to every column of `A : Matrix m₁ n R₁`. -/
def mapCols {m₁ m₂ n R₁ R₂ : Type*} (M : (m₁ → R₁) → (m₂ → R₂))
    (A : Matrix m₁ n R₁) : Matrix m₂ n R₂ :=
  Matrix.of fun i j ↦ M (fun r ↦ A r j) i

theorem mapCols_def {m₁ m₂ n R₁ R₂ : Type*} (M : (m₁ → R₁) → (m₂ → R₂))
    (A : Matrix m₁ n R₁) :
    mapCols M A = Matrix.of fun i j ↦ M (fun r ↦ A r j) i := rfl

@[simp, grind =] theorem mapCols_apply {m₁ m₂ n R₁ R₂ : Type*}
    (M : (m₁ → R₁) → (m₂ → R₂)) (A : Matrix m₁ n R₁) (i : m₂) (j : n) :
    mapCols M A i j = M (fun r ↦ A r j) i := rfl

@[simp, grind =] theorem col_mapCols {m₁ m₂ n R₁ R₂ : Type*}
    (M : (m₁ → R₁) → (m₂ → R₂)) (A : Matrix m₁ n R₁) (j : n) :
    (mapCols M A).col j = M (A.col j) := rfl

/-- Component-based columnwise operator application $\mathcal{M}(A, \mathcal{I})$, evaluating `M`
on each column `j` of `A` only at row indices `(i, j) ∈ S` and zeroing entries outside `S`. -/
def compMapCols {m n : Type*} (M : (m → ℝ) → (m → ℝ)) (S : Set (m × n))
    [DecidablePred (· ∈ S)] (A : Matrix m n ℝ) : Matrix m n ℝ :=
  Matrix.sparsityProj S (mapCols M A)

theorem compMapCols_def {m n : Type*} (M : (m → ℝ) → (m → ℝ)) (S : Set (m × n))
    [DecidablePred (· ∈ S)] (A : Matrix m n ℝ) :
    compMapCols M S A = Matrix.sparsityProj S (mapCols M A) := rfl

@[simp, grind =] theorem compMapCols_apply {m n : Type*} (M : (m → ℝ) → (m → ℝ))
    (S : Set (m × n)) [DecidablePred (· ∈ S)] (A : Matrix m n ℝ) (i : m) (j : n) :
    compMapCols M S A i j = if (i, j) ∈ S then M (fun r ↦ A r j) i else 0 := rfl

@[simp, grind =] theorem compMapCols_univ {m n : Type*} (M : (m → ℝ) → (m → ℝ))
    [DecidablePred (· ∈ (Set.univ : Set (m × n)))] (A : Matrix m n ℝ) :
    compMapCols M Set.univ A = mapCols M A := by
  rw [compMapCols_def, sparsityProj_univ]

/-- `compMapCols M S A` always belongs to `Matrix.sparsitySubmodule ℝ S`. -/
theorem compMapCols_mem_sparsitySubmodule {m n : Type*} (M : (m → ℝ) → (m → ℝ))
    (S : Set (m × n)) [DecidablePred (· ∈ S)] (A : Matrix m n ℝ) :
    compMapCols M S A ∈ Matrix.sparsitySubmodule ℝ S :=
  Matrix.sparsityProj_mem_sparsitySubmodule S (mapCols M A)

/-- Columnwise equivalence between `compMapCols` and `compEval`: the `j`-th column of
`compMapCols M S A` equals `compEval M (Matrix.colSparsity S j) (A.col j)`. -/
theorem compMapCols_col_eq_compEval {m n : Type*} (M : (m → ℝ) → (m → ℝ))
    (S : Set (m × n)) [DecidablePred (· ∈ S)] (A : Matrix m n ℝ) (j : n)
    [DecidablePred (· ∈ Matrix.colSparsity S j)] :
    (compMapCols M S A).col j = compEval M (Matrix.colSparsity S j) (A.col j) := by
  ext i
  have hcol : (fun r ↦ A r j) = A.col j := rfl
  by_cases hij : (i, j) ∈ S
  · have hi : i ∈ Matrix.colSparsity S j := Matrix.mem_colSparsity_iff.mpr hij
    simp [hij, hi, hcol]
  · have hi : i ∉ Matrix.colSparsity S j := fun h ↦ hij (Matrix.mem_colSparsity_iff.mp h)
    simp [hij, hi]

/-- Component-subtraction exactness: subtracting a background vector `xb` from the
component-evaluated matrix `compMapCols M S A` and projecting onto `S` produces the exact same
matrix as subtracting `xb` from the full columnwise evaluation `mapCols M A` and projecting onto
`S`. -/
theorem sparsityProj_vecSubCols_compMapCols {m n : Type*} (M : (m → ℝ) → (m → ℝ))
    (S : Set (m × n)) [DecidablePred (· ∈ S)] (A : Matrix m n ℝ) (xb : m → ℝ) :
    Matrix.sparsityProj S (vecSubCols (compMapCols M S A) xb) =
      Matrix.sparsityProj S (vecSubCols (mapCols M A) xb) := by
  ext i j
  by_cases hij : (i, j) ∈ S <;> simp [hij]

end SparseMatrixOperations

end Papers.arxiv_1810_04236
