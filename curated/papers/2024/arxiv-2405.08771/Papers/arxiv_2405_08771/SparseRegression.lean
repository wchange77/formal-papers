module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Javier A. Lemus, Benjamin Herrmann,
"Multi-objective SINDy for parameterized model discovery from single transient trajectory data",
arXiv:2405.08771 (v1), https://arxiv.org/abs/2405.08771v1.
Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md. -/

public import PaperLib.Analysis.Matrix.SparsityNorm
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import Mathlib.LinearAlgebra.Matrix.PosDef

/-!
# Parameterized SINDy Sparse Regression and Constrained KKT Solvability

Formalization under standard Lean axioms of the parameterized SINDy regression objective,
vectorized constrained least-squares KKT characterizations, and hard-constraint dimension bounds
from Sections 2 and 3.2 of Lemus and Herrmann,
*Multi-objective SINDy for parameterized model discovery from single transient trajectory data*
(`arXiv:2405.08771v1`, `manuscript_arxiv.tex`):

1. **Parameterized SINDy data matrices and $\ell_0$-penalized Frobenius regression**
   (Section 2.1, Eq. (1) & `\eqref{sindy_opt}`): `derivMatrix`, `libraryMatrix`, pointwise
   transpose-vector prediction `libraryMatrix_mul_row_eq_transpose_mulVec`, Frobenius residual plus
   `Matrix.entryZeroNorm` support objective `sindyL0Objective`, columnwise additive decoupling,
   zero-penalty full-rank recovery, and state-augmented invariance with $\dot{\mu} = 0$.
2. **Vectorized constrained SINDy, KKT solvability characterizations, and hard-constraint bounds**
   (Sections 2.2 & 3.2, `\eqref{csindy_opt}`, `\eqref{musindy_fail}`, `\eqref{solv_cond}`):
   Kronecker embedding `blockDiagLibrary`, vectorization residual and $\ell_0$-support isometries,
   constrained least squares `IsConstrainedLS`, necessary and sufficient KKT nonsingularity and
   universal unique solvability characterizations, a rank-deficient library witness,
   `combinedConstraint`, and hard-constraint dimension bounds `n * r + p ≤ n * d` and
   `n * r ≤ n * d - p`.

## Main declarations

- `entryZeroNorm_eq_sum_cols`, `derivMatrix`, `libraryMatrix`,
  `libraryMatrix_mul_row_eq_transpose_mulVec`, `sindyL0Objective`, `sindyL0Objective_eq_sum_cols`,
  `isMinOn_sindyL0Objective_zero_of_mul_eq`, `eq_of_isMinOn_sindyL0Objective_zero`,
  `augmented_sindy_eq_iff`, `sindyL0Objective_augmented_zero_col`.
- `blockDiagLibrary`, `blockDiagLibrary_mulVec_vec`, `norm_vec_sub_blockDiagLibrary_sq`,
  `vec_support_card_eq_entryZeroNorm`, `blockDiagLibrary_transpose_mul_self`,
  `injective_mulVec_blockDiagLibrary_iff`, `IsConstrainedLS`,
  `posDef_normal_add_of_stack_injective`, `kktMatrix_bijective_iff_conditions`,
  `constrainedLS_iff_kkt_of_conditions`,
  `existsUnique_constrainedLS_of_conditions`, `forall_existsUnique_constrainedLS_iff_conditions`,
  `exists_conditions_with_dependent_library`, `card_le_of_injective_transpose_mulVec`,
  `combinedConstraint`, `hard_constraint_card_add_le`, `hard_constraint_card_bound`,
  `hard_constraint_add_le`, `hard_constraint_dim_bound`, `combinedConstraint_mulVec_eq_iff`.

## Source correspondence

Formalizes `manuscript_arxiv.tex` (`arXiv:2405.08771v1`):
- Section 2.1 (`\label{sec:background}`, Eq. (1) & `\eqref{sindy_opt}`, lines 132–154);
  Section 2.2 (`\eqref{csindy_opt}`, Conditions (1)–(2), lines 155–170).
- Section 3.2 (`\label{sec:method}`, `\eqref{musindy_fail}`, `\eqref{solv_cond}`, lines 189–211).

## Formalization Notes

Records Section 2.2 / 3.2 KKT vs. primal constrained least-squares discrepancy; see
`README.md#formalization-notes`.
-/

@[expose] public section

namespace Papers.arxiv_2405_08771

open Matrix
open scoped InnerProductSpace Kronecker Matrix

/-! ### 1. Parameterized SINDy matrices, Frobenius $\ell_0$ objective, and state augmentation -/

section CoreSINDy

open scoped Matrix.Norms.Frobenius

private lemma frobenius_norm_sq_eq_sum {m n : Type*} [Fintype m] [Fintype n] (M : Matrix m n ℝ) :
    ‖M‖ ^ 2 = ∑ r : m, ∑ c : n, (M r c) ^ 2 := by
  rw [frobenius_norm_def, ← Real.sqrt_eq_rpow,
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity)]
  refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun c _ ↦ ?_
  rw [Real.rpow_two, Real.norm_eq_abs, sq_abs]

/-- Columnwise additive decomposition of `Matrix.entryZeroNorm` across columns `i : n`. -/
theorem entryZeroNorm_eq_sum_cols {d n R : Type*} [Fintype d] [Fintype n] [Zero R]
    (Ξ : Matrix d n R) :
    Ξ.entryZeroNorm = ∑ i : n, {j : d | Ξ j i ≠ 0}.toFinite.toFinset.card := by
  classical
  rw [Matrix.entryZeroNorm_eq_card_filter]
  let f : n → Finset d := fun i ↦ {j : d | Ξ j i ≠ 0}.toFinite.toFinset
  have hbij : (Finset.univ.filter fun p : d × n ↦ Ξ p.1 p.2 ≠ 0).card =
      (Finset.univ.sigma f).card := by
    refine Finset.card_bij (fun p _ ↦ ⟨p.2, p.1⟩) ?_ ?_ ?_
    · intro p hp; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp; simp [f, hp]
    · intro p q _ _ h; ext <;> simp_all
    · intro p hp
      simp only [Finset.mem_sigma, Finset.mem_univ, true_and, f, Set.Finite.mem_toFinset,
        Set.mem_ofPred_eq] at hp
      exact ⟨(p.2, p.1), by simp [hp], rfl⟩
  rw [hbij, Finset.card_sigma]

/-- Derivative data matrix $\dot{X}$ assembled row-by-row from time-derivative samples `xdot j`. -/
def derivMatrix {m n : Type*} (xdot : m → n → ℝ) : Matrix m n ℝ :=
  Matrix.of fun j i ↦ xdot j i

lemma derivMatrix_def {m n : Type*} (xdot : m → n → ℝ) :
    derivMatrix xdot = Matrix.of fun j i ↦ xdot j i := rfl
@[simp, grind =] lemma derivMatrix_apply {m n : Type*} (xdot : m → n → ℝ)
    (j : m) (i : n) : derivMatrix xdot j i = xdot j i := rfl

/-- Parameterized candidate library matrix $\Theta$ evaluated at state-parameter sample pairs
`(x j, μ j)` for candidate library `θ : d → (Fin n → ℝ) → ℝ → ℝ`. -/
def libraryMatrix {m d : Type*} {n : ℕ} (θ : d → (Fin n → ℝ) → ℝ → ℝ)
    (x : m → Fin n → ℝ) (μ : m → ℝ) : Matrix m d ℝ :=
  Matrix.of fun j k ↦ θ k (x j) (μ j)

lemma libraryMatrix_def {m d : Type*} {n : ℕ} (θ : d → (Fin n → ℝ) → ℝ → ℝ)
    (x : m → Fin n → ℝ) (μ : m → ℝ) :
    libraryMatrix θ x μ = Matrix.of fun j k ↦ θ k (x j) (μ j) := rfl
@[simp, grind =] lemma libraryMatrix_apply {m d : Type*} {n : ℕ} (θ : d → (Fin n → ℝ) → ℝ → ℝ)
    (x : m → Fin n → ℝ) (μ : m → ℝ) (j : m) (k : d) :
    libraryMatrix θ x μ j k = θ k (x j) (μ j) := rfl

/-- Row-sample equivalence between matrix multiplication `libraryMatrix θ x μ * Ξ` and the
pointwise SINDy ansatz $\Xi^\top \theta(x_j, \mu_j)$. -/
theorem libraryMatrix_mul_row_eq_transpose_mulVec {m d : Type*} [Fintype d] {n : ℕ}
    (θ : d → (Fin n → ℝ) → ℝ → ℝ) (x : m → Fin n → ℝ) (μ : m → ℝ)
    (Ξ : Matrix d (Fin n) ℝ) (j : m) :
    (libraryMatrix θ x μ * Ξ) j = Ξᵀ *ᵥ fun k ↦ θ k (x j) (μ j) := by
  ext i
  simp only [Matrix.mul_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
    libraryMatrix_apply, mul_comm]

/-- Standard SINDy $\ell_0$-penalized Frobenius objective
$\|\dot{X} - \Theta \Xi\|_F^2 + \lambda \|\Xi\|_0$. -/
noncomputable def sindyL0Objective {m d n : Type*} [Fintype m] [Fintype d] [Fintype n]
    (Xdot : Matrix m n ℝ) (Θ : Matrix m d ℝ) (lam : ℝ) (Ξ : Matrix d n ℝ) : ℝ :=
  ‖Xdot - Θ * Ξ‖ ^ 2 + lam * (Ξ.entryZeroNorm : ℝ)

lemma sindyL0Objective_def {m d n : Type*} [Fintype m] [Fintype d] [Fintype n]
    (Xdot : Matrix m n ℝ) (Θ : Matrix m d ℝ) (lam : ℝ) (Ξ : Matrix d n ℝ) :
    sindyL0Objective Xdot Θ lam Ξ = ‖Xdot - Θ * Ξ‖ ^ 2 + lam * (Ξ.entryZeroNorm : ℝ) := rfl
lemma sindyL0Objective_nonneg {m d n : Type*} [Fintype m] [Fintype d] [Fintype n]
    (Xdot : Matrix m n ℝ) (Θ : Matrix m d ℝ) {lam : ℝ} (hlam : 0 ≤ lam) (Ξ : Matrix d n ℝ) :
    0 ≤ sindyL0Objective Xdot Θ lam Ξ :=
  add_nonneg (sq_nonneg _) (mul_nonneg hlam (Nat.cast_nonneg _))
@[simp, grind =] lemma sindyL0Objective_zero_lam {m d n : Type*} [Fintype m] [Fintype d] [Fintype n]
    (Xdot : Matrix m n ℝ) (Θ : Matrix m d ℝ) (Ξ : Matrix d n ℝ) :
    sindyL0Objective Xdot Θ 0 Ξ = ‖Xdot - Θ * Ξ‖ ^ 2 := by simp [sindyL0Objective_def]

/-- Exact columnwise decoupling of `sindyL0Objective` across state equations `i : n`. -/
theorem sindyL0Objective_eq_sum_cols {m d n : Type*} [Fintype m] [Fintype d] [Fintype n]
    (Xdot : Matrix m n ℝ) (Θ : Matrix m d ℝ) (lam : ℝ) (Ξ : Matrix d n ℝ) :
    sindyL0Objective Xdot Θ lam Ξ =
      ∑ i : n, (‖WithLp.toLp 2 (Xdot.col i) - WithLp.toLp 2 (Θ *ᵥ Ξ.col i)‖ ^ 2 +
        lam * ({j : d | Ξ j i ≠ 0}.toFinite.toFinset.card : ℝ)) := by
  rw [sindyL0Objective_def, entryZeroNorm_eq_sum_cols, Nat.cast_sum, Finset.mul_sum,
    frobenius_norm_sq_eq_sum, Finset.sum_comm, Finset.sum_add_distrib]
  refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun i _ ↦ ?_) rfl
  rw [EuclideanSpace.norm_sq_eq]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [Real.norm_eq_abs, sq_abs]
  simp only [PiLp.sub_apply, Matrix.col_apply, Matrix.sub_apply, Matrix.mul_apply, mulVec,
    dotProduct]

/-- At $\lambda = 0$, every exact factorization `Xdot = Θ * ΞStar` minimizes `sindyL0Objective`. -/
theorem isMinOn_sindyL0Objective_zero_of_mul_eq {m d n : Type*} [Fintype m] [Fintype d] [Fintype n]
    {Xdot : Matrix m n ℝ} {Θ : Matrix m d ℝ} {ΞStar : Matrix d n ℝ} (h : Xdot = Θ * ΞStar) :
    IsMinOn (sindyL0Objective Xdot Θ 0) Set.univ ΞStar := fun Ξ _ ↦ by
  change sindyL0Objective Xdot Θ 0 ΞStar ≤ sindyL0Objective Xdot Θ 0 Ξ
  rw [sindyL0Objective_zero_lam, sindyL0Objective_zero_lam, h, sub_self, norm_zero,
    zero_pow two_ne_zero]; exact sq_nonneg _

/-- At $\lambda = 0$, if `Θ` has full column rank (`Function.Injective Θ.mulVec`) and
`Xdot = Θ * ΞStar`, then `ΞStar` is the unique global minimizer of `sindyL0Objective`. -/
theorem eq_of_isMinOn_sindyL0Objective_zero {m d n : Type*} [Fintype m] [Fintype d] [Fintype n]
    {Xdot : Matrix m n ℝ} {Θ : Matrix m d ℝ} {ΞStar Ξ : Matrix d n ℝ}
    (hinj : Function.Injective Θ.mulVec) (h : Xdot = Θ * ΞStar)
    (hmin : IsMinOn (sindyL0Objective Xdot Θ 0) Set.univ Ξ) : Ξ = ΞStar := by
  have hle : sindyL0Objective Xdot Θ 0 Ξ ≤ sindyL0Objective Xdot Θ 0 ΞStar :=
    hmin (Set.mem_univ ΞStar)
  rw [sindyL0Objective_zero_lam, sindyL0Objective_zero_lam, h, sub_self, norm_zero,
    zero_pow two_ne_zero] at hle
  have hnorm0 : ‖Θ * ΞStar - Θ * Ξ‖ = 0 := by nlinarith [norm_nonneg (Θ * ΞStar - Θ * Ξ)]
  have hmul : Θ * Ξ = Θ * ΞStar := (sub_eq_zero.mp (norm_eq_zero.mp hnorm0)).symm
  ext j i
  have hcol : Θ *ᵥ Ξ.col i = Θ *ᵥ ΞStar.col i := by
    rw [← col_mul_eq_mulVec_col, ← col_mul_eq_mulVec_col, hmul]
  exact congrFun (hinj hcol) j

/-- State-augmented formulation ($\dot{\mu} = 0$): appending a zero derivative column `0` to `Xdot`
is equivalent to the unaugmented factorization `Xdot = Θ * Ξ` paired with a zero coefficient column
for the trivial parameter equation `Θ * 0 = 0`. -/
theorem augmented_sindy_eq_iff {m d n : Type*} [Fintype d]
    (Xdot : Matrix m n ℝ) (Θ : Matrix m d ℝ) (Ξ : Matrix d n ℝ) :
    Xdot = Θ * Ξ ↔ Matrix.fromCols Xdot (0 : Matrix m Unit ℝ) =
      Θ * Matrix.fromCols Ξ (0 : Matrix d Unit ℝ) := by
  rw [Matrix.mul_fromCols, Matrix.mul_zero]
  refine ⟨fun h ↦ by rw [h], fun h ↦ ?_⟩
  ext r i; simpa [Matrix.fromCols] using congrFun (congrFun h r) (Sum.inl i)

private lemma entryZeroNorm_fromCols_zero {d n R : Type*} [Fintype d] [Fintype n] [Zero R]
    (Ξ : Matrix d n R) :
    (Matrix.fromCols Ξ (0 : Matrix d Unit R)).entryZeroNorm = Ξ.entryZeroNorm := by
  rw [entryZeroNorm_eq_sum_cols, entryZeroNorm_eq_sum_cols, Fintype.sum_sum_type]
  have hunit : (∑ u : Unit, {j : d |
      Matrix.fromCols Ξ (0 : Matrix d Unit R) j (Sum.inr u) ≠ 0}.toFinite.toFinset.card) = 0 := by
    simp
  rw [hunit, add_zero]
  exact Finset.sum_congr rfl fun i _ ↦ congrArg Finset.card (by ext j; simp)

/-- Appending a zero parameter-derivative column to `Xdot` and a zero parameter-equation
coefficient column to `Ξ` leaves `sindyL0Objective` invariant for every `lam : ℝ`. -/
theorem sindyL0Objective_augmented_zero_col {m d n : Type*} [Fintype m] [Fintype d] [Fintype n]
    (Xdot : Matrix m n ℝ) (Θ : Matrix m d ℝ) (lam : ℝ) (Ξ : Matrix d n ℝ) :
    sindyL0Objective (Matrix.fromCols Xdot (0 : Matrix m Unit ℝ)) Θ lam
      (Matrix.fromCols Ξ (0 : Matrix d Unit ℝ)) = sindyL0Objective Xdot Θ lam Ξ := by
  rw [sindyL0Objective_def, sindyL0Objective_def, entryZeroNorm_fromCols_zero,
    Matrix.mul_fromCols, Matrix.mul_zero]
  refine congrArg₂ (· + ·) ?_ rfl
  rw [frobenius_norm_sq_eq_sum, frobenius_norm_sq_eq_sum]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [Fintype.sum_sum_type]; simp [Matrix.sub_apply]

end CoreSINDy

/-! ### 2. Vectorized Constrained SINDy, KKT Characterizations, and Hard-Constraint Bounds -/

section ConstrainedSINDy

open scoped Matrix.Norms.Frobenius

/-- Block-diagonal library matrix $\hat{\Theta} = I_n \otimes \Theta$ with index domain
$(n \times m) \times (n \times d)$, containing $n$ copies of $\Theta$ along the diagonal blocks. -/
def blockDiagLibrary {m d n : Type*} [DecidableEq n] (Θ : Matrix m d ℝ) :
    Matrix (n × m) (n × d) ℝ := (1 : Matrix n n ℝ) ⊗ₖ Θ

lemma blockDiagLibrary_def {m d n : Type*} [DecidableEq n] (Θ : Matrix m d ℝ) :
    blockDiagLibrary (n := n) Θ = (1 : Matrix n n ℝ) ⊗ₖ Θ := rfl
@[simp, grind =] lemma blockDiagLibrary_apply {m d n : Type*} [DecidableEq n] (Θ : Matrix m d ℝ)
    (i₁ : n) (r : m) (i₂ : n) (k : d) :
    blockDiagLibrary Θ (i₁, r) (i₂, k) = if i₁ = i₂ then Θ r k else 0 := by
  simp [blockDiagLibrary, Matrix.one_apply]

/-- Action of `blockDiagLibrary Θ` on column-stacked vectorized coefficients `Ξ.vec`:
`(1 ⊗ₖ Θ) *ᵥ Ξ.vec = (Θ * Ξ).vec`. -/
theorem blockDiagLibrary_mulVec_vec {m d n : Type*} [Fintype d] [Fintype n] [DecidableEq n]
    (Θ : Matrix m d ℝ) (Ξ : Matrix d n ℝ) :
    blockDiagLibrary Θ *ᵥ Ξ.vec = (Θ * Ξ).vec := (Matrix.vec_mul_eq_mulVec Θ Ξ).symm

/-- Exact squared-norm equivalence between vectorized residual `‖Xdot.vec - Θ̂ *ᵥ Ξ.vec‖_2^2`
and matrix Frobenius residual `‖Xdot - Θ * Ξ‖_F^2`. -/
theorem norm_vec_sub_blockDiagLibrary_sq {m d n : Type*} [Fintype m] [Fintype d] [Fintype n]
    [DecidableEq n] (Xdot : Matrix m n ℝ) (Θ : Matrix m d ℝ) (Ξ : Matrix d n ℝ) :
    ‖WithLp.toLp 2 (Xdot.vec - blockDiagLibrary Θ *ᵥ Ξ.vec)‖ ^ 2 = ‖Xdot - Θ * Ξ‖ ^ 2 := by
  rw [blockDiagLibrary_mulVec_vec, EuclideanSpace.norm_sq_eq, frobenius_norm_sq_eq_sum,
    Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Real.norm_eq_abs, sq_abs]; simp only [Pi.sub_apply, Matrix.vec, Matrix.sub_apply]

/-- Exact $\ell_0$-support equivalence between vectorized coefficients `Ξ.vec` and
`Matrix.entryZeroNorm`. -/
theorem vec_support_card_eq_entryZeroNorm {d n R : Type*} [Fintype d] [Fintype n] [Zero R]
    (Ξ : Matrix d n R) :
    {p : n × d | Ξ.vec p ≠ 0}.toFinite.toFinset.card = Ξ.entryZeroNorm := by
  classical
  rw [Matrix.entryZeroNorm_eq_card_filter]
  refine Finset.card_bij (fun p _ ↦ (p.2, p.1)) ?_ ?_ ?_
  · intro p hp
    simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, Matrix.vec] at hp
    simp [hp]
  · intro p q _ _ h; ext <;> simp_all
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
    exact ⟨(p.2, p.1), by simp [Matrix.vec, hp], rfl⟩

@[simp] lemma blockDiagLibrary_transpose {m d n : Type*} [DecidableEq n] (Θ : Matrix m d ℝ) :
    (blockDiagLibrary (n := n) Θ)ᵀ = blockDiagLibrary (n := n) Θᵀ := by
  ext ⟨i₁, k⟩ ⟨i₂, r⟩; simp only [Matrix.transpose_apply, blockDiagLibrary_apply]
  split_ifs with h1 h2 h2 <;> simp_all [eq_comm]

/-- Gram matrix of `blockDiagLibrary Θ`: `(1 ⊗ₖ Θ)ᵀ * (1 ⊗ₖ Θ) = 1 ⊗ₖ (Θᵀ * Θ)`. -/
theorem blockDiagLibrary_transpose_mul_self {m d n : Type*} [Fintype m] [Fintype n]
    [DecidableEq n] (Θ : Matrix m d ℝ) :
    (blockDiagLibrary (n := n) Θ)ᵀ * blockDiagLibrary (n := n) Θ =
      (1 : Matrix n n ℝ) ⊗ₖ (Θᵀ * Θ) := by
  rw [blockDiagLibrary_transpose, blockDiagLibrary_def, blockDiagLibrary_def,
    ← Matrix.mul_kronecker_mul, Matrix.one_mul]

/-- `blockDiagLibrary Θ` has full column rank if and only if `Θ` has full column rank (when
`[Nonempty n]`). -/
theorem injective_mulVec_blockDiagLibrary_iff {m d : Type*} (n : Type*) [Fintype d] [Fintype n]
    [DecidableEq n] [Nonempty n] (Θ : Matrix m d ℝ) :
    Function.Injective (blockDiagLibrary (n := n) Θ).mulVec ↔ Function.Injective Θ.mulVec := by
  constructor
  · intro h x y hxy
    let X : Matrix d n ℝ := Matrix.of fun k _ ↦ x k
    let Y : Matrix d n ℝ := Matrix.of fun k _ ↦ y k
    have hmv : blockDiagLibrary Θ *ᵥ X.vec = blockDiagLibrary Θ *ᵥ Y.vec := by
      rw [blockDiagLibrary_mulVec_vec, blockDiagLibrary_mulVec_vec]
      congr 1; ext r _; exact congrFun hxy r
    ext k; simpa [X, Y] using congrFun (h hmv) (Classical.arbitrary n, k)
  · intro h v w hvw; ext ⟨i, k⟩
    have hcol : Θ *ᵥ (fun k' ↦ v (i, k')) = Θ *ᵥ (fun k' ↦ w (i, k')) := by
      ext r
      simpa [Matrix.mulVec, dotProduct, blockDiagLibrary_apply, Fintype.sum_prod_type] using
        congrFun hvw (i, r)
    exact congrFun (h hcol) k

/-- Equality-constrained Euclidean least squares problem: `C *ᵥ ξ = d` and
`‖A *ᵥ ξ - b‖_2 ≤ ‖A *ᵥ η - b‖_2` for all `η` satisfying `C *ᵥ η = d`. -/
def IsConstrainedLS {M N P : Type*} [Fintype M] [Fintype N]
    (A : Matrix M N ℝ) (b : M → ℝ) (C : Matrix P N ℝ) (d : P → ℝ) (ξ : N → ℝ) : Prop :=
  C *ᵥ ξ = d ∧
    ∀ η : N → ℝ, C *ᵥ η = d → ‖WithLp.toLp 2 (A *ᵥ ξ - b)‖ ≤ ‖WithLp.toLp 2 (A *ᵥ η - b)‖

lemma isConstrainedLS_def {M N P : Type*} [Fintype M] [Fintype N]
    (A : Matrix M N ℝ) (b : M → ℝ) (C : Matrix P N ℝ) (d : P → ℝ) (ξ : N → ℝ) :
    IsConstrainedLS A b C d ξ ↔ C *ᵥ ξ = d ∧ ∀ η : N → ℝ, C *ᵥ η = d →
      ‖WithLp.toLp 2 (A *ᵥ ξ - b)‖ ≤ ‖WithLp.toLp 2 (A *ᵥ η - b)‖ := Iff.rfl
@[simp, grind =] lemma isConstrainedLS_iff {M N P : Type*} [Fintype M] [Fintype N]
    {A : Matrix M N ℝ} {b : M → ℝ} {C : Matrix P N ℝ} {d : P → ℝ} {ξ : N → ℝ} :
    IsConstrainedLS A b C d ξ ↔ C *ᵥ ξ = d ∧ ∀ η : N → ℝ, C *ᵥ η = d →
      ‖WithLp.toLp 2 (A *ᵥ ξ - b)‖ ≤ ‖WithLp.toLp 2 (A *ᵥ η - b)‖ := Iff.rfl

/-- When `Matrix.fromRows A C` has linearly independent columns
(`Function.Injective (Matrix.fromRows A C).mulVec`), the augmented normal matrix `Aᵀ * A + Cᵀ * C`
is positive definite, even if `A` alone is rank-deficient. -/
theorem posDef_normal_add_of_stack_injective {M N P : Type*} [Fintype M] [Fintype N] [Fintype P]
    {A : Matrix M N ℝ} {C : Matrix P N ℝ}
    (hAC : Function.Injective (Matrix.fromRows A C).mulVec) : (Aᵀ * A + Cᵀ * C).PosDef := by
  have hG : ((Matrix.fromRows A C)ᴴ * Matrix.fromRows A C).PosDef :=
    Matrix.PosDef.conjTranspose_mul_self (Matrix.fromRows A C) hAC
  have hid : (Matrix.fromRows A C)ᴴ * Matrix.fromRows A C = Aᵀ * A + Cᵀ * C := by
    ext i j
    simp only [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.mul_apply, Matrix.add_apply,
      Matrix.transpose_apply, Fintype.sum_sum_type, Matrix.fromRows_apply_inl,
      Matrix.fromRows_apply_inr]
  rwa [hid] at hG

private lemma eq_zero_of_dotProduct_self_eq_zero {M : Type*} [Fintype M] {v : M → ℝ}
    (hv : v ⬝ᵥ v = 0) : v = 0 := by
  ext i
  have hsum : ∑ j : M, v j ^ 2 = 0 := by simpa only [dotProduct, sq] using hv
  exact sq_eq_zero_iff.mp <|
    (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ sq_nonneg (v j)).mp hsum i (Finset.mem_univ i)

/-- The saddle-point KKT operator `Matrix.fromBlocks (Aᵀ * A) Cᵀ C 0` is bijective if and only if
`C` has linearly independent rows (`Function.Injective Cᵀ.mulVec`) and `Matrix.fromRows A C` has
linearly independent columns (`Function.Injective (Matrix.fromRows A C).mulVec`). -/
theorem kktMatrix_bijective_iff_conditions {M N P : Type*} [Fintype M] [Fintype N] [Fintype P]
    (A : Matrix M N ℝ) (C : Matrix P N ℝ) :
    Function.Bijective (Matrix.fromBlocks (Aᵀ * A) Cᵀ C (0 : Matrix P P ℝ)).mulVec ↔
      Function.Injective Cᵀ.mulVec ∧ Function.Injective (Matrix.fromRows A C).mulVec := by
  classical
  let K : Matrix (N ⊕ P) (N ⊕ P) ℝ := Matrix.fromBlocks (Aᵀ * A) Cᵀ C (0 : Matrix P P ℝ)
  have hbij_iff : Function.Bijective K.mulVec ↔ Function.Injective K.mulVec :=
    ⟨fun h ↦ h.1, fun hinj ↦
      ⟨hinj, (LinearMap.injective_iff_surjective (f := K.mulVecLin)).mp hinj⟩⟩
  rw [hbij_iff]; constructor
  · intro hinj; refine ⟨fun u v huv ↦ ?_, fun u v huv ↦ ?_⟩
    · have hsub : Cᵀ *ᵥ (u - v) = 0 := by rw [Matrix.mulVec_sub, huv, sub_self]
      have h0 : K *ᵥ Sum.elim (0 : N → ℝ) (u - v) = K *ᵥ 0 := by
        rw [Matrix.mulVec_zero, Matrix.fromBlocks_mulVec]
        simp only [Sum.elim_comp_inl, Sum.elim_comp_inr, Matrix.mulVec_zero, Matrix.zero_mulVec,
          hsub, add_zero]; ext (_ | _) <;> rfl
      ext j; exact sub_eq_zero.mp (congrFun (congrArg (fun g ↦ g ∘ Sum.inr) (hinj h0)) j)
    · have hAC0 : Matrix.fromRows A C *ᵥ (u - v) = 0 := by rw [Matrix.mulVec_sub, huv, sub_self]
      have hA0 : A *ᵥ (u - v) = 0 := by
        ext i; simpa [Matrix.fromRows_mulVec] using congrFun hAC0 (Sum.inl i)
      have hC0 : C *ᵥ (u - v) = 0 := by
        ext j; simpa [Matrix.fromRows_mulVec] using congrFun hAC0 (Sum.inr j)
      have hAtA0 : (Aᵀ * A) *ᵥ (u - v) = 0 := by
        rw [← Matrix.mulVec_mulVec, hA0, Matrix.mulVec_zero]
      have h0 : K *ᵥ Sum.elim (u - v) (0 : P → ℝ) = K *ᵥ 0 := by
        rw [Matrix.mulVec_zero, Matrix.fromBlocks_mulVec]
        simp only [Sum.elim_comp_inl, Sum.elim_comp_inr, hAtA0, hC0, Matrix.mulVec_zero, add_zero]
        ext (_ | _) <;> rfl
      ext i; exact sub_eq_zero.mp (congrFun (congrArg (fun g ↦ g ∘ Sum.inl) (hinj h0)) i)
  · rintro ⟨hC, hAC⟩ z₁ z₂ hz
    let z := z₁ - z₂; let ξ : N → ℝ := z ∘ Sum.inl; let lam : P → ℝ := z ∘ Sum.inr
    have hz0 : K *ᵥ Sum.elim ξ lam = 0 := by
      rw [show Sum.elim ξ lam = z₁ - z₂ from Sum.elim_comp_inl_inr z,
        Matrix.mulVec_sub, hz, sub_self]
    have h1 : (Aᵀ * A) *ᵥ ξ + Cᵀ *ᵥ lam = 0 := by
      simpa [K, Matrix.fromBlocks_mulVec] using congrArg (fun g ↦ g ∘ Sum.inl) hz0
    have h2 : C *ᵥ ξ = 0 := by
      simpa [K, Matrix.fromBlocks_mulVec] using congrArg (fun g ↦ g ∘ Sum.inr) hz0
    have hdotA : ξ ⬝ᵥ ((Aᵀ * A) *ᵥ ξ) = (A *ᵥ ξ) ⬝ᵥ (A *ᵥ ξ) := by
      rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
    have hdotC : ξ ⬝ᵥ (Cᵀ *ᵥ lam) = 0 := by
      rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, h2, zero_dotProduct]
    have hdot0 : (A *ᵥ ξ) ⬝ᵥ (A *ᵥ ξ) = 0 := by
      simpa only [dotProduct_add, dotProduct_zero, hdotA, hdotC, add_zero] using
        congrArg (ξ ⬝ᵥ ·) h1
    have hAξ : A *ᵥ ξ = 0 := eq_zero_of_dotProduct_self_eq_zero hdot0
    have hACξ : Matrix.fromRows A C *ᵥ ξ = Matrix.fromRows A C *ᵥ 0 := by
      rw [Matrix.mulVec_zero, Matrix.fromRows_mulVec, hAξ, h2]; ext (_ | _) <;> rfl
    have hξ0 : ξ = 0 := hAC hACξ
    have hlam0 : lam = 0 := hC (by rw [Matrix.mulVec_zero]; simpa [hξ0] using h1)
    have hz_eq : z = 0 := by
      rw [← Sum.elim_comp_inl_inr z]; change Sum.elim ξ lam = 0
      rw [hξ0, hlam0]; ext (_ | _) <;> rfl
    exact sub_eq_zero.mp hz_eq

private lemma constrained_pythagoras_of_kkt {M N P : Type*} [Fintype M] [Fintype N] [Fintype P]
    {A : Matrix M N ℝ} {b : M → ℝ} {C : Matrix P N ℝ} {d : P → ℝ} {ξ η : N → ℝ} {lam : P → ℝ}
    (hstat : (Aᵀ * A) *ᵥ ξ + Cᵀ *ᵥ lam = Aᵀ *ᵥ b) (hCξ : C *ᵥ ξ = d) (hCη : C *ᵥ η = d) :
    ‖WithLp.toLp 2 (A *ᵥ η - b)‖ ^ 2 =
      ‖WithLp.toLp 2 (A *ᵥ ξ - b)‖ ^ 2 + ‖WithLp.toLp 2 (A *ᵥ (η - ξ))‖ ^ 2 := by
  have horth : (η - ξ) ⬝ᵥ (Aᵀ *ᵥ (A *ᵥ ξ - b)) = 0 := by
    have hsub : C *ᵥ (η - ξ) = 0 := by rw [Matrix.mulVec_sub, hCη, hCξ, sub_self]
    have hAtA : Aᵀ *ᵥ (A *ᵥ ξ - b) = -(Cᵀ *ᵥ lam) := by
      rw [Matrix.mulVec_sub, Matrix.mulVec_mulVec]; ext i
      have hi := congrFun hstat i
      simp only [Pi.add_apply, Pi.neg_apply, Pi.sub_apply] at hi ⊢; linarith
    rw [hAtA, dotProduct_neg, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, hsub,
      zero_dotProduct, neg_zero]
  have hsplit : WithLp.toLp 2 (A *ᵥ η - b) =
      WithLp.toLp 2 (A *ᵥ ξ - b) + WithLp.toLp 2 (A *ᵥ (η - ξ)) := by
    apply WithLp.ofLp_injective 2; ext i; simp [Matrix.mulVec_sub]
  have hdot : ⟪WithLp.toLp 2 (A *ᵥ ξ - b), WithLp.toLp 2 (A *ᵥ (η - ξ))⟫_ℝ = 0 := by
    rw [PiLp.inner_apply]
    have hdot2 : (∑ i : M, ⟪(A *ᵥ ξ - b) i, (A *ᵥ (η - ξ)) i⟫_ℝ) =
        (η - ξ) ⬝ᵥ (Aᵀ *ᵥ (A *ᵥ ξ - b)) := by
      rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
      simp only [RCLike.inner_apply, conj_trivial, dotProduct]
    simpa only [hdot2] using horth
  rw [hsplit, sq, norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ hdot, ← sq, ← sq]

/-- Exact KKT equivalence for equality-constrained least squares when `C` has linearly independent
rows (`Function.Injective Cᵀ.mulVec`) and `Matrix.fromRows A C` has linearly independent columns
(`Function.Injective (Matrix.fromRows A C).mulVec`). -/
theorem constrainedLS_iff_kkt_of_conditions {M N P : Type*} [Fintype M] [Fintype N] [Fintype P]
    {A : Matrix M N ℝ} {b : M → ℝ} {C : Matrix P N ℝ} {d : P → ℝ}
    (hC : Function.Injective Cᵀ.mulVec) (hAC : Function.Injective (Matrix.fromRows A C).mulVec)
    (ξ : N → ℝ) :
    IsConstrainedLS A b C d ξ ↔
      ∃ lam : P → ℝ, Matrix.fromBlocks (Aᵀ * A) Cᵀ C (0 : Matrix P P ℝ) *ᵥ Sum.elim ξ lam =
        Sum.elim (Aᵀ *ᵥ b) d := by
  constructor
  · intro ⟨hCξ, hmin⟩
    obtain ⟨z, hz⟩ := ((kktMatrix_bijective_iff_conditions A C).mpr ⟨hC, hAC⟩).2
      (Sum.elim (Aᵀ *ᵥ b) d)
    let ξ₀ := z ∘ Sum.inl; let lam₀ := z ∘ Sum.inr
    have hξ₀_kkt : Matrix.fromBlocks (Aᵀ * A) Cᵀ C (0 : Matrix P P ℝ) *ᵥ Sum.elim ξ₀ lam₀ =
        Sum.elim (Aᵀ *ᵥ b) d := by rwa [show Sum.elim ξ₀ lam₀ = z from Sum.elim_comp_inl_inr z]
    have hCξ₀ : C *ᵥ ξ₀ = d := by
      simpa [Matrix.fromBlocks_mulVec] using congrArg (fun f ↦ f ∘ Sum.inr) hξ₀_kkt
    have hstat₀ : (Aᵀ * A) *ᵥ ξ₀ + Cᵀ *ᵥ lam₀ = Aᵀ *ᵥ b := by
      simpa [Matrix.fromBlocks_mulVec] using congrArg (fun f ↦ f ∘ Sum.inl) hξ₀_kkt
    have hquadξ := constrained_pythagoras_of_kkt hstat₀ hCξ₀ hCξ
    have hle1 := pow_le_pow_left₀ (norm_nonneg _) (hmin ξ₀ hCξ₀) 2
    have hdiff_res : ‖WithLp.toLp 2 (A *ᵥ (ξ - ξ₀))‖ ^ 2 = 0 := by
      linarith [sq_nonneg ‖WithLp.toLp 2 (A *ᵥ (ξ - ξ₀))‖]
    have hA_diff : A *ᵥ (ξ - ξ₀) = 0 :=
      congrArg WithLp.ofLp (norm_eq_zero.mp (sq_eq_zero_iff.mp hdiff_res))
    have hC_diff : C *ᵥ (ξ - ξ₀) = 0 := by rw [Matrix.mulVec_sub, hCξ, hCξ₀, sub_self]
    have hAC_diff : Matrix.fromRows A C *ᵥ (ξ - ξ₀) = 0 := by
      rw [Matrix.fromRows_mulVec, hA_diff, hC_diff]; ext (i | j) <;> simp
    have hξ_eq : ξ = ξ₀ := sub_eq_zero.mp (hAC (hAC_diff.trans (Matrix.mulVec_zero _).symm))
    exact ⟨lam₀, hξ_eq ▸ hξ₀_kkt⟩
  · rintro ⟨lam, hkkt⟩
    have hCξ : C *ᵥ ξ = d := by
      simpa [Matrix.fromBlocks_mulVec] using congrArg (fun f ↦ f ∘ Sum.inr) hkkt
    have hstat : (Aᵀ * A) *ᵥ ξ + Cᵀ *ᵥ lam = Aᵀ *ᵥ b := by
      simpa [Matrix.fromBlocks_mulVec] using congrArg (fun f ↦ f ∘ Sum.inl) hkkt
    refine ⟨hCξ, fun η hCη ↦ (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_⟩
    have hsq := constrained_pythagoras_of_kkt hstat hCξ hCη
    linarith [sq_nonneg ‖WithLp.toLp 2 (A *ᵥ (η - ξ))‖]

/-- When `C` has linearly independent rows (`Function.Injective Cᵀ.mulVec`) and
`Matrix.fromRows A C` has linearly independent columns
(`Function.Injective (Matrix.fromRows A C).mulVec`), there exists a unique equality-constrained
least squares solution `ξ` satisfying `IsConstrainedLS A b C d ξ`. -/
theorem existsUnique_constrainedLS_of_conditions {M N P : Type*} [Fintype M] [Fintype N] [Fintype P]
    {A : Matrix M N ℝ} {b : M → ℝ} {C : Matrix P N ℝ} {d : P → ℝ}
    (hC : Function.Injective Cᵀ.mulVec) (hAC : Function.Injective (Matrix.fromRows A C).mulVec) :
    ∃! ξ : N → ℝ, IsConstrainedLS A b C d ξ := by
  obtain ⟨z, hz, hz_uniq⟩ := ((kktMatrix_bijective_iff_conditions A C).mpr ⟨hC, hAC⟩).existsUnique
    (Sum.elim (Aᵀ *ᵥ b) d)
  have hz_kkt : Matrix.fromBlocks (Aᵀ * A) Cᵀ C (0 : Matrix P P ℝ) *ᵥ
      Sum.elim (z ∘ Sum.inl) (z ∘ Sum.inr) = Sum.elim (Aᵀ *ᵥ b) d := by
    simpa only [Sum.elim_comp_inl_inr] using hz
  refine ⟨z ∘ Sum.inl, (constrainedLS_iff_kkt_of_conditions hC hAC (z ∘ Sum.inl)).mpr
    ⟨z ∘ Sum.inr, hz_kkt⟩, fun ξ hξ ↦ ?_⟩
  obtain ⟨lam, hlam⟩ := (constrainedLS_iff_kkt_of_conditions hC hAC ξ).mp hξ
  exact congrArg (fun f ↦ f ∘ Sum.inl) (hz_uniq (Sum.elim ξ lam) hlam)

/-- Universal unique primal solvability characterization: for every right-hand side pair `(b, d)`
there exists a unique constrained least-squares minimizer `ξ` if and only if `C` has linearly
independent rows and `Matrix.fromRows A C` has linearly independent columns. -/
theorem forall_existsUnique_constrainedLS_iff_conditions {M N P : Type*}
    [Fintype M] [Fintype N] [Fintype P] (A : Matrix M N ℝ) (C : Matrix P N ℝ) :
    (∀ (b : M → ℝ) (d : P → ℝ), ∃! ξ : N → ℝ, IsConstrainedLS A b C d ξ) ↔
      Function.Injective Cᵀ.mulVec ∧ Function.Injective (Matrix.fromRows A C).mulVec := by
  refine ⟨fun hall ↦ ⟨fun u v huv ↦ ?_, fun u v huv ↦ ?_⟩,
    fun ⟨hC, hAC⟩ b d ↦ existsUnique_constrainedLS_of_conditions hC hAC⟩
  · let w : P → ℝ := u - v
    have hCw : Cᵀ *ᵥ w = 0 := by rw [Matrix.mulVec_sub, huv, sub_self]
    obtain ⟨ξ, ⟨hCξ, _⟩, _⟩ := hall 0 w
    have hdot : w ⬝ᵥ w = 0 := calc
      w ⬝ᵥ w = w ⬝ᵥ (C *ᵥ ξ) := by rw [hCξ]
      _ = (Cᵀ *ᵥ w) ⬝ᵥ ξ := by rw [Matrix.dotProduct_mulVec, Matrix.mulVec_transpose]
      _ = 0 := by rw [hCw, zero_dotProduct]
    exact sub_eq_zero.mp (eq_zero_of_dotProduct_self_eq_zero hdot)
  · let ξ : N → ℝ := u - v
    have hAC0 : Matrix.fromRows A C *ᵥ ξ = 0 := by rw [Matrix.mulVec_sub, huv, sub_self]
    have hA0 : A *ᵥ ξ = 0 := by
      ext i; simpa [Matrix.fromRows_mulVec] using congrFun hAC0 (Sum.inl i)
    have hC0 : C *ᵥ ξ = 0 := by
      ext j; simpa [Matrix.fromRows_mulVec] using congrFun hAC0 (Sum.inr j)
    have hls0 : IsConstrainedLS A 0 C 0 0 :=
      ⟨Matrix.mulVec_zero C, fun η _ ↦ by simp [Matrix.mulVec_zero]⟩
    have hlsξ : IsConstrainedLS A 0 C 0 ξ := ⟨hC0, fun η _ ↦ by simp [hA0]⟩
    obtain ⟨_, _, huniq⟩ := hall 0 0
    exact sub_eq_zero.mp ((huniq ξ hlsξ).trans (huniq 0 hls0).symm)

/-- Concrete `Fin 2` witness demonstrating that `C` can have linearly independent rows and
`Matrix.fromRows (blockDiagLibrary Θ) C` can have linearly independent columns even when the
candidate library `Θ` has linearly dependent columns. -/
theorem exists_conditions_with_dependent_library :
    ∃ (Θ : Matrix (Fin 1) (Fin 2) ℝ) (C : Matrix (Fin 1) (Fin 1 × Fin 2) ℝ),
      ¬ Function.Injective (blockDiagLibrary (n := Fin 1) Θ).mulVec ∧
      Function.Injective Cᵀ.mulVec ∧
      Function.Injective (Matrix.fromRows (blockDiagLibrary (n := Fin 1) Θ) C).mulVec := by
  let Θ : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of ![![1, 1]]
  let C : Matrix (Fin 1) (Fin 1 × Fin 2) ℝ := Matrix.of fun _ p ↦ if p.2 = 1 then 1 else 0
  refine ⟨Θ, C, ?_, ?_, ?_⟩
  · rw [injective_mulVec_blockDiagLibrary_iff]; intro hinj
    have h01 : Θ *ᵥ ![1, 0] = Θ *ᵥ ![0, 1] := by
      ext r; fin_cases r; simp [Θ, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    have heq := congrFun (hinj h01) 0; norm_num at heq
  · intro u v huv; ext r; fin_cases r
    simpa [C, Matrix.mulVec, dotProduct] using congrFun huv (0, 1)
  · intro u v huv
    have hu1 : u (0, 1) = v (0, 1) := by
      simpa [C, Matrix.fromRows_mulVec, Matrix.mulVec, dotProduct, Fintype.sum_prod_type,
        Fin.sum_univ_two] using congrFun huv (Sum.inr 0)
    have hsum : u (0, 0) + u (0, 1) = v (0, 0) + v (0, 1) := by
      simpa [Θ, Matrix.fromRows_mulVec, blockDiagLibrary_apply, Matrix.mulVec, dotProduct,
        Fintype.sum_prod_type, Fin.sum_univ_two] using congrFun huv (Sum.inl (0, 0))
    have hu0 : u (0, 0) = v (0, 0) := by linarith
    ext ⟨i, j⟩; fin_cases i; fin_cases j <;> assumption

/-- Linear independence of the rows of `C` (`Function.Injective Cᵀ.mulVec`) forces `C` to be wide:
`Fintype.card P ≤ Fintype.card N`. -/
theorem card_le_of_injective_transpose_mulVec {P N : Type*} [Fintype P] [Fintype N]
    {C : Matrix P N ℝ} (hC : Function.Injective Cᵀ.mulVec) : Fintype.card P ≤ Fintype.card N := by
  classical
  let f : (P → ℝ) →ₗ[ℝ] (N → ℝ) := Cᵀ.mulVecLin
  have hinj : LinearMap.ker f = ⊥ := LinearMap.ker_eq_bot_of_injective hC
  simpa only [Module.finrank_pi] using
    LinearMap.finrank_le_finrank_of_injective (LinearMap.ker_eq_bot.mp hinj)

/-- Combined hard-constraint matrix $\tilde{C} = [\hat{\Theta}_{\mathrm{att}}; C]$ stacking the
vectorized attractor equations with the sparsity/prior constraints. -/
def combinedConstraint {r d n p : Type*} [DecidableEq n] (Θatt : Matrix r d ℝ)
    (C : Matrix p (n × d) ℝ) : Matrix ((n × r) ⊕ p) (n × d) ℝ :=
  Matrix.fromRows (blockDiagLibrary Θatt) C

lemma combinedConstraint_def {r d n p : Type*} [DecidableEq n] (Θatt : Matrix r d ℝ)
    (C : Matrix p (n × d) ℝ) :
    combinedConstraint Θatt C = Matrix.fromRows (blockDiagLibrary Θatt) C := rfl

/-- General finite-index additive dimension bound for hard-constrained SINDy: when
`combinedConstraint Θatt C` has linearly independent rows,
`Fintype.card n * Fintype.card r + Fintype.card p ≤ Fintype.card n * Fintype.card d`. -/
theorem hard_constraint_card_add_le {r d n p : Type*} [Fintype r] [Fintype d] [Fintype n]
    [DecidableEq n] [Fintype p] (Θatt : Matrix r d ℝ) (C : Matrix p (n × d) ℝ)
    (hCtilde : Function.Injective (combinedConstraint Θatt C)ᵀ.mulVec) :
    Fintype.card n * Fintype.card r + Fintype.card p ≤ Fintype.card n * Fintype.card d := by
  simpa only [Fintype.card_sum, Fintype.card_prod] using
    card_le_of_injective_transpose_mulVec hCtilde

/-- General finite-index attractor sample-count bound for hard-constrained SINDy: when
`combinedConstraint Θatt C` has linearly independent rows,
`Fintype.card n * Fintype.card r ≤ Fintype.card n * Fintype.card d - Fintype.card p`. -/
theorem hard_constraint_card_bound {r d n p : Type*} [Fintype r] [Fintype d] [Fintype n]
    [DecidableEq n] [Fintype p] (Θatt : Matrix r d ℝ) (C : Matrix p (n × d) ℝ)
    (hCtilde : Function.Injective (combinedConstraint Θatt C)ᵀ.mulVec) :
    Fintype.card n * Fintype.card r ≤ Fintype.card n * Fintype.card d - Fintype.card p :=
  Nat.le_sub_of_add_le (hard_constraint_card_add_le Θatt C hCtilde)

/-- Additive dimension bound for `Fin`-indexed hard-constrained SINDy: when
`combinedConstraint Θatt C` has linearly independent rows, `n * r + p ≤ n * d`. -/
theorem hard_constraint_add_le {r d n p : ℕ} (Θatt : Matrix (Fin r) (Fin d) ℝ)
    (C : Matrix (Fin p) (Fin n × Fin d) ℝ)
    (hCtilde : Function.Injective (combinedConstraint Θatt C)ᵀ.mulVec) : n * r + p ≤ n * d := by
  simpa only [Fintype.card_fin] using hard_constraint_card_add_le Θatt C hCtilde

/-- Attractor sample-count bound for `Fin`-indexed hard-constrained SINDy: when
`combinedConstraint Θatt C` has linearly independent rows, `n * r ≤ n * d - p`. -/
theorem hard_constraint_dim_bound {r d n p : ℕ} (Θatt : Matrix (Fin r) (Fin d) ℝ)
    (C : Matrix (Fin p) (Fin n × Fin d) ℝ)
    (hCtilde : Function.Injective (combinedConstraint Θatt C)ᵀ.mulVec) : n * r ≤ n * d - p :=
  Nat.le_sub_of_add_le (hard_constraint_add_le Θatt C hCtilde)

/-- Combined constraint feasibility equivalence:
$\hat{\Theta}_{\mathrm{att}} \xi = \dot{\chi}_{\mathrm{att}}$ and $C \xi = d$ iff
$\tilde{C} \xi = \tilde{d}$. -/
theorem combinedConstraint_mulVec_eq_iff {r d n p : Type*} [Fintype d] [Fintype n] [DecidableEq n]
    (Θatt : Matrix r d ℝ) (C : Matrix p (n × d) ℝ) (xattdot : n × r → ℝ) (dvec : p → ℝ)
    (ξ : n × d → ℝ) :
    combinedConstraint Θatt C *ᵥ ξ = Sum.elim xattdot dvec ↔
      blockDiagLibrary Θatt *ᵥ ξ = xattdot ∧ C *ᵥ ξ = dvec := by
  rw [combinedConstraint_def, Matrix.fromRows_mulVec]
  refine ⟨fun h ↦ ⟨?_, ?_⟩, fun ⟨h1, h2⟩ ↦ by rw [h1, h2]⟩
  · ext q; simpa using congrFun h (Sum.inl q)
  · ext q; simpa using congrFun h (Sum.inr q)

end ConstrainedSINDy

end Papers.arxiv_2405_08771
