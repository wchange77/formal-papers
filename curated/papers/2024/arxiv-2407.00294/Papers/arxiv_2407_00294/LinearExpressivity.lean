module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Qing He and Wei Cai,
"Deep Neural Networks with Symplectic Preservation Properties", arXiv:2407.00294 (v1),
https://arxiv.org/abs/2407.00294v1. Original paper copyright (c) 2024 the author(s),
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode, Sec. 5).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md. -/

public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.SymplecticGroup

/-!
# Linear Symplectic Expressivity and Shearing Block Bounds

This module formalizes the linear-algebraic expressivity analysis of symplectic coordinate
stretching and symplectic shearing transformations on $\mathbb{R}^{2n}$:

1. **Diagonal symplectic matrices**: a diagonal $(2n) \times (2n)$ matrix
   $\mathrm{diag}(\alpha_1, \dots, \alpha_n, \beta_1, \dots, \beta_n)$ belongs to
   $\mathrm{Sp}(2n, \mathbb{R})$ if and only if $\alpha_i \beta_i = 1$ for every $i$, equivalently
   $\alpha_i = k_i \neq 0$ and $\beta_i = 1 / k_i$.
2. **Degrees of freedom**: the subspace of symmetric $n \times n$ real matrices has dimension
   $n(n + 1)/2$, whereas the symplectic Lie algebra $\mathfrak{sp}(2n, \mathbb{R})$ has dimension
   $n(2n + 1)$. Consequently $3 \cdot n(n + 1)/2 < n(2n + 1)$ for all $n > 1$ (with equality at
   $n = 1$).
3. **Sharp $< 4$ shearing obstruction**: for every $n \ge 1$, any product of fewer than four
   unitriangular block shearing matrices normalizes to a three-factor alternating product, whose
   only block-diagonal value is the identity matrix $I_{2n}$. Hence $-I_{2n} \in \mathrm{Sp}(2n,
   \mathbb{R})$ and every non-identity coordinate stretching $\mathrm{diag}(k, k^{-1})$ cannot be
   represented as a product of fewer than four shearing blocks, while four symplectic shearing
   matrices suffice for both $-I_{2n}$ and every symplectic coordinate stretching.

## Main declarations

- **Diagonal symplectic characterization**:
  - `diagonal_mem_symplecticGroup_iff`,
    `diagonal_mem_symplecticGroup_iff_exists_inv`,
    `diagonal_sum_mem_symplecticGroup_iff_exists_inv`.
- **Symmetric matrix and symplectic Lie algebra dimensions**:
  - `symmMatrixSubmodule`, `symmMatrixSubmoduleEquiv`,
    `finrank_symmMatrixSubmodule`.
  - `symplecticLieSubmodule`, `fromBlocks_mem_symplecticLieSubmodule_iff`,
    `symplecticLieSubmoduleEquiv`, `finrank_symplecticLieSubmodule`.
  - `three_mul_symm_dof_lt_symplectic_dim`,
    `three_mul_finrank_symmMatrix_lt_symplecticLie`,
    `three_mul_finrank_symmMatrix_one_eq`.
- **Linear shearing blocks and sharp $< 4$ factor obstruction**:
  - `lowerShearMatrix`, `upperShearMatrix`,
    `lowerShearMatrix_mem_symplecticGroup_iff`,
    `upperShearMatrix_mem_symplecticGroup_iff`.
  - `IsUnitriangularShearBlock`, `IsSymplecticShearMatrix`,
    `isSymplecticShearMatrix_iff_mem_symplecticGroup`.
  - `exists_canonical_three_shear_prod_of_length_lt_four`,
    `eq_one_of_prod_eq_fromBlocks_diag_of_length_lt_four`.
  - `neg_one_mem_symplecticGroup`,
    `list_prod_ne_neg_one_of_length_lt_four`,
    `list_prod_symplecticShear_ne_neg_one_of_length_lt_four`,
    `exists_symplectic_not_prod_lt_four_shears`,
    `list_prod_ne_diagonal_stretch_of_length_lt_four`.
  - `four_symplecticShearMatrices_prod_eq_neg_one`,
    `forall_mem_four_symplecticShearMatrices_neg_one`,
    `exists_four_symplecticShearMatrices_prod_eq_neg_one`,
    `exists_four_symplecticShearMatrices_prod_eq_diagonal_stretch`.

## Source correspondence

- `main.tex` (`arXiv:2407.00294v1`):
  - Section 2.1.2, Eq. (10) (lines 125–129): characterization of
    diagonal symplectic linear transformations as coordinate stretchings.
  - Section 3.1 (lines 280–291): block Jacobian structure of symplectic shearings, degrees-of-
    freedom bound $3 n (n + 1) / 2 < n (2n + 1)$ for $n > 1$, and impossibility of covering all
    linear symplectomorphisms with fewer than four symplectic shearing blocks.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2407_00294

open Matrix

/-! ### Diagonal symplectic matrices (coordinate stretching) -/

section DiagonalSymplectic

/-- A block-diagonal real matrix $\mathrm{diag}(\alpha, \beta)$ on
$\mathbb{R}^n \oplus \mathbb{R}^n$ belongs to the symplectic group $\mathrm{Sp}(2n, \mathbb{R})$ if
and only if $\alpha_i \beta_i = 1$ for every coordinate index $i$. -/
@[simp, grind =]
theorem diagonal_mem_symplecticGroup_iff {n : ℕ} {α β : Fin n → ℝ} :
    Matrix.diagonal (Sum.elim α β) ∈ Matrix.symplecticGroup (Fin n) ℝ ↔
      ∀ i : Fin n, α i * β i = 1 := by
  rw [← Matrix.fromBlocks_diagonal, SymplecticGroup.fromBlocks_mem_iff]
  simp only [Matrix.diagonal_transpose, Matrix.mul_zero, Matrix.transpose_zero, Matrix.zero_mul,
    Matrix.diagonal_mul_diagonal, sub_zero, true_and, ← Matrix.diagonal_one,
    Matrix.diagonal_eq_diagonal_iff]

/-- A block-diagonal real matrix $\mathrm{diag}(\alpha, \beta)$ on
$\mathbb{R}^n \oplus \mathbb{R}^n$ is symplectic if and only if there exist nonzero stretching
factors $k_1, \dots, k_n \in \mathbb{R}$ such that $\alpha_i = k_i$ and $\beta_i = 1 / k_i$ for
each $i$. -/
theorem diagonal_mem_symplecticGroup_iff_exists_inv {n : ℕ} {α β : Fin n → ℝ} :
    Matrix.diagonal (Sum.elim α β) ∈ Matrix.symplecticGroup (Fin n) ℝ ↔
      ∃ k : Fin n → ℝ, (∀ i, k i ≠ 0) ∧ α = k ∧ β = fun i ↦ 1 / k i := by
  rw [diagonal_mem_symplecticGroup_iff]
  constructor
  · intro h
    refine ⟨α, fun i hα ↦ ?_, rfl, funext fun i ↦ ?_⟩
    · have hi := h i
      rw [hα, zero_mul] at hi
      exact zero_ne_one hi
    · have hα : α i ≠ 0 := by
        intro h0
        have hi := h i
        rw [h0, zero_mul] at hi
        exact zero_ne_one hi
      exact eq_one_div_of_mul_eq_one_right (h i)
  · rintro ⟨k, hk, rfl, rfl⟩ i
    exact mul_one_div_cancel (hk i)

/-- Every diagonal matrix on $\mathbb{R}^n \oplus \mathbb{R}^n$ belonging to
$\mathrm{Sp}(2n, \mathbb{R})$ has diagonal entries $(k_1, \dots, k_n, 1/k_1, \dots, 1/k_n)$ for
nonzero real constants $k_i$. -/
theorem diagonal_sum_mem_symplecticGroup_iff_exists_inv {n : ℕ} {d : Fin n ⊕ Fin n → ℝ} :
    Matrix.diagonal d ∈ Matrix.symplecticGroup (Fin n) ℝ ↔
      ∃ k : Fin n → ℝ, (∀ i, k i ≠ 0) ∧ d = Sum.elim k (fun i ↦ 1 / k i) := by
  have hd : d = Sum.elim (fun i ↦ d (Sum.inl i)) (fun i ↦ d (Sum.inr i)) := by
    funext x
    cases x <;> rfl
  conv_lhs => rw [hd]
  rw [diagonal_mem_symplecticGroup_iff_exists_inv]
  constructor
  · rintro ⟨k, hk, h1, h2⟩
    refine ⟨k, hk, ?_⟩
    rw [hd, h1, h2]
  · rintro ⟨k, hk, hdk⟩
    refine ⟨k, hk, ?_, ?_⟩ <;> funext i <;> simp [hdk]

end DiagonalSymplectic

/-! ### Degrees of freedom: symmetric matrices vs. the symplectic Lie algebra -/

section DegreesOfFreedom

/-- The $\mathbb{R}$-submodule of symmetric $n \times n$ real matrices. -/
@[expose]
def symmMatrixSubmodule (n : ℕ) : Submodule ℝ (Matrix (Fin n) (Fin n) ℝ) where
  carrier := {B | B.IsSymm}
  add_mem' hA hB := hA.add hB
  zero_mem' := Matrix.isSymm_zero
  smul_mem' c _ hB := hB.smul c

theorem symmMatrixSubmodule_def (n : ℕ) :
    (symmMatrixSubmodule n : Set (Matrix (Fin n) (Fin n) ℝ)) = {B | B.IsSymm} := rfl

@[simp, grind =]
theorem mem_symmMatrixSubmodule_iff {n : ℕ} {B : Matrix (Fin n) (Fin n) ℝ} :
    B ∈ symmMatrixSubmodule n ↔ B.IsSymm := Iff.rfl

/-- Linear equivalence between symmetric $n \times n$ real matrices and functions on
upper-triangular index pairs $\{(i, j) \in \mathrm{Fin}\,n \times \mathrm{Fin}\,n \mid i \le j\}$.
-/
@[expose]
def symmMatrixSubmoduleEquiv (n : ℕ) :
    symmMatrixSubmodule n ≃ₗ[ℝ] ({p : Fin n × Fin n // p.1 ≤ p.2} → ℝ) where
  toFun B p := B.1 p.1.1 p.1.2
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun f :=
    ⟨Matrix.of fun i j ↦
        if h : i ≤ j then f ⟨(i, j), h⟩ else f ⟨(j, i), le_of_lt (not_le.mp h)⟩,
      Matrix.IsSymm.ext fun i j ↦ by
        simp only [Matrix.of_apply]
        rcases lt_trichotomy i j with hij | rfl | hji
        · simp [hij.le, not_le_of_gt hij]
        · rfl
        · simp [hji.le, not_le_of_gt hji]⟩
  left_inv B := by
    ext i j
    simp only [Matrix.of_apply]
    split_ifs with h
    · rfl
    · exact B.2.apply i j
  right_inv f := by
    funext ⟨⟨i, j⟩, hij⟩
    simp [hij]

theorem symmMatrixSubmoduleEquiv_def (n : ℕ) (B : symmMatrixSubmodule n) :
    symmMatrixSubmoduleEquiv n B = fun p ↦ B.1 p.1.1 p.1.2 := rfl

@[simp, grind =]
theorem symmMatrixSubmoduleEquiv_apply {n : ℕ} (B : symmMatrixSubmodule n)
    (p : {p : Fin n × Fin n // p.1 ≤ p.2}) :
    symmMatrixSubmoduleEquiv n B p = B.1 p.1.1 p.1.2 := rfl

@[simp, grind =]
theorem symmMatrixSubmoduleEquiv_symm_apply {n : ℕ}
    (f : {p : Fin n × Fin n // p.1 ≤ p.2} → ℝ) (i j : Fin n) :
    ((symmMatrixSubmoduleEquiv n).symm f).1 i j =
      if h : i ≤ j then f ⟨(i, j), h⟩ else f ⟨(j, i), le_of_lt (not_le.mp h)⟩ := rfl

private lemma card_upperTriIdx (n : ℕ) :
    Fintype.card {p : Fin n × Fin n // p.1 ≤ p.2} = n * (n + 1) / 2 := by
  let U := {p : Fin n × Fin n // p.1 ≤ p.2}
  let L := {p : Fin n × Fin n // ¬ p.1 ≤ p.2}
  have hUL : Fintype.card U + Fintype.card L = n * n := by
    have hsum := Fintype.card_congr (Equiv.sumCompl (fun p : Fin n × Fin n ↦ p.1 ≤ p.2))
    rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin] at hsum
    exact hsum
  have hU_split : Fintype.card {q : U // q.1.1 = q.1.2} +
      Fintype.card {q : U // ¬ q.1.1 = q.1.2} = Fintype.card U := by
    rw [← Fintype.card_sum]
    exact Fintype.card_congr (Equiv.sumCompl (fun q : U ↦ q.1.1 = q.1.2))
  have hdiag : Fintype.card {q : U // q.1.1 = q.1.2} = n :=
    (Fintype.card_congr
      { toFun := fun q ↦ q.1.1.1
        invFun := fun i ↦ ⟨⟨(i, i), le_rfl⟩, rfl⟩
        left_inv := fun ⟨⟨⟨i, j⟩, hij⟩, heq⟩ ↦ by
          simp only at heq
          subst heq
          rfl
        right_inv := fun _ ↦ rfl }).trans (Fintype.card_fin n)
  have hoff : Fintype.card {q : U // ¬ q.1.1 = q.1.2} = Fintype.card L := by
    refine Fintype.card_congr
      { toFun := fun q ↦ ⟨(q.1.1.2, q.1.1.1), not_le_of_gt (lt_of_le_of_ne q.1.2 q.2)⟩
        invFun := fun p ↦
          ⟨⟨(p.1.2, p.1.1), le_of_lt (not_le.mp p.2)⟩, ne_of_lt (not_le.mp p.2)⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
  have htwo : Fintype.card U * 2 = n * (n + 1) := by
    have hmul : n + n * n = n * (n + 1) := by ring
    omega
  change Fintype.card U = n * (n + 1) / 2
  rw [← htwo, Nat.mul_div_cancel _ zero_lt_two]

/-- The real vector space of symmetric $n \times n$ matrices has dimension $n(n + 1)/2$. -/
theorem finrank_symmMatrixSubmodule (n : ℕ) :
    Module.finrank ℝ (symmMatrixSubmodule n) = n * (n + 1) / 2 := by
  rw [LinearEquiv.finrank_eq (symmMatrixSubmoduleEquiv n), Module.finrank_pi, card_upperTriIdx]

/-- The symplectic Lie algebra $\mathfrak{sp}(2n, \mathbb{R})$ as an $\mathbb{R}$-submodule of
$(2n) \times (2n)$ matrices, consisting of all matrices $X$ satisfying
$X^\top \Omega + \Omega X = 0$ for the standard symplectic form matrix
$\Omega = \begin{pmatrix} 0 & I \\ -I & 0 \end{pmatrix}$. -/
@[expose]
def symplecticLieSubmodule (n : ℕ) :
    Submodule ℝ (Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ) where
  carrier := {X | Xᵀ * Matrix.fromBlocks 0 1 (-1) 0 + Matrix.fromBlocks 0 1 (-1) 0 * X = 0}
  zero_mem' := by simp
  add_mem' {X Y} hX hY := by
    change (X + Y)ᵀ * _ + _ * (X + Y) = 0
    rw [Matrix.transpose_add, Matrix.add_mul, Matrix.mul_add, add_add_add_comm, hX, hY, add_zero]
  smul_mem' c {X} hX := by
    change (c • X)ᵀ * _ + _ * (c • X) = 0
    rw [Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, ← smul_add, hX, smul_zero]

theorem symplecticLieSubmodule_def (n : ℕ) :
    (symplecticLieSubmodule n : Set (Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ)) =
      {X | Xᵀ * Matrix.fromBlocks 0 1 (-1) 0 + Matrix.fromBlocks 0 1 (-1) 0 * X = 0} := rfl

@[simp, grind =]
theorem mem_symplecticLieSubmodule_iff {n : ℕ}
    {X : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ} :
    X ∈ symplecticLieSubmodule n ↔
      Xᵀ * Matrix.fromBlocks 0 1 (-1) 0 + Matrix.fromBlocks 0 1 (-1) 0 * X = 0 := Iff.rfl

/-- Equivalence between the $\Omega$-skew-symmetry condition $X^\top \Omega + \Omega X = 0$ and the
canonical `Matrix.J` condition $X^\top J + J X = 0$. -/
theorem mem_symplecticLieSubmodule_iff_J {n : ℕ}
    {X : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ} :
    X ∈ symplecticLieSubmodule n ↔
      Xᵀ * Matrix.J (Fin n) ℝ + Matrix.J (Fin n) ℝ * X = 0 := by
  have hJ : (Matrix.fromBlocks 0 1 (-1) 0 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ) =
      -Matrix.J (Fin n) ℝ := by
    simp [Matrix.J, Matrix.fromBlocks_neg]
  rw [mem_symplecticLieSubmodule_iff, hJ, Matrix.mul_neg, Matrix.neg_mul, ← neg_add, neg_eq_zero]

/-- Block characterization of elements in $\mathfrak{sp}(2n, \mathbb{R})$: a block matrix
$\begin{pmatrix} A & C \\ B & D \end{pmatrix}$ belongs to `symplecticLieSubmodule n` if and only if
$D = -A^\top$ and both off-diagonal blocks $B$ and $C$ are symmetric. -/
theorem fromBlocks_mem_symplecticLieSubmodule_iff {n : ℕ}
    {A B C D : Matrix (Fin n) (Fin n) ℝ} :
    Matrix.fromBlocks A C B D ∈ symplecticLieSubmodule n ↔
      D = -Aᵀ ∧ B.IsSymm ∧ C.IsSymm := by
  rw [mem_symplecticLieSubmodule_iff]
  simp only [Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply, Matrix.mul_zero,
    Matrix.mul_one, Matrix.mul_neg, zero_add, add_zero, Matrix.zero_mul, Matrix.one_mul,
    Matrix.neg_mul, Matrix.fromBlocks_add, ← Matrix.fromBlocks_zero, Matrix.fromBlocks_inj]
  constructor
  · rintro ⟨hB, hAD, _, hC⟩
    refine ⟨?_, ?_, ?_⟩
    · exact eq_neg_of_add_eq_zero_right hAD
    · exact neg_add_eq_zero.mp hB
    · exact eq_of_add_neg_eq_zero hC
  · rintro ⟨rfl, hB, hC⟩
    refine ⟨?_, by simp, by simp, ?_⟩
    · rw [hB.eq, neg_add_cancel]
    · rw [hC.eq, add_neg_cancel]

/-- Linear equivalence decomposing each element $\begin{pmatrix} A & C \\ B & -A^\top \end{pmatrix}$
of $\mathfrak{sp}(2n, \mathbb{R})$ into its unconstrained $(1, 1)$ block $A$ and its symmetric
off-diagonal blocks $B$ and $C$. -/
@[expose]
def symplecticLieSubmoduleEquiv (n : ℕ) :
    symplecticLieSubmodule n ≃ₗ[ℝ]
      Matrix (Fin n) (Fin n) ℝ × symmMatrixSubmodule n × symmMatrixSubmodule n where
  toFun X :=
    have hX : X.1.toBlocks₂₂ = -X.1.toBlocks₁₁ᵀ ∧
        X.1.toBlocks₂₁.IsSymm ∧ X.1.toBlocks₁₂.IsSymm :=
      fromBlocks_mem_symplecticLieSubmodule_iff.mp (X.1.fromBlocks_toBlocks.symm ▸ X.2)
    (X.1.toBlocks₁₁, ⟨X.1.toBlocks₂₁, hX.2.1⟩, ⟨X.1.toBlocks₁₂, hX.2.2⟩)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun p :=
    ⟨Matrix.fromBlocks p.1 p.2.2.1 p.2.1.1 (-p.1ᵀ),
      fromBlocks_mem_symplecticLieSubmodule_iff.mpr ⟨rfl, p.2.1.2, p.2.2.2⟩⟩
  left_inv X := by
    have hX : X.1.toBlocks₂₂ = -X.1.toBlocks₁₁ᵀ ∧
        X.1.toBlocks₂₁.IsSymm ∧ X.1.toBlocks₁₂.IsSymm :=
      fromBlocks_mem_symplecticLieSubmodule_iff.mp (X.1.fromBlocks_toBlocks.symm ▸ X.2)
    apply Subtype.ext
    simp only [← hX.1, Matrix.fromBlocks_toBlocks]
  right_inv p := by
    rcases p with ⟨A, B, C⟩
    ext <;> simp

theorem symplecticLieSubmoduleEquiv_def (n : ℕ) (X : symplecticLieSubmodule n) :
    symplecticLieSubmoduleEquiv n X =
      (X.1.toBlocks₁₁,
        ⟨X.1.toBlocks₂₁,
          (fromBlocks_mem_symplecticLieSubmodule_iff.mp
            (X.1.fromBlocks_toBlocks.symm ▸ X.2)).2.1⟩,
        ⟨X.1.toBlocks₁₂,
          (fromBlocks_mem_symplecticLieSubmodule_iff.mp
            (X.1.fromBlocks_toBlocks.symm ▸ X.2)).2.2⟩) := rfl

@[simp, grind =]
theorem symplecticLieSubmoduleEquiv_apply_fst {n : ℕ} (X : symplecticLieSubmodule n) :
    (symplecticLieSubmoduleEquiv n X).1 = X.1.toBlocks₁₁ := rfl

@[simp, grind =]
theorem symplecticLieSubmoduleEquiv_apply_snd_fst {n : ℕ} (X : symplecticLieSubmodule n) :
    (symplecticLieSubmoduleEquiv n X).2.1.1 = X.1.toBlocks₂₁ := rfl

@[simp, grind =]
theorem symplecticLieSubmoduleEquiv_apply_snd_snd {n : ℕ} (X : symplecticLieSubmodule n) :
    (symplecticLieSubmoduleEquiv n X).2.2.1 = X.1.toBlocks₁₂ := rfl

@[simp, grind =]
theorem symplecticLieSubmoduleEquiv_symm_apply {n : ℕ}
    (p : Matrix (Fin n) (Fin n) ℝ × symmMatrixSubmodule n × symmMatrixSubmodule n) :
    ((symplecticLieSubmoduleEquiv n).symm p).1 =
      Matrix.fromBlocks p.1 p.2.2.1 p.2.1.1 (-p.1ᵀ) := rfl

private lemma two_mul_symm_dof (n : ℕ) : 2 * (n * (n + 1) / 2) = n * (n + 1) := by
  rcases Nat.even_mul_succ_self n with ⟨k, hk⟩
  omega

/-- The symplectic Lie algebra $\mathfrak{sp}(2n, \mathbb{R})$ has real dimension $n(2n + 1)$. -/
theorem finrank_symplecticLieSubmodule (n : ℕ) :
    Module.finrank ℝ (symplecticLieSubmodule n) = n * (2 * n + 1) := by
  rw [LinearEquiv.finrank_eq (symplecticLieSubmoduleEquiv n), Module.finrank_prod,
    Module.finrank_prod, Module.finrank_matrix, Fintype.card_fin, Module.finrank_self, mul_one,
    finrank_symmMatrixSubmodule]
  have htwo := two_mul_symm_dof n
  have hring : n * n + n * (n + 1) = n * (2 * n + 1) := by ring
  omega

/-- Arithmetic degree-of-freedom gap: for $n > 1$, three symmetric $n \times n$ blocks carry
strictly fewer parameters than $\dim \mathrm{Sp}(2n, \mathbb{R}) = n(2n + 1)$. -/
theorem three_mul_symm_dof_lt_symplectic_dim {n : ℕ} (hn : 1 < n) :
    3 * (n * (n + 1) / 2) < n * (2 * n + 1) := by
  have htwo := two_mul_symm_dof n
  have hlt : 3 * (n * (n + 1)) < 2 * (n * (2 * n + 1)) := by nlinarith
  omega

/-- Dimension gap between three copies of the symmetric $n \times n$ matrix space and the
symplectic Lie algebra $\mathfrak{sp}(2n, \mathbb{R})$ whenever $n > 1$. -/
theorem three_mul_finrank_symmMatrix_lt_symplecticLie {n : ℕ} (hn : 1 < n) :
    3 * Module.finrank ℝ (symmMatrixSubmodule n) <
      Module.finrank ℝ (symplecticLieSubmodule n) := by
  rw [finrank_symmMatrixSubmodule, finrank_symplecticLieSubmodule]
  exact three_mul_symm_dof_lt_symplectic_dim hn

/-- Sharpness of the dimension inequality $n > 1$: at $n = 1$, three copies of $1 \times 1$
symmetric matrices have total dimension $3 = \dim \mathfrak{sp}(2, \mathbb{R})$. -/
theorem three_mul_finrank_symmMatrix_one_eq :
    3 * Module.finrank ℝ (symmMatrixSubmodule 1) =
      Module.finrank ℝ (symplecticLieSubmodule 1) := by
  rw [finrank_symmMatrixSubmodule, finrank_symplecticLieSubmodule]

end DegreesOfFreedom

/-! ### Linear shearing block matrices and sharp $< 4$ factor obstruction -/

section ShearingExpressivity

/-- Lower block-unitriangular shearing matrix $\begin{pmatrix} I & 0 \\ B & I \end{pmatrix}$
corresponding to a $q$-shearing Jacobian. -/
@[expose]
def lowerShearMatrix {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ :=
  Matrix.fromBlocks 1 0 B 1

/-- Upper block-unitriangular shearing matrix $\begin{pmatrix} I & C \\ 0 & I \end{pmatrix}$
corresponding to a $p$-shearing Jacobian. -/
@[expose]
def upperShearMatrix {n : ℕ} (C : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ :=
  Matrix.fromBlocks 1 C 0 1

theorem lowerShearMatrix_def {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ) :
    lowerShearMatrix B = Matrix.fromBlocks 1 0 B 1 := rfl

theorem upperShearMatrix_def {n : ℕ} (C : Matrix (Fin n) (Fin n) ℝ) :
    upperShearMatrix C = Matrix.fromBlocks 1 C 0 1 := rfl

@[simp, grind =]
theorem lowerShearMatrix_zero (n : ℕ) :
    lowerShearMatrix (0 : Matrix (Fin n) (Fin n) ℝ) = 1 := by
  simp [lowerShearMatrix, Matrix.fromBlocks_one]

@[simp, grind =]
theorem upperShearMatrix_zero (n : ℕ) :
    upperShearMatrix (0 : Matrix (Fin n) (Fin n) ℝ) = 1 := by
  simp [upperShearMatrix, Matrix.fromBlocks_one]

@[simp, grind =]
theorem lowerShearMatrix_mul {n : ℕ} (B₁ B₂ : Matrix (Fin n) (Fin n) ℝ) :
    lowerShearMatrix B₁ * lowerShearMatrix B₂ = lowerShearMatrix (B₁ + B₂) := by
  simp [lowerShearMatrix, Matrix.fromBlocks_multiply]

@[simp, grind =]
theorem upperShearMatrix_mul {n : ℕ} (C₁ C₂ : Matrix (Fin n) (Fin n) ℝ) :
    upperShearMatrix C₁ * upperShearMatrix C₂ = upperShearMatrix (C₁ + C₂) := by
  simp [upperShearMatrix, Matrix.fromBlocks_multiply, add_comm C₂ C₁]

@[simp, grind =]
theorem lowerShearMatrix_inv {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ) :
    (lowerShearMatrix B)⁻¹ = lowerShearMatrix (-B) := by
  refine Matrix.inv_eq_right_inv ?_
  rw [lowerShearMatrix_mul, add_neg_cancel, lowerShearMatrix_zero]

@[simp, grind =]
theorem upperShearMatrix_inv {n : ℕ} (C : Matrix (Fin n) (Fin n) ℝ) :
    (upperShearMatrix C)⁻¹ = upperShearMatrix (-C) := by
  refine Matrix.inv_eq_right_inv ?_
  rw [upperShearMatrix_mul, add_neg_cancel, upperShearMatrix_zero]

@[simp, grind =]
theorem lowerShearMatrix_inj {n : ℕ} {B₁ B₂ : Matrix (Fin n) (Fin n) ℝ} :
    lowerShearMatrix B₁ = lowerShearMatrix B₂ ↔ B₁ = B₂ := by
  simp [lowerShearMatrix, Matrix.fromBlocks_inj]

@[simp, grind =]
theorem upperShearMatrix_inj {n : ℕ} {C₁ C₂ : Matrix (Fin n) (Fin n) ℝ} :
    upperShearMatrix C₁ = upperShearMatrix C₂ ↔ C₁ = C₂ := by
  simp [upperShearMatrix, Matrix.fromBlocks_inj]

/-- A lower shearing block matrix $\begin{pmatrix} I & 0 \\ B & I \end{pmatrix}$ belongs to
$\mathrm{Sp}(2n, \mathbb{R})$ if and only if $B$ is symmetric. -/
@[simp, grind =]
theorem lowerShearMatrix_mem_symplecticGroup_iff {n : ℕ} {B : Matrix (Fin n) (Fin n) ℝ} :
    lowerShearMatrix B ∈ Matrix.symplecticGroup (Fin n) ℝ ↔ B.IsSymm := by
  rw [lowerShearMatrix, SymplecticGroup.fromBlocks_mem_iff]
  simp [Matrix.IsSymm, eq_comm]

/-- An upper shearing block matrix $\begin{pmatrix} I & C \\ 0 & I \end{pmatrix}$ belongs to
$\mathrm{Sp}(2n, \mathbb{R})$ if and only if $C$ is symmetric. -/
@[simp, grind =]
theorem upperShearMatrix_mem_symplecticGroup_iff {n : ℕ} {C : Matrix (Fin n) (Fin n) ℝ} :
    upperShearMatrix C ∈ Matrix.symplecticGroup (Fin n) ℝ ↔ C.IsSymm := by
  rw [upperShearMatrix, SymplecticGroup.fromBlocks_mem_iff]
  simp [Matrix.IsSymm]

/-- Predicate characterizing block-unitriangular shearing matrices of the form
$\begin{pmatrix} I & 0 \\ B & I \end{pmatrix}$ or $\begin{pmatrix} I & C \\ 0 & I \end{pmatrix}$
with arbitrary $n \times n$ off-diagonal block. -/
@[expose]
def IsUnitriangularShearBlock {n : ℕ}
    (M : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ) : Prop :=
  (∃ B, M = lowerShearMatrix B) ∨ (∃ C, M = upperShearMatrix C)

/-- Predicate characterizing symplectic linear shearing matrices of the form
$\begin{pmatrix} I & 0 \\ B & I \end{pmatrix}$ or $\begin{pmatrix} I & C \\ 0 & I \end{pmatrix}$
with symmetric $n \times n$ off-diagonal block. -/
@[expose]
def IsSymplecticShearMatrix {n : ℕ}
    (M : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ) : Prop :=
  (∃ B, B.IsSymm ∧ M = lowerShearMatrix B) ∨ (∃ C, C.IsSymm ∧ M = upperShearMatrix C)

theorem isUnitriangularShearBlock_def {n : ℕ}
    (M : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ) :
    IsUnitriangularShearBlock M =
      ((∃ B, M = lowerShearMatrix B) ∨ (∃ C, M = upperShearMatrix C)) := rfl

theorem isUnitriangularShearBlock_iff {n : ℕ}
    {M : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ} :
    IsUnitriangularShearBlock M ↔
      (∃ B, M = lowerShearMatrix B) ∨ (∃ C, M = upperShearMatrix C) := Iff.rfl

theorem isSymplecticShearMatrix_def {n : ℕ}
    (M : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ) :
    IsSymplecticShearMatrix M =
      ((∃ B, B.IsSymm ∧ M = lowerShearMatrix B) ∨
        (∃ C, C.IsSymm ∧ M = upperShearMatrix C)) := rfl

theorem isSymplecticShearMatrix_iff {n : ℕ}
    {M : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ} :
    IsSymplecticShearMatrix M ↔
      (∃ B, B.IsSymm ∧ M = lowerShearMatrix B) ∨
        (∃ C, C.IsSymm ∧ M = upperShearMatrix C) := Iff.rfl

@[simp]
theorem isUnitriangularShearBlock_lowerShearMatrix {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ) :
    IsUnitriangularShearBlock (lowerShearMatrix B) :=
  Or.inl ⟨B, rfl⟩

@[simp]
theorem isUnitriangularShearBlock_upperShearMatrix {n : ℕ} (C : Matrix (Fin n) (Fin n) ℝ) :
    IsUnitriangularShearBlock (upperShearMatrix C) :=
  Or.inr ⟨C, rfl⟩

@[simp]
theorem isUnitriangularShearBlock_one (n : ℕ) :
    IsUnitriangularShearBlock (1 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ) := by
  rw [← lowerShearMatrix_zero n]
  exact isUnitriangularShearBlock_lowerShearMatrix 0

@[simp, grind =]
theorem isSymplecticShearMatrix_lowerShearMatrix_iff {n : ℕ} {B : Matrix (Fin n) (Fin n) ℝ} :
    IsSymplecticShearMatrix (lowerShearMatrix B) ↔ B.IsSymm := by
  constructor
  · rintro (⟨B', hB', heq⟩ | ⟨C, _, heq⟩)
    · rwa [lowerShearMatrix_inj.mp heq]
    · simp only [lowerShearMatrix, upperShearMatrix, Matrix.fromBlocks_inj] at heq
      rw [heq.2.2.1]
      exact Matrix.isSymm_zero
  · exact fun hB ↦ Or.inl ⟨B, hB, rfl⟩

@[simp, grind =]
theorem isSymplecticShearMatrix_upperShearMatrix_iff {n : ℕ} {C : Matrix (Fin n) (Fin n) ℝ} :
    IsSymplecticShearMatrix (upperShearMatrix C) ↔ C.IsSymm := by
  constructor
  · rintro (⟨B, _, heq⟩ | ⟨C', hC', heq⟩)
    · simp only [lowerShearMatrix, upperShearMatrix, Matrix.fromBlocks_inj] at heq
      rw [heq.2.1]
      exact Matrix.isSymm_zero
    · rwa [upperShearMatrix_inj.mp heq]
  · exact fun hC ↦ Or.inr ⟨C, hC, rfl⟩

@[simp]
theorem isSymplecticShearMatrix_one (n : ℕ) :
    IsSymplecticShearMatrix (1 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ) := by
  rw [← lowerShearMatrix_zero n, isSymplecticShearMatrix_lowerShearMatrix_iff]
  exact Matrix.isSymm_zero

/-- Every symplectic shearing matrix is a unitriangular shearing block. -/
theorem IsSymplecticShearMatrix.isUnitriangularShearBlock {n : ℕ}
    {M : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ} (hM : IsSymplecticShearMatrix M) :
    IsUnitriangularShearBlock M := by
  rcases hM with ⟨B, _, rfl⟩ | ⟨C, _, rfl⟩
  · exact isUnitriangularShearBlock_lowerShearMatrix B
  · exact isUnitriangularShearBlock_upperShearMatrix C

/-- Every symplectic shearing matrix belongs to $\mathrm{Sp}(2n, \mathbb{R})$. -/
theorem IsSymplecticShearMatrix.mem_symplecticGroup {n : ℕ}
    {M : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ} (hM : IsSymplecticShearMatrix M) :
    M ∈ Matrix.symplecticGroup (Fin n) ℝ := by
  rcases hM with ⟨B, hB, rfl⟩ | ⟨C, hC, rfl⟩
  · exact lowerShearMatrix_mem_symplecticGroup_iff.mpr hB
  · exact upperShearMatrix_mem_symplecticGroup_iff.mpr hC

/-- A matrix is a symplectic shearing matrix if and only if it is a unitriangular shearing block
and lies in $\mathrm{Sp}(2n, \mathbb{R})$. -/
theorem isSymplecticShearMatrix_iff_mem_symplecticGroup {n : ℕ}
    {M : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ} :
    IsSymplecticShearMatrix M ↔
      IsUnitriangularShearBlock M ∧ M ∈ Matrix.symplecticGroup (Fin n) ℝ := by
  refine ⟨fun h ↦ ⟨h.isUnitriangularShearBlock, h.mem_symplecticGroup⟩, ?_⟩
  rintro ⟨⟨B, rfl⟩ | ⟨C, rfl⟩, hmem⟩
  · exact isSymplecticShearMatrix_lowerShearMatrix_iff.mpr
      (lowerShearMatrix_mem_symplecticGroup_iff.mp hmem)
  · exact isSymplecticShearMatrix_upperShearMatrix_iff.mpr
      (upperShearMatrix_mem_symplecticGroup_iff.mp hmem)

private lemma mul_two_shear_eq_lower_upper_lower {n : ℕ}
    {M₁ M₂ : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ}
    (h₁ : IsUnitriangularShearBlock M₁) (h₂ : IsUnitriangularShearBlock M₂) :
    ∃ B₁ C B₂, M₁ * M₂ = lowerShearMatrix B₂ * upperShearMatrix C * lowerShearMatrix B₁ := by
  rcases h₁ with ⟨B₂, rfl⟩ | ⟨C₂, rfl⟩ <;> rcases h₂ with ⟨B₁, rfl⟩ | ⟨C₁, rfl⟩
  · exact ⟨0, 0, B₂ + B₁, by simp⟩
  · exact ⟨0, C₁, B₂, by simp⟩
  · exact ⟨B₁, C₂, 0, by simp⟩
  · exact ⟨0, C₂ + C₁, 0, by simp⟩

private lemma mul_two_shear_eq_upper_lower_upper {n : ℕ}
    {M₁ M₂ : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ}
    (h₁ : IsUnitriangularShearBlock M₁) (h₂ : IsUnitriangularShearBlock M₂) :
    ∃ C₁ B C₂, M₁ * M₂ = upperShearMatrix C₂ * lowerShearMatrix B * upperShearMatrix C₁ := by
  rcases h₁ with ⟨B₂, rfl⟩ | ⟨C₂, rfl⟩ <;> rcases h₂ with ⟨B₁, rfl⟩ | ⟨C₁, rfl⟩
  · exact ⟨0, B₂ + B₁, 0, by simp⟩
  · exact ⟨C₁, B₂, 0, by simp⟩
  · exact ⟨0, B₁, C₂, by simp⟩
  · exact ⟨0, 0, C₂ + C₁, by simp⟩

/-- Three-factor canonical form: the product of any list of fewer than four unitriangular shearing
blocks reduces either to `lowerShearMatrix B₂ * upperShearMatrix C * lowerShearMatrix B₁` or to
`upperShearMatrix C₂ * lowerShearMatrix B * upperShearMatrix C₁` by merging adjacent blocks of the
same triangularity and padding with zero shears. -/
theorem exists_canonical_three_shear_prod_of_length_lt_four {n : ℕ}
    {L : List (Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ)} (hL : L.length < 4)
    (hB : ∀ M ∈ L, IsUnitriangularShearBlock M) :
    (∃ B₁ C B₂, L.prod = lowerShearMatrix B₂ * upperShearMatrix C * lowerShearMatrix B₁) ∨
      (∃ C₁ B C₂, L.prod = upperShearMatrix C₂ * lowerShearMatrix B * upperShearMatrix C₁) := by
  rcases L with _ | ⟨M₁, _ | ⟨M₂, _ | ⟨M₃, _ | ⟨M₄, rest⟩⟩⟩⟩
  · exact Or.inl ⟨0, 0, 0, by simp⟩
  · have h₁ := hB M₁ List.mem_cons_self
    simpa using Or.inl (mul_two_shear_eq_lower_upper_lower h₁ (isUnitriangularShearBlock_one n))
  · have h₁ := hB M₁ List.mem_cons_self
    have h₂ := hB M₂ (List.mem_cons_of_mem M₁ List.mem_cons_self)
    simpa using Or.inl (mul_two_shear_eq_lower_upper_lower h₁ h₂)
  · have h₁ := hB M₁ List.mem_cons_self
    have h₂ := hB M₂ (List.mem_cons_of_mem M₁ List.mem_cons_self)
    have h₃ := hB M₃ (List.mem_cons_of_mem M₁ (List.mem_cons_of_mem M₂ List.mem_cons_self))
    rcases h₁ with ⟨B₃, rfl⟩ | ⟨C₃, rfl⟩
    · obtain ⟨B₁, C, B₂, h23⟩ := mul_two_shear_eq_lower_upper_lower h₂ h₃
      refine Or.inl ⟨B₁, C, B₃ + B₂, ?_⟩
      simp [List.prod_cons, h23, ← Matrix.mul_assoc]
    · obtain ⟨C₁, B, C₂, h23⟩ := mul_two_shear_eq_upper_lower_upper h₂ h₃
      refine Or.inr ⟨C₁, B, C₃ + C₂, ?_⟩
      simp [List.prod_cons, h23, ← Matrix.mul_assoc]
  · simp only [List.length_cons] at hL
    omega

/-- Any block-diagonal matrix $\begin{pmatrix} D_1 & 0 \\ 0 & D_2 \end{pmatrix}$ expressible as a
product of fewer than four unitriangular shearing blocks must equal the identity matrix
($D_1 = I$ and $D_2 = I$). -/
theorem eq_one_of_prod_eq_fromBlocks_diag_of_length_lt_four {n : ℕ}
    {D₁ D₂ : Matrix (Fin n) (Fin n) ℝ}
    {L : List (Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ)} (hL : L.length < 4)
    (hB : ∀ M ∈ L, IsUnitriangularShearBlock M)
    (hprod : L.prod = Matrix.fromBlocks D₁ 0 0 D₂) :
    D₁ = 1 ∧ D₂ = 1 := by
  rcases exists_canonical_three_shear_prod_of_length_lt_four hL hB with
    ⟨B₁, C, B₂, hcan⟩ | ⟨C₁, B, C₂, hcan⟩
  · rw [hprod] at hcan
    simp only [lowerShearMatrix, upperShearMatrix, Matrix.fromBlocks_multiply, Matrix.one_mul,
      add_zero, Matrix.mul_zero, Matrix.mul_one, zero_add] at hcan
    obtain ⟨hD₁, hC, _, hD₂⟩ := Matrix.fromBlocks_inj.mp hcan.symm
    subst hC
    simp only [Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add] at hD₁ hD₂
    exact ⟨hD₁.symm, hD₂.symm⟩
  · rw [hprod] at hcan
    simp only [lowerShearMatrix, upperShearMatrix, Matrix.fromBlocks_multiply, Matrix.one_mul,
      add_zero, Matrix.mul_zero, Matrix.mul_one, zero_add] at hcan
    obtain ⟨hD₁, _, hB₀, hD₂⟩ := Matrix.fromBlocks_inj.mp hcan.symm
    subst hB₀
    simp only [Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add] at hD₁ hD₂
    exact ⟨hD₁.symm, hD₂.symm⟩

/-- Central inversion $-I_{2n}$ belongs to the symplectic group $\mathrm{Sp}(2n, \mathbb{R})$. -/
theorem neg_one_mem_symplecticGroup (n : ℕ) :
    (-1 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ) ∈ Matrix.symplecticGroup (Fin n) ℝ :=
  SymplecticGroup.neg_mem (Matrix.symplecticGroup (Fin n) ℝ).one_mem

/-- For $n \ge 1$, no product of fewer than four unitriangular shearing blocks equals $-I_{2n}$,
even without assuming symmetry of the off-diagonal blocks. -/
theorem list_prod_ne_neg_one_of_length_lt_four {n : ℕ} (hn : 0 < n)
    {L : List (Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ)} (hL : L.length < 4)
    (hB : ∀ M ∈ L, IsUnitriangularShearBlock M) :
    L.prod ≠ -1 := by
  intro hprod
  have hblk : (-1 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ) =
      Matrix.fromBlocks (-1) 0 0 (-1) := by
    rw [← Matrix.fromBlocks_one, Matrix.fromBlocks_neg, neg_zero]
  obtain ⟨h1, _⟩ :=
    eq_one_of_prod_eq_fromBlocks_diag_of_length_lt_four hL hB (hprod.trans hblk)
  let i₀ : Fin n := ⟨0, hn⟩
  have hentry := congr_fun (congr_fun h1 i₀) i₀
  simp only [Matrix.neg_apply, Matrix.one_apply_eq] at hentry
  norm_num at hentry

/-- For $n \ge 1$, no product of fewer than four symplectic shearing matrices equals $-I_{2n}$. -/
theorem list_prod_symplecticShear_ne_neg_one_of_length_lt_four {n : ℕ} (hn : 0 < n)
    {L : List (Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ)} (hL : L.length < 4)
    (hS : ∀ M ∈ L, IsSymplecticShearMatrix M) :
    L.prod ≠ -1 :=
  list_prod_ne_neg_one_of_length_lt_four hn hL fun M hM ↦ (hS M hM).isUnitriangularShearBlock

/-- For every $n \ge 1$, there exists a linear symplectomorphism in $\mathrm{Sp}(2n, \mathbb{R})$
that cannot be written as a product of fewer than four symplectic shearing matrices. -/
theorem exists_symplectic_not_prod_lt_four_shears {n : ℕ} (hn : 0 < n) :
    ∃ S ∈ Matrix.symplecticGroup (Fin n) ℝ,
      ∀ L : List (Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ),
        L.length < 4 → (∀ M ∈ L, IsSymplecticShearMatrix M) → L.prod ≠ S :=
  ⟨-1, neg_one_mem_symplecticGroup n,
    fun _ hL hS ↦ list_prod_symplecticShear_ne_neg_one_of_length_lt_four hn hL hS⟩

/-- No product of fewer than four unitriangular shearing blocks can represent a diagonal
coordinate-stretching matrix $\mathrm{diag}(k_1, \dots, k_n, 1/k_1, \dots, 1/k_n)$ whenever at
least one stretching factor satisfies $k_i \neq 1$. -/
theorem list_prod_ne_diagonal_stretch_of_length_lt_four {n : ℕ} {k : Fin n → ℝ}
    (hk : ∃ i, k i ≠ 1) {L : List (Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ)}
    (hL : L.length < 4) (hB : ∀ M ∈ L, IsUnitriangularShearBlock M) :
    L.prod ≠ Matrix.diagonal (Sum.elim k (fun i ↦ 1 / k i)) := by
  intro hprod
  rw [← Matrix.fromBlocks_diagonal] at hprod
  obtain ⟨h1, _⟩ := eq_one_of_prod_eq_fromBlocks_diag_of_length_lt_four hL hB hprod
  obtain ⟨i, hi⟩ := hk
  have hentry := congr_fun (congr_fun h1 i) i
  simp only [Matrix.diagonal_apply_eq, Matrix.one_apply_eq] at hentry
  exact hi hentry

/-- Sharpness at four factors: $-I_{2n}$ is the exact product of four alternating symplectic
shearing matrices. -/
theorem four_symplecticShearMatrices_prod_eq_neg_one (n : ℕ) :
    [lowerShearMatrix ((-2 : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ)),
      upperShearMatrix 1,
      lowerShearMatrix ((-2 : ℝ) • 1),
      upperShearMatrix 1].prod =
      (-1 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ) := by
  have htwo_sub :
      ((-2 : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ)) + 1 = -1 := by
    ext i j
    by_cases hij : i = j
    · subst hij
      simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply_eq, Matrix.neg_apply,
        smul_eq_mul]
      norm_num
    · simp [hij]
  have hpair :
      lowerShearMatrix ((-2 : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ)) * upperShearMatrix 1 =
        Matrix.fromBlocks 1 1 ((-2 : ℝ) • 1) (-1) := by
    simp only [lowerShearMatrix, upperShearMatrix, Matrix.fromBlocks_multiply,
      add_zero, Matrix.mul_zero, Matrix.mul_one, htwo_sub]
  have hsq :
      Matrix.fromBlocks (1 : Matrix (Fin n) (Fin n) ℝ) 1 ((-2 : ℝ) • 1) (-1) *
        Matrix.fromBlocks 1 1 ((-2 : ℝ) • 1) (-1) =
        (-1 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ) := by
    rw [Matrix.fromBlocks_multiply, ← Matrix.fromBlocks_one, Matrix.fromBlocks_neg, neg_zero]
    simp only [Matrix.one_mul, Matrix.mul_one, Matrix.neg_mul, Matrix.mul_neg, neg_neg,
      Matrix.fromBlocks_inj]
    refine ⟨?_, add_neg_cancel 1, add_neg_cancel _, htwo_sub⟩
    rw [add_comm]
    exact htwo_sub
  calc
    [lowerShearMatrix ((-2 : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ)),
        upperShearMatrix 1, lowerShearMatrix ((-2 : ℝ) • 1), upperShearMatrix 1].prod
      = (lowerShearMatrix ((-2 : ℝ) • 1) * upperShearMatrix 1) *
          (lowerShearMatrix ((-2 : ℝ) • 1) * upperShearMatrix 1) := by
        simp [List.prod_cons, Matrix.mul_assoc]
    _ = -1 := by rw [hpair, hsq]

/-- Every factor in the length-four decomposition of $-I_{2n}$ is a symplectic shearing matrix. -/
theorem forall_mem_four_symplecticShearMatrices_neg_one (n : ℕ) :
    ∀ M ∈ ([lowerShearMatrix ((-2 : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ)),
        upperShearMatrix 1,
        lowerShearMatrix ((-2 : ℝ) • 1),
        upperShearMatrix 1] : List (Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ)),
      IsSymplecticShearMatrix M := by
  intro M hM
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hM
  rcases hM with rfl | rfl | rfl | rfl <;> simp

/-- Four symplectic shearing matrices suffice to represent $-I_{2n}$ for every $n$. -/
theorem exists_four_symplecticShearMatrices_prod_eq_neg_one (n : ℕ) :
    ∃ L : List (Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ),
      L.length = 4 ∧ (∀ M ∈ L, IsSymplecticShearMatrix M) ∧ L.prod = -1 :=
  ⟨[lowerShearMatrix ((-2 : ℝ) • 1), upperShearMatrix 1,
      lowerShearMatrix ((-2 : ℝ) • 1), upperShearMatrix 1],
    rfl,
    forall_mem_four_symplecticShearMatrices_neg_one n,
    four_symplecticShearMatrices_prod_eq_neg_one n⟩

/-- Every symplectic coordinate-stretching matrix $\mathrm{diag}(k_1, \dots, k_n, 1/k_1, \dots,
1/k_n)$ with nonzero factors $k_i \neq 0$ is a product of four symplectic shearing matrices. -/
theorem exists_four_symplecticShearMatrices_prod_eq_diagonal_stretch {n : ℕ} {k : Fin n → ℝ}
    (hk : ∀ i, k i ≠ 0) :
    ∃ L : List (Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ),
      L.length = 4 ∧ (∀ M ∈ L, IsSymplecticShearMatrix M) ∧
        L.prod = Matrix.diagonal (Sum.elim k (fun i ↦ 1 / k i)) := by
  let B₂ : Matrix (Fin n) (Fin n) ℝ := Matrix.diagonal fun i ↦ 1 / k i - 1
  let B₁ : Matrix (Fin n) (Fin n) ℝ := Matrix.diagonal fun i ↦ k i - 1
  let C₁ : Matrix (Fin n) (Fin n) ℝ := Matrix.diagonal fun i ↦ -(1 / k i)
  refine ⟨[lowerShearMatrix B₂, upperShearMatrix 1, lowerShearMatrix B₁, upperShearMatrix C₁],
    rfl, ?_, ?_⟩
  · intro M hM
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hM
    rcases hM with rfl | rfl | rfl | rfl <;> simp [B₂, B₁, C₁]
  · simp only [List.prod_cons, List.prod_nil, mul_one, lowerShearMatrix, upperShearMatrix,
      Matrix.fromBlocks_multiply, Matrix.one_mul, Matrix.zero_mul, add_zero, Matrix.mul_zero,
      zero_add, ← Matrix.fromBlocks_diagonal, Matrix.fromBlocks_inj]
    have h1 : (1 : Matrix (Fin n) (Fin n) ℝ) + B₁ = Matrix.diagonal k := by
      rw [← Matrix.diagonal_one]
      ext i j
      by_cases hij : i = j <;> simp [B₁, hij]
    have h2 : C₁ + (B₁ * C₁ + 1) = 0 := by
      rw [← Matrix.diagonal_one, ← Matrix.diagonal_zero]
      ext i j
      by_cases hij : i = j
      · subst hij
        have hki := mul_one_div_cancel (hk i)
        simp only [B₁, C₁, Matrix.add_apply, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply_eq]
        linarith
      · simp [B₁, C₁, hij]
    refine ⟨h1, h2, ?_, ?_⟩
    · rw [h1]
      ext i j
      by_cases hij : i = j
      · subst hij
        have hki := one_div_mul_cancel (hk i)
        simp only [B₂, B₁, Matrix.add_apply, Matrix.diagonal_mul_diagonal,
          Matrix.diagonal_apply_eq, Matrix.zero_apply]
        linarith
      · simp [B₂, B₁, hij]
    · rw [h2, Matrix.mul_zero, zero_add, ← Matrix.diagonal_one]
      ext i j
      by_cases hij : i = j
      · subst hij
        have hki := mul_one_div_cancel (hk i)
        simp only [B₁, C₁, Matrix.add_apply, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply_eq]
        linarith
      · simp [B₁, C₁, hij]

end ShearingExpressivity

end Papers.arxiv_2407_00294
