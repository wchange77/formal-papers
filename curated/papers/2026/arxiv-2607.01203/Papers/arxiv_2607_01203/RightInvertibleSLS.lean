module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jeffrey Fang, Keyi Shen, Anutam Srinivasan,
   Glen Chou, "GPU-Parallel Linearization Error Bounds for Real-Time Robust Optimal Control of
   Nonlinear and Neural Network Dynamics", arXiv:2607.01203 (v1),
   https://arxiv.org/abs/2607.01203. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.GeneralizedInverse
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Block
public import Papers.arxiv_2607_01203.Basic

import Mathlib.Analysis.Matrix.Order
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Right-Invertible System Level Synthesis and Lifted Causal Equivalence

Formalization of Section 5.1 and Appendix C of
`arXiv:2607.01203v1`:
- Moore–Penrose right inverses `M^‡ = Mᵀ (M Mᵀ)⁻¹`, rectangular and square block-lower-triangular
  causality algebra, and block-diagonal right inverses.
- Lifted `(N + 1)`-block uncertain LTV dynamics `(1 - Z A) x - (Z B) u = Ē w` and System Level
  Constraints `(1 - Z A) Φx - (Z B) Φu = Ē` with `\bar{\mathbf{E}} = blk_diag(I_{nx}, Ē_0, ...,
  Ē_{N-1})`.
- Equivalence between causal state-feedback controllers `u = K x` and causal SLC solutions
  `(Φx, Φu)` factoring through `\bar{\mathbf{E}}`, controller gain recovery
  `K = (Φu Ē^‡)(Φx Ē^‡)⁻¹ = (Φu Ēᵀ)(Φx Ēᵀ)⁻¹`, repaired causal convolution propagation, and
  explicit counterexamples to literal `\eqref{eq:forward_prop_phi}` and non-factoring SLC maps.

## Main declarations

- `Papers.arxiv_2607_01203.rightInvMP`, `IsBlockLowerTriangular`, `getBlock`,
  `isUnit_and_inv_isBlockLowerTriangular_of_diag_eq_one`.
- `Papers.arxiv_2607_01203.blockDownShift`, `blkDiagA`, `blkDiagB`, `blkDiagE`,
  `blkDiagRightInv`, `rightInvMP_blkDiagE`.
- `Papers.arxiv_2607_01203.SatisfiesLTVDynamics`, `SatisfiesSLC`, `slsGainFromPhi`,
  `lem_right_invertible_closedLoop_to_slc`, `lem_right_invertible_slc_to_closedLoop`,
  `lem_right_invertible_forward_prop_repaired`.
- `Papers.arxiv_2607_01203.lem_right_invertible_literal_forward_prop_counterexample`,
  `Papers.arxiv_2607_01203.lem_right_invertible_nonfactoring_counterexample`.

## Source correspondence

From `arxiv.tex` (`arXiv:2607.01203v1`, Section 5.1 & Appendix C):
- `\label{eq:slc}` (`SatisfiesSLC`, `satisfiesLTVDynamics_iff_lifted_eq`).
- `\label{eq:controller_gains}` (`slsGainFromPhi`, `lem_right_invertible_closedLoop_to_slc`,
  `lem_right_invertible_slc_to_closedLoop`).
- `\label{lem:right_invertible}` (`lem_right_invertible_closedLoop_to_slc`,
  `lem_right_invertible_slc_to_closedLoop`, `lem_right_invertible_forward_prop_repaired`).
- `\label{eq:forward_prop_phi}` (`lem_right_invertible_forward_prop_repaired`,
  `lem_right_invertible_literal_forward_prop_counterexample`).

## Formalization Notes

1. In `\label{lem:right_invertible}` (App. C), `\bar{\mathbf{E}} = blk_diag(I_{nx}, Ē_0, ...,
   Ē_{n-1})` has `N + 1` blocks (with typo `n - 1` for `N - 1`), whereas `\eqref{eq:slc}` writes
   `I_{N nx}` and the proof uses `N`-block vectors; `\eqref{eq:controller_gains}` writes `E^‡` for
   `\bar{E}^‡` and `\eqref{eq:forward_prop_phi}` writes `Φx_{j+1,j} = Ē_j`. Formalized on the
   `(N + 1)`-block system (`Fin (N + 1)`), with causal block-lower-triangularity and
   factorization through `\bar{\mathbf{E}}` explicitly characterized for `u = K x`.
2. Forward propagation `\eqref{eq:forward_prop_phi}` in `\label{lem:right_invertible}` fails in
   general because `K = (Φu Ē^‡)(Φx Ē^‡)⁻¹` is block lower triangular rather than block diagonal;
   the valid identity is the causal convolution sum `(Φu Ē^‡)_{k,j} = ∑_{m=j}^k K_{k,m}
   (Φx Ē^‡)_{m,j}` (reducing to `K_{k,k} (Φx Ē^‡)_{k,j}` when `K` is block diagonal).
-/

public section

namespace Papers.arxiv_2607_01203

open scoped Matrix

/-! ### 1. Right-invertible matrices, `A^‡`, and block-lower-triangular algebra -/

section RightInverseAndBlockAlgebra

/-- Minimum-norm Moore–Penrose right inverse `M^‡ := Mᵀ * (M * Mᵀ)⁻¹`. -/
noncomputable def rightInvMP {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n]
    (M : Matrix m n ℝ) : Matrix n m ℝ :=
  Mᵀ * (M * Mᵀ)⁻¹

/-- Definitional formula for `rightInvMP`. -/
theorem rightInvMP_def {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n]
    (M : Matrix m n ℝ) : rightInvMP M = Mᵀ * (M * Mᵀ)⁻¹ := by rw [rightInvMP]

private lemma vecMul_injective_of_exists_rightInv {m n : Type*} [Fintype m]
    [DecidableEq m] [Fintype n] {M : Matrix m n ℝ} (hR : ∃ R : Matrix n m ℝ, M * R = 1) :
    Function.Injective M.vecMul := by
  obtain ⟨R, hMR⟩ := hR
  exact fun _ _ hxy ↦ by
    simpa only [Matrix.vecMul_vecMul, hMR, Matrix.vecMul_one] using congrArg (· ᵥ* R) hxy

/-- If `M` admits a right inverse `M * R = 1`, then `M * Mᵀ` is positive definite. -/
theorem posDef_mul_transpose_of_exists_rightInv {m n : Type*} [Finite m] [DecidableEq m]
    [Fintype n] {M : Matrix m n ℝ} (hR : ∃ R : Matrix n m ℝ, M * R = 1) :
    (M * Mᵀ).PosDef := by
  have := Fintype.ofFinite m
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
    Matrix.PosDef.mul_conjTranspose_self M (vecMul_injective_of_exists_rightInv hR)

/-- If `M` admits a right inverse, then `M * rightInvMP M = 1`. -/
theorem mul_rightInvMP_of_exists_rightInv {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] {M : Matrix m n ℝ} (hR : ∃ R : Matrix n m ℝ, M * R = 1) :
    M * rightInvMP M = 1 := by
  have hdet : IsUnit (M * Mᵀ).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (posDef_mul_transpose_of_exists_rightInv hR).isUnit
  rw [rightInvMP_def, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hdet]

/-- When `M` has a right inverse, `rightInvMP M` coincides with `M.pinv`. -/
theorem rightInvMP_eq_pinv {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n]
    {M : Matrix m n ℝ} (hR : ∃ R : Matrix n m ℝ, M * R = 1) :
    rightInvMP M = M.pinv := by
  rw [Matrix.pinv_eq_of_vecMul_injective (vecMul_injective_of_exists_rightInv hR),
    Matrix.conjTranspose_eq_transpose_of_trivial, rightInvMP_def]

/-- Rectangular block-lower-triangularity: blocks with `i < j` vanish. -/
def IsBlockLowerTriangular {o : Type*} [LT o] {α β : o → Type*}
    (M : Matrix (Σ i, α i) (Σ j, β j) ℝ) : Prop :=
  ∀ ⦃i j : o⦄ (a : α i) (b : β j), i < j → M ⟨i, a⟩ ⟨j, b⟩ = 0

/-- Characterization of `IsBlockLowerTriangular`. -/
@[simp, grind =]
lemma isBlockLowerTriangular_iff {o : Type*} [LT o] {α β : o → Type*}
    {M : Matrix (Σ i, α i) (Σ j, β j) ℝ} :
    IsBlockLowerTriangular M ↔ ∀ ⦃i j : o⦄ (a : α i) (b : β j), i < j → M ⟨i, a⟩ ⟨j, b⟩ = 0 := by
  rw [IsBlockLowerTriangular]

/-- Extract the `(i, j)` block of a partitioned matrix. -/
def getBlock {o : Type*} {α β : o → Type*} (M : Matrix (Σ i, α i) (Σ j, β j) ℝ)
    (i j : o) : Matrix (α i) (β j) ℝ :=
  Matrix.of fun a b ↦ M ⟨i, a⟩ ⟨j, b⟩

/-- Entrywise evaluation of `getBlock`. -/
@[simp, grind =]
lemma getBlock_apply {o : Type*} {α β : o → Type*} (M : Matrix (Σ i, α i) (Σ j, β j) ℝ)
    (i j : o) (a : α i) (b : β j) :
    getBlock M i j a b = M ⟨i, a⟩ ⟨j, b⟩ := by rw [getBlock]; rfl

/-- The identity matrix is block lower triangular. -/
theorem isBlockLowerTriangular_one {o : Type*} [Preorder o] {α : o → Type*}
    [DecidableEq o] [∀ i, DecidableEq (α i)] :
    IsBlockLowerTriangular (1 : Matrix (Σ i, α i) (Σ j, α j) ℝ) := by
  rw [isBlockLowerTriangular_iff]
  exact fun _ _ _ _ hij ↦ Matrix.one_apply_ne (by rintro ⟨⟩; exact lt_irrefl _ hij)

/-- Difference of block-lower-triangular matrices is block lower triangular. -/
theorem IsBlockLowerTriangular.sub {o : Type*} [LT o] {α β : o → Type*}
    {M N : Matrix (Σ i, α i) (Σ j, β j) ℝ}
    (hM : IsBlockLowerTriangular M) (hN : IsBlockLowerTriangular N) :
    IsBlockLowerTriangular (M - N) := by
  rw [isBlockLowerTriangular_iff] at hM hN ⊢
  exact fun _ _ a b hij ↦ by simp [hM a b hij, hN a b hij]

/-- Sum of block-lower-triangular matrices is block lower triangular. -/
theorem IsBlockLowerTriangular.add {o : Type*} [LT o] {α β : o → Type*}
    {M N : Matrix (Σ i, α i) (Σ j, β j) ℝ}
    (hM : IsBlockLowerTriangular M) (hN : IsBlockLowerTriangular N) :
    IsBlockLowerTriangular (M + N) := by
  rw [isBlockLowerTriangular_iff] at hM hN ⊢
  exact fun _ _ a b hij ↦ by simp [hM a b hij, hN a b hij]

/-- Product of block-lower-triangular matrices is block lower triangular. -/
theorem IsBlockLowerTriangular.mul {o : Type*} [LinearOrder o] [Fintype o]
    {α β γ : o → Type*} [∀ i, Fintype (β i)]
    {M : Matrix (Σ i, α i) (Σ j, β j) ℝ} {N : Matrix (Σ j, β j) (Σ k, γ k) ℝ}
    (hM : IsBlockLowerTriangular M) (hN : IsBlockLowerTriangular N) :
    IsBlockLowerTriangular (M * N) := by
  rw [isBlockLowerTriangular_iff] at hM hN ⊢
  intro i k a c hik
  rw [Matrix.mul_apply, ← Finset.univ_sigma_univ, Finset.sum_sigma]
  refine Finset.sum_eq_zero fun m _ ↦ Finset.sum_eq_zero fun b _ ↦ ?_
  by_cases him : i < m
  · rw [hM a b him, zero_mul]
  · rw [hN b c (lt_of_le_of_lt (not_lt.mp him) hik), mul_zero]

/-- Every `Matrix.blockDiagonal'` matrix is block lower triangular. -/
theorem isBlockLowerTriangular_blockDiagonal' {o : Type*} [Preorder o] [DecidableEq o]
    {α β : o → Type*} (D : ∀ i, Matrix (α i) (β i) ℝ) :
    IsBlockLowerTriangular (Matrix.blockDiagonal' D) := by
  rw [isBlockLowerTriangular_iff]
  exact fun _ _ a b hij ↦ Matrix.blockDiagonal'_apply_ne D a b (ne_of_lt hij)

/-- Product of `blockDiagonal'` by any matrix acts row-block-wise. -/
theorem getBlock_blockDiagonal'_mul {o : Type*} [Fintype o] [DecidableEq o]
    {α β γ : o → Type*} [∀ i, Fintype (β i)]
    (D : ∀ i, Matrix (α i) (β i) ℝ) (M : Matrix (Σ i, β i) (Σ k, γ k) ℝ) (i k : o) :
    getBlock (Matrix.blockDiagonal' D * M) i k = D i * getBlock M i k := by
  ext a c; simp only [getBlock_apply, Matrix.mul_apply, ← Finset.univ_sigma_univ, Finset.sum_sigma]
  rw [Finset.sum_eq_single i]
  · exact Finset.sum_congr rfl fun b _ ↦ by rw [Matrix.blockDiagonal'_apply_eq]
  · exact fun m _ hm ↦ Finset.sum_eq_zero fun b _ ↦ by
      rw [Matrix.blockDiagonal'_apply_ne D a b hm.symm, zero_mul]
  · exact fun hi ↦ absurd (Finset.mem_univ i) hi

/-- Product of any matrix by `blockDiagonal'` acts column-block-wise. -/
theorem getBlock_mul_blockDiagonal' {o : Type*} [Fintype o] [DecidableEq o]
    {α β γ : o → Type*} [∀ i, Fintype (β i)]
    (M : Matrix (Σ i, α i) (Σ j, β j) ℝ) (D : ∀ j, Matrix (β j) (γ j) ℝ) (i j : o) :
    getBlock (M * Matrix.blockDiagonal' D) i j = getBlock M i j * D j := by
  ext a c; simp only [getBlock_apply, Matrix.mul_apply, ← Finset.univ_sigma_univ, Finset.sum_sigma]
  rw [Finset.sum_eq_single j]
  · exact Finset.sum_congr rfl fun b _ ↦ by rw [Matrix.blockDiagonal'_apply_eq]
  · exact fun m _ hm ↦ Finset.sum_eq_zero fun b _ ↦ by
      rw [Matrix.blockDiagonal'_apply_ne D b c hm, mul_zero]
  · exact fun hj ↦ absurd (Finset.mem_univ j) hj

/-- Equivalence between `IsBlockLowerTriangular` and `Matrix.BlockTriangular` on the dual order. -/
theorem isBlockLowerTriangular_iff_blockTriangular {o : Type*} [LT o] {α : o → Type*}
    (M : Matrix (Σ i, α i) (Σ j, α j) ℝ) :
    IsBlockLowerTriangular M ↔ M.BlockTriangular (OrderDual.toDual ∘ Sigma.fst) := by
  rw [isBlockLowerTriangular_iff]
  exact ⟨fun h ⟨_, a⟩ ⟨_, b⟩ hij ↦ h a b hij, fun h _ _ a b hij ↦ h hij⟩

/-- Every square block-lower-triangular matrix with `1` on diagonal blocks has determinant `1`,
is a unit, and has a block-lower-triangular inverse. -/
theorem isUnit_and_inv_isBlockLowerTriangular_of_diag_eq_one {o : Type*} [LinearOrder o]
    [Fintype o] [DecidableEq o] {α : o → Type*} [∀ i, Fintype (α i)]
    [∀ i, DecidableEq (α i)] {X : Matrix (Σ i, α i) (Σ j, α j) ℝ}
    (hX : IsBlockLowerTriangular X) (hdiag : ∀ i, getBlock X i i = 1) :
    X.det = 1 ∧ IsUnit X ∧ IsBlockLowerTriangular X⁻¹ := by
  have hBT : X.BlockTriangular (OrderDual.toDual ∘ Sigma.fst) :=
    (isBlockLowerTriangular_iff_blockTriangular X).mp hX
  have hdet : X.det = 1 := by
    rw [Matrix.BlockTriangular.det_fintype hBT]
    refine Finset.prod_eq_one fun d _ ↦ ?_
    let e : α (OrderDual.ofDual d) ≃ { x : Σ i, α i // (OrderDual.toDual ∘ Sigma.fst) x = d } :=
      { toFun := fun x ↦ ⟨⟨OrderDual.ofDual d, x⟩, rfl⟩
        invFun := fun x ↦ cast (congrArg α (congrArg OrderDual.ofDual x.2)) x.1.2
        left_inv := fun _ ↦ rfl
        right_inv := fun ⟨⟨i, a⟩, hi⟩ ↦ by cases hi; rfl }
    have heq : X.toSquareBlock (OrderDual.toDual ∘ Sigma.fst) d =
        Matrix.reindex e e (1 : Matrix (α (OrderDual.ofDual d)) (α (OrderDual.ofDual d)) ℝ) := by
      ext ⟨⟨i, a⟩, hi⟩ ⟨⟨j, b⟩, hj⟩; cases hi; cases hj
      exact congrFun (congrFun (hdiag i) a) b
    rw [heq, Matrix.det_reindex_self]; exact Matrix.det_one
  have hunit : IsUnit X := (Matrix.isUnit_iff_isUnit_det X).mpr (by rw [hdet]; exact isUnit_one)
  have hinv_inst : Invertible X := hunit.invertible
  exact ⟨hdet, hunit, (isBlockLowerTriangular_iff_blockTriangular X⁻¹).mpr
    (Matrix.blockTriangular_inv_of_blockTriangular hBT)⟩

/-- Inverse of an invertible `Matrix.blockDiagonal'` matrix is `Matrix.blockDiagonal'` of block
inverses. -/
theorem blockDiagonal'_inv_of_isUnit {o : Type*} [Fintype o] [DecidableEq o]
    {α : o → Type*} [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)]
    (D : ∀ i, Matrix (α i) (α i) ℝ) (hD : ∀ i, IsUnit (D i)) :
    IsUnit (Matrix.blockDiagonal' D) ∧
      (Matrix.blockDiagonal' D)⁻¹ = Matrix.blockDiagonal' (fun i ↦ (D i)⁻¹) := by
  have hmul : Matrix.blockDiagonal' D * Matrix.blockDiagonal' (fun i ↦ (D i)⁻¹) = 1 := by
    rw [← Matrix.blockDiagonal'_mul, show (fun i ↦ D i * (D i)⁻¹) = (1 : ∀ i, Matrix (α i) (α i) ℝ)
      from funext fun i ↦ Matrix.mul_nonsing_inv (D i) ((Matrix.isUnit_iff_isUnit_det _).mp (hD i)),
      Matrix.blockDiagonal'_one]
  exact ⟨(Matrix.isUnit_iff_isUnit_det _).mpr (IsUnit.of_mul_eq_one _ (by
      rw [← Matrix.det_mul, hmul, Matrix.det_one])), Matrix.inv_eq_right_inv hmul⟩

end RightInverseAndBlockAlgebra

/-! ### 2. Lifted `(N + 1)`-block SLS system, controller gains, and counterexamples -/

section LiftedSLS

/-- Dimension of block `i : Fin (N + 1)` in `\bar{\mathbf{E}} = blk_diag(I_{nx}, Ē_0, ...,
Ē_{N-1})`. -/
@[expose] def liftedDistDim {N : ℕ} (nx : ℕ) (nwStage : Fin N → ℕ) (i : Fin (N + 1)) : ℕ :=
  match i with
  | ⟨0, _⟩ => nx
  | ⟨k + 1, hk⟩ => nwStage ⟨k, Nat.lt_of_succ_lt_succ hk⟩

/-- Partitioned index type for lifted states `[x_0, ..., x_N]`. -/
abbrev StateIdx (N nx : ℕ) : Type := Σ _ : Fin (N + 1), Fin nx

/-- Partitioned index type for lifted inputs `[u_0, ..., u_N]`. -/
abbrev InputIdx (N nu : ℕ) : Type := Σ _ : Fin (N + 1), Fin nu

/-- Partitioned index type for lifted disturbances `[w_{-1}, w_0, ..., w_{N-1}]`. -/
abbrev DistIdx {N : ℕ} (nx : ℕ) (nwStage : Fin N → ℕ) : Type :=
  Σ i : Fin (N + 1), Fin (liftedDistDim nx nwStage i)

/-- Lifted block down-shift operator `Z` on `Fin (N + 1)` blocks of size `d`. -/
def blockDownShift (N d : ℕ) :
    Matrix (Σ _ : Fin (N + 1), Fin d) (Σ _ : Fin (N + 1), Fin d) ℝ :=
  Matrix.of fun ⟨i, a⟩ ⟨j, b⟩ ↦ if i.1 = j.1 + 1 ∧ a = b then 1 else 0

/-- Entrywise evaluation of `blockDownShift`. -/
@[simp, grind =]
lemma blockDownShift_apply (N d : ℕ) (i j : Fin (N + 1)) (a b : Fin d) :
    blockDownShift N d ⟨i, a⟩ ⟨j, b⟩ = if i.1 = j.1 + 1 ∧ a = b then 1 else 0 := by
  rw [blockDownShift]; rfl

/-- `blockDownShift` is strictly block lower triangular. -/
theorem blockDownShift_strictly_lower (N d : ℕ) {α : Fin (N + 1) → Type*}
    (M : Matrix (Σ _ : Fin (N + 1), Fin d) (Σ j, α j) ℝ)
    (hM : IsBlockLowerTriangular M) (i j : Fin (N + 1)) (hij : i ≤ j) (a : Fin d) (b : α j) :
    (blockDownShift N d * M) ⟨i, a⟩ ⟨j, b⟩ = 0 := by
  rw [isBlockLowerTriangular_iff] at hM
  rw [Matrix.mul_apply, ← Finset.univ_sigma_univ, Finset.sum_sigma]
  refine Finset.sum_eq_zero fun m _ ↦ Finset.sum_eq_zero fun c _ ↦ ?_
  rw [blockDownShift_apply]; split_ifs with h
  · rw [hM c b (by omega), mul_zero]
  · rw [zero_mul]

/-- Multiplication by `blockDownShift` shifts block rows down by one step. -/
theorem getBlock_blockDownShift_mul {N d : ℕ} {α : Fin (N + 1) → Type*}
    (M : Matrix (Σ _ : Fin (N + 1), Fin d) (Σ j, α j) ℝ) :
    (∀ j, getBlock (blockDownShift N d * M) 0 j = 0) ∧
      (∀ (k : Fin N) (j : Fin (N + 1)),
        getBlock (blockDownShift N d * M) k.succ j = getBlock M k.castSucc j) := by
  refine ⟨fun j ↦ ?_, fun k j ↦ ?_⟩ <;> ext a b <;>
    rw [getBlock_apply, Matrix.mul_apply, ← Finset.univ_sigma_univ, Finset.sum_sigma]
  · simp [blockDownShift_apply]
  · rw [getBlock_apply, Finset.sum_eq_single k.castSucc]
    · rw [Finset.sum_eq_single a]
      · simp [blockDownShift_apply]
      · exact fun c _ hca ↦ by simp [blockDownShift_apply, hca.symm]
      · exact fun ha ↦ absurd (Finset.mem_univ a) ha
    · exact fun m _ hm ↦ Finset.sum_eq_zero fun c _ ↦ by
        have hm1 : k.succ.1 ≠ m.1 + 1 := fun heq ↦
          hm (Fin.ext (by simpa [Fin.val_succ, Fin.val_castSucc] using heq.symm))
        rw [blockDownShift_apply, ite_eq_right_iff.mpr (fun h ↦ absurd h.1 hm1), zero_mul]
    · exact fun hk ↦ absurd (Finset.mem_univ k.castSucc) hk

/-- `blockDownShift` preserves `IsBlockLowerTriangular` on the left. -/
theorem isBlockLowerTriangular_blockDownShift_mul {N d : ℕ} {α : Fin (N + 1) → Type*}
    {M : Matrix (Σ _ : Fin (N + 1), Fin d) (Σ j, α j) ℝ} (hM : IsBlockLowerTriangular M) :
    IsBlockLowerTriangular (blockDownShift N d * M) := by
  rw [isBlockLowerTriangular_iff]
  exact fun i j a b hij ↦ blockDownShift_strictly_lower N d M hM i j hij.le a b

/-- Block-diagonal state transition matrix `A = blk_diag(A_0, ..., A_{N-1}, 0)`. -/
def blkDiagA {N nx : ℕ} (A : Fin N → Matrix (Fin nx) (Fin nx) ℝ) :
    Matrix (StateIdx N nx) (StateIdx N nx) ℝ :=
  Matrix.blockDiagonal' (Fin.snoc A 0)

/-- Definitional expansion of `blkDiagA`. -/
theorem blkDiagA_def {N nx : ℕ} (A : Fin N → Matrix (Fin nx) (Fin nx) ℝ) :
    blkDiagA A = Matrix.blockDiagonal' (Fin.snoc A 0) := by rw [blkDiagA]

private lemma getBlock_blkDiagA_mul {N nx : ℕ} {α : Fin (N + 1) → Type*}
    (A : Fin N → Matrix (Fin nx) (Fin nx) ℝ)
    (M : Matrix (StateIdx N nx) (Σ j, α j) ℝ) (k : Fin N) (j : Fin (N + 1)) :
    getBlock (blkDiagA A * M) k.castSucc j = A k * getBlock M k.castSucc j := by
  rw [blkDiagA_def, getBlock_blockDiagonal'_mul, Fin.snoc_castSucc]

/-- Block-diagonal input matrix `B = blk_diag(B_0, ..., B_{N-1}, 0)`. -/
def blkDiagB {N nx nu : ℕ} (B : Fin N → Matrix (Fin nx) (Fin nu) ℝ) :
    Matrix (StateIdx N nx) (InputIdx N nu) ℝ :=
  Matrix.blockDiagonal' (Fin.snoc B 0)

/-- Definitional expansion of `blkDiagB`. -/
theorem blkDiagB_def {N nx nu : ℕ} (B : Fin N → Matrix (Fin nx) (Fin nu) ℝ) :
    blkDiagB B = Matrix.blockDiagonal' (Fin.snoc B 0) := by rw [blkDiagB]

private lemma getBlock_blkDiagB_mul {N nx nu : ℕ} {α : Fin (N + 1) → Type*}
    (B : Fin N → Matrix (Fin nx) (Fin nu) ℝ)
    (M : Matrix (InputIdx N nu) (Σ j, α j) ℝ) (k : Fin N) (j : Fin (N + 1)) :
    getBlock (blkDiagB B * M) k.castSucc j = B k * getBlock M k.castSucc j := by
  rw [blkDiagB_def, getBlock_blockDiagonal'_mul, Fin.snoc_castSucc]

/-- Lifted disturbance scaling matrix `\bar{\mathbf{E}} = blk_diag(I_{nx}, Ē_0, ..., Ē_{N-1})`. -/
def blkDiagE {N nx : ℕ} {nwStage : Fin N → ℕ}
    (Ebar : ∀ j : Fin N, Matrix (Fin nx) (Fin (nwStage j)) ℝ) :
    Matrix (StateIdx N nx) (DistIdx nx nwStage) ℝ :=
  Matrix.blockDiagonal' fun i : Fin (N + 1) ↦
    match i with
    | ⟨0, _⟩ => (1 : Matrix (Fin nx) (Fin nx) ℝ)
    | ⟨k + 1, hk⟩ => Ebar ⟨k, Nat.lt_of_succ_lt_succ hk⟩

/-- Definitional expansion of `blkDiagE`. -/
theorem blkDiagE_def {N nx : ℕ} {nwStage : Fin N → ℕ}
    (Ebar : ∀ j : Fin N, Matrix (Fin nx) (Fin (nwStage j)) ℝ) :
    blkDiagE Ebar = Matrix.blockDiagonal' fun i : Fin (N + 1) ↦
      match i with
      | ⟨0, _⟩ => (1 : Matrix (Fin nx) (Fin nx) ℝ)
      | ⟨k + 1, hk⟩ => Ebar ⟨k, Nat.lt_of_succ_lt_succ hk⟩ := by rw [blkDiagE]

/-- Block-diagonal right inverse `\bar{\mathbf{E}}^\ddagger = blk_diag(I_{nx}, Ē_0^‡, ...,
Ē_{N-1}^‡)`. -/
noncomputable def blkDiagRightInv {N nx : ℕ} {nwStage : Fin N → ℕ}
    (Ebar : ∀ j : Fin N, Matrix (Fin nx) (Fin (nwStage j)) ℝ) :
    Matrix (DistIdx nx nwStage) (StateIdx N nx) ℝ :=
  Matrix.blockDiagonal' fun i : Fin (N + 1) ↦
    match i with
    | ⟨0, _⟩ => (1 : Matrix (Fin nx) (Fin nx) ℝ)
    | ⟨k + 1, hk⟩ => rightInvMP (Ebar ⟨k, Nat.lt_of_succ_lt_succ hk⟩)

/-- Definitional expansion of `blkDiagRightInv`. -/
theorem blkDiagRightInv_def {N nx : ℕ} {nwStage : Fin N → ℕ}
    (Ebar : ∀ j : Fin N, Matrix (Fin nx) (Fin (nwStage j)) ℝ) :
    blkDiagRightInv Ebar = Matrix.blockDiagonal' fun i : Fin (N + 1) ↦
      match i with
      | ⟨0, _⟩ => (1 : Matrix (Fin nx) (Fin nx) ℝ)
      | ⟨k + 1, hk⟩ => rightInvMP (Ebar ⟨k, Nat.lt_of_succ_lt_succ hk⟩) := by
  rw [blkDiagRightInv]

/-- `rightInvMP (blkDiagE Ebar)` coincides with `blkDiagRightInv Ebar` and satisfies
`blkDiagE Ebar * blkDiagRightInv Ebar = 1`. -/
theorem rightInvMP_blkDiagE {N nx : ℕ} {nwStage : Fin N → ℕ}
    (Ebar : ∀ j : Fin N, Matrix (Fin nx) (Fin (nwStage j)) ℝ)
    (hE : ∀ j : Fin N, ∃ R : Matrix (Fin (nwStage j)) (Fin nx) ℝ, Ebar j * R = 1) :
    rightInvMP (blkDiagE Ebar) = blkDiagRightInv Ebar ∧
      blkDiagE Ebar * blkDiagRightInv Ebar = 1 ∧
      IsUnit (blkDiagE Ebar * (blkDiagE Ebar)ᵀ) := by
  let Eblk : ∀ i : Fin (N + 1), Matrix (Fin nx) (Fin (liftedDistDim nx nwStage i)) ℝ :=
    fun i ↦ match i with
      | ⟨0, _⟩ => (1 : Matrix (Fin nx) (Fin nx) ℝ)
      | ⟨k + 1, hk⟩ => Ebar ⟨k, Nat.lt_of_succ_lt_succ hk⟩
  let Rblk : ∀ i : Fin (N + 1), Matrix (Fin (liftedDistDim nx nwStage i)) (Fin nx) ℝ :=
    fun i ↦ match i with
      | ⟨0, _⟩ => (1 : Matrix (Fin nx) (Fin nx) ℝ)
      | ⟨k + 1, hk⟩ => rightInvMP (Ebar ⟨k, Nat.lt_of_succ_lt_succ hk⟩)
  let Gblk : Fin (N + 1) → Matrix (Fin nx) (Fin nx) ℝ := fun i ↦ Eblk i * (Eblk i)ᵀ
  have hunit_blk : ∀ i : Fin (N + 1), IsUnit (Gblk i) := by
    rintro ⟨_ | k, hk⟩
    · change IsUnit ((1 : Matrix (Fin nx) (Fin nx) ℝ) * (1 : Matrix (Fin nx) (Fin nx) ℝ)ᵀ)
      rw [Matrix.transpose_one, Matrix.mul_one]; exact isUnit_one
    · exact (posDef_mul_transpose_of_exists_rightInv (hE ⟨k, Nat.lt_of_succ_lt_succ hk⟩)).isUnit
  have hEEt : blkDiagE Ebar * (blkDiagE Ebar)ᵀ = Matrix.blockDiagonal' Gblk := by
    rw [blkDiagE_def]; change Matrix.blockDiagonal' Eblk * (Matrix.blockDiagonal' Eblk)ᵀ = _
    rw [Matrix.blockDiagonal'_transpose, ← Matrix.blockDiagonal'_mul]
  obtain ⟨hunit, hinv⟩ := blockDiagonal'_inv_of_isUnit Gblk hunit_blk
  refine ⟨?_, ?_, hEEt ▸ hunit⟩
  · rw [rightInvMP_def, hEEt, hinv, blkDiagE_def, blkDiagRightInv_def]
    change (Matrix.blockDiagonal' Eblk)ᵀ * Matrix.blockDiagonal' (fun i ↦ (Gblk i)⁻¹) =
      Matrix.blockDiagonal' Rblk
    rw [Matrix.blockDiagonal'_transpose, ← Matrix.blockDiagonal'_mul]
    congr 1; funext x; rcases x with ⟨_ | k, hk⟩
    · change (1 : Matrix (Fin nx) (Fin nx) ℝ)ᵀ *
        ((1 : Matrix (Fin nx) (Fin nx) ℝ) * (1 : Matrix (Fin nx) (Fin nx) ℝ)ᵀ)⁻¹ = 1
      rw [Matrix.transpose_one, Matrix.mul_one, Matrix.inv_eq_right_inv (Matrix.mul_one 1),
        Matrix.one_mul]
    · exact (rightInvMP_def _).symm
  · rw [blkDiagE_def, blkDiagRightInv_def]
    change Matrix.blockDiagonal' Eblk * Matrix.blockDiagonal' Rblk = 1
    rw [← Matrix.blockDiagonal'_mul]
    have h1 : (fun i ↦ Eblk i * Rblk i) =
        (1 : ∀ _ : Fin (N + 1), Matrix (Fin nx) (Fin nx) ℝ) := by
      funext x; rcases x with ⟨_ | k, hk⟩
      · dsimp only [Eblk, Rblk, liftedDistDim]; exact Matrix.mul_one 1
      · exact mul_rightInvMP_of_exists_rightInv (hE ⟨k, Nat.lt_of_succ_lt_succ hk⟩)
    rw [h1, Matrix.blockDiagonal'_one]

/-- Uncertain LTV dynamics `x_0 = w_{-1}`, `x_{k+1} = A_k x_k + B_k u_k + Ē_k w_k` for
`k ∈ [N]`. -/
def SatisfiesLTVDynamics {N nx nu : ℕ} {nwStage : Fin N → ℕ}
    (A : Fin N → Matrix (Fin nx) (Fin nx) ℝ)
    (B : Fin N → Matrix (Fin nx) (Fin nu) ℝ)
    (Ebar : ∀ j : Fin N, Matrix (Fin nx) (Fin (nwStage j)) ℝ)
    (x : StateIdx N nx → ℝ) (u : InputIdx N nu → ℝ) (w : DistIdx nx nwStage → ℝ) : Prop :=
  (∀ a : Fin nx, x ⟨0, a⟩ = w ⟨0, a⟩) ∧
    ∀ k : Fin N, (fun a ↦ x ⟨k.succ, a⟩) =
      A k *ᵥ (fun a ↦ x ⟨k.castSucc, a⟩) + B k *ᵥ (fun b ↦ u ⟨k.castSucc, b⟩) +
        Ebar k *ᵥ (fun c ↦ w ⟨k.succ, c⟩)

/-- Characterization of `SatisfiesLTVDynamics`. -/
@[simp, grind =]
lemma satisfiesLTVDynamics_iff {N nx nu : ℕ} {nwStage : Fin N → ℕ}
    (A : Fin N → Matrix (Fin nx) (Fin nx) ℝ) (B : Fin N → Matrix (Fin nx) (Fin nu) ℝ)
    (Ebar : ∀ j : Fin N, Matrix (Fin nx) (Fin (nwStage j)) ℝ)
    (x : StateIdx N nx → ℝ) (u : InputIdx N nu → ℝ) (w : DistIdx nx nwStage → ℝ) :
    SatisfiesLTVDynamics A B Ebar x u w ↔
      (∀ a : Fin nx, x ⟨0, a⟩ = w ⟨0, a⟩) ∧
        ∀ k : Fin N, (fun a ↦ x ⟨k.succ, a⟩) =
          A k *ᵥ (fun a ↦ x ⟨k.castSucc, a⟩) + B k *ᵥ (fun b ↦ u ⟨k.castSucc, b⟩) +
            Ebar k *ᵥ (fun c ↦ w ⟨k.succ, c⟩) := by
  rw [SatisfiesLTVDynamics]

private lemma blockDownShift_mulVec {N d : ℕ} (v : (Σ _ : Fin (N + 1), Fin d) → ℝ) :
    (∀ a, (blockDownShift N d *ᵥ v) ⟨0, a⟩ = 0) ∧
      (∀ (k : Fin N) (a : Fin d), (blockDownShift N d *ᵥ v) ⟨k.succ, a⟩ = v ⟨k.castSucc, a⟩) := by
  refine ⟨fun a ↦ ?_, fun k a ↦ ?_⟩ <;>
    rw [Matrix.mulVec, dotProduct, ← Finset.univ_sigma_univ, Finset.sum_sigma]
  · simp [blockDownShift_apply]
  · rw [Finset.sum_eq_single k.castSucc, Finset.sum_eq_single a]
    · simp [blockDownShift_apply]
    · exact fun c _ hca ↦ by simp [blockDownShift_apply, hca.symm]
    · exact fun ha ↦ absurd (Finset.mem_univ a) ha
    · exact fun m _ hm ↦ Finset.sum_eq_zero fun c _ ↦ by
        have hm1 : k.succ.1 ≠ m.1 + 1 := fun heq ↦
          hm (Fin.ext (by simpa [Fin.val_succ, Fin.val_castSucc] using heq.symm))
        rw [blockDownShift_apply, ite_eq_right_iff.mpr (fun h ↦ absurd h.1 hm1), zero_mul]
    · exact fun hk ↦ absurd (Finset.mem_univ k.castSucc) hk

private lemma blockDiagonal'_mulVec_block {o : Type*} [Fintype o] [DecidableEq o]
    {α β : o → Type*} [∀ i, Fintype (β i)] (D : ∀ i, Matrix (α i) (β i) ℝ)
    (v : (Σ i, β i) → ℝ) (i : o) (a : α i) :
    (Matrix.blockDiagonal' D *ᵥ v) ⟨i, a⟩ = (D i *ᵥ fun b ↦ v ⟨i, b⟩) a := by
  rw [Matrix.mulVec, dotProduct, ← Finset.univ_sigma_univ, Finset.sum_sigma, Finset.sum_eq_single i]
  · exact Finset.sum_congr rfl fun b _ ↦ by rw [Matrix.blockDiagonal'_apply_eq]
  · exact fun m _ hm ↦ Finset.sum_eq_zero fun b _ ↦ by
      rw [Matrix.blockDiagonal'_apply_ne D a b hm.symm, zero_mul]
  · exact fun hi ↦ absurd (Finset.mem_univ i) hi

/-- Equivalence between `SatisfiesLTVDynamics` and `(1 - Z A) x - Z B u = Ē w`. -/
theorem satisfiesLTVDynamics_iff_lifted_eq {N nx nu : ℕ} {nwStage : Fin N → ℕ}
    (A : Fin N → Matrix (Fin nx) (Fin nx) ℝ) (B : Fin N → Matrix (Fin nx) (Fin nu) ℝ)
    (Ebar : ∀ j : Fin N, Matrix (Fin nx) (Fin (nwStage j)) ℝ)
    (x : StateIdx N nx → ℝ) (u : InputIdx N nu → ℝ) (w : DistIdx nx nwStage → ℝ) :
    SatisfiesLTVDynamics A B Ebar x u w ↔
      (1 - blockDownShift N nx * blkDiagA A) *ᵥ x -
        (blockDownShift N nx * blkDiagB B) *ᵥ u = blkDiagE Ebar *ᵥ w := by
  have hZAx0 : ∀ a, ((blockDownShift N nx * blkDiagA A) *ᵥ x) ⟨0, a⟩ = 0 := fun a ↦ by
    rw [← Matrix.mulVec_mulVec]; exact (blockDownShift_mulVec _).1 a
  have hZAxS : ∀ (k : Fin N) (a : Fin nx),
      ((blockDownShift N nx * blkDiagA A) *ᵥ x) ⟨k.succ, a⟩ =
        (A k *ᵥ fun c ↦ x ⟨k.castSucc, c⟩) a := fun k a ↦ by
    rw [← Matrix.mulVec_mulVec, (blockDownShift_mulVec _).2 k a, blkDiagA_def,
      blockDiagonal'_mulVec_block, Fin.snoc_castSucc]
  have hZBu0 : ∀ a, ((blockDownShift N nx * blkDiagB B) *ᵥ u) ⟨0, a⟩ = 0 := fun a ↦ by
    rw [← Matrix.mulVec_mulVec]; exact (blockDownShift_mulVec _).1 a
  have hZBuS : ∀ (k : Fin N) (a : Fin nx),
      ((blockDownShift N nx * blkDiagB B) *ᵥ u) ⟨k.succ, a⟩ =
        (B k *ᵥ fun c ↦ u ⟨k.castSucc, c⟩) a := fun k a ↦ by
    rw [← Matrix.mulVec_mulVec, (blockDownShift_mulVec _).2 k a, blkDiagB_def,
      blockDiagonal'_mulVec_block, Fin.snoc_castSucc]
  have hEw0 : ∀ a, (blkDiagE Ebar *ᵥ w) ⟨0, a⟩ = w ⟨0, a⟩ := fun a ↦ by
    rw [blkDiagE_def, blockDiagonal'_mulVec_block]
    change ((1 : Matrix (Fin nx) (Fin nx) ℝ) *ᵥ fun b ↦ w ⟨0, b⟩) a = w ⟨0, a⟩
    rw [Matrix.one_mulVec]
  have hEwS : ∀ (k : Fin N) (a : Fin nx),
      (blkDiagE Ebar *ᵥ w) ⟨k.succ, a⟩ = (Ebar k *ᵥ fun c ↦ w ⟨k.succ, c⟩) a := fun k a ↦ by
    rw [blkDiagE_def, blockDiagonal'_mulVec_block]; rfl
  rw [satisfiesLTVDynamics_iff]
  constructor
  · rintro ⟨hx0, hxS⟩; ext ⟨i, a⟩
    induction i using Fin.cases with
    | zero =>
      simp only [Matrix.sub_mulVec, Matrix.one_mulVec, Pi.sub_apply, hZAx0, hZBu0, hEw0, sub_zero]
      exact hx0 a
    | succ k =>
      have hk := congrFun (hxS k) a
      simp only [Matrix.sub_mulVec, Matrix.one_mulVec, Pi.sub_apply, hZAxS, hZBuS, hEwS,
        Pi.add_apply] at hk ⊢; linarith
  · intro h; refine ⟨fun a ↦ ?_, fun k ↦ funext fun a ↦ ?_⟩
    · simpa only [Matrix.sub_mulVec, Matrix.one_mulVec, Pi.sub_apply, hZAx0, hZBu0, hEw0,
        sub_zero] using congrFun h ⟨0, a⟩
    · have ha := congrFun h ⟨k.succ, a⟩
      simp only [Matrix.sub_mulVec, Matrix.one_mulVec, Pi.sub_apply, hZAxS, hZBuS, hEwS] at ha
      simp only [Pi.add_apply]; linarith

/-- System Level Constraint (SLC): `(1 - Z A) Φx - (Z B) Φu = \bar{\mathbf{E}}`. -/
def SatisfiesSLC {N nx nu : ℕ} {nwStage : Fin N → ℕ}
    (A : Fin N → Matrix (Fin nx) (Fin nx) ℝ)
    (B : Fin N → Matrix (Fin nx) (Fin nu) ℝ)
    (Ebar : ∀ j : Fin N, Matrix (Fin nx) (Fin (nwStage j)) ℝ)
    (PhiX : Matrix (StateIdx N nx) (DistIdx nx nwStage) ℝ)
    (PhiU : Matrix (InputIdx N nu) (DistIdx nx nwStage) ℝ) : Prop :=
  (1 - blockDownShift N nx * blkDiagA A) * PhiX -
    (blockDownShift N nx * blkDiagB B) * PhiU = blkDiagE Ebar

/-- Characterization of `SatisfiesSLC`. -/
@[simp, grind =]
lemma satisfiesSLC_iff {N nx nu : ℕ} {nwStage : Fin N → ℕ}
    (A : Fin N → Matrix (Fin nx) (Fin nx) ℝ) (B : Fin N → Matrix (Fin nx) (Fin nu) ℝ)
    (Ebar : ∀ j : Fin N, Matrix (Fin nx) (Fin (nwStage j)) ℝ)
    (PhiX : Matrix (StateIdx N nx) (DistIdx nx nwStage) ℝ)
    (PhiU : Matrix (InputIdx N nu) (DistIdx nx nwStage) ℝ) :
    SatisfiesSLC A B Ebar PhiX PhiU ↔
      (1 - blockDownShift N nx * blkDiagA A) * PhiX -
        (blockDownShift N nx * blkDiagB B) * PhiU = blkDiagE Ebar := by
  rw [SatisfiesSLC]

/-- Lifted state-feedback gain matrix `K = (Φu Ē^‡)(Φx Ē^‡)⁻¹` of
`\eqref{eq:controller_gains}`. -/
noncomputable def slsGainFromPhi {N nx nu : ℕ} {nwStage : Fin N → ℕ}
    (PhiX : Matrix (StateIdx N nx) (DistIdx nx nwStage) ℝ)
    (PhiU : Matrix (InputIdx N nu) (DistIdx nx nwStage) ℝ)
    (Ebar : ∀ j : Fin N, Matrix (Fin nx) (Fin (nwStage j)) ℝ) :
    Matrix (InputIdx N nu) (StateIdx N nx) ℝ :=
  (PhiU * rightInvMP (blkDiagE Ebar)) * (PhiX * rightInvMP (blkDiagE Ebar))⁻¹

/-- Definitional formula for `slsGainFromPhi`. -/
theorem slsGainFromPhi_def {N nx nu : ℕ} {nwStage : Fin N → ℕ}
    (PhiX : Matrix (StateIdx N nx) (DistIdx nx nwStage) ℝ)
    (PhiU : Matrix (InputIdx N nu) (DistIdx nx nwStage) ℝ)
    (Ebar : ∀ j : Fin N, Matrix (Fin nx) (Fin (nwStage j)) ℝ) :
    slsGainFromPhi PhiX PhiU Ebar =
      (PhiU * rightInvMP (blkDiagE Ebar)) * (PhiX * rightInvMP (blkDiagE Ebar))⁻¹ := by
  rw [slsGainFromPhi]

private lemma blkDiagE_apply_zero {N nx : ℕ} {nwStage : Fin N → ℕ}
    (Ebar : ∀ j : Fin N, Matrix (Fin nx) (Fin (nwStage j)) ℝ) (a b : Fin nx) :
    blkDiagE Ebar ⟨0, a⟩ ⟨0, b⟩ = (1 : Matrix (Fin nx) (Fin nx) ℝ) a b := by
  rw [blkDiagE_def]
  let D : ∀ i : Fin (N + 1), Matrix (Fin nx) (Fin (liftedDistDim nx nwStage i)) ℝ := fun i ↦
    match i with
    | ⟨0, _⟩ => (1 : Matrix (Fin nx) (Fin nx) ℝ)
    | ⟨k + 1, hk⟩ => Ebar ⟨k, Nat.lt_of_succ_lt_succ hk⟩
  exact Matrix.blockDiagonal'_apply_eq D 0 a b

private lemma blkDiagE_apply_succ {N nx : ℕ} {nwStage : Fin N → ℕ}
    (Ebar : ∀ j : Fin N, Matrix (Fin nx) (Fin (nwStage j)) ℝ)
    (j : Fin N) (a : Fin nx) (b : Fin (nwStage j)) :
    blkDiagE Ebar ⟨j.succ, a⟩ ⟨j.succ, b⟩ = Ebar j a b := by
  rw [blkDiagE_def]
  let D : ∀ i : Fin (N + 1), Matrix (Fin nx) (Fin (liftedDistDim nx nwStage i)) ℝ := fun i ↦
    match i with
    | ⟨0, _⟩ => (1 : Matrix (Fin nx) (Fin nx) ℝ)
    | ⟨k + 1, hk⟩ => Ebar ⟨k, Nat.lt_of_succ_lt_succ hk⟩
  exact Matrix.blockDiagonal'_apply_eq D j.succ a b

private lemma getBlock_slc_diag {N nx nu : ℕ} {nwStage : Fin N → ℕ}
    (A : Fin N → Matrix (Fin nx) (Fin nx) ℝ) (B : Fin N → Matrix (Fin nx) (Fin nu) ℝ)
    (Ebar : ∀ j : Fin N, Matrix (Fin nx) (Fin (nwStage j)) ℝ)
    {PhiX : Matrix (StateIdx N nx) (DistIdx nx nwStage) ℝ}
    {PhiU : Matrix (InputIdx N nu) (DistIdx nx nwStage) ℝ}
    (hX : IsBlockLowerTriangular PhiX) (hU : IsBlockLowerTriangular PhiU)
    (hslc : SatisfiesSLC A B Ebar PhiX PhiU) :
    (∀ a b : Fin nx, PhiX ⟨0, a⟩ ⟨0, b⟩ = (1 : Matrix (Fin nx) (Fin nx) ℝ) a b) ∧
      (∀ (j : Fin N) (a : Fin nx) (b : Fin (nwStage j)),
        PhiX ⟨j.succ, a⟩ ⟨j.succ, b⟩ = Ebar j a b) := by
  have hrew : PhiX = blkDiagE Ebar +
      (blockDownShift N nx * (blkDiagA A * PhiX + blkDiagB B * PhiU)) := by
    have h1 := (satisfiesSLC_iff A B Ebar PhiX PhiU).mp hslc
    rw [Matrix.sub_mul, Matrix.one_mul] at h1
    rw [Matrix.mul_add, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← h1]; abel
  have hAB_lower : IsBlockLowerTriangular (blkDiagA A * PhiX + blkDiagB B * PhiU) := by
    rw [blkDiagA_def, blkDiagB_def]
    exact (IsBlockLowerTriangular.mul (isBlockLowerTriangular_blockDiagonal' _) hX).add
      (IsBlockLowerTriangular.mul (isBlockLowerTriangular_blockDiagonal' _) hU)
  refine ⟨fun a b ↦ ?_, fun j a b ↦ ?_⟩
  · rw [congrFun (congrFun hrew ⟨0, a⟩) ⟨0, b⟩, Matrix.add_apply,
      blockDownShift_strictly_lower N nx _ hAB_lower 0 0 le_rfl a b, add_zero, blkDiagE_apply_zero]
  · rw [congrFun (congrFun hrew ⟨j.succ, a⟩) ⟨j.succ, b⟩, Matrix.add_apply,
      blockDownShift_strictly_lower N nx _ hAB_lower j.succ j.succ le_rfl a b, add_zero,
      blkDiagE_apply_succ]

private lemma unit_slc_diag_eq_one {N nx nu : ℕ}
    (A : Fin N → Matrix (Fin nx) (Fin nx) ℝ) (B : Fin N → Matrix (Fin nx) (Fin nu) ℝ)
    {X : Matrix (StateIdx N nx) (StateIdx N nx) ℝ}
    {U : Matrix (InputIdx N nu) (StateIdx N nx) ℝ}
    (hX : IsBlockLowerTriangular X) (hU : IsBlockLowerTriangular U)
    (hslc : (1 - blockDownShift N nx * blkDiagA A) * X -
      (blockDownShift N nx * blkDiagB B) * U = 1) (i : Fin (N + 1)) :
    getBlock X i i = 1 := by
  have hrew : X = 1 + blockDownShift N nx * (blkDiagA A * X + blkDiagB B * U) := by
    rw [← hslc, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_add, Matrix.mul_assoc, Matrix.mul_assoc]
    abel
  have hAB : IsBlockLowerTriangular (blkDiagA A * X + blkDiagB B * U) := by
    rw [blkDiagA_def, blkDiagB_def]
    exact (IsBlockLowerTriangular.mul (isBlockLowerTriangular_blockDiagonal' _) hX).add
      (IsBlockLowerTriangular.mul (isBlockLowerTriangular_blockDiagonal' _) hU)
  ext a b
  simpa [getBlock_apply, Matrix.add_apply,
    blockDownShift_strictly_lower N nx _ hAB i i le_rfl a b,
    Matrix.one_apply, Sigma.ext_iff] using congrFun (congrFun hrew ⟨i, a⟩) ⟨i, b⟩

private lemma slsGainFromPhi_eq_transpose_formula {N nx nu : ℕ} {nwStage : Fin N → ℕ}
    (Ebar : ∀ j : Fin N, Matrix (Fin nx) (Fin (nwStage j)) ℝ)
    (hE : ∀ j : Fin N, ∃ R : Matrix (Fin (nwStage j)) (Fin nx) ℝ, Ebar j * R = 1)
    (PhiX : Matrix (StateIdx N nx) (DistIdx nx nwStage) ℝ)
    (PhiU : Matrix (InputIdx N nu) (DistIdx nx nwStage) ℝ) :
    slsGainFromPhi PhiX PhiU Ebar =
      (PhiU * (blkDiagE Ebar)ᵀ) * (PhiX * (blkDiagE Ebar)ᵀ)⁻¹ := by
  have hEEt_det : IsUnit (blkDiagE Ebar * (blkDiagE Ebar)ᵀ).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (rightInvMP_blkDiagE Ebar hE).2.2
  have hG : rightInvMP (blkDiagE Ebar) =
      (blkDiagE Ebar)ᵀ * (blkDiagE Ebar * (blkDiagE Ebar)ᵀ)⁻¹ := by rw [rightInvMP_def]
  rw [slsGainFromPhi_def, hG, ← Matrix.mul_assoc PhiU, ← Matrix.mul_assoc PhiX,
    Matrix.mul_inv_rev, Matrix.inv_eq_right_inv (Matrix.nonsing_inv_mul _ hEEt_det),
    ← Matrix.mul_assoc ((PhiU * (blkDiagE Ebar)ᵀ) * _),
    Matrix.mul_assoc (PhiU * (blkDiagE Ebar)ᵀ) (blkDiagE Ebar * (blkDiagE Ebar)ᵀ)⁻¹,
    Matrix.nonsing_inv_mul _ hEEt_det, Matrix.mul_one]

/-- Forward direction of the right-invertible SLC equivalence: every causal state-feedback
controller `K` induces causal closed-loop maps `(Φx, Φu)` factoring through `\bar{\mathbf{E}}`,
satisfying the SLC and LTV dynamics, and recovering `K` via both gain formulas in
`\eqref{eq:controller_gains}`. -/
theorem lem_right_invertible_closedLoop_to_slc {N nx nu : ℕ} {nwStage : Fin N → ℕ}
    (A : Fin N → Matrix (Fin nx) (Fin nx) ℝ) (B : Fin N → Matrix (Fin nx) (Fin nu) ℝ)
    (Ebar : ∀ j : Fin N, Matrix (Fin nx) (Fin (nwStage j)) ℝ)
    (hE : ∀ j : Fin N, ∃ R : Matrix (Fin (nwStage j)) (Fin nx) ℝ, Ebar j * R = 1)
    {K : Matrix (InputIdx N nu) (StateIdx N nx) ℝ} (hK : IsBlockLowerTriangular K) :
    ∃ (PhiX : Matrix (StateIdx N nx) (DistIdx nx nwStage) ℝ)
      (PhiU : Matrix (InputIdx N nu) (DistIdx nx nwStage) ℝ),
      IsBlockLowerTriangular PhiX ∧ IsBlockLowerTriangular PhiU ∧
      SatisfiesSLC A B Ebar PhiX PhiU ∧
      IsUnit (PhiX * rightInvMP (blkDiagE Ebar)) ∧
      IsUnit (PhiX * (blkDiagE Ebar)ᵀ) ∧
      PhiX = (PhiX * rightInvMP (blkDiagE Ebar)) * blkDiagE Ebar ∧
      PhiU = (PhiU * rightInvMP (blkDiagE Ebar)) * blkDiagE Ebar ∧
      K = slsGainFromPhi PhiX PhiU Ebar ∧
      K = (PhiU * (blkDiagE Ebar)ᵀ) * (PhiX * (blkDiagE Ebar)ᵀ)⁻¹ ∧
      (∀ w x u, (SatisfiesLTVDynamics A B Ebar x u w ∧ u = K *ᵥ x) ↔
        x = PhiX *ᵥ w ∧ u = PhiU *ᵥ w) := by
  let M : Matrix (StateIdx N nx) (StateIdx N nx) ℝ :=
    1 - blockDownShift N nx * blkDiagA A - blockDownShift N nx * blkDiagB B * K
  have hA_low : IsBlockLowerTriangular (blkDiagA A) := by
    rw [blkDiagA_def]; exact isBlockLowerTriangular_blockDiagonal' _
  have hB_low : IsBlockLowerTriangular (blkDiagB B) := by
    rw [blkDiagB_def]; exact isBlockLowerTriangular_blockDiagonal' _
  have hM_diag : ∀ i : Fin (N + 1), getBlock M i i = 1 := fun i ↦ by
    ext a b
    simp [M, getBlock_apply, Matrix.mul_assoc,
      blockDownShift_strictly_lower N nx (blkDiagA A) hA_low i i le_rfl a b,
      blockDownShift_strictly_lower N nx (blkDiagB B * K) (hB_low.mul hK) i i le_rfl a b,
      Matrix.one_apply, Sigma.ext_iff]
  have hZBK : IsBlockLowerTriangular (blockDownShift N nx * blkDiagB B * K) := by
    rw [Matrix.mul_assoc]; exact isBlockLowerTriangular_blockDownShift_mul (hB_low.mul hK)
  obtain ⟨_, hM_unit, hMinv_lower⟩ := isUnit_and_inv_isBlockLowerTriangular_of_diag_eq_one
    ((isBlockLowerTriangular_one.sub (isBlockLowerTriangular_blockDownShift_mul hA_low)).sub hZBK)
    hM_diag
  have hM_det : IsUnit M.det := (Matrix.isUnit_iff_isUnit_det M).mp hM_unit
  let PhiHatX := M⁻¹; let PhiHatU := K * PhiHatX
  let PhiX := PhiHatX * blkDiagE Ebar; let PhiU := PhiHatU * blkDiagE Ebar
  have hE_lower : IsBlockLowerTriangular (blkDiagE Ebar) := by
    rw [blkDiagE_def]; exact isBlockLowerTriangular_blockDiagonal' _
  obtain ⟨hR_eq, hR_mul, hEEt_unit⟩ := rightInvMP_blkDiagE Ebar hE
  have hER : blkDiagE Ebar * rightInvMP (blkDiagE Ebar) = 1 := hR_eq ▸ hR_mul
  have hXR : PhiX * rightInvMP (blkDiagE Ebar) = PhiHatX := by
    dsimp [PhiX]; rw [Matrix.mul_assoc, hER, Matrix.mul_one]
  have hUR : PhiU * rightInvMP (blkDiagE Ebar) = PhiHatU := by
    dsimp [PhiU]; rw [Matrix.mul_assoc, hER, Matrix.mul_one]
  have hPhiHatX_unit : IsUnit PhiHatX := Matrix.isUnit_nonsing_inv_iff.mpr hM_unit
  have hPhiHatX_det : IsUnit PhiHatX.det := (Matrix.isUnit_iff_isUnit_det _).mp hPhiHatX_unit
  have hXEt_eq : PhiX * (blkDiagE Ebar)ᵀ = PhiHatX * (blkDiagE Ebar * (blkDiagE Ebar)ᵀ) := by
    dsimp [PhiX]; rw [Matrix.mul_assoc]
  have hslc : SatisfiesSLC A B Ebar PhiX PhiU := by
    rw [satisfiesSLC_iff]; dsimp [PhiX, PhiU, PhiHatU]
    calc (1 - blockDownShift N nx * blkDiagA A) * (PhiHatX * blkDiagE Ebar) -
          (blockDownShift N nx * blkDiagB B) * (K * PhiHatX * blkDiagE Ebar)
        = (M * PhiHatX) * blkDiagE Ebar := by
            dsimp [M]; simp only [Matrix.sub_mul, Matrix.mul_assoc]
      _ = blkDiagE Ebar := by rw [Matrix.mul_nonsing_inv _ hM_det, Matrix.one_mul]
  have hK1 : K = slsGainFromPhi PhiX PhiU Ebar := by
    rw [slsGainFromPhi_def, hXR, hUR]; dsimp [PhiHatU]
    rw [Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hPhiHatX_det, Matrix.mul_one]
  refine ⟨PhiX, PhiU, hMinv_lower.mul hE_lower, (hK.mul hMinv_lower).mul hE_lower, hslc,
    hXR ▸ hPhiHatX_unit, hXEt_eq ▸ hPhiHatX_unit.mul hEEt_unit, by rw [hXR], by rw [hUR],
    hK1, hK1.trans (slsGainFromPhi_eq_transpose_formula Ebar hE PhiX PhiU), fun w x u ↦ ?_⟩
  rw [satisfiesLTVDynamics_iff_lifted_eq]
  constructor
  · rintro ⟨hl, hu⟩
    have hMx : M *ᵥ x = blkDiagE Ebar *ᵥ w := by
      dsimp [M]
      rw [Matrix.sub_mulVec, Matrix.sub_mulVec,
        ← Matrix.mulVec_mulVec x (blockDownShift N nx * blkDiagB B) K,
        ← hu, ← Matrix.sub_mulVec, hl]
    have hx : x = PhiX *ᵥ w := by
      calc x = (PhiHatX * M) *ᵥ x := by rw [Matrix.nonsing_inv_mul _ hM_det, Matrix.one_mulVec]
        _ = (PhiHatX * blkDiagE Ebar) *ᵥ w := by
            rw [← Matrix.mulVec_mulVec, hMx, Matrix.mulVec_mulVec]
    exact ⟨hx, by
      rw [hu, hx, Matrix.mulVec_mulVec]; dsimp [PhiU, PhiHatU, PhiX]; simp [Matrix.mul_assoc]⟩
  · rintro ⟨rfl, rfl⟩
    refine ⟨?_, ?_⟩
    · simpa only [Matrix.sub_mulVec, Matrix.mulVec_mulVec] using
        congrArg (· *ᵥ w) ((satisfiesSLC_iff A B Ebar PhiX PhiU).mp hslc)
    · dsimp [PhiU, PhiHatU, PhiX]; simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]

/-- Converse direction of the right-invertible SLC equivalence: any block-lower-triangular `(Φx,
Φu)` solving the SLC under right-invertible `\bar{E}_j` yields invertible `Φx Ē^‡` and `Φx Ē^T`,
causal `K` satisfying both gain formulas in `\eqref{eq:controller_gains}`, `Φx_{j+1, j} = Ē_j`, LTV
dynamics for `u = Φu w`, and `u = K x` whenever `(Φx, Φu)` factors through `\bar{\mathbf{E}}`. -/
theorem lem_right_invertible_slc_to_closedLoop {N nx nu : ℕ} {nwStage : Fin N → ℕ}
    (A : Fin N → Matrix (Fin nx) (Fin nx) ℝ) (B : Fin N → Matrix (Fin nx) (Fin nu) ℝ)
    (Ebar : ∀ j : Fin N, Matrix (Fin nx) (Fin (nwStage j)) ℝ)
    (hE : ∀ j : Fin N, ∃ R : Matrix (Fin (nwStage j)) (Fin nx) ℝ, Ebar j * R = 1)
    {PhiX : Matrix (StateIdx N nx) (DistIdx nx nwStage) ℝ}
    {PhiU : Matrix (InputIdx N nu) (DistIdx nx nwStage) ℝ}
    (hX : IsBlockLowerTriangular PhiX) (hU : IsBlockLowerTriangular PhiU)
    (hslc : SatisfiesSLC A B Ebar PhiX PhiU) :
    let K := slsGainFromPhi PhiX PhiU Ebar
    (PhiX * rightInvMP (blkDiagE Ebar)).det = 1 ∧
      IsUnit (PhiX * rightInvMP (blkDiagE Ebar)) ∧
      IsUnit (PhiX * (blkDiagE Ebar)ᵀ) ∧
      IsBlockLowerTriangular K ∧
      K = (PhiU * (blkDiagE Ebar)ᵀ) * (PhiX * (blkDiagE Ebar)ᵀ)⁻¹ ∧
      (∀ a b : Fin nx, PhiX ⟨0, a⟩ ⟨0, b⟩ = (1 : Matrix (Fin nx) (Fin nx) ℝ) a b) ∧
      (∀ (j : Fin N) (a : Fin nx) (b : Fin (nwStage j)),
        PhiX ⟨j.succ, a⟩ ⟨j.succ, b⟩ = Ebar j a b) ∧
      (∀ w, SatisfiesLTVDynamics A B Ebar (PhiX *ᵥ w) (PhiU *ᵥ w) w) ∧
      (PhiX = (PhiX * rightInvMP (blkDiagE Ebar)) * blkDiagE Ebar →
        PhiU = (PhiU * rightInvMP (blkDiagE Ebar)) * blkDiagE Ebar →
        ∀ w, PhiU *ᵥ w = K *ᵥ (PhiX *ᵥ w)) := by
  intro K
  obtain ⟨hR_eq, hR_mul, hEEt_unit⟩ := rightInvMP_blkDiagE Ebar hE
  have hER : blkDiagE Ebar * rightInvMP (blkDiagE Ebar) = 1 := hR_eq ▸ hR_mul
  have hR_lower : IsBlockLowerTriangular (rightInvMP (blkDiagE Ebar)) := by
    rw [hR_eq, blkDiagRightInv_def]; exact isBlockLowerTriangular_blockDiagonal' _
  let X := PhiX * rightInvMP (blkDiagE Ebar); let U := PhiU * rightInvMP (blkDiagE Ebar)
  have hX_lower := hX.mul hR_lower; have hU_lower := hU.mul hR_lower
  have hslc_unit : (1 - blockDownShift N nx * blkDiagA A) * X -
      (blockDownShift N nx * blkDiagB B) * U = 1 := by
    simpa only [Matrix.sub_mul, Matrix.mul_assoc, hER] using
      congrArg (· * rightInvMP (blkDiagE Ebar)) ((satisfiesSLC_iff A B Ebar PhiX PhiU).mp hslc)
  obtain ⟨hX_det, hX_unit, hXinv_lower⟩ :=
    isUnit_and_inv_isBlockLowerTriangular_of_diag_eq_one hX_lower
      (unit_slc_diag_eq_one A B hX_lower hU_lower hslc_unit)
  have hX_det_unit : IsUnit X.det := (Matrix.isUnit_iff_isUnit_det X).mp hX_unit
  have hEEt_det : IsUnit (blkDiagE Ebar * (blkDiagE Ebar)ᵀ).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp hEEt_unit
  have hXE_unit : IsUnit (PhiX * (blkDiagE Ebar)ᵀ) := by
    have hfac : PhiX * (blkDiagE Ebar)ᵀ = X * (blkDiagE Ebar * (blkDiagE Ebar)ᵀ) := by
      dsimp [X]
      rw [rightInvMP_def, Matrix.mul_assoc PhiX, Matrix.mul_assoc _ (blkDiagE Ebar * _)⁻¹,
        Matrix.nonsing_inv_mul _ hEEt_det, Matrix.mul_one]
    exact hfac ▸ hX_unit.mul hEEt_unit
  have hK_def : K = U * X⁻¹ := by dsimp [K, U, X]; rw [slsGainFromPhi_def]
  obtain ⟨hdiag0, hdiagS⟩ := getBlock_slc_diag A B Ebar hX hU hslc
  refine ⟨hX_det, hX_unit, hXE_unit, by rw [hK_def]; exact hU_lower.mul hXinv_lower,
    slsGainFromPhi_eq_transpose_formula Ebar hE PhiX PhiU, hdiag0, hdiagS, fun w ↦ ?_,
    fun hfX hfU w ↦ ?_⟩
  · rw [satisfiesLTVDynamics_iff_lifted_eq]
    simpa only [Matrix.sub_mulVec, Matrix.mulVec_mulVec] using
      congrArg (· *ᵥ w) ((satisfiesSLC_iff A B Ebar PhiX PhiU).mp hslc)
  · have hKX : K * PhiX = PhiU := by
      calc K * PhiX = (U * X⁻¹) * (X * blkDiagE Ebar) := by
              rw [hK_def]; nth_rewrite 1 [hfX]; rfl
        _ = U * (X⁻¹ * X) * blkDiagE Ebar := by simp only [Matrix.mul_assoc]
        _ = PhiU := by rw [Matrix.nonsing_inv_mul _ hX_det_unit, Matrix.mul_one, ← hfU]
    rw [Matrix.mulVec_mulVec, hKX]

/-- Repaired forward propagation for a causal SLC solution `(Φx, Φu)` with lifted controller
`K = (Φu Ē^‡)(Φx Ē^‡)⁻¹`: block `(k, j)` of `Φu Ē^‡` is the causal convolution sum
`∑_{m ∈ [j, k]} K_{k,m} (Φx Ē^‡)_{m,j}`, reducing to `K_{k,k} (Φx Ē^‡)_{k,j}` when `K` is
block diagonal. -/
theorem lem_right_invertible_forward_prop_repaired {N nx nu : ℕ} {nwStage : Fin N → ℕ}
    (A : Fin N → Matrix (Fin nx) (Fin nx) ℝ) (B : Fin N → Matrix (Fin nx) (Fin nu) ℝ)
    (Ebar : ∀ j : Fin N, Matrix (Fin nx) (Fin (nwStage j)) ℝ)
    (hE : ∀ j : Fin N, ∃ R : Matrix (Fin (nwStage j)) (Fin nx) ℝ, Ebar j * R = 1)
    {PhiX : Matrix (StateIdx N nx) (DistIdx nx nwStage) ℝ}
    {PhiU : Matrix (InputIdx N nu) (DistIdx nx nwStage) ℝ}
    (hX : IsBlockLowerTriangular PhiX) (hU : IsBlockLowerTriangular PhiU)
    (hslc : SatisfiesSLC A B Ebar PhiX PhiU) :
    let K := slsGainFromPhi PhiX PhiU Ebar
    let X := PhiX * rightInvMP (blkDiagE Ebar)
    let U := PhiU * rightInvMP (blkDiagE Ebar)
    (∀ j k : Fin (N + 1), j ≤ k →
      getBlock U k j = ∑ m ∈ Finset.Icc j k, getBlock K k m * getBlock X m j) ∧
    (∀ (k : Fin N) (j : Fin (N + 1)), j ≤ k.castSucc →
      getBlock X k.succ j = A k * getBlock X k.castSucc j +
        B k * ∑ m ∈ Finset.Icc j k.castSucc, getBlock K k.castSucc m * getBlock X m j) ∧
    ((∀ k m : Fin (N + 1), k ≠ m → getBlock K k m = 0) →
      ∀ (k : Fin N) (j : Fin (N + 1)), j ≤ k.castSucc →
        getBlock U k.castSucc j = getBlock K k.castSucc k.castSucc * getBlock X k.castSucc j ∧
        getBlock X k.succ j =
          (A k + B k * getBlock K k.castSucc k.castSucc) * getBlock X k.castSucc j) := by
  intro K X U
  obtain ⟨_, hX_unit, _, hK_lower, _, _, _, _, _⟩ :=
    lem_right_invertible_slc_to_closedLoop A B Ebar hE hX hU hslc
  obtain ⟨hR_eq, hR_mul, _⟩ := rightInvMP_blkDiagE Ebar hE
  have hER : blkDiagE Ebar * rightInvMP (blkDiagE Ebar) = 1 := hR_eq ▸ hR_mul
  have hR_lower : IsBlockLowerTriangular (rightInvMP (blkDiagE Ebar)) := by
    rw [hR_eq, blkDiagRightInv_def]; exact isBlockLowerTriangular_blockDiagonal' _
  have hX_lower := hX.mul hR_lower
  have hKX : K * X = U := by
    dsimp [K]; rw [slsGainFromPhi_def, Matrix.mul_assoc,
      Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det X).mp hX_unit), Matrix.mul_one]
  rw [isBlockLowerTriangular_iff] at hX_lower hK_lower
  have hU_sum : ∀ j k : Fin (N + 1), j ≤ k →
      getBlock U k j = ∑ m ∈ Finset.Icc j k, getBlock K k m * getBlock X m j := by
    intro j k _; ext a c
    rw [← congrFun (congrFun (congrArg (fun M ↦ getBlock M k j) hKX) a) c, getBlock_apply,
      Matrix.mul_apply, ← Finset.univ_sigma_univ, Finset.sum_sigma]
    simp only [Matrix.sum_apply, Matrix.mul_apply, getBlock_apply]
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.Icc j k))]
    intro m _ hm; simp only [Finset.mem_Icc, not_and, not_le] at hm
    refine Finset.sum_eq_zero fun b _ ↦ ?_
    by_cases hjm : m < j
    · exact mul_eq_zero_of_right _ (hX_lower b c hjm)
    · exact mul_eq_zero_of_left (hK_lower a b (hm (not_lt.mp hjm))) _
  have hX_step : ∀ (k : Fin N) (j : Fin (N + 1)), j ≤ k.castSucc →
      getBlock X k.succ j = A k * getBlock X k.castSucc j + B k * getBlock U k.castSucc j := by
    intro k j hjk
    have hslc_u : X = 1 + (blockDownShift N nx * (blkDiagA A * X) +
        blockDownShift N nx * (blkDiagB B * U)) := by
      have h1 := congrArg (· * rightInvMP (blkDiagE Ebar))
        ((satisfiesSLC_iff A B Ebar PhiX PhiU).mp hslc)
      simp only [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc, hER] at h1
      rw [← h1]; abel
    have hne : k.succ ≠ j := ne_of_gt (lt_of_le_of_lt hjk Fin.castSucc_lt_succ)
    ext a b
    have hblk := congrFun (congrFun (congrArg (fun M ↦ getBlock M k.succ j) hslc_u) a) b
    have h1z : (1 : Matrix (StateIdx N nx) (StateIdx N nx) ℝ) ⟨k.succ, a⟩ ⟨j, b⟩ = 0 :=
      Matrix.one_apply_ne (by intro h; cases h; exact hne rfl)
    have hza := congrFun (congrFun ((getBlock_blockDownShift_mul (blkDiagA A * X)).2 k j) a) b
    have hzb := congrFun (congrFun ((getBlock_blockDownShift_mul (blkDiagB B * U)).2 k j) a) b
    have hax := congrFun (congrFun (getBlock_blkDiagA_mul A X k j) a) b
    have hbu := congrFun (congrFun (getBlock_blkDiagB_mul B U k j) a) b
    simp only [getBlock_apply, Matrix.add_apply] at hblk hza hzb hax hbu ⊢
    rw [hblk, h1z, zero_add, hza, hzb, hax, hbu]
  refine ⟨hU_sum, fun k j hjk ↦ ?_, fun hdiag k j hjk ↦ ?_⟩
  · rw [hX_step k j hjk, hU_sum j k.castSucc hjk]
  · have hU_eq : getBlock U k.castSucc j =
        getBlock K k.castSucc k.castSucc * getBlock X k.castSucc j := by
      rw [hU_sum j k.castSucc hjk, Finset.sum_eq_single k.castSucc]
      · exact fun m _ hmk ↦ by rw [hdiag k.castSucc m hmk.symm, Matrix.zero_mul]
      · exact fun hkmem ↦ absurd (Finset.mem_Icc.mpr ⟨hjk, le_rfl⟩) hkmem
    exact ⟨hU_eq, by rw [hX_step k j hjk, hU_eq, ← Matrix.mul_assoc, ← Matrix.add_mul]⟩

/-- Explicit counterexample showing that literal forward propagation `\eqref{eq:forward_prop_phi}`
fails for general causal SLC solutions `(Φx, Φu)` even when `Ē_j = I_1`: for `N = 4, nx = nu = 1,
A_k = B_k = Ē_j = 1`, a strictly causal `(Φx, Φu)` satisfies the SLC and
`K = (Φu Ē^‡)(Φx Ē^‡)⁻¹`, yet `Φu_{3,1} Ē^‡ ≠ K_{3,1} Φx_{3,1} Ē^‡`,
`Φu_{3,1} Ē^‡ ≠ K_{3,3} Φx_{3,1} Ē^‡`, `Φx_{4,1} Ē^‡ ≠ (A_3 + B_3 K_{3,1}) Φx_{3,1} Ē^‡`, and
`Φx_{4,1} Ē^‡ ≠ (A_3 + B_3 K_{3,3}) Φx_{3,1} Ē^‡`. -/
theorem lem_right_invertible_literal_forward_prop_counterexample :
    let A : Fin 4 → Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ 1
    let B : Fin 4 → Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ 1
    let Ebar : ∀ _ : Fin 4, Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ 1
    let PhiU : Matrix (InputIdx 4 1) (DistIdx 1 (fun _ ↦ 1)) ℝ :=
      Matrix.of fun ⟨i, _⟩ ⟨j, _⟩ ↦
        if i = 3 ∧ j = 1 then (1 : ℝ) else if i = 3 ∧ j = 2 then 2 else 0
    let PhiX : Matrix (StateIdx 4 1) (DistIdx 1 (fun _ ↦ 1)) ℝ :=
      Matrix.of fun ⟨i, _⟩ ⟨j, _⟩ ↦
        if i = 4 ∧ j = 1 then (2 : ℝ)
        else if i = 4 ∧ j = 2 then 3
        else if j ≤ i then 1 else 0
    let K := slsGainFromPhi PhiX PhiU Ebar
    let X := PhiX * rightInvMP (blkDiagE Ebar)
    let U := PhiU * rightInvMP (blkDiagE Ebar)
    IsBlockLowerTriangular PhiX ∧ IsBlockLowerTriangular PhiU ∧
      SatisfiesSLC A B Ebar PhiX PhiU ∧
      getBlock U 3 1 ≠ getBlock K 3 1 * getBlock X 3 1 ∧
      getBlock U 3 1 ≠ getBlock K 3 3 * getBlock X 3 1 ∧
      getBlock X 4 1 ≠ (A 3 + B 3 * getBlock K 3 1) * getBlock X 3 1 ∧
      getBlock X 4 1 ≠ (A 3 + B 3 * getBlock K 3 3) * getBlock X 3 1 := by
  intro A B Ebar PhiU PhiX K X U
  have hE : ∀ j : Fin 4, ∃ R : Matrix (Fin 1) (Fin 1) ℝ, Ebar j * R = 1 :=
    fun _ ↦ ⟨1, Matrix.one_mul 1⟩
  have hX_lower : IsBlockLowerTriangular PhiX := by
    rw [isBlockLowerTriangular_iff]; intro i j _ _ hij
    have hi4 : i ≠ 4 := fun h ↦ by subst h; exact not_lt_of_ge (Fin.le_last j) hij
    simp [PhiX, hi4, not_le.mpr hij]
  have hU_lower : IsBlockLowerTriangular PhiU := by
    rw [isBlockLowerTriangular_iff]; intro i j _ _ hij; dsimp [PhiU]
    split_ifs with h1 h2
    · exact absurd (h1.1 ▸ h1.2 ▸ hij) (by decide)
    · exact absurd (h2.1 ▸ h2.2 ▸ hij) (by decide)
    · rfl
  have hsub : ∀ j : Fin 5, ∀ a b : Fin (liftedDistDim 1 (fun _ ↦ 1) j), a = b := fun j a b ↦ by
    have h1 : liftedDistDim 1 (fun _ ↦ 1) j = 1 := by fin_cases j <;> rfl
    exact Fin.ext (by omega)
  have hE_diag : ∀ (i m : Fin 5) (c : Fin (liftedDistDim 1 (fun _ ↦ 1) m)),
      blkDiagE Ebar ⟨i, 0⟩ ⟨m, c⟩ = if i = m then 1 else 0 := fun i m c ↦ by
    rcases eq_or_ne i m with rfl | him
    · simp only [ite_true]; rw [blkDiagE_def, Matrix.blockDiagonal'_apply_eq]
      rcases i with ⟨_ | k, hk⟩
      · rw [hsub _ c ⟨0, by dsimp [liftedDistDim]; decide⟩]; rfl
      · rw [hsub _ c ⟨0, by dsimp [liftedDistDim]; decide⟩]; dsimp only [Ebar]; rfl
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h him), blkDiagE_def,
        Matrix.blockDiagonal'_apply_ne _ _ _ him]
  have hslc : SatisfiesSLC A B Ebar PhiX PhiU := by
    rw [satisfiesSLC_iff, Matrix.sub_mul, Matrix.one_mul]; ext ⟨i, a⟩ ⟨j, b⟩
    have ha0 : a = 0 := Subsingleton.elim a 0; subst ha0
    have hZAX := getBlock_blockDownShift_mul (blkDiagA A * PhiX)
    have hZBU := getBlock_blockDownShift_mul (blkDiagB B * PhiU)
    simp only [Matrix.sub_apply]; rw [Matrix.mul_assoc, Matrix.mul_assoc]
    induction i using Fin.cases with
    | zero =>
      have hz1 := congrFun (congrFun (hZAX.1 j) 0) b
      have hz2 := congrFun (congrFun (hZBU.1 j) 0) b
      simp only [getBlock_apply, Matrix.zero_apply] at hz1 hz2
      rw [hz1, hz2, sub_zero, sub_zero, hE_diag]; fin_cases j <;> simp [PhiX]
    | succ k =>
      have hz1 := congrFun (congrFun (hZAX.2 k j) 0) b
      have hz2 := congrFun (congrFun (hZBU.2 k j) 0) b
      have hA_mul := congrFun (congrFun (getBlock_blkDiagA_mul A PhiX k j) 0) b
      have hB_mul := congrFun (congrFun (getBlock_blkDiagB_mul B PhiU k j) 0) b
      simp only [getBlock_apply] at hz1 hz2 hA_mul hB_mul
      rw [hz1, hz2, hA_mul, hB_mul, hE_diag]
      fin_cases k <;> fin_cases j <;> simp [A, B, PhiX, PhiU, Matrix.one_mul] <;> norm_num
  have hER : blkDiagE Ebar * rightInvMP (blkDiagE Ebar) = 1 :=
    (rightInvMP_blkDiagE Ebar hE).1 ▸ (rightInvMP_blkDiagE Ebar hE).2.1
  have hR_ent : ∀ (i j : Fin 5) (c : Fin (liftedDistDim 1 (fun _ ↦ 1) i)),
      rightInvMP (blkDiagE Ebar) ⟨i, c⟩ ⟨j, 0⟩ = if i = j then 1 else 0 := fun i j c ↦ by
    have hmul := congrFun (congrFun hER ⟨i, 0⟩) ⟨j, 0⟩
    rw [Matrix.mul_apply, ← Finset.univ_sigma_univ, Finset.sum_sigma, Finset.sum_eq_single i]
      at hmul
    · rw [Finset.sum_eq_single c] at hmul
      · have hEi := hE_diag i i c; simp only [ite_true] at hEi
        rw [hEi, one_mul] at hmul; simpa [Matrix.one_apply, Sigma.ext_iff] using hmul
      · exact fun x _ hxc ↦ absurd (hsub i x c) hxc
      · exact fun hc ↦ absurd (Finset.mem_univ c) hc
    · exact fun m _ hm ↦ Finset.sum_eq_zero fun x _ ↦ by
        rw [hE_diag i m x, ite_eq_right_iff.mpr (fun h ↦ absurd h hm.symm), zero_mul]
    · exact fun hi ↦ absurd (Finset.mem_univ i) hi
  have hM_ent : ∀ (M : Matrix (Σ _ : Fin 5, Fin 1) (DistIdx 1 fun _ ↦ 1) ℝ) (i j : Fin 5),
      ∃ c : Fin (liftedDistDim 1 (fun _ ↦ 1) j),
        (M * rightInvMP (blkDiagE Ebar)) ⟨i, 0⟩ ⟨j, 0⟩ = M ⟨i, 0⟩ ⟨j, c⟩ := fun M i j ↦ by
    let c0 : Fin (liftedDistDim 1 (fun _ ↦ 1) j) := ⟨0, by fin_cases j <;> decide⟩
    refine ⟨c0, ?_⟩
    rw [Matrix.mul_apply, ← Finset.univ_sigma_univ, Finset.sum_sigma, Finset.sum_eq_single j,
      Finset.sum_eq_single c0]
    · simp [hR_ent]
    · exact fun x _ hx ↦ absurd (hsub j x c0) hx
    · exact fun hc ↦ absurd (Finset.mem_univ c0) hc
    · exact fun m _ hm ↦ Finset.sum_eq_zero fun x _ ↦ by
        rw [hR_ent m j x, ite_eq_right_iff.mpr (fun h ↦ absurd h hm), mul_zero]
    · exact fun hj ↦ absurd (Finset.mem_univ j) hj
  have hU_sum := (lem_right_invertible_forward_prop_repaired A B Ebar hE hX_lower hU_lower hslc).1
  have hentry : ∀ j k : Fin 5, j ≤ k →
      U ⟨k, 0⟩ ⟨j, 0⟩ = ∑ m ∈ Finset.Icc j k, K ⟨k, 0⟩ ⟨m, 0⟩ * X ⟨m, 0⟩ ⟨j, 0⟩ := fun j k hjk ↦ by
    change (PhiU * rightInvMP (blkDiagE Ebar)) ⟨k, 0⟩ ⟨j, 0⟩ =
      ∑ m ∈ Finset.Icc j k, K ⟨k, 0⟩ ⟨m, 0⟩ * (PhiX * rightInvMP (blkDiagE Ebar)) ⟨m, 0⟩ ⟨j, 0⟩
    simpa [getBlock_apply, Matrix.sum_apply, Matrix.mul_apply, Fin.sum_univ_one] using
      congrFun (congrFun (hU_sum j k hjk) 0) 0
  have hU31 : U ⟨3, 0⟩ ⟨1, 0⟩ = 1 := by
    obtain ⟨c, hc⟩ := hM_ent PhiU 3 1; rw [show U ⟨3, 0⟩ ⟨1, 0⟩ = _ from hc]; simp [PhiU]
  have hU32 : U ⟨3, 0⟩ ⟨2, 0⟩ = 2 := by
    obtain ⟨c, hc⟩ := hM_ent PhiU 3 2; rw [show U ⟨3, 0⟩ ⟨2, 0⟩ = _ from hc]; simp [PhiU]
  have hU33 : U ⟨3, 0⟩ ⟨3, 0⟩ = 0 := by
    obtain ⟨c, hc⟩ := hM_ent PhiU 3 3; rw [show U ⟨3, 0⟩ ⟨3, 0⟩ = _ from hc]; simp [PhiU]
  have hX_val : ∀ (i j : Fin 5) (hji : j ≤ i) (hi4 : i ≠ 4), X ⟨i, 0⟩ ⟨j, 0⟩ = 1 :=
    fun i j hji hi4 ↦ by
      obtain ⟨c, hc⟩ := hM_ent PhiX i j
      rw [show X ⟨i, 0⟩ ⟨j, 0⟩ = _ from hc]; simp [PhiX, hi4, hji]
  have hX41 : X ⟨4, 0⟩ ⟨1, 0⟩ = 2 := by
    obtain ⟨c, hc⟩ := hM_ent PhiX 4 1; rw [show X ⟨4, 0⟩ ⟨1, 0⟩ = _ from hc]; simp [PhiX]
  have hK33 : K ⟨3, 0⟩ ⟨3, 0⟩ = 0 := by
    have h := hentry 3 3 le_rfl; rw [Finset.Icc_self, Finset.sum_singleton, hU33,
      hX_val 3 3 le_rfl (by decide), mul_one] at h; exact h.symm
  have hK32 : K ⟨3, 0⟩ ⟨2, 0⟩ = 2 := by
    have h := hentry 2 3 (by decide)
    rw [show Finset.Icc (2 : Fin 5) 3 = {2, 3} by decide, Finset.sum_pair (by decide), hU32,
      hX_val 2 2 le_rfl (by decide), hX_val 3 2 (by decide) (by decide), hK33] at h; linarith
  have hK31 : K ⟨3, 0⟩ ⟨1, 0⟩ = -1 := by
    have h := hentry 1 3 (by decide)
    rw [show Finset.Icc (1 : Fin 5) 3 = {1, 2, 3} by decide, Finset.sum_insert (by decide),
      Finset.sum_pair (by decide), hU31, hX_val 1 1 le_rfl (by decide),
      hX_val 2 1 (by decide) (by decide), hX_val 3 1 (by decide) (by decide), hK32, hK33] at h
    linarith
  refine ⟨hX_lower, hU_lower, hslc, ?_, ?_, ?_, ?_⟩ <;>
    intro heq <;> have h00 := congrFun (congrFun heq 0) 0 <;>
    simp only [getBlock_apply, Matrix.mul_apply, Matrix.add_apply, Fin.sum_univ_one] at h00 <;>
    rw [hX_val 3 1 (by decide) (by decide)] at h00 <;>
    (try rw [hU31] at h00) <;> (try rw [hX41] at h00) <;>
    simp [A, B, hK31, hK33] at h00; norm_num at h00

/-- Counterexample showing necessity of factoring `(Φx, Φu)` through `\bar{\mathbf{E}}`: for
`N = 1, nx = nu = 1, Ē_0 = [1, 0]` (right-invertible), causal `(Φx, Φu)` can satisfy the SLC while
having `Φx w = 0` and `Φu w ≠ 0` for some `‖w‖_∞ ≤ 1`, so no matrix `K` satisfies `u = K x`. -/
theorem lem_right_invertible_nonfactoring_counterexample :
    let A : Fin 1 → Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ 0
    let B : Fin 1 → Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ 0
    let nwStage : Fin 1 → ℕ := fun _ ↦ 2
    let Ebar : ∀ j : Fin 1, Matrix (Fin 1) (Fin (nwStage j)) ℝ :=
      fun _ ↦ Matrix.of ![![1, 0]]
    let PhiX : Matrix (StateIdx 1 1) (DistIdx 1 nwStage) ℝ := blkDiagE Ebar
    let PhiU : Matrix (InputIdx 1 1) (DistIdx 1 nwStage) ℝ :=
      Matrix.blockDiagonal' fun i : Fin 2 ↦
        match i with
        | ⟨0, _⟩ => (0 : Matrix (Fin 1) (Fin 1) ℝ)
        | ⟨1, _⟩ => Matrix.of ![![0, 1]]
    let w : DistIdx 1 nwStage → ℝ := fun ⟨i, a⟩ ↦ if i.1 = 1 ∧ a.1 = 1 then 1 else 0
    (∀ j, ∃ R : Matrix (Fin (nwStage j)) (Fin 1) ℝ, Ebar j * R = 1) ∧
      IsBlockLowerTriangular PhiX ∧ IsBlockLowerTriangular PhiU ∧
      SatisfiesSLC A B Ebar PhiX PhiU ∧
      (∀ idx, |w idx| ≤ 1) ∧
      ¬ ∃ K : Matrix (InputIdx 1 1) (StateIdx 1 1) ℝ, PhiU *ᵥ w = K *ᵥ (PhiX *ᵥ w) := by
  intro A B nwStage Ebar PhiX PhiU w
  refine ⟨fun _ ↦ ⟨Matrix.of ![![1], ![0]], by ext i j; fin_cases i; fin_cases j; simp [Ebar]⟩,
    ?_, isBlockLowerTriangular_blockDiagonal' _, ?_,
    fun ⟨i, a⟩ ↦ by dsimp [w]; split_ifs <;> norm_num, ?_⟩
  · dsimp [PhiX]; rw [blkDiagE_def]; exact isBlockLowerTriangular_blockDiagonal' _
  · rw [satisfiesSLC_iff]
    have hA0 : blkDiagA A = 0 := by
      ext ⟨i, a⟩ ⟨j, b⟩; rw [blkDiagA_def]; fin_cases i <;> fin_cases j <;>
        simp [A, Matrix.blockDiagonal'_apply, Fin.snoc]
    have hB0 : blkDiagB B = 0 := by
      ext ⟨i, a⟩ ⟨j, b⟩; rw [blkDiagB_def]; fin_cases i <;> fin_cases j <;>
        simp [B, Matrix.blockDiagonal'_apply, Fin.snoc]
    simp [PhiX, hA0, hB0]
  · rintro ⟨K, hK⟩
    have hXw : PhiX *ᵥ w = 0 := by
      ext ⟨i, a⟩
      rw [Matrix.mulVec, dotProduct, ← Finset.univ_sigma_univ, Finset.sum_sigma]
      refine Finset.sum_eq_zero fun m _ ↦ Finset.sum_eq_zero fun x _ ↦ ?_
      rcases m with ⟨_ | k, hm⟩
      · dsimp [w]; simp
      · have hk0 : k = 0 := by omega
        subst hk0; have ha0 : a = 0 := Subsingleton.elim a 0; subst ha0
        rcases i with ⟨_ | i', hi⟩
        · dsimp [PhiX]; rw [blkDiagE_def, Matrix.blockDiagonal'_apply,
            dite_eq_right_iff.mpr (fun h ↦ by cases h), zero_mul]
        · have hi0 : i' = 0 := by omega
          subst hi0
          have hE1 : PhiX ⟨⟨1, hi⟩, 0⟩ ⟨⟨1, hm⟩, x⟩ = Ebar 0 0 x :=
            blkDiagE_apply_succ Ebar 0 0 x
          rw [hE1]
          have hxlt : x.1 < 2 := by simpa [liftedDistDim, nwStage] using x.2
          rcases (show x.1 = 0 ∨ x.1 = 1 by omega) with hx0 | hx1
          · dsimp [w]; simp [hx0]
          · have hE0 : Ebar 0 0 x = 0 := by
              change (![1, 0] : Fin 2 → ℝ) ⟨x.1, hxlt⟩ = 0
              have : (⟨x.1, hxlt⟩ : Fin 2) = 1 := Fin.ext hx1
              rw [this]; norm_num
            rw [hE0, zero_mul]
    have hUw : (PhiU *ᵥ w) ⟨1, 0⟩ = 1 := by
      let c1 : Fin (liftedDistDim 1 nwStage 1) := ⟨1, by decide⟩
      rw [Matrix.mulVec, dotProduct, ← Finset.univ_sigma_univ, Finset.sum_sigma,
        Finset.sum_eq_single 1, Finset.sum_eq_single c1]
      · have hU1 : PhiU ⟨1, 0⟩ ⟨1, c1⟩ = 1 := by
          dsimp [PhiU]; rw [Matrix.blockDiagonal'_apply]; simp only [dite_true, cast_eq]; rfl
        have hw1 : w ⟨1, c1⟩ = 1 := by simp [w, c1]
        rw [hU1, hw1, mul_one]
      · exact fun x _ hx ↦ by
          have : w ⟨1, x⟩ = 0 := by dsimp [w]; simp [show x.1 ≠ 1 from fun h ↦ hx (Fin.ext h)]
          rw [this, mul_zero]
      · exact fun hc ↦ absurd (Finset.mem_univ c1) hc
      · exact fun m _ hm ↦ Finset.sum_eq_zero fun x _ ↦ by
          have : w ⟨m, x⟩ = 0 := by dsimp [w]; simp [show m.1 ≠ 1 from fun h ↦ hm (Fin.ext h)]
          rw [this, mul_zero]
      · exact fun h1 ↦ absurd (Finset.mem_univ 1) h1
    have h0 := congrFun hK ⟨1, 0⟩
    rw [hXw, Matrix.mulVec_zero, hUw] at h0; norm_num at h0

end LiftedSLS

end Papers.arxiv_2607_01203
