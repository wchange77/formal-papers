module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stephen A Falconer, David J. B. Lloyd,
   Naratip Santitissadeekorn, "Combining Dynamic Mode Decomposition with Ensemble Kalman
   Filtering for Tracking and Forecasting", arXiv:2301.05504 (v1), https://arxiv.org/abs/2301.05504,
   DOI: https://doi.org/10.1016/j.physd.2023.133741. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.CompactSVD
public import PaperLib.LinearAlgebra.Matrix.GeneralizedInverse
public import PaperLib.LinearAlgebra.Quaternion.EckartYoung
public import Mathlib.Algebra.Order.Star.Real

import PaperLib.Analysis.Matrix.BlockSVD
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Dynamic Mode Decomposition (`arXiv:2301.05504v1`)

Formalization of the Dynamic Mode Decomposition (DMD) foundation from Section 2.1 of
Stephen A. Falconer, David J. B. Lloyd, and Naratip Santitissadeekorn, *Combining Dynamic Mode
Decomposition with Ensemble Kalman Filtering for Tracking and Forecasting* (`arXiv:2301.05504v1`,
`dave_template.tex`, lines 146–240).

## Main declarations

- **Snapshot matrices and linear dynamics**:
  `Papers.arxiv_2301_05504.dmdDataMatrix`, `Papers.arxiv_2301_05504.dmdShiftMatrix`,
  `Papers.arxiv_2301_05504.dmdShiftMatrix_eq_mul_dmdDataMatrix`,
  `Papers.arxiv_2301_05504.dmdStateIter`,
  `Papers.arxiv_2301_05504.dmdShiftMatrix_dmdStateIter_eq_mul`.
- **Exact DMD operator and Frobenius least-squares optimality**:
  `Papers.arxiv_2301_05504.dmdExactOperator`,
  `Papers.arxiv_2301_05504.frobenius_norm_sq_sub_mul_eq_sum_col`,
  `Papers.arxiv_2301_05504.frobenius_norm_sq_sub_mul_add_dmdExactOperator`,
  `Papers.arxiv_2301_05504.frobenius_norm_sq_dmdExactOperator_le`,
  `Papers.arxiv_2301_05504.frobenius_norm_sq_sub_mul_eq_dmdExactOperator_iff`,
  `Papers.arxiv_2301_05504.sum_sq_sub_dmdExactOperator_le`.
- **Rank-`r` Eckart–Young optimality and compact SVD pseudoinverse**:
  `Papers.arxiv_2301_05504.frobenius_norm_sq_sub_svdTrunc_le`,
  `Papers.arxiv_2301_05504.pinv_eq_of_compactSVD`,
  `Papers.arxiv_2301_05504.exists_compactSVD_of_rank_le`,
  `Papers.arxiv_2301_05504.exists_compactSVD_of_rank_eq`.
- **Truncated and reduced DMD operators, exact DMD modes, and linear consistency**:
  `Papers.arxiv_2301_05504.dmdTruncOp`, `Papers.arxiv_2301_05504.dmdReducedOp`,
  `Papers.arxiv_2301_05504.dmdReducedOp_eq_conj`,
  `Papers.arxiv_2301_05504.dmdTruncOpComplex`,
  `Papers.arxiv_2301_05504.dmdReducedOpComplex`,
  `Papers.arxiv_2301_05504.dmdReducedOpComplex_eq_conj`,
  `Papers.arxiv_2301_05504.dmdExactMode`, `Papers.arxiv_2301_05504.dmdModeMatrix`,
  `Papers.arxiv_2301_05504.exact_dmd_eigenpair`,
  `Papers.arxiv_2301_05504.exact_dmd_eigenpair_of_conj`,
  `Papers.arxiv_2301_05504.dmdTruncOpComplex_mul_dmdModeMatrix`,
  `Papers.arxiv_2301_05504.dmdTruncOp_eq_dmdExactOperator_of_compactSVD`,
  `Papers.arxiv_2301_05504.dmdExactOperator_mul_eq_shift_of_linearConsistent`,
  `Papers.arxiv_2301_05504.dmdTruncOp_mul_eq_shift_of_linearConsistent`.
- **Mode amplitudes, forecast correction, and `Fin 2` witnesses**:
  `Papers.arxiv_2301_05504.dmdModeAmplitudes`, `Papers.arxiv_2301_05504.dmdPaperForecast`,
  `Papers.arxiv_2301_05504.dmdRepairedForecast`,
  `Papers.arxiv_2301_05504.dmdRepairedForecast_eq_pow_mulVec`,
  `Papers.arxiv_2301_05504.dmdPaperForecast_one_ne_init_fin_two`,
  `Papers.arxiv_2301_05504.dmd_nondegenerate_fin_two_witness`.

## Source correspondence

- `dave_template.tex`, Subsection 2.1 (lines 146–240):
  - `\label{eqn:axk=xk+1}`, `\label{eqn:AX=X'}`:
    `Papers.arxiv_2301_05504.dmdDataMatrix`, `Papers.arxiv_2301_05504.dmdShiftMatrix`,
    `Papers.arxiv_2301_05504.dmdShiftMatrix_eq_mul_dmdDataMatrix`,
    `Papers.arxiv_2301_05504.dmdStateIter`.
  - `\label{eqn:A=X'X+}`: `Papers.arxiv_2301_05504.dmdExactOperator`,
    `Papers.arxiv_2301_05504.frobenius_norm_sq_sub_mul_eq_sum_col`,
    `Papers.arxiv_2301_05504.frobenius_norm_sq_dmdExactOperator_le`,
    `Papers.arxiv_2301_05504.frobenius_norm_sq_sub_mul_eq_dmdExactOperator_iff`,
    `Papers.arxiv_2301_05504.sum_sq_sub_dmdExactOperator_le`.
  - `\label{eqn:X=USV}`, `\label{eqn:X=USVr}`:
    `Papers.arxiv_2301_05504.frobenius_norm_sq_sub_svdTrunc_le`,
    `Papers.arxiv_2301_05504.pinv_eq_of_compactSVD`,
    `Papers.arxiv_2301_05504.exists_compactSVD_of_rank_le`.
  - `\label{eqn:A=XVSU}`, `\label{eqn:A=UXVS}`: `Papers.arxiv_2301_05504.dmdTruncOp`,
    `Papers.arxiv_2301_05504.dmdReducedOp`, `Papers.arxiv_2301_05504.dmdReducedOp_eq_conj`,
    `Papers.arxiv_2301_05504.dmdTruncOpComplex`,
    `Papers.arxiv_2301_05504.dmdReducedOpComplex`,
    `Papers.arxiv_2301_05504.dmdReducedOpComplex_eq_conj`.
  - `\label{eqn:LW}`, `\label{P=XVSW}`: `Papers.arxiv_2301_05504.dmdExactMode`,
    `Papers.arxiv_2301_05504.dmdModeMatrix`, `Papers.arxiv_2301_05504.exact_dmd_eigenpair`,
    `Papers.arxiv_2301_05504.dmdTruncOpComplex_mul_dmdModeMatrix`,
    `Papers.arxiv_2301_05504.dmdTruncOp_eq_dmdExactOperator_of_compactSVD`,
    `Papers.arxiv_2301_05504.dmdTruncOp_mul_eq_shift_of_linearConsistent`.
  - `\label{eqn:b=Px}`, `\label{eqn:x=PLb}`: `Papers.arxiv_2301_05504.dmdModeAmplitudes`,
    `Papers.arxiv_2301_05504.dmdPaperForecast`, `Papers.arxiv_2301_05504.dmdRepairedForecast`,
    `Papers.arxiv_2301_05504.dmdRepairedForecast_eq_pow_mulVec`,
    `Papers.arxiv_2301_05504.dmdPaperForecast_one_ne_init_fin_two`.

## Formalization Notes

- Equation `\label{eqn:x=PLb}` (line 236, repeated at line 341) writes
  `\mathbf{x}_k = \mathbf{\Phi}\mathbf{\Lambda}^k\mathbf{b}` for the trajectory initialized at
  `k = 1` with `\mathbf{b} = \mathbf{\Phi}^+\mathbf{x}_1`. At `k = 1`
  this gives `\mathbf{\Phi}\mathbf{\Lambda}\mathbf{b}`, which differs from `\mathbf{x}_1`
  whenever `\mathbf{\Lambda}` does not act as the identity on `\mathbf{b}`
  (`Papers.arxiv_2301_05504.dmdPaperForecast_one_ne_init_fin_two`). The repaired formula replaces
  `\mathbf{\Lambda}^k` with `\mathbf{\Lambda}^{k-1}` for `1 \le k`
  (`Papers.arxiv_2301_05504.dmdRepairedForecast_eq_pow_mulVec`).
-/

@[expose] public section

namespace Papers.arxiv_2301_05504

open scoped Matrix Matrix.Norms.Frobenius

/-! ### 1. Snapshot matrices and linear state evolution -/

section Snapshots

/-- Snapshot data matrix `X` whose `j`-th column (`0 ≤ j < m - 1`) is state snapshot `x j`. -/
def dmdDataMatrix {n m : ℕ} {R : Type*} (x : Fin m → Fin n → R) :
    Matrix (Fin n) (Fin (m - 1)) R :=
  Matrix.of fun i j ↦ x (Fin.castLE (Nat.sub_le m 1) j) i

/-- Definitional expansion of `Papers.arxiv_2301_05504.dmdDataMatrix`. -/
theorem dmdDataMatrix_def {n m : ℕ} {R : Type*} (x : Fin m → Fin n → R) :
    dmdDataMatrix x = Matrix.of fun i j ↦ x (Fin.castLE (Nat.sub_le m 1) j) i := rfl

@[simp, grind =]
theorem dmdDataMatrix_apply {n m : ℕ} {R : Type*} (x : Fin m → Fin n → R)
    (i : Fin n) (j : Fin (m - 1)) :
    dmdDataMatrix x i j = x (Fin.castLE (Nat.sub_le m 1) j) i := rfl

/-- Shifted snapshot matrix `X'` whose `j`-th column (`0 ≤ j < m - 1`) is state snapshot
`x (j + 1)`. -/
def dmdShiftMatrix {n m : ℕ} {R : Type*} (x : Fin m → Fin n → R) :
    Matrix (Fin n) (Fin (m - 1)) R :=
  Matrix.of fun i j ↦ x ⟨j.1 + 1, by omega⟩ i

/-- Definitional expansion of `Papers.arxiv_2301_05504.dmdShiftMatrix`. -/
theorem dmdShiftMatrix_def {n m : ℕ} {R : Type*} (x : Fin m → Fin n → R) :
    dmdShiftMatrix x = Matrix.of fun i j ↦ x ⟨j.1 + 1, by omega⟩ i := rfl

@[simp, grind =]
theorem dmdShiftMatrix_apply {n m : ℕ} {R : Type*} (x : Fin m → Fin n → R)
    (i : Fin n) (j : Fin (m - 1)) :
    dmdShiftMatrix x i j = x ⟨j.1 + 1, by omega⟩ i := rfl

/-- If consecutive snapshots satisfy `x (j + 1) = A *ᵥ x j`, then `X' = A * X`. -/
theorem dmdShiftMatrix_eq_mul_dmdDataMatrix {R : Type*} [Semiring R] {n m : ℕ}
    (A : Matrix (Fin n) (Fin n) R) (x : Fin m → Fin n → R)
    (hx : ∀ j : Fin (m - 1),
      x ⟨j.1 + 1, by omega⟩ = A *ᵥ x (Fin.castLE (Nat.sub_le m 1) j)) :
    dmdShiftMatrix x = A * dmdDataMatrix x := by
  ext i j
  rw [dmdShiftMatrix_apply, Matrix.mul_apply, hx j, Matrix.mulVec, dotProduct]
  simp only [dmdDataMatrix_apply]

/-- Linear state iteration `A ^ k *ᵥ x₀` after `k` discrete time steps. -/
def dmdStateIter {n : ℕ} {R : Type*} [Semiring R] (A : Matrix (Fin n) (Fin n) R)
    (x₀ : Fin n → R) (k : ℕ) : Fin n → R :=
  (A ^ k) *ᵥ x₀

/-- Definitional expansion of `Papers.arxiv_2301_05504.dmdStateIter`. -/
theorem dmdStateIter_def {n : ℕ} {R : Type*} [Semiring R] (A : Matrix (Fin n) (Fin n) R)
    (x₀ : Fin n → R) (k : ℕ) :
    dmdStateIter A x₀ k = (A ^ k) *ᵥ x₀ := rfl

@[simp, grind =]
theorem dmdStateIter_zero {n : ℕ} {R : Type*} [Semiring R] (A : Matrix (Fin n) (Fin n) R)
    (x₀ : Fin n → R) :
    dmdStateIter A x₀ 0 = x₀ := by
  simp [dmdStateIter_def]

@[simp, grind =]
theorem dmdStateIter_succ {n : ℕ} {R : Type*} [Semiring R] (A : Matrix (Fin n) (Fin n) R)
    (x₀ : Fin n → R) (k : ℕ) :
    dmdStateIter A x₀ (k + 1) = A *ᵥ dmdStateIter A x₀ k := by
  rw [dmdStateIter_def, dmdStateIter_def, pow_succ', Matrix.mulVec_mulVec]

/-- Snapshots generated by `Papers.arxiv_2301_05504.dmdStateIter A x₀` satisfy `X' = A * X`. -/
theorem dmdShiftMatrix_dmdStateIter_eq_mul {R : Type*} [Semiring R] {n m : ℕ}
    (A : Matrix (Fin n) (Fin n) R) (x₀ : Fin n → R) :
    dmdShiftMatrix (fun k : Fin m ↦ dmdStateIter A x₀ k.1) =
      A * dmdDataMatrix (fun k : Fin m ↦ dmdStateIter A x₀ k.1) :=
  dmdShiftMatrix_eq_mul_dmdDataMatrix A _ fun j ↦ dmdStateIter_succ A x₀ j.1

end Snapshots

/-! ### 2. Exact DMD operator and global Frobenius least-squares optimality -/

section ExactDMD

/-- Exact DMD best-fit linear operator `X' * X.pinv`. -/
noncomputable def dmdExactOperator {n q : ℕ} (X X' : Matrix (Fin n) (Fin q) ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  X' * X.pinv

/-- Definitional expansion of `Papers.arxiv_2301_05504.dmdExactOperator`. -/
theorem dmdExactOperator_def {n q : ℕ} (X X' : Matrix (Fin n) (Fin q) ℝ) :
    dmdExactOperator X X' = X' * X.pinv := rfl

/-- Squared Frobenius residual equals the sum of squared Euclidean norms of column residuals. -/
theorem frobenius_norm_sq_sub_mul_eq_sum_col {n q : ℕ}
    (X X' : Matrix (Fin n) (Fin q) ℝ) (A : Matrix (Fin n) (Fin n) ℝ) :
    ‖X' - A * X‖ ^ 2 =
      ∑ j : Fin q,
        ‖WithLp.toLp 2 (fun i ↦ X' i j) -
          A.toEuclideanLin (WithLp.toLp 2 (fun i ↦ X i j))‖ ^ 2 := by
  rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow,
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity)]
  simp only [Real.rpow_two, Matrix.sub_apply, Matrix.mul_apply, Real.norm_eq_abs, sq_abs]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [EuclideanSpace.norm_sq_eq]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [PiLp.sub_apply, Matrix.toEuclideanLin, Matrix.toLpLin_apply,
    Matrix.mulVec, dotProduct, Real.norm_eq_abs, sq_abs]

private lemma frobenius_norm_sq_eq_sum_row {n q : ℕ} (M : Matrix (Fin n) (Fin q) ℝ) :
    ‖M‖ ^ 2 = ∑ i : Fin n, ‖WithLp.toLp 2 (fun j ↦ M i j)‖ ^ 2 := by
  rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow,
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity)]
  simp only [Real.rpow_two]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [EuclideanSpace.norm_sq_eq]

private lemma row_sub_mul_eq_toEuclideanLin {n q : ℕ}
    (X X' : Matrix (Fin n) (Fin q) ℝ) (A : Matrix (Fin n) (Fin n) ℝ) (i : Fin n) :
    WithLp.toLp 2 (fun j ↦ (X' - A * X) i j) =
      -(Xᵀ.toEuclideanLin (WithLp.toLp 2 (fun k ↦ A i k)) -
        WithLp.toLp 2 (fun j ↦ X' i j)) := by
  ext j
  simp only [PiLp.sub_apply, Matrix.sub_apply, Matrix.toEuclideanLin, Matrix.toLpLin_apply,
    Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.mul_apply, neg_sub]
  congr 1
  exact Finset.sum_congr rfl fun k _ ↦ mul_comm (A i k) (X k j)

private lemma row_dmdExactOperator_eq_toEuclideanLin {n q : ℕ}
    (X X' : Matrix (Fin n) (Fin q) ℝ) (i : Fin n) :
    WithLp.toLp 2 (fun k ↦ dmdExactOperator X X' i k) =
      Xᵀ.pinv.toEuclideanLin (WithLp.toLp 2 (fun j ↦ X' i j)) := by
  have hpinv : Xᵀ.pinv = X.pinvᵀ := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using Matrix.pinv_conjTranspose X
  ext k
  rw [dmdExactOperator_def, hpinv]
  simp only [WithLp.ofLp_toLp, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec,
    dotProduct, Matrix.transpose_apply, Matrix.mul_apply]
  exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _

/-- Pythagorean Frobenius decomposition around `Papers.arxiv_2301_05504.dmdExactOperator`. -/
theorem frobenius_norm_sq_sub_mul_add_dmdExactOperator {n q : ℕ}
    (X X' : Matrix (Fin n) (Fin q) ℝ) (A : Matrix (Fin n) (Fin n) ℝ) :
    ‖X' - dmdExactOperator X X' * X‖ ^ 2 +
        ‖A * X - dmdExactOperator X X' * X‖ ^ 2 =
      ‖X' - A * X‖ ^ 2 := by
  rw [frobenius_norm_sq_eq_sum_row, frobenius_norm_sq_eq_sum_row, frobenius_norm_sq_eq_sum_row,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  let b : EuclideanSpace ℝ (Fin q) := WithLp.toLp 2 (fun j ↦ X' i j)
  let x : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (fun k ↦ A i k)
  have h1 : ‖WithLp.toLp 2 (fun j ↦ (X' - dmdExactOperator X X' * X) i j)‖ =
      ‖Xᵀ.toEuclideanLin (Xᵀ.pinv.toEuclideanLin b) - b‖ := by
    rw [row_sub_mul_eq_toEuclideanLin, norm_neg, row_dmdExactOperator_eq_toEuclideanLin]
  have h2 : ‖WithLp.toLp 2 (fun j ↦ (A * X - dmdExactOperator X X' * X) i j)‖ =
      ‖Xᵀ.toEuclideanLin x - Xᵀ.toEuclideanLin (Xᵀ.pinv.toEuclideanLin b)‖ := by
    rw [← row_dmdExactOperator_eq_toEuclideanLin]
    congr 1; ext j
    simp only [PiLp.sub_apply, Matrix.sub_apply, Matrix.mul_apply,
      Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
      Matrix.transpose_apply]
    congr 1 <;> exact Finset.sum_congr rfl fun k _ ↦ mul_comm _ _
  have h3 : ‖WithLp.toLp 2 (fun j ↦ (X' - A * X) i j)‖ = ‖Xᵀ.toEuclideanLin x - b‖ := by
    rw [row_sub_mul_eq_toEuclideanLin, norm_neg]
  rw [h1, h2, h3]
  exact (Matrix.isLeastSquaresInverse_pinv Xᵀ).norm_toEuclideanLin_sub_sq_add b x

/-- Global Frobenius least-squares optimality of `Papers.arxiv_2301_05504.dmdExactOperator`. -/
theorem frobenius_norm_sq_dmdExactOperator_le {n q : ℕ}
    (X X' : Matrix (Fin n) (Fin q) ℝ) (A : Matrix (Fin n) (Fin n) ℝ) :
    ‖X' - dmdExactOperator X X' * X‖ ^ 2 ≤ ‖X' - A * X‖ ^ 2 := by
  rw [frobenius_norm_sq_eq_sum_row, frobenius_norm_sq_eq_sum_row]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  let b : EuclideanSpace ℝ (Fin q) := WithLp.toLp 2 (fun j ↦ X' i j)
  let x : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (fun k ↦ A i k)
  rw [row_sub_mul_eq_toEuclideanLin, norm_neg, row_sub_mul_eq_toEuclideanLin, norm_neg,
    row_dmdExactOperator_eq_toEuclideanLin]
  exact pow_le_pow_left₀ (norm_nonneg _)
    ((Matrix.isLeastSquaresInverse_pinv Xᵀ).norm_toEuclideanLin_sub_le b x) 2

/-- Characterization of all Frobenius least-squares minimizers of `A ↦ ‖X' - A * X‖ ^ 2`. -/
theorem frobenius_norm_sq_sub_mul_eq_dmdExactOperator_iff {n q : ℕ}
    (X X' : Matrix (Fin n) (Fin q) ℝ) (A : Matrix (Fin n) (Fin n) ℝ) :
    ‖X' - A * X‖ ^ 2 = ‖X' - dmdExactOperator X X' * X‖ ^ 2 ↔
      A * X = dmdExactOperator X X' * X := by
  refine ⟨fun heq ↦ ?_, fun hAX ↦ by rw [hAX]⟩
  have hpy := frobenius_norm_sq_sub_mul_add_dmdExactOperator X X' A
  rw [heq] at hpy
  have hzero : ‖A * X - dmdExactOperator X X' * X‖ ^ 2 = 0 := by linarith
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hzero))

/-- Snapshot-sum least-squares optimality of `Papers.arxiv_2301_05504.dmdExactOperator` on
`dmdDataMatrix` and `dmdShiftMatrix`. -/
theorem sum_sq_sub_dmdExactOperator_le {n m : ℕ}
    (x : Fin m → Fin n → ℝ) (A : Matrix (Fin n) (Fin n) ℝ) :
    ∑ j : Fin (m - 1),
        ‖WithLp.toLp 2 (x ⟨j.1 + 1, by omega⟩) -
          (dmdExactOperator (dmdDataMatrix x) (dmdShiftMatrix x)).toEuclideanLin
            (WithLp.toLp 2 (x (Fin.castLE (Nat.sub_le m 1) j)))‖ ^ 2 ≤
      ∑ j : Fin (m - 1),
        ‖WithLp.toLp 2 (x ⟨j.1 + 1, by omega⟩) -
          A.toEuclideanLin (WithLp.toLp 2 (x (Fin.castLE (Nat.sub_le m 1) j)))‖ ^ 2 := by
  have hle := frobenius_norm_sq_dmdExactOperator_le (dmdDataMatrix x) (dmdShiftMatrix x) A
  rwa [frobenius_norm_sq_sub_mul_eq_sum_col, frobenius_norm_sq_sub_mul_eq_sum_col] at hle

end ExactDMD

/-! ### 3. Rank-`r` Eckart–Young optimality and compact SVD pseudoinverse -/

section SVDAndTrunc

/-- Rank-`r` Frobenius Eckart–Young optimality from an ordered SVD of `X`. -/
theorem frobenius_norm_sq_sub_svdTrunc_le {n q : ℕ}
    {X B : Matrix (Fin n) (Fin q) ℝ}
    {U : Matrix (Fin n) (Fin n) ℝ} {V : Matrix (Fin q) (Fin q) ℝ}
    {σ : Fin (min n q) → ℝ}
    (hU : U ∈ unitary (Matrix (Fin n) (Fin n) ℝ))
    (hV : V ∈ unitary (Matrix (Fin q) (Fin q) ℝ))
    (hanti : Antitone σ) (hnn : ∀ i, 0 ≤ σ i)
    (hX : X = U * Matrix.rectDiagonal n q σ * Vᴴ)
    {r : ℕ} (hB : B.rank ≤ r) :
    ‖X - Matrix.svdTrunc U (fun i ↦ σ i) V r‖ ^ 2 ≤ ‖X - B‖ ^ 2 := by
  have hX' : X = U * Matrix.rectDiagonal n q (fun i ↦ ((σ i : ℝ) : ℝ)) * Vᴴ := by
    simpa only [RCLike.ofReal_real_eq_id, id_eq] using hX
  have htrunc := Matrix.frobenius_norm_sq_sub_svdTrunc_eq hU hV hX' r
  simp only [RCLike.ofReal_real_eq_id, id_eq] at htrunc
  rw [htrunc]
  have hsing : ∀ i : Fin (min n q), (Matrix.toEuclideanLin X).singularValues i = σ i :=
    fun i ↦ Matrix.singularValues_toEuclideanLin_of_ordered_svd hU hV hanti hnn hX' i
  have hsum :
      ∑ i ∈ Finset.univ.filter (fun i : Fin (min n q) ↦ r ≤ (i : ℕ)), (σ i) ^ 2 =
        ∑ i ∈ Finset.Ico r (min n q), ((Matrix.toEuclideanLin X).singularValues i) ^ 2 := by
    refine Finset.sum_bij (fun i _ ↦ (i : ℕ))
      (fun i hi ↦ Finset.mem_Ico.mpr ⟨(Finset.mem_filter.mp hi).2, i.isLt⟩)
      (fun _ _ _ _ h ↦ Fin.ext h)
      (fun k hk ↦ ⟨⟨k, (Finset.mem_Ico.mp hk).2⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_Ico.mp hk).1⟩, rfl⟩)
      (fun i _ ↦ by rw [hsing i])
  rw [hsum]
  exact Matrix.frobenius_norm_sq_sub_le_of_rank_le X B hB

/-- Closed-form Moore–Penrose pseudoinverse of a matrix from a compact SVD with positive singular
values. -/
theorem pinv_eq_of_compactSVD {n q r : ℕ} {D : Matrix.CompactSVD n q r}
    {X : Matrix (Fin n) (Fin q) ℝ} (hD : D.IsCompactSVD X) (hs : ∀ i, 0 < D.s i) :
    X.pinv = D.V * Matrix.diagonal (fun i ↦ (D.s i)⁻¹) * D.Uᵀ := by
  rw [Matrix.pinv_eq_iff_isMoorePenroseInverse, Matrix.isMoorePenroseInverse_iff]
  obtain ⟨hU, hV, _, hX⟩ := (D.isCompactSVD_iff X).mp hD
  rw [Matrix.CompactSVD.eval_def] at hX
  have hdd' : Matrix.diagonal D.s * Matrix.diagonal (fun i ↦ (D.s i)⁻¹) = 1 := by
    rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    exact congrArg Matrix.diagonal (funext fun i ↦ mul_inv_cancel₀ (hs i).ne')
  have hd'd : Matrix.diagonal (fun i ↦ (D.s i)⁻¹) * Matrix.diagonal D.s = 1 := by
    rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    exact congrArg Matrix.diagonal (funext fun i ↦ inv_mul_cancel₀ (hs i).ne')
  let G : Matrix (Fin q) (Fin n) ℝ := D.V * Matrix.diagonal (fun i ↦ (D.s i)⁻¹) * D.Uᵀ
  have hXG : X * G = D.U * D.Uᵀ := calc
    X * G = D.U * Matrix.diagonal D.s * (D.Vᵀ * D.V) *
        Matrix.diagonal (fun i ↦ (D.s i)⁻¹) * D.Uᵀ := by
      rw [hX]; simp only [G, Matrix.mul_assoc]
    _ = D.U * (Matrix.diagonal D.s * Matrix.diagonal (fun i ↦ (D.s i)⁻¹)) * D.Uᵀ := by
      rw [hV, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    _ = D.U * D.Uᵀ := by rw [hdd', Matrix.mul_one]
  have hGX : G * X = D.V * D.Vᵀ := calc
    G * X = D.V * Matrix.diagonal (fun i ↦ (D.s i)⁻¹) * (D.Uᵀ * D.U) *
        Matrix.diagonal D.s * D.Vᵀ := by
      rw [hX]; simp only [G, Matrix.mul_assoc]
    _ = D.V * (Matrix.diagonal (fun i ↦ (D.s i)⁻¹) * Matrix.diagonal D.s) * D.Vᵀ := by
      rw [hU, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    _ = D.V * D.Vᵀ := by rw [hd'd, Matrix.mul_one]
  refine ⟨?_, ?_, ?_, ?_⟩
  · calc X * G * X = D.U * (D.Uᵀ * D.U) * Matrix.diagonal D.s * D.Vᵀ := by
          rw [hXG, hX]; simp only [Matrix.mul_assoc]
      _ = X := by rw [hU, Matrix.mul_one, hX]
  · calc G * X * G = D.V * (D.Vᵀ * D.V) * Matrix.diagonal (fun i ↦ (D.s i)⁻¹) * D.Uᵀ := by
          rw [hGX]; simp only [G, Matrix.mul_assoc]
      _ = G := by rw [hV, Matrix.mul_one]
  · rw [hXG]; exact Matrix.isHermitian_mul_conjTranspose_self D.U
  · rw [hGX]; exact Matrix.isHermitian_mul_conjTranspose_self D.V

/-- When `X.rank ≤ r` and `r ≤ min n q`, truncating an ordered SVD of `X` yields an exact
rank-`r` compact SVD of `X` because all singular values above `X.rank` vanish. -/
theorem exists_compactSVD_of_rank_le {n q r : ℕ} (X : Matrix (Fin n) (Fin q) ℝ)
    (hrank : X.rank ≤ r) (hr : r ≤ min n q) :
    ∃ D : Matrix.CompactSVD n q r, D.IsCompactSVD X ∧ Antitone D.s ∧
      ∀ i : Fin r, (i : ℕ) < X.rank → 0 < D.s i := by
  obtain ⟨U, V, hU, hV, hX⟩ := Matrix.exists_ordered_svd_rclike X
  simp only [RCLike.ofReal_real_eq_id, id_eq] at hX
  have hrn : r ≤ n := hr.trans (min_le_left n q)
  have hrq : r ≤ q := hr.trans (min_le_right n q)
  let U_r : Matrix (Fin n) (Fin r) ℝ := U.submatrix id (Fin.castLE hrn)
  let V_r : Matrix (Fin q) (Fin r) ℝ := V.submatrix id (Fin.castLE hrq)
  let σ : Fin r → ℝ := fun k ↦ (Matrix.toEuclideanLin X).singularValues k
  let D : Matrix.CompactSVD n q r := ⟨U_r, σ, V_r⟩
  have hsub {p : ℕ} (hp : r ≤ p) {Q : Matrix (Fin p) (Fin p) ℝ}
      (hQ : Q ∈ unitary (Matrix (Fin p) (Fin p) ℝ)) :
      (Q.submatrix id (Fin.castLE hp))ᵀ * Q.submatrix id (Fin.castLE hp) = 1 := by
    have hQQ : Qᵀ * Q = 1 := by
      simpa only [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
        Unitary.star_mul_self_of_mem hQ
    ext a b
    have hab := congrFun (congrFun hQQ (Fin.castLE hp a)) (Fin.castLE hp b)
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.submatrix_apply, id_eq,
      Matrix.one_apply] at hab ⊢
    simpa only [(Fin.castLE_injective hp).eq_iff] using hab
  have hU_r : U_rᵀ * U_r = 1 := hsub hrn hU
  have hV_r : V_rᵀ * V_r = 1 := hsub hrq hV
  have hnn : ∀ i : Fin r, 0 ≤ D.s i := fun i ↦
    (Matrix.toEuclideanLin X).singularValues_nonneg i
  have hanti : Antitone D.s := fun i j hij ↦
    (Matrix.toEuclideanLin X).singularValues_antitone hij
  have hpos : ∀ i : Fin r, (i : ℕ) < X.rank → 0 < D.s i := fun i hi ↦
    lt_of_le_of_ne (hnn i) (Ne.symm fun h0 ↦
      Nat.not_le_of_gt hi <| by
        rw [Matrix.rank_eq_finrank_range_toEuclideanLin]
        exact ((Matrix.toEuclideanLin X).singularValues_eq_zero_iff_le_finrank_range).mp h0)
  have hD_eval : X = D.eval := by
    ext i j
    have hXij := congrFun (congrFun hX i) j
    rw [Matrix.mul_apply] at hXij
    have hleft : ∀ b : Fin q,
        (U * Matrix.rectDiagonal n q fun k : Fin (min n q) ↦
          (Matrix.toEuclideanLin X).singularValues k) i b =
          if hb : (b : ℕ) < r then
            U i ⟨b.1, lt_of_lt_of_le hb hrn⟩ * (Matrix.toEuclideanLin X).singularValues b
          else 0 := by
      intro b
      rw [Matrix.mul_rectDiagonal_apply]
      by_cases hr' : (b : ℕ) < r
      · rw [dite_eq_left ⟨lt_of_lt_of_le hr' hrn, lt_of_lt_of_le hr' hr⟩, dite_eq_left hr']
      · rw [dite_eq_right hr']
        split_ifs with hb
        · have hzero : (Matrix.toEuclideanLin X).singularValues b = 0 := by
            rw [LinearMap.singularValues_eq_zero_iff_le_finrank_range,
              ← Matrix.rank_eq_finrank_range_toEuclideanLin]
            exact hrank.trans (not_lt.mp hr')
          rw [hzero, mul_zero]
        · rfl
    let g : ℕ → ℝ := fun k ↦
      if hk : k < r then
        U i ⟨k, lt_of_lt_of_le hk hrn⟩ * (Matrix.toEuclideanLin X).singularValues k *
          V j ⟨k, lt_of_lt_of_le hk hrq⟩
      else 0
    have hleft' : ∀ b : Fin q,
        (U * Matrix.rectDiagonal n q fun k : Fin (min n q) ↦
          (Matrix.toEuclideanLin X).singularValues k) i b * Vᴴ b j = g b.1 := by
      intro b; rw [hleft b]
      split_ifs with hb
      · simp only [g, dite_eq_left hb, Matrix.conjTranspose_apply, star_trivial]
      · simp only [g, dite_eq_right hb, zero_mul]
    have hD_sum : ∑ k : Fin r, D.U i k * D.s k * D.V j k = ∑ k ∈ Finset.range r, g k := by
      rw [← Fin.sum_univ_eq_sum_range g r]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp only [g, dite_eq_left k.isLt, D, U_r, V_r, σ, Matrix.submatrix_apply, id_eq]; rfl
    rw [Matrix.CompactSVD.eval_apply, hD_sum]
    simp_rw [hleft'] at hXij
    rw [hXij, Fin.sum_univ_eq_sum_range g q]
    symm
    exact Finset.sum_subset (Finset.range_mono hrq) fun k _ hkr ↦
      dite_eq_right fun h ↦ hkr (Finset.mem_range.mpr h)
  exact ⟨D, (D.isCompactSVD_iff X).mpr ⟨hU_r, hV_r, hnn, hD_eval⟩, hanti, hpos⟩

/-- Every real matrix admits a compact SVD of rank `X.rank` with strictly positive ordered
singular values. -/
theorem exists_compactSVD_of_rank_eq {n q : ℕ} (X : Matrix (Fin n) (Fin q) ℝ) :
    ∃ D : Matrix.CompactSVD n q X.rank, D.IsCompactSVD X ∧ Antitone D.s ∧ ∀ i, 0 < D.s i := by
  have hr : X.rank ≤ min n q :=
    le_min (by simpa only [Fintype.card_fin] using X.rank_le_card_height)
      (by simpa only [Fintype.card_fin] using X.rank_le_card_width)
  obtain ⟨D, hD, hanti, hpos⟩ := exists_compactSVD_of_rank_le X le_rfl hr
  exact ⟨D, hD, hanti, fun i ↦ hpos i i.isLt⟩

end SVDAndTrunc

/-! ### 4. Truncated and reduced DMD operators, exact DMD modes, and linear consistency -/

section TruncatedAndExactDMD

/-- Rank-`r` truncated DMD operator `A_r = X' * V_r * diagonal (σ⁻¹) * U_rᵀ`. -/
noncomputable def dmdTruncOp {n q r : ℕ} (X' : Matrix (Fin n) (Fin q) ℝ)
    (U_r : Matrix (Fin n) (Fin r) ℝ) (σ : Fin r → ℝ) (V_r : Matrix (Fin q) (Fin r) ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  X' * V_r * Matrix.diagonal (fun i ↦ (σ i)⁻¹) * U_rᵀ

/-- Definitional expansion of `Papers.arxiv_2301_05504.dmdTruncOp`. -/
theorem dmdTruncOp_def {n q r : ℕ} (X' : Matrix (Fin n) (Fin q) ℝ)
    (U_r : Matrix (Fin n) (Fin r) ℝ) (σ : Fin r → ℝ) (V_r : Matrix (Fin q) (Fin r) ℝ) :
    dmdTruncOp X' U_r σ V_r = X' * V_r * Matrix.diagonal (fun i ↦ (σ i)⁻¹) * U_rᵀ := rfl

/-- Reduced `r × r` DMD operator `tildeA = U_rᵀ * X' * V_r * diagonal (σ⁻¹)`. -/
noncomputable def dmdReducedOp {n q r : ℕ} (X' : Matrix (Fin n) (Fin q) ℝ)
    (U_r : Matrix (Fin n) (Fin r) ℝ) (σ : Fin r → ℝ) (V_r : Matrix (Fin q) (Fin r) ℝ) :
    Matrix (Fin r) (Fin r) ℝ :=
  U_rᵀ * X' * V_r * Matrix.diagonal (fun i ↦ (σ i)⁻¹)

/-- Definitional expansion of `Papers.arxiv_2301_05504.dmdReducedOp`. -/
theorem dmdReducedOp_def {n q r : ℕ} (X' : Matrix (Fin n) (Fin q) ℝ)
    (U_r : Matrix (Fin n) (Fin r) ℝ) (σ : Fin r → ℝ) (V_r : Matrix (Fin q) (Fin r) ℝ) :
    dmdReducedOp X' U_r σ V_r = U_rᵀ * X' * V_r * Matrix.diagonal (fun i ↦ (σ i)⁻¹) := rfl

/-- Projection identity: when `U_rᵀ * U_r = 1`, the reduced DMD operator equals the orthogonal
conjugation `U_rᵀ * dmdTruncOp X' U_r σ V_r * U_r`. -/
theorem dmdReducedOp_eq_conj {n q r : ℕ} (X' : Matrix (Fin n) (Fin q) ℝ)
    {U_r : Matrix (Fin n) (Fin r) ℝ} (σ : Fin r → ℝ) (V_r : Matrix (Fin q) (Fin r) ℝ)
    (hU : U_rᵀ * U_r = 1) :
    dmdReducedOp X' U_r σ V_r = U_rᵀ * dmdTruncOp X' U_r σ V_r * U_r := by
  rw [dmdReducedOp_def, dmdTruncOp_def]
  simp only [Matrix.mul_assoc, hU, Matrix.mul_one]

/-- Complex rank-`r` truncated DMD operator `A_r = X' * V_r * diagonal (σ⁻¹) * U_rᴴ`. -/
noncomputable def dmdTruncOpComplex {n q r : ℕ} (X' : Matrix (Fin n) (Fin q) ℂ)
    (U_r : Matrix (Fin n) (Fin r) ℂ) (σ : Fin r → ℂ) (V_r : Matrix (Fin q) (Fin r) ℂ) :
    Matrix (Fin n) (Fin n) ℂ :=
  X' * V_r * Matrix.diagonal (fun i ↦ (σ i)⁻¹) * U_rᴴ

/-- Definitional expansion of `Papers.arxiv_2301_05504.dmdTruncOpComplex`. -/
theorem dmdTruncOpComplex_def {n q r : ℕ} (X' : Matrix (Fin n) (Fin q) ℂ)
    (U_r : Matrix (Fin n) (Fin r) ℂ) (σ : Fin r → ℂ) (V_r : Matrix (Fin q) (Fin r) ℂ) :
    dmdTruncOpComplex X' U_r σ V_r = X' * V_r * Matrix.diagonal (fun i ↦ (σ i)⁻¹) * U_rᴴ := rfl

/-- Complex reduced `r × r` DMD operator `tildeA = U_rᴴ * X' * V_r * diagonal (σ⁻¹)`. -/
noncomputable def dmdReducedOpComplex {n q r : ℕ} (X' : Matrix (Fin n) (Fin q) ℂ)
    (U_r : Matrix (Fin n) (Fin r) ℂ) (σ : Fin r → ℂ) (V_r : Matrix (Fin q) (Fin r) ℂ) :
    Matrix (Fin r) (Fin r) ℂ :=
  U_rᴴ * X' * V_r * Matrix.diagonal (fun i ↦ (σ i)⁻¹)

/-- Definitional expansion of `Papers.arxiv_2301_05504.dmdReducedOpComplex`. -/
theorem dmdReducedOpComplex_def {n q r : ℕ} (X' : Matrix (Fin n) (Fin q) ℂ)
    (U_r : Matrix (Fin n) (Fin r) ℂ) (σ : Fin r → ℂ) (V_r : Matrix (Fin q) (Fin r) ℂ) :
    dmdReducedOpComplex X' U_r σ V_r =
      U_rᴴ * X' * V_r * Matrix.diagonal (fun i ↦ (σ i)⁻¹) := rfl

/-- Complex projection identity: when `U_rᴴ * U_r = 1`, `dmdReducedOpComplex` equals
`U_rᴴ * dmdTruncOpComplex X' U_r σ V_r * U_r`. -/
theorem dmdReducedOpComplex_eq_conj {n q r : ℕ} (X' : Matrix (Fin n) (Fin q) ℂ)
    {U_r : Matrix (Fin n) (Fin r) ℂ} (σ : Fin r → ℂ) (V_r : Matrix (Fin q) (Fin r) ℂ)
    (hU : U_rᴴ * U_r = 1) :
    dmdReducedOpComplex X' U_r σ V_r = U_rᴴ * dmdTruncOpComplex X' U_r σ V_r * U_r := by
  rw [dmdReducedOpComplex_def, dmdTruncOpComplex_def]
  simp only [Matrix.mul_assoc, hU, Matrix.mul_one]

private lemma map_diagonal_inv_ofReal {r : ℕ} (σ : Fin r → ℝ) :
    (Matrix.diagonal fun i ↦ (σ i)⁻¹).map Complex.ofReal =
      Matrix.diagonal (fun i ↦ ((σ i : ℂ))⁻¹) := by
  ext i j; by_cases hij : i = j <;> simp [hij]

private lemma map_transpose_ofReal {a b : ℕ} (M : Matrix (Fin a) (Fin b) ℝ) :
    Mᵀ.map Complex.ofReal = (M.map Complex.ofReal)ᴴ := by
  ext i j; simp [Matrix.conjTranspose_apply, Matrix.transpose_apply]

/-- Embedding a real matrix `dmdTruncOp` into `ℂ` matches `dmdTruncOpComplex` of the embedded
factors. -/
theorem dmdTruncOpComplex_map_ofReal {n q r : ℕ} (X' : Matrix (Fin n) (Fin q) ℝ)
    (U_r : Matrix (Fin n) (Fin r) ℝ) (σ : Fin r → ℝ) (V_r : Matrix (Fin q) (Fin r) ℝ) :
    (dmdTruncOp X' U_r σ V_r).map Complex.ofReal =
      dmdTruncOpComplex (X'.map Complex.ofReal) (U_r.map Complex.ofReal)
        (fun i ↦ (σ i : ℂ)) (V_r.map Complex.ofReal) := by
  rw [dmdTruncOp_def, dmdTruncOpComplex_def]
  change Complex.ofRealHom.mapMatrix _ = _
  simp only [RingHom.mapMatrix_apply, Matrix.map_mul]
  change ((X'.map Complex.ofReal * V_r.map Complex.ofReal) *
      (Matrix.diagonal fun i ↦ (σ i)⁻¹).map Complex.ofReal) * U_rᵀ.map Complex.ofReal = _
  rw [map_diagonal_inv_ofReal, map_transpose_ofReal]

/-- Embedding a real matrix `dmdReducedOp` into `ℂ` matches `dmdReducedOpComplex` of the
embedded factors. -/
theorem dmdReducedOpComplex_map_ofReal {n q r : ℕ} (X' : Matrix (Fin n) (Fin q) ℝ)
    (U_r : Matrix (Fin n) (Fin r) ℝ) (σ : Fin r → ℝ) (V_r : Matrix (Fin q) (Fin r) ℝ) :
    (dmdReducedOp X' U_r σ V_r).map Complex.ofReal =
      dmdReducedOpComplex (X'.map Complex.ofReal) (U_r.map Complex.ofReal)
        (fun i ↦ (σ i : ℂ)) (V_r.map Complex.ofReal) := by
  rw [dmdReducedOp_def, dmdReducedOpComplex_def]
  change Complex.ofRealHom.mapMatrix _ = _
  simp only [RingHom.mapMatrix_apply, Matrix.map_mul]
  change ((U_rᵀ.map Complex.ofReal * X'.map Complex.ofReal) * V_r.map Complex.ofReal) *
      (Matrix.diagonal fun i ↦ (σ i)⁻¹).map Complex.ofReal = _
  rw [map_transpose_ofReal, map_diagonal_inv_ofReal]

/-- Single exact DMD spatial mode `φ = (X' * V_r * diagonal (σ⁻¹)) *ᵥ w` associated to an
eigenvector `w` of `tildeA`. -/
noncomputable def dmdExactMode {n q r : ℕ} (X' : Matrix (Fin n) (Fin q) ℂ)
    (V_r : Matrix (Fin q) (Fin r) ℂ) (σ : Fin r → ℂ) (w : Fin r → ℂ) : Fin n → ℂ :=
  (X' * V_r * Matrix.diagonal (fun i ↦ (σ i)⁻¹)) *ᵥ w

/-- Definitional expansion of `Papers.arxiv_2301_05504.dmdExactMode`. -/
theorem dmdExactMode_def {n q r : ℕ} (X' : Matrix (Fin n) (Fin q) ℂ)
    (V_r : Matrix (Fin q) (Fin r) ℂ) (σ : Fin r → ℂ) (w : Fin r → ℂ) :
    dmdExactMode X' V_r σ w = (X' * V_r * Matrix.diagonal (fun i ↦ (σ i)⁻¹)) *ᵥ w := rfl

/-- Matrix of exact DMD modes `Φ = X' * V_r * diagonal (σ⁻¹) * W`. -/
noncomputable def dmdModeMatrix {n q r k : ℕ} (X' : Matrix (Fin n) (Fin q) ℂ)
    (V_r : Matrix (Fin q) (Fin r) ℂ) (σ : Fin r → ℂ) (W : Matrix (Fin r) (Fin k) ℂ) :
    Matrix (Fin n) (Fin k) ℂ :=
  X' * V_r * Matrix.diagonal (fun i ↦ (σ i)⁻¹) * W

/-- Definitional expansion of `Papers.arxiv_2301_05504.dmdModeMatrix`. -/
theorem dmdModeMatrix_def {n q r k : ℕ} (X' : Matrix (Fin n) (Fin q) ℂ)
    (V_r : Matrix (Fin q) (Fin r) ℂ) (σ : Fin r → ℂ) (W : Matrix (Fin r) (Fin k) ℂ) :
    dmdModeMatrix X' V_r σ W = X' * V_r * Matrix.diagonal (fun i ↦ (σ i)⁻¹) * W := rfl

/-- **Exact DMD eigenpair theorem**: if `w ≠ 0` is an eigenvector of `dmdReducedOpComplex` with
nonzero eigenvalue `lam`, then `φ = dmdExactMode X' V_r σ w` is a nonzero eigenvector of
`dmdTruncOpComplex` with eigenvalue `lam` and satisfies `U_rᴴ *ᵥ φ = lam • w`. -/
theorem exact_dmd_eigenpair {n q r : ℕ} (X' : Matrix (Fin n) (Fin q) ℂ)
    (U_r : Matrix (Fin n) (Fin r) ℂ) (σ : Fin r → ℂ) (V_r : Matrix (Fin q) (Fin r) ℂ)
    {w : Fin r → ℂ} {lam : ℂ}
    (hw : dmdReducedOpComplex X' U_r σ V_r *ᵥ w = lam • w)
    (hlam : lam ≠ 0) (hw0 : w ≠ 0) :
    let φ := dmdExactMode X' V_r σ w
    U_rᴴ *ᵥ φ = lam • w ∧ φ ≠ 0 ∧ dmdTruncOpComplex X' U_r σ V_r *ᵥ φ = lam • φ := by
  intro φ
  have hUφ : U_rᴴ *ᵥ φ = lam • w := by
    rw [show φ = (X' * V_r * Matrix.diagonal (fun i ↦ (σ i)⁻¹)) *ᵥ w from rfl,
      Matrix.mulVec_mulVec]
    simpa only [dmdReducedOpComplex_def, Matrix.mul_assoc] using hw
  have hφ0 : φ ≠ 0 := fun h0 ↦ by
    have hzero : lam • w = 0 := by rw [← hUφ, h0, Matrix.mulVec_zero]
    exact (smul_ne_zero hlam hw0) hzero
  have hAφ : dmdTruncOpComplex X' U_r σ V_r *ᵥ φ = lam • φ := by
    rw [dmdTruncOpComplex_def, ← Matrix.mulVec_mulVec, hUφ, Matrix.mulVec_smul]; rfl
  exact ⟨hUφ, hφ0, hAφ⟩

/-- **Exact DMD eigenpair theorem (orthogonal-conjugation form)**: assuming `U_rᴴ * U_r = 1`, any
nonzero eigenpair `(lam, w)` of `U_rᴴ * dmdTruncOpComplex X' U_r σ V_r * U_r` with `lam ≠ 0`
lifts to an exact DMD eigenpair `(lam, dmdExactMode X' V_r σ w)` of `dmdTruncOpComplex`. -/
theorem exact_dmd_eigenpair_of_conj {n q r : ℕ} (X' : Matrix (Fin n) (Fin q) ℂ)
    {U_r : Matrix (Fin n) (Fin r) ℂ} (σ : Fin r → ℂ) (V_r : Matrix (Fin q) (Fin r) ℂ)
    {w : Fin r → ℂ} {lam : ℂ} (hU : U_rᴴ * U_r = 1)
    (hw : (U_rᴴ * dmdTruncOpComplex X' U_r σ V_r * U_r) *ᵥ w = lam • w)
    (hlam : lam ≠ 0) (hw0 : w ≠ 0) :
    let φ := dmdExactMode X' V_r σ w
    U_rᴴ *ᵥ φ = lam • w ∧ φ ≠ 0 ∧ dmdTruncOpComplex X' U_r σ V_r *ᵥ φ = lam • φ := by
  rw [← dmdReducedOpComplex_eq_conj X' σ V_r hU] at hw
  exact exact_dmd_eigenpair X' U_r σ V_r hw hlam hw0

/-- Matrix eigenpair lifting: if `dmdReducedOpComplex * W = W * diagonal lam`, then
`dmdTruncOpComplex * dmdModeMatrix = dmdModeMatrix * diagonal lam`. -/
theorem dmdTruncOpComplex_mul_dmdModeMatrix {n q r k : ℕ}
    (X' : Matrix (Fin n) (Fin q) ℂ) (U_r : Matrix (Fin n) (Fin r) ℂ)
    (σ : Fin r → ℂ) (V_r : Matrix (Fin q) (Fin r) ℂ)
    (W : Matrix (Fin r) (Fin k) ℂ) (lam : Fin k → ℂ)
    (hW : dmdReducedOpComplex X' U_r σ V_r * W = W * Matrix.diagonal lam) :
    dmdTruncOpComplex X' U_r σ V_r * dmdModeMatrix X' V_r σ W =
      dmdModeMatrix X' V_r σ W * Matrix.diagonal lam := by
  rw [dmdTruncOpComplex_def, dmdModeMatrix_def]
  calc (X' * V_r * Matrix.diagonal (fun i ↦ (σ i)⁻¹) * U_rᴴ) *
        (X' * V_r * Matrix.diagonal (fun i ↦ (σ i)⁻¹) * W)
      = (X' * V_r * Matrix.diagonal (fun i ↦ (σ i)⁻¹)) *
          (dmdReducedOpComplex X' U_r σ V_r * W) := by
        rw [dmdReducedOpComplex_def]; simp only [Matrix.mul_assoc]
    _ = (X' * V_r * Matrix.diagonal (fun i ↦ (σ i)⁻¹)) * (W * Matrix.diagonal lam) := by rw [hW]
    _ = (X' * V_r * Matrix.diagonal (fun i ↦ (σ i)⁻¹) * W) * Matrix.diagonal lam := by
        simp only [Matrix.mul_assoc]

/-- For a compact SVD with positive singular values, `dmdTruncOp` coincides with
`dmdExactOperator`. -/
theorem dmdTruncOp_eq_dmdExactOperator_of_compactSVD {n q r : ℕ}
    {D : Matrix.CompactSVD n q r} {X : Matrix (Fin n) (Fin q) ℝ}
    (X' : Matrix (Fin n) (Fin q) ℝ) (hD : D.IsCompactSVD X) (hs : ∀ i, 0 < D.s i) :
    dmdTruncOp X' D.U D.s D.V = dmdExactOperator X X' := by
  rw [dmdTruncOp_def, dmdExactOperator_def, pinv_eq_of_compactSVD hD hs]
  simp only [Matrix.mul_assoc]

/-- Exact reconstruction by `dmdExactOperator` when `X` and `X'` are linearly consistent
(`ker X ⊆ ker X'`). -/
theorem dmdExactOperator_mul_eq_shift_of_linearConsistent {n q : ℕ}
    {X X' : Matrix (Fin n) (Fin q) ℝ}
    (hcons : ∀ v : Fin q → ℝ, X *ᵥ v = 0 → X' *ᵥ v = 0) :
    dmdExactOperator X X' * X = X' := by
  have hmulVec : ∀ v : Fin q → ℝ, (dmdExactOperator X X' * X) *ᵥ v = X' *ᵥ v := fun v ↦ by
    have h0 := hcons (v - X.pinv *ᵥ (X *ᵥ v)) <| by
      rw [Matrix.mulVec_sub, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
        Matrix.mul_pinv_mul_self, sub_self]
    rw [Matrix.mulVec_sub, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, sub_eq_zero] at h0
    rw [dmdExactOperator_def, h0]
  ext i j
  simpa only [Matrix.mulVec_single, MulOpposite.op_one, one_smul, Matrix.col_apply] using
    congrFun (hmulVec (Pi.single j 1)) i

/-- Exact reconstruction by `dmdTruncOp` under a positive-singular-value compact SVD and linear
consistency (`ker X ⊆ ker X'`). -/
theorem dmdTruncOp_mul_eq_shift_of_linearConsistent {n q r : ℕ}
    {D : Matrix.CompactSVD n q r} {X X' : Matrix (Fin n) (Fin q) ℝ}
    (hD : D.IsCompactSVD X) (hs : ∀ i, 0 < D.s i)
    (hcons : ∀ v : Fin q → ℝ, X *ᵥ v = 0 → X' *ᵥ v = 0) :
    dmdTruncOp X' D.U D.s D.V * X = X' := by
  rw [dmdTruncOp_eq_dmdExactOperator_of_compactSVD X' hD hs]
  exact dmdExactOperator_mul_eq_shift_of_linearConsistent hcons

end TruncatedAndExactDMD

/-! ### 5. Mode amplitudes, forecast correction, and `Fin 2` witnesses -/

section ForecastingAndWitnesses

/-- Initial DMD mode amplitude vector `b = Phi⁺ *ᵥ x₁`. -/
noncomputable def dmdModeAmplitudes {n r : ℕ} {𝕜 : Type*} [Field 𝕜] [PartialOrder 𝕜]
    [StarRing 𝕜] [StarOrderedRing 𝕜]
    (Phi : Matrix (Fin n) (Fin r) 𝕜) (x₁ : Fin n → 𝕜) : Fin r → 𝕜 :=
  Phi.pinv *ᵥ x₁

/-- Definitional expansion of `Papers.arxiv_2301_05504.dmdModeAmplitudes`. -/
theorem dmdModeAmplitudes_def {n r : ℕ} {𝕜 : Type*} [Field 𝕜] [PartialOrder 𝕜]
    [StarRing 𝕜] [StarOrderedRing 𝕜]
    (Phi : Matrix (Fin n) (Fin r) 𝕜) (x₁ : Fin n → 𝕜) :
    dmdModeAmplitudes Phi x₁ = Phi.pinv *ᵥ x₁ := rfl

/-- Paper forecast formula `(Phi * (diagonal lam) ^ k) *ᵥ b` (shifted by one step at `k = 1`). -/
def dmdPaperForecast {n r : ℕ} {𝕜 : Type*} [Semiring 𝕜]
    (Phi : Matrix (Fin n) (Fin r) 𝕜) (lam : Fin r → 𝕜) (b : Fin r → 𝕜) (k : ℕ) :
    Fin n → 𝕜 :=
  (Phi * (Matrix.diagonal lam) ^ k) *ᵥ b

/-- Definitional expansion of `Papers.arxiv_2301_05504.dmdPaperForecast`. -/
theorem dmdPaperForecast_def {n r : ℕ} {𝕜 : Type*} [Semiring 𝕜]
    (Phi : Matrix (Fin n) (Fin r) 𝕜) (lam : Fin r → 𝕜) (b : Fin r → 𝕜) (k : ℕ) :
    dmdPaperForecast Phi lam b k = (Phi * (Matrix.diagonal lam) ^ k) *ᵥ b := rfl

/-- Repaired forecast formula `(Phi * (diagonal lam) ^ (k - 1)) *ᵥ b` for `1 ≤ k`. -/
def dmdRepairedForecast {n r : ℕ} {𝕜 : Type*} [Semiring 𝕜]
    (Phi : Matrix (Fin n) (Fin r) 𝕜) (lam : Fin r → 𝕜) (b : Fin r → 𝕜) (k : ℕ) :
    Fin n → 𝕜 :=
  (Phi * (Matrix.diagonal lam) ^ (k - 1)) *ᵥ b

/-- Definitional expansion of `Papers.arxiv_2301_05504.dmdRepairedForecast`. -/
theorem dmdRepairedForecast_def {n r : ℕ} {𝕜 : Type*} [Semiring 𝕜]
    (Phi : Matrix (Fin n) (Fin r) 𝕜) (lam : Fin r → 𝕜) (b : Fin r → 𝕜) (k : ℕ) :
    dmdRepairedForecast Phi lam b k = (Phi * (Matrix.diagonal lam) ^ (k - 1)) *ᵥ b := rfl

private lemma pow_mul_eq_mul_pow_diagonal {n r : ℕ} {𝕜 : Type*} [CommSemiring 𝕜]
    {A : Matrix (Fin n) (Fin n) 𝕜} {Phi : Matrix (Fin n) (Fin r) 𝕜} {lam : Fin r → 𝕜}
    (hEig : A * Phi = Phi * Matrix.diagonal lam) (t : ℕ) :
    (A ^ t) * Phi = Phi * (Matrix.diagonal lam) ^ t := by
  induction t with
  | zero => simp
  | succ t ih =>
    calc A ^ (t + 1) * Phi = A ^ t * (A * Phi) := by rw [pow_succ, Matrix.mul_assoc]
      _ = (A ^ t * Phi) * Matrix.diagonal lam := by rw [hEig, Matrix.mul_assoc]
      _ = Phi * (Matrix.diagonal lam) ^ (t + 1) := by
          rw [ih, Matrix.mul_assoc, ← pow_succ]

/-- **Repaired DMD trajectory formula**: for `1 ≤ k`, if `A * Phi = Phi * diagonal lam` and
`x₁ ∈ col Phi` (`Phi *ᵥ (Phi.pinv *ᵥ x₁) = x₁`), then `dmdRepairedForecast` reproduces
`(A ^ (k - 1)) *ᵥ x₁`. -/
theorem dmdRepairedForecast_eq_pow_mulVec {n r k : ℕ} {𝕜 : Type*} [Field 𝕜] [PartialOrder 𝕜]
    [StarRing 𝕜] [StarOrderedRing 𝕜] (A : Matrix (Fin n) (Fin n) 𝕜)
    (Phi : Matrix (Fin n) (Fin r) 𝕜) (lam : Fin r → 𝕜) (x₁ : Fin n → 𝕜)
    (hk : 1 ≤ k) (hEig : A * Phi = Phi * Matrix.diagonal lam)
    (hRecon : Phi *ᵥ (Phi.pinv *ᵥ x₁) = x₁) :
    dmdRepairedForecast Phi lam (dmdModeAmplitudes Phi x₁) k = (A ^ (k - 1)) *ᵥ x₁ := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hk
  rw [dmdRepairedForecast_def, dmdModeAmplitudes_def, Nat.add_sub_cancel,
    ← pow_mul_eq_mul_pow_diagonal hEig j, ← Matrix.mulVec_mulVec, hRecon]

/-- **Erratum 1 counterexample**: for `Phi = 1`, `lam = ![2, 2]`, and `x₁ = ![1, 0]` on `Fin 2`
(where `((2 : ℝ) • 1) * Phi = Phi * diagonal lam` and `Phi *ᵥ (Phi.pinv *ᵥ x₁) = x₁`), the
paper's unshifted formula `dmdPaperForecast Phi lam b 1` evaluates to `![2, 0] ≠ x₁`, whereas
`dmdRepairedForecast Phi lam b 1 = x₁`. -/
theorem dmdPaperForecast_one_ne_init_fin_two :
    let Phi : Matrix (Fin 2) (Fin 2) ℝ := 1
    let lam : Fin 2 → ℝ := ![2, 2]
    let x₁ : Fin 2 → ℝ := ![1, 0]
    let b := dmdModeAmplitudes Phi x₁
    ((2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) * Phi = Phi * Matrix.diagonal lam ∧
      Phi *ᵥ (Phi.pinv *ᵥ x₁) = x₁ ∧
      dmdPaperForecast Phi lam b 1 ≠ x₁ ∧
      dmdRepairedForecast Phi lam b 1 = x₁ := by
  intro Phi lam x₁ b
  have hEig : ((2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) * Phi = Phi * Matrix.diagonal lam := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Phi, lam]
  have hRecon : Phi *ᵥ (Phi.pinv *ᵥ x₁) = x₁ := by
    simp [Phi]
  refine ⟨hEig, hRecon, ?_, ?_⟩
  · intro h
    have h0 := congrFun h 0
    simp [dmdPaperForecast_def, b, dmdModeAmplitudes_def, Phi, lam, x₁,
      Matrix.mulVec, dotProduct, Fin.sum_univ_two] at h0
  · exact dmdRepairedForecast_eq_pow_mulVec ((2 : ℝ) • 1) Phi lam x₁ le_rfl hEig hRecon
      |>.trans (by simp)

private lemma witness_dmdModeMatrix_factor {n q r k : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} {X X' : Matrix (Fin n) (Fin q) ℝ}
    {U : Matrix (Fin n) (Fin r) ℝ} {s : Fin r → ℝ} {V : Matrix (Fin q) (Fin r) ℝ}
    {W : Matrix (Fin r) (Fin k) ℂ}
    (hXX' : X' = A * X) (hX : X = U * Matrix.diagonal s * Vᵀ)
    (hV : Vᵀ * V = 1) (hs : ∀ i, 0 < s i) :
    dmdModeMatrix (X'.map Complex.ofReal) (V.map Complex.ofReal) (fun i ↦ (s i : ℂ)) W =
      (A.map Complex.ofReal) * (U.map Complex.ofReal) * W := by
  have hX'C : X'.map Complex.ofReal = (A.map Complex.ofReal) * (X.map Complex.ofReal) := by
    ext i j
    have hij := congrArg Complex.ofReal (congrFun (congrFun hXX' i) j)
    simpa only [Matrix.map_apply, Matrix.mul_apply, Complex.ofReal_sum, Complex.ofReal_mul]
      using hij
  have hXC : X.map Complex.ofReal =
      (U.map Complex.ofReal) * Matrix.diagonal (fun i ↦ (s i : ℂ)) *
        (V.map Complex.ofReal)ᵀ := by
    ext i j
    have hij := congrArg Complex.ofReal (congrFun (congrFun hX i) j)
    simpa only [Matrix.map_apply, Matrix.mul_apply, Matrix.transpose_apply, Matrix.diagonal_apply,
      apply_ite Complex.ofReal, Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_zero]
      using hij
  have hV_C : (V.map Complex.ofReal)ᵀ * (V.map Complex.ofReal) = 1 := by
    ext i j
    have hij := congrArg Complex.ofReal (congrFun (congrFun hV i) j)
    simpa only [Matrix.map_apply, Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply,
      apply_ite Complex.ofReal, Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_one,
      Complex.ofReal_zero] using hij
  have hdiagC :
      Matrix.diagonal (fun i ↦ (s i : ℂ)) * Matrix.diagonal (fun i ↦ ((s i : ℂ))⁻¹) = 1 := by
    rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    exact congrArg Matrix.diagonal
      (funext fun i ↦ mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr (hs i).ne'))
  calc dmdModeMatrix (X'.map Complex.ofReal) (V.map Complex.ofReal) (fun i ↦ (s i : ℂ)) W
      = X'.map Complex.ofReal * V.map Complex.ofReal *
          Matrix.diagonal (fun i ↦ ((s i : ℂ))⁻¹) * W := dmdModeMatrix_def _ _ _ _
    _ = (A.map Complex.ofReal) * ((U.map Complex.ofReal) * Matrix.diagonal (fun i ↦ (s i : ℂ)) *
          ((V.map Complex.ofReal)ᵀ * (V.map Complex.ofReal))) *
          Matrix.diagonal (fun i ↦ ((s i : ℂ))⁻¹) * W := by
        rw [hX'C, hXC]; simp only [Matrix.mul_assoc]
    _ = (A.map Complex.ofReal) * (U.map Complex.ofReal) *
          (Matrix.diagonal (fun i ↦ (s i : ℂ)) * Matrix.diagonal (fun i ↦ ((s i : ℂ))⁻¹)) *
          W := by
        rw [hV_C, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    _ = (A.map Complex.ofReal) * (U.map Complex.ofReal) * W := by
        rw [hdiagC, Matrix.mul_one]

open scoped ComplexOrder in
/-- **Non-degenerate `Fin 2` full DMD pipeline witness**: on the non-diagonal rotation-scaling
matrix `A = [[0, -2], [2, 0]]` with initial state `x₀ = ![3/5, 4/5]`, snapshots
`x k = A ^ k *ᵥ x₀` (`0 ≤ k < 3`), and a non-diagonal rational orthogonal compact SVD `D` of
`X = dmdDataMatrix x` with distinct singular values `2 > 1 > 0`, `dmdTruncOp` and
`dmdExactOperator` both recover `A`, `dmdReducedOp` has complex conjugate eigenvalues `±2i`,
`dmdModeMatrix` lifts its eigenvectors to exact DMD modes, and `dmdRepairedForecast` reproduces
`(A_C ^ (k - 1)) *ᵥ x₀_C` for every `1 ≤ k` while `dmdPaperForecast` fails at `k = 1`. -/
theorem dmd_nondegenerate_fin_two_witness :
    let A : Matrix (Fin 2) (Fin 2) ℝ :=
      Matrix.of fun i j ↦ if i = 0 then (if j = 0 then 0 else -2) else (if j = 0 then 2 else 0)
    let x₀ : Fin 2 → ℝ := ![3 / 5, 4 / 5]
    let x : Fin 3 → Fin 2 → ℝ := fun k ↦ dmdStateIter A x₀ k.1
    let X := dmdDataMatrix x
    let X' := dmdShiftMatrix x
    let U : Matrix (Fin 2) (Fin 2) ℝ :=
      Matrix.of fun i j ↦
        if i = 0 then (if j = 0 then -(4 : ℝ) / 5 else 3 / 5)
        else (if j = 0 then 3 / 5 else 4 / 5)
    let s : Fin 2 → ℝ := ![2, 1]
    let V : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = j then 0 else 1
    let D : Matrix.CompactSVD 2 2 2 := ⟨U, s, V⟩
    let W : Matrix (Fin 2) (Fin 2) ℂ :=
      Matrix.of fun i j ↦
        if i = 0 then 1 else (if j = 0 then Complex.I else -Complex.I)
    let lam : Fin 2 → ℂ := ![2 * Complex.I, -2 * Complex.I]
    let Phi := dmdModeMatrix (X'.map Complex.ofReal) (V.map Complex.ofReal)
      (fun i ↦ (s i : ℂ)) W
    let A_C := A.map Complex.ofReal
    let x₀_C : Fin 2 → ℂ := fun i ↦ (x₀ i : ℂ)
    A 0 1 ≠ 0 ∧ A 1 0 ≠ 0 ∧ X' = A * X ∧
      D.IsCompactSVD X ∧ Antitone D.s ∧ (∀ i, 0 < D.s i) ∧
      dmdTruncOp X' D.U D.s D.V = A ∧ dmdExactOperator X X' = A ∧
      dmdReducedOp X' D.U D.s D.V =
        (Matrix.of fun i j ↦
          if i = 0 then (if j = 0 then 0 else 2) else (if j = 0 then -2 else 0)) ∧
      dmdReducedOpComplex (X'.map Complex.ofReal) (U.map Complex.ofReal)
        (fun i ↦ (s i : ℂ)) (V.map Complex.ofReal) * W = W * Matrix.diagonal lam ∧
      A_C * Phi = Phi * Matrix.diagonal lam ∧ IsUnit Phi ∧
      (∀ k, 1 ≤ k →
        dmdRepairedForecast Phi lam (dmdModeAmplitudes Phi x₀_C) k =
          (A_C ^ (k - 1)) *ᵥ x₀_C) ∧
      dmdPaperForecast Phi lam (dmdModeAmplitudes Phi x₀_C) 1 ≠ x₀_C := by
  intro A x₀ x X X' U s V D W lam Phi A_C x₀_C
  have hA_ne : A 0 1 ≠ 0 ∧ A 1 0 ≠ 0 := ⟨by simp [A], by simp [A]⟩
  have hXX' : X' = A * X := dmdShiftMatrix_dmdStateIter_eq_mul A x₀
  have hU : Uᵀ * U = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [U, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  have hV : Vᵀ * V = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [V, Matrix.mul_apply, Fin.sum_univ_two]
  have hX_eval : X = D.eval := by
    rw [Matrix.CompactSVD.eval_def]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [X, D, U, s, V, x, dmdStateIter_def, A, x₀, Matrix.mul_apply,
        Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> norm_num
  have hD : D.IsCompactSVD X :=
    (D.isCompactSVD_iff X).mpr ⟨hU, hV, fun i ↦ by fin_cases i <;> norm_num [D, s], hX_eval⟩
  have hanti : Antitone D.s := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp [D, s] at hij ⊢
  have hpos : ∀ i, 0 < D.s i := fun i ↦ by fin_cases i <;> norm_num [D, s]
  have hTrunc : dmdTruncOp X' D.U D.s D.V = A := by
    have hcons : ∀ v : Fin 2 → ℝ, X *ᵥ v = 0 → X' *ᵥ v = 0 := fun v hv ↦ by
      rw [hXX', ← Matrix.mulVec_mulVec, hv, Matrix.mulVec_zero]
    have hmul := (dmdTruncOp_mul_eq_shift_of_linearConsistent hD hpos hcons).trans hXX'
    have hXdet : X.det ≠ 0 := by
      have hdet : X.det = 2 := by
        simp [X, Matrix.det_fin_two, x, dmdStateIter_def, A, x₀, Matrix.mulVec, dotProduct,
          Fin.sum_univ_two]
        norm_num
      rw [hdet]; norm_num
    have hXunit : IsUnit X := (Matrix.isUnit_iff_isUnit_det X).mpr (isUnit_iff_ne_zero.mpr hXdet)
    exact hXunit.mul_left_inj.mp hmul
  have hExact : dmdExactOperator X X' = A := by
    rw [← dmdTruncOp_eq_dmdExactOperator_of_compactSVD X' hD hpos, hTrunc]
  let R : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.of fun i j ↦ if i = 0 then (if j = 0 then 0 else 2) else (if j = 0 then -2 else 0)
  have hRed : dmdReducedOp X' D.U D.s D.V = R := by
    rw [dmdReducedOp_eq_conj X' D.s D.V hU, hTrunc]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [U, A, R, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  have hRedC :
      dmdReducedOpComplex (X'.map Complex.ofReal) (U.map Complex.ofReal)
          (fun i ↦ (s i : ℂ)) (V.map Complex.ofReal) = R.map Complex.ofReal := by
    rw [← dmdReducedOpComplex_map_ofReal]; exact congrArg (Matrix.map · Complex.ofReal) hRed
  have hW :
      dmdReducedOpComplex (X'.map Complex.ofReal) (U.map Complex.ofReal)
          (fun i ↦ (s i : ℂ)) (V.map Complex.ofReal) * W = W * Matrix.diagonal lam := by
    rw [hRedC]; ext i j; fin_cases i <;> fin_cases j <;>
      simp [R, W, lam, Matrix.mul_apply, Fin.sum_univ_two] <;>
      ring_nf <;> simp [Complex.I_sq]
  have hTruncC :
      dmdTruncOpComplex (X'.map Complex.ofReal) (U.map Complex.ofReal)
          (fun i ↦ (s i : ℂ)) (V.map Complex.ofReal) = A_C := by
    rw [← dmdTruncOpComplex_map_ofReal]; exact congrArg (Matrix.map · Complex.ofReal) hTrunc
  have hEig : A_C * Phi = Phi * Matrix.diagonal lam := by
    rw [← hTruncC]; exact dmdTruncOpComplex_mul_dmdModeMatrix _ _ _ _ W lam hW
  have hPhi_eq : Phi = A_C * (U.map Complex.ofReal) * W :=
    witness_dmdModeMatrix_factor hXX' (by simpa only [Matrix.CompactSVD.eval_def] using hX_eval)
      hV hpos
  have hPhi_unit : IsUnit Phi := by
    have hdetA : A_C.det ≠ 0 := by
      have : A_C.det = 4 := by simp [A_C, A, Matrix.det_fin_two]; norm_num
      rw [this]; norm_num
    have hdetU : (U.map Complex.ofReal).det ≠ 0 := by
      have : (U.map Complex.ofReal).det = -1 := by simp [U, Matrix.det_fin_two]; norm_num
      rw [this]; norm_num
    have hdetW : W.det ≠ 0 := by
      have : W.det = -(2 * Complex.I) := by simp [W, Matrix.det_fin_two]; ring
      rw [this]; simp [Complex.I_ne_zero]
    rw [hPhi_eq, Matrix.isUnit_iff_isUnit_det, Matrix.det_mul, Matrix.det_mul]
    exact ((isUnit_iff_ne_zero.mpr hdetA).mul (isUnit_iff_ne_zero.mpr hdetU)).mul
      (isUnit_iff_ne_zero.mpr hdetW)
  have hRecon : Phi *ᵥ (Phi.pinv *ᵥ x₀_C) = x₀_C := by
    rw [Matrix.IsUnit.pinv_eq_inv hPhi_unit, Matrix.mulVec_mulVec,
      Matrix.mul_nonsing_inv Phi ((Matrix.isUnit_iff_isUnit_det Phi).mp hPhi_unit),
      Matrix.one_mulVec]
  have hForecast : ∀ k, 1 ≤ k →
      dmdRepairedForecast Phi lam (dmdModeAmplitudes Phi x₀_C) k = (A_C ^ (k - 1)) *ᵥ x₀_C :=
    fun k hk ↦ dmdRepairedForecast_eq_pow_mulVec A_C Phi lam x₀_C hk hEig hRecon
  have hPaperNe : dmdPaperForecast Phi lam (dmdModeAmplitudes Phi x₀_C) 1 ≠ x₀_C := by
    have h1 : dmdPaperForecast Phi lam (dmdModeAmplitudes Phi x₀_C) 1 = A_C *ᵥ x₀_C := by
      rw [dmdPaperForecast_def, dmdModeAmplitudes_def, pow_one, ← hEig,
        ← Matrix.mulVec_mulVec, hRecon]
    rw [h1]; intro heq; have h0 := congrFun heq 0
    simp [A_C, A, x₀_C, x₀, Matrix.mulVec, dotProduct, Fin.sum_univ_two] at h0; norm_num at h0
  exact ⟨hA_ne.1, hA_ne.2, hXX', hD, hanti, hpos, hTrunc, hExact, hRed, hW, hEig, hPhi_unit,
    hForecast, hPaperNe⟩

end ForecastingAndWitnesses

end Papers.arxiv_2301_05504
