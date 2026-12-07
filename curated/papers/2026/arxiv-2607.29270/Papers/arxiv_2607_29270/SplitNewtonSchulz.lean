module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Salman Ahmadi-Asl, Valentin Leplat, and Mohammad S. Alkousa, "Iterative Methods for Computing
the Moore--Penrose Inverse of Split-Quaternion Matrices with Applications", arXiv:2607.29270,
https://arxiv.org/abs/2607.29270. Original paper copyright (c) 2026 the author(s), licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import Papers.arxiv_2607_29270.MoorePenrose
public import Papers.arxiv_2607_29270.RealNewtonSchulz

/-!
# Embedded and Native Split-Quaternion Newton--Schulz Iterations

This module formalizes Sections 4.2 and 4.3 (and the normalized Penrose residuals of Section 4.1)
from Ahmadi-Asl, Leplat, and Alkousa, *"Iterative Methods for Computing the Moore--Penrose Inverse
of Split-Quaternion Matrices with Applications"* (`arXiv:2607.29270`):

1. **Norm bridges and embedded split-quaternion Newton--Schulz (`Section 4.2`)**: exact
   Frobenius error bridge `splitQuatFrobNorm_sub_splitQuatPinv`,
   `embeddedSplitIter A α k := realRepInv (Matrix.benIsraelIter (realRep A) α k)`, equivalence of
   the two Algorithm 2 update forms (`m ≤ n` vs. `n < m`), zero-matrix behavior, unconditional
   quadratic Frobenius bound, and convergence to `Matrix.splitQuatPinv A` (Theorem 4.5).
2. **Native split-quaternion Newton--Schulz and Penrose residuals (`Section 4.3`)**:
   intertwining of `Matrix.benIsraelStep` and `Matrix.splitQuatBenIsraelIter` under `realRep`,
   equivalence `Matrix.splitQuatBenIsraelIter A α k = embeddedSplitIter A α k`, both `m ≤ n` /
   `n < m` branches and zero branch of Algorithm 3, convergence (Theorem 4.6), quadratic error
   recurrence `E (k + 1) = -(E k * A * E k)`, `H`-Hermiticity of `A * X_k` and `X_k * A`,
   residual-to-error bounds, and invariance of `penroseRes1`--`penroseRes4` under `realRep`.

## Main declarations

* `Papers.arxiv_2607_29270.sigmaNorm2_splitQuatPinv`,
  `Papers.arxiv_2607_29270.splitQuatFrobNorm_sub_splitQuatPinv`,
  `Papers.arxiv_2607_29270.embeddedSplitIter`,
  `Papers.arxiv_2607_29270.embeddedSplitIter_error_quadratic_frob_bound`,
  `Papers.arxiv_2607_29270.tendsto_frobNorm_embeddedSplitIter`.
* `Papers.arxiv_2607_29270.benIsraelStep_eq_two_smul_sub_split`,
  `Papers.arxiv_2607_29270.realRep_benIsraelStep`,
  `Papers.arxiv_2607_29270.benIsraelStep_splitQuatPinv`,
  `Papers.arxiv_2607_29270.splitQuatBenIsraelIter_succ_eq_sub_mul`,
  `Papers.arxiv_2607_29270.splitQuatBenIsraelIter_zero_matrix_eq`,
  `Papers.arxiv_2607_29270.realRep_splitQuatBenIsraelIter`,
  `Papers.arxiv_2607_29270.splitQuatBenIsraelIter_eq_embeddedSplitIter`,
  `Papers.arxiv_2607_29270.tendsto_frobNorm_splitQuatBenIsraelIter`,
  `Papers.arxiv_2607_29270.splitQuatBenIsraelIter_error_recurrence`,
  `Papers.arxiv_2607_29270.splitQuatBenIsraelIter_error_quadratic_frob_bound`,
  `Papers.arxiv_2607_29270.splitQuatBenIsraelIter_error_eq_splitQuatPinv_residual`,
  `Papers.arxiv_2607_29270.splitQuatBenIsraelIter_error_frob_le_residual`.
* `Papers.arxiv_2607_29270.penroseRes1`, `Papers.arxiv_2607_29270.penroseRes2`,
  `Papers.arxiv_2607_29270.penroseRes3`, `Papers.arxiv_2607_29270.penroseRes4`,
  `Papers.arxiv_2607_29270.penroseRes1_eq_real`,
  `Papers.arxiv_2607_29270.splitQuatBenIsraelIter_rel_error_frob_le`.

## Source correspondence

* `main_split_Q_for_proofreading.tex`:
  - Normalized Penrose residuals (Section 4.1): `penroseRes1`--`penroseRes4`,
    `penroseRes1_eq_div`--`penroseRes4_eq_div`, `penroseRes1_eq_real`--`penroseRes4_eq_real`.
  - `\label{alg:newton_split}`,
    `\label{eq:split_quadratic_bound}` (Section 4.2): `sigmaNorm2_splitQuatPinv`,
    `splitQuatFrobNorm_sub_splitQuatPinv`, `embeddedSplitIter`,
    `embeddedSplitIter_error_quadratic_frob_bound`, `tendsto_frobNorm_embeddedSplitIter`.
  - `\label{eq:NS_native}`, `\label{alg:native_newton}` (Section 4.3):
    `benIsraelStep_eq_two_smul_sub_split`, `realRep_benIsraelStep`, `benIsraelStep_splitQuatPinv`,
    `splitQuatBenIsraelIter_succ_eq_sub_mul`, `splitQuatBenIsraelIter_zero_matrix_eq`,
    `realRep_splitQuatBenIsraelIter_zero`, `realRep_splitQuatBenIsraelIter_succ`,
    `realRep_splitQuatBenIsraelIter`, `splitQuatBenIsraelIter_eq_embeddedSplitIter`,
    `tendsto_frobNorm_splitQuatBenIsraelIter`, `splitQuatBenIsraelIter_error_recurrence`,
    `splitQuatBenIsraelIter_error_quadratic_frob_bound`,
    `conjITranspose_mul_splitQuatBenIsraelIter`, `conjITranspose_splitQuatBenIsraelIter_mul`,
    `splitQuatBenIsraelIter_error_eq_splitQuatPinv_residual`,
    `splitQuatBenIsraelIter_error_frob_le_residual`, `penroseRes3_splitQuatBenIsraelIter`,
    `penroseRes4_splitQuatBenIsraelIter`, `splitQuatBenIsraelIter_rel_error_frob_le`.

## Formalization Notes

None.
-/

public section

open Filter
open scoped Matrix Topology

namespace Papers.arxiv_2607_29270

/-! ### 1. Norm bridges and embedded split-quaternion Newton--Schulz -/

section EmbeddedSplitNS

variable {m n : Type*} [Fintype m] [Fintype n]

/-- Spectral norm of `Matrix.splitQuatPinv A` equals `Matrix.l2OpNorm (realRep A).pinv`. -/
theorem sigmaNorm2_splitQuatPinv [DecidableEq m] (A : Matrix m n (SplitQuaternion ℝ)) :
    sigmaNorm2 (Matrix.splitQuatPinv A) = Matrix.l2OpNorm (realRep A).pinv := by
  rw [sigmaNorm2_def, realRep_splitQuatPinv]

/-- Exact Frobenius error identity between `X` and `Matrix.splitQuatPinv A`:
`Matrix.splitQuatFrobNorm (X - Matrix.splitQuatPinv A) =`
`(√2)⁻¹ * Matrix.matrixFrobNorm (realRep X - (realRep A).pinv)`. -/
theorem splitQuatFrobNorm_sub_splitQuatPinv (A : Matrix m n (SplitQuaternion ℝ))
    (X : Matrix n m (SplitQuaternion ℝ)) :
    Matrix.splitQuatFrobNorm (X - Matrix.splitQuatPinv A) =
      (Real.sqrt 2)⁻¹ * Matrix.matrixFrobNorm (realRep X - (realRep A).pinv) := by
  have h := splitQuatFrobNorm_realRepInv_sub_splitQuatPinv A (realRep X)
  rwa [realRepInv_realRep] at h

variable [DecidableEq m]

/-- Embedded split-quaternion Newton--Schulz sequence
`embeddedSplitIter A α k := realRepInv (Matrix.benIsraelIter (realRep A) α k)`. -/
noncomputable def embeddedSplitIter (A : Matrix m n (SplitQuaternion ℝ)) (α : ℝ) (k : ℕ) :
    Matrix n m (SplitQuaternion ℝ) :=
  realRepInv (Matrix.benIsraelIter (realRep A) α k)

/-- Definitional expansion of `embeddedSplitIter`. -/
theorem embeddedSplitIter_def (A : Matrix m n (SplitQuaternion ℝ)) (α : ℝ) (k : ℕ) :
    embeddedSplitIter A α k = realRepInv (Matrix.benIsraelIter (realRep A) α k) := by rfl

/-- Real representation of `embeddedSplitIter A α k`. -/
@[simp] theorem realRep_embeddedSplitIter (A : Matrix m n (SplitQuaternion ℝ)) (α : ℝ) (k : ℕ) :
    realRep (embeddedSplitIter A α k) = Matrix.benIsraelIter (realRep A) α k :=
  realRep_realRepInv _

/-- Initial iterate `embeddedSplitIter A α 0 = α • Matrix.conjITranspose A`. -/
@[simp] theorem embeddedSplitIter_zero (A : Matrix m n (SplitQuaternion ℝ)) (α : ℝ) :
    embeddedSplitIter A α 0 = α • Matrix.conjITranspose A := by
  apply realRep_injective
  rw [realRep_embeddedSplitIter, Matrix.benIsraelIter_zero,
    Matrix.conjTranspose_eq_transpose_of_trivial, RCLike.ofReal_real_eq_id, id_eq, realRep_smul,
    realRep_conjITranspose]

/-- Recursive step of `embeddedSplitIter` (`m ≤ n` branch of Algorithm 2). -/
theorem embeddedSplitIter_succ (A : Matrix m n (SplitQuaternion ℝ)) (α : ℝ) (k : ℕ) :
    embeddedSplitIter A α (k + 1) =
      realRepInv (Matrix.benIsraelIter (realRep A) α k *
        (2 • (1 : Matrix (m ⊕ m) (m ⊕ m) ℝ) -
          realRep A * Matrix.benIsraelIter (realRep A) α k)) := by
  rw [embeddedSplitIter_def, Matrix.benIsraelIter_succ, Matrix.benIsraelStep_def]

/-- Equivalent `n < m` recursive form of `embeddedSplitIter` (Algorithm 2). -/
theorem embeddedSplitIter_succ_sub_mul [DecidableEq n] (A : Matrix m n (SplitQuaternion ℝ))
    (α : ℝ) (k : ℕ) :
    embeddedSplitIter A α (k + 1) =
      realRepInv ((2 • (1 : Matrix (n ⊕ n) (n ⊕ n) ℝ) -
        Matrix.benIsraelIter (realRep A) α k * realRep A) *
          Matrix.benIsraelIter (realRep A) α k) := by
  rw [embeddedSplitIter_def, Matrix.benIsraelIter_succ, Matrix.benIsraelStep_eq_sub_mul]

/-- Unfactored recursive form `realRepInv (2 • X_k - X_k * A^σ * X_k)`. -/
theorem embeddedSplitIter_succ_two_smul_sub (A : Matrix m n (SplitQuaternion ℝ)) (α : ℝ) (k : ℕ) :
    embeddedSplitIter A α (k + 1) =
      realRepInv ((2 : ℝ) • Matrix.benIsraelIter (realRep A) α k -
        Matrix.benIsraelIter (realRep A) α k * realRep A *
          Matrix.benIsraelIter (realRep A) α k) := by
  rw [embeddedSplitIter_def, Matrix.benIsraelIter_succ, benIsraelStep_eq_two_smul_sub]

/-- Zero-matrix case `embeddedSplitIter 0 α k = 0`. -/
@[simp] theorem embeddedSplitIter_zero_matrix (α : ℝ) (k : ℕ) :
    embeddedSplitIter (0 : Matrix m n (SplitQuaternion ℝ)) α k = 0 := by
  rw [embeddedSplitIter_def, realRep_zero, Matrix.benIsraelIter_zero_matrix, realRepInv_zero]

/-- Combined zero-matrix statement: `Matrix.splitQuatPinv 0 = 0` and
`embeddedSplitIter 0 α k = 0`. -/
theorem embeddedSplitIter_zero_matrix_eq (α : ℝ) (k : ℕ) :
    Matrix.splitQuatPinv (0 : Matrix m n (SplitQuaternion ℝ)) = 0 ∧
      embeddedSplitIter (0 : Matrix m n (SplitQuaternion ℝ)) α k = 0 :=
  ⟨Matrix.splitQuatPinv_zero, embeddedSplitIter_zero_matrix α k⟩

/-- **Quadratic Frobenius error bound for the embedded iteration**:
`‖E_{k+1}‖_F ≤ Real.sqrt 2 * sigmaNorm2 A * ‖E_k‖_F ^ 2`. -/
theorem embeddedSplitIter_error_quadratic_frob_bound [DecidableEq n]
    (A : Matrix m n (SplitQuaternion ℝ)) (α : ℝ) (k : ℕ) :
    Matrix.splitQuatFrobNorm (embeddedSplitIter A α (k + 1) - Matrix.splitQuatPinv A) ≤
      Real.sqrt 2 * sigmaNorm2 A *
        Matrix.splitQuatFrobNorm (embeddedSplitIter A α k - Matrix.splitQuatPinv A) ^ 2 := by
  have hreal := benIsraelIter_error_quadratic_frob_bound (realRep A) α k
  have hsqrt_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  rw [splitQuatFrobNorm_sub_splitQuatPinv, realRep_embeddedSplitIter,
    splitQuatFrobNorm_sub_splitQuatPinv, realRep_embeddedSplitIter, sigmaNorm2_def]
  calc (Real.sqrt 2)⁻¹ *
        Matrix.matrixFrobNorm (Matrix.benIsraelIter (realRep A) α (k + 1) - (realRep A).pinv)
      ≤ (Real.sqrt 2)⁻¹ * (Matrix.l2OpNorm (realRep A) *
          Matrix.matrixFrobNorm (Matrix.benIsraelIter (realRep A) α k - (realRep A).pinv) ^ 2) :=
        mul_le_mul_of_nonneg_left hreal (inv_nonneg.mpr hsqrt_pos.le)
    _ = Real.sqrt 2 * Matrix.l2OpNorm (realRep A) * ((Real.sqrt 2)⁻¹ *
          Matrix.matrixFrobNorm
            (Matrix.benIsraelIter (realRep A) α k - (realRep A).pinv)) ^ 2 := by
        field_simp [hsqrt_pos.ne']

/-- **Convergence of the embedded split-quaternion Newton--Schulz iteration** (Theorem 4.5): if
`A ≠ 0` and `0 < α < 2 / sigmaNorm2 A ^ 2`, then
`Matrix.splitQuatFrobNorm (embeddedSplitIter A α k - Matrix.splitQuatPinv A) → 0` as `k → ∞`. -/
theorem tendsto_frobNorm_embeddedSplitIter [DecidableEq n]
    {A : Matrix m n (SplitQuaternion ℝ)} (hA : A ≠ 0) {α : ℝ}
    (hα : 0 < α) (hα_lt : α < 2 / sigmaNorm2 A ^ 2) :
    Tendsto (fun k ↦ Matrix.splitQuatFrobNorm (embeddedSplitIter A α k - Matrix.splitQuatPinv A))
      atTop (𝓝 0) := by
  rw [sigmaNorm2_def] at hα_lt
  have hreal := tendsto_matrixFrobNorm_benIsraelIter_sub_pinv (realRep_ne_zero_iff.mpr hA) hα hα_lt
  simpa only [splitQuatFrobNorm_sub_splitQuatPinv, realRep_embeddedSplitIter, mul_zero] using
    hreal.const_mul (Real.sqrt 2)⁻¹

end EmbeddedSplitNS

/-! ### 2. Native split-quaternion Newton--Schulz iteration and Penrose residuals -/

section NativeSplitNS

variable {m n : Type*} [Fintype m] [Fintype n]

section StepAndIter

variable [DecidableEq m]

/-- Unfactored native Newton--Schulz form `Matrix.benIsraelStep A X = (2 : ℝ) • X - X * A * X`
over `SplitQuaternion ℝ`. -/
theorem benIsraelStep_eq_two_smul_sub_split (A : Matrix m n (SplitQuaternion ℝ))
    (X : Matrix n m (SplitQuaternion ℝ)) :
    Matrix.benIsraelStep A X = (2 : ℝ) • X - X * A * X := by
  rw [Matrix.benIsraelStep_def, Matrix.mul_sub, two_smul, Matrix.mul_add, Matrix.mul_one,
    ← Matrix.mul_assoc, two_smul]

/-- The real block representation `realRep` intertwines `Matrix.benIsraelStep` on split-quaternion
matrices with `Matrix.benIsraelStep` on their real representations. -/
@[simp] theorem realRep_benIsraelStep (A : Matrix m n (SplitQuaternion ℝ))
    (X : Matrix n m (SplitQuaternion ℝ)) :
    realRep (Matrix.benIsraelStep A X) = Matrix.benIsraelStep (realRep A) (realRep X) := by
  rw [Matrix.benIsraelStep_def, Matrix.benIsraelStep_def, realRep_mul, realRep_sub, two_smul,
    two_smul, realRep_add, realRep_one, realRep_mul]

/-- The Moore--Penrose inverse `Matrix.splitQuatPinv A` is a fixed point of
`Matrix.benIsraelStep A`. -/
@[simp] theorem benIsraelStep_splitQuatPinv (A : Matrix m n (SplitQuaternion ℝ)) :
    Matrix.benIsraelStep A (Matrix.splitQuatPinv A) = Matrix.splitQuatPinv A := by
  apply realRep_injective
  rw [realRep_benIsraelStep, realRep_splitQuatPinv, Matrix.benIsraelStep_pinv]

/-- Equivalent `n < m` left-factored step of `Matrix.splitQuatBenIsraelIter` (Algorithm 3). -/
theorem splitQuatBenIsraelIter_succ_eq_sub_mul [DecidableEq n]
    (A : Matrix m n (SplitQuaternion ℝ)) (α : ℝ) (k : ℕ) :
    Matrix.splitQuatBenIsraelIter A α (k + 1) =
      (2 • (1 : Matrix n n (SplitQuaternion ℝ)) - Matrix.splitQuatBenIsraelIter A α k * A) *
        Matrix.splitQuatBenIsraelIter A α k := by
  rw [Matrix.splitQuatBenIsraelIter_succ, Matrix.benIsraelStep_eq_sub_mul]

/-- Combined zero-matrix branch of Algorithm 3:
`Matrix.splitQuatPinv 0 = 0` and `Matrix.splitQuatBenIsraelIter 0 α k = 0`. -/
theorem splitQuatBenIsraelIter_zero_matrix_eq (α : ℝ) (k : ℕ) :
    Matrix.splitQuatPinv (0 : Matrix m n (SplitQuaternion ℝ)) = 0 ∧
      Matrix.splitQuatBenIsraelIter (0 : Matrix m n (SplitQuaternion ℝ)) α k = 0 :=
  ⟨Matrix.splitQuatPinv_zero, Matrix.splitQuatBenIsraelIter_zero_matrix α k⟩

/-- Real representation of the native initial iterate `α • (realRep A)ᵀ`. -/
theorem realRep_splitQuatBenIsraelIter_zero (A : Matrix m n (SplitQuaternion ℝ)) (α : ℝ) :
    realRep (Matrix.splitQuatBenIsraelIter A α 0) = α • (realRep A)ᵀ := by
  rw [Matrix.splitQuatBenIsraelIter_zero, realRep_smul, realRep_conjITranspose]

/-- Real representation of one native Newton--Schulz step. -/
theorem realRep_splitQuatBenIsraelIter_succ (A : Matrix m n (SplitQuaternion ℝ)) (α : ℝ)
    (k : ℕ) :
    realRep (Matrix.splitQuatBenIsraelIter A α (k + 1)) =
      Matrix.benIsraelStep (realRep A) (realRep (Matrix.splitQuatBenIsraelIter A α k)) := by
  rw [Matrix.splitQuatBenIsraelIter_succ, realRep_benIsraelStep]

/-- **Equivalence with real Newton--Schulz iterates** (Theorem 4.6):
`realRep (Matrix.splitQuatBenIsraelIter A α k) = Matrix.benIsraelIter (realRep A) α k`. -/
@[simp] theorem realRep_splitQuatBenIsraelIter (A : Matrix m n (SplitQuaternion ℝ)) (α : ℝ)
    (k : ℕ) :
    realRep (Matrix.splitQuatBenIsraelIter A α k) = Matrix.benIsraelIter (realRep A) α k := by
  induction k with
  | zero =>
    rw [realRep_splitQuatBenIsraelIter_zero, Matrix.benIsraelIter_zero,
      Matrix.conjTranspose_eq_transpose_of_trivial, RCLike.ofReal_real_eq_id, id_eq]
  | succ _ ih => rw [realRep_splitQuatBenIsraelIter_succ, ih, Matrix.benIsraelIter_succ]

/-- **Exact equivalence of native and embedded split-quaternion Newton--Schulz** (Theorem 4.6):
`Matrix.splitQuatBenIsraelIter A α k = embeddedSplitIter A α k`. -/
theorem splitQuatBenIsraelIter_eq_embeddedSplitIter (A : Matrix m n (SplitQuaternion ℝ)) (α : ℝ)
    (k : ℕ) :
    Matrix.splitQuatBenIsraelIter A α k = embeddedSplitIter A α k := by
  apply realRep_injective
  rw [realRep_splitQuatBenIsraelIter, realRep_embeddedSplitIter]

/-- **Convergence of the native split-quaternion Newton--Schulz iteration** (Theorem 4.6): if `A
≠ 0` and `0 < α < 2 / sigmaNorm2 A ^ 2`, then
`Matrix.splitQuatFrobNorm (Matrix.splitQuatBenIsraelIter A α k - Matrix.splitQuatPinv A) → 0`
as `k → ∞`. -/
theorem tendsto_frobNorm_splitQuatBenIsraelIter [DecidableEq n]
    {A : Matrix m n (SplitQuaternion ℝ)} (hA : A ≠ 0) {α : ℝ}
    (hα : 0 < α) (hα_lt : α < 2 / sigmaNorm2 A ^ 2) :
    Tendsto
      (fun k ↦
        Matrix.splitQuatFrobNorm
          (Matrix.splitQuatBenIsraelIter A α k - Matrix.splitQuatPinv A))
      atTop (𝓝 0) := by
  simp_rw [splitQuatBenIsraelIter_eq_embeddedSplitIter]
  exact tendsto_frobNorm_embeddedSplitIter hA hα hα_lt

/-- **Exact quadratic error recurrence in split-quaternion arithmetic**: with
`E k = Matrix.splitQuatBenIsraelIter A α k - Matrix.splitQuatPinv A`,
`E (k + 1) = -(E k * A * E k)`. -/
theorem splitQuatBenIsraelIter_error_recurrence (A : Matrix m n (SplitQuaternion ℝ)) (α : ℝ)
    (k : ℕ) :
    let E : ℕ → Matrix n m (SplitQuaternion ℝ) :=
      fun j ↦ Matrix.splitQuatBenIsraelIter A α j - Matrix.splitQuatPinv A
    E (k + 1) = -(E k * A * E k) := by
  dsimp only; apply realRep_injective
  simp only [realRep_sub, realRep_neg, realRep_mul, realRep_splitQuatBenIsraelIter,
    realRep_splitQuatPinv]
  exact benIsraelIter_error_recurrence (realRep A) α k

/-- **Quadratic Frobenius error bound for the native iteration**
(`\label{thm:native_equivalence}` / `\label{eq:split_quadratic_bound}`):
`‖E (k + 1)‖_F ≤ Real.sqrt 2 * sigmaNorm2 A * ‖E k‖_F ^ 2`. -/
theorem splitQuatBenIsraelIter_error_quadratic_frob_bound [DecidableEq n]
    (A : Matrix m n (SplitQuaternion ℝ)) (α : ℝ) (k : ℕ) :
    let E : ℕ → Matrix n m (SplitQuaternion ℝ) :=
      fun j ↦ Matrix.splitQuatBenIsraelIter A α j - Matrix.splitQuatPinv A
    Matrix.splitQuatFrobNorm (E (k + 1)) ≤
      Real.sqrt 2 * sigmaNorm2 A * Matrix.splitQuatFrobNorm (E k) ^ 2 := by
  dsimp only; simp_rw [splitQuatBenIsraelIter_eq_embeddedSplitIter]
  exact embeddedSplitIter_error_quadratic_frob_bound A α k

/-- `H`-Hermiticity of `A * Matrix.splitQuatBenIsraelIter A α k` for every `k`. -/
theorem conjITranspose_mul_splitQuatBenIsraelIter (A : Matrix m n (SplitQuaternion ℝ)) (α : ℝ)
    (k : ℕ) :
    Matrix.conjITranspose (A * Matrix.splitQuatBenIsraelIter A α k) =
      A * Matrix.splitQuatBenIsraelIter A α k := by
  apply realRep_injective
  rw [realRep_conjITranspose, realRep_mul, realRep_splitQuatBenIsraelIter]
  exact (isSymm_mul_benIsraelIter (realRep A) α k).eq

/-- `H`-Hermiticity of `Matrix.splitQuatBenIsraelIter A α k * A` for every `k`. -/
theorem conjITranspose_splitQuatBenIsraelIter_mul (A : Matrix m n (SplitQuaternion ℝ)) (α : ℝ)
    (k : ℕ) :
    Matrix.conjITranspose (Matrix.splitQuatBenIsraelIter A α k * A) =
      Matrix.splitQuatBenIsraelIter A α k * A := by
  apply realRep_injective
  rw [realRep_conjITranspose, realRep_mul, realRep_splitQuatBenIsraelIter]
  exact (isSymm_benIsraelIter_mul (realRep A) α k).eq

/-- **Exact residual-to-error identity in split-quaternion arithmetic**:
`Matrix.splitQuatBenIsraelIter A α k - Matrix.splitQuatPinv A` equals
`Matrix.splitQuatPinv A * (A * Matrix.splitQuatBenIsraelIter A α k * A - A) *`
`Matrix.splitQuatPinv A`. -/
theorem splitQuatBenIsraelIter_error_eq_splitQuatPinv_residual
    (A : Matrix m n (SplitQuaternion ℝ)) (α : ℝ) (k : ℕ) :
    Matrix.splitQuatBenIsraelIter A α k - Matrix.splitQuatPinv A =
      Matrix.splitQuatPinv A * (A * Matrix.splitQuatBenIsraelIter A α k * A - A) *
        Matrix.splitQuatPinv A := by
  apply realRep_injective
  simp only [realRep_sub, realRep_mul, realRep_splitQuatBenIsraelIter, realRep_splitQuatPinv]
  exact benIsraelIter_error_eq_pinv_residual_pinv (realRep A) α k

/-- **Absolute Frobenius residual-to-error bound in split-quaternion arithmetic**:
`‖X_k - A†‖_F ≤ ‖(A^σ)†‖_2 ^ 2 * ‖A * X_k * A - A‖_F`. -/
theorem splitQuatBenIsraelIter_error_frob_le_residual
    (A : Matrix m n (SplitQuaternion ℝ)) (α : ℝ) (k : ℕ) :
    Matrix.splitQuatFrobNorm (Matrix.splitQuatBenIsraelIter A α k - Matrix.splitQuatPinv A) ≤
      Matrix.l2OpNorm (realRep A).pinv ^ 2 *
        Matrix.splitQuatFrobNorm (A * Matrix.splitQuatBenIsraelIter A α k * A - A) := by
  have hreal := benIsraelIter_error_frob_le_residual (realRep A) α k
  have hsqrt_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hR : Matrix.splitQuatFrobNorm (A * Matrix.splitQuatBenIsraelIter A α k * A - A) =
      (Real.sqrt 2)⁻¹ * Matrix.matrixFrobNorm
        (realRep A * Matrix.benIsraelIter (realRep A) α k * realRep A - realRep A) := by
    have h := matrixFrobNorm_realRep (A * Matrix.splitQuatBenIsraelIter A α k * A - A)
    rw [realRep_sub, realRep_mul, realRep_mul, realRep_splitQuatBenIsraelIter] at h
    rw [h, ← mul_assoc, inv_mul_cancel₀ hsqrt_pos.ne', one_mul]
  rw [splitQuatFrobNorm_sub_splitQuatPinv, realRep_splitQuatBenIsraelIter, hR]
  calc (Real.sqrt 2)⁻¹ *
        Matrix.matrixFrobNorm (Matrix.benIsraelIter (realRep A) α k - (realRep A).pinv)
      ≤ (Real.sqrt 2)⁻¹ * (Matrix.l2OpNorm (realRep A).pinv ^ 2 *
          Matrix.matrixFrobNorm (realRep A * Matrix.benIsraelIter (realRep A) α k *
            realRep A - realRep A)) :=
        mul_le_mul_of_nonneg_left hreal (inv_nonneg.mpr hsqrt_pos.le)
    _ = Matrix.l2OpNorm (realRep A).pinv ^ 2 * ((Real.sqrt 2)⁻¹ *
          Matrix.matrixFrobNorm (realRep A * Matrix.benIsraelIter (realRep A) α k *
            realRep A - realRep A)) := by ring

end StepAndIter

section PenroseResiduals

/-- First normalized Penrose residual `‖A * X * A - A‖_F / ‖A‖_F`, set to `0` when `A = 0`. -/
noncomputable def penroseRes1
    (A : Matrix m n (SplitQuaternion ℝ)) (X : Matrix n m (SplitQuaternion ℝ)) : ℝ :=
  if Matrix.splitQuatFrobNorm A = 0 then 0
  else Matrix.splitQuatFrobNorm (A * X * A - A) / Matrix.splitQuatFrobNorm A

/-- Second normalized Penrose residual `‖X * A * X - X‖_F / ‖X‖_F`, set to `0` when `X = 0`. -/
noncomputable def penroseRes2
    (A : Matrix m n (SplitQuaternion ℝ)) (X : Matrix n m (SplitQuaternion ℝ)) : ℝ :=
  if Matrix.splitQuatFrobNorm X = 0 then 0
  else Matrix.splitQuatFrobNorm (X * A * X - X) / Matrix.splitQuatFrobNorm X

/-- Third normalized Penrose residual `‖(A * X)^H - A * X‖_F / ‖A * X‖_F` (`0` if `A * X = 0`). -/
noncomputable def penroseRes3
    (A : Matrix m n (SplitQuaternion ℝ)) (X : Matrix n m (SplitQuaternion ℝ)) : ℝ :=
  if Matrix.splitQuatFrobNorm (A * X) = 0 then 0
  else Matrix.splitQuatFrobNorm (Matrix.conjITranspose (A * X) - A * X) /
    Matrix.splitQuatFrobNorm (A * X)

/-- Fourth normalized Penrose residual `‖(X * A)^H - X * A‖_F / ‖X * A‖_F` (`0` if `X * A = 0`). -/
noncomputable def penroseRes4
    (A : Matrix m n (SplitQuaternion ℝ)) (X : Matrix n m (SplitQuaternion ℝ)) : ℝ :=
  if Matrix.splitQuatFrobNorm (X * A) = 0 then 0
  else Matrix.splitQuatFrobNorm (Matrix.conjITranspose (X * A) - X * A) /
    Matrix.splitQuatFrobNorm (X * A)

/-- Simplified quotient form of `penroseRes1`. -/
theorem penroseRes1_eq_div
    (A : Matrix m n (SplitQuaternion ℝ)) (X : Matrix n m (SplitQuaternion ℝ)) :
    penroseRes1 A X = Matrix.splitQuatFrobNorm (A * X * A - A) / Matrix.splitQuatFrobNorm A := by
  rw [penroseRes1]; split_ifs with h <;> simp [h]

/-- Simplified quotient form of `penroseRes2`. -/
theorem penroseRes2_eq_div
    (A : Matrix m n (SplitQuaternion ℝ)) (X : Matrix n m (SplitQuaternion ℝ)) :
    penroseRes2 A X = Matrix.splitQuatFrobNorm (X * A * X - X) / Matrix.splitQuatFrobNorm X := by
  rw [penroseRes2]; split_ifs with h <;> simp [h]

/-- Simplified quotient form of `penroseRes3`. -/
theorem penroseRes3_eq_div
    (A : Matrix m n (SplitQuaternion ℝ)) (X : Matrix n m (SplitQuaternion ℝ)) :
    penroseRes3 A X = Matrix.splitQuatFrobNorm (Matrix.conjITranspose (A * X) - A * X) /
      Matrix.splitQuatFrobNorm (A * X) := by
  rw [penroseRes3]; split_ifs with h <;> simp [h]

/-- Simplified quotient form of `penroseRes4`. -/
theorem penroseRes4_eq_div
    (A : Matrix m n (SplitQuaternion ℝ)) (X : Matrix n m (SplitQuaternion ℝ)) :
    penroseRes4 A X = Matrix.splitQuatFrobNorm (Matrix.conjITranspose (X * A) - X * A) /
      Matrix.splitQuatFrobNorm (X * A) := by
  rw [penroseRes4]; split_ifs with h <;> simp [h]

private lemma splitQuatFrobNorm_div_eq_matrixFrobNorm_div {p q : Type*} [Fintype p] [Fintype q]
    (B : Matrix p q (SplitQuaternion ℝ)) {r s : Type*} [Fintype r] [Fintype s]
    (C : Matrix r s (SplitQuaternion ℝ)) :
    Matrix.splitQuatFrobNorm B / Matrix.splitQuatFrobNorm C =
      Matrix.matrixFrobNorm (realRep B) / Matrix.matrixFrobNorm (realRep C) := by
  have hsqrt : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
  rw [matrixFrobNorm_realRep, matrixFrobNorm_realRep, mul_div_mul_left _ _ hsqrt]

/-- Exact invariance of `penroseRes1` under `realRep`. -/
theorem penroseRes1_eq_real
    (A : Matrix m n (SplitQuaternion ℝ)) (X : Matrix n m (SplitQuaternion ℝ)) :
    penroseRes1 A X = Matrix.matrixFrobNorm (realRep A * realRep X * realRep A - realRep A) /
      Matrix.matrixFrobNorm (realRep A) := by
  rw [penroseRes1_eq_div, splitQuatFrobNorm_div_eq_matrixFrobNorm_div, realRep_sub, realRep_mul,
    realRep_mul]

/-- Exact invariance of `penroseRes2` under `realRep`. -/
theorem penroseRes2_eq_real
    (A : Matrix m n (SplitQuaternion ℝ)) (X : Matrix n m (SplitQuaternion ℝ)) :
    penroseRes2 A X = Matrix.matrixFrobNorm (realRep X * realRep A * realRep X - realRep X) /
      Matrix.matrixFrobNorm (realRep X) := by
  rw [penroseRes2_eq_div, splitQuatFrobNorm_div_eq_matrixFrobNorm_div, realRep_sub, realRep_mul,
    realRep_mul]

/-- Exact invariance of `penroseRes3` under `realRep`. -/
theorem penroseRes3_eq_real
    (A : Matrix m n (SplitQuaternion ℝ)) (X : Matrix n m (SplitQuaternion ℝ)) :
    penroseRes3 A X = Matrix.matrixFrobNorm ((realRep A * realRep X)ᵀ - realRep A * realRep X) /
      Matrix.matrixFrobNorm (realRep A * realRep X) := by
  rw [penroseRes3_eq_div, splitQuatFrobNorm_div_eq_matrixFrobNorm_div, realRep_sub,
    realRep_conjITranspose, realRep_mul]

/-- Exact invariance of `penroseRes4` under `realRep`. -/
theorem penroseRes4_eq_real
    (A : Matrix m n (SplitQuaternion ℝ)) (X : Matrix n m (SplitQuaternion ℝ)) :
    penroseRes4 A X = Matrix.matrixFrobNorm ((realRep X * realRep A)ᵀ - realRep X * realRep A) /
      Matrix.matrixFrobNorm (realRep X * realRep A) := by
  rw [penroseRes4_eq_div, splitQuatFrobNorm_div_eq_matrixFrobNorm_div, realRep_sub,
    realRep_conjITranspose, realRep_mul]

/-- The third normalized Penrose residual vanishes identically along
`Matrix.splitQuatBenIsraelIter`. -/
theorem penroseRes3_splitQuatBenIsraelIter [DecidableEq m]
    (A : Matrix m n (SplitQuaternion ℝ)) (α : ℝ) (k : ℕ) :
    penroseRes3 A (Matrix.splitQuatBenIsraelIter A α k) = 0 := by
  rw [penroseRes3_eq_div, conjITranspose_mul_splitQuatBenIsraelIter, sub_self,
    Matrix.splitQuatFrobNorm_zero, zero_div]

/-- The fourth normalized Penrose residual vanishes identically along
`Matrix.splitQuatBenIsraelIter`. -/
theorem penroseRes4_splitQuatBenIsraelIter [DecidableEq m]
    (A : Matrix m n (SplitQuaternion ℝ)) (α : ℝ) (k : ℕ) :
    penroseRes4 A (Matrix.splitQuatBenIsraelIter A α k) = 0 := by
  rw [penroseRes4_eq_div, conjITranspose_splitQuatBenIsraelIter_mul, sub_self,
    Matrix.splitQuatFrobNorm_zero, zero_div]

/-- **Relative Frobenius residual-to-error bound in split-quaternion arithmetic**: for `A ≠ 0`,
`‖X_k - A†‖_F / ‖A†‖_F ≤ (‖(A^σ)†‖_2 ^ 2 * ‖A‖_F / ‖A†‖_F) * penroseRes1 A X_k`. -/
theorem splitQuatBenIsraelIter_rel_error_frob_le [DecidableEq m]
    {A : Matrix m n (SplitQuaternion ℝ)} (hA : A ≠ 0) (α : ℝ) (k : ℕ) :
    Matrix.splitQuatFrobNorm (Matrix.splitQuatBenIsraelIter A α k - Matrix.splitQuatPinv A) /
        Matrix.splitQuatFrobNorm (Matrix.splitQuatPinv A) ≤
      (Matrix.l2OpNorm (realRep A).pinv ^ 2 * Matrix.splitQuatFrobNorm A /
          Matrix.splitQuatFrobNorm (Matrix.splitQuatPinv A)) *
        penroseRes1 A (Matrix.splitQuatBenIsraelIter A α k) := by
  have hA_pos : 0 < Matrix.splitQuatFrobNorm A :=
    lt_of_le_of_ne (Matrix.splitQuatFrobNorm_nonneg A)
      (Ne.symm (mt Matrix.splitQuatFrobNorm_eq_zero_iff.mp hA))
  have hP_ne : Matrix.splitQuatPinv A ≠ 0 :=
    fun h0 ↦ hA (by simpa [h0] using (Matrix.mul_splitQuatPinv_mul_self A).symm)
  have hP_pos : 0 < Matrix.splitQuatFrobNorm (Matrix.splitQuatPinv A) :=
    lt_of_le_of_ne (Matrix.splitQuatFrobNorm_nonneg _)
      (Ne.symm (mt Matrix.splitQuatFrobNorm_eq_zero_iff.mp hP_ne))
  have hbound := splitQuatBenIsraelIter_error_frob_le_residual A α k
  rw [penroseRes1_eq_div]
  calc Matrix.splitQuatFrobNorm
          (Matrix.splitQuatBenIsraelIter A α k - Matrix.splitQuatPinv A) /
          Matrix.splitQuatFrobNorm (Matrix.splitQuatPinv A)
      ≤ (Matrix.l2OpNorm (realRep A).pinv ^ 2 *
          Matrix.splitQuatFrobNorm (A * Matrix.splitQuatBenIsraelIter A α k * A - A)) /
          Matrix.splitQuatFrobNorm (Matrix.splitQuatPinv A) :=
        div_le_div_of_nonneg_right hbound hP_pos.le
    _ = (Matrix.l2OpNorm (realRep A).pinv ^ 2 * Matrix.splitQuatFrobNorm A /
          Matrix.splitQuatFrobNorm (Matrix.splitQuatPinv A)) *
          (Matrix.splitQuatFrobNorm (A * Matrix.splitQuatBenIsraelIter A α k * A - A) /
            Matrix.splitQuatFrobNorm A) := by
        field_simp [hA_pos.ne', hP_pos.ne']

end PenroseResiduals

end NativeSplitNS

end Papers.arxiv_2607_29270
