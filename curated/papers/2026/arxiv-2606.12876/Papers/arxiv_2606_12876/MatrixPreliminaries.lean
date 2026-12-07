module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Liza Babaoglu, Shuangyi Chen, Ashish
   Khisti, "Multi-Bitwidth Quantization for LLMs Using Additive Codebooks", arXiv:2606.12876
   (v2), https://arxiv.org/abs/2606.12876v2. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.Vec
public import Mathlib.Basic.Real.Basic

/-!
# Matrix Frobenius Norm, Vectorization, and Weighted MSE Preliminaries

Foundational definitions and algebraic identities for squared Frobenius norms, matrix
vectorization, Kronecker products (`vec_mul_eq_kronecker_mulVec`, used in Theorem 4 Step 1),
and sample/task-normalized weighted mean squared error from *Multi-Bitwidth Quantization for
LLMs Using Additive Codebooks* (`arXiv:2606.12876v2`) under standard Lean axioms.
-/

public section

noncomputable section

open scoped BigOperators Kronecker Matrix
open Matrix

namespace Papers.arxiv_2606_12876

/-! ### 1. Matrix Frobenius Norm Squared, Vectorization, and Trace Calculus -/

section FrobeniusAndVec

variable {ι κ ν : Type*} [Fintype ι] [Fintype κ]

/-- Squared Frobenius norm $\|A\|_F^2 = \sum_{i, j} A_{i, j}^2$ of `A : Matrix ι κ ℝ`. -/
@[expose]
def frobeniusSq (A : Matrix ι κ ℝ) : ℝ := ∑ i : ι, ∑ j : κ, (A i j) ^ 2
/-- Definitional unfolding of `frobeniusSq`. -/
lemma frobeniusSq_def (A : Matrix ι κ ℝ) : frobeniusSq A = ∑ i : ι, ∑ j : κ, (A i j) ^ 2 := rfl
/-- The squared Frobenius norm of the zero matrix is zero. -/
@[simp, grind =]
theorem frobeniusSq_zero : frobeniusSq (0 : Matrix ι κ ℝ) = 0 := by simp [frobeniusSq]
/-- The squared Frobenius norm of any real matrix is nonnegative. -/
theorem frobeniusSq_nonneg (A : Matrix ι κ ℝ) : 0 ≤ frobeniusSq A :=
  Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
/-- The squared Frobenius norm vanishes if and only if the matrix is zero. -/
@[simp, grind =]
theorem frobeniusSq_eq_zero_iff (A : Matrix ι κ ℝ) : frobeniusSq A = 0 ↔ A = 0 := by
  constructor
  · intro h
    have hrow : ∀ i ∈ (Finset.univ : Finset ι), ∑ j : κ, (A i j) ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦
        Finset.sum_nonneg fun j _ ↦ sq_nonneg (A i j)).mp h
    ext i j
    have hcol : ∀ k ∈ (Finset.univ : Finset κ), (A i k) ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ sq_nonneg (A i k)).mp
        (hrow i (Finset.mem_univ i))
    exact sq_eq_zero_iff.mp (hcol j (Finset.mem_univ j))
  · rintro rfl; exact frobeniusSq_zero
/-- The squared Frobenius norm is invariant under negation. -/
@[simp, grind =]
theorem frobeniusSq_neg (A : Matrix ι κ ℝ) : frobeniusSq (-A) = frobeniusSq A := by
  simp [frobeniusSq]
/-- The squared Frobenius norm of a matrix difference is symmetric:
$\|A - B\|_F^2 = \|B - A\|_F^2$. -/
theorem frobeniusSq_sub_comm (A B : Matrix ι κ ℝ) :
    frobeniusSq (A - B) = frobeniusSq (B - A) := by rw [← neg_sub B A, frobeniusSq_neg]
/-- Scaling a matrix by $c \in \mathbb{R}$ scales its squared Frobenius norm by $c^2$. -/
@[simp, grind =]
theorem frobeniusSq_smul (c : ℝ) (A : Matrix ι κ ℝ) :
    frobeniusSq (c • A) = c ^ 2 * frobeniusSq A := by
  simp only [frobeniusSq, Matrix.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum]
/-- The squared Frobenius norm is invariant under matrix transposition. -/
@[simp, grind =]
theorem frobeniusSq_transpose (A : Matrix ι κ ℝ) : frobeniusSq Aᵀ = frobeniusSq A := by
  rw [frobeniusSq_def, frobeniusSq_def, Finset.sum_comm]; rfl
/-- Trace characterization $\|A\|_F^2 = \mathrm{tr}(A A^\top)$. -/
theorem frobeniusSq_eq_trace_mul_transpose (A : Matrix ι κ ℝ) :
    frobeniusSq A = (A * Aᵀ).trace := by
  simp only [frobeniusSq, Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply, sq]
/-- Dual trace characterization $\|A\|_F^2 = \mathrm{tr}(A^\top A)$. -/
theorem frobeniusSq_eq_trace_transpose_mul (A : Matrix ι κ ℝ) :
    frobeniusSq A = (Aᵀ * A).trace := by
  rw [← frobeniusSq_transpose, frobeniusSq_eq_trace_mul_transpose, transpose_transpose]
/-- The squared Frobenius norm equals the sum of squared entries of `A.vec`. -/
theorem frobeniusSq_eq_sum_vec_sq (A : Matrix ι κ ℝ) :
    frobeniusSq A = ∑ p : κ × ι, (A.vec p) ^ 2 := by
  rw [Fintype.sum_prod_type, Finset.sum_comm]; rfl
/-- Vectorization identity for matrix multiplication:
$\mathrm{vec}(W X) = (X^\top \otimes I_{d_{\mathrm{out}}})\,\mathrm{vec}(W)$. -/
theorem vec_mul_eq_kronecker_mulVec [DecidableEq ι] (W : Matrix ι κ ℝ) (X : Matrix κ ν ℝ) :
    (W * X).vec = (Xᵀ ⊗ₖ (1 : Matrix ι ι ℝ)) *ᵥ W.vec := by
  rw [Matrix.kronecker_mulVec_vec, Matrix.one_mul, Matrix.transpose_transpose]
/-- Right multiplication by $V^\top$ with $V^\top V = I$ preserves the squared Frobenius norm. -/
theorem frobeniusSq_mul_transpose_of_transpose_mul_self_eq_one [Fintype ν] [DecidableEq κ]
    (A : Matrix ι κ ℝ) {V : Matrix ν κ ℝ} (hV : Vᵀ * V = 1) :
    frobeniusSq (A * Vᵀ) = frobeniusSq A := by
  rw [frobeniusSq_eq_trace_mul_transpose, transpose_mul, transpose_transpose, ← Matrix.mul_assoc,
    Matrix.mul_assoc A Vᵀ V, hV, Matrix.mul_one, ← frobeniusSq_eq_trace_mul_transpose]
/-- Right multiplication by $Q$ with $Q Q^\top = I$ preserves the squared Frobenius norm. -/
theorem frobeniusSq_mul_of_mul_transpose_self_eq_one [Fintype ν] [DecidableEq κ]
    (A : Matrix ι κ ℝ) {Q : Matrix κ ν ℝ} (hQ : Q * Qᵀ = 1) :
    frobeniusSq (A * Q) = frobeniusSq A := by
  rw [frobeniusSq_eq_trace_mul_transpose, transpose_mul, ← Matrix.mul_assoc,
    Matrix.mul_assoc A Q Qᵀ, hQ, Matrix.mul_one, ← frobeniusSq_eq_trace_mul_transpose]
/-- Left multiplication by $U$ with $U^\top U = I$ preserves the squared Frobenius norm. -/
theorem frobeniusSq_left_mul_of_transpose_mul_self_eq_one [Fintype ν] [DecidableEq ι]
    {U : Matrix ν ι ℝ} (hU : Uᵀ * U = 1) (A : Matrix ι κ ℝ) :
    frobeniusSq (U * A) = frobeniusSq A := by
  rw [frobeniusSq_eq_trace_transpose_mul, transpose_mul, ← Matrix.mul_assoc,
    Matrix.mul_assoc Aᵀ Uᵀ U, hU, Matrix.mul_one, ← frobeniusSq_eq_trace_transpose_mul]

end FrobeniusAndVec

/-! ### 2. Sample and Task-Normalized Weighted Mean Squared Error -/

section WeightedMSE

variable {ι κ ν : Type*} [Fintype ι] [Fintype κ] [Fintype ν]

/-- Unnormalized weighted squared Frobenius error $\|(W - \widehat{W}) X\|_F^2$ for weight matrices
`W W_hat : Matrix ι κ ℝ` and calibration data matrix `X : Matrix κ ν ℝ`. -/
@[expose]
def rawWMSE (W W_hat : Matrix ι κ ℝ) (X : Matrix κ ν ℝ) : ℝ := frobeniusSq ((W - W_hat) * X)
/-- Definitional unfolding of `rawWMSE`. -/
lemma rawWMSE_def (W W_hat : Matrix ι κ ℝ) (X : Matrix κ ν ℝ) :
    rawWMSE W W_hat X = frobeniusSq ((W - W_hat) * X) := rfl
/-- Unnormalized weighted MSE is always nonnegative. -/
theorem rawWMSE_nonneg (W W_hat : Matrix ι κ ℝ) (X : Matrix κ ν ℝ) : 0 ≤ rawWMSE W W_hat X :=
  frobeniusSq_nonneg _
/-- Unnormalized weighted MSE between a weight matrix and itself is zero. -/
@[simp, grind =]
theorem rawWMSE_self (W : Matrix ι κ ℝ) (X : Matrix κ ν ℝ) : rawWMSE W W X = 0 := by simp [rawWMSE]
/-- Unnormalized weighted MSE is symmetric in `W` and `W_hat`. -/
theorem rawWMSE_symm (W W_hat : Matrix ι κ ℝ) (X : Matrix κ ν ℝ) :
    rawWMSE W W_hat X = rawWMSE W_hat W X := by
  rw [rawWMSE_def, rawWMSE_def, ← neg_sub W_hat W, Matrix.neg_mul, frobeniusSq_neg]
/-- Unnormalized weighted MSE vanishes if and only if $(W - \widehat{W}) X = 0$. -/
@[simp, grind =]
theorem rawWMSE_eq_zero_iff (W W_hat : Matrix ι κ ℝ) (X : Matrix κ ν ℝ) :
    rawWMSE W W_hat X = 0 ↔ (W - W_hat) * X = 0 := frobeniusSq_eq_zero_iff _

/-- Per-sample weighted mean squared error $n^{-1} \|(W - \widehat{W}) X\|_F^2$. -/
@[expose]
def sampleWMSE (W W_hat : Matrix ι κ ℝ) (X : Matrix κ ν ℝ) : ℝ :=
  (Fintype.card ν : ℝ)⁻¹ * frobeniusSq ((W - W_hat) * X)
/-- Definitional unfolding of `sampleWMSE`. -/
lemma sampleWMSE_def (W W_hat : Matrix ι κ ℝ) (X : Matrix κ ν ℝ) :
    sampleWMSE W W_hat X = (Fintype.card ν : ℝ)⁻¹ * frobeniusSq ((W - W_hat) * X) := rfl
/-- Per-sample weighted MSE is nonnegative. -/
theorem sampleWMSE_nonneg (W W_hat : Matrix ι κ ℝ) (X : Matrix κ ν ℝ) : 0 ≤ sampleWMSE W W_hat X :=
  mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (frobeniusSq_nonneg _)
/-- Per-sample weighted MSE between a weight matrix and itself is zero. -/
@[simp, grind =]
theorem sampleWMSE_self (W : Matrix ι κ ℝ) (X : Matrix κ ν ℝ) : sampleWMSE W W X = 0 := by
  simp [sampleWMSE]
/-- Per-sample weighted MSE is symmetric in `W` and `W_hat`. -/
theorem sampleWMSE_symm (W W_hat : Matrix ι κ ℝ) (X : Matrix κ ν ℝ) :
    sampleWMSE W W_hat X = sampleWMSE W_hat W X := by
  simp only [sampleWMSE_def, ← rawWMSE_def, rawWMSE_symm]
/-- On a nonempty sample index type `ν`, `sampleWMSE W W_hat X = 0` if and only if
$(W - \widehat{W}) X = 0$. -/
theorem sampleWMSE_eq_zero_iff [Nonempty ν] (W W_hat : Matrix ι κ ℝ) (X : Matrix κ ν ℝ) :
    sampleWMSE W W_hat X = 0 ↔ (W - W_hat) * X = 0 := by
  have hcard : (Fintype.card ν : ℝ)⁻¹ ≠ 0 :=
    inv_ne_zero (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
  rw [sampleWMSE_def, mul_eq_zero, or_iff_right hcard, frobeniusSq_eq_zero_iff]

/-- Task-normalized weighted mean squared error
$D_{\mathrm{WMSE}}(W, \widehat{W}) = (d_{\mathrm{out}} n)^{-1} \|(W - \widehat{W}) X\|_F^2$. -/
@[expose]
def taskWMSE (W W_hat : Matrix ι κ ℝ) (X : Matrix κ ν ℝ) : ℝ :=
  ((Fintype.card ι : ℝ) * (Fintype.card ν : ℝ))⁻¹ * frobeniusSq ((W - W_hat) * X)
/-- Definitional unfolding of `taskWMSE`. -/
lemma taskWMSE_def (W W_hat : Matrix ι κ ℝ) (X : Matrix κ ν ℝ) :
    taskWMSE W W_hat X =
      ((Fintype.card ι : ℝ) * (Fintype.card ν : ℝ))⁻¹ * frobeniusSq ((W - W_hat) * X) := rfl
/-- When the data matrix is the identity $X = I$, `rawWMSE` reduces to the unweighted squared
Frobenius error $\|W - \widehat{W}\|_F^2$. -/
@[simp, grind =]
theorem rawWMSE_one [DecidableEq κ] (W W_hat : Matrix ι κ ℝ) :
    rawWMSE W W_hat (1 : Matrix κ κ ℝ) = frobeniusSq (W - W_hat) := by simp [rawWMSE]
/-- When the data matrix is the identity $X = I$, `sampleWMSE` reduces to
$d_{\mathrm{in}}^{-1} \|W - \widehat{W}\|_F^2$. -/
@[simp, grind =]
theorem sampleWMSE_one [DecidableEq κ] (W W_hat : Matrix ι κ ℝ) :
    sampleWMSE W W_hat (1 : Matrix κ κ ℝ) =
      (Fintype.card κ : ℝ)⁻¹ * frobeniusSq (W - W_hat) := by simp [sampleWMSE]
/-- When the data matrix is the identity $X = I$, `taskWMSE` reduces to the entrywise mean squared
error $(d_{\mathrm{out}} d_{\mathrm{in}})^{-1} \|W - \widehat{W}\|_F^2$. -/
@[simp, grind =]
theorem taskWMSE_one [DecidableEq κ] (W W_hat : Matrix ι κ ℝ) :
    taskWMSE W W_hat (1 : Matrix κ κ ℝ) =
      ((Fintype.card ι : ℝ) * (Fintype.card κ : ℝ))⁻¹ * frobeniusSq (W - W_hat) := by
  simp [taskWMSE]
/-- Trace reformulation of the task-normalized weighted MSE:
$D_{\mathrm{WMSE}}(W, \widehat{W}) = d_{\mathrm{out}}^{-1} \mathrm{tr}\big((W - \widehat{W})
(n^{-1} X X^\top) (W - \widehat{W})^\top\big)$. -/
theorem taskWMSE_eq_trace (W W_hat : Matrix ι κ ℝ) (X : Matrix κ ν ℝ) :
    taskWMSE W W_hat X = (Fintype.card ι : ℝ)⁻¹ *
      ((W - W_hat) * ((Fintype.card ν : ℝ)⁻¹ • (X * Xᵀ)) * (W - W_hat)ᵀ).trace := by
  rw [taskWMSE_def, frobeniusSq_eq_trace_mul_transpose, Matrix.transpose_mul,
    Matrix.mul_smul, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, ← Matrix.mul_assoc,
    ← Matrix.mul_assoc, _root_.mul_inv_rev]; ring
/-- Task-normalized weighted MSE is always nonnegative. -/
theorem taskWMSE_nonneg (W W_hat : Matrix ι κ ℝ) (X : Matrix κ ν ℝ) : 0 ≤ taskWMSE W W_hat X :=
  mul_nonneg (inv_nonneg.mpr (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)))
    (frobeniusSq_nonneg _)
/-- Task-normalized weighted MSE between a weight matrix and itself vanishes. -/
@[simp, grind =]
theorem taskWMSE_self (W : Matrix ι κ ℝ) (X : Matrix κ ν ℝ) : taskWMSE W W X = 0 := by
  simp [taskWMSE]
/-- Task-normalized weighted MSE is symmetric in `W` and `W_hat`. -/
theorem taskWMSE_symm (W W_hat : Matrix ι κ ℝ) (X : Matrix κ ν ℝ) :
    taskWMSE W W_hat X = taskWMSE W_hat W X := by
  simp only [taskWMSE_def, ← rawWMSE_def, rawWMSE_symm]
/-- On nonempty output and sample index sets, `taskWMSE W W_hat X = 0` if and only if
$(W - \widehat{W}) X = 0$. -/
theorem taskWMSE_eq_zero_iff [Nonempty ι] [Nonempty ν]
    (W W_hat : Matrix ι κ ℝ) (X : Matrix κ ν ℝ) :
    taskWMSE W W_hat X = 0 ↔ (W - W_hat) * X = 0 := by
  have hcard : ((Fintype.card ι : ℝ) * (Fintype.card ν : ℝ))⁻¹ ≠ 0 :=
    inv_ne_zero (mul_ne_zero (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
      (Nat.cast_ne_zero.mpr Fintype.card_ne_zero))
  rw [taskWMSE_def, mul_eq_zero, or_iff_right hcard, frobeniusSq_eq_zero_iff]

end WeightedMSE

end Papers.arxiv_2606_12876
