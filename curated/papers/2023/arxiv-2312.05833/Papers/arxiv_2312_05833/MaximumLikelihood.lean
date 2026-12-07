module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joshua Pilipovsky, Panagiotis Tsiotras,
   "Data-Driven Robust Covariance Control for Uncertain Linear Systems", arXiv:2312.05833 (v1),
   https://arxiv.org/abs/2312.05833. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.HermitianInverse
public import PaperLib.Analysis.Matrix.Loewner.Basic
public import PaperLib.Analysis.Matrix.LogDet
public import PaperLib.LinearAlgebra.Matrix.GeneralizedInverse
public import Mathlib.Data.Matrix.ColumnRowPartitioned

/-!
# Maximum Likelihood Disturbance Estimation for Uncertain Linear Systems

This module formalizes Subsection 4.1 and Appendices B–C of Joshua Pilipovsky and Panagiotis
Tsiotras, *"Data-Driven Robust Covariance Control for Uncertain Linear Systems"*
(`arXiv:2312.05833v1`), covering model-free data consistency, Gaussian maximum likelihood
estimation (MLE) of unknown disturbance realizations, difference-of-convex (DC) Schur-complement
reformulation and lossless global optimality equivalence, and the closed-form orthogonal-projection
MLE solution under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2312_05833.stackedDataMatrix`, `Papers.arxiv_2312_05833.dataProj`,
  `Papers.arxiv_2312_05833.consistencyProj`, `Papers.arxiv_2312_05833.IsDataConsistent`,
  `Papers.arxiv_2312_05833.isDataConsistent_iff_exists_linear_model`: stacked data matrix
  $S = [U_{0,T}; X_{0,T}]$, projectors $S^\dagger S$ and $\Gamma = I_T - S^\dagger S$, and
  equivalence of $(X_{1,T} - \Xi_{0,T})\Gamma = 0$ with
  $X_{1,T} = A X_{0,T} + B U_{0,T} + \Xi_{0,T}$.
- `Papers.arxiv_2312_05833.gaussianNoisePDF`, `Papers.arxiv_2312_05833.mleLogLikelihood`,
  `Papers.arxiv_2312_05833.mleLogLikelihood_eq_of_posDef`,
  `Papers.arxiv_2312_05833.mleNonconvexObj`, `Papers.arxiv_2312_05833.mleDCObj`,
  `Papers.arxiv_2312_05833.mleLMI`, `Papers.arxiv_2312_05833.posSemidef_mleLMI_iff`,
  `Papers.arxiv_2312_05833.convexOn_half_trace`,
  `Papers.arxiv_2312_05833.convexOn_neg_half_mul_log_det`,
  `Papers.arxiv_2312_05833.mleNonconvexObj_le_mleDCObj_of_posSemidef_mleLMI`,
  `Papers.arxiv_2312_05833.mleDCObj_eq_mleNonconvexObj_iff_of_posSemidef_mleLMI`,
  `Papers.arxiv_2312_05833.trace_half_one_mul_sub_eq_zero_iff`: Gaussian log-likelihood trace
  reduction and lossless DC LMI relaxation.
- `Papers.arxiv_2312_05833.IsMLEFeasible`, `Papers.arxiv_2312_05833.IsMLEOptimal`,
  `Papers.arxiv_2312_05833.IsMLEDCFeasible`, `Papers.arxiv_2312_05833.IsMLEDCProgramOptimal`,
  `Papers.arxiv_2312_05833.convex_setOf_isMLEDCFeasible`,
  `Papers.arxiv_2312_05833.isMLEOptimal_iff_isMLEDCProgramOptimal`,
  `Papers.arxiv_2312_05833.IsMLEDCProgramOptimal.eq_quadOverLin_and_isMLEOptimal`:
  Theorem 3 DC feasibility convexity and lossless global optimality equivalence.
- `Papers.arxiv_2312_05833.mleNoiseEst`, `Papers.arxiv_2312_05833.isDataConsistent_mleNoiseEst`,
  `Papers.arxiv_2312_05833.IsDataConsistent.trace_quadOverLin_eq_add`,
  `Papers.arxiv_2312_05833.mleLogLikelihood_le_mleNoiseEst`,
  `Papers.arxiv_2312_05833.mleLogLikelihood_eq_mleNoiseEst_iff`,
  `Papers.arxiv_2312_05833.eq_mleNoiseEst_of_kkt_stationarity`: closed-form MLE solution
  $\Xi_{0,T}^\star = X_{1,T}(I_T - S^\dagger S)$, unique global optimality, and KKT uniqueness.

## Source correspondence

- Subsection 4.1 (`\label{eq:dynamics_realization}`–`\label{eq:ML_estimation}`) and Appendices B–C:
  Equations (17)–(21), Theorem 3, Corollary 1.

## Formalization Notes

None.
-/

public section

noncomputable section

open Matrix
open scoped Matrix MatrixOrder

namespace Papers.arxiv_2312_05833

/-! ### Subsection 4.1: Stacked Data Matrix, Orthogonal Projectors, and Model-Free Consistency -/

section Consistency

variable {m n : Type*} {T : ℕ}

/-- The augmented input-state data matrix $S := [U_{0,T}; X_{0,T}]$. -/
def stackedDataMatrix (U₀ : Matrix m (Fin T) ℝ) (X₀ : Matrix n (Fin T) ℝ) :
    Matrix (m ⊕ n) (Fin T) ℝ := Matrix.fromRows U₀ X₀

/-- Definitional expansion of `stackedDataMatrix`. -/
theorem stackedDataMatrix_def (U₀ : Matrix m (Fin T) ℝ) (X₀ : Matrix n (Fin T) ℝ) :
    stackedDataMatrix U₀ X₀ = Matrix.fromRows U₀ X₀ := by rfl

/-- Evaluating `stackedDataMatrix U₀ X₀` on a left-summand row index `Sum.inl i`. -/
@[simp, grind =]
theorem stackedDataMatrix_inl (U₀ : Matrix m (Fin T) ℝ) (X₀ : Matrix n (Fin T) ℝ)
    (i : m) (k : Fin T) : stackedDataMatrix U₀ X₀ (Sum.inl i) k = U₀ i k := by rfl

/-- Evaluating `stackedDataMatrix U₀ X₀` on a right-summand row index `Sum.inr j`. -/
@[simp, grind =]
theorem stackedDataMatrix_inr (U₀ : Matrix m (Fin T) ℝ) (X₀ : Matrix n (Fin T) ℝ)
    (j : n) (k : Fin T) : stackedDataMatrix U₀ X₀ (Sum.inr j) k = X₀ j k := by rfl

/-- Factoring the linear state-input dynamics $A X_{0,T} + B U_{0,T}$ through `[B \ A] S`. -/
theorem fromCols_mul_stackedDataMatrix [Fintype m] [Fintype n]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (U₀ : Matrix m (Fin T) ℝ) (X₀ : Matrix n (Fin T) ℝ) :
    Matrix.fromCols B A * stackedDataMatrix U₀ X₀ = A * X₀ + B * U₀ := by
  rw [stackedDataMatrix_def, Matrix.fromCols_mul_fromRows, add_comm]

variable [Fintype m] [Fintype n]

/-- The row-space orthogonal projection matrix $S^\dagger S \in \mathbb{R}^{T \times T}$. -/
def dataProj (U₀ : Matrix m (Fin T) ℝ) (X₀ : Matrix n (Fin T) ℝ) : Matrix (Fin T) (Fin T) ℝ :=
  (stackedDataMatrix U₀ X₀).pinv * stackedDataMatrix U₀ X₀

/-- Definitional expansion of `dataProj`. -/
theorem dataProj_def (U₀ : Matrix m (Fin T) ℝ) (X₀ : Matrix n (Fin T) ℝ) :
    dataProj U₀ X₀ = (stackedDataMatrix U₀ X₀).pinv * stackedDataMatrix U₀ X₀ := by rfl

/-- The complementary kernel orthogonal projection $\Gamma := I_T - S^\dagger S$. -/
def consistencyProj (U₀ : Matrix m (Fin T) ℝ) (X₀ : Matrix n (Fin T) ℝ) :
    Matrix (Fin T) (Fin T) ℝ := 1 - dataProj U₀ X₀

/-- Definitional expansion of `consistencyProj`. -/
theorem consistencyProj_def (U₀ : Matrix m (Fin T) ℝ) (X₀ : Matrix n (Fin T) ℝ) :
    consistencyProj U₀ X₀ = 1 - dataProj U₀ X₀ := by rfl

/-- `dataProj U₀ X₀` and `consistencyProj U₀ X₀` sum to the identity matrix $I_T$. -/
@[simp, grind =]
theorem dataProj_add_consistencyProj (U₀ : Matrix m (Fin T) ℝ) (X₀ : Matrix n (Fin T) ℝ) :
    dataProj U₀ X₀ + consistencyProj U₀ X₀ = 1 := add_sub_cancel (dataProj U₀ X₀) 1

/-- `consistencyProj U₀ X₀` and `dataProj U₀ X₀` sum to the identity matrix $I_T$. -/
@[simp, grind =]
theorem consistencyProj_add_dataProj (U₀ : Matrix m (Fin T) ℝ) (X₀ : Matrix n (Fin T) ℝ) :
    consistencyProj U₀ X₀ + dataProj U₀ X₀ = 1 := sub_add_cancel 1 (dataProj U₀ X₀)

/-- `dataProj U₀ X₀` is Hermitian (symmetric over $\mathbb{R}$). -/
theorem isHermitian_dataProj (U₀ : Matrix m (Fin T) ℝ) (X₀ : Matrix n (Fin T) ℝ) :
    (dataProj U₀ X₀).IsHermitian :=
  (Matrix.isMoorePenroseInverse_pinv (stackedDataMatrix U₀ X₀)).isHermitian_mul_right

/-- `dataProj U₀ X₀` is symmetric: $(S^\dagger S)^\intercal = S^\dagger S$. -/
@[simp, grind =]
theorem transpose_dataProj (U₀ : Matrix m (Fin T) ℝ) (X₀ : Matrix n (Fin T) ℝ) :
    (dataProj U₀ X₀)ᵀ = dataProj U₀ X₀ := by
  simpa only [Matrix.IsHermitian, conjTranspose_eq_transpose_of_trivial] using
    isHermitian_dataProj U₀ X₀

/-- `dataProj U₀ X₀` is idempotent: $(S^\dagger S)(S^\dagger S) = S^\dagger S$. -/
@[simp, grind =]
theorem dataProj_mul_self (U₀ : Matrix m (Fin T) ℝ) (X₀ : Matrix n (Fin T) ℝ) :
    dataProj U₀ X₀ * dataProj U₀ X₀ = dataProj U₀ X₀ :=
  (Matrix.isMoorePenroseInverse_pinv (stackedDataMatrix U₀ X₀)).isInnerInverse
    |>.isIdempotentElem_mul_right

/-- `dataProj U₀ X₀` is positive semidefinite. -/
theorem posSemidef_dataProj (U₀ : Matrix m (Fin T) ℝ) (X₀ : Matrix n (Fin T) ℝ) :
    (dataProj U₀ X₀).PosSemidef := by
  have h : dataProj U₀ X₀ = (dataProj U₀ X₀)ᴴ * dataProj U₀ X₀ := by
    rw [(isHermitian_dataProj U₀ X₀).eq, dataProj_mul_self]
  rw [h]; exact Matrix.posSemidef_conjTranspose_mul_self (dataProj U₀ X₀)

/-- Right-multiplying $S$ by $S^\dagger S$ reproduces $S$. -/
@[simp, grind =]
theorem stackedDataMatrix_mul_dataProj (U₀ : Matrix m (Fin T) ℝ) (X₀ : Matrix n (Fin T) ℝ) :
    stackedDataMatrix U₀ X₀ * dataProj U₀ X₀ = stackedDataMatrix U₀ X₀ := by
  rw [dataProj_def, ← Matrix.mul_assoc]
  exact (Matrix.isMoorePenroseInverse_pinv (stackedDataMatrix U₀ X₀)).1

/-- Right-multiplying $S^\dagger S$ by $S^\dagger$ reproduces $S^\dagger$. -/
@[simp, grind =]
theorem dataProj_mul_pinv (U₀ : Matrix m (Fin T) ℝ) (X₀ : Matrix n (Fin T) ℝ) :
    dataProj U₀ X₀ * (stackedDataMatrix U₀ X₀).pinv = (stackedDataMatrix U₀ X₀).pinv :=
  (Matrix.isMoorePenroseInverse_pinv (stackedDataMatrix U₀ X₀)).2.1

/-- `dataProj U₀ X₀` vanishes if and only if `stackedDataMatrix U₀ X₀` vanishes. -/
@[simp, grind =]
theorem dataProj_eq_zero_iff (U₀ : Matrix m (Fin T) ℝ) (X₀ : Matrix n (Fin T) ℝ) :
    dataProj U₀ X₀ = 0 ↔ stackedDataMatrix U₀ X₀ = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by simp [dataProj_def, h]⟩
  rw [← stackedDataMatrix_mul_dataProj U₀ X₀, h, Matrix.mul_zero]

/-- `consistencyProj U₀ X₀` is Hermitian (symmetric over $\mathbb{R}$). -/
theorem isHermitian_consistencyProj (U₀ : Matrix m (Fin T) ℝ) (X₀ : Matrix n (Fin T) ℝ) :
    (consistencyProj U₀ X₀).IsHermitian := isHermitian_one.sub (isHermitian_dataProj U₀ X₀)

/-- `consistencyProj U₀ X₀` is symmetric: $(I_T - S^\dagger S)^\intercal = I_T - S^\dagger S$. -/
@[simp, grind =]
theorem transpose_consistencyProj (U₀ : Matrix m (Fin T) ℝ) (X₀ : Matrix n (Fin T) ℝ) :
    (consistencyProj U₀ X₀)ᵀ = consistencyProj U₀ X₀ := by
  simpa only [Matrix.IsHermitian, conjTranspose_eq_transpose_of_trivial] using
    isHermitian_consistencyProj U₀ X₀

/-- `dataProj U₀ X₀` and `consistencyProj U₀ X₀` are mutually orthogonal. -/
@[simp, grind =]
theorem dataProj_mul_consistencyProj (U₀ : Matrix m (Fin T) ℝ) (X₀ : Matrix n (Fin T) ℝ) :
    dataProj U₀ X₀ * consistencyProj U₀ X₀ = 0 := by
  rw [consistencyProj_def, Matrix.mul_sub, Matrix.mul_one, dataProj_mul_self, sub_self]

/-- `consistencyProj U₀ X₀` and `dataProj U₀ X₀` are mutually orthogonal. -/
@[simp, grind =]
theorem consistencyProj_mul_dataProj (U₀ : Matrix m (Fin T) ℝ) (X₀ : Matrix n (Fin T) ℝ) :
    consistencyProj U₀ X₀ * dataProj U₀ X₀ = 0 := by
  rw [consistencyProj_def, Matrix.sub_mul, Matrix.one_mul, dataProj_mul_self, sub_self]

/-- `consistencyProj U₀ X₀` is idempotent. -/
@[simp, grind =]
theorem consistencyProj_mul_self (U₀ : Matrix m (Fin T) ℝ) (X₀ : Matrix n (Fin T) ℝ) :
    consistencyProj U₀ X₀ * consistencyProj U₀ X₀ = consistencyProj U₀ X₀ := by
  rw [consistencyProj_def, Matrix.sub_mul, Matrix.one_mul, ← consistencyProj_def,
    dataProj_mul_consistencyProj, sub_zero]

/-- `consistencyProj U₀ X₀` is positive semidefinite. -/
theorem posSemidef_consistencyProj (U₀ : Matrix m (Fin T) ℝ) (X₀ : Matrix n (Fin T) ℝ) :
    (consistencyProj U₀ X₀).PosSemidef := by
  have h : consistencyProj U₀ X₀ = (consistencyProj U₀ X₀)ᴴ * consistencyProj U₀ X₀ := by
    rw [(isHermitian_consistencyProj U₀ X₀).eq, consistencyProj_mul_self]
  rw [h]; exact Matrix.posSemidef_conjTranspose_mul_self (consistencyProj U₀ X₀)

/-- Right-multiplying $S$ by $\Gamma = I_T - S^\dagger S$ vanishes: $S(I_T - S^\dagger S) = 0$. -/
@[simp, grind =]
theorem stackedDataMatrix_mul_consistencyProj
    (U₀ : Matrix m (Fin T) ℝ) (X₀ : Matrix n (Fin T) ℝ) :
    stackedDataMatrix U₀ X₀ * consistencyProj U₀ X₀ = 0 := by
  rw [consistencyProj_def, Matrix.mul_sub, Matrix.mul_one, stackedDataMatrix_mul_dataProj, sub_self]

/-- Model-free data-consistency condition $(X_{1,T} - \Xi_{0,T})(I_T - S^\dagger S) = 0$. -/
def IsDataConsistent (U₀ : Matrix m (Fin T) ℝ) (X₀ X₁ Ξ₀ : Matrix n (Fin T) ℝ) : Prop :=
  (X₁ - Ξ₀) * consistencyProj U₀ X₀ = 0

/-- Definitional expansion of `IsDataConsistent`. -/
theorem isDataConsistent_def (U₀ : Matrix m (Fin T) ℝ) (X₀ X₁ Ξ₀ : Matrix n (Fin T) ℝ) :
    IsDataConsistent U₀ X₀ X₁ Ξ₀ ↔ (X₁ - Ξ₀) * consistencyProj U₀ X₀ = 0 := Iff.rfl

/-- Characterization of `IsDataConsistent U₀ X₀ X₁ Ξ₀`. -/
@[simp, grind =]
theorem isDataConsistent_iff {U₀ : Matrix m (Fin T) ℝ} {X₀ X₁ Ξ₀ : Matrix n (Fin T) ℝ} :
    IsDataConsistent U₀ X₀ X₁ Ξ₀ ↔ (X₁ - Ξ₀) * consistencyProj U₀ X₀ = 0 := Iff.rfl

/-- Under `IsDataConsistent U₀ X₀ X₁ Ξ₀`, $X_{1,T}\Gamma = \Xi_{0,T}\Gamma$. -/
theorem IsDataConsistent.mul_consistencyProj_eq
    {U₀ : Matrix m (Fin T) ℝ} {X₀ X₁ Ξ₀ : Matrix n (Fin T) ℝ}
    (h : IsDataConsistent U₀ X₀ X₁ Ξ₀) :
    X₁ * consistencyProj U₀ X₀ = Ξ₀ * consistencyProj U₀ X₀ := by
  rw [← sub_eq_zero, ← Matrix.sub_mul]; exact h

/-- Under `IsDataConsistent U₀ X₀ X₁ Ξ₀`, $X_{1,T} - \Xi_{0,T} = (X_{1,T} - \Xi_{0,T}) S^\dagger S$.
-/
theorem IsDataConsistent.sub_eq_mul_dataProj
    {U₀ : Matrix m (Fin T) ℝ} {X₀ X₁ Ξ₀ : Matrix n (Fin T) ℝ}
    (h : IsDataConsistent U₀ X₀ X₁ Ξ₀) : X₁ - Ξ₀ = (X₁ - Ξ₀) * dataProj U₀ X₀ := by
  have h1 : (X₁ - Ξ₀) * (dataProj U₀ X₀ + consistencyProj U₀ X₀) = X₁ - Ξ₀ := by
    rw [dataProj_add_consistencyProj, Matrix.mul_one]
  rw [Matrix.mul_add, isDataConsistent_iff.mp h, add_zero] at h1; exact h1.symm

/-- **Model-free consistency equivalence**: $(X_{1,T} - \Xi_{0,T})(I_T - S^\dagger S) = 0$ holds iff
there exist $A \in \mathbb{R}^{n \times n}$ and $B \in \mathbb{R}^{n \times m}$ such that
$X_{1,T} = A X_{0,T} + B U_{0,T} + \Xi_{0,T}$. -/
theorem isDataConsistent_iff_exists_linear_model
    (U₀ : Matrix m (Fin T) ℝ) (X₀ X₁ Ξ₀ : Matrix n (Fin T) ℝ) :
    IsDataConsistent U₀ X₀ X₁ Ξ₀ ↔
      ∃ (A : Matrix n n ℝ) (B : Matrix n m ℝ), X₁ = A * X₀ + B * U₀ + Ξ₀ := by
  refine ⟨fun h ↦ ?_, fun ⟨A, B, hAB⟩ ↦ ?_⟩
  · let M : Matrix n (m ⊕ n) ℝ := (X₁ - Ξ₀) * (stackedDataMatrix U₀ X₀).pinv
    let B : Matrix n m ℝ := M.submatrix id Sum.inl
    let A : Matrix n n ℝ := M.submatrix id Sum.inr
    have hM : Matrix.fromCols B A = M := by ext i (j | j) <;> rfl
    refine ⟨A, B, ?_⟩
    have hsub : X₁ - Ξ₀ = A * X₀ + B * U₀ := by
      calc
        X₁ - Ξ₀ = (X₁ - Ξ₀) * dataProj U₀ X₀ := h.sub_eq_mul_dataProj
        _ = M * stackedDataMatrix U₀ X₀ := by rw [dataProj_def, Matrix.mul_assoc]
        _ = Matrix.fromCols B A * stackedDataMatrix U₀ X₀ := by rw [hM]
        _ = A * X₀ + B * U₀ := fromCols_mul_stackedDataMatrix A B U₀ X₀
    rw [← hsub, sub_add_cancel]
  · rw [isDataConsistent_iff]
    have hsub : X₁ - Ξ₀ = Matrix.fromCols B A * stackedDataMatrix U₀ X₀ := by
      rw [hAB, add_sub_cancel_right, fromCols_mul_stackedDataMatrix]
    rw [hsub, Matrix.mul_assoc, stackedDataMatrix_mul_consistencyProj, Matrix.mul_zero]

end Consistency

/-! ### Subsection 4.1 & Appendices B–C: Multivariate Gaussian MLE, DC Program, and Exact Solution
-/

section MLE

variable {m n : Type*} {T : ℕ}

/-- The block LMI matrix $\begin{bmatrix} \Sigma_\xi & \Xi_{0,T} \\ \Xi_{0,T}^\intercal & U
\end{bmatrix}$ of the DC program. -/
def mleLMI (S_ξ : Matrix n n ℝ) (Ξ₀ : Matrix n (Fin T) ℝ)
    (U : Matrix (Fin T) (Fin T) ℝ) : Matrix (n ⊕ Fin T) (n ⊕ Fin T) ℝ :=
  Matrix.fromBlocks S_ξ Ξ₀ Ξ₀ᵀ U

/-- Definitional expansion of `mleLMI`. -/
theorem mleLMI_def (S_ξ : Matrix n n ℝ) (Ξ₀ : Matrix n (Fin T) ℝ)
    (U : Matrix (Fin T) (Fin T) ℝ) : mleLMI S_ξ Ξ₀ U = Matrix.fromBlocks S_ξ Ξ₀ Ξ₀ᵀ U := by rfl

/-- The first DC component $U \mapsto \frac{1}{2} \mathrm{tr}(U)$ is convex. -/
theorem convexOn_half_trace :
    ConvexOn ℝ Set.univ (fun U : Matrix (Fin T) (Fin T) ℝ ↦ (1 / 2 : ℝ) * U.trace) := by
  refine ⟨convex_univ, fun U₁ _ U₂ _ a b _ _ _ ↦ ?_⟩
  simp only [Matrix.trace_add, Matrix.trace_smul, smul_eq_mul]; linarith

variable [Fintype m] [Fintype n]

/-- Sum of column quadratic forms $\sum_k \xi_k^\intercal M \xi_k =
\mathrm{tr}(\Xi_{0,T}^\intercal M \Xi_{0,T})$. -/
theorem sum_col_dotProduct_mulVec_eq_trace {κ : Type*} [Fintype κ]
    (Ξ₀ : Matrix n κ ℝ) (M : Matrix n n ℝ) :
    (∑ k : κ, (fun i ↦ Ξ₀ i k) ⬝ᵥ (M *ᵥ fun i ↦ Ξ₀ i k)) = (Ξ₀ᵀ * M * Ξ₀).trace := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply,
    Matrix.mulVec, dotProduct]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp_rw [Finset.mul_sum, Finset.sum_mul, mul_assoc]; exact Finset.sum_comm

private lemma posSemidef_trace_eq_zero_iff {ι : Type*} [Fintype ι]
    {P : Matrix ι ι ℝ} (hP : P.PosSemidef) : P.trace = 0 ↔ P = 0 := by
  classical
  refine ⟨fun h ↦ ?_, fun h ↦ by simp [h]⟩
  have htr : P.trace = ∑ i, hP.isHermitian.eigenvalues i := by
    simpa using hP.isHermitian.trace_eq_sum_eigenvalues
  rw [htr, Finset.sum_eq_zero_iff_of_nonneg (fun i _ ↦ hP.eigenvalues_nonneg i)] at h
  exact hP.isHermitian.eigenvalues_eq_zero_iff.mp (funext fun i ↦ h i (Finset.mem_univ i))

/-- Feasibility predicate for the original nonconvex MLE problem: data consistency
`IsDataConsistent U₀ X₀ X₁ Ξ₀` and positive definiteness $\Sigma_\xi \succ 0$. -/
def IsMLEFeasible (U₀ : Matrix m (Fin T) ℝ) (X₀ X₁ Ξ₀ : Matrix n (Fin T) ℝ)
    (S_ξ : Matrix n n ℝ) : Prop :=
  IsDataConsistent U₀ X₀ X₁ Ξ₀ ∧ S_ξ.PosDef

/-- Definitional expansion of `IsMLEFeasible`. -/
theorem isMLEFeasible_def (U₀ : Matrix m (Fin T) ℝ) (X₀ X₁ Ξ₀ : Matrix n (Fin T) ℝ)
    (S_ξ : Matrix n n ℝ) :
    IsMLEFeasible U₀ X₀ X₁ Ξ₀ S_ξ ↔ IsDataConsistent U₀ X₀ X₁ Ξ₀ ∧ S_ξ.PosDef := Iff.rfl

/-- Feasibility predicate for the Theorem 3 DC program: data consistency, $\Sigma_\xi \succ 0$,
and the Schur-complement LMI `mleLMI S_ξ Ξ₀ U ≽ 0`. -/
def IsMLEDCFeasible (U₀ : Matrix m (Fin T) ℝ) (X₀ X₁ Ξ₀ : Matrix n (Fin T) ℝ)
    (S_ξ : Matrix n n ℝ) (U : Matrix (Fin T) (Fin T) ℝ) : Prop :=
  IsDataConsistent U₀ X₀ X₁ Ξ₀ ∧ S_ξ.PosDef ∧ (mleLMI S_ξ Ξ₀ U).PosSemidef

/-- Definitional expansion of `IsMLEDCFeasible`. -/
theorem isMLEDCFeasible_def (U₀ : Matrix m (Fin T) ℝ) (X₀ X₁ Ξ₀ : Matrix n (Fin T) ℝ)
    (S_ξ : Matrix n n ℝ) (U : Matrix (Fin T) (Fin T) ℝ) :
    IsMLEDCFeasible U₀ X₀ X₁ Ξ₀ S_ξ U ↔
      IsDataConsistent U₀ X₀ X₁ Ξ₀ ∧ S_ξ.PosDef ∧ (mleLMI S_ξ Ξ₀ U).PosSemidef := Iff.rfl

/-- **Theorem 3 (convexity of the DC feasible set)**: the joint feasible set
$\{(\Xi_{0,T}, \Sigma_\xi, U) \mid \text{IsMLEDCFeasible}\ U_0\ X_0\ X_1\ \Xi_{0,T}\ \Sigma_\xi\
U\}$ is convex. -/
theorem convex_setOf_isMLEDCFeasible (U₀ : Matrix m (Fin T) ℝ) (X₀ X₁ : Matrix n (Fin T) ℝ) :
    Convex ℝ {p : Matrix n (Fin T) ℝ × Matrix n n ℝ × Matrix (Fin T) (Fin T) ℝ |
      IsMLEDCFeasible U₀ X₀ X₁ p.1 p.2.1 p.2.2} := by
  rintro ⟨Ξ₁, S₁, U₁⟩ ⟨hC₁, hS₁, hL₁⟩ ⟨Ξ₂, S₂, U₂⟩ ⟨hC₂, hS₂, hL₂⟩ a b ha hb hab
  dsimp only at hC₁ hS₁ hL₁ hC₂ hS₂ hL₂ ⊢
  simp only [Set.mem_ofPred_eq, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd]
  refine ⟨?_, ?_, ?_⟩
  · rw [isDataConsistent_iff] at hC₁ hC₂ ⊢
    have hX : X₁ - (a • Ξ₁ + b • Ξ₂) = a • (X₁ - Ξ₁) + b • (X₁ - Ξ₂) := by
      calc
        X₁ - (a • Ξ₁ + b • Ξ₂) = (a + b) • X₁ - (a • Ξ₁ + b • Ξ₂) := by rw [hab, one_smul]
        _ = a • (X₁ - Ξ₁) + b • (X₁ - Ξ₂) := by
              rw [add_smul, smul_sub, smul_sub]; abel
    rw [hX, Matrix.add_mul, Matrix.smul_mul, Matrix.smul_mul, hC₁, hC₂, smul_zero, smul_zero,
      add_zero]
  · rcases ha.eq_or_lt with rfl | ha_pos
    · have hb1 : b = 1 := by linarith
      simpa [hb1] using hS₂
    · exact Matrix.PosDef.add_posSemidef (hS₁.smul ha_pos) (hS₂.posSemidef.smul hb)
  · have hlin : mleLMI (a • S₁ + b • S₂) (a • Ξ₁ + b • Ξ₂) (a • U₁ + b • U₂) =
        a • mleLMI S₁ Ξ₁ U₁ + b • mleLMI S₂ Ξ₂ U₂ := by
      ext (i | i) (j | j) <;> simp [mleLMI_def, Matrix.fromBlocks]
    rw [hlin]
    exact (hL₁.smul ha).add (hL₂.smul hb)

section DecidableN

variable [DecidableEq n]

/-- The zero-mean multivariate Gaussian PDF
$\rho_{\xi}(x) = (2\pi)^{-n/2} (\det \Sigma_{\xi})^{-1/2} \exp(-\tfrac{1}{2} x^\intercal
\Sigma_{\xi}^{-1} x)$. -/
def gaussianNoisePDF (S_ξ : Matrix n n ℝ) (x : n → ℝ) : ℝ :=
  (2 * Real.pi) ^ (-(Fintype.card n : ℝ) / 2) * S_ξ.det ^ (-(1 / 2 : ℝ)) *
    Real.exp (-(1 / 2 : ℝ) * (x ⬝ᵥ S_ξ⁻¹ *ᵥ x))

/-- Definitional expansion of `gaussianNoisePDF`. -/
theorem gaussianNoisePDF_def (S_ξ : Matrix n n ℝ) (x : n → ℝ) :
    gaussianNoisePDF S_ξ x =
      (2 * Real.pi) ^ (-(Fintype.card n : ℝ) / 2) * S_ξ.det ^ (-(1 / 2 : ℝ)) *
        Real.exp (-(1 / 2 : ℝ) * (x ⬝ᵥ S_ξ⁻¹ *ᵥ x)) := by rfl

/-- When $\Sigma_\xi \succ 0$, `gaussianNoisePDF S_ξ x` is strictly positive for every $x$. -/
theorem gaussianNoisePDF_pos {S_ξ : Matrix n n ℝ} (hS : S_ξ.PosDef) (x : n → ℝ) :
    0 < gaussianNoisePDF S_ξ x := by
  rw [gaussianNoisePDF_def]
  have h2pi : 0 < 2 * Real.pi := by positivity
  exact mul_pos (mul_pos (Real.rpow_pos_of_pos h2pi _) (Real.rpow_pos_of_pos hS.det_pos _))
    (Real.exp_pos _)

/-- Exact log-density expansion of `gaussianNoisePDF S_ξ x` for positive-definite $\Sigma_\xi$. -/
theorem log_gaussianNoisePDF_of_posDef {S_ξ : Matrix n n ℝ} (hS : S_ξ.PosDef) (x : n → ℝ) :
    Real.log (gaussianNoisePDF S_ξ x) =
      -((Fintype.card n : ℝ) / 2) * Real.log (2 * Real.pi) -
        (1 / 2 : ℝ) * Real.log S_ξ.det - (1 / 2 : ℝ) * (x ⬝ᵥ S_ξ⁻¹ *ᵥ x) := by
  have h2pi : 0 < 2 * Real.pi := by positivity
  have h1 : 0 < (2 * Real.pi) ^ (-(Fintype.card n : ℝ) / 2) := Real.rpow_pos_of_pos h2pi _
  have h2 : 0 < S_ξ.det ^ (-(1 / 2 : ℝ)) := Real.rpow_pos_of_pos hS.det_pos _
  rw [gaussianNoisePDF_def, Real.log_mul (mul_pos h1 h2).ne' (Real.exp_pos _).ne',
    Real.log_mul h1.ne' h2.ne', Real.log_rpow h2pi, Real.log_rpow hS.det_pos, Real.log_exp]
  ring

/-- The MLE log-likelihood objective $\mathcal{J}_{\mathrm{MLE}}(\Xi_{0,T}, \Sigma_\xi \mid
\mathbb{D}) = \sum_{k=0}^{T-1} \log \rho_\xi(\xi_k)$. -/
def mleLogLikelihood (Ξ₀ : Matrix n (Fin T) ℝ) (S_ξ : Matrix n n ℝ) : ℝ :=
  ∑ k : Fin T, Real.log (gaussianNoisePDF S_ξ (fun i ↦ Ξ₀ i k))

/-- Definitional expansion of `mleLogLikelihood`. -/
theorem mleLogLikelihood_def (Ξ₀ : Matrix n (Fin T) ℝ) (S_ξ : Matrix n n ℝ) :
    mleLogLikelihood Ξ₀ S_ξ =
      ∑ k : Fin T, Real.log (gaussianNoisePDF S_ξ (fun i ↦ Ξ₀ i k)) := by rfl

/-- Sum of inverse-covariance column quadratic forms equals
$\mathrm{tr}(\Xi_{0,T}^\intercal \Sigma_\xi^{-1} \Xi_{0,T})$. -/
theorem sum_col_dotProduct_inv_mulVec_eq_trace (Ξ₀ : Matrix n (Fin T) ℝ) (S_ξ : Matrix n n ℝ) :
    (∑ k : Fin T, (fun i ↦ Ξ₀ i k) ⬝ᵥ (S_ξ⁻¹ *ᵥ fun i ↦ Ξ₀ i k)) =
      (Ξ₀ᵀ * S_ξ⁻¹ * Ξ₀).trace := sum_col_dotProduct_mulVec_eq_trace Ξ₀ S_ξ⁻¹

/-- **Appendix B log-likelihood trace reduction** for $\Sigma_\xi \succ 0$. -/
theorem mleLogLikelihood_eq_of_posDef (Ξ₀ : Matrix n (Fin T) ℝ) {S_ξ : Matrix n n ℝ}
    (hS : S_ξ.PosDef) :
    mleLogLikelihood Ξ₀ S_ξ =
      -((Fintype.card n : ℝ) * (T : ℝ) / 2) * Real.log (2 * Real.pi) -
        ((T : ℝ) / 2 * Real.log S_ξ.det + (1 / 2 : ℝ) * (Ξ₀ᵀ * S_ξ⁻¹ * Ξ₀).trace) := by
  rw [mleLogLikelihood_def]
  simp_rw [log_gaussianNoisePDF_of_posDef hS, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum,
    sum_col_dotProduct_inv_mulVec_eq_trace]
  ring

/-- The nonconvex negative log-likelihood cost
$\frac{T}{2} \log\det \Sigma_\xi + \frac{1}{2} \mathrm{tr}(\Xi_{0,T}^\intercal \Sigma_\xi^{-1}
\Xi_{0,T})$. -/
def mleNonconvexObj (T : ℕ) (Ξ₀ : Matrix n (Fin T) ℝ) (S_ξ : Matrix n n ℝ) : ℝ :=
  (T : ℝ) / 2 * Real.log S_ξ.det + (1 / 2 : ℝ) * (Ξ₀ᵀ * S_ξ⁻¹ * Ξ₀).trace

/-- Definitional expansion of `mleNonconvexObj`. -/
theorem mleNonconvexObj_def (T : ℕ) (Ξ₀ : Matrix n (Fin T) ℝ) (S_ξ : Matrix n n ℝ) :
    mleNonconvexObj T Ξ₀ S_ξ =
      (T : ℝ) / 2 * Real.log S_ξ.det + (1 / 2 : ℝ) * (Ξ₀ᵀ * S_ξ⁻¹ * Ξ₀).trace := by rfl

/-- Exact affine relation between `mleLogLikelihood` and `mleNonconvexObj` for $\Sigma_\xi \succ 0$.
-/
theorem mleLogLikelihood_eq_const_sub_mleNonconvexObj (Ξ₀ : Matrix n (Fin T) ℝ)
    {S_ξ : Matrix n n ℝ} (hS : S_ξ.PosDef) :
    mleLogLikelihood Ξ₀ S_ξ =
      -((Fintype.card n : ℝ) * (T : ℝ) / 2) * Real.log (2 * Real.pi) -
        mleNonconvexObj T Ξ₀ S_ξ := mleLogLikelihood_eq_of_posDef Ξ₀ hS

/-- The difference-of-convex (DC) objective
$\frac{1}{2} \mathrm{tr}(U) - (-\frac{T}{2} \log\det \Sigma_\xi)$. -/
def mleDCObj (T : ℕ) (S_ξ : Matrix n n ℝ) (U : Matrix (Fin T) (Fin T) ℝ) : ℝ :=
  (1 / 2 : ℝ) * U.trace - (-((T : ℝ) / 2) * Real.log S_ξ.det)

/-- Definitional expansion of `mleDCObj`. -/
theorem mleDCObj_def (T : ℕ) (S_ξ : Matrix n n ℝ) (U : Matrix (Fin T) (Fin T) ℝ) :
    mleDCObj T S_ξ U = (1 / 2 : ℝ) * U.trace - (-((T : ℝ) / 2) * Real.log S_ξ.det) := by rfl

/-- At $U = \Xi_{0,T}^\intercal \Sigma_\xi^{-1} \Xi_{0,T}$, `mleDCObj` agrees with
`mleNonconvexObj`. -/
@[simp, grind =]
theorem mleDCObj_eq_mleNonconvexObj_self (T : ℕ) (Ξ₀ : Matrix n (Fin T) ℝ)
    (S_ξ : Matrix n n ℝ) :
    mleDCObj T S_ξ (Ξ₀ᵀ * S_ξ⁻¹ * Ξ₀) = mleNonconvexObj T Ξ₀ S_ξ := by
  rw [mleDCObj_def, mleNonconvexObj_def]; ring

/-- **Schur-complement LMI characterization**: for $\Sigma_\xi \succ 0$,
`(mleLMI S_ξ Ξ₀ U).PosSemidef ↔ Ξ₀ᵀ * S_ξ⁻¹ * Ξ₀ ≤ U`. -/
theorem posSemidef_mleLMI_iff {S_ξ : Matrix n n ℝ} (hS : S_ξ.PosDef)
    (Ξ₀ : Matrix n (Fin T) ℝ) (U : Matrix (Fin T) (Fin T) ℝ) :
    (mleLMI S_ξ Ξ₀ U).PosSemidef ↔ Ξ₀ᵀ * S_ξ⁻¹ * Ξ₀ ≤ U := by
  simpa only [mleLMI_def, Matrix.quadOverLin_def, conjTranspose_eq_transpose_of_trivial] using
    hS.posSemidef_fromBlocks_iff_quadOverLin_le Ξ₀ U

/-- Setting $U = \Xi_{0,T}^\intercal \Sigma_\xi^{-1} \Xi_{0,T}$ satisfies
`(mleLMI S_ξ Ξ₀ U).PosSemidef`. -/
theorem posSemidef_mleLMI_self {S_ξ : Matrix n n ℝ} (hS : S_ξ.PosDef)
    (Ξ₀ : Matrix n (Fin T) ℝ) : (mleLMI S_ξ Ξ₀ (Ξ₀ᵀ * S_ξ⁻¹ * Ξ₀)).PosSemidef :=
  (posSemidef_mleLMI_iff hS Ξ₀ _).mpr le_rfl

/-- The second DC component $\Sigma_\xi \mapsto -\frac{T}{2} \log\det \Sigma_\xi$ is convex on the
positive-definite cone. -/
theorem convexOn_neg_half_mul_log_det (T : ℕ) :
    ConvexOn ℝ {S_ξ : Matrix n n ℝ | S_ξ.PosDef}
      (fun S_ξ ↦ -((T : ℝ) / 2) * Real.log S_ξ.det) := by
  have h : (fun S_ξ : Matrix n n ℝ ↦ -((T : ℝ) / 2) * Real.log S_ξ.det) =
      fun S_ξ ↦ ((T : ℝ) / 2) • (-Real.log S_ξ.det) := by funext S_ξ; simp [smul_eq_mul]
  rw [h]; exact Matrix.convexOn_neg_log_det_posDef.smul (by positivity)

/-- **Lossless DC relaxation lower bound** under `(mleLMI S_ξ Ξ₀ U).PosSemidef`. -/
theorem mleNonconvexObj_le_mleDCObj_of_posSemidef_mleLMI {S_ξ : Matrix n n ℝ} (hS : S_ξ.PosDef)
    (Ξ₀ : Matrix n (Fin T) ℝ) {U : Matrix (Fin T) (Fin T) ℝ}
    (hLMI : (mleLMI S_ξ Ξ₀ U).PosSemidef) :
    mleNonconvexObj T Ξ₀ S_ξ ≤ mleDCObj T S_ξ U := by
  have hle : Ξ₀ᵀ * S_ξ⁻¹ * Ξ₀ ≤ U := (posSemidef_mleLMI_iff hS Ξ₀ U).mp hLMI
  have htr : 0 ≤ (U - Ξ₀ᵀ * S_ξ⁻¹ * Ξ₀).trace := (Matrix.le_iff.mp hle).trace_nonneg
  rw [Matrix.trace_sub] at htr; rw [mleNonconvexObj_def, mleDCObj_def]; linarith

/-- **Lossless DC relaxation tightness characterization** under `(mleLMI S_ξ Ξ₀ U).PosSemidef`. -/
theorem mleDCObj_eq_mleNonconvexObj_iff_of_posSemidef_mleLMI {S_ξ : Matrix n n ℝ}
    (hS : S_ξ.PosDef) (Ξ₀ : Matrix n (Fin T) ℝ) {U : Matrix (Fin T) (Fin T) ℝ}
    (hLMI : (mleLMI S_ξ Ξ₀ U).PosSemidef) :
    mleDCObj T S_ξ U = mleNonconvexObj T Ξ₀ S_ξ ↔ U = Ξ₀ᵀ * S_ξ⁻¹ * Ξ₀ := by
  have hPSD : (U - Ξ₀ᵀ * S_ξ⁻¹ * Ξ₀).PosSemidef :=
    Matrix.le_iff.mp ((posSemidef_mleLMI_iff hS Ξ₀ U).mp hLMI)
  refine ⟨fun heq ↦ ?_, fun hU ↦ by rw [hU, mleDCObj_eq_mleNonconvexObj_self]⟩
  have htr0 : (U - Ξ₀ᵀ * S_ξ⁻¹ * Ξ₀).trace = 0 := by
    rw [Matrix.trace_sub]; rw [mleDCObj_def, mleNonconvexObj_def] at heq; linarith
  exact sub_eq_zero.mp ((posSemidef_trace_eq_zero_iff hPSD).mp htr0)

/-- **Appendix B complementary slackness**: $\mathrm{tr}(\tfrac{1}{2} I_T (\Xi_{0,T}^\intercal
\Sigma_\xi^{-1} \Xi_{0,T} - U)) = 0 \leftrightarrow U = \Xi_{0,T}^\intercal \Sigma_\xi^{-1}
\Xi_{0,T}$. -/
theorem trace_half_one_mul_sub_eq_zero_iff {S_ξ : Matrix n n ℝ} (hS : S_ξ.PosDef)
    (Ξ₀ : Matrix n (Fin T) ℝ) {U : Matrix (Fin T) (Fin T) ℝ}
    (hLMI : (mleLMI S_ξ Ξ₀ U).PosSemidef) :
    (((1 / 2 : ℝ) • (1 : Matrix (Fin T) (Fin T) ℝ)) * (Ξ₀ᵀ * S_ξ⁻¹ * Ξ₀ - U)).trace = 0 ↔
      U = Ξ₀ᵀ * S_ξ⁻¹ * Ξ₀ := by
  have hPSD : (U - Ξ₀ᵀ * S_ξ⁻¹ * Ξ₀).PosSemidef :=
    Matrix.le_iff.mp ((posSemidef_mleLMI_iff hS Ξ₀ U).mp hLMI)
  rw [Matrix.smul_mul, Matrix.one_mul, Matrix.trace_smul, smul_eq_mul, mul_eq_zero,
    or_iff_right (by norm_num : (1 / 2 : ℝ) ≠ 0), ← neg_sub U (Ξ₀ᵀ * S_ξ⁻¹ * Ξ₀),
    Matrix.trace_neg, neg_eq_zero, posSemidef_trace_eq_zero_iff hPSD, sub_eq_zero]

/-- Global optimality for the MLE problem: `(\Xi_{0,T}, \Sigma_\xi)` is feasible and maximizes
`mleLogLikelihood` over all `IsMLEFeasible` pairs. -/
def IsMLEOptimal (U₀ : Matrix m (Fin T) ℝ) (X₀ X₁ Ξ₀ : Matrix n (Fin T) ℝ)
    (S_ξ : Matrix n n ℝ) : Prop :=
  IsMLEFeasible U₀ X₀ X₁ Ξ₀ S_ξ ∧
    ∀ (Ξ₀' : Matrix n (Fin T) ℝ) (S_ξ' : Matrix n n ℝ),
      IsMLEFeasible U₀ X₀ X₁ Ξ₀' S_ξ' →
        mleLogLikelihood Ξ₀' S_ξ' ≤ mleLogLikelihood Ξ₀ S_ξ

/-- Definitional expansion of `IsMLEOptimal`. -/
theorem isMLEOptimal_def (U₀ : Matrix m (Fin T) ℝ) (X₀ X₁ Ξ₀ : Matrix n (Fin T) ℝ)
    (S_ξ : Matrix n n ℝ) :
    IsMLEOptimal U₀ X₀ X₁ Ξ₀ S_ξ ↔
      IsMLEFeasible U₀ X₀ X₁ Ξ₀ S_ξ ∧
        ∀ (Ξ₀' : Matrix n (Fin T) ℝ) (S_ξ' : Matrix n n ℝ),
          IsMLEFeasible U₀ X₀ X₁ Ξ₀' S_ξ' →
            mleLogLikelihood Ξ₀' S_ξ' ≤ mleLogLikelihood Ξ₀ S_ξ := Iff.rfl

/-- Global optimality for the Theorem 3 DC program: `(\Xi_{0,T}, \Sigma_\xi, U)` is DC-feasible
and minimizes `mleDCObj T` over all `IsMLEDCFeasible` triples. -/
def IsMLEDCProgramOptimal (U₀ : Matrix m (Fin T) ℝ) (X₀ X₁ Ξ₀ : Matrix n (Fin T) ℝ)
    (S_ξ : Matrix n n ℝ) (U : Matrix (Fin T) (Fin T) ℝ) : Prop :=
  IsMLEDCFeasible U₀ X₀ X₁ Ξ₀ S_ξ U ∧
    ∀ (Ξ₀' : Matrix n (Fin T) ℝ) (S_ξ' : Matrix n n ℝ) (U' : Matrix (Fin T) (Fin T) ℝ),
      IsMLEDCFeasible U₀ X₀ X₁ Ξ₀' S_ξ' U' → mleDCObj T S_ξ U ≤ mleDCObj T S_ξ' U'

/-- Definitional expansion of `IsMLEDCProgramOptimal`. -/
theorem isMLEDCProgramOptimal_def (U₀ : Matrix m (Fin T) ℝ) (X₀ X₁ Ξ₀ : Matrix n (Fin T) ℝ)
    (S_ξ : Matrix n n ℝ) (U : Matrix (Fin T) (Fin T) ℝ) :
    IsMLEDCProgramOptimal U₀ X₀ X₁ Ξ₀ S_ξ U ↔
      IsMLEDCFeasible U₀ X₀ X₁ Ξ₀ S_ξ U ∧
        ∀ (Ξ₀' : Matrix n (Fin T) ℝ) (S_ξ' : Matrix n n ℝ) (U' : Matrix (Fin T) (Fin T) ℝ),
          IsMLEDCFeasible U₀ X₀ X₁ Ξ₀' S_ξ' U' → mleDCObj T S_ξ U ≤ mleDCObj T S_ξ' U' :=
  Iff.rfl

/-- **Theorem 3 (lossless global optimality equivalence)**: $(\Xi_{0,T}, \Sigma_\xi)$ is a global
maximizer of the MLE problem if and only if
$(\Xi_{0,T}, \Sigma_\xi, \Xi_{0,T}^\intercal \Sigma_\xi^{-1} \Xi_{0,T})$ is a global minimizer of
the DC program. -/
theorem isMLEOptimal_iff_isMLEDCProgramOptimal (U₀ : Matrix m (Fin T) ℝ)
    (X₀ X₁ Ξ₀ : Matrix n (Fin T) ℝ) (S_ξ : Matrix n n ℝ) :
    IsMLEOptimal U₀ X₀ X₁ Ξ₀ S_ξ ↔
      IsMLEDCProgramOptimal U₀ X₀ X₁ Ξ₀ S_ξ (Ξ₀ᵀ * S_ξ⁻¹ * Ξ₀) := by
  refine ⟨fun ⟨hFeas, hMax⟩ ↦ ?_, fun ⟨hDCFeas, hMin⟩ ↦ ?_⟩
  · refine ⟨⟨hFeas.1, hFeas.2, posSemidef_mleLMI_self hFeas.2 Ξ₀⟩, fun Ξ₀' S_ξ' U' hFeas' ↦ ?_⟩
    have hll : mleLogLikelihood Ξ₀' S_ξ' ≤ mleLogLikelihood Ξ₀ S_ξ :=
      hMax Ξ₀' S_ξ' ⟨hFeas'.1, hFeas'.2.1⟩
    rw [mleLogLikelihood_eq_const_sub_mleNonconvexObj Ξ₀' hFeas'.2.1,
      mleLogLikelihood_eq_const_sub_mleNonconvexObj Ξ₀ hFeas.2] at hll
    have hnc : mleNonconvexObj T Ξ₀ S_ξ ≤ mleNonconvexObj T Ξ₀' S_ξ' := by linarith
    calc
      mleDCObj T S_ξ (Ξ₀ᵀ * S_ξ⁻¹ * Ξ₀) = mleNonconvexObj T Ξ₀ S_ξ :=
        mleDCObj_eq_mleNonconvexObj_self T Ξ₀ S_ξ
      _ ≤ mleNonconvexObj T Ξ₀' S_ξ' := hnc
      _ ≤ mleDCObj T S_ξ' U' :=
        mleNonconvexObj_le_mleDCObj_of_posSemidef_mleLMI hFeas'.2.1 Ξ₀' hFeas'.2.2
  · refine ⟨⟨hDCFeas.1, hDCFeas.2.1⟩, fun Ξ₀' S_ξ' hFeas' ↦ ?_⟩
    have hdc := hMin Ξ₀' S_ξ' (Ξ₀'ᵀ * S_ξ'⁻¹ * Ξ₀')
      ⟨hFeas'.1, hFeas'.2, posSemidef_mleLMI_self hFeas'.2 Ξ₀'⟩
    rw [mleDCObj_eq_mleNonconvexObj_self, mleDCObj_eq_mleNonconvexObj_self] at hdc
    rw [mleLogLikelihood_eq_const_sub_mleNonconvexObj Ξ₀' hFeas'.2,
      mleLogLikelihood_eq_const_sub_mleNonconvexObj Ξ₀ hDCFeas.2.1]
    linarith

/-- **Theorem 3 (tightness at every DC global optimum)**: every global minimizer
$(\Xi_{0,T}, \Sigma_\xi, U)$ of the DC program satisfies
$U = \Xi_{0,T}^\intercal \Sigma_\xi^{-1} \Xi_{0,T}$ and yields a global maximizer
$(\Xi_{0,T}, \Sigma_\xi)$ of the original MLE problem. -/
theorem IsMLEDCProgramOptimal.eq_quadOverLin_and_isMLEOptimal {U₀ : Matrix m (Fin T) ℝ}
    {X₀ X₁ Ξ₀ : Matrix n (Fin T) ℝ} {S_ξ : Matrix n n ℝ} {U : Matrix (Fin T) (Fin T) ℝ}
    (hOpt : IsMLEDCProgramOptimal U₀ X₀ X₁ Ξ₀ S_ξ U) :
    U = Ξ₀ᵀ * S_ξ⁻¹ * Ξ₀ ∧ IsMLEOptimal U₀ X₀ X₁ Ξ₀ S_ξ := by
  have hle : mleDCObj T S_ξ U ≤ mleNonconvexObj T Ξ₀ S_ξ := by
    have h1 := hOpt.2 Ξ₀ S_ξ (Ξ₀ᵀ * S_ξ⁻¹ * Ξ₀)
      ⟨hOpt.1.1, hOpt.1.2.1, posSemidef_mleLMI_self hOpt.1.2.1 Ξ₀⟩
    rwa [mleDCObj_eq_mleNonconvexObj_self] at h1
  have hge : mleNonconvexObj T Ξ₀ S_ξ ≤ mleDCObj T S_ξ U :=
    mleNonconvexObj_le_mleDCObj_of_posSemidef_mleLMI hOpt.1.2.1 Ξ₀ hOpt.1.2.2
  have hU : U = Ξ₀ᵀ * S_ξ⁻¹ * Ξ₀ :=
    (mleDCObj_eq_mleNonconvexObj_iff_of_posSemidef_mleLMI hOpt.1.2.1 Ξ₀ hOpt.1.2.2).mp
      (le_antisymm hle hge)
  refine ⟨hU, (isMLEOptimal_iff_isMLEDCProgramOptimal U₀ X₀ X₁ Ξ₀ S_ξ).mpr ?_⟩
  rwa [← hU]

end DecidableN

/-! ### Corollary 1 & Appendix C: Analytical MLE Noise Realization -/

/-- The closed-form MLE noise realization estimate $\Xi_{0,T}^\star := X_{1,T}(I_T - S^\dagger
S)$. -/
def mleNoiseEst (U₀ : Matrix m (Fin T) ℝ) (X₀ X₁ : Matrix n (Fin T) ℝ) : Matrix n (Fin T) ℝ :=
  X₁ * consistencyProj U₀ X₀

/-- Definitional expansion of `mleNoiseEst`. -/
theorem mleNoiseEst_def (U₀ : Matrix m (Fin T) ℝ) (X₀ X₁ : Matrix n (Fin T) ℝ) :
    mleNoiseEst U₀ X₀ X₁ = X₁ * consistencyProj U₀ X₀ := by rfl

/-- Right-multiplying `mleNoiseEst U₀ X₀ X₁` by `consistencyProj U₀ X₀` leaves it invariant. -/
@[simp, grind =]
theorem mleNoiseEst_mul_consistencyProj (U₀ : Matrix m (Fin T) ℝ) (X₀ X₁ : Matrix n (Fin T) ℝ) :
    mleNoiseEst U₀ X₀ X₁ * consistencyProj U₀ X₀ = mleNoiseEst U₀ X₀ X₁ := by
  rw [mleNoiseEst_def, Matrix.mul_assoc, consistencyProj_mul_self]

/-- Right-multiplying `mleNoiseEst U₀ X₀ X₁` by `dataProj U₀ X₀` gives `0`. -/
@[simp, grind =]
theorem mleNoiseEst_mul_dataProj (U₀ : Matrix m (Fin T) ℝ) (X₀ X₁ : Matrix n (Fin T) ℝ) :
    mleNoiseEst U₀ X₀ X₁ * dataProj U₀ X₀ = 0 := by
  rw [mleNoiseEst_def, Matrix.mul_assoc, consistencyProj_mul_dataProj, Matrix.mul_zero]

/-- `mleNoiseEst U₀ X₀ X₁` satisfies `IsDataConsistent U₀ X₀ X₁ (mleNoiseEst U₀ X₀ X₁)`. -/
theorem isDataConsistent_mleNoiseEst (U₀ : Matrix m (Fin T) ℝ) (X₀ X₁ : Matrix n (Fin T) ℝ) :
    IsDataConsistent U₀ X₀ X₁ (mleNoiseEst U₀ X₀ X₁) := by
  rw [isDataConsistent_iff, Matrix.sub_mul, mleNoiseEst_mul_consistencyProj, ← mleNoiseEst_def,
    sub_self]

/-- For consistent $\Xi_{0,T}$, $\Xi_{0,T}\Gamma = \Xi_{0,T}^\star$. -/
theorem IsDataConsistent.mul_consistencyProj_eq_mleNoiseEst
    {U₀ : Matrix m (Fin T) ℝ} {X₀ X₁ Ξ₀ : Matrix n (Fin T) ℝ}
    (hΞ : IsDataConsistent U₀ X₀ X₁ Ξ₀) : Ξ₀ * consistencyProj U₀ X₀ = mleNoiseEst U₀ X₀ X₁ :=
  hΞ.mul_consistencyProj_eq.symm

/-- For consistent $\Xi_{0,T}$, $\Xi_{0,T} - \Xi_{0,T}^\star = \Xi_{0,T} S^\dagger S$. -/
theorem IsDataConsistent.sub_mleNoiseEst_eq_mul_dataProj
    {U₀ : Matrix m (Fin T) ℝ} {X₀ X₁ Ξ₀ : Matrix n (Fin T) ℝ}
    (hΞ : IsDataConsistent U₀ X₀ X₁ Ξ₀) : Ξ₀ - mleNoiseEst U₀ X₀ X₁ = Ξ₀ * dataProj U₀ X₀ := by
  have h1 : Ξ₀ * (consistencyProj U₀ X₀ + dataProj U₀ X₀) = Ξ₀ := by
    rw [consistencyProj_add_dataProj, Matrix.mul_one]
  rw [Matrix.mul_add, hΞ.mul_consistencyProj_eq_mleNoiseEst] at h1
  exact sub_eq_iff_eq_add'.mpr h1.symm

/-- Orthogonal Pythagoras trace decomposition for any consistent noise realization $\Xi_{0,T}$. -/
theorem IsDataConsistent.trace_quadOverLin_eq_add
    {U₀ : Matrix m (Fin T) ℝ} {X₀ X₁ Ξ₀ : Matrix n (Fin T) ℝ}
    (hΞ : IsDataConsistent U₀ X₀ X₁ Ξ₀) (M : Matrix n n ℝ) :
    (Ξ₀ᵀ * M * Ξ₀).trace =
      ((mleNoiseEst U₀ X₀ X₁)ᵀ * M * mleNoiseEst U₀ X₀ X₁).trace +
        ((Ξ₀ - mleNoiseEst U₀ X₀ X₁)ᵀ * M * (Ξ₀ - mleNoiseEst U₀ X₀ X₁)).trace := by
  set E := mleNoiseEst U₀ X₀ X₁; set D := Ξ₀ - E
  have hΞ_decomp : Ξ₀ = E + D := (add_sub_cancel E Ξ₀).symm
  have hED : E * Dᵀ = 0 := by
    rw [show D = Ξ₀ * dataProj U₀ X₀ from hΞ.sub_mleNoiseEst_eq_mul_dataProj,
      Matrix.transpose_mul, transpose_dataProj, ← Matrix.mul_assoc, mleNoiseEst_mul_dataProj,
      Matrix.zero_mul]
  have hDE : D * Eᵀ = 0 := by
    rw [← transpose_zero, ← hED, Matrix.transpose_mul, Matrix.transpose_transpose]
  have hcross1 : (Eᵀ * M * D).trace = 0 := by
    rw [Matrix.trace_mul_cycle, hDE, Matrix.zero_mul, Matrix.trace_zero]
  have hcross2 : (Dᵀ * M * E).trace = 0 := by
    rw [Matrix.trace_mul_cycle, hED, Matrix.zero_mul, Matrix.trace_zero]
  calc
    (Ξ₀ᵀ * M * Ξ₀).trace = ((E + D)ᵀ * M * (E + D)).trace := by rw [← hΞ_decomp]
    _ = ((Eᵀ * M * E + Dᵀ * M * E) + (Eᵀ * M * D + Dᵀ * M * D)).trace := by
          simp only [Matrix.transpose_add, Matrix.add_mul, Matrix.mul_add]
    _ = (Eᵀ * M * E).trace + (Dᵀ * M * E).trace +
          ((Eᵀ * M * D).trace + (Dᵀ * M * D).trace) := by simp only [Matrix.trace_add]
    _ = (Eᵀ * M * E).trace + (Dᵀ * M * D).trace := by rw [hcross1, hcross2, add_zero, zero_add]

section DecidableNCor1

variable [DecidableEq n]

/-- Nonnegativity of $\mathrm{tr}(\Delta^\intercal \Sigma_\xi^{-1} \Delta)$ for
$\Sigma_\xi \succ 0$. -/
theorem trace_transpose_mul_inv_mul_nonneg {S_ξ : Matrix n n ℝ} (hS : S_ξ.PosDef)
    (Δ : Matrix n (Fin T) ℝ) : 0 ≤ (Δᵀ * S_ξ⁻¹ * Δ).trace := by
  rw [← sum_col_dotProduct_inv_mulVec_eq_trace]
  exact Finset.sum_nonneg fun k _ ↦ hS.inv.posSemidef.dotProduct_mulVec_nonneg (fun i ↦ Δ i k)

private lemma trace_transpose_mul_inv_mul_eq_zero_iff {S_ξ : Matrix n n ℝ} (hS : S_ξ.PosDef)
    (Δ : Matrix n (Fin T) ℝ) : (Δᵀ * S_ξ⁻¹ * Δ).trace = 0 ↔ Δ = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by simp [h]⟩
  rw [← sum_col_dotProduct_inv_mulVec_eq_trace] at h
  have h0 := (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ by
    simpa only [star_trivial] using hS.inv.posSemidef.dotProduct_mulVec_nonneg (fun i ↦ Δ i k)).mp h
  ext i k; have hk := h0 k (Finset.mem_univ k)
  have hcol : (fun j ↦ Δ j k) = 0 := by
    by_contra hne
    have hpos : 0 < (fun i ↦ Δ i k) ⬝ᵥ S_ξ⁻¹ *ᵥ fun i ↦ Δ i k := by
      simpa only [star_trivial] using hS.inv.dotProduct_mulVec_pos hne
    exact hpos.ne' hk
  exact congrFun hcol i

/-- **Corollary 1 (nonconvex cost minimization)**: $\Xi_{0,T}^\star$ minimizes
`mleNonconvexObj T Ξ₀ S_ξ` over consistent $\Xi_{0,T}$. -/
theorem mleNonconvexObj_mleNoiseEst_le {U₀ : Matrix m (Fin T) ℝ}
    {X₀ X₁ Ξ₀ : Matrix n (Fin T) ℝ} {S_ξ : Matrix n n ℝ}
    (hS : S_ξ.PosDef) (hΞ : IsDataConsistent U₀ X₀ X₁ Ξ₀) :
    mleNonconvexObj T (mleNoiseEst U₀ X₀ X₁) S_ξ ≤ mleNonconvexObj T Ξ₀ S_ξ := by
  rw [mleNonconvexObj_def, mleNonconvexObj_def, hΞ.trace_quadOverLin_eq_add S_ξ⁻¹]
  linarith [trace_transpose_mul_inv_mul_nonneg hS (Ξ₀ - mleNoiseEst U₀ X₀ X₁)]

/-- **Corollary 1 (unique minimizer of nonconvex cost)** over consistent $\Xi_{0,T}$. -/
theorem mleNonconvexObj_eq_mleNoiseEst_iff {U₀ : Matrix m (Fin T) ℝ}
    {X₀ X₁ Ξ₀ : Matrix n (Fin T) ℝ} {S_ξ : Matrix n n ℝ}
    (hS : S_ξ.PosDef) (hΞ : IsDataConsistent U₀ X₀ X₁ Ξ₀) :
    mleNonconvexObj T Ξ₀ S_ξ = mleNonconvexObj T (mleNoiseEst U₀ X₀ X₁) S_ξ ↔
      Ξ₀ = mleNoiseEst U₀ X₀ X₁ := by
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h]⟩
  rw [mleNonconvexObj_def, mleNonconvexObj_def, hΞ.trace_quadOverLin_eq_add S_ξ⁻¹] at h
  have htr : ((Ξ₀ - mleNoiseEst U₀ X₀ X₁)ᵀ * S_ξ⁻¹ * (Ξ₀ - mleNoiseEst U₀ X₀ X₁)).trace = 0 := by
    linarith
  exact sub_eq_zero.mp ((trace_transpose_mul_inv_mul_eq_zero_iff hS _).mp htr)

/-- **Corollary 1 (global maximizer of log-likelihood)** over consistent $\Xi_{0,T}$. -/
theorem mleLogLikelihood_le_mleNoiseEst {U₀ : Matrix m (Fin T) ℝ}
    {X₀ X₁ Ξ₀ : Matrix n (Fin T) ℝ} {S_ξ : Matrix n n ℝ}
    (hS : S_ξ.PosDef) (hΞ : IsDataConsistent U₀ X₀ X₁ Ξ₀) :
    mleLogLikelihood Ξ₀ S_ξ ≤ mleLogLikelihood (mleNoiseEst U₀ X₀ X₁) S_ξ := by
  rw [mleLogLikelihood_eq_const_sub_mleNonconvexObj Ξ₀ hS,
    mleLogLikelihood_eq_const_sub_mleNonconvexObj (mleNoiseEst U₀ X₀ X₁) hS]
  linarith [mleNonconvexObj_mleNoiseEst_le hS hΞ]

/-- **Corollary 1 (unique global maximizer of log-likelihood)** over consistent $\Xi_{0,T}$. -/
theorem mleLogLikelihood_eq_mleNoiseEst_iff {U₀ : Matrix m (Fin T) ℝ}
    {X₀ X₁ Ξ₀ : Matrix n (Fin T) ℝ} {S_ξ : Matrix n n ℝ}
    (hS : S_ξ.PosDef) (hΞ : IsDataConsistent U₀ X₀ X₁ Ξ₀) :
    mleLogLikelihood Ξ₀ S_ξ = mleLogLikelihood (mleNoiseEst U₀ X₀ X₁) S_ξ ↔
      Ξ₀ = mleNoiseEst U₀ X₀ X₁ := by
  rw [mleLogLikelihood_eq_const_sub_mleNonconvexObj Ξ₀ hS,
    mleLogLikelihood_eq_const_sub_mleNonconvexObj (mleNoiseEst U₀ X₀ X₁) hS,
    sub_right_inj, mleNonconvexObj_eq_mleNoiseEst_iff hS hΞ]

/-- **Appendix C KKT stationarity uniqueness**: first-order stationarity
$\Sigma_\xi^{-1} \Xi_{0,T} - \Lambda \Gamma = 0$ and consistency imply
$\Xi_{0,T} = \Xi_{0,T}^\star$. -/
theorem eq_mleNoiseEst_of_kkt_stationarity {U₀ : Matrix m (Fin T) ℝ}
    {X₀ X₁ Ξ₀ Λ : Matrix n (Fin T) ℝ} {S_ξ : Matrix n n ℝ}
    (hS : S_ξ.PosDef) (hstat : S_ξ⁻¹ * Ξ₀ - Λ * consistencyProj U₀ X₀ = 0)
    (hΞ : IsDataConsistent U₀ X₀ X₁ Ξ₀) : Ξ₀ = mleNoiseEst U₀ X₀ X₁ := by
  have hdet : IsUnit S_ξ.det := (Matrix.isUnit_iff_isUnit_det S_ξ).mp hS.isUnit
  have h1 : S_ξ⁻¹ * Ξ₀ = Λ * consistencyProj U₀ X₀ := sub_eq_zero.mp hstat
  have h2 : Ξ₀ = S_ξ * Λ * consistencyProj U₀ X₀ := by
    calc
      Ξ₀ = (S_ξ * S_ξ⁻¹) * Ξ₀ := by rw [Matrix.mul_nonsing_inv S_ξ hdet, Matrix.one_mul]
      _ = S_ξ * (S_ξ⁻¹ * Ξ₀) := by rw [Matrix.mul_assoc]
      _ = S_ξ * Λ * consistencyProj U₀ X₀ := by rw [h1, Matrix.mul_assoc]
  calc
    Ξ₀ = (S_ξ * Λ * consistencyProj U₀ X₀) * consistencyProj U₀ X₀ := by
          nth_rw 1 [h2]; rw [Matrix.mul_assoc (S_ξ * Λ), consistencyProj_mul_self]
    _ = Ξ₀ * consistencyProj U₀ X₀ := by rw [← h2]
    _ = mleNoiseEst U₀ X₀ X₁ := hΞ.mul_consistencyProj_eq_mleNoiseEst

end DecidableNCor1

end MLE

end Papers.arxiv_2312_05833
