module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Saba Kublashvili, "Virtual Parameter
   Sharpening: Dynamic Low-Rank Perturbations for Inference-Time Reasoning Enhancement",
   arXiv:2602.19169 (v1), https://arxiv.org/abs/2602.19169v1. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Data.Fin.Tuple.Sort
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# Virtual Parameter Sharpening: Forward Pass, Builders, and Spectral Clipping

This module formalizes Section 3.1–3.4, Section 3.8, and Appendix A.1 of
*Virtual Parameter Sharpening: Dynamic Low-Rank Perturbations for Inference-Time Reasoning
Enhancement* (`arXiv:2602.19169v1`), including:

1. **Euclidean, Frobenius, and Spectral Norms**: Canonical wrappers around `EuclideanSpace`,
   `Matrix.frobeniusNormedAddCommGroup`, and `Matrix.instL2OpNormedAddCommGroup` allowing
   simultaneous spectral and Frobenius norm bounds without typeclass diamonds.
2. **VPS Forward Pass (Section 3.2, Equations 1–3, Remark 3.1)**: Base linear layer forward pass,
   dynamic low-rank factors $A = W^\top V$ and $B = W U$, effective weight-dependent perturbation
   structures, and row/column space invariance.
3. **Builder Algorithms (Section 3.3, Algorithms 1–2, Equations 4–5)**:
   - **SK Builder (Algorithm 1)**: Input and output mean absolute activation scores, canonical
     top-$k$ index selection, and sparse one-hot selector matrices $U$ and $V$.
   - **SC Builder (Algorithm 2)**: Selected activation submatrices $X_A$ and $Y$, Gram matrix
     $G = X_A^\top X_A$, cross-covariance $C = X_A^\top Y$, positive definiteness and
     invertibility of $G + \alpha I$, unique global optimality of the ridge regression solution
     $T^* = (G + \alpha I)^{-1} C$ for the Frobenius ridge objective
     $\|X_A T - Y\|_F^2 + \alpha \|T\|_F^2$ (Equation 4), and column-normalized output selector
     refinement $\tilde{V}$.
   - **Hybrid Builder (Equation 5)**: Adaptive dispatch between SC and SK based on gradient
     availability.
4. **Spectral Norm Control (Section 3.4, Definition 3.2, Equations 6–8)**: Per-component spectral
   clipping $\mathrm{Clip}_\tau(A, B) = (\tilde{A}, \tilde{B})$ and the rank-1 component product
   bound $\|\tilde{A}_{:,c}\|_2 \cdot \|\tilde{B}_{:,c}\|_2 \leq \tau$.
5. **Q/K Coupling and Clamped Forward Pass (Section 3.8, Appendix A.1)**: Entrywise clamping
   (Algorithm 4) and paired attention Q/K coupling.

## Main declarations

* `Papers.arxiv_2602_19169.vecL2Norm`: Euclidean $L^2$ norm of a vector in $\mathbb{R}^n$.
* `Papers.arxiv_2602_19169.frobeniusNorm`: Frobenius norm $\|M\|_F$ of a real matrix.
* `Papers.arxiv_2602_19169.spectralNorm`: Spectral ($L^2$ operator) norm $\|M\|_2$ of a real
  matrix.
* `Papers.arxiv_2602_19169.vpsForwardBatch`, `Papers.arxiv_2602_19169.vpsForwardVec`:
  VPS-augmented forward pass (Equation 1).
* `Papers.arxiv_2602_19169.factorA`, `Papers.arxiv_2602_19169.factorB`: Weight-dependent
  low-rank factors $A = W^\top V$ and $B = W U$ (Equation 2).
* `Papers.arxiv_2602_19169.vpsForwardBatch_eq_effective`,
  `Papers.arxiv_2602_19169.vpsForwardVec_eq_effective`: Effective perturbation factorizations
  (Equation 3 and Remark 3.1).
* `Papers.arxiv_2602_19169.inputActivationScore`,
  `Papers.arxiv_2602_19169.outputActivationScore`, `Papers.arxiv_2602_19169.oneHotSelector`,
  `Papers.arxiv_2602_19169.topKIndices`, `Papers.arxiv_2602_19169.skBuilder`: SK builder
  (Algorithm 1).
* `Papers.arxiv_2602_19169.ridgeObjective`, `Papers.arxiv_2602_19169.ridgeSolution`,
  `Papers.arxiv_2602_19169.ridgeObjective_sub_min_eq_trace`,
  `Papers.arxiv_2602_19169.ridgeSolution_isUniqueMin`, `Papers.arxiv_2602_19169.scBuilder`:
  SC builder and ridge regression optimality (Algorithm 2 and Equation 4).
* `Papers.arxiv_2602_19169.hybridBuilder`: Hybrid builder (Equation 5).
* `Papers.arxiv_2602_19169.spectralClip`,
  `Papers.arxiv_2602_19169.colSigma_spectralClip_le`: Per-component spectral clipping
  (Definition 3.2, Equations 6–8).

## Source correspondence

* `sec:method`, `sec:forward`, `eq:forward`, `eq:factors`, `eq:effective`
  (`vps_arxiv_paper.tex:148-193`)
* `sec:builders`, `alg:sk`, `alg:sc`
  (`vps_arxiv_paper.tex:194-266`)
* `sec:spectral` (`vps_arxiv_paper.tex:267-289`)
* `sec:qk`, `app:algorithms`, `alg:vpslinear_full`
  (`vps_arxiv_paper.tex:409-425`, `854-878`)

## Formalization Notes

See `README.md#formalization-notes` for a discussion of the transpose convention in
Equation (3) when $d_{\mathrm{in}} \neq d_{\mathrm{out}}$.
-/

@[expose] public section

open Matrix WithLp
open scoped BigOperators Matrix

namespace Papers.arxiv_2602_19169

noncomputable section

/-! ### 1. Euclidean Vector Norm, Frobenius Norm, and Spectral Norm -/

section Norms

variable {m n l : Type*} [Fintype m] [Fintype n] [Fintype l]

/-- The Euclidean $L^2$ norm $\|v\|_2 = \sqrt{\sum_i v_i^2}$ of a real vector
$v : n \to \mathbb{R}$, defined via `EuclideanSpace ℝ n`. -/
def vecL2Norm (v : n → ℝ) : ℝ :=
  ‖(toLp 2 v : EuclideanSpace ℝ n)‖

lemma vecL2Norm_def (v : n → ℝ) :
    vecL2Norm v = ‖(toLp 2 v : EuclideanSpace ℝ n)‖ := rfl

/-- Explicit sum-of-squares formula for the Euclidean $L^2$ vector norm. -/
lemma vecL2Norm_eq_sqrt_sum_sq (v : n → ℝ) :
    vecL2Norm v = √(∑ i : n, (v i) ^ 2) := by
  rw [vecL2Norm, PiLp.norm_eq_of_L2]
  simp [Real.norm_eq_abs, sq_abs]

/-- The squared Euclidean $L^2$ norm of a vector equals its sum of squared coordinates. -/
@[simp]
lemma vecL2Norm_sq (v : n → ℝ) :
    (vecL2Norm v) ^ 2 = ∑ i : n, (v i) ^ 2 := by
  rw [vecL2Norm_eq_sqrt_sum_sq, Real.sq_sqrt (Finset.sum_nonneg fun i _ ↦ sq_nonneg (v i))]

/-- The squared Euclidean $L^2$ norm of a vector equals its self dot product $v \cdot v$. -/
lemma vecL2Norm_sq_eq_dotProduct (v : n → ℝ) :
    (vecL2Norm v) ^ 2 = v ⬝ᵥ v := by
  rw [vecL2Norm_sq, dotProduct]
  simp [sq]

@[simp]
lemma vecL2Norm_nonneg (v : n → ℝ) : 0 ≤ vecL2Norm v :=
  norm_nonneg (toLp 2 v : EuclideanSpace ℝ n)

@[simp]
lemma vecL2Norm_zero : vecL2Norm (0 : n → ℝ) = 0 := by
  simp [vecL2Norm]

@[simp]
lemma vecL2Norm_eq_zero_iff (v : n → ℝ) : vecL2Norm v = 0 ↔ v = 0 := by
  rw [vecL2Norm, norm_eq_zero]
  exact ⟨fun h ↦ congrArg ofLp h, fun h ↦ by simp [h]⟩

lemma vecL2Norm_smul (c : ℝ) (v : n → ℝ) :
    vecL2Norm (c • v) = |c| * vecL2Norm v := by
  rw [vecL2Norm, toLp_smul, norm_smul, Real.norm_eq_abs, ← vecL2Norm]

lemma vecL2Norm_add_le (u v : n → ℝ) :
    vecL2Norm (u + v) ≤ vecL2Norm u + vecL2Norm v := by
  simpa [vecL2Norm] using norm_add_le (toLp 2 u : EuclideanSpace ℝ n) (toLp 2 v)

lemma vecL2Norm_sub_eq (u v : n → ℝ) :
    vecL2Norm (u - v) = ‖(toLp 2 u : EuclideanSpace ℝ n) - toLp 2 v‖ := rfl

/-- Cauchy–Schwarz inequality for the standard dot product on $\mathbb{R}^n$:
$|u \cdot v| \leq \|u\|_2 \|v\|_2$. -/
theorem abs_dotProduct_le_vecL2Norm_mul (u v : n → ℝ) :
    |u ⬝ᵥ v| ≤ vecL2Norm u * vecL2Norm v := by
  have h := abs_real_inner_le_norm (toLp 2 u : EuclideanSpace ℝ n) (toLp 2 v)
  have hinner : @inner ℝ (EuclideanSpace ℝ n) _ (toLp 2 u) (toLp 2 v) = u ⬝ᵥ v := by
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, dotProduct]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  rwa [hinner] at h

/-- The Frobenius norm $\|M\|_F = \sqrt{\sum_{i,j} M_{ij}^2}$ of a real matrix
$M \in \mathbb{R}^{m \times n}$. -/
def frobeniusNorm (M : Matrix m n ℝ) : ℝ :=
  √(∑ i : m, ∑ j : n, (M i j) ^ 2)

lemma frobeniusNorm_def (M : Matrix m n ℝ) :
    frobeniusNorm M = √(∑ i : m, ∑ j : n, (M i j) ^ 2) := rfl

/-- Compatibility between `frobeniusNorm` and `Matrix.frobeniusNormedAddCommGroup`. -/
lemma frobeniusNorm_eq_mathlib_frobeniusNorm (M : Matrix m n ℝ) :
    frobeniusNorm M = @Norm.norm (Matrix m n ℝ) Matrix.frobeniusNormedAddCommGroup.toNorm M := by
  let _ := Matrix.frobeniusNormedAddCommGroup (m := m) (n := n) (α := ℝ)
  rw [frobeniusNorm, Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Real.norm_eq_abs, Real.rpow_two, sq_abs]

@[simp]
lemma frobeniusNorm_nonneg (M : Matrix m n ℝ) : 0 ≤ frobeniusNorm M :=
  Real.sqrt_nonneg _

/-- The squared Frobenius norm equals the sum of squared entries. -/
@[simp]
lemma frobeniusNorm_sq (M : Matrix m n ℝ) :
    (frobeniusNorm M) ^ 2 = ∑ i : m, ∑ j : n, (M i j) ^ 2 := by
  rw [frobeniusNorm, Real.sq_sqrt]
  exact Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ sq_nonneg (M i j)

/-- The squared Frobenius norm equals $\mathrm{tr}(M^\top M)$. -/
lemma frobeniusNorm_sq_eq_trace_transpose_mul (M : Matrix m n ℝ) :
    (frobeniusNorm M) ^ 2 = (Mᵀ * M).trace := by
  rw [frobeniusNorm_sq, Matrix.trace, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp [Matrix.mul_apply, sq]

/-- The squared Frobenius norm equals the sum of squared Euclidean norms of the columns. -/
lemma frobeniusNorm_sq_eq_sum_col_vecL2Norm_sq (M : Matrix m n ℝ) :
    (frobeniusNorm M) ^ 2 = ∑ j : n, (vecL2Norm (fun i ↦ M i j)) ^ 2 := by
  rw [frobeniusNorm_sq, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [vecL2Norm_sq]

@[simp]
lemma frobeniusNorm_zero : frobeniusNorm (0 : Matrix m n ℝ) = 0 := by
  simp [frobeniusNorm]

@[simp]
lemma frobeniusNorm_transpose (M : Matrix m n ℝ) :
    frobeniusNorm Mᵀ = frobeniusNorm M := by
  rw [frobeniusNorm, frobeniusNorm, Finset.sum_comm]
  rfl

lemma frobeniusNorm_smul (c : ℝ) (M : Matrix m n ℝ) :
    frobeniusNorm (c • M) = |c| * frobeniusNorm M := by
  let _ := Matrix.frobeniusNormedAddCommGroup (m := m) (n := n) (α := ℝ)
  let _ := Matrix.frobeniusNormedSpace (R := ℝ) (m := m) (n := n) (α := ℝ)
  rw [frobeniusNorm_eq_mathlib_frobeniusNorm, frobeniusNorm_eq_mathlib_frobeniusNorm,
    norm_smul, Real.norm_eq_abs]

lemma frobeniusNorm_add_le (A B : Matrix m n ℝ) :
    frobeniusNorm (A + B) ≤ frobeniusNorm A + frobeniusNorm B := by
  let _ := Matrix.frobeniusNormedAddCommGroup (m := m) (n := n) (α := ℝ)
  rw [frobeniusNorm_eq_mathlib_frobeniusNorm, frobeniusNorm_eq_mathlib_frobeniusNorm,
    frobeniusNorm_eq_mathlib_frobeniusNorm]
  exact norm_add_le A B

/-- The spectral ($L^2$ operator) norm $\|M\|_2 = \sup_{\|x\|_2 \leq 1} \|M x\|_2$ of a real matrix
$M \in \mathbb{R}^{m \times n}$, defined as the operator norm of the associated continuous linear
map `EuclideanSpace ℝ n →L[ℝ] EuclideanSpace ℝ m`. -/
def spectralNorm [DecidableEq n] (M : Matrix m n ℝ) : ℝ :=
  ‖(Matrix.toEuclideanLin (𝕜 := ℝ) (m := m) (n := n)).trans LinearMap.toContinuousLinearMap M‖

lemma spectralNorm_def [DecidableEq n] (M : Matrix m n ℝ) :
    spectralNorm M =
      ‖(Matrix.toEuclideanLin (𝕜 := ℝ) (m := m) (n := n)).trans
        LinearMap.toContinuousLinearMap M‖ := rfl

/-- Compatibility between `spectralNorm` and `Matrix.instL2OpNormedAddCommGroup`. -/
lemma spectralNorm_eq_l2OpNorm [DecidableEq n] (M : Matrix m n ℝ) :
    spectralNorm M = @Norm.norm (Matrix m n ℝ) Matrix.instL2OpNormedAddCommGroup.toNorm M := rfl

@[simp]
lemma spectralNorm_nonneg [DecidableEq n] (M : Matrix m n ℝ) : 0 ≤ spectralNorm M :=
  norm_nonneg _

@[simp]
lemma spectralNorm_zero [DecidableEq n] : spectralNorm (0 : Matrix m n ℝ) = 0 := by
  simp [spectralNorm]

lemma spectralNorm_smul [DecidableEq n] (c : ℝ) (M : Matrix m n ℝ) :
    spectralNorm (c • M) = |c| * spectralNorm M := by
  simp [spectralNorm, norm_smul, Real.norm_eq_abs]

lemma spectralNorm_add_le [DecidableEq n] (A B : Matrix m n ℝ) :
    spectralNorm (A + B) ≤ spectralNorm A + spectralNorm B := by
  simpa [spectralNorm] using
    norm_add_le
      ((Matrix.toEuclideanLin (𝕜 := ℝ) (m := m) (n := n)).trans LinearMap.toContinuousLinearMap A)
      ((Matrix.toEuclideanLin (𝕜 := ℝ) (m := m) (n := n)).trans LinearMap.toContinuousLinearMap B)

lemma spectralNorm_sum_le [DecidableEq n] {ι : Type*} (s : Finset ι) (f : ι → Matrix m n ℝ) :
    spectralNorm (∑ i ∈ s, f i) ≤ ∑ i ∈ s, spectralNorm (f i) := by
  simpa [spectralNorm] using
    norm_sum_le s fun i ↦
      (Matrix.toEuclideanLin (𝕜 := ℝ) (m := m) (n := n)).trans LinearMap.toContinuousLinearMap (f i)

/-- The spectral norm of a transpose equals the spectral norm of the matrix:
$\|M^\top\|_2 = \|M\|_2$. -/
@[simp]
lemma spectralNorm_transpose [DecidableEq m] [DecidableEq n] (M : Matrix m n ℝ) :
    spectralNorm Mᵀ = spectralNorm M := by
  simpa [spectralNorm_eq_l2OpNorm] using Matrix.l2_opNorm_conjTranspose (𝕜 := ℝ) M

/-- Fundamental operator norm bound for matrix-vector multiplication:
$\|M x\|_2 \leq \|M\|_2 \|x\|_2$. -/
theorem vecL2Norm_mulVec_le_spectralNorm [DecidableEq n] (M : Matrix m n ℝ) (x : n → ℝ) :
    vecL2Norm (M *ᵥ x) ≤ spectralNorm M * vecL2Norm x := by
  simpa [vecL2Norm, spectralNorm_eq_l2OpNorm] using
    Matrix.l2_opNorm_mulVec M (toLp 2 x : EuclideanSpace ℝ n)

/-- Fundamental operator norm bound for row-vector matrix multiplication:
$\|x^\top M\|_2 \leq \|x\|_2 \|M\|_2$. -/
theorem vecL2Norm_vecMul_le_spectralNorm [DecidableEq n]
    (x : m → ℝ) (M : Matrix m n ℝ) :
    vecL2Norm (x ᵥ* M) ≤ vecL2Norm x * spectralNorm M := by
  classical
  rw [← mulVec_transpose]
  calc
    vecL2Norm (Mᵀ *ᵥ x) ≤ spectralNorm Mᵀ * vecL2Norm x :=
      vecL2Norm_mulVec_le_spectralNorm Mᵀ x
    _ = vecL2Norm x * spectralNorm M := by
      rw [spectralNorm_transpose, mul_comm]

/-- Submultiplicativity of the spectral norm: $\|A B\|_2 \leq \|A\|_2 \|B\|_2$. -/
theorem spectralNorm_mul_le [DecidableEq n] [DecidableEq l]
    (A : Matrix m n ℝ) (B : Matrix n l ℝ) :
    spectralNorm (A * B) ≤ spectralNorm A * spectralNorm B := by
  simpa [spectralNorm_eq_l2OpNorm] using Matrix.l2_opNorm_mul A B

/-- Upper bound criterion for the spectral norm: if $\|M x\|_2 \leq C \|x\|_2$ for all $x$ and
$C \geq 0$, then $\|M\|_2 \leq C$. -/
theorem spectralNorm_le_of_mulVec_le [DecidableEq n] (M : Matrix m n ℝ) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ x : n → ℝ, vecL2Norm (M *ᵥ x) ≤ C * vecL2Norm x) :
    spectralNorm M ≤ C := by
  rw [spectralNorm]
  refine ContinuousLinearMap.opNorm_le_bound _ hC fun x ↦ ?_
  exact h (ofLp x)

end Norms

/-! ### 2. VPS Forward Pass and Weight-Dependent Perturbation Structure (Section 3.2) -/

section ForwardPass

variable {N d_in d_out r : ℕ}

/-- Standard base linear layer forward pass on a single input vector
$x \in \mathbb{R}^{d_{\mathrm{in}}}$: $y = W x \in \mathbb{R}^{d_{\mathrm{out}}}$. -/
def baseForwardVec (W : Matrix (Fin d_out) (Fin d_in) ℝ) (x : Fin d_in → ℝ) : Fin d_out → ℝ :=
  W *ᵥ x

lemma baseForwardVec_def (W : Matrix (Fin d_out) (Fin d_in) ℝ) (x : Fin d_in → ℝ) :
    baseForwardVec W x = W *ᵥ x := rfl

/-- Standard base linear layer forward pass on a batch activation matrix
$X \in \mathbb{R}^{N \times d_{\mathrm{in}}}$ (Algorithm 1 Line 2 and Algorithm 4 Line 1):
$H = X W^\top \in \mathbb{R}^{N \times d_{\mathrm{out}}}$. -/
def baseForwardBatch (W : Matrix (Fin d_out) (Fin d_in) ℝ)
    (X : Matrix (Fin N) (Fin d_in) ℝ) : Matrix (Fin N) (Fin d_out) ℝ :=
  X * Wᵀ

lemma baseForwardBatch_def (W : Matrix (Fin d_out) (Fin d_in) ℝ)
    (X : Matrix (Fin N) (Fin d_in) ℝ) :
    baseForwardBatch W X = X * Wᵀ := rfl

/-- Each row of the batch base forward pass $H = X W^\top$ equals $W x_i$. -/
@[simp]
lemma baseForwardBatch_row (W : Matrix (Fin d_out) (Fin d_in) ℝ)
    (X : Matrix (Fin N) (Fin d_in) ℝ) (i : Fin N) :
    baseForwardBatch W X i = baseForwardVec W (X i) := by
  ext j
  simp [baseForwardBatch, baseForwardVec, Matrix.mul_apply, Matrix.mulVec, dotProduct, mul_comm]

/-- Low-rank perturbation for a single row-vector input $x \in \mathbb{R}^{d_{\mathrm{in}}}$:
$\delta(x) = (x A) B^\top \in \mathbb{R}^{d_{\mathrm{out}}}$ (Equation 1). -/
def vpsPerturbationVec (A : Matrix (Fin d_in) (Fin r) ℝ) (B : Matrix (Fin d_out) (Fin r) ℝ)
    (x : Fin d_in → ℝ) : Fin d_out → ℝ :=
  (x ᵥ* A) ᵥ* Bᵀ

lemma vpsPerturbationVec_def (A : Matrix (Fin d_in) (Fin r) ℝ)
    (B : Matrix (Fin d_out) (Fin r) ℝ) (x : Fin d_in → ℝ) :
    vpsPerturbationVec A B x = (x ᵥ* A) ᵥ* Bᵀ := rfl

/-- Equivalence between row-vector perturbation $(x A) B^\top$ and column-vector multiplication
$(B A^\top) x$. -/
lemma vpsPerturbationVec_eq_mulVec (A : Matrix (Fin d_in) (Fin r) ℝ)
    (B : Matrix (Fin d_out) (Fin r) ℝ) (x : Fin d_in → ℝ) :
    vpsPerturbationVec A B x = (B * Aᵀ) *ᵥ x := by
  rw [vpsPerturbationVec, vecMul_vecMul, ← mulVec_transpose, transpose_mul, transpose_transpose]

/-- Equivalence between row-vector perturbation $(x A) B^\top$ and $x (A B^\top)$. -/
lemma vpsPerturbationVec_eq_vecMul (A : Matrix (Fin d_in) (Fin r) ℝ)
    (B : Matrix (Fin d_out) (Fin r) ℝ) (x : Fin d_in → ℝ) :
    vpsPerturbationVec A B x = x ᵥ* (A * Bᵀ) := by
  rw [vpsPerturbationVec, vecMul_vecMul]

/-- VPS-augmented forward pass on a single input vector $x \in \mathbb{R}^{d_{\mathrm{in}}}$
(Section 3.2, Equation 1): $\tilde{y} = W x + \gamma \cdot (x A) B^\top$. -/
def vpsForwardVec (W : Matrix (Fin d_out) (Fin d_in) ℝ)
    (A : Matrix (Fin d_in) (Fin r) ℝ) (B : Matrix (Fin d_out) (Fin r) ℝ)
    (γ : ℝ) (x : Fin d_in → ℝ) : Fin d_out → ℝ :=
  baseForwardVec W x + γ • vpsPerturbationVec A B x

lemma vpsForwardVec_def (W : Matrix (Fin d_out) (Fin d_in) ℝ)
    (A : Matrix (Fin d_in) (Fin r) ℝ) (B : Matrix (Fin d_out) (Fin r) ℝ)
    (γ : ℝ) (x : Fin d_in → ℝ) :
    vpsForwardVec W A B γ x = baseForwardVec W x + γ • vpsPerturbationVec A B x := rfl

@[simp]
lemma vpsForwardVec_sub_baseForwardVec (W : Matrix (Fin d_out) (Fin d_in) ℝ)
    (A : Matrix (Fin d_in) (Fin r) ℝ) (B : Matrix (Fin d_out) (Fin r) ℝ)
    (γ : ℝ) (x : Fin d_in → ℝ) :
    vpsForwardVec W A B γ x - baseForwardVec W x = γ • vpsPerturbationVec A B x :=
  add_sub_cancel_left _ _

@[simp]
lemma vpsForwardVec_zero_gamma (W : Matrix (Fin d_out) (Fin d_in) ℝ)
    (A : Matrix (Fin d_in) (Fin r) ℝ) (B : Matrix (Fin d_out) (Fin r) ℝ)
    (x : Fin d_in → ℝ) :
    vpsForwardVec W A B 0 x = baseForwardVec W x := by
  simp [vpsForwardVec]

/-- Batch low-rank perturbation $\delta = (X A) B^\top \in \mathbb{R}^{N \times d_{\mathrm{out}}}$
(Algorithm 4 Line 8). -/
def vpsPerturbationBatch (A : Matrix (Fin d_in) (Fin r) ℝ) (B : Matrix (Fin d_out) (Fin r) ℝ)
    (X : Matrix (Fin N) (Fin d_in) ℝ) : Matrix (Fin N) (Fin d_out) ℝ :=
  (X * A) * Bᵀ

lemma vpsPerturbationBatch_def (A : Matrix (Fin d_in) (Fin r) ℝ)
    (B : Matrix (Fin d_out) (Fin r) ℝ) (X : Matrix (Fin N) (Fin d_in) ℝ) :
    vpsPerturbationBatch A B X = (X * A) * Bᵀ := rfl

@[simp]
lemma vpsPerturbationBatch_row (A : Matrix (Fin d_in) (Fin r) ℝ)
    (B : Matrix (Fin d_out) (Fin r) ℝ) (X : Matrix (Fin N) (Fin d_in) ℝ) (i : Fin N) :
    vpsPerturbationBatch A B X i = vpsPerturbationVec A B (X i) := by
  ext j
  simp [vpsPerturbationBatch, vpsPerturbationVec, Matrix.mul_apply, Matrix.vecMul, dotProduct]

/-- VPS-augmented batch forward pass $\tilde{Y} = X W^\top + \gamma \cdot (X A) B^\top$
(Equation 1 and Algorithm 4). -/
def vpsForwardBatch (W : Matrix (Fin d_out) (Fin d_in) ℝ)
    (A : Matrix (Fin d_in) (Fin r) ℝ) (B : Matrix (Fin d_out) (Fin r) ℝ)
    (γ : ℝ) (X : Matrix (Fin N) (Fin d_in) ℝ) : Matrix (Fin N) (Fin d_out) ℝ :=
  baseForwardBatch W X + γ • vpsPerturbationBatch A B X

lemma vpsForwardBatch_def (W : Matrix (Fin d_out) (Fin d_in) ℝ)
    (A : Matrix (Fin d_in) (Fin r) ℝ) (B : Matrix (Fin d_out) (Fin r) ℝ)
    (γ : ℝ) (X : Matrix (Fin N) (Fin d_in) ℝ) :
    vpsForwardBatch W A B γ X = baseForwardBatch W X + γ • vpsPerturbationBatch A B X := rfl

/-- Each row of the batch VPS forward pass equals the single-vector VPS forward pass on that row. -/
@[simp]
lemma vpsForwardBatch_row (W : Matrix (Fin d_out) (Fin d_in) ℝ)
    (A : Matrix (Fin d_in) (Fin r) ℝ) (B : Matrix (Fin d_out) (Fin r) ℝ)
    (γ : ℝ) (X : Matrix (Fin N) (Fin d_in) ℝ) (i : Fin N) :
    vpsForwardBatch W A B γ X i = vpsForwardVec W A B γ (X i) := by
  rw [vpsForwardBatch, vpsForwardVec, ← baseForwardBatch_row, ← vpsPerturbationBatch_row]
  rfl

/-- Weight-dependent input low-rank factor $A = W^\top V \in \mathbb{R}^{d_{\mathrm{in}} \times r}$
(Section 3.2, Equation 2). -/
def factorA (W : Matrix (Fin d_out) (Fin d_in) ℝ)
    (V : Matrix (Fin d_out) (Fin r) ℝ) : Matrix (Fin d_in) (Fin r) ℝ :=
  Wᵀ * V

lemma factorA_def (W : Matrix (Fin d_out) (Fin d_in) ℝ)
    (V : Matrix (Fin d_out) (Fin r) ℝ) :
    factorA W V = Wᵀ * V := rfl

/-- Weight-dependent output low-rank factor $B = W U \in \mathbb{R}^{d_{\mathrm{out}} \times r}$
(Section 3.2, Equation 2). -/
def factorB (W : Matrix (Fin d_out) (Fin d_in) ℝ)
    (U : Matrix (Fin d_in) (Fin r) ℝ) : Matrix (Fin d_out) (Fin r) ℝ :=
  W * U

lemma factorB_def (W : Matrix (Fin d_out) (Fin d_in) ℝ)
    (U : Matrix (Fin d_in) (Fin r) ℝ) :
    factorB W U = W * U := rfl

/-- The row-space effective perturbation matrix
$\Delta_{A B^\top} = \gamma \cdot A B^\top = \gamma \cdot W^\top V U^\top W^\top \in
\mathbb{R}^{d_{\mathrm{in}} \times d_{\mathrm{out}}}$ (Equation 3, line 2). -/
def effectivePerturbationBatch (W : Matrix (Fin d_out) (Fin d_in) ℝ)
    (U : Matrix (Fin d_in) (Fin r) ℝ) (V : Matrix (Fin d_out) (Fin r) ℝ)
    (γ : ℝ) : Matrix (Fin d_in) (Fin d_out) ℝ :=
  γ • (Wᵀ * V * Uᵀ * Wᵀ)

lemma effectivePerturbationBatch_def (W : Matrix (Fin d_out) (Fin d_in) ℝ)
    (U : Matrix (Fin d_in) (Fin r) ℝ) (V : Matrix (Fin d_out) (Fin r) ℝ) (γ : ℝ) :
    effectivePerturbationBatch W U V γ = γ • (Wᵀ * V * Uᵀ * Wᵀ) := rfl

/-- The weight-space effective perturbation matrix
$\Delta W = \gamma \cdot B A^\top = \gamma \cdot W U V^\top W \in
\mathbb{R}^{d_{\mathrm{out}} \times d_{\mathrm{in}}}$ (Section 1 item 1 and Equation 3, line 3). -/
def effectivePerturbationWeight (W : Matrix (Fin d_out) (Fin d_in) ℝ)
    (U : Matrix (Fin d_in) (Fin r) ℝ) (V : Matrix (Fin d_out) (Fin r) ℝ)
    (γ : ℝ) : Matrix (Fin d_out) (Fin d_in) ℝ :=
  γ • (W * U * Vᵀ * W)

lemma effectivePerturbationWeight_def (W : Matrix (Fin d_out) (Fin d_in) ℝ)
    (U : Matrix (Fin d_in) (Fin r) ℝ) (V : Matrix (Fin d_out) (Fin r) ℝ) (γ : ℝ) :
    effectivePerturbationWeight W U V γ = γ • (W * U * Vᵀ * W) := rfl

/-- When $d_{\mathrm{in}} = d_{\mathrm{out}} = d$, the square weight perturbation expression
$\Delta W_{\mathrm{sq}} = \gamma \cdot W^\top V U^\top W \in \mathbb{R}^{d \times d}$ from the
abstract, Remark 3.1, and Equation (3) line 4. -/
def effectivePerturbationSquare {d : ℕ} (W : Matrix (Fin d) (Fin d) ℝ)
    (U V : Matrix (Fin d) (Fin r) ℝ) (γ : ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  γ • (Wᵀ * V * Uᵀ * W)

lemma effectivePerturbationSquare_def {d : ℕ} (W : Matrix (Fin d) (Fin d) ℝ)
    (U V : Matrix (Fin d) (Fin r) ℝ) (γ : ℝ) :
    effectivePerturbationSquare W U V γ = γ • (Wᵀ * V * Uᵀ * W) := rfl

/-- Factorization identity $A B^\top = W^\top V U^\top W^\top$ for $A = W^\top V$ and $B = W U$
(Equation 3, line 2). -/
theorem factorA_mul_factorB_transpose (W : Matrix (Fin d_out) (Fin d_in) ℝ)
    (U : Matrix (Fin d_in) (Fin r) ℝ) (V : Matrix (Fin d_out) (Fin r) ℝ) :
    factorA W V * (factorB W U)ᵀ = Wᵀ * V * Uᵀ * Wᵀ := by
  simp [factorA, factorB, Matrix.mul_assoc]

/-- Factorization identity $B A^\top = W U V^\top W = (A B^\top)^\top$ for $A = W^\top V$ and
$B = W U$ (Equation 3, line 3). -/
theorem factorB_mul_factorA_transpose (W : Matrix (Fin d_out) (Fin d_in) ℝ)
    (U : Matrix (Fin d_in) (Fin r) ℝ) (V : Matrix (Fin d_out) (Fin r) ℝ) :
    factorB W U * (factorA W V)ᵀ = W * U * Vᵀ * W := by
  simp [factorA, factorB, Matrix.mul_assoc]

/-- Transpose duality between `effectivePerturbationBatch` and `effectivePerturbationWeight`. -/
@[simp]
theorem effectivePerturbationBatch_transpose (W : Matrix (Fin d_out) (Fin d_in) ℝ)
    (U : Matrix (Fin d_in) (Fin r) ℝ) (V : Matrix (Fin d_out) (Fin r) ℝ) (γ : ℝ) :
    (effectivePerturbationBatch W U V γ)ᵀ = effectivePerturbationWeight W U V γ := by
  simp [effectivePerturbationBatch, effectivePerturbationWeight, Matrix.mul_assoc]

/-- On a symmetric square weight matrix $W^\top = W$, `effectivePerturbationSquare` coincides with
`effectivePerturbationBatch`. -/
theorem effectivePerturbationSquare_eq_of_isSymm {d : ℕ} {W : Matrix (Fin d) (Fin d) ℝ}
    (hW : W.IsSymm) (U V : Matrix (Fin d) (Fin r) ℝ) (γ : ℝ) :
    effectivePerturbationSquare W U V γ = effectivePerturbationBatch W U V γ := by
  rw [effectivePerturbationSquare, effectivePerturbationBatch, hW.eq]

/-- **Equation (3), Single-Vector Effective Weight Form**: Substituting $A = W^\top V$ and
$B = W U$ into Equation (1) yields
$\tilde{y} = (W + \gamma \cdot W U V^\top W) x =
(W^\top + \gamma \cdot W^\top V U^\top W^\top)^\top x$. -/
theorem vpsForwardVec_eq_effective (W : Matrix (Fin d_out) (Fin d_in) ℝ)
    (U : Matrix (Fin d_in) (Fin r) ℝ) (V : Matrix (Fin d_out) (Fin r) ℝ)
    (γ : ℝ) (x : Fin d_in → ℝ) :
    vpsForwardVec W (factorA W V) (factorB W U) γ x =
      (W + effectivePerturbationWeight W U V γ) *ᵥ x := by
  rw [vpsForwardVec, baseForwardVec, vpsPerturbationVec_eq_mulVec,
    factorB_mul_factorA_transpose, add_mulVec, effectivePerturbationWeight, smul_mulVec]

/-- **Equation (3), Batch Effective Weight Form**: Substituting $A = W^\top V$ and $B = W U$ into
the batch forward pass yields
$\tilde{Y} = X (W^\top + \gamma \cdot W^\top V U^\top W^\top) =
X (W + \gamma \cdot W U V^\top W)^\top$. -/
theorem vpsForwardBatch_eq_effective (W : Matrix (Fin d_out) (Fin d_in) ℝ)
    (U : Matrix (Fin d_in) (Fin r) ℝ) (V : Matrix (Fin d_out) (Fin r) ℝ)
    (γ : ℝ) (X : Matrix (Fin N) (Fin d_in) ℝ) :
    vpsForwardBatch W (factorA W V) (factorB W U) γ X =
      X * (W + effectivePerturbationWeight W U V γ)ᵀ := by
  rw [vpsForwardBatch, baseForwardBatch, vpsPerturbationBatch, Matrix.mul_assoc,
    factorA_mul_factorB_transpose, ← Matrix.mul_smul, ← Matrix.mul_add,
    ← effectivePerturbationBatch_transpose, transpose_add, transpose_transpose,
    effectivePerturbationBatch]

/-- **Remark 3.1 (Weight-Dependent Structure — Zero Weight Vanishing)**: Unlike independent
additive adapters, the VPS effective perturbation vanishes whenever $W = 0$. -/
@[simp]
theorem effectivePerturbationWeight_zero (U : Matrix (Fin d_in) (Fin r) ℝ)
    (V : Matrix (Fin d_out) (Fin r) ℝ) (γ : ℝ) :
    effectivePerturbationWeight (0 : Matrix (Fin d_out) (Fin d_in) ℝ) U V γ = 0 := by
  simp [effectivePerturbationWeight]

/-- **Remark 3.1 (Weight-Dependent Structure — Column Space Invariance)**: The column space (range)
of the effective weight perturbation $\Delta W = \gamma W U V^\top W$ is contained in the column
space (range) of the frozen weight matrix $W$. -/
theorem range_effectivePerturbationWeight_le (W : Matrix (Fin d_out) (Fin d_in) ℝ)
    (U : Matrix (Fin d_in) (Fin r) ℝ) (V : Matrix (Fin d_out) (Fin r) ℝ) (γ : ℝ) :
    LinearMap.range (effectivePerturbationWeight W U V γ).mulVecLin ≤
      LinearMap.range W.mulVecLin := by
  rintro _ ⟨x, rfl⟩
  refine ⟨γ • ((U * Vᵀ * W) *ᵥ x), ?_⟩
  change W *ᵥ (γ • ((U * Vᵀ * W) *ᵥ x)) = (effectivePerturbationWeight W U V γ) *ᵥ x
  rw [effectivePerturbationWeight, smul_mulVec, mulVec_smul, Matrix.mul_assoc W,
    Matrix.mul_assoc W, mulVec_mulVec]

/-- **Remark 3.1 (Weight-Dependent Structure — Row Space Invariance)**: The row space (range of the
transpose) of the effective weight perturbation $\Delta W = \gamma W U V^\top W$ is contained in
the row space (range of $W^\top$) of the frozen weight matrix $W$. -/
theorem range_effectivePerturbationBatch_le (W : Matrix (Fin d_out) (Fin d_in) ℝ)
    (U : Matrix (Fin d_in) (Fin r) ℝ) (V : Matrix (Fin d_out) (Fin r) ℝ) (γ : ℝ) :
    LinearMap.range (effectivePerturbationBatch W U V γ).mulVecLin ≤
      LinearMap.range Wᵀ.mulVecLin := by
  rintro _ ⟨y, rfl⟩
  refine ⟨γ • ((V * Uᵀ * Wᵀ) *ᵥ y), ?_⟩
  change Wᵀ *ᵥ (γ • ((V * Uᵀ * Wᵀ) *ᵥ y)) = (effectivePerturbationBatch W U V γ) *ᵥ y
  rw [effectivePerturbationBatch, smul_mulVec, mulVec_smul, Matrix.mul_assoc Wᵀ,
    Matrix.mul_assoc Wᵀ, mulVec_mulVec]

end ForwardPass

/-! ### 3. Selector Construction: Builder Algorithms (Section 3.3) -/

section Builders

variable {N d_in d_out r : ℕ}

/-! #### 3.3.1 SK Builder: Sparse Selector via Activation Magnitude (Algorithm 1) -/

/-- Mean absolute activation score along feature dimension $j \in [d]$ for an activation matrix
$M \in \mathbb{R}^{N \times d}$ (Algorithm 1 Lines 1 and 3):
$s_j = \frac{1}{N} \sum_{i=1}^N |M_{ij}|$. -/
def meanAbsActivationScore {d : ℕ} (M : Matrix (Fin N) (Fin d) ℝ) (j : Fin d) : ℝ :=
  (1 / (N : ℝ)) * ∑ i : Fin N, |M i j|

lemma meanAbsActivationScore_def {d : ℕ} (M : Matrix (Fin N) (Fin d) ℝ) (j : Fin d) :
    meanAbsActivationScore M j = (1 / (N : ℝ)) * ∑ i : Fin N, |M i j| := rfl

/-- Input activation score $s^{(\mathrm{in})}_j = \frac{1}{N} \sum_{i=1}^N |X_{ij}|$
(Algorithm 1 Line 1). -/
def inputActivationScore (X : Matrix (Fin N) (Fin d_in) ℝ) : Fin d_in → ℝ :=
  meanAbsActivationScore X

lemma inputActivationScore_def (X : Matrix (Fin N) (Fin d_in) ℝ) (j : Fin d_in) :
    inputActivationScore X j = (1 / (N : ℝ)) * ∑ i : Fin N, |X i j| := rfl

/-- Output activation score $s^{(\mathrm{out})}_\ell = \frac{1}{N} \sum_{i=1}^N |H_{i\ell}|$ where
$H = X W^\top$ (Algorithm 1 Lines 2–3). -/
def outputActivationScore (W : Matrix (Fin d_out) (Fin d_in) ℝ)
    (X : Matrix (Fin N) (Fin d_in) ℝ) : Fin d_out → ℝ :=
  meanAbsActivationScore (baseForwardBatch W X)

lemma outputActivationScore_def (W : Matrix (Fin d_out) (Fin d_in) ℝ)
    (X : Matrix (Fin N) (Fin d_in) ℝ) (ℓ : Fin d_out) :
    outputActivationScore W X ℓ =
      (1 / (N : ℝ)) * ∑ i : Fin N, |baseForwardBatch W X i ℓ| := rfl

@[simp]
lemma meanAbsActivationScore_nonneg {d : ℕ} (M : Matrix (Fin N) (Fin d) ℝ) (j : Fin d) :
    0 ≤ meanAbsActivationScore M j :=
  mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ ↦ abs_nonneg (M i j))

@[simp]
lemma inputActivationScore_nonneg (X : Matrix (Fin N) (Fin d_in) ℝ) (j : Fin d_in) :
    0 ≤ inputActivationScore X j :=
  meanAbsActivationScore_nonneg X j

@[simp]
lemma outputActivationScore_nonneg (W : Matrix (Fin d_out) (Fin d_in) ℝ)
    (X : Matrix (Fin N) (Fin d_in) ℝ) (ℓ : Fin d_out) :
    0 ≤ outputActivationScore W X ℓ :=
  meanAbsActivationScore_nonneg (baseForwardBatch W X) ℓ

/-- For a nonempty batch ($N > 0$), the activation score of feature $j$ vanishes if and only if
column $j$ of the activation matrix is identically zero. -/
theorem meanAbsActivationScore_eq_zero_iff {d : ℕ} (hN : 0 < N)
    (M : Matrix (Fin N) (Fin d) ℝ) (j : Fin d) :
    meanAbsActivationScore M j = 0 ↔ ∀ i : Fin N, M i j = 0 := by
  have hN' : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  rw [meanAbsActivationScore, one_div, mul_eq_zero, or_iff_right (inv_ne_zero hN'),
    Finset.sum_eq_zero_iff_of_nonneg (fun i _ ↦ abs_nonneg (M i j))]
  simp

/-- One-hot sparse selector matrix $U \in \mathbb{R}^{d \times r}$ constructed from a selected
index sequence $\mathcal{I} : \mathrm{Fin}\ r \to \mathrm{Fin}\ d$ (Algorithm 1 Lines 6–10):
$U_{j, c} = 1$ if $j = \mathcal{I}[c]$ and $0$ otherwise. -/
def oneHotSelector {d : ℕ} (idx : Fin r → Fin d) : Matrix (Fin d) (Fin r) ℝ :=
  Matrix.of fun j c ↦ if j = idx c then 1 else 0

@[simp]
lemma oneHotSelector_apply {d : ℕ} (idx : Fin r → Fin d) (j : Fin d) (c : Fin r) :
    oneHotSelector idx j c = if j = idx c then 1 else 0 := rfl

/-- Each column $c$ of `oneHotSelector idx` has unit Euclidean $L^2$ norm. -/
lemma vecL2Norm_col_oneHotSelector {d : ℕ} (idx : Fin r → Fin d) (c : Fin r) :
    vecL2Norm (fun j ↦ oneHotSelector idx j c) = 1 := by
  rw [vecL2Norm_eq_sqrt_sum_sq]
  have hsum : (∑ j : Fin d, (oneHotSelector idx j c) ^ 2) = 1 := by
    rw [Finset.sum_eq_single (idx c)]
    · simp
    · intro j _ hj
      simp [hj]
    · intro h
      exact (h (Finset.mem_univ (idx c))).elim
  rw [hsum, Real.sqrt_one]

/-- The Frobenius norm of a rank-$r$ one-hot selector matrix is $\sqrt{r}$. -/
@[simp]
lemma frobeniusNorm_oneHotSelector {d : ℕ} (idx : Fin r → Fin d) :
    frobeniusNorm (oneHotSelector idx) = √(r : ℝ) := by
  have hsq : (frobeniusNorm (oneHotSelector idx)) ^ 2 = (r : ℝ) := by
    rw [frobeniusNorm_sq_eq_sum_col_vecL2Norm_sq]
    simp
  rw [← Real.sqrt_sq (frobeniusNorm_nonneg (oneHotSelector idx)), hsq]

/-- Canonical top-$r$ index selection (Algorithm 1 Lines 4–5 and 7–10) returning the $r$ highest-
scoring distinct feature indices when $r \leq d$, sorted stably in descending order via
`Tuple.sortDesc`. -/
def topKIndices {d : ℕ} (s : Fin d → ℝ) (hr : r ≤ d) (c : Fin r) : Fin d :=
  Tuple.sortDesc s (Fin.castLE hr c)

lemma topKIndices_def {d : ℕ} (s : Fin d → ℝ) (hr : r ≤ d) (c : Fin r) :
    topKIndices s hr c = Tuple.sortDesc s (Fin.castLE hr c) := rfl

/-- The canonical top-$r$ selector chooses $r$ distinct feature indices. -/
theorem topKIndices_injective {d : ℕ} (s : Fin d → ℝ) (hr : r ≤ d) :
    Function.Injective (topKIndices s hr) :=
  (Tuple.sortDesc s).injective.comp (Fin.castLE_injective hr)

/-- Scores along `topKIndices` are monotone non-increasing: $c_1 \leq c_2 \implies
s(\mathcal{I}[c_2]) \leq s(\mathcal{I}[c_1])$. -/
theorem score_topKIndices_antitone {d : ℕ} (s : Fin d → ℝ) (hr : r ≤ d)
    {c₁ c₂ : Fin r} (hc : c₁ ≤ c₂) :
    s (topKIndices s hr c₂) ≤ s (topKIndices s hr c₁) :=
  Tuple.antitone_sortDesc s hc

/-- **Algorithm 1 (`\label{alg:sk}` — SK Builder)**: Constructs sparse one-hot selector matrices
$(U, V)$ from selected input and output index sequences $\mathcal{I}_{\mathrm{in}}$ and
$\mathcal{I}_{\mathrm{out}}$. -/
def skBuilder (idxIn : Fin r → Fin d_in) (idxOut : Fin r → Fin d_out) :
    Matrix (Fin d_in) (Fin r) ℝ × Matrix (Fin d_out) (Fin r) ℝ :=
  (oneHotSelector idxIn, oneHotSelector idxOut)

lemma skBuilder_def (idxIn : Fin r → Fin d_in) (idxOut : Fin r → Fin d_out) :
    skBuilder idxIn idxOut = (oneHotSelector idxIn, oneHotSelector idxOut) := rfl

@[simp]
lemma skBuilder_fst (idxIn : Fin r → Fin d_in) (idxOut : Fin r → Fin d_out) :
    (skBuilder idxIn idxOut).1 = oneHotSelector idxIn := rfl

@[simp]
lemma skBuilder_snd (idxIn : Fin r → Fin d_in) (idxOut : Fin r → Fin d_out) :
    (skBuilder idxIn idxOut).2 = oneHotSelector idxOut := rfl

/-- End-to-end SK builder using the canonical top-$r$ activation score indices from batch
activations $X$ and base weights $W$ (Algorithm 1 Lines 1–11). -/
def skBuilderTopK (X : Matrix (Fin N) (Fin d_in) ℝ) (W : Matrix (Fin d_out) (Fin d_in) ℝ)
    (hrIn : r ≤ d_in) (hrOut : r ≤ d_out) :
    Matrix (Fin d_in) (Fin r) ℝ × Matrix (Fin d_out) (Fin r) ℝ :=
  skBuilder (topKIndices (inputActivationScore X) hrIn)
    (topKIndices (outputActivationScore W X) hrOut)

lemma skBuilderTopK_def (X : Matrix (Fin N) (Fin d_in) ℝ) (W : Matrix (Fin d_out) (Fin d_in) ℝ)
    (hrIn : r ≤ d_in) (hrOut : r ≤ d_out) :
    skBuilderTopK X W hrIn hrOut =
      skBuilder (topKIndices (inputActivationScore X) hrIn)
        (topKIndices (outputActivationScore W X) hrOut) := rfl

/-! #### 3.3.2 SC Builder: Sylvester-Coupled Refinement (Algorithm 2 & Equation 4) -/

/-- Extraction of selected feature columns $M[:, \mathcal{I}] = M U \in \mathbb{R}^{N \times r}$
(Algorithm 2 Lines 2–3). -/
def extractSelected {d : ℕ} (M : Matrix (Fin N) (Fin d) ℝ)
    (idx : Fin r → Fin d) : Matrix (Fin N) (Fin r) ℝ :=
  Matrix.of fun i c ↦ M i (idx c)

@[simp]
lemma extractSelected_apply {d : ℕ} (M : Matrix (Fin N) (Fin d) ℝ)
    (idx : Fin r → Fin d) (i : Fin N) (c : Fin r) :
    extractSelected M idx i c = M i (idx c) := rfl

/-- Extracting the selected columns $\mathcal{I}$ coincides with right-multiplying by the one-hot
selector matrix $U = \mathrm{oneHotSelector}(\mathcal{I})$. -/
theorem extractSelected_eq_mul_oneHotSelector {d : ℕ} (M : Matrix (Fin N) (Fin d) ℝ)
    (idx : Fin r → Fin d) :
    extractSelected M idx = M * oneHotSelector idx := by
  ext i c
  simp [Matrix.mul_apply]

/-- Gram matrix $G = X_A^\top X_A \in \mathbb{R}^{r \times r}$ of the selected input activations
(Algorithm 2 Line 4). -/
def gramMatrix (X_A : Matrix (Fin N) (Fin r) ℝ) : Matrix (Fin r) (Fin r) ℝ :=
  X_Aᵀ * X_A

lemma gramMatrix_def (X_A : Matrix (Fin N) (Fin r) ℝ) :
    gramMatrix X_A = X_Aᵀ * X_A := rfl

/-- Cross-covariance matrix $C = X_A^\top Y \in \mathbb{R}^{r \times r}$ between selected input and
output activations (Algorithm 2 Line 5). -/
def crossCovariance (X_A Y : Matrix (Fin N) (Fin r) ℝ) : Matrix (Fin r) (Fin r) ℝ :=
  X_Aᵀ * Y

lemma crossCovariance_def (X_A Y : Matrix (Fin N) (Fin r) ℝ) :
    crossCovariance X_A Y = X_Aᵀ * Y := rfl

/-- Regularized Gram matrix $G + \alpha I_r = X_A^\top X_A + \alpha I_r \in \mathbb{R}^{r \times r}$
(Algorithm 2 Line 6). -/
def ridgeSystemMatrix (X_A : Matrix (Fin N) (Fin r) ℝ) (α : ℝ) : Matrix (Fin r) (Fin r) ℝ :=
  gramMatrix X_A + α • (1 : Matrix (Fin r) (Fin r) ℝ)

lemma ridgeSystemMatrix_def (X_A : Matrix (Fin N) (Fin r) ℝ) (α : ℝ) :
    ridgeSystemMatrix X_A α = gramMatrix X_A + α • (1 : Matrix (Fin r) (Fin r) ℝ) := rfl

/-- The Gram matrix $G = X_A^\top X_A$ is positive semidefinite. -/
theorem posSemidef_gramMatrix (X_A : Matrix (Fin N) (Fin r) ℝ) :
    (gramMatrix X_A).PosSemidef :=
  Matrix.posSemidef_conjTranspose_mul_self X_A

/-- The Gram matrix $G = X_A^\top X_A$ is symmetric. -/
@[simp]
theorem isSymm_gramMatrix (X_A : Matrix (Fin N) (Fin r) ℝ) :
    (gramMatrix X_A).IsSymm :=
  (posSemidef_gramMatrix X_A).isHermitian

/-- For regularization $\alpha > 0$, the ridge system matrix $G + \alpha I_r$ is strictly positive
definite. -/
theorem posDef_ridgeSystemMatrix (X_A : Matrix (Fin N) (Fin r) ℝ) {α : ℝ} (hα : 0 < α) :
    (ridgeSystemMatrix X_A α).PosDef :=
  Matrix.PosDef.posSemidef_add (posSemidef_gramMatrix X_A) (Matrix.PosDef.one.smul hα)

/-- For any $\alpha$, the ridge system matrix $G + \alpha I_r$ is symmetric. -/
@[simp]
theorem isSymm_ridgeSystemMatrix (X_A : Matrix (Fin N) (Fin r) ℝ) (α : ℝ) :
    (ridgeSystemMatrix X_A α).IsSymm := by
  simp [ridgeSystemMatrix, Matrix.IsSymm, gramMatrix]

/-- For regularization $\alpha > 0$, the ridge system matrix $G + \alpha I_r$ has strictly positive
determinant. -/
theorem det_ridgeSystemMatrix_pos (X_A : Matrix (Fin N) (Fin r) ℝ) {α : ℝ} (hα : 0 < α) :
    0 < (ridgeSystemMatrix X_A α).det :=
  (posDef_ridgeSystemMatrix X_A hα).det_pos

/-- For regularization $\alpha > 0$, the ridge system matrix $G + \alpha I_r$ is invertible. -/
theorem isUnit_ridgeSystemMatrix (X_A : Matrix (Fin N) (Fin r) ℝ) {α : ℝ} (hα : 0 < α) :
    IsUnit (ridgeSystemMatrix X_A α) :=
  (posDef_ridgeSystemMatrix X_A hα).isUnit

/-- Ridge regression solution $T^* = (G + \alpha I_r)^{-1} C \in \mathbb{R}^{r \times r}$
(Algorithm 2 Line 6 and Equation 4). -/
def ridgeSolution (X_A Y : Matrix (Fin N) (Fin r) ℝ) (α : ℝ) : Matrix (Fin r) (Fin r) ℝ :=
  (ridgeSystemMatrix X_A α)⁻¹ * crossCovariance X_A Y

lemma ridgeSolution_def (X_A Y : Matrix (Fin N) (Fin r) ℝ) (α : ℝ) :
    ridgeSolution X_A Y α = (ridgeSystemMatrix X_A α)⁻¹ * crossCovariance X_A Y := rfl

/-- For $\alpha > 0$, the ridge solution $T^*$ satisfies the normal equation
$(X_A^\top X_A + \alpha I_r) T^* = X_A^\top Y$. -/
theorem ridgeSystemMatrix_mul_ridgeSolution (X_A Y : Matrix (Fin N) (Fin r) ℝ)
    {α : ℝ} (hα : 0 < α) :
    ridgeSystemMatrix X_A α * ridgeSolution X_A Y α = crossCovariance X_A Y := by
  rw [ridgeSolution, ← Matrix.mul_assoc,
    Matrix.mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp (isUnit_ridgeSystemMatrix X_A hα)),
    Matrix.one_mul]

/-- The ridge regression objective function (Equation 4):
$\mathcal{J}(T) = \|X_A T - Y\|_F^2 + \alpha \|T\|_F^2$. -/
def ridgeObjective (X_A Y : Matrix (Fin N) (Fin r) ℝ) (α : ℝ)
    (T : Matrix (Fin r) (Fin r) ℝ) : ℝ :=
  (frobeniusNorm (X_A * T - Y)) ^ 2 + α * (frobeniusNorm T) ^ 2

lemma ridgeObjective_def (X_A Y : Matrix (Fin N) (Fin r) ℝ) (α : ℝ)
    (T : Matrix (Fin r) (Fin r) ℝ) :
    ridgeObjective X_A Y α T =
      (frobeniusNorm (X_A * T - Y)) ^ 2 + α * (frobeniusNorm T) ^ 2 := rfl

/-- Trace expression for the ridge regression objective:
$\mathcal{J}(T) = \mathrm{tr}(T^\top (G + \alpha I_r) T) - 2\,\mathrm{tr}(T^\top C) +
\mathrm{tr}(Y^\top Y)$. -/
theorem ridgeObjective_eq_trace (X_A Y : Matrix (Fin N) (Fin r) ℝ) (α : ℝ)
    (T : Matrix (Fin r) (Fin r) ℝ) :
    ridgeObjective X_A Y α T =
      (Tᵀ * ridgeSystemMatrix X_A α * T).trace - 2 * (Tᵀ * crossCovariance X_A Y).trace +
        (Yᵀ * Y).trace := by
  rw [ridgeObjective, frobeniusNorm_sq_eq_trace_transpose_mul,
    frobeniusNorm_sq_eq_trace_transpose_mul]
  have h1 : ((X_A * T - Y)ᵀ * (X_A * T - Y)).trace =
      (Tᵀ * (X_Aᵀ * X_A) * T).trace - (Tᵀ * (X_Aᵀ * Y)).trace -
        ((X_Aᵀ * Y)ᵀ * T).trace + (Yᵀ * Y).trace := by
    rw [transpose_sub, transpose_mul, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub,
      Matrix.trace_sub, Matrix.trace_sub, Matrix.trace_sub]
    simp only [Matrix.mul_assoc, transpose_mul, transpose_transpose]
    ring
  have h2 : ((X_Aᵀ * Y)ᵀ * T).trace = (Tᵀ * (X_Aᵀ * Y)).trace := by
    rw [← Matrix.trace_transpose ((X_Aᵀ * Y)ᵀ * T), transpose_mul, transpose_transpose]
  have h3 : (Tᵀ * ridgeSystemMatrix X_A α * T).trace =
      (Tᵀ * (X_Aᵀ * X_A) * T).trace + α * (Tᵀ * T).trace := by
    simp [ridgeSystemMatrix, gramMatrix, mul_add, add_mul, Matrix.mul_assoc]
  rw [h1, h2, h3, crossCovariance]
  ring

/-- **Exact Quadratic Decomposition for Ridge Regression (Equation 4)**: For $\alpha > 0$ and
$T^* = (X_A^\top X_A + \alpha I_r)^{-1} X_A^\top Y$, any matrix $T \in \mathbb{R}^{r \times r}$
satisfies
$\mathcal{J}(T) - \mathcal{J}(T^*) =
\mathrm{tr}\big((T - T^*)^\top (X_A^\top X_A + \alpha I_r) (T - T^*)\big)$. -/
theorem ridgeObjective_sub_min_eq_trace (X_A Y : Matrix (Fin N) (Fin r) ℝ)
    {α : ℝ} (hα : 0 < α) (T : Matrix (Fin r) (Fin r) ℝ) :
    ridgeObjective X_A Y α T - ridgeObjective X_A Y α (ridgeSolution X_A Y α) =
      ((T - ridgeSolution X_A Y α)ᵀ * ridgeSystemMatrix X_A α *
        (T - ridgeSolution X_A Y α)).trace := by
  set M := ridgeSystemMatrix X_A α
  set C := crossCovariance X_A Y
  set T₀ := ridgeSolution X_A Y α
  have hMT₀ : M * T₀ = C := ridgeSystemMatrix_mul_ridgeSolution X_A Y hα
  have hMsym : Mᵀ = M := isSymm_ridgeSystemMatrix X_A α
  have hT₀ : (T₀ᵀ * M * T₀).trace = (T₀ᵀ * C).trace := by
    rw [Matrix.mul_assoc, hMT₀]
  have hquad :
      ((T - T₀)ᵀ * M * (T - T₀)).trace =
        (Tᵀ * M * T).trace - 2 * (Tᵀ * C).trace + (T₀ᵀ * C).trace := by
    have hsub : ((T - T₀)ᵀ * M * (T - T₀)).trace =
        (Tᵀ * M * T).trace - (Tᵀ * (M * T₀)).trace -
          ((T₀ᵀ * M) * T).trace + (T₀ᵀ * M * T₀).trace := by
      rw [transpose_sub, Matrix.sub_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.sub_mul,
        Matrix.trace_sub, Matrix.trace_sub, Matrix.trace_sub]
      simp only [Matrix.mul_assoc]
      ring
    have htr : ((T₀ᵀ * M) * T).trace = (Tᵀ * C).trace := by
      have hMT : T₀ᵀ * M = Cᵀ := by
        rw [← hMT₀, transpose_mul, hMsym]
      rw [hMT, ← Matrix.trace_transpose (Cᵀ * T), transpose_mul, transpose_transpose]
    rw [hsub, hMT₀, htr, hT₀]
    ring
  rw [ridgeObjective_eq_trace X_A Y α T, ridgeObjective_eq_trace X_A Y α T₀]
  change (Tᵀ * M * T).trace - 2 * (Tᵀ * C).trace + (Yᵀ * Y).trace -
      ((T₀ᵀ * M * T₀).trace - 2 * (T₀ᵀ * C).trace + (Yᵀ * Y).trace) =
    ((T - T₀)ᵀ * M * (T - T₀)).trace
  rw [hquad, hT₀]
  ring

/-- **Equation (4) — Unique Global Optimality of the SC Builder Ridge Solution**:
For regularization $\alpha > 0$, $T^* = (X_A^\top X_A + \alpha I_r)^{-1} X_A^\top Y$ is the
unique global minimizer of $\|X_A T - Y\|_F^2 + \alpha \|T\|_F^2$: for every
$T \in \mathbb{R}^{r \times r}$, $\mathcal{J}(T^*) \leq \mathcal{J}(T)$, with equality if and only
if $T = T^*$. -/
theorem ridgeSolution_isUniqueMin (X_A Y : Matrix (Fin N) (Fin r) ℝ)
    {α : ℝ} (hα : 0 < α) (T : Matrix (Fin r) (Fin r) ℝ) :
    ridgeObjective X_A Y α (ridgeSolution X_A Y α) ≤ ridgeObjective X_A Y α T ∧
      (ridgeObjective X_A Y α T = ridgeObjective X_A Y α (ridgeSolution X_A Y α) ↔
        T = ridgeSolution X_A Y α) := by
  set M := ridgeSystemMatrix X_A α
  set T₀ := ridgeSolution X_A Y α
  set D := T - T₀
  have hM : M.PosDef := posDef_ridgeSystemMatrix X_A hα
  have hPSD : (Dᵀ * M * D).PosSemidef := hM.posSemidef.conjTranspose_mul_mul_same D
  have hdiff := ridgeObjective_sub_min_eq_trace X_A Y hα T
  have hle : ridgeObjective X_A Y α T₀ ≤ ridgeObjective X_A Y α T := by
    linarith [hPSD.trace_nonneg]
  refine ⟨hle, ?_⟩
  rw [← sub_eq_zero, hdiff]
  constructor
  · intro htr
    have hdiag_nonneg : ∀ c : Fin r, 0 ≤ (Dᵀ * M * D) c c := fun c ↦ hPSD.diag_nonneg
    have hdiag_zero : ∀ c : Fin r, (Dᵀ * M * D) c c = 0 := fun c ↦
      (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ hdiag_nonneg i).mp htr c (Finset.mem_univ c)
    have hDzero : D = 0 := by
      ext i c
      have hcol_eq_diag : (fun k ↦ D k c) ⬝ᵥ (M *ᵥ fun k ↦ D k c) = (Dᵀ * M * D) c c := by
        simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.mulVec, dotProduct,
          Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
      have hcol : (fun k ↦ D k c) ⬝ᵥ (M *ᵥ fun k ↦ D k c) = 0 := by
        rw [hcol_eq_diag, hdiag_zero c]
      have hcol_eq : (fun k ↦ D k c) = 0 := by
        by_contra hne
        exact (hM.dotProduct_mulVec_pos hne).ne' hcol
      exact congrFun hcol_eq i
    exact sub_eq_zero.mp hDzero
  · intro hT
    rw [hT, sub_self, transpose_zero, Matrix.zero_mul, Matrix.zero_mul, Matrix.trace_zero]

/-- Unnormalized output selector update $\tilde{V}_{\mathrm{raw}} = V T^\top \in
\mathbb{R}^{d_{\mathrm{out}} \times r}$ (Algorithm 2 Line 7). -/
def scUpdateRaw (V : Matrix (Fin d_out) (Fin r) ℝ)
    (T : Matrix (Fin r) (Fin r) ℝ) : Matrix (Fin d_out) (Fin r) ℝ :=
  V * Tᵀ

lemma scUpdateRaw_def (V : Matrix (Fin d_out) (Fin r) ℝ)
    (T : Matrix (Fin r) (Fin r) ℝ) :
    scUpdateRaw V T = V * Tᵀ := rfl

/-- Column-wise $L^2$ normalization $\tilde{V}_{:, c} = V_{:, c} / \|V_{:, c}\|_2$
(Algorithm 2 Line 8). Zero columns remain zero. -/
def normalizeColumns {d : ℕ} (V : Matrix (Fin d) (Fin r) ℝ) : Matrix (Fin d) (Fin r) ℝ :=
  Matrix.of fun i c ↦ V i c / vecL2Norm (fun j ↦ V j c)

@[simp]
lemma normalizeColumns_apply {d : ℕ} (V : Matrix (Fin d) (Fin r) ℝ) (i : Fin d) (c : Fin r) :
    normalizeColumns V i c = V i c / vecL2Norm (fun j ↦ V j c) := rfl

/-- Every non-zero column of `normalizeColumns V` has unit Euclidean $L^2$ norm. -/
theorem vecL2Norm_col_normalizeColumns {d : ℕ} (V : Matrix (Fin d) (Fin r) ℝ) (c : Fin r)
    (hc : (fun j ↦ V j c) ≠ 0) :
    vecL2Norm (fun i ↦ normalizeColumns V i c) = 1 := by
  have hnorm : vecL2Norm (fun j ↦ V j c) ≠ 0 := (vecL2Norm_eq_zero_iff _).not.mpr hc
  have hpos : 0 < vecL2Norm (fun j ↦ V j c) :=
    lt_of_le_of_ne (vecL2Norm_nonneg _) (Ne.symm hnorm)
  have hcol : (fun i ↦ normalizeColumns V i c) =
      (vecL2Norm (fun j ↦ V j c))⁻¹ • (fun i ↦ V i c) := by
    ext i
    simp [div_eq_inv_mul]
  rw [hcol, vecL2Norm_smul, abs_inv, abs_of_pos hpos, inv_mul_cancel₀ hnorm]

/-- The Euclidean norm of every column of `normalizeColumns V` is at most $1$
(either $1$ or $0$). -/
theorem vecL2Norm_col_normalizeColumns_le_one {d : ℕ} (V : Matrix (Fin d) (Fin r) ℝ) (c : Fin r) :
    vecL2Norm (fun i ↦ normalizeColumns V i c) ≤ 1 := by
  by_cases hc : (fun j ↦ V j c) = 0
  · have hzero : (fun i ↦ normalizeColumns V i c) = 0 := by
      ext i
      simp [congrFun hc i]
    rw [hzero, vecL2Norm_zero]
    exact zero_le_one
  · rw [vecL2Norm_col_normalizeColumns V c hc]

/-- **Algorithm 2 (`\label{alg:sc}` — SC Builder)**: Sylvester-coupled refinement of the SK
selectors $(U, V)$ via ridge regression with regularization $\alpha$ and column normalization. -/
def scBuilder (X : Matrix (Fin N) (Fin d_in) ℝ) (H : Matrix (Fin N) (Fin d_out) ℝ)
    (idxIn : Fin r → Fin d_in) (idxOut : Fin r → Fin d_out) (α : ℝ) :
    Matrix (Fin d_in) (Fin r) ℝ × Matrix (Fin d_out) (Fin r) ℝ :=
  let (U, V) := skBuilder idxIn idxOut
  let X_A := extractSelected X idxIn
  let Y := extractSelected H idxOut
  let T := ridgeSolution X_A Y α
  (U, normalizeColumns (scUpdateRaw V T))

lemma scBuilder_def (X : Matrix (Fin N) (Fin d_in) ℝ) (H : Matrix (Fin N) (Fin d_out) ℝ)
    (idxIn : Fin r → Fin d_in) (idxOut : Fin r → Fin d_out) (α : ℝ) :
    scBuilder X H idxIn idxOut α =
      (oneHotSelector idxIn,
        normalizeColumns (scUpdateRaw (oneHotSelector idxOut)
          (ridgeSolution (extractSelected X idxIn) (extractSelected H idxOut) α))) := rfl

@[simp]
lemma scBuilder_fst (X : Matrix (Fin N) (Fin d_in) ℝ) (H : Matrix (Fin N) (Fin d_out) ℝ)
    (idxIn : Fin r → Fin d_in) (idxOut : Fin r → Fin d_out) (α : ℝ) :
    (scBuilder X H idxIn idxOut α).1 = oneHotSelector idxIn := rfl

/-! #### 3.3.3 Hybrid Builder (Equation 5) -/

/-- **Equation (5) — Hybrid Builder**: Selects the Sylvester-Coupled (SC) builder when gradient
information `g` is available (`g.isSome`, corresponding to $g \neq \emptyset$), and falls back to
the Sparse-$k$ (SK) builder otherwise. -/
def hybridBuilder {Grad : Type*} (X : Matrix (Fin N) (Fin d_in) ℝ)
    (H : Matrix (Fin N) (Fin d_out) ℝ) (idxIn : Fin r → Fin d_in) (idxOut : Fin r → Fin d_out)
    (α : ℝ) (g : Option Grad) :
    Matrix (Fin d_in) (Fin r) ℝ × Matrix (Fin d_out) (Fin r) ℝ :=
  match g with
  | some _ => scBuilder X H idxIn idxOut α
  | none => skBuilder idxIn idxOut

lemma hybridBuilder_def {Grad : Type*} (X : Matrix (Fin N) (Fin d_in) ℝ)
    (H : Matrix (Fin N) (Fin d_out) ℝ) (idxIn : Fin r → Fin d_in) (idxOut : Fin r → Fin d_out)
    (α : ℝ) (g : Option Grad) :
    hybridBuilder X H idxIn idxOut α g =
      match g with
      | some _ => scBuilder X H idxIn idxOut α
      | none => skBuilder idxIn idxOut := rfl

@[simp]
lemma hybridBuilder_some {Grad : Type*} (X : Matrix (Fin N) (Fin d_in) ℝ)
    (H : Matrix (Fin N) (Fin d_out) ℝ) (idxIn : Fin r → Fin d_in) (idxOut : Fin r → Fin d_out)
    (α : ℝ) (g : Grad) :
    hybridBuilder X H idxIn idxOut α (some g) = scBuilder X H idxIn idxOut α := rfl

@[simp]
lemma hybridBuilder_none {Grad : Type*} (X : Matrix (Fin N) (Fin d_in) ℝ)
    (H : Matrix (Fin N) (Fin d_out) ℝ) (idxIn : Fin r → Fin d_in) (idxOut : Fin r → Fin d_out)
    (α : ℝ) :
    hybridBuilder X H idxIn idxOut α (none : Option Grad) = skBuilder idxIn idxOut := rfl

/-- The Hybrid builder preserves the input selector
$U = \mathrm{oneHotSelector}(\mathcal{I}_{\mathrm{in}})$ in both branches. -/
@[simp]
lemma hybridBuilder_fst {Grad : Type*} (X : Matrix (Fin N) (Fin d_in) ℝ)
    (H : Matrix (Fin N) (Fin d_out) ℝ) (idxIn : Fin r → Fin d_in) (idxOut : Fin r → Fin d_out)
    (α : ℝ) (g : Option Grad) :
    (hybridBuilder X H idxIn idxOut α g).1 = oneHotSelector idxIn := by
  cases g <;> rfl

end Builders

/-! ### 4. Spectral Norm Control: Per-Component Clipping (Section 3.4, Definition 3.2) -/

section SpectralClip

variable {d_in d_out r : ℕ}

/-- Product of column Euclidean norms $\sigma_c = \|A_{:, c}\|_2 \cdot \|B_{:, c}\|_2$ for the
$c$-th rank-1 component (Definition 3.2, Equation 7). -/
def colSigma (A : Matrix (Fin d_in) (Fin r) ℝ) (B : Matrix (Fin d_out) (Fin r) ℝ)
    (c : Fin r) : ℝ :=
  vecL2Norm (fun i ↦ A i c) * vecL2Norm (fun j ↦ B j c)

lemma colSigma_def (A : Matrix (Fin d_in) (Fin r) ℝ) (B : Matrix (Fin d_out) (Fin r) ℝ)
    (c : Fin r) :
    colSigma A B c = vecL2Norm (fun i ↦ A i c) * vecL2Norm (fun j ↦ B j c) := rfl

@[simp]
lemma colSigma_nonneg (A : Matrix (Fin d_in) (Fin r) ℝ) (B : Matrix (Fin d_out) (Fin r) ℝ)
    (c : Fin r) : 0 ≤ colSigma A B c :=
  mul_nonneg (vecL2Norm_nonneg _) (vecL2Norm_nonneg _)

/-- Per-column clipping scale factor $s_c = \max(1, \sigma_c / \tau)$
(Definition 3.2, Equation 7). -/
def clipScale (A : Matrix (Fin d_in) (Fin r) ℝ) (B : Matrix (Fin d_out) (Fin r) ℝ)
    (τ : ℝ) (c : Fin r) : ℝ :=
  max 1 (colSigma A B c / τ)

lemma clipScale_def (A : Matrix (Fin d_in) (Fin r) ℝ) (B : Matrix (Fin d_out) (Fin r) ℝ)
    (τ : ℝ) (c : Fin r) :
    clipScale A B τ c = max 1 (colSigma A B c / τ) := rfl

@[simp]
lemma one_le_clipScale (A : Matrix (Fin d_in) (Fin r) ℝ) (B : Matrix (Fin d_out) (Fin r) ℝ)
    (τ : ℝ) (c : Fin r) : 1 ≤ clipScale A B τ c :=
  le_max_left 1 _

lemma clipScale_pos (A : Matrix (Fin d_in) (Fin r) ℝ) (B : Matrix (Fin d_out) (Fin r) ℝ)
    (τ : ℝ) (c : Fin r) : 0 < clipScale A B τ c :=
  lt_of_lt_of_le zero_lt_one (one_le_clipScale A B τ c)

lemma sqrt_clipScale_pos (A : Matrix (Fin d_in) (Fin r) ℝ) (B : Matrix (Fin d_out) (Fin r) ℝ)
    (τ : ℝ) (c : Fin r) : 0 < √(clipScale A B τ c) :=
  Real.sqrt_pos.mpr (clipScale_pos A B τ c)

/-- Clipped input factor $\tilde{A}_{:, c} = A_{:, c} / \sqrt{s_c}$
(Definition 3.2, Equation 8). -/
def clipFactorA (A : Matrix (Fin d_in) (Fin r) ℝ) (B : Matrix (Fin d_out) (Fin r) ℝ)
    (τ : ℝ) : Matrix (Fin d_in) (Fin r) ℝ :=
  Matrix.of fun i c ↦ A i c / √(clipScale A B τ c)

@[simp]
lemma clipFactorA_apply (A : Matrix (Fin d_in) (Fin r) ℝ) (B : Matrix (Fin d_out) (Fin r) ℝ)
    (τ : ℝ) (i : Fin d_in) (c : Fin r) :
    clipFactorA A B τ i c = A i c / √(clipScale A B τ c) := rfl

/-- Clipped output factor $\tilde{B}_{:, c} = B_{:, c} / \sqrt{s_c}$
(Definition 3.2, Equation 8). -/
def clipFactorB (A : Matrix (Fin d_in) (Fin r) ℝ) (B : Matrix (Fin d_out) (Fin r) ℝ)
    (τ : ℝ) : Matrix (Fin d_out) (Fin r) ℝ :=
  Matrix.of fun j c ↦ B j c / √(clipScale A B τ c)

@[simp]
lemma clipFactorB_apply (A : Matrix (Fin d_in) (Fin r) ℝ) (B : Matrix (Fin d_out) (Fin r) ℝ)
    (τ : ℝ) (j : Fin d_out) (c : Fin r) :
    clipFactorB A B τ j c = B j c / √(clipScale A B τ c) := rfl

/-- **Definition 3.2 (Per-Component Clipping, Equations 6–8)**:
$\mathrm{Clip}_\tau(A, B) = (\tilde{A}, \tilde{B})$. -/
def spectralClip (A : Matrix (Fin d_in) (Fin r) ℝ) (B : Matrix (Fin d_out) (Fin r) ℝ)
    (τ : ℝ) : Matrix (Fin d_in) (Fin r) ℝ × Matrix (Fin d_out) (Fin r) ℝ :=
  (clipFactorA A B τ, clipFactorB A B τ)

lemma spectralClip_def (A : Matrix (Fin d_in) (Fin r) ℝ) (B : Matrix (Fin d_out) (Fin r) ℝ)
    (τ : ℝ) :
    spectralClip A B τ = (clipFactorA A B τ, clipFactorB A B τ) := rfl

@[simp]
lemma spectralClip_fst (A : Matrix (Fin d_in) (Fin r) ℝ) (B : Matrix (Fin d_out) (Fin r) ℝ)
    (τ : ℝ) : (spectralClip A B τ).1 = clipFactorA A B τ := rfl

@[simp]
lemma spectralClip_snd (A : Matrix (Fin d_in) (Fin r) ℝ) (B : Matrix (Fin d_out) (Fin r) ℝ)
    (τ : ℝ) : (spectralClip A B τ).2 = clipFactorB A B τ := rfl

/-- Column Euclidean norm of $\tilde{A}$: $\|\tilde{A}_{:, c}\|_2 = \|A_{:, c}\|_2 / \sqrt{s_c}$. -/
theorem vecL2Norm_col_clipFactorA (A : Matrix (Fin d_in) (Fin r) ℝ)
    (B : Matrix (Fin d_out) (Fin r) ℝ) (τ : ℝ) (c : Fin r) :
    vecL2Norm (fun i ↦ clipFactorA A B τ i c) =
      vecL2Norm (fun i ↦ A i c) / √(clipScale A B τ c) := by
  have hcol : (fun i ↦ clipFactorA A B τ i c) =
      (√(clipScale A B τ c))⁻¹ • (fun i ↦ A i c) := by
    ext i
    simp [div_eq_inv_mul]
  rw [hcol, vecL2Norm_smul, abs_inv, abs_of_pos (sqrt_clipScale_pos A B τ c), div_eq_inv_mul]

/-- Column Euclidean norm of $\tilde{B}$: $\|\tilde{B}_{:, c}\|_2 = \|B_{:, c}\|_2 / \sqrt{s_c}$. -/
theorem vecL2Norm_col_clipFactorB (A : Matrix (Fin d_in) (Fin r) ℝ)
    (B : Matrix (Fin d_out) (Fin r) ℝ) (τ : ℝ) (c : Fin r) :
    vecL2Norm (fun j ↦ clipFactorB A B τ j c) =
      vecL2Norm (fun j ↦ B j c) / √(clipScale A B τ c) := by
  have hcol : (fun j ↦ clipFactorB A B τ j c) =
      (√(clipScale A B τ c))⁻¹ • (fun j ↦ B j c) := by
    ext j
    simp [div_eq_inv_mul]
  rw [hcol, vecL2Norm_smul, abs_inv, abs_of_pos (sqrt_clipScale_pos A B τ c), div_eq_inv_mul]

/-- The product of clipped column norms equals $\sigma_c / s_c$. -/
theorem colSigma_spectralClip_eq (A : Matrix (Fin d_in) (Fin r) ℝ)
    (B : Matrix (Fin d_out) (Fin r) ℝ) (τ : ℝ) (c : Fin r) :
    colSigma (clipFactorA A B τ) (clipFactorB A B τ) c =
      colSigma A B c / clipScale A B τ c := by
  rw [colSigma, vecL2Norm_col_clipFactorA, vecL2Norm_col_clipFactorB, div_mul_div_comm,
    ← sq, Real.sq_sqrt (clipScale_pos A B τ c).le, ← colSigma]

/-- **Section 3.4 Per-Component Clipping Guarantee**: For any threshold $\tau > 0$ and column
$c \in [r]$, $\|\tilde{A}_{:, c}\|_2 \cdot \|\tilde{B}_{:, c}\|_2 \leq \tau$. -/
theorem colSigma_spectralClip_le (A : Matrix (Fin d_in) (Fin r) ℝ)
    (B : Matrix (Fin d_out) (Fin r) ℝ) {τ : ℝ} (hτ : 0 < τ) (c : Fin r) :
    colSigma (clipFactorA A B τ) (clipFactorB A B τ) c ≤ τ := by
  rw [colSigma_spectralClip_eq, div_le_iff₀ (clipScale_pos A B τ c)]
  have hle : colSigma A B c / τ ≤ clipScale A B τ c := le_max_right 1 _
  have := mul_le_mul_of_nonneg_left hle hτ.le
  rwa [mul_div_cancel₀ _ hτ.ne'] at this

/-- When $\sigma_c \leq \tau$, per-component clipping leaves column $c$ of $A$ and $B$ unchanged. -/
theorem spectralClip_col_eq_of_le (A : Matrix (Fin d_in) (Fin r) ℝ)
    (B : Matrix (Fin d_out) (Fin r) ℝ) {τ : ℝ} (hτ : 0 < τ) {c : Fin r}
    (hc : colSigma A B c ≤ τ) :
    (∀ i, clipFactorA A B τ i c = A i c) ∧ (∀ j, clipFactorB A B τ j c = B j c) := by
  have hs : clipScale A B τ c = 1 :=
    max_eq_left ((div_le_one hτ).mpr hc)
  simp [hs]

/-- When $\sigma_c \geq \tau > 0$, per-component clipping saturates the threshold:
$\|\tilde{A}_{:, c}\|_2 \cdot \|\tilde{B}_{:, c}\|_2 = \tau$. -/
theorem colSigma_spectralClip_eq_tau_of_ge (A : Matrix (Fin d_in) (Fin r) ℝ)
    (B : Matrix (Fin d_out) (Fin r) ℝ) {τ : ℝ} (hτ : 0 < τ) {c : Fin r}
    (hc : τ ≤ colSigma A B c) :
    colSigma (clipFactorA A B τ) (clipFactorB A B τ) c = τ := by
  have hσ : 0 < colSigma A B c := lt_of_lt_of_le hτ hc
  have hs : clipScale A B τ c = colSigma A B c / τ :=
    max_eq_right ((one_le_div hτ).mpr hc)
  rw [colSigma_spectralClip_eq, hs, div_div_eq_mul_div, mul_div_cancel_left₀ τ hσ.ne']

end SpectralClip

/-! ### 5. Clamped Forward Pass and Attention Q/K Coupling (Section 3.8 & Appendix A.1) -/

section ClampedAndQK

variable {N d_in d_out r : ℕ}

/-- Entrywise clamping $\mathrm{clamp}(\delta, -c, c)_{ij} = \max(-c, \min(c, \delta_{ij}))$
(Algorithm 4 Line 10). -/
def entrywiseClamp {m n : Type*} (M : Matrix m n ℝ) (c : ℝ) : Matrix m n ℝ :=
  Matrix.of fun i j ↦ max (-c) (min c (M i j))

@[simp]
lemma entrywiseClamp_apply {m n : Type*} (M : Matrix m n ℝ) (c : ℝ) (i : m) (j : n) :
    entrywiseClamp M c i j = max (-c) (min c (M i j)) := rfl

/-- For $c \geq 0$, every entry of `entrywiseClamp M c` has absolute value at most $c$. -/
theorem abs_entrywiseClamp_le {m n : Type*} (M : Matrix m n ℝ) {c : ℝ} (hc : 0 ≤ c)
    (i : m) (j : n) :
    |entrywiseClamp M c i j| ≤ c := by
  rw [entrywiseClamp_apply, abs_le]
  refine ⟨le_max_left (-c) _, max_le (by linarith) (min_le_left c (M i j))⟩

/-- Complete `VPSLinear.forward` computation with spectral clipping and optional entrywise clamping
(Appendix A.1, Algorithm 4). -/
def vpsLinearForwardFull (W : Matrix (Fin d_out) (Fin d_in) ℝ)
    (U : Matrix (Fin d_in) (Fin r) ℝ) (V : Matrix (Fin d_out) (Fin r) ℝ)
    (γ τ : ℝ) (clamp : Option ℝ) (X : Matrix (Fin N) (Fin d_in) ℝ) :
    Matrix (Fin N) (Fin d_out) ℝ :=
  let yBase := baseForwardBatch W X
  let A := clipFactorA (factorA W V) (factorB W U) τ
  let B := clipFactorB (factorA W V) (factorB W U) τ
  let δ := vpsPerturbationBatch A B X
  let δClamped := match clamp with
    | some c => entrywiseClamp δ c
    | none => δ
  yBase + γ • δClamped

lemma vpsLinearForwardFull_def (W : Matrix (Fin d_out) (Fin d_in) ℝ)
    (U : Matrix (Fin d_in) (Fin r) ℝ) (V : Matrix (Fin d_out) (Fin r) ℝ)
    (γ τ : ℝ) (clamp : Option ℝ) (X : Matrix (Fin N) (Fin d_in) ℝ) :
    vpsLinearForwardFull W U V γ τ clamp X =
      baseForwardBatch W X +
        γ • (match clamp with
          | some c =>
              entrywiseClamp
                (vpsPerturbationBatch (clipFactorA (factorA W V) (factorB W U) τ)
                  (clipFactorB (factorA W V) (factorB W U) τ) X) c
          | none =>
              vpsPerturbationBatch (clipFactorA (factorA W V) (factorB W U) τ)
                (clipFactorB (factorA W V) (factorB W U) τ) X) := rfl

@[simp]
lemma vpsLinearForwardFull_none (W : Matrix (Fin d_out) (Fin d_in) ℝ)
    (U : Matrix (Fin d_in) (Fin r) ℝ) (V : Matrix (Fin d_out) (Fin r) ℝ)
    (γ τ : ℝ) (X : Matrix (Fin N) (Fin d_in) ℝ) :
    vpsLinearForwardFull W U V γ τ none X =
      vpsForwardBatch W (clipFactorA (factorA W V) (factorB W U) τ)
        (clipFactorB (factorA W V) (factorB W U) τ) γ X := rfl

/-- Symmetric peer pairing between Query ($W_Q$) and Key ($W_K$) VPS projection layers in
self-attention (Section 3.8, Equation 23). -/
@[ext]
structure QKCoupledPair (d_model d_k r : ℕ) where
  /-- Frozen Query projection weight matrix $W_Q \in \mathbb{R}^{d_k \times d_{\mathrm{model}}}$. -/
  W_Q : Matrix (Fin d_k) (Fin d_model) ℝ
  /-- Frozen Key projection weight matrix $W_K \in \mathbb{R}^{d_k \times d_{\mathrm{model}}}$. -/
  W_K : Matrix (Fin d_k) (Fin d_model) ℝ
  /-- Coordinated shared input selector $U \in \mathbb{R}^{d_{\mathrm{model}} \times r}$. -/
  sharedU : Matrix (Fin d_model) (Fin r) ℝ
  /-- Coordinated shared output selector $V \in \mathbb{R}^{d_k \times r}$. -/
  sharedV : Matrix (Fin d_k) (Fin r) ℝ

/-- Swapping the roles of $W_Q$ and $W_K$ in a coupled Q/K pair (Equation 23:
$\mathrm{VPS}_{W_Q}.\mathrm{peer} = \mathrm{VPS}_{W_K}$ and
$\mathrm{VPS}_{W_K}.\mathrm{peer} = \mathrm{VPS}_{W_Q}$). -/
def QKCoupledPair.peer {d_model d_k r : ℕ}
    (P : QKCoupledPair d_model d_k r) : QKCoupledPair d_model d_k r where
  W_Q := P.W_K
  W_K := P.W_Q
  sharedU := P.sharedU
  sharedV := P.sharedV

/-- The peer coupling relation between $W_Q$ and $W_K$ is involutive (Equation 23). -/
@[simp]
theorem QKCoupledPair.peer_peer {d_model d_k r : ℕ} (P : QKCoupledPair d_model d_k r) :
    P.peer.peer = P := rfl

end ClampedAndQK

end

end Papers.arxiv_2602_19169
