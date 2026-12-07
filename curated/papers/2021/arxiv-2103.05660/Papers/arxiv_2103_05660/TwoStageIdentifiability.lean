module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xing Qiu, Tao Xu, Babak Soltanalizadeh,
   Hulin Wu, "Identifiability Analysis of Linear Ordinary Differential Equation Systems with a
   Single Trajectory", arXiv:2103.05660v1, https://arxiv.org/abs/2103.05660v1. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2103_05660.Basic
public import Papers.arxiv_2103_05660.RealJordan
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Functional Two-Stage Identifiability and Perturbation Stability

Formalization of Stanhope's discrete condition-number identity, pairwise $L^2$-inner product and
trajectory Gram matrices, the Gram-invertibility characterization of linear independence and
single-trajectory identifiability, exact recovery by functional two-stage estimation, and
$L^2$-perturbation stability (together with a smooth $2 \times 2$ counterexample to unthresholded
global Lipschitz constants) from Sections 3.3.1–3.3.2 and Supplementary Section S4 of Qiu, Xu,
Soltanalizadeh, and Wu, *Identifiability Analysis of Linear Ordinary Differential Equation
Systems with a Single Trajectory* (`arXiv:2103.05660v1`).

## Main declarations

- `frobeniusNorm`, `frobeniusCondNum`, `exp_smul_eq_sampleMatrix_mul_inv`: Frobenius matrix norm,
  condition number $\kappa(M) = \|M\|_F \|M^{-1}\|_F$, and discrete shift identity
  $e^{\Delta t A} = Y_2 Y_1^{-1}$.
- `l2InnerMatrix`, `gramTrajectoryMatrix`, `dotProduct_gramTrajectoryMatrix_mulVec`,
  `gramTrajectoryMatrix_posSemidef`, `not_isUnit_gramTrajectoryMatrix_iff`: pairwise $L^2$-inner
  product and symmetric positive semidefinite Gram matrices, quadratic form, and singularity.
- `linearIndependent_domRestrict_iff_isUnit_gramTrajectoryMatrix`,
  `linearIndependent_domRestrict_mulVec_iff`: linear independence on $[0, T]$ via Gram
  invertibility and preservation under invertible mixing.
- `isIdentifiableAt_iff_isUnit_gramTrajectoryMatrix`: general single-trajectory identifiability
  criterion `IsIdentifiableAt A x₀ T ↔ IsUnit (gramTrajectoryMatrix T (odeTrajectory A x₀))`.
- `eq_l2InnerMatrix_mul_gramTrajectoryMatrix_inv`, `ode_eq_iff_eq_l2InnerMatrix_mul_inv`: exact
  two-stage recovery $A = \Sigma_{D\mathbf{x},\mathbf{x}} \Sigma_{\mathbf{x}\mathbf{x}}^{-1}$.
- `vecL2Norm`, `frobeniusNorm_gramTrajectoryMatrix_sub_le`, `frobeniusNorm_l2InnerMatrix_sub_le`,
  `frobeniusNorm_twoStage_sub_le_global`, `exists_local_lipschitz_twoStage`: vector $L^2$ norm,
  inner-product perturbation bounds, explicit global bound, and sharp local Lipschitz stability.
- `rotMatTwo`, `rotInitTwo`, `rotPerturbedTraj`, `exists_twoStage_unbounded_ratio`: smooth
  $2 \times 2$ counterexample to unthresholded global Lipschitz constants.

## Source correspondence

Formalizes `arXiv:2103.05660v1`:
- Section 3.3.1 (Eq. (25)): `frobeniusNorm`, `frobeniusCondNum`,
  `exp_smul_eq_sampleMatrix_mul_inv`.
- Section 3.3.2 (Definition 3.1, Eq. (26)):
  `l2InnerMatrix`, `gramTrajectoryMatrix`, `dotProduct_gramTrajectoryMatrix_mulVec`,
  `gramTrajectoryMatrix_posSemidef`, `not_isUnit_gramTrajectoryMatrix_iff`.
- Supplementary Section S4 (Lemma S1, Corollary S2):
  `linearIndependent_domRestrict_iff_isUnit_gramTrajectoryMatrix`,
  `linearIndependent_domRestrict_mulVec_iff`.
- Section 3.3.2 & Supplementary Section S4 (Theorem 3.2):
  `isIdentifiableAt_iff_isUnit_gramTrajectoryMatrix`.
- Section 3.3.2 & Supplementary Section S4 (Theorem 3.3, Eq. (30)):
  `l2InnerMatrix_deriv_odeTrajectory`, `eq_l2InnerMatrix_mul_gramTrajectoryMatrix_inv`,
  `ode_eq_iff_eq_l2InnerMatrix_mul_inv`, `eq_iff_eq_l2InnerMatrix_mul_inv`.
- Section 3.3.2 & Supplementary Section S4 (Theorem 3.4, Eq. (31), Eqs. (S.16)–(S.17)):
  `vecL2Norm`, `frobeniusNorm_gramTrajectoryMatrix_sub_le`, `frobeniusNorm_l2InnerMatrix_sub_le`,
  `frobeniusNorm_twoStage_sub_le_global`, `exists_local_lipschitz_twoStage`, and
  `exists_twoStage_unbounded_ratio`.

## Formalization Notes

- In `arXiv:2103.05660v1`, Theorem 3.4 (Eq. (31)) states $\|\hat{A} - A\|_F \le C \delta$ with $C$
  depending only on $\|\hat{\mathbf{x}}\|_{L^2}$, $\|D\hat{\mathbf{x}}\|_{L^2}$, and
  $\kappa(\Sigma_{\mathbf{x}\mathbf{x}})$ without a smallness threshold $\delta \le \delta_0$ or
  control of $\|\Sigma_{\hat{\mathbf{x}}\hat{\mathbf{x}}}^{-1}\|_F$. The smooth family
  `rotPerturbedTraj` makes $\|\hat{A}_\varepsilon - A\|_F / \delta_\varepsilon$ unbounded as
  $\varepsilon \to 0^+$ while $\|\hat{\mathbf{x}}_\varepsilon\|_{L^2}$,
  $\|D\hat{\mathbf{x}}_\varepsilon\|_{L^2}$, and $\delta_\varepsilon$ remain bounded. Sharp
  local and global bounds are proved in `exists_local_lipschitz_twoStage` and
  `frobeniusNorm_twoStage_sub_le_global`.
-/

public section

noncomputable section

namespace Papers.arxiv_2103_05660

open Matrix MeasureTheory
open scoped Matrix Matrix.Norms.Frobenius

/-! ### 1. Frobenius norm, Stanhope's condition number, and discrete shift identity -/

section FrobeniusAndStanhope

/-- The Frobenius norm $\|M\|_F = \sqrt{\sum_{i,j} M_{ij}^2}$ of a real matrix. -/
def frobeniusNorm {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) : ℝ :=
  Real.sqrt (∑ i : Fin m, ∑ j : Fin n, (M i j) ^ 2)

/-- Definitional unfolding of `frobeniusNorm`. -/
theorem frobeniusNorm_def {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) :
    frobeniusNorm M = Real.sqrt (∑ i : Fin m, ∑ j : Fin n, (M i j) ^ 2) := by rfl

/-- `frobeniusNorm` coincides with Mathlib's scoped Frobenius matrix norm. -/
theorem frobeniusNorm_eq_norm {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) :
    frobeniusNorm M = @Norm.norm _ Matrix.frobeniusNormedAddCommGroup.toNorm M := by
  change Real.sqrt (∑ i : Fin m, ∑ j : Fin n, (M i j) ^ 2) = ‖M‖
  rw [Matrix.frobenius_norm_def, Real.sqrt_eq_rpow]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Real.rpow_two, Real.norm_eq_abs, sq_abs]

/-- The Frobenius norm is nonnegative. -/
theorem frobeniusNorm_nonneg {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) : 0 ≤ frobeniusNorm M :=
  Real.sqrt_nonneg _

/-- The squared Frobenius norm equals the sum of squared entries. -/
theorem frobeniusNorm_sq {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) :
    (frobeniusNorm M) ^ 2 = ∑ i : Fin m, ∑ j : Fin n, (M i j) ^ 2 := by
  rw [frobeniusNorm_def]
  exact Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- The squared Frobenius norm equals $\mathrm{tr}(M^\top M)$. -/
theorem frobeniusNorm_sq_eq_trace {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) :
    (frobeniusNorm M) ^ 2 = (Mᵀ * M).trace := by
  rw [frobeniusNorm_sq, Matrix.trace, Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ ↦ by simp [Matrix.diag_apply, Matrix.mul_apply, sq]

/-- The squared Frobenius norm equals $\mathrm{tr}(M M^\top)$. -/
theorem frobeniusNorm_sq_eq_trace_mul_transpose {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) :
    (frobeniusNorm M) ^ 2 = (M * Mᵀ).trace := by
  rw [frobeniusNorm_sq, Matrix.trace]
  exact Finset.sum_congr rfl fun i _ ↦ by simp [Matrix.diag_apply, Matrix.mul_apply, sq]

@[simp] theorem frobeniusNorm_zero {m n : ℕ} :
    frobeniusNorm (0 : Matrix (Fin m) (Fin n) ℝ) = 0 := by simp [frobeniusNorm_eq_norm]

@[simp] theorem frobeniusNorm_neg {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) :
    frobeniusNorm (-M) = frobeniusNorm M := by simp [frobeniusNorm_eq_norm]

/-- Triangle inequality for the Frobenius norm. -/
theorem frobeniusNorm_add_le {m n : ℕ} (M N : Matrix (Fin m) (Fin n) ℝ) :
    frobeniusNorm (M + N) ≤ frobeniusNorm M + frobeniusNorm N := by
  simpa only [frobeniusNorm_eq_norm] using norm_add_le M N

/-- Triangle inequality for matrix subtraction in the Frobenius norm. -/
theorem frobeniusNorm_sub_le {m n : ℕ} (M N : Matrix (Fin m) (Fin n) ℝ) :
    frobeniusNorm (M - N) ≤ frobeniusNorm M + frobeniusNorm N := by
  simpa only [frobeniusNorm_eq_norm] using norm_sub_le M N

/-- Symmetry of Frobenius distance. -/
theorem frobeniusNorm_sub_comm {m n : ℕ} (M N : Matrix (Fin m) (Fin n) ℝ) :
    frobeniusNorm (M - N) = frobeniusNorm (N - M) := by
  simpa only [frobeniusNorm_eq_norm] using norm_sub_rev M N

@[simp] theorem frobeniusNorm_smul {m n : ℕ} (c : ℝ) (M : Matrix (Fin m) (Fin n) ℝ) :
    frobeniusNorm (c • M) = |c| * frobeniusNorm M := by
  simpa only [frobeniusNorm_eq_norm, Real.norm_eq_abs] using norm_smul c M

/-- Submultiplicativity of the Frobenius norm. -/
theorem frobeniusNorm_mul_le {l m n : ℕ} (M : Matrix (Fin l) (Fin m) ℝ)
    (N : Matrix (Fin m) (Fin n) ℝ) :
    frobeniusNorm (M * N) ≤ frobeniusNorm M * frobeniusNorm N := by
  simpa only [frobeniusNorm_eq_norm] using Matrix.frobenius_norm_mul M N

@[simp] theorem frobeniusNorm_transpose {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) :
    frobeniusNorm Mᵀ = frobeniusNorm M := by
  simpa only [frobeniusNorm_eq_norm] using Matrix.frobenius_norm_transpose M

@[simp] theorem frobeniusNorm_eq_zero_iff {m n : ℕ} {M : Matrix (Fin m) (Fin n) ℝ} :
    frobeniusNorm M = 0 ↔ M = 0 := by
  simpa only [frobeniusNorm_eq_norm] using norm_eq_zero (a := M)

/-- Every nonzero matrix has strictly positive Frobenius norm. -/
theorem frobeniusNorm_pos_of_ne_zero {m n : ℕ} {M : Matrix (Fin m) (Fin n) ℝ} (hM : M ≠ 0) :
    0 < frobeniusNorm M :=
  lt_of_le_of_ne (frobeniusNorm_nonneg M) (fun h ↦ hM (frobeniusNorm_eq_zero_iff.mp h.symm))

/-- Every entry magnitude is bounded above by the Frobenius norm. -/
theorem abs_apply_le_frobeniusNorm {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ)
    (i : Fin m) (j : Fin n) : |M i j| ≤ frobeniusNorm M := by
  simpa only [frobeniusNorm_eq_norm, Real.norm_eq_abs] using
    Matrix.norm_apply_le_frobenius_norm M i j

/-- Stanhope's Frobenius condition number $\kappa(M) = \|M\|_F \|M^{-1}\|_F$. -/
def frobeniusCondNum {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ) : ℝ :=
  frobeniusNorm M * frobeniusNorm M⁻¹

/-- Definitional unfolding of `frobeniusCondNum`. -/
theorem frobeniusCondNum_def {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ) :
    frobeniusCondNum M = frobeniusNorm M * frobeniusNorm M⁻¹ := by rfl

/-- The Frobenius condition number is nonnegative. -/
theorem frobeniusCondNum_nonneg {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ) :
    0 ≤ frobeniusCondNum M := mul_nonneg (frobeniusNorm_nonneg M) (frobeniusNorm_nonneg M⁻¹)

/-- Left multiplication of the first-$d$-step sample matrix by $e^{\Delta t A}$ yields the
one-step shifted sample matrix. -/
theorem exp_smul_mul_sampleMatrix {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) (x₀ : Fin d → ℝ)
    (Δt : ℝ) :
    let Y₁ : Matrix (Fin d) (Fin d) ℝ :=
      Matrix.of fun i (j : Fin d) ↦ odeTrajectory A x₀ ((j.1 : ℝ) * Δt) i
    let Y₂ : Matrix (Fin d) (Fin d) ℝ :=
      Matrix.of fun i (j : Fin d) ↦ odeTrajectory A x₀ (((j.1 + 1 : ℕ) : ℝ) * Δt) i
    NormedSpace.exp (Δt • A) * Y₁ = Y₂ := by
  intro Y₁ Y₂; ext i j
  have hcol : (NormedSpace.exp (Δt • A) * Y₁) i j =
      (NormedSpace.exp (Δt • A) *ᵥ odeTrajectory A x₀ ((j.1 : ℝ) * Δt)) i := by
    simp [Matrix.mul_apply, mulVec, dotProduct, Y₁]
  rw [hcol, ← odeTrajectory_def, ← odeTrajectory_add_time]
  have ht : (j.1 : ℝ) * Δt + Δt = ((j.1 + 1 : ℕ) : ℝ) * Δt := by push_cast; ring
  simp [Y₂, ht]

/-- Exact discrete shift identity $e^{\Delta t A} = Y_2 Y_1^{-1}$ when the sample matrix $Y_1$
evaluated at $0, \Delta t, \dots, (d - 1)\Delta t$ is invertible. -/
theorem exp_smul_eq_sampleMatrix_mul_inv {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) (x₀ : Fin d → ℝ)
    (Δt : ℝ)
    (hY₁ : IsUnit (Matrix.of fun i (j : Fin d) ↦ odeTrajectory A x₀ ((j.1 : ℝ) * Δt) i)) :
    let Y₁ : Matrix (Fin d) (Fin d) ℝ :=
      Matrix.of fun i (j : Fin d) ↦ odeTrajectory A x₀ ((j.1 : ℝ) * Δt) i
    let Y₂ : Matrix (Fin d) (Fin d) ℝ :=
      Matrix.of fun i (j : Fin d) ↦ odeTrajectory A x₀ (((j.1 + 1 : ℕ) : ℝ) * Δt) i
    NormedSpace.exp (Δt • A) = Y₂ * Y₁⁻¹ := by
  intro Y₁ Y₂
  calc
    NormedSpace.exp (Δt • A) = NormedSpace.exp (Δt • A) * (Y₁ * Y₁⁻¹) := by
      rw [Matrix.mul_nonsing_inv Y₁ ((isUnit_iff_isUnit_det Y₁).mp hY₁), Matrix.mul_one]
    _ = (NormedSpace.exp (Δt • A) * Y₁) * Y₁⁻¹ := by rw [Matrix.mul_assoc]
    _ = Y₂ * Y₁⁻¹ := by rw [exp_smul_mul_sampleMatrix]

end FrobeniusAndStanhope

/-! ### 2. Pairwise $L^2$-inner product matrix and trajectory Gram matrix -/

section L2InnerAndGram

private lemma continuous_mulVec_const {m d : ℕ} (C : Matrix (Fin m) (Fin d) ℝ)
    {x : ℝ → Fin d → ℝ} (hx : Continuous x) : Continuous (fun t ↦ C *ᵥ x t) :=
  continuous_pi fun _ ↦ continuous_finsetSum Finset.univ fun j _ ↦
    continuous_const.mul ((continuous_apply j).comp hx)

/-- Pairwise $L^2$-inner product matrix on $[0, T]$ with $(i, j)$-entry
$\int_0^T x_i(t) y_j(t)\,dt$. -/
def l2InnerMatrix {d d' : ℕ} (T : ℝ) (x : ℝ → Fin d → ℝ) (y : ℝ → Fin d' → ℝ) :
    Matrix (Fin d) (Fin d') ℝ :=
  Matrix.of fun i j ↦ ∫ t in (0 : ℝ)..T, x t i * y t j

/-- Definitional unfolding of `l2InnerMatrix`. -/
theorem l2InnerMatrix_def {d d' : ℕ} (T : ℝ) (x : ℝ → Fin d → ℝ) (y : ℝ → Fin d' → ℝ) :
    l2InnerMatrix T x y = Matrix.of fun i j ↦ ∫ t in (0 : ℝ)..T, x t i * y t j := by rfl

/-- Entrywise evaluation of `l2InnerMatrix`. -/
@[simp, grind =]
theorem l2InnerMatrix_apply {d d' : ℕ} (T : ℝ) (x : ℝ → Fin d → ℝ) (y : ℝ → Fin d' → ℝ)
    (i : Fin d) (j : Fin d') :
    l2InnerMatrix T x y i j = ∫ t in (0 : ℝ)..T, x t i * y t j := by rfl

/-- Transposing `l2InnerMatrix T x y` swaps the arguments `x` and `y`. -/
theorem l2InnerMatrix_transpose {d d' : ℕ} (T : ℝ) (x : ℝ → Fin d → ℝ) (y : ℝ → Fin d' → ℝ) :
    (l2InnerMatrix T x y)ᵀ = l2InnerMatrix T y x := by
  ext i j; simp [l2InnerMatrix_apply, mul_comm]

private lemma intervalIntegrable_mul_coord {d d' : ℕ} {T : ℝ} {x : ℝ → Fin d → ℝ}
    {y : ℝ → Fin d' → ℝ} (hx : Continuous x) (hy : Continuous y) (i : Fin d) (j : Fin d') :
    IntervalIntegrable (fun t ↦ x t i * y t j) volume 0 T :=
  (((continuous_apply i).comp hx).mul ((continuous_apply j).comp hy)).intervalIntegrable 0 T

/-- Additivity of `l2InnerMatrix` in its left argument. -/
theorem l2InnerMatrix_add_left {d d' : ℕ} {T : ℝ} {x₁ x₂ : ℝ → Fin d → ℝ} {y : ℝ → Fin d' → ℝ}
    (hx₁ : Continuous x₁) (hx₂ : Continuous x₂) (hy : Continuous y) :
    l2InnerMatrix T (x₁ + x₂) y = l2InnerMatrix T x₁ y + l2InnerMatrix T x₂ y := by
  ext i j; simp only [l2InnerMatrix_apply, Matrix.add_apply, Pi.add_apply, add_mul]
  exact intervalIntegral.integral_add
    (intervalIntegrable_mul_coord hx₁ hy i j) (intervalIntegrable_mul_coord hx₂ hy i j)

/-- Additivity of `l2InnerMatrix` in its right argument. -/
theorem l2InnerMatrix_add_right {d d' : ℕ} {T : ℝ} {x : ℝ → Fin d → ℝ} {y₁ y₂ : ℝ → Fin d' → ℝ}
    (hx : Continuous x) (hy₁ : Continuous y₁) (hy₂ : Continuous y₂) :
    l2InnerMatrix T x (y₁ + y₂) = l2InnerMatrix T x y₁ + l2InnerMatrix T x y₂ := by
  ext i j; simp only [l2InnerMatrix_apply, Matrix.add_apply, Pi.add_apply, mul_add]
  exact intervalIntegral.integral_add
    (intervalIntegrable_mul_coord hx hy₁ i j) (intervalIntegrable_mul_coord hx hy₂ i j)

/-- Subtraction in the left argument of `l2InnerMatrix`. -/
theorem l2InnerMatrix_sub_left {d d' : ℕ} {T : ℝ} {x₁ x₂ : ℝ → Fin d → ℝ} {y : ℝ → Fin d' → ℝ}
    (hx₁ : Continuous x₁) (hx₂ : Continuous x₂) (hy : Continuous y) :
    l2InnerMatrix T (x₁ - x₂) y = l2InnerMatrix T x₁ y - l2InnerMatrix T x₂ y := by
  ext i j; simp only [l2InnerMatrix_apply, Matrix.sub_apply, Pi.sub_apply, sub_mul]
  exact intervalIntegral.integral_sub
    (intervalIntegrable_mul_coord hx₁ hy i j) (intervalIntegrable_mul_coord hx₂ hy i j)

/-- Subtraction in the right argument of `l2InnerMatrix`. -/
theorem l2InnerMatrix_sub_right {d d' : ℕ} {T : ℝ} {x : ℝ → Fin d → ℝ} {y₁ y₂ : ℝ → Fin d' → ℝ}
    (hx : Continuous x) (hy₁ : Continuous y₁) (hy₂ : Continuous y₂) :
    l2InnerMatrix T x (y₁ - y₂) = l2InnerMatrix T x y₁ - l2InnerMatrix T x y₂ := by
  ext i j; simp only [l2InnerMatrix_apply, Matrix.sub_apply, Pi.sub_apply, mul_sub]
  exact intervalIntegral.integral_sub
    (intervalIntegrable_mul_coord hx hy₁ i j) (intervalIntegrable_mul_coord hx hy₂ i j)

/-- Left matrix linearity: $\langle C\mathbf{x}, \mathbf{y} \rangle =
C \langle \mathbf{x}, \mathbf{y} \rangle$. -/
theorem l2InnerMatrix_mulVec_left {m d d' : ℕ} {T : ℝ} {x : ℝ → Fin d → ℝ} {y : ℝ → Fin d' → ℝ}
    (hx : Continuous x) (hy : Continuous y) (C : Matrix (Fin m) (Fin d) ℝ) :
    l2InnerMatrix T (fun t ↦ C *ᵥ x t) y = C * l2InnerMatrix T x y := by
  ext i j; simp only [l2InnerMatrix_apply, Matrix.mul_apply, mulVec, dotProduct, Finset.sum_mul]
  rw [intervalIntegral.integral_finsetSum fun k _ ↦ by
    simpa [mul_assoc] using (intervalIntegrable_mul_coord hx hy k j).const_mul (C i k)]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp [mul_assoc, intervalIntegral.integral_const_mul]

/-- Right matrix linearity: $\langle \mathbf{x}, D\mathbf{y} \rangle =
\langle \mathbf{x}, \mathbf{y} \rangle D^\top$. -/
theorem l2InnerMatrix_mulVec_right {m d d' : ℕ} {T : ℝ} {x : ℝ → Fin d → ℝ} {y : ℝ → Fin d' → ℝ}
    (hx : Continuous x) (hy : Continuous y) (D : Matrix (Fin m) (Fin d') ℝ) :
    l2InnerMatrix T x (fun t ↦ D *ᵥ y t) = l2InnerMatrix T x y * Dᵀ := by
  have hT := congrArg Matrix.transpose (l2InnerMatrix_mulVec_left (T := T) hy hx D)
  simpa only [l2InnerMatrix_transpose, Matrix.transpose_mul] using hT

/-- Pairwise $L^2$-Gram matrix $\Sigma_{\mathbf{x}\mathbf{x}} =
\langle \mathbf{x}, \mathbf{x} \rangle$ on $[0, T]$. -/
def gramTrajectoryMatrix {d : ℕ} (T : ℝ) (x : ℝ → Fin d → ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  l2InnerMatrix T x x

/-- Definitional unfolding of `gramTrajectoryMatrix`. -/
theorem gramTrajectoryMatrix_def {d : ℕ} (T : ℝ) (x : ℝ → Fin d → ℝ) :
    gramTrajectoryMatrix T x = l2InnerMatrix T x x := by rfl

/-- Entrywise evaluation of `gramTrajectoryMatrix`. -/
@[simp, grind =]
theorem gramTrajectoryMatrix_apply {d : ℕ} (T : ℝ) (x : ℝ → Fin d → ℝ) (i j : Fin d) :
    gramTrajectoryMatrix T x i j = ∫ t in (0 : ℝ)..T, x t i * x t j := by rfl

/-- Symmetry of `gramTrajectoryMatrix`. -/
@[simp] theorem gramTrajectoryMatrix_transpose {d : ℕ} (T : ℝ) (x : ℝ → Fin d → ℝ) :
    (gramTrajectoryMatrix T x)ᵀ = gramTrajectoryMatrix T x := l2InnerMatrix_transpose T x x

/-- `gramTrajectoryMatrix` is symmetric. -/
theorem gramTrajectoryMatrix_isSymm {d : ℕ} (T : ℝ) (x : ℝ → Fin d → ℝ) :
    (gramTrajectoryMatrix T x).IsSymm := gramTrajectoryMatrix_transpose T x

/-- Congruence of the Gram matrix under linear mixing:
$\Sigma_{C\mathbf{x}, C\mathbf{x}} = C \Sigma_{\mathbf{x}\mathbf{x}} C^\top$. -/
theorem gramTrajectoryMatrix_mulVec {m d : ℕ} {T : ℝ} {x : ℝ → Fin d → ℝ}
    (hx : Continuous x) (C : Matrix (Fin m) (Fin d) ℝ) :
    gramTrajectoryMatrix T (fun t ↦ C *ᵥ x t) = C * gramTrajectoryMatrix T x * Cᵀ := by
  rw [gramTrajectoryMatrix_def, l2InnerMatrix_mulVec_right (continuous_mulVec_const C hx) hx C,
    l2InnerMatrix_mulVec_left hx hx C, gramTrajectoryMatrix_def]

/-- Quadratic form identity $\mathbf{v}^\top \Sigma_{\mathbf{x}\mathbf{x}} \mathbf{v} =
\int_0^T (\mathbf{v} \cdot \mathbf{x}(t))^2\,dt$ for continuous $\mathbf{x}$. -/
theorem dotProduct_gramTrajectoryMatrix_mulVec {d : ℕ} {T : ℝ} {x : ℝ → Fin d → ℝ}
    (hx : Continuous x) (v : Fin d → ℝ) :
    v ⬝ᵥ (gramTrajectoryMatrix T x *ᵥ v) = ∫ t in (0 : ℝ)..T, (v ⬝ᵥ x t) ^ 2 := by
  have hint (i j : Fin d) :
      IntervalIntegrable (fun t ↦ v i * x t i * (v j * x t j)) volume 0 T := by
    have heq : (fun t ↦ v i * x t i * (v j * x t j)) = fun t ↦ (v i * v j) * (x t i * x t j) :=
      funext fun t ↦ by ring
    rw [heq]; exact (intervalIntegrable_mul_coord hx hx i j).const_mul (v i * v j)
  have hsq (t : ℝ) : (v ⬝ᵥ x t) ^ 2 = ∑ i : Fin d, ∑ j : Fin d, v i * x t i * (v j * x t j) := by
    rw [sq, dotProduct, Finset.sum_mul_sum]
  simp_rw [hsq]
  have hint_i (i : Fin d) :
      IntervalIntegrable (fun t ↦ ∑ j : Fin d, v i * x t i * (v j * x t j)) volume 0 T :=
    (continuous_finsetSum Finset.univ fun j _ ↦
      (continuous_const.mul ((continuous_apply i).comp hx)).mul
        (continuous_const.mul ((continuous_apply j).comp hx))).intervalIntegrable 0 T
  rw [intervalIntegral.integral_finsetSum fun i _ ↦ hint_i i]
  simp only [dotProduct, mulVec, gramTrajectoryMatrix_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [intervalIntegral.integral_finsetSum fun j _ ↦ hint i j]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have heq : (fun t ↦ v i * x t i * (v j * x t j)) = fun t ↦ (v i * v j) * (x t i * x t j) :=
    funext fun t ↦ by ring
  rw [heq, intervalIntegral.integral_const_mul]; ring

/-- For continuous $\mathbf{x}$ and $T \ge 0$, `gramTrajectoryMatrix T x` is positive
semidefinite. -/
theorem gramTrajectoryMatrix_posSemidef {d : ℕ} {T : ℝ} {x : ℝ → Fin d → ℝ}
    (hx : Continuous x) (hT : 0 ≤ T) : (gramTrajectoryMatrix T x).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨by simp [Matrix.IsHermitian], fun v ↦ ?_⟩
  simpa [dotProduct_gramTrajectoryMatrix_mulVec hx v] using
    intervalIntegral.integral_nonneg hT fun t _ ↦ sq_nonneg (v ⬝ᵥ x t)

private lemma continuous_nonneg_eq_zero_of_intervalIntegral_eq_zero {T : ℝ} (hT : 0 < T)
    {f : ℝ → ℝ} (hf : Continuous f) (hnn : ∀ t ∈ Set.Icc 0 T, 0 ≤ f t)
    (hint : ∫ t in (0 : ℝ)..T, f t = 0) : ∀ t ∈ Set.Icc 0 T, f t = 0 := by
  intro t₀ ht₀; by_contra hne
  have hpos : 0 < f t₀ := lt_of_le_of_ne (hnn t₀ ht₀) (Ne.symm hne)
  have hnhds : {t : ℝ | f t₀ / 2 < f t} ∈ nhds t₀ :=
    (isOpen_lt continuous_const hf).mem_nhds (show f t₀ / 2 < f t₀ by linarith)
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.mem_nhds_iff.mp hnhds
  let a : ℝ := max 0 (t₀ - r / 2); let b : ℝ := min T (t₀ + r / 2)
  have hab : a < b := by
    simp only [a, b, lt_min_iff, max_lt_iff]
    exact ⟨⟨hT, by linarith [ht₀.2]⟩, ⟨by linarith [ht₀.1], by linarith⟩⟩
  have ha0 : 0 ≤ a := le_max_left 0 _; have hbT : b ≤ T := min_le_left T _
  have hval : ∀ t ∈ Set.Icc a b, f t₀ / 2 ≤ f t := fun t ht ↦ le_of_lt <| hr_sub <| by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    exact ⟨by linarith [le_trans (le_max_right 0 _) ht.1],
      by linarith [le_trans ht.2 (min_le_right T _)]⟩
  have h1 : 0 ≤ ∫ t in (0 : ℝ)..a, f t :=
    intervalIntegral.integral_nonneg ha0 fun t ht ↦ hnn t ⟨ht.1, ht.2.trans (hab.le.trans hbT)⟩
  have h2 : (b - a) * (f t₀ / 2) ≤ ∫ t in a..b, f t :=
    (by rw [intervalIntegral.integral_const, smul_eq_mul] :
      (b - a) * (f t₀ / 2) = ∫ _ in a..b, f t₀ / 2).trans_le <|
      intervalIntegral.integral_mono_on hab.le intervalIntegrable_const
        (hf.intervalIntegrable a b) hval
  have h3 : 0 ≤ ∫ t in b..T, f t :=
    intervalIntegral.integral_nonneg hbT fun t ht ↦ hnn t ⟨ha0.trans (hab.le.trans ht.1), ht.2⟩
  have hsplit : (∫ t in (0 : ℝ)..a, f t) + (∫ t in a..b, f t) + (∫ t in b..T, f t) =
      ∫ t in (0 : ℝ)..T, f t := by
    rw [intervalIntegral.integral_add_adjacent_intervals (hf.intervalIntegrable 0 a)
      (hf.intervalIntegrable a b),
      intervalIntegral.integral_add_adjacent_intervals (hf.intervalIntegrable 0 b)
      (hf.intervalIntegrable b T)]
  linarith [mul_pos (sub_pos.mpr hab) (half_pos hpos)]

/-- On $T > 0$, vanishing of $\mathbf{v}^\top \Sigma_{\mathbf{x}\mathbf{x}} \mathbf{v}$ is
equivalent to $\mathbf{v} \cdot \mathbf{x}(t) = 0$ for all $t \in [0, T]$. -/
theorem dotProduct_gramTrajectoryMatrix_mulVec_eq_zero_iff {d : ℕ} {T : ℝ} {x : ℝ → Fin d → ℝ}
    (hx : Continuous x) (hT : 0 < T) (v : Fin d → ℝ) :
    v ⬝ᵥ (gramTrajectoryMatrix T x *ᵥ v) = 0 ↔ ∀ t ∈ Set.Icc 0 T, v ⬝ᵥ x t = 0 := by
  rw [dotProduct_gramTrajectoryMatrix_mulVec hx v]
  refine ⟨fun hint t ht ↦ ?_, fun hzero ↦ ?_⟩
  · have hcont : Continuous (fun s ↦ (v ⬝ᵥ x s) ^ 2) :=
      (continuous_finsetSum Finset.univ fun i _ ↦
        continuous_const.mul ((continuous_apply i).comp hx)).pow 2
    exact sq_eq_zero_iff.mp
      (continuous_nonneg_eq_zero_of_intervalIntegral_eq_zero hT hcont
        (fun _ _ ↦ sq_nonneg _) hint t ht)
  · refine (intervalIntegral.integral_congr (g := fun _ ↦ (0 : ℝ)) fun t ht ↦ ?_).trans
      intervalIntegral.integral_zero
    rw [Set.uIcc_of_le hT.le] at ht; simp [hzero t ht]

/-- For continuous $\mathbf{x}$ and $T \ge 0$, $\mathbf{v}$ lies in the kernel of
$\Sigma_{\mathbf{x}\mathbf{x}}$ iff
$\mathbf{v}^\top \Sigma_{\mathbf{x}\mathbf{x}} \mathbf{v} = 0$. -/
theorem gramTrajectoryMatrix_mulVec_eq_zero_iff_dotProduct_eq_zero {d : ℕ} {T : ℝ}
    {x : ℝ → Fin d → ℝ} (hx : Continuous x) (hT : 0 ≤ T) (v : Fin d → ℝ) :
    gramTrajectoryMatrix T x *ᵥ v = 0 ↔ v ⬝ᵥ (gramTrajectoryMatrix T x *ᵥ v) = 0 := by
  refine ⟨fun h ↦ by simp [h], fun hq ↦ ?_⟩
  rcases hT.eq_or_lt with rfl | hTpos
  · ext i; simp [mulVec, dotProduct, gramTrajectoryMatrix_apply]
  · have hpt := (dotProduct_gramTrajectoryMatrix_mulVec_eq_zero_iff hx hTpos v).mp hq
    ext i; simp only [mulVec, dotProduct, gramTrajectoryMatrix_apply, Pi.zero_apply]
    have hsum : (∑ j : Fin d, (∫ t in (0 : ℝ)..T, x t i * x t j) * v j) =
        ∫ t in (0 : ℝ)..T, x t i * (v ⬝ᵥ x t) := by
      have hterm (j : Fin d) : (∫ t in (0 : ℝ)..T, x t i * x t j) * v j =
          ∫ t in (0 : ℝ)..T, x t i * (v j * x t j) := by
        rw [mul_comm, ← intervalIntegral.integral_const_mul]
        exact intervalIntegral.integral_congr fun t _ ↦ by ring
      simp_rw [hterm]
      rw [← intervalIntegral.integral_finsetSum fun j _ ↦ by
        have heq : (fun t ↦ x t i * (v j * x t j)) = fun t ↦ v j * (x t i * x t j) :=
          funext fun t ↦ by ring
        rw [heq]; exact (intervalIntegrable_mul_coord hx hx i j).const_mul (v j)]
      exact intervalIntegral.integral_congr fun t _ ↦ by rw [dotProduct, Finset.mul_sum]
    rw [hsum]
    refine (intervalIntegral.integral_congr (g := fun _ ↦ (0 : ℝ)) fun t ht ↦ ?_).trans
      intervalIntegral.integral_zero
    rw [Set.uIcc_of_le hTpos.le] at ht; simp [hpt t ht]

/-- Singularity characterization of `gramTrajectoryMatrix`: for continuous $\mathbf{x}$ and
$T \ge 0$, $\Sigma_{\mathbf{x}\mathbf{x}}$ is singular iff some nonzero $\mathbf{v}$ satisfies
$\mathbf{v}^\top \Sigma_{\mathbf{x}\mathbf{x}} \mathbf{v} = 0$. -/
theorem not_isUnit_gramTrajectoryMatrix_iff {d : ℕ} {T : ℝ} {x : ℝ → Fin d → ℝ}
    (hx : Continuous x) (hT : 0 ≤ T) :
    ¬ IsUnit (gramTrajectoryMatrix T x) ↔
      ∃ v : Fin d → ℝ, v ≠ 0 ∧ v ⬝ᵥ (gramTrajectoryMatrix T x *ᵥ v) = 0 := by
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, not_not,
    ← Matrix.exists_mulVec_eq_zero_iff]
  exact exists_congr fun v ↦
    and_congr_right fun _ ↦ gramTrajectoryMatrix_mulVec_eq_zero_iff_dotProduct_eq_zero hx hT v

end L2InnerAndGram

/-! ### 3. Linear independence, mixing, and single-trajectory identifiability -/

section IdentifiabilityAndGram

/-- Coordinate-function linear independence on $s \subseteq \mathbb{R}$ is equivalent to the
image $\mathbf{x}(s)$ spanning $\mathbb{R}^d$. -/
theorem span_image_eq_top_iff_linearIndependent_domRestrict {d : ℕ} (s : Set ℝ)
    (x : ℝ → Fin d → ℝ) :
    Submodule.span ℝ (x '' s) = ⊤ ↔
      LinearIndependent ℝ (fun i : Fin d ↦ Set.domRestrict s (fun t ↦ x t i)) := by
  rw [Fintype.linearIndependent_iff]
  have hlin : (∀ c : Fin d → ℝ,
        (∑ i : Fin d, c i • Set.domRestrict s (fun t ↦ x t i) = 0) → ∀ i, c i = 0) ↔
      (∀ c : Fin d → ℝ, (∀ t ∈ s, c ⬝ᵥ x t = 0) → c = 0) := by
    refine forall_congr' fun c ↦ ?_
    have heq : (∑ i : Fin d, c i • Set.domRestrict s (fun t ↦ x t i) = 0) ↔
        ∀ t ∈ s, c ⬝ᵥ x t = 0 :=
      ⟨fun h t ht ↦ by
        simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Set.domRestrict, dotProduct]
          using congrFun h ⟨t, ht⟩,
       fun h ↦ funext fun ⟨t, ht⟩ ↦ by
        simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Set.domRestrict, dotProduct]
          using h t ht⟩
    rw [heq, funext_iff]; simp only [Pi.zero_apply]
  rw [hlin]
  refine ⟨fun htop c hc ↦ ?_, fun horth ↦ ?_⟩
  · let φ : (Fin d → ℝ) →ₗ[ℝ] ℝ :=
      { toFun := fun v ↦ c ⬝ᵥ v, map_add' := dotProduct_add c,
        map_smul' := fun r v ↦ by simp [dotProduct_smul] }
    have hker : Submodule.span ℝ (x '' s) ≤ LinearMap.ker φ := Submodule.span_le.mpr <| by
      rintro _ ⟨t, ht, rfl⟩; exact hc t ht
    rw [htop] at hker; ext i
    simpa [φ] using hker (Submodule.mem_top (x := Pi.single i (1 : ℝ)))
  · by_contra hne
    obtain ⟨C, hCompl⟩ := Submodule.exists_isCompl (Submodule.span ℝ (x '' s))
    have hCne : C ≠ ⊥ := fun h0 ↦ hne (by simpa [h0] using hCompl.sup_eq_top)
    obtain ⟨w, hwC, hwne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hCne
    obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin d, w i₀ ≠ 0 := by
      by_contra h; push Not at h; exact hwne (funext h)
    let proj : (Fin d → ℝ) →ₗ[ℝ] C := C.projectionOnto (Submodule.span ℝ (x '' s)) hCompl.symm
    let φ : (Fin d → ℝ) →ₗ[ℝ] ℝ := (LinearMap.proj i₀).comp (C.subtype.comp proj)
    let c : Fin d → ℝ := fun i ↦ φ (Pi.single i 1)
    have hφ_eq (v : Fin d → ℝ) : φ v = c ⬝ᵥ v := by
      have hv : v = ∑ i : Fin d, v i • Pi.single i (1 : ℝ) := by
        ext j; simp [Finset.sum_apply, Pi.single_apply]
      conv_lhs => rw [hv]
      rw [map_sum]; simp [dotProduct, c, mul_comm]
    have hcz : c = 0 := horth c fun t ht ↦ by
      rw [← hφ_eq (x t)]
      simp [φ, proj, Submodule.projectionOnto_apply_of_mem_right hCompl.symm
        (Submodule.subset_span ⟨t, ht, rfl⟩)]
    have hφw : φ w = w i₀ := by
      simp [φ, proj, Submodule.projectionOnto_apply_of_mem_left hCompl.symm hwC]
    exact hi₀ (hφw.symm.trans (by rw [hφ_eq, hcz, zero_dotProduct]))

/-- Continuous functions $x_1, \dots, x_d$ on $[0, T]$ ($T > 0$) are linearly independent if and
only if their pairwise $L^2$-Gram matrix $\Sigma_{\mathbf{x}\mathbf{x}}$ is invertible. -/
theorem linearIndependent_domRestrict_iff_isUnit_gramTrajectoryMatrix {d : ℕ} {T : ℝ}
    {x : ℝ → Fin d → ℝ} (hx : Continuous x) (hT : 0 < T) :
    LinearIndependent ℝ (fun i : Fin d ↦ Set.domRestrict (Set.Icc 0 T) (fun t ↦ x t i)) ↔
      IsUnit (gramTrajectoryMatrix T x) := by
  rw [← not_iff_not, not_isUnit_gramTrajectoryMatrix_iff hx hT.le, Fintype.linearIndependent_iff]
  push Not
  refine ⟨fun ⟨c, hsum, i₀, hi₀⟩ ↦ ⟨c, fun h0 ↦ hi₀ (congrFun h0 i₀), ?_⟩,
    fun ⟨c, hcne, hq⟩ ↦ ?_⟩
  · rw [dotProduct_gramTrajectoryMatrix_mulVec_eq_zero_iff hx hT c]
    intro t ht
    simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Set.domRestrict, dotProduct]
      using congrFun hsum ⟨t, ht⟩
  · have hpt := (dotProduct_gramTrajectoryMatrix_mulVec_eq_zero_iff hx hT c).mp hq
    obtain ⟨i₀, hi₀⟩ : ∃ i : Fin d, c i ≠ 0 := by
      by_contra h; push Not at h; exact hcne (funext h)
    refine ⟨c, funext fun ⟨t, ht⟩ ↦ ?_, i₀, hi₀⟩
    simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Set.domRestrict, dotProduct]
      using hpt t ht

/-- A linear combination $C \bm{\xi}(t)$ of linearly independent continuous functions on $[0, T]$
($T > 0$) is linearly independent if and only if $C$ is invertible. -/
theorem linearIndependent_domRestrict_mulVec_iff {d : ℕ} {T : ℝ} {ξ : ℝ → Fin d → ℝ}
    (hξ_cont : Continuous ξ) (hT : 0 < T)
    (hξ_indep :
      LinearIndependent ℝ (fun i : Fin d ↦ Set.domRestrict (Set.Icc 0 T) (fun t ↦ ξ t i)))
    (C : Matrix (Fin d) (Fin d) ℝ) :
    LinearIndependent ℝ (fun i : Fin d ↦ Set.domRestrict (Set.Icc 0 T) (fun t ↦ (C *ᵥ ξ t) i)) ↔
      IsUnit C := by
  rw [linearIndependent_domRestrict_iff_isUnit_gramTrajectoryMatrix
    (continuous_mulVec_const C hξ_cont) hT, gramTrajectoryMatrix_mulVec hξ_cont C]
  have hG : IsUnit (gramTrajectoryMatrix T ξ) :=
    (linearIndependent_domRestrict_iff_isUnit_gramTrajectoryMatrix hξ_cont hT).mp hξ_indep
  rw [Matrix.isUnit_iff_isUnit_det, Matrix.isUnit_iff_isUnit_det, Matrix.det_mul, Matrix.det_mul,
    Matrix.det_transpose, isUnit_iff_ne_zero, isUnit_iff_ne_zero]
  have hdetG : (gramTrajectoryMatrix T ξ).det ≠ 0 :=
    isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det _).mp hG)
  exact ⟨fun h hC0 ↦ h (by simp [hC0]), fun hCne ↦ mul_ne_zero (mul_ne_zero hCne hdetG) hCne⟩

/-- Over any positive horizon $T > 0$, a homogeneous linear ODE system $(A, \mathbf{x}_0)$ is
identifiable at $\mathbf{x}_0$ if and only if its trajectory Gram matrix
$\Sigma_{\mathbf{x}\mathbf{x}}$ is invertible. -/
theorem isIdentifiableAt_iff_isUnit_gramTrajectoryMatrix {d : ℕ}
    {A : Matrix (Fin d) (Fin d) ℝ} {x₀ : Fin d → ℝ} {T : ℝ} (hT : 0 < T) :
    IsIdentifiableAt A x₀ T ↔ IsUnit (gramTrajectoryMatrix T (odeTrajectory A x₀)) := by
  rw [isIdentifiableAt_iff_span_odeTrajectory_Icc_eq_top hT,
    span_image_eq_top_iff_linearIndependent_domRestrict,
    linearIndependent_domRestrict_iff_isUnit_gramTrajectoryMatrix
      (continuous_odeTrajectory A x₀) hT]

end IdentifiabilityAndGram

/-! ### 4. Exact functional two-stage recovery -/

section ExactTwoStage

/-- For any linear ODE trajectory $\mathbf{x}(t) = e^{tA}\mathbf{x}_0$,
$\langle A\mathbf{x}, \mathbf{x} \rangle = A \Sigma_{\mathbf{x}\mathbf{x}}$. -/
theorem l2InnerMatrix_mulVec_odeTrajectory {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    (x₀ : Fin d → ℝ) (T : ℝ) :
    l2InnerMatrix T (fun t ↦ A *ᵥ odeTrajectory A x₀ t) (odeTrajectory A x₀) =
      A * gramTrajectoryMatrix T (odeTrajectory A x₀) :=
  l2InnerMatrix_mulVec_left (continuous_odeTrajectory A x₀) (continuous_odeTrajectory A x₀) A

/-- For any linear ODE trajectory $\mathbf{x}(t) = e^{tA}\mathbf{x}_0$,
$\langle D\mathbf{x}, \mathbf{x} \rangle = A \Sigma_{\mathbf{x}\mathbf{x}}$. -/
theorem l2InnerMatrix_deriv_odeTrajectory {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    (x₀ : Fin d → ℝ) (T : ℝ) :
    l2InnerMatrix T (deriv (odeTrajectory A x₀)) (odeTrajectory A x₀) =
      A * gramTrajectoryMatrix T (odeTrajectory A x₀) := by
  have hderiv : deriv (odeTrajectory A x₀) = fun t ↦ A *ᵥ odeTrajectory A x₀ t :=
    funext fun t ↦ (hasDerivAt_odeTrajectory A x₀ t).deriv
  rw [hderiv, l2InnerMatrix_mulVec_odeTrajectory]

/-- Exact functional two-stage formula: if $(A, \mathbf{x}_0)$ is identifiable on $[0, T]$
($T > 0$), then $A = \Sigma_{D\mathbf{x}, \mathbf{x}} \Sigma_{\mathbf{x}\mathbf{x}}^{-1}$. -/
theorem eq_l2InnerMatrix_mul_gramTrajectoryMatrix_inv {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ}
    {x₀ : Fin d → ℝ} {T : ℝ} (hT : 0 < T) (hId : IsIdentifiableAt A x₀ T) :
    A = l2InnerMatrix T (deriv (odeTrajectory A x₀)) (odeTrajectory A x₀) *
      (gramTrajectoryMatrix T (odeTrajectory A x₀))⁻¹ := by
  have hUnit : IsUnit (gramTrajectoryMatrix T (odeTrajectory A x₀)) :=
    (isIdentifiableAt_iff_isUnit_gramTrajectoryMatrix hT).mp hId
  rw [l2InnerMatrix_deriv_odeTrajectory, Matrix.mul_assoc,
    Matrix.mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp hUnit), Matrix.mul_one]

/-- Exact two-stage characterization: when $(A, \mathbf{x}_0)$ is identifiable on $[0, T]$
($T > 0$), $B$ satisfies $D\mathbf{x}(t) = B\mathbf{x}(t)$ on $[0, T]$ iff
$B = \Sigma_{D\mathbf{x}, \mathbf{x}} \Sigma_{\mathbf{x}\mathbf{x}}^{-1}$. -/
theorem ode_eq_iff_eq_l2InnerMatrix_mul_inv {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ}
    {x₀ : Fin d → ℝ} {T : ℝ} (hT : 0 < T) (hId : IsIdentifiableAt A x₀ T)
    (B : Matrix (Fin d) (Fin d) ℝ) :
    (∀ t ∈ Set.Icc 0 T, deriv (odeTrajectory A x₀) t = B *ᵥ odeTrajectory A x₀ t) ↔
      B = l2InnerMatrix T (deriv (odeTrajectory A x₀)) (odeTrajectory A x₀) *
        (gramTrajectoryMatrix T (odeTrajectory A x₀))⁻¹ := by
  have hA := eq_l2InnerMatrix_mul_gramTrajectoryMatrix_inv hT hId
  have hUnit : IsUnit (gramTrajectoryMatrix T (odeTrajectory A x₀)) :=
    (isIdentifiableAt_iff_isUnit_gramTrajectoryMatrix hT).mp hId
  refine ⟨fun hB ↦ ?_, fun hBeq t _ ↦ by
    rw [hBeq, ← hA]; exact (hasDerivAt_odeTrajectory A x₀ t).deriv⟩
  have hinner : l2InnerMatrix T (deriv (odeTrajectory A x₀)) (odeTrajectory A x₀) =
      l2InnerMatrix T (fun t ↦ B *ᵥ odeTrajectory A x₀ t) (odeTrajectory A x₀) := by
    ext i j; simp only [l2InnerMatrix_apply]
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [Set.uIcc_of_le hT.le] at ht; rw [hB t ht]
  rw [hinner, l2InnerMatrix_mulVec_left (continuous_odeTrajectory A x₀)
    (continuous_odeTrajectory A x₀) B, ← gramTrajectoryMatrix_def, Matrix.mul_assoc,
    Matrix.mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp hUnit), Matrix.mul_one]

/-- When $(A, \mathbf{x}_0)$ is identifiable on $[0, T]$ ($T > 0$), $B = A$ iff
$B = \Sigma_{D\mathbf{x}, \mathbf{x}} \Sigma_{\mathbf{x}\mathbf{x}}^{-1}$. -/
theorem eq_iff_eq_l2InnerMatrix_mul_inv {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ}
    {x₀ : Fin d → ℝ} {T : ℝ} (hT : 0 < T) (hId : IsIdentifiableAt A x₀ T)
    (B : Matrix (Fin d) (Fin d) ℝ) :
    B = A ↔ B = l2InnerMatrix T (deriv (odeTrajectory A x₀)) (odeTrajectory A x₀) *
      (gramTrajectoryMatrix T (odeTrajectory A x₀))⁻¹ := by
  rw [← eq_l2InnerMatrix_mul_gramTrajectoryMatrix_inv hT hId]

end ExactTwoStage

/-! ### 5. Vector $L^2$ norm, perturbation stability, and counterexample -/

section StabilityAndCounterexample

/-- Vector $L^2$ norm $\|\mathbf{f}\|_{L^2([0, T])} =
\sqrt{\sum_{i=1}^d \int_0^T f_i(t)^2\,dt}$ on $[0, T]$. -/
def vecL2Norm {d : ℕ} (T : ℝ) (f : ℝ → Fin d → ℝ) : ℝ :=
  Real.sqrt (∑ i : Fin d, ∫ t in (0 : ℝ)..T, (f t i) ^ 2)

/-- Definitional unfolding of `vecL2Norm`. -/
theorem vecL2Norm_def {d : ℕ} (T : ℝ) (f : ℝ → Fin d → ℝ) :
    vecL2Norm T f = Real.sqrt (∑ i : Fin d, ∫ t in (0 : ℝ)..T, (f t i) ^ 2) := by rfl

/-- `vecL2Norm` is nonnegative. -/
theorem vecL2Norm_nonneg {d : ℕ} (T : ℝ) (f : ℝ → Fin d → ℝ) : 0 ≤ vecL2Norm T f :=
  Real.sqrt_nonneg _

/-- Squared vector $L^2$ norm on $[0, T]$ for $T \ge 0$. -/
theorem vecL2Norm_sq {d : ℕ} {T : ℝ} (f : ℝ → Fin d → ℝ) (hT : 0 ≤ T) :
    (vecL2Norm T f) ^ 2 = ∑ i : Fin d, ∫ t in (0 : ℝ)..T, (f t i) ^ 2 := by
  rw [vecL2Norm_def]
  exact Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦
    intervalIntegral.integral_nonneg hT fun _ _ ↦ sq_nonneg _)

/-- Symmetry of vector $L^2$ distance. -/
theorem vecL2Norm_sub_comm {d : ℕ} (T : ℝ) (f g : ℝ → Fin d → ℝ) :
    vecL2Norm T (f - g) = vecL2Norm T (g - f) := by
  simp only [vecL2Norm_def, Pi.sub_apply]
  congr 1; exact Finset.sum_congr rfl fun _ _ ↦ intervalIntegral.integral_congr fun _ _ ↦ by ring

private lemma quadratic_discriminant_le {a b c : ℝ} (ha : 0 ≤ a)
    (hquad : ∀ s : ℝ, 0 ≤ a * s ^ 2 + 2 * b * s + c) : b ^ 2 ≤ a * c := by
  rcases ha.eq_or_lt with rfl | hapos
  · have hb0 : b = 0 := by
      by_contra hb
      have h1 := hquad (-(c + 1) / (2 * b))
      have h2 : 2 * b * (-(c + 1) / (2 * b)) = -(c + 1) := by field_simp
      linarith
    simp [hb0]
  · have h1 := hquad (-b / a)
    have h2 : a * (-b / a) ^ 2 + 2 * b * (-b / a) + c = c - b ^ 2 / a := by field_simp; ring
    rw [h2] at h1
    exact ((div_le_iff₀ hapos).mp (by linarith)).trans_eq (mul_comm c a)

private lemma intervalIntegral_linear_sq {T s : ℝ} {u v : ℝ → ℝ}
    (hu : Continuous u) (hv : Continuous v) :
    (∫ t in (0 : ℝ)..T, (s * u t + v t) ^ 2) =
      (∫ t in (0 : ℝ)..T, (u t) ^ 2) * s ^ 2 +
        2 * (∫ t in (0 : ℝ)..T, u t * v t) * s + ∫ t in (0 : ℝ)..T, (v t) ^ 2 := by
  have h1 : IntervalIntegrable (fun t ↦ s ^ 2 * (u t) ^ 2) volume 0 T :=
    (continuous_const.mul (hu.pow 2)).intervalIntegrable 0 T
  have h2 : IntervalIntegrable (fun t ↦ (2 * s) * (u t * v t)) volume 0 T :=
    (continuous_const.mul (hu.mul hv)).intervalIntegrable 0 T
  have h3 : IntervalIntegrable (fun t ↦ (v t) ^ 2) volume 0 T :=
    (hv.pow 2).intervalIntegrable 0 T
  have hfun : (fun t ↦ (s * u t + v t) ^ 2) =
      fun t ↦ (s ^ 2 * (u t) ^ 2 + (2 * s) * (u t * v t)) + (v t) ^ 2 := funext fun t ↦ by ring
  rw [hfun, intervalIntegral.integral_add (h1.add h2) h3, intervalIntegral.integral_add h1 h2,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  ring

private lemma intervalIntegral_mul_sq_le {T : ℝ} (hT : 0 ≤ T) {u v : ℝ → ℝ}
    (hu : Continuous u) (hv : Continuous v) :
    (∫ t in (0 : ℝ)..T, u t * v t) ^ 2 ≤
      (∫ t in (0 : ℝ)..T, (u t) ^ 2) * (∫ t in (0 : ℝ)..T, (v t) ^ 2) :=
  quadratic_discriminant_le (intervalIntegral.integral_nonneg hT fun _ _ ↦ sq_nonneg _) fun s ↦ by
    rw [← intervalIntegral_linear_sq hu hv]
    exact intervalIntegral.integral_nonneg hT fun _ _ ↦ sq_nonneg _

/-- Triangle inequality for `vecL2Norm`. -/
theorem vecL2Norm_add_le {d : ℕ} {T : ℝ} {f g : ℝ → Fin d → ℝ}
    (hf : Continuous f) (hg : Continuous g) (hT : 0 ≤ T) :
    vecL2Norm T (f + g) ≤ vecL2Norm T f + vecL2Norm T g := by
  have hcross : (∑ i : Fin d, ∫ t in (0 : ℝ)..T, f t i * g t i) ≤
      vecL2Norm T f * vecL2Norm T g := by
    refine le_of_sq_le_sq ?_ (mul_nonneg (vecL2Norm_nonneg T f) (vecL2Norm_nonneg T g))
    rw [mul_pow, vecL2Norm_sq f hT, vecL2Norm_sq g hT]
    refine quadratic_discriminant_le
      (Finset.sum_nonneg fun _ _ ↦ intervalIntegral.integral_nonneg hT fun _ _ ↦ sq_nonneg _)
      fun s ↦ ?_
    have hexp : (∑ i : Fin d, ∫ t in (0 : ℝ)..T, (s * f t i + g t i) ^ 2) =
        (∑ i : Fin d, ∫ t in (0 : ℝ)..T, (f t i) ^ 2) * s ^ 2 +
          2 * (∑ i : Fin d, ∫ t in (0 : ℝ)..T, f t i * g t i) * s +
          ∑ i : Fin d, ∫ t in (0 : ℝ)..T, (g t i) ^ 2 := by
      have hterm (i : Fin d) : (∫ t in (0 : ℝ)..T, (s * f t i + g t i) ^ 2) =
          (∫ t in (0 : ℝ)..T, (f t i) ^ 2) * s ^ 2 +
            2 * (∫ t in (0 : ℝ)..T, f t i * g t i) * s + ∫ t in (0 : ℝ)..T, (g t i) ^ 2 :=
        intervalIntegral_linear_sq ((continuous_apply i).comp hf) ((continuous_apply i).comp hg)
      simp_rw [hterm, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum]
    rw [← hexp]
    exact Finset.sum_nonneg fun _ _ ↦ intervalIntegral.integral_nonneg hT fun _ _ ↦ sq_nonneg _
  refine le_of_sq_le_sq ?_ (add_nonneg (vecL2Norm_nonneg T f) (vecL2Norm_nonneg T g))
  rw [vecL2Norm_sq (f + g) hT]
  have hterm (i : Fin d) : (∫ t in (0 : ℝ)..T, (f t i + g t i) ^ 2) =
      (∫ t in (0 : ℝ)..T, (f t i) ^ 2) + 2 * (∫ t in (0 : ℝ)..T, f t i * g t i) +
        ∫ t in (0 : ℝ)..T, (g t i) ^ 2 := by
    simpa using intervalIntegral_linear_sq (T := T) (s := 1) ((continuous_apply i).comp hf)
      ((continuous_apply i).comp hg)
  simp_rw [Pi.add_apply, hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
  nlinarith [vecL2Norm_sq f hT, vecL2Norm_sq g hT]

/-- Cauchy–Schwarz bound $\|\langle \mathbf{f}, \mathbf{g} \rangle\|_F \le
\|\mathbf{f}\|_{L^2} \|\mathbf{g}\|_{L^2}$. -/
theorem frobeniusNorm_l2InnerMatrix_le {d d' : ℕ} {T : ℝ} {f : ℝ → Fin d → ℝ}
    {g : ℝ → Fin d' → ℝ} (hf : Continuous f) (hg : Continuous g) (hT : 0 ≤ T) :
    frobeniusNorm (l2InnerMatrix T f g) ≤ vecL2Norm T f * vecL2Norm T g := by
  refine le_of_sq_le_sq ?_ (mul_nonneg (vecL2Norm_nonneg T f) (vecL2Norm_nonneg T g))
  rw [frobeniusNorm_sq, mul_pow, vecL2Norm_sq f hT, vecL2Norm_sq g hT, Finset.sum_mul_sum]
  exact Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦
    intervalIntegral_mul_sq_le hT ((continuous_apply i).comp hf) ((continuous_apply j).comp hg)

/-- Perturbation bound for the trajectory Gram matrix:
$\|\Sigma_{\hat{\mathbf{x}}\hat{\mathbf{x}}} - \Sigma_{\mathbf{x}\mathbf{x}}\|_F \le
\|\hat{\mathbf{x}} - \mathbf{x}\|_{L^2} (\|\hat{\mathbf{x}}\|_{L^2} + \|\mathbf{x}\|_{L^2})$. -/
theorem frobeniusNorm_gramTrajectoryMatrix_sub_le {d : ℕ} {T : ℝ} {x xhat : ℝ → Fin d → ℝ}
    (hx : Continuous x) (hxhat : Continuous xhat) (hT : 0 ≤ T) :
    frobeniusNorm (gramTrajectoryMatrix T xhat - gramTrajectoryMatrix T x) ≤
      vecL2Norm T (xhat - x) * (vecL2Norm T xhat + vecL2Norm T x) := by
  have hdecomp : gramTrajectoryMatrix T xhat - gramTrajectoryMatrix T x =
      l2InnerMatrix T (xhat - x) xhat + l2InnerMatrix T x (xhat - x) := by
    rw [gramTrajectoryMatrix_def, gramTrajectoryMatrix_def,
      l2InnerMatrix_sub_left hxhat hx hxhat, l2InnerMatrix_sub_right hx hxhat hx]; abel
  rw [hdecomp]
  exact ((frobeniusNorm_add_le _ _).trans <|
    add_le_add (frobeniusNorm_l2InnerMatrix_le (hxhat.sub hx) hxhat hT)
      (frobeniusNorm_l2InnerMatrix_le hx (hxhat.sub hx) hT)).trans_eq (by ring)

/-- Perturbation bound for the derivative-state inner product matrix:
$\|\Sigma_{D\hat{\mathbf{x}}, \hat{\mathbf{x}}} - \Sigma_{D\mathbf{x}, \mathbf{x}}\|_F \le
\|D\hat{\mathbf{x}} - D\mathbf{x}\|_{L^2} \|\hat{\mathbf{x}}\|_{L^2} +
\|D\mathbf{x}\|_{L^2} \|\hat{\mathbf{x}} - \mathbf{x}\|_{L^2}$. -/
theorem frobeniusNorm_l2InnerMatrix_sub_le {d : ℕ} {T : ℝ}
    {x Dx xhat Dxhat : ℝ → Fin d → ℝ} (hx : Continuous x) (hDx : Continuous Dx)
    (hxhat : Continuous xhat) (hDxhat : Continuous Dxhat) (hT : 0 ≤ T) :
    frobeniusNorm (l2InnerMatrix T Dxhat xhat - l2InnerMatrix T Dx x) ≤
      vecL2Norm T (Dxhat - Dx) * vecL2Norm T xhat +
        vecL2Norm T Dx * vecL2Norm T (xhat - x) := by
  have hdecomp : l2InnerMatrix T Dxhat xhat - l2InnerMatrix T Dx x =
      l2InnerMatrix T (Dxhat - Dx) xhat + l2InnerMatrix T Dx (xhat - x) := by
    rw [l2InnerMatrix_sub_left hDxhat hDx hxhat, l2InnerMatrix_sub_right hDx hxhat hx]; abel
  rw [hdecomp]
  exact (frobeniusNorm_add_le _ _).trans <|
    add_le_add (frobeniusNorm_l2InnerMatrix_le (hDxhat.sub hDx) hxhat hT)
      (frobeniusNorm_l2InnerMatrix_le hDx (hxhat.sub hx) hT)

private lemma isUnit_one_add_of_frobeniusNorm_lt_one {d : ℕ} {M : Matrix (Fin d) (Fin d) ℝ}
    (hM : frobeniusNorm M < 1) : IsUnit (1 + M) := by
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
  intro hdet
  obtain ⟨v, hv_ne, hv_ker⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  have hv_eq : v = -(M *ᵥ v) := by
    rw [add_mulVec, one_mulVec] at hv_ker; exact eq_neg_of_add_eq_zero_left hv_ker
  let V : Matrix (Fin d) (Fin 1) ℝ := Matrix.replicateCol (Fin 1) v
  have hV_eq : V = -(M * V) := by
    ext i j; simpa [V, Matrix.mul_apply, mulVec, dotProduct] using congrFun hv_eq i
  have hV_le : frobeniusNorm V ≤ frobeniusNorm M * frobeniusNorm V := by
    conv_lhs => rw [hV_eq, frobeniusNorm_neg]
    exact frobeniusNorm_mul_le M V
  have hV_zero : frobeniusNorm V = 0 := by
    by_contra hnz
    nlinarith [lt_of_le_of_ne (frobeniusNorm_nonneg V) (Ne.symm hnz)]
  exact hv_ne (funext fun i ↦ by
    simpa [V] using congrFun (congrFun (frobeniusNorm_eq_zero_iff.mp hV_zero) i) 0)

/-- Perturbation invertibility in Frobenius norm: if $G$ is invertible and
$\|G^{-1}\|_F \|E\|_F < 1$, then $G + E$ is invertible. -/
theorem isUnit_add_of_frobeniusNorm_mul_lt_one {d : ℕ} {G E : Matrix (Fin d) (Fin d) ℝ}
    (hG : IsUnit G) (hsmall : frobeniusNorm G⁻¹ * frobeniusNorm E < 1) : IsUnit (G + E) := by
  have hfac : G + E = G * (1 + G⁻¹ * E) := by
    rw [mul_add, Matrix.mul_one, ← Matrix.mul_assoc,
      Matrix.mul_nonsing_inv G ((isUnit_iff_isUnit_det G).mp hG), Matrix.one_mul]
  rw [hfac]
  exact hG.mul (isUnit_one_add_of_frobeniusNorm_lt_one
    ((frobeniusNorm_mul_le G⁻¹ E).trans_lt hsmall))

/-- Resolvent bound: if $G$ is invertible and $\|G^{-1}\|_F \|E\|_F \le 1/2$, then
$\|(G + E)^{-1}\|_F \le 2 \|G^{-1}\|_F$. -/
theorem frobeniusNorm_inv_add_le {d : ℕ} {G E : Matrix (Fin d) (Fin d) ℝ}
    (hG : IsUnit G) (hsmall : frobeniusNorm G⁻¹ * frobeniusNorm E ≤ 1 / 2) :
    frobeniusNorm (G + E)⁻¹ ≤ 2 * frobeniusNorm G⁻¹ := by
  have hGE : IsUnit (G + E) := isUnit_add_of_frobeniusNorm_mul_lt_one hG (by linarith)
  have hres : (G + E)⁻¹ = G⁻¹ - G⁻¹ * E * (G + E)⁻¹ := by
    have h1 : G⁻¹ * (G + E) * (G + E)⁻¹ = G⁻¹ := by
      rw [Matrix.mul_assoc, Matrix.mul_nonsing_inv (G + E) ((isUnit_iff_isUnit_det _).mp hGE),
        Matrix.mul_one]
    have h2 : G⁻¹ * (G + E) * (G + E)⁻¹ = (G + E)⁻¹ + G⁻¹ * E * (G + E)⁻¹ := by
      rw [mul_add, Matrix.nonsing_inv_mul G ((isUnit_iff_isUnit_det G).mp hG), add_mul,
        Matrix.one_mul]
    exact eq_sub_of_add_eq (h2.symm.trans h1)
  have hle : frobeniusNorm (G + E)⁻¹ ≤
      frobeniusNorm G⁻¹ + frobeniusNorm G⁻¹ * frobeniusNorm E * frobeniusNorm (G + E)⁻¹ := by
    conv_lhs => rw [hres]
    refine (frobeniusNorm_sub_le _ _).trans (add_le_add_right ?_ _)
    exact (frobeniusNorm_mul_le (G⁻¹ * E) (G + E)⁻¹).trans
      (mul_le_mul_of_nonneg_right (frobeniusNorm_mul_le G⁻¹ E) (frobeniusNorm_nonneg _))
  linarith [mul_le_mul_of_nonneg_right hsmall (frobeniusNorm_nonneg (G + E)⁻¹)]

/-- Explicit global perturbation bound for the functional two-stage estimator whenever
$\Sigma_{\hat{\mathbf{x}}\hat{\mathbf{x}}}$ is invertible, showing the dependence on
$\|\hat{\mathbf{x}}\|_{L^2}$, $\|D\hat{\mathbf{x}}\|_{L^2}$,
$\|\Sigma_{\mathbf{x}\mathbf{x}}^{-1}\|_F$, and
$\|\Sigma_{\hat{\mathbf{x}}\hat{\mathbf{x}}}^{-1}\|_F$. -/
theorem frobeniusNorm_twoStage_sub_le_global {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ}
    {x₀ : Fin d → ℝ} {T : ℝ} (hT : 0 < T) (hId : IsIdentifiableAt A x₀ T)
    {xhat Dxhat : ℝ → Fin d → ℝ} (hxhat : Continuous xhat) (hDxhat : Continuous Dxhat)
    (hhatUnit : IsUnit (gramTrajectoryMatrix T xhat)) :
    let x := odeTrajectory A x₀
    let Dx := fun t ↦ A *ᵥ x t
    let G := gramTrajectoryMatrix T x
    let Ghat := gramTrajectoryMatrix T xhat
    let Ahat := l2InnerMatrix T Dxhat xhat * Ghat⁻¹
    let δ := max (vecL2Norm T (xhat - x)) (vecL2Norm T (Dxhat - Dx))
    frobeniusNorm (Ahat - A) ≤
      ((vecL2Norm T xhat + vecL2Norm T Dx) +
        vecL2Norm T Dxhat * vecL2Norm T xhat * (vecL2Norm T xhat + vecL2Norm T x) *
          frobeniusNorm Ghat⁻¹) * frobeniusNorm G⁻¹ * δ := by
  intro x Dx G Ghat Ahat δ
  have hx : Continuous x := continuous_odeTrajectory A x₀
  have hDx : Continuous Dx := continuous_mulVec_const A hx
  have hGUnit : IsUnit G := (isIdentifiableAt_iff_isUnit_gramTrajectoryMatrix hT).mp hId
  let B := l2InnerMatrix T Dx x; let Bhat := l2InnerMatrix T Dxhat xhat
  have hA_eq : A = B * G⁻¹ := by
    rw [show B = A * G from l2InnerMatrix_mulVec_odeTrajectory A x₀ T, Matrix.mul_assoc,
      Matrix.mul_nonsing_inv G ((isUnit_iff_isUnit_det G).mp hGUnit), Matrix.mul_one]
  have hinv_diff : Ghat⁻¹ - G⁻¹ = -(Ghat⁻¹ * (Ghat - G) * G⁻¹) := by
    have h1 : Ghat⁻¹ * (Ghat - G) * G⁻¹ = G⁻¹ - Ghat⁻¹ := by
      rw [mul_sub, sub_mul,
        Matrix.nonsing_inv_mul Ghat ((isUnit_iff_isUnit_det Ghat).mp hhatUnit),
        Matrix.one_mul, Matrix.mul_assoc,
        Matrix.mul_nonsing_inv G ((isUnit_iff_isUnit_det G).mp hGUnit), Matrix.mul_one]
    rw [h1, neg_sub]
  have hdiff : Ahat - A = (Bhat - B) * G⁻¹ - Bhat * Ghat⁻¹ * (Ghat - G) * G⁻¹ := by
    calc
      Ahat - A = (Bhat - B) * G⁻¹ + Bhat * (Ghat⁻¹ - G⁻¹) := by
        rw [hA_eq, sub_mul, mul_sub]; abel
      _ = (Bhat - B) * G⁻¹ - Bhat * Ghat⁻¹ * (Ghat - G) * G⁻¹ := by
        rw [hinv_diff, mul_neg, ← sub_eq_add_neg, Matrix.mul_assoc, Matrix.mul_assoc,
          Matrix.mul_assoc]
  have hδ1 : vecL2Norm T (xhat - x) ≤ δ := le_max_left _ _
  have hδ2 : vecL2Norm T (Dxhat - Dx) ≤ δ := le_max_right _ _
  have hBdiff : frobeniusNorm (Bhat - B) ≤ (vecL2Norm T xhat + vecL2Norm T Dx) * δ :=
    ((frobeniusNorm_l2InnerMatrix_sub_le hx hDx hxhat hDxhat hT.le).trans <|
      add_le_add (mul_le_mul_of_nonneg_right hδ2 (vecL2Norm_nonneg _ _))
        (mul_le_mul_of_nonneg_left hδ1 (vecL2Norm_nonneg _ _))).trans_eq (by ring)
  have hGdiff : frobeniusNorm (Ghat - G) ≤ (vecL2Norm T xhat + vecL2Norm T x) * δ :=
    ((frobeniusNorm_gramTrajectoryMatrix_sub_le hx hxhat hT.le).trans <|
      mul_le_mul_of_nonneg_right hδ1
        (add_nonneg (vecL2Norm_nonneg _ _) (vecL2Norm_nonneg _ _))).trans_eq (by ring)
  have hBhat : frobeniusNorm Bhat ≤ vecL2Norm T Dxhat * vecL2Norm T xhat :=
    frobeniusNorm_l2InnerMatrix_le hDxhat hxhat hT.le
  rw [hdiff]
  have hterm1 : frobeniusNorm ((Bhat - B) * G⁻¹) ≤
      (vecL2Norm T xhat + vecL2Norm T Dx) * frobeniusNorm G⁻¹ * δ :=
    ((frobeniusNorm_mul_le _ _).trans
      (mul_le_mul_of_nonneg_right hBdiff (frobeniusNorm_nonneg _))).trans_eq (by ring)
  have hterm2 : frobeniusNorm (Bhat * Ghat⁻¹ * (Ghat - G) * G⁻¹) ≤
      vecL2Norm T Dxhat * vecL2Norm T xhat * (vecL2Norm T xhat + vecL2Norm T x) *
        frobeniusNorm Ghat⁻¹ * frobeniusNorm G⁻¹ * δ := by
    have h1 : frobeniusNorm (Bhat * Ghat⁻¹ * (Ghat - G) * G⁻¹) ≤
        frobeniusNorm Bhat * frobeniusNorm Ghat⁻¹ * frobeniusNorm (Ghat - G) *
          frobeniusNorm G⁻¹ := by
      refine (frobeniusNorm_mul_le _ _).trans
        (mul_le_mul_of_nonneg_right ?_ (frobeniusNorm_nonneg _))
      refine (frobeniusNorm_mul_le _ _).trans
        (mul_le_mul_of_nonneg_right (frobeniusNorm_mul_le _ _) (frobeniusNorm_nonneg _))
    have h2 : frobeniusNorm Bhat * frobeniusNorm Ghat⁻¹ * frobeniusNorm (Ghat - G) *
        frobeniusNorm G⁻¹ ≤
        (vecL2Norm T Dxhat * vecL2Norm T xhat) * frobeniusNorm Ghat⁻¹ *
          ((vecL2Norm T xhat + vecL2Norm T x) * δ) * frobeniusNorm G⁻¹ := by
      have hn1 : 0 ≤ vecL2Norm T Dxhat * vecL2Norm T xhat :=
        mul_nonneg (vecL2Norm_nonneg _ _) (vecL2Norm_nonneg _ _)
      have hn2 : 0 ≤ frobeniusNorm Ghat⁻¹ := frobeniusNorm_nonneg _
      have hn3 : 0 ≤ frobeniusNorm (Ghat - G) := frobeniusNorm_nonneg _
      have hn4 : 0 ≤ frobeniusNorm G⁻¹ := frobeniusNorm_nonneg _
      have hmul1 : frobeniusNorm Bhat * frobeniusNorm Ghat⁻¹ ≤
          (vecL2Norm T Dxhat * vecL2Norm T xhat) * frobeniusNorm Ghat⁻¹ :=
        mul_le_mul_of_nonneg_right hBhat hn2
      have hmul2 : frobeniusNorm Bhat * frobeniusNorm Ghat⁻¹ * frobeniusNorm (Ghat - G) ≤
          (vecL2Norm T Dxhat * vecL2Norm T xhat) * frobeniusNorm Ghat⁻¹ *
            ((vecL2Norm T xhat + vecL2Norm T x) * δ) :=
        mul_le_mul hmul1 hGdiff hn3 (mul_nonneg hn1 hn2)
      exact mul_le_mul_of_nonneg_right hmul2 hn4
    exact h1.trans (h2.trans_eq (by ring))
  exact (frobeniusNorm_sub_le _ _).trans ((add_le_add hterm1 hterm2).trans_eq (by ring))

/-- Sharp local Lipschitz stability of the functional two-stage estimator: for any identifiable
system $(A, \mathbf{x}_0)$ on $[0, T]$ ($T > 0$), there exist $\delta_0 > 0$ and $C > 0$ such
that every continuous estimate $(\hat{\mathbf{x}}, D\hat{\mathbf{x}})$ within $L^2$-error
$\delta \le \delta_0$ has invertible Gram matrix $\Sigma_{\hat{\mathbf{x}}\hat{\mathbf{x}}}$ and
satisfies $\|\hat{A} - A\|_F \le C \delta$. -/
theorem exists_local_lipschitz_twoStage {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ}
    {x₀ : Fin d → ℝ} {T : ℝ} (hT : 0 < T) (hId : IsIdentifiableAt A x₀ T) :
    let x := odeTrajectory A x₀
    let Dx := fun t ↦ A *ᵥ x t
    ∃ δ₀ > 0, ∃ C > 0, ∀ (xhat Dxhat : ℝ → Fin d → ℝ),
      Continuous xhat → Continuous Dxhat →
      max (vecL2Norm T (xhat - x)) (vecL2Norm T (Dxhat - Dx)) ≤ δ₀ →
      IsUnit (gramTrajectoryMatrix T xhat) ∧
        frobeniusNorm (l2InnerMatrix T Dxhat xhat * (gramTrajectoryMatrix T xhat)⁻¹ - A) ≤
          C * max (vecL2Norm T (xhat - x)) (vecL2Norm T (Dxhat - Dx)) := by
  intro x Dx
  have hx : Continuous x := continuous_odeTrajectory A x₀
  have hDx : Continuous Dx := continuous_mulVec_const A hx
  let G := gramTrajectoryMatrix T x
  have hGUnit : IsUnit G := (isIdentifiableAt_iff_isUnit_gramTrajectoryMatrix hT).mp hId
  let rx := vecL2Norm T x; let rDx := vecL2Norm T Dx; let mInv := frobeniusNorm G⁻¹
  let δ₀ : ℝ := min 1 (1 / (2 * (2 * rx + 1) * (mInv + 1)))
  let C : ℝ := ((rx + 1 + rDx) + frobeniusNorm A * (2 * rx + 1)) * (2 * mInv) + 1
  have hrx : 0 ≤ rx := vecL2Norm_nonneg T x; have hrDx : 0 ≤ rDx := vecL2Norm_nonneg T Dx
  have hmInv : 0 ≤ mInv := frobeniusNorm_nonneg G⁻¹; have hA_nn : 0 ≤ frobeniusNorm A :=
    frobeniusNorm_nonneg A
  refine ⟨δ₀, lt_min zero_lt_one (by positivity), C, by positivity,
    fun xhat Dxhat hxhat hDxhat hδ ↦ ?_⟩
  let δ := max (vecL2Norm T (xhat - x)) (vecL2Norm T (Dxhat - Dx))
  have hδ1 : vecL2Norm T (xhat - x) ≤ δ := le_max_left _ _
  have hδ2 : vecL2Norm T (Dxhat - Dx) ≤ δ := le_max_right _ _
  have hδ_le1 : δ ≤ 1 := hδ.trans (min_le_left _ _)
  have hxhat_le : vecL2Norm T xhat ≤ rx + 1 := by
    have heq : xhat = x + (xhat - x) := by ext t i; simp
    calc
      vecL2Norm T xhat = vecL2Norm T (x + (xhat - x)) := by rw [← heq]
      _ ≤ rx + vecL2Norm T (xhat - x) := vecL2Norm_add_le hx (hxhat.sub hx) hT.le
      _ ≤ rx + 1 := by linarith
  let E := gramTrajectoryMatrix T xhat - G
  have hsum_le : vecL2Norm T xhat + rx ≤ 2 * rx + 1 := by linarith
  have hE_le : frobeniusNorm E ≤ (2 * rx + 1) * δ :=
    ((frobeniusNorm_gramTrajectoryMatrix_sub_le hx hxhat hT.le).trans <|
      mul_le_mul hδ1 hsum_le (add_nonneg (vecL2Norm_nonneg _ _) hrx)
        (le_trans (vecL2Norm_nonneg _ _) hδ1)).trans_eq (by ring)
  have hsmall : mInv * frobeniusNorm E ≤ 1 / 2 := by
    have hE_frac : frobeniusNorm E ≤ (2 * rx + 1) * (1 / (2 * (2 * rx + 1) * (mInv + 1))) :=
      hE_le.trans (mul_le_mul_of_nonneg_left (hδ.trans (min_le_right _ _)) (by linarith))
    have hsimp : mInv * ((2 * rx + 1) * (1 / (2 * (2 * rx + 1) * (mInv + 1)))) =
        mInv / (2 * (mInv + 1)) := by
      have : (2 * rx + 1 : ℝ) ≠ 0 := by linarith
      field_simp
    have h1 := (mul_le_mul_of_nonneg_left hE_frac hmInv).trans_eq hsimp
    exact h1.trans ((div_le_div_iff₀ (by positivity) zero_lt_two).mpr (by linarith))
  have hGhat_eq : gramTrajectoryMatrix T xhat = G + E := by simp [E]
  have hhatUnit : IsUnit (gramTrajectoryMatrix T xhat) := by
    rw [hGhat_eq]; exact isUnit_add_of_frobeniusNorm_mul_lt_one hGUnit (by linarith)
  refine ⟨hhatUnit, ?_⟩
  have hinv_le : frobeniusNorm (gramTrajectoryMatrix T xhat)⁻¹ ≤ 2 * mInv := by
    rw [hGhat_eq]; exact frobeniusNorm_inv_add_le hGUnit hsmall
  let B := l2InnerMatrix T Dx x; let Bhat := l2InnerMatrix T Dxhat xhat
  have hB : B = A * G := l2InnerMatrix_mulVec_odeTrajectory A x₀ T
  have hdiff : Bhat * (gramTrajectoryMatrix T xhat)⁻¹ - A =
      ((Bhat - B) - A * E) * (gramTrajectoryMatrix T xhat)⁻¹ := by
    have h1 : A * (G + E) * (gramTrajectoryMatrix T xhat)⁻¹ = A := by
      rw [← hGhat_eq, Matrix.mul_assoc,
        Matrix.mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp hhatUnit), Matrix.mul_one]
    calc
      Bhat * (gramTrajectoryMatrix T xhat)⁻¹ - A
        = Bhat * (gramTrajectoryMatrix T xhat)⁻¹ -
            A * (G + E) * (gramTrajectoryMatrix T xhat)⁻¹ := by rw [h1]
      _ = ((Bhat - B) - A * E) * (gramTrajectoryMatrix T xhat)⁻¹ := by
        rw [hB, mul_add, add_mul, sub_mul, sub_mul, Matrix.mul_assoc A G, Matrix.mul_assoc A E]
        abel
  have hBdiff : frobeniusNorm (Bhat - B) ≤ (rx + 1 + rDx) * δ :=
    ((frobeniusNorm_l2InnerMatrix_sub_le hx hDx hxhat hDxhat hT.le).trans <|
      add_le_add (mul_le_mul hδ2 hxhat_le (vecL2Norm_nonneg _ _)
        (le_trans (vecL2Norm_nonneg _ _) hδ2)) (mul_le_mul_of_nonneg_left hδ1 hrDx)).trans_eq
      (by ring)
  have hnum : frobeniusNorm ((Bhat - B) - A * E) ≤
      ((rx + 1 + rDx) + frobeniusNorm A * (2 * rx + 1)) * δ :=
    ((frobeniusNorm_sub_le _ _).trans <|
      add_le_add hBdiff ((frobeniusNorm_mul_le A E).trans
        (mul_le_mul_of_nonneg_left hE_le hA_nn))).trans_eq (by ring)
  rw [hdiff]
  have hδ_nn : 0 ≤ δ := le_trans (vecL2Norm_nonneg _ _) hδ1
  calc
    frobeniusNorm (((Bhat - B) - A * E) * (gramTrajectoryMatrix T xhat)⁻¹)
      ≤ frobeniusNorm ((Bhat - B) - A * E) * frobeniusNorm (gramTrajectoryMatrix T xhat)⁻¹ :=
        frobeniusNorm_mul_le _ _
    _ ≤ (((rx + 1 + rDx) + frobeniusNorm A * (2 * rx + 1)) * δ) * (2 * mInv) :=
        mul_le_mul hnum hinv_le (frobeniusNorm_nonneg _) (by positivity)
    _ ≤ C * δ := by
        have hC_eq : C * δ =
            (((rx + 1 + rDx) + frobeniusNorm A * (2 * rx + 1)) * δ) * (2 * mInv) + δ := by
          dsimp only [C]; ring
        linarith

/-! ### 6. Smooth $2 \times 2$ counterexample to unthresholded global stability -/

/-- The $2 \times 2$ rotation generator $\begin{pmatrix} 0 & 1 \\ -1 & 0 \end{pmatrix}$. -/
def rotMatTwo : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then 1 else if i = 1 ∧ j = 0 then -1 else 0

/-- Definitional unfolding of `rotMatTwo`. -/
theorem rotMatTwo_def : rotMatTwo =
    Matrix.of fun i j : Fin 2 ↦ if i = 0 ∧ j = 1 then 1 else if i = 1 ∧ j = 0 then -1 else 0 := by
  rfl

/-- Entrywise evaluation of `rotMatTwo`. -/
@[simp, grind =] theorem rotMatTwo_apply (i j : Fin 2) :
    rotMatTwo i j = if i = 0 ∧ j = 1 then 1 else if i = 1 ∧ j = 0 then -1 else 0 := by rfl

/-- Initial state $\mathbf{x}_0 = (1, 0)^\top$ for the $2 \times 2$ rotation system. -/
def rotInitTwo : Fin 2 → ℝ := fun i ↦ if i = 0 then 1 else 0

/-- Definitional unfolding of `rotInitTwo`. -/
theorem rotInitTwo_def : rotInitTwo = fun i : Fin 2 ↦ if i = 0 then 1 else 0 := by rfl

/-- Coordinate evaluation of `rotInitTwo`. -/
@[simp, grind =] theorem rotInitTwo_apply (i : Fin 2) :
    rotInitTwo i = if i = 0 then 1 else 0 := by rfl

/-- Smoothly perturbed trajectory $\hat{\mathbf{x}}_\varepsilon(t) =
(\cos t, -\varepsilon \sin t)^\top$. -/
def rotPerturbedTraj (ε : ℝ) (t : ℝ) : Fin 2 → ℝ :=
  fun i ↦ if i = 0 then Real.cos t else -(ε * Real.sin t)

/-- Definitional unfolding of `rotPerturbedTraj`. -/
theorem rotPerturbedTraj_def (ε t : ℝ) :
    rotPerturbedTraj ε t = fun i : Fin 2 ↦ if i = 0 then Real.cos t else -(ε * Real.sin t) := by
  rfl

/-- Coordinate evaluation of `rotPerturbedTraj`. -/
@[simp, grind =] theorem rotPerturbedTraj_apply (ε t : ℝ) (i : Fin 2) :
    rotPerturbedTraj ε t i = if i = 0 then Real.cos t else -(ε * Real.sin t) := by rfl

/-- Exact derivative $D\hat{\mathbf{x}}_\varepsilon(t) = (-\sin t, -\varepsilon \cos t)^\top$. -/
def rotPerturbedDeriv (ε : ℝ) (t : ℝ) : Fin 2 → ℝ :=
  fun i ↦ if i = 0 then -Real.sin t else -(ε * Real.cos t)

/-- Definitional unfolding of `rotPerturbedDeriv`. -/
theorem rotPerturbedDeriv_def (ε t : ℝ) :
    rotPerturbedDeriv ε t = fun i : Fin 2 ↦ if i = 0 then -Real.sin t else -(ε * Real.cos t) := by
  rfl

/-- Coordinate evaluation of `rotPerturbedDeriv`. -/
@[simp, grind =] theorem rotPerturbedDeriv_apply (ε t : ℝ) (i : Fin 2) :
    rotPerturbedDeriv ε t i = if i = 0 then -Real.sin t else -(ε * Real.cos t) := by rfl

/-- Exact derivative relation `HasDerivAt (rotPerturbedTraj ε) (rotPerturbedDeriv ε t) t`. -/
theorem hasDerivAt_rotPerturbedTraj (ε t : ℝ) :
    HasDerivAt (rotPerturbedTraj ε) (rotPerturbedDeriv ε t) t := by
  rw [hasDerivAt_pi]; intro i; fin_cases i
  · simpa [rotPerturbedTraj_apply, rotPerturbedDeriv_apply] using Real.hasDerivAt_cos t
  · simpa [rotPerturbedTraj_apply, rotPerturbedDeriv_apply] using
      ((Real.hasDerivAt_sin t).const_mul ε).fun_neg

/-- `rotPerturbedTraj ε` is smooth ($C^\infty$) for every $\varepsilon \in \mathbb{R}$. -/
theorem contDiff_rotPerturbedTraj (ε : ℝ) : ContDiff ℝ (⊤ : ℕ∞) (rotPerturbedTraj ε) := by
  rw [contDiff_pi]; intro i; fin_cases i
  · simpa [rotPerturbedTraj_apply] using Real.contDiff_cos
  · simpa [rotPerturbedTraj_apply] using (contDiff_const.mul Real.contDiff_sin).neg

private lemma continuous_rotPerturbedDeriv (ε : ℝ) : Continuous (rotPerturbedDeriv ε) := by
  refine continuous_pi fun i ↦ ?_; fin_cases i
  · exact Real.continuous_sin.neg
  · exact (continuous_const.mul Real.continuous_cos).neg

/-- Closed-form trajectory of `rotMatTwo` from `rotInitTwo`:
$\mathbf{x}(t) = (\cos t, -\sin t)^\top$. -/
theorem odeTrajectory_rotMatTwo (t : ℝ) :
    odeTrajectory rotMatTwo rotInitTwo t = rotPerturbedTraj 1 t := by
  have hEq : rotPerturbedTraj 1 = odeTrajectory rotMatTwo rotInitTwo := by
    refine eq_odeTrajectory_of_hasDerivAt (A := rotMatTwo) (x₀ := rotInitTwo)
      (by ext i; fin_cases i <;> simp) fun s ↦ ?_
    have hmul : rotMatTwo *ᵥ rotPerturbedTraj 1 s = rotPerturbedDeriv 1 s := by
      ext i; fin_cases i <;> simp [mulVec, dotProduct, Fin.sum_univ_two]
    rw [hmul]; exact hasDerivAt_rotPerturbedTraj 1 s
  exact (congrFun hEq t).symm

/-- The $2 \times 2$ rotation system `(rotMatTwo, rotInitTwo)` is identifiable on $[0, 1]$. -/
theorem isIdentifiableAt_rotMatTwo : IsIdentifiableAt rotMatTwo rotInitTwo 1 := by
  rw [isIdentifiableAt_iff_span_pow_eq_top zero_lt_one, eq_top_iff]
  intro v _
  have h0 : rotInitTwo ∈ Submodule.span ℝ (Set.range fun k : ℕ ↦ rotMatTwo ^ k *ᵥ rotInitTwo) :=
    Submodule.subset_span ⟨0, by simp⟩
  have h1 : (fun i : Fin 2 ↦ if i = 0 then (0 : ℝ) else -1) ∈
      Submodule.span ℝ (Set.range fun k : ℕ ↦ rotMatTwo ^ k *ᵥ rotInitTwo) := by
    have hpow : rotMatTwo ^ 1 *ᵥ rotInitTwo = fun i : Fin 2 ↦ if i = 0 then 0 else -1 := by
      ext i; fin_cases i <;> simp [mulVec, dotProduct]
    rw [← hpow]; exact Submodule.subset_span (Set.mem_range.mpr ⟨1, rfl⟩)
  have hv : v = v 0 • rotInitTwo + (-v 1) • (fun i : Fin 2 ↦ if i = 0 then (0 : ℝ) else -1) := by
    ext i; fin_cases i <;> simp
  rw [hv]; exact Submodule.add_mem _ (Submodule.smul_mem _ _ h0) (Submodule.smul_mem _ _ h1)

private def scaleDiagTwo (ε : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.diagonal (fun i : Fin 2 ↦ if i = 0 then 1 else ε)

private lemma rotPerturbedTraj_eq_scaleDiagTwo_mulVec (ε t : ℝ) :
    rotPerturbedTraj ε t = scaleDiagTwo ε *ᵥ odeTrajectory rotMatTwo rotInitTwo t := by
  rw [odeTrajectory_rotMatTwo]
  ext i; fin_cases i <;> simp [scaleDiagTwo, mulVec, dotProduct, Fin.sum_univ_two]

private lemma rotPerturbedDeriv_eq_scaleDiagTwo_mulVec (ε t : ℝ) :
    rotPerturbedDeriv ε t =
      (scaleDiagTwo ε * rotMatTwo) *ᵥ odeTrajectory rotMatTwo rotInitTwo t := by
  rw [odeTrajectory_rotMatTwo]
  ext i; fin_cases i <;>
    simp [scaleDiagTwo, mulVec, dotProduct, Matrix.mul_apply, Fin.sum_univ_two]

private lemma isUnit_scaleDiagTwo {ε : ℝ} (hε : ε ≠ 0) : IsUnit (scaleDiagTwo ε) := by
  rw [Matrix.isUnit_iff_isUnit_det, scaleDiagTwo, Matrix.det_diagonal, Fin.prod_univ_two]
  simpa using isUnit_iff_ne_zero.mpr hε

/-- For every $\varepsilon \ne 0$, the Gram matrix of `rotPerturbedTraj ε` on $[0, 1]$ is
invertible. -/
theorem isUnit_gramTrajectoryMatrix_rotPerturbedTraj {ε : ℝ} (hε : ε ≠ 0) :
    IsUnit (gramTrajectoryMatrix 1 (rotPerturbedTraj ε)) := by
  have hfun : rotPerturbedTraj ε =
      fun t ↦ scaleDiagTwo ε *ᵥ odeTrajectory rotMatTwo rotInitTwo t :=
    funext (rotPerturbedTraj_eq_scaleDiagTwo_mulVec ε)
  rw [hfun, gramTrajectoryMatrix_mulVec (continuous_odeTrajectory rotMatTwo rotInitTwo)]
  have hG : IsUnit (gramTrajectoryMatrix 1 (odeTrajectory rotMatTwo rotInitTwo)) :=
    (isIdentifiableAt_iff_isUnit_gramTrajectoryMatrix zero_lt_one).mp isIdentifiableAt_rotMatTwo
  have hD : IsUnit (scaleDiagTwo ε) := isUnit_scaleDiagTwo hε
  have hDT : (scaleDiagTwo ε)ᵀ = scaleDiagTwo ε := by simp [scaleDiagTwo]
  rw [hDT]; exact (hD.mul hG).mul hD

/-- Exact closed form of the two-stage estimator for the perturbed rotation family:
$\hat{A}_\varepsilon = \begin{pmatrix} 0 & 1/\varepsilon \\ -\varepsilon & 0 \end{pmatrix}$. -/
theorem twoStageEst_rotPerturbedTraj {ε : ℝ} (hε : ε ≠ 0) :
    l2InnerMatrix 1 (rotPerturbedDeriv ε) (rotPerturbedTraj ε) *
        (gramTrajectoryMatrix 1 (rotPerturbedTraj ε))⁻¹ =
      Matrix.of fun i j : Fin 2 ↦
        if i = 0 ∧ j = 1 then 1 / ε else if i = 1 ∧ j = 0 then -ε else 0 := by
  let x := odeTrajectory rotMatTwo rotInitTwo
  let D := scaleDiagTwo ε; let G := gramTrajectoryMatrix 1 x
  have hx : Continuous x := continuous_odeTrajectory rotMatTwo rotInitTwo
  have hGUnit : IsUnit G :=
    (isIdentifiableAt_iff_isUnit_gramTrajectoryMatrix zero_lt_one).mp isIdentifiableAt_rotMatTwo
  have hDUnit : IsUnit D := isUnit_scaleDiagTwo hε
  have hDT : Dᵀ = D := by simp [D, scaleDiagTwo]
  have htraj : rotPerturbedTraj ε = fun t ↦ D *ᵥ x t :=
    funext (rotPerturbedTraj_eq_scaleDiagTwo_mulVec ε)
  have hder : rotPerturbedDeriv ε = fun t ↦ (D * rotMatTwo) *ᵥ x t :=
    funext (rotPerturbedDeriv_eq_scaleDiagTwo_mulVec ε)
  have hB : l2InnerMatrix 1 (rotPerturbedDeriv ε) (rotPerturbedTraj ε) =
      D * rotMatTwo * G * D := by
    rw [hder, htraj, l2InnerMatrix_mulVec_right (continuous_mulVec_const _ hx) hx D,
      l2InnerMatrix_mulVec_left hx hx (D * rotMatTwo), hDT, ← gramTrajectoryMatrix_def]
  have hGram : gramTrajectoryMatrix 1 (rotPerturbedTraj ε) = D * G * D := by
    rw [htraj, gramTrajectoryMatrix_mulVec hx D, hDT]
  have hDinv : D⁻¹ = scaleDiagTwo ε⁻¹ := Matrix.inv_eq_right_inv <| by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [D, scaleDiagTwo, Matrix.mul_apply, Fin.sum_univ_two, hε]
  have hGinv : (D * G * D)⁻¹ = D⁻¹ * G⁻¹ * D⁻¹ := Matrix.inv_eq_right_inv <| by
    calc
      D * G * D * (D⁻¹ * G⁻¹ * D⁻¹) = D * G * ((D * D⁻¹) * G⁻¹) * D⁻¹ := by
        simp only [Matrix.mul_assoc]
      _ = D * (G * G⁻¹) * D⁻¹ := by
        rw [Matrix.mul_nonsing_inv D ((isUnit_iff_isUnit_det D).mp hDUnit), Matrix.one_mul]
        simp only [Matrix.mul_assoc]
      _ = 1 := by
        rw [Matrix.mul_nonsing_inv G ((isUnit_iff_isUnit_det G).mp hGUnit), Matrix.mul_one,
          Matrix.mul_nonsing_inv D ((isUnit_iff_isUnit_det D).mp hDUnit)]
  rw [hB, hGram, hGinv]
  have hcancel : D * rotMatTwo * G * D * (D⁻¹ * G⁻¹ * D⁻¹) = D * rotMatTwo * D⁻¹ := by
    calc
      D * rotMatTwo * G * D * (D⁻¹ * G⁻¹ * D⁻¹) = D * rotMatTwo * G * (D * D⁻¹) * G⁻¹ * D⁻¹ := by
        simp only [Matrix.mul_assoc]
      _ = D * rotMatTwo * (G * G⁻¹) * D⁻¹ := by
        rw [Matrix.mul_nonsing_inv D ((isUnit_iff_isUnit_det D).mp hDUnit), Matrix.mul_one]
        simp only [Matrix.mul_assoc]
      _ = D * rotMatTwo * D⁻¹ := by
        rw [Matrix.mul_nonsing_inv G ((isUnit_iff_isUnit_det G).mp hGUnit), Matrix.mul_one]
  rw [hcancel, hDinv]
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [D, scaleDiagTwo, Matrix.mul_apply, Fin.sum_univ_two, one_div]

/-- Uniform $L^2$ bounds on the perturbed rotation family for $\varepsilon \in (0, 1)$. -/
theorem vecL2Norm_rotPerturbed_bounds {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    let x := odeTrajectory rotMatTwo rotInitTwo
    let Dx := fun t ↦ rotMatTwo *ᵥ x t
    vecL2Norm 1 (rotPerturbedTraj ε) ≤ vecL2Norm 1 x ∧
      vecL2Norm 1 (rotPerturbedDeriv ε) ≤ vecL2Norm 1 Dx ∧
      max (vecL2Norm 1 (rotPerturbedTraj ε - x)) (vecL2Norm 1 (rotPerturbedDeriv ε - Dx)) ≤
        1 - ε := by
  intro x Dx
  have hx : x = rotPerturbedTraj 1 := funext odeTrajectory_rotMatTwo
  have hDx : Dx = rotPerturbedDeriv 1 := funext fun t ↦ by
    dsimp only [Dx]; rw [hx]; ext i; fin_cases i <;> simp [mulVec, dotProduct, Fin.sum_univ_two]
  have hεsq : ε ^ 2 ≤ 1 := by nlinarith
  refine ⟨?_, ?_, max_le ?_ ?_⟩
  · rw [vecL2Norm_def, vecL2Norm_def, hx]
    refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ ↦ intervalIntegral.integral_mono_on
      zero_le_one
      ((((continuous_apply i).comp (contDiff_rotPerturbedTraj ε).continuous).pow
        2).intervalIntegrable 0 1)
      ((((continuous_apply i).comp (contDiff_rotPerturbedTraj 1).continuous).pow
        2).intervalIntegrable 0 1) fun t _ ↦ ?_)
    fin_cases i
    · simp
    · change (-(ε * Real.sin t)) ^ 2 ≤ (-(1 * Real.sin t)) ^ 2
      rw [neg_sq, neg_sq, one_mul, mul_pow]; nlinarith [sq_nonneg (Real.sin t)]
  · rw [vecL2Norm_def, vecL2Norm_def, hDx]
    refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ ↦ intervalIntegral.integral_mono_on
      zero_le_one
      ((((continuous_apply i).comp (continuous_rotPerturbedDeriv ε)).pow
        2).intervalIntegrable 0 1)
      ((((continuous_apply i).comp (continuous_rotPerturbedDeriv 1)).pow
        2).intervalIntegrable 0 1)
      fun t _ ↦ ?_)
    fin_cases i
    · simp
    · change (-(ε * Real.cos t)) ^ 2 ≤ (-(1 * Real.cos t)) ^ 2
      rw [neg_sq, neg_sq, one_mul, mul_pow]; nlinarith [sq_nonneg (Real.cos t)]
  · rw [vecL2Norm_def, ← Real.sqrt_sq (by linarith : 0 ≤ 1 - ε), hx]
    refine Real.sqrt_le_sqrt ?_; rw [Fin.sum_univ_two]
    have h0 : (∫ t in (0 : ℝ)..1, ((rotPerturbedTraj ε - rotPerturbedTraj 1) t 0) ^ 2) = 0 := by
      refine (intervalIntegral.integral_congr (g := fun _ ↦ (0 : ℝ)) fun t _ ↦ ?_).trans
        intervalIntegral.integral_zero
      simp
    have h1 : (∫ t in (0 : ℝ)..1, ((rotPerturbedTraj ε - rotPerturbedTraj 1) t 1) ^ 2) ≤
        (1 - ε) ^ 2 := by
      rw [show (1 - ε) ^ 2 = ∫ _ in (0 : ℝ)..1, (1 - ε) ^ 2 by
        simp [intervalIntegral.integral_const]]
      refine intervalIntegral.integral_mono_on zero_le_one
        ((((continuous_apply 1).comp ((contDiff_rotPerturbedTraj ε).continuous.sub
          (contDiff_rotPerturbedTraj 1).continuous)).pow 2).intervalIntegrable 0 1)
        intervalIntegrable_const fun t _ ↦ ?_
      change (-(ε * Real.sin t) - -(1 * Real.sin t)) ^ 2 ≤ (1 - ε) ^ 2
      have hrew : (-(ε * Real.sin t) - -(1 * Real.sin t)) ^ 2 =
          (1 - ε) ^ 2 * (Real.sin t) ^ 2 := by ring
      rw [hrew]; nlinarith [Real.sin_sq_le_one t, sq_nonneg (1 - ε)]
    linarith
  · rw [vecL2Norm_def, ← Real.sqrt_sq (by linarith : 0 ≤ 1 - ε), hDx]
    refine Real.sqrt_le_sqrt ?_; rw [Fin.sum_univ_two]
    have h0 : (∫ t in (0 : ℝ)..1, ((rotPerturbedDeriv ε - rotPerturbedDeriv 1) t 0) ^ 2) = 0 := by
      refine (intervalIntegral.integral_congr (g := fun _ ↦ (0 : ℝ)) fun t _ ↦ ?_).trans
        intervalIntegral.integral_zero
      simp
    have h1 : (∫ t in (0 : ℝ)..1, ((rotPerturbedDeriv ε - rotPerturbedDeriv 1) t 1) ^ 2) ≤
        (1 - ε) ^ 2 := by
      rw [show (1 - ε) ^ 2 = ∫ _ in (0 : ℝ)..1, (1 - ε) ^ 2 by
        simp [intervalIntegral.integral_const]]
      refine intervalIntegral.integral_mono_on zero_le_one
        ((((continuous_apply 1).comp ((continuous_rotPerturbedDeriv ε).sub
          (continuous_rotPerturbedDeriv 1))).pow 2).intervalIntegrable 0 1)
        intervalIntegrable_const fun t _ ↦ ?_
      change (-(ε * Real.cos t) - -(1 * Real.cos t)) ^ 2 ≤ (1 - ε) ^ 2
      have hrew : (-(ε * Real.cos t) - -(1 * Real.cos t)) ^ 2 =
          (1 - ε) ^ 2 * (Real.cos t) ^ 2 := by ring
      rw [hrew]; nlinarith [Real.cos_sq_le_one t, sq_nonneg (1 - ε)]
    linarith

/-- Smooth $2 \times 2$ counterexample to unthresholded global Lipschitz stability: for every
$C \in \mathbb{R}$, there exists $\varepsilon \in (0, 1)$ such that `rotPerturbedTraj ε` is
$C^\infty$, has invertible Gram matrix, norms bounded by those of the true trajectory, error
$\delta_\varepsilon \le 1$, and $\|\hat{A}_\varepsilon - A\|_F > C \delta_\varepsilon$. -/
theorem exists_twoStage_unbounded_ratio (C : ℝ) :
    let x := odeTrajectory rotMatTwo rotInitTwo
    let Dx := fun t ↦ rotMatTwo *ᵥ x t
    ∃ ε ∈ Set.Ioo (0 : ℝ) 1,
      ContDiff ℝ (⊤ : ℕ∞) (rotPerturbedTraj ε) ∧
      (∀ t, HasDerivAt (rotPerturbedTraj ε) (rotPerturbedDeriv ε t) t) ∧
      IsUnit (gramTrajectoryMatrix 1 (rotPerturbedTraj ε)) ∧
      vecL2Norm 1 (rotPerturbedTraj ε) ≤ vecL2Norm 1 x ∧
      vecL2Norm 1 (rotPerturbedDeriv ε) ≤ vecL2Norm 1 Dx ∧
      max (vecL2Norm 1 (rotPerturbedTraj ε - x)) (vecL2Norm 1 (rotPerturbedDeriv ε - Dx)) ≤ 1 ∧
      C * max (vecL2Norm 1 (rotPerturbedTraj ε - x)) (vecL2Norm 1 (rotPerturbedDeriv ε - Dx)) <
        frobeniusNorm
          (l2InnerMatrix 1 (rotPerturbedDeriv ε) (rotPerturbedTraj ε) *
            (gramTrajectoryMatrix 1 (rotPerturbedTraj ε))⁻¹ - rotMatTwo) := by
  intro x Dx
  let M : ℝ := max C 0 + 2
  have hM_gt1 : 1 < M := by linarith [le_max_right C 0]
  have hM_pos : 0 < M := by linarith
  let ε : ℝ := 1 / M
  have hε0 : 0 < ε := by positivity
  have hε1 : ε < 1 := (div_lt_one hM_pos).mpr hM_gt1
  have hεne : ε ≠ 0 := ne_of_gt hε0
  obtain ⟨hnorm1, hnorm2, hδ_le⟩ := vecL2Norm_rotPerturbed_bounds hε0 hε1
  refine ⟨ε, ⟨hε0, hε1⟩, contDiff_rotPerturbedTraj ε, hasDerivAt_rotPerturbedTraj ε,
    isUnit_gramTrajectoryMatrix_rotPerturbedTraj hεne, hnorm1, hnorm2, by linarith, ?_⟩
  let δ := max (vecL2Norm 1 (rotPerturbedTraj ε - x)) (vecL2Norm 1 (rotPerturbedDeriv ε - Dx))
  have hδ_nn : 0 ≤ δ := le_trans (vecL2Norm_nonneg _ _) (le_max_left _ _)
  rw [twoStageEst_rotPerturbedTraj hεne]
  have hpos : 0 ≤ 1 / ε - 1 := by
    have : 1 < 1 / ε := by rw [one_div_one_div]; exact hM_gt1
    linarith
  have hentry : 1 / ε - 1 ≤
      frobeniusNorm
        ((Matrix.of fun i j : Fin 2 ↦
          if i = 0 ∧ j = 1 then 1 / ε else if i = 1 ∧ j = 0 then -ε else 0) - rotMatTwo) := by
    have habs := abs_apply_le_frobeniusNorm
      ((Matrix.of fun i j : Fin 2 ↦
        if i = 0 ∧ j = 1 then 1 / ε else if i = 1 ∧ j = 0 then -ε else 0) - rotMatTwo) 0 1
    have hent : ((Matrix.of fun i j : Fin 2 ↦
        if i = 0 ∧ j = 1 then 1 / ε else if i = 1 ∧ j = 0 then -ε else 0) - rotMatTwo) 0 1 =
        1 / ε - 1 := by simp
    rw [hent, abs_of_nonneg hpos] at habs
    exact habs
  have hdiff_eq : 1 / ε - 1 = M * (1 - ε) := by dsimp only [ε]; field_simp
  have hC_lt : C * δ < M * (1 - ε) := by
    have hC_le : C * δ ≤ max C 0 * (1 - ε) :=
      (mul_le_mul_of_nonneg_right (le_max_left C 0) hδ_nn).trans
        (mul_le_mul_of_nonneg_left hδ_le (le_max_right C 0))
    exact lt_of_le_of_lt hC_le (by dsimp only [M]; nlinarith)
  linarith

end StabilityAndCounterexample

end Papers.arxiv_2103_05660

end
